import UnitaryElevenSurvivorWindow

open Finset
namespace ElevenSurvivors
open ElevenOddExponent

def pool : Finset ℕ := {43,61,67,73,79,85,91,97,103,109,115,121,127,133,139,145,151,157,163,169,175,181,187,193,199,205,211,217,223,229,235,241,247,253}

set_option maxRecDepth 10000 in
theorem checked_pairs : ∀ y∈pool, ∀ z∈pool, y≠z →
    ¬((524288/269545:ℚ)*ratio y*ratio z < 2 ∧
      2 ≤ (8193/8192:ℚ)*((524288/269545:ℚ)*ratio y*ratio z)) := by
  decide +kernel

theorem exclude47 {W : Finset ℕ} (size : W.card=9) (elig : ∀ y∈W,eligible y)
    (fixed : low7⊆W) (bounded : ∀ y∈W, y<256)
    (less : ratio 47*(∏ z∈W,ratio z)<2)
    (more : 2 ≤ (8193/8192:ℚ)*(ratio 47*(∏ z∈W,ratio z))) : False := by
  have count : (W\low7).card=2 := by rw [Finset.card_sdiff_of_subset fixed,size]; decide +kernel
  obtain ⟨y,z,ne,eq⟩ := Finset.card_eq_two.mp count
  have inpool (v : ℕ) (hv : v∈W\low7) : v∈pool := by
    obtain ⟨vw,non⟩ := Finset.mem_sdiff.mp hv
    have table : ∀ t∈range 256, eligible t → t∉low7 → t∈pool := by decide +kernel
    exact table v (Finset.mem_range.mpr (bounded v vw)) (elig v vw) non
  have yp := inpool y (by rw [eq]; simp)
  have zp := inpool z (by rw [eq]; simp)
  have merge := Finset.prod_sdiff (f:=ratio) fixed
  rw [eq,Finset.prod_pair ne] at merge
  have literal : ratio 47*(∏ v∈low7,ratio v) = (524288/269545:ℚ) := by decide +kernel
  have price : ratio 47*(∏ v∈W,ratio v) = (524288/269545:ℚ)*ratio y*ratio z := by
    rw [←merge,←literal]
    ring
  exact checked_pairs y yp z zp ne ⟨price ▸ less,price ▸ more⟩

end ElevenSurvivors
#print axioms ElevenSurvivors.exclude47
