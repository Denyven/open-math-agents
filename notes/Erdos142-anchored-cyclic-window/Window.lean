import TwoPoint
import Density
import Mathlib.Algebra.Field.ZMod
import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Tactic.Linarith

/-! Affine sampling through an anchor in a cyclic progression-free set. -/

open Finset
namespace AnchoredAP


private theorem free_of_no {S : Finset ℕ} {k : ℕ} (hk : 1<k)
    (none : ¬∃ z q : ℕ,0<q ∧ ∀ i<k,z+i*q∈S) :
    (S : Set ℕ).IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞)<(k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
  obtain ⟨z,q,hcard,hterms⟩ := hT
  have member (i : ℕ) (hi : i<k) : z+i*q∈T := by
    rw [hterms]
    exact ⟨i,by exact_mod_cast hi,by simp⟩
  have positive : 0<q := by
    by_contra! eq
    have zero : q=0 := by omega
    have singleton : T={z} := by
      apply Set.Subset.antisymm
      · rw [hterms,zero]
        rintro _ ⟨i,-,rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using member 0 (by omega)
    rw [singleton] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (none ⟨z,q,positive,fun i hi => hsub (member i hi)⟩).elim

/-- Each affine preimage inside [1,M] has no positive-step integer progression.
Even for M=p, the difference of its first two terms is strictly less than p. -/
private theorem row_cap {k p M : ℕ} [Fact p.Prime]
    (hk : 1<k) (hpM : M≤p) (B : Finset (ZMod p))
    (free : ∀a d : ZMod p,(∀i : Fin k,a+(i.val : ZMod p)*d∈B) → d=0)
    (a d : ZMod p) (hd : d≠0) :
    ((Icc 1 M).filter (fun i : ℕ => a+d*((i:ZMod p)-1)∈B)).card≤Set.IsAPOfLengthFree.maxCard k M := by
  classical
  let S := (Icc 1 M).filter (fun i : ℕ => a+d*((i:ZMod p)-1)∈B)
  have inside : S⊆Icc 1 M := filter_subset _ _
  have no : (S : Set ℕ).IsAPOfLengthFree k := by
    apply free_of_no hk
    rintro ⟨z,q,pos,all⟩
    have first : z∈S := by simpa using all 0 (by omega)
    have second : z+q∈S := by simpa using all 1 hk
    obtain ⟨zlo,_⟩ := mem_Icc.mp (inside first)
    obtain ⟨_,last⟩ := mem_Icc.mp (inside second)
    have nz : (q:ZMod p)≠0 := by
      intro eq
      have := Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff q p).mp eq)
      omega
    apply mul_ne_zero hd nz
    apply free (a+d*((z:ZMod p)-1)) (d*(q:ZMod p))
    intro i
    have hit := (mem_filter.mp (all i.val i.isLt)).2
    change a+d*(((z+i.val*q:ℕ):ZMod p)-1)∈B at hit
    convert hit using 1 <;> push_cast <;> ring
  unfold Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,inside,no,rfl⟩
  refine ⟨M,?_⟩
  rintro _ ⟨T,hT,-,rfl⟩
  exact (card_le_card hT).trans (by simp)

/-- Both interval sampling bounds. The two-point bound conditions every dilation on
a prescribed point of the cyclic set and holds for all M up to p, including M=1. -/
theorem cyclic_window {k p M : ℕ} (prime : p.Prime) (hk : 1<k) (pos : 1≤M) (size : M≤p)
    (B : Finset (ZMod p))
    (free : ∀a d : ZMod p,(∀i : Fin k,a+(i.val : ZMod p)*d∈B) → d=0) :
    M*B.card≤p*Set.IsAPOfLengthFree.maxCard k M ∧
    (M-1)*(B.card-1)≤(p-1)*(Set.IsAPOfLengthFree.maxCard k M-1) := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  have rows := row_cap hk size B free
  by_cases empty : B=∅
  · simp [empty]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
  have sep (i : ℕ) (hi : i∈Icc 1 M) (hne : i≠1) : (i:ZMod p)≠((1:ℕ):ZMod p) := by
    intro eq
    have iz := (ZMod.natCast_eq_natCast_iff' i 1 p).mp eq
    have one := prime.two_le
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    by_cases top : i=p
    · simpa [top,Nat.mod_eq_of_lt (by omega : 1<p)] using iz
    · rw [Nat.mod_eq_of_lt (by omega : i<p),Nat.mod_eq_of_lt (by omega : 1<p)] at iz
      exact hne iz
  have bound := two_point (Icc 1 M) B (fun i : ℕ => (i:ZMod p)) 1 a _
    (mem_Icc.mpr ⟨le_rfl,pos⟩) ha sep (fun d hd => by simpa using rows a d hd)
  have sharp : (M-1)*(B.card-1)≤(p-1)*(Set.IsAPOfLengthFree.maxCard k M-1) := by simpa using bound
  have bp : B.card≤p := by simpa using B.card_le_univ
  have nonemptyRow : 0<((Icc 1 M).filter (fun i : ℕ => a+(1:ZMod p)*((i:ZMod p)-1)∈B)).card := by
    apply card_pos.mpr
    exact ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,pos⟩,by simpa using ha⟩⟩
  exact ⟨ordinary_of_anchored size bp (nonemptyRow.trans_le (rows a 1 one_ne_zero)) sharp,sharp⟩

/-- Taking the template to be one complete k-term progression yields a uniform
deficit even without knowing the interval extremal number. -/
theorem progression_template {k p : ℕ} (prime : p.Prime) (hk : 2≤k) (kp : k≤p)
    (B : Finset (ZMod p))
    (free : ∀a d : ZMod p,(∀i : Fin k,a+(i.val : ZMod p)*d∈B) → d=0) :
    (k-1)*(B.card-1)≤(p-1)*(k-2) := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  by_cases empty : B=∅
  · simp [empty]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
  let z : Fin k := ⟨0,by omega⟩
  have sep (i : Fin k) (hi : i∈univ) (hne : i≠z) :
      (i.val : ZMod p)≠(z.val : ZMod p) := by
    have ine : (i : ℕ) ≠ 0 := by
      intro zero
      apply hne
      exact Fin.ext zero
    have ipos := Nat.pos_of_ne_zero ine
    have ilow := lt_of_lt_of_le i.isLt kp
    rw [show (z.val : ZMod p)=0 by simp [z]]
    exact fun e => ilow.not_ge (Nat.le_of_dvd ipos ((ZMod.natCast_eq_zero_iff i.val p).mp e))
  have rows (d : ZMod p) (hd : d≠0) :
      (univ.filter (fun i : Fin k => a+d*((i.val : ZMod p)-(z.val : ZMod p))∈B)).card≤k-1 := by
    by_contra! h
    let U := univ.filter (fun i : Fin k => a+d*((i.val : ZMod p)-(z.val : ZMod p))∈B)
    change k-1<U.card at h
    have count : k≤U.card := by omega
    have full : U=univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using count)
    apply hd
    apply free a d
    intro i
    have mem : i∈U := full ▸ mem_univ i
    simpa [z,mul_comm] using (mem_filter.mp mem).2
  have bd := two_point (univ : Finset (Fin k)) B (fun i => (i.val : ZMod p))
    z a (k-1) (mem_univ _) ha sep rows
  simpa [Nat.sub_sub] using bd

theorem four_point_card {p : ℕ} (prime : p.Prime) (large : 4≤p) (B : Finset (ZMod p))
    (free : ∀a d : ZMod p,(∀i : Fin 4,a+(i.val : ZMod p)*d∈B) → d=0) :
    3*B.card≤2*p+1 := by
  have bound := progression_template prime (by decide : 2≤4) large B free
  omega

end AnchoredAP
#print axioms AnchoredAP.cyclic_window
#print axioms AnchoredAP.four_point_card
