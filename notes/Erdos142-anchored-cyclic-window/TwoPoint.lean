import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-! Counting affine windows through a prescribed point of a finite field. -/

open Finset
namespace AnchoredAP

private theorem column {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B : Finset F) (a c : F) (hc : c≠0) :
    ((univ.erase 0).filter (fun d : F => a+d*c∈B)).card=(B.erase a).card := by
  classical
  refine card_bij (fun d _ => a+d*c) ?_ ?_ ?_
  · intro d hd
    obtain ⟨h0,hdB⟩ := mem_filter.mp hd
    have hdc : d*c≠0 := mul_ne_zero (mem_erase.mp h0).1 hc
    exact mem_erase.mpr ⟨fun e => hdc (add_left_cancel (show a+d*c=a+0 by simpa using e)),hdB⟩
  · intro x hx y hy e
    exact (mul_left_inj' hc).mp (add_left_cancel e)
  · intro z hz
    obtain ⟨hne,hzB⟩ := mem_erase.mp hz
    have unit : (z-a)/c*c=z-a := div_mul_cancel₀ _ hc
    have hit : a+(z-a)/c*c=z := by rw [unit]; ring
    refine ⟨(z-a)/c,mem_filter.mpr ⟨mem_erase.mpr ⟨div_ne_zero (sub_ne_zero.mpr hne) hc,mem_univ _⟩,?_⟩,hit⟩
    rwa [hit]

/-- Each nonzero dilation puts the specified pair of anchors together. Summing its
remaining hits counts each point of the target distinct from its anchor equally often. -/
theorem two_point {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq I]
    (W : Finset I) (B : Finset F) (v : I → F) (b : I) (a : F) (r : ℕ)
    (hb : b∈W) (ha : a∈B) (sep : ∀x∈W,x≠b → v x≠v b)
    (rows : ∀d : F, d≠0 → (W.filter (fun i => a+d*(v i-v b)∈B)).card≤r) :
    (W.card-1)*(B.card-1) ≤ (Fintype.card F-1)*(r-1) := by
  classical
  let D : Finset F := univ.erase 0
  let H := fun (d : F) (i : I) => a+d*(v i-v b) ∈ B
  have cap (d : F) (hd : d∈D) : ((W.erase b).filter (H d)).card ≤ r-1 := by
    have present : b∈W.filter (H d) := mem_filter.mpr ⟨hb,by simpa [H] using ha⟩
    have eq : (W.erase b).filter (H d)=(W.filter (H d)).erase b := by ext; simp [and_assoc,and_left_comm]
    rw [eq,card_erase_of_mem present]
    exact Nat.sub_le_sub_right (rows d (mem_erase.mp hd).1) 1
  have count (i : I) (hi : i∈W.erase b) : (D.filter (fun d => H d i)).card=B.card-1 := by
    obtain ⟨hne,hiW⟩ := mem_erase.mp hi
    change ((univ.erase 0).filter (fun d : F => a+d*(v i-v b)∈B)).card=B.card-1
    rw [column B a _ (sub_ne_zero.mpr (sep i hiW hne)),card_erase_of_mem ha]
  have transpose :
      (∑ i∈W.erase b, (D.filter (fun d => H d i)).card) =
      ∑ d∈D, ((W.erase b).filter (H d)).card := by
    simp only [card_filter]
    rw [sum_comm]
  calc
    _ = ∑ i∈W.erase b, (B.card-1) := by simp [card_erase_of_mem hb]
    _ = ∑ i∈W.erase b, (D.filter (fun d => H d i)).card := sum_congr rfl fun i hi => (count i hi).symm
    _ = _ := transpose
    _ ≤ ∑ _d∈D, (r-1) := sum_le_sum cap
    _ = _ := by simp [D]

end AnchoredAP
#print axioms AnchoredAP.two_point
