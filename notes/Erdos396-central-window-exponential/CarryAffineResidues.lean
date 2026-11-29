import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat

/-! An invertible affine map visits every allowed residue exactly once in a complete block. -/
open Finset
namespace Erdos396Cofactors

theorem affine_residue_count {P M : ℕ} (pos : 0<P) (cop : P.Coprime M)
    (shift : ℕ) (R : Finset ℕ) (sub : R⊆range P) :
    ((range P).filter (fun t => (M*t+shift)%P∈R)).card = R.card := by
  let f := fun t : ℕ => (M*t+shift)%P
  have inj : Set.InjOn f ((range P) : Set ℕ) := by
    intro t ht u hu eq
    have same : M*t+shift ≡ M*u+shift [MOD P] := eq
    have bare := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' shift same)
    change t%P=u%P at bare
    simpa only [Nat.mod_eq_of_lt (mem_range.mp ht),Nat.mod_eq_of_lt (mem_range.mp hu)] using bare
  have covered : (range P).image f=range P := Finset.eq_of_subset_of_card_le (by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.mod_lt _ pos)) (by rw [Finset.card_image_of_injOn inj])
  let E := (range P).filter (fun t => f t∈R)
  have matchR : E.image f=R := by
    ext r
    constructor
    · intro hr
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
      exact (mem_filter.mp ht).2
    · intro hr
      have present : r∈(range P).image f := by rw [covered]; exact sub hr
      obtain ⟨t,ht,eq⟩ := mem_image.mp present
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,eq ▸ hr⟩,eq⟩
  have injE : Set.InjOn f (E : Set ℕ) := inj.mono (fun _ h => (mem_filter.mp h).1)
  change E.card=R.card
  rw [←Finset.card_image_of_injOn injE,matchR]

end Erdos396Cofactors
#print axioms Erdos396Cofactors.affine_residue_count
