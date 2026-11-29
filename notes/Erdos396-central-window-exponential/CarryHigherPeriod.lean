import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Nat

/-! A complete-period count controls arbitrary initial segments of the affine progression. -/
open Finset
namespace Erdos396Cofactors

theorem prefix_period_bound {P : ℕ} (pos : 0<P) (T : ℕ) (good : ℕ → Prop) [DecidablePred good]
    (period : ∀ t, good t → good (t%P)) :
    ((range T).filter good).card ≤ (T/P+1)*((range P).filter good).card := by
  let E := (range T).filter good
  let B := (range (T/P+1)) ×ˢ ((range P).filter good)
  let f := fun t : ℕ => (t/P,t%P)
  have sub : E.image f ⊆ B := by
    intro pair hit
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hit
    obtain ⟨lt,h⟩ := mem_filter.mp ht
    have bound : t/P ≤ T/P := Nat.div_le_div_right (mem_range.mp lt).le
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos),period t h⟩⟩
  have inj : Set.InjOn f (E : Set ℕ) := by
    intro a _ b _ eq
    have left := congrArg Prod.fst eq
    have right := congrArg Prod.snd eq
    change a/P=b/P at left
    change a%P=b%P at right
    calc
      a = a%P+P*(a/P) := (Nat.mod_add_div a P).symm
      _ = b%P+P*(b/P) := by rw [left,right]
      _ = b := Nat.mod_add_div b P
  have card := Finset.card_le_card sub
  simpa only [Finset.card_image_of_injOn inj,B,Finset.card_product,Finset.card_range] using card

/-- A simple uniform rate suffices to make any finite union of prime tests negligible. -/
theorem linear_digit_decay {h : ℕ} (hp : 1≤h) (D : ℕ) :
    (D+2)*(h+1)^D ≤ 2*(2*h+1)^D := by
  induction D with
  | zero => simp
  | succ D ih =>
    have rate : (D+3)*(h+1) ≤ (D+2)*(2*h+1) := by nlinarith [Nat.mul_le_mul_left (D+1) hp]
    calc
      _ = ((D+3)*(h+1))*(h+1)^D := by rw [pow_succ]; ring
      _ ≤ ((D+2)*(2*h+1))*(h+1)^D := Nat.mul_le_mul_right _ rate
      _ = ((D+2)*(h+1)^D)*(2*h+1) := by ring
      _ ≤ (2*(2*h+1)^D)*(2*h+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ]; ring

end Erdos396Cofactors
#print axioms Erdos396Cofactors.prefix_period_bound
#print axioms Erdos396Cofactors.linear_digit_decay
