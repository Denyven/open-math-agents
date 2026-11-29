import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The compression rule for the exhaustive ordered-coefficient calculation. -/
open Finset
namespace BinomialTail121687

/-- Nonnegative upper partial sums stay nonnegative when weighted by a
nonnegative nondecreasing function. This version uses integer arithmetic. -/
theorem upper_sum_weighted (d : ℕ) (w f : ℕ → ℤ)
    (upper : ∀ a, 0 ≤ ∑ i ∈ range d, if a ≤ i then w i else 0)
    (mono : Monotone f) (first : 0 ≤ f 0) :
    0 ≤ ∑ i ∈ range d, w i * f i := by
  induction d generalizing w f with
  | zero => simp
  | succ d ih =>
    have upper' (a : ℕ) :
        0 ≤ ∑ i ∈ range d, if a ≤ i then w (i+1) else 0 := by
      simpa only [sum_range_succ', Nat.add_le_add_iff_right, show ¬a+1≤0 by omega,
        if_false, add_zero] using upper (a+1)
    have mono' : Monotone (fun i => f (i+1) - f 0) :=
      fun _ _ e => sub_le_sub_right (mono (Nat.succ_le_succ e)) _
    have tail := ih (fun i => w (i+1)) (fun i => f (i+1)-f 0) upper' mono'
      (sub_nonneg.mpr (mono (Nat.zero_le 1)))
    have mass : 0 ≤ ∑ i ∈ range (d+1), w i := by simpa using upper 0
    calc 0 ≤ (∑ i ∈ range (d+1), w i)*f 0 +
          ∑ i ∈ range d, w (i+1)*(f (i+1)-f 0) := add_nonneg (mul_nonneg mass first) tail
         _ = ∑ i ∈ range (d+1), w i*f i := by
           simp only [sum_range_succ', mul_sub, sum_sub_distrib, ←sum_mul, add_mul]
           ring

/-- A single test on binomial-weighted upper partial sums at order m certifies
all the larger orders l, even if the individual weights have both signs. -/
theorem all_orders (d m l : ℕ) (w : ℕ → ℤ) (hml : m ≤ l)
    (upper : ∀ a, 0 ≤ ∑ k ∈ range d, if a ≤ k then w k*(k.choose m : ℤ) else 0) :
    0 ≤ ∑ k ∈ range d, w k * (k.choose l : ℤ) := by
  let f := fun k : ℕ => ((k-m).choose (l-m) : ℤ)
  have mono : Monotone f := by
    intro a b e
    dsimp only [f]
    exact_mod_cast Nat.choose_le_choose (l-m) (Nat.sub_le_sub_right e m)
  have h := upper_sum_weighted d (fun k => w k * (k.choose m : ℤ)) f upper mono
    (by dsimp [f]; positivity)
  have convert (k : ℕ) :
      w k*(k.choose m : ℤ)*f k = w k*(k.choose l : ℤ)*(l.choose m : ℤ) := by
    have e := congrArg (fun z : ℕ => (z : ℤ)) (Nat.choose_mul (n := k) hml)
    simp only [Nat.cast_mul] at e
    dsimp only [f]
    rw [mul_assoc, ←e, ←mul_assoc]
  simp_rw [convert] at h
  rw [←sum_mul] at h
  exact nonneg_of_mul_nonneg_left h (by exact_mod_cast Nat.choose_pos hml)

end BinomialTail121687
#print axioms BinomialTail121687.upper_sum_weighted
#print axioms BinomialTail121687.all_orders
