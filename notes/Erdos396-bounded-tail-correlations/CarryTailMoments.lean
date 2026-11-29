import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

open Finset
namespace CarryTail

/-- The alternating binomial test detects zero even when padded to a common
order D that bounds all multiplicities. -/
theorem zero_indicator {n D : ℕ} (cap : n≤D) :
    (∑ j ∈ range (D+1), (-1:ℤ)^j*(n.choose j : ℤ)) = if n=0 then 1 else 0 := by
  rw [← Int.alternating_sum_range_choose (n:=n)]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj outside
  have beyond : n<j := by simp only [mem_range] at outside; omega
  simp [Nat.choose_eq_zero_of_lt beyond]

/-- A common finite number of binomial moments recovers the number of survivors exactly. -/
theorem survivors_by_moments {S : Finset ℕ} {bad : ℕ → ℕ} {D : ℕ}
    (cap : ∀ t∈S, bad t≤D) :
    (((S.filter (fun t => bad t=0)).card : ℤ)) =
      ∑ j ∈ range (D+1), (-1:ℤ)^j * ∑ t∈S, ((bad t).choose j : ℤ) := by
  classical
  calc (((S.filter (fun t => bad t=0)).card : ℤ)) =
        ∑ t∈S, (if bad t=0 then (1:ℤ) else 0) := by
          simp
       _ = ∑ t∈S, ∑ j∈range (D+1), (-1:ℤ)^j*((bad t).choose j : ℤ) := by
          apply Finset.sum_congr rfl
          intro t ht
          exact (zero_indicator (cap t ht)).symm
       _ = ∑ j∈range (D+1), (-1:ℤ)^j * ∑ t∈S, ((bad t).choose j : ℤ) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]

/-- Every odd truncation gives a lower bound without knowing a uniform cap. -/
theorem odd_moment_lower {S : Finset ℕ} (bad : ℕ → ℕ) (q : ℕ) :
    (∑ j∈range (2*q+2), (-1:ℤ)^j * ∑ t∈S, ((bad t).choose j : ℤ)) ≤
      ((S.filter (fun t => bad t=0)).card : ℤ) := by
  classical
  have point (n : ℕ) :
      (∑ j∈range (2*q+2), (-1:ℤ)^j*(n.choose j : ℤ)) ≤ if n=0 then 1 else 0 := by
    cases n with
    | zero =>
      rw [show 2*q+2=(2*q+1)+1 by omega,zero_indicator (n:=0) (D:=2*q+1) (by omega)]
    | succ m =>
      rw [show 2*q+2=(2*q+1)+1 by omega,Int.alternating_sum_range_choose_eq_choose]
      simp [pow_add,pow_mul]
  calc _ = ∑ t∈S, ∑ j∈range (2*q+2), (-1:ℤ)^j*((bad t).choose j : ℤ) := by
            simp only [Finset.mul_sum]; rw [Finset.sum_comm]
       _ ≤ ∑ t∈S, (if bad t=0 then (1:ℤ) else 0) := Finset.sum_le_sum (fun t _ => point (bad t))
       _ = _ := by simp

end CarryTail
#print axioms CarryTail.survivors_by_moments
#print axioms CarryTail.odd_moment_lower

