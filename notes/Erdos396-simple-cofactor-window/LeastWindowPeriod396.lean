import Mathlib

/-! Compute the least period that enforces the factorial supply and all
one-more-power congruences used for the small-prime window profile. -/

open Finset
namespace LeastWindowPeriod396

theorem divisibility {s D : ℕ} (positive : 0<s) :
    Nat.lcm s.factorial (Nat.lcmUpto s * primorial (2*s)) ∣ D ↔
      s.factorial ∣ D ∧ ∀ p : ℕ, p.Prime → p ≤ 2*s → ∀ u : ℕ, 0 < u → u ≤ s →
        p^(u.factorization p+1) ∣ D := by
  constructor
  · intro d
    refine ⟨(Nat.dvd_lcm_left _ _).trans d,?_⟩
    intro p prime cut u up us
    have udiv : u ∣ Nat.lcmUpto s := Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨up,us⟩)
    have a := (prime.pow_dvd_iff_le_factorization up.ne').mpr (le_refl (u.factorization p))
    rw [pow_succ]
    exact ((Nat.mul_dvd_mul (a.trans udiv) (prime.dvd_primorial_iff.mpr cut)).trans
      (Nat.dvd_lcm_right _ _)).trans d
  · rintro ⟨fact,powers⟩
    apply Nat.lcm_dvd fact
    by_cases zero : D=0
    · simp [zero]
    apply (Nat.factorization_prime_le_iff_dvd
      (Nat.mul_ne_zero (Nat.lcmUpto_ne_zero _) (primorial_ne_zero _)) zero).mp
    intro p prime
    rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (primorial_ne_zero _),
      Finsupp.add_apply,Nat.factorization_lcmUpto s prime]
    by_cases small : p ≤ 2*s
    · have d := powers p prime small (p^(p.log s)) (Nat.pow_pos prime.pos)
          (Nat.pow_log_le_self p positive.ne')
      rw [Nat.factorization_pow_self prime] at d
      rw [Nat.factorization_eq_one_of_squarefree (squarefree_primorial _) prime
        (prime.dvd_primorial_iff.mpr small)]
      exact (prime.pow_dvd_iff_le_factorization zero).mp d
    · have absent : ¬p ∣ primorial (2*s) := fun d => small (prime.dvd_primorial_iff.mp d)
      rw [Nat.factorization_eq_zero_of_not_dvd absent,Nat.log_of_lt (by omega : s<p)]
      exact Nat.zero_le _

end LeastWindowPeriod396
#print axioms LeastWindowPeriod396.divisibility
