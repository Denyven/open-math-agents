import PairedFinitePrimes396

/-! The only noninitial start surviving the elementary smoothness screen
below one billion fails the actual condition at both endpoints. -/

open Finset
open scoped Classical
namespace Paired396Valuation.Paired

private theorem three_quiet_digits {p n : ℕ} (prime : p.Prime)
    (one : 2*(n%p)<p) (two : 2*(n%p^2)<p^2) (top : 2*n<p^3) :
    ¬p∣n.centralBinom := by
  let : Fact p.Prime := ⟨prime⟩
  have count : padicValNat p n.centralBinom =
      ((Ico 1 (Nat.log p (2*n)+1)).filter (fun r => p^r ≤ 2*(n%p^r))).card := by
    simpa only [Nat.centralBinom,two_mul] using
      (padicValNat_choose' (p:=p) (n:=n) (k:=n) (Nat.lt_succ_self (Nat.log p (n+n))))
  have empty : ((Ico 1 (Nat.log p (2*n)+1)).filter (fun r => p^r ≤ 2*(n%p^r)))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hit
    obtain ⟨inside,carry⟩ := mem_filter.mp hit
    have pos := (mem_Ico.mp inside).1
    by_cases first : j=1
    · rw [first,pow_one] at carry
      omega
    by_cases second : j=2
    · rw [second] at carry
      omega
    have reaches := Nat.pow_le_pow_right prime.pos (show 3 ≤ j by omega)
    have bounded := Nat.mul_le_mul_left 2 (Nat.mod_le n (p^j))
    omega
  intro divides
  have nonzero := (dvd_iff_padicValNat_ne_zero (Nat.centralBinom_pos n).ne').mp divides
  rw [count,empty,card_empty] at nonzero
  exact nonzero rfl

theorem candidate_both_fail :
    (¬ tested 1000000000 3 623128679) ∧ (¬ tested 1000000000 3 623128688) := by
  have a : Nat.Prime 7177 := by norm_num
  have b : Nat.Prime 4703 := by norm_num
  constructor
  · intro test
    exact three_quiet_digits (n:=623128679) a (by decide) (by decide) (by decide)
      (test 7177 a (by decide) (by decide) (by decide))
  · intro test
    exact three_quiet_digits (n:=623128688) b (by decide) (by decide) (by decide)
      (test 4703 b (by decide) (by decide) (by decide))

theorem candidate_fails_full : ¬full 623128679 := by
  intro yes
  exact candidate_both_fail.1 ((full_weak (N:=1000000000) (d:=3) yes).2.1)

end Paired396Valuation.Paired

#print axioms Paired396Valuation.Paired.candidate_both_fail
#print axioms Paired396Valuation.Paired.candidate_fails_full
