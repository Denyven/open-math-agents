import PairedFixedCutoff396

/-! An elementary Kummer obstruction for all eighteen sites in the
two adjacent windows. It supplies the exact rejection rule used in the sieve. -/

open Finset
open scoped Classical
namespace Paired396Valuation.Paired

theorem prime_gap_no_carry {p q i : ℕ} (prime : p.Prime) (large : 17 < p)
    (gap : 2*q < p) (offset : i ≤ 8) : ¬p∣(p*q+i).centralBinom := by
  let n := p*q+i
  let : Fact p.Prime := ⟨prime⟩
  have lo : 2*i < p := by omega
  have cap : 2*n < p^2 := by
    have h := Nat.mul_le_mul_left p (show 2*q+1 ≤ p by omega)
    dsimp only [n]
    nlinarith
  have digit : n%p=i := by
    dsimp only [n]
    rw [Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have count : padicValNat p n.centralBinom =
      ((Ico 1 (Nat.log p (2*n)+1)).filter (fun r => p^r ≤ 2*(n%p^r))).card := by
    simpa only [Nat.centralBinom,two_mul] using
      (padicValNat_choose' (p:=p) (n:=n) (k:=n) (Nat.lt_succ_self (Nat.log p (n+n))))
  have empty : ((Ico 1 (Nat.log p (2*n)+1)).filter (fun r => p^r ≤ 2*(n%p^r)))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hit
    obtain ⟨inside,carry⟩ := mem_filter.mp hit
    have lb := (mem_Ico.mp inside).1
    by_cases units : j=1
    · rw [units,pow_one,digit] at carry
      omega
    · have reaches := Nat.pow_le_pow_right prime.pos (show 2 ≤ j by omega)
      have bounded := Nat.mul_le_mul_left 2 (Nat.mod_le n (p^j))
      omega
  intro divides
  have nonzero := (dvd_iff_padicValNat_ne_zero (Nat.centralBinom_pos n).ne').mp divides
  simp only [count,empty,card_empty,ne_eq,not_true_eq_false] at nonzero

private theorem entry_divides (n w i : ℕ) (inside : i<w) : n-i∣n.descFactorial w := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [Nat.descFactorial_succ]
    by_cases last : i=w
    · rw [last]
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

theorem blocked_endpoint {p q n N d : ℕ} (prime : p.Prime) (large : 17<p)
    (gap : 2*q<p) (high : N<p^d) (left : p*q ≤ n) (right : n ≤ p*q+8) :
    ¬tested N d n := by
  let i := n-p*q
  have offset : i ≤ 8 := by dsimp [i]; omega
  have align : p*q+i=n := by dsimp [i]; omega
  have hit : p∣n.descFactorial 9 := by
    have dentry := entry_divides n 9 i (by omega)
    have nsub : n-i=p*q := by omega
    rw [nsub] at dentry
    exact (dvd_mul_right p q).trans dentry
  intro yes
  have fail := prime_gap_no_carry prime large gap offset
  rw [align] at fail
  exact fail (yes p prime large high hit)

/-- One marked site in the eighteen consecutive inputs rules out their
joint absolute test whenever the marking prime clears its power threshold. -/
theorem blocked_start {p q m N d : ℕ} (prime : p.Prime) (large : 17<p)
    (gap : 2*q<p) (high : N<p^d) (first : m-8 ≤ p*q) (last : p*q ≤ m+9) :
    ¬weak N d m := by
  rintro ⟨_,a,b⟩
  by_cases lower : p*q ≤ m
  · exact blocked_endpoint prime large gap high lower (by omega) a
  · exact blocked_endpoint prime large gap high last (by omega) b

end Paired396Valuation.Paired

#print axioms Paired396Valuation.Paired.prime_gap_no_carry
#print axioms Paired396Valuation.Paired.blocked_start
