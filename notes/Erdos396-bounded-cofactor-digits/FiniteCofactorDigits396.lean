import PairedFixedCutoff396
import RepeatedPrimeLog396

/-! Kummer's theorem gives an executable test for a missed cofactor.
The first carry when doubling must originate at a high digit. The same
quotient n / p works for every offset i < p with p dividing n - i. -/

open Finset
open scoped Classical
namespace FiniteCofactorDigits396

private theorem quiet_residues {p q : ℕ} (low : ∀ j, 2*(q/p^j%p)<p) :
    ∀ r : ℕ, 2*(q%p^r)<p^r := by
  intro r
  induction r with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    have step := Nat.mul_le_mul_left (p^r) (Nat.succ_le_of_lt (low r))
    rw [pow_succ,Nat.mod_mul]
    calc
      2*(q%p^r+p^r*(q/p^r%p)) = 2*(q%p^r)+p^r*(2*(q/p^r%p)) := by ring
      _ < p^r+p^r*(2*(q/p^r%p)) := Nat.add_lt_add_right ih _
      _ = p^r*(2*(q/p^r%p)+1) := by ring
      _ ≤ _ := step

/-- A cofactor below p^D requires precisely D digit comparisons in the worst case. -/
theorem digit_iff {p q D : ℕ} (prime : p.Prime) (bound : q<p^D) :
    p ∣ q.centralBinom ↔ ∃ j<D, p ≤ 2*(q/p^j%p) := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  constructor
  · intro hit
    by_contra! low
    have allLow : ∀ j, 2*(q/p^j%p)<p := by
      intro j
      by_cases inside : j<D
      · exact low j inside
      · have past := bound.trans_le (Nat.pow_le_pow_right prime.pos (by omega : D ≤ j))
        simpa only [Nat.div_eq_of_lt past,Nat.zero_mod,mul_zero] using prime.pos
    have count : padicValNat p q.centralBinom =
        ((Ico 1 (Nat.log p (2*q)+1)).filter (fun r => p^r ≤ 2*(q%p^r))).card := by
      simpa only [Nat.centralBinom,two_mul] using
        (padicValNat_choose' (p:=p) (n:=q) (k:=q) (Nat.lt_succ_self (Nat.log p (q+q))))
    have nonzero := (dvd_iff_padicValNat_ne_zero (Nat.centralBinom_pos q).ne').mp hit
    rw [count] at nonzero
    obtain ⟨r,hr⟩ := card_ne_zero.mp nonzero
    exact (not_le_of_gt (quiet_residues allLow r)) (mem_filter.mp hr).2
  · rintro ⟨j,_,high⟩
    by_contra miss
    exact (not_le_of_gt (Paired396Cofactors.central_miss_quiet prime miss
      (by omega : 1 ≤ j+1))) (RepeatCarry396.high_digit_carries high)

/-- The unique possible offset and quotient are read straight from the endpoint. -/
theorem unique_offset {p n i : ℕ} (inside : i ≤ n) (short : i<p) (hit : p∣n-i) :
    n%p=i ∧ (n-i)/p=n/p := by
  obtain ⟨q,eq⟩ := hit
  have pos : 0<p := by omega
  have endpoint : n=p*q+i := by omega
  constructor
  · rw [endpoint,Nat.mul_add_mod,Nat.mod_eq_of_lt short]
  · rw [eq,endpoint,Nat.mul_div_cancel_left q pos,Nat.mul_add_div pos,Nat.div_eq_of_lt short,
      Nat.add_zero]

/-- After the units place is removed, at most d-1 digits can start a carry. -/
theorem short_digits {p n i d : ℕ} (prime : p.Prime) (inside : i ≤ n) (short : i<p)
    (hit : p∣n-i) (depth : 0<d) (above : n<p^d) :
    p ∣ ((n-i)/p).centralBinom ↔ ∃ j<d-1, p ≤ 2*((n/p)/p^j%p) := by
  obtain ⟨_,quot⟩ := unique_offset inside short hit
  rw [quot]
  apply digit_iff prime
  apply (Nat.div_lt_iff_lt_mul prime.pos).mpr
  rwa [←pow_succ,show d-1+1=d by omega]

/-- In the top prime range, the cofactor fits in one digit. -/
theorem top_prime_iff {p n i : ℕ} (prime : p.Prime) (inside : i ≤ n) (short : i<p)
    (hit : p∣n-i) (above : n<p^2) :
    p ∣ ((n-i)/p).centralBinom ↔ p ≤ 2*(n/p) := by
  have oneDigit : n/p<p := (Nat.div_lt_iff_lt_mul prime.pos).mpr (by simpa [pow_two] using above)
  rw [(unique_offset inside short hit).2]
  have iff := digit_iff (D:=1) prime (by simpa using oneDigit)
  simpa [Nat.mod_eq_of_lt oneDigit] using iff

end FiniteCofactorDigits396
#print axioms FiniteCofactorDigits396.digit_iff
#print axioms FiniteCofactorDigits396.unique_offset
#print axioms FiniteCofactorDigits396.short_digits
#print axioms FiniteCofactorDigits396.top_prime_iff
