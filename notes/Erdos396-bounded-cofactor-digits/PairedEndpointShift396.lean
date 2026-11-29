import PairedFinitePrimes396

/-! Large-prime valuations of the left nine-factor block are unchanged when its
binomial endpoint is shifted to the right end of the combined eighteen-factor
block. This is an exact multiplicity version of the small-prime barrier. -/

namespace Paired396Valuation.Paired

private theorem unchanged_step {p n : ℕ} (a : ¬p∣n+1) (b : ¬p∣2*(2*n+1)) :
    (n+1).centralBinom.factorization p=n.centralBinom.factorization p := by
  have eq := congrArg (fun x : ℕ => x.factorization p) (Nat.succ_mul_centralBinom_succ n)
  change ((n+1)*(n+1).centralBinom).factorization p =
    (2*(2*n+1)*n.centralBinom).factorization p at eq
  rw [Nat.factorization_mul (by omega : n+1 ≠ 0) (Nat.centralBinom_pos _).ne',
    Nat.factorization_mul (by positivity : 2*(2*n+1) ≠ 0) (Nat.centralBinom_pos _).ne'] at eq
  simpa only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd a,
    Nat.factorization_eq_zero_of_not_dvd b,zero_add] using eq

/-- Moving the endpoint within the lower half of its units digit leaves
every power of p in the central binomial coefficient unchanged. -/
theorem shifted_binomial_valuation {p : ℕ} (prime : p.Prime) (q i j : ℕ)
    (small : 2*(i+j)<p) :
    (p*q+i+j).centralBinom.factorization p=(p*q+i).centralBinom.factorization p := by
  induction j with
  | zero => simp
  | succ j ih =>
    let r := i+j
    let n := p*q+i+j
    have rpos : 0<r+1 := by omega
    have rsmall : r+1<p := by dsimp [r]; omega
    have osmall : 2*r+1<p := by dsimp [r]; omega
    have left : ¬p∣n+1 := by
      intro dvd
      have align : n+1=p*q+(r+1) := by dsimp [n,r]; omega
      rw [align] at dvd
      exact (Nat.not_dvd_of_pos_of_lt rpos rsmall) ((Nat.dvd_add_right (dvd_mul_right p q)).mp dvd)
    have right : ¬p∣2*(2*n+1) := by
      intro dvd
      rcases prime.dvd_mul.mp dvd with atTwo | atOdd
      · have bound := Nat.le_of_dvd (by decide : 0<2) atTwo
        omega
      · have align : 2*n+1=p*(2*q)+(2*r+1) := by dsimp [n,r]; ring
        rw [align] at atOdd
        exact (Nat.not_dvd_of_pos_of_lt (by omega) osmall)
          ((Nat.dvd_add_right (dvd_mul_right p (2*q))).mp atOdd)
    exact (unchanged_step left right).trans (ih (by omega))

theorem left_window_valuation_shift {p m : ℕ} (prime : p.Prime) (large : 34<p)
    (start : 9 ≤ m) (hit : p∣m.descFactorial 9) :
    (m+9).centralBinom.factorization p=m.centralBinom.factorization p := by
  obtain ⟨i,hi,dvd⟩ := divisor_offset prime 9 hit
  obtain ⟨q,multiple⟩ := dvd
  have align : m=p*q+i := by omega
  rw [align]
  exact shifted_binomial_valuation prime q i 9 (by omega)

/-- Above 34 the paired demand is exactly the full eighteen-factor demand
at the right endpoint, prime by prime and pointwise. -/
theorem paired_iff_one_endpoint {p m : ℕ} (prime : p.Prime) (large : 34<p) (start : 9 ≤ m) :
    ((m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
     ((m+9).descFactorial 9).factorization p ≤ (m+9).centralBinom.factorization p) ↔
     ((m+9).descFactorial 18).factorization p ≤ (m+9).centralBinom.factorization p := by
  have split : m.descFactorial 9 * (m+9).descFactorial 9 = (m+9).descFactorial 18 := by
    simpa only [Nat.add_sub_cancel,show 18-9=9 by decide] using
      (Nat.descFactorial_mul_descFactorial (n:=m+9) (k:=9) (m:=18) (by decide))
  rw [←split,Nat.factorization_mul (Nat.descFactorial_pos.mpr start).ne'
    (Nat.descFactorial_pos.mpr (by omega)).ne',Finsupp.add_apply]
  by_cases left : p∣m.descFactorial 9
  · have right := cannot_touch_both start prime (by omega) left
    rw [Nat.factorization_eq_zero_of_not_dvd right,add_zero,left_window_valuation_shift prime large start left]
    exact ⟨fun h => h.1,fun h => ⟨h,Nat.zero_le _⟩⟩
  · rw [Nat.factorization_eq_zero_of_not_dvd left,zero_add]
    exact ⟨fun h => h.2,fun h => ⟨Nat.zero_le _,h⟩⟩

end Paired396Valuation.Paired

#print axioms Paired396Valuation.Paired.shifted_binomial_valuation
#print axioms Paired396Valuation.Paired.paired_iff_one_endpoint
