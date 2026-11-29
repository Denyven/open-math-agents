import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-! How a fixed odd part is distributed among successor factors in the
Euler balance for Erdős 1052. The abstract identity applies whenever the
remaining right-hand factor is supported outside c. -/

open Finset
namespace UnitaryForkBudget

theorem valuation_partition {ι : Type*} {S : Finset ι} {f : ι → ℕ} {c u w t : ℕ}
    (hc : c≠0) (hu : u≠0) (hw : w≠0) (hf : ∀ i ∈ S, f i≠0)
    (balance : u * (∏ i ∈ S, f i) = c*w) (outside : ¬t ∣ w) :
    u.factorization t + (∑ i ∈ S, (f i).factorization t) = c.factorization t := by
  have h := congrArg (fun x : ℕ => x.factorization t) balance
  simpa only [Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr hf),Nat.factorization_mul hc hw,
    Finsupp.add_apply,Nat.factorization_prod_apply hf,Nat.factorization_eq_zero_of_not_dvd outside,add_zero] using h

private theorem gcd_value {c x : ℕ} (hc : c≠0) (hx : x≠0) (t : ℕ) :
    (c.gcd x).factorization t = min (c.factorization t) (x.factorization t) := by
  rw [Nat.factorization_gcd hc hx]
  rfl

theorem gcd_partition {ι : Type*} {S : Finset ι} {f : ι → ℕ} {c u w : ℕ}
    (hc : c≠0) (hu : u≠0) (hw : w≠0) (hf : ∀ i ∈ S, f i≠0)
    (balance : u * (∏ i ∈ S, f i) = c*w) (outside : ∀ t, t.Prime → t ∣ c → ¬t ∣ w) :
    c.gcd u * (∏ i ∈ S, c.gcd (f i)) = c := by
  have ng (x : ℕ) : c.gcd x≠0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)).ne'
  have gp : (∏ i ∈ S, c.gcd (f i))≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => ng (f i)
  apply Nat.factorization_inj (mul_ne_zero (ng u) gp) hc
  ext t
  rw [Nat.factorization_mul (ng u) gp,Finsupp.add_apply,Nat.factorization_prod_apply (fun i _ => ng (f i)),gcd_value hc hu]
  by_cases hit : t.Prime ∧ t ∣ c
  · have total := valuation_partition hc hu hw hf balance (outside t hit.1 hit.2)
    have ub : u.factorization t ≤ c.factorization t := by omega
    rw [min_eq_right ub]
    convert total using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [gcd_value hc (hf i hi)]
    have small : (f i).factorization t ≤ ∑ j ∈ S, (f j).factorization t :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((f j).factorization t)) hi
    exact min_eq_right (by omega)
  · have zero : c.factorization t=0 := by
      by_cases pr : t.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun d => hit ⟨pr,d⟩)
      · exact Nat.factorization_eq_zero_of_not_prime c pr
    rw [zero,Nat.zero_min,zero_add]
    apply Finset.sum_eq_zero
    intro i hi
    rw [gcd_value hc (hf i hi),zero,Nat.zero_min]

end UnitaryForkBudget

#print axioms UnitaryForkBudget.valuation_partition
#print axioms UnitaryForkBudget.gcd_partition

open Finset
namespace UnitaryForkBudget

/-- Exact remaining c-part of all ordinary successors in the desk's Euler
balance. Every member at once contributes to this fixed product. -/
theorem ordinary_successor_budget {c a u : ℕ} {S : Finset ℕ} (hc : c≠0) (odd : Odd c)
    (hu : u≠0) (primes : ∀ p∈S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : u*(∏ p∈S, (1+p)) = (2*(2^a*c))*(∏ p∈S, p)) :
    c / c.gcd u = ∏ p∈S, c.gcd (1+p) := by
  let w := 2^(a+1)*(∏ p∈S, p)
  have tail : (∏ p∈S, p)≠0 := Finset.prod_ne_zero_iff.mpr fun p hp => (primes p hp).1.ne_zero
  have nonzero : w≠0 := mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ)≠0)) tail
  have eq : u*(∏ p∈S, (1+p)) = c*w := by rw [balance]; dsimp [w]; rw [pow_succ]; ring
  have outside : ∀ t, t.Prime → t ∣ c → ¬t ∣ w := by
    intro t ht tc d
    rcases ht.dvd_mul.mp d with dyadic | ordinary
    · have same := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow dyadic)
      exact odd.not_two_dvd_nat (same ▸ tc)
    · obtain ⟨p,hp,div⟩ := (ht.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp ordinary
      have same := (Nat.prime_dvd_prime_iff_eq ht (primes p hp).1).mp div
      exact (primes p hp).2 (dvd_mul_of_dvd_right (same ▸ tc) _)
  have positive_shift (p : ℕ) (_ : p∈S) : 1+p≠0 := by omega
  have split := gcd_partition (S:=S) (f:=fun p : ℕ => 1+p) (c:=c) (u:=u) (w:=w)
    hc hu nonzero positive_shift (by simpa only using eq) outside
  calc
    c / c.gcd u = (c.gcd u * (∏ p∈S, c.gcd (1+p))) / c.gcd u :=
      congrArg (fun x => x / c.gcd u) split.symm
    _ = _ := Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc))

theorem fork_prime_divides_residual {c a u t q : ℕ} {S : Finset ℕ} (hc : c≠0) (odd : Odd c)
    (hu : u≠0) (primes : ∀ p∈S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : u*(∏ p∈S, (1+p)) = (2*(2^a*c))*(∏ p∈S, p))
    (hq : q∈S) (tc : t∣c) (tq : t∣1+q) : t ∣ c / c.gcd u := by
  rw [ordinary_successor_budget hc odd hu primes balance]
  exact (Nat.dvd_gcd tc tq).trans (Finset.dvd_prod_of_mem (fun s => c.gcd (1+s)) hq)

end UnitaryForkBudget

#print axioms UnitaryForkBudget.ordinary_successor_budget
#print axioms UnitaryForkBudget.fork_prime_divides_residual

open Finset
namespace UnitaryForkBudget

/-- The number of distinct successors charging any odd prime of c is
logarithmically bounded by the part of c left after u. -/
theorem fork_count {c a u : ℕ} {S Q : Finset ℕ} (hc : c≠0) (odd : Odd c)
    (hu : u≠0) (primes : ∀ p∈S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : u*(∏ p∈S, (1+p)) = (2*(2^a*c))*(∏ p∈S, p)) (subset : Q⊆S)
    (charged : ∀ q∈Q, ∃ t, t.Prime ∧ t∣c ∧ t∣1+q) : 3^Q.card ≤ c / c.gcd u := by
  have pos (s : ℕ) : 0<c.gcd (1+s) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc)
  calc
    3^Q.card = ∏ _q∈Q, (3 : ℕ) := by simp
    _ ≤ ∏ q∈Q, c.gcd (1+q) := by
      apply Finset.prod_le_prod'
      intro q hq
      obtain ⟨t,pr,tc,tq⟩ := charged q hq
      have ne : t≠2 := fun h => odd.not_two_dvd_nat (h ▸ tc)
      have lo := pr.two_le
      have high := Nat.le_of_dvd (pos q) (Nat.dvd_gcd tc tq)
      omega
    _ ≤ ∏ q∈S, c.gcd (1+q) :=
      Finset.prod_le_prod_of_subset_of_one_le' subset (fun q _ _ => pos q)
    _ = _ := (ordinary_successor_budget hc odd hu primes balance).symm

theorem no_fork_when_exhausted {c a u t q : ℕ} {S : Finset ℕ} (hc : c≠0) (odd : Odd c)
    (hu : u≠0) (primes : ∀ p∈S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : u*(∏ p∈S, (1+p)) = (2*(2^a*c))*(∏ p∈S, p))
    (exhausted : c∣u) (hq : q∈S) (pr : t.Prime) (tc : t∣c) : ¬t∣1+q := by
  intro tq
  have divisor := fork_prime_divides_residual hc odd hu primes balance hq tc tq
  rw [Nat.gcd_eq_left exhausted,Nat.div_self (Nat.pos_of_ne_zero hc)] at divisor
  exact pr.ne_one (Nat.dvd_one.mp divisor)

end UnitaryForkBudget

#print axioms UnitaryForkBudget.fork_count
#print axioms UnitaryForkBudget.no_fork_when_exhausted
