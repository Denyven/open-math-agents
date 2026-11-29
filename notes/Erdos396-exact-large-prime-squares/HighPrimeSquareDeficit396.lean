import Mathlib

/-! Exact contribution of large prime squares to the repeated-prime deficit
in the step posed in #72706. The central binomial valuation is Kummer's
carry count. The count below includes positive multiples only. -/

open Finset
open scoped Classical
namespace RepeatSquare396

theorem no_carry_below_next_power {p n a : ℕ} (prime : p.Prime)
    (multiple : p^a ∣ n) (short : 2*n < p^(a+1)) :
    n.centralBinom.factorization p = 0 := by
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' prime (Nat.lt_succ_self (Nat.log p (n+n)))]
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro j _ carry
  by_cases low : j ≤ a
  · have dz := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p low).trans multiple)
    rw [dz, zero_add] at carry
    exact (Nat.not_le_of_gt (pow_pos prime.pos j)) carry
  · have large := Nat.pow_le_pow_right prime.pos (show a+1 ≤ j by omega)
    have bounded := Nat.mod_le n (p^j)
    omega

def primesAbove (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun p => p.Prime ∧ 2*N < p^3)

def multiples (N p : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun n => n ≠ 0 ∧ p^2 ∣ n)

private theorem product_above {p q N : ℕ} (le : p ≤ q) (pos : 1 ≤ q) (big : 2*N < p^3) :
    N < p^2*q^2 := by
  have qs : q ≤ q^2 := by nlinarith only [Nat.mul_le_mul_left q pos]
  have lift := Nat.mul_le_mul_left (p^2) (le.trans qs)
  rw [←pow_succ] at lift
  change p^3 ≤ p^2*q^2 at lift
  omega

theorem distinct_multiples (N : ℕ) :
    ((primesAbove N : Finset ℕ) : Set ℕ).PairwiseDisjoint (multiples N) := by
  intro p hp q hq ne
  obtain ⟨_,pp,pbig⟩ := mem_filter.mp hp
  obtain ⟨_,qp,qbig⟩ := mem_filter.mp hq
  apply Finset.disjoint_left.mpr
  intro n hn1 hn2
  obtain ⟨bound,nz,dp⟩ := mem_filter.mp hn1
  obtain ⟨_,_,dq⟩ := mem_filter.mp hn2
  have cop : Nat.Coprime p q := (Nat.coprime_primes pp qp).mpr ne
  have both : p^2*q^2 ∣ n := ((cop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd dp dq
  have small := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) both
  have inside := mem_range.mp bound
  rcases le_total p q with pq | qp'
  · have high := product_above pq qp.pos pbig
    omega
  · have high := product_above qp' pp.pos qbig
    rw [Nat.mul_comm] at high
    omega

theorem tail_characterization {n N : ℕ} (nz : n ≠ 0) (le : n ≤ N) :
    n ∈ (primesAbove N).biUnion (multiples N) ↔
      ∃ p, p.Prime ∧ 2*N < p^3 ∧
        2 ≤ n.factorization p ∧ n.centralBinom.factorization p < n.factorization p := by
  constructor
  · intro yes
    obtain ⟨p,hp,dvd⟩ := mem_biUnion.mp yes
    obtain ⟨_,pp,cap⟩ := mem_filter.mp hp
    have div := (mem_filter.mp dvd).2.2
    have need := (pp.pow_dvd_iff_le_factorization nz).mp div
    have zero := no_carry_below_next_power pp div (show 2*n < p^(2+1) by change 2*n < p^3; omega)
    exact ⟨p,pp,cap,need,by omega⟩
  · rintro ⟨p,pp,large,need,_⟩
    have div : p^2 ∣ n := (pp.pow_dvd_iff_le_factorization nz).mpr need
    have inside := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) ((dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans div)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),pp,large⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),nz,div⟩⟩

/-- No two of the large primes contribute the same exceptional integer. -/
theorem exact_tail_count (N : ℕ) :
    ((primesAbove N).biUnion (multiples N)).card = ∑ p∈primesAbove N, N/p^2 := by
  rw [card_biUnion (distinct_multiples N)]
  apply sum_congr rfl
  intro p _
  exact Nat.card_multiples' N (p^2)

end RepeatSquare396
#print axioms RepeatSquare396.no_carry_below_next_power
#print axioms RepeatSquare396.tail_characterization
#print axioms RepeatSquare396.exact_tail_count
