import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1

/-! Counting prime factors outside a fixed set of simple primes. -/

namespace MixedCoreBudget
open ArithmeticFunction Finset
open scoped Classical

/-- Valuations left after counting the distinct simple divisors of each row
are exactly the core valuations of the product. -/
theorem surplus_eq {ι : Type*} (I : Finset ι) (S : Finset ℕ) (x : ι → ℕ) {c : ℕ}
    (hc : c ≠ 0) (hx : ∀ i ∈ I, x i ≠ 0)
    (prime : ∀ r ∈ S, Nat.Prime r) (outside : ∀ r ∈ S, ¬ r ∣ c)
    (balance : (∏ i ∈ I, x i) ∣ c * ∏ r ∈ S, r) :
    (∑ i ∈ I, (cardFactors (x i) - (S.filter (fun r => r ∣ x i)).card)) =
      ∑ r ∈ c.primeFactors, (∏ i ∈ I, x i).factorization r := by
  classical
  have prodN := Finset.prod_ne_zero_iff.mpr hx
  have prodS : (∏ r ∈ S, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r h => (prime r h).ne_zero
  have budget (r : ℕ) :
      (∑ i ∈ I, (x i).factorization r) ≤ c.factorization r + (if r ∈ S then 1 else 0) := by
    have h := (Nat.factorization_le_iff_dvd prodN (mul_ne_zero hc prodS)).mpr balance r
    rwa [Nat.factorization_prod_apply hx, Nat.factorization_mul hc prodS, Finsupp.add_apply,
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.factorization_prime_prod prime] at h
  have localBudget (i : ι) (hi : i ∈ I) (r : ℕ) :
      (x i).factorization r ≤ c.factorization r + (if r ∈ S then 1 else 0) :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le ((x j).factorization r)) hi).trans (budget r)
  have disj : Disjoint c.primeFactors S :=
    Finset.disjoint_left.mpr fun r hr hS => outside r hS (Nat.dvd_of_mem_primeFactors hr)
  have split (i : ι) (hi : i ∈ I) : cardFactors (x i) =
      (∑ r ∈ c.primeFactors, (x i).factorization r) + (S.filter (fun r => r ∣ x i)).card := by
    have supp : (x i).primeFactors ⊆ c.primeFactors ∪ S := by
      intro r hr
      by_contra absent
      have hnot := Finset.notMem_union.mp absent
      have bound := localBudget i hi r
      have z : c.factorization r = 0 := Finsupp.notMem_support_iff.mp hnot.1
      rw [z, if_neg hnot.2] at bound
      exact (Finsupp.mem_support_iff.mp hr) (Nat.eq_zero_of_le_zero bound)
    have simple : (∑ r ∈ S, (x i).factorization r) = (S.filter (fun r => r ∣ x i)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro r hr
      by_cases div : r ∣ x i
      · rw [if_pos div]
        have bound := localBudget i hi r
        rw [Nat.factorization_eq_zero_of_not_dvd (outside r hr),if_pos hr] at bound
        have pos := (prime r hr).factorization_pos_of_dvd (hx i hi) div
        omega
      · rw [if_neg div, Nat.factorization_eq_zero_of_not_dvd div]
    rw [cardFactors_eq_sum_factorization]
    change (∑ r ∈ (x i).primeFactors, (x i).factorization r) = _
    calc
      _ = ∑ r ∈ c.primeFactors ∪ S, (x i).factorization r := Finset.sum_subset supp
        (fun r _ h => Finsupp.notMem_support_iff.mp h)
      _ = _ := by rw [Finset.sum_union disj, simple]
  calc
    _ = ∑ i ∈ I, ∑ r ∈ c.primeFactors, (x i).factorization r := Finset.sum_congr rfl
      (fun i hi => by rw [split i hi]; omega)
    _ = ∑ r ∈ c.primeFactors, ∑ i ∈ I, (x i).factorization r := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun r _ => (Nat.factorization_prod_apply hx).symm)

/-- In a balanced unitary-perfect completion the sum of all these surpluses is
bounded by the number of prime factors of the fixed core, with multiplicity. -/
theorem shift_surplus {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∑ p ∈ S, (cardFactors (ordCompl[2] (1+p)) - (S.filter (fun r => r ∣ 1+p)).card)) ≤
      cardFactors c := by
  classical
  let x (p : ℕ) := ordCompl[2] (1+p)
  have hx (p : ℕ) (_ : p ∈ S) : x p ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)).ne'
  have hprime (p : ℕ) (h : p ∈ S) := (hp p h).1
  have outside (p : ℕ) (h : p ∈ S) : ¬ p ∣ c := fun d => (hp p h).2 (dvd_mul_of_dvd_right d _)
  have nz2 (p : ℕ) (h : p ∈ S) : p ≠ 2 := fun e =>
    (hp p h).2 (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have balance : (∏ p ∈ S, x p) ∣ c * ∏ p ∈ S, p := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.odd_balance_eq ha hc
      (fun p h => ⟨hprime p h,nz2 p h⟩) hbal]
    exact dvd_mul_left _ _
  have same (p : ℕ) : S.filter (fun r => r ∣ 1+p) = S.filter (fun r => r ∣ x p) := by
    apply Finset.filter_congr
    intro r hr
    exact ⟨fun d => Nat.dvd_ordCompl_of_dvd_not_dvd d
      (fun h => nz2 r hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime r hr)).mp h).symm),
      fun h => h.trans (Nat.ordCompl_dvd _ _)⟩
  have prodS : (∏ r ∈ S, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r h => (hprime r h).ne_zero
  have upper (r : ℕ) (hr : r ∈ c.primeFactors) :
      (∏ p ∈ S, x p).factorization r ≤ c.factorization r := by
    have h := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hx)
      (mul_ne_zero hc.pos.ne' prodS)).mpr balance r
    have ns : r ∉ S := fun hs => outside r hs (Nat.dvd_of_mem_primeFactors hr)
    rwa [Nat.factorization_mul hc.pos.ne' prodS, Finsupp.add_apply,
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.factorization_prime_prod hprime,if_neg ns, add_zero] at h
  calc
    _ = ∑ p ∈ S, (cardFactors (x p) - (S.filter (fun r => r ∣ x p)).card) :=
      Finset.sum_congr rfl (fun p _ => by rw [same p])
    _ = _ := surplus_eq S S x hc.pos.ne' hx hprime outside balance
    _ ≤ ∑ r ∈ c.primeFactors, c.factorization r := Finset.sum_le_sum upper
    _ = cardFactors c := cardFactors_eq_sum_factorization.symm

/-- Every two-child row of odd multiplicity at least three spends at least one
unit of core multiplicity. -/
theorem two_child_bound {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => 3 ≤ cardFactors (ordCompl[2] (1+p)) ∧
      (S.filter (fun r => r ∣ 1+p)).card = 2)).card ≤ cardFactors c := by
  classical
  have bound := shift_surplus ha hc hp hbal
  rw [Finset.card_filter]
  refine (Finset.sum_le_sum ?_).trans bound
  intro p _
  split_ifs with h
  · obtain ⟨h1,h2⟩ := h
    omega
  · exact Nat.zero_le _

end MixedCoreBudget


open ArithmeticFunction

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro c hc _
  refine ⟨cardFactors c,?_⟩
  intro a S
  dsimp only
  intro ha _ _ hp bal
  exact MixedCoreBudget.two_child_bound (by omega) hc hp bal
