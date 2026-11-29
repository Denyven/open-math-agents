import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

open Finset
namespace CarryTail

/-- With the largest cutoff whose Kth power fits, each positive shifted entry
has at most K prime factors larger than the cutoff once T is large compared with M. -/
theorem cutoff_controls_size {K M T : ℕ} (hk : 0<K) (hm : 0<M)
    (large : max (M*2^K) ((2*(M*2^K))^K) ≤ T) :
    let C := Nat.findGreatest (fun x : ℕ => (2*x)^K≤T) T
    M*T < (C+1)^(K+1) := by
  let C := Nat.findGreatest (fun x : ℕ => (2*x)^K≤T) T
  change M*T < (C+1)^(K+1)
  have low : M*2^K ≤ C :=
    Nat.le_findGreatest (P:=fun x : ℕ => (2*x)^K≤T)
      ((le_max_left _ _).trans large) ((le_max_right _ _).trans large)
  have next : T < (2*(C+1))^K := by
    by_contra! fits
    have small : C+1 ≤ (2*(C+1))^K := calc
      C+1 ≤ 2*(C+1) := by omega
      _ = (2*(C+1))^1 := (pow_one _).symm
      _ ≤ (2*(C+1))^K := Nat.pow_le_pow_right (by omega) hk
    have imp := Nat.le_findGreatest (P:=fun x : ℕ => (2*x)^K≤T) (small.trans fits) fits
    change C+1≤C at imp
    omega
  calc M*T < M*((2*(C+1))^K) := Nat.mul_lt_mul_of_pos_left next hm
       _ = (M*2^K)*(C+1)^K := by rw [mul_pow]; ac_rfl
       _ ≤ (C+1)*(C+1)^K := Nat.mul_le_mul_right _ (by omega)
       _ = (C+1)^(K+1) := by rw [pow_succ]; ac_rfl

theorem large_prime_card {n C K : ℕ} (hn : 0<n) (cap : n<(C+1)^(K+1)) :
    (n.primeFactors.filter (fun p => C<p)).card ≤ K := by
  let P := n.primeFactors.filter (fun p => C<p)
  change P.card ≤ K
  have sub : P ⊆ n.primeFactors := Finset.filter_subset _ _
  have divides := (Finset.prod_dvd_prod_of_subset P n.primeFactors (fun p => p) sub).trans
    (Nat.prod_primeFactors_dvd n)
  have productLow : (C+1)^P.card ≤ ∏ p ∈ P,p := by
    have point : ∀ p∈P, C+1≤p := fun p hp => (mem_filter.mp hp).2
    simpa only [Finset.prod_const] using (Finset.prod_le_prod' point)
  by_contra! many
  have power : (C+1)^(K+1) ≤ (C+1)^P.card := Nat.pow_le_pow_right (by omega) many
  exact (not_le_of_gt cap) (power.trans (productLow.trans (Nat.le_of_dvd hn divides)))

/-- Any selection of large prime obstructions in a window of k+1 consecutive shifts has
uniformly bounded multiplicity. Additional tests on these primes can be arbitrary. -/
theorem tail_multiplicity {k K M T t : ℕ} (hk : 0<K) (hm : k+1<M)
    (large : max (M*2^K) ((2*(M*2^K))^K) ≤ T) (ltT : t<T) (Q : Finset ℕ)
    (select : ∀ p∈Q, p.Prime ∧ Nat.findGreatest (fun x : ℕ => (2*x)^K≤T) T < p ∧
      ∃ i≤k, p ∣ M*(t+1)-1-i) :
    Q.card ≤ (k+1)*K := by
  classical
  let C := Nat.findGreatest (fun x : ℕ => (2*x)^K≤T) T
  let R := fun i => (M*(t+1)-1-i).primeFactors.filter (fun p => C<p)
  have gt0 : 0<M := by omega
  have size : M*T < (C+1)^(K+1) := cutoff_controls_size hk gt0 large
  have start : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (by omega)
  have finish := Nat.mul_le_mul_left M (show t+1≤T by omega)
  have pos : ∀ i≤k, 0<M*(t+1)-1-i := by intro i hi; omega
  have upper : ∀ i, M*(t+1)-1-i < (C+1)^(K+1) := by intro i; omega
  have sub : Q ⊆ (range (k+1)).biUnion R := by
    intro p hp
    obtain ⟨prime,above,i,hi,divides⟩ := select p hp
    apply mem_biUnion.mpr
    refine ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨?_,above⟩⟩
    exact Nat.mem_primeFactors.mpr ⟨prime,divides,(pos i hi).ne'⟩
  have all := Finset.card_biUnion_le_card_mul (range (k+1)) R K (by
    intro i hi
    have index : i≤k := by simpa using hi
    exact large_prime_card (pos i index) (upper i))
  simpa only [card_range] using (Finset.card_le_card sub).trans all

end CarryTail
#print axioms CarryTail.cutoff_controls_size
#print axioms CarryTail.tail_multiplicity

