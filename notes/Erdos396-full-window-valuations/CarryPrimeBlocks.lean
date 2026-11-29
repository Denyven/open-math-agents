import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
namespace Erdos396Cofactors

/-- Count primes in a dyadic block by weighting every prime in its primorial. -/
theorem dyadic_prime_card {Q : Finset ℕ} {j : ℕ}
    (data : ∀ p∈Q,p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1)) : j*Q.card ≤ 4*2^j := by
  let top := 2^(j+1)
  have sub : Q ⊆ (range (top+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨pr,_,less⟩ := data p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt less),pr⟩
  have prod : (∏p∈Q,p) ≤ primorial top := Finset.prod_le_prod_of_subset_of_one_le' sub
    (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
  have bound : (2^j)^Q.card ≤ ∏p∈Q,p := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod' (fun p hp => (data p hp).2.1)
  have exp : 2^(j*Q.card) ≤ 2^(4*2^j) := calc
    _ = (2^j)^Q.card := pow_mul .. 
    _ ≤ 4^top := (bound.trans prod).trans (primorial_le_four_pow top)
    _ = (2^2)^top := rfl
    _ = 2^(4*2^j) := by rw [←pow_mul]; dsimp [top]; rw [pow_succ]; ring_nf
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp exp

/-- The count of the chosen primes and the individual losses combine without summing rational numbers. -/
theorem dyadic_weighted_loss {Q : Finset ℕ} {F : ℕ → ℕ} {A j T : ℕ}
    (data : ∀ p∈Q,p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1))
    (localBound : ∀ p∈Q,(A*p)*F p≤T) : (A*j)*(∑p∈Q,F p) ≤ 4*T := by
  have point (p : ℕ) (hp : p∈Q) : (A*2^j)*F p≤T :=
    (Nat.mul_le_mul_right (F p) (Nat.mul_le_mul_left A (data p hp).2.1)).trans (localBound p hp)
  have mass : (A*2^j)*(∑p∈Q,F p)≤Q.card*T := calc
    _ = ∑p∈Q,(A*2^j)*F p := Finset.mul_sum ..
    _ ≤ ∑_p∈Q,T := Finset.sum_le_sum point
    _ = _ := by simp
  have size := dyadic_prime_card data
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0<2) j)
  calc
    (2^j)*((A*j)*(∑p∈Q,F p)) = j*((A*2^j)*(∑p∈Q,F p)) := by ring
    _ ≤ j*(Q.card*T) := Nat.mul_le_mul_left j mass
    _ = (j*Q.card)*T := by ring
    _ ≤ (4*2^j)*T := Nat.mul_le_mul_right T size
    _ = (2^j)*(4*T) := by ring

/-- Cost of an adaptively deeper check for small primes inside a fixed power-size cutoff. -/
theorem dyadic_depth_budget {j J H : ℕ} (pj : 0<j) (lt : j<J) :
    (j+1)*(2*(H+(J/j+1))+1) ≤ (2*H+9)*J := by
  let s := J/j+1
  have qmul := Nat.div_mul_le_self J j
  have jbound : j*s ≤ 2*J := by
    dsimp [s]
    rw [Nat.mul_add,mul_one,Nat.mul_comm j (J/j)]
    omega
  have pair : (j+1)*s ≤ 4*J := calc
    _ ≤ (2*j)*s := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(j*s) := by ring
    _ ≤ 2*(2*J) := Nat.mul_le_mul_left 2 jbound
    _ = _ := by ring
  calc
    _ = (j+1)*(2*H+1) + 2*((j+1)*s) := by dsimp [s]; ring
    _ ≤ J*(2*H+1) + 2*(4*J) := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left 2 pair)
    _ = _ := by ring

end Erdos396Cofactors
#print axioms Erdos396Cofactors.dyadic_weighted_loss
#print axioms Erdos396Cofactors.dyadic_depth_budget
