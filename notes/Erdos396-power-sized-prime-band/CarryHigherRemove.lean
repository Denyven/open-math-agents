import CarryHigherBand
import CarryHigherRelative

open Finset
namespace Erdos396Cofactors

/-- The higher-carry condition on primes above a chosen threshold, at the exact starts of #68441 H2. -/
def tailCarries (k M threshold t : ℕ) : Prop :=
  let n := M*(t+1)-1
  ∀ p : ℕ, p.Prime → threshold < p → p^2 ≤ n → ∀ i≤k, p∣n-i →
    ∃ j : ℕ, 2≤j ∧ p^j ≤ 2*(n%p^j)

/-- Restoring all primes from B through a moving cutoff C loses at most T/C indices. -/
theorem restore_prime_band {k B C M T : ℕ} {X : Finset ℕ}
    (base : 2*k+2≤B) (pos : 0<C) (large : k+1<M)
    (factors : ∀ p : ℕ, p.Prime → p∣M → p≤B)
    (length : bandPeriod k C ≤ T) (sub : X⊆range T)
    (difference : ∀ t∈X, tailCarries k M C t ∧ ¬tailCarries k M B t) :
    C*X.card≤T := by
  classical
  let Q := (Ioc B C).filter Nat.Prime
  have data (p : ℕ) (hp : p∈Q) : p.Prime ∧ 2*k+2 < p ∧ ¬p∣M ∧ p≤C := by
    obtain ⟨iv,pr⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp iv
    exact ⟨pr,by omega,fun bad => (Nat.not_le_of_gt lo) (factors p pr bad),hi⟩
  apply quantitative_prime_band (M:=M) (shift:=M-1) (Q:=Q) pos length data sub
  intro t ht
  obtain ⟨tail,fail⟩ := difference t ht
  dsimp only [tailCarries] at fail tail
  push_neg at fail
  obtain ⟨p,prime,above,inside,i,ik,div,quiet⟩ := fail
  have pc : p≤C := by
    by_contra! beyond
    obtain ⟨j,jlow,test⟩ := tail p prime beyond inside i ik div
    exact (Nat.not_lt_of_ge test) (quiet j jlow)
  have eq : M*(t+1)-1=M*t+(M-1) := by rw [Nat.mul_succ]; omega
  have ilt : i<p := by omega
  have ile : i≤M*(t+1)-1 := by
    have m := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    omega
  have same : i ≡ M*(t+1)-1 [MOD p] := (Nat.modEq_iff_dvd' ile).mpr div
  change i%p=(M*(t+1)-1)%p at same
  rw [Nat.mod_eq_of_lt ilt,eq] at same
  refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,pc⟩,prime⟩,?_⟩
  refine ⟨by omega,?_⟩
  intro j hj
  simpa only [eq] using quiet j hj

end Erdos396Cofactors
#print axioms Erdos396Cofactors.restore_prime_band
