import CarryPolynomialBand
import CarryHigherCutoff

open Finset
namespace Erdos396Cofactors

/-- A polynomial prefix length in C suffices to restore all primes through C at cost T/V. -/
theorem restore_polynomial_prime_band {k B C M T V : ℕ} {X : Finset ℕ}
    (base : 2*k+2≤B) (pos : 0<C) (large : k+1<M)
    (factors : ∀ p : ℕ, p.Prime → p∣M → p≤B)
    (length : (2*C)^(bandPower k V) ≤ T) (sub : X⊆range T)
    (difference : ∀ t∈X, tailCarries k M C t ∧ ¬tailCarries k M B t) :
    V*X.card≤T := by
  classical
  let Q := (Ioc B C).filter Nat.Prime
  have data (p : ℕ) (hp : p∈Q) : p.Prime ∧ 2*k+2 < p ∧ ¬p∣M ∧ p≤C := by
    obtain ⟨iv,pr⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp iv
    exact ⟨pr,by omega,fun bad => (Nat.not_le_of_gt lo) (factors p pr bad),hi⟩
  apply polynomial_prime_band (M:=M) (shift:=M-1) (Q:=Q) pos length data sub
  intro t ht
  obtain ⟨tail,fail⟩ := difference t ht
  dsimp only [tailCarries] at fail tail
  push Not at fail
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

/-- Recover the full sub-square carry condition from the tail after removing at most
T/(2cd) starts. The cutoff can be a positive power of T for every fixed k, c, and d. -/
theorem compare_power_tail {k B C M T c d : ℕ} (base : 2*k+2 ≤ B) (pos : 0 < C)
    (large : k+1 < M) (factors : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (period : (2*C)^(bandPower k (2*c*d)) ≤ T) (pd : 0 < d)
    (density : T ≤ d * (smoothStarts k B M T).card)
    (tail : (smoothStarts k B M T).card ≤ c * (passingStarts k B M T C).card) :
    (smoothStarts k B M T).card ≤ (2*c) * (passingStarts k B M T B).card := by
  classical
  let G := passingStarts k B M T C
  let F := passingStarts k B M T B
  let E := G \ F
  have sub : E ⊆ range T :=
    (Finset.sdiff_subset : E ⊆ G).trans (Finset.filter_subset _ _)
  have difference (t : ℕ) (ht : t ∈ E) : tailCarries k M C t ∧ ¬tailCarries k M B t := by
    obtain ⟨hg,hf⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨htT,sm,high⟩ := Finset.mem_filter.mp (show t ∈ G from hg)
    exact ⟨high,fun full => hf (Finset.mem_filter.mpr ⟨htT,sm,full⟩)⟩
  have error := restore_polynomial_prime_band base pos large factors period sub difference
  have incl : G ⊆ F ∪ E := by
    intro t ht
    by_cases hf : t ∈ F
    · exact Finset.mem_union_left _ hf
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht,hf⟩)
  exact absorb_relative_error pd density tail
    ((Finset.card_le_card incl).trans (Finset.card_union_le _ _))
    error

end Erdos396Cofactors
#print axioms Erdos396Cofactors.restore_polynomial_prime_band
#print axioms Erdos396Cofactors.compare_power_tail
