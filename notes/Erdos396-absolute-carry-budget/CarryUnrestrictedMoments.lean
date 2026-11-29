import CarryTailMultiplicity
import CarryTailMoments
import CarryPolynomialBand

/-! Count every obstructing prime in the full backwards-shift sieve, including primes
whose square exceeds twice the current entry. -/

open Finset
open scoped Classical
namespace CarryTail

def fullPass (k C n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → C<p → ∀ i≤k, p∣n-i →
    ∃ j : ℕ, 2≤j ∧ p^j≤2*(n%p^j)

noncomputable def fullBad (k C n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun p => p.Prime ∧ C<p ∧ (∃ i≤k, p∣n-i) ∧
    ∀ j : ℕ, 2≤j → 2*(n%p^j)<p^j)

theorem full_zero {k C n : ℕ} (pos : k<n) :
    (fullBad k C n).card=0 ↔ fullPass k C n := by
  constructor
  · intro none p prime cutoff i hi divides
    by_contra! fails
    have bound := Nat.le_of_dvd (show 0<n-i by omega) divides
    have inside : p∈fullBad k C n :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),prime,cutoff,⟨i,hi,divides⟩,fails⟩
    rw [Finset.card_eq_zero.mp none] at inside
    exact Finset.notMem_empty _ inside
  · intro survive
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p inside
    obtain ⟨_,prime,cutoff,⟨i,hi,divides⟩,fails⟩ := mem_filter.mp inside
    obtain ⟨j,hj,yes⟩ := survive p prime cutoff i hi divides
    exact (not_lt_of_ge yes) (fails j hj)

/-- Every divisor of every shifted entry is tested in this exact moment formula. -/
theorem full_moments {k K M T : ℕ} (hk : 0<K) (hm : k+1<M)
    (large : max (M*2^K) ((2*(M*2^K))^K) ≤ T) :
    let C := Nat.findGreatest (fun x : ℕ => (2*x)^K≤T) T
    ((((range T).filter (fun t => fullPass k C (M*(t+1)-1))).card : ℤ)) =
    ∑ j∈range ((k+1)*K+1), (-1:ℤ)^j *
      ∑ t∈range T, ((fullBad k C (M*(t+1)-1)).card.choose j : ℤ) := by
  let C := Nat.findGreatest (fun x : ℕ => (2*x)^K≤T) T
  let b := fun t => (fullBad k C (M*(t+1)-1)).card
  have cap : ∀ t∈range T, b t ≤ (k+1)*K := by
    intro t ht
    apply tail_multiplicity hk hm large (mem_range.mp ht) (fullBad k C (M*(t+1)-1))
    intro p hp
    obtain ⟨_,prime,above,source,_⟩ := mem_filter.mp hp
    exact ⟨prime,above,source⟩
  have eq : (range T).filter (fun t => fullPass k C (M*(t+1)-1)) =
      (range T).filter (fun t => b t=0) := by
    ext t
    have start : M≤M*(t+1) := Nat.le_mul_of_pos_right M (by omega)
    have pos : k<M*(t+1)-1 := by omega
    simp only [mem_filter,b,full_zero pos]
  change (((range T).filter (fun t => fullPass k C (M*(t+1)-1))).card : ℤ) =
    ∑ j∈range ((k+1)*K+1), (-1:ℤ)^j * ∑ t∈range T, ((b t).choose j : ℤ)
  rw [eq]
  exact survivors_by_moments cap

/-- Restoring all the lower primes costs at most T/V even without any square-smoothness
hypothesis on the source starts. -/
theorem full_restore {k B C M T V : ℕ} {X : Finset ℕ}
    (base : 2*k+2≤B) (pos : 0<C) (large : k+1<M)
    (factors : ∀ p : ℕ, p.Prime → p∣M → p≤B)
    (length : (2*C)^(Erdos396Cofactors.bandPower k V)≤T)
    (sub : X⊆range T)
    (diff : ∀ t∈X, fullPass k C (M*(t+1)-1) ∧ ¬fullPass k B (M*(t+1)-1)) :
    V*X.card≤T := by
  classical
  let Q := (Ioc B C).filter Nat.Prime
  have data (p : ℕ) (hp : p∈Q) : p.Prime ∧ 2*k+2<p ∧ ¬p∣M ∧ p≤C := by
    obtain ⟨iv,pr⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp iv
    exact ⟨pr,by omega,fun bad => (Nat.not_le_of_gt lo) (factors p pr bad),hi⟩
  apply Erdos396Cofactors.polynomial_prime_band (M:=M) (shift:=M-1) (Q:=Q) pos length data sub
  intro t ht
  obtain ⟨pass,fail⟩ := diff t ht
  unfold fullPass at fail
  push Not at fail
  obtain ⟨p,prime,above,i,ik,divides,miss⟩ := fail
  have pc : p≤C := by
    by_contra! beyond
    obtain ⟨j,hj,yes⟩ := pass p prime beyond i ik divides
    exact (not_lt_of_ge yes) (miss j hj)
  have eq : M*(t+1)-1=M*t+(M-1) := by rw [Nat.mul_succ]; omega
  have ilt : i<p := by omega
  have ile : i≤M*(t+1)-1 := by
    have := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    omega
  have same : i ≡ M*(t+1)-1 [MOD p] := (Nat.modEq_iff_dvd' ile).mpr divides
  change i%p=(M*(t+1)-1)%p at same
  rw [Nat.mod_eq_of_lt ilt,eq] at same
  refine ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,pc⟩,prime⟩,by omega,?_⟩
  intro j hj
  simpa only [eq] using miss j hj

end CarryTail
#print axioms CarryTail.full_moments
#print axioms CarryTail.full_restore

