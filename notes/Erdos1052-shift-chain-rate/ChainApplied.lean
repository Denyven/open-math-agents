import ChainRate
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

open Finset
namespace SimpleChainRate

/-- The loss of one at each link costs less than one thirty-first of the total product. -/
theorem endpoint_cost {L : ℕ} (f h : ℕ → ℕ) (primes : ∀ i ≤ L, (f i).Prime)
    (cost : ∀ i < L, 5 ≤ h i) (edges : ∀ i < L, 1+f i=2^(h i)*f (i+1)) :
    2^(∑i∈range L,h i)*(31*f L-1) ≤ 31*f 0-1 := by
  have each (i : ℕ) (hi : i<L) : 2^(h i)*(31*f (i+1)-1) ≤ 31*f i-1 := by
    have huge : 32≤2^(h i) := Nat.pow_le_pow_right (by decide : 0 < 2) (cost i hi)
    have e : 2^(h i)*(31*f (i+1))=31*(1+f i) := by
      rw [edges i hi]
      ring
    rw [Nat.mul_sub, e, Nat.mul_one]
    omega
  have partialGrowth (j : ℕ) (hj : j≤L) : 2^(∑i∈range j,h i)*(31*f j-1) ≤ 31*f 0-1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,pow_add,mul_assoc]
      exact (Nat.mul_le_mul_left _ (each j (by omega))).trans (ih (by omega))
  exact partialGrowth L le_rfl

/-- The endpoint grows at exponential rate at least 2^(11/2) per link, with explicit slack. -/
theorem endpoint_length {L : ℕ} (f h : ℕ → ℕ) (primes : ∀ i ≤ L, (f i).Prime)
    (cost : ∀ i < L, 5 ≤ h i) (edges : ∀ i < L, 1+f i=2^(h i)*f (i+1)) :
    2^(11*L)*(31*f L-1)^2 ≤ 2^32*(31*f 0-1)^2 := by
  let H := ∑i∈range L,h i
  have hc : 11*L≤2*H+32 := length_cost f h primes cost edges
  have ep : 2^H*(31*f L-1) ≤ 31*f 0-1 := endpoint_cost f h primes cost edges
  calc
    _ ≤ 2^(2*H+32)*(31*f L-1)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc)
    _ = 2^32*(2^H*(31*f L-1))^2 := by rw [pow_add, mul_comm 2 H, pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ep 2)

/-- Comparison of the path sum with the available valuation comes from the chain injection
in @Dolcruz's #73901. Each remaining support member also supplies at least one factor of 2. -/
theorem euler_cutoff {L : ℕ} (f : ℕ → ℕ) (S : Finset ℕ)
    (primes : ∀p∈S,p.Prime ∧ 3≤p) (members : ∀ i≤L,f i∈S)
    (chain : ∀i<L, 32∣1+f i ∧ ordCompl[2] (1+f i)=f (i+1))
    {a u : ℕ} (balance : u.factorization 2 + ∑p∈S,(1+p).factorization 2=a+1) :
    (9*L+2*S.card+2*u.factorization 2 ≤ 2*(a+1)+32) ∧
    (4*(a+1)≤17*L+4*S.card+4*u.factorization 2 → L≤64) ∧
    (4*(a+1)≤21*L+4*u.factorization 2 → L≤64) ∧
    2^(11*L)*(31*f L-1)^2≤2^32*(31*f 0-1)^2 := by
  let h := fun i => (1+f i).factorization 2
  have paths (i : ℕ) (hi : i≤L) : (f i).Prime := (primes _ (members i hi)).1
  have cost (i : ℕ) (hi : i<L) : 5≤h i :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+f i≠0)).mp (by simpa using (chain i hi).1)
  have edges (i : ℕ) (hi : i<L) : 1+f i=2^(h i)*f (i+1) := by
    rw [←(chain i hi).2]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have decreases (i : ℕ) (hi : i<L) : f (i+1)<f i := by
    have hpow : 32≤2^(h i) := Nat.pow_le_pow_right (by decide : 0<2) (cost i hi)
    have bound := Nat.mul_le_mul_right (f (i+1)) hpow
    rw [←edges i hi] at bound
    have ne := (primes _ (members (i+1) (by omega))).2
    omega
  have anti (i j : ℕ) (lt : i<j) (hi : j≤L) : f j<f i := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp lt) with eq|prior
      · subst i
        exact decreases _ (by omega)
      · exact (decreases _ (by omega)).trans (ih prior (by omega))
  have inj : Set.InjOn f (range L) := by
    intro i hi j hj eq
    have il : i<L := mem_range.mp hi
    have jl : j<L := mem_range.mp hj
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact absurd eq (ne_of_gt (anti i j lt (by omega)))
    · rfl
    · exact absurd eq (ne_of_lt (anti j i gt (by omega)))
  let T := (range L).image f
  have subset : T⊆S := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact members i (mem_range.mp hi).le
  have same : T.card=L := by simp [T, card_image_of_injOn inj]
  have valT : ∑p∈T,(1+p).factorization 2 = ∑i∈range L,h i := by
    unfold T h
    exact sum_image inj
  have low (p : ℕ) (hp : p∈S) : 1 ≤ (1+p).factorization 2 := by
    have odd := (primes p hp).1.odd_of_ne_two (by have := (primes p hp).2; omega)
    apply Nat.prime_two.factorization_pos_of_dvd (by omega)
    obtain ⟨t,ht⟩ := odd
    exact ⟨t+1,by omega⟩
  have rest : (S\T).card ≤ ∑p∈S\T,(1+p).factorization 2 := by
    calc
      _ = ∑_p∈S\T,1 := by simp
      _ ≤ _ := sum_le_sum fun p hp => low p (mem_sdiff.mp hp).1
  have counts := card_sdiff_add_card_eq_card subset
  have split := sum_sdiff subset (f:=fun p => (1+p).factorization 2)
  rw [valT] at split
  have bound := length_cost f h paths cost edges
  constructor
  · omega
  constructor
  · intro hbudget
    omega
  constructor
  · intro hbudget
    omega
  · exact endpoint_length f h paths cost edges

end SimpleChainRate

#print axioms SimpleChainRate.euler_cutoff
