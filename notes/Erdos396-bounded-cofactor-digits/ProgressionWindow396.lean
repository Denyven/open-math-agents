import RepeatedPrimeLog396
import PairedEndpointShift396

/-! Transport the repeated-prime bound through all offsets of a fixed
progression, and compare prime multiplicities at the relevant endpoints.
The repeated-prime estimate is independently proved in RepeatedPrimeLog396.
Pixelstorm44 stated that step in #72706 and RGerhardt-Pressmind submitted its
checked disjoint-block proof in #91016. The endpoint shift follows Pomerance,
Divisors of the Middle Binomial Coefficient, Theorem 4, and Dehorty. -/

open Finset
open scoped Classical
namespace ProgressionWindow396

def exceptional (m : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ 2 ≤ m.factorization p ∧
    m.centralBinom.factorization p < m.factorization p

/-- All offsets in a fixed window retain every inverse logarithmic saving. -/
theorem progression_deficits {M k : ℕ} (wide : k+1 < M) (e A : ℕ) :
    ∃ J : ℕ, ∀ N ≥ J,
      (A*(Nat.log 2 (N+2))^e)*
        ((range N).filter (fun t => ∃ i ≤ k, exceptional (M*(t+1)-1-i))).card ≤ N := by
  have pos : 0 < M := by omega
  obtain ⟨J,rate⟩ := RepeatCarry396.polylog_deficit e (M*A*(k+1))
  refine ⟨J,?_⟩
  intro N late
  have grows := Nat.le_mul_of_pos_left N pos
  obtain ⟨b,price,contains⟩ := rate (M*N) (late.trans grows)
  let sites (i : ℕ) := (range N).filter (fun t => exceptional (M*(t+1)-1-i))
  let E := (range N).filter (fun t => ∃ i ≤ k, exceptional (M*(t+1)-1-i))
  have bound (i : ℕ) (hi : i ∈ range (k+1)) : (sites i).card ≤ b.card := by
    have ii := mem_range.mp hi
    have offset (t : ℕ) : M*(t+1)-1-i = M*t+(M-1-i) := by rw [Nat.mul_succ]; omega
    apply card_le_card_of_injOn (fun t : ℕ => M*t+(M-1-i))
    · intro t ht
      obtain ⟨inside,p,prime,need,short⟩ := mem_filter.mp ht
      have fit := Nat.mul_le_mul_left M (show t+1 ≤ N from mem_range.mp inside)
      rw [Nat.mul_succ] at fit
      rw [offset t] at need short
      have cap : M*t+(M-1-i) < M*N := by omega
      exact contains (M*t+(M-1-i)) cap p prime need short
    · intro x _ y _ eq
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel eq)
  have subset : E ⊆ (range (k+1)).biUnion sites := by
    intro t ht
    obtain ⟨inside,i,hi,hit⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨inside,hit⟩⟩
  have size : E.card ≤ (k+1)*b.card := calc
    _ ≤ ((range (k+1)).biUnion sites).card := card_le_card subset
    _ ≤ ∑ i∈range (k+1),(sites i).card := card_biUnion_le
    _ ≤ ∑ _i∈range (k+1),b.card := sum_le_sum bound
    _ = _ := by simp
  have logs : (Nat.log 2 (N+2))^e ≤ (Nat.log 2 (M*N+2))^e :=
    Nat.pow_le_pow_left (Nat.log_mono_right (Nat.add_le_add_right grows 2)) e
  have scaled : M*((A*(Nat.log 2 (N+2))^e)*E.card) ≤ M*N := calc
    _ ≤ M*((A*(Nat.log 2 (M*N+2))^e)*((k+1)*b.card)) :=
      Nat.mul_le_mul_left M (Nat.mul_le_mul (Nat.mul_le_mul_left A logs) size)
    _ = ((M*A*(k+1))*(Nat.log 2 (M*N+2))^e)*b.card := by ring
    _ ≤ _ := price
  exact Nat.le_of_mul_le_mul_left scaled pos

theorem shifted_supply {p n i : ℕ} (prime : p.Prime) (inside : i ≤ n)
    (high : 2*i < p) (divides : p ∣ n-i) :
    n.centralBinom.factorization p = (n-i).centralBinom.factorization p := by
  obtain ⟨q,eq⟩ := divides
  have align : n=p*q+i := by omega
  rw [eq,align]
  simpa only [Nat.add_zero] using
    (Paired396Valuation.Paired.shifted_binomial_valuation prime q 0 i (by simpa only [Nat.zero_add] using high))

theorem unique_site {p n i j k : ℕ} (start : k ≤ n) (large : k < p) (hi : i ≤ k) (hj : j ≤ k)
    (one : p ∣ n-i) (two : p ∣ n-j) : i=j := by
  have ai : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' (hi.trans start)).mpr one
  have aj : j ≡ n [MOD p] := (Nat.modEq_iff_dvd' (hj.trans start)).mpr two
  change i%p=n%p at ai
  change j%p=n%p at aj
  rw [Nat.mod_eq_of_lt (hi.trans_lt large)] at ai
  rw [Nat.mod_eq_of_lt (hj.trans_lt large)] at aj
  exact ai.trans aj.symm

theorem carry_count {p : ℕ} (prime : p.Prime) (n : ℕ) :
    n.centralBinom.factorization p =
      ((Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j))).card := by
  simpa only [Nat.centralBinom,two_mul] using
    (Nat.factorization_choose' (n:=n) (k:=n) prime (Nat.lt_succ_of_le (Nat.log_le_self p (n+n))))

/-- A single copy at each entry suffices for the full valuation away from
the repeated-prime exceptions. The comparison uses the binomial at n. -/
theorem recover_window {n k p : ℕ} (start : k < n) (prime : p.Prime) (large : 2*(k+1) < p)
    (single : ∀ i ≤ k, p ∣ n-i → p ∣ (n-i).centralBinom)
    (clean : ∀ i ≤ k, ¬exceptional (n-i)) :
    ∑ i∈range (k+1),(n-i).factorization p ≤
      ((Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j))).card := by
  rw [←carry_count prime n]
  by_cases any : ∃ i ≤ k, p ∣ n-i
  · obtain ⟨i,hi,dvd⟩ := any
    rw [sum_eq_single i]
    · rw [shifted_supply prime (by omega) (by omega) dvd]
      by_contra! miss
      have one := (prime.dvd_iff_one_le_factorization (Nat.centralBinom_pos (n-i)).ne').mp (single i hi dvd)
      exact clean i hi ⟨p,prime,by omega,miss⟩
    · intro j hj ne
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun d => ne (unique_site start.le (by omega) (by have := mem_range.mp hj; omega) hi d dvd)
    · intro outside
      exact (outside (mem_range.mpr (by omega))).elim
  · have all_zero (i : ℕ) (hi : i∈range (k+1)) : (n-i).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun d => any ⟨i,by have := mem_range.mp hi; omega,d⟩)
    rw [sum_eq_zero all_zero]
    exact Nat.zero_le _

end ProgressionWindow396
#print axioms ProgressionWindow396.progression_deficits
#print axioms ProgressionWindow396.recover_window
