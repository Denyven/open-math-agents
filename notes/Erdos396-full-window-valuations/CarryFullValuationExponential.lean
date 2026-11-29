import CarryWindowRepeatedValuations
import CarryCentralWindowExponential

/-! Full prime-power deficits for every fixed descending window, including all repeated
prime divisors. The cutoff-depth error decreases exponentially on long prefixes. -/
open Finset
open scoped Classical
namespace CarryWindowValuation

/-- Having every prime divisor of the window represented but missing the full product
has zero upper natural density. -/
theorem radical_full_gap (w : ℕ) (hw : 0<w) :
    Thin (fun n => w≤n ∧
      (∀ p : ℕ, p.Prime → p∣n.descFactorial w → p∣n.centralBinom) ∧
      ¬n.descFactorial w∣n.centralBinom) := by
  intro C
  obtain ⟨L,rare⟩ := repeated_window_deficit w hw C
  refine ⟨L,?_⟩
  intro N hn
  let G := (range N).filter (fun n => w≤n ∧
    (∀ p : ℕ, p.Prime → p∣n.descFactorial w → p∣n.centralBinom) ∧ ¬n.descFactorial w∣n.centralBinom)
  let R := (range N).filter (fun n => w≤n ∧ ∃ p : ℕ, p.Prime ∧ p∣n.centralBinom ∧
    n.centralBinom.factorization p<(n.descFactorial w).factorization p)
  have cover : G⊆R := by
    intro n h
    obtain ⟨inside,start,all,miss⟩ := mem_filter.mp h
    have nz := (Nat.descFactorial_pos.mpr start).ne'
    have cz := (Nat.centralBinom_pos n).ne'
    have exceeds : ∃ p, n.centralBinom.factorization p < (n.descFactorial w).factorization p := by
      by_contra! none
      exact miss ((Nat.factorization_le_iff_dvd nz cz).mp none)
    obtain ⟨p,fail⟩ := exceeds
    have positive : 0<(n.descFactorial w).factorization p := by omega
    have prime : p.Prime := by
      by_contra np
      exact positive.ne' (Nat.factorization_eq_zero_of_not_prime _ np)
    exact mem_filter.mpr ⟨inside,start,p,prime,all p prime (Nat.dvd_of_factorization_pos positive.ne'),fail⟩
  have bound : C*R.card≤N := by dsimp only [R]; exact same_filter_bound (rare N hn)
  exact same_filter_bound ((Nat.mul_le_mul_left C (Finset.card_le_card cover)).trans bound)

/-- All valuation deficits, including insufficient positive multiplicity, satisfy an
exponential cutoff estimate for each fixed window on all sufficiently long prefixes. -/
theorem full_window_exponential (k h d : ℕ)
    (depth : 4*(h+1+Nat.clog 2 (k+1))+30≤d) :
    ∃ L : ℕ, ∀ N≥L, 2^h*((range N).filter (fun n => k+1≤n ∧ ∃ p : ℕ,
      p.Prime ∧ p^d≤N ∧ n.centralBinom.factorization p<(n.descFactorial (k+1)).factorization p)).card≤N := by
  obtain ⟨L,price⟩ := repeated_window_deficit (k+1) (Nat.succ_pos k) (2*(2^h))
  refine ⟨L,?_⟩
  intro N hn
  let A := (range N).filter (fun n => k+1≤n ∧ ∃ p : ℕ, p.Prime ∧ p^d≤N ∧
    p∣n.descFactorial (k+1) ∧ ¬p∣n.centralBinom)
  let R := (range N).filter (fun n => k+1≤n ∧ ∃ p : ℕ, p.Prime ∧ p∣n.centralBinom ∧
    n.centralBinom.factorization p<(n.descFactorial (k+1)).factorization p)
  let U := (range N).filter (fun n => k+1≤n ∧ ∃ p : ℕ, p.Prime ∧ p^d≤N ∧
    n.centralBinom.factorization p<(n.descFactorial (k+1)).factorization p)
  have zero : (2*(2^h))*A.card≤N := by
    simpa only [pow_succ'] using Erdos396Cofactors.central_window_exponential k (h+1) d N depth
  have cover : U⊆A∪R := by
    intro n hn
    obtain ⟨inside,start,p,pr,limit,fail⟩ := mem_filter.mp hn
    by_cases has : p∣n.centralBinom
    · exact mem_union_right _ (mem_filter.mpr ⟨inside,start,p,pr,has,fail⟩)
    · have positive : 0<(n.descFactorial (k+1)).factorization p := by omega
      exact mem_union_left _ (mem_filter.mpr
        ⟨inside,start,p,pr,limit,Nat.dvd_of_factorization_pos positive.ne',has⟩)
  have repeated : (2*(2^h))*R.card≤N := by
    dsimp only [R]
    exact same_filter_bound (price N hn)
  exact same_filter_bound (double_bound ((Finset.card_le_card cover).trans (Finset.card_union_le _ _)) zero repeated)

/-- For eighteen consecutive entries the explicit threshold is 4h+54 for the full valuation test. -/
theorem eighteen_full_window (h d : ℕ) (depth : 4*h+54≤d) :
    ∃ L : ℕ, ∀ N≥L, 2^h*((range N).filter (fun n => 18≤n ∧ ∃ p : ℕ,
      p.Prime ∧ p^d≤N ∧ n.centralBinom.factorization p<(n.descFactorial 18).factorization p)).card≤N := by
  apply full_window_exponential 17 h d
  have width : Nat.clog 2 (17+1)=5 := by decide
  rw [width]
  omega

end CarryWindowValuation
#print axioms CarryWindowValuation.radical_full_gap
#print axioms CarryWindowValuation.full_window_exponential
#print axioms CarryWindowValuation.eighteen_full_window
