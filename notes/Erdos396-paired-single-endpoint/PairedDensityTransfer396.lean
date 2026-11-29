import PairedEndpointShift396

/-! Comparing the two width-nine tests to one full width-eighteen test costs
a set of upper natural density zero. The comparison includes all small primes
in the width-eighteen divisibility. -/

open Finset
open scoped Classical
namespace Paired396Valuation.Paired

def single18 (m : ℕ) : Prop := 9 ≤ m ∧ (m+9).descFactorial 18 ∣ (m+9).centralBinom

private def smallBad (w n : ℕ) : Prop :=
  w ≤ n ∧ ∃ p<35, n.centralBinom.factorization p<(n.descFactorial w).factorization p

theorem equivalent_away {m : ℕ} (leftOK : ¬smallBad 9 m) (wholeOK : ¬smallBad 18 (m+9)) :
    full m ↔ single18 m := by
  constructor
  · rintro ⟨start,a,b⟩
    have top : 18 ≤ m+9 := by omega
    refine ⟨start,(Nat.factorization_prime_le_iff_dvd (Nat.descFactorial_pos.mpr top).ne'
      (Nat.centralBinom_pos _).ne').mp ?_⟩
    intro p prime
    by_cases high : 34<p
    · exact (paired_iff_one_endpoint prime high start).mp
        ⟨a p prime (by omega),b p prime (by omega)⟩
    · exact le_of_not_gt (fun fail => wholeOK ⟨top,p,by omega,fail⟩)
  · rintro ⟨start,divides⟩
    have top : 18 ≤ m+9 := by omega
    have supply := (Nat.factorization_prime_le_iff_dvd (Nat.descFactorial_pos.mpr top).ne'
      (Nat.centralBinom_pos _).ne').mpr divides
    have split : m.descFactorial 9 * (m+9).descFactorial 9 = (m+9).descFactorial 18 := by
      simpa only [Nat.add_sub_cancel,show 18-9=9 by decide] using
        (Nat.descFactorial_mul_descFactorial (n:=m+9) (k:=9) (m:=18) (by decide))
    have short : (m+9).descFactorial 9 ∣ (m+9).centralBinom := by
      rw [←split] at divides
      exact (dvd_mul_left _ _).trans divides
    refine ⟨start,?_,?_⟩
    · intro p prime _
      by_cases high : 34<p
      · exact ((paired_iff_one_endpoint prime high start).mpr (supply p prime)).1
      · exact le_of_not_gt (fun fail => leftOK ⟨start,p,by omega,fail⟩)
    · intro p prime _
      exact (Nat.factorization_prime_le_iff_dvd (Nat.descFactorial_pos.mpr (by omega)).ne'
        (Nat.centralBinom_pos _).ne').mpr short p prime

private theorem thin_translate {P : ℕ→Prop} (thin : Thin P) (s : ℕ) : Thin (fun t => P (t+s)) := by
  intro C
  obtain ⟨J,pay⟩ := thin (2*C)
  refine ⟨max J s,?_⟩
  intro N late
  let A := (range N).filter (fun t => P (t+s))
  let B := (range (N+s)).filter P
  have le : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun t => t+s)
    · intro t ht
      obtain ⟨inside,passes⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_right (mem_range.mp inside) s),passes⟩
    · intro x _ y _ e
      exact Nat.add_right_cancel e
  have price : (2*C)*B.card ≤ N+s := by dsimp only [B]; exact same_filter_bound (pay _ (by omega))
  have scaled := (Nat.mul_le_mul_left (2*C) le).trans price
  rw [Nat.mul_assoc] at scaled
  change C*A.card ≤ N
  omega

/-- The symmetric difference between the two conditions has upper density zero. -/
theorem single18_gap : Thin (fun m => ¬(full m ↔ single18 m)) := by
  apply thin_union (P:=smallBad 9) (Q:=fun m => smallBad 18 (m+9))
  · intro m bad
    by_cases a : smallBad 9 m
    · exact Or.inl a
    · by_cases b : smallBad 18 (m+9)
      · exact Or.inr b
      · exact False.elim (bad (equivalent_away a b))
  · exact finite_window_deficit 9 (by decide) 35
  · exact thin_translate (P:=smallBad 18) (finite_window_deficit 18 (by decide) 35) 9

def often (P : ℕ→Prop) : Prop := ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L, N<C*((range N).filter P).card

private theorem often_transfer {P Q : ℕ→Prop} (thin : Thin (fun m => ¬(P m ↔ Q m))) :
    often P → often Q := by
  rintro ⟨C,dense⟩
  obtain ⟨J,pay⟩ := thin (2*C)
  refine ⟨2*C,?_⟩
  intro L
  obtain ⟨N,late,many⟩ := dense (max L J)
  let A := (range N).filter P
  let B := (range N).filter Q
  let E := (range N).filter (fun m => ¬(P m ↔ Q m))
  have cover : A⊆B∪E := by
    intro m hm
    obtain ⟨inside,good⟩ := mem_filter.mp hm
    by_cases right : Q m
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,right⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inside,fun eq => right (eq.mp good)⟩)
  change N<C*A.card at many
  have sum := many.trans_le (Nat.mul_le_mul_left C ((card_le_card cover).trans (card_union_le _ _)))
  rw [Nat.mul_add] at sum
  have loss : (2*C)*E.card ≤ N := by dsimp only [E]; exact same_filter_bound (pay N (by omega))
  rw [Nat.mul_assoc] at loss
  refine ⟨N,by omega,?_⟩
  change N<(2*C)*B.card
  rw [Nat.mul_assoc]
  omega

/-- Positive upper density is equivalent for the pair of nine-factor products
and the single eighteen-factor product, with its binomial at the right endpoint. -/
theorem positive_iff_single18 : often full ↔ often single18 := by
  refine ⟨often_transfer single18_gap, often_transfer ?_⟩
  convert single18_gap using 1
  ext m
  exact not_congr iff_comm

end Paired396Valuation.Paired

#print axioms Paired396Valuation.Paired.single18_gap
#print axioms Paired396Valuation.Paired.positive_iff_single18
