import PairedFixedCutoff396

/-! The two-window positive-density condition is equivalent to a test at one
explicit power threshold for each claimed density. Its remaining primes form
a finite set, with an explicit bound at starts within the prefix. -/
open Finset
open scoped Classical
namespace Paired396Valuation.Paired

/-- One fixed high-prime threshold at the claimed density suffices for
the joint positive upper density of full successes. -/
theorem fixed_cutoff_to_density (C h d : ℕ) (depth : 4*h+58 ≤ d) (precision : 2*C ≤ 2^h)
    (supply : ∀ L : ℕ, ∃ N ≥ L, N<C*((range N).filter (weak N d)).card) :
    ∀ L : ℕ, ∃ N ≥ L, N<(2*C)*((range N).filter full).card := by
  obtain ⟨J,pay⟩ := paired_cutoff h d depth
  intro L
  obtain ⟨N,late,many⟩ := supply (max J L)
  let W := (range N).filter (weak N d)
  let F := (range N).filter full
  let E := (range N).filter (fun m => weak N d m ∧ ¬full m)
  have cover : W⊆F∪E := by
    intro m hm
    obtain ⟨inside,yes⟩ := mem_filter.mp hm
    by_cases passes : full m
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,passes⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inside,yes,passes⟩)
  have count := (card_le_card cover).trans (Finset.card_union_le _ _)
  change N<C*W.card at many
  have sum := many.trans_le (Nat.mul_le_mul_left C count)
  rw [Nat.mul_add] at sum
  have rare : 2^h*E.card ≤ N := by dsimp only [E]; exact same_filter_bound (pay N (by omega))
  have twice := (Nat.mul_le_mul_right E.card precision).trans rare
  rw [Nat.mul_assoc] at twice
  refine ⟨N,by omega,?_⟩
  change N<(2*C)*F.card
  rw [Nat.mul_assoc]
  omega



def cutoff (C : ℕ) : ℕ := 4*Nat.clog 2 (2*C)+58

theorem supplied_tested {n N d : ℕ} (start : 9 ≤ n) (supply : supplied n) : tested N d n := by
  intro p prime large _ divides
  have demand := prime.factorization_pos_of_dvd (Nat.descFactorial_pos.mpr start).ne' divides
  exact Nat.dvd_of_factorization_pos (demand.trans_le (supply p prime large)).ne'

theorem full_weak {m N d : ℕ} (yes : full m) : weak N d m :=
  ⟨yes.1, supplied_tested yes.1 yes.2.1, supplied_tested (by omega) yes.2.2⟩

theorem tested_of_stronger {n N d e : ℕ} (le : d ≤ e) (stronger : tested N e n) : tested N d n := by
  intro p prime size high factor
  exact stronger p prime size (high.trans_le (Nat.pow_le_pow_right prime.pos le)) factor

/-- One starting height works for all sufficiently large cutoff exponents. -/
theorem cutoff_uniform (h : ℕ) : ∃ L : ℕ, ∀ N ≥ L, ∀ d ≥ 4*h+58,
    2^h*((range N).filter (fun m => weak N d m ∧ ¬full m)).card ≤ N := by
  obtain ⟨L,bound⟩ := paired_cutoff h (4*h+58) (le_refl _)
  refine ⟨L,?_⟩
  intro N late d depth
  have cover : (range N).filter (fun m => weak N d m ∧ ¬full m) ⊆
      (range N).filter (fun m => weak N (4*h+58) m ∧ ¬full m) := by
    intro m hm
    obtain ⟨im,⟨start,left,right⟩,miss⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨im,⟨start,tested_of_stronger depth left,tested_of_stronger depth right⟩,miss⟩
  exact (Nat.mul_le_mul_left _ (card_le_card cover)).trans (bound N late)

/-- Positive upper density of full successes iff one explicit exponent works
at the claimed density denominator. -/
theorem explicit_cutoff_iff :
    (∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L, N<C*((range N).filter full).card) ↔
    ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L, N<C*((range N).filter (weak N (cutoff C))).card := by
  constructor
  · rintro ⟨C,supply⟩
    refine ⟨C,?_⟩
    intro L
    obtain ⟨N,late,many⟩ := supply L
    have inc : (range N).filter full⊆(range N).filter (weak N (cutoff C)) := by
      intro m hm
      obtain ⟨inside,yes⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨inside,full_weak yes⟩
    exact ⟨N,late,many.trans_le (Nat.mul_le_mul_left _ (card_le_card inc))⟩
  · rintro ⟨C,supply⟩
    let h := Nat.clog 2 (2*C)
    exact ⟨2*C,fixed_cutoff_to_density C h (cutoff C) (le_refl _)
      (Nat.le_pow_clog (by decide : 1<2) _) supply⟩

def candidates (N d m : ℕ) : Finset ℕ :=
  (range 18).biUnion (fun i => (m+9-i).primeFactors.filter (fun p => 17<p ∧ N<p^d))

/-- A prime greater than 17 cannot divide both adjacent width-nine products. -/
theorem cannot_touch_both {m p : ℕ} (start : 9 ≤ m) (prime : p.Prime) (high : 17<p)
    (left : p∣m.descFactorial 9) (right : p∣(m+9).descFactorial 9) : False := by
  obtain ⟨i,hi,a⟩ := divisor_offset prime 9 left
  obtain ⟨j,hj,b⟩ := divisor_offset prime 9 right
  have far : p∣(m+9-j)-(m-i) := Nat.dvd_sub b a
  have pos : 0<(m+9-j)-(m-i) := by omega
  have := Nat.le_of_dvd pos far
  omega

/-- Exactly the surviving tests can be run over this finite list of primes. -/
theorem finite_weak_iff {m N d : ℕ} (start : 9 ≤ m) :
    weak N d m ↔ ∀ p∈candidates N d m,
      (p∣m.descFactorial 9 → p∣m.centralBinom) ∧
      (p∣(m+9).descFactorial 9 → p∣(m+9).centralBinom) := by
  constructor
  · rintro ⟨_,a,b⟩ p hp
    obtain ⟨i,_,inRow⟩ := mem_biUnion.mp hp
    obtain ⟨factor,large,cut⟩ := mem_filter.mp inRow
    have prime := Nat.prime_of_mem_primeFactors factor
    exact ⟨a p prime large cut,b p prime large cut⟩
  · intro listed
    have member {p i : ℕ} (hi : i<18) (prime : p.Prime) (size : 17<p) (cut : N<p^d)
        (hit : p∣m+9-i) : p∈candidates N d m := by
      exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime,hit,by omega⟩,size,cut⟩⟩
    refine ⟨start,?_,?_⟩
    · intro p prime size cut hit
      obtain ⟨i,hi,mult⟩ := divisor_offset prime 9 hit
      have align : m+9-(i+9)=m-i := by omega
      have pick := member (i:=i+9) (by omega) prime size cut (by simpa only [align] using mult)
      exact (listed p pick).1 hit
    · intro p prime size cut hit
      obtain ⟨i,hi,mult⟩ := divisor_offset prime 9 hit
      exact (listed p (member (i:=i) (by omega) prime size cut mult)).2 hit

/-- A positive site t inside the prefix cannot have d distinct prime divisors
whose dth powers exceed the prefix. Compare kaleidoKurt's product argument
for a site up to 2N in #68912. -/
private theorem factors_per_site {N d t : ℕ} (pos : 0<t) (top : t ≤ N) (depth : 0<d) :
    (t.primeFactors.filter (fun p => 17<p ∧ N<p^d)).card ≤ d-1 := by
  let S := t.primeFactors.filter (fun p => 17<p ∧ N<p^d)
  change S.card ≤ d-1
  by_contra! many
  obtain ⟨E,inside,size⟩ := exists_subset_card_eq (show d ≤ S.card by omega)
  have ne : E.Nonempty := card_pos.mp (by omega)
  have pow_lt : N^d < (∏ p∈E,p)^d := by
    have product := prod_lt_prod_of_nonempty (f:=fun _ : ℕ => N) (g:=fun p : ℕ => p^d)
      (fun _ _ => pos.trans_le top) (fun p hp => (mem_filter.mp (inside hp)).2.2) ne
    simpa only [prod_const,size,prod_pow] using product
  have strict := (Nat.pow_lt_pow_iff_left depth.ne').mp pow_lt
  have inc : E⊆t.primeFactors := fun _ hp => (mem_filter.mp (inside hp)).1
  have divides := (prod_dvd_prod_of_subset E t.primeFactors id inc).trans (Nat.prod_primeFactors_dvd t)
  have tiny := Nat.le_of_dvd pos divides
  dsimp only [id_eq] at tiny
  omega

/-- At any interior start the work is bounded independently of the prefix size. -/
theorem candidate_count {N d m : ℕ} (start : 9 ≤ m) (interior : m+9 ≤ N) (depth : 0<d) :
    (candidates N d m).card ≤ 18*(d-1) := by
  unfold candidates
  simpa only [card_range] using card_biUnion_le_card_mul (range 18)
    (fun i => (m+9-i).primeFactors.filter (fun p => 17<p ∧ N<p^d)) (d-1)
    (fun i hi => factors_per_site (by have := mem_range.mp hi; omega) (by omega) depth)

/-- Concrete example at a claimed large-prime density greater than 1/512. -/
theorem five_hundred_twelve : cutoff 512=98 ∧ 18*(cutoff 512-1)=1746 := by decide

end Paired396Valuation.Paired
#print axioms Paired396Valuation.Paired.explicit_cutoff_iff
#print axioms Paired396Valuation.Paired.finite_weak_iff
#print axioms Paired396Valuation.Paired.candidate_count
#print axioms Paired396Valuation.Paired.cannot_touch_both

