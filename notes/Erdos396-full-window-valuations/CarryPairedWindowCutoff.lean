import CarryWindowRepeatedValuations
import CarryCentralWindowExponential

/-! Two descending windows of nine with endpoints nine apart, as in #49763.
Counting starts for the one-copy large-prime test loses exponentially few
endpoints compared with imposing the full valuation demands at both endpoints. -/
open Finset
open scoped Classical
namespace CarryWindowValuation.Paired

def supplied (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → 17<p →
  (n.descFactorial 9).factorization p≤n.centralBinom.factorization p

def tested (N d n : ℕ) : Prop := ∀ p : ℕ, p.Prime → 17<p → N<p^d →
  p∣n.descFactorial 9 → p∣n.centralBinom

def weak (N d m : ℕ) : Prop := 9≤m ∧ tested N d m ∧ tested N d (m+9)
def full (m : ℕ) : Prop := 9≤m ∧ supplied m ∧ supplied (m+9)

private def missing (X d n : ℕ) : Prop := 9≤n ∧ ∃ p : ℕ, p.Prime ∧ p^d≤X ∧
  p∣n.descFactorial 9 ∧ ¬p∣n.centralBinom

private def repeated (n : ℕ) : Prop := 9≤n ∧ ∃ p : ℕ, p.Prime ∧ p∣n.centralBinom ∧
  n.centralBinom.factorization p<(n.descFactorial 9).factorization p

private theorem classify {N X d n : ℕ} (hX : N≤X) (start : 9≤n)
    (test : tested N d n) (failure : ¬supplied n) : missing X d n ∨ repeated n := by
  unfold supplied at failure
  push Not at failure
  obtain ⟨p,pr,cut,fail⟩ := failure
  by_cases present : p∣n.centralBinom
  · exact Or.inr ⟨start,p,pr,present,fail⟩
  · have positive : 0<(n.descFactorial 9).factorization p := by omega
    have divides := Nat.dvd_of_factorization_pos positive.ne'
    have level : p^d≤N := le_of_not_gt (fun high => present (test p pr cut high divides))
    exact Or.inl ⟨start,p,pr,level.trans hX,divides,present⟩

/-- Explicit loss for replacing both full valuation tests by single prime
divisibility above one fixed power cutoff. -/
theorem paired_cutoff (h d : ℕ) (depth : 4*h+58≤d) :
    ∃ L : ℕ, ∀ N≥L, 2^h*((range N).filter (fun m => weak N d m ∧ ¬full m)).card≤N := by
  obtain ⟨J,rep⟩ := repeated_window_deficit 9 (by decide) (2^(h+3))
  refine ⟨max J 9,?_⟩
  intro N hN
  let X := N+9
  let A := (range X).filter (missing X d)
  let R := (range X).filter repeated
  let B := A ∪ R
  have dw : Nat.clog 2 (8+1)=4 := by decide
  have raw := Erdos396Cofactors.central_window_exponential 8 (h+3) d X
    (by rw [dw]; omega)
  have ar : 2^(h+3)*A.card≤X := by dsimp only [A,missing]; exact same_filter_bound raw
  have rr : 2^(h+3)*R.card≤X := by
    dsimp only [R,repeated]
    exact same_filter_bound (rep X (by dsimp [X]; omega))
  have price : 2^(h+2)*B.card≤X := by
    apply double_bound (Finset.card_union_le _ _)
    · simpa only [show h+3=(h+2)+1 by omega,pow_succ'] using ar
    · simpa only [show h+3=(h+2)+1 by omega,pow_succ'] using rr
  let Left := (range N).filter (fun m => m∈B)
  let Right := (range N).filter (fun m => m+9∈B)
  let Gap := (range N).filter (fun m => weak N d m ∧ ¬full m)
  have lc : Left.card≤B.card := card_le_card (by intro m hm; exact (mem_filter.mp hm).2)
  have rc : Right.card≤B.card := by
    apply Finset.card_le_card_of_injOn (fun m => m+9)
    · intro m hm
      exact (mem_filter.mp hm).2
    · intro a _ b _ eq
      exact Nat.add_right_cancel eq
  have entry (m : ℕ) (lim : m<X) (start : 9≤m) (test : tested N d m) (bad : ¬supplied m) : m∈B := by
    rcases classify (show N≤X by dsimp [X]; omega) start test bad with z | r
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lim,z⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr lim,r⟩)
  have cover : Gap⊆Left∪Right := by
    intro m hm
    obtain ⟨inside,⟨start,left,right⟩,no⟩ := mem_filter.mp hm
    have hmN := mem_range.mp inside
    by_cases first : supplied m
    · have second : ¬supplied (m+9) := fun ok => no ⟨start,first,ok⟩
      exact mem_union_right _ (mem_filter.mpr ⟨inside,entry _ (by dsimp [X]; omega) (by omega) right second⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,entry _ (by dsimp [X]; omega) start left first⟩)
  have total : Gap.card≤2*B.card := ((card_le_card cover).trans
    (Finset.card_union_le _ _)).trans (by rw [two_mul]; exact Nat.add_le_add lc rc)
  have scale : 2*(2^h*Gap.card)≤2*N := calc
    _ ≤ 2*(2^h*(2*B.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ total)
    _ = 2^(h+2)*B.card := by rw [pow_add]; ring
    _ ≤ X := price
    _ ≤ 2*N := by dsimp [X]; omega
  exact same_filter_bound (Nat.le_of_mul_le_mul_left scale (by decide : 0<2))

/-- One fixed high-prime threshold at the claimed density suffices for
the joint positive upper density of full successes. -/
theorem fixed_cutoff_to_density (C h d : ℕ) (depth : 4*h+58≤d) (precision : 2*C≤2^h)
    (supply : ∀ L : ℕ, ∃ N≥L, N<C*((range N).filter (weak N d)).card) :
    ∀ L : ℕ, ∃ N≥L, N<(2*C)*((range N).filter full).card := by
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
  have rare : 2^h*E.card≤N := by dsimp only [E]; exact same_filter_bound (pay N (by omega))
  have twice := (Nat.mul_le_mul_right E.card precision).trans rare
  rw [Nat.mul_assoc] at twice
  refine ⟨N,by omega,?_⟩
  change N<(2*C)*F.card
  rw [Nat.mul_assoc]
  omega

end CarryWindowValuation.Paired
#print axioms CarryWindowValuation.Paired.paired_cutoff
#print axioms CarryWindowValuation.Paired.fixed_cutoff_to_density

