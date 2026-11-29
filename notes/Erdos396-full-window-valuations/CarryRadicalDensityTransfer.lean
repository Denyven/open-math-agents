import CarryFullValuationExponential

/-! The radical-divisibility and full-divisibility conditions differ by a density-zero
set along every fixed nonconstant affine progression. -/
open Finset
open scoped Classical
namespace CarryWindowValuation

/-- Pull an upper-density-zero subset back through any increasing integral progression. -/
theorem thin_affine {P : ℕ→Prop} (thin : Thin P) {M : ℕ} (hp : 0<M) (s : ℕ) :
    Thin (fun t => P (M*t+s)) := by
  intro C
  obtain ⟨L,bound⟩ := thin (C*(M+1))
  refine ⟨max L s,?_⟩
  intro T hi
  let N := M*T+s
  let A := (range T).filter (fun t => P (M*t+s))
  let B := (range N).filter P
  have sub : A.card≤B.card := by
    apply Finset.card_le_card_of_injOn (fun t => M*t+s)
    · intro t ht
      obtain ⟨mem,ok⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (mem_range.mp mem) hp) s),ok⟩
    · intro x _ y _ equal
      exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel equal)
  have nt : T≤N := (Nat.le_mul_of_pos_left T hp).trans (Nat.le_add_right _ _)
  have ceiling : N≤(M+1)*T := by
    dsimp [N]
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_left (by omega) _
  have mass : (M+1)*(C*A.card)≤(M+1)*T := calc
    _ = (C*(M+1))*A.card := by ring
    _ ≤ (C*(M+1))*B.card := Nat.mul_le_mul_left _ sub
    _ ≤ N := bound N (by omega)
    _ ≤ (M+1)*T := ceiling
  exact Nat.le_of_mul_le_mul_left mass (Nat.succ_pos M)

theorem affine_radical_full_gap (w M s : ℕ) (hw : 0<w) (hm : 0<M) :
    Thin (fun t => let n := M*t+s; w≤n ∧
      (∀ p : ℕ, p.Prime → p∣n.descFactorial w → p∣n.centralBinom) ∧
      ¬n.descFactorial w∣n.centralBinom) :=
  thin_affine (radical_full_gap w hw) hm s

/-- A positive count of radical successes on arbitrarily late prefixes gives a positive
count of full successes on the same progression, with a factor-two slack in the denominator. -/
theorem positive_radical_to_full (w M s C : ℕ) (hw : 0<w) (hm : 0<M)
    (supply : ∀ L : ℕ, ∃ T≥L, T<C*((range T).filter (fun t => let n := M*t+s; w≤n ∧
      ∀ p : ℕ, p.Prime → p∣n.descFactorial w → p∣n.centralBinom)).card) :
    ∀ L : ℕ, ∃ T≥L, T<2*C*((range T).filter (fun t => let n := M*t+s; w≤n ∧
      n.descFactorial w∣n.centralBinom)).card := by
  obtain ⟨J,loss⟩ := affine_radical_full_gap w M s hw hm (2*C)
  intro L
  obtain ⟨T,ht,many⟩ := supply (max J L)
  let Rad := (range T).filter (fun t => let n := M*t+s; w≤n ∧
    ∀ p : ℕ, p.Prime → p∣n.descFactorial w → p∣n.centralBinom)
  let Full := (range T).filter (fun t => let n := M*t+s; w≤n ∧ n.descFactorial w∣n.centralBinom)
  let X := (range T).filter (fun t => let n := M*t+s; w≤n ∧
    (∀ p : ℕ, p.Prime → p∣n.descFactorial w → p∣n.centralBinom) ∧ ¬n.descFactorial w∣n.centralBinom)
  have cover : Rad⊆Full∪X := by
    intro t ok
    obtain ⟨mem,start,primes⟩ := mem_filter.mp ok
    by_cases dv : (M*t+s).descFactorial w∣(M*t+s).centralBinom
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,start,dv⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,start,primes,dv⟩)
  have card := (card_le_card cover).trans (card_union_le _ _)
  change T<C*Rad.card at many
  have clean := many.trans_le (Nat.mul_le_mul_left C card)
  rw [Nat.mul_add] at clean
  have small : (2*C)*X.card≤T := by
    dsimp only [X]
    exact same_filter_bound (loss T (by omega))
  rw [Nat.mul_assoc] at small
  refine ⟨T,by omega,?_⟩
  change T<2*C*Full.card
  rw [Nat.mul_assoc]
  omega

end CarryWindowValuation
#print axioms CarryWindowValuation.affine_radical_full_gap
#print axioms CarryWindowValuation.positive_radical_to_full
