import CarryTailMultiplicity
import CarryTailMoments

open Finset
open scoped Classical
namespace CarryTail

/-- The remaining prime obstructions above C among the backwards shifts of n. -/
noncomputable def obstructions (k C n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun p =>
    p.Prime ∧ C<p ∧ p^2≤n ∧ (∃ i≤k, p∣n-i) ∧
    ∀ j : ℕ, 2≤j → 2*(n%p^j)<p^j)

theorem no_obstructions_iff {k C n : ℕ} :
    (obstructions k C n).card=0 ↔
      ∀ p : ℕ, p.Prime → C<p → p^2≤n → ∀ i≤k, p∣n-i →
        ∃ j : ℕ, 2≤j ∧ p^j≤2*(n%p^j) := by
  constructor
  · intro none p prime cutoff square i hi divides
    by_contra! fails
    have below : p≤n := calc
      p = p^1 := (pow_one _).symm
      _ ≤ p^2 := Nat.pow_le_pow_right prime.pos (by decide)
      _ ≤ n := square
    have inside : p∈obstructions k C n :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),prime,cutoff,square,⟨i,hi,divides⟩,fails⟩
    rw [Finset.card_eq_zero.mp none] at inside
    exact Finset.notMem_empty _ inside
  · intro survive
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p inside
    obtain ⟨_,prime,cutoff,square,⟨i,hi,divides⟩,fails⟩ := mem_filter.mp inside
    obtain ⟨j,hj,carry⟩ := survive p prime cutoff square i hi divides
    exact (not_lt_of_ge carry) (fails j hj)

/-- For sufficiently long prefixes the exact unrestricted carry test above the power cutoff
has a finite alternating-sum expression of order (k+1)K, independent of T and of the
choice of the smooth starting set S. -/
theorem exact_tail_count {k K M T : ℕ} (hk : 0<K) (hm : k+1<M)
    (large : max (M*2^K) ((2*(M*2^K))^K) ≤ T) (S : Finset ℕ) (starts : S⊆range T) :
    let C := Nat.findGreatest (fun x : ℕ => (2*x)^K≤T) T
    let entry := fun t => M*(t+1)-1
    (((S.filter (fun t => ∀ p : ℕ, p.Prime → C<p → p^2≤entry t →
      ∀ i≤k, p∣entry t-i → ∃ j : ℕ, 2≤j ∧ p^j≤2*(entry t%p^j))).card : ℤ)) =
    ∑ j∈range ((k+1)*K+1), (-1:ℤ)^j *
      ∑ t∈S, ((obstructions k C (entry t)).card.choose j : ℤ) := by
  let C := Nat.findGreatest (fun x : ℕ => (2*x)^K≤T) T
  let entry := fun t => M*(t+1)-1
  let bad := fun t => (obstructions k C (entry t)).card
  have cap : ∀ t∈S, bad t ≤ (k+1)*K := by
    intro t ht
    apply tail_multiplicity hk hm large (mem_range.mp (starts ht)) (obstructions k C (entry t))
    intro p hp
    obtain ⟨_,prime,above,_,source,_⟩ := mem_filter.mp hp
    exact ⟨prime,above,source⟩
  simpa only [bad, no_obstructions_iff] using (survivors_by_moments cap)

end CarryTail
#print axioms CarryTail.no_obstructions_iff
#print axioms CarryTail.exact_tail_count

