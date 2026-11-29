import CarryHigherFinite

open Finset
namespace Erdos396Cofactors

/-- An additive loss of zero density costs at most a factor two in a relative estimate on a positive-density family. -/
theorem absorb_relative_error {T A U V E c d : ℕ} (pd : 0<d)
    (density : T≤d*A) (tail : A≤c*U) (loss : U≤V+E) (small : (2*c*d)*E≤T) :
    A≤(2*c)*V := by
  have tiny : 2*(c*E)≤A := by
    apply Nat.le_of_mul_le_mul_left _ pd
    calc
      d*(2*(c*E)) = (2*c*d)*E := by ring
      _ ≤ d*A := small.trans density
  have total := tail.trans (Nat.mul_le_mul_left c loss)
  rw [Nat.mul_add] at total
  rw [Nat.mul_assoc]
  omega

theorem relative_after_finite_error {err : ℕ → Prop} (zero : negligible err) {d : ℕ}
    (pd : 0<d) (c : ℕ) :
    ∃ N : ℕ, ∀ T≥N, ∀ (S G F : Finset ℕ),
      G⊆range T → T≤d*S.card → S.card≤c*G.card →
      (∀ t∈G,t∉F → err t) → S.card≤(2*c)*F.card := by
  classical
  obtain ⟨N,cut⟩ := zero (2*c*d)
  refine ⟨N,?_⟩
  intro T large S G F sub lower rel remaining
  let E := G\F
  have es : E⊆G := Finset.sdiff_subset
  have negligibleE := cut T large E (es.trans sub) (fun t ht =>
    remaining t (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp ht).2)
  have inside : G⊆F∪E := by
    intro t ht
    by_cases hf : t∈F
    · exact Finset.mem_union_left _ hf
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht,hf⟩)
  exact absorb_relative_error pd lower rel ((Finset.card_le_card inside).trans (Finset.card_union_le _ _)) negligibleE

end Erdos396Cofactors
#print axioms Erdos396Cofactors.relative_after_finite_error
