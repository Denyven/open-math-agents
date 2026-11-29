import CarryHigherDensity

open Finset
namespace Erdos396Cofactors

/-- A uniform cardinality formulation of zero upper natural density. -/
def negligible (P : ℕ → Prop) : Prop :=
  ∀ A : ℕ, ∃ N : ℕ, ∀ T≥N, ∀ X : Finset ℕ, X⊆range T → (∀ t∈X,P t) → A*X.card≤T

theorem negligible_finite_union {ι : Type*} {Q : Finset ι} {P : ι → ℕ → Prop}
    (each : ∀ p∈Q, negligible (P p)) : negligible (fun t => ∃ p∈Q,P p t) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    intro A
    refine ⟨0,?_⟩
    intro T _ X _ hx
    have empty : X=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro t ht
      obtain ⟨p,hp,_⟩ := hx t ht
      exact Finset.notMem_empty _ hp)
    simp [empty]
  | @insert p S hp ih =>
    have other := ih (fun q hq => each q (Finset.mem_insert_of_mem hq))
    intro A
    obtain ⟨N,pbound⟩ := each p (by simp) (2*A)
    obtain ⟨M,sbound⟩ := other (2*A)
    refine ⟨max N M,?_⟩
    intro T large X sub cover
    let Y := X.filter (P p)
    let Z := X\Y
    have ys : Y⊆X := Finset.filter_subset _ _
    have zs : Z⊆X := Finset.sdiff_subset
    have py := pbound T ((le_max_left N M).trans large) Y (ys.trans sub)
      (fun t ht => (Finset.mem_filter.mp ht).2)
    have sz := sbound T ((le_max_right N M).trans large) Z (zs.trans sub) (by
      intro t ht
      obtain ⟨xt,ny⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨q,hq,qt⟩ := cover t xt
      rcases Finset.mem_insert.mp hq with rfl | rest
      · exact (ny (Finset.mem_filter.mpr ⟨xt,qt⟩)).elim
      · exact ⟨q,rest,qt⟩)
    have add : Z.card+Y.card=X.card := Finset.card_sdiff_add_card_eq_card ys
    rw [←add,Nat.mul_add]
    rw [Nat.mul_assoc] at py sz
    omega

def failsHigher (M shift k p t : ℕ) : Prop :=
  (M*t+shift)%p≤k ∧ ∀ j≥2,2*((M*t+shift)%p^j)<p^j

theorem finite_higher_failure_zero (Q : Finset ℕ) (M shift k : ℕ)
    (primes : ∀ p∈Q,p.Prime ∧ 2*k+2 < p ∧ ¬p∣M) :
    negligible (fun t => ∃ p∈Q,failsHigher M shift k p t) := by
  apply negligible_finite_union
  intro p hp
  obtain ⟨pr,big,avoid⟩ := primes p hp
  obtain ⟨h,eq⟩ := pr.odd_of_ne_two (by omega)
  have peq : p=2*h+1 := by omega
  have pos : 1≤h := by omega
  have low : k≤h := by omega
  have cop : (2*h+1).Coprime M := peq ▸ pr.coprime_iff_not_dvd.mpr avoid
  intro A
  simpa only [failsHigher,peq] using fixed_higher_failure_zero pos low cop shift A

end Erdos396Cofactors
#print axioms Erdos396Cofactors.negligible_finite_union
#print axioms Erdos396Cofactors.finite_higher_failure_zero
