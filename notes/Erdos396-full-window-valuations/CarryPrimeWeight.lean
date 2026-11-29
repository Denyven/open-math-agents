import CarryLogBand

open Finset
namespace Erdos396Cofactors

/-- The actual single-prime loss retains the reciprocal factor from the units place. -/
theorem fixed_higher_weighted {h k M : ℕ} (positive : 1≤h) (low : k≤h)
    (cop : (2*h+1).Coprime M) (shift A L : ℕ) (depth : 2*A*(k+1) ≤ 2^L) :
    let p := 2*h+1
    ∀ T≥p^(2*L+1), ∀ X : Finset ℕ, X⊆range T →
      (∀ t∈X, (M*t+shift)%p≤k ∧ ∀ j≥2,2*((M*t+shift)%p^j)<p^j) →
      (A*p)*X.card≤T := by
  intro p
  let P := p^(2*L+1)
  let R := quietWindow p k (2*L+1)
  let f := fun t : ℕ => (M*t+shift)%P
  have pp : 0<p := by dsimp [p]; omega
  have p3 : 2≤p := by dsimp [p]; omega
  have bound : 2*k<p := by dsimp [p]; omega
  have pP : 0<P := pow_pos pp _
  have sub : R⊆range P := Finset.filter_subset _ _
  have words := affine_residue_count pP (cop.pow_left (2*L+1)) shift R sub
  have number : R.card = (k+1)*(h+1)^(2*L) := quiet_window_count low (2*L)
  have cap : 2*(A*p)*R.card ≤ P := by
    rw [number]
    calc
      _ = p*((2*A*(k+1))*(h+1)^(2*L)) := by ring
      _ ≤ p*((2^L)*(h+1)^(2*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ depth)
      _ ≤ p*p^(2*L) := Nat.mul_le_mul_left p (geometric_digit_decay positive L)
      _ = P := by change p*p^(2*L)=p^(2*L+1); rw [pow_succ,mul_comm]
  intro T large X subs failures
  let E := (range T).filter (fun t => f t∈R)
  have incl : X⊆E := by
    intro t ht
    obtain ⟨offset,all⟩ := failures t ht
    exact mem_filter.mpr ⟨subs ht,(higher_failure_window bound).2 ⟨offset,fun j hj => all j (mem_Icc.mp hj).1⟩⟩
  have periodic (t : ℕ) (ht : f t∈R) : f (t%P)∈R := by
    have eq : f (t%P)=f t := ((Nat.mod_modEq t P).mul_left M).add_right shift
    rwa [eq]
  have blocks := prefix_period_bound pP T (fun t => f t∈R) periodic
  change E.card≤(T/P+1)*((range P).filter (fun t => (M*t+shift)%P∈R)).card at blocks
  rw [words] at blocks
  have one : 1≤T/P := (Nat.le_div_iff_mul_le pP).mpr (by simpa using large)
  calc
    (A*p)*X.card ≤ (A*p)*((T/P+1)*R.card) := Nat.mul_le_mul_left (A*p) ((Finset.card_le_card incl).trans blocks)
    _ ≤ (A*p)*((2*(T/P))*R.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = (T/P)*(2*(A*p)*R.card) := by ring
    _ ≤ (T/P)*P := Nat.mul_le_mul_left _ cap
    _ ≤ T := Nat.div_mul_le_self _ _

end Erdos396Cofactors
#print axioms Erdos396Cofactors.fixed_higher_weighted
