import CarryHigherEffective
import CarryHigherFinite

/-! A uniform moving cutoff for higher-carry failures, valid on every coprime affine progression. -/
open Finset
namespace Erdos396Cofactors

def bandPeriod (k C : ℕ) : ℕ := C^(2*(C*C)*(k+1)+1)

/-- If the cutoff C grows slowly enough that its common complete-block threshold is at most T,
at most T/C of the first T indices can fail any prime <= C in the specified band. -/
theorem quantitative_prime_band {k M shift C T : ℕ} {Q X : Finset ℕ}
    (positive : 0<C) (length : bandPeriod k C ≤ T)
    (data : ∀ p∈Q, p.Prime ∧ 2*k+2 < p ∧ ¬p∣M ∧ p≤C)
    (sub : X⊆range T) (bad : ∀ t∈X,∃ p∈Q,failsHigher M shift k p t) :
    C*X.card≤T := by
  classical
  let D := 2*(C*C)*(k+1)
  let F := fun p => (range T).filter (failsHigher M shift k p)
  have localBound (p : ℕ) (hp : p∈Q) : (C*C)*(F p).card≤T := by
    obtain ⟨pr,big,avoid,pc⟩ := data p hp
    obtain ⟨h,form⟩ := pr.odd_of_ne_two (by omega)
    have eq : p=2*h+1 := by omega
    have pos : 1≤h := by omega
    have low : k≤h := by omega
    have cop : (2*h+1).Coprime M := eq ▸ pr.coprime_iff_not_dvd.mpr avoid
    have threshold : (2*h+1)^(D+1)≤T := (Nat.pow_le_pow_left (by omega : 2*h+1 ≤ C) (D+1)).trans length
    apply fixed_higher_effective pos low cop shift (C*C) D (by exact le_rfl) T threshold (F p) (Finset.filter_subset _ _)
    intro t ht
    have cond := (mem_filter.mp ht).2
    simpa only [failsHigher,eq] using cond
  have all : X ⊆ Q.biUnion F := by
    intro t ht
    obtain ⟨p,hp,failed⟩ := bad t ht
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨sub ht,failed⟩⟩
  have total : X.card ≤ ∑ p∈Q,(F p).card := (Finset.card_le_card all).trans Finset.card_biUnion_le
  have bounded : Q⊆Icc 1 C := by
    intro p hp
    obtain ⟨pr,_,_,pc⟩ := data p hp
    exact mem_Icc.mpr ⟨pr.pos,pc⟩
  have size : Q.card≤C := by simpa [Nat.card_Icc] using Finset.card_le_card bounded
  have mass : (C*C)*X.card≤C*T := calc
    _ ≤ (C*C)*(∑ p∈Q,(F p).card) := Nat.mul_le_mul_left _ total
    _ = ∑ p∈Q,(C*C)*(F p).card := Finset.mul_sum ..
    _ ≤ ∑ _p∈Q,T := Finset.sum_le_sum localBound
    _ = Q.card*T := by simp
    _ ≤ _ := Nat.mul_le_mul_right T size
  rw [Nat.mul_assoc] at mass
  exact Nat.le_of_mul_le_mul_left mass positive

end Erdos396Cofactors
#print axioms Erdos396Cofactors.quantitative_prime_band
