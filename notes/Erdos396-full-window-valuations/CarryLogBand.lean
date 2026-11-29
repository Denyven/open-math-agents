import CarryHigherBand
import Mathlib.Data.Nat.Log

open Finset
namespace Erdos396Cofactors

/-- Each pair of higher digits shrinks the no-carry fraction by at least one half. -/
theorem geometric_digit_decay {h : ℕ} (positive : 1≤h) (L : ℕ) :
    (2^L)*(h+1)^(2*L) ≤ (2*h+1)^(2*L) := by
  have sq : 1 ≤ h*h := by simpa using Nat.mul_le_mul positive positive
  have base : 2*(h+1)^2 ≤ (2*h+1)^2 := by nlinarith only [sq]
  simpa only [mul_pow,pow_mul] using Nat.pow_le_pow_left base L

/-- The loss bound holds uniformly for every initial segment at least one chosen period long. -/
theorem fixed_higher_geometric {h k M : ℕ} (positive : 1≤h) (low : k≤h)
    (cop : (2*h+1).Coprime M) (shift A L : ℕ) (depth : 2*A*(k+1) ≤ 2^L) :
    let p := 2*h+1
    ∀ T≥p^(2*L+1), ∀ X : Finset ℕ, X⊆range T →
      (∀ t∈X, (M*t+shift)%p≤k ∧ ∀ j≥2,2*((M*t+shift)%p^j)<p^j) →
      A*X.card≤T := by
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
  have cap : 2*A*R.card ≤ P := by
    rw [number]
    calc
      _ = (2*A*(k+1))*(h+1)^(2*L) := by ring
      _ ≤ (2^L)*(h+1)^(2*L) := Nat.mul_le_mul_right _ depth
      _ ≤ p^(2*L) := geometric_digit_decay positive L
      _ ≤ p^(2*L)*p := Nat.le_mul_of_pos_right _ pp
      _ = P := (pow_succ p (2*L)).symm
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
    A*X.card ≤ A*((T/P+1)*R.card) := Nat.mul_le_mul_left A ((Finset.card_le_card incl).trans blocks)
    _ ≤ A*((2*(T/P))*R.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = (T/P)*(2*A*R.card) := by ring
    _ ≤ (T/P)*P := Nat.mul_le_mul_left _ cap
    _ ≤ T := Nat.div_mul_le_self _ _



def logBandPeriod (k C : ℕ) : ℕ := C^(2*Nat.clog 2 (2*(C*C)*(k+1))+1)

/-- If the cutoff C grows slowly enough that its common complete-block threshold is at most T,
at most T/C of the first T indices can fail any prime <= C in the specified band. -/
theorem quantitative_log_prime_band {k M shift C T : ℕ} {Q X : Finset ℕ}
    (positive : 0<C) (length : logBandPeriod k C ≤ T)
    (data : ∀ p∈Q, p.Prime ∧ 2*k+2 < p ∧ ¬p∣M ∧ p≤C)
    (sub : X⊆range T) (bad : ∀ t∈X,∃ p∈Q,failsHigher M shift k p t) :
    C*X.card≤T := by
  classical
  let L := Nat.clog 2 (2*(C*C)*(k+1))
  let F := fun p => (range T).filter (failsHigher M shift k p)
  have localBound (p : ℕ) (hp : p∈Q) : (C*C)*(F p).card≤T := by
    obtain ⟨pr,big,avoid,pc⟩ := data p hp
    obtain ⟨h,form⟩ := pr.odd_of_ne_two (by omega)
    have eq : p=2*h+1 := by omega
    have pos : 1≤h := by omega
    have low : k≤h := by omega
    have cop : (2*h+1).Coprime M := eq ▸ pr.coprime_iff_not_dvd.mpr avoid
    have threshold : (2*h+1)^(2*L+1)≤T := (Nat.pow_le_pow_left (by omega : 2*h+1 ≤ C) (2*L+1)).trans length
    apply fixed_higher_geometric pos low cop shift (C*C) L (Nat.le_pow_clog (by decide : 1<2) _) T threshold (F p) (Finset.filter_subset _ _)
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
#print axioms Erdos396Cofactors.quantitative_log_prime_band
