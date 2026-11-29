import CarryHigherWindow
import CarryAffineResidues

open Finset
namespace Erdos396Cofactors

theorem higher_failure_window {p k D n : ℕ} (small : 2*k<p) :
    n%p^(D+1)∈quietWindow p k (D+1) ↔
      n%p≤k ∧ ∀ j∈Icc 2 (D+1), 2*(n%p^j)<p^j := by
  have pp : 0<p := by omega
  have first : (n%p^(D+1))%p=n%p := Nat.mod_mod_of_dvd n (dvd_pow_self p (by omega))
  simp only [quietWindow,mem_filter,mem_range,Nat.mod_lt n (pow_pos pp (D+1)),true_and,first]
  constructor
  · rintro ⟨hit,quiet⟩
    refine ⟨hit,?_⟩
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    have atJ := quiet j (mem_Icc.mpr ⟨by omega,hi⟩)
    rwa [Nat.mod_mod_of_dvd n (pow_dvd_pow p hi)] at atJ
  · rintro ⟨hit,blocks⟩
    refine ⟨hit,?_⟩
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    rw [Nat.mod_mod_of_dvd n (pow_dvd_pow p hi)]
    by_cases unit : j=1
    · rw [unit,pow_one]
      omega
    · exact blocks j (mem_Icc.mpr ⟨by omega,hi⟩)

open scoped Classical in
theorem affine_higher_failure_count {h k M : ℕ} (low : k≤h)
    (cop : (2*h+1).Coprime M) (shift D : ℕ) :
    let p := 2*h+1
    ((range (p^(D+1))).filter (fun t =>
      (M*t+shift)%p≤k ∧ ∀ j∈Icc 2 (D+1),2*((M*t+shift)%p^j)<p^j)).card =
      (k+1)*(h+1)^D := by
  classical
  intro p
  have pos : 0<p := by dsimp [p]; omega
  have small : 2*k<p := by dsimp [p]; omega
  let R := quietWindow p k (D+1)
  have sub : R⊆range (p^(D+1)) := Finset.filter_subset _ _
  have transform := affine_residue_count (pow_pos pos (D+1)) (cop.pow_left (D+1)) shift R sub
  have eq : ((range (p^(D+1))).filter (fun t =>
      (M*t+shift)%p≤k ∧ ∀ j∈Icc 2 (D+1),2*((M*t+shift)%p^j)<p^j)) =
      ((range (p^(D+1))).filter (fun t => (M*t+shift)%(p^(D+1))∈R)) := by
    ext t
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => (higher_failure_window small).symm)
  rw [eq,transform]
  exact quiet_window_count low D

end Erdos396Cofactors
#print axioms Erdos396Cofactors.higher_failure_window
#print axioms Erdos396Cofactors.affine_higher_failure_count
