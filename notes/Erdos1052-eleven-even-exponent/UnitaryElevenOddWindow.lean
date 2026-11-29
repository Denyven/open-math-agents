import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Finset
namespace ElevenOddExponent

def ratio (x : ℕ) : ℚ := 1+(x:ℚ)⁻¹

theorem ratio_pos (x : ℕ) : 0 < ratio x := by unfold ratio; positivity

theorem ratio_anti {m n : ℕ} (hm : 0<m) (h : m≤n) : ratio n ≤ ratio m := by
  unfold ratio
  exact add_le_add le_rfl (inv_anti₀ (by exact_mod_cast hm) (by exact_mod_cast h))

theorem cap (S B : Finset ℕ) (t : ℕ) (ht : 0<t)
    (short : ∀ x∈B, 0<x ∧ x≤t) (long : ∀ x∈S, x∉B → t≤x) :
    (∏ x∈S, ratio x) ≤ (∏ x∈B, ratio x / ratio t) * (ratio t)^S.card := by
  let f := fun x => ratio x / ratio t
  have nn (x : ℕ) : 0≤f x := div_nonneg (ratio_pos x).le (ratio_pos t).le
  have small : (∏ x∈S ∩ B, f x) ≤ ∏ x∈B, f x :=
    Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right (fun x _ => nn x)
      (fun x hx _ => (one_le_div (ratio_pos t)).mpr (ratio_anti (short x hx).1 (short x hx).2))
  have large : (∏ x∈S \ B, f x) ≤ 1 := by
    apply Finset.prod_le_one (fun x _ => nn x)
    intro x hx
    obtain ⟨hs,notB⟩ := Finset.mem_sdiff.mp hx
    exact (div_le_one (ratio_pos t)).mpr (ratio_anti ht (long x hs notB))
  have price : (∏ x∈S, f x) ≤ ∏ x∈B, f x := by
    rw [← Finset.prod_inter_mul_prod_sdiff S B f]
    simpa only [mul_one] using mul_le_mul small large
      (Finset.prod_nonneg fun x _ => nn x) (Finset.prod_nonneg fun x _ => nn x)
  apply (div_le_iff₀ (pow_pos (ratio_pos t) _)).mp
  simpa only [f, Finset.prod_div_distrib,Finset.prod_const] using price

def before61 : Finset ℕ := {3,7,13,19,25,31,37,43}
def before73without43 : Finset ℕ := {3,7,13,19,25,31,37,61,67}

def eligible (x : ℕ) : Prop :=
  3≤x ∧ x%2=1 ∧ (x=3 ∨ x%3=1) ∧ x≠49 ∧ x≠55

instance (x : ℕ) : Decidable (eligible x) := by unfold eligible; infer_instance

theorem cutoff61 {x : ℕ} (ok : eligible x) (out : x∉before61) : 61≤x := by
  by_contra! tooSmall
  have test : ∀ x∈range 61, eligible x → x∈before61 := by decide +kernel
  exact out (test x (Finset.mem_range.mpr tooSmall) ok)

theorem cutoff73 {x : ℕ} (ok : eligible x) (miss : x≠43) (out : x∉before73without43) : 73≤x := by
  by_contra! tooSmall
  have test : ∀ x∈range 73, eligible x → x≠43 → x∈before73without43 := by decide +kernel
  exact out (test x (Finset.mem_range.mpr tooSmall) ok miss)

/-- Ten odd components under the odd-exponent residue constraint force 43,
and leave no room for the component at an odd prime of size 121 or above. -/
theorem component_window (S : Finset ℕ) (size : S.card=10)
    (ok : ∀ x∈S, eligible x) (needed : 2 ≤ (1025/1024:ℚ)*(∏ x∈S, ratio x)) :
    43∈S ∧ ∀ x∈S, x<121 := by
  constructor
  · by_contra miss
    have dom := cap S before73without43 73 (by decide) (by decide +kernel)
      (fun x hx out => cutoff73 (ok x hx) (fun eq => miss (eq ▸ hx)) out)
    rw [size] at dom
    have numeric : (1025/1024:ℚ)*((∏ x∈before73without43,ratio x/ratio 73)*(ratio 73)^10)<2 := by
      decide +kernel
    exact (not_lt_of_ge needed) ((mul_le_mul_of_nonneg_left dom (by norm_num)).trans_lt numeric)
  · intro x hx
    by_contra! large
    have remain : (S.erase x).card=9 := by rw [Finset.card_erase_of_mem hx,size]
    have dom := cap (S.erase x) before61 61 (by decide) (by decide +kernel)
      (fun v hv out => cutoff61 (ok v (Finset.mem_of_mem_erase hv)) out)
    rw [remain] at dom
    have single := ratio_anti (by decide : 0<121) large
    have assembled := mul_le_mul single dom (Finset.prod_nonneg fun v _ => (ratio_pos v).le) (ratio_pos 121).le
    rw [Finset.mul_prod_erase S ratio hx] at assembled
    have numeric : (1025/1024:ℚ)*(ratio 121*((∏ v∈before61,ratio v/ratio 61)*(ratio 61)^9))<2 := by
      decide +kernel
    exact (not_lt_of_ge needed) ((mul_le_mul_of_nonneg_left assembled (by norm_num)).trans_lt numeric)

end ElevenOddExponent
#print axioms ElevenOddExponent.cap
#print axioms ElevenOddExponent.component_window
