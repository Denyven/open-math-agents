import UnitaryElevenOddWindow
import Mathlib.Data.Finset.Card

open Finset
namespace ElevenSurvivors
open ElevenOddExponent

def low7 : Finset ℕ := {3,7,13,19,25,31,37}
def low9 : Finset ℕ := insert 61 before61

/-- A finite list of eligible values bounds the product, even when an ordinary value is missing. -/
theorem missing_cap {W : Finset ℕ} {j : ℕ} (size : W.card=9)
    (elig : ∀ y∈W, eligible y) (miss : j∉W) :
    (∏ y∈W,ratio y) ≤ (∏ y∈low9.erase j, ratio y / ratio 67)*(ratio 67)^9 := by
  have lo : ∀ y∈low9, 0<y ∧ y≤67 := by decide +kernel
  have finite : ∀ y∈range 67, eligible y → y∈low9 := by decide +kernel
  have dom := cap W (low9.erase j) 67 (by decide)
    (fun y hy => lo y (Finset.mem_of_mem_erase hy)) (by
      intro y hy out
      by_contra! small
      have ne : y≠j := fun eq => miss (eq ▸ hy)
      exact out (Finset.mem_erase.mpr ⟨ne,finite y (Finset.mem_range.mpr small) (elig y hy)⟩))
  rwa [size] at dom

theorem other_cap {x limit cutoff : ℕ} {W : Finset ℕ} (size : W.card=9)
    (elig : ∀ y∈W,eligible y) (needed : 2≤(4097/4096:ℚ)*ratio x*∏ y∈W,ratio y)
    (lpos : 0<limit) (lx : limit≤x) (cpos : 0<cutoff)
    (numerical : (4097/4096:ℚ)*ratio limit*
      (ratio cutoff*((∏ z∈low7,ratio z/ratio 43)*(ratio 43)^8)) < 2) :
    ∀ y∈W,y<cutoff := by
  intro y hy
  by_contra! large
  have sz : (W.erase y).card=8 := by rw [Finset.card_erase_of_mem hy,size]
  have test : ∀ z∈range 43, eligible z → z∈low7 := by decide +kernel
  have dom := cap (W.erase y) low7 43 (by decide) (by decide +kernel) (by
    intro z hz out
    by_contra! small
    exact out (test z (Finset.mem_range.mpr small) (elig z (Finset.mem_of_mem_erase hz))))
  rw [sz] at dom
  have bound := mul_le_mul (ratio_anti cpos large) dom
    (Finset.prod_nonneg fun z _ => (ratio_pos z).le) (ratio_pos cutoff).le
  rw [Finset.mul_prod_erase W ratio hy] at bound
  have coeff := mul_le_mul_of_nonneg_left (ratio_anti lpos lx) (by norm_num : (0:ℚ)≤4097/4096)
  exact (not_lt_of_ge needed) ((mul_le_mul coeff bound
    (Finset.prod_nonneg fun z _ => (ratio_pos z).le)
    (mul_nonneg (by norm_num) (ratio_pos limit).le)).trans_lt numerical)

theorem force_set {x limit : ℕ} {W D : Finset ℕ} (size : W.card=9)
    (elig : ∀ y∈W,eligible y) (needed : 2≤(4097/4096:ℚ)*ratio x*(∏ y∈W,ratio y))
    (lpos : 0<limit) (lx : limit≤x)
    (finite : ∀ j∈D, (4097/4096:ℚ)*ratio limit*
      ((∏ y∈low9.erase j,ratio y/ratio 67)*(ratio 67)^9) < 2) : D⊆W := by
  intro j hj
  by_contra miss
  have a := missing_cap size elig miss
  have coeff := mul_le_mul_of_nonneg_left (ratio_anti lpos lx) (by norm_num : (0:ℚ)≤4097/4096)
  exact (not_lt_of_ge needed) ((mul_le_mul coeff a
    (Finset.prod_nonneg fun z _ => (ratio_pos z).le)
    (mul_nonneg (by norm_num) (ratio_pos limit).le)).trans_lt (finite j hj))

theorem outlier_bounds {x : ℕ} {W : Finset ℕ} (size : W.card=9)
    (elig : ∀ y∈W,eligible y) (needed : 2≤(4097/4096:ℚ)*ratio x*(∏ y∈W,ratio y)) :
    x<107 ∧ (23≤x → ({13,19}:Finset ℕ)⊆W) ∧
      (59≤x → 43∈W ∧ ∀ y∈W,y<121) ∧
      (47≤x → low7⊆W ∧ ∀ y∈W,y<256) := by
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! large
    have dom := cap W before61 61 (by decide) (by decide +kernel) (fun y hy out => cutoff61 (elig y hy) out)
    rw [size] at dom
    have coeff := mul_le_mul_of_nonneg_left (ratio_anti (by decide : 0<107) large)
      (by norm_num : (0:ℚ)≤4097/4096)
    have bound := mul_le_mul coeff dom (Finset.prod_nonneg fun z _ => (ratio_pos z).le)
      (mul_nonneg (by norm_num) (ratio_pos 107).le)
    have num : (4097/4096:ℚ)*ratio 107*((∏ z∈before61,ratio z/ratio 61)*(ratio 61)^9)<2 := by decide +kernel
    exact (not_lt_of_ge needed) (bound.trans_lt num)
  · intro large
    exact force_set size elig needed (by decide : 0<23) large (by decide +kernel)
  · intro large
    have member : ({43}:Finset ℕ)⊆W :=
      force_set size elig needed (by decide : 0<59) large (by decide +kernel)
    exact ⟨member (by simp),other_cap size elig needed (by decide : 0<59) large (by decide) (by decide +kernel)⟩
  · intro large
    exact ⟨force_set size elig needed (by decide : 0<47) large (by decide +kernel),
      other_cap size elig needed (by decide : 0<47) large (by decide) (by decide +kernel)⟩

end ElevenSurvivors
#print axioms ElevenSurvivors.outlier_bounds
