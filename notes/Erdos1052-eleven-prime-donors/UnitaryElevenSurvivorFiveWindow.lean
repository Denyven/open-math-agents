import UnitaryElevenSurvivorWindow
/-! Force the component 25 when the exceptional prime is 23 or 29. -/
open Finset ElevenOddExponent
namespace ElevenSurvivors

theorem five_power_required {x : ℕ} {W : Finset ℕ} (size : W.card=9) (lx : 23≤x)
    (elig : ∀ y∈W,eligible y) (price : 2≤(4097/4096:ℚ)*ratio x*(∏ z∈W,ratio z))
    (possible : 25∈W ∨ ∃z∈W,625≤z) : 25∈W := by
  by_contra miss
  obtain ⟨z,hz,big⟩ := possible.resolve_left miss
  have n : (W.erase z).card=8 := by rw [Finset.card_erase_of_mem hz,size]
  have lo : ∀ t∈before61.erase 25,0<t ∧ t≤61 := by decide +kernel
  have dom := cap (W.erase z) (before61.erase 25) 61 (by decide) lo (by
    intro t ht absent
    by_contra! small
    have inW := Finset.mem_of_mem_erase ht
    have mem : t∈before61 := by
      by_contra outside
      exact (not_le_of_gt small) (cutoff61 (elig t inW) outside)
    exact absent (Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ inW),mem⟩))
  rw [n] at dom
  have bound := mul_le_mul (ratio_anti (by decide : 0<625) big) dom
    (Finset.prod_nonneg fun t _ => (ratio_pos t).le) (ratio_pos 625).le
  rw [Finset.mul_prod_erase W ratio hz] at bound
  have coeff := mul_le_mul_of_nonneg_left (ratio_anti (by decide : 0<23) lx)
    (by norm_num : (0:ℚ)≤4097/4096)
  have net := mul_le_mul coeff bound (Finset.prod_nonneg fun t _ => (ratio_pos t).le)
    (mul_nonneg (by norm_num) (ratio_pos 23).le)
  have num : (4097/4096:ℚ)*ratio 23*(ratio 625*((∏ t∈before61.erase 25,ratio t/ratio 61)*(ratio 61)^8))<2 :=
    by decide +kernel
  exact (not_lt_of_ge price) (net.trans_lt num)

end ElevenSurvivors
#print axioms ElevenSurvivors.five_power_required
