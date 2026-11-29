import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local projective triangle multipliers in the real plane

Menelaus detects multiplier −1 by an oriented area and Ceva detects +1
by the determinant of a pair of homogeneous vectors. Every positive
real value occurs on a single positive-slope triangle with all three
affine interpolation parameters strictly between zero and one.
-/

namespace RainbowTriangleGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def det (x y z : Plane) : ℝ :=
  (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

private lemma affineCoord {x y w : Plane} {t : ℝ}
    (h : w = (1-t) • x + t • y) (i : Fin 2) :
    w i = (1-t)*x i+t*y i := by
  rw [h]
  rfl

theorem triangleArea {x y z w1 w2 w3 : Plane} {t1 t2 t3 : ℝ}
    (ht2 : t2 ≠ 0) (ht3 : 1 - t3 ≠ 0)
    (h1 : w1 = (1 - t1) • x + t1 • y)
    (h2 : z = (1 - t2) • x + t2 • w2)
    (h3 : z = (1 - t3) • w3 + t3 • y) :
    t2 * (1 - t3) * det w1 w2 w3 =
      (t1 * (1 - t2) + t3 * (1 - t1)) * det x y z := by
  have w2c (i : Fin 2) : w2 i = (z i - (1-t2)*x i)/t2 := by
    apply (eq_div_iff ht2).2
    linarith only [affineCoord h2 i]
  have w3c (i : Fin 2) : w3 i = (z i - t3*y i)/(1-t3) := by
    apply (eq_div_iff ht3).2
    linarith only [affineCoord h3 i]
  simp only [det, affineCoord h1, w2c, w3c]
  field_simp
  ring

theorem menelaus_iff {x y z w1 w2 w3 : Plane} {t1 t2 t3 : ℝ}
    (ht1 : 1 - t1 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0) (ht3' : 1 - t3 ≠ 0)
    (hD : det x y z ≠ 0)
    (h1 : w1 = (1 - t1) • x + t1 • y)
    (h2 : z = (1 - t2) • x + t2 • w2)
    (h3 : z = (1 - t3) • w3 + t3 • y) :
    (1 - t2)*(t1/(1-t1))/t3 = -1 ↔ det w1 w2 w3 = 0 := by
  have harea := triangleArea ht2 ht3' h1 h2 h3
  have hcoef : (1 - t2)*(t1/(1-t1))/t3 = -1 ↔
      t1*(1-t2) + t3*(1-t1) = 0 := by
    field_simp
    constructor <;> intro h <;> linarith only [h]
  rw [hcoef]
  constructor
  · intro h
    rw [h, zero_mul] at harea
    exact (mul_eq_zero.mp harea).resolve_left (mul_ne_zero ht2 ht3')
  · intro h
    rw [h, mul_zero] at harea
    exact (mul_eq_zero.mp harea.symm).resolve_right hD

def wedge (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The common homogeneous representative of the first two cevians. Its
weight is t2-t3. Weight zero covers parallel cevians. -/
def representative (x y z : Plane) (t2 t3 : ℝ) : Plane :=
  (t2 - 1) • x - t3 • y + z

theorem ceva_iff {x y z w1 : Plane} {t1 t2 t3 : ℝ}
    (ht1 : 1 - t1 ≠ 0) (ht3 : t3 ≠ 0) (hD : det x y z ≠ 0)
    (h1 : w1 = (1 - t1) • x + t1 • y) :
    (1 - t2) * (t1 / (1 - t1)) / t3 = 1 ↔
      wedge (representative x y z t2 t3 - (t2 - t3) • z) (w1 - z) = 0 := by
  have hid : wedge (representative x y z t2 t3 - (t2 - t3) • z) (w1 - z) =
      (t3 * (1 - t1) - t1 * (1 - t2)) * det x y z := by
    unfold wedge representative det
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, affineCoord h1]
    ring
  rw [hid, mul_eq_zero]
  simp only [hD, or_false]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem representatives_agree {x y z w2 w3 : Plane} {t2 t3 : ℝ}
    (h2 : z = (1 - t2) • x + t2 • w2) (h3 : z = (1 - t3) • w3 + t3 • y) :
    representative x y z t2 t3 = (t2 - 1) • x + (1 - t3) • w3 ∧
    representative x y z t2 t3 = t2 • w2 - t3 • y := by
  constructor
  · ext i
    unfold representative
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, affineCoord h3]
    ring
  · ext i
    unfold representative
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, affineCoord h2]
    ring

/-- Every positive ratio occurs on one genuine triangle even with all three
parameters strictly between zero and one. The three side slopes of the
fixed triangle are 2, 7/3 and 5/2. -/
theorem positive_realization (r : ℝ) (hr : 0 < r) :
    ∃ x y z w1 w2 w3 : Plane, ∃ t1 t2 t3 : ℝ,
      det x y z ≠ 0 ∧
      (y 1 - x 1) * (y 0 - x 0) > 0 ∧
      (z 1 - x 1) * (z 0 - x 0) > 0 ∧
      (z 1 - y 1) * (z 0 - y 0) > 0 ∧
      y 0 - y 1 ≠ x 0 - x 1 ∧ z 0 - z 1 ≠ x 0 - x 1 ∧ z 0 - z 1 ≠ y 0 - y 1 ∧
      0 < t1 ∧ t1 < 1 ∧ 0 < t2 ∧ t2 < 1 ∧ 0 < t3 ∧ t3 < 1 ∧
      w1 = (1 - t1) • x + t1 • y ∧ z = (1 - t2) • x + t2 • w2 ∧
      z = (1 - t3) • w3 + t3 • y ∧ (1 - t2) * (t1 / (1 - t1)) / t3 = r := by
  let x : Plane := !₂[0, 0]
  let y : Plane := !₂[1, 2]
  let z : Plane := !₂[3, 7]
  let w2 : Plane := !₂[6, 14]
  let w3 : Plane := !₂[5, 12]
  let t : ℝ := r / (r + 1)
  have hden : 0 < r+1 := by linarith
  have ht : 0 < t := div_pos hr hden
  have ht' : t < 1 := (div_lt_one hden).2 (by linarith)
  have h1t : 1 - t = 1/(r+1) := by dsimp [t]; field_simp; ring
  refine ⟨x, y, z, (1-t) • x + t • y, w2, w3, t, 1/2, 1/2, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ht, ht', by norm_num, by norm_num,
    by norm_num, by norm_num, rfl, ?_, ?_, ?_⟩
  · norm_num [det, x, y, z, WithLp.toLp]
  · norm_num [x, y, WithLp.toLp]
  · norm_num [x, z, WithLp.toLp]
  · norm_num [y, z, WithLp.toLp]
  · norm_num [x, y, WithLp.toLp]
  · norm_num [x, z, WithLp.toLp]
  · norm_num [y, z, WithLp.toLp]
  · ext i
    fin_cases i <;> norm_num [x, z, w2, PiLp.add_apply, PiLp.smul_apply, WithLp.toLp]
  · ext i
    fin_cases i <;> norm_num [y, z, w3, PiLp.add_apply, PiLp.smul_apply, WithLp.toLp]
  · rw [h1t]
    dsimp [t]
    field_simp
    ring

end RainbowTriangleGeometry
