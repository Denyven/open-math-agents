import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2
import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum

/-!
# A linear gap below the balanced real four-net bound

Let four pairwise disjoint classes of planar points contain at most 4M
points in total, with M at least two, and suppose no five points of the
ambient set are collinear. Then there are at most M²−M+1 lines meeting
every class. In particular, for four classes of m points, at least m−1
of the m² U–V pairs lie on no selected rainbow line.

The proof compares two products of dual line equations. Full rows give a
common proportionality constant. Their equations divide the difference of
the products. On every remaining row there are more covered nodes than the
degree left after factoring, so the difference vanishes on the whole row.
This works when originally missing row crossings coincide. Adding all the
forced rainbow lines would give a real dual 4-net. The exact 4-net
obstruction is the real case of Korchmáros, Nagy and Pace, Theorem 4.2
(arXiv:1306.5779). Its absolute-area proof appears below. The line-uniqueness
helper follows @scott-cmd11's canonical Erdős 101 parent reduction #71644.
The one-coordinate chart uses the same finite-slope avoidance principle
as @Dolcruz's two-coordinate change in sibling proof #72931.

Gold, Little and Schenck, Theorem 3.2 (arXiv:math/0311129), establish a
related projective evaluation-code bound for a reduced complete intersection.
Here the full-row factorization accommodates repeated intersections outside
the initially selected nodes. The bound has a linear correction and leaves
the positive-density concentration problem for incomplete nets open.


Four classes of three points attain seven lines. The witness starts with two
pencils from separate points onto three points of a single line, and a fourth
point on that line. From base points (-5,1), (-3,1), (0,1), the map
(x,y) ↦ 12(x−3y,2x−4y) gives the listed integral coordinates. Every pair of these twelve points has positive slope and distinct
x, y, and x−y. The finite determinant certificates are checked by the kernel.
-/

section
open scoped BigOperators

namespace RealFourNet
/-- A table with constant cross ratio, prescribed row products for its two
numerators and prescribed column products for its two complements. -/
lemma unit_modulus {ι κ : Type*} [Fintype ι] [Fintype κ]
    {m : ℕ} (hm : 2 ≤ m) (hi : Fintype.card ι = m) (hk : Fintype.card κ = m)
    (a b c d : ι → κ → ℝ) {A B C D : ℝ}
    (ra : ∀ i, ∏ j, a i j = A) (rb : ∀ i, ∏ j, b i j = B)
    (cc : ∀ j, ∏ i, c i j = C) (cd : ∀ j, ∏ i, d i j = D)
    (hpos : 0 < A*D/(B*C))
    (constant : ∀ i j, a i j * d i j / (b i j * c i j) = A*D/(B*C)) :
    A*D/(B*C) = 1 := by
  let r := A*D/(B*C)
  have ha : (∏ i, ∏ j, a i j) = A^m := by simp [ra, hi]
  have hb : (∏ i, ∏ j, b i j) = B^m := by simp [rb, hi]
  have hcc : (∏ i, ∏ j, c i j) = C^m := by rw [Finset.prod_comm]; simp [cc, hk]
  have hdd : (∏ i, ∏ j, d i j) = D^m := by rw [Finset.prod_comm]; simp [cd, hk]
  have hgrid : (∏ i, ∏ j, a i j*d i j/(b i j*c i j)) = r^(m*m) := by
    simp [constant, r, hi, hk, pow_mul, div_pow]
  have hfact : (∏ i, ∏ j, a i j*d i j/(b i j*c i j)) = r^m := by
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, ha, hb, hcc, hdd, r,
      div_pow, mul_pow]
  by_contra hr
  have he := (pow_right_inj₀ hpos hr).mp (hgrid.symm.trans hfact)
  have hmm : m < m*m := by nlinarith [Nat.mul_le_mul_left m hm]
  omega

/-- Under the change of ordered colors (p,q,z,w) to (p,z,q,w), the
cross ratio changes from k to 1-k. They cannot both have absolute value one. -/
lemma no_two_real_cross_ratios (r : ℝ) (h : |r| = 1) (h' : |1-r| = 1) : False := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr] at h
    simp [h] at h'
  · rw [abs_of_neg (lt_of_not_ge hr)] at h
    have hn : 0 ≤ 1-r := by linarith
    rw [abs_of_nonneg hn] at h'
    linarith

end RealFourNet
end

section
open scoped BigOperators
namespace RealFourNet

/-- Compare the product of all affine distances from two vertices of the
same color. The unsigned determinant is invariant under exchanging the two
outer points. -/
lemma rows_constant {I J Z : Type*} [Fintype J] [Fintype Z]
    (A : I → J → I → ℝ) (B : I → Z → I → ℝ) (scaleFactor : I → J → ℝ)
    (e : ∀ i : I, J ≃ Z)
    (scale : ∀ i j k, B i (e i j) k = scaleFactor i j * A i j k)
    (symA : ∀ i j k, A i j k = A k j i) (symB : ∀ i z k, B i z k = B k z i)
    (hne : ∀ i k, i ≠ k → ∀ j, A i j k ≠ 0) :
    ∀ i k, (∏ j, scaleFactor i j) = ∏ j, scaleFactor k j := by
  classical
  have rows (i k : I) : (∏ z, B i z k) = (∏ j, scaleFactor i j) * (∏ j, A i j k) := by
    calc
      _ = ∏ j, B i (e i j) k := ((e i).prod_comp (fun z => B i z k)).symm
      _ = _ := by simp only [scale, Finset.prod_mul_distrib]
  intro i k
  by_cases h : i = k
  · simp [h]
  have hn : (∏ j, A i j k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hne i k h j)
  apply mul_right_cancel₀ hn
  calc
    _ = ∏ z, B i z k := (rows i k).symm
    _ = ∏ z, B k z i := Finset.prod_congr rfl (fun z _ => symB i z k)
    _ = _ := by
      rw [rows]
      exact congrArg (_ * ·) (Finset.prod_congr rfl (fun j _ => symA k j i))

/-- Take the row product but omit the single collinear marked point. The
remaining determinants can now be compared in the transversal direction. -/
lemma deleted_row {J Z : Type*} [Fintype J] [Fintype Z] [DecidableEq J] [DecidableEq Z]
    (A scaleFactor : J → ℝ) (B : Z → ℝ) (e : J ≃ Z)
    (scale : ∀ j, B (e j) = scaleFactor j * A j) (j : J) :
    scaleFactor j * (∏ z ∈ Finset.univ.erase (e j), B z) =
      (∏ j, scaleFactor j) * (∏ k ∈ Finset.univ.erase j, A k) := by
  classical
  have he : (Finset.univ.erase j).map e.toEmbedding = Finset.univ.erase (e j) := by
    ext z
    simp
  rw [← he, Finset.prod_map]
  simp only [Equiv.toEmbedding_apply, scale, Finset.prod_mul_distrib]
  rw [← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

lemma cross_constant {a b c d A B C D P Q X Y : ℝ}
    (hx : X ≠ 0) (hy : Y ≠ 0) (hp : P ≠ 0) (hq : Q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ra : a*P=A*Y) (rb : b*Q=B*Y) (cc : c*P=C*X) (cd : d*Q=D*X) :
    a*d/(b*c) = A*D/(B*C) := by
  have eA : A = a*P/Y := (eq_div_iff hy).2 ra.symm
  have eB : B = b*Q/Y := (eq_div_iff hy).2 rb.symm
  have eC : C = c*P/X := (eq_div_iff hx).2 cc.symm
  have eD : D = d*Q/X := (eq_div_iff hx).2 cd.symm
  rw [eA, eB, eC, eD]
  field_simp

end RealFourNet
end

section
open scoped BigOperators
namespace RealFourNet

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def area (p q r : Plane) : ℝ :=
  |(q 0-p 0)*(r 1-p 1)-(q 1-p 1)*(r 0-p 0)|

private theorem outer (p q r : Plane) : area p q r = area r q p := by
  unfold area
  rw [show (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) =
    -((q 0 - r 0) * (p 1 - r 1) - (q 1 - r 1) * (p 0 - r 0)) by ring, abs_neg]

private theorem swap_last (p q r : Plane) : area p q r = area p r q := by
  unfold area
  rw [show (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) =
    -((r 0 - p 0) * (q 1 - p 1) - (r 1 - p 1) * (q 0 - p 0)) by ring, abs_neg]

private theorem scale_area {x y z : Plane} {t : ℝ} (h : z = (1-t) • x + t • y)
    (w : Plane) : area x z w = |t| * area x y w := by
  subst z
  unfold area
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← abs_mul]
  congr 1
  ring

private theorem reverse {x y z : Plane} {t : ℝ} (h : z = (1-t) • x + t • y) :
    z = (1-(1-t)) • y + (1-t) • x := by simpa only [sub_sub_cancel, add_comm] using h

structure Matches (I J K : Type*) where
  row (i : I) : J ≃ K
  col (j : J) : I ≃ K
  agrees (i : I) (j : J) : row i j = col j i

private theorem scale_rows {I J K : Type*} [Fintype J] [Fintype K]
    (x : I → Plane) (y : J → Plane) (z : K → Plane) (e : ∀ i : I, J ≃ K)
    (t : I → J → ℝ)
    (point : ∀ i j, z (e i j) = (1-t i j) • x i + t i j • y j)
    (distinct : ∀ i k, i ≠ k → ∀ j, area (x i) (y j) (x k) ≠ 0) :
    ∀ i k, (∏ j, |t i j|) = ∏ j, |t k j| := by
  exact rows_constant (fun i j k => area (x i) (y j) (x k))
    (fun i u k => area (x i) (z u) (x k)) (fun i j => |t i j|) e
    (fun i j k => scale_area (point i j) (x k))
    (fun i j k => outer _ _ _) (fun i u k => outer _ _ _) distinct

private theorem scale_deleted {I J K : Type*} [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K]
    (x : I → Plane) (y : J → Plane) (z : K → Plane) (e : ∀ i : I, J ≃ K)
    (t : I → J → ℝ)
    (point : ∀ i j, z (e i j) = (1-t i j) • x i + t i j • y j) (i : I) (j : J) :
    |t i j| * (∏ u ∈ Finset.univ.erase (e i j), area (x i) (z u) (y j)) =
      (∏ k, |t i k|) * (∏ k ∈ Finset.univ.erase j, area (x i) (y k) (y j)) :=
  deleted_row (fun k => area (x i) (y k) (y j)) (fun k => |t i k|)
    (fun u => area (x i) (z u) (y j)) (e i) (fun k => scale_area (point i k) (y j)) j

theorem harmonic {I J Z W : Type*} [Fintype I] [Fintype J] [Fintype Z] [Fintype W]
    {m : ℕ} (hm : 2 ≤ m) (hi : Fintype.card I = m) (hj : Fintype.card J = m)
    (x : I → Plane) (y : J → Plane) (z : Z → Plane) (w : W → Plane)
    (f : Matches I J Z) (g : Matches I J W) (t s : I → J → ℝ)
    (pz : ∀ i j, z (f.row i j) = (1-t i j) • x i + t i j • y j)
    (pw : ∀ i j, w (g.row i j) = (1-s i j) • x i + s i j • y j)
    (data : ∀ i j, t i j ≠ 0 ∧ 1-t i j ≠ 0 ∧ s i j ≠ 0 ∧ 1-s i j ≠ 0)
    (dx : ∀ i j k, i ≠ k → area (x i) (y j) (x k) ≠ 0)
    (dy : ∀ i j l, j ≠ l → area (x i) (y j) (y l) ≠ 0) :
    ∀ i j, |t i j * (1-s i j) / (s i j * (1-t i j))| = 1 := by
  classical
  intro i0 j0
  let A := ∏ j, |t i0 j|
  let B := ∏ j, |s i0 j|
  let C := ∏ i, |1-t i j0|
  let D := ∏ i, |1-s i j0|
  have xvis : ∀ i k, i ≠ k → ∀ j, area (x i) (y j) (x k) ≠ 0 :=
    fun i k h j => dx i j k h
  have yvis : ∀ j l, j ≠ l → ∀ i, area (y j) (x i) (y l) ≠ 0 := by
    intro j l h i
    rw [outer, swap_last, outer]
    exact dy i j l h
  have pcZ (j : J) (i : I) :
      z (f.col j i) = (1-(1-t i j)) • y j + (1-t i j) • x i := by
    rw [← f.agrees]; exact reverse (pz i j)
  have pcW (j : J) (i : I) :
      w (g.col j i) = (1-(1-s i j)) • y j + (1-s i j) • x i := by
    rw [← g.agrees]; exact reverse (pw i j)
  have ra := fun i => scale_rows x y z f.row t pz xvis i i0
  have rb := fun i => scale_rows x y w g.row s pw xvis i i0
  have cc := fun j => scale_rows y x z f.col (fun j i => 1-t i j) pcZ yvis j j0
  have cd := fun j => scale_rows y x w g.col (fun j i => 1-s i j) pcW yvis j j0
  have ha : 0 < A := Finset.prod_pos fun j _ => abs_pos.mpr (data i0 j).1
  have hb : 0 < B := Finset.prod_pos fun j _ => abs_pos.mpr (data i0 j).2.2.1
  have hc : 0 < C := Finset.prod_pos fun i _ => abs_pos.mpr (data i j0).2.1
  have hd : 0 < D := Finset.prod_pos fun i _ => abs_pos.mpr (data i j0).2.2.2
  have point (i : I) (j : J) : |t i j| * |1-s i j| / (|s i j| * |1-t i j|) = A*D/(B*C) := by
    let X := ∏ k ∈ Finset.univ.erase i, area (x i) (x k) (y j)
    let Y := ∏ l ∈ Finset.univ.erase j, area (x i) (y l) (y j)
    let P := ∏ u ∈ Finset.univ.erase (f.row i j), area (x i) (z u) (y j)
    let Q := ∏ u ∈ Finset.univ.erase (g.row i j), area (x i) (w u) (y j)
    have hX : X ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
      intro k hk
      rw [swap_last]
      exact dx i j k (Finset.mem_erase.mp hk).1.symm)
    have hY : Y ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
      intro l hl
      rw [swap_last]
      exact dy i j l (Finset.mem_erase.mp hl).1.symm)
    have r1 : |t i j| * P = A*Y := (scale_deleted x y z f.row t pz i j).trans
      (congrArg (· * Y) (ra i))
    have r2 : |s i j| * Q = B*Y := (scale_deleted x y w g.row s pw i j).trans
      (congrArg (· * Y) (rb i))
    have colz := scale_deleted y x z f.col (fun j i => 1-t i j) pcZ j i
    have colw := scale_deleted y x w g.col (fun j i => 1-s i j) pcW j i
    rw [← f.agrees, cc j] at colz
    rw [← g.agrees, cd j] at colw
    have c1 : |1-t i j| * P=C*X := by
      simpa only [P, X, outer (y j) _ (x i)] using colz
    have c2 : |1-s i j| * Q=D*X := by
      simpa only [Q, X, outer (y j) _ (x i)] using colw
    have hP : P ≠ 0 := by rintro h; rw [h, mul_zero] at r1; exact mul_ne_zero ha.ne' hY r1.symm
    have hQ : Q ≠ 0 := by rintro h; rw [h, mul_zero] at r2; exact mul_ne_zero hb.ne' hY r2.symm
    exact cross_constant hX hY hP hQ (abs_ne_zero.mpr (data i j).2.2.1)
      (abs_ne_zero.mpr (data i j).2.1) r1 r2 c1 c2
  have h := unit_modulus hm hi hj (fun i j => |t i j|) (fun i j => |s i j|)
    (fun i j => |1-t i j|) (fun i j => |1-s i j|)
    ra rb cc cd (div_pos (mul_pos ha hd) (mul_pos hb hc)) point
  simpa only [abs_div, abs_mul] using (point i0 j0).trans h

end RealFourNet
end

section
open EuclideanGeometry
open scoped Classical
namespace RealFourNet
private lemma line_eq_of_mem_mem {p q x y : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hpq : p ≠ q) (hL : line[ℝ, p, q] = L)
    (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) :
    line[ℝ, x, y] = L := by
  have hle : line[ℝ, x, y] ≤ L := affineSpan_le.mpr (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  have hdir_le : (line[ℝ, x, y]).direction ≤ L.direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  have hfin2 : Module.finrank ℝ L.direction = 1 := by
    rw [← hL, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (line[ℝ, x, y]).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)
  exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨x, left_mem_affineSpan_pair ℝ x y, hx⟩

private theorem mem_of_area_zero {p q r : Plane} (hne : p ≠ q) (h : area p q r = 0) :
    r ∈ line[ℝ, p, q] := by
  have hdet := abs_eq_zero.mp h
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  by_cases h0 : p 0 = q 0
  · have h1 : q 1 - p 1 ≠ 0 := by
      intro he
      apply hne
      ext i
      fin_cases i
      · exact h0
      · exact (sub_eq_zero.mp he).symm
    refine ⟨(r 1-p 1)/(q 1-p 1), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> dsimp <;> field_simp <;> nlinarith only [hdet, h0]
  · have hne0 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm (show p 0 ≠ q 0 from h0))
    refine ⟨(r 0-p 0)/(q 0-p 0), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> dsimp <;> field_simp <;> linarith only [hdet]

private theorem unique_color {V : Finset Plane} {L : AffineSubspace ℝ Plane}
    (h : (V.filter (fun x => x ∈ L)).card = 1) : ∃! p : V, (p : Plane) ∈ L := by
  obtain ⟨p, ep⟩ := Finset.card_eq_one.mp h
  have hpf : p ∈ V.filter (fun x => x ∈ L) := by rw [ep]; exact Finset.mem_singleton_self _
  refine ⟨⟨p, (Finset.mem_filter.mp hpf).1⟩, (Finset.mem_filter.mp hpf).2, ?_⟩
  intro q hq
  apply Subtype.ext
  have hqf := Finset.mem_filter.mpr ⟨q.prop, hq⟩
  rwa [ep, Finset.mem_singleton] at hqf

theorem complete_pairs {S U V : Finset Plane} {A : Finset (AffineSubspace ℝ Plane)}
    (hd : Disjoint U V) (m : A.card = U.card*V.card)
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set Plane) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1) :
    ∀ u : U, ∀ v : V, line[ℝ,(u:Plane),(v:Plane)] ∈ A := by
  classical
  let f : Plane × Plane → AffineSubspace ℝ Plane := fun p => line[ℝ,p.1,p.2]
  have sub : A ⊆ (U ×ˢ V).image f := by
    intro L hL
    obtain ⟨hL4, hU, hV⟩ := rich L hL
    obtain ⟨p, _, q, _, hpq, he⟩ := hL4.1
    obtain ⟨u, hu, _⟩ := unique_color hU
    obtain ⟨v, hv, _⟩ := unique_color hV
    have huv : (u:Plane) ≠ (v:Plane) := by
      intro e
      exact Finset.disjoint_left.mp hd u.prop (e ▸ v.prop)
    exact Finset.mem_image.mpr ⟨((u:Plane),(v:Plane)), Finset.mem_product.mpr ⟨u.prop,v.prop⟩,
      line_eq_of_mem_mem hpq he huv hu hv⟩
  have hcard : ((U ×ˢ V).image f).card ≤ A.card := by
    rw [m, ← Finset.card_product]
    exact Finset.card_image_le
  have e := Finset.eq_of_subset_of_card_le sub hcard
  intro u v
  rw [e]
  exact Finset.mem_image.mpr ⟨((u:Plane),(v:Plane)),Finset.mem_product.mpr ⟨u.prop,v.prop⟩,rfl⟩

noncomputable def pick {V : Finset Plane} {L : AffineSubspace ℝ Plane}
    (h : (V.filter (fun p => p ∈ L)).card = 1) : V := (unique_color h).choose

private theorem pick_mem {V : Finset Plane} {L : AffineSubspace ℝ Plane}
    (h : (V.filter (fun p => p ∈ L)).card = 1) : (pick h : Plane) ∈ L :=
  (unique_color h).choose_spec.1

private theorem pick_eq {V : Finset Plane} {L : AffineSubspace ℝ Plane}
    (h : (V.filter (fun p => p ∈ L)).card = 1) {v : V} (hv : (v:Plane) ∈ L) : v = pick h :=
  (unique_color h).choose_spec.2 _ hv

private theorem separate {U V : Finset Plane} (h : Disjoint U V) (p : U) (q : V) :
    (p:Plane) ≠ (q:Plane) := by
  intro he
  exact Finset.disjoint_left.mp h p.prop (he ▸ q.prop)

private theorem same_line {S : Finset Plane} {L M : AffineSubspace ℝ Plane} {p q : Plane}
    (hL : L ∈ linesWithPointsFor 4 (S : Set Plane)) (hM : M ∈ linesWithPointsFor 4 (S : Set Plane))
    (hne : p ≠ q) (hpL : p ∈ L) (hqL : q ∈ L) (hpM : p ∈ M) (hqM : q ∈ M) : L = M := by
  obtain ⟨a, _, b, _, hab, e⟩ := hL.1
  obtain ⟨c, _, d, _, hcd, f⟩ := hM.1
  exact (line_eq_of_mem_mem hab e hne hpL hqL).symm.trans (line_eq_of_mem_mem hcd f hne hpM hqM)

private theorem map_exists {S U V Z : Finset Plane} {A : Finset (AffineSubspace ℝ Plane)}
    (uv : Disjoint U V) (uz : Disjoint U Z) (vz : Disjoint V Z)
    (cu : U.card = Z.card) (cv : V.card = Z.card)
    (full : ∀ x : U, ∀ y : V, line[ℝ,(x:Plane),(y:Plane)] ∈ A)
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set Plane) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1 ∧
      (Z.filter (fun p => p ∈ L)).card = 1) :
    ∃ e : Matches U V Z, ∃ t : U → V → ℝ,
      (∀ x y, (e.row x y : Plane) = (1-t x y) • (x:Plane) + t x y • (y:Plane)) ∧
      (∀ x y, t x y ≠ 0 ∧ 1-t x y ≠ 0) := by
  classical
  let lineOf (x : U) (y : V) := line[ℝ,(x:Plane),(y:Plane)]
  let f (x : U) (y : V) : Z := pick (rich _ (full x y)).2.2.2
  have hm (x : U) (y : V) : (f x y : Plane) ∈ lineOf x y := pick_mem _
  have ri (x : U) : Function.Injective (f x) := by
    intro y y' eq
    have hq : (f x y : Plane) ∈ lineOf x y' := by simpa only [eq] using hm x y'
    have e : lineOf x y = lineOf x y' := same_line
      (rich _ (full x y)).1 (rich _ (full x y')).1 (separate uz x (f x y))
      (left_mem_affineSpan_pair _ _ _) (hm x y) (left_mem_affineSpan_pair _ _ _) hq
    have hy' : (y':Plane) ∈ lineOf x y := e ▸ right_mem_affineSpan_pair ℝ (x:Plane) (y':Plane)
    exact (unique_color (rich _ (full x y)).2.2.1).unique (right_mem_affineSpan_pair _ _ _) hy'
  have ci (y : V) : Function.Injective (fun x => f x y) := by
    intro x x' eq
    have hq : (f x y : Plane) ∈ lineOf x' y := by simpa only [eq] using hm x' y
    have e : lineOf x y = lineOf x' y := same_line
      (rich _ (full x y)).1 (rich _ (full x' y)).1 (separate vz y (f x y))
      (right_mem_affineSpan_pair _ _ _) (hm x y) (right_mem_affineSpan_pair _ _ _) hq
    have hx' : (x':Plane) ∈ lineOf x y := e ▸ left_mem_affineSpan_pair ℝ (x':Plane) (y:Plane)
    exact (unique_color (rich _ (full x y)).2.1).unique (left_mem_affineSpan_pair _ _ _) hx'
  let e : Matches U V Z := {
    row := fun x => Equiv.ofBijective (f x) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨ri x, by simpa using cv⟩)
    col := fun y => Equiv.ofBijective (fun x => f x y) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨ci y, by simpa using cu⟩)
    agrees := fun _ _ => rfl }
  have ha (x : U) (y : V) : ∃ r : ℝ, AffineMap.lineMap (x:Plane) (y:Plane) r = (f x y : Plane) :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hm x y)
  let t (x : U) (y : V) : ℝ := (ha x y).choose
  have pw (x : U) (y : V) : (e.row x y : Plane) = (1-t x y) • (x:Plane) + (t x y) • (y:Plane) := by
    rw [← AffineMap.lineMap_apply_module]
    exact (ha x y).choose_spec.symm
  refine ⟨e,t,pw, fun x y => ?_⟩
  have h := pw x y
  constructor
  · intro eq
    rw [eq] at h
    exact (separate uz x (e.row x y)).symm (by simpa using h)
  · intro eq
    have he : t x y = 1 := by linarith
    rw [he] at h
    exact (separate vz y (e.row x y)).symm (by simpa using h)

private theorem visible {U V : Finset Plane} {A : Finset (AffineSubspace ℝ Plane)}
    (uv : Disjoint U V) (full : ∀ x : U, ∀ y : V, line[ℝ,(x:Plane),(y:Plane)] ∈ A)
    (unique : ∀ L ∈ A, (U.filter (fun p => p ∈ L)).card = 1 ∧
      (V.filter (fun p => p ∈ L)).card = 1) :
    (∀ (i : U) (j : V) (k : U), i ≠ k → area (i:Plane) (j:Plane) (k:Plane) ≠ 0) ∧
    (∀ (i : U) (j : V) (l : V), j ≠ l → area (i:Plane) (j:Plane) (l:Plane) ≠ 0) := by
  constructor
  · intro i j k hik h
    have hm := mem_of_area_zero (separate uv i j) h
    exact hik ((unique_color (unique _ (full i j)).1).unique (left_mem_affineSpan_pair _ _ _) hm)
  · intro i j l hjl h
    have hm := mem_of_area_zero (separate uv i j) h
    exact hjl ((unique_color (unique _ (full i j)).2).unique (right_mem_affineSpan_pair _ _ _) hm)

private theorem unique_parameter {p q z : Plane} (hpq : p ≠ q) {t s : ℝ}
    (ht : z = (1-t) • p + t • q) (hs : z = (1-s) • p + s • q) : t = s := by
  apply AffineMap.lineMap_injective (k := ℝ) hpq
  simpa only [AffineMap.lineMap_apply_module] using ht.symm.trans hs

private theorem affine_on_line {p q z : Plane} {t : ℝ}
    (h : z = (1-t) • p + t • q) : z ∈ line[ℝ,p,q] := by
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    ⟨t, by simpa only [AffineMap.lineMap_apply_module] using h.symm⟩

theorem harmonic_line {S U V Z W : Finset Plane} {A : Finset (AffineSubspace ℝ Plane)}
    (m : 2 ≤ U.card) (cv : V.card = U.card) (cz : Z.card = U.card) (cw : W.card = U.card)
    (mA : A.card = U.card^2)
    (uv : Disjoint U V) (uz : Disjoint U Z) (uw : Disjoint U W)
    (vz : Disjoint V Z) (vw : Disjoint V W)
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set Plane) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1 ∧
      (Z.filter (fun p => p ∈ L)).card = 1 ∧ (W.filter (fun p => p ∈ L)).card = 1)
    {L : AffineSubspace ℝ Plane} (hl : L ∈ A) (x : U) (y : V) (z : Z) (w : W)
    (hx : (x:Plane) ∈ L) (hy : (y:Plane) ∈ L) (hz : (z:Plane) ∈ L) (hw : (w:Plane) ∈ L)
    {t s : ℝ} (ht : (z:Plane) = (1-t) • (x:Plane) + t • (y:Plane))
    (hs : (w:Plane) = (1-s) • (x:Plane) + s • (y:Plane)) :
    |t*(1-s)/(s*(1-t))| = 1 := by
  classical
  have hc : A.card = U.card*V.card := by simpa [cv, pow_two] using mA
  have full := complete_pairs uv hc (fun L h => ⟨(rich L h).1, (rich L h).2.1, (rich L h).2.2.1⟩)
  have ⟨e, tZ, ptZ, goodZ⟩ := map_exists uv uz vz cz.symm (cv.trans cz.symm) full
    (fun L h => ⟨(rich L h).1,(rich L h).2.1,(rich L h).2.2.1,(rich L h).2.2.2.1⟩)
  have ⟨g, tW, ptW, goodW⟩ := map_exists uv uw vw cw.symm (cv.trans cw.symm) full
    (fun L h => ⟨(rich L h).1,(rich L h).2.1,(rich L h).2.2.1,(rich L h).2.2.2.2⟩)
  obtain ⟨dx, dy⟩ := visible uv full (fun L h => ⟨(rich L h).2.1,(rich L h).2.2.1⟩)
  have h := harmonic m (by simp : Fintype.card U = U.card) (by simpa using cv : Fintype.card V = U.card)
    (fun i : U => (i:Plane)) (fun j : V => (j:Plane)) (fun u : Z => (u:Plane))
    (fun u : W => (u:Plane)) e g tZ tW ptZ ptW
    (fun i j => ⟨(goodZ i j).1,(goodZ i j).2,(goodW i j).1,(goodW i j).2⟩) dx dy x y
  obtain ⟨p, _, q, _, hpq, eL⟩ := (rich L hl).1.1
  have el := line_eq_of_mem_mem hpq eL (separate uv x y) hx hy
  have wz : (e.row x y : Plane) ∈ L := el ▸ affine_on_line (ptZ x y)
  have ww : (g.row x y : Plane) ∈ L := el ▸ affine_on_line (ptW x y)
  have ez : e.row x y = z := (unique_color (rich L hl).2.2.2.1).unique wz hz
  have ew : g.row x y = w := (unique_color (rich L hl).2.2.2.2).unique ww hw
  have tz := unique_parameter (separate uv x y) (by simpa only [ez] using ptZ x y) ht
  have tw := unique_parameter (separate uv x y) (by simpa only [ew] using ptW x y) hs
  simpa only [tz,tw] using h

theorem no_real_dual_four_net {S U V Z W : Finset Plane} {A : Finset (AffineSubspace ℝ Plane)}
    (m : 2 ≤ U.card) (cv : V.card = U.card) (cz : Z.card = U.card) (cw : W.card = U.card)
    (mA : A.card = U.card^2)
    (uv : Disjoint U V) (uz : Disjoint U Z) (uw : Disjoint U W)
    (vz : Disjoint V Z) (vw : Disjoint V W) (zw : Disjoint Z W)
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set Plane) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1 ∧
      (Z.filter (fun p => p ∈ L)).card = 1 ∧ (W.filter (fun p => p ∈ L)).card = 1) : False := by
  classical
  have mpos : 0 < U.card := by omega
  obtain ⟨L, hl⟩ := Finset.card_pos.mp (show 0 < A.card by rw [mA]; positivity)
  obtain ⟨x, hx, _⟩ := unique_color (rich L hl).2.1
  obtain ⟨y, hy, _⟩ := unique_color (rich L hl).2.2.1
  obtain ⟨z, hz, _⟩ := unique_color (rich L hl).2.2.2.1
  obtain ⟨w, hw, _⟩ := unique_color (rich L hl).2.2.2.2
  obtain ⟨p, _, q, _, hpq, eL⟩ := (rich L hl).1.1
  have exy := line_eq_of_mem_mem hpq eL (separate uv x y) hx hy
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (exy.symm ▸ hz)
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (exy.symm ▸ hw)
  have t0 : t ≠ 0 := by rintro rfl; exact separate uz x z (by simpa using ht)
  have t1 : t ≠ 1 := by rintro rfl; exact separate vz y z (by simpa using ht)
  have s0 : s ≠ 0 := by rintro rfl; exact separate uw x w (by simpa using hs)
  have h := harmonic_line m cv cz cw mA uv uz uw vz vw rich hl x y z w hx hy hz hw
    (by simpa only [AffineMap.lineMap_apply_module] using ht.symm)
    (by simpa only [AffineMap.lineMap_apply_module] using hs.symm)
  have r1 : AffineMap.lineMap (x:Plane) (z:Plane) (1/t) = (y:Plane) := by
    rw [← ht, AffineMap.lineMap_lineMap_right]
    simp [t0]
  have r2 : AffineMap.lineMap (x:Plane) (z:Plane) (s/t) = (w:Plane) := by
    rw [← ht, AffineMap.lineMap_lineMap_right, div_mul_cancel₀ s t0, hs]
  have h' := harmonic_line m cz cv cw mA uz uv uw vz.symm zw
    (fun L h => ⟨(rich L h).1,(rich L h).2.1,(rich L h).2.2.2.1,(rich L h).2.2.1,
      (rich L h).2.2.2.2⟩) hl x z y w hx hz hy hw
    (by simpa only [AffineMap.lineMap_apply_module] using r1.symm)
    (by simpa only [AffineMap.lineMap_apply_module] using r2.symm)
  have ht' : t-1 ≠ 0 := sub_ne_zero.mpr t1
  have ht'' : 1-t ≠ 0 := sub_ne_zero.mpr t1.symm
  have change : (1/t)*(1-s/t)/((s/t)*(1-1/t)) = 1 - t*(1-s)/(s*(1-t)) := by
    field_simp
    ring
  exact no_two_real_cross_ratios _ h (change ▸ h')

end RealFourNet
end

section
open Polynomial
open scoped BigOperators Polynomial
namespace RealFourNetPencil

/-- A polynomial in the intercept coordinate, with polynomial slope coefficients,
vanishing identically on all rows indexed by a finite set, is divisible by
the product of all those row equations. Distinct slopes are not needed. -/
lemma full_row_factors (F : ℝ[X][X]) (rows : Finset ℝ[X])
    (h : ∀ u ∈ rows, F.eval u = 0) :
    (∏ u ∈ rows, (X-C u)) ∣ F := by
  classical
  by_cases hF : F = 0
  · simp [hF]
  have hle : rows.val ≤ F.roots :=
    Finset.val_le_iff_val_subset.mpr (fun u hu => (F.mem_roots hF).mpr (h u hu))
  exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hF rows.val).2 hle

/-- Deficient rows can be filled: after factoring out the full rows, more
remaining covered nodes than the residual degree force the row polynomial
to vanish. Multiple intersections of initially missing rows are allowed. -/
lemma complete_row (F : ℝ[X][X]) (rows : Finset ℝ[X]) (u : ℝ[X])
    (nodes : Finset ℝ) (m : ℕ)
    (full : ∀ v ∈ rows, F.eval v = 0)
    (linear : ∀ v ∈ rows, (u-v).natDegree = 1)
    (bounded : (F.eval u).natDegree ≤ m)
    (vanish : ∀ x ∈ nodes, (F.eval u).eval x = 0)
    (transverse : ∀ x ∈ nodes, ∀ v ∈ rows, (u-v).eval x ≠ 0)
    (count : m < rows.card + nodes.card) : F.eval u = 0 := by
  classical
  obtain ⟨Q, hQ⟩ := full_row_factors F rows full
  let L : ℝ[X] := ∏ v ∈ rows, (u-v)
  have hF : F.eval u = L * Q.eval u := by
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, L]
  have nz (v : ℝ[X]) (hv : v ∈ rows) : u-v ≠ 0 := by
    intro e
    have h := linear v hv
    simp [e] at h
  have hn : L ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
  have hd : L.natDegree = rows.card := by
    dsimp [L]
    rw [Polynomial.natDegree_prod _ _ nz]
    calc
      _ = ∑ _v ∈ rows, 1 := Finset.sum_congr rfl linear
      _ = _ := by simp
  by_cases h : Q.eval u = 0
  · simp [hF,h]
  rw [hF, Polynomial.natDegree_mul hn h, hd] at bounded
  have he : ∀ x ∈ nodes, (Q.eval u).eval x = 0 := by
    intro x hx
    have hz := vanish x hx
    rw [hF, Polynomial.eval_mul] at hz
    apply (mul_eq_zero.mp hz).resolve_left
    simpa only [L, Polynomial.eval_prod] using (Finset.prod_ne_zero_iff.mpr (transverse x hx) :
      (∏ v ∈ rows, (u-v).eval x) ≠ 0)
  have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (Q.eval u) nodes he (by omega)
  exact (h hzero).elim

/-- A family with g deficient rows and d missing edges leaves every deficient
row with more than g covered nodes whenever d ≤ m−2. -/
lemma numerical_completion (m d g missing : ℕ) (hmd : d+2 ≤ m)
    (hrow : missing+g ≤ d+1) : g < m-missing := by omega

end RealFourNetPencil
end

section
open Polynomial
open scoped BigOperators Polynomial
namespace RealFourNetPencil

/-- Two degree-m polynomials sharing m distinct roots differ only by a scalar. -/
lemma proportional_on_full_row (f g : ℝ[X]) (s : Finset ℝ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hdf : f.natDegree = s.card) (hdg : g.natDegree = s.card)
    (vf : ∀ t ∈ s, f.eval t = 0) (vg : ∀ t ∈ s, g.eval t = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ f = C c * g := by
  classical
  have rf : f.roots = s.val := f.roots_eq_of_natDegree_le_card_of_ne_zero vf hdf.le hf
  have rg : g.roots = s.val := g.roots_eq_of_natDegree_le_card_of_ne_zero vg hdg.le hg
  have ef := f.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [rf]; exact hdf.symm)
  have eg := g.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [rg]; exact hdg.symm)
  rw [rf] at ef
  rw [rg] at eg
  have hn : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  refine ⟨f.leadingCoeff / g.leadingCoeff, div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf) hn, ?_⟩
  calc
    f = C f.leadingCoeff * (s.val.map (fun a => X-C a)).prod := ef.symm
    _ = C (f.leadingCoeff / g.leadingCoeff) * (C g.leadingCoeff * (s.val.map (fun a => X-C a)).prod) := by
      rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hn]
    _ = _ := by rw [eg]

/-- Two specializations of a bivariate form agree at the crossing of their
row graphs. -/
lemma crossing_value (F : ℝ[X][X]) (r s : ℝ[X]) (t : ℝ) (h : r.eval t = s.eval t) :
    (F.eval r).eval t = (F.eval s).eval t := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add, hp, hq]
  | monomial n a => simp only [Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_pow, h]

/-- The proportionality factor on the different full rows is the same as
soon as an intersection of each pair is outside the denominator curve. -/
lemma same_constant (F G : ℝ[X][X]) (rows : Finset ℝ[X])
    (full : ∀ r ∈ rows, ∃ c : ℝ, (F.eval r) = C c * (G.eval r))
    (cross : ∀ r ∈ rows, ∀ s ∈ rows, r ≠ s →
      ∃ t : ℝ, r.eval t = s.eval t ∧ (G.eval r).eval t ≠ 0) :
    ∃ c : ℝ, ∀ r ∈ rows, F.eval r = C c * G.eval r := by
  classical
  by_cases he : rows.Nonempty
  · obtain ⟨u,hu⟩ := he
    obtain ⟨c,hc⟩ := full u hu
    refine ⟨c,fun r hr => ?_⟩
    by_cases hru : r = u
    · simpa [hru] using hc
    obtain ⟨d,hd⟩ := full r hr
    obtain ⟨t,ht,hg⟩ := cross r hr u hu hru
    have ef := crossing_value F r u t ht
    have eg := crossing_value G r u t ht
    rw [hd, hc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_C, ← eg] at ef
    exact (mul_right_cancel₀ hg ef) ▸ hd
  · exact ⟨0,fun r hr => (he ⟨r,hr⟩).elim⟩

end RealFourNetPencil
end

section
open scoped BigOperators Classical
namespace RealFourNetPencil

/-- With at most m-2 holes in an m by m grid, each row has more
marked nodes than the total number of deficient rows. -/
lemma grid_count {I : Type*} (U : Finset I) (deg : I → ℕ) (m : ℕ)
    (card : U.card = m) (le : ∀ i ∈ U, deg i ≤ m)
    (few : (∑ i ∈ U, (m-deg i))+2 ≤ m)
    (i : I) (hi : i ∈ U) (hne : deg i ≠ m) :
    m < (U.filter (fun k => deg k = m)).card + deg i := by
  classical
  let B := U.filter (fun k => deg k ≠ m)
  have hiB : i ∈ B := Finset.mem_filter.mpr ⟨hi,hne⟩
  have hh : (B.erase i).card ≤ ∑ j ∈ U.erase i, (m-deg j) := by
    calc
      (B.erase i).card = ∑ _j ∈ B.erase i, 1 := by simp
      _ ≤ ∑ j ∈ B.erase i, (m-deg j) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hjU,hjB⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hj).2
        have := le j hjU
        omega
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.erase_subset_erase i (Finset.filter_subset _ _)
        · intros
          exact Nat.zero_le _
  have hsum := U.sum_erase_add (fun j => m-deg j) hi
  have hp := U.card_filter_add_card_filter_not (fun j => deg j=m)
  change (U.filter (fun k => deg k=m)).card + B.card = U.card at hp
  have he := Finset.card_erase_add_one hiB
  have := le i hi
  omega

/-- The number of holes is the sum of the missing row degrees. -/
lemma total_deficit {I : Type*} (U : Finset I) (deg : I → ℕ) (m : ℕ)
    (card : U.card = m) (le : ∀ i ∈ U, deg i ≤ m) :
    (∑ i ∈ U, (m-deg i)) + (∑ i ∈ U, deg i) = m^2 := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ U, m := Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (le i hi))
    _ = m^2 := by simp [card, pow_two]

end RealFourNetPencil
end

section
open Polynomial
open scoped BigOperators Polynomial Classical
namespace RealFourNetPencil

noncomputable def curve (B : Finset ℝ[X]) : ℝ[X][X] :=
  ∏ p ∈ B, (X-C p)

lemma curve_row (B : Finset ℝ[X]) (r : ℝ[X]) :
    (curve B).eval r = ∏ p ∈ B,(r-p) := by
  simp only [curve, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X]

lemma curve_node (B : Finset ℝ[X]) (r : ℝ[X]) (t : ℝ) :
    ((curve B).eval r).eval t = 0 ↔ ∃ b ∈ B,r.eval t = b.eval t := by
  simp only [curve_row, Polynomial.eval_prod, Polynomial.eval_sub, Finset.prod_eq_zero_iff,
    sub_eq_zero]

lemma curve_degree (B : Finset ℝ[X]) (r : ℝ[X])
    (linear : ∀ p ∈ B, (r-p).natDegree = 1) :
    ((curve B).eval r).natDegree = B.card ∧ (curve B).eval r ≠ 0 := by
  have nz (p) (hp : p ∈ B) : r-p ≠ 0 := by
    intro h
    have e := linear p hp
    simp [h] at e
  rw [curve_row]
  constructor
  · rw [Polynomial.natDegree_prod _ _ nz]
    calc
      _ = ∑ _p ∈ B,1 := Finset.sum_congr rfl linear
      _ = _ := by simp
  · exact Finset.prod_ne_zero_iff.mpr nz

/-- Each specified node belongs to both curves. A grid with at most m–2
holes, with full-row crossings off the curves and simple covered nodes,
forces the curves to agree up to a constant on every row of the grid. -/
theorem propagate (U V Z : Finset ℝ[X]) (node : ℝ[X] → Finset ℝ)
    (m : ℕ) (cu : U.card=m) (cv : V.card=m) (cz : Z.card=m)
    (sz : ∀ r ∈ U, (node r).card ≤ m)
    (holes : (∑ r ∈ U,(m-(node r).card))+2 ≤ m)
    (uv : ∀ r ∈ U, ∀ v ∈ V,(r-v).natDegree=1)
    (uz : ∀ r ∈ U, ∀ z ∈ Z,(r-z).natDegree=1)
    (uu : ∀ r ∈ U, ∀ s ∈ U,r≠s → (r-s).natDegree=1)
    (nv : ∀ r ∈ U, ∀ x ∈ node r,∃ v ∈ V, r.eval x=v.eval x)
    (nz : ∀ r ∈ U, ∀ x ∈ node r,∃ z ∈ Z, r.eval x=z.eval x)
    (transverse : ∀ r ∈ U,∀ s ∈ U, r≠s → ∀ x ∈ node r, r.eval x ≠ s.eval x)
    (cross : ∀ r ∈ U,(node r).card=m → ∀ s ∈ U,(node s).card=m → r≠s →
      ∃ t : ℝ, r.eval t=s.eval t ∧ ∀ v ∈ V, r.eval t≠v.eval t) :
    ∃ c : ℝ,∀ r ∈ U,(curve Z).eval r = C c * (curve V).eval r := by
  classical
  let B := U.filter (fun r => (node r).card=m)
  have dv r (hr : r ∈ U) := curve_degree V r (uv r hr)
  have dz r (hr : r ∈ U) := curve_degree Z r (uz r hr)
  have full (r) (hr : r ∈ B) : ∃ c : ℝ, (curve Z).eval r = C c * (curve V).eval r := by
    obtain ⟨hu,hn⟩ := Finset.mem_filter.mp hr
    obtain ⟨c,_,hc⟩ := proportional_on_full_row _ _ (node r) (dz r hu).2 (dv r hu).2
      ((dz r hu).1.trans (cz.trans hn.symm)) ((dv r hu).1.trans (cv.trans hn.symm))
      (fun t ht => (curve_node Z r t).2 (nz r hu t ht))
      (fun t ht => (curve_node V r t).2 (nv r hu t ht))
    exact ⟨c,hc⟩
  have sep (r) (hr : r ∈ B) (s) (hs : s ∈ B) (hne : r≠s) :
      ∃ t : ℝ, r.eval t=s.eval t ∧ ((curve V).eval r).eval t ≠ 0 := by
    obtain ⟨hrU,hrN⟩ := Finset.mem_filter.mp hr
    obtain ⟨hsU,hsN⟩ := Finset.mem_filter.mp hs
    obtain ⟨t,ht,hg⟩ := cross r hrU hrN s hsU hsN hne
    exact ⟨t,ht,fun eq => by
      obtain ⟨v,hv,he⟩ := (curve_node V r t).1 eq
      exact hg v hv he⟩
  obtain ⟨c,hc⟩ := same_constant (curve Z) (curve V) B full sep
  let F := curve Z - C (C c)*(curve V)
  have spec (r : ℝ[X]) : F.eval r = (curve Z).eval r-C c*(curve V).eval r := by simp [F]
  refine ⟨c,fun r hr => ?_⟩
  by_cases hf : r∈B
  · exact hc r hf
  have ne : (node r).card ≠ m := fun eq => hf (Finset.mem_filter.mpr ⟨hr,eq⟩)
  have he := complete_row F B r (node r) m
    (fun s hs => by rw [spec,hc s hs,sub_self])
    (fun s hs => uu r hr s (Finset.mem_filter.mp hs).1 (fun eq => hf (eq ▸ hs)))
    (by
      rw [spec]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((dz r hr).1.trans cz).le
        ((Polynomial.natDegree_C_mul_le c ((curve V).eval r)).trans ((dv r hr).1.trans cv).le)))
    (fun x hx => by rw [spec,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
      (curve_node Z r x).2 (nz r hr x hx),(curve_node V r x).2 (nv r hr x hx)]; simp)
    (fun x hx s hs => by
      rw [Polynomial.eval_sub]
      exact sub_ne_zero.mpr
        (transverse r hr s (Finset.mem_filter.mp hs).1 (fun eq => hf (eq ▸ hs)) x hx))
    (grid_count U (fun r => (node r).card) m cu sz holes r hr ne)
  exact sub_eq_zero.mp ((spec r).symm.trans he)

end RealFourNetPencil
end

section
open EuclideanGeometry Polynomial
open scoped Classical Polynomial
namespace RealFourNetPencil
open RealFourNet

def horizontal (c : ℝ) (p : Plane) := p 0 + c*p 1

/-- One affine shear separates the first coordinates of every pair in a finite set. -/
theorem separating_chart (S : Finset Plane) :
    ∃ c : ℝ, Set.InjOn (horizontal c) (S : Set Plane) := by
  classical
  let exceptions := (S ×ˢ S).image (fun pq => (pq.2 0 - pq.1 0)/(pq.1 1 - pq.2 1))
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset exceptions
  refine ⟨c,fun p hp q hq he => ?_⟩
  by_cases ev : p 1 = q 1
  · have eh : p 0 = q 0 := by simpa [horizontal,ev] using he
    ext i
    fin_cases i
    · exact eh
    · exact ev
  · exfalso
    apply hc
    refine Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr ev)).2
    dsimp [horizontal] at he
    linarith only [he]

noncomputable def dual (c : ℝ) (p : Plane) : ℝ[X] :=
  C (p 1) - C (horizontal c p)*X
noncomputable def tangent (c : ℝ) (p q : Plane) : ℝ :=
  (p 1 - q 1)/(horizontal c p-horizontal c q)

theorem dual_eval (c : ℝ) (p : Plane) (x : ℝ) :
    (dual c p).eval x = p 1 - horizontal c p*x := by simp [dual]

theorem crossing (c : ℝ) (p q : Plane) (hne : horizontal c p ≠ horizontal c q) :
    (dual c p).eval (tangent c p q) = (dual c q).eval (tangent c p q) := by
  simp only [dual_eval,tangent]
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem unique_crossing (c : ℝ) (p q : Plane) (t : ℝ)
    (hd : horizontal c p ≠ horizontal c q) (e : (dual c p).eval t=(dual c q).eval t) :
    t = tangent c p q := by
  apply (eq_div_iff (sub_ne_zero.mpr hd)).mpr
  simp only [dual_eval] at e
  linarith only [e]

theorem linear_difference (c : ℝ) (p q : Plane) (hne : horizontal c p ≠ horizontal c q) :
    (dual c p - dual c q).natDegree = 1 := by
  have he : dual c p-dual c q = C (horizontal c q-horizontal c p)*X + C (p 1-q 1) := by
    simp only [dual, map_sub]
    ring
  rw [he, natDegree_add_C, natDegree_C_mul_X _ (sub_ne_zero.mpr hne.symm)]

theorem dual_injective (c : ℝ) (S : Finset Plane)
    (good : Set.InjOn (horizontal c) (S : Set Plane)) :
    Set.InjOn (dual c) (S : Set Plane) := by
  intro p hp q hq e
  by_contra h
  have := linear_difference c p q (fun eq => h (good hp hq eq))
  simp [e] at this

/-- A root shared by three dual lines is an affine incidence in the primal plane. -/
theorem point_on_line_iff (c : ℝ) (p q r : Plane) (hd : horizontal c p ≠ horizontal c q) :
    r ∈ line[ℝ,p,q] ↔
    (dual c p).eval (tangent c p q) = (dual c r).eval (tangent c p q) := by
  have hqp : horizontal c q - horizontal c p ≠ 0 := sub_ne_zero.mpr hd.symm
  have hpq : horizontal c p - horizontal c q ≠ 0 := sub_ne_zero.mpr hd
  constructor
  · intro h
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    rw [← ht, AffineMap.lineMap_apply_module]
    have e0 : horizontal c ((1-t) • p+t • q) = (1-t)*horizontal c p+t*horizontal c q := by
      simp only [horizontal,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    simp only [dual_eval,tangent,e0,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    field_simp [hpq]
    ring
  · intro e
    simp only [dual_eval,tangent] at e
    field_simp [hpq] at e
    let t := (horizontal c r-horizontal c p)/(horizontal c q-horizontal c p)
    have ex : horizontal c r = (1-t)*horizontal c p+t*horizontal c q := by
      dsimp [t]
      field_simp [hqp]
      ring
    have ey : r 1 = (1-t)*p 1+t*q 1 := by
      dsimp [t]
      field_simp [hqp]
      linarith only [e]
    have e0 : r 0 = (1-t)*p 0+t*q 0 := by
      dsimp [horizontal] at ex
      nlinarith only [ex, congrArg (c * ·) ey]
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨t,?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    fin_cases i
    · exact e0.symm
    · exact ey.symm

end RealFourNetPencil
end

section
open EuclideanGeometry Polynomial
open scoped BigOperators Polynomial Classical
namespace RealFourNetPencil
open RealFourNet

abbrev Lines := Finset (AffineSubspace ℝ Plane)

noncomputable def covered (V : Finset Plane) (A : Lines) (u : Plane) :=
  V.filter (fun v => line[ℝ,u,v] ∈ A)
noncomputable def nodes (c : ℝ) (V : Finset Plane) (A : Lines) (u : Plane) :=
  (covered V A u).image (tangent c u)

lemma class_distinct {U V : Finset Plane} (h : Disjoint U V)
    {u v : Plane} (hu : u∈U) (hv : v∈V) : u ≠ v := by
  intro e
  exact Finset.disjoint_left.mp h hu (e ▸ hv)

lemma single_color {B : Finset Plane} {L : AffineSubspace ℝ Plane}
    (h : (B.filter (fun p => p ∈ L)).card=1)
    {p q : Plane} (hp : p∈B) (hq : q∈B) (hpL : p∈L) (hqL : q∈L) : p=q :=
  Finset.card_le_one_iff.mp h.le (Finset.mem_filter.mpr ⟨hp,hpL⟩) (Finset.mem_filter.mpr ⟨hq,hqL⟩)

lemma found_color {B : Finset Plane} {L : AffineSubspace ℝ Plane}
    (h : (B.filter (fun p => p ∈ L)).card=1) : ∃ z∈B,z∈L := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (fun p => p ∈ L)).card)
  exact ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩

lemma node_count {S U V : Finset Plane} {A : Lines} {c : ℝ}
    (us : U⊆S) (vs : V⊆S) (uv : Disjoint U V)
    (good : Set.InjOn (horizontal c) (S:Set Plane))
    (rich : ∀ L ∈ A,(V.filter (fun p => p∈L)).card=1)
    {u : Plane} (hu : u∈U) : (nodes c V A u).card=(covered V A u).card := by
  apply Finset.card_image_of_injOn
  intro v hv w hw e
  obtain ⟨hvV,hl⟩ := Finset.mem_filter.mp hv
  obtain ⟨hwV,_⟩ := Finset.mem_filter.mp hw
  have div (s : Plane) (hs : s∈V) : horizontal c u ≠ horizontal c s :=
    fun eq => class_distinct uv hu hs (good (us hu) (vs hs) eq)
  apply single_color (rich _ hl) hvV hwV (right_mem_affineSpan_pair _ _ _)
  apply (point_on_line_iff c u v w (div v hvV)).2
  rw [e]
  exact crossing c u w (div w hwV)

lemma no_second_row {S U V : Finset Plane} {A : Lines} {c : ℝ}
    (us : U⊆S) (vs : V⊆S) (uv : Disjoint U V)
    (good : Set.InjOn (horizontal c) (S:Set Plane))
    (rich : ∀ L ∈ A,(U.filter (fun p => p∈L)).card=1)
    {u s : Plane} (hu : u∈U) (hs : s∈U) (hne : u≠s)
    {t : ℝ} (ht : t∈nodes c V A u) : (dual c u).eval t≠(dual c s).eval t := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hvV,hl⟩ := Finset.mem_filter.mp hv
  have hd : horizontal c u ≠ horizontal c v :=
    fun eq => class_distinct uv hu hvV (good (us hu) (vs hvV) eq)
  intro e
  exact hne (single_color (rich _ hl) hu hs (left_mem_affineSpan_pair _ _ _)
    ((point_on_line_iff c u v s hd).2 e))

lemma cross_misses_columns {S U V : Finset Plane} {A : Lines} {c : ℝ}
    (us : U⊆S) (vs : V⊆S) (uv : Disjoint U V) (good : Set.InjOn (horizontal c) (S:Set Plane))
    (uniqueU : ∀ L ∈ A,(U.filter (fun p => p∈L)).card=1)
    {u s : Plane} (hu : u∈U) (hs : s∈U) (hne : u≠s)
    (full : covered V A u=V) :
    ∃ t : ℝ,(dual c u).eval t=(dual c s).eval t ∧ ∀ v∈V,(dual c u).eval t ≠ (dual c v).eval t := by
  have hd : horizontal c u≠horizontal c s := fun e => hne (good (us hu) (us hs) e)
  let t := tangent c u s
  refine ⟨t,crossing c u s hd,fun v hv e => ?_⟩
  have uv' : horizontal c u≠horizontal c v :=
    fun h => class_distinct uv hu hv (good (us hu) (vs hv) h)
  have e' := unique_crossing c u v t uv' e
  have mem : v∈covered V A u := by rw [full]; exact hv
  have ht : t∈nodes c V A u := Finset.mem_image.mpr ⟨v,mem,e'.symm⟩
  exact no_second_row us vs uv good uniqueU hu hs hne ht (crossing c u s hd)

lemma node_incident {S U V Z : Finset Plane} {A : Lines} {c : ℝ}
    (us : U⊆S) (vs : V⊆S) (uv : Disjoint U V) (good : Set.InjOn (horizontal c) (S:Set Plane))
    (rich : ∀ L ∈ A,(Z.filter (fun p => p∈L)).card=1)
    {u : Plane} (hu : u∈U) {t : ℝ} (ht : t∈nodes c V A u) :
    ∃ z∈Z,(dual c u).eval t=(dual c z).eval t := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hvV,hl⟩ := Finset.mem_filter.mp hv
  have hd : horizontal c u≠horizontal c v :=
    fun h => class_distinct uv hu hvV (good (us hu) (vs hvV) h)
  obtain ⟨z,hz,hzL⟩ := found_color (rich _ hl)
  exact ⟨z,hz,(point_on_line_iff c u v z hd).1 hzL⟩

/-- Count selected rainbow lines by their unique U-point. -/
lemma count_by_rows {S U V : Finset Plane} {A : Lines} (uv : Disjoint U V)
    (rich : ∀ L∈A,L∈linesWithPointsFor 4 (S : Set Plane) ∧
      (U.filter (fun p => p∈L)).card=1 ∧ (V.filter (fun p => p∈L)).card=1) :
    (∑ u∈U,(covered V A u).card)=A.card := by
  classical
  let through (u : Plane) := A.filter (fun L => u∈L)
  have eqrow (u : Plane) (hu : u∈U) : (covered V A u).card=(through u).card := by
    let f (v : Plane) := line[ℝ,u,v]
    have hset : (covered V A u).image f=through u := by
      ext L
      constructor
      · rintro h
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2,left_mem_affineSpan_pair _ _ _⟩
      · rintro h
        obtain ⟨hA,huL⟩ := Finset.mem_filter.mp h
        obtain ⟨v,hv,hvL⟩ := found_color (rich L hA).2.2
        obtain ⟨a,_,b,_,hab,habL⟩ := (rich L hA).1.1
        have ev : f v=L := by rw [← habL] at huL hvL ⊢; exact affineSpan_pair_eq_of_mem_of_mem_of_ne huL hvL (class_distinct uv hu hv)
        have hvA : line[ℝ,u,v]∈A := by change f v∈A; rw [ev]; exact hA
        exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hvA⟩,ev⟩
    have hinj : Set.InjOn f (covered V A u : Set Plane) := by
      intro v hv w hw e
      obtain ⟨hvV,hA⟩ := Finset.mem_filter.mp hv
      obtain ⟨hwV,_⟩ := Finset.mem_filter.mp hw
      have hwl : w∈f v := by rw [e]; exact right_mem_affineSpan_pair ℝ u w
      exact single_color (rich _ hA).2.2 hvV hwV (right_mem_affineSpan_pair _ _ _) hwl
    rw [← hset, Finset.card_image_of_injOn hinj]
  rw [Finset.sum_congr rfl eqrow]
  let owner (L : AffineSubspace ℝ Plane) :=
    if h : L∈A then (found_color (rich L h).2.1).choose else (0:Plane)
  have who (L : AffineSubspace ℝ Plane) (hl : L∈A) : owner L∈U ∧ owner L∈L := by
    simp only [owner,dif_pos hl]
    exact (found_color (rich L hl).2.1).choose_spec
  have fiber (u : Plane) (hu : u∈U) : through u=A.filter (fun L => owner L=u) := by
    ext L
    simp only [through,Finset.mem_filter]
    constructor
    · rintro ⟨hl,h⟩
      exact ⟨hl,single_color (rich L hl).2.1 (who L hl).1 hu (who L hl).2 h⟩
    · rintro ⟨hl,h⟩
      exact ⟨hl,h ▸ (who L hl).2⟩
  calc
    _ = ∑ u∈U,(A.filter (fun L => owner L=u)).card := Finset.sum_congr rfl (fun u hu => congrArg Finset.card (fiber u hu))
    _ = A.card := (Finset.card_eq_sum_card_fiberwise (fun L hl => (who L hl).1)).symm

end RealFourNetPencil
end

section
open EuclideanGeometry Polynomial
open scoped BigOperators Polynomial Classical
namespace RealFourNetPencil
open RealFourNet

noncomputable def decode (c : ℝ) (S : Finset Plane) (r : ℝ[X]) : Plane :=
  if h : ∃ p∈S, dual c p=r then h.choose else 0

lemma decode_dual {c : ℝ} {S : Finset Plane}
    (good : Set.InjOn (horizontal c) (S : Set Plane)) {u : Plane} (hu : u∈S) :
    decode c S (dual c u)=u := by
  let h : ∃ p∈S,dual c p=dual c u := ⟨u,hu,rfl⟩
  rw [decode,dif_pos h]
  exact dual_injective c S good h.choose_spec.1 hu h.choose_spec.2

/-- A balanced rainbow grid missing at most m-2 lines completes:
every U–V line, even an initially missing one, must contain a Z-point. -/
theorem complete_color {S U V Z : Finset Plane} {A : Lines} {m : ℕ}
    (cu : U.card=m) (cv : V.card=m) (cz : Z.card=m) (us : U⊆S) (vs : V⊆S) (zs : Z⊆S)
    (uv : Disjoint U V) (uz : Disjoint U Z) (few : (m^2-A.card)+2 ≤ m)
    (rich : ∀ L∈A,L∈linesWithPointsFor 4 (S : Set Plane) ∧
      (U.filter (fun p => p∈L)).card=1 ∧ (V.filter (fun p => p∈L)).card=1 ∧
      (Z.filter (fun p => p∈L)).card=1) :
    ∀ u∈U,∀ v∈V, ∃ z∈Z,z∈line[ℝ,u,v] := by
  classical
  obtain ⟨c,good⟩ := separating_chart S
  let P (B : Finset Plane) := B.image (dual c)
  let N (r : ℝ[X]) := nodes c V A (decode c S r)
  have cardP (B : Finset Plane) (sub : B⊆S) : (P B).card=B.card :=
    Finset.card_image_of_injOn ((dual_injective c S good).mono sub)
  have eqN (u : Plane) (hu : u∈U) : N (dual c u)=nodes c V A u := by
    dsimp only [N]
    rw [decode_dual good (us hu)]
  have cnt (u : Plane) (hu : u∈U) : (N (dual c u)).card=(covered V A u).card := by
    rw [eqN u hu]
    exact node_count us vs uv good (fun L h => (rich L h).2.2.1) hu
  have le (u : Plane) (_ : u∈U) : (covered V A u).card≤m :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans cv.le
  have len (r) (hr : r∈P U) : (N r).card≤m := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    rw [cnt u hu]; exact le u hu
  have count := count_by_rows uv (fun L h => ⟨(rich L h).1,(rich L h).2.1,(rich L h).2.2.1⟩)
  have total := total_deficit U (fun u => (covered V A u).card) m cu le
  have hfew : (∑ r∈P U,(m-(N r).card))+2≤m := by
    dsimp only [P]
    rw [Finset.sum_image ((dual_injective c S good).mono us)]
    rw [Finset.sum_congr rfl (fun u hu => congrArg (m-·) (cnt u hu))]
    omega
  have lin (B : Finset Plane) (bs : B⊆S) (ub : Disjoint U B) :
      ∀ r∈P U,∀ b∈P B,(r-b).natDegree=1 := by
    intro r hr b hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
    exact linear_difference c u s (fun h => class_distinct ub hu hs (good (us hu) (bs hs) h))
  have linUU (r) (hr : r∈P U) (s) (hs : s∈P U) (hne : r≠s) :
      (r-s).natDegree=1 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
    exact linear_difference c u y (fun h => hne (congrArg (dual c) (good (us hu) (us hy) h)))
  have inc (B : Finset Plane) (hb : ∀ L∈A,(B.filter (fun p => p∈L)).card=1) :
      ∀ r∈P U,∀ x∈N r,∃ p∈P B,r.eval x=p.eval x := by
    intro r hr x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    rw [eqN u hu] at hx
    obtain ⟨b,hb',e⟩ := node_incident us vs uv good hb hu hx
    exact ⟨dual c b,Finset.mem_image_of_mem _ hb',e⟩
  have tr (r) (hr : r∈P U) (s) (hs : s∈P U) (hne : r≠s) (x) (hx : x∈N r) :
      r.eval x≠s.eval x := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
    rw [eqN u hu] at hx
    exact no_second_row us vs uv good (fun L h => (rich L h).2.1) hu hy
      (fun h => hne (congrArg (dual c) h)) hx
  have cross (r) (hr : r∈P U) (full : (N r).card=m) (s) (hs : s∈P U)
      (_ : (N s).card=m) (hne : r≠s) :
      ∃ t : ℝ,r.eval t=s.eval t ∧ ∀ b∈P V,r.eval t≠b.eval t := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
    rw [cnt u hu] at full
    have e := Finset.eq_of_subset_of_card_le (show covered V A u⊆V from Finset.filter_subset _ _)
      ((cv.trans full.symm).le)
    obtain ⟨t,ht,hn⟩ := cross_misses_columns us vs uv good (fun L h => (rich L h).2.1)
      hu hy (fun h => hne (congrArg (dual c) h)) e
    refine ⟨t,ht,fun b hb => ?_⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    exact hn v hv
  obtain ⟨k,hk⟩ := propagate (P U) (P V) (P Z) N m ((cardP U us).trans cu)
    ((cardP V vs).trans cv) ((cardP Z zs).trans cz) len hfew
    (lin V vs uv) (lin Z zs uz) linUU
    (inc V (fun L h => (rich L h).2.2.1)) (inc Z (fun L h => (rich L h).2.2.2)) tr cross
  intro u hu v hv
  have hd : horizontal c u≠horizontal c v :=
    fun h => class_distinct uv hu hv (good (us hu) (vs hv) h)
  let t := tangent c u v
  have zero := (curve_node (P V) (dual c u) t).2
    ⟨dual c v,Finset.mem_image_of_mem _ hv,crossing c u v hd⟩
  have ez : ((curve (P Z)).eval (dual c u)).eval t = 0 := by
    rw [hk _ (Finset.mem_image_of_mem _ hu),Polynomial.eval_mul,zero,mul_zero]
  obtain ⟨p,hp,ep⟩ := (curve_node (P Z) (dual c u) t).1 ez
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨z,hz,(point_on_line_iff c u v z hd).2 ep⟩

end RealFourNetPencil
end

section
open EuclideanGeometry
open scoped BigOperators Classical
namespace RealFourNetPencil
open RealFourNet

lemma four_on_line {S : Finset Plane} (cap : NonCollinearFor 5 (S:Set Plane)) (u v : Plane) :
    (S.filter (fun p => p∈line[ℝ,u,v])).card ≤4 := by
  by_contra! h
  obtain ⟨T,sub,num⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter (fun p => p∈line[ℝ,u,v])).card by omega)
  apply cap T (Finset.coe_subset.mpr (sub.trans (Finset.filter_subset _ _))) T.finite_toSet (by simpa using num)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨u,v-ᵥu,fun p hp => ?_⟩
  obtain ⟨t,e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (sub hp)).2
  exact ⟨t,e.symm.trans (AffineMap.lineMap_apply u v t)⟩

private lemma four_parts {B U V Z W : Finset Plane} (u : U⊆B) (v : V⊆B) (z : Z⊆B) (w : W⊆B)
    (uv : Disjoint U V) (uz : Disjoint U Z) (uw : Disjoint U W)
    (vz : Disjoint V Z) (vw : Disjoint V W) (zw : Disjoint Z W) :
    U.card+V.card+Z.card+W.card ≤ B.card := by
  have e := Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset u v) z) w)
  rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨uw,vw⟩,zw⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨uz,vz⟩),Finset.card_union_of_disjoint uv] at e

/-- Any line passing through a point from each class is a proper colorful
four-rich line when no five of S are collinear. -/
lemma rainbow_of_filled {S U V Z W : Finset Plane} (us : U⊆S) (vs : V⊆S) (zs : Z⊆S) (ws : W⊆S)
    (uv : Disjoint U V) (uz : Disjoint U Z) (uw : Disjoint U W)
    (vz : Disjoint V Z) (vw : Disjoint V W) (zw : Disjoint Z W)
    (cap : NonCollinearFor 5 (S:Set Plane)) (u : Plane) (hu : u∈U) (v : Plane) (hv : v∈V)
    (z : ∃ p∈Z,p∈line[ℝ,u,v]) (w : ∃ p∈W,p∈line[ℝ,u,v]) :
    let L := line[ℝ,u,v]
    L∈linesWithPointsFor 4 (S : Set Plane) ∧
      (U.filter (fun p => p∈L)).card=1 ∧ (V.filter (fun p => p∈L)).card=1 ∧
      (Z.filter (fun p => p∈L)).card=1 ∧ (W.filter (fun p => p∈L)).card=1 := by
  let L := line[ℝ,u,v]
  let on (T : Finset Plane) := T.filter (fun p => p∈L)
  change L∈linesWithPointsFor 4 (S:Set Plane) ∧ (on U).card=1 ∧ (on V).card=1 ∧ (on Z).card=1 ∧ (on W).card=1
  have sub (T : Finset Plane) (ts : T⊆S) : on T⊆on S :=
    fun p hp => Finset.mem_filter.mpr ⟨ts (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  have dis {T B : Finset Plane} (h : Disjoint T B) : Disjoint (on T) (on B) :=
    h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have all := four_parts (sub U us) (sub V vs) (sub Z zs) (sub W ws)
    (dis uv) (dis uz) (dis uw) (dis vz) (dis vw) (dis zw)
  have lim : (on S).card≤4 := four_on_line cap u v
  have pos (T : Finset Plane) (h : ∃ p∈T,p∈L) : 0<(on T).card := by
    obtain ⟨p,hp,hl⟩ := h
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hl⟩⟩
  have pu := pos U ⟨u,hu,left_mem_affineSpan_pair _ _ _⟩
  have pv := pos V ⟨v,hv,right_mem_affineSpan_pair _ _ _⟩
  have pz := pos Z z
  have pw := pos W w
  refine ⟨⟨⟨u,us hu,v,vs hv,class_distinct uv hu hv,rfl⟩,?_⟩,by omega,by omega,by omega,by omega⟩
  have es : ((on S : Finset Plane) : Set Plane)=(L : Set Plane)∩(S:Set Plane) := by
    ext p
    simp [on,and_comm]
  rw [← es,Set.ncard_coe_finset]
  omega

/-- In four disjoint classes, each of size m≥2, at least m−1 of the m²
possible rainbow lines are missing over the reals. -/
theorem balanced_linear_gap {S U V Z W : Finset Plane} {A : Lines} {m : ℕ}
    (m2 : 2≤m) (cu : U.card=m) (cv : V.card=m) (cz : Z.card=m) (cw : W.card=m)
    (us : U⊆S) (vs : V⊆S) (zs : Z⊆S) (ws : W⊆S)
    (uv : Disjoint U V) (uz : Disjoint U Z) (uw : Disjoint U W)
    (vz : Disjoint V Z) (vw : Disjoint V W) (zw : Disjoint Z W)
    (cap : NonCollinearFor 5 (S:Set Plane))
    (rich : ∀ L∈A,L∈linesWithPointsFor 4 (S : Set Plane) ∧
      (U.filter (fun p => p∈L)).card=1 ∧ (V.filter (fun p => p∈L)).card=1 ∧
      (Z.filter (fun p => p∈L)).card=1 ∧ (W.filter (fun p => p∈L)).card=1) :
    m-1≤m^2-A.card := by
  classical
  by_contra! h
  have few : m^2-A.card+2≤m := by omega
  have allZ := complete_color cu cv cz us vs zs uv uz few
    (fun L h => ⟨(rich L h).1,(rich L h).2.1,(rich L h).2.2.1,(rich L h).2.2.2.1⟩)
  have allW := complete_color cu cv cw us vs ws uv uw few
    (fun L h => ⟨(rich L h).1,(rich L h).2.1,(rich L h).2.2.1,(rich L h).2.2.2.2⟩)
  let f (p : Plane×Plane) := line[ℝ,p.1,p.2]
  let full := (U×ˢV).image f
  have rfull (L) (hl : L∈full) : L∈linesWithPointsFor 4 (S:Set Plane) ∧
      (U.filter (fun p => p∈L)).card=1 ∧ (V.filter (fun p => p∈L)).card=1 ∧
      (Z.filter (fun p => p∈L)).card=1 ∧ (W.filter (fun p => p∈L)).card=1 := by
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm
    exact rainbow_of_filled us vs zs ws uv uz uw vz vw zw cap u hu v hv
      (allZ u hu v hv) (allW u hu v hv)
  have inj : Set.InjOn f (U×ˢV : Finset (Plane×Plane)) := by
    rintro ⟨u,v⟩ hx ⟨u',v'⟩ hy e
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hx
    obtain ⟨hu',hv'⟩ := Finset.mem_product.mp hy
    have atL := rfull _ (Finset.mem_image_of_mem f hx)
    exact Prod.ext (single_color atL.2.1 hu hu' (left_mem_affineSpan_pair _ _ _)
      (e ▸ left_mem_affineSpan_pair ℝ u' v')) (single_color atL.2.2.1 hv hv'
      (right_mem_affineSpan_pair _ _ _) (e ▸ right_mem_affineSpan_pair ℝ u' v'))
  have cc : full.card=U.card^2 := by
    dsimp only [full]
    rw [Finset.card_image_of_injOn inj,Finset.card_product,cu,cv,pow_two]
  exact RealFourNet.no_real_dual_four_net (A:=full) (S:=S) (by omega) (cv.trans cu.symm)
    (cz.trans cu.symm) (cw.trans cu.symm) cc uv uz uw vz vw zw rfull

end RealFourNetPencil
end

section
open scoped BigOperators
namespace RealFourNetPencil

/-- If one of four classes contains fewer than M points and their total
size is at most 4M, some cross-class product through that class is at most
M²−M. This also holds when other unused points are present. -/
theorem deficient_color {a b c d M t : ℤ} (ha : 0≤a) (hM : 2≤M) (small : a<M)
    (tot : a+b+c+d≤4*M) (tb : t≤a*b) (tc : t≤a*c) (td : t≤a*d) :
    t+M ≤ M^2 := by
  by_cases near : a+1=M
  · by_contra! ht
    have big (x : ℤ) (tx : t≤a*x) : M<x := by
      by_contra! hx
      have e := mul_le_mul_of_nonneg_left hx ha
      nlinarith only [e,ht,tx,congrArg (· * M) near]
    have eb := big b tb
    have ec := big c tc
    have ed := big d td
    omega
  · have a2 : a+2≤M := by omega
    have prod := mul_nonneg (show 0≤M-a-2 by omega) (show 0≤3*M-a by omega)
    have sum := mul_le_mul_of_nonneg_left tot ha
    nlinarith only [a2,hM,prod,sum,tb,tc,td]

end RealFourNetPencil
end

section
open EuclideanGeometry
open scoped BigOperators Classical
namespace RealFourNetPencil
open RealFourNet

lemma color_pair_bound {S U V : Finset Plane} {A : Lines} (uv : Disjoint U V)
    (rich : ∀ L∈A,L∈linesWithPointsFor 4 (S : Set Plane) ∧
      (U.filter (fun p => p∈L)).card=1 ∧ (V.filter (fun p => p∈L)).card=1) :
    A.card≤U.card*V.card := by
  rw [← count_by_rows uv rich]
  calc
    _ ≤ ∑ _u∈U,V.card := Finset.sum_le_sum (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _))
    _ = _ := by simp

/-- With at most 4M colored points and no five collinear, the number of
distinct rainbow four-point lines can meet neither M² nor the next M−2
integers below it, irrespective of how the points are distributed among
the four classes. -/
theorem global_linear_gap {S U V Z W : Finset Plane} {A : Lines} {M : ℕ}
    (hM : 2≤M) (tot : U.card+V.card+Z.card+W.card≤4*M)
    (us : U⊆S) (vs : V⊆S) (zs : Z⊆S) (ws : W⊆S)
    (uv : Disjoint U V) (uz : Disjoint U Z) (uw : Disjoint U W)
    (vz : Disjoint V Z) (vw : Disjoint V W) (zw : Disjoint Z W)
    (cap : NonCollinearFor 5 (S:Set Plane))
    (rich : ∀ L∈A,L∈linesWithPointsFor 4 (S:Set Plane) ∧
      (U.filter (fun p => p∈L)).card=1 ∧ (V.filter (fun p => p∈L)).card=1 ∧
      (Z.filter (fun p => p∈L)).card=1 ∧ (W.filter (fun p => p∈L)).card=1) :
    A.card+(M-1)≤M^2 := by
  have uvb := color_pair_bound uv (fun L h => ⟨(rich L h).1,(rich L h).2.1,(rich L h).2.2.1⟩)
  have uzb := color_pair_bound uz (fun L h => ⟨(rich L h).1,(rich L h).2.1,(rich L h).2.2.2.1⟩)
  have uwb := color_pair_bound uw (fun L h => ⟨(rich L h).1,(rich L h).2.1,(rich L h).2.2.2.2⟩)
  have vzb := color_pair_bound vz (fun L h => ⟨(rich L h).1,(rich L h).2.2.1,(rich L h).2.2.2.1⟩)
  have vwb := color_pair_bound vw (fun L h => ⟨(rich L h).1,(rich L h).2.2.1,(rich L h).2.2.2.2⟩)
  have zwb := color_pair_bound zw (fun L h => ⟨(rich L h).1,(rich L h).2.2.2.1,(rich L h).2.2.2.2⟩)
  have unbal (a b c d : ℕ) (ha : a<M) (s : a+b+c+d≤4*M)
      (hb : A.card≤a*b) (hc : A.card≤a*c) (hd : A.card≤a*d) : A.card+(M-1)≤M^2 := by
    have te := deficient_color (a:=(a:ℤ)) (b:=(b:ℤ)) (c:=(c:ℤ)) (d:=(d:ℤ)) (M:=(M:ℤ)) (t:=(A.card:ℤ))
      (by positivity) (by exact_mod_cast hM) (by exact_mod_cast ha) (by exact_mod_cast s)
      (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast hd)
    have e : A.card+M≤M^2 := by exact_mod_cast te
    omega
  by_cases a : U.card<M
  · exact unbal U.card V.card Z.card W.card a tot uvb uzb uwb
  by_cases b : V.card<M
  · exact unbal V.card U.card Z.card W.card b (by omega) (by simpa only [Nat.mul_comm V.card U.card] using uvb) vzb vwb
  by_cases c : Z.card<M
  · exact unbal Z.card U.card V.card W.card c (by omega) (by simpa only [Nat.mul_comm Z.card U.card] using uzb)
      (by simpa only [Nat.mul_comm Z.card V.card] using vzb) zwb
  by_cases d : W.card<M
  · exact unbal W.card U.card V.card Z.card d (by omega) (by simpa only [Nat.mul_comm W.card U.card] using uwb)
      (by simpa only [Nat.mul_comm W.card V.card] using vwb)
      (by simpa only [Nat.mul_comm W.card Z.card] using zwb)
  have e := balanced_linear_gap hM (by omega : U.card=M) (by omega : V.card=M)
    (by omega : Z.card=M) (by omega : W.card=M) us vs zs ws uv uz uw vz vw zw cap rich
  omega

end RealFourNetPencil
end

section
namespace RealFourNetWitness

/-- Integer coordinates grouped consecutively into four classes of size three. -/
def point : Fin 12 → ℤ × ℤ :=
  ![(0,0), (12,24), (-60,-96), (-96,-168), (36,60), (-9,-12), (-72,-120), (24,42), (-6,-8), (-36,-48), (96,168), (-24,-40)]

/-- The seven affine equations have the form ax+by+c=0. -/
def equation : Fin 7 → ℤ × ℤ × ℤ :=
  ![(2,-1,24), (3,-2,12), (4,-3,0), (5,-3,0), (7,-4,0), (12,-7,24), (16,-9,24)]

def incident (l : Fin 7) (p : Fin 12) : Prop :=
  (equation l).1*(point p).1 + (equation l).2.1*(point p).2+(equation l).2.2=0

def area (i j k : Fin 12) : ℤ :=
  ((point j).1-(point i).1)*((point k).2-(point i).2)-
    ((point j).2-(point i).2)*((point k).1-(point i).1)

instance (l : Fin 7) (p : Fin 12) : Decidable (incident l p) :=
  inferInstanceAs (Decidable ((equation l).1*(point p).1 + (equation l).2.1*(point p).2+(equation l).2.2=0))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
/-- Distinct points have distinct x, y and x−y, and every joining line has positive slope. -/
theorem general_position : ∀ p q : Fin 12, p≠q →
    (point p).1≠(point q).1 ∧ (point p).2≠(point q).2 ∧
    (point p).1-(point p).2≠(point q).1-(point q).2 ∧
    0<((point p).1-(point q).1)*((point p).2-(point q).2) := by decide

set_option maxRecDepth 12000 in
/-- The seven equations give seven different finite-slope lines. -/
theorem distinct_slopes :
    (∀ l : Fin 7, (equation l).2.1≠0) ∧
    ∀ l m : Fin 7, l≠m →
      (equation l).1*(equation m).2.1 ≠ (equation m).1*(equation l).2.1 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
/-- Every one of the seven lines has exactly one point of each of the four classes. -/
theorem rainbow : ∀ l : Fin 7, ∀ c : Fin 4,
    (Finset.univ.filter (fun p : Fin 12 => p.val/3=c.val ∧ incident l p)).card=1 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
/-- Every joining line has two points or is one of the seven four-point lines. -/
theorem every_pair : ∀ i j : Fin 12, i≠j →
    (Finset.univ.filter (fun k : Fin 12 => area i j k=0)).card=2 ∨
    ((Finset.univ.filter (fun k : Fin 12 => area i j k=0)).card=4 ∧
        ∃ l : Fin 7, incident l i ∧ incident l j) := by decide

theorem at_most_four (i j : Fin 12) (h : i≠j) :
    (Finset.univ.filter (fun k : Fin 12 => area i j k=0)).card ≤4 := by
  rcases every_pair i j h with e | ⟨e,_⟩ <;> omega

/-- Every integer determinant test above is equally a test in the real affine plane. -/
theorem real_determinant (i j k : Fin 12) :
  (area i j k : ℝ) =
  (((point j).1:ℝ)-(point i).1)*(((point k).2:ℝ)-(point i).2)-
    (((point j).2:ℝ)-(point i).2)*(((point k).1:ℝ)-(point i).1) := by
  simp [area]


def first : Fin 7 → Fin 12 := ![2, 1, 0, 0, 0, 1, 1]
def second : Fin 7 → Fin 12 := ![3, 4, 5, 4, 3, 5, 3]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem pivots : ∀ l : Fin 7, incident l (first l) ∧ incident l (second l) ∧ first l≠second l ∧
    ∀ k : Fin 12, incident l k ↔ area (first l) (second l) k = 0 := by decide

set_option maxRecDepth 12000 in
theorem distinguish : ∀ l m : Fin 7, l≠m → ∃ k : Fin 12, incident l k ∧ ¬incident m k := by decide

theorem indices_per_color : ∀ c : Fin 4, (Finset.univ.filter (fun p : Fin 12 => p.val/3=c.val)).card=3 := by decide

set_option maxRecDepth 12000 in
theorem four_indices : ∀ l : Fin 7, (Finset.univ.filter (fun p : Fin 12 => incident l p)).card=4 := by decide


end RealFourNetWitness
end

section
open EuclideanGeometry
open scoped Classical
namespace RealFourNetWitness
open RealFourNet RealFourNetPencil

noncomputable def realPoint (i : Fin 12) : Plane := !₂[(point i).1,(point i).2]

lemma coord0 (i : Fin 12) : realPoint i 0=((point i).1:ℝ) := rfl
lemma coord1 (i : Fin 12) : realPoint i 1=((point i).2:ℝ) := rfl

lemma coordinate_distinct {i j : Fin 12} (h : i≠j) : realPoint i 0 ≠ realPoint j 0 := by
  rw [coord0,coord0]
  exact fun e => (general_position i j h).1 (Int.cast_inj.mp e)

lemma real_injective : Function.Injective realPoint := by
  intro i j h
  by_contra hn
  exact coordinate_distinct hn (congrArg (fun p : Plane => p 0) h)

lemma real_line_test {i j : Fin 12} (k : Fin 12) (hne : i≠j) :
    realPoint k∈line[ℝ,realPoint i,realPoint j] ↔ area i j k=0 := by
  have hd : horizontal 0 (realPoint i)≠horizontal 0 (realPoint j) := by
    simpa [horizontal] using coordinate_distinct hne
  rw [point_on_line_iff 0 _ _ _ hd]
  simp only [dual_eval,tangent,horizontal,zero_mul,add_zero,coord0,coord1]
  have hden : ((point i).1:ℝ)-(point j).1≠0 := sub_ne_zero.mpr (coordinate_distinct hne)
  have e : area i j k=0 ↔ (area i j k : ℝ)=0 := by exact_mod_cast Iff.rfl
  rw [e,real_determinant]
  field_simp [hden]
  constructor <;> intro eq <;> linarith only [eq]

noncomputable def config : Finset Plane := Finset.univ.image realPoint
noncomputable def group (c : Fin 4) : Finset Plane :=
  (Finset.univ.filter (fun i : Fin 12 => i.val/3=c.val)).image realPoint
noncomputable def realLine (l : Fin 7) : AffineSubspace ℝ Plane :=
  line[ℝ,realPoint (first l),realPoint (second l)]
noncomputable def family : Finset (AffineSubspace ℝ Plane) := Finset.univ.image realLine

lemma real_incident (k : Fin 12) (l : Fin 7) : realPoint k∈realLine l ↔ incident l k :=
  (real_line_test k (pivots l).2.2.1).trans ((pivots l).2.2.2 k).symm

lemma line_injective : Function.Injective realLine := by
  intro l m e
  by_contra ne
  obtain ⟨k,hl,hm⟩ := distinguish l m ne
  exact hm ((real_incident k m).1 (e ▸ (real_incident k l).2 hl))

lemma image_filter_card (I : Finset (Fin 12)) (l : Fin 7) :
    ((I.image realPoint).filter (fun p => p∈realLine l)).card =
        (I.filter (incident l)).card := by
  have he : (I.image realPoint).filter (fun p => p∈realLine l)=(I.filter (incident l)).image realPoint := by
    ext p
    constructor
    · intro hp
      obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hp
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hk,(real_incident k l).1 hl⟩)
    · intro hp
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi,(real_incident k l).2 hl⟩
  rw [he,Finset.card_image_of_injective _ real_injective]

lemma proper (l : Fin 7) : realLine l∈linesWithPointsFor 4 (config:Set Plane) ∧
    ∀ c : Fin 4, ((group c).filter (fun p => p∈realLine l)).card=1 := by
  constructor
  · refine ⟨⟨realPoint (first l),Finset.mem_image_of_mem _ (Finset.mem_univ _),
      realPoint (second l),Finset.mem_image_of_mem _ (Finset.mem_univ _),
      fun e => (pivots l).2.2.1 (real_injective e),rfl⟩,?_⟩
    have he : (((config.filter (fun p => p∈realLine l)):Finset Plane):Set Plane)=
        (realLine l:Set Plane)∩(config:Set Plane) := by ext p; simp [and_comm]
    rw [← he,Set.ncard_coe_finset]
    exact (image_filter_card Finset.univ l).trans (four_indices l)
  · intro c
    rw [group,image_filter_card,Finset.filter_filter]
    exact rainbow l c

lemma no_five : NonCollinearFor 5 (config : Set Plane) := by
  intro T ts hfin hnum hcol
  obtain ⟨p,hp,q,hq,hneq⟩ := (Set.one_lt_ncard hfin).1 (show 1<T.ncard by omega)
  obtain ⟨i,_,ep⟩ := Finset.mem_image.mp (ts hp)
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (ts hq)
  subst p q
  have diff : i≠j := fun e => hneq (congrArg realPoint e)
  let K := Finset.univ.filter (fun k : Fin 12 => area i j k=0)
  have incl : T⊆((K.image realPoint : Finset Plane):Set Plane) := by
    intro x hx
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp (ts hx)
    subst x
    have lineMem := hcol.mem_affineSpan_of_mem_of_ne hp hq hx hneq
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(real_line_test k diff).1 lineMem⟩)
  have cap := at_most_four i j diff
  have le := Set.ncard_le_ncard incl
  rw [Set.ncard_coe_finset,Finset.card_image_of_injective _ real_injective] at le
  change K.card≤4 at cap
  omega

/-- The displayed list comprises all four-rich lines of the configuration. -/
theorem all_four_lines : linesWithPointsFor 4 (config : Set Plane) = (family : Set (AffineSubspace ℝ Plane)) := by
  ext L
  constructor
  · intro hl
    obtain ⟨p,hp,q,hq,neq,eline⟩ := hl.1
    obtain ⟨i,_,ep⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hq
    subst p q L
    have ne : i≠j := fun h => neq (congrArg realPoint h)
    let J := Finset.univ.filter (fun k : Fin 12 => area i j k=0)
    have he : ((J.image realPoint : Finset Plane):Set Plane) =
        (line[ℝ,realPoint i,realPoint j] : Set Plane) ∩ (config : Set Plane) := by
      ext x
      constructor
      · intro hx
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
        exact ⟨(real_line_test k ne).2 (Finset.mem_filter.mp hk).2,
          Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      · rintro ⟨hline,hx⟩
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k,(real_line_test k ne).1 hline⟩)
    have hn := hl.2
    rw [← he,Set.ncard_coe_finset,Finset.card_image_of_injective _ real_injective] at hn
    rcases every_pair i j ne with ordinary | ⟨_,l,hi,hj⟩
    · change J.card=2 at ordinary
      omega
    · have e : line[ℝ,realPoint i,realPoint j]=realLine l :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne ((real_incident i l).2 hi) ((real_incident j l).2 hj) neq
      exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,e.symm⟩
  · intro hl
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hl
    exact (proper l).1

/-- A balanced order-three example attains seven rainbow lines. Every pair
of input points has positive slope, with distinct x, y, and x−y. -/
theorem seven_real_lines : config.card=12 ∧
    (∀ c : Fin 4,(group c).card=3 ∧ group c⊆config) ∧
    (∀ a b : Fin 4,a≠b → Disjoint (group a) (group b)) ∧
    NonCollinearFor 5 (config:Set Plane) ∧ family.card=7 ∧
    (∀ L∈family,L∈linesWithPointsFor 4 (config:Set Plane) ∧
      ∀ c : Fin 4,((group c).filter (fun p => p∈L)).card=1) ∧
    (∀ p∈config,∀ q∈config,p≠q → p 0≠q 0 ∧ p 1≠q 1 ∧ p 0-p 1≠q 0-q 1 ∧
      0<(p 0-q 0)*(p 1-q 1)) := by
  refine ⟨by simp [config,Finset.card_image_of_injective _ real_injective],?_,?_,no_five,
    by simp [family,Finset.card_image_of_injective _ line_injective],?_,?_⟩
  · intro c
    refine ⟨?_,Finset.image_subset_image (Finset.filter_subset _ _)⟩
    rw [group,Finset.card_image_of_injective _ real_injective]
    exact indices_per_color c
  · intro a b ne
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hq
    obtain rfl := real_injective e
    exact ne (Fin.ext ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
  · intro L hL
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hL
    exact proper l
  · intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    have e := general_position i j (fun h => ne (congrArg realPoint h))
    simp only [coord0,coord1]
    exact_mod_cast e

end RealFourNetWitness
end
