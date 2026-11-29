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

/-!
# Nonexistence of a real dual four-net

The geometric theorem is Korchmáros, Nagy and Pace, Theorem 4.2
(arXiv:1306.5779). The present real proof uses absolute areas and finite
products. A full rainbow family supplies bijections on every row and column.
Comparing the products along two rows shows that row scale products are
constant. Omitting one marked point permits a comparison of rows and
columns at that point. It follows that the absolute cross ratio c satisfies
c^(m*m)=c^m, hence c=1. Swapping the second and third colors would force
both |r|=1 and |1-r|=1 over the reals, a contradiction.

The line uniqueness helper follows the Erdős 101 reduction by @scott-cmd11
in pull request #71644. The finite-set arguments handle arbitrary affine
positions, including vertical lines.
-/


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
