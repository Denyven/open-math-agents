import OMAReductions.R_Erdos101_erdos_101_R2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Interval
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Tactic

/-! Delete exceptional three-record configurations while retaining a controlled number of records. -/
namespace SparseTriangleCleanup
open Finset
open scoped Classical

variable {α ι : Type*} [DecidableEq α]

private def retained (T : Finset α) (t : ℕ) (C : Finset (α × ℕ)) : Finset α :=
  T.filter fun x => ({x} : Finset α) ×ˢ range t ⊆ C

private theorem subset_retained (T : Finset α) (t : ℕ) (C : Finset (α × ℕ))
    {F : Finset α} (hF : F ⊆ T) : F ⊆ retained T t C ↔ F ×ˢ range t ⊆ C := by
  constructor
  · intro h p hp
    obtain ⟨hx,hn⟩ := mem_product.mp hp
    exact (mem_filter.mp (h hx)).2 (mem_product.mpr ⟨mem_singleton_self _,hn⟩)
  · intro h x hx
    refine mem_filter.mpr ⟨hF hx, ?_⟩
    exact (product_subset_product_left (singleton_subset_iff.mpr hx)).trans h

/-- Exact count of surviving k-record configurations over all dyadic samples. -/
private theorem moment (T : Finset α) (t k : ℕ) (O : Finset ι) (support : ι → Finset α)
    (spec : ∀ i ∈ O, support i ⊆ T ∧ (support i).card = k) :
    let M := (T ×ˢ range t).powerset
    (2^t)^k * (∑ C ∈ M, (O.filter fun i => support i ⊆ retained T t C).card) =
      M.card * O.card := by
  classical
  let W := T ×ˢ range t
  let M := W.powerset
  let good (i : ι) (C : Finset (α × ℕ)) := support i ⊆ retained T t C
  have one (i : ι) (hi : i ∈ O) :
      (2^t)^k * (M.filter (good i)).card = M.card := by
    obtain ⟨hsub,hcard⟩ := spec i hi
    let F := support i ×ˢ range t
    have hFW : F ⊆ W := product_subset_product_left hsub
    have hf : M.filter (good i) = Icc F W := by
      ext C
      simp only [M, mem_filter, mem_powerset, mem_Icc, good, subset_retained T t C hsub]
      exact and_comm
    have hFc : F.card = t*k := by simp [F,card_product,hcard,Nat.mul_comm]
    have hle := card_le_card hFW
    rw [hf, card_Icc_finset hFW, ← pow_mul, ← pow_add, show M.card = 2^W.card from card_powerset W]
    congr 1
    omega
  change (2^t)^k * (∑ C ∈ M, (O.filter fun i => good i C).card) = M.card * O.card
  have swap : (∑ i ∈ O, (M.filter (good i)).card) =
      ∑ C ∈ M, (O.filter fun i => good i C).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  rw [← swap, mul_sum]
  simp only [sum_congr rfl one, sum_const, smul_eq_mul, Nat.mul_comm]

private theorem remove_one (V : Finset α) (B : Finset (Finset α))
    (nonempty : ∀ b ∈ B, b.Nonempty) : ∃ U ⊆ V, (∀ b ∈ B, ¬ b ⊆ U) ∧
      V.card ≤ U.card + (B.filter fun b => b ⊆ V).card := by
  classical
  let S := B.filter fun b => b ⊆ V
  let pick (b : Finset α) : Finset α := if h : b.Nonempty then {h.choose} else ∅
  let D := S.biUnion pick
  have hD : D ⊆ V := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hbB,hbV⟩ := mem_filter.mp hb
    have hne := nonempty b hbB
    have he : x = hne.choose := by simpa [pick,hne] using hx
    exact he ▸ hbV hne.choose_spec
  have hcard : D.card ≤ S.card := calc
    D.card ≤ ∑ b ∈ S, (pick b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ S, 1 := sum_le_sum fun b _ => by
      by_cases hb : b.Nonempty <;> simp [pick,hb]
    _ = S.card := by simp
  refine ⟨V \ D, sdiff_subset, ?_, ?_⟩
  · intro b hb hbu
    have hbS : b ∈ S := mem_filter.mpr ⟨hb,hbu.trans sdiff_subset⟩
    have hne := nonempty b hb
    have hd : hne.choose ∈ D := mem_biUnion.mpr ⟨b,hbS,by simp [pick,hne]⟩
    exact (mem_sdiff.mp (hbu hne.choose_spec)).2 hd
  · have eq := card_sdiff_add_card_eq_card hD
    change V.card ≤ (V \ D).card + S.card
    omega

/-- With sampling rate 1/q, q=2^t, a 3-uniform obstruction family admits an
independent set of size at least |T|/q - |B|/q³. The inequality is integral. -/
theorem independent (T : Finset α) (B : Finset (Finset α)) (t : ℕ)
    (spec : ∀ b ∈ B, b ⊆ T ∧ b.card = 3) :
    ∃ U ⊆ T, (∀ b ∈ B, ¬ b ⊆ U) ∧ T.card*(2^t)^2 ≤ U.card*(2^t)^3 + B.card := by
  classical
  let M := (T ×ˢ range t).powerset
  let q := 2^t
  let A := T.powerset.filter fun U => ∀ b ∈ B, ¬ b ⊆ U
  have bne : ∀ b ∈ B, b.Nonempty := fun b hb => card_pos.mp (by rw [(spec b hb).2]; decide)
  have a0 : (∅ : Finset α) ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun b hb h => ?_⟩
    exact (bne b hb).ne_empty (subset_empty.mp h)
  obtain ⟨U,hU,hmax⟩ := exists_max_image A card ⟨∅,a0⟩
  obtain ⟨huT,huB⟩ := mem_filter.mp hU
  refine ⟨U,mem_powerset.mp huT,huB,?_⟩
  let H (C : Finset (α × ℕ)) := (B.filter fun b => b ⊆ retained T t C).card
  let L (C : Finset (α × ℕ)) := (retained T t C).card
  have hs (C : Finset (α × ℕ)) : L C ≤ U.card + H C := by
    obtain ⟨V,hVr,hVb,hV⟩ := remove_one (retained T t C) B bne
    have hVA : V ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (hVr.trans (filter_subset _ _)),hVb⟩
    exact hV.trans (Nat.add_le_add_right (hmax V hVA) _)
  have hL : q * (∑ C ∈ M, L C) = M.card * T.card := by
    have h := moment T t 1 T (fun x => {x}) (by simp)
    have filt (C : Finset (α × ℕ)) : T.filter (fun x => x ∈ retained T t C) = retained T t C := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right, fun hx => ⟨(filter_subset _ _) hx,hx⟩⟩
    simpa only [singleton_subset_iff, filt, pow_one, M, q, L] using h
  have hH : q^3 * (∑ C ∈ M, H C) = M.card * B.card :=
    moment T t 3 B id spec
  have upper := sum_le_sum (s := M) (fun C _ => hs C)
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at upper
  have hpos : 0 < M.card := card_pos.mpr ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  apply Nat.le_of_mul_le_mul_left _ hpos
  change M.card * (T.card * q^2) ≤ M.card * (U.card*q^3 + B.card)
  calc
    _ = (q * (∑ C ∈ M, L C)) * q^2 := by rw [hL]; ac_rfl
    _ = q^3 * (∑ C ∈ M, L C) := by ring
    _ ≤ q^3 * (M.card * U.card + ∑ C ∈ M, H C) := Nat.mul_le_mul_left _ upper
    _ = _ := by rw [Nat.mul_add,hH,Nat.mul_add]; ring


open SimpleGraph.TripartiteFromTriangles

variable {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- All three pairs occur among the records, possibly in three different records. -/
def supported (T : Finset (X × Y × Z)) (p : X × Y × Z) : Prop :=
  (∃ z, (p.1,p.2.1,z) ∈ T) ∧ (∃ y, (p.1,y,p.2.2) ∈ T) ∧ (∃ x, (x,p.2.1,p.2.2) ∈ T)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
private theorem supported_mono {U T : Finset (X × Y × Z)} (h : U ⊆ T)
    {p : X × Y × Z} (hp : supported U p) : supported T p := by
  obtain ⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩ := hp
  exact ⟨⟨z,h hz⟩,⟨y,h hy⟩,⟨x,h hx⟩⟩

/-- An accidental triangle in a linear triple system has three distinct, forced records. -/
private theorem certificate (T : Finset (X × Y × Z)) [ExplicitDisjoint T]
    (p : X × Y × Z) (hp : p ∉ T) (hs : supported T p) :
    ∃ F : Finset (X × Y × Z), F ⊆ T ∧ F.card = 3 ∧
      ∀ U ⊆ T, supported U p → F ⊆ U := by
  classical
  obtain ⟨x,y,z⟩ := p
  obtain ⟨⟨z₁,hxy⟩,⟨y₂,hxz⟩,⟨x₃,hyz⟩⟩ := hs
  change (x,y,z) ∉ T at hp
  change (x,y,z₁) ∈ T at hxy
  change (x,y₂,z) ∈ T at hxz
  change (x₃,y,z) ∈ T at hyz
  have hz : z₁ ≠ z := fun h => hp (h ▸ hxy)
  have hx : x ≠ x₃ := fun h => hp (h ▸ hyz)
  refine ⟨{(x,y,z₁),(x,y₂,z),(x₃,y,z)}, ?_, ?_, ?_⟩
  · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hxy (And.intro hxz hyz)
  · simp [card_insert_of_notMem,Prod.mk.injEq,hz,hx]
  · intro U hU hsU
    obtain ⟨⟨z',hz'⟩,⟨y',hy'⟩,⟨x',hx'⟩⟩ := hsU
    have ez := ExplicitDisjoint.inj₂ (t := T) hxy (hU hz')
    have ey := ExplicitDisjoint.inj₁ (t := T) hxz (hU hy')
    have ex := ExplicitDisjoint.inj₀ (t := T) hyz (hU hx')
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨ez ▸ hz', ey ▸ hy', ex ▸ hx'⟩

/-- If at most |B| supported triangles fail P and actual records satisfy P, thinning
can eliminate every failure for the cost of |B|/q³, where q = 2^t. -/
theorem clean_supported (T B : Finset (X × Y × Z)) [ExplicitDisjoint T] (t : ℕ)
    (P : X × Y × Z → Prop) (genuine : ∀ p ∈ T, P p)
    (cover : ∀ p, supported T p → ¬ P p → p ∈ B) :
    ∃ U ⊆ T, (∀ p, supported U p → P p) ∧
      T.card*(2^t)^2 ≤ U.card*(2^t)^3 + B.card := by
  classical
  let A := B.filter fun p => supported T p ∧ ¬ P p
  have existF (i : ↥A) : ∃ F : Finset (X × Y × Z), F ⊆ T ∧ F.card = 3 ∧
      ∀ U ⊆ T, supported U i.val → F ⊆ U := by
    obtain ⟨_,hs,hp⟩ := mem_filter.mp i.property
    exact certificate T i.val (fun hi => hp (genuine _ hi)) hs
  let f (i : ↥A) := (existF i).choose
  let D := A.attach.image f
  obtain ⟨U,hU,hfree,hsize⟩ := independent T D t (by
    intro F hF
    obtain ⟨i,_,rfl⟩ := mem_image.mp hF
    exact ⟨(existF i).choose_spec.1,(existF i).choose_spec.2.1⟩)
  have hDB : D.card ≤ B.card := calc
    D.card ≤ A.attach.card := card_image_le
    _ = A.card := card_attach
    _ ≤ B.card := card_le_card (filter_subset _ _)
  refine ⟨U,hU,?_,hsize.trans (Nat.add_le_add_left hDB _)⟩
  intro p hs
  by_contra hp
  have hT := supported_mono hU hs
  let i : ↥A := ⟨p, mem_filter.mpr ⟨cover p hT hp,hT,hp⟩⟩
  exact hfree (f i) (mem_image.mpr ⟨i,mem_attach _ _,rfl⟩) ((existF i).choose_spec.2.2 U hU hs)

/-- A linear exceptional-triangle budget still gives a fixed positive retained density.
For example, if |B| ≤ C|T| it suffices to choose 2^(2t) ≥ 2C. -/
theorem positive_density (T B : Finset (X × Y × Z)) [ExplicitDisjoint T] (t : ℕ)
    (P : X × Y × Z → Prop) (genuine : ∀ p ∈ T, P p)
    (cover : ∀ p, supported T p → ¬ P p → p ∈ B)
    (budget : 2*B.card ≤ T.card*(2^t)^2) :
    ∃ U ⊆ T, (∀ p, supported U p → P p) ∧ T.card ≤ 2*(2^t)*U.card := by
  obtain ⟨U,hU,hP,hs⟩ := clean_supported T B t P genuine cover
  refine ⟨U,hU,hP,?_⟩
  let q := 2^t
  have hpos : 0 < q^2 := by dsimp [q]; positivity
  have h : T.card*q^2 ≤ 2*(U.card*q^3) := by
    change T.card*q^2 ≤ U.card*q^3 + B.card at hs
    change 2*B.card ≤ T.card*q^2 at budget
    omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc q^2 * T.card = T.card*q^2 := by ac_rfl
       _ ≤ 2*(U.card*q^3) := h
       _ = q^2 * (2*q*U.card) := by ring


open EuclideanGeometry

/-- Bounded ratio palette with at most C|T| exceptional supported triangles.
All geometric requirements match the registered Erdős 101 step. -/
def approximate_concentration : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k C : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ*(S.card : ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ η*(S.card : ℝ)^2 ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
    ∃ a b d : S → S → ℝˣ,
      (∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) ∧
    ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∃ B : Finset (S × S × S), B.card ≤ C*T.card ∧
      ∀ p, supported T p → a p.1 p.2.2 * d p.1 p.2.1 / b p.2.1 p.2.2 ∉ K → p ∈ B

private theorem dyadic_growth (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- In the registered mixed-ratio problem one may allow linearly many exceptional
triangles, with an arbitrary fixed coefficient C depending only on the input density. -/
theorem exact_iff_approximate : OMA.R_Erdos101_erdos_101_R2.H1 ↔ approximate_concentration := by
  classical
  constructor
  · intro orig δ hδ
    obtain ⟨k,η,hη,N,h⟩ := orig δ hδ
    refine ⟨k,0,η,hη,N,?_⟩
    intro S hS hcap hd
    obtain ⟨T,hD,hT,hinj,hgeom,a,b,d,he,K,hK,hP⟩ := h S hS hcap hd
    refine ⟨T,hD,hT,hinj,hgeom,a,b,d,he,K,hK,∅,by simp,?_⟩
    intro p hs hnot
    exact (hnot (hP _ _ _ hs.1 hs.2.1 hs.2.2)).elim
  · intro approx δ hδ
    obtain ⟨k,C,η,hη,N,h⟩ := approx δ hδ
    let q : ℕ := 2^(C+1)
    have hq : 0 < (q : ℝ) := by dsimp [q]; positivity
    have hscale : 0 < 2*(q : ℝ) := by positivity
    have hqC : C+1 ≤ q := (Nat.le_succ _).trans (dyadic_growth (C+1))
    have hcost : 2*C ≤ q^2 := by
      have hl : (C+1)^2 ≤ q^2 := Nat.pow_le_pow_left hqC 2
      nlinarith
    refine ⟨k+1,η/(2*(q:ℝ)),div_pos hη hscale,N,?_⟩
    intro S hS hcap hd
    obtain ⟨T,hD,hT,hinj,hgeom,a,b,d,he,K,hK,B,hB,hcover⟩ := h S hS hcap hd
    let : ExplicitDisjoint T := hD
    let val (p : S × S × S) := a p.1 p.2.2 * d p.1 p.2.1 / b p.2.1 p.2.2
    have genuine (p) (hp : p ∈ T) : val p ∈ insert 1 K := by
      have h1 : val p = 1 := by
        dsimp [val]
        rw [(he p hp).2.2, mul_comm (a p.1 p.2.2), div_mul_cancel, div_self']
      rw [h1]; exact mem_insert_self _ _
    have budget : 2*B.card ≤ T.card*q^2 := calc
      _ ≤ 2*(C*T.card) := Nat.mul_le_mul_left _ hB
      _ = T.card*(2*C) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcost
    obtain ⟨U,hU,hP,hsize⟩ := positive_density T B (C+1) (fun p => val p ∈ insert 1 K)
      genuine (fun p hs hp => hcover p hs (fun hmem => hp (mem_insert_of_mem hmem))) budget
    have dU : ExplicitDisjoint U :=
      ⟨fun _ _ _ _ hr hs => hD.inj₀ (hU hr) (hU hs),
       fun _ _ _ _ hr hs => hD.inj₁ (hU hr) (hU hs),
       fun _ _ _ _ hr hs => hD.inj₂ (hU hr) (hU hs)⟩
    have sizeR : (T.card : ℝ) ≤ 2*(q:ℝ)*(U.card:ℝ) := by exact_mod_cast hsize
    have dense : η/(2*(q:ℝ))*(S.card:ℝ)^2 ≤ U.card := calc
      _ = (η*(S.card:ℝ)^2)/(2*(q:ℝ)) := by ring
      _ ≤ _ := (div_le_iff₀ hscale).mpr (by linarith)
    refine ⟨U,dU,dense,hinj.mono hU,fun e heU => hgeom e (hU heU),a,b,d,
      fun e heU => he e (hU heU),insert 1 K,?_,?_⟩
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right hK 1)
    · intro x y z hxy hxz hyz
      exact hP (x,y,z) ⟨hxy,hxz,hyz⟩

end SparseTriangleCleanup
#print axioms SparseTriangleCleanup.independent
#print axioms SparseTriangleCleanup.positive_density
#print axioms SparseTriangleCleanup.exact_iff_approximate

