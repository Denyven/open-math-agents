import UnitaryForkAnchor
import Mathlib.Logic.Relator
import Mathlib.Data.Finset.Image

open Finset
namespace TripleForkLeaves

theorem path_le {R : ℕ → ℕ → Prop} (inc : ∀{x y}, R x y → x<y)
    {x y : ℕ} (p : Relation.ReflTransGen R x y) : x≤y := by
  induction p with
  | refl => exact le_rfl
  | tail _ edge ih => exact ih.trans (inc edge).le

/-- Distinct children of one parent have disjoint sets of descendants. -/
theorem separate {R : ℕ → ℕ → Prop} (unique : Relator.RightUnique R)
    (inc : ∀{x y}, R x y → x<y) {x z parent leaf : ℕ}
    (xp : R x parent) (zp : R z parent) (ne : x≠z)
    (lx : Relation.ReflTransGen R leaf x) (lz : Relation.ReflTransGen R leaf z) : False := by
  have stop {a b : ℕ} (ap : R a parent) (bp : R b parent) (neq : a≠b)
      (move : Relation.ReflTransGen R a b) : False := by
    rcases move.cases_head with equal | ⟨t,atStep,after⟩
    · exact neq equal
    · have same : parent=t := unique ap atStep
      have le : t≤b := path_le inc after
      have lt : b<parent := inc bp
      omega
  rcases Relation.ReflTransGen.total_of_right_unique unique lx lz with xz | zx
  · exact stop xp zp ne xz
  · exact stop zp xp ne.symm zx

/-- Every vertex in a strictly increasing supplier forest has a leaf below it. -/
theorem find_leaf {S : Finset ℕ} {R : ℕ → ℕ → Prop}
    (inc : ∀{x y}, R x y → x<y) {x : ℕ} (hx : x∈S) :
    ∃ l∈S, (∀ v∈S, ¬R v l) ∧ Relation.ReflTransGen R l x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases terminal : ∀v∈S, ¬R v x
    · exact ⟨x,hx,terminal,.refl⟩
    push Not at terminal
    obtain ⟨v,hv,edge⟩ := terminal
    obtain ⟨l,hl,closed,path⟩ := ih v (inc edge) hv
    exact ⟨l,hl,closed,path.tail edge⟩

/-- Select one distinct leaf below every sibling in any finite set of children. -/
theorem leaves_for_children {S P : Finset ℕ} {R : ℕ → ℕ → Prop} {q : ℕ}
    (unique : Relator.RightUnique R) (inc : ∀{x y}, R x y → x<y)
    (sub : P⊆S) (children : ∀x∈P, R x q) :
    ∃ f : ℕ → ℕ, Set.InjOn f (P : Set ℕ) ∧
      ∀ x∈P, f x∈S ∧ (∀ v∈S, ¬R v (f x)) ∧ Relation.ReflTransGen R (f x) x := by
  classical
  have has (x : ℕ) (hx : x∈P) := find_leaf inc (sub hx)
  let f := fun x => if hx : x∈P then Classical.choose (has x hx) else 0
  have how (x : ℕ) (hx : x∈P) :
      f x∈S ∧ (∀ v∈S, ¬R v (f x)) ∧ Relation.ReflTransGen R (f x) x := by
    simpa only [f,dif_pos hx] using Classical.choose_spec (has x hx)
  refine ⟨f,?_,how⟩
  intro x hx y hy eq
  by_contra ne
  exact separate unique inc (children x hx) (children y hy) ne
    (how x hx).2.2 (eq.symm ▸ (how y hy).2.2)

end TripleForkLeaves
#print axioms TripleForkLeaves.separate
#print axioms TripleForkLeaves.leaves_for_children
