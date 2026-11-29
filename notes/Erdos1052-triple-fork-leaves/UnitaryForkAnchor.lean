import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation

namespace UnitaryForkAnchor

/-- An odd divisor x of the successor of an odd integer y occurs with
multiplier at least two. -/
theorem double_le {x y : ℕ} (hx : Odd x) (hy : Odd y) (h : x ∣ 1+y) :
    2*x ≤ 1+y := by
  obtain ⟨d, hd⟩ := h
  have htwo : 2 ≤ d := by
    by_contra! hsmall
    have either : d = 0 ∨ d = 1 := by omega
    rcases either with rfl | rfl
    · simp at hd
    · rw [Nat.mul_one] at hd
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      omega
  have le := Nat.mul_le_mul_left x htwo
  omega

/-- A supplier path from any member ends at a divisor of u. Each of its
edges records its two endpoints, the nonterminal condition, and growth. -/
theorem terminal {S : Finset ℕ} {u cap : ℕ}
    (bounded : ∀ s ∈ S, s ≤ cap) (lower : ∀ s ∈ S, 3 ≤ s)
    (odd : ∀ s ∈ S, Odd s)
    (supply : ∀ s ∈ S, ¬s ∣ u → ∃ t ∈ S, s ∣ 1+t)
    {s : ℕ} (hs : s ∈ S) :
    ∃ y ∈ S, y ∣ u ∧ s ≤ y ∧
      Relation.ReflTransGen (fun x t : ℕ =>
        x ∈ S ∧ t ∈ S ∧ ¬x ∣ u ∧ x ∣ 1+t ∧ 2*x ≤ 1+t) s y := by
  let reach (x : ℕ) := ∃ y ∈ S, y ∣ u ∧ x ≤ y ∧
    Relation.ReflTransGen (fun v t : ℕ =>
      v ∈ S ∧ t ∈ S ∧ ¬v ∣ u ∧ v ∣ 1+t ∧ 2*v ≤ 1+t) x y
  have solve : ∀ k, ∀ x ∈ S, cap-x=k → reach x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx hk
      by_cases hxu : x ∣ u
      · exact ⟨x, hx, hxu, le_rfl, .refl⟩
      obtain ⟨t, ht, div⟩ := supply x hx hxu
      have step := double_le (odd x hx) (odd t ht) div
      have lt : x < t := by have := lower x hx; omega
      have down : cap-t < k := by have := bounded t ht; omega
      obtain ⟨y,hy,root,order,path⟩ := ih (cap-t) down t ht rfl
      exact ⟨y,hy,root,lt.le.trans order,
        Relation.ReflTransGen.head ⟨hx,ht,hxu,div,step⟩ path⟩
  exact solve _ s hs rfl

end UnitaryForkAnchor

#print axioms UnitaryForkAnchor.double_le
#print axioms UnitaryForkAnchor.terminal
