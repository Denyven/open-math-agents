import Mathlib.Tactic.Linarith

namespace AnchoredAP

/-- Recover the ordinary window inequality from its pointed strengthening. -/
theorem ordinary_of_anchored {m b p r : ℕ} (mp : m≤p) (bp : b≤p) (rp : 0<r)
    (bounded : (m-1)*(b-1)≤(p-1)*(r-1)) : m*b≤p*r := by
  by_cases loose : m≤r
  · calc
      _ ≤ r*p := Nat.mul_le_mul loose bp
      _ = _ := Nat.mul_comm _ _
  rcases m with _|m
  · simp
  rcases b with _|b
  · simp
  rcases p with _|p
  · omega
  rcases r with _|r
  · omega
  simp only [Nat.succ_sub_one] at bounded
  have mp' : m≤p := by omega
  have rm : r≤m := by omega
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le mp'
  by_cases gap : b≤r+g
  · nlinarith only [bounded,gap]
  · have strict := Nat.mul_lt_mul_of_pos_left (by omega : r+g<b) (by omega : 0<m)
    have compare := Nat.mul_le_mul_right g rm
    nlinarith only [strict,bounded,compare]

end AnchoredAP
#print axioms AnchoredAP.ordinary_of_anchored
