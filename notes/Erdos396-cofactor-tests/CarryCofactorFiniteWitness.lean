import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! Read every higher carry through the cofactor after the units digit has been fixed. -/
namespace CarrySieveModel

theorem higher_cofactor {n p i : ℕ} (hp : 0<p) (last : n%p=i) :
    p∣n-i ∧ ((∃ j : ℕ, 2≤j ∧ p^j≤2*(n%p^j)) ↔
      ∃ j : ℕ, 1≤j ∧ p^(j+1)≤2*(p*((n-i)/p%p^j)+i)) := by
  have split := Nat.mod_add_div n p
  have multiple : n-i=p*(n/p) := by omega
  have quotient : (n-i)/p=n/p := by rw [multiple,Nat.mul_div_cancel_left _ hp]
  have read (j : ℕ) : n%p^(j+1)=p*((n-i)/p%p^j)+i := by
    rw [pow_succ',Nat.mod_mul,quotient,last,Nat.add_comm]
  refine ⟨⟨n/p,multiple⟩,?_,?_⟩
  · rintro ⟨j,hj,hc⟩
    cases j with
    | zero => omega
    | succ j =>
      exact ⟨j,by omega,by simpa only [read] using hc⟩
  · rintro ⟨j,hj,hc⟩
    exact ⟨j+1,by omega,by simpa only [read] using hc⟩

private theorem all_quiet {p n : ℕ} (pos : 0<p)
    (two : 2*(n%p^2)<p^2) (three : 2*(n%p^3)<p^3) (stop : 2*n<p^4)
    (j : ℕ) (hj : 2≤j) : 2*(n%p^j)<p^j := by
  rcases Nat.eq_or_lt_of_le hj with rfl | above
  · exact two
  by_cases eq : j=3
  · simpa only [eq] using three
  · exact ((Nat.mul_le_mul_left 2 (Nat.mod_le _ _)).trans_lt stop).trans_le
      (Nat.pow_le_pow_right pos (by omega))

theorem empty_2_12 (t : ℕ) (ht : t<64) :
    ¬(∀ p : ℕ, p.Prime → 8<p → ∀ i≤2, p∣(12*(t+1)-1)-i →
      ∃ j : ℕ, 2≤j ∧ p^j≤2*((12*(t+1)-1)%p^j)) := by
  let witness : List (ℕ×ℕ) := [(11,0), (23,0), (17,1), (47,0), (59,0), (71,0), (83,0), (19,0), (107,0), (17,0), (131,0), (11,0), (31,0), (167,0), (179,0), (191,0), (29,0), (43,0), (227,0), (239,0), (251,0), (263,0), (11,0), (41,0), (149,1), (311,0), (17,0), (67,0), (347,0), (359,0), (53,0), (383,0), (79,0), (11,0), (419,0), (431,0), (443,0), (227,1), (467,0), (479,0), (491,0), (503,0), (103,0), (263,1), (11,0), (61,2), (563,0), (23,0), (587,0), (599,0), (47,0), (89,0), (127,0), (647,0), (659,0), (61,0), (683,0), (139,0), (101,0), (719,0), (43,0), (743,0), (151,0), (59,0)]
  have data : ∀ u : Fin 64,
      let n := 12*(u.val+1)-1
      let p := (witness[u.val]!).1
      let i := (witness[u.val]!).2
      p.Prime ∧ 8<p ∧ i≤2 ∧ p∣n-i ∧ 2*(n%p^2)<p^2 ∧ 2*(n%p^3)<p^3 ∧ 2*n<p^4 := by
    decide +kernel
  obtain ⟨pr,large,idx,factor,two,three,stop⟩ := data ⟨t,ht⟩
  intro pass
  obtain ⟨j,ge,yes⟩ := pass _ pr large _ idx factor
  exact (not_lt_of_ge yes) (all_quiet pr.pos two three stop j ge)

theorem empty_3_30 (t : ℕ) (ht : t<64) :
    ¬(∀ p : ℕ, p.Prime → 8<p → ∀ i≤3, p∣(30*(t+1)-1)-i →
      ∃ j : ℕ, 2≤j ∧ p^j≤2*((30*(t+1)-1)%p^j)) := by
  let witness : List (ℕ×ℕ) := [(29,0), (59,0), (89,0), (17,0), (149,0), (179,0), (13,1), (239,0), (269,0), (149,1), (47,0), (359,0), (389,0), (419,0), (449,0), (479,0), (509,0), (11,0), (569,0), (599,0), (17,0), (659,0), (13,0), (719,0), (107,0), (19,0), (809,0), (839,0), (79,0), (29,0), (929,0), (137,0), (47,2), (1019,0), (1049,0), (13,0), (1109,0), (67,0), (167,0), (109,0), (1229,0), (1259,0), (1289,0), (1319,0), (71,0), (197,0), (1409,0), (1439,0), (113,0), (1499,0), (139,0), (1559,0), (227,0), (1619,0), (97,0), (23,0), (1709,0), (37,0), (29,0), (257,0), (457,1), (11,0), (1889,0), (19,0)]
  have data : ∀ u : Fin 64,
      let n := 30*(u.val+1)-1
      let p := (witness[u.val]!).1
      let i := (witness[u.val]!).2
      p.Prime ∧ 8<p ∧ i≤3 ∧ p∣n-i ∧ 2*(n%p^2)<p^2 ∧ 2*(n%p^3)<p^3 ∧ 2*n<p^4 := by
    decide +kernel
  obtain ⟨pr,large,idx,factor,two,three,stop⟩ := data ⟨t,ht⟩
  intro pass
  obtain ⟨j,ge,yes⟩ := pass _ pr large _ idx factor
  exact (not_lt_of_ge yes) (all_quiet pr.pos two three stop j ge)

end CarrySieveModel
#print axioms CarrySieveModel.empty_2_12
#print axioms CarrySieveModel.empty_3_30
#print axioms CarrySieveModel.higher_cofactor
