import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! Dyadic valuation and growth along chains of simple prime shifts.
@zarnab222-dev #46821 proved the modulo-5 monotonicity and stationary valuation classes.
@ayutaz's note #224379 identified the modulo-31 obstruction to a run of valuations divisible by five.
The joint 13 and 31 valuation certificate, sharp rate on the residue graph and growth argument are by @Denyven. -/

open Finset
namespace SimpleChainRate

private theorem power15 (k : ℕ) : 2^k % 15 = 2^(k%4) % 15 := by
  have h : (2:ℕ)^4 ≡ 1 [MOD 15] := by decide
  have hh := (h.pow (k/4)).mul_right (2^(k%4))
  simpa only [←pow_mul,←pow_add,one_pow,one_mul,Nat.div_add_mod,Nat.ModEq] using hh

private theorem not_zero {p t : ℕ} (hp : p.Prime) (ht : t.Prime) (ne : p ≠ t) : p%t ≠ 0 := by
  intro h
  exact ne ((Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero h)).symm

private theorem next_nonzero {x y t k : ℕ} (hy : y.Prime) (ht : t.Prime) (t2 : t ≠ 2)
    (different : y ≠ t) (edge : 1+x=2^k*y) : (1+x)%t ≠ 0 := by
  intro h
  rw [edge] at h
  rcases ht.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h|h
  · exact t2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow h))
  · exact different ((Nat.prime_dvd_prime_iff_eq ht hy).mp h).symm

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8000 in
private theorem table : ∀ q r : Fin 15, ∀ k : Fin 4,
    q.val % 3 = 1 → r.val % 3 = 1 →
    1 ≤ q.val % 5 → q.val % 5 ≤ 3 → 1 ≤ r.val % 5 → r.val % 5 ≤ 3 →
    (1+q.val)%15 = (2^k.val*r.val)%15 →
    r.val%5 ≤ q.val%5 ∧ (r.val%5 = q.val%5 →
      (q.val%5 = 1 ∧ k.val=1) ∨ (q.val%5=3 ∧ k.val=3)) := by decide +kernel

theorem monotone_step {q r s k l : ℕ} (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (qbig : 5<q) (rbig : 5<r) (s3 : s ≠ 3) (s5 : s ≠ 5)
    (qr : 1+q=2^k*r) (rs : 1+r=2^l*s) :
    q%3=1 ∧ r%3=1 ∧ 1 ≤ r%5 ∧ r%5 ≤ q%5 ∧ q%5 ≤ 3 ∧
      (r%5=q%5 → (q%5=1 ∧ k%4=1) ∨ (q%5=3 ∧ k%4=3)) := by
  have q3 := not_zero pq Nat.prime_three (by omega)
  have r3 := not_zero pr Nat.prime_three (by omega)
  have q5 := not_zero pq (by decide : Nat.Prime 5) (by omega)
  have r5 := not_zero pr (by decide : Nat.Prime 5) (by omega)
  have a3 := next_nonzero pr Nat.prime_three (by decide) (by omega) qr
  have b3 := next_nonzero ps Nat.prime_three (by decide) s3 rs
  have a5 := next_nonzero pr (by decide : Nat.Prime 5) (by decide) (by omega) qr
  have b5 := next_nonzero ps (by decide : Nat.Prime 5) (by decide) s5 rs
  have eq : (1+q%15)%15=(2^(k%4)*(r%15))%15 := by
    calc
      _ = (1+q)%15 := Nat.add_mod_mod ..
      _ = (2^k*r)%15 := congrArg (·%15) qr
      _ = _ := by simp only [Nat.mul_mod, power15 k, Nat.mod_mod]
  have qr3 : q%15%3=q%3 := Nat.mod_mod_of_dvd _ (by decide)
  have rr3 : r%15%3=r%3 := Nat.mod_mod_of_dvd _ (by decide)
  have qr5 : q%15%5=q%5 := Nat.mod_mod_of_dvd _ (by decide)
  have rr5 : r%15%5=r%5 := Nat.mod_mod_of_dvd _ (by decide)
  have h := table ⟨q%15,Nat.mod_lt _ (by decide)⟩ ⟨r%15,Nat.mod_lt _ (by decide)⟩
    ⟨k%4,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) eq
  dsimp only at h
  rw [qr5,rr5] at h
  exact ⟨by omega,by omega,by omega,h.1,by omega,h.2⟩


private def weightTable : Array ℕ := #[
  0, 8, 4, 10, 13, 13, 19, 10, 7, 17, 12, 9, 0, 0, 16, 10, 16, 16, 18, 21,
  15, 20, 17, 17, 6, 0, 0, 21, 14, 20, 0, 0, 10, 11, 2, 14, 14, 0, 0, 0,
  18, 8, 17, 15, 15, 19, 14, 15, 18, 16, 11, 0, 0, 20, 14, 20, 20, 20, 22, 16,
  28, 0, 0, 3, 0, 0, 17, 11, 14, 12, 17, 18, 13, 10, 18, 15, 2, 0, 0, 19,
  10, 14, 17, 19, 21, 18, 23, 22, 20, 13, 0, 0, 0, 0, 11, 9, 16, 12, 9, 5,
  15, 11, 7, 0, 0, 17, 13, 15, 15, 18, 20, 15, 18, 20, 16, 4, 0, 0, 20, 11,
  18, 19, 23, 0, 0, 0, 9, 12, 3, 0, 0, 16, 9, 15, 16, 16, 17, 13, 13, 17,
  15, 7, 0, 0, 19, 15, 19, 19, 19, 22, 17, 26, 22, 17, 0, 0, 0, 4, 12, 12,
  13, 15, 14, 14, 8, 19, 14, 4, 0, 0, 18, 11, 17, 13, 18, 20, 17, 21, 21, 19,
  8, 0, 0, 23, 17, 0, 0, 3, 10, 8, 3, 18, 10, 8, 0, 0, 15, 13, 14, 14,
  17, 21, 11, 16, 20, 16, 5, 0, 0, 20, 13, 19, 17, 22, 24, 21, 0, 0, 8, 0,
  0, 0, 12, 8, 16, 14, 14, 18, 12, 11, 18, 14, 10, 0, 0, 18, 14, 18, 18, 19,
  18, 15, 24, 21, 18, 6, 0, 0, 0, 10, 15, 11, 11, 15, 12, 6, 17, 15, 1, 0,
  0, 19, 9, 17, 16, 17, 19, 16, 19, 20, 18, 12, 0, 0, 22, 15, 22, 22, 0, 0,
  7, 1, 11, 9, 7, 0, 0, 16, 12, 15, 13, 18, 19, 14, 14, 19, 12, 3, 0, 0,
  16, 12, 18, 18, 21, 23, 20, 27, 24, 0, 0, 0, 0, 13, 8, 14, 15, 15, 16, 11,
  9, 16, 13, 8, 0, 0, 17, 14, 17, 17, 15, 21, 16, 22, 21, 16, 5, 0, 0, 20,
  0, 0, 14, 12, 10, 13, 4, 13, 13, 5, 0, 0, 17, 11, 16, 16, 16, 18, 15, 17,
  19, 17, 9, 0, 0, 21, 16, 21, 21, 19, 23, 0, 0, 9, 8, 7, 0, 0, 14, 13,
  13, 14, 16, 20, 14, 12, 20, 15, 6, 0, 0, 19, 12, 18, 17, 20, 22, 19, 25, 23,
  21, 10, 0
]

private def rawWeight (j : ℕ) : ℕ := weightTable[j]?.getD 0
private def weight (p : ℕ) : ℕ := rawWeight (p % 403)
private def valid (p : ℕ) : Bool := decide (p % 13 ≠ 0 ∧ p % 31 ≠ 0 ∧
  (1 + p) % 13 ≠ 0 ∧ (1 + p) % 31 ≠ 0)
private def height (p : ℕ) : ℕ :=
  if p % 5 = 1 then 2 + weight p else if p % 5 = 2 then 1 else 0

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 65536 in
private theorem small_table : ∀ y : Fin 403, ∀ j : Fin 4,
    let h := 5 + 4*j.val
    let x := (2^h*y.val + 402) % 403
    valid x = true → valid y.val = true → 11 + rawWeight x ≤ 2*h + rawWeight y.val := by
  decide +kernel

private theorem weight_le (p : ℕ) : weight p ≤ 28 := by
  have table : ∀ r : Fin 403, rawWeight r.val ≤ 28 := by decide +kernel
  exact table ⟨p%403, Nat.mod_lt _ (by decide)⟩

private theorem height_le (p : ℕ) : height p ≤ 30 := by
  have := weight_le p
  unfold height
  split_ifs <;> omega

private theorem valid_mod (p : ℕ) : valid (p%403) = valid p := by
  have plus (m : ℕ) (d : m ∣ 403) : (1+p%403)%m=(1+p)%m := by
    calc
      _ = (1%m+(p%403)%m)%m := Nat.add_mod ..
      _ = (1%m+p%m)%m := by rw [Nat.mod_mod_of_dvd _ d]
      _ = _ := (Nat.add_mod ..).symm
  simp only [valid, plus 13 (by decide), plus 31 (by decide),
    Nat.mod_mod_of_dvd p (by decide : 13∣403), Nat.mod_mod_of_dvd p (by decide : 31∣403)]

private theorem prime_valid {q r h : ℕ} (qp : q.Prime) (rp : r.Prime)
    (qbig : 31 < q) (rbig : 31 < r) (edge : 1+q=2^h*r) : valid q = true := by
  simp only [valid, decide_eq_true_eq]
  exact ⟨not_zero qp (by decide : Nat.Prime 13) (by omega),
    not_zero qp (by decide : Nat.Prime 31) (by omega),
    next_nonzero rp (by decide : Nat.Prime 13) (by decide) (by omega) edge,
    next_nonzero rp (by decide : Nat.Prime 31) (by decide) (by omega) edge⟩

private theorem stationary {q r h : ℕ} (edge : 1+q=2^h*r) (cost : 5≤h) (branch : h%4=1)
    (qgood : valid q=true) (rgood : valid r=true) : 11 + weight q ≤ 2*h + weight r := by
  by_cases hlarge : 20≤h
  · have := weight_le q
    omega
  let j : Fin 4 := ⟨(h-5)/4, by omega⟩
  have eqj : 5+4*j.val=h := by dsimp [j]; omega
  have reduced : (2^h*(r%403)+402)%403=q%403 := by
    have cong := ((Nat.mod_modEq r 403).mul_left (2^h)).add_right 402
    exact cong.trans (show 2^h*r+402 ≡ q [MOD 403] by rw [←edge]; change (1+q+402)%403=q%403; omega)
  have row := small_table ⟨r%403, Nat.mod_lt _ (by decide)⟩ j
  dsimp only at row
  rw [eqj, reduced] at row
  exact row (by rwa [valid_mod]) (by rwa [valid_mod])

private theorem height_step {q r s h k : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (qbig : 31<q) (rbig : 31<r) (sbig : 31<s) (qr : 1+q=2^h*r) (rs : 1+r=2^k*s)
    (cost : 5≤h) : 11 + height q ≤ 2*h + height r := by
  obtain ⟨_,_,rlo,order,qhi,when_equal⟩ := monotone_step qp rp sp (by omega) (by omega)
    (by omega) (by omega) qr rs
  by_cases eq : r%5=q%5
  · rcases when_equal eq with ⟨qone, hmod⟩ | ⟨qthree,hmod⟩
    · have rone := eq.trans qone
      have inc := stationary qr cost hmod (prime_valid qp rp qbig rbig qr) (prime_valid rp sp rbig sbig rs)
      simp only [height,qone,rone,if_pos] at *
      omega
    · have rthree := eq.trans qthree
      simp [height,qthree,rthree]
      omega
  · have qlo : 1≤q%5 := by omega
    have rhi : r%5≤3 := by omega
    unfold height
    split_ifs <;> omega

/-- In the high-valuation chain, the path uses at least 11/2 units of dyadic valuation
per link, up to an additive 16. The bound holds for every such path of primes. -/
theorem length_cost {L : ℕ} (f h : ℕ → ℕ) (primes : ∀ i ≤ L, (f i).Prime)
    (cost : ∀ i < L, 5 ≤ h i) (edges : ∀ i < L, 1+f i=2^(h i)*f (i+1)) :
    11*L ≤ 2*(∑i∈range L,h i)+32 := by
  have large (i : ℕ) (hi : i<L) : 31<f i := by
    have p := (primes (i+1) (by omega)).two_le
    have v : 2^5≤2^(h i) := Nat.pow_le_pow_right (by decide) (cost i hi)
    have m := Nat.mul_le_mul v p
    have e := edges i hi
    norm_num at m
    omega
  have first (i : ℕ) (hi : i+2<L) : 11+height (f i) ≤ 2*(h i)+height (f (i+1)) := by
    exact height_step (primes i (by omega)) (primes (i+1) (by omega)) (primes (i+2) (by omega))
      (large i (by omega)) (large (i+1) (by omega)) (large (i+2) hi) (edges i (by omega))
      (edges (i+1) (by omega)) (cost i (by omega))
  have partialCost (j : ℕ) (hj : j≤L) :
      11*j+height (f 0) ≤ 2*(∑i∈range j,h i)+height (f (min j (L-2))) + min 2 (j-(L-2)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      rw [sum_range_succ]
      by_cases early : j+2<L
      · have inc := first j early
        have eqj : min j (L-2)=j := by omega
        have eqs : min (j+1) (L-2)=j+1 := by omega
        rw [eqj] at prev
        rw [eqs]
        omega
      · have minj : min (j+1) (L-2)=min j (L-2) := by omega
        rw [minj]
        have := cost j (by omega)
        omega
  have boundAtEnd := partialCost L le_rfl
  have bound := height_le (f (min L (L-2)))
  omega

/-- This residue cycle realizes average cost 44/8 in the finite model. -/
theorem exact_residue_cycle :
    let R : Fin 8 → ℕ := ![15,202,296,173,81,330,300,22]
    let H : Fin 8 → ℕ := ![5,5,5,5,5,5,5,9]
    (∀ i : Fin 8, (R i).Coprime 403 ∧ (1+R i).Coprime 403 ∧
      H i % 4 = 1 ∧ (1+R i)%403=(2^(H i)*R (i+1))%403) ∧ ∑i,H i=44 := by
  decide +kernel

end SimpleChainRate

#print axioms SimpleChainRate.length_cost
#print axioms SimpleChainRate.exact_residue_cycle
