import BalancedPolynomial121687
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The original ordered polynomial, specialized to the first and middle increments. -/
open Finset MvPolynomial
namespace BalancedSlice121687

abbrev Binary := MvPolynomial (Fin 2) ℚ

noncomputable def expression {n : ℕ} {σ : Type*} (x : Fin n → MvPolynomial σ ℚ) :
    MvPolynomial σ ℚ :=
  (C (1 / (n : ℚ)) * ∑ k, x k ^ n) ^ (2*n-2) -
    ∏ k, C (1/2 : ℚ) * (x k ^ (2*n-2) + (∏ j ∈ univ.erase k, x j)^2)

noncomputable def ordered (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  expression (fun k : Fin n => ∑ i ∈ univ.filter (fun i => i ≤ k), X i)

def middle (h : ℕ) : Fin (2*h+2) := ⟨h+1, by omega⟩

noncomputable def select (h : ℕ) (u t : Binary) :
    MvPolynomial (Fin (2*h+2)) ℚ →+* Binary :=
  eval₂Hom C (fun i => (if i.val = 0 then u else 0) + (if i = middle h then t else 0))

theorem map_partial_sum (h : ℕ) (u t : Binary) (k : Fin (2*h+2)) :
    select h u t (∑ i ∈ univ.filter (fun i => i ≤ k), X i) =
      if k < middle h then u else u+t := by
  let z : Fin (2*h+2) := ⟨0, by omega⟩
  have hz (i : Fin (2*h+2)) : i.val = 0 ↔ i = z := by
    constructor
    · intro e; exact Fin.ext e
    · rintro rfl; rfl
  have first : z ≤ k := Fin.le_def.mpr (Nat.zero_le _)
  simp only [select, map_sum, eval₂Hom_X', hz, sum_add_distrib, sum_ite_eq', mem_filter,
    mem_univ, true_and, first, if_true]
  by_cases e : k < middle h
  · simp [e, not_le.mpr e]
  · simp [e, le_of_not_gt e]

theorem halves (h : ℕ) (u v : Binary) :
    let n := 2*h+2
    let x := fun k : Fin n => if k < middle h then u else v
    (∑ k, x k ^ n) = (h+1 : ℕ) • (u^n+v^n) ∧
    (∏ k, (x k^(2*n-2)+(∏ j ∈ univ.erase k, x j)^2)) =
      (u^n*v^n)^h*(u^n+v^n)^n := by
  classical
  let n := 2*h+2
  let c := middle h
  let p := fun k : Fin n => k < c
  let x := fun k : Fin n => if p k then u else v
  have lo : (univ.filter p).card = h+1 := by
    have e : univ.filter p = Iio c := by ext i; simp [p]
    rw [e, Fin.card_Iio]
    rfl
  have hi : (univ.filter (fun k => ¬p k)).card = h+1 := by
    have e : univ.filter (fun k => ¬p k) = Ici c := by ext i; simp [p, not_lt]
    rw [e, Fin.card_Ici]
    change 2*h+2-(h+1) = h+1
    omega
  change (∑ k, x k^n) = (h+1) • (u^n+v^n) ∧
      (∏ k, (x k^(2*n-2)+(∏ j ∈ univ.erase k, x j)^2)) = (u^n*v^n)^h*(u^n+v^n)^n
  constructor
  · change (∑ k, (if p k then u else v)^n) = _
    rw [sum_apply_ite (fun _ => u) (fun _ => v) (fun z => z^n)]
    simp only [sum_const, lo, hi, nsmul_add]
  · have ex (k : Fin n) : (∏ j ∈ univ.erase k, x j) =
        if p k then u^h*v^(h+1) else v^h*u^(h+1) := by
      change (∏ j ∈ univ.erase k, if p j then u else v) = _
      rw [prod_ite (fun _ => u) (fun _ => v)]
      simp only [prod_const, filter_erase]
      by_cases e : p k
      · have kl : k ∈ univ.filter p := by simpa using e
        have kh : k ∉ univ.filter (fun j => ¬p j) := by simpa using e
        simp only [e, if_true, card_erase_of_mem kl, erase_eq_of_notMem kh, lo, hi,
          Nat.add_sub_cancel]
      · have kl : k ∉ univ.filter p := by simpa using e
        have kh : k ∈ univ.filter (fun j => ¬p j) := by simpa using e
        simp [e, card_erase_of_mem kh, lo, hi, mul_comm]
    let a := u^(2*n-2)+(u^h*v^(h+1))^2
    let b := v^(2*n-2)+(v^h*u^(h+1))^2
    have site (k : Fin n) :
        x k^(2*n-2)+(∏ j ∈ univ.erase k, x j)^2 = if p k then a else b := by
      rw [ex]
      by_cases e : p k <;> simp [x, a, b, e]
    simp only [site]
    rw [prod_ite (s := univ) (p := p) (fun _ => a) (fun _ => b)]
    simp only [prod_const, lo, hi]
    exact BalancedPolynomial121687.split_product u v h

theorem specialized (h : ℕ) (u t : Binary) :
    select h u t (ordered (2*h+2)) =
      C ((1/2 : ℚ)^(2*(2*h+2)-2)) * BalancedPolynomial121687.cleared u t h := by
  classical
  let n := 2*h+2
  let K := 2*n-2
  let q : Binary := C (1/2 : ℚ)
  let v := u+t
  let x := fun k : Fin n => if k < middle h then u else v
  have mapped : select h u t (ordered n) = expression x := by
    let orig := fun k : Fin n => ∑ i ∈ univ.filter (fun i => i ≤ k),
      (X i : MvPolynomial (Fin n) ℚ)
    have partial_eq (k : Fin n) : select h u t (orig k) = x k := map_partial_sum h u t k
    have const_eq (a : ℚ) : select h u t (C a) = C a := by simp [select]
    change select h u t (expression orig) = expression x
    simp only [expression, map_sub, map_pow, map_mul, map_sum, map_prod, map_add,
      const_eq, partial_eq]
  have hsum := (halves h u v).1
  have hprod := (halves h u v).2
  have scalar : (1/(n:ℚ))*((h+1:ℕ):ℚ) = 1/2 := by
    dsimp [n]
    push_cast
    have hn : (2:ℚ)*h+2 ≠ 0 := by positivity
    field_simp
  have mean : C (1/(n:ℚ)) * (∑ k, x k^n) = q*(u^n+v^n) := by
    rw [show (∑ k, x k^n) = _ from hsum, nsmul_eq_mul, ←mul_assoc]
    have hm : ((h+1:ℕ):Binary) = C ((h+1:ℕ):ℚ) := by simp
    rw [hm, ←map_mul, scalar]
  have q4 : q^2*(4:Binary) = 1 := by
    have e := congrArg (C (σ := Fin 2)) (show (1/2:ℚ)^2*4 = 1 by norm_num)
    simpa only [q, map_mul, map_pow, map_ofNat, map_one] using e
  have qscale : q^n = q^K*4^h := by
    calc q^n = q^n*(q^2*4)^h := by rw [q4]; simp
         _ = q^K*4^h := by
           rw [mul_pow, ←mul_assoc, ←pow_mul, ←pow_add,
             show n+2*h=K by dsimp [n,K]; omega]
  rw [mapped]
  change (C (1/(n:ℚ))*(∑ k, x k^n))^K -
      (∏ k, q*(x k^K+(∏ j ∈ univ.erase k, x j)^2)) =
      C ((1/2:ℚ)^K)*((u^n+v^n)^K-(u^n+v^n)^n*(4*u^n*v^n)^h)
  rw [mean, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hprod, mul_pow, qscale,
    map_pow]
  change q^K*(u^n+v^n)^K-q^K*4^h*((u^n*v^n)^h*(u^n+v^n)^n) =
      q^K*((u^n+v^n)^K-(u^n+v^n)^n*(4*u^n*v^n)^h)
  simp only [mul_pow]
  ring

theorem coefficients (h : ℕ) (a : Fin 2 →₀ ℕ) :
    0 ≤ (select h (X (0 : Fin 2)) (X (1 : Fin 2)) (ordered (2*h+2))).coeff a := by
  rw [specialized, coeff_C_mul]
  exact mul_nonneg (by positivity) (BalancedPolynomial121687.coefficient_nonneg h a)

end BalancedSlice121687
#print axioms BalancedSlice121687.map_partial_sum
#print axioms BalancedSlice121687.halves
#print axioms BalancedSlice121687.specialized
#print axioms BalancedSlice121687.coefficients
