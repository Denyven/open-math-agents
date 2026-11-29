import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! For even n, specialize half the partial sums to u, and half to u+t.
All degrees of this binary sector of MathOverflow 121687 have a
subtraction-free certificate, valid for arbitrarily large even n. -/
open Finset
namespace BalancedPolynomial121687

def geom {R : Type*} [CommSemiring R] (x y : R) (d : ℕ) : R :=
  ∑ i ∈ range d, x^i*y^(d-1-i)

def positiveForm {R : Type*} [CommSemiring R] (u t : R) (h : ℕ) : R :=
  let n := 2*h+2
  let U := u^n
  let V := (u+t)^n
  let S := U+V
  S^n*(t*geom (u+t) u n)^2*geom (S^2) (4*U*V) h

def cleared {R : Type*} [CommRing R] (u t : R) (h : ℕ) : R :=
  let n := 2*h+2
  let U := u^n
  let V := (u+t)^n
  let S := U+V
  S^(2*n-2)-S^n*(4*U*V)^h

theorem factor {R : Type*} [CommRing R] (u t : R) (h : ℕ) :
    cleared u t h = positiveForm u t h := by
  let n := 2*h+2
  let U := u^n
  let V := (u+t)^n
  let S := U+V
  let B := 4*U*V
  have cross : t*geom (u+t) u n = V-U := by
    simpa only [V,U,geom,add_sub_cancel_left,mul_comm t] using geom_sum₂_mul (u+t) u n
  have sq : S^2-B = (V-U)^2 := by dsimp only [S,B]; ring
  have difference : geom (S^2) B h * (V-U)^2 = (S^2)^h-B^h := by
    rw [←sq]
    exact geom_sum₂_mul (S^2) B h
  change S^(2*n-2)-S^n*B^h=S^n*(t*geom (u+t) u n)^2*geom (S^2) B h
  rw [cross,show 2*n-2=n+2*h by dsimp only [n]; omega,pow_add,pow_mul,←mul_sub,←difference]
  ring

/-- The two site factors in the original right-hand product have a common sum. -/
theorem split_product {R : Type*} [CommRing R] (u v : R) (h : ℕ) :
    let n := 2*h+2
    (u^(2*n-2)+(u^h*v^(h+1))^2)^(h+1) * (v^(2*n-2)+(v^h*u^(h+1))^2)^(h+1) =
      (u^n*v^n)^h*(u^n+v^n)^n := by
  dsimp only
  let n := 2*h+2
  change (u^(2*n-2)+(u^h*v^(h+1))^2)^(h+1) * (v^(2*n-2)+(v^h*u^(h+1))^2)^(h+1) =
    (u^n*v^n)^h*(u^n+v^n)^n
  have one (a b : R) : a^(2*n-2)+(a^h*b^(h+1))^2 = a^(2*h)*(a^n+b^n) := by
    rw [show 2*n-2=2*h+n by dsimp only [n]; omega,pow_add,mul_pow,←pow_mul,←pow_mul,
      show h*2=2*h by omega, show (h+1)*2=n by dsimp only [n]; omega]
    ring
  rw [one u v,one v u,add_comm (v^n) (u^n)]
  let S := u^n+v^n
  change (u^(2*h)*S)^(h+1)*(v^(2*h)*S)^(h+1)=(u^n*v^n)^h*S^n
  have index : 2*h*(h+1)=n*h := by dsimp only [n]; ring
  have group (a : R) : (a^(2*h))^(h+1) = (a^n)^h := by rw [←pow_mul,←pow_mul,index]
  simp only [mul_pow,group]
  have doubled : S^n = S^(h+1)*S^(h+1) := by
    rw [←pow_add,show h+1+(h+1)=n by dsimp only [n]; omega]
  rw [doubled]
  ring

/-- The cleared expression has natural-number coefficients in the two increments. -/
theorem coefficient_nonneg (h : ℕ) (m : Fin 2 →₀ ℕ) :
    0 ≤ (cleared (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) h :
      MvPolynomial (Fin 2) ℚ).coeff m := by
  let base : MvPolynomial (Fin 2) ℕ :=
    positiveForm (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) h
  have mapped : MvPolynomial.map (Nat.castRingHom ℚ) base =
      cleared (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)) h := by
    rw [factor]
    simp [base,positiveForm,geom]
  rw [←mapped,MvPolynomial.coeff_map]
  exact Nat.cast_nonneg _

end BalancedPolynomial121687
#print axioms BalancedPolynomial121687.factor
#print axioms BalancedPolynomial121687.split_product
#print axioms BalancedPolynomial121687.coefficient_nonneg
