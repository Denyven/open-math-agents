import UnitaryElevenOddWindow
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
namespace ElevenOddExponent

theorem exact_price {E : ℕ} {S : Finset ℕ} (ep : 0<E) (positive : ∀ x∈S, 0<x)
    (eq : (E+1)*(∏ x∈S, (x+1)) = 2*(E*(∏ x∈S, x))) :
    ratio E*(∏ x∈S, ratio x) = 2 := by
  have atom (x : ℕ) (hp : 0<x) : ratio x*(x:ℚ)=((x+1:ℕ):ℚ) := by
    unfold ratio
    push_cast
    have not0 : (x:ℚ)≠0 := by exact_mod_cast hp.ne'
    field_simp
  have all : (∏ x∈S, ratio x)*(∏ x∈S, (x:ℚ))=∏ x∈S, ((x+1:ℕ):ℚ) := by
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x hx => atom x (positive x hx)
  have data : ((E+1:ℕ):ℚ)*(∏ x∈S, ((x+1:ℕ):ℚ))=2*((E:ℚ)*∏ x∈S,(x:ℚ)) := by
    have lifted := congrArg (fun x : ℕ => (x : ℚ)) eq
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_ofNat] using lifted
  have den : 0<(E:ℚ)*∏ x∈S,(x:ℚ) := mul_pos (by exact_mod_cast ep)
    (Finset.prod_pos fun x hx => by exact_mod_cast positive x hx)
  apply mul_right_cancel₀ den.ne'
  calc
    (ratio E*(∏ x∈S,ratio x))*((E:ℚ)*∏ x∈S,(x:ℚ)) =
        (ratio E*(E:ℚ))*((∏ x∈S,ratio x)*∏ x∈S,(x:ℚ)) := by ring
    _ = _ := by rw [atom E ep, all]; exact data

/-- An odd binary exponent is incompatible with ten odd prime-power
components when the components at 3 and 7 are both simple. -/
theorem exclude_odd {a : ℕ} {U : Finset ℕ} {e : ℕ → ℕ}
    (size : U.card=10) (data : ∀ p∈U, p.Prime ∧ p≠2 ∧ 0<e p)
    (h3 : 3∈U) (h7 : e 7=1) (v3 : e 3=1)
    (weight : a+1=∑ p∈U, (p^(e p)+1).factorization 2)
    (balance : (2^a+1)*(∏ p∈U, (p^(e p)+1)) = 2*(2^a*(∏ p∈U,p^(e p)))) :
    ¬Odd a := by
  intro oddA
  let f := fun p => p^(e p)
  let T := U.image f
  have f3 : f 3=3 := by simp [f,v3]
  have f7 : f 7=7 := by simp [f,h7]
  have ifprime {z p : ℕ} (zp : z.Prime) (hp : p∈U) (div : z∣f p) : z=p :=
    (Nat.prime_dvd_prime_iff_eq zp (data p hp).1).mp (zp.dvd_of_dvd_pow div)
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro p hp q hq eq
    exact ifprime (data p hp).1 hq (eq ▸ dvd_pow_self p (data p hp).2.2.ne')
  have counts : T.card=10 := (Finset.card_image_of_injOn inj).trans size
  have fp (p : ℕ) (hp : p∈U) : 0<f p := pow_pos (data p hp).1.pos _
  have oddf (p : ℕ) (hp : p∈U) : Odd (f p) := ((data p hp).1.odd_of_ne_two (data p hp).2.1).pow
  have each (p : ℕ) (hp : p∈U) : 1≤(f p+1).factorization 2 := by
    obtain ⟨k,hk⟩ := oddf p hp
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨k+1,by omega⟩
  have left : (U.erase 3).card=9 := by rw [Finset.card_erase_of_mem h3,size]
  have extra : 9≤∑ p∈U.erase 3,(f p+1).factorization 2 := by
    calc
      9 = ∑ _p∈U.erase 3,(1:ℕ) := by simp [left]
      _ ≤ _ := Finset.sum_le_sum fun p hp => each p (Finset.mem_of_mem_erase hp)
  have w := Finset.add_sum_erase U (fun p => (f p+1).factorization 2) h3
  have threeWeight : (f 3+1).factorization 2 = 2 := by rw [f3]; decide +kernel
  change a+1 = ∑ p∈U, (f p+1).factorization 2 at weight
  have a10 : 10≤a := by omega
  have seed : 3∣2^a+1 := by
    obtain ⟨k,hk⟩ := oddA
    rw [hk, pow_succ, pow_mul]
    apply Nat.modEq_zero_iff_dvd.mp
    have v := (((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k).mul_right 2).add_right 1
    have mod3 : ((2:ℕ)^2)^k*2+1 ≡ 3 [MOD 3] := by simpa only [one_pow,one_mul] using v
    exact mod3.trans (by decide : (3:ℕ) ≡ 0 [MOD 3])
  have tail : ¬3∣∏ p∈U.erase 3, f p := by
    intro d
    obtain ⟨p,hp,h⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff f).mp d
    exact (Finset.ne_of_mem_erase hp) (ifprime Nat.prime_three (Finset.mem_of_mem_erase hp) h).symm
  have noShift (p : ℕ) (hp : p∈U) : ¬3∣f p+1 := by
    intro div
    have multiple := mul_dvd_mul seed (div.trans (Finset.dvd_prod_of_mem (fun p => f p+1) hp))
    change 3*3∣(2^a+1)*(∏ p∈U,(p^(e p)+1)) at multiple
    rw [balance] at multiple
    change 3*3∣2*(2^a*(∏ p∈U,f p)) at multiple
    rw [←Finset.mul_prod_erase U f h3, f3] at multiple
    let M := ∏ p∈U.erase 3,f p
    have ord : 2*(2^a*(3*M))=3*(2*(2^a*M)) := by ring
    rw [ord] at multiple
    have divrest := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) multiple
    have rest := (Nat.prime_three.dvd_mul.mp divrest).resolve_left (by decide)
    exact tail ((Nat.prime_three.dvd_mul.mp rest).resolve_left
      (fun bad => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow bad)))
  have good (p : ℕ) (hp : p∈U) : eligible (f p) := by
    have pr := (data p hp).1
    have three : 3≤p := by have := pr.two_le; have := (data p hp).2.1; omega
    have low := Nat.le_of_dvd (fp p hp) (dvd_pow_self p (data p hp).2.2.ne')
    refine ⟨three.trans low, Nat.odd_iff.mp (oddf p hp),?_,?_,?_⟩
    · by_cases same : p=3
      · exact Or.inl (same ▸ f3)
      · right
        have nonzero : ¬3∣f p := fun div => same (ifprime Nat.prime_three hp div).symm
        have none := noShift p hp
        omega
    · intro eq
      have pf := ifprime (by decide : Nat.Prime 7) hp (eq ▸ (by decide : 7∣49))
      subst p
      omega
    · intro eq
      have pf := ifprime (by decide : Nat.Prime 5) hp (eq ▸ (by decide : 5∣55))
      have qf := ifprime (by decide : Nat.Prime 11) hp (eq ▸ (by decide : 11∣55))
      omega
  have allow : ∀x∈T, eligible x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact good p hp
  have total : (2^a+1)*(∏ x∈T,(x+1)) = 2*(2^a*(∏ x∈T,x)) := by
    dsimp only [T]
    rw [Finset.prod_image inj,Finset.prod_image inj]
    exact balance
  have price := exact_price (pow_pos (by decide : 0<2) a)
    (fun x hx => by have h := (allow x hx).1; omega) total
  have eb : ratio (2^a) ≤ 1025/1024 := by
    calc
      ratio (2^a) ≤ ratio (2^10) := ratio_anti (by decide) (Nat.pow_le_pow_right (by decide) a10)
      _ = _ := by decide +kernel
  have needed : (2:ℚ)≤(1025/1024:ℚ)*∏ x∈T,ratio x := price ▸
    mul_le_mul_of_nonneg_right eb (Finset.prod_nonneg fun x _ => (ratio_pos x).le)
  obtain ⟨present,cap⟩ := component_window T counts allow needed
  obtain ⟨p,hp,h43⟩ := Finset.mem_image.mp present
  have shift : 11∣f p+1 := by rw [h43]; decide
  have rhs := ((shift.trans (Finset.dvd_prod_of_mem (fun p => f p+1) hp))).trans (dvd_mul_left _ (2^a+1))
  change 11∣(2^a+1)*(∏ p∈U,(p^(e p)+1)) at rhs
  rw [balance] at rhs
  have prime11 : Nat.Prime 11 := by decide
  have plain := (prime11.dvd_mul.mp ((prime11.dvd_mul.mp rhs).resolve_left (by decide))).resolve_left
    (fun bad => (by decide : ¬11∣2) (prime11.dvd_of_dvd_pow bad))
  obtain ⟨q,hq,qd⟩ := (prime11.prime.dvd_finsetProd_iff f).mp plain
  obtain rfl := (ifprime prime11 hq qd).symm
  have ok := (good 11 hq).2.2.1
  have exp : 2≤e 11 := by
    have positive := (data 11 hq).2.2
    by_contra! small
    have one : e 11=1 := by omega
    have plain11 : f 11=11 := by simp [f,one]
    rw [plain11] at ok
    norm_num at ok
  have tooLarge : 121≤f 11 := Nat.pow_le_pow_right (by decide : 0<11) exp
  exact (not_lt_of_ge tooLarge) (cap (f 11) (Finset.mem_image_of_mem f hq))

end ElevenOddExponent
#print axioms ElevenOddExponent.exact_price
#print axioms ElevenOddExponent.exclude_odd
