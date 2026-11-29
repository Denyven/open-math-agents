import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib

/- Large 3-adic valuation in the binary exponent of a unitary perfect number.
At valuation at least nine the binary shift supplies 3^10 and 19. The exact
Euler product then requires ten or more simple odd primes. If only zero,
one, two, or three simple primes are 2 modulo 3, the respective minima
are 131, 26, 14, and 11. At nine simple primes the initial-prime bounds
leave one set whose shifts do not spend any simple prime twice. It
contains simple 19 and 37, but the shifts of 2 and 37 both spend 19.
The 1217/1000 square-product bound is @ZenithRains #71350, using
@ubuwaits #5438. The 3-adic binary seed is also used in @mattdorman
#72758. @dogaozden #72470 expands the unitary-divisor product, and
@defvs #324991 and @Heroic297 #334220 recorded why the valuation
identity alone leaves the uniform bound open. The support bounds are original. -/

open Finset
namespace FourSimplePrimes
open OMA.R_Erdos1052_erdos_1052_R2

lemma multiplier_nonnegative (p : ℕ) : 0 ≤ (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p := by
  positivity

lemma multiplier_antitone {x y : ℕ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) y ≤ (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) x := by
  let u : ℚ := x
  let v : ℚ := y
  have hu : 3 ≤ u := by dsimp [u]; exact_mod_cast hx
  have huv : u ≤ v := by dsimp [u,v]; exact_mod_cast hxy
  have hv : 3 ≤ v := hu.trans huv
  have base : 0 ≤ u*v-u-v-1 := by
    nlinarith [mul_nonneg (show 0 ≤ u-2 by linarith) (show 0 ≤ v-2 by linarith)]
  change v*(v+1)/(v^2+1) ≤ u*(u+1)/(u^2+1)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) base]

theorem simple_product_capped {T : Finset ℕ} {e : ℕ → ℕ} {c : ℚ}
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < e p)
    (ceiling : (∏ p ∈ T,(1+((p:ℚ)^2)⁻¹)) ≤ c) :
    (∏ p ∈ T, (1+((p:ℚ)^e p)⁻¹)) ≤
      c * ∏ p ∈ T.filter (fun p => e p=1), (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p := by
  classical
  let S := T.filter (fun p => e p=1)
  let base := fun p : ℕ => 1 + ((p:ℚ)^2)⁻¹
  let extra := fun p : ℕ => if e p=1 then (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p else 1
  have point (p : ℕ) (hp : p∈T) :
      1 + ((p:ℚ)^e p)⁻¹ ≤ base p * extra p := by
    have properties := prime p hp
    have pos : (0:ℚ)<p := by exact_mod_cast properties.1.pos
    by_cases isSimple : e p=1
    · simp only [base, extra, isSimple, if_true, pow_one]
      apply le_of_eq
      field_simp
    · have sq := inv_anti₀ (sq_pos_of_pos pos)
          (pow_le_pow_right₀ (show (1:ℚ)≤p by exact_mod_cast properties.1.one_le)
            (show 2≤e p by omega))
      simpa [base,extra,isSimple] using add_le_add_right sq 1
  have extras : (∏ p ∈ T,extra p) = ∏ p ∈ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p := by
    simp [extra,S,prod_ite]
  have bound := prod_le_prod (s:=T) (f:=fun p : ℕ => 1+((p:ℚ)^e p)⁻¹)
    (g:=fun p => base p*extra p) (fun _ _ => by positivity) point
  rw [prod_mul_distrib,extras] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right ceiling
    (prod_nonneg fun p _ => multiplier_nonnegative p))

theorem odd_euler_ratio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (htwo : 2∈n.primeFactors) :
    (1+((2:ℚ)^n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2,(1+((p:ℚ)^n.factorization p)⁻¹)) = 2 := by
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p:ℚ)^n.factorization p)) = 2*n := by
    obtain ⟨_,h⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hn.2.ne'] at h
    exact_mod_cast h
  have hden : (∏ p ∈ n.primeFactors,(p:ℚ)^n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hquot (p : ℕ) (hp : p∈n.primeFactors) :
      1+((p:ℚ)^n.factorization p)⁻¹ = (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors,(1+((p:ℚ)^n.factorization p)⁻¹))=2 := by
    rw [prod_congr rfl hquot,prod_div_distrib,hnum,hden]
    have nz : (n:ℚ)≠0 := by exact_mod_cast hn.2.ne'
    field_simp
  rw [←mul_prod_erase n.primeFactors (fun p => 1+((p:ℚ)^n.factorization p)⁻¹) htwo] at hratio
  simpa only [Nat.cast_ofNat] using hratio

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem sharp_square_product (T : Finset ℕ) (prime : ∀ p∈T, p.Prime ∧ p≠2) :
    (∏ p∈T, (1+((p:ℚ)^2)⁻¹)) ≤ 1217/1000 := by
  let B := (range 401).filter (fun p => p.Prime ∧ p≠2)
  let f := fun p : ℕ => 1+((p:ℚ)^2)⁻¹
  have low : (∏ p∈T∩B,f p) ≤ ∏ p∈B,f p :=
    prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _ => by dsimp [f]; positivity)
      (fun p _ _ => by dsimp [f]; linarith [inv_nonneg.mpr (sq_nonneg (p:ℚ))])
  have hi := odd_square_tail (T\B) 401 (by decide) (fun p hp => by
    obtain ⟨t,b⟩ := mem_sdiff.mp hp
    have h := prime p t
    refine ⟨?_,h.1.odd_of_ne_two h.2⟩
    by_contra! below
    exact b (mem_filter.mpr ⟨mem_range.mpr below,h⟩))
  have number : (∏ p∈B,f p)*(1+(2*(401:ℚ)-3)⁻¹)≤1217/1000 := by decide +kernel
  change (∏ p∈T,f p)≤_
  rw [←prod_inter_mul_prod_sdiff T B f]
  exact (mul_le_mul low hi (prod_nonneg fun p _ => by positivity)
    (prod_nonneg fun p _ => by dsimp [f]; positivity)).trans number

theorem single_supplier {n p u v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (prime : p.Prime) (odd : p≠2) (simple : n.factorization p=1)
    (uN : u∈n.primeFactors) (vN : v∈n.primeFactors) (different : v≠u)
    (first : p∣1+u^n.factorization u) : ¬p∣1+v^n.factorization v := by
  intro second
  let f := fun q => 1+q^n.factorization q
  have balance : (∏ q∈n.primeFactors,f q)=2*n := by
    obtain ⟨pos,h⟩ := sum_udiv_of_isUnitaryPerfect hn
    rwa [sum_udiv_eq_prod pos.ne'] at h
  have subset : ({u,v}:Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    rcases (show q=u ∨ q=v by simpa using hq) with rfl|rfl <;> assumption
  have divides : ∀ q∈({u,v}:Finset ℕ), p∣f q := by
    intro q hq
    rcases (show q=u ∨ q=v by simpa using hq) with rfl|rfl
    · exact first
    · exact second
  have part : p^({u,v}:Finset ℕ).card ∣ ∏ q∈({u,v}:Finset ℕ),f q := by
    simpa only [prod_const] using prod_dvd_prod_of_dvd (fun _ : ℕ => p) f divides
  have whole : p^2∣2*n := by
    rw [←balance]
    simpa [different.symm] using part.trans (prod_dvd_prod_of_subset _ _ f subset)
  have cop := ((Nat.coprime_primes prime Nat.prime_two).mpr odd).pow_left 2
  have two := (prime.pow_dvd_iff_le_factorization hn.2.ne').mp (cop.dvd_of_dvd_mul_left whole)
  omega

end FourSimplePrimes

/- Upper bounds for simple-prime multipliers of a prescribed residue class. -/

open Finset
namespace OddExponentSupport
open FourSimplePrimes

lemma multiplier_one_le {p : ℕ} (lower : 1 ≤ p) : 1 ≤ (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p := by
  have cast : (1:ℚ) ≤ p := by exact_mod_cast lower
  apply (le_div_iff₀ (by positivity)).2
  nlinarith

/-- A class of at most k primes contributes no more than the k smallest
eligible primes: compare its outlying terms and unfilled positions at the cutoff. -/
theorem initial_product {S B : Finset ℕ} {cut : ℕ} (base : 3 ≤ cut)
    (size : S.card ≤ B.card)
    (inside : ∀ p∈B, 3 ≤ p ∧ p ≤ cut)
    (outside : ∀ p∈S, p∉B → cut ≤ p) :
    (∏ p ∈ S, (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p) ≤ ∏ p ∈ B, (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p := by
  have leftCards : (S \ B).card ≤ (B \ S).card := by
    rw [card_sdiff,card_sdiff,inter_comm B S]
    omega
  have above : (∏ p ∈ S \ B,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p) ≤ (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) cut^(S \ B).card := by
    rw [←prod_const]
    apply prod_le_prod (fun p _ => multiplier_nonnegative p)
    intro p hp
    obtain ⟨pS,pB⟩ := mem_sdiff.mp hp
    exact multiplier_antitone base (outside p pS pB)
  have below : (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) cut^(B \ S).card ≤ ∏ p ∈ B \ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p := by
    rw [←prod_const]
    apply prod_le_prod (fun _ _ => multiplier_nonnegative cut)
    intro p hp
    obtain ⟨lo,hi⟩ := inside p (mem_sdiff.mp hp).1
    exact multiplier_antitone lo hi
  have tail := above.trans ((pow_le_pow_right₀ (multiplier_one_le (by omega : 1 ≤ cut)) leftCards).trans below)
  rw [←prod_inter_mul_prod_sdiff S B (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)),←prod_inter_mul_prod_sdiff B S (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)),inter_comm B S]
  exact mul_le_mul_of_nonneg_left tail (prod_nonneg fun p _ => multiplier_nonnegative p)

/-- The whole odd-prime square product cap, with the factor at three replaced
by the bound for its forced exponent ten. -/
theorem repeated_three_product {T : Finset ℕ} {e : ℕ → ℕ}
    (props : ∀ p∈T, p.Prime ∧ p≠2 ∧ 0<e p)
    (three : 3∈T) (large : 10 ≤ e 3) :
    (∏ p ∈ T,(1+((p:ℚ)^e p)⁻¹)) ≤ 
      ((1217/1000:ℚ)*(9/10)*(1+((3:ℚ)^10)⁻¹))*
        ∏ p ∈ T.filter (fun p => e p=1),(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p := by
  let R := T.erase 3
  have cap := sharp_square_product T (fun p hp => ⟨(props p hp).1,(props p hp).2.1⟩)
  rw [←mul_prod_erase T (fun p : ℕ => 1+((p:ℚ)^2)⁻¹) three] at cap
  change (1+((3:ℚ)^2)⁻¹)*(∏ p ∈ R,(1+((p:ℚ)^2)⁻¹)) ≤ 1217/1000 at cap
  have sq : (∏ p ∈ R,(1+((p:ℚ)^2)⁻¹)) ≤ (1217/1000:ℚ)*(9/10) := by
    norm_num at cap ⊢
    linarith
  have other := simple_product_capped (fun p hp => props p (mem_of_mem_erase (s:=T) (a:=3) hp)) sq
  have same : R.filter (fun p => e p=1)=T.filter (fun p => e p=1) := by
    ext p
    simp only [R,mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨_,h⟩,v⟩
      exact ⟨h,v⟩
    · rintro ⟨h,v⟩
      exact ⟨⟨fun eq => by subst p; omega,h⟩,v⟩
  change (∏ p ∈ R,(1+((p:ℚ)^e p)⁻¹)) ≤ _* ∏ p ∈ R.filter (fun p => e p=1),(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p at other
  rw [same] at other
  have a : 1+((3:ℚ)^e 3)⁻¹ ≤ 1+((3:ℚ)^10)⁻¹ :=
    add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) large)) 1
  have mul := mul_le_mul a other (prod_nonneg fun p _ => by positivity) (by positivity)
  rw [←mul_prod_erase T (fun p : ℕ => 1+((p:ℚ)^e p)⁻¹) three]
  calc _ ≤ _ := mul
       _ = _ := by ring



theorem residue_product {S : Finset ℕ} {r cut : ℕ} (hc : 3 ≤ cut)
    (props : ∀ p∈S, p.Prime ∧ 5 ≤ p ∧ p%3=r) (size : S.card ≤ ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) r cut).card) :
    (∏ p ∈ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p) ≤ ∏ p ∈ (fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) r cut,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p := by
  apply initial_product hc size
  · intro p hp
    obtain ⟨r,_,l,_⟩ := mem_filter.mp hp
    exact ⟨by omega,(mem_range.mp r).le⟩
  · intro p hp out
    by_contra! h
    exact out (mem_filter.mpr ⟨mem_range.mpr h,props p hp⟩)

theorem all_product {S : Finset ℕ} {cut : ℕ} (hc : 3 ≤ cut)
    (props : ∀ p∈S, p.Prime ∧ 5 ≤ p) (size : S.card ≤ ((fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) cut).card) :
    (∏ p ∈ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p) ≤ ∏ p ∈ (fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) cut,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p := by
  apply initial_product hc size
  · intro p hp
    obtain ⟨r,_,l⟩ := mem_filter.mp hp
    exact ⟨by omega,(mem_range.mp r).le⟩
  · intro p hp out
    by_contra! h
    exact out (mem_filter.mpr ⟨mem_range.mpr h,props p hp⟩)

end OddExponentSupport

open Finset
namespace OddExponentSupport
open FourSimplePrimes


theorem integer_comparison (X Y : Finset ℕ)
    (cert : 251182840351*((fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) X*(fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) Y) <
      2*(229323571200*((fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) X*(fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) Y))) :
    ((524289/524288:ℚ)*(1217/1000)*(9/10)*(1+((3:ℚ)^10)⁻¹))*((∏p∈X,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(∏p∈Y,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p))<2 := by
  have ratio (T : Finset ℕ) :
      (∏p∈T,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)=((fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) T:ℚ)/((fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) T:ℚ) := by
    simp [Finset.prod_div_distrib]
  have pos (T : Finset ℕ) : (0:ℚ)<(fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) T := by
    exact_mod_cast (prod_pos (s:=T) (f:=fun p : ℕ => (p^2+1 : ℕ)) (fun p _ => Nat.succ_pos _))
  have c : ((524289/524288:ℚ)*(1217/1000)*(9/10)*(1+((3:ℚ)^10)⁻¹))=(251182840351/229323571200:ℚ) := by norm_num
  have cast : (251182840351:ℚ)*(((fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) X:ℚ)*((fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) Y:ℚ)) <
    2*(229323571200*(((fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) X:ℚ)*((fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) Y:ℚ))) := by exact_mod_cast cert
  rw [c,ratio X,ratio Y,div_mul_div_comm,div_mul_div_comm]
  exact (div_lt_iff₀ (mul_pos (by norm_num) (mul_pos (pos X) (pos Y)))).mpr cast

end OddExponentSupport

/- Kernel-checkable bounded divisibility test for the numerical prime tables. -/

open Finset
namespace OddExponentSupport

theorem prime_small_divisors (p : ℕ) : p.Prime ↔
    2 ≤ p ∧ ∀ d∈range (p.sqrt+1), 2 ≤ d → ¬d∣p := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨two,prime⟩
    refine ⟨two,?_⟩
    intro d hd large
    exact prime d large (by have small := mem_range.mp hd; omega)
  · rintro ⟨two,test⟩
    refine ⟨two,?_⟩
    intro d large small
    exact test d (mem_range.mpr (by omega)) large

theorem prime_trial_bool (p : ℕ) : p.Prime ↔ 2 ≤ p ∧
    (List.range (p.sqrt+1)).all (fun d => decide (d<2 ∨ ¬d∣p))=true := by
  simp only [prime_small_divisors,List.all_eq_true,List.mem_range,mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨two,test⟩
    refine ⟨two,?_⟩
    intro d hd
    by_cases lo : 2 ≤ d
    · exact Or.inr (test d hd lo)
    · exact Or.inl (by omega)
  · rintro ⟨two,test⟩
    refine ⟨two,?_⟩
    intro d hd lo
    exact (test d hd).resolve_left (by omega)

theorem residues_arithmetic (r cut : ℕ) : (fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) r cut =
    (range cut).filter (fun p : ℕ => 5 ≤ p ∧ p%3=r ∧
      (2 ≤ p ∧ (List.range (p.sqrt+1)).all (fun d => decide (d<2 ∨ ¬d∣p))=true)) := by
  ext p
  simp only [mem_filter,prime_trial_bool]
  tauto

theorem all_arithmetic (cut : ℕ) : (fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) cut =
    (range cut).filter (fun p : ℕ => 5 ≤ p ∧
      (2 ≤ p ∧ (List.range (p.sqrt+1)).all (fun d => decide (d<2 ∨ ¬d∣p))=true)) := by
  ext p
  simp only [mem_filter,prime_trial_bool]
  tauto

end OddExponentSupport

/- Finite abundance inequalities for an odd dyadic exponent divisible by 3^9. -/

open Finset
namespace OddExponentSupport
open FourSimplePrimes


set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem first_rows_nat : ∀ h∈range 4,
    3 ≤ (fun h : ℕ => match h with | 0 => 1724 | 1 => 230 | 2 => 98 | _ => 62) h ∧ 3 ≤ (fun h : ℕ => match h with | 0 => 3 | 1 => 6 | 2 => 12 | _ => 18) h ∧
    ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 2 ((fun h : ℕ => match h with | 0 => 3 | 1 => 6 | 2 => 12 | _ => 18) h)).card=h ∧ ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 1 ((fun h : ℕ => match h with | 0 => 1724 | 1 => 230 | 2 => 98 | _ => 62) h)).card+h+1=(fun h : ℕ => if h=0 then 131 else if h=1 then 26 else if h=2 then 14 else 11) h ∧
    251182840351*((fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 2 ((fun h : ℕ => match h with | 0 => 3 | 1 => 6 | 2 => 12 | _ => 18) h))*(fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 1 ((fun h : ℕ => match h with | 0 => 1724 | 1 => 230 | 2 => 98 | _ => 62) h))) <
      2*(229323571200*((fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 2 ((fun h : ℕ => match h with | 0 => 3 | 1 => 6 | 2 => 12 | _ => 18) h))*(fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 1 ((fun h : ℕ => match h with | 0 => 1724 | 1 => 230 | 2 => 98 | _ => 62) h)))) := by
  simp_rw [residues_arithmetic]
  decide +kernel

theorem first_rows : ∀ h∈range 4,
    3 ≤ (fun h : ℕ => match h with | 0 => 1724 | 1 => 230 | 2 => 98 | _ => 62) h ∧ 3 ≤ (fun h : ℕ => match h with | 0 => 3 | 1 => 6 | 2 => 12 | _ => 18) h ∧
    ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 2 ((fun h : ℕ => match h with | 0 => 3 | 1 => 6 | 2 => 12 | _ => 18) h)).card=h ∧ ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 1 ((fun h : ℕ => match h with | 0 => 1724 | 1 => 230 | 2 => 98 | _ => 62) h)).card+h+1=(fun h : ℕ => if h=0 then 131 else if h=1 then 26 else if h=2 then 14 else 11) h ∧
    ((524289/524288:ℚ)*(1217/1000)*(9/10)*(1+((3:ℚ)^10)⁻¹))*((∏ p ∈ (fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 2 ((fun h : ℕ => match h with | 0 => 3 | 1 => 6 | 2 => 12 | _ => 18) h),(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*
      ∏ p ∈ (fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 1 ((fun h : ℕ => match h with | 0 => 1724 | 1 => 230 | 2 => 98 | _ => 62) h),(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)<2 := by
  intro h hh
  obtain ⟨a,b,c,d,num⟩ := first_rows_nat h hh
  exact ⟨a,b,c,d,integer_comparison _ _ num⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem small_nine_nat :
    ((fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 30).card=8 ∧
    251182840351*((fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) ((fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 30)*(fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) ∅)<2*(229323571200*((fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) ((fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 30)*(fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) ∅)) ∧
    251182840351*((fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) ((fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 30)*(fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) {43})<2*(229323571200*((fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) ((fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 30)*(fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) {43})) ∧
    ∀ S∈((fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 43).powersetCard 9,
      (∀ q∈S,(S.filter (fun p => q∣p+1)).card ≤ 1) → (19∈S → 37∉S) →
      251182840351*((fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) S*(fun T : Finset ℕ => (∏ p ∈ T, (p*(p+1) : ℕ) : ℕ)) ∅)<2*(229323571200*((fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) S*(fun T : Finset ℕ => (∏ p ∈ T, (p^2+1 : ℕ) : ℕ)) ∅)) := by
  simp_rw [all_arithmetic]
  decide +kernel

theorem small_nine :
    ((fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 30).card=8 ∧ ((524289/524288:ℚ)*(1217/1000)*(9/10)*(1+((3:ℚ)^10)⁻¹))*(∏ p ∈ (fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 30,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)<2 ∧
    ((524289/524288:ℚ)*(1217/1000)*(9/10)*(1+((3:ℚ)^10)⁻¹))*((∏ p ∈ (fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 30,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 43)<2 ∧
    ∀ S∈((fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 43).powersetCard 9,
      (∀ q∈S,(S.filter (fun p => q∣p+1)).card ≤ 1) → (19∈S → 37∉S) →
      ((524289/524288:ℚ)*(1217/1000)*(9/10)*(1+((3:ℚ)^10)⁻¹))*(∏ p ∈ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)<2 := by
  obtain ⟨a,b,c,low⟩ := small_nine_nat
  refine ⟨a,by simpa only [prod_empty,mul_one] using integer_comparison _ _ b,
    by simpa only [prod_singleton] using integer_comparison _ _ c,?_⟩
  intro S inside limited N
  simpa only [prod_empty,mul_one] using integer_comparison _ _ (low S inside limited N)

theorem ten_or_more {S : Finset ℕ} (props : ∀p∈S, p.Prime ∧ 5 ≤ p)
    (simple : ∀q∈S,(S.filter (fun p => q∣p+1)).card ≤ 1)
    (nineteen : 19∈S → 37∉S) (abundant : 2 ≤ ((524289/524288:ℚ)*(1217/1000)*(9/10)*(1+((3:ℚ)^10)⁻¹))*(∏ p ∈ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)) :
    10 ≤ S.card := by
  classical
  by_contra! below
  by_cases tiny : S.card ≤ 8
  · have top := all_product (by decide : 3 ≤ 30) props (tiny.trans small_nine.1.ge)
    exact (not_lt_of_ge (abundant.trans
      (mul_le_mul_of_nonneg_left top (by norm_num)))) small_nine.2.1
  have nine : S.card=9 := by omega
  by_cases all : S⊆(fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 43
  · exact (not_lt_of_ge abundant) (small_nine.2.2.2 S (mem_powersetCard.mpr ⟨all,nine⟩) simple nineteen)
  · obtain ⟨r,rS,out⟩ := not_subset.mp all
    have big : 43 ≤ r := by
      by_contra! low
      exact out (mem_filter.mpr ⟨mem_range.mpr low,props r rS⟩)
    have small : (S.erase r).card ≤ ((fun cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p)) 30).card := by
      rw [card_erase_of_mem rS,small_nine.1]
      omega
    have other := all_product (by decide : 3 ≤ 30) (fun p hp => props p (mem_of_mem_erase hp)) small
    have gain := multiplier_antitone (by decide : 3 ≤ 43) big
    have upper := mul_le_mul other gain (multiplier_nonnegative r)
      (prod_nonneg fun p _ => multiplier_nonnegative p)
    rw [←prod_erase_mul _ _ rS] at abundant
    exact (not_lt_of_ge (abundant.trans
      (mul_le_mul_of_nonneg_left upper (by norm_num)))) small_nine.2.2.1

theorem few_suppliers {S : Finset ℕ} (props : ∀p∈S, p.Prime ∧ 5 ≤ p)
    (abundant : 2 ≤ ((524289/524288:ℚ)*(1217/1000)*(9/10)*(1+((3:ℚ)^10)⁻¹))*(∏ p ∈ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p))
    (few : (S.filter (fun p => p%3=2)).card<4) :
    (fun h : ℕ => if h=0 then 131 else if h=1 then 26 else if h=2 then 14 else 11) (S.filter (fun p => p%3=2)).card ≤ S.card := by
  let C := S.filter (fun p => p%3=2)
  let D := S \ C
  let h := C.card
  have small : h<4 := few
  obtain ⟨cut1,cut2,num2,num1,bound⟩ := first_rows h (mem_range.mpr small)
  have sub : C⊆S := filter_subset _ _
  have cprops (p : ℕ) (pC : p∈C) : p.Prime ∧ 5 ≤ p ∧ p%3=2 := by
    obtain ⟨pS,res⟩ := mem_filter.mp pC
    exact ⟨(props p pS).1,(props p pS).2,res⟩
  have dprops (p : ℕ) (pD : p∈D) : p.Prime ∧ 5 ≤ p ∧ p%3=1 := by
    obtain ⟨pS,pC⟩ := mem_sdiff.mp pD
    obtain ⟨pr,lo⟩ := props p pS
    have two : p%3≠2 := fun h => pC (mem_filter.mpr ⟨pS,h⟩)
    have nonzero : p%3≠0 := fun eq => by
      have hd := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero eq)
      omega
    exact ⟨pr,lo,by omega⟩
  by_contra! bad
  change S.card<(fun h : ℕ => if h=0 then 131 else if h=1 then 26 else if h=2 then 14 else 11) h at bad
  have size : D.card ≤ ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 1 ((fun h : ℕ => match h with | 0 => 1724 | 1 => 230 | 2 => 98 | _ => 62) h)).card := by
    change (S \ C).card ≤ _
    rw [card_sdiff_of_subset sub]
    change ((fun r cut : ℕ => (range cut).filter (fun p => p.Prime ∧ 5≤p ∧ p%3=r)) 1 ((fun h : ℕ => match h with | 0 => 1724 | 1 => 230 | 2 => 98 | _ => 62) h)).card+C.card+1=(fun h : ℕ => if h=0 then 131 else if h=1 then 26 else if h=2 then 14 else 11) h at num1
    omega
  have upper2 := residue_product cut2 cprops num2.ge
  have upper1 := residue_product cut1 dprops size
  have comp := mul_le_mul upper2 upper1 (prod_nonneg fun p _ => multiplier_nonnegative p)
    (prod_nonneg fun p _ => multiplier_nonnegative p)
  have split := prod_inter_mul_prod_sdiff S C (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1))
  rw [inter_eq_right.mpr sub] at split
  rw [←split] at abundant
  exact (not_lt_of_ge (abundant.trans
    (mul_le_mul_of_nonneg_left comp (by norm_num)))) bound

end OddExponentSupport

/- A finite certificate for the rank contribution of the binary component. -/
open Finset
namespace OddExponentSupport

/-- Nine modular cubings certify a divisor of the large odd seed. -/
theorem cubed_residue (q k : ℕ) :
    2^(3^k)%q=Nat.rec (motive:=fun _ => ℕ) (2%q) (fun _ t => t^3%q) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    change 2^(3^(k+1))%q=(Nat.rec (motive:=fun _ => ℕ) (2%q) (fun _ t => t^3%q) k)^3%q
    rw [pow_succ 3 k,pow_mul,Nat.pow_mod,ih]

theorem seed_dvd_of_mod {q : ℕ}
    (certificate : (Nat.rec (motive:=fun _ => ℕ) (2%q) (fun _ t => t^3%q) 9+1%q)%q=0) :
    q∣2^(3^9)+1 := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,cubed_residue]
  exact certificate

theorem forced_seed_count {a n : ℕ} (np : n≠0) (two : 2∈n.primeFactors)
    (three : 3∈n.primeFactors) (factor : 2^(3^9)+1∣2^a+1) (binary : 2^a+1∣2*n) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let C := S.filter (fun p => p%3=2)
    16+C.card ≤ n.primeFactors.card := by
  classical
  let F : Finset ℕ := {19,163,1459,17497,52489,87211,135433,139483,1220347,
    5419387,6049243,28934011,227862073,272010961}
  let D := insert 2 (insert 3 F)
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let C := S.filter (fun p => p%3=2)
  have facts : ∀p∈F, p.Prime ∧ p%3=1 ∧ p≠2 ∧
      (Nat.rec (motive:=fun _ => ℕ) (2%p) (fun _ t => t^3%p) 9+1%p)%p=0 := by
    set_option maxRecDepth 65536 in
    set_option maxHeartbeats 12000000 in
    simp_rw [prime_small_divisors]
    set_option maxRecDepth 65536 in
    set_option maxHeartbeats 12000000 in
    decide +kernel
  have sixteen : D.card=16 := by decide +kernel
  have inc : D⊆n.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl|rest
    · exact two
    rcases mem_insert.mp rest with rfl|pF
    · exact three
    obtain ⟨prime,_,odd,hit⟩ := facts p pF
    apply Nat.mem_primeFactors.mpr
    exact ⟨prime,(prime.dvd_mul.mp ((seed_dvd_of_mod hit).trans (factor.trans binary))).resolve_left
      (fun nd => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp nd)),np⟩
  have rest : C⊆n.primeFactors := (filter_subset _ _).trans (filter_subset _ _)
  have sep : Disjoint D C := by
    apply disjoint_left.mpr
    intro p pD pC
    obtain ⟨pS,p2⟩ := mem_filter.mp pC
    rcases mem_insert.mp pD with at2|pD
    · exact (mem_filter.mp pS).2.1 at2
    rcases mem_insert.mp pD with at3|pF
    · subst p
      norm_num at p2
    have other := (facts p pF).2.1
    omega
  change 16+C.card ≤ n.primeFactors.card
  rw [←sixteen,←card_union_of_disjoint sep]
  exact card_le_card (union_subset inc rest)

end OddExponentSupport

/- High 3-adic valuation of an odd binary exponent forces many simple odd
primes. The score-table statement asks for a uniform bound on that valuation.
The dyadic supplier has long been noted, in particular in @mattdorman #72758;
we quantify the number of simple factors by their residues modulo three. -/

open Finset
namespace OddExponentSupport
open FourSimplePrimes
open OMA.R_Erdos1052_erdos_1052_R2

theorem high_odd_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) (high : 9 ≤ (n.factorization 2).factorization 3) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let h := (S.filter (fun p => p%3=2)).card
    10 ≤ S.card ∧ (19∈S → 37∉S) ∧ (h<4 → (fun h : ℕ => if h=0 then 131 else if h=1 then 26 else if h=2 then 14 else 11) h ≤ S.card) ∧
      16+h ≤ n.primeFactors.card ∧ 18 ≤ n.primeFactors.card := by
  classical
  let a := n.factorization 2
  let T := n.primeFactors.erase 2
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  have aPos : 0<a := odd.pos
  have aDiv : 3^9∣a := (Nat.prime_three.pow_dvd_iff_le_factorization aPos.ne').mpr high
  obtain ⟨j,split⟩ := aDiv
  have jOdd : Odd j := Nat.Odd.of_mul_right (show Odd (3^9*j) by rwa [←split])
  have a19 : 19 ≤ a := by
    have pow : 19 ≤ 3^9 := by decide
    exact pow.trans (Nat.le_of_dvd aPos ⟨j,split⟩)
  have power : 2^(3^9)+1∣2^a+1 := by
    simpa only [split,pow_mul,one_pow] using jOdd.nat_add_dvd_pow_add_pow (2^(3^9)) 1
  have atThree : 3^10∣2^a+1 := (seed_dvd_of_mod (q:=3^10) (by decide +kernel)).trans power
  have atNineteen : 19∣2^a+1 := (seed_dvd_of_mod (q:=19) (by decide +kernel)).trans power
  have two : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact aPos.ne'
  let f := fun p => 1+p^(n.factorization p)
  have balance : (∏ p ∈ n.primeFactors,f p)=2*n := by
    obtain ⟨_,eq⟩ := sum_udiv_of_isUnitaryPerfect hn
    rwa [sum_udiv_eq_prod hn.2.ne'] at eq
  have bin : 2^a+1∣2*n := by
    rw [←balance]
    simpa [f,a,add_comm] using dvd_prod_of_mem f two
  have e3 : 10 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp
    ((by decide : Nat.Coprime (3^10) 2).dvd_of_dvd_mul_left (atThree.trans bin))
  have three : 3∈T := by
    apply mem_erase.mpr
    refine ⟨by decide,?_⟩
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have props (p : ℕ) (hp : p∈T) : p.Prime ∧ p≠2 ∧ 0<n.factorization p := by
    obtain ⟨p2,pN⟩ := mem_erase.mp hp
    have prime := Nat.prime_of_mem_primeFactors pN
    exact ⟨prime,p2,prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pN)⟩
  have v {p : ℕ} (hp : p∈S) : n.factorization p=1 := (mem_filter.mp hp).2.2
  have properties (p : ℕ) (hp : p∈S) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨pN,p2,sp⟩ := mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors pN
    refine ⟨prime,?_⟩
    by_contra! low
    have choices : ∀r∈range 5, r.Prime → r=2 ∨ r=3 := by decide +kernel
    rcases choices p (mem_range.mpr low) prime with a|b
    · exact p2 a
    · subst p
      omega
  have suppliers (q : ℕ) (qS : q∈S) :
      (S.filter (fun p => q∣p+1)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro r hr t ht
    obtain ⟨rS,rd⟩ := mem_filter.mp hr
    obtain ⟨tS,td⟩ := mem_filter.mp ht
    by_contra ne
    apply single_supplier hn (properties q qS).1 (mem_filter.mp qS).2.1 (v qS)
      (mem_filter.mp tS).1 (mem_filter.mp rS).1 ne
    · simpa [v tS,add_comm] using td
    · simpa [v rS,add_comm] using rd
  have nineteen (h19 : 19∈S) (h37 : 37∈S) : False := by
    apply single_supplier hn (by decide : Nat.Prime 19) (by decide) (v h19) two
      (mem_filter.mp h37).1 (by decide)
    · simpa [a,add_comm] using atNineteen
    · norm_num [v h37]
  have same : T.filter (fun p => n.factorization p=1)=S := by
    ext p; simp [S,T]; tauto
  have product := repeated_three_product props three e3
  rw [same] at product
  have binary : 1+((2:ℚ)^n.factorization 2)⁻¹ ≤ 524289/524288 := by
    have m := inv_anti₀ (by positivity : (0:ℚ)<2^19)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) a19)
    norm_num at m
    change 1+((2:ℚ)^a)⁻¹ ≤ _
    linarith
  have upper := mul_le_mul binary product (prod_nonneg fun p _ => by positivity)
    (by norm_num : (0:ℚ) ≤ 524289/524288)
  have eq := odd_euler_ratio hn two
  change (1+((2:ℚ)^n.factorization 2)⁻¹)*(∏ p ∈ T,(1+((p:ℚ)^n.factorization p)⁻¹))=2 at eq
  rw [eq] at upper
  have sufficient : 2 ≤ ((524289/524288:ℚ)*(1217/1000)*(9/10)*(1+((3:ℚ)^10)⁻¹))*(∏ p ∈ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p) := by
    calc 2 ≤ _ := upper
         _ = _ := by ring
  let h := (S.filter (fun p => p%3=2)).card
  have rank : 16+h ≤ n.primeFactors.card :=
    forced_seed_count hn.2.ne' two (mem_of_mem_erase three) power bin
  have minimum := few_suppliers properties sufficient
  have rank18 : 18 ≤ n.primeFactors.card := by
    by_cases big : 2 ≤ h
    · omega
    have below : h<4 := by omega
    have bound := minimum below
    change (fun h : ℕ => if h=0 then 131 else if h=1 then 26 else if h=2 then 14 else 11) h ≤ S.card at bound
    have inc : S.card ≤ n.primeFactors.card := card_le_card (filter_subset _ _)
    have either : h=0 ∨ h=1 := by omega
    rcases either with zero|one
    · rw [zero] at bound
      norm_num at bound
      omega
    · rw [one] at bound
      norm_num at bound
      omega
  exact ⟨ten_or_more properties suppliers nineteen sufficient,nineteen,minimum,rank,rank18⟩

end OddExponentSupport

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R3

/-- At most three simple prime factors can supply a factor of 3. The odd
simple support has at least 131, 26, 14, or 11 members, respectively. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let h := (S.filter (fun p => p%3=2)).card
    Odd (n.factorization 2) → 9 ≤ (n.factorization 2).factorization 3 →
    h<4 → (19∈S → 37∉S) → 16+h ≤ n.primeFactors.card → 18 ≤ n.primeFactors.card →
    (if h=0 then 131 else if h=1 then 26 else if h=2 then 14 else 11) ≤ S.card →
    (n.factorization 2).factorization 3 ≤ B

/-- Four or more simple suppliers require ten or more simple odd primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    Odd (n.factorization 2) → 9 ≤ (n.factorization 2).factorization 3 →
    4 ≤ (S.filter (fun p => p%3=2)).card → (19∈S → 37∉S) → 10 ≤ S.card →
    16+(S.filter (fun p => p%3=2)).card ≤ n.primeFactors.card →
    (n.factorization 2).factorization 3 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨A,first⟩ ⟨B,second⟩
  refine ⟨max 8 (max A B),?_⟩
  intro n hn _ odd
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let h := (S.filter (fun p => p%3=2)).card
  by_cases high : 9 ≤ (n.factorization 2).factorization 3
  · obtain ⟨many,occupied,rare,rank,rank18⟩ := OddExponentSupport.high_odd_support hn odd high
    by_cases few : h<4
    · exact (first n hn odd high few occupied rank rank18 (rare few)).trans ((le_max_left A B).trans (le_max_right _ _))
    · have enough : 4 ≤ h := by omega
      exact (second n hn odd high enough occupied many rank).trans ((le_max_right A B).trans (le_max_right _ _))
  · exact (show (n.factorization 2).factorization 3 ≤ 8 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H1_R3
