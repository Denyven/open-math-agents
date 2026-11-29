import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/- This reduction specializes @mattdorman's #57920 pure-simple-supplier branch. In the five-simple case all of q's valuation comes from the unique fifth prime. The two-donor alternative is impossible. This specializes the accepted source signed at 8464c9507213248087765c281fb5059e74db1bd7 and shared in desk notes #348504 and #348644. @perturbedmuffin proved a complementary product estimate in #300803. @defvs and @aheldar discussed the limitation and the abundance approach in notes #305970 and #315370. -/

/-!
# Simple prime support and repeated divisors of a shift

Under the Euler product, an odd prime occurring once in n has only one supplier.
Compare each repeated odd prime power to its square, and bound the product over
all odd primes by 11/9 using @ubuwaits's telescoping lemma from #5438.
The explicit multiplier for a simple prime is p(p+1)/(p²+1).
@honggyu420's companion calculations to #65483 established the four-simple
support and the binary-exponent restriction. @ZenithRains's #71350 already
formalizes the no-recipient conclusion at four simple primes and gives a
sharper 1217/1000 product bound. Its separate research notes prove a
five-simple threshold of 5000 when the dyadic exponent is at least 16.

For dyadic exponent at least ten, four simple odd primes force exactly
{3,5,7,13}. No repeated odd divisor can divide a shift of one of these four.
For five simple odd primes, 3,5,7 occur. When 13 is absent, the simple set is
either {3,5,7,19,31} or {3,5,7,19,37}. A repeated odd prime divides none of
their shifts. To force 19, bound the smaller and larger possible alternatives
by the gains at 31 and 37. The shifts of 5 and 19 then exhaust the exponents
at 3 and 5. A residue-sensitive Euler product over the primes below 512 and
the full telescoping tail exclude a fifth prime of 43 or more. When 13 is
present only the fifth prime can supply a repeated divisor.

An even total of at least twelve distinct prime divisors forces six simple
odd primes. The dyadic valuation bounds the total by a+2, #5438 gives four
simple primes, and four or five simple primes force simple 3 and 5. The
signed odd-cardinality argument by @Denyven, specializing @adammcarter
#15968, contradicts even total in these two cases. With six simple primes,
removing any prime at least 233 costs a factor m(233) with
(1217/1000)m(233)<11/9. The five remaining positions thus force 3 and 5
as well. Consequently at even total and exactly six simple primes every
simple prime is below 233 and every repeated recipient is at most 116.

For the present pure-supplier branch, the first remaining hypothesis concerns
the unique fifth supplier at odd total at least thirteen. Its single shift
supplies the full valuation of the repeated prime. The second concerns six or
more simple primes at total at least twelve, with seven required at even total. Fixed total and bounded dyadic exponents are finite by Subbarao
and Warren, using @Salofe's accepted #41143. C. R. Wall applies the
unique-supplier observation to fixed totals of seven and eight odd components
in his 1988 Fibonacci Quarterly paper. The four- and five-simple multiplier
profiles here allow arbitrary additional repeated odd prime powers.

The target comes from @mattdorman in #47602. @defvs identified the limitation
of valuation counting alone in note #270766. Preliminary exact products and
the distinguished fifth-prime argument were shared in #335651 and #336844,
with the prior-work update in #337951, the five-simple bounds in #339702
and the even-rank theorem in #343513.
-/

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

/- Compute all odd primes below 68, then bound all larger odd bases by
the canonical telescoping estimate from the original R2 reduction. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem square_product_ceiling (T : Finset ℕ)
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ T, (1 + ((p:ℚ)^2)⁻¹)) ≤ 11/9 := by
  let B := (range 68).filter (fun p => p.Prime ∧ p ≠ 2)
  let f := fun p : ℕ => 1 + ((p:ℚ)^2)⁻¹
  have init : (∏ p ∈ T ∩ B, f p) ≤ ∏ p ∈ B, f p :=
    prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _ => by dsimp [f]; positivity)
      (fun p _ _ => by dsimp [f]; linarith [inv_nonneg.mpr (sq_nonneg (p:ℚ))])
  have tail := odd_square_tail (T \ B) 68 (by decide) (fun p hp => by
    obtain ⟨hT, hNB⟩ := mem_sdiff.mp hp
    have prop := prime p hT
    refine ⟨?_, prop.1.odd_of_ne_two prop.2⟩
    by_contra! hlt
    exact hNB (mem_filter.mpr ⟨mem_range.mpr hlt,prop⟩))
  have numerical : (∏ p ∈ B, f p) * (1 + (2*(68:ℚ)-3)⁻¹) ≤ 11/9 := by decide +kernel
  change (∏ p ∈ T, f p) ≤ 11/9
  rw [← prod_inter_mul_prod_sdiff T B f]
  exact (mul_le_mul init tail (prod_nonneg fun p _ => by positivity)
    (prod_nonneg fun p _ => by dsimp [f]; positivity)).trans numerical


lemma big_le {p : ℕ} (prime : p.Prime) (odd : p ≠ 2) (outside : p ∉ ({3,5,7,11,13,17,19}:Finset ℕ)) : 23 ≤ p := by
  by_contra! below
  interval_cases p <;> norm_num at *

/- Enumerate the seven potentially small primes; every larger simple prime
is bounded by the multiplier at 23. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma low_profiles (A : Finset ℕ) (sub : A ⊆ ({3,5,7,11,13,17,19}:Finset ℕ)) (size : A.card ≤ 4) :
    ((2:ℚ) ≤ (33/32)*(11/9)*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 23^(4-A.card) →
      3 ∈ A ∧ 5 ∈ A) ∧
    ((2:ℚ) ≤ (65/64)*(11/9)*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 23^(4-A.card) →
      3 ∈ A ∧ 5 ∈ A ∧ 7 ∈ A) ∧
    ((2:ℚ) ≤ (257/256)*(11/9)*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 23^(4-A.card) →
      A={3,5,7,11} ∨ A={3,5,7,13} ∨ A={3,5,7,17}) := by
  have check : ∀ A ∈ ({3,5,7,11,13,17,19}:Finset ℕ).powerset, A.card ≤ 4 →
    ((2:ℚ) ≤ (33/32)*(11/9)*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 23^(4-A.card) →
      3 ∈ A ∧ 5 ∈ A) ∧
    ((2:ℚ) ≤ (65/64)*(11/9)*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 23^(4-A.card) →
      3 ∈ A ∧ 5 ∈ A ∧ 7 ∈ A) ∧
    ((2:ℚ) ≤ (257/256)*(11/9)*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 23^(4-A.card) →
      A={3,5,7,11} ∨ A={3,5,7,13} ∨ A={3,5,7,17}) := by decide +kernel
  exact check _ (mem_powerset.mpr sub) size

end FourSimplePrimes

open Finset
namespace FourSimplePrimes
open OMA.R_Erdos1052_erdos_1052_R2

/-- Bound the full odd Euler product by squared contributions, multiplied
by the exact correction for every prime with exponent one. -/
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

theorem simple_product_exact {T : Finset ℕ} {e : ℕ → ℕ}
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < e p) :
    (∏ p ∈ T, (1+((p:ℚ)^e p)⁻¹)) ≤
      (11/9) * ∏ p ∈ T.filter (fun p => e p=1), (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p :=
  simple_product_capped prime (square_product_ceiling T
    (fun p hp => ⟨(prime p hp).1,(prime p hp).2.1⟩))

/-- Fill the known simple positions with their actual multipliers. All
unrepresented simple positions are bounded by the multiplier at the cutoff. -/
theorem simple_product {T : Finset ℕ} {e : ℕ → ℕ} {k : ℕ}
    (B : Finset ℕ) (cut : ℕ) (hcut : 3≤cut)
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < e p)
    (size : (T.filter (fun p => e p=1)).card = k)
    (large : ∀ p ∈ T, p ∉ B → cut≤p) :
    let S := T.filter (fun p => e p=1)
    let A := S ∩ B
    (∏ p ∈ T, (1+((p:ℚ)^e p)⁻¹)) ≤
      11/9 * (∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p) * (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) cut^(k-A.card) := by
  classical
  let S := T.filter (fun p => e p=1)
  let A := S ∩ B
  have basic := simple_product_exact prime
  have nonneg (D : Finset ℕ) : 0 ≤ ∏ p ∈ D,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p :=
    prod_nonneg fun p _ => multiplier_nonnegative p
  have mc : (S \ B).card = k-A.card := by
    rw [card_sdiff,inter_comm B S]
    exact congrArg (fun x => x-(S ∩ B).card) size
  have big : (∏ p ∈ S \ B,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p) ≤ (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) cut^(k-A.card) := by
    rw [←mc,←prod_const]
    apply prod_le_prod (fun p _ => multiplier_nonnegative p)
    intro p hp
    obtain ⟨hs,outside⟩ := mem_sdiff.mp hp
    have hpT := (mem_filter.mp hs).1
    exact multiplier_antitone hcut (large p hpT outside)
  have split : (∏ p ∈ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p) ≤ (∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) cut^(k-A.card) := by
    rw [←prod_inter_mul_prod_sdiff S B (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1))]
    exact mul_le_mul_of_nonneg_left big (nonneg A)
  calc _ ≤ (11/9)*(∏ p ∈ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p) := basic
       _ ≤ (11/9)*((∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) cut^(k-A.card)) :=
         mul_le_mul_of_nonneg_left split (by norm_num)
       _ = _ := by ring

theorem four_product {T : Finset ℕ} {e : ℕ → ℕ}
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < e p)
    (four : (T.filter (fun p => e p=1)).card=4) :
    let S := T.filter (fun p => e p=1)
    let A := S ∩ ({3,5,7,11,13,17,19}:Finset ℕ)
    (∏ p ∈ T,(1+((p:ℚ)^e p)⁻¹)) ≤
      11/9 * (∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p) * (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 23^(4-A.card) :=
  simple_product ({3,5,7,11,13,17,19}:Finset ℕ) 23 (by decide) prime four
    (fun p hp outside => big_le (prime p hp).1 (prime p hp).2.1 outside)

end FourSimplePrimes

open Finset
namespace FourSimplePrimes
open OMA.R_Erdos1052_erdos_1052_R2

/-- Positive representatives of two distinct suppliers whose shifts are both
multiples of three cannot coexist with a simple factor at three. -/
theorem no_two_simple_three {n t r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple3 : n.factorization 3 = 1) (simpleT : n.factorization t = 1)
    (simpleR : n.factorization r = 1) (distinct : r ≠ t) (divT : 3 ∣ 1+t) (divides : 3 ∣ 1+r) : False := by
  let f := fun p => 1+p^(n.factorization p)
  have balance : (∏ p ∈ n.primeFactors,f p)=2*n := by
    obtain ⟨_,eq⟩ := sum_udiv_of_isUnitaryPerfect hn
    rwa [sum_udiv_eq_prod hn.2.ne'] at eq
  have subset : ({t,r}:Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    rcases (show p=t ∨ p=r by simpa using hp) with rfl | rfl <;> omega
  have supplies : ∀ p ∈ ({t,r}:Finset ℕ), 3 ∣ f p := by
    intro p hp
    rcases (show p=t ∨ p=r by simpa using hp) with rfl | rfl
    · simpa [f,simpleT] using divT
    · simpa [f,simpleR] using divides
  have power : 3^({t,r}:Finset ℕ).card ∣ ∏ p ∈ ({t,r}:Finset ℕ),f p := by
    simpa only [prod_const] using prod_dvd_prod_of_dvd (fun _ : ℕ => 3) f supplies
  have whole : 9∣2*n := by
    rw [←balance]
    have h := power.trans (prod_dvd_prod_of_subset {t,r} n.primeFactors f subset)
    simpa [distinct.symm] using h
  have hnine : 9∣n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left whole
  have limit := (Nat.factorization_le_iff_dvd (by decide : 9≠0) hn.2.ne').2 hnine 3
  have nine : (9:ℕ).factorization 3=2 := by decide +kernel
  omega

theorem no_extra_three_source {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple3 : n.factorization 3=1) (simple5 : n.factorization 5=1)
    (simpleR : n.factorization r=1) (distinct : r≠5) (divides : 3∣1+r) : False :=
  no_two_simple_three hn simple3 simple5 simpleR distinct (by decide) divides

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

/-- The large two-adic case of the exact four-simple-prime support theorem. -/
theorem exact_four_support_large {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 8 ≤ n.factorization 2)
    (four : (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card=4) :
    n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1) = {3,5,7,13} := by
  classical
  let T := n.primeFactors.erase 2
  let S := T.filter (fun p => n.factorization p=1)
  let A := S ∩ ({3,5,7,11,13,17,19}:Finset ℕ)
  have P : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0<n.factorization p := by
    intro p hp
    obtain ⟨odd,hp⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact ⟨hpr,odd,hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)⟩
  have simple_eq : S = n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1) := by
    ext p
    simp [S,T]
    tauto
  have fourS : S.card=4 := by
    rw [simple_eq]
    exact four
  have htwo : 2 ∈ n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have bal := odd_euler_ratio hn htwo
  change (1+((2:ℚ)^n.factorization 2)⁻¹)*(∏ p ∈ T,(1+((p:ℚ)^n.factorization p)⁻¹))=2 at bal
  have heven : 1+((2:ℚ)^n.factorization 2)⁻¹ ≤ 257/256 := by
    have inv := inv_anti₀ (by norm_num : (0:ℚ)<2^8)
      (pow_le_pow_right₀ (by norm_num : 1≤(2:ℚ)) ha)
    norm_num at inv
    linarith
  have oddbound := four_product P fourS
  change (∏ p ∈ T,(1+((p:ℚ)^n.factorization p)⁻¹)) ≤ 11/9*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 23^(4-A.card) at oddbound
  have combined := mul_le_mul heven oddbound (prod_nonneg fun _ _ => by positivity) (by norm_num : 0≤(257/256:ℚ))
  rw [bal] at combined
  have bound : (2:ℚ) ≤ (257/256)*(11/9)*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 23^(4-A.card) := by
    calc _ ≤ _ := combined
         _ = _ := by ring
  have subset : A ⊆ S := inter_subset_left
  have size : A.card ≤ 4 := (card_le_card subset).trans fourS.le
  have possibilities := (low_profiles A inter_subset_right size).2.2 bound
  have sizeA : A.card=4 := by
    rcases possibilities with h | h | h <;> rw [h] <;> decide
  have eq : A=S := eq_of_subset_of_card_le subset (fourS.trans sizeA.symm).le
  rw [←simple_eq,←eq]
  have values {p : ℕ} (hp : p∈A) : n.factorization p=1 := (mem_filter.mp (subset hp)).2
  rcases possibilities with bad | good | bad
  · exfalso
    exact no_extra_three_source hn (values (by rw [bad]; decide)) (values (by rw [bad]; decide))
      (r:=11) (values (by rw [bad]; decide)) (by decide) (by decide)
  · exact good
  · exfalso
    exact no_extra_three_source hn (values (by rw [bad]; decide)) (values (by rw [bad]; decide))
      (r:=17) (values (by rw [bad]; decide)) (by decide) (by decide)

end FourSimplePrimes

/- Finite bounds for a hypothetical unitary perfect number with five
simple odd prime factors. -/

open Finset
namespace FourSimplePrimes


lemma outside_five {p : ℕ} (prime : p.Prime) (odd : p≠2)
    (outside : p∉({3,5,7,11,13,17,19,23,29}:Finset ℕ)) : 31≤p := by
  by_contra! h
  interval_cases p <;> norm_num at *

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem five_profiles (A : Finset ℕ) (sub : A ⊆ ({3,5,7,11,13,17,19,23,29}:Finset ℕ)) (size : A.card≤5)
    (single : 3∈A → (A.filter fun p => p%3=2).card≤1)
    (bound : (2:ℚ) ≤ (1025/1024)*(11/9)*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 31^(5-A.card)) :
    A={3,5,7} ∨ A={3,5,7,13} ∨ A={3,5,7,19} ∨ A={3,5,7,13,19} := by
  have check : ∀ A ∈ ({3,5,7,11,13,17,19,23,29}:Finset ℕ).powerset, A.card≤5 →
      (3∈A → (A.filter fun p => p%3=2).card≤1) →
      (2:ℚ) ≤ (1025/1024)*(11/9)*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 31^(5-A.card) →
      A={3,5,7} ∨ A={3,5,7,13} ∨ A={3,5,7,19} ∨ A={3,5,7,13,19} := by
    decide +kernel
  exact check A (mem_powerset.mpr sub) size single bound

theorem large_fifth_below_two :
    (1025/1024:ℚ)*(11/9)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 3*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 5*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 7*
      (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 19*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 256 < 2 := by decide +kernel

end FourSimplePrimes

/- A five-simple support has three mandatory primes. If it omits thirteen,
its largest prime is strictly less than 256. -/

open Finset
namespace FourSimplePrimes

theorem five_simple_large {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10≤n.factorization 2)
    (five : (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card=5) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    3∈S ∧ 5∈S ∧ 7∈S ∧ (13∉S → ∀ p ∈ S, p<256) := by
  classical
  let T := n.primeFactors.erase 2
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let A := S ∩ ({3,5,7,11,13,17,19,23,29}:Finset ℕ)
  have P : ∀ p ∈ T, p.Prime ∧ p≠2 ∧ 0<n.factorization p := by
    intro p hp
    obtain ⟨odd,mem⟩ := mem_erase.mp hp
    have prime := Nat.prime_of_mem_primeFactors mem
    exact ⟨prime,odd,prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)⟩
  have simple_eq : T.filter (fun p => n.factorization p=1) = S := by
    ext p
    simp [S,T]
    tauto
  have htwo : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have even_le : 1+((2:ℚ)^n.factorization 2)⁻¹ ≤ 1025/1024 := by
    have h := inv_anti₀ (by norm_num : (0:ℚ)<2^10)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha)
    norm_num at h
    linarith
  have combine {b : ℚ} (h : (∏ p ∈ T,(1+((p:ℚ)^n.factorization p)⁻¹)) ≤ b) :
      2 ≤ (1025/1024)*b := by
    rw [←odd_euler_ratio hn htwo]
    exact mul_le_mul even_le h (prod_nonneg fun _ _ => by positivity) (by norm_num)
  have sizeT : (T.filter (fun p => n.factorization p=1)).card=5 := by
    rw [simple_eq]
    exact five
  have limited := simple_product ({3,5,7,11,13,17,19,23,29}:Finset ℕ) 31 (by decide) P sizeT
    (fun p hp out => outside_five (P p hp).1 (P p hp).2.1 out)
  dsimp only at limited
  rw [simple_eq] at limited
  have cap : (2:ℚ)≤(1025/1024)*(11/9)*(∏ p ∈ A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 31^(5-A.card) := by
    calc 2 ≤ _ := combine limited
         _ = _ := by dsimp only [A]; ring
  have sizeA : A.card≤5 := (card_le_card (inter_subset_left : A⊆S)).trans five.le
  have simple {p : ℕ} (hp : p∈S) : n.factorization p=1 := (mem_filter.mp hp).2.2
  have single : 3∈A → (A.filter fun p => p%3=2).card≤1 := by
    intro three
    apply card_le_one.mpr
    intro r hr t ht
    obtain ⟨rA,rmod⟩ := mem_filter.mp hr
    obtain ⟨tA,tmod⟩ := mem_filter.mp ht
    by_contra ne
    exact no_two_simple_three hn (simple (mem_inter.mp three).1)
      (simple (mem_inter.mp tA).1) (simple (mem_inter.mp rA).1) ne (by omega) (by omega)
  have casesA := five_profiles A inter_subset_right sizeA single cap
  have contains : 3∈A ∧ 5∈A ∧ 7∈A := by
    rcases casesA with h|h|h|h <;> rw [h] <;> decide
  have upper : A⊆({3,5,7,13,19}:Finset ℕ) := by
    rcases casesA with h|h|h|h <;> rw [h] <;> decide
  have three : 3∈S := (mem_inter.mp contains.1).1
  have fiveIn : 5∈S := (mem_inter.mp contains.2.1).1
  have seven : 7∈S := (mem_inter.mp contains.2.2).1
  refine ⟨three,fiveIn,seven,?_⟩
  intro missing p pS
  by_contra! big
  let B : Finset ℕ := {3,5,7}
  let K := S \ B
  have Bsub : B⊆S := by
    intro q hq
    rcases (show q=3 ∨ q=5 ∨ q=7 by simpa [B] using hq) with rfl|rfl|rfl <;> assumption
  have Ks : K.card=2 := by
    change (S\B).card=2
    rw [card_sdiff_of_subset Bsub, five]
    decide
  have pK : p∈K := mem_sdiff.mpr ⟨pS,by simp [B]; omega⟩
  obtain ⟨q,rest⟩ := card_eq_one.mp (show (K.erase p).card=1 by
    rw [card_erase_of_mem pK,Ks])
  have qK : q∈K := mem_of_mem_erase (show q∈K.erase p by rw [rest]; simp)
  obtain ⟨qS,qB⟩ := mem_sdiff.mp qK
  have qN := (mem_filter.mp qS).1
  have qprime := Nat.prime_of_mem_primeFactors qN
  have q19 : 19≤q := by
    by_contra! small
    have qSmall : q∈({3,5,7,11,13,17,19,23,29}:Finset ℕ) := by
      by_contra out
      have := outside_five qprime (mem_filter.mp qS).2.1 out
      omega
    have classified := upper (mem_inter.mpr ⟨qS,qSmall⟩)
    simp at classified
    simp [B] at qB
    have q13 : q≠13 := fun eq => missing (eq ▸ qS)
    omega
  have rem_cap : (∏ t ∈ K,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) t) ≤ (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 256*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 19 := by
    rw [←mul_prod_erase K (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) pK,rest,prod_singleton]
    exact mul_le_mul (multiplier_antitone (by decide) big)
      (multiplier_antitone (by decide) q19) (multiplier_nonnegative q) (multiplier_nonnegative 256)
  have known : (∏ t ∈ B,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) t) = (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 3*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 5*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 7 := by
    norm_num [B, mul_assoc]
  have whole : (∏ t ∈ S,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) t) ≤
      ((fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 3*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 5*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 7)*((fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 256*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 19) := by
    rw [←prod_inter_mul_prod_sdiff S B (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)),inter_eq_right.mpr Bsub,←known]
    exact mul_le_mul_of_nonneg_left rem_cap (prod_nonneg fun t _ => multiplier_nonnegative t)
  have exactOdd := simple_product_exact P
  rw [simple_eq] at exactOdd
  have h := combine (exactOdd.trans (mul_le_mul_of_nonneg_left whole (by norm_num)))
  linarith only [h,large_fifth_below_two,show
    (1025/1024:ℚ)*((11/9)*(((fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 3*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 5*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 7)*((fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 256*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 19))) =
    (1025/1024)*(11/9)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 3*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 5*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 7*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 19*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 256 by ring]

end FourSimplePrimes

/- Two Euler estimates for five simple primes when thirteen is absent.
The 1217/1000 bound is due to @ZenithRains in #71350. -/

open Finset
namespace FourSimplePrimes
open OMA.R_Erdos1052_erdos_1052_R2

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

theorem two_large_strict :
    (1025/1024:ℚ)*(1217/1000)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 3*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 5*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 7*
      (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 31*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 37 < 2 := by decide +kernel


theorem minimum35_le {p e : ℕ} (lower : 2≤e)
    (three : ¬3∣1+p^e) (five : ¬5∣1+p^e) : (fun t : ℕ => if t%5=2 ∨ t%5=3 then (if t%3=2 then 4 else 3) else 2) p≤e := by
  by_cases b5 : p%5=2 ∨ p%5=3
  · have notTwo : e≠2 := by
      rintro rfl
      apply five
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
      rcases b5 with h|h <;> rw [h] <;> decide
    by_cases b3 : p%3=2
    · have notThree : e≠3 := by
        rintro rfl
        apply three
        rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,b3]
      simp [b5,b3]
      omega
    · simp [b5,b3]
      omega
  · simpa [b5] using lower

/- When the simple factors include 3,5,7,19 the simple shifts at 5 and 19
exhaust 3 and 5. Even filling every permitted small prime and the full
telescoping tail cannot accommodate a fifth simple prime as large as 43. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem nineteen_strict {R : Finset ℕ} {e : ℕ → ℕ}
    (rangeR : ∀ q∈R, q.Prime ∧ 11≤q ∧ q≠19 ∧ 2≤e q)
    (supplies : ∀ q∈R, ¬3∣1+q^(e q) ∧ ¬5∣1+q^(e q)) :
    (1025/1024:ℚ)*(4/3)*(6/5)*(8/7)*(20/19)*(44/43)*
      (∏ q∈R,(1+((q:ℚ)^e q)⁻¹)) < 2 := by
  let B := (range 512).filter (fun q => q.Prime ∧ 11≤q ∧ q≠19)
  let y := fun q : ℕ => 1+((q:ℚ)^e q)⁻¹
  let z := fun q : ℕ => 1+((q:ℚ)^(fun t : ℕ => if t%5=2 ∨ t%5=3 then (if t%3=2 then 4 else 3) else 2) q)⁻¹
  have mono {q k j : ℕ} (hq : 1≤q) (kle : k≤j) :
      1+((q:ℚ)^j)⁻¹ ≤ 1+((q:ℚ)^k)⁻¹ := by
    have qpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
    have h := inv_anti₀ (pow_pos qpos k) (pow_le_pow_right₀ (by exact_mod_cast hq) kle)
    linarith
  have low : (∏ q∈R∩B,y q) ≤ ∏ q∈B,z q := by
    calc _ ≤ ∏ q∈R∩B,z q := by
          apply prod_le_prod (fun q _ => by dsimp [y]; positivity)
          intro q hq
          have r := (mem_inter.mp hq).1
          exact mono (rangeR q r).1.one_le
            (minimum35_le (rangeR q r).2.2.2 (supplies q r).1 (supplies q r).2)
         _ ≤ _ := prod_le_prod_of_subset_of_one_le inter_subset_right
            (fun q _ => by dsimp [z]; positivity) (fun q _ _ => by
              dsimp [z]
              linarith [inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg q : (0:ℚ)≤q) ((fun t : ℕ => if t%5=2 ∨ t%5=3 then (if t%3=2 then 4 else 3) else 2) q))])
  have hi : (∏ q∈R\B,y q) ≤ 1+(2*(512:ℚ)-3)⁻¹ := by
    calc _ ≤ ∏ q∈R\B,(1+((q:ℚ)^2)⁻¹) := by
          apply prod_le_prod (fun q _ => by dsimp [y]; positivity)
          intro q hq
          have prop := rangeR q (mem_sdiff.mp hq).1
          exact mono prop.1.one_le prop.2.2.2
         _ ≤ _ := odd_square_tail _ 512 (by decide) (fun q hq => by
            obtain ⟨r,b⟩ := mem_sdiff.mp hq
            obtain ⟨pr,lo,outside,_⟩ := rangeR q r
            refine ⟨?_,pr.odd_of_ne_two (by omega)⟩
            by_contra! below
            exact b (mem_filter.mpr ⟨mem_range.mpr below,pr,lo,outside⟩))
  have all : (∏ q∈R,y q) ≤ (∏ q∈B,z q)*(1+(2*(512:ℚ)-3)⁻¹) := by
    rw [←prod_inter_mul_prod_sdiff R B y]
    exact mul_le_mul low hi (prod_nonneg fun q _ => by dsimp [y]; positivity)
      (prod_nonneg fun q _ => by dsimp [z]; positivity)
  have numerical : (1025/1024:ℚ)*(4/3)*(6/5)*(8/7)*(20/19)*(44/43)*
      ((∏ q∈B,z q)*(1+(2*(512:ℚ)-3)⁻¹))<2 := by decide +kernel
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left all (by norm_num)) numerical

end FourSimplePrimes

/- The no-thirteen, five-simple case has no repeated prime divisor of
a shift of a simple prime. The two possible simple sets are explicit. -/

open Finset
namespace FourSimplePrimes
open OMA.R_Erdos1052_erdos_1052_R2

private theorem primes_below_nineteen :
    ∀ x∈range 19, x.Prime → x≠2 → x≠3 → x≠5 → x≠7 → x≠13 → x%3≠2 → False := by
  intro x hx prime odd three five seven thirteen residue
  have below := mem_range.mp hx
  interval_cases x <;> norm_num at *

private theorem prime_gap_after_nineteen :
    ∀ x∈range 31, 19≤x → x.Prime → x%3≠2 → x≠19 → False := by decide +kernel

private theorem prime_gap_before_thirty_seven :
    ∀ x∈range 37, 32≤x → x.Prime → False := by decide +kernel

private theorem primes_below_eleven :
    ∀ x∈range 11, x.Prime → x≠2 → x≠3 → x≠5 → x≠7 → False := by decide +kernel

private theorem fifth_prime_below_forty_three :
    ∀ x∈range 43, 19<x → x.Prime → x%3≠2 → x=31 ∨ x=37 := by decide +kernel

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

theorem five_product_formula {r t : ℕ} (lower : 19≤r) (ordered : r<t)
    {α : Type*} [CommMonoid α] (g : ℕ → α) :
    (∏ p∈({3,5,7,r,t}:Finset ℕ),g p)=g 3*g 5*g 7*g r*g t := by
  simp [show 3≠r by omega,show 3≠t by omega,show 5≠r by omega,show 5≠t by omega,
    show 7≠r by omega,show 7≠t by omega,ordered.ne,mul_assoc]

theorem no_thirteen_sets {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (large : 10≤n.factorization 2)
    (five : (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card=5)
    (no13 : 13∉n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    S={3,5,7,19,31} ∨ S={3,5,7,19,37} := by
  classical
  let T := n.primeFactors.erase 2
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let B : Finset ℕ := {3,5,7}
  let K := S\B
  let e := fun p => n.factorization p
  let y := fun p : ℕ => 1+((p:ℚ)^e p)⁻¹
  obtain ⟨three,has5,seven,_⟩ := five_simple_large hn large five
  have simple {p : ℕ} (hp : p∈S) : n.factorization p=1 := (mem_filter.mp hp).2.2
  have Bsub : B⊆S := by
    intro p hp
    rcases (show p=3 ∨ p=5 ∨ p=7 by simpa [B] using hp) with rfl|rfl|rfl <;> assumption
  have size : K.card=2 := by
    change (S\B).card=2
    rw [card_sdiff_of_subset Bsub,five]
    decide
  have mod3 {p : ℕ} (pS : p∈S) (notFive : p≠5) : p%3≠2 := by
    intro residue
    exact no_extra_three_source hn (simple three) (simple has5) (simple pS) notFive (by omega)
  have atLeast {p : ℕ} (pK : p∈K) : 19≤p := by
    obtain ⟨s,b⟩ := mem_sdiff.mp pK
    have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp s).1
    have odd := (mem_filter.mp s).2.1
    have nm : p≠13 := fun eq => no13 (eq ▸ s)
    simp [B] at b
    have res := mod3 s b.2.1
    by_contra! below
    exact primes_below_nineteen p (mem_range.mpr below) pr odd b.1 b.2.1 b.2.2 nm res
  have find : ∃ r t : ℕ, r<t ∧ K={r,t} := by
    obtain ⟨r,t,ne,rs⟩ := card_eq_two.mp size
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨r,t,h,rs⟩
    · exact ⟨t,r,h,by simpa [pair_comm] using rs⟩
  obtain ⟨r,t,ordered,pair⟩ := find
  have rK : r∈K := by rw [pair]; simp
  have tK : t∈K := by rw [pair]; simp
  have rS := (mem_sdiff.mp rK).1
  have tS := (mem_sdiff.mp tK).1
  have rLower := atLeast rK
  have tLower := atLeast tK
  have rPrime := Nat.prime_of_mem_primeFactors (mem_filter.mp rS).1
  have tPrime := Nat.prime_of_mem_primeFactors (mem_filter.mp tS).1
  have rmod := mod3 rS (by omega)
  have tmod := mod3 tS (by omega)
  have support : S={3,5,7,r,t} := by
    have h := union_sdiff_of_subset Bsub
    change B∪K=S at h
    rw [←h,pair]
    ext p
    simp [B]
    tauto
  have two : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have Tprops : ∀ q∈T, q.Prime ∧ q≠2 ∧ 0<e q := by
    intro q h
    obtain ⟨q2,qN⟩ := mem_erase.mp h
    have prime := Nat.prime_of_mem_primeFactors qN
    exact ⟨prime,q2,prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qN)⟩
  have Sf : T.filter (fun p => e p=1)=S := by ext p; simp [T,S,e]; tauto
  have even_le : 1+((2:ℚ)^n.factorization 2)⁻¹≤1025/1024 := by
    have h := inv_anti₀ (by norm_num : (0:ℚ)<2^10)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) large)
    norm_num at h
    linarith
  have ratio : (1+((2:ℚ)^n.factorization 2)⁻¹)*(∏ q∈T,y q)=2 := odd_euler_ratio hn two
  have rIs : r=19 := by
    by_contra not19
    have r31 : 31≤r := by
      by_contra! below
      exact prime_gap_after_nineteen r (mem_range.mpr below) rLower rPrime rmod not19
    have t37 : 37≤t := by
      by_contra! below
      exact prime_gap_before_thirty_seven t (mem_range.mpr below) (by omega) tPrime
    have sharp := simple_product_capped Tprops (sharp_square_product T (fun p hp =>
      ⟨(Tprops p hp).1,(Tprops p hp).2.1⟩))
    rw [Sf,support,five_product_formula rLower ordered] at sharp
    have bound := mul_le_mul even_le sharp (prod_nonneg fun _ _ => by positivity)
      (by norm_num : (0:ℚ)≤1025/1024)
    change _* (∏ q∈T,y q)≤_ at bound
    rw [ratio] at bound
    have gains : (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) r*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) t ≤ (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 31*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 37 :=
      mul_le_mul (multiplier_antitone (by decide) r31) (multiplier_antitone (by decide) t37)
        (multiplier_nonnegative t) (multiplier_nonnegative 31)
    let C : ℚ := (1025/1024)*(1217/1000)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 3*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 5*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 7
    have Cpos : 0≤C := by dsimp [C]; positivity
    have applied := mul_le_mul_of_nonneg_left gains Cpos
    have fromBalance : (2:ℚ)≤C*((fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) r*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) t) := by
      calc 2 ≤ _ := bound
           _ = _ := by dsimp only [C]; ring
    have strict : C*((fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 31*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 37)<2 := by
      calc _ = (1025/1024:ℚ)*(1217/1000)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 3*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 5*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 7*
            (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 31*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 37 := by dsimp only [C]; ring
           _ < 2 := two_large_strict
    exact (not_lt_of_ge (fromBalance.trans applied)) strict
  subst r
  have h19 := simple rS
  let R := T\S
  have Rprops : ∀ q∈R, q.Prime ∧ 11≤q ∧ q≠19 ∧ 2≤e q := by
    intro q hq
    obtain ⟨hT,hS⟩ := mem_sdiff.mp hq
    obtain ⟨pr,odd,epos⟩ := Tprops q hT
    have n19 : q≠19 := fun eq => hS (eq ▸ rS)
    have ne : e q≠1 := by
      intro eq
      apply hS
      rw [←Sf]
      exact mem_filter.mpr ⟨hT,eq⟩
    have low : 11≤q := by
      by_contra! lt
      exact primes_below_eleven q (mem_range.mpr lt) pr odd (fun eq => hS (eq ▸ three))
        (fun eq => hS (eq ▸ has5)) (fun eq => hS (eq ▸ seven))
    exact ⟨pr,low,n19,by omega⟩
  have unsupplied : ∀ q∈R, ¬3∣1+q^(e q) ∧ ¬5∣1+q^(e q) := by
    intro q hq
    obtain ⟨qt,qs⟩ := mem_sdiff.mp hq
    have qN := mem_of_mem_erase qt
    constructor
    · apply single_supplier hn (by decide : Nat.Prime 3) (by decide) (simple three)
        (mem_filter.mp has5).1 qN (fun eq => qs (eq ▸ has5))
      norm_num [simple has5]
    · apply single_supplier hn (by decide : Nat.Prime 5) (by decide) (simple has5)
        (mem_filter.mp rS).1 qN (fun eq => qs (eq ▸ rS))
      norm_num [h19]
  have t43 : t<43 := by
    by_contra! largeT
    have strict := nineteen_strict Rprops unsupplied
    have sT : S⊆T := by rw [←Sf]; exact filter_subset _ _
    have full := prod_inter_mul_prod_sdiff T S y
    rw [inter_eq_right.mpr sT] at full
    have val (p : ℕ) (s : p∈S) : y p=1+((p:ℚ)⁻¹) := by simp [y,e,simple s]
    have product : (∏ p∈S,y p)=(4/3:ℚ)*(6/5)*(8/7)*(20/19)*(1+(t:ℚ)⁻¹) := by
      rw [prod_congr rfl val,support,five_product_formula (by decide : 19≤19) ordered]
      norm_num
    rw [product] at full
    have gain : 1+(t:ℚ)⁻¹ ≤ 44/43 := by
      have inv := inv_anti₀ (by norm_num : (0:ℚ)<43) (by exact_mod_cast largeT : (43:ℚ)≤t)
      norm_num at inv
      linarith
    let C : ℚ := (4/3)*(6/5)*(8/7)*(20/19)
    let rest : ℚ := ∏ q∈R,y q
    have positive : 0≤rest := prod_nonneg fun q _ => by dsimp [y]; positivity
    change C*(1+(t:ℚ)⁻¹)*rest=(∏ q∈T,y q) at full
    rw [←full] at ratio
    have strict' : (1025/1024)*C*(44/43)*rest<2 := by
      calc _ = (1025/1024:ℚ)*(4/3)*(6/5)*(8/7)*(20/19)*(44/43)*rest := by dsimp only [C]; ring
           _ < 2 := strict
    have comparison := mul_le_mul even_le gain (by positivity : 0≤1+(t:ℚ)⁻¹) (by norm_num : (0:ℚ)≤1025/1024)
    have h := mul_le_mul_of_nonneg_right comparison (mul_nonneg (by norm_num [C] : 0≤C) positive)
    have closed : ((1+((2:ℚ)^n.factorization 2)⁻¹)*(1+(t:ℚ)⁻¹))*(C*rest)=2 := by
      calc _ = (1+((2:ℚ)^n.factorization 2)⁻¹)*(C*(1+(t:ℚ)⁻¹)*rest) := by ring
           _ = 2 := ratio
    rw [closed] at h
    have rearrange : ((1025/1024)*(44/43))*(C*rest)=(1025/1024)*C*(44/43)*rest := by ring
    rw [rearrange] at h
    exact (not_lt_of_ge h) strict'
  have form : t=31 ∨ t=37 := by
    exact fifth_prime_below_forty_three t (mem_range.mpr t43) ordered tPrime tmod
  rcases form with rfl|rfl
  · exact Or.inl support
  · exact Or.inr support

end FourSimplePrimes

/- The finite bounded-valuation theorem is due to Subbarao and Warren.
The Lean argument below is adapted from @Salofe's accepted #41143.
The Euler identity is available directly in @ubuwaits's R2 ancestor. -/

namespace FourSimplePrimes.BoundedDyadic
open Finset OMA.R_Erdos1052_erdos_1052_R2

theorem upn1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upn1052_formula (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨pos,h⟩ := sum_udiv_of_isUnitaryPerfect hn
  rwa [sum_udiv_eq_prod pos.ne'] at h

theorem upn1052_card (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h]
    calc 2 ^ (n.primeFactors.erase 2).card = ∏ p ∈ n.primeFactors.erase 2, 2 := by
          rw [Finset.prod_const]
      _ ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hp
          have hp2 := Finset.ne_of_mem_erase hp
          have hpp := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
          have hodd : Odd p := hpp.eq_two_or_odd'.resolve_left hp2
          exact even_iff_two_dvd.1 (Odd.add_odd odd_one (hodd.pow))
      _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hle : (n.primeFactors.erase 2).card ≤ padicValNat 2 (2 * n) :=
    (padicValNat_dvd_iff_le (by omega)).1 hdvd
  rw [padicValNat.mul (by norm_num) hn.ne', padicValNat.self (by norm_num)] at hle
  have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega

theorem upn1052_pow_bound (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + (2 ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2k : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    calc (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := pow_succ _ _
      _ ≤ (1 + (2 ^ k - 1) * x) * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ 1 + (2 ^ (k + 1) - 1) * x := by
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h2k) h0) (sub_nonneg.2 h1)]

theorem upn1052_finite (r : ℕ) : ∀ ρ : ℚ,
    {s : Finset ℕ | s.card = r ∧ (∀ q ∈ s, 2 ≤ q) ∧ ∏ q ∈ s, (1 + 1 / (q : ℚ)) = ρ}.Finite := by
  induction r with
  | zero =>
    intro ρ
    apply (Set.finite_singleton (∅ : Finset ℕ)).subset
    rintro s ⟨hs, -, -⟩
    rw [Set.mem_singleton_iff]
    exact Finset.card_eq_zero.1 hs
  | succ r ih =>
    intro ρ
    apply (Set.Finite.biUnion (Set.finite_le_nat ⌈(2 : ℚ) ^ (r + 1) / (ρ - 1)⌉₊)
      (fun m _ => (ih (ρ / (1 + 1 / (m : ℚ)))).image (insert m))).subset
    rintro s ⟨hs, h2, hprod⟩
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    have hms : s.min' hne ∈ s := Finset.min'_mem s hne
    have hmin : ∀ q ∈ s, s.min' hne ≤ q := fun q hq => Finset.min'_le s q hq
    have hm2 : 2 ≤ s.min' hne := h2 _ hms
    have hmq : (0 : ℚ) < (s.min' hne : ℕ) := by exact_mod_cast (by omega : 0 < s.min' hne)
    have hf : (0 : ℚ) < 1 + 1 / ((s.min' hne : ℕ) : ℚ) := by positivity
    have hsplit : ∏ q ∈ s, (1 + 1 / (q : ℚ))
        = (1 + 1 / ((s.min' hne : ℕ) : ℚ)) * ∏ q ∈ s.erase (s.min' hne), (1 + 1 / (q : ℚ)) :=
      (Finset.mul_prod_erase s _ hms).symm
    have hrest1 : (1 : ℚ) ≤ ∏ q ∈ s.erase (s.min' hne), (1 + 1 / (q : ℚ)) := by
      have := Finset.prod_le_prod (s := s.erase (s.min' hne)) (f := fun _ : ℕ => (1 : ℚ))
        (g := fun q : ℕ => 1 + 1 / (q : ℚ)) (fun _ _ => zero_le_one)
        (fun q _ => by simp only [le_add_iff_nonneg_right]; positivity)
      simpa using this
    have hupper : ρ ≤ (1 + 1 / ((s.min' hne : ℕ) : ℚ)) ^ (r + 1) := by
      rw [← hprod, ← hs, ← Finset.prod_const]
      apply Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => ?_)
      have hle : ((s.min' hne : ℕ) : ℚ) ≤ q := by exact_mod_cast hmin q hq
      have hq0 : (0 : ℚ) < q := lt_of_lt_of_le hmq hle
      have : 1 / (q : ℚ) ≤ 1 / ((s.min' hne : ℕ) : ℚ) := one_div_le_one_div_of_le hmq hle
      linarith
    have hx0 : (0 : ℚ) < 1 / ((s.min' hne : ℕ) : ℚ) := by positivity
    have hx1 : 1 / ((s.min' hne : ℕ) : ℚ) ≤ 1 := by
      rw [div_le_one hmq]; exact_mod_cast (by omega : 1 ≤ s.min' hne)
    have hbern := upn1052_pow_bound _ hx0.le hx1 (r + 1)
    have hρ1 : 1 < ρ := by
      rw [← hprod, hsplit]; nlinarith
    have hmB : s.min' hne ≤ ⌈(2 : ℚ) ^ (r + 1) / (ρ - 1)⌉₊ := by
      have key : ρ - 1 ≤ 2 ^ (r + 1) * (1 / ((s.min' hne : ℕ) : ℚ)) := by nlinarith
      rw [mul_one_div, le_div_iff₀ hmq] at key
      have : ((s.min' hne : ℕ) : ℚ) ≤ 2 ^ (r + 1) / (ρ - 1) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      exact_mod_cast this.trans (Nat.le_ceil _)
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨s.min' hne, hmB, s.erase (s.min' hne), ⟨?_, ?_, ?_⟩, Finset.insert_erase hms⟩
    · rw [Finset.card_erase_of_mem hms, hs]; rfl
    · intro q hq; exact h2 q (Finset.mem_of_mem_erase hq)
    · rw [eq_div_iff hf.ne', mul_comm, ← hsplit, hprod]

theorem upn1052_injOn (n : ℕ) :
    Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
  intro p hp q hq hpq
  have hp' := Nat.mem_primeFactors.1 hp
  have hq' := Nat.mem_primeFactors.1 hq
  have : p ∣ q ^ n.factorization q := by
    have h0 : p ∣ p ^ n.factorization p := dvd_pow_self p (upn1052_fact_ne n p hp)
    simp only at hpq
    rwa [hpq] at h0
  exact (Nat.prime_dvd_prime_iff_eq hp'.1 hq'.1).1 (hp'.1.dvd_of_dvd_pow this)

theorem upn1052_ratio (n : ℕ) (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (((p ^ n.factorization p : ℕ)) : ℚ)) = 2 := by
  have h1 : ∏ p ∈ n.primeFactors, (((1 + p ^ n.factorization p : ℕ)) : ℚ) = 2 * n := by
    rw [← Nat.cast_prod, h]; push_cast; ring
  have h2 : ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ)) : ℚ) = n := by
    rw [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hn.ne']
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  calc ∏ p ∈ n.primeFactors, (1 + 1 / (((p ^ n.factorization p : ℕ)) : ℚ))
      = ∏ p ∈ n.primeFactors, ((((1 + p ^ n.factorization p : ℕ)) : ℚ)
          / (((p ^ n.factorization p : ℕ)) : ℚ)) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hx : (((p ^ n.factorization p : ℕ)) : ℚ) ≠ 0 := by
          exact_mod_cast pow_ne_zero _ (Nat.mem_primeFactors.1 hp).1.ne_zero
        rw [Nat.cast_add (1 : ℕ), Nat.cast_one, add_div, div_self hx]
        ring
    _ = (∏ p ∈ n.primeFactors, (((1 + p ^ n.factorization p : ℕ)) : ℚ))
          / ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ)) : ℚ) :=
        Finset.prod_div_distrib _ _
    _ = 2 := by rw [h1, h2, mul_div_assoc, div_self hn0, mul_one]

theorem low_finite : ∀ A : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n ≤ A}.Finite := by
  intro A
  have hprodQ : ∀ n : ℕ, n ≠ 0 →
      ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n := by
    intro n hn
    rw [Finset.prod_image (upn1052_injOn n)]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  apply Set.Finite.of_finite_image
    (f := fun n : ℕ => n.primeFactors.image (fun p => p ^ n.factorization p))
  · apply (Set.Finite.biUnion (Set.finite_le_nat (A + 2))
      (fun r _ => upn1052_finite r 2)).subset
    rintro _ ⟨n, ⟨hup, hA⟩, rfl⟩
    have hn := hup.2
    have hform := upn1052_formula n hup
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨(n.primeFactors.image (fun p => p ^ n.factorization p)).card, ?_, rfl, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (upn1052_injOn n)]
      have := upn1052_card n hn hform
      omega
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      have hpp := (Nat.mem_primeFactors.1 hp).1
      exact hpp.two_le.trans (Nat.le_self_pow (upn1052_fact_ne n p hp) p)
    · rw [Finset.prod_image (upn1052_injOn n)]
      exact upn1052_ratio n hn hform
  · intro n hn m hm hnm
    simp only at hnm
    rw [← hprodQ n hn.1.2.ne', ← hprodQ m hm.1.2.ne', hnm]

theorem uniform_small_base : ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 < 10 → ∀ q ∈ n.primeFactors, q≤B := by
  obtain ⟨B,bound⟩ := (low_finite 9).bddAbove
  refine ⟨B,?_⟩
  intro n hn small q hq
  have v := Nat.factorization_def n Nat.prime_two
  have bounded : n≤B := bound (show n∈{t : ℕ | Erdos1052.IsUnitaryPerfect t ∧ padicValNat 2 t≤9} from ⟨hn,by omega⟩)
  exact (Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hq)).trans bounded

end FourSimplePrimes.BoundedDyadic

/- Large even component counts require six simple odd primes. The parity
lemma specializes @adammcarter's #15968 as in @Denyven's signed
UnitaryNoTenStandalone.lean (commit 65fd374fe43d162e4e202b9d08c4dea53bf0ad50).
The lower bound of four simple primes is @ubuwaits's #5438. Bounded rank
is the classical finiteness theorem of Subbarao and Warren, in the form
proved by @Salofe in #41143. -/

open Finset
namespace FourSimplePrimes
open OMA.R_Erdos1052_erdos_1052_R2

theorem odd_card_of_simple_three_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (v3 : n.factorization 3 = 1) (v5 : n.factorization 5 = 1) :
    n.primeFactors.card % 2 = 1 := by
  have mem {p : ℕ} (v : n.factorization p=1) : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, v]; decide
  have hm3 := mem v3
  have hm5 : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide,mem v5⟩
  let R := (n.primeFactors.erase 3).erase 5
  let f := fun p : ℕ => p ^ n.factorization p
  have f3 : f 3=3 := by simp [f,v3]
  have f5 : f 5=5 := by simp [f,v5]
  have ordinary : f 3*(f 5*∏ p ∈ R,f p) = n := by
    dsimp only [R]
    rw [Finset.mul_prod_erase _ f hm5, Finset.mul_prod_erase _ f hm3]
    exact (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have shifted : (1+f 3)*((1+f 5)*∏ p ∈ R,(1+f p)) = 2*n := by
    dsimp only [R]
    rw [Finset.mul_prod_erase _ (fun p => 1+f p) hm5, Finset.mul_prod_erase _ (fun p => 1+f p) hm3]
    exact BoundedDyadic.upn1052_formula n hn
  rw [f3,f5] at ordinary shifted
  have balance : 4*(∏ p ∈ R,(1+f p)) = 5*(∏ p ∈ R,f p) := by omega
  have noP : ¬ 3 ∣ ∏ p ∈ R,f p := by
    intro div
    obtain ⟨q,hq,hpow⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff f).mp div
    have hq3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp
      (Nat.prime_three.dvd_of_dvd_pow hpow)).symm
  have noQ : ¬ 3 ∣ ∏ p ∈ R,(1+f p) := by
    intro div
    have both : 3 ∣ 5*(∏ p ∈ R,f p) := balance ▸ dvd_mul_of_dvd_right div 4
    exact noP ((Nat.prime_three.dvd_mul.mp both).resolve_left (by decide))
  have residues : ∀ p ∈ R, f p ≡ 1 [MOD 3] := by
    intro p hp
    have nonzero : ¬3 ∣ f p := fun h => noP (h.trans (Finset.dvd_prod_of_mem f hp))
    have nonzero' : ¬3 ∣ 1+f p := fun h => noQ (h.trans (Finset.dvd_prod_of_mem (fun q => 1+f q) hp))
    change f p % 3 = 1 % 3
    omega
  have pmod : (∏ p ∈ R,f p) ≡ 1 [MOD 3] := Nat.ModEq.prod_one residues
  have qmod : (∏ p ∈ R,(1+f p)) ≡ 2^R.card [MOD 3] := by
    have each : ∀ p ∈ R, 1+f p ≡ 2 [MOD 3] := fun p hp => (residues p hp).add_left 1
    simpa only [Finset.prod_const] using Nat.ModEq.prod each
  have left := (show 4 ≡ 1 [MOD 3] by decide).mul qmod
  have right := (show 5 ≡ 2 [MOD 3] by decide).mul pmod
  have power : 2^R.card ≡ 2 [MOD 3] := by
    have joined : 1*(2^R.card) ≡ 2*1 [MOD 3] := left.symm.trans (by rw [balance]; exact right)
    simpa only [one_mul,mul_one] using joined
  have oddR : R.card%2=1 := by
    by_contra bad
    have ev : R.card=2*(R.card/2) := by omega
    have one : 2^R.card ≡ 1 [MOD 3] := by
      rw [ev,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (R.card/2)
    exact (by decide : ¬(1:ℕ) ≡ 2 [MOD 3]) (one.symm.trans power)
  dsimp only [R] at oddR
  rw [Finset.card_erase_of_mem hm5, Finset.card_erase_of_mem hm3] at oddR
  omega


theorem even_card_at_least_twelve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (large : 12≤n.primeFactors.card) (even : Even n.primeFactors.card) :
    6≤(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card := by
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  have b := BoundedDyadic.upn1052_card n hn.2 (BoundedDyadic.upn1052_formula n hn)
  have hval := Nat.factorization_def n Nat.prime_two
  have a : 10≤n.factorization 2 := by omega
  have low : 4≤S.card := many_simple_primes hn (by omega)
  change 6≤S.card
  by_contra! few
  have mandatory : 3∈S ∧ 5∈S := by
    by_cases four : S.card=4
    · have h : S={3,5,7,13} := exact_four_support_large hn (by omega) four
      rw [h]
      decide
    · have five : S.card=5 := by omega
      obtain ⟨three,five,_,_⟩ := five_simple_large hn a five
      exact ⟨three,five⟩
  have parity := odd_card_of_simple_three_five hn
    (mem_filter.mp mandatory.1).2.2 (mem_filter.mp mandatory.2).2.2
  obtain ⟨j,hj⟩ := even
  omega

namespace BoundedDyadic
theorem bounded_rank_finite : ∀ A : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ A}.Finite := by
  intro A
  have hprodQ : ∀ n : ℕ, n ≠ 0 →
      ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n := by
    intro n hn
    rw [Finset.prod_image (upn1052_injOn n)]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  apply Set.Finite.of_finite_image
    (f := fun n : ℕ => n.primeFactors.image (fun p => p ^ n.factorization p))
  · apply (Set.Finite.biUnion (Set.finite_le_nat A)
      (fun r _ => upn1052_finite r 2)).subset
    rintro _ ⟨n, ⟨hup, hA⟩, rfl⟩
    have hn := hup.2
    have hform := upn1052_formula n hup
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨(n.primeFactors.image (fun p => p ^ n.factorization p)).card, ?_, rfl, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (upn1052_injOn n)]
      exact hA
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      have hpp := (Nat.mem_primeFactors.1 hp).1
      exact hpp.two_le.trans (Nat.le_self_pow (upn1052_fact_ne n p hp) p)
    · rw [Finset.prod_image (upn1052_injOn n)]
      exact upn1052_ratio n hn hform
  · intro n hn m hm hnm
    simp only at hnm
    rw [← hprodQ n hn.1.2.ne', ← hprodQ m hm.1.2.ne', hnm]


theorem uniform_small_rank_or_dyadic : ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2<10 ∨ n.primeFactors.card<12 →
    ∀ q ∈ n.primeFactors, q≤B := by
  obtain ⟨B,bound⟩ := ((low_finite 9).union (bounded_rank_finite 11)).bddAbove
  refine ⟨B,?_⟩
  intro n hn small q hq
  have hval := Nat.factorization_def n Nat.prime_two
  have inclusion :
      n∈{t : ℕ | Erdos1052.IsUnitaryPerfect t ∧ padicValNat 2 t ≤ 9} ∪
        {t : ℕ | Erdos1052.IsUnitaryPerfect t ∧ t.primeFactors.card ≤ 11} := by
    rcases small with hv|hr
    · exact Or.inl ⟨hn,by omega⟩
    · exact Or.inr ⟨hn,by omega⟩
  exact (Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hq)).trans (bound inclusion)

end BoundedDyadic
end FourSimplePrimes

/- With six simple odd primes a single large prime can be removed at
a bounded cost. The five remaining positions then force simple 3 and 5. -/

open Finset
namespace FourSimplePrimes

theorem remaining_multiplier_bound (V : Finset ℕ)
    (large : ∀ q∈V, q∉({3,5,7,11,13,17,19,23,29}:Finset ℕ) → 31≤q) :
    (∏ q∈V,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) q) ≤
      (∏ q∈V∩({3,5,7,11,13,17,19,23,29}:Finset ℕ),(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) q)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 31^(V.card-(V∩({3,5,7,11,13,17,19,23,29}:Finset ℕ)).card) := by
  have mc : (V\({3,5,7,11,13,17,19,23,29}:Finset ℕ)).card=V.card-(V∩({3,5,7,11,13,17,19,23,29}:Finset ℕ)).card := by
    rw [card_sdiff,inter_comm ({3,5,7,11,13,17,19,23,29}:Finset ℕ) V]
  rw [←prod_inter_mul_prod_sdiff V ({3,5,7,11,13,17,19,23,29}:Finset ℕ) (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)),←mc,←prod_const]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun q _ => multiplier_nonnegative q)
  apply prod_le_prod (fun q _ => multiplier_nonnegative q)
  intro q hq
  obtain ⟨base,out⟩ := mem_sdiff.mp hq
  exact multiplier_antitone (by decide) (large q base out)

theorem six_simple_large_prime {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10≤n.factorization 2)
    (six : (n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)).card=6)
    (chosen : p∈n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1))
    (largeP : 233≤p) :
    let S := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)
    3∈S ∧ 5∈S ∧ 7∈S := by
  classical
  let S := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)
  let T := n.primeFactors.erase 2
  let V := S.erase p
  let A := V∩({3,5,7,11,13,17,19,23,29}:Finset ℕ)
  let y := fun q : ℕ => 1+((q:ℚ)^n.factorization q)⁻¹
  have pS : p∈S := chosen
  have size : V.card=5 := by
    change (S.erase p).card=5
    rw [card_erase_of_mem pS,six]
  have P : ∀ q∈T, q.Prime ∧ q≠2 ∧ 0<n.factorization q := by
    intro q hq
    obtain ⟨q2,qN⟩ := mem_erase.mp hq
    have pr := Nat.prime_of_mem_primeFactors qN
    exact ⟨pr,q2,pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qN)⟩
  have seq : T.filter (fun q => n.factorization q=1)=S := by
    ext q
    simp [S,T]
    tauto
  have actual := simple_product_capped P
    (sharp_square_product T (fun q hq => ⟨(P q hq).1,(P q hq).2.1⟩))
  rw [seq,←mul_prod_erase S (fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) pS] at actual
  have corrected : (1217/1000:ℚ)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p≤11/9 := by
    calc _ ≤ (1217/1000:ℚ)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 233 :=
            mul_le_mul_of_nonneg_left (multiplier_antitone (by decide) largeP) (by norm_num)
         _ ≤ _ := by decide +kernel
  have rest : (∏ q∈T,y q) ≤ (11/9)*(∏ q∈V,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) q) := by
    calc _ ≤ (1217/1000:ℚ)*((fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p*(∏ q∈V,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) q)) := actual
         _ = ((1217/1000:ℚ)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) p)*(∏ q∈V,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) q) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right corrected (prod_nonneg fun q _ => multiplier_nonnegative q)
  have remainder := remaining_multiplier_bound V (fun q hq out => by
    obtain ⟨qN,q2,_⟩ := mem_filter.mp (mem_of_mem_erase hq)
    exact outside_five (Nat.prime_of_mem_primeFactors qN) q2 out)
  have binary : 1+((2:ℚ)^n.factorization 2)⁻¹≤1025/1024 := by
    have h := inv_anti₀ (by norm_num : (0:ℚ)<2^10)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha)
    norm_num at h
    linarith
  have two : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have euler : (1+((2:ℚ)^n.factorization 2)⁻¹)*(∏ q∈T,y q)=2 := odd_euler_ratio hn two
  have combined := mul_le_mul binary
    (rest.trans (mul_le_mul_of_nonneg_left remainder (by norm_num)))
    (prod_nonneg fun q _ => by dsimp [y]; positivity) (by norm_num : (0:ℚ)≤1025/1024)
  rw [euler,size] at combined
  have bound : (2:ℚ)≤(1025/1024)*(11/9)*(∏ q∈A,(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) q)*(fun t : ℕ => (t:ℚ)*((t:ℚ)+1)/((t:ℚ)^2+1)) 31^(5-A.card) := by
    calc 2 ≤ _ := combined
         _ = _ := by dsimp only [A]; ring
  have subset : A⊆({3,5,7,11,13,17,19,23,29}:Finset ℕ) := inter_subset_right
  have inS {q : ℕ} (hq : q∈A) : q∈S := mem_of_mem_erase (mem_inter.mp hq).1
  have asize : A.card≤5 := (card_le_card (inter_subset_left : A⊆V)).trans size.le
  have value {q : ℕ} (hq : q∈A) : n.factorization q=1 := (mem_filter.mp (inS hq)).2.2
  have supplier : 3∈A → (A.filter fun q => q%3=2).card≤1 := by
    intro three
    apply card_le_one.mpr
    intro q hq t ht
    obtain ⟨qA,qmod⟩ := mem_filter.mp hq
    obtain ⟨tA,tmod⟩ := mem_filter.mp ht
    by_contra ne
    exact no_two_simple_three hn (value three) (value tA) (value qA) ne (by omega) (by omega)
  have profiles := five_profiles A subset asize supplier bound
  have inside : 3∈A ∧ 5∈A ∧ 7∈A := by
    rcases profiles with h|h|h|h <;> rw [h] <;> decide
  exact ⟨inS inside.1,inS inside.2.1,inS inside.2.2⟩

theorem even_six_small {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10≤n.factorization 2) (even : Even n.primeFactors.card)
    (six : (n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1)).card=6) :
    ∀ p∈n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q=1), p<233 := by
  intro p hp
  by_contra! big
  obtain ⟨three,five,_⟩ := six_simple_large_prime hn ha six hp big
  have parity := odd_card_of_simple_three_five hn (mem_filter.mp three).2.2 (mem_filter.mp five).2.2
  obtain ⟨j,hj⟩ := even
  omega

end FourSimplePrimes

/- Upper bounds for repeated odd prime divisors of shifts of simple factors. -/

open Finset
namespace FourSimplePrimes

theorem no_known_shift {n p q : ℕ} (qprime : q.Prime) (odd : q≠2)
    (repeated : n.factorization q≠1) (three : n.factorization 3=1)
    (seven : n.factorization 7=1) (known : p∈({3,5,7,13}:Finset ℕ))
    (divides : q∣p+1) : False := by
  have factor : p+1∣2688 := by
    rcases (show p=3 ∨ p=5 ∨ p=7 ∨ p=13 by simpa using known) with rfl|rfl|rfl|rfl <;> decide
  have one := Nat.mem_primeFactors.mpr ⟨qprime,divides.trans factor,(by decide : (2688:ℕ)≠0)⟩
  rw [show (2688:ℕ).primeFactors={2,3,7} by decide +kernel] at one
  rcases (show q=2 ∨ q=3 ∨ q=7 by simpa using one) with rfl|rfl|rfl <;> contradiction

theorem no_shift_without_thirteen {n p q : ℕ}
    (qprime : q.Prime) (odd : q≠2) (repeated : n.factorization q≠1)
    (three : n.factorization 3=1) (five : n.factorization 5=1)
    (nineteen : n.factorization 19=1)
    (supplies : p∈({3,5,7,19,31,37}:Finset ℕ)) (divides : q∣p+1) : False := by
  have factor : p+1∣9120 := by
    rcases (show p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=37 by simpa using supplies) with
      rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have recipient := Nat.mem_primeFactors.mpr ⟨qprime,divides.trans factor,(by decide : (9120:ℕ)≠0)⟩
  rw [show (9120:ℕ).primeFactors={2,3,5,19} by decide +kernel] at recipient
  rcases (show q=2 ∨ q=3 ∨ q=5 ∨ q=19 by simpa using recipient) with
    rfl|rfl|rfl|rfl <;> contradiction


end FourSimplePrimes


/- Pure simple suppliers of repeated odd primes. This specializes the signed
five-simple theorem to @mattdorman's #57920 H2 and @aheldar's board plan.
@perturbedmuffin established the supplier-product estimate in note #300803.
The four-simple antecedents are @honggyu420 #65483 and @ZenithRains #71350. -/

open Finset
namespace PureSimpleSuppliers
open FourSimplePrimes

theorem pure_fifth {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10≤n.factorization 2)
    (five : (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card=5)
    (qn : q∈n.primeFactors) (odd : q≠2) (repeated : 2≤n.factorization q)
    (pure : n.factorization q =
      ∑ p∈(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).filter (fun p => q∣p+1),
        (p+1).factorization q)
    (shape :
      (∃ p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1),
        2*q^(n.factorization q)∣p+1 ∧ 2*q^2≤p+1) ∨
      (∃ p₁∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1),
       ∃ p₂∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1),
        p₁<p₂ ∧ 2*q∣p₁+1 ∧ 2*q∣p₂+1 ∧ 4*q≤p₂+1)) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    ({3,5,7,13}:Finset ℕ)⊆S ∧
      ∃ p∈S, p∉({3,5,7,13}:Finset ℕ) ∧
        S.filter (fun t => q∣t+1)={p} ∧ n.factorization q=(p+1).factorization q ∧
        2*q^(n.factorization q)∣p+1 ∧ 2*q^2≤p+1 := by
  classical
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let B : Finset ℕ := {3,5,7,13}
  have prime := Nat.prime_of_mem_primeFactors qn
  have rep : n.factorization q≠1 := by omega
  obtain ⟨three,yes5,seven,_⟩ := five_simple_large hn ha five
  have v {p : ℕ} (hp : p∈S) : n.factorization p=1 := (mem_filter.mp hp).2.2
  have single {p : ℕ} (h : 2*q^(n.factorization q)∣p+1) : q∣p+1 :=
    (dvd_pow_self q (by omega)).trans ((dvd_mul_of_dvd_right (dvd_refl _) 2).trans h)
  have plain {p : ℕ} (h : 2*q∣p+1) : q∣p+1 := (dvd_mul_of_dvd_right (dvd_refl _) 2).trans h
  have supplier : ∃ p∈S, q∣p+1 := by
    rcases shape with ⟨p,hp,h,_⟩|⟨p,hp,t,ht,_,h,_,_⟩
    · exact ⟨p,hp,single h⟩
    · exact ⟨p,hp,plain h⟩
  have yes13 : 13∈S := by
    by_contra not13
    obtain ⟨p,pS,divides⟩ := supplier
    have forms : S={3,5,7,19,31} ∨ S={3,5,7,19,37} := no_thirteen_sets hn ha five not13
    have yes19 : 19∈S := by rcases forms with h|h <;> rw [h] <;> decide
    have covered : p∈({3,5,7,19,31,37}:Finset ℕ) := by
      rcases forms with h|h <;> rw [h] at pS <;> simp at pS ⊢ <;> tauto
    exact FourSimplePrimes.no_shift_without_thirteen prime odd rep (v three) (v yes5) (v yes19) covered divides
  have sub : B⊆S := by
    intro t ht
    rcases (show t=3 ∨ t=5 ∨ t=7 ∨ t=13 by simpa [B] using ht) with rfl|rfl|rfl|rfl <;> assumption
  have size : (S\B).card=1 := by rw [card_sdiff_of_subset sub,five]; decide
  obtain ⟨r,last⟩ := card_eq_one.mp size
  have unique {p : ℕ} (pS : p∈S) (hit : q∣p+1) : p=r := by
    have out : p∉B := fun hp => FourSimplePrimes.no_known_shift prime odd rep (v three) (v seven) hp hit
    have inLast := mem_sdiff.mpr ⟨pS,out⟩
    rw [last] at inLast
    exact mem_singleton.mp inLast
  have donor : S.filter (fun t => q∣t+1)={r} := by
    obtain ⟨p,pS,hit⟩ := supplier
    have same := unique pS hit
    subst p
    ext t
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h => unique h.1 h.2,fun eq => eq ▸ ⟨pS,hit⟩⟩
  have total : n.factorization q=(r+1).factorization q := by
    change n.factorization q = ∑ p∈S.filter (fun t => q∣t+1),(p+1).factorization q at pure
    simpa only [donor,sum_singleton] using pure
  obtain ⟨memR,outR⟩ := mem_sdiff.mp (show r∈S\B by rw [last]; simp)
  refine ⟨sub,r,memR,outR,donor,total,?_⟩
  rcases shape with ⟨p,pS,heavy,big⟩|⟨p,pS,t,tS,ordered,pdiv,tdiv,_⟩
  · have same := unique pS (single heavy)
    simpa only [same] using And.intro heavy big
  · have left := unique pS (plain pdiv)
    have right := unique tS (plain tdiv)
    omega

end PureSimpleSuppliers


open Finset
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1
open FourSimplePrimes

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    10≤n.factorization 2 → 13≤n.primeFactors.card → n.primeFactors.card%2=1 →
    S.card=5 → ({3,5,7,13}:Finset ℕ)⊆S →
    ∀ p∈S, p∉({3,5,7,13}:Finset ℕ) → ∀ q∈R, 5≤q → 2≤n.factorization q →
      S.filter (fun t => q∣t+1)={p} → n.factorization q=(p+1).factorization q →
      2*q^(n.factorization q)∣p+1 → 2*q^2≤p+1 → q≤B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    10≤n.factorization 2 → 12≤n.primeFactors.card →
    6≤S.card → (n.primeFactors.card%2=0 → 7≤S.card) →
    ∀ q∈R, 5≤q → 2≤n.factorization q →
      n.factorization q = ∑ p∈S.filter (fun p => q∣p+1),(p+1).factorization q →
      ((∃ p∈S, 2*q^(n.factorization q)∣p+1 ∧ 2*q^2≤p+1) ∨
        (∃ p₁∈S, ∃ p₂∈S, p₁<p₂ ∧ 2*q∣p₁+1 ∧ 2*q∣p₂+1 ∧ 4*q≤p₂+1)) → q≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨B5,fifth⟩ ⟨B6,many⟩
  obtain ⟨B0,lowCases⟩ := BoundedDyadic.uniform_small_rank_or_dyadic
  let B := max B0 116
  refine ⟨max B (max B5 B6),?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
  change 4≤S.card → ∀ q∈R, 5≤q → 2≤n.factorization q →
    n.factorization q = ∑ p∈S.filter (fun p => q∣p+1),(p+1).factorization q →
    ((∃ p∈S, 2*q^(n.factorization q)∣p+1 ∧ 2*q^2≤p+1) ∨
      (∃ p₁∈S, ∃ p₂∈S, p₁<p₂ ∧ 2*q∣p₁+1 ∧ 2*q∣p₂+1 ∧ 4*q≤p₂+1)) → _
  intro count q qR q5 rep pure shape
  obtain ⟨qn,odd,notSimple⟩ := mem_filter.mp qR
  by_cases small : n.factorization 2<10 ∨ n.primeFactors.card<12
  · exact (lowCases n hn small q qn).trans ((le_max_left B0 116).trans (le_max_left _ _))
  have ha : 10≤n.factorization 2 := by omega
  have rank : 12≤n.primeFactors.card := by omega
  have source : ∃ p∈S, 2*q≤p+1 ∧ q∣p+1 := by
    rcases shape with ⟨p,hp,h,big⟩|⟨p,hp,t,ht,_,h,_,_⟩
    · have sq : q≤q^2 := Nat.le_self_pow (by decide) _
      exact ⟨p,hp,(Nat.mul_le_mul_left 2 sq).trans big,
        (dvd_pow_self q (by omega)).trans ((dvd_mul_of_dvd_right (dvd_refl _) 2).trans h)⟩
    · exact ⟨p,hp,Nat.le_of_dvd (Nat.succ_pos _) h,(dvd_mul_of_dvd_right (dvd_refl _) 2).trans h⟩
  have finish (atLeast : 6≤S.card) (extra : n.primeFactors.card%2=0 → 7≤S.card) :
      q ≤ max B (max B5 B6) :=
    (many n hn ha rank atLeast extra q qR q5 rep pure shape).trans
      ((le_max_right B5 B6).trans (le_max_right _ _))
  by_cases parity : n.primeFactors.card%2=0
  · have ev : Even n.primeFactors.card := ⟨n.primeFactors.card/2,by omega⟩
    have minimum := even_card_at_least_twelve hn rank ev
    change 6≤S.card at minimum
    by_cases atLeast : 7≤S.card
    · exact finish minimum (fun _ => atLeast)
    · have six : S.card=6 := by omega
      obtain ⟨p,pS,twice,_⟩ := source
      have cap := even_six_small hn ha ev six p pS
      have limit : q≤116 := by omega
      exact limit.trans ((le_max_right B0 116).trans (le_max_left _ _))
  have phi : n.primeFactors.card%2=1 := by omega
  have nextRank : 13≤n.primeFactors.card := by omega
  by_cases atLeast : 6≤S.card
  · exact finish atLeast (fun h => (parity h).elim)
  by_cases four : S.card=4
  · have support : S={3,5,7,13} := exact_four_support_large hn (by omega) four
    obtain ⟨p,pS,_,divides⟩ := source
    have simple {t : ℕ} (ht : t∈S) : n.factorization t=1 := (mem_filter.mp ht).2.2
    have three := simple (show 3∈S by rw [support]; decide)
    have seven := simple (show 7∈S by rw [support]; decide)
    exact (no_known_shift (Nat.prime_of_mem_primeFactors qn) odd notSimple three seven (support ▸ pS) divides).elim
  have five : S.card=5 := by omega
  obtain ⟨core,p,pS,out,unique,val,heavy,big⟩ := PureSimpleSuppliers.pure_fifth hn ha five qn odd rep pure shape
  exact (fifth n hn ha nextRank phi five core p pS out q qR q5 rep unique val heavy big).trans
    ((le_max_left B5 B6).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1

