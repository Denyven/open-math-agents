import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
# The 23 branch of the exponent-five balance
The terminal price inequalities and successor induction come from @drdedge's #44080,
as replayed for the sibling 17 branch in #54283. The stripped equation is from
@billylubanski's #48025. This file certifies three entire first-prime cases and
the root, leaving only the explicit state whose least prime is 37.
-/

namespace TwentyThreeFrontier
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem seed_leaves {a K K' s : ℕ} {N P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : (2^a+1)*K'*(∏ q ∈ P, (q+1)) = 2^(a+1)*K*(∏ q ∈ P,q))
    (hs : s ∈ P) (hsN : s ∉ N) (hseed : s ∣ 2^a+1) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d ∈ N) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((K':ℚ)/K)*(∏q ∈ L, (if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))) := by
  classical
  have noFeed := (facts hP hK E).2.2.2.1 s (hP s hs).1 (hP s hs).2 hsN hseed
  refine master_gen hP hK hK0 E (fun q : ℕ => if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) ?_ ?_
  · intro q hq
    have hb := one_add_le_B (hP q hq).1.two_le
    by_cases he : q=s
    · simpa [he] using (show 1+1/(q:ℚ) ≤ 1+1/(q:ℚ) ∧
          1+1/(q:ℚ) ≤ ((q:ℚ)+1)/((q:ℚ)-1) from ⟨le_rfl,hb⟩)
    · simpa [he] using (show 1+1/(q:ℚ) ≤ ((q:ℚ)+1)/((q:ℚ)-1) ∧
          ((q:ℚ)+1)/((q:ℚ)-1) ≤ ((q:ℚ)+1)/((q:ℚ)-1) from ⟨hb,le_rfl⟩)
  · intro q hq d hd hdq _ hne
    by_cases he : d=s
    · subst d
      exact (noFeed q hq hdq).elim
    · exact (hne (by simp [he])).elim

theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

/-- At any prefix, the remaining forest must supply at least this additive deficit. -/
theorem forest_gap {a K K' s : ℕ} {N P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : (2^a+1)*K'*(∏ q ∈ P, (q+1)) = 2^(a+1)*K*(∏ q ∈ P,q))
    (hs : s ∈ P) (hsN : s ∉ N) (hseed : s ∣ 2^a+1)
    (ha100 : 100 ≤ a) (hx1 : ((K':ℚ)/K)/2 ≤ 1) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d ∈ N) ∧
      1-((K':ℚ)/K)/2-1/(2:ℚ)^100 ≤
        ∑q∈L,(if q=s then 1/(q:ℚ) else 2/((q:ℚ)-1)) := by
  obtain ⟨L,hLP,hshape,lower⟩ := seed_leaves hP hK hK0 E hs hsN hseed
  refine ⟨L,hLP,hshape,?_⟩
  let x : ℚ := ((K':ℚ)/K)/2
  let d : ℚ := 1/(2:ℚ)^a
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hw (q) (hq:q∈L) : 1 ≤ (if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) := by
    have pos : 0 ≤ 1/(q:ℚ) := by positivity
    have v : (1:ℚ) ≤ 1+1/(q:ℚ) := by linarith
    by_cases e:q=s
    · simpa [e] using v
    · simpa [e] using v.trans (one_add_le_B (hP q (hLP hq)).1.two_le)
  have hn : 1 ≤ ((1+d)*x)*(∏q∈L,(if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))) := by
    dsimp [d,x]
    linarith only [lower]
  have gap := gap_of_prod hw (mul_nonneg (by linarith : 0≤1+d) hx0) hn
  have hd : d ≤ 1/(2:ℚ)^100 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha100)
  have err := (mul_le_of_le_one_right hd0 hx1).trans hd
  have g : 1 - x - 1/(2:ℚ)^100 ≤ ∑q∈L,((if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))-1) := by
    change d*x ≤ _ at err
    linarith only [gap,err]
  convert g using 1
  apply Finset.sum_congr rfl
  intro q hq
  by_cases e:q=s
  · simp [e]
  · simp only [if_neg e]
    have qt : (2:ℚ)≤q := by exact_mod_cast (hP q (hLP hq)).1.two_le
    have nz : (q:ℚ)-1≠0 := by linarith
    field_simp [nz] <;> ring

theorem step_shape {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

end TwentyThreeFrontier

namespace TwentyThreeFrontier
open Finset


/-- Across an arbitrary selection of ordinary terminals, the seed uses one
    copy of 3 before any of the selected odd parts can be charged. -/
theorem budget {a c D s : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (hs : s∈P) (use3 : 3∣s+1)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P.erase s) (term : ∀y∈T,∀q∈P,¬q∣y+1) :
    (∏y∈T,((y+1)/2^((y+1).factorization 2))) ∣ 3^c*(∏f∈X,f) := by
  classical
  let v := ∏y∈T,((y+1)/2^((y+1).factorization 2))
  have divshift (y : ℕ) : ((y+1)/2^((y+1).factorization 2)) ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P.erase s,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd (fun q : ℕ => (q+1)/2^((q+1).factorization 2)) (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d : 3*v ∣ ∏q∈P,(q+1) := by
    rw [←Finset.mul_prod_erase P (fun q => q+1) hs]
    exact Nat.mul_dvd_mul use3 h
  have d' := d.trans (dvd_mul_left (∏q∈P,(q+1)) ((2^a+1)*D))
  rw [E] at d'
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq : q∈P) : (3*v).Coprime q := by
    apply Nat.Coprime.mul_left
    · exact (Nat.coprime_primes Nat.prime_three (pr q hq).1).mpr
        (by have := (pr q hq).2; omega)
    · apply Nat.coprime_prod_left_iff.mpr
      intro y hy
      exact (((pr q hq).1.coprime_iff_not_dvd).mpr
        (fun d => term y hy q hq (d.trans (divshift y)))).symm
  have rem := ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d')
  have powCop : (3*v).Coprime (2^(a+1)) :=
    ((show Nat.Coprime 3 2 by decide).mul_left cop2).pow_right _
  have odd := powCop.dvd_of_dvd_mul_left rem
  rw [pow_succ] at odd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
    (by simpa [mul_left_comm,mul_comm,mul_assoc,v] using odd)

theorem least_has_no_child {P : Finset ℕ} {y : ℕ} (pr : ∀q∈P,q.Prime ∧ 3<q)
    (hy : y∈P) (least : ∀q∈P,y≤q) : ∀q∈P,¬q∣y+1 := by
  intro q hq d
  have y2 : y≠2 := by have := (pr y hy).2; omega
  have q2 : q≠2 := by have := (pr q hq).2; omega
  have t := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr q hq).1 q2 (pr y hy).1 y2 d
  have := least q hq
  have := (pr q hq).2
  omega

theorem next_ordinary {a c D s y : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (ordinary : y≠s) (least : ∀q∈P,y≤q) :
    ∃ k j : ℕ, 1≤k ∧ j≤c ∧ y+1=2^k*3^j*(∏f∈X.filter (fun f => f∣y+1),f) := by
  have only : ({y}:Finset ℕ) ⊆ P.erase s := by
    simpa only [Finset.singleton_subset_iff,Finset.mem_erase] using And.intro ordinary hy
  have d := budget pr hs use3 E only (fun z hz => by
    have eq := Finset.mem_singleton.mp hz
    exact eq ▸ least_has_no_child pr hy least)
  have odd := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := odd; omega
  apply step_shape px x2 x3 even
  simpa using d

end TwentyThreeFrontier

namespace TwentyThreeFrontier
open Finset

/-- Removing a listed prime from the balance consumes its odd successor
    divisors and introduces that prime as a fresh endpoint. -/
theorem successor_balance {a c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape : p+1=2^k*3^j*(∏q∈U,q))
    (E : (2^a+1)*D*(∏q∈P,(q+1)) = 2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    (2^a+1)*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^(a+1)*(3^(c-j+1)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^(c+1) = 3^j*3^(c-j+1) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

end TwentyThreeFrontier

namespace TwentyThreeFrontier
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end TwentyThreeFrontier

namespace TwentyThreeFrontier
open Finset

/-- Any nonnegative set of endpoint prices and a price per unit of 3-adic
    valuation give an upper bound on the combined weight of the leaves. -/
theorem price_bound {S X : Finset ℕ} {c : ℕ} {rate : ℚ}
    {charge : ℕ → ℕ} {uses : ℕ → Finset ℕ} {weight price : ℕ → ℚ}
    (rate0 : 0≤rate) (price0 : ∀f∈X,0≤price f)
    (within : ∀y∈S,uses y⊆X)
    (unique : ∀f∈X,∀y∈S,∀z∈S,f∈uses y → f∈uses z → y=z)
    (total : (∑y∈S,charge y) ≤ c)
    (localBound : ∀y∈S,weight y ≤ (charge y:ℚ)*rate+∑f∈uses y,price f) :
    (∑y∈S,weight y) ≤ (c:ℚ)*rate+∑f∈X,price f := by
  classical
  have rows (y) (hy:y∈S) : (∑f∈uses y,price f) =
      ∑f∈X,if f∈uses y then price f else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨within y hy h,h⟩,fun h => h.2⟩
  have cols (f) (hf:f∈X) : (∑y∈S,if f∈uses y then price f else 0) ≤ price f := by
    rw [←Finset.sum_filter]
    have card : (S.filter (fun y => f∈uses y)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y hy z hz =>
        unique f hf y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (price0 f hf)).trans_eq (one_mul _)
  have endpoints : (∑y∈S,∑f∈uses y,price f) ≤ ∑f∈X,price f := by
    simp_rw [Finset.sum_congr rfl rows, Finset.sum_comm (s:=S) (t:=X)]
    exact Finset.sum_le_sum cols
  have numeric : (∑y∈S,(charge y:ℚ)) ≤ (c:ℚ) := by exact_mod_cast total
  calc
    (∑y∈S,weight y) ≤ ∑y∈S,((charge y:ℚ)*rate+∑f∈uses y,price f) :=
      Finset.sum_le_sum localBound
    _ ≤ (c:ℚ)*rate+∑f∈X,price f := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right numeric rate0) endpoints

end TwentyThreeFrontier

namespace TwentyThreeFrontier
open Finset

/-- A distinguished prime either has the exact short shape tested by the
    generator, or exceeds six times the lower bound, minus one. -/
theorem seed_alternatives {a c D s m : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (x2 : 2∉X) (x3 : 3∉X) (hs : s∈P)
    (res : s%2097152=1) (mod3 : s%3=2) (floorP : ∀q∈P,m≤q)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) :
    6*m ≤ s+1 ∨ ∃ j : ℕ,1≤j ∧ j≤c+1 ∧
      s+1=2*3^j*(∏f∈X.filter (fun f=>f∣s+1),f) := by
  classical
  have even : 2∣s+1 := by omega
  have div3 : 3∣s+1 := by omega
  by_cases child : ∃q∈P,q∣s+1
  · left
    obtain ⟨q,hq,dq⟩ := child
    have q2 : q≠2 := by have := (pr q hq).2; omega
    have q3 : q≠3 := by have := (pr q hq).2; omega
    have cp : q.Coprime (2*3) :=
      ((Nat.coprime_primes (pr q hq).1 Nat.prime_two).mpr q2).mul_right
        ((Nat.coprime_primes (pr q hq).1 Nat.prime_three).mpr q3)
    have dd : 2*3∣s+1 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd even div3
    have le := Nat.le_of_dvd (Nat.succ_pos s) (cp.mul_dvd_of_dvd_of_dvd dq dd)
    have := floorP q hq
    omega
  · right
    let t := (s+1)/2^((s+1).factorization 2)
    have dt : t∣s+1 := Nat.ordCompl_dvd _ _
    have no : ¬2∣t := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero s)
    have c2 := ((Nat.prime_two.coprime_iff_not_dvd.mpr no).symm).pow_right (a+1)
    have cP : t.Coprime (∏q∈P,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact ((pr q hq).1.coprime_iff_not_dvd.mpr
        (fun d => child ⟨q,hq,d.trans dt⟩)).symm
    have d := (dt.trans (Finset.dvd_prod_of_mem (fun q=>q+1) hs)).mul_left ((2^a+1)*D)
    rw [E] at d
    have oddPart := c2.dvd_of_dvd_mul_left (cP.dvd_of_dvd_mul_right d)
    obtain ⟨k,j,kp,jb,eq⟩ := step_shape px x2 x3 even oddPart
    have k1 : k=1 := by
      by_contra! other
      have le : 2≤k := by omega
      have four : 4∣s+1 := eq ▸
        (((pow_dvd_pow 2 le).mul_right (3^j)).mul_right _)
      omega
    have j1 : 1≤j := by
      by_contra! none
      have j0 : j=0 := by omega
      rw [j0,k1,pow_one,pow_zero,mul_one] at eq
      rw [eq] at div3
      have hit := (Nat.prime_three.dvd_mul.mp div3).resolve_left (by decide)
      obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hit
      have f3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (px f (mem_filter.mp hf).1)).mp df
      exact x3 (f3 ▸ (mem_filter.mp hf).1)
    exact ⟨j,j1,jb,by simpa [k1] using eq⟩

end TwentyThreeFrontier

namespace TwentyThreeFrontier
open Finset

/-- The integer divisibility budget supplies the two packing constraints:
    total 3-adic charge and disjoint endpoint masks. -/
theorem allocation {S X : Finset ℕ} {c : ℕ} {u : ℕ → ℕ}
    (nonzero : ∀q∈S,u q≠0)
    (prime : ∀f∈X,f.Prime) (no3 : 3∉X)
    (mass : (∏q∈S,u q) ∣ 3^c*(∏f∈X,f)) :
    (∑q∈S,(u q).factorization 3) ≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r := by
  classical
  have xNZ : (∏f∈X,f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (prime f hf).ne_zero)
  have uNZ : (∏q∈S,u q) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ : (3:ℕ)^c ≠ 0 := by positivity
  have bounded := (Nat.factorization_le_iff_dvd uNZ (Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3 : ¬3∣∏f∈X,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime f hf)).mp df
    exact no3 (eq ▸ hf)
  constructor
  · have b := bounded 3
    rw [Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3] at b
    simpa [Nat.factorization_pow, Nat.prime_three.factorization_self] using b
  · have sq : Squarefree (∏f∈X,f) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
        (fun p hp => (prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub : ({q,r}:Finset ℕ)⊆S := by simp [insert_subset_iff,hq,hr]
    have both : f*f ∣ ∏y∈S,u y := by
      have d := Finset.prod_dvd_prod_of_subset _ _ u sub
      rw [Finset.prod_pair diff] at d
      exact (Nat.mul_dvd_mul dq dr).trans d
    have c3 := ((Nat.coprime_primes (prime f hf) Nat.prime_three).mpr (fun e=>no3 (e ▸ hf))).pow_right c
    have repeatD := (c3.mul_left c3).dvd_of_dvd_mul_left (both.trans mass)
    exact (Nat.squarefree_iff_prime_squarefree.mp sq f (prime f hf)) repeatD

end TwentyThreeFrontier

namespace TwentyThreeFrontier
open Finset

/-- A rational price for each endpoint and one for each remaining factor of
    three can exclude an entire suffix of possible least primes. -/
theorem exclude_by_price {a c D s e : ℕ} {P X : Finset ℕ} {cost : ℕ → ℚ} {rate seedCap : ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x3 : 3∉X)
    (apart : ∀q∈P,q∉X) (hs : s∈P) (seed : s∣2^a+1) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (large : 100≤a) (below : ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1)
    (he : 2≤e) (expFloor : ∀q∈P,∀k:ℕ,q+1=2^k → e≤k)
    (cs : 1/(s:ℚ) ≤ seedCap) (pr0 : ∀f∈X,0≤cost f) (rate0 : 0≤rate)
    (cover : ∀q∈P, q≠s → (∀r∈P,¬r∣q+1) → (¬ ∃ k : ℕ, q+1=2^k) →
      2/((q:ℚ)-1) ≤ ((((q+1)/2^((q+1).factorization 2))).factorization 3:ℚ)*rate+
        ∑f∈X.filter (fun f=>f∣((q+1)/2^((q+1).factorization 2))),cost f)
    (tooSmall : seedCap+8/(3*((2:ℚ)^e-2))+((c:ℚ)*rate+∑f∈X,cost f) <
      1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100) : False := by
  classical
  let N := insert 3 X
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1, by have := (pr q hq).2; omega⟩
  have nk (p : ℕ) (hp : p.Prime) (d : p∣3^(c+1)*(∏f∈X,f)) : p∈N := by
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨q,hq,dq⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq hp (px q hq)).mp dq
      exact mem_insert_of_mem (eq ▸ hq)
  have positive : 0<3^(c+1)*(∏f∈X,f) := Nat.mul_pos (by positivity) (prod_pos fun f hf => (px f hf).pos)
  have out (q) (hq:q∈P) : q∉N := by
    exact fun h => (mem_insert.mp h).elim (by have := (pr q hq).2; omega) (apart q hq)
  obtain ⟨L,sub,leaf,gap⟩ := forest_gap pp nk positive balance hs (out s hs) seed large below
  let O := L.erase s
  let M := O.filter (fun q => ∃k:ℕ,q+1=2^k)
  let T := O.filter (fun q => ¬ ∃k:ℕ,q+1=2^k)
  have oP (q) (hq:q∈O) := sub (mem_of_mem_erase hq)
  have ot (q) (hq:q∈T) := (mem_filter.mp hq : q∈O ∧ ¬ ∃k:ℕ,q+1=2^k)
  have tP : T⊆P.erase s := fun q h => mem_erase.mpr ⟨ne_of_mem_erase (ot q h).1,oP q (ot q h).1⟩
  have term (q) (hq:q∈T) (r) (hr:r∈P) (d:r∣q+1) : False :=
    out r hr (leaf q (mem_of_mem_erase (ot q hq).1) r (pp r hr).1 (pp r hr).2 d)
  have nz (q) (_:q∈T) : ((q+1)/2^((q+1).factorization 2))≠0 := fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)) (by change 2∣((q+1)/2^((q+1).factorization 2)); rw [z]; exact dvd_zero _)
  obtain ⟨charge,one⟩ := allocation nz px x3 (budget pr hs use3 balance tP term)
  let W := fun q : ℕ => 2/((q:ℚ)-1)
  have tB : (∑q∈T,W q) ≤ (c:ℚ)*rate+∑f∈X,cost f := by
    apply price_bound rate0 pr0 (fun q _ => Finset.filter_subset _ X)
      (fun f hf q hq r hr dq dr => one f hf q hq r hr (mem_filter.mp dq).2 (mem_filter.mp dr).2) charge
    intro q hq
    exact cover q (oP q (ot q hq).1) (ne_of_mem_erase (ot q hq).1) (term q hq) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^e-2)) := by
    apply mersenne_excess_sum he
    intro q hq
    obtain ⟨qo,k,eq⟩ := mem_filter.mp hq
    have qP := oP q qo
    have qp := (pr q qP).1
    have big := (pr q qP).2
    have primeK := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by rintro rfl; norm_num at eq; omega) (by convert qp using 1; omega)).2
    have nk2 : k≠2 := by rintro rfl; norm_num at eq; omega
    exact ⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split : (∑q∈M,W q)+(∑q∈T,W q) = ∑q∈O,W q := sum_filter_add_sum_filter_not ..
  let v (q : ℕ) : ℚ := if q=s then 1/(q:ℚ) else W q
  have so : (∑q∈O,v q)=(∑q∈O,W q) := sum_congr rfl (fun q h=> by simp [v,ne_of_mem_erase h])
  have all : (∑q∈L,v q) ≤ seedCap + ∑q∈O,W q := by
    by_cases sl : s∈L
    · rw [←Finset.add_sum_erase L v sl]
      change v s + (∑q∈O,v q) ≤ _
      rw [so]
      exact add_le_add (by simpa [v] using cs) le_rfl
    · have oeq : O=L := Finset.erase_eq_of_notMem sl
      rw [←oeq,so]
      have z : 0≤1/(s:ℚ) := by positivity
      linarith
  change _ ≤ ∑q∈L,v q at gap
  linarith only [gap,all,split,mB,tB,tooSmall]

end TwentyThreeFrontier

namespace TwentyThreeFrontier
open Finset

/-- For a terminal, identify exactly the two resource coordinates used in
    the finite enumeration and bound the dyadic exponent by the window. -/
theorem terminal_coordinates {a c D s y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (ordinary : y≠s) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (((y+1)/2^((y+1).factorization 2))).factorization 3
    let U := X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2)))
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P.erase s := singleton_subset_iff.mpr (mem_erase.mpr ⟨ordinary,hy⟩)
  have mass := budget pr hs use3 balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : ((y+1)/2^((y+1).factorization 2)) ∣ 3^c*(∏f∈X,f) := by simpa using mass
  have op := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := op; omega
  obtain ⟨k,j,kpos,jbound,shape⟩ := step_shape px x2 x3 even rd
  let U := X.filter (fun f=>f∣y+1)
  have form : y+1=2^k*(3^j*(∏f∈U,f)) := by simpa [U,mul_assoc] using shape
  have noPower (t) (ht:t.Prime) (missing:t∉X) : ¬t∣∏f∈U,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (ht.prime.dvd_finsetProd_iff _).mp d
    have fx := (mem_filter.mp hf).1
    exact missing (((Nat.prime_dvd_prime_iff_eq ht (px f fx)).mp df) ▸ fx)
  have odd : ¬2∣3^j*(∏f∈U,f) := fun d => (Nat.prime_two.dvd_mul.mp d).elim
    (fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)) (noPower 2 Nat.prime_two x2)
  have om : ((y+1)/2^((y+1).factorization 2)) = 3^j*(∏f∈U,f) := by
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (((y+1)/2^((y+1).factorization 2))).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2))) = U := by
    ext f
    simp only [U,mem_filter]
    constructor
    · rintro ⟨fx,fd⟩
      exact ⟨fx,fd.trans (Nat.ordCompl_dvd _ _)⟩
    · rintro ⟨fx,fd⟩
      have cp : f.Coprime 2 := (Nat.coprime_primes (px f fx) Nat.prime_two).mpr (fun e=>x2 (e ▸ fx))
      rw [form] at fd
      exact ⟨fx,om ▸ (cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR : 0<3^j*(∏f∈U,f) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero unz)
  have l : 2^k≤H+1 := (Nat.le_mul_of_pos_right _ posR).trans (form ▸ (by omega : y+1≤H+1))
  rw [jm,um]
  exact ⟨k,kpos,(Nat.le_log2 (by omega)).mpr l,jbound,mem_powerset.mpr (filter_subset _ _),
    by simpa [mul_assoc] using form⟩

end TwentyThreeFrontier



namespace TwentyThreeFrontier
open Finset

/-- A non-Mersenne terminal spends either a unit of 3 or an endpoint. -/
theorem terminal_spends {y c : ℕ} {X : Finset ℕ}
    (px : ∀f∈X,f.Prime) (nonM : ¬∃ k : ℕ,y+1=2^k)
    (ledger : ((y+1)/2^((y+1).factorization 2)) ∣ 3^c*(∏f∈X,f)) :
    1≤(((y+1)/2^((y+1).factorization 2))).factorization 3 ∨ ∃f∈X,f∣((y+1)/2^((y+1).factorization 2)) := by
  have nz : ((y+1)/2^((y+1).factorization 2))≠0 := fun eq => (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))
    (by change 2∣((y+1)/2^((y+1).factorization 2)); rw [eq]; exact dvd_zero _)
  have ne : ((y+1)/2^((y+1).factorization 2))≠1 := by
    intro eq
    apply nonM
    refine ⟨(y+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (y+1) 2
    change 2^((y+1).factorization 2)*((y+1)/2^((y+1).factorization 2)) = y+1 at h
    simpa [eq] using h.symm
  let f := (((y+1)/2^((y+1).factorization 2))).minFac
  have pf := Nat.minFac_prime ne
  have fd : f∣((y+1)/2^((y+1).factorization 2)) := Nat.minFac_dvd _
  rcases pf.dvd_mul.mp (fd.trans ledger) with d|d
  · have eq : f=3 := (Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp (pf.dvd_of_dvd_pow d)
    exact Or.inl (Nat.prime_three.factorization_pos_of_dvd nz (eq ▸ fd))
  · obtain ⟨g,hg,dg⟩ := (pf.prime.dvd_finsetProd_iff _).mp d
    have eq : f=g := (Nat.prime_dvd_prime_iff_eq pf (px g hg)).mp dg
    exact Or.inr ⟨f,eq ▸ hg,fd⟩

/-- Finite window checks and a single price for each out-of-window resource
    suffice for the universal terminal predicate in the pruning theorem. -/
theorem terminal_price_from_window {a c D s lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (ordinary : y≠s) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    2/((y:ℚ)-1) ≤ ((((y+1)/2^((y+1).factorization 2))).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2))),price f := by
  classical
  let U := X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2)))
  let j := (((y+1)/2^((y+1).factorization 2))).factorization 3
  have st : ({y}:Finset ℕ)⊆P.erase s := singleton_subset_iff.mpr (mem_erase.mpr ⟨ordinary,hy⟩)
  have ledger := budget pr hs use3 balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := terminal_coordinates pr px x2 x3 hs use3 balance hy ordinary terminal small
    have z : 2^k*3^j*(∏f∈U,f)-1=y := by change y+1=2^k*3^j*(∏f∈U,f) at sh; omega
    have check := finite ⟨k,by omega⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
    dsimp only at check
    rw [z] at check
    apply check kg floorY small (pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl (Nat.ne_of_gt h)
    · exact Or.inr ⟨f,mem_filter.mpr ⟨hf,d⟩⟩
  · have r0 := cut0.trans cr
    have prices (f) (hf:f∈U) : 0≤price f := cut0.trans (cp f (mem_filter.mp hf).1)
    have sum0 : 0≤∑f∈U,price f := sum_nonneg prices
    apply (tail y (by omega)).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj : (1:ℚ)≤(j:ℚ) := by exact_mod_cast h
      have large := mul_le_mul_of_nonneg_right hj r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU : f∈U := mem_filter.mpr ⟨hf,df⟩
      have large := Finset.single_le_sum prices hfU
      have jpos : 0≤(j:ℚ)*rate := mul_nonneg (by positivity) r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith [cp f hf]

end TwentyThreeFrontier

namespace TwentyThreeFrontier
open Finset

set_option maxHeartbeats 1800000 in
theorem finite_cut {b c D z H e : ℕ} {X : Finset ℕ} {cost : ℕ→ℚ} {rate : ℚ}
    (he : 2 ≤ e)
    (Hmin : 2 ≤ H)
    (affordable : ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1)
    (charge_base : 2/((H:ℚ)-1) ≤ rate)
    (endpoint_base : ∀f∈X,2/((H:ℚ)-1) ≤ cost f)
    (noSmallMersenne : ∀k : Fin e,let q:=2^k.val-1
    q<z ∨ ¬q.Prime ∨ q∈({31,61}:Finset ℕ))
    (noSeed : ∀j : Fin (c+2),∀U∈X.powerset,let q:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U
    1 ≤ j.val → z ≤ q → q ≤ H → q%2097152=1 → q.Prime → False)
    (priced : ∀k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,let q:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) k j U
    1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
      2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f)
    (close : (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) + (8:ℚ)/(3*((2:ℚ)^e-2))+
      ((c:ℚ)*rate+∑f∈X,cost f) < 1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100)
    {a s : ℕ} {P : Finset ℕ}
    (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({31,61}:Finset ℕ))
    (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
    (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
    (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (allBig : ∀q∈P,z ≤ q) : False := by
  classical
  have pr (q) (hq:q∈P) := And.intro (primes q hq).1 (primes q hq).2.1
  have px (q) (hq:q∈X) := (endpoints q hq).1
  have x2 : 2∉X := fun hx=>by have := (endpoints 2 hx).2.1; omega
  have x3 : 3∉X := fun hx=>by have := (endpoints 3 hx).2.1; omega
  have apart (q) (hq:q∈P) : q∉X := fun qx => (Nat.not_le_of_lt (above q hq)) (endpoints q qx).2.2
  have use3 : 3∣s+1 := by clear * - seed_mod; omega
  have expBound (q) (hq:q∈P) (k:ℕ) (eq:q+1=2^k) : e ≤ k := by
    by_contra! smaller
    have test := noSmallMersenne ⟨k,smaller⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    exact test.elim (Nat.not_lt_of_ge (allBig q hq))
      (fun h=>h.elim (fun np=>np (pr q hq).1) ((primes q hq).2.2))
  have sBound : max 2097153 (min H (6*z-1)) ≤ s := by
    apply max_le seed_floor
    rcases seed_alternatives pr px x2 x3 seed_mem seed_res seed_mod allBig balance with h|⟨j,jp,jc,sh⟩
    · exact (min_le_right _ _).trans (by omega)
    · by_contra! bad
      let U := X.filter (fun f=>f∣s+1)
      have eq : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U=s := by
        change s+1=2*3^j*(∏f∈U,f) at sh
        dsimp only
        rw [pow_one,←sh]; omega
      have test := noSeed ⟨j,by omega⟩ U (mem_powerset.mpr (filter_subset _ _))
      dsimp only at test
      dsimp only at eq
      rw [eq] at test
      exact test jp (allBig _ seed_mem) (bad.le.trans (min_le_left _ _)) seed_res (pr _ seed_mem).1
  have sPos : (0:ℚ)< (max 2097153 (min H (6*z-1)):ℕ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0<2097153) (le_max_left 2097153 (min H (6*z-1))))
  have seedCap : 1/(s:ℚ) ≤ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) :=
    one_div_le_one_div_of_le sPos (by exact_mod_cast sBound)
  have den : 0<(H:ℚ)-1 := by
    have lb : (2:ℚ) ≤ H := by exact_mod_cast Hmin
    linarith
  have cut0 : 0 ≤ 2/((H:ℚ)-1) := by positivity
  apply exclude_by_price pr px x3 apart seed_mem seed_div use3 balance large
    affordable he expBound seedCap (fun f hf=>cut0.trans (endpoint_base f hf))
    (cut0.trans charge_base) _ close
  intro y hy neq term nonM
  apply terminal_price_from_window pr px x2 x3 seed_mem use3 balance cut0
    charge_base endpoint_base _ priced hy neq term nonM (allBig y hy)
  intro q lh
  have qt : (H:ℚ)<q := by exact_mod_cast lh
  rw [div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) den]
  linarith

theorem full_cut {b c D : ℕ} {X : Finset ℕ}
    (full : 2*(3^(c+1)*(∏f∈X,f)) ≤ D) {a s : ℕ} {P : Finset ℕ}
    (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({31,61}:Finset ℕ))
    (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
    (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
    (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) : False := by
  let K := 3^(c+1)*(∏f∈X,f)
  have kp : 0<K := Nat.mul_pos (by positivity) (prod_pos (fun f hf => (endpoints f hf).1.pos))
  have pp : 0<∏q∈P,q := prod_pos (fun q hq=>(primes q hq).1.pos)
  have greater : 2^a*(2*K) < (2^a+1)*D :=
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega : 0<2*K)).trans_le
      (Nat.mul_le_mul_left _ full)
  have lifts : (∏q∈P,q) ≤ ∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  have strict := (Nat.mul_lt_mul_of_pos_right greater pp).trans_le
    (Nat.mul_le_mul_left _ lifts)
  have bal := balance
  change (2^a+1)*D*(∏q∈P,(q+1)) = 2^(a+1)*K*(∏q∈P,q) at bal
  rw [bal,pow_succ] at strict
  simpa only [mul_assoc,lt_self_iff_false] using strict

end TwentyThreeFrontier

open Finset

namespace TwentyThreeCertificate

def ordinary (k j : ℕ) (U : Finset ℕ) : ℕ := 2^k*3^j*(∏f∈U,f)-1

abbrev Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop

def Step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({31,61}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=ordinary k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=ordinary k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({31,61}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))


abbrev State := ℕ × ℕ × ℕ × Finset ℕ
def Forest : Family
  | 0 => fun _ _ _ _ => False
  | n+1 => fun b c D X => Step (fun _ => Forest n) n b c D X

def Composite (ds : List ℕ) (q : ℕ) : Prop :=
  q < 2 ∨ ∃ d∈ds, 1 < d ∧ d < q ∧ q%d = 0

instance (ds : List ℕ) (q : ℕ) : Decidable (Composite ds q) := by
  unfold Composite
  infer_instance

theorem prime_survives (ds : List ℕ) {q : ℕ} (hp : q.Prime) : ¬ Composite ds q := by
  rintro (hlt | ⟨d,_,hlo,hhi,hd⟩)
  · exact (not_lt_of_ge hp.two_le) hlt
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega

def Local (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1
    q<z ∨ q∈({31,61}:Finset ℕ) ∨ Composite ds q) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
    1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite ds q) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=ordinary k j U
    1 ≤ k.val → z ≤ q → q ≤ H → j.val≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f ∨ Composite ds q) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
    ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=ordinary k j U
    1 ≤ k.val → b<y → y<z → y∉({31,61}:Finset ℕ) →
    (y,c-j.val,D*2^k.val,insert y (X \ U)) ∈ kids ∨ Composite ds y

set_option synthInstance.maxSize 2048 in
instance (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) :
    Decidable (Local ds b c D X z H e cost rate kids) := by
  dsimp only [Local]
  infer_instance

theorem verified {l b c D z H e : ℕ} {X : Finset ℕ} (ds : List ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State)
    (h : Local ds b c D X z H e cost rate kids)
    (next : ∀ s∈kids, Forest l s.1 s.2.1 s.2.2.1 s.2.2.2) :
    Forest (l+1) b c D X := by
  change Step Forest l b c D X
  obtain ⟨he,hH,hr,hbase,hprice,hm,hd,hfee,hgap,hkid⟩ := h
  right
  refine ⟨z,H,e,cost,rate,he,hH,hr,hbase,hprice,?_,?_,?_,hgap,?_⟩
  · intro k
    rcases hm k with ha|ha|ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl (fun hp => prime_survives ds hp ha))
  · dsimp only
    intro j U hU hj hlo hhi hmod hp
    exact prime_survives ds hp (hd j U hU hj hlo hhi hmod)
  · dsimp only
    intro k j U hU hk hlo hhi hp hordinary
    exact (hfee k j U hU hk hlo hhi hordinary).resolve_right (prime_survives ds hp)
  · dsimp only
    intro k j U hU hk hlo hhi hp hn
    exact next _ ((hkid k j U hU hk hlo hhi hn).resolve_right (prime_survives ds hp))

theorem enough {l b c D : ℕ} {X : Finset ℕ} (h : 2*(3^(c+1)*(∏f∈X,f)) ≤ D) :
    Forest (l+1) b c D X :=
  Or.inl h

open TwentyThreeFrontier

set_option maxHeartbeats 2400000 in
theorem sound {l b c D : ℕ} {X : Finset ℕ} (w : Forest l b c D X) :
    ∀ {a s : ℕ} {P : Finset ℕ}
  (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({31,61}:Finset ℕ))
  (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
  (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
  (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
  (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)), False := by
  induction l generalizing b c D X with
  | zero => exact False.elim (show False from w)
  | succ l ih =>
    intro a s P large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
    rcases w with full | ⟨z,H,e,cost,rate,he,hH,aff,cr,ce,me,se,tab,cl,sub⟩
    · exact full_cut full large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
    have tail : (∀q∈P,z ≤ q) → False := by
      apply finite_cut he hH aff cr ce me _ tab cl large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
      intro j U hu
      dsimp only
      intro jp lo hi res
      exact se j U hu jp ((min_le_right _ _).trans lo) (hi.trans (le_max_right _ _)) res
    have noSeed (j : Fin (c+2)) (U : Finset ℕ) (hu : U∈X.powerset) :
        let y:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U
        1 ≤ j.val → b<y → y<z → y%2097152=1 → ¬y.Prime := by
      dsimp only
      intro jp lo hi res
      exact se j U hu jp ((min_le_left _ _).trans lo) ((Nat.le_pred_of_lt hi).trans (le_max_left _ _)) res
    let p := P.min' ⟨s,seed_mem⟩
    have pm : p∈P := P.min'_mem _
    have least (q) (hq:q∈P) : p ≤ q := P.min'_le q hq
    have small : p<z := by
      by_contra! h
      exact tail (fun q hq => h.trans (least q hq))
    have gt := above p pm
    have pr (q) (hq:q∈P) := And.intro (primes q hq).1 (primes q hq).2.1
    have px (f) (hf:f∈X) := (endpoints f hf).1
    have no2 : 2∉X := fun h => (by have hh := (endpoints 2 h).2.1; exact (by decide : ¬3<2) hh)
    have no3 : 3∉X := fun h => (by exact (lt_irrefl _) (endpoints 3 h).2.1)
    have use3 : 3∣s+1 := by clear * - seed_mod; omega
    by_cases isSeed : p=s
    · have m (q) (hq:q∈P) : s ≤ q := isSeed ▸ least q hq
      rcases seed_alternatives pr px no2 no3 seed_mem seed_res seed_mod m balance with bad|⟨j,jp,jc,sh⟩
      · clear * - bad seed_floor; omega
      · let U := X.filter (fun f=>f∣s+1)
        have y : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U=s := by
          change s+1=2*3^j*(∏f∈U,f) at sh
          dsimp only
          rw [pow_one,←sh]; omega
        have bad := noSeed ⟨j,by omega⟩ U (mem_powerset.mpr (filter_subset _ _))
        dsimp only at bad
        dsimp only at y
        rw [y,←isSeed] at bad
        exact bad jp gt small (isSeed ▸ seed_res) (pr p pm).1
    · obtain ⟨k,kp,kz,jc,us,sh⟩ := terminal_coordinates pr px no2 no3 seed_mem use3 balance
          pm isSeed (least_has_no_child pr pm least) (Nat.le_of_lt small)
      let j := (((p+1)/2^((p+1).factorization 2))).factorization 3
      let U := X.filter (fun f=>f∣((p+1)/2^((p+1).factorization 2)))
      have shape : p+1=2^k*3^j*(∏f∈U,f) := sh
      have y : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) k j U=p := by dsimp only; rw [←shape]; omega
      have next := sub ⟨k,Nat.lt_succ_of_le kz⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
      dsimp only [ordinary] at next
      dsimp only at y
      rw [y] at next
      have child := next kp gt small (pr p pm).1 (primes p pm).2.2
      have fresh : p∉X := fun h => (Nat.not_le_of_lt gt) (endpoints p h).2.2
      refine ih child (a:=a) (P:=P.erase p) (s:=s) large (fun q hq=>primes q (mem_of_mem_erase hq))
        (fun q hq => lt_of_le_of_ne (least q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm)
        ?_ (mem_erase.mpr ⟨Ne.symm isSeed,seed_mem⟩) seed_div seed_mod seed_res seed_floor ?_
      · intro f hf
        rcases mem_insert.mp hf with rfl|h
        · exact ⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
        · have hX := endpoints f (mem_sdiff.mp h).1
          exact ⟨hX.1,hX.2.1,hX.2.2.trans (Nat.le_of_lt gt)⟩
      · exact successor_balance pm fresh (mem_powerset.mp us) jc
          (fun f h => (px f h).pos) shape balance


/-- A compact certificate reuses named states when several branches meet. -/
abbrev Good (l : ℕ) (s : State) : Prop := Forest l s.1 s.2.1 s.2.2.1 s.2.2.2

private def prices (xs : List (ℕ × ℚ)) (fallback : ℚ) (p : ℕ) : ℚ :=
  match xs with
  | [] => fallback
  | (x,w)::rest => if p=x then w else prices rest fallback p

private theorem replay {l : ℕ} {s : State} (z H e : ℕ) (ds : List ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State)
    (localCheck : Local ds s.1 s.2.1 s.2.2.1 s.2.2.2 z H e cost rate kids)
    (next : ∀ t ∈ kids, Good l t) : Good (l+1) s :=
  verified ds cost rate kids localCheck next

private theorem emptyChildren {l : ℕ} : ∀ t ∈ ([] : List State), Good l t := by simp

private theorem addChild {l : ℕ} {s : State} {xs : List State}
    (first : Good l s) (tail : ∀ t ∈ xs, Good l t) :
    ∀ t ∈ s :: xs, Good l t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact first
  · exact tail t h


private theorem only17 : ∀ q : Fin 24, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
  q.val ∉ ({5,7,11,13,19,23,31,61}:Finset ℕ) → q.val = 17 := by decide

set_option maxHeartbeats 1600000 in
theorem from_root (root : Good 32 (23,1,1048576,({11,13,19,23}:Finset ℕ))) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H3 := by
  classical
  refine ⟨0,?_⟩
  intro m r t Q hm hdiv hr hr3 hr2 hrt members no9 balance
  exfalso
  have hm100 : 100 ≤ m := (by decide : 100 ≤ 1048576).trans
    (Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 64) hm) hdiv)
  have hrlo : 2097153 ≤ r := by
    clear * - hr hr2
    by_contra! small
    have h1 : r = 1 := by omega
    exact hr.ne_one h1
  have hrQ : r ∉ Q := fun h => (members r h).2.2.2.1 rfl
  have no17 : 17 ∉ Q := by
    intro h
    exact no9 ((by decide : 9 ∣ 17+1).trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) h))
  let P := insert r Q
  have aboveQ (q : ℕ) (hq : q ∈ Q) : 23 < q := by
    obtain ⟨hp,h2,h3,_,hbad⟩ := members q hq
    by_contra! small
    have he := only17 ⟨q,Nat.lt_succ_of_le small⟩ hp h2 h3 hbad
    change q = 17 at he
    exact no17 (he ▸ hq)
  have pr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 < p ∧ p ∉ ({31,61}:Finset ℕ) := by
    rcases mem_insert.mp hp with rfl|h
    · refine ⟨hr,lt_of_lt_of_le (by decide : 3 < 2097153) hrlo,?_⟩
      have h31 : p ≠ 31 := ne_of_gt (lt_of_lt_of_le (by decide : 31 < 2097153) hrlo)
      have h61 : p ≠ 61 := ne_of_gt (lt_of_lt_of_le (by decide : 61 < 2097153) hrlo)
      simp [h31,h61]
    · have hs : ({31,61}:Finset ℕ) ⊆ {5,7,11,13,19,23,31,61} := by decide
      exact ⟨(members p h).1,lt_trans (by decide : 3 < 23) (aboveQ p h),fun he => (members p h).2.2.2.2 (hs he)⟩
  have above (q : ℕ) (hq : q ∈ P) : 23 < q := by
    rcases mem_insert.mp hq with rfl|h
    · exact lt_of_lt_of_le (by decide : 23 < 2097153) hrlo
    · exact aboveQ q h
  have ends : ∀ f ∈ ({11,13,19,23}:Finset ℕ), f.Prime ∧ 3 < f ∧ f ≤ 23 := by decide
  have bal : (2^m+1)*1048576*(∏p∈P,(p+1)) =
      2^(m+1)*(3^(1+1)*(∏f ∈ ({11,13,19,23}:Finset ℕ),f))*(∏p∈P,p) := by
    have k : 3^(1+1)*(∏f ∈ ({11,13,19,23}:Finset ℕ),f) = 562419 := by decide
    simp only [P,prod_insert hrQ,k]
    calc
      (2^m+1)*1048576*((r+1)*∏p∈Q,(p+1)) =
          r*(1048576*(2^m+1+t)*(∏p∈Q,(p+1))) := by rw [←hrt]; ring
      _ = _ := by rw [balance]; ring
  exact sound root hm100 pr above ends (mem_insert_self _ _) ⟨t,hrt.symm⟩ hr3 hr2 hrlo bal

private abbrev s0 : State := (23,1,1048576,{11,13,19,23})
private abbrev s1 : State := (37,1,2097152,{11,13,23,37})
private abbrev s12897 : State := (43,1,4194304,{13,19,23,43})
private abbrev s12898 : State := (47,0,67108864,{13,19,23,43,47})
private abbrev s12899 : State := (103,0,536870912,{19,23,43,47,103})
private abbrev s12900 : State := (127,0,68719476736,{19,23,43,47,103,127})
private abbrev s12901 : State := (151,0,549755813888,{23,43,47,103,127,151})
private abbrev s12902 : State := (367,0,8796093022208,{43,47,103,127,151,367})
private abbrev s12903 : State := (751,0,8796093022208,{23,43,103,127,151,751})
private abbrev s12904 : State := (823,0,70368744177664,{23,43,127,151,751,823})
private abbrev s12905 : State := (1471,0,562949953421312,{43,103,127,151,751,1471})
private abbrev s12906 : State := (4831,0,18014398509481984,{43,103,127,751,1471,4831})
private abbrev s12907 : State := (5503,0,72057594037927936,{103,127,151,751,1471,5503})
private abbrev s12908 : State := (6007,0,4503599627370496,{43,103,127,151,1471,6007})
private abbrev s12909 : State := (8191,0,4611686018427387904,{43,103,127,151,751,1471,8191})
private abbrev s12910 : State := (13183,0,72057594037927936,{43,127,151,751,1471,13183})
private abbrev s12911 : State := (26161,0,1125899906842624,{43,151,751,1471,26161})
private abbrev s12912 : State := (52321,0,2251799813685248,{43,151,751,1471,52321})
private abbrev s12913 : State := (131071,0,147573952589676412928,{43,151,751,1471,26161,131071})
private abbrev s12914 : State := (524287,0,77371252455336267181195264,{43,151,751,1471,26161,131071,524287})
private abbrev s12915 : State := (1776967,0,1180591620717411303424,{43,751,26161,131071,1776967})
private abbrev s12916 : State := (4194271,0,37778931862957161709568,{43,751,26161,1776967,4194271})
private abbrev s12917 : State := (6152191,0,309485009821345068724781056,{43,26161,1776967,4194271,6152191})
private abbrev s12918 : State := (8999383,0,2475880078570760549798248448,{1776967,4194271,6152191,8999383})
private abbrev s12919 : State := (33554167,0,19807040628566084398385987584,{1776967,6152191,8999383,33554167})
private abbrev s12920 : State := (13394431,0,158456325028528675187087900672,{43,1776967,4194271,6152191,13394431})
private abbrev s12921 : State := (6152191,0,9671406556917033397649408,{43,26161,131071,1776967,6152191})
private abbrev s12922 : State := (4194271,0,4722366482869645213696,{43,151,751,1471,26161,4194271})
private abbrev s12923 : State := (4831,0,281474976710656,{23,43,103,127,751,4831})
private abbrev s12924 : State := (5503,0,36028797018963968,{23,103,127,751,4831,5503})
private abbrev s12925 : State := (6007,0,288230376151711744,{23,103,127,4831,5503,6007})
private abbrev s12926 : State := (8191,0,2361183241434822606848,{23,103,127,4831,5503,6007,8191})
private abbrev s12927 : State := (9661,0,4722366482869645213696,{23,103,127,5503,6007,8191,9661})
private abbrev s12928 : State := (13183,0,302231454903657293676544,{23,127,4831,5503,6007,8191,13183})
private abbrev s12929 : State := (16381,0,4722366482869645213696,{23,103,127,4831,5503,6007,16381})
private abbrev s12930 : State := (26161,0,4722366482869645213696,{23,4831,5503,6007,8191,26161})
private abbrev s12931 : State := (52321,0,9444732965739290427392,{23,4831,5503,6007,8191,52321})
private abbrev s12932 : State := (94207,0,19342813113834066795298816,{4831,5503,6007,8191,26161,94207})
private abbrev s12933 : State := (131071,0,2535301200456458802993406410752,{4831,5503,6007,8191,26161,94207,131071})
private abbrev s12934 : State := (154591,0,618970019642690137449562112,{5503,6007,8191,26161,94207,154591})
private abbrev s12935 : State := (262111,0,618970019642690137449562112,{4831,5503,6007,26161,94207,262111})
private abbrev s12936 : State := (524287,0,10141204801825835211973625643008,{4831,5503,6007,8191,26161,94207,524287})
private abbrev s12937 : State := (1048447,0,2475880078570760549798248448,{4831,5503,6007,26161,94207,1048447})
private abbrev s12938 : State := (131071,0,618970019642690137449562112,{23,4831,5503,6007,8191,26161,131071})
private abbrev s12939 : State := (154591,0,19807040628566084398385987584,{23,5503,6007,8191,26161,131071,154591})
private abbrev s12940 : State := (262111,0,19807040628566084398385987584,{23,4831,5503,6007,26161,131071,262111})
private abbrev s12941 : State := (524287,0,324518553658426726783156020576256,{23,4831,5503,6007,8191,26161,131071,524287})
private abbrev s12942 : State := (1048447,0,41538374868278621028243970633760768,{23,4831,5503,6007,26161,131071,524287,1048447})
private abbrev s12943 : State := (1048573,0,83076749736557242056487941267521536,{23,4831,5503,6007,26161,131071,1048447,1048573})
private abbrev s12944 : State := (1777807,0,664613997892457936451903530140172288,{5503,6007,26161,131071,524287,1048447,1777807})
private abbrev s12945 : State := (2096893,0,1329227995784915872903807060280344576,{5503,6007,26161,131071,524287,1777807,2096893})
private abbrev s12946 : State := (3555613,0,1329227995784915872903807060280344576,{5503,6007,26161,131071,524287,1048447,3555613})
private abbrev s12947 : State := (4194271,0,21267647932558653966460912964485513216,{5503,6007,26161,524287,1048447,1777807,4194271})
private abbrev s12948 : State := (13394431,0,340282366920938463463374607431768211456,{5503,6007,131071,524287,1048447,1777807,13394431})
private abbrev s12949 : State := (16777183,0,10889035741470030830827987437816582766592,{5503,6007,131071,1048447,1777807,13394431,16777183})
private abbrev s12950 : State := (49209343,0,2787593149816327892691964784081045188247552,{5503,131071,524287,1048447,1777807,13394431,49209343})
private abbrev s12951 : State := (67108351,0,1427247692705959881058285969449495136382746624,{5503,524287,1048447,1777807,13394431,49209343,67108351})
private abbrev s12952 : State := (66113041,0,680564733841876926926749214863536422912,{131071,524287,1048447,1777807,13394431,66113041})
private abbrev s12953 : State := (67108351,0,348449143727040986586495598010130648530944,{524287,1048447,1777807,13394431,66113041,67108351})
private abbrev s12954 : State := (536866807,0,2787593149816327892691964784081045188247552,{524287,1048447,1777807,13394431,66113041,536866807})
private abbrev s12955 : State := (910237183,0,1427247692705959881058285969449495136382746624,{524287,1048447,13394431,66113041,536866807,910237183})
private abbrev s12956 : State := (2147483647,0,3064991081731777716716694054300618367237478244367204352,{524287,1048447,13394431,66113041,536866807,910237183,2147483647})
private abbrev s12957 : State := (67108351,0,174224571863520493293247799005065324265472,{5503,6007,524287,1048447,1777807,13394431,67108351})
private abbrev s12958 : State := (16777183,0,21267647932558653966460912964485513216,{5503,6007,26161,131071,1048447,1777807,16777183})
private abbrev s12959 : State := (49209343,0,174224571863520493293247799005065324265472,{5503,26161,131071,1048447,1777807,16777183,49209343})
private abbrev s12960 : State := (67108351,0,89202980794122492566142873090593446023921664,{5503,26161,1048447,1777807,16777183,49209343,67108351})
private abbrev s12961 : State := (66113041,0,42535295865117307932921825928971026432,{26161,131071,1048447,1777807,16777183,66113041})
private abbrev s12962 : State := (67108351,0,21778071482940061661655974875633165533184,{26161,1048447,1777807,16777183,66113041,67108351})
private abbrev s12963 : State := (2025103,0,664613997892457936451903530140172288,{4831,6007,26161,131071,524287,1048447,2025103})
private abbrev s12964 : State := (2096893,0,1329227995784915872903807060280344576,{4831,6007,26161,131071,524287,2025103,2096893})
private abbrev s12965 : State := (4194271,0,21267647932558653966460912964485513216,{4831,6007,26161,524287,1048447,2025103,4194271})
private abbrev s12966 : State := (13394431,0,340282366920938463463374607431768211456,{4831,6007,131071,524287,1048447,2025103,13394431})
private abbrev s12967 : State := (16777183,0,10889035741470030830827987437816582766592,{4831,6007,131071,1048447,2025103,13394431,16777183})
private abbrev s12968 : State := (49209343,0,89202980794122492566142873090593446023921664,{4831,131071,1048447,2025103,13394431,16777183,49209343})
private abbrev s12969 : State := (67108351,0,45671926166590716193865151022383844364247891968,{4831,1048447,2025103,13394431,16777183,49209343,67108351})
private abbrev s12970 : State := (58039633,0,21778071482940061661655974875633165533184,{131071,1048447,2025103,13394431,16777183,58039633})
private abbrev s12971 : State := (67108351,0,11150372599265311570767859136324180752990208,{1048447,2025103,13394431,16777183,58039633,67108351})
private abbrev s12972 : State := (16777183,0,21267647932558653966460912964485513216,{4831,6007,26161,131071,1048447,2025103,16777183})
private abbrev s12973 : State := (2096893,0,83076749736557242056487941267521536,{23,4831,5503,6007,26161,131071,524287,2096893})
private abbrev s12974 : State := (4194271,0,2658455991569831745807614120560689152,{23,4831,5503,6007,26161,524287,2096893,4194271})
private abbrev s12975 : State := (12058531,0,332306998946228968225951765070086144,{4831,5503,6007,26161,524287,2096893,12058531})
private abbrev s12976 : State := (13394431,0,170141183460469231731687303715884105728,{4831,5503,6007,524287,2096893,12058531,13394431})
private abbrev s12977 : State := (16777183,0,5444517870735015415413993718908291383296,{4831,5503,6007,2096893,12058531,13394431,16777183})
private abbrev s12978 : State := (49209343,0,1393796574908163946345982392040522594123776,{4831,5503,524287,2096893,12058531,13394431,49209343})
private abbrev s12979 : State := (58039633,0,340282366920938463463374607431768211456,{5503,524287,2096893,12058531,13394431,58039633})
private abbrev s12980 : State := (16777183,0,10633823966279326983230456482242756608,{4831,5503,6007,26161,2096893,12058531,16777183})
private abbrev s12981 : State := (49209343,0,87112285931760246646623899502532662132736,{4831,5503,26161,2096893,12058531,16777183,49209343})
private abbrev s12982 : State := (13394431,0,42535295865117307932921825928971026432,{23,4831,5503,6007,131071,524287,2096893,13394431})
private abbrev s12983 : State := (16777183,0,1361129467683753853853498429727072845824,{23,4831,5503,6007,131071,2096893,13394431,16777183})
private abbrev s12984 : State := (49209343,0,11150372599265311570767859136324180752990208,{23,4831,5503,131071,2096893,13394431,16777183,49209343})
private abbrev s12985 : State := (58039633,0,2722258935367507707706996859454145691648,{23,5503,131071,2096893,13394431,16777183,58039633})
private abbrev s12986 : State := (66113041,0,2722258935367507707706996859454145691648,{23,4831,131071,2096893,13394431,16777183,66113041})
private abbrev s12987 : State := (16777183,0,2658455991569831745807614120560689152,{23,4831,5503,6007,26161,131071,2096893,16777183})
private abbrev s12988 : State := (4194271,0,1329227995784915872903807060280344576,{23,4831,5503,6007,26161,524287,1048447,4194271})
private abbrev s12989 : State := (1048573,0,649037107316853453566312041152512,{23,4831,5503,6007,8191,26161,131071,1048573})
private abbrev s12990 : State := (1777807,0,10384593717069655257060992658440192,{5503,6007,8191,26161,131071,1048573,1777807})
private abbrev s12991 : State := (3555613,0,20769187434139310514121985316880384,{5503,6007,8191,26161,131071,1048573,3555613})
private abbrev s12992 : State := (4194271,0,332306998946228968225951765070086144,{5503,6007,8191,26161,1048573,1777807,4194271})
private abbrev s12993 : State := (13394431,0,5316911983139663491615228241121378304,{5503,6007,8191,131071,1048573,1777807,13394431})
private abbrev s12994 : State := (49209343,0,43556142965880123323311949751266331066368,{5503,8191,131071,1048573,1777807,13394431,49209343})
private abbrev s12995 : State := (67108351,0,22300745198530623141535718272648361505980416,{5503,8191,1048573,1777807,13394431,49209343,67108351})
private abbrev s12996 : State := (66113041,0,10633823966279326983230456482242756608,{8191,131071,1048573,1777807,13394431,66113041})
private abbrev s12997 : State := (67108351,0,5444517870735015415413993718908291383296,{8191,1048573,1777807,13394431,66113041,67108351})
private abbrev s12998 : State := (536866807,0,43556142965880123323311949751266331066368,{8191,1048573,1777807,13394431,66113041,536866807})
private abbrev s12999 : State := (910237183,0,22300745198530623141535718272648361505980416,{8191,1048573,13394431,66113041,536866807,910237183})
private abbrev s13000 : State := (2147477503,0,45671926166590716193865151022383844364247891968,{8191,13394431,66113041,536866807,910237183,2147477503})
private abbrev s13001 : State := (2147483647,0,98079714615416886934934209737619787751599303819750539264,{8191,13394431,66113041,536866807,910237183,2147477503,2147483647})
private abbrev s13002 : State := (2147483647,0,47890485652059026823698344598447161988085597568237568,{8191,1048573,13394431,66113041,536866807,910237183,2147483647})
private abbrev s13003 : State := (910237183,0,2787593149816327892691964784081045188247552,{8191,1048573,13394431,66113041,67108351,910237183})
private abbrev s13004 : State := (67108351,0,2722258935367507707706996859454145691648,{5503,6007,8191,1048573,1777807,13394431,67108351})
private abbrev s13005 : State := (2025103,0,10384593717069655257060992658440192,{4831,6007,8191,26161,131071,1048573,2025103})
private abbrev s13006 : State := (4194271,0,332306998946228968225951765070086144,{4831,6007,8191,26161,1048573,2025103,4194271})
private abbrev s13007 : State := (13394431,0,5316911983139663491615228241121378304,{4831,6007,8191,131071,1048573,2025103,13394431})
private abbrev s13008 : State := (4194271,0,20769187434139310514121985316880384,{23,4831,5503,6007,8191,26161,1048573,4194271})
private abbrev s13009 : State := (1777807,0,5192296858534827628530496329220096,{5503,6007,8191,26161,131071,524287,1777807})
private abbrev s13010 : State := (3555613,0,10384593717069655257060992658440192,{5503,6007,8191,26161,131071,524287,3555613})
private abbrev s13011 : State := (4194271,0,332306998946228968225951765070086144,{5503,6007,8191,26161,524287,3555613,4194271})
private abbrev s13012 : State := (2025103,0,5192296858534827628530496329220096,{4831,6007,8191,26161,131071,524287,2025103})
private abbrev s13013 : State := (1048447,0,79228162514264337593543950336,{23,4831,5503,6007,26161,131071,1048447})
private abbrev s13014 : State := (1777807,0,1267650600228229401496703205376,{5503,6007,26161,131071,1048447,1777807})
private abbrev s13015 : State := (2096893,0,2535301200456458802993406410752,{5503,6007,26161,131071,1777807,2096893})
private abbrev s13016 : State := (2025103,0,1267650600228229401496703205376,{4831,6007,26161,131071,1048447,2025103})
private abbrev s13017 : State := (154591,0,151115727451828646838272,{23,5503,6007,8191,26161,154591})
private abbrev s13018 : State := (262111,0,4835703278458516698824704,{23,5503,6007,26161,154591,262111})
private abbrev s13019 : State := (524221,0,9671406556917033397649408,{23,5503,6007,26161,154591,524221})
private abbrev s13020 : State := (524287,0,2535301200456458802993406410752,{23,5503,6007,26161,154591,262111,524287})
private abbrev s13021 : State := (1236727,0,38685626227668133590597632,{23,5503,6007,26161,262111,1236727})
private abbrev s13022 : State := (2025103,0,618970019642690137449562112,{6007,26161,262111,1236727,2025103})
private abbrev s13023 : State := (2473453,0,77371252455336267181195264,{23,5503,6007,26161,262111,2473453})
private abbrev s13024 : State := (13394431,0,19807040628566084398385987584,{23,5503,6007,262111,1236727,13394431})
private abbrev s13025 : State := (49209343,0,316912650057057350374175801344,{23,5503,26161,262111,1236727,49209343})
private abbrev s13026 : State := (2025103,0,77371252455336267181195264,{6007,26161,154591,262111,2025103})
private abbrev s13027 : State := (524287,0,79228162514264337593543950336,{23,5503,6007,8191,26161,154591,524287})
private abbrev s13028 : State := (1048447,0,10141204801825835211973625643008,{23,5503,6007,26161,154591,524287,1048447})
private abbrev s13029 : State := (1048573,0,20282409603651670423947251286016,{23,5503,6007,26161,154591,1048447,1048573})
private abbrev s13030 : State := (1236727,0,162259276829213363391578010288128,{23,5503,6007,26161,1048447,1048573,1236727})
private abbrev s13031 : State := (2025103,0,2596148429267413814265248164610048,{6007,26161,1048447,1048573,1236727,2025103})
private abbrev s13032 : State := (2096893,0,324518553658426726783156020576256,{23,5503,6007,26161,1048573,1236727,2096893})
private abbrev s13033 : State := (2473453,0,324518553658426726783156020576256,{23,5503,6007,26161,1048447,1048573,2473453})
private abbrev s13034 : State := (13394431,0,83076749736557242056487941267521536,{23,5503,6007,1048447,1048573,1236727,13394431})
private abbrev s13035 : State := (49209343,0,1329227995784915872903807060280344576,{23,5503,26161,1048447,1048573,1236727,49209343})
private abbrev s13036 : State := (2025103,0,324518553658426726783156020576256,{6007,26161,154591,1048447,1048573,2025103})
private abbrev s13037 : State := (2096893,0,649037107316853453566312041152512,{6007,26161,154591,1048573,2025103,2096893})
private abbrev s13038 : State := (2096893,0,40564819207303340847894502572032,{23,5503,6007,26161,154591,1048573,2096893})
private abbrev s13039 : State := (1236727,0,81129638414606681695789005144064,{23,5503,6007,26161,524287,1048447,1236727})
private abbrev s13040 : State := (2025103,0,1298074214633706907132624082305024,{6007,26161,524287,1048447,1236727,2025103})
private abbrev s13041 : State := (2096893,0,2596148429267413814265248164610048,{6007,26161,524287,1236727,2025103,2096893})
private abbrev s13042 : State := (2473453,0,5192296858534827628530496329220096,{6007,26161,524287,2025103,2096893,2473453})
private abbrev s13043 : State := (13394431,0,1329227995784915872903807060280344576,{6007,524287,1236727,2025103,2096893,13394431})
private abbrev s13044 : State := (16777183,0,83076749736557242056487941267521536,{6007,26161,1236727,2025103,2096893,16777183})
private abbrev s13045 : State := (49209343,0,21267647932558653966460912964485513216,{26161,524287,1236727,2025103,2096893,49209343})
private abbrev s13046 : State := (2473453,0,2596148429267413814265248164610048,{6007,26161,524287,1048447,2025103,2473453})
private abbrev s13047 : State := (13394431,0,1329227995784915872903807060280344576,{6007,524287,1048447,2025103,2473453,13394431})
private abbrev s13048 : State := (16777183,0,42535295865117307932921825928971026432,{6007,1048447,2025103,2473453,13394431,16777183})
private abbrev s13049 : State := (49209343,0,10889035741470030830827987437816582766592,{524287,1048447,2025103,2473453,13394431,49209343})
private abbrev s13050 : State := (16777183,0,83076749736557242056487941267521536,{6007,26161,1048447,2025103,2473453,16777183})
private abbrev s13051 : State := (2096893,0,162259276829213363391578010288128,{23,5503,6007,26161,524287,1236727,2096893})
private abbrev s13052 : State := (2473453,0,324518553658426726783156020576256,{23,5503,6007,26161,524287,2096893,2473453})
private abbrev s13053 : State := (13394431,0,166153499473114484112975882535043072,{23,5503,6007,524287,2096893,2473453,13394431})
private abbrev s13054 : State := (16777183,0,5316911983139663491615228241121378304,{23,5503,6007,2096893,2473453,13394431,16777183})
private abbrev s13055 : State := (49209343,0,43556142965880123323311949751266331066368,{23,5503,2096893,2473453,13394431,16777183,49209343})
private abbrev s13056 : State := (66113041,0,10633823966279326983230456482242756608,{23,2096893,2473453,13394431,16777183,66113041})
private abbrev s13057 : State := (16777183,0,10384593717069655257060992658440192,{23,5503,6007,26161,2096893,2473453,16777183})
private abbrev s13058 : State := (2473453,0,162259276829213363391578010288128,{23,5503,6007,26161,524287,1048447,2473453})
private abbrev s13059 : State := (2025103,0,162259276829213363391578010288128,{6007,26161,154591,524287,1048447,2025103})
private abbrev s13060 : State := (2096893,0,324518553658426726783156020576256,{6007,26161,154591,524287,2025103,2096893})
private abbrev s13061 : State := (1048573,0,158456325028528675187087900672,{23,5503,6007,8191,26161,154591,1048573})
private abbrev s13062 : State := (1236727,0,1267650600228229401496703205376,{23,5503,6007,8191,26161,1048573,1236727})
private abbrev s13063 : State := (2025103,0,20282409603651670423947251286016,{6007,8191,26161,1048573,1236727,2025103})
private abbrev s13064 : State := (2473453,0,40564819207303340847894502572032,{6007,8191,26161,1048573,2025103,2473453})
private abbrev s13065 : State := (13394431,0,20769187434139310514121985316880384,{6007,8191,1048573,2025103,2473453,13394431})
private abbrev s13066 : State := (49209343,0,170141183460469231731687303715884105728,{8191,1048573,2025103,2473453,13394431,49209343})
private abbrev s13067 : State := (2473453,0,2535301200456458802993406410752,{23,5503,6007,8191,26161,1048573,2473453})
private abbrev s13068 : State := (1236727,0,633825300114114700748351602688,{23,5503,6007,8191,26161,524287,1236727})
private abbrev s13069 : State := (2025103,0,10141204801825835211973625643008,{6007,8191,26161,524287,1236727,2025103})
private abbrev s13070 : State := (1048447,0,19342813113834066795298816,{23,5503,6007,26161,154591,1048447})
private abbrev s13071 : State := (1236727,0,154742504910672534362390528,{23,5503,6007,26161,1048447,1236727})
private abbrev s13072 : State := (2025103,0,2475880078570760549798248448,{6007,26161,1048447,1236727,2025103})
private abbrev s13073 : State := (262111,0,151115727451828646838272,{23,4831,5503,6007,26161,262111})
private abbrev s13074 : State := (524221,0,302231454903657293676544,{23,4831,5503,6007,26161,524221})
private abbrev s13075 : State := (524287,0,158456325028528675187087900672,{23,4831,5503,6007,26161,524221,524287})
private abbrev s13076 : State := (1048573,0,316912650057057350374175801344,{23,4831,5503,6007,26161,524221,1048573})
private abbrev s13077 : State := (94207,0,9671406556917033397649408,{103,127,4831,5503,6007,8191,94207})
private abbrev s13078 : State := (131071,0,1267650600228229401496703205376,{103,127,4831,5503,6007,8191,94207,131071})
private abbrev s13079 : State := (154591,0,40564819207303340847894502572032,{103,127,5503,6007,8191,94207,131071,154591})
private abbrev s13080 : State := (210943,0,83076749736557242056487941267521536,{127,5503,6007,8191,94207,131071,154591,210943})
private abbrev s13081 : State := (131071,0,309485009821345068724781056,{23,103,127,4831,5503,6007,8191,131071})
private abbrev s13082 : State := (9661,0,576460752303423488,{23,103,127,5503,6007,9661})
private abbrev s13083 : State := (13183,0,73786976294838206464,{23,127,5503,6007,9661,13183})
private abbrev s13084 : State := (26161,0,1152921504606846976,{23,5503,6007,9661,26161})
private abbrev s13085 : State := (52321,0,2305843009213693952,{23,5503,6007,9661,52321})
private abbrev s13086 : State := (94207,0,9444732965739290427392,{5503,6007,9661,52321,94207})
private abbrev s13087 : State := (131071,0,1237940039285380274899124224,{5503,6007,9661,52321,94207,131071})
private abbrev s13088 : State := (524287,0,4951760157141521099596496896,{5503,6007,9661,52321,94207,524287})
private abbrev s13089 : State := (1674271,0,302231454903657293676544,{5503,6007,9661,94207,1674271})
private abbrev s13090 : State := (6697087,0,1208925819614629174706176,{5503,6007,9661,94207,6697087})
private abbrev s13091 : State := (26788351,0,4835703278458516698824704,{5503,6007,9661,94207,26788351})
private abbrev s13092 : State := (49209343,0,77371252455336267181195264,{5503,9661,52321,94207,49209343})
private abbrev s13093 : State := (66113041,0,18889465931478580854784,{9661,52321,94207,66113041})
private abbrev s13094 : State := (116067253,0,18889465931478580854784,{5503,52321,94207,116067253})
private abbrev s13095 : State := (1036842241,0,37778931862957161709568,{52321,116067253,1036842241})
private abbrev s13096 : State := (2147483647,0,40564819207303340847894502572032,{5503,52321,94207,116067253,2147483647})
private abbrev s13097 : State := (2885156863,0,9903520314283042199192993792,{52321,94207,116067253,2885156863})
private abbrev s13098 : State := (6857818111,0,2475880078570760549798248448,{5503,94207,116067253,6857818111})
private abbrev s13099 : State := (27431272447,0,9903520314283042199192993792,{5503,94207,116067253,27431272447})
private abbrev s13100 : State := (131071,0,302231454903657293676544,{23,5503,6007,9661,52321,131071})
private abbrev s13101 : State := (524287,0,158456325028528675187087900672,{23,5503,6007,9661,52321,131071,524287})
private abbrev s13102 : State := (1048573,0,316912650057057350374175801344,{23,5503,6007,9661,52321,131071,1048573})
private abbrev s13103 : State := (1674271,0,10141204801825835211973625643008,{23,5503,6007,9661,131071,1048573,1674271})
private abbrev s13104 : State := (2025103,0,5070602400912917605986812821504,{6007,9661,52321,131071,1048573,2025103})
private abbrev s13105 : State := (3555247,0,5070602400912917605986812821504,{5503,6007,52321,131071,1048573,3555247})
private abbrev s13106 : State := (4194271,0,10141204801825835211973625643008,{23,5503,6007,9661,52321,1048573,4194271})
private abbrev s13107 : State := (4813531,0,1267650600228229401496703205376,{5503,6007,9661,131071,1048573,4813531})
private abbrev s13108 : State := (6697087,0,40564819207303340847894502572032,{23,5503,6007,9661,131071,1048573,6697087})
private abbrev s13109 : State := (12058531,0,1267650600228229401496703205376,{5503,6007,9661,52321,1048573,12058531})
private abbrev s13110 : State := (26788351,0,649037107316853453566312041152512,{5503,6007,9661,1048573,12058531,26788351})
private abbrev s13111 : State := (49209343,0,5316911983139663491615228241121378304,{5503,9661,1048573,12058531,26788351,49209343})
private abbrev s13112 : State := (66113041,0,1298074214633706907132624082305024,{9661,1048573,12058531,26788351,66113041})
private abbrev s13113 : State := (116067253,0,1298074214633706907132624082305024,{5503,1048573,12058531,26788351,116067253})
private abbrev s13114 : State := (2147477503,0,2658455991569831745807614120560689152,{5503,12058531,26788351,116067253,2147477503})
private abbrev s13115 : State := (49209343,0,10384593717069655257060992658440192,{5503,9661,52321,1048573,12058531,49209343})
private abbrev s13116 : State := (26788351,0,162259276829213363391578010288128,{23,5503,6007,9661,131071,1048573,26788351})
private abbrev s13117 : State := (1674271,0,5070602400912917605986812821504,{23,5503,6007,9661,131071,524287,1674271})
private abbrev s13118 : State := (2025103,0,81129638414606681695789005144064,{6007,9661,131071,524287,1674271,2025103})
private abbrev s13119 : State := (3555247,0,81129638414606681695789005144064,{5503,6007,131071,524287,1674271,3555247})
private abbrev s13120 : State := (4194271,0,2596148429267413814265248164610048,{5503,6007,524287,1674271,3555247,4194271})
private abbrev s13121 : State := (16777183,0,2596148429267413814265248164610048,{5503,6007,131071,1674271,3555247,16777183})
private abbrev s13122 : State := (4194271,0,162259276829213363391578010288128,{23,5503,6007,9661,524287,1674271,4194271})
private abbrev s13123 : State := (16777183,0,5192296858534827628530496329220096,{23,5503,6007,9661,1674271,4194271,16777183})
private abbrev s13124 : State := (2025103,0,2535301200456458802993406410752,{6007,9661,52321,131071,524287,2025103})
private abbrev s13125 : State := (4194271,0,81129638414606681695789005144064,{6007,9661,52321,524287,2025103,4194271})
private abbrev s13126 : State := (6697087,0,10384593717069655257060992658440192,{6007,9661,524287,2025103,4194271,6697087})
private abbrev s13127 : State := (16777183,0,332306998946228968225951765070086144,{6007,9661,2025103,4194271,6697087,16777183})
private abbrev s13128 : State := (3555247,0,2535301200456458802993406410752,{5503,6007,52321,131071,524287,3555247})
private abbrev s13129 : State := (4194271,0,81129638414606681695789005144064,{5503,6007,52321,524287,3555247,4194271})
private abbrev s13130 : State := (4194271,0,5070602400912917605986812821504,{23,5503,6007,9661,52321,524287,4194271})
private abbrev s13131 : State := (1674271,0,9671406556917033397649408,{23,5503,6007,9661,131071,1674271})
private abbrev s13132 : State := (94207,0,4722366482869645213696,{5503,6007,9661,26161,94207})
private abbrev s13133 : State := (131071,0,618970019642690137449562112,{5503,6007,9661,26161,94207,131071})
private abbrev s13134 : State := (13183,0,36893488147419103232,{23,127,4831,5503,6007,13183})
private abbrev s13135 : State := (8191,0,295147905179352825856,{23,103,127,751,4831,5503,8191})
private abbrev s13136 : State := (9661,0,590295810358705651712,{23,103,127,751,5503,8191,9661})
private abbrev s13137 : State := (13183,0,75557863725914323419136,{23,127,751,5503,8191,9661,13183})
private abbrev s13138 : State := (16381,0,151115727451828646838272,{23,127,751,5503,9661,13183,16381})
private abbrev s13139 : State := (94207,0,309485009821345068724781056,{127,751,5503,8191,9661,13183,94207})
private abbrev s13140 : State := (131071,0,40564819207303340847894502572032,{127,751,5503,8191,9661,13183,94207,131071})
private abbrev s13141 : State := (190753,0,81129638414606681695789005144064,{5503,8191,9661,13183,94207,131071,190753})
private abbrev s13142 : State := (262111,0,2596148429267413814265248164610048,{5503,9661,13183,94207,131071,190753,262111})
private abbrev s13143 : State := (524221,0,5192296858534827628530496329220096,{5503,9661,13183,94207,131071,190753,524221})
private abbrev s13144 : State := (131071,0,9903520314283042199192993792,{23,127,751,5503,8191,9661,13183,131071})
private abbrev s13145 : State := (16381,0,1180591620717411303424,{23,103,127,751,5503,9661,16381})
private abbrev s13146 : State := (26161,0,2361183241434822606848,{23,751,5503,9661,16381,26161})
private abbrev s13147 : State := (52321,0,4722366482869645213696,{23,751,5503,9661,16381,52321})
private abbrev s13148 : State := (94207,0,9671406556917033397649408,{751,5503,9661,16381,26161,94207})
private abbrev s13149 : State := (131071,0,1267650600228229401496703205376,{751,5503,9661,16381,26161,94207,131071})
private abbrev s13150 : State := (524287,0,5070602400912917605986812821504,{751,5503,9661,16381,26161,94207,524287})
private abbrev s13151 : State := (1048573,0,10141204801825835211973625643008,{751,5503,9661,16381,26161,94207,1048573})
private abbrev s13152 : State := (6152191,0,41538374868278621028243970633760768,{5503,9661,16381,26161,94207,524287,6152191})
private abbrev s13153 : State := (13394431,0,21267647932558653966460912964485513216,{5503,9661,16381,94207,524287,6152191,13394431})
private abbrev s13154 : State := (131071,0,309485009821345068724781056,{23,751,5503,9661,16381,26161,131071})
private abbrev s13155 : State := (524287,0,162259276829213363391578010288128,{23,751,5503,9661,16381,26161,131071,524287})
private abbrev s13156 : State := (1048573,0,324518553658426726783156020576256,{23,751,5503,9661,16381,26161,131071,1048573})
private abbrev s13157 : State := (94207,0,4835703278458516698824704,{103,127,751,5503,9661,16381,94207})
private abbrev s13158 : State := (131071,0,633825300114114700748351602688,{103,127,751,5503,9661,16381,94207,131071})
private abbrev s13159 : State := (26161,0,1180591620717411303424,{23,751,5503,8191,9661,26161})
private abbrev s13160 : State := (52321,0,2361183241434822606848,{23,751,5503,8191,9661,52321})
private abbrev s13161 : State := (13183,0,37778931862957161709568,{23,127,751,4831,5503,8191,13183})
private abbrev s13162 : State := (16381,0,75557863725914323419136,{23,127,751,4831,5503,13183,16381})
private abbrev s13163 : State := (16381,0,590295810358705651712,{23,103,127,751,4831,5503,16381})
private abbrev s13164 : State := (9661,0,72057594037927936,{23,103,127,751,5503,9661})
private abbrev s13165 : State := (6007,0,2251799813685248,{23,43,103,127,4831,6007})
private abbrev s13166 : State := (8191,0,18446744073709551616,{23,43,103,127,4831,6007,8191})
private abbrev s13167 : State := (9661,0,36893488147419103232,{23,43,103,127,6007,8191,9661})
private abbrev s13168 : State := (13183,0,4722366482869645213696,{23,43,127,6007,8191,9661,13183})
private abbrev s13169 : State := (15823,0,75557863725914323419136,{127,6007,8191,9661,13183,15823})
private abbrev s13170 : State := (16381,0,9444732965739290427392,{23,43,127,6007,9661,13183,16381})
private abbrev s13171 : State := (94207,0,19342813113834066795298816,{43,127,6007,8191,9661,13183,94207})
private abbrev s13172 : State := (15823,0,590295810358705651712,{103,127,6007,8191,9661,15823})
private abbrev s13173 : State := (16381,0,1180591620717411303424,{103,127,6007,9661,15823,16381})
private abbrev s13174 : State := (26161,0,2361183241434822606848,{6007,9661,15823,16381,26161})
private abbrev s13175 : State := (126583,0,9444732965739290427392,{103,127,6007,9661,16381,126583})
private abbrev s13176 : State := (131071,0,154742504910672534362390528,{103,127,6007,9661,15823,16381,131071})
private abbrev s13177 : State := (210943,0,2417851639229258349412352,{127,6007,9661,15823,16381,210943})
private abbrev s13178 : State := (524287,0,618970019642690137449562112,{103,127,6007,9661,15823,16381,524287})
private abbrev s13179 : State := (1048573,0,1237940039285380274899124224,{103,127,6007,9661,15823,16381,1048573})
private abbrev s13180 : State := (1237441,0,2475880078570760549798248448,{127,9661,15823,16381,1048573,1237441})
private abbrev s13181 : State := (1237441,0,1237940039285380274899124224,{127,9661,15823,16381,524287,1237441})
private abbrev s13182 : State := (2474881,0,2475880078570760549798248448,{127,9661,15823,16381,524287,2474881})
private abbrev s13183 : State := (16777183,0,79228162514264337593543950336,{127,9661,15823,16381,2474881,16777183})
private abbrev s13184 : State := (26161,0,1180591620717411303424,{6007,8191,9661,15823,26161})
private abbrev s13185 : State := (52321,0,2361183241434822606848,{6007,8191,9661,15823,52321})
private abbrev s13186 : State := (126583,0,18889465931478580854784,{6007,8191,9661,52321,126583})
private abbrev s13187 : State := (131071,0,309485009821345068724781056,{6007,8191,9661,15823,52321,131071})
private abbrev s13188 : State := (262111,0,75557863725914323419136,{6007,9661,15823,52321,262111})
private abbrev s13189 : State := (524221,0,151115727451828646838272,{6007,9661,15823,52321,524221})
private abbrev s13190 : State := (524287,0,79228162514264337593543950336,{6007,9661,15823,52321,524221,524287})
private abbrev s13191 : State := (1674271,0,4835703278458516698824704,{6007,9661,15823,524221,1674271})
private abbrev s13192 : State := (524287,0,39614081257132168796771975168,{6007,9661,15823,52321,262111,524287})
private abbrev s13193 : State := (1048573,0,79228162514264337593543950336,{6007,9661,15823,52321,262111,1048573})
private abbrev s13194 : State := (1674271,0,2535301200456458802993406410752,{6007,9661,15823,262111,1048573,1674271})
private abbrev s13195 : State := (6697087,0,10141204801825835211973625643008,{6007,9661,15823,262111,1048573,6697087})
private abbrev s13196 : State := (1674271,0,1267650600228229401496703205376,{6007,9661,15823,262111,524287,1674271})
private abbrev s13197 : State := (524287,0,1237940039285380274899124224,{6007,8191,9661,15823,52321,524287})
private abbrev s13198 : State := (1048447,0,158456325028528675187087900672,{6007,9661,15823,52321,524287,1048447})
private abbrev s13199 : State := (1048573,0,316912650057057350374175801344,{6007,9661,15823,52321,1048447,1048573})
private abbrev s13200 : State := (126583,0,9444732965739290427392,{6007,8191,9661,26161,126583})
private abbrev s13201 : State := (131071,0,1237940039285380274899124224,{6007,8191,9661,26161,126583,131071})
private abbrev s13202 : State := (262111,0,39614081257132168796771975168,{6007,9661,26161,126583,131071,262111})
private abbrev s13203 : State := (524221,0,79228162514264337593543950336,{6007,9661,26161,126583,131071,524221})
private abbrev s13204 : State := (524287,0,41538374868278621028243970633760768,{6007,9661,26161,126583,131071,524221,524287})
private abbrev s13205 : State := (1012663,0,332306998946228968225951765070086144,{6007,9661,26161,131071,524221,524287,1012663})
private abbrev s13206 : State := (1048573,0,664613997892457936451903530140172288,{6007,9661,26161,131071,524221,1012663,1048573})
private abbrev s13207 : State := (524287,0,20769187434139310514121985316880384,{6007,9661,26161,126583,131071,262111,524287})
private abbrev s13208 : State := (1012663,0,166153499473114484112975882535043072,{6007,9661,26161,131071,262111,524287,1012663})
private abbrev s13209 : State := (131071,0,154742504910672534362390528,{6007,8191,9661,15823,26161,131071})
private abbrev s13210 : State := (16381,0,73786976294838206464,{23,43,103,127,6007,9661,16381})
private abbrev s13211 : State := (26161,0,147573952589676412928,{23,43,6007,9661,16381,26161})
private abbrev s13212 : State := (52321,0,295147905179352825856,{23,43,6007,9661,16381,52321})
private abbrev s13213 : State := (94207,0,1208925819614629174706176,{43,6007,9661,16381,52321,94207})
private abbrev s13214 : State := (131071,0,38685626227668133590597632,{23,43,6007,9661,16381,52321,131071})
private abbrev s13215 : State := (524287,0,20282409603651670423947251286016,{23,43,6007,9661,16381,52321,131071,524287})
private abbrev s13216 : State := (1674271,0,1237940039285380274899124224,{23,43,6007,9661,16381,131071,1674271})
private abbrev s13217 : State := (3555247,0,19807040628566084398385987584,{43,6007,16381,131071,1674271,3555247})
private abbrev s13218 : State := (94207,0,604462909807314587353088,{43,6007,9661,16381,26161,94207})
private abbrev s13219 : State := (131071,0,79228162514264337593543950336,{43,6007,9661,16381,26161,94207,131071})
private abbrev s13220 : State := (26161,0,73786976294838206464,{23,43,6007,8191,9661,26161})
private abbrev s13221 : State := (52321,0,147573952589676412928,{23,43,6007,8191,9661,52321})
private abbrev s13222 : State := (13183,0,2361183241434822606848,{23,43,127,4831,6007,8191,13183})
private abbrev s13223 : State := (15823,0,37778931862957161709568,{127,4831,6007,8191,13183,15823})
private abbrev s13224 : State := (16381,0,75557863725914323419136,{127,4831,6007,13183,15823,16381})
private abbrev s13225 : State := (126583,0,604462909807314587353088,{127,4831,6007,13183,16381,126583})
private abbrev s13226 : State := (131071,0,79228162514264337593543950336,{127,4831,6007,13183,16381,126583,131071})
private abbrev s13227 : State := (154591,0,2535301200456458802993406410752,{127,6007,13183,16381,126583,131071,154591})
private abbrev s13228 : State := (524287,0,1329227995784915872903807060280344576,{127,6007,13183,16381,126583,131071,154591,524287})
private abbrev s13229 : State := (131071,0,9903520314283042199192993792,{127,4831,6007,13183,15823,16381,131071})
private abbrev s13230 : State := (16381,0,4722366482869645213696,{23,43,127,4831,6007,13183,16381})
private abbrev s13231 : State := (15823,0,295147905179352825856,{103,127,4831,6007,8191,15823})
private abbrev s13232 : State := (16381,0,590295810358705651712,{103,127,4831,6007,15823,16381})
private abbrev s13233 : State := (26161,0,1180591620717411303424,{4831,6007,15823,16381,26161})
private abbrev s13234 : State := (52321,0,2361183241434822606848,{4831,6007,15823,16381,52321})
private abbrev s13235 : State := (126583,0,18889465931478580854784,{4831,6007,16381,52321,126583})
private abbrev s13236 : State := (16381,0,36893488147419103232,{23,43,103,127,4831,6007,16381})
private abbrev s13237 : State := (9661,0,4503599627370496,{23,43,103,127,6007,9661})
private abbrev s13238 : State := (13183,0,576460752303423488,{23,43,127,6007,9661,13183})
private abbrev s13239 : State := (8191,0,2305843009213693952,{23,43,103,127,751,4831,8191})
private abbrev s13240 : State := (9661,0,4611686018427387904,{23,43,103,127,751,8191,9661})
private abbrev s13241 : State := (13183,0,590295810358705651712,{23,43,127,751,8191,9661,13183})
private abbrev s13242 : State := (15823,0,9444732965739290427392,{127,751,8191,9661,13183,15823})
private abbrev s13243 : State := (16381,0,18889465931478580854784,{127,751,9661,13183,15823,16381})
private abbrev s13244 : State := (15823,0,73786976294838206464,{103,127,751,8191,9661,15823})
private abbrev s13245 : State := (16381,0,147573952589676412928,{103,127,751,9661,15823,16381})
private abbrev s13246 : State := (13183,0,295147905179352825856,{23,43,127,751,4831,8191,13183})
private abbrev s13247 : State := (5503,0,1125899906842624,{23,103,127,151,751,5503})
private abbrev s13248 : State := (6007,0,9007199254740992,{23,103,127,151,5503,6007})
private abbrev s13249 : State := (8191,0,73786976294838206464,{23,103,127,151,5503,6007,8191})
private abbrev s13250 : State := (13183,0,9444732965739290427392,{23,127,151,5503,6007,8191,13183})
private abbrev s13251 : State := (6007,0,70368744177664,{23,43,103,127,151,6007})
private abbrev s13252 : State := (8191,0,576460752303423488,{23,43,103,127,151,6007,8191})
private abbrev s13253 : State := (823,0,4398046511104,{23,43,47,127,151,823})
private abbrev s13254 : State := (1471,0,281474976710656,{43,47,127,151,823,1471})
private abbrev s13255 : State := (4831,0,9007199254740992,{43,47,127,823,1471,4831})
private abbrev s13256 : State := (5503,0,36028797018963968,{47,127,151,823,1471,5503})
private abbrev s13257 : State := (8191,0,2305843009213693952,{43,47,127,151,823,1471,8191})
private abbrev s13258 : State := (16381,0,4611686018427387904,{43,47,127,151,823,1471,16381})
private abbrev s13259 : State := (28387,0,9223372036854775808,{43,127,823,1471,8191,28387})
private abbrev s13260 : State := (56773,0,18446744073709551616,{43,127,823,1471,8191,56773})
private abbrev s13261 : State := (131071,0,1208925819614629174706176,{43,127,823,1471,8191,28387,131071})
private abbrev s13262 : State := (262111,0,295147905179352825856,{43,127,823,1471,28387,262111})
private abbrev s13263 : State := (283111,0,2361183241434822606848,{127,1471,28387,262111,283111})
private abbrev s13264 : State := (524221,0,590295810358705651712,{43,127,823,1471,28387,524221})
private abbrev s13265 : State := (524287,0,309485009821345068724781056,{43,127,823,1471,28387,524221,524287})
private abbrev s13266 : State := (699007,0,75557863725914323419136,{823,1471,28387,524221,699007})
private abbrev s13267 : State := (1132447,0,18889465931478580854784,{127,1471,28387,524221,1132447})
private abbrev s13268 : State := (1685503,0,1208925819614629174706176,{43,127,1471,28387,524221,1685503})
private abbrev s13269 : State := (5978143,0,18889465931478580854784,{43,823,28387,524221,5978143})
private abbrev s13270 : State := (7210297,0,1180591620717411303424,{43,823,1471,524221,7210297})
private abbrev s13271 : State := (8096383,0,151115727451828646838272,{823,524221,7210297,8096383})
private abbrev s13272 : State := (9685063,0,9444732965739290427392,{43,524221,7210297,9685063})
private abbrev s13273 : State := (8096383,0,75557863725914323419136,{127,823,28387,524221,8096383})
private abbrev s13274 : State := (9685063,0,4722366482869645213696,{43,127,28387,524221,9685063})
private abbrev s13275 : State := (11184127,0,1208925819614629174706176,{823,1471,28387,524221,11184127})
private abbrev s13276 : State := (12050431,0,9903520314283042199192993792,{823,28387,524221,11184127,12050431})
private abbrev s13277 : State := (22368253,0,19807040628566084398385987584,{823,28387,524221,12050431,22368253})
private abbrev s13278 : State := (524287,0,154742504910672534362390528,{43,127,823,1471,28387,262111,524287})
private abbrev s13279 : State := (699007,0,19807040628566084398385987584,{823,1471,28387,262111,524287,699007})
private abbrev s13280 : State := (1048573,0,309485009821345068724781056,{43,127,823,1471,28387,262111,1048573})
private abbrev s13281 : State := (1132447,0,4951760157141521099596496896,{127,1471,28387,262111,524287,1132447})
private abbrev s13282 : State := (1685503,0,316912650057057350374175801344,{43,127,1471,28387,262111,524287,1685503})
private abbrev s13283 : State := (5978143,0,4951760157141521099596496896,{43,823,28387,262111,524287,5978143})
private abbrev s13284 : State := (16777183,0,158456325028528675187087900672,{43,823,28387,262111,5978143,16777183})
private abbrev s13285 : State := (7210297,0,309485009821345068724781056,{43,823,1471,262111,524287,7210297})
private abbrev s13286 : State := (8096383,0,39614081257132168796771975168,{823,262111,524287,7210297,8096383})
private abbrev s13287 : State := (16777183,0,1267650600228229401496703205376,{823,262111,7210297,8096383,16777183})
private abbrev s13288 : State := (9685063,0,2475880078570760549798248448,{43,262111,524287,7210297,9685063})
private abbrev s13289 : State := (16777183,0,79228162514264337593543950336,{43,262111,7210297,9685063,16777183})
private abbrev s13290 : State := (12050431,0,2535301200456458802993406410752,{43,823,262111,524287,7210297,12050431})
private abbrev s13291 : State := (16777183,0,81129638414606681695789005144064,{43,823,262111,7210297,12050431,16777183})
private abbrev s13292 : State := (24100861,0,162259276829213363391578010288128,{43,823,262111,7210297,16777183,24100861})
private abbrev s13293 : State := (90166183,0,1298074214633706907132624082305024,{823,7210297,16777183,24100861,90166183})
private abbrev s13294 : State := (721329463,0,10384593717069655257060992658440192,{823,7210297,16777183,24100861,721329463})
private abbrev s13295 : State := (24100861,0,5070602400912917605986812821504,{43,823,262111,524287,7210297,24100861})
private abbrev s13296 : State := (8096383,0,19807040628566084398385987584,{127,823,28387,262111,524287,8096383})
private abbrev s13297 : State := (9685063,0,1237940039285380274899124224,{43,127,28387,262111,524287,9685063})
private abbrev s13298 : State := (11184127,0,2535301200456458802993406410752,{28387,262111,524287,9685063,11184127})
private abbrev s13299 : State := (16777183,0,81129638414606681695789005144064,{28387,262111,9685063,11184127,16777183})
private abbrev s13300 : State := (22368253,0,162259276829213363391578010288128,{28387,262111,9685063,16777183,22368253})
private abbrev s13301 : State := (11184127,0,316912650057057350374175801344,{823,1471,28387,262111,524287,11184127})
private abbrev s13302 : State := (12050431,0,2596148429267413814265248164610048,{823,28387,262111,524287,11184127,12050431})
private abbrev s13303 : State := (16777183,0,83076749736557242056487941267521536,{823,28387,262111,11184127,12050431,16777183})
private abbrev s13304 : State := (22368253,0,166153499473114484112975882535043072,{823,28387,262111,12050431,16777183,22368253})
private abbrev s13305 : State := (24100861,0,332306998946228968225951765070086144,{823,28387,262111,16777183,22368253,24100861})
private abbrev s13306 : State := (22368253,0,5192296858534827628530496329220096,{823,28387,262111,524287,12050431,22368253})
private abbrev s13307 : State := (16777183,0,10141204801825835211973625643008,{823,1471,28387,262111,11184127,16777183})
private abbrev s13308 : State := (699007,0,37778931862957161709568,{823,1471,28387,262111,699007})
private abbrev s13309 : State := (1685503,0,77371252455336267181195264,{1471,28387,262111,699007,1685503})
private abbrev s13310 : State := (12050431,0,633825300114114700748351602688,{28387,262111,699007,1685503,12050431})
private abbrev s13311 : State := (22368223,0,20282409603651670423947251286016,{28387,262111,1685503,12050431,22368223})
private abbrev s13312 : State := (24100861,0,40564819207303340847894502572032,{28387,262111,1685503,22368223,24100861})
private abbrev s13313 : State := (1132447,0,9444732965739290427392,{127,1471,28387,262111,1132447})
private abbrev s13314 : State := (283111,0,73786976294838206464,{127,1471,8191,28387,283111})
private abbrev s13315 : State := (524287,0,38685626227668133590597632,{127,1471,8191,28387,283111,524287})
private abbrev s13316 : State := (1048447,0,4951760157141521099596496896,{127,1471,28387,283111,524287,1048447})
private abbrev s13317 : State := (1048573,0,77371252455336267181195264,{127,1471,8191,28387,283111,1048573})
private abbrev s13318 : State := (5978143,0,1237940039285380274899124224,{8191,28387,283111,524287,5978143})
private abbrev s13319 : State := (7210297,0,77371252455336267181195264,{1471,8191,283111,524287,7210297})
private abbrev s13320 : State := (9059551,0,2475880078570760549798248448,{1471,8191,524287,7210297,9059551})
private abbrev s13321 : State := (1048447,0,9444732965739290427392,{127,1471,28387,283111,1048447})
private abbrev s13322 : State := (2096893,0,18889465931478580854784,{127,1471,28387,283111,2096893})
private abbrev s13323 : State := (524287,0,4835703278458516698824704,{43,127,823,1471,8191,28387,524287})
private abbrev s13324 : State := (699007,0,618970019642690137449562112,{823,1471,8191,28387,524287,699007})
private abbrev s13325 : State := (1048447,0,79228162514264337593543950336,{823,1471,28387,524287,699007,1048447})
private abbrev s13326 : State := (1048573,0,158456325028528675187087900672,{823,1471,28387,699007,1048447,1048573})
private abbrev s13327 : State := (1685503,0,324518553658426726783156020576256,{1471,28387,699007,1048447,1048573,1685503})
private abbrev s13328 : State := (2096893,0,649037107316853453566312041152512,{1471,28387,699007,1048573,1685503,2096893})
private abbrev s13329 : State := (12050431,0,2658455991569831745807614120560689152,{28387,699007,1048447,1048573,1685503,12050431})
private abbrev s13330 : State := (22368223,0,85070591730234615865843651857942052864,{28387,1048447,1048573,1685503,12050431,22368223})
private abbrev s13331 : State := (24100861,0,170141183460469231731687303715884105728,{28387,1048447,1048573,1685503,22368223,24100861})
private abbrev s13332 : State := (2096893,0,316912650057057350374175801344,{823,1471,28387,699007,1048573,2096893})
private abbrev s13333 : State := (9685063,0,2535301200456458802993406410752,{28387,699007,1048573,2096893,9685063})
private abbrev s13334 : State := (1685503,0,162259276829213363391578010288128,{1471,28387,524287,699007,1048447,1685503})
private abbrev s13335 : State := (2096893,0,324518553658426726783156020576256,{1471,28387,524287,699007,1685503,2096893})
private abbrev s13336 : State := (1048573,0,1237940039285380274899124224,{823,1471,8191,28387,699007,1048573})
private abbrev s13337 : State := (1048447,0,618970019642690137449562112,{43,127,823,1471,28387,524287,1048447})
private abbrev s13338 : State := (1048573,0,1237940039285380274899124224,{43,127,823,1471,28387,1048447,1048573})
private abbrev s13339 : State := (1132447,0,39614081257132168796771975168,{127,1471,28387,1048447,1048573,1132447})
private abbrev s13340 : State := (2096893,0,79228162514264337593543950336,{127,1471,28387,1048573,1132447,2096893})
private abbrev s13341 : State := (1685503,0,2535301200456458802993406410752,{43,127,1471,28387,1048447,1048573,1685503})
private abbrev s13342 : State := (1132447,0,19807040628566084398385987584,{127,1471,28387,524287,1048447,1132447})
private abbrev s13343 : State := (1048573,0,9671406556917033397649408,{43,127,823,1471,8191,28387,1048573})
private abbrev s13344 : State := (699007,0,1180591620717411303424,{823,1471,8191,28387,699007})
private abbrev s13345 : State := (131071,0,302231454903657293676544,{43,47,127,151,823,1471,8191,131071})
private abbrev s13346 : State := (2161,0,8796093022208,{43,127,151,823,2161})
private abbrev s13347 : State := (4831,0,281474976710656,{43,127,823,2161,4831})
private abbrev s13348 : State := (5503,0,36028797018963968,{127,823,2161,4831,5503})
private abbrev s13349 : State := (8191,0,2305843009213693952,{43,127,823,2161,4831,8191})
private abbrev s13350 : State := (9661,0,4611686018427387904,{43,127,823,2161,8191,9661})
private abbrev s13351 : State := (16381,0,4611686018427387904,{43,127,823,2161,4831,16381})
private abbrev s13352 : State := (69151,0,73786976294838206464,{43,127,823,4831,8191,69151})
private abbrev s13353 : State := (131071,0,9671406556917033397649408,{43,127,823,4831,8191,69151,131071})
private abbrev s13354 : State := (154591,0,309485009821345068724781056,{43,127,823,8191,69151,131071,154591})
private abbrev s13355 : State := (262111,0,9903520314283042199192993792,{43,127,823,69151,131071,154591,262111})
private abbrev s13356 : State := (283111,0,79228162514264337593543950336,{127,69151,131071,154591,262111,283111})
private abbrev s13357 : State := (524221,0,158456325028528675187087900672,{127,69151,131071,154591,283111,524221})
private abbrev s13358 : State := (524221,0,19807040628566084398385987584,{43,127,823,69151,131071,154591,524221})
private abbrev s13359 : State := (154591,0,2361183241434822606848,{43,127,823,8191,69151,154591})
private abbrev s13360 : State := (131071,0,302231454903657293676544,{43,127,823,2161,4831,8191,131071})
private abbrev s13361 : State := (9661,0,562949953421312,{43,127,823,2161,9661})
private abbrev s13362 : State := (5503,0,1125899906842624,{127,151,823,2161,5503})
private abbrev s13363 : State := (8191,0,9223372036854775808,{127,151,823,2161,5503,8191})
private abbrev s13364 : State := (16381,0,18446744073709551616,{127,151,823,2161,5503,16381})
private abbrev s13365 : State := (69151,0,590295810358705651712,{127,151,823,5503,16381,69151})
private abbrev s13366 : State := (131071,0,77371252455336267181195264,{127,151,823,5503,16381,69151,131071})
private abbrev s13367 : State := (524287,0,309485009821345068724781056,{127,151,823,5503,16381,69151,524287})
private abbrev s13368 : State := (553207,0,4722366482869645213696,{127,151,823,5503,16381,553207})
private abbrev s13369 : State := (994183,0,4722366482869645213696,{127,5503,16381,69151,994183})
private abbrev s13370 : State := (1397761,0,9444732965739290427392,{16381,69151,994183,1397761})
private abbrev s13371 : State := (2212831,0,151115727451828646838272,{127,5503,16381,994183,2212831})
private abbrev s13372 : State := (17564353,0,9444732965739290427392,{5503,16381,994183,17564353})
private abbrev s13373 : State := (33548287,0,9671406556917033397649408,{127,5503,69151,994183,33548287})
private abbrev s13374 : State := (66572383,0,151115727451828646838272,{5503,69151,994183,66572383})
private abbrev s13375 : State := (127255423,0,604462909807314587353088,{127,5503,16381,69151,127255423})
private abbrev s13376 : State := (1431308287,0,1237940039285380274899124224,{16381,69151,127255423,1431308287})
private abbrev s13377 : State := (2147483647,0,2658455991569831745807614120560689152,{16381,69151,127255423,1431308287,2147483647})
private abbrev s13378 : State := (2147483647,0,1298074214633706907132624082305024,{127,5503,16381,69151,127255423,2147483647})
private abbrev s13379 : State := (1397761,0,1180591620717411303424,{151,823,16381,69151,1397761})
private abbrev s13380 : State := (1685503,0,2417851639229258349412352,{151,16381,69151,1397761,1685503})
private abbrev s13381 : State := (2212831,0,37778931862957161709568,{151,823,16381,1397761,2212831})
private abbrev s13382 : State := (2795521,0,2361183241434822606848,{151,823,16381,69151,2795521})
private abbrev s13383 : State := (1685503,0,1208925819614629174706176,{127,151,5503,16381,69151,1685503})
private abbrev s13384 : State := (2212831,0,38685626227668133590597632,{127,151,5503,16381,1685503,2212831})
private abbrev s13385 : State := (6647623,0,9671406556917033397649408,{127,16381,69151,1685503,6647623})
private abbrev s13386 : State := (2212831,0,18889465931478580854784,{127,151,823,5503,16381,2212831})
private abbrev s13387 : State := (131071,0,2417851639229258349412352,{127,151,823,2161,5503,16381,131071})
private abbrev s13388 : State := (524287,0,1267650600228229401496703205376,{127,151,823,2161,5503,16381,131071,524287})
private abbrev s13389 : State := (548893,0,2535301200456458802993406410752,{151,823,5503,16381,131071,524287,548893})
private abbrev s13390 : State := (994183,0,20282409603651670423947251286016,{5503,16381,131071,524287,548893,994183})
private abbrev s13391 : State := (1048573,0,5070602400912917605986812821504,{151,823,5503,16381,131071,548893,1048573})
private abbrev s13392 : State := (652621,0,2535301200456458802993406410752,{127,823,5503,16381,131071,524287,652621})
private abbrev s13393 : State := (1048573,0,5070602400912917605986812821504,{127,823,5503,16381,131071,652621,1048573})
private abbrev s13394 : State := (994183,0,10141204801825835211973625643008,{127,2161,5503,16381,131071,524287,994183})
private abbrev s13395 : State := (4831,0,140737488355328,{23,43,47,127,823,4831})
private abbrev s13396 : State := (5503,0,18014398509481984,{23,47,127,823,4831,5503})
private abbrev s13397 : State := (8191,0,147573952589676412928,{23,47,127,823,4831,5503,8191})
private abbrev s13398 : State := (8647,0,1180591620717411303424,{127,823,4831,5503,8191,8647})
private abbrev s13399 : State := (9661,0,2361183241434822606848,{127,823,5503,8191,8647,9661})
private abbrev s13400 : State := (16381,0,4722366482869645213696,{127,823,5503,8647,9661,16381})
private abbrev s13401 : State := (17293,0,9444732965739290427392,{127,823,5503,9661,16381,17293})
private abbrev s13402 : State := (17293,0,4722366482869645213696,{127,823,5503,8191,9661,17293})
private abbrev s13403 : State := (16381,0,2361183241434822606848,{127,823,4831,5503,8647,16381})
private abbrev s13404 : State := (9661,0,295147905179352825856,{23,47,127,823,5503,8191,9661})
private abbrev s13405 : State := (8647,0,144115188075855872,{127,823,4831,5503,8647})
private abbrev s13406 : State := (9661,0,288230376151711744,{127,823,5503,8647,9661})
private abbrev s13407 : State := (8191,0,1152921504606846976,{23,43,47,127,823,4831,8191})
private abbrev s13408 : State := (8647,0,9223372036854775808,{43,127,823,4831,8191,8647})
private abbrev s13409 : State := (9661,0,18446744073709551616,{43,127,823,8191,8647,9661})
private abbrev s13410 : State := (5503,0,562949953421312,{23,47,127,151,823,5503})
private abbrev s13411 : State := (1471,0,35184372088832,{43,47,103,127,151,1471})
private abbrev s13412 : State := (2161,0,1099511627776,{43,103,127,151,2161})
private abbrev s13413 : State := (367,0,1099511627776,{19,43,47,103,127,367})
private abbrev s13414 : State := (607,0,35184372088832,{43,47,103,127,367,607})
private abbrev s13415 : State := (733,0,70368744177664,{43,47,103,127,607,733})
private abbrev s13416 : State := (751,0,1125899906842624,{43,103,127,607,733,751})
private abbrev s13417 : State := (823,0,9007199254740992,{43,127,607,733,751,823})
private abbrev s13418 : State := (1213,0,18014398509481984,{43,127,733,751,823,1213})
private abbrev s13419 : State := (5503,0,1152921504606846976,{127,607,733,751,823,5503})
private abbrev s13420 : State := (6007,0,9223372036854775808,{127,607,733,823,5503,6007})
private abbrev s13421 : State := (8191,0,75557863725914323419136,{127,607,733,823,5503,6007,8191})
private abbrev s13422 : State := (19423,0,295147905179352825856,{127,733,823,5503,6007,19423})
private abbrev s13423 : State := (8191,0,9444732965739290427392,{127,607,733,751,823,5503,8191})
private abbrev s13424 : State := (16381,0,18889465931478580854784,{127,607,733,751,823,5503,16381})
private abbrev s13425 : State := (19423,0,604462909807314587353088,{127,733,751,823,5503,16381,19423})
private abbrev s13426 : State := (131071,0,2475880078570760549798248448,{127,607,733,751,823,5503,16381,131071})
private abbrev s13427 : State := (190753,0,4951760157141521099596496896,{607,733,823,5503,16381,131071,190753})
private abbrev s13428 : State := (524287,0,2596148429267413814265248164610048,{607,733,823,5503,16381,131071,190753,524287})
private abbrev s13429 : State := (1048573,0,5192296858534827628530496329220096,{607,733,823,5503,16381,131071,190753,1048573})
private abbrev s13430 : State := (1685503,0,10633823966279326983230456482242756608,{607,733,5503,16381,131071,190753,1048573,1685503})
private abbrev s13431 : State := (524287,0,1298074214633706907132624082305024,{127,607,733,751,823,5503,16381,131071,524287})
private abbrev s13432 : State := (190753,0,37778931862957161709568,{607,733,823,5503,16381,190753})
private abbrev s13433 : State := (19423,0,302231454903657293676544,{127,733,751,823,5503,8191,19423})
private abbrev s13434 : State := (131071,0,39614081257132168796771975168,{127,733,751,823,5503,8191,19423,131071})
private abbrev s13435 : State := (155383,0,316912650057057350374175801344,{127,733,751,823,5503,8191,131071,155383})
private abbrev s13436 : State := (190753,0,633825300114114700748351602688,{733,823,5503,8191,131071,155383,190753})
private abbrev s13437 : State := (262111,0,20282409603651670423947251286016,{733,823,5503,131071,155383,190753,262111})
private abbrev s13438 : State := (524221,0,40564819207303340847894502572032,{733,823,5503,131071,155383,190753,524221})
private abbrev s13439 : State := (524287,0,21267647932558653966460912964485513216,{733,823,5503,131071,155383,190753,524221,524287})
private abbrev s13440 : State := (1048573,0,42535295865117307932921825928971026432,{733,823,5503,131071,155383,190753,524221,1048573})
private abbrev s13441 : State := (1685503,0,43556142965880123323311949751266331066368,{733,5503,131071,155383,190753,524221,524287,1685503})
private abbrev s13442 : State := (4194271,0,680564733841876926926749214863536422912,{733,823,5503,155383,190753,524221,524287,4194271})
private abbrev s13443 : State := (4826071,0,5444517870735015415413993718908291383296,{5503,155383,190753,524221,524287,4194271,4826071})
private abbrev s13444 : State := (16777183,0,21778071482940061661655974875633165533184,{733,823,5503,155383,190753,524221,4194271,16777183})
private abbrev s13445 : State := (33554167,0,5444517870735015415413993718908291383296,{733,823,5503,155383,190753,524221,524287,33554167})
private abbrev s13446 : State := (227791477,0,1361129467683753853853498429727072845824,{823,5503,190753,524221,524287,4194271,227791477})
private abbrev s13447 : State := (2147483647,0,2923003274661805836407369665432566039311865085952,{823,5503,190753,524221,524287,4194271,227791477,2147483647})
private abbrev s13448 : State := (308868607,0,348449143727040986586495598010130648530944,{5503,155383,190753,524221,524287,4194271,308868607})
private abbrev s13449 : State := (384303103,0,356811923176489970264571492362373784095686656,{823,5503,155383,190753,524221,524287,4194271,384303103})
private abbrev s13450 : State := (4826071,0,170141183460469231731687303715884105728,{5503,131071,155383,190753,524221,524287,4826071})
private abbrev s13451 : State := (16777183,0,5444517870735015415413993718908291383296,{5503,131071,155383,190753,524221,4826071,16777183})
private abbrev s13452 : State := (67108351,0,87112285931760246646623899502532662132736,{5503,155383,190753,524221,524287,4826071,67108351})
private abbrev s13453 : State := (524287,0,10633823966279326983230456482242756608,{733,823,5503,131071,155383,190753,262111,524287})
private abbrev s13454 : State := (1048573,0,21267647932558653966460912964485513216,{733,823,5503,131071,155383,190753,262111,1048573})
private abbrev s13455 : State := (1685503,0,43556142965880123323311949751266331066368,{733,5503,131071,155383,190753,262111,1048573,1685503})
private abbrev s13456 : State := (524287,0,332306998946228968225951765070086144,{733,823,5503,8191,131071,155383,190753,524287})
private abbrev s13457 : State := (262111,0,10141204801825835211973625643008,{127,733,751,823,5503,131071,155383,262111})
private abbrev s13458 : State := (524221,0,20282409603651670423947251286016,{127,733,751,823,5503,131071,155383,524221})
private abbrev s13459 : State := (524287,0,10633823966279326983230456482242756608,{127,733,751,823,5503,131071,155383,524221,524287})
private abbrev s13460 : State := (744727,0,85070591730234615865843651857942052864,{751,823,5503,131071,155383,524221,524287,744727})
private abbrev s13461 : State := (1048573,0,170141183460469231731687303715884105728,{751,823,5503,131071,155383,524221,744727,1048573})
private abbrev s13462 : State := (1048573,0,21267647932558653966460912964485513216,{127,733,751,823,5503,131071,155383,524221,1048573})
private abbrev s13463 : State := (524287,0,5316911983139663491615228241121378304,{127,733,751,823,5503,131071,155383,262111,524287})
private abbrev s13464 : State := (190753,0,79228162514264337593543950336,{733,823,5503,8191,19423,131071,190753})
private abbrev s13465 : State := (262111,0,2535301200456458802993406410752,{733,823,5503,19423,131071,190753,262111})
private abbrev s13466 : State := (524221,0,5070602400912917605986812821504,{733,823,5503,19423,131071,190753,524221})
private abbrev s13467 : State := (155383,0,2417851639229258349412352,{127,733,751,823,5503,8191,155383})
private abbrev s13468 : State := (190753,0,4835703278458516698824704,{733,823,5503,8191,155383,190753})
private abbrev s13469 : State := (6007,0,72057594037927936,{43,127,607,733,823,6007})
private abbrev s13470 : State := (8191,0,590295810358705651712,{43,127,607,733,823,6007,8191})
private abbrev s13471 : State := (16381,0,1180591620717411303424,{43,127,607,733,823,6007,16381})
private abbrev s13472 : State := (19423,0,37778931862957161709568,{43,127,733,823,6007,16381,19423})
private abbrev s13473 : State := (52201,0,2361183241434822606848,{127,733,823,6007,16381,52201})
private abbrev s13474 : State := (131071,0,309485009821345068724781056,{127,733,823,6007,16381,52201,131071})
private abbrev s13475 : State := (524287,0,162259276829213363391578010288128,{127,733,823,6007,16381,52201,131071,524287})
private abbrev s13476 : State := (744727,0,1298074214633706907132624082305024,{823,6007,16381,52201,131071,524287,744727})
private abbrev s13477 : State := (1048573,0,2596148429267413814265248164610048,{823,6007,16381,52201,131071,744727,1048573})
private abbrev s13478 : State := (1685503,0,5316911983139663491615228241121378304,{6007,16381,52201,131071,744727,1048573,1685503})
private abbrev s13479 : State := (1048573,0,324518553658426726783156020576256,{127,733,823,6007,16381,52201,131071,1048573})
private abbrev s13480 : State := (131071,0,154742504910672534362390528,{43,127,607,733,823,6007,16381,131071})
private abbrev s13481 : State := (19423,0,18889465931478580854784,{43,127,733,823,6007,8191,19423})
private abbrev s13482 : State := (131071,0,2475880078570760549798248448,{43,127,733,823,6007,8191,19423,131071})
private abbrev s13483 : State := (155383,0,19807040628566084398385987584,{43,127,733,823,6007,8191,131071,155383})
private abbrev s13484 : State := (8191,0,73786976294838206464,{43,127,607,733,751,823,8191})
private abbrev s13485 : State := (16381,0,147573952589676412928,{43,127,607,733,751,823,16381})
private abbrev s13486 : State := (1213,0,2251799813685248,{43,103,127,733,751,1213})
private abbrev s13487 : State := (5503,0,288230376151711744,{103,127,733,751,1213,5503})
private abbrev s13488 : State := (6007,0,2305843009213693952,{103,127,733,1213,5503,6007})
private abbrev s13489 : State := (8191,0,18889465931478580854784,{103,127,733,1213,5503,6007,8191})
private abbrev s13490 : State := (13183,0,2417851639229258349412352,{127,733,1213,5503,6007,8191,13183})
private abbrev s13491 : State := (6007,0,18014398509481984,{43,103,127,733,1213,6007})
private abbrev s13492 : State := (823,0,562949953421312,{43,47,127,607,733,823})
private abbrev s13493 : State := (1213,0,1125899906842624,{43,47,127,733,823,1213})
private abbrev s13494 : State := (751,0,562949953421312,{43,103,127,367,607,751})
private abbrev s13495 : State := (823,0,4503599627370496,{43,127,367,607,751,823})
private abbrev s13496 : State := (1213,0,9007199254740992,{43,127,367,751,823,1213})
private abbrev s13497 : State := (5503,0,1152921504606846976,{127,367,751,823,1213,5503})
private abbrev s13498 : State := (6007,0,9223372036854775808,{127,367,823,1213,5503,6007})
private abbrev s13499 : State := (1213,0,1125899906842624,{43,103,127,367,751,1213})
private abbrev s13500 : State := (823,0,281474976710656,{43,47,127,367,607,823})
private abbrev s13501 : State := (733,0,2199023255552,{19,43,47,103,127,733})
private abbrev s13502 : State := (751,0,35184372088832,{19,43,103,127,733,751})
private abbrev s13503 : State := (823,0,281474976710656,{19,43,127,733,751,823})
private abbrev s13504 : State := (751,0,17592186044416,{19,43,103,127,367,751})
private abbrev s13505 : State := (607,0,2199023255552,{23,43,47,103,127,607})
private abbrev s13506 : State := (751,0,35184372088832,{23,43,103,127,607,751})
private abbrev s13507 : State := (823,0,281474976710656,{23,43,127,607,751,823})
private abbrev s13508 : State := (151,0,4294967296,{23,43,47,103,151})
private abbrev s13509 : State := (367,0,68719476736,{43,47,103,151,367})
private abbrev s13510 : State := (733,0,137438953472,{43,47,103,151,733})
private abbrev s13511 : State := (751,0,2199023255552,{43,103,151,733,751})
private abbrev s13512 : State := (127,0,8589934592,{13,19,23,43,47,127})
private abbrev s13513 : State := (151,0,68719476736,{13,23,43,47,127,151})
private abbrev s13514 : State := (103,1,33554432,{19,23,43,103})
private abbrev s13515 : State := (113,0,67108864,{23,43,103,113})
private abbrev s13516 : State := (127,0,8589934592,{23,43,103,113,127})
private abbrev s13517 : State := (127,1,4294967296,{19,23,43,103,127})
private abbrev s13518 : State := (137,0,8589934592,{19,43,103,127,137})
private abbrev s13519 : State := (151,1,34359738368,{23,43,103,127,151})
private abbrev s13520 : State := (113,0,8388608,{13,23,43,113})
private abbrev s13521 : State := (127,1,536870912,{13,19,23,43,127})
private abbrev s13522 : State := (47,0,16777216,{11,13,19,23,47})
private abbrev s13523 : State := (103,0,134217728,{11,19,23,47,103})
private abbrev s13524 : State := (127,0,17179869184,{11,19,23,47,103,127})
private abbrev s13525 : State := (103,1,8388608,{11,19,23,103})
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13001 : Good 10 s13001 := by
  apply replay (s := s13001) 2147483648 304982165522 56 [3,5,7,11,17,19,23,29,31,59,97,127,223,431,1511,2351,6361,9241,13367,33601] (prices [(910237183,1/3640948731)] (2/304982165521)) (2/304982165521) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12956 : Good 11 s12956 := by
  apply replay (s := s12956) 2147483648 56696427475 56 [3,5,7,11,23,31,59,97,127,223,431,2351,6361,9241,13367] (prices [(1048447,1/4294438911),(910237183,1/3640948731)] (1/28348213737)) (1/28348213737) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13000 : Good 11 s13000 := by
  apply replay (s := s13000) 2147483648 44037822617 56 [3,5,7,11,23,29,31,59,97,127,223,431,2351,6361,13367,33601] (prices [(910237183,1/3640948731)] (1/22018911308)) (1/22018911308) [s13001]
  · decide +kernel
  · exact addChild n13001 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13002 : Good 11 s13002 := by
  apply replay (s := s13002) 2147483648 49542477778 56 [3,5,7,11,23,31,59,97,127,223,431,2351,6361,9241,13367,33601] (prices [(910237183,1/3640948731)] (2/49542477777)) (2/49542477777) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13447 : Good 11 s13447 := by
  apply replay (s := s13447) 2147483648 26627931299 56 [3,5,7,17,23,31,37,43,59,73,113,127,223,431,659,683,691,2351,6361,9241,13367,53197] (prices [(5503,1/1442578431),(227791477,1/3644663631)] (1/13313965649)) (1/13313965649) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12955 : Good 12 s12955 := by
  apply replay (s := s12955) 2147483648 31762112206 56 [3,5,7,11,23,29,31,37,59,61,97,127,223,431,2351,6361,13367] (prices [(1048447,1/4294438911),(910237183,1/3640948731)] (2/31762112205)) (2/31762112205) [s12956]
  · decide +kernel
  · exact addChild n12956 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12999 : Good 12 s12999 := by
  apply replay (s := s12999) 2147483648 29112659098 56 [3,5,7,11,19,23,29,31,37,59,61,97,127,223,431,2351,6361,13367,33601] (prices [(910237183,1/3640948731)] (2/29112659097)) (2/29112659097) [s13000,s13002]
  · decide +kernel
  · exact addChild n13000 (addChild n13002 emptyChildren)

private theorem n13055 : Good 12 s13055 := by
  exact enough (by decide +kernel)

private theorem n13056 : Good 12 s13056 := by
  exact enough (by decide +kernel)

private theorem n13443 : Good 12 s13443 := by
  exact enough (by decide +kernel)

private theorem n13444 : Good 12 s13444 := by
  exact enough (by decide +kernel)

private theorem n13445 : Good 12 s13445 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13446 : Good 12 s13446 := by
  apply replay (s := s13446) 2147483648 19202959169 56 [3,5,7,11,17,23,31,37,43,59,73,113,127,223,233,431,659,683,691,1301,2351,6361,7841,13367,53197] (prices [(5503,1/1442578431),(227791477,1/3644663631)] (1/9601479584)) (1/9601479584) [s13447]
  · decide +kernel
  · exact addChild n13447 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13448 : Good 12 s13448 := by
  apply replay (s := s13448) 308868608 38618365989 31 [3,5,7,11,31,37,43,59,73,113,227,233,7841,53197] (prices [(5503,1/1442578431),(155383,1/2545795071)] (1/19309182994)) (1/19309182994) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13449 : Good 12 s13449 := by
  apply replay (s := s13449) 384303104 12102856990 31 [3,5,7,11,17,29,31,37,43,59,113,233,659,683,691,7841,53197] (prices [(5503,1/1442578431),(155383,1/2545795071)] (2/12102856989)) (2/12102856989) []
  · decide +kernel
  · exact emptyChildren

private theorem n13451 : Good 12 s13451 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13452 : Good 12 s13452 := by
  apply replay (s := s13452) 67108352 5858192903 31 [3,5,7,17,31,37,43,59,233,7841] (prices [(5503,1/1442578431),(155383,1/2545795071),(4826071,1/77217135),(67108351,1/268433403)] (1/2929096451)) (1/2929096451) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12954 : Good 13 s12954 := by
  apply replay (s := s12954) 910237184 16963695013 31 [3,5,7,29,37,59,61,97,233,5279] (prices [(1048447,1/4294438911)] (1/8481847506)) (1/8481847506) [s12955]
  · decide +kernel
  · exact addChild n12955 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12969 : Good 13 s12969 := by
  apply replay (s := s12969) 67108352 44396130469 31 [3,5,7,11,13,17,19,31,37,233,607,1571,1613,2503,33773] (prices [(1048447,1/4294438911),(67108351,1/268433403)] (1/22198065234)) (1/22198065234) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12971 : Good 13 s12971 := by
  apply replay (s := s12971) 67108352 3571252199 31 [3,5,7,13,17,19,31,37,233,2503] (prices [(67108351,1/268433403)] (1/1785626099)) (1/1785626099) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12998 : Good 13 s12998 := by
  apply replay (s := s12998) 910237184 129419080587 31 [3,5,7,11,19,29,37,59,61,97,233,5279,33601] (prices [(8191,50147523157/942301434609348460848),(1048573,1/1073738751)] (1/64709540293)) (1/64709540293) [s12999]
  · decide +kernel
  · exact addChild n12999 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13003 : Good 13 s13003 := by
  apply replay (s := s13003) 910237184 37075575888 31 [3,5,7,11,19,37,61,97,761,33601] (prices [(1048573,1/1073738751),(910237183,1/3640948731)] (2/37075575887)) (2/37075575887) []
  · decide +kernel
  · exact emptyChildren

private theorem n13048 : Good 13 s13048 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13049 : Good 13 s13049 := by
  apply replay (s := s13049) 49209344 1311520881 31 [3,5,7,13,127,233,2503] (fun _ => (1/655760440)) (1/655760440) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13054 : Good 13 s13054 := by
  apply replay (s := s13054) 66113042 5540843599 31 [3,5,7,11,13,17,19,31,37,53,83,107,127,139,233,263,2531,21407] (prices [(5503,1/1442578431)] (1/2770421799)) (1/2770421799) [s13055,s13056]
  · decide +kernel
  · exact addChild n13055 (addChild n13056 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13066 : Good 13 s13066 := by
  apply replay (s := s13066) 49209344 1306610825 31 [3,5,7,11,13,19,127,233,2503] (fun _ => (1/653305412)) (1/653305412) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13114 : Good 13 s13114 := by
  apply replay (s := s13114) 2147477504 9369025012 31 [3,5,61129] (prices [(5503,1/1442578431),(26788351,1/1714454463)] (2/9369025011)) (2/9369025011) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13206 : Good 13 s13206 := by
  apply replay (s := s13206) 1048574 42327301 31 [3,5,7,13,31,41,47,71,233,709,1447] (prices [(26161,1/6697215),(131071,1/2097135)] (1/21163650)) (1/21163650) []
  · decide +kernel
  · exact emptyChildren

private theorem n13440 : Good 13 s13440 := by
  exact enough (by decide +kernel)

private theorem n13441 : Good 13 s13441 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13442 : Good 13 s13442 := by
  apply replay (s := s13442) 384303104 7425703598 31 [3,5,7,11,13,17,29,31,37,43,47,59,97,103,113,229,233,643,691,761,1301,1447,3769,5927,7841,53197] (prices [(733,4351671655/11413425024501147687),(5503,1/1442578431),(155383,1/2545795071)] (2/7425703597)) (2/7425703597) [s13443,s13444,s13445,s13446,s13448,s13449]
  · decide +kernel
  · exact addChild n13443 (addChild n13444 (addChild n13445 (addChild n13446 (addChild n13448 (addChild n13449 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13450 : Good 13 s13450 := by
  apply replay (s := s13450) 67108352 1185898132 31 [3,5,7,11,17,29,31,37,43,47,59,71,181,233,1447,7841,8941] (prices [(4826071,1/77217135)] (2/1185898131)) (2/1185898131) [s13451,s13452]
  · decide +kernel
  · exact addChild n13451 (addChild n13452 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13455 : Good 13 s13455 := by
  apply replay (s := s13455) 1685504 660313260 31 [3,5,7,11,13,31,37,41,47,59,101,103,137,233,761,5197,7841] (prices [(733,432521783/75206865944990142),(131071,1/2097135)] (2/660313259)) (2/660313259) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13461 : Good 13 s13461 := by
  apply replay (s := s13461) 1048574 15668741 31 [3,5,7,31,41,47,89,233] (prices [(751,1/3076095),(823,1/842751),(131071,1/2097135)] (1/7834370)) (1/7834370) []
  · decide +kernel
  · exact emptyChildren

private theorem n12951 : Good 14 s12951 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12953 : Good 14 s12953 := by
  apply replay (s := s12953) 536866808 75817953236 31 [3,5,7,11,13,31,37,59,61,97,233,761,20897] (prices [(1048447,1/4294438911),(1777807,1/455118591)] (2/75817953235)) (2/75817953235) [s12954]
  · decide +kernel
  · exact addChild n12954 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12960 : Good 14 s12960 := by
  apply replay (s := s12960) 67108352 3196469714 31 [3,5,7,13,17,19,31,233,1531] (prices [(5503,2044757851/1840706042492917803),(1777807,1/455118591),(67108351,1/268433403)] (2/3196469713)) (2/3196469713) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12962 : Good 14 s12962 := by
  apply replay (s := s12962) 67108352 2075359813 31 [3,5,7,13,19,31,233,1531] (prices [(1777807,1/455118591),(67108351,1/268433403)] (1/1037679906)) (1/1037679906) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12968 : Good 14 s12968 := by
  apply replay (s := s12968) 67108352 1955663835 31 [3,5,7,11,13,19,37,233,1571,2503,8941] (fun _ => (1/977831917)) (1/977831917) [s12969]
  · decide +kernel
  · exact addChild n12969 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12970 : Good 14 s12970 := by
  apply replay (s := s12970) 67108352 1532459728 31 [3,5,7,11,13,19,233,2503,8941] (fun _ => (2/1532459727)) (2/1532459727) [s12971]
  · decide +kernel
  · exact addChild n12971 emptyChildren

private theorem n12977 : Good 14 s12977 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12978 : Good 14 s12978 := by
  apply replay (s := s12978) 49209344 2712151652 31 [3,5,7,11,13,37,61,233,1571,1789] (fun _ => (2/2712151651)) (2/2712151651) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12979 : Good 14 s12979 := by
  apply replay (s := s12979) 58039634 2032135082 31 [3,5,7,13,37,61,233,1789] (fun _ => (2/2032135081)) (2/2032135081) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12981 : Good 14 s12981 := by
  apply replay (s := s12981) 49209344 1422020095 31 [3,5,7,11,13,19,233,1531,1571,1789] (fun _ => (1/711010047)) (1/711010047) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12984 : Good 14 s12984 := by
  apply replay (s := s12984) 49209344 3757885056 31 [3,5,7,11,13,17,19,37,53,83,233,263,1571,7247] (prices [(5503,1/1442578431),(131071,1/33554175)] (2/3757885055)) (2/3757885055) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12985 : Good 14 s12985 := by
  apply replay (s := s12985) 58039634 3138964947 31 [3,5,7,11,13,17,19,37,83,233,263] (prices [(5503,1/1442578431),(131071,1/33554175)] (1/1569482473)) (1/1569482473) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12986 : Good 14 s12986 := by
  apply replay (s := s12986) 66113042 2992564854 31 [3,5,7,11,13,17,19,37,53,61,83,233,263,1571,7247] (prices [(131071,1/33554175)] (2/2992564853)) (2/2992564853) []
  · decide +kernel
  · exact emptyChildren

private theorem n12995 : Good 14 s12995 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12997 : Good 14 s12997 := by
  apply replay (s := s12997) 910237184 9226694844 31 [3,5,7,13,19,31,37,61,97,233,761,33601] (prices [(1048573,1/1073738751)] (2/9226694843)) (2/9226694843) [s12998,s13003]
  · decide +kernel
  · exact addChild n12998 (addChild n13003 emptyChildren)

private theorem n13042 : Good 14 s13042 := by
  exact enough (by decide +kernel)

private theorem n13043 : Good 14 s13043 := by
  exact enough (by decide +kernel)

private theorem n13044 : Good 14 s13044 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13045 : Good 14 s13045 := by
  apply replay (s := s13045) 49209344 1228730773 31 [3,5,7,13,233,1531,1723,2503] (fun _ => (1/614365386)) (1/614365386) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13047 : Good 14 s13047 := by
  apply replay (s := s13047) 49209344 787087271 31 [3,5,7,11,13,29,31,127,139,233,983,2503] (fun _ => (1/393543635)) (1/393543635) [s13048,s13049]
  · decide +kernel
  · exact addChild n13048 (addChild n13049 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13050 : Good 14 s13050 := by
  apply replay (s := s13050) 16777184 1821675706 31 [3,5,7,13,19,29,31,127,139,233,1531,2503] (prices [(6007,1/24604671)] (2/1821675705)) (2/1821675705) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13053 : Good 14 s13053 := by
  apply replay (s := s13053) 16777184 1993318251 31 [3,5,7,11,13,31,37,83,107,127,139,233,263] (prices [(6007,1/24604671)] (1/996659125)) (1/996659125) [s13054]
  · decide +kernel
  · exact addChild n13054 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13057 : Good 14 s13057 := by
  apply replay (s := s13057) 16777184 543613547 31 [3,5,7,13,19,31,47,83,127,139,233,263,1531] (prices [(6007,1/24604671)] (1/271806773)) (1/271806773) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13065 : Good 14 s13065 := by
  apply replay (s := s13065) 49209344 785316214 31 [3,5,7,11,13,23,31,127,139,233,983,1531,2503] (fun _ => (2/785316213)) (2/785316213) [s13066]
  · decide +kernel
  · exact addChild n13066 emptyChildren

private theorem n13111 : Good 14 s13111 := by
  exact enough (by decide +kernel)

private theorem n13112 : Good 14 s13112 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13113 : Good 14 s13113 := by
  apply replay (s := s13113) 2147477504 8330602400 31 [3,5,7,11,13,61,233,61129] (prices [(5503,1/1442578431),(26788351,1/1714454463)] (2/8330602399)) (2/8330602399) [s13114]
  · decide +kernel
  · exact addChild n13114 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13127 : Good 14 s13127 := by
  apply replay (s := s13127) 16777184 274713204 31 [3,5,7,13,19,31,79,233,2503] (prices [(6007,1/24604671),(4194271,1/16777083),(6697087,1/107153391)] (2/274713203)) (2/274713203) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13205 : Good 14 s13205 := by
  apply replay (s := s13205) 1048574 22312367 31 [3,5,7,13,17,31,41,47,71,233,709,1447] (prices [(26161,1/6697215),(131071,1/2097135),(524287,1/8388591)] (1/11156183)) (1/11156183) [s13206]
  · decide +kernel
  · exact addChild n13206 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13439 : Good 14 s13439 := by
  apply replay (s := s13439) 4826072 203953629 31 [3,5,7,11,13,17,19,29,31,41,43,47,59,71,89,103,233,643,761,1103,1447,5927] (prices [(131071,1/33554175),(524287,1/8388591)] (1/101976814)) (1/101976814) [s13440,s13441,s13442,s13450]
  · decide +kernel
  · exact addChild n13440 (addChild n13441 (addChild n13442 (addChild n13450 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13454 : Good 14 s13454 := by
  apply replay (s := s13454) 1685504 125097256 31 [3,5,7,13,19,31,47,59,89,137,233,643,761,1103,5927] (prices [(733,2672693/6708090104865),(131071,1/2097135)] (2/125097255)) (2/125097255) [s13455]
  · decide +kernel
  · exact addChild n13455 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13460 : Good 14 s13460 := by
  apply replay (s := s13460) 1048574 12063484 31 [3,5,7,13,17,31,41,47,89,233] (prices [(751,1/3076095),(823,1/842751),(131071,1/2097135)] (2/12063483)) (2/12063483) [s13461]
  · decide +kernel
  · exact addChild n13461 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13462 : Good 14 s13462 := by
  apply replay (s := s13462) 1048574 12131012 31 [3,5,7,13,31,41,47,89,233,1103] (prices [(127,10733251/8478120967680),(751,1/3076095),(823,1/842751),(131071,1/2097135)] (2/12131011)) (2/12131011) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13478 : Good 14 s13478 := by
  apply replay (s := s13478) 1685504 35068433 31 [3,5,7,13,17,31,47,233] (prices [(16381,1/16774143),(52201,1/13363455),(131071,1/2097135)] (1/17534216)) (1/17534216) []
  · decide +kernel
  · exact emptyChildren

private theorem n12949 : Good 15 s12949 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12950 : Good 15 s12950 := by
  apply replay (s := s12950) 67108352 3231324990 31 [3,5,7,11,13,37,233,863,8941] (prices [(5503,1/1442578431),(1777807,1/455118591)] (2/3231324989)) (2/3231324989) [s12951]
  · decide +kernel
  · exact addChild n12951 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12952 : Good 15 s12952 := by
  apply replay (s := s12952) 67108352 2091841130 31 [3,5,7,11,13,37,233,8941] (prices [(1777807,1/455118591)] (2/2091841129)) (2/2091841129) [s12953]
  · decide +kernel
  · exact addChild n12953 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12957 : Good 15 s12957 := by
  apply replay (s := s12957) 67108352 2326032801 31 [3,5,7,13,31,37,53,233,2531] (prices [(1777807,1/455118591),(67108351,1/268433403)] (1/1163016400)) (1/1163016400) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12959 : Good 15 s12959 := by
  apply replay (s := s12959) 67108352 1552832231 31 [3,5,7,11,13,19,233,863,1531,8941] (prices [(1777807,1/455118591)] (1/776416115)) (1/776416115) [s12960]
  · decide +kernel
  · exact addChild n12960 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12961 : Good 15 s12961 := by
  apply replay (s := s12961) 67108352 1170444833 31 [3,5,7,11,13,19,233,1531,8941] (prices [(1777807,1/455118591)] (1/585222416)) (1/585222416) [s12962]
  · decide +kernel
  · exact addChild n12962 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12967 : Good 15 s12967 := by
  apply replay (s := s12967) 58039634 3115521247 31 [3,5,7,11,13,17,19,29,31,37,47,53,233,1571,2503] (prices [(131071,1/33554175)] (1/1557760623)) (1/1557760623) [s12968,s12970]
  · decide +kernel
  · exact addChild n12968 (addChild n12970 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12976 : Good 15 s12976 := by
  apply replay (s := s12976) 58039634 9752572874 31 [3,5,7,11,13,19,29,31,37,47,53,59,61,233,1571,1789,21407,61129] (prices [(5503,9686459833/322386120227781960)] (2/9752572873)) (2/9752572873) [s12977,s12978,s12979]
  · decide +kernel
  · exact addChild n12977 (addChild n12978 (addChild n12979 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12980 : Good 15 s12980 := by
  apply replay (s := s12980) 49209344 865943055 31 [3,5,7,13,19,31,47,233,1531,1789] (prices [(4831,7615086931/1168385552936898030),(6007,755983/27055825976760)] (1/432971527)) (1/432971527) [s12981]
  · decide +kernel
  · exact addChild n12981 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12983 : Good 15 s12983 := by
  apply replay (s := s12983) 66113042 830048937 31 [3,5,7,11,13,19,31,47,53,83,233,263,1571,6451] (prices [(131071,1/33554175)] (1/415024468)) (1/415024468) [s12984,s12985,s12986]
  · decide +kernel
  · exact addChild n12984 (addChild n12985 (addChild n12986 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12994 : Good 15 s12994 := by
  apply replay (s := s12994) 67108352 3204948672 31 [3,5,7,11,13,19,37,233,863,8941] (prices [(5503,1/1442578431),(1048573,1/1073738751),(1777807,1/455118591)] (2/3204948671)) (2/3204948671) [s12995]
  · decide +kernel
  · exact addChild n12995 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12996 : Good 15 s12996 := by
  apply replay (s := s12996) 67108352 2079378000 31 [3,5,7,11,13,19,37,233,8941] (prices [(1777807,1/455118591)] (2/2079377999)) (2/2079377999) [s12997]
  · decide +kernel
  · exact addChild n12997 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13004 : Good 15 s13004 := by
  apply replay (s := s13004) 67108352 2312334116 31 [3,5,7,13,19,23,31,37,53,233,2531] (prices [(1048573,1/1073738751),(1777807,1/455118591),(67108351,1/268433403)] (2/2312334115)) (2/2312334115) []
  · decide +kernel
  · exact emptyChildren

private theorem n13031 : Good 15 s13031 := by
  exact enough (by decide +kernel)

private theorem n13032 : Good 15 s13032 := by
  exact enough (by decide +kernel)

private theorem n13033 : Good 15 s13033 := by
  exact enough (by decide +kernel)

private theorem n13034 : Good 15 s13034 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13035 : Good 15 s13035 := by
  apply replay (s := s13035) 49209344 907712108 31 [3,5,7,13,83,233,1531,1723] (prices [(23,793933225/51639234356162187)] (2/907712107)) (2/907712107) []
  · decide +kernel
  · exact emptyChildren

private theorem n13037 : Good 15 s13037 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13041 : Good 15 s13041 := by
  apply replay (s := s13041) 49209344 756497455 31 [3,5,7,13,31,47,233,709,983,1531,1723,2503] (prices [(6007,73699867/19813818952887534)] (1/378248727)) (1/378248727) [s13042,s13043,s13044,s13045]
  · decide +kernel
  · exact addChild n13042 (addChild n13043 (addChild n13044 (addChild n13045 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13046 : Good 15 s13046 := by
  apply replay (s := s13046) 16777184 318780551 31 [3,5,7,29,31,47,127,139,233,709,983,1531,2503] (prices [(6007,1/24604671)] (1/159390275)) (1/159390275) [s13047,s13050]
  · decide +kernel
  · exact addChild n13047 (addChild n13050 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13052 : Good 15 s13052 := by
  apply replay (s := s13052) 16777184 316046420 31 [3,5,7,13,19,29,31,47,83,103,139,233,709,1531] (prices [(6007,1/24604671)] (2/316046419)) (2/316046419) [s13053,s13057]
  · decide +kernel
  · exact addChild n13053 (addChild n13057 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13064 : Good 15 s13064 := by
  apply replay (s := s13064) 13394432 318489645 31 [3,5,7,11,13,31,47,127,139,233,709,983,1531,2503] (prices [(6007,1/24604671)] (1/159244822)) (1/159244822) [s13065]
  · decide +kernel
  · exact addChild n13065 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13110 : Good 15 s13110 := by
  apply replay (s := s13110) 116067254 3120837756 31 [3,5,7,11,13,31,53,61,79,101,233,1789,2531,3389] (prices [(5503,1/1442578431),(1048573,1/1073738751)] (2/3120837755)) (2/3120837755) [s13111,s13112,s13113]
  · decide +kernel
  · exact addChild n13111 (addChild n13112 (addChild n13113 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13115 : Good 15 s13115 := by
  apply replay (s := s13115) 49209344 1341139442 31 [3,5,7,13,19,41,79,101,233,1789] (fun _ => (2/1341139441)) (2/1341139441) []
  · decide +kernel
  · exact emptyChildren

private theorem n13120 : Good 15 s13120 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13121 : Good 15 s13121 := by
  apply replay (s := s13121) 16777184 269182046 31 [3,5,7,19,31,71,193,233] (prices [(6007,1/24604671),(131071,1/33554175)] (2/269182045)) (2/269182045) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13123 : Good 15 s13123 := by
  apply replay (s := s13123) 16777184 235045545 31 [3,5,7,13,19,31,71,79,83,233] (prices [(6007,1/24604671),(4194271,1/16777083)] (1/117522772)) (1/117522772) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13126 : Good 15 s13126 := by
  apply replay (s := s13126) 16777184 194921185 31 [3,5,7,13,31,47,79,233,983] (prices [(6007,1/24604671),(4194271,1/16777083)] (1/97460592)) (1/97460592) [s13127]
  · decide +kernel
  · exact addChild n13127 emptyChildren

private theorem n13194 : Good 15 s13194 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13195 : Good 15 s13195 := by
  apply replay (s := s13195) 6697088 177260573 31 [3,5,7,13,31,41,47,79,137,233,761] (prices [(6007,1/24604671)] (1/88630286)) (1/88630286) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13204 : Good 15 s13204 := by
  apply replay (s := s13204) 1012664 44935426 31 [3,5,7,13,17,31,41,47,71,233,337,709,1447] (prices [(26161,1/6697215),(131071,1/2097135),(524287,1/524286)] (2/44935425)) (2/44935425) [s13205]
  · decide +kernel
  · exact addChild n13205 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13208 : Good 15 s13208 := by
  apply replay (s := s13208) 1012664 11466711 31 [3,5,7,13,31,47,71,137,233,709] (prices [(131071,1/2097135),(524287,1/524286)] (1/5733355)) (1/5733355) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13294 : Good 15 s13294 := by
  apply replay (s := s13294) 721329464 52488297579 31 [3,5,7,17,23,53,113,223,7247,21841,33773] (fun _ => (1/26244148789)) (1/26244148789) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13331 : Good 15 s13331 := by
  apply replay (s := s13331) 24100862 771091004 31 [3,5,7,11,13,23,29,31,101,113,233] (fun _ => (2/771091003)) (2/771091003) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13430 : Good 15 s13430 := by
  apply replay (s := s13430) 1685504 115723898 31 [3,5,7,13,31,47,59,103,233] (prices [(607,112164451/205956481140531),(16381,1/16774143),(131071,1/2097135)] (2/115723897)) (2/115723897) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13438 : Good 15 s13438 := by
  apply replay (s := s13438) 524288 62717714 31 [3,5,7,13,17,19,31,41,43,47,59,89,233,1103,1447] (prices [(823,1/842751),(131071,1/2097135)] (2/62717713)) (2/62717713) [s13439]
  · decide +kernel
  · exact addChild n13439 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13453 : Good 15 s13453 := by
  apply replay (s := s13453) 1048574 69678576 31 [3,5,7,13,19,31,43,47,59,89,103,137,233,761,1103] (prices [(823,1/842751),(131071,1/2097135),(524287,1/8388591)] (2/69678575)) (2/69678575) [s13454]
  · decide +kernel
  · exact addChild n13454 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13459 : Good 15 s13459 := by
  apply replay (s := s13459) 1048574 10022768 31 [3,5,7,13,17,31,41,43,47,71,89,233,1103] (prices [(127,8625007/7004711400960),(751,1/3076095),(823,1/842751),(131071,1/2097135)] (2/10022767)) (2/10022767) [s13460,s13462]
  · decide +kernel
  · exact addChild n13460 (addChild n13462 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13477 : Good 15 s13477 := by
  apply replay (s := s13477) 1685504 23980829 31 [3,5,7,13,17,31,47,233] (prices [(131071,1/2097135)] (1/11990414)) (1/11990414) [s13478]
  · decide +kernel
  · exact addChild n13478 emptyChildren

private theorem n12945 : Good 16 s12945 := by
  exact enough (by decide +kernel)

private theorem n12946 : Good 16 s12946 := by
  exact enough (by decide +kernel)

private theorem n12947 : Good 16 s12947 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12948 : Good 16 s12948 := by
  apply replay (s := s12948) 67108352 1313963779 31 [3,5,7,11,13,29,31,53,71,233,863,8941] (prices [(1777807,1/455118591)] (1/656981889)) (1/656981889) [s12949,s12950,s12952,s12957]
  · decide +kernel
  · exact addChild n12949 (addChild n12950 (addChild n12952 (addChild n12957 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12958 : Good 16 s12958 := by
  apply replay (s := s12958) 66113042 912766889 31 [3,5,7,13,19,29,31,233,863,1531] (prices [(6007,149617159/35860129672734972),(131071,1/33554175),(1777807,1/455118591)] (1/456383444)) (1/456383444) [s12959,s12961]
  · decide +kernel
  · exact addChild n12959 (addChild n12961 emptyChildren)

private theorem n12964 : Good 16 s12964 := by
  exact enough (by decide +kernel)

private theorem n12965 : Good 16 s12965 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12966 : Good 16 s12966 := by
  apply replay (s := s12966) 16777184 1311492116 31 [3,5,7,11,13,29,31,47,71,233,983,1571,2503] (prices [(6007,1/24604671),(131071,1/33554175)] (2/1311492115)) (2/1311492115) [s12967]
  · decide +kernel
  · exact addChild n12967 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12972 : Good 16 s12972 := by
  apply replay (s := s12972) 16777184 381390460 31 [3,5,7,19,29,31,47,233,1531,2503] (prices [(6007,1/24604671),(131071,1/33554175)] (2/381390459)) (2/381390459) []
  · decide +kernel
  · exact emptyChildren

private theorem n12974 : Good 16 s12974 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12975 : Good 16 s12975 := by
  apply replay (s := s12975) 16777184 403329816 31 [3,5,7,13,19,31,47,233,1531,1789] (prices [(6007,1/24604671)] (2/403329815)) (2/403329815) [s12976,s12980]
  · decide +kernel
  · exact addChild n12976 (addChild n12980 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12982 : Good 16 s12982 := by
  apply replay (s := s12982) 16777184 417215420 31 [3,5,7,11,13,31,47,53,71,83,233,263,6451] (prices [(6007,1/24604671),(131071,1/33554175)] (2/417215419)) (2/417215419) [s12983]
  · decide +kernel
  · exact addChild n12983 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12987 : Good 16 s12987 := by
  apply replay (s := s12987) 16777184 370657849 31 [3,5,7,13,19,31,47,53,83,233,1531,6451] (prices [(6007,1/24604671),(131071,1/33554175)] (1/185328924)) (1/185328924) []
  · decide +kernel
  · exact emptyChildren

private theorem n12991 : Good 16 s12991 := by
  exact enough (by decide +kernel)

private theorem n12992 : Good 16 s12992 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12993 : Good 16 s12993 := by
  apply replay (s := s12993) 67108352 1309581215 31 [3,5,7,11,13,19,23,31,53,71,233,863,1531,8941] (prices [(1777807,1/455118591)] (1/654790607)) (1/654790607) [s12994,s12996,s13004]
  · decide +kernel
  · exact addChild n12994 (addChild n12996 (addChild n13004 emptyChildren))

private theorem n13006 : Good 16 s13006 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13007 : Good 16 s13007 := by
  apply replay (s := s13007) 13394432 1310033505 31 [3,5,7,11,13,19,31,47,71,233,983,1531,1571,2503] (prices [(6007,1/24604671),(131071,1/33554175)] (1/655016752)) (1/655016752) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13011 : Good 16 s13011 := by
  apply replay (s := s13011) 4194272 82868256 31 [3,5,7,11,31,47,59,233,1531] (prices [(6007,1/24604671),(26161,1/6697215),(524287,1/8388591),(4194271,1/16777083)] (2/82868255)) (2/82868255) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13030 : Good 16 s13030 := by
  apply replay (s := s13030) 49209344 643808761 31 [3,5,7,11,13,19,29,31,47,83,103,233,709,1531,1723] (prices [(23,12619759/872045725411980),(5503,511799961719/18959522810444011368),(6007,27459209/8431165328761980)] (1/321904380)) (1/321904380) [s13031,s13032,s13033,s13034,s13035]
  · decide +kernel
  · exact addChild n13031 (addChild n13032 (addChild n13033 (addChild n13034 (addChild n13035 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13036 : Good 16 s13036 := by
  apply replay (s := s13036) 2096894 103982504 31 [3,5,7,11,13,29,31,47,151,233,709,983] (prices [(6007,1/24604671),(26161,1/6697215)] (2/103982503)) (2/103982503) [s13037]
  · decide +kernel
  · exact addChild n13037 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13038 : Good 16 s13038 := by
  apply replay (s := s13038) 2096894 112055679 31 [3,5,7,11,13,29,31,47,73,83,103,151,233,709] (prices [(6007,1/24604671),(26161,1/6697215)] (1/56027839)) (1/56027839) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13040 : Good 16 s13040 := by
  apply replay (s := s13040) 2473454 75504313 31 [3,5,7,29,31,47,233,709,983] (prices [(6007,1/24604671),(26161,1/6697215),(524287,1/8388591)] (1/37752156)) (1/37752156) [s13041,s13046]
  · decide +kernel
  · exact addChild n13041 (addChild n13046 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13051 : Good 16 s13051 := by
  apply replay (s := s13051) 2473454 82315513 31 [3,5,7,11,29,31,47,103,233,709] (prices [(6007,1/24604671),(26161,1/6697215),(524287,1/8388591)] (1/41157756)) (1/41157756) [s13052]
  · decide +kernel
  · exact addChild n13052 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13058 : Good 16 s13058 := by
  apply replay (s := s13058) 2473454 72665042 31 [3,5,7,29,31,47,103,139,233,709] (prices [(6007,1/24604671),(26161,1/6697215),(524287,1/8388591)] (2/72665041)) (2/72665041) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13060 : Good 16 s13060 := by
  apply replay (s := s13060) 2096894 46432776 31 [3,5,7,11,31,47,151,233,709,983] (prices [(26161,1/6697215),(524287,1/8388591)] (2/46432775)) (2/46432775) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13063 : Good 16 s13063 := by
  apply replay (s := s13063) 2473454 75487982 31 [3,5,7,11,31,47,233,709,983,1531] (prices [(6007,1/24604671),(26161,1/6697215)] (2/75487981)) (2/75487981) [s13064]
  · decide +kernel
  · exact addChild n13064 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13067 : Good 16 s13067 := by
  apply replay (s := s13067) 2473454 72651596 31 [3,5,7,11,17,29,31,47,103,139,233,709,769,1531] (prices [(6007,1/24604671),(26161,1/6697215)] (2/72651595)) (2/72651595) []
  · decide +kernel
  · exact emptyChildren

private theorem n13103 : Good 16 s13103 := by
  exact enough (by decide +kernel)

private theorem n13104 : Good 16 s13104 := by
  exact enough (by decide +kernel)

private theorem n13105 : Good 16 s13105 := by
  exact enough (by decide +kernel)

private theorem n13106 : Good 16 s13106 := by
  exact enough (by decide +kernel)

private theorem n13107 : Good 16 s13107 := by
  exact enough (by decide +kernel)

private theorem n13108 : Good 16 s13108 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13109 : Good 16 s13109 := by
  apply replay (s := s13109) 49209344 797659220 31 [3,5,7,13,19,31,41,79,233,1789] (prices [(5503,3848396226421/247849245971729618120),(6007,97370281/6613008112985442)] (2/797659219)) (2/797659219) [s13110,s13115]
  · decide +kernel
  · exact addChild n13110 (addChild n13115 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13116 : Good 16 s13116 := by
  apply replay (s := s13116) 26788352 1409981983 31 [3,5,7,11,13,17,31,79,83,101,233,263,3389,6451] (prices [(6007,1/24604671),(131071,1/33554175)] (1/704990991)) (1/704990991) []
  · decide +kernel
  · exact emptyChildren

private theorem n13118 : Good 16 s13118 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13119 : Good 16 s13119 := by
  apply replay (s := s13119) 16777184 192120126 31 [3,5,7,13,31,41,47,71,193,233] (prices [(6007,1/24604671),(131071,1/33554175)] (2/192120125)) (2/192120125) [s13120,s13121]
  · decide +kernel
  · exact addChild n13120 (addChild n13121 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13122 : Good 16 s13122 := by
  apply replay (s := s13122) 16777184 179242162 31 [3,5,7,13,29,31,41,47,71,79,83,103,233] (prices [(6007,1/24604671),(4194271,1/16777083)] (2/179242161)) (2/179242161) [s13123]
  · decide +kernel
  · exact addChild n13123 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13125 : Good 16 s13125 := by
  apply replay (s := s13125) 6697088 338476536 31 [3,5,7,13,31,47,79,233,983,2503] (prices [(6007,1/24604671),(52321,1/13394175),(524287,1/8388591),(4194271,1/16777083)] (2/338476535)) (2/338476535) [s13126]
  · decide +kernel
  · exact addChild n13126 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13129 : Good 16 s13129 := by
  apply replay (s := s13129) 4194272 564316969 31 [3,5,7,13,31,47,193,233] (prices [(6007,1/24604671),(52321,1/3348543),(524287,1/8388591),(4194271,1/16777083)] (1/282158484)) (1/282158484) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13143 : Good 16 s13143 := by
  apply replay (s := s13143) 524222 18545918 19 [3,5,7,13,17,19,29,31,41,43,71,641,1447] (prices [(131071,1/2097135)] (2/18545917)) (2/18545917) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13153 : Good 16 s13153 := by
  apply replay (s := s13153) 13394432 143738223 31 [3,5,7,11,13,31,79,233] (prices [(16381,1/16774143),(524287,1/8388591),(6152191,1/24608763)] (1/71869111)) (1/71869111) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13183 : Good 16 s13183 := by
  apply replay (s := s13183) 16777184 243490569 31 [3,5,7,13,19,31,79,181,233,641] (prices [(127,89592949/3914395155838140),(16381,1/16774143)] (1/121745284)) (1/121745284) []
  · decide +kernel
  · exact emptyChildren

private theorem n13190 : Good 16 s13190 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13191 : Good 16 s13191 := by
  apply replay (s := s13191) 1674272 47870668 31 [3,5,7,13,19,31,41,47,233,1447] (fun _ => (2/47870667)) (2/47870667) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13193 : Good 16 s13193 := by
  apply replay (s := s13193) 6697088 106673752 31 [3,5,7,13,19,31,47,71,79,137,233,761] (prices [(6007,1/24604671),(52321,1/13394175)] (2/106673751)) (2/106673751) [s13194,s13195]
  · decide +kernel
  · exact addChild n13194 (addChild n13195 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13196 : Good 16 s13196 := by
  apply replay (s := s13196) 1674272 54691372 31 [3,5,7,13,19,31,41,47,71,137,233,761] (prices [(6007,1/24604671),(524287,1/8388591)] (2/54691371)) (2/54691371) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13199 : Good 16 s13199 := by
  apply replay (s := s13199) 1048574 12359607 31 [3,5,7,19,31,47,71,233] (prices [(52321,1/837135),(1048447,1/1048446)] (1/6179803)) (1/6179803) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13203 : Good 16 s13203 := by
  apply replay (s := s13203) 524288 8143897 31 [3,5,7,13,17,31,41,47,71,233,709] (prices [(126583,1/506331),(131071,1/2097135)] (1/4071948)) (1/4071948) [s13204]
  · decide +kernel
  · exact addChild n13204 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13207 : Good 16 s13207 := by
  apply replay (s := s13207) 1012664 9161436 31 [3,5,7,13,31,47,71,137,233,709] (prices [(131071,1/2097135),(524287,1/524286)] (2/9161435)) (2/9161435) [s13208]
  · decide +kernel
  · exact addChild n13208 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13217 : Good 16 s13217 := by
  apply replay (s := s13217) 3555248 172445478 31 [3,5,7,11,13,19,31,41,47,71,193,233] (prices [(6007,1/24604671),(16381,1/16774143),(131071,1/2097135)] (2/172445477)) (2/172445477) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13228 : Good 16 s13228 := by
  apply replay (s := s13228) 524288 21158848 31 [3,5,7,11,13,17,29,31,47,233] (prices [(127,5936789/11808329333760),(126583,1/506331),(131071,1/2097135),(154591,1/618363),(524287,1/524286)] (2/21158847)) (2/21158847) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13293 : Good 16 s13293 := by
  apply replay (s := s13293) 721329464 10334315197 31 [3,5,7,17,19,23,113,233,4253,7247,21841] (fun _ => (1/5167157598)) (1/5167157598) [s13294]
  · decide +kernel
  · exact addChild n13294 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13305 : Good 16 s13305 := by
  apply replay (s := s13305) 24100862 2099815345 31 [3,5,7,11,19,23,31,37,41,199,233,487,643,761,5197,21841] (fun _ => (1/1049907672)) (1/1049907672) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13330 : Good 16 s13330 := by
  apply replay (s := s13330) 24100862 428417621 31 [3,5,7,11,13,23,29,31,101,113,233] (fun _ => (1/214208810)) (1/214208810) [s13331]
  · decide +kernel
  · exact addChild n13331 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13429 : Good 16 s13429 := by
  apply replay (s := s13429) 1685504 26462277 31 [3,5,7,11,13,19,29,31,47,59,233,1103] (prices [(607,469406383643/2104502612410043670),(733,10818103/31927199083830),(131071,1/2097135)] (1/13231138)) (1/13231138) [s13430]
  · decide +kernel
  · exact addChild n13430 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13437 : Good 16 s13437 := by
  apply replay (s := s13437) 524288 11083508 31 [3,5,7,11,13,19,31,43,47,89,137,233,1103] (prices [(823,1/842751),(131071,1/2097135)] (2/11083507)) (2/11083507) [s13438,s13453]
  · decide +kernel
  · exact addChild n13438 (addChild n13453 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13456 : Good 16 s13456 := by
  apply replay (s := s13456) 524288 67025288 31 [3,5,7,13,19,31,43,47,59,89,103,233,1103] (prices [(823,1/842751),(8191,1/524223),(131071,1/2097135),(524287,1/524286)] (2/67025287)) (2/67025287) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13458 : Good 16 s13458 := by
  apply replay (s := s13458) 524288 6761468 31 [3,5,7,13,17,31,41,43,47,89,233,1103] (prices [(127,6016741/2517720136521),(751,1/3076095),(823,1/842751),(131071,1/2097135)] (2/6761467)) (2/6761467) [s13459]
  · decide +kernel
  · exact addChild n13459 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13463 : Good 16 s13463 := by
  apply replay (s := s13463) 524288 22312118 31 [3,5,7,13,31,43,47,89,137,233,443,1103] (prices [(127,21567391/8308206822471),(751,1/3076095),(823,1/842751),(131071,1/2097135),(524287,1/524286)] (2/22312117)) (2/22312117) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13466 : Good 16 s13466 := by
  apply replay (s := s13466) 524222 15719322 19 [3,5,11,13,17,19,31,41,43,1103] (prices [(823,1/842751),(131071,1/2097135)] (2/15719321)) (2/15719321) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13476 : Good 16 s13476 := by
  apply replay (s := s13476) 1048574 15900087 31 [3,5,7,13,31,47,233] (prices [(823,1/842751),(131071,1/2097135)] (1/7950043)) (1/7950043) [s13477]
  · decide +kernel
  · exact addChild n13477 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13479 : Good 16 s13479 := by
  apply replay (s := s13479) 1048574 15531479 31 [3,5,7,11,13,31,47,113,233,1103] (prices [(823,1/842751),(131071,1/2097135)] (1/7765739)) (1/7765739) []
  · decide +kernel
  · exact emptyChildren

private theorem n12943 : Good 17 s12943 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12944 : Good 17 s12944 := by
  apply replay (s := s12944) 16777184 413202634 31 [3,5,7,29,31,47,71,233,709,863,1531] (prices [(6007,1/24604671),(131071,1/33554175)] (2/413202633)) (2/413202633) [s12945,s12946,s12947,s12948,s12958]
  · decide +kernel
  · exact addChild n12945 (addChild n12946 (addChild n12947 (addChild n12948 (addChild n12958 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12963 : Good 17 s12963 := by
  apply replay (s := s12963) 16777184 253386841 31 [3,5,7,23,29,31,47,71,233,709,983,1531] (prices [(6007,1/24604671),(131071,1/33554175)] (1/126693420)) (1/126693420) [s12964,s12965,s12966,s12972]
  · decide +kernel
  · exact addChild n12964 (addChild n12965 (addChild n12966 (addChild n12972 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12973 : Good 17 s12973 := by
  apply replay (s := s12973) 16777184 257069349 31 [3,5,7,11,19,23,29,31,47,53,71,83,103,233,523,709,1531,6451] (prices [(6007,1/24604671),(131071,1/33554175)] (1/128534674)) (1/128534674) [s12974,s12975,s12982,s12987]
  · decide +kernel
  · exact addChild n12974 (addChild n12975 (addChild n12982 (addChild n12987 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12988 : Good 17 s12988 := by
  apply replay (s := s12988) 4194272 346439937 31 [3,5,7,23,29,31,47,53,83,103,233,523] (prices [(6007,1/24604671),(26161,1/6697215),(524287,1/8388591),(4194271,1/16777083)] (1/173219968)) (1/173219968) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12990 : Good 17 s12990 := by
  apply replay (s := s12990) 13394432 412768242 31 [3,5,7,11,13,31,47,71,233,709,863,1531] (prices [(6007,1/24604671),(131071,1/33554175)] (2/412768241)) (2/412768241) [s12991,s12992,s12993]
  · decide +kernel
  · exact addChild n12991 (addChild n12992 (addChild n12993 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13005 : Good 17 s13005 := by
  apply replay (s := s13005) 13394432 253223423 31 [3,5,7,11,13,19,23,31,47,71,233,709,983,1531] (prices [(6007,1/24604671),(131071,1/33554175)] (1/126611711)) (1/126611711) [s13006,s13007]
  · decide +kernel
  · exact addChild n13006 (addChild n13007 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13008 : Good 17 s13008 := by
  apply replay (s := s13008) 4194272 115449419 31 [3,5,7,11,23,29,31,47,83,103,233,523,769,1531] (prices [(6007,1/24604671),(26161,1/6697215),(4194271,1/16777083)] (1/57724709)) (1/57724709) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13010 : Good 17 s13010 := by
  apply replay (s := s13010) 4194272 57585193 31 [3,5,7,31,47,59,71,233,1531] (prices [(6007,1/24604671),(26161,1/6697215),(524287,1/8388591)] (1/28792596)) (1/28792596) [s13011]
  · decide +kernel
  · exact addChild n13011 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13015 : Good 17 s13015 := by
  apply replay (s := s13015) 2096894 25984847 31 [3,5,7,31,47,233,709] (prices [(26161,1/6697215),(131071,1/2097135),(1777807,1/1777806)] (1/12992423)) (1/12992423) []
  · decide +kernel
  · exact emptyChildren

private theorem n13022 : Good 17 s13022 := by
  exact enough (by decide +kernel)

private theorem n13023 : Good 17 s13023 := by
  exact enough (by decide +kernel)

private theorem n13024 : Good 17 s13024 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13025 : Good 17 s13025 := by
  apply replay (s := s13025) 49209344 812625420 31 [3,5,7,41,83,233,1013,1531,1723,5197] (prices [(23,698846537/46229805829300779)] (2/812625419)) (2/812625419) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13029 : Good 17 s13029 := by
  apply replay (s := s13029) 2096894 51224744 31 [3,5,7,11,19,29,31,47,73,103,151,233,709] (prices [(6007,1/24604671),(26161,1/6697215)] (2/51224743)) (2/51224743) [s13030,s13036,s13038]
  · decide +kernel
  · exact addChild n13030 (addChild n13036 (addChild n13038 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13039 : Good 17 s13039 := by
  apply replay (s := s13039) 2473454 43963663 31 [3,5,7,11,19,29,31,47,103,233,709] (prices [(26161,1/6697215),(524287,1/8388591)] (1/21981831)) (1/21981831) [s13040,s13051,s13058]
  · decide +kernel
  · exact addChild n13040 (addChild n13051 (addChild n13058 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13059 : Good 17 s13059 := by
  apply replay (s := s13059) 2096894 29887418 31 [3,5,7,11,31,47,151,233,709,983] (prices [(26161,1/6697215),(524287,1/8388591)] (2/29887417)) (2/29887417) [s13060]
  · decide +kernel
  · exact addChild n13060 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13062 : Good 17 s13062 := by
  apply replay (s := s13062) 2473454 43958741 31 [3,5,7,11,17,19,29,31,47,103,233,709,769,1531] (prices [(26161,1/6697215)] (1/21979370)) (1/21979370) [s13063,s13067]
  · decide +kernel
  · exact addChild n13063 (addChild n13067 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13069 : Good 17 s13069 := by
  apply replay (s := s13069) 2025104 26962149 31 [3,5,7,31,47,233,709,983,1531] (prices [(26161,1/6697215),(524287,1/8388591),(1236727,1/1236726)] (1/13481074)) (1/13481074) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13072 : Good 17 s13072 := by
  apply replay (s := s13072) 2025104 14361221 31 [3,5,7,31,47,233,709] (prices [(26161,1/6697215),(1048447,1/1048446),(1236727,1/1236726)] (1/7180610)) (1/7180610) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13076 : Good 17 s13076 := by
  apply replay (s := s13076) 1048574 17454241 31 [3,5,7,19,23,31,41,47,233,709,1447] (prices [(23,870913/861951461040),(26161,1/6697215)] (1/8727120)) (1/8727120) []
  · decide +kernel
  · exact emptyChildren

private theorem n13095 : Good 17 s13095 := by
  exact enough (by decide +kernel)

private theorem n13096 : Good 17 s13096 := by
  exact enough (by decide +kernel)

private theorem n13097 : Good 17 s13097 := by
  exact enough (by decide +kernel)

private theorem n13098 : Good 17 s13098 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13099 : Good 17 s13099 := by
  apply replay (s := s13099) 3761871448367 3761871448366 61 [3,5,7,13,23,29,31,37,59,127,223,331,431,433,857,2351,6361,13367,42293,179951] (fun _ => (2/3761871448365)) (2/3761871448365) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13102 : Good 17 s13102 := by
  apply replay (s := s13102) 26788352 338153758 31 [3,5,7,11,13,19,29,31,47,71,79,83,103,233,2099,6451] (prices [(6007,1/24604671),(131071,1/33554175)] (2/338153757)) (2/338153757) [s13103,s13104,s13105,s13106,s13107,s13108,s13109,s13116]
  · decide +kernel
  · exact addChild n13103 (addChild n13104 (addChild n13105 (addChild n13106 (addChild n13107 (addChild n13108 (addChild n13109 (addChild n13116 emptyChildren)))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13117 : Good 17 s13117 := by
  apply replay (s := s13117) 4194272 91934797 31 [3,5,7,13,29,31,41,47,71,79,103,233] (prices [(23,1834994/13487134195425),(6007,1/24604671),(131071,1/33554175),(524287,1/8388591)] (1/45967398)) (1/45967398) [s13118,s13119,s13122]
  · decide +kernel
  · exact addChild n13118 (addChild n13119 (addChild n13122 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13124 : Good 17 s13124 := by
  apply replay (s := s13124) 4194272 67459307 31 [3,5,7,13,31,47,71,233,983] (prices [(6007,1/24604671),(52321,1/3348543),(131071,1/33554175),(524287,1/8388591)] (1/33729653)) (1/33729653) [s13125]
  · decide +kernel
  · exact addChild n13125 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13128 : Good 17 s13128 := by
  apply replay (s := s13128) 4194272 49659987 31 [3,5,7,13,31,47,71,233] (prices [(6007,1/24604671),(52321,1/3348543),(524287,1/8388591)] (1/24829993)) (1/24829993) [s13129]
  · decide +kernel
  · exact addChild n13129 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13130 : Good 17 s13130 := by
  apply replay (s := s13130) 4194272 53045310 31 [3,5,7,13,29,31,47,103,233] (prices [(23,104642/895461788155),(6007,1/24604671),(52321,1/3348543),(524287,1/8388591),(4194271,1/16777083)] (2/53045309)) (2/53045309) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13142 : Good 17 s13142 := by
  apply replay (s := s13142) 524222 4898330 19 [3,5,11,13,19,29,43,71,173,641] (prices [(131071,1/2097135)] (2/4898329)) (2/4898329) [s13143]
  · decide +kernel
  · exact addChild n13143 emptyChildren

private theorem n13151 : Good 17 s13151 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13152 : Good 17 s13152 := by
  apply replay (s := s13152) 13394432 116061046 31 [3,5,7,13,19,31,47,79,233] (prices [(16381,1/16774143),(524287,1/8388591),(6152191,1/24608763)] (2/116061045)) (2/116061045) [s13153]
  · decide +kernel
  · exact addChild n13153 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13156 : Good 17 s13156 := by
  apply replay (s := s13156) 1048574 19364584 31 [3,5,7,19,31,47,71,151,233,709] (prices [(23,1926609/2178625320137),(751,1/3076095),(26161,1/6697215),(131071,1/2097135)] (2/19364583)) (2/19364583) []
  · decide +kernel
  · exact emptyChildren

private theorem n13180 : Good 17 s13180 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13182 : Good 17 s13182 := by
  apply replay (s := s13182) 16777184 178665421 31 [3,5,7,13,19,23,31,37,47,79,113,181,233,641] (prices [(127,254135/12765578748346),(16381,1/16774143)] (1/89332710)) (1/89332710) [s13183]
  · decide +kernel
  · exact addChild n13183 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13189 : Good 17 s13189 := by
  apply replay (s := s13189) 1674272 26347273 31 [3,5,7,13,17,19,31,41,47,71,233,1447] (prices [(52321,1/3348543)] (1/13173636)) (1/13173636) [s13190,s13191]
  · decide +kernel
  · exact addChild n13190 (addChild n13191 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13192 : Good 17 s13192 := by
  apply replay (s := s13192) 1674272 30105727 31 [3,5,7,13,19,31,47,71,137,233] (prices [(52321,1/3348543),(524287,1/8388591)] (1/15052863)) (1/15052863) [s13193,s13196]
  · decide +kernel
  · exact addChild n13193 (addChild n13196 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13198 : Good 17 s13198 := by
  apply replay (s := s13198) 1048574 9546490 31 [3,5,7,19,31,47,71,233] (prices [(52321,1/837135),(1048447,1/1048446)] (2/9546489)) (2/9546489) [s13199]
  · decide +kernel
  · exact addChild n13199 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13202 : Good 17 s13202 := by
  apply replay (s := s13202) 524288 5865762 31 [3,5,7,11,13,31,47,71,173,233,709] (prices [(126583,1/506331),(131071,1/2097135)] (2/5865761)) (2/5865761) [s13203,s13207]
  · decide +kernel
  · exact addChild n13203 (addChild n13207 emptyChildren)

private theorem n13215 : Good 17 s13215 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13216 : Good 17 s13216 := by
  apply replay (s := s13216) 3555248 46052472 31 [3,5,7,11,13,29,31,41,47,59,103,233] (prices [(16381,1/16774143),(131071,1/2097135)] (2/46052471)) (2/46052471) [s13217]
  · decide +kernel
  · exact addChild n13217 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13227 : Good 17 s13227 := by
  apply replay (s := s13227) 524288 5001908 31 [3,5,7,11,13,17,19,29,31,41,47,233] (prices [(126583,1/506331),(131071,1/2097135),(154591,1/618363)] (2/5001907)) (2/5001907) [s13228]
  · decide +kernel
  · exact addChild n13228 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13292 : Good 17 s13292 := by
  apply replay (s := s13292) 90166184 2762925650 31 [3,5,7,17,19,23,31,41,71,103,139,233,643,761,1201,3947,4253,5197,21841] (fun _ => (2/2762925649)) (2/2762925649) [s13293]
  · decide +kernel
  · exact addChild n13293 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13300 : Good 17 s13300 := by
  apply replay (s := s13300) 22368254 869038588 31 [3,5,7,11,19,31,37,41,233,761,2399,5197] (fun _ => (2/869038587)) (2/869038587) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13304 : Good 17 s13304 := by
  apply replay (s := s13304) 24100862 660702886 31 [3,5,7,11,19,23,31,37,41,199,233,643,761,5197] (fun _ => (2/660702885)) (2/660702885) [s13305]
  · decide +kernel
  · exact addChild n13305 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13312 : Good 17 s13312 := by
  apply replay (s := s13312) 24100862 679314430 31 [3,5,7,11,23,31,41,101,113,233,761,5197] (fun _ => (2/679314429)) (2/679314429) []
  · decide +kernel
  · exact emptyChildren

private theorem n13328 : Good 17 s13328 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13329 : Good 17 s13329 := by
  apply replay (s := s13329) 22368224 289701587 31 [3,5,7,11,13,29,31,101,233] (prices [(12050431,1/12050430)] (1/144850793)) (1/144850793) [s13330]
  · decide +kernel
  · exact addChild n13330 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13333 : Good 17 s13333 := by
  apply replay (s := s13333) 9685064 149442058 31 [3,5,7,13,31,233,2399] (prices [(699007,1/11184111)] (2/149442057)) (2/149442057) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13357 : Good 17 s13357 := by
  apply replay (s := s13357) 524222 2977440 19 [3,13,17,137,179] (prices [(69151,1/276603),(154591,1/618363)] (2/2977439)) (2/2977439) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13377 : Good 17 s13377 := by
  apply replay (s := s13377) 2147483648 54853709541 56 [3,5,7,11,17,19,23,31,37,41,127,223,431,839,2351,6361,8069,9241,11393,13367] (fun _ => (1/27426854770)) (1/27426854770) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13428 : Good 17 s13428 := by
  apply replay (s := s13428) 1048574 52758263 31 [3,5,7,13,19,31,43,47,59,191,233,1103] (prices [(607,24599408/46947546160713),(823,1/842751),(16381,1/16774143),(131071,1/2097135),(524287,1/8388591)] (1/26379131)) (1/26379131) [s13429]
  · decide +kernel
  · exact addChild n13429 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13436 : Good 17 s13436 := by
  apply replay (s := s13436) 524288 5714116 31 [3,5,7,11,13,19,31,43,47,89,233,1103] (prices [(823,1/842751),(8191,1/524223),(131071,1/2097135)] (2/5714115)) (2/5714115) [s13437,s13456]
  · decide +kernel
  · exact addChild n13437 (addChild n13456 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13457 : Good 17 s13457 := by
  apply replay (s := s13457) 524288 5374946 31 [3,5,7,11,13,29,31,43,47,89,233,1103] (prices [(127,4630219/2001430645035),(823,1/842751),(131071,1/2097135)] (2/5374945)) (2/5374945) [s13458,s13463]
  · decide +kernel
  · exact addChild n13458 (addChild n13463 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13465 : Good 17 s13465 := by
  apply replay (s := s13465) 524222 4287459 19 [3,5,11,13,19,43,1103] (prices [(823,1/842751),(131071,1/2097135)] (1/2143729)) (1/2143729) [s13466]
  · decide +kernel
  · exact addChild n13466 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13475 : Good 17 s13475 := by
  apply replay (s := s13475) 1048574 11981956 31 [3,5,7,11,13,17,31,47,71,113,233,1103] (prices [(823,1/842751),(131071,1/2097135)] (2/11981955)) (2/11981955) [s13476,s13479]
  · decide +kernel
  · exact addChild n13476 (addChild n13479 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12919 : Good 18 s12919 := by
  apply replay (s := s12919) 33554168 474837350 31 [3,5,7,17,31,233] (prices [(6152191,1/24608763)] (2/474837349)) (2/474837349) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12942 : Good 18 s12942 := by
  apply replay (s := s12942) 4194272 74471723 31 [3,5,7,11,13,19,23,29,31,47,71,103,233,523,709] (prices [(23,1834994/13487134195425),(6007,1/24604671),(26161,1/6697215),(131071,1/33554175),(524287,1/8388591)] (1/37235861)) (1/37235861) [s12943,s12944,s12963,s12973,s12988]
  · decide +kernel
  · exact addChild n12943 (addChild n12944 (addChild n12963 (addChild n12973 (addChild n12988 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12989 : Good 18 s12989 := by
  apply replay (s := s12989) 4194272 74459012 31 [3,5,7,11,17,19,23,29,31,47,71,103,233,523,709,769,1531] (prices [(23,1834994/13487134195425),(6007,1/24604671),(26161,1/6697215),(131071,1/33554175)] (2/74459011)) (2/74459011) [s12990,s13005,s13008]
  · decide +kernel
  · exact addChild n12990 (addChild n13005 (addChild n13008 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13009 : Good 18 s13009 := by
  apply replay (s := s13009) 3555614 42345128 31 [3,5,7,31,47,233,709,1531] (prices [(26161,1/6697215),(131071,1/2097135),(524287,1/8388591)] (2/42345127)) (2/42345127) [s13010]
  · decide +kernel
  · exact addChild n13010 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13012 : Good 18 s13012 := by
  apply replay (s := s13012) 2025104 39774272 31 [3,5,7,23,31,47,233,709,983,1531] (prices [(26161,1/6697215),(131071,1/2097135),(524287,1/8388591)] (2/39774271)) (2/39774271) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13014 : Good 18 s13014 := by
  apply replay (s := s13014) 2096894 19838772 31 [3,5,7,31,47,233,709] (prices [(26161,1/6697215),(131071,1/2097135),(1777807,1/1777806)] (2/19838771)) (2/19838771) [s13015]
  · decide +kernel
  · exact addChild n13015 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13016 : Good 18 s13016 := by
  apply replay (s := s13016) 2025104 19185183 31 [3,5,7,23,31,47,233,709,983] (prices [(26161,1/6697215),(131071,1/2097135),(1048447,1/1048446)] (1/9592591)) (1/9592591) []
  · decide +kernel
  · exact emptyChildren

private theorem n13019 : Good 18 s13019 := by
  exact enough (by decide +kernel)

private theorem n13020 : Good 18 s13020 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13021 : Good 18 s13021 := by
  apply replay (s := s13021) 49209344 575171179 31 [3,5,7,11,13,19,29,31,41,47,83,103,137,233,709,761,1013,1531,5197] (prices [(23,76898716/5453527799288583),(5503,84843023/3168859591496760)] (1/287585589)) (1/287585589) [s13022,s13023,s13024,s13025]
  · decide +kernel
  · exact addChild n13022 (addChild n13023 (addChild n13024 (addChild n13025 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13026 : Good 18 s13026 := by
  apply replay (s := s13026) 2025104 91068027 31 [3,5,7,11,13,31,47,137,151,233,709,761,983] (prices [(6007,1/24604671),(26161,1/6697215)] (1/45534013)) (1/45534013) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13028 : Good 18 s13028 := by
  apply replay (s := s13028) 2025104 24561214 31 [3,5,7,11,19,29,31,47,103,151,233,709] (prices [(26161,1/6697215),(524287,1/8388591),(1048447,1/1048446)] (2/24561213)) (2/24561213) [s13029,s13039,s13059]
  · decide +kernel
  · exact addChild n13029 (addChild n13039 (addChild n13059 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13061 : Good 18 s13061 := by
  apply replay (s := s13061) 1236728 24559678 31 [3,5,7,11,19,31,47,151,233,709,1531] (prices [(23,7511525/8289308502009),(26161,1/6697215)] (2/24559677)) (2/24559677) [s13062]
  · decide +kernel
  · exact addChild n13062 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13068 : Good 18 s13068 := by
  apply replay (s := s13068) 2025104 22757589 31 [3,5,7,11,17,19,29,31,47,103,233,709,1531] (prices [(26161,1/6697215),(524287,1/8388591),(1236727,1/1236726)] (1/11378794)) (1/11378794) [s13069]
  · decide +kernel
  · exact addChild n13069 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13071 : Good 18 s13071 := by
  apply replay (s := s13071) 2025104 13647596 31 [3,5,7,11,19,31,47,103,233,709] (prices [(26161,1/6697215),(1048447,1/1048446),(1236727,1/1236726)] (2/13647595)) (2/13647595) [s13072]
  · decide +kernel
  · exact addChild n13072 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13075 : Good 18 s13075 := by
  apply replay (s := s13075) 1048574 12741221 31 [3,5,7,17,19,23,29,31,41,43,47,233,709] (prices [(23,5481707/5662854340830)] (1/6370610)) (1/6370610) [s13076]
  · decide +kernel
  · exact addChild n13076 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13080 : Good 18 s13080 := by
  apply replay (s := s13080) 210944 2508490 19 [3,5,11,13,17,41,43] (prices [(8191,1/131055),(154591,1/618363)] (2/2508489)) (2/2508489) []
  · decide +kernel
  · exact emptyChildren

private theorem n13087 : Good 18 s13087 := by
  exact enough (by decide +kernel)

private theorem n13088 : Good 18 s13088 := by
  exact enough (by decide +kernel)

private theorem n13089 : Good 18 s13089 := by
  exact enough (by decide +kernel)

private theorem n13090 : Good 18 s13090 := by
  exact enough (by decide +kernel)

private theorem n13091 : Good 18 s13091 := by
  exact enough (by decide +kernel)

private theorem n13092 : Good 18 s13092 := by
  exact enough (by decide +kernel)

private theorem n13093 : Good 18 s13093 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13094 : Good 18 s13094 := by
  apply replay (s := s13094) 27431272448 675227081127 59 [3,5,7,19,23,31,37,41,61,127,223,233,431,769,827,857,2351,3343,6361,13367,42293] (prices [(52321,1/54862544895)] (1/337613540563)) (1/337613540563) [s13095,s13096,s13097,s13098,s13099]
  · decide +kernel
  · exact addChild n13095 (addChild n13096 (addChild n13097 (addChild n13098 (addChild n13099 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13101 : Good 18 s13101 := by
  apply replay (s := s13101) 4194272 41407808 31 [3,5,7,13,19,29,31,43,47,71,103,233] (prices [(23,29349277/249658641471855),(52321,1/3348543),(524287,1/8388591)] (2/41407807)) (2/41407807) [s13102,s13117,s13124,s13128,s13130]
  · decide +kernel
  · exact addChild n13102 (addChild n13117 (addChild n13124 (addChild n13128 (addChild n13130 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13131 : Good 18 s13131 := by
  apply replay (s := s13131) 1674272 16688745 31 [3,5,7,31,41,47,233] (prices [(23,7331821/8449102212972),(131071,1/2097135)] (1/8344372)) (1/8344372) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13141 : Good 18 s13141 := by
  apply replay (s := s13141) 262112 3461024 19 [3,5,11,13,19,29,43,71,173,641] (prices [(8191,1/524223)] (2/3461023)) (2/3461023) [s13142]
  · decide +kernel
  · exact addChild n13142 emptyChildren

private theorem n13149 : Good 18 s13149 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13150 : Good 18 s13150 := by
  apply replay (s := s13150) 6152192 81777944 31 [3,5,7,13,31,43,47,71,79,89,233,641,709,877] (prices [(16381,1/16774143),(26161,1/6697215),(524287,1/8388591)] (2/81777943)) (2/81777943) [s13151,s13152]
  · decide +kernel
  · exact addChild n13151 (addChild n13152 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13155 : Good 18 s13155 := by
  apply replay (s := s13155) 1048574 14141444 31 [3,5,7,13,19,31,43,47,71,151,233,709] (prices [(23,12116341/14318932251093),(751,1/3076095),(26161,1/6697215),(131071,1/2097135)] (2/14141443)) (2/14141443) [s13156]
  · decide +kernel
  · exact addChild n13156 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13179 : Good 18 s13179 := by
  apply replay (s := s13179) 1237442 93286631 31 [3,5,7,11,13,19,23,31,37,47,71,79,101,113,227,233,457,547] (prices [(103,3045700090627/75149179074133374681),(6007,34437092/569338704349245),(16381,1/16774143)] (1/46643315)) (1/46643315) [s13180]
  · decide +kernel
  · exact addChild n13180 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13181 : Good 18 s13181 := by
  apply replay (s := s13181) 2474882 63700178 31 [3,5,7,11,13,19,31,37,47,113,233] (prices [(16381,1/16774143),(524287,1/8388591)] (2/63700177)) (2/63700177) [s13182]
  · decide +kernel
  · exact addChild n13182 emptyChildren

private theorem n13186 : Good 18 s13186 := by
  exact enough (by decide +kernel)

private theorem n13187 : Good 18 s13187 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13188 : Good 18 s13188 := by
  apply replay (s := s13188) 524288 10815833 31 [3,5,7,13,19,31,47,71,89,137,173,233] (prices [(52321,1/837135)] (1/5407916)) (1/5407916) [s13189,s13192]
  · decide +kernel
  · exact addChild n13189 (addChild n13192 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13197 : Good 18 s13197 := by
  apply replay (s := s13197) 1048448 7776339 31 [3,5,7,19,31,47,71,233] (prices [(52321,1/837135),(524287,1/524286)] (1/3888169)) (1/3888169) [s13198]
  · decide +kernel
  · exact addChild n13198 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13201 : Good 18 s13201 := by
  apply replay (s := s13201) 262112 11284166 19 [3,5,7,11,13,19,71,173,709] (prices [(8191,1/524223),(126583,1/506331),(131071,1/2097135)] (2/11284165)) (2/11284165) [s13202]
  · decide +kernel
  · exact addChild n13202 emptyChildren

private theorem n13213 : Good 18 s13213 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13214 : Good 18 s13214 := by
  apply replay (s := s13214) 1674272 85745852 31 [3,5,7,11,13,19,31,41,47,71,79,89,173,233,359] (prices [(23,82190605/152423796892173),(6007,1/24604671),(16381,1/16774143),(52321,1/3348543),(131071,1/2097135)] (2/85745851)) (2/85745851) [s13215,s13216]
  · decide +kernel
  · exact addChild n13215 (addChild n13216 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13219 : Good 18 s13219 := by
  apply replay (s := s13219) 131072 4467785 19 [3,5,7,11,13,19,29,71,173,233,359,641,709] (prices [(131071,1/2097135)] (1/2233892)) (1/2233892) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13226 : Good 18 s13226 := by
  apply replay (s := s13226) 154592 2909769 19 [3,5,7,11,13,17,19,23,29,233] (prices [(126583,1/506331)] (1/1454884)) (1/1454884) [s13227]
  · decide +kernel
  · exact addChild n13227 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13235 : Good 18 s13235 := by
  apply replay (s := s13235) 126584 2523462 17 [3,5,7,19,89,233] (prices [(4831,1/77295),(52321,1/837135),(126583,1/506331)] (2/2523461)) (2/2523461) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13277 : Good 18 s13277 := by
  apply replay (s := s13277) 22368254 291894825 31 [3,5,7,11,17,29,31,37,199,233,643] (prices [(12050431,1/12050430)] (1/145947412)) (1/145947412) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13287 : Good 18 s13287 := by
  apply replay (s := s13287) 16777184 6799485725 31 [3,5,7,17,19,23,31,41,43,71,233,643,761,4253,5197] (fun _ => (1/3399742862)) (1/3399742862) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13289 : Good 18 s13289 := by
  apply replay (s := s13289) 16777184 2940970152 31 [3,5,7,17,19,23,31,41,71,233,761,2399,4253,5197] (prices [(43,2850803969/132588024945816741)] (2/2940970151)) (2/2940970151) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13291 : Good 18 s13291 := by
  apply replay (s := s13291) 24100862 714672422 31 [3,5,7,11,19,23,31,41,103,233,643,761,4253,5197] (prices [(43,624506239/32219641791133311)] (2/714672421)) (2/714672421) [s13292]
  · decide +kernel
  · exact addChild n13292 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13295 : Good 18 s13295 := by
  apply replay (s := s13295) 24100862 539941025 31 [3,5,7,11,23,31,41,103,233,643,761,4253,5197] (prices [(43,224887421/12171105159812592)] (1/269970512)) (1/269970512) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13299 : Good 18 s13299 := by
  apply replay (s := s13299) 22368254 411858680 31 [3,5,7,11,19,31,41,61,233,761,2399] (fun _ => (2/411858679)) (2/411858679) [s13300]
  · decide +kernel
  · exact addChild n13300 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13303 : Good 18 s13303 := by
  apply replay (s := s13303) 22368254 1140166365 31 [3,5,7,11,19,31,41,61,199,233,643,761,5197] (prices [(12050431,1/12050430)] (1/570083182)) (1/570083182) [s13304]
  · decide +kernel
  · exact addChild n13304 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13306 : Good 18 s13306 := by
  apply replay (s := s13306) 22368254 998781986 31 [3,5,7,11,31,37,41,199,233,643,761,5197] (prices [(12050431,1/12050430)] (2/998781985)) (2/998781985) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13311 : Good 18 s13311 := by
  apply replay (s := s13311) 24100862 376284114 31 [3,5,7,11,31,41,101,113,233,761] (fun _ => (2/376284113)) (2/376284113) [s13312]
  · decide +kernel
  · exact addChild n13312 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13327 : Good 18 s13327 := by
  apply replay (s := s13327) 12050432 180948250 31 [3,5,7,13,29,31,47,233] (prices [(1471,32477899/2518635325069908),(699007,1/11184111)] (2/180948249)) (2/180948249) [s13328,s13329]
  · decide +kernel
  · exact addChild n13328 (addChild n13329 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13332 : Good 18 s13332 := by
  apply replay (s := s13332) 9685064 355601673 31 [3,5,7,11,13,31,47,199,233,643] (prices [(1471,1/6025215),(699007,1/11184111)] (1/177800836)) (1/177800836) [s13333]
  · decide +kernel
  · exact addChild n13333 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13335 : Good 18 s13335 := by
  apply replay (s := s13335) 2096894 57319885 31 [3,5,7,13,31,47,233] (prices [(1471,1/6025215),(524287,1/8388591),(699007,1/11184111)] (1/28659942)) (1/28659942) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13340 : Good 18 s13340 := by
  apply replay (s := s13340) 2096894 45197099 31 [3,5,7,13,17,31,47,233] (prices [(127,18993401/81471113730252),(1471,1/6025215),(1132447,1/18119151)] (1/22598549)) (1/22598549) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13356 : Good 18 s13356 := by
  apply replay (s := s13356) 524222 2607235 19 [3,13,17,41,137,179] (prices [(69151,1/276603),(154591,1/618363)] (1/1303617)) (1/1303617) [s13357]
  · decide +kernel
  · exact addChild n13357 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13358 : Good 18 s13358 := by
  apply replay (s := s13358) 524222 2652288 19 [3,13,17,71] (prices [(43,177571/84271114851),(823,1/842751),(69151,1/276603),(154591,1/618363)] (2/2652287)) (2/2652287) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13376 : Good 18 s13376 := by
  apply replay (s := s13376) 2147483648 27180756136 56 [3,5,7,11,17,23,31,37,127,223,431,839,2351,6361,7247,8069,11393,13367] (fun _ => (2/27180756135)) (2/27180756135) [s13377]
  · decide +kernel
  · exact addChild n13377 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13378 : Good 18 s13378 := by
  apply replay (s := s13378) 2147483648 89771826720 56 [3,5,7,11,17,19,23,31,37,127,223,431,839,2351,6361,8069,9241,13367] (prices [(127,1/2130706431),(5503,1/1442578431)] (2/89771826719)) (2/89771826719) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13390 : Good 18 s13390 := by
  apply replay (s := s13390) 994184 38559954 31 [3,5,7,13,31,47,233,509] (prices [(16381,1/16774143),(131071,1/2097135),(524287,1/524286)] (2/38559953)) (2/38559953) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13391 : Good 18 s13391 := by
  apply replay (s := s13391) 1048574 14221557 31 [3,5,7,23,31,47,233,509] (prices [(151,3786967/23634882134958),(823,1/842751),(131071,1/2097135)] (1/7110778)) (1/7110778) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13393 : Good 18 s13393 := by
  apply replay (s := s13393) 1048574 39087665 31 [3,5,7,17,31,47,103,233] (prices [(127,336517/243907023360),(823,1/842751),(16381,1/16774143),(131071,1/2097135)] (1/19543832)) (1/19543832) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13427 : Good 18 s13427 := by
  apply replay (s := s13427) 524288 9472688 31 [3,5,7,11,13,19,29,31,43,47,191,233,1103] (prices [(607,5913241/16858758925701),(823,1/842751),(131071,1/2097135)] (2/9472687)) (2/9472687) [s13428]
  · decide +kernel
  · exact addChild n13428 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13431 : Good 18 s13431 := by
  apply replay (s := s13431) 524288 6802305 31 [3,5,7,11,13,29,31,43,47,149,191,233,1103] (prices [(127,3028789/1266463162176),(751,1/3076095),(823,1/842751),(131071,1/2097135),(524287,1/524286)] (1/3401152)) (1/3401152) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13435 : Good 18 s13435 := by
  apply replay (s := s13435) 262112 11435065 19 [3,5,7,11,13,19,29,31,43,89,1103] (prices [(127,1781723/709665789372),(751,1/3076095),(823,1/842751),(8191,1/524223),(131071,1/2097135)] (1/5717532)) (1/5717532) [s13436,s13457]
  · decide +kernel
  · exact addChild n13436 (addChild n13457 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13464 : Good 18 s13464 := by
  apply replay (s := s13464) 262112 3144467 19 [3,5,11,13,19,43,1103] (prices [(823,1/842751),(8191,1/524223)] (1/1572233)) (1/1572233) [s13465]
  · decide +kernel
  · exact addChild n13465 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13468 : Good 18 s13468 := by
  apply replay (s := s13468) 190754 7739655 19 [3,5,13,19,43,89,1103] (prices [(823,1/842751),(8191,1/131055)] (1/3869827)) (1/3869827) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13474 : Good 18 s13474 := by
  apply replay (s := s13474) 524288 7400973 31 [3,5,7,11,13,19,31,47,179,233,1103] (prices [(127,3328123/1377924068418),(823,1/842751),(131071,1/2097135)] (1/3700486)) (1/3700486) [s13475]
  · decide +kernel
  · exact addChild n13475 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13483 : Good 18 s13483 := by
  apply replay (s := s13483) 155384 1762973 19 [3,5,7,11,13,17,19,37,71,89] (prices [(43,88015029731/13793982218841450),(733,509123/328232771418),(823,1/842751),(8191,1/131055)] (1/881486)) (1/881486) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12918 : Good 19 s12918 := by
  apply replay (s := s12918) 33554168 322642802 31 [3,5,7,17,19,31,229,233] (prices [(6152191,1/24608763)] (2/322642801)) (2/322642801) [s12919]
  · decide +kernel
  · exact addChild n12919 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12920 : Good 19 s12920 := by
  apply replay (s := s12920) 13394432 811168402 31 [3,5,7,11,13,17,31,41,139,233] (prices [(4194271,1/16777083),(6152191,1/24608763)] (2/811168401)) (2/811168401) []
  · decide +kernel
  · exact emptyChildren

private theorem n12933 : Good 19 s12933 := by
  exact enough (by decide +kernel)

private theorem n12934 : Good 19 s12934 := by
  exact enough (by decide +kernel)

private theorem n12935 : Good 19 s12935 := by
  exact enough (by decide +kernel)

private theorem n12936 : Good 19 s12936 := by
  exact enough (by decide +kernel)

private theorem n12937 : Good 19 s12937 := by
  exact enough (by decide +kernel)

private theorem n12939 : Good 19 s12939 := by
  exact enough (by decide +kernel)

private theorem n12940 : Good 19 s12940 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12941 : Good 19 s12941 := by
  apply replay (s := s12941) 2025104 30765712 31 [3,5,7,11,13,17,19,23,29,31,43,47,103,233,523,709,769,1531] (prices [(26161,1/6697215),(131071,1/2097135),(524287,1/8388591)] (2/30765711)) (2/30765711) [s12942,s12989,s13009,s13012]
  · decide +kernel
  · exact addChild n12942 (addChild n12989 (addChild n13009 (addChild n13012 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13013 : Good 19 s13013 := by
  apply replay (s := s13013) 2025104 17450362 31 [3,5,7,11,13,19,23,31,47,103,233,523,709] (prices [(26161,1/6697215),(131071,1/2097135),(1048447,1/1048446)] (2/17450361)) (2/17450361) [s13014,s13016]
  · decide +kernel
  · exact addChild n13014 (addChild n13016 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13018 : Good 19 s13018 := by
  apply replay (s := s13018) 2025104 45551359 31 [3,5,7,11,13,19,29,31,41,43,47,73,103,137,151,233,709,761] (prices [(26161,1/6697215)] (1/22775679)) (1/22775679) [s13019,s13020,s13021,s13026]
  · decide +kernel
  · exact addChild n13019 (addChild n13020 (addChild n13021 (addChild n13026 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13027 : Good 19 s13027 := by
  apply replay (s := s13027) 1236728 16152503 31 [3,5,7,19,31,43,47,151,233,709] (prices [(23,7063700/8177616026301),(26161,1/6697215)] (1/8076251)) (1/8076251) [s13028,s13061,s13068]
  · decide +kernel
  · exact addChild n13028 (addChild n13061 (addChild n13068 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13070 : Good 19 s13070 := by
  apply replay (s := s13070) 1236728 10696612 31 [3,5,7,19,31,47,151,233,709] (prices [(23,963501/1203429351629),(1048447,1/1048446)] (2/10696611)) (2/10696611) [s13071]
  · decide +kernel
  · exact addChild n13071 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13074 : Good 19 s13074 := by
  apply replay (s := s13074) 524288 7354043 31 [3,5,7,17,19,29,31,41,43,47,233,709] (prices [(23,2788118/3268514997963)] (1/3677021)) (1/3677021) [s13075]
  · decide +kernel
  · exact addChild n13075 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13079 : Good 19 s13079 := by
  apply replay (s := s13079) 210944 2026522 19 [3,5,11,13,17,19,29,41,43] (prices [(8191,1/131055),(154591,1/618363)] (2/2026521)) (2/2026521) [s13080]
  · decide +kernel
  · exact addChild n13080 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13086 : Good 19 s13086 := by
  apply replay (s := s13086) 116067254 4041512579 31 [3,5,7,13,17,19,29,31,37,41,43,47,53,71,79,89,101,167,173,233,269,641,827] (prices [(5503,88372657/61623690505319040)] (1/2020756289)) (1/2020756289) [s13087,s13088,s13089,s13090,s13091,s13092,s13093,s13094]
  · decide +kernel
  · exact addChild n13087 (addChild n13088 (addChild n13089 (addChild n13090 (addChild n13091 (addChild n13092 (addChild n13093 (addChild n13094 emptyChildren)))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13100 : Good 19 s13100 := by
  apply replay (s := s13100) 1674272 13359616 31 [3,5,7,11,13,19,31,43,47,71,89,173,233] (prices [(23,3778171/4509097175955),(52321,1/3348543),(131071,1/2097135)] (2/13359615)) (2/13359615) [s13101,s13131]
  · decide +kernel
  · exact addChild n13101 (addChild n13131 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13133 : Good 19 s13133 := by
  apply replay (s := s13133) 131072 3480752 19 [3,5,7,11,13,19,29,43,71,173,641,709] (fun _ => (2/3480751)) (2/3480751) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13140 : Good 19 s13140 := by
  apply replay (s := s13140) 190754 8221783 19 [3,5,7,11,13,17,29,43,71,173,641] (prices [(127,1137337/957673167360),(751,1/3076095),(8191,1/131055),(131071,1/2097135)] (1/4110891)) (1/4110891) [s13141]
  · decide +kernel
  · exact addChild n13141 emptyChildren

private theorem n13147 : Good 19 s13147 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13148 : Good 19 s13148 := by
  apply replay (s := s13148) 524288 16275922 31 [3,5,7,13,19,29,31,43,47,71,97,173,233,641,709] (prices [(751,1/3076095),(26161,1/6697215)] (2/16275921)) (2/16275921) [s13149,s13150]
  · decide +kernel
  · exact addChild n13149 (addChild n13150 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13154 : Good 19 s13154 := by
  apply replay (s := s13154) 524288 8267426 31 [3,5,7,11,13,19,29,31,43,47,71,151,173,233,709] (prices [(23,6242323/8371189451175),(751,1/3076095),(131071,1/2097135)] (2/8267425)) (2/8267425) [s13155]
  · decide +kernel
  · exact addChild n13155 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13158 : Good 19 s13158 := by
  apply replay (s := s13158) 131072 1512779 19 [3,5,11,13,19,29,43,71,173] (prices [(103,1/105471),(127,661013/72141357264)] (1/756389)) (1/756389) []
  · decide +kernel
  · exact emptyChildren

private theorem n13174 : Good 19 s13174 := by
  exact enough (by decide +kernel)

private theorem n13175 : Good 19 s13175 := by
  exact enough (by decide +kernel)

private theorem n13176 : Good 19 s13176 := by
  exact enough (by decide +kernel)

private theorem n13177 : Good 19 s13177 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13178 : Good 19 s13178 := by
  apply replay (s := s13178) 1237442 31335740 31 [3,5,7,11,13,17,19,23,31,47,71,101,113,227,233,457,547] (prices [(524287,1/8388591)] (2/31335739)) (2/31335739) [s13179,s13181]
  · decide +kernel
  · exact addChild n13179 (addChild n13181 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13185 : Good 19 s13185 := by
  apply replay (s := s13185) 524288 4963732 31 [3,5,7,19,31,47,71,89,173,233,269] (prices [(8191,1/524223),(52321,1/837135)] (2/4963731)) (2/4963731) [s13186,s13187,s13188,s13197]
  · decide +kernel
  · exact addChild n13186 (addChild n13187 (addChild n13188 (addChild n13197 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13200 : Good 19 s13200 := by
  apply replay (s := s13200) 131072 5749114 19 [3,5,7,13,19,71,173,709] (prices [(8191,1/131055),(126583,1/506331)] (2/5749113)) (2/5749113) [s13201]
  · decide +kernel
  · exact addChild n13201 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13209 : Good 19 s13209 := by
  apply replay (s := s13209) 131072 2158175 19 [3,5,7,11,13,19,71,173] (prices [(8191,1/131055)] (1/1079087)) (1/1079087) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13212 : Good 19 s13212 := by
  apply replay (s := s13212) 131072 4346030 19 [3,5,7,19,71,83,89,173,233,269,359] (prices [(52321,1/837135)] (2/4346029)) (2/4346029) [s13213,s13214]
  · decide +kernel
  · exact addChild n13213 (addChild n13214 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13218 : Good 19 s13218 := by
  apply replay (s := s13218) 131072 2259706 19 [3,5,7,13,19,29,71,173,233,359] (fun _ => (2/2259705)) (2/2259705) [s13219]
  · decide +kernel
  · exact addChild n13219 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13225 : Good 19 s13225 := by
  apply replay (s := s13225) 131072 5196059 19 [3,5,7,11,17,19,29,233] (prices [(4831,1/77295),(126583,1/506331)] (1/2598029)) (1/2598029) [s13226]
  · decide +kernel
  · exact addChild n13226 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13229 : Good 19 s13229 := by
  apply replay (s := s13229) 131072 5777893 19 [3,5,7,11,13,17,19,29,233] (prices [(4831,1/77295),(131071,1/2097135)] (1/2888946)) (1/2888946) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13234 : Good 19 s13234 := by
  apply replay (s := s13234) 126584 706942 17 [3,5,7,19,89,269] (prices [(4831,1/77295)] (2/706941)) (2/706941) [s13235]
  · decide +kernel
  · exact addChild n13235 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13271 : Good 19 s13271 := by
  apply replay (s := s13271) 8096384 401032179 31 [3,5,7,11,17,29,31,47,233,643,1447,4253] (fun _ => (1/200516089)) (1/200516089) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13272 : Good 19 s13272 := by
  apply replay (s := s13272) 9685064 315566506 31 [3,5,7,11,17,29,31,41,233,1447,2399,4253] (fun _ => (2/315566505)) (2/315566505) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13276 : Good 19 s13276 := by
  apply replay (s := s13276) 22368254 212620660 31 [3,5,7,13,29,31,199,233,643,1447] (prices [(12050431,1/12050430)] (2/212620659)) (2/212620659) [s13277]
  · decide +kernel
  · exact addChild n13277 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13284 : Good 19 s13284 := by
  apply replay (s := s13284) 16777184 362421279 31 [3,5,7,11,19,31,41,103,199,233,643,761,2213] (prices [(43,136127548/8169535728205149)] (1/181210639)) (1/181210639) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13286 : Good 19 s13286 := by
  apply replay (s := s13286) 16777184 466373773 31 [3,5,7,11,31,41,47,137,233,643,761,4253] (fun _ => (1/233186886)) (1/233186886) [s13287]
  · decide +kernel
  · exact addChild n13287 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13288 : Good 19 s13288 := by
  apply replay (s := s13288) 16777184 367233302 31 [3,5,7,11,31,41,233,761,2399,4253] (prices [(43,277067119/16556012327213391)] (2/367233301)) (2/367233301) [s13289]
  · decide +kernel
  · exact addChild n13289 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13290 : Good 19 s13290 := by
  apply replay (s := s13290) 24100862 346097245 31 [3,5,7,11,31,41,103,233,643,761,4253] (prices [(43,42655177/2600522257683534)] (1/173048622)) (1/173048622) [s13291,s13295]
  · decide +kernel
  · exact addChild n13291 (addChild n13295 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13298 : Good 19 s13298 := by
  apply replay (s := s13298) 16777184 242071537 31 [3,5,7,11,13,31,41,233,761,2399] (prices [(11184127,1/11184126)] (1/121035768)) (1/121035768) [s13299]
  · decide +kernel
  · exact addChild n13299 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13302 : Good 19 s13302 := by
  apply replay (s := s13302) 22368254 242641075 31 [3,5,7,11,13,31,41,199,233,643,761] (prices [(12050431,1/12050430)] (1/121320537)) (1/121320537) [s13303,s13306]
  · decide +kernel
  · exact addChild n13303 (addChild n13306 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13307 : Good 19 s13307 := by
  apply replay (s := s13307) 16777184 212503305 31 [3,5,7,19,31,41,199,233,643,761] (prices [(1471,8061797/554597444752494),(11184127,1/11184126)] (1/106251652)) (1/106251652) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13310 : Good 19 s13310 := by
  apply replay (s := s13310) 22368224 254136813 31 [3,5,7,11,13,31,41,101,233,761] (prices [(12050431,1/12050430)] (1/127068406)) (1/127068406) [s13311]
  · decide +kernel
  · exact addChild n13311 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13320 : Good 19 s13320 := by
  apply replay (s := s13320) 9059552 94296099 31 [3,5,7,11,31,139,233,1531] (prices [(1471,1/6025215),(524287,1/8388591)] (1/47148049)) (1/47148049) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13326 : Good 19 s13326 := by
  apply replay (s := s13326) 2096894 49118815 31 [3,5,7,13,29,31,47,173,233,643] (prices [(1471,1/6025215),(699007,1/11184111)] (1/24559407)) (1/24559407) [s13327,s13332]
  · decide +kernel
  · exact addChild n13327 (addChild n13332 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13334 : Good 19 s13334 := by
  apply replay (s := s13334) 2096894 34050274 31 [3,5,7,13,29,31,47,233] (prices [(1471,1/6025215),(524287,1/8388591),(699007,1/11184111)] (2/34050273)) (2/34050273) [s13335]
  · decide +kernel
  · exact addChild n13335 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13339 : Good 19 s13339 := by
  apply replay (s := s13339) 2096894 29370561 31 [3,5,7,13,17,31,47,233] (prices [(127,2770033/13235651955360),(1471,1/6025215)] (1/14685280)) (1/14685280) [s13340]
  · decide +kernel
  · exact addChild n13340 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13341 : Good 19 s13341 := by
  apply replay (s := s13341) 1685504 81736141 31 [3,5,7,13,31,41,47,71,233] (prices [(127,6210487/24555906804060),(1471,12273293/55147251053790),(1048447,1/1048446)] (1/40868070)) (1/40868070) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13355 : Good 19 s13355 := by
  apply replay (s := s13355) 524222 2384227 19 [3,5,11,13,17,41,71] (prices [(43,280870/138882356613),(823,1/842751),(69151,1/276603),(154591,1/618363)] (1/1192113)) (1/1192113) [s13356,s13358]
  · decide +kernel
  · exact addChild n13356 (addChild n13358 emptyChildren)

private theorem n13370 : Good 19 s13370 := by
  exact enough (by decide +kernel)

private theorem n13371 : Good 19 s13371 := by
  exact enough (by decide +kernel)

private theorem n13372 : Good 19 s13372 := by
  exact enough (by decide +kernel)

private theorem n13373 : Good 19 s13373 := by
  exact enough (by decide +kernel)

private theorem n13374 : Good 19 s13374 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13375 : Good 19 s13375 := by
  apply replay (s := s13375) 2147483648 19418730198 56 [3,5,7,11,17,23,31,37,53,127,223,233,431,839,1381,2351,6361,7247,8069,13367,15541] (prices [(127,1/2130706431),(5503,1/1442578431)] (2/19418730197)) (2/19418730197) [s13376,s13378]
  · decide +kernel
  · exact addChild n13376 (addChild n13378 emptyChildren)

private theorem n13380 : Good 19 s13380 := by
  exact enough (by decide +kernel)

private theorem n13381 : Good 19 s13381 := by
  exact enough (by decide +kernel)

private theorem n13382 : Good 19 s13382 := by
  exact enough (by decide +kernel)

private theorem n13384 : Good 19 s13384 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13385 : Good 19 s13385 := by
  apply replay (s := s13385) 6647624 128777380 31 [3,5,7,29,31,47,113,233,313,617] (prices [(127,398613/4053568484576),(16381,1/16774143)] (2/128777379)) (2/128777379) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13389 : Good 19 s13389 := by
  apply replay (s := s13389) 1048574 10927944 31 [3,5,7,13,23,31,43,47,233,509] (prices [(823,1/842751),(131071,1/2097135)] (2/10927943)) (2/10927943) [s13390,s13391]
  · decide +kernel
  · exact addChild n13390 (addChild n13391 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13392 : Good 19 s13392 := by
  apply replay (s := s13392) 1048574 10209991 31 [3,5,7,13,17,31,43,47,71,103,233] (prices [(127,41963/33978846720),(823,1/842751),(131071,1/2097135)] (1/5104995)) (1/5104995) [s13393]
  · decide +kernel
  · exact addChild n13393 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13394 : Good 19 s13394 := by
  apply replay (s := s13394) 994184 9120618 31 [3,5,7,13,17,19,31,47,233,241] (prices [(127,7722857/6374216808960),(131071,1/2097135),(524287,1/524286)] (2/9120617)) (2/9120617) []
  · decide +kernel
  · exact emptyChildren

private theorem n13401 : Good 19 s13401 := by
  exact enough (by decide +kernel)

private theorem n13425 : Good 19 s13425 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13426 : Good 19 s13426 := by
  apply replay (s := s13426) 524288 5003589 31 [3,5,7,11,13,19,29,31,43,47,53,149,191,233,1103] (prices [(127,2129431/931575519222),(823,1/842751),(131071,1/2097135)] (1/2501794)) (1/2501794) [s13427,s13431]
  · decide +kernel
  · exact addChild n13427 (addChild n13431 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13432 : Good 19 s13432 := by
  apply replay (s := s13432) 190754 3231055 19 [3,5,7,11,19,43,191,233,1103] (prices [(823,1/842751)] (1/1615527)) (1/1615527) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13434 : Good 19 s13434 := by
  apply replay (s := s13434) 190754 7671406 19 [3,5,7,11,13,19,29,43,1103] (prices [(127,769631/317394153335),(751,1/3076095),(823,1/842751),(8191,1/131055),(131071,1/2097135)] (2/7671405)) (2/7671405) [s13435,s13464]
  · decide +kernel
  · exact addChild n13435 (addChild n13464 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13467 : Good 19 s13467 := by
  apply replay (s := s13467) 190754 2169005 19 [3,5,7,17,19,29,43,89,1103] (prices [(127,712139/403828418226),(823,1/842751),(8191,1/131055)] (1/1084502)) (1/1084502) [s13468]
  · decide +kernel
  · exact addChild n13468 emptyChildren

private theorem n13472 : Good 19 s13472 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13473 : Good 19 s13473 := by
  apply replay (s := s13473) 131072 2917658 19 [3,5,7,11,17,19,179,233,1103] (prices [(127,2172931/1086427513491),(823,1/842751)] (2/2917657)) (2/2917657) [s13474]
  · decide +kernel
  · exact addChild n13474 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13480 : Good 19 s13480 := by
  apply replay (s := s13480) 131072 1981256 19 [3,5,7,11,13,17,19,37,53,149,1103] (prices [(43,1772449/206848965765),(127,1236529/737746055565),(823,1/842751)] (2/1981255)) (2/1981255) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13482 : Good 19 s13482 := by
  apply replay (s := s13482) 155384 1436919 19 [3,5,7,11,13,17,19,37] (prices [(43,592384/90579718425),(8191,1/131055)] (1/718459)) (1/718459) [s13483]
  · decide +kernel
  · exact addChild n13483 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13490 : Good 19 s13490 := by
  apply replay (s := s13490) 13184 198591 17 [3,5,7,17,19,139,263] (prices [(8191,1/8190)] (1/99295)) (1/99295) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12917 : Good 20 s12917 := by
  apply replay (s := s12917) 13394432 171483903 31 [3,5,7,17,19,31,41,47,233] (prices [(4194271,1/16777083),(6152191,1/24608763)] (1/85741951)) (1/85741951) [s12918,s12920]
  · decide +kernel
  · exact addChild n12918 (addChild n12920 emptyChildren)

private theorem n12931 : Good 20 s12931 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12932 : Good 20 s12932 := by
  apply replay (s := s12932) 1048448 73113442 31 [3,5,7,11,13,19,23,29,31,43,47,233,641,709,1531] (prices [(6007,1/24604671),(26161,1/6697215)] (2/73113441)) (2/73113441) [s12933,s12934,s12935,s12936,s12937]
  · decide +kernel
  · exact addChild n12933 (addChild n12934 (addChild n12935 (addChild n12936 (addChild n12937 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12938 : Good 20 s12938 := by
  apply replay (s := s12938) 1048448 12738741 31 [3,5,7,11,13,19,23,29,31,43,47,233,709] (prices [(23,5480467/5661752101110),(131071,1/2097135)] (1/6369370)) (1/6369370) [s12939,s12940,s12941,s13013]
  · decide +kernel
  · exact addChild n12939 (addChild n12940 (addChild n12941 (addChild n13013 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13017 : Good 20 s13017 := by
  apply replay (s := s13017) 1048448 8522808 31 [3,5,7,13,19,31,41,43,47,233,709] (prices [(23,6497705/8629776750657),(154591,1/618363)] (2/8522807)) (2/8522807) [s13018,s13027,s13070]
  · decide +kernel
  · exact addChild n13018 (addChild n13027 (addChild n13070 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13073 : Good 20 s13073 := by
  apply replay (s := s13073) 524222 16333722 19 [3,5,7,13,19,23,29,31,43,137,709] (prices [(23,14555915/14519093598063),(26161,1/6697215)] (2/16333721)) (2/16333721) [s13074]
  · decide +kernel
  · exact addChild n13074 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13078 : Good 20 s13078 := by
  apply replay (s := s13078) 154592 1605586 19 [3,5,11,13,17,19,29,43] (prices [(103,1/105471),(8191,1/131055)] (2/1605585)) (2/1605585) [s13079]
  · decide +kernel
  · exact addChild n13079 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13085 : Good 20 s13085 := by
  apply replay (s := s13085) 131072 3294593 19 [3,5,7,19,43,71,89,173,269] (prices [(52321,1/837135)] (1/1647296)) (1/1647296) [s13086,s13100]
  · decide +kernel
  · exact addChild n13086 (addChild n13100 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13132 : Good 20 s13132 := by
  apply replay (s := s13132) 131072 1830441 19 [3,5,7,13,19,29,43,71,173] (fun _ => (1/915220)) (1/915220) [s13133]
  · decide +kernel
  · exact addChild n13133 emptyChildren

private theorem n13138 : Good 20 s13138 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13139 : Good 20 s13139 := by
  apply replay (s := s13139) 131072 5217700 19 [3,5,7,29,43,71,97,173,263,641] (prices [(127,1675649/165881086608),(8191,1/131055)] (2/5217699)) (2/5217699) [s13140]
  · decide +kernel
  · exact addChild n13140 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13144 : Good 20 s13144 := by
  apply replay (s := s13144) 131072 5197716 19 [3,5,7,11,13,19,29,43,71,151,173] (prices [(23,3172613/5262951520965),(127,5006963/495737265840),(8191,1/131055),(131071,1/2097135)] (2/5197715)) (2/5197715) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13146 : Good 20 s13146 := by
  apply replay (s := s13146) 131072 3059882 19 [3,5,7,11,13,19,29,43,71,97,151,173,181,233] (fun _ => (2/3059881)) (2/3059881) [s13147,s13148,s13154]
  · decide +kernel
  · exact addChild n13147 (addChild n13148 (addChild n13154 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13157 : Good 20 s13157 := by
  apply replay (s := s13157) 131072 1106171 19 [3,5,7,19,29,43,97,173,227] (prices [(103,1/105471),(127,457709/52751034960)] (1/553085)) (1/553085) [s13158]
  · decide +kernel
  · exact addChild n13158 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13160 : Good 20 s13160 := by
  apply replay (s := s13160) 52322 2181706 17 [3,5,7,11,29,43,71,89,97,173,269] (prices [(23,1/47103),(8191,1/131055),(52321,1/837135)] (2/2181705)) (2/2181705) []
  · decide +kernel
  · exact emptyChildren

private theorem n13169 : Good 20 s13169 := by
  exact enough (by decide +kernel)

private theorem n13170 : Good 20 s13170 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13171 : Good 20 s13171 := by
  apply replay (s := s13171) 94208 1094440 17 [3,5,17,19,29,37,173,263,359] (prices [(8191,1/131055)] (2/1094439)) (2/1094439) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13173 : Good 20 s13173 := by
  apply replay (s := s13173) 524288 11963849 31 [3,5,7,11,13,17,19,31,47,71,113,139,173,181,227,233] (prices [(103,1340801/925284004320)] (1/5981924)) (1/5981924) [s13174,s13175,s13176,s13177,s13178]
  · decide +kernel
  · exact addChild n13174 (addChild n13175 (addChild n13176 (addChild n13177 (addChild n13178 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13184 : Good 20 s13184 := by
  apply replay (s := s13184) 131072 1337745 19 [3,5,7,13,19,71,173] (prices [(8191,1/131055)] (1/668872)) (1/668872) [s13185,s13200,s13209]
  · decide +kernel
  · exact addChild n13185 (addChild n13200 (addChild n13209 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13211 : Good 20 s13211 := by
  apply replay (s := s13211) 94208 4237880 17 [3,5,7,13,19,71,83,173,181,233,359,709] (fun _ => (2/4237879)) (2/4237879) [s13212,s13218]
  · decide +kernel
  · exact addChild n13212 (addChild n13218 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13221 : Good 20 s13221 := by
  apply replay (s := s13221) 52322 569429 17 [3,5,7,19,83,89,173,269] (prices [(23,1/47103),(8191,1/131055)] (1/284714)) (1/284714) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13224 : Good 20 s13224 := by
  apply replay (s := s13224) 131072 1290567 19 [3,5,7,17,19,181,263] (prices [(4831,1/77295)] (1/645283)) (1/645283) [s13225,s13229]
  · decide +kernel
  · exact addChild n13225 (addChild n13229 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13233 : Good 20 s13233 := by
  apply replay (s := s13233) 52322 510052 17 [3,5,7,13,19,181] (prices [(4831,1/77295),(15823,1/63291)] (2/510051)) (2/510051) [s13234]
  · decide +kernel
  · exact addChild n13234 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13243 : Good 20 s13243 := by
  apply replay (s := s13243) 16382 425781 17 [3,5,7,29,97,139,173,181,263] (prices [(127,58757/10152298320),(15823,1/63291)] (1/212890)) (1/212890) []
  · decide +kernel
  · exact emptyChildren

private theorem n13265 : Good 20 s13265 := by
  exact enough (by decide +kernel)

private theorem n13266 : Good 20 s13266 := by
  exact enough (by decide +kernel)

private theorem n13267 : Good 20 s13267 := by
  exact enough (by decide +kernel)

private theorem n13268 : Good 20 s13268 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13269 : Good 20 s13269 := by
  apply replay (s := s13269) 5978144 206205720 31 [3,5,7,11,13,29,31,41,47,71,103,199,233,643,1447,2213] (fun _ => (2/206205719)) (2/206205719) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13270 : Good 20 s13270 := by
  apply replay (s := s13270) 9685064 1411867569 31 [3,5,7,11,17,29,31,41,43,47,53,103,139,233,643,1447,3947,4253] (prices [(1471,1/6025215)] (1/705933784)) (1/705933784) [s13271,s13272]
  · decide +kernel
  · exact addChild n13271 (addChild n13272 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13273 : Good 20 s13273 := by
  apply replay (s := s13273) 8096384 163936364 31 [3,5,7,13,29,31,47,61,113,199,233,643,1447] (fun _ => (2/163936363)) (2/163936363) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13274 : Good 20 s13274 := by
  apply replay (s := s13274) 9685064 449183193 31 [3,5,7,11,13,17,19,29,31,71,113,233,1447,2399] (prices [(43,218999533/1255930354102548)] (1/224591596)) (1/224591596) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13275 : Good 20 s13275 := by
  apply replay (s := s13275) 12050432 141358754 31 [3,5,7,13,29,31,199,233,643,1447] (prices [(11184127,1/11184126)] (2/141358753)) (2/141358753) [s13276]
  · decide +kernel
  · exact addChild n13276 emptyChildren

private theorem n13279 : Good 20 s13279 := by
  exact enough (by decide +kernel)

private theorem n13280 : Good 20 s13280 := by
  exact enough (by decide +kernel)

private theorem n13281 : Good 20 s13281 := by
  exact enough (by decide +kernel)

private theorem n13282 : Good 20 s13282 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13283 : Good 20 s13283 := by
  apply replay (s := s13283) 16777184 235330736 31 [3,5,7,11,13,31,41,47,71,103,137,199,233,643,761,2213] (prices [(43,145164553/10609436941101885)] (2/235330735)) (2/235330735) [s13284]
  · decide +kernel
  · exact addChild n13284 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13285 : Good 20 s13285 := by
  apply replay (s := s13285) 12050432 201451437 31 [3,5,7,11,31,41,47,103,137,233,643,761] (prices [(43,55642627/4541026710634338),(524287,1/8388591)] (1/100725718)) (1/100725718) [s13286,s13288,s13290]
  · decide +kernel
  · exact addChild n13286 (addChild n13288 (addChild n13290 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13296 : Good 20 s13296 := by
  apply replay (s := s13296) 8096384 187145347 31 [3,5,7,13,31,41,47,61,113,137,199,233,643,761] (prices [(524287,1/8388591)] (1/93572673)) (1/93572673) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13297 : Good 20 s13297 := by
  apply replay (s := s13297) 11184128 170941800 31 [3,5,7,13,31,41,61,71,113,233,761,2399,2731] (prices [(524287,1/8388591)] (2/170941799)) (2/170941799) [s13298]
  · decide +kernel
  · exact addChild n13298 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13301 : Good 20 s13301 := by
  apply replay (s := s13301) 16777184 161396328 31 [3,5,7,13,31,41,199,233,643,761] (prices [(11184127,1/11184126)] (2/161396327)) (2/161396327) [s13302,s13307]
  · decide +kernel
  · exact addChild n13302 (addChild n13307 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13309 : Good 20 s13309 := by
  apply replay (s := s13309) 12050432 158582250 31 [3,5,7,13,31,41,47,137,233,761] (prices [(699007,1/11184111)] (2/158582249)) (2/158582249) [s13310]
  · decide +kernel
  · exact addChild n13310 emptyChildren

private theorem n13316 : Good 20 s13316 := by
  exact enough (by decide +kernel)

private theorem n13317 : Good 20 s13317 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13318 : Good 20 s13318 := by
  apply replay (s := s13318) 5978144 77268413 31 [3,5,7,11,13,31,47,233,1531,2213] (prices [(283111,1/4529775),(524287,1/8388591)] (1/38634206)) (1/38634206) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13319 : Good 20 s13319 := by
  apply replay (s := s13319) 9059552 72681673 31 [3,5,7,11,31,37,47,233,1531] (prices [(1471,1/6025215),(524287,1/8388591)] (1/36340836)) (1/36340836) [s13320]
  · decide +kernel
  · exact addChild n13320 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13322 : Good 20 s13322 := by
  apply replay (s := s13322) 2096894 31907951 31 [3,5,7,13,31,47,179,233] (prices [(127,12348827/57516441063300),(1471,1/6025215),(283111,1/4529775)] (1/15953975)) (1/15953975) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13325 : Good 20 s13325 := by
  apply replay (s := s13325) 1685504 22624086 31 [3,5,7,13,31,47,173,233] (prices [(1471,1/6025215),(524287,1/8388591),(699007,1/11184111),(1048447,1/1048446)] (2/22624085)) (2/22624085) [s13326,s13334]
  · decide +kernel
  · exact addChild n13326 (addChild n13334 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13336 : Good 20 s13336 := by
  apply replay (s := s13336) 1048574 67867858 31 [3,5,7,11,13,31,47,173,233,1531] (prices [(823,1/842751),(1471,1/6025215),(699007,1/11184111)] (2/67867857)) (2/67867857) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13338 : Good 20 s13338 := by
  apply replay (s := s13338) 1685504 20044995 31 [3,5,7,11,13,31,47,71,233] (prices [(127,6417349/36132585014556),(1471,1/6025215),(1048447,1/1048446)] (1/10022497)) (1/10022497) [s13339,s13341]
  · decide +kernel
  · exact addChild n13339 (addChild n13341 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13342 : Good 20 s13342 := by
  apply replay (s := s13342) 1132448 17274269 31 [3,5,7,13,17,31,47,233] (prices [(127,1012048/6003265141755),(1471,1/6025215),(524287,1/8388591),(1048447,1/1048446)] (1/8637134)) (1/8637134) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13354 : Good 20 s13354 := by
  apply replay (s := s13354) 262112 1983329 19 [3,5,7,11,13,17,37,41,71] (prices [(43,233732/39765205935),(823,1/842751),(8191,1/524223),(69151,1/276603),(154591,1/618363)] (1/991664)) (1/991664) [s13355]
  · decide +kernel
  · exact addChild n13355 emptyChildren

private theorem n13366 : Good 20 s13366 := by
  exact enough (by decide +kernel)

private theorem n13367 : Good 20 s13367 := by
  exact enough (by decide +kernel)

private theorem n13368 : Good 20 s13368 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13369 : Good 20 s13369 := by
  apply replay (s := s13369) 127255424 3622965344 31 [3,5,7,17,23,29,31,47,53,113,233,313,617,1033,1381,6247,7247,15541,20357] (prices [(127,242308096/344129076915863211),(5503,1/1442578431)] (2/3622965343)) (2/3622965343) [s13370,s13371,s13372,s13373,s13374,s13375]
  · decide +kernel
  · exact addChild n13370 (addChild n13371 (addChild n13372 (addChild n13373 (addChild n13374 (addChild n13375 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13379 : Good 20 s13379 := by
  apply replay (s := s13379) 2795522 116635003 31 [3,5,7,11,13,23,31,47,233,313,557,617,643] (prices [(151,2293340/55321811353863),(16381,1/16774143),(1397761,1/22364175)] (1/58317501)) (1/58317501) [s13380,s13381,s13382]
  · decide +kernel
  · exact addChild n13380 (addChild n13381 (addChild n13382 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13383 : Good 20 s13383 := by
  apply replay (s := s13383) 6647624 94738124 31 [3,5,7,11,23,31,47,113,157,233,313,557,617] (prices [(127,77173771/832006870095648),(151,2293340/55321811353863),(16381,1/16774143)] (2/94738123)) (2/94738123) [s13384,s13385]
  · decide +kernel
  · exact addChild n13384 (addChild n13385 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13386 : Good 20 s13386 := by
  apply replay (s := s13386) 2212832 70972161 31 [3,5,7,11,17,23,29,31,47,113,233,643,1553] (prices [(151,32162269/117949023050880),(16381,1/16774143),(2212831,1/35405295)] (1/35486080)) (1/35486080) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13388 : Good 20 s13388 := by
  apply replay (s := s13388) 994184 8417903 31 [3,5,7,11,13,17,19,23,31,43,47,71,233,241] (prices [(127,3510071/2941551674880),(823,1/842751),(131071,1/2097135),(524287,1/524286)] (1/4208951)) (1/4208951) [s13389,s13392,s13394]
  · decide +kernel
  · exact addChild n13389 (addChild n13392 (addChild n13394 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13400 : Good 20 s13400 := by
  apply replay (s := s13400) 17294 769263 17 [3,5,7,19,43,139,173,181] (fun _ => (1/384631)) (1/384631) [s13401]
  · decide +kernel
  · exact addChild n13401 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13402 : Good 20 s13402 := by
  apply replay (s := s13402) 17294 724416 17 [3,5,7,37,43,139,173] (prices [(8191,1/131055)] (2/724415)) (2/724415) []
  · decide +kernel
  · exact emptyChildren

private theorem n13421 : Good 20 s13421 := by
  exact enough (by decide +kernel)

private theorem n13422 : Good 20 s13422 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13424 : Good 20 s13424 := by
  apply replay (s := s13424) 190754 2553605 19 [3,5,7,11,17,19,29,43,53,97,149,181,191,233,1103] (prices [(127,904439/475433823126),(823,1/842751)] (1/1276802)) (1/1276802) [s13425,s13426,s13432]
  · decide +kernel
  · exact addChild n13425 (addChild n13426 (addChild n13432 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13433 : Good 20 s13433 := by
  apply replay (s := s13433) 155384 4966454 19 [3,5,7,11,13,17,19,29,43,97,1103] (prices [(127,4775701/473680421328),(823,1/842751),(8191,1/131055)] (2/4966453)) (2/4966453) [s13434,s13467]
  · decide +kernel
  · exact addChild n13434 (addChild n13467 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13471 : Good 20 s13471 := by
  apply replay (s := s13471) 131072 1369208 19 [3,5,7,11,13,17,19,37,53,83,149,181] (prices [(43,1160401/142949318421)] (2/1369207)) (2/1369207) [s13472,s13473,s13480]
  · decide +kernel
  · exact addChild n13472 (addChild n13473 (addChild n13480 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13481 : Good 20 s13481 := by
  apply replay (s := s13481) 131072 1060676 19 [3,5,7,13,17,19,37,83] (prices [(43,32341/5348984025),(8191,1/131055),(19423,1/77691)] (2/1060675)) (2/1060675) [s13482]
  · decide +kernel
  · exact addChild n13482 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13489 : Good 20 s13489 := by
  apply replay (s := s13489) 13184 148796 17 [3,5,7,17,31,41] (prices [(103,24527/389247720),(8191,1/8190)] (2/148795)) (2/148795) [s13490]
  · decide +kernel
  · exact addChild n13490 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12916 : Good 21 s12916 := by
  apply replay (s := s12916) 6152192 95460330 31 [3,5,7,17,31,41,47,89,233] (prices [(43,104644/1435018955265),(26161,1/6697215),(4194271,1/16777083)] (2/95460329)) (2/95460329) [s12917]
  · decide +kernel
  · exact addChild n12917 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12921 : Good 21 s12921 := by
  apply replay (s := s12921) 6152192 79092267 31 [3,5,7,17,19,31,41,47,71,233] (prices [(26161,1/6697215),(131071,1/33554175),(1776967,1/39546133),(6152191,1/24608763)] (104644/1435018955265)) (1/39546133) []
  · decide +kernel
  · exact emptyChildren

private theorem n12927 : Good 21 s12927 := by
  exact enough (by decide +kernel)

private theorem n12928 : Good 21 s12928 := by
  exact enough (by decide +kernel)

private theorem n12929 : Good 21 s12929 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12930 : Good 21 s12930 := by
  apply replay (s := s12930) 262112 3583620 19 [3,5,7,13,19,29,43,709] (prices [(23,1805813/3185489679957),(8191,1/524223)] (2/3583619)) (2/3583619) [s12931,s12932,s12938,s13017,s13073]
  · decide +kernel
  · exact addChild n12931 (addChild n12932 (addChild n12938 (addChild n13017 (addChild n13073 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13077 : Good 21 s13077 := by
  apply replay (s := s13077) 131072 3482034 19 [3,5,7,17,19,29,43,227,641] (prices [(103,1/105471),(127,2084273/2433523223040),(4831,1/77295),(8191,1/131055)] (2/3482033)) (2/3482033) [s13078]
  · decide +kernel
  · exact addChild n13078 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13081 : Good 21 s13081 := by
  apply replay (s := s13081) 131072 3592318 19 [3,5,7,11,13,17,19,43,71] (prices [(103,1/105471),(127,731519/836866168320),(4831,1/77295),(8191,1/131055)] (2/3592317)) (2/3592317) []
  · decide +kernel
  · exact emptyChildren

private theorem n13083 : Good 21 s13083 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13084 : Good 21 s13084 := by
  apply replay (s := s13084) 94208 1177037 17 [3,5,7,13,19,43,173] (fun _ => (1/588518)) (1/588518) [s13085,s13132]
  · decide +kernel
  · exact addChild n13085 (addChild n13132 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13137 : Good 21 s13137 := by
  apply replay (s := s13137) 131072 1233282 19 [3,5,7,11,29,43,71,97,139,173,263] (prices [(127,1042529/117625408656),(8191,1/131055)] (2/1233281)) (2/1233281) [s13138,s13139,s13144]
  · decide +kernel
  · exact addChild n13138 (addChild n13139 (addChild n13144 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13145 : Good 21 s13145 := by
  apply replay (s := s13145) 94208 877274 17 [3,5,7,11,19,29,43,71,97,139,173,181,227] (prices [(103,1/105471),(127,686521/83670789648)] (2/877273)) (2/877273) [s13146,s13157]
  · decide +kernel
  · exact addChild n13146 (addChild n13157 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13159 : Good 21 s13159 := by
  apply replay (s := s13159) 52322 539708 17 [3,5,7,11,13,29,97,173] (prices [(23,1/47103),(8191,1/131055)] (2/539707)) (2/539707) [s13160]
  · decide +kernel
  · exact addChild n13160 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13162 : Good 21 s13162 := by
  apply replay (s := s13162) 16382 570020 17 [3,5,7,11,19,29,97,181,263] (prices [(23,1/47103),(127,379267/54366132144),(4831,1/77295)] (2/570019)) (2/570019) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13168 : Good 21 s13168 := by
  apply replay (s := s13168) 94208 869880 17 [3,5,7,11,19,37,71,83,139,173,263] (prices [(8191,1/131055)] (2/869879)) (2/869879) [s13169,s13170,s13171]
  · decide +kernel
  · exact addChild n13169 (addChild n13170 (addChild n13171 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13172 : Good 21 s13172 := by
  apply replay (s := s13172) 26162 621255 17 [3,5,7,19,139,173,227] (prices [(103,1/105471),(8191,1/131055),(15823,1/63291)] (1/310627)) (1/310627) [s13173,s13184]
  · decide +kernel
  · exact addChild n13173 (addChild n13184 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13210 : Good 21 s13210 := by
  apply replay (s := s13210) 26162 676302 17 [3,5,7,11,19,29,37,83,139,173,181,227,239] (prices [(23,1/47103),(103,1/105471)] (2/676301)) (2/676301) [s13211]
  · decide +kernel
  · exact addChild n13211 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13220 : Good 21 s13220 := by
  apply replay (s := s13220) 52322 447643 17 [3,5,7,13,19,83,173] (prices [(23,1/47103),(8191,1/131055)] (1/223821)) (1/223821) [s13221]
  · decide +kernel
  · exact addChild n13221 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13223 : Good 21 s13223 := by
  apply replay (s := s13223) 16382 434618 17 [3,5,7,19,263] (prices [(4831,1/77295),(8191,1/131055),(15823,1/63291)] (2/434617)) (2/434617) [s13224]
  · decide +kernel
  · exact addChild n13224 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13230 : Good 21 s13230 := by
  apply replay (s := s13230) 16382 477772 17 [3,5,7,11,19,37,83,181,263] (prices [(23,1/47103),(4831,1/77295)] (2/477771)) (2/477771) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13232 : Good 21 s13232 := by
  apply replay (s := s13232) 26162 374388 17 [3,5,7,19,181,227] (prices [(103,1/105471),(4831,1/77295),(15823,1/63291)] (2/374387)) (2/374387) [s13233]
  · decide +kernel
  · exact addChild n13233 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13242 : Good 21 s13242 := by
  apply replay (s := s13242) 16382 258095 17 [3,5,7,97,139,263] (prices [(15823,1/63291)] (1/129047)) (1/129047) [s13243]
  · decide +kernel
  · exact addChild n13243 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13245 : Good 21 s13245 := by
  apply replay (s := s13245) 16382 235589 17 [3,5,7,97,139,181] (prices [(103,52357/770372760),(15823,1/63291)] (1/117794)) (1/117794) []
  · decide +kernel
  · exact emptyChildren

private theorem n13263 : Good 21 s13263 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13264 : Good 21 s13264 := by
  apply replay (s := s13264) 11184128 118691059 31 [3,5,7,11,13,17,29,31,41,47,61,71,113,199,233,643,1447,2251,2731] (prices [(1471,1/6025215)] (1/59345529)) (1/59345529) [s13265,s13266,s13267,s13268,s13269,s13270,s13273,s13274,s13275]
  · decide +kernel
  · exact addChild n13265 (addChild n13266 (addChild n13267 (addChild n13268 (addChild n13269 (addChild n13270 (addChild n13273 (addChild n13274 (addChild n13275 emptyChildren))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13278 : Good 21 s13278 := by
  apply replay (s := s13278) 11184128 1067458907 31 [3,5,7,11,13,17,31,41,47,61,71,103,113,137,199,233,643,761,2251,2731,5197] (prices [(43,488646362/24062173498979223),(127,426699950/57124798091051859),(1471,1/6025215),(524287,1/8388591)] (1/533729453)) (1/533729453) [s13279,s13280,s13281,s13282,s13283,s13285,s13296,s13297,s13301]
  · decide +kernel
  · exact addChild n13279 (addChild n13280 (addChild n13281 (addChild n13282 (addChild n13283 (addChild n13285 (addChild n13296 (addChild n13297 (addChild n13301 emptyChildren))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13308 : Good 21 s13308 := by
  apply replay (s := s13308) 1685504 42997550 31 [3,5,7,13,31,47,137,173,233,643,761] (prices [(1471,1/6025215),(699007,1/11184111)] (2/42997549)) (2/42997549) [s13309]
  · decide +kernel
  · exact addChild n13309 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13313 : Good 21 s13313 := by
  apply replay (s := s13313) 1132448 25705885 31 [3,5,7,13,17,31,47,137,233] (prices [(127,1541299/7722793024236),(1471,1/6025215)] (1/12852942)) (1/12852942) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13315 : Good 21 s13315 := by
  apply replay (s := s13315) 7210298 193472749 31 [3,5,7,11,13,17,31,47,71,113,137,179,233,887,1531] (prices [(1471,1/6025215),(283111,1/4529775),(524287,1/8388591)] (1/96736374)) (1/96736374) [s13316,s13317,s13318,s13319]
  · decide +kernel
  · exact addChild n13316 (addChild n13317 (addChild n13318 (addChild n13319 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13321 : Good 21 s13321 := by
  apply replay (s := s13321) 2096894 22239158 31 [3,5,7,13,31,47,179,233] (prices [(127,15028861/80175452380236),(1471,1/6025215),(283111,1/4529775)] (2/22239157)) (2/22239157) [s13322]
  · decide +kernel
  · exact addChild n13322 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13324 : Good 21 s13324 := by
  apply replay (s := s13324) 1048574 14696069 31 [3,5,7,13,31,47,173,233] (prices [(823,1/842751),(1471,1/6025215)] (1/7348034)) (1/7348034) [s13325,s13336]
  · decide +kernel
  · exact addChild n13325 (addChild n13336 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13337 : Good 21 s13337 := by
  apply replay (s := s13337) 1132448 14068552 31 [3,5,7,13,31,47,233] (prices [(127,1012048/6003265141755),(823,1/842751),(1471,1/6025215),(1048447,1/1048446)] (2/14068551)) (2/14068551) [s13338,s13342]
  · decide +kernel
  · exact addChild n13338 (addChild n13342 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13343 : Good 21 s13343 := by
  apply replay (s := s13343) 1048574 14068048 31 [3,5,7,13,31,47,71,233] (prices [(43,13168/22723095213),(127,1012048/6003265141755),(823,1/842751),(1471,1/6025215)] (2/14068047)) (2/14068047) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13353 : Good 21 s13353 := by
  apply replay (s := s13353) 154592 1543336 19 [3,5,7,11,13,17,19,29,37] (prices [(43,5601/970963493),(8191,1/131055),(69151,1/276603)] (2/1543335)) (2/1543335) [s13354]
  · decide +kernel
  · exact addChild n13354 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13359 : Good 21 s13359 := by
  apply replay (s := s13359) 154592 1319333 19 [3,5,7,17,37,41] (prices [(43,518111/93379020630),(8191,1/131055),(69151,1/276603),(154591,1/618363)] (1/659666)) (1/659666) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13365 : Good 21 s13365 := by
  apply replay (s := s13365) 2212832 39389052 31 [3,5,7,11,13,17,19,23,31,43,47,71,113,233,313,617,643] (prices [(127,1678823/26609352181152),(151,32741429/130921760993361),(16381,1/16774143)] (2/39389051)) (2/39389051) [s13366,s13367,s13368,s13369,s13379,s13383,s13386]
  · decide +kernel
  · exact addChild n13366 (addChild n13367 (addChild n13368 (addChild n13369 (addChild n13379 (addChild n13383 (addChild n13386 emptyChildren))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13387 : Good 21 s13387 := by
  apply replay (s := s13387) 524288 5734633 31 [3,5,7,11,13,17,19,23,31,43,47,233] (prices [(127,23228602583318/16541672382496665495),(151,16460/19948758921),(823,1/842751),(2161,4859232107/2169826507837170),(131071,1/2097135)] (1/2867316)) (1/2867316) [s13388]
  · decide +kernel
  · exact addChild n13388 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13399 : Good 21 s13399 := by
  apply replay (s := s13399) 17294 353866 17 [3,5,7,139,173] (prices [(8191,1/131055)] (2/353865)) (2/353865) [s13400,s13402]
  · decide +kernel
  · exact addChild n13400 (addChild n13402 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13403 : Good 21 s13403 := by
  apply replay (s := s13403) 16382 2058001 17 [3,5,7,17,19,43,71,181] (prices [(823,1/842751),(4831,1/77295),(8647,1/8646)] (1/1029000)) (1/1029000) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13420 : Good 21 s13420 := by
  apply replay (s := s13420) 19424 1166679 17 [3,5,7,11,17,19,29,41,43,53] (fun _ => (1/583339)) (1/583339) [s13421,s13422]
  · decide +kernel
  · exact addChild n13421 (addChild n13422 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13423 : Good 21 s13423 := by
  apply replay (s := s13423) 19424 572056 17 [3,5,7,11,17,19,29,53,97] (prices [(127,42367/6062257520),(8191,1/131055)] (2/572055)) (2/572055) [s13424,s13433]
  · decide +kernel
  · exact addChild n13424 (addChild n13433 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13470 : Good 21 s13470 := by
  apply replay (s := s13470) 19424 479201 17 [3,5,7,11,17,19,41,53,67] (prices [(43,427/12507120),(8191,1/131055)] (1/239600)) (1/239600) [s13471,s13481]
  · decide +kernel
  · exact addChild n13471 (addChild n13481 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13485 : Good 21 s13485 := by
  apply replay (s := s13485) 16382 225785 17 [3,5,7,13,17,83,97,181] (prices [(607,1/9711)] (1/112892)) (1/112892) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13488 : Good 21 s13488 := by
  apply replay (s := s13488) 8192 94237 17 [3,5,7,17,31,41] (prices [(103,1/6591)] (1/47118)) (1/47118) [s13489]
  · decide +kernel
  · exact addChild n13489 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13498 : Good 21 s13498 := by
  apply replay (s := s13498) 6008 209284 13 [3,5,7,19,29,31,41,139] (prices [(367,1/5871)] (2/209283)) (2/209283) []
  · decide +kernel
  · exact emptyChildren

private theorem n12914 : Good 22 s12914 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12915 : Good 22 s12915 := by
  apply replay (s := s12915) 6152192 57845048 31 [3,5,7,11,17,31,41,47,71,89,233,709] (prices [(43,104644/1435018955265),(26161,1/6697215)] (2/57845047)) (2/57845047) [s12916,s12921]
  · decide +kernel
  · exact addChild n12916 (addChild n12921 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12922 : Good 22 s12922 := by
  apply replay (s := s12922) 4194272 43038493 31 [3,5,7,11,19,23,29,31,41,47,113,233] (prices [(151,1/21519246),(751,1/3076095),(1471,1/6025215),(26161,1/6697215),(4194271,1/16777083)] (94144/1161486720765)) (1/21519246) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12926 : Good 22 s12926 := by
  apply replay (s := s12926) 131072 911211 19 [3,5,7,11,19,29,41,43,71,227] (prices [(103,1/105471),(4831,1/77295),(8191,1/131055)] (1/455605)) (1/455605) [s12927,s12928,s12929,s12930,s13077,s13081]
  · decide +kernel
  · exact addChild n12927 (addChild n12928 (addChild n12929 (addChild n12930 (addChild n13077 (addChild n13081 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13082 : Good 22 s13082 := by
  apply replay (s := s13082) 26162 588600 17 [3,5,7,11,19,29,41,139,173,227] (prices [(23,1/47103),(103,1/105471)] (2/588599)) (2/588599) [s13083,s13084]
  · decide +kernel
  · exact addChild n13083 (addChild n13084 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13134 : Good 22 s13134 := by
  apply replay (s := s13134) 13184 418380 17 [3,5,7,11,19,263] (prices [(23,1/47103),(4831,1/77295)] (2/418379)) (2/418379) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13136 : Good 22 s13136 := by
  apply replay (s := s13136) 26162 400589 17 [3,5,7,11,29,97,139,173,227] (prices [(23,1/47103),(103,1/105471),(127,52459/9551620272),(8191,1/131055)] (1/200294)) (1/200294) [s13137,s13145,s13159]
  · decide +kernel
  · exact addChild n13137 (addChild n13145 (addChild n13159 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13161 : Good 22 s13161 := by
  apply replay (s := s13161) 16382 321469 17 [3,5,7,11,97,263] (prices [(23,1/47103),(4831,1/77295),(8191,1/131055)] (1/160734)) (1/160734) [s13162]
  · decide +kernel
  · exact addChild n13162 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13163 : Good 22 s13163 := by
  apply replay (s := s13163) 16382 290720 17 [3,5,7,11,97,181] (prices [(23,1/47103),(103,264559/3802604520),(4831,1/77295)] (2/290719)) (2/290719) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13167 : Good 22 s13167 := by
  apply replay (s := s13167) 26162 352729 17 [3,5,7,11,19,29,37,41,67,83,139,173,227] (prices [(23,1/47103),(103,1/105471),(8191,1/131055)] (1/176364)) (1/176364) [s13168,s13172,s13210,s13220]
  · decide +kernel
  · exact addChild n13168 (addChild n13172 (addChild n13210 (addChild n13220 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13222 : Good 22 s13222 := by
  apply replay (s := s13222) 16382 289904 17 [3,5,7,11,19,83,263] (prices [(23,1/47103),(4831,1/77295),(8191,1/131055)] (2/289903)) (2/289903) [s13223,s13230]
  · decide +kernel
  · exact addChild n13223 (addChild n13230 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13231 : Good 22 s13231 := by
  apply replay (s := s13231) 16382 238270 17 [3,5,7,19] (prices [(103,70703/1038852840),(4831,1/77295),(15823,1/63291)] (2/238269)) (2/238269) [s13232]
  · decide +kernel
  · exact addChild n13232 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13236 : Good 22 s13236 := by
  apply replay (s := s13236) 16382 264660 17 [3,5,7,11,19,83,181] (prices [(23,1/47103),(103,238499/3461739720),(4831,1/77295)] (2/264659)) (2/264659) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13238 : Good 22 s13238 := by
  apply replay (s := s13238) 13184 690468 17 [3,5,7,19,37,83,139,173,263] (prices [(23,674645/5462284437)] (2/690467)) (2/690467) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13241 : Good 22 s13241 := by
  apply replay (s := s13241) 15824 206264 17 [3,5,7,11,83,97,139,263] (prices [(23,1/47103),(8191,1/8190)] (2/206263)) (2/206263) [s13242]
  · decide +kernel
  · exact addChild n13242 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13244 : Good 22 s13244 := by
  apply replay (s := s13244) 16382 173296 17 [3,5,7,97,139] (prices [(103,9809/151113240),(15823,1/63291)] (2/173295)) (2/173295) [s13245]
  · decide +kernel
  · exact addChild n13245 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13250 : Good 22 s13250 := by
  apply replay (s := s13250) 13184 747954 17 [3,5,7,11,13,17,19,29,43,181,263] (prices [(23,1/47103),(8191,1/8190)] (2/747953)) (2/747953) []
  · decide +kernel
  · exact emptyChildren

private theorem n13260 : Good 22 s13260 := by
  exact enough (by decide +kernel)

private theorem n13261 : Good 22 s13261 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13262 : Good 22 s13262 := by
  apply replay (s := s13262) 1132448 17820567 31 [3,5,7,13,17,31,47,71,137,233] (prices [(127,1012048/6003265141755),(823,1/842751),(1471,1/6025215)] (1/8910283)) (1/8910283) [s13263,s13264,s13278,s13308,s13313]
  · decide +kernel
  · exact addChild n13263 (addChild n13264 (addChild n13278 (addChild n13308 (addChild n13313 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13314 : Good 22 s13314 := by
  apply replay (s := s13314) 1048448 13847184 31 [3,5,7,13,17,31,47,71,137,179,233] (prices [(127,1012048/6003265141755),(1471,1/6025215),(283111,1/4529775)] (2/13847183)) (2/13847183) [s13315,s13321]
  · decide +kernel
  · exact addChild n13315 (addChild n13321 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13323 : Good 22 s13323 := by
  apply replay (s := s13323) 1048574 10837077 31 [3,5,7,13,17,31,47,71,233] (prices [(43,13168/22723095213),(823,1/842751)] (1/5418538)) (1/5418538) [s13324,s13337,s13343]
  · decide +kernel
  · exact addChild n13324 (addChild n13337 (addChild n13343 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13344 : Good 22 s13344 := by
  apply replay (s := s13344) 699008 7560768 31 [3,5,7,13,31,47,173,233] (prices [(823,1/842751),(8191,1/524223)] (2/7560767)) (2/7560767) []
  · decide +kernel
  · exact emptyChildren

private theorem n13350 : Good 22 s13350 := by
  exact enough (by decide +kernel)

private theorem n13351 : Good 22 s13351 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13352 : Good 22 s13352 := by
  apply replay (s := s13352) 154592 1087347 19 [3,5,7,17,19,29,37,83] (prices [(43,402118/76959631515),(8191,1/131055),(69151,1/276603)] (1/543673)) (1/543673) [s13353,s13359]
  · decide +kernel
  · exact addChild n13353 (addChild n13359 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13360 : Good 22 s13360 := by
  apply replay (s := s13360) 131072 1031682 19 [3,5,7,11,17,37] (prices [(43,748571/146039603955),(4831,1/77295),(8191,1/131055)] (2/1031681)) (2/1031681) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13364 : Good 22 s13364 := by
  apply replay (s := s13364) 131072 2584582 19 [3,5,7,13,17,19,23,43,59,181,233] (prices [(127,23228602583318/16541672382496665495),(151,16460/19948758921),(823,1/842751),(2161,4859232107/2169826507837170)] (2/2584581)) (2/2584581) [s13365,s13387]
  · decide +kernel
  · exact addChild n13365 (addChild n13387 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13398 : Good 22 s13398 := by
  apply replay (s := s13398) 16382 184738 17 [3,5,7] (prices [(4831,1/77295),(8647,1/8646)] (2/184737)) (2/184737) [s13399,s13403]
  · decide +kernel
  · exact addChild n13399 (addChild n13403 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13404 : Good 22 s13404 := by
  apply replay (s := s13404) 9662 590402 17 [3,5,7,11,17,43,53,139,173] (prices [(23,4237660384/87770225934055),(47,435679/45674011761),(8191,1/8190)] (2/590401)) (2/590401) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13406 : Good 22 s13406 := by
  apply replay (s := s13406) 9662 148877 17 [3,5,7,139] (prices [(8647,1/8646)] (1/74438)) (1/74438) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13409 : Good 22 s13409 := by
  apply replay (s := s13409) 9662 407190 17 [3,5,7,37,67,83,139,173] (prices [(8191,1/8190),(8647,1/8646)] (2/407189)) (2/407189) []
  · decide +kernel
  · exact emptyChildren

private theorem n13418 : Good 22 s13418 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13419 : Good 22 s13419 := by
  apply replay (s := s13419) 8192 199279 17 [3,5,7,11,17,29,97] (prices [(607,1/9711)] (1/99639)) (1/99639) [s13420,s13423]
  · decide +kernel
  · exact addChild n13420 (addChild n13423 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13469 : Good 22 s13469 := by
  apply replay (s := s13469) 8192 185216 17 [3,5,7,13,17,29,41,67,83] (prices [(607,1/9711)] (2/185215)) (2/185215) [s13470]
  · decide +kernel
  · exact addChild n13470 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13484 : Good 22 s13484 := by
  apply replay (s := s13484) 16382 172854 17 [3,5,7,13,17,67,83,97] (prices [(607,1/9711)] (2/172853)) (2/172853) [s13485]
  · decide +kernel
  · exact addChild n13485 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13487 : Good 22 s13487 := by
  apply replay (s := s13487) 6008 203102 13 [3,5,7,11,17,31,97,139] (prices [(103,1/6591)] (2/203101)) (2/203101) [s13488]
  · decide +kernel
  · exact addChild n13488 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13491 : Good 22 s13491 := by
  apply replay (s := s13491) 6008 197997 13 [3,5,7,13,17,19,31,41,67,83,139] (prices [(103,1/6591)] (1/98998)) (1/98998) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13497 : Good 22 s13497 := by
  apply replay (s := s13497) 6008 54074 13 [3,5,7,29,31] (prices [(367,1/5871)] (2/54073)) (2/54073) [s13498]
  · decide +kernel
  · exact addChild n13498 emptyChildren

private theorem n12912 : Good 23 s12912 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12913 : Good 23 s12913 := by
  apply replay (s := s12913) 4194272 34251832 31 [3,5,7,11,13,17,19,23,29,31,41,47,71,113,131,233,337,709] (prices [(43,94144/1161486720765),(751,1/3076095),(1471,1/6025215),(26161,1/6697215)] (2/34251831)) (2/34251831) [s12914,s12915,s12922]
  · decide +kernel
  · exact addChild n12914 (addChild n12915 (addChild n12922 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12925 : Good 23 s12925 := by
  apply replay (s := s12925) 13184 233306 17 [3,5,7,11,19,41] (prices [(23,1/47103),(103,41429/610325880),(4831,1/77295)] (2/233305)) (2/233305) [s12926,s13082,s13134]
  · decide +kernel
  · exact addChild n12926 (addChild n13082 (addChild n13134 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13135 : Good 23 s13135 := by
  apply replay (s := s13135) 16382 208506 17 [3,5,7,11,97] (prices [(23,1/47103),(103,36469/545449080),(4831,1/77295)] (2/208505)) (2/208505) [s13136,s13161,s13163]
  · decide +kernel
  · exact addChild n13136 (addChild n13161 (addChild n13163 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13164 : Good 23 s13164 := by
  apply replay (s := s13164) 9662 511965 17 [3,5,7,11,29,97,139,173] (prices [(23,1/47103),(103,1/6591),(127,80303/12207269616)] (1/255982)) (1/255982) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13166 : Good 23 s13166 := by
  apply replay (s := s13166) 16382 194753 17 [3,5,7,11,17,19,41,67,83] (prices [(23,1/47103),(103,10537/159209760),(4831,1/77295)] (1/97376)) (1/97376) [s13167,s13222,s13231,s13236]
  · decide +kernel
  · exact addChild n13167 (addChild n13222 (addChild n13231 (addChild n13236 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13237 : Good 23 s13237 := by
  apply replay (s := s13237) 13184 160237 17 [3,5,7,41,67,83,139] (prices [(23,8023/70423722),(103,11173/174657240)] (1/80118)) (1/80118) [s13238]
  · decide +kernel
  · exact addChild n13238 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13240 : Good 23 s13240 := by
  apply replay (s := s13240) 15824 153062 17 [3,5,7,11,67,83,97,139] (prices [(23,1/47103),(103,126901/2002037880),(8191,1/8190)] (2/153061)) (2/153061) [s13241,s13244]
  · decide +kernel
  · exact addChild n13241 (addChild n13244 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13246 : Good 23 s13246 := by
  apply replay (s := s13246) 13184 419720 17 [3,5,7,29,37,83,97,263] (prices [(23,403897/3320397009),(127,228967/40031119344),(4831,1/77295),(8191,1/8190)] (2/419719)) (2/419719) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13249 : Good 23 s13249 := by
  apply replay (s := s13249) 13184 526669 17 [3,5,7,11,13,17,19,29,41,181] (prices [(23,1/47103),(103,13903/191356040),(8191,1/8190)] (1/263334)) (1/263334) [s13250]
  · decide +kernel
  · exact addChild n13250 emptyChildren

private theorem n13258 : Good 23 s13258 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13259 : Good 23 s13259 := by
  apply replay (s := s13259) 699008 6600931 31 [3,5,7,11,13,17,31,37,47,71,83,103,233] (prices [(43,13168/22723095213),(823,1/842751),(8191,1/524223)] (1/3300465)) (1/3300465) [s13260,s13261,s13262,s13314,s13323,s13344]
  · decide +kernel
  · exact addChild n13260 (addChild n13261 (addChild n13262 (addChild n13314 (addChild n13323 (addChild n13344 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13345 : Good 23 s13345 := by
  apply replay (s := s13345) 131072 1485595 19 [3,5,7,11,13,17,23,37] (prices [(43,11918/7866963027),(47,70613765803792/9572202746612494065),(823,2059970179/371202650428995),(8191,1/131055)] (1/742797)) (1/742797) []
  · decide +kernel
  · exact emptyChildren

private theorem n13348 : Good 23 s13348 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13349 : Good 23 s13349 := by
  apply replay (s := s13349) 131072 780531 19 [3,5,7,17,37,59,67,83] (prices [(43,49742/11048792415),(4831,1/77295),(8191,1/131055)] (1/390265)) (1/390265) [s13350,s13351,s13352,s13360]
  · decide +kernel
  · exact addChild n13350 (addChild n13351 (addChild n13352 (addChild n13360 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13361 : Good 23 s13361 := by
  apply replay (s := s13361) 9662 501288 17 [3,5,7,37,59,67,83,139,173] (prices [(2161,1/34575)] (2/501287)) (2/501287) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13363 : Good 23 s13363 := by
  apply replay (s := s13363) 16382 522753 17 [3,5,7,13,17,59] (prices [(2161,1/34575),(8191,1/131055)] (1/261376)) (1/261376) [s13364]
  · decide +kernel
  · exact addChild n13364 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13397 : Good 23 s13397 := by
  apply replay (s := s13397) 9662 135489 17 [3,5,7,11,17,53] (prices [(23,50449/1171632480),(8191,1/8190)] (1/67744)) (1/67744) [s13398,s13404]
  · decide +kernel
  · exact addChild n13398 (addChild n13404 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13405 : Good 23 s13405 := by
  apply replay (s := s13405) 9662 103377 17 [3,5,7] (prices [(8647,1/8646)] (1/51688)) (1/51688) [s13406]
  · decide +kernel
  · exact addChild n13406 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13408 : Good 23 s13408 := by
  apply replay (s := s13408) 9662 100460 17 [3,5,7,67,83] (prices [(8191,1/8190),(8647,1/8646)] (2/100459)) (2/100459) [s13409]
  · decide +kernel
  · exact addChild n13409 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13417 : Good 23 s13417 := by
  apply replay (s := s13417) 8192 104610 17 [3,5,7,11,17,19,23,29,67,83,97] (prices [(607,1/9711)] (2/104609)) (2/104609) [s13418,s13419,s13469,s13484]
  · decide +kernel
  · exact addChild n13418 (addChild n13419 (addChild n13469 (addChild n13484 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13486 : Good 23 s13486 := by
  apply replay (s := s13486) 6008 51786 13 [3,5,7,11,17,19,23,31,67] (prices [(103,1/6591)] (2/51785)) (2/51785) [s13487,s13491]
  · decide +kernel
  · exact addChild n13487 (addChild n13491 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13493 : Good 23 s13493 := by
  apply replay (s := s13493) 1214 135035 13 [3,5,7,11,17,23,29,31,53] (prices [(43,1/2751)] (1/67517)) (1/67517) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13496 : Good 23 s13496 := by
  apply replay (s := s13496) 5504 130253 13 [3,5,7,17,19,23,29,31,67,83] (prices [(367,1/5871),(751,1/3003)] (1/65126)) (1/65126) [s13497]
  · decide +kernel
  · exact addChild n13497 emptyChildren

private theorem n12906 : Good 24 s12906 := by
  exact enough (by decide +kernel)

private theorem n12907 : Good 24 s12907 := by
  exact enough (by decide +kernel)

private theorem n12908 : Good 24 s12908 := by
  exact enough (by decide +kernel)

private theorem n12909 : Good 24 s12909 := by
  exact enough (by decide +kernel)

private theorem n12910 : Good 24 s12910 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12911 : Good 24 s12911 := by
  apply replay (s := s12911) 131072 3978536 19 [3,5,7,11,13,17,19,29,83,97,103,127,337,709] (prices [(151,2201569/3534860712405)] (2/3978535)) (2/3978535) [s12912,s12913]
  · decide +kernel
  · exact addChild n12912 (addChild n12913 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12924 : Good 24 s12924 := by
  apply replay (s := s12924) 9662 118391 17 [3,5,7,11,97] (prices [(23,1/47103),(103,1/6591)] (1/59195)) (1/59195) [s12925,s13135,s13164]
  · decide +kernel
  · exact addChild n12925 (addChild n13135 (addChild n13164 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13165 : Good 24 s13165 := by
  apply replay (s := s13165) 9662 113282 17 [3,5,7,17,41,67,83] (prices [(23,97459/896165991),(103,1/6591)] (2/113281)) (2/113281) [s13166,s13237]
  · decide +kernel
  · exact addChild n13166 (addChild n13237 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13239 : Good 24 s13239 := by
  apply replay (s := s13239) 13184 113217 17 [3,5,7,17,67,83,97] (prices [(23,48697/447825888),(103,5441/92554080),(8191,1/8190)] (1/56608)) (1/56608) [s13240,s13246]
  · decide +kernel
  · exact addChild n13240 (addChild n13246 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13248 : Good 24 s13248 := by
  apply replay (s := s13248) 8192 105718 17 [3,5,7,11,13,29,41] (prices [(23,1/47103),(103,1/6591)] (2/105717)) (2/105717) [s13249]
  · decide +kernel
  · exact addChild n13249 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13252 : Good 24 s13252 := by
  apply replay (s := s13252) 8192 821979 17 [3,5,7,13,17,19,29,37,41,67,83,127] (prices [(23,403078/3251333979),(103,1/6591),(8191,1/8190)] (1/410989)) (1/410989) []
  · decide +kernel
  · exact emptyChildren

private theorem n13255 : Good 24 s13255 := by
  exact enough (by decide +kernel)

private theorem n13256 : Good 24 s13256 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13257 : Good 24 s13257 := by
  apply replay (s := s13257) 131072 1089967 19 [3,5,7,11,13,17,23,37,43,53,67,83,103,127,211] (prices [(47,1701313891/221037764787295),(823,134476/25715022855),(8191,1/131055)] (1/544983)) (1/544983) [s13258,s13259,s13345]
  · decide +kernel
  · exact addChild n13258 (addChild n13259 (addChild n13345 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13347 : Good 24 s13347 := by
  apply replay (s := s13347) 9662 201949 17 [3,5,7,29,59,67,83] (prices [(2161,1/34575),(4831,1/77295)] (1/100974)) (1/100974) [s13348,s13349,s13361]
  · decide +kernel
  · exact addChild n13348 (addChild n13349 (addChild n13361 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13362 : Good 24 s13362 := by
  apply replay (s := s13362) 8192 176253 17 [3,5,7,13,29,59] (prices [(2161,1/34575)] (1/88126)) (1/88126) [s13363]
  · decide +kernel
  · exact addChild n13363 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13396 : Good 24 s13396 := by
  apply replay (s := s13396) 8648 88075 17 [3,5,7,11,17,29,53] (prices [(23,8914/253873305),(4831,1/4830)] (1/44037)) (1/44037) [s13397,s13405]
  · decide +kernel
  · exact addChild n13397 (addChild n13405 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13407 : Good 24 s13407 := by
  apply replay (s := s13407) 8648 262770 17 [3,5,7,11,17,43,53,67,83,211] (prices [(23,246947/2078765559),(4831,1/4830),(8191,1/8190)] (2/262769)) (2/262769) [s13408]
  · decide +kernel
  · exact addChild n13408 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13416 : Good 24 s13416 := by
  apply replay (s := s13416) 1214 25071 13 [3,5,11,17,19,23] (prices [(43,1/2751),(103,1/6591),(607,1/9711),(751,1/3003)] (1/12535)) (1/12535) [s13417,s13486]
  · decide +kernel
  · exact addChild n13417 (addChild n13486 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13492 : Good 24 s13492 := by
  apply replay (s := s13492) 1214 23370 13 [3,5,11,17,23,29,31,53] (prices [(43,1/2751),(607,1/9711)] (2/23369)) (2/23369) [s13493]
  · decide +kernel
  · exact addChild n13493 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13495 : Good 24 s13495 := by
  apply replay (s := s13495) 1214 22933 13 [3,5,17,19,23,29] (prices [(43,1/2751),(367,1/5871),(607,1/9711),(751,1/3003)] (1/11466)) (1/11466) [s13496]
  · decide +kernel
  · exact addChild n13496 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13499 : Good 24 s13499 := by
  apply replay (s := s13499) 1214 18747 13 [3,5,17,19,23,31] (prices [(43,1/2751),(103,1/6591),(367,1/5871),(751,1/3003)] (1/9373)) (1/9373) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13503 : Good 24 s13503 := by
  apply replay (s := s13503) 824 19739 13 [3,5,11,17,19,23,29,71] (prices [(43,1/2751),(751,1/3003)] (1/9869)) (1/9869) []
  · decide +kernel
  · exact emptyChildren

private theorem n12904 : Good 25 s12904 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12905 : Good 25 s12905 := by
  apply replay (s := s12905) 26162 2552093 17 [3,5,7,11,13,17,19,23,29,37,67,83,97,103,127,239,337] (prices [(103,1/105471),(127,590335/60852081648)] (1/1276046)) (1/1276046) [s12906,s12907,s12908,s12909,s12910,s12911]
  · decide +kernel
  · exact addChild n12906 (addChild n12907 (addChild n12908 (addChild n12909 (addChild n12910 (addChild n12911 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12923 : Good 25 s12923 := by
  apply replay (s := s12923) 8192 615989 17 [3,5,7,17,19,29,37,67,83,97] (prices [(23,300083/2436540534),(103,1/6591),(127,106309/14687617872),(4831,1/4830)] (1/307994)) (1/307994) [s12924,s13165,s13239]
  · decide +kernel
  · exact addChild n12924 (addChild n13165 (addChild n13239 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13247 : Good 25 s13247 := by
  apply replay (s := s13247) 6008 220285 13 [3,5,7,11,13,29,97,181] (prices [(23,1/47103),(103,1/6591)] (1/110142)) (1/110142) [s13248]
  · decide +kernel
  · exact addChild n13248 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13251 : Good 25 s13251 := by
  apply replay (s := s13251) 8192 71431 17 [3,5,7,17,29,41,67] (prices [(23,9268/94180455),(103,1/6591)] (1/35715)) (1/35715) [s13252]
  · decide +kernel
  · exact addChild n13252 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13254 : Good 25 s13254 := by
  apply replay (s := s13254) 8192 244872 17 [3,5,7,11,13,17,23,29,31,53,59,67,83,103,127] (prices [(47,216485/3475454103)] (2/244871)) (2/244871) [s13255,s13256,s13257]
  · decide +kernel
  · exact addChild n13255 (addChild n13256 (addChild n13257 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13346 : Good 25 s13346 := by
  apply replay (s := s13346) 5504 736399 13 [3,5,7,13,17,29,37,59,67,83,127] (prices [(43,75548/17373469815),(2161,1/34575)] (1/368199)) (1/368199) [s13347,s13362]
  · decide +kernel
  · exact addChild n13347 (addChild n13362 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13395 : Good 25 s13395 := by
  apply replay (s := s13395) 8192 62917 17 [3,5,7,17,29,53,59,67] (prices [(23,3015/15110326),(4831,1/4830)] (1/31458)) (1/31458) [s13396,s13407]
  · decide +kernel
  · exact addChild n13396 (addChild n13407 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13410 : Good 25 s13410 := by
  apply replay (s := s13410) 5504 181538 13 [3,5,7,13,29,53] (prices [(23,638160956/3712815237681),(47,153151/2576554641)] (2/181537)) (2/181537) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13415 : Good 25 s13415 := by
  apply replay (s := s13415) 824 41052 13 [3,5,11,17,23,31,53] (prices [(43,1/2751),(103,1/6591),(607,1/606)] (2/41051)) (2/41051) [s13416,s13492]
  · decide +kernel
  · exact addChild n13416 (addChild n13492 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13494 : Good 25 s13494 := by
  apply replay (s := s13494) 1214 13534 13 [3,5,17,19,23] (prices [(43,1/2751),(103,1/6591),(367,1/5871),(751,1/3003)] (2/13533)) (2/13533) [s13495,s13499]
  · decide +kernel
  · exact addChild n13495 (addChild n13499 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13500 : Good 25 s13500 := by
  apply replay (s := s13500) 824 13023 13 [3,5,17,23,29,31,53] (prices [(43,1/2751),(367,1/5871),(607,1/606)] (1/6511)) (1/6511) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13502 : Good 25 s13502 := by
  apply replay (s := s13502) 824 12355 13 [3,5,7,11,17,19,23,71] (prices [(43,1/2751),(751,1/3003)] (1/6177)) (1/6177) [s13503]
  · decide +kernel
  · exact addChild n13503 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13507 : Good 25 s13507 := by
  apply replay (s := s13507) 824 26925 13 [3,5,17,19,23,29] (prices [(23,1/735),(43,1/2751),(607,1/606),(751,1/3003)] (1/13462)) (1/13462) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13511 : Good 25 s13511 := by
  apply replay (s := s13511) 752 7821 13 [3,5,11,17,19,23] (prices [(103,1/411),(151,1/2415),(733,1/3910),(751,1/3003)] (1/2751)) (1/3910) []
  · decide +kernel
  · exact emptyChildren

private theorem n12902 : Good 26 s12902 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12903 : Good 26 s12903 := by
  apply replay (s := s12903) 6008 55071 13 [3,5,7,17,19,23,29,67] (prices [(23,19624/217829385),(103,1/6591)] (1/27535)) (1/27535) [s12904,s12905,s12923,s13247,s13251]
  · decide +kernel
  · exact addChild n12904 (addChild n12905 (addChild n12923 (addChild n13247 (addChild n13251 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13253 : Good 26 s13253 := by
  apply replay (s := s13253) 5504 47473 13 [3,5,7,17,23,29,31,53,59,67] (prices [(23,2157/11401192)] (1/23736)) (1/23736) [s13254,s13346,s13395,s13410]
  · decide +kernel
  · exact addChild n13254 (addChild n13346 (addChild n13395 (addChild n13410 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13411 : Good 26 s13411 := by
  apply replay (s := s13411) 1472 87163 13 [3,5,7,17,23,31,53,103] (prices [(43,1/2751),(103,1/6591),(151,1/2415)] (1/43581)) (1/43581) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13412 : Good 26 s13412 := by
  apply replay (s := s13412) 2162 21967 13 [3,5,17,29,59] (prices [(43,1/2751),(103,1/6591),(151,1/2415)] (1/10983)) (1/10983) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13414 : Good 26 s13414 := by
  apply replay (s := s13414) 824 9343 13 [3,5,17,23,31] (prices [(43,1/2751),(607,1/606)] (1/4671)) (1/4671) [s13415,s13494,s13500]
  · decide +kernel
  · exact addChild n13415 (addChild n13494 (addChild n13500 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13501 : Good 26 s13501 := by
  apply replay (s := s13501) 752 8766 13 [3,5,11,17,23,31] (prices [(19,1039/3129105),(43,1/2751),(103,1/411)] (2/8765)) (2/8765) [s13502]
  · decide +kernel
  · exact addChild n13502 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13504 : Good 26 s13504 := by
  apply replay (s := s13504) 752 8704 13 [3,5,11,17,19,23] (prices [(43,1/2751),(103,1/411),(751,1/3003)] (2/8703)) (2/8703) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13506 : Good 26 s13506 := by
  apply replay (s := s13506) 824 7061 13 [3,5,17,19,23] (prices [(23,1/735),(43,1/2751),(607,1/606),(751,1/3003)] (1/3530)) (1/3530) [s13507]
  · decide +kernel
  · exact addChild n13507 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13510 : Good 26 s13510 := by
  apply replay (s := s13510) 752 6036 13 [3,5,11,17,23,31] (prices [(43,1/2751),(103,1/411),(151,1/2415)] (2/6035)) (2/6035) [s13511]
  · decide +kernel
  · exact addChild n13511 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12901 : Good 27 s12901 := by
  apply replay (s := s12901) 2162 19464 13 [3,5,7,11,17,23,31,53] (prices [(23,10817/84138549),(43,1/2751),(103,1/6591),(151,1/2415)] (2/19463)) (2/19463) [s12902,s12903,s13253,s13411,s13412]
  · decide +kernel
  · exact addChild n12902 (addChild n12903 (addChild n13253 (addChild n13411 (addChild n13412 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13413 : Good 27 s13413 := by
  apply replay (s := s13413) 752 6758 13 [3,5,7,11,17,23,31] (prices [(43,1/2751),(103,1/411)] (2/6757)) (2/6757) [s13414,s13501,s13504]
  · decide +kernel
  · exact addChild n13414 (addChild n13501 (addChild n13504 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13505 : Good 27 s13505 := by
  apply replay (s := s13505) 752 5725 13 [3,5,17,23,31] (prices [(23,1/735),(43,1/2751),(103,1/411),(607,1/606)] (1/2862)) (1/2862) [s13506]
  · decide +kernel
  · exact addChild n13506 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13509 : Good 27 s13509 := by
  apply replay (s := s13509) 734 4893 13 [3,5,7,17,23] (prices [(47,1/375),(103,1/411),(151,1/2415)] (1/2446)) (1/2446) [s13510]
  · decide +kernel
  · exact addChild n13510 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12900 : Good 28 s12900 := by
  apply replay (s := s12900) 608 4641 13 [3,5,7,11,17,23] (prices [(23,1/735),(47,1/375),(103,1/411)] (1/2320)) (1/2320) [s12901,s13413,s13505]
  · decide +kernel
  · exact addChild n12901 (addChild n13413 (addChild n13505 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13508 : Good 28 s13508 := by
  apply replay (s := s13508) 368 3553 13 [3,5,7,11,17,23] (prices [(23,1/735),(47,1/375),(103,1/411)] (1/1776)) (1/1776) [s13509]
  · decide +kernel
  · exact addChild n13509 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13513 : Good 28 s13513 := by
  apply replay (s := s13513) 152 3434 13 [3,5,7,11,17,23] (prices [(13,2317/1915614),(23,1/183),(47,1/375)] (2/3433)) (2/3433) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13516 : Good 28 s13516 := by
  apply replay (s := s13516) 128 1693 13 [3,5,7,11,23] (prices [(23,1/183),(103,1/411)] (1/846)) (1/846) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13518 : Good 28 s13518 := by
  apply replay (s := s13518) 138 4733 13 [3,5,7,11,17,23] (prices [(19,1/75),(103,1/411),(137,1/273)] (1/2366)) (1/2366) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13519 : Good 28 s13519 := by
  apply replay (s := s13519) 152 1751 13 [3,5,7,11,17,23] (prices [(23,1/183),(103,1/411)] (1/875)) (1/95) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12899 : Good 29 s12899 := by
  apply replay (s := s12899) 152 2139 13 [3,5,7,11,23] (prices [(23,1/183),(43,1/1069),(47,1/375),(103,1/411)] (1/303)) (1/1069) [s12900,s13508]
  · decide +kernel
  · exact addChild n12900 (addChild n13508 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13512 : Good 29 s13512 := by
  apply replay (s := s13512) 152 2204 13 [3,5,7,11,23] (prices [(13,1/831),(19,1/303),(23,1/183),(47,1/375)] (2/2203)) (2/2203) [s13513]
  · decide +kernel
  · exact addChild n13513 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13515 : Good 29 s13515 := by
  apply replay (s := s13515) 128 1059 13 [3,5,7,11,23] (prices [(23,1/183),(103,1/411)] (1/529)) (1/529) [s13516]
  · decide +kernel
  · exact addChild n13516 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13517 : Good 29 s13517 := by
  apply replay (s := s13517) 152 1367 13 [3,5,7,11,23] (prices [(19,1/303),(23,1/183),(103,1/411)] (1/683)) (1/95) [s13518,s13519]
  · decide +kernel
  · exact addChild n13518 (addChild n13519 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13524 : Good 29 s13524 := by
  apply replay (s := s13524) 128 1285 13 [3,5,7,11,19,23] (prices [(19,1/75),(23,1/183),(47,1/375),(103,1/411)] (1/642)) (1/642) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12898 : Good 30 s12898 := by
  apply replay (s := s12898) 128 1356 13 [3,5,7,11,23] (prices [(19,1/75),(23,1/183),(47,1/375)] (2/1355)) (2/1355) [s12899,s13512]
  · decide +kernel
  · exact addChild n12899 (addChild n13512 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13514 : Good 30 s13514 := by
  apply replay (s := s13514) 128 950 13 [3,5,7,23] (prices [(23,1/183),(43,2/949),(103,1/411)] (1/75)) (1/95) [s13515,s13517]
  · decide +kernel
  · exact addChild n13515 (addChild n13517 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13520 : Good 30 s13520 := by
  apply replay (s := s13520) 114 797 7 [3,5,7,11] (prices [(23,1/183)] (1/398)) (1/398) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13521 : Good 30 s13521 := by
  apply replay (s := s13521) 128 1037 13 [3,5,7,11,23] (prices [(19,1/75),(23,1/183)] (1/518)) (1/95) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13523 : Good 30 s13523 := by
  apply replay (s := s13523) 128 904 13 [3,5,7,11,19,23] (prices [(19,1/75),(23,1/183),(47,1/375),(103,1/411)] (2/903)) (2/903) [s13524]
  · decide +kernel
  · exact addChild n13524 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n12897 : Good 31 s12897 := by
  apply replay (s := s12897) 128 759 13 [3,5,7,23] (prices [(19,1/75),(23,1/183)] (1/379)) (1/95) [s12898,s13514,s13520,s13521]
  · decide +kernel
  · exact addChild n12898 (addChild n13514 (addChild n13520 (addChild n13521 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13522 : Good 31 s13522 := by
  apply replay (s := s13522) 104 2190 7 [3,5,7,11,19] (prices [(13,1/831),(19,1/75),(23,1/183),(47,1/375)] (182/78945)) (2/2189) [s13523]
  · decide +kernel
  · exact addChild n13523 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n13525 : Good 31 s13525 := by
  apply replay (s := s13525) 104 596 7 [3,5] (prices [(19,1/75),(23,1/183)] (2/595)) (93/7735) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n0 (branch37 : Good 31 s1) : Good 32 s0 := by
  apply replay (s := s0) 104 517 7 [3,5,7] (prices [(19,1/75),(23,1/183)] (1/258)) (193/16770) [s1,s12897,s13522,s13525]
  · decide +kernel
  · exact addChild branch37 (addChild n12897 (addChild n13522 (addChild n13525 emptyChildren)))


theorem only_37 (branch37 : Good 31 (37,1,2097152,{11,13,23,37})) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H3 :=
  from_root (n0 branch37)

end TwentyThreeCertificate

#print axioms TwentyThreeCertificate.only_37
