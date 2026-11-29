import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
# The residual-23 case of Erdős 1052

The parent is @billylubanski's #48025. The terminal-price argument and
descent follow @drdedge's #44080. The prime-forest reduction by @adammcarter
supplies master_gen. The new prime-chain bound, exact dyadic exponent windows and
bounded-depth replay check the complete finite certificate.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

namespace PrimeChainEnvelope

def base (q : ℕ) : ℚ := ((q : ℚ)+1)/((q : ℚ)-1)
def term (q : ℕ) : ℚ := 1+1/(q : ℚ)
def candidate (q j : ℕ) : ℕ := 2*j*q-1
def excluded (p : ℕ) : Prop :=
  ∃ d ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ), 1 < d ∧ d < p ∧ p % d = 0

instance (p : ℕ) : Decidable (excluded p) := by unfold excluded; infer_instance

private theorem prime_allowed {p : ℕ} (hp : p.Prime) : ¬ excluded p := by
  rintro ⟨d,_,hlt,hhi,hmod⟩
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private theorem cand_mono (q : ℕ) {i j : ℕ} (hij : i ≤ j) : candidate q i ≤ candidate q j := by
  unfold candidate
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hij)) 1

private theorem cand_ge {q j : ℕ} (hq : 2 ≤ q) (hj : 0 < j) : 2 ≤ candidate q j := by
  have h := cand_mono q (show 1 ≤ j by omega)
  change 2*1*q-1 ≤ candidate q j at h
  omega

/-- The final interval starts at multiplier L. The preceding candidates are
    inspected separately with the supplied bound f. -/
def maxTail (q L : ℕ) (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => base (candidate q L)
  | n+1 => if excluded (candidate q (n+1)) then maxTail q L f n
    else max (f (candidate q (n+1))) (maxTail q L f n)

private theorem tail_step (q L n : ℕ) (f : ℕ → ℚ) :
    maxTail q L f n ≤ maxTail q L f (n+1) := by
  simp only [maxTail]
  split
  · exact le_rfl
  · exact le_max_right _ _

private theorem base_le_tail (q L n : ℕ) (f : ℕ → ℚ) :
    base (candidate q L) ≤ maxTail q L f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (tail_step q L n f)

private theorem entry_le {q L j : ℕ} {f : ℕ → ℚ} (hj : 0 < j)
    (ok : ¬ excluded (candidate q j)) : ∀ n, j ≤ n → f (candidate q j) ≤ maxTail q L f n := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro h
    rcases Nat.eq_or_lt_of_le h with eq | lt
    · subst j
      simpa only [maxTail, if_neg ok] using le_max_left (f (candidate q (n+1))) (maxTail q L f n)
    · exact (ih (by omega)).trans (tail_step q L n f)

private theorem tail_le {q L n : ℕ} {f : ℕ → ℚ} {cap : ℚ}
    (hb : base (candidate q L) ≤ cap)
    (h : ∀ j, 0 < j → j ≤ n → ¬ excluded (candidate q j) → f (candidate q j) ≤ cap) :
    maxTail q L f n ≤ cap := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    have prior := ih (fun j hj hn ok => h j hj (by omega) ok)
    simp only [maxTail]
    split
    · exact prior
    · exact max_le (h (n+1) (by omega) le_rfl (by assumption)) prior

def bound (L : ℕ) : ℕ → ℕ → ℚ
  | 0, q => base q
  | d+1, q => term q * maxTail q L (bound L d) (L-1)

private theorem term_nonneg (q : ℕ) : 0 ≤ term q := by unfold term; positivity

theorem bound_le_base {L : ℕ} (hL : 0 < L) :
    ∀ d q, 2 ≤ q → bound L d q ≤ base q := by
  intro d
  induction d with
  | zero => intros; exact le_rfl
  | succ d ih =>
    intro q hq
    have hc : 2 ≤ candidate q 1 := cand_ge hq (by decide)
    have tail : maxTail q L (bound L d) (L-1) ≤ base (candidate q 1) := by
      apply tail_le (B_anti hc (cand_mono q hL))
      intro j hj _ _
      exact (ih _ (cand_ge hq hj)).trans (B_anti hc (cand_mono q hj))
    calc
      bound L (d+1) q ≤ term q * base (candidate q 1) := mul_le_mul_of_nonneg_left tail (term_nonneg q)
      _ ≤ base q := B_step hq (by unfold candidate; omega)

theorem term_le_bound {L : ℕ} (hL : 0 < L) (d q : ℕ) (hq : 2 ≤ q) : term q ≤ bound L d q := by
  cases d with
  | zero => exact one_add_le_B hq
  | succ d =>
    have hb : 1 ≤ base (candidate q L) := by
      have t := one_add_le_B (cand_ge hq hL)
      have pos : (0 : ℚ) ≤ 1 / (candidate q L : ℚ) := by positivity
      unfold base
      linarith
    have h := hb.trans (base_le_tail q L (L-1) (bound L d))
    simpa only [bound, mul_one] using mul_le_mul_of_nonneg_left h (term_nonneg q)

theorem depth_decreases {L : ℕ} (hL : 0 < L) :
    ∀ d q, 2 ≤ q → bound L (d+1) q ≤ bound L d q := by
  intro d
  induction d with
  | zero => exact bound_le_base hL 1
  | succ d ih =>
    intro q hq
    change term q * maxTail q L (bound L (d+1)) (L-1) ≤ term q * maxTail q L (bound L d) (L-1)
    apply mul_le_mul_of_nonneg_left _ (term_nonneg q)
    apply tail_le (base_le_tail q L (L-1) (bound L d))
    intro j hj hmax ok
    exact (ih _ (cand_ge hq hj)).trans (entry_le hj ok _ hmax)

theorem edge {L q p : ℕ} (hL : 0 < L) (d : ℕ)
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2) (hd : q ∣ p+1) :
    term q * bound L d p ≤ bound L d q := by
  cases d with
  | zero => exact B_step hq.two_le (two_mul_le hq hq2 hp hp2 hd)
  | succ d =>
    have h2 : 2 ∣ p+1 := by
      rcases hp.eq_two_or_odd with e | e
      · exact (hp2 e).elim
      · omega
    have cop := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
    obtain ⟨j,hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd cop h2 hd
    have eq : p+1 = 2*j*q := by rw [hj]; ac_rfl
    have pos : 0 < j := by
      by_contra! h
      have e : j=0 := by omega
      simp [e] at eq
    have ep : p = candidate q j := by unfold candidate; omega
    have inner : bound L d p ≤ maxTail q L (bound L d) (L-1) := by
      by_cases small : j < L
      · rw [ep]
        exact entry_le pos (ep ▸ prime_allowed hp) _ (by omega)
      · have ord : candidate q L ≤ p := ep ▸ cand_mono q (by omega)
        exact (bound_le_base hL d p hp.two_le).trans
          ((B_anti (cand_ge hq.two_le hL) ord).trans (base_le_tail q L (L-1) (bound L d)))
    exact mul_le_mul_of_nonneg_left ((depth_decreases hL d p hp.two_le).trans inner) (term_nonneg q)

/-- In the distinguished-seed form of the unitary-perfect balance, every
    ordinary terminal may use the finite-depth envelope. -/
theorem seed_leaves {Lmax depth a K K' s : ℕ} {N P : Finset ℕ}
    (hL : 0 < Lmax) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : (2^a+1)*K'*(∏ q ∈ P, (q+1)) = 2^(a+1)*K*(∏ q ∈ P,q))
    (hs : s ∈ P) (hsN : s ∉ N) (hseed : s ∣ 2^a+1) :
    ∃ V : Finset ℕ, V ⊆ P ∧
      (∀ q ∈ V, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ N) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((K':ℚ)/K)*
        (∏ q ∈ V, if q=s then term q else bound Lmax depth q) := by
  classical
  have noFeed := (facts hP hK E).2.2.2.1 s (hP s hs).1 (hP s hs).2 hsN hseed
  refine master_gen hP hK hK0 E
    (fun q => if q=s then term q else bound Lmax depth q) ?_ ?_
  · intro q hq
    by_cases he : q=s
    · simp only [if_pos he]
      exact ⟨le_rfl, one_add_le_B (hP q hq).1.two_le⟩
    · simp only [if_neg he]
      exact ⟨term_le_bound hL depth q (hP q hq).1.two_le,
        bound_le_base hL depth q (hP q hq).1.two_le⟩
  · intro p hp c hc hd _ _
    by_cases ce : c=s
    · subst c
      exact (noFeed p hp hd).elim
    · simp only [if_neg ce]
      have smaller : (if p=s then term p else bound Lmax depth p) ≤ bound Lmax depth p := by
        split
        · exact term_le_bound hL depth p (hP p hp).1.two_le
        · exact le_rfl
      exact (mul_le_mul_of_nonneg_left smaller (term_nonneg c)).trans
        (edge hL depth (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd)

def cost (L depth q : ℕ) : ℚ := bound L depth q - 1

theorem cost_nonneg {L q : ℕ} (hL : 0 < L) (depth : ℕ) (hq : 2 ≤ q) :
    0 ≤ cost L depth q := by
  have t := term_le_bound hL depth q hq
  have n : 0 ≤ 1 / (q:ℚ) := by positivity
  unfold term at t
  unfold cost
  linarith

theorem cost_le_universal {L q : ℕ} (hL : 0 < L) (depth : ℕ) (hq : 2 ≤ q) :
    cost L depth q ≤ 2 / ((q:ℚ)-1) := by
  have t := bound_le_base hL depth q hq
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  have hn : (q:ℚ)-1 ≠ 0 := by linarith
  calc
    cost L depth q ≤ base q - 1 := sub_le_sub_right t 1
    _ = 2 / ((q:ℚ)-1) := by unfold base; field_simp [hn]; ring

/- The product-to-sum step follows @drdedge's #44080. -/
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
theorem forest_gap {Lmax depth a K K' s : ℕ} {N P : Finset ℕ}
    (hL : 0 < Lmax) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : (2^a+1)*K'*(∏ q ∈ P, (q+1)) = 2^(a+1)*K*(∏ q ∈ P,q))
    (hs : s ∈ P) (hsN : s ∉ N) (hseed : s ∣ 2^a+1)
    (ha100 : 100 ≤ a) (hx1 : ((K':ℚ)/K)/2 ≤ 1) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d ∈ N) ∧
      1-((K':ℚ)/K)/2-1/(2:ℚ)^100 ≤
        ∑q∈L,(if q=s then 1/(q:ℚ) else cost Lmax depth q) := by
  obtain ⟨L,hLP,hshape,lower⟩ := seed_leaves (depth := depth) hL hP hK hK0 E hs hsN hseed
  refine ⟨L,hLP,hshape,?_⟩
  let x : ℚ := ((K':ℚ)/K)/2
  let d : ℚ := 1/(2:ℚ)^a
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hw (q) (hq:q∈L) : 1 ≤ (if q=s then term q else bound Lmax depth q) := by
    have pos : 0 ≤ 1/(q:ℚ) := by positivity
    have v : (1:ℚ) ≤ 1+1/(q:ℚ) := by linarith
    by_cases e:q=s
    · simpa only [if_pos e, term] using v
    · simpa only [if_neg e] using v.trans (term_le_bound hL depth q (hP q (hLP hq)).1.two_le)
  have hn : 1 ≤ ((1+d)*x)*(∏q∈L,(if q=s then term q else bound Lmax depth q)) := by
    dsimp [d,x]
    linarith only [lower]
  have gap := gap_of_prod hw (mul_nonneg (by linarith : 0≤1+d) hx0) hn
  have hd : d ≤ 1/(2:ℚ)^100 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha100)
  have err := (mul_le_of_le_one_right hd0 hx1).trans hd
  have g : 1 - x - 1/(2:ℚ)^100 ≤ ∑q∈L,((if q=s then term q else bound Lmax depth q)-1) := by
    change d*x ≤ _ at err
    linarith only [gap,err]
  convert g using 1
  apply Finset.sum_congr rfl
  intro q hq
  by_cases e:q=s
  · simp [e, term]
  · simp [e, cost]

end PrimeChainEnvelope

namespace TwentyThreeFrontier
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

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
      PrimeChainEnvelope.cost 6 2 q ≤ ((((q+1)/2^((q+1).factorization 2))).factorization 3:ℚ)*rate+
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
  obtain ⟨L,sub,leaf,gap⟩ := PrimeChainEnvelope.forest_gap (Lmax := 6) (depth := 2) (by decide) pp nk positive balance hs (out s hs) seed large below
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
  let W := fun q : ℕ => PrimeChainEnvelope.cost 6 2 q
  have tB : (∑q∈T,W q) ≤ (c:ℚ)*rate+∑f∈X,cost f := by
    apply price_bound rate0 pr0 (fun q _ => Finset.filter_subset _ X)
      (fun f hf q hq r hr dq dr => one f hf q hq r hr (mem_filter.mp dq).2 (mem_filter.mp dr).2) charge
    intro q hq
    exact cover q (oP q (ot q hq).1) (ne_of_mem_erase (ot q hq).1) (term q hq) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^e-2)) := by
    apply le_trans (b := ∑q∈M,2/((q:ℚ)-1))
    · exact Finset.sum_le_sum fun q hq =>
        PrimeChainEnvelope.cost_le_universal (by decide : 0<6) 2 (pr q (oP q (mem_filter.mp hq).1)).1.two_le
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
        PrimeChainEnvelope.cost 6 2 q ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (ordinary : y≠s) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    PrimeChainEnvelope.cost 6 2 y ≤ ((((y+1)/2^((y+1).factorization 2))).factorization 3:ℚ)*rate +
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
    apply ((PrimeChainEnvelope.cost_le_universal (by decide : 0 < 6) 2 (pr y hy).1.two_le).trans (tail y (by omega))).trans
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
      PrimeChainEnvelope.cost 6 2 q ≤ (j.val:ℚ)*rate+∑f∈U,cost f)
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


/-! Batched proper-divisor witnesses for prime-chain certificates.

The product groups trial primes into one gcd. When q divides that product,
the smaller group products may still expose a proper factor. Acceptance
requires an actual proper divisor regardless of the supplied integers. -/
namespace PrimeGcdSieve

def gcdProper (q m : ℕ) : Bool :=
  let d := Nat.gcd q m
  1<d && d<q

def hit (q product : ℕ) (masks : List ℕ) : Bool :=
  let d := Nat.gcd q product
  1<d && (d<q || (d==q && masks.any (gcdProper q)))

private theorem no_proper {q m : ℕ} (hp : q.Prime)
    (lo : 1<q.gcd m) (hi : q.gcd m<q) : False := by
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left q m) with h | h
  · rw [h] at lo
    exact (Nat.lt_irrefl _) lo
  · rw [h] at hi
    exact (Nat.lt_irrefl _) hi

theorem hit_sound {q product : ℕ} {masks : List ℕ}
    (h : hit q product masks = true) : ¬ q.Prime := by
  intro hp
  simp only [hit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  rcases h with ⟨lo,hi | ⟨_,m,_,hm⟩⟩
  · exact no_proper hp lo hi
  · have p : 1<q.gcd m ∧ q.gcd m<q := by
      simpa only [gcdProper,Bool.and_eq_true,decide_eq_true_eq] using hm
    exact no_proper hp p.1 p.2

end PrimeGcdSieve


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
   PrimeChainEnvelope.cost 6 2 q ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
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
  q < 2 ∨ PrimeGcdSieve.hit q 107665672153893392710157502553216633202133599504042406172290742601515209363198678617889462563633665244676068481888135699460074839686519852457010337305 [5129070721862226078915832635189124727922036295054082451685549972552721798765, 88529716424439975505391964107131752435456145218954902812379879627075002081, 48043650704537156138681225408954582896883352589362286730904639274484119219747074647, 8102257716386528400764349444785436506131543014057790580272679766296011728662539, 23330371262141942471761653753530976393501561105587288744148911789202882074422917360147149, 351698384659625471548510680093286421748827714728109298906712881621490630721780499864103] = true ∨ ∃ d∈ds, 1 < d ∧ d < q ∧ q%d = 0

instance (ds : List ℕ) (q : ℕ) : Decidable (Composite ds q) := by
  unfold Composite
  infer_instance

theorem prime_survives (ds : List ℕ) {q : ℕ} (hp : q.Prime) : ¬ Composite ds q := by
  rintro (hlt | batched | ⟨d,_,hlo,hhi,hd⟩)
  · exact (not_lt_of_ge hp.two_le) hlt
  · exact PrimeGcdSieve.hit_sound batched hp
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
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f ∨ Composite ds q ∨ PrimeChainEnvelope.cost 6 2 q ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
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
    rcases hfee k j U hU hk hlo hhi hordinary with cheap | excluded | sharp
    · exact (PrimeChainEnvelope.cost_le_universal (by decide : 0 < 6) 2 hp.two_le).trans cheap
    · exact (prime_survives ds hp excluded).elim
    · exact sharp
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


end TwentyThreeCertificate


/-! Structurally recursive sorting for the short lists of prime endpoints. -/
namespace ResidualEndpointOrder

variable (r : ℕ → ℕ → Prop) [DecidableRel r] [IsTrans ℕ r] [Std.Antisymm r] [Std.Total r]

def ordered (s : Multiset ℕ) : List ℕ :=
  Quot.liftOn s (List.insertionSort r) fun a b perm =>
    ((List.perm_insertionSort r a).trans (perm.trans (List.perm_insertionSort r b).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort r a) (List.pairwise_insertionSort r b)

theorem agrees (s : Multiset ℕ) : ordered r s = s.sort r := by
  refine Quot.inductionOn s ?_
  intro xs
  exact (List.mergeSort_eq_insertionSort r xs).symm

def ascending (X : Finset ℕ) : List ℕ := ordered (·≤·) X.val
def descending (X : Finset ℕ) : List ℕ := ordered (·≥·) X.val

theorem descending_eq (X : Finset ℕ) : descending X = X.sort (·≥·) :=
  agrees (·≥·) X.val

example : ascending {11,13,19,23,47}=[11,13,19,23,47] := by decide +kernel
example : descending {11,13,19,23,47}=[47,23,19,13,11] := by decide +kernel

end ResidualEndpointOrder


/-! Exact exponent intervals for testing an ordinary prime of the form
  2^k * 3^j * product(U) - 1. -/
open Finset
open TwentyThreeCertificate

namespace ResidualExponentWindow

def rowBase (j : ℕ) (U : Finset ℕ) : ℕ := 3^j * ∏ f∈U, f
def rowLog (lo v : ℕ) : ℕ := ((lo+1)/v).log2
def lower (lo v : ℕ) : ℕ := max 1 (rowLog lo v)

private theorem log_le {a b : ℕ} (h : a≤b) : a.log2≤b.log2 := by
  by_cases zero : a=0
  · simp [zero]
  · apply (Nat.le_log2 (by omega : b≠0)).mpr
    exact (Nat.log2_self_le zero).trans h

theorem bounds {lo hi v k : ℕ} (hv : 0<v) (hk : 1≤k)
    (small : lo≤2^k*v-1) (big : 2^k*v-1≤hi) :
    lower lo v ≤ k ∧ k ≤ rowLog hi v := by
  have pos : 0<2^k*v := Nat.mul_pos (by positivity) hv
  have small' : lo+1 ≤ 2^k*v := by omega
  have big' : 2^k*v ≤ hi+1 := by omega
  have h₁ : (lo+1)/v ≤ 2^k := by
    simpa only [Nat.mul_div_cancel _ hv] using (Nat.div_le_div_right small' : (lo+1)/v ≤ 2^k*v/v)
  have h₂ := (Nat.le_div_iff_mul_le hv).mpr big'
  exact ⟨max_le hk (by simpa only [rowLog,Nat.log2_two_pow] using log_le h₁),
    by simpa only [rowLog,Nat.log2_two_pow] using log_le h₂⟩

def InWindow (lo hi v : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ i : Fin (rowLog hi v + 1 - lower lo v), P (lower lo v + i.val)

instance (lo hi v : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Decidable (InWindow lo hi v P) := by unfold InWindow; infer_instance

theorem checked {lo hi v k : ℕ} {P : ℕ → Prop} (hv : 0<v) (hk : 1≤k)
    (small : lo≤2^k*v-1) (big : 2^k*v-1≤hi) (passed : InWindow lo hi v P) : P k := by
  obtain ⟨low,high⟩ := bounds hv hk small big
  have r := passed ⟨k-lower lo v, by omega⟩
  rwa [show lower lo v+(k-lower lo v)=k by omega] at r

def priceCut (H : ℕ) (price : ℚ) : ℕ :=
  if 0 < price then min H (⌈2/price⌉₊ + 1) else H

theorem above_price {H q : ℕ} {price : ℚ} (within : q≤H) (above : priceCut H price < q) :
    2/((q:ℚ)-1) ≤ price := by
  by_cases hp : 0 < price
  · have lt : min H (⌈2/price⌉₊ + 1) < q := by simpa only [priceCut,if_pos hp] using above
    have hi : ⌈2/price⌉₊+1 < q := by
      by_contra! le
      exact (Nat.not_lt_of_ge (le_min within le)) lt
    have ceil_le : ((⌈2/price⌉₊:ℕ):ℚ) + 1 < (q:ℚ) := by exact_mod_cast hi
    have nc : 0 ≤ ((⌈2/price⌉₊:ℕ):ℚ) := by positivity
    have t : (2:ℚ)/price ≤ q-1 := (Nat.le_ceil _).trans (by linarith)
    exact (div_le_iff₀ (by linarith : 0<(q:ℚ)-1)).mpr
      (by simpa only [mul_comm] using (div_le_iff₀ hp).mp t)
  · simp only [priceCut,if_neg hp] at above
    omega

theorem ordinary_eq (k j : ℕ) (U : Finset ℕ) : ordinary k j U = 2^k*rowBase j U-1 := by
  simp only [ordinary,rowBase,Nat.mul_assoc]

end ResidualExponentWindow


/-! Enumerate only endpoint subsets whose product can still lie in the prime
window. Removing a chosen positive endpoint divides the remaining budget. -/
open Finset TwentyThreeCertificate

namespace ResidualSubsetWindow

def visit : List ℕ → ℕ → List (Finset ℕ)
  | [], _ => [∅]
  | f::fs, cap =>
    visit fs cap ++ if 0<f ∧ f≤cap then (visit fs (cap/f)).map (insert f) else []

theorem visit_complete {fs : List ℕ} {U : Finset ℕ} {cap : ℕ}
    (positive : ∀ f∈fs, 0<f) (inc : ∀ f∈U, f∈fs) (small : (∏ f∈U,f) ≤ cap) :
    U∈visit fs cap := by
  induction fs generalizing U cap with
  | nil =>
    have empty : U=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro f hf
      simpa using inc f hf)
    simp [empty,visit]
  | cons f fs ih =>
    have tail : ∀ y∈fs, 0<y := fun y hy => positive y (List.mem_cons_of_mem _ hy)
    have pf : 0<f := positive f List.mem_cons_self
    by_cases hf : f∈U
    · have sub : ∀ y∈U.erase f, y∈fs := by
        intro y hy
        exact (List.mem_cons.mp (inc y (Finset.mem_of_mem_erase hy))).resolve_left (Finset.ne_of_mem_erase hy)
      have rest : 0 < ∏ y∈U.erase f,y := Finset.prod_pos fun y hy => tail y (sub y hy)
      have mult : f*(∏ y∈U.erase f,y)=∏ y∈U,y := mul_prod_erase U id hf
      have cost : f≤cap := (Nat.le_mul_of_pos_right _ rest).trans (by rw [mult]; exact small)
      have rem : (∏ y∈U.erase f,y)≤cap/f := (Nat.le_div_iff_mul_le pf).mpr
        (by rw [mul_comm, mult]; exact small)
      have child := ih tail sub rem
      simp only [visit,if_pos (And.intro pf cost),List.mem_append,List.mem_map]
      exact Or.inr ⟨U.erase f,child,insert_erase hf⟩
    · have sub : ∀ y∈U, y∈fs := by
        intro y hy
        rcases List.mem_cons.mp (inc y hy) with rfl | same
        · exact (hf hy).elim
        · exact same
      exact List.mem_append_left _ (ih tail sub small)

def choices (X : Finset ℕ) (cap : ℕ) : List (Finset ℕ) :=
  visit (ResidualEndpointOrder.descending X) cap

theorem covered {X U : Finset ℕ} {cap : ℕ} (positive : ∀ f∈X, 0<f)
    (sub : U∈X.powerset) (small : (∏ f∈U,f)≤cap) : U∈choices X cap := by
  unfold choices
  rw [ResidualEndpointOrder.descending_eq]
  exact visit_complete (fun f hf => positive f ((X.mem_sort (·≥·)).mp hf))
    (fun _ hf => (X.mem_sort (·≥·)).mpr ((mem_powerset.mp sub) hf)) small

theorem product_le {k j H : ℕ} {U : Finset ℕ} (hk : 1≤k) (h : ordinary k j U≤H) :
    (∏ f∈U,f) ≤ (H+1)/2 := by
  have hpow : 2≤2^k := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hk
  have hc : 2≤2^k*3^j := hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have prod := Nat.mul_le_mul_right (∏ f∈U,f) hc
  have big : (2^k*3^j)*(∏ f∈U,f)≤H+1 := by unfold ordinary at h; omega
  exact (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by simpa only [Nat.mul_comm 2] using prod.trans big)

end ResidualSubsetWindow


/-! A finite check for terminal prices and successor states. Subsets are
enumerated in decreasing endpoint order up to the allowed product. Each
surviving subset determines a finite interval of dyadic exponents. -/
open Finset
open TwentyThreeCertificate
open ResidualExponentWindow ResidualSubsetWindow


/-! Reuse a kernel-checked rational ceiling at repeated prime endpoints. -/
namespace CertifiedPriceLookup

inductive Tree where
  | empty
  | node (key numerator exponent : ℕ) (left right : Tree)

def ceiling (key numerator exponent : ℕ) : ℚ :=
  (numerator : ℚ) / ((key : ℚ) * 2^exponent)

def Valid (cost : ℕ → ℚ) : Tree → Prop
  | .empty => True
  | .node k n e left right => cost k ≤ ceiling k n e ∧ Valid cost left ∧ Valid cost right

def check (cost : ℕ → ℚ) : Tree → Bool
  | .empty => true
  | .node k n e left right =>
    decide (cost k ≤ ceiling k n e) && check cost left && check cost right

theorem checked {cost : ℕ → ℚ} {t : Tree} (ok : check cost t = true) : Valid cost t := by
  induction t with
  | empty => trivial
  | node k n e left right il ir =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,il ok.1.2,ir ok.2⟩

def accepts (q : ℕ) (price : ℚ) : Tree → Bool
  | .empty => false
  | .node k n e left right =>
    if q < k then accepts q price left else
    if k < q then accepts q price right else decide (ceiling k n e ≤ price)

theorem sound {cost : ℕ → ℚ} {q : ℕ} {price : ℚ} {t : Tree}
    (valid : Valid cost t) (pass : accepts q price t = true) : cost q ≤ price := by
  induction t with
  | empty => simp [accepts] at pass
  | node k n e left right il ir =>
    obtain ⟨entry,hl,hr⟩ := valid
    by_cases lt : q < k
    · exact il hl (by simpa only [accepts,if_pos lt] using pass)
    by_cases gt : k < q
    · exact ir hr (by simpa only [accepts,if_neg lt,if_pos gt] using pass)
    have eq := Nat.le_antisymm (Nat.le_of_not_gt gt) (Nat.le_of_not_gt lt)
    have close := of_decide_eq_true (show decide (ceiling k n e ≤ price) = true from
      by simpa only [accepts,if_neg lt,if_neg gt] using pass)
    rw [eq]
    exact entry.trans close

end CertifiedPriceLookup


namespace Residual23Prices
open CertifiedPriceLookup

private def table : Tree :=
(.node 77585077 27 4 (.node 4216063 77 6 (.node 316391 19 4 (.node 48767 83 6 (.node 9871 75 6 (.node 1033 5 2 (.node 383 385 8 (.node 137 25 4 (.node 113 6 2 (.node 103 81 6 .empty .empty) (.node 131 86 6 .empty .empty)) (.node 191 75 6 (.node 151 299 8 .empty .empty) (.node 367 107 6 .empty .empty))) (.node 751 299 8 (.node 571 321 8 (.node 547 107 6 .empty .empty) (.node 733 4917 12 .empty .empty)) (.node 1031 5 2 (.node 823 4917 12 .empty .empty) .empty))) (.node 6361 6657 12 (.node 1627 105 6 (.node 1213 19 4 (.node 1117 5 2 .empty .empty) (.node 1471 75 6 .empty .empty)) (.node 5503 4893 12 (.node 1663 299 8 .empty .empty) (.node 6007 75 6 .empty .empty))) (.node 9343 299 8 (.node 7621 26 4 (.node 7591 21 4 .empty .empty) (.node 8647 6486 12 .empty .empty)) (.node 9661 6486 12 (.node 9397 427 8 .empty .empty) .empty)))) (.node 25111 105 6 (.node 16447 299 8 (.node 12721 75 6 (.node 12241 105 6 (.node 11743 4916 12 .empty .empty) (.node 12553 75 6 .empty .empty)) (.node 13723 6 2 (.node 13183 4779 12 .empty .empty) (.node 15823 81 6 .empty .empty))) (.node 18793 4916 12 (.node 18301 75 6 (.node 17293 19 4 .empty .empty) (.node 18541 299 8 .empty .empty)) (.node 24481 21 4 (.node 19423 5 2 .empty .empty) .empty))) (.node 34591 5 2 (.node 26881 75 6 (.node 26407 26 4 (.node 25447 6486 12 .empty .empty) (.node 26573 85 6 .empty .empty)) (.node 30367 6486 12 (.node 28411 102 6 .empty .empty) (.node 33023 306 8 .empty .empty))) (.node 38183 21 4 (.node 36607 77 6 (.node 35227 75 6 .empty .empty) (.node 38167 417 8 .empty .empty)) (.node 39551 6 2 (.node 39103 5 2 .empty .empty) .empty))))) (.node 131317 19 4 (.node 74167 321 8 (.node 60901 102 6 (.node 54463 5 2 (.node 52321 106498 16 (.node 48991 75 6 .empty .empty) (.node 53147 21 4 .empty .empty)) (.node 60727 6657 12 (.node 56827 107 6 .empty .empty) (.node 60733 76459 16 .empty .empty))) (.node 69151 75 6 (.node 66047 77 6 (.node 65983 5121 12 .empty .empty) (.node 66943 4916 12 .empty .empty)) (.node 71551 19 4 (.node 70457 5 2 .empty .empty) .empty))) (.node 100447 19 4 (.node 95083 321 8 (.node 79103 5 2 (.node 76367 25 4 .empty .empty) (.node 94207 5121 12 .empty .empty)) (.node 98047 6827 12 (.node 97927 75 6 .empty .empty) (.node 98303 5 2 .empty .empty))) (.node 121951 19 4 (.node 108631 75 6 (.node 106291 21 4 .empty .empty) (.node 113647 5 2 .empty .empty)) (.node 131063 5 2 (.node 126583 81 6 .empty .empty) .empty)))) (.node 196607 21 4 (.node 152671 299 8 (.node 149503 4779 12 (.node 137803 21 4 (.node 132071 19 4 .empty .empty) (.node 141727 27 4 .empty .empty)) (.node 152461 406 8 (.node 150343 76459 16 .empty .empty) (.node 152563 75 6 .empty .empty))) (.node 163201 5 2 (.node 154723 5 2 (.node 154591 81 6 .empty .empty) (.node 155383 75 6 .empty .empty)) (.node 195967 19 4 (.node 190753 4779 12 .empty .empty) .empty))) (.node 252151 81 6 (.node 225527 25 4 (.node 210943 5121 12 (.node 205567 5 2 .empty .empty) (.node 212587 5 2 .empty .empty)) (.node 243871 6486 12 (.node 242911 19 4 .empty .empty) .empty)) (.node 264127 321 8 (.node 263167 107 6 (.node 262111 103766 16 .empty .empty) (.node 263503 19 4 .empty .empty)) (.node 313931 5 2 (.node 281887 77 6 .empty .empty) .empty)))))) (.node 1263103 4779 12 (.node 786431 4779 12 (.node 610663 313 8 (.node 524221 4779 12 (.node 404113 81 6 (.node 391711 6657 12 (.node 372871 6486 12 .empty .empty) (.node 393143 5 2 .empty .empty)) (.node 451103 5 2 (.node 451091 5 2 .empty .empty) (.node 504991 4779 12 .empty .empty))) (.node 563663 321 8 (.node 548893 21 4 (.node 528383 299 8 .empty .empty) (.node 553207 4916 12 .empty .empty)) (.node 571903 299 8 (.node 566911 5121 12 .empty .empty) .empty))) (.node 744727 77 6 (.node 670321 75 6 (.node 632783 21 4 (.node 626617 107 6 .empty .empty) (.node 652621 5121 12 .empty .empty)) (.node 720763 5 2 (.node 699007 6486 12 .empty .empty) (.node 731711 342 8 .empty .empty))) (.node 780287 6145 12 (.node 757487 6 2 (.node 745741 299 8 .empty .empty) (.node 770047 6827 12 .empty .empty)) (.node 783487 107 6 (.node 783421 321 8 .empty .empty) .empty)))) (.node 1008607 299 8 (.node 906943 75 6 (.node 833023 5121 12 (.node 807973 321 8 (.node 803497 4779 12 .empty .empty) (.node 819493 77 6 .empty .empty)) (.node 851863 21 4 (.node 850351 102 6 .empty .empty) (.node 853387 5 2 .empty .empty))) (.node 975607 21 4 (.node 909247 417 8 (.node 907223 321 8 .empty .empty) (.node 971743 5 2 .empty .empty)) (.node 999121 19 4 (.node 994183 75 6 .empty .empty) .empty))) (.node 1127311 5121 12 (.node 1049527 5 2 (.node 1048447 109227 16 (.node 1012663 4893 12 .empty .empty) (.node 1048573 78280 16 .empty .empty)) (.node 1106431 19 4 (.node 1056751 5 2 .empty .empty) (.node 1127263 313 8 .empty .empty))) (.node 1221503 5 2 (.node 1202743 4779 12 (.node 1132447 306 8 .empty .empty) (.node 1209631 76459 16 .empty .empty)) (.node 1237441 105 6 (.node 1236727 6827 12 .empty .empty) .empty))))) (.node 2324353 321 8 (.node 1703623 81 6 (.node 1572607 427 8 (.node 1460167 75 6 (.node 1265657 5291 12 (.node 1263607 5121 12 .empty .empty) (.node 1305511 21 4 .empty .empty)) (.node 1566847 406 8 (.node 1501183 75 6 .empty .empty) (.node 1568767 4779 12 .empty .empty))) (.node 1685503 5121 12 (.node 1674271 299 8 (.node 1606783 299 8 .empty .empty) (.node 1674367 417 8 .empty .empty)) (.node 1700563 4916 12 (.node 1696951 81 6 .empty .empty) .empty))) (.node 2019967 6827 12 (.node 1756483 21 4 (.node 1723807 306 8 (.node 1714477 75 6 .empty .empty) (.node 1738111 19 4 .empty .empty)) (.node 1816543 313 8 (.node 1777807 107 6 .empty .empty) (.node 1818463 5 2 .empty .empty))) (.node 2125471 102 6 (.node 2096893 81921 16 (.node 2025103 5121 12 .empty .empty) (.node 2115583 5 2 .empty .empty)) (.node 2289247 107 6 (.node 2212831 19 4 .empty .empty) .empty)))) (.node 3121087 19 4 (.node 2797273 299 8 (.node 2473453 81 6 (.node 2419057 306 8 (.node 2373247 6657 12 .empty .empty) (.node 2443183 5121 12 .empty .empty)) (.node 2607167 19 4 (.node 2549221 75 6 .empty .empty) (.node 2795521 103766 16 .empty .empty))) (.node 3014623 5 2 (.node 2926823 385 8 (.node 2926271 19 4 .empty .empty) (.node 2926843 5121 12 .empty .empty)) (.node 3079627 81 6 (.node 3029693 19 4 .empty .empty) .empty))) (.node 3440587 5 2 (.node 3348481 299 8 (.node 3145721 76459 16 (.node 3145327 299 8 .empty .empty) (.node 3305047 75 6 .empty .empty)) (.node 3405823 5 2 (.node 3401213 5 2 .empty .empty) .empty)) (.node 3901951 4779 12 (.node 3555247 75 6 (.node 3476191 5 2 .empty .empty) (.node 3636991 75 6 .empty .empty)) (.node 4194271 76459 16 (.node 3902167 427 8 .empty .empty) .empty))))))) (.node 18588733 313 8 (.node 9018487 105 6 (.node 6241541 6 2 (.node 5011927 5 2 (.node 4647631 406 8 (.node 4499863 77 6 (.node 4227071 19 4 (.node 4226297 4916 12 .empty .empty) (.node 4424767 75 6 .empty .empty)) (.node 4534951 103766 16 (.node 4534471 76459 16 .empty .empty) (.node 4579327 19 4 .empty .empty))) (.node 4811647 1310721 20 (.node 4746493 75 6 (.node 4685311 5 2 .empty .empty) (.node 4811263 4779 12 .empty .empty)) (.node 4886663 321 8 (.node 4826071 19 4 .empty .empty) .empty))) (.node 5840671 299 8 (.node 5242903 5121 12 (.node 5062271 6 2 (.node 5023103 85 6 .empty .empty) (.node 5062591 299 8 .empty .empty)) (.node 5591041 4779 12 (.node 5342431 321 8 .empty .empty) (.node 5593813 5 2 .empty .empty))) (.node 6059891 5 2 (.node 5853647 77 6 (.node 5853103 19 4 .empty .empty) (.node 5978143 77 6 .empty .empty)) (.node 6237151 6 2 (.node 6152191 81 6 .empty .empty) .empty)))) (.node 6971317 107 6 (.node 6514687 77 6 (.node 6291407 321 8 (.node 6290287 107 6 (.node 6267367 6486 12 .empty .empty) (.node 6290681 337 8 .empty .empty)) (.node 6513151 5 2 (.node 6291437 4779 12 .empty .empty) (.node 6514303 79 6 .empty .empty))) (.node 6802427 6 2 (.node 6697087 4893 12 (.node 6647623 81 6 .empty .empty) (.node 6749383 313 8 .empty .empty)) (.node 6915823 75 6 (.node 6841951 5 2 .empty .empty) .empty))) (.node 8068831 75 6 (.node 7273087 6486 12 (.node 7217471 5 2 (.node 7210297 5 2 .empty .empty) (.node 7255477 321 8 .empty .empty)) (.node 7773823 5 2 (.node 7699423 5 2 .empty .empty) (.node 7795327 321 8 .empty .empty))) (.node 8454143 83 6 (.node 8386571 6 2 (.node 8096383 321 8 .empty .empty) (.node 8421463 5 2 .empty .empty)) (.node 9018367 4779 12 (.node 8999383 5 2 .empty .empty) .empty))))) (.node 12072097 5 2 (.node 9773383 5 2 (.node 9676321 4779 12 (.node 9601453 5 2 (.node 9492991 4779 12 (.node 9059551 81 6 .empty .empty) (.node 9566503 19 4 .empty .empty)) (.node 9623161 106497 16 (.node 9621943 313 8 .empty .empty) (.node 9623167 107 6 .empty .empty))) (.node 9757567 81 6 (.node 9685063 5 2 (.node 9677047 76459 16 .empty .empty) (.node 9697703 6 2 .empty .empty)) (.node 9773303 97 6 (.node 9770623 321 8 .empty .empty) .empty))) (.node 11184127 103766 16 (.node 10102783 5121 12 (.node 10046143 5 2 (.node 9773641 321 8 .empty .empty) (.node 10046207 5462 12 .empty .empty)) (.node 10196887 27 4 (.node 10124287 427 8 .empty .empty) (.node 10444957 81 6 .empty .empty))) (.node 12023653 19 4 (.node 11707231 81 6 (.node 11705807 21 4 .empty .empty) (.node 11930887 5 2 .empty .empty)) (.node 12058531 321 8 (.node 12050431 6486 12 .empty .empty) .empty)))) (.node 14433791 6 2 (.node 13393927 299 8 (.node 12535807 4779 12 (.node 12474367 26 4 (.node 12118087 5 2 .empty .empty) (.node 12484543 80100 16 .empty .empty)) (.node 12855967 19 4 (.node 12581357 6145 12 .empty .empty) (.node 13028863 81921 16 .empty .empty))) (.node 13631383 81 6 (.node 13520383 313 8 (.node 13394431 76459 16 .empty .empty) (.node 13605883 5 2 .empty .empty)) (.node 13794061 19 4 (.node 13631461 5 2 .empty .empty) .empty))) (.node 16907767 299 8 (.node 16158367 299 8 (.node 16137727 5 2 (.node 15548311 5 2 .empty .empty) (.node 16156807 417 8 .empty .empty)) (.node 16777183 80100 16 (.node 16773131 19 4 .empty .empty) .empty)) (.node 18036581 5462 12 (.node 17897783 5 2 (.node 17137663 4779 12 .empty .empty) (.node 17897807 5 2 .empty .empty)) (.node 18137887 81921 16 (.node 18040831 21 4 .empty .empty) .empty)))))) (.node 40501247 21 4 (.node 29092351 19 4 (.node 24948607 6657 12 (.node 20393773 5121 12 (.node 19540351 5 2 (.node 19396213 4893 12 (.node 18735103 19 4 .empty .empty) (.node 19515007 81 6 .empty .empty)) (.node 19546507 19 4 (.node 19541503 5 2 .empty .empty) (.node 20250367 4916 12 .empty .empty))) (.node 23863711 299 8 (.node 22368223 321 8 (.node 20859637 1223339 20 .empty .empty) (.node 22368253 4779 12 .empty .empty)) (.node 24100861 4779 12 (.node 24097921 102 6 .empty .empty) .empty))) (.node 26968063 321 8 (.node 25100287 6827 12 (.node 24966167 21 4 (.node 24952831 299 8 .empty .empty) (.node 25069567 5 2 .empty .empty)) (.node 25161727 105 6 (.node 25160671 321 8 .empty .empty) (.node 25162751 5 2 .empty .empty))) (.node 27809791 102 6 (.node 27591793 19 4 (.node 27257983 5 2 .empty .empty) (.node 27592273 21 4 .empty .empty)) (.node 29064703 5 2 (.node 28869881 6 2 .empty .empty) .empty)))) (.node 33816571 299 8 (.node 33546251 22 4 (.node 31457417 22 4 (.node 31215487 77 6 (.node 29097983 97 6 .empty .empty) (.node 31219711 19 4 .empty .empty)) (.node 33288223 5121 12 (.node 32319487 299 8 .empty .empty) (.node 33292033 80100 16 .empty .empty))) (.node 33728503 5 2 (.node 33554167 81921 16 (.node 33548287 106497 16 .empty .empty) (.node 33722383 299 8 .empty .empty)) (.node 33816511 75 6 (.node 33810431 342 8 .empty .empty) .empty))) (.node 38488063 81 6 (.node 37425181 417 8 (.node 36074431 19 4 (.node 34271143 5 2 .empty .empty) (.node 36077567 385 8 .empty .empty)) (.node 37480447 19 4 (.node 37464331 321 8 .empty .empty) (.node 38273023 4893 12 .empty .empty))) (.node 39093211 26 4 (.node 38708191 299 8 (.node 38508241 19 4 .empty .empty) (.node 38790643 81 6 .empty .empty)) (.node 40500223 21 4 (.node 39093311 19 4 .empty .empty) .empty))))) (.node 58185727 5 2 (.node 50200573 5121 12 (.node 48234127 5 2 (.node 45083263 78280 16 (.node 41780863 21 4 (.node 41714303 385 8 .empty .empty) (.node 44736511 19 4 .empty .empty)) (.node 46828927 27 4 (.node 45088423 19 4 .empty .empty) (.node 48228331 81 6 .empty .empty))) (.node 49938431 19 4 (.node 49209343 321 8 (.node 49136161 5 2 .empty .empty) (.node 49217527 417 8 .empty .empty)) (.node 50200543 299 8 (.node 50138623 77 6 .empty .empty) .empty))) (.node 54302431 26 4 (.node 50331647 77 6 (.node 50325503 21 4 (.node 50323423 21 4 .empty .empty) (.node 50331251 5 2 .empty .empty)) (.node 53995063 299 8 (.node 53579521 81 6 .empty .empty) (.node 54001663 5121 12 .empty .empty))) (.node 57735163 19 4 (.node 54422527 21 4 (.node 54421903 5 2 .empty .empty) (.node 55161823 19 4 .empty .empty)) (.node 58057367 342 8 (.node 58039633 81 6 .empty .empty) .empty)))) (.node 67620863 5 2 (.node 64638943 321 8 (.node 62185471 19 4 (.node 58195967 5 2 (.node 58191871 102 6 .empty .empty) (.node 61948063 21 4 .empty .empty)) (.node 62439127 427 8 (.node 62430847 75 6 .empty .empty) (.node 64627231 299 8 .empty .empty))) (.node 67092491 22 4 (.node 66113041 75 6 (.node 64815103 75 6 .empty .empty) (.node 66572383 5121 12 .empty .empty)) (.node 67125767 21 4 (.node 67108351 76459 16 .empty .empty) .empty))) (.node 72564391 299 8 (.node 70258303 5 2 (.node 67632127 19 4 (.node 67631071 4779 12 .empty .empty) (.node 68538103 313 8 .empty .empty)) (.node 72555877 27 4 (.node 72147967 321 8 .empty .empty) .empty)) (.node 76938571 321 8 (.node 74960383 77 6 (.node 73203583 299 8 .empty .empty) (.node 76545463 5 2 .empty .empty)) (.node 77416447 7 2 (.node 76985287 5121 12 .empty .empty) .empty)))))))) (.node 1744817023 19 4 (.node 310339423 76459 16 (.node 153972703 21 4 (.node 108829387 105 6 (.node 93649663 77 6 (.node 80822263 4916 12 (.node 78189127 27 4 (.node 78061567 75 6 (.node 77621503 75 6 .empty .empty) (.node 78161407 107 6 .empty .empty)) (.node 80785423 75 6 (.node 78190591 299 8 .empty .empty) (.node 80790727 306 8 .empty .empty))) (.node 89501023 19 4 (.node 89146501 26 4 (.node 83428607 331 8 .empty .empty) (.node 89456767 7 2 .empty .empty)) (.node 92915231 22 4 (.node 90166183 306 8 .empty .empty) .empty))) (.node 100663097 5121 12 (.node 100382767 75 6 (.node 96456847 5 2 (.node 96195103 299 8 .empty .empty) (.node 100277887 5 2 .empty .empty)) (.node 100650623 331 8 (.node 100646911 299 8 .empty .empty) (.node 100650911 5 2 .empty .empty))) (.node 105239551 5 2 (.node 104228863 19 4 (.node 103423381 75 6 .empty .empty) (.node 104248831 5 2 .empty .empty)) (.node 108163063 77 6 (.node 108003121 299 8 .empty .empty) .empty)))) (.node 125837947 75 6 (.node 116377061 21 4 (.node 109051903 75 6 (.node 108844543 19 4 (.node 108838831 6 2 .empty .empty) (.node 108844927 321 8 .empty .empty)) (.node 113778883 5 2 (.node 110098063 21 4 .empty .empty) (.node 114131053 21 4 .empty .empty))) (.node 122228863 313 8 (.node 116391047 5 2 (.node 116377277 5 2 .empty .empty) (.node 116391713 79 6 .empty .empty)) (.node 124869343 4893 12 (.node 124381183 4779 12 .empty .empty) .empty))) (.node 144325183 19 4 (.node 141592543 5 2 (.node 135133183 321 8 (.node 129620863 313 8 .empty .empty) (.node 136030207 107 6 .empty .empty)) (.node 144286783 5 2 (.node 143182847 6 2 .empty .empty) (.node 144293887 21 4 .empty .empty))) (.node 153064063 21 4 (.node 149857327 77 6 (.node 145092097 321 8 .empty .empty) (.node 151895047 321 8 .empty .empty)) (.node 153970591 4779 12 (.node 153951103 5 2 .empty .empty) .empty))))) (.node 217677631 81 6 (.node 200548351 75 6 (.node 165554723 7 2 (.node 158159383 5 2 (.node 155170303 4779 12 (.node 154821151 75 6 .empty .empty) (.node 156373247 5 2 .empty .empty)) (.node 161521783 5 2 (.node 160479223 5 2 .empty .empty) (.node 162004223 22 4 .empty .empty))) (.node 192389473 5 2 (.node 167775463 75 6 (.node 167119327 5 2 .empty .empty) (.node 186901471 19 4 .empty .empty)) (.node 199753471 75 6 (.node 197096191 75 6 .empty .empty) .empty))) (.node 205668223 19 4 (.node 201301823 19 4 (.node 200800771 75 6 (.node 200555743 299 8 .empty .empty) (.node 201300863 21 4 .empty .empty)) (.node 201326143 79 6 (.node 201325001 337 8 .empty .empty) (.node 201326591 83 6 .empty .empty))) (.node 208497151 19 4 (.node 205709311 4779 12 (.node 205695487 5 2 .empty .empty) (.node 206871967 102 6 .empty .empty)) (.node 214318087 5 2 (.node 214306783 4893 12 .empty .empty) .empty)))) (.node 283185151 19 4 (.node 248735743 77 6 (.node 230729503 5 2 (.node 219429697 5 2 (.node 219149407 406 8 .empty .empty) (.node 223085311 5 2 .empty .empty)) (.node 232175263 5 2 (.node 230939647 77 6 .empty .empty) (.node 232783871 87382 16 .empty .empty))) (.node 257060191 81 6 (.node 249724927 5 2 (.node 249679201 19 4 .empty .empty) (.node 249755647 427 8 .empty .empty)) (.node 270477223 6 2 (.node 259213183 21 4 .empty .empty) .empty))) (.node 293023231 21 4 (.node 290236927 19 4 (.node 288587743 19 4 (.node 288579583 21 4 .empty .empty) (.node 290223511 75 6 .empty .empty)) (.node 290258431 299 8 (.node 290257567 5 2 .empty .empty) .empty)) (.node 307246273 19 4 (.node 306151423 4916 12 (.node 303792127 7 2 .empty .empty) (.node 306182143 321 8 .empty .empty)) (.node 309615937 75 6 (.node 307945471 4779 12 .empty .empty) .empty)))))) (.node 749262847 77 6 (.node 428638207 5 2 (.node 374587327 21 4 (.node 323984383 5 2 (.node 312726367 107 6 (.node 310506271 7 2 (.node 310377607 321 8 .empty .empty) (.node 312670207 6657 12 .empty .empty)) (.node 323485663 77 6 (.node 321446143 5 2 .empty .empty) (.node 323968783 21 4 .empty .empty))) (.node 356630047 5 2 (.node 332946247 5 2 (.node 324009571 21 4 .empty .empty) (.node 335567863 321 8 .empty .empty)) (.node 358050943 5 2 (.node 357826687 4779 12 .empty .empty) .empty))) (.node 402651967 77 6 (.node 384826657 299 8 (.node 384303103 4916 12 (.node 381820927 5121 12 .empty .empty) (.node 384778213 5 2 .empty .empty)) (.node 400504843 5 2 (.node 387789823 21 4 .empty .empty) (.node 402650111 75 6 .empty .empty))) (.node 416112583 79 6 (.node 402652391 5 2 (.node 402652031 86 6 .empty .empty) (.node 413796223 6 2 .empty .empty)) (.node 420117541 21 4 (.node 416940031 75 6 .empty .empty) .empty)))) (.node 577241087 5 2 (.node 503351791 5 2 (.node 464412163 5 2 (.node 440419327 27 4 (.node 435344383 21 4 .empty .empty) (.node 441479263 5 2 .empty .empty)) (.node 465534847 5 2 (.node 465534463 19 4 .empty .empty) (.node 465567743 313 8 .empty .empty))) (.node 536866807 81921 16 (.node 518488063 21 4 (.node 517111807 417 8 .empty .empty) (.node 532610821 19 4 .empty .empty)) (.node 572731387 19 4 (.node 541048567 81921 16 .empty .empty) .empty))) (.node 647954431 75 6 (.node 615809023 5 2 (.node 607551103 75 6 (.node 585628663 5 2 .empty .empty) (.node 607551487 77 6 .empty .empty)) (.node 620677663 77 6 (.node 616131871 6657 12 .empty .empty) (.node 633204223 5 2 .empty .empty))) (.node 721329463 79 6 (.node 713260087 81 6 (.node 648011647 5 2 .empty .empty) (.node 715653247 27 4 .empty .empty)) (.node 721418911 5 2 (.node 721414783 5 2 .empty .empty) .empty))))) (.node 1073733343 313 8 (.node 864026623 19 4 (.node 805175263 5 2 (.node 771227551 5 2 (.node 765202303 19 4 (.node 763576831 5121 12 .empty .empty) (.node 769495303 21 4 .empty .empty)) (.node 798913057 5 2 (.node 788529151 75 6 .empty .empty) (.node 802193407 107 6 .empty .empty))) (.node 805306367 77 6 (.node 805206847 5 2 (.node 805203967 81 6 .empty .empty) (.node 805300211 4916 12 .empty .empty)) (.node 864024151 21 4 (.node 833988607 306 8 .empty .empty) .empty))) (.node 931135487 81 6 (.node 889837567 107 6 (.node 882819967 103766 16 (.node 877887487 27 4 .empty .empty) (.node 885219583 75 6 .empty .empty)) (.node 910237183 75 6 (.node 889905151 19 4 .empty .empty) (.node 928992971 75 6 .empty .empty))) (.node 1025956573 81921 16 (.node 998954623 313 8 (.node 991067647 6827 12 .empty .empty) (.node 998955007 19 4 .empty .empty)) (.node 1073473087 75 6 (.node 1036842241 299 8 .empty .empty) .empty)))) (.node 1527277567 75 6 (.node 1231764991 5121 12 (.node 1199366143 19 4 (.node 1154613247 5 2 (.node 1154480707 21 4 .empty .empty) (.node 1198895713 5 2 .empty .empty)) (.node 1231764607 417 8 (.node 1224512503 5 2 .empty .empty) (.node 1231764727 5 2 .empty .empty))) (.node 1296038287 7 2 (.node 1292566783 19 4 (.node 1238557183 81 6 .empty .empty) (.node 1296032767 406 8 .empty .empty)) (.node 1442576383 81 6 (.node 1431308287 26 4 .empty .empty) .empty))) (.node 1577046271 417 8 (.node 1542267007 77 6 (.node 1538896663 75 6 (.node 1527283711 27 4 .empty .empty) (.node 1539121663 5 2 .empty .empty)) (.node 1551082927 19 4 (.node 1542443527 107 6 .empty .empty) .empty)) (.node 1610409967 107 6 (.node 1610283007 77 6 (.node 1604445943 75 6 .empty .empty) (.node 1610407423 5 2 .empty .empty)) (.node 1741963297 5 2 (.node 1714454527 5 2 .empty .empty) .empty))))))) (.node 12851346943 21 4 (.node 4327814431 19 4 (.node 3084522247 21 4 (.node 2395211647 107 6 (.node 2308485911 21 4 (.node 2147205121 19 4 (.node 2068071391 299 8 (.node 1761569023 5 2 .empty .empty) (.node 2130434143 19 4 .empty .empty)) (.node 2163867583 21 4 (.node 2147477503 299 8 .empty .empty) (.node 2265478273 321 8 .empty .empty))) (.node 2322071551 19 4 (.node 2318832127 6 2 (.node 2308767743 5 2 .empty .empty) (.node 2321649151 102 6 .empty .empty)) (.node 2372894197 7 2 (.node 2344326373 77 6 .empty .empty) .empty))) (.node 2610429847 77 6 (.node 2462034271 21 4 (.node 2449165183 19 4 (.node 2430205927 321 8 .empty .empty) (.node 2449454263 5 2 .empty .empty)) (.node 2501971903 5 2 (.node 2477324287 77 6 .empty .empty) (.node 2591817727 81 6 .empty .empty))) (.node 2885156863 4893 12 (.node 2862613471 21 4 (.node 2669551393 21 4 .empty .empty) (.node 2863132543 75 6 .empty .empty)) (.node 3078240391 19 4 (.node 3060809473 81 6 .empty .empty) .empty)))) (.node 3489021847 27 4 (.node 3220676611 105 6 (.node 3154092541 19 4 (.node 3086983363 19 4 (.node 3086613247 306 8 .empty .empty) (.node 3086984191 75 6 .empty .empty)) (.node 3209166847 26 4 (.node 3195474367 77 6 .empty .empty) (.node 3220308031 5 2 .empty .empty))) (.node 3360940327 27 4 (.node 3291283447 77 6 (.node 3221200127 5 2 .empty .empty) (.node 3310413823 5 2 .empty .empty)) (.node 3446046847 81 6 (.node 3428908927 102 6 .empty .empty) .empty))) (.node 4261412863 321 8 (.node 3569314303 81921 16 (.node 3510875167 77 6 (.node 3489633463 5 2 .empty .empty) (.node 3531749503 5 2 .empty .empty)) (.node 3995336671 19 4 (.node 3724065977 5 2 .empty .empty) (.node 4104225217 5 2 .empty .empty))) (.node 4294443007 306 8 (.node 4294148101 102 6 (.node 4293924223 4893 12 .empty .empty) (.node 4294436863 5 2 .empty .empty)) (.node 4310687713 19 4 (.node 4295811313 5 2 .empty .empty) .empty))))) (.node 6174015487 299 8 (.node 4929054847 5 2 (.node 4795434367 81 6 (.node 4643298271 75 6 (.node 4387241983 5121 12 (.node 4328456191 21 4 .empty .empty) (.node 4617922831 19 4 .empty .empty)) (.node 4644143017 5 2 (.node 4643299327 4916 12 .empty .empty) (.node 4711935103 5 2 .empty .empty))) (.node 4898422783 21 4 (.node 4860411901 75 6 (.node 4797497311 417 8 .empty .empty) (.node 4898049901 27 4 .empty .empty)) (.node 4927059967 19 4 (.node 4926439423 6 2 .empty .empty) .empty))) (.node 5175770623 5 2 (.node 4965421303 299 8 (.node 4964845147 5 2 (.node 4954652671 81 6 .empty .empty) (.node 4965146623 5 2 .empty .empty)) (.node 4968100351 5 2 (.node 4966041727 427 8 .empty .empty) (.node 5091590143 5 2 .empty .empty))) (.node 5994134527 105 6 (.node 5348082661 19 4 (.node 5183634943 5 2 .empty .empty) (.node 5725227007 102 6 .empty .empty)) (.node 6173968291 5 2 (.node 6157226527 75 6 .empty .empty) .empty)))) (.node 9235857151 7 2 (.node 7062506161 5 2 (.node 6619902943 5 2 (.node 6425673343 5 2 (.node 6308225023 19 4 .empty .empty) (.node 6582566911 19 4 .empty .empty)) (.node 6911688703 81 6 (.node 6857818111 299 8 .empty .empty) (.node 6950711167 21 4 .empty .empty))) (.node 8634411007 27 4 (.node 8588877823 321 8 (.node 7281897463 81 6 .empty .empty) (.node 8621391871 4779 12 .empty .empty)) (.node 9062100247 19 4 (.node 9061924831 7 2 .empty .empty) .empty))) (.node 12296180551 299 8 (.node 11540610727 5 2 (.node 11450451967 417 8 (.node 9797894143 5 2 .empty .empty) (.node 11450458111 4779 12 .empty .empty)) (.node 12218269663 321 8 (.node 11542636543 5 2 .empty .empty) .empty)) (.node 12423807103 5 2 (.node 12314476543 75 6 (.node 12314441311 5 2 .empty .empty) (.node 12347899903 5 2 .empty .empty)) (.node 12851216383 81 6 (.node 12784238591 19 4 .empty .empty) .empty)))))) (.node 77766541183 5 2 (.node 31839747991 5 2 (.node 19817107327 5 2 (.node 13956919807 19 4 (.node 13343817727 21 4 (.node 12883259383 21 4 (.node 12882804607 75 6 .empty .empty) (.node 13341374401 5 2 .empty .empty)) (.node 13824386431 5 2 (.node 13823351041 19 4 .empty .empty) (.node 13824425983 5 2 .empty .empty))) (.node 16547569663 21 4 (.node 14898167743 19 4 (.node 13958643583 6 2 .empty .empty) (.node 16415272903 321 8 .empty .empty)) (.node 19592200063 81 6 (.node 18473427457 107 6 .empty .empty) .empty))) (.node 25702694911 5 2 (.node 24628758577 81 6 (.node 19872401407 5 2 (.node 19861798783 5 2 .empty .empty) (.node 23082543103 5 2 .empty .empty)) (.node 25232740327 77 6 (.node 24679237663 19 4 .empty .empty) (.node 25671135103 19 4 .empty .empty))) (.node 27648641023 6 2 (.node 25769752831 19 4 (.node 25769601023 5 2 .empty .empty) (.node 27431268223 21 4 .empty .empty)) (.node 28146796543 5 2 (.node 27859789823 385 8 .empty .empty) .empty)))) (.node 45801807871 5 2 (.node 39182374423 5 2 (.node 36247652383 313 8 (.node 33089142271 21 4 (.node 31968833023 81 6 .empty .empty) (.node 34621620223 5 2 .empty .empty)) (.node 37153079167 321 8 (.node 36943428607 5 2 .empty .empty) (.node 38883294847 81 6 .empty .empty))) (.node 39723444223 5 2 (.node 39417020287 26 4 (.node 39417012223 5 2 .empty .empty) (.node 39432445951 321 8 .empty .empty)) (.node 39967522687 21 4 (.node 39723446143 75 6 .empty .empty) .empty))) (.node 53375270911 19 4 (.node 51395453023 299 8 (.node 50465480671 5121 12 (.node 46162509823 81 6 .empty .empty) (.node 50465865727 5 2 .empty .empty)) (.node 51539607551 299 8 (.node 51539213567 81 6 .empty .empty) .empty)) (.node 68718952447 4779 12 (.node 55824349183 21 4 (.node 55286443543 313 8 .empty .empty) (.node 59592595423 19 4 .empty .empty)) (.node 76759956991 21 4 (.node 68719345663 81 6 .empty .empty) .empty))))) (.node 315255732223 5 2 (.node 157665918847 77 6 (.node 103062437887 5 2 (.node 92341796863 19 4 (.node 79274369023 6 2 (.node 78650589727 21 4 .empty .empty) (.node 79274377087 27 4 .empty .empty)) (.node 100931600383 5 2 (.node 98507423743 321 8 .empty .empty) (.node 102680755711 75 6 .empty .empty))) (.node 137437872127 321 8 (.node 137421651967 21 4 (.node 137412739231 102 6 .empty .empty) (.node 137422045183 5121 12 .empty .empty)) (.node 148585545727 27 4 (.node 147760873471 5 2 .empty .empty) .empty))) (.node 206132953087 5 2 (.node 195491790847 21 4 (.node 158529504967 26 4 (.node 157729755103 19 4 .empty .empty) (.node 183207262207 5 2 .empty .empty)) (.node 205367803903 75 6 (.node 197031248383 5 2 .empty .empty) (.node 205621428223 5 2 .empty .empty))) (.node 274877120383 5 2 (.node 274842779647 19 4 (.node 274827567103 5 2 .empty .empty) (.node 274842779713 6 2 .empty .empty)) (.node 295521738751 5 2 (.node 276301151743 75 6 .empty .empty) .empty)))) (.node 1280697171967 26 4 (.node 635655159511 5 2 (.node 390984630271 5 2 (.node 369300078463 313 8 (.node 315336163327 107 6 .empty .empty) (.node 383624673727 27 4 .empty .empty)) (.node 549751611391 19 4 (.node 549686607871 75 6 .empty .empty) (.node 614079655807 75 6 .empty .empty))) (.node 911262875647 75 6 (.node 807452803063 79 6 (.node 781967163391 5 2 .empty .empty) (.node 824531877823 5 2 .empty .empty)) (.node 1099376361463 5 2 (.node 953412763777 21 4 .empty .empty) .empty))) (.node 3573412757503 5 2 (.node 2364629256823 321 8 (.node 2117831362687 75 6 (.node 1576059080191 5 2 .empty .empty) (.node 2199006445567 107 6 .empty .empty)) (.node 3158550781951 19 4 (.node 2400448937983 5 2 .empty .empty) .empty)) (.node 10090618806271 6 2 (.node 5045367941377 7 2 (.node 4398012882943 5 2 .empty .empty) (.node 8796067856383 77 6 .empty .empty)) (.node 70368542818303 5 2 (.node 35184094183423 5 2 .empty .empty) .empty)))))))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem valid : Valid (PrimeChainEnvelope.cost 6 2) table :=
  checked (by decide +kernel)

def Affordable (q : ℕ) (fee : ℚ) : Prop :=
  accepts q fee table = true ∨ PrimeChainEnvelope.cost 6 2 q ≤ fee

instance (q : ℕ) (fee : ℚ) : Decidable (Affordable q fee) := by
  unfold Affordable
  infer_instance

theorem certified {q : ℕ} {fee : ℚ} (h : Affordable q fee) :
    PrimeChainEnvelope.cost 6 2 q ≤ fee :=
  h.elim (sound valid) id

end Residual23Prices

namespace Residual23RowCheckBounded

def WindowLocal (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State) : Prop :=
  let K := 3^(c+1)*(∏ f∈X, f)
  let rows := choices X ((max (z-1) H+1)/2)
  (∀ f∈X, 0<f) ∧ 2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q := 2^k.val-1
    q<z ∨ q∈({31,61}:Finset ℕ) ∨ Composite ds q) ∧
  (∀ j : Fin (c+2), 1≤j.val → ∀ U∈rows, let q:=ordinary 1 j U
    min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite ds q) ∧
  (∀ j : Fin (c+1), ∀ U∈rows, j.val≠0 ∨ U.Nonempty → ordinary 1 j U ≤ H →
    let v := rowBase j U
    let fee := (j.val:ℚ)*rate+∑f∈U,cost f
    let hi := priceCut H fee
    0<v ∧ (ordinary 1 j U ≤ hi →
      InWindow z hi v (fun k =>
        let q := 2^k*v-1
        z≤q → q≤hi →
          Composite ds q ∨ Residual23Prices.Affordable q fee ∨ 2/((q:ℚ)-1)≤fee))) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
    ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ j : Fin (c+1), ∀ U∈rows, ordinary 1 j U < z →
    let v := rowBase j U
    0<v ∧
      InWindow (b+1) (z-1) v (fun k =>
        let y := 2^k*v-1
        b<y → y<z → y∉({31,61}:Finset ℕ) →
          Composite ds y ∨ (y,c-j.val,D*2^k,insert y (X \ U)) ∈ kids)

set_option synthInstance.maxSize 4096 in
instance (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State) :
    Decidable (WindowLocal ds b c D X z H e cost rate kids) := by
  dsimp only [WindowLocal]
  infer_instance

private theorem first_le {k : ℕ} (hk : 1≤k) (j : ℕ) (U : Finset ℕ) :
    ordinary 1 j U ≤ ordinary k j U := by
  unfold ordinary
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0<2) hk))) 1

theorem sufficient {ds : List ℕ} {b c D z H e : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} {kids : List State}
    (h : WindowLocal ds b c D X z H e cost rate kids) :
    Local ds b c D X z H e cost rate kids := by
  obtain ⟨posX,he,hH,hr,hbase,hprice,hm,hd,hfee,hgap,hkid⟩ := h
  refine ⟨he,hH,hr,hbase,hprice,hm,?_,?_,hgap,?_⟩
  · intro j U hU
    dsimp only
    intro hj lo hi congr
    exact hd j hj U (covered posX hU (product_le (by decide : 1≤1) hi)) lo hi congr
  · intro k j U hU
    dsimp only
    intro hk hz hh use
    let fee := (j.val:ℚ)*rate+∑f∈U,cost f
    by_cases within : ordinary k j U ≤ priceCut H fee
    · obtain ⟨pos,ok⟩ := hfee j U (covered posX hU (product_le hk (hh.trans (le_max_right _ _)))) use ((first_le hk j U).trans hh)
      have row := ok ((first_le hk j U).trans within)
      rw [ordinary_eq] at hz within ⊢
      rcases (checked pos hk hz within row) hz within with composite | price | plain
      · exact Or.inr (Or.inl composite)
      · exact Or.inr (Or.inr (Residual23Prices.certified price))
      · exact Or.inl plain
    · exact Or.inl (above_price hh (Nat.lt_of_not_ge within))
  · intro k j U hU
    dsimp only
    intro hk hb hz ordinaryLeaf
    have withinZ : ordinary k j U ≤ z-1 := by omega
    obtain ⟨pos,row⟩ := hkid j U (covered posX hU (product_le hk (withinZ.trans (le_max_left _ _)))) (lt_of_le_of_lt (first_le hk j U) hz)
    rw [ordinary_eq] at hb hz ordinaryLeaf ⊢
    have low : b+1 ≤ 2^k.val*rowBase j U-1 := by omega
    have high : 2^k.val*rowBase j U-1 ≤ z-1 := by omega
    exact ((checked pos hk low high row) hb hz ordinaryLeaf).elim Or.inr Or.inl

end Residual23RowCheckBounded


/-! Data carried by a finite descent certificate. Each branch records its
dyadic exponent, ternary valuation and subset of endpoints. All child states
and prices are reconstructed from those data. -/
open Finset
open TwentyThreeCertificate
open Residual23RowCheckBounded

namespace Residual23Trace

abbrev Key := ℕ × State

inductive Trace where
  | boundary
  | full
  | node (z factor exp mesh mask divisorIndex : ℕ) (amounts : List ℕ)
      (branches : List (ℕ × ℕ × ℕ × Trace))

/-- Bit i selects the ith endpoint of the increasing list. -/
def subsetByMask : List ℕ → ℕ → Finset ℕ
  | [], _ => ∅
  | q::xs, mask => if mask%2=1 then insert q (subsetByMask xs (mask/2))
                    else subsetByMask xs (mask/2)

def child (s : State) (r : ℕ × ℕ × ℕ × Trace) : State :=
  let (_,c,D,X) := s
  let (k,j,mask,_) := r
  let U := subsetByMask (ResidualEndpointOrder.ascending X) mask
  let q := ordinary k j U
  (q,c-j,D*2^k,insert q (X \ U))

/-- A missing price takes the common tail price. A selected price is the
specified integral multiple of one dyadic subdivision of the spendable gap. -/
def amountsByMask : List ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | q::xs, mask, amounts =>
    if mask%2=1 then (q,amounts.headD 0)::amountsByMask xs (mask/2) amounts.tail
    else amountsByMask xs (mask/2) amounts

def lookup (unit scale : ℚ) (q : ℕ) : List (ℕ × ℕ) → ℚ
  | [] => unit
  | (f,n)::xs => if q=f then n*scale else lookup unit scale q xs

structure Parameters where
  z : ℕ
  H : ℕ
  exp : ℕ
  divisors : List ℕ
  price : ℕ → ℚ

structure DivisorTable where
  common : List ℕ
  extra : Array (List ℕ)

def parameters (table : DivisorTable) (s : State)
    (z factor exp mesh mask divisorIndex : ℕ) (amounts : List ℕ) : Parameters :=
  let (b,c,D,X) := s
  let K := 3^(c+1)*(∏ f∈X, f)
  let raw : ℚ := 1-((D:ℚ)/K)/2-1/(2:ℚ)^100
  let H := max b (max 2 ⌈((factor*(c+X.card+2):ℕ):ℚ)/raw⌉₊)
  let cap := raw - (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) - 8/(3*((2:ℚ)^exp-2))
  let prices := amountsByMask (0::ResidualEndpointOrder.ascending X) mask amounts
  ⟨z,H,exp,table.extra[divisorIndex]?.getD [],fun q => lookup (2/((H:ℚ)-1)) (cap/2^mesh) q prices⟩

def row (p : Parameters) (s : State) (kids : List State) : Bool :=
  decide (WindowLocal p.divisors s.1 s.2.1 s.2.2.1 s.2.2.2 p.z p.H p.exp p.price (p.price 0) kids)

theorem row_sound {l : ℕ} {p : Parameters} {s : State} {kids : List State}
    (v : row p s kids = true) (next : ∀ t∈kids, Good l t) : Good (l+1) s :=
  verified p.divisors p.price (p.price 0) kids (sufficient (of_decide_eq_true v)) next

def abundant (s : State) : Bool :=
  let (_, c, D, X) := s
  decide (2 * (3^(c+1) * (∏ f ∈ X, f)) ≤ D)

def eval (table : DivisorTable) (known : List Key) : ℕ → State → Trace → Bool
  | 0, _, _ => false
  | l+1, s, .boundary => decide ((l+1,s)∈known)
  | _+1, s, .full => abundant s
  | l+1, s, .node z factor exp mesh mask divisorIndex amounts branches =>
    row (parameters table s z factor exp mesh mask divisorIndex amounts) s (branches.map (child s)) &&
      branches.all (fun b => eval table known l (child s b) b.2.2.2)

def Proven (known : List Key) : Prop := ∀ entry∈known, Good entry.1 entry.2

theorem none_proven : Proven [] := by simp [Proven]

theorem add_proven {l : ℕ} {s : State} {xs : List Key}
    (h : Good l s) (tail : Proven xs) : Proven ((l,s)::xs) := by
  intro entry he
  rcases List.mem_cons.mp he with rfl | hr
  · exact h
  · exact tail entry hr

theorem sound {table : DivisorTable} {known : List Key} {l : ℕ} {s : State} {t : Trace}
    (v : eval table known l s t = true) (done : Proven known) : Good l s := by
  induction l generalizing s t with
  | zero => simp [eval] at v
  | succ l ih =>
    cases t with
    | boundary =>
      simp only [eval] at v
      exact done (l+1,s) (of_decide_eq_true v)
    | full =>
      obtain ⟨b,c,D,X⟩ := s
      simp only [eval,abundant] at v
      exact enough (of_decide_eq_true v)
    | node z factor exp mesh mask divisorIndex amounts branches =>
      rw [eval, Bool.and_eq_true] at v
      apply row_sound v.1
      intro state member
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp member
      exact ih ((List.all_eq_true.mp v.2) b hb)

end Residual23Trace

open Finset
open TwentyThreeCertificate
open Residual23Trace

namespace Residual23Data

/- Rows contain the cutoff, window factor, Mersenne exponent, dyadic mesh,
   price mask, divisor-table index, and price numerators. A branch triple
   specifies the dyadic exponent, ternary exponent, and endpoint mask. -/
/- Each z names a repeated cutoff. Each row fixes a repeated vector of dyadic prices and takes the cutoff, divisor index and successors. -/
private abbrev z0 : ℕ := 524288
private abbrev z1 : ℕ := 2147483648
private abbrev z2 : ℕ := 131072
private abbrev z3 : ℕ := 1048574
private abbrev z4 : ℕ := 4194272
private abbrev z5 : ℕ := 16777184
private abbrev z6 : ℕ := 33554168
private abbrev z7 : ℕ := 67108352
private abbrev z8 : ℕ := 2096894
private abbrev z9 : ℕ := 1048448
private abbrev z10 : ℕ := 16382
private abbrev z11 : ℕ := 33548288
private abbrev z12 : ℕ := 536866808
private abbrev z13 : ℕ := 262112
private abbrev z14 : ℕ := 1397762
private abbrev z15 : ℕ := 8192
private abbrev z16 : ℕ := 524222
private abbrev z17 : ℕ := 1073733344
private abbrev z18 : ℕ := 786432
private abbrev z19 : ℕ := 2019968
private abbrev z20 : ℕ := 54001664
private abbrev z21 : ℕ := 2405792
private abbrev z22 : ℕ := 12050432
private abbrev z23 : ℕ := 4811582
private abbrev z24 : ℕ := 4811264
private abbrev z25 : ℕ := 2147477504
private abbrev z26 : ℕ := 2795522
private abbrev z27 : ℕ := 4811648
private abbrev z28 : ℕ := 745742
private abbrev z29 : ℕ := 210944
private abbrev z30 : ℕ := 26162
private abbrev z31 : ℕ := 1209632
private abbrev z32 : ℕ := 1568768
private abbrev z33 : ℕ := 89456672
private abbrev z34 : ℕ := 16158368
private abbrev z35 : ℕ := 5591042
private abbrev z36 : ℕ := 407222
private abbrev z37 : ℕ := 1935782
private abbrev z38 : ℕ := 1202744
private abbrev z39 : ℕ := 9677048
private abbrev z40 : ℕ := 98048
private abbrev z41 : ℕ := 44728352
private abbrev z42 : ℕ := 833988608
private abbrev z43 : ℕ := 1674272
private abbrev z44 : ℕ := 24100862
private abbrev z45 : ℕ := 11744
private abbrev z46 : ℕ := 1144622
private abbrev z47 : ℕ := 2477324282
private abbrev z48 : ℕ := 9623162
private abbrev z49 : ℕ := 52322
private abbrev z50 : ℕ := 2113472
private abbrev z51 : ℕ := 17137664
private abbrev z52 : ℕ := 2885156864
private abbrev z53 : ℕ := 12314476544
private abbrev z54 : ℕ := 100646912
private abbrev z55 : ℕ := 50200544
private abbrev z56 : ℕ := 50200574
private abbrev z57 : ℕ := 566912
private abbrev z58 : ℕ := 699008
private abbrev z59 : ℕ := 150344
private abbrev z60 : ℕ := 145103072
private abbrev z61 : ℕ := 1572608
private abbrev z62 : ℕ := 66572384
private abbrev z63 : ℕ := 8588877824
private abbrev z64 : ℕ := 6290682
private abbrev z65 : ℕ := 6291438
private abbrev z66 : ℕ := 23863712
private abbrev z67 : ℕ := 786272
private abbrev z68 : ℕ := 13394432
private abbrev z69 : ℕ := 22368224
private abbrev z70 : ℕ := 11184128
private abbrev z71 : ℕ := 2025104
private abbrev z72 : ℕ := 1685504
private abbrev z73 : ℕ := 2373248
private abbrev z74 : ℕ := 149504
private abbrev z75 : ℕ := 38273024
private abbrev z76 : ℕ := 6749384
private abbrev z77 : ℕ := 12484544
private abbrev z78 : ℕ := 38708192
private abbrev z79 : ℕ := 9623168
private abbrev z80 : ℕ := 909152
private abbrev z81 : ℕ := 306151424
private abbrev z82 : ℕ := 33292034
private abbrev z83 : ℕ := 1265658
private abbrev z84 : ℕ := 780288
private abbrev z85 : ℕ := 3145328
private abbrev z86 : ℕ := 33810432
private abbrev z87 : ℕ := 25161728
private abbrev z88 : ℕ := 9621944
private abbrev z89 : ℕ := 4534952
private abbrev z90 : ℕ := 2546102
private abbrev z91 : ℕ := 4534472
private abbrev z92 : ℕ := 62439128
private abbrev z93 : ℕ := 384826658
private abbrev z94 : ℕ := 307945472
private abbrev z95 : ℕ := 6697088
private abbrev z96 : ℕ := 124854272
private abbrev z97 : ℕ := 149921792
private abbrev z98 : ℕ := 64627232
private abbrev z99 : ℕ := 18137888
private abbrev z100 : ℕ := 153976832
private abbrev z101 : ℕ := 1231764608
private abbrev z102 : ℕ := 22368254
private abbrev z103 : ℕ := 137437872128
private abbrev z104 : ℕ := 11450451968
private abbrev z105 : ℕ := 620677664
private abbrev z106 : ℕ := 108003122
private abbrev z107 : ℕ := 214306784
private abbrev z108 : ℕ := 310377608
private abbrev z109 : ℕ := 1238662142
private abbrev z110 : ℕ := 381820928
private abbrev z111 : ℕ := 274842779648
private abbrev z112 : ℕ := 19708239872
private abbrev z113 : ℕ := 2669551394
private def row0 (z i : ℕ) := Trace.node z 5 31 0 0 i []
private def row1 (z i : ℕ) := Trace.node z 5 31 1 2 i [1]
private def row2 (z i : ℕ) := Trace.node z 5 31 1 4 i [1]
private def row3 (z i : ℕ) := Trace.node z 5 31 1 8 i [1]
private def row4 (z i : ℕ) := Trace.node z 5 56 0 0 i []
private def row5 (z i : ℕ) := Trace.node z 5 31 1 16 i [1]
private def row6 (z i : ℕ) := Trace.node z 5 31 1 32 i [1]
private def row7 (z i : ℕ) := Trace.node z 5 19 0 0 i []
private def row8 (z i : ℕ) := Trace.node z 5 56 1 2 i [1]
private def row9 (z i : ℕ) := Trace.node z 5 31 1 64 i [1]
private def row10 (z i : ℕ) := Trace.node z 5 61 0 0 i []
private def row11 (z i : ℕ) := Trace.node z 5 19 1 2 i [1]
private def row12 (z i : ℕ) := Trace.node z 5 17 0 0 i []
private def row13 (z i : ℕ) := Trace.node z 5 17 1 2 i [1]
private def row14 (z i : ℕ) := Trace.node z 5 56 1 4 i [1]
private def row15 (z i : ℕ) := Trace.node z 5 31 2 18 i [1,1]
private def row16 (z i : ℕ) := Trace.node z 5 31 2 10 i [1,1]
private def row17 (z i : ℕ) := Trace.node z 5 31 1 1 i [1]
private def row18 (z i : ℕ) := Trace.node z 5 31 2 66 i [1,1]
private def row19 (z i : ℕ) := Trace.node z 5 31 2 24 i [2,1]
private def row20 (z i : ℕ) := Trace.node z 5 31 2 34 i [1,1]
private def row21 (z i : ℕ) := Trace.node z 5 31 3 2 i [5]
private def row22 (z i : ℕ) := Trace.node z 5 56 1 32 i [1]
private def row23 (z i : ℕ) := Trace.node z 15 31 0 0 i []
private def row24 (z i : ℕ) := Trace.node z 5 31 2 18 i [2,1]
private def row25 (z i : ℕ) := Trace.node z 5 56 1 8 i [1]
private def row26 (z i : ℕ) := Trace.node z 5 31 2 6 i [1,1]
private def row27 (z i : ℕ) := Trace.node z 5 31 2 10 i [2,1]
private def row28 (z i : ℕ) := Trace.node z 5 17 1 4 i [1]
private def row29 (z i : ℕ) := Trace.node z 5 56 1 16 i [1]
private def row30 (z i : ℕ) := Trace.node z 5 31 2 40 i [1,1]
private def row31 (z i : ℕ) := Trace.node z 5 19 1 8 i [1]
private def row32 (z i : ℕ) := Trace.node z 5 17 1 8 i [1]
private def row33 (z i : ℕ) := Trace.node z 5 31 3 4 i [5]
private def row34 (z i : ℕ) := Trace.node z 5 31 3 32 i [5]
private def row35 (z i : ℕ) := Trace.node z 5 31 2 36 i [1,1]
private def row36 (z i : ℕ) := Trace.node z 5 56 1 64 i [1]
private def row37 (z i : ℕ) := Trace.node z 5 19 1 4 i [1]
private def row38 (z i : ℕ) := Trace.node z 5 17 1 16 i [1]
private def row39 (z i : ℕ) := Trace.node z 5 31 2 36 i [2,1]
private def row40 (z i : ℕ) := Trace.node z 5 31 2 12 i [1,1]
private def row41 (z i : ℕ) := Trace.node z 5 31 2 20 i [1,1]
private def row42 (z i : ℕ) := Trace.node z 5 31 2 40 i [2,1]
private def row43 (z i : ℕ) := Trace.node z 5 31 2 48 i [1,1]
private def row44 (z i : ℕ) := Trace.node z 5 31 2 12 i [1,2]
private def row45 (z i : ℕ) := Trace.node z 5 31 2 34 i [2,1]
private def row46 (z i : ℕ) := Trace.node z 5 31 3 8 i [5]
private def row47 (z i : ℕ) := Trace.node z 5 31 3 16 i [5]
private def row48 (z i : ℕ) := Trace.node z 5 31 2 12 i [2,1]
private def row49 (z i : ℕ) := Trace.node z 5 31 1 128 i [1]
private def row50 (z i : ℕ) := Trace.node z 5 31 2 6 i [2,1]
private def row51 (z i : ℕ) := Trace.node z 5 58 0 0 i []
private def row52 (z i : ℕ) := Trace.node z 5 31 2 24 i [1,1]
private def row53 (z i : ℕ) := Trace.node z 5 31 2 34 i [1,2]
private def row54 (z i : ℕ) := Trace.node z 5 31 2 48 i [2,1]
private def row55 (z i : ℕ) := Trace.node z 15 31 3 2 i [7]
private def row56 (z i : ℕ) := Trace.node z 5 31 2 6 i [1,2]
private def row57 (z i : ℕ) := Trace.node z 5 31 2 18 i [1,2]
private def row58 (z i : ℕ) := Trace.node z 5 31 2 26 i [1,1,1]
private def row59 (z i : ℕ) := Trace.node z 5 31 2 68 i [1,1]
private def row60 (z i : ℕ) := Trace.node z 5 31 2 96 i [1,1]
private def row61 (z i : ℕ) := Trace.node z 5 31 2 20 i [2,1]
private def row62 (z i : ℕ) := Trace.node z 5 31 2 24 i [1,2]
private def row63 (z i : ℕ) := Trace.node z 5 31 2 48 i [1,2]
private def row64 (z i : ℕ) := Trace.node z 5 31 2 36 i [1,2]
private def row65 (z i : ℕ) := Trace.node z 5 31 2 10 i [1,2]
private def row66 (z i : ℕ) := Trace.node z 5 31 2 72 i [1,2]
private def row67 (z i : ℕ) := Trace.node z 5 19 1 16 i [1]
private def row68 (z i : ℕ) := Trace.node z 5 31 2 68 i [2,1]
private def row69 (z i : ℕ) := Trace.node z 5 31 2 38 i [1,1,1]
private def row70 (z i : ℕ) := Trace.node z 5 31 2 80 i [1,2]
private def row71 (z i : ℕ) := Trace.node z 5 31 2 72 i [1,1]
private def row72 (z i : ℕ) := Trace.node z 5 56 3 2 i [5]
private def row73 (z i : ℕ) := Trace.node z 5 31 2 68 i [1,2]
private def row74 (z i : ℕ) := Trace.node z 5 31 2 50 i [1,1,1]
private def row75 (z i : ℕ) := Trace.node z 5 31 3 10 i [3,3]
private def row76 (z i : ℕ) := Trace.node z 5 31 2 82 i [1,1,1]
private def row77 (z i : ℕ) := Trace.node z 15 31 1 2 i [1]
private def row78 (z i : ℕ) := Trace.node z 5 31 2 80 i [1,1]
private def row79 (z i : ℕ) := Trace.node z 5 31 2 20 i [1,2]
private def row80 (z i : ℕ) := Trace.node z 5 58 1 2 i [1]
private def row81 (z i : ℕ) := Trace.node z 5 31 2 96 i [2,1]
private def row82 (z i : ℕ) := Trace.node z 5 56 2 6 i [1,2]
private def row83 (z i : ℕ) := Trace.node z 5 31 2 40 i [1,2]
private def row84 (z i : ℕ) := Trace.node z 5 56 2 6 i [1,1]
private def row85 (z i : ℕ) := Trace.node z 5 31 2 22 i [1,1,1]
private def row86 (z i : ℕ) := Trace.node z 5 56 2 6 i [2,1]
private def row87 (z i : ℕ) := Trace.node z 15 31 3 4 i [7]
private def row88 (z i : ℕ) := Trace.node z 5 56 2 18 i [1,1]
private def row89 (z i : ℕ) := Trace.node z 5 31 2 14 i [1,1,1]
private def row90 (z i : ℕ) := Trace.node z 5 56 2 10 i [1,1]
private def row91 (z i : ℕ) := Trace.node z 5 57 0 0 i []
private def row92 (z i : ℕ) := Trace.node z 15 31 3 8 i [7]
private def row93 (z i : ℕ) := Trace.node z 5 31 2 4 i [3]
private def row94 (z i : ℕ) := Trace.node z 5 31 3 34 i [3,3]
private def row95 (z i : ℕ) := Trace.node z 5 61 1 2 i [1]
private def row96 (z i : ℕ) := Trace.node z 5 57 1 2 i [1]
private def row97 (z i : ℕ) := Trace.node z 5 19 1 32 i [1]
private def row98 (z i : ℕ) := Trace.node z 5 19 2 18 i [1,1]
private def row99 (z i : ℕ) := Trace.node z 15 31 2 2 i [3]
private def row100 (z i : ℕ) := Trace.node z 5 31 2 160 i [1,2]
private def row101 (z i : ℕ) := Trace.node z 5 17 2 34 i [1,1]
private def row102 (z i : ℕ) := Trace.node z 5 31 3 20 i [3,3]
private def row103 (z i : ℕ) := Trace.node z 5 31 4 32 i [11]
private def row104 (z i : ℕ) := Trace.node z 15 31 2 4 i [3]
private def row105 (z i : ℕ) := Trace.node z 5 31 4 2 i [11]
private def row106 (z i : ℕ) := Trace.node z 5 31 2 56 i [1,1,1]
private def row107 (z i : ℕ) := Trace.node z 15 17 0 0 i []
private def row108 (z i : ℕ) := Trace.node z 5 56 3 6 i [1,3]
private def row109 (z i : ℕ) := Trace.node z 5 56 2 18 i [2,1]
private def row110 (z i : ℕ) := Trace.node z 5 31 3 50 i [2,3,1]
private def row111 (z i : ℕ) := Trace.node z 5 31 2 130 i [1,1]
private def row112 (z i : ℕ) := Trace.node z 5 17 2 18 i [1,1]
private def row113 (z i : ℕ) := Trace.node z 5 17 2 10 i [1,1]
private def row114 (z i : ℕ) := Trace.node z 15 19 1 2 i [1]
private def row115 (z i : ℕ) := Trace.node z 5 31 3 66 i [3,2]
private def row116 (z i : ℕ) := Trace.node z 5 17 2 10 i [2,1]
private def row117 (z i : ℕ) := Trace.node z 5 17 2 12 i [1,1]
private def row118 (z i : ℕ) := Trace.node z 5 56 4 2 i [11]
private def row119 (z i : ℕ) := Trace.node z 5 31 2 66 i [2,1]
private def row120 (z i : ℕ) := Trace.node z 5 31 2 80 i [2,1]
private def row121 (z i : ℕ) := Trace.node z 15 19 1 4 i [1]
private def row122 (z i : ℕ) := Trace.node z 5 31 2 72 i [2,1]
private def row123 (z i : ℕ) := Trace.node z 5 31 2 84 i [1,1,1]
private def row124 (z i : ℕ) := Trace.node z 5 31 2 66 i [1,2]
private def row125 (z i : ℕ) := Trace.node z 5 31 2 16 i [3]
private def row126 (z i : ℕ) := Trace.node z 5 31 3 24 i [5,1]
private def row127 (z i : ℕ) := Trace.node z 5 31 2 3 i [2,1]
private def row128 (z i : ℕ) := Trace.node z 5 31 2 33 i [2,1]
private def row129 (z i : ℕ) := Trace.node z 5 31 2 19 i [1,1,1]
private def row130 (z i : ℕ) := Trace.node z 5 31 2 17 i [1,1]
private def row131 (z i : ℕ) := Trace.node z 15 31 3 12 i [6,1]
private def row132 (z i : ℕ) := Trace.node z 5 31 2 17 i [2,1]
private def row133 (z i : ℕ) := Trace.node z 5 31 2 5 i [1,1]
private def row134 (z i : ℕ) := Trace.node z 15 31 1 16 i [1]
private def row135 (z i : ℕ) := Trace.node z 5 31 2 74 i [1,1,1]
private def row136 (z i : ℕ) := Trace.node z 5 31 2 52 i [1,1,1]
private def row137 (z i : ℕ) := Trace.node z 5 31 3 98 i [2,3,1]
private def row138 (z i : ℕ) := Trace.node z 5 31 2 21 i [1,1,1]
private def row139 (z i : ℕ) := Trace.node z 5 31 2 28 i [1,1,1]
private def row140 (z i : ℕ) := Trace.node z 5 31 3 50 i [3,1,2]
private def row141 (z i : ℕ) := Trace.node z 5 31 2 138 i [1,1,1]
private def row142 (z i : ℕ) := Trace.node z 5 31 2 44 i [1,1,1]

private def divisorTable : DivisorTable := ⟨[3,5,7,31,233,13,11,47,17,19,23,29,41,71,59,43,127,37,431,6361,2351,13367,223,61,53,761,211,113,1447,137,229,157,67,73,83,97,139,9241,1531,103,8941,173,89,79,131,359,1381,101,151,181,163,227,331,263,1289,523,1483,5197,109,709,397,7247,33773,179951], #[
  [],
  [797],
  [839,1021],
  [3313],
  [839,1021,21841],
  [1021],
  [839],
  [467,839],
  [467],
  [719,839],
  [421],
  [107],
  [313],
  [179,313],
  [107,313],
  [829],
  [191,373,557,829,2749,5087],
  [191,2749],
  [2749],
  [1039,2749,20897],
  [547,2749],
  [421,547],
  [191,373,829,839,2749],
  [347],
  [313,1307,2069],
  [509],
  [673],
  [1103],
  [4283],
  [199,827],
  [199],
  [199,2683],
  [2683],
  [1669,2683],
  [48341],
  [149,3391,60737],
  [367,883],
  [557,1889],
  [317,631,1129,1307,21407,25013,97973],
  [1307,21407,48341,97973],
  [21407,48341,97973],
  [149,179,277,829,1433,5647,10513,16097,21407,97973],
  [179,277,5647,10513,21407,97973],
  [149,179,277,5647,10513,21407,97973],
  [149,829,10513,16097,21407],
  [149,179,337,463,5647,10513,21407,97973],
  [419,21407],
  [21407],
  [571],
  [419,21407,97973],
  [21407,97973],
  [179,5647,10513,21407,97973],
  [149,1129,1657,1669,10513,14633,21407],
  [1129,1657,14633,21407],
  [1129,1657,21407],
  [149,179,1129,1669,5647,10513,16097,21407,25013,97973],
  [149,179,1129,1669,5647,10513,21407,97973],
  [149,179,1129,5647,10513,21407,97973],
  [149,179,1129,5647,21407,97973],
  [1129,21407,25013],
  [1129,21407],
  [1129,1669,21407,97973],
  [317,1307],
  [547,21407],
  [1433],
  [1889],
  [7481,21407],
  [421,503,1103],
  [421,503,883,1103],
  [367,1103],
  [883,1103],
  [367,953,1103],
  [953],
  [883],
  [367,883,1103],
  [797,883],
  [503,883,1103],
  [839,1103],
  [439,839],
  [199,1213,2683],
  [877],
  [827],
  [503,1103],
  [827,1103],
  [271,383,509,1103],
  [647],
  [167,18719],
  [167],
  [46771],
  [569,2503],
  [317],
  [569,1657,14633],
  [569,1657],
  [569],
  [569,4261],
  [677,787,1901,18583,113089],
  [677,1901],
  [547],
  [317,409],
  [547,5179],
  [421,547,5179],
  [421,5179,11621],
  [421,547,5179,18719],
  [421,1213,5179,18719,76283],
  [421,5179],
  [14633],
  [2503],
  [383,509,1103],
  [877,2339],
  [23041],
  [16223,29959],
  [2339],
  [673,1103],
  [367,673,1103,1889],
  [97973],
  [673,797],
  [673,827,1103],
  [881],
  [349],
  [349,383],
  [383],
  [401],
  [379,401],
  [379,2389],
  [1153,2389,11813],
  [1153,2389,2971,11813],
  [11003,11813],
  [643,857,2663,11003,21227,59393],
  [373,401],
  [373,2389],
  [2389],
  [379],
  [373],
  [373,647],
  [337,373],
  [337,379],
  [541,2357],
  [4987],
  [809,971],
  [149,277,379,857,859,971,24109],
  [167,857,859,971,18583,331691],
  [149,277,379,971],
  [167,971],
  [971,18583],
  [809],
  [277,347],
  [857,18583,704303],
  [857],
  [18583],
  [704303],
  [971],
  [337,541],
  [2357],
  [577,2357],
  [1307,2357],
  [839,2357],
  [577],
  [251],
  [251,337],
  [881,2389],
  [1493,2389],
  [461,2879],
  [2879],
  [461,3259],
  [461,2879,3259],
  [3203],
  [839,1493,3203],
  [811],
  [1777],
  [449,643],
  [643],
  [1129,5399],
  [73613],
  [647,677,983,1129,1511,73613],
  [719,983,1511,20333],
  [337],
  [1777,2269],
  [449],
  [3259],
  [337,577],
  [401,2389],
  [293],
  [107,293],
  [107,619],
  [619],
  [373,619],
  [443],
  [1307,3203],
  [313,379],
  [313,379,677,11813],
  [619,11813],
  [28031],
  [107,251,293,509],
  [313,577],
  [401,3529],
  [4889],
  [1213,3529],
  [241],
  [241,3931],
  [241,3931,21407],
  [241,1009,3931],
  [1129,2503],
  [1129],
  [1129,73613],
  [547,1129],
  [373,449,557],
  [373,557],
  [821,1129,7481],
  [821],
  [821,7481],
  [421,503],
  [373,509,619],
  [421,503,509],
  [373,509],
  [509,577],
  [373,509,577],
  [881,1103],
  [661],
  [179,197,421],
  [149,179,353,421,457,547,929,1279,1873,6563],
  [317,6091],
  [6091],
  [1223,2963,6563],
  [2239],
  [149],
  [443,457,13963],
  [443,13963],
  [1847],
  [937],
  [353],
  [271,6091],
  [241,421],
  [937,1423,2389],
  [1423,2389],
  [241,1423],
  [349,1873],
  [1423],
  [499],
  [277],
  [1423,1873],
  [197,421],
  [479],
  [1567],
  [1033,1567,2389],
  [1567,2087,7951],
  [269,1487],
  [1487],
  [1567,2389],
  [479,937],
  [479,2389],
  [317,2389],
  [191,317],
  [191],
  [617,14891],
  [191,347,1693,10333],
  [347,10333],
  [409],
  [7951,10133],
  [7951],
  [2477],
  [617,2477],
  [379,421,547,829,1129],
  [379,937,1129],
  [379,547,887,1129,1171],
  [547,1129,1171],
  [929,1171],
  [167,191,283,487,643,647,937,1171,1223,1319,2707,3037,3929,5821,6563,7129,15683],
  [283,487,3217],
  [283,487,821,2389],
  [283,487,839],
  [487],
  [283],
  [283,4241],
  [1033,1171],
  [647,1171],
  [647,1033],
  [937,1873,6563],
  [787,1129,1873,6563],
  [787,937,6563],
  [647,937,1201,6563],
  [787,1873],
  [643,647,937,1223,1913,6563,9199,10333],
  [379,1129],
  [379,547,1129],
  [647,1129,6091],
  [277,283,449,487,647,55163],
  [487,647],
  [271,617,647,6091],
  [1129,4451],
  [4451,7951],
  [937,1129],
  [443,1033,1129,1171,13963],
  [443,887,1033,1129,1171,13963],
  [1129,1171],
  [191,443,461,643,647,937,1033,1129,1171,1223,2341,6563,10159,13963],
  [1129,1847],
  [1033,1129,1171,1847],
  [617],
  [10333],
  [379,547,1033,1129,1171],
  [937,1171,6563],
  [1171],
  [277,487,647,1487],
  [617,647,1123,6091],
  [937,6563],
  [647,1129],
  [277,487,647],
  [617,647],
  [887,1033,2389,9043],
  [887,1033,9043],
  [1033,9043],
  [11003],
  [3931],
  [11393],
  [2663,11393],
  [857,3931],
  [2663,3931],
  [1873],
  [239,337,1223,2707,3803,6563],
  [307,337,353,1223,2287,6011,6563,7681,15683,21407],
  [199,1889,2287,6011,7681,15683,21407],
  [4723],
  [863],
  [70667],
  [5923],
  [293,307,21407],
  [307,2239],
  [199,3851,21407],
  [337,1223,2707,6563,7951],
  [199,2287,3037,7681,15683],
  [9043],
  [1019],
  [239],
  [239,1873],
  [9043,10333],
  [311],
  [239,311],
  [311,2389],
  [311,937],
  [937,2389],
  [1033,2389],
  [487,1499,12037],
  [307,487,617,1123,12037],
  [487,9043,10333],
  [311,421],
  [311,421,2389],
  [887,1019,2389],
  [887],
  [829,887,2389],
  [4451],
  [191,317,547,887,1279,1733],
  [191,1733,1811],
  [1811],
  [47857],
  [1511,18583],
  [3529],
  [3529,38327,47857],
  [4987,36709,38327,42509,47857],
  [269],
  [269,547],
  [6091,36919],
  [619,5381],
  [619,8219],
  [349,8219],
  [349,8219,38047],
  [619,1223],
  [619,33601],
  [33601],
  [349,1021,33601],
  [8219,33601],
  [251,619,2347,33601],
  [977,3923,15601,21407],
  [557,857,1823,5309,13841,21407,59393],
  [3923,21407],
  [557,857,13841,21407],
  [557,857,13841,21407,59393],
  [149,3923,21407],
  [149,3923,13841,21407],
  [149,367,1439,1511,13841,21407,56671,80909,198571],
  [25469,56671],
  [13841,21407],
  [1759,3923,15601,21407],
  [149,1759,3923,15601,21407],
  [977],
  [4451,10333],
  [1693,4451,10333],
  [179,659,27793],
  [367],
  [367,122131],
  [271,367,659,27793,122131],
  [271,659],
  [10333,15601],
  [349,367,1021],
  [1759,15601],
  [367,15601],
  [15601],
  [367,1759,15601],
  [1693,2347,4451,10333],
  [191,2389],
  [619,4451],
  [541,4451],
  [547,1279],
  [619,2819,4451,10009],
  [2819],
  [283,349,619,733,8219,9377,13841,20521,20897,55163],
  [619,10009],
  [191,317,1873,2389],
  [191,1493],
  [1493],
  [10837],
  [6803],
  [6803,35797],
  [35797],
  [827,1493],
  [191,443,877,1033,13963],
  [443,461,1033,2803,6563,13963],
  [401,461,1223,2287,2341,2551,6563,15683],
  [197,8627],
  [443,1033,2239,13963],
  [1033,2239,3851,3931,13963],
  [3851,11393],
  [307,3851,8627,11393],
  [3851,3931],
  [13963],
  [1223,2341,13963],
  [197,13963],
  [197],
  [1493,6563],
  [443,1493,13963],
  [317,1847],
  [191,1493,10333],
  [1493,1693,2683,10333,36709],
  [10333,43013],
  [673,10837,43013],
  [673,10837,27793,43013],
  [659,673,10837,27793,43013],
  [27917],
  [197,461,877,977,2707,5527,6563],
  [197,317,461,541,977,1223,1259,1319,2341,2551,5527,5821,6563],
  [541],
  [193],
  [193,677,1801],
  [193,677,1097,1801],
  [641,1097,1801],
  [193,1801],
  [467,857,1097,1801,99089],
  [149,1097],
  [193,677],
  [2837],
  [11471],
  [541,3109],
  [461,5527],
  [461,5527,5821,6563],
  [373,20897,35797],
  [373,1801,20897,35797],
  [20897,33601,35797],
  [541,977,33601],
  [20897,33601],
  [349,409,857,1801,7817,20897,33601],
  [467,7817,20897],
  [107,33601],
  [541,977],
  [1487,35797],
  [1097,1487,1801,35797],
  [541,977,1783],
  [1487,1783],
  [317,401,857,1487,1801],
  [401,1487],
  [607],
  [787,877],
  [461,1201,5527,6563,6761],
  [1201],
  [443,619,887,3109,12037,13963,33601],
  [3529,33601],
  [733,8219,33601],
  [443,619,1873,3847],
  [443,619,971,1201,13963],
  [971,1201],
  [971,3529],
  [733,971,1201,8219],
  [443,619,2803,3847,6563,13963],
  [619,21407],
  [619,991,1223,2287,2341,2551,2803,7681,13963,15683],
  [8219,21407],
  [349,8219,21407],
  [21407,156371],
  [2551,7681,15683],
  [443,619,13963],
  [1487,3529],
  [443,619],
  [443,619,829,887],
  [317,937],
  [317,937,2389],
  [191,443,1033,2389,13963],
  [443,1033,13963],
  [1033],
  [191,1693,10333],
  [1499,10333,12037,12619,20897,21407,35797],
  [20897,27793,35797],
  [1693,10333,12037,21407],
  [107,21407],
  [107,12619,20897,21407],
  [107,547,21407,89273],
  [1499,12619,20897,21407],
  [547,21407,89273],
  [191,1847],
  [191,10333],
  [1693,10333],
  [659,7333,27793],
  [659,27793],
  [43013],
  [673,38047,43013],
  [191,317,1847,2389],
  [191,317,1847],
  [5087],
  [191,877],
  [191,1201,10333],
  [971,1201,10333,35797],
  [27793,35797],
  [6563],
  [2239,10333],
  [283,317],
  [7951,12037],
  [1493,7951],
  [191,317,2389],
  [197,877,1223,1873,5527,6563],
  [197,541,877,887,1223,1259,3089,5527,6563],
  [167,541,887,1223,1259,3089,5527],
  [197,541],
  [541,1223,1259,2551,3089],
  [1801,89527],
  [1097,1423,1801,18583,89527],
  [1097,1297,1423,1801,2207,18583,89527],
  [1097,18583],
  [1097,1801,3767],
  [677,691,12809,15683],
  [691,15683],
  [691,6203],
  [1801],
  [15683],
  [179],
  [1487,8627],
  [107,619,3847,6563],
  [619,2707,6563],
  [541,619,991,1223,2963,6091,6563],
  [619,1321,6091],
  [19571],
  [107,877,977],
  [107,197,269,317,367,461,541,877,887,977,1223,1259,2551,2707,2963,3089,5527,6091,6563,15173],
  [1223,2551,3037,3089,15683],
  [6091,11471],
  [107,977,6091],
  [197,541,877,887,1223,1259,2707,3089,5527,6563],
  [389,541],
  [197,367,461,977,2963,5527,6563],
  [541,6091],
  [983],
  [197,461,541,887,977,5527],
  [107,877,6563],
  [28627],
  [149,28627,110023],
  [149,40801],
  [349,1021],
  [8219],
  [149,349,863,1021,8219,28627],
  [149,863,6247],
  [239,863,1511],
  [349,1021,8219],
  [619,2347],
  [251,89899],
  [877,1873,6563],
  [197,877,1279,6563],
  [3923,13841],
  [13841],
  [3923],
  [149,3923],
  [149,3923,13841],
  [887,967,1223,3089,15683],
  [617,887,967,1123,1153,1223,3089,3923,15683],
  [1123,11471],
  [1123],
  [1123,13841],
  [1123,15683,40093],
  [691,1123,15683,40093],
  [149,1123,3923,15683],
  [349,691,1123,15683,40093],
  [691,1123,40093],
  [1123,15683],
  [2347],
  [2347,7951],
  [191,317,937,2389],
  [937,1013],
  [317,547],
  [191,317,547,2389],
  [107,191,317,5381],
  [487,5381,7951],
  [487,7951,12037],
  [487,12037],
  [487,5381,6091,7951,12037],
  [487,6091,12037],
  [487,5923],
  [853,5923],
  [487,853,5923],
  [1013,1033],
  [1013],
  [617,1123],
  [107,191],
  [1013,10333],
  [1279],
  [619,929,1279],
  [349,619,733,8219,9377,13841],
  [251,349,619,733,8219,9377,13841,20897],
  [349,8219,13841,20897,28627],
  [149,619,6091],
  [619,6091],
  [853,5923,33601],
  [373,853,5923],
  [107,619,1223,2963,3847,5821,6563],
  [619,991,1223,1319,2707,2963,5821,6563],
  [149,271,619,991,1223,2963,5821,6091,6563],
  [283,421],
  [1733],
  [107,1733],
  [191,317,547,1279,1733],
  [1811,6827],
  [887,1733],
  [887,1733,33601],
  [10771],
  [2347,10771],
  [191,977,2389],
  [617,1493],
  [977,1847],
  [197,283,421],
  [457,541,977,16787],
  [677,8297],
  [347,541,977],
  [347,2833],
  [1801,2833,20897],
  [347,977],
  [619,14891],
  [619,887],
  [409,2389],
  [1493,7951,10133],
  [379,421],
  [647,6091],
  [191,317,443,1733],
  [317,443],
  [1733,33601],
  [1109],
  [307,461,1109,1223,1873,2341,2671,6563],
  [1259],
  [307,461,1223,1571,2341,2707,6563,15683],
  [307,461,6563],
  [1873,6563],
  [281],
  [4241],
  [1259,11171],
  [1571],
  [4783],
  [16787],
  [239,281,2389],
  [1609],
  [1213,2137],
  [149,167,1213,1499,2137,5381,6091,6961],
  [167,839,2137,4423,6961],
  [149,167,839,6961],
  [149,457,839,1499,2137,5381,6091,6961,17231],
  [149,167,281,293,461,631,857,937,1499,2081,6091,6961,11987,17291,18583,19571,292661],
  [167,857,2081,3259,84463,292661],
  [167,2441,18583,84463,292661],
  [281,18583,38047],
  [1291,18583,38047],
  [149,6091,7237],
  [149,281,631,6091,7237,19571],
  [149,281,461,631,17291,19571],
  [197,1213,2137,5381],
  [149,167,197,487,1213,2137,5059,6091],
  [149,197,5059,6091],
  [5059],
  [2137,5059],
  [487,2137,5059],
  [179,487,5059],
  [487,1213,2137],
  [2137],
  [487,839,2137],
  [32141],
  [487,32141],
  [197,1213,5381],
  [197,271,1213,5059,6091,32141],
  [197,271,5059,6091],
  [197,5059,5381,6091],
  [251,311,347,653,1321,1511,72953,223211,805061],
  [251,1321,13997,225263,805061],
  [13997,225263,805061],
  [225263],
  [271,5059,5381,6091],
  [5059,6091],
  [271,937,5059,6091,19571],
  [1237,5059,6961,20149,33601],
  [281,5059,11003],
  [281,17291],
  [281,2663,17291,23209,37831,223211],
  [281,677,17291],
  [5059,5381,6091],
  [167,179,487,839,1213,3701],
  [167,179,487,839,953,33601],
  [179,839,33601],
  [179,373,383],
  [107,179,349,373,383,797,1021,20897,58271,370571],
  [107,797,863,211663],
  [107,239,863,1889,5813,195479,211663,1312093,1457891],
  [179,349,373,383,1021],
  [179,5527,33601],
  [179,349,383,953,1021,5527,33601],
  [277,349,383,1021,20897,33601],
  [107,349,383,503,7817,20897],
  [107,503,863,7817],
  [179,349,1021,5527,33601],
  [1213],
  [149,167,197,1213,5059],
  [4099],
  [487,4099],
  [7879],
  [281,7879],
  [4099,6091],
  [32141,33601],
  [3701,4099],
  [1213,3701,4099],
  [383,3701,7879],
  [383,7879,20897],
  [107,383,7879,18583,20897],
  [3701],
  [487,3701],
  [383,941,2383,12619,20897,100769],
  [271,457,839,6091],
  [271,6091,19571,32141],
  [19571,32141],
  [19571,32141,88747],
  [3517],
  [3517,3701],
  [457,839,3517,3701,6091],
  [197,3517,3701],
  [197,3517,3701,5059],
  [3517,3701,5059],
  [197,3517],
  [197,3517,5059],
  [3517,5059],
  [1213,2347,4099],
  [2347,21407],
  [251,281,2347,21407],
  [251,281,21407,100769],
  [251,2347,21407],
  [251,21407],
  [2137,3701,4099],
  [197,5059],
  [197,1493,5059],
  [281,5059],
  [281,421,5059],
  [281,421,223211],
  [839,32141],
  [509,3517,4099],
  [457,839,1567],
  [149,1567,6091,19571],
  [1091],
  [839,3701],
  [1091,4099],
  [3517,4099],
  [271,281,631,1567,6091,19571],
  [281,631,19571],
  [191,281,421,631,1511,1873,19571,303469],
  [281,631,19571,88747],
  [2531],
  [1753],
  [1213,2531],
  [2531,38651],
  [122131],
  [271],
  [149,38651],
  [487,2347],
  [509,2531,3517],
  [2531,3517],
  [509,2531],
  [2213],
  [1571,2213],
  [509,2213],
  [1571,2213,6133],
  [239,379],
  [1091,2213],
  [1091,2531],
  [509,3517],
  [1667],
  [1523],
  [443,509,3517],
  [443,1523,3517],
  [443,1523],
  [317,1523,3517,6091],
  [3517,37699],
  [1523,3517],
  [1091,4871],
  [167,239],
  [449,5233],
  [1367],
  [541,1091],
  [269,401],
  [167,269],
  [5233],
  [197,421,1303],
  [751],
  [1303],
  [751,1303],
  [409,983],
  [487,1303],
  [487,751,829,1303,1733],
  [409,839,2803,6563],
  [2731,3391],
  [751,829,887,1303,1733],
  [829,887],
  [11351,20149,33601],
  [983,11003],
  [11003,11351],
  [509,1303],
  [167,509],
  [509,937],
  [241,251,257,421,487,643,829,1213,1367,1423,1571,1873,2731,4567,6563],
  [167,1213,2731],
  [491],
  [1213,2731,3391],
  [167,6961],
  [2011],
  [1367,6563],
  [307,1223,1367,5623,6563,15683],
  [307,15683],
  [1223,1367,5623,6563],
  [1223,1367,5623,15683],
  [1223,4567,6563],
  [1223,1367,1399,4567,5399,6563,6961,14411],
  [1367,2239],
  [1223,2287,6563,15683],
  [24421],
  [257,277,643,1213,1223,2731,2803,3391,4567,6101,6563],
  [277,1213,1367,2239,2731],
  [1223,2803,6563],
  [1223,2287,2803,3079,4021,4987,15683],
  [677,3079,18583,44917,210437],
  [107,499,677,839,44917],
  [18223],
  [1367,4603],
  [4603],
  [167,1367,2927],
  [1367,2927,6961,14411],
  [2927,13921],
  [277,1367,2803,5399,6961,14411],
  [1223,3739],
  [277,1213,1367,2731],
  [569,647],
  [191,2239,3851],
  [2239,3851],
  [307,3851],
  [307,569,3851,9173,18719],
  [2803,6563],
  [1223],
  [479,1019,2027],
  [509,1019,2027],
  [251,1567],
  [1567,6563],
  [1567,2239,3851],
  [251,937,1567],
  [479,487],
  [251,479],
  [6421],
  [4723,6421],
  [509,2551,3517],
  [3517,4723],
  [251,1367,1423],
  [677,1367,3517,15731,194101],
  [251,569,1367,1423],
  [569,1367],
  [191,251],
  [1019,2027],
  [349,353],
  [349,1019,2027],
  [107,199],
  [107,149],
  [107,149,21407,25097],
  [5693],
  [2111],
  [2111,5693],
  [271,1291,1297,2267,6091],
  [1291],
  [193,1259],
  [193,1571],
  [193,1213],
  [4591,20897,245527],
  [107,1213,2137,2731],
  [107,149,463,1213,2137,2731,14683],
  [149,167,269,373,3449,10771,25097],
  [149,269,3449,25097],
  [3119],
  [257,4651,25097],
  [257,25097],
  [107,2137],
  [107,887,14683],
  [179,887],
  [239,421,521,829,859,1873],
  [829,859,1873],
  [197,269,307,311,457,787,829,1187,1201,1223,1567,2707,3037,5261,6563,6761,15683,33601],
  [311,33601],
  [1747,33601],
  [293,653,787,829,1201,2683,3391,6563],
  [6199],
  [293,1873],
  [443,33601],
  [307,1223,1913,6563],
  [947],
  [197,239,421],
  [521,859],
  [829,859],
  [307,1223,6563],
  [409,1223,2341,6563],
  [149,307,6563],
  [521,829,859],
  [419],
  [419,1091],
  [829,859,6563],
  [293,6563],
  [521,1091],
  [379,8233],
  [167,191,521],
  [167,3391,6563],
  [107,167,409,647,1223,1567,2707,3037,3089,6563,15683,25097],
  [421,647,20897,25097],
  [421,647,14533,20897,25097,27617,46337],
  [421,647,20897,25097,27617,95189],
  [421,3571,25097],
  [1423,4903,9349],
  [167,1873,6563],
  [997],
  [997,1213,1493,3727],
  [3727],
  [191,521],
  [379,1213],
  [167,521],
  [191,421],
  [1567,21407,25097],
  [257,1061],
  [257,1061,3019,16699],
  [3019,16699],
  [3019,16699,33601],
  [3019,16699,20149,33601],
  [3019,20897,33601],
  [16699,20149],
  [16699,33601],
  [16699,33601,38543],
  [33601,38543],
  [38543],
  [3019,5381,16699],
  [937,5381,6091,16699,19571,20149,33601],
  [16699],
  [6091,16699,33601],
  [1621,6091,16699,19571,33601,38543],
  [1097,33601,38543],
  [1097,33601],
  [3019,11003,16699],
  [5381,16699],
  [11003,16699],
  [11003,16699,38543],
  [257],
  [257,16699],
  [2801],
  [149,199,769,1283,2801,3019,5381,6091,21323],
  [149,199,769,1283,2801,5381,6091,21323],
  [149,199,769,6091,21323],
  [1283,2801,5381],
  [199,271,769,1283,2801,5381,6091,20149,21323,33601],
  [199,33601],
  [829,3019],
  [631,829],
  [631,653],
  [631,38543],
  [3019,5381,6091],
  [3019,20149,33601],
  [937,5381,6091,20149,33601],
  [5381],
  [20149,33601],
  [6091,11003],
  [3019],
  [1061],
  [563],
  [563,1657],
  [563,1657,2843],
  [1657,2843],
  [1657],
  [4259],
  [239,509,3517],
  [239,3517],
  [199,239,3517,33601],
  [389,1061],
  [239,257,509,3517],
  [239,257,3517,16699],
  [239,509],
  [239,421],
  [179,241,2053],
  [179,241,2053,2731,3011,13267],
  [197,12433,13267],
  [107,179,241],
  [179,2053],
  [179,241,2053,2731],
  [20897,28627],
  [13267],
  [1301],
  [197,241,463,2731,3011,12433,13267],
  [149,10771],
  [149,239],
  [149,239,313,28627],
  [149,1301],
  [149,13267],
  [2731],
  [241,2731,3011,13267],
  [107,179,1213],
  [107,241],
  [743],
  [241,2053],
  [197,199,241,2053],
  [197,241],
  [107,3517],
  [107,251,3701],
  [179,563],
  [13613],
  [179,241,563],
  [241,3019],
  [1187],
  [887,1187],
  [1187,33601],
  [167,829,859,1873],
  [107,167,269,307,829,6563],
  [21407,126337],
  [947,21407],
  [199,947,21407,25097,35747],
  [199,947,21407,25097,35747,114769],
  [199,21407,25097,35747],
  [199,281,947,21407],
  [199,281,21407],
  [971,1201,25097],
  [107,1873],
  [167,1873],
  [1213,3701],
  [167,191,241],
  [149,2137,8123,17291,25097],
  [281,307],
  [281,307,1091],
  [149,269,293,8123,25097],
  [149,269,281,293,7253,17291,25097],
  [3547],
  [2137,3701],
  [167,241,859],
  [167,829],
  [1019,1091,2027],
  [2027],
  [1213,1571,2027],
  [1571,2027],
  [1259,2027],
  [1019,1091],
  [619,677,1091,4937],
  [83857],
  [419,3547],
  [619,4937],
  [677,1091,1489,20897],
  [20897],
  [8233,18719,20897],
  [18583,18719,20897],
  [379,3547],
  [269,1091],
  [2927],
  [191,317,421],
  [167,191,241,317,859,1873],
  [3701,3727],
  [167,179],
  [1181,1213],
  [179,269],
  [251,1657,2843],
  [251,1259,2843],
  [2843],
  [191,2843],
  [1259,2843],
  [3389,3517],
  [15731,20897],
  [191,15731,18583,18719,20897],
  [191,18583,20897],
  [251,383,859,1213,10223],
  [383,10223],
  [383,509,3517],
  [383,3517,10223],
  [10223],
  [251,1213,1619],
  [251,1181,1213,6961],
  [677,1181,1213,1307,2927,6961],
  [587,1307,2927],
  [149,271,587,677,1307,1511,2927,44917,148303],
  [1511],
  [587,677,1307,2927],
  [677,2927],
  [677,1181,1213,1307,6961],
  [149,271,587,677,1307,1607,2131,3041,4889,18719,148303],
  [587,58099],
  [271,587,1307],
  [149,271,587,1307,1511,1607,2131,18719,148303],
  [1511,18719,148303],
  [271,587,677,1307],
  [677],
  [1181,1213,3389],
  [509,1213,3517],
  [1181,1213,3517],
  [197,239],
  [557],
  [557,5381,5879,6091,12539],
  [191,317,1277,3413],
  [1277,2707,3413],
  [317,347],
  [1867],
  [503],
  [179,1303],
  [179,277,347,809,3229,15451,16453,20333,20897,26177,28961,38377,41357,93103,102533,192601,1074299],
  [251,20333,31013,93103],
  [167,191,197,421],
  [257,389],
  [641],
  [269,641],
  [769],
  [983,2503],
  [6229],
  [599,4253,6229],
  [569,3461,3673,4253,6229,25097],
  [419,58189],
  [419,3461,3673,58189],
  [3461,83857],
  [607,857,3461,3673,83857],
  [733,857,9377],
  [3461,3673,83857],
  [4253],
  [2341,6229],
  [6229,7121,9403],
  [4253,6229],
  [379,3461,3673,3877,4253,6229,25097],
  [379,647,3877,25097,29959],
  [379,3461,3673],
  [3461,3673],
  [3461],
  [857,3461,20897],
  [353,3461,3673,20897],
  [283,733,20897],
  [3461,3673,66089],
  [347,599,1571,4253,6229,6451],
  [347,4253,6451,25097],
  [647,3461,25097],
  [2341,6229,25097],
  [347,379,4253,6229,25097],
  [1789,6229],
  [569,1789,6229,25097,61129],
  [6229,7121,9403,21193,25097],
  [4253,6229,6451],
  [569,2341,6229,25097],
  [569,25097],
  [347,4253,6229],
  [197,3461,3673,4253,5179,6229,25097,66089],
  [197,449,857,2221,2887,3461,3673,5179,25097,99089],
  [2887],
  [3461,5179,25097],
  [4253,6451],
  [2341],
  [2341,25097],
  [1571,6229],
  [1163],
  [347,1259,4253,6229,6451],
  [3461,3673,4253,6229,25097],
  [3461,25097],
  [3461,3673,25097],
  [1163,4253,6229,6451],
  [983,1259],
  [1259,2503],
  [1013,1571,4253,6229],
  [641,6229],
  [1013,1163,4253],
  [1163,6229],
  [257,641],
  [257,977],
  [257,977,1181],
  [677,769,839,857,66697],
  [769,857,99089],
  [193,677,857,43133,99089],
  [3389],
  [827,977],
  [977,3301,3389],
  [977,3301,3389,15601],
  [827,977,3301],
  [569,8219],
  [569,1277,18719],
  [18719],
  [349,569,8219],
  [349,569,1511,8219],
  [1511,2297],
  [281,1511,2297],
  [619,2099],
  [193,619,8219],
  [8219,29959],
  [349,991,8219,9397,29959,77617],
  [193,8219,29959],
  [619,7121,9403,21193],
  [599,619],
  [107,193,269,349,401,409,571,599,619,673,677,773,1699,2153,2711,3673,3877,5171,8219,9007,9397,29959,35023,77617,109819,357611],
  [269,401,571,1511,5171,73523,118163,723263],
  [8923],
  [599],
  [9403],
  [619,3389,7121,9403],
  [619,3389],
  [3137],
  [619,3137],
  [619,1789],
  [1789],
  [61129],
  [107,269],
  [977,3137],
  [2473],
  [281,419,769,1733,6091,19571,21061,97973],
  [269,281,419,719,19571,97973],
  [419,719,2081,19571,89519,97973],
  [269,281,449,769,857,5591,9377,18719,59671,66697,83857,97973,99089],
  [269,281,769,2081,4973,7193,7949,9377,19571,21061,83857,97973],
  [449,997,2081,9377,12959,18719],
  [251,449,2441,9377,12959,18719,26627,173431],
  [449,8669,9377,304961],
  [463,769,857,1783,2081,5591,19571,21061,59671,83857,89519,97973],
  [269,281,419,769,5591,59671,66697,97973],
  [269,281,419,769,19571,21061,97973],
  [419,769,2081,4973,7193,19571,21061,89519,97973],
  [997,2081,89519,303469],
  [419,769,857,1783,5591,59671,89519,97973],
  [769,97973],
  [829,4253],
  [6229,7121,9403,25097],
  [3673,4253,5179,6229,25097],
  [3673,5179,25097],
  [3673,25097],
  [577,887,983,1367,2503],
  [577,887,1367,2503],
  [577,1367,2503],
  [257,641,6229],
  [257,6229],
  [257,983,2503],
  [257,337],
  [829,1367,3571],
  [179,199,487,647,769,1789,2927,25097,61129],
  [179,199,269,647,769,2927,20897,25097,60737,61129],
  [1213,4253,6451],
  [347,4253],
  [199,307],
  [257,1733,16699],
  [191,16699,97973],
  [281,389,16699],
  [281,389,16699,97973],
  [281,389,97973],
  [641,827],
  [257,641,827],
  [743,977,21841],
  [743,8627],
  [21841],
  [11351,21841],
  [743,21841],
  [1213,2731,6691],
  [6691],
  [443,6691],
  [821,2731],
  [821,2213],
  [821,21841],
  [239,21841],
  [6691,21407],
  [199,311],
  [257,271],
  [257,599],
  [9437],
  [3299],
  [599,9437],
  [599,9437,21841],
  [9437,12473],
  [967,9437],
  [257,2213],
  [199,557,641,643,683],
  [557,643,683],
  [313,683],
  [199,641],
  [281,283],
  [281,4327],
  [2399,3701],
  [643,3701],
  [643,3701,21841],
  [643,33601],
  [197,499,613,739,7817,20897,33601,53173],
  [197,613,739,7817],
  [2113],
  [107,643],
  [4129],
  [947,997],
  [313,457],
  [457],
  [257,349],
  [257,373],
  [257,313,457],
  [257,313,373],
  [317,1103],
  [107,317],
  [197,641],
  [197,641,673],
  [383,769,7027],
  [197,881],
  [271,337],
  [257,271,337,367,12583],
  [313,367,577,1129,12583],
  [107,367,577,677,12583],
  [577,677,32233],
  [107,193,577,677,12583],
  [107,577,677,12583],
  [577,677,883,1129,12583],
  [577,677,1129,5399],
  [577,1511,20333],
  [1511,20333],
  [577,677,1129],
  [577,12583],
  [337,487,1487,1619,3659],
  [487,1123,1171,2521,3659],
  [389,1171,2521,3911,4507,5333,18719,20897,169843],
  [5333,18719,20897],
  [3011],
  [367,20897],
  [487,1487,3659],
  [2729],
  [2729,7741,20897],
  [12583],
  [389,1229,12583],
  [1229,12583,14071,20897],
  [1229,12583,20897],
  [677,1229,20897],
  [389,1171,12583],
  [389],
  [4327],
  [4327,20897],
  [367,12583],
  [107,577,677,12583,15349],
  [313,1487,1619,3361,3659],
  [241,313,487,3361,3659],
  [241,21407],
  [149,241,389,1171,21407,26879,83063],
  [14071,21407],
  [2221,11927,14071,21407],
  [149,21407,83063],
  [167,379,1607,3659],
  [167,379,3659],
  [167,379,1171,3659,6571,7817,14713],
  [241,14713],
  [293,379],
  [293,14713],
  [14713],
  [167,379,487,3659,14713],
  [149,1171],
  [1171,20897,36979,83063],
  [36979],
  [20897,36979],
  [9293,20897,36979],
  [167,379,487,3659],
  [167,7817,14713],
  [367,379,439],
  [367,379,439,6571,7817,14713],
  [367,577,677,1063],
  [179,577,613,1063,9293,28627,32233,71261],
  [179,613,28627,33721,71261,162709],
  [613,24169,70901],
  [107,613,2053,7129,12853,33721,73523],
  [613,7129,33721,73523,1104119,1279661],
  [613,33721,70901],
  [24169,33721,73523,958289],
  [379,1487],
  [367,379],
  [367,379,14713,21841],
  [367,21841],
  [367,389,577,21841],
  [577,14071,28627],
  [577,1511,14071,28627],
  [1511,28627],
  [577,28627],
  [367,379,14713],
  [167,1607],
  [271,3361],
  [439,3361],
  [367,439,3361],
  [1619],
  [3361,3659],
  [313,3361,3659],
  [313,487,1171,3361,3659,21841],
  [241,313,1171,3361,21841],
  [3659],
  [293,3361],
  [241,293,439,3361],
  [313,439,3361,3659],
  [271,1607,1619],
  [379,3659],
  [293,379,439],
  [271,379,1607],
  [271,379],
  [3361],
  [367,3361],
  [167,3361,3659],
  [167,241,313,1171,3361,3659],
  [241,271],
  [241,271,541,587],
  [281,541,563,1823,3361,3659],
  [313,563,1823,1867,3361,3659],
  [241,313,1171,1823,1867,2521,3361,3623,3659,8819,21841],
  [241,1171,8819,21841,26879],
  [241,1777,21841],
  [241,421,21841],
  [313,1171,1823,1867,3361,3623,3659,8819],
  [241,313,1171,3361,3659],
  [313,563,1823,3361,3659],
  [241,313,1823,3361,3623,3659,8819],
  [271,587],
  [271,587,1607,3659],
  [293,379,587,839],
  [293,379,839,8263,14713],
  [379,2213,3659],
  [379,839,2213,3659],
  [379,839,1171,2213,3659,14713],
  [839,1171],
  [379,839,3659],
  [199,743],
  [631],
  [787],
  [241,2617,5693],
  [241,1663,2551,2617],
  [991,1663,2551,2617],
  [857,991,1571,1663],
  [857,1571],
  [857,1571,1663],
  [857,991,1571,8641],
  [107,8641],
  [509,2617],
  [509,751,2551,2617],
  [509,751,2617],
  [241,2617],
  [241,1663,2617],
  [241,383],
  [241,743],
  [149,241,347,743],
  [149,347],
  [241,347,743,20231],
  [347,3539],
  [27953],
  [1399],
  [3539],
  [317,3539,5059,33601],
  [317,1129,3539,5059,33601],
  [5059,67559],
  [241,701],
  [191,743],
  [653,683],
  [653],
  [683],
  [7841,53197],
  [53197],
  [257,547],
  [167,827],
  [241,251,541,547,1279],
  [251,541,1279,2543],
  [2543,3163,5381,6091],
  [251,269,317,409,593,887,937,2131,4091,4987,5381,6091,19571],
  [373,653,19571,102539],
  [653,4091,28547,102539],
  [28547],
  [409,5381,6091],
  [3163,5903],
  [4987,9679],
  [3529,9679],
  [241,5381,6091],
  [439],
  [1493,5381,6091],
  [7349],
  [1493,3163,4987],
  [3163],
  [9277],
  [14447],
  [6829],
  [839,4951,6829],
  [251,541],
  [439,5381,6091],
  [439,6091,19571,33601],
  [439,20149,33601],
  [257,347],
  [5279,33601],
  [983,1571,2503],
  [1571,2503],
  [607,1571,2503],
  [1571,1789],
  [1571,6451],
  [167,269,641,827],
  [769,827,857,3343,42293],
  [433,857,42293],
  [2099],
  [1789,2531,3389],
  [457,547],
  [199,643],
  [199,643,2213],
  [643,4253],
  [2399],
  [2399,4253],
  [643,3947,4253,21841],
  [4253,21841],
  [2399,2731],
  [199,487,643,743],
  [313,617,1033,6247,15541,20357],
  [8069,15541],
  [8069,11393],
  [839,8069,11393],
  [8069],
  [313,557,617,643],
  [313,617],
  [239,337],
  [643,1103,5927],
  [643,659,691,1301,5927,7841,53197],
  [659,691,1301,7841,53197],
  [659,683,691,53197],
  [7841],
  [149,191,1103],
  [191,1103],
  [179,1103]]⟩

private def s18 : State := (524221,0,19342813113834066795298816,{191,1117,1471,131071,149503,524221})
private def t18 : Trace :=
  .node z0 5 31 3 20 0 [5,1] [(19,0,0,.node 853388 5 31 8 152 1 [18,37,150] [(9,0,2,row68 z4 0 [(1,0,32,.full),
  (5,0,4,.node z5 5 31 5 194 0 [13,4,8] [(13,0,2,.node z44 5 31 5 96 2 [7,17] [(5,0,8,row1 73203584 2 [(1,0,32,.full),
  (3,0,16,.full),
  (7,0,8,row49 400504844 2 [(2,0,5,row34 400504844 3 [])])]),
  (1,0,64,row6 z6 2 [(3,0,32,.node 73203584 15 31 3 130 4 [5,2] [(7,0,16,.full)])])]),
  (5,0,16,.node 17981504 5 31 2 96 5 [1,2] [(6,0,3,row3 z6 6 [(3,0,8,row9 73203584 6 [(7,0,4,row6 585628664 7 [(3,0,32,row6 585628664 8 [])])])])])])]),
  (2,0,3,.node z3 5 31 3 38 0 [2,3,1] [(1,0,16,row0 z7 9 [(5,0,2,.full),
  (13,0,1,.full),
  (9,0,2,row9 z7 9 [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n18 : Good 21 s18 :=
  sound (known := []) (table := divisorTable) (t := t18) (by decide +kernel) none_proven

private def s8 : State := (191,0,1073741824,{13,23,43,73,191})
private def t8 : Trace :=
  .node 1472 5 13 5 26 0 [17,5,3] [(4,0,2,.full),
  (1,0,5,.node 1472 5 13 1 4 0 [1] [(6,0,1,row12 9344 0 [(13,0,0,.node z2 15 19 4 42 0 [7,2,6] [(7,0,1,.full),
  (1,0,16,.full),
  (17,0,0,.node 223088 15 19 4 106 0 [2,3,9,1] [(11,0,1,.node z13 40 19 7 60 0 [62,4,49,9] [(5,0,8,row2 z0 0 [(1,0,32,.boundary),
  (19,0,0,.node z0 40 31 7 156 0 [70,5,10,39] [])])]),
  (4,0,3,.node z13 5 19 3 10 0 [3,2] [(5,0,4,.node z16 40 19 4 14 0 [12,1,2] [(1,0,16,row1 z0 0 [(19,0,0,.node z0 15 31 6 78 0 [33,3,5,19] [])])])])])]),
  (7,0,1,row12 9344 0 [])])]),
  (6,0,2,.node 1664 5 13 4 14 0 [3,5,3] [(7,0,1,row28 z15 0 [(7,0,1,.node z15 5 17 2 2 0 [3] [(13,0,0,row13 z10 0 [(7,0,1,.node z10 40 17 6 42 0 [8,3,47] [(1,0,16,.full)]),
  (1,0,32,row13 z10 0 [])])]),
  (1,0,3,row38 z15 0 [(13,0,0,.node 12554 15 17 5 32 0 [29] [(1,0,8,row38 z10 0 [(1,0,8,row7 z2 0 [(17,0,0,row98 z2 0 [])])])])]),
  (13,0,0,.node z15 15 17 4 68 0 [7,7] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8 : Good 28 s8 :=
  sound (known := [(21,s18)]) (table := divisorTable) (t := t8) (by decide +kernel) (add_proven n18 none_proven)

private def s134 : State := (9343,0,562949953421312,{13,257,367,8191,9343})
private def t134 : Trace :=
  .node 16448 5 17 2 6 0 [2,1] [(5,0,4,.node z2 5 19 3 12 10 [3,3] [(1,0,4,.full),
  (6,0,2,.full),
  (17,0,0,.node z13 15 19 4 76 10 [10,3,1] [(5,0,4,.node 263168 5 19 1 64 0 [1] [(10,0,2,.node 263168 40 19 5 48 11 [4,25] [])])])]),
  (1,0,8,.node 38168 5 17 2 6 0 [1,1] [(6,0,2,.full),
  (3,0,5,row11 z2 0 [(1,0,8,row7 263168 12 [(17,0,0,.node z0 15 31 6 58 13 [9,6,15,32] [(10,0,1,.full),
  (19,0,0,.full)]),
  (10,0,1,row0 z0 14 [(19,0,0,row6 z0 14 [])])]),
  (17,0,0,.node z2 15 19 4 34 0 [13,1] [])])]),
  (6,0,2,row113 38168 0 [(3,0,3,row11 z2 0 [(1,0,8,row114 z13 12 [(17,0,0,row63 z9 12 [(5,0,1,.full),
  (19,0,0,.full),
  (7,0,1,row5 9770624 0 [(1,0,16,.full),
  (5,0,8,.full),
  (7,0,4,row3 9770624 0 [])])]),
  (5,0,1,row0 z0 12 [(1,0,8,row0 z0 12 [(19,0,0,row30 z3 12 [(1,0,16,row0 9770624 0 [(7,0,4,row0 9770624 0 [])])])]),
  (19,0,0,row6 z0 12 [])])]),
  (17,0,0,.node z2 15 19 3 34 0 [6,1] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n134 : Good 25 s134 :=
  sound (known := []) (table := divisorTable) (t := t134) (by decide +kernel) none_proven

private def s62 : State := (367,0,536870912,{13,73,257,367})
private def t62 : Trace :=
  .node z15 15 17 6 28 0 [26,15,21] [(1,0,8,.full),
  (7,0,1,.full),
  (4,0,4,.node 32888 5 17 2 6 0 [2,1] [(3,0,3,.full),
  (13,0,0,.full),
  (1,0,8,.full),
  (7,0,2,.full),
  (5,0,4,row7 z74 15 [(5,0,3,.full),
  (3,0,4,.full),
  (17,0,0,row39 z0 15 [(11,0,2,.full),
  (19,0,0,.node z75 5 31 6 34 16 [25,23] [(1,0,32,.full),
  (1,0,10,.full),
  (5,0,16,.full),
  (3,0,17,.full),
  (5,0,32,.full),
  (1,0,11,row0 z7 17 [(9,0,2,.full)]),
  (19,0,2,row55 z7 18 [(9,0,8,row115 109051904 18 [(9,0,5,.node 4310687714 5 57 11 2 19 [1483] [(1,0,16,.full),
  (3,0,8,.full),
  (31,0,0,.full),
  (1,0,3,.full)]),
  (23,0,1,row0 z12 20 [(3,0,16,.node z12 15 31 4 2 21 [9] [])])])])])]),
  (11,0,2,row0 z0 15 [(19,0,0,row6 z3 15 [(1,0,16,.node 15548312 5 31 5 2 22 [21] [(3,0,9,.full)])])])]),
  (5,0,3,row32 32888 0 [(3,0,2,row12 60734 0 [(1,0,2,row7 z2 0 [(17,0,0,.node z2 15 19 1 16 0 [1] [])])])]),
  (3,0,8,row28 38168 0 [(3,0,5,row13 76334 0 [(1,0,4,row11 z2 0 [(17,0,0,.node z2 5 19 4 2 12 [11] [])])])])]),
  (3,0,3,row116 z45 0 [(13,0,0,.node 16448 5 17 3 26 0 [1,4,1] [(5,0,2,.full),
  (1,0,8,.node z2 5 19 3 10 0 [3,3] [(6,0,1,.full),
  (3,0,4,.node 263168 15 19 0 0 23 [] [(1,0,8,.full),
  (17,0,0,.full),
  (10,0,1,row0 z0 11 [(19,0,0,row6 z3 11 [(1,0,16,.full)])])]),
  (17,0,0,.node 242912 5 19 6 2 0 [41] [(5,0,4,row7 263168 0 [(10,0,1,.node 263168 15 19 1 8 11 [1] [])])])]),
  (6,0,1,.node z2 5 19 3 12 0 [3,3] [(3,0,2,row2 z0 0 [(1,0,8,.full),
  (17,0,0,.full),
  (5,0,2,row0 z0 0 [(1,0,8,row0 z0 0 [(19,0,0,.full)]),
  (19,0,0,row6 z3 0 [(1,0,16,row0 160699744 24 [])])]),
  (19,0,0,row39 z0 0 [])]),
  (17,0,0,.node 242912 5 19 3 8 0 [5] [(5,0,2,row37 z13 0 [(5,0,2,row7 z16 0 [(1,0,16,.node z16 40 19 3 8 12 [5] [])])])])])]),
  (5,0,2,.node z45 40 17 7 6 0 [91,35] [])]),
  (13,0,0,.node z10 5 17 2 10 0 [1,2] [(7,0,2,.boundary),
  (5,0,8,.node 16448 5 17 2 6 0 [2,1] [(1,0,8,row117 30368 0 [(6,0,4,row7 427622 0 [(5,0,3,.full),
  (17,0,0,row18 2401262 25 [(11,0,2,.full),
  (1,0,17,.full),
  (19,0,0,.full),
  (1,0,6,.node 1714478 5 31 5 22 0 [8,3,16] []),
  (1,0,18,.node 2401262 5 31 8 56 0 [17,93,113] [])]),
  (11,0,2,row0 z0 25 [(1,0,9,.full),
  (19,0,0,.node 6841952 5 31 4 74 25 [4,3,5] [(1,0,32,.full),
  (5,0,9,row2 z5 0 [(5,0,8,.node z5 5 31 4 4 0 [11] [])])])]),
  (1,0,17,row5 z0 0 [(19,0,0,.node z0 5 31 4 50 0 [2,7,5] [])])]),
  (5,0,3,row13 60734 0 [(1,0,8,row11 z2 0 [(17,0,0,.node z2 40 19 6 34 26 [58,3] [])])])]),
  (6,0,4,row117 30368 0 [(5,0,3,row13 60734 0 [(1,0,8,row11 z2 0 [(17,0,0,.node z2 15 19 6 34 0 [53,3] [])])])])]),
  (1,0,16,.node z10 15 17 5 14 0 [11,2,17] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n62 : Good 27 s62 :=
  sound (known := [(25,s134)]) (table := divisorTable) (t := t62) (by decide +kernel) (add_proven n134 none_proven)

private def s225 : State := (1048573,0,37778931862957161709568,{13,383,733,12553,131071,1048573})
private def t225 : Trace :=
  row64 1606784 27 [(3,0,9,row20 z4 27 [(12,0,1,.full),
  (5,0,4,.node 25100288 5 31 4 48 0 [7,6] [(16,0,1,row6 41776352 0 [(3,0,8,.node 41776352 5 31 3 18 0 [1,5] [(5,0,4,row1 83552702 0 [(1,0,4,row40 384303104 0 [(1,0,8,.full),
  (19,0,1,row56 384303104 0 [])]),
  (1,0,16,row15 167105402 0 [(1,0,16,row24 334210802 0 [(1,0,16,.node 334210802 15 31 7 22 0 [78,14,29] [])])])])]),
  (5,0,4,row6 z56 0 [(1,0,8,.node z56 15 31 3 18 0 [1,6] [])])])])]),
  (12,0,2,.node 1606784 15 31 4 82 28 [1,12,1] [(7,0,4,.full)]),
  (7,0,8,.node 1606784 15 31 6 22 0 [2,11,45] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n225 : Good 21 s225 :=
  sound (known := []) (table := divisorTable) (t := t225) (by decide +kernel) none_proven

private def s288 : State := (262111,0,18446744073709551616,{43,383,9343,76231,262111})
private def t288 : Trace :=
  row50 z0 0 [(4,0,3,row0 z0 29 [(1,0,4,.full),
  (19,0,0,.full)]),
  (1,0,16,.node z0 15 31 8 6 30 [156,83] [(19,0,0,.node z32 5 31 3 70 30 [3,1,1] [(1,0,5,.full),
  (1,0,32,.full),
  (12,0,2,row9 z5 31 [(5,0,3,row0 z55 32 [(5,0,4,.full),
  (5,0,8,.full)]),
  (5,0,16,row26 z55 32 [(5,0,16,row0 z81 33 [(9,0,3,row4 z1 34 [(31,0,0,row10 z111 34 [(19,0,2,row10 z111 0 [])])]),
  (15,0,2,row23 z81 35 [])])])])])]),
  (19,0,0,.node 803498 5 31 8 68 0 [79,121] [(1,0,5,row21 z3 30 [(1,0,8,row1 z32 30 [(12,0,1,.full)])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n288 : Good 22 s288 :=
  sound (known := []) (table := divisorTable) (t := t288) (by decide +kernel) none_proven

private def s343 : State := (2096893,0,324518553658426726783156020576256,{13,43,733,9343,98047,131071,524287,2096893})
private def t343 : Trace :=
  .node 10196888 15 31 5 198 36 [9,10,2,9] [(5,0,32,.node z6 5 31 3 30 37 [2,2,1,1] [(13,0,3,.full),
  (3,0,17,.full),
  (5,0,10,.full),
  (5,0,32,.node 436204184 15 31 4 6 38 [5,9] [(3,0,64,.full),
  (17,0,3,.full),
  (23,0,1,.full),
  (5,0,18,.full),
  (9,0,10,row84 z1 39 [(15,0,3,.full),
  (19,0,2,.full),
  (3,0,17,.full),
  (3,0,33,row8 z1 40 [(31,0,0,.full)]),
  (31,0,0,.node z1 15 56 5 38 40 [19,8,1] [])]),
  (5,0,12,row8 z1 41 [(3,0,17,.full),
  (7,0,6,.full),
  (3,0,33,row4 z1 42 [(31,0,0,row88 z1 42 [])]),
  (31,0,0,row118 z1 43 [])]),
  (15,0,8,.node 1744827032 5 31 3 2 44 [3] [(15,0,5,.full),
  (19,0,4,.full),
  (3,0,33,.node 3489633464 5 56 3 6 45 [1,4] [(7,0,5,.full),
  (15,0,3,.full),
  (31,0,0,.full),
  (3,0,64,.full)]),
  (7,0,10,.node z1 5 56 2 12 46 [1,1] [(3,0,17,.node 12296180552 5 58 1 8 47 [1] [(31,0,0,.full),
  (3,0,3,row10 z103 48 [(15,0,1,.full)])]),
  (31,0,0,.node 12296180552 5 58 4 22 46 [7,4,1] [(3,0,6,.node 12296180552 5 58 3 6 0 [3,1] [])])]),
  (15,0,6,.node 1744827032 15 31 4 2 49 [5] [(3,0,17,row4 z1 50 [(31,0,0,row4 z1 50 [])])]),
  (3,0,65,.node 1744827032 15 31 1 4 51 [1] [])]),
  (15,0,5,row0 539650688 52 [(7,0,5,row4 z1 53 [(31,0,0,row22 z1 54 [])])]),
  (19,0,4,row99 539650688 55 [(3,0,33,.node z1 5 56 1 128 56 [1] [(7,0,5,.full),
  (31,0,0,row4 3489633464 57 [(3,0,64,row8 3489633464 58 [])])]),
  (7,0,10,row8 z1 59 [(3,0,17,row4 z1 60 [(31,0,0,row4 z1 60 [])]),
  (31,0,0,row8 z1 60 [])])]),
  (3,0,65,.node 539650688 15 31 4 130 61 [10,3] [(7,0,9,row22 z1 60 [(31,0,0,row22 z1 60 [])])])]),
  (3,0,128,.node 109051904 5 31 4 28 62 [7,3,2] [(17,0,3,.node 73269248 15 31 4 198 0 [3,4,1,7] []),
  (23,0,1,.node 109051904 40 31 10 142 63 [637,144,170,50] [])])]),
  (13,0,3,row41 z5 0 [(5,0,16,row26 z7 0 [(9,0,8,.node z81 5 31 4 130 0 [6,5] [(5,0,3,row34 219149408 64 []),
  (15,0,2,.node z81 40 31 6 66 50 [35,26] [])])])]),
  (3,0,17,.node 12855968 5 31 7 176 65 [12,49,41] [(5,0,5,.node z5 5 31 4 36 0 [3,9] [(5,0,4,row2 20393774 0 [(1,0,8,row1 z7 0 [(9,0,2,.node 384303104 15 31 6 64 66 [55] [(19,0,1,row23 z12 66 [(3,0,16,.full)])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n343 : Good 19 s343 :=
  sound (known := []) (table := divisorTable) (t := t343) (by decide +kernel) none_proven

private def s316 : State := (98047,0,18446744073709551616,{13,43,733,8191,9343,98047})
private def t316 : Trace :=
  .node z13 5 19 4 20 67 [3,5] [(17,0,0,.node 803498 40 31 8 150 68 [23,85,119,21] [(3,0,6,.full),
  (5,0,8,.full),
  (19,0,0,.node z3 5 31 2 386 69 [1,1,1] [(1,0,18,row119 z4 70 [(3,0,5,.full),
  (7,0,4,.full),
  (1,0,32,.full),
  (5,0,16,.node 10196888 5 31 2 160 0 [2,1] [(3,0,9,.node z5 5 31 4 96 0 [5,7] [(5,0,4,row5 20393774 0 [(1,0,16,row1 z6 0 [(3,0,8,row115 z6 0 [])])])])])]),
  (1,0,7,row6 z4 0 [(7,0,1,.full),
  (1,0,16,.full),
  (5,0,8,row120 z4 0 [])]),
  (3,0,9,row18 z4 71 [(5,0,3,.full),
  (1,0,32,.full),
  (5,0,16,.node z4 5 31 5 162 72 [9,9,5] [])]),
  (5,0,6,.node z3 15 31 6 226 73 [17,31,8,4] [(7,0,2,.full),
  (1,0,32,.full)]),
  (7,0,8,.node z8 15 31 4 198 74 [4,2,7,2] [(1,0,64,.full),
  (1,0,128,.boundary)]),
  (1,0,128,.node z3 15 31 5 134 74 [9,5,15] [])]),
  (1,0,18,.node 803498 15 31 6 42 70 [4,47,9] [])]),
  (3,0,6,row2 z0 1 [(5,0,2,row0 z0 75 [(1,0,16,row5 z0 75 [(19,0,0,.full)]),
  (19,0,0,row15 z3 75 [(1,0,32,.node z3 5 31 4 18 75 [5,5] [])])]),
  (19,0,0,row68 z0 1 [])]),
  (5,0,8,.node z16 15 19 4 4 76 [11] [(1,0,32,row2 z0 27 [(19,0,0,.node z0 5 31 5 132 70 [13,11] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n316 : Good 23 s316 :=
  sound (known := [(19,s343)]) (table := divisorTable) (t := t316) (by decide +kernel) (add_proven n343 none_proven)

private def s247 : State := (9343,0,72057594037927936,{13,43,383,733,8191,9343})
private def t247 : Trace :=
  .node z2 5 19 4 36 10 [4,7] [(1,0,16,.full),
  (7,0,3,row16 z0 77 [(8,0,1,.full),
  (17,0,0,.full),
  (5,0,4,row1 z0 77 [(1,0,16,row21 z0 77 [(19,0,0,.full)]),
  (19,0,0,row1 z3 77 [(1,0,32,row1 z32 77 [(12,0,1,.node z32 5 31 3 64 78 [3] [])])])]),
  (19,0,0,.node z0 5 31 4 74 77 [3,5,4] [])]),
  (3,0,9,row89 z0 0 [(8,0,2,.full),
  (17,0,0,.node z32 15 31 6 70 30 [23,7,29] [(1,0,16,.full),
  (5,0,4,.full),
  (4,0,3,.full),
  (19,0,0,.full),
  (1,0,9,.full),
  (7,0,4,.full),
  (12,0,2,.node 45083264 5 31 2 96 79 [1,2] [(5,0,16,.full),
  (5,0,5,row0 z7 32 [(5,0,8,.full),
  (9,0,4,.full)]),
  (7,0,3,.node 45083264 5 31 4 26 32 [2,5,7] [])])]),
  (1,0,16,row2 z9 80 [(5,0,4,.full),
  (4,0,3,.full),
  (19,0,0,.full),
  (1,0,9,row16 z32 80 [(7,0,2,.full),
  (12,0,1,.full)]),
  (7,0,4,.node z8 5 31 3 22 80 [3,1,1] [(12,0,2,row42 12855968 80 [(1,0,8,.full),
  (5,0,3,.node 12855968 5 31 5 10 0 [19,7] [])]),
  (1,0,16,row85 4216064 80 [(8,0,3,row5 19515008 80 [(7,0,2,.node 19515008 5 31 2 8 0 [3] [])])])])]),
  (5,0,4,.boundary),
  (4,0,3,row1 z0 81 [(19,0,0,row6 z9 81 [(7,0,1,row6 z3 29 [(1,0,8,row0 z8 29 [(1,0,8,row0 z8 29 [])])])])]),
  (19,0,0,.node z0 5 31 4 78 0 [3,2,5,3] [])]),
  (8,0,4,.boundary),
  (17,0,0,.node z13 15 19 5 172 67 [15,3,7,2] [(3,0,10,.node z13 5 19 12 12 1 [707,1511] [(5,0,4,row2 z0 1 [(1,0,32,row41 z0 1 [(19,0,0,.node z3 5 31 3 52 1 [3,2,1] [(1,0,64,row136 z32 1 [(12,0,2,.node z32 15 31 5 154 1 [1,17,9,2] [])])])]),
  (19,0,0,.node z0 5 31 3 148 1 [2,1,3] [])])]),
  (5,0,16,.node z16 5 19 2 12 82 [1,1] [(4,0,6,.node z16 15 19 5 16 83 [11] [(1,0,16,row5 z0 83 [(19,0,0,.node z0 5 31 5 144 83 [5,18] [])])]),
  (1,0,64,.node z16 40 19 6 76 27 [34,18,7] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n247 : Good 24 s247 :=
  sound (known := [(22,s288),(23,s316)]) (table := divisorTable) (t := t247) (by decide +kernel) (add_proven n288 (add_proven n316 none_proven))

private def s445 : State := (131071,0,2361183241434822606848,{13,383,733,16381,50221,131071})
private def t445 : Trace :=
  .node z11 5 31 3 102 84 [2,2,1,2] [(19,0,0,.full),
  (12,0,2,.full),
  (5,0,32,.full),
  (3,0,33,.node 100382768 5 31 4 20 0 [5,7] [(16,0,1,.full),
  (11,0,4,.full),
  (2,0,9,.node 1744817024 15 31 2 16 0 [3] [(19,0,1,.full),
  (3,0,8,row4 z1 85 [(1,0,8,.full),
  (7,0,4,row10 676229818945 86 [(31,0,0,.full)]),
  (31,0,0,row4 z1 85 [])]),
  (7,0,4,row25 z1 0 [(31,0,0,row25 z1 87 [])])]),
  (4,0,5,row3 411410432 0 [(19,0,1,.node 411410432 15 31 4 6 0 [3,11] [(13,0,1,.node 3291283448 5 56 4 16 85 [11] [(1,0,8,.full),
  (7,0,1,.full),
  (31,0,0,.full),
  (3,0,8,.full)])]),
  (13,0,2,.node 822820862 15 31 3 20 0 [4,3] [(1,0,8,row23 1744817024 85 [(7,0,2,row4 z1 87 [(31,0,0,row4 z1 87 [])])])])])]),
  (12,0,3,.node z11 5 31 5 26 0 [3,5,17] [(11,0,2,row33 384303104 0 [(9,0,4,.full),
  (19,0,1,.node 384303104 15 31 6 2 88 [57] [])])]),
  (16,0,2,.node z56 5 31 5 54 0 [8,3,4,13] [(7,0,5,.node z7 40 31 5 6 89 [12,19] [(1,0,8,.full),
  (9,0,4,.full)]),
  (11,0,4,.node 109051904 5 31 4 14 90 [4,4,5] [(1,0,16,.full),
  (9,0,8,row1 z12 90 [(23,0,1,.full),
  (15,0,3,row8 z1 91 [(13,0,1,.full),
  (3,0,8,.full),
  (31,0,0,.node z1 5 56 5 34 92 [19,4] [])]),
  (19,0,2,row86 z1 93 [(13,0,2,.full),
  (3,0,16,.full),
  (31,0,0,row86 z1 93 [])]),
  (13,0,4,.node z1 5 56 2 66 94 [1,1] [(3,0,16,.full),
  (1,0,32,row8 2610429848 94 [(31,0,0,.full),
  (3,0,5,row10 83533755104 95 [(5,0,16,.node 83533755104 5 61 1 8 96 [1] [])])]),
  (31,0,0,.node z1 5 56 5 66 93 [13,11] [])]),
  (3,0,32,row90 z1 0 [(31,0,0,.node z1 5 56 2 14 93 [1,1,1] [])])]),
  (23,0,1,row33 384303104 97 [(19,0,1,.node 384303104 15 31 6 2 97 [57] [])])]),
  (1,0,32,.node z7 5 31 4 22 90 [7,2,4] [(9,0,16,.node 312246272 15 31 5 84 98 [9,13,7] [(23,0,1,row2 z12 97 [(19,0,1,.node 1645340402 5 31 2 4 99 [1] [(13,0,2,.full),
  (3,0,8,.node z1 15 56 3 4 100 [7] [(1,0,3,.full),
  (31,0,0,.full)]),
  (1,0,3,row23 1645340402 101 [])]),
  (13,0,4,.node 822820862 15 31 1 64 100 [1] [(3,0,8,.node z1 40 56 4 32 102 [15] [(1,0,16,.full),
  (31,0,0,row10 2412510767384 103 [(3,0,16,.full),
  (5,0,16,.full),
  (3,0,17,row10 2412510767384 0 [])])]),
  (1,0,32,row4 z1 100 [(31,0,0,row4 z1 104 [])])]),
  (3,0,16,.node z12 40 31 4 12 100 [12,3] [])]),
  (15,0,3,.node 312246272 15 31 4 20 105 [9,5] [])])])]),
  (7,0,9,.node 27257984 5 31 5 30 106 [9,3,4,13] []),
  (11,0,8,.node z11 5 31 5 62 90 [7,7,2,3,11] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n445 : Good 21 s445 :=
  sound (known := []) (table := divisorTable) (t := t445) (by decide +kernel) none_proven

private def s440 : State := (16381,0,1125899906842624,{13,43,73,383,733,16381})
private def t440 : Trace :=
  .node 76232 5 17 3 28 0 [1,2,3] [(3,0,6,.node z40 15 17 1 4 27 [1] [(1,0,16,row121 z2 107 [(3,0,5,.full),
  (8,0,2,.full),
  (17,0,0,.boundary)]),
  (3,0,5,row7 152462 0 [(8,0,1,row0 z0 0 [(17,0,0,.full),
  (1,0,4,.full),
  (19,0,0,row34 z0 0 [])]),
  (17,0,0,.node 152462 40 19 3 34 30 [5,2] [(1,0,8,row69 z4 80 [(19,0,0,.full),
  (12,0,1,.full),
  (5,0,8,.node z11 5 31 3 42 108 [1,1,4] [(7,0,8,row27 z6 109 [(16,0,1,.full),
  (11,0,2,row0 205709312 109 [(3,0,4,.full),
  (13,0,2,.full)]),
  (3,0,8,row6 822686582 109 [(4,0,3,.full),
  (13,0,4,.full),
  (1,0,6,.node 822686582 40 31 4 8 110 [15] [])])]),
  (16,0,1,.node z6 5 31 6 36 111 [10,41] [(11,0,1,row21 z56 111 [(3,0,4,.full),
  (1,0,8,.full)]),
  (3,0,8,.node z56 5 31 3 36 111 [5,1] [(1,0,8,.full)])]),
  (11,0,2,.node z11 15 31 13 22 111 [660,949,6231] [])])])]),
  (1,0,8,.node 152462 5 19 4 2 0 [5] [])]),
  (8,0,2,row7 z2 0 [(17,0,0,row7 z2 27 [])])]),
  (5,0,5,.node z40 5 17 2 2 0 [1] [(1,0,16,row11 z2 0 [(8,0,2,row114 252152 112 [(17,0,0,row71 5223038 113 [(3,0,3,.full),
  (19,0,0,.full),
  (5,0,3,.full),
  (5,0,32,.full),
  (1,0,9,.node z11 5 31 3 18 0 [1,5] [(11,0,2,.node z7 40 31 4 2 114 [15] [(9,0,4,.full)])])]),
  (3,0,3,row0 z0 1 [(19,0,0,.node z0 5 31 5 48 115 [3,22] [])])]),
  (17,0,0,.node 263504 5 19 2 6 27 [1,1] [(3,0,5,row1 z0 1 [(19,0,0,.node z0 5 31 3 82 1 [2,1,3] [])]),
  (4,0,3,.node 263504 15 19 1 16 116 [1] [])])]),
  (8,0,2,row11 z2 0 [(17,0,0,row11 z2 117 [])])]),
  (7,0,3,.node 71552 15 17 3 6 0 [2,5] []),
  (3,0,17,.node z40 5 17 3 38 0 [1,2,3] [(8,0,4,.node z40 40 17 6 22 0 [11,22,29] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n440 : Good 24 s440 :=
  sound (known := [(21,s445)]) (table := divisorTable) (t := t440) (by decide +kernel) (add_proven n445 none_proven)

private def s625 : State := (11743,0,4611686018427387904,{43,73,1531,1663,8191,11743})
private def t625 : Trace :=
  .node z10 5 17 4 14 0 [7,1,3] [(1,0,16,.node 25112 5 17 3 12 0 [1,3] [(3,0,3,row13 50222 0 [(5,0,1,row12 50222 118 [(1,0,8,row7 z2 119 [(17,0,0,row18 z0 119 [(19,0,0,row18 z3 0 [(1,0,64,.node 3405824 5 31 3 88 0 [1,1,3] [(11,0,1,.node 3405824 5 31 5 44 0 [3,3,17] [])])])])])]),
  (1,0,16,.node 50222 15 17 2 2 120 [3] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n625 : Good 23 s625 :=
  sound (known := []) (table := divisorTable) (t := t625) (by decide +kernel) none_proven

private def s643 : State := (60727,0,36893488147419103232,{367,5503,6121,8191,60727})
private def t643 : Trace :=
  .node z2 5 19 2 24 0 [1,2] [(1,0,16,.node z13 15 19 3 24 121 [4,3] [(17,0,0,.node 783488 5 31 3 80 122 [5,1] [(5,0,8,.full),
  (19,0,0,.node z3 5 31 3 200 122 [1,3,1] [(7,0,4,.full),
  (7,0,8,.node z4 15 31 9 122 123 [35,225,12,43,177] [(1,0,32,.full),
  (1,0,64,.full),
  (5,0,16,.node z98 5 31 7 18 124 [29,59] [(11,0,4,.full),
  (5,0,16,.full),
  (3,0,64,.full),
  (5,0,3,.full)])]),
  (1,0,64,.node z4 5 31 3 72 123 [4,1] [(5,0,32,.node 96195104 5 31 4 40 125 [4,7] [(11,0,4,.full),
  (3,0,64,.full),
  (5,0,3,.full),
  (5,0,9,.node 248735744 5 31 4 22 126 [3,4,4] [(11,0,4,.node 4311534464 5 57 1 16 127 [1] [(11,0,4,.full),
  (31,0,0,.full),
  (19,0,1,.full),
  (19,0,2,.full),
  (7,0,3,.full)])])])])]),
  (7,0,4,row6 z9 128 [(7,0,4,row5 z8 129 [(1,0,32,.node z8 15 31 6 18 130 [3,55] [])])])]),
  (5,0,8,row3 z0 121 [(1,0,16,row3 z0 121 [(19,0,0,row9 783488 122 [(7,0,4,.node 783488 5 31 6 32 128 [45] [])])]),
  (19,0,0,row122 z0 121 [])])]),
  (17,0,0,.node z13 15 19 3 88 0 [3,3,1] [(5,0,8,row3 z0 0 [(1,0,32,row3 z0 0 [(19,0,0,row100 783488 131 [(7,0,4,.node 783488 5 31 3 80 132 [1,5] [])])]),
  (19,0,0,.node z0 5 31 4 168 0 [7,1,4] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n643 : Good 20 s643 :=
  sound (known := []) (table := divisorTable) (t := t643) (by decide +kernel) none_proven

private def s704 : State := (11743,0,18446744073709551616,{13,73,5503,6121,8191,11743})
private def t704 : Trace :=
  .node 30368 5 17 2 36 0 [1,1] [(1,0,8,row59 2289248 133 [(1,0,8,.full),
  (1,0,32,.full),
  (5,0,3,.full),
  (3,0,32,.full),
  (17,0,0,.full),
  (11,0,2,.full),
  (5,0,8,.full),
  (5,0,32,.full),
  (19,0,0,.full),
  (3,0,5,.full),
  (3,0,9,.full),
  (7,0,8,.full),
  (7,0,32,.full),
  (1,0,18,.full),
  (5,0,5,.full)]),
  (1,0,16,.node z2 15 19 5 22 0 [7,17,5] [(5,0,3,.full),
  (17,0,0,.node z74 15 19 4 150 0 [7,1,5,1] [(11,0,2,.node z0 15 31 6 74 0 [35,22,3] [(19,0,0,.node 572312 40 31 8 362 0 [41,123,3,16,66] [(3,0,3,.node z3 5 31 3 144 131 [1,5] [(7,0,1,row71 z46 132 [(1,0,16,.node z46 5 31 5 44 132 [3,15,6] [(1,0,16,.full)]),
  (1,0,32,.node z46 5 31 3 44 134 [1,4,1] [])]),
  (1,0,32,row76 z46 131 [(1,0,32,.node z46 5 31 3 18 135 [1,3] [])])])])])])]),
  (5,0,3,.node 30368 40 17 8 44 0 [20,55,174] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n704 : Good 21 s704 :=
  sound (known := []) (table := divisorTable) (t := t704) (by decide +kernel) none_proven

private def s740 : State := (131071,0,2417851639229258349412352,{13,73,367,5503,16381,97927,131071})
private def t740 : Trace :=
  row21 z0 0 [(11,0,2,.full),
  (5,0,5,.node 57189368 5 31 4 98 136 [3,7,3] [(19,0,0,.full),
  (5,0,16,.full),
  (11,0,4,row6 z7 137 [(19,0,1,.full),
  (9,0,4,.full),
  (3,0,5,.full),
  (9,0,8,row8 z52 138 [(11,0,8,.full),
  (3,0,32,.full),
  (7,0,9,.full),
  (31,0,0,row91 4898049902 139 [(19,0,2,.full),
  (1,0,17,.node 9796099802 15 58 7 28 140 [80,18,11] [(1,0,32,.full)])]),
  (19,0,2,row91 4898049902 141 [(1,0,9,row51 9796099802 142 [(1,0,16,.node 9796099802 15 58 9 54 143 [112,25,65,292] [])])])])]),
  (19,0,1,row6 z7 0 [(9,0,4,.full),
  (9,0,8,row1 z12 144 [(11,0,8,row8 z1 0 [(3,0,16,.full),
  (31,0,0,row118 z1 0 [])]),
  (3,0,32,row77 z12 138 [])])]),
  (9,0,8,row45 z7 137 [(9,0,8,.node 153064064 40 31 8 84 145 [13,162,73] [(7,0,5,.node z12 5 31 4 34 144 [3,7] [(11,0,2,.node z1 5 56 3 18 0 [5,1] [(3,0,4,.full),
  (3,0,8,row10 2199006445568 146 [(31,0,0,.full),
  (19,0,1,.full),
  (15,0,4,row10 2199006445568 0 [])]),
  (31,0,0,row29 z52 147 [(19,0,1,.node 313475201024 5 61 1 64 148 [1] [(7,0,4,.full),
  (11,0,4,.node 313475201024 5 61 2 36 149 [1,2] [])])])]),
  (3,0,8,.node 1224512504 15 31 3 18 138 [5,1] [(3,0,8,row8 z1 138 [(31,0,0,row72 z1 150 [])])])])])]),
  (3,0,9,row5 z7 0 [(9,0,4,.node z7 15 31 6 58 0 [3,36,5,17] [])])]),
  (19,0,0,.node 572312 5 31 3 386 0 [2,1,3] [(3,0,9,.node z3 5 31 6 160 0 [7,41] [(1,0,32,row60 z46 0 [(1,0,32,row6 z46 151 [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n740 : Good 18 s740 :=
  sound (known := []) (table := divisorTable) (t := t740) (by decide +kernel) none_proven

private def s735 : State := (16381,0,2305843009213693952,{13,73,367,5503,12241,16381})
private def t735 : Trace :=
  .node z74 5 19 3 34 0 [3,2] [(1,0,16,.full),
  (5,0,3,.full),
  (3,0,5,.full),
  (3,0,16,.node z74 15 19 6 2 0 [55] [(17,0,0,.boundary),
  (11,0,2,row1 z0 0 [(5,0,3,row0 z0 152 [(19,0,0,.full)]),
  (19,0,0,.node z0 15 31 5 130 0 [21,7] [])])]),
  (17,0,0,.node 152672 5 19 3 34 0 [2,3] [(11,0,2,row24 z0 0 [(5,0,3,row61 z0 0 [(5,0,2,row3 783422 153 [(19,0,0,.full),
  (1,0,32,.full)]),
  (19,0,0,.node z3 15 31 8 156 152 [173,9,48,13] [(1,0,64,.node 1566848 5 31 3 24 154 [1,4] [(7,0,2,row42 z11 155 [(5,0,4,.full),
  (11,0,2,.node z11 5 31 5 20 6 [17,6] [])])])])]),
  (5,0,8,.node z0 5 31 2 130 0 [2,1] [(19,0,0,.node 572312 5 31 4 418 0 [2,1,5,4] [(3,0,5,.node 783422 15 31 5 200 156 [3,10,16] [(1,0,16,.node z3 40 31 8 236 157 [6,29,8,181,27] [(1,0,16,.node z46 5 31 2 104 0 [1,1,1] [(1,0,16,.node z46 15 31 6 44 158 [5,27,25] [])])])])])]),
  (19,0,0,.node z0 5 31 5 274 0 [13,5,5] [])]),
  (5,0,5,.node 152672 40 19 9 40 152 [453,31] [])]),
  (11,0,2,.node z74 40 19 9 18 0 [317,175] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n735 : Good 20 s735 :=
  sound (known := [(18,s740)]) (table := divisorTable) (t := t735) (by decide +kernel) (add_proven n740 none_proven)

private def s816 : State := (131071,0,9671406556917033397649408,{367,5503,8191,24481,30367,131071})
private def t816 : Trace :=
  row122 z0 117 [(5,0,4,.node z4 15 31 5 42 159 [3,24,3] [(1,0,32,.full),
  (19,0,0,.full),
  (5,0,16,row65 89157512 160 [(9,0,4,.full),
  (1,0,5,.full),
  (3,0,32,.full),
  (5,0,3,.node 200548352 15 31 4 34 0 [11,3] [(13,0,1,row88 z1 161 [(5,0,8,.full),
  (31,0,0,.full)])]),
  (3,0,9,row39 200548352 0 [(13,0,2,.node 200548352 15 31 6 18 162 [11,45] [])])])]),
  (19,0,0,.node z9 5 31 7 208 117 [11,18,73] [(7,0,4,.node z8 5 31 2 104 0 [1,1,1] [(1,0,32,.node z4 15 31 6 42 130 [5,47,6] [(1,0,32,.full),
  (5,0,16,.node 89157512 5 31 3 10 130 [2,3] [(9,0,4,.full),
  (1,0,5,.full),
  (3,0,64,.full),
  (5,0,3,.node 200548352 15 31 6 90 0 [37,3,10,10] [(13,0,1,.node z1 5 56 2 36 161 [1,1] [(5,0,16,row91 z63 161 [(11,0,4,.full),
  (31,0,0,.full),
  (13,0,2,.node z63 5 57 1 8 163 [1] [])]),
  (11,0,4,.node z63 5 57 1 16 161 [1] [(31,0,0,.full),
  (13,0,2,.node z63 5 57 2 12 163 [1,2] [])]),
  (31,0,0,.node z63 5 57 1 32 164 [1] [(13,0,2,.node z63 5 57 3 24 163 [1,3] [])])])]),
  (3,0,9,.node 200548352 5 31 3 84 0 [3,1,2] [(13,0,2,row16 713260088 0 [(3,0,16,.node 713260088 5 31 3 10 162 [2,3] [])])])])]),
  (1,0,64,.node z8 5 31 7 104 130 [32,55,15] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n816 : Good 18 s816 :=
  sound (known := []) (table := divisorTable) (t := t816) (by decide +kernel) none_proven

private def s813 : State := (24481,0,2305843009213693952,{13,73,367,5503,8191,24481})
private def t813 : Trace :=
  .node 38168 15 17 6 38 0 [19,21,17] [(5,0,3,row31 z13 117 [(1,0,16,.full),
  (17,0,0,.boundary),
  (5,0,4,row7 z16 117 [(1,0,16,.node z16 40 19 1 8 159 [1] [])])]),
  (3,0,5,row31 z74 0 [(1,0,16,row3 z0 12 [(17,0,0,.full),
  (11,0,1,.full),
  (5,0,4,row52 z0 12 [(1,0,16,.full),
  (19,0,0,.full)]),
  (19,0,0,.node z0 40 31 8 122 12 [3,131,14,11,94] [])]),
  (17,0,0,.node z13 5 19 3 8 0 [3] [(11,0,1,row39 z0 0 [(5,0,2,.node z4 5 31 3 20 165 [5,1] [(1,0,32,.full),
  (19,0,0,.full),
  (5,0,8,.node 12534272 40 31 5 70 166 [1,4,26] [(9,0,2,.full)])]),
  (19,0,0,.node z9 5 31 6 168 0 [5,9,36] [(7,0,2,row123 z8 165 [(1,0,32,.node z4 5 31 5 20 165 [20,3] [(1,0,32,.full),
  (5,0,8,.node 12534272 40 31 6 198 166 [1,8,1,51] [(9,0,2,.full)])]),
  (1,0,64,.node z8 5 31 5 84 165 [8,13,4] [])])])]),
  (5,0,4,.node z16 15 19 2 40 167 [1,1] [(1,0,32,row6 z0 0 [(19,0,0,.node z0 5 31 3 168 167 [1,1,4] [])])])]),
  (11,0,1,row37 z13 0 [(5,0,2,row7 z16 0 [(1,0,16,.node z16 40 19 1 4 165 [1] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n813 : Good 20 s813 :=
  sound (known := [(18,s816)]) (table := divisorTable) (t := t813) (by decide +kernel) (add_proven n816 none_proven)

private def s923 : State := (2289247,0,162259276829213363391578010288128,{9343,11743,131071,783421,1048573,2289247})
private def t923 : Trace :=
  .node z4 15 31 7 88 0 [4,56,61] [(5,0,4,.node 4578494 15 31 3 72 0 [6,1] [(1,0,16,row6 6267368 168 [(3,0,4,row3 z81 169 [(3,0,8,.full),
  (5,0,32,row8 z1 170 [(1,0,3,.full),
  (15,0,1,.full),
  (3,0,32,row4 3510875168 171 [(11,0,4,.full),
  (31,0,0,.full),
  (5,0,3,row10 z103 0 [(15,0,2,row10 z103 0 [])])]),
  (11,0,4,.node z1 15 56 5 14 172 [27,2,1] [(31,0,0,.node 98507423744 40 61 6 28 173 [3,55,4] [(5,0,3,.full),
  (23,0,2,.node 313496591624 5 61 3 10 174 [1,3] [(15,0,2,.full),
  (3,0,3,.full)])])]),
  (31,0,0,.node z1 15 56 6 22 172 [53,3,2] [])]),
  (1,0,3,.node z25 40 31 0 0 157 [] [(11,0,1,row4 z1 0 [(31,0,0,row4 z1 0 [])])]),
  (15,0,1,.node z81 15 31 3 4 0 [5] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n923 : Good 14 s923 :=
  sound (known := []) (table := divisorTable) (t := t923) (by decide +kernel) none_proven

private def s893 : State := (12241,0,576460752303423488,{13,5503,9343,11743,12241})
private def t893 : Trace :=
  .node z2 5 19 5 34 10 [9,14] [(1,0,16,.full),
  (3,0,16,.node z0 5 31 2 2 10 [3] [(17,0,0,.full),
  (19,0,0,row124 572312 0 [(3,0,3,row6 z46 0 [(1,0,8,row5 z46 0 [(1,0,8,.full)]),
  (1,0,16,row5 z46 175 [])])])]),
  (17,0,0,row45 z0 10 [(5,0,16,.node 572312 5 31 3 98 0 [1,1,3] [(19,0,0,.node 783422 5 31 3 162 156 [2,1,3] [(3,0,3,row71 z46 156 [(1,0,8,.node 6267368 15 31 4 56 176 [2,5,8] [(1,0,8,.full),
  (1,0,16,.full),
  (5,0,4,row15 z6 176 [(3,0,16,.full),
  (5,0,4,.full),
  (5,0,8,.full),
  (3,0,32,.full)]),
  (3,0,32,row71 18313952 177 [(5,0,8,.node 18313952 15 31 6 58 0 [9,31,8,11] [(5,0,8,.full)]),
  (5,0,16,.node 18313952 5 31 4 42 178 [2,7,3] [])])]),
  (1,0,16,.node z46 15 31 5 40 156 [21,8] [(1,0,16,.full)]),
  (1,0,32,.node z46 5 31 5 40 179 [18,5] [])]),
  (1,0,32,.node z3 5 31 4 162 0 [6,3,3] [(1,0,32,.node 2289248 5 31 3 96 85 [3,3] [(5,0,3,.boundary)])])]),
  (3,0,3,.node 783422 5 31 3 40 156 [1,5] [(1,0,8,row30 z46 0 [(1,0,8,row52 z46 175 [])])])]),
  (19,0,0,.node 572312 5 31 3 226 0 [1,2,1,2] [(3,0,3,.node z3 5 31 5 88 0 [9,3,15] [(1,0,16,row19 z46 0 [(1,0,16,row19 z46 175 [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n893 : Good 20 s893 :=
  sound (known := [(14,s923)]) (table := divisorTable) (t := t893) (by decide +kernel) (add_proven n923 none_proven)

private def s637 : State := (6121,0,70368744177664,{13,73,367,5503,6121})
private def t637 : Trace :=
  .node z45 5 17 2 34 0 [1,2] [(3,0,3,row38 12242 0 [(13,0,0,.node 60728 15 17 7 56 0 [19,43,53] [(5,0,1,.full),
  (1,0,4,.full),
  (1,0,16,.full),
  (3,0,8,.boundary)]),
  (5,0,1,.node 12242 5 17 3 8 0 [5] [(1,0,2,.full)]),
  (1,0,4,.node 24482 5 17 2 24 0 [2,1] [(1,0,8,row32 60728 0 [(3,0,4,row7 z2 0 [(1,0,8,row7 z2 121 [(17,0,0,row30 z0 121 [(19,0,0,.node z3 15 31 5 104 180 [9,16,4] [(1,0,32,.full)])])]),
  (17,0,0,row7 z2 0 [])])])])]),
  (13,0,0,row13 z10 0 [(7,0,2,row101 38168 0 [(5,0,2,.full),
  (1,0,8,.full),
  (1,0,16,.full),
  (3,0,3,.node 76334 15 17 2 12 0 [1,2] [(1,0,16,.node z2 5 19 2 12 12 [1,2] [(17,0,0,.node z13 5 19 3 12 12 [3,2] [(5,0,4,.node z16 15 19 3 36 12 [5,1] [(1,0,32,row2 z0 12 [(19,0,0,.node z0 5 31 4 164 12 [7,1,4] [])])])])])])]),
  (5,0,4,.boundary),
  (1,0,16,.node 38168 5 17 2 100 0 [1,1,1] [(1,0,16,.boundary),
  (1,0,32,.boundary),
  (5,0,3,.node 60734 5 17 4 24 0 [4,7] [(1,0,16,.node 97928 15 17 4 24 0 [7,5] [(3,0,8,row31 z2 0 [(17,0,0,row31 z2 0 [])])])]),
  (3,0,5,.node 76334 5 17 4 26 0 [4,3,5] [(1,0,16,.node 97928 5 17 4 26 0 [5,4,3] [(3,0,8,.node 97928 40 17 5 10 12 [17,13] [])])])]),
  (1,0,32,.node z10 5 17 3 6 0 [5,1] [])]),
  (7,0,2,row13 12242 0 [(5,0,2,row12 12242 0 [(1,0,4,.boundary)]),
  (1,0,8,.node 24482 5 17 2 34 0 [2,1] [(1,0,16,row13 38168 0 [(3,0,3,row12 76334 0 [(1,0,8,row7 z2 12 [(17,0,0,row7 z2 12 [])])])])])]),
  (5,0,4,row13 12242 0 [(1,0,8,.node 24482 5 17 3 38 0 [4,1,1] [(1,0,16,.node 24482 15 17 5 6 0 [24,5] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n637 : Good 23 s637 :=
  sound (known := [(20,s643),(21,s704),(20,s735),(20,s813),(20,s893)]) (table := divisorTable) (t := t637) (by decide +kernel) (add_proven n643 (add_proven n704 (add_proven n735 (add_proven n813 (add_proven n893 none_proven)))))

private def s974 : State := (12241,0,576460752303423488,{13,6277,8191,11743,12241})
private def t974 : Trace :=
  .node z2 5 19 2 40 181 [2,1] [(1,0,2,.full),
  (1,0,4,.full),
  (1,0,16,.full),
  (3,0,16,row31 z13 182 [(17,0,0,.node z0 5 31 3 74 182 [1,3,1] [(5,0,4,row6 z90 183 [(1,0,32,.full),
  (19,0,0,.full),
  (1,0,9,row3 z90 0 [])]),
  (19,0,0,.node z9 5 31 5 194 11 [8,4,13] [(3,0,5,.node 851864 15 31 5 48 72 [6,23] []),
  (7,0,4,.node z3 15 31 6 226 0 [26,10,3,21] [(1,0,32,row6 z90 184 [(1,0,32,row34 z90 185 [(1,0,9,row3 z4 186 [(5,0,4,.full)])]),
  (1,0,9,row3 z90 0 [])])])])]),
  (5,0,4,.node z13 40 19 9 34 11 [118,363] [])]),
  (17,0,0,.node z13 5 19 4 40 182 [3,7] [(5,0,4,.node 391712 5 19 5 80 11 [6,13] [(5,0,8,.node z16 15 19 2 80 11 [1,2] [(1,0,16,row6 z0 11 [(19,0,0,.node z0 5 31 3 176 11 [1,3,2] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n974 : Good 20 s974 :=
  sound (known := []) (table := divisorTable) (t := t974) (by decide +kernel) none_proven

private def s1026 : State := (152671,0,1208925819614629174706176,{8191,12553,97927,131071,152671})
private def t1026 : Trace :=
  .node z0 5 31 3 22 0 [4,2,1] [(5,0,1,row5 z7 152 [(1,0,16,.full),
  (19,0,0,.full),
  (7,0,1,.full),
  (5,0,4,.full),
  (9,0,2,.full),
  (9,0,4,row0 z12 144 [(11,0,4,row4 z1 0 [(3,0,8,.full),
  (31,0,0,row4 z1 0 [])]),
  (3,0,16,row0 z12 144 [])])]),
  (19,0,0,row61 z3 0 [(7,0,1,row42 z8 152 [(1,0,16,row5 z7 152 [(7,0,1,.full),
  (1,0,16,.full),
  (5,0,4,.full),
  (9,0,2,.full),
  (9,0,4,row6 z12 144 [(11,0,4,row25 z1 0 [(3,0,16,.full),
  (11,0,8,row25 z1 0 [(31,0,0,row25 z1 0 [])]),
  (31,0,0,row25 z1 0 [])]),
  (3,0,32,.node z12 15 31 2 48 138 [1,2] [])])]),
  (7,0,1,row15 z4 152 [(1,0,16,.full),
  (5,0,2,.node z5 5 31 3 98 152 [2,1,3] [(5,0,4,.node z6 5 31 4 22 152 [9,2,2] [(3,0,16,row102 50138624 0 [(9,0,1,row0 z17 144 [(7,0,4,.full),
  (11,0,1,.full),
  (5,0,16,.node z17 5 31 5 4 144 [7] [])])])])])]),
  (1,0,32,.node z8 15 31 4 44 152 [1,11,3] [])]),
  (1,0,32,row5 1606784 152 [(7,0,2,row2 z4 152 [(5,0,4,row35 z6 152 [(3,0,32,.node z6 5 31 3 44 0 [3,1,1] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1026 : Good 17 s1026 :=
  sound (known := []) (table := divisorTable) (t := t1026) (by decide +kernel) none_proven

private def s1003 : State := (12553,0,36028797018963968,{13,367,8191,12241,12553})
private def t1003 : Trace :=
  .node z2 5 19 4 26 0 [5,5,3] [(1,0,4,.full),
  (1,0,8,.full),
  (3,0,3,.node z9 15 31 6 12 165 [35,25] [(1,0,8,.full),
  (3,0,2,.full),
  (17,0,0,.full),
  (5,0,1,.full),
  (5,0,2,.full),
  (19,0,0,row2 z5 165 [(7,0,1,.full),
  (1,0,16,.full),
  (7,0,2,.full),
  (7,0,4,.full),
  (5,0,16,row2 z5 187 [])]),
  (7,0,1,row125 1606784 0 [(7,0,1,row0 z8 165 [(7,0,1,.full),
  (1,0,4,.full)]),
  (7,0,2,row0 z8 187 [(1,0,4,.full)])])]),
  (3,0,8,row31 152672 0 [(17,0,0,.node z13 5 19 4 24 0 [6,3] [(5,0,3,.boundary),
  (5,0,4,row16 z0 0 [(1,0,32,.node z0 5 31 2 42 0 [1,1,1] [(19,0,0,.node z3 5 31 4 42 0 [5,5,2] [(1,0,64,row45 1606784 0 [(3,0,5,row3 1305512 0 []),
  (7,0,4,row57 z90 0 [(1,0,5,row2 z90 0 [])])])])]),
  (19,0,0,.node z0 5 31 4 170 0 [3,3,2,5] [])])]),
  (5,0,3,row11 z13 0 [(5,0,1,row114 z16 0 [(1,0,8,row1 z0 0 [(19,0,0,row53 z0 0 [])])])])]),
  (17,0,0,.node 152672 5 19 5 24 0 [13,9] [(5,0,3,.node z13 5 19 4 6 0 [3,8] [(5,0,1,.node 391712 15 19 5 46 0 [7,5,2,16] [(5,0,1,row20 z0 0 [(1,0,8,row57 z0 0 [(19,0,0,.node 783422 5 31 3 70 156 [2,1,3] [(1,0,8,.node z3 5 31 3 70 0 [3,1,1] [(1,0,16,.node z3 15 31 4 38 152 [8,4,3] [])])])]),
  (19,0,0,.node z0 5 31 4 98 0 [3,5,4] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1003 : Good 20 s1003 :=
  sound (known := [(17,s1026)]) (table := divisorTable) (t := t1003) (by decide +kernel) (add_proven n1026 none_proven)

private def s1107 : State := (12553,0,18014398509481984,{13,367,6121,8191,12553})
private def t1107 : Trace :=
  row13 z10 0 [(1,0,8,row13 38168 0 [(3,0,3,row11 z2 0 [(1,0,8,.node z2 15 19 3 6 12 [5,2] [(17,0,0,.node 783488 5 31 4 52 188 [7,2,3] [(19,0,0,row103 z11 189 [(7,0,1,.full),
  (1,0,32,.full),
  (7,0,2,.full),
  (5,0,16,.full),
  (7,0,8,.full),
  (11,0,1,.full),
  (5,0,32,.full),
  (11,0,4,row1 1916416298 190 [(9,0,8,.full),
  (3,0,3,row4 z1 191 [(31,0,0,row4 z1 191 [])]),
  (1,0,6,.node 1916416298 15 31 4 34 0 [8,5] [])])]),
  (7,0,1,.node 1606784 5 31 5 28 132 [3,8,16] [(7,0,1,row42 z11 0 [(5,0,4,.full),
  (7,0,2,.full),
  (11,0,1,.node z7 15 31 2 16 0 [3] [(9,0,2,.full)])])])])]),
  (17,0,0,row11 z2 0 [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1107 : Good 21 s1107 :=
  sound (known := []) (table := divisorTable) (t := t1107) (by decide +kernel) none_proven

private def s971 : State := (6277,0,1099511627776,{13,367,6121,6277})
private def t971 : Trace :=
  .node z45 5 17 5 26 0 [3,15,11] [(13,0,0,.node 12554 40 17 10 42 0 [251,13,741] [(5,0,2,row38 z10 0 [(1,0,2,.boundary),
  (1,0,4,.node z2 5 19 2 12 0 [1,2] [(1,0,4,.full),
  (17,0,0,.node z2 15 19 4 44 0 [3,9,2] [])]),
  (1,0,8,row12 z10 181 [])]),
  (1,0,4,.node 24482 5 17 2 34 0 [2,1] [(1,0,4,.boundary),
  (1,0,8,.node 38168 5 17 5 18 0 [7,15] [(1,0,8,.node 152672 40 19 3 50 192 [2,1,3] [(3,0,3,.full),
  (17,0,0,.full),
  (5,0,3,.full)]),
  (3,0,3,row37 z2 0 [(1,0,8,row121 391712 12 [(3,0,2,.full),
  (17,0,0,.full),
  (5,0,2,row5 z0 12 [(19,0,0,row6 783422 193 [(1,0,8,.node 783422 40 31 10 60 0 [32,83,735,163] [])])])]),
  (3,0,2,row7 z2 0 [(17,0,0,row6 z0 0 [(19,0,0,.node z3 5 31 3 100 165 [1,4,1] [(1,0,32,.full)])])]),
  (17,0,0,.node z2 5 19 4 4 0 [9] [])])]),
  (1,0,16,row38 38168 0 [(3,0,3,row28 76334 0 [(1,0,8,.node 76334 40 17 3 4 12 [7] [])])])]),
  (1,0,8,.boundary)]),
  (5,0,2,row32 12242 0 [(1,0,2,row38 12554 0 [(1,0,2,row32 24482 0 [(1,0,4,.node 24482 15 17 1 8 0 [1] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n971 : Good 23 s971 :=
  sound (known := [(20,s974),(20,s1003),(21,s1107)]) (table := divisorTable) (t := t971) (by decide +kernel) (add_proven n974 (add_proven n1003 (add_proven n1107 none_proven)))

private def s1167 : State := (121453,0,295147905179352825856,{43,8191,11743,97927,121453})
private def t1167 : Trace :=
  .node z2 5 19 3 4 121 [5] [(17,0,0,.node z13 40 19 6 70 121 [3,47,9] [(5,0,2,row6 z0 121 [(1,0,32,row6 z0 121 [(19,0,0,row30 z5 194 [(1,0,64,.full),
  (5,0,16,.full),
  (1,0,9,row46 50138624 0 [(5,0,16,.full),
  (9,0,2,row0 z7 0 [(9,0,2,row4 z1 195 [(3,0,32,.full),
  (31,0,0,row4 z1 195 [])])])]),
  (5,0,3,.node z5 5 31 6 14 0 [27,6,19] [(5,0,16,row104 z7 0 [(9,0,1,.full),
  (9,0,4,.full)])]),
  (5,0,64,.node z5 5 31 7 56 196 [51,11,37] [])])]),
  (19,0,0,.node z0 15 31 6 162 121 [4,11,43] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1167 : Good 17 s1167 :=
  sound (known := []) (table := divisorTable) (t := t1167) (by decide +kernel) none_proven

private def s1139 : State := (12241,0,2305843009213693952,{43,7591,8191,11743,12241})
private def t1139 : Trace :=
  .node 60728 5 17 6 44 0 [11,14,26] [(1,0,4,.full),
  (1,0,16,.node z13 5 19 4 8 0 [7] [(3,0,2,.full),
  (17,0,0,row60 z9 0 [(5,0,2,.full),
  (5,0,4,.full),
  (19,0,0,.full),
  (7,0,4,row63 z8 0 [(1,0,32,row57 z4 0 [(5,0,16,.node 12534272 5 31 5 66 197 [15,9] [(3,0,9,row0 z6 198 [(3,0,8,.node z6 15 31 1 32 199 [1] [])]),
  (9,0,8,row1 z6 200 [(5,0,5,row0 z6 200 [(3,0,4,.full)]),
  (3,0,16,row105 z6 200 [])])])])])]),
  (5,0,2,row2 z0 0 [(5,0,2,row3 z0 0 [(1,0,16,.full),
  (19,0,0,.full)]),
  (19,0,0,.node z0 15 31 7 84 0 [66,7,47] [])]),
  (5,0,4,row0 z0 0 [(1,0,16,row0 z0 0 [(19,0,0,.node z0 15 31 5 82 0 [1,4,25] [])]),
  (19,0,0,row9 z0 0 [])])]),
  (3,0,2,.node 121454 15 17 5 20 0 [15,11] [(3,0,8,row37 z2 0 [(1,0,8,.boundary),
  (17,0,0,.node z2 5 19 5 4 0 [19] [])]),
  (1,0,16,.node z2 5 19 2 20 0 [2,1] [(17,0,0,.node z2 15 19 3 20 121 [4,3] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1139 : Good 20 s1139 :=
  sound (known := [(17,s1167)]) (table := divisorTable) (t := t1139) (by decide +kernel) (add_proven n1167 none_proven)

private def s1136 : State := (7591,0,4398046511104,{43,367,6121,7591})
private def t1136 : Trace :=
  .node z15 5 17 5 28 0 [11,14,3] [(13,0,0,.node 12242 5 17 5 48 0 [5,20] [(5,0,2,row32 z10 0 [(1,0,2,.boundary),
  (1,0,8,.node z10 5 17 3 8 0 [5] [])]),
  (1,0,4,.node z10 5 17 2 40 0 [1,2] [(1,0,8,.node 24482 5 17 2 24 0 [2,1] [(1,0,8,.node 60728 5 17 6 8 0 [25] [(3,0,4,row11 z2 0 [(1,0,16,.node z2 15 19 2 2 121 [3] [(17,0,0,row78 z19 121 [(5,0,3,.full),
  (19,0,0,.full),
  (7,0,3,.node z19 5 31 4 22 25 [2,4,7] [])])]),
  (17,0,0,.node z2 15 19 3 82 0 [5,1,1] [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1136 : Good 23 s1136 :=
  sound (known := [(20,s1139)]) (table := divisorTable) (t := t1136) (by decide +kernel) (add_proven n1139 none_proven)

private def s1244 : State := (16777183,0,85070591730234615865843651857942052864,{13,9343,16381,4194271,6267367,16158367,16777183})
private def t1244 : Trace :=
  .node z11 15 31 4 54 0 [3,1,9,2] [(7,0,5,row16 z6 106 [(3,0,2,row9 z81 106 [(5,0,2,row0 1604445944 201 [(15,0,1,.full),
  (5,0,16,row4 z1 202 [(3,0,16,row4 z1 202 [(31,0,0,row29 z1 202 [])]),
  (31,0,0,row4 z1 203 [])]),
  (3,0,32,row23 1604445944 202 [])]),
  (15,0,1,.node z81 5 31 7 32 0 [69] [])])]),
  (11,0,4,.node z6 5 31 3 22 0 [3,1,2] [(3,0,4,.node 200555744 5 31 3 134 0 [2,3,1] [(23,0,1,row9 z81 204 [(5,0,2,.full),
  (15,0,1,row23 z17 21 [(5,0,16,row4 z1 10 [(31,0,0,row4 z1 10 [])])])]),
  (5,0,4,.node z81 5 31 3 194 0 [3,2,1] [(15,0,2,.node 420117542 5 31 4 98 0 [4,5,3] [(1,0,3,.node z17 5 31 3 80 0 [3,2] [(5,0,4,.node 1604445944 5 31 4 32 0 [7] [(3,0,4,row29 z1 0 [(31,0,0,row29 z1 0 [])])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1244 : Good 11 s1244 :=
  sound (known := []) (table := divisorTable) (t := t1244) (by decide +kernel) none_proven

private def s1221 : State := (4194271,0,10384593717069655257060992658440192,{13,43,9343,11743,16381,524287,783421,4194271})
private def t1221 : Trace :=
  .node 6267368 5 31 4 356 132 [4,3,4,2] [(13,0,3,.node z5 5 31 4 72 168 [7,5] [(3,0,16,.full),
  (5,0,8,.node z11 5 31 3 34 176 [1,5] [(11,0,4,row1 z6 176 [(3,0,8,.node z6 5 31 3 130 176 [4,1] [])])])]),
  (3,0,64,.node z5 5 31 3 162 205 [1,3,2] [(5,0,6,row137 z11 206 [(5,0,8,row45 z6 132 [(7,0,5,row3 z6 106 [(3,0,2,.full)]),
  (11,0,4,.node 78161408 5 31 4 18 0 [7,4] [(3,0,4,.full),
  (9,0,3,row2 156322814 0 [(1,0,32,.node 156322814 40 31 4 4 207 [15] [])])]),
  (3,0,8,.node 78161408 5 31 4 18 0 [7,4] [(9,0,3,row39 156322814 0 [(1,0,32,row6 200555744 208 [(5,0,2,row9 z17 208 [(5,0,8,row6 z17 209 [])])])])])]),
  (7,0,5,row126 27257984 106 []),
  (11,0,4,.node z11 5 31 5 50 0 [7,15,3] [])]),
  (5,0,10,.node z5 5 31 7 42 0 [12,51,40] [(5,0,8,.boundary)]),
  (5,0,32,.node z5 15 31 7 238 132 [21,2,5,50,39,6] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1221 : Good 14 s1221 :=
  sound (known := [(11,s1244)]) (table := divisorTable) (t := t1221) (by decide +kernel) (add_proven n1244 none_proven)

private def s1202 : State := (11743,0,18446744073709551616,{13,43,6121,8191,9343,11743})
private def t1202 : Trace :=
  row13 z10 0 [(1,0,4,.node 24482 5 17 2 74 0 [1,1,1] [(1,0,4,.node z2 5 19 3 36 210 [1,4] [(1,0,16,.full),
  (7,0,3,.full),
  (3,0,16,row56 z0 210 [(17,0,0,.full),
  (19,0,0,row1 z3 0 [(1,0,6,row30 z90 211 [(1,0,16,.full),
  (1,0,9,.node z90 15 31 6 12 186 [23,35] [])]),
  (1,0,64,row69 z90 25 [(1,0,33,row15 z90 0 [])])])]),
  (17,0,0,row35 z0 212 [(5,0,16,.node z0 40 31 8 228 213 [106,4,21,119] [(19,0,0,row18 z3 214 [(1,0,64,.node 6267368 5 31 3 166 25 [1,1,1,2] [(1,0,6,.full),
  (1,0,64,.full),
  (5,0,32,.boundary),
  (13,0,3,row106 6267368 0 [(3,0,32,.node 6267368 5 31 5 56 177 [9,3,13] [])]),
  (3,0,128,.node 6267368 5 31 4 230 177 [3,3,2,1,3] [])]),
  (1,0,6,.node z3 15 31 6 90 215 [2,7,39,11] [(1,0,32,.full)]),
  (1,0,128,.node z3 5 31 6 102 214 [17,5,5,24] [])])]),
  (19,0,0,.node z0 15 31 8 420 25 [87,64,18,72] [])])]),
  (1,0,32,.node 71552 15 17 2 12 210 [1,2] [(7,0,3,row11 z2 0 [(17,0,0,.node z2 40 19 6 82 6 [56,2,3] [])])])]),
  (1,0,8,row13 z10 0 [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1202 : Good 21 s1202 :=
  sound (known := [(14,s1221)]) (table := divisorTable) (t := t1202) (by decide +kernel) (add_proven n1221 none_proven)

private def s970 : State := (6121,0,549755813888,{13,43,73,367,6121})
private def t970 : Trace :=
  .node z15 5 17 4 56 0 [5,4,5] [(1,0,6,.boundary),
  (3,0,5,.boundary),
  (13,0,0,.node 12242 5 17 3 78 0 [1,1,1,3] [(7,0,4,.node 12242 5 17 4 34 0 [3,9] [(5,0,4,.boundary),
  (1,0,8,.node z10 5 17 2 66 0 [1,2] [(1,0,8,.node 24482 5 17 4 34 0 [8,3] [(1,0,16,row13 38168 0 [(3,0,5,row12 76334 0 [(1,0,16,row7 z2 12 [(17,0,0,row11 z2 12 [])])])])])])]),
  (5,0,8,.node 12242 5 17 6 44 0 [7,11,33] [(1,0,8,.node z10 5 17 5 76 0 [5,9,11] [(1,0,8,.node 24482 5 17 4 44 0 [3,8,2] [(1,0,16,.node 25112 15 17 5 10 0 [23,6] [(3,0,6,row12 50222 0 [(1,0,16,row7 z2 120 [(17,0,0,row7 z2 120 [])])])])])])]),
  (1,0,16,.node z10 5 17 3 78 0 [1,2,1,2] [(1,0,16,.node z10 5 17 4 46 0 [3,4,2,5] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n970 : Good 24 s970 :=
  sound (known := [(23,s971),(23,s1136),(21,s1202)]) (table := divisorTable) (t := t970) (by decide +kernel) (add_proven n971 (add_proven n1136 (add_proven n1202 none_proven)))

private def s198 : State := (383,0,34359738368,{13,43,73,367,383})
private def t198 : Trace :=
  .node 1532 5 13 6 30 0 [35,11,7,6] [(1,0,8,.node z15 5 17 3 24 0 [5,1] [(1,0,3,.full),
  (2,0,8,.full),
  (7,0,1,.full),
  (7,0,2,.node 76232 5 17 2 12 0 [1,2] [(3,0,3,.full),
  (13,0,0,.full),
  (7,0,2,.full),
  (5,0,3,row12 z40 0 [(1,0,8,row7 z2 0 [(8,0,1,row7 z2 27 [(17,0,0,row6 z0 112 [(19,0,0,.full)])]),
  (17,0,0,row11 z2 27 [])]),
  (8,0,1,row107 z40 216 [])]),
  (3,0,9,.node z40 5 17 2 18 0 [1,2] [(8,0,2,.node z40 5 17 6 10 0 [21,27] [])])]),
  (1,0,6,.node 12554 5 17 2 6 0 [2,1] [(13,0,0,.full),
  (1,0,8,row7 z2 27 [(3,0,5,.full),
  (8,0,2,.node z0 15 31 4 10 70 [4,11] [(17,0,0,.full),
  (19,0,0,.full)]),
  (17,0,0,.node z0 5 31 3 54 27 [1,2,2,1] [(19,0,0,.node 1305512 15 31 7 116 27 [49,48,19,5] [(1,0,32,.boundary),
  (3,0,9,.node 1305512 15 31 8 58 27 [161,61,16,11] [])])])])]),
  (3,0,5,.node z15 5 17 2 20 0 [1,2] [(13,0,0,.full)]),
  (13,0,0,.node 25112 5 17 4 26 0 [7,2,3] [(7,0,4,.boundary),
  (1,0,32,.boundary),
  (3,0,6,.node 50222 5 17 4 22 0 [5,5,2] [(1,0,16,.node 76232 5 17 2 20 120 [2,1] [(3,0,5,.node 76232 15 17 9 22 120 [250,89,153] [])])])])]),
  (1,0,3,.node 1532 5 13 3 6 0 [3,3] [(2,0,4,.node z45 5 17 4 18 0 [3,9] [(1,0,8,.full),
  (13,0,0,.full),
  (7,0,1,.full),
  (5,0,2,.full)])]),
  (2,0,16,.node 3062 5 13 4 28 0 [6,4,3] [(7,0,1,.node z15 5 17 3 28 0 [3,3,1] [(1,0,8,.node 100448 15 17 5 6 217 [5,21] [(7,0,1,.full),
  (1,0,16,.full),
  (1,0,3,.full),
  (13,0,0,.full),
  (7,0,2,.full),
  (5,0,4,.full),
  (3,0,3,.full),
  (5,0,3,row107 100448 217 [])]),
  (7,0,1,.node 9344 5 17 8 12 0 [167,39] [(13,0,0,.node 48992 5 17 2 74 0 [1,1,1] [(7,0,1,.full),
  (5,0,2,.full),
  (1,0,32,.full),
  (5,0,4,.node z2 5 19 2 34 118 [2,1] [(17,0,0,.node z2 5 19 4 34 118 [6,5] [])])]),
  (7,0,1,row28 z45 0 [(5,0,1,.full)])]),
  (1,0,3,.node z45 5 17 4 20 0 [3,9] [(13,0,0,.node z10 5 17 2 36 0 [2,1] [(5,0,1,.full),
  (1,0,8,.full),
  (1,0,16,.node z2 5 19 3 4 0 [5] [(5,0,2,.full),
  (17,0,0,row7 195968 30 [(7,0,2,row35 z0 0 [(19,0,0,.node z0 5 31 5 164 0 [5,4,16] [])])])])]),
  (5,0,1,row13 12554 0 [(1,0,4,row13 48992 0 [(5,0,1,row7 z2 118 [(17,0,0,.node z2 15 19 4 42 118 [3,6,3] [])])])])]),
  (13,0,0,.node z45 40 17 8 86 0 [68,10,29,145] [(7,0,2,row32 z10 0 [(5,0,2,.node 48992 5 17 2 20 0 [1,1] [(1,0,8,.full),
  (5,0,2,row31 z2 118 [(17,0,0,.node z2 5 19 4 8 118 [9] [])])]),
  (1,0,16,row32 z10 0 [])]),
  (5,0,4,.boundary)])]),
  (1,0,16,.node 6278 15 13 5 26 0 [5,13,11] [(7,0,2,.node z15 5 17 2 12 0 [2,1] [(1,0,8,.boundary),
  (3,0,3,.node z15 5 17 2 18 0 [2,1] [(13,0,0,.node z45 15 17 4 48 0 [3,11] [(5,0,1,row32 z10 0 [(1,0,8,.node z10 15 17 5 8 0 [27] [])])])]),
  (13,0,0,.node 9344 5 17 9 74 0 [59,169,202] [(7,0,2,.node z45 5 17 6 34 0 [10,39] [(5,0,2,row12 z10 0 [(1,0,8,row12 z10 0 [])])])])]),
  (1,0,16,.boundary),
  (1,0,6,.node z15 5 17 2 20 0 [1,1] [(13,0,0,.node z15 15 17 9 52 0 [158,144,189] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n198 : Good 27 s198 :=
  sound (known := [(21,s225),(24,s247),(24,s440),(23,s625),(23,s637),(24,s970)]) (table := divisorTable) (t := t198) (by decide +kernel) (add_proven n225 (add_proven n247 (add_proven n440 (add_proven n625 (add_proven n637 (add_proven n970 none_proven))))))

private def s1313 : State := (3181,1,274877906944,{103,127,367,3181})
private def t1313 : Trace :=
  .node z0 5 31 2 7 218 [1,1,1] [(4,1,1,.full),
  (11,1,0,.full),
  (1,0,8,.full),
  (13,0,0,.full),
  (3,1,4,.full),
  (5,1,1,.full),
  (5,0,4,.full),
  (7,0,1,.full),
  (3,0,8,.full),
  (1,0,3,.full),
  (7,1,1,.full),
  (7,1,2,.full),
  (3,1,8,.full),
  (8,1,1,.full),
  (17,0,0,.node 36077568 5 31 6 35 219 [17,20,15] [(2,1,3,.full),
  (9,1,2,.full),
  (11,0,1,.full),
  (3,0,6,.full),
  (19,0,0,.full),
  (11,1,2,.full),
  (18,1,0,.full),
  (1,0,10,.full),
  (3,1,5,.full),
  (5,0,5,.full),
  (7,1,8,.full),
  (5,0,16,.full),
  (11,0,8,.full),
  (3,1,10,.full),
  (8,1,3,.full),
  (2,1,12,row0 z7 220 [(1,0,6,.full),
  (19,0,1,.full),
  (9,0,4,.full)]),
  (7,1,5,row2 z7 15 [(1,0,5,.full),
  (9,0,4,.full)]),
  (3,1,12,row19 z20 0 [(1,0,6,row2 z20 221 [(19,0,1,.full)]),
  (19,0,1,.node z20 15 31 9 12 0 [385,99] [])]),
  (5,1,9,.node z82 5 31 4 24 0 [7,5] [(1,0,5,row0 125814908 0 [(2,0,2,.node 125814908 5 31 2 8 0 [3] [])])]),
  (1,0,18,row21 36077568 222 [(15,1,2,row2 z20 223 [(19,0,1,row0 416940032 223 [(17,0,1,row5 416940032 0 [])])])]),
  (15,1,4,.node 36077568 15 31 4 26 223 [8,1,6] [])]),
  (2,1,3,row40 z0 0 [(19,0,0,.full)]),
  (9,1,2,row27 z0 0 [(11,0,1,.full),
  (19,0,0,.node z31 5 31 4 56 0 [6,3,3] [(1,0,16,.full),
  (5,0,3,.full)])]),
  (11,0,1,.node z18 5 31 8 11 224 [79,127,18] [(3,0,3,row17 6514688 224 [(19,0,0,.full),
  (1,0,4,.full),
  (18,1,0,.full),
  (7,1,1,.full),
  (1,1,2,.full),
  (11,0,1,.node 6514688 5 31 2 1 0 [3] [])]),
  (19,0,0,.node z83 5 31 3 41 224 [3,2,1] [(11,1,1,.full),
  (18,1,0,.full),
  (1,0,5,.full),
  (1,0,16,.node 9695688 15 31 5 9 225 [28,1] [(7,1,4,.full),
  (1,1,8,.full),
  (1,1,16,.full),
  (11,0,4,.full),
  (3,1,5,row0 z25 0 [(2,0,8,.full),
  (11,0,4,row1 z25 0 [])])]),
  (7,1,4,.node 1221504 40 31 4 48 226 [11,4] []),
  (1,1,8,row5 6514688 227 [(11,0,4,row92 6514688 167 [])])]),
  (11,1,1,row2 z84 228 []),
  (18,1,0,row3 807974 0 [(1,0,5,row0 807974 229 [])])]),
  (3,0,6,.node z0 5 31 3 9 224 [3,3] [(19,0,0,.node z28 40 31 8 23 224 [132,3,17,101] [(1,0,4,.node z3 5 31 3 5 0 [5,1] [(18,1,0,.node z3 15 31 6 30 0 [5,34,14,9] [(1,0,4,.full)]),
  (1,0,4,.node 1221504 5 31 3 13 229 [2,3,1] [(7,1,2,row79 78176192 230 [(5,0,2,.full),
  (19,0,1,.full),
  (6,0,8,.full)])])])])]),
  (19,0,0,.node z0 5 31 5 39 224 [9,4,8,7] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1313 : Good 26 s1313 :=
  sound (known := []) (table := divisorTable) (t := t1313) (by decide +kernel) none_proven

private def s1482 : State := (131071,1,4611686018427387904,{127,367,5503,7621,131071})
private def t1482 : Trace :=
  row43 z14 231 [(3,1,4,.full),
  (9,1,1,.full),
  (5,0,8,.full),
  (3,0,3,.full),
  (19,0,0,.full),
  (11,1,1,row5 z4 232 [(9,0,4,.full),
  (5,0,8,.full)]),
  (18,1,0,row20 z4 233 [(1,0,5,.full),
  (9,0,8,.full),
  (5,0,16,.full)]),
  (1,0,5,.node z26 5 31 9 28 197 [215,200,33] [(1,0,8,row17 z35 234 [(9,0,2,.node z35 5 31 4 29 235 [5,3,3,3] [(5,0,2,.full),
  (1,0,4,.full)]),
  (5,0,4,.node 5852928 5 31 5 25 236 [13,5,9] [(1,0,4,.full),
  (8,1,2,.node 357826688 15 31 4 20 237 [2,13] [(3,0,4,.full),
  (5,0,2,.full),
  (7,0,2,row0 374587328 0 [(6,0,4,row8 z1 238 [(31,0,0,row51 z53 238 [(25,0,1,row80 z53 132 [])])])])])]),
  (1,0,8,.node 5852928 5 31 2 9 239 [2,1] [(8,1,2,row2 5852928 237 [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1482 : Good 24 s1482 :=
  sound (known := []) (table := divisorTable) (t := t1482) (by decide +kernel) none_proven

private def s1476 : State := (7621,1,35184372088832,{127,367,5503,7621})
private def t1476 : Trace :=
  .node 372872 15 19 6 19 240 [27,23,6] [(13,0,0,.full),
  (3,1,2,.full),
  (5,0,2,.full),
  (1,0,8,.full),
  (7,1,1,.full),
  (17,0,0,.boundary),
  (3,1,4,row3 z0 0 [(5,0,4,.full),
  (3,0,3,.full),
  (19,0,0,.full)]),
  (9,1,1,row3 z0 0 [(5,0,4,.full),
  (19,0,0,.node z0 15 31 4 56 130 [3,1,11] [])]),
  (5,0,8,row127 z0 241 [(3,0,3,.node z28 5 31 2 1 241 [3] [(1,0,2,row17 17897808 0 [(19,0,0,.full),
  (1,0,2,.full),
  (18,1,0,.full),
  (4,1,2,row0 17897808 242 [])]),
  (19,0,0,row138 3145722 241 [(1,0,4,.full),
  (18,1,0,.full),
  (1,0,8,.full),
  (1,1,8,.node 3145722 15 31 3 20 0 [6,1] [])]),
  (1,0,4,row0 z18 241 [(18,1,0,.full)])]),
  (1,0,8,row1 z18 0 [(19,0,0,row128 z14 0 [(11,1,1,.full),
  (18,1,0,.full),
  (1,0,16,.node 8386572 5 31 3 29 243 [3,1,1,1] [(1,0,5,.full),
  (1,1,16,.full),
  (2,1,5,.full)]),
  (1,0,5,.node 3145722 5 31 3 25 0 [1,3,2] [(1,0,8,.full),
  (1,1,4,row102 z41 242 [(5,0,4,row0 249723392 244 [(6,0,4,.full),
  (9,0,2,.node 18471673712 5 59 0 0 245 [] [(1,0,8,.full),
  (31,0,0,.full),
  (25,0,1,row51 z53 246 []),
  (4,0,3,.node 18471673712 5 59 0 0 224 [] [])])])])])]),
  (11,1,1,row0 z84 228 []),
  (18,1,0,.node z18 40 31 7 2 247 [123] [])]),
  (19,0,0,.node z18 15 31 5 35 241 [1,16,13] [(11,1,1,.node z84 5 31 5 16 248 [23] []),
  (18,1,0,.node z3 15 31 5 50 249 [27,1,2] [(1,0,16,row0 z14 249 [(1,0,5,.node z26 15 31 3 36 241 [3,4] [(1,0,16,.full)])])])])]),
  (3,0,3,.node z0 5 31 2 9 0 [1,2] [(19,0,0,.node z28 5 31 3 21 0 [3,1,3] [(1,0,4,row44 z18 0 [(18,1,0,.node z18 15 31 4 28 0 [3,11,1] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1476 : Good 25 s1476 :=
  sound (known := [(24,s1482)]) (table := divisorTable) (t := t1476) (by decide +kernel) (add_proven n1482 none_proven)

private def s1619 : State := (524287,0,19342813113834066795298816,{37,127,367,5503,8191,79103,524287})
private def t1619 : Trace :=
  .node z9 5 31 5 196 90 [12,3,11] [(7,0,16,.node z3 15 31 5 228 250 [18,3,1,8] [(1,0,32,.node z14 5 31 2 96 90 [1,2] [(1,0,10,.node z8 15 31 3 72 251 [2,5] [(1,0,8,row42 z26 0 [(1,0,16,row122 z35 252 [(6,0,4,row20 z33 252 [(1,0,16,.full),
  (5,0,16,row1 z33 253 [])]),
  (1,0,32,row3 20250368 252 [(8,0,4,row0 z108 254 [(3,0,5,row0 z108 255 [])])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1619 : Good 23 s1619 :=
  sound (known := []) (table := divisorTable) (t := t1619) (by decide +kernel) none_proven

private def s1655 : State := (365851,0,4611686018427387904,{127,367,5503,8191,365851})
private def t1655 : Trace :=
  .node z0 5 31 3 18 256 [3,3] [(3,0,3,row0 z9 256 [(19,0,0,.full),
  (1,0,8,row19 z9 0 [(7,0,2,.full)]),
  (7,0,2,.node z9 15 31 5 20 0 [5,25] [])]),
  (19,0,0,row21 z3 256 [(7,0,8,row70 z14 0 [(1,0,16,row5 z8 130 [(1,0,5,row87 z41 0 [(1,0,4,.full),
  (1,0,16,.full),
  (5,0,2,.full),
  (5,0,16,row0 46828928 257 [(7,0,2,row3 93657854 258 [(1,0,16,.full)])])]),
  (1,0,16,row47 z8 130 [])]),
  (1,0,5,.node z8 5 31 3 44 0 [1,1,5] [(1,0,8,row139 z26 0 [(1,0,8,.node 11707232 5 31 7 44 0 [30,61,19] [(1,0,16,.full),
  (5,0,2,row5 z5 259 [(5,0,2,row3 z33 259 [(5,0,4,row0 z33 260 [])])])])])])]),
  (1,0,32,row6 z14 0 [(1,0,5,.node z14 5 31 5 40 0 [4,21] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1655 : Good 23 s1655 :=
  sound (known := []) (table := divisorTable) (t := t1655) (by decide +kernel) none_proven

private def s1692 : State := (131071,1,151115727451828646838272,{103,127,5503,8191,108631,131071})
private def t1692 : Trace :=
  row18 z14 261 [(3,1,4,.full),
  (2,1,3,.full),
  (9,1,2,.full),
  (3,1,8,.full),
  (11,0,1,.full),
  (5,0,8,.full),
  (19,0,0,.full),
  (11,1,2,.node z76 15 31 4 98 262 [11,3,1] [(7,0,4,.full),
  (5,0,16,.full),
  (3,0,3,.full),
  (3,0,5,.full)]),
  (18,1,0,.node z76 15 31 6 70 263 [37,11,10] [(7,0,8,.full),
  (1,0,6,.full),
  (5,0,32,.full),
  (3,0,5,.full),
  (3,0,9,.full)]),
  (7,0,8,row127 z91 264 [(1,0,6,.full),
  (1,0,32,.full),
  (5,0,16,.node 8386572 5 31 10 67 265 [328,303,191] [(3,0,5,.node 7063622144 5 57 2 9 266 [1,2] [(1,1,4,.full),
  (3,0,8,.full),
  (17,1,1,.full),
  (1,1,3,.full),
  (5,0,16,.full),
  (10,1,2,.full),
  (7,1,4,.full),
  (11,1,2,.full),
  (21,1,1,.full),
  (6,1,16,.full),
  (7,1,8,.full),
  (31,0,0,.full),
  (9,0,16,.full),
  (8,1,8,.node 137422045184 5 61 2 18 267 [1,2] [(5,0,5,.full),
  (25,0,1,.full),
  (9,0,3,.full),
  (13,0,4,.full),
  (17,0,4,.node 137422045184 5 61 2 8 0 [3] [])]),
  (5,0,5,.node 4260888608 40 56 6 15 268 [41,2,9,11] []),
  (25,0,1,.node z63 5 57 6 29 269 [32,7,7,9] [(13,0,2,.full)]),
  (2,1,17,.node 6910533804 15 57 4 12 270 [14,1] []),
  (9,0,3,.node z63 5 57 1 1 271 [1] [(13,0,1,.node 27859789824 5 59 3 7 272 [3,1,2] [(11,1,2,.node 27859789824 5 59 1 2 0 [1] [])])])]),
  (1,1,16,row1 z6 273 [(5,0,5,row4 z1 274 [(3,0,4,.full),
  (31,0,0,row4 z1 0 [])]),
  (3,0,16,.node z6 40 31 9 78 275 [458,14,9,23] [])]),
  (2,1,6,row57 33546284 0 [(2,0,16,.node 33546284 15 31 7 18 0 [46,73] [])])]),
  (3,0,5,.node z64 5 31 2 42 276 [1,1,1] [(1,1,8,.node z64 40 31 7 26 274 [48,43,34] [])])]),
  (1,0,6,.node z26 5 31 4 50 202 [4,7,2] [(1,0,16,.node z35 5 31 4 51 277 [1,9,1,2] [(5,0,8,row129 z6 278 [(1,0,8,.full),
  (3,0,3,.full),
  (2,1,8,.node 33546252 15 31 7 18 0 [46,73] []),
  (3,0,16,.node z6 15 31 5 19 279 [7,12,11] [])]),
  (1,0,16,row129 z76 280 [(3,0,3,row17 z7 281 [(3,0,8,.full),
  (2,1,4,.full),
  (9,0,2,.full)])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1692 : Good 23 s1692 :=
  sound (known := []) (table := divisorTable) (t := t1692) (by decide +kernel) none_proven

private def s1795 : State := (196583,0,9223372036854775808,{103,127,5503,108631,196583})
private def t1795 : Trace :=
  row39 z0 282 [(11,0,1,.full),
  (19,0,0,row20 z14 283 [(1,0,32,row53 z14 204 [(1,0,6,row20 z85 202 [(1,0,16,row30 z33 284 [(4,0,4,.full),
  (1,0,16,.full),
  (19,0,1,.node 805203968 5 31 3 24 85 [3,2] [(5,0,8,.full),
  (7,0,8,row4 z1 285 [(12,0,2,.full),
  (11,0,4,.full),
  (31,0,0,.full)]),
  (12,0,2,.node z25 40 31 4 8 286 [13] [(11,0,2,row14 z1 0 [(31,0,0,row14 z1 0 [])])])]),
  (5,0,16,row3 z33 287 [])]),
  (4,0,4,row1 z41 288 [(5,0,8,row105 z41 289 [])])])]),
  (1,0,6,.node z14 5 31 5 40 202 [10,15] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1795 : Good 23 s1795 :=
  sound (known := []) (table := divisorTable) (t := t1795) (by decide +kernel) none_proven

private def s1816 : State := (210943,1,2361183241434822606848,{127,5503,8191,108631,210943})
private def t1816 : Trace :=
  .node z18 40 31 9 11 282 [125,176,200] [(5,0,4,row17 z14 282 [(1,0,16,.full),
  (19,0,0,.full),
  (11,1,1,.full),
  (18,1,0,.full),
  (1,1,8,.full),
  (1,0,3,.full)]),
  (19,0,0,.node z83 5 31 3 3 282 [1,5] [(11,1,1,row6 z3 262 [(7,0,2,row0 z5 290 [(1,0,8,.full),
  (1,0,32,.full),
  (5,0,8,row5 z5 0 [])]),
  (1,0,16,row0 199753472 290 [(8,0,16,row0 199753472 0 [])])]),
  (18,1,0,row9 z14 282 [(7,0,4,.node z8 15 31 6 32 291 [53] [(1,0,16,.full),
  (1,0,3,.full),
  (1,0,64,.full)]),
  (1,0,32,row0 265786068 292 [(1,0,3,.full)]),
  (1,0,3,row78 z26 202 [(1,0,32,.node z5 5 31 3 64 202 [5] [(1,0,32,.full),
  (5,0,8,.full)])])]),
  (7,0,4,.node z14 5 31 5 97 202 [8,2,15] [(1,0,16,row17 z8 293 [(1,1,8,.full),
  (1,0,3,.full),
  (1,0,16,.node 333714432 5 31 2 35 294 [1,1,1] [(1,1,16,.full),
  (2,1,3,.full),
  (1,1,32,.full),
  (11,1,2,.full),
  (17,1,1,.full),
  (1,1,5,.full),
  (10,1,4,.node 333714432 5 31 3 22 0 [3,1,1] [])])]),
  (1,1,8,row5 z8 295 [(1,0,3,.full),
  (1,0,16,.node z8 15 31 4 16 296 [13] [])]),
  (1,0,3,.node z26 5 31 3 41 202 [4,1,1] [(1,0,8,.node 12581358 5 31 3 25 202 [1,3,2] [(1,0,8,.full),
  (1,1,4,.full),
  (1,1,16,.node 12581358 5 31 6 24 0 [31,19] [])]),
  (1,0,16,.node z35 15 31 5 41 202 [20,7,3] [(1,1,4,row43 z33 202 [(1,0,8,.full),
  (5,0,8,row5 z33 297 [])]),
  (1,0,16,.node z64 5 31 2 9 0 [1,2] [(1,1,8,row0 z5 298 [(5,0,4,.full)])])])])]),
  (1,0,32,row17 z14 202 [(1,1,16,row0 z14 295 [(1,0,3,.full)]),
  (1,0,3,.node z26 5 31 2 33 202 [1,1] [(1,0,16,row128 z35 202 [(1,0,16,row17 z65 0 [(1,1,8,row0 402651968 298 [(6,0,16,row0 402651968 298 [])])])])])]),
  (1,1,16,row0 z14 295 [(1,0,3,.node z14 15 31 3 40 295 [1,6] [])])]),
  (11,1,1,row93 z84 262 []),
  (18,1,0,row1 z9 282 [(7,0,4,row9 z14 202 [(1,0,3,.node z14 15 31 12 48 202 [1969,1870] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1816 : Good 23 s1816 :=
  sound (known := []) (table := divisorTable) (t := t1816) (by decide +kernel) none_proven

private def s1884 : State := (262111,1,36893488147419103232,{103,127,5503,108631,262111})
private def t1884 : Trace :=
  .node z0 5 31 2 5 282 [2,1] [(1,0,16,.node z0 40 31 8 15 282 [127,2,103,20] [(19,0,0,.node z14 5 31 2 67 283 [1,1,1] [(11,1,2,row21 z5 262 [(1,0,16,.full),
  (3,0,3,.full),
  (5,0,16,row45 z99 0 [(5,0,3,row0 199753472 85 [(8,0,4,row0 199753472 85 [])])])]),
  (18,1,0,row1 z5 299 [(1,0,32,.full),
  (1,0,6,.full),
  (3,0,5,.full),
  (5,0,32,row1 z99 273 [(5,0,5,row0 z99 274 [])])]),
  (1,0,32,row127 z91 264 [(1,0,6,.full),
  (3,0,5,row6 z65 300 [(1,1,8,row5 z65 301 [])])]),
  (1,0,6,.node z26 5 31 3 49 202 [4,1,1] [(1,0,16,.node z35 5 31 3 51 202 [1,1,2,1] [(1,1,8,row63 z33 284 [(1,0,8,.full),
  (19,0,1,.node 357826688 5 31 2 8 85 [1] [(5,0,4,.full),
  (6,0,8,.full),
  (7,0,4,row10 z111 302 [(31,0,0,.full),
  (19,0,2,row10 z111 0 [])])]),
  (5,0,8,.node z33 15 31 3 16 303 [7] [])]),
  (1,0,16,.node z35 15 31 5 19 304 [5,6,19] [])])])])]),
  (19,0,0,.node z18 15 31 5 76 282 [13,3,12] [(11,1,2,.node z84 5 31 3 34 262 [1,5] []),
  (18,1,0,.node z3 5 31 10 12 282 [686,91] [(1,0,32,row1 z14 204 [(1,0,6,row18 z26 202 [(1,0,32,row18 z33 305 [(1,0,32,.full),
  (19,0,1,.node 357826688 15 31 2 48 85 [2,1] [(5,0,16,.full),
  (7,0,16,row4 z1 306 [(11,0,8,.full),
  (31,0,0,.full)])]),
  (5,0,32,.node z33 5 31 3 34 307 [4,1] [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1884 : Good 23 s1884 :=
  sound (known := []) (table := divisorTable) (t := t1884) (by decide +kernel) none_proven

private def s1948 : State := (5853647,0,162259276829213363391578010288128,{127,367,5503,8191,524287,4194271,5853647})
private def t1948 : Trace :=
  row73 z5 308 [(5,0,16,row2 z6 309 [(3,0,16,.node 96195104 5 31 3 130 310 [3,1] [(5,0,6,.full),
  (5,0,10,.node z1 5 56 2 14 311 [1,1,1] [(5,0,16,.node z1 15 56 4 14 312 [5,6,4] [(11,0,3,row118 z1 313 [(31,0,0,.node 23976538112 5 59 1 2 314 [1] [(10,0,1,.full),
  (12,0,1,.full)])]),
  (31,0,0,.node z52 15 56 4 10 315 [7,7] [(19,0,2,.node 4261412864 15 56 3 4 316 [7] [(25,0,1,.node 5994134528 5 57 3 2 0 [5] [(10,0,1,.full)])])])]),
  (11,0,3,row8 z1 313 [(31,0,0,row8 z1 313 [])]),
  (31,0,0,.node z1 5 56 4 14 312 [3,5,3] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1948 : Good 20 s1948 :=
  sound (known := []) (table := divisorTable) (t := t1948) (by decide +kernel) none_proven

private def s1983 : State := (1397761,1,154742504910672534362390528,{367,121951,131071,1048447,1397761})
private def t1983 : Trace :=
  .node 2926824 5 31 4 41 0 [4,7,2] [(1,0,8,.node 5853648 5 31 4 25 317 [7,2,3] [(1,0,8,.full),
  (3,1,2,.full),
  (5,0,4,row2 z41 318 [(4,1,2,.full),
  (1,1,8,.full),
  (2,1,4,.full),
  (3,0,16,.node 805300008 40 31 11 43 319 [251,832,76,849] [(15,1,1,.full),
  (5,0,4,.full),
  (1,1,16,.full),
  (11,0,2,.node z53 5 58 6 7 320 [33,15,4] [(3,1,8,.full),
  (1,0,3,.full),
  (5,0,8,.full),
  (31,0,0,.full),
  (2,1,16,.full),
  (1,1,3,.full),
  (9,1,4,.full),
  (3,1,16,.node 98515034312 5 61 4 38 321 [3,8,3] [(13,0,2,.full),
  (25,0,1,.full),
  (1,0,9,.full),
  (3,0,9,.node 183207329792 5 61 4 24 0 [5,7] [(17,0,1,.node 197030068622 5 61 1 4 0 [1] [(1,0,4,.node 197030068622 15 61 5 4 322 [29] [])])])]),
  (13,0,2,.node 12883310592 5 58 2 3 0 [1,2] [(25,0,1,.node 51539607552 5 60 1 1 0 [1] [(11,1,1,.full),
  (34,1,0,.node 51539607552 15 60 2 16 323 [3] [])]),
  (11,1,2,.node 24628758578 5 59 4 2 224 [11] [(1,0,3,.full)])]),
  (25,0,1,.node 12883310592 5 58 2 3 324 [1,1] [(11,1,2,.node 12883310592 5 58 3 2 224 [5] [])])]),
  (11,1,2,.node 1025956574 15 31 7 22 47 [9,9,100] [(1,0,3,row23 z17 47 [(5,0,2,row4 z1 47 [(31,0,0,row4 z1 47 [])])])]),
  (3,1,16,.node 805300008 15 31 3 10 325 [6,1] [])]),
  (15,1,1,row0 249755648 326 [(5,0,2,.full),
  (11,0,1,row77 249755648 327 [])]),
  (5,0,4,row17 249755648 328 [(11,0,2,row0 249755648 329 [])])]),
  (4,1,2,.node 5853648 15 31 3 12 330 [2,5] [])]),
  (1,0,16,.node z35 5 31 3 33 0 [5,1] [(3,1,2,row54 z7 331 [(5,0,2,.full),
  (1,0,8,.full),
  (9,0,2,.node z33 5 31 3 56 0 [1,3,1] [(5,0,4,row126 z33 297 [])])]),
  (5,0,4,.node z64 5 31 4 49 332 [5,3,5] [(1,0,8,.full),
  (4,1,2,.full),
  (1,1,4,.full)]),
  (1,0,16,.node z64 5 31 2 9 333 [1,1] [(4,1,2,row0 z7 330 [(9,0,2,row6 z7 334 [])]),
  (1,1,8,.node z64 40 31 6 12 298 [17,43] [])])]),
  (3,1,2,.node 2926824 15 31 12 52 331 [3261,525,126] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1983 : Good 21 s1983 :=
  sound (known := []) (table := divisorTable) (t := t1983) (by decide +kernel) none_proven

private def s2067 : State := (262111,1,147573952589676412928,{127,367,5503,121951,262111})
private def t2067 : Trace :=
  row127 z0 335 [(3,0,3,.node z0 40 31 5 17 335 [15,16] [(1,0,4,row17 z18 335 [(19,0,0,.full),
  (1,0,4,row130 5853648 335 [(18,1,0,.full),
  (3,1,2,.full),
  (4,1,2,row3 5853648 330 [])]),
  (18,1,0,row0 z18 335 [])]),
  (19,0,0,row17 z3 335 [(1,0,8,.node 5853648 5 31 3 49 336 [1,3,2] [(18,1,0,.full),
  (1,0,8,.full),
  (3,1,2,.full),
  (1,1,8,.full),
  (4,1,2,row5 z5 330 [(5,0,4,row92 z5 330 [])])]),
  (18,1,0,row6 z3 335 [(1,0,16,.full)]),
  (1,0,16,row17 2926824 0 [(3,1,2,row0 2926824 331 [])])])]),
  (1,0,16,.node z0 5 31 3 3 335 [3,3] [(19,0,0,.node z3 15 31 5 67 337 [7,20,2] [(11,1,1,row6 z3 338 [(1,0,16,row0 z98 339 [(5,0,3,row0 z98 0 [])])]),
  (18,1,0,row9 z14 335 [(1,0,32,.node z14 5 31 2 4 340 [1] [(1,0,5,.full)]),
  (1,0,5,row78 z26 0 [(1,0,32,row73 z5 0 [(1,0,32,.full),
  (5,0,8,.node z33 40 31 8 38 341 [3,164,81] [(5,0,16,row77 249755648 342 [(11,0,2,.full)])])])])]),
  (1,0,32,row17 z14 0 [(1,0,5,.node z26 5 31 6 33 0 [45,5] [(1,0,16,.node z35 5 31 3 33 0 [5,1] [(3,1,2,row43 z33 331 [(1,0,8,.full),
  (5,0,8,row5 z33 297 [])]),
  (1,0,16,row17 z65 0 [(4,1,2,row0 846703626 343 []),
  (1,1,8,row2 z65 0 [])])])])])])]),
  (19,0,0,.node z18 5 31 4 67 335 [2,5,5] [(11,1,1,row6 z84 338 []),
  (18,1,0,.node z18 15 31 5 66 337 [16,13] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2067 : Good 23 s2067 :=
  sound (known := []) (table := divisorTable) (t := t2067) (by decide +kernel) none_proven

private def s1929 : State := (121951,1,4611686018427387904,{127,367,5503,8191,121951})
private def t1929 : Trace :=
  row129 z0 344 [(17,0,0,.node z9 40 31 10 67 345 [227,643,127] [(3,1,4,.full),
  (9,1,1,.full),
  (3,1,8,.full),
  (5,0,8,.full),
  (3,0,3,.full),
  (19,0,0,.node z4 5 31 4 129 337 [7,3] [(11,1,1,.full),
  (18,1,0,.full),
  (7,0,8,.full),
  (1,0,64,.full),
  (1,0,5,.full),
  (3,1,16,.node z5 5 31 3 166 346 [1,1,1,1] [(5,0,16,.full),
  (5,0,32,.node z5 5 31 4 102 347 [4,3,3,2] [])]),
  (1,1,64,.node z4 5 31 2 70 130 [1,1,1] [(5,0,32,.full)]),
  (5,0,32,.node 8386572 5 31 4 193 348 [4,5,3] [(4,1,16,.boundary),
  (2,1,5,row81 z5 0 [(5,0,8,.node 33546284 5 31 3 26 0 [1,1,4] [(2,0,16,.node 33546284 40 31 7 26 0 [26,15,83] [])])])])]),
  (11,1,1,row6 z9 338 [(7,0,4,row5 z4 339 [(1,0,32,.full),
  (5,0,8,.full)])]),
  (18,1,0,row9 z14 335 [(7,0,8,row69 z4 130 [(1,0,5,.full),
  (1,0,64,.full),
  (5,0,16,.full)]),
  (1,0,5,.node z26 15 31 5 80 0 [25,4] [(1,0,32,.node z7 5 31 3 74 0 [1,1,3] [(5,0,8,.full),
  (1,0,32,.full),
  (9,0,8,.node z7 5 31 4 42 0 [3,2,7] [])])])]),
  (7,0,8,row128 z8 0 [(1,0,5,.boundary),
  (1,0,32,.node z8 15 31 4 33 130 [9,5] [])])]),
  (3,1,4,.node z0 5 31 10 8 335 [755] [(5,0,4,.full),
  (3,0,3,.full),
  (19,0,0,row9 z3 335 [(7,0,4,.full),
  (1,0,32,.full)])]),
  (9,1,1,row3 z0 335 [(5,0,4,row5 z0 335 [(1,0,16,.full),
  (19,0,0,.full)]),
  (19,0,0,row9 z9 335 [(7,0,4,.node z9 40 31 7 112 130 [7,77,41] [])])]),
  (3,1,8,row20 z0 335 [(3,0,3,row3 z28 335 [(19,0,0,row6 z85 335 [(1,0,8,.full),
  (1,0,16,.full),
  (4,0,4,row2 z5 349 [(5,0,8,.full)])]),
  (1,0,8,row46 z28 335 [])]),
  (19,0,0,row45 z3 335 [(1,0,32,.node z3 15 31 7 34 130 [93,25] [])])]),
  (5,0,8,.boundary),
  (3,0,3,row138 z0 335 [(19,0,0,.node z28 5 31 6 37 335 [19,20,14] [(1,0,8,.node z18 5 31 6 21 335 [6,27,19] [(18,1,0,row5 z9 335 [(7,0,2,row9 z3 0 [(1,0,4,.node z3 15 31 5 40 0 [3,25] [])])])])])]),
  (19,0,0,.node z0 5 31 5 83 335 [7,5,7,5] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1929 : Good 24 s1929 :=
  sound (known := [(20,s1948),(21,s1983),(23,s2067)]) (table := divisorTable) (t := t1929) (by decide +kernel) (add_proven n1948 (add_proven n1983 (add_proven n2067 none_proven)))

private def s2139 : State := (1048573,0,158456325028528675187087900672,{37,103,127,367,8191,131071,132071,1048573})
private def t2139 : Trace :=
  .node z76 5 31 3 78 350 [2,2,1,1] [(5,0,10,.full),
  (1,0,11,.full),
  (5,0,32,.full),
  (3,0,18,.node 53995064 15 31 7 22 351 [40,11,67] [(1,0,10,.node z108 5 31 5 18 352 [20,3] [(3,0,16,.full),
  (3,0,9,row0 z108 0 [])]),
  (3,0,64,.node z7 15 31 6 70 352 [42,13,3] [(9,0,8,.node z12 5 31 3 36 352 [3,2] [(15,0,3,.full),
  (3,0,17,row86 z1 137 [(13,0,3,.full),
  (3,0,16,.full),
  (6,0,5,row51 z53 0 [(31,0,0,.full),
  (25,0,1,row10 2069071948994 148 [])]),
  (31,0,0,.node z1 15 56 3 6 353 [5,2] [])]),
  (6,0,9,row86 z1 137 [(13,0,3,.full),
  (3,0,16,.full),
  (11,0,4,.node z1 5 56 6 6 0 [37,12] [(31,0,0,row80 z53 0 [(25,0,1,.full),
  (25,0,2,.node 54858984008 5 60 0 0 354 [] [(3,0,3,.node 54858984008 5 60 3 64 354 [5] [])])])]),
  (31,0,0,.node z1 15 56 3 6 0 [5,2] [])]),
  (13,0,6,row8 z1 355 [(3,0,16,.full),
  (11,0,4,row4 z1 355 [(31,0,0,row4 z1 356 [])]),
  (31,0,0,row8 z1 355 [])]),
  (3,0,64,.node 1073473088 40 31 8 44 357 [76,25,141] [(6,0,10,row84 z1 0 [(11,0,4,row14 z1 0 [(31,0,0,row14 z1 0 [])]),
  (31,0,0,row86 z1 0 [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2139 : Good 21 s2139 :=
  sound (known := []) (table := divisorTable) (t := t2139) (by decide +kernel) none_proven

private def s2211 : State := (162947,0,75557863725914323419136,{103,127,5503,8191,131071,162947})
private def t2211 : Trace :=
  .node z0 5 31 5 52 358 [10,13,3] [(11,0,1,.full),
  (5,0,8,row1 z4 359 [(1,0,32,.full),
  (19,0,0,.full),
  (1,0,6,.full),
  (5,0,8,.node z4 5 31 3 66 0 [5,1] [])]),
  (19,0,0,.node z3 5 31 4 44 358 [9,1,2] [(7,0,8,.node z14 5 31 4 210 97 [2,3,1,7] [(1,0,32,.node z8 15 31 7 18 97 [55,61] [(1,0,6,.full),
  (1,0,32,.node z91 5 31 4 22 0 [7,3,2] [(5,0,8,.full),
  (3,0,5,.full)])]),
  (1,0,6,row61 z26 0 [(1,0,16,row74 z4 0 [(1,0,16,.node z20 5 31 4 70 0 [2,5,6] [(5,0,2,.full),
  (1,0,32,.full),
  (5,0,8,row6 z33 360 [(19,0,1,.full),
  (9,0,2,.full),
  (5,0,16,.full)]),
  (19,0,1,.node z20 15 31 3 34 0 [3,4] [])]),
  (5,0,2,.node z5 5 31 4 82 0 [3,5,4] [(5,0,4,.node z5 15 31 6 42 0 [13,25,21] [])])]),
  (1,0,32,row70 z4 0 [(5,0,2,.node z35 5 31 3 106 0 [1,3,1,2] [(1,0,16,row53 z5 0 [(5,0,4,row1 z6 0 [(3,0,8,row105 z6 298 [])])])])])])]),
  (1,0,64,row20 z14 97 [(1,0,6,row65 z26 0 [(1,0,32,.node z4 5 31 4 66 0 [5,7] [(5,0,4,.node z35 5 31 7 98 0 [77,11,18] [(1,0,16,row53 z76 0 [(3,0,3,.full)])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2211 : Good 23 s2211 :=
  sound (known := []) (table := divisorTable) (t := t2211) (by decide +kernel) none_proven

private def s2296 : State := (524287,0,10141204801825835211973625643008,{103,367,8191,131071,195071,407221,524287})
private def t2296 : Trace :=
  .node z31 5 31 4 178 0 [3,5,2,2] [(7,0,4,.node z77 5 31 5 74 0 [5,4,15] [(1,0,32,.full),
  (5,0,3,.full),
  (1,0,64,.full),
  (5,0,4,.full),
  (6,0,8,.node z5 5 31 3 10 184 [3,2] [(5,0,16,row46 z20 361 [(19,0,1,row3 z7 0 [(9,0,2,.node z42 15 31 2 10 362 [2,1] [(3,0,64,.node 3078240392 5 56 5 10 363 [9,14] [(11,0,2,.full),
  (31,0,0,.full),
  (3,0,5,row10 538111702816 364 [])]),
  (11,0,2,row84 z1 0 [(31,0,0,.node z1 15 56 3 6 0 [4,3] [])])])])])])]),
  (1,0,64,row15 z77 0 [(5,0,3,.full),
  (5,0,8,.full),
  (3,0,5,.node 53995064 15 31 4 52 365 [13,1,1] [(6,0,4,.full),
  (3,0,32,.node z7 5 31 3 48 365 [3,1] [(9,0,2,.full)])]),
  (6,0,16,.node z77 5 31 3 22 184 [3,1,2] [])]),
  (5,0,3,.node z39 5 31 4 108 0 [1,6,5,2] [(5,0,2,row34 z6 184 [(3,0,16,.full),
  (6,0,2,.full),
  (5,0,8,.node 619331072 5 31 4 24 366 [8,3] [(3,0,16,.full),
  (5,0,8,.full),
  (9,0,8,row0 z109 367 [(11,0,4,row23 z109 367 [(1,0,16,row4 z47 367 [(31,0,0,row4 z47 367 [(1,0,32,.full)]),
  (1,0,32,row4 z47 368 [])])]),
  (1,0,32,row36 z1 367 [(31,0,0,.node z1 5 56 3 64 369 [5] [])])])]),
  (3,0,32,row6 z78 184 [(5,0,16,.node z78 40 31 5 40 370 [16,13] [])])]),
  (3,0,32,row64 z77 0 [(6,0,4,.node z77 15 31 5 20 184 [6,23] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2296 : Good 21 s2296 :=
  sound (known := []) (table := divisorTable) (t := t2296) (by decide +kernel) none_proven

private def s2345 : State := (2096893,0,83076749736557242056487941267521536,{37,5503,131071,195071,1048573,1209631,2096893})
private def t2345 : Trace :=
  .node z4 5 31 4 88 0 [1,5,6] [(5,0,4,row100 z77 0 [(3,0,16,row1 z6 0 [(6,0,4,.full),
  (3,0,32,.node z25 15 31 5 6 371 [11,15] [(3,0,9,.full),
  (6,0,5,row10 236507201024 372 [(5,0,16,.full),
  (11,0,2,.full),
  (31,0,0,.full),
  (19,0,1,.full),
  (9,0,32,row10 236507201024 0 [])]),
  (5,0,64,row82 z1 373 [(8,0,5,row72 z1 47 [(11,0,2,row4 z52 374 [(31,0,0,.full),
  (19,0,1,.full)]),
  (31,0,0,row4 z52 375 [(19,0,1,.full)])]),
  (11,0,8,.node z1 5 56 3 4 376 [5] [(31,0,0,row108 z52 377 [(19,0,2,.node 369300078464 5 61 2 6 378 [1,1] [(9,0,5,.full),
  (7,0,128,.node 369300078464 5 61 2 6 379 [1,1] [])])])]),
  (31,0,0,.node z52 5 56 3 6 373 [4,1] [(19,0,2,.node z52 15 56 3 2 380 [7] [])])]),
  (8,0,5,row8 z1 47 [(11,0,2,row8 z1 47 [(31,0,0,row72 z1 47 [])]),
  (31,0,0,row8 z1 47 [])]),
  (11,0,8,row14 z1 381 [(31,0,0,row14 z1 382 [])])])]),
  (6,0,4,row47 z6 383 [(3,0,32,.node z78 5 31 2 146 383 [1,1,1] [(5,0,8,.full)])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2345 : Good 18 s2345 :=
  sound (known := []) (table := divisorTable) (t := t2345) (by decide +kernel) none_proven

private def s2445 : State := (5591041,0,20769187434139310514121985316880384,{37,1048573,1209631,3145327,4194271,5591041})
private def t2445 : Trace :=
  row16 z78 384 [(3,0,4,.full),
  (3,0,16,.node 619331072 5 31 4 92 385 [3,2,3,5] [(5,0,4,.full),
  (3,0,3,row1 1610407424 298 [(9,0,1,row14 z1 298 [(5,0,4,.full),
  (1,0,16,.node z104 5 58 1 4 0 [1] [(9,0,1,.full),
  (31,0,0,.full),
  (1,0,16,.full),
  (11,0,2,row10 4520588162523 386 [])]),
  (9,0,1,.node z1 15 56 4 50 387 [12,2,1] [(31,0,0,.full)]),
  (31,0,0,row14 z1 0 [])]),
  (5,0,8,.node z1 5 56 2 10 0 [2,1] [(9,0,2,.node z1 5 56 4 6 387 [9,3] [(31,0,0,row82 2477324288 387 [(11,0,1,.node z104 5 58 2 18 388 [2,1] [(11,0,1,row10 206132150144 389 [(7,0,4,row10 206132150144 390 [])])])])]),
  (31,0,0,.node z1 5 56 2 10 0 [2,1] [])]),
  (9,0,2,row86 z1 0 [(31,0,0,row86 z1 387 [])])]),
  (9,0,4,.node z109 5 31 3 12 391 [2,3] [(5,0,16,.node z109 15 31 4 28 0 [5,7,2] [(1,0,16,.node z1 5 56 3 82 0 [1,1,3] [(9,0,4,.node z1 5 56 4 42 387 [3,2,8] [(11,0,2,.node z1 5 56 7 20 387 [15,85] [(31,0,0,row14 z47 387 [(1,0,8,row14 z47 392 [])])]),
  (31,0,0,row90 z47 387 [(1,0,16,.node z47 5 56 2 10 392 [2,1] [])])]),
  (11,0,2,.node z1 5 56 2 40 0 [1,2] [(31,0,0,.node z1 5 56 3 40 0 [1,5] [])]),
  (31,0,0,.node z1 5 56 4 82 0 [3,2,8] [])])]),
  (1,0,32,.node 1610407424 15 31 4 84 393 [5,2,7] [(9,0,4,.node z25 15 31 11 42 394 [433,212,1202] [(11,0,2,.node z1 5 56 2 20 395 [1,2] [(31,0,0,.node z1 5 56 2 20 396 [1,2] [])])])])])]),
  (5,0,4,row40 z108 397 [(3,0,3,row1 z108 298 [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2445 : Good 15 s2445 :=
  sound (known := []) (table := divisorTable) (t := t2445) (by decide +kernel) none_proven

private def s2380 : State := (196583,0,151115727451828646838272,{37,103,127,367,5503,131071,196583})
private def t2380 : Trace :=
  .node z0 5 31 3 204 90 [2,2,1,1] [(11,0,2,row6 z85 250 [(3,0,6,.full),
  (1,0,9,.full),
  (19,0,0,.full),
  (1,0,10,row27 z41 251 [(1,0,32,.full),
  (4,0,8,.full),
  (5,0,4,.full),
  (2,0,9,row2 z41 0 [(5,0,8,row0 z7 258 [(9,0,2,row1 z12 258 [(3,0,16,row8 z1 0 [(31,0,0,row8 z1 0 [])])])])]),
  (5,0,32,.node z41 15 31 8 26 258 [137,93,9] [])]),
  (4,0,32,row103 z85 398 [])]),
  (3,0,12,.node z0 15 31 10 116 0 [85,113,151,634] [(1,0,5,.node z85 15 31 6 6 0 [5,53] [(19,0,0,.full),
  (1,0,8,.full),
  (4,0,4,row2 z20 399 [(5,0,2,.full),
  (19,0,1,row1 z20 399 [])])]),
  (19,0,0,.node z85 5 31 3 148 0 [2,3,1] [(1,0,32,.full),
  (1,0,64,.full),
  (4,0,16,row68 z4 0 [(5,0,8,.node z91 5 31 2 164 0 [1,1,1] [(3,0,6,.node z91 40 31 9 104 400 [293,150,56] [])])])])]),
  (1,0,17,row140 z0 0 [(19,0,0,.node z31 5 31 5 176 97 [9,12,3] [(1,0,64,row85 z4 401 [(5,0,5,.full),
  (4,0,16,.full),
  (5,0,8,.full)]),
  (5,0,5,.node z4 5 31 4 102 0 [2,1,4,7] [(4,0,4,row30 z7 399 [(5,0,2,.full),
  (3,0,16,.full),
  (5,0,8,.full),
  (1,0,3,.full),
  (5,0,16,.full),
  (9,0,2,.node z12 5 31 4 52 402 [4,7,2] [(3,0,32,.node 619331072 5 31 3 52 0 [3,1,2] [(9,0,8,.node z42 5 31 4 82 403 [2,3,7] [(11,0,2,.node z42 15 31 6 42 0 [7,17,35] [])])])])]),
  (5,0,2,.node z5 5 31 5 96 184 [11,13] [(3,0,16,row22 4261412864 404 [(5,0,8,.full),
  (3,0,16,.full),
  (12,0,2,.full),
  (11,0,4,.full),
  (31,0,0,.full),
  (1,0,33,.full),
  (25,0,1,.full)]),
  (5,0,8,.node z6 15 31 4 28 184 [1,1,13] [(3,0,16,.node z78 15 31 6 94 405 [3,12,11,25,9] [(5,0,8,.full)])])])])])]),
  (19,0,0,.node z3 5 31 6 204 90 [16,24,6,7] [(1,0,128,.node z31 40 31 9 206 250 [33,50,287,57,76] [(5,0,10,.node z14 5 31 2 176 0 [1,1,1] [(1,0,6,.node z26 5 31 4 44 0 [5,6,2] [(1,0,32,.node z85 15 31 6 102 0 [3,25,11,19] [(4,0,4,.node z4 15 31 4 52 349 [1,5,9] [(5,0,2,.node z39 5 31 2 88 349 [1,1,1] [(1,0,8,.boundary),
  (3,0,4,row83 z39 349 [])])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2380 : Good 23 s2380 :=
  sound (known := [(15,s2445)]) (table := divisorTable) (t := t2380) (by decide +kernel) (add_proven n2445 none_proven)

private def s2512 : State := (524287,1,649037107316853453566312041152512,{37,127,367,5503,131071,210943,262111,524287})
private def t2512 : Trace :=
  .node 19396214 5 31 5 63 406 [7,5,5,3,2,4] [(11,1,2,.full),
  (18,1,0,.full),
  (1,0,128,.full),
  (1,1,32,.full),
  (1,0,10,.full),
  (6,1,5,.full),
  (1,1,128,.full),
  (5,0,16,.full),
  (3,1,9,.full),
  (2,1,10,.node z92 5 31 5 138 407 [3,18,3] [(5,0,32,.full),
  (1,0,17,.full),
  (2,0,64,row33 310339424 408 [(3,0,9,.full),
  (9,0,4,.full),
  (5,0,17,.node z93 15 31 4 34 0 [9,4] [(1,0,9,.node z1 5 56 3 8 0 [5] [(31,0,0,.node 68718952448 5 60 1 32 409 [1] [(7,0,4,.full),
  (19,0,1,.node 68718952448 5 60 1 16 0 [1] [])])])])]),
  (3,0,9,row20 z7 408 [(9,0,2,.node 536740544 5 31 6 64 408 [41] [(1,0,5,row0 z12 0 [(6,0,2,row4 z1 410 [(3,0,4,.full),
  (31,0,0,row4 z1 411 [])]),
  (3,0,8,row4 z1 0 [(31,0,0,row4 z1 412 [])])]),
  (6,0,8,row0 z12 410 [(3,0,16,row8 z1 410 [(31,0,0,row8 z1 410 [])])])])])]),
  (10,1,3,row16 z5 130 [(5,0,32,.node z98 15 31 5 14 413 [1,1,25] [(5,0,3,row9 z7 0 [(9,0,1,.full)])])]),
  (5,0,128,.node z86 40 31 7 47 414 [35,38,1,26,25] [(1,0,65,.node z98 5 31 5 17 415 [9,14] [(1,0,9,row0 116377278 416 [(11,1,2,.full),
  (15,1,1,.full),
  (5,0,3,.full),
  (1,1,8,.node 100663098 40 31 6 70 417 [37,20,3] []),
  (1,1,16,.node 116377278 5 31 7 70 0 [24,19,47] [])]),
  (11,1,4,row1 z7 186 [(9,0,4,.full)]),
  (15,1,2,row0 z7 418 [(9,0,4,row82 z1 419 [(3,0,64,.full),
  (11,0,3,row4 z1 420 [(31,0,0,row4 z1 421 [])]),
  (31,0,0,.node z1 5 56 5 6 422 [9,13] [])])]),
  (17,1,1,.node z98 15 31 6 14 0 [2,2,55] [(5,0,3,row9 z7 0 [(9,0,1,.full)])]),
  (5,0,6,row17 z7 423 [(9,0,2,.node 116377278 5 31 2 65 424 [1,1] [(1,1,4,row15 z12 425 [(3,0,16,.node 2068071392 15 31 3 50 426 [4,1,1] [(5,0,8,row8 z1 0 [(31,0,0,row8 z1 0 [])])])]),
  (1,1,8,.node z12 5 31 3 82 423 [1,2,3] [(3,0,16,.node 1862036432 5 31 3 18 0 [2,3] [(4,0,16,.node 1862036432 5 31 3 18 0 [2,3] [])])])])])]),
  (1,0,18,.node 36077568 15 31 8 11 427 [52,111,74] [(11,1,4,.node z86 15 31 5 130 408 [28,1] []),
  (15,1,2,row55 36077568 223 [])]),
  (11,1,8,.node z86 5 31 5 18 428 [13,10] [])]),
  (1,0,65,.node 19396214 15 31 6 31 186 [22,14,7,6,12] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2512 : Good 21 s2512 :=
  sound (known := []) (table := divisorTable) (t := t2512) (by decide +kernel) none_proven

private def s2592 : State := (1397761,0,4951760157141521099596496896,{37,367,131071,262111,1265657,1397761})
private def t2592 : Trace :=
  .node z26 5 31 4 74 429 [2,9,2] [(1,0,32,.node z35 5 31 3 74 227 [3,1,2] [(5,0,4,.full),
  (1,0,32,row20 z7 430 [(1,0,9,.full),
  (9,0,4,.node 310339424 40 31 7 116 431 [4,40,5,76] [(5,0,5,row0 1296032768 298 [(3,0,8,row90 z1 432 [(10,0,2,.full),
  (31,0,0,.node z104 5 58 4 10 433 [9,3] [(11,0,4,row80 z53 434 [(25,0,1,row10 2485419774538 435 [])])])]),
  (10,0,2,.node 1296032768 15 31 5 6 436 [9,13] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2592 : Good 20 s2592 :=
  sound (known := []) (table := divisorTable) (t := t2592) (by decide +kernel) none_proven

private def s2664 : State := (4194271,1,664613997892457936451903530140172288,{37,5503,210943,372871,524287,1048447,4194271})
private def t2664 : Trace :=
  .node z6 5 31 5 3 80 [13,9] [(3,1,3,.full),
  (1,1,32,.full),
  (5,0,16,row17 77585078 437 [(4,1,8,.full),
  (3,0,32,.node 402603648 5 31 6 133 438 [28,5,14] [(11,1,2,.full),
  (6,1,3,.full),
  (3,0,5,.full),
  (1,0,17,.full),
  (1,1,32,.full),
  (1,1,64,.node z1 5 56 2 38 439 [1,1,1] [(2,0,64,.node z52 15 56 5 38 440 [20,3,6] [(31,0,0,.node 3996104192 40 56 6 38 441 [19,15,28] [(19,0,2,.node 63937667072 15 60 7 274 442 [63,39,15] [(9,0,3,.full),
  (13,0,8,.full),
  (9,0,9,.full),
  (5,0,17,.full),
  (13,0,3,.node 63937667072 15 60 5 68 443 [21,8] [])]),
  (9,0,5,.node z63 5 57 7 10 444 [83,11] [(13,0,4,row10 738598704392 445 [(3,0,3,.full),
  (3,0,5,row10 738598704392 446 [])])])]),
  (19,0,2,.node 3996104192 5 56 2 18 447 [1,2] [(9,0,3,.node 3996104192 15 56 2 4 444 [3] [])])]),
  (31,0,0,.node z1 5 56 4 38 448 [5,5,2] [])]),
  (21,1,1,.node z17 5 31 3 18 449 [3,1] [(5,0,32,row88 z1 0 [(31,0,0,.node z1 5 56 3 82 0 [3,1,1] [])])]),
  (7,1,16,.node 402603648 5 31 5 70 450 [4,5,13] [])]),
  (11,1,2,row49 77585078 439 [(3,0,3,.full),
  (1,0,9,.full)]),
  (6,1,3,row0 39093312 0 []),
  (3,0,5,.node z92 15 31 3 3 451 [6,1] []),
  (1,0,17,.node 77585078 5 31 3 1 0 [5] [])]),
  (4,1,8,row55 z6 0 [(3,0,32,row49 77585078 383 [(3,0,5,.full),
  (1,0,17,.full)])]),
  (3,0,64,.node z86 5 31 3 3 452 [1,4] [(11,1,2,.node z86 15 31 7 194 0 [109,5,3] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2664 : Good 19 s2664 :=
  sound (known := []) (table := divisorTable) (t := t2664) (by decide +kernel) none_proven

private def s2614 : State := (524287,1,162259276829213363391578010288128,{37,5503,8191,131071,210943,372871,524287})
private def t2614 : Trace :=
  .node z83 5 31 3 145 0 [3,2,1] [(1,0,32,.full),
  (18,1,0,row21 z7 383 [(7,0,4,.full),
  (1,0,64,.full),
  (5,0,8,.full),
  (5,0,64,.full),
  (3,0,17,row8 z1 367 [(9,0,4,.full),
  (1,0,6,.node z1 15 56 3 2 453 [7] [(31,0,0,.node z52 15 56 3 66 454 [6,1] [(19,0,1,.full)])]),
  (31,0,0,.node z1 15 56 4 10 455 [13,1] [])]),
  (9,0,8,row84 z1 456 [(9,0,5,.full),
  (3,0,128,.node 3996104192 5 56 7 6 457 [8,85] [(6,0,65,.full),
  (31,0,0,.full),
  (19,0,2,.full),
  (9,0,9,row51 16415272904 458 [(7,0,3,.full),
  (3,0,5,row51 16415272904 459 [])])]),
  (6,0,65,row8 z1 460 [(31,0,0,row8 z1 460 [])]),
  (31,0,0,.node z1 5 56 3 6 367 [3,2] [])])]),
  (7,0,4,.node z64 5 31 2 73 317 [1,1,1] [(1,0,32,.full),
  (1,1,8,.full),
  (1,0,64,.full),
  (1,1,32,row49 77585078 461 [(5,0,4,.full),
  (3,0,9,row109 z1 0 [(9,0,2,.full),
  (6,0,16,.full),
  (31,0,0,.node z52 5 56 3 18 462 [1,3] [(19,0,1,.node z63 5 57 2 10 462 [1,1] [(13,0,4,.node z63 15 57 5 66 463 [22,5] [])])])]),
  (9,0,4,.node z1 5 56 2 38 464 [1,1,1] [(1,0,17,.full),
  (6,0,32,.full),
  (2,0,33,.full),
  (3,0,64,.node z63 5 57 3 6 465 [3,3] [(31,0,0,.full),
  (19,0,2,.full),
  (9,0,5,.full),
  (13,0,16,.node 16415272904 5 58 2 10 466 [1,1] [(3,0,10,.node 16415272904 15 58 3 2 467 [7] [])])]),
  (31,0,0,.node z1 5 56 4 38 0 [5,5,2] [])]),
  (1,0,33,.node 201326144 5 31 2 2 0 [1] [(6,0,16,.full)])]),
  (5,0,4,.boundary),
  (3,1,3,.node 4886664 40 31 7 18 468 [24,99] []),
  (1,1,64,.node z64 5 31 5 74 0 [5,4,16] [])]),
  (1,0,64,.node z4 15 31 6 19 0 [50,5,4] [(1,1,16,.full),
  (5,0,8,.node z6 5 31 5 3 469 [13,9] [(3,1,3,.full),
  (1,1,32,.full),
  (4,1,16,row55 z6 0 [(3,0,32,.node 155170304 5 31 4 162 383 [7,2,3] [(3,0,9,.full),
  (9,0,5,row16 z17 0 [(5,0,16,.node z17 5 31 3 10 0 [2,3] [])])])]),
  (5,1,5,row103 29094432 0 []),
  (3,0,64,.node z86 5 31 3 3 470 [1,4] [(11,1,2,.node z86 15 31 6 194 0 [54,3,2] [])])])]),
  (1,1,16,row9 z4 227 [(5,0,8,.node z4 5 31 3 160 227 [3,2] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2614 : Good 21 s2614 :=
  sound (known := [(19,s2664)]) (table := divisorTable) (t := t2614) (by decide +kernel) (add_proven n2664 none_proven)

private def s2607 : State := (372871,1,309485009821345068724781056,{37,5503,8191,131071,210943,372871})
private def t2607 : Trace :=
  .node z18 40 31 8 25 0 [87,137,24] [(1,0,3,.node z83 5 31 2 5 0 [1,2] [(19,0,0,.full),
  (1,0,8,.full),
  (18,1,0,.full),
  (7,0,1,.full),
  (1,1,4,.full)]),
  (19,0,0,.boundary),
  (1,0,32,.node z9 5 31 4 17 0 [9,3] [(18,1,0,.node z9 15 31 4 82 0 [1,11,2] [(7,0,4,.full)]),
  (7,0,4,.node z8 5 31 3 41 0 [2,3,1] [(1,1,8,row16 z66 227 [(1,0,16,.full),
  (5,0,4,.full),
  (5,0,8,row75 z66 0 [])]),
  (1,0,32,.node z4 5 31 5 33 0 [19,5] [(5,0,4,.node 12581358 5 31 5 83 0 [6,4,10,7] [(3,1,3,.full),
  (1,1,16,row53 z66 0 [(5,0,8,row1 z6 0 [(3,0,8,row0 z92 383 [(3,0,5,row5 z92 471 [])])])])])])])]),
  (18,1,0,row5 z9 0 [(7,0,4,row3 z8 0 [(1,0,64,.node z8 5 31 7 8 0 [87] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2607 : Good 22 s2607 :=
  sound (known := [(21,s2614)]) (table := divisorTable) (t := t2607) (by decide +kernel) (add_proven n2614 none_proven)

private def s2743 : State := (524287,1,40564819207303340847894502572032,{127,367,8191,131071,210943,407221,524287})
private def t2743 : Trace :=
  .node z83 5 31 2 145 0 [1,1,1] [(11,1,1,.node z4 5 31 3 72 228 [1,4] [(7,0,2,.full),
  (1,0,32,.full),
  (5,0,4,.full)]),
  (18,1,0,.node z4 5 31 3 146 347 [1,1,3] [(7,0,4,.full),
  (1,0,64,.full),
  (5,0,8,.node z93 15 31 3 38 472 [1,2,4] [(5,0,32,.full),
  (3,0,128,.full),
  (5,0,6,.full),
  (13,0,3,row0 z42 473 [(11,0,4,row4 z1 473 [(31,0,0,row4 z1 473 [])])]),
  (1,0,34,row77 z42 474 [(11,0,8,row8 z1 367 [(31,0,0,row72 z1 367 [])])])])]),
  (7,0,4,.node z4 5 31 3 65 0 [3,2] [(1,0,32,.full),
  (1,1,8,.full),
  (1,0,64,.node z82 5 31 6 9 475 [32,15] [(1,1,32,.full),
  (5,0,4,.full),
  (3,1,16,.full),
  (1,1,64,.node z93 15 31 3 38 476 [1,2,4] [(5,0,32,.full),
  (1,0,5,.full),
  (9,0,4,.full),
  (13,0,3,row0 z42 477 [(11,0,4,row4 z1 478 [(31,0,0,row4 z1 478 [])])]),
  (1,0,34,row77 z42 479 [(11,0,8,row8 z1 150 [(31,0,0,.node z1 15 56 4 6 150 [13,1] [])])])]),
  (5,0,32,.node z7 5 31 7 35 480 [71,15,9] [(1,0,5,.full),
  (15,1,2,.full),
  (17,1,1,row1 z42 481 [(9,0,2,.full),
  (11,0,8,row1 z42 47 [])]),
  (9,0,4,.node z110 5 31 6 150 482 [15,4,12,19] [(1,1,32,.full),
  (10,1,3,row0 z42 481 [(3,0,16,row4 z1 483 [(2,0,16,.full),
  (11,0,2,.full),
  (31,0,0,row4 z1 484 [])]),
  (2,0,32,row4 z1 483 [(11,0,2,.full),
  (31,0,0,row4 z1 483 [])]),
  (11,0,2,.node z42 40 31 0 0 485 [] [])]),
  (13,0,3,.node z110 5 31 6 36 486 [17,28] [])])]),
  (1,0,5,.node z82 15 31 6 11 184 [53,3,2] [])]),
  (1,1,32,row16 z4 0 [(5,0,4,.node z110 15 31 5 54 487 [4,8,15,2] [(3,0,64,.full),
  (6,0,32,.full),
  (13,0,3,.node z42 5 31 2 8 0 [1] [(11,0,2,row14 z1 355 [(31,0,0,row14 z1 488 [])])])])]),
  (5,0,4,.node z64 15 31 6 161 489 [33,16,9] [(1,1,32,.node z64 15 31 4 96 487 [9,5] [])])]),
  (1,0,64,row17 z4 0 [(1,1,16,.full),
  (5,0,8,.node z4 15 31 5 133 490 [21,1,5] [])]),
  (1,1,16,.node z83 5 31 3 80 227 [4,1] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2743 : Good 21 s2743 :=
  sound (known := []) (table := divisorTable) (t := t2743) (by decide +kernel) none_proven

private def s2822 : State := (780287,0,41538374868278621028243970633760768,{37,367,5503,8191,131071,210943,524287,780287})
private def t2822 : Trace :=
  .node z9 5 31 3 160 491 [1,4] [(7,0,8,.node z3 5 31 4 336 491 [3,1,7] [(1,0,32,row5 z8 492 [(1,0,64,row15 z4 339 [(5,0,8,.node z6 5 31 7 38 398 [52,33,13] [(3,0,128,.node z92 5 31 9 38 383 [41,262,93] [(3,0,9,.node z98 5 31 3 72 0 [3,1] [(5,0,3,.node 199753472 15 31 5 84 47 [7,13,7] [(8,0,1,.full)])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2822 : Good 21 s2822 :=
  sound (known := []) (table := divisorTable) (t := t2822) (by decide +kernel) none_proven

private def s2832 : State := (1048447,0,680564733841876926926749214863536422912,{37,127,367,5503,131071,210943,524287,786431,1048447})
private def t2832 : Trace :=
  .node z14 5 31 3 672 90 [2,1,3] [(1,0,64,row6 z8 250 [(1,0,10,.node z41 5 31 3 10 251 [3,2] [(1,0,32,.full),
  (1,0,128,.full),
  (5,0,4,.full),
  (5,0,128,.node z41 15 31 6 10 258 [35,23] [])]),
  (1,0,128,.node z4 5 31 3 38 398 [1,1,1] [(5,0,16,.node z6 5 31 3 10 493 [3,2] [(3,0,256,.node z92 5 31 5 10 494 [9,13] [(3,0,17,.node z92 5 31 5 4 495 [21] [])])])])]),
  (1,0,10,.node z26 5 31 3 296 90 [3,1,1] [(1,0,64,.node z26 15 31 5 170 252 [2,19,5,3] [(1,0,64,.node z35 5 31 8 298 252 [30,28,114,35] [(5,0,4,.full),
  (1,0,128,row2 z7 496 [(5,0,16,.full),
  (3,0,9,.node z104 5 58 3 70 497 [3,1,1] [(9,0,2,.full),
  (1,0,5,.full),
  (31,0,0,.full),
  (11,0,32,.node z104 5 58 3 6 498 [5,1] [])]),
  (9,0,4,.node z1 5 56 5 140 499 [9,11,4] [(1,0,10,.full),
  (3,0,128,.full),
  (6,0,17,.node 2477314592 5 56 2 34 500 [1,1] [(31,0,0,.node 2477314592 15 56 4 162 501 [5,7,1] [(5,0,3,.full)]),
  (5,0,3,row25 2477314592 502 [])]),
  (31,0,0,.node 2477314592 15 56 4 134 503 [9,2,3] [(5,0,6,row22 2477314592 504 [])])])])])]),
  (1,0,128,.node z26 40 31 7 298 252 [5,59,16,44] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2832 : Good 20 s2832 :=
  sound (known := []) (table := divisorTable) (t := t2832) (by decide +kernel) none_proven

private def s2874 : State := (2795521,0,41538374868278621028243970633760768,{37,367,131071,1048447,1048573,1265657,2795521})
private def t2874 : Trace :=
  row141 z35 505 [(5,0,4,.full),
  (1,0,64,row18 77585078 506 [(9,0,4,.node z12 5 31 3 48 507 [1,3] [(1,0,5,.full),
  (3,0,9,row26 1296032768 298 [(3,0,16,.node z1 5 56 4 22 432 [5,3,3] [(10,0,4,.node z104 5 58 2 10 436 [2,1] [(31,0,0,.full),
  (3,0,3,.full),
  (13,0,2,.node z53 5 58 1 4 0 [1] [(11,0,2,row51 z53 508 [(25,0,1,.full)]),
  (25,0,1,.node 45801807872 5 60 0 0 0 [] [(13,0,1,.node 45801807872 5 60 0 0 0 [] [])])]),
  (11,0,4,.node z104 15 58 3 6 509 [6,1] [])]),
  (31,0,0,.node 3078240392 5 56 8 22 510 [51,78,76] [(3,0,3,.node 3078240392 40 56 4 4 511 [15] [])])]),
  (10,0,4,.node 1296032768 15 31 5 14 436 [11,7,7] [])]),
  (3,0,64,.node z12 15 31 5 124 298 [3,2,7,15,2] [])]),
  (1,0,9,.node 77585078 5 31 3 24 298 [1,3] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2874 : Good 17 s2874 :=
  sound (known := []) (table := divisorTable) (t := t2874) (by decide +kernel) none_proven

private def s2867 : State := (1048573,1,5192296858534827628530496329220096,{37,127,367,5503,131071,210943,1048447,1048573})
private def t2867 : Trace :=
  .node z14 5 31 4 161 90 [3,3,5] [(1,1,32,.node z14 15 31 3 96 512 [2,5] [(1,0,10,.node z26 5 31 3 136 513 [5,1] [(1,0,8,row3 z41 505 [(1,0,32,.full),
  (5,0,4,.full),
  (5,0,32,row3 z41 258 [])]),
  (1,0,64,.boundary)])]),
  (1,0,10,.node 2607168 5 31 7 137 90 [16,28,57] [(1,0,16,.node z26 5 31 3 73 0 [2,3,1] [(6,1,3,.node z26 5 31 6 18 0 [42,7] [(1,0,8,row18 z35 514 [(5,0,1,.full),
  (1,0,32,.full)])]),
  (1,0,32,.node z4 15 31 6 139 252 [25,3,3,29] [(5,0,4,.node z65 5 31 5 195 252 [15,3,3,5] [(1,0,32,.node z6 5 31 5 3 515 [14,9] [(1,1,8,.full),
  (1,1,16,row1 z92 516 [(3,0,16,.full),
  (3,0,5,.node z104 5 58 2 18 517 [2,1] [(11,0,2,.full),
  (31,0,0,.full),
  (11,0,8,.node z104 5 58 3 2 518 [5] [])])]),
  (3,0,32,.node 36077568 5 31 5 3 519 [10,13] [(15,1,2,.node 36077568 15 31 4 66 520 [13,1] [])])]),
  (1,1,8,row20 z6 252 [(3,0,32,row94 z6 0 [])])])])]),
  (6,1,3,.node 2607168 40 31 5 34 514 [10,21] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2867 : Good 20 s2867 :=
  sound (known := [(17,s2874)]) (table := divisorTable) (t := t2867) (by decide +kernel) (add_proven n2874 none_proven)

private def s2488 : State := (210943,1,38685626227668133590597632,{37,127,367,5503,8191,131071,210943})
private def t2488 : Trace :=
  .node z0 5 31 8 101 521 [69,56,74,13] [(5,0,16,.node z14 5 31 2 33 90 [1,1] [(3,0,6,.full),
  (1,0,9,.full),
  (5,1,3,.full),
  (1,0,64,.node 8386572 5 31 7 47 406 [32,20,29,12,17] [(19,0,0,.full),
  (11,1,2,.full),
  (18,1,0,.full),
  (1,1,32,.full),
  (1,0,10,.full),
  (6,1,5,.full),
  (5,0,16,.full),
  (3,1,9,.full),
  (2,1,10,.node z92 5 31 3 72 252 [5,1] [(2,0,32,row2 z105 270 [(3,0,9,.full),
  (9,0,4,.full),
  (5,0,17,row15 z105 0 [])]),
  (3,0,9,row5 z7 270 [(9,0,2,.node 536740544 15 31 2 32 270 [3] [(6,0,4,row0 z12 410 [(3,0,8,row8 z1 410 [(31,0,0,row8 z1 410 [])])])])])])]),
  (19,0,0,.boundary),
  (11,1,2,row5 z84 492 []),
  (18,1,0,row6 z14 250 [(1,0,10,row27 z41 251 [(1,0,64,.full),
  (5,0,4,.full),
  (1,0,17,.node z41 40 31 8 6 0 [15,232] [(5,0,16,row8 z1 522 [(9,0,2,.full),
  (31,0,0,row72 z1 0 [])])]),
  (5,0,64,.node z41 15 31 6 10 523 [35,23] [])])]),
  (1,1,32,row6 z14 429 [(1,0,10,.boundary)]),
  (1,0,10,row66 2607168 90 [(6,1,3,.node 2607168 40 31 5 18 514 [10,21] [])])]),
  (3,0,6,.boundary),
  (1,0,9,.node z18 15 31 5 25 0 [10,16,3] [(19,0,0,.boundary),
  (11,1,1,.node z84 40 31 9 12 228 [423,74] []),
  (18,1,0,.node z18 40 31 8 24 0 [211,37] [])]),
  (5,1,3,row19 z0 0 [(19,0,0,.node z9 15 31 5 144 130 [6,23] [(7,0,4,row122 z8 130 [(1,0,32,.full),
  (1,0,64,.node z4 5 31 3 72 130 [1,3] [(5,0,4,.node z5 5 31 6 146 130 [13,4,33] [(5,0,16,row5 z98 0 [(3,0,32,.full),
  (5,0,3,.node z98 15 31 6 68 47 [49,7] [])])])])])])]),
  (19,0,0,.node z3 5 31 3 69 90 [2,3,1] [(11,1,2,.boundary),
  (18,1,0,.node z3 5 31 4 68 90 [9,2] [(7,0,16,.boundary),
  (1,0,128,row9 z14 90 [(1,0,10,.node z14 40 31 7 278 251 [4,1,40,80] [])])]),
  (7,0,16,.node z83 15 31 8 421 250 [34,124,25,7,53] [(1,0,64,.boundary),
  (1,1,32,.node z14 5 31 3 160 429 [2,3] [(1,0,10,.node z8 5 31 4 152 429 [4,1,7] [(1,0,16,.node z8 40 31 8 88 505 [75,20,153] [])])])]),
  (1,0,128,.node z3 40 31 6 69 524 [23,32,7] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2488 : Good 23 s2488 :=
  sound (known := [(21,s2512),(20,s2592),(22,s2607),(21,s2743),(21,s2822),(20,s2832),(20,s2867)]) (table := divisorTable) (t := t2488) (by decide +kernel) (add_proven n2512 (add_proven n2592 (add_proven n2607 (add_proven n2743 (add_proven n2822 (add_proven n2832 (add_proven n2867 none_proven)))))))

private def s2980 : State := (4534471,1,40564819207303340847894502572032,{37,131071,372871,524221,524287,4534471})
private def t2980 : Trace :=
  row59 17897808 525 [(5,0,16,.node 116391048 15 31 5 35 526 [6,3,19] [(4,1,4,.full),
  (9,0,2,.node z60 40 31 7 83 527 [55,27,10,33] [(1,1,16,row29 z1 528 [(5,0,8,.full),
  (3,0,16,.full),
  (5,0,5,.full),
  (31,0,0,.node z1 5 56 4 16 0 [11] [])]),
  (5,0,8,.node z105 5 31 3 65 529 [4,1] [(21,1,1,.node 4643298272 5 57 1 64 449 [1] [(3,0,8,.full),
  (31,0,0,.full),
  (5,0,16,.node 14898167744 5 58 1 4 530 [1] [(6,0,16,.node z111 5 61 2 48 531 [1,2] [(3,0,32,row10 2377368714752 532 [(19,0,2,.full),
  (7,0,16,.full),
  (15,0,8,.full),
  (9,0,16,.full)]),
  (19,0,2,.node z111 15 61 3 24 533 [2,5] [])])])]),
  (22,1,1,.node z12 5 31 4 32 0 [5] [(3,0,8,.node z1 5 56 4 48 0 [9,3] [(31,0,0,.node 4643298272 40 57 8 36 534 [15,230] [(5,0,8,.full)])])]),
  (3,0,16,.node 931135488 5 31 2 32 535 [1] [(5,0,5,.node z1 5 56 2 41 536 [1,1,1] [(31,0,0,.node 3724065978 15 56 6 41 537 [6,27,25] [(1,1,16,.node 3724065978 15 56 5 72 538 [25,3] [])])]),
  (23,1,1,row29 z1 0 [(31,0,0,row29 z1 0 [])])]),
  (5,0,5,row43 805300212 539 [(2,1,4,.node z1 5 56 2 24 0 [1,1] [(31,0,0,.node z1 5 56 2 24 0 [1,1] [])])])])]),
  (1,1,32,row1 z60 426 [(5,0,16,row1 z60 426 [])]),
  (3,1,3,.node 116391048 40 31 4 8 540 [15] [])]),
  (4,1,4,row34 z7 0 [(9,0,2,row18 z60 0 [(5,0,8,.node z60 5 31 5 34 0 [9,13] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2980 : Good 19 s2980 :=
  sound (known := []) (table := divisorTable) (t := t2980) (by decide +kernel) none_proven

private def s3038 : State := (4194271,0,324518553658426726783156020576256,{37,103,5503,262111,745741,3145721,4194271})
private def t3038 : Trace :=
  .node z91 5 31 4 166 0 [3,4,3,3] [(3,0,6,.node z66 5 31 4 112 0 [2,7,3] [(1,0,3,row79 z6 0 [(5,0,1,.node 201326144 40 31 6 40 541 [56,3] [(3,0,2,.full),
  (5,0,4,.full),
  (6,0,1,.full)]),
  (3,0,4,row39 z60 0 [(5,0,4,row15 201326144 0 [(6,0,2,.node z17 5 31 4 18 0 [8,3] [(5,0,4,.node 1527277568 5 31 3 8 0 [3] [(11,0,1,row14 z1 0 [(31,0,0,row14 z1 0 [])])])])])])]),
  (5,0,4,row83 z6 0 [(3,0,8,row65 z60 0 [(5,0,8,.node z60 5 31 4 42 0 [3,7,2] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3038 : Good 18 s3038 :=
  sound (known := []) (table := divisorTable) (t := t3038) (by decide +kernel) none_proven

private def s2921 : State := (372871,1,4835703278458516698824704,{37,103,5503,131071,262111,372871})
private def t2921 : Trace :=
  .node z0 15 31 9 85 0 [211,27,38,211] [(1,0,5,row2 z18 0 [(1,0,4,.full),
  (19,0,0,.full),
  (1,0,8,.node z4 5 31 4 39 317 [8,2,1,3] [(18,1,0,.full),
  (5,0,2,.node z66 15 31 6 35 542 [10,19,31] [(3,1,4,.full),
  (5,0,8,.node z6 40 31 7 11 543 [42,78,5] [(3,0,8,.node 100650624 5 31 3 41 544 [4,1,1] [(19,0,1,.full),
  (7,1,2,.node z42 5 31 3 48 545 [3,3] [(11,0,2,row5 z17 221 [(5,0,4,.node z17 15 31 6 8 546 [53] [])])])])])])]),
  (18,1,0,row1 z4 0 [(5,0,2,.node z4 5 31 3 66 0 [2,3] [])])]),
  (1,0,16,row41 z18 0 [(19,0,0,.node 4886664 5 31 5 149 317 [7,7,3,9] [(6,1,3,.full),
  (1,0,16,.full),
  (18,1,0,.full),
  (1,0,64,.full),
  (1,1,64,.full),
  (5,0,8,.node z86 15 31 5 7 547 [15,1,12] [(3,0,6,.full),
  (3,1,5,.full),
  (5,0,32,.node 232783872 5 31 5 43 548 [11,3,3,7] [(4,1,8,.full),
  (5,0,6,.full),
  (3,0,32,.full),
  (11,1,4,.full),
  (6,1,5,.full),
  (19,0,2,.full),
  (1,1,64,.full),
  (3,0,7,.node 1610600064 5 31 2 1 549 [1] [(7,1,4,row0 1610600064 0 [])]),
  (21,1,1,row2 232783872 550 [])]),
  (4,1,8,row21 z106 551 [(5,0,6,.full),
  (3,0,32,.full),
  (19,0,2,.full),
  (1,0,18,.node z105 5 31 3 4 0 [3] [(5,0,5,.node z1 5 56 2 34 0 [2,1] [(31,0,0,.node z1 15 56 4 50 0 [9,1,5] [])])])]),
  (5,0,6,.node 116391714 5 31 5 3 552 [17,5] [(3,0,16,.full),
  (1,1,32,row0 z105 553 [(5,0,5,.node z105 15 31 1 32 0 [1] [])]),
  (1,1,9,row0 116391714 0 [])]),
  (3,0,64,.node z20 5 31 2 69 554 [1,1,1] [(11,1,4,.node z106 5 31 4 194 555 [5,4,2] [(19,0,2,.full),
  (1,0,18,.full)]),
  (6,1,5,row6 z106 221 [(19,0,1,.full),
  (1,0,9,row0 z17 556 [(5,0,4,row0 z17 556 [])])]),
  (19,0,2,.node z20 5 31 6 67 557 [36,5,5] [])]),
  (11,1,4,.node z86 15 31 4 134 439 [1,12,1] [])]),
  (3,0,6,.boundary),
  (3,1,5,row50 z5 0 [(5,0,16,row2 z20 468 [(19,0,1,.node z20 15 31 9 2 468 [459] [])])])]),
  (6,1,3,row2 2926844 0 [(1,0,4,.full),
  (2,0,16,row33 2926844 0 [])]),
  (1,0,16,.node z18 15 31 6 92 558 [3,23,27,5] [(18,1,0,.full)]),
  (18,1,0,.node z18 5 31 6 20 0 [19,25] [])]),
  (19,0,0,.node z18 15 31 6 159 0 [2,2,3,7,9,37] [(6,1,3,row39 2926844 0 [(1,0,8,.full),
  (1,0,16,.full),
  (2,0,32,.node 2926844 15 31 3 36 0 [5,2] [])]),
  (1,0,32,.node 3145722 5 31 5 220 0 [3,8,11,3,2] [(18,1,0,.full),
  (1,0,32,.full),
  (1,1,32,.node z4 5 31 3 70 0 [1,4,1] [(5,0,8,.boundary)])]),
  (18,1,0,.node z3 5 31 5 148 0 [9,12,3] [(1,0,64,.full)])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2921 : Good 22 s2921 :=
  sound (known := [(19,s2980),(18,s3038)]) (table := divisorTable) (t := t2921) (by decide +kernel) (add_proven n2980 (add_proven n3038 none_proven))

private def s3092 : State := (16777183,0,42535295865117307932921825928971026432,{262111,407221,780287,1209631,4194271,16777183})
private def t3092 : Trace :=
  row52 z78 184 [(3,0,16,.node z42 5 31 4 80 184 [3,7] [(5,0,8,.full),
  (8,0,4,.full),
  (9,0,8,row0 z109 0 [(11,0,2,row4 z1 0 [(5,0,8,row4 z1 0 [(1,0,8,.full),
  (31,0,0,.node 79274377088 40 61 5 38 559 [5,19,7] [(7,0,8,.node 427002166784 15 61 2 2 560 [3] [(18,0,2,.full),
  (9,0,8,row95 549686607872 561 [(21,0,1,.full)])])])]),
  (1,0,16,row4 z47 0 [(31,0,0,.node z47 5 56 2 4 559 [1] [(1,0,32,.full)]),
  (1,0,32,row4 z47 562 [])]),
  (31,0,0,row4 z1 0 [])]),
  (5,0,16,row23 z109 563 [(1,0,16,row4 z47 563 [(31,0,0,row4 z47 363 [(1,0,32,.node 549686607872 5 61 4 4 564 [11] [(18,0,4,.full),
  (1,0,3,.full),
  (21,0,1,row10 854004334592 565 [(21,0,1,row10 854004334592 566 [])])])]),
  (1,0,32,row4 z47 567 [])])]),
  (1,0,32,row36 z1 563 [(31,0,0,.node z1 5 56 4 64 563 [11] [])])]),
  (11,0,2,row3 z17 0 [(5,0,16,.node z17 15 31 2 8 0 [3] [])])]),
  (5,0,8,row2 199753472 568 [(8,0,4,row0 z42 568 [(11,0,2,row23 z42 569 [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3092 : Good 17 s3092 :=
  sound (known := []) (table := divisorTable) (t := t3092) (by decide +kernel) none_proven

private def s3225 : State := (1397761,1,81129638414606681695789005144064,{37,131071,524221,1048573,1209631,1397761})
private def t3225 : Trace :=
  .node z4 5 31 5 97 317 [12,9,4] [(1,0,32,.node z39 5 31 5 101 570 [5,5,9,7] [(5,0,2,.full),
  (1,0,32,.full),
  (1,1,8,.full),
  (3,0,16,.node z33 5 31 2 35 571 [1,1,1] [(2,1,16,.node z25 40 31 4 6 572 [13,1] [(9,0,2,.full),
  (3,0,9,.full),
  (5,0,5,row96 4965421304 573 [(6,0,8,.full),
  (11,0,2,.full),
  (31,0,0,.full),
  (3,0,16,.full)]),
  (6,0,32,row8 z1 574 [(11,0,8,row4 z1 575 [(31,0,0,row14 z1 576 [])]),
  (31,0,0,row8 z1 574 [])]),
  (11,0,8,row8 z1 574 [(31,0,0,row8 z1 574 [])])]),
  (9,0,2,.node z33 5 31 13 82 577 [3017,1973,1409] [(5,0,8,.node z105 5 31 3 9 578 [3,2] [(21,1,1,row36 z1 579 [(3,0,8,.full),
  (11,0,2,row22 z1 580 [(31,0,0,row22 z1 581 [])]),
  (31,0,0,row36 z1 580 [])]),
  (3,0,5,row0 805300212 582 [(3,0,4,.node z1 5 56 1 1 583 [1] [(31,0,0,.full)]),
  (2,1,4,row4 z1 580 [(31,0,0,row4 z1 580 [])])]),
  (22,1,1,row2 z12 580 [(3,0,8,.node z25 40 31 1 32 581 [1] [(11,0,2,row29 z1 580 [(31,0,0,row29 z1 580 [])])])]),
  (3,0,16,.node z105 40 31 5 9 584 [21,9] [(5,0,3,.node z25 15 31 2 33 585 [1,2] [(11,0,1,.node z1 5 56 2 17 580 [1,1] [(31,0,0,.node z1 5 56 2 17 586 [1,1] [])])])]),
  (5,0,3,.node z105 40 31 6 35 587 [40,15,7] [])])]),
  (5,0,16,.node z33 5 31 3 3 297 [3,2] [])])]),
  (5,0,2,.node z39 5 31 4 113 80 [2,3,4,3] [(1,1,4,.node z6 15 31 5 88 0 [11,17,2] [(3,0,4,.full),
  (3,0,16,.node z78 15 31 4 120 0 [1,12,1,1] [(5,0,4,row5 z41 588 [(5,0,4,row58 z41 589 [])])])]),
  (3,0,8,.node z39 15 31 5 49 80 [7,11,10] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3225 : Good 18 s3225 :=
  sound (known := []) (table := divisorTable) (t := t3225) (by decide +kernel) none_proven

private def s3156 : State := (524287,1,633825300114114700748351602688,{37,103,127,367,5503,131071,524221,524287})
private def t3156 : Trace :=
  .node z31 5 31 5 79 90 [3,2,2,15,4] [(6,1,3,.node z14 5 31 3 208 0 [2,1,3] [(1,0,32,row5 2926844 130 [(1,0,5,.full),
  (2,0,32,row15 z4 130 [(5,0,8,row2 z6 340 [(3,0,64,row2 z6 495 [])])])]),
  (1,0,5,.node z26 40 31 8 116 0 [85,23,130,14] [(1,0,32,row70 z4 0 [(2,0,16,.node z35 5 31 4 52 0 [2,7,3] [(5,0,2,.full),
  (1,0,16,row1 z7 298 [(5,0,8,.full),
  (9,0,2,row115 z7 298 [])])]),
  (5,0,2,.node z35 5 31 3 104 0 [3,1,2] [(1,0,16,row6 z5 0 [(5,0,4,row47 z5 0 [])])])])])]),
  (11,1,4,.node z3 15 31 4 164 590 [10,3,1] [(1,0,64,.node 2797274 5 31 6 36 492 [21,26] [(5,0,6,.full),
  (1,0,7,row87 2797274 591 [])])]),
  (18,1,0,.node z14 5 31 3 326 592 [1,1,2,1] [(1,0,128,.node 2797274 5 31 12 68 593 [1339,1623] [(5,0,10,.full),
  (1,0,20,.node z20 5 31 3 22 594 [1,1,4] [(1,0,128,.full),
  (1,0,7,.full),
  (5,0,8,.full),
  (5,0,128,row26 z7 595 [(19,0,2,.node z108 5 31 3 66 596 [3,1] [(9,0,4,.full),
  (3,0,33,row0 z108 597 [])]),
  (9,0,8,.node 324009572 5 31 4 326 598 [3,2,1,5] [(3,0,33,.node 324009572 5 31 4 66 599 [3,7] [(2,0,9,row0 z12 600 [(3,0,8,row0 z12 601 [])])]),
  (2,0,18,.node 324009572 15 31 5 82 602 [11,4,14] [])])]),
  (19,0,2,.node z20 15 31 6 78 270 [9,3,45,2] [])]),
  (1,0,11,row92 2797274 603 [])]),
  (5,0,10,.node z14 5 31 3 336 0 [3,1,2] [(1,0,6,.node z5 5 31 3 196 0 [1,2,3] [(1,0,64,.full),
  (5,0,2,.full),
  (3,0,32,row2 z41 0 [(5,0,8,row1 z7 0 [(5,0,16,.full),
  (9,0,2,.full)]),
  (5,0,32,row2 z41 258 [])]),
  (5,0,8,.node z5 15 31 6 100 0 [11,19,28] [])])]),
  (1,0,20,.node z26 5 31 6 338 90 [23,19,5,4] [(1,0,128,.node z4 5 31 3 320 252 [1,3] [(1,0,7,.node z35 5 31 3 42 604 [1,3,1] [(5,0,1,.node z6 5 31 3 48 604 [5,1] [(1,0,8,.full),
  (5,0,2,.full),
  (3,0,32,.node z33 5 31 2 112 0 [1,1,1] [(5,0,8,row6 358050944 605 [(7,0,8,.node 358050944 15 31 2 80 580 [2,1] [])])])]),
  (1,0,16,row1 z5 604 [(5,0,4,.node z5 5 31 3 18 604 [4,1] [])])]),
  (5,0,8,.node z4 15 31 10 420 606 [66,205,587,105] [])])])]),
  (3,1,10,row5 z14 0 [(1,0,32,row5 z14 0 [(1,0,6,row73 z4 0 [(1,0,32,.full),
  (5,0,2,.full)])]),
  (1,0,6,.node z14 15 31 5 84 0 [9,3,18] [])]),
  (1,0,128,.node z14 5 31 3 71 592 [1,1,1,2] [(5,0,10,.node z14 5 31 3 145 0 [2,3,1] [(1,0,6,.boundary)]),
  (1,0,20,row129 z26 90 [(6,1,5,row2 z26 0 [(1,0,16,row9 z4 0 [(5,0,2,.node z4 15 31 5 98 514 [3,23,4] [])])]),
  (1,0,64,.node 2797274 5 31 4 145 0 [3,5,4] [(1,0,7,.node z4 5 31 3 17 604 [3,3] [(5,0,1,.node z35 5 31 3 41 604 [4,1,1] [(1,0,4,row130 z65 604 [(1,1,2,row35 z6 607 [(3,0,4,.full)])])])])])])]),
  (5,0,10,.node z14 5 31 2 145 0 [1,1,1] [(1,0,6,.node z26 5 31 3 53 0 [2,2,1,1] [(1,0,32,.node z26 15 31 8 117 0 [75,70,19,31,52] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3156 : Good 21 s3156 :=
  sound (known := [(18,s3225)]) (table := divisorTable) (t := t3156) (by decide +kernel) (add_proven n3225 none_proven)

private def s2920 : State := (262111,1,604462909807314587353088,{37,103,127,367,5503,131071,262111})
private def t2920 : Trace :=
  .node z0 5 31 3 77 90 [2,1,2,1] [(3,0,12,.boundary),
  (1,0,17,.node z0 5 31 5 19 0 [14,7,3] [(1,0,16,.node z18 5 31 4 19 0 [3,7,2] [(19,0,0,.node z4 5 31 3 131 401 [3,1,2] [(11,1,2,.full),
  (18,1,0,.full),
  (3,1,5,.full),
  (1,0,64,.full),
  (5,0,5,.full),
  (1,1,64,row85 z4 608 [(5,0,8,.full)]),
  (5,0,8,.node 9773304 15 31 5 195 609 [13,3,9,5] [(3,1,8,.node z5 5 31 2 194 0 [1,1,1] [(5,0,16,.node z5 15 31 5 98 0 [7,10,11] [])])])]),
  (11,1,2,row3 z31 228 [(5,0,3,row6 z4 228 [(5,0,1,row62 z6 184 [(3,0,8,.full),
  (3,0,16,.node z6 5 31 3 24 184 [1,5] [])])])]),
  (18,1,0,row5 z31 97 [(5,0,5,.node z4 5 31 3 70 0 [1,1,4] [(5,0,2,.node z39 15 31 3 96 184 [3,4] [(3,0,16,.node 4261412864 5 56 5 42 610 [5,5,10] [(3,0,16,.full),
  (11,0,2,.full),
  (5,0,5,.full),
  (31,0,0,.full),
  (1,0,33,.full),
  (25,0,1,.full)])])])])]),
  (19,0,0,.node z3 5 31 3 19 0 [1,4,1] [(11,1,2,.node z31 5 31 3 72 228 [3,1] [(1,0,32,row16 z4 228 [(5,0,3,.full),
  (5,0,4,.full)]),
  (5,0,3,.node z4 5 31 4 82 228 [1,5,7] [(5,0,1,.node z5 15 31 5 112 184 [3,12,15] [(3,0,16,.full),
  (5,0,4,.boundary)])])]),
  (18,1,0,.node z31 5 31 3 144 97 [3,1] [(1,0,64,row85 z4 401 [(5,0,5,.full),
  (5,0,8,.full)]),
  (5,0,5,.node z4 5 31 5 166 0 [3,2,8,13] [(5,0,2,.node z5 5 31 5 192 184 [11,13] [(3,0,32,row4 4261412864 611 [(5,0,8,.full),
  (3,0,32,.full),
  (11,0,4,.full),
  (31,0,0,.full),
  (1,0,65,.full),
  (25,0,1,.node 4261412864 5 56 3 32 612 [3] [])]),
  (5,0,8,.node z6 15 31 4 40 184 [1,13] [(3,0,32,.node z78 5 31 6 168 184 [11,24,9] [(5,0,16,.full)])])])])]),
  (3,1,5,row35 z3 0 [(1,0,16,row0 z4 0 [(5,0,2,row9 z4 0 [])])]),
  (1,0,64,row130 z31 97 [(5,0,5,.node z4 5 31 2 65 0 [2,1] [(5,0,2,.node z4 15 31 6 97 0 [31,21,7] [])])])])]),
  (5,1,5,row15 z0 0 [(1,0,16,row24 z0 0 [(19,0,0,.node z31 40 31 7 186 130 [50,3,57,1,15] [(1,0,64,.full),
  (5,0,3,.full)])]),
  (19,0,0,row24 z3 0 [(1,0,64,.node z3 5 31 7 18 0 [73,23] [])])]),
  (1,0,64,.node z0 5 31 8 77 90 [83,43,70,16] [(19,0,0,.boundary)]),
  (19,0,0,.node z18 5 31 8 333 90 [23,43,69,16,63] [(6,1,3,.node z3 5 31 4 146 0 [7,2,3] [(1,0,32,.node z3 15 31 5 82 130 [19,4,6] [])]),
  (11,1,4,.node z84 5 31 3 164 491 [2,1,3] []),
  (18,1,0,.node z3 5 31 3 76 90 [2,3,1] [(1,0,128,.node z31 5 31 7 78 90 [9,9,68,15] [(5,0,10,.node z14 5 31 2 272 0 [1,1] [(1,0,6,row68 z26 0 [(1,0,64,.node z26 15 31 7 198 0 [10,51,22,38] [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2920 : Good 23 s2920 :=
  sound (known := [(22,s2921),(17,s3092),(21,s3156)]) (table := divisorTable) (t := t2920) (by decide +kernel) (add_proven n2921 (add_proven n3092 (add_proven n3156 none_proven)))

private def s3297 : State := (407221,1,302231454903657293676544,{103,8191,131071,372871,407221})
private def t3297 : Trace :=
  .node z0 15 31 7 29 0 [37,40,7,39] [(19,0,0,.node z18 15 31 7 77 0 [4,61,11,44] [(1,0,8,.node z9 5 31 4 40 0 [3,9] [(18,1,0,.node z3 5 31 4 106 0 [3,6,2,1] [(7,0,2,.node 324009572 5 31 4 42 613 [3,5,3] [(1,0,8,.full),
  (1,0,64,.full),
  (5,0,2,.full),
  (5,0,8,.full),
  (5,0,16,.full),
  (19,0,1,.full),
  (9,0,2,.full),
  (1,0,9,.full),
  (2,0,33,.node 324009572 40 31 7 52 601 [75,40,8] [])]),
  (1,0,16,.node 324009572 5 31 4 178 614 [3,5,3,2] [(5,0,4,.full),
  (3,0,3,.full),
  (5,0,16,.full),
  (19,0,1,.full),
  (9,0,4,.full),
  (2,0,33,.node z42 5 31 3 50 324 [1,3,2] [(11,0,4,.node 1527277568 5 31 3 18 601 [2,3] [(11,0,4,.node 2147205122 15 31 1 8 615 [1] [(1,0,3,.node 2147205122 40 31 4 18 616 [13,1] [])])])])])]),
  (7,0,2,row138 z8 0 [(1,0,8,.node z64 15 31 6 23 184 [39,5,4,11] [(1,0,16,.full),
  (5,0,2,.node z66 15 31 4 71 617 [1,5,1,8] [(1,1,8,.full),
  (1,1,16,.full),
  (3,1,2,.full),
  (5,0,4,row21 z6 618 [(3,0,16,.node z20 5 31 8 69 619 [129,35,28] [(19,0,1,.full)])])]),
  (1,1,16,.node z64 5 31 4 22 0 [3,3,6] [])]),
  (1,0,32,.node 3145722 5 31 4 53 0 [3,6,2,2] [(1,1,8,.node 3145722 5 31 7 20 0 [83,15] [])])])]),
  (18,1,0,.node z9 5 31 4 72 0 [3,9] [(7,0,2,.node z3 5 31 10 164 0 [240,63,514] [(1,0,16,.node z8 40 31 8 6 184 [19,227] [(1,0,32,.full)])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3297 : Good 22 s3297 :=
  sound (known := []) (table := divisorTable) (t := t3297) (by decide +kernel) none_proven

private def s2121 : State := (131071,1,18889465931478580854784,{37,103,127,367,5503,8191,131071})
private def t2121 : Trace :=
  .node z0 5 31 3 77 620 [2,1,1,2] [(3,1,16,row68 z9 90 [(11,0,2,.full),
  (5,0,16,.full),
  (3,0,12,row33 z4 621 [(19,0,0,.full),
  (1,0,32,.full),
  (7,0,4,.full),
  (5,0,8,.node z76 5 31 3 68 622 [2,3] [(3,0,6,.full)])]),
  (19,0,0,.node z31 5 31 5 326 592 [8,5,9,3] [(7,0,16,.node 15487904 5 31 7 174 623 [11,18,15,13,54] [(1,0,64,.full),
  (5,0,10,.full),
  (1,0,128,.full),
  (1,0,11,.full),
  (5,0,16,.full),
  (5,0,7,.node 15487904 15 31 4 20 624 [3,11] [])]),
  (1,0,128,.boundary),
  (5,0,10,.node z4 5 31 18 212 625 [18639,16766,70254,116263] [(5,0,8,row124 z6 625 [(3,0,32,.full),
  (5,0,16,.node z100 15 31 7 38 626 [75,9,34] [(3,0,32,.full),
  (5,0,16,.full),
  (15,0,3,row46 z100 627 [])]),
  (3,0,64,.node z78 5 31 3 66 0 [3,1] [(5,0,32,.node z100 5 31 3 66 588 [4,1] [(15,0,3,row5 z100 628 [])])])])])]),
  (7,0,16,.node z9 15 31 12 164 592 [1979,590,1264] [])]),
  (2,1,6,row54 z0 90 [(5,0,8,row53 z4 250 [(1,0,5,.full),
  (1,0,32,.full),
  (19,0,0,.full),
  (5,0,8,row119 10046144 130 [(6,0,8,row64 19396214 629 [(1,0,9,row1 z6 0 [(3,0,4,row6 z98 0 [(5,0,3,.full)])])])])]),
  (1,0,5,row52 z9 0 [(19,0,0,.full),
  (7,0,2,row48 z8 0 [(1,0,16,row3 z4 0 [(5,0,2,row6 10046144 0 [(6,0,2,row2 z6 0 [(3,0,8,.full)])])])])]),
  (19,0,0,.node z9 5 31 5 224 90 [5,2,17] [(7,0,8,.node z3 15 31 4 240 524 [4,2,1,8] [(1,0,32,row6 z4 524 [(1,0,32,.full),
  (5,0,8,.node 10046144 5 31 2 134 130 [1,1,1] [(6,0,8,row26 z6 398 [(3,0,32,.node z6 5 31 3 6 0 [3,3] [])])])])])])]),
  (2,1,9,.boundary),
  (4,1,3,row110 z0 0 [(5,0,8,row5 z14 0 [(3,0,3,.full),
  (1,0,32,.full),
  (19,0,0,.full),
  (1,0,5,row39 z26 0 [(1,0,16,row35 z35 0 [(5,0,2,row41 z33 408 [(1,0,8,.full),
  (3,0,16,.full),
  (5,0,8,row2 z33 630 [])]),
  (1,0,16,row2 z35 0 [])])])]),
  (3,0,3,row131 z28 0 [(19,0,0,.node z3 15 31 5 72 0 [23,6] [(1,0,16,.full),
  (7,0,2,.full),
  (1,0,32,.full)]),
  (1,0,16,row3 z9 0 [(7,0,2,row79 z4 0 [(1,0,16,.full),
  (5,0,2,.full)])])]),
  (19,0,0,.node z9 15 31 5 162 130 [15,3,12] [(7,0,8,.node z14 5 31 2 144 0 [1,2] [(1,0,32,row70 z14 0 [(1,0,5,row68 z26 0 [(1,0,8,.node z4 5 31 4 36 0 [3,7] [(1,0,16,.full),
  (5,0,2,.full)]),
  (1,0,32,row59 z35 0 [(5,0,2,row35 z33 0 [(1,0,16,.full),
  (3,0,32,.full),
  (5,0,16,row2 z33 297 [])]),
  (1,0,32,row2 z35 0 [])])])]),
  (1,0,5,row73 z8 0 [(1,0,16,.node z8 15 31 5 52 0 [9,3,18] [])])])])]),
  (9,1,4,.node z0 5 31 3 100 90 [2,3,1] [(11,0,2,.node z9 5 31 4 96 250 [8,3] [(5,0,8,.full),
  (1,0,5,.full),
  (19,0,0,.full),
  (7,0,8,.full)]),
  (5,0,16,.node z31 5 31 3 102 90 [1,1,2,1] [(1,0,9,.full),
  (1,0,64,.full),
  (19,0,0,.full),
  (5,0,6,.node z31 5 31 4 88 0 [7,3,3] [])]),
  (1,0,9,row24 z9 0 [(19,0,0,.boundary),
  (7,0,4,row66 z31 0 [(5,0,3,.node z31 15 31 12 54 0 [1020,359,2186,443] [])])]),
  (19,0,0,.node z9 5 31 3 324 90 [2,1,3] [(7,0,16,.node z3 5 31 3 292 90 [3,1,2] [(1,0,64,.node z31 5 31 9 230 90 [54,64,93,33,199] [(5,0,6,.node z8 5 31 4 152 0 [6,3,3] [(1,0,16,.boundary)])])])])]),
  (3,1,32,.boundary),
  (11,0,2,.boundary),
  (5,0,32,.boundary),
  (3,0,12,.node z0 5 31 2 81 0 [1,1,1] [(1,0,5,.boundary),
  (19,0,0,.node z28 5 31 6 177 0 [17,18,4,13] [(6,1,3,.node z28 5 31 5 108 0 [12,3,9,4] [(1,0,8,.node z9 5 31 3 56 0 [1,3,2] [(7,0,2,.node z3 5 31 4 84 0 [3,4,5] [(1,0,4,row44 z8 0 [(1,0,16,.node z8 15 31 4 28 0 [6,8,1] [])])])])]),
  (1,0,32,.node z18 5 31 4 112 0 [6,1,5] [(18,1,0,.node z9 5 31 3 96 0 [1,3] [(7,0,8,.node z3 5 31 3 276 0 [1,1,3] [(1,0,16,.node z3 15 31 5 180 0 [6,7,2,15] [])])])])])]),
  (1,0,17,row129 z0 0 [(19,0,0,.node z0 40 31 11 179 97 [653,322,549,96,393] [])]),
  (5,1,5,.node 451104 40 19 10 50 0 [317,553,97] []),
  (19,0,0,.node z0 5 31 5 333 90 [6,3,5,7,5] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n2121 : Good 24 s2121 :=
  sound (known := [(21,s2139),(23,s2211),(21,s2296),(18,s2345),(23,s2380),(23,s2488),(23,s2920),(22,s3297)]) (table := divisorTable) (t := t2121) (by decide +kernel) (add_proven n2139 (add_proven n2211 (add_proven n2296 (add_proven n2345 (add_proven n2380 (add_proven n2488 (add_proven n2920 (add_proven n3297 none_proven))))))))

private def s3461 : State := (210943,1,295147905179352825856,{37,127,367,5503,8191,210943})
private def t3461 : Trace :=
  .node z36 5 19 3 37 271 [2,1,2] [(5,0,16,.node z16 15 19 3 5 90 [3,3] [(3,0,6,.node z0 5 31 2 33 0 [1,1] [(1,0,3,.node z0 5 31 3 9 0 [3,3] [(1,0,2,.node z28 5 31 2 1 0 [3] [(19,0,0,row128 z83 0 [(1,0,2,.full),
  (18,1,0,.full),
  (1,0,16,.full),
  (1,1,1,.full)]),
  (1,0,2,.node z18 40 31 8 17 0 [237,12] [(18,1,0,row0 z66 184 [(5,0,8,.full)])])]),
  (19,0,0,.node z18 15 31 5 33 0 [13,15] [(1,0,4,row132 z83 0 [(18,1,0,row0 z66 184 [(1,0,8,.full),
  (5,0,8,.full),
  (5,0,16,.full)]),
  (1,0,8,row132 z65 0 [(1,1,1,.full),
  (1,1,16,row5 z65 0 [])]),
  (1,1,1,row52 z83 227 [])]),
  (18,1,0,row6 z3 0 [(1,0,16,row0 z3 0 [])])])]),
  (1,0,8,.node z0 5 31 3 17 0 [3,3] [(19,0,0,.node z28 15 31 5 65 0 [16,13] [(1,0,8,.node z3 5 31 3 1 0 [5] [(18,1,0,row60 z3 0 [(1,0,16,.full)]),
  (1,0,16,.node z83 5 31 2 33 0 [1,1] [(1,1,4,row0 z66 631 [(5,0,8,row0 z66 383 [])])])])])]),
  (19,0,0,.node z0 15 31 5 97 0 [10,11,8] [])]),
  (1,0,9,row17 z0 0 [(1,0,8,row17 z0 0 [(19,0,0,.node z84 15 31 3 65 0 [4,3] [(11,1,1,row34 z84 228 [])])]),
  (19,0,0,.node z0 5 31 2 65 0 [2,1] [])]),
  (5,1,3,.node z16 15 19 0 0 0 [] [(1,0,8,row0 z0 0 [(19,0,0,row9 z0 0 [])])]),
  (1,0,32,row133 z0 0 [(19,0,0,.node z0 5 31 5 133 90 [9,7,7] [])])]),
  (3,0,6,.node z36 15 19 6 41 0 [18,20,19] [(1,0,3,.node z0 5 31 2 11 0 [1,1,1] [(19,0,0,.node z0 15 31 7 43 0 [31,34,33,24] [])])]),
  (1,0,9,.node z36 5 19 5 9 0 [9,10] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3461 : Good 24 s3461 :=
  sound (known := []) (table := divisorTable) (t := t3461) (by decide +kernel) none_proven

private def s1562 : State := (8191,1,144115188075855872,{37,103,127,367,5503,8191})
private def t1562 : Trace :=
  .node z13 15 19 8 91 632 [30,94,72,15,33] [(3,1,8,.full),
  (1,0,5,.full),
  (5,1,2,.full),
  (5,0,8,.full),
  (7,0,2,.full),
  (7,1,1,.full),
  (1,0,32,.full),
  (1,0,6,.full),
  (3,0,5,.full),
  (7,1,2,.full),
  (7,1,4,.full),
  (8,1,2,row64 z0 90 [(3,0,5,.full),
  (17,0,0,.full),
  (5,0,16,row6 z14 90 [(3,0,6,.full),
  (1,0,9,.full),
  (1,0,32,.full),
  (19,0,0,.full),
  (1,0,10,.node z14 15 31 4 42 90 [1,4,10] [])]),
  (3,0,6,row126 z28 0 [(1,0,3,row104 z9 0 [(19,0,0,.full),
  (1,0,4,.full),
  (7,0,1,.full)]),
  (19,0,0,row120 z3 0 [(1,0,16,.full),
  (7,0,4,.node 20250368 15 31 5 10 0 [13,15] [(1,0,16,.full),
  (1,0,32,.full),
  (6,0,4,.full),
  (5,0,16,row2 1296023552 633 [(8,0,4,.full),
  (1,0,17,.full),
  (10,0,4,.full),
  (14,0,4,.node 1296023552 5 31 3 20 634 [3,1] [])]),
  (8,0,4,row0 77585078 635 [(1,0,17,row8 z1 636 [(31,0,0,.node z1 40 56 7 2 637 [123] [])])])]),
  (1,0,32,row57 20250368 0 [(6,0,8,.full),
  (8,0,8,row1 155170304 638 [(9,0,5,row3 155170304 23 [])])])]),
  (1,0,16,row5 z9 0 [(7,0,4,row19 z8 0 [(1,0,16,.node 5062592 15 31 6 24 383 [32,27] [(6,0,4,.full)])])])]),
  (1,0,9,row126 z0 0 [(19,0,0,row78 z3 0 [(7,0,4,row83 5062592 0 [(1,0,16,.full),
  (1,0,32,.full),
  (6,0,4,row0 z5 184 [(5,0,8,row1 z5 639 [])])]),
  (1,0,32,row5 5062592 347 [(6,0,8,row2 5062592 640 [])])])]),
  (19,0,0,.boundary)]),
  (3,1,3,row15 z0 0 [(17,0,0,.full),
  (5,0,8,row1 z0 0 [(2,0,8,row6 z14 641 [(3,0,3,.full),
  (1,0,8,.full),
  (19,0,0,.full),
  (1,0,5,row92 z41 408 [(1,0,8,.full),
  (5,0,4,.full),
  (5,0,8,row0 46828928 642 [(7,0,4,row0 93657854 523 [(1,0,8,.full)])])])]),
  (3,0,3,row0 z28 0 [(1,0,4,.full),
  (19,0,0,.full),
  (1,0,8,.full)]),
  (1,0,16,row0 z14 0 [(19,0,0,.full),
  (1,0,5,row125 z14 0 [])]),
  (19,0,0,row0 z14 0 [(1,0,32,row0 z14 130 [(1,0,5,.full)]),
  (1,0,5,.node z14 15 31 4 52 0 [1,2,12] [])])]),
  (2,0,16,.boundary),
  (3,0,3,row102 z0 0 [(19,0,0,row6 z9 0 [(1,0,8,row0 z3 0 [(7,0,2,row52 z8 0 [(1,0,4,.full),
  (1,0,16,.full)]),
  (1,0,8,row5 z3 0 [])]),
  (7,0,2,row6 z3 0 [(1,0,8,.node z3 40 31 5 20 0 [1,30] [])])])]),
  (19,0,0,.node z0 5 31 4 82 0 [4,5,4] [])]),
  (3,0,9,row138 z0 643 [(17,0,0,.boundary),
  (3,1,4,row1 z9 283 [(11,0,1,.full),
  (5,0,4,.full),
  (19,0,0,.full),
  (7,0,4,row0 z8 204 [(1,0,16,row0 z20 293 [(19,0,1,row0 z20 85 [])])])]),
  (2,1,3,row93 z0 282 [(5,0,2,.full),
  (19,0,0,row43 z3 282 [(7,0,2,.full),
  (1,0,16,.full)])]),
  (9,1,2,row3 z0 282 [(11,0,1,.full),
  (5,0,4,.node z77 5 31 9 2 282 [375] [(1,0,16,.full),
  (19,0,0,.full),
  (3,0,3,.full),
  (6,0,8,row0 z20 644 [(5,0,3,.full),
  (19,0,1,row8 z1 85 [(31,0,0,row8 z1 0 [])])])]),
  (19,0,0,.node z9 5 31 3 66 282 [1,5] [(7,0,4,row74 z8 202 [(1,0,16,row55 z77 202 [(1,0,16,.full),
  (3,0,3,.full),
  (6,0,8,row0 z20 644 [(5,0,3,.full),
  (19,0,1,.node z25 5 31 3 10 85 [3,1] [(11,0,8,.node z25 15 31 2 10 0 [2,1] [])])])]),
  (1,0,32,.node z8 5 31 7 50 202 [59,26,19] [])])])]),
  (3,1,8,.boundary),
  (11,0,1,.boundary),
  (5,0,8,.boundary),
  (19,0,0,.node z0 5 31 5 85 282 [7,6,8,6] [])]),
  (5,0,3,.boundary),
  (17,0,0,.boundary),
  (3,1,16,.node 372872 5 19 3 32 0 [3] [(11,0,2,row5 z0 90 [(5,0,8,row0 z0 90 [(3,0,6,.full),
  (1,0,32,row0 z92 645 [(19,0,0,.full),
  (3,0,17,row0 z92 0 [])]),
  (19,0,0,row1 z5 646 [(1,0,64,.full),
  (5,0,64,row1 z5 186 [])])]),
  (3,0,6,row93 z28 0 [(19,0,0,row9 z3 0 [(1,0,16,row18 312744128 647 [(7,0,2,.full),
  (1,0,16,.full),
  (5,0,16,.full),
  (5,0,32,.full),
  (3,0,9,.full),
  (9,0,3,.full),
  (6,0,5,row0 1527277568 367 [(11,0,8,row23 1527277568 367 [])])]),
  (7,0,2,row6 z8 621 [(1,0,16,.full),
  (1,0,32,.full)]),
  (1,0,32,row0 z3 621 [])]),
  (1,0,16,.node z28 40 31 9 36 621 [483,15] [])]),
  (19,0,0,.node z0 5 31 4 144 90 [7,5] [])]),
  (5,0,16,.node z16 15 19 5 4 90 [19] [(3,0,12,row6 z0 0 [(1,0,8,.node z0 15 31 3 16 0 [7] [(19,0,0,.node z3 5 31 3 68 621 [1,3] [(1,0,8,.full),
  (1,0,32,.full)])]),
  (19,0,0,.node z28 5 31 3 64 0 [5] [(1,0,16,row60 z3 0 [(1,0,16,.full)])])]),
  (1,0,32,row2 z0 90 [(19,0,0,.node z0 5 31 4 132 90 [5,7] [])])]),
  (3,0,12,row30 z0 0 [(19,0,0,.node z0 5 31 5 104 0 [9,9,7] [])])]),
  (2,1,6,row67 z36 0 [(5,0,8,.node z36 40 19 7 48 90 [7,111] [(1,0,5,row0 z0 0 [(1,0,4,row0 z0 0 [(19,0,0,.node z0 15 31 5 36 0 [3,25] [])]),
  (19,0,0,row6 z0 0 [])])]),
  (1,0,5,row37 z36 0 [])]),
  (2,1,9,.node z13 5 19 2 20 358 [1,1] [(11,0,1,row16 z0 358 [(5,0,4,row1 z0 358 [(1,0,16,row0 z14 358 [(19,0,0,.full),
  (1,0,3,row125 z14 0 [])]),
  (19,0,0,row0 z14 358 [(1,0,32,row0 z14 0 [(1,0,3,.full)]),
  (1,0,3,.node z14 5 31 6 48 0 [6,45] [])])]),
  (19,0,0,.node z0 5 31 4 74 358 [4,5,4] [])]),
  (5,0,8,.node z16 5 19 5 4 358 [11] [(1,0,16,row2 z0 358 [(19,0,0,.node z0 5 31 3 68 358 [3,3] [])])])]),
  (4,1,3,.node z13 15 19 3 18 0 [5,2] [(5,0,8,.node z16 5 19 3 2 0 [3] [(3,0,3,row5 z0 0 [(1,0,4,row3 z0 0 [(19,0,0,row34 z28 0 [(1,0,4,row5 z3 0 [(1,0,8,row0 z66 0 [(5,0,8,row0 z66 0 [])])])])]),
  (19,0,0,.node z0 5 31 4 48 0 [7,5] [])]),
  (1,0,16,.node z16 40 19 3 2 0 [7] [])])]),
  (9,1,4,row97 z36 0 [(11,0,2,.node z36 15 19 2 16 90 [3] [(5,0,8,row0 z0 90 [(1,0,5,row0 z0 0 [(1,0,8,row0 z77 0 [(19,0,0,.full),
  (6,0,2,row0 z77 0 [])]),
  (19,0,0,row9 z77 0 [(1,0,32,.full),
  (6,0,2,row103 z77 0 [])])]),
  (1,0,32,row0 z0 90 [(19,0,0,.node z3 5 31 2 144 250 [1,1] [(1,0,64,.full)])]),
  (19,0,0,row49 z0 90 [])]),
  (1,0,5,row2 z0 0 [(19,0,0,.node z0 5 31 4 68 0 [7,5] [])])]),
  (5,0,16,.node z36 15 19 5 68 90 [7,19] [(1,0,9,.node z16 15 19 3 2 0 [5] [(1,0,8,row1 z0 0 [(19,0,0,.node z0 5 31 4 66 0 [5,7] [])])])]),
  (1,0,9,row31 z36 0 [])]),
  (3,1,32,.node 372872 5 19 7 34 0 [70,13] [(11,0,2,.node z36 15 19 2 36 90 [2,1] [(3,0,6,row83 z0 0 [(1,0,3,.node z0 5 31 4 10 0 [3,9] [(19,0,0,row1 z3 0 [(1,0,4,row0 z66 184 [(1,0,8,.full),
  (4,0,1,.full),
  (5,0,8,.full),
  (5,0,16,.full)]),
  (1,0,16,row0 z85 0 [(4,0,1,row0 z85 349 [])])])]),
  (19,0,0,.node z0 15 31 5 104 0 [4,15,11] [])]),
  (1,0,9,row3 z0 0 [(19,0,0,row66 z0 0 [])])]),
  (3,0,12,row97 z36 0 [(1,0,5,.node z36 15 19 4 12 0 [3,10] [])])]),
  (11,0,2,.boundary),
  (5,0,32,.node z36 5 19 3 73 0 [2,1,2] [(3,0,12,.node z36 15 19 6 49 0 [16,23,17] [(1,0,5,.node z16 15 19 5 9 0 [13,13] [(1,0,2,row133 z0 0 [(19,0,0,.node z0 5 31 7 37 0 [37,39,29] [])])])]),
  (1,0,17,.node z36 5 19 3 17 0 [2,3] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1562 : Good 25 s1562 :=
  sound (known := [(23,s1619),(23,s1655),(23,s1692),(23,s1795),(23,s1816),(23,s1884),(24,s1929),(24,s2121),(24,s3461)]) (table := divisorTable) (t := t1562) (by decide +kernel) (add_proven n1619 (add_proven n1655 (add_proven n1692 (add_proven n1795 (add_proven n1816 (add_proven n1884 (add_proven n1929 (add_proven n2121 (add_proven n3461 none_proven)))))))))

private def s3631 : State := (524287,1,1267650600228229401496703205376,{5503,11743,75181,131071,210943,524287})
private def t3631 : Trace :=
  .node z21 15 31 6 89 648 [21,13,20,6] [(4,1,2,.full),
  (18,1,0,.full),
  (1,0,32,row47 z86 649 [(1,1,16,.full),
  (5,0,4,.full),
  (5,0,8,.full),
  (1,1,32,.full),
  (7,0,4,.full),
  (11,1,1,row60 z7 0 [(9,0,4,.full)])]),
  (1,1,16,row63 z79 227 [(5,0,4,.full),
  (5,0,8,.full),
  (7,0,4,row3 z5 650 [(5,0,8,.node z5 5 31 8 8 650 [165] [])])]),
  (5,0,4,row6 z23 317 [(1,1,16,row3 z23 0 [(5,0,4,.node z6 5 31 3 48 0 [1,4] [(1,0,8,.full),
  (3,0,32,.full)]),
  (1,0,16,row60 z7 0 [(1,0,32,.full),
  (9,0,4,.node z7 5 31 2 112 0 [1,1,1] [])])]),
  (5,0,4,.node z23 5 31 2 81 0 [1,1,1] [(1,0,16,.node z5 5 31 5 97 0 [10,11,3] [(1,0,32,.node z86 15 31 6 67 651 [4,2,53] [(5,0,8,.full),
  (3,0,16,.full),
  (11,1,1,.full)]),
  (5,0,8,.node z6 5 31 3 33 0 [5,1] [(3,0,8,.node z86 5 31 3 17 652 [3,2] [(11,1,1,row60 153970592 0 [(5,0,4,.node z17 5 31 3 96 0 [2,3] [(5,0,8,.node z17 15 31 3 48 0 [3,4] [])])])])])])]),
  (1,0,32,.node z23 5 31 9 105 653 [36,27,113,260] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3631 : Good 20 s3631 :=
  sound (known := []) (table := divisorTable) (t := t3631) (by decide +kernel) none_proven

private def s3573 : State := (37591,1,4503599627370496,{103,5503,11743,37591})
private def t3573 : Trace :=
  .node z2 5 19 3 3 426 [3,3] [(7,1,1,row3 z0 654 [(1,0,4,.full),
  (17,0,0,.full),
  (19,0,0,row3 z3 0 [(1,0,16,row0 z27 332 [(7,0,4,row0 z27 332 [])])])]),
  (1,1,4,.node z2 15 19 4 18 0 [11,3] [(1,0,4,row15 z21 358 [(17,0,0,.full),
  (11,0,1,.full),
  (19,0,0,.full),
  (4,0,4,row1 z79 0 [(5,0,4,.full),
  (3,0,3,.full),
  (3,0,8,row1 z99 655 [(7,0,4,.full),
  (5,0,3,row0 z99 0 [])]),
  (7,0,4,row1 z99 656 [(5,0,3,row0 z99 656 [])])]),
  (5,0,8,row125 z91 358 [(3,0,3,row0 z23 0 [(1,0,2,row0 z48 0 [(1,0,4,row89 z48 657 [])])])])]),
  (17,0,0,row5 z0 0 [(11,0,1,.node z0 40 31 9 28 0 [79,337,85] [(19,0,0,row52 z5 358 [(1,0,32,.full),
  (4,0,4,.full),
  (5,0,8,.full),
  (7,0,2,.full),
  (5,0,32,row44 z7 0 [(9,0,8,row59 72147968 658 [(10,0,4,.node 72147968 15 31 5 102 0 [2,15,10,3] [])])])])]),
  (19,0,0,.node z0 5 31 3 120 0 [1,2,1,3] [])])]),
  (1,0,8,.node 132072 15 19 5 19 240 [7,20,3] [(8,1,1,row19 z0 0 [(17,0,0,.full),
  (19,0,0,.node z21 5 31 4 56 0 [5,6,2] [(1,0,16,.full),
  (5,0,4,row62 5062592 0 [(1,0,16,.node z5 5 31 6 40 0 [45,6] [(6,0,4,.full),
  (1,0,16,.full),
  (5,0,8,row5 81001472 659 [(8,0,4,.full),
  (10,0,4,.node 81001472 15 31 8 40 0 [91,147] [])])]),
  (6,0,4,row0 z5 0 [(5,0,4,row0 z5 0 [])])])])]),
  (17,0,0,row132 z0 10 [(3,1,2,.node z79 15 31 3 18 0 [4,3] [(11,0,1,.full),
  (19,0,0,.full),
  (5,0,4,.full),
  (1,0,3,.full),
  (5,0,8,.full),
  (7,0,4,.full)]),
  (11,0,1,.node z18 5 31 4 25 0 [6,5,2] [(19,0,0,.boundary),
  (4,1,2,row44 z21 0 [(5,0,2,.node z4 5 31 2 32 0 [3] [(5,0,2,row30 z23 0 [(1,0,8,row52 z48 0 [(1,0,16,.node z48 5 31 3 56 657 [2,3,1] [])])])])]),
  (18,1,0,.node z18 15 31 3 24 0 [5,2] [])]),
  (19,0,0,.node z0 5 31 5 113 0 [12,5,2,7] [])]),
  (3,1,2,.node z29 15 19 2 10 0 [1,2] [(11,0,1,row2 z0 0 [(19,0,0,row35 z21 0 [(1,0,16,row0 z79 0 [(5,0,2,.full),
  (7,0,2,.full)]),
  (5,0,2,.node z21 15 31 5 48 0 [5,24] [])])])])]),
  (8,1,1,row7 z2 0 [(17,0,0,row7 z2 0 [])]),
  (17,0,0,.node 132072 5 19 3 3 10 [1,4] [(3,1,2,.node 132072 15 19 5 26 0 [25,2,2] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3573 : Good 24 s3573 :=
  sound (known := [(20,s3631)]) (table := divisorTable) (t := t3573) (by decide +kernel) (add_proven n3631 none_proven)

private def s1473 : State := (5503,1,17592186044416,{37,103,127,367,5503})
private def t1473 : Trace :=
  .node 14208 5 17 4 12 426 [5,7] [(11,1,0,.full),
  (6,1,1,.full),
  (1,0,3,.boundary),
  (13,0,0,.boundary),
  (3,1,8,.node z2 5 19 2 6 0 [1,2] [(1,0,5,.full),
  (7,0,2,.full),
  (1,0,6,.full),
  (2,0,16,.full),
  (3,0,5,row1 9018368 0 [(1,0,8,.full),
  (17,0,0,.full),
  (11,0,1,.full),
  (19,0,0,.full),
  (2,0,5,.full),
  (3,0,3,.full),
  (7,0,8,.full),
  (10,0,4,row1 z99 0 [(5,0,3,row1 288587744 0 [(5,0,2,row1 288587744 0 [])])])]),
  (5,0,3,row7 z2 335 [(17,0,0,row11 z2 335 [])]),
  (17,0,0,.node z2 15 19 4 22 0 [5,7,2] [])]),
  (1,0,5,.node z2 5 19 2 3 426 [1,1] [(5,1,1,.full),
  (5,0,2,.full),
  (7,0,1,.full),
  (1,0,8,.full),
  (7,1,1,row7 z2 654 [(17,0,0,.node z0 15 31 3 40 660 [3,4] [(19,0,0,.full)])]),
  (8,1,1,row7 z2 0 [(17,0,0,row7 z2 0 [])]),
  (17,0,0,.node z2 5 19 4 3 0 [6,5] [])]),
  (5,1,2,row13 37592 0 [(5,0,4,.full),
  (3,0,3,row7 z2 0 [(1,0,8,.full),
  (17,0,0,row0 z0 0 [(19,0,0,.node z0 5 31 3 120 0 [1,1,1,4] [])])])]),
  (5,0,8,.node 48768 5 17 4 7 0 [7,2,3] [(7,0,2,.full),
  (7,1,1,.full),
  (1,0,6,.node z2 15 19 3 5 240 [3,4] [(1,0,8,.full),
  (1,1,4,row5 z0 0 [(17,0,0,.full),
  (1,0,3,row21 1127312 358 [(19,0,0,.full),
  (4,0,2,.full)]),
  (19,0,0,row30 1127312 358 [(1,0,16,.full),
  (4,0,8,.full)])]),
  (17,0,0,.node z36 15 19 3 33 10 [5,1] [(3,1,2,row5 z0 0 [(19,0,0,.full)]),
  (2,1,8,.node z36 40 19 1 16 661 [1] [(1,0,3,row2 z0 0 [(19,0,0,row2 z3 0 [(1,0,16,row2 z3 661 [])])])]),
  (1,0,3,row17 z0 0 [(19,0,0,.node z0 5 31 4 41 0 [7,1,4] [])])])]),
  (3,0,5,.boundary),
  (7,1,2,.node 39552 15 17 2 10 654 [2,1] []),
  (7,1,4,.node 48768 15 17 4 6 0 [5,7] [])]),
  (7,0,2,.node 37592 15 17 5 7 0 [18,8,3] [(7,1,1,.full),
  (3,0,3,.node 75182 5 17 4 1 426 [7] [(1,0,8,.node z2 5 19 1 1 426 [1] [(17,0,0,.node z2 15 19 5 17 0 [25,3] [])])])]),
  (7,1,1,.node z30 5 17 3 34 0 [1,5] [(1,0,3,row12 56828 0 [(1,0,8,row31 z2 358 [(2,0,4,.full),
  (17,0,0,row19 z0 0 [(19,0,0,.node 909248 5 31 6 120 0 [8,16,7,26] [(6,0,4,row19 z3 0 [(1,0,16,row62 z43 0 [(5,0,4,.node z43 40 31 6 10 130 [4,57] [])])])])])]),
  (2,0,4,row7 z2 0 [(17,0,0,.node z2 15 19 3 32 87 [3] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1473 : Good 26 s1473 :=
  sound (known := [(25,s1476),(25,s1562),(24,s3573)]) (table := divisorTable) (t := t1473) (by decide +kernel) (add_proven n1476 (add_proven n1562 (add_proven n3573 none_proven)))

private def s3745 : State := (1048447,0,162259276829213363391578010288128,{43,103,367,6143,37591,131071,524287,1048447})
private def t3745 : Trace :=
  .node 32319488 5 31 4 116 662 [5,3,1,4] [(1,0,64,.full),
  (5,0,6,.full),
  (8,0,8,.full),
  (7,0,5,.full),
  (1,0,128,.full),
  (5,0,32,.full),
  (7,0,16,.full),
  (5,0,64,.node z7 15 31 4 48 663 [11,3] [(12,0,8,.full),
  (1,0,20,.full),
  (11,0,5,.full),
  (19,0,2,row0 z94 664 [(9,0,16,.full),
  (14,0,4,.full),
  (6,0,6,.full),
  (13,0,8,.node z94 15 31 4 46 665 [3,3,6,2] [])]),
  (9,0,32,.node 144286784 15 31 7 366 666 [5,6,4,64,3,40] [(14,0,8,.node 18983154272 15 59 6 58 667 [15,27,6,11] [(13,0,8,.full),
  (3,0,64,.full),
  (31,0,0,.full),
  (19,0,3,.full),
  (3,0,20,.full),
  (13,0,16,.full),
  (25,0,4,.full),
  (7,0,128,.full),
  (7,0,18,.full),
  (5,0,13,.node 137422045184 5 61 1 16 668 [1] [(17,0,2,.node 137422045184 5 61 2 72 669 [1,1] [])])]),
  (2,0,11,.node z1 5 56 2 10 654 [2,1] [(1,0,32,.full),
  (13,0,2,.full),
  (3,0,16,.full),
  (31,0,0,.node 3078240392 15 56 5 14 654 [11,1,16] [(3,0,5,row10 315336163328 670 [(23,0,1,row10 315336163328 671 [])])])]),
  (6,0,12,row15 z12 672 [(13,0,4,.full),
  (3,0,32,row109 z1 673 [(31,0,0,row29 2322071552 674 [(19,0,3,.node 2322071552 15 56 6 134 654 [2,39,17] [])])])])])]),
  (12,0,8,.node z20 5 31 6 52 675 [15,6,28] [(1,0,12,row0 z106 676 [(19,0,2,.full),
  (9,0,4,.full),
  (1,0,10,.full)]),
  (11,0,5,row2 z106 677 [(19,0,1,.full),
  (9,0,4,.full),
  (1,0,9,row0 z94 678 [(13,0,1,row14 z1 678 [(31,0,0,.node z1 5 56 2 68 0 [1,1] [])])])]),
  (19,0,2,row40 z7 679 [(9,0,8,.node z94 5 31 3 260 680 [3,2] [(13,0,4,.node z94 15 31 5 150 681 [1,15,1,12] [])])])]),
  (1,0,20,.node z20 15 31 6 28 682 [15,17,26] [(19,0,2,row2 z7 683 [(9,0,4,row49 z54 684 [(14,0,2,row1 z12 685 [(3,0,32,.node z12 5 31 5 10 686 [13,4] [])])])])]),
  (11,0,5,.node z20 5 31 7 30 0 [22,31,10,46] [(19,0,1,row50 z7 0 [(9,0,4,.node z54 5 31 2 132 6 [1,1] [(14,0,1,.node z54 15 31 5 66 0 [17,11] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3745 : Good 21 s3745 :=
  sound (known := []) (table := divisorTable) (t := t3745) (by decide +kernel) none_proven

private def s3817 : State := (25161727,0,10384593717069655257060992658440192,{43,103,367,8191,37591,131071,1048573,25161727})
private def t3817 : Trace :=
  .node z7 5 31 4 50 687 [5,5,2] [(1,0,20,.node 72555878 15 31 6 42 688 [44,6,7] [(7,0,5,.full),
  (19,0,2,.full),
  (9,0,8,.full),
  (1,0,7,.full)]),
  (11,0,5,row3 z7 689 [(19,0,1,.full),
  (9,0,8,.full)]),
  (7,0,9,row3 z7 690 [(19,0,1,row5 z94 678 [(9,0,4,.full),
  (13,0,2,row8 z1 678 [(11,0,4,.node z1 5 56 2 66 0 [1,1] [(31,0,0,.node 1099503239168 5 61 3 6 691 [4,1] [(25,0,1,.full),
  (1,0,9,.full),
  (7,0,32,.full),
  (19,0,2,.full),
  (23,0,2,.node 1576252996898 15 61 5 114 692 [23,2,3,1] [(1,0,65,.node 28312423890944 5 61 2 176 693 [1,1,1] [(19,0,4,.node 28312423890944 5 61 3 88 694 [3,1,2] [])])])])]),
  (31,0,0,.node z1 5 56 2 130 0 [1,1] [])])]),
  (9,0,8,.node z94 5 31 3 144 695 [1,4] [(13,0,4,row3 z12 696 [(3,0,32,.node z12 15 31 3 76 697 [1,4,1] [])])])]),
  (19,0,2,.node z7 5 31 4 20 678 [8,3] [(9,0,16,.node 96195104 15 31 5 304 698 [15,3,9] [(5,0,6,row8 z1 699 [(13,0,2,.full),
  (3,0,32,.full),
  (11,0,4,row8 z1 700 [(31,0,0,row96 4644143018 701 [(1,0,9,.full)])]),
  (31,0,0,row8 z1 702 [])])])]),
  (9,0,32,.node 72555878 5 31 4 312 703 [7,1,3,2] [(1,0,11,.node 72555878 5 31 3 36 678 [3,2] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3817 : Good 20 s3817 :=
  sound (known := []) (table := divisorTable) (t := t3817) (by decide +kernel) none_proven

private def s3876 : State := (1209631,0,40564819207303340847894502572032,{43,6143,8191,37591,131071,524287,1209631})
private def t3876 : Trace :=
  .node z5 5 31 4 166 0 [2,6,2,3] [(8,0,2,.full),
  (5,0,16,.full),
  (7,0,8,.node 619331072 5 31 3 88 704 [1,2,2] [(3,0,32,.full),
  (5,0,16,.full),
  (12,0,2,.full),
  (5,0,32,.full),
  (7,0,5,.full),
  (9,0,8,.full),
  (14,0,2,.full),
  (9,0,32,.node z109 15 31 3 24 705 [1,5] [(1,0,64,row14 z47 706 [(1,0,12,row4 z47 540 [(31,0,0,row4 z47 707 [(1,0,16,.node 92341796864 5 61 1 32 708 [1] [(31,0,1,row10 274842255488 709 [(7,0,8,row10 92107731158806 710 [])])])]),
  (1,0,16,row4 z47 711 [])]),
  (31,0,0,.node z47 5 56 3 4 712 [5] [(1,0,64,row4 3220676612 713 [(2,0,10,row96 6441353222 714 [(1,0,64,row10 92341796864 715 [(3,0,64,.full),
  (31,0,1,.node 92341796864 5 61 1 64 716 [1] [])])])])]),
  (1,0,64,.node z47 5 56 3 4 717 [5] [])])])]),
  (3,0,64,row69 z87 0 [(5,0,32,.node 45083264 5 31 5 52 718 [9,3,13] [(12,0,2,.node z7 15 31 5 12 719 [3,24] [(7,0,3,.full),
  (9,0,8,.full)]),
  (7,0,5,.node z7 5 31 4 6 0 [9,3] [(9,0,4,.node z54 5 31 5 68 6 [14,9] [(14,0,1,row36 z1 654 [(13,0,1,.full),
  (3,0,16,.full),
  (31,0,0,row36 z1 654 [])])])])]),
  (12,0,2,.node z87 5 31 5 26 426 [13,2,10] [])]),
  (5,0,32,.node z87 5 31 3 102 0 [2,1,1,2] [(12,0,2,.node z87 5 31 4 50 426 [4,3,5] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3876 : Good 21 s3876 :=
  sound (known := []) (table := divisorTable) (t := t3876) (by decide +kernel) none_proven

private def s3916 : State := (1572607,0,324518553658426726783156020576256,{43,103,367,8191,37591,131071,524287,1572607})
private def t3916 : Trace :=
  .node z27 5 31 6 204 720 [29,5,4,13] [(7,0,5,.full),
  (5,0,32,.node z5 5 31 5 270 720 [5,5,8,8] [(7,0,16,.full),
  (3,0,10,.node 135244202 5 31 3 12 721 [2,3] [(5,0,8,.full),
  (1,0,6,.full),
  (11,0,3,.full),
  (3,0,32,.full),
  (3,0,64,.full),
  (1,0,17,row1 z94 0 [(1,0,32,row0 z93 0 [(13,0,2,.node z1 5 56 2 34 722 [1,1] [(1,0,3,.full),
  (31,0,0,.node z1 5 56 2 34 722 [1,1] [])]),
  (1,0,5,row134 z93 723 [])]),
  (13,0,2,row6 z93 0 [(1,0,3,.node z93 5 31 4 8 0 [5] [])])])]),
  (5,0,32,.node 32319488 15 31 7 182 720 [21,31,15,5,49] [(1,0,20,.node z6 5 31 8 6 720 [97,96] [(3,0,16,row21 z20 720 [(7,0,5,row6 z20 724 [(19,0,1,.full)]),
  (19,0,2,row9 135244202 0 [(1,0,5,.node 135244202 15 31 3 80 725 [1,6] [])])])]),
  (11,0,5,.node 32319488 40 31 8 42 720 [89,15,143] [])])]),
  (7,0,16,.node z76 15 31 6 110 726 [11,9,4,7,28] [(3,0,10,.node 53995064 5 31 4 10 727 [5,7] [(5,0,8,.full),
  (11,0,3,row0 z7 726 [(3,0,16,.full),
  (9,0,1,row14 z1 728 [(3,0,32,.full),
  (31,0,0,row51 12882796544 729 [(13,0,2,row51 12882796544 730 [])])])]),
  (3,0,64,.node z7 5 31 4 6 731 [9,2] [(9,0,4,.node 135244202 5 31 2 132 732 [1,1] [(1,0,9,row34 z93 731 [(1,0,32,row36 z1 0 [(1,0,3,.full),
  (3,0,16,row51 z53 733 [(31,0,0,.full),
  (5,0,16,.full),
  (25,0,1,.full)]),
  (31,0,0,.node z1 5 56 2 66 0 [1,1] [])]),
  (1,0,3,row5 z12 0 [(3,0,4,row25 z1 0 [(31,0,0,row25 z1 0 [])])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3916 : Good 21 s3916 :=
  sound (known := []) (table := divisorTable) (t := t3916) (by decide +kernel) none_proven

private def s3743 : State := (524287,0,1267650600228229401496703205376,{43,103,367,6143,8191,37591,131071,524287})
private def t3743 : Trace :=
  .node z19 5 31 7 468 0 [19,9,35,38,10] [(7,0,3,.full),
  (7,0,16,.boundary),
  (1,0,128,.node 45083264 5 31 6 220 718 [19,8,10,4,14] [(5,0,6,.full),
  (8,0,8,.full),
  (7,0,5,.full),
  (5,0,64,.full),
  (7,0,32,.full),
  (3,0,18,.full),
  (12,0,8,.boundary),
  (1,0,36,.node z7 5 31 4 10 718 [7,5] [(7,0,9,row33 z7 221 [(19,0,1,row3 z54 6 [(9,0,2,.full),
  (14,0,1,.full)]),
  (9,0,4,row9 z54 734 [(14,0,2,row36 z1 735 [(3,0,16,.full),
  (11,0,2,row22 z1 736 [(31,0,0,row22 z1 736 [])]),
  (31,0,0,row36 z1 737 [])])])]),
  (19,0,2,row2 z7 0 [(9,0,8,row49 z54 6 [(14,0,2,row16 z12 725 [(3,0,32,.node z12 15 31 4 74 725 [7,6,1] [])])])]),
  (9,0,16,.node 72555878 5 31 2 136 0 [2,1] [(1,0,11,.node 72555878 15 31 5 22 0 [23,2,5] [])])]),
  (11,0,5,.node z20 5 31 3 52 0 [2,1,3] [(19,0,1,row27 z7 0 [(9,0,8,.node z54 5 31 2 136 6 [1,1] [(14,0,1,.node z54 15 31 7 76 367 [66,10,41] [])])])]),
  (7,0,17,.node 45083264 40 31 9 122 0 [207,104,34,155,5] [])]),
  (5,0,6,.boundary),
  (8,0,8,.boundary),
  (7,0,5,.node z27 5 31 4 70 25 [5,3,3] [(5,0,16,.node z76 5 31 5 166 738 [3,8,9,5] [(7,0,8,.node z87 15 31 5 70 739 [9,5,14] [(3,0,5,.full),
  (5,0,8,row2 z20 739 [(12,0,2,.full),
  (3,0,16,row111 z54 740 [(19,0,1,.full),
  (14,0,2,.full)]),
  (19,0,1,row55 z20 739 [])]),
  (12,0,2,row1 z6 741 [(3,0,16,row1 z20 742 [(19,0,1,.node z20 5 31 2 64 743 [1] [])])])]),
  (3,0,5,.node z5 15 31 5 102 738 [15,1,9,5] [(5,0,4,.node z87 5 31 6 50 738 [9,27,16] [(12,0,1,row57 z6 744 [(3,0,4,row1 53995064 745 [(3,0,4,row6 z94 746 [(13,0,1,row5 z94 678 [])])])])])])]),
  (7,0,8,.node z76 5 31 3 54 738 [1,2,1,2] [(3,0,5,.node z5 5 31 3 70 738 [3,1,1] [(5,0,4,.node z5 15 31 4 38 739 [9,3,3] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3743 : Good 22 s3743 :=
  sound (known := [(21,s3745),(20,s3817),(21,s3876),(21,s3916)]) (table := divisorTable) (t := t3743) (by decide +kernel) (add_proven n3745 (add_proven n3817 (add_proven n3876 (add_proven n3916 none_proven))))

private def s4003 : State := (1209631,0,9903520314283042199192993792,{43,6143,37591,131071,1048447,1209631})
private def t4003 : Trace :=
  .node z8 5 31 3 92 0 [1,2,3,1] [(8,0,2,.node z4 5 31 9 36 0 [273,127] [(1,0,8,.node z78 5 31 5 30 720 [9,3,12,3] [(5,0,4,.full),
  (7,0,2,.full),
  (3,0,8,.full),
  (5,0,8,.node z7 5 31 6 6 747 [38,11] [(9,0,4,.node 135244202 5 31 5 68 588 [14,9] [(1,0,5,row6 z12 748 [(1,0,16,row22 z1 749 [(13,0,1,.full),
  (3,0,8,.full),
  (31,0,0,row80 8655628832 750 [(5,0,16,.full)])]),
  (13,0,1,row29 z1 751 [(3,0,4,.full),
  (31,0,0,.node z1 5 56 3 48 752 [5,1] [])]),
  (3,0,8,.node z12 5 31 5 16 47 [11] [])])])])]),
  (5,0,4,row120 z27 720 [(7,0,2,row65 z6 726 [(3,0,4,.full),
  (3,0,16,.node z6 40 31 9 74 753 [158,329,13] [])])])]),
  (1,0,16,.node z4 5 31 4 44 0 [2,7,3] [(5,0,8,.node z27 5 31 3 84 0 [2,3,1] [(7,0,4,.node z39 5 31 4 44 0 [5,3,3] [(3,0,4,.node z39 15 31 4 20 731 [9,5] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4003 : Good 21 s4003 :=
  sound (known := []) (table := divisorTable) (t := t4003) (by decide +kernel) none_proven

private def s4035 : State := (210943,0,37778931862957161709568,{43,367,6143,8191,37591,210943})
private def t4035 : Trace :=
  .node z0 5 31 3 26 0 [1,2,3] [(5,0,8,row24 z61 0 [(5,0,3,row50 z87 0 [(1,0,8,.full),
  (19,0,0,.full),
  (8,0,1,.full),
  (7,0,2,.full),
  (12,0,1,.full)]),
  (1,0,32,.node z87 5 31 3 14 0 [1,3,1] [(19,0,0,.full),
  (8,0,4,.full),
  (7,0,3,.full),
  (7,0,8,.full),
  (12,0,4,.node z87 15 31 4 14 754 [4,10,1] [])]),
  (19,0,0,.node z87 5 31 3 14 0 [1,3,1] [(1,0,64,.full),
  (8,0,4,.full),
  (7,0,3,.full),
  (7,0,8,.full),
  (5,0,64,.node 32319488 5 31 4 26 408 [5,5,2] [(12,0,4,.node 90166184 15 31 5 26 755 [12,13,3] [(1,0,6,.full),
  (11,0,3,.full),
  (3,0,9,.full),
  (3,0,17,row72 z1 756 [(13,0,2,.full),
  (3,0,32,row51 z53 757 [(31,0,0,.full),
  (5,0,5,.full),
  (25,0,1,row80 z53 758 [])]),
  (31,0,0,.node z1 15 56 3 2 654 [7] [])])]),
  (1,0,10,row1 z54 6 [(3,0,5,row22 z1 759 [(14,0,1,.full),
  (31,0,0,row22 z1 685 [])]),
  (3,0,9,.node z54 15 31 4 32 759 [13] [(14,0,1,.full)]),
  (14,0,2,row1 290257568 685 [(5,0,3,row0 290257568 685 [])])]),
  (11,0,3,row2 z54 6 [(14,0,1,row1 z54 0 [])])]),
  (12,0,4,.node z87 15 31 6 14 754 [15,39,4] [])]),
  (8,0,4,.node z61 15 31 5 10 720 [21,7] [])]),
  (5,0,3,.node z0 5 31 5 14 0 [10,15,3] [(19,0,0,.node z3 5 31 5 10 0 [19,5] [(7,0,2,.node z8 5 31 3 38 0 [1,3,1] [(1,0,16,row50 z87 0 [(8,0,1,.full),
  (1,0,16,.full),
  (7,0,2,.full),
  (12,0,1,.full)]),
  (8,0,1,row5 z27 720 [(1,0,16,.full),
  (7,0,1,.node z27 5 31 5 8 726 [21] [])]),
  (1,0,32,.node z8 15 31 6 38 0 [10,39,11] [])]),
  (1,0,32,row65 z61 0 [(8,0,1,row0 z27 720 [(7,0,2,row0 z27 726 [])])])])]),
  (19,0,0,.node z9 5 31 7 170 0 [23,37,9,39] [(7,0,8,.node z61 5 31 2 146 0 [1,1,1] [(1,0,32,.node z61 15 31 6 90 0 [27,3,9,20] [(8,0,4,row83 z19 0 [(7,0,3,row1 z8 25 [(1,0,4,row55 z8 760 [])])])]),
  (8,0,4,.node z61 5 31 4 74 0 [6,2,5] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4035 : Good 23 s4035 :=
  sound (known := []) (table := divisorTable) (t := t4035) (by decide +kernel) none_proven

private def s3717 : State := (37591,0,18446744073709551616,{43,103,367,6143,8191,37591})
private def t3717 : Trace :=
  row74 z0 332 [(1,0,32,.full),
  (17,0,0,.node z9 15 31 6 220 332 [5,18,25,6,7] [(11,0,2,.full),
  (5,0,16,.full),
  (5,0,5,.node z61 5 31 6 54 0 [10,5,20,21] [(19,0,0,.full),
  (7,0,4,.node z54 5 31 5 10 761 [9,14] [(8,0,2,.full),
  (1,0,32,.full),
  (5,0,8,.full),
  (7,0,4,.full),
  (12,0,2,.full),
  (19,0,1,.full),
  (9,0,8,.full),
  (14,0,2,.node z1 5 56 2 100 762 [1,1,1] [(13,0,2,.full),
  (3,0,9,.full),
  (31,0,0,.node z1 5 56 2 100 546 [1,1,1] [])])]),
  (8,0,2,.node z27 5 31 3 18 720 [5,1] [(5,0,8,row1 z6 720 [(7,0,4,.full),
  (3,0,3,.full),
  (3,0,32,row27 z6 720 [])]),
  (7,0,4,row16 z76 726 [(3,0,3,.full)])])]),
  (19,0,0,.boundary),
  (7,0,3,.node z61 5 31 3 52 763 [1,2,3] [(7,0,4,.node z27 5 31 3 22 763 [2,3,1] [(8,0,2,.full),
  (1,0,32,.full),
  (5,0,8,.full),
  (7,0,4,.node z7 40 31 8 54 731 [4,182,63,3] [(12,0,2,.full),
  (9,0,4,.node 290258432 15 31 5 82 764 [3,2,23] [(14,0,2,.full),
  (6,0,3,.full),
  (9,0,4,row90 z1 6 [(3,0,16,.full),
  (31,0,0,row90 z1 0 [])])])])]),
  (8,0,2,row46 z4 763 [(5,0,8,row18 z27 765 [(7,0,4,.node z27 15 31 5 42 726 [6,3,19] [])])])]),
  (7,0,16,.node z19 5 31 4 224 0 [3,3,5] [(5,0,6,.boundary),
  (8,0,8,.node z19 15 31 5 116 720 [1,7,7,15] [(7,0,5,.node z8 5 31 3 12 25 [3,3] [(1,0,8,.node z4 15 31 5 14 760 [3,25,2] [(5,0,4,.node z27 5 31 3 66 766 [2,3] [(7,0,2,.full)])])])]),
  (7,0,5,.node z19 5 31 6 56 25 [12,13,27] [])])]),
  (11,0,2,.boundary),
  (5,0,16,row85 z0 0 [(5,0,5,row2 z0 0 [(1,0,8,row48 z0 0 [(19,0,0,.node z61 5 31 3 76 0 [1,3,1] [(1,0,32,.node z54 15 31 5 74 761 [11,15,3] [(8,0,2,.full),
  (7,0,4,.full),
  (12,0,2,.full),
  (19,0,1,.full),
  (14,0,2,row36 z1 767 [(13,0,2,.full),
  (3,0,5,.full),
  (11,0,16,row22 z1 768 [(31,0,0,.node z1 40 56 6 52 769 [4,3,54] [])]),
  (31,0,0,row36 z1 770 [])])]),
  (8,0,2,row20 z27 720 [(7,0,2,row1 z5 726 [(5,0,8,row1 z5 726 [])])])])]),
  (19,0,0,.node z0 40 31 8 78 0 [3,107,27,115] [])]),
  (1,0,32,.node z0 5 31 4 54 0 [6,3,4,1] [(19,0,0,.node z3 5 31 6 60 0 [7,16,25,6] [(7,0,3,row142 z61 763 [(1,0,16,row56 z27 763 [(8,0,2,.full),
  (7,0,4,row24 z54 764 [(12,0,2,.full),
  (14,0,2,.node z54 5 31 6 24 732 [39,6] [])])]),
  (8,0,2,.node z61 15 31 3 20 765 [5,2] [])]),
  (1,0,64,row45 z61 0 [(5,0,6,.node z61 5 31 2 76 0 [1,1,1] [(8,0,2,.node z61 15 31 7 36 720 [79,37] [])]),
  (8,0,8,.node z61 15 31 5 22 720 [21,1,7] [])])])]),
  (19,0,0,.node z57 5 31 4 188 0 [2,3,4,1,4] [(7,0,3,.node z57 15 31 5 44 763 [13,3,14] [])])]),
  (5,0,5,.node 504992 40 19 6 28 0 [22,33,6] []),
  (19,0,0,.node z0 5 31 5 182 0 [7,3,5,7,5] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3717 : Good 24 s3717 :=
  sound (known := [(22,s3743),(21,s4003),(23,s4035)]) (table := divisorTable) (t := t3717) (by decide +kernel) (add_proven n3743 (add_proven n4003 (add_proven n4035 none_proven)))

private def s4164 : State := (786271,0,4951760157141521099596496896,{43,103,367,9397,131071,524287,786271})
private def t4164 : Trace :=
  .node z19 5 31 2 112 0 [1,1,1] [(1,0,32,.node z4 15 31 7 54 771 [12,9,91,7] [(5,0,6,.full),
  (1,0,10,.full),
  (7,0,5,.full),
  (5,0,16,.node 27589592 5 31 4 134 771 [4,3,5] [(9,0,8,.full),
  (3,0,12,row64 27589592 772 [])])]),
  (5,0,6,.node z4 40 31 7 92 773 [67,5,20,33] [(5,0,4,.node z39 5 31 3 104 771 [3,1,2] [(9,0,2,row47 z6 771 [(3,0,8,.full),
  (5,0,2,row40 619331072 774 [(3,0,8,.full),
  (5,0,4,.full),
  (3,0,3,row72 z1 0 [(9,0,1,.full),
  (31,0,0,row8 2477324288 0 [(11,0,1,row10 z103 775 [(15,0,1,row10 z103 776 [])])])]),
  (9,0,4,row2 z109 777 [(1,0,32,row36 z1 777 [(11,0,2,.node z1 5 56 3 32 777 [5] [(31,0,0,.node z1 15 56 4 34 224 [1,13] [])]),
  (31,0,0,row36 z1 224 [])])])]),
  (3,0,16,row15 z78 0 [(5,0,8,row30 270477224 778 [(3,0,5,row3 270477224 588 [])])])]),
  (3,0,16,row42 z39 771 [])])]),
  (1,0,10,row19 z19 771 [(7,0,3,row2 z4 779 [(5,0,1,row6 z5 780 [(5,0,1,row0 z6 780 [(3,0,8,.full)])])])]),
  (7,0,5,.node z19 5 31 6 28 781 [21,24,7] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4164 : Good 21 s4164 :=
  sound (known := []) (table := divisorTable) (t := t4164) (by decide +kernel) none_proven

private def s4237 : State := (37591,0,1152921504606846976,{43,367,13183,24571,37591})
private def t4237 : Trace :=
  row98 z2 0 [(1,0,16,row94 z67 0 [(17,0,0,.full),
  (5,0,3,row3 z21 0 [(19,0,0,.full),
  (5,0,2,.full),
  (5,0,4,row0 z23 782 [(1,0,8,row0 z48 782 [(1,0,8,row5 z48 783 [])])])]),
  (19,0,0,.node z21 5 31 3 106 0 [3,1,2,1] [(5,0,8,.full),
  (1,0,32,.full),
  (7,0,3,.node z21 5 31 5 24 784 [17,8] [(5,0,4,.full)]),
  (5,0,16,row35 z23 782 [(3,0,5,row3 z23 782 [(1,0,8,row6 z5 782 [(1,0,16,.full),
  (5,0,4,.full)])]),
  (1,0,32,.node z48 5 31 4 36 782 [7,5] [(1,0,32,.node 9676322 5 31 4 98 783 [3,8,2] [(1,0,6,row5 z5 785 [(5,0,4,row5 z101 785 [(3,0,4,.full),
  (7,0,4,row3 z101 0 [])])])])])])]),
  (5,0,8,.node z19 5 31 4 18 0 [3,10] [(7,0,3,row87 z19 781 [])])]),
  (17,0,0,row5 z0 0 [(5,0,3,row2 z0 0 [(19,0,0,.node z67 5 31 3 88 0 [1,1,3] [(5,0,2,.node z67 5 31 3 44 0 [1,1,3] [])])]),
  (19,0,0,.node z0 5 31 4 146 0 [2,7,3] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4237 : Good 23 s4237 :=
  sound (known := []) (table := divisorTable) (t := t4237) (by decide +kernel) none_proven

private def s3703 : State := (6143,0,281474976710656,{37,43,103,127,367,6143})
private def t3703 : Trace :=
  .node 24572 5 17 2 24 0 [1,2] [(1,0,5,.node z2 5 19 2 36 0 [1,2] [(13,0,0,.full),
  (5,0,4,.full),
  (1,0,16,.full),
  (2,0,8,.full),
  (17,0,0,.node z2 5 19 5 60 0 [7,3,3,14] [])]),
  (13,0,0,.node z2 5 19 2 152 332 [1,1,1] [(1,0,9,.full),
  (5,0,16,.full),
  (7,0,4,.full),
  (1,0,64,.full),
  (2,0,32,.full),
  (1,0,12,.full),
  (3,0,9,.boundary),
  (3,0,17,.node z2 5 19 3 36 332 [3,3] [(17,0,0,.node z29 5 19 3 50 786 [1,1,4] [(11,0,2,.node z29 40 19 6 90 282 [14,7,39,2] [])])]),
  (5,0,5,.node z2 5 19 2 36 0 [1,2] [(17,0,0,.node z2 5 19 5 60 335 [6,3,3,13] [])]),
  (17,0,0,.node z2 5 19 4 152 332 [4,3,5] [])]),
  (1,0,9,row28 24572 0 [(5,0,4,.full),
  (7,0,2,.full),
  (1,0,16,.full),
  (2,0,8,.node z29 5 19 5 34 332 [8,13] [(17,0,0,.node z67 5 31 3 86 332 [2,2,1,1] [(11,0,2,.full),
  (5,0,5,.node z67 5 31 3 22 0 [3,1,1] [(19,0,0,row68 z4 782 [(5,0,4,.full),
  (1,0,32,.full),
  (1,0,3,row2 z5 782 [(5,0,2,.full),
  (5,0,8,row2 z5 782 [])]),
  (5,0,8,.node z24 5 31 2 98 782 [1,1,1] [(9,0,2,.node z24 15 31 6 50 782 [11,32,17] [])])]),
  (5,0,4,row40 z37 0 [(1,0,3,row1 z37 0 [])])]),
  (19,0,0,.node z3 5 31 7 94 0 [35,42,10,13,15] [(7,0,3,.node z3 15 31 4 52 787 [6,7,2] [(5,0,4,.full),
  (1,0,16,.full)]),
  (5,0,16,.boundary),
  (1,0,64,.node z37 5 31 11 82 0 [982,317,364] [(5,0,6,.node z31 15 31 8 84 782 [91,104,45] []),
  (1,0,10,row5 z19 0 [(7,0,3,row2 z19 25 [])])])]),
  (7,0,3,row41 z67 763 [(5,0,4,row40 z67 763 [])]),
  (5,0,16,.node z67 5 31 4 62 0 [4,5,1,2,2] [])]),
  (11,0,2,row5 z0 0 [(5,0,3,row2 z0 0 [(19,0,0,row53 z67 0 [(5,0,2,.node z67 5 31 3 18 0 [1,5] [])])]),
  (19,0,0,.node z0 5 31 7 82 0 [14,63,29] [])])])]),
  (5,0,16,row32 37592 0 [(7,0,4,.full),
  (2,0,16,.node 121952 15 17 6 78 332 [5,9,31,13] [(1,0,12,.full),
  (3,0,9,.node z0 5 31 4 18 332 [5,7] [(1,0,16,.full),
  (17,0,0,.full),
  (11,0,2,row5 z67 0 [(19,0,0,.node z34 5 31 3 66 782 [1,5] [(5,0,4,.full),
  (1,0,32,.full),
  (7,0,8,.full),
  (5,0,3,.node z34 40 31 5 20 782 [2,29] [])]),
  (5,0,4,row3 z67 771 [])]),
  (19,0,0,.node z57 15 31 7 116 0 [12,71,8,32] [(7,0,3,row62 z67 763 [(5,0,2,.node z67 15 31 5 12 788 [6,23] [])])])]),
  (5,0,5,row67 z2 0 [(17,0,0,row98 z2 335 [])])]),
  (1,0,12,row12 z49 0 [(1,0,16,row31 z2 358 [(17,0,0,.node z2 15 19 3 104 0 [3,2,1] [])])]),
  (3,0,9,row28 75182 0 [(1,0,16,.node 75182 15 17 3 44 332 [4,1,1] [])])]),
  (7,0,4,.node 24572 15 17 4 10 0 [13,1] [(2,0,16,.node 37592 5 17 4 66 0 [7,2] [(3,0,5,.boundary)])]),
  (2,0,32,.node 24572 15 17 5 90 0 [3,11,15,1] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n3703 : Good 26 s3703 :=
  sound (known := [(24,s3717),(21,s4164),(23,s4237)]) (table := divisorTable) (t := t3703) (by decide +kernel) (add_proven n3717 (add_proven n4164 (add_proven n4237 none_proven)))

private def s4293 : State := (113647,0,2305843009213693952,{43,367,8191,26161,113647})
private def t4293 : Trace :=
  .node z13 5 19 2 10 0 [1,1] [(17,0,0,.node z0 5 31 4 74 0 [3,7,2] [(5,0,4,.node z19 5 31 5 42 0 [5,5,15] [(5,0,3,.full),
  (1,0,32,.full),
  (19,0,0,.full),
  (7,0,3,.node z4 5 31 3 10 789 [5,1] [(5,0,4,.full)])]),
  (5,0,3,.node z0 15 31 5 22 0 [23,2,5] [(19,0,0,.node z3 15 31 9 84 0 [95,301,79] [(7,0,1,.full),
  (1,0,32,.full)])]),
  (19,0,0,.node z9 15 31 8 210 0 [83,10,30,119] [(7,0,4,.node z19 5 31 4 168 0 [1,3,7] [(1,0,32,.node z8 5 31 5 42 0 [5,5,15] [(7,0,3,.node z4 5 31 3 10 789 [5,1] [(1,0,8,.full),
  (5,0,4,.full)]),
  (1,0,32,.node 9773642 5 31 3 42 0 [1,4,1] [(5,0,16,.full),
  (3,0,5,row3 8999384 0 []),
  (1,0,9,row71 z68 790 [(9,0,2,row6 z7 0 [(9,0,2,.node z7 5 31 3 80 0 [5,1] [])])])])]),
  (7,0,3,.node z19 15 31 9 58 25 [42,132,35,283] [])])])]),
  (5,0,4,row7 z16 0 [(5,0,3,.node z16 15 19 0 0 0 [] [(1,0,4,row0 z0 0 [(19,0,0,row34 z0 0 [])])]),
  (1,0,16,.node z16 40 19 6 10 0 [49,6] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4293 : Good 23 s4293 :=
  sound (known := []) (table := divisorTable) (t := t4293) (by decide +kernel) none_proven

private def s4329 : State := (56821,0,576460752303423488,{43,103,127,367,8191,56821})
private def t4329 : Trace :=
  .node z0 5 31 4 38 332 [6,2,5] [(17,0,0,.full),
  (11,0,2,.node z9 5 31 4 34 0 [9,3] [(5,0,8,.full),
  (3,0,6,.full),
  (5,0,5,.full),
  (19,0,0,.full),
  (7,0,3,row83 7273088 0 [(7,0,2,.full),
  (7,0,4,row1 z69 791 [(5,0,8,.node z69 5 31 6 2 0 [41] [])])]),
  (7,0,8,row57 z8 0 [(7,0,5,row2 7273088 792 [(1,0,8,.full),
  (7,0,2,row0 7273088 793 [])]),
  (1,0,32,row15 z70 186 [(7,0,8,row21 z70 794 [(11,0,3,.full)]),
  (11,0,3,.node z70 15 31 6 36 0 [26,33] [])])])]),
  (5,0,16,.node z58 5 31 3 52 97 [1,3,1] [(3,0,12,.full),
  (5,0,9,.node z0 40 31 5 10 97 [3,27] [(1,0,8,.full),
  (19,0,0,.full)]),
  (1,0,32,.node z19 5 31 6 34 401 [23,25] [(19,0,0,.full),
  (7,0,3,.full),
  (7,0,5,.full),
  (5,0,10,.full),
  (7,0,9,row65 7273088 789 [(7,0,4,row0 z20 795 [(19,0,1,row1 2130434144 796 [(5,0,3,row0 2130434144 0 [])])])])]),
  (19,0,0,.node z19 40 31 8 166 401 [107,11,98,33] [(7,0,3,.full),
  (7,0,5,.full),
  (1,0,64,.full),
  (5,0,10,.full),
  (7,0,9,row65 z5 789 [(7,0,4,row1 z20 797 [(5,0,8,.full),
  (19,0,1,row77 z20 796 [])]),
  (5,0,16,.node z5 5 31 5 10 738 [9,15] [])])]),
  (7,0,3,row3 z57 763 []),
  (7,0,5,row3 z31 0 [(5,0,3,.node 7273088 5 31 4 26 0 [3,4,7] [(7,0,1,row48 z39 791 [(3,0,4,row0 z69 791 [(5,0,2,row0 z69 0 [])])])])])]),
  (3,0,12,row19 z28 0 [(19,0,0,.node z9 15 31 6 84 0 [6,9,45] [(7,0,3,row6 29092352 798 [(1,0,4,.full),
  (7,0,1,.full),
  (1,0,8,.full),
  (7,0,2,.full),
  (5,0,8,.full),
  (9,0,2,.full)]),
  (1,0,16,.node z76 5 31 6 116 0 [4,33,12,8] [(7,0,4,.full),
  (1,0,16,.full),
  (3,0,6,.node 7273088 5 31 4 60 0 [3,5,3,2] [(7,0,2,row19 z5 791 [(5,0,2,.node z5 5 31 5 12 0 [17,8] [])])])]),
  (7,0,4,row42 z8 0 [(1,0,16,.full),
  (1,0,32,row142 7273088 0 [(7,0,4,row79 7273088 791 [])])])]),
  (7,0,3,row2 z9 763 [(1,0,4,.node z9 5 31 3 20 763 [5,1] [(7,0,1,.full)]),
  (7,0,1,row1 z8 763 [(1,0,8,.node z8 5 31 2 2 763 [3] [])])]),
  (1,0,16,.node z28 15 31 4 56 0 [12,2,1] [])]),
  (5,0,9,row3 z0 97 [(19,0,0,row70 z9 97 [(7,0,4,row66 z3 97 [(1,0,16,row3 z8 97 [(1,0,16,.node 7273088 15 31 3 10 0 [3,4] [(7,0,4,.full)])])])])]),
  (19,0,0,.node z58 15 31 7 246 97 [3,7,23,49,7,35] [(7,0,3,row63 z9 763 [(7,0,4,row66 z3 763 [(1,0,8,row3 z8 763 [(1,0,16,.node z8 40 31 5 24 763 [29,1] [])])])]),
  (7,0,5,.node z9 5 31 5 50 0 [10,3,13] [(7,0,4,.node z3 15 31 8 122 0 [124,29,10,8,80] [(1,0,8,.node z31 15 31 6 58 0 [2,15,4,39] [(5,0,3,.node 7273088 5 31 4 38 0 [3,4,7] [(1,0,4,.full),
  (7,0,1,row24 z39 791 [(3,0,8,row0 z69 791 [(5,0,1,row0 z69 0 [])])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4329 : Good 23 s4329 :=
  sound (known := []) (table := divisorTable) (t := t4329) (by decide +kernel) none_proven

private def s4422 : State := (131071,0,37778931862957161709568,{43,103,127,367,8191,28411,131071})
private def t4422 : Trace :=
  .node z13 15 19 7 250 799 [24,42,9,19,27,4] [(11,0,2,row74 z0 87 [(5,0,8,.node z0 5 31 3 18 0 [3,3] [(3,0,6,.node z0 15 31 4 76 0 [8,1,6] [(1,0,16,row131 z28 0 [(19,0,0,.node z3 5 31 2 136 177 [1,1] [(1,0,16,.full),
  (5,0,2,.node z4 5 31 3 68 439 [1,4] [(1,0,32,.full),
  (5,0,2,.full)]),
  (1,0,64,row3 z4 800 [(5,0,4,.node z4 15 31 3 130 800 [2,5] [])])]),
  (1,0,16,row3 z80 0 [(5,0,2,.node z80 5 31 3 36 439 [4,1] [])])]),
  (19,0,0,.node z80 5 31 2 136 0 [1,2] [(1,0,32,.node z80 15 31 5 200 177 [6,22,1] [(5,0,2,.node z3 5 31 3 100 439 [4,1,1] [(1,0,16,.full)])]),
  (5,0,2,.node z80 5 31 5 68 439 [5,19] [])])]),
  (5,0,5,row2 z0 0 [(1,0,16,.node z0 5 31 3 12 0 [5,1] [(19,0,0,.node z80 15 31 4 136 801 [3,11] [(5,0,2,.node z3 5 31 3 68 439 [4,1] [(1,0,32,.full)])])]),
  (19,0,0,.node z80 5 31 2 136 0 [1,2] [(5,0,2,row73 z80 439 [])])]),
  (1,0,64,.node z0 5 31 9 50 0 [185,203,26] [(19,0,0,.node z80 5 31 3 290 0 [2,1,3] [(7,0,3,row66 z80 0 [(5,0,2,row35 z3 439 [(1,0,16,row6 z4 439 [(5,0,2,.node z4 5 31 3 144 0 [3,2] [])])])]),
  (5,0,8,.node z80 15 31 4 146 439 [5,2,7] [])])]),
  (19,0,0,.node z58 5 31 5 306 0 [4,13,2,7] [(7,0,3,.node z58 15 31 5 76 0 [17,3,9] [])])]),
  (3,0,6,.node z0 5 31 4 76 0 [3,5,3] [(19,0,0,.node z28 5 31 4 140 0 [4,6,3] [(1,0,32,.node z28 40 31 7 220 0 [38,52,7,27,2] [])])]),
  (5,0,5,row40 z0 0 [(19,0,0,.node z0 5 31 4 140 0 [4,5,3] [])]),
  (19,0,0,.node z0 5 31 4 306 0 [4,3,4,2] [])]),
  (5,0,16,.node z16 5 19 4 34 0 [4,5] [(3,0,12,row135 z0 0 [(1,0,16,.node z0 5 31 4 42 0 [4,5,4] [(19,0,0,.node z57 15 31 6 184 0 [25,4,18,13] [(7,0,3,.node z28 15 31 6 38 763 [35,5,19] [(1,0,4,row79 z80 763 [(5,0,1,.node z80 15 31 5 42 802 [6,23,1] [])])])])]),
  (19,0,0,.node z0 15 31 8 218 0 [71,74,10,53,39] [])]),
  (5,0,9,.node 504992 40 19 4 56 97 [7,1,7] []),
  (1,0,64,row69 z0 0 [(19,0,0,.node z0 5 31 5 294 0 [8,3,9,5] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4422 : Good 23 s4422 :=
  sound (known := []) (table := divisorTable) (t := t4422) (by decide +kernel) none_proven

private def s4270 : State := (7103,0,8796093022208,{43,103,127,367,7103})
private def t4270 : Trace :=
  .node z45 15 17 6 36 0 [36,23] [(13,0,0,.node 28412 5 17 4 100 332 [3,5,3] [(5,0,8,.full),
  (7,0,2,.full),
  (1,0,32,.full),
  (1,0,6,row67 z2 0 [(2,0,4,.full),
  (1,0,16,.node z9 15 31 6 34 803 [31,27] [(4,0,4,.full),
  (17,0,0,.full),
  (5,0,8,.full),
  (5,0,3,.full),
  (19,0,0,.full),
  (7,0,8,row24 z8 121 [(5,0,8,row1 4886864 121 [(7,0,3,.full),
  (1,0,8,.full),
  (4,0,5,row0 4886864 0 [])]),
  (7,0,3,row33 z8 25 [(1,0,4,.full)]),
  (1,0,16,row5 4886864 121 [(4,0,5,row2 z95 0 [(7,0,2,row5 z95 0 [])])])])]),
  (4,0,4,.boundary),
  (17,0,0,row98 z13 0 [(5,0,8,.node 504992 15 19 4 98 0 [3,2,9] [(5,0,3,.node z16 15 19 1 8 0 [1] [(1,0,8,row0 z0 0 [(19,0,0,row66 z0 0 [])])])])])]),
  (2,0,16,.node z29 5 19 3 104 799 [2,3,1] [(1,0,32,.boundary),
  (17,0,0,.boundary),
  (11,0,2,.node z29 15 19 7 60 87 [22,19,57,21] [])])]),
  (5,0,8,.node z30 15 17 3 20 332 [1,6] [(7,0,2,row7 z2 0 [(2,0,4,.full),
  (4,0,4,row11 z2 0 [(17,0,0,.node z0 5 31 3 66 0 [5,1] [(19,0,0,row78 z3 0 [(7,0,3,row60 z4 0 [(1,0,16,.full),
  (5,0,8,.node z4 15 31 4 112 0 [6,5,3] [])]),
  (1,0,64,.node z3 15 31 7 86 0 [19,19,38,45] [])])])]),
  (17,0,0,row11 z2 0 [])]),
  (1,0,6,row28 z49 0 [(2,0,2,row67 z2 0 [(1,0,4,.node z0 15 31 4 24 804 [11,4] [(1,0,4,.full),
  (17,0,0,.full),
  (19,0,0,row5 z3 0 [(5,0,4,.node z43 5 31 4 26 439 [2,7,3] [(1,0,8,.full),
  (5,0,4,.full)]),
  (1,0,16,row5 z43 177 [(5,0,8,row0 z34 800 [(5,0,3,row0 z34 805 [])])])])]),
  (1,0,8,row0 z0 0 [(17,0,0,.full),
  (19,0,0,row63 z0 0 [])]),
  (17,0,0,row67 z2 87 [])]),
  (1,0,8,.node z49 15 17 2 4 358 [3] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4270 : Good 26 s4270 :=
  sound (known := [(23,s4293),(23,s4329),(23,s4422)]) (table := divisorTable) (t := t4270) (by decide +kernel) (add_proven n4293 (add_proven n4329 (add_proven n4422 none_proven)))

private def s4507 : State := (15241,1,4503599627370496,{43,127,367,8191,15241})
private def t4507 : Trace :=
  .node z18 15 31 6 19 806 [8,17,35] [(1,0,8,.full),
  (8,1,1,.full),
  (7,1,2,.full),
  (9,1,1,.full),
  (3,1,3,.full),
  (17,0,0,.full),
  (9,1,2,.full),
  (3,1,8,.full),
  (5,0,8,.full),
  (4,1,3,.full),
  (3,0,6,.node 2926272 5 31 3 3 807 [1,5] [(19,0,0,.full),
  (12,1,1,.full),
  (4,1,4,.full),
  (1,0,8,.full),
  (18,1,0,.full),
  (7,0,2,.full),
  (6,1,4,row1 2926272 0 [])]),
  (5,0,5,row17 z9 808 [(19,0,0,.full),
  (4,1,4,.full),
  (11,1,1,.full),
  (18,1,0,.full),
  (7,0,2,row133 z64 809 [(1,0,8,.full),
  (6,1,2,.full),
  (2,1,4,row0 z96 256 [(13,0,2,row0 z96 810 [])]),
  (1,1,8,row0 z96 0 [(13,0,2,row0 z96 556 [])])])]),
  (19,0,0,.node z19 5 31 3 67 811 [3,2,1] [(12,1,1,.full),
  (7,0,3,.full),
  (4,1,16,.full),
  (4,1,5,.full),
  (11,1,2,.full),
  (18,1,0,.full),
  (7,0,8,.node z70 5 31 4 51 812 [3,2,2,5] [(1,0,16,.full),
  (7,0,5,.full),
  (1,0,32,.full),
  (7,1,3,.full),
  (6,1,8,.full),
  (1,1,16,.full),
  (3,0,9,.node z5 5 31 3 1 0 [5] [(1,1,8,.full),
  (5,0,4,.node 49938432 40 31 7 15 813 [97,24,2,2] [(15,1,2,.full),
  (17,1,1,row86 z1 0 [(31,0,0,.node 3078240392 5 56 4 6 6 [5,7] [(3,0,3,row4 3078240392 0 [])])])])]),
  (7,1,5,row2 z5 0 [(5,0,4,row2 z5 0 [])]),
  (1,1,32,row24 z5 0 [(11,0,3,row1 z96 0 [(5,0,4,.full),
  (1,0,16,.full),
  (13,0,2,row1 z96 556 [])]),
  (5,0,16,row5 32319488 814 [(11,0,5,row0 z96 0 [(13,0,2,row0 z96 556 [])])])]),
  (16,1,1,.node 8454144 15 31 8 88 0 [32,142,67] []),
  (11,0,3,.node z5 5 31 3 37 0 [2,1,3] [(5,0,4,.node z102 5 31 2 5 0 [2,1] [(1,0,8,.node z102 15 31 3 5 0 [5,2] [])])])]),
  (1,0,32,.node z65 5 31 13 35 815 [1675,4355,539] [(7,0,5,.full),
  (7,1,3,.full),
  (6,1,16,.full),
  (3,0,17,.node 18036582 5 31 3 9 816 [5,1] [(1,1,8,.full),
  (1,1,6,row0 18036582 85 [])]),
  (7,1,5,row3 6059904 347 []),
  (1,1,32,.node z70 5 31 3 42 347 [3,1,2] [(11,0,3,.node 96195104 40 31 5 24 817 [26,5] [(1,0,16,.full),
  (5,0,3,row2 z96 311 [(13,0,1,row0 402651968 818 [(6,0,1,.node 402651968 15 31 4 8 819 [11] [])])])])])]),
  (7,0,5,.node z19 5 31 3 17 820 [5,1] [])]),
  (12,1,1,row0 z9 808 [(7,0,4,row5 z8 808 [(1,0,16,.full)])]),
  (7,0,3,row17 z9 0 [(4,1,4,row3 z9 87 [(7,0,2,.full)]),
  (18,1,0,row5 z9 0 [(7,0,2,.full)]),
  (7,0,2,.node z8 5 31 3 9 0 [5,1] [(1,0,8,.node 2926272 5 31 6 13 807 [32,5,17] [(6,1,2,.full)])])]),
  (4,1,16,row1 z9 0 [(7,0,8,row1 z8 0 [(7,0,5,row0 z8 821 [(1,0,4,.full)]),
  (1,0,16,row1 z8 87 [])])]),
  (4,1,5,row5 z9 808 [(7,0,2,row3 z8 808 [(1,0,8,row0 3029948 808 [(2,0,4,row0 z96 808 [(13,0,2,row0 z96 556 [])])])])]),
  (11,1,2,row1 z9 228 [(7,0,4,row1 z8 228 [(7,0,3,row0 z8 822 [(1,0,4,.full)]),
  (1,0,16,row105 z8 228 [])])]),
  (18,1,0,row1 z9 808 [(7,0,8,row1 z8 808 [(7,0,5,row0 z8 820 [(1,0,8,.full)]),
  (1,0,32,row21 z8 808 [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4507 : Good 24 s4507 :=
  sound (known := []) (table := divisorTable) (t := t4507) (by decide +kernel) none_proven

private def s4629 : State := (131071,1,590295810358705651712,{43,127,367,7621,16381,131071})
private def t4629 : Trace :=
  .node 41945984 5 31 5 77 823 [4,8,6,9] [(9,1,2,.full),
  (5,0,8,.full),
  (4,1,3,.full),
  (3,0,6,.full),
  (3,1,16,.full),
  (5,0,5,.full),
  (19,0,0,.full),
  (12,1,1,.full),
  (7,0,3,.full),
  (4,1,5,.full),
  (11,1,2,.full),
  (18,1,0,.full),
  (7,0,5,.full),
  (7,1,3,.full),
  (9,0,8,.full),
  (5,0,32,.full),
  (1,1,17,.full),
  (8,1,8,.full),
  (7,1,5,.full),
  (16,1,1,.full),
  (11,0,3,.full),
  (1,1,18,.full),
  (10,1,3,row131 89501024 801 [(11,0,4,.full),
  (9,0,8,.full),
  (5,0,3,.full)]),
  (1,1,12,row0 178913282 824 [(1,0,10,.full),
  (11,0,4,.full),
  (5,0,6,.full),
  (9,0,8,.full),
  (1,0,7,row0 178913282 825 [])]),
  (10,1,8,row50 z7 826 [(11,0,5,.full),
  (1,0,18,.full),
  (11,0,8,.full),
  (5,0,10,row0 z7 827 [(9,0,4,.full)]),
  (9,0,16,.node 178913282 5 31 3 72 0 [3,3] [(1,0,11,.node 178913282 5 31 12 8 825 [2761] [])])]),
  (5,1,9,.node z62 5 31 7 48 0 [67,36] [(1,0,9,row46 125837948 0 [(11,0,2,.full),
  (2,0,4,.full)]),
  (11,0,4,row5 z110 137 [(9,0,4,.full),
  (2,0,8,.full),
  (13,0,3,row87 z110 0 [])]),
  (5,0,5,.node z7 5 31 2 8 0 [3] [(9,0,2,row5 503351792 828 [(2,0,2,.full),
  (4,0,2,.node 503351792 5 31 4 8 0 [11] [])])])]),
  (11,0,5,.node z62 15 31 6 21 829 [19,8,33] [(1,0,9,row0 249679202 830 [(11,0,2,.full),
  (1,0,3,row0 249679202 831 [])]),
  (11,0,4,row17 92915232 832 [(17,1,1,.full),
  (9,0,4,.full),
  (5,1,3,.full)]),
  (3,1,5,row0 z7 801 [(9,0,2,row3 z12 801 [(3,0,8,row25 z1 0 [(31,0,0,.node z1 5 56 4 8 0 [11] [])])])]),
  (17,1,1,row1 z7 0 [(9,0,4,row1 z12 801 [(1,0,3,.full),
  (3,0,16,row8 z1 0 [(31,0,0,row118 z1 0 [])])])]),
  (5,0,5,row17 z7 801 [(9,0,2,row5 399434298 833 [(1,1,4,.node 399434298 5 31 9 24 0 [314,99] [])])])]),
  (1,0,34,row48 41945984 834 [(11,0,8,.node 89501024 5 31 5 1 835 [19] [(15,1,2,.full),
  (7,0,5,.full),
  (5,0,6,.full)]),
  (1,1,10,row0 41945984 801 [(7,0,3,.full)]),
  (15,1,2,row131 41945984 836 [(7,0,3,.full)]),
  (7,0,5,row5 144283848 837 [(3,1,3,row93 144283848 838 [])])]),
  (11,0,16,.node z7 5 31 3 25 839 [1,1,3] [(15,1,4,row1 z7 840 [(7,0,5,.full),
  (9,0,8,.full)]),
  (7,0,9,.node 143182848 5 31 4 35 841 [3,4,5] [(17,1,1,.full),
  (9,0,4,.node 6441271104 15 57 4 7 842 [2,7,6] [(10,1,3,.full),
  (3,0,8,.full),
  (13,0,3,.full),
  (3,0,16,.full),
  (12,1,3,.full),
  (21,1,1,.full),
  (2,1,16,.full),
  (3,1,8,.full),
  (31,0,0,.full),
  (5,1,8,.node z53 5 58 1 32 843 [1] [(25,0,1,.full),
  (25,0,2,.full)]),
  (25,0,1,.node z53 5 58 6 1 844 [41] [(6,1,2,.full),
  (25,0,1,.full)]),
  (6,1,4,.node 10654279682 15 58 3 4 0 [7] [(1,0,5,row51 z53 845 [(25,0,1,.full)])])]),
  (10,1,3,row5 335567864 0 [(3,0,4,row46 335567864 0 [])])]),
  (3,1,7,row0 z7 846 [(9,0,2,row0 z12 846 [(3,0,8,row4 z1 847 [(31,0,0,row25 z1 0 [])])])]),
  (17,1,2,row87 z7 848 [(9,0,8,row0 z12 849 [(5,0,6,.full),
  (3,0,32,row0 z12 850 [])])]),
  (9,0,16,.node 89501024 5 31 5 69 851 [17,4,4] [(5,0,12,row130 89501024 852 [])])]),
  (1,1,20,row5 41945984 853 [(7,0,5,row5 z7 0 [(9,0,2,.node z12 5 31 3 2 0 [3] [(3,0,4,.full),
  (3,0,8,.node z1 5 56 2 2 0 [3] [(31,0,0,.node 18324048188 5 59 0 0 854 [] [(25,0,1,.full),
  (1,0,5,.full),
  (2,0,3,.full)])])])])]),
  (15,1,4,.node z62 5 31 4 50 840 [3,2,8] [(7,0,5,row6 z7 223 [(5,0,3,row23 335567864 855 [(9,0,1,.full),
  (3,0,4,.full)]),
  (9,0,4,row77 z12 856 [(3,0,8,.full),
  (3,0,16,row118 z1 857 [(31,0,0,row51 17042530304 858 [(25,0,1,.full),
  (1,0,9,.full),
  (13,0,3,.full)])])])]),
  (5,0,10,row92 z62 836 [])]),
  (7,0,9,.node z62 5 31 4 49 859 [3,7,2] [(3,1,5,row3 z7 0 [(9,0,2,row5 335567864 0 [(3,0,2,row3 335567864 0 [])])]),
  (17,1,1,row5 z7 0 [(9,0,4,.node z7 40 31 7 42 0 [2,76,47] [])]),
  (5,0,5,.node z62 15 31 6 13 860 [7,43,10] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4629 : Good 23 s4629 :=
  sound (known := []) (table := divisorTable) (t := t4629) (by decide +kernel) none_proven

private def s4794 : State := (243871,1,144115188075855872,{43,127,367,16381,243871})
private def t4794 : Trace :=
  .node z58 5 31 5 3 241 [17,7] [(4,1,3,.full),
  (3,0,6,row17 z18 241 [(3,1,2,.full),
  (1,0,4,.full),
  (19,0,0,.full),
  (12,1,1,.full),
  (1,0,8,.full),
  (18,1,0,.full)]),
  (3,1,8,row1 z19 861 [(1,0,8,.full),
  (5,0,5,.full),
  (19,0,0,.full),
  (7,0,3,.full),
  (7,0,5,row2 z19 862 [])]),
  (1,0,16,row21 z18 270 [(5,0,5,.full),
  (19,0,0,.full),
  (12,1,1,.full),
  (7,0,3,.node z69 5 31 6 13 863 [21,29,5] [(18,1,0,.full),
  (3,1,8,row3 z11 0 [(11,0,2,row2 z11 242 [])]),
  (5,0,8,.node z11 5 31 3 9 242 [5,1] [(11,0,2,row133 36077568 864 [(15,1,1,.node 36077568 40 31 6 6 865 [59,3] [])])])]),
  (4,1,5,row2 3029948 242 [(2,0,8,.full)]),
  (11,1,2,.node z19 5 31 3 10 866 [1,3] [(7,0,3,.full)]),
  (18,1,0,row15 z70 863 [(7,0,5,.full),
  (11,0,3,.node z70 5 31 3 36 863 [3,3] [])])]),
  (5,0,5,row17 z18 241 [(19,0,0,.full),
  (11,1,1,.node z84 15 31 3 6 248 [4,3] []),
  (18,1,0,.node z18 15 31 3 12 241 [3,3] [])]),
  (19,0,0,.node z3 5 31 2 3 867 [1,2] [(12,1,1,.full),
  (7,0,3,.node z5 5 31 3 45 868 [1,2,2,2] [(18,1,0,.full),
  (1,0,8,.full),
  (1,1,8,.full),
  (4,1,4,row102 z5 157 [(5,0,4,row2 z69 0 [(5,0,4,row87 z69 0 [])])]),
  (3,1,16,.node 16776168 5 31 6 28 0 [17,14,25] []),
  (5,0,8,.node z5 15 31 9 29 0 [104,132,105,152] [])]),
  (4,1,5,row139 3029948 241 [(1,0,8,.full),
  (2,0,16,row27 z11 321 [(5,0,8,.full),
  (7,0,4,row0 z62 869 [(11,0,2,.full),
  (5,0,3,.full)]),
  (11,0,2,.node z11 40 31 4 6 870 [2,13] [])])]),
  (11,1,2,row106 z19 248 [(1,0,16,.full),
  (7,0,3,.full)]),
  (18,1,0,.node z19 15 31 5 114 868 [13,5,4,7] [(1,0,32,.full),
  (7,0,5,.full)]),
  (1,0,32,.node 2097024 5 31 3 51 241 [2,2,1,1] [(7,0,5,.node z65 5 31 4 13 871 [6,4,3] [(1,1,8,row93 31215488 872 [(7,0,4,row24 z11 738 [(11,0,2,row3 z11 738 [])])])]),
  (7,1,3,row142 8388092 157 [(2,0,16,.node 8388092 5 31 5 12 157 [13,11] [])])])]),
  (12,1,1,row0 528384 241 []),
  (7,0,3,.node z58 15 31 4 21 241 [13,1,1] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4794 : Good 23 s4794 :=
  sound (known := []) (table := divisorTable) (t := t4794) (by decide +kernel) none_proven

private def s4619 : State := (16381,1,4503599627370496,{43,127,367,7621,16381})
private def t4619 : Trace :=
  .node z0 5 31 2 7 240 [1,1,1] [(8,1,1,.full),
  (7,1,2,.full),
  (9,1,1,.full),
  (3,1,3,row15 z11 873 [(17,0,0,.full),
  (5,0,2,.full),
  (19,0,0,.full),
  (9,0,2,.full),
  (11,0,4,row75 z11 801 [])]),
  (17,0,0,.boundary),
  (9,1,2,row27 z0 0 [(5,0,4,.full),
  (5,0,3,row40 3901952 0 [(19,0,0,.full),
  (9,0,1,row56 3901952 118 [])]),
  (19,0,0,.node z19 15 31 6 122 157 [3,33,6,11,9] [(1,0,32,.full),
  (7,0,3,.node z77 5 31 7 20 789 [41,61] [(9,0,1,.full),
  (6,0,4,row33 z5 738 [(5,0,4,row1 z11 738 [(11,0,2,row10 511342990454 874 [(31,0,0,.full),
  (13,0,2,.full),
  (1,0,17,row10 511342990454 0 [])])])])])])]),
  (5,0,8,.boundary),
  (4,1,3,row79 z0 0 [(19,0,0,.node 1048508 5 31 6 36 0 [11,41] [(2,0,8,row61 2097014 0 [(1,0,8,row1 z11 875 [(1,0,8,.full),
  (9,0,2,.full),
  (11,0,4,row1 z11 876 [])]),
  (1,0,16,.node 2097014 15 31 6 28 877 [42,7,11] [])])])]),
  (3,0,6,.node z0 5 31 5 21 0 [14,3,11] [(3,1,4,.node z0 15 31 4 12 878 [3,12] [(19,0,0,.node z3 15 31 9 36 878 [378,93] [(1,0,4,.full),
  (1,0,16,.full)])]),
  (19,0,0,row64 z18 0 [(12,1,1,row24 z3 0 [(1,0,4,.full),
  (1,0,8,row41 3901952 0 [(9,0,1,row5 124862432 879 [(11,0,1,.full),
  (6,0,4,.full),
  (5,0,16,.full)])])]),
  (1,0,8,row133 z3 0 [(18,1,0,row106 3901952 0 [(1,0,8,.full),
  (9,0,2,.node 3901952 15 31 8 92 118 [64,96,64,21] [])]),
  (1,0,8,.node z3 15 31 8 29 15 [87,118,19,20] [])]),
  (18,1,0,.node z18 15 31 5 44 0 [6,1,23] [])])]),
  (3,1,16,row24 z0 0 [(5,0,5,row2 z0 331 [(19,0,0,row39 z3 878 [(1,0,16,row0 3901952 878 [(9,0,2,row0 124862432 880 [(5,0,16,row6 124862432 0 [])])])])]),
  (19,0,0,.node z58 5 31 4 82 331 [4,2,7] [(7,0,3,.node z58 15 31 8 52 878 [49,185,10] [])])]),
  (5,0,5,row17 z0 0 [(19,0,0,.node z0 15 31 11 37 0 [1091,176,669] [])]),
  (19,0,0,.node z0 15 31 7 87 0 [35,43,11,7,27] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4619 : Good 24 s4619 :=
  sound (known := [(23,s4629),(23,s4794)]) (table := divisorTable) (t := t4619) (by decide +kernel) (add_proven n4629 (add_proven n4794 none_proven))

private def s4987 : State := (699007,0,19342813113834066795298816,{37,8191,8807,13183,131071,699007})
private def t4987 : Trace :=
  .node z9 5 31 3 42 0 [3,1,2] [(7,0,2,.node 3902168 15 31 8 54 0 [7,67,143,29] [(1,0,32,row5 z69 881 [(3,0,5,.full),
  (5,0,8,.full),
  (10,0,2,.full),
  (5,0,16,row0 z7 882 [(9,0,8,.node z7 15 31 5 98 883 [8,3,17] [])])]),
  (3,0,5,.node 7804334 5 31 3 14 0 [4,1,2] [(5,0,2,row5 z6 11 [(1,0,8,.full),
  (10,0,1,.full),
  (5,0,2,row30 124869344 11 [(3,0,8,.full),
  (5,0,4,.full)]),
  (3,0,16,.node z6 15 31 3 48 11 [6,1] [])]),
  (1,0,16,row44 9018368 540 [(10,0,1,row45 z69 540 [(5,0,2,.node 288587744 5 31 4 40 540 [7,3] [(9,0,1,.full),
  (5,0,8,.node z1 5 56 2 20 884 [1,2] [(7,0,4,.node 2863132544 40 56 6 14 885 [7,54,1] [(31,0,0,.full),
  (7,0,4,.full)]),
  (31,0,0,.node z1 15 56 4 22 884 [1,4,10] [])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4987 : Good 22 s4987 :=
  sound (known := []) (table := divisorTable) (t := t4987) (by decide +kernel) none_proven

private def s5020 : State := (699007,0,4951760157141521099596496896,{37,8807,13183,524221,524287,699007})
private def t5020 : Trace :=
  row50 z3 0 [(1,0,16,row39 3902168 0 [(3,0,5,row27 7804334 0 [(1,0,16,row3 9018368 540 [(10,0,1,row6 z69 540 [(5,0,2,.node 288587744 40 31 5 44 540 [8,17,6] [(5,0,8,.node z1 5 56 5 16 884 [23] [(7,0,4,.full),
  (11,0,2,row4 2863132544 886 [(31,0,0,.full),
  (7,0,4,.full)]),
  (31,0,0,row4 2863132544 886 [(7,0,8,.full)])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5020 : Good 20 s5020 :=
  sound (known := []) (table := divisorTable) (t := t5020) (by decide +kernel) none_proven

private def s5095 : State := (524287,0,81129638414606681695789005144064,{43,8191,35227,75181,131071,210943,524287})
private def t5095 : Trace :=
  .node z9 15 31 6 184 0 [19,15,5,20] [(7,0,2,.node 1127264 5 31 3 152 0 [3,1,2] [(1,0,32,row19 z8 0 [(5,0,2,row44 z21 0 [(1,0,16,.node z21 15 31 7 12 0 [45,71] [(5,0,2,row26 z23 0 [(5,0,2,.full),
  (1,0,64,.full)])]),
  (5,0,2,.node z4 5 31 6 128 0 [45] [(5,0,2,row49 z23 0 [(1,0,32,row9 z48 683 [(1,0,64,row111 z6 657 [(3,0,32,.node z6 5 31 4 66 683 [5,6] [])])])])])]),
  (1,0,32,.node z8 15 31 5 26 0 [2,20,7] [])]),
  (5,0,2,.node 1127264 40 31 8 108 0 [115,39,11,83] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5095 : Good 19 s5095 :=
  sound (known := []) (table := divisorTable) (t := t5095) (by decide +kernel) none_proven

private def s5130 : State := (1048573,0,5070602400912917605986812821504,{43,103,35227,75181,131071,524221,1048573})
private def t5130 : Trace :=
  row54 1127264 0 [(5,0,4,row62 z21 0 [(5,0,4,.node z4 15 31 4 140 0 [1,1,12] [(5,0,4,.node z23 5 31 2 132 0 [1,1] [(1,0,32,.node z48 5 31 3 196 0 [2,3,1] [(1,0,64,.node z6 15 31 3 132 657 [4,3] [(3,0,32,.node z20 15 31 5 208 887 [1,25,2] [(19,0,2,.node z17 5 31 3 40 888 [1,3] [(3,0,16,.full),
  (5,0,32,.node z17 5 31 3 40 888 [2,3] [])])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5130 : Good 17 s5130 :=
  sound (known := []) (table := divisorTable) (t := t5130) (by decide +kernel) none_proven

private def s5110 : State := (262111,0,2417851639229258349412352,{43,103,35227,75181,131071,262111})
private def t5110 : Trace :=
  .node z0 5 31 4 26 0 [5,3,3] [(1,0,32,.node z0 40 31 9 58 0 [251,125,96,33] [(19,0,0,.node z3 15 31 4 184 0 [7,5,2,1] [(7,0,3,.node z21 5 31 3 44 763 [2,3,1] [(1,0,16,row3 z79 763 [(5,0,1,.full),
  (5,0,2,.full),
  (5,0,4,.full),
  (7,0,2,row5 z7 889 [(9,0,2,row71 z7 440 [])])]),
  (5,0,1,row79 z79 763 [(5,0,1,.full),
  (5,0,2,.full),
  (7,0,1,row1 z5 650 [(5,0,4,.node z5 5 31 3 10 650 [4,1] [])])]),
  (5,0,2,.node z4 5 31 5 80 763 [4,21] [(5,0,2,row71 z23 763 [(1,0,16,row42 z48 0 [(1,0,32,row81 z5 657 [(5,0,4,.node z5 40 31 7 56 890 [9,79,35] [])])])])])]),
  (1,0,64,.boundary)])]),
  (19,0,0,.node z57 5 31 4 184 0 [4,3,1,5] [(7,0,3,.node z3 5 31 6 14 763 [25,19,7] [(1,0,16,row48 1127264 763 [(5,0,1,row56 z21 763 [(5,0,1,.node z4 5 31 3 64 763 [5] [(5,0,1,.node z4 40 31 9 100 763 [5,454,41] [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5110 : Good 20 s5110 :=
  sound (known := [(17,s5130)]) (table := divisorTable) (t := t5110) (by decide +kernel) (add_proven n5130 none_proven)

private def s5061 : State := (131071,0,75557863725914323419136,{43,103,8191,35227,75181,131071})
private def t5061 : Trace :=
  .node z0 5 31 3 58 332 [2,2,1,1] [(11,0,2,.node z0 5 31 4 28 0 [5,4,3] [(5,0,2,row19 1127264 0 [(1,0,32,row21 z7 891 [(19,0,0,.full),
  (5,0,2,.full),
  (5,0,4,.full),
  (5,0,8,.full),
  (7,0,4,.full),
  (3,0,3,.full),
  (9,0,8,row115 72564392 440 [(3,0,9,.full)])]),
  (19,0,0,row21 z7 891 [(1,0,64,.full),
  (5,0,2,.full),
  (5,0,4,.full),
  (5,0,8,.full),
  (7,0,4,.full),
  (3,0,3,.full),
  (5,0,64,.full),
  (9,0,8,.node 90166184 5 31 3 130 440 [3,2] [(3,0,9,.full),
  (3,0,17,row0 721329464 440 [(3,0,16,row14 z1 0 [(3,0,16,.full),
  (31,0,0,row14 z1 892 [])]),
  (3,0,32,row4 z1 0 [(31,0,0,row14 z1 0 [])])])])]),
  (5,0,2,row44 z21 0 [(5,0,2,.node z4 5 31 5 64 0 [23] [(5,0,2,row9 z23 0 [(1,0,16,row6 z48 0 [(1,0,32,row18 z6 657 [(3,0,16,row94 z6 0 [])])])])])])]),
  (19,0,0,.boundary)]),
  (5,0,4,.boundary),
  (19,0,0,.node z0 5 31 5 186 0 [8,7,5,4,5] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5061 : Good 21 s5061 :=
  sound (known := [(19,s5095),(20,s5110)]) (table := divisorTable) (t := t5061) (by decide +kernel) (add_proven n5095 (add_proven n5110 none_proven))

private def s4938 : State := (8807,0,9007199254740992,{37,43,103,127,8191,8807})
private def t4938 : Trace :=
  .node 37592 5 17 2 40 0 [1,1] [(1,0,9,.full),
  (7,0,4,.node z13 40 19 7 62 0 [22,51,8,41,4] [(1,0,8,.full),
  (2,0,16,.full),
  (3,0,5,.full),
  (17,0,0,.node z58 5 31 11 208 0 [1211,227,212] [(5,0,8,.full),
  (1,0,7,row2 z4 0 [(19,0,0,.full),
  (7,0,1,.full),
  (5,0,8,.node z4 40 31 5 36 0 [24,7] [])]),
  (19,0,0,.node 3902168 5 31 7 484 0 [40,17,7,37,10] [(7,0,6,.full),
  (7,0,8,.node z82 5 31 4 66 893 [5,5] [(1,0,64,.full),
  (1,0,128,.full),
  (1,0,20,.full),
  (3,0,17,.full),
  (5,0,32,.full),
  (3,0,18,.full),
  (10,0,8,.full),
  (11,0,6,.full),
  (3,0,20,.full),
  (5,0,64,.node 224190992 5 31 6 36 894 [33,9] [(1,0,36,.full),
  (9,0,32,.full),
  (1,0,65,.full),
  (15,0,5,row22 z1 895 [(9,0,5,.full),
  (31,0,0,row22 z1 896 [])]),
  (4,0,11,row1 448381982 897 [(1,0,32,row88 z1 898 [(31,0,0,row109 z1 899 [])])])]),
  (1,0,36,.node z82 5 31 6 6 900 [41,5] [])]),
  (1,0,128,.node z82 15 31 6 134 901 [13,27,19] [(1,0,36,.full),
  (3,0,33,.full),
  (5,0,64,.full),
  (3,0,34,.full),
  (10,0,16,.full),
  (11,0,6,.full),
  (3,0,36,.full),
  (1,0,68,.node z82 40 31 8 78 882 [29,181,33,5] [])]),
  (1,0,36,.node 3348482 5 31 5 112 0 [7,14,4] []),
  (3,0,33,.node z4 5 31 4 210 0 [3,3,2,4] [(5,0,16,.node 7804334 5 31 5 178 0 [8,9,5,3] [(1,0,32,.node 9018368 5 31 3 98 902 [3,2,1] [(10,0,8,.node 9018368 15 31 7 50 902 [66,35,18] [])])])])]),
  (7,0,6,.boundary)]),
  (5,0,8,row2 z0 0 [(1,0,7,row0 z0 0 [(1,0,4,row0 z0 0 [(19,0,0,.node z3 5 31 5 34 0 [15,8] [(1,0,16,.full)])]),
  (19,0,0,row34 z0 0 [])]),
  (1,0,32,row2 z0 0 [(19,0,0,row100 z58 0 [(7,0,6,.boundary)])]),
  (19,0,0,.node z0 5 31 5 132 0 [15,9] [])])]),
  (1,0,16,row31 z2 332 [(1,0,12,.full),
  (2,0,16,.full),
  (3,0,9,.full),
  (5,0,5,row11 z2 335 [(17,0,0,.node z2 15 19 3 66 335 [5,1] [])]),
  (17,0,0,.node z2 5 19 5 14 332 [3,4,16] [])]),
  (1,0,12,row32 z49 0 [(2,0,8,row31 z2 0 [(1,0,8,row64 z43 358 [(17,0,0,.full),
  (5,0,4,.full),
  (19,0,0,.full),
  (7,0,4,.full),
  (5,0,8,.full),
  (5,0,16,row2 12118088 0 [(3,0,10,row0 155170304 132 [(9,0,3,row4 z1 0 [(31,0,0,row25 z1 0 [])])])])]),
  (17,0,0,.node z13 5 19 2 40 0 [1,1] [(5,0,4,.node z16 15 19 2 48 0 [2,1] [(1,0,32,row5 z0 0 [(19,0,0,.node z0 5 31 4 176 0 [5,2,5] [])])])])]),
  (1,0,16,.node z49 40 17 3 40 358 [6,1] [])]),
  (2,0,32,.node 37592 5 17 2 42 0 [1,1,1] [(3,0,9,.node z2 5 19 2 12 332 [1,1] [(1,0,16,.node z29 5 19 3 26 332 [1,4,1] [(17,0,0,.boundary),
  (11,0,2,.node z13 5 19 2 28 0 [1,1,1] [(5,0,2,.node z16 5 19 4 12 0 [5,4] [(1,0,16,.node z16 40 19 3 12 0 [4,3] [])])])]),
  (17,0,0,.node z2 5 19 5 12 332 [11,11] [])])]),
  (3,0,9,row117 75182 0 [(1,0,16,row117 75182 332 [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4938 : Good 25 s4938 :=
  sound (known := [(22,s4987),(20,s5020),(21,s5061)]) (table := divisorTable) (t := t4938) (by decide +kernel) (add_proven n4987 (add_proven n5020 (add_proven n5061 none_proven)))

private def s5166 : State := (131071,1,9444732965739290427392,{43,103,8191,9397,11743,131071})
private def t5166 : Trace :=
  .node z4 5 31 5 23 903 [6,2,7,11] [(3,1,4,.full),
  (11,0,2,.full),
  (3,1,8,.full),
  (5,0,4,.full),
  (19,0,0,.full),
  (12,1,1,.full),
  (4,1,16,.full),
  (7,0,3,.full),
  (18,1,0,.full),
  (7,0,4,.full),
  (1,0,10,.node z4 15 31 4 19 904 [7,6,2] [(5,0,8,.node z1 5 56 1 1 905 [1] [(16,1,1,.full),
  (5,0,5,.full),
  (4,1,3,.full),
  (3,0,16,.full),
  (7,0,3,.full),
  (7,1,3,.full),
  (6,1,8,.full),
  (1,1,9,.full),
  (15,1,4,row4 z1 906 [(31,0,0,.full)]),
  (16,1,2,row22 z1 0 [(31,0,0,.node 6441664508 5 57 2 6 0 [1,1] [(2,0,16,.node 92341796864 5 61 2 84 0 [1,1,1] [(31,0,1,.node 92341796864 5 61 4 42 0 [6,4,3] [])])])]),
  (7,1,16,row4 z1 367 [(31,0,0,row90 z1 906 [])]),
  (31,0,0,.node z1 5 56 4 1 907 [11] [])])]),
  (1,0,18,row132 z24 15 [(5,0,8,.node 16906224 5 31 8 35 908 [49,59,103] [(9,0,4,.full),
  (16,1,1,.full),
  (9,1,4,row103 45083264 0 [(3,0,8,row3 z17 0 [(7,0,3,.full),
  (2,0,8,.full),
  (5,0,16,row3 z17 367 [])]),
  (7,0,3,row1 57735164 0 [(2,0,4,.full)])]),
  (4,1,3,row0 z6 909 [(3,0,4,row5 z6 909 [])])]),
  (9,0,4,.node 8454144 15 31 5 11 910 [18,7,5] [(16,1,1,row3 z7 0 [(2,0,16,.full),
  (9,0,2,row134 1238557184 367 [(3,0,16,.node 34628169728 5 60 1 16 911 [1] [(9,0,2,.full),
  (31,0,0,.full),
  (10,0,8,.full),
  (12,0,8,.full)]),
  (9,0,2,row25 z1 367 [(31,0,0,row25 z1 367 [])])])])])]),
  (8,1,3,.node z4 5 31 6 36 0 [37,14] [(5,0,8,row54 z24 0 [(9,0,2,row0 z6 0 [(2,0,4,.full),
  (3,0,8,.full)])])]),
  (5,0,32,.node z24 5 31 5 71 15 [7,4,11,3] [(9,0,8,.node z76 5 31 5 39 0 [11,7,3,5] [(3,0,6,.node 8454144 15 31 5 42 912 [16,9,5] [(16,1,1,row47 33816572 0 [(3,0,2,row6 53995064 0 [(2,0,8,.full),
  (3,0,4,.full)]),
  (2,0,16,row0 53995064 913 [(3,0,8,.full)])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5166 : Good 23 s5166 :=
  sound (known := []) (table := divisorTable) (t := t5166) (by decide +kernel) none_proven

private def s5155 : State := (11743,1,72057594037927936,{43,103,8191,9397,11743})
private def t5155 : Trace :=
  .node z0 5 31 3 15 914 [2,2,1,2] [(7,0,2,.full),
  (1,0,4,.full),
  (1,0,8,.full),
  (1,1,3,.full),
  (8,1,1,.full),
  (7,1,2,.full),
  (2,1,3,.full),
  (9,1,1,.full),
  (1,1,16,.full),
  (8,1,2,.full),
  (17,0,0,.boundary),
  (3,1,4,.node z0 15 31 6 46 0 [31,17,6,8] [(11,0,2,.full),
  (19,0,0,.node z37 5 31 6 108 0 [21,12,19,4] [(7,0,3,.full),
  (1,0,32,.node z85 5 31 7 14 0 [17,8,81] [(1,0,6,.full),
  (1,0,10,row0 805203968 131 [(4,0,4,.full),
  (9,0,2,.full),
  (12,0,4,row0 805203968 0 [])]),
  (4,0,16,row2 z34 349 [(9,0,4,.full),
  (5,0,9,row1 z34 349 [])])]),
  (1,0,6,row19 z37 0 [])])]),
  (11,0,2,.node z18 5 31 5 13 0 [8,15,3] [(3,1,4,.full),
  (5,0,2,.full),
  (19,0,0,.node z3 5 31 9 9 0 [307,79] [(12,1,1,.full),
  (4,1,8,.full),
  (18,1,0,row18 z24 0 [(7,0,2,.full),
  (1,0,32,.full),
  (9,0,4,.node z24 5 31 4 34 0 [5,6] [])]),
  (7,0,2,.node z8 40 31 8 39 915 [109,25,89,27] [(1,0,16,.full),
  (1,1,8,.full),
  (1,0,32,.node z24 40 31 8 43 916 [111,62,7,69] [(1,1,16,.full),
  (9,0,2,row1 z5 917 [(16,1,1,.full),
  (1,1,16,row1 72564392 471 [(5,0,3,.full),
  (5,0,8,.full),
  (3,0,5,.node 72564392 5 31 3 32 477 [3] [])]),
  (5,0,3,row0 z5 918 [(5,0,2,.full)]),
  (5,0,8,row127 72564392 919 [(3,0,5,row17 72564392 0 [])])])])]),
  (1,0,32,.node z83 5 31 3 11 920 [2,1,3] [(1,1,16,.full)])]),
  (12,1,1,row2 z9 0 [(7,0,1,row1 z8 0 [(1,0,16,row5 z24 0 [(9,0,1,row3 z24 0 [])])])]),
  (4,1,8,row3 z9 0 [(7,0,2,row2 z8 0 [(1,0,16,.node z8 5 31 5 20 0 [22,3] [])])]),
  (18,1,0,row131 z18 0 [])]),
  (3,1,8,row44 z57 921 [(5,0,4,row26 z34 921 [(1,0,16,.full),
  (19,0,0,.full),
  (7,0,3,.full),
  (1,0,6,.full),
  (5,0,5,row50 z34 0 [])]),
  (19,0,0,.node z9 15 31 4 84 921 [4,1,10] [(7,0,3,.node z3 15 31 2 16 922 [3] [(7,0,1,.full),
  (1,0,8,.full)]),
  (7,0,4,row39 z8 0 [(1,0,16,row26 z34 0 [(1,0,16,.full),
  (1,0,6,.full),
  (5,0,5,row50 z34 0 [])]),
  (1,0,32,row20 2419058 0 [(1,0,6,.node 2419058 5 31 6 10 0 [11,36] [])])])]),
  (7,0,3,row55 z57 922 [])]),
  (5,0,4,.node 563664 15 31 6 15 0 [23,22,12,4] [(1,0,16,row48 z18 15 [(19,0,0,.node 3401472 5 31 4 75 920 [3,1,6,2] [(12,1,1,.full),
  (4,1,8,.full),
  (7,0,3,.full),
  (18,1,0,.full),
  (1,0,32,.full),
  (1,0,6,.node 8454144 5 31 3 18 923 [3,3] [(1,1,8,.full),
  (16,1,1,row6 z5 0 [(5,0,4,.node z5 5 31 5 16 0 [23] [])])]),
  (1,0,10,row132 z24 15 [(1,1,8,row0 201326144 131 [(9,0,2,.full),
  (6,0,16,row0 201326144 131 [])]),
  (9,0,2,.node 8454144 15 31 4 9 924 [3,11] [(16,1,1,row3 33816572 0 [(5,0,2,.full),
  (2,0,16,.full)])])]),
  (1,1,32,.node 3145722 5 31 7 14 0 [17,8,81] []),
  (8,1,3,row43 z24 0 [(9,0,1,.node z24 5 31 5 24 0 [11,14] [])])]),
  (12,1,1,row2 2419058 0 [(1,0,3,row3 z37 0 []),
  (1,0,5,.node 2419058 40 31 7 10 0 [109,16] [])]),
  (4,1,8,row3 z37 0 [(7,0,3,.full),
  (1,0,6,row3 z37 0 [])]),
  (7,0,3,row1 z18 925 [(18,1,0,.full)]),
  (18,1,0,.node z18 15 31 6 14 0 [3,43,14] [])]),
  (19,0,0,.node z18 15 31 7 77 920 [6,42,13,60] [(12,1,1,row39 2419058 0 [(1,0,16,.full),
  (1,0,3,.node z37 5 31 4 24 0 [7,4] []),
  (1,0,5,row52 z24 0 [(9,0,1,.node z24 40 31 5 12 0 [21,10] [])])]),
  (4,1,8,row42 z37 0 [(7,0,3,.full),
  (1,0,16,.full),
  (1,0,6,row19 z37 0 [])]),
  (7,0,3,.node z3 15 31 4 19 925 [7,6,2] [(18,1,0,.full),
  (1,0,8,.full)]),
  (18,1,0,.node z3 15 31 8 78 0 [11,165,51,16] [(1,0,32,.node 2419058 15 31 7 14 0 [23,9,85] [(1,0,6,.full),
  (1,0,10,row0 90166184 926 [(9,0,2,.full),
  (3,0,5,row43 90166184 0 [])])])])]),
  (12,1,1,row50 528384 0 []),
  (4,1,8,row48 z57 0 [(7,0,3,row1 z57 763 [])])]),
  (19,0,0,.node z57 5 31 5 77 0 [8,4,9,6] [(12,1,1,.node 528384 5 31 8 46 0 [48,96,15,69] []),
  (4,1,16,.node z57 5 31 6 60 0 [12,24,4,17] [(7,0,3,row44 z9 763 [(7,0,1,row53 z3 763 [(1,0,2,row1 z8 763 [(1,0,8,.node z8 5 31 3 6 763 [5,1] [])])])])]),
  (7,0,3,.node z18 5 31 4 22 925 [6,1,5] [(18,1,0,.node z18 15 31 6 22 763 [32,5,23] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5155 : Good 24 s5155 :=
  sound (known := [(23,s5166)]) (table := divisorTable) (t := t5155) (by decide +kernel) (add_proven n5166 none_proven)

private def s5435 : State := (524221,1,77371252455336267181195264,{9397,13183,131071,504991,524221})
private def t5435 : Trace :=
  row16 z18 927 [(19,0,0,.node z24 5 31 2 65 927 [2,1] [(18,1,0,.full),
  (1,0,32,.full),
  (1,1,32,row3 z24 0 [(5,0,4,.full),
  (9,0,1,.full)]),
  (5,0,4,row81 14433792 928 [(9,0,1,.node z1 5 56 3 1 929 [5] [(2,1,2,.full),
  (5,0,8,.full),
  (3,0,16,.full),
  (5,1,32,.full),
  (9,1,8,.full),
  (7,1,16,row8 z1 930 [(31,0,0,.full)]),
  (31,0,0,.node 3221219328 5 56 5 1 931 [21] [(8,1,16,.node 55286443544 5 60 1 8 932 [1] [(3,0,5,.full)]),
  (11,1,8,.node z103 15 61 4 136 933 [5,9] [(2,0,64,.full),
  (3,0,5,.full),
  (15,0,8,.node 206158036928 5 61 3 8 0 [5] [(6,0,32,row95 z111 934 [(19,0,4,.full)])])])])]),
  (2,1,4,row0 z6 256 [(5,0,8,.full),
  (3,0,16,row18 z6 256 [])]),
  (9,1,1,row81 z5 0 [(5,0,8,.node z5 15 31 4 48 242 [9,5] [])])]),
  (9,0,1,.node 6059892 5 31 3 36 935 [1,3] [(2,1,4,row2 z5 0 [(5,0,8,row0 z7 256 [(9,0,2,.full)])])])]),
  (18,1,0,row75 z18 0 [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5435 : Good 20 s5435 :=
  sound (known := []) (table := divisorTable) (t := t5435) (by decide +kernel) none_proven

private def s5404 : State := (262111,1,1208925819614629174706176,{43,367,9397,13183,131071,262111})
private def t5404 : Trace :=
  .node z0 5 31 3 35 0 [3,1,1] [(3,1,8,row58 z0 0 [(5,0,3,.node z0 5 31 3 6 0 [3,3] [(1,0,4,.full),
  (19,0,0,.full)]),
  (1,0,16,row62 z19 0 [(19,0,0,.full),
  (7,0,3,.node z19 15 31 5 6 789 [14,15] [])]),
  (19,0,0,.node z19 5 31 3 152 0 [2,3,1] [(1,0,64,.node z24 5 31 3 20 936 [3,1] [(7,0,3,.full),
  (5,0,8,.full),
  (9,0,4,row1 90166184 937 [(11,0,3,.full),
  (9,0,4,.full),
  (3,0,9,row8 z1 938 [(3,0,32,.node 3531467042 5 56 4 14 0 [9,2,2] [(4,0,5,.full),
  (11,0,8,.full),
  (31,0,0,.full),
  (1,0,17,.full)]),
  (4,0,5,row4 z1 10 [(11,0,2,row4 z1 10 [(31,0,0,row8 z1 10 [])]),
  (31,0,0,row4 z1 10 [])]),
  (11,0,8,row8 z1 0 [(31,0,0,row72 z1 0 [])]),
  (31,0,0,row8 z1 0 [])])])]),
  (7,0,3,row45 z4 25 [(5,0,2,.node z4 15 31 4 82 738 [10,3,2] [])])])]),
  (5,0,3,.node z0 5 31 3 11 0 [4,1,1] [(1,0,8,.boundary),
  (19,0,0,.node z18 5 31 7 74 927 [15,17,69] [(18,1,0,.node z3 5 31 4 74 0 [5,5,2] [(1,0,32,row3 z24 0 [(5,0,4,.full),
  (9,0,1,.full)])])])]),
  (1,0,32,.node z0 5 31 4 43 252 [7,3,1,2] [(19,0,0,.node z3 5 31 3 43 939 [1,3,1,1] [(12,1,1,.node z4 40 31 9 214 0 [122,252,19,76,36] [(1,0,32,.full),
  (5,0,8,.node 9676322 5 31 5 226 0 [7,9,4,5] [(9,0,2,row6 z6 0 [(1,0,3,.full),
  (5,0,8,row1 33816512 0 [(3,0,16,.full),
  (6,0,8,.full)]),
  (3,0,32,.node z6 15 31 5 162 0 [5,22,1] [])]),
  (1,0,5,.node 9676322 5 31 8 56 0 [107,51,55] [])])]),
  (4,1,3,.node 3029948 5 31 3 42 0 [2,3,1] [(1,0,16,row3 z24 0 [(2,0,16,.full),
  (5,0,4,.full),
  (9,0,1,.full)]),
  (2,0,32,.node 3029948 5 31 7 42 0 [44,50,13] [])]),
  (18,1,0,.node z19 15 31 6 186 0 [15,15,7,17,5] [(1,0,64,.node z24 15 31 3 36 940 [6,1] [(7,0,3,.full),
  (5,0,16,.full),
  (3,0,9,.full),
  (9,0,4,.full)]),
  (7,0,3,row45 z4 25 [(5,0,4,.node z4 15 31 8 146 738 [163,49,26] [])])]),
  (1,0,64,.node z19 5 31 5 59 941 [3,7,6,2,7] [(7,0,3,.node z19 5 31 5 11 821 [6,9,10] [])])])]),
  (19,0,0,.node z0 40 31 12 175 252 [1514,741,101,248,284,1162] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5404 : Good 22 s5404 :=
  sound (known := [(20,s5435)]) (table := divisorTable) (t := t5404) (by decide +kernel) (add_proven n5435 none_proven)

private def s5375 : State := (131071,1,37778931862957161709568,{43,367,8191,9397,13183,131071})
private def t5375 : Trace :=
  .node 504992 15 19 9 91 942 [169,75,176,27,31] [(3,1,4,.node z0 5 31 2 98 0 [1,1,1] [(5,0,3,row58 z0 0 [(19,0,0,.node z85 5 31 3 74 0 [2,3,1] [(1,0,32,row3 z24 0 [(4,0,8,.full),
  (5,0,4,.full),
  (9,0,1,.full)]),
  (4,0,8,.node z85 5 31 9 42 0 [175,201,53] [])])]),
  (19,0,0,.node z3 5 31 3 106 0 [2,1,1,2] [(1,0,64,.node z3 5 31 7 106 0 [49,16,19,25] [])])]),
  (3,1,8,row65 z0 921 [(5,0,4,row24 z0 921 [(5,0,3,.full),
  (1,0,32,.full),
  (19,0,0,.full)]),
  (5,0,3,row27 z0 921 [(19,0,0,.node z9 15 31 6 72 921 [12,47] [(7,0,1,row39 z8 0 [(1,0,16,.full),
  (1,0,32,row64 z4 0 [(5,0,2,.node z5 15 31 3 68 242 [1,6] [(5,0,8,row0 230939648 242 [(3,0,16,.full),
  (10,0,2,row23 230939648 943 [])])])])])])]),
  (19,0,0,.node z9 5 31 3 162 921 [2,1,3] [(7,0,4,.node z3 5 31 3 146 0 [3,1,2] [(1,0,32,.node z19 5 31 4 82 0 [3,3,6] [(7,0,3,row79 z19 25 [])])])])]),
  (5,0,4,.boundary),
  (3,1,16,row16 z0 0 [(5,0,3,row1 z0 0 [(19,0,0,.node z9 5 31 3 76 0 [1,1,4] [(7,0,1,.node z3 5 31 4 70 0 [3,3,6] [(1,0,16,row56 z8 0 [(1,0,16,.node z8 40 31 6 6 0 [29,33] [])])])])]),
  (19,0,0,.node z0 5 31 5 186 0 [5,11,2,2,8] [])]),
  (5,0,3,.node z0 5 31 2 3 0 [1,1] [(19,0,0,.node z0 5 31 5 83 252 [9,9,2,7] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5375 : Good 23 s5375 :=
  sound (known := [(22,s5404)]) (table := divisorTable) (t := t5375) (by decide +kernel) (add_proven n5404 none_proven)

private def s5568 : State := (524287,0,79228162514264337593543950336,{103,367,8191,18793,33023,131071,524287})
private def t5568 : Trace :=
  .node z4 5 31 2 130 944 [2,1] [(7,0,4,.full),
  (1,0,64,.full),
  (5,0,3,.full),
  (6,0,16,.node 67631072 5 31 3 6 945 [3,3] [(5,0,16,.full),
  (3,0,5,.full),
  (5,0,32,.full),
  (3,0,64,.full),
  (19,0,1,row55 67631072 946 [(9,0,8,.node z12 5 31 4 2 947 [9] [(5,0,16,.full),
  (5,0,3,.full),
  (1,0,9,row23 z12 947 [(3,0,16,row10 197031248384 947 [(31,0,0,.full),
  (9,0,16,row10 197031248384 0 [])])]),
  (3,0,64,row0 882819968 948 [(7,0,5,.node 882819968 40 31 0 0 949 [] [])])]),
  (5,0,32,.node 882819968 5 31 3 132 950 [1,3] [(5,0,3,.full),
  (1,0,17,row22 z1 951 [(3,0,16,row25 z1 952 [(1,0,5,.full),
  (31,0,0,.full)]),
  (1,0,5,.node z1 5 56 2 8 0 [3] [(31,0,0,.node z1 15 56 5 8 132 [29] [])]),
  (31,0,0,.node z1 5 56 3 32 367 [5] [])]),
  (3,0,64,.node 882819968 5 31 3 4 950 [3] [(7,0,5,row23 2147205122 953 [(1,0,3,row4 z1 954 [(31,0,0,row4 z1 954 [])])])]),
  (7,0,5,.node 882819968 5 31 5 34 0 [6,15] [])])]),
  (9,0,16,.node 96195104 5 31 3 162 955 [4,1,1] [(5,0,32,.node z93 40 31 14 212 956 [393,4079,5806,5761] [(5,0,6,.full),
  (1,0,17,.full),
  (1,0,18,.node 541048568 5 31 3 34 957 [3,2] [(3,0,8,row5 991067648 958 [(3,0,8,row23 991067648 959 [(9,0,5,row4 z1 960 [(31,0,0,row4 z1 953 [])])]),
  (9,0,5,row104 991067648 961 [])]),
  (3,0,16,row99 541048568 952 [])])]),
  (5,0,6,row20 z106 962 [(1,0,5,row0 z12 962 [(3,0,4,row4 z1 962 [(31,0,0,row4 z1 0 [])])])])]),
  (5,0,64,.node 96195104 5 31 3 194 963 [4,1,1] [(5,0,6,row20 z106 964 [(1,0,9,row3 541048568 964 [(3,0,4,.node 541048568 40 31 4 20 965 [3,7] [])])])])]),
  (5,0,32,.node z76 5 31 3 194 944 [1,3,2] [(3,0,5,row81 z5 944 [(5,0,8,row6 z6 966 [(3,0,8,.node z6 15 31 4 82 967 [1,12,1] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5568 : Good 21 s5568 :=
  sound (known := []) (table := divisorTable) (t := t5568) (by decide +kernel) none_proven

private def s5641 : State := (524287,0,4835703278458516698824704,{103,367,8191,33023,150343,524287})
private def t5641 : Trace :=
  .node z31 15 31 4 82 0 [2,12,1] [(7,0,4,row6 z50 0 [(1,0,16,.full),
  (3,0,8,.full),
  (5,0,3,.full),
  (1,0,32,row1 z5 968 [(6,0,4,.full),
  (5,0,16,.full)]),
  (6,0,4,.node 16907768 15 31 4 70 968 [8,1,6] [(5,0,8,.node z1 5 56 2 20 969 [1,1] [(3,0,16,.full),
  (19,0,1,.full),
  (5,0,16,.full),
  (31,0,0,.node z1 5 56 2 20 30 [1,1] [])]),
  (3,0,32,.node z93 5 31 2 4 970 [1] [(19,0,1,.full),
  (1,0,9,.full),
  (1,0,10,.node z1 5 56 9 10 971 [161,241] [(31,0,0,.full)])])])]),
  (1,0,32,row1 z50 0 [(3,0,16,.full),
  (5,0,3,.full),
  (6,0,8,row73 z20 972 [(3,0,5,.full),
  (3,0,32,row0 z25 973 [(19,0,1,.full),
  (5,0,6,.full),
  (11,0,16,row0 z25 974 [])]),
  (19,0,1,.node z20 5 31 5 34 0 [9,15] [])])]),
  (3,0,16,.node z50 5 31 4 98 0 [5,3,4] [(5,0,3,.full),
  (6,0,8,row124 z5 0 [(3,0,5,row47 53995064 15 [(3,0,4,.full),
  (5,0,2,.full),
  (3,0,8,.full),
  (3,0,16,row1 67631072 975 [(5,0,8,.node 541048568 15 31 3 34 976 [1,6] [(1,0,3,row4 2164194272 977 [(3,0,4,.full),
  (31,0,0,.full),
  (5,0,4,.full)]),
  (3,0,16,row8 z1 978 [(31,0,0,row8 z1 978 [])])])])]),
  (3,0,16,.node 16907768 5 31 3 38 0 [3,1,2] [(5,0,8,.node 67631072 5 31 4 4 979 [11] [(3,0,8,.full),
  (19,0,1,row4 z1 980 [(5,0,4,.full),
  (5,0,3,.full),
  (31,0,0,row8 z1 367 [])]),
  (5,0,8,.node 96195104 15 31 2 64 981 [3] [(5,0,6,.full)])]),
  (3,0,16,row24 96195104 982 [(19,0,1,row0 z93 983 [(5,0,3,.full),
  (1,0,5,row4 z1 367 [(31,0,0,.full)])]),
  (5,0,6,row0 z106 984 [(1,0,3,row4 z1 311 [(31,0,0,row4 z1 0 [])])])])]),
  (5,0,8,.node z5 15 31 5 38 15 [7,3,20] [])])]),
  (5,0,3,row43 z50 0 [(6,0,2,row63 z5 0 [(3,0,8,.node z5 40 31 4 16 0 [15] [(5,0,4,row0 67631072 985 [(3,0,4,.full),
  (5,0,4,row6 67631072 0 [])])]),
  (5,0,4,.node z5 15 31 5 24 0 [9,19] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5641 : Good 21 s5641 :=
  sound (known := []) (table := divisorTable) (t := t5641) (by decide +kernel) none_proven

private def s5734 : State := (524221,0,73786976294838206464,{103,367,18793,33023,524221})
private def t5734 : Trace :=
  row15 z0 0 [(19,0,0,.node z3 15 31 4 82 986 [7,7,1] [(1,0,32,.node z31 5 31 5 16 0 [23] [(5,0,3,row6 z50 0 [(6,0,2,row63 z39 966 [(3,0,8,row5 16907768 966 [(3,0,8,row23 z25 967 [(11,0,4,row4 z1 0 [(31,0,0,row4 z1 0 [])])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5734 : Good 21 s5734 :=
  sound (known := []) (table := divisorTable) (t := t5734) (by decide +kernel) none_proven

private def s5794 : State := (131071,0,2361183241434822606848,{367,8191,18793,53147,131071})
private def t5794 : Trace :=
  .node z13 5 19 2 20 0 [1,1] [(3,0,4,.node z0 5 31 3 44 0 [2,3,2] [(2,0,4,row62 z9 0 [(5,0,2,.full),
  (19,0,0,.node z38 5 31 6 72 0 [37,10] [(7,0,2,.full),
  (1,0,32,.full),
  (3,0,8,.full)]),
  (7,0,2,row64 z38 0 [(3,0,4,row39 z8 0 [(1,0,8,.node z4 5 31 3 20 0 [1,5] [(5,0,2,row2 z6 15 [(3,0,4,.full),
  (3,0,16,.full)])])])])]),
  (5,0,2,row62 850352 335 [(1,0,16,.node 850352 40 31 8 28 335 [5,55,190] [(19,0,0,.full),
  (4,0,2,row0 z4 0 [(3,0,4,.full),
  (5,0,2,.node z4 15 31 7 48 0 [27,88] [])])]),
  (19,0,0,row3 z38 335 [(4,0,2,row35 z4 0 [(1,0,16,.full),
  (3,0,4,.full),
  (5,0,2,.node z5 5 31 2 96 0 [1,2] [(5,0,8,row5 z6 408 [(3,0,16,row9 108844928 408 [(7,0,8,.full)])])])]),
  (1,0,32,.node z38 15 31 3 12 335 [1,6] [(3,0,8,.full)]),
  (3,0,8,.node z38 15 31 7 108 335 [6,67,18,31] [])]),
  (4,0,2,row44 850352 0 [])]),
  (19,0,0,.node 850352 5 31 4 116 335 [5,1,4,4] [(4,0,4,.node z9 5 31 3 56 0 [1,2,3] [(7,0,2,.node z9 40 31 9 92 0 [47,164,193,101] [])])])]),
  (2,0,8,.node z13 15 19 2 20 0 [2,1] [(5,0,2,row0 z0 0 [(1,0,16,row3 z0 0 [(19,0,0,row3 z3 0 [(1,0,32,.node z3 5 31 5 8 944 [21] [])])]),
  (19,0,0,row66 z0 0 [])])]),
  (5,0,2,row31 z16 0 [(1,0,16,.node z16 15 19 4 24 0 [11,2] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5794 : Good 22 s5794 :=
  sound (known := []) (table := divisorTable) (t := t5794) (by decide +kernel) none_proven

private def s5844 : State := (131071,0,302231454903657293676544,{103,367,8191,18793,66047,131071})
private def t5844 : Trace :=
  .node z29 5 19 3 8 987 [5] [(3,0,8,.node z13 5 19 4 72 987 [5,3] [(11,0,1,row39 z0 988 [(5,0,2,row62 z0 988 [(1,0,32,.node z38 40 31 4 8 989 [15] [(19,0,0,.full),
  (3,0,8,.full)]),
  (19,0,0,row49 z4 988 [(1,0,64,.full),
  (3,0,8,.full),
  (5,0,4,.node z4 5 31 5 192 990 [15,8] [])])]),
  (19,0,0,.node z9 5 31 3 176 988 [1,2,3] [(7,0,2,.node z9 15 31 8 216 988 [23,79,93,49] [])])]),
  (5,0,4,row20 z0 988 [(1,0,32,row74 z0 988 [(19,0,0,.node z3 5 31 4 50 988 [5,2,5] [(1,0,64,row24 z38 988 [(3,0,16,.node z31 5 31 2 144 991 [1,1] [(5,0,3,row60 z4 991 [(5,0,2,.node z4 5 31 4 112 991 [6,5,2] [])])])])])]),
  (19,0,0,.node z0 5 31 4 178 988 [3,1,4,4] [])])]),
  (11,0,1,.node z29 15 19 7 36 988 [107,5] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5844 : Good 22 s5844 :=
  sound (known := []) (table := divisorTable) (t := t5844) (by decide +kernel) none_proven

private def s5554 : State := (18793,1,4503599627370496,{43,103,367,8191,18793})
private def t5554 : Trace :=
  .node z2 5 19 2 52 914 [1,1,1] [(1,1,3,row93 z0 0 [(2,0,8,.full),
  (17,0,0,.full),
  (3,0,4,.full),
  (5,0,2,.full),
  (19,0,0,row6 z3 992 [(7,0,2,.full),
  (1,0,16,.full)])]),
  (8,1,1,.node z13 5 19 5 40 0 [12,7] [(17,0,0,.node z9 40 31 6 98 944 [27,27,8] [(3,0,8,.full),
  (11,0,1,.full),
  (5,0,4,.full),
  (19,0,0,.boundary),
  (7,0,4,.node z8 15 31 5 48 944 [22,7] [(5,0,3,row42 z50 0 [(1,0,8,row52 z39 966 [(6,0,2,.full),
  (5,0,4,.full),
  (3,0,8,row3 z39 966 [])]),
  (6,0,2,.node z39 5 31 5 52 966 [4,7,16] [(5,0,2,.full),
  (3,0,8,row102 16907768 966 [(3,0,8,row25 z1 967 [(9,0,2,.full),
  (31,0,0,row25 z1 0 [])])])])]),
  (1,0,32,row6 z50 0 [(6,0,8,.node z50 15 31 4 82 944 [1,11,3] [])])])]),
  (3,0,8,.node z9 5 31 4 50 0 [4,5,5] [(11,0,1,.full),
  (5,0,4,.full),
  (19,0,0,.boundary),
  (7,0,4,.node z31 5 31 4 40 0 [7,5] [(3,0,8,.node z8 5 31 3 40 0 [5,1] [(5,0,3,row52 z50 0 [(1,0,2,row3 z88 0 [(6,0,1,.full),
  (3,0,2,row93 z88 0 [])]),
  (6,0,1,row19 z88 0 [(3,0,2,row44 z39 0 [(3,0,2,row87 z39 0 [])])])]),
  (1,0,8,row5 z50 0 [(6,0,4,row30 z50 0 [])])]),
  (5,0,3,.node z8 5 31 3 18 0 [5,1] [(1,0,4,row3 z50 0 [(6,0,1,row41 z50 0 [])])])])]),
  (11,0,1,row61 z0 0 [(5,0,2,row92 z0 944 [(1,0,16,.full),
  (19,0,0,.full)]),
  (19,0,0,.node z9 5 31 3 80 0 [3,3] [(7,0,2,.node z3 5 31 4 72 0 [7,5] [(1,0,16,.node z8 5 31 4 8 0 [11] [(1,0,16,row0 z50 0 [(6,0,4,row9 z50 944 [])])])])])]),
  (5,0,4,row15 z0 0 [(1,0,16,.boundary),
  (19,0,0,.node z0 5 31 4 82 0 [3,4,5] [])])]),
  (7,1,2,.node z59 15 19 5 10 654 [7,21] [(17,0,0,row16 z0 654 [(3,0,8,row6 z19 654 [(5,0,4,.full),
  (5,0,3,.full),
  (19,0,0,.full),
  (7,0,4,.full),
  (3,0,32,.full),
  (7,0,3,row3 z4 993 [(5,0,4,row0 z6 994 [(3,0,16,row134 z17 995 [(5,0,16,row29 z1 974 [(31,0,0,row29 z1 974 [])])])])])]),
  (5,0,4,row20 z0 0 [(5,0,3,row3 z0 0 [(1,0,8,.full),
  (19,0,0,.full)]),
  (1,0,32,.node z0 5 31 6 34 0 [35,13] [(19,0,0,.full)]),
  (19,0,0,row45 z3 0 [(1,0,64,row6 z19 996 [(7,0,3,row3 z4 997 [(5,0,4,row0 z25 998 [(3,0,32,.full),
  (11,0,8,row0 z25 0 [])])])])])]),
  (5,0,3,row1 z0 0 [(19,0,0,.node z0 15 31 8 82 0 [127,23,91] [])]),
  (19,0,0,.node z0 5 31 4 202 0 [2,5,1,4] [])]),
  (3,0,8,row30 z0 654 [(5,0,4,row15 z0 0 [(5,0,3,row2 z0 0 [(1,0,4,row0 z38 0 [(19,0,0,.full),
  (3,0,2,.full)]),
  (19,0,0,row6 z38 0 [(1,0,16,.full),
  (3,0,2,.full)])]),
  (1,0,16,.node z0 5 31 4 18 0 [5,7] [(19,0,0,row9 z19 0 [(1,0,32,.full),
  (3,0,8,.full),
  (7,0,3,row5 z19 993 [])])]),
  (19,0,0,.node z3 5 31 4 18 0 [5,7] [(1,0,32,row1 z38 0 [(3,0,8,row9 z19 0 [(7,0,3,row5 z19 999 [])])])])]),
  (5,0,3,row27 z0 0 [(19,0,0,.node z0 15 31 5 42 0 [13,8,9] [])]),
  (19,0,0,.node z0 5 31 4 106 0 [2,5,3,3] [])])]),
  (2,1,3,.node z59 5 19 4 20 0 [7,6] [(17,0,0,.boundary),
  (3,0,4,.node 212588 15 19 8 28 0 [167,52,27] [(2,0,4,.node z13 5 19 3 12 0 [3,2] [(5,0,2,row2 z0 0 [(1,0,8,row2 z0 0 [(19,0,0,.node z0 40 31 7 36 0 [57,67] [])]),
  (19,0,0,row64 z0 0 [])])])])]),
  (9,1,1,.node z59 5 19 3 10 0 [3,3] [(17,0,0,.boundary),
  (3,0,8,row31 z29 987 [(11,0,1,.node z29 15 19 3 20 988 [6,1] [])])]),
  (8,1,2,.node z2 5 19 3 24 0 [3,3] [(17,0,0,.node z59 5 19 3 10 0 [1,4] [(3,0,8,.node z13 5 19 3 74 0 [2,2,1] [(5,0,4,.node z16 5 19 2 32 0 [1] [(5,0,3,.node z16 15 19 4 14 0 [2,3,8] [(1,0,8,row3 z0 0 [(19,0,0,.node z0 5 31 5 78 0 [3,3,9,11] [])])]),
  (1,0,32,row20 z0 0 [(19,0,0,.node z0 5 31 3 178 0 [1,1,2,2] [])])])])])]),
  (1,1,16,.node z2 5 19 2 20 332 [1,1] [(17,0,0,.node z2 5 19 5 20 332 [11,11] [])]),
  (17,0,0,.node z2 5 19 6 53 1000 [4,14,15,19] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5554 : Good 24 s5554 :=
  sound (known := [(21,s5568),(21,s5641),(21,s5734),(22,s5794),(22,s5844)]) (table := divisorTable) (t := t5554) (by decide +kernel) (add_proven n5568 (add_proven n5641 (add_proven n5734 (add_proven n5794 (add_proven n5844 none_proven)))))

private def s5885 : State := (262111,0,4835703278458516698824704,{37,43,127,9887,11743,131071,262111})
private def t5885 : Trace :=
  .node z58 5 31 3 84 0 [3,1,2] [(1,0,7,.full),
  (1,0,64,.node 10124288 5 31 3 76 1001 [4,1,1] [(19,0,0,.full),
  (7,0,6,.full),
  (2,0,10,.full),
  (5,0,32,.node z34 15 31 7 150 1002 [27,3,5,84] [(10,0,8,.full),
  (11,0,6,.full),
  (5,0,18,.node z100 15 31 7 30 1003 [49,9,53,8] [(3,0,16,.full),
  (15,0,3,.node 2591817728 15 56 4 14 627 [12,1,1] [(16,0,1,.full),
  (31,0,0,.full),
  (18,0,1,.full)])])]),
  (10,0,8,.node 10124288 15 31 5 44 1004 [21,4,3] [])]),
  (19,0,0,.node z70 5 31 5 334 1005 [6,7,3,2,9] [(7,0,6,.full),
  (1,0,128,.full),
  (2,0,10,.full),
  (5,0,32,row26 z6 1006 [(10,0,8,.full),
  (11,0,6,.full),
  (5,0,18,row3 310339424 1003 [(5,0,16,.full),
  (1,0,9,.full),
  (3,0,32,.full),
  (15,0,3,row8 2591817728 627 [(16,0,1,.full),
  (31,0,0,.full),
  (18,0,1,row10 z103 1007 [(15,0,4,row10 z103 0 [])])]),
  (5,0,9,row26 647954432 1008 [(16,0,2,row77 647954432 1009 [])])]),
  (5,0,64,.node 310339424 5 31 4 54 1010 [2,3,4,3] [(1,0,33,.full),
  (3,0,64,.full),
  (3,0,34,.full),
  (15,0,5,.node 647954432 5 31 5 4 1011 [13] [(10,0,3,row4 z1 85 [(31,0,0,.full)]),
  (2,0,6,row4 z1 1012 [(31,0,0,.node 23082543104 5 59 2 10 1013 [1,1] [(11,0,3,.node 23082543104 5 59 1 2 12 [1] [])])]),
  (16,0,2,row4 z1 1014 [(31,0,0,row4 z1 1014 [])])]),
  (5,0,33,.node 435344384 15 31 4 28 1015 [2,7,5] [(10,0,5,.node 435344384 15 31 4 2 85 [13] [])])]),
  (1,0,33,.node z6 5 31 3 14 1016 [1,1,2] [(3,0,32,.full)]),
  (3,0,128,.node z6 5 31 10 22 1017 [357,365,57] [])]),
  (10,0,8,.node z34 5 31 10 170 1018 [277,101,91,379] [(11,0,6,.node 19396214 5 31 2 136 1019 [1,2] [(5,0,16,row3 z102 1019 [(1,0,9,row0 z7 11 [(1,0,8,.full),
  (9,0,2,.full)]),
  (1,0,32,row1 z7 197 [(9,0,4,.full)])]),
  (1,0,9,row2 z102 11 [(1,0,16,row0 z7 0 [(9,0,2,.node z7 15 31 3 72 1020 [1,5] [])])])]),
  (5,0,10,.node z5 5 31 5 14 11 [14,5,5] [(5,0,16,.node 19396214 5 31 3 12 11 [3,2] [(1,0,9,row33 z82 11 [(1,0,3,row4 z1 0 [(31,0,0,row4 z1 0 [])])])])])]),
  (11,0,6,.node z5 5 31 4 146 0 [5,2,5] [(5,0,32,.node z5 15 31 5 82 0 [13,4,12] [])])]),
  (7,0,6,row59 z4 0 [(5,0,8,.node z4 5 31 3 102 0 [1,3,1,1] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5885 : Good 22 s5885 :=
  sound (known := []) (table := divisorTable) (t := t5885) (by decide +kernel) none_proven

private def s5884 : State := (131071,0,151115727451828646838272,{37,43,127,8191,9887,11743,131071})
private def t5884 : Trace :=
  .node z0 5 31 4 148 0 [6,5,1] [(5,0,8,.boundary),
  (1,0,7,row24 z0 0 [(19,0,0,row41 z3 0 [(7,0,1,.node z8 15 31 4 42 0 [5,8,2] [(1,0,16,.full),
  (1,0,32,row83 10124288 0 [(5,0,4,.full),
  (10,0,1,.node 10124288 15 31 7 20 11 [23,93] [])])]),
  (1,0,32,.node z3 15 31 4 20 0 [5,9] [])])]),
  (19,0,0,.node z58 15 31 11 436 0 [286,839,87,147,601] [(7,0,6,.node z9 5 31 3 104 0 [1,1,4] [(7,0,2,.node z3 5 31 4 148 0 [2,3,7] [(1,0,16,.node z8 5 31 5 52 0 [8,13,3] [(1,0,32,.node z4 15 31 6 52 1021 [40,5,14] [(5,0,8,.node z69 5 31 3 128 1022 [5] [(10,0,2,.full),
  (5,0,8,row26 z6 1023 [(3,0,32,.full)])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5884 : Good 23 s5884 :=
  sound (known := [(22,s5885)]) (table := divisorTable) (t := t5884) (by decide +kernel) (add_proven n5885 none_proven)

private def s5980 : State := (37591,0,576460752303423488,{43,367,9887,16381,37591})
private def t5980 : Trace :=
  row11 z2 0 [(1,0,16,.full),
  (17,0,0,.node z0 5 31 2 98 0 [1,1,1] [(5,0,3,row58 z0 0 [(19,0,0,.full)]),
  (19,0,0,.node z19 5 31 3 232 0 [1,2,2,1] [(1,0,64,.node z4 5 31 6 56 157 [17,5,27] [(2,0,5,.node 27591794 15 31 4 28 157 [10,1,4] [(5,0,8,.full),
  (7,0,4,.full),
  (1,0,5,row2 z11 0 [(11,0,1,row0 z7 0 [(9,0,1,row1 z12 0 [(3,0,16,row26 z12 685 [])])])])]),
  (7,0,3,row61 10124288 789 [(5,0,8,.full),
  (7,0,4,.full),
  (10,0,1,row3 z11 1024 [(11,0,1,row56 z11 738 [])])]),
  (5,0,32,.node z27 5 31 4 156 157 [1,7,2,2] [(7,0,16,row76 10124288 157 [(10,0,4,.node 32319488 5 31 4 40 1025 [7,5] [(11,0,3,.node 32319488 15 31 7 10 731 [67,51] [])])])])]),
  (2,0,5,.node 1700564 5 31 4 56 0 [5,5,2] []),
  (7,0,3,.node z19 5 31 4 58 25 [3,4,5,2] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n5980 : Good 23 s5980 :=
  sound (known := []) (table := divisorTable) (t := t5980) (by decide +kernel) none_proven

private def s6046 : State := (262111,0,37778931862957161709568,{37,127,11743,13183,33023,262111})
private def t6046 : Trace :=
  row6 z0 0 [(1,0,32,row63 z0 0 [(19,0,0,.node z50 5 31 2 144 1026 [2,1] [(1,0,64,row1 13393928 1026 [(6,0,16,.full),
  (1,0,10,.full),
  (3,0,9,.full),
  (3,0,10,.node 428605664 15 31 3 34 197 [5,2] [(3,0,17,row4 z1 0 [(5,0,8,.full),
  (31,0,0,row4 z1 0 [])]),
  (5,0,32,.node 889837568 15 31 2 32 1027 [3] [(5,0,9,row22 z1 0 [(11,0,4,row91 4965421304 0 [(31,0,0,.full),
  (3,0,8,row96 4965421304 0 [])]),
  (31,0,0,row91 4965421304 0 [(3,0,16,row96 4965421304 0 [])])]),
  (11,0,3,row4 z1 352 [(11,0,4,row4 z1 0 [(31,0,0,row4 z1 0 [])]),
  (31,0,0,row4 z1 0 [])])])])]),
  (6,0,16,.node 3902168 5 31 2 196 0 [1,1,1] [(1,0,10,.node 3348482 5 31 3 48 197 [3,3] []),
  (3,0,9,row54 7804334 540 [(1,0,32,.node 7804334 40 31 6 112 540 [31,29,1] [])])])])]),
  (19,0,0,.node z0 40 31 7 178 540 [3,19,47,56] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6046 : Good 22 s6046 :=
  sound (known := []) (table := divisorTable) (t := t6046) (by decide +kernel) none_proven

private def s6009 : State := (33023,0,1180591620717411303424,{37,127,8191,11743,13183,33023})
private def t6009 : Trace :=
  .node z13 40 19 8 104 0 [132,31,79] [(3,0,3,.full),
  (17,0,0,.node z50 5 31 4 160 1026 [7,5] [(5,0,4,.full),
  (19,0,0,.full),
  (7,0,4,.node 13393928 15 31 6 78 1028 [20,19,3,17] [(1,0,64,.full),
  (6,0,16,.full),
  (1,0,10,.full),
  (3,0,9,.full),
  (5,0,32,.full),
  (3,0,10,row1 428605664 197 [(9,0,8,.full),
  (1,0,17,.full),
  (5,0,32,row0 889837568 1027 [(11,0,3,.node 889837568 15 31 1 8 352 [1] [])])])]),
  (6,0,32,.node 3902168 5 31 7 196 540 [16,69,18] [(1,0,18,row63 z4 197 [(5,0,8,row1 67631072 1029 [(3,0,8,.full),
  (3,0,32,.full),
  (5,0,8,.node 155170304 5 31 7 82 1030 [29,24,47] [(9,0,3,row29 z1 0 [(3,0,8,row29 z1 954 [(9,0,2,.full),
  (31,0,0,.full)]),
  (9,0,2,.node z1 5 56 2 8 0 [3] [(31,0,0,.node z1 15 56 4 24 0 [13,1] [])]),
  (31,0,0,.node z1 5 56 3 16 0 [5] [])])])])]),
  (3,0,17,row74 7804334 540 [(5,0,8,row54 z6 902 [(1,0,16,.full),
  (3,0,8,.node 124869344 5 31 3 18 1031 [3,2] [(3,0,16,.full),
  (5,0,8,.full)]),
  (3,0,32,.node z6 40 31 11 114 1032 [97,1183,656,79] [])]),
  (1,0,32,.node 7804334 5 31 4 50 540 [3,2,8] [])])])]),
  (5,0,4,.boundary)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6009 : Good 23 s6009 :=
  sound (known := [(22,s6046)]) (table := divisorTable) (t := t6009) (by decide +kernel) (add_proven n6046 none_proven)

private def s6158 : State := (2096893,1,1298074214633706907132624082305024,{43,11743,13183,37591,131071,1048573,2096893})
private def t6158 : Trace :=
  .node z27 5 31 4 35 1033 [7,3,1] [(1,1,5,row3 z27 0 [(5,0,4,.full),
  (7,0,2,.full)]),
  (5,0,16,.node 14434944 5 31 4 130 1034 [7,4] [(3,0,5,.full),
  (7,0,8,.full),
  (1,1,16,.node z6 5 31 4 154 0 [2,3,4,3] [(5,0,3,.full),
  (3,0,32,.full)]),
  (2,1,5,row73 z6 0 [(3,0,16,row71 z94 0 [(4,0,16,.full),
  (13,0,2,row2 z17 47 [(5,0,16,.node z17 15 31 3 36 1035 [5,1] [])])])]),
  (16,1,1,.node z6 5 31 3 136 0 [1,5] [(3,0,32,row16 33816572 0 [(2,0,32,.node 309615938 5 31 3 80 1036 [2,3] [(13,0,4,.node z17 15 31 3 136 1037 [5,1] [(1,0,3,.full),
  (5,0,16,.node z25 40 31 3 66 1038 [1,3] [(11,0,4,row4 z1 1039 [(31,0,0,row22 z1 1039 [])])])]),
  (1,0,3,row104 z17 1040 [(5,0,8,row23 z25 1040 [(11,0,2,row4 z1 1041 [(31,0,0,row4 z1 1041 [])])])])])])]),
  (1,1,32,row9 z34 0 [(5,0,3,row2 z6 0 [(3,0,8,.node z6 40 31 6 76 1042 [41,6,13] [])])]),
  (7,1,8,.node z34 5 31 2 192 332 [2,1] [(5,0,3,row6 z6 332 [(3,0,8,.node z6 5 31 3 80 332 [4,1] [])])])]),
  (3,0,5,.node z65 5 31 7 9 1043 [82,13] [(7,0,2,.full),
  (1,1,8,row59 z7 0 [(9,0,4,.node z7 5 31 2 100 0 [1,1,1] [])])]),
  (7,0,8,.node 12581358 5 31 3 19 1044 [2,3,1] [(1,1,16,.node z34 5 31 3 144 1045 [4,1] [(5,0,3,.full)]),
  (2,1,5,.node 6802428 15 31 3 68 731 [4,3] []),
  (16,1,1,.node 8454144 5 31 6 136 731 [15,30] []),
  (1,1,32,.node 12581358 5 31 4 18 731 [9,3] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6158 : Good 18 s6158 :=
  sound (known := []) (table := divisorTable) (t := t6158) (by decide +kernel) none_proven

private def s6098 : State := (524287,1,2535301200456458802993406410752,{43,8191,11743,13183,37591,131071,524287})
private def t6098 : Trace :=
  .node z9 5 31 4 226 1046 [2,2,2,7] [(12,1,1,.node z3 15 31 4 240 0 [6,6,2,1] [(7,0,1,.full),
  (1,0,32,.full)]),
  (4,1,4,.node z4 5 31 4 82 0 [5,5,2] [(7,0,2,.node z5 15 31 4 90 662 [1,1,5,8] [(1,0,16,.full),
  (1,0,64,.full),
  (5,0,8,.full),
  (3,0,3,.full),
  (7,0,4,.full),
  (5,0,16,.node z7 5 31 3 10 662 [2,3] [(6,0,16,.full),
  (9,0,8,row0 z12 1047 [(9,0,3,row91 z63 1048 [(13,0,1,.full),
  (3,0,16,.full),
  (31,0,0,.full),
  (13,0,4,row91 z63 1049 [])]),
  (13,0,4,.node z1 5 56 3 144 1050 [4,1] [(3,0,32,.full),
  (31,0,0,.full)]),
  (3,0,64,.node z12 40 31 3 34 1051 [1,5] [])])])]),
  (1,0,32,row140 36074432 0 [(5,0,16,.full),
  (3,0,5,.full),
  (7,0,8,.full),
  (6,0,32,row63 45083264 718 [(7,0,3,.node 45083264 15 31 7 28 1052 [21,95,3] [])])]),
  (5,0,16,.node z89 5 31 3 176 0 [3,1,1] [(3,0,5,.node z89 5 31 4 60 0 [8,3,1,2] [])])]),
  (18,1,0,.node z3 5 31 4 226 0 [4,4,4,1] [(7,0,2,.node z89 5 31 5 82 0 [3,16,5] [(1,0,32,.full),
  (1,0,128,row6 z5 0 [(5,0,16,.full),
  (3,0,5,.full),
  (7,0,8,.full),
  (5,0,3,.node z5 5 31 7 12 0 [16,73] [(5,0,8,.full)]),
  (5,0,32,.node z5 5 31 5 58 718 [2,2,4,17] [])]),
  (5,0,16,.node z27 5 31 2 290 0 [1,1,1] [(3,0,5,row9 z5 0 [(7,0,2,.full),
  (5,0,4,.node z5 15 31 3 36 0 [1,6] [])]),
  (7,0,8,.node z34 15 31 8 154 1053 [5,5,152,78] [(5,0,3,row34 z5 731 [(5,0,2,row0 z6 731 [(3,0,8,.full)])])])]),
  (3,0,5,row52 z27 0 [(7,0,2,.node z27 15 31 4 12 731 [3,11] [])])]),
  (1,0,64,.node z89 5 31 3 34 0 [1,4] [(5,0,32,.node z27 5 31 2 258 0 [1,1] [(3,0,9,row9 z27 0 [(7,0,4,.full)]),
  (7,0,16,.node z34 5 31 3 130 731 [2,3] [(5,0,5,row34 z34 731 [])])]),
  (3,0,9,.node z89 15 31 4 24 0 [13,1] [])])]),
  (7,0,2,.node z8 5 31 4 51 197 [3,3,3,3] [(1,0,32,.node z4 40 31 7 51 1054 [31,52,39,3] [(1,0,32,.boundary),
  (1,1,5,row2 z4 0 [(5,0,4,.node z4 15 31 7 68 0 [103,15] [])]),
  (5,0,16,.node z89 15 31 6 147 1055 [21,7,27,4] [(3,0,5,row128 z27 0 [(7,0,2,row130 z65 0 [(1,1,2,.node z64 15 31 5 8 731 [27] []),
  (1,1,4,.node z65 15 31 10 72 731 [845,68] [])])])])]),
  (1,0,64,.node z8 15 31 17 115 0 [30172,33491,26301,28161,7376] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6098 : Good 21 s6098 :=
  sound (known := [(18,s6158)]) (table := divisorTable) (t := t6098) (by decide +kernel) (add_proven n6158 none_proven)

private def s6379 : State := (393143,0,1208925819614629174706176,{43,103,11743,75181,131071,393143})
private def t6379 : Trace :=
  row136 z57 331 [(19,0,0,row136 z21 878 [(7,0,3,row0 290258432 1056 [(1,0,16,.full),
  (5,0,2,.full),
  (5,0,4,.full),
  (7,0,2,.full),
  (5,0,16,.full),
  (9,0,4,.full),
  (9,0,32,row4 z1 0 [(31,0,0,row4 z1 132 [])])]),
  (1,0,64,row63 2419058 878 [(5,0,8,row26 z23 878 [(1,0,6,.full),
  (5,0,8,.node z34 5 31 2 132 878 [1,1] [(1,0,32,.full),
  (5,0,5,.node z34 5 31 4 34 1057 [5,7] [])]),
  (1,0,64,.node z48 5 31 3 22 878 [3,2,1] [(1,0,64,.node z34 5 31 5 148 1058 [10,8,7] [(5,0,5,.node z7 15 31 4 50 1059 [2,1,12] [(19,0,1,.node 76985288 5 31 3 24 0 [1,3] [(9,0,1,.full),
  (3,0,8,.full)]),
  (9,0,2,.node 76985288 5 31 4 82 0 [3,3,5] [(3,0,8,.full)])])])])]),
  (1,0,6,row2 z4 878 [(5,0,4,row9 z79 878 [(7,0,2,row0 z6 1060 [(3,0,16,row1 z6 0 [])])])])]),
  (5,0,8,.node z21 40 31 9 220 878 [172,26,111,30,166] [])]),
  (7,0,3,.node z57 5 31 4 12 1061 [9,3] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6379 : Good 20 s6379 :=
  sound (known := []) (table := divisorTable) (t := t6379) (by decide +kernel) none_proven

private def s6412 : State := (1048573,0,649037107316853453566312041152512,{103,11743,16381,75181,131071,528383,1048573})
private def t6412 : Trace :=
  row140 z21 0 [(5,0,8,.node 2419058 5 31 6 152 0 [4,19,28] [(1,0,3,.node z4 5 31 9 42 0 [42,30,357] [(5,0,2,.node z23 5 31 2 70 0 [1,1,1] [(1,0,8,.node z48 5 31 4 38 0 [5,4,4] [(1,0,32,row68 z6 657 [(11,0,1,row6 33816512 0 [(3,0,8,.node 33816512 15 31 5 92 229 [1,2,25,2] [(6,0,1,.full)]),
  (6,0,1,.node 33816512 15 31 5 86 0 [1,2,24,3] [])]),
  (3,0,16,row6 33816512 0 [(6,0,2,.node 33816512 15 31 7 124 0 [4,6,96,7,11] [])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6412 : Good 18 s6412 :=
  sound (known := []) (table := divisorTable) (t := t6412) (by decide +kernel) none_proven

private def s6427 : State := (2405791,0,5192296858534827628530496329220096,{16381,131071,524287,563663,566911,2405791})
private def t6427 : Trace :=
  row58 z23 763 [(5,0,2,.node z11 5 31 3 72 763 [3,3] [(1,0,16,.full),
  (5,0,2,.node z6 5 31 3 12 0 [5,1] [(11,0,1,row2 36074432 0 [(3,0,8,row25 z1 0 [(6,0,1,.full),
  (9,0,2,.full),
  (5,0,32,row25 z1 0 [(9,0,4,.full),
  (31,0,0,.node z112 5 59 0 0 922 [] [(13,0,4,.node z112 5 59 0 0 1062 [] [])])]),
  (9,0,4,row4 z1 1063 [(31,0,0,row4 z1 1063 [])]),
  (31,0,0,row25 z1 0 [])]),
  (6,0,1,row104 290258432 1052 [(9,0,1,.node z112 5 59 2 68 1064 [1,1] [(9,0,1,.full),
  (31,0,0,.full),
  (13,0,1,.node z112 5 59 2 34 1065 [1,2] [])])])]),
  (3,0,16,row3 36074432 0 [(6,0,2,row3 z17 1052 [(9,0,2,.node z112 5 59 1 64 1064 [1] [(5,0,8,.full),
  (9,0,2,.full),
  (31,0,0,.full),
  (13,0,2,.node z112 5 59 1 32 1065 [1] [])]),
  (5,0,16,.node z17 15 31 4 8 1052 [13] [])])])]),
  (11,0,1,.node z11 15 31 5 44 0 [13,2,15] [])]),
  (1,0,32,.node z5 5 31 3 86 0 [3,1,2,1] [(1,0,32,.node 36074432 15 31 6 100 657 [27,7,26] [(5,0,4,.full),
  (11,0,1,row54 76985288 0 [(6,0,4,.full),
  (9,0,1,row0 z101 0 [(3,0,8,.full),
  (9,0,4,.full),
  (3,0,32,row4 z1 0 [(7,0,8,row10 3625649305170 1066 [(31,0,0,.full)]),
  (31,0,0,row29 z1 1067 [])]),
  (7,0,8,row23 z101 0 [])]),
  (3,0,16,row0 290258432 131 [(9,0,8,row4 z1 131 [(31,0,0,row36 z1 131 [])])])]),
  (6,0,8,row43 76985288 1052 [(9,0,2,row5 z12 1052 [(3,0,8,.full),
  (9,0,4,row4 z1 1052 [(3,0,16,.full),
  (7,0,4,row22 z1 0 [(31,0,0,.node 37153079168 5 60 1 8 1068 [1] [(7,0,16,.node 37153079168 5 60 1 8 1069 [1] [])])]),
  (31,0,0,row4 z1 0 [])]),
  (3,0,32,row0 z101 1052 [(7,0,8,row0 z101 0 [])])]),
  (3,0,16,row0 290258432 1070 [(9,0,8,.node 290258432 5 31 2 2 1070 [1] [])])])]),
  (5,0,4,.node z11 5 31 4 44 0 [4,7,2] [(11,0,1,.node 36074432 5 31 3 26 0 [3,1,2] [(6,0,2,row40 z7 0 [(9,0,1,.node z7 15 31 5 70 1052 [9,16,5] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6427 : Good 17 s6427 :=
  sound (known := []) (table := divisorTable) (t := t6427) (by decide +kernel) none_proven

private def s6302 : State := (37591,1,576460752303423488,{43,103,11743,16381,37591})
private def t6302 : Trace :=
  .node z2 5 19 3 5 914 [1,3] [(7,1,2,row5 z0 654 [(1,0,8,.full),
  (17,0,0,.full),
  (19,0,0,.full)]),
  (2,1,3,.node 212588 15 19 4 24 0 [2,11] [(1,0,4,.full),
  (17,0,0,row44 z4 335 [(2,0,8,.full),
  (19,0,0,.full),
  (4,0,8,.full),
  (5,0,16,.node z4 5 31 5 44 0 [4,20,3] [])]),
  (2,0,8,row3 z0 0 [(19,0,0,row3 z3 0 [(1,0,16,row44 z3 0 [])])])]),
  (9,1,1,.node z2 40 19 11 18 988 [1883,83] [(1,0,8,.full),
  (17,0,0,row76 z0 988 [(11,0,1,.full),
  (19,0,0,row76 z3 988 [(1,0,64,.node z3 5 31 5 82 988 [11,7,7] [])])])]),
  (1,1,4,.node z29 5 19 2 34 332 [1,1] [(1,0,8,.full),
  (17,0,0,.node z0 5 31 4 98 332 [7,4,1] [(11,0,2,row44 z4 358 [(19,0,0,.full),
  (4,0,8,.full),
  (5,0,16,row59 z27 358 [(7,0,4,.node z11 5 31 3 42 731 [1,2,3] [(11,0,2,.node z11 5 31 3 22 731 [1,2,3] [])])])]),
  (19,0,0,.node z57 15 31 5 240 0 [3,12,3,12] [(7,0,3,row41 1127312 1071 [(1,0,16,row56 z4 1071 [(4,0,4,.full),
  (5,0,8,.node z4 5 31 7 70 1071 [15,79,12] [])]),
  (4,0,4,.node z4 5 31 3 86 763 [1,3,1,2] [(5,0,4,.node z27 5 31 3 106 763 [1,2,3,1] [(7,0,2,row69 9018488 0 [(3,0,8,.node 9018488 5 31 8 22 655 [65,97,50] [])])])])])])]),
  (11,0,2,.node z29 15 19 2 24 0 [1,2] [])]),
  (1,0,16,.node z29 5 19 4 35 914 [5,3,2] [(8,1,2,row43 z21 0 [(17,0,0,.full),
  (19,0,0,.full),
  (5,0,8,row62 z23 0 [(1,0,16,.node z23 5 31 5 58 0 [3,3,14,10] [])])]),
  (17,0,0,.node z0 5 31 8 99 1000 [85,84,37,13] [(11,0,2,.node z21 5 31 2 49 648 [1,1,1] [(3,1,4,.full),
  (19,0,0,.full),
  (12,1,1,.full),
  (4,1,2,.full),
  (18,1,0,.node z79 5 31 5 42 0 [11,9,3] [(5,0,8,.full),
  (5,0,16,.full),
  (7,0,8,.node z34 15 31 6 26 650 [11,34,13] [(5,0,3,row2 z11 650 [(11,0,1,row0 z7 0 [(9,0,1,.full)])])])]),
  (1,1,32,.node z21 5 31 7 58 227 [8,11,36,58] [(5,0,8,row58 z23 227 [(5,0,8,row0 z6 227 [(1,0,16,.full),
  (5,0,3,.full),
  (11,0,4,row3 1231764992 1072 [(3,0,16,.full),
  (9,0,8,row3 1231764992 1072 [])]),
  (3,0,32,.node z17 5 31 4 58 0 [2,2,5,4] [(5,0,32,.node z17 15 31 9 58 0 [30,107,191,159] [])])]),
  (1,0,32,row120 z11 227 [(1,0,32,.full),
  (5,0,3,.node 153970592 15 31 6 10 0 [11,44] [(11,0,1,.full),
  (9,0,2,.full),
  (5,0,8,.full)]),
  (11,0,4,.node z11 15 31 5 56 718 [19,2,9] [])])])]),
  (5,0,8,.node z21 40 31 10 91 916 [175,69,50,287,429] [])]),
  (3,1,8,.boundary),
  (19,0,0,.node z18 5 31 4 228 0 [2,4,2,5] [(12,1,1,row110 z3 0 [(1,0,32,.boundary)]),
  (4,1,4,row54 z3 0 [(7,0,3,.node z21 5 31 5 30 763 [3,8,13,4] [(1,0,8,.full),
  (5,0,2,.boundary)]),
  (1,0,32,.node z3 15 31 5 120 0 [2,19,7,1] [])]),
  (7,0,3,.node z3 5 31 3 25 763 [1,3,1] [(18,1,0,row106 z21 763 [(1,0,16,.node z4 15 31 4 28 763 [3,10,1] [(5,0,4,.full),
  (5,0,8,.node z11 5 31 2 144 763 [1,2] [(7,0,4,.full),
  (11,0,2,.node z11 15 31 5 72 0 [3,25] [])])]),
  (5,0,4,.node z4 5 31 4 148 763 [1,2,9] [(5,0,4,.node z23 5 31 2 140 763 [1,1,1] [(1,0,32,.node z23 15 31 6 204 0 [9,13,7,29] [])])])]),
  (1,0,16,.node z3 15 31 7 29 763 [15,5,75,25] [])]),
  (18,1,0,.node z18 40 31 11 252 0 [317,42,36,603,202,825] [])])]),
  (11,0,2,.node 393144 15 19 6 17 0 [37,15] [(3,1,4,.node 393144 40 19 4 8 878 [13] [])])]),
  (8,1,2,row7 z2 0 [(17,0,0,.node z2 15 19 4 112 0 [4,3,4] [])]),
  (17,0,0,.node z2 5 19 4 5 1000 [3,7] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6302 : Good 23 s6302 :=
  sound (known := [(20,s6379),(18,s6412),(17,s6427)]) (table := divisorTable) (t := t6302) (by decide +kernel) (add_proven n6379 (add_proven n6412 (add_proven n6427 none_proven)))

private def s6005 : State := (11743,1,36028797018963968,{37,43,103,127,8191,11743})
private def t6005 : Trace :=
  .node 37592 5 17 3 41 0 [3,1,1] [(7,0,4,.node 76368 15 17 5 21 426 [12,4,11] [(7,1,1,.full),
  (1,0,8,.full),
  (8,1,2,.boundary),
  (3,0,5,.node z13 15 19 4 37 240 [9,4,1] [(9,1,1,.full),
  (1,1,4,.full),
  (1,0,16,.full),
  (17,0,0,.node 563664 5 31 7 101 1073 [43,47,8,9] [(3,1,2,.full),
  (5,0,2,.node z4 5 31 3 18 1074 [3,3] [(3,1,4,.full),
  (1,0,32,.full),
  (19,0,0,.full),
  (12,1,1,.full),
  (4,1,2,.full),
  (18,1,0,.full),
  (1,1,5,.node 3401214 40 31 10 44 0 [481,515,11] []),
  (5,0,16,.node z89 5 31 4 83 1055 [3,2,7,1] [(3,0,5,.node z89 5 31 5 20 519 [21,3] [])])]),
  (3,1,8,row43 z9 0 [(19,0,0,.full),
  (7,0,2,row65 z4 0 [(1,0,32,row5 z34 936 [(5,0,8,.full),
  (7,0,4,.full),
  (5,0,3,row56 z34 938 [])]),
  (5,0,8,row18 z27 0 [(7,0,4,.node z27 40 31 6 34 1075 [40,21] [])])])]),
  (19,0,0,.boundary),
  (12,1,1,.node 528384 15 31 4 50 0 [11,2,2] []),
  (4,1,4,.node 563664 5 31 9 54 0 [40,309,51,54] [])]),
  (3,1,2,.node 196584 15 19 2 50 0 [1,1,1] []),
  (5,0,2,.node z16 15 19 6 19 90 [43,5,6] [(3,1,4,row0 z0 0 [(1,0,8,row3 z0 0 [(19,0,0,row3 z3 0 [(1,0,32,.node z3 5 31 5 10 0 [4,19] [])])]),
  (19,0,0,row66 z0 0 [])]),
  (1,0,16,row17 z0 0 [(19,0,0,.node z0 5 31 6 81 0 [30,4,17] [])])])]),
  (3,1,3,.node z2 15 19 5 4 1076 [27] [(17,0,0,row68 z0 1076 [(5,0,2,.node z0 5 31 4 34 1076 [5,5] [(1,0,32,.full),
  (19,0,0,.full)]),
  (19,0,0,.node z9 5 31 3 194 1076 [1,1,3] [(7,0,2,.node z3 5 31 3 162 87 [1,2,3] [(1,0,32,row20 z8 87 [(1,0,32,.node z8 15 31 3 34 87 [4,3] [])])])])])]),
  (7,1,4,row31 z2 0 [(17,0,0,.node z13 5 19 3 8 0 [3] [(5,0,4,.node z16 15 19 4 114 0 [2,3,4,3] [(1,0,64,row60 z0 0 [(19,0,0,.node z0 5 31 6 370 0 [5,5,9,7,26] [])])])])]),
  (9,1,2,row31 z2 0 [(17,0,0,.node z2 5 19 6 8 987 [37] [])]),
  (1,1,16,row67 z2 0 [(17,0,0,.node z2 15 19 6 214 0 [5,12,34,7,2] [])]),
  (4,1,3,row37 z2 157 [(17,0,0,row37 z2 157 [])])]),
  (7,1,1,.node 56828 5 17 5 20 332 [9,9] [(1,0,8,.full),
  (1,0,6,row102 z0 0 [(1,0,16,.full),
  (2,0,8,.full),
  (17,0,0,.full),
  (5,0,2,.node z0 15 31 6 26 0 [2,56,3] [(1,0,16,row15 3636992 120 [(19,0,0,.full),
  (6,0,4,.full),
  (8,0,4,.node 8999384 15 31 6 10 718 [26,33] [(3,0,5,row0 8999384 718 [])])]),
  (19,0,0,row76 3636992 120 [(6,0,4,.full),
  (1,0,32,.full),
  (8,0,4,.node z68 5 31 6 34 718 [23,27] [(3,0,5,row0 z5 718 [(5,0,4,row0 z5 1077 [])]),
  (9,0,4,.node z34 5 31 8 18 718 [19,180] [(5,0,3,row0 z5 718 [(5,0,2,.full)])])])])]),
  (19,0,0,.node 909248 5 31 5 84 0 [13,3,9] [(6,0,8,.node 909248 15 31 7 52 0 [68,4,49] [])])]),
  (2,0,32,.node z2 5 19 4 20 332 [5,5] [(17,0,0,.node z29 5 19 3 18 332 [1,4] [(11,0,2,.node z29 40 19 9 74 87 [126,349,17] [])])])]),
  (1,0,16,.node 48768 15 17 5 15 332 [17,2,2,8] [(1,0,12,.node z2 5 19 1 1 240 [1] [(8,1,2,.full),
  (3,1,3,.full),
  (1,0,16,.full),
  (9,1,2,row3 z68 988 [(17,0,0,.full),
  (19,0,0,.full),
  (9,0,8,row3 z68 0 [])]),
  (1,1,4,row5 1127312 358 [(17,0,0,.full),
  (19,0,0,.full),
  (4,0,16,.node 8999384 5 31 3 56 0 [1,2,4] [(3,0,10,.node 8999384 5 31 4 12 0 [3,10] [])])]),
  (4,1,3,row0 z0 157 [(17,0,0,.full),
  (19,0,0,row142 z3 0 [(1,0,16,.full)])]),
  (17,0,0,row17 z0 10 [(6,1,3,row5 z0 0 [(19,0,0,row70 z0 0 [])]),
  (2,1,16,row6 z0 0 [(19,0,0,.node z0 5 31 3 160 0 [1,4] [])]),
  (3,1,8,row6 z0 0 [(19,0,0,row100 z0 331 [])]),
  (19,0,0,.node z0 5 31 3 193 0 [3,1,2] [])])]),
  (1,1,6,row7 z2 0 [(3,0,3,.full),
  (2,0,16,.node z2 15 19 1 32 30 [1] [(17,0,0,.full)]),
  (17,0,0,row7 z2 0 [])]),
  (8,1,2,row37 z2 0 [(3,0,5,.full),
  (5,0,3,row67 z2 335 [(17,0,0,.node z2 15 19 2 80 335 [2,1] [])]),
  (17,0,0,.node z2 15 19 3 196 0 [5,1,1] [])]),
  (3,0,9,.boundary),
  (3,1,3,.node 38184 40 17 7 2 1076 [113] []),
  (7,1,4,.node 39552 15 17 2 6 654 [1,1] []),
  (7,1,8,.node 48768 15 17 4 10 332 [5,8] [])]),
  (1,0,12,.node z49 5 17 3 9 0 [3,1] [(8,1,2,row28 z49 0 [(1,0,8,row37 z2 358 [(17,0,0,row37 z2 0 [])])]),
  (3,1,3,row13 z49 0 [(1,0,4,.node z49 15 17 3 18 1078 [5,1] [])]),
  (1,0,16,.node z49 5 17 4 9 358 [7,3] [])]),
  (1,1,6,.node 37592 5 17 2 40 0 [1,1] [(3,0,3,.node 75182 5 17 2 10 0 [1,2] [(1,0,8,row13 106292 0 [(2,0,4,row11 z2 30 [(17,0,0,row11 z2 30 [])])])])]),
  (8,1,2,.node 37592 5 17 2 20 0 [1,1] [(3,0,5,.node 75182 5 17 2 6 0 [1,1] [(1,0,16,.node 75182 5 17 3 6 0 [2,3] [])])]),
  (3,0,9,.node 39552 5 17 5 45 332 [7,3,3,13] [(7,1,2,.node 39552 15 17 4 20 654 [3,11] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6005 : Good 25 s6005 :=
  sound (known := [(23,s6009),(21,s6098),(23,s6302)]) (table := divisorTable) (t := t6005) (by decide +kernel) (add_proven n6009 (add_proven n6098 (add_proven n6302 none_proven)))

private def s6539 : State := (66047,0,1180591620717411303424,{367,13183,16381,37591,66047})
private def t6539 : Trace :=
  row7 z2 0 [(1,0,8,.node z2 15 19 1 32 988 [1] [(17,0,0,row27 z79 988 [(19,0,0,.full),
  (5,0,16,.full),
  (5,0,32,.node 9676322 5 31 4 72 1079 [7,5] [(7,0,16,row1 z6 1080 [(1,0,3,.full),
  (11,0,4,row1 154821152 1081 [(3,0,8,.full),
  (5,0,3,row8 z1 0 [(31,0,0,row8 z1 0 [])])]),
  (3,0,16,row18 154821152 1082 [(5,0,3,.node z17 15 31 2 36 0 [2,1] [(5,0,8,row14 z1 0 [(31,0,0,.node z1 5 56 2 20 0 [2,1] [])])])])]),
  (1,0,3,row0 z6 1081 [(11,0,1,row0 z6 1081 [(3,0,4,.full)]),
  (3,0,8,.node z6 15 31 3 52 1081 [1,2,4] [])])]),
  (7,0,16,.node z79 5 31 4 42 1083 [7,4,2] [])])]),
  (17,0,0,row7 z2 987 [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6539 : Good 22 s6539 :=
  sound (known := []) (table := divisorTable) (t := t6539) (by decide +kernel) none_proven

private def s6599 : State := (4194271,0,162259276829213363391578010288128,{43,367,16381,52321,524287,909247,4194271})
private def t6599 : Trace :=
  .node z95 15 31 7 186 157 [15,22,34,33,17] [(7,0,8,.node z5 5 31 6 74 157 [13,21,17] [(5,0,8,row81 z11 0 [(11,0,3,row126 z11 0 [(11,0,1,row16 z6 0 [(3,0,2,row115 z107 0 [(5,0,2,row6 465534464 0 [(9,0,1,row0 z17 0 [(5,0,8,row134 z17 0 [])])])])])]),
  (11,0,4,.node z11 5 31 3 48 0 [5,1] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6599 : Good 18 s6599 :=
  sound (known := []) (table := divisorTable) (t := t6599) (by decide +kernel) none_proven

private def s6576 : State := (524287,0,79228162514264337593543950336,{43,367,14207,16381,52321,131071,524287})
private def t6576 : Trace :=
  .node z19 5 31 2 104 0 [1,1,1] [(6,0,4,.node z4 5 31 3 88 157 [1,3,2] [(1,0,32,.full),
  (5,0,8,.full),
  (7,0,3,row3 z11 789 [(5,0,4,.full),
  (7,0,2,.full),
  (5,0,8,.full),
  (9,0,2,row5 z7 1084 [(11,0,1,.full),
  (9,0,2,row80 16547569664 1085 [(9,0,4,.full),
  (3,0,32,.full),
  (31,0,0,.full),
  (7,0,16,.full),
  (9,0,16,.node 66178158854 5 60 4 42 1086 [5,3,3] [(13,0,8,.full),
  (1,0,32,.full),
  (1,0,9,.full)]),
  (13,0,8,row80 16547569664 1087 [])])]),
  (11,0,1,row5 z7 738 [(9,0,2,row9 465534464 81 [(9,0,4,row34 465534464 81 [])])])]),
  (5,0,16,.boundary)]),
  (1,0,64,.node 3636992 5 31 6 112 157 [5,18,28] [(5,0,16,.node 32319488 5 31 6 48 1088 [35,13] [(7,0,3,.full),
  (8,0,4,.full),
  (5,0,16,.full),
  (11,0,3,row3 z11 1089 [(11,0,2,row33 z11 1089 [])])]),
  (7,0,3,.node z95 5 31 7 28 1090 [36,56,13] [(8,0,1,.full),
  (5,0,8,.full),
  (7,0,4,row122 z11 1091 [(11,0,2,row6 z7 1091 [(9,0,2,row2 z12 1092 [(5,0,8,.full),
  (3,0,32,.node z12 15 31 4 14 0 [2,9,2] [])])])])]),
  (8,0,4,row62 z4 0 [(5,0,16,.node 26788352 5 31 4 138 1093 [3,5,4] [(7,0,8,row49 z6 1094 [(11,0,3,.full),
  (11,0,4,row82 z1 1095 [(3,0,16,.full),
  (5,0,32,.full),
  (1,0,33,.full),
  (11,0,4,row84 z113 1096 [(31,0,0,.node z53 5 58 2 22 1097 [1,1,1] [(1,0,6,.full),
  (3,0,33,.full),
  (25,0,2,.full)]),
  (1,0,6,.node 11540610728 5 58 2 6 1072 [1,1] [(3,0,9,row80 11540610728 1098 [])])]),
  (31,0,0,row84 z113 1099 [(1,0,10,.node 11540610728 5 58 2 10 1100 [1,1] [(3,0,17,.node 11540610728 5 58 1 4 0 [1] [])])])]),
  (3,0,32,row14 z1 1101 [(5,0,32,.full),
  (1,0,7,.full),
  (1,0,33,.full),
  (5,0,64,.node z53 5 58 2 6 1102 [1,1] [(11,0,5,.full),
  (11,0,8,.full),
  (31,0,0,.full),
  (1,0,18,.full),
  (25,0,2,.full)]),
  (11,0,5,row8 z113 1103 [(11,0,2,.full),
  (31,0,0,.full),
  (1,0,5,.full)]),
  (11,0,8,row14 z113 1104 [(31,0,0,.node 24628758578 5 59 2 6 1105 [1,1] [(1,0,10,.full),
  (25,0,2,.full),
  (1,0,34,.node 24628758578 5 59 1 2 1106 [1] [])]),
  (1,0,10,row8 z113 0 [])]),
  (31,0,0,row14 z113 1107 [(1,0,18,row8 z113 1108 [])])])]),
  (9,0,8,.node 26788352 15 31 6 74 1109 [17,23,18] [])])])]),
  (5,0,16,.node z19 5 31 5 120 0 [11,2,10,3] [(7,0,3,.node 3636992 5 31 6 28 25 [7,36,10] [(8,0,1,.node z4 5 31 3 14 1110 [2,1,3] [(5,0,2,row0 z6 1111 [(5,0,2,.full),
  (11,0,1,row0 z6 1111 [(3,0,16,.full)]),
  (3,0,32,.node z6 5 31 2 64 1111 [1] [])])])])]),
  (7,0,3,.node z19 5 31 5 58 25 [10,6,9,3] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6576 : Good 20 s6576 :=
  sound (known := [(18,s6599)]) (table := divisorTable) (t := t6576) (by decide +kernel) (add_proven n6599 none_proven)

private def s6564 : State := (16381,0,288230376151711744,{43,103,127,367,14207,16381})
private def t6564 : Trace :=
  .node z30 15 17 4 60 332 [2,2,1,10] [(1,0,6,.node 56828 5 17 2 8 0 [1] [(1,0,16,.node z2 5 19 6 42 358 [20,21,8] [(2,0,4,.full),
  (17,0,0,.node 909248 5 31 3 106 0 [2,1,2,1] [(5,0,3,.node 909248 15 31 8 30 0 [60,9,129,52] [(19,0,0,.full),
  (6,0,1,row56 z4 0 [(5,0,2,.full),
  (5,0,4,.node z95 5 31 4 38 0 [4,6,3] [(7,0,2,row54 z11 0 [(11,0,1,.node z11 15 31 4 28 242 [1,12,2] [])])])])]),
  (19,0,0,.boundary),
  (6,0,4,.node 909248 5 31 4 50 0 [5,5,2] [])])]),
  (2,0,4,row11 z2 0 [(17,0,0,row18 z0 87 [(5,0,3,row5 z0 87 [(19,0,0,.node z3 5 31 3 84 87 [1,3,1] [(1,0,32,.node z4 5 31 10 22 87 [265,475,95] [(5,0,8,.full)])])]),
  (19,0,0,.node z0 5 31 5 194 87 [8,4,13] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6564 : Good 24 s6564 :=
  sound (known := [(20,s6576)]) (table := divisorTable) (t := t6564) (by decide +kernel) (add_proven n6576 none_proven)

private def s4937 : State := (8191,1,1125899906842624,{37,43,103,127,367,8191})
private def t4937 : Trace :=
  .node z10 5 17 2 25 0 [1,1,1] [(3,1,16,.boundary),
  (1,0,9,.node 18794 5 17 5 21 332 [18,3,3] [(5,1,2,.full),
  (5,0,4,.boundary),
  (7,0,2,.node z13 5 19 2 11 240 [1,1,1] [(1,0,4,.full),
  (1,0,8,.full),
  (8,1,1,.full),
  (9,1,1,.node z0 15 31 4 14 988 [1,12,2] [(17,0,0,.full),
  (5,0,2,.full),
  (19,0,0,.node z3 15 31 6 74 989 [15,33,10] [(7,0,2,.full),
  (1,0,32,.full)])]),
  (17,0,0,.boundary),
  (3,1,4,row11 196584 0 []),
  (3,1,8,.node z13 5 19 2 10 921 [1,1] [(5,0,4,.node 504992 15 19 4 34 921 [3,9] [(5,0,3,row7 z16 921 [(1,0,4,row0 z0 921 [(19,0,0,row6 z0 921 [])])])])]),
  (5,0,4,.node 316392 5 19 5 35 0 [6,7,9] [(3,1,8,.node 316392 15 19 7 26 0 [53,7,56] [])])]),
  (1,0,8,.node z2 5 19 2 5 1112 [1,1] [(1,0,8,.full),
  (1,1,3,.full),
  (8,1,1,.node z31 15 31 10 58 157 [391,120,24,468] [(17,0,0,.full),
  (11,0,1,.full),
  (19,0,0,.node z24 5 31 4 86 0 [2,4,3,5] [(1,0,32,.full),
  (5,0,3,.full),
  (1,0,5,.full),
  (6,0,16,.full),
  (9,0,4,.node z5 15 31 4 10 157 [5,9] [(5,0,16,row99 z11 1113 [(11,0,4,row0 z20 1114 [(19,0,1,.full)])])])]),
  (5,0,3,row15 z50 0 [(6,0,4,.node z50 5 31 3 26 0 [3,2,1] [])])]),
  (7,1,2,.node 504992 15 19 2 10 654 [2,1] [(17,0,0,.full),
  (5,0,3,row0 z0 0 [(19,0,0,row53 z0 0 [])])]),
  (2,1,3,.node z2 15 19 2 16 0 [3] [(17,0,0,row5 z0 0 [(2,0,8,row79 z0 0 [(19,0,0,.full)]),
  (19,0,0,.node z0 15 31 7 116 0 [9,63,10,39] [])])]),
  (9,1,1,.node z2 5 19 3 2 987 [5] [(17,0,0,.node z29 5 19 2 2 987 [1] [(11,0,1,row6 z0 988 [(19,0,0,.node z0 5 31 3 164 988 [1,1,4] [])])])]),
  (8,1,2,row11 z2 0 [(17,0,0,row11 z2 0 [])]),
  (17,0,0,.node z2 5 19 4 7 1000 [5,1,5] [])]),
  (1,0,16,.boundary)]),
  (5,1,4,.node z10 5 17 5 34 0 [20,3] [(5,0,8,.node z13 5 19 3 22 0 [1,2,2] [(1,0,8,.full),
  (3,0,5,.full),
  (17,0,0,.boundary),
  (5,0,8,.node z16 5 19 4 4 0 [7] [(1,0,7,row7 z16 0 [(1,0,4,row0 z0 0 [(19,0,0,row6 z0 0 [])])]),
  (1,0,32,row2 z0 0 [(19,0,0,.node z0 5 31 2 132 0 [2,1] [])])])]),
  (1,0,16,.node 37592 15 17 3 22 0 [4,1,2] [(3,0,5,.boundary)])]),
  (5,0,16,.boundary),
  (7,0,4,.node z10 15 17 5 43 0 [11,16,1,2] [(7,1,1,row38 56828 0 [(1,0,8,.full),
  (2,0,32,.node 56828 15 17 3 28 87 [2,1,4] [])]),
  (1,0,16,.node 37592 15 17 6 27 0 [36,15,5,3] [(8,1,2,.node 108632 5 17 2 4 0 [1] [(3,0,3,row5 z0 0 [(1,0,16,.full),
  (17,0,0,.full),
  (19,0,0,.node z0 5 31 3 112 0 [2,1,3] [])]),
  (3,0,5,.node 108632 15 17 9 16 131 [177] [])]),
  (3,0,5,.node 75182 5 17 2 1 240 [1] [(9,1,1,.boundary),
  (1,0,16,.node z2 5 19 1 1 426 [1] [(17,0,0,.node z2 5 19 4 35 10 [5,3,2] [])])])])]),
  (7,1,1,.node z30 5 17 1 64 0 [1] [(1,0,16,.boundary),
  (1,0,6,.node z30 15 17 8 56 0 [22,107,113] [])]),
  (1,0,32,.node z30 5 17 6 3 0 [21,26] [(1,0,12,.node z30 15 17 10 35 0 [443,117,399] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n4937 : Good 26 s4937 :=
  sound (known := [(25,s4938),(24,s5155),(23,s5375),(24,s5554),(23,s5884),(23,s5980),(25,s6005),(22,s6539),(24,s6564)]) (table := divisorTable) (t := t4937) (by decide +kernel) (add_proven n4938 (add_proven n5155 (add_proven n5375 (add_proven n5554 (add_proven n5884 (add_proven n5980 (add_proven n6005 (add_proven n6539 (add_proven n6564 none_proven)))))))))

private def s6690 : State := (18793,0,4398046511104,{43,103,8807,18793})
private def t6690 : Trace :=
  .node 35228 5 17 2 20 332 [1,2] [(2,0,4,row37 z59 332 [(17,0,0,row98 z29 332 [(3,0,4,.node z0 5 31 3 42 0 [3,2,2] [(11,0,2,row3 z38 0 [(19,0,0,.full),
  (5,0,2,.node z38 5 31 4 4 0 [11] [(3,0,4,.full)]),
  (3,0,8,row20 z4 0 [(5,0,4,row110 z4 0 [])])]),
  (19,0,0,.node z57 5 31 7 120 0 [35,9,32,37] [(7,0,3,row44 1127264 763 [(1,0,8,.node 1127264 15 31 5 12 763 [7,22] [(5,0,1,row21 z38 763 [(3,0,2,.full)])]),
  (5,0,1,.node 1127264 15 31 4 14 763 [3,11,1] [])])])]),
  (11,0,2,.node z29 15 19 2 24 0 [2,1] [])]),
  (3,0,4,.node z59 40 19 6 28 0 [46,9,8] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6690 : Good 24 s6690 :=
  sound (known := []) (table := divisorTable) (t := t6690) (by decide +kernel) none_proven

private def s1302 : State := (367,1,137438953472,{37,43,103,127,367})
private def t1302 : Trace :=
  .node 9398 40 17 10 43 0 [185,175,301,348] [(7,1,0,.full),
  (2,1,1,.full),
  (1,1,4,.full),
  (1,0,16,.full),
  (1,1,8,.full),
  (3,0,4,.full),
  (3,1,1,.full),
  (3,1,2,.full),
  (2,1,8,.full),
  (4,1,2,.full),
  (1,0,3,.boundary),
  (5,1,2,.node 37592 5 17 2 38 0 [1,1,1] [(1,0,3,.full),
  (13,0,0,.full),
  (1,0,5,.full),
  (5,0,8,.full),
  (7,0,2,row1 z0 0 [(3,0,3,.full),
  (3,0,5,.full),
  (17,0,0,.full),
  (6,0,8,.node 9676322 40 31 9 22 1115 [25,439,37] [(3,0,6,.full),
  (19,0,0,.full),
  (1,0,10,.full),
  (3,0,9,.full),
  (1,0,12,.node z100 5 31 5 2 1116 [23] [(1,0,6,.full),
  (15,0,3,row14 z1 627 [(31,0,0,row14 z1 0 [])])])]),
  (3,0,6,row1 z28 0 [(19,0,0,.full),
  (1,0,8,.full)]),
  (19,0,0,row26 z3 90 [(1,0,32,.node z3 40 31 9 38 1117 [295,137,67] [])])]),
  (1,0,6,.node z49 5 17 4 10 0 [7,4] [(1,0,8,row31 z2 358 [(3,0,3,.node z2 5 19 3 2 131 [5] [(17,0,0,row2 z0 131 [(6,0,1,row27 z0 282 [(19,0,0,.full)]),
  (19,0,0,.node z0 5 31 3 52 282 [2,1,3] [])])]),
  (17,0,0,.node z2 5 19 3 8 0 [5] [])])]),
  (3,0,5,row113 75182 0 [(1,0,8,.node 75182 5 17 3 10 0 [3,2] [])])]),
  (4,1,4,.node z45 5 17 2 34 0 [2,1] [(7,0,2,.full),
  (13,0,0,.full),
  (1,0,5,row11 z2 0 [(5,0,2,.full),
  (1,0,8,.full),
  (4,0,4,row3 2530784 1118 [(17,0,0,.full),
  (5,0,3,.full),
  (19,0,0,.full),
  (7,0,3,row0 z24 789 [(5,0,2,.full),
  (9,0,1,.full)]),
  (5,0,8,row2 z24 0 [(9,0,4,.node z24 5 31 6 2 0 [41] [])])]),
  (17,0,0,row1 z0 0 [(5,0,3,row3 z0 0 [(19,0,0,row40 z3 0 [(1,0,16,.node z3 5 31 5 12 0 [12,13] [])])]),
  (19,0,0,.node z0 5 31 3 114 0 [2,1,1,3] [])])]),
  (5,0,8,row12 79088 0 [(3,0,5,row7 z2 0 [(1,0,8,.full),
  (4,0,2,.full),
  (17,0,0,row1 z27 1119 [(19,0,0,.full),
  (5,0,16,row53 z34 0 [(7,0,8,.full),
  (5,0,5,row1 z6 0 [(3,0,4,row26 z6 0 [])])]),
  (7,0,8,.node z27 5 31 4 18 0 [9,3] [])])]),
  (4,0,8,row7 z2 0 [(17,0,0,.node z2 5 19 2 6 0 [1,1] [])])])]),
  (7,0,2,.boundary),
  (11,1,0,.boundary),
  (6,1,1,.boundary),
  (1,0,5,.node z45 5 17 2 17 0 [1,2] [(13,0,0,.node 33024 5 17 6 49 0 [31,9,9] [(3,1,4,.full),
  (5,0,4,.full),
  (1,0,8,.boundary),
  (1,0,16,.boundary),
  (8,1,1,.node z2 5 19 2 24 0 [1,1] [(17,0,0,.node z2 5 19 3 26 0 [1,3,2] [])])]),
  (3,1,4,.node 15242 5 17 3 24 0 [1,5] [(1,0,4,row11 z2 0 [(2,0,4,.full),
  (17,0,0,.node z0 5 31 3 34 0 [5,1] [(19,0,0,.node z58 5 31 11 106 808 [143,140,301,1232] [(7,0,3,row74 z4 0 [(1,0,8,.full),
  (5,0,4,.node z4 5 31 4 58 0 [5,3,3,2] [])])])])])]),
  (5,0,4,.node 15242 5 17 2 9 0 [2,1] [(1,0,4,.node 70458 5 17 1 1 426 [1] [(8,1,1,row67 z2 0 [(17,0,0,.node z0 5 31 4 48 808 [9,3] [(19,0,0,.node z4 5 31 3 106 1120 [1,1,1,3] [(1,0,32,.full),
  (6,0,8,.full),
  (5,0,16,.node 2029627174418 5 61 1 4 1121 [1] [(5,0,16,.full),
  (3,0,32,.full),
  (13,0,4,.full),
  (9,0,3,.full),
  (31,0,0,.full),
  (25,0,1,.full),
  (13,0,5,.full),
  (23,0,2,.full),
  (15,0,32,.full),
  (17,0,3,.full),
  (3,0,34,.full),
  (1,0,21,row95 2029627174418 1122 [])])])])]),
  (7,1,2,row7 z2 0 [(17,0,0,row7 z2 0 [])]),
  (9,1,1,row107 66048 987 []),
  (1,1,4,.node 70458 15 17 2 18 0 [2,1] [])])])]),
  (13,0,0,.boundary),
  (3,1,16,.node 9398 5 17 9 42 0 [113,242,91] [(1,0,9,row32 18794 0 [(7,0,2,row107 35228 0 [(1,0,4,.full),
  (2,0,2,.full)]),
  (1,0,8,.boundary)])]),
  (1,0,9,.node z45 15 17 8 21 0 [43,117,84] [(5,1,2,.node z45 5 17 2 8 0 [3] [(5,0,2,row12 18794 0 [(1,0,2,.full)])]),
  (5,0,4,.node 18794 5 17 1 1 0 [1] [(7,0,2,.node 33024 5 17 1 1 0 [1] [(1,0,2,row1 z18 1123 [(8,1,1,.full),
  (9,1,1,.full),
  (1,1,2,.full),
  (1,1,8,.full),
  (17,0,0,.full),
  (3,0,8,.full),
  (3,1,4,.full),
  (19,0,0,.full),
  (12,1,1,.full),
  (4,1,2,.full),
  (18,1,0,row55 z89 1124 [(3,0,5,.full)])]),
  (8,1,1,.node 33024 15 17 1 16 0 [1] [])]),
  (1,0,4,.node 26574 5 17 6 21 332 [37,7,9] [(1,1,3,row28 106292 0 [(2,0,4,.node 106292 15 17 6 4 30 [53] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1302 : Good 27 s1302 :=
  sound (known := [(26,s1313),(26,s1473),(26,s3703),(26,s4270),(24,s4507),(24,s4619),(26,s4937),(24,s6690)]) (table := divisorTable) (t := t1302) (by decide +kernel) (add_proven n1313 (add_proven n1473 (add_proven n3703 (add_proven n4270 (add_proven n4507 (add_proven n4619 (add_proven n4937 (add_proven n6690 none_proven))))))))

private def s6735 : State := (3181,0,2199023255552,{23,103,127,383,3181})
private def t6735 : Trace :=
  row112 z30 0 [(1,0,16,.full),
  (13,0,0,.full),
  (7,0,2,.node 94208 15 17 2 8 335 [3] [(3,0,8,row3 z0 0 [(1,0,16,.full),
  (12,0,1,.full),
  (8,0,4,.full),
  (17,0,0,.full),
  (5,0,5,row1 z0 0 [(19,0,0,.node 3348482 5 31 3 42 0 [3,2,1] [(1,0,16,.full),
  (1,0,3,row75 3348482 0 [])])]),
  (19,0,0,row66 z0 0 [])]),
  (12,0,1,row12 z40 0 [(8,0,2,.node z40 15 17 1 2 0 [1] [])])]),
  (3,0,16,.node z30 15 17 9 54 0 [112,50,143,193] [(1,0,6,.node 94208 15 17 2 4 0 [3] [(1,0,4,row11 z2 0 [(1,0,4,row41 z0 358 [(12,0,1,.full),
  (8,0,2,.full),
  (17,0,0,.full),
  (5,0,3,.node z0 5 31 4 6 0 [3,11] [(19,0,0,.full)]),
  (19,0,0,.node z3 5 31 3 28 0 [3,1,2] [(1,0,16,.node z3 5 31 6 28 0 [25,7,24] [])])]),
  (12,0,1,row7 z2 0 [(8,0,1,row0 z0 1125 [(17,0,0,.full),
  (19,0,0,row26 z3 1125 [(1,0,16,row1 6514304 1125 [(7,0,2,row1 6514304 0 [])])])]),
  (17,0,0,row1 z0 1125 [(19,0,0,.node z0 5 31 3 98 1125 [2,1,3] [])])]),
  (8,0,2,row7 z2 0 [(17,0,0,.node z2 40 19 6 44 0 [9,18,27] [])]),
  (17,0,0,row11 z2 0 [])]),
  (1,0,8,row11 z2 358 [(12,0,1,row7 z2 358 [(8,0,1,row2 z0 1126 [(17,0,0,.full),
  (19,0,0,row2 z3 1125 [(1,0,16,row26 z43 1125 [(5,0,2,row1 z43 1125 [])])])]),
  (17,0,0,row16 z0 1125 [(19,0,0,.node z0 5 31 4 106 1125 [3,3,2,5] [])])]),
  (8,0,2,row7 z2 358 [(17,0,0,.node z2 40 19 6 44 0 [6,37,15] [])]),
  (17,0,0,row11 z2 0 [])]),
  (12,0,1,row12 z40 0 [(8,0,1,row107 z40 0 [])])])]),
  (1,0,6,.node z30 40 17 8 22 0 [55,70,128] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6735 : Good 26 s6735 :=
  sound (known := []) (table := divisorTable) (t := t6735) (by decide +kernel) none_proven

private def s6870 : State := (524287,0,20769187434139310514121985316880384,{103,383,5503,9397,94207,131071,262111,524287})
private def t6870 : Trace :=
  .node z37 5 31 4 342 1125 [3,1,3,4,1] [(1,0,128,.node z91 40 31 8 86 1125 [43,42,154,11] [(12,0,2,.full),
  (1,0,9,.full),
  (5,0,32,.node 10098944 15 31 6 270 0 [21,23,3,13] [(3,0,5,.full),
  (9,0,8,.full),
  (8,0,3,.node 10098944 5 31 3 66 0 [1,4] [])]),
  (3,0,5,.node z24 5 31 3 146 0 [3,1,1] [(9,0,2,.node z60 5 31 3 66 0 [4,1] [(16,0,1,.full),
  (9,0,4,.full),
  (5,0,32,.node 200800772 5 31 4 34 0 [9,2] [(2,0,5,row60 z25 0 [(11,0,4,.node z25 15 31 2 48 1127 [2,1] [])])])])])]),
  (12,0,2,.node z4 5 31 6 138 1125 [21,22,7] [(1,0,5,.node z4 5 31 3 104 1125 [1,3,1] [(5,0,4,row1 1036842242 0 [(5,0,8,.full),
  (3,0,64,.full),
  (5,0,16,.full),
  (1,0,3,row0 1036842242 0 [])])]),
  (5,0,16,.node z91 15 31 6 458 0 [9,33,10,4,5] [(3,0,3,.node z24 5 31 4 240 0 [5,2,3,1] [(9,0,1,.node z5 15 31 7 112 0 [37,59,22] [(5,0,4,row6 z55 0 [(3,0,8,.node z17 5 31 5 16 0 [15] [(5,0,4,.full),
  (5,0,8,.full),
  (5,0,64,row29 z1 1127 [(31,0,0,row29 z1 1127 [])])]),
  (5,0,4,row5 z60 0 [(5,0,8,row0 z60 0 [])])])])])])]),
  (1,0,9,.node z37 5 31 3 82 1125 [1,3,1] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6870 : Good 20 s6870 :=
  sound (known := []) (table := divisorTable) (t := t6870) (by decide +kernel) none_proven

private def s6815 : State := (94207,0,9444732965739290427392,{103,383,5503,8191,9397,94207})
private def t6815 : Trace :=
  .node z29 15 19 5 22 1125 [3,3,22] [(8,0,2,.node z0 5 31 4 26 1125 [3,7,1] [(17,0,0,.full),
  (11,0,1,.full),
  (5,0,4,row75 z37 1125 [(1,0,32,.full),
  (19,0,0,.full),
  (1,0,5,row0 z37 1125 [])]),
  (19,0,0,.node z9 15 31 6 146 1125 [21,7,30] [(7,0,4,.node z37 5 31 3 138 1125 [1,2,3] [(1,0,32,row75 z8 1125 [(1,0,5,row0 z8 1125 [(1,0,8,.full)]),
  (1,0,32,row1 z24 1125 [(3,0,3,row0 z60 0 [(9,0,1,.full),
  (5,0,32,row0 z60 0 [])]),
  (9,0,4,row21 z99 0 [(5,0,3,.full)])])]),
  (1,0,5,.node z37 5 31 3 48 1125 [1,5] [])])])]),
  (17,0,0,row85 z0 1125 [(11,0,1,.node z9 5 31 3 82 1125 [3,1,2] [(5,0,4,.full),
  (19,0,0,.node z4 15 31 8 338 1125 [40,145,11,44] [(7,0,4,.full),
  (1,0,128,.full),
  (12,0,1,.full),
  (5,0,32,.node z24 40 31 7 390 0 [44,7,48,25] [(9,0,8,row1 33722384 0 [(5,0,32,.full),
  (16,0,1,.full),
  (3,0,64,.full),
  (4,0,3,.full)])])]),
  (7,0,4,.node z32 15 31 5 170 1125 [2,6,7,15] [(12,0,1,.node z8 5 31 5 20 1125 [11,13] [(1,0,32,row78 z24 1125 [(5,0,8,row53 z6 0 [(9,0,2,.full),
  (3,0,64,row1 z55 0 [(5,0,16,.node z55 5 31 5 66 0 [19,3] [])])]),
  (9,0,2,.node z24 5 31 5 40 0 [9,12] [])])])])]),
  (5,0,8,.node z0 5 31 4 86 1125 [5,4,2,2] [(1,0,64,.node z37 5 31 4 86 1125 [3,1,3,4] [(19,0,0,.full),
  (12,0,2,row75 z4 1125 [(1,0,5,row30 z4 1125 [(5,0,4,row1 1036842242 0 [(3,0,32,.full),
  (5,0,8,.full),
  (1,0,3,row0 1036842242 0 [])])]),
  (5,0,16,.node z91 5 31 5 202 0 [4,17,2,3] [(3,0,3,row43 z24 0 [(9,0,1,row42 z6 0 [(3,0,8,row19 z6 0 [])])])])]),
  (1,0,9,row57 z37 1125 [])]),
  (19,0,0,.boundary)]),
  (19,0,0,.node z0 40 31 8 438 1125 [42,39,84,13,15,60] [])]),
  (11,0,1,.node z13 5 19 6 10 0 [11,23] [(5,0,4,row1 z0 1125 [(1,0,32,row16 z0 1125 [(19,0,0,row27 z3 1125 [(1,0,64,.node z3 15 31 3 10 1125 [5,2] [])])]),
  (19,0,0,.node z0 5 31 3 138 1125 [2,1,3] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6815 : Good 23 s6815 :=
  sound (known := [(20,s6870)]) (table := divisorTable) (t := t6815) (by decide +kernel) (add_proven n6870 none_proven)

private def s6811 : State := (9397,0,2305843009213693952,{23,103,383,5503,8191,9397})
private def t6811 : Trace :=
  .node z2 5 19 5 38 0 [5,10,10] [(7,0,2,.full),
  (1,0,16,.full),
  (1,0,32,.full),
  (12,0,1,.boundary),
  (8,0,4,.node z29 15 19 4 22 0 [1,2,11] [(17,0,0,row41 z0 0 [(11,0,2,row76 z9 0 [(5,0,4,.full),
  (19,0,0,.node z71 5 31 6 336 1127 [20,23,6] [(7,0,4,.full),
  (1,0,128,.full),
  (4,0,3,.node z4 40 31 7 84 1128 [89,7,27] [(5,0,8,.node z24 40 31 6 160 1128 [40,21] [(9,0,2,.full)])])]),
  (7,0,4,.node z71 5 31 4 168 0 [3,3,6] [(4,0,3,.node z71 15 31 6 42 556 [13,15,31] [])])]),
  (5,0,8,.node z0 5 31 3 86 0 [2,2,1,1] [(1,0,64,.node z37 5 31 4 90 0 [5,2,3,3] [(19,0,0,.full),
  (1,0,10,row24 z37 0 [])]),
  (19,0,0,.node z37 5 31 5 346 0 [9,4,5,6,2] [(1,0,128,.node z4 5 31 4 22 0 [2,5,5] [(1,0,10,.node z4 5 31 3 18 0 [3,1] [(4,0,3,.full),
  (5,0,8,.node z4 15 31 3 130 604 [1,5] [])]),
  (4,0,5,.node z4 15 31 5 22 556 [3,24,2] [(5,0,8,.node z24 5 31 6 130 556 [17,27] [(9,0,2,.full)])]),
  (5,0,32,.node z4 15 31 8 276 0 [111,108,17] [])]),
  (1,0,10,.node z37 5 31 5 82 0 [15,8,2] [])])]),
  (19,0,0,.node z0 5 31 5 438 0 [3,5,10,2,2,7] [])]),
  (11,0,2,.node z13 5 19 3 8 0 [3] [(5,0,4,.node z16 15 19 6 10 0 [27,13] [(1,0,32,row16 z0 0 [(19,0,0,.node z0 5 31 6 138 0 [13,7,30] [])])])])]),
  (17,0,0,.node z29 15 19 7 174 0 [37,9,8,64,3] [(11,0,2,.node z13 15 19 6 118 0 [31,7,14,3,3] [(5,0,8,.node z16 5 19 2 4 0 [1] [(5,0,3,row0 z0 0 [(1,0,16,row40 z0 0 [(19,0,0,row40 z3 0 [(1,0,64,.node z3 15 31 3 12 0 [3,4] [])])]),
  (19,0,0,.node z0 5 31 3 140 0 [1,1,3] [])]),
  (1,0,64,row2 z0 0 [(19,0,0,.node z0 5 31 4 310 0 [2,3,1,1,4] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6811 : Good 24 s6811 :=
  sound (known := [(23,s6815)]) (table := divisorTable) (t := t6811) (by decide +kernel) (add_proven n6815 none_proven)

private def s7034 : State := (4194271,0,10633823966279326983230456482242756608,{23,383,5503,13183,524221,524287,2405791,4194271})
private def t7034 : Trace :=
  .node z6 5 31 3 6 1129 [2,3] [(1,0,64,.full),
  (5,0,32,row2 48228332 1130 [(11,0,3,.full),
  (16,0,2,.node z56 40 31 9 38 1131 [39,123,301] [(3,0,32,.full),
  (2,0,9,.full),
  (1,0,128,.full)]),
  (3,0,64,.node 80785424 5 31 2 320 1130 [1,1] [(4,0,6,.full),
  (2,0,17,.full),
  (4,0,10,.node z17 5 31 5 22 0 [3,6,13] [(3,0,64,.node 1231764992 15 31 6 22 1132 [22,26,7] [(5,0,32,.node z1 5 56 3 22 1133 [1,3,1] [(9,0,8,row8 z52 1134 [(31,0,0,row51 12346452992 1135 [(19,0,2,.full),
  (10,0,5,row51 12346452992 1136 [])]),
  (19,0,2,row72 z52 1137 [])]),
  (31,0,0,.node z1 5 56 5 22 1133 [5,15,4] [])]),
  (9,0,8,row82 z1 1063 [(31,0,0,.node z1 5 56 6 6 1063 [21,26] [])])]),
  (5,0,32,row2 1231764992 1133 [(9,0,8,.node 1231764992 15 31 2 6 1134 [1,2] [])])])]),
  (4,0,6,row5 48228332 1138 [(2,0,5,.full)]),
  (2,0,17,.node 48228332 5 31 5 2 1139 [21] [])]),
  (11,0,3,.node 18040832 40 31 12 98 1140 [43,105,3832] []),
  (16,0,2,.node z6 15 31 5 322 1129 [14,1,14] [(3,0,64,.node 48228332 15 31 6 448 1141 [3,51,3] [(2,0,9,row78 z56 1139 [(1,0,16,.full)])])]),
  (3,0,128,.node z6 15 31 5 390 1129 [12,16,1,1] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7034 : Good 16 s7034 :=
  sound (known := []) (table := divisorTable) (t := t7034) (by decide +kernel) none_proven

private def s7082 : State := (67108351,0,680564733841876926926749214863536422912,{23,383,5503,13183,524221,524287,9623161,67108351})
private def t7082 : Trace :=
  .node 80785424 5 31 2 384 1130 [1,1] [(3,0,64,row40 z12 1142 [(4,0,10,.full),
  (3,0,64,.node 1292566784 15 31 3 10 1143 [3,3] [(8,0,10,row14 z1 1144 [(31,0,0,row108 z1 1144 [])])])]),
  (4,0,10,.node 646283384 5 31 3 36 0 [1,3] [(3,0,32,row2 z101 1145 [(3,0,32,row82 z1 0 [(7,0,16,row82 z1 1146 [(31,0,0,row8 z52 1147 [(19,0,2,.node 12346452992 5 58 1 4 1148 [1] [(10,0,3,.node 369300078464 5 61 1 128 1149 [1] [(7,0,32,.node 369300078464 5 61 1 64 271 [1] [])])])])]),
  (31,0,0,row108 z1 1145 [])]),
  (7,0,16,.node z101 5 31 6 4 1145 [25] [])]),
  (3,0,64,.node 646283384 15 31 8 38 1150 [14,51,163] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7082 : Good 14 s7082 :=
  sound (known := []) (table := divisorTable) (t := t7082) (by decide +kernel) none_proven

private def s7033 : State := (2405791,0,332306998946228968225951765070086144,{23,383,5503,13183,131071,524221,524287,2405791})
private def t7033 : Trace :=
  .node z23 5 31 5 166 0 [9,7,2,8] [(5,0,16,.boundary),
  (1,0,128,.node z5 15 31 6 294 1129 [13,34,9,4] [(1,0,128,.node 76985288 5 31 3 260 1151 [4,1] [(2,0,17,.full),
  (5,0,64,.full),
  (11,0,3,.full),
  (16,0,2,.full),
  (4,0,6,.node z101 5 31 2 2 1152 [1] [(2,0,9,.full),
  (9,0,4,.full),
  (3,0,32,.full),
  (7,0,32,.node z101 15 31 3 2 1153 [5] [])]),
  (2,0,33,.node 80785424 15 31 7 70 1154 [87,7,21] [(9,0,8,.full),
  (3,0,32,.full),
  (4,0,5,.full)]),
  (9,0,16,.boundary),
  (3,0,128,.node 76985288 40 31 5 14 1155 [1,29,1] [])]),
  (2,0,17,.node 25100288 15 31 9 66 1156 [381,86] [(5,0,16,.full),
  (16,0,1,.node z56 40 31 4 34 1157 [1,14] [(1,0,64,.full)])]),
  (5,0,64,.node 33722384 15 31 6 166 1129 [23,13,16,7] [(11,0,3,row6 z7 1140 [(9,0,4,.node 153970592 15 31 3 130 1158 [1,5] [(5,0,8,.full)])]),
  (16,0,2,.node z56 15 31 3 80 1159 [5,2] [(2,0,17,row47 z7 1139 [(1,0,32,.full),
  (9,0,4,row8 z1 1160 [(5,0,4,.full),
  (3,0,64,.full),
  (31,0,0,row72 z1 1161 [])])]),
  (1,0,128,.node z7 5 31 3 64 1162 [5] [(9,0,8,row14 z1 1163 [(5,0,16,.full),
  (2,0,17,.full),
  (3,0,128,.node 6674236508 40 57 6 22 1164 [53,1,8] [(31,0,0,.full),
  (19,0,2,.full),
  (2,0,7,row80 13348473014 1165 [(1,0,32,.full)])]),
  (31,0,0,row108 z1 1166 [])])])]),
  (4,0,6,row42 48228332 1167 [(2,0,9,row3 z7 0 [(9,0,2,row9 153970592 1168 [(5,0,2,row9 z12 1168 [(3,0,16,.node z12 15 31 2 32 1169 [3] [])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7033 : Good 17 s7033 :=
  sound (known := [(16,s7034),(14,s7082)]) (table := divisorTable) (t := t7033) (by decide +kernel) (add_proven n7034 (add_proven n7082 none_proven))

private def s7147 : State := (281887,0,9903520314283042199192993792,{5503,8191,13183,75181,131071,281887})
private def t7147 : Trace :=
  .node z0 5 31 3 52 0 [3,2,1] [(19,0,0,.node z9 5 31 10 176 0 [307,103,421] [(7,0,2,.node z3 40 31 9 216 0 [234,79,21,168] [(1,0,32,row62 z21 0 [(1,0,32,.node z21 40 31 7 24 1129 [47,75] [(5,0,4,row3 z23 0 [(5,0,4,.full),
  (1,0,64,.full)])]),
  (5,0,4,.node z4 15 31 3 136 0 [1,6] [(5,0,4,row49 z23 0 [(1,0,32,.node z48 5 31 3 192 0 [3,1] [(1,0,64,row49 z6 1170 [(3,0,32,.node z6 5 31 5 64 1129 [21] [])])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7147 : Good 20 s7147 :=
  sound (known := []) (table := divisorTable) (t := t7147) (by decide +kernel) none_proven

private def s6993 : State := (131071,0,309485009821345068724781056,{23,383,5503,8191,13183,75181,131071})
private def t6993 : Trace :=
  row123 z0 0 [(5,0,8,.node z0 5 31 3 102 0 [1,2,2,1] [(5,0,3,row62 z21 0 [(1,0,16,.full),
  (19,0,0,.full),
  (5,0,4,.node z4 5 31 8 64 0 [187] [(5,0,4,row9 z23 0 [(1,0,16,row6 z48 0 [(1,0,32,row9 z6 1170 [(3,0,16,row103 z6 1129 [])])])])])]),
  (1,0,64,row137 z32 0 [(19,0,0,.node z21 15 31 6 358 0 [2,7,17,26,7] [(1,0,128,.full),
  (12,0,2,.node z5 5 31 2 290 1171 [1,1,1] [(4,0,3,.full),
  (5,0,8,.full),
  (5,0,16,.full),
  (7,0,8,row0 z7 1172 [(2,0,9,.full),
  (5,0,32,.full),
  (2,0,17,.full),
  (5,0,64,.full),
  (9,0,8,row2 z12 1173 [(3,0,128,row108 z1 1174 [(31,0,0,row108 z1 1175 [])])])]),
  (2,0,17,.node z5 15 31 3 64 1156 [7] [(5,0,16,.full)]),
  (5,0,64,.node 48228332 5 31 5 160 1176 [10,13] [(2,0,33,row5 z55 1129 [(5,0,16,row0 z7 1139 [(9,0,8,.node z7 15 31 4 130 1154 [2,11] [])])])])]),
  (4,0,5,.node z79 5 31 4 82 556 [5,2,5] [(5,0,4,.full),
  (5,0,8,row21 z6 1128 [(7,0,4,.full),
  (5,0,16,.full),
  (16,0,1,.full),
  (3,0,64,.full)]),
  (7,0,4,row27 z5 1177 [(5,0,16,.node z5 40 31 5 10 1178 [24,7] [])])]),
  (5,0,16,.boundary)]),
  (12,0,2,.node z32 15 31 5 50 0 [10,14,5] [])]),
  (19,0,0,row137 z32 0 [(1,0,128,.node z71 5 31 5 96 0 [17,6] [(12,0,2,.node z21 5 31 3 48 0 [2,3] [(4,0,3,.node z21 15 31 9 76 556 [174,279,24] [(5,0,2,row35 z23 556 [(5,0,2,.full),
  (1,0,64,.full)])]),
  (5,0,8,.node z4 15 31 5 402 0 [5,1,2,22] [(5,0,8,.node z23 5 31 2 320 0 [1,1] [(1,0,64,.node z48 5 31 2 192 0 [1,1] [(1,0,128,.node z48 15 31 5 448 1179 [9,13,6] [])])])])]),
  (4,0,5,row58 z21 556 [(5,0,4,.node z4 5 31 3 130 556 [1,5] [(5,0,4,row111 z23 556 [(1,0,32,.node z23 15 31 5 194 556 [7,4,17] [])])])])]),
  (12,0,2,.node z32 15 31 7 178 0 [40,56,19,5] [])])]),
  (5,0,3,.boundary),
  (19,0,0,.node z0 5 31 5 470 0 [2,4,9,5,2,6] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6993 : Good 21 s6993 :=
  sound (known := [(17,s7033),(20,s7147)]) (table := divisorTable) (t := t6993) (by decide +kernel) (add_proven n7033 (add_proven n7147 none_proven))

private def s6955 : State := (75181,0,2361183241434822606848,{23,383,5503,8191,13183,75181})
private def t6955 : Trace :=
  .node z13 5 19 3 82 0 [3,2,1] [(12,0,1,.node z0 5 31 4 42 1125 [3,6,3] [(8,0,1,.full),
  (17,0,0,.full),
  (5,0,4,row47 z32 1125 [(1,0,32,.full),
  (19,0,0,.full),
  (12,0,1,row3 z21 1125 [(5,0,4,.node z21 40 31 5 96 1180 [2,29] [])])]),
  (19,0,0,.node z9 5 31 13 162 1125 [1826,2041,2797] [(7,0,4,.node z3 15 31 8 210 1125 [80,90,8,65] [(1,0,32,row47 z8 1125 [(12,0,1,row3 z21 1125 [(1,0,16,.node z21 5 31 3 72 1125 [4,1] [(5,0,4,row0 z55 1180 [(1,0,64,.full),
  (5,0,16,row0 z55 1129 [])])]),
  (5,0,4,.node z21 40 31 7 192 1180 [7,115] [])]),
  (1,0,32,.node z8 15 31 5 18 1125 [3,26] [])])])])]),
  (8,0,2,.node z0 5 31 3 42 0 [1,3,2] [(17,0,0,.full),
  (5,0,4,.node z0 15 31 3 18 0 [3,4] [(1,0,32,row1 z79 0 [(19,0,0,.full),
  (4,0,3,.full),
  (5,0,8,.full),
  (7,0,8,.full)]),
  (19,0,0,row0 z5 1181 [(1,0,64,.full),
  (4,0,3,.full),
  (5,0,8,.full),
  (7,0,8,.full),
  (5,0,64,row1 z5 1182 [])])]),
  (19,0,0,.node z9 5 31 3 162 0 [1,2,3] [(7,0,4,.node z3 5 31 4 146 0 [3,5,4] [(1,0,32,.node z71 5 31 4 80 0 [7,5] [(4,0,3,row33 z8 556 [(1,0,8,row87 z8 556 [])])])])])]),
  (17,0,0,.boundary),
  (5,0,8,.node 281888 5 19 4 100 0 [2,3,6] [(5,0,3,.node z16 5 19 3 8 0 [3] [(1,0,8,.node z16 40 19 2 8 0 [3] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6955 : Good 22 s6955 :=
  sound (known := [(21,s6993)]) (table := divisorTable) (t := t6955) (by decide +kernel) (add_proven n6993 none_proven)

private def s7190 : State := (94207,0,37778931862957161709568,{37,383,5503,16381,52321,94207})
private def t7190 : Trace :=
  .node z0 5 31 7 38 1126 [29,39,37] [(8,0,2,.full),
  (17,0,0,.full),
  (1,0,5,.node z95 5 31 3 14 1125 [2,2,3] [(19,0,0,.full),
  (12,0,1,.full),
  (5,0,4,.full),
  (7,0,4,.node z95 5 31 6 6 0 [29,22] [])]),
  (19,0,0,.node z43 5 31 5 182 1125 [9,3,3,8,4] [(6,0,3,.full),
  (1,0,64,.full),
  (12,0,2,.node z5 5 31 3 152 1183 [2,3,1] [(5,0,8,.full),
  (7,0,8,.node z11 5 31 2 192 1184 [2,1] [(1,0,9,.full),
  (5,0,16,row9 z55 1185 [(11,0,4,.full),
  (5,0,16,row2 495584438 383 [(5,0,16,.node 4965146624 5 57 3 130 1186 [3,2] [(1,0,10,.full),
  (31,0,0,.full),
  (19,0,2,.full),
  (13,0,5,.node 4965146624 15 57 2 32 1187 [3] [])]),
  (1,0,17,.node 495584438 15 31 7 66 1127 [101,8] [])])]),
  (11,0,4,.node z11 5 31 3 96 383 [4,1] [])]),
  (1,0,17,.node 26788352 15 31 5 36 0 [19,9] [(5,0,8,row0 z55 0 [(9,0,4,.full),
  (11,0,2,.node z52 5 56 2 20 81 [1,2] [(5,0,4,.full),
  (31,0,0,row14 3569314304 147 [(19,0,1,row96 6857818112 0 [(9,0,4,.full),
  (17,0,1,.full)]),
  (9,0,8,.node 6857818112 5 57 1 4 147 [1] [(17,0,2,.node 6857818112 5 57 2 132 1188 [1,1] [])])]),
  (19,0,1,.node z52 40 56 6 14 1108 [20,1,41] [])]),
  (5,0,8,row0 z55 81 [])]),
  (9,0,4,row5 z11 1189 [(11,0,2,row0 z55 1189 [(5,0,4,.node z1 5 56 2 26 1189 [1,1,1] [(31,0,0,.node z1 5 56 2 26 0 [1,1,1] [])])])])]),
  (5,0,32,.node z5 15 31 7 88 1184 [39,59,19] [])]),
  (5,0,16,.node 6971318 5 31 6 84 1183 [18,13,19] [(1,0,17,.node z5 40 31 5 10 0 [18,13] [(5,0,8,row1 z11 0 [(16,0,1,row0 z56 0 [(11,0,2,.node z1 5 56 3 10 93 [3,3] [(1,0,16,.full),
  (31,0,0,row25 z52 93 [(19,0,1,.node z52 15 56 3 4 93 [7] [])])]),
  (1,0,32,row0 z56 0 [])]),
  (11,0,4,row0 33722384 0 [(4,0,3,row0 33722384 0 [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7190 : Good 21 s7190 :=
  sound (known := []) (table := divisorTable) (t := t7190) (by decide +kernel) none_proven

private def s7271 : State := (524287,0,20282409603651670423947251286016,{37,5503,16381,52321,131071,281887,524287})
private def t7271 : Trace :=
  .node z95 5 31 14 186 0 [2442,2804,4322,1007,4217] [(1,0,64,.full),
  (5,0,8,.full),
  (5,0,16,.node z11 15 31 5 130 0 [10,19] [(7,0,8,.full),
  (5,0,32,row1 61948064 1190 [(1,0,17,.full),
  (9,0,8,.full),
  (11,0,4,.full),
  (3,0,32,.full),
  (5,0,9,.full)]),
  (1,0,17,row0 z6 0 [(9,0,4,.full),
  (11,0,2,.full),
  (3,0,16,.full)]),
  (9,0,8,row0 z6 1191 [(11,0,4,.node 1335016832 5 31 4 70 1191 [3,3,4] [(3,0,16,.full),
  (7,0,5,.node 1335016832 5 31 5 18 224 [9,10] [])]),
  (3,0,32,row59 1335016832 1192 [(5,0,64,.node 1335016832 15 31 4 70 0 [3,5,6] [(7,0,9,row88 z1 224 [(31,0,0,.node z1 5 56 3 18 224 [3,3] [])])]),
  (7,0,9,.node 1335016832 5 31 5 18 224 [9,10] [])])]),
  (11,0,4,row21 z6 0 [(3,0,32,row111 61948064 1193 [(5,0,5,.full)])])]),
  (7,0,8,.node z5 5 31 6 26 0 [22,21,8] [(5,0,32,.node 20859638 5 31 7 88 383 [69,25,8] [(1,0,17,row19 z11 0 [(11,0,2,row3 z7 0 [(9,0,2,.node z107 5 31 3 66 0 [1,4] [(5,0,2,.node z12 5 31 3 2 0 [3] [(3,0,16,row8 z1 0 [(31,0,0,.node z1 15 56 5 34 0 [25,3] [])])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7271 : Good 19 s7271 :=
  sound (known := []) (table := divisorTable) (t := t7271) (by decide +kernel) none_proven

private def s7368 : State := (38508241,0,5316911983139663491615228241121378304,{16381,131071,407221,1048573,25100287,38508241})
private def t7368 : Trace :=
  row3 z7 0 [(1,0,16,.full),
  (9,0,2,.node z42 5 31 4 40 184 [6,3] [(3,0,32,row22 z1 1194 [(11,0,2,row10 427002166784 1195 [(11,0,2,.full),
  (31,0,0,.full),
  (7,0,8,.full),
  (9,0,32,row10 427002166784 1196 [])]),
  (11,0,4,.node z1 5 56 2 18 1194 [1,2] [(31,0,0,row96 4929054848 1197 [(7,0,8,.node 13341374402 5 58 3 130 1198 [3,1] [(1,0,3,.node 106730995208 15 61 5 96 1199 [25,4] [(3,0,32,row10 157729755104 1200 [(5,0,16,.full)])])])])]),
  (31,0,0,.node z1 5 56 2 34 1194 [1,2] [])]),
  (11,0,2,row134 z25 93 [(11,0,2,row25 z1 93 [(31,0,0,row25 z1 93 [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7368 : Good 13 s7368 :=
  sound (known := []) (table := divisorTable) (t := t7368) (by decide +kernel) none_proven

private def s7308 : State := (1048573,0,2535301200456458802993406410752,{23,383,16381,52321,131071,407221,1048573})
private def t7308 : Trace :=
  .node 4813532 15 31 10 62 0 [215,166,121,444,44] [(12,0,2,.full),
  (5,0,8,.full),
  (5,0,16,.node 25100288 15 31 9 154 1201 [78,124,191,95] [(2,0,9,row4 z1 1202 [(1,0,32,.full),
  (16,0,1,.full),
  (11,0,2,.full),
  (3,0,16,.full),
  (4,0,3,.full),
  (11,0,4,.full),
  (11,0,8,row14 z1 1203 [(31,0,0,row14 z1 1204 [])]),
  (31,0,0,row14 z1 1205 [])]),
  (7,0,8,.node z6 15 31 7 150 184 [77,26,4,14] [(11,0,3,.node z107 40 31 6 12 1206 [43,17] [(11,0,1,.full),
  (3,0,8,.full),
  (5,0,16,.full)]),
  (16,0,2,.node z56 15 31 8 90 184 [111,25,10,94] [(11,0,2,.full),
  (3,0,16,.full),
  (2,0,5,.full),
  (1,0,64,.full)]),
  (11,0,4,.node 37464332 5 31 3 74 1207 [3,1,2] [(3,0,16,.node 854004334592 5 61 2 18 1208 [1,1] [(2,0,5,.full),
  (4,0,5,.full),
  (5,0,16,.full),
  (11,0,4,.full),
  (5,0,64,.full),
  (11,0,8,.full),
  (31,0,0,.full),
  (2,0,65,.full),
  (19,0,3,.full),
  (7,0,7,.full),
  (21,0,4,.node 854004334592 15 61 7 14 1209 [89,4,25] [])]),
  (2,0,5,.node z107 15 31 2 68 1210 [2,1] [(5,0,8,.full)])]),
  (3,0,32,row76 100382768 1211 [(2,0,9,.node z17 5 31 3 72 1210 [3,2] [(4,0,3,.full),
  (5,0,8,.full),
  (5,0,16,.node z25 5 31 4 32 0 [5] [(11,0,4,.node z25 40 31 3 18 0 [1,6] [])])]),
  (4,0,6,.node 100382768 5 31 7 54 184 [50,11,43,9] [])])]),
  (11,0,3,row94 26788352 1212 [(9,0,2,.node 26788352 15 31 3 18 1213 [4,3] [])]),
  (16,0,2,.node 26788352 5 31 7 198 0 [21,39,30,20] [(9,0,4,.node z11 5 31 4 98 1189 [4,5,4] [(11,0,2,row94 z6 1214 [(3,0,8,.node z6 15 31 6 150 1214 [31,2,25,2] [])])])])]),
  (2,0,9,.node 9627062 5 31 3 14 0 [3,2,1] [(1,0,32,row48 25100288 1215 [(1,0,32,.node z11 5 31 4 74 184 [2,4,7] [(16,0,1,row39 z56 184 [(11,0,1,.node z7 5 31 3 20 184 [2,3] [(1,0,8,.full),
  (1,0,16,.full),
  (9,0,1,.full)]),
  (1,0,16,.boundary),
  (1,0,32,row30 z7 184 [(9,0,2,.node z12 5 31 3 28 184 [2,1,3] [(3,0,32,.node z12 5 31 10 28 0 [257,98,473] [])])])]),
  (11,0,2,row2 38508242 184 [(1,0,16,.node 38508242 15 31 5 28 184 [25,3,1] [])])]),
  (16,0,1,row73 z11 1216 [(11,0,1,.node z11 5 31 4 34 1216 [5,7] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7308 : Good 18 s7308 :=
  sound (known := [(13,s7368)]) (table := divisorTable) (t := t7308) (by decide +kernel) (add_proven n7368 none_proven)

private def s7406 : State := (4194271,0,166153499473114484112975882535043072,{23,16381,52321,407221,524287,1568767,4194271})
private def t7406 : Trace :=
  .node 4813532 5 31 4 172 0 [2,6,3,2] [(2,0,5,.node 9627062 5 31 3 58 0 [2,2,1,1] [(1,0,32,.node z5 15 31 7 114 184 [31,15,24,53] [(5,0,4,.node 19254122 5 31 5 26 1215 [11,6,9] [(1,0,16,.node z11 40 31 6 92 184 [1,16,25,21] [(11,0,1,.node z6 15 31 4 38 184 [1,6,8] [(3,0,4,.node 38508242 5 31 5 20 184 [21,3] [(1,0,8,row20 z55 184 [(5,0,2,.full)])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7406 : Good 17 s7406 :=
  sound (known := []) (table := divisorTable) (t := t7406) (by decide +kernel) none_proven

private def s7268 : State := (131071,0,1208925819614629174706176,{23,37,383,5503,16381,52321,131071})
private def t7268 : Trace :=
  .node z0 5 31 3 206 0 [1,1,2,2,1] [(5,0,5,row54 z0 0 [(1,0,3,.full),
  (19,0,0,.boundary)]),
  (1,0,10,row136 z0 0 [(19,0,0,.node z32 15 31 6 188 0 [4,3,35,14,4] [(1,0,64,.boundary),
  (12,0,2,.node z4 5 31 5 78 0 [11,3,8,4] [(5,0,4,.node z5 5 31 4 78 0 [3,5,2,3] [(5,0,4,.full),
  (2,0,5,row5 z11 1217 [(5,0,4,row2 z55 1218 [(11,0,1,.full),
  (5,0,4,row0 z42 1217 [(11,0,2,row0 z42 1219 [])])]),
  (11,0,1,row3 z11 1217 [])]),
  (5,0,16,.node z11 5 31 4 42 184 [5,3,4] [(11,0,2,.node 37464332 5 31 3 22 184 [1,2,3] [(2,0,5,.node 37464332 15 31 6 6 1210 [25,34] [])])])]),
  (5,0,8,.boundary)])])]),
  (19,0,0,.node 906944 15 31 6 458 0 [10,13,13,5,20] [(6,0,6,row110 z3 0 [(1,0,32,row140 z43 0 [(5,0,8,.node z43 15 31 5 26 0 [18,2,9] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7268 : Good 21 s7268 :=
  sound (known := [(19,s7271),(18,s7308),(17,s7406)]) (table := divisorTable) (t := t7268) (by decide +kernel) (add_proven n7271 (add_proven n7308 (add_proven n7406 none_proven)))

private def s7188 : State := (26161,0,4611686018427387904,{23,37,383,5503,16381,26161})
private def t7188 : Trace :=
  .node z40 15 17 4 14 11 [5,6,2] [(1,0,32,.node 281888 5 19 7 76 1220 [70,13,12] [(12,0,1,.boundary),
  (8,0,4,row20 z0 358 [(17,0,0,.full),
  (1,0,6,.node z43 5 31 4 14 0 [6,2,5] [(19,0,0,.full),
  (5,0,4,row1 z11 0 [(11,0,2,row1 z11 0 [])])]),
  (19,0,0,.node z43 5 31 5 166 0 [16,4,5,2] [(1,0,64,.node z95 40 31 8 116 0 [139,41,63,6] [(5,0,16,.full),
  (4,0,5,.full),
  (2,0,17,row3 9627062 0 [(1,0,9,.full),
  (1,0,32,row18 z11 1221 [(1,0,32,.full),
  (11,0,4,.full)])]),
  (7,0,16,.node 7255478 15 31 5 146 383 [17,10,2] [(1,0,18,row60 z11 1222 [(11,0,4,row6 z107 0 [(5,0,8,row47 z107 0 [])])])])]),
  (5,0,16,row123 z71 0 [(4,0,5,.node 7255478 5 31 4 20 556 [5,7] [(1,0,5,row6 z11 1128 [(5,0,2,.full),
  (11,0,1,row5 z11 106 [])])])])])]),
  (17,0,0,.boundary),
  (5,0,5,.node z36 5 19 2 16 0 [1] [(1,0,3,row121 z36 0 [])])]),
  (12,0,1,row11 z2 0 [(8,0,2,.node z2 15 19 4 2 1125 [13] [(17,0,0,row49 z0 1125 [(1,0,3,row35 z0 1125 [(19,0,0,.full)]),
  (19,0,0,.node z0 40 31 8 410 1125 [32,7,13,39,159] [])])]),
  (17,0,0,.node z2 5 19 3 6 0 [4,1] [])]),
  (8,0,4,row37 z2 0 [(17,0,0,row37 z2 0 [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7188 : Good 23 s7188 :=
  sound (known := [(21,s7190),(21,s7268)]) (table := divisorTable) (t := t7188) (by decide +kernel) (add_proven n7190 (add_proven n7268 none_proven))

private def s7436 : State := (524287,0,2658455991569831745807614120560689152,{103,5503,16381,75181,94207,98047,131071,524287})
private def t7436 : Trace :=
  .node z91 5 31 7 282 1125 [15,15,51,22] [(1,0,128,.full),
  (5,0,8,.node z11 15 31 4 322 1125 [7,6,1] [(5,0,32,.full),
  (3,0,3,.full),
  (1,0,128,.full),
  (5,0,64,.node z1 5 56 5 140 1223 [12,9,3] [(5,0,3,.full),
  (11,0,4,.full),
  (19,0,1,.full),
  (9,0,32,.full),
  (5,0,9,.full),
  (1,0,10,.node 4294148102 5 56 5 50 1224 [5,3,15] [(9,0,16,.full),
  (31,0,0,.full),
  (1,0,10,.node z112 5 59 3 64 1225 [5] [(13,0,4,.full)])]),
  (9,0,64,.node 4294148102 40 56 7 114 1226 [87,24,7,6] [(31,0,0,.full),
  (19,0,2,.node 27648641024 5 59 4 292 1227 [5,5,1] [(1,0,18,.full),
  (1,0,12,.node 68718952448 5 60 2 72 1228 [1,1] [(11,0,5,.full),
  (15,0,3,.full),
  (19,0,4,.node 369300078464 5 61 2 18 1229 [1,1] [(7,0,16,.full)])]),
  (11,0,17,.node 27648641024 40 59 6 66 1230 [53,8] [])]),
  (1,0,36,.node 4643299328 5 57 4 138 1231 [1,9,2] [(13,0,3,.full)])]),
  (31,0,0,.node 4294148102 5 56 3 146 1232 [3,1,2] [(19,0,2,.node 4294148102 5 56 4 106 1233 [2,4,1,5] [(1,0,18,.node 18473427458 5 59 5 272 1234 [19,3] [(1,0,6,.node 18473427458 40 59 9 100 1235 [433,15,50] [])])]),
  (1,0,36,.node 4294148102 15 56 6 298 1236 [33,11,14,2] [])])]),
  (5,0,3,.node z7 15 31 4 66 1237 [3,9] [(11,0,1,.full),
  (9,0,8,.full)]),
  (11,0,4,row1 z7 0 [(19,0,1,row18 z7 0 [(9,0,8,.full)]),
  (9,0,16,.node z106 5 31 3 322 621 [3,1,2] [(1,0,17,row15 z12 0 [(3,0,32,.node z12 5 31 4 18 0 [5,5] [])])])])]),
  (5,0,64,.node z5 5 31 4 266 0 [5,4,3] [(3,0,3,row0 z60 0 [(7,0,2,.full),
  (5,0,16,.full),
  (11,0,1,.full),
  (3,0,32,.full),
  (5,0,64,row0 z60 0 [])]),
  (7,0,8,.node z99 15 31 5 138 650 [6,13,10] [(5,0,32,.node z11 15 31 5 66 650 [11,18] [(5,0,3,row0 z6 650 [(11,0,1,.full),
  (3,0,8,.full)]),
  (11,0,4,row21 z6 0 [(3,0,16,.node z20 5 31 3 258 621 [4,1] [(19,0,1,.full)])])]),
  (5,0,3,row34 z11 650 [(11,0,1,.node z11 15 31 3 16 0 [7] [])])]),
  (5,0,64,.node z5 15 31 7 138 0 [51,38,29] [])]),
  (3,0,3,.node z79 5 31 4 226 0 [4,2,5,1] [(7,0,2,.node z5 5 31 3 82 650 [3,1,1] [(5,0,16,row43 z11 650 [(11,0,1,row19 z11 0 [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7436 : Good 18 s7436 :=
  sound (known := []) (table := divisorTable) (t := t7436) (by decide +kernel) none_proven

private def s6810 : State := (8191,0,1152921504606846976,{23,37,103,127,383,5503,8191})
private def t6810 : Trace :=
  .node z30 5 17 4 174 0 [2,7,1,3,1] [(1,0,10,.boundary),
  (7,0,4,.node 94208 15 17 3 84 11 [1,4,2] [(1,0,32,.full),
  (3,0,6,.node z2 5 19 2 18 0 [1,2] [(1,0,32,.boundary),
  (12,0,1,row31 z2 0 [(8,0,1,.node z13 15 19 3 20 1125 [5,1] [(17,0,0,.node z9 15 31 3 144 1125 [3,4] [(5,0,2,.full),
  (19,0,0,.full),
  (7,0,2,.full)]),
  (5,0,2,row3 z0 1125 [(1,0,32,row3 z0 1125 [(19,0,0,.node z3 5 31 3 136 1125 [3,1] [(1,0,64,.full)])]),
  (19,0,0,.node z0 5 31 3 136 1125 [1,4] [])])]),
  (17,0,0,.node z13 5 19 4 10 0 [3,5] [(5,0,4,.node z16 15 19 5 82 1125 [13,5,5] [(1,0,64,row76 z0 1125 [(19,0,0,.node z0 5 31 5 338 1125 [8,3,3,12] [])])])])]),
  (8,0,2,row31 z2 0 [(17,0,0,.node z13 5 19 3 8 0 [3] [(5,0,4,.node z16 15 19 2 82 0 [1,1,1] [(1,0,64,row76 z0 0 [(19,0,0,.node z0 5 31 4 338 0 [3,2,2,6] [])])])])]),
  (17,0,0,.node z2 5 19 3 18 0 [2,3] [])]),
  (12,0,1,row101 z40 0 [(8,0,4,.node z40 15 17 5 26 0 [9,3,14] [])])]),
  (1,0,64,.node 37592 5 17 8 46 11 [69,19,31,88] [(1,0,12,.boundary),
  (3,0,10,row28 z40 0 [(1,0,32,.node z2 5 19 2 6 0 [1,1] [(12,0,1,row11 z2 0 [(8,0,2,.node z29 5 19 2 16 0 [1] [(17,0,0,.node z0 5 31 4 146 1125 [2,7,3] [(11,0,1,.full),
  (19,0,0,.boundary)]),
  (11,0,1,row3 z0 1125 [(19,0,0,.node z0 5 31 3 136 1125 [3,3] [])])]),
  (17,0,0,.node z29 5 19 2 36 0 [1,1] [(11,0,1,.node z29 40 19 4 90 1125 [6,1,6,2] [])])]),
  (8,0,4,row37 z2 0 [(17,0,0,row97 z29 0 [(11,0,2,.node z29 15 19 3 82 0 [2,3,1] [])])]),
  (17,0,0,.node z2 5 19 3 6 0 [2,3] [])]),
  (12,0,1,.node z40 15 17 2 6 0 [2,1] [(8,0,2,row11 z2 0 [(17,0,0,.node z2 5 19 7 2 0 [75] [])])]),
  (8,0,4,.node z40 15 17 1 4 0 [1] [])])]),
  (1,0,12,.node z30 15 17 9 110 11 [94,24,120,43,219] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6810 : Good 25 s6810 :=
  sound (known := [(24,s6811),(22,s6955),(23,s7188),(18,s7436)]) (table := divisorTable) (t := t6810) (by decide +kernel) (add_proven n6811 (add_proven n6955 (add_proven n7188 (add_proven n7436 none_proven))))

private def s7542 : State := (150343,0,75557863725914323419136,{23,383,5503,13183,131071,150343})
private def t7542 : Trace :=
  .node z0 5 31 3 102 0 [1,2,1,3] [(5,0,3,.node z38 5 31 4 8 0 [11] [(19,0,0,.full),
  (3,0,8,.full)]),
  (19,0,0,.node z38 5 31 6 38 0 [17,24,9] [(1,0,64,.node z32 5 31 10 38 0 [510,61,253] [(3,0,32,.node z4 5 31 6 134 0 [16,12,23] [(12,0,2,.full),
  (4,0,5,.full),
  (5,0,16,.node z88 5 31 5 132 1238 [15,9] [(3,0,32,row33 z6 1141 [(11,0,3,.node z6 15 31 5 10 1239 [9,12] [(3,0,8,.full)]),
  (16,0,2,row0 z56 1141 [(3,0,16,.full),
  (1,0,64,row2 z25 1240 [(11,0,8,row2 z25 1241 [])])]),
  (3,0,32,row2 33722384 1130 [(4,0,6,row16 z17 1138 [(5,0,16,row3 z17 1242 [])])])])])]),
  (12,0,2,row47 z71 0 [(4,0,3,.node z4 5 31 5 36 556 [9,12] [(5,0,2,.full)])])]),
  (3,0,32,.node z32 5 31 7 230 0 [57,7,29,8,13] [(12,0,2,.node z71 5 31 5 112 0 [14,4,7] [(4,0,3,.node z88 5 31 3 44 556 [1,3,1] [(5,0,2,.full),
  (3,0,8,row41 z5 556 [(5,0,4,.node z5 15 31 3 12 106 [3,4] [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7542 : Good 21 s7542 :=
  sound (known := []) (table := divisorTable) (t := t7542) (by decide +kernel) none_proven

private def s6788 : State := (5503,0,140737488355328,{23,37,103,127,383,5503})
private def t6788 : Trace :=
  .node 9398 5 17 4 46 0 [1,3,7,2] [(1,0,6,row113 15242 0 [(13,0,0,.node 2991104 5 31 6 42 1127 [5,9,38] [(1,0,16,.full),
  (1,0,32,.full),
  (12,0,1,.full),
  (8,0,4,.full),
  (17,0,0,.full),
  (5,0,16,.full),
  (5,0,32,.full),
  (5,0,5,.full),
  (19,0,0,.full),
  (7,0,32,.full),
  (1,0,10,.full),
  (12,0,4,.full),
  (4,0,9,row0 25100288 1243 [(9,0,4,.full),
  (16,0,2,row0 z56 1244 [(1,0,16,row2 z56 1245 [])])]),
  (10,0,3,row94 3901952 0 [(9,0,4,.full)])]),
  (1,0,16,.node 15242 15 17 3 10 0 [3,4] [])]),
  (13,0,0,.boundary),
  (1,0,10,.node 13184 5 17 5 42 0 [4,5,17] [(7,0,2,.node 18794 5 17 3 6 0 [3,3] [(1,0,8,.node z2 15 19 8 38 0 [71,15,156] [(12,0,1,row114 z59 1125 [(8,0,1,.full),
  (17,0,0,.node z4 15 31 7 66 1246 [91,24] [(3,0,8,.full),
  (19,0,0,.full),
  (12,0,1,.full),
  (5,0,32,.full)]),
  (3,0,8,row55 z38 1125 [(19,0,0,.full),
  (3,0,16,row1 z88 1125 [(12,0,1,.full),
  (3,0,16,row1 z88 0 [])])])]),
  (8,0,2,row7 z59 0 [(17,0,0,.node z71 40 31 6 66 1247 [23,39] [(3,0,8,.full),
  (19,0,0,.full),
  (4,0,3,row0 z7 1248 [(5,0,8,.full),
  (9,0,8,row0 z7 106 [])])]),
  (3,0,8,row1 z38 0 [(19,0,0,.full),
  (3,0,16,row6 z71 0 [(4,0,3,row0 z88 556 [(3,0,4,row0 z88 556 [])])])])]),
  (17,0,0,.node z59 15 19 7 70 0 [87,19,7] [(3,0,16,.boundary)])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n6788 : Good 26 s6788 :=
  sound (known := [(25,s6810),(21,s7542)]) (table := divisorTable) (t := t6788) (by decide +kernel) (add_proven n6810 (add_proven n7542 none_proven))

private def s7589 : State := (18793,0,73786976294838206464,{383,8191,13183,15823,18793})
private def t7589 : Trace :=
  .node z59 15 19 3 6 0 [1,6] [(8,0,1,row1 z0 0 [(3,0,4,.full),
  (17,0,0,.full),
  (3,0,8,.full),
  (5,0,1,row0 z0 0 [(1,0,16,.full),
  (19,0,0,.full)]),
  (19,0,0,row9 z9 0 [(7,0,1,row9 z3 0 [(1,0,16,.node z3 40 31 6 32 966 [61] [])])])]),
  (3,0,8,row69 z0 0 [(17,0,0,.full),
  (3,0,8,row1 z32 175 [(5,0,2,.full),
  (19,0,0,.full),
  (3,0,8,.full),
  (7,0,2,.full),
  (3,0,16,.full),
  (12,0,1,.full)]),
  (5,0,2,.node z0 5 31 4 18 0 [5,7] [(1,0,16,.node 1012664 5 31 9 2 175 [375] [(19,0,0,.full),
  (3,0,8,.node z32 15 31 6 34 966 [48,7] [(12,0,1,.full)])]),
  (19,0,0,.node z3 15 31 3 66 1249 [6,1] [(3,0,8,row1 z5 966 [(1,0,16,.full),
  (12,0,1,.full),
  (5,0,16,.node z5 5 31 3 34 966 [5,1] [])]),
  (1,0,32,row99 z32 1249 [(12,0,1,.full)])])]),
  (19,0,0,.node 1012664 5 31 4 70 0 [3,6,4] [(3,0,16,.node 1012664 15 31 6 38 0 [13,27,19] [])])]),
  (17,0,0,row26 z0 0 [(3,0,16,.node z32 15 31 4 34 0 [3,11] [(5,0,2,.full),
  (19,0,0,.full),
  (7,0,2,.full),
  (3,0,32,.full),
  (12,0,1,.full)]),
  (5,0,2,row20 z0 0 [(1,0,32,.node z0 15 31 5 34 966 [21,8] [(19,0,0,.full)]),
  (19,0,0,.node z3 15 31 5 162 966 [19,7,2] [(1,0,64,.node z32 15 31 6 34 966 [11,46] [(12,0,1,.full)])])]),
  (19,0,0,.node z0 5 31 5 198 0 [5,11,2,8] [])]),
  (3,0,16,row69 z0 0 [(5,0,2,row15 z0 0 [(1,0,16,.node z0 15 31 3 18 0 [3,4] [(19,0,0,row18 z32 0 [(1,0,32,.full),
  (3,0,8,.full),
  (12,0,1,.full)])]),
  (19,0,0,.node z3 5 31 5 18 0 [11,14] [(1,0,32,row21 z38 0 [(3,0,8,row18 z32 0 [(12,0,1,row5 z55 1250 [(3,0,16,.full),
  (5,0,32,.full)])])])])]),
  (19,0,0,.node z0 5 31 5 102 0 [5,9,6,7] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7589 : Good 22 s7589 :=
  sound (known := []) (table := divisorTable) (t := t7589) (by decide +kernel) none_proven

private def s7668 : State := (150343,0,9671406556917033397649408,{23,43,383,13183,16381,131071,150343})
private def t7668 : Trace :=
  .node z38 5 31 3 76 0 [1,3,1] [(4,0,6,.full),
  (5,0,5,.full),
  (19,0,0,.node z4 5 31 6 302 0 [7,28,6,5,7] [(1,0,128,.full),
  (3,0,64,.full),
  (12,0,4,.node z5 15 31 6 310 0 [7,4,26,10,13] [(5,0,16,.full),
  (3,0,6,.full),
  (2,0,17,.node z11 5 31 4 66 1218 [2,9] [(5,0,16,.full),
  (11,0,4,row1 z55 1218 [(5,0,16,row8 z1 1251 [(5,0,5,.full),
  (9,0,3,.full),
  (31,0,0,row8 z1 1252 [])])])]),
  (5,0,64,.node z11 15 31 5 166 1138 [6,4,9,11] [(11,0,8,.node z55 15 31 6 22 1253 [18,12,29] [(5,0,32,row2 z7 1254 [(16,0,3,row0 z7 11 [(9,0,2,.full)]),
  (9,0,8,.node 290236928 5 31 3 258 1138 [2,3] [(5,0,10,row0 z12 184 [(3,0,32,.node z12 5 31 2 64 1242 [1] [])]),
  (9,0,6,.node 290236928 15 31 8 66 1255 [79,149] [])])])])])]),
  (5,0,32,.node z89 5 31 3 424 0 [2,1,2,1] [(8,0,6,.node 4216064 5 31 5 232 0 [7,10,5,5] []),
  (3,0,10,.node z89 5 31 7 108 0 [32,23,35,18] [])])]),
  (3,0,64,.node z38 5 31 7 204 0 [21,56,21,10] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7668 : Good 20 s7668 :=
  sound (known := []) (table := divisorTable) (t := t7668) (by decide +kernel) none_proven

private def s7710 : State := (126583,0,2361183241434822606848,{103,16381,18793,98047,126583})
private def t7710 : Trace :=
  row97 z29 0 [(17,0,0,row81 z0 0 [(3,0,4,.full),
  (11,0,1,.full),
  (19,0,0,.node 1012664 15 31 5 196 1249 [1,5,21] [(3,0,16,.node z3 5 31 3 100 0 [1,3,1] [(1,0,32,.node z20 15 31 5 98 1256 [2,17,10] [(5,0,16,.full),
  (11,0,2,row18 208608578 1256 [(19,0,1,.full),
  (9,0,8,.full),
  (7,0,16,.full),
  (1,0,17,.node 208608578 40 31 3 18 1257 [1,6] [])]),
  (19,0,1,row34 z7 957 [(9,0,8,row6 z12 1258 [(7,0,8,.full),
  (3,0,64,row0 z25 1259 [(11,0,16,.node z25 15 31 1 4 1260 [1] [])])])])])])])]),
  (3,0,4,row54 z0 0 [(11,0,1,row0 z11 175 [(19,0,0,.full),
  (3,0,4,.full),
  (3,0,8,.full),
  (11,0,1,row0 z11 0 [])]),
  (19,0,0,.node 1012664 5 31 6 96 0 [23,27] [(3,0,8,row47 z3 0 [(1,0,16,row0 z38 0 [(3,0,8,.node z88 5 31 3 22 0 [2,3,1] [(3,0,32,row24 z11 0 [(11,0,2,.node z11 5 31 5 10 0 [17,7] [])])])])])])]),
  (11,0,1,row5 z0 0 [(19,0,0,.node z0 5 31 3 80 0 [3,3] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7710 : Good 20 s7710 :=
  sound (known := []) (table := divisorTable) (t := t7710) (by decide +kernel) none_proven

private def s7708 : State := (18793,0,1152921504606846976,{103,383,15823,16381,18793})
private def t7708 : Trace :=
  .node z2 5 19 2 34 0 [1,2] [(8,0,2,row11 z59 0 [(3,0,2,.boundary),
  (17,0,0,row7 z29 0 [(3,0,8,row60 z0 0 [(11,0,1,row2 z4 0 [(19,0,0,.full),
  (3,0,16,.full),
  (5,0,8,.node z4 15 31 3 68 0 [4,3] [])]),
  (19,0,0,.node z0 15 31 5 232 0 [1,4,11,13] [])]),
  (11,0,1,.node z29 15 19 1 32 0 [1] [])]),
  (3,0,8,.node z59 40 19 8 34 0 [211,35] [])]),
  (3,0,4,.node z2 15 19 8 54 0 [94,12,123,19] [(17,0,0,.node z59 40 19 7 102 0 [90,12,18,5] [(3,0,8,row123 z0 0 [(11,0,1,.node 1012664 5 31 6 50 0 [19,8,25] [(19,0,0,.node z32 5 31 4 150 175 [2,2,7,2] [(3,0,4,.full),
  (1,0,64,.full),
  (3,0,16,.full),
  (12,0,1,.node z5 5 31 4 138 175 [6,3,3] [(5,0,4,.full),
  (5,0,32,row66 z11 0 [(11,0,1,.node z11 15 31 3 36 0 [3,4] [])])])]),
  (3,0,4,row27 z38 0 [(3,0,8,.node z32 5 31 3 78 0 [1,1,3,2] [(12,0,1,.node z88 5 31 2 70 0 [1,1,1] [(5,0,2,.full),
  (3,0,16,.node z88 5 31 7 54 0 [55,20,11,27] [])])])])]),
  (19,0,0,.node z0 5 31 6 244 0 [10,15,4,12,15] [])])])]),
  (17,0,0,.node z2 15 19 6 38 0 [24,3,31] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7708 : Good 22 s7708 :=
  sound (known := [(20,s7710)]) (table := divisorTable) (t := t7708) (by decide +kernel) (add_proven n7710 none_proven)

private def s7580 : State := (8191,0,9007199254740992,{23,37,43,103,127,383,8191})
private def t7580 : Trace :=
  .node 15824 5 17 5 240 0 [5,5,2,14] [(1,0,18,.node z10 5 17 3 82 0 [1,1,3] [(7,0,4,.node z10 15 17 5 58 0 [4,5,2,19] [(4,0,3,.node 18794 5 17 4 38 0 [6,3,4] [(1,0,2,.node z2 15 19 7 6 0 [68,23] [(1,0,2,.full),
  (8,0,1,.full),
  (3,0,8,.full),
  (17,0,0,.full)]),
  (1,0,4,.boundary)]),
  (1,0,8,.node 18794 5 17 4 10 0 [5,6] [(1,0,8,.node z59 5 19 3 12 0 [1,3] [(12,0,1,row2 z0 1125 [(8,0,2,.full),
  (17,0,0,.full),
  (3,0,16,.full),
  (4,0,3,row0 z0 1261 [(19,0,0,row59 z3 1262 [(1,0,32,.full)])]),
  (19,0,0,.node z0 5 31 2 132 1125 [1,2] [])]),
  (8,0,4,row121 z59 0 [(17,0,0,.full),
  (3,0,16,.node z89 40 31 8 54 1138 [21,45,176,9] [(19,0,0,.full),
  (3,0,32,.full),
  (3,0,6,.full)])]),
  (17,0,0,.node 281888 5 19 2 8 0 [1] [(3,0,32,.boundary),
  (4,0,6,row6 z0 81 [(19,0,0,row100 z0 81 [])]),
  (5,0,5,row0 z0 0 [(19,0,0,.node z0 5 31 3 162 0 [1,1,3] [])])]),
  (3,0,32,.node 281888 5 19 2 72 0 [1,1] [(4,0,6,row5 z0 81 [(19,0,0,row70 z0 81 [])]),
  (5,0,5,row5 z0 0 [(19,0,0,row70 z0 0 [])])])])])]),
  (4,0,3,.node z10 5 17 5 52 0 [5,17,3] [(1,0,4,.node 18794 5 17 3 22 0 [1,3,2] [(1,0,4,.boundary)])]),
  (1,0,16,.node z10 5 17 5 50 0 [4,5,17] [])]),
  (7,0,8,.node 15824 15 17 8 102 0 [16,59,21,145] [(4,0,5,.node z10 5 17 3 74 0 [3,1,1] [(1,0,8,.node z10 5 17 6 42 0 [33,12,7] [])])]),
  (4,0,5,.node 15824 40 17 8 124 0 [28,58,19,137,12] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7580 : Good 26 s7580 :=
  sound (known := [(22,s7589),(20,s7668),(22,s7708)]) (table := divisorTable) (t := t7580) (by decide +kernel) (add_proven n7589 (add_proven n7668 (add_proven n7708 none_proven)))

private def s7930 : State := (11184127,0,21267647932558653966460912964485513216,{37,1471,262111,524287,4194271,10102783,11184127})
private def t7930 : Trace :=
  .node z22 5 31 6 242 0 [12,18,9,4,13] [(13,0,2,.node 19396214 5 31 6 240 0 [13,5,18,17] [(5,0,4,.node z102 5 31 5 88 0 [9,4,12] [(1,0,3,row50 z44 0 [(1,0,4,row2 z6 0 [(1,0,4,row0 80822264 1263 [(3,0,1,.full),
  (3,0,2,.full)]),
  (3,0,1,row9 80822264 383 [(3,0,1,row6 646578104 1020 [(3,0,32,row0 z17 1020 [(5,0,16,row23 z17 1264 [])])])])]),
  (1,0,8,row2 z6 0 [(3,0,1,row9 80822264 1265 [(3,0,1,.node 80822264 15 31 3 96 1266 [3,4] [])])])]),
  (1,0,16,row19 z44 0 [(1,0,16,row5 z6 0 [(3,0,4,.node z6 40 31 7 138 1267 [23,93,8] [])])])]),
  (1,0,3,.node z102 5 31 4 44 0 [5,2,6] [(1,0,8,row48 z44 0 [(1,0,8,.node z44 40 31 5 12 1267 [22,9] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7930 : Good 17 s7930 :=
  sound (known := []) (table := divisorTable) (t := t7930) (by decide +kernel) none_proven

private def s7851 : State := (524287,0,158456325028528675187087900672,{37,43,127,1471,4933,131071,262111,524287})
private def t7851 : Trace :=
  .node z4 5 31 5 314 0 [2,6,7,8,4] [(7,0,6,.full),
  (1,0,128,.full),
  (3,0,17,row21 z7 1268 [(5,0,8,.full),
  (5,0,6,.full),
  (7,0,5,.full),
  (11,0,3,.full),
  (13,0,4,.full),
  (5,0,32,.full),
  (1,0,10,.full),
  (9,0,8,.node 90166184 5 31 6 130 1269 [27,17] [(3,0,9,row8 z1 1270 [(3,0,16,.full),
  (3,0,32,.full),
  (31,0,0,row8 z1 186 [])])])]),
  (3,0,18,.node 19396214 5 31 4 148 0 [3,3,5] [(5,0,8,.full),
  (5,0,6,.full),
  (13,0,4,.node 54302432 15 31 3 10 0 [3,4] [(5,0,16,.full),
  (1,0,9,.full),
  (1,0,64,.full),
  (1,0,6,row99 54302432 0 [(5,0,8,.full)]),
  (5,0,32,row105 108604862 0 [(9,0,4,.node 310339424 5 31 3 132 0 [1,4] [(1,0,32,.full),
  (15,0,3,.full),
  (5,0,5,row15 z12 0 [(3,0,16,row109 z1 0 [(31,0,0,row109 z1 0 [])])])]),
  (1,0,64,.node z100 5 31 3 130 0 [3,1] [(15,0,3,row6 z100 627 [])])])]),
  (5,0,32,row57 54302432 0 [(1,0,17,row0 z7 0 [(1,0,5,.full),
  (5,0,8,.full),
  (9,0,4,.full)]),
  (1,0,10,row1 54302432 0 [(5,0,8,row1 108604862 0 [(1,0,32,.node 310339424 15 31 5 70 0 [20,3,5] [(5,0,5,row29 z1 0 [(31,0,0,row29 z1 0 [])])])])]),
  (5,0,32,.node z7 5 31 3 130 0 [3,3] [(9,0,8,.node 108604862 5 31 2 130 0 [2,1] [(1,0,32,.node 108604862 15 31 6 194 0 [46,9,3] [])])])]),
  (1,0,17,.node z82 5 31 5 40 0 [9,15] [(1,0,5,row92 z82 0 [])])]),
  (5,0,32,.node 10102784 15 31 8 406 332 [32,76,74,41,21] [(3,0,20,.node z22 5 31 4 98 0 [4,5,3] [(7,0,6,.node z5 5 31 4 18 0 [7,5] [(5,0,4,row3 19396214 0 [(1,0,3,row0 z6 0 [(3,0,1,.node z6 5 31 5 32 0 [11] [])])])]),
  (13,0,4,.node z5 5 31 6 162 0 [19,14,18] [(5,0,8,.node 19396214 5 31 5 84 0 [2,10,13] [(1,0,5,row33 z44 0 [(1,0,8,row0 z6 0 [(3,0,2,.node z6 15 31 2 66 1265 [1,2] [])])])])])]),
  (5,0,17,.node z70 15 31 5 106 1271 [1,15,9,5] [(5,0,6,row5 z5 782 [(5,0,4,.node z5 5 31 5 10 1272 [5,19] [])]),
  (7,0,5,row19 8096384 0 []),
  (11,0,3,.node z22 5 31 7 88 0 [48,25,34] [(13,0,1,.node z102 5 31 4 72 0 [5,7] [(5,0,2,row33 z44 208 [(1,0,8,row0 z6 208 [(1,0,8,.full),
  (3,0,2,.full)]),
  (1,0,16,row0 z6 1273 [(3,0,2,.full)])]),
  (1,0,16,row3 z44 208 [(1,0,16,row0 z6 208 [(3,0,4,row9 z6 1273 [])])])])])]),
  (5,0,12,.node 10102784 5 31 5 102 782 [6,5,9,5] [(11,0,4,.node 10102784 40 31 11 250 782 [535,131,787,403,17,161] [])]),
  (7,0,10,.node 8096384 5 31 9 106 0 [72,193,114,59] []),
  (11,0,16,.node z70 5 31 7 210 0 [17,47,27,14] [(11,0,6,.boundary)])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7851 : Good 20 s7851 :=
  sound (known := [(17,s7930)]) (table := divisorTable) (t := t7851) (by decide +kernel) (add_proven n7930 none_proven)

private def s7804 : State := (262111,0,302231454903657293676544,{37,43,127,1471,4933,131071,262111})
private def t7804 : Trace :=
  .node z58 5 31 3 114 0 [1,1,3,1] [(1,0,7,row3 z22 0 [(1,0,8,.full),
  (19,0,0,.full),
  (5,0,4,.full),
  (11,0,2,row6 z7 0 [(13,0,1,.full),
  (9,0,2,.node z7 5 31 3 48 0 [5,1] [])]),
  (13,0,1,row2 z44 332 [(1,0,16,row0 z7 1274 [(9,0,2,row0 z12 1274 [(3,0,16,row1 z12 1265 [])])])])]),
  (1,0,64,.node z4 5 31 4 56 0 [3,4,5] [(19,0,0,.full),
  (7,0,6,.full),
  (3,0,17,row1 z7 1268 [(5,0,8,.full),
  (5,0,6,.full),
  (7,0,5,.full),
  (11,0,3,.full),
  (13,0,4,.full),
  (1,0,10,.full),
  (9,0,8,.node z7 15 31 5 70 1269 [17,2,9] [])]),
  (3,0,18,.node z22 5 31 4 84 0 [3,3,5] [(5,0,8,.full),
  (5,0,6,.full),
  (13,0,4,.node 54302432 15 31 3 10 0 [3,4] [(1,0,32,.full),
  (1,0,6,row1 54302432 0 [(5,0,4,.full)]),
  (5,0,16,row105 108604862 0 [(9,0,4,row1 z12 0 [(1,0,16,.full),
  (15,0,3,.full),
  (3,0,32,.node z12 15 31 5 46 0 [20,4,3,3] [])]),
  (1,0,32,row1 z100 0 [(15,0,3,row5 z100 627 [])])])])]),
  (5,0,32,.node 5840672 40 31 9 188 0 [27,137,152,143,43] [(3,0,20,.node 5011928 5 31 6 44 0 [7,36,10] []),
  (5,0,17,row42 z70 0 [(5,0,6,row3 5978144 782 []),
  (7,0,5,row3 8096384 0 []),
  (11,0,3,row83 z22 0 [(13,0,1,.node z102 5 31 4 36 0 [5,7] [(1,0,8,row2 z44 208 [(1,0,8,row0 z6 208 [(3,0,2,row6 z6 1273 [])])])])])])])]),
  (19,0,0,.boundary),
  (7,0,6,.node 1460168 5 31 3 30 0 [1,1,1,3] [(3,0,5,row24 z4 0 [(5,0,2,row30 z22 0 [(13,0,1,.node z22 5 31 6 52 0 [22,15,19] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7804 : Good 21 s7804 :=
  sound (known := [(20,s7851)]) (table := divisorTable) (t := t7804) (by decide +kernel) (add_proven n7851 none_proven)

private def s7803 : State := (131071,0,9444732965739290427392,{37,43,127,1471,4933,8191,131071})
private def t7803 : Trace :=
  .node z0 5 31 4 70 0 [2,6,5] [(5,0,32,.boundary),
  (1,0,7,row19 z0 0 [(19,0,0,.node z9 5 31 8 86 0 [18,17,38,155] [(7,0,4,.node z8 5 31 3 46 0 [2,1,3,1] [(1,0,16,row3 z22 332 [(1,0,16,.full),
  (5,0,4,.full),
  (11,0,2,row9 z7 0 [(13,0,1,.full),
  (9,0,2,.node z7 5 31 3 96 0 [5,1] [])]),
  (13,0,1,row2 z44 332 [(1,0,32,row0 z7 1274 [(9,0,2,row5 z12 1274 [(3,0,32,row15 z12 1265 [])])])])]),
  (1,0,32,row69 z4 0 [(5,0,4,.node 10102784 5 31 3 82 0 [3,2,1] [(11,0,2,.node 10102784 15 31 10 106 0 [505,280,143,57] [])])])])])]),
  (19,0,0,.node z58 15 31 7 506 0 [4,3,4,21,48,9,35] [(7,0,6,.node z9 5 31 4 98 0 [4,2,7] [(7,0,8,.node z3 15 31 7 254 0 [44,9,8,18,5,4,39] [(1,0,16,.node z8 5 31 3 62 0 [1,1,1,3,1] [(3,0,5,row27 z4 0 [(1,0,8,.node z69 40 31 7 20 1275 [119,4] [(5,0,2,.full),
  (13,0,1,.full),
  (5,0,4,.full)]),
  (5,0,2,row59 z22 0 [(13,0,1,.node z22 15 31 4 98 0 [6,4,5] [])])]),
  (1,0,32,.node z4 5 31 3 46 0 [1,2,2,1] [(5,0,8,.node z4 40 31 9 158 0 [90,156,147,67,45] [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7803 : Good 22 s7803 :=
  sound (known := [(21,s7804)]) (table := divisorTable) (t := t7803) (by decide +kernel) (add_proven n7804 none_proven)

private def s7791 : State := (2467,0,4398046511104,{37,43,127,1471,2467})
private def t7791 : Trace :=
  row13 z15 0 [(1,0,3,.node 25448 40 17 2 10 0 [2,1] [(1,0,4,.full),
  (1,0,8,.full),
  (13,0,0,.full),
  (3,0,8,.full)]),
  (1,0,16,row13 9398 0 [(7,0,2,.full),
  (13,0,0,.node z13 5 19 2 70 30 [1,1,1] [(1,0,5,.full),
  (1,0,32,.full),
  (3,0,5,.full),
  (17,0,0,.boundary),
  (5,0,32,.node z16 5 19 3 4 0 [3] [(1,0,7,row7 z16 0 [(1,0,4,.node z16 40 19 3 6 0 [3,3] [])]),
  (1,0,32,row2 z0 0 [(19,0,0,.node z0 5 31 3 134 0 [1,3,2] [])])])]),
  (1,0,5,row12 18794 0 [(1,0,8,.full)])]),
  (7,0,2,row13 9398 0 [(13,0,0,.node 37592 15 17 10 86 1276 [312,125,67,435] [(1,0,3,.full),
  (1,0,32,.full),
  (3,0,3,row41 z0 0 [(1,0,16,.full),
  (17,0,0,.node 1263104 40 31 7 98 440 [25,48,52] [(5,0,8,.full),
  (19,0,0,.full),
  (7,0,8,.full),
  (9,0,2,.node 24097922 15 31 4 48 271 [3,11] [(5,0,16,.full),
  (7,0,8,.full),
  (3,0,32,.full),
  (13,0,1,.full),
  (1,0,5,.full)])]),
  (5,0,8,row2 z0 0 [(1,0,16,row61 z0 0 [(19,0,0,.node 1263104 5 31 4 82 0 [4,7,2] [(1,0,32,.full),
  (9,0,2,row3 z5 0 [(7,0,4,.full),
  (3,0,32,.full),
  (13,0,1,.full),
  (5,0,16,.full)])])]),
  (19,0,0,row61 z3 0 [(1,0,32,.node z3 5 31 7 22 0 [11,74,21] [])])]),
  (19,0,0,.node z0 5 31 4 84 0 [3,5,3] [])])]),
  (1,0,3,row12 18794 0 [(1,0,8,.full)])]),
  (13,0,0,.node 9398 15 17 5 70 0 [9,1,20] [(1,0,5,.node z10 5 17 8 32 0 [183] [(1,0,8,row13 18794 0 [(1,0,8,.full)])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7791 : Good 25 s7791 :=
  sound (known := [(22,s7803)]) (table := divisorTable) (t := t7791) (by decide +kernel) (add_proven n7803 none_proven)

private def s8035 : State := (524287,0,9903520314283042199192993792,{127,617,1471,12721,16381,131071,524287})
private def t8035 : Trace :=
  .node z3 5 31 3 206 1277 [1,2,1,2,1] [(1,0,64,.node 10108928 5 31 4 106 1277 [3,6,3,1] [(5,0,32,.node z11 5 31 4 138 1278 [2,5,5] [(5,0,5,.full),
  (14,0,2,.node 37425182 5 31 4 130 1279 [9,2] [(13,0,2,.full),
  (11,0,8,row85 323485664 1279 [(3,0,16,.full),
  (1,0,6,.full),
  (5,0,32,.node z25 5 31 3 6 1279 [2,3] [(11,0,8,.node z25 5 31 6 6 0 [13,24] [])])]),
  (3,0,32,.node 323485664 5 31 3 166 1279 [1,1,1,2] [(1,0,6,.full),
  (5,0,9,.full),
  (5,0,32,.node z17 15 31 4 38 1279 [3,6,5] [(5,0,32,.node z25 40 31 4 6 1280 [5,10] [(11,0,16,row82 z1 0 [(31,0,0,.node z1 5 56 5 6 0 [7,15] [])])])])]),
  (1,0,6,.node z62 15 31 4 42 0 [1,2,11] [(5,0,3,.full)])]),
  (13,0,4,row1 z6 1281 [(8,0,3,row0 z25 1279 [(1,0,16,.full),
  (11,0,2,.full),
  (3,0,8,.full),
  (3,0,32,.full),
  (11,0,4,row23 z25 0 [])]),
  (1,0,64,row6 z62 1282 [(11,0,8,.full),
  (3,0,32,.full),
  (5,0,9,.full)]),
  (11,0,8,row0 z6 1279 [(3,0,16,.full)]),
  (3,0,32,row49 z62 1281 [(5,0,9,.node z62 5 31 4 40 1283 [3,6] [])])]),
  (4,0,6,.node z11 15 31 6 34 1284 [19,40] [(11,0,4,row0 z6 1284 [(3,0,8,row3 z17 1284 [(5,0,32,row16 z17 0 [])])])]),
  (8,0,3,row119 z6 0 [(11,0,4,row6 37425182 1279 [(3,0,8,row5 37425182 1279 [(1,0,3,.full)]),
  (1,0,3,row3 37425182 0 [])]),
  (3,0,16,row6 37425182 1279 [(1,0,3,row3 37425182 0 [])])]),
  (11,0,16,.node z11 15 31 4 72 1279 [7,7] [])]),
  (5,0,5,row19 10108928 1285 [(14,0,1,.node 10108928 5 31 6 12 782 [35,13] [])]),
  (14,0,2,.node 10108928 5 31 8 54 0 [20,131,49,18] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8035 : Good 19 s8035 :=
  sound (known := []) (table := divisorTable) (t := t8035) (by decide +kernel) none_proven

private def s7790 : State := (1471,0,1099511627776,{37,43,127,617,1471})
private def t7790 : Trace :=
  .node 5504 5 13 4 18 0 [6,5] [(2,0,8,.boundary),
  (1,0,3,.node z15 5 17 2 20 0 [2,1] [(1,0,8,.node z15 5 17 7 20 0 [61,47] [(13,0,0,row28 z10 0 [(4,0,2,row38 z10 0 [(1,0,4,.full),
  (1,0,8,.full)]),
  (1,0,8,.node z10 5 17 2 20 224 [1,1] [(1,0,8,row7 157952 224 [(17,0,0,row59 z0 1277 [(8,0,2,.full),
  (19,0,0,.boundary)]),
  (8,0,2,row6 z0 0 [(19,0,0,row64 z3 1277 [(1,0,32,.node z3 5 31 5 36 1277 [3,21] [])])])])]),
  (1,0,16,row28 z10 0 [])])]),
  (13,0,0,.node 9872 5 17 2 48 0 [1,2] [(4,0,2,row32 z10 0 [(1,0,8,row32 z10 0 [])])])]),
  (7,0,2,row116 z15 0 [(13,0,0,.node 9398 5 17 4 74 0 [2,5,5] [(1,0,3,.node 9398 40 17 7 50 0 [49,50,27] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n7790 : Good 26 s7790 :=
  sound (known := [(25,s7791),(19,s8035)]) (table := divisorTable) (t := t7790) (by decide +kernel) (add_proven n7791 (add_proven n8035 none_proven))

private def s8109 : State := (8191,0,2251799813685248,{23,761,823,3181,8191})
private def t8109 : Trace :=
  row101 25448 0 [(1,0,16,row7 z2 335 [(3,0,8,.full),
  (12,0,1,.node z2 15 19 2 12 1125 [2,1] [(17,0,0,.full)]),
  (17,0,0,.node z2 5 19 2 8 335 [1] [])]),
  (3,0,8,row38 94208 0 [(1,0,16,row67 z2 0 [(12,0,1,.node z13 5 19 5 12 0 [6,13] [(17,0,0,.node z9 5 31 4 84 1125 [7,2,3] [(5,0,4,.full),
  (19,0,0,row78 z5 1286 [(7,0,4,.full),
  (1,0,64,.full),
  (11,0,2,.full),
  (5,0,32,.full),
  (7,0,8,.full),
  (5,0,64,row5 z7 1287 [(9,0,32,.node z7 5 31 4 144 1288 [9,2] [])])]),
  (7,0,4,row83 z8 1289 [(11,0,2,row2 z4 1125 [(1,0,16,.full),
  (5,0,8,row59 6514304 0 [(7,0,2,.node 6514304 40 31 7 96 0 [117,5] [])])]),
  (1,0,32,.node z8 40 31 5 40 1286 [13,18] [])])]),
  (5,0,4,row2 z0 1125 [(1,0,16,row2 z0 1125 [(19,0,0,row48 z3 1125 [(1,0,32,row3 z72 1289 [(11,0,2,row33 z72 1125 [])])])]),
  (19,0,0,row73 z0 1125 [])])]),
  (17,0,0,.node z13 5 19 2 24 0 [1,1] [(5,0,8,.node z16 5 19 2 8 0 [1] [(1,0,32,.node z16 40 19 4 56 117 [8,3,3] [])])])]),
  (12,0,1,.node 94208 15 17 10 12 0 [90,731] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8109 : Good 24 s8109 :=
  sound (known := []) (table := divisorTable) (t := t8109) (by decide +kernel) none_proven

private def s8220 : State := (262111,0,618970019642690137449562112,{823,1471,37591,65983,131071,262111})
private def t8220 : Trace :=
  .node z0 5 31 2 42 0 [1,1,1] [(1,0,32,.node z0 5 31 3 46 0 [3,1,1,1] [(19,0,0,.node z4 5 31 5 140 170 [7,14,4] [(1,0,64,.full),
  (11,0,1,.node z5 5 31 3 28 271 [1,2,3] [(5,0,8,.full),
  (7,0,2,.full),
  (13,0,1,.full),
  (5,0,32,row29 z1 1290 [(9,0,8,.full),
  (11,0,4,.full),
  (13,0,2,.full),
  (3,0,9,row4 z1 1291 [(31,0,0,.node 157647932888 5 61 2 14 1291 [1,1,1] [(3,0,5,row95 157647932888 0 [])])]),
  (31,0,0,.node z1 5 56 3 18 654 [1,3] [])])]),
  (5,0,16,.node z27 5 31 3 196 170 [3,2,1] [(7,0,4,.node z22 5 31 4 104 170 [1,7,4] [(3,0,3,row57 z5 1292 [(5,0,4,row1 z6 1292 [(3,0,4,row9 135133184 1292 [(11,0,1,row6 135133184 731 [])])])]),
  (13,0,2,.node z5 15 31 5 164 1293 [3,11,14] [(5,0,8,.node z44 15 31 4 20 1293 [3,11] [(1,0,32,row33 z6 1294 [(3,0,8,.full)])])])])])])]),
  (19,0,0,.node z3 5 31 3 46 0 [3,1,1,1] [(1,0,64,.node z3 40 31 9 62 0 [263,47,92,4,99] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8220 : Good 20 s8220 :=
  sound (known := []) (table := divisorTable) (t := t8220) (by decide +kernel) none_proven

private def s8252 : State := (524221,0,38685626227668133590597632,{823,1031,1471,75181,131071,524221})
private def t8252 : Trace :=
  row74 z0 0 [(19,0,0,.node z3 5 31 8 58 0 [81,15,91,31] [(1,0,64,.node z21 5 31 3 58 0 [2,1,1,2] [(11,0,1,.node z21 5 31 4 28 0 [3,4,5] [(5,0,4,row2 z23 0 [(5,0,4,.node z23 5 31 4 132 0 [8,3] [(1,0,32,.node z22 5 31 3 192 358 [4,1] [(1,0,64,.full),
  (13,0,2,.node z6 15 31 3 72 0 [1,6] [(1,0,64,.full),
  (3,0,16,.full)])])]),
  (1,0,64,row48 z48 0 [(1,0,64,.node z48 5 31 6 140 657 [40,6,5] [])])])]),
  (5,0,8,.node 3394052 5 31 5 152 0 [4,9,13] [(2,0,3,.node z4 5 31 4 34 229 [3,9] [(5,0,2,row18 z23 229 [(1,0,8,.node z23 15 31 8 98 229 [93,27,120] [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8252 : Good 19 s8252 :=
  sound (known := []) (table := divisorTable) (t := t8252) (by decide +kernel) none_proven

private def s8179 : State := (37591,0,2305843009213693952,{823,1031,1471,8191,37591})
private def t8179 : Trace :=
  .node 75182 15 17 3 18 0 [1,5] [(6,0,2,.node z2 5 19 3 8 0 [5] [(1,0,8,row94 z9 0 [(17,0,0,.full),
  (5,0,4,.full),
  (19,0,0,.node z21 5 31 3 100 170 [2,3,1] [(7,0,4,.full),
  (1,0,32,.full),
  (11,0,1,.node z5 5 31 3 10 0 [5,1] [(5,0,8,.full),
  (7,0,8,row0 135133184 650 [(13,0,1,.full),
  (5,0,8,.full),
  (1,0,3,.full),
  (11,0,4,row4 z1 1295 [(31,0,0,row10 78832984064 1296 [(13,0,16,row10 78832984064 1297 [])])])]),
  (13,0,1,row2 z44 0 [(5,0,8,.full),
  (1,0,32,.full)]),
  (5,0,16,row3 24097922 1298 [(1,0,3,row0 135133184 0 [(11,0,1,row23 135133184 0 [])])])]),
  (5,0,16,.node z23 15 31 4 52 170 [9,1,5] [(1,0,32,row78 24097922 170 [(1,0,32,.full),
  (3,0,3,.full),
  (13,0,2,.full),
  (5,0,16,row53 135133184 170 [(1,0,6,.full),
  (11,0,8,row47 135133184 0 [])]),
  (1,0,6,row61 24097922 170 [])])])]),
  (7,0,4,.node z8 5 31 3 20 0 [1,5] [(11,0,1,row16 z21 0 [(1,0,8,row75 z21 0 [(5,0,4,row0 z22 0 [(1,0,16,.full),
  (13,0,1,.node z22 5 31 5 34 0 [4,21] [])])]),
  (5,0,4,.node z21 40 31 7 38 0 [30,3,92] [])]),
  (1,0,16,.node z8 15 31 4 20 170 [2,13] [])])]),
  (17,0,0,row16 z0 0 [(5,0,4,.boundary),
  (19,0,0,.node z0 5 31 3 138 0 [1,3,2] [])])]),
  (1,0,16,row67 z2 0 [(17,0,0,.node z13 15 19 4 114 0 [3,6,3,1] [(5,0,8,row15 z0 0 [(1,0,32,.boundary),
  (19,0,0,.node z0 5 31 5 178 0 [6,7,3,9] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8179 : Good 23 s8179 :=
  sound (known := [(20,s8220),(19,s8252)]) (table := divisorTable) (t := t8179) (by decide +kernel) (add_proven n8220 (add_proven n8252 none_proven))

private def s8307 : State := (524221,0,19342813113834066795298816,{823,1471,1523,25447,131071,524221})
private def t8307 : Trace :=
  row20 z0 11 [(19,0,0,.node z3 5 31 4 54 11 [7,2,1,3] [(1,0,64,.node z72 5 31 4 60 1299 [3,1,2,6] [(11,0,1,.node z22 5 31 3 28 11 [2,3,1] [(5,0,8,.node 24952832 5 31 3 138 11 [1,1,4] [(13,0,1,row5 208461824 0 [(9,0,2,.full),
  (1,0,64,.full),
  (14,0,1,.full),
  (3,0,32,.full),
  (2,0,3,row4 z1 0 [(3,0,32,row4 z1 0 [(11,0,2,.full),
  (31,0,0,.full)]),
  (11,0,2,row22 z1 0 [(31,0,0,row22 z1 0 [])]),
  (31,0,0,row36 z1 0 [])]),
  (13,0,2,.node 208461824 15 31 5 10 1300 [2,21] [])]),
  (9,0,4,row0 143381312 1301 [(14,0,2,.full),
  (3,0,32,.full),
  (6,0,3,row2 286762622 913 [(1,0,32,.node 286762622 5 31 3 4 913 [3] [])])]),
  (14,0,2,row2 z6 0 [(3,0,32,.node z6 5 31 3 132 0 [4,1] [])])]),
  (13,0,1,.node z22 15 31 6 142 0 [13,27,5,14] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8307 : Good 19 s8307 :=
  sound (known := []) (table := divisorTable) (t := t8307) (by decide +kernel) none_proven

private def s8358 : State := (262111,0,9903520314283042199192993792,{37,823,1471,5503,131071,194911,262111})
private def t8358 : Trace :=
  .node z16 15 19 7 46 1302 [58,33,6,13] [(1,0,9,row1 z0 0 [(1,0,16,row16 z0 12 [(19,0,0,.node z3 5 31 4 14 12 [7,2,3] [(1,0,64,.node z72 5 31 3 28 12 [2,3,1] [(11,0,1,row27 z4 12 [(5,0,2,.node z22 5 31 2 132 12 [2,1] [(13,0,1,row119 z44 0 [(1,0,64,.node z44 15 31 4 66 184 [9,5] [])])])])])])]),
  (19,0,0,.node z0 5 31 3 138 12 [2,1,3] [])]),
  (1,0,64,row26 z0 0 [(19,0,0,.node z0 15 31 6 366 12 [21,12,3,5,1,18] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8358 : Good 19 s8358 :=
  sound (known := []) (table := divisorTable) (t := t8358) (by decide +kernel) none_proven

private def s8285 : State := (1523,0,17592186044416,{37,43,823,1471,1523})
private def t8285 : Trace :=
  .node 6092 5 13 0 0 0 [] [(1,0,3,row38 z15 0 [(2,0,4,row7 194912 0 [(1,0,4,.full),
  (13,0,0,.full),
  (3,0,4,.full),
  (17,0,0,row1 z0 0 [(5,0,8,row139 z72 1302 [(19,0,0,.full),
  (11,0,1,.node z72 5 31 4 30 12 [3,4,5,2] [])]),
  (19,0,0,.node z0 5 31 3 98 0 [2,1,3] [])]),
  (5,0,8,.node 194912 5 19 2 2 1303 [1] [])]),
  (1,0,8,row7 z2 0 [(13,0,0,.full),
  (1,0,8,.full),
  (17,0,0,row7 z2 0 [])]),
  (13,0,0,.node 25448 5 17 1 32 0 [1] [(1,0,16,.full),
  (3,0,8,.node z2 5 19 3 16 0 [5] [(1,0,16,.full),
  (17,0,0,.node z13 15 19 3 82 11 [2,4,1] [(5,0,8,row1 z0 0 [(1,0,32,.boundary),
  (19,0,0,.node z0 5 31 3 162 11 [2,1,3] [])])])])])]),
  (7,0,2,row12 z15 0 [(2,0,8,row101 z15 0 [(13,0,0,.node 194912 5 19 3 66 30 [2,3] [(1,0,32,.full),
  (1,0,3,.node z13 15 19 2 16 1304 [3] [(17,0,0,.node z9 5 31 7 74 1305 [25,25,53] [(5,0,4,.full),
  (5,0,8,.full),
  (19,0,0,.full),
  (7,0,8,.full)]),
  (5,0,4,row46 z0 1306 [(5,0,4,.full),
  (19,0,0,row18 z3 1307 [(7,0,4,.node z8 5 31 4 50 1307 [6,3,3] [(1,0,16,.full),
  (1,0,32,.full)]),
  (1,0,32,.node z3 5 31 4 34 1307 [7,4] [])])]),
  (5,0,8,row0 z0 966 [(1,0,16,row0 z0 1305 [(19,0,0,row135 z3 1305 [(1,0,32,.full)])]),
  (19,0,0,row9 z0 1305 [])])]),
  (17,0,0,.node z13 5 19 3 66 0 [3,2] [(5,0,16,.node z36 5 19 3 38 1303 [2,1,2] [(5,0,16,.boundary),
  (1,0,9,.node z36 15 19 3 26 12 [2,4,1] [])]),
  (5,0,32,.node z36 5 19 4 134 87 [3,2,5] [(1,0,9,.node z36 5 19 5 34 0 [5,13] [])])]),
  (5,0,16,.node 194912 5 19 5 34 1303 [9,14] [])])]),
  (13,0,0,.node z15 15 17 5 66 0 [5,24] [])]),
  (2,0,16,row12 z15 0 [(13,0,0,.node z15 5 17 6 66 0 [6,43] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8285 : Good 25 s8285 :=
  sound (known := [(19,s8307),(19,s8358)]) (table := divisorTable) (t := t8285) (by decide +kernel) (add_proven n8307 (add_proven n8358 none_proven))

private def s8148 : State := (823,1,68719476736,{23,37,43,127,823})
private def t8148 : Trace :=
  .node 1524 5 13 3 9 0 [3,3] [(3,1,2,.node 3548 15 13 3 36 0 [5,1] [(6,0,1,.node z2 5 19 2 18 0 [2,1] [(2,0,8,.full),
  (7,0,1,.full),
  (13,0,0,.full),
  (6,0,8,.node z0 5 31 4 42 0 [8,3,3] [(17,0,0,.full),
  (3,0,5,row41 1816544 540 [(19,0,0,.full),
  (5,0,4,row89 1816544 540 [])]),
  (19,0,0,.node z3 5 31 3 42 0 [1,3,2] [(7,0,3,row44 z72 0 [(1,0,8,.node 1816544 5 31 3 28 170 [3,1,1] [(11,0,1,.full),
  (5,0,4,.full)]),
  (11,0,1,row58 1816544 0 [(5,0,2,row40 z22 0 [(13,0,1,.node z22 5 31 3 38 0 [3,2,2] [])])])]),
  (1,0,32,.node 1132448 15 31 6 60 0 [4,27,5,24] [(5,0,5,.node 1132448 15 31 7 46 0 [10,18,92,5] [])])])]),
  (17,0,0,.node z2 15 19 8 90 0 [176,21,37,8] [])]),
  (2,0,16,.node 5504 40 13 4 6 0 [13,1] [(7,0,2,row12 z15 0 [(13,0,0,.node z10 5 17 2 66 0 [1,1] [(1,0,32,row13 z10 0 [])])])])]),
  (3,1,4,.node 1472 5 13 1 4 0 [1] [(6,0,1,.node 9398 5 17 2 18 0 [2,1] [(13,0,0,.node 60902 5 17 7 80 30 [66,21] [(1,0,3,.full),
  (1,0,32,.full),
  (3,0,3,.boundary),
  (1,0,5,row38 65984 118 [(6,0,2,row31 z2 118 [(17,0,0,row31 z2 0 [])])])]),
  (1,0,3,row28 18794 0 [(1,0,8,.node z2 5 19 3 16 0 [5] [(6,0,2,row1 z0 0 [(17,0,0,.full),
  (3,0,4,.full),
  (19,0,0,.node z0 5 31 4 34 0 [5,7] [])]),
  (17,0,0,row11 z59 0 [(3,0,8,row20 z0 0 [(19,0,0,.node z0 5 31 7 114 0 [27,10,35,41] [])])])])])])]),
  (4,1,1,.node 3182 5 13 3 6 0 [2,3] [(1,0,3,.node 3182 40 13 4 16 0 [15] [])]),
  (6,0,1,.node 3182 5 13 5 7 0 [10,5,9] [(2,1,4,.boundary),
  (4,1,2,.node 2064 5 13 1 2 0 [1] []),
  (1,0,3,.node 6144 5 13 4 16 0 [9] [(1,1,2,.node 4938 15 13 5 8 0 [27] []),
  (11,1,0,.node 6144 40 13 4 48 0 [12,3] [])])]),
  (2,1,8,.node 1524 40 13 10 46 0 [17,499,263,232] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8148 : Good 27 s8148 :=
  sound (known := [(23,s8179),(25,s8285)]) (table := divisorTable) (t := t8148) (by decide +kernel) (add_proven n8179 (add_proven n8285 none_proven))

private def s1298 : State := (127,1,8589934592,{23,37,43,103,127})
private def t1298 : Trace :=
  .node 824 15 13 7 31 0 [50,38,20,11,5] [(1,1,1,.full),
  (6,1,0,.full),
  (1,1,4,.full),
  (4,0,1,.boundary),
  (7,1,0,.node z15 5 17 5 22 0 [5,13,7] [(3,0,8,.full),
  (6,0,1,.full),
  (2,0,32,.full),
  (1,0,6,.boundary),
  (7,0,4,.boundary),
  (1,0,10,.node z15 5 17 2 34 0 [1,2] [(13,0,0,.node 15824 40 17 11 114 0 [169,216,83,1550] [(1,0,16,.node z10 5 17 2 50 0 [1,1,1] [(4,0,3,.node z40 5 17 3 40 0 [2,3] [(1,0,4,.full),
  (8,0,2,.node z40 15 17 3 20 0 [3,4] [])]),
  (1,0,16,.node z10 15 17 7 22 0 [49,5,63] [])]),
  (4,0,3,.node z10 5 17 2 36 0 [1,1] [(1,0,8,.node z10 15 17 5 28 0 [15,6,9] [])])])]),
  (13,0,0,.boundary)]),
  (2,1,2,.node 1472 15 13 5 44 0 [16,7,5] [(3,0,4,.full),
  (6,0,1,.node z30 15 17 5 20 332 [3,26] [(7,0,1,.full),
  (13,0,0,.full),
  (7,0,2,.node 28352 5 17 3 8 0 [3] [(6,0,4,.full)]),
  (1,0,6,.node 28352 5 17 3 16 0 [5] [(6,0,2,row12 56702 0 [(1,0,4,row7 z2 358 [(1,0,4,.full),
  (17,0,0,.node z2 5 19 2 16 0 [1] [])]),
  (1,0,8,row7 z2 0 [(17,0,0,.node z2 5 19 2 16 0 [1] [])])])])])]),
  (1,1,8,.node 2468 5 13 4 44 0 [7,4,2] [(6,0,1,.boundary),
  (2,0,16,.node 3182 5 13 10 44 0 [177,322,351] [(1,0,6,.node 4934 15 13 2 16 0 [3] [(1,0,4,.node 6362 5 13 3 8 0 [3] [(1,0,4,row38 z15 0 [(13,0,0,.node 12722 5 17 3 34 0 [1,5] [(1,0,8,row13 z10 224 [(1,0,8,row13 z10 224 [])])])])])])])]),
  (1,1,16,.node 1472 5 13 2 12 0 [2,1] [(3,0,8,.node 5504 5 13 3 2 0 [3] [(6,0,1,.full),
  (1,0,6,row38 z15 0 [(1,0,8,.node 12722 5 17 5 2 0 [19] [(13,0,0,.full),
  (1,0,8,.full)]),
  (13,0,0,.boundary)]),
  (7,0,4,row12 z15 0 [(13,0,0,.node z15 5 17 6 70 0 [5,6,41] [])])]),
  (6,0,1,.node 3182 5 13 3 14 0 [2,3,1] [(1,0,3,.node 3182 15 13 3 18 0 [2,5] [])])]),
  (3,0,8,.boundary)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n1298 : Good 28 s1298 :=
  sound (known := [(27,s1302),(26,s6735),(26,s6788),(26,s7580),(26,s7790),(24,s8109),(27,s8148)]) (table := divisorTable) (t := t1298) (by decide +kernel) (add_proven n1302 (add_proven n6735 (add_proven n6788 (add_proven n7580 (add_proven n7790 (add_proven n8109 (add_proven n8148 none_proven)))))))

private def s8382 : State := (137,0,134217728,{37,43,103,137})
private def t8382 : Trace :=
  .node 548 5 13 2 10 0 [1,2] [(2,0,8,.node 1094 5 13 2 6 0 [2,1] [(3,0,4,.node 5504 5 13 0 0 0 [] [(1,0,4,.full),
  (1,0,3,row32 z15 0 [(1,0,4,row12 12722 0 [(13,0,0,.full),
  (1,0,4,.node 12722 40 17 1 4 224 [1] [])]),
  (13,0,0,.node z10 5 17 2 8 0 [3] [(1,0,8,row12 25448 0 [(3,0,4,row12 50894 0 [(1,0,8,row7 z2 0 [(17,0,0,.node z2 5 19 2 4 0 [1] [])])])])])]),
  (7,0,2,.node 5504 15 13 1 2 0 [1] [])]),
  (1,0,8,.node 3182 5 13 4 14 0 [4,7,3] [(1,0,3,.node 6362 5 13 4 10 0 [7,5] [(1,0,4,row113 z15 0 [(13,0,0,.node 12722 5 17 5 18 0 [11,16] [(1,0,4,.node 13184 5 17 2 8 0 [3] [(7,0,1,row12 z10 224 [(1,0,2,row12 z10 224 [])])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8382 : Good 28 s8382 :=
  sound (known := []) (table := divisorTable) (t := t8382) (by decide +kernel) none_proven

private def s8403 : State := (191,0,4294967296,{23,37,43,103,191})
private def t8403 : Trace :=
  .node 368 5 13 2 18 0 [1,2] [(4,0,1,.node 734 5 13 5 14 0 [6,3,18] [(1,0,16,.node 824 5 13 2 6 0 [2,1] [(3,0,4,.node 5504 40 13 3 34 0 [5,1] [(1,0,3,row12 25448 0 [(1,0,8,.full),
  (13,0,0,.full),
  (3,0,8,row7 z2 0 [(1,0,8,.full),
  (17,0,0,row30 z0 27 [(19,0,0,row42 z3 27 [(1,0,32,.node z3 5 31 12 56 27 [2265,293,850] [])])])])]),
  (7,0,2,row13 z15 0 [(13,0,0,.node z10 15 17 3 66 0 [5,2] [(1,0,32,.node z72 5 31 5 90 1308 [13,9,3,3] [(1,0,9,.full),
  (17,0,0,.full),
  (3,0,5,.full),
  (1,0,17,.full),
  (19,0,0,.full),
  (5,0,5,.full),
  (5,0,9,.full),
  (11,0,8,.node 3471488 5 31 3 36 1309 [2,3] [(7,0,5,.full)])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8403 : Good 28 s8403 :=
  sound (known := []) (table := divisorTable) (t := t8403) (by decide +kernel) none_proven

private def s8438 : State := (1033,0,17179869184,{13,23,73,127,1033})
private def t8438 : Trace :=
  .node 30368 5 17 3 12 11 [3,3] [(6,0,2,.full),
  (7,0,1,.full),
  (1,0,9,.full),
  (4,0,3,.full),
  (3,0,5,.full),
  (13,0,0,.full),
  (3,0,16,.full),
  (7,0,4,.full),
  (1,0,12,row11 z2 11 [(8,0,3,row2 z73 426 [(17,0,0,.full),
  (19,0,0,.full),
  (7,0,2,.node z73 5 31 2 8 0 [3] [])]),
  (12,0,2,row3 z0 1310 [(17,0,0,.full),
  (5,0,3,.node z0 40 31 9 2 1125 [497] [(19,0,0,.full)]),
  (19,0,0,row46 z3 1310 [(1,0,16,row3 z73 1310 [(7,0,4,row55 27502592 1125 [(1,0,16,.full),
  (11,0,3,row0 27502592 0 [])])])])]),
  (17,0,0,row15 z0 426 [(5,0,5,row40 z0 0 [(19,0,0,row48 z3 0 [(1,0,16,.node z3 40 31 9 12 0 [355,144] [])])]),
  (19,0,0,.node z0 5 31 4 114 426 [4,3,2,5] [])])]),
  (4,0,6,row12 26864 0 []),
  (5,0,5,row12 94208 0 [(1,0,8,row7 z2 0 [(12,0,1,.node z2 5 19 4 2 426 [5] [(17,0,0,row45 4198112 1311 [(19,0,0,.full),
  (3,0,3,.full),
  (5,0,16,.node z6 40 31 8 14 26 [69,31,150] [(5,0,3,.full),
  (1,0,5,.full),
  (1,0,9,.full),
  (3,0,16,.full)]),
  (5,0,3,.node z7 40 31 5 18 26 [16,15] [(9,0,4,row46 z12 0 [(11,0,1,.full),
  (5,0,4,row4 z1 1312 [(3,0,4,.full),
  (31,0,0,.full)]),
  (3,0,8,.node z12 15 31 2 8 0 [3] [])])])])]),
  (17,0,0,row7 z2 0 [])]),
  (12,0,1,.node 94208 15 17 1 2 1313 [1] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8438 : Good 27 s8438 :=
  sound (known := []) (table := divisorTable) (t := t8438) (by decide +kernel) none_proven

private def s8530 : State := (770047,0,2658455991569831745807614120560689152,{127,1471,9151,9343,131071,524221,524287,770047})
private def t8530 : Trace :=
  .node 2324354 5 31 4 166 1314 [2,3,5,2] [(1,0,64,.node z7 15 31 5 278 1315 [17,2,8,2] [(1,0,5,.full),
  (5,0,16,.full),
  (5,0,3,.full),
  (13,0,2,.full),
  (1,0,6,.full),
  (1,0,17,.full),
  (9,0,16,.node z12 15 31 6 134 1316 [35,12,10] [(1,0,33,.full),
  (15,0,8,.node z25 15 31 3 2 1317 [5] [(3,0,64,.full),
  (9,0,5,row90 z1 1318 [(11,0,8,.full),
  (31,0,0,.full)]),
  (5,0,9,row4 z1 1319 [(11,0,8,row4 z1 1319 [(31,0,0,row4 z1 1319 [])]),
  (31,0,0,row4 z1 1319 [])]),
  (11,0,32,row8 z1 1320 [(31,0,0,row8 z1 1320 [])])]),
  (3,0,128,.node 1759174784 5 31 4 130 1321 [4,5] [(9,0,5,row23 z25 1322 [(7,0,3,row4 z1 156 [(11,0,4,row4 z1 156 [(31,0,0,row95 100931600384 1323 [(17,0,2,row95 100931600384 1324 [])])]),
  (31,0,0,row4 z1 156 [])]),
  (11,0,16,row4 z1 1325 [(31,0,0,row4 z1 1325 [])])]),
  (7,0,10,.node 1759174784 15 31 5 34 1326 [13,14] [])])])]),
  (1,0,5,row45 z4 0 [(5,0,4,.node z4 15 31 7 146 0 [64,36,19] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8530 : Good 19 s8530 :=
  sound (known := []) (table := divisorTable) (t := t8530) (by decide +kernel) none_proven

private def s8526 : State := (131071,0,4835703278458516698824704,{47,127,1471,8191,9151,9343,131071})
private def t8526 : Trace :=
  row15 z0 0 [(5,0,8,row119 z0 0 [(1,0,64,.node z0 5 31 5 70 175 [18,3,3] [(19,0,0,.node z3 5 31 4 78 175 [5,4,1,3] [(14,0,1,.boundary),
  (1,0,128,.node 1756484 15 31 6 94 175 [7,27,7,2,15] [(2,0,17,.node 2324354 5 31 5 22 175 [4,7,14] [(1,0,5,row50 z4 0 [(5,0,2,.node z22 5 31 3 96 0 [1,5] [(13,0,1,.full)])])])])])]),
  (19,0,0,.node 770048 5 31 4 326 175 [3,2,2,5] [(14,0,1,.node 770048 5 31 4 166 1314 [3,1,2,7] [])])]),
  (19,0,0,.node z0 5 31 4 274 0 [5,4,3] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8526 : Good 23 s8526 :=
  sound (known := [(19,s8530)]) (table := divisorTable) (t := t8526) (by decide +kernel) (add_proven n8530 none_proven)

private def s8626 : State := (131071,0,151115727451828646838272,{47,1471,9151,16381,18541,131071})
private def t8626 : Trace :=
  .node 770048 5 31 5 102 175 [6,3,13,6] [(19,0,0,row53 z7 1327 [(14,0,1,.full),
  (1,0,64,.full),
  (7,0,16,.full),
  (2,0,9,.full),
  (5,0,32,.full),
  (6,0,3,.full),
  (4,0,5,.full),
  (9,0,16,.full),
  (13,0,2,.full),
  (5,0,64,.full),
  (1,0,6,.node 223085312 15 31 8 90 1328 [43,109,15,75] [(11,0,2,.full),
  (9,0,8,.full),
  (13,0,4,.node 20245525232 40 59 7 10 1329 [81,43] [(8,0,3,.full),
  (1,0,32,.full),
  (5,0,16,.full),
  (8,0,5,.full),
  (31,0,0,.full),
  (12,0,3,.full),
  (7,0,16,.full),
  (1,0,6,.full),
  (14,0,3,.full),
  (4,0,17,.node 68718952448 5 60 1 4 1330 [1] [(19,0,2,.full)])]),
  (8,0,3,row109 z1 0 [(15,0,1,.full),
  (5,0,8,row4 2430205952 1331 [(31,0,0,.full),
  (17,0,1,.full)]),
  (31,0,0,row29 2430205952 1331 [(17,0,1,row36 3446046848 0 [(7,0,4,.node 3446046848 5 56 4 32 0 [11] [])])])]),
  (8,0,5,row88 z1 0 [(5,0,8,row8 z1 0 [(31,0,0,.node z1 15 56 4 6 1332 [13,1] [])]),
  (31,0,0,row88 z1 0 [])])]),
  (11,0,8,.node 151887872 5 31 5 22 1333 [9,3,12] [(9,0,16,.full),
  (8,0,5,row26 607551488 1334 [(13,0,2,.full),
  (3,0,3,row4 z1 1335 [(31,0,0,.full)]),
  (15,0,2,.node 607551488 5 31 5 2 1334 [17] [])]),
  (13,0,8,.node 303775742 15 31 4 6 1336 [11,3] [(12,0,3,row0 303775742 1336 [(1,0,16,.node 2430205928 5 56 2 96 1337 [2,1] [(31,0,0,.node 9061924832 5 58 5 100 1338 [7,6,12] [(3,0,32,.full),
  (5,0,16,.full)]),
  (3,0,32,.node 9061924832 5 58 2 36 1339 [1,1] [(5,0,16,.node 18123849662 5 59 1 4 1340 [1] [(1,0,32,.full)])])])]),
  (1,0,64,.node 440419328 5 31 5 148 1341 [3,11,7] [(10,0,5,.node z1 5 56 2 34 1342 [1,2] [(3,0,3,row25 z1 1343 [(31,0,0,.node z1 15 56 3 8 1344 [7] [])]),
  (31,0,0,.node z1 5 56 2 34 0 [1,2] [])])])])]),
  (9,0,32,.node 110104832 5 31 6 162 0 [12,33,6] [(8,0,5,.node 110104832 15 31 6 40 1334 [50,9] [])])]),
  (14,0,1,row58 z4 1314 [(7,0,8,.node z22 5 31 3 26 175 [3,2,1] [(5,0,8,.full),
  (1,0,32,row9 z7 387 [(13,0,1,.full),
  (1,0,3,.full),
  (11,0,4,.full),
  (9,0,8,row6 z12 1345 [(3,0,32,.node z12 40 31 4 32 1346 [15] [])])]),
  (13,0,1,.node z22 15 31 4 76 387 [6,3,6] [])]),
  (5,0,16,.node z4 15 31 6 90 175 [23,9,22,7] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8626 : Good 22 s8626 :=
  sound (known := []) (table := divisorTable) (t := t8626) (by decide +kernel) none_proven

private def s8713 : State := (2096893,0,309485009821345068724781056,{47,1471,18541,131071,146407,2096893})
private def t8713 : Trace :=
  row52 z22 1347 [(7,0,4,.full),
  (5,0,8,.full),
  (6,0,3,.full),
  (9,0,4,.full),
  (13,0,2,.node 151887872 5 31 3 6 1348 [3,2] [(1,0,32,.full),
  (9,0,4,.full),
  (13,0,2,row1 303775742 1349 [(1,0,32,row36 z1 1350 [(8,0,3,row22 2430205928 1351 [(31,0,0,.node 3154092542 5 56 2 48 1351 [1,1] [(3,0,8,.full),
  (1,0,16,.node 25232740328 5 59 3 16 1352 [5] [(3,0,32,.node 38883294848 5 60 2 18 121 [1,1] [(7,0,8,.full)])])]),
  (3,0,8,row4 3154092542 47 [(1,0,8,.node 3154092542 15 56 2 32 47 [3] [])])]),
  (31,0,0,.node z1 5 56 3 64 1353 [5] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8713 : Good 19 s8713 :=
  sound (known := []) (table := divisorTable) (t := t8713) (by decide +kernel) none_proven

private def s8750 : State := (2373247,0,649037107316853453566312041152512,{47,1471,18301,131071,524221,524287,2373247})
private def t8750 : Trace :=
  .node 4746494 15 31 5 92 1354 [16,2,3,9] [(5,0,8,row3 z6 1355 [(6,0,3,.full),
  (1,0,32,.full),
  (13,0,2,.full),
  (5,0,16,row0 283185152 1356 [(3,0,32,.full),
  (13,0,4,.full),
  (12,0,3,.node 283185152 15 31 1 64 1357 [1] [])]),
  (3,0,64,.node z6 5 31 3 10 1355 [1,4] [])]),
  (6,0,3,row56 z5 1358 [(1,0,16,.full),
  (5,0,8,.node z7 40 31 4 2 1358 [15] [(9,0,2,row0 z12 1359 [(13,0,1,.full),
  (3,0,32,row4 z1 1360 [(31,0,0,row4 z1 197 [])])])])]),
  (1,0,64,row52 z5 1355 [(13,0,2,row18 z97 1361 [(5,0,16,.full),
  (1,0,64,.full),
  (9,0,4,.full),
  (13,0,2,.node 607551104 15 31 4 130 1362 [9,3] [(7,0,16,.node 1577046272 40 31 5 198 1363 [2,2,23,2] [(8,0,3,.node z1 5 56 3 80 1364 [3,3] [(31,0,0,.node 3154092542 5 56 3 16 1364 [5] [(1,0,32,.node 4797497312 5 57 1 128 1365 [1] [(5,0,8,.node 4797497312 5 57 3 80 1366 [1,3] [])])])])])])]),
  (5,0,32,.node z7 5 31 3 74 1367 [1,4,1] [(9,0,8,.node z97 5 31 2 162 1368 [1,1,1] [(13,0,4,.node z97 15 31 6 210 0 [27,13,16,3] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8750 : Good 18 s8750 :=
  sound (known := []) (table := divisorTable) (t := t8750) (by decide +kernel) none_proven

private def s8791 : State := (9492991,0,1361129467683753853853498429727072845824,{1471,18301,262111,770047,1048573,4194271,9492991})
private def t8791 : Trace :=
  row2 z6 1369 [(13,0,1,.full),
  (3,0,32,.node z97 5 31 3 160 1370 [1,3] [(13,0,2,.node 4797497312 5 57 2 138 1371 [1,1,1] [(5,0,32,.full),
  (11,0,8,.full),
  (31,0,0,.full),
  (3,0,3,.full),
  (5,0,64,.node 100931600384 5 61 3 164 1372 [2,3,1] [(7,0,3,.full),
  (17,0,4,.node 311066329088 15 61 5 204 1373 [11,1,10,8] [(15,0,8,.node 614079655808 5 61 2 66 1374 [1,2] [(21,0,2,.node 614079655808 40 61 6 36 1375 [5,55] [(7,0,8,.node 807452803064 15 61 2 4 1376 [3] [(3,0,8,.full)])]),
  (7,0,16,.node 807452803064 5 61 2 10 1377 [1,1] [(3,0,16,.node 807452803064 15 61 5 138 1378 [15,6,8] [])])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8791 : Good 16 s8791 :=
  sound (known := []) (table := divisorTable) (t := t8791) (by decide +kernel) none_proven

private def s8790 : State := (4194271,0,2658455991569831745807614120560689152,{1471,18301,18541,262111,770047,1048573,4194271})
private def t8790 : Trace :=
  .node z22 5 31 3 140 1379 [1,1,3] [(9,0,4,.boundary),
  (13,0,1,row50 z6 1380 [(1,0,64,.node z97 15 31 7 36 1381 [111,5] [(3,0,32,.full),
  (13,0,1,row15 151887872 1382 [(13,0,1,row71 303775742 1382 [(1,0,64,.node z1 15 56 8 192 1383 [93,141] [(11,0,4,.node 2430205928 15 56 5 108 1384 [1,1,23,3] [(31,0,0,.node 38883294848 5 60 2 44 1385 [1,1,1] [(3,0,32,.full),
  (5,0,16,.full),
  (7,0,32,.node 38883294848 5 60 4 44 1386 [4,3,5] [])]),
  (3,0,32,.node 4797497312 5 57 2 44 1387 [1,1,1] [(5,0,16,.full)])]),
  (31,0,0,.node 2430205928 15 56 5 212 1384 [1,1,23,3] [(3,0,64,.node 4797497312 5 57 3 84 1387 [1,1,2] [(5,0,32,.full)])])])])])]),
  (3,0,32,row2 z97 1388 [(13,0,1,.node z97 5 31 4 66 387 [11,1] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8790 : Good 17 s8790 :=
  sound (known := [(16,s8791)]) (table := divisorTable) (t := t8790) (by decide +kernel) (add_proven n8791 none_proven)

private def s8700 : State := (18541,0,1152921504606846976,{47,1471,8191,18301,18541})
private def t8700 : Trace :=
  .node 146408 15 19 5 42 776 [7,19,3] [(17,0,0,.node z0 5 31 3 42 776 [3,2,1] [(3,0,8,.node z9 15 31 6 54 1389 [7,7,33,14] [(5,0,4,.full),
  (19,0,0,.full),
  (14,0,1,.node 9492992 5 31 6 26 1390 [41,5,6] [(7,0,2,.full),
  (7,0,4,.full),
  (5,0,8,.full),
  (9,0,4,.node z22 5 31 6 10 1391 [37,11] [(13,0,1,row33 z44 1392 [(1,0,32,.full)])])]),
  (7,0,4,row89 z4 1393 [(1,0,32,.boundary),
  (7,0,4,row3 z22 1394 [(5,0,4,.full),
  (6,0,3,.full),
  (1,0,32,.full),
  (13,0,2,row2 z44 1395 [(1,0,32,row0 z7 1396 [(9,0,2,row9 z7 1397 [])])])]),
  (5,0,8,row68 9492992 1398 [(6,0,3,row57 9492992 1399 [(9,0,1,row14 z1 1400 [(3,0,4,.full),
  (31,0,0,row14 z1 0 [])])]),
  (9,0,4,.node 9492992 15 31 4 36 1401 [11,3] [])])])]),
  (5,0,4,.node z0 5 31 5 50 776 [17,6,3] [(1,0,32,.node 770048 5 31 3 50 776 [1,3,1] [(19,0,0,.node z4 5 31 4 150 1402 [4,4,3,2] [(14,0,1,.full),
  (1,0,64,.full),
  (7,0,8,.boundary),
  (5,0,16,.node 4424768 5 31 6 212 1403 [19,18,11,6] [(6,0,3,.node 9492992 5 31 3 54 131 [1,1,3,2] [(9,0,2,.node 9492992 15 31 6 26 1404 [7,35,18] [])])])]),
  (14,0,1,row58 z73 776 [(7,0,4,.node z73 5 31 5 74 0 [5,11,10] [])])]),
  (19,0,0,.node 770048 40 31 9 182 1405 [29,28,146,59,242] [(14,0,1,.node z73 5 31 3 90 776 [1,1,2,1] [(1,0,32,.node z4 5 31 12 26 1406 [1586,1483,210] [(7,0,4,.full),
  (5,0,8,.boundary)]),
  (7,0,4,.node z73 15 31 5 170 131 [5,11,3,10] [])])])]),
  (19,0,0,.node z0 15 31 9 238 776 [181,11,133,58,24,96] [])]),
  (3,0,8,row58 z0 0 [(5,0,4,row27 z0 0 [(1,0,16,.node z0 15 31 13 14 0 [5697,346,1803] [(19,0,0,.node z3 5 31 4 14 0 [2,2,9] [(14,0,1,row64 z22 1390 [(1,0,16,.full),
  (7,0,2,.full),
  (9,0,2,.node z22 5 31 6 16 1391 [45] [(13,0,1,row0 z44 1392 [(5,0,4,.full),
  (1,0,32,.full)])]),
  (13,0,1,row124 z5 1407 [(5,0,8,.node z5 15 31 4 34 1408 [3,11] [])])]),
  (1,0,32,.node z73 5 31 5 14 1393 [9,9,8] [(7,0,4,row0 z22 1409 [(6,0,3,.full),
  (1,0,32,.full),
  (13,0,2,.node z22 40 31 7 80 1410 [2,121] [])])])])]),
  (19,0,0,row66 770048 0 [(14,0,1,row56 z3 776 [(1,0,16,.node z3 15 31 4 6 776 [3,11] [])])])]),
  (19,0,0,.node z0 5 31 4 90 0 [5,4,2,3] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8700 : Good 23 s8700 :=
  sound (known := [(19,s8713),(18,s8750),(17,s8790)]) (table := divisorTable) (t := t8700) (by decide +kernel) (add_proven n8713 (add_proven n8750 (add_proven n8790 none_proven)))

private def s8522 : State := (9151,0,288230376151711744,{47,73,127,1471,8191,9151})
private def t8522 : Trace :=
  .node 18302 5 17 3 4 0 [5] [(7,0,2,.node z2 5 19 6 18 0 [12,33] [(1,0,8,.full),
  (1,0,16,.full),
  (17,0,0,.boundary)]),
  (2,0,3,row32 18302 335 [(1,0,4,.full),
  (1,0,8,.full)]),
  (1,0,16,row28 18542 0 [(1,0,16,.node z74 15 19 2 2 1411 [3] [(1,0,6,.full),
  (3,0,6,.full),
  (17,0,0,.node 1742948 5 31 4 154 1412 [5,1,2,4] [(3,0,32,.full),
  (11,0,2,.full),
  (19,0,0,.full),
  (14,0,1,.full),
  (2,0,7,.node 1742948 5 31 5 22 121 [8,3,16] [])]),
  (3,0,32,row24 770048 197 [(11,0,2,.full),
  (19,0,0,.node z5 5 31 4 36 1413 [5,7] [(14,0,1,.full),
  (1,0,64,.full),
  (2,0,7,.full),
  (2,0,17,.full),
  (6,0,9,.full),
  (5,0,12,.full),
  (4,0,7,.full),
  (13,0,8,row19 z75 1414 [(5,0,32,.full),
  (1,0,64,row33 197096192 1415 [(11,0,8,.full),
  (19,0,2,.full),
  (5,0,12,.full),
  (7,0,10,.node 153064064 5 31 4 68 1416 [2,7] []),
  (8,0,9,row1 303792128 1417 [(15,0,3,row0 303792128 1418 [])])]),
  (11,0,8,row2 z75 1419 [(19,0,2,.full)]),
  (19,0,2,.node z75 15 31 7 12 1420 [81,34] [])]),
  (5,0,64,row48 z11 1421 [(11,0,16,.node z11 15 31 5 22 1422 [2,25,2] [])])]),
  (14,0,1,row139 770048 776 [])]),
  (11,0,2,row16 770048 1423 [(19,0,0,.node z22 5 31 3 176 1424 [2,1,3] [(14,0,1,.full),
  (1,0,64,.full),
  (2,0,9,.full),
  (6,0,5,row75 z11 1425 [(5,0,16,.full),
  (11,0,2,row1 z97 1426 [(13,0,2,row21 z97 6 [])])]),
  (5,0,6,row48 z5 1427 [(5,0,16,row65 z11 1428 [(11,0,2,row5 z97 1429 [(13,0,2,row3 z97 1430 [])])])]),
  (13,0,4,.node z5 5 31 4 152 1403 [5,2,5] [(5,0,32,.node z5 15 31 8 92 1431 [13,101,28,101] [])])]),
  (14,0,1,row89 770048 1423 [])])]),
  (1,0,6,.node z2 15 19 4 34 175 [9,3] [(17,0,0,.boundary)])]),
  (1,0,32,.node 18542 5 17 3 100 0 [3,1,2] [(1,0,6,.boundary)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8522 : Good 25 s8522 :=
  sound (known := [(23,s8526),(22,s8626),(23,s8700)]) (table := divisorTable) (t := t8522) (by decide +kernel) (add_proven n8526 (add_proven n8626 (add_proven n8700 none_proven)))

private def s8487 : State := (1471,0,549755813888,{11,13,47,73,127,1471})
private def t8487 : Trace :=
  .node z15 15 17 5 22 0 [15,3,12] [(7,0,2,.full),
  (4,0,3,.full),
  (1,0,18,row32 26408 0 [(13,0,0,.full),
  (7,0,4,.full),
  (2,0,6,.full),
  (3,0,16,.node z74 5 19 3 6 30 [3,2] [(1,0,16,.full),
  (17,0,0,row2 z0 1432 [(11,0,4,.node z4 5 31 4 30 1020 [6,3,3,2] [(19,0,0,.full),
  (14,0,2,.full),
  (5,0,16,.node 4424768 15 31 7 90 1398 [59,31,21,9] [(13,0,3,.node 4235264 15 31 6 54 0 [27,19,8,8] []),
  (6,0,6,row61 4647632 0 [(4,0,3,row2 4647632 1433 [])])])]),
  (3,0,7,row125 z0 0 [(19,0,0,.node 603854 5 31 5 42 0 [3,5,19] [(1,0,8,row85 z4 0 [(1,0,8,.full),
  (5,0,4,.node z4 5 31 7 46 0 [47,32,26,14] [])])])]),
  (19,0,0,.node z0 5 31 4 196 1020 [7,1,4] [])]),
  (11,0,4,.node z74 15 19 4 6 1020 [1,12] [])])]),
  (3,0,10,.node z15 5 17 1 32 0 [1] [(13,0,0,.node z10 5 17 3 96 0 [3,1] [(1,0,32,.node 60728 5 17 3 38 0 [2,1,2] [(3,0,16,.node z2 5 19 3 6 0 [3,1] [(1,0,32,.node z2 15 19 3 6 121 [5,2] [(17,0,0,row56 z0 121 [(1,0,7,row57 z0 121 [(19,0,0,.full)]),
  (19,0,0,.node z0 5 31 6 390 121 [15,22,3,12] [])])]),
  (17,0,0,.node z2 15 19 5 134 0 [19,7,1] [])])])])]),
  (13,0,0,.node z10 5 17 2 22 0 [1,1,1] [(6,0,3,.boundary),
  (7,0,8,.node z10 5 17 2 70 0 [1,1,1] [(1,0,7,row32 26882 0 [(1,0,4,.full),
  (1,0,16,.node z2 5 19 7 8 1434 [81] [(17,0,0,row3 z0 1434 [(5,0,4,row6 z0 1434 [(1,0,32,row35 z0 1434 [(19,0,0,.full)]),
  (19,0,0,row35 z3 1434 [(1,0,64,.node z3 5 31 4 38 0 [2,3,7] [])])]),
  (19,0,0,.node z0 5 31 3 200 1434 [3,1,2] [])])])]),
  (1,0,32,.node z10 15 17 3 14 0 [1,5,1] [])]),
  (1,0,7,.node z10 5 17 5 34 0 [13,11] [(1,0,8,.node 18542 5 17 4 18 0 [3,9] [(1,0,3,row12 26882 0 [(1,0,2,.node z2 15 19 1 8 1434 [1] [(17,0,0,.full)])])])]),
  (2,0,12,row13 z10 335 [(1,0,16,row13 z10 335 [])]),
  (1,0,64,.node z10 5 17 3 22 0 [1,2,3] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8487 : Good 27 s8487 :=
  sound (known := [(25,s8522)]) (table := divisorTable) (t := t8487) (by decide +kernel) (add_proven n8522 none_proven)

private def s8884 : State := (8191,0,2251799813685248,{73,127,2161,2287,8191})
private def t8884 : Trace :=
  .node z13 5 19 2 36 197 [1,1] [(7,0,1,.full),
  (1,0,16,.full),
  (1,0,3,.full),
  (5,0,4,.full),
  (3,0,3,row0 35401502 1435 [(17,0,0,.full),
  (5,0,4,.full),
  (19,0,0,.full),
  (7,0,4,.full),
  (1,0,5,row0 35401502 347 [])]),
  (17,0,0,.node z0 5 31 3 36 197 [3,3] [(11,0,1,.full),
  (5,0,16,row20 548894 197 [(1,0,32,row69 9294368 1436 [(19,0,0,.full),
  (1,0,6,.full),
  (5,0,16,row1 z75 1437 [(5,0,9,.full),
  (5,0,10,.full),
  (3,0,32,.full),
  (19,0,1,.full)]),
  (5,0,9,row3 z82 1438 [(1,0,5,row0 z82 1439 [])]),
  (5,0,10,.node 9294368 15 31 5 42 0 [8,5,17] [])]),
  (19,0,0,.node 9294368 5 31 4 166 1436 [3,2,2,5] [(1,0,6,.full),
  (1,0,64,.full),
  (5,0,16,row1 z75 1437 [(5,0,9,.full),
  (5,0,10,.full),
  (5,0,32,.full),
  (3,0,64,.full),
  (19,0,1,.full)]),
  (5,0,9,row75 z5 1440 [(5,0,16,row0 z7 1441 [(1,0,5,.full),
  (9,0,4,.full)])]),
  (5,0,10,.node z5 5 31 9 74 0 [117,65,245] [(5,0,16,row27 18588734 0 [(1,0,16,row46 z75 0 [(19,0,1,row0 z7 1442 [(9,0,2,.full)])])])])]),
  (1,0,6,.node z4 5 31 5 2 1443 [23] [(5,0,4,.node 5342432 40 31 8 34 1444 [113,135] [(5,0,3,.full)])])]),
  (19,0,0,.node 548894 5 31 8 224 197 [109,19,78] [(1,0,6,.node z9 5 31 4 50 25 [1,3,9] [(7,0,4,row58 z8 25 [(1,0,8,.node z4 15 31 4 10 1445 [13,1] [(1,0,16,.full),
  (5,0,4,.node 5342432 40 31 7 66 1444 [56,67] [(5,0,3,.full)])]),
  (1,0,32,.node z8 5 31 5 26 1443 [9,13,4] [])])])])]),
  (11,0,1,row24 z0 197 [(5,0,8,row55 z0 1446 [(1,0,16,row1 548894 197 [(19,0,0,.full),
  (1,0,3,.full)]),
  (19,0,0,row18 z3 1446 [(1,0,3,.full),
  (1,0,32,row0 9294368 1447 [(5,0,5,row34 9294368 0 [])])])]),
  (19,0,0,row120 548894 197 [(1,0,3,.node 548894 40 31 5 20 1443 [18,13] [])])]),
  (5,0,16,.node z16 5 19 4 4 197 [7] [(1,0,16,row2 z0 197 [(19,0,0,row68 z0 197 [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8884 : Good 25 s8884 :=
  sound (known := []) (table := divisorTable) (t := t8884) (by decide +kernel) none_proven

private def s8960 : State := (26407,0,288230376151711744,{11,2161,8191,9343,26407})
private def t8960 : Trace :=
  .node z0 5 31 13 10 1448 [1723,4895] [(1,0,16,.full),
  (5,0,2,.full),
  (2,0,3,.full),
  (17,0,0,.full),
  (5,0,4,.full),
  (19,0,0,.node 1644368 5 31 3 98 1449 [3,1,1] [(7,0,4,row1 z5 1450 [(1,0,16,.full),
  (4,0,5,.full),
  (1,0,32,.full),
  (4,0,9,.full),
  (9,0,8,.node 46131668 5 31 4 74 1451 [3,3,5] [(5,0,8,.full),
  (2,0,17,row26 108163064 224 [(3,0,8,.node 108163064 5 31 3 6 0 [3,3] [])])]),
  (5,0,16,row89 46131668 23 [(2,0,17,row50 46131668 224 [])])]),
  (1,0,32,.node 13520384 40 31 7 22 1452 [52,68,5] [(4,0,9,.full),
  (4,0,17,.full),
  (6,0,5,.full),
  (9,0,16,.node 46137212 5 31 4 82 1453 [3,3,5] [(1,0,6,row56 108163064 347 [(2,0,5,.full),
  (10,0,3,row1 108163064 1454 [(3,0,2,.full)]),
  (3,0,8,row27 z81 0 [(15,0,2,.node z81 40 31 6 6 1455 [46,15] [])])]),
  (2,0,17,.node 92274422 15 31 6 26 1456 [12,13,36] [(1,0,16,.node 108163064 15 31 4 10 1457 [7,7] [(3,0,8,row1 612228104 1458 [(3,0,5,.full),
  (15,0,4,.full),
  (3,0,6,row8 z1 1459 [(31,0,0,row8 z1 1459 [])])])])])])]),
  (4,0,9,row58 1644368 0 [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8960 : Good 23 s8960 :=
  sound (known := []) (table := divisorTable) (t := t8960) (by decide +kernel) none_proven

private def s8956 : State := (3301,0,34359738368,{11,73,2161,3301})
private def t8956 : Trace :=
  .node z15 5 17 4 20 0 [9,4] [(13,0,0,.node z10 5 17 2 24 0 [1,2] [(7,0,2,.node 69152 40 17 7 18 1460 [83,39] [(1,0,8,.full),
  (3,0,4,.boundary),
  (5,0,2,.node z2 5 19 2 40 0 [2,1] [(17,0,0,.node z2 5 19 4 40 0 [8,3] [])])]),
  (1,0,16,.node 26408 5 17 2 12 0 [1,2] [(3,0,8,.node 52814 15 17 6 12 0 [18,39] [(1,0,16,row37 z2 0 [(5,0,4,row97 z74 30 [(17,0,0,row53 z0 30 [(11,0,2,.node 720764 15 31 4 52 1461 [1,9,5] [(19,0,0,.full),
  (3,0,8,.full),
  (2,0,3,.full)]),
  (19,0,0,.node z0 15 31 7 226 252 [37,49,7,26] [])]),
  (11,0,2,row57 z0 0 [(19,0,0,.node z0 5 31 4 82 0 [4,6,3] [])])]),
  (2,0,5,.node z2 5 19 3 2 11 [5] [(17,0,0,row7 z74 11 [(11,0,1,row0 z0 11 [(19,0,0,row70 z0 606 [])])])]),
  (17,0,0,row37 z2 0 [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8956 : Good 26 s8956 :=
  sound (known := [(23,s8960)]) (table := divisorTable) (t := t8956) (by decide +kernel) (add_proven n8960 none_proven)

private def s8432 : State := (73,0,67108864,{11,13,23,47,73})
private def t8432 : Trace :=
  .node 128 15 13 9 30 0 [90,43,274,94] [(3,0,2,.full),
  (7,0,0,.node 2288 15 13 8 44 0 [131,60,46] [(4,0,4,.full),
  (2,0,3,.full),
  (4,0,8,.full),
  (1,0,9,.boundary),
  (6,0,4,.boundary),
  (7,0,2,.node z15 5 17 4 20 0 [7,5] [(1,0,6,.full),
  (13,0,0,.node 8648 40 17 7 156 270 [13,3,55,54] [(3,0,6,.node z10 5 17 4 68 0 [5,7] [(7,0,2,row38 17294 0 [(1,0,8,.node 17294 15 17 2 6 270 [1,1] [(1,0,8,.full)]),
  (1,0,16,.node 17294 15 17 4 18 270 [3,9] [])]),
  (1,0,16,row28 17294 0 [(1,0,16,row28 18542 0 [(1,0,6,row7 z2 270 [(17,0,0,row11 z2 0 [])])])])])])]),
  (1,0,12,row116 z15 0 [(4,0,3,row116 9344 0 [(13,0,0,.boundary),
  (7,0,1,row12 69152 0 [(5,0,2,row67 z2 0 [(17,0,0,row5 z0 0 [(19,0,0,.node z0 5 31 7 112 0 [64,9,34] [])])])])]),
  (1,0,10,.boundary),
  (3,0,6,.node 7592 15 13 2 24 0 [1,1] []),
  (13,0,0,.node 9152 5 17 3 72 0 [3,3] [(6,0,3,.node 9344 5 17 4 50 0 [3,7,4] [(7,0,1,.node 9344 15 17 8 28 0 [21,147,77] [])])])]),
  (4,0,3,row116 z15 0 [(13,0,0,.node z15 15 17 7 74 0 [50,36,35] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n8432 : Good 29 s8432 :=
  sound (known := [(27,s8438),(27,s8487),(25,s8884),(26,s8956)]) (table := divisorTable) (t := t8432) (by decide +kernel) (add_proven n8438 (add_proven n8487 (add_proven n8884 (add_proven n8956 none_proven))))

private def s9084 : State := (131071,0,302231454903657293676544,{103,127,367,1627,6007,8191,131071})
private def t9084 : Trace :=
  .node z13 15 19 8 214 0 [74,91,35,37,7] [(11,0,1,.node 372872 5 19 2 40 0 [1,1] [(5,0,16,.node z16 15 19 3 40 0 [5,1] [(3,0,3,.node z0 5 31 3 66 0 [3,3] [(1,0,16,row27 z28 0 [(19,0,0,.node 833024 15 31 5 136 1462 [6,23] [(1,0,16,.node z4 5 31 2 196 1463 [1,1,1] [(9,0,1,.full),
  (1,0,32,.full),
  (5,0,4,.node z5 5 31 2 196 1462 [1,1,1] [(5,0,16,.node z5 5 31 4 100 1464 [3,5,4] [])])]),
  (9,0,1,.node z3 15 31 4 198 0 [1,10,3,1] [(1,0,32,.full)])]),
  (1,0,16,.node z28 15 31 5 74 0 [23,5,1] [])]),
  (19,0,0,.node z28 15 31 5 138 0 [14,3,11] [(1,0,32,.node 833024 5 31 4 72 0 [3,9] [(9,0,1,.node z3 5 31 3 36 0 [3,1] [(1,0,16,.node z4 5 31 4 102 0 [3,2,5,2] [(5,0,2,.full)])])])])]),
  (1,0,64,row3 z0 0 [(19,0,0,.node z0 5 31 5 296 0 [12,3,9] [])])]),
  (3,0,3,row135 z0 0 [(19,0,0,.node z0 5 31 6 202 0 [14,15,14,11] [])])]),
  (5,0,32,.node 372872 5 19 4 146 0 [2,4,5] [(1,0,9,.node 372872 40 19 6 112 0 [4,32,25] [(3,0,3,row43 z0 0 [(1,0,4,.node z0 5 31 3 24 0 [3,3] [(19,0,0,.node 670322 15 31 5 84 236 [3,16,11] [(1,0,4,.node z28 5 31 7 36 0 [20,79] [(1,0,4,.node z3 5 31 5 84 0 [16,5,3] [(1,0,8,.full)])])])]),
  (19,0,0,.node z0 15 31 6 116 0 [4,22,20,15] [])])]),
  (3,0,6,.node z16 15 19 7 86 0 [30,39,8,41] [(1,0,16,row69 z0 0 [(19,0,0,.node z0 5 31 7 166 0 [22,31,33,24] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9084 : Good 22 s9084 :=
  sound (known := []) (table := divisorTable) (t := t9084) (by decide +kernel) none_proven

private def s9042 : State := (1627,0,35184372088832,{103,127,367,751,1627})
private def t9042 : Trace :=
  .node z15 5 17 3 10 0 [3,3] [(1,0,16,.node z0 5 31 3 26 0 [1,1,3] [(3,0,8,.full),
  (13,0,0,.full),
  (5,0,4,.full),
  (7,0,1,.full),
  (1,0,3,.full),
  (17,0,0,.full),
  (1,0,10,row0 2680472 0 [(11,0,1,.full),
  (19,0,0,.full),
  (5,0,3,.full),
  (3,0,5,row16 21443768 256 [(1,0,4,.full),
  (3,0,4,row4 z1 1465 [(1,0,3,.full),
  (31,0,0,row4 z1 1466 [])])])]),
  (11,0,1,.node 551234 15 31 5 10 0 [18,11] [(3,0,3,.full),
  (19,0,0,.full),
  (1,0,6,.full)]),
  (3,0,6,.node 618824 5 31 5 22 0 [7,3,19] [(19,0,0,row35 2680472 0 [(3,0,3,.full),
  (1,0,8,.full),
  (1,0,16,.node 6152192 15 31 3 6 317 [2,5] [(3,0,5,.full),
  (13,0,2,.full)]),
  (3,0,5,.node 2680472 5 31 6 26 0 [21,8,30] [])]),
  (3,0,3,row0 z28 0 [(1,0,2,row0 z66 317 [(5,0,4,.full)])])]),
  (19,0,0,.node 618824 5 31 3 82 0 [2,1,3] [(1,0,12,row27 z3 966 [(1,0,8,.node z3 15 31 5 10 1467 [16,13] [])]),
  (3,0,9,.node 618824 5 31 3 18 0 [1,5] [])])]),
  (3,0,8,.node z45 5 17 5 2 0 [23] [(13,0,0,.node z2 15 19 6 86 0 [21,13,6,21] [(5,0,4,.full),
  (7,0,1,.full),
  (1,0,32,.full),
  (1,0,3,.full),
  (17,0,0,.boundary)]),
  (5,0,4,row13 z30 0 [(7,0,1,.full),
  (1,0,3,.node z49 40 17 2 2 0 [3] [(1,0,8,row24 z0 358 [(17,0,0,.full),
  (19,0,0,.node 833024 15 31 9 48 1462 [182,297] [(9,0,1,row52 z43 0 [(1,0,8,row0 106626944 87 [(5,0,4,.full),
  (7,0,4,.full),
  (9,0,4,.full),
  (13,0,1,.full),
  (7,0,8,.node 106626944 5 31 5 48 1468 [6,15] [])]),
  (5,0,4,row65 z43 0 [])])])])])])]),
  (13,0,0,row13 z10 0 [(5,0,4,row101 z30 0 [(7,0,1,.node z2 5 19 2 26 0 [1,1,1] [(1,0,8,.full),
  (17,0,0,.node z2 5 19 8 26 0 [79,23,93] [])]),
  (1,0,16,.node z30 5 17 2 6 0 [1,1] [(1,0,3,row2 z0 0 [(1,0,16,.full),
  (17,0,0,.full),
  (19,0,0,.node z0 5 31 3 68 0 [3,3] [])])]),
  (1,0,3,.node z30 15 17 4 44 0 [1,3,11] [])]),
  (7,0,1,.node z10 5 17 1 32 0 [1] [(1,0,16,row13 z10 0 [])]),
  (1,0,32,.node z10 5 17 4 2 0 [11] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9042 : Good 25 s9042 :=
  sound (known := [(22,s9084)]) (table := divisorTable) (t := t9042) (by decide +kernel) (add_proven n9084 none_proven)

private def s9024 : State := (367,0,549755813888,{11,37,47,103,127,367})
private def t9024 : Trace :=
  .node 824 5 13 3 2 0 [5] [(1,0,32,.node 1628 5 13 2 20 0 [1,1] [(4,0,4,.full),
  (3,0,8,.full),
  (1,0,5,.full),
  (2,0,3,row28 z15 0 [(1,0,16,.full),
  (13,0,0,row28 z10 0 [(7,0,2,row101 z10 0 [(1,0,16,.node z2 5 19 4 18 0 [9,2] [(17,0,0,.node 137804 5 19 4 22 27 [5,2,3] [(2,0,5,row2 z0 0 [(19,0,0,.node z0 5 31 5 164 0 [12,3,9] [])])])])]),
  (1,0,32,row28 z30 0 [(1,0,6,row13 z49 0 [(1,0,16,row13 z49 358 [])])])])])]),
  (4,0,4,.node 1628 15 13 6 108 0 [18,10,11,21] [(3,0,4,.full),
  (2,0,3,.boundary)]),
  (3,0,8,.node 1628 5 13 2 36 0 [1,1] [(1,0,5,.node z45 40 17 9 22 240 [458,35,7] [(13,0,0,.full),
  (3,0,16,.full),
  (1,0,3,.full),
  (5,0,4,.full)]),
  (2,0,3,row32 z15 0 [(1,0,16,row12 z45 0 [(13,0,0,.full),
  (5,0,4,.node z45 5 17 3 2 0 [3] [])]),
  (13,0,0,.node z15 5 17 9 72 0 [183,219] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9024 : Good 27 s9024 :=
  sound (known := [(25,s9042)]) (table := divisorTable) (t := t9024) (by decide +kernel) (add_proven n9042 none_proven)

private def s9178 : State := (131071,0,2361183241434822606848,{73,103,127,367,523,16381,131071})
private def t9178 : Trace :=
  .node z4 5 31 4 238 1469 [2,2,2,4,3,1] [(11,0,1,.full),
  (11,0,2,.full),
  (5,0,3,.full),
  (3,0,12,.full),
  (19,0,0,.full),
  (7,0,3,.full),
  (5,0,10,.full),
  (5,0,18,.full),
  (5,0,20,.full),
  (5,0,64,.node z75 5 31 4 110 1470 [2,5,2,2,3] [(15,0,16,.node z20 15 31 3 40 1471 [4,3] [(11,0,16,.full),
  (3,0,32,.full),
  (19,0,1,.node z53 5 58 2 6 1472 [1,2] [(19,0,1,.full),
  (5,0,10,.full),
  (13,0,6,.full),
  (1,0,11,.full),
  (17,0,3,.full),
  (31,0,0,.full),
  (25,0,2,.full),
  (25,0,4,.node 17042530304 5 58 2 18 1473 [2,1] [(13,0,6,.node 17042530304 5 58 3 6 0 [5,1] [])])]),
  (19,0,2,.node 303792128 5 31 4 12 0 [5,5] [(5,0,10,.full),
  (7,0,9,row84 z1 137 [(13,0,3,.full),
  (3,0,32,.node z1 40 56 7 14 137 [92,30,3] [(31,0,0,.node 54865689608 5 60 3 12 1474 [1,4] [(25,0,1,.full),
  (25,0,2,.full),
  (3,0,17,row95 z103 1475 [(15,0,2,.full)])])]),
  (31,0,0,.node z1 5 56 3 70 0 [4,1,1] [])]),
  (15,0,3,row0 303792128 10 [])])]),
  (11,0,32,.node z75 5 31 6 38 0 [7,31,13] [(3,0,32,.node z20 15 31 9 170 1476 [152,86,217,29] [(19,0,1,.full),
  (19,0,2,row59 z110 1477 [(11,0,9,.full),
  (11,0,10,.full),
  (15,0,3,row2 z17 10 [(5,0,8,.node z17 5 31 3 4 0 [3] [])]),
  (13,0,9,.node z110 15 31 9 22 1478 [89,29,343] [(13,0,3,row4 z1 1479 [(5,0,2,.full),
  (31,0,0,row4 z1 355 [])])]),
  (13,0,6,.node z110 5 31 3 20 0 [1,4] [])])]),
  (19,0,1,row2 z20 1480 [(19,0,1,row1 136030208 0 [(11,0,5,.node 136030208 15 31 2 2 358 [1] [])])])]),
  (3,0,64,.node z20 5 31 4 106 982 [3,3,2,4] [(19,0,1,.node z62 5 31 9 20 1476 [41,339] [(19,0,1,.node 136030208 5 31 3 34 0 [3,2] [(5,0,9,.full),
  (3,0,12,.full),
  (11,0,5,row0 z17 358 [(5,0,4,row77 z17 0 [])])]),
  (5,0,18,row5 z62 1480 [])]),
  (19,0,2,.node z62 5 31 4 54 0 [2,1,7,3] [(5,0,18,.node z62 15 31 6 18 0 [53,5] [])])]),
  (19,0,1,.node z75 15 31 4 54 0 [7,2,2,4] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9178 : Good 22 s9178 :=
  sound (known := []) (table := divisorTable) (t := t9178) (by decide +kernel) none_proven

private def s9316 : State := (262111,0,75557863725914323419136,{103,367,523,18541,131071,262111})
private def t9316 : Trace :=
  row74 z0 0 [(1,0,32,row54 1723808 0 [(19,0,0,.full),
  (5,0,3,.node z73 5 31 4 46 0 [2,3,6,3] [(7,0,2,row57 4746494 0 [(5,0,2,.node z39 5 31 3 42 0 [3,2,2] [(1,0,8,.node z78 5 31 3 40 0 [3,2] [(3,0,4,.full),
  (15,0,1,.full),
  (3,0,8,.full),
  (5,0,4,.full)]),
  (3,0,4,row5 z51 0 [(15,0,1,.node z51 5 31 5 8 0 [23] [])])]),
  (1,0,16,.node 4746494 15 31 9 22 0 [161,42,285] [])])]),
  (5,0,5,.node 1723808 15 31 8 12 0 [170,69] [])]),
  (19,0,0,row54 1723808 0 [(1,0,64,.node z73 5 31 4 56 0 [2,3,7] [(5,0,3,.full),
  (5,0,5,.node 9492992 5 31 2 76 0 [1,1,1] [(7,0,2,.full),
  (5,0,4,.full),
  (9,0,2,.node 9492992 5 31 7 36 1481 [42,51] [])]),
  (7,0,8,row58 4746494 0 [(5,0,8,.node z51 5 31 5 130 0 [9,14] [(1,0,32,.full),
  (15,0,4,.node z6 5 31 8 2 408 [175] [(3,0,32,.node z20 5 31 2 144 1482 [1,1] [(19,0,1,.full)])])]),
  (1,0,64,row15 z51 0 [(15,0,4,.node z51 5 31 6 10 408 [27,20] [])])])]),
  (5,0,3,.node z73 5 31 5 110 0 [3,5,11,3,5] [(7,0,2,.node 4746494 5 31 4 50 0 [3,3,5] [(5,0,2,.node z5 5 31 4 82 0 [6,3,3] [(1,0,16,.node z78 5 31 3 80 0 [3,2] [(3,0,8,.full),
  (5,0,4,.full),
  (15,0,1,.full),
  (3,0,16,.full),
  (5,0,8,.full)]),
  (3,0,8,.node z5 40 31 5 34 0 [20,11] [(5,0,4,.node z51 15 31 2 16 0 [3] [(15,0,1,row4 z1 0 [(3,0,4,.full),
  (31,0,0,row4 z1 0 [])])])]),
  (5,0,4,.node z5 15 31 5 42 0 [15,7,8] [])]),
  (1,0,32,.node z39 5 31 5 54 0 [10,3,10,5] [(3,0,16,row50 z5 0 [(5,0,8,row2 z51 0 [(15,0,1,.node z51 40 31 5 10 0 [27,3] [])])])])])]),
  (5,0,5,.node z73 5 31 3 44 0 [1,3,1] [(7,0,2,.node z73 40 31 7 116 0 [56,15,5,50] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9316 : Good 21 s9316 :=
  sound (known := []) (table := divisorTable) (t := t9316) (by decide +kernel) none_proven

private def s9293 : State := (131071,0,2361183241434822606848,{103,367,523,8191,18541,131071})
private def t9293 : Trace :=
  row74 z0 0 [(11,0,1,row54 z9 0 [(5,0,4,.full),
  (19,0,0,.node z73 5 31 5 180 0 [4,6,13,4] [(7,0,4,.full),
  (1,0,64,.full),
  (7,0,8,row123 4746494 0 [(5,0,8,.node z51 5 31 4 140 0 [5,1,6] [(1,0,32,.full),
  (5,0,16,row48 z6 0 [(15,0,2,row1 96195104 0 [(3,0,16,.full),
  (5,0,3,.full)]),
  (3,0,32,row1 34271144 0 [(3,0,6,row0 z17 1483 [(5,0,16,row1 z17 0 [])])])]),
  (15,0,2,.node z51 15 31 5 66 0 [7,21] [])]),
  (1,0,64,row61 z5 0 [(5,0,32,.node z51 5 31 3 28 0 [3,1,2] [(15,0,2,row45 z7 0 [(9,0,4,.node z7 15 31 6 146 0 [43,7,9] [])])])])])]),
  (7,0,4,row19 z8 0 [(1,0,32,.node z8 15 31 4 28 0 [1,10,4] [])])]),
  (5,0,8,.boundary),
  (19,0,0,.node z0 5 31 6 242 0 [9,20,9,4,14] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9293 : Good 22 s9293 :=
  sound (known := [(21,s9316)]) (table := divisorTable) (t := t9293) (by decide +kernel) (add_proven n9316 none_proven)

private def s9373 : State := (52321,0,36028797018963968,{73,367,523,8191,52321})
private def t9373 : Trace :=
  .node z13 5 19 3 48 358 [3,1] [(7,0,4,.full),
  (17,0,0,.node z0 5 31 4 112 0 [7,4,2] [(11,0,1,.full),
  (5,0,8,row110 z51 0 [(1,0,32,.full),
  (19,0,0,.full),
  (5,0,8,.full),
  (5,0,16,.full),
  (7,0,8,.node z51 40 31 12 82 408 [2307,1285,412] [(15,0,4,row0 z107 1484 [(19,0,1,.full),
  (9,0,4,.full),
  (5,0,16,.node z107 5 31 2 2 1485 [1] [])])]),
  (15,0,4,.node z51 15 31 4 26 408 [4,9,2] [])]),
  (19,0,0,row81 z3 0 [(7,0,8,.node z8 5 31 4 120 0 [2,3,5,2] [(1,0,32,row110 z51 0 [(5,0,8,.full),
  (1,0,32,.full),
  (5,0,16,.full),
  (7,0,8,.node z75 5 31 3 146 0 [2,3,1] [(15,0,4,row20 z107 137 [(19,0,1,.full),
  (9,0,4,.full),
  (5,0,32,row35 612366632 1485 [(3,0,17,.node 612366632 15 31 4 42 0 [7,4,2] [])])]),
  (19,0,1,.node z75 5 31 4 72 0 [8,3] [])]),
  (15,0,4,.node z51 15 31 5 26 0 [7,17,4] [])]),
  (5,0,8,.node z8 15 31 7 58 0 [9,18,73,19] [(1,0,32,.node z51 5 31 3 18 0 [3,2] [(5,0,8,.full),
  (5,0,16,row1 z7 0 [(15,0,4,.full),
  (19,0,1,row0 z7 1486 [(9,0,4,.full)]),
  (9,0,8,row111 78190592 1487 [(11,0,5,row6 78190592 1486 [])])]),
  (15,0,4,row46 z75 1487 [(19,0,1,row1 z7 0 [(9,0,2,.full)])])])]),
  (1,0,64,.node z4 5 31 3 90 0 [1,1,3,1] [(5,0,16,.node z4 15 31 7 186 0 [10,22,56,23,12] [])])]),
  (1,0,64,.node z43 5 31 3 104 0 [1,2,3] [(5,0,16,.node z43 15 31 5 42 0 [3,5,19] [])])])]),
  (11,0,1,row19 z0 0 [(5,0,4,.node z0 15 31 8 12 0 [21,214] [(1,0,16,.full),
  (19,0,0,.full)]),
  (19,0,0,row70 z9 0 [(7,0,4,.node z3 5 31 3 72 0 [3,3] [(1,0,16,.node z43 5 31 6 44 0 [5,11,37] [(5,0,4,row2 z8 0 [(1,0,8,row0 z51 1488 [(15,0,2,row0 z51 1489 [])])])])])])]),
  (5,0,8,.node z16 15 19 1 16 0 [1] [(1,0,16,row5 z0 0 [(19,0,0,row70 z0 0 [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9373 : Good 22 s9373 :=
  sound (known := []) (table := divisorTable) (t := t9373) (by decide +kernel) none_proven

private def s9169 : State := (8191,0,9007199254740992,{73,103,127,367,523,8191})
private def t9169 : Trace :=
  .node z30 15 17 9 110 0 [147,63,33,191,65] [(7,0,1,.full),
  (5,0,8,.full),
  (7,0,2,.full),
  (1,0,32,row26 z0 197 [(1,0,5,.full),
  (1,0,6,.full),
  (7,0,16,.full),
  (3,0,5,.full),
  (17,0,0,.boundary),
  (11,0,1,row47 z31 97 [(11,0,1,.full),
  (3,0,6,.full),
  (19,0,0,.full),
  (5,0,5,.node 2125472 5 31 4 44 0 [4,3,6] [(5,0,3,.full)])]),
  (11,0,2,row2 z0 197 [(3,0,6,row89 z28 0 [(19,0,0,.full),
  (1,0,16,.full)]),
  (19,0,0,.node z3 5 31 5 148 439 [19,2,3] [(1,0,64,.node 2125472 5 31 4 50 1490 [3,5,3] [(5,0,10,.full)])])]),
  (5,0,3,row1 z0 0 [(3,0,3,row3 z28 0 [(19,0,0,.full),
  (1,0,8,.full)]),
  (19,0,0,row45 z3 0 [(1,0,32,row106 2125472 0 [(5,0,5,row44 4250942 0 [(1,0,16,row2 7699424 0 [(5,0,4,.node 7699424 15 31 5 36 157 [21,8] [])])])])])]),
  (3,0,12,.node z0 5 31 3 38 0 [3,1,3] [(19,0,0,.node z28 15 31 6 78 0 [21,13,2,24] [(1,0,16,row2 z3 0 [(7,0,3,row16 1924862 0 [(1,0,4,.node z11 5 31 6 2 0 [45] [(1,0,8,.full),
  (15,0,1,.full),
  (5,0,4,.full),
  (11,0,2,.full)]),
  (1,0,16,.node 1924862 5 31 4 30 0 [3,3,4,3] [])]),
  (1,0,16,.node z3 5 31 10 12 439 [705,77] [])])])]),
  (19,0,0,.node z0 5 31 3 142 0 [2,1,1,2] [])]),
  (1,0,5,.node z29 5 19 8 16 0 [163] [(7,0,4,.node 9492992 15 31 5 22 0 [19,7,4] [(17,0,0,.full),
  (11,0,1,.full),
  (5,0,4,.full),
  (19,0,0,.full),
  (7,0,4,.full),
  (5,0,3,.full),
  (7,0,8,.full),
  (3,0,5,.full),
  (9,0,8,.node z20 5 31 4 4 1491 [11] [(1,0,10,row4 z1 1492 [(19,0,1,.full),
  (5,0,8,.full),
  (31,0,0,.full)]),
  (19,0,1,row4 z1 1493 [(5,0,3,.full),
  (31,0,0,row8 z1 367 [])])])]),
  (17,0,0,.boundary),
  (11,0,1,.node z13 5 19 3 24 0 [3,2] [(5,0,4,.node z16 40 19 3 12 0 [1,5] [(1,0,16,row3 z0 0 [(19,0,0,.node z0 5 31 8 72 0 [74,123] [])])])])]),
  (1,0,6,.node z2 5 19 2 18 0 [2,1] [(1,0,16,.boundary),
  (7,0,4,.node z74 5 19 3 8 0 [5] [(17,0,0,.node z13 15 19 3 72 0 [5,1] [(11,0,1,row30 z9 0 [(5,0,2,.full),
  (19,0,0,.full),
  (7,0,2,.node z8 5 31 6 20 0 [12,37] [(1,0,32,row24 z68 790 [(5,0,8,.full),
  (9,0,2,row0 z7 1489 [(1,0,3,.full),
  (9,0,4,.full)])])])]),
  (5,0,4,row6 z0 0 [(1,0,32,row6 z0 0 [(19,0,0,row141 z4 0 [(1,0,64,.full),
  (5,0,16,.node z4 5 31 5 202 0 [4,10,8,5] [])])]),
  (19,0,0,.node z0 5 31 5 160 0 [5,17] [])])]),
  (11,0,1,row121 z13 0 [(5,0,2,row0 z0 0 [(1,0,16,row0 z0 0 [(19,0,0,row2 z3 0 [(1,0,32,row2 z3 0 [])])]),
  (19,0,0,row9 z0 0 [])])])]),
  (17,0,0,.node z2 15 19 3 18 0 [4,3] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9169 : Good 24 s9169 :=
  sound (known := [(22,s9178),(22,s9293),(22,s9373)]) (table := divisorTable) (t := t9169) (by decide +kernel) (add_proven n9178 (add_proven n9293 (add_proven n9373 none_proven)))

private def s9455 : State := (9343,0,140737488355328,{103,127,367,523,9343})
private def t9455 : Trace :=
  .node z30 5 17 2 18 0 [1,2] [(5,0,4,.full),
  (7,0,1,row7 372872 0 [(7,0,4,.full),
  (17,0,0,.node 3348482 15 31 6 108 1494 [6,9,10,35] [(3,0,3,.full),
  (19,0,0,.full),
  (5,0,5,row43 9676322 23 [(5,0,8,.full),
  (1,0,16,.full),
  (1,0,5,.full)]),
  (1,0,17,row61 z4 23 [(5,0,8,row3 39091112 23 [(15,0,2,.full),
  (3,0,16,.full),
  (3,0,6,row33 312728888 0 [(3,0,8,row8 z1 0 [(9,0,2,row8 z1 0 [(31,0,0,.full)]),
  (31,0,0,row8 z1 0 [])])])])])]),
  (3,0,3,row5 z0 0 [(19,0,0,.node z0 15 31 3 48 0 [4,3] [])])]),
  (1,0,3,.node z49 15 17 2 4 0 [3] [(1,0,8,.node 66944 15 17 1 16 358 [1] [(7,0,2,row7 z2 358 [(17,0,0,row30 z0 0 [(19,0,0,row42 z3 0 [(1,0,32,.node z3 15 31 3 40 23 [5,2] [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9455 : Good 24 s9455 :=
  sound (known := []) (table := divisorTable) (t := t9455) (by decide +kernel) none_proven

private def s9164 : State := (131,0,17179869184,{23,73,103,127,131})
private def t9164 : Trace :=
  .node 524 5 13 2 10 0 [1,2] [(4,0,1,.node 734 15 13 10 38 0 [73,843,60] [(2,0,8,.node 13184 5 17 2 40 0 [2,1] [(1,0,8,.full),
  (3,0,2,.full),
  (13,0,0,.boundary),
  (7,0,1,.boundary),
  (5,0,8,row112 z30 0 [(7,0,2,.node 74168 40 17 6 6 0 [55,4] [(1,0,3,.full),
  (7,0,4,.node z2 15 19 3 2 0 [7] [(3,0,3,row0 z0 0 [(17,0,0,.full),
  (19,0,0,.full)]),
  (17,0,0,.node z74 15 19 3 70 197 [3,1,2] [(11,0,1,row53 3348482 0 [(19,0,0,.full),
  (1,0,5,row46 3348482 0 [])])])]),
  (3,0,3,row7 z2 0 [(17,0,0,row7 z2 0 [])])]),
  (1,0,5,.node 18542 5 17 7 6 0 [25,74] []),
  (1,0,6,.node z49 5 17 2 6 0 [1,2] [(1,0,8,.node z49 40 17 5 22 358 [9,21,1] [])])]),
  (7,0,2,.node 13184 5 17 8 18 0 [153,49] [])]),
  (1,0,16,.node 824 5 13 3 6 0 [3,2] [(3,0,2,.full)])]),
  (2,0,16,.node 524 15 13 6 14 0 [20,4,37] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9164 : Good 27 s9164 :=
  sound (known := [(24,s9169),(24,s9455)]) (table := divisorTable) (t := t9164) (by decide +kernel) (add_proven n9169 (add_proven n9455 none_proven))

private def s9582 : State := (1048573,0,649037107316853453566312041152512,{23,4831,5503,6007,8191,26161,131071,1048573})
private def t9582 : Trace :=
  .node z71 5 31 4 192 1127 [3,8] [(4,0,3,.node z68 5 31 3 36 322 [3,2] [(1,0,64,.full),
  (5,0,16,.full),
  (9,0,8,row47 66113042 322 [(13,0,2,row6 z7 322 [(9,0,4,.full)]),
  (1,0,3,row5 z7 0 [(9,0,2,.node z12 5 31 5 12 367 [7,15] [(3,0,32,row104 910237184 1495 [(9,0,4,row36 z1 367 [(11,0,2,row22 z1 367 [(31,0,0,row22 z1 367 [])]),
  (31,0,0,row36 z1 367 [])])])])])])]),
  (4,0,5,.node z4 40 31 6 52 1496 [12,41,9] [(5,0,16,.full)])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9582 : Good 18 s9582 :=
  sound (known := []) (table := divisorTable) (t := t9582) (by decide +kernel) none_proven

private def s9548 : State := (524287,0,324518553658426726783156020576256,{23,4831,5503,6007,8191,26161,131071,524287})
private def t9548 : Trace :=
  .node z3 15 31 8 466 0 [161,5,16,49,13] [(7,0,16,.node z8 5 31 6 224 0 [10,31,8] [(1,0,64,.full),
  (4,0,3,row61 z5 322 [(1,0,32,.full),
  (1,0,64,.full),
  (5,0,8,.full),
  (9,0,4,row46 66113042 322 [(5,0,8,.full),
  (13,0,2,row6 z7 322 [(9,0,2,.full)]),
  (1,0,3,row5 z7 0 [(9,0,1,row3 z12 0 [(3,0,32,.node 910237184 5 31 2 4 0 [1] [(9,0,4,.node z1 5 56 2 68 0 [1,1] [(31,0,0,.node z1 5 56 2 68 0 [1,1] [])])])])])]),
  (5,0,16,.node 49209344 5 31 6 18 322 [23,25] [(13,0,2,.node 49209344 15 31 4 42 322 [1,12,1] [])])]),
  (4,0,5,.node z68 5 31 5 52 556 [5,4,15] [(1,0,32,.full),
  (5,0,8,.full),
  (9,0,4,row48 z5 1128 [(5,0,8,row3 58039634 1497 [(13,0,2,.node 49209344 40 31 8 12 1498 [243,3] []),
  (1,0,3,row55 58039634 106 [])])])]),
  (1,0,128,.node z68 5 31 4 208 0 [3,2,7] [(5,0,32,.full),
  (2,0,33,row3 z5 1218 [(9,0,8,.node 49209344 5 31 4 10 1218 [3,8] [(5,0,8,.full),
  (13,0,4,row0 49209344 1499 [])]),
  (5,0,16,row46 z5 1499 [])]),
  (9,0,16,row43 z5 0 [(5,0,32,.node z5 15 31 6 48 1500 [34,23] [])])])]),
  (1,0,128,.boundary)]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9548 : Good 19 s9548 :=
  sound (known := [(18,s9582)]) (table := divisorTable) (t := t9548) (by decide +kernel) (add_proven n9582 none_proven)

private def s9598 : State := (154591,0,151115727451828646838272,{23,5503,6007,8191,26161,154591})
private def t9598 : Trace :=
  .node z0 5 31 4 82 0 [2,6,5] [(5,0,8,.node 1236728 40 31 11 26 0 [1689,71,241] [(1,0,32,.full),
  (19,0,0,.full),
  (3,0,16,row65 z68 0 [(4,0,3,.full),
  (1,0,32,.full),
  (9,0,8,.full)])]),
  (19,0,0,.node z3 5 31 5 66 0 [7,17] [(7,0,8,.node 1236728 5 31 5 146 0 [11,2,12] [(1,0,32,.node z71 15 31 6 88 0 [3,8,48] [(3,0,16,.node z68 5 31 4 10 0 [3,8] [(4,0,3,.full),
  (1,0,16,.full),
  (1,0,64,.full),
  (9,0,8,.full)]),
  (4,0,3,.node z8 5 31 3 6 556 [1,3] [(1,0,8,.full)])]),
  (3,0,16,.node z8 5 31 5 176 0 [3,3,18] [(4,0,3,row40 2473454 556 [(1,0,8,row21 z5 1128 [(1,0,8,.full),
  (9,0,2,.full),
  (5,0,4,.full)]),
  (1,0,16,.node z68 15 31 5 10 1128 [8,21] [(9,0,2,.node z5 5 31 5 2 1128 [21] [(5,0,2,.full)])])]),
  (1,0,32,row106 2473454 0 [(1,0,32,.node z68 15 31 3 40 0 [2,5] [(9,0,8,row3 z5 0 [(5,0,8,row2 66113042 11 [(13,0,4,.full),
  (1,0,6,.full)])])])])])]),
  (1,0,64,row45 1236728 0 [(3,0,32,.node z71 5 31 3 160 1127 [1,5] [(4,0,3,row3 2473454 556 [(1,0,16,row1 z68 556 [(9,0,4,row99 z68 1128 [])])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9598 : Good 20 s9598 :=
  sound (known := []) (table := divisorTable) (t := t9598) (by decide +kernel) none_proven

private def s9641 : State := (9661,0,576460752303423488,{23,103,127,5503,6007,9661})
private def t9641 : Trace :=
  .node z30 5 17 3 6 0 [3,2] [(7,0,2,.full),
  (1,0,6,row12 94208 0 [(1,0,16,row97 z2 358 [(12,0,1,row1 116067254 1501 [(17,0,0,.full),
  (19,0,0,.full),
  (5,0,8,.full),
  (7,0,8,.full),
  (9,0,8,.full),
  (13,0,2,.full),
  (1,0,3,.full),
  (1,0,6,.node 27431272448 5 59 1 4 1502 [1] [(1,0,5,.full),
  (31,0,0,.full),
  (19,0,1,.full),
  (17,0,2,.full),
  (19,0,2,row10 3761871448367 1503 [])])]),
  (17,0,0,row137 z0 0 [(19,0,0,.node z71 5 31 5 226 0 [9,6,9,3] [(1,0,64,row71 26788352 1504 [(5,0,16,.full),
  (4,0,3,.full),
  (4,0,9,.full),
  (5,0,32,.full),
  (2,0,17,.full),
  (7,0,16,.full),
  (2,0,33,row33 26788352 1218 [(9,0,8,row0 116067254 1505 [(13,0,2,.full),
  (1,0,3,.full),
  (1,0,6,.node 116067254 40 31 6 22 1219 [18,23,20] [])])]),
  (9,0,16,row42 26788352 1189 [])]),
  (5,0,16,.node 3555248 15 31 5 104 0 [2,21,6] [(4,0,3,.full),
  (4,0,9,.node z4 5 31 4 28 440 [3,2,7] [(5,0,4,.full)])]),
  (4,0,3,row42 z4 556 [(5,0,8,.node z95 5 31 3 90 556 [1,2,2,1] [(7,0,4,.node z95 5 31 5 42 556 [5,14,7] [])])])])])]),
  (12,0,1,row7 z2 0 [(17,0,0,row7 z2 0 [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9641 : Good 22 s9641 :=
  sound (known := []) (table := divisorTable) (t := t9641) (by decide +kernel) none_proven

private def s9706 : State := (9661,0,36893488147419103232,{23,43,103,127,6007,8191,9661})
private def t9706 : Trace :=
  .node z10 15 17 5 74 0 [4,23,2] [(7,0,4,.node z10 5 17 9 34 0 [220,101] [(4,0,3,.full),
  (1,0,16,.full)]),
  (4,0,3,.node z30 5 17 2 82 0 [1,1,1] [(1,0,8,row1 z0 0 [(1,0,3,.full),
  (3,0,16,.full),
  (17,0,0,.full),
  (11,0,1,.full),
  (19,0,0,row49 1237442 1506 [(1,0,64,row135 1237442 1506 [(1,0,5,.full)]),
  (1,0,5,row43 2474882 0 [(1,0,32,.node 2474882 15 31 6 50 1125 [7,20,31] [])])])]),
  (1,0,3,row37 z2 0 [(1,0,16,row35 z0 358 [(3,0,8,.full),
  (17,0,0,.full),
  (5,0,2,row5 z0 0 [(1,0,16,.node z0 5 31 7 16 0 [89] [(19,0,0,.full)]),
  (19,0,0,.node z3 5 31 3 80 0 [5,1] [(1,0,32,.node z43 15 31 3 18 0 [1,6] [(5,0,8,.full)])])]),
  (19,0,0,.node z0 5 31 4 100 0 [6,3,4] [])]),
  (3,0,8,.node z2 5 19 2 36 0 [2,1] [(17,0,0,.node z13 5 19 6 36 0 [21,15] [(5,0,2,row5 z0 0 [(1,0,32,row54 z0 0 [(19,0,0,row100 1012664 0 [(3,0,8,.node 1012664 15 31 4 88 0 [1,3,10] [])])]),
  (19,0,0,.node z0 5 31 3 176 0 [3,1,2] [])])])]),
  (17,0,0,row37 z2 0 [])])]),
  (1,0,32,.node z30 5 17 3 10 0 [3,2] [(1,0,12,row107 94208 0 [(1,0,32,.node z2 5 19 2 64 358 [1] [(12,0,1,.full),
  (17,0,0,.node z43 5 31 2 194 0 [1,1,1] [(19,0,0,.full),
  (5,0,32,.node z43 5 31 5 98 0 [11,2,11] [])])]),
  (12,0,1,row7 z2 0 [(17,0,0,row7 z2 0 [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9706 : Good 22 s9706 :=
  sound (known := []) (table := divisorTable) (t := t9706) (by decide +kernel) none_proven

private def s9530 : State := (4831,0,281474976710656,{23,43,103,127,751,4831})
private def t9530 : Trace :=
  .node z15 5 17 3 74 0 [1,2,3] [(7,0,2,.node z15 15 17 4 38 0 [1,5,9] [(3,0,8,.node 9662 5 17 3 6 0 [1,5] [(13,0,0,.node 94208 15 17 3 148 0 [2,3,2] [(1,0,8,.full),
  (7,0,2,.full),
  (1,0,64,.full),
  (1,0,6,row97 z13 0 [(1,0,32,.full),
  (12,0,1,row6 z9 1125 [(17,0,0,.full),
  (5,0,1,.full),
  (5,0,8,.full),
  (19,0,0,.full),
  (7,0,8,.full)]),
  (17,0,0,.node z0 15 31 5 226 0 [9,16,1,3] [(5,0,2,.full),
  (5,0,16,.full),
  (19,0,0,.boundary)]),
  (5,0,2,.boundary),
  (5,0,16,row114 z16 0 [(1,0,32,row1 z0 0 [(19,0,0,.node z0 5 31 2 130 0 [1,2] [])])])]),
  (12,0,1,.node z2 5 19 2 74 0 [1,1,1] [(17,0,0,.node z2 15 19 5 78 0 [8,2,11,8] [])])]),
  (1,0,8,.boundary)]),
  (13,0,0,.node z10 5 17 2 6 0 [1,2] [(1,0,16,.node z30 5 17 2 70 0 [1,1,1] [(7,0,2,.node 94208 15 17 4 36 0 [6,7] [(1,0,16,.full),
  (12,0,1,.node z2 5 19 3 18 0 [2,3] [(17,0,0,row67 190754 0 [(1,0,3,.node 190754 15 19 6 68 1125 [52,3] [])])])]),
  (1,0,32,.node z30 15 17 4 14 0 [7,4,3] [(1,0,6,row7 z2 0 [(1,0,32,.full),
  (12,0,1,row1 z0 1125 [(17,0,0,.full),
  (19,0,0,.node 6152192 5 31 2 176 1125 [1,1,1] [(1,0,64,.full),
  (13,0,1,.node 6152192 5 31 4 216 0 [3,4,4,2] [])])]),
  (17,0,0,row111 z0 0 [(19,0,0,.node z0 5 31 4 390 0 [3,2,2,6] [])])])]),
  (1,0,6,.node z30 40 17 5 82 0 [8,4,19] [])]),
  (7,0,2,row112 z10 0 [(1,0,32,row112 z10 0 [])]),
  (1,0,64,.node z10 5 17 4 38 0 [2,9,1] [])])]),
  (3,0,16,.node 9662 5 17 2 10 0 [1,2] [(13,0,0,.node z10 5 17 2 10 0 [1,2] [(1,0,16,.boundary),
  (7,0,4,row112 z10 0 [(4,0,3,.node z10 5 17 2 84 0 [1,1,1] [(1,0,8,.node 126584 40 17 3 4 0 [7] [(3,0,16,.node z2 5 19 3 68 0 [4,1] [(17,0,0,.node 154592 5 19 1 64 0 [1] [(5,0,2,.node 154592 15 19 9 226 0 [33,176,42,201] [])])])])]),
  (1,0,32,row112 z10 0 [])]),
  (4,0,3,.node z10 5 17 2 66 0 [2,1] [(1,0,16,.node z30 5 17 2 42 0 [1,1,1] [(1,0,3,row113 z49 0 [(1,0,16,.node z49 5 17 4 10 358 [5,6] [])])])]),
  (1,0,64,.node z10 5 17 3 42 0 [1,4,1] [])]),
  (1,0,16,.node 9662 5 17 4 10 0 [5,7] [])]),
  (13,0,0,.node 9662 5 17 5 138 0 [6,8,11] [(1,0,32,.node 15824 5 17 5 74 0 [2,8,15] [(7,0,4,.node 15824 5 17 3 34 0 [1,5] [(4,0,3,.node z10 5 17 1 64 0 [1] [(1,0,4,.node z10 5 17 1 32 0 [1] [])])]),
  (4,0,3,row13 z10 0 [(1,0,8,.node z10 5 17 2 34 0 [2,1] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9530 : Good 25 s9530 :=
  sound (known := [(19,s9548),(20,s9598),(22,s9641),(22,s9706)]) (table := divisorTable) (t := t9530) (by decide +kernel) (add_proven n9548 (add_proven n9598 (add_proven n9641 (add_proven n9706 none_proven))))

private def s9778 : State := (28387,0,9223372036854775808,{43,127,823,1471,8191,28387})
private def t9778 : Trace :=
  .node z0 5 31 5 42 0 [11,5,9] [(1,0,32,.full),
  (17,0,0,.full),
  (5,0,16,.node z58 5 31 3 26 0 [2,3,1] [(3,0,5,.full),
  (1,0,32,.node 7210298 15 31 4 18 1507 [7,7] [(19,0,0,.full),
  (7,0,3,.full),
  (5,0,5,.full),
  (11,0,4,.full),
  (5,0,10,row0 5978144 1508 []),
  (1,0,18,.node 7210298 15 31 6 10 1509 [9,49] [])]),
  (19,0,0,.node z70 5 31 2 144 1507 [2,1] [(7,0,3,.full),
  (1,0,64,.full),
  (5,0,5,.full),
  (11,0,4,.full),
  (5,0,10,row34 5978144 1508 []),
  (1,0,18,row6 z22 170 [(7,0,5,row0 z5 1509 [(5,0,4,row23 z5 1509 [])]),
  (3,0,6,row1 z5 1510 [(5,0,4,row1 z5 1511 [])]),
  (13,0,4,row124 z5 170 [(5,0,8,row1 z44 1509 [(1,0,16,row0 90166184 1512 [(3,0,5,row0 721329464 1513 [(3,0,16,row23 721329464 1265 [])])])])])]),
  (7,0,9,row6 8096384 1507 []),
  (3,0,12,row6 z70 1514 [(11,0,3,.node z70 40 31 9 40 1510 [291,208] [])]),
  (11,0,3,row81 z22 1507 [(13,0,2,.node z5 5 31 3 96 1507 [3,3] [(5,0,8,row34 z102 1507 [(1,0,8,.node z102 40 31 4 16 1515 [15] [])])])])]),
  (7,0,3,row35 z72 0 [(11,0,1,row5 z22 0 [(13,0,1,.node z22 15 31 5 40 0 [15,13] [])])])]),
  (3,0,5,.node z0 5 31 6 8 540 [47] [(19,0,0,.node 5978144 5 31 3 102 540 [2,2,2,1] [(7,0,4,.full),
  (1,0,32,.full),
  (5,0,3,row19 5978144 0 [])])]),
  (19,0,0,.node z9 5 31 3 138 0 [1,2,3] [(7,0,3,.node z9 5 31 5 34 0 [10,15] [(7,0,4,row73 z72 0 [(1,0,8,row41 z8 170 [(11,0,1,row3 z22 0 [(1,0,8,.full),
  (13,0,1,.node z22 15 31 5 68 0 [15,13] [])]),
  (1,0,16,.node z8 5 31 6 20 1507 [33,14] [])]),
  (11,0,1,.node z72 5 31 4 42 0 [2,2,9] [])])]),
  (7,0,16,row141 z3 0 [(1,0,32,.node z3 5 31 11 90 0 [308,729,130,586] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9778 : Good 23 s9778 :=
  sound (known := []) (table := divisorTable) (t := t9778) (by decide +kernel) none_proven

private def s9832 : State := (2161,0,8796093022208,{43,127,151,823,2161})
private def t9832 : Trace :=
  .node 5504 15 13 3 32 0 [3] [(5,0,4,row38 9662 0 [(7,0,1,.full),
  (13,0,0,.node 69152 5 17 5 98 0 [5,9,7] [(1,0,16,.full),
  (1,0,32,.full),
  (5,0,8,.node z2 5 19 4 114 0 [3,5,4,2] [(17,0,0,.node 154592 5 19 3 98 0 [2,3,1] [(5,0,8,.node 154592 40 19 10 250 0 [379,45,362,130,17,81] [])])])]),
  (1,0,16,row38 9662 0 [])]),
  (7,0,1,row38 z15 0 [(13,0,0,.node z10 5 17 3 80 0 [3,1] [(1,0,32,row98 z2 0 [(5,0,8,.node z72 5 31 5 68 0 [5,19] [(17,0,0,.full),
  (19,0,0,.full),
  (3,0,32,.full),
  (3,0,6,row1 127255424 1516 [(1,0,3,.full),
  (5,0,8,.full),
  (1,0,9,.full),
  (11,0,4,.full),
  (5,0,5,.full),
  (7,0,16,row84 z1 1517 [(11,0,3,row4 z1 1518 [(31,0,0,row4 z1 1519 [])]),
  (31,0,0,row82 z1 1520 [])])]),
  (1,0,9,row30 z26 1521 [(11,0,2,.full),
  (5,0,8,.full),
  (1,0,16,.full)]),
  (11,0,4,.node 2212832 5 31 5 22 1522 [5,16,5] [(5,0,16,.full)])]),
  (17,0,0,.node z0 5 31 3 30 0 [2,1,1,2] [(19,0,0,.node z0 15 31 10 414 0 [247,79,136,271,51,208] [])])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9832 : Good 25 s9832 :=
  sound (known := []) (table := divisorTable) (t := t9832) (by decide +kernel) none_proven

private def s9512 : State := (151,0,549755813888,{23,43,47,103,127,151})
private def t9512 : Trace :=
  .node 824 15 13 5 86 0 [15,5,2,8] [(4,0,1,.full),
  (4,0,4,.node 5504 15 13 6 74 0 [11,15,32] [(3,0,4,.full),
  (6,0,1,row117 z30 1523 [(5,0,8,.full),
  (7,0,1,.full),
  (3,0,16,.full),
  (13,0,0,.full),
  (7,0,2,.full),
  (1,0,6,row7 z2 175 [(1,0,16,.full),
  (17,0,0,.node 1776968 5 31 3 120 175 [2,1,1,3] [(19,0,0,.full),
  (3,0,10,.node z4 5 31 3 14 0 [1,3,2] [(5,0,8,.node 6152192 5 31 3 42 0 [2,3,1] [(13,0,2,.node 8999384 5 31 7 52 0 [61,26,23] [(3,0,3,.node 8999384 40 31 6 12 0 [33,29] [])])])])])])]),
  (5,0,16,.boundary),
  (7,0,2,.node 6008 15 13 2 6 0 [1,2] [(3,0,16,row28 z15 0 [(13,0,0,.node z15 40 17 7 134 0 [8,49,67] [])])])]),
  (3,0,8,.node 4832 15 13 4 14 0 [5,7,2] [(6,0,1,row28 z15 0 [(5,0,8,.full),
  (7,0,1,.full),
  (13,0,0,.node 28388 15 17 4 166 0 [2,2,5,5] [(1,0,64,.full),
  (2,0,10,.boundary)])]),
  (1,0,5,.boundary),
  (5,0,16,.node z15 5 17 2 66 0 [1,2] [(7,0,2,.node z15 5 17 5 34 0 [12,13] [(13,0,0,.node 9662 5 17 2 130 0 [1,2] [(3,0,3,.node z10 5 17 1 64 0 [1] [(1,0,4,.node z10 15 17 3 48 0 [1,6] [(1,0,8,row12 17294 0 [(1,0,8,.full)])]),
  (1,0,16,.node z10 5 17 3 40 0 [1,5] [])]),
  (1,0,16,.node 9662 5 17 3 66 0 [1,5] [])])]),
  (13,0,0,.node z15 15 17 10 194 0 [365,341,254] [])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9512 : Good 27 s9512 :=
  sound (known := [(25,s9530),(23,s9778),(25,s9832)]) (table := divisorTable) (t := t9512) (by decide +kernel) (add_proven n9530 (add_proven n9778 (add_proven n9832 none_proven)))

private def s9895 : State := (131071,0,39614081257132168796771975168,{127,733,751,823,5503,8191,19423,131071})
private def t9895 : Trace :=
  .node 155384 15 19 11 338 27 [858,109,885,41] [(3,0,64,.node z13 5 19 3 82 27 [2,1,2] [(1,0,5,row41 z0 27 [(5,0,8,row41 z0 27 [(1,0,64,.node z0 5 31 4 20 27 [7,3] [(19,0,0,.node 4826072 5 31 3 272 1524 [1,3] [(1,0,128,.full),
  (11,0,2,.full),
  (5,0,8,.node 308868608 15 31 4 26 1525 [11,2,1] [(3,0,3,.full),
  (5,0,64,.full),
  (3,0,128,.full),
  (1,0,9,.node z1 5 56 2 132 1526 [1,1] [(31,0,0,.node z1 5 56 2 132 1527 [1,1] [])]),
  (9,0,3,row26 308868608 1465 [])]),
  (3,0,3,.node z5 40 31 8 142 1528 [4,167,3,73] [(5,0,32,.full)])])]),
  (19,0,0,.node z3 5 31 3 20 27 [3,2] [(1,0,128,.node z72 5 31 3 18 27 [2,3] [(11,0,2,row46 z72 0 [])])])]),
  (19,0,0,.node z0 5 31 4 308 27 [3,5,1,4] [])]),
  (5,0,32,.node z16 15 19 5 90 27 [13,2,7,3] [(1,0,128,row15 z0 27 [(19,0,0,.node z0 5 31 5 602 27 [9,2,5,2,8] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9895 : Good 19 s9895 :=
  sound (known := []) (table := divisorTable) (t := t9895) (by decide +kernel) none_proven

private def s9880 : State := (751,0,1125899906842624,{43,103,127,607,733,751})
private def t9880 : Trace :=
  .node 1214 5 13 2 70 0 [1,1,1] [(3,0,2,row32 z15 0 [(1,0,4,.full),
  (7,0,1,row28 z15 0 [(3,0,8,row12 19424 0 [(13,0,0,.full),
  (5,0,2,.full)]),
  (13,0,0,.node 19424 5 17 1 128 0 [1] [(1,0,64,row11 z2 0 [(5,0,2,.full),
  (17,0,0,.node 190754 5 19 6 34 1529 [18,11] [(1,0,9,row135 z0 27 [(19,0,0,.node z3 5 31 3 74 1530 [2,3,1] [(1,0,128,.node z3 15 31 5 106 27 [9,14,1,6] [])])])])]),
  (5,0,2,.node z2 15 19 7 210 27 [34,5,36,45] [(17,0,0,.boundary)])])]),
  (3,0,16,row32 z15 0 [(13,0,0,.node 19424 5 17 3 130 0 [3,1] [(1,0,64,.node 52202 15 17 4 38 27 [9,2,1] [(5,0,4,.full),
  (1,0,5,.node z2 5 19 2 10 1531 [1,1] [(17,0,0,row141 z0 1531 [(19,0,0,.node 744728 5 31 3 392 27 [2,1,3] [(3,0,3,.node 744728 15 31 5 122 0 [10,1,1,4,14] [])])])])]),
  (5,0,4,.node z2 5 19 2 194 0 [1,1,1] [(17,0,0,.node z2 5 19 5 194 0 [7,7,9] [])])])]),
  (13,0,0,.node z15 15 17 4 136 0 [5,9] [])]),
  (1,0,8,.node 5504 5 13 6 36 0 [13,28] [(7,0,1,.node 6008 5 13 3 2 0 [3] [(3,0,8,row13 z15 0 [(13,0,0,.node z15 5 17 7 130 0 [41,56] [])])])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9880 : Good 24 s9880 :=
  sound (known := [(19,s9895)]) (table := divisorTable) (t := t9880) (by decide +kernel) (add_proven n9895 none_proven)

private def s9508 : State := (43,1,4194304,{13,19,23,43})
private def t9508 : Trace :=
  .node 104 5 7 5 13 0 [9,10,6] [(4,1,0,.node 128 5 13 3 44 0 [3,2,1] [(3,0,1,.node 128 15 13 7 54 0 [62,37,13,12] [(7,0,0,.node 368 5 13 4 54 0 [6,2,3,3] [(3,0,1,.boundary),
  (4,0,2,.node 608 5 13 8 88 0 [72,67,75] [(5,0,1,.node 752 5 13 3 74 0 [1,3,2] [(1,0,16,.node 824 5 13 2 34 0 [1,2] [(4,0,2,.boundary),
  (3,0,4,.node 824 15 13 5 18 0 [6,23] [])]),
  (4,0,2,.node 824 5 13 3 98 0 [1,3,1] [(3,0,2,.node 1214 5 13 2 42 0 [1,1,1] [(1,0,8,.node 1214 15 13 5 26 0 [12,6,11] [])])])])])])]),
  (7,0,0,.node 128 5 13 5 44 0 [14,9,3] [])]),
  (3,0,1,.node 128 5 13 2 7 0 [1,1,1] [(1,1,1,.node 114 40 7 5 10 0 [21,7] []),
  (7,0,0,.node 128 5 13 4 7 0 [4,5,3] [])])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n9508 : Good 31 s9508 :=
  sound (known := [(27,s9512),(24,s9880)]) (table := divisorTable) (t := t9508) (by decide +kernel) (add_proven n9512 (add_proven n9880 none_proven))

private def s0 : State := (23,1,1048576,{11,13,19,23})
private def t0 : Trace :=
  .node 48 5 7 4 29 0 [3,5,3,2] [(1,0,4,.node 104 5 7 3 9 0 [3,2] [(2,0,1,.node 128 5 13 2 5 0 [2,1] [(4,1,0,.full),
  (1,0,4,.node 368 5 13 3 7 0 [5,1,1] [(3,0,1,.full),
  (7,0,0,.full),
  (1,1,2,.full),
  (6,1,0,.boundary),
  (1,1,4,.node 368 5 13 4 22 0 [5,5,3] [(4,0,2,.boundary)]),
  (3,1,1,.node 368 5 13 1 2 0 [1] [(4,0,1,.node 734 5 13 3 22 0 [3,2,2] [(1,0,8,.full)])]),
  (4,0,2,.node 384 5 13 6 23 0 [13,12,7,27] [(7,1,0,.boundary)])]),
  (3,0,1,.node 368 5 13 3 19 0 [3,1,2] [(7,0,0,.boundary),
  (1,1,1,.boundary),
  (6,1,0,.boundary),
  (1,1,4,.node 258 15 13 7 26 0 [88,29,8] []),
  (4,0,1,.node 368 15 13 7 31 0 [65,7,4,24,27] [])]),
  (7,0,0,.node 138 15 13 8 23 0 [128,15,95,9] [(1,1,2,.node 138 5 13 5 42 0 [5,3,20] [])])]),
  (4,1,0,.node 128 5 13 2 40 0 [1,1] [(1,0,8,.boundary),
  (3,0,2,.node 128 5 13 3 52 0 [3,2,1] [(7,0,0,.node 752 5 13 4 38 0 [4,3,6] [(4,0,2,.boundary),
  (4,0,8,.node 824 5 13 2 70 0 [1,1,1] [(3,0,8,.node 824 15 13 7 46 0 [53,49,9,12] [])])])]),
  (7,0,0,.node 128 5 13 3 42 0 [1,3,1] [])]),
  (1,0,8,.node 128 5 13 2 9 0 [2,1] [(3,0,2,.node 128 5 13 3 21 0 [4,2,1] [(7,0,0,.node 192 15 13 5 21 0 [13,13,4] [(2,1,1,.boundary),
  (1,1,2,.node 138 40 13 6 44 0 [2,20,41] []),
  (6,1,0,.node 192 15 13 6 30 0 [2,43,2,14] [])])]),
  (7,0,0,.node 128 5 13 4 11 0 [7,1,4] [])]),
  (3,0,2,.node 128 5 13 2 5 0 [2,1] [(7,0,0,.node 128 5 13 3 21 0 [3,2,1] [])])]),
  (2,0,1,.boundary),
  (4,1,0,.node 48 40 7 7 60 0 [59,37,22,8] [])]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem n0 : Good 32 s0 :=
  sound (known := [(28,s8),(27,s62),(27,s198),(28,s1298),(28,s8382),(28,s8403),(29,s8432),(27,s9024),(27,s9164),(31,s9508)]) (table := divisorTable) (t := t0) (by decide +kernel) (add_proven n8 (add_proven n62 (add_proven n198 (add_proven n1298 (add_proven n8382 (add_proven n8403 (add_proven n8432 (add_proven n9024 (add_proven n9164 (add_proven n9508 none_proven))))))))))

end Residual23Data

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H3 :=
  TwentyThreeCertificate.from_root Residual23Data.n0
