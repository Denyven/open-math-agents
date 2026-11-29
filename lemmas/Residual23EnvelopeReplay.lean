import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
# Certified finite reductions of the residual-23 branch of Erdős 1052

The terminal-price argument is due to @drdedge (#44080) and the stripped
balance is from @billylubanski (#48025). The parent prime-forest reduction
supplies master_gen. This file proves the refined chain bound, instantiates
it in the actual induction, and checks nine arithmetic nodes at the first
two levels. VerifiedEnvelopeFrontier.frontier_0 names its four remaining
hypotheses explicitly. A separate lemma bounds a finite window of Mersenne
exponents and the remaining geometric tail.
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
#print axioms TwentyThreeCertificate.from_root


open Finset
open TwentyThreeCertificate

namespace VerifiedEnvelopeFrontier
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


private abbrev s0 : State := (23,1,1048576,{11,13,19,23})
private abbrev s1 : State := (37,1,2097152,{11,13,23,37})
private abbrev s2 : State := (43,1,8388608,{13,23,37,43})
private abbrev s8431 : State := (47,0,33554432,{11,13,23,37,47})
private abbrev s9161 : State := (73,1,4194304,{11,13,23,73})
private abbrev s9506 : State := (103,1,16777216,{11,23,37,103})
private abbrev s9507 : State := (127,1,2147483648,{11,23,37,103,127})
private abbrev s9508 : State := (43,1,4194304,{13,19,23,43})
private abbrev s9509 : State := (47,0,67108864,{13,19,23,43,47})
private abbrev s9939 : State := (103,1,33554432,{19,23,43,103})
private abbrev s9940 : State := (113,0,67108864,{23,43,103,113})
private abbrev s9941 : State := (127,1,4294967296,{19,23,43,103,127})
private abbrev s9942 : State := (47,0,16777216,{11,13,19,23,47})

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n9507 : Good 29 s9507 := by
  apply replay (s := s9507) 128 1557 13 [3,5,7,11,19,23] (prices [(23,5/1099),(103,3/2057)] (1/778)) (170/19061) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n9940 : Good 29 s9940 := by
  apply replay (s := s9940) 114 8471 7 [3,5,7,11,13] (prices [(23,5/1099),(103,3/2057)] (1/4235)) (1/4235) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n9941 : Good 29 s9941 := by
  apply replay (s := s9941) 128 1367 13 [3,5,7,11,23] (prices [(19,7/905),(23,5/1099)] (1/683)) (92/14287) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n9506 : Good 30 s9506 := by
  apply replay (s := s9506) 128 1051 13 [3,5,7,23] (prices [(23,5/1099)] (1/525)) (61/7350) [s9507]
  · decide +kernel
  · exact addChild n9507 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n9939 : Good 30 s9939 := by
  apply replay (s := s9939) 128 950 13 [3,5,7,23] (prices [(19,7/905),(23,5/1099)] (2/949)) (92/14287) [s9940,s9941]
  · decide +kernel
  · exact addChild n9940 (addChild n9941 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1 (h2 : Good 30 s2) (h8431 : Good 30 s8431) (h9161 : Good 30 s9161) : Good 31 s1 := by
  apply replay (s := s1) 104 822 7 [3,5,7] (prices [(23,5/1099)] (2/821)) (625/80458) [s2,s8431,s9161,s9506]
  · decide +kernel
  · exact addChild h2 (addChild h8431 (addChild h9161 (addChild n9506 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n9508 (h9509 : Good 30 s9509) : Good 31 s9508 := by
  apply replay (s := s9508) 104 759 7 [3,5,7] (prices [(19,7/905),(23,5/1099)] (1/379)) (92/14287) [s9509,s9939]
  · decide +kernel
  · exact addChild h9509 (addChild n9939 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n9942 : Good 31 s9942 := by
  apply replay (s := s9942) 48 5838 7 [3,5,7,11,19] (prices [(13,5/411),(19,7/905),(23,5/1099),(47,7/4505)] (2/5837)) (2/5837) []
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n0 (h2 : Good 30 s2) (h8431 : Good 30 s8431) (h9161 : Good 30 s9161) (h9509 : Good 30 s9509) : Good 32 s0 := by
  apply replay (s := s0) 48 517 7 [3,5,7] (prices [(13,5/411),(19,7/905),(23,5/1099)] (1/258)) (92/14287) [s1,s9508,s9942]
  · decide +kernel
  · exact addChild (n1 h2 h8431 h9161) (addChild (n9508 h9509) (addChild n9942 emptyChildren))


theorem frontier_0 (h2 : Good 30 (43,1,8388608,{13,23,37,43})) (h8431 : Good 30 (47,0,33554432,{11,13,23,37,47})) (h9161 : Good 30 (73,1,4194304,{11,13,23,73})) (h9509 : Good 30 (47,0,67108864,{13,19,23,43,47})) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H3 :=
  TwentyThreeCertificate.from_root (n0 h2 h8431 h9161 h9509)

end VerifiedEnvelopeFrontier
#print axioms VerifiedEnvelopeFrontier.frontier_0


open Finset

namespace PrimeChainMersenne

/-- Keep distinct low Mersenne exponents separately and pay the universal
geometric tail once. A proper-divisor certificate can charge zero to a
composite candidate. -/
theorem sum_with_window {M : Finset ℕ} {L depth e T : ℕ} (hL : 0<L) (hT : 2≤T)
    (cap : ℕ → ℚ) (cap0 : ∀ k<T, 0≤cap k)
    (hprime : ∀ p∈M, p.Prime)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k)
    (small : ∀ p∈M, ∀ k:ℕ, e≤k → k%2=1 → p+1=2^k → k<T →
      PrimeChainEnvelope.cost L depth p ≤ cap k) :
    (∑p∈M, PrimeChainEnvelope.cost L depth p) ≤
    (∑k∈Finset.range T, cap k) + 8/(3*((2:ℚ)^T-2)) := by
  classical
  let exp (p : ℕ) := if hp : p∈M then (hm p hp).choose else 0
  have info (p : ℕ) (hp : p∈M) : e≤exp p ∧ exp p%2=1 ∧ p+1=2^(exp p) := by
    simpa only [exp, dif_pos hp] using (hm p hp).choose_spec
  let A := M.filter (fun p => exp p<T)
  let Z := M.filter (fun p => ¬exp p<T)
  have high : (∑p∈Z, PrimeChainEnvelope.cost L depth p) ≤ 8/(3*((2:ℚ)^T-2)) := by
    apply le_trans (b := ∑p∈Z,2/((p:ℚ)-1))
    · exact sum_le_sum fun p hp =>
        PrimeChainEnvelope.cost_le_universal hL depth (hprime p (mem_filter.mp hp).1).two_le
    apply TwentyThreeFrontier.mersenne_excess_sum hT
    intro p hp
    obtain ⟨hM,hk⟩ := mem_filter.mp hp
    have facts := info p hM
    exact ⟨exp p, Nat.le_of_not_gt hk, facts.2⟩
  have low : (∑p∈A, PrimeChainEnvelope.cost L depth p) ≤ ∑k∈Finset.range T,cap k := by
    calc
      (∑p∈A, PrimeChainEnvelope.cost L depth p) ≤ ∑p∈A,cap (exp p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hM,hk⟩ := mem_filter.mp hp
        obtain ⟨he,odd,eq⟩ := info p hM
        exact small p hM (exp p) he odd eq hk
      _ = ∑k∈A.image exp,cap k := by
        symm
        apply sum_image
        intro p hp q hq eq
        have ep := (info p (mem_filter.mp hp).1).2.2
        have eq' := (info q (mem_filter.mp hq).1).2.2
        rw [eq] at ep
        omega
      _ ≤ ∑k∈Finset.range T,cap k := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
          exact mem_range.mpr (mem_filter.mp hp).2
        · intro k hk _
          exact cap0 k (mem_range.mp hk)
  have split : (∑p∈A,PrimeChainEnvelope.cost L depth p) +
      (∑p∈Z,PrimeChainEnvelope.cost L depth p) = ∑p∈M,PrimeChainEnvelope.cost L depth p :=
    sum_filter_add_sum_filter_not ..
  rw [←split]
  exact add_le_add low high

end PrimeChainMersenne

#print axioms PrimeChainMersenne.sum_with_window
