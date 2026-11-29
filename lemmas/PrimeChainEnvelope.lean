import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! A finite upper bound on the contribution of a chain of ordinary odd prime
components. If q divides p+1 then p = 2*j*q-1. Composite candidates can be
discarded. The underlying product inequality and the universal bound for the
untested tail are those of the imported unitary-perfect reduction. -/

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

example : bound 6 2 37 < base 37 := by decide +kernel
example : bound 6 2 43 < base 43 := by decide +kernel

end PrimeChainEnvelope

#print axioms PrimeChainEnvelope.edge
#print axioms PrimeChainEnvelope.seed_leaves
#print axioms PrimeChainEnvelope.forest_gap
