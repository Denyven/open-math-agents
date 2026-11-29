import Mathlib
open Finset
namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R1_H2_R1
def H1 : Prop :=
  ∀ k e A : ℕ, ∃ J : ℕ, ∀ N ≥ J, ∃ b : Finset ℕ,
    (A*(Nat.log 2 (N+2))^e)*b.card ≤ N ∧
    ∀ t < N,
    let s := k+1
    let n := Nat.lcm s.factorial (Nat.lcmUpto s * primorial (2*s))*(t+1)-1
    (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2*s < p → (n-i).factorization p = 1 →
      p ∣ ((n-i)/p).centralBinom) →
    (∃ p : ℕ, p.Prime ∧ 2*s < p ∧
      ((Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j))).card <
      ∑ i ∈ range s, (n-i).factorization p) → t ∈ b


end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R1_H2_R1
/-!
# Repeated prime deficits in the central binomial coefficient

For each A and e, all sufficiently long prefixes N admit an exceptional set
of at most N/(A*(floor(log2(N+2)))^e) elements. It covers every m<N for
which some repeated prime factor of m occurs too few times in C(2m,m).
The displayed denominator is meaningful when A is positive. The Lean
statement is the multiplication inequality, including A=0.

Ford and Konyagin's Proposition 1 (arXiv:1909.03903), combined with the
sum of the densities of multiples of p^2 above a cutoff, gives the analytic
rate exp(-c sqrt(log N)) for this exceptional set. The elementary proof
below uses K disjoint blocks of 2K digits. A high digit in every block
forces K different Kummer carries. Each all-low block of length 2K has
frequency at most 2^(-K) within complete periods. For primes at most 2^k
the common parameter K=4k+10 covers both high multiplicities and too few
carries. Above 2^k we count multiples of squares by a telescoping sum.
The result gives the explicit loss 2^(-h) for log2(N) at least
2*(h+1)*(4*(h+1)+10)^2.

The square-divisor cover is from Jiho Lee (@physbuzz), PR #41708.
The per-digit finite product count adapts @artemmaksov's finite-prefix
argument in #52639 and the affine counting work in #84892. Pixelstorm44
posed the repeated-prime step in #72706.
-/

namespace RepeatCarry396.Square
open Finset
open scoped Classical

theorem double_bound {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm

theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Every width-k window containing a square with base above T belongs to
an explicit exceptional set of size at most k floor(N/T). -/
theorem square_cover (N T k : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ k*(N/T) ∧ ∀ n < N, k ≤ n →
      ∀ i < k, ∀ p : ℕ, T < p → p^2 ∣ n-i → n ∈ E := by
  let run:=fun i j : ℕ => (Icc 1 (N/(T+j+1)^2)).image (fun q => i+(T+j+1)^2*q)
  let line:=fun i : ℕ => (range N).biUnion (run i)
  refine ⟨(range k).biUnion line,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ range k, (line i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range k, N/T := sum_le_sum (fun i _ => by
        calc
          (line i).card ≤ ∑ j ∈ range N, (run i j).card := card_biUnion_le
          _ ≤ ∑ j ∈ range N, N/(T+j+1)^2 := sum_le_sum (fun j _ => by
            simpa [run,Nat.card_Icc] using (card_image_le (s:=Icc 1 (N/(T+j+1)^2))
              (f:=fun q => i+(T+j+1)^2*q)))
          _ ≤ N/T := (Nat.le_add_right _ _).trans (square_telescope N T N hT))
      _ = k*(N/T) := by simp
  · intro n hn hkn i hi p hp hd
    obtain ⟨q,hq⟩:=hd
    have pi : 0 < n-i := by omega
    have hprod : 0 < p^2*q := hq ▸ pi
    have hqpos : 0 < q := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hprod
    have pp:=Nat.le_of_dvd pi (show p ∣ n-i from dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ⟨q,hq⟩)
    let j:=p-(T+1)
    have ej : T+j+1=p := by dsimp [j];omega
    have jn : j<N := by dsimp [j];omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_range.mpr jn,?_⟩⟩
    apply mem_image.mpr
    refine ⟨q,mem_Icc.mpr ⟨hqpos,?_⟩,?_⟩
    · rw [ej]
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) 2)).mpr
      rw [Nat.mul_comm,←hq]
      omega
    · rw [ej,←hq]
      omega

end RepeatCarry396.Square

/-! Carry blocks for repeated prime factors of a single site in Erdős 396.
The digital small-prime method is due to Ford and Konyagin, Proposition 1.
If each of K disjoint blocks has a high digit, doubling makes at least K carries. -/
open Finset
open scoped Classical
namespace RepeatCarry396

theorem high_digit_carries {p n j : ℕ} (high : p ≤ 2*(n/p^j%p)) :
    p^(j+1) ≤ 2*(n%p^(j+1)) := by
  rw [pow_succ,Nat.mod_mul]
  have h := Nat.mul_le_mul_left (p^j) high
  calc
    p^j*p ≤ p^j*(2*(n/p^j%p)) := h
    _ ≤ 2*(n%p^j+p^j*(n/p^j%p)) := by ring_nf; omega

def high (p n j : ℕ) : Prop := p ≤ 2*(n/p^j%p)

/-- K disjoint blocks with a high digit give at least K distinct Kummer levels. -/
theorem block_carry_count {p n K L : ℕ} (prime : p.Prime)
    (each : ∀ r<K, ∃ i<L, high p n (L*r+i)) : K ≤ n.centralBinom.factorization p := by
  classical
  let B := Nat.log p (n+n)+L*K+2
  rw [Nat.centralBinom,two_mul,Nat.factorization_choose' prime (show Nat.log p (n+n)<B by dsimp [B]; omega)]
  rw [←card_range K]
  let pos (r : ℕ) : ℕ := if hr : r<K then (each r hr).choose else 0
  have info (r : ℕ) (hr : r<K) : pos r<L ∧ high p n (L*r+pos r) := by
    simpa only [pos,dif_pos hr] using (each r hr).choose_spec
  apply card_le_card_of_injOn (fun r => (L*r+pos r)+1)
  · intro r hr
    have inK := mem_range.mp hr
    obtain ⟨small,digit⟩ := info r inK
    have cap := Nat.mul_le_mul_left L (show r+1 ≤ K by omega)
    rw [Nat.mul_succ] at cap
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ L*r+pos r+1; omega,
      by change L*r+pos r+1<B; dsimp only [B]; omega⟩,?_⟩
    simpa only [two_mul] using high_digit_carries digit
  · intro r hr s hs eq
    change L*r+pos r+1=L*s+pos s+1 at eq
    have rsmall := (info r (mem_range.mp hr)).1
    have ssmall := (info s (mem_range.mp hs)).1
    by_contra diff
    rcases lt_or_gt_of_ne diff with lt | gt
    · have far := Nat.mul_le_mul_left L (show r+1 ≤ s by omega)
      rw [Nat.mul_succ] at far
      omega
    · have far := Nat.mul_le_mul_left L (show s+1 ≤ r by omega)
      rw [Nat.mul_succ] at far
      omega

theorem missed_block {p n K : ℕ} (prime : p.Prime) (low : n.centralBinom.factorization p<K) (L : ℕ) :
    ∃ r<K, ∀ i<L, 2*(n/p^(L*r+i)%p)<p := by
  by_contra! no
  have each : ∀ r<K, ∃ i<L, high p n (L*r+i) := by
    intro r hr
    exact no r hr
  exact (not_le_of_gt low) (block_carry_count prime each)

end RepeatCarry396

/-! Counting a fixed interval of base-p digits wholly below half the base.
Dropping the units digit costs at most ceil(p/2) choices. -/

open Finset
open scoped Classical
namespace RepeatCarry396

def light (p L n : ℕ) : Prop := ∀ i<L, 2*(n/p^i%p)<p

theorem light_count {p : ℕ} (hp : 2 ≤ p) (L d : ℕ) :
    ((range (d*p^L)).filter (light p L)).card ≤ d*((p+1)/2)^L := by
  induction L with
  | zero =>
    simpa only [pow_zero,Nat.mul_one,card_range] using card_filter_le (range d) (light p 0)
  | succ L ih =>
    let low := (range (d*p^L)).filter (light p L)
    let choices := (p+1)/2
    have bound : ((range (d*p^(L+1))).filter (light p (L+1))).card ≤
        (low ×ˢ range choices).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/p,n%p))
      · intro n hn
        obtain ⟨inside,allLow⟩ := mem_filter.mp hn
        have lt := mem_range.mp inside
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa only [pow_succ,Nat.mul_assoc] using lt
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm p (p^i)] using
            (allLow (i+1) (by omega))
        · have digit := allLow 0 (by omega)
          simp only [pow_zero,Nat.div_one] at digit
          dsimp only [choices]
          omega
      · intro x _ y _ equal
        have a : x/p=y/p := congrArg Prod.fst equal
        have b : x%p=y%p := congrArg Prod.snd equal
        rw [←Nat.mod_add_div x p,a,b,Nat.mod_add_div]
    rw [card_product,card_range] at bound
    exact bound.trans (by simpa only [choices,pow_succ,Nat.mul_assoc] using
      Nat.mul_le_mul_right choices ih)

theorem half_decay {p : ℕ} (hp : 2 ≤ p) (h : ℕ) : 2^h*((p+1)/2)^(2*h) ≤ p^(2*h) := by
  have base : 2*((p+1)/2)^2 ≤ p^2 := by
    by_cases two : p=2
    · subst p
      decide
    · let a := (p+1)/2
      have up : 2*a ≤ p+1 := by dsimp [a]; omega
      have sq := Nat.mul_self_le_mul_self up
      have more := Nat.mul_le_mul_left p (show 3 ≤ p by omega)
      change 2*a^2 ≤ p^2
      nlinarith only [sq,more,hp]
  simpa only [mul_pow,pow_mul] using Nat.pow_le_pow_left base h

theorem offset_light_count {p : ℕ} (hp : 2 ≤ p) (s L d : ℕ) :
    ((range (d*p^(s+L))).filter (fun n => light p L (n/p^s))).card ≤
      (d*((p+1)/2)^L)*p^s := by
  let low := (range (d*p^L)).filter (light p L)
  have small : ((range (d*p^(s+L))).filter (fun n => light p L (n/p^s))).card ≤
      (low ×ˢ range (p^s)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => (n/p^s,n%p^s))
    · intro n hn
      obtain ⟨inside,quiet⟩ := mem_filter.mp hn
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,quiet⟩,
        mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by omega)))⟩
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr
      have identity : d*p^(s+L)=d*p^L*p^s := by rw [pow_add]; ring
      simpa only [identity] using mem_range.mp inside
    · intro x _ y _ equal
      have a : x/p^s=y/p^s := congrArg Prod.fst equal
      have b : x%p^s=y%p^s := congrArg Prod.snd equal
      rw [←Nat.mod_add_div x (p^s),a,b,Nat.mod_add_div]
  rw [card_product,card_range] at small
  exact small.trans (Nat.mul_le_mul_right _ (light_count hp L d))

/-- Any chosen block of 2h digits is uniformly quiet on at most 2N/2^h
of a prefix once its period fits in that prefix. -/
theorem block_price {p N : ℕ} (hp : 2 ≤ p) (s h : ℕ) (fits : p^(s+2*h) ≤ N) :
    2^h*((range N).filter (fun n => light p (2*h) (n/p^s))).card ≤ 2*N := by
  let P := p^(s+2*h)
  let d := N/P+1
  have pos : 0<P := Nat.pow_pos (by omega)
  have cap : N<d*P := by
    have r := Nat.mod_lt N pos
    have e := Nat.mod_add_div N P
    dsimp only [d]
    rw [Nat.add_mul,one_mul,Nat.mul_comm (N/P)]
    omega
  have cheap : d*P ≤ 2*N := by
    dsimp only [d]
    rw [Nat.add_mul,one_mul]
    have div := Nat.div_mul_le_self N P
    change P ≤ N at fits
    omega
  let B := (range N).filter (fun n => light p (2*h) (n/p^s))
  have inc : B⊆(range (d*P)).filter (fun n => light p (2*h) (n/p^s)) :=
    filter_subset_filter _ (range_mono cap.le)
  have count := (card_le_card inc).trans (offset_light_count hp s (2*h) d)
  change 2^h*B.card ≤ 2*N
  calc
    _ ≤ 2^h*(d*((p+1)/2)^(2*h)*p^s) := Nat.mul_le_mul_left _ count
    _ = (d*p^s)*(2^h*((p+1)/2)^(2*h)) := by ring
    _ ≤ (d*p^s)*p^(2*h) := Nat.mul_le_mul_left _ (half_decay hp h)
    _ = d*P := by dsimp only [P]; rw [pow_add]; ring
    _ ≤ 2*N := cheap

end RepeatCarry396

/-! A dyadic cutoff comparable to a given power of log N leaves enough
base-p digits for the disjoint carry blocks. -/
open Filter
namespace RepeatCarry396

private theorem cubic_eventually (D : ℕ) : ∃ J : ℕ, ∀ j ≥ J, D*j^3 ≤ 2^j := by
  have small := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 3 (r:=2) (by norm_num)).const_mul_left (D : ℝ)
  obtain ⟨J,bound⟩ := eventually_atTop.mp (small.bound (by norm_num : (0:ℝ)<1))
  refine ⟨J,?_⟩
  intro j large
  have v := bound j large
  change ‖(D:ℝ)*(j:ℝ)^3‖ ≤ 1*‖(2:ℝ)^j‖ at v
  rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs,abs_of_nonneg (by positivity)] at v
  exact_mod_cast v

private theorem degree_bound {c j : ℕ} (pos : 1 ≤ j) :
    let k := c*(j+1)
    let K := 4*k+10
    k*(2*K*K)+1 ≤ (4*c*(8*c+10)^2+1)*j^3 := by
  dsimp only
  have k : c*(j+1) ≤ (2*c)*j := by nlinarith [Nat.mul_le_mul_left c pos]
  have q : 4*(c*(j+1))+10 ≤ (8*c+10)*j := by nlinarith only [k,pos]
  have bound := Nat.mul_le_mul k (Nat.mul_le_mul (Nat.mul_le_mul_left 2 q) q)
  have one : 1 ≤ j^3 := Nat.one_le_pow 3 j (by omega)
  calc
    c*(j+1)*(2*(4*(c*(j+1))+10)*(4*(c*(j+1))+10))+1
        ≤ (2*c*j)*(2*((8*c+10)*j)*((8*c+10)*j))+j^3 := Nat.add_le_add bound one
    _ = (4*c*(8*c+10)^2+1)*j^3 := by ring

theorem repeat_parameters (e A : ℕ) : ∃ B : ℕ, ∀ N ≥ B, ∃ k : ℕ,
    2*(A*(Nat.log 2 (N+2))^e) ≤ 2^k ∧ (2^k)^(2*(4*k+10)*(4*k+10)) ≤ N := by
  let c := A+e+3
  obtain ⟨J,bound⟩ := cubic_eventually (4*c*(8*c+10)^2+1)
  let J' := max J 1
  refine ⟨max 2 (2^(2^J')),?_⟩
  intro N big
  let x := Nat.log 2 (N+2)
  let j := Nat.log 2 x
  have highX : 2^J' ≤ x := Nat.le_log_of_pow_le (by decide : 1<2) (by omega)
  have highJ : J' ≤ j := Nat.le_log_of_pow_le (by decide : 1<2) highX
  have jpos : 1 ≤ j := (le_max_right J 1).trans highJ
  let k := c*(j+1)
  have limit : 2^j ≤ x := Nat.pow_log_le_self 2 (by have := Nat.pow_pos (by decide : 0<2) (n:=J'); omega)
  have xu : x ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) x).le
  have rate : k*(2*(4*k+10)*(4*k+10))+1 ≤ x := ((degree_bound (c:=c) jpos).trans
    (bound j ((le_max_left J 1).trans highJ))).trans limit
  refine ⟨k,?_,?_⟩
  · change 2*(A*x^e) ≤ 2^k
    have exp : 1+(A+(j+1)*e) ≤ k := by
      dsimp only [k,c]
      nlinarith [Nat.zero_le (A*j)]
    calc
      2*(A*x^e) ≤ 2*(2^A*(2^(j+1))^e) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul A.lt_two_pow_self.le (Nat.pow_le_pow_left xu e))
      _ = 2^(1+(A+(j+1)*e)) := by simp only [pow_add,pow_mul,pow_one]
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) exp
  · have fits := (Nat.pow_le_pow_right (n:=2) (by decide) rate).trans
        (Nat.pow_log_le_self 2 (show N+2 ≠ 0 by omega))
    rw [pow_succ] at fits
    rw [←pow_mul]
    omega

end RepeatCarry396

/-! Uniform finite covering estimates for sites with a deficient repeated prime.
The square-divisor telescope is Jiho Lee's argument from PR #41708. -/

open Finset
open scoped Classical
namespace RepeatCarry396

private theorem scaled_union (S : Finset ℕ) (f : ℕ→Finset ℕ) (D U : ℕ)
    (each : ∀ p∈S, D*(f p).card ≤ U) : D*(S.biUnion f).card ≤ S.card*U := by
  calc
    D*(S.biUnion f).card ≤ D*(∑ p∈S,(f p).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ p∈S,D*(f p).card := Finset.mul_sum ..
    _ ≤ ∑ _p∈S,U := sum_le_sum each
    _ = S.card*U := by simp

theorem few_carry_price {p N : ℕ} (prime : p.Prime) (K h : ℕ) (fits : p^(2*h*K) ≤ N) :
    2^h*((range N).filter (fun n => n.centralBinom.factorization p<K)).card ≤ K*(2*N) := by
  let block (r : ℕ) := (range N).filter (fun n => light p (2*h) (n/p^(2*h*r)))
  have cover : (range N).filter (fun n => n.centralBinom.factorization p<K) ⊆
      (range K).biUnion block := by
    intro n hn
    obtain ⟨inside,low⟩ := mem_filter.mp hn
    obtain ⟨r,hr,quiet⟩ := missed_block prime low (2*h)
    refine mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_filter.mpr ⟨inside,?_⟩⟩
    intro i hi
    rw [Nat.div_div_eq_div_mul,←pow_add]
    exact quiet i hi
  have bound (r : ℕ) (hr : r∈range K) : 2^h*(block r).card ≤ 2*N := by
    have lim := Nat.mul_le_mul_left (2*h) (show r+1 ≤ K from mem_range.mp hr)
    rw [Nat.mul_succ] at lim
    exact block_price prime.two_le _ _ ((Nat.pow_le_pow_right prime.pos lim).trans fits)
  exact (Nat.mul_le_mul_left _ (card_le_card cover)).trans (by
    simpa only [card_range] using scaled_union (range K) block (2^h) (2*N) bound)

private def multiple (N p K : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun n => n ≠ 0 ∧ p^K∣n)

private def onePrime (N p K : ℕ) : Finset ℕ :=
  ((range N).filter (fun n => n.centralBinom.factorization p<K)) ∪ multiple N p K

theorem one_prime_price {p N : ℕ} (prime : p.Prime) (K : ℕ) (fits : p^(2*K*K) ≤ N) :
    2^K*(onePrime N p K).card ≤ (2*K+1)*N := by
  have counts : (multiple N p K).card=N/p^K := Nat.card_multiples' N (p^K)
  have mult : 2^K*(multiple N p K).card ≤ N := by
    rw [counts]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left prime.two_le K)).trans
      (by simpa only [Nat.mul_comm (p^K)] using Nat.div_mul_le_self N (p^K))
  have miss := few_carry_price prime K K fits
  have all := Nat.mul_le_mul_left (2^K) (card_union_le
    ((range N).filter (fun n => n.centralBinom.factorization p<K)) (multiple N p K))
  rw [Nat.mul_add] at all
  exact all.trans ((Nat.add_le_add miss mult).trans (by rw [Nat.add_mul,one_mul]; ring_nf; omega))

private theorem prices (F k : ℕ) (small : 2*F ≤ 2^k) :
    2*F*((2^k+1)*(2*(4*k+10)+1)) ≤ 2^(4*k+10) := by
  have kp := k.lt_two_pow_self.le
  have pos : 0 < 2^k := by positivity
  have a : 2^k+1 ≤ 2*2^k := by omega
  have b : 2*(4*k+10)+1 ≤ 32*2^k := by omega
  calc
    _ ≤ 2^k*((2*2^k)*(32*2^k)) := Nat.mul_le_mul small (Nat.mul_le_mul a b)
    _ = 2^(3*k+6) := by rw [pow_add,show 3*k=k*3 by omega,pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The entire exceptional set has cardinality at most N/F whenever the
dyadic cutoff and its block period fit. The result is unconditional at each N. -/
theorem finite_repeat_cover (F k N : ℕ) (price : 2*F ≤ 2^k)
    (period : (2^k)^(2*(4*k+10)*(4*k+10)) ≤ N) :
    ∃ b : Finset ℕ, F*b.card ≤ N ∧ ∀ m<N, ∀ p : ℕ, p.Prime → 2 ≤ m.factorization p →
      m.centralBinom.factorization p < m.factorization p → m∈b := by
  let T := 2^k
  let K := 4*k+10
  let S := (range (T+1)).filter Nat.Prime
  let small := S.biUnion (fun p => onePrime N p K)
  obtain ⟨big,countBig,coverBig⟩ := Square.square_cover N T 1
    (Nat.pow_pos (by decide : 0<2))
  have bigPrice : 2*F*big.card ≤ N := calc
    _ ≤ T*(N/T) := Nat.mul_le_mul price (by simpa only [one_mul] using countBig)
    _ ≤ N := by simpa only [Nat.mul_comm T] using Nat.div_mul_le_self N T
  have smallPrice : 2*F*small.card ≤ N := by
    have cnt := scaled_union S (fun p => onePrime N p K) (2^K) ((2*K+1)*N) (by
      intro p hp
      obtain ⟨inside,prime⟩ := mem_filter.mp hp
      exact one_prime_price prime K ((Nat.pow_le_pow_left (show p ≤ T from Nat.lt_succ_iff.mp (mem_range.mp inside)) _).trans period))
    have scard : S.card ≤ T+1 := by
      simpa only [card_range] using (card_filter_le (range (T+1)) Nat.Prime)
    let C := (T+1)*(2*K+1)
    have scaled : C*(2*F*small.card) ≤ C*N := calc
      _ = (2*F*C)*small.card := by ring
      _ ≤ 2^K*small.card := Nat.mul_le_mul_right _ (prices F k price)
      _ ≤ S.card*((2*K+1)*N) := cnt
      _ ≤ (T+1)*((2*K+1)*N) := Nat.mul_le_mul_right _ scard
      _ = C*N := by dsimp only [C]; ring
    exact Nat.le_of_mul_le_mul_left scaled (by dsimp [C]; positivity)
  refine ⟨small∪big,Square.double_bound (card_union_le _ _) smallPrice bigPrice,?_⟩
  intro m hm p prime repeated short
  have mpos : m ≠ 0 := by rintro rfl; simp at repeated
  by_cases high : T<p
  · apply mem_union_right
    apply coverBig m hm (by omega) 0 (by decide) p high
    simpa only [Nat.sub_zero] using (prime.pow_dvd_iff_le_factorization mpos).mpr repeated
  · apply mem_union_left
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),prime⟩,?_⟩
    by_cases demand : K ≤ m.factorization p
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),mpos,
        (prime.pow_dvd_iff_le_factorization mpos).mpr demand⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hm,short.trans (Nat.lt_of_not_ge demand)⟩)

end RepeatCarry396

open Finset
open scoped Classical
namespace RepeatCarry396

theorem dyadic_exception_bound (h N : ℕ)
    (large : 2^((h+1)*(2*(4*(h+1)+10)*(4*(h+1)+10))) ≤ N) :
    ∃ b : Finset ℕ, 2^h*b.card ≤ N ∧ ∀ m<N, ∀ p : ℕ, p.Prime → 2 ≤ m.factorization p →
      m.centralBinom.factorization p < m.factorization p → m∈b := by
  exact finite_repeat_cover (2^h) (h+1) N (by rw [pow_succ'])
    (by simpa only [pow_mul] using large)

theorem polylog_deficit : ∀ e A : ℕ, ∃ B : ℕ, ∀ N ≥ B, ∃ b : Finset ℕ,
    (A*(Nat.log 2 (N+2))^e)*b.card ≤ N ∧ ∀ m<N, ∀ p : ℕ, p.Prime → 2 ≤ m.factorization p →
    m.centralBinom.factorization p < m.factorization p → m∈b := by
  intro e A
  obtain ⟨B,parameters⟩ := repeat_parameters e A
  refine ⟨B,?_⟩
  intro N late
  obtain ⟨k,price,period⟩ := parameters N late
  exact finite_repeat_cover _ k N price period

end RepeatCarry396

/-! Large-prime valuations of the left nine-factor block are unchanged when its
binomial endpoint is shifted to the right end of the combined eighteen-factor
block. This is an exact multiplicity version of the small-prime barrier. -/

namespace Paired396Valuation.Paired

private theorem unchanged_step {p n : ℕ} (a : ¬p∣n+1) (b : ¬p∣2*(2*n+1)) :
    (n+1).centralBinom.factorization p=n.centralBinom.factorization p := by
  have eq := congrArg (fun x : ℕ => x.factorization p) (Nat.succ_mul_centralBinom_succ n)
  change ((n+1)*(n+1).centralBinom).factorization p =
    (2*(2*n+1)*n.centralBinom).factorization p at eq
  rw [Nat.factorization_mul (by omega : n+1 ≠ 0) (Nat.centralBinom_pos _).ne',
    Nat.factorization_mul (by positivity : 2*(2*n+1) ≠ 0) (Nat.centralBinom_pos _).ne'] at eq
  simpa only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd a,
    Nat.factorization_eq_zero_of_not_dvd b,zero_add] using eq

/-- Moving the endpoint within the lower half of its units digit leaves
every power of p in the central binomial coefficient unchanged. -/
theorem shifted_binomial_valuation {p : ℕ} (prime : p.Prime) (q i j : ℕ)
    (small : 2*(i+j)<p) :
    (p*q+i+j).centralBinom.factorization p=(p*q+i).centralBinom.factorization p := by
  induction j with
  | zero => simp
  | succ j ih =>
    let r := i+j
    let n := p*q+i+j
    have rpos : 0<r+1 := by omega
    have rsmall : r+1<p := by dsimp [r]; omega
    have osmall : 2*r+1<p := by dsimp [r]; omega
    have left : ¬p∣n+1 := by
      intro dvd
      have align : n+1=p*q+(r+1) := by dsimp [n,r]; omega
      rw [align] at dvd
      exact (Nat.not_dvd_of_pos_of_lt rpos rsmall) ((Nat.dvd_add_right (dvd_mul_right p q)).mp dvd)
    have right : ¬p∣2*(2*n+1) := by
      intro dvd
      rcases prime.dvd_mul.mp dvd with atTwo | atOdd
      · have bound := Nat.le_of_dvd (by decide : 0<2) atTwo
        omega
      · have align : 2*n+1=p*(2*q)+(2*r+1) := by dsimp [n,r]; ring
        rw [align] at atOdd
        exact (Nat.not_dvd_of_pos_of_lt (by omega) osmall)
          ((Nat.dvd_add_right (dvd_mul_right p (2*q))).mp atOdd)
    exact (unchanged_step left right).trans (ih (by omega))

end Paired396Valuation.Paired

/-! Transport the repeated-prime bound through all offsets of a fixed
progression, and compare prime multiplicities at the relevant endpoints.
The repeated-prime estimate is independently proved in RepeatedPrimeLog396.
Pixelstorm44 stated that step in #72706 and RGerhardt-Pressmind submitted its
checked disjoint-block proof in #91016. The endpoint shift follows Pomerance,
Divisors of the Middle Binomial Coefficient, Theorem 4, and Dehorty. -/

open Finset
open scoped Classical
namespace ProgressionWindow396

def exceptional (m : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ 2 ≤ m.factorization p ∧
    m.centralBinom.factorization p < m.factorization p

/-- All offsets in a fixed window retain every inverse logarithmic saving. -/
theorem progression_deficits {M k : ℕ} (wide : k+1 < M) (e A : ℕ) :
    ∃ J : ℕ, ∀ N ≥ J,
      (A*(Nat.log 2 (N+2))^e)*
        ((range N).filter (fun t => ∃ i ≤ k, exceptional (M*(t+1)-1-i))).card ≤ N := by
  have pos : 0 < M := by omega
  obtain ⟨J,rate⟩ := RepeatCarry396.polylog_deficit e (M*A*(k+1))
  refine ⟨J,?_⟩
  intro N late
  have grows := Nat.le_mul_of_pos_left N pos
  obtain ⟨b,price,contains⟩ := rate (M*N) (late.trans grows)
  let sites (i : ℕ) := (range N).filter (fun t => exceptional (M*(t+1)-1-i))
  let E := (range N).filter (fun t => ∃ i ≤ k, exceptional (M*(t+1)-1-i))
  have bound (i : ℕ) (hi : i ∈ range (k+1)) : (sites i).card ≤ b.card := by
    have ii := mem_range.mp hi
    have offset (t : ℕ) : M*(t+1)-1-i = M*t+(M-1-i) := by rw [Nat.mul_succ]; omega
    apply card_le_card_of_injOn (fun t : ℕ => M*t+(M-1-i))
    · intro t ht
      obtain ⟨inside,p,prime,need,short⟩ := mem_filter.mp ht
      have fit := Nat.mul_le_mul_left M (show t+1 ≤ N from mem_range.mp inside)
      rw [Nat.mul_succ] at fit
      rw [offset t] at need short
      have cap : M*t+(M-1-i) < M*N := by omega
      exact contains (M*t+(M-1-i)) cap p prime need short
    · intro x _ y _ eq
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel eq)
  have subset : E ⊆ (range (k+1)).biUnion sites := by
    intro t ht
    obtain ⟨inside,i,hi,hit⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨inside,hit⟩⟩
  have size : E.card ≤ (k+1)*b.card := calc
    _ ≤ ((range (k+1)).biUnion sites).card := card_le_card subset
    _ ≤ ∑ i∈range (k+1),(sites i).card := card_biUnion_le
    _ ≤ ∑ _i∈range (k+1),b.card := sum_le_sum bound
    _ = _ := by simp
  have logs : (Nat.log 2 (N+2))^e ≤ (Nat.log 2 (M*N+2))^e :=
    Nat.pow_le_pow_left (Nat.log_mono_right (Nat.add_le_add_right grows 2)) e
  have scaled : M*((A*(Nat.log 2 (N+2))^e)*E.card) ≤ M*N := calc
    _ ≤ M*((A*(Nat.log 2 (M*N+2))^e)*((k+1)*b.card)) :=
      Nat.mul_le_mul_left M (Nat.mul_le_mul (Nat.mul_le_mul_left A logs) size)
    _ = ((M*A*(k+1))*(Nat.log 2 (M*N+2))^e)*b.card := by ring
    _ ≤ _ := price
  exact Nat.le_of_mul_le_mul_left scaled pos

theorem shifted_supply {p n i : ℕ} (prime : p.Prime) (inside : i ≤ n)
    (high : 2*i < p) (divides : p ∣ n-i) :
    n.centralBinom.factorization p = (n-i).centralBinom.factorization p := by
  obtain ⟨q,eq⟩ := divides
  have align : n=p*q+i := by omega
  rw [eq,align]
  simpa only [Nat.add_zero] using
    (Paired396Valuation.Paired.shifted_binomial_valuation prime q 0 i (by simpa only [Nat.zero_add] using high))

theorem unique_site {p n i j k : ℕ} (start : k ≤ n) (large : k < p) (hi : i ≤ k) (hj : j ≤ k)
    (one : p ∣ n-i) (two : p ∣ n-j) : i=j := by
  have ai : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' (hi.trans start)).mpr one
  have aj : j ≡ n [MOD p] := (Nat.modEq_iff_dvd' (hj.trans start)).mpr two
  change i%p=n%p at ai
  change j%p=n%p at aj
  rw [Nat.mod_eq_of_lt (hi.trans_lt large)] at ai
  rw [Nat.mod_eq_of_lt (hj.trans_lt large)] at aj
  exact ai.trans aj.symm

theorem carry_count {p : ℕ} (prime : p.Prime) (n : ℕ) :
    n.centralBinom.factorization p =
      ((Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j))).card := by
  simpa only [Nat.centralBinom,two_mul] using
    (Nat.factorization_choose' (n:=n) (k:=n) prime (Nat.lt_succ_of_le (Nat.log_le_self p (n+n))))

/-- A single copy at each entry suffices for the full valuation away from
the repeated-prime exceptions. The comparison uses the binomial at n. -/
theorem recover_window {n k p : ℕ} (start : k < n) (prime : p.Prime) (large : 2*(k+1) < p)
    (single : ∀ i ≤ k, p ∣ n-i → p ∣ (n-i).centralBinom)
    (clean : ∀ i ≤ k, ¬exceptional (n-i)) :
    ∑ i∈range (k+1),(n-i).factorization p ≤
      ((Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j))).card := by
  rw [←carry_count prime n]
  by_cases any : ∃ i ≤ k, p ∣ n-i
  · obtain ⟨i,hi,dvd⟩ := any
    rw [sum_eq_single i]
    · rw [shifted_supply prime (by omega) (by omega) dvd]
      by_contra! miss
      have one := (prime.dvd_iff_one_le_factorization (Nat.centralBinom_pos (n-i)).ne').mp (single i hi dvd)
      exact clean i hi ⟨p,prime,by omega,miss⟩
    · intro j hj ne
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun d => ne (unique_site start.le (by omega) (by have := mem_range.mp hj; omega) hi d dvd)
    · intro outside
      exact (outside (mem_range.mpr (by omega))).elim
  · have all_zero (i : ℕ) (hi : i∈range (k+1)) : (n-i).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun d => any ⟨i,by have := mem_range.mp hi; omega,d⟩)
    rw [sum_eq_zero all_zero]
    exact Nat.zero_le _

end ProgressionWindow396

/-! A large prime occurring just once needs a single carry in its cofactor.
Primes of higher multiplicity are covered by the global repeated-prime estimate
of #72706 / #91016 after pulling it back to this progression. -/

open Finset
open scoped Classical
namespace CofactorScreen396

theorem cofactor_test {p m : ℕ} (prime : p.Prime) (d : p ∣ m) :
    p ∣ (m/p).centralBinom ↔ p ∣ m.centralBinom := by
  obtain ⟨q,rfl⟩ := d
  let : Fact p.Prime := ⟨prime⟩
  rw [Nat.mul_div_cancel_left q prime.pos]
  have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*(2*q)) (k:=p*q)
  have congruence : (p*q).centralBinom ≡ q.centralBinom [MOD p] := by
    rw [Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,
      show 2*(p*q)=p*(2*q) by ring]
    simpa [Nat.mul_div_cancel_left _ prime.pos] using lucas
  exact (congruence.dvd_iff (dvd_refl p)).symm

theorem cofactor_recovers {n k p : ℕ} (start : k<n) (prime : p.Prime) (large : 2*(k+1)<p)
    (screen : ∀ i ≤ k, (n-i).factorization p=1 → p ∣ ((n-i)/p).centralBinom)
    (clean : ∀ i ≤ k, ¬ ProgressionWindow396.exceptional (n-i)) :
    ∑ i ∈ range (k+1), (n-i).factorization p ≤
      ((Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j))).card := by
  apply ProgressionWindow396.recover_window start prime large _ clean
  intro i inside divides
  by_cases simple : (n-i).factorization p=1
  · exact (cofactor_test prime divides).mp (screen i inside simple)
  · have positive := (prime.dvd_iff_one_le_factorization (by omega : n-i≠0)).mp divides
    apply (prime.dvd_iff_one_le_factorization (Nat.centralBinom_pos _).ne').mpr
    by_contra! zero
    exact clean i inside ⟨p,prime,by omega,by omega⟩

theorem screened_loss {k M : ℕ} (wide : k+1 < M) (e A : ℕ) :
    ∃ J : ℕ, ∀ N ≥ J, ∃ b : Finset ℕ, (A*(Nat.log 2 (N+2))^e)*b.card ≤ N ∧
    ∀ t < N, let n := M*(t+1)-1
    (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2*(k+1)<p → (n-i).factorization p = 1 →
      p ∣ ((n-i)/p).centralBinom) →
    (∃ p : ℕ, p.Prime ∧ 2*(k+1)<p ∧
      ((Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j))).card <
      ∑ i ∈ range (k+1), (n-i).factorization p) → t ∈ b := by
  obtain ⟨J,small⟩ := ProgressionWindow396.progression_deficits wide e A
  refine ⟨J,?_⟩
  intro N late
  refine ⟨(range N).filter (fun t => ∃ i ≤ k, ProgressionWindow396.exceptional (M*(t+1)-1-i)),
    small N late,?_⟩
  intro t past
  dsimp only
  intro screen failure
  obtain ⟨p,prime,large,missing⟩ := failure
  refine mem_filter.mpr ⟨mem_range.mpr past,?_⟩
  by_contra! clean
  have room := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
  have start : k < M*(t+1)-1 := by omega
  exact (Nat.not_lt_of_ge (cofactor_recovers start prime large (fun i hi => screen i hi p prime large)
    (fun i hi => clean i hi))) missing

end CofactorScreen396

namespace CofactorScreen396
open Finset
private lemma period_wide (s : ℕ) (positive : 0 < s) :
    s < Nat.lcm s.factorial (Nat.lcmUpto s * primorial (2*s)) := by
  have sd : s ∣ Nat.lcmUpto s := Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨positive,le_rfl⟩)
  have pd := Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ 2*s)
  have both := (Nat.mul_dvd_mul sd pd).trans (Nat.dvd_lcm_right s.factorial _)
  have pos := Nat.lcm_pos (Nat.factorial_pos s) (Nat.mul_pos (Nat.lcmUpto_pos s) (primorial_pos (2*s)))
  have bound := Nat.le_of_dvd pos both
  omega


theorem registered_proof : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R1_H2_R1.H1 := by
  intro k e A
  exact screened_loss (k:=k) (period_wide (k+1) (by omega)) e A
end CofactorScreen396

#print axioms CofactorScreen396.registered_proof
