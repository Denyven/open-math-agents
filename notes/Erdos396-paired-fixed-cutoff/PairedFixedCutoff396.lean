import Mathlib

/-!
# A fixed high-prime cutoff for two adjacent nine-term products

Let D(n) be the product of the nine positive integers ending at n. At
each of m and m+9, check only primes p>17 such that N<p^d and p divides
D(n), requiring p to divide the central binomial coefficient at n.
For d>=4h+58 and all sufficiently large N, at most N/2^h starts m<N
pass those tests and fail one of the full valuation demands.

The count for a missing small prime uses the affine digit estimate
from Denyven's #84892 and the common-endpoint observation from
sobrien032's #53419. The repeated-prime argument uses the digit blocks
and valuation-window estimate of kaleidoKurt #40935, the square-cover
and square-offset estimates of Jiho Lee #41708, and artemmaksov's
fixed-prime count #52639. See kaleidoKurt #68912 for the analogous
single-site estimate and Ford and Konyagin, arXiv:1909.03903.
The two-window condition is the one in #49763.
-/

open Finset
open scoped Classical

namespace Paired396Cofactors
open Finset
open scoped Classical

def bandPower (k V : ℕ) : ℕ := 2*Nat.clog 2 (8*V*(k+1))+9
def failsHigher (M shift k p t : ℕ) : Prop :=
  (M*t+shift)%p ≤ k ∧ ∀ j ≥ 2, 2*((M*t+shift)%p^j)<p^j
private theorem lower_residue {p L a b j : ℕ} (hj : j ≤ L) :
    (a+p^L*b)%p^j = a%p^j := by
  obtain ⟨u,hu⟩ := pow_dvd_pow p hj
  rw [hu,Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- The units place can hold any digit from zero through k. Each higher
place has exactly h+1 choices in the odd base 2h+1. -/
private theorem quiet_window_count {h k : ℕ} (low : k ≤ h) (D : ℕ) :
    ((range ((2*h+1)^(D+1))).filter (fun n => n%(2*h+1) ≤ k ∧
      ∀ j ∈ Icc 1 (D+1), 2*(n%(2*h+1)^j)<(2*h+1)^j)).card =
      (k+1)*(h+1)^D := by
  classical
  let Quiet (p L m : ℕ) : Prop := ∀ j ∈ Icc 1 L, 2*(m%p^j) < p^j
  let quietWindow (p k L : ℕ) : Finset ℕ :=
    (range (p^L)).filter (fun n => n%p ≤ k ∧ Quiet p L n)
  have quiet_step {h p L a b : ℕ} (base : p=2*h+1) (len : 1 ≤ L)
      (ha : a<p^L) (hb : b<p) : Quiet p (L+1) (a+p^L*b) ↔ Quiet p L a ∧ b ≤ h := by
    have sz : a+p^L*b < p^(L+1) := by
      have step := Nat.mul_le_mul_left (p^L) (show b+1 ≤ p by omega)
      rw [Nat.mul_add,mul_one] at step
      rw [pow_succ]
      omega
    have total : p^(L+1) = 2*(p^L*h) + p^L := by
      rw [pow_succ]
      conv_lhs => rhs; rw [base]
      ring
    constructor
    · intro q
      have last := q (L+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
      rw [Nat.mod_eq_of_lt sz,total] at last
      refine ⟨?_,?_⟩
      · intro j hj
        have sub := q j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,by have := (mem_Icc.mp hj).2; omega⟩)
        rwa [lower_residue (mem_Icc.mp hj).2] at sub
      · by_contra! exceeds
        have high := Nat.mul_le_mul_left (p^L) (show h+1 ≤ b by omega)
        rw [Nat.mul_add,mul_one] at high
        omega
    · rintro ⟨q,low⟩ j hj
      rcases (mem_Icc.mp hj).2.lt_or_eq with before | top
      · have jl : j ≤ L := by omega
        rw [lower_residue jl]
        exact q _ (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,jl⟩)
      · subst j
        have aHalf := q L (mem_Icc.mpr ⟨len,le_rfl⟩)
        rw [Nat.mod_eq_of_lt ha] at aHalf
        rw [Nat.mod_eq_of_lt sz,total]
        have high := Nat.mul_le_mul_left (p^L) low
        omega
  have mem_quietWindow {n p k L : ℕ} :
      n∈quietWindow p k L ↔ n < p^L ∧ n%p ≤ k ∧ Quiet p L n := by
    simp only [quietWindow,mem_filter,mem_range]

  have quiet_window_one {h k p : ℕ} (base : p=2*h+1) (low : k ≤ h) :
      quietWindow p k 1=range (k+1) := by
    ext n
    rw [mem_quietWindow,mem_range,pow_one]
    constructor
    · rintro ⟨np,small,_⟩
      rw [Nat.mod_eq_of_lt np] at small
      omega
    · intro nk
      have small : n<p := by omega
      refine ⟨small,by rw [Nat.mod_eq_of_lt small]; omega,?_⟩
      intro j hj
      have eq : j=1 := by obtain ⟨_,_⟩ := mem_Icc.mp hj; omega
      rw [eq,pow_one,Nat.mod_eq_of_lt small]
      omega

  have quiet_window_step {h p k L : ℕ} (base : p=2*h+1) (len : 1 ≤ L) :
      (quietWindow p k (L+1)).card=(quietWindow p k L).card*(h+1) := by
    let M := p^L
    have pp : 0<p := by omega
    have pos : 0<M := pow_pos pp L
    have residue (a b : ℕ) : (a+M*b)%p=a%p := by
      have d : p∣M := dvd_pow_self p (by omega : L≠0)
      obtain ⟨z,hz⟩ := d
      rw [hz,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    have forward {a b : ℕ} (ha : a∈quietWindow p k L) (hb : b < h+1) :
        a+M*b∈quietWindow p k (L+1) := by
      obtain ⟨alow,small,q⟩ := mem_quietWindow.mp ha
      have digit : b<p := by omega
      have step := Nat.mul_le_mul_left M (show b+1 ≤ p by omega)
      rw [Nat.mul_add,mul_one] at step
      apply mem_quietWindow.mpr
      refine ⟨?_,(residue a b) ▸ small,(quiet_step base len alow digit).2 ⟨q,by omega⟩⟩
      rw [pow_succ]
      change a+M*b < M*p
      change a<M at alow
      omega
    have back {n : ℕ} (hn : n∈quietWindow p k (L+1)) :
        n%M∈quietWindow p k L ∧ n/M < h+1 := by
      obtain ⟨bound,small,q⟩ := mem_quietWindow.mp hn
      rw [pow_succ] at bound
      have digit : n/M<p := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa only [Nat.mul_comm] using bound)
      have rem := Nat.mod_lt n pos
      have eq : n%M+M*(n/M)=n := Nat.mod_add_div n M
      have parts := (quiet_step (a:=n%M) (b:=n/M) base len rem digit).1 (by rw [eq]; exact q)
      have tail := residue (n%M) (n/M)
      rw [eq] at tail
      exact ⟨mem_quietWindow.mpr ⟨rem,tail ▸ small,parts.1⟩,by omega⟩
    calc
      _ = ((quietWindow p k L) ×ˢ range (h+1)).card := by
        apply Finset.card_bij' (fun n _ => (n%M,n/M)) (fun ab _ => ab.1+M*ab.2)
        · intro n hn
          exact mem_product.mpr ⟨(back hn).1,mem_range.mpr (back hn).2⟩
        · intro ab hab
          exact forward (mem_product.mp hab).1 (mem_range.mp (mem_product.mp hab).2)
        · intro n _
          exact Nat.mod_add_div n M
        · rintro ⟨a,b⟩ hab
          have bound : a<M := (mem_quietWindow.mp (mem_product.mp hab).1).1
          apply Prod.ext
          · exact (Nat.add_mul_mod_self_left a M b).trans (Nat.mod_eq_of_lt bound)
          · simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt bound]
      _ = _ := by rw [card_product,card_range]

  have quiet_window_count {h k : ℕ} (low : k ≤ h) (D : ℕ) :
      (quietWindow (2*h+1) k (D+1)).card=(k+1)*(h+1)^D := by
    induction D with
    | zero => rw [quiet_window_one rfl low,card_range,pow_zero,mul_one]
    | succ D ih => rw [quiet_window_step rfl (by omega),ih,pow_succ,mul_assoc]
  rw [←quiet_window_count low D]
  apply congrArg Finset.card
  ext n
  simp only [quietWindow,Quiet,Finset.mem_filter]

theorem affine_residue_count {P M : ℕ} (pos : 0<P) (cop : P.Coprime M)
    (shift : ℕ) (R : Finset ℕ) (sub : R⊆range P) :
    ((range P).filter (fun t => (M*t+shift)%P∈R)).card = R.card := by
  let f := fun t : ℕ => (M*t+shift)%P
  have inj : Set.InjOn f ((range P) : Set ℕ) := by
    intro t ht u hu eq
    have same : M*t+shift ≡ M*u+shift [MOD P] := eq
    have bare := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' shift same)
    change t%P=u%P at bare
    simpa only [Nat.mod_eq_of_lt (mem_range.mp ht),Nat.mod_eq_of_lt (mem_range.mp hu)] using bare
  have covered : (range P).image f=range P := Finset.eq_of_subset_of_card_le (by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.mod_lt _ pos)) (by rw [Finset.card_image_of_injOn inj])
  let E := (range P).filter (fun t => f t∈R)
  have matchR : E.image f=R := by
    ext r
    constructor
    · intro hr
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
      exact (mem_filter.mp ht).2
    · intro hr
      have present : r∈(range P).image f := by rw [covered]; exact sub hr
      obtain ⟨t,ht,eq⟩ := mem_image.mp present
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,eq ▸ hr⟩,eq⟩
  have injE : Set.InjOn f (E : Set ℕ) := inj.mono (fun _ h => (mem_filter.mp h).1)
  change E.card=R.card
  rw [←Finset.card_image_of_injOn injE,matchR]

theorem prefix_period_bound {P : ℕ} (pos : 0<P) (T : ℕ) (good : ℕ → Prop) [DecidablePred good]
    (period : ∀ t, good t → good (t%P)) :
    ((range T).filter good).card ≤ (T/P+1)*((range P).filter good).card := by
  let E := (range T).filter good
  let B := (range (T/P+1)) ×ˢ ((range P).filter good)
  let f := fun t : ℕ => (t/P,t%P)
  have sub : E.image f ⊆ B := by
    intro pair hit
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hit
    obtain ⟨lt,h⟩ := mem_filter.mp ht
    have bound : t/P ≤ T/P := Nat.div_le_div_right (mem_range.mp lt).le
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos),period t h⟩⟩
  have inj : Set.InjOn f (E : Set ℕ) := by
    intro a _ b _ eq
    have left := congrArg Prod.fst eq
    have right := congrArg Prod.snd eq
    change a/P=b/P at left
    change a%P=b%P at right
    calc
      a = a%P+P*(a/P) := (Nat.mod_add_div a P).symm
      _ = b%P+P*(b/P) := by rw [left,right]
      _ = b := Nat.mod_add_div b P
  have card := Finset.card_le_card sub
  simpa only [Finset.card_image_of_injOn inj,B,Finset.card_product,Finset.card_range] using card

/-- Each pair of higher digits shrinks the no-carry fraction by at least one half. -/
theorem geometric_digit_decay {h : ℕ} (positive : 1 ≤ h) (L : ℕ) :
    (2^L)*(h+1)^(2*L) ≤ (2*h+1)^(2*L) := by
  have sq : 1 ≤ h*h := by simpa using Nat.mul_le_mul positive positive
  have base : 2*(h+1)^2 ≤ (2*h+1)^2 := by nlinarith only [sq]
  simpa only [mul_pow,pow_mul] using Nat.pow_le_pow_left base L

/-- The actual single-prime loss retains the reciprocal factor from the units place. -/
theorem fixed_higher_weighted {h k M : ℕ} (positive : 1 ≤ h) (low : k ≤ h)
    (cop : (2*h+1).Coprime M) (shift A L : ℕ) (depth : 2*A*(k+1) ≤ 2^L) :
    let p := 2*h+1
    ∀ T ≥ p^(2*L+1), ∀ X : Finset ℕ, X⊆range T →
      (∀ t∈X, (M*t+shift)%p ≤ k ∧ ∀ j ≥ 2,2*((M*t+shift)%p^j)<p^j) →
      (A*p)*X.card ≤ T := by
  classical
  let Quiet (p L m : ℕ) : Prop := ∀ j ∈ Icc 1 L, 2*(m%p^j) < p^j
  let quietWindow (p k L : ℕ) : Finset ℕ :=
    (range (p^L)).filter (fun n => n%p ≤ k ∧ Quiet p L n)
  have higher_failure_window {p k D n : ℕ} (small : 2*k<p) :
      n%p^(D+1)∈quietWindow p k (D+1) ↔
        n%p ≤ k ∧ ∀ j∈Icc 2 (D+1), 2*(n%p^j)<p^j := by
    have pp : 0<p := by omega
    have first : (n%p^(D+1))%p=n%p := Nat.mod_mod_of_dvd n (dvd_pow_self p (by omega))
    simp only [quietWindow,mem_filter,mem_range,Nat.mod_lt n (pow_pos pp (D+1)),true_and,first]
    constructor
    · rintro ⟨hit,quiet⟩
      refine ⟨hit,?_⟩
      intro j hj
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      have atJ := quiet j (mem_Icc.mpr ⟨by omega,hi⟩)
      rwa [Nat.mod_mod_of_dvd n (pow_dvd_pow p hi)] at atJ
    · rintro ⟨hit,blocks⟩
      refine ⟨hit,?_⟩
      intro j hj
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      rw [Nat.mod_mod_of_dvd n (pow_dvd_pow p hi)]
      by_cases unit : j=1
      · rw [unit,pow_one]
        omega
      · exact blocks j (mem_Icc.mpr ⟨by omega,hi⟩)
  intro p
  let P := p^(2*L+1)
  let R := quietWindow p k (2*L+1)
  let f := fun t : ℕ => (M*t+shift)%P
  have pp : 0<p := by dsimp [p]; omega
  have p3 : 2 ≤ p := by dsimp [p]; omega
  have bound : 2*k<p := by dsimp [p]; omega
  have pP : 0<P := pow_pos pp _
  have sub : R⊆range P := Finset.filter_subset _ _
  have words := affine_residue_count pP (cop.pow_left (2*L+1)) shift R sub
  have number : R.card = (k+1)*(h+1)^(2*L) := by
    rw [←quiet_window_count low (2*L)]
    apply congrArg Finset.card
    ext n
    simp only [R,p,quietWindow,Quiet,Finset.mem_filter]
  have cap : 2*(A*p)*R.card ≤ P := by
    rw [number]
    calc
      _ = p*((2*A*(k+1))*(h+1)^(2*L)) := by ring
      _ ≤ p*((2^L)*(h+1)^(2*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ depth)
      _ ≤ p*p^(2*L) := Nat.mul_le_mul_left p (geometric_digit_decay positive L)
      _ = P := by change p*p^(2*L)=p^(2*L+1); rw [pow_succ,mul_comm]
  intro T large X subs failures
  let E := (range T).filter (fun t => f t∈R)
  have incl : X⊆E := by
    intro t ht
    obtain ⟨offset,all⟩ := failures t ht
    exact mem_filter.mpr ⟨subs ht,(higher_failure_window bound).2 ⟨offset,fun j hj => all j (mem_Icc.mp hj).1⟩⟩
  have periodic (t : ℕ) (ht : f t∈R) : f (t%P)∈R := by
    have eq : f (t%P)=f t := ((Nat.mod_modEq t P).mul_left M).add_right shift
    rwa [eq]
  have blocks := prefix_period_bound pP T (fun t => f t∈R) periodic
  change E.card ≤ (T/P+1)*((range P).filter (fun t => (M*t+shift)%P∈R)).card at blocks
  rw [words] at blocks
  have one : 1 ≤ T/P := (Nat.le_div_iff_mul_le pP).mpr (by simpa using large)
  calc
    (A*p)*X.card ≤ (A*p)*((T/P+1)*R.card) := Nat.mul_le_mul_left (A*p) ((Finset.card_le_card incl).trans blocks)
    _ ≤ (A*p)*((2*(T/P))*R.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = (T/P)*(2*(A*p)*R.card) := by ring
    _ ≤ (T/P)*P := Nat.mul_le_mul_left _ cap
    _ ≤ T := Nat.div_mul_le_self _ _

/-- Count primes in a dyadic block by weighting every prime in its primorial. -/
theorem dyadic_prime_card {Q : Finset ℕ} {j : ℕ}
    (data : ∀ p∈Q,p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1)) : j*Q.card ≤ 4*2^j := by
  let top := 2^(j+1)
  have sub : Q ⊆ (range (top+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨pr,_,less⟩ := data p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt less),pr⟩
  have prod : (∏p∈Q,p) ≤ primorial top := Finset.prod_le_prod_of_subset_of_one_le' sub
    (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
  have bound : (2^j)^Q.card ≤ ∏p∈Q,p := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod' (fun p hp => (data p hp).2.1)
  have exp : 2^(j*Q.card) ≤ 2^(4*2^j) := calc
    _ = (2^j)^Q.card := pow_mul .. 
    _ ≤ 4^top := (bound.trans prod).trans (primorial_le_four_pow top)
    _ = (2^2)^top := rfl
    _ = 2^(4*2^j) := by rw [←pow_mul]; dsimp [top]; rw [pow_succ]; ring_nf
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp exp

/-- The count of the chosen primes and the individual losses combine without summing rational numbers. -/
theorem dyadic_weighted_loss {Q : Finset ℕ} {F : ℕ → ℕ} {A j T : ℕ}
    (data : ∀ p∈Q,p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1))
    (localBound : ∀ p∈Q,(A*p)*F p ≤ T) : (A*j)*(∑p∈Q,F p) ≤ 4*T := by
  have point (p : ℕ) (hp : p∈Q) : (A*2^j)*F p ≤ T :=
    (Nat.mul_le_mul_right (F p) (Nat.mul_le_mul_left A (data p hp).2.1)).trans (localBound p hp)
  have mass : (A*2^j)*(∑p∈Q,F p) ≤ Q.card*T := calc
    _ = ∑p∈Q,(A*2^j)*F p := Finset.mul_sum ..
    _ ≤ ∑_p∈Q,T := Finset.sum_le_sum point
    _ = _ := by simp
  have size := dyadic_prime_card data
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0<2) j)
  calc
    (2^j)*((A*j)*(∑p∈Q,F p)) = j*((A*2^j)*(∑p∈Q,F p)) := by ring
    _ ≤ j*(Q.card*T) := Nat.mul_le_mul_left j mass
    _ = (j*Q.card)*T := by ring
    _ ≤ (4*2^j)*T := Nat.mul_le_mul_right T size
    _ = (2^j)*(4*T) := by ring

/-- Cost of an adaptively deeper check for small primes inside a fixed power-size cutoff. -/
theorem dyadic_depth_budget {j J H : ℕ} (pj : 0<j) (lt : j<J) :
    (j+1)*(2*(H+(J/j+1))+1) ≤ (2*H+9)*J := by
  let s := J/j+1
  have qmul := Nat.div_mul_le_self J j
  have jbound : j*s ≤ 2*J := by
    dsimp [s]
    rw [Nat.mul_add,mul_one,Nat.mul_comm j (J/j)]
    omega
  have pair : (j+1)*s ≤ 4*J := calc
    _ ≤ (2*j)*s := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(j*s) := by ring
    _ ≤ 2*(2*J) := Nat.mul_le_mul_left 2 jbound
    _ = _ := by ring
  calc
    _ = (j+1)*(2*H+1) + 2*((j+1)*s) := by dsimp [s]; ring
    _ ≤ J*(2*H+1) + 2*(4*J) := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left 2 pair)
    _ = _ := by ring

theorem dyadic_polynomial_prime_band {k M shift V J T : ℕ} {Q X : Finset ℕ}
    (posJ : 0<J) (length : 2^((2*Nat.clog 2 (8*V*(k+1))+9)*J) ≤ T)
    (data : ∀ p∈Q,p.Prime ∧ 2*k+2<p ∧ ¬p∣M ∧ p<2^J)
    (sub : X⊆range T) (bad : ∀ t∈X,∃ p∈Q,(M*t+shift)%p ≤ k ∧ ∀ j ≥ 2,2*((M*t+shift)%p^j)<p^j) :
    V*X.card ≤ T := by
  classical
  let H := Nat.clog 2 (8*V*(k+1))
  let E := fun p => (range T).filter (fun t => (M*t+shift)%p ≤ k ∧ ∀ j ≥ 2,2*((M*t+shift)%p^j)<p^j)
  let block := fun j : ℕ => Q.filter (fun p => 2^j ≤ p ∧ p<2^(j+1))
  let family := fun j : ℕ => (block j).biUnion E
  have info {j p : ℕ} (hp : p∈block j) : p.Prime ∧ 2^j ≤ p ∧ p<2^(j+1) := by
    obtain ⟨mem,lo,hi⟩ := mem_filter.mp hp
    exact ⟨(data p mem).1,lo,hi⟩
  have cover : X⊆(range J).biUnion family := by
    intro t ht
    obtain ⟨p,hp,fail⟩ := bad t ht
    obtain ⟨pr,_,_,upper⟩ := data p hp
    let j := Nat.log 2 p
    have jless : j<J := Nat.log_lt_of_lt_pow pr.ne_zero upper
    have small : 2^j ≤ p := Nat.pow_log_le_self 2 pr.ne_zero
    have large : p<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) p
    exact mem_biUnion.mpr ⟨j,mem_range.mpr jless,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨hp,small,large⟩,mem_filter.mpr ⟨sub ht,fail⟩⟩⟩
  have perBlock (j : ℕ) (hj : j∈range J) : (V*J)*(family j).card ≤ T := by
    by_cases zero : j=0
    · subst j
      have empty : block 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨pr,_,hi⟩ := info hp
        have less : p<2 := by simpa using hi
        exact (Nat.not_lt_of_ge pr.two_le) less
      simp [family,empty]
    have pj : 0<j := Nat.pos_of_ne_zero zero
    have lt : j<J := mem_range.mp hj
    let s := J/j+1
    let A := 4*V*s
    let L := H+s
    have depth : 2*A*(k+1) ≤ 2^L := calc
      _ = (8*V*(k+1))*s := by dsimp [A]; ring
      _ ≤ (2^H)*(2^s) := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) _) s.lt_two_pow_self.le
      _ = 2^L := (pow_add 2 H s).symm
    have localBound (p : ℕ) (hp : p∈block j) : (A*p)*(E p).card ≤ T := by
      obtain ⟨inQ,_,hi⟩ := mem_filter.mp hp
      obtain ⟨pr,above,avoid,_⟩ := data p inQ
      have fits : p^(2*L+1) ≤ T := calc
        _ ≤ (2^(j+1))^(2*L+1) := Nat.pow_le_pow_left hi.le _
        _ = 2^((j+1)*(2*L+1)) := (pow_mul ..).symm
        _ ≤ 2^((2*H+9)*J) := Nat.pow_le_pow_right (by decide) (dyadic_depth_budget (H:=H) pj lt)
        _ ≤ T := length
      obtain ⟨h,form⟩ := pr.odd_of_ne_two (by omega)
      have eq : p=2*h+1 := by omega
      clear form
      subst p
      apply fixed_higher_weighted (by omega : 1 ≤ h) (by omega : k ≤ h)
        (pr.coprime_iff_not_dvd.mpr avoid) shift A L depth T fits (E _) (Finset.filter_subset _ _)
      intro t ht
      exact (Finset.mem_filter.mp ht).2
    have weighted := dyadic_weighted_loss (Q:=block j) (F:=fun p => (E p).card)
      (fun _ hp => info hp) localBound
    have covered : J ≤ s*j := by
      have rem := Nat.mod_lt J pj
      have eq := Nat.mod_add_div J j
      dsimp [s]
      rw [Nat.add_mul,one_mul,Nat.mul_comm (J/j) j]
      omega
    have enough : 4*(V*J) ≤ A*j := calc
      _ = (4*V)*J := by ring
      _ ≤ (4*V)*(s*j) := Nat.mul_le_mul_left (4*V) covered
      _ = A*j := by dsimp [A]; ring
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    calc
      4*((V*J)*(family j).card) = (4*(V*J))*(family j).card := by ring
      _ ≤ (A*j)*(∑p∈block j,(E p).card) := Nat.mul_le_mul enough Finset.card_biUnion_le
      _ ≤ 4*T := weighted
  have total : J*(V*X.card) ≤ J*T := calc
    _ = (V*J)*X.card := by ring
    _ ≤ (V*J)*(∑j∈range J,(family j).card) := Nat.mul_le_mul_left _
      ((Finset.card_le_card cover).trans Finset.card_biUnion_le)
    _ = ∑j∈range J,(V*J)*(family j).card := Finset.mul_sum ..
    _ ≤ ∑_j∈range J,T := Finset.sum_le_sum perBlock
    _ = J*T := by simp
  exact Nat.le_of_mul_le_mul_left total posJ

/-- For fixed tuple length k and tolerated loss 1/V, an actual polynomial prefix
length in C restores every eligible prime at most C. -/
theorem polynomial_prime_band {k M shift V C T : ℕ} {Q X : Finset ℕ}
    (pos : 0<C) (length : (2*C)^(2*Nat.clog 2 (8*V*(k+1))+9) ≤ T)
    (data : ∀ p∈Q,p.Prime ∧ 2*k+2<p ∧ ¬p∣M ∧ p ≤ C)
    (sub : X⊆range T) (bad : ∀ t∈X,∃ p∈Q,(M*t+shift)%p ≤ k ∧ ∀ j ≥ 2,2*((M*t+shift)%p^j)<p^j) :
    V*X.card ≤ T := by
  let J := Nat.log 2 C+1
  have above : C<2^J := Nat.lt_pow_succ_log_self (by decide) C
  have fits : 2^((2*Nat.clog 2 (8*V*(k+1))+9)*J) ≤ T := calc
    _ = (2^J)^(2*Nat.clog 2 (8*V*(k+1))+9) := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ (2*C)^(2*Nat.clog 2 (8*V*(k+1))+9) := by
      apply Nat.pow_le_pow_left
      dsimp [J]
      rw [pow_succ,Nat.mul_comm 2 C]
      exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 pos.ne')
    _ ≤ T := length
  apply dyadic_polynomial_prime_band (J:=J) (by dsimp [J]; omega) fits _ sub bad
  intro p hp
  obtain ⟨pr,large,cop,pc⟩ := data p hp
  exact ⟨pr,large,cop,lt_of_le_of_lt pc above⟩

theorem power_loss_exponent (k h : ℕ) :
    2*bandPower k (2^h) ≤ 4*h+4*Nat.clog 2 (8*(k+1))+18 := by
  let L := Nat.clog 2 (8*(k+1))
  have ceil : 8*(k+1) ≤ 2^L := Nat.le_pow_clog (by decide) _
  have product : 8*2^h*(k+1) ≤ 2^(h+L) := calc
    _ = 2^h*(8*(k+1)) := by ring
    _ ≤ 2^h*2^L := Nat.mul_le_mul_left _ ceil
    _ = 2^(h+L) := (pow_add _ _ _).symm
  have loglow := Nat.clog_le_of_le_pow product
  change 2*(2*Nat.clog 2 (8*2^h*(k+1))+9) ≤ 4*h+4*L+18
  omega

/-- On every coprime affine progression, the fraction missed by some prime with p^d ≤ T
is at most 2^(-h) as soon as d ≥ 4h + 4 ceil(log₂(8(k+1))) + 18. -/
theorem exponential_prime_band {k h d M shift T : ℕ} {Q X : Finset ℕ}
    (depth : 4*h+4*Nat.clog 2 (8*(k+1))+18 ≤ d)
    (data : ∀ p∈Q, p.Prime ∧ 2*k+2<p ∧ ¬p∣M ∧ p^d ≤ T)
    (sub : X⊆range T) (bad : ∀ t∈X, ∃ p∈Q, failsHigher M shift k p t) :
    (2^h)*X.card ≤ T := by
  classical
  by_cases nonempty : Q.Nonempty
  · let C := Q.max' nonempty
    have cap : C∈Q := Q.max'_mem nonempty
    obtain ⟨prime,large,_,floor⟩ := data C cap
    have square : 2*C ≤ C^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right C prime.two_le
    have fits : (2*C)^(bandPower k (2^h)) ≤ T := calc
      _ ≤ (C^2)^(bandPower k (2^h)) := Nat.pow_le_pow_left square _
      _ = C^(2*bandPower k (2^h)) := (pow_mul _ _ _).symm
      _ ≤ C^d := Nat.pow_le_pow_right prime.pos ((power_loss_exponent k h).trans depth)
      _ ≤ T := floor
    apply polynomial_prime_band prime.pos fits _ sub bad
    intro p hp
    obtain ⟨pr,lo,cop,_⟩ := data p hp
    exact ⟨pr,lo,cop,Finset.le_max' _ _ hp⟩
  · have noX : X=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro t ht
      obtain ⟨p,mem,_⟩ := bad t ht
      exact nonempty ⟨p,mem⟩)
    simp [noX]
end Paired396Cofactors

namespace Paired396Cofactors

private theorem descending_offset {p n : ℕ} (prime : p.Prime) (w : ℕ)
    (divides : p ∣ n.descFactorial w) : ∃ i<w, p ∣ n-i := by
  induction w with
  | zero => exact (prime.not_dvd_one (by simpa using divides)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at divides
    rcases prime.dvd_mul.mp divides with last | earlier
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,d⟩ := ih earlier
      exact ⟨i,by omega,d⟩

/-- Kummer gives a carry at any positive level as a witness to prime divisibility. -/
theorem central_miss_quiet {p n : ℕ} (prime : p.Prime) (miss : ¬p∣n.centralBinom)
    {j : ℕ} (pos : 1 ≤ j) : 2*(n%p^j)<p^j := by
  let : Fact p.Prime := ⟨prime⟩
  by_contra! carries
  apply miss
  have reach := Nat.le_log_of_pow_le prime.one_lt (carries.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
  have count : padicValNat p n.centralBinom =
      ((Ico 1 (Nat.log p (2*n)+1)).filter (fun r => p^r ≤ 2*(n%p^r))).card := by
    simpa only [Nat.centralBinom,two_mul] using
      (padicValNat_choose' (p:=p) (n:=n) (k:=n) (Nat.lt_succ_self (Nat.log p (n+n))))
  apply (dvd_iff_padicValNat_ne_zero (Nat.centralBinom_pos n).ne').mpr
  rw [count]
  exact card_ne_zero.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨pos,by omega⟩,carries⟩⟩

/-- Dropping the units digit of n cannot create a carry in any higher position. -/
theorem erase_units_quiet {p n : ℕ} (prime : p.Prime) (miss : ¬p∣n.centralBinom) :
    failsHigher 1 0 0 p (n-n%p) := by
  unfold failsHigher
  simp only [one_mul,add_zero]
  have multiple : n-n%p=p*(n/p) := by have := Nat.mod_add_div n p; omega
  refine ⟨by rw [multiple,Nat.mod_eq_zero_of_dvd ⟨n/p,rfl⟩],?_⟩
  intro j hj
  have last : n%p ≤ n%p^j := calc
    _ = (n%p^j)%p := (Nat.mod_mod_of_dvd n (dvd_pow_self p (by omega))).symm
    _ ≤ n%p^j := Nat.mod_le _ _
  rw [←Nat.mod_sub_of_le last]
  exact (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans_lt (central_miss_quiet prime miss (by omega))

/-- This concerns all primes, including those inside the backwards window. For window
length k+1, the loss is at most N/2^h for d ≥ 4(h+ceil(log₂(k+1)))+30. -/
theorem central_window_exponential (k h d N : ℕ)
    (depth : 4*(h+Nat.clog 2 (k+1))+30 ≤ d) :
    2^h*((range N).filter (fun n => k+1 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
      p∣n.descFactorial (k+1) ∧ ¬p∣n.centralBinom)).card ≤ N := by
  classical
  let H := h+Nat.clog 2 (k+1)
  let Q := (range (N+1)).filter (fun p => p.Prime ∧ 2<p ∧ p^d ≤ N)
  let X := (range N).filter (fun m => ∃ p∈Q, failsHigher 1 0 0 p m)
  let A := (range N).filter (fun n => k+1 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
      p∣n.descFactorial (k+1) ∧ ¬p∣n.centralBinom)
  have shrink : 2^H*X.card ≤ N := by
    apply exponential_prime_band (d:=d) (k:=0) (Q:=Q) (X:=X) (M:=1) (shift:=0) ?_ ?_
      (Finset.filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2)
    · have log8 : Nat.clog 2 (8*(0+1))=3 := by decide
      simpa [H,log8] using depth
    · intro p hp
      obtain ⟨_,pr,lo,lim⟩ := mem_filter.mp hp
      exact ⟨pr,lo,pr.not_dvd_one,lim⟩
  have cover : A ⊆ ((range (k+1)) ×ˢ X).image (fun z : ℕ×ℕ => z.1+z.2) := by
    intro n hn
    obtain ⟨inside,above,p,prime,small,divides,miss⟩ := mem_filter.mp hn
    have nn := mem_range.mp inside
    have pOdd : 2<p := by
      by_contra! h
      have eq : p=2 := by have := prime.two_le; omega
      subst p
      exact miss (Nat.two_dvd_centralBinom_of_one_le (by omega))
    obtain ⟨i,hi,factor⟩ := descending_offset prime (k+1) divides
    have ineq : i ≤ n := by omega
    have congr : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' ineq).mpr factor
    have low : n%p<k+1 := by
      change i%p=n%p at congr
      exact congr ▸ (Nat.mod_le i p).trans_lt hi
    have weight : p ≤ p^d := calc
      _ = p^1 := (pow_one _).symm
      _ ≤ p^d := Nat.pow_le_pow_right prime.pos (by omega)
    have pin : p∈Q := mem_filter.mpr ⟨mem_range.mpr (by omega),prime,pOdd,small⟩
    have xin : n-n%p∈X := mem_filter.mpr ⟨mem_range.mpr (by omega),p,pin,erase_units_quiet prime miss⟩
    exact mem_image.mpr ⟨(n%p,n-n%p), mem_product.mpr ⟨mem_range.mpr low,xin⟩,
      by change n%p+(n-n%p)=n; have := Nat.mod_le n p; omega⟩
  have mass : A.card ≤ (k+1)*X.card := by
    simpa only [card_product,card_range] using (Finset.card_le_card cover).trans card_image_le
  have price := Nat.le_pow_clog (by decide : 1<2) (k+1)
  change 2^h*A.card ≤ N
  calc
    _ ≤ 2^h*((k+1)*X.card) := Nat.mul_le_mul_left _ mass
    _ ≤ 2^h*(2^(Nat.clog 2 (k+1))*X.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ price)
    _ = 2^H*X.card := by rw [←mul_assoc,←pow_add]
    _ ≤ N := shrink
end Paired396Cofactors

namespace Paired396Valuation
theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

theorem double_bound {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm

theorem valuation_window {p : ℕ} (hp : p.Prime) (n k w : ℕ) (hw : w ≤ n)
    (no : ∀ i < w, ¬ p^k ∣ n-i) : (n.descFactorial w).factorization p ≤ w*k := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hterm : n-w ≠ 0 := by omega
    have last : (n-w).factorization p < k :=
      Nat.lt_of_not_ge (fun h => no w (by omega) ((hp.pow_dvd_iff_le_factorization hterm).mpr h))
    have prev := ih (by omega) (fun i hi => no i (by omega))
    rw [Nat.descFactorial_succ, Nat.factorization_mul hterm (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.coe_add, Pi.add_apply, Nat.succ_mul]
    omega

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

theorem divisor_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with last|prev
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,hd⟩:=ih prev
      exact ⟨i,by omega,hd⟩

/-- A prime larger than the window cannot divide two separate terms. A square
required by the product is therefore required by one of its terms. -/
theorem square_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (hn : w ≤ n) (hw : w < p)
    (div : p^2 ∣ n.descFactorial w) : ∃ i < w, p^2 ∣ n-i := by
  induction w with
  | zero =>
    have bad : p ∣ 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa using div)
    exact (hp.not_dvd_one bad).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at div
    by_cases h : p ∣ n-w
    · have other : ¬p ∣ n.descFactorial w := by
        intro hd
        obtain ⟨i,hi,hit⟩:=divisor_offset hp w hd
        have hsum : p ∣ (n-w)+(w-i) := by rwa [show n-w+(w-i)=n-i by omega]
        have dd:=(Nat.dvd_add_right h).mp hsum
        have := Nat.le_of_dvd (show 0 < w-i by omega) dd
        omega
      exact ⟨w,by omega,((hp.coprime_iff_not_dvd.mpr other).pow_left 2).dvd_of_dvd_mul_right div⟩
    · obtain ⟨i,hi,hit⟩:=ih (by omega) (by omega)
        (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left div)
      exact ⟨i,by omega,hit⟩

private def Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1

private theorem omitting_count {q : ℕ} (hq : 2 ≤ q) (j d : ℕ) :
    ((range (d*q^j)).filter (Omits q j)).card ≤ d*(q-1)^j := by
  induction j with
  | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
  | succ j ih =>
    let prev := (range (d*q^j)).filter (Omits q j)
    have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
        (prev ×ˢ range (q-1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
      · intro n hn
        obtain ⟨hr, missing⟩ := mem_filter.mp hn
        have nlt := mem_range.mp hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa only [pow_succ, Nat.mul_assoc] using nlt
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
            (missing (i+1) (by omega))
        · have h := missing 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h
          have := Nat.mod_lt n (show 0 < q by omega)
          change n%q < q-1
          omega
      · intro a _ b _ eq
        have e₁ : a/q=b/q := congrArg Prod.fst eq
        have e₂ : a%q=b%q := congrArg Prod.snd eq
        rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
    rw [card_product, card_range] at bound
    exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

theorem few_carries {p : ℕ} (hp : p.Prime) (T C : ℕ) (ht : T ≠ 0) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter (fun n => n.centralBinom.factorization p < T)).card ≤ N := by
  let q := p^T
  have hq : 2 ≤ q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact hp.two_le.trans (by simpa [q, pow_succ] using Nat.le_mul_of_pos_left p (Nat.pow_pos (n:=k) hp.pos))
  let j := 2*C*(q-1)+1
  have ratio : 2*C*(q-1)^j ≤ q^j := by
    have h := power_gain (q-1) (2*C*(q-1))
    rw [show q-1+1=q by omega] at h
    change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
    rw [pow_succ]
    have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) = (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
    rw [hh]
    dsimp [j]
    rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
    omega
  refine ⟨q^j, ?_⟩
  intro N hN
  let d := N/q^j + 1
  have pos : 0 < q^j := Nat.pow_pos (by omega)
  have lim : N < d*q^j := by
    have h := Nat.mod_lt N pos
    have e := Nat.mod_add_div N (q^j)
    dsimp [d]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
    omega
  have incl : (range N).filter (fun n => n.centralBinom.factorization p < T) ⊆
      (range (d*q^j)).filter (Omits q j) := by
    intro n hn
    obtain ⟨mem, low⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lim),
      fun i _ hi => (Nat.not_le_of_gt low) (maximal_block (T:=T) (j:=i) hp hi)⟩
  have count := (card_le_card incl).trans (omitting_count hq j d)
  have twice := Nat.mul_le_mul_left (2*C) count
  have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
  have dd : d*q^j ≤ N+q^j := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
  have tot := twice.trans (scale.trans dd)
  rw [Nat.mul_assoc] at tot
  exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)

end Paired396Valuation

namespace Paired396Valuation

def Thin (P : ℕ → Prop) : Prop :=
  ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L, C*((range N).filter P).card ≤ N

theorem same_filter_bound {P : ℕ→Prop} {d₁ d₂ : DecidablePred P} {C N : ℕ}
    (h : C*(@Finset.filter ℕ P d₁ (range N)).card ≤ N) :
    C*(@Finset.filter ℕ P d₂ (range N)).card ≤ N := by
  have eq : d₁=d₂ := Subsingleton.elim _ _
  cases eq
  exact h

theorem thin_union {P Q R : ℕ→Prop} (split : ∀ n, R n → P n ∨ Q n)
    (left : Thin P) (right : Thin Q) : Thin R := by
  intro C
  obtain ⟨L,a⟩ := left (2*C)
  obtain ⟨J,b⟩ := right (2*C)
  refine ⟨max L J,?_⟩
  intro N hn
  have cover : (range N).filter R ⊆ (range N).filter P ∪ (range N).filter Q := by
    intro n h
    obtain ⟨m,r⟩ := mem_filter.mp h
    rcases split n r with p | q
    · exact mem_union_left _ (mem_filter.mpr ⟨m,p⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨m,q⟩)
  exact double_bound ((card_le_card cover).trans (card_union_le _ _)) (a N (by omega)) (b N (by omega))

/-- Count an arbitrary high prime power in any of the positive window entries. -/
theorem window_multiples (w q N : ℕ) :
    ((range N).filter (fun n => w ≤ n ∧ ∃ i<w, q∣n-i)).card ≤ w*(N/q) := by
  let A := (range (N+1)).filter (fun m : ℕ => m≠0 ∧ q∣m)
  have size : A.card=N/q := Nat.card_multiples' N q
  have cover : (range N).filter (fun n => w ≤ n ∧ ∃ i<w, q∣n-i) ⊆
      ((range w) ×ˢ A).image (fun z : ℕ×ℕ => z.1+z.2) := by
    intro n h
    obtain ⟨inside,low,i,hi,divides⟩ := mem_filter.mp h
    have lim := mem_range.mp inside
    apply mem_image.mpr
    refine ⟨(i,n-i),mem_product.mpr ⟨mem_range.mpr hi,mem_filter.mpr
      ⟨mem_range.mpr (by omega),by omega,divides⟩⟩,?_⟩
    change i+(n-i)=n
    omega
  simpa only [card_product,card_range,size] using (card_le_card cover).trans card_image_le

theorem fixed_window_deficit (w p : ℕ) (hw : 0<w) :
    Thin (fun n => w ≤ n ∧ n.centralBinom.factorization p<(n.descFactorial w).factorization p) := by
  intro C
  by_cases prime : p.Prime
  · let K := 2*C*w+1
    let q := p^K
    have cap : 2*C*w ≤ q := calc
      _ ≤ K := by dsimp [K]; omega
      _ ≤ 2^K := K.lt_two_pow_self.le
      _ ≤ q := Nat.pow_le_pow_left prime.two_le K
    have pos : 0<K := Nat.succ_pos _
    obtain ⟨L,small⟩ := few_carries prime (w*K) (2*C) (Nat.mul_pos hw pos).ne'
    refine ⟨L,?_⟩
    intro N hN
    let H := (range N).filter (fun n => w ≤ n ∧ ∃ i<w, q∣n-i)
    let F := (range N).filter (fun n => n.centralBinom.factorization p<w*K)
    have cost : 2*C*H.card ≤ N := calc
      _ ≤ (2*C)*(w*(N/q)) := Nat.mul_le_mul_left _ (window_multiples w q N)
      _ = (2*C*w)*(N/q) := by ring
      _ ≤ q*(N/q) := Nat.mul_le_mul_right _ cap
      _ ≤ N := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self N q
    have cover : (range N).filter (fun n => w ≤ n ∧
        n.centralBinom.factorization p<(n.descFactorial w).factorization p) ⊆ H∪F := by
      intro n h
      obtain ⟨mem,start,fail⟩ := mem_filter.mp h
      by_cases multipleHit : ∃ i<w, q∣n-i
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,start,multipleHit⟩)
      · have bound := valuation_window prime n K w start (fun i hi d => multipleHit ⟨i,hi,d⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem,fail.trans_le bound⟩)
    have fcost : 2*C*F.card ≤ N := by
      dsimp only [F]
      exact same_filter_bound (small N hN)
    exact same_filter_bound (double_bound ((card_le_card cover).trans (card_union_le _ _)) cost fcost)
  · refine ⟨0,fun N _ => ?_⟩
    have empty : (range N).filter (fun n => w ≤ n ∧
        n.centralBinom.factorization p<(n.descFactorial w).factorization p)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n h
      have low := (mem_filter.mp h).2.2
      rw [Nat.factorization_eq_zero_of_not_prime (n.descFactorial w) prime] at low
      exact Nat.not_lt_zero _ low
    have z : C*((range N).filter (fun n => w ≤ n ∧
        n.centralBinom.factorization p<(n.descFactorial w).factorization p)).card ≤ N := by
      rw [empty]; simp
    exact same_filter_bound z

theorem finite_window_deficit (w : ℕ) (hw : 0<w) (b : ℕ) :
    Thin (fun n => w ≤ n ∧ ∃ p<b,
      n.centralBinom.factorization p<(n.descFactorial w).factorization p) := by
  induction b with
  | zero =>
    intro C
    exact ⟨0,by simp⟩
  | succ b ih =>
    apply thin_union (P:=fun n => w ≤ n ∧ ∃ p<b,
      n.centralBinom.factorization p<(n.descFactorial w).factorization p)
      (Q:=fun n => w ≤ n ∧ n.centralBinom.factorization b<(n.descFactorial w).factorization b)
      _ ih (fixed_window_deficit w b hw)
    rintro n ⟨wn,p,hp,fail⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with h | rfl
    · exact Or.inl ⟨wn,p,h,fail⟩
    · exact Or.inr ⟨wn,fail⟩

/-- A deficient prime which already divides the central binomial has density-zero cost
for a window of any fixed positive width, with no bound on the prime. -/
theorem repeated_window_deficit (w : ℕ) (hw : 0<w) :
    Thin (fun n => w ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p∣n.centralBinom ∧
      n.centralBinom.factorization p<(n.descFactorial w).factorization p) := by
  intro C
  let B := 2*C*w+w+1
  have bp : 0<B := Nat.succ_pos _
  have bw : w ≤ B := by dsimp [B]; omega
  have cap : 2*C*w ≤ B := by dsimp [B]; omega
  obtain ⟨L,small⟩ := finite_window_deficit w hw (B+1) (2*C)
  refine ⟨L,?_⟩
  intro N hn
  obtain ⟨E,card,hitSquare⟩ := square_cover N B w bp
  let F := (range N).filter (fun n => w ≤ n ∧ ∃ p<B+1,
    n.centralBinom.factorization p<(n.descFactorial w).factorization p)
  have large : 2*C*E.card ≤ N := calc
    _ ≤ (2*C)*(w*(N/B)) := Nat.mul_le_mul_left _ card
    _ = (2*C*w)*(N/B) := by ring
    _ ≤ B*(N/B) := Nat.mul_le_mul_right _ cap
    _ ≤ N := by simpa only [Nat.mul_comm B] using Nat.div_mul_le_self N B
  have cover : (range N).filter (fun n => w ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p∣n.centralBinom ∧
      n.centralBinom.factorization p<(n.descFactorial w).factorization p) ⊆ F∪E := by
    intro n h
    obtain ⟨inside,start,p,pr,sup,fail⟩ := mem_filter.mp h
    by_cases cut : p ≤ B
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,start,p,by omega,fail⟩)
    · have one := pr.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' sup
      have sq := (pr.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr start).ne').mpr
        (show 2 ≤ (n.descFactorial w).factorization p by omega)
      obtain ⟨i,hi,divides⟩ := square_offset pr w start (by omega) sq
      exact mem_union_right _ (hitSquare n (mem_range.mp inside) start i hi p (by omega) divides)
  have fcost : 2*C*F.card ≤ N := by
    dsimp only [F]
    exact same_filter_bound (small N hn)
  exact same_filter_bound (double_bound ((card_le_card cover).trans (card_union_le _ _)) fcost large)

end Paired396Valuation

namespace Paired396Valuation.Paired

def supplied (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → 17<p →
  (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p

def tested (N d n : ℕ) : Prop := ∀ p : ℕ, p.Prime → 17<p → N<p^d →
  p∣n.descFactorial 9 → p∣n.centralBinom

def weak (N d m : ℕ) : Prop := 9 ≤ m ∧ tested N d m ∧ tested N d (m+9)
def full (m : ℕ) : Prop := 9 ≤ m ∧ supplied m ∧ supplied (m+9)

private def missing (X d n : ℕ) : Prop := 9 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^d ≤ X ∧
  p∣n.descFactorial 9 ∧ ¬p∣n.centralBinom

private def repeated (n : ℕ) : Prop := 9 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p∣n.centralBinom ∧
  n.centralBinom.factorization p<(n.descFactorial 9).factorization p

private theorem classify {N X d n : ℕ} (hX : N ≤ X) (start : 9 ≤ n)
    (test : tested N d n) (failure : ¬supplied n) : missing X d n ∨ repeated n := by
  unfold supplied at failure
  push Not at failure
  obtain ⟨p,pr,cut,fail⟩ := failure
  by_cases present : p∣n.centralBinom
  · exact Or.inr ⟨start,p,pr,present,fail⟩
  · have positive : 0<(n.descFactorial 9).factorization p := by omega
    have divides := Nat.dvd_of_factorization_pos positive.ne'
    have level : p^d ≤ N := le_of_not_gt (fun high => present (test p pr cut high divides))
    exact Or.inl ⟨start,p,pr,level.trans hX,divides,present⟩

/-- Explicit loss for replacing both full valuation tests by single prime
divisibility above one fixed power cutoff. -/
theorem paired_cutoff (h d : ℕ) (depth : 4*h+58 ≤ d) :
    ∃ L : ℕ, ∀ N ≥ L, 2^h*((range N).filter (fun m => weak N d m ∧ ¬full m)).card ≤ N := by
  obtain ⟨J,rep⟩ := repeated_window_deficit 9 (by decide) (2^(h+3))
  refine ⟨max J 9,?_⟩
  intro N hN
  let X := N+9
  let A := (range X).filter (missing X d)
  let R := (range X).filter repeated
  let B := A ∪ R
  have dw : Nat.clog 2 (8+1)=4 := by decide
  have raw := Paired396Cofactors.central_window_exponential 8 (h+3) d X
    (by rw [dw]; omega)
  have ar : 2^(h+3)*A.card ≤ X := by dsimp only [A,missing]; exact same_filter_bound raw
  have rr : 2^(h+3)*R.card ≤ X := by
    dsimp only [R,repeated]
    exact same_filter_bound (rep X (by dsimp [X]; omega))
  have price : 2^(h+2)*B.card ≤ X := by
    apply double_bound (Finset.card_union_le _ _)
    · simpa only [show h+3=(h+2)+1 by omega,pow_succ'] using ar
    · simpa only [show h+3=(h+2)+1 by omega,pow_succ'] using rr
  let Left := (range N).filter (fun m => m∈B)
  let Right := (range N).filter (fun m => m+9∈B)
  let Gap := (range N).filter (fun m => weak N d m ∧ ¬full m)
  have lc : Left.card ≤ B.card := card_le_card (by intro m hm; exact (mem_filter.mp hm).2)
  have rc : Right.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun m => m+9)
    · intro m hm
      exact (mem_filter.mp hm).2
    · intro a _ b _ eq
      exact Nat.add_right_cancel eq
  have entry (m : ℕ) (lim : m<X) (start : 9 ≤ m) (test : tested N d m) (bad : ¬supplied m) : m∈B := by
    rcases classify (show N ≤ X by dsimp [X]; omega) start test bad with z | r
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lim,z⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr lim,r⟩)
  have cover : Gap⊆Left∪Right := by
    intro m hm
    obtain ⟨inside,⟨start,left,right⟩,no⟩ := mem_filter.mp hm
    have hmN := mem_range.mp inside
    by_cases first : supplied m
    · have second : ¬supplied (m+9) := fun ok => no ⟨start,first,ok⟩
      exact mem_union_right _ (mem_filter.mpr ⟨inside,entry _ (by dsimp [X]; omega) (by omega) right second⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,entry _ (by dsimp [X]; omega) start left first⟩)
  have total : Gap.card ≤ 2*B.card := ((card_le_card cover).trans
    (Finset.card_union_le _ _)).trans (by rw [two_mul]; exact Nat.add_le_add lc rc)
  have scale : 2*(2^h*Gap.card) ≤ 2*N := calc
    _ ≤ 2*(2^h*(2*B.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ total)
    _ = 2^(h+2)*B.card := by rw [pow_add]; ring
    _ ≤ X := price
    _ ≤ 2*N := by dsimp [X]; omega
  exact same_filter_bound (Nat.le_of_mul_le_mul_left scale (by decide : 0<2))
end Paired396Valuation.Paired

open Paired396Valuation

namespace Paired396Certificate

def H1 : Prop :=
  let Test : ℕ→ℕ→ℕ→Prop := fun N d n =>
    ∀ p : ℕ, p.Prime → 17<p → N<p^d → p∣n.descFactorial 9 → p∣n.centralBinom
  let W : ℕ→ℕ→ℕ→Prop := fun N d m => 9 ≤ m ∧ Test N d m ∧ Test N d (m+9)
  let F : ℕ→Prop := fun m => 9 ≤ m ∧ ∀ p : ℕ, p.Prime → 17<p →
    (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
    ((m+9).descFactorial 9).factorization p ≤ (m+9).centralBinom.factorization p
  ∀ h d : ℕ, 4*h+58 ≤ d → ∃ J : ℕ, ∀ N ≥ J,
    2^h*((range N).filter (fun m => W N d m ∧ ¬F m)).card ≤ N

theorem proved : H1 := by
  intro h d depth
  obtain ⟨J,price⟩ := Paired396Valuation.Paired.paired_cutoff h d depth
  refine ⟨J,?_⟩
  intro N hN
  let Test : ℕ→ℕ→ℕ→Prop := fun N d n =>
    ∀ p : ℕ, p.Prime → 17<p → N<p^d → p∣n.descFactorial 9 → p∣n.centralBinom
  let W : ℕ→ℕ→ℕ→Prop := fun N d m => 9 ≤ m ∧ Test N d m ∧ Test N d (m+9)
  let F : ℕ→Prop := fun m => 9 ≤ m ∧ ∀ p : ℕ, p.Prime → 17<p →
    (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
    ((m+9).descFactorial 9).factorization p ≤ (m+9).centralBinom.factorization p
  let Official := (range N).filter (fun m => W N d m ∧ ¬F m)
  let E := (range N).filter (fun m => Paired.weak N d m ∧ ¬Paired.full m)
  have cover : Official⊆E := by
    intro m hm
    obtain ⟨inside,weak,no⟩ := mem_filter.mp hm
    apply mem_filter.mpr
    refine ⟨inside,weak,?_⟩
    rintro ⟨start,a,b⟩
    exact no ⟨start,fun p hp cut => ⟨a p hp cut,b p hp cut⟩⟩
  have mass : 2^h*E.card ≤ N := by dsimp only [E]; exact same_filter_bound (price N hN)
  exact same_filter_bound ((Nat.mul_le_mul_left _ (card_le_card cover)).trans mass)

end Paired396Certificate

#print axioms Paired396Certificate.proved
