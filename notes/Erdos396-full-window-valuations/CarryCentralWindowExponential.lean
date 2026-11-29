import CarryExponentialPrecision
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central

/-! An exponential bound for actual divisibility failures in arbitrary backwards windows.
The divisor-offset observation is due to @physbuzz. The use of a bounded offset to
count failures of the central binomial coefficient follows @sobrien032's PR #53419. -/

open Finset
open scoped Classical
namespace Erdos396Cofactors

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
    {j : ℕ} (pos : 1≤j) : 2*(n%p^j)<p^j := by
  let : Fact p.Prime := ⟨prime⟩
  by_contra! carries
  apply miss
  have reach := Nat.le_log_of_pow_le prime.one_lt (carries.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
  have count : padicValNat p n.centralBinom =
      ((Ico 1 (Nat.log p (2*n)+1)).filter (fun r => p^r≤2*(n%p^r))).card := by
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
  have last : n%p≤n%p^j := calc
    _ = (n%p^j)%p := (Nat.mod_mod_of_dvd n (dvd_pow_self p (by omega))).symm
    _ ≤ n%p^j := Nat.mod_le _ _
  rw [←Nat.mod_sub_of_le last]
  exact (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans_lt (central_miss_quiet prime miss (by omega))

/-- This concerns all primes, including those inside the backwards window. For window
length k+1, the loss is at most N/2^h for d ≥ 4(h+ceil(log₂(k+1)))+30. -/
theorem central_window_exponential (k h d N : ℕ)
    (depth : 4*(h+Nat.clog 2 (k+1))+30≤d) :
    2^h*((range N).filter (fun n => k+1≤n ∧ ∃ p : ℕ, p.Prime ∧ p^d≤N ∧
      p∣n.descFactorial (k+1) ∧ ¬p∣n.centralBinom)).card ≤ N := by
  classical
  let H := h+Nat.clog 2 (k+1)
  let Q := (range (N+1)).filter (fun p => p.Prime ∧ 2<p ∧ p^d≤N)
  let X := (range N).filter (fun m => ∃ p∈Q, failsHigher 1 0 0 p m)
  let A := (range N).filter (fun n => k+1≤n ∧ ∃ p : ℕ, p.Prime ∧ p^d≤N ∧
      p∣n.descFactorial (k+1) ∧ ¬p∣n.centralBinom)
  have shrink : 2^H*X.card≤N := by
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
    have ineq : i≤n := by omega
    have congr : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' ineq).mpr factor
    have low : n%p<k+1 := by
      change i%p=n%p at congr
      exact congr ▸ (Nat.mod_le i p).trans_lt hi
    have weight : p≤p^d := calc
      _ = p^1 := (pow_one _).symm
      _ ≤ p^d := Nat.pow_le_pow_right prime.pos (by omega)
    have pin : p∈Q := mem_filter.mpr ⟨mem_range.mpr (by omega),prime,pOdd,small⟩
    have xin : n-n%p∈X := mem_filter.mpr ⟨mem_range.mpr (by omega),p,pin,erase_units_quiet prime miss⟩
    exact mem_image.mpr ⟨(n%p,n-n%p), mem_product.mpr ⟨mem_range.mpr low,xin⟩,
      by change n%p+(n-n%p)=n; have := Nat.mod_le n p; omega⟩
  have mass : A.card≤(k+1)*X.card := by
    simpa only [card_product,card_range] using (Finset.card_le_card cover).trans card_image_le
  have price := Nat.le_pow_clog (by decide : 1<2) (k+1)
  change 2^h*A.card≤N
  calc
    _ ≤ 2^h*((k+1)*X.card) := Nat.mul_le_mul_left _ mass
    _ ≤ 2^h*(2^(Nat.clog 2 (k+1))*X.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ price)
    _ = 2^H*X.card := by rw [←mul_assoc,←pow_add]
    _ ≤ N := shrink

/-- Exactly the exceptional set of the ordinary eighteen-site small-prime theorem
in PR #53419 now has an exponentially decreasing bound in the cutoff exponent. -/
theorem eighteen_central_window (h d N : ℕ) (depth : 4*h+50≤d) :
    2^h*((range N).filter (fun n => 18≤n ∧ ∃ p : ℕ, p.Prime ∧ p^d≤N ∧
      p∣n.descFactorial 18 ∧ ¬p∣n.centralBinom)).card ≤ N := by
  apply central_window_exponential 17 h d N
  have level : Nat.clog 2 (17+1)=5 := by decide
  rw [level]; omega

end Erdos396Cofactors
#print axioms Erdos396Cofactors.central_window_exponential
#print axioms Erdos396Cofactors.eighteen_central_window

