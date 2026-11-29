import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

/-! A sharper residue-model exponent from the dyadic central binomial coefficient. -/
open Finset
namespace CarrySieveModel

theorem sharp_prime_card {Q : Finset ℕ} {j : ℕ} (big : 2≤j)
    (data : ∀ p∈Q, p.Prime ∧ 2^j≤p ∧ p<2^(j+1)) : j*Q.card≤2*2^j := by
  let N := 2^j
  have four : 4≤N := Nat.pow_le_pow_right (by decide : 0<2) big
  have enters (p : ℕ) (hp : p∈Q) : N<p := by
    obtain ⟨pr,lo,_⟩ := data p hp
    refine lt_of_le_of_ne lo ?_
    intro equal
    have even : 2∣p := equal ▸ dvd_pow_self 2 (by omega : j≠0)
    rcases (Nat.dvd_prime pr).mp even with h | h <;> omega
  have divisor : (∏p∈Q,p)∣(N+N).choose N :=
    prod_primes_dvd _ (fun p hp => (data p hp).1.prime) (fun p hp =>
      (data p hp).1.dvd_choose_add (enters p hp) (enters p hp) (by
        have reach := (data p hp).2.2
        change p<2^(j+1) at reach
        rw [pow_succ] at reach
        dsimp [N]; omega))
  have cap := Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right _ _)) divisor
  have weight : (2^j)^Q.card≤∏p∈Q,p := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod' (fun p hp => (data p hp).2.1)
  have exp : 2^(j*Q.card)≤2^(2*2^j) := calc
    _ = (2^j)^Q.card := pow_mul ..
    _ ≤ 2^(N+N) := (weight.trans cap).trans (Nat.choose_le_two_pow _ _)
    _ = 2^(2*2^j) := by dsimp [N]; rw [two_mul (2^j)]
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp exp

private theorem sharp_lower_power {a j : ℕ} (pos : 0<j) (small : 4*a≤j) :
    ((j:ℚ)/(j+1))^(4*a) ≤ 1-2*(a:ℚ)/j := by
  have jp : 0<(j:ℚ) := by exact_mod_cast pos
  have cut : 4*(a:ℚ)≤j := by exact_mod_cast small
  have ap : 0≤(a:ℚ) := by positivity
  let r : ℚ := 1+1/j
  have rp : 0<r := by dsimp [r]; positivity
  have invnon : 0≤1/(j:ℚ) := by positivity
  have basic := one_add_mul_le_pow (a:=(1/(j:ℚ))) (by linarith : -2≤1/(j:ℚ)) (4*a)
  have raised : 1+4*(a:ℚ)/j≤r^(4*a) := by
    simpa [r,div_eq_mul_inv,mul_assoc] using basic
  have wh : 2*(a:ℚ)/j≤1 := (div_le_one jp).mpr (by linarith)
  have necessary : 1≤(1-2*(a:ℚ)/j)*(1+4*(a:ℚ)/j) := by
    have k := mul_nonneg ap (sub_nonneg.mpr cut)
    field_simp [jp.ne']
    nlinarith
  have combined := necessary.trans (mul_le_mul_of_nonneg_left raised (sub_nonneg.mpr wh))
  have invert : ((j:ℚ)/(j+1))=1/r := by
    dsimp [r]
    field_simp
  rw [invert,one_div_pow]
  exact (div_le_iff₀ (pow_pos rp _)).mpr combined

/-- Use the central binomial coefficient of 2^j to halve the block exponent. -/
theorem sharp_model_block {a j : ℕ} (positive : 0<a) (pos : 0<j) (small : 4*a≤j) {Q : Finset ℕ}
    (data : ∀ p∈Q, p.Prime ∧ 2^j≤p ∧ p<2^(j+1)) :
    ((j:ℚ)/(j+1))^(4*a) ≤ ∏ p∈Q,(1-(a:ℚ)/p) := by
  let b : ℚ := 2^j
  have bp : 0<b := by dsimp [b]; positivity
  have jp : 0<(j:ℚ) := by exact_mod_cast pos
  have ap : 0≤(a:ℚ) := by positivity
  have smaller : a≤2^j := (show a≤j by omega).trans j.lt_two_pow_self.le
  have scale : (a:ℚ)≤b := by dsimp [b]; exact_mod_cast smaller
  have ratio : (a:ℚ)/b≤1 := (div_le_one bp).mpr scale
  have card : (j:ℚ)*Q.card≤2*b := by
    dsimp [b]
    exact_mod_cast sharp_prime_card (by omega) data
  have dent : (Q.card:ℚ)*((a:ℚ)/b)≤2*a/j := by
    apply (le_div_iff₀ jp).mpr
    calc _ = ((a:ℚ)/b)*(j*Q.card) := by ring
         _ ≤ ((a:ℚ)/b)*(2*b) := mul_le_mul_of_nonneg_left card (div_nonneg ap bp.le)
         _ = 2*a := by field_simp
  have convex := one_add_mul_le_pow (a:=-((a:ℚ)/b)) (by linarith : -2 ≤ -((a:ℚ)/b)) Q.card
  have all : (1-(a:ℚ)/b)^Q.card ≤ ∏p∈Q,(1-(a:ℚ)/p) := by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr ratio)
    intro p hp
    have lower : b≤p := by dsimp [b]; exact_mod_cast (data p hp).2.1
    exact sub_le_sub_left (div_le_div_of_nonneg_left ap bp lower) 1
  calc ((j:ℚ)/(j+1))^(4*a) ≤ 1-2*(a:ℚ)/j := sharp_lower_power pos small
       _ ≤ 1-Q.card*((a:ℚ)/b) := sub_le_sub_left dent 1
       _ = 1+Q.card*(-((a:ℚ)/b)) := by ring
       _ ≤ (1+ -((a:ℚ)/b))^Q.card := convex
       _ = (1-(a:ℚ)/b)^Q.card := by rw [sub_eq_add_neg]
       _ ≤ _ := all


theorem sharp_model_blocks {a L : ℕ} (positive : 0<a) (pos : 0<L) (start : 4*a≤L)
    (m : ℕ) (Q : Finset ℕ)
    (data : ∀ p∈Q, p.Prime ∧ 2^L≤p ∧ p<2^(L+m)) :
    ((L:ℚ)/(L+m))^(4*a) ≤ ∏p∈Q,(1-(a:ℚ)/p) := by
  classical
  induction m generalizing Q with
  | zero =>
    have empty : Q=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨_,lo,hi⟩ := data p hp
      simp only [Nat.add_zero] at hi
      exact hi.not_ge lo)
    have nz : (L:ℚ)≠0 := by exact_mod_cast pos.ne'
    simp [empty,nz]
  | succ m ih =>
    let j := L+m
    let F := Q.filter (fun p => p<2^j)
    let G := Q.filter (fun p => ¬p<2^j)
    have hf := ih F (by
      intro p hp
      obtain ⟨mem,sm⟩ := mem_filter.mp hp
      exact ⟨(data p mem).1,(data p mem).2.1,sm⟩)
    have hg : ((j:ℚ)/(j+1))^(4*a) ≤ ∏p∈G,(1-(a:ℚ)/p) :=
      sharp_model_block positive (by dsimp [j]; omega) (by dsimp [j]; omega) (by
        intro p hp
        obtain ⟨mem,nlow⟩ := mem_filter.mp hp
        exact ⟨(data p mem).1,by omega,(data p mem).2.2⟩)
    have jp : 0<(j:ℚ) := by exact_mod_cast (show 0<j by dsimp [j]; omega)
    have lownon : 0≤((L:ℚ)/(L+m))^(4*a) := by positivity
    have first : 0≤∏p∈F,(1-(a:ℚ)/p) := lownon.trans hf
    have combine := mul_le_mul hf hg (by positivity) first
    have parts := Finset.prod_filter_mul_prod_filter_not Q (fun p => p<2^j) (fun p => 1-(a:ℚ)/p)
    change (∏p∈F,(1-(a:ℚ)/p))*(∏p∈G,(1-(a:ℚ)/p)) = _ at parts
    rw [parts] at combine
    have ratio : (L:ℚ)/(L+(m+1:ℕ)) = ((L:ℚ)/(L+m))*((j:ℚ)/(j+1)) := by
      have castj : (j:ℚ)=(L:ℚ)+m := by dsimp [j]; push_cast; rfl
      push_cast
      rw [←castj,show (L:ℚ)+(m+1)=(j:ℚ)+1 by rw [castj]; ring]
      field_simp
    rw [ratio,mul_pow]
    exact combine

theorem sharp_euler_interval {a L r : ℕ} (positive : 0<a) (pos : 0<L) (start : 4*a≤L) (rpos : 0<r)
    (Q : Finset ℕ) (data : ∀ p∈Q, p.Prime ∧ 2^L≤p ∧ p<2^(r*L)) :
    (1:ℚ)≤ (r:ℚ)^(4*a)*∏p∈Q,(1-(a:ℚ)/p) := by
  have len : L≤r*L := Nat.le_mul_of_pos_left L rpos
  have sum : L+(r*L-L)=r*L := by omega
  have h := sharp_model_blocks positive pos start (r*L-L) Q (by
    intro p hp
    rw [sum]
    exact data p hp)
  have lp : 0<(L:ℚ) := by exact_mod_cast pos
  have rp : 0<(r:ℚ) := by exact_mod_cast rpos
  have den : (L:ℚ)+(r*L-L:ℕ) = (r:ℚ)*L := by exact_mod_cast sum
  rw [den,show (L:ℚ)/(r*L)=1/r by field_simp,one_div_pow] at h
  have z := (div_le_iff₀ (pow_pos rp _)).mp h
  simpa only [mul_comm] using z


end CarrySieveModel
#print axioms CarrySieveModel.sharp_euler_interval
