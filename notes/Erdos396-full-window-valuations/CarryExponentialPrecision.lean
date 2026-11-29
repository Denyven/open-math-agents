import CarryPolynomialBand

/-! Express the affine prime-band bound in the conventional scale p^d ≤ T. -/

open Finset
namespace Erdos396Cofactors

theorem power_loss_exponent (k h : ℕ) :
    2*bandPower k (2^h) ≤ 4*h+4*Nat.clog 2 (8*(k+1))+18 := by
  let L := Nat.clog 2 (8*(k+1))
  have ceil : 8*(k+1)≤2^L := Nat.le_pow_clog (by decide) _
  have product : 8*2^h*(k+1)≤2^(h+L) := calc
    _ = 2^h*(8*(k+1)) := by ring
    _ ≤ 2^h*2^L := Nat.mul_le_mul_left _ ceil
    _ = 2^(h+L) := (pow_add _ _ _).symm
  have loglow := Nat.clog_le_of_le_pow product
  change 2*(2*Nat.clog 2 (8*2^h*(k+1))+9) ≤ 4*h+4*L+18
  omega

/-- On every coprime affine progression, the fraction missed by some prime with p^d ≤ T
is at most 2^(-h) as soon as d ≥ 4h + 4 ceil(log₂(8(k+1))) + 18. -/
theorem exponential_prime_band {k h d M shift T : ℕ} {Q X : Finset ℕ}
    (depth : 4*h+4*Nat.clog 2 (8*(k+1))+18≤d)
    (data : ∀ p∈Q, p.Prime ∧ 2*k+2<p ∧ ¬p∣M ∧ p^d≤T)
    (sub : X⊆range T) (bad : ∀ t∈X, ∃ p∈Q, failsHigher M shift k p t) :
    (2^h)*X.card≤T := by
  classical
  by_cases nonempty : Q.Nonempty
  · let C := Q.max' nonempty
    have cap : C∈Q := Q.max'_mem nonempty
    obtain ⟨prime,large,_,floor⟩ := data C cap
    have square : 2*C≤C^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right C prime.two_le
    have fits : (2*C)^(bandPower k (2^h))≤T := calc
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

/-- For an eighteen-entry window the precision threshold is exactly 4h+50. -/
theorem eighteen_exponential {h d M shift T : ℕ} {Q X : Finset ℕ}
    (depth : 4*h+50≤d)
    (data : ∀ p∈Q, p.Prime ∧ 34<p ∧ ¬p∣M ∧ p^d≤T)
    (sub : X⊆range T) (bad : ∀ t∈X, ∃ p∈Q, failsHigher M shift 17 p t) :
    (2^h)*X.card≤T := by
  apply exponential_prime_band (d:=d) (by
    have value : Nat.clog 2 (8*(17+1))=8 := by decide
    rw [value]
    omega) _ sub bad
  intro p hp
  obtain ⟨prime,lo,cop,limit⟩ := data p hp
  have larger : 36<p := by
    by_contra! small
    have cases : p=35 ∨ p=36 := by omega
    rcases cases with rfl | rfl
    · exact (by decide : ¬ Nat.Prime 35) prime
    · exact (by decide : ¬ Nat.Prime 36) prime
  exact ⟨prime,larger,cop,limit⟩

end Erdos396Cofactors
#print axioms Erdos396Cofactors.exponential_prime_band
#print axioms Erdos396Cofactors.eighteen_exponential

