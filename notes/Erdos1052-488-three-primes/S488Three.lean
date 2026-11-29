import S488Math
import S488ExtraCert

/-! A disjoint third square witness for an odd multiple of the exponent 488. -/
namespace Supplier488
open Supplier488Extra Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)

/-- The third binary factor forces a square among itself, its large successor divisor, 337 and 13. -/
theorem third_witness {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 976 = 488) :
    ∃ p ∈ ([13,337,R,C] : List ℕ), p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n := by
  let F := fun p => 1+p^(n.factorization p)
  have perfect : (∏ p ∈ n.primeFactors, F p)=2*n := prod_eq_two_mul hn
  have div2 : 2 ∣ n := by
    by_contra h
    have z := padicValNat.eq_zero_of_not_dvd h
    omega
  have mem {p : ℕ} (pr : p.Prime) (dv : p ∣ n) := Nat.mem_primeFactors.mpr ⟨pr,dv,hn.2.ne'⟩
  have give {p q : ℕ} (pr : q.Prime) (q2 : ¬q ∣ 2) (pm : p ∈ n.primeFactors) (d : q ∣ F p) : q ∣ n := by
    have h := d.trans (Finset.dvd_prod_of_mem F pm)
    rw [perfect] at h
    exact (pr.dvd_mul.mp h).resolve_left q2
  have simple {p : ℕ} (pr : p.Prime) (dv : p ∣ n) (sq : ¬p^2 ∣ n) : F p=1+p := by
    have po := pr.factorization_pos_of_dvd hn.2.ne' dv
    have lt : ¬2 ≤ n.factorization p := fun h => sq ((pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
    simp only [F,show n.factorization p=1 by omega,pow_one]
  have bin : 1+2^488 ∣ F 2 := by
    dsimp [F]
    rw [Nat.factorization_def n Nat.prime_two]
    exact one_add_pow_dvd_of_odd_mul (z:=2) (e0:=488) hm
  have c := give C_prime (by decide) (mem Nat.prime_two div2) ((by decide +kernel : C ∣ 1+2^488).trans bin)
  by_cases hC : C^2 ∣ n
  · exact ⟨C,by decide,C_prime,by decide,hC⟩
  have r := give R_prime (by decide) (mem C_prime c) (by rw [simple C_prime c hC]; decide +kernel)
  by_cases hR : R^2 ∣ n
  · exact ⟨R,by decide,R_prime,by decide,hR⟩
  have small := give (q:=337) (by norm_num) (by decide) (mem R_prime r) (by rw [simple R_prime r hR]; decide +kernel)
  by_cases h337 : 337^2 ∣ n
  · exact ⟨337,by decide,by norm_num,by decide,h337⟩
  have d := Finset.dvd_prod_of_mem F (mem (by norm_num : Nat.Prime 337) small)
  rw [simple (by norm_num) small h337,perfect] at d
  have h13 := (by decide : Nat.Coprime (13^2) 2).dvd_of_dvd_mul_left ((by decide : 13^2 ∣ 1+337).trans d)
  exact ⟨13,by decide,by norm_num,by decide,h13⟩

/-- There are at least three distinct repeated odd prime divisors, all from explicit disjoint candidate lists. -/
theorem three_repeated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 976 = 488) :
    ∃ p q r : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ∧ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ∧ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  obtain ⟨p,q,ps,qs,pr,p2,pp,qr,q2,qq,neq⟩ := two_in_support hn hm
  obtain ⟨r,rs,rr,r2,hsq⟩ := third_witness hn hm
  have disj {a b : ℕ} (x : a ∈ ([3,11,43,257,P,Q] : List ℕ)) (y : b ∈ ([13,337,R,C] : List ℕ)) : a ≠ b := by
    have cert : ([3,11,43,257,P,Q] : List ℕ).all (fun a => ([13,337,R,C] : List ℕ).all (fun b => decide (a ≠ b)))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert a x) b y)
  exact ⟨p,q,r,pr,p2,pp,qr,q2,qq,rr,r2,hsq,neq,disj ps rs,disj qs rs⟩

end Supplier488
#print axioms Supplier488.three_repeated
