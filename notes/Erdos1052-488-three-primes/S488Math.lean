import S488Cert

/-! In an odd multiple of the binary exponent 488, two disjoint factor chains force at least two repeated odd primes. -/

namespace Supplier488
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)

/-- Every unitary perfect number in the residue class 488 modulo 976 has two distinct repeated odd primes. -/
theorem two_in_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 976 = 488) :
    ∃ p q : ℕ, p ∈ ([3,11,43,257,P,Q] : List ℕ) ∧ q ∈ ([3,11,43,257,P,Q] : List ℕ) ∧
      p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ∧ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ∧ p ≠ q := by
  classical
  let F := fun p => 1+p^(n.factorization p)
  have perfect : (∏ p ∈ n.primeFactors, F p)=2*n := prod_eq_two_mul hn
  have div2 : 2 ∣ n := by
    by_contra h
    have z := padicValNat.eq_zero_of_not_dvd h
    omega
  have inF {p : ℕ} (pr : p.Prime) (dv : p ∣ n) := Nat.mem_primeFactors.mpr ⟨pr,dv,hn.2.ne'⟩
  have give {p q : ℕ} (pq : q.Prime) (q2 : ¬q ∣ 2) (pm : p ∈ n.primeFactors) (d : q ∣ F p) : q ∣ n := by
    have h := d.trans (Finset.dvd_prod_of_mem F pm)
    rw [perfect] at h
    exact (pq.dvd_mul.mp h).resolve_left q2
  have simple {p : ℕ} (pr : p.Prime) (dv : p ∣ n) (sq : ¬p^2 ∣ n) : F p=1+p := by
    have lo := pr.factorization_pos_of_dvd hn.2.ne' dv
    have lt : ¬2 ≤ n.factorization p := fun h => sq ((pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
    simp only [F,show n.factorization p=1 by omega,pow_one]
  have base : 1+2^488 ∣ F 2 := by
    dsimp [F]
    rw [Nat.factorization_def n Nat.prime_two]
    exact one_add_pow_dvd_of_odd_mul (z:=2) (e0:=488) hm
  have z := give (p:=2) (q:=257) (by norm_num) (by decide) (inF Nat.prime_two div2)
    ((by decide +kernel : 257 ∣ 1+2^488).trans base)
  have first := give P_prime (by decide) (inF Nat.prime_two div2) ((by decide +kernel : P ∣ 1+2^488).trans base)
  have x (s : ¬257^2 ∣ n) : 43 ∣ n := give (by norm_num) (by decide) (inF (by norm_num) z)
    (by rw [simple (by norm_num) z s]; decide)
  have y (z' : ¬257^2 ∣ n) (s : ¬43^2 ∣ n) : 11 ∣ n := give (by norm_num) (by decide) (inF (by norm_num) (x z'))
    (by rw [simple (by norm_num) (x z') s]; decide)
  have second (s : ¬P^2 ∣ n) : Q ∣ n := give Q_prime (by decide) (inF P_prime first)
    (by rw [simple P_prime first s]; decide +kernel)
  have collide {r a b : ℕ} (cop : (r^2).Coprime 2) (neq : a ≠ b)
      (ap : a.Prime) (bp : b.Prime) (ad : a ∣ n) (bd : b ∣ n) (asq : ¬a^2 ∣ n) (bsq : ¬b^2 ∣ n)
      (ax : r ∣ 1+a) (bx : r ∣ 1+b) : r^2 ∣ n := by
    have sub : ({a,b}:Finset ℕ) ⊆ n.primeFactors := by
      intro t ht
      rcases Finset.mem_insert.mp ht with eq|mem
      · exact eq ▸ inF ap ad
      · exact Finset.mem_singleton.mp mem ▸ inF bp bd
    have h := Finset.prod_dvd_prod_of_subset ({a,b}:Finset ℕ) n.primeFactors F sub
    rw [Finset.prod_pair neq,simple ap ad asq,simple bp bd bsq,perfect] at h
    have square : r^2 ∣ (1+a)*(1+b) := by simpa only [pow_two] using mul_dvd_mul ax bx
    exact cop.dvd_of_dvd_mul_left (square.trans h)
  have small : 3^2 ∣ n ∨ 257^2 ∣ n ∨ 43^2 ∣ n ∨ 11^2 ∣ n := by
    by_contra! bad
    obtain ⟨h3,hz,h43,h11⟩ := bad
    exact h3 (collide (by decide) (by decide : (257:ℕ) ≠ 11) (by norm_num) (by norm_num)
      z (y hz h43) hz h11 (by decide) (by decide))
  have large : 3^2 ∣ n ∨ P^2 ∣ n ∨ Q^2 ∣ n := by
    by_contra! bad
    obtain ⟨h3,hP,hQ⟩ := bad
    exact h3 (collide (by decide) (by decide : P ≠ Q) P_prime Q_prime first (second hP) hP hQ (by decide) (by decide))
  have eleven : 11^2 ∣ n ∨ 257^2 ∣ n ∨ 43^2 ∣ n ∨ P^2 ∣ n ∨ Q^2 ∣ n := by
    by_contra! bad
    obtain ⟨h11,hz,h43,hP,hQ⟩ := bad
    exact h11 (collide (by decide) (by decide : (43:ℕ) ≠ Q) (by norm_num) Q_prime
      (x hz) (second hP) h43 hQ (by decide) (by decide))
  by_cases h3 : 3^2 ∣ n
  · rcases eleven with w|w|w|w|w
    · exact ⟨3,11,by decide,by decide,(by norm_num),by decide,h3,(by norm_num),by decide,w,by decide⟩
    · exact ⟨3,257,by decide,by decide,(by norm_num),by decide,h3,(by norm_num),by decide,w,by decide⟩
    · exact ⟨3,43,by decide,by decide,(by norm_num),by decide,h3,(by norm_num),by decide,w,by decide⟩
    · exact ⟨3,P,by decide,by decide,(by norm_num),by decide,h3,P_prime,by decide,w,by decide⟩
    · exact ⟨3,Q,by decide,by decide,(by norm_num),by decide,h3,Q_prime,by decide,w,by decide⟩
  · rcases small.resolve_left h3 with x|x|x
    all_goals rcases large.resolve_left h3 with y|y
    · exact ⟨257,P,by decide,by decide,(by norm_num),by decide,x,P_prime,by decide,y,by decide⟩
    · exact ⟨257,Q,by decide,by decide,(by norm_num),by decide,x,Q_prime,by decide,y,by decide⟩
    · exact ⟨43,P,by decide,by decide,(by norm_num),by decide,x,P_prime,by decide,y,by decide⟩
    · exact ⟨43,Q,by decide,by decide,(by norm_num),by decide,x,Q_prime,by decide,y,by decide⟩
    · exact ⟨11,P,by decide,by decide,(by norm_num),by decide,x,P_prime,by decide,y,by decide⟩
    · exact ⟨11,Q,by decide,by decide,(by norm_num),by decide,x,Q_prime,by decide,y,by decide⟩

/-- In particular at least two distinct odd primes occur with multiplicity at least two. -/
theorem two_repeated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 976 = 488) :
    ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ∧ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ∧ p ≠ q := by
  obtain ⟨p,q,_,_,data⟩ := two_in_support hn hm
  exact ⟨p,q,data⟩

end Supplier488
#print axioms Supplier488.two_repeated
