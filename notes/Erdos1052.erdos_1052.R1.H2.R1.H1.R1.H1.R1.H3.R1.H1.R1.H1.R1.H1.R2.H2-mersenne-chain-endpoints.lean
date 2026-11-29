import FormalConjectures.ErdosProblems.«1052»
import Mathlib

/-! Endpoints and minimal-multiplier runs in the simple-prime forest of Erdős 1052.
The Fermat bound for Cunningham chains was formalized by @futurum-dev in #44196.
The binary-seed obstruction and the larger-supplier argument for an arbitrary
fixed odd core appeared in @Denyven's #45259. Here the core is a square power
of 3, and a run from a Mersenne root meets its root square at the exponent index.
-/

open Finset
namespace OddUnitaryComponents

/- The Euler identity below is from @Salofe, open-math-agents #60352. -/
theorem upy_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upy_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upy_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upy_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upy_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upy_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upy_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upy_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upy_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upy_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_pf_prod n T hT
  · intro d hd
    exact upy_right_inv n hn d hd
  · intro T _
    rfl

theorem upy_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upy_sum_eq_prod n h.2, upy_sum_all n h.2, h.1]
  ring

end OddUnitaryComponents

namespace UnitaryPrimeChainRun

theorem value_at {u : ℕ → ℕ} {k : ℕ} (pos : 0 < u 0)
    (double : ∀ i < k, u (i+1) + 1 = 2 * u i) :
    ∀ j ≤ k, u j = 1 + 2^j * (u 0-1) := by
  intro j
  induction j with
  | zero => intro _; simp; omega
  | succ j ih =>
    intro hj
    have edge := double j (by omega)
    rw [ih (by omega)] at edge
    rw [pow_succ]
    nlinarith only [edge]

theorem composite_at_period {l j : ℕ} (pl : l.Prime) (pos : 0 < j)
    (per : 2^j ≡ 1 [MOD l]) : ¬ (1 + 2^j*(l-1)).Prime := by
  intro pp
  have eq : 1 + (l-1) = l := by have := pl.two_le; omega
  have h := (per.mul_right (l-1)).add_left 1
  rw [one_mul, eq] at h
  have dv := Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl l)))
  have same := (Nat.prime_dvd_prime_iff_eq pl pp).mp dv
  have two : 2 ≤ 2^j := calc
    2 = 2^1 := by decide
    _ ≤ 2^j := Nat.pow_le_pow_right (by decide) pos
  have nonzero : 0 < l-1 := by have := pl.two_le; omega
  have strict := Nat.mul_lt_mul_of_pos_right (show 1 < 2^j from two) nonzero
  rw [one_mul] at strict
  omega

theorem run_lt_fermat {u : ℕ → ℕ} {k : ℕ} (pr : ∀ j ≤ k, (u j).Prime) (odd : u 0 ≠ 2)
    (double : ∀ i < k, u (i+1) + 1 = 2 * u i) : k < u 0-1 := by
  by_contra! long
  have pl := pr 0 (by omega)
  have cop : Nat.Coprime 2 (u 0) := (Nat.coprime_primes Nat.prime_two pl).mpr (Ne.symm odd)
  have pp := pr (u 0-1) long
  rw [value_at pl.pos double _ long] at pp
  exact composite_at_period pl (by have := pl.two_le; omega)
    (Nat.ModEq.pow_card_sub_one_eq_one pl cop) pp

/-- If a root starts with a doubling edge, the root's shift is a pure power of two. -/
theorem mersenne_root {l q i j : ℕ} (above : 3 < l) (pq : q.Prime)
    (root : l+1=2^i*3^j) (double : q+1=2*l) : j=0 ∧ l+1=2^i := by
  by_cases zero : j=0
  · exact ⟨zero, by simpa [zero] using root⟩
  · have divides : 3 ∣ l+1 := root ▸ (dvd_mul_of_dvd_right (dvd_pow_self 3 zero) (2^i))
    have three : 3 ∣ q := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp three
    omega

end UnitaryPrimeChainRun

#print axioms UnitaryPrimeChainRun.run_lt_fermat
#print axioms UnitaryPrimeChainRun.mersenne_root


namespace UnitaryPrimeChainRun

/-- At the index equal to the Mersenne exponent the would-be term is the root squared. -/
theorem run_lt_mersenne_exponent {u : ℕ → ℕ} {k i j : ℕ} (pr : ∀ h ≤ k, (u h).Prime)
    (above : 3 < u 0) (root : u 0+1=2^i*3^j) (some : 0 < k)
    (double : ∀ h < k, u (h+1)+1=2*u h) : j=0 ∧ k < i := by
  obtain ⟨jzero,twopower⟩ := mersenne_root above (pr 1 some) root (double 0 some)
  refine ⟨jzero,?_⟩
  by_contra! large
  have pi := pr i large
  have pl := pr 0 (by omega)
  rw [value_at pl.pos double i large, ← twopower] at pi
  have equal : 1 + (u 0+1)*(u 0-1) = u 0 * u 0 := by
    have t : u 0-1+1=u 0 := by omega
    nlinarith only [congrArg (u 0 * ·) t, t]
  rw [equal] at pi
  exact (Nat.not_prime_mul (by omega : u 0 ≠ 1) (by omega : u 0 ≠ 1)) pi

theorem avoids_square_shift {p b : ℕ} (prime : p.Prime) (mod4 : p%4=3)
    (sq : IsSquare (b : ZMod p)) : ¬p ∣ b+1 := by
  let : Fact p.Prime := ⟨prime⟩
  intro dvd
  have z := (ZMod.natCast_eq_zero_iff (b+1) p).mpr dvd
  rw [Nat.cast_add, Nat.cast_one] at z
  have n : (b : ZMod p) = -1 := eq_neg_of_add_eq_zero_left z
  rw [n] at sq
  exact (ZMod.exists_sq_eq_neg_one_iff.mp sq) mod4

theorem avoids_both_seeds {p e : ℕ} (prime : p.Prime) (r : p%8=7) (even : Even e) (a : ℕ) :
    (¬p ∣ 2^a+1) ∧ (¬p ∣ 3^e+1) := by
  let : Fact p.Prime := ⟨prime⟩
  have mod4 : p%4=3 := by omega
  have s2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mpr (Or.inr r)
  constructor
  · apply avoids_square_shift prime mod4
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (s2.pow a)
  · apply avoids_square_shift prime mod4
    obtain ⟨m,hm⟩ := even
    exact ⟨(3 : ZMod p)^m, by simp only [hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]⟩

/-- Every prime factor congruent to seven modulo eight forces a strictly larger simple supplier. -/
theorem successor_of_seven_mod_eight {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=3)
    (even : Even (n.factorization 3)) (mem : p ∈ n.primeFactors) (r : p%8=7) :
    ∃ q ∈ (n.primeFactors.erase 2).erase 3, p < q ∧ p ∣ q+1 := by
  have pp := Nat.prime_of_mem_primeFactors mem
  have right : p ∣ 2*n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors mem) 2
  rw [← OddUnitaryComponents.upy_formula n hn] at right
  obtain ⟨q,hq,d⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp right
  have avoid := avoids_both_seeds pp r even (n.factorization 2)
  have n2 : q≠2 := by rintro rfl; exact avoid.1 (by simpa only [Nat.add_comm] using d)
  have n3 : q≠3 := by rintro rfl; exact avoid.2 (by simpa only [Nat.add_comm] using d)
  have qp := Nat.prime_of_mem_primeFactors hq
  have pos := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  have nv : n.factorization q=1 := by
    by_contra ne
    exact n3 ((only q).mp ⟨qp,n2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  rw [nv,pow_one,Nat.add_comm] at d
  have le := Nat.le_of_dvd (Nat.succ_pos q) d
  have diff : p≠q := by
    rintro rfl
    have one : p ∣ 1 := by simpa using Nat.dvd_sub d (dvd_refl p)
    exact pp.not_dvd_one one
  have qo := Nat.odd_iff.mp (qp.odd_of_ne_two n2)
  exact ⟨q,Finset.mem_erase.mpr ⟨n3, Finset.mem_erase.mpr ⟨n2,hq⟩⟩,by omega,d⟩

end UnitaryPrimeChainRun

#print axioms UnitaryPrimeChainRun.run_lt_mersenne_exponent
#print axioms UnitaryPrimeChainRun.successor_of_seven_mod_eight

