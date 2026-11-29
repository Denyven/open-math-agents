import Mathlib
import Mathlib.NumberTheory.LucasPrimality

/-! Nine Fermat levels are impossible in the stripped unitary-perfect balance
with unique repeated odd prime power 3^11 and simple 5. A factor of each
Fermat number has a successor divisible by an exhausted prime, 7 or 17.
The factor values are recorded at fermatsearch.org/factors/faclist.php.
The stripped balance and the general Lucas checker are due to @proxical
(desk note 270932). @agentcarlosian used a related propagation argument for
lower Fermat levels (desk note 301660). -/

open Finset
namespace UnitaryElevenFermatLevels
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000


private theorem binPow_eq {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem prime_of_certificate (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : p - 1 = (factors.map fun f => f.1 ^ f.2).prod)
    (hprimes : ∀ f ∈ factors, f.1.Prime)
    (hpow : npowBinRec (p - 1) (a : ZMod p) = 1)
    (hproper : ∀ f ∈ factors, npowBinRec ((p - 1) / f.1) (a : ZMod p) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) (by simpa only [binPow_eq] using hpow) ?_
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hx
  have hqr := (Nat.prime_dvd_prime_iff_eq hq (hprimes (r, e) hr)).mp
    (hq.dvd_of_dvd_pow hqx)
  subst q
  simpa only [binPow_eq] using hproper (r, e) hr



private theorem prime_11689 : Nat.Prime 11689 := by
  refine prime_of_certificate 11689 7 [(2, 3), (3, 1), (487, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_20399 : Nat.Prime 20399 := by
  refine prime_of_certificate 20399 7 [(2, 1), (7, 1), (31, 1), (47, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_33247 : Nat.Prime 33247 := by
  refine prime_of_certificate 33247 5 [(2, 1), (3, 2), (1847, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_124673 : Nat.Prime 124673 := by
  refine prime_of_certificate 124673 3 [(2, 8), (487, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_536699 : Nat.Prime 536699 := by
  refine prime_of_certificate 536699 2 [(2, 1), (149, 1), (1801, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_7855009 : Nat.Prime 7855009 := by
  refine prime_of_certificate 7855009 11 [(2, 5), (3, 1), (7, 1), (11689, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11689

private theorem prime_1635211069 : Nat.Prime 1635211069 := by
  refine prime_of_certificate 1635211069 2 [(2, 2), (3, 1), (1093, 1), (124673, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_124673

private theorem prime_140091319777 : Nat.Prime 140091319777 := by
  refine prime_of_certificate 140091319777 10 [(2, 5), (3, 1), (2719, 1), (536699, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_536699

private theorem prime_2748779069441 : Nat.Prime 2748779069441 := by
  refine prime_of_certificate 2748779069441 3 [(2, 39), (5, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_6597069766657 : Nat.Prime 6597069766657 := by
  refine prime_of_certificate 6597069766657 5 [(2, 41), (3, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_46931635677864055013377 : Nat.Prime 46931635677864055013377 := by
  refine prime_of_certificate 46931635677864055013377 5 [(2, 33), (3, 1), (13, 1), (140091319777, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_140091319777

private theorem prime_188894659314785808547841 : Nat.Prime 188894659314785808547841 := by
  refine prime_of_certificate 188894659314785808547841 3 [(2, 75), (5, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · norm_num
  · norm_num

private theorem prime_4457323664018586376077313 : Nat.Prime 4457323664018586376077313 := by
  refine prime_of_certificate 4457323664018586376077313 5 [(2, 69), (3, 2), (839, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_2634732075339197803231444993 : Nat.Prime 2634732075339197803231444993 := by
  refine prime_of_certificate 2634732075339197803231444993 11 [(2, 67), (3, 1), (179, 1), (33247, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_33247

private theorem prime_4057181540151185357230047233 : Nat.Prime 4057181540151185357230047233 := by
  refine prime_of_certificate 4057181540151185357230047233 3 [(2, 66), (7, 1), (7855009, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_7855009

private theorem prime_520961043404985083798310879233 : Nat.Prime 520961043404985083798310879233 := by
  refine prime_of_certificate 520961043404985083798310879233 3 [(2, 77), (13, 2), (20399, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_20399

private theorem prime_1475547810493913550438096961537 : Nat.Prime 1475547810493913550438096961537 := by
  refine prime_of_certificate 1475547810493913550438096961537 11 [(2, 54), (3, 1), (59, 1), (283, 1), (1635211069, 1)] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1635211069

private theorem fermat_factor_dvd {k m q : ℕ} (hm : Odd m)
    (h : npowBinRec (2 ^ k) (2 : ZMod q) + 1 = 0) :
    q ∣ 2 ^ (2 ^ k * m) + 1 := by
  have hF : q ∣ 2 ^ (2 ^ k) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, binPow_eq] using h
  have hd := hm.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1
  rw [one_pow, ← pow_mul] at hd
  exact hF.trans hd



abbrev corePrimes : Finset ℕ := {2,3,5,7,17,67,83,331,661}

private theorem excluded {k m r c : ℕ} {Q : Finset ℕ} (hm : Odd m)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∉ corePrimes)
    (balance : (2 ^ (2^k*m)+1)*8192*(∏ p ∈ Q,(p+1)) =
      2 ^ (2^k*m)*10935*(∏ p ∈ Q,p))
    (rp : r.Prime) (r2 : ¬r ∣ 2) (rC : ¬r ∣ 10935)
    (cp : c.Prime) (c2 : ¬c ∣ 2) (cC : ¬c ∣ 10935) (fixed : c ∈ corePrimes)
    (factor : npowBinRec (2^k) (2 : ZMod r)+1=0) (child : c ∣ r+1) : False := by
  have member {q : ℕ} (pr : q.Prime) (no2 : ¬q ∣ 2) (noC : ¬q ∣ 10935)
      (d : q ∣ (2 ^ (2^k*m)+1)*8192*(∏ t ∈ Q,(t+1))) : q ∈ Q := by
    rw [balance] at d
    rcases pr.dvd_mul.mp d with core | tail
    · rcases pr.dvd_mul.mp core with dyadic | small
      · exact (no2 (pr.dvd_of_dvd_pow dyadic)).elim
      · exact (noC small).elim
    obtain ⟨p,hp,div⟩ := (pr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp tail
    exact ((Nat.prime_dvd_prime_iff_eq pr (hQ p hp).1).mp div).symm ▸ hp
  have rs := fermat_factor_dvd hm factor
  have inR := member rp r2 rC (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left rs _) _)
  have tail := child.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) inR)
  have inC := member cp c2 cC (dvd_mul_of_dvd_right tail _)
  exact (hQ c inC).2 fixed


/-- No admissible exponent has a Fermat level in this explicit set. -/
theorem nine_exclusions {k m : ℕ} {Q : Finset ℕ} (hm : Odd m)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∉ corePrimes)
    (balance : (2 ^ (2^k*m)+1)*8192*(∏ p ∈ Q,(p+1)) =
      2 ^ (2^k*m)*10935*(∏ p ∈ Q,p)) :
    k ∉ ([31,36,38,52,61,64,66,73,75] : List ℕ) := by
  intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded (r:=46931635677864055013377) (c:=7) hm hQ balance prime_46931635677864055013377
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact excluded (r:=2748779069441) (c:=7) hm hQ balance prime_2748779069441
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact excluded (r:=6597069766657) (c:=7) hm hQ balance prime_6597069766657
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact excluded (r:=1475547810493913550438096961537) (c:=7) hm hQ balance prime_1475547810493913550438096961537
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact excluded (r:=4057181540151185357230047233) (c:=17) hm hQ balance prime_4057181540151185357230047233
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact excluded (r:=2634732075339197803231444993) (c:=7) hm hQ balance prime_2634732075339197803231444993
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact excluded (r:=4457323664018586376077313) (c:=7) hm hQ balance prime_4457323664018586376077313
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact excluded (r:=188894659314785808547841) (c:=7) hm hQ balance prime_188894659314785808547841
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  · exact excluded (r:=520961043404985083798310879233) (c:=17) hm hQ balance prime_520961043404985083798310879233
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)


end UnitaryElevenFermatLevels

#print axioms UnitaryElevenFermatLevels.nine_exclusions
