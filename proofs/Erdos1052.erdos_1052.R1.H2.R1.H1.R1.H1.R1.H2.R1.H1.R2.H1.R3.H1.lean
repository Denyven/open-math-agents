import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3

/-! Bound the product along each successor path, then charge the roots whose successors
are divisible by 3 against the eight available factors of 3. The exceptional path bounds
are rational inequalities on short lists of possible predecessors. -/

-- Credit: @Denyven. The first conjunct uses the stripped-kernel specialization
-- communicated by @ayutaz. The path product theorems are from @adammcarter.
-- uses note #224967
namespace UnitaryPrimePaths

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private def banned : Finset ℕ := {3,7,17,67,83,331,661}
private abbrev admissible (no19 : Bool) (p : ℕ) :=
  p.Prime ∧ p ≠ 2 ∧ p ∉ banned ∧ (no19 = true → p ≠ 19)
private def factor (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def basic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

-- Each row gives q, an upper bound for its path product in hundred-thousandths,
-- and the first multiplier k for which monotonicity of basic (2*q*k-1) suffices.
private abbrev Row := ℕ × ℕ × ℕ
private def rows (no19 : Bool) : List Row :=
  [(if no19 then (5, 125160, 5) else (5, 131679, 3)), (11, 112128, 4), (19, 109732, 2), (23, 105427, 5),
   (29, 104300, 5), (31, 105171, 2), (37, 104245, 2), (43, 102784, 6),
   (47, 102614, 5), (53, 102656, 3), (61, 101884, 7), (71, 101853, 4),
   (73, 101501, 11), (127, 100946, 6), (137, 101034, 3), (173, 100823, 3),
   (191, 100572, 11), (211, 100754, 2), (257, 100448, 7), (281, 100476, 3),
   (283, 100438, 5), (421, 100278, 6), (487, 100240, 6), (547, 100301, 2),
   (691, 100243, 2), (761, 100157, 6), (1021, 100123, 4), (1093, 100117, 4),
   (1123, 100119, 3), (1381, 100098, 3), (1459, 100129, 2), (1697, 100084, 3),
   (2917, 100060, 2), (3083, 100058, 2)]

private def findRow (no19 : Bool) (p : ℕ) := (rows no19).find? (fun r => r.1 == p)
private def weight (no19 : Bool) (p : ℕ) : ℚ :=
  match findRow no19 p with
  | some r => (r.2.1 : ℚ) / 100000
  | none => basic p

private abbrev valid (f : Bool) (r : Row) : Prop :=
  2 ≤ 2*r.1*r.2.2-1 ∧ factor r.1 ≤ weight f r.1 ∧ weight f r.1 ≤ basic r.1 ∧
  factor r.1 * basic (2*r.1*r.2.2-1) ≤ weight f r.1 ∧
  ∀ i : Fin r.2.2, let p := 2*r.1*(i:ℕ)-1
    admissible f p → factor r.1 * weight f p ≤ weight f r.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem rows_valid (f : Bool) (r : Row) (hr : r ∈ rows f) : valid f r := by
  have h : ∀ b : Bool, ∀ x ∈ rows b, valid b x := by decide +kernel
  exact h f r hr

private theorem weight_bounds (f : Bool) {q : ℕ} (hq : 2 ≤ q) :
    factor q ≤ weight f q ∧ weight f q ≤ basic q := by
  cases h : findRow f q with
  | none => simp only [weight, h]; exact ⟨one_add_le_B hq, le_rfl⟩
  | some r =>
    have hr := rows_valid f r (List.mem_of_find?_eq_some h)
    have e : r.1 = q := beq_iff_eq.mp (List.find?_some (p := fun row : Row => row.1 == q) h)
    rw [← e]
    exact ⟨hr.2.1, hr.2.2.1⟩

private theorem weight_step (f : Bool) {p q : ℕ} (hp : admissible f p)
    (hq : admissible f q) (hd : q ∣ p+1) (hne : weight f q ≠ basic q) :
    factor q * weight f p ≤ weight f q := by
  cases h : findRow f q with
  | none => exact False.elim (hne (by simp [weight, h]))
  | some r =>
    have e : r.1 = q := beq_iff_eq.mp (List.find?_some (p := fun row : Row => row.1 == q) h)
    have hr := rows_valid f r (List.mem_of_find?_eq_some h)
    have ht : 2 ∣ p+1 := by have := (hp.1.eq_two_or_odd).resolve_left hp.2.1; omega
    have hc : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq.1).mpr hq.2.1.symm
    obtain ⟨k, hk⟩ := hc.mul_dvd_of_dvd_of_dvd ht hd
    by_cases hs : k < r.2.2
    · have hh := hr.2.2.2.2 ⟨k, hs⟩
      have he : 2*r.1*k-1 = p := by rw [e]; omega
      have hv := hh (by simpa only [Fin.val_mk, he] using hp)
      change factor r.1 * weight f (2*r.1*k-1) ≤ weight f r.1 at hv
      rwa [he, e] at hv
    · have hk' := Nat.mul_le_mul_left (2*q) (Nat.le_of_not_gt hs)
      have hl : 2*r.1*r.2.2-1 ≤ p := by rw [e]; omega
      have hup := (weight_bounds f hp.1.two_le).2.trans (B_anti hr.1 hl)
      have hw : 0 ≤ factor q := by unfold factor; positivity
      exact (mul_le_mul_of_nonneg_left hup hw).trans (e ▸ hr.2.2.2.1)

private def small : Finset ℕ := {5,11,23,47,53,71,107,191}
private def price : ℚ := 126/125
private def charge (p : ℕ) : ℕ := if p = 53 ∨ p = 107 then 3 else if p = 71 then 2 else 1
private def allowedWeight (f : Bool) (D : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∈ D ∨ p ∈ banned then 1 else weight f p
private def extra (f : Bool) (D : Finset ℕ) (p : ℕ) : ℚ :=
  max 1 (allowedWeight f D p / price ^ charge p)

private lemma price_one : 1 ≤ price := by norm_num [price]
private lemma price_pos : 0 < price := by norm_num [price]
private lemma extra_one (f : Bool) (D : Finset ℕ) (p : ℕ) : 1 ≤ extra f D p := le_max_left _ _
private lemma weight_one (f : Bool) {p : ℕ} (h : 2 ≤ p) : 1 ≤ weight f p :=
  (show 1 ≤ factor p from le_add_of_nonneg_right (by positivity : 0 ≤ 1/(p:ℚ))).trans
    (weight_bounds f h).1
private lemma allowed_one (f : Bool) (D : Finset ℕ) {p : ℕ} (h : 2 ≤ p) :
    1 ≤ allowedWeight f D p := by unfold allowedWeight; split <;> first | rfl | exact weight_one f h

private lemma charge_le {p : ℕ} (h : 3 ∣ p+1) : charge p ≤ (p+1).factorization 3 := by
  apply (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp
  by_cases h₁ : p = 53 ∨ p = 107
  · rcases h₁ with rfl | rfl <;> decide
  by_cases h₂ : p = 71
  · subst p; decide
  simpa [charge, h₁, h₂] using h

-- Below 251 an odd prime root divisible after increment by 3 is in the displayed list.
-- Every other candidate has an explicit further prime divisor at most 41.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
private theorem small_roots : ∀ q : Fin 251, admissible false q.val → 3 ∣ q.val+1 →
    q.val ∈ small ∨ ∃ c : Fin 42, c.val.Prime ∧ c.val ≠ 2 ∧ c.val ≠ 3 ∧ c.val ∣ q.val+1 := by
  decide +kernel

private theorem charged_product (f : Bool) (D R C : Finset ℕ) (hC : C ⊆ R)
    (hR : ∀ p ∈ R, admissible f p) (hd : ∀ p ∈ R, p ∉ D)
    (hthree : ∀ q ∈ C, 3 ∣ q+1)
    (hsmooth : ∀ q ∈ C, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3} : Finset ℕ))
    (hbudget : (∑ p ∈ R, (p+1).factorization 3) ≤ 8) :
    ∏ q ∈ C, weight f q ≤ price^8 * ∏ q ∈ small, extra f D q := by
  have hc : (∑ q ∈ C, charge q) ≤ 8 := (Finset.sum_le_sum (fun q hq => charge_le (hthree q hq))).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hC (fun _ _ _ => Nat.zero_le _)).trans hbudget)
  have hb : ∀ q ∈ C, weight f q ≤ price ^ charge q * (if q ∈ small then extra f D q else 1) := by
    intro q hq
    have hqR := hR q (hC hq)
    by_cases hsmall : q ∈ small
    · rw [if_pos hsmall]
      have hpos := pow_pos price_pos (charge q)
      have h := le_max_right (1:ℚ) (allowedWeight f D q / price ^ charge q)
      change allowedWeight f D q / price ^ charge q ≤ extra f D q at h
      have he : allowedWeight f D q = weight f q := if_neg (not_or_intro (hd q (hC hq)) hqR.2.2.1)
      rw [he] at h
      simpa only [mul_comm] using (div_le_iff₀ hpos).mp h
    · rw [if_neg hsmall, mul_one]
      have hlarge : 251 ≤ q := by
        by_contra! hlt
        have hq0 : admissible false q := ⟨hqR.1, hqR.2.1, hqR.2.2.1, by simp⟩
        rcases small_roots ⟨q,hlt⟩ hq0 (hthree q hq) with hm | ⟨c,hp,h2,h3,hc⟩
        · exact hsmall hm
        · exact h3 (Finset.mem_singleton.mp (hsmooth q hq c hp h2 hc))
      have hbasic : basic q ≤ price := (B_anti (a:=251) (by decide) hlarge).trans (by norm_num [price])
      have hcharge : 1 ≤ charge q := by unfold charge; split <;> (first | decide | split <;> decide)
      exact ((weight_bounds f hqR.1.two_le).2.trans hbasic).trans (by simpa using pow_le_pow_right₀ price_one hcharge)
  have hprod := Finset.prod_le_prod (s:=C) (f:=weight f)
    (fun q hq => (zero_le_one.trans (weight_one f (hR q (hC hq)).1.two_le))) hb
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_ite_mem] at hprod
  apply hprod.trans
  apply mul_le_mul (pow_le_pow_right₀ price_one hc)
    (Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun q _ => zero_le_one.trans (extra_one f D q)) (fun q _ _ => extra_one f D q))
  · exact Finset.prod_nonneg (fun q _ => zero_le_one.trans (extra_one f D q))
  · exact (pow_pos price_pos _).le

private def amplitude (a : ℕ) : ℚ := (1 + 1 / (2:ℚ)^a) * ((2:ℚ)^13 / (3:ℚ)^8)
private def envelope (f : Bool) (D : Finset ℕ) : ℚ :=
  (price^8 * ∏ q ∈ small, extra f D q) *
  ((allowedWeight f D 3 * allowedWeight f D 7 * allowedWeight f D 31 * allowedWeight f D 127) *
    (2048/2047))

private theorem impossible {a : ℕ} {R : Finset ℕ} (ha : 12 ≤ a)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ banned)
    (balance : (2^a+1)*2^13*(∏ p ∈ R,(p+1)) = 2^(a+1)*3^8*(∏ p ∈ R,p))
    (budget : (∑ p ∈ R,(p+1).factorization 3) ≤ 8)
    (f : Bool) (D : Finset ℕ) (h19 : f = true → 19 ∈ D) (missing : ∀ p ∈ D, p ∉ R)
    (hlt : amplitude 12 * envelope f D < 2) : False := by
  have hd (p : ℕ) (hp : p ∈ R) : p ∉ D := fun h => missing p h hp
  have haR (p : ℕ) (hp : p ∈ R) : admissible f p :=
    ⟨(hR p hp).1, (hR p hp).2.1, (hR p hp).2.2, fun hf he => hd p hp (he ▸ h19 hf)⟩
  have hpr (p : ℕ) (hp : p ∈ R) := And.intro (hR p hp).1 (hR p hp).2.1
  have hK (c : ℕ) (hc : c.Prime) (h : c ∣ 3^8) : c ∈ ({3} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨L, hL, hsmooth, hmain⟩ := master_gen hpr hK (by decide) balance (weight f)
    (fun p hp => weight_bounds f (hpr p hp).1.two_le)
    (fun p hp c hc hdiv _ hne => weight_step f (haR p hp) (haR c hc) hdiv hne)
  let C := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hC : C ⊆ L := Finset.filter_subset _ _
  have hM : M ⊆ L := Finset.filter_subset _ _
  have hcharged := charged_product f D R C (hC.trans hL) haR hd
    (fun _ h => (Finset.mem_filter.mp h).2) (fun q hq => hsmooth q (hC hq)) budget
  have hpow (q : ℕ) (hq : q ∈ M) : ∃ k, q+1 = 2^k := by
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hcd
    have he := Finset.mem_singleton.mp (hsmooth q (hM hq) c hcp hc2 hcd)
    exact (Finset.mem_filter.mp hq).2 (he ▸ hcd)
  have heq (q : ℕ) (hq : q ∈ M) : allowedWeight f D q = weight f q :=
    if_neg (not_or_intro (hd q (hL (hM hq))) (hR q (hL (hM hq))).2.2)
  have hm := mersenne_bound (allowedWeight f D) M (fun q hq => (hpr q (hL (hM hq))).1) hpow
    (fun q hq => by
      rw [heq q hq]
      have h := (hpr q (hL (hM hq))).1.two_le
      exact ⟨lt_of_lt_of_le zero_lt_one (weight_one f h), (weight_bounds f h).2⟩)
    ⟨allowed_one f D (by decide), allowed_one f D (by decide), allowed_one f D (by decide),
      allowed_one f D (by decide)⟩
  rw [Finset.prod_congr rfl heq] at hm
  have hwM : 0 ≤ ∏ q ∈ M, weight f q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (weight_one f (hpr q (hL (hM hq))).1.two_le)
  have hcap : 0 ≤ price^8 * ∏ q ∈ small, extra f D q :=
    mul_nonneg (pow_pos price_pos _).le (Finset.prod_nonneg (fun q _ => zero_le_one.trans (extra_one f D q)))
  have hupper : ∏ q ∈ L, weight f q ≤ envelope f D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1)]
    exact mul_le_mul hcharged hm hwM hcap
  have ha' : amplitude a ≤ amplitude 12 := by
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    simpa only [add_comm] using add_le_add_left (one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)) 1
  have hpre : 0 ≤ amplitude 12 := by norm_num [amplitude]
  have hprod0 : 0 ≤ ∏ q ∈ L, weight f q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (weight_one f (hpr q (hL hq)).1.two_le)
  change 2 ≤ amplitude a * ∏ q ∈ L, weight f q at hmain
  exact (not_lt_of_ge (hmain.trans (mul_le_mul ha' hupper hprod0 hpre))) hlt

end UnitaryPrimePaths

open UnitaryPrimePaths in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H1 := by
  intro a R ha hR hbal hbud
  have go := impossible ha hR hbal hbud
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ElevenLeaves.five_after_strip (by omega) _ hbal
    intro p hp
    have h := hR p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · by_contra h
    exact go false {11} (by decide) (by simpa using h) (by decide +kernel)
  · by_contra! h
    exact go true {19,23} (by decide) (by simpa using h) (by decide +kernel)
  · by_contra! h
    exact go true {19,31} (by decide) (by simpa using h) (by decide +kernel)
  · by_contra! h
    exact go false {23,31} (by decide) (by simpa using h) (by decide +kernel)
