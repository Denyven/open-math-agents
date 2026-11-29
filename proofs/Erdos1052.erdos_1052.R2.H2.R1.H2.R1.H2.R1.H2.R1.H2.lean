import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The exact higher Fermat-order case of #60136 has no admissible binary exponent.
The set of simple primes contains no prime 2 modulo 3. We apply Adam Carter’s
no-successor-at-3 case of the sparse-core inequality from #1834 to q ≥ 2100,
and classify all remaining Fermat divisors by Lucas’s congruence. The parent
already includes the Graham path lemmas through @Dugongue’s reduction. -/

namespace Odd60136

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052 (B_step one_add_le_B path_bound tail_bound mersenne_small two_mul_le)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩


theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]


theorem fiber_bound {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 2 * u := ⟨2 * u - 1, by omega⟩
  have htb := tail_bound Q.card Q a rfl (by omega)
    (fun q hq => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      have h2k : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
        simpa using this
      have : 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ h2k
      omega)
    (fun q hq q' hq' hlt => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      obtain ⟨k', hk', he'⟩ := hQ q' hq'
      have hkk : k < k' := by
        by_contra hcon
        have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
      have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 1) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      rw [pow_succ] at this
      linarith)
  refine htb.trans ?_
  have haq : (a : ℚ) + 1 = 2 * (u : ℚ) := by exact_mod_cast ha
  have huq : (3 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  have e : (a : ℚ) = 2 * (u : ℚ) - 1 := by linarith
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith


theorem smooth_bound : ∀ (N : Finset ℕ) (c : ℕ), (∀ z ∈ N, z.Prime ∧ c + N.card + 1 ≤ z) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - (c : ℚ))) ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - (c : ℚ) - (N.card : ℚ))) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro c _ U hU
    have hUe : U = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨h0, h1, hr⟩ := hU u hu
      exact absurd (hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    rw [hUe]
    simp
  | insert z N0 hzN0 ih =>
    intro c hN U hU
    have hcard : (insert z N0).card = N0.card + 1 := Finset.card_insert_of_notMem hzN0
    obtain ⟨hzp, hzge⟩ := hN z (Finset.mem_insert_self z N0)
    rw [hcard] at hzge
    have hN0 : ∀ z' ∈ N0, z'.Prime ∧ (c + 1) + N0.card + 1 ≤ z' := fun z' h' => by
      obtain ⟨h1, h2⟩ := hN z' (Finset.mem_insert_of_mem h')
      rw [hcard] at h2
      exact ⟨h1, by omega⟩
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, h1, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    have hvge : ∀ v : ℕ, v ≠ 0 → v ≠ 1 → (∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0) → c + 2 ≤ v :=
      fun v hv0 hv1 hvr => by
        have hmem := hvr _ (Nat.minFac_prime hv1) (Nat.minFac_dvd v)
        have h1 := (hN0 _ hmem).2
        have h2 := Nat.minFac_le (Nat.pos_of_ne_zero hv0)
        omega
    have hz1 : c + 1 ≤ z := by omega
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hVmem : ∀ v ∈ V, ∃ u0 ∈ U, u0 / z ^ u0.factorization z = v := fun v hv => by
      rw [hV] at hv
      exact Finset.mem_image.mp hv
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hfib : ∀ v ∈ V,
        ∏ u ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ((u : ℚ) / ((u : ℚ) - (c : ℚ))) ≤
        if v = 1 then (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1))
        else (v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1)) := by
      intro v hv
      obtain ⟨u0, hu0, hv0⟩ := hVmem v hv
      have hv0' : v ≠ 0 := hv0 ▸ (hφ u0 hu0).1
      have hvr : ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := hv0 ▸ (hφ u0 hu0).2
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∏ u ∈ U.filter (fun u => u / z ^ u.factorization z = v),
            ((u : ℚ) / ((u : ℚ) - (c : ℚ))) =
          ∏ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z),
            (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) := by
        rw [Finset.prod_image hinj]
        refine Finset.prod_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (v : ℚ) * (z : ℚ) ^ u.factorization z := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]; ring
        rw [e2]
      rw [hrew]
      by_cases hv1 : v = 1
      · rw [if_pos hv1]
        have h := geom_bound (v := v) hz1 _
          ((U.filter (fun u => u / z ^ u.factorization z = v)).image (fun u => u.factorization z))
          1 rfl (by rw [hv1, one_mul, pow_one]; omega)
          (fun j hj => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
            by_contra hlt
            have hj0 : u.factorization z = 0 := by omega
            have e1 := hmul u
            rw [(Finset.mem_filter.mp hu).2, hj0, pow_zero, one_mul, hv1] at e1
            exact (hU u (Finset.mem_filter.mp hu).1).2.1 e1.symm)
        rw [pow_one] at h
        rw [hv1, Nat.cast_one, one_mul] at h
        simpa [hv1] using h
      · rw [if_neg hv1]
        have h := geom_bound (v := v) hz1 _
          ((U.filter (fun u => u / z ^ u.factorization z = v)).image (fun u => u.factorization z))
          0 rfl (by rw [pow_zero, mul_one]; exact hvge v hv0' hv1 hvr) (fun j _ => Nat.zero_le j)
        rw [pow_zero, mul_one] at h
        exact h
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    have hcq : (0 : ℚ) ≤ c := Nat.cast_nonneg c
    have hsq : (0 : ℚ) ≤ (N0.card : ℚ) := Nat.cast_nonneg _
    have hzq : (c : ℚ) + (N0.card : ℚ) + 2 ≤ z := by
      exact_mod_cast (by omega : c + N0.card + 2 ≤ z)
    have hA1 : (1 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hV' : ∀ v ∈ V.erase 1,
        v ≠ 0 ∧ v ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
      obtain ⟨u0, hu0, rfl⟩ := hVmem v hmem
      exact ⟨(hφ u0 hu0).1, hne, (hφ u0 hu0).2⟩
    have hIH := ih (c + 1) hN0 _ hV'
    push_cast at hIH
    have hT0 : ∀ v : ℕ, v ∈ V.erase 1 → (0 : ℚ) ≤ (v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1)) :=
      fun v hv => by
        obtain ⟨h0, h1, hr⟩ := hV' v hv
        have hge : (c : ℚ) + 2 ≤ v := by exact_mod_cast hvge v h0 h1 hr
        exact div_nonneg (by linarith) (by linarith)
    have hstep1 : ∏ v ∈ V,
        (if v = 1 then (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1))
          else (v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) ≤
        (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1)) *
          ∏ v ∈ V.erase 1, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) := by
      by_cases h1 : 1 ∈ V
      · rw [← Finset.mul_prod_erase _ _ h1, if_pos rfl]
        refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.prod_congr rfl fun v hv => ?_))
          (by linarith)
        exact if_neg (Finset.ne_of_mem_erase hv)
      · rw [Finset.erase_eq_of_notMem h1]
        have e : ∏ v ∈ V,
            (if v = 1 then (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1))
              else (v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) =
            ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) :=
          Finset.prod_congr rfl fun v hv => if_neg (fun h : v = 1 => h1 (h ▸ hv))
        rw [e]
        have hnn : (0 : ℚ) ≤ ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) :=
          Finset.prod_nonneg fun v hv => hT0 v (by rw [Finset.erase_eq_of_notMem h1]; exact hv)
        calc ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1)))
            = 1 * ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) := (one_mul _).symm
          _ ≤ (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1)) *
              ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) :=
            mul_le_mul_of_nonneg_right hA1 hnn
    have hzA : (z : ℚ) / ((z : ℚ) - ((c : ℚ) + 1)) ≤
        (z : ℚ) / ((z : ℚ) - (c : ℚ) - ((N0.card : ℚ) + 1)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hIH' : ∏ v ∈ V.erase 1, ((v : ℚ) / ((v : ℚ) - ((c : ℚ) + 1))) ≤
        ∏ z' ∈ N0, ((z' : ℚ) / ((z' : ℚ) - (c : ℚ) - ((N0.card : ℚ) + 1))) := by
      refine hIH.trans (le_of_eq (Finset.prod_congr rfl fun z' _ => ?_))
      congr 1
      ring
    rw [Finset.prod_insert hzN0, hcard]
    push_cast
    refine (Finset.prod_le_prod (fun v _ => Finset.prod_nonneg fun u hu => ?_) hfib).trans
      (hstep1.trans (mul_le_mul hzA hIH' (Finset.prod_nonneg hT0) (by linarith [hA1.trans hzA])))
    obtain ⟨h0, h1, hr⟩ := hU u (Finset.mem_filter.mp hu).1
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have h2 := (hN _ hmem).2
    have h3 := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    have hge : (c : ℚ) + 1 ≤ u := by exact_mod_cast (by omega : c + 1 ≤ u)
    exact div_nonneg (by linarith) (by linarith)


theorem nleaf_bound {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ N.card + 3 ≤ z) (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have h3 : ∀ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2), 3 ≤ u ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    refine ⟨by omega, h0, hne1, fun r hr hrd => ?_⟩
    exact hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
  refine (Finset.prod_le_prod (g := fun u : ℕ => (u : ℚ) / ((u : ℚ) - 2))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_bound (h3 u hu').1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨_, hk, by rw [← hqu]; exact he⟩)
  · have h := smooth_bound N 2 (fun z hz => ⟨(hN z hz).1, by have := (hN z hz).2; omega⟩)
      (L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2)) (fun u hu' => (h3 u hu').2)
    push_cast at h
    exact h

theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity


theorem K_pos {K : ℕ} {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) : 0 < K := by
  rcases Nat.eq_zero_or_pos K with h | h
  · have := (hN 2 (hK 2 Nat.prime_two (h ▸ dvd_zero 2))).2.1
    omega
  · exact h

theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm


theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

theorem master {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 10 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : 1025 / 1024 * (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * (2101 / 2097) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_bound (fun z hz => ⟨(hN z hz).1, (hN z hz).2.2⟩) _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    refine ⟨?_, hne, hleaf q hqL⟩
    rcases hqP.1.eq_two_or_odd with h | h
    · exact absurd h hqP.2
    · omega
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3 : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hN z hz).2.2
      exact div_nonneg (by linarith) (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hΛ0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  -- the equation over ℚ
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 10 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1025 / 1024 * ((K' : ℚ) / K) :=
    mul_le_mul_of_nonneg_right hT hKr0
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
  have hD : (K' : ℚ) / K * (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) ≤
      2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) :=
    mul_le_mul_of_nonneg_right hKK.2 hM0
  have hfinal : (2 : ℚ) ≤
      1025 / 1024 * (2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ 1025 / 1024 * ((K' : ℚ) / K) *
          ((∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
            ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := hC
      _ = 1025 / 1024 * ((K' : ℚ) / K * (∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ 1025 / 1024 * (2101 / 2097 * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
  linarith


theorem case_top3 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (h3 : ∀ p ∈ P, ¬ 3 ∣ p + 1) : False := by
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 := by rw [hβ]; norm_num
  have b7 : β 7 = 4 / 3 := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 => by
    rw [hβ, if_neg e3]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    rw [bd p e3]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; exact absurd hd (h3 p hp)
    exact absurd (bd c e3) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

/-- Carter's case with no ordinary prime having successor divisible by 3.
For one repeated base, q at least 2100 is enough for his rational bound. -/
private theorem large_base {q e a : ℕ} {S : Finset ℕ} (qp : q.Prime) (large : 2100≤q)
    (ep : 0<e) (hp : ∀ p∈S, p.Prime ∧ p≠2)
    (no : ∀ p∈S, p%3≠2)
    (balance : (1+2^a)*(1+q^e)*∏ p∈S,(1+p) = 2^(a+1)*q^e*∏ p∈S,p) :
    a≤9 := by
  by_contra! big
  have qrat : (2100:ℚ)≤q := by exact_mod_cast large
  have qpos : 0<(q:ℚ) := by linarith
  have pq : (q:ℚ)≤(q^e:ℕ) := by exact_mod_cast (Nat.le_self_pow (by omega : e≠0) q)
  have ppos : (0:ℚ)<(q^e:ℕ) := by linarith
  have den : 0<(q:ℚ)-2-1 := by linarith
  have rat : ((1:ℚ)+(q^e:ℕ))/(q^e:ℕ) ≤ ((q:ℚ)+1)/q := by
    apply (div_le_div_iff₀ ppos qpos).2
    nlinarith
  have hlim : ((q:ℚ)+1)/((q:ℚ)-2-1) ≤ 2101/2097 := by
    apply (div_le_div_iff₀ den (by norm_num)).2
    linarith
  have hbound : ((1:ℚ)+(q^e:ℕ))/(q^e:ℕ) * ((q:ℚ)/((q:ℚ)-2-1)) ≤ 2101/2097 := calc
    _ ≤ (((q:ℚ)+1)/q) * ((q:ℚ)/((q:ℚ)-2-1)) :=
      mul_le_mul_of_nonneg_right rat (div_nonneg qpos.le den.le)
    _ = ((q:ℚ)+1)/((q:ℚ)-2-1) := by field_simp <;> ring
    _ ≤ _ := hlim
  have hN : ∀ z∈({q}:Finset ℕ), z.Prime ∧ 128≤z ∧ ({q}:Finset ℕ).card+3≤z := by
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact ⟨qp,by omega,by simp only [Finset.card_singleton]; omega⟩
  have hK : ∀ c : ℕ, c.Prime → c∣q^e → c∈({q}:Finset ℕ) := by
    intro c cp h
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp qp).mp (cp.dvd_of_dvd_pow h))
  have hKK : q^e≤1+q^e ∧
      ((1+q^e:ℕ):ℚ)/(q^e:ℕ) * ∏ z∈({q}:Finset ℕ), ((z:ℚ)/((z:ℚ)-2-(({q}:Finset ℕ).card:ℚ))) ≤ 2101/2097 := by
    refine ⟨by omega,?_⟩
    simpa only [Finset.prod_singleton,Finset.card_singleton,Nat.cast_one,Nat.cast_add] using hbound
  exact case_top3 hp hN hK hKK (by simpa only [Nat.add_comm 1] using balance) big
    (fun p ps h => no p ps (by omega))

private def classify (k b : ℕ) : Bool :=
  let q := b*2^(k+2)+1
  decide (k<3 ∨ k=4 ∨ q<257 ∨ 2100≤q ∨ q%3≠2 ∨ ¬q∣Nat.fermatNumber k ∨ q=257 ∨ q=641)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem table : (List.range 10).all (fun k => (List.range 66).all (classify k))=true := by
  decide +kernel

/-- Below the admissible singleton threshold, the Fermat divisor has just two possibilities. -/
private theorem small_bases {q k : ℕ} (qp : q.Prime) (lo : 257≤q) (hi : q<2100)
    (res : q%3=2) (k3 : 3≤k) (k4 : k≠4) (f : q∣Nat.fermatNumber k) : q=257 ∨ q=641 := by
  obtain ⟨b,hb⟩ := Nat.fermat_primeFactors_one_lt k q (by omega) qp f
  have bp : 1≤b := by
    by_contra! small
    have empty : b=0 := by omega
    simp [empty] at hb
    omega
  have lepow : 2^(k+2)≤q := by
    have adv := Nat.mul_le_mul_right (2^(k+2)) bp
    simp only [one_mul] at adv
    omega
  have kt : k<10 := by
    by_contra! more
    have h : (2:ℕ)^12≤2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h
    omega
  have size : (32:ℕ)≤2^(k+2) := by
    exact Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 5≤k+2)
  have bt : b<66 := by
    have h := Nat.mul_le_mul_left b size
    omega
  have d := List.all_eq_true.mp (List.all_eq_true.mp table k (List.mem_range.mpr kt)) b (List.mem_range.mpr bt)
  unfold classify at d
  have check := of_decide_eq_true d
  rw [←hb] at check
  rcases check with l|l|l|l|l|l|l
  · omega
  · exact (k4 l).elim
  · omega
  · omega
  · exact (l res).elim
  · exact (l f).elim
  · exact l

end Odd60136

/-- In fact no candidate a passes the conditions of the higher Fermat-order branch. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro q e k qp lo ep _odd res _res9 k3 k4 _ord fd source _cop _cop2 _square noSeed
  apply Set.Finite.subset (Set.finite_empty (α:=ℕ))
  intro a ha
  exfalso
  rcases ha with ⟨_age,_a8,_ak,qbin,_binSquare,_common,S,_card,_sub,hp,_three,no,_cap,_fromBinary,fromOdd,balance⟩
  have hps : ∀ p∈S, p.Prime ∧ p≠2 := fun p sp => ⟨(hp p sp).1,(hp p sp).2.1⟩
  by_cases huge : 2100≤q
  · have small := Odd60136.large_base qp huge (by omega) hps no balance
    have bound : 2^a≤2^9 := Nat.pow_le_pow_right (by decide) small
    have qle : q≤1+2^a := Nat.le_of_dvd (by positivity) qbin
    norm_num at bound
    omega
  rcases Odd60136.small_bases qp lo (by omega) res k3 k4 fd with rfl|rfl
  · have d43 : 43∣1+257^e := (by decide : 43∣1+257).trans source
    have h43 := fromOdd 43 (by decide) (by decide) (by decide) d43
    have supplied : 11∣(1+2^a)*(1+257^e)*∏ p∈S,(1+p) :=
      (((by decide : 11∣1+43).trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) h43))).mul_left _
    rw [balance] at supplied
    have receiver : 11∣∏ p∈S,p := ((by decide : Nat.Prime 11).dvd_mul.mp supplied).resolve_left (by
      intro d
      rcases (by decide : Nat.Prime 11).dvd_mul.mp d with h|h
      · exact (by decide : ¬11∣2) ((by decide : Nat.Prime 11).dvd_of_dvd_pow h)
      · exact (by decide : ¬11∣257) ((by decide : Nat.Prime 11).dvd_of_dvd_pow h))
    obtain ⟨p,sp,hp11⟩ := (Prime.dvd_finsetProd_iff (by decide : Nat.Prime 11).prime _).mp receiver
    have h11 : 11=p := (Nat.prime_dvd_prime_iff_eq (by decide) (hp p sp).1).mp hp11
    exact no 11 (by simpa only [h11] using sp) (by decide)
  · have d107 : 107∣1+641^e := (by decide : 107∣1+641).trans source
    exact (noSeed 107 (by decide) (by decide) (by decide) d107) (by decide)
