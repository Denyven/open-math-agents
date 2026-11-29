import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-! Exact weighted dyadic consequence of OpenAI's published quantitative theorem.
Model and the two logarithmic estimates are from openai/math at 3344da59991ed94f.
The comparison of extremal functions is from @PedroFilipeCruz, commit 70587edfb6f2ad9a.
The final weighted comparison with the summable inverse cubes is by @Denyven.
The external quantitative theorem is an explicit hypothesis on the event pin. -/

namespace OAI

namespace Erdos3

def HasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def APFree (A : Set ℕ) (k : ℕ) : Prop := ¬ HasAP A k

noncomputable def extremalNumber (k N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter fun S : Finset ℕ ↦ APFree (S : Set ℕ) k).sup
    Finset.card

end Erdos3

open scoped BigOperators

namespace Erdos3

noncomputable def reciprocalTerm (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then (n : ℝ)⁻¹ else 0

end Erdos3

namespace Erdos3

def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤
        C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

def QuantitativeDensityTheorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k

def ReciprocalProgressionTheorem : Prop :=
  ∀ A : Set ℕ, ¬ Summable (reciprocalTerm A) → ∀ k : ℕ, HasAP A k

end Erdos3

end OAI

namespace OAI.Erdos3
open Filter
open scoped Topology

theorem eventually_exp_loglog_rpow_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (B : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (-c * (Real.log (Real.log x)) ^ (1 + η)) ≤
        ((Real.log x) ^ B)⁻¹ := by
  have hloglog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hpow := (tendsto_rpow_atTop hη).comp hloglog
  filter_upwards [hpow.eventually (eventually_ge_atTop (B / c)),
    hloglog.eventually (eventually_gt_atTop 0), eventually_gt_atTop (1 : ℝ)] with
    x hlarge hz hx
  have hBc : B ≤ c * (Real.log (Real.log x)) ^ η := by
    exact (div_le_iff₀ hc).mp hlarge |>.trans_eq (mul_comm _ _)
  have hmul := mul_le_mul_of_nonneg_left hBc hz.le
  have hpower : (Real.log (Real.log x)) ^ (1 + η) =
      Real.log (Real.log x) * (Real.log (Real.log x)) ^ η := by
    rw [Real.rpow_add hz, Real.rpow_one]
  rw [Real.rpow_def_of_pos (Real.log_pos hx), ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [hpower]
  nlinarith

theorem QuantitativeDensityBound.eventually_logarithmic {k : ℕ}
    (h : QuantitativeDensityBound k) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ B := by
  obtain ⟨C, c, η, hC, hc, hη, hbound⟩ := h
  refine ⟨C, hC, ?_⟩
  have htail := tendsto_natCast_atTop_atTop.eventually
    (eventually_exp_loglog_rpow_le hc hη B)
  filter_upwards [htail, eventually_ge_atTop 3] with N hN hN3
  apply (hbound N hN3).trans
  simpa only [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hN (show 0 ≤ C * (N : ℝ) by positivity)

end OAI.Erdos3

namespace Erdos142Transfer
open OAI.Erdos3

/-- Only this direction is needed. Truncation also handles `k = 2` using `l = 3`. -/
theorem maxCard_le_extremalNumber {k l : ℕ} (hk : 1 < k) (hkl : k ≤ l) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N ≤ extremalNumber l N := by
  classical
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  unfold extremalNumber
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, ?_⟩
  rintro ⟨a, d, hd, ht⟩
  let e : ℕ ↪ ℕ := ⟨fun i ↦ a + i * d, fun _ _ he ↦
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)⟩
  let T := (Finset.range k).map e
  have hsub : (T : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    exact ht i ((Finset.mem_range.mp hi).trans_le hkl)
  have hcard : T.card = k := by simp only [T, Finset.card_map, Finset.card_range]
  have hprog : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T, e]
    rfl
  have hle := hfree _ hsub hprog
  exact hk.not_ge (by exact_mod_cast hle)

end Erdos142Transfer

namespace Erdos142MomentTransfer

open OAI.Erdos3 Filter Real

/-- A fourth-logarithm saving gives the positive dyadic moment in #69871, with weight j. -/
theorem weighted_of_quantitative (h : QuantitativeDensityTheorem) :
    ∀ k : ℕ, 4 ≤ k → ∃ ε : ℝ, 0 < ε ∧
      Summable (fun j : ℕ => (j : ℝ) ^ ε * ((Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) := by
  intro k hk
  refine ⟨1, zero_lt_one, ?_⟩
  obtain ⟨C, _, hC⟩ := (h k (by omega)).eventually_logarithmic 4
  have hpow : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hsum : Summable (fun j : ℕ => (C / (log 2) ^ 4) * ((j : ℝ) ^ 3)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (show 1 < 3 by decide)).mul_left _
  apply hsum.of_norm_bounded_eventually_nat
  filter_upwards [hpow.eventually hC, eventually_gt_atTop 0] with j hj hj0
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast hj0
  have ht : 0 < (2 : ℝ) ^ j := by positivity
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hfour (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := rpow_natCast x 4
  have hcard : (Erdos142.r k (2 ^ j) : ℝ) ≤ (extremalNumber k (2 ^ j) : ℝ) := by
    exact_mod_cast Erdos142Transfer.maxCard_le_extremalNumber (by omega : 1 < k) le_rfl (2 ^ j)
  have hval : (Erdos142.r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j / ((j : ℝ) * log 2) ^ 4 := by
    refine hcard.trans ?_
    simpa only [Nat.cast_pow, Nat.cast_ofNat, log_pow, hfour] using hj
  rw [Real.rpow_one, Real.norm_of_nonneg (by positivity)]
  calc
    (j : ℝ) * ((Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) ≤
        j * ((C * (2 : ℝ) ^ j / ((j : ℝ) * log 2) ^ 4) / (2 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hval ht.le) hjpos.le
    _ = (C / (log 2) ^ 4) * ((j : ℝ) ^ 3)⁻¹ := by
      field_simp [hjpos.ne', hl.ne', ht.ne']
      <;> ring

end Erdos142MomentTransfer

#print axioms Erdos142MomentTransfer.weighted_of_quantitative
