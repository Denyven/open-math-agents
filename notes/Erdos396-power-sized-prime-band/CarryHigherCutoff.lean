import CarryHigherRemove
import Mathlib.Data.Finset.Max

open Finset
namespace Erdos396Cofactors

def cutoffSet (k T : ℕ) : Finset ℕ :=
  (Icc 1 T).filter (fun C => bandPeriod k C ≤ T)

def carryCutoff (k T : ℕ) : ℕ :=
  if h : (cutoffSet k T).Nonempty then (cutoffSet k T).max' h else 0

/-- Once a fixed prime bound U and its period fit, the chosen cutoff reaches U and its
own period still fits in the prefix. In particular the cutoff tends to infinity. -/
theorem cutoff_bounds {k T U : ℕ} (pos : 1 ≤ U) (within : U ≤ T)
    (period : bandPeriod k U ≤ T) :
    U ≤ carryCutoff k T ∧ bandPeriod k (carryCutoff k T) ≤ T := by
  have mem : U ∈ cutoffSet k T := mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,within⟩,period⟩
  have ex : (cutoffSet k T).Nonempty := ⟨U,mem⟩
  rw [carryCutoff,dif_pos ex]
  exact ⟨Finset.le_max' _ _ mem,(mem_filter.mp ((cutoffSet k T).max'_mem ex)).2⟩

def squareAdmissible (k B M t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
    p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)

open scoped Classical in
noncomputable def smoothStarts (k B M T : ℕ) : Finset ℕ :=
  (range T).filter (squareAdmissible k B M)

open scoped Classical in
noncomputable def passingStarts (k B M T cut : ℕ) : Finset ℕ :=
  (range T).filter (fun t => squareAdmissible k B M t ∧ tailCarries k M cut t)

/-- Recover the full sub-square carry condition from the tail after removing at most
T/C starts. A positive-density supply and a tail ratio pay for this absolute loss. -/
theorem compare_tail {k B C M T c d : ℕ} (base : 2*k+2 ≤ B) (pos : 0 < C)
    (large : k+1 < M) (factors : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (period : bandPeriod k C ≤ T) (cut : 2*c*d ≤ C) (pd : 0 < d)
    (density : T ≤ d * (smoothStarts k B M T).card)
    (tail : (smoothStarts k B M T).card ≤ c * (passingStarts k B M T C).card) :
    (smoothStarts k B M T).card ≤ (2*c) * (passingStarts k B M T B).card := by
  classical
  let G := passingStarts k B M T C
  let F := passingStarts k B M T B
  let E := G \ F
  have sub : E ⊆ range T :=
    (Finset.sdiff_subset : E ⊆ G).trans (Finset.filter_subset _ _)
  have difference (t : ℕ) (ht : t ∈ E) : tailCarries k M C t ∧ ¬tailCarries k M B t := by
    obtain ⟨hg,hf⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨htT,sm,high⟩ := Finset.mem_filter.mp (show t ∈ G from hg)
    exact ⟨high,fun full => hf (Finset.mem_filter.mpr ⟨htT,sm,full⟩)⟩
  have error := restore_prime_band base pos large factors period sub difference
  have incl : G ⊆ F ∪ E := by
    intro t ht
    by_cases hf : t ∈ F
    · exact Finset.mem_union_left _ hf
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht,hf⟩)
  exact absorb_relative_error pd density tail
    ((Finset.card_le_card incl).trans (Finset.card_union_le _ _))
    ((Nat.mul_le_mul_right E.card cut).trans error)

end Erdos396Cofactors
#print axioms Erdos396Cofactors.compare_tail
