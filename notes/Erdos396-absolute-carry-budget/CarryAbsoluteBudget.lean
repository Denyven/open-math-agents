import CarryUnrestrictedMoments

/-! An absolute moment threshold sufficient for the strict exceptional-set budget at #47386 H2. -/

open Finset
open scoped Classical
namespace CarryTail

/-- The finite correlation sum has a completely explicit error budget. Passing it yields the
strict exceptional-set cardinality in the registered Erdős 396 step. -/
theorem exceptional_set_of_moments {k B M T V : ℕ} (vpos : 0<V) (base : 2*k+2≤B)
    (hm : k+1<M) (factors : ∀ p : ℕ, p.Prime → p∣M → p≤B)
    (large : let K := Erdos396Cofactors.bandPower k V
      max (M*2^K) ((2*(M*2^K))^K)≤T)
    (moments :
      let K := Erdos396Cofactors.bandPower k V
      let C := Nat.findGreatest (fun x : ℕ => (2*x)^K≤T) T
      (((k+1)*(T/B+Nat.sqrt (M*T)+1)+T/V : ℕ):ℤ) <
      ∑ j∈range ((k+1)*K+1), (-1:ℤ)^j *
        ∑ t∈range T, ((fullBad k C (M*(t+1)-1)).card.choose j : ℤ)) :
    ∃ E : Finset ℕ, E⊆range T ∧ E.card+(k+1)*(T/B+Nat.sqrt (M*T)+1)<T ∧
      ∀ t<T, t∉E → fullPass k B (M*(t+1)-1) := by
  classical
  let K := Erdos396Cofactors.bandPower k V
  let C := Nat.findGreatest (fun x : ℕ => (2*x)^K≤T) T
  let penalty := (k+1)*(T/B+Nat.sqrt (M*T)+1)
  let G := (range T).filter (fun t => fullPass k C (M*(t+1)-1))
  let F := (range T).filter (fun t => fullPass k B (M*(t+1)-1))
  let X := G \ F
  have hK : 0<K := by dsimp [K,Erdos396Cofactors.bandPower]; omega
  have close : max (M*2^K) ((2*(M*2^K))^K)≤T := large
  have bound := (le_max_left _ _).trans close
  have power := (le_max_right _ _).trans close
  have capC : M*2^K≤C := Nat.le_findGreatest (P:=fun x : ℕ => (2*x)^K≤T) bound power
  have posC : 0<C := (Nat.mul_pos (show 0<M by omega) (pow_pos (by decide) _)).trans_le capC
  have fits : (2*C)^K≤T :=
    Nat.findGreatest_spec (P:=fun x : ℕ => (2*x)^K≤T) bound power
  have count := full_moments (k:=k) (K:=K) (M:=M) (T:=T) hK hm close
  have budgetInt : ((penalty+T/V : ℕ):ℤ) < (G.card:ℤ) := by
    change ((penalty+T/V : ℕ):ℤ) < (((range T).filter (fun t => fullPass k C (M*(t+1)-1))).card:ℤ)
    exact lt_of_lt_of_eq moments count.symm
  have budget : penalty+T/V<G.card := by exact_mod_cast budgetInt
  have gsub : G⊆range T := Finset.filter_subset _ _
  have fsub : F⊆range T := Finset.filter_subset _ _
  have xsub : X⊆range T := (Finset.sdiff_subset : X⊆G).trans gsub
  have diff (t : ℕ) (ht : t∈X) : fullPass k C (M*(t+1)-1) ∧ ¬fullPass k B (M*(t+1)-1) := by
    obtain ⟨hg,hf⟩ := mem_sdiff.mp ht
    obtain ⟨inside,pass⟩ := mem_filter.mp (show t∈G from hg)
    exact ⟨pass,fun h => hf (mem_filter.mpr ⟨inside,h⟩)⟩
  have loss := full_restore base posC hm factors fits xsub diff
  have small : X.card≤T/V := (Nat.le_div_iff_mul_le vpos).mpr (by simpa only [Nat.mul_comm V] using loss)
  have cover : G⊆F∪X := by
    intro t ht
    by_cases included : t∈F
    · exact mem_union_left _ included
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,included⟩)
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have family := Finset.card_le_card fsub
  rw [card_range] at family
  refine ⟨range T \ F,Finset.sdiff_subset,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset fsub,card_range]
    change T-F.card+penalty<T
    omega
  · intro t ltT outside
    have inside : t∈F := by
      by_contra miss
      exact outside (mem_sdiff.mpr ⟨mem_range.mpr ltT,miss⟩)
    exact (mem_filter.mp inside).2

end CarryTail
#print axioms CarryTail.exceptional_set_of_moments

