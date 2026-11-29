import UnitaryElevenSimpleStandalone

/-! Turn a certified initial segment of the ordered prime powers into a search state. -/
open Finset UnitaryComponentSearch
namespace ElevenSurvivors

theorem peel_prefix (xs : List ℕ) {s : State} {a : ℕ} {U : Finset ℕ} {e : ℕ → ℕ}
    (w : Witness s a U e) {cut : ℕ}
    (order : xs.Pairwise (· < ·)) (bounded : ∀ t∈xs,t<cut)
    (cover : ∀ p∈U,p^(e p)<cut → p^(e p)∈xs)
    (present : ∀ t∈xs,∃ p∈U,p^(e p)=t) :
    ∃ V : Finset ℕ, V.card+xs.length=U.card ∧ Witness (xs.foldl State.next s) a V e := by
  induction xs generalizing U s with
  | nil => exact ⟨U,by simp,w⟩
  | cons x xs ih =>
    obtain ⟨p,hp,hx⟩ := present x (by simp)
    obtain ⟨strict,tail⟩ := List.pairwise_cons.mp order
    have least (q : ℕ) (hq : q∈U) : p^(e p)≤q^(e q) := by
      rw [hx]
      by_cases small : q^(e q)<cut
      · rcases List.mem_cons.mp (cover q hq small) with eq | later
        · exact eq.ge
        · exact (strict _ later).le
      · have := bounded x (by simp); omega
    have next := w.next_of_min hp least
    rw [hx] at next
    have rest (q : ℕ) (hq : q∈U.erase p) (sm : q^(e q)<cut) : q^(e q)∈xs := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
      rcases List.mem_cons.mp (cover q mem sm) with same | yes
      · have eq := same.trans hx.symm
        have dvd : q∣p^(e p) := eq ▸ dvd_pow_self q (w.exponent q mem).ne'
        exact (ne ((Nat.prime_dvd_prime_iff_eq (w.prime q mem) (w.prime p hp)).mp
          ((w.prime q mem).dvd_of_dvd_pow dvd))).elim
      · exact yes
    have live (t : ℕ) (ht : t∈xs) : ∃q∈U.erase p,q^(e q)=t := by
      obtain ⟨q,hq,ft⟩ := present t (List.mem_cons_of_mem _ ht)
      refine ⟨q,Finset.mem_erase.mpr ⟨?_,hq⟩,ft⟩
      intro eq
      subst q
      have := strict t ht
      omega
    obtain ⟨V,c,wV⟩ := ih next tail (fun t ht => bounded t (List.mem_cons_of_mem _ ht)) rest live
    refine ⟨V,?_,wV⟩
    have := Finset.card_erase_add_one hp
    simp only [List.length_cons]
    omega

end ElevenSurvivors
#print axioms ElevenSurvivors.peel_prefix
