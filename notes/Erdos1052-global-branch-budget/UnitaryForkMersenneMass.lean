import UnitaryForkLeavesDyadic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.Linarith

/-! The excess binary valuation of distinct Mersenne-prime leaves grows quadratically. -/
open Finset
namespace TripleForkLeaves

theorem positive_indices (K : Finset ℕ) (pos : ∀ k∈K,0<k) :
    K.card*(K.card+1)≤2*∑ k∈K,k := by
  induction K using Finset.induction_on_max with
  | empty => simp
  | insert a K bigger ih =>
    have fresh : a∉K := fun h => (lt_irrefl a) (bigger a h)
    have pa := pos a (Finset.mem_insert_self _ _)
    have pk (k : ℕ) (hk : k∈K) : 0<k := pos k (Finset.mem_insert_of_mem hk)
    have sub : K⊆Finset.Ico 1 a := fun k hk => Finset.mem_Ico.mpr ⟨pk k hk,bigger k hk⟩
    have width := Finset.card_le_card sub
    rw [Nat.card_Ico] at width
    have old := ih pk
    rw [Finset.card_insert_of_notMem fresh,Finset.sum_insert fresh]
    have room : K.card+1≤a := by omega
    nlinarith

theorem cost_prime_indices {E : Finset ℕ} (pr : ∀ j∈E,j.Prime) :
    E.card*(E.card-1)+(if E.Nonempty then 1 else 0) ≤ ∑ j∈E,(j-1) := by
  classical
  let T := E.erase 2
  let h := fun j : ℕ => j/2
  let K := T.image h
  have fact (j : ℕ) (hj : j∈T) : j=2*(h j)+1 ∧ 0<h j := by
    have pp := pr j (Finset.mem_of_mem_erase hj)
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (Finset.ne_of_mem_erase hj))
    have := pp.two_le
    dsimp only [h]
    omega
  have inj : Set.InjOn h (T : Set ℕ) := by intro j hj k hk eq; have := fact j hj; have := fact k hk; omega
  have positive (k : ℕ) (hk : k∈K) : 0<k := by obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk; exact (fact j hj).2
  have bound := positive_indices K positive
  have size : K.card=T.card := Finset.card_image_of_injOn inj
  have sum : 2*(∑ k∈K,k)=∑ j∈T,(j-1) := by
    dsimp only [K]
    rw [Finset.sum_image inj,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by have := (fact j hj).1; omega
  rw [size,sum] at bound
  by_cases has : 2∈E
  · have non : E.Nonempty := ⟨2,has⟩
    rw [if_pos non]
    have card : T.card+1=E.card := Finset.card_erase_add_one has
    have sums : (2-1)+(∑ j∈T,(j-1))=∑ j∈E,(j-1) := Finset.add_sum_erase E (fun j : ℕ => j-1) has
    rw [←card]
    simp only [Nat.add_sub_cancel]
    nlinarith
  · have same : T=E := Finset.erase_eq_of_notMem has
    rw [same] at bound
    by_cases non : E.Nonempty
    · rw [if_pos non]
      have pos := Finset.card_pos.mpr non
      have small : E.card=E.card-1+1 := by omega
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]
      simp

theorem mersenne_leaf_cost {M S : Finset ℕ} (sub : M⊆S)
    (pr : ∀ p∈S,p.Prime) (low : ∀ p∈S,3≤p)
    (mers : ∀ l∈M,ordCompl[2] (1+l)=1) :
    S.card+M.card*(M.card-1)+(if M.Nonempty then 1 else 0) ≤ ∑ s∈S,(1+s).factorization 2 := by
  classical
  let v := fun l : ℕ => (1+l).factorization 2
  have dyad (l : ℕ) (hl : l∈M) := binary_leaf (pr l (sub hl)) (low l (sub hl)) (mers l hl)
  have inj : Set.InjOn v (M : Set ℕ) := by
    intro l hl t ht eq
    have h1 : 1+l=2^(v l) := (dyad l hl).1
    have h2 : 1+t=2^(v t) := (dyad t ht).1
    rw [eq] at h1
    omega
  have prime (j : ℕ) (hj : j∈M.image v) : j.Prime := by
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
    have eq : 2^(v l)-1=l := by have p : 1+l=2^(v l) := (dyad l hl).1; omega
    have lp := pr l (sub hl)
    rw [←eq] at lp
    exact (Nat.prime_of_pow_sub_one_prime (by have := (dyad l hl).2.1; change v l ≠ 1; dsimp [v]; omega) lp).2
  have cost := cost_prime_indices prime
  rw [Finset.card_image_of_injOn inj,Finset.sum_image inj] at cost
  simp only [Finset.image_nonempty] at cost
  have all := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j : ℕ => v j-1) sub (fun _ _ _ => Nat.zero_le _)
  have pos (j : ℕ) (hj : j∈S) : 0<v j := by
    have o := (pr j hj).odd_of_ne_two (by have := low j hj; omega)
    apply Nat.prime_two.factorization_pos_of_dvd (by omega)
    simpa only [Nat.add_comm 1] using o.add_one.two_dvd
  have sum : (∑ s∈S,v s)=S.card+∑ s∈S,(v s-1) := by
    calc
      _ = ∑ s∈S,(1+(v s-1)) := Finset.sum_congr rfl fun s hs => by have := pos s hs; omega
      _ = _ := by simp [Finset.sum_add_distrib]
  change S.card+M.card*(M.card-1)+(if M.Nonempty then 1 else 0) ≤ ∑ s∈S,v s
  omega

end TripleForkLeaves
#print axioms TripleForkLeaves.mersenne_leaf_cost
