import CarryPrimeWeight
import CarryPrimeBlocks

open Finset
namespace Erdos396Cofactors

/-- Exponent for restoring every prime up to a fixed power of the prefix length. -/
def bandPower (k V : ℕ) := 2*Nat.clog 2 (8*V*(k+1))+9

theorem dyadic_polynomial_prime_band {k M shift V J T : ℕ} {Q X : Finset ℕ}
    (posJ : 0<J) (length : 2^((bandPower k V)*J)≤T)
    (data : ∀ p∈Q,p.Prime ∧ 2*k+2<p ∧ ¬p∣M ∧ p<2^J)
    (sub : X⊆range T) (bad : ∀ t∈X,∃ p∈Q,failsHigher M shift k p t) :
    V*X.card≤T := by
  classical
  let H := Nat.clog 2 (8*V*(k+1))
  let E := fun p => (range T).filter (failsHigher M shift k p)
  let block := fun j : ℕ => Q.filter (fun p => 2^j≤p ∧ p<2^(j+1))
  let family := fun j : ℕ => (block j).biUnion E
  have info {j p : ℕ} (hp : p∈block j) : p.Prime ∧ 2^j≤p ∧ p<2^(j+1) := by
    obtain ⟨mem,lo,hi⟩ := mem_filter.mp hp
    exact ⟨(data p mem).1,lo,hi⟩
  have cover : X⊆(range J).biUnion family := by
    intro t ht
    obtain ⟨p,hp,fail⟩ := bad t ht
    obtain ⟨pr,_,_,upper⟩ := data p hp
    let j := Nat.log 2 p
    have jless : j<J := Nat.log_lt_of_lt_pow pr.ne_zero upper
    have small : 2^j≤p := Nat.pow_log_le_self 2 pr.ne_zero
    have large : p<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) p
    exact mem_biUnion.mpr ⟨j,mem_range.mpr jless,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨hp,small,large⟩,mem_filter.mpr ⟨sub ht,fail⟩⟩⟩
  have perBlock (j : ℕ) (hj : j∈range J) : (V*J)*(family j).card≤T := by
    by_cases zero : j=0
    · subst j
      have empty : block 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨pr,_,hi⟩ := info hp
        have less : p<2 := by simpa using hi
        exact (Nat.not_lt_of_ge pr.two_le) less
      simp [family,empty]
    have pj : 0<j := Nat.pos_of_ne_zero zero
    have lt : j<J := mem_range.mp hj
    let s := J/j+1
    let A := 4*V*s
    let L := H+s
    have depth : 2*A*(k+1) ≤ 2^L := calc
      _ = (8*V*(k+1))*s := by dsimp [A]; ring
      _ ≤ (2^H)*(2^s) := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) _) s.lt_two_pow_self.le
      _ = 2^L := (pow_add 2 H s).symm
    have localBound (p : ℕ) (hp : p∈block j) : (A*p)*(E p).card≤T := by
      obtain ⟨inQ,_,hi⟩ := mem_filter.mp hp
      obtain ⟨pr,above,avoid,_⟩ := data p inQ
      have fits : p^(2*L+1)≤T := calc
        _ ≤ (2^(j+1))^(2*L+1) := Nat.pow_le_pow_left hi.le _
        _ = 2^((j+1)*(2*L+1)) := (pow_mul ..).symm
        _ ≤ 2^((2*H+9)*J) := Nat.pow_le_pow_right (by decide) (dyadic_depth_budget (H:=H) pj lt)
        _ ≤ T := length
      obtain ⟨h,form⟩ := pr.odd_of_ne_two (by omega)
      have eq : p=2*h+1 := by omega
      clear form
      subst p
      apply fixed_higher_weighted (by omega : 1≤h) (by omega : k≤h)
        (pr.coprime_iff_not_dvd.mpr avoid) shift A L depth T fits (E _) (Finset.filter_subset _ _)
      intro t ht
      exact (Finset.mem_filter.mp ht).2
    have weighted := dyadic_weighted_loss (Q:=block j) (F:=fun p => (E p).card)
      (fun _ hp => info hp) localBound
    have covered : J ≤ s*j := by
      have rem := Nat.mod_lt J pj
      have eq := Nat.mod_add_div J j
      dsimp [s]
      rw [Nat.add_mul,one_mul,Nat.mul_comm (J/j) j]
      omega
    have enough : 4*(V*J)≤A*j := calc
      _ = (4*V)*J := by ring
      _ ≤ (4*V)*(s*j) := Nat.mul_le_mul_left (4*V) covered
      _ = A*j := by dsimp [A]; ring
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    calc
      4*((V*J)*(family j).card) = (4*(V*J))*(family j).card := by ring
      _ ≤ (A*j)*(∑p∈block j,(E p).card) := Nat.mul_le_mul enough Finset.card_biUnion_le
      _ ≤ 4*T := weighted
  have total : J*(V*X.card) ≤ J*T := calc
    _ = (V*J)*X.card := by ring
    _ ≤ (V*J)*(∑j∈range J,(family j).card) := Nat.mul_le_mul_left _
      ((Finset.card_le_card cover).trans Finset.card_biUnion_le)
    _ = ∑j∈range J,(V*J)*(family j).card := Finset.mul_sum ..
    _ ≤ ∑_j∈range J,T := Finset.sum_le_sum perBlock
    _ = J*T := by simp
  exact Nat.le_of_mul_le_mul_left total posJ

/-- For fixed tuple length k and tolerated loss 1/V, an actual polynomial prefix
length in C restores every eligible prime at most C. -/
theorem polynomial_prime_band {k M shift V C T : ℕ} {Q X : Finset ℕ}
    (pos : 0<C) (length : (2*C)^(bandPower k V)≤T)
    (data : ∀ p∈Q,p.Prime ∧ 2*k+2<p ∧ ¬p∣M ∧ p≤C)
    (sub : X⊆range T) (bad : ∀ t∈X,∃ p∈Q,failsHigher M shift k p t) :
    V*X.card≤T := by
  let J := Nat.log 2 C+1
  have above : C<2^J := Nat.lt_pow_succ_log_self (by decide) C
  have fits : 2^((bandPower k V)*J)≤T := calc
    _ = (2^J)^(bandPower k V) := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ (2*C)^(bandPower k V) := by
      apply Nat.pow_le_pow_left
      dsimp [J]
      rw [pow_succ,Nat.mul_comm 2 C]
      exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 pos.ne')
    _ ≤ T := length
  apply dyadic_polynomial_prime_band (J:=J) (by dsimp [J]; omega) fits _ sub bad
  intro p hp
  obtain ⟨pr,large,cop,pc⟩ := data p hp
  exact ⟨pr,large,cop,lt_of_le_of_lt pc above⟩

end Erdos396Cofactors
#print axioms Erdos396Cofactors.polynomial_prime_band
