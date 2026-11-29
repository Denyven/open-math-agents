import UnitaryElevenSurvivorRows
import UnitaryElevenSurvivorPairs

/-! Classify the single odd component whose successor is divisible by three. -/

open Finset
namespace ElevenSurvivors
open ElevenOddExponent

theorem row_outlier {a n : ℕ} {T : Finset ℕ} (row : Row n a T) (ae : Even a)
    (v3 : n.factorization 3=1) (v7 : n.factorization 7=1) :
    ∃ x∈T, x∈({5,11,23,29}:Finset ℕ) ∧ 3∣x+1 ∧ ¬9∣x+1 ∧
      (∀ y∈T, 3∣y+1 → y=x) ∧ (23≤x → ({13,19}:Finset ℕ)⊆T) := by
  have seed : ¬3∣2^a+1 := by
    obtain ⟨b,hb⟩ := ae
    have eq : a=2*b := by omega
    rw [eq,pow_mul]
    have m := (((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow b).add_right 1)
    simp only [one_pow] at m
    change ((2^2)^b+1)%3=2%3 at m
    omega
  have sum3 := row.val 3 Nat.prime_three (by decide)
  rw [v3,Nat.factorization_eq_zero_of_not_dvd seed,zero_add] at sum3
  have one := Finset.sum_le_one_iff.mp sum3.le
  obtain ⟨x,hx,div⟩ : ∃ x∈T,3∣x+1 := by
    by_contra! none
    have z : (∑y∈T,(y+1).factorization 3)=0 := Finset.sum_eq_zero fun y hy =>
      Nat.factorization_eq_zero_of_not_dvd (none y hy)
    omega
  have xentry := (Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero x) div).ne'
  have unique (y : ℕ) (hy : y∈T) (hit : 3∣y+1) : y=x :=
    (one y x hy hx (Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero y) hit).ne' xentry).1
  have power := (one x x hx hx xentry xentry).2
  have forbidden : ¬9∣x+1 := by
    intro bad
    have ge : 2≤(x+1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) (Nat.succ_ne_zero x)).mp bad
    omega
  let W := T.erase x
  have size : W.card=9 := by dsimp only [W]; rw [Finset.card_erase_of_mem hx,row.size]
  have eligibleW (y : ℕ) (hy : y∈W) : eligible y :=
    row.ordinary y (Finset.mem_of_mem_erase hy) (fun hit => (Finset.ne_of_mem_erase hy) (unique y (Finset.mem_of_mem_erase hy) hit))
  have fixed : ({3,7}:Finset ℕ)⊆T := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact row.three
    · exact row.seven
  have cost := row.lower_weight fixed
  have c3 : (∑ y ∈ ({3,7}:Finset ℕ),((y+1).factorization 2-1))=3 := by decide +kernel
  rw [row.size,c3] at cost
  have a12 : 12≤a := by omega
  have total : ratio (2^a)*(ratio x*(∏ z∈W,ratio z))=2 := by
    rw [Finset.mul_prod_erase T ratio hx]
    exact row.price
  have pos := mul_pos (ratio_pos x) (Finset.prod_pos (s:=W) fun z _ => ratio_pos z)
  have ceiling {k : ℕ} (lower : k≤a) : 2≤ratio (2^k)*(ratio x*(∏ z∈W,ratio z)) := by
    rw [←total]
    exact mul_le_mul_of_nonneg_right (ratio_anti (pow_pos (by decide : 0<2) _) (Nat.pow_le_pow_right (by decide) lower)) pos.le
  have rough := ceiling a12
  have lit : ratio (2^12)=4097/4096 := by decide +kernel
  rw [lit,←mul_assoc] at rough
  obtain ⟨small,primes,big,at47⟩ := outlier_bounds size eligibleW rough
  have short : x<59 := by
    by_contra! large
    obtain ⟨h43,cap⟩ := big large
    have hp11 : Nat.Prime 11 := by decide
    let z := 11^(n.factorization 11)
    have hz : z∈T := row.shiftOwner 43 (Finset.mem_of_mem_erase h43) 11 hp11 (by decide) (by decide)
    have k2 : 2≤n.factorization 11 := by
      by_contra! lt
      have two : n.factorization 11=0 ∨ n.factorization 11=1 := by omega
      rcases two with zero | single
      · have lo := row.positive z hz
        simp [z,zero] at lo
      · have zeq : z=11 := by simp [z,single]
        have member : 11∈T := zeq ▸ hz
        have := unique 11 member (by decide)
        omega
    have largeZ : 121≤z := Nat.pow_le_pow_right (by decide : 0<11) k2
    have diff : z≠x := by omega
    have := cap z (Finset.mem_erase.mpr ⟨diff,hz⟩)
    omega
  have intermediate (h : 23≤x) : ({13,19}:Finset ℕ)⊆T :=
    (primes h).trans (Finset.erase_subset _ _)
  have not41 : x≠41 := by
    intro xeq
    have large : 23≤x := by omega
    have v13 : 13∈T := intermediate large (by simp)
    have v41 : 41∈T := xeq ▸ hx
    have seven := row.val 7 (by decide) (by decide)
    rw [v7] at seven
    have all : (∑y∈T,(y+1).factorization 7)≤1 := by omega
    have clash := (Finset.sum_le_one_iff.mp all) 13 41 v13 v41 (by decide +kernel) (by decide +kernel)
    omega
  have not47 : x≠47 := by
    intro xeq
    have large : 47≤x := by omega
    obtain ⟨forced,cap⟩ := at47 large
    have full : insert 47 ({3,7}:Finset ℕ)⊆T := Finset.insert_subset (xeq ▸ hx) fixed
    have extra := row.lower_weight full
    have c6 : (∑ y ∈ insert 47 ({3,7}:Finset ℕ),((y+1).factorization 2-1))=6 := by decide +kernel
    rw [row.size,c6] at extra
    have a13 : 13≤a := by omega
    have fine := ceiling a13
    have l : ratio (2^13)=8193/8192 := by decide +kernel
    rw [l,xeq] at fine
    have gt : 1 < ratio (2^a) := by
      unfold ratio
      have h : (0:ℚ)<((2^a:ℕ):ℚ) := by positivity
      exact lt_add_of_pos_right _ (inv_pos.mpr h)
    have strict := mul_lt_mul_of_pos_right gt pos
    rw [one_mul,total,xeq] at strict
    exact exclude47 size eligibleW forced cap strict fine
  have odds := Nat.odd_iff.mp (row.odd x hx)
  refine ⟨x,hx,?_,div,forbidden,unique,intermediate⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem four_possible_donors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (card : n.primeFactors.card=11) :
    ∃ x∈parts n, x∈({5,11,23,29}:Finset ℕ) ∧ 3∣x+1 ∧ ¬9∣x+1 ∧
      (∀ y∈parts n,3∣y+1 → y=x) ∧ (23≤x → ({13,19}:Finset ℕ)⊆parts n) := by
  have split := UnitaryComponentSearch.Eleven.simple_three_seven hn card
  exact row_outlier (to_row hn card) (ElevenOddExponent.even_binary_exponent hn card) split.1 split.2

end ElevenSurvivors
#print axioms ElevenSurvivors.four_possible_donors
