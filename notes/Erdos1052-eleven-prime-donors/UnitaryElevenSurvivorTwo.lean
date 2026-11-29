import UnitaryElevenSurvivorCanonical
import UnitaryElevenSurvivorResiduals
import UnitaryElevenSurvivorPrefix
import UnitaryElevenSurvivorFiveWindow

/-! Only the simple component 5 or the simple component 11 can supply the single factor of 3. -/
open Finset UnitaryComponentSearch
namespace ElevenSurvivors
open ElevenOddExponent

theorem forbidden_prefix {n cut k : ℕ} {xs : List ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (card : n.primeFactors.card=11) (length : k+xs.length=10)
    (ordered : xs.Pairwise (·<·)) (below : ∀ t∈xs,t<cut)
    (all : ∀ t∈parts n,t<cut → t∈xs) (members : ∀ t∈xs,t∈parts n)
    (forbid : ¬Feasible k (xs.foldl State.next initial)) : False := by
  have b := OddUnitaryComponents.bases_of_balance (k:=10) hn.2.ne' (by decide) card
    (OddUnitaryComponents.upy_formula n hn)
  have w := witness_of_baseData b
  have pre := peel_prefix xs w ordered below
    (fun p hp sm => all _ (Finset.mem_image_of_mem (fun q => q^n.factorization q) hp) sm)
    (fun t ht => Finset.mem_image.mp (members t ht))
  obtain ⟨V,c,wV⟩ := pre
  rw [b.card] at c
  exact forbid ⟨n.factorization 2,V,n.factorization,by omega,wV⟩

theorem high_impossible {x n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (card : n.primeFactors.card=11)
    (which : x=23 ∨ x=29) (hx : x∈parts n) (only : ∀ y∈parts n, 3∣y+1 → y=x)
    (fixed : ({13,19}:Finset ℕ)⊆parts n) : False := by
  let T := parts n
  let W := T.erase x
  let a := n.factorization 2
  have row := to_row hn card
  have small : 23≤x := by omega
  have short : x≤29 := by omega
  have sub : ({3,7}:Finset ℕ)⊆T := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact row.three
    · exact row.seven
  have spend := row.lower_weight sub
  have calc3 : (∑ y∈({3,7}:Finset ℕ),((y+1).factorization 2-1))=3 := by decide +kernel
  rw [row.size,calc3] at spend
  have a12 : 12≤a := by dsimp [a]; omega
  have size : W.card=9 := by dsimp only [W,T]; rw [Finset.card_erase_of_mem hx,row.size]
  have eligibleW (y : ℕ) (hy : y∈W) : eligible y :=
    row.ordinary y (Finset.mem_of_mem_erase hy) (fun hit => (Finset.ne_of_mem_erase hy) (only y (Finset.mem_of_mem_erase hy) hit))
  have rough : 2≤(4097/4096:ℚ)*ratio x*(∏ y∈W,ratio y) := by
    have coeff : ratio (2^a) ≤ ratio (2^12) := ratio_anti (by decide : 0<2^12) (Nat.pow_le_pow_right (by decide) a12)
    have lit : ratio (2^12)=4097/4096 := by decide +kernel
    rw [lit] at coeff
    rw [mul_assoc,Finset.mul_prod_erase T ratio hx,←row.price]
    exact mul_le_mul_of_nonneg_right coeff (Finset.prod_nonneg fun v _ => (ratio_pos v).le)
  have nineteen : 19∈T := fixed (by simp)
  let z := 5^(n.factorization 5)
  have hz : z∈T := row.shiftOwner 19 nineteen 5 (by decide) (by decide) (by decide)
  have possible : 25∈W ∨ ∃z∈W,625≤z := by
    by_cases e2 : n.factorization 5=2
    · have eq : z=25 := by simp [z,e2]
      exact Or.inl (Finset.mem_erase.mpr ⟨by omega,eq ▸ hz⟩)
    · have e4 : 4≤n.factorization 5 := by
        by_contra! lt
        have choice : n.factorization 5=0 ∨ n.factorization 5=1 ∨ n.factorization 5=3 := by omega
        rcases choice with e | e | e
        · have lo := row.positive z hz
          simp [z,e] at lo
        · have h : z=5 := by simp [z,e]
          have := only 5 (h ▸ hz) (by decide)
          omega
        · have h : z=125 := by simp [z,e]
          have := only 125 (h ▸ hz) (by decide)
          omega
      have z625 : 625≤z := Nat.pow_le_pow_right (by decide : 0<5) e4
      exact Or.inr ⟨z,Finset.mem_erase.mpr ⟨by omega,hz⟩,z625⟩
  have h25 := Finset.mem_of_mem_erase (five_power_required size small eligibleW rough possible)
  have h13 : 13∈T := fixed (by simp)
  have h3 : 3∈T := row.three
  have h7 : 7∈T := row.seven
  have ordinary (y : ℕ) (hy : y∈T) (ne : y≠x) : eligible y :=
    eligibleW _ (Finset.mem_erase.mpr ⟨ne,hy⟩)
  rcases which with rfl | rfl
  · let xs : List ℕ := [3,7,13,19,23,25]
    refine forbidden_prefix (cut:=27) (xs:=xs) hn card (k:=4) (by decide) (by decide) (by decide) ?_ ?_ residual_twenty_three
    · intro t ht sm
      by_cases eq : t=23
      · rw [eq]; decide
      have table : ∀ y∈range 27, eligible y → y∈xs := by decide +kernel
      exact table t (Finset.mem_range.mpr sm) (ordinary t ht eq)
    · intro t ht
      change t∈T
      change t∈[3,7,13,19,23,25] at ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · let xs : List ℕ := [3,7,13,19,25,29]
    refine forbidden_prefix (cut:=31) (xs:=xs) hn card (k:=4) (by decide) (by decide) (by decide) ?_ ?_ residual_twenty_nine
    · intro t ht sm
      by_cases eq : t=29
      · rw [eq]; decide
      have table : ∀ y∈range 31, eligible y → y∈xs := by decide +kernel
      exact table t (Finset.mem_range.mpr sm) (ordinary t ht eq)
    · intro t ht
      change t∈T
      change t∈[3,7,13,19,25,29] at ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem five_or_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (card : n.primeFactors.card=11) :
    ∃ x∈parts n, (x=5 ∨ x=11) ∧ n.factorization x=1 ∧
      (∀ y∈parts n, 3∣y+1 ↔ y=x) := by
  obtain ⟨x,hx,opts,hit,_,only,sub⟩ := four_possible_donors hn card
  simp only [Finset.mem_insert,Finset.mem_singleton] at opts
  have choice : x=5 ∨ x=11 := by
    rcases opts with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (high_impossible hn card (Or.inl h) hx only (sub (by omega))).elim
    · exact (high_impossible hn card (Or.inr h) hx only (sub (by omega))).elim
  have pp : x.Prime := by rcases choice with rfl | rfl <;> decide
  have eq := (to_row hn card).primeOwner x hx x pp (dvd_refl x)
  have log := congrArg (Nat.log x) (eq.symm.trans (pow_one x).symm)
  have exp : n.factorization x=1 := by simpa only [Nat.log_pow pp.one_lt] using log
  exact ⟨x,hx,choice,exp,fun y hy => ⟨only y hy,fun h => h ▸ hit⟩⟩

end ElevenSurvivors
#print axioms ElevenSurvivors.five_or_eleven
