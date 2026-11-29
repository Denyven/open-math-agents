import UnitaryElevenOddCanonical
import UnitaryElevenSurvivorWindow
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Package the ten odd prime-power components and their exact valuations. -/

open Finset
namespace ElevenSurvivors
open ElevenOddExponent

def parts (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).image (fun p => p^(n.factorization p))

structure Row (n a : ℕ) (T : Finset ℕ) : Prop where
  size : T.card=10
  three : 3∈T
  seven : 7∈T
  positive : ∀ y∈T, 3≤y
  odd : ∀ y∈T, Odd y
  ordinary : ∀ y∈T, ¬3∣y+1 → eligible y
  primeOwner : ∀ y∈T, ∀ p : ℕ, p.Prime → p∣y → y=p^(n.factorization p)
  shiftOwner : ∀ y∈T, ∀ p : ℕ, p.Prime → p≠2 → p∣y+1 → p^(n.factorization p)∈T
  positiveExp : ∀ y∈T, ∀ p : ℕ, p.Prime → p∣y → 0<n.factorization p
  val : ∀ p : ℕ, p.Prime → p≠2 →
    (2^a+1).factorization p + (∑ y∈T,(y+1).factorization p) = n.factorization p
  weight : a+1=∑ y∈T,(y+1).factorization 2
  price : ratio (2^a)*(∏ y∈T,ratio y)=2

theorem to_row {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (card : n.primeFactors.card=11) :
    Row n (n.factorization 2) (parts n) := by
  let U := n.primeFactors.erase 2
  let f := fun p => p^(n.factorization p)
  let a := n.factorization 2
  have b := OddUnitaryComponents.bases_of_balance (k:=10) hn.2.ne' (by decide) card
    (OddUnitaryComponents.upy_formula n hn)
  have data : ∀ p∈U,p.Prime ∧ p≠2 ∧ 0<n.factorization p := b.prime_data
  obtain ⟨v3,v7⟩ := UnitaryComponentSearch.Eleven.simple_three_seven hn card
  have hbase {p : ℕ} (p2 : p≠2) (exp : n.factorization p≠0) : p∈U := by
    apply Finset.mem_erase.mpr
    refine ⟨p2,?_⟩
    rwa [←Nat.support_factorization,Finsupp.mem_support_iff]
  have f3 : f 3=3 := by simp [f,v3]
  have f7 : f 7=7 := by simp [f,v7]
  have small (p : ℕ) (hp : p∈U) : 3≤p := by have := (data p hp).1.two_le; have := (data p hp).2.1; omega
  have pos (p : ℕ) (hp : p∈U) : 0<f p := pow_pos (data p hp).1.pos _
  have base {p t : ℕ} (hp : p∈U) (pr : t.Prime) (d : t∣f p) : t=p :=
    (Nat.prime_dvd_prime_iff_eq pr (data p hp).1).mp (pr.dvd_of_dvd_pow d)
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro p hp t ht eq
    exact base ht (data p hp).1 (eq ▸ dvd_pow_self p (data p hp).2.2.ne')
  let T := U.image f
  have low (y : ℕ) (hy : y∈T) : 3≤y := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact (small p hp).trans (Nat.le_of_dvd (pos p hp) (dvd_pow_self p (data p hp).2.2.ne'))
  have od (y : ℕ) (hy : y∈T) : Odd y := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact ((data p hp).1.odd_of_ne_two (data p hp).2.1).pow
  have own {y p : ℕ} (hy : y∈T) (pr : p.Prime) (d : p∣y) : y=f p ∧ 0<n.factorization p := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    obtain rfl := base ht pr d
    exact ⟨rfl,(data _ ht).2.2⟩
  have total : (2^a+1)*(∏ y∈T,(y+1)) = 2*n := by
    dsimp only [T]
    rw [Finset.prod_image inj]
    exact b.balance.trans (congrArg (2*·) b.ordinary.symm)
  have work : n=2^a*(∏ y∈T,y) := by
    dsimp only [T]
    rw [Finset.prod_image inj]
    exact b.ordinary
  have three : 3∈T := f3 ▸ Finset.mem_image_of_mem f (hbase (by decide : (3:ℕ)≠2) (by omega : n.factorization 3≠0))
  have seven : 7∈T := f7 ▸ Finset.mem_image_of_mem f (hbase (by decide : (7:ℕ)≠2) (by omega : n.factorization 7≠0))
  change Row n a T
  refine ⟨(Finset.card_image_of_injOn inj).trans b.card,three,seven,low,od,?_,
    fun y hy p pr d => (own hy pr d).1,?_,fun y hy p pr d => (own hy pr d).2,?_,?_,?_⟩
  · intro y hy avoid
    refine ⟨low y hy,Nat.odd_iff.mp (od y hy),?_,?_,?_⟩
    · by_cases d : 3∣y
      · exact Or.inl ((own hy Nat.prime_three d).1.trans f3)
      · right; omega
    · intro eq
      have d : 7∣y := eq ▸ (by decide : 7∣49)
      have same := (own hy (by decide : Nat.Prime 7) d).1.trans f7
      omega
    · intro eq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      change f p=55 at eq
      have p5 := base hp (by decide : Nat.Prime 5) (by rw [eq]; decide)
      have p11 := base hp (by decide : Nat.Prime 11) (by rw [eq]; decide)
      omega
  · intro y hy p pr n2 hit
    have div := (hit.trans (Finset.dvd_prod_of_mem (fun v : ℕ => v+1) hy)).trans (dvd_mul_left _ (2^a+1))
    rw [total] at div
    have pn : p∣n := (pr.dvd_mul.mp div).resolve_left (fun d => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
    exact Finset.mem_image_of_mem f (hbase n2 (pr.factorization_pos_of_dvd hn.2.ne' pn).ne')
  · intro p pr n2
    have v := congrArg (fun t : ℕ => t.factorization p) total
    have nod : ¬p∣2 := fun d => n2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)
    have nonzero : ∀ y∈T,y+1≠0 := fun y _ => Nat.succ_ne_zero y
    have nz : (∏ y∈T,(y+1))≠0 := Finset.prod_ne_zero_iff.mpr nonzero
    simpa only [Nat.factorization_mul (Nat.succ_ne_zero (2^a)) nz,
      Nat.factorization_prod_apply nonzero,Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nod,zero_add] using v
  · dsimp only [T]
    rw [Finset.sum_image inj]
    exact b.valuation
  · apply exact_price (pow_pos (by decide : 0<2) a) (fun y hy => by have := low y hy; omega)
    exact total.trans (congrArg (2*·) work)

theorem Row.lower_weight {n a : ℕ} {T D : Finset ℕ} (row : Row n a T) (sub : D⊆T) :
    T.card+(∑ y∈D,((y+1).factorization 2-1)) ≤ a+1 := by
  let v := fun y : ℕ => (y+1).factorization 2
  have positive (y : ℕ) (hy : y∈T) : 0<v y :=
    Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) (row.odd y hy).add_one.two_dvd
  have eq : (∑y∈T,v y)=T.card+(∑y∈T,(v y-1)) := by
    calc
      _ = ∑ y∈T,(1+(v y-1)) := Finset.sum_congr rfl fun y hy => by have := positive y hy; omega
      _ = _ := by simp [Finset.sum_add_distrib]
  have small : (∑y∈D,(v y-1))≤∑y∈T,(v y-1) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have wt := row.weight
  change a+1=∑y∈T,v y at wt
  change T.card+(∑y∈D,(v y-1))≤a+1
  omega

end ElevenSurvivors
#print axioms ElevenSurvivors.to_row
#print axioms ElevenSurvivors.Row.lower_weight
