import UnitaryForkBudgetStandalone
import UnitaryForkLeavesGraph
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators

open Finset
namespace TripleForkLeaves

theorem unique_receiver {b u : ℕ} {S : Finset ℕ}
    (pr : ∀ p∈S, p.Prime) (away : ∀ p∈S, ¬p∣2*b)
    (balance : u*(∏ s∈S,(1+s)) = (2*b)*(∏ p∈S,p)) :
    Relator.RightUnique (fun x y : ℕ => x∈S ∧ y∈S ∧ x∣1+y) := by
  intro x y z xy xz
  obtain ⟨hx,hy,dy⟩ := xy
  obtain ⟨_,hz,dz⟩ := xz
  by_contra ne
  let f := fun v : ℕ => 1+v
  have both : (1+y)*(1+z) ∣ ∏ s∈S,f s := by
    rw [←Finset.mul_prod_erase S f hy,
      ←Finset.mul_prod_erase (S.erase y) f (Finset.mem_erase.mpr ⟨Ne.symm ne,hz⟩)]
    refine ⟨∏ s∈(S.erase y).erase z,f s,?_⟩
    dsimp [f]
    ring
  have rhs := ((mul_dvd_mul dy dz).trans both).trans (dvd_mul_left _ u)
  change x*x ∣ u*(∏ s∈S,(1+s)) at rhs
  rw [balance] at rhs
  have outside : (x*x).Coprime (2*b) := by
    have one := (pr x hx).coprime_iff_not_dvd.mpr (away x hx)
    exact one.mul_left one
  have square : Squarefree (∏ p∈S,p) := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne))
    (fun p hp => (pr p hp).squarefree)
  exact (pr x hx).ne_one (Nat.isUnit_iff.mp (square x (outside.dvd_of_dvd_mul_left rhs)))

theorem leaf_charge {c a u l : ℕ} {S : Finset ℕ} (odd : Odd c)
    (pr : ∀ p∈S, p.Prime) (hl : l∈S) (leaf : ∀ p∈S, ¬p∣1+l)
    (balance : u*(∏ s∈S,(1+s)) = (2*(2^a*c))*(∏ p∈S,p)) :
    ordCompl[2] (1+l) = c.gcd (1+l) := by
  let y := 1+l
  let v := ordCompl[2] y
  let d := c.gcd y
  have vy : v∣y := Nat.ordCompl_dvd y 2
  have vd : v.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two (by dsimp [y]; omega : y≠0)).symm
  have outside : y.Coprime (∏ p∈S,p) := Nat.Coprime.prod_right fun p hp =>
    ((pr p hp).coprime_iff_not_dvd.mpr (leaf p hp)).symm
  have right : y ∣ u*(∏ s∈S,(1+s)) :=
    (Finset.dvd_prod_of_mem (fun s => 1+s) hl).trans (dvd_mul_left _ _)
  rw [balance] at right
  have vc : v∣c := by
    have D := vy.trans (outside.dvd_of_dvd_mul_right right)
    rw [←mul_assoc] at D
    exact (vd.mul_right (vd.pow_right a)).dvd_of_dvd_mul_left D
  have oddD : d.Coprime 2 := (Nat.coprime_two_right.mpr odd).coprime_dvd_left (Nat.gcd_dvd_left c y)
  have plain : d∣ordProj[2] y*v := (Nat.ordProj_mul_ordCompl_eq_self y 2).symm ▸ Nat.gcd_dvd_right c y
  exact Nat.dvd_antisymm (Nat.dvd_gcd vc vy) ((oddD.pow_right _).dvd_of_dvd_mul_left plain)

/-- Every collection P of simple siblings has equally many distinct descendant
leaves. Their odd parts jointly divide C, and each non-Mersenne leaf costs a
factor of at least three in that one fixed integer. -/
theorem leaf_budget {c a u q : ℕ} {S P : Finset ℕ}
    (hc : c≠0) (odd : Odd c) (hu : u≠0)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) (low : ∀ p∈S,3≤p)
    (balance : u*(∏ s∈S,(1+s)) = (2*(2^a*c))*(∏ p∈S,p))
    (hq : q∈S) (sub : P⊆S) (children : ∀ x∈P, x∣1+q) :
    ∃ L⊆S, L.card=P.card ∧ (∀ l∈L, ∀ v∈S, ¬v∣1+l) ∧
      (∏ l∈L, ordCompl[2] (1+l)) ∣ c / c.gcd u ∧
      3^(L.filter (fun l => ordCompl[2] (1+l)≠1)).card ≤ c / c.gcd u ∧
      ∃ f : ℕ → ℕ, Set.InjOn f (P : Set ℕ) ∧ L=P.image f ∧
        ∀ x∈P, Relation.ReflTransGen (fun v s : ℕ => v∈S ∧ s∈S ∧ v∣1+s) (f x) x := by
  classical
  let R := fun x y : ℕ => x∈S ∧ y∈S ∧ x∣1+y
  have n2 (p : ℕ) (hp : p∈S) : p≠2 := by have := low p hp; omega
  have Pprime (p : ℕ) (hp : p∈S) := (pr p hp).1
  have away : ∀ p∈S, ¬p∣2*(2^a*c) := by
    intro p hp d
    rcases (Pprime p hp).dvd_mul.mp d with two | base
    · exact n2 p hp ((Nat.prime_dvd_prime_iff_eq (Pprime p hp) Nat.prime_two).mp two)
    · exact (pr p hp).2 base
  have up : ∀{x y}, R x y → x<y := by
    rintro x y ⟨hx,hy,div⟩
    have id (p : ℕ) (hp : p∈S) := (Pprime p hp).odd_of_ne_two (n2 p hp)
    have := UnitaryForkAnchor.double_le (id x hx) (id y hy) div
    have := low x hx
    omega
  obtain ⟨f,inj,witness⟩ := leaves_for_children (R:=R) (unique_receiver Pprime away balance)
    up sub (fun x hx => ⟨sub hx,hq,children x hx⟩)
  let L := P.image f
  have inS : L⊆S := by
    intro l hL
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hL
    exact (witness x hx).1
  have leaf : ∀ l∈L, ∀ v∈S, ¬v∣1+l := by
    intro l hL v hv d
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hL
    exact (witness x hx).2.1 v hv ⟨hv,(witness x hx).1,d⟩
  have cost (l : ℕ) (hl : l∈L) := leaf_charge odd Pprime (inS hl) (leaf l hl) balance
  refine ⟨L,inS,Finset.card_image_of_injOn inj,leaf,?_,?_,f,inj,rfl,fun x hx => (witness x hx).2.2⟩
  · rw [UnitaryForkBudget.ordinary_successor_budget hc odd hu pr balance]
    have replace := Finset.prod_congr (s₁:=L) (s₂:=L) rfl cost
    rw [replace]
    exact Finset.prod_dvd_prod_of_subset L S (fun l => c.gcd (1+l)) inS
  · apply UnitaryForkBudget.fork_count hc odd hu pr balance (Finset.filter_subset _ L |>.trans inS)
    intro l hl
    obtain ⟨inL,spent⟩ := Finset.mem_filter.mp hl
    rw [cost l inL] at spent
    obtain ⟨t,prime,hit⟩ := Nat.exists_prime_and_dvd spent
    exact ⟨t,prime,hit.trans (Nat.gcd_dvd_left _ _),hit.trans (Nat.gcd_dvd_right _ _)⟩

end TripleForkLeaves
#print axioms TripleForkLeaves.unique_receiver
#print axioms TripleForkLeaves.leaf_charge
#print axioms TripleForkLeaves.leaf_budget
