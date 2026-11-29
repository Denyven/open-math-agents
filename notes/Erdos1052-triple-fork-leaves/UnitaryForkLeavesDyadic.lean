import UnitaryForkLeavesBudget
import Mathlib.Data.Finset.Card

open Finset
namespace TripleForkLeaves

theorem dyadic_total {c a u : ℕ} {S : Finset ℕ} (hc : c≠0) (odd : Odd c) (hu : u≠0)
    (pr : ∀ p∈S,p.Prime) (low : ∀ p∈S,3≤p)
    (bal : u*(∏ s∈S,(1+s)) = (2*(2^a*c))*(∏ p∈S,p)) :
    u.factorization 2 + (∑s∈S,(1+s).factorization 2) = a+1 := by
  let M := ∏ p∈S,p
  have nz : M≠0 := Finset.prod_ne_zero_iff.mpr fun p hp => (pr p hp).ne_zero
  have avoid : ¬2∣c*M := by
    intro div
    rcases Nat.prime_two.dvd_mul.mp div with co | tail
    · exact odd.not_two_dvd_nat co
    obtain ⟨p,hp,two⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp tail
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p hp)).mp two
    have := low p hp
    omega
  have normalized : u*(∏s∈S,(1+s))=2^(a+1)*(c*M) := by
    rw [bal,pow_succ]
    dsimp only [M]
    ring
  have val := UnitaryForkBudget.valuation_partition (S:=S) (f:=fun s : ℕ => 1+s)
    (pow_ne_zero (a+1) (by decide : (2:ℕ)≠0)) hu (mul_ne_zero hc nz) (fun s _ => by omega)
    normalized avoid
  simpa only [Nat.Prime.factorization_pow Nat.prime_two,Finsupp.single_eq_same] using val

theorem binary_leaf {x : ℕ} (prime : x.Prime) (low : 3≤x) (one : ordCompl[2] (1+x)=1) :
    1+x = 2^((1+x).factorization 2) ∧ 2≤(1+x).factorization 2 ∧ (1+x).factorization 2≠4 := by
  let j := (1+x).factorization 2
  have eq : 1+x=2^j := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
    rw [one,mul_one] at h
    exact h.symm
  refine ⟨eq,?_,?_⟩
  · change 2≤j
    by_contra! small
    have opts : j=0 ∨ j=1 := by omega
    rcases opts with zero | on
    · rw [zero,pow_zero] at eq; omega
    · rw [on,pow_one] at eq; omega
  · change j≠4
    intro four
    rw [four] at eq
    have bad : x=15 := by omega
    exact (by decide : ¬Nat.Prime 15) (bad ▸ prime)

theorem three_leaf_sum {L S : Finset ℕ} (size : L.card=3) (sub : L⊆S)
    (pr : ∀ x∈S,x.Prime) (low : ∀ x∈S,3≤x) (binary : ∀ l∈L,ordCompl[2] (1+l)=1) :
    S.card+7 ≤ ∑s∈S,(1+s).factorization 2 := by
  let v := fun x : ℕ => (1+x).factorization 2
  have positive (x : ℕ) (hx : x∈S) : 0<v x := by
    obtain ⟨j,hj⟩ := (pr x hx).odd_of_ne_two (by have := low x hx; omega)
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨j+1,by omega⟩
  have decomposition : (∑s∈S,v s)=S.card + (∑s∈S,(v s-1)) := by
    calc
      _ = ∑s∈S,(1+(v s-1)) := Finset.sum_congr rfl fun s hs => by have := positive s hs; omega
      _ = _ := by simp [Finset.sum_add_distrib]
  have subsum : (∑l∈L,(v l-1))≤∑s∈S,(v s-1) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have index (l : ℕ) (hl : l∈L) := binary_leaf (pr l (sub hl)) (low l (sub hl)) (binary l hl)
  have inject (x : ℕ) (hx : x∈L) (y : ℕ) (hy : y∈L) (ne : x≠y) : v x≠v y := by
    intro eq
    have left : 1+x=2^(v x) := (index x hx).1
    have right : 1+y=2^(v y) := (index y hy).1
    rw [eq] at left
    omega
  have charge : 7 ≤ ∑l∈L,(v l-1) := by
    obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp size
    have mx : x∈L := by rw [eq]; simp
    have my : y∈L := by rw [eq]; simp
    have mz : z∈L := by rw [eq]; simp
    have ix : 2≤v x ∧ v x≠4 := (index x mx).2
    have iy : 2≤v y ∧ v y≠4 := (index y my).2
    have iz : 2≤v z ∧ v z≠4 := (index z mz).2
    have hxy := inject x mx y my xy
    have hxz := inject x mx z mz xz
    have hyz := inject y my z mz yz
    rw [eq]
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,xy,xz,yz,
      or_self,not_false_eq_true,Finset.sum_singleton]
    omega
  change S.card+7 ≤ ∑s∈S,v s
  omega

/-- If the residual odd-core budget is below three, any three distinct
children force seven extra powers of two beyond one for each successor. -/
theorem three_sibling_binary_slack {c a u q : ℕ} {S P : Finset ℕ}
    (hc : c≠0) (odd : Odd c) (hu : u≠0)
    (pr : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c) (low : ∀ p∈S,3≤p)
    (balance : u*(∏ s∈S,(1+s)) = (2*(2^a*c))*(∏ p∈S,p))
    (hq : q∈S) (sub : P⊆S) (children : ∀ x∈P,x∣1+q) (three : P.card=3)
    (spent : c/c.gcd u<3) : u.factorization 2 + S.card + 7 ≤ a+1 := by
  obtain ⟨L,inS,size,_,_,cost,_⟩ := leaf_budget hc odd hu pr low balance hq sub children
  have binary (l : ℕ) (hl : l∈L) : ordCompl[2] (1+l)=1 := by
    by_contra ne
    have hit : l∈L.filter (fun v => ordCompl[2] (1+v)≠1) :=
      Finset.mem_filter.mpr ⟨hl,ne⟩
    have k1 : 1≤(L.filter (fun v => ordCompl[2] (1+v)≠1)).card :=
      Finset.card_pos.mpr ⟨l,hit⟩
    have high : 3≤3^(L.filter (fun v => ordCompl[2] (1+v)≠1)).card :=
      Nat.pow_le_pow_right (by decide : 0<3) k1
    omega
  have priced := three_leaf_sum (size.trans three) inS (fun x hx => (pr x hx).1) low binary
  have total := dyadic_total hc odd hu (fun x hx => (pr x hx).1) low balance
  omega

end TripleForkLeaves
#print axioms TripleForkLeaves.three_sibling_binary_slack
