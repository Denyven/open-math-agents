import UnitaryForkMersenneMass
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Count the excess children at all vertices in one successor graph. -/
open Finset
namespace TripleForkLeaves

theorem edge_total (S : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (unique : ∀ x∈S, ∀ y∈S, ∀ z∈S, R x y → R x z → y=z) :
    let d := fun y => (S.filter (fun x => R x y)).card
    let e := fun x => (S.filter (fun y => R x y)).card
    (∑y∈S,(d y-1))+(S.filter (fun x => e x=0)).card=(S.filter (fun y => d y=0)).card := by
  intro d e
  have edges : (∑y∈S,d y)=∑x∈S,e x := by
    calc
      _ = ∑y∈S,∑x∈S,(if R x y then 1 else 0 : ℕ) := by simp [d]
      _ = ∑x∈S,∑y∈S,(if R x y then 1 else 0 : ℕ) := Finset.sum_comm
      _ = _ := by simp [e]
  have eu (x : ℕ) (hx : x∈S) : e x≤1 := by
    apply Finset.card_le_one_iff.mpr
    intro y z hy hz
    obtain ⟨hy,ry⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz,rz⟩ := Finset.mem_filter.mp hz
    exact unique x hx y hy z hz ry rz
  have left : (∑y∈S,(d y-1))+S.card=(∑y∈S,d y)+(S.filter (fun y => d y=0)).card := by
    have term (y : ℕ) : d y-1+1=d y+(if d y=0 then 1 else 0) := by split <;> omega
    simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_boole,Nat.cast_id] using
      (Finset.sum_congr (s₁:=S) (s₂:=S) rfl (fun y _ => term y))
  have right : (∑x∈S,e x)+(S.filter (fun x => e x=0)).card=S.card := by
    have term (x : ℕ) (hx : x∈S) : e x+(if e x=0 then 1 else 0)=1 := by have := eu x hx; split <;> omega
    simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_boole,Nat.cast_id] using
      (Finset.sum_congr (s₁:=S) (s₂:=S) rfl (fun x hx => term x hx))
  omega

theorem global_fork_budget {c a u : ℕ} {S : Finset ℕ}
    (hc : c≠0) (odd : Odd c) (hu : u≠0)
    (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c) (low : ∀ p∈S,3≤p)
    (bal : u*(∏ s∈S,(1+s))=(2*(2^a*c))*(∏ p∈S,p)) :
    let deg := fun s => (S.filter (fun p => p∣1+s)).card
    let L := S.filter (fun s => deg s=0)
    let M := L.filter (fun l => ordCompl[2] (1+l)=1)
    let K := L.filter (fun l => ordCompl[2] (1+l)≠1)
    let roots := S.filter (fun p => (S.filter (fun s => p∣1+s)).card=0)
    ((∑ s∈S,(deg s-1))+roots.card=M.card+K.card) ∧
      (∏ l∈L,ordCompl[2] (1+l)) ∣ c/c.gcd u ∧ 3^K.card ≤ c/c.gcd u ∧
      u.factorization 2+S.card+M.card*(M.card-1)+(if M.Nonempty then 1 else 0) ≤ a+1 := by
  intro deg L M K roots
  have P (p : ℕ) (hp : p∈S) := (pr p hp).1
  have avoid (p : ℕ) (hp : p∈S) : ¬p∣2*(2^a*c) := by
    intro div
    rcases (P p hp).dvd_mul.mp div with two | body
    · have eq := (Nat.prime_dvd_prime_iff_eq (P p hp) Nat.prime_two).mp two
      have := low p hp
      omega
    · exact (pr p hp).2 body
  have unique := unique_receiver P avoid bal
  have edge := edge_total S (fun p s => p∣1+s) (by
    intro p hp y hy z hz dy dz
    exact unique ⟨hp,hy,dy⟩ ⟨hp,hz,dz⟩)
  have combined : M.card+K.card=L.card := Finset.card_filter_add_card_filter_not _
  have subset : L⊆S := Finset.filter_subset _ _
  have leaf (l : ℕ) (hl : l∈L) (p : ℕ) (hp : p∈S) : ¬p∣1+l := by
    intro div
    have zero := (Finset.mem_filter.mp hl).2
    have hit : p∈S.filter (fun z => z∣1+l) := Finset.mem_filter.mpr ⟨hp,div⟩
    exact (Finset.card_pos.mpr ⟨p,hit⟩).ne' zero
  have charge (l : ℕ) (hl : l∈L) := leaf_charge odd P (subset hl) (leaf l hl) bal
  refine ⟨edge.trans combined.symm,?_,?_,?_⟩
  · rw [UnitaryForkBudget.ordinary_successor_budget hc odd hu pr bal,Finset.prod_congr rfl charge]
    exact Finset.prod_dvd_prod_of_subset L S (fun l => c.gcd (1+l)) subset
  · apply UnitaryForkBudget.fork_count hc odd hu pr bal ((Finset.filter_subset _ L).trans subset)
    intro l hl
    obtain ⟨inL,ne⟩ := Finset.mem_filter.mp hl
    rw [charge l inL] at ne
    obtain ⟨p,prime,div⟩ := Nat.exists_prime_and_dvd ne
    exact ⟨p,prime,div.trans (Nat.gcd_dvd_left _ _),div.trans (Nat.gcd_dvd_right _ _)⟩
  · have cost := mersenne_leaf_cost (M:=M) ((Finset.filter_subset _ L).trans subset) P low
      (fun l hl => (Finset.mem_filter.mp hl).2)
    have total := dyadic_total hc odd hu P low bal
    omega

end TripleForkLeaves
#print axioms TripleForkLeaves.global_fork_budget
