import CarryCertifiedWindow

/-! Exact number of residue classes that hit a prescribed window and produce no carry at the higher positions. -/
open Finset
namespace Erdos396Cofactors

def quietWindow (p k L : ℕ) : Finset ℕ :=
  (range (p^L)).filter (fun n => n%p≤k ∧ Quiet p L n)

private theorem mem_quietWindow {n p k L : ℕ} :
    n∈quietWindow p k L ↔ n < p^L ∧ n%p≤k ∧ Quiet p L n := by
  simp only [quietWindow,mem_filter,mem_range]

theorem quiet_window_one {h k p : ℕ} (base : p=2*h+1) (low : k≤h) :
    quietWindow p k 1=range (k+1) := by
  ext n
  rw [mem_quietWindow,mem_range,pow_one]
  constructor
  · rintro ⟨np,small,_⟩
    rw [Nat.mod_eq_of_lt np] at small
    omega
  · intro nk
    have small : n<p := by omega
    refine ⟨small,by rw [Nat.mod_eq_of_lt small]; omega,?_⟩
    intro j hj
    have eq : j=1 := by obtain ⟨_,_⟩ := mem_Icc.mp hj; omega
    rw [eq,pow_one,Nat.mod_eq_of_lt small]
    omega

theorem quiet_window_step {h p k L : ℕ} (base : p=2*h+1) (len : 1≤L) :
    (quietWindow p k (L+1)).card=(quietWindow p k L).card*(h+1) := by
  let M := p^L
  have pp : 0<p := by omega
  have pos : 0<M := pow_pos pp L
  have residue (a b : ℕ) : (a+M*b)%p=a%p := by
    have d : p∣M := dvd_pow_self p (by omega : L≠0)
    obtain ⟨z,hz⟩ := d
    rw [hz,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have forward {a b : ℕ} (ha : a∈quietWindow p k L) (hb : b < h+1) :
      a+M*b∈quietWindow p k (L+1) := by
    obtain ⟨alow,small,q⟩ := mem_quietWindow.mp ha
    have digit : b<p := by omega
    have step := Nat.mul_le_mul_left M (show b+1≤p by omega)
    rw [Nat.mul_add,mul_one] at step
    apply mem_quietWindow.mpr
    refine ⟨?_,(residue a b) ▸ small,(quiet_step base len alow digit).2 ⟨q,by omega⟩⟩
    rw [pow_succ]
    change a+M*b < M*p
    change a<M at alow
    omega
  have back {n : ℕ} (hn : n∈quietWindow p k (L+1)) :
      n%M∈quietWindow p k L ∧ n/M < h+1 := by
    obtain ⟨bound,small,q⟩ := mem_quietWindow.mp hn
    rw [pow_succ] at bound
    have digit : n/M<p := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa only [Nat.mul_comm] using bound)
    have rem := Nat.mod_lt n pos
    have eq : n%M+M*(n/M)=n := Nat.mod_add_div n M
    have parts := (quiet_step (a:=n%M) (b:=n/M) base len rem digit).1 (by rw [eq]; exact q)
    have tail := residue (n%M) (n/M)
    rw [eq] at tail
    exact ⟨mem_quietWindow.mpr ⟨rem,tail ▸ small,parts.1⟩,by omega⟩
  calc
    _ = ((quietWindow p k L) ×ˢ range (h+1)).card := by
      apply Finset.card_bij' (fun n _ => (n%M,n/M)) (fun ab _ => ab.1+M*ab.2)
      · intro n hn
        exact mem_product.mpr ⟨(back hn).1,mem_range.mpr (back hn).2⟩
      · intro ab hab
        exact forward (mem_product.mp hab).1 (mem_range.mp (mem_product.mp hab).2)
      · intro n _
        exact Nat.mod_add_div n M
      · rintro ⟨a,b⟩ hab
        have bound : a<M := (mem_quietWindow.mp (mem_product.mp hab).1).1
        apply Prod.ext
        · exact (Nat.add_mul_mod_self_left a M b).trans (Nat.mod_eq_of_lt bound)
        · simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt bound]
    _ = _ := by rw [card_product,card_range]

theorem quiet_window_count {h k : ℕ} (low : k≤h) (D : ℕ) :
    (quietWindow (2*h+1) k (D+1)).card=(k+1)*(h+1)^D := by
  induction D with
  | zero => rw [quiet_window_one rfl low,card_range,pow_zero,mul_one]
  | succ D ih => rw [quiet_window_step rfl (by omega),ih,pow_succ,mul_assoc]

theorem quiet_window_decay {h k : ℕ} (pos : 1≤h) (low : k≤h) (D : ℕ) :
    3^D*(quietWindow (2*h+1) k (D+1)).card ≤ (k+1)*2^D*(2*h+1)^D := by
  have step : 3*(h+1) ≤ 2*(2*h+1) := by omega
  have pow := Nat.pow_le_pow_left step D
  rw [mul_pow,mul_pow] at pow
  rw [quiet_window_count low]
  calc
    _ = (k+1)*(3^D*(h+1)^D) := by ring
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (k+1) pow

end Erdos396Cofactors
#print axioms Erdos396Cofactors.quiet_window_count
#print axioms Erdos396Cofactors.quiet_window_decay
