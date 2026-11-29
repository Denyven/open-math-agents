import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Complementary carries in the exact cofactor test of Erdős 396.
The two-digit calculation in @denversasha's desk note 299217 motivated
pairing unit cofactors over any number of base-p positions. The definition
of the carry positions agrees with desk note 299215. -/

open Finset
namespace Erdos396Cofactors

def digits (p L m : ℕ) : ℕ :=
  ((Icc 1 L).filter fun j => p^j ≤ 2*(m % p^j)).card

def cofactorCarries (p m : ℕ) : ℕ :=
  ((Ico 1 (2*m+1)).filter fun j => p^j ≤ 2*(m % p^j)).card

theorem digit_complement {p L m j : ℕ} (hp : 1 < p) (odd : Odd p)
    (unit : ¬p ∣ m) (low : m ≤ p^L) (one : 1 ≤ j) (within : j ≤ L) :
    p^j ≤ 2*((p^L-m) % p^j) ↔ ¬p^j ≤ 2*(m % p^j) := by
  have pos : 0 < p^j := pow_pos (by omega : 0<p) _
  have mr := Nat.mod_lt m pos
  have cr := Nat.mod_lt (p^L-m) pos
  have nonzero : m % p^j ≠ 0 := fun z =>
    unit ((dvd_pow_self p (by omega : j≠0)).trans (Nat.dvd_of_mod_eq_zero z))
  have both : p^j ∣ ((p^L-m)%p^j + m%p^j) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod, Nat.sub_add_cancel low]
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow p within)
  obtain ⟨t,ht⟩ := both
  have eq : (p^L-m)%p^j + m%p^j = p^j := by
    rcases t with _ | (_ | t)
    · simp at ht
      omega
    · simpa using ht
    · have big : p^j * 2 ≤ p^j * (t+1+1) := Nat.mul_le_mul_left _ (by omega)
      have upper : (p^L-m)%p^j + m%p^j < p^j * 2 := by omega
      exact (not_lt_of_ge big (ht ▸ upper)).elim
  obtain ⟨h,parity⟩ := odd.pow (n:=j)
  omega

theorem digits_pair {p L m : ℕ} (hp : 1<p) (odd : Odd p) (unit : ¬p ∣ m)
    (low : m ≤ p^L) : digits p L m + digits p L (p^L-m) = L := by
  have ex : ((Icc 1 L).filter fun j => p^j ≤ 2*((p^L-m)%p^j)) =
      ((Icc 1 L).filter fun j => ¬p^j ≤ 2*(m%p^j)) := by
    apply Finset.filter_congr
    intro j hj
    exact digit_complement hp odd unit low (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  unfold digits
  rw [ex,Finset.card_filter_add_card_filter_not,Nat.card_Icc]
  omega

theorem cofactor_eq_digits {p L m : ℕ} (hp : 3≤p) (low : m ≤ p^L) :
    cofactorCarries p m = digits p L m := by
  unfold cofactorCarries digits
  congr 1
  ext j
  simp only [mem_filter,mem_Ico,mem_Icc]
  have rem := Nat.mod_le m (p^j)
  have size : j < p^j := Nat.lt_pow_self (by omega)
  constructor
  · rintro ⟨⟨pos,_⟩,hit⟩
    refine ⟨⟨pos,?_⟩,hit⟩
    by_contra! large
    have lower := Nat.pow_le_pow_right (by omega : 0<p) (show L+1≤j by omega)
    have grow := Nat.mul_le_mul_left (p^L) hp
    have nonzero := pow_pos (by omega : 0<p) L
    rw [pow_succ] at lower
    omega
  · rintro ⟨⟨pos,_⟩,hit⟩
    exact ⟨⟨pos,by omega⟩,hit⟩

/-- In a pair of complementary cofactors, one has enough carries to pay for
an exponent v whenever at least 2v-1 positions are available. -/
theorem one_cofactor_succeeds {p L m v : ℕ} (hp : 3≤p) (odd : Odd p) (unit : ¬p ∣ m)
    (low : m≤p^L) (enough : 2*v≤L+1) :
    v ≤ cofactorCarries p m ∨ v ≤ cofactorCarries p (p^L-m) := by
  rw [cofactor_eq_digits hp low, cofactor_eq_digits hp (Nat.sub_le _ _)]
  have total := digits_pair (by omega) odd unit low
  omega

end Erdos396Cofactors

#print axioms Erdos396Cofactors.digits_pair
#print axioms Erdos396Cofactors.one_cofactor_succeeds

/-! Exact count of cofactors not divisible by p that fail to produce a
base-p carry across any digit in a block. This generalizes the two-digit count in the Erdős 396
desk note 299217 by @denversasha. -/

open Finset
namespace Erdos396Cofactors

def Quiet (p L m : ℕ) : Prop := ∀ j ∈ Icc 1 L, 2*(m%p^j) < p^j

instance (p L m : ℕ) : Decidable (Quiet p L m) :=
  inferInstanceAs (Decidable (∀ j ∈ Icc 1 L, _))

def quietUnits (p L : ℕ) : Finset ℕ := (range (p^L)).filter fun m => ¬p ∣ m ∧ Quiet p L m

theorem mem_quietUnits {p L m : ℕ} : m ∈ quietUnits p L ↔ m<p^L ∧ ¬p ∣ m ∧ Quiet p L m := by
  simp only [quietUnits,mem_filter,mem_range]

private theorem lower_residue {p L a b j : ℕ} (hj : j≤L) :
    (a+p^L*b)%p^j = a%p^j := by
  obtain ⟨u,hu⟩ := pow_dvd_pow p hj
  rw [hu,Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- Appending a most significant digit to a carry-free cofactor allows
precisely the digits between zero and half the base, rounded down. -/
theorem quiet_step {h p L a b : ℕ} (base : p=2*h+1) (len : 1≤L)
    (ha : a<p^L) (hb : b<p) : Quiet p (L+1) (a+p^L*b) ↔ Quiet p L a ∧ b≤h := by
  have sz : a+p^L*b < p^(L+1) := by
    have step := Nat.mul_le_mul_left (p^L) (show b+1≤p by omega)
    rw [Nat.mul_add,mul_one] at step
    rw [pow_succ]
    omega
  have total : p^(L+1) = 2*(p^L*h) + p^L := by
    rw [pow_succ]
    conv_lhs => rhs; rw [base]
    ring
  constructor
  · intro q
    have last := q (L+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    rw [Nat.mod_eq_of_lt sz,total] at last
    refine ⟨?_,?_⟩
    · intro j hj
      have sub := q j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,by have := (mem_Icc.mp hj).2; omega⟩)
      rwa [lower_residue (mem_Icc.mp hj).2] at sub
    · by_contra! exceeds
      have high := Nat.mul_le_mul_left (p^L) (show h+1≤b by omega)
      rw [Nat.mul_add,mul_one] at high
      omega
  · rintro ⟨q,low⟩ j hj
    rcases (mem_Icc.mp hj).2.lt_or_eq with before | top
    · have jl : j≤L := by omega
      rw [lower_residue jl]
      exact q _ (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,jl⟩)
    · subst j
      have aHalf := q L (mem_Icc.mpr ⟨len,le_rfl⟩)
      rw [Nat.mod_eq_of_lt ha] at aHalf
      rw [Nat.mod_eq_of_lt sz,total]
      have high := Nat.mul_le_mul_left (p^L) low
      omega

theorem quiet_one {h p : ℕ} (base : p=2*h+1) : quietUnits p 1=Icc 1 h := by
  ext a
  rw [mem_quietUnits,mem_Icc,pow_one]
  constructor
  · rintro ⟨lt,unit,q⟩
    have hit := q 1 (by simp)
    rw [pow_one,Nat.mod_eq_of_lt lt] at hit
    have pos : a≠0 := fun v => unit (v ▸ dvd_zero p)
    omega
  · rintro ⟨pos,small⟩
    have low : a<p := by omega
    refine ⟨low,fun d => (by have := Nat.le_of_dvd pos d; omega),?_⟩
    intro j hj
    have eq : j=1 := by obtain ⟨_,_⟩ := mem_Icc.mp hj; omega
    rw [eq,pow_one,Nat.mod_eq_of_lt low]
    omega

private theorem unit_step {p L a b : ℕ} (len : 1≤L) :
    (¬p ∣ a+p^L*b) ↔ ¬p ∣ a := by
  have d : p ∣ p^L*b := dvd_mul_of_dvd_left (dvd_pow_self p (by omega : L≠0)) _
  exact not_congr (Nat.dvd_add_left d)

theorem quiet_card_step {h p L : ℕ} (base : p=2*h+1) (len : 1≤L) :
    (quietUnits p (L+1)).card = (quietUnits p L).card * (h+1) := by
  let M := p^L
  have pp : 0<p := by omega
  have pos : 0<M := pow_pos pp L
  have forward {a b : ℕ} (ha : a ∈ quietUnits p L) (hb : b<h+1) :
      a+M*b ∈ quietUnits p (L+1) := by
    obtain ⟨alow,unit,q⟩ := mem_quietUnits.mp ha
    have bsmall : b<p := by omega
    have step := Nat.mul_le_mul_left M (show b+1≤p by omega)
    rw [Nat.mul_add,mul_one] at step
    apply mem_quietUnits.mpr
    refine ⟨?_,(unit_step len).2 unit,(quiet_step base len alow bsmall).2 ⟨q,by omega⟩⟩
    rw [pow_succ]
    change a+M*b<M*p
    change a<M at alow
    omega
  have back {n : ℕ} (hn : n∈quietUnits p (L+1)) :
      n%M∈quietUnits p L ∧ n/M<h+1 := by
    obtain ⟨bound,unit,q⟩ := mem_quietUnits.mp hn
    rw [pow_succ] at bound
    have digit : n/M<p := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa only [Nat.mul_comm] using bound)
    have rem := Nat.mod_lt n pos
    have eq : n%M + p^L*(n/M) = n := Nat.mod_add_div n M
    have parts := (quiet_step (a:=n%M) (b:=n/M) base len rem digit).1 (by rw [eq]; exact q)
    have cop := (unit_step (p:=p) (a:=n%M) (b:=n/M) len).1 (by rw [eq]; exact unit)
    exact ⟨mem_quietUnits.mpr ⟨rem,cop,parts.1⟩,by omega⟩
  calc
    _ = ((quietUnits p L) ×ˢ (range (h+1))).card := by
      apply Finset.card_bij' (fun n _ => (n%M,n/M)) (fun ab _ => ab.1+M*ab.2)
      · intro n hn
        exact mem_product.mpr ⟨(back hn).1,mem_range.mpr (back hn).2⟩
      · intro ab hab
        exact forward (mem_product.mp hab).1 (mem_range.mp (mem_product.mp hab).2)
      · intro n _
        exact Nat.mod_add_div n M
      · rintro ⟨a,b⟩ hab
        have bound : a<M := (mem_quietUnits.mp (mem_product.mp hab).1).1
        apply Prod.ext
        · exact (Nat.add_mul_mod_self_left a M b).trans (Nat.mod_eq_of_lt bound)
        · simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt bound]
    _ = _ := by rw [card_product,card_range]

/-- In a base-(2h+1) block of L+1 digits, exactly h(h+1)^L numbers
are not divisible by the base and have no carries in any position. -/
theorem quiet_card (h L : ℕ) : (quietUnits (2*h+1) (L+1)).card = h*(h+1)^L := by
  induction L with
  | zero => rw [quiet_one rfl,Nat.card_Icc]; simp
  | succ L ih => rw [quiet_card_step rfl (by omega),ih,pow_succ,mul_assoc]

end Erdos396Cofactors

#print axioms Erdos396Cofactors.quiet_card

/-! How often a single large-prime cofactor passes the precise carry test in
Erdős 396 over a complete block of unit cofactors. -/

open Finset
namespace Erdos396Cofactors

def unitBlock (p L : ℕ) : Finset ℕ := (range (p^L)).filter fun m => ¬p ∣ m

private theorem mem_block {p L m : ℕ} : m ∈ unitBlock p L ↔ m < p^L ∧ ¬p ∣ m := by
  simp only [unitBlock,mem_filter,mem_range]

private theorem reflect_mem {p L m : ℕ} (len : 1≤L) (hm : m ∈ unitBlock p L) :
    p^L-m ∈ unitBlock p L := by
  obtain ⟨low,unit⟩ := mem_block.mp hm
  have nz : m≠0 := fun z => unit (z ▸ dvd_zero p)
  refine mem_block.mpr ⟨by omega,?_⟩
  intro d
  have e := Nat.dvd_sub (dvd_pow_self p (by omega : L≠0)) d
  rw [Nat.sub_sub_self low.le] at e
  exact unit e

private theorem complement_sum {p L m : ℕ} (hp : 3≤p) (odd : Odd p) (hm : m ∈ unitBlock p L) :
    cofactorCarries p m + cofactorCarries p (p^L-m) = L := by
  obtain ⟨lt,unit⟩ := mem_block.mp hm
  rw [cofactor_eq_digits hp lt.le, cofactor_eq_digits hp (Nat.sub_le _ _)]
  exact digits_pair (by omega) odd unit lt.le

private theorem reflect_count_le {p L : ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (len : 1≤L) (maps : ∀ m∈unitBlock p L, P m → Q (p^L-m)) :
    ((unitBlock p L).filter P).card ≤ ((unitBlock p L).filter Q).card := by
  apply Finset.card_le_card_of_injOn (fun m : ℕ => p^L-m)
  · intro m hm
    obtain ⟨inside,hit⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨reflect_mem len inside,maps m inside hit⟩
  · intro a ha b hb eq
    have alow := (mem_block.mp (mem_filter.mp ha).1).1
    have blow := (mem_block.mp (mem_filter.mp hb).1).1
    change p^L-a = p^L-b at eq
    omega

/-- The exact histogram of the official cofactor carry count is symmetric. -/
theorem histogram_symmetry {p L t : ℕ} (hp : 3≤p) (odd : Odd p) (len : 1≤L) (ht : t≤L) :
    ((unitBlock p L).filter fun m => cofactorCarries p m=t).card =
    ((unitBlock p L).filter fun m => cofactorCarries p m=L-t).card := by
  apply le_antisymm <;> apply reflect_count_le len <;> intro m hm eq <;>
    have total := complement_sum hp odd hm <;> omega

/-- If at least 2v-1 digit positions are available, at least half of the
unit cofactors supply v carries. -/
theorem half_pass {p L v : ℕ} (hp : 3≤p) (odd : Odd p) (len : 1≤L) (enough : 2*v≤L+1) :
    (unitBlock p L).card ≤ 2*((unitBlock p L).filter fun m => v≤cofactorCarries p m).card := by
  let ok := fun m => v≤cofactorCarries p m
  have fail_le := reflect_count_le (p:=p) (P:=fun m => ¬ok m) (Q:=ok) len (by
    intro m hm h
    have total := complement_sum hp odd hm
    dsimp [ok] at *
    omega)
  have split := Finset.card_filter_add_card_filter_not (s:=unitBlock p L) ok
  change (unitBlock p L).card ≤ 2*((unitBlock p L).filter ok).card
  omega

/-- At the threshold L=2v-1 precisely half pass. -/
theorem exactly_half_pass {p L v : ℕ} (hp : 3≤p) (odd : Odd p) (len : 1≤L) (threshold : 2*v=L+1) :
    2*((unitBlock p L).filter fun m => v≤cofactorCarries p m).card = (unitBlock p L).card := by
  let ok := fun m => v≤cofactorCarries p m
  have pass_le := reflect_count_le (p:=p) (P:=ok) (Q:=fun m => ¬ok m) len (by
    intro m hm h
    have total := complement_sum hp odd hm
    dsimp [ok] at *
    omega)
  have other := half_pass hp odd len threshold.le
  have split := Finset.card_filter_add_card_filter_not (s:=unitBlock p L) ok
  change 2*((unitBlock p L).filter ok).card = (unitBlock p L).card
  change (unitBlock p L).card ≤ 2*((unitBlock p L).filter ok).card at other
  omega

end Erdos396Cofactors

#print axioms Erdos396Cofactors.histogram_symmetry
#print axioms Erdos396Cofactors.half_pass
#print axioms Erdos396Cofactors.exactly_half_pass

open Finset
namespace Erdos396Cofactors

theorem quiet_iff_count_zero {p L m : ℕ} (hp : 3≤p) (bound : m≤p^L) :
    Quiet p L m ↔ cofactorCarries p m=0 := by
  rw [cofactor_eq_digits hp bound]
  simp only [Quiet,digits,card_eq_zero,filter_eq_empty_iff,not_le]

/-- In a full (L+1)-digit block in odd base 2h+1, the exact failure count
for exponent one is h*(h+1)^L. -/
theorem count_zero {h : ℕ} (pos : 1≤h) (L : ℕ) :
    ((unitBlock (2*h+1) (L+1)).filter fun m => cofactorCarries (2*h+1) m=0).card = h*(h+1)^L := by
  let p := 2*h+1
  have hp : 3≤p := by dsimp [p]; omega
  have sets : ((unitBlock p (L+1)).filter fun m => cofactorCarries p m=0) = quietUnits p (L+1) := by
    ext m
    simp only [mem_filter,unitBlock,mem_range,mem_quietUnits]
    constructor
    · rintro ⟨⟨bound,unit⟩,zero⟩
      exact ⟨bound,unit,(quiet_iff_count_zero hp bound.le).2 zero⟩
    · rintro ⟨bound,unit,q⟩
      exact ⟨⟨bound,unit⟩,(quiet_iff_count_zero hp bound.le).1 q⟩
  change ((unitBlock p (L+1)).filter fun m => cofactorCarries p m=0).card = _
  rw [sets]
  exact quiet_card h L

/-- The same count also gives the precise number of cofactors attaining all
L+1 carries. -/
theorem count_all {h : ℕ} (pos : 1≤h) (L : ℕ) :
    ((unitBlock (2*h+1) (L+1)).filter fun m => cofactorCarries (2*h+1) m=L+1).card = h*(h+1)^L := by
  have sym := histogram_symmetry (p:=2*h+1) (L:=L+1) (t:=0) (by omega) ⟨h,rfl⟩ (by omega) (by omega)
  rw [Nat.sub_zero] at sym
  exact sym.symm.trans (count_zero pos L)

end Erdos396Cofactors

#print axioms Erdos396Cofactors.count_zero
#print axioms Erdos396Cofactors.count_all

/-! Exact size of the one-prime sieve for every offset in a window. The sieve
requires each hit to be simple and to have at least one cofactor carry among
the recorded positions. -/

open Finset
namespace Erdos396Cofactors

def excludedWords (p D : ℕ) : Finset ℕ :=
  ((range (p^D)).filter (fun m => p ∣ m)) ∪ quietUnits p D

theorem mem_excludedWords {p D m : ℕ} (hp : 3≤p) :
    m ∈ excludedWords p D ↔ m < p^D ∧ (p ∣ m ∨ cofactorCarries p m=0) := by
  simp only [excludedWords,mem_union,mem_filter,mem_range,mem_quietUnits]
  constructor
  · rintro (⟨b,d⟩ | ⟨b,_,q⟩)
    · exact ⟨b,Or.inl d⟩
    · exact ⟨b,Or.inr ((quiet_iff_count_zero hp b.le).1 q)⟩
  · rintro ⟨b,h⟩
    by_cases d : p ∣ m
    · exact Or.inl ⟨b,d⟩
    · exact Or.inr ⟨b,d,(quiet_iff_count_zero hp b.le).2 (h.resolve_left d)⟩

private theorem multiples_count {p : ℕ} (pos : 0<p) (L : ℕ) :
    ((range (p^(L+1))).filter fun m => p ∣ m).card = p^L := by
  have eq : ((range (p^(L+1))).filter fun m => p ∣ m) = (range (p^L)).image (fun q => q*p) := by
    ext m
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨bound,⟨q,rfl⟩⟩
      rw [pow_succ,Nat.mul_comm p q] at bound
      exact ⟨q,(Nat.mul_lt_mul_right pos).mp bound,Nat.mul_comm q p⟩
    · rintro ⟨q,small,rfl⟩
      rw [pow_succ]
      exact ⟨(Nat.mul_lt_mul_right pos).mpr small,dvd_mul_left p q⟩
  rw [eq,card_image_of_injective _ (fun _ _ h => Nat.mul_right_cancel pos h),card_range]

theorem excluded_words_card {h : ℕ} (pos : 1≤h) (L : ℕ) :
    (excludedWords (2*h+1) (L+1)).card = (2*h+1)^L + h*(h+1)^L := by
  unfold excludedWords
  rw [card_union_of_disjoint,multiples_count (by omega),quiet_card]
  apply Finset.disjoint_left.mpr
  intro m ha hb
  exact (mem_quietUnits.mp hb).2.1 (mem_filter.mp ha).2

def excludedWindow (p k D : ℕ) : Finset ℕ :=
  (((range (k+1)) ×ˢ (excludedWords p D)).image fun im => im.1 + p*im.2)

private theorem decode {p i m : ℕ} (small : i<p) :
    (i+p*m)%p=i ∧ (i+p*m)/p=m := by
  constructor
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  · simp [Nat.add_mul_div_left _ _ (by omega : 0<p),Nat.div_eq_of_lt small]

/-- The only offset hit by p is the low digit, and deleting that digit gives
the exact word tested by the sieve. -/
theorem mem_excludedWindow {p k D n : ℕ} (large : k<p) :
    n ∈ excludedWindow p k D ↔ n%p ≤ k ∧ n/p ∈ excludedWords p D := by
  constructor
  · intro h
    obtain ⟨⟨i,m⟩,member,eq⟩ := mem_image.mp h
    change i+p*m=n at eq
    obtain ⟨ii,mm⟩ := mem_product.mp member
    have ik := mem_range.mp ii
    have d := decode (m:=m) (show i<p by omega)
    rw [← eq,d.1,d.2]
    exact ⟨by omega,mm⟩
  · rintro ⟨low,h⟩
    exact mem_image.mpr ⟨(n%p,n/p),mem_product.mpr ⟨mem_range.mpr (by omega),h⟩,Nat.mod_add_div n p⟩

/-- For base p=2h+1, an entire window of k+1 offsets rejects exactly
(k+1) * (p^L + h*(h+1)^L) classes modulo p^(L+2). The p^L term counts
non-simple hits. The other term counts unit cofactors with zero carries. -/
theorem excluded_window_card {h k : ℕ} (pos : 1≤h) (large : k<2*h+1) (L : ℕ) :
    (excludedWindow (2*h+1) k (L+1)).card = (k+1)*((2*h+1)^L + h*(h+1)^L) := by
  let p := 2*h+1
  let S := (range (k+1)) ×ˢ (excludedWords p (L+1))
  have inj : (S : Set (ℕ × ℕ)).InjOn (fun im => im.1+p*im.2) := by
    rintro ⟨i,m⟩ h₁ ⟨j,n⟩ h₂ eq
    have ilow := mem_range.mp (mem_product.mp h₁).1
    have jlow := mem_range.mp (mem_product.mp h₂).1
    change k<p at large
    have u := decode (m:=m) (show i<p by omega)
    have v := decode (m:=n) (show j<p by omega)
    change i+p*m=j+p*n at eq
    apply Prod.ext
    · exact u.1.symm.trans ((congrArg (fun r : ℕ => r%p) eq).trans v.1)
    · exact u.2.symm.trans ((congrArg (fun r : ℕ => r/p) eq).trans v.2)
  change (S.image fun im => im.1+p*im.2).card = _
  rw [Finset.card_image_of_injOn inj]
  dsimp only [S,p]
  rw [card_product,card_range,excluded_words_card pos]

end Erdos396Cofactors

#print axioms Erdos396Cofactors.excluded_window_card

open Finset
namespace Erdos396Cofactors

/-- Product rule for arbitrary finite sets of allowed residues, in the
natural-number representatives used by the cofactor test. -/
theorem crt_count {a b : ℕ} (cop : a.Coprime b) (pa : 0<a) (pb : 0<b)
    (A B : Finset ℕ) (sa : A ⊆ range a) (sb : B ⊆ range b) :
    ((range (a*b)).filter fun n => n%a ∈ A ∧ n%b ∈ B).card = A.card*B.card := by
  have residue {x y : ℕ} (lx : x<a) (ly : y<b) :
      (Nat.chineseRemainder cop x y).val%a=x ∧ (Nat.chineseRemainder cop x y).val%b=y := by
    obtain ⟨u,v⟩ := (Nat.chineseRemainder cop x y).prop
    change (Nat.chineseRemainder cop x y).val%a = x%a at u
    change (Nat.chineseRemainder cop x y).val%b = y%b at v
    exact ⟨u.trans (Nat.mod_eq_of_lt lx),v.trans (Nat.mod_eq_of_lt ly)⟩
  rw [← card_product]
  apply Finset.card_bij' (fun n _ => (n%a,n%b)) (fun xy _ => (Nat.chineseRemainder cop xy.1 xy.2).val)
  · intro n hn
    exact mem_product.mpr (mem_filter.mp hn).2
  · rintro ⟨x,y⟩ hxy
    obtain ⟨xm,ym⟩ := mem_product.mp hxy
    obtain ⟨hx,hy⟩ := residue (mem_range.mp (sa xm)) (mem_range.mp (sb ym))
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul cop x y pa.ne' pb.ne'),?_⟩
    change (Nat.chineseRemainder cop x y).val%a ∈ A ∧ (Nat.chineseRemainder cop x y).val%b ∈ B
    rw [hx,hy]
    exact ⟨xm,ym⟩
  · intro n hn
    have eq : n ≡ Nat.chineseRemainder cop (n%a) (n%b) [MOD a*b] :=
      Nat.chineseRemainder_modEq_unique cop (by simp [Nat.ModEq]) (by simp [Nat.ModEq])
    have low := mem_range.mp (mem_filter.mp hn).1
    have clow := Nat.chineseRemainder_lt_mul cop (n%a) (n%b) pa.ne' pb.ne'
    change n%(a*b)=(Nat.chineseRemainder cop (n%a) (n%b)).val%(a*b) at eq
    exact (Nat.mod_eq_of_lt clow).symm.trans (eq.symm.trans (Nat.mod_eq_of_lt low))
  · rintro ⟨x,y⟩ hxy
    obtain ⟨xm,ym⟩ := mem_product.mp hxy
    obtain ⟨hx,hy⟩ := residue (mem_range.mp (sa xm)) (mem_range.mp (sb ym))
    exact Prod.ext hx hy

def allowedWindow (p k D : ℕ) := range (p^(D+1)) \ excludedWindow p k D

theorem allowed_window_card {h k : ℕ} (pos : 1≤h) (large : k<2*h+1) (L : ℕ) :
    (allowedWindow (2*h+1) k (L+1)).card =
    (2*h+1)^(L+2) - (k+1)*((2*h+1)^L + h*(h+1)^L) := by
  let p := 2*h+1
  have sub : excludedWindow p k (L+1) ⊆ range (p^((L+1)+1)) := by
    intro n hn
    have hit := (mem_excludedWindow large).1 hn
    have j := ((mem_excludedWords (by dsimp [p]; omega : 3≤p)).1 hit.2).1
    have low := (Nat.div_lt_iff_lt_mul (by dsimp [p]; omega : 0<p)).mp j
    rw [pow_succ]
    exact mem_range.mpr low
  unfold allowedWindow
  rw [card_sdiff_of_subset sub,card_range,excluded_window_card pos large]

end Erdos396Cofactors

#print axioms Erdos396Cofactors.crt_count
#print axioms Erdos396Cofactors.allowed_window_card

open Finset
namespace Erdos396Cofactors

private theorem truncated_shift {p i m D : ℕ} (small : i<p) :
    (i+p*m)%p^(D+1) = i+p*(m%p^D) := by
  let M := p^D
  have ppos : 0<p := by omega
  have rem := Nat.mod_lt m (pow_pos ppos D)
  change m%M<M at rem
  have low : i+p*(m%M)<M*p := by
    have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt rem)
    rw [Nat.mul_succ] at h
    rw [Nat.mul_comm M p]
    omega
  have eq : i+p*m = (i+p*(m%M)) + (M*p)*(m/M) := by
    calc
      _ = i+p*(m%M + M*(m/M)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [pow_succ]
  change (i+p*m)%(M*p) = i+p*(m%M)
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]

private theorem lift_carry {p D m : ℕ} (hp : 3≤p) (hit : 0<cofactorCarries p (m%p^D)) :
    0<cofactorCarries p m := by
  have low := Nat.mod_lt m (pow_pos (by omega : 0<p) D)
  rw [cofactor_eq_digits hp low.le] at hit
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hit
  obtain ⟨jl,carry⟩ := mem_filter.mp hj
  obtain ⟨pos,bound⟩ := mem_Icc.mp jl
  rw [Nat.mod_mod_of_dvd m (pow_dvd_pow p bound)] at carry
  have large : j<p^j := Nat.lt_pow_self (by omega)
  have rem := Nat.mod_le m (p^j)
  exact Finset.card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨pos,by omega⟩,carry⟩⟩

/-- For any natural n=i+p*m, a passing residue forces a simple p-hit and
at least one carry in the actual, possibly much larger cofactor m. -/
theorem allowed_simple_hit {p k i m D : ℕ} (hp : 3≤p) (large : k<p) (offset : i≤k) (len : 1≤D)
    (pass : (i+p*m)%p^(D+1) ∈ allowedWindow p k D) : ¬p ∣ m ∧ 0<cofactorCarries p m := by
  have small : i<p := lt_of_le_of_lt offset large
  have outside := (mem_sdiff.mp pass).2
  have word : m%p^D ∉ excludedWords p D := by
    intro bad
    apply outside
    rw [truncated_shift small,mem_excludedWindow large]
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,Nat.add_mul_div_left _ _ (by omega : 0<p),
      Nat.div_eq_of_lt small,offset,bad]
  have low := Nat.mod_lt m (pow_pos (by omega : 0<p) D)
  have h : ¬ (p ∣ m%p^D ∨ cofactorCarries p (m%p^D)=0) :=
    fun h => word ((mem_excludedWords hp).2 ⟨low,h⟩)
  refine ⟨fun d => h (Or.inl ((Nat.dvd_mod_iff (dvd_pow_self p (by omega : D≠0))).2 d)),?_⟩
  exact lift_carry hp (Nat.pos_of_ne_zero (fun z => h (Or.inr z)))

/-- A passing residue is sufficient simultaneously for every offset at this
prime, with exactly the valuation and cofactor in the third clause of H2. -/
theorem window_criterion {p k i n D : ℕ} (prime : p.Prime) (hp : 3≤p) (large : k<p)
    (offset : i≤k) (lower : k<n) (len : 1≤D) (pass : n%p^(D+1) ∈ allowedWindow p k D)
    (hit : p ∣ n-i) : padicValNat p (n-i) ≤ cofactorCarries p ((n-i)/p^padicValNat p (n-i)) := by
  obtain ⟨m,e⟩ := hit
  have n_eq : n=i+p*m := by omega
  have s := allowed_simple_hit hp large offset len (m:=m) (by rwa [← n_eq])
  have mv : m≠0 := fun z => s.1 (z ▸ dvd_zero p)
  letI : Fact p.Prime := ⟨prime⟩
  have val : padicValNat p (p*m)=1 := by
    rw [padicValNat.mul prime.ne_zero mv,padicValNat_self,padicValNat.eq_zero_of_not_dvd s.1,add_zero]
  rw [e,val,pow_one,Nat.mul_div_cancel_left m prime.pos]
  exact s.2

end Erdos396Cofactors

#print axioms Erdos396Cofactors.allowed_simple_hit
#print axioms Erdos396Cofactors.window_criterion
