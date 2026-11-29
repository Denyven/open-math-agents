import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Reusable published lemmas for valuation demands in a descending window.
The maximal-digit-block and window estimates are from @kaleidoKurt, PR #40935.
The all-shifts square telescope and square-offset lemmas are from @physbuzz, PR #41708.
The fixed-prime carry-density proof is from @artemmaksov, PR #52639, building on
the two earlier reductions. All are reproduced under the repository's Apache license.
-/
open Finset
open scoped Classical
namespace CarryWindowValuation
theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

theorem double_bound {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm

theorem valuation_window {p : ℕ} (hp : p.Prime) (n k w : ℕ) (hw : w ≤ n)
    (no : ∀ i < w, ¬ p^k ∣ n-i) : (n.descFactorial w).factorization p ≤ w*k := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hterm : n-w ≠ 0 := by omega
    have last : (n-w).factorization p < k :=
      Nat.lt_of_not_ge (fun h => no w (by omega) ((hp.pow_dvd_iff_le_factorization hterm).mpr h))
    have prev := ih (by omega) (fun i hi => no i (by omega))
    rw [Nat.descFactorial_succ, Nat.factorization_mul hterm (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.coe_add, Pi.add_apply, Nat.succ_mul]
    omega

theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Every width-k window containing a square with base above T belongs to
an explicit exceptional set of size at most k floor(N/T). -/
theorem square_cover (N T k : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ k*(N/T) ∧ ∀ n < N, k ≤ n →
      ∀ i < k, ∀ p : ℕ, T < p → p^2 ∣ n-i → n ∈ E := by
  let run:=fun i j : ℕ => (Icc 1 (N/(T+j+1)^2)).image (fun q => i+(T+j+1)^2*q)
  let line:=fun i : ℕ => (range N).biUnion (run i)
  refine ⟨(range k).biUnion line,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ range k, (line i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range k, N/T := sum_le_sum (fun i _ => by
        calc
          (line i).card ≤ ∑ j ∈ range N, (run i j).card := card_biUnion_le
          _ ≤ ∑ j ∈ range N, N/(T+j+1)^2 := sum_le_sum (fun j _ => by
            simpa [run,Nat.card_Icc] using (card_image_le (s:=Icc 1 (N/(T+j+1)^2))
              (f:=fun q => i+(T+j+1)^2*q)))
          _ ≤ N/T := (Nat.le_add_right _ _).trans (square_telescope N T N hT))
      _ = k*(N/T) := by simp
  · intro n hn hkn i hi p hp hd
    obtain ⟨q,hq⟩:=hd
    have pi : 0 < n-i := by omega
    have hprod : 0 < p^2*q := hq ▸ pi
    have hqpos : 0 < q := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hprod
    have pp:=Nat.le_of_dvd pi (show p ∣ n-i from dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ⟨q,hq⟩)
    let j:=p-(T+1)
    have ej : T+j+1=p := by dsimp [j];omega
    have jn : j<N := by dsimp [j];omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_range.mpr jn,?_⟩⟩
    apply mem_image.mpr
    refine ⟨q,mem_Icc.mpr ⟨hqpos,?_⟩,?_⟩
    · rw [ej]
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) 2)).mpr
      rw [Nat.mul_comm,←hq]
      omega
    · rw [ej,←hq]
      omega

theorem divisor_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with last|prev
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,hd⟩:=ih prev
      exact ⟨i,by omega,hd⟩

/-- A prime larger than the window cannot divide two separate terms. A square
required by the product is therefore required by one of its terms. -/
theorem square_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (hn : w ≤ n) (hw : w < p)
    (div : p^2 ∣ n.descFactorial w) : ∃ i < w, p^2 ∣ n-i := by
  induction w with
  | zero =>
    have bad : p ∣ 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa using div)
    exact (hp.not_dvd_one bad).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at div
    by_cases h : p ∣ n-w
    · have other : ¬p ∣ n.descFactorial w := by
        intro hd
        obtain ⟨i,hi,hit⟩:=divisor_offset hp w hd
        have hsum : p ∣ (n-w)+(w-i) := by rwa [show n-w+(w-i)=n-i by omega]
        have dd:=(Nat.dvd_add_right h).mp hsum
        have := Nat.le_of_dvd (show 0 < w-i by omega) dd
        omega
      exact ⟨w,by omega,((hp.coprime_iff_not_dvd.mpr other).pow_left 2).dvd_of_dvd_mul_right div⟩
    · obtain ⟨i,hi,hit⟩:=ih (by omega) (by omega)
        (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left div)
      exact ⟨i,by omega,hit⟩

private def Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1

private theorem omitting_count {q : ℕ} (hq : 2 ≤ q) (j d : ℕ) :
    ((range (d*q^j)).filter (Omits q j)).card ≤ d*(q-1)^j := by
  induction j with
  | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
  | succ j ih =>
    let prev := (range (d*q^j)).filter (Omits q j)
    have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
        (prev ×ˢ range (q-1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
      · intro n hn
        obtain ⟨hr, missing⟩ := mem_filter.mp hn
        have nlt := mem_range.mp hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa only [pow_succ, Nat.mul_assoc] using nlt
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
            (missing (i+1) (by omega))
        · have h := missing 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h
          have := Nat.mod_lt n (show 0 < q by omega)
          change n%q < q-1
          omega
      · intro a _ b _ eq
        have e₁ : a/q=b/q := congrArg Prod.fst eq
        have e₂ : a%q=b%q := congrArg Prod.snd eq
        rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
    rw [card_product, card_range] at bound
    exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

theorem few_carries {p : ℕ} (hp : p.Prime) (T C : ℕ) (ht : T ≠ 0) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter (fun n => n.centralBinom.factorization p < T)).card ≤ N := by
  let q := p^T
  have hq : 2 ≤ q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact hp.two_le.trans (by simpa [q, pow_succ] using Nat.le_mul_of_pos_left p (Nat.pow_pos (n:=k) hp.pos))
  let j := 2*C*(q-1)+1
  have ratio : 2*C*(q-1)^j ≤ q^j := by
    have h := power_gain (q-1) (2*C*(q-1))
    rw [show q-1+1=q by omega] at h
    change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
    rw [pow_succ]
    have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) = (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
    rw [hh]
    dsimp [j]
    rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
    omega
  refine ⟨q^j, ?_⟩
  intro N hN
  let d := N/q^j + 1
  have pos : 0 < q^j := Nat.pow_pos (by omega)
  have lim : N < d*q^j := by
    have h := Nat.mod_lt N pos
    have e := Nat.mod_add_div N (q^j)
    dsimp [d]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
    omega
  have incl : (range N).filter (fun n => n.centralBinom.factorization p < T) ⊆
      (range (d*q^j)).filter (Omits q j) := by
    intro n hn
    obtain ⟨mem, low⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lim),
      fun i _ hi => (Nat.not_le_of_gt low) (maximal_block (T:=T) (j:=i) hp hi)⟩
  have count := (card_le_card incl).trans (omitting_count hq j d)
  have twice := Nat.mul_le_mul_left (2*C) count
  have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
  have dd : d*q^j ≤ N+q^j := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
  have tot := twice.trans (scale.trans dd)
  rw [Nat.mul_assoc] at tot
  exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)

end CarryWindowValuation
#print axioms CarryWindowValuation.few_carries
#print axioms CarryWindowValuation.square_offset
