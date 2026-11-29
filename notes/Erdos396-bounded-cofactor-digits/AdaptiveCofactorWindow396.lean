import PairedFixedCutoff396
import ProgressionWindow396

/-! For any anchored window, the inverse-logarithmic frequency of the
multiplicity-one cofactor screen is equivalent to that of an adaptive screen.
At a claimed loss A log(N)^e, only O((k+1)(1+e log log N)) prime tests remain.
This combines the ordinary window digit bound of the paired fixed-cutoff
work (#92232, including #53419 and #84892) with Lucas and Pomerance's shift.
The count of large factors uses the product comparison in #68912. -/

open Finset
open scoped Classical
namespace AdaptiveCofactor396

def screen (k n : ℕ) : Prop :=
  ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2*(k+1)<p → (n-i).factorization p=1 →
    p ∣ ((n-i)/p).centralBinom

def shortened (k n X d : ℕ) : Prop :=
  ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2*(k+1)<p → X<p^d → (n-i).factorization p=1 →
    p ∣ ((n-i)/p).centralBinom

theorem endpoint_test {p n i : ℕ} (prime : p.Prime) (inside : i ≤ n)
    (large : 2*i < p) (divides : p ∣ n-i) :
    p ∣ ((n-i)/p).centralBinom ↔ p ∣ n.centralBinom := by
  have peel {m : ℕ} (hit : p ∣ m) :
      p ∣ (m/p).centralBinom ↔ p ∣ m.centralBinom := by
    obtain ⟨q,rfl⟩ := hit
    let : Fact p.Prime := ⟨prime⟩
    rw [Nat.mul_div_cancel_left q prime.pos]
    have digits := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*(2*q)) (k:=p*q)
    have congruence : (p*q).centralBinom ≡ q.centralBinom [MOD p] := by
      rw [Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,
        show 2*(p*q)=p*(2*q) by ring]
      simpa [Nat.mul_div_cancel_left _ prime.pos] using digits
    exact (congruence.dvd_iff (dvd_refl p)).symm
  rw [peel divides,prime.dvd_iff_one_le_factorization (Nat.centralBinom_pos _).ne',
    prime.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne',
    ProgressionWindow396.shifted_supply prime inside large divides]

private theorem term_divides {n i p : ℕ} (dv : p ∣ n-i) :
    ∀ w : ℕ, i < w → p ∣ n.descFactorial w := by
  intro w
  induction w with
  | zero => omega
  | succ w ih =>
    intro hi
    rw [Nat.descFactorial_succ]
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ w) with h | eq
    · exact dvd_mul_of_dvd_right (ih h) _
    · subst w
      exact dvd_mul_of_dvd_left dv _

def lossDepth (k M A e N : ℕ) : ℕ :=
  4*(Nat.clog 2 (2*M*A) + e*Nat.clog 2 (Nat.log 2 (N+2)) + Nat.clog 2 (k+1))+30

/-- An exact bound at every prefix. The factor two reserves half the claimed
frequency for the original screen. The small prime contribution is fully uniform
as the depth, hence the prime threshold, varies with N. -/
theorem adaptive_loss {M k : ℕ} (wide : k+1<M) (A e N : ℕ) :
    let F := A*(Nat.log 2 (N+2))^e
    let d := lossDepth k M A e N
    2*F*((range N).filter (fun t =>
      shortened k (M*(t+1)-1) (M*N) d ∧ ¬screen k (M*(t+1)-1))).card ≤ N := by
  let x := Nat.log 2 (N+2)
  let F := A*x^e
  let h := Nat.clog 2 (2*M*A)+e*Nat.clog 2 x
  let d := lossDepth k M A e N
  let S := (range N).filter (fun t => shortened k (M*(t+1)-1) (M*N) d ∧ ¬screen k (M*(t+1)-1))
  let E := (range (M*N)).filter (fun n => k+1 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^d ≤ M*N ∧
    p ∣ n.descFactorial (k+1) ∧ ¬p ∣ n.centralBinom)
  have affordable : M*(2*F) ≤ 2^h := calc
    _ = (2*M*A)*x^e := by dsimp [F]; ring
    _ ≤ 2^(Nat.clog 2 (2*M*A))*(2^(Nat.clog 2 x))^e :=
      Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) _)
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) x) e)
    _ = 2^h := by simp only [h,pow_add,pow_mul']
  have cost : 2^h*E.card ≤ M*N :=
    Paired396Cofactors.central_window_exponential k h d (M*N) (le_refl _)
  have pos : 0<M := by omega
  have count : S.card ≤ E.card := by
    apply card_le_card_of_injOn (fun t : ℕ => M*t+(M-1))
    · intro t ht
      obtain ⟨inside,weak,missing⟩ := mem_filter.mp ht
      have cap := Nat.mul_le_mul_left M (show t+1 ≤ N from mem_range.mp inside)
      have npos := Nat.le_mul_of_pos_right M (by omega : 0<t+1)
      have start : k < M*(t+1)-1 := by omega
      have eq : M*(t+1)-1 = M*t+(M-1) := by rw [Nat.mul_succ]; omega
      change M*t+(M-1) ∈ E
      rw [←eq]
      change ¬ (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2*(k+1)<p →
        (M*(t+1)-1-i).factorization p=1 → p ∣ ((M*(t+1)-1-i)/p).centralBinom) at missing
      push Not at missing
      obtain ⟨i,hi,p,prime,high,simple,failed⟩ := missing
      have hit : p ∣ M*(t+1)-1-i := (prime.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
      have small : p^d ≤ M*N := by
        by_contra! big
        exact failed (weak i hi p prime high big simple)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,p,prime,small,
        term_divides hit _ (by omega),fun yes =>
          failed ((endpoint_test prime (by omega) (by omega) hit).mpr yes)⟩
    · intro x _ y _ eq
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel eq)
  change (2*F)*S.card ≤ N
  apply Nat.le_of_mul_le_mul_left _ pos
  calc M*((2*F)*S.card) = (M*(2*F))*S.card := by ring
       _ ≤ 2^h*E.card := Nat.mul_le_mul affordable count
       _ ≤ _ := cost

def freq (M k : ℕ) : Prop :=
  ∃ e A : ℕ, ∀ J : ℕ, ∃ N ≥ J,
    N<(A*(Nat.log 2 (N+2))^e)*((range N).filter (fun t => screen k (M*(t+1)-1))).card

def shortFreq (M k : ℕ) : Prop :=
  ∃ e A : ℕ, ∀ J : ℕ, ∃ N ≥ J,
    N<(A*(Nat.log 2 (N+2))^e)*((range N).filter (fun t =>
      shortened k (M*(t+1)-1) (M*N) (lossDepth k M A e N))).card

/-- The remaining correlation question is equivalent to an adaptive test on
the large simple prime divisors alone, with the same power of the logarithm. -/
theorem frequency_equiv {M k : ℕ} (wide : k+1<M) : freq M k ↔ shortFreq M k := by
  constructor
  · rintro ⟨e,A,many⟩
    refine ⟨e,A,?_⟩
    intro J
    obtain ⟨N,late,count⟩ := many J
    refine ⟨N,late,count.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
    intro t ht
    obtain ⟨inside,yes⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨inside,fun i hi p prime large _ simple => yes i hi p prime large simple⟩
  · rintro ⟨e,A,many⟩
    refine ⟨e,2*A,?_⟩
    intro J
    obtain ⟨N,late,count⟩ := many J
    let d := lossDepth k M A e N
    let F := A*(Nat.log 2 (N+2))^e
    let W := (range N).filter (fun t => shortened k (M*(t+1)-1) (M*N) d)
    let G := (range N).filter (fun t => screen k (M*(t+1)-1))
    let E := (range N).filter (fun t => shortened k (M*(t+1)-1) (M*N) d ∧ ¬screen k (M*(t+1)-1))
    have cover : W ⊆ G∪E := by
      intro t ht
      obtain ⟨past,yes⟩ := mem_filter.mp ht
      by_cases strong : screen k (M*(t+1)-1)
      · exact mem_union_left _ (mem_filter.mpr ⟨past,strong⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨past,yes,strong⟩)
    have cnt := (card_le_card cover).trans (card_union_le _ _)
    change N < F*W.card at count
    have total := count.trans_le (Nat.mul_le_mul_left F cnt)
    rw [Nat.mul_add] at total
    have loss : (2*F)*E.card ≤ N := adaptive_loss wide A e N
    rw [Nat.mul_assoc] at loss
    refine ⟨N,late,?_⟩
    change N < ((2*A)*(Nat.log 2 (N+2))^e)*G.card
    calc N < 2*(F*G.card) := by omega
         _ = ((2*A)*(Nat.log 2 (N+2))^e)*G.card := by dsimp only [F]; ring

def primeList (k n X d : ℕ) : Finset ℕ :=
  (range (k+1)).biUnion (fun i => (n-i).primeFactors.filter (fun p =>
    2*(k+1)<p ∧ X<p^d ∧ (n-i).factorization p=1))

private theorem entry_count {m X d k : ℕ} (pos : 0 < m) (top : m ≤ X) (depth : 0 < d) :
    (m.primeFactors.filter (fun p => 2*(k+1)<p ∧ X<p^d ∧ m.factorization p=1)).card ≤ d-1 := by
  let S := m.primeFactors.filter (fun p => 2*(k+1)<p ∧ X<p^d ∧ m.factorization p=1)
  change S.card ≤ d-1
  by_contra! many
  obtain ⟨V,sub,size⟩ := exists_subset_card_eq (show d ≤ S.card by omega)
  have ne : V.Nonempty := card_pos.mp (by omega)
  have big : X^d < (∏ p∈V,p)^d := by
    have bound := prod_lt_prod_of_nonempty (f:=fun _ : ℕ => X) (g:=fun p : ℕ => p^d)
      (fun _ _ => pos.trans_le top) (fun p hp => (mem_filter.mp (sub hp)).2.2.1) ne
    simpa only [prod_const,size,prod_pow] using bound
  have gt := (Nat.pow_lt_pow_iff_left depth.ne').mp big
  have inc : V⊆m.primeFactors := fun p hp => (mem_filter.mp (sub hp)).1
  have dv := (prod_dvd_prod_of_subset V m.primeFactors id inc).trans (Nat.prod_primeFactors_dvd m)
  have le := Nat.le_of_dvd pos dv
  dsimp only [id_eq] at le
  omega

/-- Every shortened screen has at most (k+1)(d-1) possible distinct primes. -/
theorem test_count {k n X d : ℕ} (start : k < n) (top : n ≤ X) (depth : 0 < d) :
    (primeList k n X d).card ≤ (k+1)*(d-1) := by
  unfold primeList
  simpa only [card_range] using card_biUnion_le_card_mul (range (k+1))
    (fun i => (n-i).primeFactors.filter (fun p =>
      2*(k+1)<p ∧ X<p^d ∧ (n-i).factorization p=1)) (d-1)
    (fun i hi => entry_count (by have := mem_range.mp hi; omega) (by omega) depth)

end AdaptiveCofactor396
#print axioms AdaptiveCofactor396.adaptive_loss
#print axioms AdaptiveCofactor396.frequency_equiv
#print axioms AdaptiveCofactor396.test_count
