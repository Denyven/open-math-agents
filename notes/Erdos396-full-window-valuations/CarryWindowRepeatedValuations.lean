import CarryWindowValuationBase

/-! For every fixed backwards window the extra demand from repeated prime factors
produces an exceptional set of upper natural density zero. -/
open Finset
open scoped Classical
namespace CarryWindowValuation

def Thin (P : ℕ → Prop) : Prop :=
  ∀ C : ℕ, ∃ L : ℕ, ∀ N≥L, C*((range N).filter P).card≤N

theorem same_filter_bound {P : ℕ→Prop} {d₁ d₂ : DecidablePred P} {C N : ℕ}
    (h : C*(@Finset.filter ℕ P d₁ (range N)).card≤N) :
    C*(@Finset.filter ℕ P d₂ (range N)).card≤N := by
  have eq : d₁=d₂ := Subsingleton.elim _ _
  cases eq
  exact h

theorem thin_union {P Q R : ℕ→Prop} (split : ∀ n, R n → P n ∨ Q n)
    (left : Thin P) (right : Thin Q) : Thin R := by
  intro C
  obtain ⟨L,a⟩ := left (2*C)
  obtain ⟨J,b⟩ := right (2*C)
  refine ⟨max L J,?_⟩
  intro N hn
  have cover : (range N).filter R ⊆ (range N).filter P ∪ (range N).filter Q := by
    intro n h
    obtain ⟨m,r⟩ := mem_filter.mp h
    rcases split n r with p | q
    · exact mem_union_left _ (mem_filter.mpr ⟨m,p⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨m,q⟩)
  exact double_bound ((card_le_card cover).trans (card_union_le _ _)) (a N (by omega)) (b N (by omega))

/-- Count an arbitrary high prime power in any of the positive window entries. -/
theorem window_multiples (w q N : ℕ) :
    ((range N).filter (fun n => w≤n ∧ ∃ i<w, q∣n-i)).card≤w*(N/q) := by
  let A := (range (N+1)).filter (fun m : ℕ => m≠0 ∧ q∣m)
  have size : A.card=N/q := Nat.card_multiples' N q
  have cover : (range N).filter (fun n => w≤n ∧ ∃ i<w, q∣n-i) ⊆
      ((range w) ×ˢ A).image (fun z : ℕ×ℕ => z.1+z.2) := by
    intro n h
    obtain ⟨inside,low,i,hi,divides⟩ := mem_filter.mp h
    have lim := mem_range.mp inside
    apply mem_image.mpr
    refine ⟨(i,n-i),mem_product.mpr ⟨mem_range.mpr hi,mem_filter.mpr
      ⟨mem_range.mpr (by omega),by omega,divides⟩⟩,?_⟩
    change i+(n-i)=n
    omega
  simpa only [card_product,card_range,size] using (card_le_card cover).trans card_image_le

theorem fixed_window_deficit (w p : ℕ) (hw : 0<w) :
    Thin (fun n => w≤n ∧ n.centralBinom.factorization p<(n.descFactorial w).factorization p) := by
  intro C
  by_cases prime : p.Prime
  · let K := 2*C*w+1
    let q := p^K
    have cap : 2*C*w≤q := calc
      _ ≤ K := by dsimp [K]; omega
      _ ≤ 2^K := K.lt_two_pow_self.le
      _ ≤ q := Nat.pow_le_pow_left prime.two_le K
    have pos : 0<K := Nat.succ_pos _
    obtain ⟨L,small⟩ := few_carries prime (w*K) (2*C) (Nat.mul_pos hw pos).ne'
    refine ⟨L,?_⟩
    intro N hN
    let H := (range N).filter (fun n => w≤n ∧ ∃ i<w, q∣n-i)
    let F := (range N).filter (fun n => n.centralBinom.factorization p<w*K)
    have cost : 2*C*H.card≤N := calc
      _ ≤ (2*C)*(w*(N/q)) := Nat.mul_le_mul_left _ (window_multiples w q N)
      _ = (2*C*w)*(N/q) := by ring
      _ ≤ q*(N/q) := Nat.mul_le_mul_right _ cap
      _ ≤ N := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self N q
    have cover : (range N).filter (fun n => w≤n ∧
        n.centralBinom.factorization p<(n.descFactorial w).factorization p) ⊆ H∪F := by
      intro n h
      obtain ⟨mem,start,fail⟩ := mem_filter.mp h
      by_cases multipleHit : ∃ i<w, q∣n-i
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,start,multipleHit⟩)
      · have bound := valuation_window prime n K w start (fun i hi d => multipleHit ⟨i,hi,d⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem,fail.trans_le bound⟩)
    have fcost : 2*C*F.card≤N := by
      dsimp only [F]
      exact same_filter_bound (small N hN)
    exact same_filter_bound (double_bound ((card_le_card cover).trans (card_union_le _ _)) cost fcost)
  · refine ⟨0,fun N _ => ?_⟩
    have empty : (range N).filter (fun n => w≤n ∧
        n.centralBinom.factorization p<(n.descFactorial w).factorization p)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n h
      have low := (mem_filter.mp h).2.2
      rw [Nat.factorization_eq_zero_of_not_prime (n.descFactorial w) prime] at low
      exact Nat.not_lt_zero _ low
    have z : C*((range N).filter (fun n => w≤n ∧
        n.centralBinom.factorization p<(n.descFactorial w).factorization p)).card≤N := by
      rw [empty]; simp
    exact same_filter_bound z

theorem finite_window_deficit (w : ℕ) (hw : 0<w) (b : ℕ) :
    Thin (fun n => w≤n ∧ ∃ p<b,
      n.centralBinom.factorization p<(n.descFactorial w).factorization p) := by
  induction b with
  | zero =>
    intro C
    exact ⟨0,by simp⟩
  | succ b ih =>
    apply thin_union (P:=fun n => w≤n ∧ ∃ p<b,
      n.centralBinom.factorization p<(n.descFactorial w).factorization p)
      (Q:=fun n => w≤n ∧ n.centralBinom.factorization b<(n.descFactorial w).factorization b)
      _ ih (fixed_window_deficit w b hw)
    rintro n ⟨wn,p,hp,fail⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with h | rfl
    · exact Or.inl ⟨wn,p,h,fail⟩
    · exact Or.inr ⟨wn,fail⟩

/-- A deficient prime which already divides the central binomial has density-zero cost
for a window of any fixed positive width, with no bound on the prime. -/
theorem repeated_window_deficit (w : ℕ) (hw : 0<w) :
    Thin (fun n => w≤n ∧ ∃ p : ℕ, p.Prime ∧ p∣n.centralBinom ∧
      n.centralBinom.factorization p<(n.descFactorial w).factorization p) := by
  intro C
  let B := 2*C*w+w+1
  have bp : 0<B := Nat.succ_pos _
  have bw : w≤B := by dsimp [B]; omega
  have cap : 2*C*w≤B := by dsimp [B]; omega
  obtain ⟨L,small⟩ := finite_window_deficit w hw (B+1) (2*C)
  refine ⟨L,?_⟩
  intro N hn
  obtain ⟨E,card,hitSquare⟩ := square_cover N B w bp
  let F := (range N).filter (fun n => w≤n ∧ ∃ p<B+1,
    n.centralBinom.factorization p<(n.descFactorial w).factorization p)
  have large : 2*C*E.card≤N := calc
    _ ≤ (2*C)*(w*(N/B)) := Nat.mul_le_mul_left _ card
    _ = (2*C*w)*(N/B) := by ring
    _ ≤ B*(N/B) := Nat.mul_le_mul_right _ cap
    _ ≤ N := by simpa only [Nat.mul_comm B] using Nat.div_mul_le_self N B
  have cover : (range N).filter (fun n => w≤n ∧ ∃ p : ℕ, p.Prime ∧ p∣n.centralBinom ∧
      n.centralBinom.factorization p<(n.descFactorial w).factorization p) ⊆ F∪E := by
    intro n h
    obtain ⟨inside,start,p,pr,sup,fail⟩ := mem_filter.mp h
    by_cases cut : p≤B
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,start,p,by omega,fail⟩)
    · have one := pr.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' sup
      have sq := (pr.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr start).ne').mpr
        (show 2≤(n.descFactorial w).factorization p by omega)
      obtain ⟨i,hi,divides⟩ := square_offset pr w start (by omega) sq
      exact mem_union_right _ (hitSquare n (mem_range.mp inside) start i hi p (by omega) divides)
  have fcost : 2*C*F.card≤N := by
    dsimp only [F]
    exact same_filter_bound (small N hn)
  exact same_filter_bound (double_bound ((card_le_card cover).trans (card_union_le _ _)) fcost large)

end CarryWindowValuation
#print axioms CarryWindowValuation.repeated_window_deficit
