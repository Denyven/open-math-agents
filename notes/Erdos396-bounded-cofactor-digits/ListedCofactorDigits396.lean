import AdaptiveCofactorWindow396
import FiniteCofactorDigits396

/-! #44700 and #47268 used high base-p digits for general radical
windows. On the shortened simple-prime screen the prime list and the
number of digits per prime both have an explicit bound. -/

open Finset
open scoped Classical
namespace ListedCofactorDigits396
open AdaptiveCofactor396

/-- Each listed prime uses a single quotient determined by the endpoint. -/
theorem list_iff {k n X d : ℕ} (start : k<n) (top : n ≤ X) (depth : 0<d) :
    shortened k n X d ↔ ∀ p ∈ primeList k n X d,
      ∃ j<d-1, p ≤ 2*((n/p)/p^j%p) := by
  constructor
  · intro yes p listed
    obtain ⟨i,hi,inRow⟩ := mem_biUnion.mp listed
    obtain ⟨factor,large,above,simple⟩ := mem_filter.mp inRow
    have inside := mem_range.mp hi
    obtain ⟨prime,hit,_⟩ := Nat.mem_primeFactors.mp factor
    apply (FiniteCofactorDigits396.short_digits prime (by omega) (by omega) hit depth
      (top.trans_lt above)).mp
    exact yes i (by omega) p prime large above simple
  · intro tested i hi p prime large above simple
    have nonzero : n-i≠0 := by omega
    have hit : p∣n-i := (prime.dvd_iff_one_le_factorization nonzero).mpr (by omega)
    have listed : p∈primeList k n X d := mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,hit,nonzero⟩,large,above,simple⟩⟩
    exact (FiniteCofactorDigits396.short_digits prime (by omega) (by omega) hit depth
      (top.trans_lt above)).mpr (tested p listed)

/-- A worst-case count after the prime factors of the window entries are supplied. -/
theorem digit_budget {k n X d : ℕ} (start : k<n) (top : n ≤ X) (depth : 0<d) :
    (primeList k n X d).card*(d-1) ≤ (k+1)*(d-1)^2 := by
  calc _ ≤ ((k+1)*(d-1))*(d-1) := Nat.mul_le_mul_right _ (test_count start top depth)
       _ = _ := by ring

private theorem top_simple {n i p : ℕ} (inside : i<n) (prime : p.Prime)
    (hit : p∣n-i) (top : n<p^2) : (n-i).factorization p=1 := by
  have nz : n-i≠0 := by omega
  have lo := (prime.dvd_iff_one_le_factorization nz).mp hit
  by_contra neq
  have square := (prime.pow_dvd_iff_le_factorization nz).mpr
    (by omega : 2 ≤ (n-i).factorization p)
  have bound := Nat.le_of_dvd (by omega : 0<n-i) square
  omega

/-- No factorization multiplicity calculation is needed in the one-digit range. -/
theorem top_test {k n : ℕ} (start : k<n) (yes : screen k n) {i p : ℕ} (inside : i ≤ k)
    (prime : p.Prime) (large : 2*(k+1)<p) (hit : p∣n-i) (above : n<p^2) :
    p ≤ 2*(n/p) := by
  apply (FiniteCofactorDigits396.top_prime_iff prime (by omega) (by omega) hit above).mp
  exact yes i inside p prime large (top_simple (by omega) prime hit above)

/-- When the cofactor fits in one digit, the square barrier is also sufficient
for this particular prime. The offset cannot cause a rounding exception. -/
theorem top_square_iff {p n i : ℕ} (prime : p.Prime) (inside : i ≤ n) (small : 2*i<p)
    (hit : p∣n-i) (above : n<p^2) :
    p ∣ ((n-i)/p).centralBinom ↔ p^2 ≤ 2*n := by
  rw [FiniteCofactorDigits396.top_prime_iff prime inside (by omega) hit above]
  constructor
  · intro yes
    calc p^2 = p*p := pow_two _
         _ ≤ (2*(n/p))*p := Nat.mul_le_mul_right p yes
         _ = 2*((n/p)*p) := by ring
         _ ≤ 2*n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n p)
  · intro bound
    by_contra! low
    have rem := (FiniteCofactorDigits396.unique_offset inside (by omega) hit).1
    have split := Nat.mod_add_div n p
    rw [rem] at split
    have upper : 2*n < p^2 := calc
      2*n = 2*(i+p*(n/p)) := congrArg (fun z : ℕ => 2*z) split.symm
      _ = p*(2*(n/p))+2*i := by ring
      _ < p*(2*(n/p))+p := Nat.add_lt_add_left small _
      _ = p*(2*(n/p)+1) := by ring
      _ ≤ p*p := Nat.mul_le_mul_left p (by omega)
      _ = p^2 := (pow_two _).symm
    omega

/-- Above the cube root of 2n only the least digit of the cofactor can
originate a carry. This includes some cofactors having two digits. -/
theorem middle_digit_iff {p n i : ℕ} (prime : p.Prime) (inside : i ≤ n) (small : i<p)
    (hit : p∣n-i) (above : 2*n<p^3) :
    p ∣ ((n-i)/p).centralBinom ↔ p ≤ 2*((n/p)%p) := by
  have twoDigits : n/p<p^2 := (Nat.div_lt_iff_lt_mul prime.pos).mpr (by
    rw [←pow_succ]
    change n < p^3
    omega)
  have second : ¬ p ≤ 2*((n/p)/p^1%p) := by
    intro high
    have carry : p^2 ≤ 2*((n/p)%p^2) := RepeatCarry396.high_digit_carries (j:=1) high
    have cap := carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
    have noRoom : p^3 ≤ 2*n := calc
      p^3 = p^2*p := by ring
      _ ≤ (2*(n/p))*p := Nat.mul_le_mul_right p cap
      _ = 2*((n/p)*p) := by ring
      _ ≤ 2*n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n p)
    omega
  rw [(FiniteCofactorDigits396.unique_offset inside small hit).2,
    FiniteCofactorDigits396.digit_iff prime twoDigits]
  constructor
  · rintro ⟨j,hj,high⟩
    interval_cases j
    · simpa using high
    · exact (second high).elim
  · exact fun yes => ⟨0,by decide,by simpa using yes⟩

/-- Every large prime factor at a passing start is at most the square root of 2n. -/
theorem square_bound {k n : ℕ} (start : k<n) (yes : screen k n) {i p : ℕ} (inside : i ≤ k)
    (prime : p.Prime) (large : 2*(k+1)<p) (hit : p∣n-i) : p^2 ≤ 2*n := by
  by_cases above : n<p^2
  · have threshold := top_test start yes inside prime large hit above
    calc p^2 = p*p := pow_two _
         _ ≤ (2*(n/p))*p := Nat.mul_le_mul_right p threshold
         _ = 2*((n/p)*p) := by ring
         _ ≤ 2*n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n p)
  · omega

end ListedCofactorDigits396
#print axioms ListedCofactorDigits396.list_iff
#print axioms ListedCofactorDigits396.digit_budget
#print axioms ListedCofactorDigits396.top_test
#print axioms ListedCofactorDigits396.top_square_iff
#print axioms ListedCofactorDigits396.middle_digit_iff
#print axioms ListedCofactorDigits396.square_bound
