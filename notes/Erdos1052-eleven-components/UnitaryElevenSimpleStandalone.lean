import FormalConjectures.ErdosProblems.«1052»
import Mathlib

/-! If a unitary-perfect natural number has exactly eleven distinct prime
factors, 3 and 7 both have exponent one. The proof uses an Euler-product
identity from @Salofe, a dyadic valuation argument following Mikko Nyman,
and parity-of-exponent valuations from @rodolfoquint. The finite verification
and its ordered-component bounds are by @Denyven. -/

/- The odd prime support forced by a reduced unitary divisor ratio. -/

open Finset

namespace UnitaryComponentBounds

theorem forced_support {D N a : ℕ} {U : Finset ℕ} {e : ℕ → ℕ}
    (reduced : D.Coprime N) (primes : ∀ q ∈ U, q.Prime)
    (balance : D ∣ N * (2^a * ∏ q ∈ U, q^(e q))) :
    D.primeFactors.erase 2 ⊆ U := by
  intro p h
  have hD := Finset.mem_of_mem_erase h
  have hp := Nat.prime_of_mem_primeFactors hD
  have hn := Finset.ne_of_mem_erase h
  have hd := (Nat.dvd_of_mem_primeFactors hD).trans (reduced.dvd_of_dvd_mul_left balance)
  rcases hp.dvd_mul.mp hd with heven | hodd
  · exact (hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow heven))).elim
  · obtain ⟨q,hq,hpow⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q^(e q))).mp hodd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp (hp.dvd_of_dvd_pow hpow)
    exact heq ▸ hq

theorem forced_all {D N a : ℕ} {U : Finset ℕ} {e : ℕ → ℕ}
    (reduced : D.Coprime N) (primes : ∀ q ∈ U, q.Prime)
    (balance : D ∣ N * (2^a * ∏ q ∈ U, q^(e q)))
    (full : U.card ≤ (D.primeFactors.erase 2).card) :
    D.primeFactors.erase 2 = U :=
  Finset.eq_of_subset_of_card_le (forced_support reduced primes balance) full

/-- If the other remaining odd bases are known, every prime power in the
new shift whose base is outside that set must already divide the numerator. -/
theorem new_shift {x N a p k : ℕ} {U : Finset ℕ} {e : ℕ → ℕ}
    (hp : p.Prime) (odd : p ≠ 2) (missing : p ∉ U)
    (primes : ∀ q ∈ U, q.Prime) (power : p^k ∣ x+1)
    (balance : x+1 ∣ N * (x * (2^a * ∏ q ∈ U, q^(e q)))) : p^k ∣ N := by
  let remnant := 2^a * ∏ q ∈ U, q^(e q)
  have shift : (x+1).Coprime x := by simp
  have removeX : x+1 ∣ N * remnant := shift.dvd_of_dvd_mul_left
    (show x+1 ∣ x * (N * remnant) by simpa only [Nat.mul_left_comm] using balance)
  have cop : p.Coprime remnant := hp.coprime_iff_not_dvd.mpr (by
    intro divides
    rcases hp.dvd_mul.mp divides with heven | hodd
    · exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow heven))
    · obtain ⟨q,hq,hpow⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q^(e q))).mp hodd
      have heq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp (hp.dvd_of_dvd_pow hpow)
      exact missing (heq ▸ hq))
  exact (cop.pow_left k).dvd_of_dvd_mul_right (power.trans removeX)

end UnitaryComponentBounds

/- Bounded prime power and multiplicative shift enumeration. -/

open Finset
namespace UnitaryComponentBounds

def powersIn (bases : Finset ℕ) (lo hi : ℕ) : Finset ℕ :=
  bases.biUnion (fun p => ((Finset.Icc 1 (Nat.log p hi)).image (p^·)).filter (fun x => lo ≤ x))

theorem mem_powersIn {bases : Finset ℕ} {p e lo hi : ℕ} (base : p ∈ bases)
    (prime : p.Prime) (pos : 0 < e) (minVal : lo ≤ p^e) (maxVal : p^e ≤ hi) :
    p^e ∈ powersIn bases lo hi := by
  apply Finset.mem_biUnion.mpr
  refine ⟨p,base,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,?_,rfl⟩,minVal⟩⟩
  exact Finset.mem_Icc.mpr ⟨pos,Nat.le_log_of_pow_le prime.one_lt maxVal⟩

def admissible : List (ℕ × ℕ) → ℕ → Prop
  | [], w => w=1
  | (p,b)::rows,w => ∃ j ≤ b, ∃ t, 0<t ∧ admissible rows t ∧ w=p^j*t

def smooth : List (ℕ × ℕ) → ℕ → Finset ℕ
  | [], _ => {1}
  | (p,b)::rows, cap =>
    (Finset.range (min b (Nat.log p cap)+1)).biUnion (fun j =>
      (smooth rows (cap/p^j)).image (fun t => p^j*t))

theorem smooth_complete {rows : List (ℕ × ℕ)} {cap w : ℕ}
    (bases : ∀ z ∈ rows, 1 < z.1) (within : w ≤ cap) (fit : admissible rows w) :
    w ∈ smooth rows cap := by
  induction rows generalizing w cap with
  | nil => simpa only [admissible, smooth, Finset.mem_singleton] using fit
  | cons pair rows ih =>
    obtain ⟨p,b⟩ := pair
    obtain ⟨j,jle,t,tpos,tfit,rfl⟩ := fit
    have hp := bases (p,b) List.mem_cons_self
    have pp : 0 < p^j := pow_pos (by omega : 0<p) _
    have jlog : j ≤ Nat.log p cap := Nat.le_log_of_pow_le hp
      ((Nat.le_mul_of_pos_right (p^j) tpos).trans within)
    have rest : t ≤ cap/p^j := (Nat.le_div_iff_mul_le pp).mpr
      (by simpa only [Nat.mul_comm t] using within)
    have h := ih (fun z hz => bases z (List.mem_cons_of_mem _ hz)) rest tfit
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr ⟨t,h,rfl⟩⟩

end UnitaryComponentBounds
namespace UnitaryComponentBounds

private theorem fits_product (bases : List ℕ) (limit exp : ℕ → ℕ)
    (positive : ∀ p ∈ bases, 0 < p) (bounded : ∀ p ∈ bases, exp p ≤ limit p) :
    admissible (bases.map (fun p => (p,limit p))) ((bases.map (fun p => p^(exp p))).prod) := by
  induction bases with
  | nil => rfl
  | cons p ps ih =>
    have pos := fun q hq => positive q (List.mem_cons_of_mem p hq)
    have hb := fun q hq => bounded q (List.mem_cons_of_mem p hq)
    refine ⟨exp p,bounded _ List.mem_cons_self,_,?_,ih pos hb,rfl⟩
    apply List.prod_pos
    intro x hx
    rcases List.mem_map.mp hx with ⟨q,hq,rfl⟩
    exact pow_pos (pos q hq) _

private theorem list_product (bases : List ℕ) (f : ℕ → ℕ) (unique : bases.Nodup) :
    (bases.map f).prod = ∏ p ∈ bases.toFinset, f p := by
  induction bases with
  | nil => simp
  | cons p ps ih =>
    have hn := List.nodup_cons.mp unique
    have missing : p ∉ ps.toFinset := by simpa only [List.mem_toFinset] using hn.1
    simp only [List.map_cons,List.prod_cons,List.toFinset_cons,Finset.prod_insert missing,ih hn.2]

/-- A prime-factor support and exponent bound certify coverage by the executable
bounded product enumeration. The list of bases is explicit and computable. -/
theorem member_of_factorization {s cap : ℕ} (nz : s ≠ 0) (small : s ≤ cap)
    (bases : List ℕ) (limit : ℕ → ℕ) (unique : bases.Nodup)
    (primes : ∀ p ∈ bases, p.Prime) (support : s.primeFactors ⊆ bases.toFinset)
    (bounded : ∀ p ∈ bases, s.factorization p ≤ limit p) :
    s ∈ smooth (bases.map fun p => (p,limit p)) cap := by
  have rebuild : (bases.map (fun p => p^(s.factorization p))).prod = s := by
    calc
      _ = ∏ p ∈ bases.toFinset, p^(s.factorization p) := list_product bases _ unique
      _ = ∏ p ∈ s.primeFactors, p^(s.factorization p) := by
        apply (Finset.prod_subset support ?_).symm
        intro p _ absent
        have ha : p ∉ s.factorization.support := by simpa only [Nat.support_factorization] using absent
        simp only [Finsupp.notMem_support_iff.mp ha,pow_zero]
      _ = s := (Nat.prod_primeFactors_pow_factorization nz).symm
  apply smooth_complete (fun z mem => ?_) small
  · rw [←rebuild]
    exact fits_product bases limit s.factorization (fun p hp => (primes p hp).pos) bounded
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact (primes p hp).one_lt

end UnitaryComponentBounds

namespace UnitaryComponentBounds

def shiftLimit (N cap : ℕ) (forced : Finset ℕ) (p : ℕ) : ℕ :=
  if p=2 ∨ p ∈ forced then Nat.log p cap else N.factorization p

/-- If every odd base after x is forced, this list enumerates every possible
value of x+1 up to the supplied cap. It retains full prime multiplicities. -/
theorem actual_shift_member {x N cap a : ℕ} {forced : Finset ℕ} {e : ℕ → ℕ}
    (posN : N ≠ 0) (small : x+1 ≤ cap) (primes : ∀ q ∈ forced, q.Prime)
    (balance : x+1 ∣ N * (x * (2^a * ∏ q ∈ forced, q^(e q))))
    (bases : List ℕ) (unique : bases.Nodup)
    (values : bases.toFinset = insert 2 (forced ∪ N.primeFactors)) :
    x+1 ∈ smooth (bases.map fun p => (p,shiftLimit N cap forced p)) cap := by
  have hpall : ∀ p ∈ bases, p.Prime := by
    intro p mem
    have h : p ∈ bases.toFinset := List.mem_toFinset.mpr mem
    rw [values, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Nat.prime_two
    · exact primes _ h
    · exact Nat.prime_of_mem_primeFactors h
  apply member_of_factorization (Nat.succ_ne_zero _) small bases _ unique hpall
  · intro p mem
    have hp := Nat.prime_of_mem_primeFactors mem
    rw [values,Finset.mem_insert,Finset.mem_union]
    by_cases two : p=2
    · exact Or.inl two
    by_cases inside : p ∈ forced
    · exact Or.inr (Or.inl inside)
    have pow : p^1 ∣ x+1 := by simpa only [pow_one] using Nat.dvd_of_mem_primeFactors mem
    have dv := new_shift hp two inside primes pow balance
    exact Or.inr (Or.inr (Nat.mem_primeFactors.mpr ⟨hp,by simpa only [pow_one] using dv,posN⟩))
  · intro p mem
    have hp := hpall p mem
    have power : p^((x+1).factorization p) ∣ x+1 := Nat.ordProj_dvd _ _
    by_cases inside : p=2 ∨ p ∈ forced
    · rw [shiftLimit,if_pos inside]
      exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (Nat.succ_pos _) power).trans small)
    · rw [shiftLimit,if_neg inside]
      rcases not_or.mp inside with ⟨odd,missing⟩
      exact (hp.pow_dvd_iff_le_factorization posN).mp (new_shift hp odd missing primes power balance)

end UnitaryComponentBounds

/- Exact bounds and divisibility for the final two remaining unitary components. -/
namespace UnitaryComponentBounds

theorem last_two_equation {N D x y : ℕ} (hD : 0 < D) (hND : D < N)
    (bal : D * (x+1) * (y+1) = N * x * y) :
    D < (N-D)*x ∧ ((N-D)*x - D)*y = D*(x+1) := by
  have expanded : (N-D)*x*y = D*(x+y+1) := by
    have h : D * (x+1) * (y+1) = ((N-D)+D)*x*y := by
      simpa only [Nat.sub_add_cancel hND.le] using bal
    nlinarith only [h]
  have strict : D < (N-D)*x := by
    by_contra! bad
    have small := Nat.mul_le_mul_right y bad
    have pos : 0 < D*(x+1) := Nat.mul_pos hD (Nat.succ_pos _)
    nlinarith only [expanded,small,pos]
  refine ⟨strict,?_⟩
  rw [Nat.sub_mul,expanded,show D*(x+y+1) = D*(x+1) + D*y by ring,Nat.add_sub_cancel]
  
private theorem sorted_last_two {N D x y : ℕ} (hD : 0 < D) (hND : D < N)
    (hy : 0 < y) (hxy : x ≤ y) (bal : D*(x+1)*(y+1)=N*x*y) :
    y ≤ D*(1+3*D/(N-D)) := by
  obtain ⟨pos, product⟩ := last_two_equation hD hND bal
  have hx : (N-D)*x*y = D*(x+y+1) := by
    have h : D * (x+1) * (y+1) = ((N-D)+D)*x*y := by
      simpa only [Nat.sub_add_cancel hND.le] using bal
    nlinarith only [h]
  have h3 : ((N-D)*x)*y ≤ (3*D)*y := calc
    _ = D*(x+y+1) := hx
    _ ≤ D*(3*y) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hd : x ≤ 3*D/(N-D) := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hND)).mpr
    (by simpa only [Nat.mul_comm x] using Nat.le_of_mul_le_mul_right h3 hy)
  calc
    y ≤ ((N-D)*x-D)*y := Nat.le_mul_of_pos_left y (Nat.sub_pos_of_lt pos)
    _ = D*(x+1) := product
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem last_two_bound {N D x y : ℕ} (hD : 0 < D) (hND : D < N)
    (hx : 0 < x) (hy : 0 < y) (bal : D*(x+1)*(y+1)=N*x*y) :
    max x y ≤ D*(1+3*D/(N-D)) := by
  rcases le_total x y with le | le
  · rw [max_eq_right le]
    exact sorted_last_two hD hND hy le bal
  · rw [max_eq_left le]
    exact sorted_last_two hD hND hx le (by simpa only [Nat.mul_right_comm] using bal)

end UnitaryComponentBounds

namespace UnitaryComponentBounds

open Finset

def terminalPairs (N D aMin : ℕ) : Finset (ℕ × ℕ) :=
  let limit := D*(1+3*D/(N-D))
  let denom := fun a : ℕ => (N-D)*2^a-D
  let num := fun a : ℕ => D*(2^a+1)
  ((Finset.Icc aMin (Nat.log 2 limit)).filter (fun a =>
     0 < denom a ∧ (num a) % (denom a)=0)).image (fun a => (a,num a/denom a))

/-- Any actual final odd component is present in this finite list alongside
the exponent of the even one. Divisibility, the denominator and the bound on
the exponent are all checked using natural numbers. -/
theorem terminal_complete {N D a aMin y : ℕ}
    (hD : 0<D) (hND : D<N) (hy : 0<y) (lo : aMin≤a)
    (balance : D*(2^a+1)*(y+1)=N*2^a*y) : (a,y) ∈ terminalPairs N D aMin := by
  have eqn := last_two_equation hD hND balance
  have limited := last_two_bound hD hND (pow_pos (by decide : 0<2) _) hy balance
  have hi := Nat.le_log_of_pow_le (by decide : 1 < 2) ((le_max_left (2^a) y).trans limited)
  have pos := Nat.sub_pos_of_lt eqn.1
  have divides : (N-D)*2^a-D ∣ D*(2^a+1) := ⟨y,eqn.2.symm⟩
  apply Finset.mem_image.mpr
  refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,pos,Nat.mod_eq_zero_of_dvd divides⟩,?_⟩
  dsimp only
  rw [←eqn.2,Nat.mul_div_cancel_left _ pos]

end UnitaryComponentBounds

/- Product bounds for a finite family of unitary components. -/
open Finset
namespace UnitaryComponentBounds

theorem slope {x y : ℕ} (h : x ≤ y) : (y+1)*x ≤ (x+1)*y := by
  nlinarith only [h]

/-- Replacing individual denominators by lower bounds increases the product
of the abundancy factors (x+1)/x. Cross-multiplication also covers zero. -/
theorem family_ratio {ι : Type*} (U : Finset ι) (small big : ι → ℕ)
    (h : ∀ i ∈ U, small i ≤ big i) :
    (∏ i ∈ U, (big i+1)) * (∏ i ∈ U, small i) ≤
    (∏ i ∈ U, (small i+1)) * (∏ i ∈ U, big i) := by
  have both : (∏ i ∈ U, (big i+1)*small i) ≤ (∏ i ∈ U, (small i+1)*big i) :=
    Finset.prod_le_prod' (fun i hi => slope (h i hi))
  simpa only [Finset.prod_mul_distrib] using both

/-- In an exact reduced-ratio state, simultaneous lower bounds for all
remaining odd components and the dyadic component pass this integer test. -/
theorem necessary {ι : Type*} (U : Finset ι) (small big : ι → ℕ)
    {N D E L : ℕ} (hE : 0 < E) (positive : ∀ i ∈ U, 0 < big i)
    (lowerE : L ≤ E) (lower : ∀ i ∈ U, small i ≤ big i)
    (balance : D*((E+1)*(∏ i ∈ U, (big i+1))) = N*(E*(∏ i ∈ U, big i))) :
    N*(L*(∏ i ∈ U, small i)) ≤ D*((L+1)*(∏ i ∈ U, (small i+1))) := by
  have price := family_ratio U small big lower
  have joined := Nat.mul_le_mul (slope lowerE) price
  have scale : 0 < E*(∏ i ∈ U, big i) := Nat.mul_pos hE (Finset.prod_pos positive)
  apply Nat.le_of_mul_le_mul_right _ scale
  calc
    N*(L*(∏ i ∈ U,small i)) * (E*(∏ i ∈ U,big i)) =
      (N*(E*(∏ i ∈ U,big i))) * (L*(∏ i ∈ U,small i)) := by ring
    _ = D * (((E+1)*L) * ((∏ i ∈ U,(big i+1))*(∏ i ∈ U,small i))) := by
      rw [←balance]
      ring
    _ ≤ D * (((L+1)*E) * ((∏ i ∈ U,(small i+1))*(∏ i ∈ U,big i))) :=
      Nat.mul_le_mul_left D joined
    _ = D*((L+1)*(∏ i ∈ U,(small i+1))) * (E*(∏ i ∈ U,big i)) := by ring

end UnitaryComponentBounds

/- Transition of a reduced unitary component ratio after removing one odd component. -/

namespace UnitaryComponentBounds

theorem next_balance {N D x E P Q : ℕ} (pos : 0<D)
    (bal : D*((E+1)*((x+1)*P)) = N*(E*(x*Q))) :
    let g := (D*(x+1)).gcd (N*x)
    (D*(x+1)/g).Coprime (N*x/g) ∧
      (D*(x+1)/g)*((E+1)*P) = (N*x/g)*(E*Q) := by
  let u := D*(x+1)
  let v := N*x
  let g := u.gcd v
  have hu : 0<u := Nat.mul_pos pos (Nat.succ_pos _)
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have old : u*((E+1)*P) = v*(E*Q) := calc
    _ = D*((E+1)*((x+1)*P)) := by dsimp [u]; ring
    _ = N*(E*(x*Q)) := bal
    _ = _ := by dsimp [v]; ring
  change (u/g).Coprime (v/g) ∧ (u/g)*((E+1)*P) = (v/g)*(E*Q)
  refine ⟨Nat.coprime_div_gcd_div_gcd hg,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hg
  calc
    ((u/g)*((E+1)*P))*g = ((u/g)*g)*((E+1)*P) := by ring
    _ = u*((E+1)*P) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left u v)]
    _ = v*(E*Q) := old
    _ = ((v/g)*g)*(E*Q) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right u v)]
    _ = ((v/g)*(E*Q))*g := by ring

end UnitaryComponentBounds

/- A residual state always retains the exact prime bases and their exponents.
The executable search uses its rational numerator and denominator, lower
bound for the next odd component, product used so far, and two-adic weight. -/

open Finset
namespace UnitaryComponentSearch
open UnitaryComponentBounds

structure State where
  num : ℕ
  den : ℕ
  low : ℕ
  used : ℕ
  weight : ℕ
deriving DecidableEq, Repr

def State.next (s : State) (x : ℕ) : State :=
  let u := s.den*(x+1)
  let v := s.num*x
  let g := u.gcd v
  ⟨v/g,u/g,x+2,s.used*x,s.weight+(x+1).factorization 2⟩

structure Witness (s : State) (a : ℕ) (U : Finset ℕ) (e : ℕ → ℕ) : Prop where
  den_pos : 0 < s.den
  reduced : s.den.Coprime s.num
  even_exp : 0 < a
  used_odd : Odd s.used
  prime : ∀ p ∈ U, p.Prime
  odd : ∀ p ∈ U, p ≠ 2
  exponent : ∀ p ∈ U, 0 < e p
  lower : ∀ p ∈ U, s.low ≤ p^(e p)
  free : ∀ p ∈ U, p.Coprime s.used
  balance : s.den*((2^a+1)*(∏ p ∈ U, (p^(e p)+1))) = s.num*(2^a*(∏ p ∈ U, p^(e p)))
  weight : a+1 = s.weight + ∑ p ∈ U, (p^(e p)+1).factorization 2

def Feasible (k : ℕ) (s : State) : Prop :=
  ∃ a U e, U.card=k ∧ Witness s a U e

theorem Witness.dvd {s a U e} (w : Witness s a U e) :
    s.den ∣ s.num*(2^a*(∏ p ∈ U, p^(e p))) := ⟨_,w.balance.symm⟩

theorem Witness.used_coprime {s a U e} (w : Witness s a U e) : s.used.Coprime s.den := by
  have even : s.used.Coprime (2^a) := (Nat.coprime_two_right.mpr w.used_odd).pow_right a
  have odd : s.used.Coprime (∏ p ∈ U,p^(e p)) :=
    Nat.Coprime.prod_right (fun p hp => (w.free p hp).symm.pow_right _)
  exact Nat.Coprime.of_dvd_right (w.reduced.dvd_of_dvd_mul_left w.dvd) (even.mul_right odd)

theorem Witness.forced {s a U e} (w : Witness s a U e) : s.den.primeFactors.erase 2 ⊆ U :=
  forced_support w.reduced w.prime w.dvd

theorem Witness.positive {s a U e} (w : Witness s a U e) {p} (hp : p ∈ U) :
    0 < p^(e p) := pow_pos (w.prime p hp).pos _

theorem Witness.strict_ratio {s a U e} (w : Witness s a U e) : s.den < s.num := by
  have pos : 0 < ∏ p ∈ U,p^(e p) := Finset.prod_pos (fun _ hp => w.positive hp)
  have ratio : (∏ p ∈ U,p^(e p)) ≤ ∏ p ∈ U,(p^(e p)+1) :=
    Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
  have increased : 2^a*(∏ p ∈ U,p^(e p)) < (2^a+1)*(∏ p ∈ U,(p^(e p)+1)) := calc
    _ < (2^a+1)*(∏ p ∈ U,p^(e p)) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos
    _ ≤ _ := Nat.mul_le_mul_left _ ratio
  have h := Nat.mul_lt_mul_of_pos_left increased w.den_pos
  rw [w.balance] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem Witness.even_strict {s a U e} (w : Witness s a U e) (some : U.Nonempty) :
    s.den*(2^a+1) < s.num*2^a := by
  have inc : (∏ p ∈ U,p^(e p)) < ∏ p ∈ U,(p^(e p)+1) :=
    Finset.prod_lt_prod_of_nonempty (fun _ hp => w.positive hp) (fun _ _ => Nat.lt_succ_self _) some
  have pos : 0<s.den*(2^a+1) := Nat.mul_pos w.den_pos (Nat.succ_pos _)
  have h := Nat.mul_lt_mul_of_pos_left inc pos
  rw [Nat.mul_assoc, Nat.mul_assoc, w.balance, ←Nat.mul_assoc] at h
  rw [← Nat.mul_assoc s.num] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem Witness.weight_floor {s a U e} (w : Witness s a U e) : s.weight+U.card-1 ≤ a := by
  have count : U.card ≤ ∑ p ∈ U,(p^(e p)+1).factorization 2 := by
    calc
      _ = ∑ _p ∈ U, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp =>
        Nat.prime_two.factorization_pos_of_dvd (by omega)
          (even_iff_two_dvd.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow.add_one))
  have := w.weight
  omega

theorem Witness.next_of_min {s a U e} (w : Witness s a U e) {p} (hp : p ∈ U)
    (least : ∀ q ∈ U, p^(e p) ≤ q^(e q)) : Witness (s.next (p^(e p))) a (U.erase p) e := by
  let x := p^(e p)
  have xo : Odd x := ((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow
  have prod := Finset.mul_prod_erase U (fun q => q^(e q)) hp
  have shifted := Finset.mul_prod_erase U (fun q => q^(e q)+1) hp
  have summed := Finset.add_sum_erase U (fun q => (q^(e q)+1).factorization 2) hp
  let u := s.den*(x+1)
  let v := s.num*x
  let g := u.gcd v
  have hd : 0<u := Nat.mul_pos w.den_pos (Nat.succ_pos _)
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hd
  have old : s.den*((2^a+1)*((x+1)*(∏ q ∈ U.erase p,(q^(e q)+1)))) =
      s.num*(2^a*(x*(∏ q ∈ U.erase p,q^(e q)))) := by
    dsimp only [x]
    rw [shifted,prod,w.balance]
  have transferred := next_balance w.den_pos old
  have ex : p ∣ x := dvd_pow_self p (w.exponent p hp).ne'
  refine ⟨Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left u v)) hg,transferred.1,w.even_exp,
    w.used_odd.mul xo,?_,?_,?_,?_,?_,transferred.2,?_⟩
  · exact fun q hq => w.prime q (Finset.mem_of_mem_erase hq)
  · exact fun q hq => w.odd q (Finset.mem_of_mem_erase hq)
  · exact fun q hq => w.exponent q (Finset.mem_of_mem_erase hq)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have minq : x ≤ q^(e q) := least q mem
    have neq : x ≠ q^(e q) := by
      intro eq
      have dvd : p ∣ q^(e q) := eq ▸ ex
      exact ne ((Nat.prime_dvd_prime_iff_eq (w.prime p hp) (w.prime q mem)).mp
        ((w.prime p hp).dvd_of_dvd_pow dvd)).symm
    have qo : Odd (q^(e q)) := ((w.prime q mem).odd_of_ne_two (w.odd q mem)).pow
    obtain ⟨i,hi⟩ := xo
    obtain ⟨j,hj⟩ := qo
    change x+2 ≤ q^(e q)
    omega
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    exact (w.free q mem).mul_right (((Nat.coprime_primes (w.prime q mem) (w.prime p hp)).mpr ne).pow_right _)
  · change a+1 = s.weight+(x+1).factorization 2 + _
    have wt := w.weight
    dsimp only [x] at *
    omega

end UnitaryComponentSearch

open Finset
namespace UnitaryComponentSearch
open UnitaryComponentBounds

def expFloor (s : State) (k : ℕ) : ℕ :=
  let q := s.den / (s.num - s.den)
  max 1 (max (s.weight+k-1) (if q=0 then 0 else Nat.log 2 q+1))

def enough (s : State) (k m : ℕ) : Prop :=
  let L := 2^(expFloor s k)
  s.num*(L*m^k) ≤ s.den*((L+1)*(m+1)^k)

instance (s : State) (k m : ℕ) : Decidable (enough s k m) := by
  unfold enough
  infer_instance

theorem Witness.expFloor_le {s a U e} (w : Witness s a U e) (h : U.Nonempty) :
    expFloor s U.card ≤ a := by
  have wlt := w.even_strict h
  have sub := Nat.sub_add_cancel w.strict_ratio.le
  have lt : s.den < (s.num - s.den)*2^a := by
    nlinarith only [wlt, congrArg (fun t : ℕ => t*2^a) sub]
  have div : s.den / (s.num-s.den) < 2^a :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt w.strict_ratio)).mpr (by simpa only [mul_comm] using lt)
  unfold expFloor
  dsimp only
  apply max_le w.even_exp
  apply max_le w.weight_floor
  split
  · exact Nat.zero_le _
  · rename_i nz
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow nz div)

theorem Witness.enough {s a U e m} (w : Witness s a U e) (h : U.Nonempty)
    (low : ∀ p ∈ U, m ≤ p^(e p)) : enough s U.card m := by
  have raised : 2^(expFloor s U.card) ≤ 2^a := Nat.pow_le_pow_right (by decide) (w.expFloor_le h)
  simpa only [UnitaryComponentSearch.enough,Finset.prod_const] using
    necessary U (fun _ => m) (fun p => p^(e p)) (pow_pos (by decide : 0<2) a)
      (fun _ hp => w.positive hp) raised low w.balance

def smallTest (ps : List ℕ) (x : ℕ) : Bool :=
  ps.all fun p => decide (x%p ≠ 0 ∨ p^(Nat.log p x)=x)

theorem smallTest_pow (ps : List ℕ) (primes : ∀ q ∈ ps, q.Prime) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    smallTest ps (p^j) = true := by
  apply List.all_eq_true.mpr
  intro q mem
  apply decide_eq_true
  by_cases dvd : q ∣ p^j
  · have eq := (Nat.prime_dvd_prime_iff_eq (primes q mem) hp).mp ((primes q mem).dvd_of_dvd_pow dvd)
    subst q
    exact Or.inr (by rw [Nat.log_pow hp.one_lt])
  · exact Or.inl (fun hz => dvd (Nat.dvd_of_mod_eq_zero hz))

/-- Every genuine next component survives the arithmetic tests, and its
successor satisfies the same witness equations with one fewer component. -/
theorem next_mem_interval {s k cut} (h : Feasible (k+1) s) (hi : ¬ enough s (k+1) (cut+1))
    (ps : List ℕ) (primes : ∀ q ∈ ps, q.Prime) :
    ∃ x ∈ Finset.Icc s.low cut, Odd x ∧ x.Coprime s.used ∧ smallTest ps x=true ∧
      (s.next x).used.Coprime (s.next x).den ∧ Feasible k (s.next x) := by
  obtain ⟨a,U,e,cu,w⟩ := h
  have nonempty : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image U (fun p => p^(e p)) nonempty
  have upper : p^(e p) ≤ cut := by
    by_contra! le
    exact hi (cu ▸ w.enough nonempty (fun q hq => (Nat.succ_le_of_lt le).trans (least q hq)))
  have next := w.next_of_min hp least
  refine ⟨p^(e p), Finset.mem_Icc.mpr ⟨w.lower p hp,upper⟩,
    ((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow, (w.free p hp).pow_left _,
    smallTest_pow ps primes (w.prime p hp) _, next.used_coprime, a,U.erase p,e,?_,next⟩
  rw [Finset.card_erase_of_mem hp,cu]
  omega

theorem terminal_mem {s} (h : Feasible 1 s) :
    ∃ a x, (a,x) ∈ terminalPairs s.num s.den (max 1 s.weight) ∧
      s.low≤x ∧ Odd x ∧ x.Coprime s.used ∧ a+1=s.weight+(x+1).factorization 2 := by
  obtain ⟨a,U,e,hc,w⟩ := h
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hc
  have hp : p ∈ ({p}:Finset ℕ) := by simp
  have hw := w.weight_floor
  simp only [Finset.card_singleton,Nat.add_sub_cancel] at hw
  have bal := w.balance
  simp only [Finset.prod_singleton] at bal
  have t := terminal_complete w.den_pos w.strict_ratio (w.positive hp)
    (max_le w.even_exp hw) (by simpa only [Nat.mul_assoc] using bal)
  exact ⟨a,p^(e p),t,w.lower p hp,((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow,
    (w.free p hp).pow_left _, by simpa only [Finset.sum_singleton] using w.weight⟩

end UnitaryComponentSearch

open Finset
namespace UnitaryComponentSearch
open UnitaryComponentBounds

def admissibleNext (ps : List ℕ) (s : State) (x : ℕ) : Bool :=
  decide (x%2=1 ∧ x.Coprime s.used ∧ smallTest ps x=true ∧
    (s.next x).used.Coprime (s.next x).den)

def closedTerminal (s : State) : Bool :=
  decide (∀ z ∈ terminalPairs s.num s.den (max 1 s.weight),
    ¬ (s.low ≤ z.2 ∧ z.2%2=1 ∧ z.2.Coprime s.used ∧
       z.1+1=s.weight+(z.2+1).factorization 2))

theorem closedTerminal_sound {s} (closed : closedTerminal s=true) : ¬ Feasible 1 s := by
  intro possible
  obtain ⟨a,x,mem,lo,odd,free,weight⟩ := terminal_mem possible
  exact (of_decide_eq_true closed) (a,x) mem ⟨lo,Nat.odd_iff.mp odd,free,weight⟩

/-- The witness at the next state is impossible if every admissible member
of a sound upper window passes its declared child check. -/
def closedWindow (s : State) (k cut : ℕ) (ps : List ℕ) (child : ℕ → Bool) : Bool :=
  decide (¬ enough s (k+1) (cut+1) ∧
    ∀ x ∈ Finset.Icc s.low cut, admissibleNext ps s x = true → child x = true)

theorem closedWindow_sound {s k cut ps child}
    (primes : ∀ q ∈ ps, q.Prime) (closed : closedWindow s k cut ps child=true)
    (sound : ∀ x, child x=true → ¬ Feasible k (s.next x)) : ¬ Feasible (k+1) s := by
  intro h
  have checked := of_decide_eq_true closed
  obtain ⟨x,hx,odd,free,pass,den,next⟩ := next_mem_interval h checked.1 ps primes
  have gate : admissibleNext ps s x = true := decide_eq_true ⟨Nat.odd_iff.mp odd,free,pass,den⟩
  exact sound _ (checked.2 _ hx gate) next

def smallPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47]

theorem smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by decide

end UnitaryComponentSearch

/-
# The odd prime bases of a unitary-perfect Euler product

The factorization setup also appears in the component proofs by @Salofe.
The two-adic valuation calculation follows the
merged proof of Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H2 by Mikko Nyman.
-/

open Finset

namespace OddUnitaryComponents

/- The Euler identity below is from @Salofe, open-math-agents #60352. -/
theorem upy_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upy_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upy_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upy_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upy_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upy_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upy_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upy_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upy_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upy_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upy_pf_prod n T hT
  · intro d hd
    exact upy_right_inv n hn d hd
  · intro T _
    rfl

theorem upy_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upy_sum_eq_prod n h.2, upy_sum_all n h.2, h.1]
  ring



private theorem two_mem {n : ℕ} (hn : n ≠ 0) (hcard : 2 ≤ n.primeFactors.card)
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ∈ n.primeFactors := by
  by_contra h
  have even : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have odd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
      (show p ≠ 2 by rintro rfl; exact h hp)
    simpa only [add_comm] using even_iff_two_dvd.mp (odd.pow (n := n.factorization p)).add_one
  have powDiv : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2)
      (fun p => 1 + p ^ n.factorization p) even
  have double : 2 * 2 ∣ 2 * n := (pow_dvd_pow 2 hcard).trans (balance ▸ powDiv)
  exact h (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) double, hn⟩)

/-- All variables used by a search over unchosen odd prime bases. -/
structure BaseData (n k : ℕ) (U : Finset ℕ) (e : ℕ → ℕ) (a : ℕ) : Prop where
  card : U.card = k
  exp_pos : 0 < a
  prime_data : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ 0 < e p
  ordinary : n = 2 ^ a * ∏ p ∈ U, p ^ e p
  valuation : a + 1 = ∑ p ∈ U, (p ^ e p + 1).factorization 2
  balance : (2 ^ a + 1) * ∏ p ∈ U, (p ^ e p + 1) =
    2 * (2 ^ a * ∏ p ∈ U, p ^ e p)

theorem bases_of_balance {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    (hc : n.primeFactors.card = k + 1)
    (balance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    BaseData n k (n.primeFactors.erase 2) n.factorization (n.factorization 2) := by
  classical
  let a := n.factorization 2
  let P := n.primeFactors.erase 2
  let part := fun p : ℕ => p ^ n.factorization p
  have hm : 2 ∈ n.primeFactors := two_mem hn (by omega) balance
  have h2 := Nat.mem_primeFactors.mp hm
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd hn h2.2.1
  have size : P.card = k := by rw [show P = n.primeFactors.erase 2 by rfl, card_erase_of_mem hm, hc]; omega
  have facts {p : ℕ} (hp : p ∈ P) :
      p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp mem
    exact ⟨pr,ne,pr.factorization_pos_of_dvd hn dvd⟩
  have ordinary : 2 ^ a * ∏ p ∈ P, part p = n := by
    exact (mul_prod_erase n.primeFactors part hm).trans (Nat.prod_primeFactors_pow_factorization hn).symm
  have shifted : (2^a+1) * ∏ p ∈ P, (part p+1) = 2*n := by
    simpa only [P,part,a,Nat.add_comm] using
      (mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hm).trans balance
  have nodvd : ¬ 2 ∣ 2^a+1 := by
    obtain ⟨b,hb⟩ : ∃ b, a = b+1 := ⟨a-1,by omega⟩
    rw [hb,pow_succ]
    omega
  have v := congrArg (fun t : ℕ => t.factorization 2) shifted
  change ((2^a+1) * ∏ p ∈ P, (part p+1)).factorization 2 = (2*n).factorization 2 at v
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (by intros; positivity)),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_prod (by intros; positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn,Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,zero_add] at v
  refine ⟨size, ha, (fun _ hp => facts hp), ordinary.symm, ?_,
    shifted.trans (congrArg (2 * ·) ordinary.symm)⟩
  change a + 1 = ∑ p ∈ P, (part p + 1).factorization 2
  exact (Nat.add_comm a 1).trans v.symm

end OddUnitaryComponents


namespace UnitaryComponentSearch
open OddUnitaryComponents

def initial : State := ⟨2,1,3,1,0⟩

theorem witness_of_baseData {n k : ℕ}
    (b : BaseData n k (n.primeFactors.erase 2) n.factorization (n.factorization 2)) :
    Witness initial (n.factorization 2) (n.primeFactors.erase 2) n.factorization := by
  let U := n.primeFactors.erase 2
  let e := n.factorization
  have data (p) (hp : p ∈ U) := b.prime_data p hp
  refine ⟨by decide,by decide,b.exp_pos,by decide,
    (fun p hp => (data p hp).1),(fun p hp => (data p hp).2.1),
    (fun p hp => (data p hp).2.2),?_,(fun _ _ => Nat.coprime_one_right _),?_,?_⟩
  · intro p hp
    have pr := (data p hp).1
    have ne := (data p hp).2.1
    have h2 := pr.two_le
    calc
      initial.low ≤ p := by change 3 ≤ p; omega
      _ = p^1 := (pow_one _).symm
      _ ≤ p^(e p) := Nat.pow_le_pow_right pr.pos (data p hp).2.2
  · simpa only [initial,one_mul] using b.balance
  · simpa only [initial,zero_add] using b.valuation

theorem feasible_of_unitaryPerfect {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 0<k) (card : n.primeFactors.card=k+1) : Feasible k initial := by
  have b := bases_of_balance hn.2.ne' hk card (upy_formula n hn)
  exact ⟨_,_,_,b.card,witness_of_baseData b⟩

end UnitaryComponentSearch

namespace UnitaryComponentSearch

def growCut (s : State) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel+1, r => if enough s k r then growCut s k fuel (2*r) else r

def bisectCut (s : State) (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | fuel+1, l, r =>
    if r ≤ l+1 then l else
      let m := (l+r)/2
      if enough s k m then bisectCut s k fuel m r else bisectCut s k fuel l m

/-- This is a proposal only. The row verifier checks the proposed cutoff. -/
def guessCut (s : State) (k : ℕ) : ℕ :=
  let r := growCut s k 80 (s.low+1)
  bisectCut s k 88 s.low r

def closedAtEntry (s : State) (k : ℕ) : Bool :=
  decide (s.num ≤ s.den ∨ ¬ s.used.Coprime s.den ∨ ¬ enough s k s.low)

theorem closedAtEntry_sound {s k} (hk : 0<k) (closed : closedAtEntry s k=true) :
    ¬ Feasible k s := by
  rintro ⟨a,U,e,hc,w⟩
  have nonempty : U.Nonempty := Finset.card_pos.mp (hc ▸ hk)
  rcases of_decide_eq_true closed with impossible | used | floor
  · exact (Nat.not_le_of_lt w.strict_ratio) impossible
  · exact used w.used_coprime
  · exact floor (hc ▸ w.enough nonempty w.lower)

end UnitaryComponentSearch

namespace UnitaryComponentSearch

/-- Direct interval search for small subtrees. The width limit conservatively
leaves wider intervals open for the forced-prime verifier. -/
def closeSmall (width : ℕ) : ℕ → State → Bool
  | 0, _ => false
  | 1, s => closedAtEntry s 1 || closedTerminal s
  | k+2, s => closedAtEntry s (k+2) ||
      let cut := guessCut s (k+2)
      decide (cut ≤ s.low+width) && closedWindow s (k+1) cut smallPrimes
        (fun x => closeSmall width (k+1) (s.next x))

theorem closeSmall_sound (width : ℕ) : ∀ k s, closeSmall width k s=true → ¬ Feasible k s
  | 0, _, h => by contradiction
  | 1, s, h => by
      rcases Bool.or_eq_true_iff.mp h with early | terminal
      · exact closedAtEntry_sound (by decide) early
      · exact closedTerminal_sound terminal
  | k+2, s, h => by
      rcases Bool.or_eq_true_iff.mp h with early | recursive
      · exact closedAtEntry_sound (by omega) early
      · exact closedWindow_sound smallPrimes_prime (Bool.and_eq_true_iff.mp recursive).2
          (fun x => closeSmall_sound width (k+1) (s.next x))

end UnitaryComponentSearch

/- A kernel-checked cutoff for the smallest odd prime-power component. -/

namespace UnitaryComponentSearch

def onlyNext (s : State) (k width t : ℕ) : Bool :=
  let cut := guessCut s (k+1)
  decide (¬ enough s (k+1) (cut+1) ∧
    ∀ x ∈ Finset.Icc s.low cut, admissibleNext smallPrimes s x=true → x≠t →
       closeSmall width k (s.next x)=true)

theorem Witness.onlyNext_eq {s a U e k width t} (w : Witness s a U e) (card : U.card=k+1)
    (checked : onlyNext s k width t=true) {p} (hp : p ∈ U)
    (least : ∀ q ∈ U, p^(e p) ≤ q^(e q)) : p^(e p)=t := by
  by_contra ne
  have window := of_decide_eq_true checked
  have upper : p^(e p) ≤ guessCut s (k+1) := by
    by_contra! big
    have excess := w.enough (m := guessCut s (k+1)+1) ⟨p,hp⟩
      (fun q hq => (Nat.succ_le_of_lt big).trans (least q hq))
    rw [card] at excess
    exact window.1 excess
  have next := w.next_of_min hp least
  have gate : admissibleNext smallPrimes s (p^(e p))=true :=
    decide_eq_true ⟨Nat.odd_iff.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow),
      (w.free p hp).pow_left _,smallTest_pow smallPrimes smallPrimes_prime (w.prime p hp) _,next.used_coprime⟩
  apply closeSmall_sound width k _ (window.2 _ (Finset.mem_Icc.mpr ⟨w.lower p hp,upper⟩) gate ne)
  exact ⟨a,U.erase p,e,by rw [Finset.card_erase_of_mem hp,card]; omega,next⟩

theorem Witness.peel_known {s a U e k width t} (w : Witness s a U e) (card : U.card=k+1)
    (checked : onlyNext s k width t=true) (tp : t.Prime) :
    t ∈ U ∧ e t=1 ∧ Witness (s.next t) a (U.erase t) e := by
  have pos : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image U (fun p => p^(e p)) pos
  have eq := w.onlyNext_eq card checked hp least
  have divisor : p ∣ t := eq ▸ dvd_pow_self p (w.exponent p hp).ne'
  have peq := (Nat.prime_dvd_prime_iff_eq (w.prime p hp) tp).mp divisor
  subst p
  have next := w.next_of_min hp least
  rw [eq] at next
  have L := congrArg (Nat.log t) (eq.trans (pow_one t).symm)
  exact ⟨hp,by simpa only [Nat.log_pow tp.one_lt] using L,next⟩

def denominatorBases (s : State) : Finset ℕ := s.den.primeFactors.erase 2

end UnitaryComponentSearch

/-! When all remaining odd prime bases are forced, even/odd exponents leave a
short finite list of possible dyadic exponents. Test whether the seed of each
can divide the residual numerator and powers of the forced odd primes. -/

open Finset
namespace UnitaryComponentSearch
namespace SeedParity

/- The following two valuation lemmas are from @rodolfoquint, registered
commit 6d8bbed6bbe374a4aec15a0a4b7c071fdf447bf2. -/
theorem odd_power_valuation {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
  have hpn : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast hp.not_two_dvd_nat
  have hen : ¬ (2 : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast he.not_two_dvd_nat
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    simpa using (show (2 : ℤ) ∣ ((p + 1 : ℕ) : ℤ) by
      exact_mod_cast hp.add_one.two_dvd)
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsum hpn hen
  have hcast : emultiplicity (2 : ℕ) (p ^ e + 1) =
      emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    simpa [he.neg_pow] using h
  have hleft : p ^ e + 1 ≠ 0 := by omega
  have hright : p + 1 ≠ 0 := by omega
  rw [← padicValNat_eq_emultiplicity hleft,
    ← padicValNat_eq_emultiplicity hright] at hcast
  exact_mod_cast hcast

theorem even_power_valuation {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (p ^ e + 1) = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ k) ^ 2 % 4 = 1 := by
    exact_mod_cast Int.sq_mod_four_eq_one_of_odd
      (show Odd ((p ^ k : ℕ) : ℤ) by exact_mod_cast hp.pow)
  have hmod : (p ^ (k + k) + 1) % 4 = 2 := by
    rw [show k + k = k * 2 by omega, pow_mul, Nat.add_mod, hsq]
  have h0 : p ^ (k + k) + 1 ≠ 0 := by omega
  have hlo : 1 ≤ padicValNat 2 (p ^ (k + k) + 1) :=
    (padicValNat_dvd_iff_le h0).mp (by simpa using hp.pow.add_one.two_dvd)
  have hhi : ¬ 2 ≤ padicValNat 2 (p ^ (k + k) + 1) := by
    intro h
    have hd : 4 ∣ p ^ (k + k) + 1 := (padicValNat_dvd_iff_le h0).mpr h
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  omega


end SeedParity

def seedFits (s : State) (F : Finset ℕ) (a : ℕ) : Prop :=
  let Y := 2^a+1
  Y ∣ s.num * ∏ q ∈ F, q^(Y.factorization q)

instance (s : State) (F : Finset ℕ) (a : ℕ) : Decidable (seedFits s F a) := by
  unfold seedFits
  infer_instance

theorem Witness.seed_fits {s a U e} (w : Witness s a U e) : seedFits s U a := by
  let Y := 2^a+1
  have nz : Y≠0 := Nat.succ_ne_zero _
  let P := ∏ r ∈ U,r^(e r)
  have each : Y ∣ s.num*(2^a*P) := by
    rw [←w.balance]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have cop : Y.Coprime (2^a) := by simp [Y]
  rw [Nat.mul_left_comm s.num] at each
  have div : Y ∣ s.num*P := cop.dvd_of_dvd_mul_left each
  have capped : 0 < ∏ q ∈ U, q^(Y.factorization q) := Finset.prod_pos fun q hq => pow_pos (w.prime q hq).pos _
  have rhs := Nat.mul_pos (w.den_pos.trans w.strict_ratio) capped
  apply (Nat.factorization_prime_le_iff_dvd nz rhs.ne').mp
  intro q qp
  apply (qp.pow_dvd_iff_le_factorization rhs.ne').mp
  by_cases inU : q ∈ U
  · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r => r^(Y.factorization r)) inU) _
  · have others : q.Coprime P := Nat.Coprime.prod_right (fun r hr =>
      ((Nat.coprime_primes qp (w.prime r hr)).mpr (fun eq => inU (eq ▸ hr))).pow_right _)
    have small := (others.pow_left (Y.factorization q)).dvd_of_dvd_mul_right ((Nat.ordProj_dvd Y q).trans div)
    exact dvd_mul_of_dvd_left small _

def choiceExponent (w k : ℕ) (T : Finset ℕ) : ℕ :=
  w+k+(∑ p ∈ T, ((p+1).factorization 2-1))-1

theorem Witness.exponent_choices {s a U e} (w : Witness s a U e) :
    ∃ T ∈ U.powerset, a = choiceExponent s.weight U.card T := by
  let T := U.filter (fun p => Odd (e p))
  have charge (p) (hp : p ∈ U) : (p^(e p)+1).factorization 2 =
      1+(if Odd (e p) then (p+1).factorization 2-1 else 0) := by
    have odd := (w.prime p hp).odd_of_ne_two (w.odd p hp)
    have pos := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) odd.add_one.two_dvd
    by_cases he : Odd (e p)
    · have shift : (p^(e p)+1).factorization 2=(p+1).factorization 2 := calc
        _ = padicValNat 2 (p^(e p)+1) := Nat.factorization_def _ Nat.prime_two
        _ = padicValNat 2 (p+1) := SeedParity.odd_power_valuation odd he
        _ = (p+1).factorization 2 := (Nat.factorization_def _ Nat.prime_two).symm
      rw [if_pos he,shift,Nat.add_comm 1,Nat.sub_add_cancel pos]
    · have ev : Even (e p) := Nat.not_odd_iff_even.mp he
      rw [if_neg he, Nat.factorization_def _ Nat.prime_two,SeedParity.even_power_valuation odd ev]
  have total := Finset.sum_congr rfl charge
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at total
  have wt := w.weight
  refine ⟨T,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  unfold choiceExponent
  dsimp only [T]
  rw [Finset.sum_filter]
  omega

def seedCloses (s : State) (k : ℕ) : Bool :=
  let F := denominatorBases s
  decide (F.card=k ∧ ∀ T ∈ F.powerset, ¬ seedFits s F (choiceExponent s.weight k T))

theorem seedCloses_sound {s k} (closed : seedCloses s k=true) : ¬ Feasible k s := by
  rintro ⟨a,U,e,card,w⟩
  obtain ⟨full,tests⟩ := of_decide_eq_true closed
  have eq : denominatorBases s=U := Finset.eq_of_subset_of_card_le w.forced (by rw [card,full])
  obtain ⟨T,mem,pick⟩ := w.exponent_choices
  rw [eq] at tests
  rw [←card] at tests
  exact tests T mem (pick ▸ w.seed_fits)

end UnitaryComponentSearch

/-! Necessary simple factors for an eleven-prime unitary-perfect integer.
The finite window uses exact component inequalities. One wide two-component
branch is excluded by the dyadic seed with both remaining prime bases fixed. -/

open Finset
namespace UnitaryComponentSearch.Eleven
open UnitaryComponentSearch

def closeWithSeed : ℕ → State → Bool
  | 0, _ => false
  | 1, s => closedAtEntry s 1 || closedTerminal s
  | k+2, s => closedAtEntry s (k+2) ||
      let cut := guessCut s (k+2)
      if cut ≤ s.low+4096 then
        closedWindow s (k+1) cut smallPrimes (fun x => closeWithSeed (k+1) (s.next x))
      else seedCloses s (k+2)

theorem closeWithSeed_sound : ∀ k s, closeWithSeed k s=true → ¬ Feasible k s
  | 0, _, h => by contradiction
  | 1, s, h => by
      rcases Bool.or_eq_true_iff.mp h with early | terminal
      · exact closedAtEntry_sound (by decide) early
      · exact closedTerminal_sound terminal
  | k+2, s, h => by
      rcases Bool.or_eq_true_iff.mp h with early | branch
      · exact closedAtEntry_sound (by omega) early
      dsimp only at branch
      split at branch
      · exact closedWindow_sound smallPrimes_prime branch
          (fun x => closeWithSeed_sound (k+1) (s.next x))
      · exact seedCloses_sound branch

def twoChoices (s : State) (k cut t u : ℕ) (closed : State → Bool) : Bool :=
  closedWindow s k cut smallPrimes (fun x => decide (x=t ∨ x=u) || closed (s.next x))

theorem peel_eq {s a U e p t} (w : Witness s a U e) (hp : p∈U)
    (least : ∀ q∈U,p^(e p) ≤ q^(e q)) (tp : t.Prime) (eq : p^(e p)=t) :
    t∈U ∧ e t=1 ∧ Witness (s.next t) a (U.erase t) e := by
  have divisor : p ∣ t := eq ▸ dvd_pow_self p (w.exponent p hp).ne'
  have peq := (Nat.prime_dvd_prime_iff_eq (w.prime p hp) tp).mp divisor
  subst p
  have next := w.next_of_min hp least
  rw [eq] at next
  have L := congrArg (Nat.log t) (eq.trans (pow_one t).symm)
  exact ⟨hp,by simpa only [Nat.log_pow tp.one_lt] using L,next⟩

theorem peel_either {s a U e k cut t u closed} (w : Witness s a U e) (card : U.card=k+1)
    (checked : twoChoices s k cut t u closed=true) (tp : t.Prime) (up : u.Prime)
    (sound : ∀ state, closed state=true → ¬ Feasible k state) :
    (t∈U ∧ e t=1 ∧ Witness (s.next t) a (U.erase t) e) ∨
    (u∈U ∧ e u=1 ∧ Witness (s.next u) a (U.erase u) e) := by
  have pos : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,least⟩ := Finset.exists_min_image U (fun p => p^(e p)) pos
  have row := of_decide_eq_true checked
  have top : p^(e p) ≤ cut := by
    by_contra! big
    have excess := w.enough (m:=cut+1) pos
      (fun q hq => (Nat.succ_le_of_lt big).trans (least q hq))
    rw [card] at excess
    exact row.1 excess
  have next := w.next_of_min hp least
  have gate : admissibleNext smallPrimes s (p^(e p))=true := decide_eq_true
    ⟨Nat.odd_iff.mp (((w.prime p hp).odd_of_ne_two (w.odd p hp)).pow),
      (w.free p hp).pow_left _,smallTest_pow smallPrimes smallPrimes_prime (w.prime p hp) _,next.used_coprime⟩
  have c := row.2 _ (Finset.mem_Icc.mpr ⟨w.lower p hp,top⟩) gate
  rcases Bool.or_eq_true_iff.mp c with choices | gone
  · rcases of_decide_eq_true choices with eq | eq
    · exact Or.inl (peel_eq w hp least tp eq)
    · exact Or.inr (peel_eq w hp least up eq)
  · exact (sound _ gone ⟨a,U.erase p,e,by rw [Finset.card_erase_of_mem hp,card]; omega,next⟩).elim

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem first_three : onlyNext initial 9 64 3=true := by decide +kernel
theorem after_three : twoChoices (initial.next 3) 8 21 5 7 (closeSmall 32 8)=true := by decide +kernel
theorem after_five : twoChoices ((initial.next 3).next 5) 7 35 7 7 (closeWithSeed 7)=true := by decide +kernel

/-- Three and seven have exponent exactly one in any eleven-prime solution. -/
theorem simple_three_seven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (card : n.primeFactors.card=11) : n.factorization 3=1 ∧ n.factorization 7=1 := by
  have b := OddUnitaryComponents.bases_of_balance (k:=10) hn.2.ne' (by decide) card
    (OddUnitaryComponents.upy_formula n hn)
  have w := witness_of_baseData b
  obtain ⟨m3,v3,w3⟩ := w.peel_known b.card first_three Nat.prime_three
  refine ⟨v3,?_⟩
  have c3 : ((n.primeFactors.erase 2).erase 3).card=9 := by rw [Finset.card_erase_of_mem m3,b.card]
  rcases peel_either w3 c3 after_three (by decide) (by decide) (closeSmall_sound 32 8) with five | seven
  · obtain ⟨m5,_,w5⟩ := five
    have c5 : (((n.primeFactors.erase 2).erase 3).erase 5).card=8 := by rw [Finset.card_erase_of_mem m5,c3]
    rcases peel_either w5 c5 after_five (by decide) (by decide) (closeWithSeed_sound 7) with h | h <;> exact h.2.1
  · exact seven.2.1

end UnitaryComponentSearch.Eleven

#print axioms UnitaryComponentSearch.Eleven.simple_three_seven
