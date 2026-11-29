import Mathlib

/-! Additional Lucas witnesses for the third independent repeated-prime obstruction in the 488 residue class; Factordb supplies the initial factorization and the certificates are all checked below. -/

namespace Supplier488Extra

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)



private structure Certificate where
  p : ℕ
  generator : ℕ
  factors : List ℕ

private def valid (known : List ℕ) (c : Certificate) : Bool :=
  decide (1<c.p ∧ c.factors.prod=c.p-1 ∧ modPower c.generator (c.p-1) c.p=1 ∧
    c.factors.all (fun d => decide (d∈known ∧ modPower c.generator ((c.p-1)/d) c.p≠1))=true)

private def verify : List ℕ → List Certificate → Bool
  | _, [] => true
  | known, c::rest => valid known c && verify (c.p::known) rest

private theorem valid_prime {known : List ℕ} {c : Certificate}
    (pr : ∀ p∈known, Nat.Prime p) (v : valid known c=true) : c.p.Prime := by
  have h := of_decide_eq_true (show decide _ = true from v)
  have each := fun d hd => of_decide_eq_true (List.all_eq_true.mp h.2.2.2 d hd)
  exact prime_from_factors c.p c.generator c.factors h.1 h.2.1
    (fun d hd => pr d (each d hd).1) h.2.2.1 (fun d hd => (each d hd).2)

private theorem verify_sound {known : List ℕ} {l : List Certificate}
    (pr : ∀ p∈known, Nat.Prime p) (ok : verify known l=true) : ∀ c∈l, c.p.Prime := by
  induction l generalizing known with
  | nil => simp
  | cons c rest ih =>
    obtain ⟨v,next⟩ := Bool.and_eq_true_iff.mp (show (valid known c && verify (c.p::known) rest) = true from ok)
    have cp := valid_prime pr v
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hr
    · exact cp
    · apply ih (known:=c.p::known) _ next x hr
      intro y hy
      rcases List.mem_cons.mp hy with rfl|inSeed
      · exact cp
      · exact pr y inSeed

private def seed : List ℕ := [2,3,5,7,11,13,17,19,23,29,43,47,53,61,73,83,97,127,149,173,181,197,283,293,313,421,499,521,571,797,887,971,1021,1373,1481,1609,1709,1723,1811,1999,3109,3191,3257,3331,4391]

private def certificates : List Certificate := [⟨5279,7,[2,7,13,29]⟩,⟨5323,5,[2,3,887]⟩,⟨5711,19,[2,5,571]⟩,⟨9851,2,[2,5,5,197]⟩,⟨10559,23,[2,5279]⟩,⟨14479,3,[2,3,19,127]⟩,⟨19309,6,[2,2,3,1609]⟩,⟨33179,2,[2,53,313]⟩,⟨53231,23,[2,5,5323]⟩,⟨59107,2,[2,3,9851]⟩,⟨59219,2,[2,29,1021]⟩,⟨66359,13,[2,33179]⟩,⟨66949,10,[2,2,3,7,797]⟩,⟨101081,6,[2,2,2,5,7,19,19]⟩,⟨144791,11,[2,5,14479]⟩,⟨167887,3,[2,3,3,3,3109]⟩,⟨245023,6,[2,3,97,421]⟩,⟨338383,3,[2,3,3,11,1709]⟩,⟨793517,2,[2,2,19,53,197]⟩,⟨2030299,2,[2,3,338383]⟩,⟨2555089,14,[2,2,2,2,3,53231]⟩,⟨2628107,2,[2,13,101081]⟩,⟨6348137,3,[2,2,2,793517]⟩,⟨13275901,14,[2,2,3,3,3,3,5,5,11,149]⟩,⟨18975283,2,[2,3,971,3257]⟩,⟨19884200507,2,[2,59219,167887]⟩,⟨49681266941,2,[2,2,5,283,1999,4391]⟩,⟨128729044789,2,[2,2,3,43,1723,144791]⟩,⟨144255940267,2,[2,3,1811,13275901]⟩,⟨159342127411,2,[2,3,5,43,47,2628107]⟩,⟨397523845063,5,[2,3,3,173,521,245023]⟩,⟨1121011744543,3,[2,3,17,29,5711,66359]⟩,⟨1544748537469,2,[2,2,3,128729044789]⟩,⟨2835476538691,2,[2,3,5,17,293,18975283]⟩,⟨8001451180717,6,[2,2,3,7,1481,3331,19309]⟩,⟨11210117445431,7,[2,5,1121011744543]⟩,⟨64782725251807,3,[2,3,3,181,19884200507]⟩,⟨439465587399539,6,[2,7,197,159342127411]⟩,⟨50781286063727873,3,[2,2,2,2,2,2,2,2,499,397523845063]⟩,⟨187583788949954519,11,[2,11,59107,144255940267]⟩,⟨82161699560080079323,2,[2,3,73,187583788949954519]⟩,⟨1051271418580174672049443,2,[2,3,7,13,1373,3191,439465587399539]⟩,⟨1753002021813868572435529,17,[2,2,2,3,7,127,82161699560080079323]⟩,⟨6496931962870097115963241,19,[2,2,2,3,3,5,47,53,2555089,2835476538691]⟩,⟨472581297048669945231459649937,3,[2,2,2,2,7,29,83,1753002021813868572435529]⟩,⟨1708193619053349865621872490189,2,[2,2,3,3,23,23,8001451180717,11210117445431]⟩,⟨25832331395279797810381299203149338024049160543827085022978977,3,[2,2,2,2,2,472581297048669945231459649937,1708193619053349865621872490189]⟩,⟨6333488939723159034333033591530617716801250471026197586550678327251033291039979288093961058757,2,[2,2,3,6348137,49681266941,64782725251807,25832331395279797810381299203149338024049160543827085022978977]⟩,⟨3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817,3,[2,2,2,2,2,2,61,10559,66949,2030299,1544748537469,50781286063727873,1051271418580174672049443,6496931962870097115963241]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem verified : verify seed certificates=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem number_prime (p : ℕ) (mem : p ∈ seed ++ certificates.map Certificate.p) : p.Prime := by
  have sp : seed.all (fun q => decide q.Prime)=true := by decide +kernel
  have primes : ∀ q ∈ seed, q.Prime := fun q h => of_decide_eq_true (List.all_eq_true.mp sp q h)
  rcases List.mem_append.mp mem with h|h
  · exact primes p h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact verify_sound primes verified c hc

abbrev C : ℕ := 3002073757428777382273857922385512797763792723266417656025021527116989779952950182556537541850817

theorem C_prime : Nat.Prime C := number_prime _ (by decide +kernel)

abbrev R : ℕ := 6333488939723159034333033591530617716801250471026197586550678327251033291039979288093961058757

theorem R_prime : Nat.Prime R := number_prime _ (by decide +kernel)

end Supplier488Extra
#print axioms Supplier488Extra.C_prime
#print axioms Supplier488Extra.R_prime
