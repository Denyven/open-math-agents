import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Lucas primality certificates for the two successive ordinary primes in the 488 chain. The binary modular exponentiation and certificates are extracted from Carlos Baquero’s #43072, building on mse-4756846.R1. -/

namespace Supplier488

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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_10272247 : Nat.Prime 10272247 := by
  refine prime_from_factors 10272247 3 [2, 3, 83, 20627] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_41088989 : Nat.Prime 41088989 := by
  refine prime_from_factors 41088989 2 [2, 2, 10272247] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact checked_10272247

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_23913791599 : Nat.Prime 23913791599 := by
  refine prime_from_factors 23913791599 3 [2, 3, 97, 41088989] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact checked_41088989

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_30003977429 : Nat.Prime 30003977429 := by
  refine prime_from_factors 30003977429 2 [2, 2, 107, 1051, 66701] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_11795239 : Nat.Prime 11795239 := by
  refine prime_from_factors 11795239 6 [2, 3, 3, 7, 13, 19, 379] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_39654649898881 : Nat.Prime 39654649898881 := by
  refine prime_from_factors 39654649898881 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 103, 11795239] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_11795239

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  refine prime_from_factors 406910649418155548474076559 3 [2, 3, 3, 19, 30003977429, 39654649898881] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_30003977429
  · exact checked_39654649898881

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  refine prime_from_factors 1035817877926014488587133818491976759389034764353 3 [2, 2, 2, 2, 2, 2, 23, 29, 61, 40879, 23913791599, 406910649418155548474076559] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_23913791599
  · exact checked_406910649418155548474076559

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_29039512946627 : Nat.Prime 29039512946627 := by
  refine prime_from_factors 29039512946627 2 [2, 7, 13, 13, 7043, 1742677] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_132025508897 : Nat.Prime 132025508897 := by
  refine prime_from_factors 132025508897 3 [2, 2, 2, 2, 2, 43, 1187, 80833] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_34905874893880942231853 : Nat.Prime 34905874893880942231853 := by
  refine prime_from_factors 34905874893880942231853 2 [2, 2, 11, 13, 22739, 20327, 132025508897] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_132025508897

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 := by
  refine prime_from_factors 981624360245576690649742817048370330199387 2 [2, 3, 103, 1567, 29039512946627, 34905874893880942231853] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact checked_29039512946627
  · exact checked_34905874893880942231853

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 := by
  refine prime_from_factors 151170151477818810360060393825449030850705599 11 [2, 7, 11, 981624360245576690649742817048370330199387] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact checked_981624360245576690649742817048370330199387

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem checked_172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := by
  refine prime_from_factors 172636312987669081431188969748662793231505794059 2 [2, 571, 151170151477818810360060393825449030850705599] (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact checked_151170151477818810360060393825449030850705599

abbrev P : ℕ := 1035817877926014488587133818491976759389034764353
abbrev Q : ℕ := 172636312987669081431188969748662793231505794059

theorem P_prime : Nat.Prime P := checked_1035817877926014488587133818491976759389034764353
theorem Q_prime : Nat.Prime Q := checked_172636312987669081431188969748662793231505794059

end Supplier488

#print axioms Supplier488.P_prime
#print axioms Supplier488.Q_prime
