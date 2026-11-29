import UnitaryElevenSimpleStandalone
import UnitaryElevenOddRow

/-! The dyadic exponent of any eleven-prime unitary-perfect natural
number is even. The preceding simple 3 and 7 result and its original
credits are in UnitaryElevenSimpleStandalone. -/
open Finset
namespace ElevenOddExponent

theorem even_binary_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (count : n.primeFactors.card=11) : Even (n.factorization 2) := by
  obtain ⟨v3,v7⟩ := UnitaryComponentSearch.Eleven.simple_three_seven hn count
  have b := OddUnitaryComponents.bases_of_balance (k:=10) hn.2.ne' (by decide) count
    (OddUnitaryComponents.upy_formula n hn)
  have m3 : 3∈n.primeFactors.erase 2 := by
    apply Finset.mem_erase.mpr
    refine ⟨by decide,?_⟩
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,v3]
    decide
  have imposs := exclude_odd b.card b.prime_data m3 v7 v3 b.valuation b.balance
  exact (Nat.even_or_odd (n.factorization 2)).resolve_right imposs

end ElevenOddExponent
#print axioms ElevenOddExponent.even_binary_exponent
