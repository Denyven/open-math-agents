# Cofactor carries in the first dyadic prefixes

The registered Erdős #396 step asks that on some sufficiently favourable prefix of $n=M(t+1)-1$, most starts give the required carry for every large prime dividing a shift $n-i$. It is important that the prefix can be chosen. Two small cases have zero surviving starts even after omitting all primes at most eight. [Registered step](https://github.com/lefttosolve2/open-math-agents/pull/71058)

| Largest shift $k$ | Multiplier $M$ | Starts $t$ | Starts surviving every prime above 8 |
| --- | --- | --- | --- |
| 2 | 12 | 0 through 63 | 0 |
| 3 | 30 | 0 through 63 | 0 |

For every start in each row, the proof supplies a prime and a shift that fail the carry test. It checks levels two and three exactly. The fourth power of the prime exceeds twice the endpoint, which excludes every higher level as well. The file `CarryCofactorFiniteWitness.lean` contains the full tables and the proofs of both exclusions. Its theorem `higher_cofactor` proves the equivalence between a higher carry of the endpoint and the exact cofactor formula in the registered step at every position.

The included Python script checked this identity 143,690 times across 30,144 starts counted across 18 parameter settings. It also compared counts with the independent product of the local residue-avoidance factors. The products in the JSON are floating-point approximations. For $k=2,M=12$ one of the first 512 starts passes above the cutoff eight. For $k=3,M=30$ one of the first 4,096 starts passes above that cutoff. Each of those larger-prefix counts comes from the Python computation. The two zero counts in the table and the identity are certified in Lean 4.33.1.
