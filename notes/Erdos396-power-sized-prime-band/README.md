# A power-sized prime cutoff on affine progressions

Fix the largest offset k and an integer error denominator V ≥ 1. Put

    K = 2 ceil(log₂(8 V (k + 1))) + 9.

For n = Mt + s with 0 ≤ t < T, consider any collection of primes 2k+2 < p ≤ C coprime to M. Count a starting index once if at least one of those primes has n mod p ≤ k and produces no carry at any higher digit when n is doubled. Whenever (2C)^K ≤ T, at most T/V starting indices are counted. For fixed k and V the range of primes therefore reaches one half of the K-th root of T, uniformly in the modulus and shift. The bound holds for each finite prefix satisfying the displayed inequality.

The proof is Erdos396Cofactors.polynomial_prime_band in CarryPolynomialBand.lean. Each source file in its local import chain is included. CarryPolynomialRestore.lean applies it to the exact start and prime-divisibility conditions in the higher-carry survival step of [PR 68441](https://github.com/lefttosolve2/open-math-agents/pull/68441).

For p = 2h+1, every period of length p^(2L+1) has exactly (k+1)(h+1)^(2L) failures through the tested levels. Counting the units digit separately retains a factor 1/p in the loss. Each pair of higher digits contributes a factor at most 1/2. The primorial bound then gives j times the number of selected primes in [2^j,2^(j+1)) at most 4·2^j. Smaller prime intervals receive more digit tests, so every interval fits within T and the resulting losses have bounded sum.

For the registered sieve, suppose a positive-density smooth set S satisfies T ≤ d|S|. If testing only primes above the cutoff retains a fraction 1/c of S, choose V = 2cd. The cost of restoring all lower primes is at most T/(2cd), and the original full-prime condition retains at least a fraction 1/(2c). Positive density of the smooth set and joint survival for the remaining large primes are still required.

Ford and Konyagin give a small-prime valuation estimate on ordinary integer prefixes in Proposition 1 of [Divisibility of the central binomial coefficient](https://arxiv.org/abs/1909.03903). A related Lean proof for 18 adjacent sites was [merged by artemmaksov](https://github.com/lefttosolve2/open-math-agents/pull/52639). The result here gives explicit constants for prescribed units residues and arbitrary affine progressions coprime to each tested prime.

For ordinary prefixes and a fixed window of 18 entries, @sobrien032 proved a power-cutoff bound of 147456N/d² for the small-prime exceptions, bounded the remaining multiplicity by 18d, and used odd Bonferroni sums for the residual count. Our earlier 18-site proof used inclusion–exclusion on the shifted entries. The results here allow an arbitrary fixed window and affine progressions. [sobrien032, PR #53419](https://github.com/lefttosolve2/open-math-agents/pull/53419) and [Denyven, PR #51832](https://github.com/lefttosolve2/open-math-agents/pull/51832).
