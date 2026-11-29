# A logarithmic digit depth for Erdős 396

On an affine progression n = Mt + s, consider primes p above 2k + 2 that do not divide M. At p, a failing index has n mod p at most k and has no carry at any higher place when n is doubled. For any chosen set of such primes up to C, the number E of starts among t < T failing at least one prime satisfies C E ≤ T, provided C is positive and

    C^[2 ceil(log₂(2 C² (k+1))) + 1] ≤ T.

The theorem is Erdos396Cofactors.quantitative_log_prime_band in CarryLogBand.lean. Every local import is included. The other modules establish the exact count of failing digit words, extend the count from periods to arbitrary prefixes, and connect the estimate to the starts in the registered sieve of PR 68441.

For p = 2h + 1, the units digit supplies k+1 choices and each higher digit supplies h+1. Each pair of higher digits accounts for at most half of the possible pairs, since 2(h+1)² ≤ (2h+1)² for h ≥ 1. It therefore takes only twice the ceiling logarithm in the displayed exponent to pay for the union of prime tests and the incomplete last period. For k = 3 and C = 100 the exponent is 35. The previous bound required 80,001.

For the Erdős 396 sieve, primality and B-smoothness of M ensure all primes above B are eligible. Restoring the omitted prime tests costs at most T/C starts. On a base family of size at least T/d, a tail survival fraction 1/c gives a full survival fraction 1/(2c) once C ≥ 2cd. Positive density of the base family and relative survival above the growing cutoff are separate open estimates.

The original parent reduction is by @Narden91 in PR 68441. Earlier cofactor discussions by @denversasha in desk notes 299215 and 299217 concern related digit counting.
