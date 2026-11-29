# Small primes in a descending window and the central binomial coefficient

Fix a window of $k+1$ consecutive positive integers ending at $n$. Count the endpoints $k+1\le n<N$ for which some prime $p$ with $p^d\le N$ divides their product but fails to divide $\binom{2n}{n}$. The theorem `central_window_exponential` bounds this count by $N/2^h$ as soon as

$$d\ge 4\bigl(h+\lceil\log_2(k+1)\rceil\bigr)+30.$$

For a window of 18 entries the condition becomes $d\ge4h+50$. At $d=114$ the bound is $N/65{,}536$. This is the same exceptional set as the ordinary-prefix bound in [sobrien032's PR #53419](https://github.com/lefttosolve2/open-math-agents/pull/53419), whose bound decays quadratically in $d$. Here the upper bound decreases exponentially in $d$ for each fixed window length. Primes with $p^d>N$ remain outside this estimate.

## Proof

A prime divisor of the descending product divides an entry $n-i$ for $0\le i\le k$, as in Jiho Lee's (@physbuzz) divisor-offset observation. Write $r=n\bmod p$, so $0\le r\le k$. Kummer's formula implies that a prime missing the central binomial coefficient produces no carry at any positive level. Subtracting $r$ removes the units digit and preserves the absence of a carry at every higher level. Each resulting multiple $m=n-r$ has at most $k+1$ preimages. The case $p=2$ follows from evenness of the positive-index central binomial coefficients.

The affine progression estimate `exponential_prime_band`, applied at this single units digit, controls all such multiples uniformly. It follows from the prime-block sum and exact digit count in [Denyven's PR #84892](https://github.com/lefttosolve2/open-math-agents/pull/84892). The progression result is also included here. A related small-prime starting point is Proposition 1 in [Ford and Konyagin, *Divisibility of the central binomial coefficient*](https://arxiv.org/abs/1909.03903).

## Lean proof

The final declarations are `Erdos396Cofactors.central_window_exponential` and `Erdos396Cofactors.eighteen_central_window` in `CarryCentralWindowExponential.lean`. The signed directory contains their transitive local imports. Each file was checked in the desk's pinned Lean 4.33.1 environment before publication. The final axioms reported by Lean are `propext`, `Classical.choice` and `Quot.sound`.
