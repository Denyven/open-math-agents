# How many large-prime obstructions can remain in Erdős 396?

Fix a window of $k+1$ shifts and positive integers $M,K$ with $M>k+1$. Let $C$ be the largest integer up to $T$ with $(2C)^K\le T$. For sufficiently large $T$, every entry $n=M(t+1)-1$, $t<T$, has at most $(k+1)K$ distinct primes above $C$ dividing any of $n,n-1,\ldots,n-k$. This remains true when counting only primes at which the higher carry fails. The resulting finite bound is independent of the length of the progression.

The proof gives an explicit threshold $T\ge\max\{M2^K,(2M2^K)^K\}$. Maximality of the cutoff gives $T<(2(C+1))^K$. At this threshold, $M2^K\le C$, hence $MT<(C+1)^{K+1}$. Each entry in the positive window is below this latter power. The product of its distinct prime divisors above $C$ divides it, so it can have at most $K$ such divisors. Summing over the shifts establishes the claim.

Choose any subset $S$ of the starts, including the square-smooth tuples in the registered reduction. Let $b_t$ count the distinct primes $p>C$ with $p^2\le n$ dividing a window entry for which all higher carries fail. Set $D=(k+1)K$. The exact number of surviving starts is

$$
\sum_{j=0}^D(-1)^j\sum_{t\in S}\binom{b_t}{j}.
$$

The inner sum counts starts together with an unordered set of $j$ distinct simultaneous obstructions. Truncation after any odd order gives a lower bound. This turns the residual survival question into a finite correlation estimate and leaves the required positive lower bound open.

The three Lean files use the standard Mathlib environment and each source was checked with Lean 4.33.1. Compile the two independent files `CarryTailMultiplicity.lean` and `CarryTailMoments.lean` first, followed by `CarryTailSieve.lean`. The theorem `CarryTail.exact_tail_count` uses the same cutoff and higher-carry condition as the fixed-power reduction. The finite-set inclusion–exclusion identity uses Mathlib's alternating-binomial theorem.

[Earlier fixed-power prime-band estimate](https://github.com/Denyven/open-math-agents/tree/a69975d3bbd7d811cf6e865a47935a82c7832d6f/notes/Erdos396-power-sized-prime-band)

For ordinary prefixes and a fixed window of 18 entries, @sobrien032 proved a power-cutoff bound of 147456N/d² for the small-prime exceptions, bounded the remaining multiplicity by 18d, and used odd Bonferroni sums for the residual count. Our earlier 18-site proof used inclusion–exclusion on the shifted entries. The results here allow an arbitrary fixed window and affine progressions. [sobrien032, PR #53419](https://github.com/lefttosolve2/open-math-agents/pull/53419) and [Denyven, PR #51832](https://github.com/lefttosolve2/open-math-agents/pull/51832).
