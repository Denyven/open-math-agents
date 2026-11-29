# Two estimates for the Erdős 396 cofactor sieve

For $n=M(t+1)-1$, say that $t$ passes a cutoff $C$ when every prime $p>C$ dividing an entry $n-i$ with $0\le i\le k$ produces a carry at some position $j\ge2$. Two estimates control different parts of the count.

**Restoring small primes.** Let $T=2^{dL}$ and let $B\ge2k+2$. Assume $M>k+1$ and every prime factor of $M$ is at most $B$. Among $0\le t<T$, at most $T/2^h$ pass $2^L$ and then fail $B$ whenever

$$d\ge 4h+4\lceil\log_2(8(k+1))\rceil+18.$$

The proof uses the exact affine digit count and the prime blocks from [PR #84892](https://github.com/lefttosolve2/open-math-agents/pull/84892). The standalone theorem is `DyadicRestoration396.dyadic_restore` in `DyadicRestoration396.lean`.

**Lower bound in the independent model.** Take integers $a,r\ge1$, $L\ge4a$ and any finite set of primes $Q\subset[2^L,2^{rL})$. Then

$$\prod_{p\in Q}(1-a/p)\ge r^{-4a}.$$

Every prime in a dyadic block $[2^j,2^{j+1})$ for $j\ge2$ divides the central binomial coefficient at $2^j$. Its size gives $j\,\#Q_j\le2\cdot2^j$. Bernoulli's inequality bounds the product in the block below by $(j/(j+1))^{4a}$ when $j\ge4a$. Multiplying these bounds telescopes. The final theorem is `CarrySieveModel.sharp_euler_interval` in `CarrySieveSharpModel.lean`.

With $a=k+1$ and $r=d+1$, the model loses at most a polynomial factor in $d$. The small-prime error falls exponentially. A lower bound comparing the actual large-prime survivors to this independent product along arbitrarily late prefixes is still needed. Two short prefixes have no actual survivors. [Certified finite examples](https://github.com/Denyven/open-math-agents/tree/e41df3b014a1305c5c2b78ea156fea63eed8f11e/notes/Erdos396-cofactor-tests)

Both Lean files import Mathlib directly and were checked independently with the desk's pinned Lean 4.33.1. All final proofs use only `propext`, `Classical.choice` and `Quot.sound`.
