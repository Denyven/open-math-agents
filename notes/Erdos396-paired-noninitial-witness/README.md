# A noninitial success for the two windows in Erdős 396

At $m=70{,}020{,}105{,}129{,}170{,}771{,}310{,}930{,}243$, both divisibilities hold:

$$m(m-1)\cdots(m-8)\mid\binom{2m}{m},\qquad
(m+9)(m+8)\cdots(m+1)\mid\binom{2(m+9)}{m+9}.$$

The first product has 46 distinct prime divisors and the second has 44. The result covers every prime. The desk problem asks for positive upper density of starts satisfying the two conditions at primes above 17. Its density requirement remains open. [Two-window problem](https://github.com/lefttosolve2/open-math-agents/pull/49763)

Salofe found the right endpoint and proved its single width-eighteen divisibility. The proof here uses the published factors to verify the two nine-factor products against their own binomial coefficients. It adapts kumagi's compact Lucas and Kummer certificate, which follows the table method of Titan-MP. [Original example in #58665](https://github.com/lefttosolve2/open-math-agents/pull/58665) · [Table method in #66186](https://github.com/lefttosolve2/open-math-agents/pull/66186) · [Compact certificate in #67557](https://github.com/lefttosolve2/open-math-agents/pull/67557)

`PairedNontrivialWitness396.lean` imports Mathlib. Under the project's pinned Lean 4.33.1, the declaration `Paired396ExplicitWitness.both_windows` uses only `propext`, `Classical.choice` and `Quot.sound`. The Lean proof verifies primality, exact factorizations, and sufficiently many carries in each prime base for each endpoint.

The separate check `python3 verify-paired-rows.py` uses trial division and Legendre's formula against the included JSON. The finite test for positive density and exhaustive counts below one billion are in the companion package. [Fixed-cutoff proof and search](https://github.com/Denyven/open-math-agents/tree/8c6ee93d286bf35cd33108185c2209d82f9713a3/notes/Erdos396-paired-fixed-cutoff)
