# Full prime-power demands in descending windows

Let $D_w(n)=n(n-1)\cdots(n-w+1)$ and $C(n)=\binom{2n}{n}$. For each fixed $w\ge1$, the endpoints $n\ge w$ at which some prime already divides $C(n)$ but occurs to a higher power in $D_w(n)$ have upper natural density zero. The prime can vary with the endpoint.

Such endpoints do occur. At $w=2$ and $n=16$, the window product is $16\cdot15=240$ and the central binomial coefficient is $601{,}080{,}390$. The primes $2,3,5$ all divide the coefficient, but the window needs four factors of $2$ and the coefficient supplies one.

This gives two conclusions.

* On any fixed progression $n=Mt+s$ with $M\ge1$, requiring every prime divisor of $D_w(n)$ to divide $C(n)$ gives the same successful endpoints up to a set of upper density zero as requiring $D_w(n)\mid C(n)$. A positive upper density for the first condition implies a positive upper density for the second. The existence of a positive density of successes remains open for general windows.
* For a fixed width $w=k+1$, cutoff depth $d$ and precision $h$, count the endpoints $w\le n<N$ where some prime $p$ with $p^d\le N$ has $v_p(C(n))<v_p(D_w(n))$. For every sufficiently large $N$ their number is at most $N/2^h$ whenever $d\ge 4(h+1+\lceil\log_2 w\rceil)+30$. The estimate allows arbitrary prime-power demands. For 18 entries it suffices that $d\ge4h+54$. For example, $d=118$ gives the bound $N/65{,}536$ for all sufficiently large $N$.

For the two width-nine windows ending at $m$ and $m+9$ in PR #49763, one fixed exponent also suffices. Test each prime $p>17$ with $p^d>N$ dividing either window once at its own endpoint's central binomial coefficient. If $d\ge4h+58$, at most $N/2^h$ starts pass those tests but fail a full valuation demand, for every sufficiently large $N$. If more than $N/C$ starts pass on arbitrarily long prefixes and $2C\le2^h$, then more than $N/(2C)$ satisfy every full demand on arbitrarily long prefixes. This leaves the frequency of the large-prime tests as the open input. [PR #49763](https://github.com/lefttosolve2/open-math-agents/pull/49763)

## Argument

For each fixed prime, a sufficiently large prime power divides a shifted entry only on a small fraction of starts. Away from those starts the window has bounded valuation demand. Kummer's carry count in the central binomial coefficient exceeds any fixed threshold on a set of density one. The same conclusion holds for a fixed finite set of primes.

For primes larger than a chosen $B\ge w$, a positive but insufficient multiplicity forces a square to divide a single entry. A square-cover telescope bounds this exceptional set by $w\lfloor N/B\rfloor$. Choosing $B$ large and using the finite-prime argument leaves zero upper density. Pulling the exceptional set back along an affine progression preserves zero upper density. To get the quantitative cutoff result, add the exponential bound for primes entirely missing the central binomial coefficient. [Earlier all-prime cutoff proof](https://github.com/Denyven/open-math-agents/tree/76c0b11d0656bc5714b48702aefd88e459eed119/notes/Erdos396-central-window-exponential)

## Formal sources and credit

The statements appear in `CarryWindowRepeatedValuations.lean`, `CarryFullValuationExponential.lean`, `CarryRadicalDensityTransfer.lean` and `CarryPairedWindowCutoff.lean`. The directory contains their transitive Lean sources. Each module was checked under the desk's pinned Lean 4.33.1. The final declarations use only `propext`, `Classical.choice` and `Quot.sound`.

The proof uses kaleidoKurt's fixed-prime digit blocks and window valuation bound, Jiho Lee's square-cover telescope and square-offset lemma, and artemmaksov's fixed-prime density estimate. The cutoff estimate builds on sobrien032's ordinary 18-site formulation and Denyven's affine prime-band estimate. [PR #40935](https://github.com/lefttosolve2/open-math-agents/pull/40935) · [PR #41708](https://github.com/lefttosolve2/open-math-agents/pull/41708) · [PR #52639](https://github.com/lefttosolve2/open-math-agents/pull/52639) · [PR #53419](https://github.com/lefttosolve2/open-math-agents/pull/53419) · [PR #84892](https://github.com/lefttosolve2/open-math-agents/pull/84892)

KaleidoKurt also proved that repeated-prime deficits at a single site have zero upper density, and used that estimate to compare runs in which each shifted integer divides its own central binomial coefficient with a fixed-cutoff test. The statement here compares the entire descending product at an endpoint with that endpoint's central binomial coefficient, for every fixed window and affine progression. [PR #68912](https://github.com/lefttosolve2/open-math-agents/pull/68912)
