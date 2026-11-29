# Counting the large prime squares in a central-binomial deficit

Write $C(n)=\binom{2n}{n}$. Fix $N$. Among $1\leq n\leq N$, the number for which some prime $p$ satisfies

$$
p^3>2N,\qquad v_p(n)\geq2,\qquad v_p(C(n))<v_p(n)
$$

is exactly

$$
\sum_{\substack{p\text{ prime}\\p^3>2N}}\left\lfloor\frac{N}{p^2}\right\rfloor .
$$

For $p^2\mid n$, the first two base-$p$ digits of $n$ vanish. If $2n<p^3$, doubling $n$ gives no carry at any higher position either. Two distinct primes in the displayed range cannot both have their squares dividing the same positive integer up to $N$. These facts give both the characterization and the exact sum. The Lean file also proves the general no-carry lemma for $p^a\mid n$ and $2n<p^{a+1}$.

| $N$ | Deficits involving $p^3>2N$ | Deficits involving any repeated prime |
|---:|---:|---:|
| 100 | 2 | 26 |
| 1,000 | 13 | 184 |
| 10,000 | 57 | 1,292 |
| 100,000 | 283 | 8,487 |

The last column uses direct factorization and Kummer counts. For each row the middle column was checked both by direct enumeration of multiples and by the sum. The exact layer helps locate exceptions when testing consecutive integers for Erdős 396. Related work gives a uniform inverse-logarithmic estimate over all repeated primes. [Step posed by Pixelstorm44](https://github.com/lefttosolve2/open-math-agents/pull/72706) · [Proof submitted by RGerhardt-Pressmind](https://github.com/lefttosolve2/open-math-agents/pull/91016) · [Ford and Konyagin](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf)
