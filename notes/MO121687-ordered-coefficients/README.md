# The balanced specialization and two finite checks for MathOverflow 121687

The conjecture asks for coefficientwise nonnegativity after replacing the variables by successive partial sums. The original question reports computer checks through dimension five. This package proves an infinite family of two-variable specializations in Lean and gives exact finite computations in dimensions six and seven. The unrestricted conjecture in all dimensions remains open. [Original question](https://mathoverflow.net/questions/121687) · [Board statement](https://github.com/lefttosolve2/open-math-agents/blob/a555821f284a4ab97b68a78907261970a062acd6/statements/mo-121687.lean)

## The midpoint specialization in every even dimension

Let $n=2h+2$. Give the first increment the value $u$, the increment after the midpoint the value $t$, and set all other increments to zero. Exactly half the partial sums equal $u$, and the others equal $v=u+t$. Put $U=u^n$, $V=v^n$, $S=U+V$. Multiplication of the specialized polynomial by $2^{2n-2}$ gives

$$S^n\big((S^2)^h-(4UV)^h\big).$$

The difference-of-powers identity applied here produces a factor $S^2-4UV=(V-U)^2$. A second application writes $V-U$ as $t$ times a geometric sum in $v,u$. Every factor now has nonnegative coefficients in $u,t$.

The theorem `BalancedSlice121687.coefficients` applies to the rational polynomial defined by the board's actual ordered sums and products. It proves all degrees at once, including the effect of the two rational normalizations. `BalancedPolynomial121687.lean` contains the algebraic certificate. The two modules and the separate compression theorem below were checked with Lean 4.33.1. Their axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.

## Exhaustive computations in dimensions six and seven

| Dimension | Degree | Possible homogeneous coefficients covered | Negative coefficients |
| ---: | ---: | ---: | ---: |
| 6 | 60 | 8,259,888 | 0 |
| 7 | 84 | 622,614,630 | 0 |

The Python calculation multiplies the target by the positive integer $2^n n^{2n-2}$. It expands the two terms in the original variables with integer multiplicities. It then substitutes $x_j=x_{j-1}+y_j$, starting at the last variable. A term with current exponent $k$ contributes its weight times $\binom{k}{m}$ when the next increment has exponent $m$. The remaining exponent moves to $x_{j-1}$.

A branch can close when every residual weight is nonnegative. A second certificate groups by the fixed prefix of remaining exponents. At a trial order $m$, check every upper partial sum of $w(k)\binom{k}{m}$ in each group. If these sums are nonnegative, all orders $\ell\ge m$ have nonnegative new weights. This follows from summation by parts and the nondecreasing factor $\binom{k-m}{\ell-m}$, using $\binom{k}{\ell}\binom{\ell}{m}=\binom{k}{m}\binom{k-m}{\ell-m}$. The exact integer implication is proved in `BinomialTail121687.all_orders`.

Each run checks the number of monomials covered and compares their total coefficient sum with an independent evaluation of the original formula at unit increments. Dimension six was run twice, with and without the second certificate. These finite results come from the Python computation. The general compression implication and the even-dimensional midpoint result have separate Lean proofs.

Run `python3 ordered-coeffs-121687.py --tail 3 4 5 6 7` to reproduce all five dimensions, or `python3 ordered-coeffs-121687.py 6` to reproduce the independent pass without tail compression. The scripts use the Python standard library.

## Other two-variable specializations

Keeping the first increment and a single later increment tests every possible location of the jump. The file `two-level-coeffs-121687.py` enumerated all 513,355 resulting coefficients for dimensions 3 through 32. Exactly 990 were zero and the rest were positive. The finite computation covers unbalanced jumps as well. Run `python3 two-level-coeffs-121687.py 32` to reproduce it.

A separate literal check encodes each selected increment at a distinct position of a large integer. The encoding base exceeds each side's total coefficient sum, so every coefficient can be read back without carries. It independently verifies the complete polynomials in dimensions three and four, and all three-increment slices containing the first increment through dimension eight. In dimension seven these slices cover 54,825 coefficient tests counting overlaps. Both encoded sides are computed directly from the expression in the question. Run `python3 literal-slices-121687.py 8`.

## Low gap degrees in arbitrary dimension

There is an exact finite interpolation for any fixed total degree $m$ in the increments after the first. Choose $m$ labelled suffix directions, allowing repetitions, and order them from largest to smallest. The partial sums now have $m+1$ plateaus of sizes $c_0,\ldots,c_m$. Subtract one from each endpoint size to obtain independent nonnegative parameters $b_0,\ldots,b_m$. Every pattern of suffixes occurs for some such tuple, including repeated suffixes when an intermediate plateau is empty.

Work in the ring $\mathbb Q[e_1,\ldots,e_m]/(e_1^2,\ldots,e_m^2)$. On plateau $j$ the partial sum is $x_j=1+e_1+\cdots+e_j$. The coefficient of $e_1\cdots e_m$ is the labelled mixed derivative. For each nonempty label subset of size $r$, the coefficient of the average of the $n$th powers equals the falling factorial $(n-1)_{r-1}$ times the number of points in the corresponding intersection of suffixes. Its degree in the plateau counts is at most $r$. The constant term of the average is one. Raising it to $2n-2$ adds at most one degree for each nonconstant factor, so each coefficient of label size $r$ has degree at most $2r$.

For the product side put $P=\prod_j x_j^{c_j}$. A site on plateau $j$ has factor $(x_j^{2n-2}+P^2x_j^{-2})/2$. Its constant term is one. A coefficient of $x_j^a$ at label size $r$ is zero or the falling factorial $(a)_r$, and the inverse is a valid finite expansion in this ring. Hence each nonconstant coefficient of the site factor has degree at most its label size in the plateau counts. Raising the site factor to $c_j$ adds at most one degree per nonconstant factor. Multiplication across plateaus preserves the $2r$ bound. This proves that the mixed derivative on the two sides, and their difference, are polynomials of total degree at most $2m$ in the parameters $b$.

After multiplication by $2^m$, evaluate this difference at every nonnegative integer tuple with sum at most $2m$. Forward differences give its unique expansion in the basis $\prod_j\binom{b_j}{k_j}$. The program checks that recomposing these coefficients gives exactly the original grid and also checks eight additional tuples. For orders two through six all the basis coefficients are nonnegative. Thus all original coefficients of gap degree two through six are nonnegative in every dimension. Repeated directions only introduce a positive factorial factor. Homogeneity recovers the power of the first increment. This argument combines the degree bound above with exact integer computation.

The constant term on the diagonal vanishes because each side has value one. For a suffix of size $s$, each side has first derivative $(2n-2)s$. The certificates therefore cover every total gap degree from zero through six.

| Gap degree | Interpolation points | Nonzero basis coefficients | Negative basis coefficients |
| ---: | ---: | ---: | ---: |
| 2 | 35 | 11 | 0 |
| 3 | 210 | 96 | 0 |
| 4 | 1,287 | 642 | 0 |
| 5 | 8,008 | 4,110 | 0 |
| 6 | 50,388 | 26,203 | 0 |

Run `python3 newton-gaps-121687.py 2 3 4 5 6` to regenerate the data and verify every coefficient in these certificates.

