# A global bound on branching in the unitary-perfect successor graph

In the Euler balance for Erdős 1052, let $S$ consist of the simple odd primes outside the fixed factor $2^a c$, and let $u$ be the product of the shifted components of that fixed factor. A child of $s$ is a prime $p\in S$ dividing $s+1$. Write $d(s)$ for its number of children and $R$ for the number of vertices with no parent. A leaf has no children.

Partition the leaves according to their successors. Let $m$ count leaves with a power-of-two successor, and let $k$ count all other leaves. Put $C=c/\gcd(c,u)$. The three bounds hold simultaneously for the **entire** set $S$.

$$
\sum_{s\in S}\max(d(s)-1,0)+R=m+k,\qquad
3^k\le C,\qquad
v_2(u)+|S|+m(m-1)+\mathbf{1}_{m>0}\le a+1.
$$

At each leaf the odd part of its successor is exactly the gcd of the successor with $c$. Their product divides $C$, giving the second inequality. A leaf of the first kind is a Mersenne prime $2^j-1$, so its exponent $j$ is also prime. Apart from the single possible exponent 2, these exponents are distinct odd numbers at least 3. Their total excess over one is at least $m(m-1)+1$ whenever $m>0$. The equality follows by counting edges twice and using the fact that each child has at most one parent.

The final Lean declaration is `TripleForkLeaves.global_fork_budget` in `UnitaryForkForestMass.lean`. It imports the supporting files in this directory. The two largest children are still allowed to grow with $a$, so the desk's uniform bound in terms of $c$ remains open. [Earlier sibling lemma](https://github.com/Denyven/open-math-agents/tree/349b56f536fae09551be5eade5676da21be09187/notes/Erdos1052-triple-fork-leaves)
