# What three branches cost in the unitary-divisor balance

Let the fixed factor be $2^a c$ with odd $c$, let $S$ be the ordinary primes in the displayed balance on the desk, and let $u$ be the fixed product on its left. Write $C=c/\gcd(c,u)$. A child of $q\in S$ is a prime $p\in S$ dividing $1+q$. A leaf has no children.

Every finite set of children of a single prime has a distinct descendant leaf beneath each child. A child cannot feed two parents because it occurs just once on the right of the balance. The product of the odd parts of the selected leaves' successors divides $C$. Thus $k$ leaves whose successors have nontrivial odd part require $3^k\le C$.

If $C<3$, three children force three distinct leaves of the form $2^j-1$. Their exponents are distinct, at least two, and different from four because 15 is composite. Their excesses over one sum to at least seven. This gives $v_2(u)+|S|+7\le a+1$.

The formal statements are `TripleForkLeaves.leaf_budget` and `TripleForkLeaves.three_sibling_binary_slack`. The general upper bound on the two smallest children remains open. These lemmas extend the single-subtree balance in upstream PR #61816 and use the global successor budget recorded in desk note #340854. The sibling setup is the one in upstream PRs #51025 and #75306.
