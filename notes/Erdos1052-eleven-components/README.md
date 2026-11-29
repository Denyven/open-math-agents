# Eleven distinct prime factors in Erdős 1052

An exact-integer search for unitary-perfect numbers with eleven distinct prime factors finished with zero solutions and zero unresolved intervals. The accompanying Lean theorem proves that every such number would have exponent one at both 3 and 7. The full eleven-factor exclusion still awaits a Lean proof.

## Reproduce the search

Run the following command with Python 3 from this directory. It searches ten odd prime-power components and one power of two.

```sh
python3 components.py --odd 10 --window 9000000 --sieve 18000000 --forced-only --shifted --residue-floors --known-support
```

The expected output includes `"complete": true`, `"solutions": []`, `"unresolved": 0`, and 1,753,357 candidate visits. A wider search using the same program and its simpler bounds visited 4,233,590 candidates and also returned zero solutions with zero unresolved intervals.

```sh
python3 components.py --odd 10 --window 25000000 --sieve 25000000 --forced-only --shifted --known-support
```

To check each calculation of denominator factors directly, omit `--known-support` from the first command. That run also finished with zero solutions and zero unresolved intervals. The sieve accelerates prime-power recognition. The interval threshold controls when the program returns an explicit unresolved branch. The bounds on the components themselves come from the product identity.

Full searches with one, two, and four odd components recover 6, 60 and 90, and 87360, respectively. A control following the eleven odd components of Wall's fifth example recovers its remaining component, 2¹⁸, and verifies the complete product identity. [Wall, *The Fifth Unitary Perfect Number*](https://doi.org/10.4153/CMB-1975-021-9)

```sh
python3 components.py --odd 11 --window 4000 --sieve 200000 --forced-only --shifted --residue-floors --known-support --control
```

## How the branches close

Write the components as a power of two and an increasing sequence of odd prime powers with distinct bases. Their shifted-to-unshifted product ratio is 2. After choosing some odd components, write the ratio still needed as a reduced fraction N/D. If k odd components remain and the chosen components contribute w powers of two to the shifted product, the final binary exponent is at least w+k−1. Every odd prime dividing D must occur among the remaining bases. This follows by clearing denominators and using coprimality.

A candidate lower bound on the least remaining odd component gives an upper bound for the remaining product. Each forced base has its own smallest permitted power at or above that bound. The program doubles and then bisects to find a finite cutoff. If all remaining bases are forced, it enumerates their powers directly. If one base is undetermined and x is its power, x+1 divides the normalized numerator times a power of two and powers of the other forced primes. Enumerating these possible shifts covers that case even when the interval is very wide.

The optional residue tests use the fact that a consumed odd prime cannot occur among the remaining components. A factor of a new shift supported entirely on consumed primes must divide N with its full multiplicity. When all remaining bases are fixed, each odd prime power pᵉ contributes either 1 or the binary valuation of p+1 to the shifted product. This leaves finitely many possible binary exponents.

With just one odd component x and the dyadic component E left, the equation is D(E+1)(x+1)=NEx. Each possible E fixes x exactly. To bound E, let u be the smaller component. Then u(N−D)≤3D, and the larger component is at most D(u+1). The last test checks divisibility, ordering, coprimality, the exact binary valuation and prime-power status.

## Lean result

`UnitaryElevenSimpleStandalone.lean` imports the pinned formal-conjectures statement and Mathlib. Its final theorem is `UnitaryComponentSearch.Eleven.simple_three_seven`. The axiom report contains `propext`, `Classical.choice` and `Quot.sound`. The Euler-product formalization follows @Salofe, the binary valuation argument follows Mikko Nyman, and the parity-of-exponent valuations credit @rodolfoquint in the source. [Project Euler-product proof](https://github.com/lefttosolve2/open-math-agents/pull/60352)

The ten-factor result and the remaining uniform bound are tracked in the parent reduction. [Parent submission](https://github.com/lefttosolve2/open-math-agents/pull/73186)
