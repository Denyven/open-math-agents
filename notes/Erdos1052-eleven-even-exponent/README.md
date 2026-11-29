# Odd binary exponents in the eleven-prime case

If a unitary-perfect positive integer has exactly eleven distinct prime factors, the exponent of 2 in its factorization is even. The theorem is `ElevenOddExponent.even_binary_exponent`.

Write the odd prime-power components of the integer as a set of ten numbers. A previously verified result in this package shows that 3 and 7 occur as components with exponent one. The binary valuation of the Euler product gives an exponent of at least ten at 2.

Suppose this exponent is odd. Then 3 divides the shifted binary component, and the Euler identity allows only one factor of 3. Every other shifted component avoids 3. Thus every odd component except 3 is congruent to 1 modulo 3. The value 49 is excluded by the known exponent at 7, and 55 has two prime bases.

For a component $x$, its Euler multiplier is $1+1/x$. If any odd component is at least 121, the other nine multipliers are bounded using the nine smallest eligible values 3, 7, 13, 19, 25, 31, 37, 43, 61. The full Euler product, including the binary factor, is then at most 104960/52503, strictly below 2. If 43 is absent, the ten smallest eligible values are 3, 7, 13, 19, 25, 31, 37, 61, 67, 73. The resulting upper bound is 1784320/895053, again below 2.

The candidate must therefore contain the component 43, with every odd component below 121. Since 11 divides 44, the Euler identity forces 11 to divide the integer. Its component cannot be 11 because that is 2 modulo 3. Its next possible size is 121. This contradiction proves the parity restriction. The existence of an eleven-prime unitary-perfect integer with even binary exponent remains open in this result.

The four Lean sources are arranged in dependency order. Run the commands below from the pinned formal-conjectures checkout, with the source files in the directory given as the first argument.

```sh
proof_dir=$1
for module in UnitaryElevenSimpleStandalone UnitaryElevenOddWindow UnitaryElevenOddRow UnitaryElevenOddCanonical
do
  lake env lean -R "$proof_dir" -o ".lake/build/lib/lean/$module.olean" "$proof_dir/$module.lean" || exit 1
done
```

The earlier finite-component proof credits @Salofe for the Euler-product proof, Mikko Nyman for the dyadic valuation argument, and @rodolfoquint for valuation lemmas. The new argument uses two exact rational bounds and the divisor 11 of 44. [Earlier verification of the simple 3 and 7 components](https://github.com/Denyven/open-math-agents/tree/2042dccb90f10441a24b29063221a50344a5c5c5/notes/Erdos1052-eleven-components)
