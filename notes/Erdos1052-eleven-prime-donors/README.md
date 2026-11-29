# Where the single factor of three can come from

Let n be unitary-perfect with exactly eleven distinct prime factors. Among the maximal odd prime powers dividing n, exactly one has a successor divisible by 3. That component is either 5 or 11, with exponent one in n. Thus the shift supplying 3 is either 6 or 12.

The formal conclusion is ElevenSurvivors.five_or_eleven in UnitaryElevenSurvivorTwo.lean. The other source files contain its dependencies. The proof uses the even exponent of 2 and the simple factor 3, giving a budget of exactly one factor of 3 in the shifted product. Ordered rational product bounds restrict the exceptional component and force small components in its larger cases. The divisibility of their successors rules out overlapping suppliers. For the candidates 23 and 29, 19 forces the prime 5, and another product bound forces the component 25. The last two prefixes then close by finite recurrence using integer arithmetic in Lean.

The pinned Lean checker reports only propext, Classical.choice and Quot.sound for the final theorem. The two surviving cases remain open. This is a necessary condition for eleven-prime solutions.
