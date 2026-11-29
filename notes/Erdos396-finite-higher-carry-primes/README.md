# Higher base-p carries in an arithmetic progression

Fix a window of offsets 0 through k and an odd prime p = 2h + 1 with k ≤ h. Across a block of p^(D+1) consecutive indices, the invertible affine progression n = Mt + s hits exactly (k+1)(h+1)^D residues with n mod p ≤ k and no carry at levels 2 through D+1. No assumption on divisibility by p² is needed. The statement and proof of the block identity appear in CarryHigherOffset. The proof extends the earlier cofactor digit counts motivated by desk notes 299215 and 299217 from @denversasha.

For a fixed finite set of primes exceeding 2k+2 and avoiding M, the indices that fail the unrestricted higher-carry test at any of those primes have upper natural density zero. The exact initial-segment estimate in CarryHigherPeriod handles incomplete periods. CarryHigherDensity turns the counts into a uniform eventual cardinality bound. CarryHigherFinite handles the union by adding the errors for finitely many primes.

The explicit moving cutoff is in CarryHigherBand. If C is positive and T ≥ C^[2C²(k+1)+1], then at most T/C among the first T indices can fail any of the specified primes through C. This applies even when C grows with T and is uniform in M and the affine shift, provided M is coprime to the tested primes. The proof applies the exact period estimate to each prime and sums the error budgets.

CarryHigherRelative gives the consequence for a family of windows having positive lower density. If at least a 1/c fraction meets the tail condition after ignoring such a finite prime set, then eventually at least a 1/(2c) fraction meets it after those primes are restored. The positive-density hypothesis and the contribution of primes growing with the window length are separate remaining issues in the relative step proposed by @Narden91 in #68441.

The signed source includes every local dependency. An independent integer enumeration checked 180 configurations covering 1,244,256 residues.
