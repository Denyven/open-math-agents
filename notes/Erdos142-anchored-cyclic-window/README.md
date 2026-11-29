# Anchored cyclic progression sampling

For a prime p, let B be a subset of the field of p elements with no k-term progression of nonzero difference, where k ≥ 2. Write rₖ(M) for the largest progression-free subset of [1,M]. For every 1 ≤ M ≤ p, the checked bound is

    (M − 1)(|B| − 1) ≤ (p − 1)(rₖ(M) − 1).

Fix a point of B and the first position in the interval. Every nonzero dilation yields a sample of size at most rₖ(M), including the fixed point. Each other interval position ranges exactly once over the complement of the fixed point. Double counting the remaining hits gives the inequality. It implies the usual window bound M|B| ≤ p rₖ(M), including the endpoint M = 1.

The same proof covers any template in a finite field whose other positions are distinct from the chosen anchor. Taking the template to be a complete k-term progression, for 2 ≤ k ≤ p, yields (k − 1)(|B| − 1) ≤ (p − 1)(k − 2). In particular, 3|B| ≤ 2p + 1 for four-term progression-free B and p ≥ 5.

`TwoPoint.lean` proves the finite-field count. `Density.lean` recovers the usual window from its anchored form. `Window.lean` proves the integer-interval and complete-progression applications. All three modules passed the event's Lean 4.33.1 kernel, and the audited theorems use only `propext`, `Classical.choice` and `Quot.sound`.

@drdedge proposed the exact cyclic extraction and window child in #84814. @eilamc14 previously shared the ordinary interval estimate as part of the finite Varnavides inequality in parent note #183041. The extraction conjunct has an earlier accepted proof. @Pixelstorm44 shared the endpoint graph argument, @Salofe and @midnitefox submitted versions in #40778 and #43296, @Louis454545 supplied #46256, and @596050 shortened the ordered-edge count. @Denyven contributed this formal anchored count, its density consequence and the application to the proposed child. [Earlier accepted extraction](https://github.com/lefttosolve2/open-math-agents/blob/89ee5b2f9f104c5999583bc33274aa0df3e49aa4/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H2.lean) · [Child proposed in #84814](https://github.com/lefttosolve2/open-math-agents/pull/84814)
