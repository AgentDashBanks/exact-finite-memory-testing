# Proof guide for the base exponent and full extension

This is a reading guide for the attached formal proof. The full proof includes the finite certificates in the source tree. The base module paths below are relative to src/. Some upstream files contain conditional statements for earlier stages. Begin at Review.lean to see which hypotheses survive.

## Statement and definitions

- [SharpT/Graph.lean](src/SharpT/Graph.lean) gives a finite set V and two total functions closed on V. Their values off V do not affect the process. [SharpT/Ergodic.lean](src/SharpT/Ergodic.lean) defines the label law, distribution recursion, error, worst truth and initial state, and infimum OPT. The sum in errT starts at time 1. A state count N is a count of possible internal states, not the number of bits.
- [SharpT/Achievable.lean](src/SharpT/Achievable.lean) defines Grade.exponent by liminf. [Frontier/ExactBlocks.lean](src/Frontier/ExactBlocks.lean) proves all_machine_limits. [StrideAll.lean](src/StrideAll.lean) proves exact_full for every real p in the open interval (1/2,1). Its separate limit_full starts at 2/3. [Review.lean](src/Review.lean) combines exact_full with all_machine_limits, so the ordinary limit in the review theorem covers the full open interval.
- [Frontier/BridgeAll.lean](src/Frontier/BridgeAll.lean) defines L and proves specL, grow, bracketL and limitPoint. [Frontier/BridgeMix.lean](src/Frontier/BridgeMix.lean) defines prediction and proves achievable. The positive root is unique because subtracting the sum from L gives a strictly increasing function with opposite weak signs at 1 and 1+v. No approximation to a root occurs in the final statement.

## From an arbitrary tester to a line

Fix odds x at least 2. Write D = log x. A block is a list of integer widths with 1 ≤ sᵢ ≤ i. The recursion in the note follows from [Frontier/Windows.lean](src/Frontier/Windows.lean), lemma recur. For a block of length n set g = log Zₙ(x)/n and f = log Zₙ(1/x)/n. [Frontier/Cloud.lean](src/Frontier/Cloud.lean) uses translated coordinates (g − D, f + D). Check the reversal of the input to gain in blockPoint before comparing expressions.

The theorem exact_blocks in Frontier/ExactBlocks.lean identifies the maximum of the second coordinate in the closed convex hull under first coordinate ≤ 0 with twice the exponent. This is an equality between an optimization over arbitrary allowed testers and a block optimization. Restricting attention to constant windows alone would give only a construction.

Let β = (fₖ₊₁ − fₖ)/(gₖ₊₁ − gₖ), with gⱼ and fⱼ from the root equation. The points of adjacent constant windows straddle the cost D. Their convex combination lies on the budget line. For the reverse direction, [Frontier/BridgeUpper.lean](src/Frontier/BridgeUpper.lean) defines Fixed and proves upper. The target is

    log Zₙ(1/x) − n fₖ ≤ β (log Zₙ(x) − n gₖ).

The closed half-plane is convex, so this extends from blocks to their closed convex hull. Because β is positive, the largest allowed value on the line occurs at D. A useful simplification is fromBound. If the excess had a positive value for one block, repeating that block would make the excess grow without bound. Hence a uniform additive bound independent of block length is sufficient.

## Where the hard inequalities enter

**Small odds.** For 1 < x < 2, [SupportRange.lean](src/SupportRange.lean) proves first_prediction using L₁ = 1 and L₂² = L₂ + x, and [SharpT/Exact.lean](src/SharpT/Exact.lean) supplies rate_exact. The floor convention sends each integer to the branch on its right. At x = m, Lₘ(m) = m by direct substitution. The left mixture uses weight one and the right mixture weight zero, giving the same value.

**Indices 2 and 3.** The graph comparison uses a potential on finite histories. An edge score is controlled by the change in the potential. The sum along any path has a bounded endpoint contribution. See fixedRoute in [SupportSecondPath.lean](src/SupportSecondPath.lean) and [SupportThirdPath.lean](src/SupportThirdPath.lean). A nodal proof is a witness of the existence of a suitable potential. [RelaxSegment.lean](src/RelaxSegment.lean) interpolates over ordinary adjacent nodes. The actual compiled set has 641 nodes for index 2 and 501 for index 3. The latter includes the shared endpoint at 2981 only once.

On the last portion of branch 3, [StridePoly.lean](src/StridePoly.lean) bounds derivatives from moments of the defining series. [StrideBound.lean](src/StrideBound.lean) controls the score I − βJ in log odds t. Its second derivative is I″ − βJ″ − 2β′J′ − β″J. The lower bound comes from

    129 + 0.08 × 129 + 2 × 0.415 × 22 + 1.2 × 7 = 165.98 ≤ 166.

For a score S with S″ ≥ −166, convexity of S(t) + 83t² bounds the excess over an interpolating chord on [a,b] by 83(t−a)(b−t). This is at most 83(b−a)²/4. For n ≥ 3000, log((n+5)/n) ≤ 5/3000. The cost is less than 58 millionths, while the formal bound spends 59 of the available 60 millionths. Matched edges are handled separately. [StridePath.lean](src/StridePath.lean) proves bridge for any width from one to five in the specified range. StrideAllcover joins endpoints 2981 through 3001 by unit steps and then 3006, 3011, …, 3456 by steps of five. The odds are the indices divided by 864.

**Indices 4 and above.** [SupportReduction.lean](src/SupportReduction.lean) combines bounds at reciprocal arguments. [SupportExchange.lean](src/SupportExchange.lean) compares histories that differ by one replacement. Summing those differences in [SupportBinary.lean](src/SupportBinary.lean) telescopes and reduces the task to windows k and k+1 with a penalty term measuring changes. The binary inequality must hold at arbitrary period. In [SupportSpectrum.lean](src/SupportSpectrum.lean) the spectral comparison ties the total mass of the modes to this change term. Inspect the local-to-global implication in [SupportLocal.lean](src/SupportLocal.lean) and the cost, weight and frequency conditions in [SupportCertificate.lean](src/SupportCertificate.lean).

- For 4 to 10, inspect the varying weights and polynomial bounds in [BandProof.lean](src/BandProof.lean) and [BandJoin.lean](src/BandJoin.lean), then all_small in BandAboveFour.
- For 11 to 59, [BandRegion.lean](src/BandRegion.lean) combines the cost and order bounds into FiniteTests and uses [SupportPoly.lean](src/SupportPoly.lean).
- For all k ≥ 60, [SupportMidExact.lean](src/SupportMidExact.lean) gives tail_order and tail_exact uniformly in k. This is the part covering infinitely many remaining intervals.

**Seams.** [StrideEnd.lean](src/StrideEnd.lean) invokes [BandLow.lean](src/BandLow.lean) through p = 2981/3845 and [BandAboveFour.lean](src/BandAboveFour.lean) from 4/5. In the intervening range the odds have floor 3. StrideAllcover discharges the remaining premise in complete. Review.lean prints the final statement and the axioms so a reader can check for any remaining certificate assumptions.

## What the result does and does not establish

For fixed j, the defining equation for Lⱼ(v) has derivative in L equal to 1 plus a nonnegative sum. Its positive solution depends real-analytically on v > 0. Inside a branch the denominator in the prediction is strictly positive. The formula is therefore analytic there, so there can be no extra interior corners. The nondifferentiability at integer odds uses the separate integer-odds theorem in version 1. The analytic argument is in the article. The extension proves the differentiability classification separately.

The leading asymptotic rate does not give the optimum for a particular finite state count, an exact marginal benefit for each added state, the unique architecture of an optimal machine, or a result for different initialization or noise assumptions. The base snapshot contains the dependency closure of the ordinary limit statement. It excludes intermediate search scripts and unused exploratory work. No historical priority claim is part of this formal proof.


## Closed-interval extension

[Reflection.lean](extension/Reflection.lean) complements truth and readout without changing the transition maps. It proves equality of OPT at reflected parameters for every N, and exact error at the three exceptional values for N ≥ 2. At the center the error sums for opposite truths equal one at every positive horizon. That suffices for the lower bound even without convergence of the time averages.

[Corners.lean](extension/Corners.lean) differentiates the low-odds formula at the center on each side, then invokes the earlier corner proofs at indices 2, 3, 4 and ≥5. [Smooth.lean](extension/Smooth.lean) applies the inverse derivative theorem to a sum of positive powers. This supplies differentiability on every fixed branch.

[FullReview.lean](extension/FullReview.lean) uses an extended-real score with an explicit infinity at zero error. The theorem full_interval proves convergence on [0,1]. The theorem finite_curve links this extended function to Grade.exponent strictly inside (0,1). Only there does all_corners use the ordinary real-valued exponent. It proves both directions of the classification. The two one-sided derivatives at 1/2 are separately certified. The analyticity and divergence arguments in the text are ordinary mathematical deductions.
