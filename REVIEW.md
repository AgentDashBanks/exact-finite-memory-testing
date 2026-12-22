# Independent review of Theorems 1, 3 and 4

Please report which checks you performed. A counterexample or a discrepancy in the stated model is particularly valuable.

## Mathematical review

1. Read Section 1 and compare it with src/Review.lean and evidence/Review.log. Trace both truths through Graph.Pin, the distribution, the readout and the two maxima. Pay attention to time averaging, the order of limits, the number of states and the absence of a clock. Would changing to a designated start or a Bayes average affect the claim?
2. Try to disprove (5). A witness needs the odds x, the finite widths s with 1 ≤ sᵢ ≤ i, and a certified positive excess. A near-zero numerical excess alone is inconclusive. Verify boundary resets in the repetition argument and the reverse implication through the closed convex hull. See PROOF-GUIDE.md.
3. Check both sides of each junction. Focus on the graph potentials at indices 2 and 3, the interpolation loss at odds 3001/864, the exchange signs in (6)–(7), and the hypotheses at indices 4, 11 and 60. Check that the last estimate is uniform and that no periodicity restriction survives the reduction.
4. Separate the new limit from Corollary 2. Check the analytic argument on open intervals and the invoked integer-odds result in the earlier paper. Flag prior art for the same model and any inaccurate comparison.

5. Check the complement of the readout, the distinction between extended and ordinary exponents, and both implications of all_corners. Compare the one-sided derivatives with the graph. Are the conclusions restricted to known sensor orientation?

## Reproduction review

Use the README on a separately provisioned machine with an empty project output directory. Record the distribution SHA-256 before extraction. Inspect the runner and theorem before building. Compare the theorem, definitions and four axiom reports with evidence/Review.log. The saved object hashes describe one host only. Do not require compiled binaries on different platforms to be identical.

## Suggested reply

- Review scope and any conflicts of interest
- Distribution SHA-256, OS, Lean version, mathlib revision, dependency provenance
- Fresh or resumed run, command, elapsed time and exit status
- Number of unique completed modules and final theorem log, or first failing module and diagnostic
- Agreement or discrepancy between Section 1 and the formal statement
- Mathematical objections with equation or file references and any counterexample
- Missing citations, changes requested and checks still outstanding

Please redact personal paths from logs before sharing. A successful build alone leaves the interpretation and prior-art questions open.
