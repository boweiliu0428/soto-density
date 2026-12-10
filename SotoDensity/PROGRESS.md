# Fukś–Gómez Soto · Finite-radius Conjecture 1

The target is `refutes_fair_finite_radius` in [Conjecture.lean](Conjecture.lean). Starting from the prescribed limit-set realization, it refutes the fair-input instance of the conjecture using the authors’ normalized finite-word distance. A single fair-input counterexample refutes the universal Bernoulli-input assertion.

## What the premise says

`SegmentRealization` says there is a finite-radius binary local rule whose fair-input laws have exactly the segment of mixtures of the all-zero and all-one configurations, with weight on all ones between zero and one half, as weak limit set. This is the external instance of Hellouin de Menibus and Sablik’s Corollary 8. It is a named proposition used as a theorem argument. The paper’s automaton construction and its general computability theorem are external to this library. The short note supplies the mathematical specialization to this computable segment.

## Checked derivation

| Source | Result |
| --- | --- |
| [Binary.lean](Binary.lean) | A finite-radius binary rule on the two-sided shift, actual infinite fair product measure, weak topology on probability laws, clopen density and flip events, and zero mass of the word 01 for every mixture. |
| [Segment.lean](Segment.lean) | The segment is compact and connected. A rational grid with denominator 2N approximates every mixture weight to within one grid step. |
| [Omega.lean](Omega.lean) | A continuous map sends a compact orbit’s limit set onto itself. Continuous observations send the limit set to its exact image. |
| [Modes.lean](Modes.lean) | A finite complex exponential sum with vanishing first differences converges. The same implication holds for an asymptotically equivalent sequence with vanishing differences when the bases lie in the closed unit disk. |
| [Distance.lean](Distance.lean) | The light cone of the nth iterate has radius at most n times the rule radius. The one-step flip probability is exactly the number of disagreeing common-window words divided by the total number of words. |
| [Counterexample.lean](Counterexample.lean) | Invariance forces both constant configurations to be fixed. The flip probability tends to zero, the one-density has limit set [0,1/2], and every finite exponential approximation fails. |
| [Conjecture.lean](Conjecture.lean) | The realization implies the negation of the fair-input finite-radius conjecture with the original word-count distance. |

The library concerns the implication of the 2013 theorem. The distinct explicit radius-at-most-ten particle rule and its sharp density constant are outside this verification. Radius one remains a separate question. The compilation, kernel replay and axiom results are recorded in the [verification log](../verification.txt).
