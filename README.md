# finite-information

[![CI](https://github.com/moenarch-research/finite-information/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/finite-information/actions/workflows/ci.yml)

Shannon’s information theory for random variables with finitely many values, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/finite-information/)** · [all definitions and theorems](https://moenarch-research.github.io/finite-information/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`FiniteInformation.Basic`](FiniteInformation/Basic.lean) | random variables on a finite probability space, their laws and marginals; independence and conditional independence without division |
| [`FiniteInformation.RelativeEntropy`](FiniteInformation/RelativeEntropy.lean) | Gibbs’ inequality with its case of equality; relative entropy, its data processing inequality, and agreement with Mathlib’s `klDiv` |
| [`FiniteInformation.Entropy`](FiniteInformation/Entropy.lean) | entropy, conditional entropy and mutual information; chain rules; `H ≤ log |A|`; conditioning reduces entropy; when each of these is 0 or an equality |
| [`FiniteInformation.DataProcessing`](FiniteInformation/DataProcessing.lean) | conditional mutual information; the data processing inequality and sufficient statistics; Fano’s inequality |
| [`FiniteInformation.Coding`](FiniteInformation/Coding.lean) | the source coding bound for uniquely decodable codes; Shannon’s code lengths |

For example:

```lean
theorem condEntropy_eq_zero_iff :
    condEntropy p X Y = 0 ↔ ∃ f : B → A, ∀ ω, p.weights ω ≠ 0 → X ω = f (Y ω)

theorem mutualInfo_le_of_condIndep (h : CondIndep p X Z Y) : mutualInfo p X Z ≤ mutualInfo p X Y

theorem fano (h : CondIndep p X X' Y) :
    condEntropy p X Y ≤ binEntropy (errorProb p X X') +
      errorProb p X X' * log (Fintype.card A - 1)

theorem entropy_le_log_mul_length (hc : c.Injective) (hu : IsUniquelyDecodable (Set.range c)) :
    entropy p ≤ log (Fintype.card D) * ∑ a, p.weights a * (c a).length
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "FiniteInformation"
git = "https://github.com/moenarch-research/finite-information"
rev = "v0.1.0"
```

Then `import FiniteInformation`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Everything is finite: the probability space and the sets of values. A distribution is a point of Mathlib’s `Convexity.StdSimplex ℝ Ω`. Logarithms are natural, so the unit is the nat.

`relEntropy` is a real number. If the first distribution gives weight to a point where the second one does not, it is not the usual value `∞`, and it can be negative. The theorems exclude this case, and `klDiv_measure` covers it.

The source coding bound is a lower bound. That codes with Shannon’s lengths exist is not proved: for this one needs the converse of Kraft’s inequality, which Mathlib does not have. Typical sequences, channel capacity and the coding theorems for long blocks are not covered.

## Related work

* [infotheorylib](https://github.com/matteonerini/infotheorylib) follows three textbooks and goes much further: network information theory, differential entropy, channel and rate distortion theorems. It contains the subjects of this library, also for finite probability spaces. It proves the converse of Kraft’s inequality and that codes with Shannon’s lengths exist, which is missing here.
* [LeanInfoTheory](https://github.com/serhatemrecoban/LeanInfoTheory), [information-theory](https://github.com/FujiHaruka/information-theory) and [lean4-information-theory](https://github.com/vltanh/lean4-information-theory) contain entropy, mutual information and Fano’s inequality, and go on to channel coding theorems.
* [lean-finite-entropy](https://github.com/Egly443/lean-finite-entropy) has entropy and relative entropy of weights on finite sets, for use in counting proofs, with estimates for binomial coefficients. [lean4_information_theory](https://github.com/wellecks/lean4_information_theory) has the first facts on entropy, and several other divergences.
* [cslib-frontier](https://github.com/cslib-community/cslib-frontier) has the converse of Kraft’s inequality for infinite sequences of lengths.
* Mathlib has the Kullback–Leibler divergence of measures, the binary entropy function and the Kraft–McMillan inequality. This library uses them.

This library is small. Its distributions are points of Mathlib’s standard simplex, and it states when the main bounds on entropy are equalities.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests compute textbook examples, such as a joint distribution from Cover and Thomas, the binary symmetric channel, and a code that reaches the bound. They also give counterexamples for theorems without their hypotheses.

## References

* C. E. Shannon, *A mathematical theory of communication*, Bell System Technical Journal 27 (1948)
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd edition, Wiley, 2006

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
