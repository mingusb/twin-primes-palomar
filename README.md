# A Calculator for Twin-Prime Bounds

**Brian Mingus** · [Paper](https://github.com/mingusb/twin-primes/blob/fb35efd436e8e301720b9afee77a03ee2199bfa1/PrimeWindows-Research.pdf) · [All 261 proof links](https://github.com/mingusb/twin-primes/blob/fb35efd436e8e301720b9afee77a03ee2199bfa1/paper/PROOFS.md) · [Index of 2,034 distinct theorems](paper-index.tsv)

## How much do the summaries force?

At each sieve cutoff the count table records a pool of survivors with three-factor partners excluded, and a separate count of those three-factor partners. Both populations can only decrease along the cutoff order. The twin count and the count of close products are common to the rows. Each row places a floor on the total, a ceiling on triples, a limit on the far fraction and up to two score restrictions. The question is how small the common twin count can be given just these constraints.

The five statements in [Challenge.lean](Challenge.lean) cover the paper’s **chain** and **zero** anchors. Their proofs are in [Solution.lean](Solution.lean). The index links every paper theorem to its source. Registry coverage depends on which statements each configuration selects.

* **iff_tests.** Propagate triple ceilings forward and residual lower bounds backward. The remaining feasibility question reduces to checking a shared lower bound and the score inequalities at each cutoff, including the case where the pool equals the twin count.
* **exact_minimum.** The greatest of zero, the shared requirement after subtracting the allowance for close products, and the local score bounds gives the exact lower endpoint. Every value at or above it is feasible.
* **attained.** The endpoint itself admits a table. A larger universal lower bound would exclude this witness.
* **monotone.** Improving the summaries or decreasing the allowance for close products cannot make the guaranteed bound smaller.
* **no_separator.** When every far fraction and first score ceiling equals one and the optional score is absent, the summaries permit zero twins.

These results assume admissible inputs, a nonnegative close allowance and a finite nonempty preorder. They hold over any linearly ordered field. The relaxation allows fractional counts. Attainment concerns a table in this model, which need not come from an actual prime interval. The theorems give no unconditional infinitude result.

## How many actual pairs does the example contain?

For prime starts above 4,096 and at most 8,192, keep a start when its partner’s least prime factor exceeds the chosen power of 8,194. A close semiprime n has n^99 at most the 200th power of its least prime factor. This experiment separates a prediction from a direct count.

* **measurements.** At the one-quarter cutoff the common close count is 2, the far count is 63 and the pool has 135 starts. At the three-elevenths cutoff the sieve keeps 128 starts, four with three-factor partners.
* **recovered.** In the first summary the far count is at most 7/15 of the pool and the close count is at most two. In the second summary at least 128 starts survive and at most four are triples. The nesting inequalities force at least 65 twins.
* **direct.** Counting starts whose two numbers are prime gives 70. This computation is independent of the lower-bound proof.
* **sharp.** In the nonnegative integer summary model, separate witness tables allow zero twins when given either summary alone. With both summaries one table achieves 65, and every admissible table has at least 65. This establishes optimality for those constraints only.

[Statements](MeasuredChallenge.lean) · [Proofs](MeasuredSolution.lean) · [Comparator](measured/comparator.json) · [Scope and provenance](measured/formalization.yaml)

## Splitting a modulus into three groups

Can a list of logarithmic factor sizes be divided among three groups subject to simultaneous capacity constraints? For lists satisfying the prefix square inequalities, we prove the fixed and delayed packing branches, including a bounded transfer between groups. We also show how to add a small extra factor and retain explicit positive margins. These finite inequalities isolate the packing argument used by the twin-prime calculator.

* **selected.** Reserve a sublist for the middle group and divide the remainder between the outer groups.
* **flexible.** If every entry is at most t, a single transfer of at most t suffices to pack the full list.
* **delayed.** After reserving the first factor and fitting a prefix, the small tail can use the same limited transfer.
* **attach.** A new exponent between zero and z/2 can be added while retaining final margin z/40.
* **fixed_branch.** An admissible selected sublist and the stated exponent bounds give a packing with intermediate margins.
* **delayed_branch.** An initial factor, a controlled prefix and a small tail give a packing under the alternative exponent budget.

[Statements](PackingChallenge.lean) · [Proofs](PackingSolution.lean) · [Comparator](packing/comparator.json) · [Scope and provenance](packing/formalization.yaml)

## How many noisy readings determine the count?

Weight each prime p in (X, 2X] by r to the power Ω(p+2)−1, where Ω counts prime factors with multiplicity. The constant coefficient counts twin starts. We prove a uniform bound of 8.26 on error amplification and give a near-optimal sampling rule. At X = 10^12, seven readings with absolute error at most 1/20 suffice. Six can be ambiguous in the larger class of integer histograms with the same population bound.

The links below go to the corresponding proofs. A pair of indistinguishable histograms need not occur in the primes. None of these results asserts an unconditional asymptotic estimate for the readings.

* [Recovering the constant coefficient from positive weighted sums](MomentSolution.lean#L554) · 13 results
* [Exact recovery with absolute errors in every sample](MomentSolution.lean#L327) · 9 results
* [Recovery after either an odd or an even step](MomentSolution.lean#L1680) · 7 results
* [Seven readings suffice at a trillion](MomentSolution.lean#L1265) · 8 results
* [Two tables which agree within the observation error](MomentSolution.lean#L1487) · 12 results
* [Optimal to within one reading and exact at a trillion](MomentSolution.lean#L1611) · 10 results
* [An optimal adaptive pair of cancellations](MomentSolution.lean#L897) · 12 results
* [Consistency between adjacent sums](MomentSolution.lean#L771) · 2 results

[Statements](MomentChallenge.lean) · [Proofs](MomentSolution.lean) · [Comparator](moment/comparator.json) · [Scope and provenance](moment/formalization.yaml)

## Reproduction and provenance

Run `lake exe cache get` and `lake build` using the pinned toolchain. Only the statement modules have intentional proof holes. The proofs rely on propositional extensionality, classical choice and quotient soundness. The [first configuration](comparator.json) selects the five model theorems. The solution brings the required definitions and lemmas from [Surface](https://github.com/mingusb/twin-primes/blob/fb35efd436e8e301720b9afee77a03ee2199bfa1/calculator/Surface.lean) together with the [Chain](https://github.com/mingusb/twin-primes/blob/fb35efd436e8e301720b9afee77a03ee2199bfa1/calculator/Chain.lean) argument. The original arithmetic development is unnecessary for this ordered-field proof.

The [source index](paper-index.tsv) gives the original file and line for every indexed declaration. Its source builds are the main development (core), the close-range bounds (strip), the recurrence calculation (recurrence), and the gap-two development (lift).

Brian Mingus directed this work with OpenAI Codex assistance in research, proofs, code, writing and review. Human review of the paper is partial. There has been no independent human peer review. See [formalization.yaml](formalization.yaml) for the exact scope.

The original Lean code in this repository is released under [MIT](LICENSE). The linked article and external dependencies retain their respective terms.
