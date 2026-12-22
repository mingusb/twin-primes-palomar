# A Calculator for Twin-Prime Bounds

**Brian Mingus** · [Paper](https://github.com/mingusb/twin-primes/blob/fb35efd436e8e301720b9afee77a03ee2199bfa1/PrimeWindows-Research.pdf) · [All 261 proof links](https://github.com/mingusb/twin-primes/blob/fb35efd436e8e301720b9afee77a03ee2199bfa1/paper/PROOFS.md) · [Index of 2,034 distinct theorems](paper-index.tsv)

## How much do the summaries force?

At each sieve cutoff the count table records a pool of survivors with three-factor partners excluded, and a separate count of those three-factor partners. Both populations can only decrease along the cutoff order. The twin count and the count of close products are common to the rows. Each row places a floor on the total, a ceiling on triples, a limit on the far fraction and up to two score restrictions. The question is how small the common twin count can be given just these constraints.

The five statements in [Challenge.lean](Challenge.lean) cover the paper’s **chain** and **zero** anchors. Their proofs are in [Solution.lean](Solution.lean). The full paper index is a guide to the source, not a claim of registry coverage.

* **iff_tests.** Propagate triple ceilings forward and residual lower bounds backward. The remaining feasibility question reduces to checking a shared lower bound and the score inequalities at each cutoff, including the case where the pool equals the twin count.
* **exact_minimum.** The greatest of zero, the shared requirement after subtracting the allowance for close products, and the local score bounds gives the exact lower endpoint. Every value at or above it is feasible.
* **attained.** The endpoint itself admits a table. A larger universal lower bound would exclude this witness.
* **monotone.** Improving the summaries or decreasing the allowance for close products cannot make the guaranteed bound smaller.
* **no_separator.** When every far fraction and first score ceiling equals one and the optional score is absent, the summaries permit zero twins.

These results assume admissible inputs, a nonnegative close allowance and a finite nonempty preorder. They hold over any linearly ordered field. The relaxation allows fractional counts. Attainment concerns a table in this model, which need not come from an actual prime interval. The theorems give no unconditional infinitude result.

## Reproduction and provenance

Run `lake exe cache get` and `lake build` using the pinned toolchain. Only the statement module has intentional proof holes. The solution relies on propositional extensionality, classical choice and quotient soundness. [Comparator](comparator.json) selects the five public theorems. The solution brings the required definitions and lemmas from [Surface](https://github.com/mingusb/twin-primes/blob/fb35efd436e8e301720b9afee77a03ee2199bfa1/calculator/Surface.lean) together with the [Chain](https://github.com/mingusb/twin-primes/blob/fb35efd436e8e301720b9afee77a03ee2199bfa1/calculator/Chain.lean) argument. The original arithmetic development is unnecessary for this ordered-field proof.

The [source index](paper-index.tsv) gives the original file and line for every indexed declaration. Its source builds are the main development (core), the close-range bounds (strip), the recurrence calculation (recurrence), and the gap-two development (lift).

Brian Mingus directed this work with OpenAI Codex assistance in research, proofs, code, writing and review. Human review of the paper is partial. There has been no independent human peer review. See [formalization.yaml](formalization.yaml) for the exact scope.

The original Lean code in this repository is released under [MIT](LICENSE). The linked article and external dependencies retain their respective terms.
