# Prescribing limit sets of periodic functions

**Letian Cheng** · Research draft · 19 December 2026

[Five-page paper](paper.pdf) · [Lean proof](Steinhaus162.lean) · [Verification and prior work](NOTES.md) · [LaTeX source](paper.tex)

## Steinhaus's second question

On 3 July 1937, Hugo Steinhaus asked in [Scottish Book Problem 162](https://www.osti.gov/servlets/purl/7218289#page=51) whether uniformly bounded measurable functions with respective periods $1/n$ must have almost everywhere constant upper and lower limits.

**The answer is no.** A single sequence taking only the values $-1,0,1$ suffices. Every point of one interval sees both signs infinitely often. On a set of positive measure in another interval every term vanishes.

The proof splits an interval into cells, assigns a different prime to each cell, and adds all translates required by that prime. The Chinese remainder theorem makes each translation change at most one digit. By choosing the cells from two sums of digits, we force all translates that reach the second interval into two small exceptional sets per block.

## What is proved

The [Lean file](Steinhaus162.lean) proves the three-valued counterexample and the negation of the [general assertion](https://github.com/Functor-Foundation/scottish-book/blob/3b3f0b51282389a4199d029e2d7769605f7503fe/FormalConjectures/ScottishBook/162.lean#L106-L121). The first question of Problem 162 concerns dilates of one fixed function, for which Banach's theorem applies.

The paper also gives these extensions by mathematical proof.

- Every measurable subset of the circle is, up to a null set, the limsup of sets with periods $1/n$. A prescribed set of allowed indices works for all targets exactly when it contains infinitely many pairwise coprime integers.
- Bounded measurable functions $\ell,u$ occur as the almost everywhere lower and upper limits exactly when $\operatorname{ess\,sup}\ell\leq\operatorname{ess\,inf}u$. Real trigonometric polynomials of least positive period $1/n$ suffice.
- For a compact metric target, a measurable family of nonempty compact sets occurs as the pointwise cluster sets almost everywhere exactly when some fixed point belongs to almost all the sets.

## Reproduction

The project pins Lean 4.35.0-rc2 and Mathlib in [lakefile.toml](lakefile.toml). With Lean and Lake available, run

```sh
lake update
lake exe cache get
lake build Steinhaus162
lake env leanchecker --verbose Steinhaus162
lake env leanchecker --fresh Steinhaus162
```

The last check replays the proof from a fresh environment and can take several minutes. Both main theorems print the axiom list `[propext, Classical.choice, Quot.sound]`. See [the verification record](NOTES.md#lean-verification) for the commands run locally.

To rebuild the PDF, run `pdflatex -halt-on-error paper.tex` twice with the TeX Gyre Termes fonts installed.
