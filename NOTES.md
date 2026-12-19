# Sources, proof checks and formal scope

## Problem history

- The [original entry in Ulam's translation, pages 45–46](https://www.osti.gov/servlets/purl/7218289#page=51) gives Steinhaus's two questions and Eidelheit's addendum. The first question uses one fixed function evaluated at $nx$. The second allows any measurable uniformly bounded sequence $f_n$ with period $1/n$ at index $n$.
- [Mazur and Orlicz, Studia Mathematica 9 (1940), pp. 13–15](https://www.impan.pl/shop/en/publication/transaction/download/product/93494#page=7) reformulate the second question. Their assertion B concerns **liminf** of sets. In our notation their sets are $G_n=\mathbb T\setminus E_n$. On page 14 they single out the joint conditions $\lambda(G_n)\to 1$ and $\sum_n(1-\lambda(G_n))=\infty$. Section 4 of the [paper](paper.pdf) gives examples with any prescribed intermediate measure of $\liminf G_n$. [Article DOI](https://doi.org/10.4064/sm-9-1-1-16).
- See also Mauldin (ed.), [The Scottish Book, second edition](https://doi.org/10.1007/978-3-319-22897-6), pp. 258–259. The [formal problem file](https://github.com/Functor-Foundation/scottish-book/blob/3b3f0b51282389a4199d029e2d7769605f7503fe/FormalConjectures/ScottishBook/162.lean#L106-L121) records the 2015 remark on the partial answer and labels the general assertion `research open`, with a caveat about subsequent literature. The companion [proof file](https://github.com/Functor-Foundation/scottish-book/blob/3b3f0b51282389a4199d029e2d7769605f7503fe/Funktor/ScottishBook162.lean) proves results for dilates of a single function.

## Search scope on 19 December 2026

Searches by author, question number, variable periods, the limsup formulation and references to the 1940 paper found no earlier solution of the second question. The searches included citation records in OpenAlex and Semantic Scholar, web and preprint searches, and searches of public GitHub repositories, files, issues and commits. The subject searches included “Steinhaus”, “Scottish Book 162”, “periodic functions”, “limsup”, “1/n”, “Mazur and Orlicz” and the Lean theorem name.

Examples of repositories and indices screened include the two files linked above, [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/e2bbe437d3b7b46fea997ce0022f329753b8a96d), [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/129cc053ea1fee2e2c9db2f75b855c92f4bc2283) and its [research branch](https://github.com/1337isnot1337/solved-conjectures/tree/4bbd1fcb25abdd311080964e4c932698e0e4ce4f). Some large repository trees were truncated by GitHub. Text search can miss recent work, scans and results stated in different terminology.

Two older citations could only be checked at the bibliographic level, [Tsuchikura (1950)](https://doi.org/10.2748/tmj/1178245668) and [Sunouchi and Yano (1951)](https://doi.org/10.1090/S0002-9939-1951-0041258-X). The draft makes no claim of historical priority.

## What to check in the proof

1. **Translations.** For $y=x+m/n_i$, all digits other than $i$ are unchanged. If digit $i$ also stays fixed, then $x$ and $y$ have distance less than $1/q$ on the circle. This follows from $a_i\equiv 1\pmod{n_i}$, including when a fractional part wraps around zero.
2. **Exceptional sets.** Each vector sum is defined on the whole circle before cells are selected. The bound on the measure of a rare fiber follows by averaging. No independence of digits or distribution hypothesis is needed. If the digit changes by $t$, the cell equation for that same $t$ sends the translate to the chosen rare fiber.
3. **Limit sets.** Approximation errors are summed over every net point and every stage. Once the countable family of errors is removed in the Borel–Cantelli sense, all target points are approximated simultaneously. Equation (1) handles a single periodic set at a time. The smallness of individual sets comes from splitting each target between two semicircles.
4. **Periods.** Translation invariance suffices for the printed question. Section 4 also enforces the least positive period in the real case by keeping a nonzero first Fourier coefficient before dilation. The resulting summable approximation error leaves the cluster sets unchanged almost everywhere.

## Lean verification

[Steinhaus162.counterexample](Steinhaus162.lean#L340) supplies a single Borel sequence for which neither the upper nor the lower limit equals a constant almost everywhere. [Steinhaus162.not_general](Steinhaus162.lean#L397) negates the general assertion with the same quantifiers as the linked problem file. Both statements use Lebesgue measure on the real line. Lean indexes from zero. The extra term is immaterial and the period hypothesis in the negated statement starts at one.

The proof uses the fixed ternary construction of Section 5. See [digit separation](Steinhaus162.lean#L83), [the single-digit update](Steinhaus162.lean#L122), [the measure bounds](Steinhaus162.lean#L145), [one block](Steinhaus162.lean#L202) and [the countable union](Steinhaus162.lean#L272). The general covering lemma, cluster-set classification, allowed indices and polynomial refinement remain paper proofs.

The verification used Lean 4.35.0-rc2, compiler `11acb17ec6b07a8f9e9173e6845197929540936b`, with prebuilt Mathlib. The eleven direct Mathlib imports, its toolchain, Lake file and manifest matched the Git blobs at [the pinned revision](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55). The following commands succeeded in an isolated directory with these builds and their dependencies on `LEAN_PATH`.

```sh
lean -DwarningAsError=true -o Steinhaus162.olean Steinhaus162.lean
leanchecker --verbose Steinhaus162
leanchecker --fresh Steinhaus162
```

An additional file importing the compiled module returned the same axiom lists.

```text
'Steinhaus162.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Steinhaus162.not_general' depends on axioms: [propext, Classical.choice, Quot.sound]
```

SHA-256 of the verified source with LF line endings

```text
8ad85041e3f61edaedcda8f83e0c4146fb45e6472f0a145890d3d950f2a36a12
```
