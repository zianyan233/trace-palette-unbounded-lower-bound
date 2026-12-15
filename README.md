# Unbounded palettes for distinguishable trace colorings

[Preprint (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source question](TARGET.md) · [Adversarial review](REVIEW.md) · [Status](STATUS.md)

**Every fixed number of colors fails on some finite collection of languages.** This answers the second open problem in §5 of [Charikar, Kleinberg and Pabbaraju, COLT 2026](https://proceedings.mlr.press/v336/charikar26b.html). They asked for a lower bound beyond three colors for the distinguishable coloring condition.

For each subset $S$ of a $k$-letter alphabet, take the language $L_S$ containing the empty word and the one-letter words in $S$. A trace lists the colors of all prefixes, including the empty word. For any finite palette, once $k$ is sufficiently large, every assignment of trace colorings to these languages admits

$$
S\subsetneq T \quad\text{with}\quad
\operatorname{tr}_{L_S}(x)=\operatorname{tr}_{L_T}(x)
\quad\text{for every }x\in L_S.
$$

The lower bound concerns pairwise distinguishability. Finite languages remain identifiable in the limit by recording the words seen so far.

## Why a collision is unavoidable

Write down the root color and the list of letter colors in alphabet order. Finite Ramsey theory gives a large subalphabet on which each record depends only on subset size. Higman's lemma forces two records with the same root and a subsequence match. Selecting exactly those positions in the larger subset gives a strict inclusion with agreement on every observed prefix.

The paper also compares the minimum palette size $s(k)$ for this family with the worst-case size $d(k)$ over all countable collections. Define $H(q)$ to be the maximum number of pairs $(r_i,w_i)$, starting at $i=0$, with a tag and a length-$i$ word over $q$ colors, for which no earlier word embeds as a subsequence of a later word with the same tag. Put $h(k)=\min\{q:H(q)>k\}$. Theorem 3 gives

$$
h(k)-1\le s(k)\le h(k),\qquad
s(k)\le d(k)\le\min\{k+1,h(k)+34\}.
$$

The bound $k\ge H(4)$ suffices to force more than three colors. This is a computable, extremely large threshold. The smallest such alphabet size remains undetermined.

## Verification

| Artifact | Scope |
| --- | --- |
| [Lean proof](lean/TracePalettes.lean) · [Audit](lean/Audit.lean) · [Build log](lean/build.log) | The complete unboundedness theorem, using iterated ultrafilters and Mathlib's Higman lemma. The proof covers all assignments of trace colors. |
| [Exact checks](verification/verify.py) · [Log](verify.log) | Exhaustive small instances, counter and subsequence tests, and 1,569,750 strict inclusions for the upper construction. |
| [Paper](paper/main.pdf) | Finite proof of unboundedness, quantitative threshold and upper construction. The quantitative refinement is proved on paper. |

From the repository root, run the following commands. The Lean build uses Lean and Mathlib v4.35.0, with dependency revisions fixed in the Lake manifest. The wrapper serializes the build and axiom audit with the sprint lock. Python needs only the standard library.

```sh
./lean/check.sh
./verification/check.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

## Citation

Yuanhongde Wang. *Unbounded palettes for distinguishable trace colorings*. Independent preprint, December 2026. [CITATION.cff](CITATION.cff) · [MIT license](LICENSE)

AI assistance was used in the proofs, writing, formalization and internal review.
