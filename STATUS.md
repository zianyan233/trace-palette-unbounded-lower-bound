STATUS: SOLVED

The second open problem in [Charikar, Kleinberg and Pabbaraju, COLT 2026, §5](TARGET.md) asks for a lower bound beyond three colors for the distinguishable coloring condition. The answer is unbounded as alphabet size grows. For every fixed finite palette, all sufficiently large alphabets admit a finite obstructing collection consisting solely of languages containing the empty word and some subset of the one-letter words.

- [Theorem 1](paper/main.pdf) gives the finite Ramsey proof. [TracePalettes.unbounded](lean/TracePalettes.lean) proves the full lower bound by an independent ultrafilter argument. The declaration `beyond_three` specializes it to three colors.
- [Lean build and axiom audit](lean/build.log) passed with Lean 4.35.0 and Mathlib v4.35.0. The proof has no placeholders. All eight audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.
- [Exact verification](verify.log) passed. [Adversarial self-review](REVIEW.md) covers model scope, letter alignment, finite bounds and infinite branches.
- The quantitative estimates and the upper construction in Theorem 3 are paper proofs. The least alphabet size forcing four colors is unknown here. No lower bound for identification in the limit is claimed.

This is an independent preprint. A search for earlier resolutions found none for the locked question. No external review or publication is claimed.
