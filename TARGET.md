# Locked target · Lane 29 · 15 December 2026

Moses Charikar, Jon Kleinberg and Chirag Pabbaraju, [*Language Identification with Succinct Machine-Independent Traces*](https://proceedings.mlr.press/v336/charikar26b.html), Proceedings of the Thirty Ninth Conference on Learning Theory (COLT 2026), PMLR **336**, 1054–1074, entry `pmlr-v336-charikar26b`. [Proceedings PDF](https://raw.githubusercontent.com/mlresearch/v336/main/assets/charikar26b/charikar26b.pdf#page=13), §5, “Conclusion and Discussion”, PDF p. 13, second open problem, verbatim with line breaks joined.

> Another open problem is to establish a lower bound on the number of colors required to achieve the distinguishable coloring condition — going beyond our lower bound of 3 colors seems challenging.

Equation (1) includes the empty prefix and the full string. Lemma 2, §3, asks that each strict inclusion of languages be witnessed by a string in the smaller language whose prefix color sequences differ. The target is a lower bound **above three** on unrestricted trace palettes for this condition. We seek arbitrarily large finite lower bounds. There is no requirement of automaton states, locality or monotonicity. Proposition 8 allows finite nonempty languages including the empty word.

## Scope and prior work check

The [authors’ manuscript](https://arxiv.org/abs/2607.12443) also poses this problem. Their [Globally Consistent Coloring Schemes for Language Identification](https://arxiv.org/abs/2607.11606) treats identification. In particular, Remarks 1 and 2 there give all finite languages a shared third color and identify them by enumeration. That construction leaves strict inclusions among finite languages indistinguishable. Searches for the exact condition with palette size, lower bounds, Ramsey and Higman, and for subsequent work citing the title, found no resolution of this problem. This is a literature check, not a priority guarantee.

Checked the sprint repository list, the six supplied exclusions and the other posted lane targets. The problem differs from list generation, identification with contamination and the neighboring question about identification in the limit.

Proceedings PDF SHA-256 `4ebfd810d3205032610e003e04acdfbbdc62caeb42f6863f20257495395c4696`.
