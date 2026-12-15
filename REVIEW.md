# Adversarial review

This is a self-review. No independent referee report or priority certification is implied.

## Can the example evade the model?

1. **Finite languages, including the empty word.** Proposition 8 of [the source](https://proceedings.mlr.press/v336/charikar26b.html) uses such languages. Every star contains the empty word. No empty language occurs. There are exactly $2^k$ stars over $k$ letters and every member has at most $k+1$ words.
2. **A learner can just remember all words of a finite language.** Correct for identification in the limit. The second problem in §5 asks for the stronger, pairwise distinguishable coloring condition of Lemma 2. A single agreeing strict inclusion defeats it. The [companion paper](https://arxiv.org/abs/2607.11606), Remarks 1 and 2, permits a common color for finite languages for identification. It has no such separation among those languages.
3. **A different coloring for every language or collection.** The proof allows arbitrary simultaneous choices for all stars in one collection. On the smaller language only the root and the retained one-letter words are observed. Colors outside that prefix set, even if chosen adversarially, cannot help. Lean uses a total map on languages. On a nonempty palette any assignment on the collection extends by a constant off it.

## Attempts to break the lower bound

- **Comparing the wrong coordinates.** An embedding of color words alone is insufficient for an arbitrary coloring. The finite proof first obtains homogeneity separately at every size up to $L$. Only then does it select the subset using the embedding indices. In Lean, `realize_pair` jointly chooses the letters and forces equality for the same functions on the retained coordinates. Neither proof assumes the coloring was invariant under permutations.
- **A spurious match across the root.** The root is a tag compared by equality. It cannot match a leaf. The empty subset still has a tag and yields the singleton language. The argument uses all $L+1$ sizes from zero to $L$ inclusive.
- **Repeated letters or different final alphabets.** In Lean every successive drawn letter is strictly larger than the previous bound. The larger list has no duplicates, so strict length increase implies strict set inclusion. Both events intersect in the same last ultrafilter variable, chosen larger than the sum of all letters. The actual alphabet has at least this size. A collision on an infinite alphabet alone would not suffice.
- **Taking an infinite intersection of large sets.** The finite proof uses a finite bad-sequence tree and finite thinning. The ultrafilter proof uses finite choices for each arity, followed by just one embedding and finitely many intersections. It needs no set homogeneous at every arity simultaneously.
- **An off-by-one in thinning.** An extra surviving point defines the induced colors even for subsets containing the final selected point. At each step the color vector includes the empty subset. The target of the recursive thinning is the same $L$ throughout.
- **Can the proposed search fail to halt?** At level $n$ the next choices are the $q^{n+1}$ tagged words of length $n$. An infinite finitely branching tree would have an infinite branch. Restricting to a repeated tag and applying Higman's lemma forbids that branch. This is a termination argument, with no practical runtime claim.
- **Does the tower comparison assume a hierarchy estimate?** The proof supplies its own four-counter construction. All words have four separators, so an embedding must match them in order. Within a block the available suffix length increases by one per output. Decreasing the outer counter releases one more position. This gives the extra one in the iteration and the final subtraction of one. The new tag prevents interactions with the original sequence. The proof starts at $L\ge8$, checked by an explicit three-color sequence, and handles smaller palettes directly.

## Attempts to break the upper bound

- **Adding a new first child.** If the smaller degree is one, its degree category forbids growth with equal colors. Otherwise the old second child has a visible second-child flag, including when it is a leaf. Its rank must stay two. Thus there is no space to move the old first child. Without this flag, decoding along first children would be unjustified.
- **Infinite descent in decoding.** The first-child chain either ends at a nonsecond leaf carrying the symbol or supplies an entire period of bits at consecutive depths. The proof never needs induction from the bottom of an infinite tree. It uses only equality of the observed colors, which already fixes the categories and flags.
- **A payload lost to the second-child marker.** Data are placed only on children of ranks at least three. Under inclusion these ranks can only increase. Every subsequent forwarding step goes to rank one. No decoded symbol starts at a second child.
- **A tag matching a data letter.** For degrees at least four there is exactly one separator, distinct from every tag and word letter. It forces the single preceding tag to match the other tag. Degrees one through three have separate categories.
- **An invisible change outside the smaller tree.** For any added word, its first missing prefix has a parent live in the smaller tree. This would increase the parent's degree. If the added word was already live, its acceptance bit changes or it was already an accepting leaf.

## Verification boundary

The Lean result `TracePalettes.unbounded` proves the complete answer to the locked problem for every finite palette. The explicit tower bound and the upper construction are additional paper results. The Python checks are independent finite tests of the reductions and construction. They do not enumerate an alphabet of size $H(4)$ or replace the general proofs. The smallest alphabet forcing four colors and the exact optimum for all alphabet sizes are left undetermined.
