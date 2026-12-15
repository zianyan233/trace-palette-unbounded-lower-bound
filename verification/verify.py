#!/usr/bin/env python3
"""Deterministic finite checks for the trace-palette bounds. Standard library only."""

from itertools import combinations, islice, product
from sys import flags

if flags.optimize:
    raise SystemExit("Run verification without -O")


def embeds(u, v):
    it = iter(v)
    return all(a in it for a in u)


def bad_step(p, earlier):
    r, w = p
    return all(t != r or not embeds(u, w) for t, u in earlier)


def height(q, earlier=()):
    """Exhaustive search of the finite bad-sequence tree for small q."""
    n = len(earlier)
    candidates = product(range(q), product(range(q), repeat=n))
    return max((height(q, earlier + (p,)) for p in candidates if bad_step(p, earlier)),
               default=n)


def star_count(k, q):
    """All assignments up to arbitrary colors off each observed prefix set."""
    letters = tuple(range(k))
    sets = [s for n in range(k + 1) for s in combinations(letters, n)]
    assigned = []

    def count(i):
        if i == len(sets):
            return 1
        s = sets[i]
        ans = 0
        for colors in product(range(q), repeat=len(s) + 1):
            c = dict(zip((-1,) + s, colors))
            if any(b.items() <= c.items() for b in assigned):
                continue
            assigned.append(c)
            ans += count(i + 1)
            assigned.pop()
        return ans
    return count(0)


def counter(r, n):
    """Emit vectors in descending lexicographic order. Last entry is padding."""
    if not r:
        yield (n,)
        return
    stage = n
    for top in range(n, -1, -1):
        for v in counter(r - 1, stage - top):
            yield (top,) + v
            stage += 1


def counter_checks():
    checked = 0
    for n in range(8):
        for r in range(3):
            v = list(counter(r, n))
            assert n + len(v) == (n + 1, 2*n + 1, 2**(n + 2) - 3)[r]
            assert all(sum(x) == n + i for i, x in enumerate(v))
            assert all(x[:-1] > y[:-1] for x, y in zip(v, v[1:]))
            checked += len(v)
    enc = []
    for i, v in enumerate(islice(counter(4, 4), 128)):
        word = 'b'.join('a' * x for x in v)
        assert len(word) == 8 + i and word.count('b') == 4
        assert all(not embeds(old, word) for old in enc)
        enc.append(word)
    print(f"Counter recursion: {checked} complete low-rank stages, {len(enc)} encoded four-counter words")


# A witness for H(3) >= 8. It supplies the upper construction up to 11 children.
SAMPLE = [(0, ''), (1, 'a'), (1, 'bb'), (2, 'aaa'), (2, 'aabb'),
          (2, 'abbbb'), (2, 'bbbbbb'), (2, 'ccccccc')]
Q = 3


def packet(d):
    if d < 4:
        return (0,) * max(0, d - 2)
    tag, w = SAMPLE[d - 4]
    return (tag, Q) + tuple('abc'.index(c) for c in w)


def local_checks():
    for i, p in enumerate(SAMPLE):
        assert len(p[1]) == i and bad_step(p, SAMPLE[:i])
    # The first two ranks are reserved. After them, even an arbitrary embedding
    # of the smaller packet into the larger packet must fail.
    cases = 0
    for d in range(4, 12):
        for e in range(d + 1, 12):
            for ix in combinations(range(e - 2), d - 2):
                assert tuple(packet(e)[i] for i in ix) != packet(d)
                cases += 1
    # If the second rank is preserved, so is the first. Use all nonempty
    # order-preserving selections up through degree 11, including equal degrees.
    ranks = 0
    for e in range(1, 12):
        for d in range(1, e + 1):
            for ix in combinations(range(e), d):
                if min(e, 4) == min(d, 4) and (d == 1 or ix[1] == 1):
                    assert ix[0] == 0
                ranks += 1
    # Every window of a full period decodes the symbol on an infinite first-child ray.
    for offset in range(Q + 1):
        assert len({tuple(int((offset + i) % (Q+1) == x) for i in range(Q+1))
                    for x in range(Q+1)}) == Q + 1
    print(f"H(3) >= 8, {cases} packet embeddings rejected, {ranks} rank selections, all ray offsets")


def color(language):
    """Full prefix coloring on a finite language, restricted to live prefixes."""
    live = {w[:i] for w in language for i in range(len(w) + 1)}
    children = {w: [] for w in live}
    for w in sorted(live):
        if w:
            children[w[:-1]].append(w)
    out = {}

    def visit(w, symbol, second):
        kids = children[w]
        d = len(kids)
        if not d:
            assert w in language
            out[w] = Q + 1 if second else symbol
            return
        bits = (int(w in language) * 2 + int(second)) * 2 + int(len(w) % (Q+1) == symbol)
        out[w] = Q + 2 + (min(d, 4) - 1) * 8 + bits
        data = (symbol, 0) + packet(d)
        for i, u in enumerate(kids):
            visit(u, data[i], i == 1)
    visit((), 0, False)
    assert out.keys() == live and all(0 <= x < Q + 34 for x in out.values())
    return out


def family(universe):
    """Compute actual prefix traces. Compare each nested pair, with no locality assumptions."""
    m = len(universe)
    traces = [{}]
    pairs = 0
    for mask in range(1, 1 << m):
        language = {w for i, w in enumerate(universe) if mask >> i & 1}
        colors = color(language)
        t = {w: tuple(colors[w[:i]] for i in range(len(w) + 1)) for w in language}
        traces.append(t)
        small = (mask - 1) & mask
        while small:
            assert not traces[small].items() <= t.items(), (small, mask)
            pairs += 1
            small = (small - 1) & mask
    assert pairs == 3**m - 2 * 2**m + 1
    return pairs


def main():
    assert (height(1), height(2)) == (1, 3)
    print("Exact heights H(1) = 1, H(2) = 3")
    counts = {(q, k): star_count(k, q) for q in (1, 2) for k in range(1, 4)}
    assert counts == {(1, 1): 0, (1, 2): 0, (1, 3): 0, (2, 1): 4, (2, 2): 8, (2, 3): 0}
    print("All star colorings by (q, k):", counts)
    counter_checks()
    local_checks()
    # Three distinct ambient sets exercise changes of acceptance, ranks, and depth.
    sets = [[()] + [(x,) for x in range(11)],
            [(), (0,), (1,), (2,), (3,)] + [(0, x) for x in range(7)],
            [(), (0,), (1,), (2,), (3,), (4,), (4, 0), (4, 0, 0), (4, 0, 0, 0),
             (4, 0, 0, 0, 0), (4, 0, 1), (4, 1)]]
    print(f"All nested pairs on three 12-word universes: {sum(map(family, sets))} passed")
    print("PASS")


if __name__ == '__main__':
    main()
