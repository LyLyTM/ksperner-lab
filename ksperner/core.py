"""k-Sperner families with bounded unions: exact small-case laboratory.

Reconstruction from the abstract of Li & Wu, "Proof of Frankl's
conjectures on k-Sperner families with bounded unions"
(arXiv:2612.34910, submitted 21 Dec 2026).  Only the abstract was read,
so this is an explicit reconstruction, not a reproduction of the paper.

A family F of subsets of [n] is k-Sperner if it contains no chain of
k+1 members, and s-union if |A union B| <= s for all A, B in F.
The abstract states: for n > s and 2 <= k <= r = floor(s/2), with
b = r-k+1,

  * s = 2r:   the unique extremal family is all sets of sizes b..r;
  * s = 2r+1: max |F| = sum_{j=b}^r C(n,j)
                        + max_G (|G| - |Delta_b G|),
    where G ranges over intersecting families of (r+1)-sets and
    Delta_b G is the set of b-subsets contained in members of G.

Sets are int bitmasks.  Standard library only; probabilities/weights
that must be exact use Fraction.
"""

import itertools
import random
from collections import Counter
from fractions import Fraction
from math import comb


def popcount(m):
    return bin(m).count("1")


def subsets_of_size(n, j):
    return [sum(1 << i for i in c) for c in itertools.combinations(range(n), j)]


def candidates(n, s):
    """All subsets of [n] of size <= s (necessary for s-union)."""
    return [m for m in range(1 << n) if popcount(m) <= s]


def profile(fam):
    return sorted(Counter(popcount(m) for m in fam).items())


def height(fam):
    """Length of the longest chain in fam (0 if empty)."""
    fam = sorted(fam, key=popcount)
    dp = {}
    h = 0
    for a in fam:
        dp[a] = 1 + max([dp[b] for b in fam if b != a and b & a == b] or [0])
        h = max(h, dp[a])
    return h


def max_union(fam):
    fam = list(fam)
    return max([popcount(a | b) for a in fam for b in fam] or [0])


def is_feasible(fam, s, k):
    return height(fam) <= k and max_union(fam) <= s


def lym_weight(fam, n):
    """sum 1/C(n,|A|); <= k for every k-Sperner family (LYM)."""
    return sum(Fraction(1, comb(n, popcount(m))) for m in fam)


def count_chains(fam, length):
    """Number of chains of exactly `length` members in fam."""
    fam = sorted(fam, key=popcount)
    dp = {a: [0] * (length + 1) for a in fam}
    for a in fam:
        dp[a][1] = 1
        for b in fam:
            if b != a and b & a == b:
                for t in range(2, length + 1):
                    dp[a][t] += dp[b][t - 1]
    return sum(dp[a][length] for a in fam)


# ----------------------------------------------------------------------
# Constructions from the abstract
# ----------------------------------------------------------------------

def level_family(n, lo, hi):
    return [m for m in range(1 << n) if lo <= popcount(m) <= hi]


def shadow_b(G, b):
    """All b-subsets contained in some member of G."""
    out = set()
    for a in G:
        elems = [i for i in range(a.bit_length()) if a >> i & 1]
        for c in itertools.combinations(elems, b):
            out.add(sum(1 << i for i in c))
    return out


def g_value(G, b):
    return len(G) - len(shadow_b(G, b))


def star_G(n, r):
    """All (r+1)-sets containing element 0."""
    return [m for m in subsets_of_size(n, r + 1) if m & 1]


def complete_G(n, r, t):
    """All (r+1)-sets inside a t-element subset (intersecting iff
    t <= 2r+1)."""
    return subsets_of_size(t, r + 1)


def candidate_Gs(n, r, b):
    """Structured intersecting families: star and complete-on-t-sets.
    Returns list of (name, G, value)."""
    out = []
    G = star_G(n, r)
    out.append(("star", G, g_value(G, b)))
    for t in range(r + 1, min(n, 2 * r + 1) + 1):
        G = complete_G(n, r, t)
        out.append((f"complete t={t}", G, g_value(G, b)))
    return out


def best_candidate_G(n, r, b):
    return max(candidate_Gs(n, r, b), key=lambda x: x[2])


def construction(n, s, k, G=None):
    """Extremal construction of the abstract.  For odd s, G defaults
    to the best structured candidate (star / complete-on-t)."""
    r = s // 2
    b = r - k + 1
    base = level_family(n, b, r)
    if s % 2 == 0:
        return base
    if G is None:
        G = best_candidate_G(n, r, b)[1]
    shadow = shadow_b(G, b)
    return [m for m in base if not (popcount(m) == b and m in shadow)] + list(G)


def formula_value(n, s, k, g_opt=None):
    """Value given by the abstract's formula.  For odd s, g_opt is
    max_G (|G|-|Delta_b G|); defaults to the best structured
    candidate, which need not be the true maximum."""
    r = s // 2
    b = r - k + 1
    total = sum(comb(n, j) for j in range(b, r + 1))
    if s % 2 == 1:
        if g_opt is None:
            g_opt = best_candidate_G(n, r, b)[2]
        total += g_opt
    return total


# ----------------------------------------------------------------------
# The odd-s term: max over intersecting G of |G| - |Delta_b G|
# ----------------------------------------------------------------------

def max_G_exact(n, r, b, node_cap=20_000_000):
    """Branch and bound over (r+1)-sets.  Returns (value, G, nodes,
    proven)."""
    cand = subsets_of_size(n, r + 1)
    cand.sort(key=lambda m: (0 if m & 1 else 1, m))
    N = len(cand)
    shadows = [shadow_b([a], b) for a in cand]
    conflict = [0] * N
    for i in range(N):
        for j in range(N):
            if i != j and cand[i] & cand[j] == 0:
                conflict[i] |= 1 << j
    name, G, val = best_candidate_G(n, r, b)
    best = [val]
    best_G = [list(G)]
    nodes = [0]
    proven = [True]

    def rec(rem, chosen, covered):
        nodes[0] += 1
        if nodes[0] > node_cap:
            proven[0] = False
            raise TimeoutError
        cur = len(chosen) - len(covered)
        if not rem:
            if cur > best[0]:
                best[0] = cur
                best_G[0] = [cand[i] for i in chosen]
            return
        if cur + popcount(rem) <= best[0]:
            return
        lsb = rem & -rem
        i = lsb.bit_length() - 1
        rec(rem & ~conflict[i] & ~(1 << i), chosen + [i], covered | shadows[i])
        rec(rem & ~(1 << i), chosen, covered)

    try:
        rec((1 << N) - 1, [], set())
    except TimeoutError:
        pass
    return best[0], best_G[0], nodes[0], proven[0]


def kk_shadow_min(g, level):
    """Kruskal-Katona: minimum |Delta G| over families G of g sets of
    size `level` (attained by a colex initial segment)."""
    if g == 0:
        return 0
    res = 0
    rem = g
    l = level
    while rem > 0 and l > 0:
        a = l - 1
        while comb(a + 1, l) <= rem:
            a += 1
        res += comb(a, l - 1)
        rem -= comb(a, l)
        l -= 1
    return res


def kk_shadow_b_min(g, level, b):
    cur = g
    for l in range(level, b, -1):
        cur = kk_shadow_min(cur, l)
    return cur


def g_upper_bound_kk_ekr(n, r, b):
    """Upper bound on max_G (|G|-|Delta_b G|): |G| <= C(n-1,r) (EKR)
    and |Delta_b G| >= Kruskal-Katona minimum for |G| sets.  The two
    extremes need not be attained by the same G, so this can overshoot
    (by exactly 1 in several small cases)."""
    cap = comb(n - 1, r)
    return max(g - kk_shadow_b_min(g, r + 1, b) for g in range(cap + 1))


# ----------------------------------------------------------------------
# Exact solver: branch and bound over candidate sets
# ----------------------------------------------------------------------

class _Solver:
    """Branch and bound for max |F| subject to k-Sperner + s-union.

    Candidates are branched largest-first (large sets carry all union
    conflicts: two sets of size <= r never conflict).  Bounds: raw
    remaining count and the LYM fractional-knapsack bound by level.
    Chain feasibility is tracked incrementally with down/up heights
    and an undo trail.
    """

    def __init__(self, n, s, k):
        self.n, self.s, self.k = n, s, k
        cand = candidates(n, s)
        cand.sort(key=lambda m: (-popcount(m), m))
        self.cand = cand
        self.N = len(cand)
        self.sizes = [popcount(m) for m in cand]
        N = self.N
        self.conflict = [0] * N
        self.below = [0] * N
        self.above = [0] * N
        for i in range(N):
            ci = cand[i]
            for j in range(N):
                if i == j:
                    continue
                if popcount(ci | cand[j]) > s:
                    self.conflict[i] |= 1 << j
                if cand[j] & ci == cand[j]:
                    self.below[i] |= 1 << j
                if ci & cand[j] == ci:
                    self.above[i] |= 1 << j
        self.w = [1.0 / comb(n, self.sizes[i]) for i in range(N)]
        self.levels = sorted(range(s + 1), key=lambda j: 1.0 / comb(n, j))
        self.level_w = {j: 1.0 / comb(n, j) for j in range(s + 1)}

    def solve(self, seed=None, node_cap=50_000_000, count_optima=False):
        n, s, k, N = self.n, self.s, self.k, self.N
        if seed is None:
            seed = construction(n, s, k) if 2 <= k <= s // 2 and n > s else []
        best = [len(seed)]
        best_fam = [list(seed)]
        nodes = [0]
        count = [0]
        proven = [True]
        down = [0] * N
        up = [0] * N
        rem_counts0 = [0] * (s + 1)
        for sz in self.sizes:
            rem_counts0[sz] += 1
        conflict, below, above = self.conflict, self.below, self.above
        sizes, w = self.sizes, self.w
        levels, level_w = self.levels, self.level_w
        chosen = []

        def rec(rem, cur_w, rem_counts):
            nodes[0] += 1
            if nodes[0] > node_cap:
                proven[0] = False
                raise TimeoutError
            if not rem:
                if len(chosen) > best[0]:
                    best[0] = len(chosen)
                    best_fam[0] = [self.cand[i] for i in chosen]
                    count[0] = 1
                elif len(chosen) == best[0]:
                    count[0] += 1
                return
            limit = best[0] if count_optima else best[0] + 1
            if len(chosen) + sum(rem_counts) < limit:
                return
            budget = k - cur_w
            cnt = 0.0
            for j in levels:
                c = rem_counts[j]
                if c == 0:
                    continue
                wj = level_w[j]
                take = min(c, budget / wj)
                cnt += take
                budget -= take * wj
                if budget <= 1e-12:
                    break
            if len(chosen) + cnt < limit - 1e-9:
                return
            lsb = rem & -rem
            i = lsb.bit_length() - 1
            if down[i] + 1 + up[i] <= k:
                rem2 = rem & ~conflict[i] & ~(1 << i)
                rc = rem_counts[:]
                mm = rem & ~rem2
                while mm:
                    l2 = mm & -mm
                    j = l2.bit_length() - 1
                    mm ^= l2
                    rc[sizes[j]] -= 1
                trail = []
                h = down[i] + 1
                mm = above[i] & rem2
                while mm:
                    l2 = mm & -mm
                    j = l2.bit_length() - 1
                    mm ^= l2
                    if h > down[j]:
                        trail.append((0, j, down[j]))
                        down[j] = h
                h2 = up[i] + 1
                mm = below[i] & rem2
                while mm:
                    l2 = mm & -mm
                    j = l2.bit_length() - 1
                    mm ^= l2
                    if h2 > up[j]:
                        trail.append((1, j, up[j]))
                        up[j] = h2
                chosen.append(i)
                rec(rem2, cur_w + w[i], rc)
                chosen.pop()
                for typ, j, old in trail:
                    if typ == 0:
                        down[j] = old
                    else:
                        up[j] = old
            rc = rem_counts[:]
            rc[sizes[i]] -= 1
            rec(rem & ~(1 << i), cur_w, rc)

        try:
            rec((1 << N) - 1, 0.0, rem_counts0)
        except TimeoutError:
            pass
        return {
            "opt": best[0],
            "family": best_fam[0],
            "nodes": nodes[0],
            "proven": proven[0],
            "count_optima": count[0] if count_optima else None,
        }


def solve_exact(n, s, k, seed=None, node_cap=50_000_000, count_optima=False):
    return _Solver(n, s, k).solve(
        seed=seed, node_cap=node_cap, count_optima=count_optima
    )


# ----------------------------------------------------------------------
# Compression (shifting): preserves unions, can create chains
# ----------------------------------------------------------------------

def compress(fam, i, j):
    """(i,j)-compression for i < j: replace j by i when possible."""
    fam = set(fam)
    out = set()
    for a in fam:
        if (a >> j) & 1 and not (a >> i) & 1:
            a2 = a ^ (1 << j) ^ (1 << i)
            out.add(a2 if a2 not in fam else a)
        else:
            out.add(a)
    return out


def is_shifted(fam, n):
    fam = set(fam)
    for a in fam:
        for i in range(n):
            for j in range(i + 1, n):
                if (a >> j) & 1 and not (a >> i) & 1:
                    if a ^ (1 << j) ^ (1 << i) not in fam:
                        return False
    return True


def solve_shifted(n, s, k, node_cap=20_000_000):
    """Exact optimum restricted to shifted families, via precedence
    constraints (including A forces all its shifts; excluding A
    excludes everything shifting onto A).  NOTE: shifting does not
    preserve the k-Sperner property, so this can be strictly below
    the true optimum -- that gap is part of the experiment."""
    cand = candidates(n, s)
    cand.sort(key=lambda m: (popcount(m), m))
    N = len(cand)
    sizes = [popcount(m) for m in cand]
    conflict = [0] * N
    below = [0] * N
    above = [0] * N
    for i in range(N):
        for j in range(N):
            if i == j:
                continue
            if popcount(cand[i] | cand[j]) > s:
                conflict[i] |= 1 << j
            if cand[j] & cand[i] == cand[j]:
                below[i] |= 1 << j
            if cand[i] & cand[j] == cand[i]:
                above[i] |= 1 << j

    def elems(m):
        return [i for i in range(n) if m >> i & 1]

    pred = [0] * N
    succ = [0] * N
    for i in range(N):
        ei = elems(cand[i])
        for j in range(N):
            if sizes[j] != sizes[i] or i == j:
                continue
            ej = elems(cand[j])
            if all(ej[t] <= ei[t] for t in range(len(ei))):
                pred[i] |= 1 << j
                succ[j] |= 1 << i
    w = [1.0 / comb(n, sizes[i]) for i in range(N)]
    order = sorted(range(N), key=lambda i: w[i])
    seed = construction(n, s, k) if 2 <= k <= s // 2 and n > s else []
    best = [len(seed) if is_shifted(seed, n) else 0]
    nodes = [0]
    proven = [True]

    def rec(rem, nchosen, cur_w, down, up):
        nodes[0] += 1
        if nodes[0] > node_cap:
            proven[0] = False
            raise TimeoutError
        if not rem:
            if nchosen > best[0]:
                best[0] = nchosen
            return
        if nchosen + popcount(rem) <= best[0]:
            return
        budget = k - cur_w
        cnt = 0.0
        for i in order:
            if (rem >> i) & 1:
                if w[i] <= budget:
                    budget -= w[i]
                    cnt += 1
                else:
                    cnt += budget / w[i]
                    break
        if nchosen + cnt <= best[0] + 1e-9:
            return
        lsb = rem & -rem
        i = lsb.bit_length() - 1
        forced = (pred[i] & rem) | (1 << i)
        flist = []
        mm = forced
        ok = True
        while mm:
            l2 = mm & -mm
            j = l2.bit_length() - 1
            mm ^= l2
            flist.append(j)
            if conflict[j] & forced:
                ok = False
                break
        if ok:
            flist.sort(key=lambda j: sizes[j])
            d = {}
            u = {}
            for j in flist:
                d[j] = down[j] + 1
                for t in flist:
                    if sizes[t] < sizes[j] and cand[t] & cand[j] == cand[t]:
                        d[j] = max(d[j], d[t] + 1)
            for j in reversed(flist):
                u[j] = up[j] + 1
                for t in flist:
                    if sizes[t] > sizes[j] and cand[j] & cand[t] == cand[j]:
                        u[j] = max(u[j], u[t] + 1)
            if any(d[j] + u[j] - 1 > k for j in flist):
                ok = False
        if ok:
            nd = down[:]
            nu = up[:]
            addw = 0.0
            rem2 = rem & ~forced
            for j in flist:
                addw += w[j]
                rem2 &= ~conflict[j]
            for j in flist:
                mm = above[j] & rem2
                while mm:
                    l2 = mm & -mm
                    t = l2.bit_length() - 1
                    mm ^= l2
                    if d[j] > nd[t]:
                        nd[t] = d[j]
                mm = below[j] & rem2
                while mm:
                    l2 = mm & -mm
                    t = l2.bit_length() - 1
                    mm ^= l2
                    if u[j] > nu[t]:
                        nu[t] = u[j]
            excl = rem & ~rem2 & ~forced
            mm = excl
            while mm:
                l2 = mm & -mm
                j = l2.bit_length() - 1
                mm ^= l2
                rem2 &= ~succ[j]
            rec(rem2, nchosen + len(flist), cur_w + addw, nd, nu)
        rec(rem & ~(succ[i] | (1 << i)), nchosen, cur_w, down, up)

    try:
        rec((1 << N) - 1, 0, 0.0, [0] * N, [0] * N)
    except TimeoutError:
        pass
    return {"opt": best[0], "nodes": nodes[0], "proven": proven[0]}


# ----------------------------------------------------------------------
# Heuristic search for larger n (feasible families only)
# ----------------------------------------------------------------------

def heuristic(n, s, k, restarts=200, seed=0, return_info=False):
    """Randomised greedy + 1-for-2 swap improvement over candidate
    indices, seeded with the abstract's construction.  Returns the
    best feasible family found (never worse than the construction
    when the formula regime applies)."""
    rng = random.Random(seed)
    solver = _Solver(n, s, k)
    cand, sizes = solver.cand, solver.sizes
    conflict, below, above = solver.conflict, solver.below, solver.above
    N = solver.N
    best_fam = []
    if 2 <= k <= s // 2 and n > s:
        best_fam = construction(n, s, k)

    def greedy(order):
        chosen = []
        blocked = 0
        down = [0] * N
        up = [0] * N
        for i in order:
            if (blocked >> i) & 1:
                continue
            if down[i] + 1 + up[i] > k:
                continue
            chosen.append(i)
            blocked |= conflict[i] | (1 << i)
            h = down[i] + 1
            mm = above[i]
            while mm:
                l2 = mm & -mm
                j = l2.bit_length() - 1
                mm ^= l2
                if h > down[j]:
                    down[j] = h
            h2 = up[i] + 1
            mm = below[i]
            while mm:
                l2 = mm & -mm
                j = l2.bit_length() - 1
                mm ^= l2
                if h2 > up[j]:
                    up[j] = h2
        return chosen

    def heights(fam):
        members = sorted(fam, key=popcount)
        dp_down = {}
        for m in members:
            dp_down[m] = 1 + max(
                [dp_down[t] for t in members if t != m and t & m == t] or [0]
            )
        dp_up = {}
        for m in reversed(members):
            dp_up[m] = 1 + max(
                [dp_up[t] for t in members if t != m and m & t == m] or [0]
            )
        return dp_down, dp_up

    def can_add(fam, dp_down, dp_up, a):
        down_a = 0
        up_a = 0
        for m in fam:
            if popcount(a | m) > s:
                return False
            if m != a and m & a == m:
                down_a = max(down_a, dp_down[m])
            if m != a and a & m == a:
                up_a = max(up_a, dp_up[m])
        return down_a + 1 + up_a <= k

    def improve(chosen):
        fam = [cand[i] for i in chosen]
        fam_set = set(fam)
        improved = True
        rounds = 0
        while improved and rounds < 20:
            improved = False
            rounds += 1
            dp_down, dp_up = heights(fam)
            for i in range(N):
                if cand[i] in fam_set:
                    continue
                if can_add(fam, dp_down, dp_up, cand[i]):
                    fam.append(cand[i])
                    fam_set.add(cand[i])
                    dp_down, dp_up = heights(fam)
                    improved = True
            # 1-for-2 swaps over large members only (bounded effort)
            r = s // 2
            large = [m for m in fam if popcount(m) > r][:25]
            for m in large:
                trial = [x for x in fam if x != m]
                dd, uu = heights(trial)
                added = []
                for i in range(N):
                    if cand[i] in fam_set:
                        continue
                    if can_add(trial + added, dd, uu, cand[i]):
                        added.append(cand[i])
                        if len(added) >= 2:
                            break
                        dd, uu = heights(trial + added)
                if len(added) >= 2 and is_feasible(trial + added, s, k):
                    fam = trial + added
                    fam_set = set(fam)
                    improved = True
                    break
        return fam

    greedy_best = 0
    for _ in range(restarts):
        order = list(range(N))
        # bias towards middle sizes, with noise
        order.sort(key=lambda i: -comb(n, sizes[i]) * rng.uniform(0.5, 1.5))
        fam = [cand[i] for i in greedy(order)]
        greedy_best = max(greedy_best, len(fam))
        if len(fam) > len(best_fam):
            best_fam = fam
    if best_fam:
        fam = improve([cand.index(m) for m in best_fam])
        if len(fam) > len(best_fam) and is_feasible(fam, s, k):
            best_fam = fam
    if return_info:
        return best_fam, {"greedy_best": greedy_best, "restarts": restarts}
    return best_fam
