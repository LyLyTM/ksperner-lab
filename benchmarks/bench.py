"""Benchmarks for ksperner-lab: 8 tables.

Run: python3 -m benchmarks.bench
"""

import time
from math import comb

from ksperner.core import (
    best_candidate_G,
    candidate_Gs,
    compress,
    construction,
    count_chains,
    formula_value,
    g_upper_bound_kk_ekr,
    heuristic,
    height,
    is_feasible,
    level_family,
    lym_weight,
    max_G_exact,
    max_union,
    popcount,
    profile,
    solve_exact,
    solve_shifted,
)


def table1_exact_vs_formula():
    print("== Table 1: exact optimum (branch and bound) vs abstract formula ==")
    print(f"{'n':>3} {'s':>3} {'k':>3} {'exact':>6} {'formula':>8} {'nodes':>10} {'time':>7}")
    cases = [
        (5, 4, 2), (6, 4, 2), (7, 4, 2), (8, 4, 2), (9, 4, 2), (10, 4, 2),
        (8, 6, 2), (8, 6, 3), (9, 6, 3), (7, 6, 3),
        (6, 5, 2), (7, 5, 2),
    ]
    for (n, s, k) in cases:
        t0 = time.time()
        res = solve_exact(n, s, k)
        dt = time.time() - t0
        assert res["proven"] and res["opt"] == formula_value(n, s, k) or s % 2 == 1
        print(f"{n:>3} {s:>3} {k:>3} {res['opt']:>6} {formula_value(n, s, k):>8} "
              f"{res['nodes']:>10} {dt:>6.1f}s")
    print("note: odd-s formula uses best structured G; at (6,5,2) that is")
    print("already the exact max_G (complete-on-5), star alone would give 25.")


def table2_uniqueness():
    print("\n== Table 2: number of extremal families, s even (abstract: unique) ==")
    for (n, s, k) in [(5, 4, 2), (6, 4, 2), (7, 4, 2), (8, 4, 2), (9, 4, 2)]:
        res = solve_exact(n, s, k, count_optima=True)
        print(f"n={n} s={s} k={k}: opt={res['opt']} "
              f"#extremal={res['count_optima']} nodes={res['nodes']}")


def table3_odd_g():
    print("\n== Table 3: odd-s term max_G (|G|-|Delta_b G|) ==")
    print("exact by branch and bound (small):")
    for (n, r, b) in [(6, 2, 1), (7, 2, 1), (8, 2, 1)]:
        val, G, nodes, proven = max_G_exact(n, r, b)
        print(f"  n={n} r={r} b={b}: exact={val} |G|={len(G)} nodes={nodes}")
    print("structured candidates vs Kruskal-Katona+EKR upper bound:")
    print(f"{'n':>3} {'r':>3} {'b':>3} {'star':>6} {'best cand':>16} {'value':>6} {'KK+EKR ub':>10} {'gap':>4}")
    for (n, r, b) in [(6, 2, 1), (7, 2, 1), (8, 2, 1), (8, 3, 2), (9, 3, 1),
                      (9, 3, 2), (10, 3, 2), (10, 4, 3), (11, 4, 2),
                      (12, 5, 3), (13, 5, 4)]:
        vals = dict((name, v) for name, G, v in candidate_Gs(n, r, b))
        name, G, v = best_candidate_G(n, r, b)
        ub = g_upper_bound_kk_ekr(n, r, b)
        print(f"{n:>3} {r:>3} {b:>3} {vals['star']:>6} {name:>16} {v:>6} {ub:>10} {ub - v:>4}")


def table4_construction_verify():
    print("\n== Table 4: construction verified directly (all pairs, height) ==")
    print(f"{'n':>3} {'s':>3} {'k':>3} {'|F|':>6} {'height':>7} {'max union':>10} {'profile':>28}")
    for (n, s, k) in [(7, 5, 2), (8, 7, 3), (9, 6, 3), (10, 7, 3),
                      (11, 8, 3), (12, 9, 4), (14, 8, 4)]:
        fam = construction(n, s, k)
        assert is_feasible(fam, s, k)
        print(f"{n:>3} {s:>3} {k:>3} {len(fam):>6} {height(fam):>7} "
              f"{max_union(fam):>10} {str(profile(fam)):>28}")


def table5_compression():
    print("\n== Table 5: compression (shifting) census, n=4 exhaustive ==")
    n = 4
    sets = list(range(1 << n))
    total = 0
    height_up = 0
    union_up = 0
    antichain_broken = 0
    antichains = 0
    for mask in range(1 << (1 << n)):
        fam = [sets[t] for t in range(1 << n) if mask >> t & 1]
        h0 = height(fam)
        u0 = max_union(fam)
        total += 1
        if h0 <= 1:
            antichains += 1
        broke = False
        for i in range(n):
            for j in range(i + 1, n):
                G = compress(fam, i, j)
                if height(G) > h0:
                    height_up += 1
                    broke = True
                if max_union(G) > u0:
                    union_up += 1
        if h0 <= 1 and broke:
            antichain_broken += 1
    print(f"families={total} (family,compression) pairs with height increase="
          f"{height_up}, union increase={union_up}")
    print(f"antichains={antichains}, of which some compression creates a "
          f"chain: {antichain_broken}")
    print("shifted-restricted optimum vs true optimum:")
    for (n, s, k) in [(6, 4, 2), (6, 5, 2), (7, 5, 2), (8, 6, 3)]:
        sh = solve_shifted(n, s, k)
        print(f"  n={n} s={s} k={k}: shifted={sh['opt']} "
              f"construction={len(construction(n, s, k))} nodes={sh['nodes']}")


def table6_heuristic():
    print("\n== Table 6: heuristic search at larger n (40 greedy restarts + swaps) ==")
    print(f"{'n':>3} {'s':>3} {'k':>3} {'greedy best':>12} {'heuristic':>10} {'construction':>13}")
    for (n, s, k) in [(9, 7, 3), (10, 7, 3), (10, 8, 4), (11, 8, 3), (12, 9, 4)]:
        fam, info = heuristic(n, s, k, restarts=40, seed=1, return_info=True)
        assert is_feasible(fam, s, k)
        print(f"{n:>3} {s:>3} {k:>3} {info['greedy_best']:>12} {len(fam):>10} "
              f"{len(construction(n, s, k)):>13}")


def table7_boundary():
    print("\n== Table 7: boundary regimes outside 2<=k<=r, n>s (exact, small) ==")
    cases = [
        # (n, s, k, seed, label)
        (6, 4, 1, level_family(6, 2, 2), "k=1 Milner C(n,r)"),
        (8, 4, 1, level_family(8, 2, 2), "k=1 Milner C(n,r)"),
        (6, 6, 2, level_family(6, 2, 3), "s=n Erdos k levels"),
        (6, 4, 5, level_family(6, 0, 2), "k>r union only, levels<=r"),
        (7, 6, 4, level_family(7, 0, 3), "k=r+1, levels 0..r"),
        (5, 5, 3, level_family(5, 1, 3), "n=s, levels 1..3"),
    ]
    for (n, s, k, seed, label) in cases:
        res = solve_exact(n, s, k, seed=seed)
        print(f"n={n} s={s} k={k} [{label}]: seed={len(seed)} "
              f"exact={res['opt']} proven={res['proven']} nodes={res['nodes']}")


def table8_diagnostics():
    print("\n== Table 8: extremal diagnostics (LYM weight, chain counts) ==")
    print(f"{'n':>3} {'s':>3} {'k':>3} {'|F|':>6} {'LYM':>8} {'#k-chains':>10} "
          f"{'#(k+1)-chains':>14} {'max union':>10}")
    for (n, s, k) in [(7, 4, 2), (8, 6, 3), (9, 6, 3), (7, 5, 2),
                      (8, 7, 3), (10, 9, 4)]:
        fam = construction(n, s, k)
        print(f"{n:>3} {s:>3} {k:>3} {len(fam):>6} {str(lym_weight(fam, n)):>8} "
              f"{count_chains(fam, k):>10} {count_chains(fam, k + 1):>14} "
              f"{max_union(fam):>10}")


if __name__ == "__main__":
    t0 = time.time()
    table1_exact_vs_formula()
    table2_uniqueness()
    table3_odd_g()
    table4_construction_verify()
    table5_compression()
    table6_heuristic()
    table7_boundary()
    table8_diagnostics()
    print(f"\ntotal benchmark time: {time.time() - t0:.1f}s")
