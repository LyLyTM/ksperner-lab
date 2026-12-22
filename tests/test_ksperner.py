import itertools
import random
import unittest
from fractions import Fraction
from math import comb

from ksperner.core import (
    best_candidate_G,
    candidate_Gs,
    complete_G,
    compress,
    construction,
    count_chains,
    formula_value,
    g_upper_bound_kk_ekr,
    g_value,
    height,
    heuristic,
    is_feasible,
    is_shifted,
    kk_shadow_b_min,
    kk_shadow_min,
    level_family,
    lym_weight,
    max_G_exact,
    max_union,
    popcount,
    shadow_b,
    solve_exact,
    solve_shifted,
    star_G,
    subsets_of_size,
)


class TestConstructions(unittest.TestCase):
    def test_even_construction_feasible_and_size(self):
        for (n, s, k) in [(5, 4, 2), (7, 4, 2), (8, 6, 3), (9, 6, 2), (10, 8, 4)]:
            fam = construction(n, s, k)
            r, b = s // 2, s // 2 - k + 1
            self.assertEqual(len(fam), sum(comb(n, j) for j in range(b, r + 1)))
            self.assertTrue(is_feasible(fam, s, k))

    def test_odd_construction_feasible(self):
        for (n, s, k) in [(6, 5, 2), (7, 5, 2), (8, 7, 3), (9, 7, 2), (10, 9, 4)]:
            fam = construction(n, s, k)
            self.assertTrue(is_feasible(fam, s, k), (n, s, k))
            self.assertEqual(len(fam), formula_value(n, s, k))

    def test_odd_construction_with_star_and_complete(self):
        n, s, k = 8, 7, 3
        r, b = 3, 1
        for G in [star_G(n, r), complete_G(n, r, 7)]:
            fam = construction(n, s, k, G=G)
            self.assertTrue(is_feasible(fam, s, k))
            self.assertEqual(
                len(fam),
                sum(comb(n, j) for j in range(b, r + 1)) + g_value(G, b),
            )

    def test_star_shadow_is_all_b_sets(self):
        # Delta_b of the star = every b-set (b <= r)
        n, r, b = 9, 3, 2
        self.assertEqual(len(shadow_b(star_G(n, r), b)), comb(n, b))
        self.assertEqual(g_value(star_G(n, r), b), comb(n - 1, r) - comb(n, b))

    def test_complete_beats_star_small_n(self):
        # n=6, r=2, b=1: complete-on-5 value 5 > star 4
        vals = dict((name, v) for name, G, v in candidate_Gs(6, 2, 1))
        self.assertEqual(vals["star"], 4)
        self.assertEqual(vals["complete t=5"], 5)
        self.assertEqual(best_candidate_G(6, 2, 1)[2], 5)


class TestExact(unittest.TestCase):
    def test_even_optima_match_formula(self):
        for (n, s, k) in [(5, 4, 2), (6, 4, 2), (7, 4, 2), (8, 4, 2), (9, 4, 2)]:
            res = solve_exact(n, s, k)
            self.assertTrue(res["proven"])
            self.assertEqual(res["opt"], formula_value(n, s, k))

    def test_even_uniqueness(self):
        for (n, s, k) in [(5, 4, 2), (6, 4, 2), (7, 4, 2)]:
            res = solve_exact(n, s, k, count_optima=True)
            self.assertTrue(res["proven"])
            self.assertEqual(res["count_optima"], 1)

    def test_odd_optimum_6_5_2(self):
        # formula with exact max_G = 21 + 5 = 26 (star alone gives 25)
        res = solve_exact(6, 5, 2)
        self.assertTrue(res["proven"])
        self.assertEqual(res["opt"], 26)
        self.assertTrue(is_feasible(res["family"], 5, 2))

    def test_boundary_k1_milner(self):
        # k=1, s<n: max = C(n, r) (Milner, per abstract)
        res = solve_exact(6, 4, 1, seed=level_family(6, 2, 2))
        self.assertTrue(res["proven"])
        self.assertEqual(res["opt"], comb(6, 2))

    def test_boundary_s_ge_n_erdos(self):
        # s >= n: k largest levels (Erdos k-Sperner, per abstract)
        seed = level_family(6, 2, 3)
        res = solve_exact(6, 6, 2, seed=seed)
        self.assertTrue(res["proven"])
        self.assertEqual(res["opt"], comb(6, 3) + comb(6, 2))


class TestMaxG(unittest.TestCase):
    def test_max_G_exact_small(self):
        self.assertEqual(max_G_exact(6, 2, 1)[0], 5)
        self.assertEqual(max_G_exact(7, 2, 1)[0], 8)
        self.assertEqual(max_G_exact(8, 2, 1)[0], 13)

    def test_kk_shadow_min_vs_brute(self):
        # brute min shadow over all families of g 3-sets in [6]
        cand = subsets_of_size(6, 3)
        for g in range(0, 9):
            brute = min(
                len(shadow_b(list(F), 2))
                for F in itertools.combinations(cand, g)
            )
            self.assertEqual(kk_shadow_min(g, 3), brute)

    def test_kk_ekr_bound_overshoots_by_one(self):
        # bound 9 vs true max_G 8 at (7,2,1); bound is valid everywhere
        self.assertEqual(g_upper_bound_kk_ekr(7, 2, 1), 9)
        for (n, r, b) in [(6, 2, 1), (7, 2, 1), (8, 2, 1), (8, 3, 2), (12, 5, 3)]:
            self.assertGreaterEqual(
                g_upper_bound_kk_ekr(n, r, b), best_candidate_G(n, r, b)[2]
            )

    def test_kk_bound_tight_cases(self):
        # complete-on-(2r+1) attains the KK+EKR bound here
        self.assertEqual(g_upper_bound_kk_ekr(6, 2, 1), 5)
        self.assertEqual(g_upper_bound_kk_ekr(8, 3, 2), 14)
        self.assertEqual(best_candidate_G(8, 3, 2)[2], 14)


class TestCompression(unittest.TestCase):
    def test_compression_preserves_union_and_size(self):
        rng = random.Random(1)
        for _ in range(200):
            n = 6
            fam = [m for m in range(1 << n) if rng.random() < 0.3]
            i, j = sorted(rng.sample(range(n), 2))
            G = compress(fam, i, j)
            self.assertEqual(len(G), len(set(fam)))
            self.assertLessEqual(max_union(G), max_union(fam))

    def test_compression_can_create_chain(self):
        # {{1}, {0,2}} is an antichain; (0,1)-compression gives
        # {{0}, {0,2}}, a chain of length 2
        fam = [0b010, 0b101]
        self.assertEqual(height(fam), 1)
        G = compress(fam, 0, 1)
        self.assertEqual(height(G), 2)

    def test_shifted_optimum_below_true(self):
        # shifting is not a valid reduction: 25 < 26 at (6,5,2)
        res = solve_shifted(6, 5, 2)
        self.assertTrue(res["proven"])
        self.assertEqual(res["opt"], 25)
        self.assertFalse(is_shifted(construction(6, 5, 2), 6))


class TestDiagnostics(unittest.TestCase):
    def test_lym_bound_random_feasible(self):
        rng = random.Random(2)
        n, s, k = 8, 6, 3
        cand = [m for m in range(1 << n) if popcount(m) <= s]
        rng.shuffle(cand)
        fam = []
        for m in cand:
            if is_feasible(fam + [m], s, k):
                fam.append(m)
        self.assertLessEqual(lym_weight(fam, n), k)

    def test_lym_saturated_by_even_construction(self):
        fam = construction(8, 6, 3)
        self.assertEqual(lym_weight(fam, 8), Fraction(3))

    def test_count_chains(self):
        fam = level_family(5, 1, 2)
        # chains of length 2: each 2-set contains 2 singletons
        self.assertEqual(count_chains(fam, 2), 2 * comb(5, 2))
        self.assertEqual(count_chains(fam, 3), 0)

    def test_heuristic_never_beats_formula_small(self):
        fam = heuristic(7, 5, 2, restarts=30, seed=3)
        self.assertTrue(is_feasible(fam, 5, 2))
        self.assertLessEqual(len(fam), 36)
        self.assertGreaterEqual(len(fam), len(construction(7, 5, 2)))


if __name__ == "__main__":
    unittest.main()
