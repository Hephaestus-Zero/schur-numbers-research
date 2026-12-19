// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// List maximal symmetric sum-free subsets of Z/182 with at least 21
// sign pairs. We omit the sign classes 0 and 91. Normalize at an even
// member and handle the set of all allowed odds separately.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using namespace std;
using Mask = uint64_t;
constexpr int N = 182;
constexpr int MinSigns = 21;
constexpr Mask bit(int i) { return Mask(1) << i; }
constexpr Mask Odds = bit(45) - 1;
constexpr Mask Evens = bit(45) - 1;
int low(Mask v) { return countr_zero(v); }
int fold(int x) {
    int d = abs(x) % N;
    return min(d, N - d);
}
int even(int i) { return 2*i + 2; }
int odd(int i) { return 2*i + 1; }
Mask evenBit(int d) { return d == 0 ? 0 : bit(d / 2 - 1); }

struct OddGraph {
    // Odd sign pairs are adjacent if they may be used together.
    Mask live = Odds;
    array<Mask, 45> adj{};
    OddGraph() {
        for (int j = 0; j < 45; ++j)
            adj[j] = Odds ^ bit(j);
    }
};

struct Catalogue {
    array<OddGraph, 45> allowed;
    array<Mask, 45> doubles{};
    Mask evenSet = 0;
    long long evenRows = 0, printed = 0;
    Catalogue() {
        for (int i = 0; i < 45; ++i) {
            int e = even(i);
            for (int j = 0; j < 45; ++j)
                if (fold(2*e) == even(j) || fold(2*even(j)) == e)
                    doubles[i] |= bit(j);
            for (int j = 0; j < 45; ++j) {
                if (fold(2*odd(j)) == e)
                    allowed[i].live &= ~bit(j);
                for (int k = 0; k < 45; ++k)
                    if (fold(odd(j) + odd(k)) == e || fold(odd(j) - odd(k)) == e)
                        allowed[i].adj[j] &= ~bit(k);
            }
        }
    }

    void write(Mask oddSet) {
        vector<int> row;
        for (Mask u = evenSet; u; u &= u-1)
            row.push_back(even(low(u)));
        for (Mask u = oddSet; u; u &= u-1)
            row.push_back(odd(low(u)));
        sort(row.begin(), row.end());
        if (int(row.size()) < MinSigns)
            return;

        // Odd maximality follows from the maximal clique search. Check
        // every unused even sign pair, including ones before the root.
        Mask missing = Evens ^ evenSet;
        for (Mask u = evenSet; u; u &= u-1)
            missing &= ~doubles[low(u)];
        for (int a : row)
            for (int b : row)
                if (a % 2 == b % 2)
                    missing &= ~(evenBit(fold(a+b)) | evenBit(fold(a-b)));
        if (missing)
            return;
        ++printed;
        cout << row.size();
        for (int x : row)
            cout << ' ' << x;
        cout << '\n';
    }

    // Greedy colouring gives an upper bound on a compatible clique.
    static bool possible(Mask pool, const OddGraph& g, int needed) {
        while (pool && needed > 0) {
            if (popcount(pool) < needed)
                return false;
            Mask part = pool;
            do {
                int i = low(part);
                pool ^= bit(i);
                part &= pool & ~g.adj[i];
            } while (part);
            --needed;
        }
        return needed <= 0;
    }

    // Bron-Kerbosch. 'past' contains compatible vertices passed by earlier
    // branches. A maximal clique must include the pivot or a non-neighbour.
    void oddCliques(const OddGraph& g, Mask picked, Mask pool, Mask past, int need) {
        if (!pool) {
            if (!past && need <= 0)
                write(picked);
            return;
        }
        if (!possible(pool, g, need))
            return;
        int pivot = low(pool), score = -1;
        for (Mask u = pool | past; u; u &= u-1) {
            int i = low(u), degree = popcount(pool & g.adj[i]);
            if (degree > score) {
                pivot = i;
                score = degree;
            }
        }
        for (Mask u = pool & ~g.adj[pivot]; u; u &= u-1) {
            int i = low(u);
            oddCliques(g, picked | bit(i), pool & g.adj[i], past & g.adj[i], need-1);
            pool ^= bit(i);
            past |= bit(i);
        }
    }

    // A sum on the even part either doubles one member or involves three
    // distinct sign pairs. The last two chosen members forbid both signs
    // of their sum and difference among future choices.
    void extend(Mask E, Mask pool, int i, const OddGraph& parent) {
        ++evenRows;
        pool &= ~doubles[i];
        for (Mask v = E; v; v &= v-1) {
            int j = low(v);
            pool &= ~(evenBit(fold(even(i) + even(j))) |
                      evenBit(fold(even(i) - even(j))));
        }
        E |= bit(i);
        OddGraph g;
        g.live = parent.live & allowed[i].live;
        for (int j = 0; j < 45; ++j)
            g.adj[j] = parent.adj[j] & allowed[i].adj[j];
        evenSet = E;
        oddCliques(g, 0, g.live, 0, MinSigns - popcount(E));
        while (pool) {
            int k = low(pool);
            pool ^= bit(k);
            extend(E, pool, k, g);
        }
    }
    void run(int root) {
        Mask eligible = 0;
        for (int i = 0; i < 45; ++i)
            if (gcd(even(i), N) >= root && even(i) != root)
                eligible |= bit(i);
        extend(0, eligible, root / 2 - 1, OddGraph{});
        cerr << "root " << root << " even subsets " << evenRows
             << " maximal sets " << printed << '\n';
    }
};
} // namespace

int main() {
    std::ios::sync_with_stdio(false);
    for (int root : {2, 14, 26})
        Catalogue().run(root);
    return std::cout.flush() ? 0 : 1;
}
