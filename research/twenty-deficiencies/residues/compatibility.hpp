// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace parity {
using namespace std;
using Mask = uint64_t;
constexpr int N = 182;
constexpr Mask bit(int i) { return Mask(1) << i; }
constexpr Mask Odds = bit(45) - 1;
constexpr Mask Evens = bit(45) - 1;
inline int low(Mask v) { return countr_zero(v); }
inline int fold(int x) {
    int d = abs(x) % N;
    return min(d, N - d);
}
inline int even(int i) { return 2*i + 2; }
inline int odd(int i) { return 2*i + 1; }
inline Mask evenBit(int d) { return d == 0 ? 0 : bit(d / 2 - 1); }

struct OddGraph {
    // Odd sign pairs are adjacent if they may be used together.
    Mask live = Odds;
    array<Mask, 45> adj{};
    OddGraph() {
        for (int j = 0; j < 45; ++j)
            adj[j] = Odds ^ bit(j);
    }
};

struct Compatibility {
    array<OddGraph, 45> allowed;
    array<Mask, 45> doubles{};
    Compatibility() {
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
};
} // namespace parity
