// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
#pragma once
#include "sets.hpp"

namespace residues {
// The complement of two proposed supersets must still contain a
// sum-free set large enough to reach the target union. Keep a graph
// of forbidden pairs for the partial choice.
struct Extension {
    Graph doubles{};
    array<Graph,91> thirds{};
    Extension() {
        for (int i = 1; i <= 90; ++i)
            for (int j = 1; j <= 90; ++j) {
                if (i == j || fold(2*i) == j || fold(2*j) == i)
                    doubles[i] |= bit(j);
                thirds[i][j] = bit(fold(i+j)) | bit(abs(i-j));
            }
    }
    bool exists(Mask pool, int need, const Graph& bad) const {
        if (need <= 1)
            return need <= 0 || pool;
        if (count(pool) < need)
            return false;
        // At most one sign from each mutually incompatible group. A
        // solution uses a sign from the need-th group or a later one.
        int order[90], n = 0, groups = 0;
        Mask left = pool;
        while (left) {
            ++groups;
            for (Mask part = left; part;) {
                int i = low(part);
                left ^= bit(i);
                part &= bad[i] & left;
                if (groups >= need)
                    order[n++] = i;
            }
            if (groups + count(left) < need)
                return false;
        }
        while (n) {
            int x = order[--n];
            pool ^= bit(x);
            Mask next = pool & ~bad[x];
            if (count(next) < need-1)
                continue;
            Graph child;
            for (Mask t = next; t; t &= t-1) {
                int y = low(t);
                child[y] = bad[y] | thirds[x][y];
            }
            if (exists(next, need-1, child))
                return true;
        }
        return false;
    }
};
} // namespace residues
