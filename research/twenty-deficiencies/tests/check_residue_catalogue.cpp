// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// Second enumeration of maximal symmetric sum-free sets, without a
// parity decomposition or a fixed compatibility graph. Requires uint128.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>

namespace {
using namespace std;
using Word = unsigned __int128;
using Graph = array<Word, 92>;
#ifdef AT_LEAST_THIRTY
constexpr int Target = 30;
#elif defined(INCLUDE_TWENTY)
constexpr int Target = 20;
#else
constexpr int Target = 21;
#endif
constexpr Word bit(int i) { return Word(1) << i; }
int count(Word w) { return popcount(uint64_t(w)) + popcount(uint64_t(w >> 64)); }
int first(Word w) {
    return uint64_t(w) ? countr_zero(uint64_t(w)) : 64 + countr_zero(uint64_t(w >> 64));
}
int fold(int x) {
    x = abs(x) % 182;
    return min(x, 182-x);
}
Graph conflict, third[92];
long long nodes = 0, written = 0;

void emit(Word chosen) {
    ++written;
    cout << count(chosen);
    for (; chosen; chosen &= chosen - 1)
        cout << ' ' << first(chosen);
    cout << '\n';
}

// Partition the pool into classes of incompatible labels. A large
// extension must take some label placed in class need or later.
int branch(Word pool, const Graph& forbidden, int need, int* order) {
    int n = 0, groups = 0;
    while (pool) {
        Word part = pool;
        ++groups;
        while (part) {
            int x = first(part);
            pool ^= bit(x);
            part &= forbidden[x] & pool;
            if (groups >= need)
                order[n++] = x;
        }
        if (groups + count(pool) < need)
            return 0;
    }
    return n;
}

// 'pool' is restricted by enumeration order. 'open' keeps all legal
// one-label extensions, including the labels passed by earlier branches.
void visit(Word chosen, Word pool, int need, const Graph& forbidden, Word open) {
    ++nodes;
    if (!pool) {
        if (!open && need <= 0)
            emit(chosen);
        return;
    }
    int order[92];
    int n = branch(pool, forbidden, need, order);
    while (n) {
        int x = order[--n];
        pool ^= bit(x);
        Word next = pool & ~forbidden[x];
        if (count(next) < need - 1)
            continue;
        Graph child;
        for (Word v = next; v; v &= v - 1) {
            int y = first(v);
            child[y] = forbidden[y] | third[x][y];
        }
        Word outside = open & ~conflict[x];
        for (Word v = chosen; v && outside; v &= v-1)
            outside &= ~third[x][first(v)];
        visit(chosen | bit(x), next, need - 1, child, outside);
    }
}

void run(int root) {
    Word allowed = 0, all = 0;
    Graph graph;
    for (int x = 1; x <= 90; ++x) {
        all |= bit(x);
        if (x % 2 || gcd(x, 182) >= root)
            allowed |= bit(x);
        graph[x] = conflict[x] | third[root][x];
    }
    nodes = written = 0;
    visit(bit(root), allowed & ~conflict[root], Target - 1, graph, all & ~conflict[root]);
    cerr << "root " << root << " nodes " << nodes << " maximal sets " << written << '\n';
}
} // namespace

int main() {
    std::ios::sync_with_stdio(false);
    for (int x = 1; x <= 90; ++x)
        for (int y = 1; y <= 90; ++y) {
            if (x == y || fold(2*x) == y || fold(2*y) == x)
                conflict[x] |= bit(y);
            third[x][y] = bit(fold(x+y)) | bit(fold(x-y));
        }
    for (int root : {2, 14, 26})
        run(root);
    return std::cout.flush() ? 0 : 1;
}
