#pragma once
#include "group.hpp"

namespace cyclic {
// In a two-colour clique the a-neighbours of an anchor split as Q
// (required differences in F_a) and R (all other differences).
// Use the same degree lemma as in five/README.md, on the full group.
int degree(const Core &g, int a, int b) {
    int best = max(g.mono[a], g.mono[b]);
    const auto &A = g.f[a], &B = g.f[b];
    auto bad = g.all & ~(A | B);
    auto go = [&](auto &&self, Points q, Points opts, int len, Points joined, Points common) -> void {
        best = max(best, len + int(joined.any()));
        if (len && g.mono[b] >= 3 && len + g.mono[b] - 1 > best)
            best = max(best, len + clique(common, B));
        while (opts.any() && len + int(opts.count()) + g.mono[b] > best) {
            int x = first(opts);
            opts.reset(x);
            auto ax = shift(A, x), bx = shift(B, x);
            auto next = opts & ~shift(bad, x);
            auto far = q & ~ax, J = joined;
            if (far.any())
                J &= bx;
            for (auto v = far; v.any();) {
                int y = first(v);
                v.reset(y);
                auto ay = shift(A, y), by = shift(B, y);
                if (bx[y]) {
                    J &= by;
                    next &= ax | ay | (bx & by);
                } else {
                    J.reset();
                    next &= ax | ay;
                }
            }
            self(self, Points(q).set(x), next, len + 1, J, common & bx);
        }
    };
    if (A.any())
        go(go, {}, A, 0, ~Points(), Points(~A).reset(0));
    return best;
}

struct Record {
    int size;
    Points labels; // Folded distances outside the required core.
};
struct Pair {
    int base = 0, upper = 0;
    vector<Record> patterns;
    void basic(const Core &g, int a, int b) {
        upper = 1 + degree(g, a, b) + degree(g, b, a);
        upper = min(upper, 1 + g.mono[a] + g.mono[b] + g.cost[a] + g.cost[b]);
        base = upper;
    }
    // With two 3-clique colours, a disconnected clique of size 7 has
    // a connected component on six points with two opposite triangles.
    bool opposite(const Core &g, int a, int b, const List &w) const {
        if (w.size() != 6 || g.mono[a] != 3 || g.mono[b] != 3)
            return false;
        for (int mask = 1; mask < 64; mask++)
            if (weight(mask) == 3) {
                bool fits = true;
                for (int i = 0; i < 6; i++)
                    for (int j = 0; j < i; j++)
                        if (!((mask >> i ^ mask >> j) & 1)) {
                            if (g.colour[fold(w[i] - w[j])] != ((mask >> i & 1) ? a : b))
                                fits = false;
                        }
                if (fits)
                    return true;
            }
        return false;
    }
    // Enumerate the vertex sets obtainable by attaching a monochromatic
    // triangle along at least one vertex. Canonicalize by translation and
    // negation. No dilation of the integer word is involved.
    void refine(const Core &g, const Known &initial, int a, int b) {
        int cut = max({5, 2 * g.mono[a], 2 * g.mono[b]});
        if (g.mono[a] == g.mono[b] && g.mono[a] > 3)
            cut++;
        if (upper <= cut)
            return;
        base = cut;
        Two pair(initial, a, b);
        vector<std::pair<int, int>> links;
        for (int j : {a, b}) {
            auto F = elements(g.f[j]);
            for (int x : F)
                for (int y : F)
                    if (x < y && g.f[j][y - x])
                        links.emplace_back(x, y);
        }
        set<List> seen;
        set<std::pair<int, List>> saved;
        auto go = [&](auto &&self, List w) -> void {
            const int n = int(w.size());
            if (n > upper)
                return;
            Points labels;
            for (int i = 0; i < n; i++)
                for (int j = 0; j < i; j++) {
                    int d = fold(w[i] - w[j]), col = g.colour[d];
                    if (col < 0)
                        labels.set(d);
                    else if (col != a && col != b)
                        return;
                }
            if (!pair.possible(labels))
                return;
            List key;
            for (int h : w)
                for (int sign : {1, -1}) {
                    List u;
                    for (int p : w)
                        u.push_back((M + sign * (p - h)) % M);
                    sort(u.begin(), u.end());
                    if (key.empty() || key > u)
                        key = move(u);
                }
            if (!seen.insert(key).second)
                return;
            int k = opposite(g, a, b, w) ? 7 : n;
            if (k > base && saved.emplace(k, elements(labels)).second)
                patterns.push_back({k, labels});
            if (n == upper)
                return;
            for (int t = 0; t < n; t++)
                for (auto [x, y] : links) {
                    for (int d : {x, y}) {
                        int v = (w[t] + d) % M;
                        if (find(w.begin(), w.end(), v) == w.end())
                            w.push_back(v);
                    }
                    if (int(w.size()) > n)
                        self(self, w);
                    w.resize(n);
                }
        };
        go(go, {0});
        sort(patterns.begin(), patterns.end(),
             [](const Record &x, const Record &y) { return x.size > y.size; });
        upper = patterns.empty() ? base : patterns.front().size;
    }
};
} // namespace cyclic
