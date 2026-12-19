#pragma once
#include "group.hpp"

namespace cyclic {
// In an A-clique with three colours consider the i-neighbours of a
// vertex translated to zero. Their intersection with F_i must be
// feasible using the other two colours on all non-i differences.
int localCost(const Core &g, const Known &known, int i, int other, int twoBound) {
    if (g.cost[i] <= 2)
        return g.cost[i];
    int a = low(other), b = low(other ^ bit(a));
    auto v = elements(g.f[i]);
    auto score = [&](int x) {
        int z = 0;
        for (const auto &p : g.covers[i])
            z += p[x];
        return z;
    };
    stable_sort(v.begin(), v.end(), [&](int x, int y) { return score(x) > score(y); });
    int k = int(v.size());
    require(k < 64);
    Mask adj[64] = {}, next[64] = {};
    for (int x = 0; x < k; x++)
        for (int y = 0; y < k; y++) {
            int d = fold(v[x] - v[y]), c = known.c[d];
            if (c == i) {
                require(g.f[i][d]);
                adj[x] |= Mask(1) << y;
            }
            if (c < 0 || c == i || c == a || c == b)
                next[x] |= Mask(1) << y;
        }
    auto alpha = [&](auto &&self, Mask p) -> int {
        int best = 0;
        while (popcount(p) > best) {
            int x = countr_zero(p);
            p &= p - 1;
            best = max(best, 1 + self(self, p & ~adj[x]));
        }
        return best;
    };
    vector<Mask> covers;
    for (const auto &p : g.covers[i]) {
        Mask cover = 0;
        for (int x = 0; x < k; x++)
            if (p[v[x]])
                cover |= Mask(1) << x;
        covers.push_back(cover);
    }
    Two pair(known, a, b);
    int steps = 0;
    for (int target = g.cost[i]; target > 0; target--) {
        // The cover number is |Q| - alpha(Q). Stopping on a possible
        // subset or reaching the local work limit retains the larger cap.
        auto visit = [&](auto &&self, Mask chosen, Mask opts, Points missing) -> bool {
            if (++steps > 500000)
                return true;
            int independent = alpha(alpha, chosen);
            if (independent > twoBound)
                return false;
            if (popcount(chosen) >= target + independent)
                return pair.possible(missing);
            if (popcount(chosen) >= 6 && !pair.possible(missing))
                return false;
            while (opts) {
                if (popcount(chosen | opts) < target + independent)
                    return false;
                for (auto cover : covers)
                    if (popcount((chosen | opts) & cover) < target)
                        return false;
                int x = countr_zero(opts);
                opts &= opts - 1;
                auto d = missing;
                for (Mask q = chosen; q; q &= q - 1) {
                    int diff = fold(v[x] - v[countr_zero(q)]);
                    if (known.c[diff] < 0)
                        d.set(diff);
                }
                if (self(self, chosen | (Mask(1) << x), opts & next[x], d))
                    return true;
            }
            return false;
        };
        if (visit(visit, 0, (Mask(1) << k) - 1, {}))
            return target;
    }
    return 0;
}

// Pick some covers, not necessarily all combinations. Each gives its
// own necessary inequality. Larger lists can only strengthen the test.
struct Walks {
    array<vector<List>, 32> choices;
    explicit Walks(const Core &g) {
        choices[0] = {{}};
        for (int m = 1; m <= full; m++) {
            int i = low(m);
            for (const List &prev : choices[m ^ bit(i)]) {
                for (const auto &c : g.covers[i]) {
                    List q = elements(c);
                    q.insert(q.end(), prev.begin(), prev.end());
                    require(q.size() <= 10);
                    choices[m].push_back(move(q));
                    if (choices[m].size() == 40)
                        break;
                }
                if (choices[m].size() == 40)
                    break;
            }
        }
    }
    // From an occupied point at least q^s length-s walks stay in the
    // clique. Even the m best endpoints, one fixed at zero, must allow it.
    bool impossible(const List &steps, int q, int n) {
        require(n > 0 && n <= M && q >= 1 && q <= int(steps.size()));
        if (q == int(steps.size())) {
            int d = M;
            for (int x : steps)
                d = gcd(d, x);
            return n % (M / d) != 0;
        }
        using Count = uint64_t;
        // There are at most ten steps and eleven convolutions.
        // Every prefix sum is at most 10^11.
        array<Count, M> a{}, b{};
        Count demand = 1;
        a[0] = 1;
        for (int s = 1; s <= 11; s++) {
            b.fill(0);
            demand *= q;
            for (int x : steps)
                for (int i = 0; i < M; i++)
                    b[(i + x) % M] += a[i];
            a = b;
            if (s >= 2) {
                nth_element(b.begin() + 1, b.begin() + n, b.end(), greater<>());
                if (accumulate(b.begin(), b.begin() + n, Count(0)) < demand)
                    return true;
            }
        }
        return false;
    }
    map<tuple<int, int, int>, bool> tested;
    bool fails(int active, int q, int n) {
        if (q <= 0)
            return false;
        auto key = make_tuple(active, q, n);
        if (auto it = tested.find(key); it != tested.end())
            return it->second;
        for (const auto &steps : choices[active])
            if (impossible(steps, q, n))
                return tested[key] = true;
        return tested[key] = false;
    }
};
} // namespace cyclic
