// Entire-group verifier for the residual five-split supports.
// The data stream contains required colour classes only.
// No previously computed bound or search outcome is an input.
#include "pairs.hpp"
#include "limits.hpp"
#include "locality.hpp"

namespace cyclic {
struct Search {
    Core g;
    Known initial;
    Walks walks;
    array<Pair, 32> pairs{};
    long long calls = 0, closures = 0;
    int maxBound = 0;
    bool refined = false;
    Search() : initial(g), walks(g) {
        for (int m = 1; m <= full; m++)
            if (weight(m) == 2) {
                int a = low(m), b = low(m ^ bit(a));
                pairs[m].basic(g, a, b);
            }
    }
    void refine() {
        // Interchangeable colours without required differences have the
        // same initial two-colour records.
        map<pair<int, int>, int> cache;
        for (int m = 1; m <= full; m++)
            if (weight(m) == 2) {
                int a = low(m), b = low(m ^ bit(a));
                auto key = make_pair(g.f[a].none() ? 5 : a, g.f[b].none() ? 5 : b);
                if (cache.count(key))
                    pairs[m] = pairs[cache[key]];
                else {
                    pairs[m].refine(g, initial, a, b);
                    cache[key] = m;
                }
            }
        refined = true;
    }
    bool infeasible(int n, int m, const Bounds &B, const array<int, 5> &degree) {
        int slack = 1 - n, active = 0;
        for (int i = 0; i < 5; i++)
            if (m & bit(i)) {
                slack += degree[i];
                if (degree[i] > B[m ^ bit(i)])
                    active |= bit(i);
            }
        if (slack < 0)
            return true;
        if (!slack && (n & 1))
            for (int d : degree)
                if (d & 1)
                    return true;
        for (int I = active; I; I = (I - 1) & active) {
            int q = -slack;
            for (int i = 0; i < 5; i++)
                if (I & bit(i))
                    q += degree[i] - B[m ^ bit(i)];
            if (walks.fails(I, q, n))
                return true;
        }
        return false;
    }
    // When a clean colour i has to occupy at least need points, its
    // entire neighbourhood is a (full minus i)-clique. Even using all
    // candidate points, every one of them must pass the cover test.
    bool eliminate(int i, int need, const Bounds &B, const Known &known) {
        int m = full ^ bit(i), q = need - 1;
        for (int j = 0; j < 5; j++)
            if (m & bit(j))
                q -= B[m ^ bit(j)];
        if (q <= 0)
            return false;
        Points possible = ~(known.used & ~known.assigned[i]);
        possible.reset(0);
        possible &= ~known.no[i];
        const auto &steps = walks.choices[m];
        bool changed = true;
        while (changed) {
            if (int(possible.count()) < need || (known.assigned[i] & ~possible).any())
                return true;
            changed = false;
            for (auto v = possible; v.any();) {
                int x = first(v);
                v.reset(x);
                for (const auto &c : steps) {
                    int count = 0;
                    for (int d : c)
                        count += possible[(x + d) % M];
                    if (count < q) {
                        possible.reset(x);
                        possible.reset(M - x);
                        changed = true;
                        break;
                    }
                }
            }
        }
        return false;
    }
    // Use a restricted neighbourhood search only on demand. Its cache
    // is local to this fixed assignment, including the ordinary labels.
    int bound(const Known &known, const Bounds &pairCap, bool restrict) {
        Bounds B{};
        B[0] = 1;
        map<tuple<int, int, int, int>, int> cost;
        for (int m = 1; m < full; m++) {
            int k = weight(m);
            if (k == 1) {
                B[m] = g.mono[low(m)];
                continue;
            }
            if (k == 2) {
                B[m] = pairCap[m];
                continue;
            }
            int sum = 1;
            array<int, 5> degree{};
            int triangles = 0;
            for (int i = 0; i < 5; i++)
                if (m & bit(i)) {
                    int h = m ^ bit(i), t = g.cost[i];
                    if (restrict && k == 3 && t > 2) {
                        int u = low(h), v = low(h ^ bit(u));
                        auto key = make_tuple(i, known.assigned[u].none() ? 5 : u,
                                              known.assigned[v].none() ? 5 : v, B[h]);
                        if (!cost.count(key))
                            cost[key] = localCost(g, known, i, h, B[h]);
                        t = cost[key];
                    }
                    degree[i] = B[h] + t;
                    sum += degree[i];
                    if (g.f[i].any())
                        triangles += (g.f[i].count() == 2 && g.f[i][182]) ? 1 : 10;
                }
            B[m] = sum;
            if (k == 3 && triangles == 1)
                B[m] = min(B[m], 17);
            while (infeasible(B[m], m, B, degree))
                B[m]--;
            B[m] = localize(g, m, B[m], B, degree);
        }
        int total = 1, mid = known.c[273];
        array<int, 5> upper{};
        bool odd = false;
        for (int i = 0; i < 5; i++) {
            int n = B[full ^ bit(i)] + g.cost[i];
            if (mid < 0) {
                odd |= n % 2 != 0;
                upper[i] = n & ~1;
            } else
                upper[i] = n - ((n & 1) != int(mid == i));
            total += upper[i];
        }
        if (mid < 0 && odd)
            total++;
        if (total >= M) {
            for (int i = 0; i < 5; i++)
                if (!g.cost[i]) {
                    int need = M - total + upper[i];
                    if (need > 0 && eliminate(i, need, B, known)) {
                        closures++;
                        return M - 1;
                    }
                }
        }
        return total;
    }

    // For a large pair bound, branch over the possibility of lowering
    // it, then over every way that an actual clique can attain it.
    bool visit(const Known &known, Bounds cap, unsigned realized, bool slow) {
        calls++;
        int choice = 0, score = 100000000;
        if (refined) {
            for (int m = 1; m <= full; m++)
                if (weight(m) == 2 && !(realized & (1u << m)) && cap[m] > pairs[m].base) {
                    int a = low(m), b = low(m ^ bit(a));
                    Two test(known, a, b);
                    int best = pairs[m].base, amount = 0;
                    for (const Record &w : pairs[m].patterns) {
                        if (w.size > cap[m])
                            continue;
                        if (w.size < best)
                            break;
                        if ((w.labels & known.used & ~(test.x | test.y)).any())
                            continue;
                        if (test.possible(w.labels & ~known.used)) {
                            best = w.size;
                            amount++;
                        }
                    }
                    cap[m] = best;
                    if (amount && amount < score) {
                        score = amount;
                        choice = m;
                    }
                }
        }
        int u = bound(known, cap, slow);
        if (u < M) {
            maxBound = max(maxBound, u);
            return true;
        }
        if (!choice)
            return false;
        Bounds smaller = cap;
        smaller[choice]--;
        if (!visit(known, smaller, realized, slow))
            return false;
        int a = low(choice), b = low(choice ^ bit(a));
        Two test(known, a, b);
        for (const auto &w : pairs[choice].patterns)
            if (w.size == cap[choice]) {
                if ((w.labels & known.used & ~(test.x | test.y)).any())
                    continue;
                bool failed = test.each(w.labels & ~known.used, [&](const Points &x, const Points &y) {
                    Known extended = known;
                    extended.extend(a, x);
                    extended.extend(b, y);
                    return !visit(extended, cap, realized | (1u << choice), slow);
                });
                if (failed)
                    return false;
            }
        return true;
    }
    int prove() {
        Bounds caps{};
        for (int m = 1; m <= full; m++)
            if (weight(m) == 2)
                caps[m] = pairs[m].upper;
        int upper = bound(initial, caps, false);
        if (upper < M) {
            maxBound = upper;
            return 1;
        }
        // Large cores can be inexpensive with just the three-colour test.
        if (g.all.count() >= 25) {
            upper = bound(initial, caps, true);
            if (upper < M) {
                maxBound = upper;
                return 2;
            }
        }
        refine();
        for (int m = 1; m <= full; m++)
            if (weight(m) == 2)
                caps[m] = pairs[m].upper;
        upper = bound(initial, caps, false);
        if (upper < M) {
            maxBound = upper;
            return 3;
        }
        if (!visit(initial, caps, 0, true))
            return 0;
        return calls == 1 ? 4 : 5;
    }
};
} // namespace cyclic

int main() {
    using namespace cyclic;
    int index, part;
    while (cin >> index >> part) {
        Search search;
        int stage = search.prove();
        cout << index << " " << part << " " << stage << " " << search.calls << " " << search.closures << " "
             << search.maxBound << " " << (stage ? "excluded" : "open") << endl;
    }
    require(cin.eof());
}
