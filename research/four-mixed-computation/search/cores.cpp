// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// Enumerate the exact red triangle cores that survive necessary tests.
// The modes 20, 21, 30 and 31 record how many noncentral red marks
// we use, followed by whether the step of order three is red.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
constexpr int M = 546, Q = 182;
using Vec = vector<int>;
using Bits = uint32_t;
using Triple = array<int, 3>;
using Flags = bitset<M>;

void require(bool p) {
    if (!p)
        throw runtime_error("red enumeration invariant");
}
int neg(int x) { return M - x; } // x is always nonzero
int fold(int x) {
    int v = abs(x) % M;
    return min(M - v, v);
}
Triple tri(int a, int b, int c) {
    Triple t{fold(a), fold(b), fold(c)};
    sort(t.begin(), t.end());
    return t;
}

struct Graph {
    Bits adj[32]{};
    void join(int i, int j) {
        adj[i] |= 1u << j;
        adj[j] |= 1u << i;
    }
    bool bipartite(Bits active) const {
        Bits side[2]{}, todo = active;
        while (todo) {
            Bits q = todo & -todo;
            side[0] |= q;
            todo ^= q;
            for (int part = 0; q; part ^= 1) {
                Bits out = 0;
                for (Bits v = q; v; v &= v - 1)
                    out |= adj[countr_zero(v)];
                if (out & side[part])
                    return false;
                q = out & todo;
                todo ^= q;
                side[part ^ 1] |= q;
            }
        }
        return true;
    }
};

struct Enumeration {
    int k;
    bool centre;
    Vec units, allUnits, choices;
    int small[M]{};
    int mult[M][M]{};
    long long reps = 0, orbitSum = 0, accepted = 0;
    set<Vec> results;

    explicit Enumeration(const string& mode) {
        require(mode == "20" || mode == "21" || mode == "30" || mode == "31");
        k = mode[0] - '0';
        centre = mode[1] == '1';
        for (int i = 1; i < M; ++i) {
            if (gcd(i, M) == 1) {
                allUnits.push_back(i);
                if (i % 3 == 1)
                    units.push_back(i);
                for (int j = 0; j < M; ++j)
                    mult[i][j] = i * j % M;
            }
            if (fold(i) != Q && i != 273)
                choices.push_back(i);
        }
        require(units.size() == 72 && allUnits.size() == 144 && choices.size() == 542);
        for (int x : choices) {
            small[x] = x;
            for (int u : units)
                small[x] = min(small[x], mult[u][x]);
        }
    }

    // Only folded labels are returned. Every unit or its negative fixes Q.
    Vec canonical(const Vec& labels) const {
        Vec best = labels, tmp(labels.size());
        if (best.empty())
            return best;
        for (int u : units) {
            int least = M;
            for (int x : labels)
                least = min(least, fold(mult[u][x]));
            if (least > best[0])
                continue;
            for (size_t i = 0; i < labels.size(); ++i)
                tmp[i] = fold(mult[u][labels[i]]);
            sort(tmp.begin(), tmp.end());
            if (tmp < best)
                best = tmp;
        }
        return best;
    }

    // A unit can change the order of the word. Try all possible maps back.
    // The opposite of each selected site is a hole in the red word class.
    // In mode 31 we may first switch any nonterminal hole, moving the word
    // to mode 30 or 21. It suffices here to keep all four holes terminal.
    bool feasible(const Vec& selected, const Vec& labels) const {
        const bool allTerminal = k == 3 && centre;
        for (int u : allUnits) {
            Flags holes, red;
            Vec terminal, sites;
            for (int a : selected) {
                int d = neg(mult[u][a]);
                holes.set(d);
                if (allTerminal || d < 273)
                    terminal.push_back(d);
            }
            bool fail = false;
            for (int x : terminal)
                for (int y : terminal)
                    if (x + y < (allTerminal ? M : 273) && holes[x + y])
                        fail = true;
            if (fail)
                continue;
            for (int d : labels) {
                int x = mult[u][d], y = neg(x);
                if (!holes[x]) {
                    red.set(x);
                    sites.push_back(x);
                }
                if (x != y && !holes[y]) {
                    red.set(y);
                    sites.push_back(y);
                }
            }
            for (int x : sites)
                for (int y : sites)
                    if (x + y < M && red[x + y])
                        fail = true;
            if (!fail)
                return true;
        }
        return false;
    }

    void process(Vec selected) {
        ++reps;
        if (centre)
            selected.push_back(Q);
        set<int> mandatory, all;
        set<Triple> legal;
        for (int x : selected)
            mandatory.insert(fold(x));
        all = mandatory;
        for (int x : selected)
            for (int y : selected) {
                int z = fold(x + y);
                require(z > 0);
                if (z == Q && !centre)
                    continue;
                all.insert(z);
                legal.insert(tri(x, y, z));
            }
        const Vec pool(all.begin(), all.end());
        bool pairOnly = k == 2 && !centre;
        if (pairOnly && pool.size() == 5 && !all.count(273))
            return; // ten distinct slots, ruled out by the two Lean coincidence lemmas

        // Associate each optional label with one bit. A link edge is present
        // precisely when all its required optional bits are present.
        Vec pts;
        array<int, M> id{};
        array<Bits, M> mask{};
        int extra = 0;
        for (int d : pool) {
            Bits bit = mandatory.count(d) ? 0 : (1u << extra++);
            mask[d] = mask[M - d] = bit;
            id[d] = int(pts.size());
            pts.push_back(d);
            if (d != M - d) {
                id[M - d] = int(pts.size());
                pts.push_back(M - d);
            }
        }
        require(extra <= 9 && pts.size() <= 28);
        Graph whole;
        struct Arc {
            int i, j;
            Bits test;
        };
        vector<Arc> edges;
        const Bits limit = 1u << extra;
        bool skip[512]{};
        for (int x : pts)
            for (int y : pts) {
                int z = fold(x - y);
                if (x >= y || !all.count(z))
                    continue;
                Bits test = mask[x] | mask[y] | mask[z];
                if (!legal.count(tri(x, y, z))) {
                    if (!test)
                        return;
                    skip[test] = true;
                } else {
                    whole.join(id[x], id[y]);
                    edges.push_back({id[x], id[y], test});
                }
            }
        if (!pairOnly && whole.bipartite((1u << pts.size()) - 1))
            return;

        // Supersets of a forbidden triangle or a failed word test fail too.
        // Bipartiteness is not upward closed, so it never sets a skip bit.
        for (Bits s = 0; s < limit; ++s) {
            if (!skip[s]) {
                Graph graph;
                Bits active = 0;
                for (auto [i, j, need] : edges)
                    if ((s & need) == need) {
                        graph.join(i, j);
                        active |= (1u << i) | (1u << j);
                    }
                if (!pairOnly && graph.bipartite(active))
                    continue;
                Vec labels, core;
                for (int d : pool)
                    if (!mask[d] || (s & mask[d])) {
                        labels.push_back(d);
                        require(((active >> id[d]) & 1) == ((active >> id[M - d]) & 1));
                        if ((active >> id[d]) & 1)
                            core.push_back(d);
                    }
                if (feasible(selected, labels)) {
                    ++accepted;
                    results.insert(canonical(core));
                    continue;
                }
            }
            for (Bits v = (limit - 1) ^ s; v; v &= v - 1)
                skip[s | (v & -v)] = true;
        }
    }

    // Enumerate one lexicographic minimum of each directed orbit under
    // the 72 units fixing Q. Check the total mass by orbit-stabilizer.
    void representative(const Vec& a) {
        int stabilizer = 0;
        Vec b(k);
        for (int u : units) {
            for (int i = 0; i < k; ++i)
                b[i] = mult[u][a[i]];
            if (*min_element(b.begin(), b.end()) > a[0])
                continue;
            sort(b.begin(), b.end());
            if (b < a)
                return;
            if (b == a)
                ++stabilizer;
        }
        require(stabilizer && 72 % stabilizer == 0);
        orbitSum += 72 / stabilizer;
        process(a);
    }

    void grow(Vec& a) {
        if (int(a.size()) == k) {
            representative(a);
            return;
        }
        for (int x : choices) {
            if (a.empty() ? small[x] != x : (x <= a.back() || small[x] < a[0]))
                continue;
            if (find(a.begin(), a.end(), neg(x)) != a.end())
                continue;
            a.push_back(x);
            grow(a);
            a.pop_back();
        }
    }
};
} // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        cerr << "Usage: cores {20|21|30|31}\n";
        return 1;
    }
    ios::sync_with_stdio(false);
    static Enumeration search(argv[1]);
    Vec a;
    search.grow(a);
    require(search.orbitSum == (search.k == 2 ? 146340 : 26243640));
    cerr << argv[1] << " directed " << search.orbitSum << " representatives " << search.reps
         << " accepted " << search.accepted << " cores " << search.results.size() << '\n';
    for (const auto& s : search.results) {
        cout << s.size();
        for (int x : s)
            cout << ' ' << x;
        cout << '\n';
    }
    require(bool(cout.flush()));
}
