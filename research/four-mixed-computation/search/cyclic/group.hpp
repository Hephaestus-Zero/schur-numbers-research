#pragma once
// The last five-split cases, in the complete cyclic group. See docs/cyclic.md.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;

namespace cyclic {
constexpr int M = 546, colours = 5, full = 31;
using Points = bitset<M>;
using Classes = array<Points, colours>;
using Bounds = array<int, 32>;
using List = vector<int>;
using Mask = uint64_t;
constexpr int bit(int i) { return 1 << i; }
int weight(int i) { return popcount(unsigned(i)); }
int low(int i) { return countr_zero(unsigned(i)); }
void require(bool p) {
    if (!p)
        throw runtime_error("cyclic input or invariant");
}
int readInt() {
    int i;
    require(bool(cin >> i));
    return i;
}
int fold(int d) {
    d = abs(d) % M;
    return min(d, M - d);
}
Points shift(Points s, int x) { return (s << x) | (s >> (M - x)); }
int first(const Points &x) {
#ifdef __GLIBCXX__
    return int(x._Find_first());
#else
    for (int i = 0; i < M; i++)
        if (x[i])
            return i;
    return M;
#endif
}
List elements(Points s) {
    List v;
    while (s.any()) {
        int i = first(s);
        s.reset(i);
        v.push_back(i);
    }
    return v;
}
int clique(Points possible, Points edges) {
    int best = 0;
    auto visit = [&](auto &&self, Points p, int len) -> void {
        best = max(best, len);
        while (len + int(p.count()) > best) {
            int x = first(p);
            p.reset(x);
            self(self, p & shift(edges, x), len + 1);
        }
    };
    visit(visit, possible, 0);
    return best;
}

struct Core {
    Classes f{}; // Required differences, always signed.
    Points all{};
    array<int, M> colour{};
    array<int, 5> cost{}, mono{};
    array<vector<Points>, 5> covers;
    // A minimum cover includes the chosen vertex or all its neighbours.
    void links(int i) {
        const auto &F = f[i];
        auto &out = covers[i];
        int best = int(F.count());
        auto go = [&](auto &&self, Points p, Points selected) -> void {
            if (int(selected.count()) > best)
                return;
            int d = 0, root = 0;
            Points nb;
            for (auto v = p; v.any();) {
                int x = first(v);
                v.reset(x);
                auto q = shift(F, x) & p;
                if (int(q.count()) > d) {
                    d = int(q.count());
                    root = x;
                    nb = q;
                }
            }
            if (!d) {
                if (int(selected.count()) < best) {
                    out.clear();
                    best = int(selected.count());
                }
                out.push_back(selected);
                return;
            }
            self(self, Points(p).reset(root), Points(selected).set(root));
            self(self, p & ~nb, selected | nb);
        };
        go(go, F, {});
        require(!out.empty());
        for (const auto &c : out) {
            require(int(c.count()) == best);
            for (auto v = F & ~c; v.any();) {
                int x = first(v);
                v.reset(x);
                require(!(v & shift(F, x)).any());
            }
        }
        cost[i] = best;
        mono[i] = max(2, 1 + clique(F, F));
    }
    Core() {
        colour.fill(-1);
        for (int i = 0; i < colours; i++) {
            int k = readInt();
            require(0 <= k && k < 64);
            for (int j = 0; j < k; j++) {
                int x = readInt();
                require(x > 0 && x < M && colour[x] < 0);
                f[i].set(x);
                all.set(x);
                colour[x] = i;
            }
            for (int x : elements(f[i]))
                require(f[i][M - x]);
            links(i);
        }
        require(colour[182] >= 0);
        require(accumulate(cost.begin(), cost.end(), 0) <= 10);
    }
};

// A new label cannot make a monochromatic triangle with previously
// assigned differences. Also forbid both halves of an even difference.
// The only order-three label (182) is already compulsory.
Points banned(Points assigned) {
    Points no;
    for (auto v = assigned; v.any();) {
        int x = first(v);
        v.reset(x);
        no |= shift(assigned, x);
        if (!(x & 1))
            no.set(x / 2);
    }
    return no;
}
struct Known {
    Classes assigned, no;
    Points used;
    array<int, M> c;
    explicit Known(const Core &g) : assigned(g.f), used(g.all), c(g.colour) {
        for (int i = 0; i < colours; i++)
            no[i] = banned(assigned[i]);
    }
    void extend(int i, Points q) {
        for (auto v = q & ~assigned[i]; v.any();) {
            int x = first(v);
            v.reset(x);
            require(c[x] < 0);
            c[x] = i;
        }
        assigned[i] = q;
        no[i] = banned(q);
        used |= q;
    }
};

struct Two {
    Points x, y, noX, noY;
    Two(const Known &known, int a, int b)
        : x(known.assigned[a]), y(known.assigned[b]), noX(known.no[a]), noY(known.no[b]) {}
    // Each bit of left denotes one positive folded label. The callback
    // returns true only to request early termination.
    template <class Visit>
    static bool enumerate(Points a, Points b, Points left, Points f, Points g, Visit &visit) {
        while (left.any()) {
            if ((f & g & left).any())
                return false;
            auto forced = left & (f | g);
            if (forced.none()) {
                int i = first(left);
                Points right = g;
                right.set(i);
                if (enumerate(a, b, left, f, right, visit))
                    return true;
                f.set(i);
                forced.set(i);
            }
            int d = first(forced);
            left.reset(d);
            auto &q = f[d] ? b : a;
            auto &no = f[d] ? g : f;
            q.set(d);
            q.set(M - d);
            no |= shift(q, d) | shift(q, M - d);
            if (!(d & 1)) {
                no.set(d / 2);
                no.set((M - d) / 2);
            }
        }
        return visit(a, b);
    }
    template <class Visit> bool each(Points distances, Visit visit) const {
        return enumerate(x, y, distances, noX, noY, visit);
    }
    bool possible(Points d) const {
        return each(d, [](const Points &, const Points &) { return true; });
    }
};
} // namespace cyclic
