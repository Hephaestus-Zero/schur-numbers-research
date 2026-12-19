// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
#pragma once
#include "../residues/triples.hpp"

namespace residues {
// The first replay deliberately uses the original bound for 70 signs.
// With 69 signs, the 720 bound is for actual intersections, never for
// arbitrary cliques in the intersection of two difference sets.
struct Target {
    int signs;
    explicit Target(int k) : signs(k) {
        check(k == 69 || k == 70, "unsupported target");
    }
    int peak(int k) const {
        return signs == 69 && k ? min(21,360/k) : cap(k);
    }
    int first() const { return (signs+2)/3; }
};

struct Completion {
    Target target;
    long long nodes = 0, weights = 0, splits = 0, alternatives = 0;
    int depth = 0;
    explicit Completion(Target goal) : target(goal) {}

    // The three masks are supersets of A,B,C. No disjointness between
    // supersets is assumed. Return true for a case that remains open.
    bool possible(Mask x, Mask y, Mask z, int a, int b, int c, int level = 0) {
        ++nodes;
        depth = max(depth,level);
        int n = count(x), m = count(y), k = count(z);
        int slack = count(x | y | z) - target.signs;
        if (slack < 0 || n < a || m < b || k < c ||
            count(x | y) < a+b || count(x | z) < a+c || count(y | z) < b+c)
            return false;
        int ab = target.peak(c), ac = target.peak(b), bc = target.peak(a);
        Mask shared = (x & y) | (x & z) | (y & z);
        Mask u = x & ~shared, v = y & ~shared, w = z & ~shared;

        // At most 'slack' unique signs can disappear from the union.
        // The analogous test on whole masks uses the two separate
        // deletion budgets, which include losses at shared signs.
        if (!within(u,v,ab+2*slack) || !within(u,w,ac+2*slack) ||
            !within(v,w,bc+2*slack))
            return false;
        if (!within(x,z,ac+2*(n-a+k-c)) || !within(y,z,bc+2*(m-b+k-c)) ||
            !within(x,y,ab+2*(n-a+m-b)))
            return false;
        ++weights;
        if (!sufficientLoss(u,v,w,slack))
            return false;
        if (!shared) {
            // Only at a leaf, use the exact size budget on each part.
            // A clique of five on the three forced difference sets is
            // impossible. A passing or interrupted pair test proves nothing.
            Ring common = forced(x,a) & forced(y,b) & forced(z,c);
            if (largeClique(common,4))
                return false;
            auto pairTest = [&](Mask l, Mask h, int i, int j, int cap) {
                Pair p(l,h);
                int highest = p.f[p.peak()];
                if (highest <= cap)
                    return true;
                for (int mode = 0; mode < 5; ++mode)
                    if (!p.enough(i,j,cap,mode,highest))
                        return false;
                return p.possible(l,h,0,0,p.n-i,p.m-j,cap);
            };
            if (!pairTest(x,y,a,b,ab) || !pairTest(x,z,a,c,ac) || !pairTest(y,z,b,c,bc))
                return false;
            return true;
        }

        // Choose a possible owner for one shared sign. If it is unused
        // in the actual sets, every branch still permits that omission.
        ++splits;
        if (!level)
            ++alternatives;
        Mask i = shared & -shared;
        return ((x & i) && possible(x,y & ~i,z & ~i,a,b,c,level+1)) ||
               ((y & i) && possible(x & ~i,y,z & ~i,a,b,c,level+1)) ||
               ((z & i) && possible(x & ~i,y & ~i,z,a,b,c,level+1));
    }

    void test(Mask x, Mask y, Mask z, int a, int b, int c) {
        if (!possible(x,y,z,a,b,c))
            return;
        cerr << "unresolved sizes " << a << ' ' << b << ' ' << c << '\n';
        for (Mask s : {x,y,z}) {
            print(cerr,s);
            cerr << '\n';
        }
        throw runtime_error("an unresolved triple remains");
    }
};
} // namespace residues
