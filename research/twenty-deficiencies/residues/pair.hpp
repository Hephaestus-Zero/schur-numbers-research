// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
#pragma once
#include "sets.hpp"

namespace residues {
using Profile = array<int, 92>;

// For a fixed sign in the first set, which signs in the second
// contribute to the indicated shift?
inline const auto Partners = [] {
    array<array<Mask,92>,91> out{};
    for (int x = 1; x <= 90; ++x)
        for (int y = 1; y <= 90; ++y) {
            out[x][abs(x-y)] |= bit(y);
            out[x][fold(x+y)] |= bit(y);
        }
    return out;
}();

struct Pair {
    Mask left, right;
    int n, m;
    Profile f{};
    int nodes = 0;
    Pair(Mask x, Mask y) : left(x), right(y), n(count(x)), m(count(y)) {
        for (; x; x &= x-1)
            change(low(x), y, 1);
    }
    // Each pair of signs contributes at the folded sum and difference.
    // A step equal to its own negative must be counted twice. Shift
    // zero is dealt with separately by disjointness.
    void change(int i, Mask y, int direction) {
        for (; y; y &= y-1) {
            int j = low(y), k = fold(i+j);
            f[k] += k == 91 ? 2*direction : direction;
            f[abs(i-j)] += direction;
        }
    }
    int peak() const {
        return int(max_element(f.begin()+1, f.end()) - f.begin());
    }

    // A weighted sum of the excesses above the peak cap must be covered
    // by deletions. Credit a deleted endpoint for every incident hit,
    // even when the other endpoint is deleted as well.
    bool enough(int a, int b, int r, int mode, int high) const {
        Profile weight{}, l{}, h{};
        int need = 0;
        for (int d = 1; d <= 91; ++d) {
            int e = f[d]-r;
            if (e <= 0)
                continue;
            weight[d] = mode == 0 ? e : mode == 1 ? e*e : mode == 2 ? 1 :
                        mode == 3 ? int(f[d] == high) : int(e >= 2);
            need += e*weight[d];
        }
        weight[91] *= 2;
        for (Mask x = left; x; x &= x-1) {
            int i = low(x);
            for (Mask y = right; y; y &= y-1) {
                int j = low(y);
                int z = weight[abs(i-j)] + weight[fold(i+j)];
                l[i] += z;
                h[j] += z;
            }
        }
        auto best = [](Profile& v, int k) {
            nth_element(v.begin(), v.begin()+k, v.end(), greater<>());
            return accumulate(v.begin(), v.begin()+k, 0);
        };
        return best(l,n-a) + best(h,m-b) >= need;
    }

    // Search for a disjoint subpair with the requested sizes and peak.
    // An unfinished search returns true and goes to the next test. The
    // cutoff only affects the running time of the complete computation.
    bool possible(Mask x, Mask y, Mask keepX, Mask keepY, int dx, int dy, int r) {
        if (++nodes > 18000)
            return true;
        Mask common = x & y;
        if (count(common) > dx+dy)
            return false;
        int s = peak();
        if (f[s] > r + 2*(dx+dy))
            return false;
        Mask dropX = 0, dropY = 0;
        if (common) {
            dropX = dropY = bit(low(common));
        } else {
            if (f[s] <= r)
                return true;
            // At least one endpoint at this shift must disappear.
            for (Mask v = x & ~keepX; v; v &= v-1)
                if (Partners[low(v)][s] & y)
                    dropX |= bit(low(v));
            for (Mask v = y & ~keepY; v; v &= v-1)
                if (Partners[low(v)][s] & x)
                    dropY |= bit(low(v));
        }
        // Branch on the first such endpoint removed. Earlier choices
        // now belong to the fixed part of the respective set.
        for (Mask t = dropX & ~keepX; dx && t; t &= t-1) {
            int i = low(t);
            change(i,y,-1);
            bool ok = possible(x ^ bit(i),y,keepX,keepY,dx-1,dy,r);
            change(i,y,1);
            if (ok)
                return true;
            keepX |= bit(i);
        }
        for (Mask t = dropY & ~keepY; dy && t; t &= t-1) {
            int i = low(t);
            change(i,x,-1);
            bool ok = possible(x,y ^ bit(i),keepX,keepY,dx,dy-1,r);
            change(i,x,1);
            if (ok)
                return true;
            keepY |= bit(i);
        }
        return false;
    }
};

inline Ring forced(Mask s, int keep) {
    // Removing one sign deletes at most four directed occurrences of a
    // fixed difference. All remaining positive entries are compulsory.
    auto u = unpack(s);
    int occurrences[182]{};
    for (int x : u)
        for (int y : u)
            ++occurrences[(182+x-y)%182];
    Ring out;
    for (int j = 1; j < 182; ++j)
        if (occurrences[j] > 4*(count(s)-keep))
            out.set(j);
    return out;
}

// A clique in these differences avoids both colours, whether or not
// its vertices lie in a pair of translates. Look only for witnesses.
inline bool largeClique(Ring differences, int bound) {
    if (int(differences.count()) < bound)
        return false;
    array<Ring,182> near{};
    for (int j = 1; j < 182; ++j)
        if (differences[j])
            near[j] = (differences << j) | (differences >> (182-j));
    for (int u : Units)
        for (bool interleave : {false,true}) {
            Ring allowed = differences;
            int size = 1; // start at zero
            for (int i = 1; i < 182; ++i) {
                int j = (interleave ? i/2 + (i%2)*91 : i)*u % 182;
                if (!allowed[j])
                    continue;
                if (++size > bound)
                    return true;
                allowed &= near[j];
                if (allowed.none())
                    break;
            }
        }
    return false;
}
} // namespace residues
