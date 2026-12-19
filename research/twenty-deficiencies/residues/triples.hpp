// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
#pragma once
#include "pair.hpp"

namespace residues {
// Cover the sign classes outside X and Y using one or two cosets at
// a time. When all internal differences are compulsory in both colours,
// C can use at most four members of a part. In a 7-coset four members
// already generate every internal difference, so three is the limit.
inline bool cosets(Mask outside, Ring common, int need, int modulus) {
    common.set(0);
    auto full = [&](int k) {
        for (int i = k; i < 182; i += modulus)
            if (!common[i])
                return false;
        return true;
    };
    if (!full(0))
        return false;
    vector<int> used(modulus);
    for (int i : unpack(outside))
        used[i % modulus] = 1;
    int width = 182/modulus;
    int upper = 0;
    for (int i = 0; i < modulus; ++i) {
        if (!used[i])
            continue;
        int price = min(4,width/2);
        for (int j = i+1; j < modulus; ++j)
            if (used[j] && full(j-i)) {
                used[j] = 0;
                price = 4;
                break;
            }
        upper += price;
    }
    return upper < 2*need;
}

// Retain only the signs belonging to exactly one of the three proposed
// supersets. At most 'slack' of them can be absent in the actual sets.
// Every shift with f > 4 needs f-4 hits removed. Charge that demand
// with weight (f-4)^2, then give the most valuable signs full credit.
inline bool sufficientLoss(Mask u, Mask v, Mask w, int slack) {
    auto x = unpack(u), y = unpack(v), z = unpack(w);
    int f[182][182]{};
    for (int i : x)
        for (int j : y)
            for (int k : z)
                ++f[(182+i-j)%182][(182+i-k)%182];
    long long demand = 0;
    for (auto& row : f)
        for (int& val : row) {
            int e = max(0,val-4);
            val = e*e;
            demand += e*val;
        }
    array<long long,91> gain{};
    for (int i : x)
        for (int j : y)
            for (int k : z) {
                int weight = f[(182+i-j)%182][(182+i-k)%182];
                gain[fold(i)] += weight;
                gain[fold(j)] += weight;
                gain[fold(k)] += weight;
            }
    sort(gain.begin(), gain.end(), greater<>());
    return accumulate(gain.begin(), gain.begin()+slack, 0LL) >= demand;
}

// Only an upper bound is needed. A sign deletion loses at most two
// points in a pair intersection.
inline bool within(Mask x, Mask y, int bound) {
    Profile f{};
    for (; x; x &= x-1) {
        int i = low(x);
        for (Mask t = y; t; t &= t-1) {
            int j = low(t), k = fold(i+j);
            if (++f[abs(i-j)] > bound)
                return false;
            f[k] += 1 + (k == 91);
            if (f[k] > bound)
                return false;
        }
    }
    // The loop counts only half the overlap at shift zero.
    return 2*f[0] <= bound;
}

struct Third {
    long long inspected = 0, full = 0, weighted = 0;
    void run(const Catalogue& data, Mask x, Mask y, int a, int b, int c) {
        check(c >= 21, "unresolved pair below the third-set threshold");
        ++inspected;
        int n = count(x), m = count(y);
        for (int k = c; k <= 45; ++k) {
            for (Mask z : data.all[k]) {
                int slack = count(x | y | z)-Goal;
                if (slack < 0 || count(x | z) < a+c || count(y | z) < b+c)
                    continue;
                ++full;
                Mask shared = (x & y) | (x & z) | (y & z);
                Mask u = x & ~shared, v = y & ~shared, w = z & ~shared;
                if (!within(u,v,cap(c)+2*slack) || !within(u,w,cap(b)+2*slack)
                        || !within(v,w,cap(a)+2*slack))
                    continue;
                if (!within(x,z,cap(b)+2*(n+k-a-c)) || !within(y,z,cap(a)+2*(m+k-b-c)))
                    continue;
                ++weighted;
                if (sufficientLoss(u,v,w,slack)) {
                    cerr << "unresolved sizes " << a << ' ' << b << ' ' << c << '\n';
                    for (Mask s : {x,y,z}) {
                        print(cerr,s);
                        cerr << '\n';
                    }
                    throw runtime_error("unresolved third set");
                }
            }
        }
    }
};
} // namespace residues
