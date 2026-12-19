// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace residues {
using namespace std;
using Mask = unsigned __int128;
using Graph = array<Mask, 91>;
using Ring = bitset<182>;
constexpr int Goal = 71;
constexpr Mask bit(int x) { return Mask(1) << x; }
constexpr Mask All = bit(91) - 2; // bits 1..90 only
inline int count(Mask m) {
    return popcount(uint64_t(m)) + popcount(uint64_t(m >> 64));
}
inline int low(Mask m) {
    return uint64_t(m) ? countr_zero(uint64_t(m)) : 64 + countr_zero(uint64_t(m >> 64));
}
inline int fold(int x) {
    x = abs(x) % 182;
    return min(x, 182-x);
}
inline int cap(int k) {
    // k counts sign pairs. 728 counts incidences in 182 translates.
    return k ? min(21, 364/k) : 21;
}
inline void check(bool ok, const string& why) {
    if (!ok)
        throw runtime_error(why);
}
inline Mask read(istream& row, int minimum = 21) {
    int n = 0, previous = 0;
    check(bool(row >> n) && minimum <= n && n <= 45, "bad sign count");
    Mask s = 0;
    while (n--) {
        int x;
        check(bool(row >> x) && previous < x && x <= 90, "bad sign list");
        s |= bit(x);
        previous = x;
    }
    return s;
}
inline void print(ostream& out, Mask s) {
    out << count(s);
    for (; s; s &= s-1)
        out << ' ' << low(s);
}
inline vector<int> unpack(Mask m) {
    vector<int> v;
    for (; m; m &= m-1) {
        v.push_back(low(m));
        v.push_back(182-low(m));
    }
    return v;
}
inline Mask scale(Mask x, int unit) {
    Mask y = 0;
    for (; x; x &= x-1)
        y |= bit(fold(low(x)*unit));
    return y;
}
inline const vector<int> Units = [] {
    vector<int> u;
    for (int k = 1; k <= 90; ++k)
        if (gcd(k,182) == 1)
            u.push_back(k);
    return u;
}();

struct Catalogue {
    array<vector<Mask>, 46> all;
    vector<Mask> first;
    explicit Catalogue(istream& in, int minimumFirst = 24, int minimum = 21) {
        check(minimum == 20 || minimum == 21, "unsupported sign threshold");
        set<Mask> canonical;
        int lines = 0;
        string line;
        while (getline(in, line)) {
            istringstream row(line);
            Mask x = read(row,minimum), key = x;
            check((row >> ws).eof(), "extra catalogue fields");
            for (int u : Units)
                key = min(key, scale(x,u));
            canonical.insert(key);
            ++lines;
        }
        check(in.eof() && lines == (minimum == 20 ? 1226832 : 353942), "incomplete catalogue");
        // The first set may be taken up to multiplication by a unit.
        // The two others must be considered in every relative position.
        for (Mask x : canonical) {
            int k = count(x);
            if (k >= minimumFirst)
                first.push_back(x);
            for (int u : Units)
                all[k].push_back(scale(x,u));
        }
        // Only the first class must contain an even sign in every run.
        // Each search separately decides if an all-odd second is possible.
        Mask odds = 0;
        for (int j = 1; j < 91; j += 2)
            odds |= bit(j);
        all[45].push_back(odds);
        cout << "first orbits " << first.size() << '\n';
        for (int k = minimum; k <= 45; ++k) {
            auto& v = all[k];
            sort(v.begin(), v.end());
            v.erase(unique(v.begin(), v.end()), v.end());
            if (!v.empty())
                cout << "sets " << k << ' ' << v.size() << '\n';
        }
        cout.flush();
    }
};
} // namespace residues
