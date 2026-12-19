// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// Test the possibility of two colours with nine points each in cosets
// of a subgroup of order 13 or 14. Use only integer counts on cosets.
#include "four_colours.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;

namespace {
using Row = array<int,8>;
using Table = array<array<int,15>,15>;
void require(bool ok, const char* message) {
    if (!ok)
        throw runtime_error(message);
}

// Minimum size of a sumset of two nonempty subsets of Z/n.
// Translating the first set to contain 0 does not change the size.
// Calculate X+Y by adding one translated copy of X at a time.
Table minima(int n) {
    Table table{};
    for (auto& row : table)
        row.fill(n);
    unsigned limit = 1u << n;
    vector<unsigned> sums(limit);
    for (unsigned x = 1; x < limit; x += 2) {
        auto& row = table[popcount(x)];
        for (unsigned y = 1; y < limit; ++y) {
            int i = countr_zero(y);
            unsigned translate = ((x << i) & (limit-1)) | (x >> (n-i));
            sums[y] = sums[y & (y-1)] | translate;
            int& entry = row[popcount(y)];
            entry = min(entry,popcount(sums[y]));
        }
    }
    return table;
}

struct Search {
    int n, m, last, peak, extra;
    Table sum;
    array<vector<array<int,3>>,8> ending;
    vector<Row> rows;
    long long pairs = 0;
    int upper = 0, periodic = 0;

    int fold(int x) const {
        x %= m;
        return min(x,m-x);
    }

    explicit Search(int order, int threshold = 9)
        : n(order), m(182/n), last(m/2), peak(threshold),
          extra(peak == 9 ? 7 : 6), sum(minima(n)) {
        require(peak == 9 || (peak == 8 && n == 14), "unsupported case");
        // The signed indices i,j,k of a quotient relation satisfy
        // ±i ±j ±k = 0. The colours are symmetric, so any order works.
        set<array<int,3>> seen;
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j) {
                array<int,3> r{fold(i),fold(j),fold(i+j)};
                sort(r.begin(),r.end());
                if (r[0] && seen.insert(r).second)
                    ending[r[2]].push_back(r);
            }
    }

    bool coversEvens(const Row& p) const {
        // Modulo 14 the even differences split into even cosets.
        // A full coset of differences is forced by a pair of large slices.
        if (m != 14)
            return false;
        for (int s = 0; s < m; s += 2) {
            bool full = false;
            for (int i = 0; i < m; ++i)
                if (p[fold(i)]+p[fold(i+s)] > n)
                    full = true;
            if (!full)
                return false;
        }
        return true;
    }

    void extend(int i, Row p) {
        if (i > last) {
            if (*max_element(p.begin(),p.end()) >= peak && !coversEvens(p))
                rows.push_back(p);
            return;
        }
        // The zero slice is empty since nine points force all of H
        // into the difference set. A self-opposite slice has even size.
        for (int k = 0; k <= n; k += (i*2 == m ? 2 : 1)) {
            p.at(i) = k;
            bool ok = true;
            for (auto [a,b,c] : ending.at(i))
                if (p[a] && p[b] && p[c] && sum[p[a]][p[b]]+p[c] > n) {
                    ok = false;
                    break;
                }
            if (ok)
                extend(i+1,p);
        }
    }

    int weight(const Row& p) const {
        int count = 0;
        for (int i = 0; i < m; ++i)
            count += p[fold(i)];
        return count;
    }

    void checkPair(const Row& a, const Row& b) {
        // The other two colours have at most seven points combined
        // in each slice, and an even total in a self-opposite slice.
        int bound = peak == 9 ? 6 : 4;
        for (int i = 1; i <= last; ++i) {
            int s = a[i]+b[i];
            if (s > n)
                return;
            if (2*i == m)
                bound += min(n-1,s+6); // 91 is omitted
            else
                bound += 2*min(n,s+extra);
        }
        upper = max(upper,bound);
        if (bound < 164)
            return;
        require(peak == 8 && n == 14 && bound == 164,"possible dense pair of profiles");
        // There is no slack. Find one slice where A and B are both
        // periodic four-sets, leaving a periodic six-set to C and D.
        auto forced = [&](const Row& p, int i) {
            if (p[i] != 4)
                return false;
            for (int j = 0; j < m; ++j)
                if (p[fold(j)] == 4 && p[fold(i+j)] >= 8)
                    return true;
            return false;
        };
        for (int i = 1; i <= last; ++i)
            if (forced(a,i) && forced(b,i)) {
                ++periodic;
                return;
            }
        throw runtime_error("missing periodic slice");
    }

    void run() {
        extend(1,{});
        vector<int> total;
        for (const auto& p : rows)
            total.push_back(weight(p));
        // Swapping the first two colours changes nothing. Equal
        // profiles would have a slice with at least 18 points.
        for (size_t i = 0; i < rows.size(); ++i)
            for (size_t j = 0; j < i; ++j) {
                if (total[i]+total[j]+extra*m < 164)
                    continue;
                ++pairs;
                checkPair(rows[i],rows[j]);
            }
        cout << "order " << n << " profiles " << rows.size() << " pairs " << pairs
             << " upper " << upper << " periodic exclusions " << periodic << '\n';
        if (peak == 8) {
            require(rows.size() == 15957 && upper == 164 && periodic == 30,
                    "unexpected eight-point case");
            return;
        }
        require(rows.size() == (n==13 ? 23304u : 9714u),"profile count changed");
        require(pairs == (n==13 ? 130463261 : 17494305),"pair count changed");
        require(upper == 162,"unexpected maximum");
    }
};
} // namespace

int main() try {
    for (int order : {13,14})
        Search(order).run();
    steps::Bounds{}.check();
    steps::checkPeriod();
    Search(14,8).run();
    return 0;
} catch (const exception& e) {
    cerr << e.what() << '\n';
    return 1;
}
