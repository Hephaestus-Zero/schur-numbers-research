// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <stdexcept>

// The progression 13,26,...,546 in the case w(364) = w(546).
// If two good colours have all of H in their differences they are
// absent here. The four remaining colours use 0,1,1 at 14,28,42.
namespace steps {
using Bits = unsigned long long;
constexpr Bits bit(int i) { return Bits{1} << i; }
constexpr int sign(int d) {
    int r = std::abs(d)%14;
    return std::min(r,14-r);
}
struct Bounds {
    std::array<std::array<Bits,43>,43> banned{};
    std::array<int,256> alpha{};
    long long words = 0;
    int bestPair = 0, bestZero = 0;

    Bounds() {
        for (int x = 1; x <= 42; ++x)
            for (int y = 1; y <= 42; ++y)
                banned[x][y] = bit(std::abs(x-y)) | (x+y <= 42 ? bit(x+y) : 0);
        // The difference test is translation invariant. Fix 0 in a
        // largest possible slice of each of the other two colours.
        for (unsigned set = 1; set < (1u<<14); set += 2) {
            int diffs = 0;
            for (int i = 0; i < 14; ++i)
                if (set >> i & 1)
                    for (int j = i+1; j < 14; ++j)
                        if (set >> j & 1)
                            diffs |= 1 << sign(j-i);
            for (int active = 0; active < 256; active += 2)
                if (!(active & diffs))
                    alpha[active] = std::max(alpha[active],std::popcount(set));
        }
    }

    void record(const std::array<Bits,4>& used) {
        ++words;
        int pair = 0, zero = 0;
        for (int c : {2,3}) {
            Bits mask = used[c];
            int active = 0;
            for (Bits s = mask; s; s &= s-1)
                active |= 1 << sign(std::countr_zero(s));
            pair += alpha[active];
            for (int i = 1; i <= 6; ++i) {
                int matched = 0;
                for (int d = i; d <= 42; d += 14)
                    matched += (mask & bit(d)) && (mask & bit(42-d));
                if (matched >= 2)
                    zero += 2;
            }
        }
        bestPair = std::max(bestPair,pair);
        bestZero = std::max(bestZero,zero);
    }

    struct State {
        Bits empty = bit(43)-2;
        std::array<Bits,4> used{}, excluded{};

        void put(const Bounds& b, int x, int c) {
            empty &= ~bit(x);
            // Equal summands can involve x as either summand or sum.
            if (2*x <= 42)
                excluded[c] |= bit(2*x);
            if (x%2 == 0)
                excluded[c] |= bit(x/2);
            for (Bits s = used[c]; s; s &= s-1)
                excluded[c] |= b.banned[x][std::countr_zero(s)];
            used[c] |= bit(x);
        }

        void search(Bounds& b) const {
            if (!empty) {
                b.record(used);
                return;
            }
            // Choose a site with the fewest available colours.
            Bits a = excluded[0], c = excluded[1], d = excluded[2], e = excluded[3];
            if (empty & a & c & d & e)
                return;
            Bits one = empty & ((a & c & (d | e)) | (d & e & (a | c)));
            Bits two = empty & ((a & c) | (d & e) | ((a | c) & (d | e)));
            Bits three = empty & (a | c | d | e);
            int x = std::countr_zero(one ? one : two ? two : three ? three : empty);
            for (int i = 0; i < 4; ++i)
                if (!(excluded[i] & bit(x))) {
                    State next = *this;
                    next.put(b,x,i);
                    next.search(b);
                }
        }
    };

    void check() {
        State root;
        root.put(*this,14,0);
        root.put(*this,28,1);
        root.put(*this,42,1);
        root.search(*this);
        std::cout << words << " four-colour words, joint cap " << bestPair
                  << ", origin cap " << bestZero << '\n';
        if (words != 24310 || bestPair != 6 || bestZero != 4)
            throw std::runtime_error("unexpected progression bounds");
    }
};

// A pair of four-point slices leaving room for an eight-point slice
// must be invariant under the unique nonzero step of order two.
inline void checkPeriod() {
    auto move = [](unsigned x, int i) {
        return ((x<<i) & ((1u<<14)-1)) | (x>>(14-i));
    };
    int tight = 0;
    for (unsigned x = 1; x < 1u<<14; x += 2) {
        if (std::popcount(x) != 4)
            continue;
        for (unsigned y = 1; y < 1u<<14; y += 2) {
            if (std::popcount(y) != 4)
                continue;
            unsigned sum = 0;
            for (unsigned t = y; t; t &= t-1)
                sum |= move(x,std::countr_zero(t));
            if (std::popcount(sum) > 6)
                continue;
            if (move(x,7) != x || move(y,7) != y)
                throw std::runtime_error("unexpected aperiodic small sumset");
            ++tight;
        }
    }
    if (tight == 0)
        throw std::runtime_error("missing periodic examples");
    std::cout << tight << " normalized small sumsets, all periodic\n";
}
} // namespace steps
