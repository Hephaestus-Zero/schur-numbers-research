// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
#pragma once
#include "../residues/compatibility.hpp"
#include "../residues/sets.hpp"

namespace parity {
// Find maximal supersets of the third class in *all* 90 signs.
// The second lower bound is imposed only on the complement of U union V.
// In particular a sign of U or V may still belong to the third class.
template<class Visit>
struct Extensions : Compatibility {
    int minimum = 0, outside = 0;
    Mask externalE = 0, externalO = 0, pickedE = 0;
    long long subsets = 0, maximal = 0;
    bool restricted = false, found = false;
    Visit& visit;
    explicit Extensions(Visit& accept) : visit(accept) {}

    // Maximality on the odd side is checked by Bron-Kerbosch. Test all
    // unused even signs, including those passed by an earlier branch.
    bool noExtraEven(Mask odds) const {
        Mask missing = Evens ^ pickedE;
        for (Mask p = pickedE; p; p &= p-1)
            missing &= ~doubles[low(p)];
        auto ruleOut = [&](Mask signs, auto label) {
            for (Mask p = signs; p && missing; p &= p-1) {
                int x = label(low(p));
                for (Mask q = p; q; q &= q-1) {
                    int y = label(low(q));
                    missing &= ~(evenBit(fold(x+y)) | evenBit(fold(x-y)));
                }
            }
        };
        ruleOut(pickedE,even);
        ruleOut(odds,odd);
        return !missing;
    }
    void emit(Mask odds) {
        if (!restricted && !noExtraEven(odds))
            return;
        ++maximal;
        residues::Mask z = 0;
        for (Mask p = pickedE; p; p &= p-1)
            z |= residues::bit(even(low(p)));
        for (Mask p = odds; p; p &= p-1)
            z |= residues::bit(odd(low(p)));
        found = visit(z);
    }
    // Count remaining requirements separately. Restricting the clique
    // itself to external odd signs would lose valid supersets.
    void oddCliques(const OddGraph& g, Mask picked, Mask pool, Mask past, int need, int out) {
        if (found)
            return;
        if (!pool) {
            if (!past && need <= 0 && out <= 0)
                emit(picked);
            return;
        }
        if (!possible(pool & externalO,g,out) || !possible(pool,g,need))
            return;
        int pivot = low(pool), score = -1;
        for (Mask u = pool | past; u; u &= u-1) {
            int i = low(u), degree = popcount(pool & g.adj[i]);
            if (degree > score) {
                pivot = i;
                score = degree;
            }
        }
        for (Mask u = pool & ~g.adj[pivot]; u; u &= u-1) {
            int i = low(u);
            oddCliques(g,picked | bit(i),pool & g.adj[i],past & g.adj[i],
                       need-1,out-int((externalO & bit(i)) != 0));
            pool ^= bit(i);
            past |= bit(i);
        }
    }

    void extend(Mask chosen, Mask pool, const OddGraph& g) {
        if (found)
            return;
        ++subsets;
        int out = outside - popcount(chosen & externalE);
        int need = minimum - popcount(chosen);
        if (popcount(pool & externalE) + popcount(g.live & externalO) < out)
            return;
        bool enough = possible(g.live & externalO, g, out);
        if (enough && popcount(g.live) >= need) {
            pickedE = chosen;
            oddCliques(g,0,g.live,0,need,out);
        }
        while (pool) {
            // Adding an even sign only removes odd possibilities.
            if (!enough && !(pool & externalE))
                return;
            int i = low((pool & externalE) ? pool & externalE : pool);
            pool ^= bit(i);
            Mask next = pool & ~doubles[i];
            for (Mask v = chosen; v; v &= v-1) {
                int j = low(v);
                next &= ~(evenBit(fold(even(i)+even(j))) | evenBit(fold(even(i)-even(j))));
            }
            OddGraph child;
            child.live = g.live & allowed[i].live;
            for (int j = 0; j < 45; ++j)
                child.adj[j] = g.adj[j] & allowed[i].adj[j];
            extend(chosen | bit(i),next,child);
        }
    }

    // For the preliminary test enumerate supersets of the exterior
    // portion only. A passing case is always sent to the full search.
    // In that first test no maximality condition on evens is needed.
    bool run(residues::Mask allowed, int size, int required, bool externalOnly = false) {
        restricted = externalOnly;
        found = false;
        minimum = size;
        outside = required;
        externalE = externalO = 0;
        for (int j = 0; j < 45; ++j) {
            if (allowed & residues::bit(even(j)))
                externalE |= bit(j);
            if (allowed & residues::bit(odd(j)))
                externalO |= bit(j);
        }
        OddGraph graph;
        if (restricted)
            graph.live = externalO;
        extend(0,restricted ? externalE : Evens,graph);
        return found;
    }
};
} // namespace parity
