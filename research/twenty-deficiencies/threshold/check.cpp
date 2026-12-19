// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// Replay the balanced case of Residues.Threshold.Balanced at 69 or 70 signs.
#include "../residues/extension.hpp"
#include "complete.hpp"
#include "outside.hpp"

namespace residues {
struct Replay {
    Target goal;
    const Catalogue& data;
    Extension ext;
    Completion finish;
    long long first = 0, pairs = 0, room = 0, peaks = 0, adds = 0, sizes = 0;
    long long partial = 0, cliques = 0, coset14 = 0, coset26 = 0;
    long long listed = 0, unions = 0, small = 0, expanded = 0;

    Replay(Target g, const Catalogue& sets) : goal(g), data(sets), finish(g) {}

    void third(Mask x, Mask y, int a, int b, int c) {
        if (c >= 20) {
            ++listed;
            // Only the first class was normalized. The third ranges over
            // all positions, including the complete set of odd signs.
            for (int k = c; k <= 45; ++k)
                for (Mask z : data.all[k]) {
                    if (count(x | y | z) < goal.signs || count(x | z) < a+c ||
                        count(y | z) < b+c)
                        continue;
                    ++unions;
                    finish.test(x,y,z,a,b,c);
                }
            return;
        }

        ++small;
        Mask outside = All & ~(x | y);
        int need = goal.signs - count(x | y);
        check(0 <= need && need <= c, "bad exterior size");
        Mask u = x & ~y, v = y & ~x;
        auto optimistic = [&](Mask w) {
            // W contains the exterior part of C only. At most c-need
            // unique signs in U,V can be lost. This includes BOTH unused
            // signs and those assigned to C inside the union. In addition
            // at most |W|-need signs are lost from W.
            int inner = c-need, outer = count(w)-need;
            check(outer >= 0, "short exterior extension");
            int drops = inner+outer;
            if (!within(u,v,goal.peak(c)+2*inner) ||
                !within(u,w,goal.peak(b)+2*drops) ||
                !within(v,w,goal.peak(a)+2*drops) ||
                !within(x,w,goal.peak(b)+2*(count(x)-a+outer)) ||
                !within(y,w,goal.peak(a)+2*(count(y)-b+outer)))
                return false;
            return sufficientLoss(u,v,w,drops);
        };
        parity::Extensions precheck(optimistic);
        if (!precheck.run(outside,need,need,true))
            return;
        ++expanded;
        auto full = [&](Mask z) {
            finish.test(x,y,z,a,b,c);
            return false;
        };
        parity::Extensions search(full);
        search.run(outside,c,need);
    }

    void examine(Mask x, Mask y, int s) {
        ++room;
        Pair p(x,y);
        int n = p.n, m = p.m;
        if (p.f[p.peak()] > 61 + 2*(n+m-goal.signs))
            return;
        ++peaks;
        Mask outside = All & ~(x | y);
        if (!ext.exists(outside,goal.signs-s,ext.doubles))
            return;
        ++adds;
        for (int a = goal.first(); a <= n; ++a)
            for (int b = 21; b <= min(a,m); ++b) {
                int c = goal.signs-a-b;
                if (c < 0 || c > b || a+b > s)
                    continue;
                ++sizes;
                // Off the involution the product bound is strict.
                // Offset the exceptional entry before the uniform tests.
                // Deletion updates are linear, so the offset persists.
                int r = c ? min(21,359/c) : 21;
                int half = c ? min(21,360/c) : 21;
                Pair q = p;
                q.f[91] += r-half;
                int high = q.f[q.peak()];
                if (high > r+2*(n-a+m-b))
                    continue;
                bool ok = true;
                if (high > r)
                    for (int mode = 0; mode < 5 && ok; ++mode)
                        ok = q.enough(a,b,r,mode,high);
                if (!ok || !q.possible(x,y,0,0,n-a,m-b,r))
                    continue;
                ++partial;
                Ring d = forced(x,a) & forced(y,b);
                // The 720 and 719 bounds do not apply to this clique.
                if (largeClique(d,cap(c)))
                    ++cliques;
                else if (cosets(outside,d,goal.signs-s,14))
                    ++coset14;
                else if (cosets(outside,d,goal.signs-s,26))
                    ++coset26;
                else
                    third(x,y,a,b,c);
            }
    }

    void run(int shard, int parts) {
        const int k = goal.signs, atLeast = (2*k+2)/3;
        for (int c = 0; c <= k/3; ++c)
            check(cap(c)+2*c <= 61, "bad initial peak bound");
        for (int i = shard; i < int(data.first.size()); i += parts) {
            ++first;
            if (first % 50 == 0)
                cerr << "Part " << shard << " reached first orbit " << i
                     << " of " << data.first.size() << ", " << listed+small
                     << " third-class checks so far\n";
            Mask x = data.first[i];
            int n = count(x);
            for (int m = 21; m <= 45; ++m) {
                if (n + min(n,m) < atLeast || n + 2*min(n,m) < k)
                    continue;
                for (Mask y : data.all[m]) {
                    ++pairs;
                    int s = count(x | y);
                    if (s >= atLeast && s+m >= k)
                        examine(x,y,s);
                }
            }
        }
        check(partial == cliques+coset14+coset26+listed+small, "unaccounted size row");
        cout << "shard " << shard << " of " << parts << " target " << k
             << "\nfirst " << first << "\npairs " << pairs << "\nroom " << room
             << "\npeaks " << peaks << "\nextensions " << adds << "\nsizes " << sizes
             << "\npartial " << partial << "\ncliques " << cliques
             << "\nmod14 " << coset14 << "\nmod26 " << coset26 << "\nlisted " << listed
             << "\nunions " << unions << "\nsmall " << small << "\nexpanded " << expanded
             << "\ntriple-nodes " << finish.nodes << "\nweights " << finish.weights
             << "\nambiguous " << finish.alternatives << "\nbranches " << finish.splits
             << "\ndepth " << finish.depth << "\nunresolved 0\n";
    }
};
} // namespace residues

int main(int argc, char** argv) try {
    using namespace residues;
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc != 4) {
        cerr << "usage: check SIGNS SHARD PARTS < catalogue\n";
        return 1;
    }
    Target goal(stoi(argv[1]));
    int shard = stoi(argv[2]), parts = stoi(argv[3]);
    check(0 < parts && parts <= 1024 && 0 <= shard && shard < parts, "bad shard");
    Catalogue sets(cin,goal.first(),20);
    Replay(goal,sets).run(shard,parts);
    return cout.flush() ? 0 : 1;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
