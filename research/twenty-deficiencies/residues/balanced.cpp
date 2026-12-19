// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// Exclude disjoint sets with a >= b >= c, a+b+c=71 and b>=23.
// Counts a,b,c in this executable are sign counts. A translate uses
// the full cyclic group of order 182, never the unsigned labels alone.
#include "extension.hpp"
#include "triples.hpp"

namespace residues {
struct Replay {
    const Catalogue& data;
    Extension ext;
    Third third;
    long long pairs = 0, room = 0, large = 0, adds = 0, rows = 0, weighted = 0;
    long long partial = 0, cliques = 0, coset14 = 0, coset26 = 0;
    explicit Replay(const Catalogue& source) : data(source) {}

    void examine(Mask x, Mask y, int s) {
        ++room;
        Pair p(x,y);
        int n = p.n, m = p.m, high = p.f[p.peak()];
        // For every c, cap(c)+2*c <= 61 on 0..23. Verify this
        // small shortcut below rather than assuming it.
        if (high > 61 + 2*(n+m-Goal))
            return;
        ++large;
        Mask outside = All ^ (x | y);
        if (!ext.exists(outside,Goal-s,ext.doubles))
            return;
        ++adds;
        for (int a = 24; a <= n; ++a) {
            for (int b = 23; b <= min(a,m); ++b) {
                int c = Goal-a-b;
                if (c < 0 || c > b || a+b > s)
                    continue;
                ++rows;
                int r = cap(c);
                if (high > r + 2*(n-a+m-b))
                    continue;
                bool ok = true;
                if (high > r)
                    for (int mode = 0; mode < 5 && ok; ++mode)
                        ok = p.enough(a,b,r,mode,high);
                if (!ok)
                    continue;
                ++weighted;
                p.nodes = 0;
                if (!p.possible(x,y,0,0,n-a,m-b,r))
                    continue;
                ++partial;
                Ring d = forced(x,a) & forced(y,b);
                if (largeClique(d,r)) {
                    ++cliques;
                } else if (cosets(outside,d,Goal-s,14)) {
                    ++coset14;
                } else if (cosets(outside,d,Goal-s,26)) {
                    ++coset26;
                } else {
                    if (c < 21) {
                        cerr << "unresolved sizes " << a << ' ' << b << ' ' << c << '\n';
                        print(cerr,x);
                        cerr << '\n';
                        print(cerr,y);
                        cerr << '\n';
                    }
                    third.run(data,x,y,a,b,c);
                }
            }
        }
    }
    void run() {
        for (int c = 0; c <= Goal/3; ++c)
            check(cap(c)+2*c <= 61, "bad peak shortcut");
        for (Mask x : data.first) {
            int n = count(x);
            for (int m = 23; m <= 45; ++m) {
                // The only 45-sign row in the list is the all-odd one.
                if (m == 45) {
                    check(data.all[m].size() == 1, "unexpected large mixed-parity row");
                    continue;
                }
                if (n+min(n,m) < 48)
                    continue;
                for (Mask y : data.all[m]) {
                    ++pairs;
                    int s = count(x | y);
                    // a+b >= ceil(2*71/3), and c <= b <= m.
                    if (s >= 48 && s+m >= Goal)
                        examine(x,y,s);
                }
            }
        }
        check(partial == cliques + coset14 + coset26 + third.inspected,
              "lost rows before checking third sets");
        cout << "pairs " << pairs << "\nroom " << room << "\npeak " << large
             << "\nextension " << adds << "\nsizes " << rows << "\nweighted " << weighted
             << "\npartial " << partial << "\ncliques " << cliques
             << "\nmod14 " << coset14 << "\nmod26 " << coset26
             << "\nthird " << third.inspected << "\nunions " << third.full
             << "\ntriple weights " << third.weighted << "\nunresolved 0\n";
    }
};
} // namespace residues

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    residues::Catalogue input(std::cin);
    residues::Replay(input).run();
    return std::cout.flush() ? 0 : 1;
}
