// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// Small exact controls for the new shift test and the two extension modes.
#include "../threshold/complete.hpp"
#include "../threshold/outside.hpp"
#include <random>

namespace {
using namespace residues;
mt19937 gen(182719);

Mask sample(int n) {
    Mask s = 0;
    while (count(s) < n)
        s |= bit(1+gen()%90);
    return s;
}

bool freeSet(Mask s) {
    auto points = unpack(s);
    for (int x : points)
        for (int y : points)
            if (s & bit(fold(x+y)))
                return false;
    return true;
}

void testOffsets() {
    int yes = 0, no = 0;
    for (int trial = 0; trial < 40; ++trial) {
        // Include many hits at the involution 91.
        Mask x = sample(6), y = 0;
        for (Mask u = x; u; u &= u-1)
            if (gen()%3)
                y |= bit(91-low(u));
        while (count(y) < 6)
            y |= sample(1);
        int best[7][7];
        for (auto& r : best)
            fill(begin(r),end(r),100);
        for (Mask u = x; u; u = (u-1) & x)
            for (Mask v = y & ~u; v; v = (v-1) & (y & ~u)) {
                int freq[182]{};
                auto a = unpack(u), b = unpack(v);
                for (int i : a)
                    for (int j : b)
                        ++freq[(182+i-j)%182];
                --freq[91]; // one extra hit permitted only at this shift
                int& entry = best[count(u)][count(v)];
                entry = min(entry,*max_element(begin(freq),end(freq)));
            }
        for (int a = 2; a <= 6; ++a)
            for (int b = 2; b <= 6; ++b)
                for (int cap = 1; cap <= 6; ++cap) {
                    Pair p(x,y);
                    --p.f[91];
                    int peak = p.f[p.peak()];
                    bool ok = peak <= cap+2*(12-a-b);
                    for (int mode = 0; ok && peak > cap && mode < 5; ++mode)
                        ok = p.enough(a,b,cap,mode,peak);
                    ok = ok && p.possible(x,y,0,0,6-a,6-b,cap);
                    check(p.nodes <= 18000, "small offset test hit cutoff");
                    check(ok == (best[a][b] <= cap), "offset cap mismatch");
                    ok ? ++yes : ++no;
                }
    }
    check(yes && no,"missing positive or negative offset tests");
    cout << "offset decisions " << yes << " feasible " << no << " impossible\n";
}

void testExterior() {
    // The preliminary test ranges over every feasible even part and
    // the maximal compatible odd parts in the exterior domain.
    for (int trial = 0; trial < 100; ++trial) {
        Mask domain = sample(10);
        int need = 1+gen()%10;
        set<Mask> wanted, seen;
        for (Mask u = domain; u; u = (u-1) & domain) {
            if (count(u) < need || !freeSet(u))
                continue;
            bool maximal = true;
            for (int i = 1; i <= 90; i += 2)
                if ((domain & ~u & bit(i)) && freeSet(u | bit(i)))
                    maximal = false;
            if (maximal)
                wanted.insert(u);
        }
        auto record = [&](Mask z) {
            check(seen.insert(z).second, "repeated exterior subset");
            return false;
        };
        parity::Extensions search(record);
        check(!search.run(domain,need,need,true), "unexpected early exit");
        check(seen == wanted, "exterior set list mismatch");
        auto stop = [](Mask) { return true; };
        parity::Extensions early(stop);
        check(early.run(domain,need,need,true) == !wanted.empty(), "lost feasible extension");
    }
    cout << "100 exterior searches matched direct subset enumeration\n";
}

void testInterior() {
    // The external signs are all mandatory. Complete them in *all*
    // signs by direct recursion, independently of the parity search.
    for (int trial = 0; trial < 24; ++trial) {
        vector<int> order(90);
        iota(order.begin(),order.end(),1);
        shuffle(order.begin(),order.end(),gen);
        Mask base = 0;
        for (int i : order)
            if (freeSet(base | bit(i)))
                base |= bit(i);
        Mask outer = base & (base-1);
        check(count(outer) >= 3, "short maximal control");
        set<Mask> wanted, seen;
        auto direct = [&](auto&& rec, Mask s, int start) -> void {
            bool maximal = true;
            for (int i = 1; i <= 90; ++i)
                if (!(s & bit(i)) && freeSet(s | bit(i))) {
                    maximal = false;
                    if (i >= start)
                        rec(rec,s | bit(i),i+1);
                }
            if (maximal && count(s) >= count(base))
                wanted.insert(s);
        };
        direct(direct,outer,1);
        auto record = [&](Mask z) {
            check(seen.insert(z).second, "repeated full extension");
            return false;
        };
        parity::Extensions search(record);
        search.run(outer,count(base),count(outer));
        check(wanted.count(base) && wanted == seen, "discarded a possible interior sign");
    }
    cout << "24 full searches recovered every maximal extension, including interior signs\n";
}
// The shared-sign search alone stopped on these two triples. Check
// the final disjoint assignments as well, with separate size budgets.
void testLeaves() {
    istringstream cases(R"(
27 21 21
28 30 32 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 57 59 61 63
30 1 6 8 10 15 17 19 22 24 26 31 33 35 40 42 49 51 56 58 60 65 67 69 72 74 76 81 83 85 90
30 1 3 5 7 9 11 13 15 17 19 21 23 25 27 29 62 64 66 68 70 72 74 76 78 80 82 84 86 88 90
28 24 17
30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60
28 14 15 16 17 18 19 20 21 22 23 24 25 26 27 64 65 66 67 68 69 70 71 72 73 74 75 76 77
30 3 4 5 11 12 13 20 21 28 29 30 36 37 38 45 46 53 54 55 61 62 63 70 71 78 79 80 86 87 88
)");
    int a,b,c,runs = 0;
    while (cases >> a >> b >> c) {
        auto parse = [&] {
            string line;
            check(bool(getline(cases >> ws,line)), "missing control mask");
            istringstream row(line);
            return read(row);
        };
        Mask x = parse(), y = parse(), z = parse();
        check(a+b+c == 69 && freeSet(x) && freeSet(y) && freeSet(z), "bad control masks");
        Completion finish(Target{69});
        check(!finish.possible(x,y,z,a,b,c) && finish.splits, "unresolved shared signs");
        ++runs;
    }
    check(runs == 2, "missing control triples");
    cout << "Both shared-sign regression cases were excluded\n";
}
} // namespace

int main() {
    testOffsets();
    testExterior();
    testInterior();
    testLeaves();
}
