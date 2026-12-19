// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// Exact small controls for the fast rejection rules. No search counts
// are read. Run via python3 tests/test_residues.py.
#include "../residues/extension.hpp"
#include "../residues/triples.hpp"
#include <random>

namespace {
using namespace residues;
using Set = array<bool,182>;
mt19937 gen(371821);

Mask choose(int n, int length) {
    Mask r = 0;
    while (count(r) < length)
        r |= bit(n == 90 ? gen()%90+1 : (gen()%n+1)*7);
    return r;
}

Set direct(Mask m) {
    Set ans{};
    for (int i = 1; i <= 90; ++i)
        if (m & bit(i))
            ans[i] = ans[182-i] = true;
    return ans;
}

Profile literal(Mask x, Mask y) {
    auto a = direct(x), b = direct(y);
    Profile p{};
    for (int d = 0; d <= 91; ++d)
        for (int i = 0; i < 182; ++i)
            p[d] += a[i] && b[(i+d)%182];
    return p;
}

bool sumFree(Mask m) {
    auto a = direct(m);
    for (int i = 0; i < 182; ++i)
        if (a[i])
            for (int j = 0; j < 182; ++j)
                if (a[j] && a[(i+j)%182])
                    return false;
    return true;
}

void extensionTest() {
    Extension ext;
    for (int trial = 0; trial < 64; ++trial) {
        Mask x = choose(trial%2 ? 90 : 12,9);
        int best = 0;
        for (Mask v = x; v; v = (v-1) & x)
            if (count(v) > best && sumFree(v))
                best = count(v);
        for (int k = 0; k <= 10; ++k)
            check(ext.exists(x,k,ext.doubles) == (k <= best), "wrong extension decision");
    }
}

void pairsTest() {
    int accepts = 0, rejects = 0;
    for (int trial = 0; trial < 48; ++trial) {
        int n = trial%2 ? 90 : 12;
        Mask x = choose(n,6), y = choose(n,6);
        Pair p(x,y);
        auto f = literal(x,y);
        for (int d = 1; d <= 91; ++d)
            check(p.f[d] == f[d], "wrong signed multiplicity");
        for (int r = 0; r <= 12; ++r)
            check(within(x,y,r) == (*max_element(f.begin(),f.end()) <= r), "wrong quick peak");
        int best[7][7];
        for (auto& row : best)
            fill(begin(row),end(row),100);
        for (Mask u = x; u; u = (u-1) & x) {
            auto d = literal(u,u);
            Ring forcedDifferences = forced(x,count(u));
            for (int s = 1; s < 182; ++s)
                check(!forcedDifferences[s] || d[fold(s)] > 0, "unsupported forced difference");
            for (Mask v = y & ~u; v; v = (v-1) & y & ~u) {
                auto h = literal(u,v);
                int& b = best[count(u)][count(v)];
                b = min(b,*max_element(h.begin(),h.end()));
            }
        }
        for (int i = 2; i <= 6; ++i)
            for (int j = 2; j <= 6; ++j)
                for (int r = 1; r <= 7; ++r) {
                    p.nodes = 0;
                    bool answer = p.possible(x,y,0,0,6-i,6-j,r);
                    check(p.nodes <= 18000, "small control reached conservative cutoff");
                    check(answer == (best[i][j] <= r), "bad disjoint-subpair result");
                    if (answer) {
                        ++accepts;
                        for (int mode = 0; mode < 5; ++mode)
                            check(p.enough(i,j,r,mode,p.f[p.peak()]), "bad weighted pair rejection");
                    } else {
                        ++rejects;
                    }
                }
        p.nodes = 18000;
        check(p.possible(x,y,0,0,0,0,0), "the cutoff must retain a row");
    }
    check(accepts && rejects, "missing positive or negative pair controls");
    cout << accepts << " feasible and " << rejects << " impossible small pair cases\n";
}

// Rebuild the weights using 182-bit intersections for all shift pairs.
// For each shift compute the loss after erasing just one sign.
bool directLoss(Mask x, Mask y, Mask z, int slack) {
    array<Ring,182> X{}, Y{}, Z{};
    array<long long,91> gain{};
    auto a = direct(x), b = direct(y), c = direct(z);
    for (int s = 0; s < 182; ++s)
        for (int j = 0; j < 182; ++j) {
            X[s][j] = a[(j+s)%182];
            Y[s][j] = b[(j+s)%182];
            Z[s][j] = c[(j+s)%182];
        }
    long long demand = 0;
    for (int s = 0; s < 182; ++s)
        for (int t = 0; t < 182; ++t) {
            Ring hits = X[0] & Y[s] & Z[t];
            int f = int(hits.count());
            if (f <= 4)
                continue;
            int w = (f-4)*(f-4);
            demand += w*(f-4);
            for (int j = 0; j < 182; ++j)
                if (hits[j]) {
                    gain[fold(j)] += w;
                    gain[fold(j+s)] += w;
                    gain[fold(j+t)] += w;
                }
        }
    sort(gain.begin(),gain.end(),greater<>());
    return accumulate(gain.begin(),gain.begin()+slack,0LL) >= demand;
}

void otherTests() {
    bool yes = false, no = false;
    for (int i = 0; i < 18; ++i) {
        Mask x = choose(90,12+i%6);
        Mask y = choose(90,17) & ~x;
        Mask z = choose(90,26) & ~(x|y);
        int d = i%7;
        bool b = sufficientLoss(x,y,z,d);
        check(b == directLoss(x,y,z,d), "inconsistent triple weights");
        yes |= b;
        no |= !b;
    }
    check(yes && no, "missing triple weight controls");
    Ring full;
    full.set();
    full.reset(0);
    check(largeClique(full,21) && !largeClique(Ring{},4), "bad clique boundary");
    Ring subgroup;
    for (int i = 26; i < 182; i += 26)
        subgroup.set(i);
    Mask t = bit(26) | bit(52) | bit(78);
    check(cosets(t,subgroup,2,26) && !cosets(t,subgroup,1,26), "7-coset half bound");
    check(!cosets(t,Ring{},2,26), "missing internal differences");
}
} // namespace

int main() {
    extensionTest();
    pairsTest();
    otherTests();
    cout << "small residue controls passed\n";
}
