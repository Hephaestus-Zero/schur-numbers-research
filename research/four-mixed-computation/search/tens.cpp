// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// A K10 using red and one triangle-free colour must have red minimum
// degree five. If a red edge belongs to no red triangle, at least four
// of the red neighbours of one endpoint are blue to the other. They are
// pairwise red, giving a red K5. Thus every red edge has a core step.
#include <algorithm>
#include <array>
#include <bit>
#include <stdexcept>
#include <cstdint>
#include <iostream>

#include <string>
#include <vector>

namespace ten {
constexpr int M = 546;
using namespace std;
using Mask = uint32_t;
void require(bool b) {
    if (!b)
        throw runtime_error("ten-point invariant");
}
int fold(int x) {
    int a = abs(x);
    return min(a, M - a);
}
int add(int a, int b) {
    int x = a + b;
    return x >= M ? x - M : x;
}
int first(Mask v) { return countr_zero(v); }
Mask one(int i) { return 1u << i; }
struct Blue {
    int data[80], n = 0;
    bool seen[274]{};
    void insert(int x) {
        require(1 <= x && x <= 273 && n < 80);
        if (!seen[x]) {
            data[n++] = x;
            seen[x] = true;
        }
    }
    void truncate(int m) {
        while (n > m)
            seen[data[--n]] = false;
    }
    bool ok(int start = 0) const {
        // Check every signed sum using at least one new label.
        for (int i = start; i < n; i++)
            for (int j = 0; j < n; j++) {
                int x = data[i], y = data[j];
                if (seen[fold(x + y)] || seen[abs(x - y)])
                    return false;
            }
        return true;
    }
    vector<int> list() const {
        vector<int> v(data, data + n);
        sort(v.begin(), v.end());
        return v;
    }
};
struct Test {
    int v[32], op[32], m = 0;
    bool F[M]{};
    Mask adj[32]{};
    Mask towards[M]{};
    int vertex[12], options[M], size = 0, need = 0, number = 0, hits[M]{};
    vector<vector<int>> certificates;
    bool eleven = false, four = false;
    Blue blue;

    // A red clique of size r+1 translates to 0 and an r-clique in this link.
    bool clique(Mask p, int r) const {
        if (!r)
            return true;
        while (popcount(p) >= r) {
            int i = first(p);
            p &= p - 1;
            if (clique(p & adj[i], r - 1))
                return true;
        }
        return false;
    }
    // Take either one vertex or all its neighbours.
    bool cover(Mask p, int budget) const {
        if (budget < 0)
            return false;
        int i = 0, n = 0;
        for (Mask w = p; w; w &= w - 1) {
            int j = first(w), deg = popcount(p & adj[j]);
            if (deg > n) {
                n = deg;
                i = j;
            }
        }
        return n == 0 || cover(p & ~one(i), budget - 1) || cover(p & ~adj[i], budget - n);
    }
    bool sevenCover() const {
        Mask other = 0;
        for (int i = 0; i < m; ++i) {
            int d = fold(v[i]);
            if (d != 7 && d != 28 && d != 49 && d != 182)
                other |= one(i);
        }
        return cover(other, 0);
    }
    bool complete(Mask p) const {
        // These vertices share a red neighbour, so at most three are pairwise red.
        if (popcount(p) > 3)
            return false;
        for (; p; p &= p - 1)
            if ((p & (p - 1)) & ~adj[first(p)])
                return false;
        return true;
    }
    // For the current 10-set, test every possible additional vertex.
    bool extend() {
        // A new point in an eleven-set has at least six red neighbours.
        int cand[M], k = 0;
        for (int i = 0; i < 10; i++)
            for (int j = 0; j < m; j++) {
                int y = add(vertex[i], v[j]);
                if (++hits[y] == 6)
                    cand[k++] = y;
            }
        for (int i = 0; i < 10; i++)
            for (int j = 0; j < m; j++)
                --hits[add(vertex[i], v[j])];
        for (int i = 0; i < k; i++) {
            int y = cand[i], prev = blue.n;
            if (find(vertex, vertex + 10, y) != vertex + 10)
                continue;
            for (int j = 0; j < 10; j++) {
                int d = fold(y - vertex[j]);
                if (!F[d])
                    blue.insert(d);
            }
            bool ok = blue.ok(prev);
            blue.truncate(prev);
            if (ok)
                return true;
        }
        return false;
    }
    // The remaining vertices are blue neighbours of 0, so all
    // of their mutual edges are red.
    void tails(int start, int left) {
        if (left == 0) {
            eleven = eleven || extend();
            // If a smaller necessary set was saved, the new set cannot
            // participate in more disjoint pairs. Test extensions before
            // discarding a superset, since the actual vertices may differ.
            auto B = blue.list();
            require(!B.empty());
            for (const auto& a : certificates)
                if (includes(B.begin(), B.end(), a.begin(), a.end()))
                    return;
            certificates.push_back(B);
            return;
        }
        for (int j = start; j <= number - left; j++) {
            int y = options[j];
            bool ok = true;
            for (int i = size + 1; i < 10 - left; i++)
                if (!F[abs(y - vertex[i])])
                    ok = false;
            if (!ok)
                continue;
            int prev = blue.n;
            for (int i = 0; i <= size; i++) {
                int d = fold(y - vertex[i]);
                if (!F[d])
                    blue.insert(d);
            }
            if (blue.ok(prev)) {
                vertex[10 - left] = y;
                tails(j + 1, left - 1);
            }
            blue.truncate(prev);
        }
    }
    void check(Mask S) {
        Mask neg = 0;
        for (Mask w = S; w; w &= w - 1)
            neg |= one(op[first(w)]);
        // Reflection preserves every unsigned difference.
        if (neg < S)
            return;
        size = popcount(S);
        need = 9 - size;
        blue.truncate(0);
        Mask required = 0;
        int idx = 1;
        vertex[0] = 0;
        for (Mask w = S; w; w &= w - 1) {
            int i = first(w);
            vertex[idx++] = v[i];
            int upper = 1 + popcount(adj[i] & S) + need;
            if (upper < 5)
                return;
            if (upper == 5)
                required |= one(i);
            for (Mask u = (w & (w - 1)) & ~adj[i]; u; u &= u - 1)
                blue.insert(fold(v[i] - v[first(u)]));
        }
        if (!blue.ok())
            return;
        // Every remaining point has at most need-1 red neighbours outside S,
        // hence at least 6-need red neighbours in S. These steps are in F.
        int touched[M], k = 0;
        for (Mask w = S; w; w &= w - 1) {
            int i = first(w);
            for (int j = 0; j < m; j++) {
                int y = add(v[i], v[j]);
                if (!y || F[y])
                    continue;
                if (!towards[y])
                    touched[k++] = y;
                towards[y] |= one(i);
            }
        }
        number = 0;
        for (int j = 0; j < k; j++) {
            int y = touched[j];
            Mask near = towards[y];
            towards[y] = 0;
            if ((required & ~near) || popcount(near) < 6 - need || !complete(S & ~near))
                continue;
            options[number++] = y;
        }
        if (number >= need)
            tails(0, need);
    }
    // Choose red neighbours of 0. When i and j have a blue edge
    // the next vertex must be red to at least one of them.
    void grow(Mask chosen, Mask remaining, int n) {
        if (n >= 5)
            check(chosen);
        if (n == 9)
            return;
        while (remaining && n + popcount(remaining) >= 5) {
            int i = first(remaining);
            remaining &= remaining - 1;
            Mask next = remaining;
            for (Mask w = chosen & ~adj[i]; w; w &= w - 1)
                next &= adj[i] | adj[first(w)];
            grow(chosen | one(i), next, n + 1);
        }
    }
    explicit Test(const vector<int>& red) {
        for (int x : red) {
            require(x > 0 && x <= 273 && !F[x] && m + 2 <= 32);
            F[x] = F[M - x] = true;
            v[m] = x;
            op[m] = m + (x != 273);
            m++;
            if (x != 273) {
                v[m] = M - x;
                op[m] = m - 1;
                m++;
            }
        }

        require(m < 32);
        for (int i = 0; i < m; i++)
            for (int j = 0; j < m; j++)
                if (F[abs(v[i] - v[j])])
                    adj[i] |= one(j);
        const Mask all = one(m) - 1;
        require(!clique(all, 4));
        require(cover(all, 8));
        four = clique(all, 3);
        grow(0, all, 0);
    }
    // Two different clean partners would need disjoint blue sets.
    bool separate() const {
        for (auto& p : certificates)
            for (auto& q : certificates) {
                bool free = true;
                for (int d : p)
                    if (binary_search(q.begin(), q.end(), d)) {
                        free = false;
                        break;
                    }
                if (free)
                    return true;
            }
        return false;
    }
};
} // namespace ten

int main() {
    using namespace std;
    using namespace ten;
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n, records = 0, four = 0, tens = 0, twice = 0;
    while (cin >> n) {
        require(0 <= n && n <= 13);
        vector<int> R(n);
        for (auto& x : R)
            require(bool(cin >> x));
        require(is_sorted(R.begin(), R.end()));
        Test test(R);
        ++records;
        four += test.four;
        require(!test.eleven);
        if (test.certificates.empty())
            continue;
        ++tens;
        if (!test.separate())
            continue;

        // The second row of Lazy.Setup.impossible applies. Each set is
        // nonempty, so at most two different clean partners can use it.
        require(test.certificates.size() == 2 && test.sevenCover());
        ++twice;
        cout << records - 1;
        for (int x : R)
            cout << ' ' << x;
        for (const auto& B : test.certificates) {
            cout << " |";
            for (int x : B)
                cout << ' ' << x;
        }
        cout << '\n';
    }
    require(cin.eof() && records > 0 && bool(cout.flush()));
    cerr << "checked " << records << " covers, " << four << " with a red K4, " << tens
         << " allowing ten, zero allowing eleven, " << twice << " needing the walk bound\n";
}
