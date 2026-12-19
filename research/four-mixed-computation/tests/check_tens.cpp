// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// Independent mode 31 replay. Normalize a red four-clique and then choose
// the first exterior point having at least two red edges to it. See README.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

namespace {
constexpr int N = 546;
constexpr int Q = 182;
using List = vector<int>;
using Ring = array<int, 4>;

void check(bool ok) {
    if (!ok)
        throw runtime_error("four-clique replay invariant");
}

// Choose at most four unsigned labels hitting all edges of the red link.
// Squaring a step may force its two signs to be joined, giving a loop.
bool hitting(const vector<unsigned>& pairs, unsigned chosen = 0, int left = 4) {
    for (auto p : pairs) {
        if (chosen & p)
            continue;
        if (!left)
            return false;
        for (; p; p &= p - 1)
            if (hitting(pairs, chosen | (p & -p), left - 1))
                return true;
        return false;
    }
    return true;
}

struct Search {
    List steps;
    bool red[N + 1]{}, blue[N + 1]{};
    int mark[N]{}, P[12]{}, used[64]{}, n = 0;
    vector<List> antichain;
    bool k4 = false;
    int cores = 0;
    bool add(int d) {
        if (red[d] || blue[d])
            return true;
        int a = min(d, N - d);
        // Any new sum-free violation must contain the new unsigned length.
        if (a == Q || blue[2 * a])
            return false;
        for (int k = 0; k < n; ++k) {
            int b = used[k];
            if (blue[a + b] || blue[abs(a - b)])
                return false;
        }
        blue[a] = blue[N - a] = true;
        used[n++] = a;
        return true;
    }
    void restore(int old) {
        while (n > old) {
            int d = used[--n];
            blue[d] = blue[N - d] = false;
        }
    }
    bool attach(int t, int x) {
        P[t] = x;
        for (int i = 0; i < t; ++i)
            if (!add(abs(x - P[i])))
                return false;
        return true;
    }
    void save() {
        check(n > 0);
        List B(used, used + n);
        sort(B.begin(), B.end());
        for (auto& A : antichain)
            if (includes(B.begin(), B.end(), A.begin(), A.end()))
                return;
        antichain.erase(remove_if(antichain.begin(), antichain.end(), [&](const List& A) {
            return includes(A.begin(), A.end(), B.begin(), B.end());
        }), antichain.end());
        antichain.push_back(B);
    }
    // The candidates are all distinct. Recursing in list order suffices.
    void expand(int count, const int* rest, int len) {
        check(count <= 10);  // An eleven-set would fail here.
        if (count == 10)
            save();
        for (int u = 0; u < len && count + len - u >= 10; ++u) {
            int x = rest[u], old = n;
            if (attach(count, x)) {
                int next[160], size = 0;
                for (int v = u + 1; v < len; v++) {
                    int y = rest[v];
                    if ((mark[x] | mark[y]) == 15 || red[abs(x - y)])
                        next[size++] = y;
                }
                expand(count + 1, next, size);
            }
            restore(old);
        }
    }
    // The lexicographically smallest cyclic gap list represents all
    // translations and reflections of a four-clique.
    static bool canonical(Ring g) {
        for (int i = 0; i < 4; i++)
            for (int s : {1, -1})
                if (Ring{g[i], g[(i+s+4)%4], g[(i+2*s+4)%4], g[(i+3*s+4)%4]} < g)
                    return false;
        return true;
    }
    void anchor(int a, int b, int c) {
        if (!canonical({a, b-a, c-b, N-c}))
            return;
        k4 = true;
        ++cores;
        P[1] = a; P[2] = b; P[3] = c;
        // mark[x] is the set of anchor vertices red to x.
        int ordinary[128], total = 0;
        for (int j = 0; j < 4; j++)
            for (int d : steps) {
                int x = (P[j] + d) % N;
                if (x == 0 || x == a || x == b || x == c)
                    continue;
                if (!mark[x])
                    ordinary[total++] = x;
                mark[x] |= 1 << j;
                check(mark[x] != 15); // no red K5
            }
        auto high = [&](int x) { return (mark[x] & (mark[x] - 1)) != 0; };
        for (int j = 0; j < total; ++j) {
            int x = ordinary[j];
            if (!high(x))
                continue;
            if (attach(4, x)) {
                int pool[160], size = 0;
                for (int k = 0; k < total; ++k) {
                    int y = ordinary[k];
                    if (k == j || (k < j && high(y)))
                        continue;
                    if ((mark[x] | mark[y]) == 15 || red[abs(x - y)])
                        pool[size++] = y;
                }
                // A point blue to every anchor must be red to x.
                for (int d : steps) {
                    int y = (x + d) % N;
                    if (y && y != a && y != b && y != c && !mark[y])
                        pool[size++] = y;
                }
                expand(5, pool, size);
            }
            restore(0);
        }
        for (int j = 0; j < total; ++j)
            mark[ordinary[j]] = 0;
    }
    explicit Search(const List& labels) {
        unsigned bits[N]{};
        check(binary_search(labels.begin(), labels.end(), Q));
        for (int i = 0; i < int(labels.size()); ++i) {
            int d = labels[i];
            check(d > 0 && d <= N/2 && !red[d]);
            red[d] = red[N-d] = true;
            bits[d] = bits[N-d] = 1u << i;
        }
        for (int d = 1; d < N; ++d)
            if (red[d])
                steps.push_back(d);
        check(steps.size() <= 26);
        vector<unsigned> edges;
        for (int a : steps)
            for (int b : steps) {
                if (b <= a || !red[b-a])
                    continue;
                edges.push_back(bits[a] | bits[b]);
                for (int c : steps)
                    if (c > b && red[c-a] && red[c-b])
                        anchor(a, b, c);
            }
        check(hitting(edges));
        sort(antichain.begin(), antichain.end());
    }
};
} // namespace

int main() {
    ios::sync_with_stdio(false);
    int m, i = 0, nr = 0, nt = 0, pairs = 0;
    long long seeds = 0;
    while (cin >> m) {
        check(0 <= m && m <= 13);
        List red(m);
        for (int& d : red)
            check(bool(cin >> d));
        check(is_sorted(red.begin(), red.end()));
        Search task(red);
        seeds += task.cores;
        ++i;
        if (!task.k4)
            continue;
        ++nr;
        auto& B = task.antichain;
        if (B.empty())
            continue;
        ++nt;
        bool separate = false;
        for (const auto& left : B)
            for (const auto& right : B) {
                bool disjoint = true;
                for (int d : left)
                    disjoint &= !binary_search(right.begin(), right.end(), d);
                separate |= disjoint;
            }
        if (!separate)
            continue;
        check(B.size() == 2);
        ++pairs;
        cout << i - 1;
        for (int d : red)
            cout << ' ' << d;
        for (auto& s : B) {
            cout << " |";
            for (int d : s)
                cout << ' ' << d;
        }
        cout << '\n';
    }
    check(cin.eof() && i && bool(cout.flush()));
    cerr << "rows " << i << " with-K4 " << nr << " anchors " << seeds
         << " with-K10 " << nt << " with-K11 0 double " << pairs << '\n';
}
