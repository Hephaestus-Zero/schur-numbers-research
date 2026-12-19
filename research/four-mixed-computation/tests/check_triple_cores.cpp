// Copyright (c) 2026 Onur Eşer. SPDX-License-Identifier: Apache-2.0
// Independent enumeration for modes 30 and 31, using the actual word.
// No selection of orbit representatives, directed triangle table, or pruning
// via the production graph routines. Apply units only to the finished cores.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
constexpr int N = 546, q = 182, half = 273;
using Core = array<unsigned short, 14>; // zero padded, hence lexicographic
int distance_of(int t) { return min(t, N-t); }  // 0 <= t <= N
int image[half][half+1];
vector<int> units[half+1];
set<Core> results;
long long placements = 0, outputs = 0;

void init() {
    for (int a = 1; a <= half; ++a) {
        for (int t = 1; t < half; ++t) {
            if (gcd(t, N) != 1)
                continue;
            image[t][a] = distance_of(t*a % N);
            if (image[t][a] == gcd(a, N))
                units[a].push_back(t);
        }
        if (units[a].empty())
            throw logic_error("no minimizing unit");
    }
}

void emit(const int* labels, int size) {
    // The least possible first label equals the minimum gcd. Try every
    // preimage of that minimum, and every corresponding unit up to sign.
    ++outputs;
    int least = N;
    for (int i = 0; i < size; ++i)
        least = min(least, image[units[labels[i]].front()][labels[i]]);
    Core best{};
    for (int i = 0; i < size; ++i) {
        int a = labels[i];
        if (image[units[a].front()][a] != least)
            continue;
        for (int t : units[a]) {
            Core value{};
            for (int j = 0; j < size; ++j)
                value[j] = image[t][labels[j]];
            sort(value.begin(), value.begin()+size);
            if (!best[0] || value < best)
                best = value;
        }
    }
    if (best[0] != least)
        throw logic_error("normalization");
    results.insert(best);
}

// A red sum x+y=z exists exactly when a positive difference of
// two red sites is also red. Insert one site at a time.
struct Sites {
    bool in[N]{};
    int site[28], n = 0;
    bool add(int t) {
        if (in[t])
            throw logic_error("duplicate site");
        in[t] = true;
        site[n++] = t;
        for (int j = 0; j+1 < n; ++j)
            if (in[abs(t-site[j])])
                return false;
        // The new point could also be the difference of two OLD sites.
        for (int j = 0; j+1 < n; ++j)
            if (site[j]+t < N && in[site[j]+t])
                return false;
        return true;
    }
    bool add_pair(int t) {
        return add(t) && (t == half || add(N-t));
    }
    void back(int start) {
        while (n > start)
            in[site[--n]] = false;
    }
};

// Traverse each component of the graph on all signed labels. Form
// the actual core from all nonisolated labels only after the odd cycle test.
struct Link {
    int step[28], n = 0;
    bool member[N]{};
    void add(int t) {
        if (member[t])
            throw logic_error("repeated label");
        member[t] = member[N-t] = true;
        step[n++] = t;
        if (t != half)
            step[n++] = N-t;
    }
    void back(int start) {
        while (n > start)
            member[step[--n]] = false;
    }
    bool odd(bool record) const {
        int side[28]{}, queue[28], active[14], count = 0;
        bool conflict = false;
        for (int i = 0; i < n; ++i) {
            if (side[i])
                continue;
            side[i] = 1;
            queue[0] = i;
            int tail = 1;
            for (int k = 0; k < tail; ++k) {
                int x = queue[k];
                bool used = false;
                for (int y = 0; y < n; ++y) {
                    if (!member[abs(step[x]-step[y])])
                        continue;
                    used = true;
                    if (side[y] == side[x]) {
                        if (!record)
                            return true;
                        conflict = true;
                    } else if (!side[y]) {
                        queue[tail++] = y;
                        side[y] = -side[x];
                    }
                }
                if (used && step[x] <= half)
                    active[count++] = step[x];
            }
        }
        if (record && conflict)
            emit(active, count);
        return conflict;
    }
};

struct Raw {
    Sites red;
    Link link;
    int extra[10], size = 0;
    void subsets(int start) {
        link.odd(true);
        int previous = red.n, steps = link.n;
        for (int i = start; i < size; ++i) {
            if (red.add_pair(extra[i])) {
                link.add(extra[i]);
                subsets(i+1);
                link.back(steps);
            }
            red.back(previous);
        }
    }
    void process(const int holes[], int n) {
        ++placements;
        red.back(0);
        link.back(0);
        // Mode 31 keeps all four omitted sites terminal. In mode 30
        // only omitted sites below the midpoint have to be terminal.
        for (int i = 0; i < n; ++i) {
            if ((n == 4 || holes[i] < half) && !red.add(holes[i]))
                return;
        }
        red.back(0);
        for (int i = 0; i < n; ++i) {
            if (!red.add(N-holes[i]))
                return;
            link.add(distance_of(holes[i]));
        }
        int steps = link.n;
        size = 0;
        // A further red triangle label must be a sum of two holes below N.
        // Otherwise the opposite occupied sites would give a red word sum.
        for (int i = 0; i < n; ++i) {
            for (int j = i; j < n; ++j) {
                int s = holes[i]+holes[j];
                if (s >= N || link.member[s] || distance_of(s) == q)
                    continue;
                int d = distance_of(s);
                if (red.add_pair(d)) {
                    extra[size++] = d;
                    link.add(d);
                }
                red.back(n);
            }
        }
        if (!link.odd(false))
            return;
        link.back(steps);
        subsets(0);
    }
};
} // namespace

int main(int argc, char** argv) {
    if (argc != 2 || (string(argv[1]) != "30" && string(argv[1]) != "31"))
        throw invalid_argument("usage: check-triple-cores {30|31}");
    init();
    Raw raw;
    bool central = string(argv[1]) == "31";
    for (int x = 1; x < half; ++x)
        for (int y = x+1; y < half; ++y)
            for (int z = y+1; z < half; ++z) {
                if (x == q || y == q || z == q)
                    continue;
                for (int s = 0; s < (central ? 16 : 8); ++s) {
                    int holes[] = {(s&1) ? x : N-x, (s&2) ? y : N-y,
                                   (s&4) ? z : N-z, (s&8) ? q : N-q};
                    raw.process(holes, central ? 4 : 3);
                }
            }
    if (placements != (central ? 52487280 : 26243640))
        throw logic_error("missing words");
    for (const auto& core : results) {
        auto end = find(core.begin(), core.end(), 0);
        cout << (end-core.begin());
        for (auto p = core.begin(); p != end; ++p)
            cout << ' ' << *p;
        cout << '\n';
    }
    cerr << argv[1] << " placements " << placements << " accepted " << outputs
         << " cores " << results.size() << '\n';
    return cout.flush() ? 0 : 1;
}
