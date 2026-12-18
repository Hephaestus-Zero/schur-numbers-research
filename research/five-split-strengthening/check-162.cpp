// Independent support and exact-type audit for threshold.py.
// Read the oriented support masks on stdin. Print canonical sets of types
// for the 162-site test that fail at least one 161-site test on stdout.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
using namespace std;
constexpr int M = 546, Q = M / 3;
using Type = array<int, 3>;
using Types = vector<Type>;
using Support = array<int, 5>;
using Sites = set<int>;
using Slopes = bitset<180>;
using Choices = uint32_t;

void require(bool ok, const char *message) {
    if (!ok)
        throw runtime_error(message);
}

int fold(int x) {
    x = (x % M + M) % M;
    return min(x, M - x);
}

Type triangle(int a, int b, int c) {
    Type t{fold(a), fold(b), fold(c)};
    sort(t.begin(), t.end());
    return t;
}

struct Hits {
    Slopes shortList, longList;
};
map<Type, Hits> lists;
Slopes pairs[274][274];

void progressions() {
    int index = 0;
    for (int u = 1; u < M; ++u) {
        int order = M / gcd(u, M);
        require(order != 162, "slope sets differ");
        if (order <= 162)
            continue;
        // Scan all three-point subsets containing the start of the
        // progression, taking vertices 0, yu, zu. Check the second sign.
        for (int z = 2; z <= 162; ++z)
            for (int y = 1; y < z; ++y) {
                auto &hits = lists[triangle(y * u, z * u, (z - y) * u)];
                if (u < M / 2) {
                    hits.longList.set(index);
                    if (z <= 161)
                        hits.shortList.set(index);
                } else {
                    require(hits.longList.test(359 - index), "long sign mismatch");
                    if (z <= 161)
                        require(hits.shortList.test(359 - index), "short sign mismatch");
                }
            }
        ++index;
    }
    require(index == 360, "slope count");
    // Keep every pair of distinct *edge occurrences*, including repeats.
    for (const auto &[t, hits] : lists)
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                if (i != j)
                    pairs[t[i]][t[j]] |= hits.longList;
}

bool sumFree(const Sites &sites) {
    for (int x : sites)
        for (int y : sites)
            if (sites.count(x + y))
                return false;
    return true;
}

Sites positions(const Type &t, const Support &s, int e) {
    Sites sites;
    for (int x : t) {
        int i = int(find(s.begin(), s.end(), x) - s.begin());
        if (i == 5) {
            sites.insert(x);
            sites.insert(M - x);
        } else {
            sites.insert((e >> i) & 1 ? M - x : x);
        }
    }
    return sites;
}

set<Type> candidates(const Support &s) {
    set<Type> types;
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j <= i; ++j)
            for (int sign : {-1, 1}) {
                auto t = triangle(s[i], s[j], s[i] + sign * s[j]);
                if (t[0])
                    types.insert(t);
            }
    return types;
}

Choices orientations(const Support &s) {
    Slopes covered[32];
    for (auto t : candidates(s)) {
        auto it = lists.find(t);
        if (it == lists.end())
            continue;
        int active = 0;
        for (int x : t)
            for (int i = 0; i < 5; ++i)
                if (s[i] == x)
                    active |= 1 << i;
        // Choices agreeing on the labels in t have the same required sites.
        bool valid[32]{};
        for (int e = 0; e < 32; ++e) {
            int key = e & active;
            if (e == key)
                valid[key] = sumFree(positions(t, s, e));
            if (valid[key])
                covered[e] |= it->second.longList;
        }
    }
    Choices mask = 0;
    for (int e = 0; e < 32; ++e)
        if (covered[e].all())
            mask |= Choices(1) << e;
    return mask;
}

using Table = map<Support, Choices>;
Table checkSupports() {
    Table expected;
    Support s;
    Choices mask;
    while (cin >> s[0]) {
        require(bool(cin >> s[1] >> s[2] >> s[3] >> s[4] >> mask), "truncated row");
        require(mask && expected.emplace(s, mask).second, "empty or duplicate row");
    }
    require(cin.eof(), "bad input");
    int total = 0, broad = 0, oriented = 0, selections = 0;
    s[0] = Q;
    auto go = [&](auto &&self, int n, int start, Slopes prev) -> void {
        for (int x = start; x < M / 2; ++x) {
            if (x == Q)
                continue;
            s[n] = x;
            Slopes hits = prev | pairs[x][x];
            for (int j = 0; j < n; ++j)
                hits |= pairs[x][s[j]];
            if (n < 4) {
                self(self, n + 1, x + 1, hits);
                continue;
            }
            ++total;
            if (!hits.all())
                continue;
            ++broad;
            Choices got = orientations(s);
            if (got) {
                ++oriented;
                selections += popcount(got);
                require(expected.at(s) == got, "selection mask mismatch");
            }
        }
    };
    go(go, 1, 1, pairs[Q][Q]);
    // Every support is visited once. Equality of the row counts rules out
    // unexpected input rows after checking every recomputed nonempty mask.
    require(oriented == int(expected.size()), "unexpected support");
    require(total == 219790485 && broad == 569571 && oriented == 31915 &&
                selections == 95939, "support counts");
    cerr << total << " supports, " << broad << " pass the pair test, "
         << oriented << " with " << selections << " selections\n";
    return expected;
}

struct BoxCounts {
    int vectors = 0, participants = 0, forced = 0;
};

Choices terminalBoxes(const Support &s, Choices valid, BoxCounts &counts) {
    Choices participate = 0;
    for (int config = 0; config < 243; ++config) {
        Sites terminal{M};
        int w = config;
        Choices choices = ~Choices(0);
        for (int i = 0; i < 5; ++i) {
            int code = w % 3; // Neither endpoint, low, high.
            w /= 3;
            if (!code)
                continue;
            terminal.insert(code == 1 ? s[i] : M - s[i]);
            for (int e = 0; e < 32; ++e)
                if (((e >> i) & 1) == (code == 2))
                    choices &= ~(Choices(1) << e);
        }
        if (!(choices & ~valid) && sumFree(terminal)) {
            ++counts.vectors;
            participate |= choices;
        }
    }
    counts.participants += popcount(participate);
    return participate;
}

Types canonical(const Types &ts) {
    Types best = ts;
    for (int u = 2; u < M / 2; ++u)
        if (gcd(u, M) == 1) {
            Types comp;
            for (auto [a, b, c] : ts)
                comp.push_back(triangle(u * a, u * b, u * c));
            sort(comp.begin(), comp.end());
            best = min(best, comp);
        }
    return best;
}

struct Candidate {
    Type type;
    Hits hits;
    Sites sites;
};

// Check connected components only after choosing a full set of types.
// Merging by shared selected sites is the same relation as sharing labels.
bool consistent(const vector<Candidate> &options, Choices chosen) {
    array<int, M> root;
    iota(root.begin(), root.end(), 0);
    auto findRoot = [&](int i) {
        while (root[i] != i)
            i = root[i];
        return i;
    };
    for (size_t i = 0; i < options.size(); ++i)
        if ((chosen >> i) & 1) {
            const auto &sites = options[i].sites;
            int anchor = findRoot(*sites.begin());
            for (int x : sites)
                root[findRoot(x)] = anchor;
        }
    map<int, Sites> groups;
    for (size_t i = 0; i < options.size(); ++i)
        if ((chosen >> i) & 1)
            for (int x : options[i].sites)
                groups[findRoot(x)].insert(x);
    for (const auto &[id, sites] : groups) {
        if (!sumFree(sites))
            return false;
        for (size_t i = 0; i < options.size(); ++i)
            if (!((chosen >> i) & 1)) {
                const auto &other = options[i].sites;
                if (includes(sites.begin(), sites.end(), other.begin(), other.end()))
                    return false;
            }
    }
    return true;
}

struct Results {
    int occurrences = 0;
    set<Types> keys;
};

void enumerate(const Support &s, int e, Results &out) {
    vector<Candidate> options;
    for (auto t : candidates(s)) {
        auto p = positions(t, s, e);
        if (sumFree(p))
            options.push_back({t, lists[t], p});
    }
    int n = int(options.size());
    require(n <= 25, "candidate count");
    vector<Slopes> suffix(n + 1);
    for (int i = n - 1; i >= 0; --i)
        suffix[i] = suffix[i + 1] | options[i].hits.longList;
    require(suffix[0].all(), "selection coverage");

    auto visit = [&](auto &&self, int j, Choices chosen, Slopes old, Slopes full) -> void {
        // No extension can lose short coverage or gain unavailable long hits.
        if (old.all() || !(full | suffix[j]).all())
            return;
        if (j == n) {
            if (consistent(options, chosen)) {
                Types ts;
                for (int i = 0; i < n; ++i)
                    if ((chosen >> i) & 1)
                        ts.push_back(options[i].type);
                ++out.occurrences;
                out.keys.insert(canonical(ts));
            }
            return;
        }
        const auto &c = options[j];
        if (c.type != Type{Q, Q, Q})
            self(self, j + 1, chosen, old, full);
        self(self, j + 1, chosen | (Choices(1) << j), old | c.hits.shortList,
             full | c.hits.longList);
    };
    visit(visit, 0, 0, Slopes{}, Slopes{});
}
} // namespace

int main() {
    progressions();
    BoxCounts counts;
    Results results;
    for (const auto &[support, mask] : checkSupports()) {
        Choices possible = terminalBoxes(support, mask, counts);
        for (int e = 0; e < 32; ++e) {
            if (!((mask >> e) & 1))
                continue;
            bool participates = (possible >> e) & 1;
            Sites forced{M};
            for (int j = 0; j < 5; ++j)
                if (!((mask >> (e ^ (1 << j))) & 1))
                    forced.insert((e >> j) & 1 ? support[j] : M - support[j]);
            if (!sumFree(forced)) {
                require(!participates, "forced test dropped a terminal choice");
                continue;
            }
            ++counts.forced;
            int before = results.occurrences;
            enumerate(support, e, results);
            require(participates || results.occurrences == before,
                    "additional types outside terminal boxes");
        }
    }
    require(counts.vectors == 118743 && counts.participants == 71421 &&
                counts.forced == 71453, "terminal counts");
    require(results.occurrences == 4334 && results.keys.size() == 386, "type counts");
    std::cerr << counts.vectors << " compatible terminal vectors, " << counts.participants
              << " participating selections, " << counts.forced << " after forced-site test\n"
              << results.occurrences << " additional occurrences, "
              << results.keys.size() << " canonical sets\n";
    for (const auto &ts : results.keys) {
        std::cout << ts.size();
        for (auto [a, b, c] : ts)
            std::cout << ' ' << a << ' ' << b << ' ' << c;
        std::cout << '\n';
    }
}
