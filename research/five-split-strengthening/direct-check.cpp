// Independent check of the folded input of replay.py, before any graph
// solver runs. Enumerate *every* support, with no symmetry reduction.
// Build all monochromatic triangles of each proposed block explicitly.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using namespace std;
constexpr int M = 546, Q = M / 3;
using Support = array<int, 3>;
using Block = vector<int>;
using Core = vector<Block>;

void require(bool ok, const char *message) {
    if (!ok)
        throw runtime_error(message);
}

int fold(int x) {
    x = (x % M + M) % M;
    return min(x, M - x);
}

// There are 3 support labels, at most 6 sums or differences of distinct
// support labels and at most 2 new doubles, since fold(2Q) = Q.
// Encode a sorted list of sorted blocks, marking each block's first entry.
// Zero padding never collides with a label. Equality compares all 11 words.
using Key = array<uint16_t, 11>;
struct Hash {
    size_t operator()(const Key &key) const {
        size_t h = 0;
        for (auto d : key)
            h = h * 1009 + d;
        return h;
    }
};

Key encode(Core groups, int unit = 1) {
    for (auto &block : groups) {
        for (int &d : block)
            d = fold(unit * d);
        sort(block.begin(), block.end());
    }
    sort(groups.begin(), groups.end());
    Key code{};
    size_t pos = 0;
    for (const auto &block : groups) {
        bool first = true;
        for (int d : block) {
            require(pos < code.size() && d >= 1 && d <= M / 2, "bad label or size");
            code[pos++] = d + (first ? 512 : 0);
            first = false;
        }
    }
    return code;
}

struct Hit {
    int id;
    bool reached = false;
};
using Index = unordered_map<Key, Hit, Hash>;

int read() {
    int x;
    require(bool(cin >> x), "truncated input");
    return x;
}

Index readCatalogue(const Block &units) {
    Index index;
    index.reserve(3000000);
    array<int, 4> cosets{};
    for (int i = 0; i < 42998; ++i) {
        require(read() == i && read() == 0, "bad row index");
        Core blocks;
        set<int> used;
        set<int> a;
        for (int k = 0; k < 5; ++k) {
            int len = read();
            require(len >= 0 && len <= 11, "bad block size");
            Block g(len);
            for (int &d : g) {
                d = read();
                require(d > 0 && d <= M / 2 && used.insert(d).second, "bad block label");
            }
            if (find(g.begin(), g.end(), Q) != g.end())
                a.insert(g.begin(), g.end());
            if (!g.empty())
                blocks.push_back(g);
        }
        require(!a.empty(), "missing order-three label");
        int shape = 0;
        for (int m : a) {
            if (m == Q)
                continue;
            set<int> orbit{m, fold(m - Q), fold(m + Q)};
            require(orbit.size() == 3 || orbit == set<int>{91, 273}, "unexpected orbit");
            if (includes(a.begin(), a.end(), orbit.begin(), orbit.end()))
                shape = max(shape, int(orbit.size()));
        }
        ++cosets[shape];
        for (int u : units) {
            auto [it, inserted] = index.emplace(encode(blocks, u), Hit{i});
            require(inserted || it->second.id == i, "duplicate orbit");
        }
    }
    cin >> ws;
    require(cin.eof(), "trailing input");
    require(cosets == array<int, 4>{42910, 0, 82, 6}, "unexpected coset counts");
    cout << "42998 rows, " << index.size() << " distinct cores after unit expansion\n"
         << "Folded cosets in the colour of 182: " << cosets[2] << " pairs, "
         << cosets[3] << " triples\n";
    return index;
}

// The first n labels are the designated support block. Every other label in
// a triangle is determined by two support occurrences in this same block.
// A triple of folded labels a,b,c occurs exactly when one equals the sum
// of the other two or a+b+c=M. Repeated indices count as separate edges.
vector<Block> choices(Block block, const Support &support) {
    set<int> extra;
    for (int a : block)
        for (int b : block)
            for (int d : {fold(a + b), fold(a - b)})
                if (d && find(support.begin(), support.end(), d) == support.end())
                    extra.insert(d);

    int n = int(block.size());
    block.insert(block.end(), extra.begin(), extra.end());
    int r = int(block.size());
    require(r <= 11, "too many candidates");
    vector<int> good, bad;
    for (int i = 0; i < r; ++i)
        for (int j = i; j < r; ++j)
            for (int k = j; k < r; ++k) {
                int a = block[i], b = block[j], c = block[k];
                if (a + b == c || b + c == a || c + a == b || a + b + c == M)
                    (j < n ? good : bad).push_back((1 << i) | (1 << j) | (1 << k));
            }

    vector<Block> out;
    // Hold all n support bits fixed and try all subsets of the other bits.
    for (int mask = (1 << n) - 1; mask < (1 << r); mask += 1 << n) {
        auto present = [mask](int t) { return (t & mask) == t; };
        if (any_of(bad.begin(), bad.end(), present))
            continue;
        int core = 0;
        for (int t : good)
            if (present(t))
                core |= t;
        require((core >> n) == (mask >> n), "extra outside all triangles");
        Block labels;
        for (int i = 0; i < r; ++i)
            if ((core >> i) & 1)
                labels.push_back(block[i]);
        out.push_back(labels);
    }
    return out;
}

int inspect(const Support &support, const Core &partition, Index &index) {
    vector<Core> combinations(1);
    for (const Block &block : partition) {
        vector<Core> next;
        for (const Block &candidate : choices(block, support))
            for (auto prefix : combinations) {
                bool overlap = false;
                for (const Block &prev : prefix)
                    for (int d : candidate)
                        if (find(prev.begin(), prev.end(), d) != prev.end())
                            overlap = true;
                if (!overlap) {
                    prefix.push_back(candidate);
                    next.push_back(std::move(prefix));
                }
            }
        combinations.swap(next);
    }
    for (const auto &core : combinations) {
        auto it = index.find(encode(core));
        require(it != index.end(), "missing core");
        it->second.reached = true;
    }
    return int(combinations.size());
}
} // namespace

int main() {
    Block units;
    for (int u = 1; u < M; ++u)
        if (std::gcd(u, M) == 1)
            units.push_back(u);
    Index index = readCatalogue(units);
    int supports = 0, orbits = 0, generated = 0;
    std::set<Key> seen;
    for (int a = 1; a < M / 2; ++a)
        for (int b = a + 1; b < M / 2; ++b) {
            if (a == Q || b == Q)
                continue;
            Support s{Q, a, b};
            ++supports;
            // The orbit count is diagnostic only. Always inspect all five
            // partitions of the three support labels into colour classes.
            if (!seen.count(encode({{Q, a, b}}))) {
                ++orbits;
                for (int u : units)
                    seen.insert(encode({{Q, a, b}}, u));
            }
            generated += inspect(s, {{Q, a, b}}, index);
            generated += inspect(s, {{Q, a}, {b}}, index);
            generated += inspect(s, {{Q, b}, {a}}, index);
            generated += inspect(s, {{a, b}, {Q}}, index);
            generated += inspect(s, {{Q}, {a}, {b}}, index);
        }
    for (const auto &entry : index)
        require(entry.second.reached, "unattained input core");
    require(supports == 36585 && seen.size() == 36585 && orbits == 659, "support count");
    require(generated == 4800363 && index.size() == 2791516, "core count");
    std::cout << supports << " supports in " << orbits << " orbits, " << generated
              << " support/partition/core choices\n"
              << "All generated cores covered and every expanded input core reached.\n";
}
