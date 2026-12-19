// Copyright (c) 2026 Onur Eşer. Apache-2.0.
// Test a fixed intersection X at the shift 91 modulo 182.
// Search all good labels left by the two distinguished colours. A resource
// limit returns the input unchanged for a second, unrestricted check.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
using namespace std;
using Mask = unsigned __int128;
using Count = long long;
constexpr Mask bit(int j) { return Mask(1) << j; }
constexpr Mask labels = bit(91) - 2;
Mask even, sums[92][92], halves[92];
int first(Mask a) {
    return uint64_t(a) ? countr_zero(uint64_t(a)) : 64 + countr_zero(uint64_t(a >> 64));
}
int size_of(Mask a) { return popcount(uint64_t(a)) + popcount(uint64_t(a >> 64)); }
int fold(int x) {
    x = abs(x) % 182;
    return min(x, 182 - x);
}
void require(bool b, const char *message) {
    if (!b)
        throw runtime_error(message);
}
void setup() {
    for (int i = 1; i <= 91; i++) {
        for (int j = 1; j <= 91; j++)
            sums[i][j] = (bit(fold(i + j)) | bit(fold(i - j))) & ~bit(0);
        if (i <= 90)
            halves[fold(2 * i)] |= bit(i);
        if (!(i % 2))
            even |= bit(i);
    }
}
Mask half(Mask f) {
    Mask result = 0;
    for (f &= even; f; f &= f - 1)
        result |= halves[first(f)];
    return result;
}
Mask cross_sum(Mask a, Mask b) {
    Mask result = 0;
    if (size_of(a) < size_of(b))
        swap(a, b);
    for (; b; b &= b - 1) {
        const auto row = sums[first(b)];
        for (Mask k = a; k; k &= k - 1)
            result |= row[first(k)];
    }
    return result;
}
Mask extra(Mask a, int i) {
    Mask result = sums[i][i];
    for (; a; a &= a - 1)
        result |= sums[i][first(a)];
    return result;
}
// The five distinct points 0, u, -u, v, -v cannot have all differences
// in three distinct difference sets. Labels 0 and 91 never enter half().
bool five(Mask f) {
    for (Mask q = half(f) & f; q; q &= q - 1) {
        int i = first(q);
        for (Mask r = q & (q - 1); r; r &= r - 1)
            if (!(sums[i][first(r)] & ~f))
                return true;
    }
    return false;
}

struct Board {
    Mask v[4]{}, d[4]{}, halves_of_v[4]{};
    void add(int c, int i) {
        d[c] |= extra(v[c], i);
        v[c] |= bit(i);
        halves_of_v[c] |= halves[i];
    }
};
struct Check {
    int n = 0, length = 0, points[12]{}, order[90]{}, weight[92]{};
    // One byte per opposite pair of vertices. Edge degrees are at most
    // eleven, so the high bit detects a value above four without carry.
    uint64_t degrees[92]{};
    static constexpr uint64_t repeat = 0x010101010101ULL;
    static bool high(uint64_t a) { return ((a + 123 * repeat) & (128 * repeat)) != 0; }
    static constexpr int target = 26;
    Mask delta = 0;
    Board initial;
    Count nodes = 0, partial = 0, leaves = 0, limit;
    explicit Check(Count budget) : limit(budget) {}
    void init(const string &line) {
        istringstream s(line);
        int x;
        while (s >> x) {
            require(n < 12 && x >= 1 && x <= 181 && x != 91, "invalid lift");
            points[n++] = x;
            points[n++] = 182 - x;
            initial.add(0, fold(x));
            initial.add(1, 91 - fold(x));
        }
        require(s.eof() && n == 12, "bad row");
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++)
                weight[fold(points[i] - points[j])]++;
        for (int i = 0; i < n; i += 2)
            for (int j = 0; j < n; j++)
                if (i != j) {
                    degrees[fold(points[i] - points[j])] += uint64_t(1) << (4 * i);
                }
        require(!weight[0] && !weight[91], "collision modulo 91");
        for (int j = 1; j <= 90; j++)
            if (weight[j]) {
                delta |= bit(j);
                order[length++] = j;
            }
        require(delta == initial.d[0] && delta == initial.d[1], "invalid differences");
        require(!(delta & (initial.v[0] | initial.v[1])), "projection is not sum-free");
        sort(order, order + length, [&](int i, int j) {
            return weight[i] > weight[j] || (weight[i] == weight[j] && i < j);
        });
    }

    // A true return means unresolved, whether a board was found or
    // a resource limit was reached. In either case the whole X is retried.
    bool finish(Board board, Mask left, int holes) {
        if (++nodes > limit && limit)
            return true;
        while (left) {
            Mask any = 0, two = 0, three = 0, four = 0, available[4];
            for (int c = 0; c < 4; c++) {
                Mask f = board.d[(c + 1) % 4] & board.d[(c + 2) % 4] & board.d[(c + 3) % 4];
                if (five(f))
                    return false;
                // i and 2i may not complete a monochromatic sum. Neither
                // 2i nor i +/- v may appear in the other three differences.
                Mask ban = board.d[c] | board.halves_of_v[c] | half(f) | cross_sum(board.v[c], f);
                Mask a = available[c] = left & ~ban;
                four |= three & a;
                three |= two & a;
                two |= any & a;
                any |= a;
            }
            holes -= size_of(left & ~any);
            if (holes < 0)
                return false;
            if (!any)
                return true;
            Mask best = any & ~two;
            if (!best)
                best = any & ~three;
            if (!best)
                best = any & ~four;
            if (!best)
                best = any;
            int i = first(best);
            Mask x = bit(i);
            left = any ^ x;
            if (!(x & two) && !holes) {
                for (int c = 0; c < 4; c++)
                    if (available[c] & x) {
                        board.add(c, i);
                        break;
                    }
                continue;
            }
            for (int c = 0; c < 4; c++)
                if (available[c] & x) {
                    Board next = board;
                    next.add(c, i);
                    if (finish(next, left, holes))
                        return true;
                }
            return holes && finish(board, left, holes - 1);
        }
        return true;
    }
    // First assign the distinct difference labels of X, in decreasing
    // order of edge multiplicity. Only colours 2, 3 and holes are possible.
    bool visit(int pos, int need, int holes, Mask a, Mask b, Mask da, Mask db, uint64_t red = 0,
               uint64_t blue = 0) {
        ++partial;
        if (need > 0) {
            int possible = 0;
            for (int j = pos; j < min(length, pos + holes); j++)
                possible += weight[order[j]];
            if (possible < need)
                return false;
        }
        if (pos == length) {
            // Sum r_i b_i over one vertex from each opposite pair.
            // At most one red-blue path can join any ordered endpoints.
            unsigned paths = 0;
            for (int j = 0; j < 48; j += 8)
                paths += ((red >> j) & 255) * ((blue >> j) & 255);
            if (paths > 66)
                return false;
            ++leaves;
            if (five(delta & da) || five(delta & db))
                return false;
            Board board = initial;
            board.v[2] = a;
            board.v[3] = b;
            board.d[2] = da;
            board.d[3] = db;
            board.halves_of_v[2] = half(a);
            board.halves_of_v[3] = half(b);
            return finish(board, labels & ~(board.v[0] | board.v[1] | delta), holes);
        }
        int i = order[pos];
        Mask x = bit(i);
        if (holes && visit(pos + 1, need - weight[i], holes - 1, a, b, da, db, red, blue))
            return true;
        if (!(da & x) && !high(red + degrees[i])) {
            Mask p = da | extra(a, i);
            if (!(p & (a | x | (db & delta))) &&
                visit(pos + 1, need, holes, a | x, b, p, db, red + degrees[i], blue))
                return true;
        }
        // Break the symmetry between the two remaining colours only once.
        if (a && !(db & x) && !high(blue + degrees[i])) {
            Mask p = db | extra(b, i);
            if (!(p & (b | x | (da & delta))) &&
                visit(pos + 1, need, holes, a, b | x, da, p, red, blue + degrees[i]))
                return true;
        }
        return false;
    }
};
int main(int argc, char **argv) try {
    require(argc == 2, "usage: involution NODE-BUDGET (0 = no limit)");
    Count limit = stoll(argv[1]);
    require(limit >= 0, "negative budget");
    setup();
    string row;
    Count total = 0, passed = 0, partial = 0, leaves = 0, nodes = 0;
    while (getline(cin, row)) {
        Check c(limit);
        c.init(row);
        if (c.visit(0, c.target, 8, 0, 0, 0, 0)) {
            cout << row << endl;
            ++passed;
        }
        partial += c.partial;
        leaves += c.leaves;
        nodes += c.nodes;
        if (++total % 25000 == 0)
            cerr << total << " open " << passed << " leaves " << leaves << " nodes " << nodes
                 << " time " << double(clock()) / CLOCKS_PER_SEC << '\n';
    }
    require(cin.eof() && total, "bad input");
    cerr << "total " << total << " open " << passed << " partial " << partial << " leaves "
         << leaves << " nodes " << nodes << '\n';
    return passed ? 2 : 0;
} catch (const std::exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
