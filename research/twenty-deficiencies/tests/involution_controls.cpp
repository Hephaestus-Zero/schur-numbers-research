// Independent controls for the bit operations in the order-two search.
#define main involution_driver
#include "../profiles/involution.cpp"
#undef main
#include <random>
#include <vector>

static vector<int> expand(Mask m) {
    vector<int> out;
    for (int i = 1; i < 182; ++i)
        if (m & bit(min(i, 182 - i)))
            out.push_back(i);
    return out;
}

static Mask differences(const vector<int> &p, const vector<int> &q) {
    Mask s = 0;
    for (int x : p)
        for (int y : q)
            if (x != y) {
                int d = (x + 182 - y) % 182;
                s |= bit(min(d, 182 - d));
            }
    return s;
}

int main() {
    setup();
    mt19937_64 rng(546);
    for (int t = 0; t < 400; ++t) {
        Board b;
        for (int c = 0; c < 4; ++c) {
            for (int k = 0; k < t % 17; ++k)
                b.add(c, 1 + rng() % 90);
            auto v = expand(b.v[c]);
            require(b.d[c] == differences(v, v), "incorrect difference update");
            for (int i = 1; i <= 90; ++i) {
                bool hit = false;
                for (int x : v)
                    hit |= (2 * i) % 182 == x;
                require(bool(b.halves_of_v[c] & bit(i)) == hit, "incorrect half");
            }
        }
        Mask f = b.d[1] & b.d[2] & b.d[3];
        require(cross_sum(b.v[0], f) == differences(expand(b.v[0]), expand(f)),
                "incorrect cross sum");
        Mask ban = b.d[0] | b.halves_of_v[0] | half(f) | cross_sum(b.v[0], f);
        // Compare just the new reasons for rejection. Ignore any defect
        // already present in the random initial board.
        for (int i = 1; i <= 90; ++i) {
            auto a = expand(b.v[0]);
            vector<int> xs{i, 182 - i};
            Mask newly = differences(xs, xs) | differences(xs, a);
            bool reject = (b.d[0] & bit(i)) || (newly & (b.v[0] | bit(i) | f));
            require(bool(ban & bit(i)) == reject, "incorrect domain reduction");
        }
        bool found = false;
        for (int i = 1; i <= 90 && !found; ++i)
            if (f & bit(i)) {
                for (int j = i + 1; j <= 90 && !found; ++j)
                    if (f & bit(j)) {
                        vector<int> pts{0, i, 182 - i, j, 182 - j};
                        found = !(differences(pts, pts) & ~f);
                    }
            }
        require(found == five(f), "incorrect five-point test");
    }
    for (int j = 0; j < 6; ++j)
        for (int d = 0; d <= 11; ++d) {
            uint64_t packed =
                4 * Check::repeat + (uint64_t(d) << (8 * j)) - (uint64_t(4) << (8 * j));
            require(Check::high(packed) == (d > 4), "incorrect degree flag");
        }
    Check limited(1);
    limited.init("1 3 5 7 9 11");
    require(limited.visit(0, 26, 8, 0, 0, 0, 0) && limited.nodes > 1, "limit silently accepted");
    Check tiny(0);
    require(tiny.finish(Board{}, bit(1) | bit(2), 0), "lost feasible two-label assignment");
    // Adding 10 creates a monochromatic sum in every possible colour:
    // 5+5, 10+10=20, 3+7 or 4+6. The four initial classes are disjoint.
    Board blocked;
    blocked.add(0, 5);
    blocked.add(1, 20);
    blocked.add(2, 3);
    blocked.add(2, 7);
    blocked.add(3, 4);
    blocked.add(3, 6);
    require(!tiny.finish(blocked, bit(10), 0), "ignored compulsory hole");
    require(tiny.finish(blocked, bit(10), 1), "charged a hole twice");
    cout << "Bit sets, 36,000 domain tests, symmetric cliques, degrees and limits passed.\n";
}
