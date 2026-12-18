// c++ -std=c++17 -O3 -march=native covers.cpp -o covers
// ./covers < research/independent-site-family/packing3072/products.txt
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

constexpr int rows[] = {0,1,2,4,5,35,46,89,99,101,102,136,163,291,324,
                        378,846,1049,1195,1229,1230,1231,1880,2516};
constexpr int R = size(rows);
using Needs = bitset<6*R>;
using Pairs = bitset<274>;
Needs hits[274];
Pairs choices[R][64];
vector<int> candidates[6*R];
int path[10], solutions[10];

void add_word(int j, const string &line) {
    assert(line.size() == 1090);
    array<int,546> domain{}, w{};
    for (int i=1; i<=545; ++i) {
        domain[i] = stoi(line.substr(2*i-2,2), nullptr,16);
        assert(domain[i] > 0 && domain[i] < 64);
        w[i] = __builtin_ctz(domain[i]);
    }
    // Choose lexicographically first unequal pair when available.
    for (int i=1; i<273; ++i) {
        int h=546-i;
        if (w[i]!=w[h]) continue;
        int bit=1<<w[i];
        if (domain[h]!=bit) w[h]=__builtin_ctz(domain[h]^bit);
        else if (domain[i]!=bit) w[i]=__builtin_ctz(domain[i]^bit);
    }
    for (int a=1; a<=545; ++a) {
        assert(domain[a] & (1<<w[a]));
        for (int b=a; a+b<=545; ++b)
            assert(w[a]!=w[b] || w[a]!=w[a+b]);
    }
    for (int i=1; i<=273; ++i) if (w[i]==w[546-i]) {
        int r=6*j+w[i];
        hits[i].set(r);
        candidates[r].push_back(i);
        for (int m=0; m<64; ++m) if (m>>w[i]&1) choices[j][m].set(i);
    }
}

void search(Needs u, int left, Pairs available) {
    if (u.none()) {
        ++solutions[9-left];
        vector<int> sorted(path+left+1,path+10);
        sort(sorted.begin(),sorted.end());
        for (size_t k=0; k<sorted.size(); ++k) cout << (k ? " " : "") << sorted[k];
        cout << endl;
        return;
    }
    // A pair can cover at most one missing colour in each word.
    for (int j=0; j<R; ++j) {
        int m=((u>>(6*j)) & Needs(63)).to_ulong();
        int k=__builtin_popcount(m);
        if (k>left) return;
        if (k==left) available &= choices[j][m];
    }
    // Even if all other pairs cover R requirements each, every selected
    // pair must contribute at least the remaining deficit.
    int need=int(u.count()), limit=need-R*(left-1), best=0;
    for (int i=1; i<=273; ++i) if (available[i]) {
        int gain=(u & hits[i]).count();
        if (gain<limit) available.reset(i);
        else best=max(best,gain);
    }
    if (left*best<need) return;
    int fewest=274, pivot=-1;
    for (int r=0; r<6*R; ++r) if (u[r]) {
        int n=0;
        for (int i: candidates[r]) if (available[i] && ++n>=fewest) break;
        if (!n) return;
        if (n<fewest) { fewest=n; pivot=r; }
    }
    // Partition covers by their first available witness for this requirement.
    for (int i: candidates[pivot]) if (available[i]) {
        available.reset(i);
        path[left]=i;
        search(u & ~hits[i], left-1, available);
    }
}

int main() {
    string line;
    int j=0;
    for (int n=0; j<R && getline(cin,line); ++n)
        if (n==rows[j]) { add_word(j,line); ++j; }
    assert(j==R);
    for (auto &v: candidates)
        sort(v.begin(),v.end(),[](int x,int y){return hits[x].count()>hits[y].count();});
    search(~Needs(),9,~Pairs());
    for (int n=0; n<=9; ++n) cout << n << " pairs " << solutions[n] << endl;
    for (int n=0; n<9; ++n) assert(!solutions[n]);
    assert(solutions[9]==5);
}
