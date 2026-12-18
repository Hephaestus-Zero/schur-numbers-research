// Input: one partial word per line, '.' for a free site, colours 0..5.
// Disjoint blockers for successive choices of departing endpoints.
#include <algorithm>
#include <bitset>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Mask = bitset<546>;
struct Edge { int u, v; };
using Option = vector<Edge>;
using Pair = vector<Option>;
vector<Pair> obligations;
long long nodes;

bool exclude(int need, Mask used, const vector<int>& remaining) {
    ++nodes;
    if (need <= 0) return true;
    int best = -1, chosen = -1;
    vector<pair<int,Mask>> branches;
    for (int p : remaining) {
        int least = need;
        vector<pair<int,Mask>> options;
        for (const auto& opt : obligations[p]) {
            Mask taken = used;
            int cost = 0;
            for (auto e : opt) {
                if (taken[e.u] || taken[e.v]) continue;
                taken.set(e.u); taken.set(e.v);
                if (++cost == need) break;
            }
            if (cost < need) options.emplace_back(cost,taken);
            least = min(least,cost);
            if (least <= best) break;
        }
        if (least == need) return true;
        if (least > best) {
            chosen = p; best = least; branches = std::move(options);
            if (remaining.size()==obligations.size() && nodes>1) break;
        }
    }
    if (chosen == -1) return false;
    auto rest = remaining;
    rest.erase(find(rest.begin(),rest.end(),chosen));
    for (auto& [cost,taken] : branches)
        if (!exclude(need-cost,taken,rest)) return false;
    return true;
}

int main(int argc,char** argv) {
    assert(argc == 2);
    int target = stoi(argv[1]), index = 0;
    string w;
    while (cin >> w) {
        assert(w.size()==545 && w.find_first_not_of(".012345")==string::npos);
        w = " " + w;
        cout << ++index;
        for (char c='0'; c<='5'; ++c) {
            obligations.clear();
            for (int a=1; a<=273; ++a) if (w[a]==c && w[546-a]==c) {
                Pair opts;
                for (int x : {a,546-a}) for (char j='0';j<='5';++j) if (j!=c) {
                    Option edges;
                    if (2*x<=545 && w[2*x]==j) edges.push_back({2*x,2*x});
                    if (x%2==0 && w[x/2]==j) edges.push_back({x/2,x/2});
                    for (int b=545;b>x;--b)
                        if (w[b]==j && w[b-x]==j) edges.push_back({b,b-x});
                    for (int b=1;b<x-b;++b)
                        if (w[b]==j && w[x-b]==j) edges.push_back({b,x-b});
                    opts.push_back(std::move(edges));
                }
                obligations.push_back(std::move(opts));
            }
            vector<int> ids;
            for (int i=0;i<int(obligations.size());++i) ids.push_back(i);
            nodes = 0;
            bool ok = false;
            for (size_t trial=0; trial<ids.size() && !ok; ++trial) {
                ok = exclude(target-int(ids.size()),{},ids);
                rotate(ids.begin(),ids.begin()+1,ids.end());
            }
            cout << ' ' << (ok ? '+' : '-') << ids.size() << '/' << nodes << flush;
        }
        cout << endl;
    }
}
