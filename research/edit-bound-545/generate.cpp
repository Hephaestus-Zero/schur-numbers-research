// Historical search for the 51 and 52 bounds. Use emit.py for the current certificates.
// c++ -O3 -std=c++17 generate.cpp -o generate
// ./generate < cores > certs.json
// The input is one 545-site partial word per line, '.' denoting a free site.
#include <algorithm>
#include <bitset>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;

using Mask = bitset<546>;
struct Edge { int u, v; };
using Pack = vector<Edge>;
struct PairOptions {
    int a;
    vector<Pack> options;
};
vector<PairOptions> pairs;
mt19937 gen;
int nodes;
bool greedy;

// Fix the permutation algorithm as well as the random engine.
void permute(Pack& p) {
    for (size_t n = p.size(); n > 1; --n)
        swap(p[n-1], p[gen() % n]);
}

string emit(const Pack& es) {
    string s = "[";
    for (auto [u,v] : es) {
        if (s.size() > 1) s += ",";
        s += "[" + to_string(u) + "," + to_string(v) + "]";
    }
    return s + "]";
}

Pack pack(const Pack& candidates, Mask& used, int need) {
    Pack r;
    for (auto [u,v] : candidates) {
        if (used[u] || used[v]) continue;
        used.set(u).set(v);
        r.push_back({u,v});
        if (--need == 0) break;
    }
    return r;
}

// Empty string signals failure. [] signals a closed leaf.
string searchTree(int need, Mask used, const vector<int>& ids, int force = -1) {
    if (need <= 0) return "[]";
    if (++nodes > 5000) return "";
    unsigned long long best = 0;
    int p = -1;
    vector<int> viable;
    for (int i : ids) {
        int mn = need;
        unsigned long long weight = 0;
        for (const auto& opt : pairs[i].options) {
            Mask m = used;
            int cost = pack(opt, m, need).size();
            mn = min(mn, cost);
            weight += 1u << (20 - min(cost, 20));
            if (!mn) break;
        }
        // A zero-cost option stays available under any further reservations.
        if (mn) viable.push_back(i);
        // Initially maximise the smallest charge. On retries penalise pairs
        // with many low-cost options, randomising the ranking and first pair.
        auto score = greedy ? mn : (mn ? ((25ULL + gen()%100) << 32) / weight : 0);
        if (score > best || i == force) {
            p = i;
            best = i == force ? (1ULL << 48) : score;
        }
    }
    if (p < 0) return "";
    viable.erase(remove(viable.begin(), viable.end(), p), viable.end());
    string subs[10];
    vector<pair<int,int>> order;
    for (int k = 0; k < 10; ++k) {
        Mask m = used;
        order.emplace_back(pack(pairs[p].options[k], m, need).size(), k);
    }
    sort(order.begin(), order.end());
    for (auto [cost,k] : order) {
        Pack opt = pairs[p].options[k];
        vector<Mask> seen;
        for (int iter = 0; iter < (greedy ? 1 : 18); ++iter) {
            if (iter) permute(opt);
            Mask m = used;
            Pack es = pack(opt, m, need);
            // A smaller pack can leave useful sites for several future splits.
            if (iter > 3 && es.size() > 1 && int(es.size()) < need) {
                permute(es);
                es.resize(1 + gen()%es.size());
                m = used;
                for (auto e : es) m.set(e.u).set(e.v);
            }
            if (find(seen.begin(), seen.end(), m) != seen.end()) continue;
            seen.push_back(m);
            string child = searchTree(need - int(es.size()), m, viable);
            if (!child.empty()) {
                subs[k] = "[" + emit(es) + "," + child + "]";
                break;
            }
            if (nodes > 5000) return "";
        }
        if (subs[k].empty()) return "";
    }
    string s = "[" + to_string(pairs[p].a) + ",[";
    for (int k = 0; k < 10; ++k) s += (k ? "," : "") + subs[k];
    return s + "]]";
}

string certificate(const string& w, char c, int target) {
    pairs.clear();
    Pack initial;
    vector<int> ids;
    for (int a = 1; a <= 273; ++a) {
        if (w[a] != c || w[546-a] != c) continue;
        initial.push_back({a,546-a});
        ids.push_back(pairs.size());
        pairs.push_back({a,{}});
        for (int x : {a,546-a}) for (char j = '0'; j <= '5'; ++j) if (j != c) {
            Pack es;
            if (2*x <= 545 && w[2*x] == j) es.push_back({2*x,2*x});
            if (x%2 == 0 && w[x/2] == j) es.push_back({x/2,x/2});
            for (int b = 545; b > x; --b)
                if (w[b] == j && w[b-x] == j) es.push_back({b,b-x});
            for (int b = 1; b < x-b; ++b)
                if (w[b] == j && w[x-b] == j) es.push_back({b,x-b});
            pairs.back().options.push_back(es);
        }
    }
    if (ids.empty()) return "";
    for (int t = -1; t < 600; ++t) {
        greedy = t < 0;
        gen.seed(t < 0 ? 0 : t);
        nodes = 0;
        int first = t%2 ? -1 : ids[(t/2)%ids.size()];
        string tree = searchTree(target - int(ids.size()), {}, ids, first);
        if (!tree.empty()) return "[" + emit(initial) + "," + tree + "]";
    }
    return "";
}

int main() {
    string w, result = "[";
    int index = 0;
    while (cin >> w) {
        if (w.size() != 545 || w.find_first_not_of(".012345") != string::npos) return 1;
        result += index++ ? ",[" : "[";
        for (char c = '0'; c <= '5'; ++c) {
            string cert = certificate(" " + w, c, 52);
            if (cert.empty()) cert = certificate(" " + w, c, 51);
            if (cert.empty()) {
                cerr << "Failed on word " << index << ", colour " << c << endl;
                return 1;
            }
            result += (c == '0' ? "" : ",") + cert;
        }
        result += "]";
    }
    if (index != 23) return 1;
    cout << result << "]\n";
}
