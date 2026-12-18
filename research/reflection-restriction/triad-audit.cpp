// Independent arithmetic audit. Enumerate restricted-growth words and
// try all 16 choices of orientation directly on each four-site word.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <map>
#include <string>

using namespace std;
int g[15];
array<array<long long,7>,7> counts{};
map<string,long long> profiles;

bool choose_word(int u) {
    for(int signs=0; signs<16; ++signs) {
        int w[5]{};
        bool allowed=true;
        for(int j=1; j<=4; ++j) {
            int r=u*j%14;
            assert(r);
            w[j]=g[(signs>>(j-1))&1 ? 14-r : r];
            if(w[j]==g[14]) {
                allowed=false;
                break;
            }
            for(int i=1; 2*i<=j; ++i)
                if(w[i]==w[j] && w[j-i]==w[j]) allowed=false;
            if(!allowed) break;
        }
        if(allowed) return true;
    }
    return false;
}

map<int,int> good_sets;
int misses=0;
vector<array<int,8>> subsets;

bool clique8() {
    for(int choice=0;choice<64;++choice) {
        int colour[14]{};
        bool valid=true;
        for(int d=1;d<=7;d++) {
            bool second=(choice>>(d-1))&1;
            if(second && g[d]==g[14-d]) {valid=false;break;}
            int c=g[second?14-d:d];
            if(c==g[14]) {valid=false;break;}
            colour[d]=colour[14-d]=c;
        }
        if(!valid)continue;
        for(const auto& I:subsets) {
            bool good=true;
            int checked=0;
            for(int i=0;i<8 && good;i++)
                for(int j=i+1;j<8 && good;j++)
                    for(int k=j+1;k<8;k++) {
                        int a=colour[I[j]-I[i]];
                        int b=colour[I[k]-I[i]];
                        int c=colour[I[k]-I[j]];
                        ++checked;
                        if(a==b && b==c){good=false;break;}
                    }
            if(good) {
                assert(checked==56);
                int mask=0;
                for(int v:I)mask|=1<<v;
                // The first witness projects to an arithmetic progression in Z/7.
                bool progression=false;
                for(int start=0;start<7;start++)for(int step=1;step<=3;step++){
                    int shape=0;
                    for(int j=0;j<4;j++)shape|=129<<((start+j*step)%7);
                    if(shape==mask)progression=true;
                }
                assert(progression);
                ++good_sets[mask];
                return true;
            }
        }
    }
    return false;
}

void visit(int n,int classes) {
    if(n>14) {
        int first=0;
        for(int u=1; u<=6; ++u)
            if(choose_word(u)) {first=u;break;}
        ++counts[classes][first];
        if(!first) {
            string profile;
            for(int j=1; j<=7; ++j) {
                int size=(g[j]!=g[14])+(g[14-j]!=g[14] && g[14-j]!=g[j]);
                assert(size>0);
                profile+=char('0'+size);
            }
            ++profiles[profile];
            if(!clique8())++misses;
        }
        return;
    }
    for(int c=1; c<=min(6,classes+1); ++c) {
        bool ok=true;
        for(int x=1; x<n; ++x)
            if(g[x]==c && g[n-x]==c) {ok=false; break;}
        if(ok) {
            g[n]=c;
            visit(n+1,max(c,classes));
        }
    }
}

int main() {
    for(int s=0;s<(1<<14);s++)if(__builtin_popcount(s)==8){
        array<int,8> a{};
        int j=0;
        for(int i=0;i<14;i++)if(s>>i&1)a[j++]=i;
        subsets.push_back(a);
    }
    assert(subsets.size()==3003);
    visit(1,0);
    cout<<"classes total survivors first_u1 first_u2 first_u3 first_u4 first_u5 first_u6\n";
    for(int k=1; k<=6; ++k) {
        long long total=0;
        for(auto v:counts[k]) total+=v;
        if(!total)continue;
        cout<<k<<" "<<total;
        for(auto v:counts[k]) cout<<" "<<v;
        cout<<"\n";
    }
    int total=0;
    for(auto& [s,count]:good_sets)total+=count;
    assert(total==1030 && misses==0);
    cout<<"K8 hits "<<total<<" misses "<<misses<<" distinct first sets "<<good_sets.size()<<"\n";
    for(auto& [s,count]:good_sets)cout<<"mask "<<s<<" count "<<count<<"\n";
    for(auto& [s,count]:profiles)cout<<s<<" "<<count<<"\n";
}
