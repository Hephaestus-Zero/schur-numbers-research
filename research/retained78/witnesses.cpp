// Reconstruct reserve witnesses for the explicit retained grids. Compile with
// the sibling audit directory on the include path; costs78.cpp and grid78.cpp
// are the original research programs, not part of the Lean trusted base.
#define COSTS78_DRIVER
#include "costs78.cpp"
#include <set>

using Hyper=vector<W>;
W findWitness(W v,const Hyper& h,int target){
 if(wt(v)<target)return 0;
 W pack=0,pick=0;
 int left=wt(v)-target;
 for(auto u:h)if((v&u)==u&&!(pack&u)){
  pick=u;pack|=u;
  if(--left<0)return 0;
 }
 if(!pick)return v;
 for(;pick;pick&=pick-1){
  W w=findWitness(v^(pick&-pick),h,target);
  if(w)return w;
 }
 return 0;
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 ifstream in(argv[1]);
 set<U> masks[3];
 U c,e,d[3];int rows=0;
 while(in>>c>>e>>d[0]>>d[1]>>d[2]){
  masks[0].insert(c);masks[1].insert(e);
  for(auto x:d)masks[2].insert(x);
  rows++;
 }
 if(!in.eof())return 2;
 force_labels(2);
 U core=fixedPairs|(split^one(26));
 initTri(core|one(36));
 for(int k=0;k<3;k++)for(U m:masks[k]){
  int t;
  if(k==0){cmask=core|m;t=internalC(m);}
  else t=largest(lift(m)|(k==1?point(26):0),0);
  W v=k==0?lift(m|core):lift(m)|(k==1?point(26):0);
  U distances=m|(k==0?core:(k==1?one(26):0));
  Hyper h;
  if(k==0)for(int x=1;x<78;x++)if(v&point(x))
   for(int y=x+1;y<78;y++)if((v&point(y))&&(distances&one(fold(y-x))))
    h.push_back(point(x)|point(y));
  for(int x=0;x<78;x++)for(auto [y,z]:triples[x])
   if(x<y&&y<z){W u=point(x)|point(y)|point(z);if((v&u)==u)h.push_back(u);}
  W w=findWitness(v,h,t);
  if(!w||wt(w)<t){cerr<<"no witness "<<k<<" "<<m<<" "<<t<<endl;return 3;}
  cout<<k<<" "<<m<<" "<<t<<" "<<U(w)<<" "<<U(w>>64)<<endl;
 }
 cerr<<"rows "<<rows<<" masks "<<masks[0].size()<<" "<<masks[1].size()<<" "<<masks[2].size()<<endl;
}
