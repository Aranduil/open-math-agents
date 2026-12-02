#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <numeric>
using N=uint64_t;
using Wide=__uint128_t;
N pw(N a,N b,N p){N r=1;for(;b;b>>=1,a=(Wide)a*a%p)if(b&1)r=(Wide)r*a%p;return r;}
bool prime(N n){
 if(n<2)return false;
 for(N p:{2,3,5,7,11,13,17,19,23,29,31,37})if(n%p==0)return n==p;
 N d=n-1;int s=0;while(!(d&1))d/=2,++s;
 for(N a:{2UL,325UL,9375UL,28178UL,450775UL,9780504UL,1795265022UL}){
   if(a%n==0)continue;N v=pw(a%n,d,n);if(v==1||v==n-1)continue;
   int t=1;while(t<s && v!=n-1){v=(Wide)v*v%n;++t;}
   if(v!=n-1)return false;
 }
 return true;
}
bool tryfamily(std::vector<N> diff,N B,int limit,N& answer){
 const int cap=12000,chunk=1<<20;
 std::vector<std::pair<int,int>> residues;
 for(int p=2;p<=cap;p++)if(prime(p)){
   std::vector<int> ex;
   for(auto d:diff)if((Wide)d*B%p)ex.push_back((p-pw((Wide)d*B%p,p-2,p))%p);
   std::sort(ex.begin(),ex.end());ex.erase(std::unique(ex.begin(),ex.end()),ex.end());
   for(int a:ex)residues.emplace_back(p,a);
 }
 std::vector<bool> ok(chunk);
 for(int base=0;base<limit;base+=chunk){
   int len=std::min(chunk,limit-base);std::fill(ok.begin(),ok.end(),true);
   for(auto [p,a]:residues)for(int u=(a+p-base%p)%p;u<len;u+=p)ok[u]=false;
   for(int u=0;u<len;u++)if(ok[u] && base+u>0){N T=B*(base+u);bool all=true;
     for(N d:diff)if((Wide)T*d+1>UINT64_MAX || !prime(T*d+1)){all=false;break;}
     if(all){answer=T;return true;}
   }
 }
 return false;
}
int main(int argc,char**argv){
 std::vector<N>A={0,3528,3612,3780,3786,3794,3798,3822,3829,3843,4431};
 for(int mode=0;mode<2;mode++)for(N B:{2,6,30,210,2310}){
   std::vector<N>ds;for(N q:A){N d=mode?A.back()-q:q;if(d)ds.push_back(d);}
   N t;
   if(tryfamily(ds,B,argc>1?std::atoi(argv[1]):10000000,t)){
     std::cout<<"mode "<<mode<<" T "<<t<<" positive slopes:";
     if(mode==0){for(N q:A)std::cout<<" "<<t*q+1;}
     else{for(N q:A)if(q)std::cout<<" "<<t*q;std::cout<<" "<<t*A.back()+1;}
     std::cout<<std::endl;return 0;
   }
 }
 std::cout<<"no tested prime extension"<<std::endl;
}

