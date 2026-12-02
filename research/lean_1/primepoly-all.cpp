#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using std::vector;
vector<uint64_t> f;
vector<int> best,active;
bool edge(int a,int b){if(a>b)std::swap(a,b);return f[b]-f[a]==f[b-a];}
void search(const vector<int>& input){
 if(active.size()+input.size()<10)return;
 vector<int> todo=input,ord,col;
 int color=0;
 while(!todo.empty()){
   ++color;
   vector<int> c,left;
   for(int v:todo){
     bool ok=true;
     for(int q:c)if(edge(v,q)){ok=false;break;}
     if(ok){c.push_back(v);ord.push_back(v);col.push_back(color);}
     else left.push_back(v);
   }
   todo.swap(left);
 }
 for(int z=(int)ord.size()-1;z>=0;--z){
   if(active.size()+col[z]<10)return;
   int v=ord[z];vector<int> next;
   for(int j=0;j<z;++j)if(edge(ord[j],v))next.push_back(ord[j]);
   active.push_back(v);
   if(active.size()==10){
     best=active;std::sort(best.begin(),best.end());
     std::cout<<"size "<<best.size()<<":";for(int u:best)std::cout<<" "<<u;std::cout<<std::endl;
   }
   if(active.size()<10)search(next);active.pop_back();
 }
}
int main(int argc,char**argv){
 int N=argc>1?std::atoi(argv[1]):30000;
 const uint64_t X=0x9fe8c63b47e21dc5ULL;
 vector<int> spf(N+1),weight(N+1);f.resize(N+1);
 for(int i=2;i<=N;i++)if(!spf[i])for(int j=i;j<=N;j+=i)if(!spf[j])spf[j]=i;
 weight[1]=1;f[1]=1;
 for(int n=2;n<=N;++n){
   int p=spf[n];
   f[n]=p==n?(p==2?X:1+f[p-1]):f[p]*f[n/p];
   weight[n]=p==n?(p==2?1:1+weight[p-1]):weight[p]*weight[n/p];
 }
 best={1};
 long long pools=0,all=0;
 for(int D=3;D<=N;D+=2){
    if(weight[D]<10)continue;
    vector<int> pool;
    for(int k=1;k<D;k++)if(edge(k,D))pool.push_back(k);
    if(pool.size()+1<10)continue;
    ++pools;all+=pool.size();
    active={D};search(pool);
 }
 std::cout<<"exhausted D<="<<N<<" max positive size "<<best.size()<<" tested pools "<<pools<<" candidate edges "<<all<<std::endl;
}

