#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <__msvc_int128.hpp>
using W=std::_Unsigned128;
static_assert(sizeof(W)==16);
template<class T> static bool checked_add(T a,T b,T *out) {
    *out=a+b;
    return *out<a;
}
using U=uint64_t;
struct DigitChunk{unsigned val,place;};
#ifndef GROUP
#define GROUP 100000ull
#endif
static constexpr U G=GROUP,G2=G*G;
static std::array<DigitChunk,G> lut;
static inline U combine(U u,DigitChunk d){return u*d.place+d.val;}
static inline U stripped(U n){
 U q=n/G,lo=n-q*G;
 if(q<G)return combine(lut[q].val,lut[lo]);
 U h=n/G2,m=q-h*G;
 return h<G?combine(combine(lut[h].val,lut[m]),lut[lo]):
   combine(combine(stripped(h),lut[m]),lut[lo]);
}
static W wide(W n){if((n>>64)==0)return stripped((U)n);W q=n/G;auto t=lut[(U)(n-q*G)];return wide(q)*t.place+t.val;}
static std::string dec(W n){if(n<10)return std::string(1,'0'+unsigned(n));return dec(n/10)+char('0'+unsigned(n%10));}
static W parse(const char*s){W n=0;while(*s){if(*s<'0'||*s>'9')std::exit(3);n=n*10+(*s++-'0');}return n;}
static void stateAt(std::ostream& out,U n,W a,W b,W c,W d,const auto&t0){
 out<<"CHECK "<<n<<" "<<dec(a)<<" "<<dec(b)<<" "<<dec(c)<<" "<<dec(d)<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()<<std::endl;
}
int main(int argc,char**argv){
 if(argc!=9)return 2;
 U n=std::stoull(argv[1]),end=std::stoull(argv[2]);W A=parse(argv[3]),B=parse(argv[4]),C=parse(argv[5]),D=parse(argv[6]);
 std::ofstream out(argv[7]),ledger(argv[8],std::ios::binary);
 if(!out||!ledger||end<n)return 3;
 for(unsigned i=0;i<G;i++){auto &v=lut[i];v={0,1};for(unsigned t=i;t;t/=10){unsigned d=t%10;if(d){v.val+=d*v.place;v.place*=10;}}}
 for(U i=0;i<1000000;i++){
   U t=0;for(char c:std::to_string(i))if(c!='0')t=t*10+c-'0';
   if(stripped(i)!=t)return 4;
 }
 auto t0=std::chrono::steady_clock::now();
 auto mark=[&](U n,W a,W b,W c,W d){
   std::array<W,4>s{a,b,c,d};ledger.write(reinterpret_cast<const char*>(&n),sizeof(n));
   ledger.write(reinterpret_cast<const char*>(s.data()),sizeof(s));
 };
 auto sample=[](U a,U c){return ((a^(c>>17))&1048575)==39071;};
 stateAt(out,n,A,B,C,D,t0);
 while(n<end){
   const U block=std::min<U>(end,n+1000000000ull);
   while(n<block){
    W ab=A+B,cd=C+D,sum=ab+cd;
    if(ab<A||cd<C||sum<ab){out<<"OVERFLOW"<<std::endl;return 5;}
    if(sum>std::numeric_limits<U>::max()){
     if(sample((U)A,(U)C))mark(n,A,B,C,D);
     W z=wide(sum);A=B;B=C;C=D;D=z;++n;
    }else{
     U a=static_cast<U>(A),b=static_cast<U>(B),c=static_cast<U>(C),d=static_cast<U>(D),s=static_cast<U>(sum);
     while(n<block){
       if(sample(a,c))mark(n,a,b,c,d);
       U v=stripped(s), base=s-a;
       a=b;b=c;c=d;d=v;++n;
       if(checked_add(base,v,&s))break;
     }
     A=a;B=b;C=c;D=d;
    }
   }
   stateAt(out,n,A,B,C,D,t0);ledger.flush();
 }
 if(sample((U)A,(U)C))mark(n,A,B,C,D);
 return 0;
}
