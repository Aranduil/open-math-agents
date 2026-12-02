#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <immintrin.h>
#include <iostream>
#include <limits>
#include <string>
#include <__msvc_int128.hpp>
using W=std::_Unsigned128;
static_assert(sizeof(W)==16);
using U=uint64_t;
struct Dig{unsigned d,p;};
static std::array<Dig,10000> lut;
static inline U addB(U a,U b){
 U x=a+0x0666666666666666ull;
 U y=x+b;U m=~(x^b^y)&0x1111111111111110ull;
 return y-((m>>2)|(m>>3));
}
static inline U stripB(U a){
 U x=a|(a>>1);x|=(x>>2);
 U nonzero=x&0x1111111111111111ull;
 return _pext_u64(a,nonzero*15);
}
static U packed(U a){U result=0;unsigned shift=0;while(a){result|=(a%10)<<shift;a/=10;shift+=4;}return result;}
static U unpack(U a){U r=0,place=1;while(a){r+=(a&15)*place;place*=10;a>>=4;}return r;}
static U strip64(U n){
 if(n<10000)return lut[n].d;
 U q=n/10000;auto t=lut[n-q*10000];return strip64(q)*t.p+t.d;
}
static W wide(W n){if((n>>64)==0)return strip64((U)n);W q=n/10000;auto t=lut[(U)(n-q*10000)];return wide(q)*t.p+t.d;}
static std::string dec(W n){if(n<10)return std::string(1,'0'+unsigned(n));return dec(n/10)+char('0'+unsigned(n%10));}
static W parse(const char*s){W n=0;while(*s){if(*s<'0'||*s>'9')std::exit(3);n=n*10+(*s++-'0');}return n;}
static void show(std::ostream& out,U n,W a,W b,W c,W d,const auto&t0){
 out<<"CHECK "<<n<<" "<<dec(a)<<" "<<dec(b)<<" "<<dec(c)<<" "<<dec(d)<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()<<std::endl;
}
int main(int argc,char**argv){
 if(argc!=9)return 2;
 U n=std::stoull(argv[1]),end=std::stoull(argv[2]);W A=parse(argv[3]),B=parse(argv[4]),C=parse(argv[5]),D=parse(argv[6]);
 std::ofstream out(argv[7]),ledger(argv[8],std::ios::binary);
 if(!out||!ledger||end<n)return 3;
 for(unsigned i=0;i<10000;i++){auto &v=lut[i];v={0,1};for(unsigned t=i;t;t/=10){unsigned d=t%10;if(d){v.d+=d*v.p;v.p*=10;}}}
 U rnd=279382942;
 for(unsigned k=0;k<2000000;k++){
  rnd=rnd*6364136223846793005ull+1;U a=rnd%2000000000000000ull;
  rnd=rnd*6364136223846793005ull+1;U b=rnd%2000000000000000ull;
  if(unpack(addB(packed(a),packed(b)))!=a+b || unpack(stripB(packed(a)))!=strip64(a))return 4;
 }
 auto t0=std::chrono::steady_clock::now();
 auto mark=[&](U n,W a,W b,W c,W d){
   std::array<W,4>s{a,b,c,d};ledger.write(reinterpret_cast<const char*>(&n),sizeof(n));
   ledger.write(reinterpret_cast<const char*>(s.data()),sizeof(s));
 };
 show(out,n,A,B,C,D,t0);
 auto marked=[](W a){return a%1000000==123456;};
 while(n<end){
  const U block=std::min<U>(end,n+1000000000ull);
  while(n<block){
   W ab=A+B,cd=C+D,sum=ab+cd;
   if(ab<A||cd<C||sum<ab){out<<"OVERFLOW"<<std::endl;return 5;}
   if(sum>=1000000000000000ull){
    if(marked(A))mark(n,A,B,C,D);
    W z=wide(sum);A=B;B=C;C=D;D=z;++n;
   }else{
    U a=packed(static_cast<U>(A)),b=packed(static_cast<U>(B)),c=packed(static_cast<U>(C)),d=packed(static_cast<U>(D)),s=packed(static_cast<U>(sum));
    U pair=addB(c,d), triple=addB(b,pair);
    while(n<block && s<0x1000000000000000ull){
     if((a&0xffffff)==0x123456)mark(n,unpack(a),unpack(b),unpack(c),unpack(d));
     U z=stripB(s);
     s=addB(triple,z);triple=addB(pair,z);pair=addB(d,z);
     a=b;b=c;c=d;d=z;++n;
    }
    A=unpack(a);B=unpack(b);C=unpack(c);D=unpack(d);
   }
  }
  show(out,n,A,B,C,D,t0);ledger.flush();if(!ledger||!out)return 6;
 }
 if(marked(A))mark(n,A,B,C,D);
 return 0;
}
