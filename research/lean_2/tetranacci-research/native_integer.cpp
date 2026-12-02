// Independent integer arithmetic audit of parallel, joined tetranacci trajectory intervals.
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
struct Digits { U value, scale; };
constexpr U G = 100000;
static std::array<Digits,G> table;
static inline U strip(U n) {
    U q=n/G;
    auto lo=table[n-q*G];
    if (q<G) return table[q].value*lo.scale+lo.value;
    U h=n/(G*G);
    auto mid=table[q-h*G];
    U high=h<G ? table[h].value : strip(h);
    return (high*mid.scale+mid.value)*lo.scale+lo.value;
}
#include <__msvc_int128.hpp>
using W=std::_Unsigned128;
static_assert(sizeof(W)==16);
template<class T> static bool checked_add(T a,T b,T *out) {
    *out=a+b;
    return *out<a;
}
using Tuple = std::array<U,4>;
using WideTuple = std::array<W,4>;
using Record = std::array<U,9>;
static_assert(sizeof(Record)==72);
static W stripped_wide(W n) {
    if ((n>>64)==0) return strip(U(n));
    W q=n/G;
    auto lo=table[U(n-q*G)];
    return stripped_wide(q)*lo.scale+lo.value;
}
static W parse(const std::string &word) {
    W value=0;
    for (char c:word) {
        if (c<'0'||c>'9'||value>(~W(0)-W(c-'0'))/10) throw std::runtime_error("invalid input integer");
        value=value*10+W(c-'0');
    }
    return value;
}
struct Stream {
    U index, end, raw=0, count=0;
    Tuple current{};
    WideTuple full{},expected{};
    W sum=0;
    bool wide=false;
    std::vector<Record> marks;
};
template<class Arr>
static void verify_marker(Stream &s,const Arr &values) {
    if (s.count>=s.marks.size()) throw std::runtime_error("unrecorded marker");
    auto &record=s.marks[s.count++];
    if (record[0]!=s.index) throw std::runtime_error("marker index mismatch");
    for (unsigned k=0;k<4;++k)
        if ((W(record[2+2*k])<<64|W(record[1+2*k]))!=values[k])
            throw std::runtime_error("full marker quartet mismatch");
}
static void narrow(Stream &s) {
    if ((s.sum>>64)==0) {
        s.wide=false;
        for (unsigned k=0;k<4;++k) s.current[k]=U(s.full[k]);
        s.raw=U(s.sum);
    }
}
static void advance_wide(Stream &s) {
    if (s.full[0]%1000000==123456) verify_marker(s,s.full);
    W z=stripped_wide(s.sum),base=s.sum-s.full[0];
    s.full={s.full[1],s.full[2],s.full[3],z};
    if (checked_add(base,z,&s.sum)) throw std::runtime_error("128-bit range exceeded");
    narrow(s);++s.index;
}
static inline void advance(Stream &s) {
    if (s.wide) {advance_wide(s);return;}
    if (s.current[0]%1000000==123456) verify_marker(s,s.current);
    U z=strip(s.raw);
    U base=s.raw-s.current[0];
    s.current={s.current[1],s.current[2],s.current[3],z};
    if (checked_add(base,z,&s.raw)) {
        s.wide=true;s.sum=W(base)+z;
        for (unsigned k=0;k<4;++k) s.full[k]=s.current[k];
    }
    ++s.index;
}
int main(int argc,char **argv) {
    if (argc!=3) return 2;
    std::ifstream jobs(argv[1]),ledger(argv[2],std::ios::binary);
    if (!jobs || !ledger) throw std::runtime_error("unreadable manifest or ledger");
    for (U i=0;i<G;++i) {
        Digits v{0,1};
        for (U n=i;n;n/=10) if (U d=n%10) {v.value+=d*v.scale;v.scale*=10;}
        table[i]=v;
    }
    constexpr unsigned lanes=8;
    std::array<Stream,lanes> streams;
    unsigned used=0;
    U length=~U(0),total_marks=0,steps=0;
    while (used<lanes) {
        auto &s=streams[used];
        U offset, records;
        if (!(jobs>>s.index>>s.end)) break;
        for (W &v:s.full) { std::string word;jobs>>word;v=parse(word); }
        for (W &v:s.expected) { std::string word;jobs>>word;v=parse(word); }
        if (!(jobs>>offset>>records) || s.end<=s.index || records>100000) throw std::runtime_error("bad manifest");
        s.wide=true;s.sum=0;
        for (W v:s.full) if (checked_add(v,s.sum,&s.sum)) throw std::runtime_error("initial overflow");
        narrow(s);
        s.marks.resize(records);
        ledger.seekg(offset*72);
        ledger.read(reinterpret_cast<char*>(s.marks.data()),records*72);
        if (!ledger) throw std::runtime_error("short ledger");
        length=std::min(length,s.end-s.index);
        total_marks+=records;
        steps+=s.end-s.index;
        ++used;
    }
    if (!used) return 3;
    if (used==lanes) {
        for (U i=0;i<length;++i) {
            for (unsigned k=0;k<lanes;++k) advance(streams[k]);
        }
    }
    for (unsigned k=0;k<used;++k) {
        auto &s=streams[k];
        while (s.index<s.end) advance(s);
        if (!s.wide) for (unsigned j=0;j<4;++j) s.full[j]=s.current[j];
        if (s.full!=s.expected || s.count!=s.marks.size()) throw std::runtime_error("endpoint or marker count mismatch");
    }
    std::cout<<"MATCH "<<steps<<" "<<total_marks<<"\n";
}