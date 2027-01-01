// g++ -std=c++17 -O3 signed_square.cpp -lgmp -o signed_square
// Usage: signed_square heights.i64le [knots.i128le]
// Raw input and optional output are two's-complement little endian.
// A single exact integer square recovers every signed convolution knot.
#include <gmp.h>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
#include <algorithm>
#include <stdexcept>
using i128 = __int128_t;
using u128 = __uint128_t;
static std::string dec(i128 v){
    if (v < 0) return "-" + dec(-v);
    std::string s;
    do {s += char('0' + v%10); v/=10;} while(v);
    std::reverse(s.begin(),s.end());
    return s;
}
static void require(bool ok, const char* msg){
    if (!ok) throw std::runtime_error(msg);
}
int main(int argc,char**argv) try {
    require(argc==2 || argc==3,"use: signed_square heights.i64le [knots.i128le]");
    const unsigned test=1;
    require(*reinterpret_cast<const unsigned char*>(&test)==1,"little-endian host required");
    std::ifstream f(argv[1],std::ios::binary|std::ios::ate);
    require(bool(f),"cannot open input");
    const std::streamoff len=f.tellg();
    require(len>0 && len%8==0 && len<=8LL*40000000,"invalid input size");
    const size_t n=len/8;
    f.seekg(0);
    std::vector<int64_t> a(n);
    require(bool(f.read(reinterpret_cast<char*>(a.data()),len)),"short input");
    constexpr u128 limit=u128(1)<<127;
    i128 mass=0;
    u128 energy=0;
    int sign=0;
    for(int64_t x:a) {
        mass+=x;
        if (x) sign=x>0?1:-1;
        const u128 q=i128(x)*x;
        require(q < limit-energy,"energy too large for signed 128-bit coefficients");
        energy+=q;
    }
    require(mass!=0,"zero mass");
    // For every k, |sum_i a[i] a[k-i]| <= sum_i a[i]^2 by Cauchy.
    // Choose the global sign so the leading coefficient is positive.
    // Encode sum_i sign*a[i]*B^i, B=2^128, with a one-bit borrow.
    std::vector<u128> v(n);
    int borrow=0;
    for (size_t i=0;i<n;i++){
        i128 x=sign*i128(a[i])-borrow;
        v[i]=u128(x);
        borrow=x<0;
    }
    require(!borrow,"unexpected final borrow");
    mpz_t b,p;
    mpz_inits(b,p,nullptr);
    mpz_import(b,n,-1,16,-1,0,v.data());
    std::vector<u128>().swap(v);
    mpz_mul(p,b,b);
    mpz_clear(b);
    const size_t m=2*n-1;
    require(mpz_sizeinbase(p,2)<=128*m,"product too large");
    v.resize(m);
    size_t blocks=0;
    mpz_export(v.data(),&blocks,-1,16,-1,0,p);
    mpz_clear(p);
    i128 mx=0, mn=0, second=-1, best=-1;
    size_t where=0, hi=0, lo=0, ties=0;
    // The residue in a block is the actual coefficient minus the
    // incoming borrow, reduced modulo B. The energy bound makes its
    // signed representative unambiguous even at the negative boundary.
    for (size_t k=0;k<m;k++){
        i128 raw=i128(v[k]);
        const i128 x=raw+borrow;
        borrow=raw<0;
        require(x>=-i128(energy) && x<=i128(energy),"coefficient out of range");
        v[k]=u128(x);
        if(x>mx || !k){mx=x; hi=k;}
        if(x<mn || !k){mn=x; lo=k;}
        const i128 t=x<0?-x:x;
        if(t>best){second=best;best=t;where=k;ties=1;}
        else if (t==best){ties++;}
        else if(t>second){second=t;}
    }
    require(!borrow,"bad high coefficient");
    for(size_t k : {size_t(0),n-1,m-1,hi,lo,where}){
        i128 sum=0;
        for(size_t i=k>=n?k-n+1:0;i<n && i<=k;i++)sum+=i128(a[i])*a[k-i];
        require(u128(sum)==v[k],"failed direct coefficient check");
    }
    if (argc==3){
        std::ofstream out(argv[2],std::ios::binary);
        out.write(reinterpret_cast<const char*>(v.data()),16*m);
        out.close();
        require(bool(out),"cannot write output");
    }
    std::cout<<"{\"n\":"<<n<<",\"knots\":"<<m<<",\"sum\":"<<dec(mass)<<",\"energy\":"<<dec(energy)
             <<",\"absmax\":"<<dec(best)<<",\"index\":"<<where<<",\"multiplicity\":"<<ties
             <<",\"second\":"<<dec(second)<<",\"max\":"<<dec(mx)<<",\"argmax\":"<<hi
             <<",\"min\":"<<dec(mn)<<",\"argmin\":"<<lo<<"}\n";
    return 0;
} catch(const std::exception& e){ std::cerr<<e.what()<<"\n";return 1; }
