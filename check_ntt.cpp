// g++ -O3 -std=c++17 check_ntt.cpp -o check_ntt
// Verify ALL signed convolution coefficients, independently of GMP.
// Input is raw little-endian heights, then raw little-endian coefficients.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using i128 = __int128_t;
using u128 = __uint128_t;
using U = uint32_t;
using V = uint64_t;
static void check(bool ok, const std::string& what){
    if (!ok) throw std::runtime_error(what);
}

template<U P> struct Field {
    static U mul(U x, U y){ return V(x)*y%P; }
    static U add(U x, U y){ U s=x+y; return s<P?s:s-P; }
    static U sub(U x, U y){ return x>=y?x-y:x+P-y; }
    static U power(U x,U e){
        U y=1;
        for(;e;e>>=1, x=mul(x,x)) if(e&1) y=mul(x,y);
        return y;
    }
    static U mod(i128 z){
        auto r=z%P;
        return U(r<0?r+P:r);
    }
    static void test(U base, const std::vector<int64_t>& a, U len,
                     u128 energy, const char* path) {
        static_assert(P<(1U<<31));
        for (U t=2;t<=P/t;++t) check(P%t!=0,"composite modulus");
        check((P-1)%len==0, "invalid transform size");
        const U root=power(base,(P-1)/len);
        check(power(root,len/2)==P-1,"wrong order");
        std::vector<U> v(len), w(len/2);
        for(size_t j=0;j<a.size();j++) v[j]=mod(a[j]);
        // DIF evaluates in bit-reversed order. DIT consumes the same order.
        U z=root;
        for(U m=len;m>=2;m>>=1,z=mul(z,z)){
            const U h=m/2;
            w[0]=1;
            for(U j=1;j<h;++j) w[j]=mul(w[j-1],z);
            for(U k=0;k<len;k+=m) for(U j=0;j<h;j++){
                U x=v[k+j],y=v[k+j+h];
                v[k+j]=add(x,y);
                v[k+j+h]=mul(sub(x,y),w[j]);
            }
        }
        for(U& x:v) x=mul(x,x);
        for(U m=2;m<=len;m*=2){
            const U h=m/2, r=power(root,len-len/m);
            w[0]=1;
            for(U j=1;j<h;++j) w[j]=mul(w[j-1],r);
            for(U k=0;k<len;k+=m) for(U j=0;j<h;j++){
                U x=v[k+j],y=mul(v[k+j+h],w[j]);
                v[k+j]=add(x,y);
                v[k+j+h]=sub(x,y);
            }
        }
        const U inv=power(len,P-2);
        check(mul(inv,len)==1, "bad scale");
        std::ifstream in(path,std::ios::binary|std::ios::ate);
        const size_t n=2*a.size()-1;
        check(bool(in)&&in.tellg()==std::streamoff(n*16), "bad knot file length");
        in.seekg(0);
        std::vector<i128> buf(65536);
        for(size_t s=0;s<n;s+=buf.size()){
            const size_t count=std::min(buf.size(),n-s);
            check(bool(in.read(reinterpret_cast<char*>(buf.data()),count*16)),"short read");
            for(size_t j=0;j<count;j++){
                const i128 x=buf[j];
                if(x < -i128(energy) || x>i128(energy) || mod(x)!=mul(v[s+j],inv))
                    throw std::runtime_error("NTT mismatch at "+std::to_string(s+j));
            }
        }
        for(size_t k=n;k<len;k++) if(v[k]) throw std::runtime_error("nonzero padding");
        std::cout << "p="<<P<<" length="<<len<<" knots="<<n<<" mismatches=0\n"<<std::flush;
    }
};
int main(int argc, char**argv) try {
    check(argc==3,"usage: check_ntt heights.i64le knots.i128le");
    const unsigned one=1;
    check(*reinterpret_cast<const unsigned char*>(&one)==1,"little-endian host required");
    std::ifstream in(argv[1],std::ios::binary|std::ios::ate);
    check(bool(in),"missing heights");
    const std::streamoff bytes=in.tellg();
    check(bytes>0 && bytes%8==0 && bytes<=8LL*(1<<24),"bad heights length");
    std::vector<int64_t> a(bytes/8);
    in.seekg(0);
    check(bool(in.read(reinterpret_cast<char*>(a.data()),bytes)),"short heights");
    U len=2;
    while(len<2*a.size()-1) len*=2;
    constexpr U p=2113929217,q=2013265921,r=1811939329,t=1711276033;
    static_assert(p>q && q>r && r>t);
    constexpr u128 product=u128(p)*q*r*t;
    u128 energy=0;
    for(auto x:a){
        const u128 square=i128(x)*x;
        check(square<=product/2-energy, "energy too high for four primes");
        energy+=square;
    }
    Field<p>::test(5,a,len,energy,argv[2]);
    Field<q>::test(31,a,len,energy,argv[2]);
    Field<r>::test(13,a,len,energy,argv[2]);
    Field<t>::test(29,a,len,energy,argv[2]);
    return 0;
} catch (const std::exception& e){ std::cerr<<e.what()<<"\n";return 1; }
