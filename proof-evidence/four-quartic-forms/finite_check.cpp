#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
struct Case { int a,b,c,d,m; };
constexpr std::array<Case,8> families{{
    {1,1,1,1,5}, {1,2,4,1,5}, {2,1,1,1,5}, {6,1,1,1,5},
    {6,1,6,1,5}, {1,1,4,2,3}, {4,1,1,2,3}, {1,1,19,1,4900}
}};
Word fourth(Word n) { return n*n*n*n; }

std::vector<Word> generate(Word a, Word b, Word m, Word limit) {
    std::vector<Word> result;
    for (Word x=0; a*fourth(x)<=m*limit; ++x)
        for (Word y=0; a*fourth(x)+b*y*y<=m*limit; ++y) {
            Word value=a*fourth(x)+b*y*y;
            if (value%m==0) result.push_back(value/m);
        }
    return result;
}

void run(Case f, std::size_t limit) {
    auto left=generate(f.a,f.b,1,limit);
    auto right=generate(f.c,f.d,f.m,limit);
    const std::size_t blocks=(limit+64)/64;
    std::vector<Word> seen(blocks), twice(blocks), mask(blocks), repeated(blocks);
    for (auto v:right) {
        auto bit=Word{1}<<(v%64);
        repeated[v/64] |= mask[v/64] & bit;
        mask[v/64] |= bit;
    }
    std::vector<std::size_t> live(blocks);
    for (std::size_t i=0; i<blocks; ++i) live[i] = i;
    if (unsigned tail = (limit+1)%64; tail)
        twice.back() |= ~Word{0} << tail;
    std::sort(left.begin(),left.end());
    for (std::size_t i=0; i<left.size();) {
        auto a=left[i];
        auto end=std::upper_bound(left.begin()+i,left.end(),a);
        const bool multiple=end-(left.begin()+i)>1;
        i=end-left.begin();
        const unsigned offset=a%64;
        std::size_t remaining=0;
        for (auto k:live) {
            if (k<a/64) {
                live[remaining++]=k;
                continue;
            }
            const std::size_t j=k-a/64;
            Word rhs=mask[j]<<offset;
            Word pair=repeated[j]<<offset;
            if (offset && j) {
                rhs |= mask[j-1]>>(64-offset);
                pair |= repeated[j-1]>>(64-offset);
            }
            twice[k] |= (multiple?rhs:pair) | (seen[k]&rhs);
            seen[k] |= rhs;
            if (twice[k]!=~Word{0}) live[remaining++]=k;
        }
        live.resize(remaining);
    }
    std::size_t missing=0, singles=0;
    std::cout << "family " << f.a << ',' << f.b << ',' << f.c << ',' << f.d << ',' << f.m;
    for (std::size_t n=0; n<=limit; ++n) {
        Word bit=Word{1}<<(n%64);
        if (!(seen[n/64]&bit)) {
            if (missing<8) std::cout << " first missing " << n;
            ++missing;
        } else if (!(twice[n/64]&bit)) {
            if (singles<15) std::cout << " singleton " << n;
            ++singles;
        }
    }
    std::cout << " limit " << limit << " missing=" << missing << " unique=" << singles << std::endl;
}

int main(int argc,char** argv) {
    if (argc!=2) throw std::invalid_argument("usage: finite_check LIMIT");
    const std::size_t limit=std::stoull(argv[1]);
    if (limit<100 || limit>10000000) throw std::invalid_argument("unsupported limit");
    for (Case f:families) run(f,limit);
}
