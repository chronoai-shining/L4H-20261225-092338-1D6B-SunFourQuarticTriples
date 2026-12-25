from itertools import product

families = [(1,1,1,1,5), (1,2,4,1,5), (2,1,1,1,5), (6,1,1,1,5),
            (6,1,6,1,5), (1,1,4,2,3), (4,1,1,2,3), (1,1,19,1,4900)]

def cyclic_sum(first, second, modulus):
    universe = (1 << modulus)-1
    bits = sum(1 << x for x in first)
    result = 0
    for y in second:
        result |= ((bits << y) | (bits >> (modulus-y))) & universe
        if result == universe: break
    return result

def entries(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits ^= low

primes = [p for p in range(2,100) if all(p%d for d in range(2,int(p**.5)+1))]
moduli = sorted({*range(2,400), *(p**k for p in primes for k in range(2,15) if p**k <= 100000)})
for a,b,c,d,m in families:
    for modulus in moduli:
        factors = (m*a,m*b,c,d)
        residues = [{factor*pow(x, exponent, modulus)%modulus for x in range(modulus)}
                    for factor,exponent in zip(factors,(4,2,4,2))]
        l = cyclic_sum(*residues[:2], modulus)
        r = cyclic_sum(*residues[2:], modulus)
        covered = cyclic_sum(list(entries(l)), entries(r), modulus)
        missing = [x for x in range(modulus) if not (covered >> (m*x % modulus)) & 1]
        if missing: raise SystemExit(f'{(a,b,c,d,m)} fails mod {modulus} at {missing[:10]}')
    print(f'{(a,b,c,d,m)} no residue obstruction across {len(moduli)} moduli',flush=True)
