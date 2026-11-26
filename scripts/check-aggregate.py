"""Exact real-root certificates for aggregated run polynomials. Python 3.8+.

Default checks cover every nonempty fixed-support family with length <= 101
or at most 41 distinct ranks, and every length-only polynomial through 101.
"""
import argparse
from collections import Counter
from math import comb

def length_row(length):
    """Return counts indexed by runs minus one, using the length-only recurrence."""
    if length < 1:
        raise ValueError('length must be positive')
    target = length-1
    # The recurrence for S_d(v) uses v and v+1 from shorter suffixes.
    rows = [[[1] for _ in range(target+1)]]
    for d in range(1,target+1):
        current = []
        for v in range(target-d+1):
            coeffs = [0]*(d+1)
            for a in range(1,min(d,v+2)+1):
                plain = comb(v+1,a)
                advance = comb(v+1,a-1)
                stay = comb(v,a-1)
                prev = rows[d-a]
                for k,value in enumerate(prev[v]):
                    coeffs[k] += plain*value
                    coeffs[k+1] += advance*prev[v+1][k]-stay*value
            current.append(coeffs)
        rows.append(current)
    p = rows[-1][0]
    assert not any(p[target//2+1:])
    return p[:target//2+1]


def add_block(previous, width, limit):
    end = min(limit, len(previous)-1+width+1)
    out = [[0]*(min(width,d//2)+1) for d in range(end+1)]
    weights = [comb(width,j) for j in range(width+1)]
    for d,row in enumerate(previous[:end+1]):
        for k,value in enumerate(row):
            if not value:
                continue
            out[d][k] += value
            if d<end:
                out[d+1][k] += value
            for j in range(1,min(width,end-d-1)+1):
                out[d+j+1][k+1] += weights[j]*value
    return out


def reduced(poly):
    lo,hi = 0,len(poly)
    while lo<hi and not poly[lo]:
        lo += 1
    while hi>lo and not poly[hi-1]:
        hi -= 1
    return poly[lo:hi]


def sign_at_negative(p,num,den):
    # Sign of den**degree * p(-num/den), by homogeneous Horner evaluation.
    value,scale = p[-1],den
    for c in reversed(p[:-1]):
        value = c*scale-num*value
        scale *= den
    return (value>0)-(value<0)


def certify(poly):
    p = reduced(poly)
    if not p or min(p)<=0:
        raise ArithmeticError("Empty or gapped positive support")
    deg = len(p)-1
    if deg<=1:
        return deg
    # Bounds only guide the mesh. The certificate is deg exact sign changes.
    exponents = [a.bit_length()-b.bit_length() for a,b in zip(p,p[1:])]
    if all(p[i]**2>4*p[i-1]*p[i+1] for i in range(1,deg)):
        # Try one rational witness per sign interval first.
        if all(sign_at_negative(p,2*p[i-1],p[i])==(-1)**i for i in range(1,deg)):
            return deg
    lo,hi = min(exponents)-2,max(exponents)+2
    for subdivisions in (1,2,4,8,16,32,64,128):
        changes,last = 0,1
        for exponent in range(lo,hi+1):
            num = 1<<max(0,exponent)
            den = subdivisions<<max(0,-exponent)
            for j in range(subdivisions,2*subdivisions):
                sign = sign_at_negative(p,num*j,den)
                if sign:
                    changes += sign!=last
                    last = sign
        changes += last!=(-1)**deg
        if changes==deg:
            return deg
    raise ArithmeticError(f"Grid did not certify all zeros of {p}")

def prepend_counts(limit):
    """Independent word recurrence. Standardize after removing the first letter."""
    counts = Counter({(0,0,0):1})
    states = {(1,1,True,0):1}
    for d in range(1,limit+1):
        nxt = Counter()
        for (h,first,unique_min,k),ways in states.items():
            counts[d,h,k] += ways
            for i in range(1,h+1):
                descent = i>=first
                if not descent or unique_min:
                    nxt[h,i,False,k+descent] += ways
            for i in range(1,h+2):
                descent = i>first
                if not descent or unique_min:
                    nxt[h+1,i,i==1,k+descent] += ways
        states = nxt
    return counts


def check(length, ranks):
    N,H = length-1,ranks-1
    raw = [[[1]]]
    totals = [[0]*(d//2+1) for d in range(N+1)]
    small = prepend_counts(min(N,12))
    families = roots = total_roots = 0
    for h in range(max(N,H)+1):
        limit = max(N,h*(h+3)//2) if h<=H else N
        if h:
            raw.append(add_block(raw[-1],h,limit))
        for d in range(h,min(limit,len(raw[h])-1)+1):
            p = [0]*(min(h,d//2)+1)
            for m,table in enumerate(raw):
                if d>=len(table):
                    continue
                weight = (-1)**(h-m)*comb(h,m)
                for k,v in enumerate(table[d]):
                    p[k] += weight*v
            roots += certify(p)
            for k,v in enumerate(p):
                supported = max(h,2*k)<=d<=h+k*h-k*(k-1)//2
                assert (v>0)==supported, (d,h,k)
            if d<=min(N,12):
                assert all(v==small[d,h,k] for k,v in enumerate(p))
            if d==5 and h in (2,5):
                assert p==({2:[0,0,1],5:[1,26,25]}[h])
            families += 1
            if d<=N:
                for k,v in enumerate(p):
                    totals[d][k] += v
    for p in totals:
        total_roots += certify(p)
    print(f'{families} nonempty fixed-support polynomials; {roots} negative roots certified.')
    print(f'{N+1} length-only polynomials; {total_roots} negative roots certified.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--length',type=int,default=101)
    parser.add_argument('--ranks',type=int,default=41)
    parser.add_argument('--row',type=int,help='compute just one length row, indexed by run count')
    args = parser.parse_args()
    if min(args.length,args.ranks)<1:
        parser.error('both bounds must be positive')
    if args.row is None:
        check(args.length,args.ranks)
    elif args.row<1:
        parser.error('--row requires a positive length')
    else:
        print(dict(enumerate(length_row(args.row),1)))
