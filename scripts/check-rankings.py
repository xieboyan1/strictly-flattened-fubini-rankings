"""Without arguments run the checks. Example: python check-rankings.py 1 2 3 4 1 1 1 1 --runs 5"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

@lru_cache(maxsize=4)
def pascal_rows(h):
    rows = [[1]]
    for n in range(1,h+1):
        prev = rows[-1]
        rows.append([1]+[a+b for a,b in zip(prev,prev[1:])]+[1])
    return rows

def run_polynomial(content, max_runs=None):
    """Entry k counts rankings with k+1 runs. An optional cutoff discards higher terms."""
    if not content or any(a<1 for a in content):
        raise ValueError("Reduced content must be a nonempty sequence of positive multiplicities")
    if max_runs is not None and max_runs<1:
        raise ValueError("The run cutoff must be positive")
    h = len(content)-1
    if any(a>i+1 for i,a in enumerate(content)):
        return [0]
    limit = h+1 if max_runs is None else min(h+1,max_runs)
    pascal = pascal_rows(h+1)
    def binomial(n,k):
        return pascal[n][k] if 0<=k<=n else 0
    row = [[1] for _ in range(h+1)]
    for i in range(h,0,-1):
        a = content[i]
        next_row = []
        for b in range(i):
            left, right = row[b], row[b+1]
            keep = binomial(b+1,a)
            gain = binomial(b+1,a-1)
            loss = binomial(b,a-1)
            coeffs = [0]*min(limit,len(left)+1)
            for k,value in enumerate(left):
                coeffs[k] += keep*value
                if k+1 < len(coeffs):
                    coeffs[k+1] += gain*right[k]-loss*value
            next_row.append(coeffs)
        row = next_row
    result = row[0]
    while len(result)>1 and result[-1]==0:
        result.pop()
    return result

def count_by_block_choices(content):
    """Independent forward enumeration by total blocks and nonempty prefixes."""
    states = Counter({(0,0):1})
    for a in content[1:]:
        nxt = Counter()
        for (b,c),ways in states.items():
            for terminal in (0,1):
                total = b+terminal
                copies = a-terminal
                for new in range(max(0,copies-c),min(copies,total-c)+1):
                    weight = comb(total-c,new)*comb(c,copies-new)
                    nxt[total,c+new] += weight*ways
        states = nxt
    result = Counter()
    for (_,c),ways in states.items():
        result[c] += ways
    return result

def product_counts(m, limit):
    # Product P_m, truncated by tail length.
    rows = Counter({(0, 0): 1})
    for i in range(1, m+1):
        nxt = rows.copy()
        for (d, r), v in rows.items():
            for a in range(min(i, limit-d-1)+1):
                nxt[d+a+1, r+int(a > 0)] += v*comb(i, a)
        rows = nxt
    return rows

def word_counts(m, limit):
    # Append letters on [m] after an initial zero. Track last letter and run head.
    states = Counter({(0, 0, 0): 1})
    rows = Counter({(0, 0): 1})
    for d in range(1, limit+1):
        nxt = Counter()
        for (last, head, r), ways in states.items():
            for a in range(1, m+1):
                if last < a:
                    nxt[a, head, r] += ways
                elif head < a:
                    nxt[a, a, r+1] += ways
        states = nxt
        for (_, _, r), ways in states.items():
            rows[d, r] += ways
    return rows

def all_packed(n):
    if not n:
        yield ()
        return
    for w in all_packed(n-1):
        h = max(w, default=-1)+1
        for i in range(h):
            yield w+(i,)
        for i in range(h+1):
            yield tuple(x+int(x >= i) for x in w)+(i,)

def content_total(content):
    if content[0] != 1:
        return 0
    h = len(content)-1
    total = 0
    for size in range(h+1):
        for terminals in combinations(range(1, h+1), size):
            ways = 1
            for i, a in enumerate(content[1:], 1):
                ways *= choose(sum(y <= i for y in terminals), a-int(i in terminals))
            total += ways
    return total

def compositions(n):
    if n == 0:
        yield ()
    else:
        for a in range(1,n+1):
            for tail in compositions(n-a):
                yield (a,)+tail

def content_bounds(content):
    # Earlier dynamic program, retained for an independent endpoint check.
    states = {0: 0}
    for a in content[1:]:
        nxt = {}
        for b, occupied in states.items():
            for terminal in (0, 1):
                eligible = b+terminal
                copies = a-terminal
                if copies <= eligible:
                    count = min(eligible, occupied+copies)
                    nxt[eligible] = max(nxt.get(eligible, -1), count)
        states = nxt
    return (max(content), 1+max(states.values())) if content[0] == 1 and states else None

def run_interval(content):
    """Endpoints for a positive reduced content, or None if inadmissible."""
    if not content or any(not 1 <= a <= i+1 for i,a in enumerate(content)):
        return None
    active_limit = len(content)-1
    suffix = 0
    for i in range(len(content)-1,0,-1):
        suffix += content[i]
        active_limit = min(active_limit, i-1+suffix//2)
    return max(content), 1+active_limit

def packed_witness(content, runs):
    """Construct a zero-based strictly flattened packed word with the given run count."""
    endpoints = run_interval(content)
    if endpoints is None or not endpoints[0] <= runs <= endpoints[1]:
        raise ValueError("Unattainable content or run count")
    h = len(content)-1
    if runs == endpoints[0]:
        prefixes = [set() for y in range(h+1)]
        for i in range(1,h+1):
            for y in range(1,content[i]):
                prefixes[y].add(i)
    else:
        k = runs-1
        prefixes = [set() for y in range(k+1)]
        free = [0]+[content[i]-int(i<=k) for i in range(1,h+1)]
        for y in range(k,0,-1):
            letter = next(i for i in range(y,h+1) if free[i])
            prefixes[y].add(letter)
            free[letter] -= 1
        for i in range(1,h+1):
            eligible = [y for y in range(1,min(i,k)+1) if i not in prefixes[y]]
            assert len(eligible) >= free[i]
            for y in eligible[:free[i]]:
                prefixes[y].add(i)
    word = [0]
    for y in range(1,len(prefixes)):
        word.extend(sorted(prefixes[y]))
        word.append(y)
    return tuple(word)

def check_interval_constructions():
    profiles = witnesses = 0
    for h in range(8):
        for tail in product(*(range(1,i+2) for i in range(1,h+1))):
            content = (1,)+tail
            low, high = run_interval(content)
            assert (low,high) == content_bounds(content)
            poly = run_polynomial(content)
            ref = count_by_block_choices(content)
            assert poly == [ref[k] for k in range(high)]
            degree = len(poly)-1
            for k in range(1,degree):
                # Newton's inequalities with the binomial normalization cleared.
                lhs = poly[k]**2*k*(degree-k)
                rhs = poly[k-1]*poly[k+1]*(k+1)*(degree-k+1)
                assert lhs >= rhs, (content,k)
            profiles += 1
            for r in range(low,high+1):
                w = packed_witness(content,r)
                assert Counter(w) == Counter(dict(enumerate(content)))
                heads = [w[0]]+[b for a,b in zip(w,w[1:]) if a>=b]
                assert len(heads)==r and all(a<b for a,b in zip(heads,heads[1:]))
                witnesses += 1
    print(f'All {profiles} admissible contents with at most eight ranks checked; {witnesses} witnesses validated.')

def fiber_counts(n):
    counts, by_content = Counter(), Counter()
    for pi in permutations(range(n)):
        heads = [pi[0]]+[b for a,b in zip(pi,pi[1:]) if a>b]
        if heads != sorted(heads):
            continue
        pos = {a:i for i,a in enumerate(pi)}
        boundaries = range(1,n)
        allowed = [a for a in boundaries if pos[a-1] > pos[a]]
        inv_descents = len(allowed)
        for merges in range(inv_descents+1):
            counts[len(heads)-1,n-1-merges] += comb(inv_descents,merges)
            for merged in combinations(allowed,merges):
                cuts = [0]+[a for a in boundaries if a not in merged]+[n]
                content = tuple(b-a for a,b in zip(cuts,cuts[1:]))
                by_content[content,len(heads)] += 1
    return counts, by_content

def check_two_sided(fixed):
    for d in range(9):
        stats = Counter()
        for w in permutations(range(d)):
            bottoms = [i+1 for i in range(d-1) if w[i]>w[i+1]]
            if any(any(z<w[i] for z in w[i+1:]) for i in bottoms):
                continue
            pos = {v:i for i,v in enumerate(w)}
            b = sum(pos[v]>pos[v+1] for v in range(d-1))
            stats[len(bottoms),b] += 1
        for m, poly in enumerate(fixed):
            for r in range(d+1):
                value = sum(count*choose(m+b,d) for (s,b),count in stats.items() if s==r)
                assert poly[d,r] == value, (d,m,r)

def main():
    limit = 17
    fixed = [product_counts(m, limit) for m in range(limit+1)]
    for m, p in enumerate(fixed):
        assert p == word_counts(m, limit), m
    check_two_sided(fixed)
    def packed(d, r, h):
        return sum((-1)**(h-m)*comb(h,m)*fixed[m][d,r] for m in range(h+1))
    for n in range(1,9):
        contents, joint, by_content, bounds = Counter(), Counter(), Counter(), {}
        nwords = 0
        for w in all_packed(n):
            nwords += 1
            starts = (w[0],)+tuple(y for x,y in zip(w,w[1:]) if x >= y)
            if any(x >= y for x,y in zip(starts,starts[1:])):
                continue
            h = max(w)
            content = tuple(w.count(i) for i in range(h+1))
            contents[content] += 1
            r = len(starts)
            by_content[content,r] += 1
            low, high = bounds.get(content, (r,r))
            bounds[content] = (min(low,r),max(high,r))
            joint[len(starts)-1, h] += 1
        for a in compositions(n):
            assert contents[a] == content_total(a), (n,a)
            assert bounds.get(a) == content_bounds(a), (n,a)
            interval = run_interval(a)
            observed = {r for r in range(1,n+1) if by_content[a,r]}
            expected = set(range(interval[0],interval[1]+1)) if interval else set()
            assert observed == expected, (n,a)
            poly = run_polynomial(a)
            for r in range(1,n+1):
                coef = poly[r-1] if r<=len(poly) else 0
                assert coef == by_content[a,r], (n,a,r)
                clipped = run_polynomial(a,r)
                assert coef == (clipped[r-1] if r<=len(clipped) else 0)
        assert fiber_counts(n) == (joint, by_content), n
        for r in range(n):
            for h in range(n):
                assert joint[r,h] == packed(n-1,r,h), (n,r,h)
        print(f'n={n}: {nwords} packed words, {sum(joint.values())} strictly flat')
    # Polynomial of internal descents, in ascending degree.
    euler = [1]
    for j in range(1,9):
        for h in range(2*j+1):
            expected = sum(v*choose(i+1,h-(2*j-1-i)) for i,v in enumerate(euler))
            assert expected == packed(2*j,j,h), (j,h)
        nxt = [0]*(len(euler)+1)
        for i,v in enumerate(euler):
            nxt[i] += (i+1)*v
            nxt[i+1] += (2*j-i)*v
        euler = nxt
    print('All fixed-alphabet coefficients through suffix length 17 checked for m=0,...,17.')
    print('Two-sided descent transform checked through suffix length 8; fixed-content fibers through word length 8.')
    print('All odd maximal-run support polynomials through length 17 checked.')
    check_interval_constructions()

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('content',type=int,nargs='*',help='positive multiplicities in increasing order of rank')
    parser.add_argument('--runs',type=int,help='return only the count for this number of runs')
    args = parser.parse_args()
    if not args.content:
        if args.runs is not None:
            parser.error('--runs requires a content')
        main()
    else:
        try:
            values = run_polynomial(args.content,args.runs)
        except ValueError as err:
            parser.error(str(err))
        if args.runs is None:
            print(dict((k+1,v) for k,v in enumerate(values) if v))
        else:
            print(values[args.runs-1] if args.runs<=len(values) else 0)
