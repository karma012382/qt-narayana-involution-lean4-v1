"""Signed Dyck cones at arbitrary width. Pure integer, no statistics-fibre enumeration."""
from collections import Counter, defaultdict
from functools import cache
from math import comb
import hashlib
from pathlib import Path



def words(r):
    # Lexicographic order of the positions of X. Empty word at width 1.
    def gen(x, p, w):
        if p == r:
            yield w
        if x < r:
            yield from gen(x+1, p, w+'X')
        if p < x:
            yield from gen(x, p+1, w+'P')
    yield from gen(0, 0, '')


def split(z):
    x, p, height = z
    seq = sorted([(a, 'X') for a in x] + [(a, 'P') for a in p])
    w = ''.join(c for _, c in seq)
    prev = 0
    g = []
    for s, (a, c) in enumerate(seq):
        g.append(a - prev - int(s > 0 and w[s-1] == 'X' and c == 'P'))
        prev = a
    g.append(height - prev - int(not w))
    if min(g) < 0:
        raise ValueError('bad gap')
    return w, g


def join(w, gaps):
    x, p = [], []
    y = int(not w)
    for s, c in enumerate(w):
        y += gaps[s] + int(s > 0 and w[s-1] == 'X' and c == 'P')
        (p if c == 'P' else x).append(y)
    return tuple(x), tuple(p), y + gaps[-1]


def row(w):
    # Add the forced XP gaps as unit jumps, then subtract the baseline.
    # The beta horizontal part comes from X's after each selected P.
    x = p = ell = nxt = 0
    d, a, b = -1, 0, 0
    rays = [(0, 0)]
    for s, c in enumerate(w):
        if c == 'X':
            b += ell
            x += 1
        else:
            if w[s-1] == 'X':
                d += 1
                a += x - p
                b += ell
            if p == nxt:
                nxt = x
                ell += 1
            p += 1
        rays.append((x-p, ell))
    return (max(0, d), a-x, b), tuple(rays)


def reflect(key):
    return key[0], key[2], key[1]


def masks(bits, left):
    # Numeric order. Only the nonempty branches of the binary tree are visited.
    yield 0
    if left:
        for j, slot in enumerate(bits):
            for low in masks(bits[:j], left-1):
                yield (1 << slot) | low


def active(s):
    while s:
        bit = s & -s
        s -= bit
        yield bit.bit_length()-1


def slot_bound(k):
    return Counter({(i,j):1+(min(max(i,j),k-1-i-j) if i*j else 0)
                    for i in range(k) for j in range(k-i)})


class Cones:
    def __init__(self, k, cap=None):
        if k < 1:
            raise ValueError('k')
        self.k = k
        self.words = tuple(w for w in words(k-1) if cap is None or w.count('XP')<=cap+1)
        self.ids = {w:r for r,w in enumerate(self.words)}
        if cap is None:
            assert len(self.words) == comb(2*k-2, k-1)//k
        self.rows = tuple(map(row, self.words))
        mult = Counter()
        for _, rays in self.rows:
            ct = Counter(rays)
            for (a,b), m in ct.items():
                mult[a,b] = mult[b,a] = max(mult[a,b], m)
        if cap is None:
            assert mult==slot_bound(k)
        else:
            assert not mult-slot_bound(k)
            mult=slot_bound(k)
        self.slots = tuple(sorted(mult.elements()))
        self.L = len(self.slots)
        head = {}
        for u, wt in enumerate(self.slots):
            head.setdefault(wt, u)
        self.ref = tuple(head[b,a]+u-head[a,b] for u,(a,b) in enumerate(self.slots))
        self.base = tuple(b for b,_ in self.rows)
        self.ins, self.outs, self.extra = [], [], []
        for base, rays in self.rows:
            pos = head.copy()
            inside = []
            for r in rays:
                inside.append(pos[r])
                pos[r] += 1
            e = ((1 << self.L)-1) ^ sum(1 << i for i in inside)
            self.ins.append(tuple(inside))
            self.extra.append(e)
            self.outs.append(tuple(active(e)))
        self.pairs = {}
        self.by_key = {}

    def label(self, r, mask):
        d, a, b = self.base[r]
        s = mask.bit_count()
        for i in active(mask):
            u,v = self.slots[i]
            a += u
            b += v
        return (d+s,b,a) if s%2 else (d+s,a,b)

    def materialize(self, degree):
        # Exact restriction. No pair with first index <= degree can leave this part.
        buckets = defaultdict(list)
        for r, (d, _, _) in enumerate(self.base):
            if d <= degree:
                for s in masks(self.outs[r],degree-d):
                    buckets[self.label(r,s)].append((r,s))
        pairs = {}
        for key, bag in buckets.items():
            partner = buckets.get(reflect(key), ())
            if len(bag) != len(partner):
                raise ArithmeticError(key)
            pairs.update(zip(bag,partner))
        self.pairs = pairs
        return buckets

    def counts(self, key):
        if key not in self.by_key:
            @cache
            def count(r, h, s, a, b):
                if s < 0 or s > h or min(a,b) < 0 or max(a,b) > s*(self.k-1):
                    return 0
                if not s:
                    return 1
                i,j = self.slots[self.outs[r][h-1]]
                return count(r,h-1,s,a,b)+count(r,h-1,s-1,a-i,b-j)
            terms = []
            for r,(d,u,v) in enumerate(self.base):
                s = key[0]-d
                a,b = key[1:] if s%2 == 0 else key[2:0:-1]
                terms.append((s,a-u,b-v))
            nums = [count(r,len(self.outs[r]),*t) for r,t in enumerate(terms)]
            self.by_key[key] = terms,nums,count
        return self.by_key[key]

    def mate(self, r, mask):
        # Rank among the signed numerator terms only. Works beyond any saved table.
        if (r,mask) in self.pairs:
            return self.pairs[r,mask]
        key = self.label(r,mask)
        if key[1] == key[2]:
            return r,mask
        ts,nums,count = self.counts(key)
        s,a,b = ts[r]
        rank = sum(nums[:r])
        for h in reversed(range(len(self.outs[r]))):
            u = self.outs[r][h]
            if (mask >> u) & 1:
                rank += count(r,h,s,a,b)
                i,j = self.slots[u]
                s,a,b = s-1,a-i,b-j
        assert (s,a,b) == (0,0,0)
        vs,sizes,prefix = self.counts(reflect(key))
        assert sum(nums) == sum(sizes)
        nr = 0
        while rank >= sizes[nr]:
            rank -= sizes[nr]
            nr += 1
        s,a,b = vs[nr]
        nm = 0
        for h in reversed(range(len(self.outs[nr]))):
            small = prefix(nr,h,s,a,b)
            if rank >= small:
                rank -= small
                u = self.outs[nr][h]
                nm |= 1 << u
                i,j = self.slots[u]
                s,a,b = s-1,a-i,b-j
        assert (s,a,b,rank) == (0,0,0,0)
        self.pairs[nr,nm] = r,mask
        self.pairs[r,mask] = nr,nm
        return nr,nm

    def walk(self, z, trace=None):
        w, g = split(z)
        r = self.ids[w]
        v = {u:x for u,x in zip(self.ins[r],g) if x}
        occ = sum(1 << i for i in v)
        mask = steps = 0
        pk, ext, ref = self.pairs, self.extra, self.ref
        while True:
            steps += 1
            before = r,mask
            r,t = pk[before] if before in pk else self.mate(*before)
            if not ((mask.bit_count() ^ t.bit_count()) & 1):
                v = {ref[u]:x for u,x in v.items()}
                occ = sum(1 << i for i in v)
            to_move = t | (occ & ext[r])
            bit = to_move & -to_move
            if trace is not None:
                trace.append((before, (r,t), sorted(v.items()), bit.bit_length()-1))
            if bit == 0:
                return join(self.words[r], [v.get(u,0) for u in self.ins[r]]), steps
            i = bit.bit_length()-1
            if t & bit:
                v[i] = v.get(i,0)+1
                occ |= bit
            elif v[i] == 1:
                del v[i]
                occ ^= bit
            else:
                v[i] -= 1
            mask = t ^ bit


def coordinates(blocks):
    n = sum(map(len,blocks))
    xx = sorted(u for block in blocks for u in block[:-1])
    pp = sorted(u for block in blocks for u in block[1:])
    return (tuple(u-i for i,u in enumerate(xx,1)),
            tuple(u-i for i,u in enumerate(pp,1)), n-len(xx))


def partition(z):
    x,p,h = z
    starts = {u+i for i,u in enumerate(x,1)}
    ends = {u+i for i,u in enumerate(p,1)}
    blocks, stack = [], []
    for i in range(1,h+len(x)+1):
        if i in ends:
            block = stack.pop()
        else:
            block = []
            blocks.append(block)
        block.append(i)
        if i in starts:
            stack.append(block)
    if stack:
        raise ValueError('unclosed')
    return tuple(map(tuple,blocks))


def poly(z):
    x,p,h = z
    def path(heights):
        parts = []
        y = 0
        for u in heights:
            parts.extend(('N'*(u-y),'E'))
            y = u
        return ''.join(parts)+'N'*(h-y)
    return path(p+(h,))+'|'+path((0,)+x)


def parse(s):
    u,l = s.split('|')
    def levels(w):
        return tuple(i-j for j,i in enumerate(k for k,c in enumerate(w) if c=='E'))
    return levels(l)[1:],levels(u)[:-1],u.count('N')


@cache
def model(k):
    return Cones(k)


def uniform(z):
    return model(len(z[0])+1).walk(z)[0]


def tau_nc(blocks):
    return partition(uniform(coordinates(blocks)))


def forward(s):
    return poly(uniform(parse(s)))


inverse = forward


import argparse
ROOT=Path(__file__).resolve().parent

def manifest():
    listed = {}
    for line in ROOT.joinpath('SHA256SUMS.txt').read_text('utf8').splitlines():
        digest, path = line.split('  ', 1)
        if path in listed:
            raise ValueError('duplicate manifest entry')
        listed[path] = digest
    actual = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in ROOT.rglob('*') if p.is_file()
              and not p.relative_to(ROOT).as_posix().startswith('.git/')
              and p.relative_to(ROOT).as_posix() not in {'.gitattributes', 'SHA256SUMS.txt'}}
    if actual != listed:
        raise ValueError('manifest mismatch')
    print('SHA256 checked', len(actual))

def nc(n,h):
    """Generate noncrossing set partitions by extending an accessible block."""
    def gen(i,blocks,available):
        if i>n:
            if len(blocks)==h:
                yield blocks
            return
        if len(blocks)<h:
            yield from gen(i+1,blocks+((i,),),available+(len(blocks),))
        if h-len(blocks)<=n-i:
            for j,pos in enumerate(available):
                tail=blocks[pos]+(i,)
                yield from gen(i+1,blocks[:pos]+(tail,)+blocks[pos+1:],available[:j+1])
    yield from gen(1,(),())


def valid(blocks,n,h):
    if len(blocks)!=h or not all(blocks) or sorted(sum(blocks,()))!=list(range(1,n+1)):
        return False
    if any(any(u>=v for u,v in zip(b,b[1:])) for b in blocks):
        return False
    edges=[(u,v) for b in blocks for u,v in zip(b,b[1:])]
    return not any(u<x<v<y for u,v in edges for x,y in edges)


def ab(blocks,n):
    # The literal minima and maxima in 2605.19063 A.4, not the cone formula.
    alpha=sum(max(b)-min(b)+1-len(b) for b in blocks)
    mi=sorted(min(b) for b in blocks)+[n+1]
    ma=sorted(max(b) for b in blocks)
    starts=sorted(i for b in blocks for i in b[:-1])
    right=[y for u,v,y in zip(mi,mi[1:],ma) for _ in range(v-u-1)]
    assert len(right)==len(starts)
    last=beta=0
    for i,y in zip(starts,right):
        if i>last:
            last=y
            beta+=n-y
    return alpha,beta


def uid(c,z):
    word,gaps=split(z)
    assert join(word,gaps)==z
    d=0
    radix=2*c.k
    for i,n in enumerate(gaps):
        for _ in range(n):
            d=d*radix+i+1
    return c.ids[word]*radix**4+d+1


def all_nc(k,flip):
    c=model(k)
    c.materialize(4)
    bad=total=0
    injected=False
    for m in range(5):
        n,h=k+m,m+1
        limit=comb(n,k)*comb(n,k-1)//n
        fx=hi=steps=sig=0
        count=Counter()
        seen=set()
        maps={}
        for b in nc(n,h):
            z=coordinates(b)
            assert partition(z)==b and valid(b,n,h) and parse(poly(z))==z
            original=ab(b,n)
            y,l=c.walk(z)
            if flip and not injected and original[0]!=original[1]:
                y=z
                injected=True
            out=partition(y)
            a,beta=ab(out,n)
            bad+=int((beta,a)!=original)
            bad+=int(not valid(out,n,h) or coordinates(out)!=y or parse(poly(y))!=y)
            p,q=uid(c,z),uid(c,y)
            bad+=int(p in maps or q in seen)
            maps[p]=q
            seen.add(q)
            count[original]+=1
            fx+=p==q
            steps+=l
            hi=max(hi,l)
            sig+=(p*q)%1000000007
        # Exhaustive map composition checks the inverse without relying on path reversibility.
        bad+=sum(maps.get(q)!=p for p,q in maps.items())
        bad+=int(len(maps)!=limit or len(seen)!=limit)
        assert all(count[b,a]==v for (a,b),v in count.items())
        total+=len(maps)
        print(f'k={k} n={n} points={len(maps)} fixed={fx} max={hi} steps={steps} sig={sig} BAD={bad}',flush=True)
    return total,bad

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--force-fail',action='store_true')
    manifest()
    fault = parser.parse_args().force_fail
    points = errors = 0
    for k in range(1,8):
        size, bad = all_nc(k, fault and k == 7)
        points += size
        errors += bad
    print(f'points={points} FloatOps=0 BAD={errors} EXIT={int(errors!=0)}')
    raise SystemExit(int(errors!=0))
