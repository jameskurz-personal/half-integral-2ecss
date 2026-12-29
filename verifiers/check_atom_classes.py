"""Completeness of the atom laws: all simple quartic graphs of orders 5 to 9 are
generated without graph software, atoms are selected by their cuts, and the classes
of markings are counted twice (fixed points and explicit orbits) and matched with
the archived laws.  Standard library only.
"""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import sys, gzip, json
from check_atom_laws import decode

def regular(n):
    # Fix the neighbors of 0 as 1,2,3,4. Complete each vertex in turn.
    A=[30]+[1]*4+[0]*(n-5)
    def step(v):
        if v==n:
            yield tuple(A)
            return
        available=[u for u in range(v+1,n) if A[u].bit_count()<4]
        for ns in combinations(available,4-A[v].bit_count()):
            for u in ns:
                A[u]|=1<<v
                A[v]|=1<<u
            yield from step(v+1)
            for u in ns:
                A[u]^=1<<v
                A[v]^=1<<u
    yield from step(1)

def permset(s,p):
    return sum(1<<p[v] for v in range(len(p)) if s>>v&1)

def move(A,p):
    out=[0]*len(A)
    for v,x in enumerate(A): out[p[v]]=permset(x,p)
    return tuple(out)

def all_normal(A):
    # All labelings for which N(0) is fixed as above. Every possible old root.
    V=range(len(A))
    for v in V:
        Y=[u for u in V if A[v]>>u&1]
        Z=[u for u in V if u!=v and u not in Y]
        for y in permutations(Y):
            for z in permutations(Z):
                seq=(v,)+y+z
                p=tuple(seq.index(i) for i in V)
                yield move(A,p),p

def clean(A):
    n=len(A)
    for k in range(2,n//2+1):
        for side in combinations(range(n),k):
            if sum(1 for u in side for v in range(n) if v not in side and A[u]>>v&1)<6: return False
    return True

def assignments(A,aut):
    # Store the two neighbors paired together in the block NOT containing
    # the maximum neighbor (minimum binary mask of the two blocks).
    choices=[sorted({min(t,x^t) for t in range(1<<len(A)) if t&x==t and t.bit_count()==2}) for x in A]
    assert all(len(l)==3 for l in choices)
    full=set(product(*choices))
    counts=Counter()
    reps={x:x for x in full}
    for p in aut:
        image=[]
        for v,items in enumerate(choices):
            image.append({a:min(permset(a,p),A[p[v]]^permset(a,p)) for a in items})
        inv=[p.index(j) for j in range(len(A))]
        fixed=0
        for x in full:
            y=tuple(image[i][x[i]] for i in inv)
            assert y in full
            if x==y: fixed+=1
            if y<reps[x]: reps[x]=y
        counts[fixed]+=1
    s=sum(k*v for k,v in counts.items())
    assert s%len(aut)==0 and s//len(aut)==len(set(reps.values()))
    return reps, s//len(aut), dict(sorted(counts.items()))

def census(n,folder):
    rest=set(regular(n))
    normalized=len(rest)
    names={}; tables={}; num=tot=allreg=0
    while rest:
        A=min(rest)
        orbit=defaultdict(list)
        for B,p in all_normal(A):
            orbit[B].append(p)
        assert set(orbit)<=rest
        rest.difference_update(orbit)
        allreg+=1
        if not clean(A): continue
        num+=1
        aut=orbit[A]
        for B,pp in orbit.items():
            assert len(pp)==len(aut)
            p=pp[0]
            names[B]=(A,tuple(p.index(i) for i in range(n)))
        table,count,hist=assignments(A,aut)
        tables[A]=table
        tot+=count
        print(n,A,'aut',len(aut),'fixed:frequency',hist,'classes',count)
    @lru_cache(None)
    def canonical(A):
        B,p=next(all_normal(A))
        C,q=names[B]
        m=tuple(q[v] for v in p)
        assert move(A,m)==C
        return C,m
    need={(A,x) for A,table in tables.items() for x in set(table.values())}
    assert len(need)==tot
    for tag,d in [('at',n),('ap',2*n)]:
        if tag=='ap' and n>8: continue
        found=Counter()
        for file in sorted(folder.glob(f'{tag}{d}*.jsonl.gz')):
            for row in gzip.open(file,'rt'):
                size,E,_=json.loads(row)
                assert size==2*n
                B,t=decode(size,E)[-1]
                A,p=canonical(B)
                r=[None]*n
                for i,z in enumerate(t):
                    b=permset(z,p)
                    r[p[i]]=min(b,b^A[p[i]])
                found[A,tables[A][tuple(r)]]+=1
        assert set(found)==need
        if tag=='at': assert max(found.values())==1
        print(tag,'records',found.total(),'distinct orbits',len(found))
    print('SUMMARY N',n,'fixed-neighborhood graphs',normalized,'regular shapes',allreg,
          'atoms',num,'transitions',num*3**n,'Burnside',tot,'missing=0 extra=0 repeated_at=0',flush=True)
    return num,tot

if __name__=='__main__':
    assert __debug__
    print('order, adjacency bit masks, automorphisms, fixed-point histogram, classes')
    orders=[int(a) for a in sys.argv[1:]] or range(5,10)
    for n in orders: census(n,Path('data/atoms'))
