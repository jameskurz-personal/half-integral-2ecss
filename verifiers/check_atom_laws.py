"""Exact check of the 62,747 archived laws for marked atoms of orders 5 to 9.

at*: one law for each of the 57,640 classes of marked atoms (order 5 to 9).
ap*: 5,107 further laws, one per cubic expansion of orders 10 to 16.
Every row is [cubic order, edges with capacity 2 (unit) or 1 (half), law]; a law is
a list of [bit mask of omitted half edges, probability].  Standard library only.
"""
import gzip, json, re
from fractions import Fraction
from collections import Counter, defaultdict
from pathlib import Path
from multiprocessing import Pool
from functools import lru_cache

def bridgefree(n,edges):
    # Each edge is one bit in the incidence vector. Traverse a spanning tree
    # and recover each subtree boundary by XOR. Every bridge must be a tree edge.
    boundary=[0]*n
    nbr=[[] for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        boundary[u] ^= 1<<i
        boundary[v] ^= 1<<i
        nbr[u].append(v)
        nbr[v].append(u)
    order=[0]
    parent=[-1]*n
    parent[0]=0
    for u in order:
        for v in nbr[u]:
            if parent[v]<0:
                parent[v]=u
                order.append(v)
    if len(order)!=n: return False
    for v in order[:0:-1]:
        if boundary[v].bit_count()<2: return False
        boundary[parent[v]] ^= boundary[v]
    return True

@lru_cache(1024)
def atom(n,E):
    # Direct minimum-cut test on K using induced edges, no cubic Gray code.
    assert len(E)==len(set(E))==2*n
    assert all(0<=a<b<n for a,b in E)
    A=[0]*n
    for a,b in E:
        A[a]|=1<<b
        A[b]|=1<<a
    assert all(d.bit_count()==4 for d in A)
    inside=[0]*(1<<n)
    for s in range(1,1<<n):
        j=s.bit_length()-1
        t=s^(1<<j)
        inside[s]=inside[t]+(A[j]&t).bit_count()
        if 2<=s.bit_count()<=n//2:
            assert 4*s.bit_count()-2*inside[s]>=6
    return tuple(A)

def decode(n,edges,core=True,allow_parallel=False):
    assert type(n) is int and n>=4 and n%2==0
    M=[]; F=[]; inc=[0]*n; owner=[-1]*n
    seen=set()
    for u,v,c in edges:
        assert all(type(z) is int for z in (u,v,c)) and 0<=u<n and 0<=v<n and u!=v
        assert (allow_parallel and not core) or (min(u,v),max(u,v)) not in seen
        seen.add((min(u,v),max(u,v)))
        if c==1:
            inc[u]|=1<<len(F)
            inc[v]|=1<<len(F)
            F.append((u,v))
        else:
            assert c==2 and owner[u]==owner[v]==-1
            owner[u]=owner[v]=len(M)
            M.append((u,v))
    assert len(M)*2==len(F)==n and min(owner)>=0
    assert all(x.bit_count()==2 for x in inc)
    quad=[inc[u]|inc[v] for u,v in M]
    assert all(q.bit_count()==4 for q in quad)
    key=None
    if core:
        K=tuple(sorted(tuple(sorted((owner[u],owner[v]))) for u,v in F))
        adj=atom(n//2,K)
        N=[0]*n
        for u,v in F:
            N[u]|=1<<owner[v]
            N[v]|=1<<owner[u]
        key=adj,tuple(min(N[u],N[v]) for u,v in M)
    return M,F,inc,quad,key

def validate(n,edges,law,core=True,allow_parallel=False):
    M,F,I,quad,key=decode(n,edges,core,allow_parallel)
    prob=Fraction()
    drops=Counter()
    trace=[Counter() for _ in M]
    masks=set()
    for d,w in law:
        assert type(d) is int and 0<=d<1<<n and d not in masks
        masks.add(d)
        assert type(w) is str and re.fullmatch('[1-9][0-9]*(/[1-9][0-9]*)?',w)
        p=Fraction(w)
        assert 0<p<=1
        prob+=p
        kept=M.copy()
        for i,e in enumerate(F):
            if d>>i&1: drops[i]+=p
            else: kept.append(e)
        assert bridgefree(n,kept)
        assert all((d&v).bit_count()<=1 for v in I)
        for q,hist in zip(quad,trace):
            s=d&q
            assert 1<=s.bit_count()<=2
            hist[s]+=p
    assert prob==1 and len(drops)==n and all(3*p==1 for p in drops.values())
    for q,hist in zip(quad,trace):
        for i in range(n):
            if q>>i&1: assert hist[1<<i]*6==1
        for s,p in hist.items():
            if s.bit_count()==2: assert hist[q^s]==p
    return key

def run(path):
    tag=path.name[:2]
    keys=[]; total=0
    with gzip.open(path,'rt') as f:
        for raw in f:
            n,E,law=json.loads(raw)
            k=validate(n,E,law)
            total+=len(law)
            keys.append(k if tag=='at' else tuple(sorted((min(x,y),max(x,y),w) for x,y,w in E)))
    return tag,n//2,keys,total

if __name__=='__main__':
    assert __debug__, 'do not run with -O'
    paths=sorted(Path('data/atoms').glob('*.jsonl.gz'),key=lambda p:-p.stat().st_size)
    assert len(paths)==33
    rows=Counter(); outcomes=Counter(); seen=defaultdict(set)
    with Pool(8) as workers:
        for tag,n,keys,total in workers.imap_unordered(run,paths):
            rows[tag,n]+=len(keys); outcomes[tag,n]+=total
            assert seen[tag].isdisjoint(keys) and len(set(keys))==len(keys)
            seen[tag].update(keys)
    assert [rows['at',n] for n in range(5,10)]==[7,38,278,3395,53922]
    assert [rows['ap',n] for n in range(5,9)]==[17,82,496,4512]
    for k in sorted(rows): print(*k,'laws',rows[k],'outcomes',outcomes[k])
    print('atom laws accepted:',sum(rows.values()),'with',sum(outcomes.values()),'outcomes')
