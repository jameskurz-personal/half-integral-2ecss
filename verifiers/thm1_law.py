"""Earlier exact 1/4 omission law, retained for regression tests.

Input JSON: {"n": vertices 0..n-1, "U": unit edges, "M": half edges}.
Output: the input with "law", a list of [probability, omitted labels]; labels
number U first and then M.  No LP solver.  The law can have exponential support.
"""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import combinations
import sys,json
q=F(1,4)
stats=Counter()

def incidence(E,V=None):
    I={v:set() for v in (V or ())}
    for e,(u,v) in E.items():
        assert u!=v
        I.setdefault(u,set()).add(e);I.setdefault(v,set()).add(e)
    return I
def flood(E,I,v,D=()):
    A={v};Q=[v]
    for v in Q:
        for e in I[v]:
            if e in D:continue
            for u in E[e]:
                if u not in A:Q.append(u);A.add(u)
    return A

def small(E,I):
    # Reduce label vectors modulo the span of incidence rows.
    B={};J=list(E);ix={e:i for i,e in enumerate(J)}
    for r in I.values():
        a=sum(1<<ix[e] for e in r)
        while a:
            j=a.bit_length()-1
            if j not in B:B[j]=a;break
            a^=B[j]
    assert len(B)==len(I)-1
    rem={};rev={}
    for i,e in enumerate(J):
        a=1<<i
        if i in B:
            a=0
            for j in range(i):
                if B[i]>>j&1:a^=rem[J[j]]
        assert a,'bridge'
        if a in rev:
            yield frozenset((e,rev[a]));return
        rev[a]=e;rem[e]=a
    stars={frozenset(s) for s in I.values()}
    for a,b in combinations(sorted(E),2):
        c=rev.get(rem[a]^rem[b])
        if c is not None and c>b and frozenset((a,b,c)) not in stars:
            yield frozenset((a,b,c))

def pad(L,M,target=q):
    for e in M:
        excess=sum(p for D,p in L.items() if e in D)-target
        assert excess>=0,(e,excess)
        if excess:
            for D in list(L):
                if e not in D:continue
                p=min(excess,L[D]);excess-=p
                L[D-{e}]+=p;L[D]-=p
                if not L[D]:del L[D]
                if not excess: break
    return L

def splice(A,B,C):
    out=defaultdict(F)
    def bins(L):
        H=defaultdict(list)
        for D,p in L.items():H[D&C].append([D,p])
        return H
    a,b=bins(A),bins(B)
    assert a.keys()==b.keys()
    for tr in a:
        assert len(tr)<=1
        while a[tr] and b[tr]:
            d,p=a[tr][-1];f,r=b[tr][-1];s=min(p,r)
            out[d|f]+=s
            for W in (a[tr],b[tr]):
                W[-1][1]-=s
                if not W[-1][1]:W.pop()
        assert not (a[tr] or b[tr])
    return out
def suppress(E,I,U,x,e):
    y=sum(E[e])-x
    A,B=[sorted(I[i]-{e}) for i in (x,y)]
    H={j:a for j,a in E.items() if j not in I[x]|I[y]}
    W=set(H)&U
    s=max(E)+1;t=s+1
    for z,v,J in ((s,x,A),(t,y,B)):
        H[z]=tuple(sum(E[j])-v for j in J)
        if set(J)<=U:W.add(z)
    return H,incidence(H),W,s,t,A,B

def cub(E,U):
    I=incidence(E);V=set(I);M=set(E)-U
    assert all(len(r)==3 for r in I.values())
    C=next(small(E,I),None)
    if C:
        assert len(C)==3
        stats['splice']+=1
        a=flood(E,I,min(V),C); b=V-a
        def side(R):
            T={e:tuple(v if v in R else max(V)+1 for v in pair) for e,pair in E.items() if R.intersection(pair)}
            return cub(T,set(T)&U)
        return splice(side(a),side(b),C)
    Z=sorted(v for v in I if not I[v]&U)
    stats[len(Z)]+=1
    assert len(Z)<=2,(E,U,Z)
    L=defaultdict(F)
    if not M:
        L[frozenset()]=F(1);return L
    if len(V)<=4:
        colors=[]
        for a in I[min(V)]:
            colors.append(frozenset({a}|{b for b in E if set(E[b]).isdisjoint(E[a])}))
        for D in colors+[frozenset()]:L[D-U]+=q
        return L
    if Z:
        x=Z[0];opts=[]
        for e in sorted(I[x]):
            y=sum(E[e])-x
            if y in Z:continue
            H,J,W,s,t,A,B=suppress(E,I,U,x,e)
            if len(Z)==2 and any(not C&W and Z[1] in flood(H,J,H[t][0],C) for C in small(H,J)):
                stats['bad directions']+=1;continue
            opts.append(e)
        assert len(opts)>=2
        opts=opts[:2]
    else:
        opts=[min(M)]; x=E[opts[0]][0]
    for e in opts:
        H,J,W,s,t,A,B=suppress(E,I,U,x,e)
        a=(set(A)-set(opts)-U); b=set(B)-U
        assert len(a)<=1 and len(b)<=1
        for D,p in cub(H,W).items():
            d=D-{s,t}
            if s in D:d=d|a
            if t in D:d=d|b
            if s not in D and t not in D:d=d|{e}
            L[d]+=p/len(opts)
    return pad(L,M)

def reduce_support(z):
    n=z['n'];E=dict(enumerate(map(tuple,z['U']+z['M'])));U=set(range(len(z['U'])))
    V=set(range(n))
    assert all(u in V and v in V and u!=v for u,v in E.values())
    missing=set()
    while len(V)>1:
        I=incidence(E,V)
        C=next(small(E,I),None)
        if not C or len(C)!=2:break
        assert C<=U
        u,v=E[min(C)];V.remove(v)
        for e in list(E):
            if v in E[e]:
                w=sum(E[e])-v
                if w==u:
                    del E[e]
                    if e not in U:missing.add(e)
                else:E[e]=(w,u)
        stats['2-cut contraction']+=1
    for v in sorted(V):
        I=incidence(E,V)
        if len(I[v])<=3:continue
        R=V-{v};order=[]; groups=[]
        while R:
            A=flood(E,I,min(R),I[v]);R-=A
            g=sorted(e for e in I[v] if sum(E[e])-v in A);assert len(g)>=3
            groups.append(g)
        order=[g[i] for i in (0,1) for g in groups]+[e for g in groups for e in g[2:]]
        h=max(V)+1;V.remove(v);V.update(range(h,h+len(order)))
        j=max(max(E,default=-1)+1,len(z['U'])+len(z['M']))
        for i,e in enumerate(order):
            E[e]=(h+i,sum(E[e])-v)
            E[j+i]=(h+i,h+(i+1)%len(order));U.add(j+i)
        stats['expansion']+=1
    return E,U&set(E),missing

def build(z):
    E,U,missing=reduce_support(z)
    L=cub(E,U) if E else {frozenset():F(1)}
    return pad(defaultdict(F,{D|missing:p for D,p in L.items()}),missing)

def serialize(z):
    L=build(z)
    return dict(z,law=[[str(p),sorted(d)] for d,p in L.items()])

if __name__=="__main__":
    if len(sys.argv)!=2: sys.exit("usage: thm1_law.py input.json")
    print(json.dumps(serialize(json.load(open(sys.argv[1])))))
