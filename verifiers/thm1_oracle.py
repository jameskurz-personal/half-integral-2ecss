"""Earlier deterministic 1/4 omission algorithm, retained for regression tests.

Input JSON as for thm1_law.py, with optional "prices" on M (integers or rational
strings).  Output: the omitted labels.  The omitted half edges carry at least one
quarter of the total half-edge price.
"""
from thm1_law import incidence,small,flood,suppress,reduce_support,q
from fractions import Fraction as F
from collections import Counter
import json,sys
stat=Counter()
def total(w,D):return sum((w[i] for i in D),F(0))

def solve(E,U,w,r,eps):
    assert eps>0 and set(E)-U==set(w) and all(x>=0 for x in w.values())
    stat['calls']+=1
    if r*sum(w.values())<=eps:return frozenset()
    out=active(E,U,w,r,eps)
    assert out<=w.keys() and total(w,out)>=r*sum(w.values())-eps
    return out
def active(E,U,w,r,eps):
    I=incidence(E);V=set(I);C=next(small(E,I),None)
    if C:
        assert len(C)==3
        L=flood(E,I,min(V),C);R=V-L
        if len(L)>len(R):L,R=R,L
        a=len(L)-1;b=len(R)-1;assert 2<=a<=b
        def cap(X):
            return {j:tuple(v if v in X else max(V)+1 for v in e) for j,e in E.items() if X.intersection(e)}
        S,T=cap(L),cap(R)
        ports=sorted(C-U);tr=[frozenset()]+[frozenset([i]) for i in ports]
        value={t:F(0) for t in tr};ans={t:t for t in tr}
        wi={i:w[i] for i in S if i in w and i not in C}
        cnt=0;none=tr[0]
        while True:
            mean=value[none]+r*sum(value[t]-value[none] for t in tr[1:])
            gap=r*sum(wi.values())-mean
            if gap<=eps*a/(a+b):break
            ws={**wi,**{i:value[none]-value[frozenset([i])] for i in ports}}
            d=solve(S,U&set(S),ws,r,gap/2);cnt+=1
            t=d&C;g=total(wi,d-C)
            assert g>=value[t]+gap/2
            value[t]=g;ans[t]=d
            if g>value[none]:value[none]=g;ans[none]=d-C
        stat['table iterations']+=cnt
        stat['max iterations']=max(stat['max iterations'],cnt)
        wh={j:w[j] for j in T if j in w}
        for i in ports:wh[i]+=value[frozenset([i])]-value[none]
        restore={j for j in wh if wh[j]<0}
        for j in restore:wh[j]=F(0)
        d=solve(T,U&set(T),wh,r,eps*b/(a+b))-restore
        return d|ans[d&C]
    Z=sorted(v for v in I if not I[v]&U)
    assert len(Z)<=2 and (r==q or not Z)
    if len(V)<=4:
        ds=[frozenset({j}|{i for i in E if set(E[j]).isdisjoint(E[i])})-U for j in I[min(V)]]
        return max(ds,key=lambda d:total(w,d))
    if Z:
        x=Z[0];opts=[]
        for e in sorted(I[x]):
            if sum(E[e])-x in Z:continue
            H,J,W,s,t,A,B=suppress(E,I,U,x,e)
            if len(Z)==2 and any(not P&W and Z[1] in flood(H,J,H[t][0],P) for P in small(H,J)):continue
            opts.append(e)
        assert len(opts)>=2
        opts=opts[:2]
    else:
        opts=[max(w,key=w.get)];x=E[opts[0]][0]
    e=max(opts,key=w.get)
    H,J,W,s,t,A,B=suppress(E,I,U,x,e)
    arms={s:set(A)-U-set(opts),t:set(B)-U}
    wh={j:w[j] for j in H if j in w}
    restore=set()
    for j in (s,t):
        if j in W:continue
        assert len(arms[j])==1
        z=total(w,arms[j])-w[e]
        if z<0:restore.add(j)
        wh[j]=max(F(0),z)
    d=solve(H,W,wh,q,eps)-restore
    D=d-{s,t}
    for j in d&{s,t}:D=D|arms[j]
    if not d&{s,t}:D=D|{e}
    return D

def optimize(z):
    E,U,miss=reduce_support(z)
    weights=[F(c) for c in z.get('prices',[1]*len(z['M']))]
    assert len(weights)==len(z['M']) and all(x>=0 for x in weights)
    w={i:weights[i-len(z['U'])] for i in set(E)-U}
    assert not set(w)&miss and len(w)+len(miss)==len(weights)
    W=sum(w.values());d=F(1,8*max(2,len(w)))
    D=miss|(solve(E,U,w,q+d,d*W) if W else set())
    assert sum(weights[i-len(z['U'])] for i in D)>=q*sum(weights)
    return dict(n=z['n'],U=z['U'],M=z['M'],prices=list(map(str,weights)),omit=sorted(D))

if __name__=="__main__":
    if len(sys.argv)!=2: sys.exit("usage: thm1_oracle.py input.json")
    print(json.dumps(optimize(json.load(open(sys.argv[1])))))
