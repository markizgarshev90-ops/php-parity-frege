"""Independent finite checks for Appendix A. Python 3.10+."""
if not __debug__:
    raise RuntimeError("Run without -O or -OO")

# test
from itertools import combinations,permutations
from math import factorial

def layers(r,c,t):
 ms=[tuple(zip(rr,cc)) for k in range(t+1) for rr in combinations(range(r),k) for cc in permutations(range(c),k)]
 idx={m:i for i,m in enumerate(ms)}; piv={}
 def add(v):
  while v:
   p=v.bit_length()-1
   if p not in piv: piv[p]=v; return
   v^=piv[p]
 for k,m in enumerate(ms):
  if len(m)==t:continue
  rr=set(range(r))-{i for i,a in m}; cc=set(range(c))-{a for i,a in m}
  for i in rr:
   v=1<<k
   for a in cc:v^=1<<idx[tuple(sorted(m+((i,a),)))]
   add(v)
  for a in cc:
   v=1<<k
   for i in rr:v^=1<<idx[tuple(sorted(m+((i,a),)))]
   add(v)
 return [sum(len(m)==i and j not in piv for j,m in enumerate(ms)) for i in range(t+1)]
for r,c,t,expected in [(5,5,5,[1,16,61,41,1,0]),(6,4,3,[0,0,38,10]),(7,5,4,[0,0,0,150,15]),(8,4,3,[1,9,75,35])]:
 a=layers(r,c,t);print(r,c,t,a,a==expected,flush=True);assert a==expected

# design
from itertools import product,combinations,permutations
from functools import lru_cache

def construct(l,r,d,old):
 # left: triples of old left, then singleton for old right; right analogously
 marks=list(product(range(3),repeat=l+r))
 @lru_cache(None)
 def value(M):
  ans=0
  for m in marks:
   p=set();ok=True
   for i,a in M:
    if i>=3*l:
     j=i-3*l;ok=(a//3==j and a<3*r and a%3==m[l+j])
    elif a>=3*r:
     j=a-3*r;ok=(i//3==j and i%3==m[j])
    else:
     x,y=i//3,a//3;u=(i%3-m[x])%3;v=(a%3-m[l+y])%3;ok=(u==v and u!=0)
     if ok:p.add((x,y))
    if not ok:break
   if ok and len(p)<=d and len({i for i,a in p})==len(p)==len({a for i,a in p}):ans^=old(tuple(sorted(p)))
  return ans
 return 3*l+r,3*r+l,2*d+1,value
l,r,d=1,0,0; v=lambda M: int(not M)
for _ in range(2):
 l,r,d,v=construct(l,r,d,v); assert v(())==1; checks=0
 for k in range(d):
  for rr in combinations(range(l),k):
   for cc in permutations(range(r),k):
    M=tuple(zip(rr,cc));base=v(M);R=set(range(l))-set(rr);C=set(range(r))-set(cc)
    for i in R:
     assert base==sum(v(tuple(sorted(M+((i,a),)))) for a in C)%2;checks+=1
    for a in C:
     assert base==sum(v(tuple(sorted(M+((i,a),)))) for i in R)%2;checks+=1
 print(l,r,d,checks,flush=True)

# operators
from itertools import combinations,permutations,product

def bitids(v):
 while v:
  b=v&-v;yield b.bit_length()-1;v^=b

def add(p,v):
 while v:
  i=v.bit_length()-1
  if i not in p:p[i]=v;return
  v^=p[i]

def red(p,v):
 out=0
 while v:
  i=v.bit_length()-1
  if i in p:v^=p[i]
  else:out^=1<<i;v^=1<<i
 return out

def test(r,c,K,D):
 M=K+D; ms=[tuple(zip(rr,cc)) for k in range(M+1) for rr in combinations(range(r),k) for cc in permutations(range(c),k)];idx={m:i for i,m in enumerate(ms)};edges=list(product(range(r),range(c)))
 def rels(t):
  piv={}
  for k,m in enumerate(ms):
   if len(m)>=t:break
   rr=set(range(r))-{i for i,a in m};cc=set(range(c))-{a for i,a in m}
   for i in rr:
    v=1<<k
    for a in cc:v^=1<<idx[tuple(sorted(m+((i,a),)))]
    add(piv,v)
   for a in cc:
    v=1<<k
    for i in rr:v^=1<<idx[tuple(sorted(m+((i,a),)))]
    add(piv,v)
  return piv
 ps={t:rels(t) for t in range(K,M+1)}; p=ps[M]; ub=[i for i,m in enumerate(ms) if len(m)<=K and i not in p];u=len(ub)
 def mul(e,v):
  out=0
  for j in bitids(v):
   m=ms[j]
   if e in m:out^=1<<j
   elif all(e[0]!=f[0] and e[1]!=f[1] for f in m):out^=1<<idx[tuple(sorted(m+(e,)))]
  return out
 def T(e,v):return red(p,mul(e,v))
 # D=2; empty error zero, correct prefix edge on basis. collect coordinates as linear equations.
 eqs={}
 for e in edges:
  cols=[red(ps[K+1],T(e,1<<i)^mul(e,1<<i)) for i in ub]; rows={}
  for a,v in enumerate(cols):
   for j in bitids(v):rows[j]=rows.get(j,0)^(1<<a)
  for v in rows.values():add(eqs,v)
 ker=[]
 for a in range(u):
  if a in eqs:continue
  v=1<<a
  for j,row in sorted(eqs.items()):
   if (v&row).bit_count()%2:v^=1<<j
  assert all((v&row).bit_count()%2==0 for row in eqs.values())
  ker.append(sum(1<<ub[j] for j in bitids(v)))
 checks=0
 for v in ker:
  for e in edges:
   for f in edges:
    assert T(f,T(e,v))==red(p,mul(f,mul(e,v)))
    checks+=1
 print(r,c,'initial',u,'corrected',len(ker),'checks',checks,flush=True)
for r,c in [(8,4),(9,5)]:test(r,c,1,2)
