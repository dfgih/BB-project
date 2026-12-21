from parent import *
import itertools,collections
par=collections.defaultdict(set)
for L in range(0,17):
    for w in itertools.product((0,1),repeat=L):
        e=E(w)
        if e is not None: par[alpha(e)].add(alpha(w))
bad=0;n=0
for b,s in par.items():
    (p,)=s; k,q=parent(b); n+=1
    if k!='par' or q!=p: bad+=1; print('MISMATCH',b,s,k,q) if bad<5 else None
print('checked',n,'outputs; mismatches',bad)
# sources check: coordinates with no parent found by brute force but parent() says par -> fine (preimage may be long)
print([ (b,parent(b)) for b in [4,104,1,80,20]])
