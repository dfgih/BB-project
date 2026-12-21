from pumped import *
from parent import parent, ancestry, canon, alpha as A_
import json
K=3   # n = r-3
def sym_chain(x,limit=10000):
    ch=[x]
    while True:
        k,p=parent_sym(ch[-1])
        if k=='source': return ch,p
        ch.append(p)
        if len(ch)>limit: raise Fail('long')
y=PW((0,1,1,0,1,0,1,0),(1,0),(0,1,1))
a,b=y.alpha(); print('start alpha = %s*4^r + %s'%(a/4**K,b)); assert (a/4**K,b)==(-44,-2)
ch,src=sym_chain(y)
mk=max(c.k for c in ch); print('steps',len(ch)-1,'max k',mk,'valid for r >=',K+mk)
heads=[c.alpha() for c in ch[:3]]
print('first ancestors:',['%s*4^r+%s'%(A/4**K,B) for A,B in heads])
fa,fb=ch[-1].alpha(); print('root alpha = %s*4^r + %s'%(fa/4**K,fb), '| root != 4 for all r: coefficient nonzero ->',fa!=0)
# cross-check symbolic vs concrete
for r in [K+mk, K+mk+1, 40, 77]:
    n=r-K; seq=[A_(ch[0].at(n))]
    for _ in range(len(ch)-1): seq.append(parent(seq[-1])[1])
    print(' r=%d concrete == symbolic: %s ; root source: %s'%(r, seq==[A_(c.at(n)) for c in ch], parent(seq[-1])[0]))
# finite cases r = 2 .. K+mk-1
fin={}
for r in range(2,K+mk):
    c,st=ancestry(-2-44*4**r,100000)
    assert st=='source' and c[-1]!=4 and 4 not in c
    fin[r]={'steps':len(c)-1,'root':c[-1]}
    print(' r=%d: %d parent steps to source %d'%(r,len(c)-1,c[-1]))
json.dump({'symbolic_from_r':K+mk,'symbolic_steps':len(ch)-1,'root':'%s*4^r+%s'%(fa/4**K,fb),'finite':fin},open('yx_result.json','w'),indent=1)
