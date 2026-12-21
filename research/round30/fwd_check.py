from parent import parent, ancestry, canon, alpha
from emap import E
def edge_ok(p,c,maxpad=400):
    w=canon(p)
    for k in range(maxpad):
        e=E(w+(1,0)*k)
        if e is not None and alpha(e)==c: return k
    return None
tot=0; mx=0
for r in list(range(2,15))+[15,16,22]:
    ch,st=ancestry(-2-44*4**r,100000)
    for i in range(len(ch)-1):
        k=edge_ok(ch[i+1],ch[i]); assert k is not None,(r,i); mx=max(mx,k); tot+=1
    # target is fatal: E from -2-44q word then halts within the claimed trace
print('forward-verified edges:',tot,'max padding used',mx)
