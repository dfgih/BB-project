from emap import *
from fractions import Fraction
# inverse of C on rays, letter by letter
INV={('C',0):(0,'C'),('C',1):(1,'B'),
     ('B',1):(0,'D'),('B',0):(1,'A'),
     ('A',1):(0,'B'),('A',0):(1,'C')}
def inv_step(st,o):
    if st in('C','B','A'): return INV[(st,o)]
    if st=='D': return (1-o,'I')
    return (o,'I')
def ray_value(prefix,period):
    m=len(period); Vp=sum(b<<i for i,b in enumerate(prefix)); VP=sum(b<<i for i,b in enumerate(period))
    return Fraction(Vp)+Fraction(2**len(prefix)*VP,1-2**m)
def Hinv(a):
    """alpha of C^{-1} applied to ray canon(a)(10)^inf"""
    p=canon(a); st='C'; out=[]
    for o in p:
        i,st=inv_step(st,o); out.append(i)
    seen={}; blocks=[]
    while st not in seen:
        seen[st]=len(blocks); blk=[]
        for o in (1,0):
            i,st=inv_step(st,o); blk.append(i)
        blocks.append(blk)
    j=seen[st]
    pre=out+[b for bl in blocks[:j] for b in bl]; per=[b for bl in blocks[j:] for b in bl]
    v=ray_value(pre,per); a2=-3*v
    assert a2.denominator==1; return int(a2)
def d(a): return a+3 if a%2 else a-3
def parent(b):
    """returns ('par',coord) or ('source',None)"""
    x=canon(Hinv(d(b)))
    c,_=C(x)
    if c is not None: return ('par',alpha(x))
    if len(x)>=3 and x[-3:]==(1,1,1): return ('par',alpha(x[:-2]))
    return ('source',None)
def ancestry(b,maxsteps=10000):
    ch=[b]
    for _ in range(maxsteps):
        k,p=parent(ch[-1])
        if k=='source': return ch,'source'
        ch.append(p)
    return ch,'open'
