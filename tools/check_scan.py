#!/usr/bin/env python3
"""OpenBeaver: checks for the scan targets WC-119..WC-134 in the exact Lean tape model.
Run: python3 tools/check_scan.py   (prints one line per statement; all should report 0 failures)"""
# Wily Coyote rules: (state,sym)->(write,move,next); A=0,B=1,C=2
RU={(0,0):(1,1,1),(0,1):(2,-1,0),(0,2):(1,-1,0),(1,0):(2,-1,0),(1,1):(0,1,0),(1,2):(2,1,2),(2,0):None,(2,1):(0,-1,2),(2,2):(2,1,0)}
DT={0:{1:1,2:2},1:{1:2,2:1},2:{1:0}}
def drun(w):
    s=0
    for x in w:
        s=DT.get(s,{}).get(x,3)
    return s
def bvisit(w,trace=False):
    """isolated B-visit from cell1; returns (result word, events) or None on halt"""
    t={i+1:x for i,x in enumerate(w)}; p=1; s=1; ev=[]; n=len(w); steps=0
    while p>=1:
        y=t.get(p,0); r=RU[(s,y)]
        if trace: ev.append((p,s,y))
        if r is None: return None,ev
        t[p]=r[0]; p+=r[1]; s=r[2]; n=max(n,p); steps+=1
    return [t.get(i,0) for i in range(1,n+1)],ev
# exact model of Lean's Config/move/stepP; A=0,B=1,C=2
def stepP(cp):
    (q,l,x,r),p=cp; rule=RU[(q,x)]
    if rule is None: return None
    w,d,q2=rule
    if d<0:
        c=(q2,(),0,(w,)+r) if not l else (q2,l[1:],l[0],(w,)+r); return c,p-1
    c=(q2,(w,)+l,0,()) if not r else (q2,(w,)+l,r[0],r[1:]); return c,p+1
def dstep(a,y): return DT.get(a,{}).get(y,3)
def drun(w):
    a=0
    for y in w: a=dstep(a,y)
    return a
def scanState(a): return {0:1,1:0,2:2}.get(a,0)
def scanMid(a,x): return {1:2,2:1}[x] if a==1 and x else x
def scanLast(a,x):
    if (a,x) in [(0,1),(1,2)]: return 0
    return scanMid(a,x)
def scanMids(a,u):
    out=[]
    for y in u: out.append(scanMid(a,y)); a=dstep(a,y)
    return out
def scanOut(u):
    if not u: return []
    return scanMids(0,u[:-1])+[scanLast(drun(u[:-1]),u[-1])]
def scanCfg(u,rest):
    rest=list(rest)
    return (scanState(drun(u)), tuple(reversed(scanOut(u))), rest[0] if rest else 0, tuple(rest[1:])), len(u)+1
flip=lambda x:{1:2,2:1,0:0}[x]
def vw(a,w):
    if not w: return [2]
    y,rest=w[0],w[1:]; a2=dstep(a,y)
    if a2==3: return [flip(scanLast(a,y))]+([2,2] if not rest else [flip(rest[0])]+rest[1:])
    if not rest:
        return {0:[flip(scanLast(a,y)),2],1:[2,1,1,2,2],2:[]}[a2]
    return [flip(scanMid(a,y))]+vw(a2,rest)
def cstep(v): return [1,flip(v[1])]+v[2:] if len(v)>=2 else v
def tickWord(w): return cstep(vw(0,w))
def tickWord(w): return cstep(vw(0,w))
import itertools, random
random.seed(5)
bad=0; n=0; maxk=0
for L in range(0,9):
  for u in itertools.product([1,2],repeat=L):
    u=list(u)
    if drun(u)>2: continue
    for y in (1,2):
      for rest in [[],[0],[1],[2],[1,2],[2,1,0],[0,2],[2,2,2]]:
        n+=1
        start=scanCfg(u,[y]+rest); target=scanCfg(u+[y],rest)
        cp=start; ok=False
        for k in range(1,20):
          cp=stepP(cp)
          if cp is None or cp[1]<1: break
          if cp==target: ok=True; maxk=max(maxk,k); break
        if not ok: bad+=1; print("FAIL",u,y,rest,start,target) if bad<5 else None
print("ScanOneCell cases",n,"failures",bad,"max steps",maxk)
def runto0(cp,lim=400):
    for k in range(1,lim):
        cp=stepP(cp)
        if cp is None: return ('halt',k)
        if cp[1]<=0: return (cp,k)
    return ('none',0)
res={'dead':[0,0],'end0':[0,0],'end1':[0,0]}; zf=shape=0; nz=ns=0; halts=[0,0]
for L in range(0,12):
  for w in itertools.product([1,2],repeat=L):
    w=list(w)
    for i in range(0,L+1):
      u,rest=w[:i],w[i:]
      if drun(u[:-1])>2: continue
      a=drun(u)
      kind = 'dead' if a>2 else ('end0' if (not rest and a==0) else ('end1' if (not rest and a==1) else None))
      if not kind: continue
      r,k=runto0(scanCfg(u,rest)); res[kind][1]+=1
      if r!=((0,(),0,tuple(vw(0,w))),0): res[kind][0]+=1
    v=vw(0,w); nz+=1; zf+= any(z==0 for z in v)
    if drun(w)!=2 and w and w[0]==1:
        ns+=1; shape+= not (len(v)>=2 and v[0]==2 and v[1]!=0)
    if drun(w)==2:
        halts[1]+=1; r,k=runto0(((1,(),w[0] if w else 0,tuple(w[1:])),1)); halts[0]+= r!='halt'
print("exit statements (failures, cases):",res)
print("VisitWordZeroFree failures",zf,"of",nz,"; VisitWordShape failures",shape,"of",ns)
print("dangerous words whose visit does not halt:",halts[0],"of",halts[1])
w=[1,2,2]; bad=0
for i in range(22357):
    if drun(w)==2: bad+=1; break
    w=tickWord(w)
print("IteratesSafe: first 22,358 iterates, dangerous:",bad)
