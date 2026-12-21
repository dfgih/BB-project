#!/usr/bin/env python3
"""OpenBeaver: exact compressed signal streams for every cell, for all time (WC-141..WC-145).

Each cell's stream of signals (one per tick, see cellStep in lean/WilyCoyote/Targets.lean)
is written as a prefix followed by a cycle repeated forever, both as lists of blocks
(block, count). The one-cell rule is applied directly to the blocks, cell after cell.
Prints, per cell, the size of the compressed stream and the first signal the cell hears
(CellsSafe says it is never a2 = "arrive in state 2") and when.

  python3 tools/compressed_streams.py [last cell, default 112]
"""
import sys

def dstep(a, y):  # the danger automaton (dangerStep); 3 = dead
    return {(0, 1): 1, (0, 2): 2, (1, 1): 2, (1, 2): 1, (2, 1): 0}.get((a, y), 3)
def flip(x): return {1: 2, 2: 1, 0: 0}[x]
def scanMid(a, x): return flip(x) if a == 1 else x
def scanLast(a, x):
    if (a, x) in ((0, 1), (1, 2)): return 0
    return scanMid(a, x)
N,A0,A1,A2,X,M1,M2,M3,H='N','a0','a1','a2','X','m1','m2','m3','H'
def cell(v,s):
    if s==N or s==H: return v,(N if s==N else H)
    if s==X: return (2,M1) if v==0 else (flip(v),N)
    if s in (M1,M2,M3):
        j=int(s[1]); return ({3:1,2:2,1:2}[j], {3:M2,2:M1,1:N}[j])
    a=int(s[1])
    if v==0: return {0:(2,N),1:(1,M3),2:(0,H)}[a]
    a2=dstep(a,v)
    if a2==3: return flip(scanLast(a,v)),X
    return flip(scanMid(a,v)),('a%d'%a2)
def prim(u):
    n=len(u)
    for d in range(1,n+1):
        if n%d==0 and u[:d]*(n//d)==u: return u[:d],n//d
def norm(toks):
    out=[]
    for u,m in toks:
        if m==0: continue
        r,j=prim(tuple(u)); m*=j
        if out and out[-1][0]==r: out[-1]=(r,out[-1][1]+m)
        else: out.append((r,m))
    return out
def run_block(v,u):
    o=[]
    for s in u: v,x=cell(v,s); o.append(x)
    return v,tuple(o)
def apply_tok(v,u,m,out):
    """apply the cell to block u repeated m times"""
    seen={}; outs=[]; vs=[]
    i=0
    while i<m:
        if v in seen:   # cycle in the state at block starts
            j=seen[v]; per=i-j; cyc=outs[j:]
            reps=(m-i)//per; rem=(m-i)%per
            out.append((sum(cyc,()),reps))
            for t in range(rem): out.append((cyc[t],1))
            v=vs[j+rem] if rem else v
            return v
        seen[v]=i; vs.append(v)
        v,o=run_block(v,u); outs.append(o); out.append((o,1)); i+=1
    return v
def F(v,toks):
    out=[]
    for u,m in toks: v=apply_tok(v,u,m,out)
    return v,norm(out)
def Fstream(P,C,v=0):
    v,P2=F(v,P)
    # run passes of the cycle until the state at the start of a pass repeats
    starts=[]; passes=[]
    while v not in starts:
        starts.append(v); v,o=F(v,C); passes.append(o)
    j=starts.index(v)
    pre=P2+[t for p in passes[:j] for t in p]; cyc=[t for p in passes[j:] for t in p]
    return norm(pre),norm(cyc)
def first_event(P,C):
    for u,m in P+C:
        for s in u:
            if s!=N: return s
    return None

def first_tick(P, C):
    t = 0
    for u, m in P + C:
        for i, s_ in enumerate(u):
            if s_ != N: return t + i, s_
        t += len(u) * m
    return None, None

if __name__ == "__main__":
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 112
    v1, v2, v3 = 1, 2, 2; s = []
    for n in range(8):   # cells 0..2 directly (cStep resets cell 0 and flips cell 1 after each tick)
        x = 'a0'; v1, x = cell(v1, x); v2, x = cell(v2, x); v3, x = cell(v3, x); s.append(x); v1 = 1; v2 = flip(v2)
    assert s[4:] == s[:4]
    P, C = [], norm([(tuple(s[:4]), 1)])
    print("cell  blocks(prefix+cycle)  cycle length   first signal (tick, signal)")
    for k in range(3, last + 1):
        t, e = first_tick(P, C)
        per = sum(len(u) * m for u, m in C)
        print(f"{k:4d}  {len(P):6d} + {len(C):6d}      2^{per.bit_length()-1:<4d}     {t}, {e}", flush=True)
        if e == 'a2': print("DANGER: cell", k, "first hears arrive 2"); sys.exit(1)
        P, C = Fstream(P, C)
