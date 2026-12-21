import sys
sys.setrecursionlimit(1<<20)
# words: tuple of 0/1 little-endian. Passes per Macro.lean (s2=0, s1=1)
def run(p,w):
    out=[]; i=0; n=len(w)
    while True:
        if i==n:
            if p=='A': out+= [0]; return out,'A'
            if p=='B': return None,'B'
            if p=='C': out+=[1,1,0,0]; return out,'C'
            if p=='D': out+=[0,0]; return out,'D'
            if p=='I': return out,'I'
        b=w[i]; i+=1
        if p=='A':
            if b==0: out.append(1); p='B'
            else: out.append(0); p='C'
        elif p=='B':
            if b==0: out.append(1); p='D'
            else: out.append(0); p='A'
        elif p=='C':
            if b==0: out.append(0)
            else: out.append(1); p='B'
        elif p=='D':
            out.append(1-b); out+=w[i:]; return out,'I'
def C(w): return run('C',w)
def E(w):
    c,_=run('C',w)
    if c is None: return None
    return run('D',c)[0]
def alpha(w):
    return 2**len(w)-3*sum(b<<i for i,b in enumerate(w))
def canon(a):
    # shortest word with alpha a (a not div by 3)
    assert a%3
    L=0
    while True:
        if (2**L-a)%3==0:
            V=(2**L-a)//3
            if 0<=V<2**L:
                return tuple((V>>i)&1 for i in range(L))
        L+=1
