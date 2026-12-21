"""Exact symbolic computation on pumped words P(n) = u v^n w, n >= 0 (|v| = 2).
Every operation is valid for ALL n >= 0 or raises; no sampling."""
from fractions import Fraction
from emap import alpha as alpha_word, run as fwd_run
class Fail(Exception): pass
def V(w): return sum(b<<i for i,b in enumerate(w))
class PW:
    def __init__(s,u,v,w,k=0):
        s.u=tuple(u); s.v=tuple(v); s.w=tuple(w); s.k=k   # word = u v^(n-k) w, valid n>=k
        assert len(s.v)==2
    def at(s,n):
        assert n>=s.k
        return s.u+s.v*(n-s.k)+s.w
    def alpha(s):
        """alpha(P(n)) = A*4^n + B exactly (n>=k)"""
        u,v,w=s.u,s.v,s.w
        A=Fraction(2**(len(u)+len(w)))-2**len(u)*V(v)-3*2**len(u)*V(w)
        B=Fraction(-3*V(u))+2**len(u)*V(v)
        return A/4**s.k,B
    def __repr__(s):
        f=lambda t:''.join(map(str,t))
        return f'{f(s.u)}({f(s.v)})^n{f(s.w)}'
# ---- letter-to-letter transducers given as dicts (state,bit)->(outbit,state)
INV={('C',0):(0,'C'),('C',1):(1,'B'),('B',1):(0,'D'),('B',0):(1,'A'),
     ('A',1):(0,'B'),('A',0):(1,'C'),('D',0):(1,'I'),('D',1):(0,'I'),('I',0):(0,'I'),('I',1):(1,'I')}
def tr(T,st,word):
    out=[]
    for b in word:
        o,st=T[(st,b)]; out.append(o)
    return out,st
def tr_pumped(T,st,pw):
    """run transducer over u v^n w for all n: needs v to be a fixed point of state after u."""
    ou,s1=tr(T,st,pw.u)
    # absorb preperiod: if v moves state, shift one copy of v into u (requires n>=1) -- we avoid that: demand fixed point
    u=list(pw.u); k=pw.k
    for _ in range(6):
        ov,s2=tr(T,s1,pw.v)
        if s2==s1: break
        # absorb one copy of v into u: valid for n>=k+1
        ou2,_=tr(T,s1,pw.v); ou=ou+ou2; u=u+list(pw.v); k+=1; s1=s2
    else: raise Fail('no fixed point')
    ow,s3=tr(T,s1,pw.w)
    return PW(ou,ov,ow,k),s3
def strip10(pw):
    """remove trailing '10' pairs (canonical form), for all n."""
    u,v,w=list(pw.u),pw.v,list(pw.w)
    while len(w)>=2 and w[-2:]==[1,0]: w=w[:-2]
    if len(w)==1 and w==[0] and v==(0,1):  # ..(01)^n 0 = ..0(10)^n -> strip all -> ..0
        raise Fail('w=0 with v=01: rewrite needed')
    if len(w)==0:
        if v==(1,0):
            # strip all v copies, continue on u
            while len(u)>=2 and u[-2:]==[1,0]: u=u[:-2]
            return PW(u,(0,0),[]) if False else ('finite',tuple(u))
        if len(w)==0 and v==(0,1): pass
    if len(w)<2 and len(w)>0 and not (w==[0] or w==[1]): raise Fail('?')
    # if w is short and its end interacts with v boundary, the ending of word: when w empty, word ends with v (or u when n=0!)
    if len(w)==0: raise Fail('w empty: word end depends on n (n=0 ends with u)')
    if len(w)==1: 
        # ends with v[1],w[0]; could be '10' if v[1]==1 and w==[0] -> depends on n=0 (u end) as well
        if w==[0] and (v[1]==1 or (len(u)>0 and u[-1]==1)): raise Fail('ending ambiguous')
    return PW(u,v,w,pw.k)
def ray_inv(pw):
    """apply inverse-C to ray pw(10)^inf; return canonical PW (or finite word)"""
    out,st=tr_pumped(INV,'C',pw)
    seen={};blocks=[]
    while st not in seen:
        seen[st]=len(blocks); o,st=tr(INV,st,(1,0)); blocks.append(o)
    j=seen[st]; pre=[b for bl in blocks[:j] for b in bl]; per=[b for bl in blocks[j:] for b in bl]
    w=list(out.w)+pre
    # normalise periodic tail to (10)^inf
    if per in ([1,0],[1,0,1,0]): pass
    elif per in ([0,1],[0,1,0,1]): w=w+[0]
    else: raise Fail('tail period %s'%per)
    return strip10(PW(out.u,out.v,w,out.k))
def flip_first(pw):
    if len(pw.u)==0: raise Fail('u empty')
    u=list(pw.u); u[0]^=1; return PW(u,pw.v,pw.w,pw.k)
# forward C halting test on finite word u v^n w (all n)
FWDC={}
# C pass as letter-to-letter with states A,B,C,D,I (D flips then I)
for (s,b),(o,t) in {('A',0):(1,'B'),('A',1):(0,'C'),('B',0):(1,'D'),('B',1):(0,'A'),
                    ('C',0):(0,'C'),('C',1):(1,'B'),('D',0):(1,'I'),('D',1):(0,'I'),
                    ('I',0):(0,'I'),('I',1):(1,'I')}.items(): FWDC[(s,b)]=(o,t)
def C_end_state(pw):
    _,s=tr_pumped(FWDC,'C',pw); return s
def parent_sym(x):
    """x: canonical PW representing coordinate b. Returns ('par',PW) or ('source',None)."""
    y=flip_first(x)          # d on the ray
    z=ray_inv(y)
    if isinstance(z,tuple): raise Fail('finite collapse')
    s=C_end_state(z)
    if s!='B': return ('par',z)           # finite C does not halt (ends in A,C,D,I)
    w=list(z.w)
    if len(w)<3: raise Fail('short w at 111 test')
    if w[-3:]==[1,1,1]: return ('par',PW(z.u,z.v,w[:-2],z.k))
    return ('source',z)
