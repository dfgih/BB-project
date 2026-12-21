"""Finite tests and arithmetic checks for the last fifteen cases, Python 3.10+."""
from check import rows, parse, states, HERE
from itertools import product
import json

decisions={i:'infinite' for i in (5,8,41,129,130,423,544,565,566,569)}
decisions[29]='halt'
decisions.update({i:'open' for i in (545,546,547,596)})
assert {d['id']:d['status'] for d in json.loads((HERE/'cases.json').read_text('ascii'))
        if d['id'] in decisions}==decisions

# Test complete configurations, with an optional arbitrary absolute head position.
def conf(s,h=0):
    l,r=s.split('[')
    q,r=r.split(']')
    return (states.index(q),h,{j:int(x) for j,x in enumerate(l+r,h-len(l)) if x!='0'})

def step(i,src,end,t=None,at=None,limit=1000000):
    m,initial=rows[i]
    matrix=parse(m)
    q,h,tape=conf(src or '['+initial+']')
    target,_,_=conf(end)
    for u in range(1,(t if t else limit)+1):
        x=matrix[3*q+tape.get(h,0)]
        assert x>=0,(i,src,u)
        if x>>3: tape[h]=x>>3
        else: tape.pop(h,None)
        q,h=x%4,h+(1 if x&4 else -1)
        if q==target and (t is None or u==t) and (at is None or h==at):
            if (q,h,tape)==conf(end,h): return u
    raise AssertionError((i,src,end,t,at))

step(5,None,'[A]00'+'1'*9+'2',65,-3)
for n in range(3,44):
    if n%6 in (1,3):
        a=4*n+(17 if n%6==1 else 13)
        step(5,'[A]00'+'1'*n+'2','[A]00'+'1'*a+'2')

# Case 8, local replacements. Keep an extra leading zero as a left block.
def back(l,s,r):
    return l[:-1]+'['+s+']'+l[-1]+r
for R in ('','11','012'):
    L='120'
    step(8,L+'[A]1'+R,L+'0[A]'+R,1)
    step(8,L+'[A]01'+R,L+'12[A]'+R,2)
    step(8,L+'[A]',back(L,'A','112'),7)
    step(8,L+'0[A]2'+R,back(L,'B','01'+R),2)
    step(8,L+'12[A]2'+R,L+'200[A]'+R,5)
    step(8,L+'[A]011'+R,L+'120[A]'+R,3)
    step(8,L+'[B]0'+R,back(L,'B','2'+R),1)
    for s in 'AB':
        U=('11' if s=='A' else '')+R
        step(8,back(L+'12',s,U),back(L,'A','11'+U),2)
        step(8,back(L+'02',s,U),back(L,'B','01'+U),2)
        step(8,back(L+'122',s,U),L+'200[A]'+U,5)

def clock29(e,u,b):
    assert b%2==0 and u>0
    q=(u-1)//6
    r=u-6*q
    v=b+10*q
    t=q*(12*b+72)+60*q*(q-1)
    if not e:
        assert r==6
        return t+11*v+61,None,v+10
    cost,extra,j=[(3*v+7,3,1),(5*v+14,5,0),(7*v+27,6,2),
                  (7*v+28,7,2),(9*v+43,9,1),(11*v+62,11,0)][r-1]
    x=v+extra
    ne=int(r!=3)
    return t+cost+x+(8,6,15)[j],(ne,x-(2 if j==2 else 1),4 if j==2 else 2),-ne

def x29(e,u,b): return '2'*e+'1'*u+'2'*b+'[D]'
step(29,None,x29(1,2,2),19,3)
for b in range(2,16,2):
    for u in range(1,26):
        t,w,h=clock29(1,u,b)
        step(29,x29(1,u,b),x29(*w),t,h+sum(w)-1-u-b)
        if u%6==0:
            t,_,a=clock29(0,u,b)
            step(29,x29(0,u,b),'[A]0'+'1'*a,t,-u-b-1)
w,L,t=(1,2,2),-2,19
for i in range(31):
    c,w,delta=clock29(*w)
    t+=c
    L+=delta
assert (t,w,L)==(1526924780697344,(0,40357398,4),-32)
c,w,a=clock29(*w)
assert w is None and (t+c,a,L-1)==(4241457739226329,67262334,-33)
print('29: work steps, nonzeros, head',t+c,a,L-1)

def v41(a,n):return '1'*a+'2'*n+'[D]'
def next41(a,n):
    assert a>0 and n>=1
    if a>n:return a-n-1,2*n+3,2*n*n+2*n+6
    if a==n:return 2*a-1,4,2*a*a+2*a+10
    if a==1:return n+2,3,4*n+22
    if (n-a)%2==0:return 2*a-3,n-a+6,2*a*a-2*a+4*n+18
    if a==2:return n+6,3,8*n+55
    return 2*a-5,n-a+10,2*a*a-6*a+8*n+52
a,n,t=1,3,15
step(41,None,v41(a,n),t,3)
for _ in range(936):
    a,n,c=next41(a,n)
    t+=c
assert (a,n,t)==(1831,910,387385069)
for a,n in product(range(1,25),repeat=2):
    b,m,c=next41(a,n)
    step(41,v41(a,n),v41(b,m),c)

for i in (129,130):
    step(i,None,'1'*14+'[B]',109+(i==130),11+(i==130))
for m in range(14,80,4):
    step(129,'1'*m+'[B]','1'*(3*m-4)+'[B]',3*m*m-3*m-13)

def words(n):
    return (''.join(w) for l in range(n+1) for w in product('12',repeat=l))
step(423,None,'[B]1122',12,0)
for word in words(10):
    if not word.startswith('1') or '2' not in word: continue
    ones,u=word.split('2',1)
    a=len(ones)
    if '2' in u:
        b,v=u.split('2',1)
        m,V,c=len(b)+2,'1'+v,a+len(b)+4
    elif u: m,V,c=len(u),'1122',a+len(u)+8
    else:continue
    if m%2: dest,t=ones+'12'*(m//2)+V,c+m+3*(a-1)+3
    else:dest,t='12'+ones[1:]+'12'*(m//2-1)+V,c+m+7*(a-1)+1
    step(423,'[B]'+word,'[B]'+dest,t,0)
print('5, 8, 41, 129, 130, 423: finite entries and return tests passed')

def F(m,j,k): return '1'*m+('12'*j)[int(m==-1):]+'21'*k+'[B]'
def resolve(i,m,j,k):
    if j==0:
        if m==0:return '[C]0'+'1'*(2*k)+'2'
        if m==1:return F(2*k+1,0,2 if i==544 else 3)
        return F(m-2,k,2)
    if m>=2 or (m==1 and j>=2):return F(m-2,j-1,k+3)
    if i==544:
        if m==1:return F(2*k+6,0,0)
        if m==0:return F(2*j-1,0,k+3)
        assert j>=2
        return F(2*j+2*k+4,0,0)
    if m==1:return F(2,0,k+2)
    if m==0:return F(2*k+5,0,0) if j==1 else F(1,j-2,k+3)
    return F(0,0,k+2) if j==1 else F(2*j-2,0,k+4)
for i in (544,547):
    for m,j,k in product(range(-1,7),range(9),range(9)):
        if m==-1 and j<(2 if i==544 else 1):continue
        step(i,F(m,j,k),resolve(i,m,j,k),limit=500)
step(544,None,F(16,0,0),166,12)
step(547,None,F(2,0,10),299,19)
for i in (545,546):
    def return_pair(m,k):
        eta=2*(i-545)
        if m==0:return 2*k+1,None
        if m==1:return 4*k+21,(2*k+1,3)
        h=k//2
        r=2+3*h
        t=4*k+10+(30+eta)*h+12*h*(h-1)
        if k%2==0:return t,(m-2,r)
        if m==2:return t+6*r+7+eta,None
        if m==3:return t+8*r+13+eta,(2*r+5,0)
        return t+8*r+25+eta,(m-3,r+4)
    step(i,None,F(1,0,0),1,1)
    for m,k in product(range(10),range(20)):
        t,w=return_pair(m,k)
        if w:step(i,F(m,0,k),F(w[0],0,w[1]),t)
        else:
            # At the reported first missing slot C0.
            v=parse(rows[i][0])
            from collections import defaultdict
            tape=defaultdict(int,enumerate(map(int,'1'*m+'21'*k)))
            q,h=1,m+2*k
            for _ in range(t):
                x=v[3*q+tape[h]]
                assert x>=0
                tape[h]=x>>3
                h+=1 if x&4 else -1
                q=x%4
            assert q==2 and tape[h]==0
    w=1,0
    for j in range(2472):
        if j==20: assert w==(6167,3)
        _,w=return_pair(*w)
    assert w[0]==1 and w[1].bit_length()==1438 and w[1]%10000==533
print('544, 545, 546, 547: local returns passed. 545 and 546 reached node 2472.')
step(565,None,'12202[B]',19,3)
step(566,None,'121202[B]',36,4)
def suffix565(l):
    q,h,tape=conf(l+'202[B]')
    matrix=parse(rows[565][0])
    for _ in range(500):
        x=matrix[3*q+tape.get(h,0)]
        assert x>=0
        tape[h]=x>>3
        h+=1 if x&4 else -1
        q=x%4
        if q==1 and h==1:
            assert [tape.get(x,0) for x in (-2,-1,0)]==[2,0,2]
            assert all(k<=0 or not v for k,v in tape.items())
            return
    raise AssertionError(l)
for l in product('012',repeat=7):suffix565(''.join(l))
def w569(n):return '1'*n+'2'+'12'*n+'[A]'
step(569,None,w569(3),156,6)
for n in range(3,40):step(569,w569(n),w569(n+1),6*(n+1)*(n+2),2)
def Y(u,v):
    return back(u or '0','D',v)
def K(u):
    return u+'21[B]'
for u,v in product(words(5),repeat=2):
    if not u:
        a,d,z=v.partition('2')
        end,t=Y(a,'111'+z),len(a)+10+(0 if d else 2)
    elif u[-1]=='2':end,t=Y(u[:-1],'2'+v),1
    elif v.startswith('2'):end,t=Y(u[:-1],'11'+v[1:]),3
    elif not v:end,t=K(u[:-1]),2
    elif len(v)==1:end,t=K(u[:-1]+'21'),6
    else:end,t=Y(u[:-1]+'21'+v[1],v[2:]),2
    step(596,Y(u,v),end,t)
for u in words(9):
    z=u
    while z.endswith('21'):z=z[:-2]
    r='21'*((len(u)-len(z))//2+1)
    if not z:end,t='[C]01'+r,5
    elif z.endswith('2'):end,t=Y(z[:-1],'11'+r),6
    elif z.endswith('11'):end,t=Y(z[:-2],'111'+r),11
    else:end,t='[A]021'+r,6
    step(596,K(u),end,t+len(u)-len(z))
print('565, 566, 569, 596: suffix, clock and local word tests passed.')
print('Finite checks complete. Infinite trajectories require the accompanying inductions.')

