"""Finite checks for the 14 reductions. Run with Python 3.10+ and assertions."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Assertions are required.")
root = Path(__file__).resolve().parents[1]
index = (root / 'index.txt').read_text('ascii').splitlines()
cases = {r['id']: r for r in json.loads((root / 'cases.json').read_text('ascii'))}
states = 'ABCD'
tables = {}
tests = 0

def read(table):
    return {q+str(i): row[3*i:3*i+3] for q,row in zip(states,table.split('_'))
            for i in range(3)}

def run(table, word, state, steps=None, returns=1, slots=None):
    """Head starts at x=0 immediately after word. Compare all nonzeros."""
    d = dict(enumerate(word, -len(word)))
    h = 0
    for t in range(steps if steps is not None else 10000):
        key = state+d.get(h,'0')
        if slots is not None:
            assert slots[2*t:2*t+2] == key, (word,t,key,slots)
        a,m,state = table[key]
        assert a!='-'
        if a=='0':
            d.pop(h,None)
        else:
            d[h] = a
        h += 1 if m=='R' else -1
        if steps is None and state=='B' and h>max(d,default=h):
            returns -= 1
            if not returns:
                break
    else:
        assert steps is not None
    if slots is not None:
        assert len(slots)==2*steps
    return h,state,d

def check(i,word,n,end,dx=None,q='B',p='B',after='',slots=None,returns=1):
    global tests
    h,u,d = run(tables[i],word,q,n,returns,slots)
    assert dx is None or h==dx, (i,word,h,dx)
    assert (u,d)==(p,dict(enumerate(end+after,h-len(end)))), (i,word,u,d,end)
    tests += 1

def entry(i,n,h,word):
    table,s = index[i-1].split()
    r = cases[i]
    swap = str.maketrans('A'+s,s+'A')
    assert r['initial']==s
    raw = '_'.join(table.split('_')[states.index(j)] for j in states.translate(swap)).translate(swap)
    assert raw==r['A_table'] and sha256(raw.encode('ascii')).hexdigest()==r['sha256']
    assert r['status']==('infinite' if i in (496,497) else 'halt')
    assert run(read(raw),'','A',n)==(h,'B'.translate(swap),dict(enumerate(word,h-len(word))))
    tables[i] = read(table.replace('---','1RZ'))
    check(i,'',n,word,h,q=s)

eight = {470:(5365,117,124),471:(5366,116,124),475:(1332,56,59),
         476:(1330,56,59),477:(1330,56,59),492:(5483,117,124),
         493:(5484,116,124),494:(45,5,10)}

for i,(n,x,m) in eight.items():
    entry(i,n,x,'1'*m)
    d = 2 if i>=492 else 0
    assert tables[i]['B0']==('2RC' if d else '1LC')
    for k in range(12):
        w = '21'*k
        j = 'B0'+('C0A2' if d else '')+'C1A2'*k
        z = 'D0'+'C1A2'*k
        for u in ('','2112'):
            check(i,u+'11'+w,4*k+5+d,u+'1'+w+'21',1,p='D',
                  slots=j+'C1'+'A1D1'*(k+1)+'A1')
            check(i,u+'11'+w,4*k+10,u+'12'*k+'2121',2,q='D',
                  slots=z+'C1'+'A1D1'*(k+1)+'A2C2D1A1D1A0')
            check(i,u+'12'+w,4*k+6+d,u+w+'2121',2,
                  slots=j+'C2D1'+'A1D1'*(k+1)+'A0')
            check(i,u+'111'+w,4*k*k+26*k+33+d*(k+2),u+'21'*(2*k+4),2*k+5)
        check(i,'1'+w,4*k+5+d,'1'*(2*k+3),1,slots=j+'C1A0'+'B1'*(2*k+2))
        check(i,'1'+w,4*k+4,'1'*(2*k+2),0,q='D',after='2',
              slots=z+'C1A0'+'B1'*(2*k+1))
    def total(a):
        return 64*((4**a-1)//3)+(4*d-24)*(2**a-1)-(7+2*d)*a
    for r in range(13):
        k = 4*(2**r-1)
        assert total(r+1)-total(r)==4*k*k+26*k+33+d*(k+2)
    if m%3==1:
        a=m//3
        n += total(a)+16*(2**a-1)+5+d
        m=2**(a+3)-5
    a,r=divmod(m,3)
    assert r==2 and a in (19,(2**44-7)//3)
    if a==19:
        print(i,'missing time, score',n+total(a)+32*(2**a-1)+13+d,2**(a+3)-3)
    else:
        print(i,'last phase starts at',n,'a =',a,'delta =',d)

entry(490,9,1,'1111')
entry(556,834,36,'2'*40+'21')
for i,d in ((490,0),(556,2)):
    for k in range(d//2,16):
        w = '21'*k
        j = ('B0'+'C1A2'*k if not d else 'B0B1D2D0A2'+'C1A2'*(k-1))
        h = j+'C2D1'+'A1D1'*k+'A1D2D0A2'+'C1A2'*(k+1)
        check(i,'221212'+w,8*k+20+d,'22'+w+'21'*4,4,
              slots=h+'C2D1'+'A1D1'*(k+2)+'A1D0A1D1A0')
        if i==490:
            check(i,'11'+w,4*k+10,'12'*k+'2121',2,
                  slots=j+'C1'+'A1D1'*(k+1)+'A2C2D1A1D1A0')
            check(i,'1'+w,4*k+5,'1'*(2*k+3),1,p='Z',
                  slots=j+'C1A0'+'B1'*(2*k+1)+'B2')
        else:
            check(i,'22'+w,4*k+12,'22'+'12'*(k-1)+'2121',2,
                  slots=j+'C2D2D1'+'A1D1'*k+'A2C2D1A1D1A0')
            check(i,'2212'+w,8*k+19,'2'+w+'21'*3,3,
                  slots=h+'C2D2D1'+'A1D1'*(k+2)+'A0')
            check(i,'2'+w,8*k+13,'2'*(2*k+2)+'11',1,p='Z',
                  slots=j+'C2D0A0'+'B1D1A0'*(2*k+2)+'B2')
t,k=9,0
for m in (4,27):
    for _ in range(m//2):
        t+=4*k+10+sum(8*(2+4*i)+20 for i in range(k//2))
        k=2*k+2
    if m==4:
        assert (t,k)==(73,6)
        check(490,'21'*6,234,'1'*27,12)
        t+=234
        k=0
assert (t+4*k+5,2*k+3)==(357946986,32767)
t,k,m=834,1,40
for _ in range(78):
    a=(k-1)//2
    t+=4*k+12+38*a+16*a*(a-1)
    if k%2==0:
        t+=8*(2*k-2)+19
        m-=1
        k=2*k+1
    else:
        k*=2
assert m==1 and k==(4**40-1)//3
assert (t+8*k+13,2*k+4)==(216518761086059691585737489157679147059100488208,805950546409752783137454)

entry(498,111,13,'1'*14)
for k in range(14):
    w='21'*k
    u='212'
    j='D0B0C0'+'C1A2'*k
    f='B0'+'C1A2'*k
    b='A1D1'*(k+1)
    check(498,u+'11'+w,4*k+5,u+'1'+w+'21',1,p='D',slots=f+'C1'+b+'A1')
    check(498,u+'12'+w,4*k+6,u+w+'2121',2,slots=f+'C2D1'+b+'A0')
    check(498,u+'122'+w,4*k+7,u+w+'2121',1,p='D',slots=f+'C2D2D1'+b+'A1')
    check(498,u+'11'+w,4*k+12,u+'12'*k+'2121',2,q='D',p='D',
          slots=j+'C1'+b+'A2C2D1A1D1A1')
    check(498,u+'12'+w,4*k+11,u+'2'+'12'*k+'2121',3,q='D',
          slots=j+'C2D1'+'A1D1'*k+'A1D2D1A1D1A0')
    check(498,'1'+w,4*k+7,'1'*(2*k+3),1,q='D',p='Z',after='1',
          slots=j+'C1A0'+'B1'*(2*k+1)+'B2')
t,k=111,0
for _ in range(3):
    a=k//2
    t+=8*k+20
    for r in range(a+1):
        j=6*2**r-4
        t+=4*j*j+22*j+26
    k=12*2**a-4
assert k==12*2**94-4
assert (t+8*k+16,2*k+6)==(75325220824640169166029473078016628018142679308007150502001,475368975085586025561263702014)

def S(m,k):
    return '2'*m+'11'+'21'*k
entry(573,74,10,S(2,4))
for k in range(2,16):
    for m in range(6):
        if m>=2:
            check(573,S(m,k),8*k+87,S(m-3,k+7),11)
        elif m==1:
            check(573,S(1,k),6*k+71,'1',-2*k-3,p='Z',after='1'*(2*k+13))
        else:
            check(573,S(0,k),12*k+139,S(2*k+8,4),15)
m,k,t=2,4,74
for stage in (2,30,156,744,3488,16298,76078):
    assert m==stage
    b,r=divmod(m,3)
    b+=int(r==2)
    t+=b*(8*k+87)+28*b*(b-1)
    k+=7*b
    if r==1:
        break
    t+=12*k+139
    m,k=2*k+8,4
assert r==1 and (t+6*k+71,2*k+14)==(18876953707,355048)

entry(496,168,12,'1'*14)
def F(b,l,k):
    assert b>=0 or (b==-1 and l>=1)
    return ('1'*b+'12'*l if b>=0 else '2'+'12'*(l-1))+'21'*k
for k in range(8):
    for m in range(1,10):
        check(496,F(m,0,k),None,F(m-2,k,2) if m>=2 else '1'*(2*k+3))
    for b,l in product(range(-1,7),range(1,7)):
        w=F(b,l,k)
        check(496,w,None,F(b-2,l-1,k+3) if b>=2 or b==1 and l>=2 else '1'*(len(w)+1))
assert pow(3,60,5005)==pow(4,30,5005)==1
for n,j in product(range(60),range(30)):
    assert (92*4**j-3**n)%5005 not in (5,5004)

X='11'
entry(497,950,34,X*8+'2'+X*9)
for k in range(6):
    for n in range(4):
        for parts in product((X,'2'),repeat=n):
            z=''.join(parts)
            check(497,z+X+'21'*k,None,z+'12'*k+'2121')
            for l in range(1,5):
                i=z.rfind(X)
                goal=(z[:i]+z[i+2:]+'12'*(l-1)+'21'*(k+3) if i>=0
                      else z+X*(l-1)+'2'+X*(k+1))
                check(497,z+'12'*l+'21'*k,None,goal)
    for c,a in product(range(3),range(3,7)):
        check(497,'2'*c+X*a+'2'+'21'*k,None,
              '2'*c+X*(a-3)+'2'+'12'*(k+1)+'21'*5,returns=3)
assert min(i for i in range(1,17) if pow(3,i,17)==1)==16
assert pow(2,12,455)==pow(3,12,455)==1
for c,ok in [(2,[(1,0,2),(1,2,1)]),(4,[(5,1,5)])]:
    assert [(r,i,t) for r,i,t in product(range(12),repeat=3)
            if (17*2**r+c-(3**i+3)*3**t)%455==0]==ok
assert len(tables)==14
print('OK: 14 entries,',tests-14,'sample transitions, arithmetic and residue checks.')
