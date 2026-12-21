"""Finite, deterministic spot checks of the tables in tables.json (Python 3.10+).
The transfinite arguments and the all-input contracts are in the proofs.
"""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json

if not __debug__:
    raise SystemExit('Run without -O')
DB = json.loads(Path(__file__).with_name('tables.json').read_text('utf8'))
tables = {}
for side in ('new', 'baseline'):
    for tag, info in DB[side].items():
        code = info['table']
        assert sha256(code.encode('ascii')).hexdigest() == info['sha256']
        rows = code.split('_')
        n, m = info['states'], info['symbols']
        assert len(rows) == n and all(len(r) == 3*m for r in rows)
        names = info['logical_states']
        digits = info['logical_symbols']
        sign = info['direction']
        assert sign in (1,-1) and len(set(names)) == len(names) == n
        assert sorted(digits) == list('0123456'[:m]) and digits[0]=='0'
        inst = {}
        for s, row in zip(names, rows):
            for i, a in enumerate(digits):
                w, d, p = row[3*i:3*i+3]
                if w+d+p == '---':
                    continue
                assert w in digits and d in 'RL' and (p=='Z' or 0 <= ord(p)-65 < n)
                inst[s,a] = digits[int(w)], sign * (1 if d=='R' else -1), ('Z' if p=='Z' else names[ord(p)-65])
        halts = sum(t[2]=='Z' for t in inst.values())
        assert halts == info['halt'] and len(inst)-halts == info['working']
        assert (halts == 1) if side=='new' else True
        tables[tag] = (names[0],inst)
        print(tag, f'{n}x{m}', 'working/halt/missing', len(inst)-halts, halts, m*n-len(inst), info['sha256'])

def cells(word, pos=0):
    return {i:a for i,a in enumerate(word,pos) if a != '0'}

class Run:
    def __init__(self, tag, word='', pos=0, head=0, state=None):
        start, self.inst = tables[tag]
        self.s, self.h, self.t, self.cost = state or start, head, cells(word,pos), 0
        self.tag = tag

    def go(self, number):
        s,h,t,inst = self.s, self.h, self.t, self.inst
        for _ in range(number):
            w,d,s = inst[s,t.get(h,'0')]
            if w=='0':
                t.pop(h,None)
            else:
                t[h]=w
            h+=d
        self.s,self.h,self.cost = s,h,self.cost+number
        return self

    def expect(self, word, pos, head, state='H'):
        assert self.s==state and self.h==head and self.t==cells(word,pos), (
            self.tag, self.cost, self.s, self.h, sorted(self.t.items()), state, head, word, pos)
        return self

    def to(self, word, pos, head, state='H', limit=10000):
        target = cells(word,pos)
        for i in range(1,limit+1):
            self.go(1)
            if self.s==state and self.h==head and self.t==target:
                return i
        raise AssertionError((self.tag,state,head,word,limit))

def enc(v):
    return ('2' if v else '')+''.join('3'*(1+max(0,u-w))+'2'*(1+max(0,w-u)) for u,w in zip(v,v[1:]))

def decode(raw):
    v = []
    level = 0
    for i,letter in enumerate(raw):
        level += 1 if letter=='2' else -1
        if letter=='2' and raw[i+1:i+2]!='2':
            v.append(level-1)
    assert v and v[0]==0 and min(v)==0 and raw.rstrip('3')==enc(v)
    return v, len(raw)-len(enc(v))

def step(v,e,fuel):
    w=enc(v)
    if v[-1]==0:
        out=w[:-1]
        return out, fuel+e+1
    p=max(i for i,u in enumerate(v) if u<v[-1])
    left=enc(v[:p+1])
    block=w[len(left):-1]+'32'
    tail=block*((e+fuel)//len(block)+3)
    end=tail.index('2',max(1,e+fuel-1))
    return left+block+tail[:end],1

starts = {
    # moves, left fence, left position, v, e, prefix outside fence, rounds
    'S57':(330,'6',-3,[0,5,5],1,'',17),
    'T66':(1597,'0',-4,[0,18],0,'',54),
    'D67':(227,'0',-4,[0,6],0,'',18),
    'D7':(208,'0',-2,[0,7],0,'',21),
    'W8':(1818,'0',-26,[0,21,26,20,20],1,'',100),
    'W10':(1299,'0',3,[0,4,0,0,0],1,'1111',200),
    'L10':(796,'0',-10,[0,5,8,4,4],1,'',10),
}
starts['E8']=starts['F9']=starts['W8']
for tag,(t,f,base,v,e,left,rounds) in starts.items():
    p=base-len(left)
    raw=enc(v)+'3'*e
    k=1
    machine=Run(tag).go(t).expect(left+f+raw+'1',p,base+len(raw))
    print(tag,'blank',t,'head',machine.h,'sequence',v,'tail',e,'width',len(raw)+1)
    for _ in range(rounds):
        raw,k=step(v,e,k)
        machine.to(left+f+raw+'1'*k,p,base+len(raw),limit=300000)
        v,e=decode(raw)
    if tag in ('W8','E8','F9'):
        assert machine.cost==148456 and v[:3]==[0,21,26] and len(raw)+k==143
    if tag=='W10':
        assert machine.cost==313576 and v[:10]==[0,3,3]+[6]*7 and len(raw)+k==214
    print(tag,'rounds',rounds,'at',machine.cost,'width',len(raw)+k,'prefix',v[:10])

for tag,fs in {'S57':'6','T66':'0','D67':'06','D7':'06','W8':'0','W10':'0','E8':'04','F9':'04','L10':'04'}.items():
    for f in fs:
        count=0
        for size in range(4):
            for u in product(range(4),repeat=size):
                v=(0,)+u
                for e,k in product((0,2),(1,3,11)):
                    w=enc(v)+'3'*e
                    machine=Run(tag,'5'+f+w+'1'*k,-1,len(w),'H')
                    raw,n=step(v,e,k)
                    machine.to('5'+f+raw+'1'*n,-1,len(raw),limit=5000)
                    count+=1
        print(tag,'one-round cases on fence',f,count)

for k in range(2,51):
    a='1'*k
    seed='23'+'2'*(k-1)+'1'
    cost=k*k+6*k+8
    Run('S57','6'+a,state='H').go(1).expect('1'+a,0,1,'Z')
    Run('T66','0'+a,state='H').go(7).expect('225'+a[1:],-1,3,'Z')
    if k%2:
        Run('D67','0'+a,state='H').go(k+14).expect('22'+'6'*k+'11',-1,k)
    Run('D67','22666'+a,head=4,state='H').go(3*k+6).expect('226232'+'2'*(k-1)+'1',0,k+4)
    Run('D67','226'+a,head=2,state='H').go(2).expect('213'+a,0,2,'Z')
    Run('D7','0'+a,state='H').go(k+26).expect('4'+'5'*(k-1)+'6111',0,k)
    Run('D7','456'+a,head=2,state='H').go(cost).expect('46'+seed,0,k+2)
    Run('D7','46'+a,head=1,state='H').go(2).expect('16'+a,0,1,'Z')
    Run('W10','110'+a,head=2,state='H').go(cost).expect('10'+seed,0,k+2)
    for tag in ('E8','F9'):
        init='5'+('1' if tag=='E8' else '6')*(k+1)+('' if tag=='E8' else '11')+'4111'
        Run(tag,'0'+a,state='H').go(k+(38 if tag=='E8' else 46)).expect(init,-2,len(init)-6)
        Run(tag,'544'+a,head=2,state='H').go(cost).expect('54'+seed,0,k+2)
        Run(tag,'514'+a,head=2,state='H').go(k+26).expect('5'+'4'*(k+2)+'111',0,k+2)
    Run('E8','54'+a,head=1,state='H').go(3).expect('51'+a,0,2,'Z')
    Run('F9','5664'+a,head=3,state='H').go(k+30).expect('56'+'1'*(k+1)+'4111',0,k+3)
    Run('F9','564'+a,head=2,state='H').go(5).expect('221'+a,0,3,'Z')
    if k>=4:
        Run('L10','0'+a,state='H').go(k+9).expect('16'+'5'*(k-2)+'11',0,k-1)
    Run('L10','1'+a,state='H').go(1).expect('1'+a,0,1,'Z')
print('ticket changes and exits, k=2..50, odd k for D67 setup')
Run('D67','0111',state='H').go(109).expect('213'+'1'*7,-1,1,'Z')

for k in range(1,45):
    carry='1653'
    l=len(carry)
    r=Run('L10',carry+'6'+'1'*k,head=l,state='H')
    if k<3:
        r.to(carry+'1111',0,l-1)
    else:
        r.to(carry+'423'+'2'*(k-2)+'1',0,l+k)
    for d in range(1,18):
        h='6'+'5'*d
        if d==1:
            want='6'*(k+1)+'3'
        else:
            m=h[:-1]
            want=(m+'6')*(k//(d+1))+m+'3'+m
        Run('L10',carry+h+'1'*k,head=l+d,state='H').to(carry+want+'1',0,l+len(want)-1)
print('L10 base task 1..44 and',17*44,'positive task expansions with live left prefix')

# The two C-start cuts and the four passes of the inherited six-symbol tables.
Run('W57').go(55).expect('324444664',-5,-3,'B')
for r in range(1,7):
    for w in range(6):
        pref='5'*r+'3'*(2*w+1)+'22'
        c=r+2*w+3
        Run('W57',pref+'315',head=c,state='B').go(4).expect('5'*r+'3'*(2*w+1)+'21315',0,c,'Z')
        moved=Run('W57',pref+'000315',head=c,state='B').go(4*w+12)
        assert moved.s=='B' and sorted(moved.t)==list(range(min(moved.t),max(moved.t)+1))
        moved.expect('5'*(r+2*w+3)+'221315',min(moved.t),max(moved.t)-3,'B')
        lead='5'*r+'22'
        mid='5'*r+'3'*(2*r+1)+'2'
        start=Run('W57',lead+'1315',head=r+2,state='B')
        # Original suffix 315 stays fixed, with two commands 16 just before it.
        start.to(mid+'16315',r+1-len(mid),r+1,'B')
print('W57 blank 55 and third-zero, reflection, halt interfaces')
Run('W66').go(12413).expect('4'+'5'*101+'4',-94,-95,'C')
for l in range(1,5):
    for v in product(range(4),repeat=l):
        bits=''.join('4'+'5'*i for i in v)
        test=Run('W66',bits[::-1],1,state='C')
        if sum(v)==0:
            test.go(l+2).expect('1'*(l+2),0,l+2,'Z')
            continue
        j=max(i for i in range(l) if v[i]>0)
        p=max([-1]+[i for i in range(j) if v[i]<v[j]])
        d=v[p+1:j]+(v[j]-1,)
        block=''.join('4'+'5'*i for i in d)
        add=(block*(l+1))[:l-j+1]+'4'*sum(d)
        out=bits[:len(bits)-(l-j)]+add
        for _ in range(10000):
            test.go(1)
            if test.s=='C' and test.h not in test.t:
                break
        test.expect(out[::-1],1+len(bits)-len(out),len(bits)-len(out),'C')
print('W66 blank 12413 and 340 cuts / exits')
c=Run('W76').go(25).expect('1',-3,1,'D')
c.go(31).expect('100003333',-3,0,'D')
c.go(26).expect('1005555503',-3,4,'E')
for h in range(3,18):
    # Empty left span of length 2 between the run and the stop marker.
    Run('W76','10000'+'3'*(h-2),head=3,state='D').go(6+5*(h-2)).expect(
        '100'+'5'*(h-1)+'03',0,h+1,'E')
    Run('W76','1420'+'3'*(h-2),head=2,state='E').to('10'+'3'*h,0,1,'Z')
print('W76 blank 25,56,82, chain and two-root interfaces')

# Arithmetic checks are on finite prefixes and inequalities only.
def advance(v,e,k):
    raw,k=step(v,e,k)
    if not raw.rstrip('3'):
        return [],len(raw),k
    v,e=decode(raw)
    return v,e,k

v,e,k=[0,1],0,1
while v:
    v,e,k=advance(v,e,k)
assert e+k==7
for a in range(3,65):
    v,e,k=[0,a+2],0,1
    for _ in range(a+4):
        v,e,k=advance(v,e,k)
    assert v==[0,a,a,2*a,2*a] and len(enc(v))+e+k==2*a+11
    width=5*a+10
    v=[0,a,a,a+1]
    v,e,k=advance(v,0,width-len(enc(v)))
    assert v[:2*a+5]==[0]+[a]*(2*a+4)
    if a==3:
        continue
    s=2*a*a+6*a+11
    row=[]
    for z,q in ((a-1,a+2),(a-2,21),(a-3,132)):
        v=[0,a,a,z+1]
        raw,new=step(v,0,s-len(enc(v)))
        block=''.join(enc([0,a,a,z])[1:])
        assert len(block)==2*a+6-z and raw[1:].startswith(block*q)
        assert (s-1)//len(block)>=q
        s+=1+(q-1)*(2*a+z)+3*z*q*(q-1)//2
        row.append(s)
    assert (s-1)//(2*a+6)-1>=a+600
    if a==4:
        print('a=4 lower widths',row)
assert 7**15>10*6**15 and 7**200>200**3*6**200
assert 7*(7**264-6**264)>265**5*6**264
print('a=3..64 boot, a=4..64 arithmetic, cubic-growth constants')

def boost(u, chain):
    for length,q in chain:
        assert u//length-1>=q,(u,length,q)
        u=length+(7*length*(7**q-6**q))//6**q
    assert u>10**35
    return u

assert boost(1276,[(52,23),(50,200),(48,600)])>10**35
assert boost(206,[(20,9),(18,20),(16,100),(14,600)])>10**35
s=59
for j,q in ((8,1),(7,3),(6,7)):
    assert (s+3)//(2*j+10)-1>=q
    s+=5+5*(j-1)*q
assert s==374 and boost(s-1,[(20,17),(18,90),(16,600)])>10**35
print('W8, W10, L10: retained the first period in every width estimate')
print('All finite checks passed.')
