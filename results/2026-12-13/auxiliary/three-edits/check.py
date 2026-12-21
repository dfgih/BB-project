"""Three edits in the Kropitz table. Python 3.10+, standard library only."""
from pathlib import Path
from collections import Counter, defaultdict, deque
from hashlib import sha256
import itertools, json, argparse, ctypes
HERE = Path(__file__).resolve().parent
states = "ABCD"
base = '1RB1RD1LC_2LB1RB1LC_---1LA1LD_0RB2RA2RD'
if not __debug__: raise SystemExit('Do not disable assertions.')
def parse(m):
    s=m.replace('_','')
    return [-1 if s[i]=='-' else 8*int(s[i])+4*(s[i+1]=='R')+states.index(s[i+2])
            for i in range(0,36,3)]
def render(v):
    return '---' if v<0 else str(v//8)+'LR'[(v>>2)&1]+states[v%4]
def text(v):
    return '_'.join(''.join(map(render,v[j:j+3])) for j in range(0,12,3))
def physical(m,q):
    rename=str.maketrans('A'+q,q+'A')
    return '_'.join(m.split('_')[states.index(i)] for i in states.translate(rename)).translate(rename)
def digest(m):
    return sha256(m.encode('ascii')).hexdigest()
def work(m):
    return {(i,a) for i,a in enumerate(parse(m)) if a>=0}
def original(m,q):
    return physical(m,q)
rows={i:tuple(line.split()) for i,line in enumerate((HERE/'index.txt').read_text('ascii').splitlines(),1)}

# History: remember the last h writes, optionally following the adjacent tag.
def history(m,Q='D',n=4,cap=5000,hist=2,style=0):
 R=defaultdict(set);L=defaultdict(set)
 wantL=defaultdict(set);wantR=defaultdict(set)
 blank=(0,)*n
 L[blank].add(0);R[blank].add(0)
 todo=deque([(ord(Q)-65,0,blank,blank)]);seen=set()
 inst=[m.replace('_','')[3*i:3*i+3] for i in range(12)]
 sym=[0]+[int(v[0]) if v!='---' else 0 for v in inst]
 while todo:
  key=todo.pop()
  if key in seen:continue
  seen.add(key)
  if len(seen)>cap:return False
  q,a,l,r=key
  i=3*q+sym[a%13]+1
  w,di,p=inst[i-1]
  if w=='-':return False
  p=ord(p)-65
  old= a if style==0 else (l[0] if di=='R' else r[0]) if style==1 else (r[0] if di=='R' else l[0])
  b=i+13*(old%(13**(hist-1)))
  if di=='L':
   nr=(b,)+r[:-1]
   if r[-1] not in R[nr]:
    R[nr].add(r[-1])
    for x,y,z in wantR[nr]:todo.append((x,y,z,nr[1:]+(r[-1],)))
   wantL[l].add((p,l[0],nr))
   for z in L[l]:todo.append((p,l[0],l[1:]+(z,),nr))
  else:
   nl=(b,)+l[:-1]
   if l[-1] not in L[nl]:
    L[nl].add(l[-1])
    for x,y,z in wantL[nl]:todo.append((x,y,nl[1:]+(l[-1],),z))
   wantR[r].add((p,r[0],nl))
   for z in R[r]:todo.append((p,r[0],nl,r[1:]+(z,)))
 return len(seen)


# Stack windows augmented by additive residues.
def weighted(m,Q,n,cap,W,mod,start=0):
 R=defaultdict(set);L=defaultdict(set)
 wantL=defaultdict(set);wantR=defaultdict(set)
 blank=(0,)*n
 L[blank,0].add(0);R[blank,0].add(0)
 todo=deque([(ord(Q)-65,0,blank,blank,0,0)]);seen=set()
 inst=[m.replace('_','')[3*i:3*i+3] for i in range(12)]
 sym=[0]+[int(v[0]) if v!='---' else 0 for v in inst]
 if isinstance(W,str):
  wt=[0]+[int(w[1]=="L") if W=="L" else int(w[1]=="R") if W=="R" else int(chr(65+j//3) in W) for j,w in enumerate(inst)]
 else:wt=[0]+[W[b] for b in sym[1:]]
 tape={};q=ord(Q)-65;h=0
 for i in range(start):
  a=tape.get(h,0)
  b=3*q+sym[a]+1
  w,di,p=inst[b-1]
  if w=='-':return False
  tape[h]=b;h+=1 if di=='R' else -1;q=ord(p)-65
 def insert(store,word):
  e=0;u=blank
  for a in reversed(word):
   v=(a,)+u[:-1];e=(e+wt[a])%mod
   store[v,e].add(u[-1]);u=v
  return u,e
 l,e=insert(L,[tape.get(j,0) for j in range(h-1,min(tape,default=h)-1,-1)])
 r,f=insert(R,[tape.get(j,0) for j in range(h+1,max(tape,default=h)+1)])
 todo=deque([(q,tape.get(h,0),l,r,e,f)])
 while todo:
  q,a,l,r,e,f=key=todo.pop()
  if key in seen:continue
  seen.add(key)
  if len(seen)>cap:return False
  b=3*q+sym[a]+1;w,di,p=inst[b-1]
  if w=='-':return False
  p=ord(p)-65
  if di=='L':
   nr=(b,)+r[:-1]; nf=(f+wt[b])%mod;ne=(e-wt[l[0]])%mod
   if r[-1] not in R[nr,nf]:
    R[nr,nf].add(r[-1])
    for x,y,z,g,h in wantR[nr,nf]:todo.append((x,y,z,nr[1:]+(r[-1],),g,h))
   wantL[l,e].add((p,l[0],nr,ne,nf))
   for z in L[l,e]:todo.append((p,l[0],l[1:]+(z,),nr,ne,nf))
  else:
   nl=(b,)+l[:-1];ne=(e+wt[b])%mod;nf=(f-wt[r[0]])%mod
   if l[-1] not in L[nl,ne]:
    L[nl,ne].add(l[-1])
    for x,y,z,g,h in wantL[nl,ne]:todo.append((x,y,nl[1:]+(l[-1],),z,g,h))
   wantR[r,f].add((p,r[0],nl,ne,nf))
   for z in R[r,f]:todo.append((p,r[0],nl,r[1:]+(z,),ne,nf))
 return len(seen)

# Stack automata with repeated-suffix folding.
def folded(m,Q,N,p,cap,mode,obs,start):
 T=[m.replace('_','')[3*i:3*i+3] for i in range(12)]
 sym=[0]+[int(v[0]) if v!='---' else 0 for v in T]
 labels=[0]+[1+(i if obs==1 else int(v[0]) if obs==0 else 3*(v[1]=='R')+int(v[0])) if v[0]!='-' else 0 for i,v in enumerate(T)]
 tape={};q=ord(Q)-65;h=0
 for t in range(start):
  a=tape.get(h,0);b=3*q+sym[a]+1
  w,di,u=T[b-1]
  if w=='-':return
  tape[h]=b;h+=1 if di=='R' else -1;q=ord(u)-65
 graph=[defaultdict(set),defaultdict(set)]
 waiting=[defaultdict(set),defaultdict(set)]
 todo=[]
 cache={}
 def push(side,l,a):
  key=(l,labels[a])
  if key in cache:nl=cache[key]
  else:
   z=l+(labels[a],)
   for j in mode:
    v=p[0] if j==1 else p[1];k=(N+v)*j
    if len(z)>=k and z[-k:]==z[-j:]*(N+v):
     z=z[:-j*v];break
   if len(z)>80:raise OverflowError
   nl=cache[key]=z
  if (l,a) not in graph[side][nl]:
   graph[side][nl].add((l,a))
   for x,y in waiting[side][nl]:
    todo.append((x,a,y,l) if side else (x,a,l,y))
  return nl
 l=r=()
 for g in graph:g[()].add(((),0))
 try:
  for j in range(min(tape,default=h),h): l=push(0,l,tape.get(j,0))
  for j in range(max(tape,default=h),h,-1):r=push(1,r,tape.get(j,0))
  todo.append((q,tape.get(h,0),l,r));seen=set()
  while todo:
   q,a,l,r=key=todo.pop()
   if key in seen:continue
   seen.add(key)
   if len(seen)>cap:return
   b=3*q+sym[a]+1;w,di,U=T[b-1]
   if w=='-':return
   x=ord(U)-65;o=int(di=='R')
   u=push(1-o,l if o else r,b)
   v=r if o else l
   waiting[o][v].add((x,u))
   for y,z in graph[o][v]:todo.append((x,z,u,y) if o else (x,z,y,u))
  return len(seen)
 except OverflowError:return

def full(lib):
    run=ctypes.CDLL(str(Path(lib).resolve())).run
    ci=ctypes.c_int
    run.argtypes=[ctypes.POINTER(ci),ci,ctypes.POINTER(ci),ci,ctypes.POINTER(ctypes.c_ulonglong)]
    run.restype=ci
    buf=(ci*(14*110000))()
    totals=(ctypes.c_ulonglong*5)()
    count=run((ci*12)(*parse(base)),3,buf,110000,totals)
    assert count<=110000 and tuple(totals)==(8292075,22380863,101484,10685953,6037)
    print("tables, saturated, undecided, halted, max halt",list(totals),flush=True)
    remaining=[]; total=0
    for i in range(count):
        v=buf[14*i:14*i+14]
        if v[13]>=0: continue  # record-breaking short halts are also logged
        assert v[13]==-2
        total+=1
        m,q=text(v),states[v[12]]
        if not any(history(m,q,n,4500,h) for n,h in
                   ((3,1),(4,1),(6,1),(5,3),(9,1),(7,3),(13,3),(8,5))):
            remaining.append((m,q))
    assert total==101484 and remaining==list(rows.values())
    print('history saturated',total-len(remaining),'remaining',len(remaining),flush=True)

def direct(m,q,steps):
    matrix=parse(m); s=states.index(q); h=0; tape={}
    for _ in range(steps):
        a=matrix[3*s+tape.get(h,0)]
        assert a>=0
        tape[h]=a>>3
        h+=1 if a&4 else -1
        s=a&3
    assert matrix[3*s+tape.get(h,0)]==-1

def indexed():
    assert len(rows)==len(set(rows.values()))==610
    for m,q in rows.values():
        assert text(parse(m))==m and len(work(m))==11
        assert len(work(m)-work(base))==len(work(base)-work(m))==3
        assert q in states
    hints={int(i):a for i,a in json.loads((HERE/'witnesses.json').read_text('ascii')).items()}
    for i,(mode,*args) in hints.items():
        m,q=rows[i]
        if mode=='stop': direct(m,q,*args)
        elif mode=='n4': assert history(m,q,args[0],13500,*args[1:]), i
        elif mode in ('nw5','nw6'): assert weighted(m,q,args[0],9500,*args[1:]),i
        elif mode=='fold': assert folded(m,q,*args[:2],10000,*args[2:]),i
        else: raise ValueError(mode)
    ct=Counter(v[0] for v in hints.values())
    assert ct==dict(n4=62,nw5=361,nw6=27,fold=73,stop=58)
    print('individual certificates',dict(ct),flush=True)
    left=set(rows)-set(hints)
    hand=json.loads((HERE/'cases.json').read_text('ascii'))
    assert sorted(left)==[x['id'] for x in hand]
    for a in hand:
        m,q=rows[a['id']]
        s=physical(m,q)
        assert q==a['initial'] and s==a['A_table'] and digest(s)==a['sha256']
    print('remaining for direct proofs',sorted(left))
    groups=Counter(r['status'] for r in hand)
    assert groups==dict(halt=13,infinite=12,open=4)
    print('including the mathematical arguments in the appendix:',
          10685953+ct['stop']+groups['halt'],'halt,',
          22380863+100874+len(hints)-ct['stop']+groups['infinite'],'infinite,',groups['open'],'open')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--library',type=Path,help='also regenerate the first 33,168,300 cases with base.c')
    args=p.parse_args()
    if args.library:full(args.library)
    indexed()