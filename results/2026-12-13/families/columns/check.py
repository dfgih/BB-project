"""Blank prefixes and parameterized local identities. Python 3.8+, no dependencies."""
from pathlib import Path
from hashlib import sha256

if not __debug__:
    raise SystemExit("Enable assertions")
tables, visited = {}, {}
for line in Path(__file__).with_name("machines.txt").read_text("ascii").splitlines():
    name, raw, digest = line.split()
    assert sha256(raw.encode("ascii")).hexdigest() == digest, name
    rows = raw.split("_")
    width = len(rows[0]) // 3
    states = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"[:len(rows)]
    assert all(len(row) == 3 * width for row in rows)
    tab = {q + str(i): row[3*i:3*i+3]
           for q, row in zip(states, rows) for i in range(width)}
    for key, cmd in tab.items():
        assert cmd == "---" or (cmd[0] in "0123456789"[:width]
                               and cmd[1] in "LR" and cmd[2] in states + "Z")
    expected = 24 if name.endswith("5x5") else int(name[-2:])
    work = [k for k, v in tab.items() if v != "---" and v[2] != "Z"]
    assert len(work) == expected, (name, work)
    assert sum(v.endswith("Z") for v in tab.values()) == int(name.endswith("5x5"))
    tables[name] = tab
    visited[name] = set()

count = 0
def tape(left, right, h):
    return {i:c for i,c in enumerate(left + right, h - len(left)) if c != "0"}

def execute(name, before, dt, after, halt=False, box=None):
    global count
    tab = tables[name]
    h = 0
    left, q, right = before
    d = tape(left, right, h)
    for step in range(dt):
        if box:
            assert box[0] <= h <= box[1]
        key = q + d.get(h, "0")
        cmd = tab[key]
        assert cmd != "---", (name, before, step, key)
        visited[name].add(key)
        d.pop(h, None)
        if cmd[0] != "0":
            d[h] = cmd[0]
        h += 1 if cmd[1] == "R" else -1
        q = cmd[2]
    x, L, Q, R = after
    if x is None:
        x = h  # Only the relative layout is claimed here.
    assert (h, q, d) == (x, Q, tape(L, R, x)), (name, before, dt, after, h, q, d)
    if halt:
        assert q == "Z" or tab[q + d.get(h, "0")] == "---"
    count += 1

blank = ("", "A", "")
for n in ("BBi18","BBi22"):
    execute(n,blank,418,(-8,"21","A","1"+"2"*21+"1"))
    execute(n,blank,456,(14,"3"+"222"+"1"*22,"A","1"))
execute("BBi20",blank,10,(2,"33111","F",""))
execute("BBi21",blank,7,(1,"321","A",""))
execute("BBi21",blank,40,(2,"3222111","A","4"))
execute("BBi19",blank,13,(1,"532","A","11"))
execute("BBi23",blank,23,(3,"3222","C","4"))
execute("BBi23",blank,1388,(4,"5"+"3"*31+"2","C",""))
execute("BBi23",blank,2740,(-28,"32","C","4"+"3"*35+"4"))
execute("BBi23",blank,2792,(8,"5333"+"2"*36,"C","4"))
execute("5x5",blank,328,(-14,"322","A","43"*3+"4"+"3"*6+"4323"),box=(-17,2))
execute("old-5x5",blank,14,(0,"4","C","23403"))
execute("old-BBi22",blank,16,(0,"532","C","111"))
for n in range(18,22):
    execute("old-BBi"+str(n),blank,22,(None,"","B","00"+"2"*6))
print("Physical strings, work counts and blank checkpoints checked.")

for name,q,i,c,d,rows in (("BBi18","A","2","4","1",2),
                          ("BBi20","F","2","4","0",3),
                          ("BBi21","A","5","3","4",3),
                          ("BBi22","A","2","4","1",3)):
    for r in range(rows):
        for p in range(12):
            u = "0132"
            pre = "3"*r+"2"*p
            def run(k, command, dt, x, L, Q, R, halt=False):
                execute(name,(pre+"1"*k,q,command+u),dt,(x,L,Q,R+u),halt)
            for k in range(2,9):
                for command,e in ((c,i),(d,d)):
                    cost=1+p*(2*k+1)+2*k+(0,20,54)[r]
                    run(k,command,cost,-p-1,"3"*r+"2"*(1+2*r)+"1"*(k-1),
                        q,c*(p+1)+e)
            if not r:
                run(1,c,4*p+5,1,"2"*(p+2)+"1",q,"")
                run(1,d,6*p+11,1,"3"+"2"*(p+2)+"1",q,"")
            else:
                run(1,c,6*p+(10 if r==1 else 30),0,
                    "3"*(r-1)+"2"*(2*r-1)+"1"*(p+2),q,d)
                if name=="BBi18":
                    run(1,d,4*p+4,0,"1"*(p+2),"D","1",True)
                elif r==1:
                    run(1,d,6*p+13,1,"33"+"2"*(p+2)+"1",q,"")
                else:
                    run(1,d,5*p+7,-p-3,"","F","3"+c*(p+2)+i,True)
for p in range(40):
    execute("BBi21",("33"+"2"*p+"1","A",""),2*p*p+7*p+58,
            (p,"33"+"2"*5+"1"*(2*p+1),"A","4"))
for s in range(1,42):
    execute("BBi22",("33"+"2"*(3*s)+"1","A",""),15*s*s+29*s+66,
            (2*s+2,"33"+"2"*5+"1"*(5*s+3),"A","1"))

for name, cmd, tmp, rows in (("BBi19","A","C",2),("BBi23","C","A",3)):
    for r in range(rows):
        for m in range(12):
            a=2*m+max(1,r)
            u="01245"
            lead="5"*r+"3"*a
            def row(k,v,t,x,L,Q,R,halt=False):
                execute(name,(lead+"2"*(k+1),cmd,v+u),t,(x,L,Q,R+u),halt)
            for k in range(1,9):
                cost=2+k+(2*k+3)*a+(2,22,54)[r]+k-1
                for v,e in (("1","3"),("4","4")):
                    row(k,v,cost,-a-1,"5"*r+"3"*(1,3,4)[r]+"2"*k,
                        cmd,"1"*(a+1)+e)
            if r==0:
                row(0,"1",4*a+5,1,"3"*(a+2)+"2",cmd,"")
                row(0,"4",6*a+11,1,"5"+"3"*(a+2)+"2",cmd,"")
            else:
                row(0,"1",4*a+5+(a+2)**2+(2,22)[r-1]+a+1,0,
                    "5"*(r-1)+"3"*(1,3)[r-1]+"2"*(a+2),cmd,"4")
                if name=="BBi19":
                    row(0,"4",4*a+4,0,"2"+"3"*(a+1),"D","4",True)
                    execute(name,(lead+"2",cmd,""),(a+2)**2+a+26,
                            (0,"5333"+"2"*(a+1),cmd,"411"))
                else:
                    if r==1:
                        row(0,"4",6*a+11,1,"55"+"3"*(a+1)+"2",cmd,"")
                    else:
                        row(0,"4",5*a+7,-a-3,"","E","55"+"1"*(a+1)+"3",True)
                    if a>=2:
                        execute(name,(lead+"2",cmd,""),(a+6)**2-22+(2,22,54)[r]+a+4,
                                (4,"5"*r+"3"*(r+2)+"2"*(a+5),cmd,"4"))
for r in range(8):
    prefix="01"*r
    u="01234"
    for a in range(14):
        for k in range(1,8):
            for v,e in (("1","3"),("4","4")):
                execute("5x5",(prefix+"3"*a+"2"*(k+1),"A",v+u),
                        1+(2*k+3)*a+k,(-a-k-1,prefix,"C","2"+"3"*(k-1)+"1"*(a+1)+e+u))
        execute("5x5",(prefix+"3"*a+"2","A","4"+u),6*a+(6*r+13 if r else 11),
                (1,prefix+"01"+"3"*(a+(1 if r else 2))+"2","A",u))
        if r:
            execute("5x5",(prefix+"3"*a+"2","A","1"+u),4*a+6+(a+3)**2,
                    (-a-3,prefix[:-2],"C","2"+"3"*(a+2)+"4"+u))
            execute("5x5",(prefix,"C","2"+"3"*a+u),8,
                    (-2,prefix[:-2],"C","234"+"3"*a+u))
        else:
            execute("5x5",("3"*a+"2","A","1"+u),4*a+5,(1,"3"*(a+2)+"2","A",u))
            execute("5x5",("","C","2"+"3"*a+u),3+a,(a+1,"3"+"2"*(a+1),"A",u))
        execute("5x5",("01"*5+"3"*a+"2","A","323"),2,
                (2,"01"*5+"3"*a+"221","Z","3"),True)
for name in sorted(tables):
    if not name.startswith("old-"):
        missing = {k for k,entry in tables[name].items() if entry!="---"}-visited[name]
        print(name, "entries seen",len(visited[name]),"unseen defined",sorted(missing))
print("PASS",count,"finite transitions or blocks checked")

