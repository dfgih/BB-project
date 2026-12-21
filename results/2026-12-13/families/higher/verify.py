"""Finite checks for the three higher machines and both missing-rule versions.
Python 3.9+, standard library, no external input except machines.json.
"""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

data = json.loads(Path(__file__).with_name("machines.json").read_text(encoding="ascii"))
if not __debug__:
    raise RuntimeError("Run without -O")

def parse(name):
    d = data[name]
    text = d["table"]
    assert sha256(text.encode("ascii")).hexdigest() == d["sha256"]
    rows = text.split("_")
    states = "ABCDEFG"[:len(rows)]
    assert len(states) == d["states"] and d["start"] == "A"
    n = d["symbols"]
    moves = {}
    for state, row in zip(states, rows):
        assert len(row) == 3*n
        for c in range(n):
            z = row[3*c:3*c+3]
            if z != "---":
                assert z[0].isdigit() and int(z[0]) < n and z[1] in "LR" and z[2] in states+"Z"
                moves[state+str(c)] = z
    assert sum(z[2] == "Z" for z in moves.values()) == int(d["halt"] == "Z")
    assert sum(z[2] != "Z" for z in moves.values()) == d["working"]
    return moves

def init(name):
    global mach, roles
    mach = parse(name)
    roles = dict(zip(data[name]["logical"], "ABCDEFG"))
    roles["Z"] = "Z"

def run(word, pos, source, steps, head, state, result, left=0, lo=0, trace=False, missing=False):
    tape = dict(enumerate(word))
    q = "A" if source == "*" else roles[source]
    out = []
    for _ in range(steps):
        assert pos >= lo, (word, pos, lo)
        c = tape.get(pos, "0")
        if trace:
            out.append(next(a for a in roles if roles[a] == q)+c)
        a, direction, q = mach[q+c]
        tape[pos] = a
        pos += 1 if direction == "R" else -1
    assert (q, pos) == (roles[state], head), (word, steps, q, pos, head, state)
    assert {j:a for j,a in tape.items() if a != "0"} == {
        j:a for j,a in enumerate(result, left) if a != "0"}, (word, steps, result)
    if missing:
        assert q+tape.get(pos, "0") not in mach
    if trace:
        print(steps, "moves", " ".join(out))

def enc(v):
    return "2"+"".join("3"*(1+max(0,i-j))+"2"*(1+max(0,j-i)) for i,j in zip(v,v[1:]))

def local(fence):
    total = 0
    for n in range(5):
        for a in product(range(4), repeat=n):
            v = (0,)+a
            w = enc(v)
            for e,f in product((0,1,3),(1,2,4,9)):
                word = fence+w+"3"*e+"1"*f
                k = e+f
                if v[-1] == 0:
                    u = enc(v[:-1]) if n else ""
                    goal = fence+u+"1"*(len(w)+k-len(u))
                else:
                    p = max(i for i,h in enumerate(v) if h < v[-1])
                    u = enc(v[:p+1])
                    j = w[len(u):-1]+"32"
                    m = max(1,k-1)
                    while j[m % len(j)] != "2":
                        m += 1
                    u += j+"".join(j[i%len(j)] for i in range(m))
                    goal = fence+u.rstrip("3")+"1"*(1+len(u)-len(u.rstrip("3")))
                tape = dict(enumerate(word))
                head = len(w)+e
                q = roles["H"]
                for step in range(50*(2*len(word)+4)**2):
                    c = tape.get(head, "0")
                    if step > e and q == roles["H"] and c in ("2",fence):
                        break
                    assert head >= 0
                    letter, direction, q = mach[q+c]
                    tape[head] = letter
                    head += 1 if direction == "R" else -1
                else:
                    raise AssertionError(word)
                assert head == len(goal.rstrip("1"))-1 and {i:x for i,x in tape.items() if x!="0"} == {
                    i:x for i,x in enumerate(goal) if x!="0"}, (word,goal)
                total += 1
    print(total, "one-round checks")

def startup(seq):
    for ticks,h,w in seq:
        run("",0,"*",ticks,h,"H",w,left=-1,lo=-1)
        print("blank",ticks,"head",h,"left -1",w)

def test67():
    init("R67-H")
    startup([(19,1,"31611"),(39,3,"3555611"),(358,2,"3556"+"1"*9)])
    run("54",0,"B",14,0,"H","611",trace=True)
    local("6")
    for k in range(1,49):
        f = "1"*k
        run("56"+f,1,"H",6*k*k+25*k+35,k+2,"H","623"+"2"*k+"1"*(k+2))
        run("16"+f,1,"H",k+18,k+1,"H","5"*(k+1)+"611")
        run("36"+f,1,"H",5*k+26,k+1,"H","2"+f+"611")
        run("26"+f,1,"H",2,1,"Z","16"+f)

def test76():
    init("R76-2")
    startup([(57,5,"5334440111"),(2395,3,"53340"+"1"*17)])
    run("",0,"A",28,0,"H","0111",trace=True)
    run("11",2,"B",45,5,"H","444440111",trace=True)
    local("0")
    for k,n,r in ((3,83,5),(4,273,9),(5,2255,17)):
        run("40"+"1"*k,1,"H",n,0,"H","0"+"1"*r)
    for k in range(3,49):
        f = "1"*k
        if k >= 4:
            run("40"+f,1,"H",k*k+6*k+23,k,"H","023"+"2"*(k-2)+"111")
        run("10"+f,1,"H",k+33,k+2,"H","4"*(k+2)+"0111")
        run("30"+f,1,"H",k+50,k+5,"H","4"+"1"*(k-1)+"444440111")
        run("50"+f,1,"H",2,1,"Z","12"+f)
    init("R76-2i")
    run("50"+"1"*57,1,"H",1,0,"B","52"+"1"*57,missing=True)

def test77():
    init("H77-U")
    startup([(13,3,"40666"),(26,4,"406226")])
    run("62",2,"H",54,0,"H","611111",trace=True)
    run("56",0,"A",32,2,"H","366111",trace=True)
    local("6")
    for k in range(49):
        f = "1"*k
        run("56"+f,1,"H",3*k+14,k+3,"H","3"+"6"*(k+3))
        run("666"+f,2,"H",5*k+13,k+3,"H","6"+"2"*(k+2)+"6")
        run("366"+f,2,"H",7*k+19,k+3,"H",("32"*(k+3))[:k+3]+"6")
        run("066"+f,2,"H",3*k+42,k+4,"H","36"+"5"*k+"366111")
        run("46"+f,1,"H",2,1,"Z","11"+f)
        if k:
            run("36"+f,1,"H",k*k+8*k+11,k+2,"H","623"+"2"*k+"11")
        for j in range(1,13):
            for explicit in (False, True):
                lead = "3" if explicit else ""
                p = lead + "2"*(j-1)+"3"
                d = len(p)
                wall = "" if explicit else "6"
                start = wall + lead + "2"*j
                target = wall+(p*(k+2))[:d+k+1]+"6"
                n = 2*k+5+j+int(not explicit)+(k+1)*(2*d+1)+d*d+2*d
                run(start+"6"+f,len(start),"H",n,len(target)-1,"H",target)
    init("H77-Ui")
    run("46"+"1"*57,1,"H",1,0,"A","41"+"1"*57,missing=True)

if __name__ == "__main__":
    for name,d in data.items():
        parse(name)
        print(name,d["working"],d["sha256"])
    for name in ("R76-2","H77-U"):
        assert data[name+"i"]["table"] == data[name]["table"].replace("1RZ","---")
    test67()
    test76()
    test77()
    print("PASS: table integrity, entries, rounds, finite paths, task expansions, both halt conventions")
