"""Finite checks for the three forest machines and four reference machines.
Python 3.9+ standard library. Run with assertions enabled.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

data = json.loads(Path(__file__).with_name("machines.json").read_text("utf-8"))
new = data["machines"]
old = data["references"]


def parse(obj):
    tm = obj["table"]
    assert sha256(tm.encode("ascii")).hexdigest() == obj["sha256"]
    rows = tm.split("_")
    assert len(rows) == obj["states"]
    rules = {}
    for i, row in enumerate(rows):
        assert len(row) == 3 * obj["symbols"]
        for j in range(0, len(row), 3):
            op = row[j:j+3]
            if op == "---":
                continue
            w, direction, nxt = op
            assert 0 <= int(w) < obj["symbols"] and direction in "LR"
            assert 0 <= ord(nxt) - 65 < len(rows)
            rules[chr(i+65) + str(j//3)] = (w, 1 if direction == "R" else -1, nxt)
    assert len(rules) == obj["instructions"]
    return rules


class Run:
    def __init__(self, table, q="A", h=0, tape=""):
        self.d = table
        self.steps, self.q, self.h = 0, q, h
        self.t = dict(enumerate(tape))
        self.used = {}
        self.check_reads = False
        self.pending = set()

    def go(self, n):
        for _ in range(n):
            h = self.h
            key = self.q + self.t.get(h, "0")
            if self.check_reads:
                if h in self.pending:
                    assert key == "B4"
                    self.pending.remove(h)
                if key == "D3":
                    self.pending.add(h)
            w, shift, self.q = self.d[key]
            if w == "0":
                self.t.pop(h, None)
            else:
                self.t[h] = w
            self.h = h + shift
            self.steps += 1
            self.used.setdefault(key, self.steps)

    def match(self, q, h, left, word):
        assert (self.q, self.h) == (q, h)
        assert self.t == dict(enumerate(word, left))
        assert not self.pending

    def stop(self, slot):
        assert self.q + self.t.get(self.h, "0") == slot and slot not in self.d


def match_cost(w):
    stack, cost = [], 0
    for i, letter in enumerate(w):
        if letter == "5":
            stack.append(i)
        else:
            assert letter == "4" and stack
            cost += 2 * (1 + i - stack.pop())
    return stack, cost


def hide(w):
    i = w.rindex("5")
    return w[:i], len(w)-i


def advance(w, s, dyn):
    """Return visible prefix, fuel, duration from one round to the next."""
    pending, cost = match_cost(w)
    if not pending:
        z, k = hide(w)
        return z, s+k, cost+len(w)+k+2
    u = pending[-1]
    v = w[u+1:]
    period = "5" + v + "4"
    m = len(period)
    j = 0
    while period[(s+j) % m] == "4":
        j += 1
    X = period * (s//m+3)
    L = w[:u] + X[:s+j]
    W = w[:u] + X[:m+s]
    Q = X[s+j:m+s+(j if dyn else 0)]
    assert L+Q == W+"4"*(j if dyn else 0) and Q.startswith("5")
    pending, pairs = match_cost(L)
    b = len(pending)
    e = b + (j if dyn else 0)
    cost = match_cost(v)[1] + s*(2*m+1)
    cost += sum(2*(m if dyn else m-i)+1 for i in range(j+1))
    cost += pairs + sum(2*(len(Q)+len(L)-1-i+a)+5
                        for a, i in enumerate(reversed(pending)))
    z, k = hide(W)
    cost += len(W) + 2*e + k+2
    assert len(z)+k+e == len(w)+s+1+e
    if dyn:
        assert len(z)+k+e == 2*W.count("5")
    return z, k+e, cost


def boundary(run, lo, q, w, s):
    run.match("B", lo+q-1+len(w), lo, "1"*q+w+"4"+"3"*s)


def roots(w):
    forest, depth = [], 0
    for c in w+"5":
        if c == "5":
            if depth == 0:
                forest.append([])
            forest[-1].append(depth)
            depth += 1
        else:
            depth -= 1
        assert depth >= 0
    return forest


def blanks(name, d):
    entry = new[name]["entry"]
    run = Run(d)
    run.check_reads = True
    run.go(entry["step"])
    lo, q = entry["left"], entry["markers"]
    w, s = "5"*entry["opens"], entry["fuel"]
    assert (run.q, run.h) == (entry["state"], entry["head"])
    boundary(run, lo, q, w, s)
    dyn = name == "Dyn26"

    def cycle():
        nonlocal w, s
        w, s, cost = advance(w, s, dyn)
        run.go(cost)
        boundary(run, lo, q, w, s)

    if dyn:
        for t in [85,159,218,250,276,297,388,422,450,472,488,498]:
            cycle()
            assert run.steps == t
        assert (w,s) == ("",12)
        run.go(544)
        q, w, s = 1, "5"*14, 14
        boundary(run, lo, q, w, s)
        assert run.steps == 1042 and run.h == 10
    check = {"Duo24":(422,19,6,4), "Trio25":(304,13,5,2), "Dyn26":(1997,43,14,8)}
    t, width, depth, multiplicity = check[name]
    cycle()
    assert (run.steps,len(w)+s+1) == (t,width)
    assert roots(w) == [list(range(depth-1))+[depth-1]*multiplicity]
    if not dyn:
        j,t,width,sizes,prefix = ((160,439071,469,[79,76,72],[0,1,2,3,4,5,5,5])
                                  if name=="Duo24" else
                                  (180,207548,244,[31,25,23],[0,1,2,3,4,3]))
        for _ in range(j-1):
            cycle()
        trees = roots(w)
        assert [len(r) for r in trees[:3]] == sizes
        assert all(r[:3]==[0,1,2] for r in trees[:3])
        assert trees[0][:len(prefix)] == prefix
        assert (run.steps,len(w)+s+1)==(t,width)
    assert len(run.used)==len(d)
    assert max(run.used.values())==new[name]["first_full_coverage"]
    print(name, "blank trajectory, coverage, checkpoints OK at", run.steps)


def short(name, d):
    count, seen = 0, set()
    for length in range(1,9):
        for a in product("54",repeat=length):
            w = "".join(a)
            if any(2*w[:i].count("5")<i for i in range(1,length+1)):
                continue
            for s in range(1,10):
                z,f,c = advance(w,s,name=="Dyn26")
                run = Run(d,"B",len(w)+1,"11"+w+"4"+"3"*s)
                run.check_reads = True
                run.go(c)
                boundary(run,0,2,z,f)
                seen.update(run.used)
                count += 1
    assert len(seen)==22
    for y in range(1,49):
        fee = "3"*y
        run = Run(d,"B",2,"1114"+fee)
        run.go(2*y*y+19*y+28)
        boundary(run,0,1,"5"*(y+2),y+2)
        if name != "Duo24":
            run = Run(d,"B",1,"114"+fee)
            run.go(2*y*y+16*y+20)
            run.match("B",-1,0,"1"*(y+3)+"2"*(y+1)+"4")
            run.stop(new[name]["stop"])
        if name != "Trio25":
            run = Run(d,"B",0,"14"+fee)
            if name=="Duo24":
                run.go(5)
                run.match("E",-1,0,"11"+fee)
                run.stop(new[name]["stop"])
            else:
                run.go(2*y*y+11*y+20)
                boundary(run,-y-2,y+2,"5"*(y+1),1)
    print(name, count, "short rounds, 22 round instructions, transfers and exits OK")


def reference(budget,d):
    n,h,left,right = {
        "24":(95,1,"3"+"2"*5,"44411"),"25":(104,-4,"32222","444"+"1"*9),
        "26":(57,1,"32222","42"),"27":(128,-4,"43332","1"*8+"2")
    }[budget]
    run = Run(d)
    run.go(n)
    run.match("D",h,h-len(left),left+right)
    assert "D0" not in d
    for r,j,x in product(range(4),range(5),range(5)):
        a = 2*x+1
        left = "4"*r+"3"*a+"2"*(j+1)
        for char in "134":
            run = Run(d,"D",len(left),left+char+"341")
            if char=="3":
                l,z = left+"2",""
            elif j:
                l,z = "32","4"*r+"3"*(j-1)+"1"*(a+1)+("3" if char=="1" else "4")
            elif r==0:
                l,z = ("4" if char=="4" else "")+"3"*(a+2)+"2",""
            elif char=="4":
                l,z = "4"+left,""
            else:
                l,z = "32","4"*(r-1)+"3"*(a+1)+"4"
            run.go(1)
            while run.q!="D":
                assert run.steps<1000
                run.go(1)
            run.match("D",len(left)+1-len(z),len(left)+1-len(z)-len(l),l+z+"341")
            assert run.steps<=10*(len(left)+5)**2
    if int(budget)>=26:
        for a in range(1,81,2):
            run = Run(d,"D",a+2,"4"+"3"*a+"22")
            run.go(3*a+7)
            run.match("D",1,-1,"322"+"4"*a+"1")
            run.go(22)
            run.match("D",1,-4,"433321"+"4"*a+"1")
    print("reference",budget,"entry and D transitions OK")


if __name__=="__main__":
    for name,obj in new.items():
        table = parse(obj)
        blanks(name,table)
        short(name,table)
    for budget,obj in old.items():
        reference(budget,parse(obj))
    assert 2**65537-1 > 10**19728
    assert 122*7**29 > 1220*6**29 and 132*7**32 > 13200*6**32
    assert 7**127 > 100*515*6**127

