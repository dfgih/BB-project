"""Finite checks for the weighted copying machines. Python 3, standard library."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Enable assertions (no -O option).")

here = Path(__file__).resolve().parent
machines = json.loads((here / "machines.json").read_text(encoding="utf-8"))
previous = json.loads((here / "previous.json").read_text(encoding="utf-8"))


def decode(record):
    source = record["table"]
    assert sha256(source.encode("ascii")).hexdigest() == record["sha256"]
    rows = source.split("_")
    n, k = len(rows), len(rows[0]) // 3
    order = record.get("logical", "ABCDEFGHIJKLMNOPQRSTUVWXYZ"[:n])
    physical = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"[:n]
    assert len(order) == n == len(set(order)) and "Z" not in order
    table = {}
    for s, row in zip(order, rows):
        assert len(row) == 3 * k
        for i in range(k):
            w, d, t = row[3*i:3*i+3]
            if w+d+t != "---":
                assert int(w) < k and d in "LR" and t in physical + "Z"
                table[s + str(i)] = w, (1 if d == "R" else -1), ("Z" if t == "Z" else order[physical.index(t)])
    if "work" in record:
        halts = sum(t == "Z" for _, _, t in table.values())
        assert n == record["states"] and k == record["symbols"]
        assert len(table)-halts == record["work"]
        assert halts == (1 if record["halt"] == "Z" else 0)
    return table


def ink(left, word):
    return {i: c for i, c in enumerate(word, left) if c != "0"}


class Tape:
    def __init__(self, table, state="H", head=0, left=0, word=""):
        self.table, self.q, self.h, self.time = table, state, head, 0
        self.tape = ink(left, word)
        self.used = set()

    def run(self, count, floor=None):
        for _ in range(count):
            key = self.q + self.tape.get(self.h, "0")
            w, d, q = self.table[key]
            if q != "Z":
                self.used.add(key)
            if w == "0":
                self.tape.pop(self.h, None)
            else:
                self.tape[self.h] = w
            self.h += d
            self.time += 1
            self.q = q
            if floor is not None:
                assert self.h >= floor

    def expect(self, left, word, head, q="H", stop=False):
        assert (self.tape, self.h, self.q) == (ink(left, word), head, q), (
            self.time, self.q, self.h, q, head, sorted(self.tape.items()), word)
        if stop:
            assert self.q == "Z" or self.q + self.tape.get(self.h, "0") not in self.table


def word(v, o="2", c="3"):
    assert v[0] == 0 and min(v) == 0
    return o + "".join(c*(1+max(0,i-j)) + o*(1+max(0,j-i)) for i, j in zip(v, v[1:]))


def actual(v, e, f, o):
    return word(v, o) + "3"*e + "1"*f if v else "0" + "1"*(f-1)


def step(v, e, f):
    if v[-1] == 0:
        u = v[:-1]
        return u, len(word(v))-len(word(u))-1 if u else 0, e+f+1
    p = max(i for i, x in enumerate(v) if x < v[-1])
    u = word(v[:p+1])
    j = word(v)[len(u):-1] + "32"
    s = e+f-1
    s += int(j[s % len(j)] == "3")
    w = u + (j*(2+s//len(j)))[:len(j)+s]
    a = [0]
    for down, up in re.findall("(3+)(2+)", w):
        a.append(a[-1] + len(up) - len(down))
    assert word(a) == w.rstrip("3")
    return a, len(w)-len(word(a)), 1


def one_round(m, left, pre, o, z):
    v, e, f = z
    start = actual(v, e, f, o)
    L = left + len(pre)
    m.expect(left, pre+start, L+len(start)-f-1)
    a, b, c = step(v, e, f)
    end = actual(a, b, c, o)
    h = L+len(end)-c-1 if a else L
    for _ in range(60*(2*len(start)+4)**2):
        m.run(1, L-1)
        if m.q == "H" and m.h == h:
            if m.tape == ink(left, pre+end):
                return a, b, c
    raise AssertionError("No match within the round bound")


def test_short(record, table):
    o = record["colors"][0]
    trials = 0
    for fence in record["fences"]:
        used = set()
        for r in range(4):
            for tail in product(range(4), repeat=r):
                for e, f in [(0, 1), (0, 2), (1, 1), (2, 1), (4, 7)]:
                    v = [0] + list(tail)
                    w = actual(v, e, f, o)
                    m = Tape(table, head=len(w)-f-1, left=-2, word="3"+fence+w)
                    one_round(m, -2, "3"+fence, o, (v, e, f))
                    used |= m.used
                    trials += 1
        assert len(used) == 26, (record["logical"], sorted(used))
    return trials


# Each item checks the whole tape, head and state at an absolute step count.
# The zero at an empty endpoint is the erased last root.
points = {
    "B28": [(3703, -7, "4", [0,7],8,5), (4096,-7,"4",[0,6,6,12,12,12],0,1),
            (16841,-7,"4",[0,6,6,12,12],13,3)],
    "N56B": [(1424,-6,"25",[0,0,16,15],1,1),(23463,-6,"25",[0,0,15,15,30,30],1,1)],
    "N65B": [(2805,-4,"42",[0,5,5,10,10],1,1)],
    "P57B": [(11685,-3,"26",[],0,27),(11769,-4,"0",[0,26],0,1),
             (12761,-4,"0",[0,25,25],1,1),(82874,-4,"0",[0,24,24,48,48],1,1)],
    "Z31i": [],
    "H66": [(267,-1,"5214141",[0,5],0,1),(1589,-1,"5214141",[0,3,3,6,6],1,1)],
    "X32": [(213,-3,"21515151",[],0,6),(238,-3,"215151",[0,5],0,1),
            (1560,-3,"215151",[0,3,3,6,6],1,1)],
    "X33W": [(199,-2,"41",[0,1,0],1,1),(267,-2,"41",[0,1],2,3),
             (347,-2,"41",[0]*5,1,1),(566,-2,"41",[],0,11),
             (583,-2,"1"+"61"*6,[],0,1),(611,-2,"1"+"61"*5,[],0,4),
             (225725,-2,"1"+"61"*4,[],0,59)],
    "X34D": [(81,-4,"22161",[],0,4),(100,-4,"221",[0,3],0,1),
             (225195,-4,"221",[],0,59),(225260,-4,"21"+"61"*30,[],0,1)]
}


def start(name, record, table):
    t, h, left, pre, v, e, f = record["entry"]
    o = record["colors"][0]
    m = Tape(table, state=record["logical"][0])
    m.run(t)
    m.expect(left, pre+actual(v,e,f,o), h)
    witness = name
    if name == "N56Bi":
        witness = "N56B"
    if name == "N65Bto75":
        witness = "N65B"
    if name == "Z31i":
        z = (v,e,f)
        for _ in range(250):
            z = one_round(m, left, pre, o, z)
        assert m.time == 911847 and len(actual(*z,o)) == 122
        assert len(m.used) == 29
    else:
        for t, a, p, u, b, c in points[witness]:
            m.run(t-m.time)
            w = actual(u,b,c,o)
            m.expect(a,p+w,a+len(p)+(len(w)-c-1 if u else 0))
    return m


def test_exits(name, table, o, seen):
    def run(left, data, cost, end, head, q, stop=False):
        m = Tape(table, left=left, word=data)
        m.run(cost)
        m.expect(left, end, head, q, stop)
        seen.update(m.used)

    for k in range(1,41):
        r = "1"*k
        if name.startswith("N56"):
            exp = name == "N56B"
            run(-2,"250"+r,8*k+31+exp,("21" if exp else "22")+"1"*(k+5),
                0 if exp else -1,"Z" if exp else "H",True)
        if name.startswith("N65"):
            run(-2,"420"+r,4,"424"+r,2,"Z",True)
        if name == "P57B":
            run(-2,"000"+r,14,"1112"+r[1:],0,"Z",True)
        if name == "Z31i":
            run(-2,"240"+r,3*k+6,"23"+"2"*(k+1)+"1",k,"H")
            run(-1,"00"+r,1,"04"+r,-1,"X",True)
        if name == "B28":
            run(-1,"40"+r,0,"40"+r,0,"H",True)
        if name in ("H66","X32","X33W","X34D"):
            p = {"H66":"4","X32":"5","X33W":"6","X34D":"6"}[name]
            r = "1"*(k-1)
            run(-3,"1"+p+"10"+r,3*(k-1)+10,"123"+"2"*k+"1",k-1,"H")
            if name != "X32":
                a = "4" if name == "X33W" else "2"
                run(-2,a+"10"+r+r,2*k+5,"1"+(p+"1")*k,2*k-1,"H")
            if name == "H66":
                run(-2,"510"+r,3,"131"+r,-1,"Z",True)
            elif name == "X32":
                run(-2,"210"+r,2,"231"+r,-2,"B",True)
            else:
                run(-2,"010"+r,2,"031"+r,-2,"B",True)




def test_template(name, record, table):
    standard = """C0=yRF  C1=5LE  C3=3LE  C4=xRC  C5=yRC
F0=3LG  F1=4LG  F3=3LG  F4=xRF  F5=yRF
Eo=xRC  E3=1LE  Ex=4LE  Ey=5LE  Eb=3RH  Ed=dRH
Go=4LG  G3=bRC  Gx=4LG  Gy=5LG  Gb=3RH  Gg=oRH
Ho=0LE  H3=1LH  H4=gRF  H5=bRC"""
    split = """C0=4RF C1=2LX C2=4RC C3=3LX C4=1RC
F0=3LG F1=4LG F2=4RF F3=3LG F4=1RF
G0=1RH G1=4LG G2=4LG G3=3RC G4=2LG
H1=0LE H2=3RC H3=1LH H4=0RF
E1=2RC E2=2RH E3=1LE
X1=4LX X2=4LE X3=3RH X4=2LX"""
    for fence in record["fences"]:
        if name.startswith("N65"):
            full = split
        else:
            full = standard.translate(str.maketrans("oxygbd",record["colors"]+fence))
        projected = {}
        for term in full.split():
            key, value = term.split("=")
            z,d,q = value
            assert key not in projected
            projected[key] = z, (1 if d == "R" else -1), q
        assert len(projected) == 26
        for key, step in projected.items():
            assert table[key] == step, (name, key, step, table[key])


def old_checks():
    for record in previous.values():
        assert sha256(record["table"].encode("ascii")).hexdigest() == record["sha256"]
    for budget, t,q,h,left,w,mirror in [
        ("5x7",330,"E",8,-3,"6"+word([0,5,5])+"31",False),
        ("6x6",1597,"E",17,-4,"0"+word([0,18])+"1",False),
        ("BBi32",606,"F",-12,-13,word([0,6,3,2,2,2],"3","2")+"21",True),
        ("BBi34",1818,"E",-16,-17,word([0,21,26,20,20],"3","6")+"61",True),
        ("BBi36",1299,"H",21,-1,"11110"+word([0,4,0,0,0])+"31",False),
    ]:
        m = Tape(decode(previous[budget]),state="A")
        m.run(t)
        m.expect(left,w[::-1] if mirror else w,h,q)
        print("previous",budget,t,q,h)

    w = decode(previous["BBi36"])
    roles = "ACDEFGHI"
    hot = "23 0123 0123 12356 01234 01235 23 023".split()
    for budget, order, digits in (("BBi32", "ABCHEDFG", "0132456"),
                                  ("BBi34", "AGHBDCEF", "0136452")):
        rename = dict(zip(roles, order))
        renamed = decode(previous[budget])
        for role, cols in zip(roles, hot):
            for col in cols:
                key = rename[role] + digits[int(col)]
                z, d, nxt = w[role+col]
                assert renamed[key] == (digits[int(z)], -d, rename[nxt]), key
        print(budget, "matches all", sum(map(len,hot)), "old copying slots")
    for k in range(2,61):
        m = Tape(w, left=-1, word="10"+"1"*k)
        m.run(k*k+6*k+8)
        m.expect(-1,"0"+word([0,k-2])+"1", k)
    print("BBi36 returns checked for widths 2..60")



def compare_arithmetic():
    # First three translated expansions, with a>=4. Polynomial coefficients
    # are recovered by interpolation rather than by evaluating huge powers.
    from fractions import Fraction
    def mul(p,q):
        out = [0]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(q):
                out[i+j] += x*y
        return out
    def terms(a):
        width = 2*a*a + 6*a+11
        for i,v in enumerate((a+2,21,132),1):
            z = a-i
            yield width-1-v*(2*a+6-z)
            width += 1+(v-1)*(2*a+z)+3*z*v*(v-1)//2
        yield width-1-(a+601)*(2*a+6)
    for sample in zip(*(terms(i) for i in range(4,8))):
        out = [0]*4
        for i,y in enumerate(sample):
            p = [Fraction(y)]
            for j in range(4):
                if i != j:
                    p = mul(p,[Fraction(-j,i-j),Fraction(1,i-j)])
            out = [x+y for x,y in zip(out,p)]
        assert min(out) >= 0
    assert 7**15 > 10*6**15 and 7**200 > 200**3*6**200
    assert 7*(7**264-6**264) > 265**5*6**264
    assert 47**6 + 1597 + 50*7*(2*47+4)**2 < 2**63


if __name__ == "__main__":
    for name, record in machines.items():
        table = decode(record)
        test_template(name, record, table)
        m = start(name,record,table)
        trials = test_short(record,table)
        seen = set(m.used)
        test_exits(name,table,record["colors"][0],seen)
        assert len(seen) == record["work"], (name, sorted(set(table)-seen))
        print(name, "prefix", m.time, "prefix slots",len(m.used),
              "with interfaces",len(seen),"local rounds",trials)
    old_checks()
    compare_arithmetic()
    print("Finite checks passed")
