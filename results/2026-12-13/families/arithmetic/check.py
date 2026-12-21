"""Finite transition and residue checks. Python 3.10+ standard library."""
from hashlib import sha256
import json
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")
DATA = json.loads(Path(__file__).with_name("machines.json").read_text(encoding="utf-8-sig"))


class TM:
    def __init__(self, name, old=False):
        n, s = map(int, name)
        self.name = ("old" if old else "new") + name
        rec = DATA["previous" if old else "new"][name]
        table = rec if old else rec["table"]
        self.sha = sha256(table.encode("ascii")).hexdigest()
        labels = "ABCDE"[:n]
        roles = labels if old else rec["roles"]
        assert sorted(roles) == list(labels)
        # Physical states -> names used in the proof.
        self.mapping = dict(zip(labels, roles))
        self.mapping["Z"] = "Z"
        self.tab = {}
        self.samples = 0
        self.used = set()
        for q, row in zip(labels, table.split("_"), strict=True):
            assert len(row) == 3*s
            for j in range(s):
                b, d, r = row[3*j:3*j+3]
                assert int(b) < s and d in "LR" and r in self.mapping
                self.tab[q+str(j)] = (b, 1 if d == "R" else -1, r)
        if not old:
            assert self.sha == rec["sha256"]
            assert [k for k, v in self.tab.items() if v[2] == "Z"] == [rec["halt"]]
            nsteps, head, word = rec["entry"]
            self.check("[A]", word, nsteps, head, physical=True)

    def parse(self, word, physical):
        a, q, b = re.fullmatch(r"([0-9]*)\[([A-Z])\]([0-9]*)", word).groups()
        state = q if physical else next(x for x in self.mapping if self.mapping[x] == q)
        return state, {i:c for i,c in enumerate(a+b, -len(a)) if c != "0"}

    def check(self, start, end, steps=None, shift=None, physical=False):
        q, tape = self.parse(start, physical)
        done, target = self.parse(end, physical)
        h = 0
        for t in range((steps if steps is not None else 2000000)+1):
            if ((steps is None or t == steps) and (shift is None or h == shift)
                    and q == done and len(tape) == len(target)
                    and all(tape.get(h+i) == c for i,c in target.items())):
                self.samples += 1
                return t, h
            if t == steps or q == "Z":
                break
            key = q + tape.get(h, "0")
            self.used.add(key)
            b, d, q = self.tab[key]
            if b == "0":
                tape.pop(h, None)
            else:
                tape[h] = b
            h += d
        raise AssertionError((self.name, start, end, steps, shift, t, h, q, list(tape.items())[:24]))

    def report(self):
        print(self.name, self.sha, "checks", self.samples, "slots", len(self.used), flush=True)


def three():
    for budget in ("36","37"):
        a = TM(budget)
        for p in range(5):
            for j in (0,1,2):
                v = (p+2, 2*p+3, 2**(p+3)-3)[j]
                a.check("3"*p+"2"*j+"[B]245","3"*v+"2"*j+("[A]" if j else "[B]")+"45")
        for p in range(3,22,2):
            r = "3"*p+"[B]4"
            u = "15"
            if budget == "36":
                a.check("[A]054"+u, "33[B]444"+u, 10)
                a.check(r+"4"+u, "3"+"2"*(p+1)+"[A]4"+u, p*p+5*p+7)
                a.check(r+"55"+u, "33[B]4"+"4"*(p+3)+u, 3*p+17)
                a.check(r+"5","3"+"2"*(2*p+3)+"[A]5",2*p*p+11*p+15)
                a.check(r,"3"*(p+2)+"1[Z]",3)
            else:
                a.check("[A]056"+u,"33333[B]46"+u,37)
                a.check(r+"6"+u,"3"*(p+3)+"2[A]"+u,8*p+14)
                a.check(r+"5"+u,"3"*(p+1)+"22[A]"+u,4*p+6)
                a.check(r+"65"+u,"33333[B]46"+"6"*(p+3)+u,11*p+62)
                a.check(r+"55"+u,"33333[B]46"+"6"*p+"56"+u,7*p+49)
                a.check(r+"6","3"+"2"*(p+4)+"[A]535",8*p+20+(p+4)*(p+7))
                a.check(r+"35"+u,"3"+"2"*p+"[A]556"+u,p*p+3*p+6)
                a.check(r,"3"*p+"1[Z]4",3)
                for j in (1,2):
                    m = p+3 if j == 1 else p+1
                    a.check("3"*m+"2"*j+"[A]6"+u, "3"+"2"*(m+j)+"[A]4"+u,
                            (m+j)**2+3*(m+j)+2-j*(j+1))
        if budget=="36":
            a.check("[A]","333[B]45",18,0)
        else:
            a.check("[A]","33333[B]4556",53,-1)
        a.report()


def columns():
    for b in ("45","53","54"):
        a = TM(b)
        for p in range(6):
            for j in (1,2):
                v = (p+3,3*p+5)[j-1]
                x = "2"*p+"1"*j+"[B]"
                a.check(x+"0102","2"*v+"1"*j+"[B]102",shift=1)
                if b != "53":
                    end = "2"*v+("1[B]3" if j==2 else "[A]3")
                    a.check(x+"3102",end+"102",shift=0)
        for p in range(1,26):
            y = "2"*p+"[A]3"
            u = "12"
            if b != "53":
                a.check(y+"3"+u, "22"+"1"*(p+1)+"[B]3"+u,p*p+5*p+9,1)
                a.check(y+"1","2"*(p+1)+"1[Z]",2,2)
            if b=="45":
                a.check(y+"2"+u,"22222[A]3"+"3"*(p+2)+u,p+29,-p-1)
                a.check(y+"0"+u,"2"*14+"[A]33"+"2"*(p-1)+"1"+u,3*p+172,-p)
            elif b=="54":
                a.check(y+"2"+u,"22[A]3"+"3"*(p+3)+u,p+12,-p-2)
                a.check(y+"00"+u,"22[A]3"+"2"*(p-1)+"0121"+u,3*p+15,-p-1)
                a.check(y+"01"+u,"22[A]3"+"2"*(p+1)+"32"+u,3*p+13,-p-1)
            else:
                for h in range(1,8):
                    x = "2"*p+"1"*(2*h)
                    a.check(x+"[B]12","2"+"1"*(p+2)+"[B]"+"20"*h+"12",2*p+2*h+6,-2*h)
                    a.check(x+"1[B]12","2"*(p-1)+"1[Z]"+"02"*h+"012",2*h+3,-2*h-1)
        a.report()


def previous():
    for b, n, out in [
        ("35",42,"2"*9+"[B]43"), ("36",169,"3"+"2"*17+"[A]"),
        ("37",25,"333[B]4566"), ("45",114,"3"+"2"*14+"[D]"),
        ("53",113,"2222"+"1"*9+"[B]11"),("54",29,"332222[A]")
    ]:
        a = TM(b,old=True)
        a.check("[A]",out,n)
        for j in range(1,7):
            u = "12"
            if b == "53":
                for k in (1,2,3):
                    v=(j+2,2*j+3,2**(j+3)-3)[k-1]
                    a.check("2"*j+"1"*k+"[B]1"+u,"2"*v+"1"*k+"[B]"+u)
                a.check("2"*j+"1[B]","2222"+"1"*(j+1)+"[B]11")
                a.check("2"*j+"11[B]","2"*(j+4)+"1[Z]")
                a.check("2"*j+"111[B]","2"*(2*j+7)+"1[B]")
            if b == "45":
                t="3"*j+"4[A]"
                a.check(t+"4"+u,"3"+"2"*j+"[D]41"+u)
                a.check(t+"1"+u,"3"*(j+2)+"2[D]"+u)
                a.check(t+"0"+u,"3"*(j-1)+"2[D]42"+u)
                a.check("3"*j+"2[D]","3"+"2"*(3*j+14)+"[D]")
            if b == "54":
                x="3"*j+"22[A]"
                a.check(x,"3332[A]"+"2"*(j+1)+"01",j+19)
                a.check(x+"01","3332[A]"+"2"*(j+1)+"013",j+23)
                a.check(x+"013","3"*j+"221[Z]2201",9)
            if b == "37":
                x="3"*j+"[B]4"
                a.check(x+"6"+u,"333[B]4"+"5"*(j+1)+u,3*j+18)
                a.check(x,"3"*j+"21[Z]",4)
        a.report()


def residues():
    assert pow(3,64,128)==1
    x = 2
    for expected in (55,50,23,50):
        x = ((pow(3,x+3,128)-5)//2)%64
        assert x==expected
    p,k = 50,4
    for modulus, u,v in [(64,23,54),(32,50,20),(16,23,14),(8,50,0),(4,23,0),(2,23,1)]:
        assert k%2==0
        p,k = (50 if (k//2)%2 else 23),(p+k//2+2)%modulus
        assert (p,k)==(u,v)
    print("5x3 residue test passed")


if __name__ == "__main__":
    three()
    columns()
    previous()
    residues()

