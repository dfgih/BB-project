"""Recheck the four-symbol machines. Python 3.9+; no external dependencies.
The tests use individual transitions and finite local inputs.
The induction in proof.md handles unbounded inputs and the actual final scores.
"""
import json
import hashlib
from pathlib import Path

def test(record):
    name = record["id"]
    code = record["table"]
    digest = hashlib.sha256(code.encode("ascii")).hexdigest()
    assert digest == record["sha256"]
    rows = code.split("_")
    assert len(rows) == record["states"]
    assert all(len(row) == 12 for row in rows)
    table = {state + str(j): row[3*j:3*j+3]
             for row, state in zip(rows, "ABCDEFG") for j in range(4)}
    assert sum(word[-1] != "Z" for word in table.values()) == record["work_instructions"]
    bound = {"Re64Q": "A2", "T64": "A3", "T74": "G2"}[name]
    assert table[bound] == "1RZ"
    used, stops, cases = set(), set(), 0

    def tape(left, right, x):
        return {i: c for i, c in enumerate(left + right, x-len(left)) if c != "0"}

    def check(L, q, R, cost, L2, q2, R2, x, slots=None, right_bound=None):
        nonlocal cases
        w = tape(L, R, 0)
        head = 0
        trace = []
        for step in range(cost):
            if right_bound is not None:
                assert head <= right_bound
            slot = q + w.get(head, "0")
            trace.append(slot)
            used.add(slot)
            c, move, q = table[slot]
            if c == "0":
                w.pop(head, None)
            else:
                w[head] = c
            head += 1 if move == "R" else -1
            if q == "Z":
                stops.add(slot)
                assert step + 1 == cost
        assert (head, q, w) == (x, q2, tape(L2, R2, x)), (name, L, R, cost, x, head)
        if slots is not None:
            assert "".join(trace) == slots, (name, slots, trace)
        cases += 1

    for cost, x, L, R in [
        (147, -5, "221", "3"+"2"*11+"31"),
        (174, -4, "3"+"2"*5+"1", "2"*11+"31"),
        (185, 7, "3"+"2"*5+"1"*12, "31")
    ]:
        check("", "A", "", cost, L, "B", R, x)
    print(name, digest, "blank 147, 174, 185 OK")
    for p in range(32):
        W = "2"*p
        for s in ("", "1", "010031023"):
            check(W+"1","B","0"+s,4*p+7,W+"2221","B",s,1,right_bound=0)
            check(W+"1","B","3"+s,6*p+15,"3"+W+"2221","B",s,1,right_bound=0)
            check("3"+W+"1","B","0"+s,6*p+12,"22"+"1"*(p+2),"B","3"+s,0,right_bound=0)
            check("3"+W+"1","B","3"+s,4*p+4,"1"*(p+2),"D","3"+s,0,right_bound=0)
            if name != "Re64Q":
                check("3"+W+"1","B","3"+s,8*p+25,"33"+W+"221","B",s,1,right_bound=0)
                check("33"+W+"1","B","0"+s,6*p+42,"3"+"2"*5+"1"*(p+2),"B","3"+s,0,right_bound=0)
                check("33"+W+"1","B","3"+s,7*p+25,"3","A","31"+"0"*(p+1)+"2"+s,-p-3,right_bound=0)
            for r, seed in enumerate((2, 5) if name == "Re64Q" else (2, 5, 7)):
                for k in range(2, 15):
                    N = 1+(2*k+1)*p+k
                    for a, e in (("0", "2"), ("3", "3")):
                        check("3"*r+W+"1"*k, "B", a+s, N+k+(2,32,100)[r],
                              "3"*r+"2"*seed+"1"*(k-1), "B", "0"*(p+1)+e+s,
                              -p-1, right_bound=0)
    if name == "Re64Q":
        for n in range(1, 257):
            L = "1"*n
            for s, y, word in (("1","3","D3A1"), ("3","03","D3A3A0D1A1E2"),
                               ("03","33","D3A0D3A1"), ("33","203","D3A3A3A0D1A1E2E1")):
                word += "E3"+"E1"*n+"E0F2"+"B2"*(n-1)
                check(L, "D", "3"+s, len(word)//2, "3"+L, "B", "3"+y, 0, word, 3)
            check(L,"D","3203",2,L+"31","Z","03",2,"D3A2")
    else:
        for p in range(64):
            L = "33"+"2"*p+"1"
            check(L,"B","1",2*p*p+9*p+18,"221","B","33"+"2"*(2*p+1)+"31",-p-2)
            check(L,"B","1",2*p*p+11*p+111,"33"+"2"*7+"1"*(2*p+2),"B","31",p+1)
            if name == "T64":
                check(L,"B","31",7*p+26,"31","Z","1"+"0"*(p+1)+"21",-p-2)
            else:
                check(L,"B","31",8*p+29,"331"+"2"*(p+1)+"1","Z","1",1)
    assert stops == {bound}
    assert all(t[-1] == "Z" or key in used for key, t in table.items())
    print(name, "finite checks", cases, "stopping slot", bound, "OK")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    records = json.loads(Path(__file__).with_name("machines.json").read_text(encoding="utf8"))
    assert [r["id"] for r in records] == ["Re64Q", "T64", "T74"]
    for record in records:
        test(record)

