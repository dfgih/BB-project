"""Python 3.10+. Exact finite checks for the two four-symbol comparisons."""
import hashlib

OLD6 = '2RC3RF2LA2LA_1RA3LC1LD2RB_1LD3RC1LE2RB_3RC0LA1LD3LD_3RC1LC3LE2RE_1RZ0RB0LA0RF'
OLD7 = '3RD1LE2RA1LF_0LE2LE2RB2RD_1RF1RC2RB0LB_0RC0LD3RC2RA_1RC2LE1LG2RF_0LA0LD3LG1RZ_1LD2RA2LG0RB'

def parse(s, order):
    # order gives physical names in logical order.
    def rename(t):
        return t if t == 'Z' else chr(65 + order.index(t))
    return {(rename(chr(65 + i)), str(j)): (x[0], 1 if x[1] == 'R' else -1, rename(x[2]))
            for i, row in enumerate(s.split('_'))
            for j in range(4) for x in [row[3*j:3*j+3]]}

def step(table, a, h, q):
    w, move, q = table[q, a.get(h, '0')]
    if w == '0':
        a.pop(h, None)
    else:
        a[h] = w
    return h + move, q

def start(s, n, q1, x1, offset, word):
    table = parse(s, 'ABCDEFG'[:s.count('_')+1])
    a, h, q = {}, 0, 'A'
    lo = hi = h
    for _ in range(n):
        lo, hi = min(lo,h), max(hi,h)
        h,q = step(table, a, h, q)
    assert (q,h) == (q1,x1)
    assert a == {offset+i:v for i,v in enumerate(word) if v != '0'}
    print(hashlib.sha256(s.encode('ascii')).hexdigest(), n, h, q, lo, hi)

def blocks():
    m = parse(OLD6, 'CBEDAF')
    suffix, code, boundary = '', '', 3
    for i in range(24):
        if suffix.startswith('2'):
            suffix = suffix[1:]
            boundary += 1
            code += 'd'
            continue
        a = {i:x for i,x in enumerate(suffix) if x != '0'}
        h,q = 0,'B'
        for t in range(1,60):
            assert 0 <= h < 16
            h,q = step(m,a,h,q)
            if q == 'Z':
                assert (a,h,t) == ({0:'1',1:'3',2:'1'},3,3)
                assert code == 'RRRdRRdRRdRdRdRdRdRd' and boundary == 11
                print('terminal',code,boundary)
                return
            if h == -1:
                assert q == 'E' and min(a) >= 0
                suffix = ''.join(a.get(i,'0') for i in range(max(a)+1))
                code += 'R'
                print('reset',t,suffix)
                break
        else:
            raise AssertionError('no reset')
    raise AssertionError('no halt')

def seven():
    m = parse(OLD7,'ABCDEFG')
    for u in range(1,32):
        a = {i:'1' for i in range(-u,0)}
        a[0]='2'
        h,q=0,'F'
        for _ in range(3*u+19):
            h,q=step(m,a,h,q)
        assert (q,h)==('F',1-u)
        assert a == {i:'1' for i in range(h-4,1)}
    print('checked F2 for m = 1,...,31')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Please run without -O.')
    start(OLD6,271,'B',3,-13,'3'*13+'222')
    start(OLD7,718,'F',-6,-7,'1000011'+'2'*21+'321')
    blocks()
    seven()

