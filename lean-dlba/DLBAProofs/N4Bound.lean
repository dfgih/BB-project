import DLBAProofs.StabT4
/-!
# DP-018, n = 4: a kernel-checked certificate checker for right-marker halts, and its soundness

Open part of the n = 4 case: balanced tables with an impure state and `Σ W ≤ 4` (2156 jobs = signature
sets + halting state, up to renaming states 1..3).  For each job a branch-and-bound certificate over partial
tables (interior entries and marker entries) is replayed by `N4C.checkJob1`; a node is pruned when the
tree bound of boundlab (Theorem 1: the run is cut into maximal blocks of known transitions; configuration
`c i` is sent injectively to (end of its block, distance), the block end lying in level `distance` of the
forward closure of the entry points inside the live set) shows fewer than 135 odd-side or 134 even-side
configurations, i.e. a right halt before step 268.  `N4C.checkJob1_sound`: an accepted certificate bounds
every right-marker halt of every machine of the job by 266 steps.  `N4C.cover`: every balanced impure table
with `Σ W ≤ 4` is, after renaming states 1..3, a table of some job of `N4C.allJobs`.
Also: `Stab.right_unbal4` (unbalanced tables, right marker: t ≤ 260).

Sections (formerly separate files): checker (N4Check, N4Check1), jobs, bit semantics, SWAR popcount,
block counting, machine bridge, step compatibility, bound soundness, checker soundness, coverage, T1 right.
-/

-- ===== (N4Check) =====
/-!
# N4Check — kernel-evaluable checker for the open n = 4 part of DP-018 (v2, proof-oriented)

Rewrite of the boundlab checker (cloudnotes claude/theory-boundlab, N4Bound.lean) with the same
certificate format, written so that its soundness can be proved:
* sets of configurations are one Nat; configuration `(q, h, τ)` (state `q < 4`, head `h < 6`,
  tape `τ < 16`, cell `c ∈ 1..4` = bit `c - 1`) is bit `(q * 6 + h) * 16 + τ`;
* closures and the level loop return `none` when their fuel runs out (no silent truncation);
* the known transition of one configuration is `nx` (used by the known run).
-/
namespace N4C

structure Job where
  R : List Nat      -- R.getD q 0 = 2-bit set of bits w with (q,w,R) a signature
  L : List Nat
  X : Nat
  sigs : List Nat   -- all signature codes of the job (s = q*4 + w*2 + d, d = 1 for R)

structure Node where
  ent : List Nat    -- 8 entries, index 2q+b; 0 = unknown, s+1 = signature s
  lm : List Nat     -- 0 = unknown, 1 = undefined, p+2 = go to state p
  rm : List Nat

def idx (q h : Nat) : Nat := (q * 6 + h) * 16
def word (S q h : Nat) : Nat := (S >>> idx q h) &&& 0xFFFF
def put (q h x : Nat) : Nat := x <<< idx q h

/-- tapes (16-bit mask) whose cell c holds bit b -/
def CB (c b : Nat) : Nat :=
  if c == 1 then (if b == 0 then 0x5555 else 0xAAAA)
  else if c == 2 then (if b == 0 then 0x3333 else 0xCCCC)
  else if c == 3 then (if b == 0 then 0x0F0F else 0xF0F0)
  else (if b == 0 then 0x00FF else 0xFF00)

def fromL (j : Job) (q : Nat) : Nat :=
  (if (j.L.getD q 0) &&& 1 != 0 then CB 1 0 else 0) ||| (if (j.L.getD q 0) &&& 2 != 0 then CB 1 1 else 0)
def fromR (j : Job) (q : Nat) : Nat :=
  (if (j.R.getD q 0) &&& 1 != 0 then CB 4 0 else 0) ||| (if (j.R.getD q 0) &&& 2 != 0 then CB 4 1 else 0)

def tgt (d h : Nat) : Nat := if d == 1 then h + 1 else h - 1
def shUp (x b w h : Nat) : Nat :=
  if b < w then x <<< (2 ^ (h - 1)) else if w < b then x >>> (2 ^ (h - 1)) else x
def shDown (x b w h : Nat) : Nat :=
  if b < w then x >>> (2 ^ (h - 1)) else if w < b then x <<< (2 ^ (h - 1)) else x

/-! ## Image and preimage under the known transitions -/

def fwdT (S q b s h : Nat) : Nat := put (s / 4) (tgt (s % 2) h) (shUp (word S q h &&& CB h b) b ((s / 2) % 2) h)
def fwdE (S q b s : Nat) : Nat := fwdT S q b s 1 ||| fwdT S q b s 2 ||| fwdT S q b s 3 ||| fwdT S q b s 4
def fwdEnt (nd : Node) (S q b : Nat) : Nat :=
  let e := nd.ent.getD (2 * q + b) 0
  if e == 0 then 0 else fwdE S q b (e - 1)
def fwdLm (j : Job) (nd : Node) (S q : Nat) : Nat :=
  let v := nd.lm.getD q 0
  if 2 ≤ v then put (v - 2) 1 (word S q 0 &&& fromL j q) else 0
def fwdRm (j : Job) (nd : Node) (S q : Nat) : Nat :=
  let v := nd.rm.getD q 0
  if q != j.X && decide (2 ≤ v) then put (v - 2) 4 (word S q 5 &&& fromR j q) else 0
def fwdQ (j : Job) (nd : Node) (S q : Nat) : Nat :=
  fwdEnt nd S q 0 ||| fwdEnt nd S q 1 ||| fwdLm j nd S q ||| fwdRm j nd S q
def fwd (j : Job) (nd : Node) (S : Nat) : Nat :=
  fwdQ j nd S 0 ||| fwdQ j nd S 1 ||| fwdQ j nd S 2 ||| fwdQ j nd S 3

def bwdT (S q b s h : Nat) : Nat :=
  put q h (shDown (word S (s / 4) (tgt (s % 2) h) &&& CB h ((s / 2) % 2)) b ((s / 2) % 2) h)
def bwdE (S q b s : Nat) : Nat := bwdT S q b s 1 ||| bwdT S q b s 2 ||| bwdT S q b s 3 ||| bwdT S q b s 4
def bwdEnt (nd : Node) (S q b : Nat) : Nat :=
  let e := nd.ent.getD (2 * q + b) 0
  if e == 0 then 0 else bwdE S q b (e - 1)
def bwdLm (j : Job) (nd : Node) (S q : Nat) : Nat :=
  let v := nd.lm.getD q 0
  if 2 ≤ v then put q 0 (word S (v - 2) 1 &&& fromL j q) else 0
def bwdRm (j : Job) (nd : Node) (S q : Nat) : Nat :=
  let v := nd.rm.getD q 0
  if q != j.X && decide (2 ≤ v) then put q 5 (word S (v - 2) 4 &&& fromR j q) else 0
def bwdQ (j : Job) (nd : Node) (S q : Nat) : Nat :=
  bwdEnt nd S q 0 ||| bwdEnt nd S q 1 ||| bwdLm j nd S q ||| bwdRm j nd S q
def bwd (j : Job) (nd : Node) (S : Nat) : Nat :=
  bwdQ j nd S 0 ||| bwdQ j nd S 1 ||| bwdQ j nd S 2 ||| bwdQ j nd S 3

/-! ## Open / known configurations, entry points -/

def entMask (q b : Nat) : Nat := put q 1 (CB 1 b) ||| put q 2 (CB 2 b) ||| put q 3 (CB 3 b) ||| put q 4 (CB 4 b)

def openQ (j : Job) (nd : Node) (q : Nat) : Nat :=
  (if nd.ent.getD (2 * q) 0 == 0 then entMask q 0 else 0) |||
  (if nd.ent.getD (2 * q + 1) 0 == 0 then entMask q 1 else 0) |||
  (if nd.lm.getD q 0 == 0 then put q 0 (fromL j q) else 0) |||
  (if q != j.X && nd.rm.getD q 0 == 0 then put q 5 (fromR j q) else 0)
def openM (j : Job) (nd : Node) : Nat := openQ j nd 0 ||| openQ j nd 1 ||| openQ j nd 2 ||| openQ j nd 3

def knownQ (j : Job) (nd : Node) (q : Nat) : Nat :=
  (if nd.ent.getD (2 * q) 0 == 0 then 0 else entMask q 0) |||
  (if nd.ent.getD (2 * q + 1) 0 == 0 then 0 else entMask q 1) |||
  (if 2 ≤ nd.lm.getD q 0 then put q 0 (fromL j q) else 0) |||
  (if q != j.X && decide (2 ≤ nd.rm.getD q 0) then put q 5 (fromR j q) else 0)
def knownM (j : Job) (nd : Node) : Nat := knownQ j nd 0 ||| knownQ j nd 1 ||| knownQ j nd 2 ||| knownQ j nd 3

def used (nd : Node) (c : Nat) : Bool := nd.ent.contains (c + 1)

/-- configurations entered by a move with signature `c` -/
def sigE (c : Nat) : Nat :=
  let p := c / 4
  let w := (c / 2) % 2
  if c % 2 == 1 then put p 2 (CB 1 w) ||| put p 3 (CB 2 w) ||| put p 4 (CB 3 w) ||| put p 5 (CB 4 w)
  else put p 0 (CB 1 w) ||| put p 1 (CB 2 w) ||| put p 2 (CB 3 w) ||| put p 3 (CB 4 w)

def allP (h x : Nat) : Nat := put 0 h x ||| put 1 h x ||| put 2 h x ||| put 3 h x

def entQ (j : Job) (nd : Node) (r : Nat) : Nat :=
  (if nd.lm.getD r 0 == 0 && j.L.getD r 0 != 0 then allP 1 (fromL j r) else 0) |||
  (if r != j.X && nd.rm.getD r 0 == 0 && j.R.getD r 0 != 0 then allP 4 (fromR j r) else 0)

/-- configurations with an unknown in-edge, and the start -/
def entries (j : Job) (nd : Node) : Nat :=
  j.sigs.foldl (fun E c => if used nd c then E else E ||| sigE c) (put 0 1 1) |||
  entQ j nd 0 ||| entQ j nd 1 ||| entQ j nd 2 ||| entQ j nd 3

/-! ## Closures and levels (fuel exhaustion = failure) -/

def liveLoop (j : Job) (nd : Node) (K : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, L => let N := L ||| (bwd j nd L &&& K); if N == L then some L else liveLoop j nd K f N

def fwdLoop (j : Job) (nd : Node) (K LIVE : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, U => let N := U ||| (fwd j nd (U &&& K) &&& LIVE); if N == U then some U else fwdLoop j nd K LIVE f N

-- SWAR constants (384 bits)
def K1 : Nat := 0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
def K2 : Nat := 0x333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
def K4 : Nat := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def K8 : Nat := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
def ONES16 : Nat := 0x000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
def ODDH : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
def EVENH : Nat := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff

/-- population count of a Nat < 2^384 (SWAR) -/
def popcount (x : Nat) : Nat :=
  let x := x - ((x >>> 1) &&& K1)
  let x := (x &&& K2) + ((x >>> 2) &&& K2)
  let x := (x + (x >>> 4)) &&& K4
  let x := (x + (x >>> 8)) &&& K8
  ((x * ONES16) >>> 368) &&& 0xFFFF

structure Lv where
  k : Nat
  H : Nat
  s0 : Nat
  s1 : Nat
  dF1 : Nat
  levels : List Nat

def levelLoop (j : Job) (nd : Node) (OPEN K LIVE FIN : Nat) : Nat → Lv → Option Lv
  | 0, _ => none
  | f + 1, st =>
    if st.H == 0 then some st else
    let a := popcount (st.H &&& OPEN &&& ODDH)
    let b := popcount (st.H &&& OPEN &&& EVENH)
    let s0 := if st.k % 2 == 0 then st.s0 + b else st.s0 + a
    let s1 := if st.k % 2 == 0 then st.s1 + a else st.s1 + b
    let dF1 := if st.H &&& FIN != 0 then st.k + 1 else st.dF1
    levelLoop j nd OPEN K LIVE FIN f
      { k := st.k + 1, H := fwd j nd (st.H &&& K) &&& LIVE, s0 := s0, s1 := s1, dF1 := dF1,
        levels := st.H :: st.levels }

/-- final-predecessor loss of the unknown entry e = (q,b): (side0, side1); levels in increasing k -/
def finLoss (OPEN : Nat) (levels : List Nat) (e : Nat) : Nat × Nat :=
  let q := e / 2
  let b := e % 2
  let (w0, w1, D1, _) := levels.foldl (fun (acc : Nat × Nat × Nat × Nat) Hk =>
    let (w0, w1, D1, k) := acc
    let x := word Hk q 4 &&& CB 4 b &&& word OPEN q 4
    if x == 0 then (w0, w1, D1, k + 1)
    else if k % 2 == 0 then (w0 + popcount x, w1, k + 1, k + 1) else (w0, w1 + popcount x, k + 1, k + 1))
    (0, 0, 0, 0)
  if D1 == 0 then (0, 0) else
    let D := D1 - 1
    (w0 - (D / 2 + 1), w1 - (D + 1) / 2)

def E8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- the bound: (even-side, odd-side) maxima of visited configurations; `none` = fuel ran out -/
def bound (j : Job) (nd : Node) : Option (Nat × Nat) :=
  let OPEN := openM j nd
  let K := knownM j nd
  let FIN := put j.X 5 (fromR j j.X)
  match liveLoop j nd K 400 (OPEN ||| FIN) with
  | none => none
  | some LIVE =>
  match fwdLoop j nd K LIVE 400 (entries j nd &&& LIVE) with
  | none => none
  | some U =>
  match levelLoop j nd OPEN K LIVE FIN 400 { k := 0, H := U, s0 := 0, s1 := 0, dF1 := 0, levels := [] } with
  | none => none
  | some st =>
  let B0 := st.s0 + (if st.dF1 == 0 then 0 else st.dF1 / 2)
  let B1 := st.s1 + (if st.dF1 == 0 then 0 else (st.dF1 - 1) / 2 + 1)
  let levels := st.levels.reverse
  let unused := j.sigs.filter (fun c => !(used nd c))
  let nX := (unused.filter (fun c => c / 4 == j.X && c % 2 == 1)).length
  if nX == 0 then some (B0, B1) else
  let onlyX := nX == unused.length
  let ls := (E8.filter (fun e => nd.ent.getD e 0 == 0)).map (finLoss OPEN levels)
  let mn0 := ls.foldl (fun m l => min m l.1) 1000000
  let mn1 := ls.foldl (fun m l => min m l.2) 1000000
  let sm0 := ls.foldl (fun m l => m + l.1) 0
  let sm1 := ls.foldl (fun m l => m + l.2) 0
  let c0 := if onlyX then sm0 else 0
  let c1 := if onlyX then sm1 else 0
  some (B0 - max (mn0 * nX) c0, B1 - max (mn1 * nX) c1)

/-! ## Known run from the start -/

def setb (τ i w : Nat) : Nat :=
  if (τ >>> i) &&& 1 == w then τ else if w == 1 then τ + 2 ^ i else τ - 2 ^ i

/-- the known successor of configuration `x` (state x/96, head x/16 % 6, tape x % 16) -/
def nx (j : Job) (nd : Node) (x : Nat) : Option Nat :=
  let q := x / 96
  let h := x / 16 % 6
  let τ := x % 16
  if h == 0 then
    let v := nd.lm.getD q 0
    if decide (2 ≤ v) && (fromL j q).testBit τ then some (idx (v - 2) 1 + τ) else none
  else if h == 5 then
    let v := nd.rm.getD q 0
    if q != j.X && decide (2 ≤ v) && (fromR j q).testBit τ then some (idx (v - 2) 4 + τ) else none
  else
    let b := (τ >>> (h - 1)) &&& 1
    let e := nd.ent.getD (2 * q + b) 0
    if e == 0 then none else
    let s := e - 1
    some (idx (s / 4) (tgt (s % 2) h) + setb τ (h - 1) ((s / 2) % 2))

def isFin (j : Job) (x : Nat) : Bool := x / 96 == j.X && x / 16 % 6 == 5 && (fromR j j.X).testBit (x % 16)

/-- 0 = dead (no move outside an open configuration, or fuel out), 1 = reaches an open configuration,
    t + 2 = reaches a final configuration after t steps -/
def runLoop (j : Job) (nd : Node) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, x, time =>
    if isFin j x then time + 2 else
    match nx j nd x with
    | some y => runLoop j nd f y (time + 1)
    | none => if (openM j nd).testBit x then 1 else 0

def knownRun (j : Job) (nd : Node) : Nat := runLoop j nd 400 (idx 0 1) 0

def setVar (nd : Node) (v x : Nat) : Node :=
  if v < 8 then { nd with ent := nd.ent.set v x }
  else if v < 12 then { nd with lm := nd.lm.set (v - 8) x }
  else { nd with rm := nd.rm.set (v - 12) x }

def getVar (nd : Node) (v : Nat) : Nat :=
  if v < 8 then nd.ent.getD v 0 else if v < 12 then nd.lm.getD (v - 8) 0 else nd.rm.getD (v - 12) 0

def childVals (j : Job) (nd : Node) (v : Nat) : List Nat :=
  if v < 8 then (j.sigs.filter (fun c => !(used nd c))).map (· + 1) else [1, 2, 3, 4, 5]

/-- replay a certificate (preorder tokens); returns the remaining tokens.  Thresholds: 135 odd /
    134 even configurations (t ≥ 268), known final run ≤ 266 -/
def check (j : Job) : Nat → Node → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _ + 1, nd, 0 :: rest =>
      match bound j nd with
      | some (b0, b1) => if decide (b1 < 135) || decide (b0 < 134) then some rest else none
      | none => none
  | _ + 1, nd, 1 :: rest => if knownRun j nd == 0 then some rest else none
  | _ + 1, nd, 2 :: t :: rest => if knownRun j nd == t + 2 && decide (t ≤ 266) then some rest else none
  | f + 1, nd, 3 :: v :: rest =>
      if decide (16 ≤ v) || getVar nd v != 0 then none else
      (childVals j nd v).foldl (fun acc x => match acc with
        | none => none
        | some toks => check j f (setVar nd v x) toks) (some rest)
  | _, _, _ => none

def rootNode (j : Job) : Node :=
  { ent := [0, 0, 0, 0, 0, 0, 0, 0],
    lm := [0, 1, 2, 3].map (fun q => if j.L.getD q 0 == 0 then 1 else 0),
    rm := [0, 1, 2, 3].map (fun q => if j.R.getD q 0 == 0 || q == j.X then 1 else 0) }

def sigsOf (R L : List Nat) : List Nat :=
  (List.range 16).filter (fun c =>
    if c % 2 == 1 then (R.getD (c / 4) 0 >>> ((c / 2) % 2)) &&& 1 == 1
    else (L.getD (c / 4) 0 >>> ((c / 2) % 2)) &&& 1 == 1)

def wf (j : Job) : Bool :=
  decide (j.X < 4) && j.R.length == 4 && j.L.length == 4 && j.R.all (· < 4) && j.L.all (· < 4) &&
  j.sigs == sigsOf j.R j.L

def checkJob (j : Job) (cert : List Nat) : Bool :=
  wf j && match check j 100000 (rootNode j) cert with
  | some [] => true
  | _ => false

end N4C

-- ===== (N4Check1) =====
/-! T1-only variant of the checker: the bound without the final-predecessor term (boundlab Theorem 1). -/
namespace N4C

def bound1 (j : Job) (nd : Node) : Option (Nat × Nat) :=
  let OPEN := openM j nd
  let K := knownM j nd
  let FIN := put j.X 5 (fromR j j.X)
  match liveLoop j nd K 400 (OPEN ||| FIN) with
  | none => none
  | some LIVE =>
  match fwdLoop j nd K LIVE 400 (entries j nd &&& LIVE) with
  | none => none
  | some U =>
  match levelLoop j nd OPEN K LIVE FIN 400 { k := 0, H := U, s0 := 0, s1 := 0, dF1 := 0, levels := [] } with
  | none => none
  | some st =>
  some (st.s0 + (if st.dF1 == 0 then 0 else st.dF1 / 2),
        st.s1 + (if st.dF1 == 0 then 0 else (st.dF1 - 1) / 2 + 1))

def check1 (j : Job) : Nat → Node → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _ + 1, nd, 0 :: rest =>
      match bound1 j nd with
      | some (b0, b1) => if decide (b1 < 135) || decide (b0 < 134) then some rest else none
      | none => none
  | _ + 1, nd, 1 :: rest => if knownRun j nd == 0 then some rest else none
  | _ + 1, nd, 2 :: t :: rest => if knownRun j nd == t + 2 && decide (t ≤ 266) then some rest else none
  | f + 1, nd, 3 :: v :: rest =>
      if decide (16 ≤ v) || getVar nd v != 0 then none else
      (childVals j nd v).foldl (fun acc x => match acc with
        | none => none
        | some toks => check1 j f (setVar nd v x) toks) (some rest)
  | _, _, _ => none

def checkJob1 (j : Job) (cert : List Nat) : Bool :=
  wf j && match check1 j 100000 (rootNode j) cert with
  | some [] => true
  | _ => false

end N4C

-- ===== (N4Jobs) =====
/-! The 2156 jobs of the open n = 4 part, enumerated exactly as `mkjobs` of boundlab/blab.c. -/
namespace N4C

def pc2 (x : Nat) : Nat := x % 2 + x / 2 % 2

/-- code of state q in key c: 4 * R_q + L_q -/
def codeAt (c q : Nat) : Nat := c / 16 ^ q % 16

def keyOk (c : Nat) : Bool :=
  let k0 := codeAt c 0; let k1 := codeAt c 1; let k2 := codeAt c 2; let k3 := codeAt c 3
  let ks := [k0, k1, k2, k3]
  decide (k1 ≤ k2) && decide (k2 ≤ k3) &&
  (ks.map (fun k => pc2 (k / 4))).sum == 4 && (ks.map (fun k => pc2 (k % 4))).sum == 4 &&
  ks.any (fun k => !((k / 4 == 3 && k % 4 == 0) || (k / 4 == 0 && k % 4 == 3))) &&
  decide ((ks.map (fun k => (2 - pc2 (k / 4)) * (2 - pc2 (k % 4)))).sum ≤ 4)

def xOk (c x : Nat) : Bool :=
  codeAt c x / 4 != 0 && !(decide (1 ≤ x) && (List.range x).any (fun y => decide (1 ≤ y) && codeAt c y == codeAt c x))

def mkJob (c x : Nat) : Job :=
  let R := [codeAt c 0 / 4, codeAt c 1 / 4, codeAt c 2 / 4, codeAt c 3 / 4]
  let L := [codeAt c 0 % 4, codeAt c 1 % 4, codeAt c 2 % 4, codeAt c 3 % 4]
  { R := R, L := L, X := x, sigs := sigsOf R L }

def allJobs : List Job :=
  ((List.range 65536).filter keyOk).flatMap (fun c => ((List.range 4).filter (xOk c)).map (mkJob c))

end N4C

-- ===== (N4Spec) =====
/-! Link between a 4-state machine and a job: its right / left signature sets. -/
namespace N4C
open DLBAParity DP017 Stab

/-- 2-bit set of the bits `w` such that `(q, w, R)` is a signature of `M` -/
def rset (M : Machine 4) (q : Nat) : Nat := b2n (sigR M (2 * q)) + 2 * b2n (sigR M (2 * q + 1))
def lset (M : Machine 4) (q : Nat) : Nat := b2n (sigL M (2 * q)) + 2 * b2n (sigL M (2 * q + 1))

/-- the job `j` has the signature sets of `M` -/
def JobOf (M : Machine 4) (j : Job) : Prop :=
  ∀ q, q < 4 → j.R.getD q 0 = rset M q ∧ j.L.getD q 0 = lset M q

end N4C

-- ===== (N4Bits) =====
/-! Set semantics of the bit-parallel operations of N4Check (one-directional: "contains"). -/
namespace N4C

theorem idx_div96 (q h τ : Nat) (hh : h < 6) (hτ : τ < 16) : (idx q h + τ) / 96 = q := by
  unfold idx; omega
theorem idx_head (q h τ : Nat) (hh : h < 6) (hτ : τ < 16) : (idx q h + τ) / 16 % 6 = h := by
  unfold idx; omega
theorem idx_tape (q h τ : Nat) (hτ : τ < 16) : (idx q h + τ) % 16 = τ := by
  unfold idx; omega
theorem idx_lt (q h τ : Nat) (hq : q < 4) (hh : h < 6) (hτ : τ < 16) : idx q h + τ < 384 := by
  unfold idx; omega
theorem idx_inj (q h τ q' h' τ' : Nat) (hh : h < 6) (hτ : τ < 16) (hh' : h' < 6) (hτ' : τ' < 16)
    (he : idx q h + τ = idx q' h' + τ') : q = q' ∧ h = h' ∧ τ = τ' := by
  unfold idx at he; omega

theorem testBit_put (q h Y τ : Nat) : (put q h Y).testBit (idx q h + τ) = Y.testBit τ := by
  unfold put; rw [Nat.testBit_shiftLeft]; simp
theorem testBit_word (S q h τ : Nat) (hτ : τ < 16) : (word S q h).testBit τ = S.testBit (idx q h + τ) := by
  unfold word
  have : ∀ t < 16, (0xFFFF : Nat).testBit t = true := by decide
  rw [Nat.testBit_and, Nat.testBit_shiftRight, this τ hτ, Bool.and_true]

theorem shr_and_one (a k : Nat) : (a >>> k) &&& 1 = if a.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod]; unfold Nat.testBit; rw [Nat.one_and_eq_mod_two]
  have := Nat.mod_lt (a >>> k) (by decide : 2 > 0)
  split <;> simp_all <;> omega

theorem and1_ne (a : Nat) : (a &&& 1 != 0) = a.testBit 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]; have := Nat.mod_lt a (by decide : 2 > 0)
  cases h : a % 2 <;> simp_all; omega
theorem and2_ne (a : Nat) : (a &&& 2 != 0) = a.testBit 1 := by
  have e : a &&& 2 = (if a.testBit 1 then 2 else 0) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    have h2 : (2:Nat) = 2^1 := rfl
    rw [h2, Nat.testBit_two_pow]
    split
    · rw [Nat.testBit_two_pow]; by_cases hi : 1 = i <;> simp_all
    · simp; intro h h'; subst h'; simp_all
  rw [e]; split <;> simp_all

theorem fromL_bit (j : Job) (q τ : Nat) (hτ : τ < 16) :
    (fromL j q).testBit τ = ((j.L.getD q 0 >>> (τ % 2)) &&& 1 == 1) := by
  unfold fromL
  rw [and1_ne, and2_ne, shr_and_one]
  have key : ∀ b0 b1 : Bool, ∀ t < 16, ((if b0 = true then CB 1 0 else 0) ||| (if b1 = true then CB 1 1 else 0)).testBit t
      = ((if (if t % 2 = 0 then b0 else b1) = true then 1 else 0) == 1) := by decide
  have := key ((j.L.getD q 0).testBit 0) ((j.L.getD q 0).testBit 1) τ hτ
  rw [this]
  have : τ % 2 = 0 ∨ τ % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> simp
theorem fromR_bit (j : Job) (q τ : Nat) (hτ : τ < 16) :
    (fromR j q).testBit τ = ((j.R.getD q 0 >>> (τ / 8)) &&& 1 == 1) := by
  unfold fromR
  rw [and1_ne, and2_ne, shr_and_one]
  have key : ∀ b0 b1 : Bool, ∀ t < 16, ((if b0 = true then CB 4 0 else 0) ||| (if b1 = true then CB 4 1 else 0)).testBit t
      = ((if (if t / 8 = 0 then b0 else b1) = true then 1 else 0) == 1) := by decide
  have := key ((j.R.getD q 0).testBit 0) ((j.R.getD q 0).testBit 1) τ hτ
  rw [this]
  have : τ / 8 = 0 ∨ τ / 8 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> simp

theorem add_pow_bit (i : Nat) : ∀ τ k : Nat, τ.testBit i = false →
    (τ + 2 ^ i).testBit k = if k = i then true else τ.testBit k := by
  induction i with
  | zero =>
    intro τ k hτ
    rw [Nat.testBit_zero] at hτ
    cases k with
    | zero =>
      have h2 : τ % 2 = 0 := by simp at hτ; omega
      rw [Nat.testBit_zero]; simp; omega
    | succ k =>
      rw [Nat.testBit_add_one, Nat.testBit_add_one]
      have : (τ + 2 ^ 0) / 2 = τ / 2 := by simp at hτ; simp; omega
      rw [this]; simp
  | succ i ih =>
    intro τ k hτ
    rw [Nat.testBit_add_one] at hτ
    have e : (τ + 2 ^ (i+1)) / 2 = τ / 2 + 2 ^ i := by rw [Nat.pow_succ]; omega
    cases k with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.pow_succ]
      have : (τ + 2 ^ i * 2) % 2 = τ % 2 := by omega
      rw [this]; simp
    | succ k =>
      rw [Nat.testBit_add_one, Nat.testBit_add_one, e, ih _ _ hτ]
      simp

theorem sub_pow_bit (i τ k : Nat) (hτ : τ.testBit i = true) :
    (τ - 2 ^ i).testBit k = if k = i then false else τ.testBit k := by
  have hge := Nat.ge_two_pow_of_testBit hτ
  have e : τ - 2 ^ i + 2 ^ i = τ := by omega
  cases hσ : (τ - 2 ^ i).testBit i with
  | false =>
    have := add_pow_bit i (τ - 2 ^ i) k hσ
    rw [e] at this
    by_cases hk : k = i
    · subst hk; simp [hσ]
    · simp [hk] at this ⊢; exact this.symm
  | true =>
    have := Nat.testBit_two_pow_add_eq (τ - 2 ^ i) i
    rw [Nat.add_comm, e, hτ, hσ] at this
    simp at this

/-- `setb τ i w` replaces bit `i` of `τ` by `w` -/
theorem setb_bit (τ i w k : Nat) (hw : w < 2) :
    (setb τ i w).testBit k = if k = i then w == 1 else τ.testBit k := by
  unfold setb
  rw [shr_and_one]
  have hw' : w = 0 ∨ w = 1 := by omega
  cases hT : τ.testBit i <;> rcases hw' with rfl | rfl
  · by_cases hk : k = i <;> simp [hk, hT]
  · simp; rw [add_pow_bit _ _ _ hT]; by_cases hk : k = i <;> simp [hk]
  · simp; rw [sub_pow_bit _ _ _ hT]; by_cases hk : k = i <;> simp [hk]
  · by_cases hk : k = i <;> simp [hk, hT]

theorem setb_lt (τ i w : Nat) (hτ : τ < 16) (hi : i < 4) (hw : w < 2) : setb τ i w < 16 := by
  have : ∀ t < 16, ∀ i < 4, ∀ w < 2, setb t i w < 16 := by decide
  exact this τ hτ i hi w hw

theorem CB_bit (h b τ : Nat) (h1 : 1 ≤ h) (h4 : h ≤ 4) (hb : b < 2) (hτ : τ < 16) :
    (CB h b).testBit τ = ((τ >>> (h - 1)) &&& 1 == b) := by
  have : ∀ h < 5, 1 ≤ h → ∀ b < 2, ∀ t < 16, (CB h b).testBit t = ((t >>> (h - 1)) &&& 1 == b) := by decide
  exact this h (by omega) h1 b hb τ hτ

theorem tb_or_l {a b i : Nat} (h : a.testBit i = true) : (a ||| b).testBit i = true := by
  rw [Nat.testBit_or, h]; rfl
theorem tb_or_r {a b i : Nat} (h : b.testBit i = true) : (a ||| b).testBit i = true := by
  rw [Nat.testBit_or, h, Bool.or_true]

theorem shUp_bit (Z b w h τ : Nat) (hb : b = (τ >>> (h - 1)) &&& 1) (hw : w < 2)
    (hZ : Z.testBit τ = true) : (shUp Z b w h).testBit (setb τ (h - 1) w) = true := by
  unfold shUp setb
  rw [shr_and_one] at hb ⊢
  have hw' : w = 0 ∨ w = 1 := by omega
  cases hT : τ.testBit (h - 1) <;> rcases hw' with rfl | rfl <;> simp [hT] at hb ⊢ <;> subst hb
  · simpa using hZ
  · simpa using hZ
  · have hge := Nat.ge_two_pow_of_testBit hT
    simp +decide only [if_true, Nat.testBit_shiftRight]; rw [Nat.add_sub_cancel' hge]; exact hZ
  · simpa using hZ

theorem shDown_bit (Z b w h τ : Nat) (hb : b = (τ >>> (h - 1)) &&& 1) (hw : w < 2)
    (hZ : Z.testBit (setb τ (h - 1) w) = true) : (shDown Z b w h).testBit τ = true := by
  unfold shDown
  unfold setb at hZ
  rw [shr_and_one] at hb hZ
  have hw' : w = 0 ∨ w = 1 := by omega
  cases hT : τ.testBit (h - 1) <;> rcases hw' with rfl | rfl <;> simp [hT] at hb hZ ⊢ <;> subst hb
  · simpa +decide using hZ
  · simp +decide only [if_true, Nat.testBit_shiftRight]; rw [Nat.add_comm]; exact hZ
  · have hge := Nat.ge_two_pow_of_testBit hT
    simp +decide only [if_true, Nat.testBit_shiftLeft]; simp [hge]; exact hZ
  · simpa +decide using hZ

theorem b2 (τ k : Nat) : (τ >>> k) &&& 1 < 2 := by rw [shr_and_one]; split <;> decide

theorem fwdT_bit (S q b s h τ : Nat) (h1 : 1 ≤ h) (h4 : h ≤ 4) (hτ : τ < 16)
    (hb : b = (τ >>> (h - 1)) &&& 1) (hS : S.testBit (idx q h + τ) = true) :
    (fwdT S q b s h).testBit (idx (s / 4) (tgt (s % 2) h) + setb τ (h - 1) (s / 2 % 2)) = true := by
  unfold fwdT; rw [testBit_put]
  apply shUp_bit _ _ _ _ _ hb (Nat.mod_lt _ (by decide))
  have hb2 : b < 2 := hb ▸ b2 _ _
  rw [Nat.testBit_and, testBit_word _ _ _ _ hτ, hS, CB_bit _ _ _ h1 h4 hb2 hτ, hb]; simp

theorem fwdE_bit (S q b s h τ : Nat) (h1 : 1 ≤ h) (h4 : h ≤ 4) (hτ : τ < 16)
    (hb : b = (τ >>> (h - 1)) &&& 1) (hS : S.testBit (idx q h + τ) = true) :
    (fwdE S q b s).testBit (idx (s / 4) (tgt (s % 2) h) + setb τ (h - 1) (s / 2 % 2)) = true := by
  unfold fwdE
  rcases (by omega : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4) with rfl | rfl | rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l (fwdT_bit _ _ _ _ _ _ h1 h4 hτ hb hS)))
  · exact tb_or_l (tb_or_l (tb_or_r (fwdT_bit _ _ _ _ _ _ h1 h4 hτ hb hS)))
  · exact tb_or_l (tb_or_r (fwdT_bit _ _ _ _ _ _ h1 h4 hτ hb hS))
  · exact tb_or_r (fwdT_bit _ _ _ _ _ _ h1 h4 hτ hb hS)

theorem fwdEnt_bit (nd : Node) (S q b e h τ : Nat) (h1 : 1 ≤ h) (h4 : h ≤ 4) (hτ : τ < 16)
    (hb : b = (τ >>> (h - 1)) &&& 1) (hS : S.testBit (idx q h + τ) = true)
    (he : nd.ent.getD (2 * q + b) 0 = e) (he0 : e ≠ 0) :
    (fwdEnt nd S q b).testBit (idx ((e - 1) / 4) (tgt ((e - 1) % 2) h) + setb τ (h - 1) ((e - 1) / 2 % 2)) = true := by
  unfold fwdEnt
  have : (e == 0) = false := by simpa using he0
  simp only [he, this]
  exact fwdE_bit _ _ _ _ _ _ h1 h4 hτ hb hS

theorem fwdQ_fwd (j : Job) (nd : Node) (S q y : Nat) (hq : q < 4) (h : (fwdQ j nd S q).testBit y = true) :
    (fwd j nd S).testBit y = true := by
  unfold fwd
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l h))
  · exact tb_or_l (tb_or_l (tb_or_r h))
  · exact tb_or_l (tb_or_r h)
  · exact tb_or_r h

theorem fwd_core (j : Job) (nd : Node) (S q h τ y : Nat) (hq : q < 4) (hh : h < 6) (hτ : τ < 16)
    (hS : S.testBit (idx q h + τ) = true)
    (hn : nx j nd (idx q h + τ) = some y) : (fwd j nd S).testBit y = true := by
  apply fwdQ_fwd j nd S q y hq
  unfold nx at hn
  simp only [idx_div96 _ _ _ hh hτ, idx_head _ _ _ hh hτ, idx_tape _ _ _ hτ] at hn
  by_cases h0 : h = 0
  · subst h0
    generalize hv : nd.lm.getD q 0 = v at hn
    simp at hn
    obtain ⟨⟨h2, hf⟩, rfl⟩ := hn
    apply tb_or_l; apply tb_or_r
    unfold fwdLm; simp only [hv]; rw [if_pos h2, testBit_put, Nat.testBit_and, testBit_word _ _ _ _ hτ, hS, hf]; rfl
  by_cases h5 : h = 5
  · subst h5
    generalize hv : nd.rm.getD q 0 = v at hn
    simp at hn
    obtain ⟨⟨⟨hX, h2⟩, hf⟩, rfl⟩ := hn
    apply tb_or_r
    have hc : (q != j.X && decide (2 ≤ v)) = true := by simp [hX, h2]
    unfold fwdRm; simp only [hv]; rw [if_pos hc, testBit_put, Nat.testBit_and, testBit_word _ _ _ _ hτ, hS, hf]; rfl
  generalize hb : (τ >>> (h - 1)) &&& 1 = b at hn
  generalize he : nd.ent.getD (2 * q + b) 0 = e at hn
  simp [h0, h5] at hn
  obtain ⟨he0, rfl⟩ := hn
  have X := fwdEnt_bit nd S q b e h τ (by omega) (by omega) hτ hb.symm hS he he0
  have : b = 0 ∨ b = 1 := by have := b2 τ (h - 1); omega
  rcases this with rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l X))
  · exact tb_or_l (tb_or_l (tb_or_r X))

theorem fwd_sound (j : Job) (nd : Node) (S x y : Nat) (hx : x < 384) (hS : S.testBit x = true)
    (hn : nx j nd x = some y) : (fwd j nd S).testBit y = true := by
  have e : idx (x / 96) (x / 16 % 6) + x % 16 = x := by unfold idx; omega
  rw [← e] at hS hn
  exact fwd_core j nd S _ _ _ y (by omega) (by omega) (by omega) hS hn

theorem bwdT_bit (S q b s h τ : Nat) (h1 : 1 ≤ h) (h4 : h ≤ 4) (hτ : τ < 16)
    (hb : b = (τ >>> (h - 1)) &&& 1)
    (hS : S.testBit (idx (s / 4) (tgt (s % 2) h) + setb τ (h - 1) (s / 2 % 2)) = true) :
    (bwdT S q b s h).testBit (idx q h + τ) = true := by
  unfold bwdT; rw [testBit_put]
  have hw : s / 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  apply shDown_bit _ _ _ _ _ hb hw
  have hlt := setb_lt τ (h - 1) (s / 2 % 2) hτ (by omega) hw
  rw [Nat.testBit_and, testBit_word _ _ _ _ hlt, hS, CB_bit _ _ _ h1 h4 hw hlt, shr_and_one,
    setb_bit _ _ _ _ hw, if_pos rfl]
  have : s / 2 % 2 = 0 ∨ s / 2 % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> rfl

theorem bwdE_bit (S q b s h τ : Nat) (h1 : 1 ≤ h) (h4 : h ≤ 4) (hτ : τ < 16)
    (hb : b = (τ >>> (h - 1)) &&& 1)
    (hS : S.testBit (idx (s / 4) (tgt (s % 2) h) + setb τ (h - 1) (s / 2 % 2)) = true) :
    (bwdE S q b s).testBit (idx q h + τ) = true := by
  unfold bwdE
  rcases (by omega : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4) with rfl | rfl | rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l (bwdT_bit _ _ _ _ _ _ h1 h4 hτ hb hS)))
  · exact tb_or_l (tb_or_l (tb_or_r (bwdT_bit _ _ _ _ _ _ h1 h4 hτ hb hS)))
  · exact tb_or_l (tb_or_r (bwdT_bit _ _ _ _ _ _ h1 h4 hτ hb hS))
  · exact tb_or_r (bwdT_bit _ _ _ _ _ _ h1 h4 hτ hb hS)

theorem bwdEnt_bit (nd : Node) (S q b e h τ : Nat) (h1 : 1 ≤ h) (h4 : h ≤ 4) (hτ : τ < 16)
    (hb : b = (τ >>> (h - 1)) &&& 1)
    (hS : S.testBit (idx ((e - 1) / 4) (tgt ((e - 1) % 2) h) + setb τ (h - 1) ((e - 1) / 2 % 2)) = true)
    (he : nd.ent.getD (2 * q + b) 0 = e) (he0 : e ≠ 0) :
    (bwdEnt nd S q b).testBit (idx q h + τ) = true := by
  unfold bwdEnt
  have : (e == 0) = false := by simpa using he0
  simp only [he, this]
  exact bwdE_bit _ _ _ _ _ _ h1 h4 hτ hb hS

theorem bwdQ_bwd (j : Job) (nd : Node) (S q y : Nat) (hq : q < 4) (h : (bwdQ j nd S q).testBit y = true) :
    (bwd j nd S).testBit y = true := by
  unfold bwd
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l h))
  · exact tb_or_l (tb_or_l (tb_or_r h))
  · exact tb_or_l (tb_or_r h)
  · exact tb_or_r h

theorem bwd_core (j : Job) (nd : Node) (S q h τ y : Nat) (hq : q < 4) (hh : h < 6) (hτ : τ < 16)
    (hn : nx j nd (idx q h + τ) = some y) (hS : S.testBit y = true) :
    (bwd j nd S).testBit (idx q h + τ) = true := by
  apply bwdQ_bwd j nd S q _ hq
  unfold nx at hn
  simp only [idx_div96 _ _ _ hh hτ, idx_head _ _ _ hh hτ, idx_tape _ _ _ hτ] at hn
  by_cases h0 : h = 0
  · subst h0
    generalize hv : nd.lm.getD q 0 = v at hn
    simp at hn
    obtain ⟨⟨h2, hf⟩, rfl⟩ := hn
    apply tb_or_l; apply tb_or_r
    unfold bwdLm; simp only [hv]; rw [if_pos h2, testBit_put, Nat.testBit_and, testBit_word _ _ _ _ hτ, hS, hf]; rfl
  by_cases h5 : h = 5
  · subst h5
    generalize hv : nd.rm.getD q 0 = v at hn
    simp at hn
    obtain ⟨⟨⟨hX, h2⟩, hf⟩, rfl⟩ := hn
    apply tb_or_r
    have hc : (q != j.X && decide (2 ≤ v)) = true := by simp [hX, h2]
    unfold bwdRm; simp only [hv]; rw [if_pos hc, testBit_put, Nat.testBit_and, testBit_word _ _ _ _ hτ, hS, hf]; rfl
  generalize hb : (τ >>> (h - 1)) &&& 1 = b at hn
  generalize he : nd.ent.getD (2 * q + b) 0 = e at hn
  simp [h0, h5] at hn
  obtain ⟨he0, rfl⟩ := hn
  have X := bwdEnt_bit nd S q b e h τ (by omega) (by omega) hτ hb.symm hS he he0
  have : b = 0 ∨ b = 1 := by have := b2 τ (h - 1); omega
  rcases this with rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l X))
  · exact tb_or_l (tb_or_l (tb_or_r X))

theorem bwd_sound (j : Job) (nd : Node) (S x y : Nat) (hx : x < 384) (hn : nx j nd x = some y)
    (hS : S.testBit y = true) : (bwd j nd S).testBit x = true := by
  have e : idx (x / 96) (x / 16 % 6) + x % 16 = x := by unfold idx; omega
  rw [← e] at hn ⊢
  exact bwd_core j nd S _ _ _ y (by omega) (by omega) (by omega) hn hS

theorem entMask_bit (q b h τ : Nat) (h1 : 1 ≤ h) (h4 : h ≤ 4) (hτ : τ < 16)
    (hb : b = (τ >>> (h - 1)) &&& 1) : (entMask q b).testBit (idx q h + τ) = true := by
  have hb2 : b < 2 := hb ▸ b2 _ _
  have X : (CB h b).testBit τ = true := by rw [CB_bit _ _ _ h1 h4 hb2 hτ, hb]; simp
  unfold entMask
  rcases (by omega : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4) with rfl | rfl | rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l (by rw [testBit_put]; exact X)))
  · exact tb_or_l (tb_or_l (tb_or_r (by rw [testBit_put]; exact X)))
  · exact tb_or_l (tb_or_r (by rw [testBit_put]; exact X))
  · exact tb_or_r (by rw [testBit_put]; exact X)

theorem knownQ_M (j : Job) (nd : Node) (q y : Nat) (hq : q < 4) (h : (knownQ j nd q).testBit y = true) :
    (knownM j nd).testBit y = true := by
  unfold knownM
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l h))
  · exact tb_or_l (tb_or_l (tb_or_r h))
  · exact tb_or_l (tb_or_r h)
  · exact tb_or_r h

theorem known_core (j : Job) (nd : Node) (q h τ y : Nat) (hq : q < 4) (hh : h < 6) (hτ : τ < 16)
    (hn : nx j nd (idx q h + τ) = some y) : (knownM j nd).testBit (idx q h + τ) = true := by
  apply knownQ_M j nd q _ hq
  unfold nx at hn
  simp only [idx_div96 _ _ _ hh hτ, idx_head _ _ _ hh hτ, idx_tape _ _ _ hτ] at hn
  unfold knownQ
  by_cases h0 : h = 0
  · subst h0
    generalize hv : nd.lm.getD q 0 = v at hn
    simp at hn
    obtain ⟨⟨h2, hf⟩, -⟩ := hn
    apply tb_or_l; apply tb_or_r
    rw [if_pos h2, testBit_put, hf]
  by_cases h5 : h = 5
  · subst h5
    generalize hv : nd.rm.getD q 0 = v at hn
    simp at hn
    obtain ⟨⟨⟨hX, h2⟩, hf⟩, -⟩ := hn
    apply tb_or_r
    have hc : (q != j.X && decide (2 ≤ v)) = true := by simp [hX, h2]
    rw [if_pos hc, testBit_put, hf]
  generalize hb : (τ >>> (h - 1)) &&& 1 = b at hn
  generalize he : nd.ent.getD (2 * q + b) 0 = e at hn
  simp [h0, h5] at hn
  obtain ⟨he0, -⟩ := hn
  have X := entMask_bit q b h τ (by omega) (by omega) hτ hb.symm
  have hne : (e == 0) = false := by simpa using he0
  have : b = 0 ∨ b = 1 := by have := b2 τ (h - 1); omega
  rcases this with rfl | rfl
  · apply tb_or_l; apply tb_or_l; apply tb_or_l
    simp only [Nat.add_zero] at he; simp only [he, hne]; exact X
  · apply tb_or_l; apply tb_or_l; apply tb_or_r
    simp only [he, hne]; exact X

theorem known_sound (j : Job) (nd : Node) (x y : Nat) (hx : x < 384) (hn : nx j nd x = some y) :
    (knownM j nd).testBit x = true := by
  have e : idx (x / 96) (x / 16 % 6) + x % 16 = x := by unfold idx; omega
  rw [← e] at hn ⊢
  exact known_core j nd _ _ _ y (by omega) (by omega) (by omega) hn

theorem openQ_M (j : Job) (nd : Node) (q y : Nat) (hq : q < 4) (h : (openQ j nd q).testBit y = true) :
    (openM j nd).testBit y = true := by
  unfold openM
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l h))
  · exact tb_or_l (tb_or_l (tb_or_r h))
  · exact tb_or_l (tb_or_r h)
  · exact tb_or_r h

theorem open_ent (j : Job) (nd : Node) (q h τ : Nat) (hq : q < 4) (h1 : 1 ≤ h) (h4 : h ≤ 4) (hτ : τ < 16)
    (he : nd.ent.getD (2 * q + ((τ >>> (h - 1)) &&& 1)) 0 = 0) : (openM j nd).testBit (idx q h + τ) = true := by
  apply openQ_M j nd q _ hq
  generalize hb : (τ >>> (h - 1)) &&& 1 = b at he
  have X := entMask_bit q b h τ h1 h4 hτ hb.symm
  unfold openQ
  have : b = 0 ∨ b = 1 := by have := b2 τ (h - 1); omega
  rcases this with rfl | rfl
  · apply tb_or_l; apply tb_or_l; apply tb_or_l
    simp only [Nat.add_zero] at he; simp only [he]; exact X
  · apply tb_or_l; apply tb_or_l; apply tb_or_r
    simp only [he]; exact X

theorem open_lm (j : Job) (nd : Node) (q τ : Nat) (hq : q < 4) (hτ : τ < 16)
    (hv : nd.lm.getD q 0 = 0) (hf : (fromL j q).testBit τ = true) : (openM j nd).testBit (idx q 0 + τ) = true := by
  apply openQ_M j nd q _ hq
  unfold openQ
  apply tb_or_l; apply tb_or_r
  simp only [hv, beq_self_eq_true, ↓reduceIte]; rw [testBit_put, hf]

theorem open_rm (j : Job) (nd : Node) (q τ : Nat) (hq : q < 4) (hτ : τ < 16) (hX : q ≠ j.X)
    (hv : nd.rm.getD q 0 = 0) (hf : (fromR j q).testBit τ = true) : (openM j nd).testBit (idx q 5 + τ) = true := by
  apply openQ_M j nd q _ hq
  unfold openQ
  apply tb_or_r
  have hc : (q != j.X && nd.rm.getD q 0 == 0) = true := by
    rw [hv]; simp only [beq_self_eq_true, Bool.and_true, bne_iff_ne, ne_eq]; exact hX
  rw [if_pos hc, testBit_put, hf]

theorem foldl_keep {α : Type} (f : Nat → α → Nat) (i : Nat)
    (hf : ∀ T c, T.testBit i = true → (f T c).testBit i = true) :
    ∀ (l : List α) (T0 : Nat), T0.testBit i = true → (l.foldl f T0).testBit i = true := by
  intro l
  induction l with
  | nil => intro T0 h; exact h
  | cons a l ih => intro T0 h; exact ih _ (hf _ _ h)

theorem foldl_mem {α : Type} (f : Nat → α → Nat) (i : Nat)
    (hf : ∀ T c, T.testBit i = true → (f T c).testBit i = true) (c : α)
    (hY : ∀ T, (f T c).testBit i = true) :
    ∀ (l : List α) (T0 : Nat), c ∈ l → (l.foldl f T0).testBit i = true := by
  intro l
  induction l with
  | nil => intro T0 h; cases h
  | cons a l ih =>
    intro T0 h
    rcases List.mem_cons.mp h with h | h
    · subst h; exact foldl_keep f i hf l _ (hY _)
    · exact ih _ h

theorem entries_fold (j : Job) (nd : Node) (y : Nat)
    (h : (j.sigs.foldl (fun E c => if used nd c then E else E ||| sigE c) (put 0 1 1)).testBit y = true) :
    (entries j nd).testBit y = true := by
  unfold entries
  exact tb_or_l (tb_or_l (tb_or_l (tb_or_l h)))

theorem entQ_entries (j : Job) (nd : Node) (r y : Nat) (hr : r < 4) (h : (entQ j nd r).testBit y = true) :
    (entries j nd).testBit y = true := by
  unfold entries
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l (tb_or_r h)))
  · exact tb_or_l (tb_or_l (tb_or_r h))
  · exact tb_or_l (tb_or_r h)
  · exact tb_or_r h

theorem fold_step_keep (nd : Node) (i : Nat) :
    ∀ T c, T.testBit i = true → ((fun E c => if used nd c then E else E ||| sigE c) T c).testBit i = true := by
  intro T c h
  simp only []
  split
  · exact h
  · exact tb_or_l h

theorem entries_start (j : Job) (nd : Node) : (entries j nd).testBit (idx 0 1 + 0) = true := by
  apply entries_fold
  apply foldl_keep _ _ (fold_step_keep nd _)
  rw [testBit_put]; rfl

theorem sigE_bit (c h τ : Nat) (h1 : 1 ≤ h) (h4 : h ≤ 4) (hτ : τ < 16)
    (hw : (τ >>> (h - 1)) &&& 1 = c / 2 % 2) :
    (sigE c).testBit (idx (c / 4) (tgt (c % 2) h) + τ) = true := by
  have hX : (CB h (c / 2 % 2)).testBit τ = true := by
    rw [CB_bit _ _ _ h1 h4 (Nat.mod_lt _ (by decide)) hτ, hw]; simp
  have P : ∀ k, (put (c / 4) k (CB h (c / 2 % 2))).testBit (idx (c / 4) k + τ) = true := by
    intro k; rw [testBit_put]; exact hX
  unfold sigE
  simp only []
  by_cases hc : c % 2 = 1
  · have ht : tgt (c % 2) h = h + 1 := by simp [tgt, hc]
    rw [ht, if_pos (by simp [hc])]
    rcases (by omega : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4) with rfl | rfl | rfl | rfl
    · exact tb_or_l (tb_or_l (tb_or_l (P 2)))
    · exact tb_or_l (tb_or_l (tb_or_r (P 3)))
    · exact tb_or_l (tb_or_r (P 4))
    · exact tb_or_r (P 5)
  · have ht : tgt (c % 2) h = h - 1 := by simp [tgt, hc]
    rw [ht, if_neg (by simp [hc])]
    rcases (by omega : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4) with rfl | rfl | rfl | rfl
    · exact tb_or_l (tb_or_l (tb_or_l (P 0)))
    · exact tb_or_l (tb_or_l (tb_or_r (P 1)))
    · exact tb_or_l (tb_or_r (P 2))
    · exact tb_or_r (P 3)

theorem entries_sig (j : Job) (nd : Node) (c h τ : Nat) (hc : c ∈ j.sigs) (hc16 : c < 16) (hu : used nd c = false)
    (h1 : 1 ≤ h) (h4 : h ≤ 4) (hτ : τ < 16) (hw : (τ >>> (h - 1)) &&& 1 = c / 2 % 2) :
    (entries j nd).testBit (idx (c / 4) (tgt (c % 2) h) + τ) = true := by
  apply entries_fold
  apply foldl_mem _ _ (fold_step_keep nd _) c _ _ _ hc
  intro T
  simp only [hu]
  exact tb_or_r (sigE_bit c h τ h1 h4 hτ hw)

theorem allP_bit (h x p τ : Nat) (hp : p < 4) (hx : x.testBit τ = true) : (allP h x).testBit (idx p h + τ) = true := by
  have P : ∀ k, (put k h x).testBit (idx k h + τ) = true := by intro k; rw [testBit_put]; exact hx
  unfold allP
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
  · exact tb_or_l (tb_or_l (tb_or_l (P 0)))
  · exact tb_or_l (tb_or_l (tb_or_r (P 1)))
  · exact tb_or_l (tb_or_r (P 2))
  · exact tb_or_r (P 3)

theorem entries_lm (j : Job) (nd : Node) (r p τ : Nat) (hr : r < 4) (hp : p < 4) (hτ : τ < 16)
    (hv : nd.lm.getD r 0 = 0) (hL : j.L.getD r 0 ≠ 0) (hf : (fromL j r).testBit τ = true) :
    (entries j nd).testBit (idx p 1 + τ) = true := by
  apply entQ_entries j nd r _ hr
  unfold entQ
  apply tb_or_l
  have hc : (nd.lm.getD r 0 == 0 && j.L.getD r 0 != 0) = true := by
    rw [hv]; simp only [beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq]; exact hL
  rw [if_pos hc]
  exact allP_bit _ _ _ _ hp hf

theorem entries_rm (j : Job) (nd : Node) (r p τ : Nat) (hr : r < 4) (hp : p < 4) (hτ : τ < 16) (hX : r ≠ j.X)
    (hv : nd.rm.getD r 0 = 0) (hR : j.R.getD r 0 ≠ 0) (hf : (fromR j r).testBit τ = true) :
    (entries j nd).testBit (idx p 4 + τ) = true := by
  apply entQ_entries j nd r _ hr
  unfold entQ
  apply tb_or_r
  have hc : (r != j.X && nd.rm.getD r 0 == 0 && j.R.getD r 0 != 0) = true := by
    rw [hv]; simp only [beq_self_eq_true, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨hX, hR⟩
  rw [if_pos hc]
  exact allP_bit _ _ _ _ hp hf

set_option exponentiation.threshold 512 in
theorem big_bit (K x : Nat) (hK : K < 2 ^ 384) (hx : 384 ≤ x) : K.testBit x = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hK (Nat.pow_le_pow_right (by decide) hx))

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 512 in
theorem oddh_bit (x : Nat) : ODDH.testBit x = (decide (x < 384) && x / 16 % 2 == 1) := by
  by_cases hx : x < 384
  · have : ∀ y < 384, ODDH.testBit y = (decide (y < 384) && y / 16 % 2 == 1) := by decide
    exact this x hx
  · rw [big_bit _ _ (by decide) (by omega)]; simp [hx]
set_option maxRecDepth 20000 in
set_option exponentiation.threshold 512 in
theorem evenh_bit (x : Nat) : EVENH.testBit x = (decide (x < 384) && x / 16 % 2 == 0) := by
  by_cases hx : x < 384
  · have : ∀ y < 384, EVENH.testBit y = (decide (y < 384) && y / 16 % 2 == 0) := by decide
    exact this x hx
  · rw [big_bit _ _ (by decide) (by omega)]; simp [hx]

end N4C

-- ===== (N4Pop) =====
namespace N4C
namespace Pop
def fl (w : Nat) (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => p 0 + 2 ^ w * fl w (fun i => p (i + 1)) n

def psum (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => psum c k + c k

theorem fl_add (w : Nat) : ∀ n (p q : Nat → Nat),
    fl w p n + fl w q n = fl w (fun i => p i + q i) n := by
  intro n; induction n with
  | zero => intro p q; simp [fl]
  | succ n ih =>
    intro p q
    simp only [fl]
    rw [← ih (fun i => p (i+1)) (fun i => q (i+1)), Nat.mul_add]; omega

theorem fl_sub (w n : Nat) (p q : Nat → Nat) (h : ∀ i, q i ≤ p i) :
    fl w p n - fl w q n = fl w (fun i => p i - q i) n := by
  have := fl_add w n (fun i => p i - q i) q
  have e : (fun i => p i - q i + q i) = p := by funext i; have := h i; omega
  rw [e] at this; omega

theorem and_split (w a b c d : Nat) (ha : a < 2^w) (hc : c < 2^w) :
    (a + 2^w*b) &&& (c + 2^w*d) = (a &&& c) + 2^w*(b &&& d) := by
  have hp : 0 < 2^w := Nat.two_pow_pos w
  conv => lhs; rw [← Nat.mod_add_div ((a + 2^w*b) &&& (c + 2^w*d)) (2^w)]
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha,
    Nat.div_eq_of_lt hc, Nat.zero_add, Nat.zero_add]

theorem fl_and (w : Nat) : ∀ n (p q : Nat → Nat), (∀ i, p i < 2^w) → (∀ i, q i < 2^w) →
    (fl w p n &&& fl w q n) = fl w (fun i => p i &&& q i) n := by
  intro n; induction n with
  | zero => intro p q _ _; simp [fl]
  | succ n ih =>
    intro p q hp hq
    simp only [fl]
    rw [and_split _ _ _ _ _ (hp 0) (hq 0), ih _ _ (fun i => hp (i+1)) (fun i => hq (i+1))]

theorem fl_mod_s (w s : Nat) (hs : s ≤ w) (p : Nat → Nat) : ∀ n, p n = 0 →
    fl w p n % 2^s = p 0 % 2^s := by
  intro n hn
  cases n with
  | zero => simp [fl, hn]
  | succ n =>
    simp only [fl]
    have hw : 2^w = 2^s * 2^(w-s) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hw, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem fl_shift (w s : Nat) (hs : s ≤ w) : ∀ n (p : Nat → Nat), p n = 0 →
    fl w p n >>> s = fl w (fun i => p i / 2^s + 2^(w-s) * (p (i+1) % 2^s)) n := by
  have hw : 2^w = 2^s * 2^(w-s) := by rw [← Nat.pow_add]; congr 1; omega
  have hps : 0 < 2^s := Nat.two_pow_pos s
  intro n; induction n with
  | zero => intro p _; simp [fl, Nat.shiftRight_eq_div_pow]
  | succ n ih =>
    intro p hn
    have hm := fl_mod_s w s hs (fun i => p (i+1)) n hn
    have ih' := ih (fun i => p (i+1)) hn
    simp only [Nat.shiftRight_eq_div_pow] at ih' ⊢
    simp only [fl]
    rw [← ih', ← hm]
    generalize fl w (fun i => p (i + 1)) n = A
    have e1 : p 0 + 2^w * A = p 0 % 2^s + 2^s * (p 0 / 2^s + 2^(w-s) * A) := by
      rw [hw, Nat.mul_add, Nat.mul_assoc]; have := Nat.mod_add_div (p 0) (2^s); omega
    rw [e1, Nat.add_mul_div_left _ _ hps, Nat.div_eq_of_lt (Nat.mod_lt _ hps), Nat.zero_add]
    have e2 : 2^(w-s) * A = 2^(w-s) * (A % 2^s) + 2^w * (A / 2^s) := by
      conv => lhs; rw [← Nat.mod_add_div A (2^s)]
      rw [Nat.mul_add, hw, Nat.mul_left_comm, Nat.mul_assoc]
    omega

theorem fl_regroup (w : Nat) : ∀ n (p : Nat → Nat),
    fl w p (2*n) = fl (2*w) (fun j => p (2*j) + 2^w * p (2*j+1)) n := by
  intro n; induction n with
  | zero => intro p; simp [fl]
  | succ n ih =>
    intro p
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    simp only [fl]
    rw [ih]
    have hf : (fun j => p (2*j+1+1) + 2^w * p (2*j+1+1+1)) =
        (fun j => p (2*(j+1)) + 2^w * p (2*(j+1)+1)) := by
      funext j; rw [show 2*(j+1) = 2*j+1+1 by omega]
    simp only [Nat.mul_zero, Nat.zero_add] at hf ⊢
    rw [hf, show 2*w = w + w by omega, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
    omega

theorem fl_top (w : Nat) : ∀ n (p : Nat → Nat), fl w p (n+1) = fl w p n + 2^(w*n) * p n := by
  intro n; induction n with
  | zero => intro p; simp [fl]
  | succ n ih =>
    intro p
    rw [fl, ih (fun i => p (i+1))]
    conv => rhs; rw [fl]
    rw [show w*(n+1) = w + w*n by rw [Nat.mul_succ]; omega, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
    omega

theorem fl_lt (w : Nat) : ∀ n (p : Nat → Nat), (∀ i, i < n → p i < 2^w) → fl w p n < 2^(w*n) := by
  intro n; induction n with
  | zero => intro p _; simp [fl]
  | succ n ih =>
    intro p hp
    have h1 := ih (fun i => p (i+1)) (fun i hi => hp (i+1) (by omega))
    have h0 := hp 0 (by omega)
    simp only [fl]
    rw [show w*(n+1) = w + w*n by rw [Nat.mul_succ]; omega, Nat.pow_add]
    have := Nat.mul_le_mul_left (2^w) (show fl w (fun i => p (i+1)) n + 1 ≤ 2^(w*n) by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

theorem fl_digits (w : Nat) : ∀ n x, x < 2^(w*n) → x = fl w (fun i => x / 2^(w*i) % 2^w) n := by
  intro n; induction n with
  | zero => intro x hx; simp at hx; simp [fl, hx]
  | succ n ih =>
    intro x hx
    have hp : 0 < 2^w := Nat.two_pow_pos w
    have hq : x / 2^w < 2^(w*n) := by
      rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_add]
      rw [show w*n + w = w*(n+1) by rw [Nat.mul_succ]]; exact hx
    have := ih _ hq
    simp only [fl]
    have hf : (fun i => x / 2^w / 2^(w*i) % 2^w) = (fun i => x / 2^(w*(i+1)) % 2^w) := by
      funext i; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm (w*i)]
    rw [hf] at this
    rw [← this, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    exact (Nat.mod_add_div x (2^w)).symm

theorem mod_split (m N c Y : Nat) (hc : c < m) (hN : 0 < N) :
    (c + m*Y) % (m*N) = c + m*(Y % N) := by
  have e : c + m*Y = (c + m*(Y % N)) + (m*N)*(Y/N) := by
    conv => lhs; rw [← Nat.mod_add_div Y N]
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have := Nat.mul_le_mul_left m (show Y % N + 1 ≤ N from Nat.mod_lt _ hN)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem psum_shift (c : Nat → Nat) : ∀ k,
    psum (fun i => c (i+1) + if i = 0 then c 0 else 0) (k+1) = psum c (k+1+1) := by
  intro k; induction k with
  | zero => simp [psum]; omega
  | succ k ih =>
    show psum _ (k+1) + _ = psum c (k+1+1) + c (k+1+1)
    rw [ih]; simp

theorem add_fl (w a n : Nat) (p : Nat → Nat) :
    a + fl w p (n+1) = fl w (fun i => p i + if i = 0 then a else 0) (n+1) := by
  simp only [fl]; simp; omega

theorem fl_ones (w : Nat) : ∀ n (c : Nat → Nat), (∀ k, k < n → psum c (k+1) < 2^w) →
    (fl w c n * fl w (fun _ => 1) n) % 2^(w*n) = fl w (fun k => psum c (k+1)) n := by
  intro n; induction n with
  | zero => intro c _; simp [fl]
  | succ n ih =>
    intro c hc
    have hc0 : c 0 < 2^w := by have := hc 0 (by omega); simpa [psum] using this
    have hC : fl w c (n+1) = c 0 + 2^w * fl w (fun i => c (i+1)) n := rfl
    have hO1 : fl w (fun _ => 1) (n+1) = 1 + 2^w * fl w (fun _ => 1) n := rfl
    have hO2 := fl_top w n (fun _ => 1)
    have hR : fl w (fun k => psum c (k+1)) (n+1) =
        psum c (0+1) + 2^w * fl w (fun k => psum c (k+1+1)) n := rfl
    rw [hC, hO1, hR, show w*(n+1) = w + w*n by rw [Nat.mul_succ]; omega, Nat.pow_add]
    rw [hO1] at hO2
    have hA : ∀ A', (c 0 + 2^w * A') * (1 + 2^w * fl w (fun _ => 1) n) =
        c 0 + 2^w * ((c 0 + A') * fl w (fun _ => 1) n + 2^(w*n) * A') := by
      intro A'
      generalize fl w (fun _ => 1) n = O at hO2 ⊢
      have h2 := congrArg (fun t => 2^w * A' * t) hO2
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
        Nat.mul_comm, Nat.mul_left_comm] at h2 ⊢
      omega
    rw [hA, mod_split _ _ _ _ hc0 (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
    have hp1 : psum c (0+1) = c 0 := by simp [psum]
    rw [hp1]
    congr 2
    cases n with
    | zero => simp [fl]
    | succ m =>
      rw [add_fl, ih _ (fun k hk => by rw [psum_shift]; exact hc (k+1) (by omega))]
      congr 1; funext k; exact psum_shift c k

theorem psum_le (c : Nat → Nat) (B : Nat) (h : ∀ i, c i ≤ B) : ∀ k, psum c k ≤ B * k := by
  intro k; induction k with
  | zero => simp [psum]
  | succ k ih => simp only [psum]; have := h k; rw [Nat.mul_succ]; omega

def pr (f : Nat → Nat) : Nat → Nat := fun j => f (2*j) + f (2*j+1)

theorem psum_pair (f : Nat → Nat) : ∀ n, psum (pr f) n = psum f (2*n) := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    show psum (pr f) n + (f (2*n) + f (2*n+1)) = psum f (2*n) + f (2*n) + f (2*n+1)
    rw [ih]; omega

theorem cnt_psum (f : Nat → Bool) : ∀ n, DP017.cnt f n = psum (fun i => if f i then 1 else 0) n := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => simp only [DP017.cnt, psum, ih]

/-- pointwise facts -/
theorem pw1 : ∀ a, a < 4 → ∀ b, b < 4 → (a / 2^1 + 2^(2-1) * (b % 2^1)) &&& 1 = a / 2 := by decide
theorem pw2 : ∀ a, a < 3 → ∀ b, b < 3 → ∀ c, c < 3 → ∀ d, d < 3 →
    ((a + 2^2*b) &&& 3) + (((a+2^2*b)/2^2 + 2^(2*2-2)*((c + 2^2*d) % 2^2)) &&& 3) = a + b := by
  decide

theorem comb (v a b c d : Nat) (ha : a < 2^v) (hc : c < 2^v) (hab : a + b < 2^v) :
    ((a + 2^v*b) + ((a + 2^v*b)/2^v + 2^(2*v-v)*((c + 2^v*d) % 2^v))) &&& (2^v - 1) = a + b := by
  have hp := Nat.two_pow_pos v
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hc, show 2*v - v = v by omega, Nat.and_two_pow_sub_one_eq_mod]
  have e : (a + 2^v*b) + (0 + b + 2^v*c) = (a+b) + 2^v*(b+c) := by rw [Nat.mul_add]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab]

def F1 (x : Nat) : Nat := x - ((x >>> 1) &&& K1)
def F2 (x : Nat) : Nat := (x &&& K2) + ((x >>> 2) &&& K2)
def F3 (x : Nat) : Nat := (x + (x >>> 4)) &&& K4
def F4 (x : Nat) : Nat := (x + (x >>> 8)) &&& K8
def F5 (x : Nat) : Nat := ((x * ONES16) >>> 368) &&& 0xFFFF

theorem popcount_F (x : Nat) : popcount x = F5 (F4 (F3 (F2 (F1 x)))) := rfl

set_option maxRecDepth 100000

theorem K1_fl : K1 = fl 2 (fun _ => 1) 192 := by decide
theorem K2_fl : K2 = fl (2*2) (fun _ => 3) 96 := by decide
theorem K4_fl : K4 = fl (2*4) (fun _ => 2^4 - 1) 48 := by decide
theorem K8_fl : K8 = fl (2*8) (fun _ => 2^8 - 1) 24 := by decide
theorem ONES_fl : ONES16 = fl 16 (fun _ => 1) 24 := by decide

theorem step1 (d : Nat → Nat) (hd : ∀ i, d i < 4) (h0 : d 192 = 0) :
    F1 (fl 2 d 192) = fl 2 (fun i => d i - d i / 2) 192 := by
  unfold F1
  rw [fl_shift 2 1 (by decide) 192 d h0, K1_fl,
    fl_and 2 192 _ _ (fun i => by have := hd i; have := hd (i+1); omega) (fun _ => by decide)]
  have e : (fun i => (d i / 2^1 + 2^(2-1) * (d (i+1) % 2^1)) &&& 1) = (fun i => d i / 2) := by
    funext i; exact pw1 _ (hd i) _ (hd (i+1))
  rw [e]
  exact fl_sub 2 192 d _ (fun i => Nat.div_le_self _ _)

theorem step2 (e : Nat → Nat) (he : ∀ i, e i ≤ 2) (h0 : ∀ i, 192 ≤ i → e i = 0) :
    F2 (fl 2 e 192) = fl 4 (pr e) 96 := by
  unfold F2
  rw [show (192:Nat) = 2*96 from rfl, fl_regroup 2 96 e]
  rw [fl_shift (2*2) 2 (by decide) 96 _ (by simp [h0])]
  rw [K2_fl, fl_and (2*2) 96 _ _ (fun i => by have := he (2*i); have := he (2*i+1); omega)
      (fun _ => by decide),
    fl_and (2*2) 96 _ _ (fun i => by
      have := he (2*i); have := he (2*i+1); have := he (2*(i+1)); have := he (2*(i+1)+1); omega)
      (fun _ => by decide),
    fl_add]
  congr 1
  funext j
  exact pw2 _ (by have := he (2*j); omega) _ (by have := he (2*j+1); omega)
    _ (by have := he (2*(j+1)); omega) _ (by have := he (2*(j+1)+1); omega)

theorem step3 (g : Nat → Nat) (hg : ∀ i, g i ≤ 4) (h0 : ∀ i, 96 ≤ i → g i = 0) :
    F3 (fl 4 g 96) = fl 8 (pr g) 48 := by
  unfold F3
  rw [show (96:Nat) = 2*48 from rfl, fl_regroup 4 48 g]
  rw [fl_shift (2*4) 4 (by decide) 48 _ (by simp [h0]), fl_add, K4_fl,
    fl_and (2*4) 48 _ _ (fun i => by
      have := hg (2*i); have := hg (2*i+1); have := hg (2*(i+1)); have := hg (2*(i+1)+1); omega)
      (fun _ => by decide)]
  congr 1
  funext j
  exact comb 4 _ _ _ _ (by have := hg (2*j); omega) (by have := hg (2*(j+1)); omega)
    (by have := hg (2*j); have := hg (2*j+1); omega)

theorem step4 (h : Nat → Nat) (hh : ∀ i, h i ≤ 8) (h0 : ∀ i, 48 ≤ i → h i = 0) :
    F4 (fl 8 h 48) = fl 16 (pr h) 24 := by
  unfold F4
  rw [show (48:Nat) = 2*24 from rfl, fl_regroup 8 24 h]
  rw [fl_shift (2*8) 8 (by decide) 24 _ (by simp [h0]), fl_add, K8_fl,
    fl_and (2*8) 24 _ _ (fun i => by
      have := hh (2*i); have := hh (2*i+1); have := hh (2*(i+1)); have := hh (2*(i+1)+1); omega)
      (fun _ => by decide)]
  congr 1
  funext j
  exact comb 8 _ _ _ _ (by have := hh (2*j); omega) (by have := hh (2*(j+1)); omega)
    (by have := hh (2*j); have := hh (2*j+1); omega)

theorem div_mod_eq (a m k : Nat) : a / 2^m % 2^k = a % 2^(m+k) / 2^m % 2^k := by
  conv => lhs; rw [← Nat.mod_add_div a (2^(m+k))]
  rw [Nat.pow_add, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
    Nat.add_mul_mod_self_left]

theorem step5 (c : Nat → Nat) (hc : ∀ i, c i ≤ 16) : F5 (fl 16 c 24) = psum c 24 := by
  unfold F5
  have hb : ∀ k, psum c (k+1) ≤ 16 * (k+1) := fun k => psum_le c 16 hc (k+1)
  have hP := fl_ones 16 24 c (fun k hk => by have := hb k; omega)
  rw [← ONES_fl] at hP
  rw [show (0xFFFF : Nat) = 2^16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, div_mod_eq, show 368 + 16 = 16*24 from rfl, hP,
    show (24:Nat) = 23 + 1 from rfl, fl_top]
  have hlt := fl_lt 16 23 (fun k => psum c (k+1)) (fun k hk => by have := hb k; omega)
  rw [show 16*23 = 368 from rfl] at hlt ⊢
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  apply Nat.mod_eq_of_lt
  have := hb 23; omega

theorem bits_pr (x : Nat) :
    (fun i => x / 2^(2*i) % 2^2 - x / 2^(2*i) % 2^2 / 2) =
      pr (fun i => if x.testBit i then 1 else 0) := by
  funext i
  show _ = (if x.testBit (2*i) then 1 else 0) + (if x.testBit (2*i+1) then 1 else 0)
  have hd : x / 2^(2*i+1) = x / 2^(2*i) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hd]
  generalize x / 2^(2*i) = y
  by_cases h1 : y % 2 = 1 <;> by_cases h2 : y / 2 % 2 = 1 <;> simp [h1, h2] <;> omega

end Pop

open Pop in
theorem popcount_eq (x : Nat) (hx : x < 2 ^ 384) :
    popcount x = DP017.cnt (fun i => x.testBit i) 384 := by
  have hX : x = fl 2 (fun i => x / 2^(2*i) % 2^2) 192 := fl_digits 2 192 x hx
  have hz : ∀ i, 192 ≤ i → x / 2^(2*i) % 2^2 = 0 := by
    intro i hi
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
  have s1 := step1 (fun i => x / 2^(2*i) % 2^2) (fun i => Nat.mod_lt _ (by decide)) (hz 192 (Nat.le_refl _))
  rw [← hX, bits_pr] at s1
  rw [popcount_F, s1]
  generalize hb : (fun i => if x.testBit i then 1 else 0) = b
  have hb1 : ∀ i, b i ≤ 1 := by intro i; rw [← hb]; dsimp only; split <;> omega
  have hb0 : ∀ i, 384 ≤ i → b i = 0 := by
    intro i hi; rw [← hb]; dsimp only
    rw [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))]
    rfl
  have e1 : ∀ i, pr b i ≤ 2 := fun i => by have := hb1 (2*i); have := hb1 (2*i+1); unfold pr; omega
  have e0 : ∀ i, 192 ≤ i → pr b i = 0 := fun i hi => by
    unfold pr; rw [hb0 _ (by omega), hb0 _ (by omega)]
  have g1 : ∀ i, pr (pr b) i ≤ 4 := fun i => by have := e1 (2*i); have := e1 (2*i+1); unfold pr at *; omega
  have g0 : ∀ i, 96 ≤ i → pr (pr b) i = 0 := fun i hi => by
    show pr b (2*i) + pr b (2*i+1) = 0; rw [e0 _ (by omega), e0 _ (by omega)]
  have h1 : ∀ i, pr (pr (pr b)) i ≤ 8 := fun i => by
    have := g1 (2*i); have := g1 (2*i+1); show pr (pr b) (2*i) + pr (pr b) (2*i+1) ≤ 8; omega
  have h0 : ∀ i, 48 ≤ i → pr (pr (pr b)) i = 0 := fun i hi => by
    show pr (pr b) (2*i) + pr (pr b) (2*i+1) = 0; rw [g0 _ (by omega), g0 _ (by omega)]
  have H1 : ∀ i, pr (pr (pr (pr b))) i ≤ 16 := fun i => by
    have := h1 (2*i); have := h1 (2*i+1); show pr (pr (pr b)) (2*i) + pr (pr (pr b)) (2*i+1) ≤ 16; omega
  rw [step2 _ e1 e0, step3 _ g1 g0, step4 _ h1 h0, step5 _ H1, cnt_psum, hb,
    psum_pair, psum_pair, psum_pair, psum_pair]

end N4C

-- ===== (N4Count) =====
/-!
# Abstract block counting (Theorem 1 of boundlab, injection form)

A run `c 0, …, c t` (distinct codes < 384) is cut into maximal blocks of known edges
(`nx (c i) = some (c (i+1))`).  Configuration `c i` is sent to the pair (end of its block, distance to it):
the block end `c j` lies in level `H (j - i)` (levels = forward images of `U` along known edges inside `LIVE`).
-/
namespace N4C
open DP017 Stab

/-! ## Generalised pigeonhole -/

theorem cnt_lt_of_lt (P : Nat → Bool) (y y' : Nat) (h : y < y') (hp : P y = true) : cnt P y < cnt P y' :=
  cnt_lt_of P y y' h hp

/-- an injection of the counted `i < T` into `{y < M | P y}` -/
theorem cnt_inj (f P : Nat → Bool) (g : Nat → Nat) (T M : Nat)
    (hg : ∀ i, i < T → f i = true → g i < M ∧ P (g i) = true)
    (hinj : ∀ i i', i < T → i' < T → f i = true → f i' = true → g i = g i' → i = i') :
    cnt f T ≤ cnt P M := by
  apply cnt_pigeon f (fun i => cnt P (g i)) T (cnt P M)
  · intro i hi hf
    obtain ⟨h1, h2⟩ := hg i hi hf
    exact cnt_lt_of P (g i) M h1 h2
  · intro i i' hi hi' hf hf' he
    obtain ⟨_, h2⟩ := hg i hi hf
    obtain ⟨_, h2'⟩ := hg i' hi' hf'
    apply hinj i i' hi hi' hf hf'
    rcases Nat.lt_trichotomy (g i) (g i') with h | h | h
    · have := cnt_lt_of P _ _ h h2; omega
    · exact h
    · have := cnt_lt_of P _ _ h h2'; omega

/-- splitting a count over `N * B` into `N` blocks of size `B` -/
theorem cnt_blocks (P : Nat → Bool) (B : Nat) : ∀ N,
    cnt P (N * B) = sumTo (fun k => cnt (fun x => P (k * B + x)) B) N := by
  intro N; induction N with
  | zero => simp [cnt, sumTo]
  | succ N ih =>
    rw [Nat.succ_mul, cnt_add, ih]; rfl

/-! ## Block ends -/

/-- end of the block of known edges starting at `i` (fuel `f = t - i`) -/
def bend (c : Nat → Nat) (nx : Nat → Option Nat) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if nx (c i) = some (c (i + 1)) then bend c nx f (i + 1) else i

theorem bend_spec (c : Nat → Nat) (nx : Nat → Option Nat) (t : Nat) : ∀ f i, i + f = t →
    i ≤ bend c nx f i ∧ bend c nx f i ≤ t ∧
    (∀ m, i ≤ m → m < bend c nx f i → nx (c m) = some (c (m + 1))) ∧
    (bend c nx f i < t → nx (c (bend c nx f i)) ≠ some (c (bend c nx f i + 1))) := by
  intro f
  induction f with
  | zero => intro i hi; simp only [bend]; refine ⟨Nat.le_refl _, by omega, fun m h1 h2 => by omega, fun h => by omega⟩
  | succ f ih =>
    intro i hi
    simp only [bend]
    split
    · rename_i hk
      obtain ⟨a, b, c', d⟩ := ih (i + 1) (by omega)
      refine ⟨by omega, b, ?_, d⟩
      intro m h1 h2
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · subst h; exact hk
      · exact c' m (by omega) h2
    · rename_i hk
      exact ⟨Nat.le_refl _, by omega, fun m h1 h2 => by omega, fun _ => hk⟩

/-! ## The counting theorem -/

/-- **Block counting.**  `side x = x / 16 % 2`; `Q` = roots allowed to be visited.
The configurations of the run on side `z` are at most
`Σ_{k<N} #{x ∈ H k ∩ OPEN ∩ Q, (side x + k) ≡ z}` plus `#{m ≤ dF, (1 + m) ≡ z}`. -/
theorem block_count (c : Nat → Nat) (t : Nat) (nx : Nat → Option Nat) (OPEN FIN LIVE U E : Nat)
    (H : Nat → Nat) (N dF z : Nat) (Q : Nat → Bool)
    (hlt : ∀ i, i ≤ t → c i < 384)
    (hdist : ∀ i i', i < i' → i' ≤ t → c i ≠ c i')
    (hside : ∀ i, i < t → (c (i + 1) / 16 + 1) % 2 = c i / 16 % 2)
    (hstep : ∀ i, i < t → nx (c i) = some (c (i + 1)) ∨
      (OPEN.testBit (c i) = true ∧ E.testBit (c (i + 1)) = true))
    (hQ : ∀ i, i < t → nx (c i) ≠ some (c (i + 1)) → Q (c i) = true)
    (hfin : FIN.testBit (c t) = true)
    (hfinside : c t / 16 % 2 = 1)
    (hE0 : E.testBit (c 0) = true)
    (hLO : ∀ x, x < 384 → OPEN.testBit x = true → LIVE.testBit x = true)
    (hLF : ∀ x, x < 384 → FIN.testBit x = true → LIVE.testBit x = true)
    (hLC : ∀ x y, x < 384 → nx x = some y → LIVE.testBit y = true → LIVE.testBit x = true)
    (hU0 : ∀ x, x < 384 → E.testBit x = true → LIVE.testBit x = true → U.testBit x = true)
    (hUC : ∀ x y, x < 384 → U.testBit x = true → nx x = some y → LIVE.testBit y = true → U.testBit y = true)
    (hH0 : H 0 = U)
    (hHs : ∀ k x y, x < 384 → (H k).testBit x = true → nx x = some y → LIVE.testBit y = true →
      (H (k + 1)).testBit y = true)
    (hHN : H N = 0)
    (hdF : ∀ m x, m < N → x < 384 → (H m).testBit x = true → FIN.testBit x = true → m + 1 ≤ dF) :
    cnt (fun i => c i / 16 % 2 == z) (t + 1) ≤
      sumTo (fun k => cnt (fun x => ((H k).testBit x && OPEN.testBit x && Q x) && ((x / 16 + k) % 2 == z)) 384) N +
      cnt (fun m => decide (m + 1 ≤ dF) && ((1 + m) % 2 == z)) N := by
  -- (a) every visited configuration is live
  have hlive : ∀ d, d ≤ t → LIVE.testBit (c (t - d)) = true := by
    intro d
    induction d with
    | zero => intro _; simpa using hLF (c t) (hlt t (Nat.le_refl _)) hfin
    | succ d ih =>
      intro hd
      have hi : t - (d + 1) < t := by omega
      have e1 : t - (d + 1) + 1 = t - d := by omega
      rcases hstep _ hi with h | ⟨h, _⟩
      · rw [e1] at h
        exact hLC _ _ (hlt _ (by omega)) h (ih (by omega))
      · exact hLO _ (hlt _ (by omega)) h
  have hlive' : ∀ i, i ≤ t → LIVE.testBit (c i) = true := by
    intro i hi; have := hlive (t - i) (by omega); rwa [show t - (t - i) = i by omega] at this
  -- (b) every visited configuration is in U
  have hU : ∀ i, i ≤ t → U.testBit (c i) = true := by
    intro i
    induction i with
    | zero => intro _; exact hU0 _ (hlt 0 (by omega)) hE0 (hlive' 0 (by omega))
    | succ i ih =>
      intro hi
      rcases hstep i (by omega) with h | ⟨_, h⟩
      · exact hUC _ _ (hlt i (by omega)) (ih (by omega)) h (hlive' _ hi)
      · exact hU0 _ (hlt _ hi) h (hlive' _ hi)
  -- block ends
  let J : Nat → Nat := fun i => bend c nx (t - i) i
  have hJ : ∀ i, i ≤ t → i ≤ J i ∧ J i ≤ t ∧ (∀ m, i ≤ m → m < J i → nx (c m) = some (c (m + 1))) ∧
      (J i < t → nx (c (J i)) ≠ some (c (J i + 1))) := fun i hi => bend_spec c nx t (t - i) i (by omega)
  -- (d) the block end is in level J i - i
  have hlev : ∀ i, i ≤ t → ∀ m, m ≤ J i - i → (H m).testBit (c (i + m)) = true := by
    intro i hi m
    induction m with
    | zero => intro _; rw [hH0]; exact hU i hi
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2, h3, _⟩ := hJ i hi
      have hk := h3 (i + m) (by omega) (by omega)
      have := hHs m _ _ (hlt _ (by omega)) (ih (by omega)) hk (hlive' _ (by omega))
      rwa [show i + (m + 1) = i + m + 1 by omega]
  -- (e) the block length is < N
  have hlen : ∀ i, i ≤ t → J i - i < N := by
    intro i hi
    apply Classical.byContradiction; intro hn
    obtain ⟨h1, h2, _, _⟩ := hJ i hi
    have := hlev i hi N (by omega)
    rw [hHN] at this; simp at this
  -- side bookkeeping
  have hsd : ∀ i, i ≤ t → ∀ m, i + m ≤ t → (c (i + m) / 16 + m) % 2 = c i / 16 % 2 := by
    intro i hi m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have := hside (i + m) (by omega)
      have := ih (by omega)
      rw [show i + (m + 1) = i + m + 1 by omega]; omega
  -- the injection
  let P1 : Nat → Bool := fun y =>
    ((H (y / 384)).testBit (y % 384) && OPEN.testBit (y % 384) && Q (y % 384)) && ((y % 384 / 16 + y / 384) % 2 == z)
  let P2 : Nat → Bool := fun m => decide (m + 1 ≤ dF) && ((1 + m) % 2 == z)
  let P : Nat → Bool := fun y => if y < N * 384 then P1 y else P2 (y - N * 384)
  let g : Nat → Nat := fun i => if J i < t then (J i - i) * 384 + c (J i) else N * 384 + (t - i)
  have hcnt := cnt_inj (fun i => c i / 16 % 2 == z) P g (t + 1) (N * 384 + N) ?_ ?_
  · -- evaluate cnt P
    have e1 : cnt P (N * 384 + N) = cnt P1 (N * 384) + cnt P2 N := by
      rw [cnt_add]
      have a1 : cnt P (N * 384) = cnt P1 (N * 384) :=
        cnt_ext _ _ _ (fun k hk => by simp only [P, hk, ite_true])
      have a2 : cnt (fun k => P (N * 384 + k)) N = cnt P2 N :=
        cnt_ext _ _ _ (fun k _ => by simp only [P, show ¬ (N * 384 + k < N * 384) by omega, ite_false, Nat.add_sub_cancel_left])
      rw [a1, a2]
    have e2 : cnt P1 (N * 384) = sumTo (fun k => cnt (fun x =>
        ((H k).testBit x && OPEN.testBit x && Q x) && ((x / 16 + k) % 2 == z)) 384) N := by
      rw [cnt_blocks]
      apply sumTo_ext; intro k _
      apply cnt_ext; intro x hx
      simp only [P1, show (k * 384 + x) / 384 = k by omega, show (k * 384 + x) % 384 = x by omega]
    rw [e1, e2] at hcnt; exact hcnt
  · intro i hi hf
    have hi' : i ≤ t := by omega
    obtain ⟨h1, h2, h3, h4⟩ := hJ i hi'
    have hl := hlen i hi'
    have hs := hsd i hi' (J i - i) (by omega)
    rw [show i + (J i - i) = J i by omega] at hs
    have hz : c i / 16 % 2 = z := by simpa using hf
    by_cases hb : J i < t
    · have hg : g i = (J i - i) * 384 + c (J i) := by simp only [g, hb, ite_true]
      have hc := hlt (J i) h2
      rw [hg]
      refine ⟨by omega, ?_⟩
      have hlt1 : (J i - i) * 384 + c (J i) < N * 384 := by
        have : (J i - i + 1) * 384 ≤ N * 384 := Nat.mul_le_mul_right _ hl
        rw [Nat.add_mul] at this; omega
      simp only [P, hlt1, ite_true, P1, show ((J i - i) * 384 + c (J i)) / 384 = J i - i by omega,
        show ((J i - i) * 384 + c (J i)) % 384 = c (J i) by omega]
      have hH := hlev i hi' (J i - i) (Nat.le_refl _)
      rw [show i + (J i - i) = J i by omega] at hH
      have hnk := h4 hb
      have hO : OPEN.testBit (c (J i)) = true := by
        rcases hstep (J i) hb with h | ⟨h, _⟩
        · exact absurd h hnk
        · exact h
      have hq := hQ (J i) hb hnk
      simp only [hH, hO, hq, Bool.and_self, Bool.true_and, beq_iff_eq]
      omega
    · have hJt : J i = t := by omega
      have hg : g i = N * 384 + (t - i) := by simp only [g, hb, ite_false]
      rw [hg]
      have hl' : t - i < N := by omega
      refine ⟨by omega, ?_⟩
      simp only [P, show ¬ (N * 384 + (t - i) < N * 384) by omega, ite_false, P2, Nat.add_sub_cancel_left]
      have hH := hlev i hi' (t - i) (by omega)
      rw [show i + (t - i) = t by omega] at hH
      have hd := hdF (t - i) (c t) hl' (hlt t (Nat.le_refl _)) hH hfin
      rw [hJt] at hs
      simp only [hd, decide_true, Bool.true_and, beq_iff_eq]
      omega
  · intro i i' hi hi' _ _ he
    have hit : i ≤ t := by omega
    have hit' : i' ≤ t := by omega
    obtain ⟨h1, h2, _, _⟩ := hJ i hit
    obtain ⟨h1', h2', _, _⟩ := hJ i' hit'
    have hl := hlen i hit
    have hl' := hlen i' hit'
    have hc := hlt (J i) h2
    have hc' := hlt (J i') h2'
    by_cases hb : J i < t <;> by_cases hb' : J i' < t
    · simp only [g, hb, hb', ite_true] at he
      have q1 : J i - i = J i' - i' := by omega
      have q2 : c (J i) = c (J i') := by omega
      have q3 : J i = J i' := by
        rcases Nat.lt_trichotomy (J i) (J i') with h | h | h
        · exact absurd q2 (hdist _ _ h h2')
        · exact h
        · exact absurd q2.symm (hdist _ _ h h2)
      omega
    · simp only [g, hb, hb', ite_true, ite_false] at he
      have : (J i - i + 1) * 384 ≤ N * 384 := Nat.mul_le_mul_right _ hl
      rw [Nat.add_mul] at this; omega
    · simp only [g, hb, hb', ite_true, ite_false] at he
      have : (J i' - i' + 1) * 384 ≤ N * 384 := Nat.mul_le_mul_right _ hl'
      rw [Nat.add_mul] at this; omega
    · simp only [g, hb, hb', ite_false] at he
      omega

end N4C

-- ===== (N4Bridge) =====
/-!
# Bridge: a 4-state machine that agrees with a node of the checker
-/
namespace N4C
open DLBAParity DP017 Stab

/-- code of a configuration -/
def code (c : Config 4) : Nat := idx c.state.val c.head + tapeNat c.tape

/-- signature code `q'*4 + w*2 + d` of work entry `e = 2q+b` -/
def entSig (M : Machine 4) (e : Nat) : Option Nat :=
  match resR M e with
  | some k => some (k / 2 * 4 + k % 2 * 2 + 1)
  | none => match resL M e with
    | some k => some (k / 2 * 4 + k % 2 * 2)
    | none => none

def lmOf (M : Machine 4) (q : Fin 4) : Nat :=
  match M.δ q .lend with
  | some (p, .lend, .R) => p.val + 2
  | _ => 1

def rmOf (M : Machine 4) (q : Fin 4) : Nat :=
  match M.δ q .rend with
  | some (p, .rend, .L) => p.val + 2
  | _ => 1

structure Agree (M : Machine 4) (j : Job) (nd : Node) : Prop where
  len : nd.ent.length = 8
  ent : ∀ e, e < 8 → nd.ent.getD e 0 ≠ 0 → entSig M e = some (nd.ent.getD e 0 - 1)
  lm : ∀ q : Fin 4, nd.lm.getD q.val 0 ≠ 0 → j.L.getD q.val 0 ≠ 0 → nd.lm.getD q.val 0 = lmOf M q
  rm : ∀ q : Fin 4, q.val ≠ j.X → nd.rm.getD q.val 0 ≠ 0 → j.R.getD q.val 0 ≠ 0 → nd.rm.getD q.val 0 = rmOf M q

/-! ## Tapes -/

theorem testBit_eq_bit (x k : Nat) : x.testBit k = decide (bit x k = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; rfl

theorem tapeNat_testBit (l : List (Fin 2)) (k : Nat) : (tapeNat l).testBit k = (l[k]? == some 1) := by
  by_cases hk : k < l.length
  · obtain ⟨b, hb⟩ := exists_get l k hk
    rw [testBit_eq_bit, tapeNat_bit l k b hb, hb]
    rcases b with ⟨b, hb2⟩
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  · have h1 : l[k]? = none := by simp; omega
    rw [h1]
    have h2 : tapeNat l < 2 ^ k :=
      Nat.lt_of_lt_of_le (tapeNat_lt l) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow h2]

theorem shr_and1_bit (x i : Nat) : (x >>> i) &&& 1 = bit x i := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; rfl

theorem tapeNat_set (l : List (Fin 2)) (i : Nat) (w : Fin 2) (hi : i < l.length) :
    tapeNat (l.set i w) = setb (tapeNat l) i w.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [setb_bit _ _ _ _ w.isLt, tapeNat_testBit, tapeNat_testBit, List.getElem?_set]
  by_cases hk : k = i
  · subst hk
    rcases w with ⟨w, hw⟩
    match w, hw with
    | 0, _ => simp [hi]
    | 1, _ => simp [hi]
  · have : i ≠ k := fun h => hk h.symm
    simp [hk, this]

theorem tape_bit_val (l : List (Fin 2)) (i : Nat) (b : Fin 2) (hb : l[i]? = some b) :
    (tapeNat l >>> i) &&& 1 = b.val := by
  rw [shr_and1_bit, tapeNat_bit l i b hb]

/-! ## Steps by cell kind -/

theorem step_lend (M : Machine 4) (c c' : Config 4) (h0 : c.head = 0) (hs : step M c = some c') :
    ∃ p, M.δ c.state .lend = some (p, .lend, .R) ∧ c' = ⟨p, 1, c.tape⟩ := by
  have rc : DLBAParity.read c = .lend := by simp [DLBAParity.read, h0]
  unfold step at hs
  rw [rc] at hs
  rcases hδ : M.δ c.state .lend with _ | ⟨p, s, d⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s <;> cases d <;> simp [h0] at hs
    exact ⟨p, rfl, by rw [← hs]⟩

theorem step_rend (M : Machine 4) (c c' : Config 4) (hl : c.tape.length = 4) (h5 : c.head = 5)
    (hs : step M c = some c') :
    ∃ p, M.δ c.state .rend = some (p, .rend, .L) ∧ c' = ⟨p, 4, c.tape⟩ := by
  have rc : DLBAParity.read c = .rend := by simp [DLBAParity.read, h5, hl]
  unfold step at hs
  rw [rc] at hs
  rcases hδ : M.δ c.state .rend with _ | ⟨p, s, d⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s <;> cases d <;> simp [h5, hl] at hs
    exact ⟨p, rfl, by rw [← hs]⟩

theorem step_work (M : Machine 4) (c c' : Config 4) (hl : c.tape.length = 4) (h1 : 1 ≤ c.head)
    (h4 : c.head ≤ 4) (hs : step M c = some c') :
    ∃ b p w d, c.tape[c.head - 1]? = some b ∧ M.δ c.state (.work b) = some (p, .work w, d) ∧
      c' = ⟨p, (match d with | .R => c.head + 1 | .L => c.head - 1), c.tape.set (c.head - 1) w⟩ := by
  obtain ⟨b, hb⟩ := exists_get c.tape (c.head - 1) (by omega)
  have rc := read_work c b (by omega) hb
  unfold step at hs
  rw [rc] at hs
  rcases hδ : M.δ c.state (.work b) with _ | ⟨p, s, d⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s with
    | lend => simp at hs
    | rend => simp at hs
    | work w =>
      refine ⟨b, p, w, d, hb, hδ, ?_⟩
      cases d with
      | L => simp [show c.head ≠ 0 by omega] at hs; rw [← hs]
      | R => simp [show c.head ≤ c.tape.length by omega] at hs; rw [← hs]

/-! ## Signatures -/

theorem entSig_R (M : Machine 4) (q : Fin 4) (b : Fin 2) (p : Fin 4) (w : Fin 2)
    (hδ : M.δ q (.work b) = some (p, .work w, .R)) :
    entSig M (2 * q.val + b.val) = some (p.val * 4 + w.val * 2 + 1) := by
  unfold entSig; rw [resR_of M q b p w hδ]; simp only [Option.some.injEq]
  have := w.isLt; omega

theorem entSig_L (M : Machine 4) (q : Fin 4) (b : Fin 2) (p : Fin 4) (w : Fin 2)
    (hδ : M.δ q (.work b) = some (p, .work w, .L)) :
    entSig M (2 * q.val + b.val) = some (p.val * 4 + w.val * 2) := by
  have hR : resR M (2 * q.val + b.val) = none := by
    rw [resR_eq, hδ]; rfl
  unfold entSig; rw [hR, resL_of M q b p w hδ]; simp only [Option.some.injEq]
  have := w.isLt; omega

end N4C

-- ===== (N4Compat) =====
/-!
# One step of the machine versus the node (`compat`), injectivity of signatures (balanced)
-/
namespace N4C
open DLBAParity DP017 Stab

/-! ## Balanced tables: entries have distinct signatures -/

theorem cnt_remove (f : Nat → Bool) (e : Nat) : ∀ N, e < N → f e = true →
    cnt (fun x => f x && x != e) N + 1 = cnt f N := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro hN hf
    simp only [cnt]
    by_cases hNe : N = e
    · subst hNe
      have : cnt (fun x => f x && x != N) N = cnt f N :=
        cnt_ext _ _ _ (fun k hk => by simp [show k ≠ N by omega])
      simp [this, hf]
    · have := ih (by omega) hf
      simp [hNe]; omega

theorem cnt_le_mono (f g : Nat → Bool) (h : ∀ k, f k = true → g k = true) : ∀ N, cnt f N ≤ cnt g N := by
  intro N; induction N with
  | zero => simp [cnt]
  | succ N ih =>
    simp only [cnt]
    cases hf : f N
    · simp; split <;> omega
    · simp [h N hf]; omega

theorem resR_inj (M : Machine 4) (hbal : Balanced M) (e e' k : Nat) (he : e < 8) (he' : e' < 8)
    (h1 : resR M e = some k) (h2 : resR M e' = some k) : e = e' := by
  apply Classical.byContradiction; intro hne
  let r' : Nat → Option Nat := fun x => if x = e' then none else resR M x
  have hA : nR M ≤ cnt (fun x => (r' x).isSome) (2 * 4) := by
    apply cnt_image
    intro k' _ hk
    have hk' : ∃ x, x < 2 * 4 ∧ resR M x = some k' := by simpa [sigR] using hk
    obtain ⟨x, hx, hr⟩ := hk'
    by_cases hxe : x = e'
    · subst hxe
      refine ⟨e, by omega, ?_⟩
      simp only [r', show e ≠ x from hne, ite_false]; rw [h1, ← h2, hr]
    · exact ⟨x, hx, by simp only [r', hxe, ite_false]; exact hr⟩
  have hB : cnt (fun x => (r' x).isSome) 8 ≤ cnt (fun x => (resR M x).isSome && x != e') 8 :=
    cnt_le_mono _ _ (fun k hk => by
      simp only [r'] at hk; by_cases hke : k = e'
      · simp [hke] at hk
      · simp [hke] at hk ⊢; exact hk) 8
  have hC := cnt_remove (fun x => (resR M x).isSome) e' 8 he' (by simp [h2])
  have hL : nL M ≤ cnt (fun e => (resL M e).isSome) (2 * 4) :=
    cnt_image _ _ _ _ (fun k _ hk => by simpa [sigL] using hk)
  have h3 := cnt_or _ _ (resR_resL M) (2 * 4)
  have h4 := cnt_le (fun e => (resR M e).isSome || (resL M e).isSome) (2 * 4)
  obtain ⟨ha, hb⟩ := hbal
  simp only [show 2 * 4 = 8 by rfl] at *
  omega

theorem resL_inj (M : Machine 4) (hbal : Balanced M) (e e' k : Nat) (he : e < 8) (he' : e' < 8)
    (h1 : resL M e = some k) (h2 : resL M e' = some k) : e = e' := by
  apply Classical.byContradiction; intro hne
  let r' : Nat → Option Nat := fun x => if x = e' then none else resL M x
  have hA : nL M ≤ cnt (fun x => (r' x).isSome) (2 * 4) := by
    apply cnt_image
    intro k' _ hk
    have hk' : ∃ x, x < 2 * 4 ∧ resL M x = some k' := by simpa [sigL] using hk
    obtain ⟨x, hx, hr⟩ := hk'
    by_cases hxe : x = e'
    · subst hxe
      refine ⟨e, by omega, ?_⟩
      simp only [r', show e ≠ x from hne, ite_false]; rw [h1, ← h2, hr]
    · exact ⟨x, hx, by simp only [r', hxe, ite_false]; exact hr⟩
  have hB : cnt (fun x => (r' x).isSome) 8 ≤ cnt (fun x => (resL M x).isSome && x != e') 8 :=
    cnt_le_mono _ _ (fun k hk => by
      simp only [r'] at hk; by_cases hke : k = e'
      · simp [hke] at hk
      · simp [hke] at hk ⊢; exact hk) 8
  have hC := cnt_remove (fun x => (resL M x).isSome) e' 8 he' (by simp [h2])
  have hR : nR M ≤ cnt (fun e => (resR M e).isSome) (2 * 4) :=
    cnt_image _ _ _ _ (fun k _ hk => by simpa [sigR] using hk)
  have h3 := cnt_or _ _ (resR_resL M) (2 * 4)
  have h4 := cnt_le (fun e => (resR M e).isSome || (resL M e).isSome) (2 * 4)
  obtain ⟨ha, hb⟩ := hbal
  simp only [show 2 * 4 = 8 by rfl] at *
  omega

theorem entSig_inj (M : Machine 4) (hbal : Balanced M) (e e' s : Nat) (he : e < 8) (he' : e' < 8)
    (h1 : entSig M e = some s) (h2 : entSig M e' = some s) : e = e' := by
  unfold entSig at h1 h2
  rcases hr : resR M e with _ | k <;> rcases hr' : resR M e' with _ | k' <;> rw [hr] at h1 <;> rw [hr'] at h2
  · rcases hl : resL M e with _ | m <;> rcases hl' : resL M e' with _ | m' <;> rw [hl] at h1 <;> rw [hl'] at h2
    all_goals simp at h1 h2
    have hmm : m = m' := by omega
    subst hmm; exact resL_inj M hbal e e' m he he' hl hl'
  · rcases hl : resL M e with _ | m <;> rw [hl] at h1 <;> simp at h1 h2 <;> omega
  · rcases hl' : resL M e' with _ | m' <;> rw [hl'] at h2 <;> simp at h1 h2 <;> omega
  · simp at h1 h2
    have hkk : k = k' := by omega
    subst hkk; exact resR_inj M hbal e e' k he he' hr hr'

/-! ## Job membership of signatures -/

theorem b2n_shr (a b : Bool) (w : Nat) (hw : w < 2) (h : (if w = 0 then a else b) = true) :
    ((b2n a + 2 * b2n b) >>> w) &&& 1 == 1 := by
  have : w = 0 ∨ w = 1 := by omega
  rcases this with rfl | rfl <;> cases a <;> cases b <;> simp_all <;> decide

theorem sig_mem_R (M : Machine 4) (j : Job) (hjob : JobOf M j) (hwf : wf j = true) (p : Fin 4) (w : Fin 2)
    (hs : sigR M (2 * p.val + w.val) = true) : p.val * 4 + w.val * 2 + 1 ∈ j.sigs := by
  have hsig : j.sigs = sigsOf j.R j.L := by
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at hwf; exact hwf.2
  rw [hsig, sigsOf, List.mem_filter, List.mem_range]
  have hp := p.isLt; have hw := w.isLt
  refine ⟨by omega, ?_⟩
  have e1 : (p.val * 4 + w.val * 2 + 1) % 2 = 1 := by omega
  have e2 : (p.val * 4 + w.val * 2 + 1) / 4 = p.val := by omega
  have e3 : (p.val * 4 + w.val * 2 + 1) / 2 % 2 = w.val := by omega
  simp only [e1, e2, e3, beq_self_eq_true, ite_true]
  rw [(hjob p.val hp).1, rset]
  apply b2n_shr _ _ _ hw
  have : w.val = 0 ∨ w.val = 1 := by omega
  rcases this with h | h <;> simp [h] at hs ⊢ <;> exact hs

theorem sig_mem_L (M : Machine 4) (j : Job) (hjob : JobOf M j) (hwf : wf j = true) (p : Fin 4) (w : Fin 2)
    (hs : sigL M (2 * p.val + w.val) = true) : p.val * 4 + w.val * 2 ∈ j.sigs := by
  have hsig : j.sigs = sigsOf j.R j.L := by
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at hwf; exact hwf.2
  rw [hsig, sigsOf, List.mem_filter, List.mem_range]
  have hp := p.isLt; have hw := w.isLt
  refine ⟨by omega, ?_⟩
  have e1 : (p.val * 4 + w.val * 2) % 2 = 0 := by omega
  have e2 : (p.val * 4 + w.val * 2) / 4 = p.val := by omega
  have e3 : (p.val * 4 + w.val * 2) / 2 % 2 = w.val := by omega
  simp only [e1, e2, e3, show ((0 : Nat) == 1) = false by rfl, Bool.false_eq_true, ite_false]
  rw [(hjob p.val hp).2, lset]
  apply b2n_shr _ _ _ hw
  have : w.val = 0 ∨ w.val = 1 := by omega
  rcases this with h | h <;> simp [h] at hs ⊢ <;> exact hs

theorem unused_of (M : Machine 4) (j : Job) (nd : Node) (hA : Agree M j nd) (hbal : Balanced M)
    (e s : Nat) (he : e < 8) (h0 : nd.ent.getD e 0 = 0) (hs : entSig M e = some s) : used nd s = false := by
  unfold used
  apply Classical.byContradiction; intro hu
  simp only [Bool.not_eq_false, List.contains_iff_mem] at hu
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hu
  have hi8 : i < 8 := by rw [hA.len] at hi; exact hi
  have hg : nd.ent.getD i 0 = s + 1 := by simp [List.getD, hi, hie]
  have h2 := hA.ent i hi8 (by omega)
  rw [hg, show s + 1 - 1 = s by omega] at h2
  have := entSig_inj M hbal e i s he hi8 hs h2
  subst this; omega

theorem L_ne_of (j : Job) (q τ : Nat) (hτ : τ < 16) (h : (fromL j q).testBit τ = true) : j.L.getD q 0 ≠ 0 := by
  rw [fromL_bit j q τ hτ] at h; intro h0; rw [h0] at h; simp at h

theorem R_ne_of (j : Job) (q τ : Nat) (hτ : τ < 16) (h : (fromR j q).testBit τ = true) : j.R.getD q 0 ≠ 0 := by
  rw [fromR_bit j q τ hτ] at h; intro h0; rw [h0] at h; simp at h

/-! ## compat -/

def dirN : Dir → Nat
  | .R => 1
  | .L => 0


theorem compat (M : Machine 4) (j : Job) (nd : Node) (hA : Agree M j nd) (hjob : JobOf M j)
    (hwf : wf j = true) (hbal : Balanced M) (X : Fin 4) (hX : X.val = j.X) (hXh : rmOf M X = 1)
    (c c' : Config 4) (hl : c.tape.length = 4) (hh : c.head ≤ 5)
    (hm0 : c.head = 0 → (fromL j c.state.val).testBit (tapeNat c.tape) = true)
    (hm5 : c.head = 5 → (fromR j c.state.val).testBit (tapeNat c.tape) = true)
    (hs : step M c = some c') :
    nx j nd (code c) = some (code c') ∨
      (nx j nd (code c) = none ∧ (openM j nd).testBit (code c) = true ∧ (entries j nd).testBit (code c') = true) := by
  have hτ : tapeNat c.tape < 16 := by have := tapeNat_lt c.tape; rw [hl] at this; exact this
  have hq := c.state.isLt
  have hnx : nx j nd (code c) =
      (let q := c.state.val; let h := c.head; let τ := tapeNat c.tape
      if h == 0 then
        let v := nd.lm.getD q 0
        if decide (2 ≤ v) && (fromL j q).testBit τ then some (idx (v - 2) 1 + τ) else none
      else if h == 5 then
        let v := nd.rm.getD q 0
        if q != j.X && decide (2 ≤ v) && (fromR j q).testBit τ then some (idx (v - 2) 4 + τ) else none
      else
        let b := (τ >>> (h - 1)) &&& 1
        let e := nd.ent.getD (2 * q + b) 0
        if e == 0 then none else
        let s := e - 1
        some (idx (s / 4) (tgt (s % 2) h) + setb τ (h - 1) ((s / 2) % 2))) := by
    unfold nx code
    rw [idx_div96 _ _ _ (by omega) hτ, idx_head _ _ _ (by omega) hτ, idx_tape _ _ _ hτ]
  rw [hnx]
  by_cases h0 : c.head = 0
  · -- left marker
    obtain ⟨p, hδ, rfl⟩ := step_lend M c c' h0 hs
    have hf := hm0 h0
    have hL := L_ne_of j _ _ hτ hf
    have hlm : lmOf M c.state = p.val + 2 := by simp [lmOf, hδ]
    simp only [h0, beq_self_eq_true, ite_true, hf, Bool.and_true]
    by_cases hv : nd.lm.getD c.state.val 0 = 0
    · right
      simp only [hv, show ¬ (2 ≤ 0) by omega, decide_false, Bool.false_eq_true, ite_false, true_and]
      constructor
      · unfold code; rw [h0]; exact open_lm j nd _ _ hq hτ hv hf
      · exact entries_lm j nd c.state.val p.val _ hq p.isLt hτ hv hL hf
    · left
      have := hA.lm c.state hv hL
      rw [hlm] at this
      simp only [this, show 2 ≤ p.val + 2 by omega, decide_true, ite_true, Nat.add_sub_cancel, code]
  by_cases h5 : c.head = 5
  · -- right marker
    obtain ⟨p, hδ, rfl⟩ := step_rend M c c' hl h5 hs
    have hf := hm5 h5
    have hR := R_ne_of j _ _ hτ hf
    have hrm : rmOf M c.state = p.val + 2 := by simp [rmOf, hδ]
    have hqX : c.state.val ≠ j.X := by
      intro he
      have : c.state = X := Fin.ext (by rw [he, hX])
      rw [this, hXh] at hrm; omega
    simp only [h5, show ((5 : Nat) == 0) = false by rfl, Bool.false_eq_true, ite_false, beq_self_eq_true,
      ite_true, hf, Bool.and_true, show (c.state.val != j.X) = true by simp [hqX], Bool.true_and]
    by_cases hv : nd.rm.getD c.state.val 0 = 0
    · right
      simp only [hv, show ¬ (2 ≤ 0) by omega, decide_false, Bool.false_eq_true, ite_false, true_and]
      constructor
      · unfold code; rw [h5]; exact open_rm j nd _ _ hq hτ hqX hv hf
      · exact entries_rm j nd c.state.val p.val _ hq p.isLt hτ hqX hv hR hf
    · left
      have := hA.rm c.state hqX hv hR
      rw [hrm] at this
      simp only [this, show 2 ≤ p.val + 2 by omega, decide_true, ite_true, Nat.add_sub_cancel, code]
  · -- interior
    have h1 : 1 ≤ c.head := by omega
    have h4 : c.head ≤ 4 := by omega
    obtain ⟨b, p, w, d, hb, hδ, rfl⟩ := step_work M c c' hl h1 h4 hs
    have hbv := tape_bit_val c.tape (c.head - 1) b hb
    simp only [show (c.head == 0) = false by simp [h0], show (c.head == 5) = false by simp [h5],
      Bool.false_eq_true, ite_false, hbv]
    have hsig : entSig M (2 * c.state.val + b.val) =
        some (p.val * 4 + w.val * 2 + dirN d) := by
      cases d
      · rw [entSig_L M c.state b p w hδ]; rfl
      · rw [entSig_R M c.state b p w hδ]; rfl
    have hlen' : c.head - 1 < c.tape.length := by omega
    have hset := tapeNat_set c.tape (c.head - 1) w hlen'
    have he8 : 2 * c.state.val + b.val < 8 := by have := b.isLt; omega
    have hw := w.isLt; have hp := p.isLt
    by_cases hv : nd.ent.getD (2 * c.state.val + b.val) 0 = 0
    · right
      simp only [hv, beq_self_eq_true, ite_true, true_and]
      constructor
      · unfold code; exact open_ent j nd _ _ _ hq h1 h4 hτ (by rw [hbv]; exact hv)
      · have hu := unused_of M j nd hA hbal _ _ he8 hv hsig
        have hτ' : setb (tapeNat c.tape) (c.head - 1) w.val < 16 := setb_lt _ _ _ hτ (by omega) hw
        have hwb : (setb (tapeNat c.tape) (c.head - 1) w.val >>> (c.head - 1)) &&& 1 = w.val := by
          rw [shr_and_one, setb_bit _ _ _ _ hw]
          have : w.val = 0 ∨ w.val = 1 := by omega
          rcases this with h | h <;> simp [h]
        cases d with
        | L =>
          have hmem := sig_mem_L M j hjob hwf p w (sigL_of M c.state b p w hδ)
          have := entries_sig j nd (p.val * 4 + w.val * 2) c.head _ hmem (by omega) (by simpa [dirN] using hu) h1 h4 hτ'
            (by rw [hwb]; omega)
          simp only [code, hset]
          rw [show (p.val * 4 + w.val * 2) / 4 = p.val by omega, show (p.val * 4 + w.val * 2) % 2 = 0 by omega,
            tgt] at this
          simpa using this
        | R =>
          have hmem := sig_mem_R M j hjob hwf p w (sigR_of M c.state b p w hδ)
          have := entries_sig j nd (p.val * 4 + w.val * 2 + 1) c.head _ hmem (by omega) (by simpa [dirN] using hu) h1 h4 hτ'
            (by rw [hwb]; omega)
          simp only [code, hset]
          rw [show (p.val * 4 + w.val * 2 + 1) / 4 = p.val by omega, show (p.val * 4 + w.val * 2 + 1) % 2 = 1 by omega,
            tgt] at this
          simpa using this
    · left
      have hk := hA.ent _ he8 hv
      rw [hsig] at hk
      have hk' : nd.ent.getD (2 * c.state.val + b.val) 0 = p.val * 4 + w.val * 2 + dirN d + 1 := by
        have := Option.some.inj hk; omega
      simp only [hk', show (p.val * 4 + w.val * 2 + dirN d + 1 == 0) = false by simp,
        Bool.false_eq_true, ite_false, Nat.add_sub_cancel, code, hset, Option.some.injEq]
      cases d
      · simp only [tgt, dirN, Nat.add_zero, show (p.val * 4 + w.val * 2) / 4 = p.val by omega,
          show (p.val * 4 + w.val * 2) % 2 = 0 by omega, show (p.val * 4 + w.val * 2) / 2 % 2 = w.val by omega]
        simp
      · simp only [tgt, dirN, show (p.val * 4 + w.val * 2 + 1) / 4 = p.val by omega,
          show (p.val * 4 + w.val * 2 + 1) % 2 = 1 by omega, show (p.val * 4 + w.val * 2 + 1) / 2 % 2 = w.val by omega]
        simp

end N4C

-- ===== (N4Sound) =====
/-!
# Soundness of `bound1` (boundlab Theorem 1) for a machine agreeing with a node
-/
namespace N4C
open DLBAParity DP017 Stab

/-! ## Closures -/

theorem liveLoop_spec (j : Job) (nd : Node) (K : Nat) : ∀ f L R, liveLoop j nd K f L = some R →
    (∀ x, L.testBit x = true → R.testBit x = true) ∧
    (∀ x, (bwd j nd R &&& K).testBit x = true → R.testBit x = true) := by
  intro f
  induction f with
  | zero => intro L R h; simp [liveLoop] at h
  | succ f ih =>
    intro L R h
    simp only [liveLoop] at h
    split at h
    · rename_i he
      have he' : (L ||| (bwd j nd L &&& K)) = L := by simpa using he
      cases h
      refine ⟨fun x hx => hx, fun x hx => ?_⟩
      rw [← he']; simp [Nat.testBit_or, hx]
    · obtain ⟨h1, h2⟩ := ih _ _ h
      exact ⟨fun x hx => h1 x (by simp [Nat.testBit_or, hx]), h2⟩

theorem fwdLoop_spec (j : Job) (nd : Node) (K LIVE : Nat) : ∀ f U R, fwdLoop j nd K LIVE f U = some R →
    (∀ x, U.testBit x = true → R.testBit x = true) ∧
    (∀ x, (fwd j nd (R &&& K) &&& LIVE).testBit x = true → R.testBit x = true) := by
  intro f
  induction f with
  | zero => intro U R h; simp [fwdLoop] at h
  | succ f ih =>
    intro U R h
    simp only [fwdLoop] at h
    split at h
    · rename_i he
      have he' : (U ||| (fwd j nd (U &&& K) &&& LIVE)) = U := by simpa using he
      cases h
      refine ⟨fun x hx => hx, fun x hx => ?_⟩
      rw [← he']; simp [Nat.testBit_or, hx]
    · obtain ⟨h1, h2⟩ := ih _ _ h
      exact ⟨fun x hx => h1 x (by simp [Nat.testBit_or, hx]), h2⟩

/-! ## Levels -/

def lev (j : Job) (nd : Node) (K LIVE U : Nat) : Nat → Nat
  | 0 => U
  | k + 1 => fwd j nd (lev j nd K LIVE U k &&& K) &&& LIVE

def A0 (j : Job) (nd : Node) (OPEN K LIVE U m : Nat) : Nat :=
  if m % 2 == 0 then popcount (lev j nd K LIVE U m &&& OPEN &&& EVENH)
  else popcount (lev j nd K LIVE U m &&& OPEN &&& ODDH)
def A1 (j : Job) (nd : Node) (OPEN K LIVE U m : Nat) : Nat :=
  if m % 2 == 0 then popcount (lev j nd K LIVE U m &&& OPEN &&& ODDH)
  else popcount (lev j nd K LIVE U m &&& OPEN &&& EVENH)

theorem levelLoop_spec (j : Job) (nd : Node) (OPEN K LIVE FIN U : Nat) : ∀ f k s0 s1 d ls st', d ≤ k →
    levelLoop j nd OPEN K LIVE FIN f ⟨k, lev j nd K LIVE U k, s0, s1, d, ls⟩ = some st' →
    ∃ N, k ≤ N ∧ lev j nd K LIVE U N = 0 ∧
      st'.s0 + sumTo (A0 j nd OPEN K LIVE U) k = s0 + sumTo (A0 j nd OPEN K LIVE U) N ∧
      st'.s1 + sumTo (A1 j nd OPEN K LIVE U) k = s1 + sumTo (A1 j nd OPEN K LIVE U) N ∧
      d ≤ st'.dF1 ∧
      (∀ m, k ≤ m → m < N → (lev j nd K LIVE U m &&& FIN) ≠ 0 → m + 1 ≤ st'.dF1) := by
  intro f
  induction f with
  | zero => intro k s0 s1 d ls st' _ h; simp [levelLoop] at h
  | succ f ih =>
    intro k s0 s1 d ls st' hdk h
    simp only [levelLoop] at h
    split at h
    · rename_i hz
      cases h
      refine ⟨k, Nat.le_refl _, by simpa using hz, rfl, rfl, Nat.le_refl _, fun m h1 h2 => by omega⟩
    · rename_i hz
      have hnd : (if (lev j nd K LIVE U k &&& FIN != 0) = true then k + 1 else d) ≤ k + 1 := by
        split <;> omega
      have h' := ih (k + 1) _ _ _ _ st' hnd h
      obtain ⟨N, hN, h0, hs0, hs1, hd, hF⟩ := h'
      have e1 : sumTo (A0 j nd OPEN K LIVE U) (k + 1) = sumTo (A0 j nd OPEN K LIVE U) k + A0 j nd OPEN K LIVE U k := rfl
      have e2 : sumTo (A1 j nd OPEN K LIVE U) (k + 1) = sumTo (A1 j nd OPEN K LIVE U) k + A1 j nd OPEN K LIVE U k := rfl
      have e3 : (if (k % 2 == 0) = true then s0 + popcount (lev j nd K LIVE U k &&& OPEN &&& EVENH)
          else s0 + popcount (lev j nd K LIVE U k &&& OPEN &&& ODDH)) = s0 + A0 j nd OPEN K LIVE U k := by
        unfold A0; split <;> rfl
      have e4 : (if (k % 2 == 0) = true then s1 + popcount (lev j nd K LIVE U k &&& OPEN &&& ODDH)
          else s1 + popcount (lev j nd K LIVE U k &&& OPEN &&& EVENH)) = s1 + A1 j nd OPEN K LIVE U k := by
        unfold A1; split <;> rfl
      rw [e3] at hs0; rw [e4] at hs1
      refine ⟨N, by omega, h0, by omega, by omega, ?_, ?_⟩
      · split at hd <;> omega
      · intro m h1 h2 h3
        rcases Nat.eq_or_lt_of_le h1 with he | hlt
        · rw [← he] at h3 ⊢
          have : (if (lev j nd K LIVE U k &&& FIN != 0) = true then k + 1 else d) = k + 1 := by
            simp [h3]
          omega
        · exact hF m (by omega) h2 h3

/-! ## Counting helpers -/

theorem and_lt384 (x : Nat) (K : Nat) (hK : K < 2 ^ 384) : x &&& K < 2 ^ 384 := Nat.and_lt_two_pow x hK

theorem evenh_lt : EVENH < 2 ^ 384 := by
  set_option exponentiation.threshold 512 in decide
theorem oddh_lt : ODDH < 2 ^ 384 := by
  set_option exponentiation.threshold 512 in decide

theorem pop_even (H O : Nat) : popcount (H &&& O &&& EVENH) =
    cnt (fun x => (H.testBit x && O.testBit x) && (decide (x < 384) && x / 16 % 2 == 0)) 384 := by
  rw [popcount_eq _ (and_lt384 _ _ evenh_lt)]
  apply cnt_ext; intro x _
  simp only [Nat.testBit_and, evenh_bit]

theorem pop_odd (H O : Nat) : popcount (H &&& O &&& ODDH) =
    cnt (fun x => (H.testBit x && O.testBit x) && (decide (x < 384) && x / 16 % 2 == 1)) 384 := by
  rw [popcount_eq _ (and_lt384 _ _ oddh_lt)]
  apply cnt_ext; intro x _
  simp only [Nat.testBit_and, oddh_bit]

theorem A0_eq (j : Job) (nd : Node) (OPEN K LIVE U m : Nat) :
    A0 j nd OPEN K LIVE U m =
      cnt (fun x => ((lev j nd K LIVE U m).testBit x && OPEN.testBit x && (fun _ => true) x) &&
        ((x / 16 + m) % 2 == 0)) 384 := by
  unfold A0
  by_cases hm : m % 2 = 0
  · rw [if_pos (by simp [hm]), pop_even]
    apply cnt_ext; intro x hx
    rw [show (x / 16 + m) % 2 = x / 16 % 2 by omega]
    simp [hx, Bool.and_assoc]
  · rw [if_neg (by simp [hm]), pop_odd]
    apply cnt_ext; intro x hx
    have : ((x / 16 + m) % 2 == 0) = (x / 16 % 2 == 1) := by
      rcases Nat.mod_two_eq_zero_or_one (x / 16) with h | h
      · rw [show (x / 16 + m) % 2 = 1 by omega, h]; rfl
      · rw [show (x / 16 + m) % 2 = 0 by omega, h]; rfl
    rw [this]
    simp [hx, Bool.and_assoc]

theorem A1_eq (j : Job) (nd : Node) (OPEN K LIVE U m : Nat) :
    A1 j nd OPEN K LIVE U m =
      cnt (fun x => ((lev j nd K LIVE U m).testBit x && OPEN.testBit x && (fun _ => true) x) &&
        ((x / 16 + m) % 2 == 1)) 384 := by
  unfold A1
  by_cases hm : m % 2 = 0
  · rw [if_pos (by simp [hm]), pop_odd]
    apply cnt_ext; intro x hx
    rw [show (x / 16 + m) % 2 = x / 16 % 2 by omega]
    simp [hx, Bool.and_assoc]
  · rw [if_neg (by simp [hm]), pop_even]
    apply cnt_ext; intro x hx
    have : ((x / 16 + m) % 2 == 1) = (x / 16 % 2 == 0) := by
      rcases Nat.mod_two_eq_zero_or_one (x / 16) with h | h
      · rw [show (x / 16 + m) % 2 = 1 by omega, h]; rfl
      · rw [show (x / 16 + m) % 2 = 0 by omega, h]; rfl
    rw [this]
    simp [hx, Bool.and_assoc]

theorem cnt_false : ∀ k, cnt (fun _ => false) k = 0 := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp [cnt, ih]

theorem cnt_bounded (f : Nat → Bool) (B : Nat) (hf : ∀ m, f m = true → m < B) : ∀ N, cnt f N ≤ cnt f B := by
  intro N
  by_cases hN : N ≤ B
  · exact cnt_mono f N B hN
  · obtain ⟨k, rfl⟩ : ∃ k, N = B + k := ⟨N - B, by omega⟩
    rw [cnt_add]
    have : cnt (fun x => f (B + x)) k = 0 := by
      have := cnt_le_mono (fun x => f (B + x)) (fun _ => false) (fun x hx => by have := hf _ hx; omega) k
      have h2 := cnt_false k
      omega
    omega

theorem cnt_par1 : ∀ D, cnt (fun m => (1 + m) % 2 == 1) D = (D + 1) / 2 := by
  intro D; induction D with
  | zero => rfl
  | succ D ih => simp only [cnt, ih]; split <;> simp_all <;> omega

theorem cnt_par0 : ∀ D, cnt (fun m => (1 + m) % 2 == 0) D = D / 2 := by
  intro D; induction D with
  | zero => rfl
  | succ D ih => simp only [cnt, ih]; split <;> simp_all <;> omega

theorem region2_1 (D N : Nat) : cnt (fun m => decide (m + 1 ≤ D) && ((1 + m) % 2 == 1)) N ≤
    (if D == 0 then 0 else (D - 1) / 2 + 1) := by
  have h1 := cnt_bounded (fun m => decide (m + 1 ≤ D) && ((1 + m) % 2 == 1)) D
    (fun m hm => by simp at hm; omega) N
  have h2 := cnt_le_mono (fun m => decide (m + 1 ≤ D) && ((1 + m) % 2 == 1)) (fun m => (1 + m) % 2 == 1)
    (fun m hm => by simp at hm ⊢; omega) D
  rw [cnt_par1] at h2
  split <;> simp_all <;> omega

theorem region2_0 (D N : Nat) : cnt (fun m => decide (m + 1 ≤ D) && ((1 + m) % 2 == 0)) N ≤
    (if D == 0 then 0 else D / 2) := by
  have h1 := cnt_bounded (fun m => decide (m + 1 ≤ D) && ((1 + m) % 2 == 0)) D
    (fun m hm => by simp at hm; omega) N
  have h2 := cnt_le_mono (fun m => decide (m + 1 ≤ D) && ((1 + m) % 2 == 0)) (fun m => (1 + m) % 2 == 0)
    (fun m hm => by simp at hm ⊢; omega) D
  rw [cnt_par0] at h2
  split <;> simp_all <;> omega

end N4C

-- ===== (N4Run) =====
/-!
# The run of a machine halting on the right marker, seen through codes; soundness of `bound1`
-/
namespace N4C
open DLBAParity DP017 Stab

theorem fromL_of_sig (M : Machine 4) (j : Job) (hjob : JobOf M j) (q τ : Nat) (hq : q < 4) (hτ : τ < 16)
    (hs : sigL M (2 * q + τ % 2) = true) : (fromL j q).testBit τ = true := by
  rw [fromL_bit j q τ hτ, (hjob q hq).2, lset]
  apply b2n_shr _ _ _ (Nat.mod_lt _ (by decide))
  rcases Nat.mod_two_eq_zero_or_one τ with h | h <;> simp [h] at hs ⊢ <;> exact hs

theorem fromR_of_sig (M : Machine 4) (j : Job) (hjob : JobOf M j) (q τ : Nat) (hq : q < 4) (hτ : τ < 16)
    (hs : sigR M (2 * q + τ / 8) = true) : (fromR j q).testBit τ = true := by
  rw [fromR_bit j q τ hτ, (hjob q hq).1, rset]
  apply b2n_shr _ _ _ (by omega)
  have : τ / 8 = 0 ∨ τ / 8 = 1 := by omega
  rcases this with h | h <;> simp [h] at hs ⊢ <;> exact hs

theorem step_head' (M : Machine 4) (c d : Config 4) (h : step M c = some d) :
    d.head = c.head + 1 ∨ d.head + 1 = c.head := by
  rcases step_moves M c d h with h1 | h1 <;> omega

/-- Facts on the run of a machine halting at time `T` on the right marker in state `X`. -/
structure RunCtx (M : Machine 4) (T : Nat) : Prop where
  start : cfgOf M (bbStart 4 (by decide)) 0 = bbStart 4 (by decide)
  steps : ∀ i, i < T → DLBAParity.step M (cfgOf M (bbStart 4 (by decide)) i) = some (cfgOf M (bbStart 4 (by decide)) (i + 1))
  stop : DLBAParity.step M (cfgOf M (bbStart 4 (by decide)) T) = none
  valid : ∀ i, i ≤ T → (cfgOf M (bbStart 4 (by decide)) i).tape.length = 4 ∧ (cfgOf M (bbStart 4 (by decide)) i).head ≤ 5
  dist : ∀ i i', i < i' → i' ≤ T → cfgOf M (bbStart 4 (by decide)) i ≠ cfgOf M (bbStart 4 (by decide)) i'
  par : ∀ i, i ≤ T → (cfgOf M (bbStart 4 (by decide)) i).head % 2 = (1 + i) % 2
  right : (cfgOf M (bbStart 4 (by decide)) T).head = 5

theorem runCtx (M : Machine 4) (T : Nat) (hh : HaltsAt M (bbStart 4 (by decide)) T)
    (hR : (cfgOf M (bbStart 4 (by decide)) T).head = 5) : RunCtx M T := by
  obtain ⟨h0, hstep, hstop, hvalid, hnorep⟩ := run_facts M (bbStart 4 (by decide)) 4 ⟨by simp [bbStart], by simp [bbStart]⟩ T hh
  refine ⟨h0, hstep, hstop, hvalid, hnorep, ?_, hR⟩
  intro i
  induction i with
  | zero => intro _; rw [h0]; rfl
  | succ i ih =>
    intro hi
    have := step_head' M _ _ (hstep i (by omega))
    have := ih (by omega)
    omega

theorem code_lt (c : Config 4) (hl : c.tape.length = 4) (hh : c.head ≤ 5) : code c < 384 := by
  have : tapeNat c.tape < 16 := by have := tapeNat_lt c.tape; rw [hl] at this; exact this
  exact idx_lt _ _ _ c.state.isLt (by omega) this

theorem code_inj (c d : Config 4) (hl : c.tape.length = 4) (hh : c.head ≤ 5) (hl' : d.tape.length = 4)
    (hh' : d.head ≤ 5) (he : code c = code d) : c = d := by
  have t1 : tapeNat c.tape < 16 := by have := tapeNat_lt c.tape; rw [hl] at this; exact this
  have t2 : tapeNat d.tape < 16 := by have := tapeNat_lt d.tape; rw [hl'] at this; exact this
  obtain ⟨e1, e2, e3⟩ := idx_inj _ _ _ _ _ _ (by omega) t1 (by omega) t2 he
  have e4 := tapeNat_inj _ _ (by rw [hl, hl']) e3
  rcases c with ⟨cs, ch, ct⟩; rcases d with ⟨ds, dh, dt⟩
  simp only at e1 e2 e4
  subst e2 e4
  rw [Fin.ext e1]

theorem code_side (c : Config 4) (hl : c.tape.length = 4) : code c / 16 % 2 = c.head % 2 := by
  have : tapeNat c.tape < 16 := by have := tapeNat_lt c.tape; rw [hl] at this; exact this
  unfold code idx; omega

theorem marker0 (M : Machine 4) (j : Job) (hjob : JobOf M j) (T : Nat) (R : RunCtx M T) (i : Nat) (hi : i ≤ T)
    (h0 : (cfgOf M (bbStart 4 (by decide)) i).head = 0) :
    (fromL j (cfgOf M (bbStart 4 (by decide)) i).state.val).testBit (tapeNat (cfgOf M (bbStart 4 (by decide)) i).tape) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := by
    rcases i with _ | i
    · rw [R.start] at h0; simp [bbStart] at h0
    · exact ⟨i, rfl⟩
  have hs := R.steps k (by omega)
  have hk := step_head' M _ _ hs
  have hv := R.valid k (by omega)
  have hsig := arrive_L M _ _ 4 0 hv.1 hs (by omega) (by omega) h0
  have hv' := R.valid (k + 1) hi
  have hτ : tapeNat (cfgOf M (bbStart 4 (by decide)) (k + 1)).tape < 16 := by
    have := tapeNat_lt (cfgOf M (bbStart 4 (by decide)) (k + 1)).tape; rw [hv'.1] at this; exact this
  apply fromL_of_sig M j hjob _ _ (cfgOf M (bbStart 4 (by decide)) (k + 1)).state.isLt hτ
  simpa [bit] using hsig

theorem marker5 (M : Machine 4) (j : Job) (hjob : JobOf M j) (T : Nat) (R : RunCtx M T) (i : Nat) (hi : i ≤ T)
    (h5 : (cfgOf M (bbStart 4 (by decide)) i).head = 5) :
    (fromR j (cfgOf M (bbStart 4 (by decide)) i).state.val).testBit (tapeNat (cfgOf M (bbStart 4 (by decide)) i).tape) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := by
    rcases i with _ | i
    · rw [R.start] at h5; simp [bbStart] at h5
    · exact ⟨i, rfl⟩
  have hs := R.steps k (by omega)
  have hk := step_head' M _ _ hs
  have hv := R.valid k (by omega)
  have hsig := arrive_R M _ _ 4 4 hv.1 hs (by omega) (by omega) (by omega) h5
  have hv' := R.valid (k + 1) hi
  have hτ : tapeNat (cfgOf M (bbStart 4 (by decide)) (k + 1)).tape < 16 := by
    have := tapeNat_lt (cfgOf M (bbStart 4 (by decide)) (k + 1)).tape; rw [hv'.1] at this; exact this
  apply fromR_of_sig M j hjob _ _ (cfgOf M (bbStart 4 (by decide)) (k + 1)).state.isLt hτ
  have : bit (tapeNat (cfgOf M (bbStart 4 (by decide)) (k + 1)).tape) (4 - 1) =
      tapeNat (cfgOf M (bbStart 4 (by decide)) (k + 1)).tape / 8 := by
    simp only [bit]; omega
  rw [← this]; exact hsig

theorem rm_final (M : Machine 4) (T : Nat) (R : RunCtx M T) :
    rmOf M (cfgOf M (bbStart 4 (by decide)) T).state = 1 := by
  have hv := R.valid T (Nat.le_refl _)
  unfold rmOf
  rcases hδ : M.δ (cfgOf M (bbStart 4 (by decide)) T).state .rend with _ | ⟨p, s, d⟩
  · rfl
  · cases s <;> cases d <;> try rfl
    exfalso
    have rc : DLBAParity.read (cfgOf M (bbStart 4 (by decide)) T) = .rend := by
      simp [DLBAParity.read, R.right, hv.1]
    have := R.stop
    unfold step at this
    rw [rc, hδ] at this
    simp [R.right, hv.1] at this

end N4C

namespace N4C
open DLBAParity DP017 Stab

theorem bound1_sound (M : Machine 4) (j : Job) (nd : Node) (hA : Agree M j nd) (hjob : JobOf M j)
    (hwf : wf j = true) (hbal : Balanced M) (T : Nat) (R : RunCtx M T)
    (hX : (cfgOf M (bbStart 4 (by decide)) T).state.val = j.X) (b0 b1 : Nat)
    (hb : bound1 j nd = some (b0, b1)) : T / 2 + 1 ≤ b1 ∧ (T + 1) / 2 ≤ b0 := by
  simp only [bound1] at hb
  split at hb
  · simp at hb
  rename_i LIVE hL
  split at hb
  · simp at hb
  rename_i U hU
  split at hb
  · simp at hb
  rename_i st hst
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨hb0, hb1⟩ := hb
  let c : Nat → Nat := fun i => code (cfgOf M (bbStart 4 (by decide)) i)
  obtain ⟨hL1, hL2⟩ := liveLoop_spec j nd (knownM j nd) 400 _ _ hL
  obtain ⟨hU1, hU2⟩ := fwdLoop_spec j nd (knownM j nd) LIVE 400 _ _ hU
  obtain ⟨N, _, hN0, hs0, hs1, _, hF⟩ :=
    levelLoop_spec j nd (openM j nd) (knownM j nd) LIVE (put j.X 5 (fromR j j.X)) U 400 0 0 0 0 [] st (Nat.le_refl _) hst
  simp only [sumTo, Nat.add_zero, Nat.zero_add] at hs0 hs1
  have hXh := rm_final M T R
  have hval := R.valid
  have hlt : ∀ i, i ≤ T → c i < 384 := fun i hi => code_lt _ (hval i hi).1 (hval i hi).2
  have hτT : tapeNat ((cfgOf M (bbStart 4 (by decide))) T).tape < 16 := by
    have := tapeNat_lt ((cfgOf M (bbStart 4 (by decide))) T).tape; rw [(hval T (Nat.le_refl _)).1] at this; exact this
  have hcT : c T = idx j.X 5 + tapeNat ((cfgOf M (bbStart 4 (by decide))) T).tape := by
    simp only [c, code]; rw [hX, R.right]
  have hfinR := marker5 M j hjob T R T (Nat.le_refl _) R.right
  rw [hX] at hfinR
  have hfin : (put j.X 5 (fromR j j.X)).testBit (c T) = true := by rw [hcT, testBit_put]; exact hfinR
  have hc0 : c 0 = idx 0 1 + 0 := by
    simp only [c, code]; rw [R.start]; rfl
  have key : ∀ z, cnt (fun i => c i / 16 % 2 == z) (T + 1) ≤
      sumTo (fun k => cnt (fun x => ((lev j nd (knownM j nd) LIVE U k).testBit x && (openM j nd).testBit x && (fun _ => true) x) &&
        ((x / 16 + k) % 2 == z)) 384) N +
      cnt (fun m => decide (m + 1 ≤ st.dF1) && ((1 + m) % 2 == z)) N := by
    intro z
    apply block_count c T (nx j nd) (openM j nd) (put j.X 5 (fromR j j.X)) LIVE U (entries j nd) (lev j nd (knownM j nd) LIVE U) N st.dF1 z (fun _ => true)
    · exact hlt
    · intro i i' hii' hi' he
      exact R.dist i i' hii' hi' (code_inj _ _ (hval i (by omega)).1 (hval i (by omega)).2 (hval i' hi').1 (hval i' hi').2 he)
    · intro i hi
      have h1 := code_side ((cfgOf M (bbStart 4 (by decide))) (i + 1)) (hval (i + 1) hi).1
      have h2 := code_side ((cfgOf M (bbStart 4 (by decide))) i) (hval i (by omega)).1
      have h3 := R.par i (by omega)
      have h4 := R.par (i + 1) hi
      simp only [c]; omega
    · intro i hi
      rcases compat M j nd hA hjob hwf hbal ((cfgOf M (bbStart 4 (by decide))) T).state hX hXh ((cfgOf M (bbStart 4 (by decide))) i) ((cfgOf M (bbStart 4 (by decide))) (i + 1)) (hval i (by omega)).1
        (hval i (by omega)).2 (marker0 M j hjob T R i (by omega)) (marker5 M j hjob T R i (by omega)) (R.steps i hi)
        with h | ⟨_, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
    · intro _ _ _; rfl
    · exact hfin
    · have := code_side ((cfgOf M (bbStart 4 (by decide))) T) (hval T (Nat.le_refl _)).1; simp only [c]; rw [this, R.right]
    · rw [hc0]; exact entries_start j nd
    · intro x _ hx; exact hL1 x (by simp [Nat.testBit_or, hx])
    · intro x _ hx; exact hL1 x (by simp [Nat.testBit_or, hx])
    · intro x y hx hn hy
      exact hL2 x (by simp [Nat.testBit_and, bwd_sound j nd LIVE x y hx hn hy, known_sound j nd x y hx hn])
    · intro x _ hE hLx; exact hU1 x (by simp [Nat.testBit_and, hE, hLx])
    · intro x y hx hUx hn hy
      exact hU2 y (by simp [Nat.testBit_and, hy,
        fwd_sound j nd (U &&& (knownM j nd)) x y hx (by simp [Nat.testBit_and, hUx, known_sound j nd x y hx hn]) hn])
    · rfl
    · intro k x y hx hk hn hy
      show (fwd j nd (lev j nd (knownM j nd) LIVE U k &&& (knownM j nd)) &&& LIVE).testBit y = true
      simp [Nat.testBit_and, hy,
        fwd_sound j nd (lev j nd (knownM j nd) LIVE U k &&& knownM j nd) x y hx (by simp [Nat.testBit_and, hk, known_sound j nd x y hx hn]) hn]
    · exact hN0
    · intro m x hm _ h1 h2
      apply hF m (Nat.zero_le _) hm
      intro h0
      have : (lev j nd (knownM j nd) LIVE U m &&& (put j.X 5 (fromR j j.X))).testBit x = true := by simp [Nat.testBit_and, h1, h2]
      rw [h0] at this; simp at this
  have hside : ∀ i, i ≤ T → c i / 16 % 2 = (1 + i) % 2 := by
    intro i hi; simp only [c]; rw [code_side _ (hval i hi).1]; exact R.par i hi
  have hL1c : cnt (fun i => c i / 16 % 2 == 1) (T + 1) = T / 2 + 1 := by
    rw [cnt_ext _ (fun m => (1 + m) % 2 == 1) _ (fun i hi => by rw [hside i (by omega)]), cnt_par1]; omega
  have hL0c : cnt (fun i => c i / 16 % 2 == 0) (T + 1) = (T + 1) / 2 := by
    rw [cnt_ext _ (fun m => (1 + m) % 2 == 0) _ (fun i hi => by rw [hside i (by omega)]), cnt_par0]
  have k1 := key 1
  have k0 := key 0
  rw [hL1c] at k1; rw [hL0c] at k0
  have e1 : sumTo (fun k => cnt (fun x => ((lev j nd (knownM j nd) LIVE U k).testBit x && (openM j nd).testBit x && (fun _ => true) x) &&
        ((x / 16 + k) % 2 == 1)) 384) N = sumTo (A1 j nd (openM j nd) (knownM j nd) LIVE U) N :=
    sumTo_ext _ _ _ (fun k _ => (A1_eq j nd (openM j nd) (knownM j nd) LIVE U k).symm)
  have e0 : sumTo (fun k => cnt (fun x => ((lev j nd (knownM j nd) LIVE U k).testBit x && (openM j nd).testBit x && (fun _ => true) x) &&
        ((x / 16 + k) % 2 == 0)) 384) N = sumTo (A0 j nd (openM j nd) (knownM j nd) LIVE U) N :=
    sumTo_ext _ _ _ (fun k _ => (A0_eq j nd (openM j nd) (knownM j nd) LIVE U k).symm)
  rw [e1] at k1; rw [e0] at k0
  have r1 := region2_1 st.dF1 N
  have r0 := region2_0 st.dF1 N
  constructor
  · rw [← hb1]; omega
  · rw [← hb0]; omega

end N4C

namespace N4C
open DLBAParity DP017 Stab

theorem marker5_sig (M : Machine 4) (T : Nat) (R : RunCtx M T) :
    sigR M (2 * (cfgOf M (bbStart 4 (by decide)) T).state.val +
      bit (tapeNat (cfgOf M (bbStart 4 (by decide)) T).tape) 3) = true := by
  obtain ⟨k, hk⟩ : ∃ k, T = k + 1 := by
    rcases T with _ | T
    · have := R.right; rw [R.start] at this; simp [bbStart] at this
    · exact ⟨T, rfl⟩
  subst hk
  have hs := R.steps k (by omega)
  have hkh := step_head' M _ _ hs
  have hv := R.valid k (by omega)
  exact arrive_R M _ _ 4 4 hv.1 hs (by have := R.right; omega) (by omega) (by omega) R.right

end N4C

-- ===== (N4CheckSound) =====
/-!
# Soundness of `checkJob1`: an accepted certificate bounds every right-marker halt of the job by 266
-/
namespace N4C
open DLBAParity DP017 Stab

theorem T_lt (M : Machine 4) (T : Nat) (R : RunCtx M T) : T < 384 := by
  have h := cnt_pigeon (fun _ => true) (fun i => code (cfgOf M (bbStart 4 (by decide)) i)) (T + 1) 384
    (fun i hi _ => code_lt _ (R.valid i (by omega)).1 (R.valid i (by omega)).2)
    (fun i i' hi hi' _ _ he => by
      rcases Nat.lt_trichotomy i i' with h | h | h
      · exact absurd (code_inj _ _ (R.valid i (by omega)).1 (R.valid i (by omega)).2 (R.valid i' (by omega)).1
          (R.valid i' (by omega)).2 he) (R.dist i i' h (by omega))
      · exact h
      · exact absurd (code_inj _ _ (R.valid i' (by omega)).1 (R.valid i' (by omega)).2 (R.valid i (by omega)).1
          (R.valid i (by omega)).2 he.symm) (R.dist i' i h (by omega)))
  have : cnt (fun _ => true) (T + 1) = T + 1 := by
    have := cnt_const true (T + 1); simpa [b2n] using this
  omega

theorem T_even (M : Machine 4) (T : Nat) (R : RunCtx M T) : T % 2 = 0 := by
  have := R.par T (Nat.le_refl _); rw [R.right] at this; omega

theorem isFin_code (j : Job) (c : Config 4) (hl : c.tape.length = 4) (hh : c.head ≤ 5) :
    isFin j (code c) = (c.state.val == j.X && c.head == 5 && (fromR j j.X).testBit (tapeNat c.tape)) := by
  have hτ : tapeNat c.tape < 16 := by have := tapeNat_lt c.tape; rw [hl] at this; exact this
  unfold isFin code
  rw [idx_div96 _ _ _ (by omega) hτ, idx_head _ _ _ (by omega) hτ, idx_tape _ _ _ hτ]

/-! ## Children of a branching node -/

theorem foldl_none (g : Nat → List Nat → Option (List Nat)) : ∀ xs : List Nat,
    xs.foldl (fun acc x => match acc with | none => none | some toks => g x toks) none = none := by
  intro xs; induction xs with
  | nil => rfl
  | cons x xs ih => simpa using ih

theorem foldl_some (g : Nat → List Nat → Option (List Nat)) : ∀ (xs : List Nat) r r',
    xs.foldl (fun acc x => match acc with | none => none | some toks => g x toks) (some r) = some r' →
    ∀ x ∈ xs, ∃ toks r'', g x toks = some r'' := by
  intro xs
  induction xs with
  | nil => intro r r' _ x hx; simp at hx
  | cons y xs ih =>
    intro r r' h x hx
    simp only [List.foldl_cons] at h
    rcases hg : g y r with _ | r1
    · rw [hg, foldl_none] at h; simp at h
    · rw [hg] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨r, r1, hg⟩
      · exact ih r1 r' h x hx

theorem resR_lt (M : Machine 4) (e k : Nat) (h : resR M e = some k) : k < 8 := by
  unfold resR at h
  split at h
  · rcases hδ : M.δ _ _ with _ | ⟨q', s, d⟩ <;> rw [hδ] at h
    · simp [rawR] at h
    · cases s <;> cases d <;> simp [rawR] at h
      rename_i w; have := q'.isLt; have := w.isLt; omega
  · simp at h

theorem resL_lt (M : Machine 4) (e k : Nat) (h : resL M e = some k) : k < 8 := by
  unfold resL at h
  split at h
  · rcases hδ : M.δ _ _ with _ | ⟨q', s, d⟩ <;> rw [hδ] at h
    · simp [rawL] at h
    · cases s <;> cases d <;> simp [rawL] at h
      rename_i w; have := q'.isLt; have := w.isLt; omega
  · simp at h

theorem lmOf_mem (M : Machine 4) (q : Fin 4) : lmOf M q ∈ [1, 2, 3, 4, 5] := by
  unfold lmOf
  split
  · rename_i p _; have := p.isLt
    have : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  · simp

theorem rmOf_mem (M : Machine 4) (q : Fin 4) : rmOf M q ∈ [1, 2, 3, 4, 5] := by
  unfold rmOf
  split
  · rename_i p _; have := p.isLt
    have : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  · simp

theorem getD_set (l : List Nat) (i k x : Nat) :
    (l.set i x).getD k 0 = if i = k ∧ i < l.length then x else l.getD k 0 := by
  by_cases h1 : i = k
  · subst h1
    by_cases h2 : i < l.length
    · simp [List.getD, h2]
    · rw [List.set_eq_of_length_le (by omega)]; simp [h2]
  · simp [List.getD, h1, List.getElem?_set_ne h1]

section ctx
variable (M : Machine 4) (j : Job) (hjob : JobOf M j) (hwf : wf j = true) (hbal : Balanced M) (T : Nat)
  (R : RunCtx M T) (hX : (cfgOf M (bbStart 4 (by decide)) T).state.val = j.X)
include hjob hwf hbal R hX

theorem runLoop_sound (nd : Node) (hA : Agree M j nd) : ∀ f i, i ≤ T → i + f = 400 →
    runLoop j nd f (code (cfgOf M (bbStart 4 (by decide)) i)) i ≠ 0 ∧
    ∀ t, runLoop j nd f (code (cfgOf M (bbStart 4 (by decide)) i)) i = t + 2 → t = T := by
  have hT := T_lt M T R
  intro f
  induction f with
  | zero => intro i hi hf; omega
  | succ f ih =>
    intro i hi hf
    have hv := R.valid i hi
    simp only [runLoop]
    rw [isFin_code j _ hv.1 hv.2]
    by_cases hfin : ((cfgOf M (bbStart 4 (by decide)) i).state.val == j.X &&
        (cfgOf M (bbStart 4 (by decide)) i).head == 5 &&
        (fromR j j.X).testBit (tapeNat (cfgOf M (bbStart 4 (by decide)) i).tape)) = true
    · rw [if_pos hfin]
      simp only [Bool.and_eq_true, beq_iff_eq] at hfin
      obtain ⟨⟨hq, h5⟩, _⟩ := hfin
      have hiT : i = T := by
        apply Classical.byContradiction; intro hne
        have hs := R.steps i (by omega)
        obtain ⟨p, hδ, _⟩ := step_rend M _ _ hv.1 h5 hs
        have hst : (cfgOf M (bbStart 4 (by decide)) i).state = (cfgOf M (bbStart 4 (by decide)) T).state :=
          Fin.ext (by rw [hq, hX])
        have h1 := rm_final M T R
        rw [← hst] at h1
        simp [rmOf, hδ] at h1
      subst hiT
      exact ⟨by omega, fun t ht => by omega⟩
    · rw [if_neg hfin]
      have hiT : i < T := by
        apply Classical.byContradiction; intro hne
        have hiT : i = T := by omega
        subst hiT
        apply hfin
        have := marker5 M j hjob i R i (Nat.le_refl _) R.right
        rw [hX] at this
        simp [hX, R.right, this]
      rcases compat M j nd hA hjob hwf hbal (cfgOf M (bbStart 4 (by decide)) T).state hX (rm_final M T R)
          _ _ hv.1 hv.2 (marker0 M j hjob T R i hi) (marker5 M j hjob T R i hi) (R.steps i hiT)
        with h | ⟨h0, hO, _⟩
      · rw [h]
        exact ih (i + 1) (by omega) (by omega)
      · rw [h0]
        simp only [hO, ite_true]
        exact ⟨by decide, fun t ht => by omega⟩

theorem knownRun_sound (nd : Node) (hA : Agree M j nd) :
    knownRun j nd ≠ 0 ∧ ∀ t, knownRun j nd = t + 2 → t = T := by
  have h := runLoop_sound M j hjob hwf hbal T R hX nd hA 400 0 (Nat.zero_le _) rfl
  have hc : code (cfgOf M (bbStart 4 (by decide)) 0) = idx 0 1 := by
    unfold code; rw [R.start]; rfl
  rw [hc] at h
  exact h

theorem entSig_exists (e : Nat) (he : e < 8) : ∃ s, entSig M e = some s ∧ s ∈ j.sigs := by
  have hb := bal_entries M hbal e (by omega)
  unfold entSig
  rcases hr : resR M e with _ | k
  · rcases hl : resL M e with _ | k
    · rw [hr, hl] at hb; simp at hb
    · have hk := resL_lt M e k hl
      have hs : sigL M (2 * (⟨k / 2, by omega⟩ : Fin 4).val + (⟨k % 2, by omega⟩ : Fin 2).val) = true := by
        simp only [sigL, decide_eq_true_eq]; exact ⟨e, by omega, by rw [hl]; congr 1; omega⟩
      exact ⟨_, rfl, sig_mem_L M j hjob hwf _ _ hs⟩
  · have hk := resR_lt M e k hr
    have hs : sigR M (2 * (⟨k / 2, by omega⟩ : Fin 4).val + (⟨k % 2, by omega⟩ : Fin 2).val) = true := by
      simp only [sigR, decide_eq_true_eq]; exact ⟨e, by omega, by rw [hr]; congr 1; omega⟩
    exact ⟨_, rfl, sig_mem_R M j hjob hwf _ _ hs⟩

/-- a child of a branching node that agrees with `M` -/
theorem child_agree (nd : Node) (hA : Agree M j nd) (v : Nat) (hv : v < 16) (h0 : getVar nd v = 0) :
    ∃ x ∈ childVals j nd v, Agree M j (setVar nd v x) := by
  by_cases h8 : v < 8
  · have h0' : nd.ent.getD v 0 = 0 := by simpa [getVar, h8] using h0
    obtain ⟨s, hs, hmem⟩ := entSig_exists M j hjob hwf hbal T R hX v h8
    have hu := unused_of M j nd hA hbal v s h8 h0' hs
    refine ⟨s + 1, ?_, ?_⟩
    · simp only [childVals, h8, ite_true, List.mem_map, List.mem_filter]
      exact ⟨s, ⟨hmem, by simp [hu]⟩, rfl⟩
    · simp only [setVar, h8, ite_true]
      refine ⟨by simp [hA.len], ?_, hA.lm, hA.rm⟩
      intro e he hne
      rw [getD_set] at hne ⊢
      by_cases hve : v = e
      · subst hve; simp [hA.len, h8, hs]
      · simp only [hve, false_and, ite_false] at hne ⊢; exact hA.ent e he hne
  · by_cases h12 : v < 12
    · let q : Fin 4 := ⟨v - 8, by omega⟩
      let x := if j.L.getD q.val 0 = 0 then 1 else lmOf M q
      refine ⟨x, ?_, ?_⟩
      · simp only [childVals, h8, ite_false, x]
        split
        · simp
        · exact lmOf_mem M q
      · simp only [setVar, h8, h12, ite_true, ite_false]
        refine ⟨hA.len, hA.ent, ?_, hA.rm⟩
        intro q' hn hL
        rw [getD_set] at hn ⊢
        by_cases hq : v - 8 = q'.val ∧ v - 8 < nd.lm.length
        · simp only [hq, and_self, ite_true] at hn ⊢
          have : q' = q := Fin.ext (by simp [q]; omega)
          subst this
          have hlen : q.val < nd.lm.length := hq.2
          simp only [List.getD] at hL
          simp [x, hL, hlen, List.getD]
        · simp only [hq, ite_false] at hn ⊢; exact hA.lm q' hn hL
    · let q : Fin 4 := ⟨v - 12, by omega⟩
      let x := if q.val = j.X ∨ j.R.getD q.val 0 = 0 then 1 else rmOf M q
      refine ⟨x, ?_, ?_⟩
      · simp only [childVals, h8, ite_false, x]
        split
        · simp
        · exact rmOf_mem M q
      · simp only [setVar, h8, h12, ite_false]
        refine ⟨hA.len, hA.ent, hA.lm, ?_⟩
        intro q' hqX hn hR
        rw [getD_set] at hn ⊢
        by_cases hq : v - 12 = q'.val ∧ v - 12 < nd.rm.length
        · simp only [hq, and_self, ite_true] at hn ⊢
          have : q' = q := Fin.ext (by simp [q]; omega)
          subst this
          have hlen : q.val < nd.rm.length := hq.2
          simp only [List.getD] at hR
          simp [x, hqX, hR, hlen, List.getD]
        · simp only [hq, ite_false] at hn ⊢; exact hA.rm q' hqX hn hR

theorem check1_sound : ∀ f nd toks rest, check1 j f nd toks = some rest → Agree M j nd → T ≤ 266 := by
  have hev := T_even M T R
  intro f
  induction f with
  | zero => intro nd toks rest h; simp [check1] at h
  | succ f ih =>
    intro nd toks rest h hA
    rcases toks with _ | ⟨a, toks⟩
    · simp [check1] at h
    match a, toks, h with
    | 0, toks, h =>
      simp only [check1] at h
      split at h
      · rename_i b0 b1 hb
        have := bound1_sound M j nd hA hjob hwf hbal T R hX b0 b1 hb
        split at h
        · rename_i hc
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
          omega
        · simp at h
      · simp at h
    | 1, toks, h =>
      simp only [check1] at h
      split at h
      · rename_i hk
        exact absurd (by simpa using hk) (knownRun_sound M j hjob hwf hbal T R hX nd hA).1
      · simp at h
    | 2, [], h => simp [check1] at h
    | 2, t :: toks, h =>
      simp only [check1] at h
      split at h
      · rename_i hk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
        have := (knownRun_sound M j hjob hwf hbal T R hX nd hA).2 t hk.1
        omega
      · simp at h
    | 3, [], h => simp [check1] at h
    | 3, v :: toks, h =>
      simp only [check1] at h
      split at h
      · simp at h
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
        obtain ⟨x, hx, hA'⟩ := child_agree M j hjob hwf hbal T R hX nd hA v (by omega) hc.2
        obtain ⟨toks', r'', hg⟩ := foldl_some _ _ _ _ h x hx
        exact ih _ _ _ hg hA'
    | n + 4, toks, h => simp [check1] at h

theorem root_agree : Agree M j (rootNode j) := by
  refine ⟨rfl, fun e he hne => by
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> subst h <;> simp [rootNode] at hne, ?_, ?_⟩
  · intro q hn hL
    exfalso; apply hn
    match q with
    | ⟨0, _⟩ => simp [rootNode, List.getD] at hL ⊢; omega
    | ⟨1, _⟩ => simp [rootNode, List.getD] at hL ⊢; omega
    | ⟨2, _⟩ => simp [rootNode, List.getD] at hL ⊢; omega
    | ⟨3, _⟩ => simp [rootNode, List.getD] at hL ⊢; omega
  · intro q hqX hn hR
    exfalso; apply hn
    match q with
    | ⟨0, _⟩ => simp [rootNode, List.getD] at hR hqX ⊢; omega
    | ⟨1, _⟩ => simp [rootNode, List.getD] at hR hqX ⊢; omega
    | ⟨2, _⟩ => simp [rootNode, List.getD] at hR hqX ⊢; omega
    | ⟨3, _⟩ => simp [rootNode, List.getD] at hR hqX ⊢; omega

end ctx

/-- **Soundness of the checker.** -/
theorem checkJob1_sound (M : Machine 4) (j : Job) (cert : List Nat) (hc : checkJob1 j cert = true)
    (hjob : JobOf M j) (hbal : Balanced M) (T : Nat) (hh : HaltsAt M (bbStart 4 (by decide)) T)
    (hR : (cfgOf M (bbStart 4 (by decide)) T).head = 5)
    (hX : (cfgOf M (bbStart 4 (by decide)) T).state.val = j.X) : T ≤ 266 := by
  simp only [checkJob1, Bool.and_eq_true] at hc
  obtain ⟨hwf, hc⟩ := hc
  have R := runCtx M T hh hR
  split at hc
  · rename_i rest h
    exact check1_sound M j hjob hwf hbal T R hX 100000 _ _ _ h (root_agree M j hjob hwf hbal T R hX)
  · simp at hc

end N4C

-- ===== (N4Cover) =====
/-!
# N4Cover — every relevant 4-state machine is covered by a job of `allJobs`

Renaming the states 1, 2, 3 (state 0, the start state, stays) sorts the per-state codes
`4 * rset + lset` and moves the halting state to the first state of its code class; the
renamed machine halts at the same times, with the same head, in the renamed state.
-/
namespace N4C
open DLBAParity DP017 Stab

/-! ## Renaming the states of a machine -/

/-- `M` with its states renamed: state `q` of the new machine is state `π q` of `M`
(`ρ` is the inverse of `π`). -/
def ren (π ρ : Fin 4 → Fin 4) (M : Machine 4) : Machine 4 where
  δ q c := (M.δ (π q) c).map (fun e => (ρ e.1, e.2.1, e.2.2))

/-- a configuration of `M` seen as one of `ren π ρ M` -/
def rc (ρ : Fin 4 → Fin 4) (c : Config 4) : Config 4 := ⟨ρ c.state, c.head, c.tape⟩

theorem step_ren (π ρ : Fin 4 → Fin 4) (hπρ : ∀ x, π (ρ x) = x) (M : Machine 4) (c : Config 4) :
    step (ren π ρ M) (rc ρ c) = (step M c).map (rc ρ) := by
  have e1 : (ren π ρ M).δ (rc ρ c).state (read (rc ρ c)) =
      (M.δ c.state (read c)).map (fun e => (ρ e.1, e.2.1, e.2.2)) := by
    show (M.δ (π (ρ c.state)) (read c)).map _ = _
    rw [hπρ]
  have e2 : read (rc ρ c) = read c := rfl
  unfold step
  rw [e1, e2]
  have e4 : (rc ρ c).head = c.head := rfl
  have e5 : (rc ρ c).tape = c.tape := rfl
  rw [e4, e5]
  rcases hδ : M.δ c.state (read c) with _ | ⟨q', s, d⟩
  · simp
  · simp only [Option.map_some]
    split
    all_goals first | rfl | (split <;> simp [rc])

theorem run_ren (π ρ : Fin 4 → Fin 4) (hπρ : ∀ x, π (ρ x) = x) (M : Machine 4) :
    ∀ (t : Nat) (c : Config 4), run (ren π ρ M) t (rc ρ c) = (run M t c).map (rc ρ) := by
  intro t
  induction t with
  | zero => intro c; rfl
  | succ t ih =>
    intro c
    change (step (ren π ρ M) (rc ρ c)).bind (run (ren π ρ M) t) = ((step M c).bind (run M t)).map (rc ρ)
    rw [step_ren π ρ hπρ]
    cases step M c with
    | none => rfl
    | some d => simp only [Option.map_some, Option.bind_some]; exact ih d

/-! ## Signatures of a renamed machine -/

theorem sigR_iff {n : Nat} (M : Machine n) (q : Fin n) (w : Fin 2) :
    sigR M (2 * q.val + w.val) = true ↔ ∃ s b, M.δ s (.work b) = some (q, .work w, .R) := by
  constructor
  · intro h
    simp only [sigR, decide_eq_true_eq] at h
    obtain ⟨e, he, hr⟩ := h
    unfold resR at hr
    split at hr
    · rename_i h1
      refine ⟨⟨e / 2, h1⟩, ⟨e % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
      revert hr
      generalize M.δ _ _ = o
      intro hr
      rcases o with _ | ⟨q', c, d⟩
      · simp [rawR] at hr
      · cases c <;> cases d <;> simp [rawR] at hr
        rename_i w'
        have := w.isLt; have := w'.isLt
        have h1 : q'.val = q.val := by omega
        have h2 : w'.val = w.val := by omega
        rw [Fin.ext h1, Fin.ext h2]
    · simp at hr
  · rintro ⟨s, b, h⟩
    exact sigR_of M s b q w h

theorem sigL_iff {n : Nat} (M : Machine n) (q : Fin n) (w : Fin 2) :
    sigL M (2 * q.val + w.val) = true ↔ ∃ s b, M.δ s (.work b) = some (q, .work w, .L) := by
  constructor
  · intro h
    simp only [sigL, decide_eq_true_eq] at h
    obtain ⟨e, he, hr⟩ := h
    unfold resL at hr
    split at hr
    · rename_i h1
      refine ⟨⟨e / 2, h1⟩, ⟨e % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
      revert hr
      generalize M.δ _ _ = o
      intro hr
      rcases o with _ | ⟨q', c, d⟩
      · simp [rawL] at hr
      · cases c <;> cases d <;> simp [rawL] at hr
        rename_i w'
        have := w.isLt; have := w'.isLt
        have h1 : q'.val = q.val := by omega
        have h2 : w'.val = w.val := by omega
        rw [Fin.ext h1, Fin.ext h2]
    · simp at hr
  · rintro ⟨s, b, h⟩
    exact sigL_of M s b q w h

theorem ren_entry (π ρ : Fin 4 → Fin 4) (hπρ : ∀ x, π (ρ x) = x) (hρπ : ∀ x, ρ (π x) = x)
    (M : Machine 4) (s q : Fin 4) (c : Cell) (d : Dir) (b : Fin 2) :
    (ren π ρ M).δ s (.work b) = some (q, c, d) ↔ M.δ (π s) (.work b) = some (π q, c, d) := by
  show (M.δ (π s) (.work b)).map _ = _ ↔ _
  rcases M.δ (π s) (.work b) with _ | ⟨q', c', d'⟩
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨?_, h2, h3⟩; rw [← h1, hπρ]
    · rintro ⟨h1, h2, h3⟩; refine ⟨?_, h2, h3⟩; rw [h1, hρπ]

theorem sigR_ren (π ρ : Fin 4 → Fin 4) (hπρ : ∀ x, π (ρ x) = x) (hρπ : ∀ x, ρ (π x) = x)
    (M : Machine 4) (q : Fin 4) (w : Fin 2) :
    sigR (ren π ρ M) (2 * q.val + w.val) = sigR M (2 * (π q).val + w.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [sigR_iff, sigR_iff]
  constructor
  · rintro ⟨s, b, h⟩; exact ⟨π s, b, (ren_entry π ρ hπρ hρπ M s q _ _ b).mp h⟩
  · rintro ⟨s, b, h⟩
    refine ⟨ρ s, b, (ren_entry π ρ hπρ hρπ M (ρ s) q _ _ b).mpr ?_⟩
    rw [hπρ]; exact h

theorem sigL_ren (π ρ : Fin 4 → Fin 4) (hπρ : ∀ x, π (ρ x) = x) (hρπ : ∀ x, ρ (π x) = x)
    (M : Machine 4) (q : Fin 4) (w : Fin 2) :
    sigL (ren π ρ M) (2 * q.val + w.val) = sigL M (2 * (π q).val + w.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [sigL_iff, sigL_iff]
  constructor
  · rintro ⟨s, b, h⟩; exact ⟨π s, b, (ren_entry π ρ hπρ hρπ M s q _ _ b).mp h⟩
  · rintro ⟨s, b, h⟩
    refine ⟨ρ s, b, (ren_entry π ρ hπρ hρπ M (ρ s) q _ _ b).mpr ?_⟩
    rw [hπρ]; exact h

theorem rset_ren (π ρ : Fin 4 → Fin 4) (hπρ : ∀ x, π (ρ x) = x) (hρπ : ∀ x, ρ (π x) = x)
    (M : Machine 4) (q : Fin 4) : rset (ren π ρ M) q.val = rset M (π q).val := by
  have h0 := sigR_ren π ρ hπρ hρπ M q 0
  have h1 := sigR_ren π ρ hπρ hρπ M q 1
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at h0 h1
  simp only [rset, h0, h1]

theorem lset_ren (π ρ : Fin 4 → Fin 4) (hπρ : ∀ x, π (ρ x) = x) (hρπ : ∀ x, ρ (π x) = x)
    (M : Machine 4) (q : Fin 4) : lset (ren π ρ M) q.val = lset M (π q).val := by
  have h0 := sigL_ren π ρ hπρ hρπ M q 0
  have h1 := sigL_ren π ρ hπρ hρπ M q 1
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at h0 h1
  simp only [lset, h0, h1]

theorem prR_ren (π ρ : Fin 4 → Fin 4) (hπρ : ∀ x, π (ρ x) = x) (hρπ : ∀ x, ρ (π x) = x)
    (M : Machine 4) (q : Fin 4) : pr (sigR (ren π ρ M)) q.val = pr (sigR M) (π q).val := by
  have h0 := sigR_ren π ρ hπρ hρπ M q 0
  have h1 := sigR_ren π ρ hπρ hρπ M q 1
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at h0 h1
  simp only [pr, h0, h1]

theorem prL_ren (π ρ : Fin 4 → Fin 4) (hπρ : ∀ x, π (ρ x) = x) (hρπ : ∀ x, ρ (π x) = x)
    (M : Machine 4) (q : Fin 4) : pr (sigL (ren π ρ M)) q.val = pr (sigL M) (π q).val := by
  have h0 := sigL_ren π ρ hπρ hρπ M q 0
  have h1 := sigL_ren π ρ hπρ hρπ M q 1
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at h0 h1
  simp only [pr, h0, h1]

/-! ## The six renamings of the states 1, 2, 3 -/

def pn (p x : Nat) : Nat :=
  if x = 0 then 0 else ([[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]].getD p []).getD (x - 1) 0

/-- index of the inverse permutation -/
def pinv (p : Fin 6) : Fin 6 := ⟨[0, 1, 2, 4, 3, 5].getD p.val 0 % 6, Nat.mod_lt _ (by decide)⟩

def pf (p : Fin 6) (x : Fin 4) : Fin 4 := ⟨pn p.val x.val % 4, Nat.mod_lt _ (by decide)⟩

theorem pf_inv : ∀ p x, pf p (pf (pinv p) x) = x := by decide
theorem pf_inv' : ∀ p x, pf (pinv p) (pf p x) = x := by decide
theorem pf_zero : ∀ p, pf p 0 = 0 := by decide

theorem pf_sum (p : Fin 6) (f : Nat → Nat) :
    f (pf p 0).val + f (pf p 1).val + f (pf p 2).val + f (pf p 3).val = f 0 + f 1 + f 2 + f 3 := by
  match p with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => show f 0 + f 1 + f 3 + f 2 = _; omega
  | ⟨2, _⟩ => show f 0 + f 2 + f 1 + f 3 = _; omega
  | ⟨3, _⟩ => show f 0 + f 2 + f 3 + f 1 = _; omega
  | ⟨4, _⟩ => show f 0 + f 3 + f 1 + f 2 = _; omega
  | ⟨5, _⟩ => show f 0 + f 3 + f 2 + f 1 = _; omega

theorem pf_sort (κ : Nat → Nat) : ∃ p : Fin 6,
    κ (pf p 1).val ≤ κ (pf p 2).val ∧ κ (pf p 2).val ≤ κ (pf p 3).val := by
  have h0 : κ (pf 0 1).val = κ 1 ∧ κ (pf 0 2).val = κ 2 ∧ κ (pf 0 3).val = κ 3 := ⟨rfl, rfl, rfl⟩
  have h1 : κ (pf 1 1).val = κ 1 ∧ κ (pf 1 2).val = κ 3 ∧ κ (pf 1 3).val = κ 2 := ⟨rfl, rfl, rfl⟩
  have h2 : κ (pf 2 1).val = κ 2 ∧ κ (pf 2 2).val = κ 1 ∧ κ (pf 2 3).val = κ 3 := ⟨rfl, rfl, rfl⟩
  have h3 : κ (pf 3 1).val = κ 2 ∧ κ (pf 3 2).val = κ 3 ∧ κ (pf 3 3).val = κ 1 := ⟨rfl, rfl, rfl⟩
  have h4 : κ (pf 4 1).val = κ 3 ∧ κ (pf 4 2).val = κ 1 ∧ κ (pf 4 3).val = κ 2 := ⟨rfl, rfl, rfl⟩
  have h5 : κ (pf 5 1).val = κ 3 ∧ κ (pf 5 2).val = κ 2 ∧ κ (pf 5 3).val = κ 1 := ⟨rfl, rfl, rfl⟩
  by_cases a : κ 1 ≤ κ 2 <;> by_cases b : κ 2 ≤ κ 3 <;> by_cases c : κ 1 ≤ κ 3
  all_goals first
    | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩
    | exact ⟨3, by omega⟩ | exact ⟨4, by omega⟩ | exact ⟨5, by omega⟩

/-! ## Finite facts on the codes -/

def imp (k : Nat) : Bool := !((k / 4 == 3 && k % 4 == 0) || (k / 4 == 0 && k % 4 == 3))

theorem codeAt_mk (a b d e : Nat) (ha : a < 16) (hb : b < 16) (hd : d < 16) (he : e < 16) :
    codeAt (a + 16 * b + 256 * d + 4096 * e) 0 = a ∧ codeAt (a + 16 * b + 256 * d + 4096 * e) 1 = b ∧
    codeAt (a + 16 * b + 256 * d + 4096 * e) 2 = d ∧ codeAt (a + 16 * b + 256 * d + 4096 * e) 3 = e := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · show _ / _ % 16 = _
    simp only [Nat.reducePow]
    omega

theorem keyOk_of (a b d e : Nat) (ha : a < 16) (hb : b < 16) (hd : d < 16) (he : e < 16)
    (h12 : b ≤ d) (h23 : d ≤ e)
    (hR : pc2 (a / 4) + pc2 (b / 4) + pc2 (d / 4) + pc2 (e / 4) = 4)
    (hL : pc2 (a % 4) + pc2 (b % 4) + pc2 (d % 4) + pc2 (e % 4) = 4)
    (hI : imp a = true ∨ imp b = true ∨ imp d = true ∨ imp e = true)
    (hW : (2 - pc2 (a / 4)) * (2 - pc2 (a % 4)) + (2 - pc2 (b / 4)) * (2 - pc2 (b % 4)) +
          (2 - pc2 (d / 4)) * (2 - pc2 (d % 4)) + (2 - pc2 (e / 4)) * (2 - pc2 (e % 4)) ≤ 4) :
    keyOk (a + 16 * b + 256 * d + 4096 * e) = true := by
  obtain ⟨c0, c1, c2, c3⟩ := codeAt_mk a b d e ha hb hd he
  simp only [keyOk, c0, c1, c2, c3]
  simp only [imp] at hI
  simp only [List.map, List.sum_cons, List.sum_nil, List.any_cons, List.any_nil, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Bool.or_false]
  refine ⟨⟨⟨⟨⟨h12, h23⟩, by omega⟩, by omega⟩, ?_⟩, decide_eq_true (by omega)⟩
  rcases hI with h | h | h | h <;> simp [h]

theorem xOk_of (c x : Nat) (h1 : codeAt c x / 4 ≠ 0)
    (h2 : ∀ y, 1 ≤ y → y < x → codeAt c y ≠ codeAt c x) : xOk c x = true := by
  unfold xOk
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨h1, ?_⟩
  cases h : (decide (1 ≤ x) && (List.range x).any fun y => decide (1 ≤ y) && decide (codeAt c y = codeAt c x))
  · rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
    obtain ⟨_, y, hy, hy1, hy2⟩ := h
    exact absurd hy2 (h2 y hy1 hy)

/-- a non-pure state has a non-pure code -/
theorem imp_of : ∀ r, r < 4 → ∀ l, l < 4 →
    ¬ ((pc2 r = 2 ∧ pc2 l = 0) ∨ (pc2 r = 0 ∧ pc2 l = 2)) → imp (4 * r + l) = true := by decide

theorem pc2_b2n (x y : Bool) : pc2 (b2n x + 2 * b2n y) = b2n x + b2n y := by
  cases x <;> cases y <;> rfl

theorem b2n_lt4 (x y : Bool) : b2n x + 2 * b2n y < 4 := by
  cases x <;> cases y <;> decide

theorem rset_lt (M : Machine 4) (q : Nat) : rset M q < 4 := b2n_lt4 _ _
theorem lset_lt (M : Machine 4) (q : Nat) : lset M q < 4 := b2n_lt4 _ _
theorem pc2_rset (M : Machine 4) (q : Nat) : pc2 (rset M q) = pr (sigR M) q := pc2_b2n _ _
theorem pc2_lset (M : Machine 4) (q : Nat) : pc2 (lset M q) = pr (sigL M) q := pc2_b2n _ _

theorem sumTo4 (f : Nat → Nat) : sumTo f 4 = f 0 + f 1 + f 2 + f 3 := by
  simp only [sumTo]; omega

/-! ## Codes of a machine -/

/-- the code of state `q`: `4 * rset + lset` -/
def kM (M : Machine 4) (q : Nat) : Nat := 4 * rset M q + lset M q

/-- sort key: code first, then the halting state `X` before the other states of its code -/
def kap (M : Machine 4) (X q : Nat) : Nat := 2 * kM M q + (if q = X then 0 else 1)

theorem kM_lt (M : Machine 4) (q : Nat) : kM M q < 16 := by
  have := rset_lt M q; have := lset_lt M q; unfold kM; omega
theorem kM_div (M : Machine 4) (q : Nat) : kM M q / 4 = rset M q := by
  have := lset_lt M q; unfold kM; omega
theorem kM_mod (M : Machine 4) (q : Nat) : kM M q % 4 = lset M q := by
  have := lset_lt M q; unfold kM; omega
theorem kap_bounds (M : Machine 4) (X q : Nat) :
    2 * kM M q ≤ kap M X q ∧ kap M X q ≤ 2 * kM M q + 1 := by
  unfold kap; split <;> omega

theorem codeAt_key (f : Nat → Nat) (hf : ∀ q, f q < 16) (q : Nat) (hq : q < 4) :
    codeAt (f 0 + 16 * f 1 + 256 * f 2 + 4096 * f 3) q = f q := by
  obtain ⟨c0, c1, c2, c3⟩ := codeAt_mk (f 0) (f 1) (f 2) (f 3) (hf 0) (hf 1) (hf 2) (hf 3)
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with h | h | h | h <;> subst h <;> assumption

theorem mono3 (g : Fin 4 → Nat) (h1 : g 1 ≤ g 2) (h2 : g 2 ≤ g 3) :
    ∀ i j : Fin 4, 1 ≤ i.val → i.val ≤ j.val → g i ≤ g j := by
  have key : ∀ a b : Nat, ∀ (ha : a < 4) (hb : b < 4), 1 ≤ a → a ≤ b → g ⟨a, ha⟩ ≤ g ⟨b, hb⟩ := by
    intro a b ha hb h1a hab
    rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with e | e | e <;>
      rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with f | f | f <;> subst e <;> subst f
    all_goals first
      | omega | exact Nat.le_refl _ | exact h1 | exact h2 | exact Nat.le_trans h1 h2
  intro i j hi hij
  exact key i.val j.val i.isLt j.isLt hi hij

/-! ## The cover theorem -/

theorem cover (M : Machine 4) (hbal : Balanced M) (himp : ∃ s, s < 4 ∧ ¬ Pure M s)
    (hW : sumTo (Wq M) 4 ≤ 4) (X : Fin 4) (hX : 1 ≤ pr (sigR M) X.val) :
    ∃ (M' : Machine 4) (X' : Fin 4) (j : Job), j ∈ allJobs ∧ JobOf M' j ∧ j.X = X'.val ∧ Balanced M' ∧
      ∀ t, (∃ c, run M t (bbStart 4 (by decide)) = some c ∧ step M c = none ∧ c.head = 5 ∧ c.state = X) →
           (∃ c, run M' t (bbStart 4 (by decide)) = some c ∧ step M' c = none ∧ c.head = 5 ∧ c.state = X') := by
  obtain ⟨p, hs1, hs2⟩ := pf_sort (kap M X.val)
  have hπρ := pf_inv p
  have hρπ := pf_inv' p
  -- per-state facts of the renamed machine
  have F1 : ∀ q : Fin 4, kM (ren (pf p) (pf (pinv p)) M) q.val = kM M (pf p q).val := by
    intro q; simp only [kM, rset_ren _ _ hπρ hρπ, lset_ren _ _ hπρ hρπ]
  have FR := prR_ren (pf p) (pf (pinv p)) hπρ hρπ M
  have FL := prL_ren (pf p) (pf (pinv p)) hπρ hρπ M
  generalize hM' : ren (pf p) (pf (pinv p)) M = M' at F1 FR FL
  -- Balanced M'
  have sR := pf_sum p (pr (sigR M))
  have sL := pf_sum p (pr (sigL M))
  have sW := pf_sum p (Wq M)
  have bR : sumTo (pr (sigR M)) 4 = 4 := by rw [sum_pr]; exact hbal.1
  have bL : sumTo (pr (sigL M)) 4 = 4 := by rw [sum_pr]; exact hbal.2
  rw [sumTo4] at bR bL hW
  have r0 : pr (sigR M') 0 = pr (sigR M) (pf p 0).val := FR 0
  have r1 : pr (sigR M') 1 = pr (sigR M) (pf p 1).val := FR 1
  have r2 : pr (sigR M') 2 = pr (sigR M) (pf p 2).val := FR 2
  have r3 : pr (sigR M') 3 = pr (sigR M) (pf p 3).val := FR 3
  have l0 : pr (sigL M') 0 = pr (sigL M) (pf p 0).val := FL 0
  have l1 : pr (sigL M') 1 = pr (sigL M) (pf p 1).val := FL 1
  have l2 : pr (sigL M') 2 = pr (sigL M) (pf p 2).val := FL 2
  have l3 : pr (sigL M') 3 = pr (sigL M) (pf p 3).val := FL 3
  have hbal' : Balanced M' := by
    constructor
    · show cnt (sigR M') (2 * 4) = 4
      rw [← sum_pr, sumTo4]; omega
    · show cnt (sigL M') (2 * 4) = 4
      rw [← sum_pr, sumTo4]; omega
  have hW' : Wq M' 0 + Wq M' 1 + Wq M' 2 + Wq M' 3 ≤ 4 := by
    simp only [Wq] at sW hW ⊢
    rw [r0, r1, r2, r3, l0, l1, l2, l3]
    omega
  -- the key of M'
  have hk16 : ∀ q, kM M' q < 16 := kM_lt M'
  have hc := codeAt_key (kM M') hk16
  refine ⟨M', pf (pinv p) X, mkJob (kM M' 0 + 16 * kM M' 1 + 256 * kM M' 2 + 4096 * kM M' 3)
    (pf (pinv p) X).val, ?_, ?_, rfl, hbal', ?_⟩
  · -- membership
    unfold allJobs
    rw [List.mem_flatMap]
    refine ⟨kM M' 0 + 16 * kM M' 1 + 256 * kM M' 2 + 4096 * kM M' 3, ?_, ?_⟩
    · rw [List.mem_filter, List.mem_range]
      refine ⟨by have := hk16 0; have := hk16 1; have := hk16 2; have := hk16 3; omega, ?_⟩
      apply keyOk_of _ _ _ _ (hk16 0) (hk16 1) (hk16 2) (hk16 3)
      · have := F1 1; have := F1 2
        have := kap_bounds M X.val (pf p 1).val; have := kap_bounds M X.val (pf p 2).val
        have e1 : kM M' 1 = kM M (pf p 1).val := F1 1
        have e2 : kM M' 2 = kM M (pf p 2).val := F1 2
        omega
      · have e1 : kM M' 2 = kM M (pf p 2).val := F1 2
        have e2 : kM M' 3 = kM M (pf p 3).val := F1 3
        have := kap_bounds M X.val (pf p 2).val; have := kap_bounds M X.val (pf p 3).val
        omega
      · simp only [kM_div, pc2_rset]
        have := hbal'.1
        unfold nR at this; rw [← sum_pr, sumTo4] at this; exact this
      · simp only [kM_mod, pc2_lset]
        have := hbal'.2
        unfold nL at this; rw [← sum_pr, sumTo4] at this; exact this
      · obtain ⟨s, hs, hns⟩ := himp
        let s' := pf (pinv p) ⟨s, hs⟩
        have es : (pf p s').val = s := by
          show (pf p (pf (pinv p) ⟨s, hs⟩)).val = s
          rw [hπρ]
        have hi : imp (kM M' s'.val) = true := by
          apply imp_of _ (rset_lt M' _) _ (lset_lt M' _)
          rw [pc2_rset, pc2_lset, FR, FL, es]
          exact hns
        have : s'.val < 4 := s'.isLt
        rcases (by omega : s'.val = 0 ∨ s'.val = 1 ∨ s'.val = 2 ∨ s'.val = 3) with h | h | h | h <;>
          rw [h] at hi <;> simp [hi]
      · simp only [kM_div, kM_mod, pc2_rset, pc2_lset]
        exact hW'
    · rw [List.mem_map]
      refine ⟨(pf (pinv p) X).val, ?_, rfl⟩
      rw [List.mem_filter, List.mem_range]
      refine ⟨(pf (pinv p) X).isLt, ?_⟩
      have eX : kM M' (pf (pinv p) X).val = kM M X.val := by rw [F1, hπρ]
      apply xOk_of
      · rw [hc _ (pf (pinv p) X).isLt, eX, kM_div]
        intro h0
        have := pc2_rset M X.val
        rw [h0] at this
        simp [pc2] at this; omega
      · intro y hy1 hyX h
        have hy4 : y < 4 := Nat.lt_trans hyX (pf (pinv p) X).isLt
        rw [hc _ hy4, hc _ (pf (pinv p) X).isLt, eX] at h
        have ey : kM M' y = kM M (pf p ⟨y, hy4⟩).val := F1 ⟨y, hy4⟩
        have hne : (pf p ⟨y, hy4⟩).val ≠ X.val := by
          intro e
          have e' : pf p ⟨y, hy4⟩ = X := Fin.ext e
          have : pf (pinv p) (pf p ⟨y, hy4⟩) = pf (pinv p) X := by rw [e']
          rw [hρπ] at this
          have := congrArg Fin.val this
          simp at this; omega
        have hm := mono3 (fun q => kap M X.val (pf p q).val) hs1 hs2 ⟨y, hy4⟩ (pf (pinv p) X) hy1
          (Nat.le_of_lt hyX)
        simp only [hπρ] at hm
        unfold kap at hm
        simp only [hne, ite_true, ite_false] at hm
        omega
  · -- JobOf
    intro q hq
    have hR : ∀ q, q < 4 → codeAt (kM M' 0 + 16 * kM M' 1 + 256 * kM M' 2 + 4096 * kM M' 3) q / 4 = rset M' q :=
      fun q hq => by rw [hc q hq, kM_div]
    have hL : ∀ q, q < 4 → codeAt (kM M' 0 + 16 * kM M' 1 + 256 * kM M' 2 + 4096 * kM M' 3) q % 4 = lset M' q :=
      fun q hq => by rw [hc q hq, kM_mod]
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with h | h | h | h <;> subst h <;>
      exact ⟨hR _ (by decide), hL _ (by decide)⟩
  · -- halting transfer
    intro t ⟨c, hrun, hstop, hhead, hstate⟩
    have hst : rc (pf (pinv p)) (bbStart 4 (by decide)) = bbStart 4 (by decide) := by
      unfold rc bbStart
      simp only
      rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, pf_zero]
    subst hM'
    refine ⟨rc (pf (pinv p)) c, ?_, ?_, hhead, ?_⟩
    · rw [← hst, run_ren _ _ hπρ, hrun]; rfl
    · rw [step_ren _ _ hπρ, hstop]; rfl
    · show pf (pinv p) c.state = pf (pinv p) X
      rw [hstate]

end N4C

-- ===== (RightT1) =====
/-!
# n = 4, unbalanced tables halting on the RIGHT marker

`Stab.t2` (T2) bounds unbalanced runs by `(n²+1)2ⁿ + n - 1`, which is 275 at n = 4: too weak for
DP-007 (a right-marker halt at n = 4 has an even time, we need `≤ 266`).

Refinement of T1 at the last cut for a right-marker halt in state `X`: every right crossing of the
cut `L | L+1` lands on the right marker; landing there in state `X` halts the machine, so it happens
only at the last step. Hence at most `(A - 1)·u + 1` right crossings of that cut (`A` = number of
right signatures, one of them, `(X, w, R)`, is used by the last step), and the cut is crossed at
most `2(A-1)u + 1` times instead of `2Au`.

Result: `right_unbal4` — at n = 4 an unbalanced table halting on the right marker halts within 260 steps.
-/
namespace Stab
open DLBAParity DP017

theorem read_rend {q : Nat} (c : Config q) (hc : c.head = c.tape.length + 1) : DLBAParity.read c = .rend := by
  unfold DLBAParity.read
  have h1 : c.head ≠ 0 := by omega
  have h2 : c.tape[c.head - 1]? = none := List.getElem?_eq_none (by omega)
  simp [h1, h2]

/-- On the right marker, whether the machine halts depends only on the state. -/
theorem step_none_rend {q : Nat} (M : Machine q) (c c' : Config q)
    (hc : c.head = c.tape.length + 1) (hc' : c'.head = c'.tape.length + 1)
    (hs : c.state = c'.state) (h : step M c = none) : step M c' = none := by
  unfold step at h ⊢
  rw [read_rend c hc] at h
  rw [read_rend c' hc', ← hs]
  rcases hδ : M.δ c.state .rend with _ | ⟨q', s, d⟩
  · simp
  · rw [hδ] at h
    have h0 : c.head ≠ 0 := by omega
    have h0' : c'.head ≠ 0 := by omega
    cases s <;> cases d <;> simp_all <;> omega

theorem cnt_le_of (f g : Nat → Bool) : ∀ m, (∀ k, k < m → f k = true → g k = true) →
    cnt f m ≤ cnt g m := by
  intro m; induction m with
  | zero => intro _; simp [cnt]
  | succ m ih =>
    intro h
    have := ih (fun k hk => h k (by omega))
    have hm := h m (by omega)
    simp only [cnt]
    revert hm; cases f m <;> cases g m <;> simp <;> omega

theorem cnt_strict (f g : Nat → Bool) (k0 : Nat) : ∀ m, (∀ k, k < m → f k = true → g k = true) →
    k0 < m → g k0 = true → f k0 = false → cnt f m + 1 ≤ cnt g m := by
  intro m; induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro h hk hg hf
    have hm := h m (by omega)
    simp only [cnt]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with e | e
    · subst e
      have := cnt_le_of f g k0 (fun k hk => h k (by omega))
      simp [hg, hf]; omega
    · have := ih (fun k hk => h k (by omega)) e hg hf
      revert hm; cases f m <;> cases g m <;> simp <;> omega

/-- T1 with the right-marker refinement at the last cut. -/
theorem t1_right {q : Nat} (M : Machine q) (c0 : Config q) (L : Nat)
    (hL : 1 ≤ L) (hlen0 : c0.tape.length = L) (hh0 : c0.head = 1) (t : Nat)
    (hh : HaltsAt M c0 t) (hR : (cfgOf M c0 t).head = L + 1) :
    t + 2 * 2 ^ (L - 1) ≤ 2 * nL M * 2 ^ (L - 1) +
      (L - 1) * (2 * min (nR M) (nL M) * 2 ^ (L - 1) + 1) + 2 * nR M * 2 ^ (L - 1) + 1 := by
  obtain ⟨h0, hstep, hstop, hvalid, hnorep⟩ :=
    run_facts M c0 L ⟨hlen0, by omega⟩ t hh
  let cfg := cfgOf M c0
  let A := nR M
  let B := nL M
  let u := 2 ^ (L - 1)
  let hd : Nat → Nat := fun i => (cfg i).head
  have hwalk : Walk hd t := fun i hi => step_moves M _ _ (hstep i hi)
  have hd0 : hd 0 = 1 := by show (cfgOf M c0 0).head = 1; rw [h0, hh0]
  have hdt : hd t = L + 1 := hR
  let cfg' : Nat → Config q := fun i => cfg (i + 1)
  have hlenT : ∀ i, i < t → (cfg' i).tape.length = L := fun i hi => (hvalid (i + 1) (by omega)).1
  have hlenT0 : ∀ i, i < t → (cfg i).tape.length = L := fun i hi => (hvalid i (by omega)).1
  have hinjT : ∀ i j, i < j → j < t → cfg' i ≠ cfg' j :=
    fun i j hij hj => hnorep (i + 1) (j + 1) (by omega) (by omega)
  have hx : ∀ j, 1 ≤ j → j ≤ L → cnt (rgt hd j) t ≤ A * u := by
    intro j hj1 hjL
    apply count_bound2 cfg' t L j (j + 1) (fun s b => sigR M (2 * s.val + b.val)) (sigR M)
      (fun _ _ => rfl) hlenT hinjT hj1 hjL
    intro i hi hs
    simp only [rgt, hd, decide_eq_true_eq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    refine ⟨hs2, ?_⟩
    obtain ⟨b, hb⟩ := exists_get (cfg i).tape (j - 1) (by rw [hlenT0 i hi]; omega)
    have := step_R_post M (cfg i) (cfg (i + 1)) b (by omega) (by rw [hs1]; exact hb)
      (hstep i hi) (by omega)
    rw [hs1] at this
    exact this
  have hy : ∀ j, j + 1 ≤ L → cnt (lft hd j) t ≤ B * u := by
    intro j hjL
    apply count_bound2 cfg' t L (j + 1) j (fun s b => sigL M (2 * s.val + b.val)) (sigL M)
      (fun _ _ => rfl) hlenT hinjT (by omega) hjL
    intro i hi hs
    simp only [lft, hd, decide_eq_true_eq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    refine ⟨hs2, ?_⟩
    obtain ⟨b, hb⟩ := exists_get (cfg i).tape (j + 1 - 1) (by rw [hlenT0 i hi]; omega)
    have := step_L_post M (cfg i) (cfg (i + 1)) b (by omega) (by rw [hs1]; exact hb)
      (hstep i hi) (by omega)
    rw [hs1] at this
    exact this
  have htot := total hd L t hwalk (fun i hi => (hvalid i hi).2)
  let e : Nat → Nat := fun j => cnt (rgt hd j) t + cnt (lft hd j) t
  have hsplit := sum_split e L (2 * min A B * u + 1) hL (by
    intro j hj1 hjL
    have halt := alternation hd j t hwalk
    simp only [hd0, show ¬ j < 1 by omega, ite_false] at halt
    have h1 := hx j hj1 (by omega)
    have h2 := hy j (by omega)
    show cnt (rgt hd j) t + cnt (lft hd j) t ≤ 2 * min A B * u + 1
    rcases Nat.le_total A B with hab | hab
    · rw [Nat.min_eq_left hab, Nat.mul_assoc]
      split at halt <;> omega
    · rw [Nat.min_eq_right hab, Nat.mul_assoc]
      split at halt <;> omega)
  have he0 : e 0 ≤ 2 * B * u := by
    have halt := alternation hd 0 t hwalk
    simp only [hd0, show 0 < 1 by omega, ite_true] at halt
    have h2 := hy 0 (by omega)
    show cnt (rgt hd 0) t + cnt (lft hd 0) t ≤ 2 * B * u
    rw [Nat.mul_assoc]
    split at halt <;> omega
  -- the refined last cut
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at hdt; omega
    · exact h
  let X := (cfg t).state
  have hlast : hd (t - 1) = L := by
    have hw := hwalk (t - 1) (by omega)
    have hv := (hvalid (t - 1) (by omega)).2
    rw [show t - 1 + 1 = t by omega, hdt] at hw
    change hd (t - 1) ≤ L + 1 at hv
    omega
  -- the last step uses a right signature into X
  obtain ⟨w, -, hwX⟩ : ∃ w : Fin 2, (cfg t).tape[L - 1]? = some w ∧
      sigR M (2 * X.val + w.val) = true := by
    obtain ⟨b, hb⟩ := exists_get (cfg (t - 1)).tape (L - 1) (by rw [hlenT0 (t - 1) (by omega)]; omega)
    have hs := hstep (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at hs
    have := step_R_post M (cfg (t - 1)) (cfg t) b (by change hd (t-1) ≠ 0; omega)
      (by change (cfg (t-1)).tape[hd (t-1) - 1]? = some b; rw [hlast]; exact hb) hs
      (by change hd t = hd (t - 1) + 1; omega)
    change ∃ w : Fin 2, (cfg t).tape[hd (t-1) - 1]? = some w ∧ _ at this
    rw [hlast] at this
    exact this
  -- landing on the right marker in state X happens only at time t
  have hfin : ∀ i, i + 1 < t → rgt hd L i = true → (cfg (i + 1)).state ≠ X := by
    intro i hi hr hX
    simp only [rgt, hd, decide_eq_true_eq] at hr
    have hn := step_none_rend M (cfg t) (cfg (i + 1))
      (by rw [(hvalid t (Nat.le_refl _)).1]; exact hdt)
      (by rw [(hvalid (i + 1) (by omega)).1]; exact hr.2) hX.symm hstop
    rw [hstep (i + 1) hi] at hn
    cases hn
  let Ek : Nat → Bool := fun k => sigR M k && !(decide (k / 2 = X.val))
  let S : Nat → Bool := fun i => rgt hd L i && !(decide ((cfg (i + 1)).state = X))
  have hS : cnt S t ≤ cnt Ek (2 * q) * u := by
    apply count_bound2 cfg' t L L (L + 1)
      (fun s b => sigR M (2 * s.val + b.val) && !(decide (s = X))) Ek
      (by intro s b; simp only [Ek, idx_div, Fin.ext_iff]) hlenT hinjT hL (Nat.le_refl _)
    intro i hi hs
    have hs' : rgt hd L i = true ∧ ¬ (cfg (i + 1)).state = X := by simpa [S] using hs
    obtain ⟨hr, hsX⟩ := hs'
    simp only [rgt, hd, decide_eq_true_eq] at hr
    obtain ⟨hs1, hs2⟩ := hr
    refine ⟨hs2, ?_⟩
    obtain ⟨b, hb⟩ := exists_get (cfg i).tape (L - 1) (by rw [hlenT0 i hi]; omega)
    have := step_R_post M (cfg i) (cfg (i + 1)) b (by omega) (by rw [hs1]; exact hb)
      (hstep i hi) (by omega)
    rw [hs1] at this
    obtain ⟨w', hw1, hw2⟩ := this
    refine ⟨w', hw1, ?_⟩
    show (sigR M (2 * (cfg' i).state.val + w'.val) && !(decide ((cfg' i).state = X))) = true
    simp only [cfg']
    rw [hw2]
    simp [hsX]
  have hEk : cnt Ek (2 * q) + 1 ≤ A := by
    apply cnt_strict Ek (sigR M) (2 * X.val + w.val) (2 * q)
    · intro k _ hk; simp only [Ek, Bool.and_eq_true] at hk; exact hk.1
    · have := X.isLt; have := w.isLt; omega
    · exact hwX
    · simp only [Ek, idx_div, hwX, decide_true, Bool.not_true, Bool.and_false]
  have hRL : cnt (rgt hd L) t ≤ cnt S t + 1 := by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h1 : cnt (rgt hd L) t' ≤ cnt S t' := by
      apply cnt_le_of
      intro k hk hr
      simp only [S, hr, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
      exact hfin k (by omega) hr
    have h2 := cnt_mono S t' (t' + 1) (by omega)
    simp only [cnt] at h2 ⊢
    split <;> omega
  have heL : e L + 2 * u ≤ 2 * A * u + 1 := by
    have halt := alternation hd L t hwalk
    simp only [hd0, show ¬ L < 1 by omega, ite_false, hdt, show L < L + 1 by omega, ite_true] at halt
    have hm : (cnt Ek (2 * q) + 1) * u ≤ A * u := Nat.mul_le_mul_right _ hEk
    rw [Nat.succ_mul] at hm
    show cnt (rgt hd L) t + cnt (lft hd L) t + 2 * u ≤ 2 * A * u + 1
    rw [Nat.mul_assoc]
    omega
  have : t = sumTo e (L + 1) := htot.symm
  show t + 2 * u ≤ 2 * B * u + (L - 1) * (2 * min A B * u + 1) + 2 * A * u + 1
  omega

/-- n = 4: an unbalanced table halting on the right marker halts within 260 steps. -/
theorem right_unbal4 (h : 0 < 4) (M : Machine 4) (t : Nat) (hnb : ¬ Balanced M)
    (hh : HaltsAt M (bbStart 4 h) t) (hR : (cfgOf M (bbStart 4 h) t).head = 5) : t ≤ 260 := by
  have ht := t1_right M (bbStart 4 h) 4 (by decide) (by simp [bbStart]) rfl t hh hR
  have hAB := nR_nL_le M
  have hmin : min (nR M) (nL M) + 1 ≤ 4 := by
    simp only [Balanced] at hnb
    rcases Nat.le_total (nR M) (nL M) with hab | hab
    · rw [Nat.min_eq_left hab]; omega
    · rw [Nat.min_eq_right hab]; omega
  generalize nR M = A at hAB ht hmin
  generalize nL M = B at hAB ht hmin
  generalize min A B = m at ht hmin
  simp only [show (4:Nat) - 1 = 3 by rfl, show (2:Nat) ^ 3 = 8 by rfl] at ht
  omega

end Stab

