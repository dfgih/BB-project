import DLBAProofs.HwDecS6Loop

/-!
# S6U simStep, part 1: walk helpers for `prog`, finding the head mark and its class.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

deriving instance DecidableEq for LAct

/-- Digits and marked digits. -/
def dg (b : Fin 2) : Sym := ⟨b.val, by omega⟩
def md (b : Fin 2) : Sym := ⟨2 + b.val, by omega⟩

/-- Symbols that may occur in the TABLE: digits and the four bars. -/
def isTbl (x : Sym) : Bool := x.val < 2 || (4 ≤ x.val && x.val < 8)
def isDig (x : Sym) : Bool := x.val < 2

theorem walkRb {s : Fin p} {g : Sym → Bool} (hδ : ∀ x, g x = true → prog.δL s x = .go s x .R)
    (ys ls rs : List Sym) (hy : ∀ y ∈ ys, g y = true) :
    LReach prog ⟨s, ls, ys ++ rs⟩ ⟨s, ls ++ ys, rs⟩ := by
  have := lwalkR (P := prog) (s := s) (f := id) ys ls rs (fun y hy' => hδ y (hy y hy'))
  simpa using this

theorem walkLb {s : Fin p} {g : Sym → Bool} (hδ : ∀ x, g x = true → prog.δL s x = .go s x .L)
    (ls blk rs : List Sym) (x0 y : Sym) (hy : ∀ w ∈ y :: blk, g w = true) :
    LReach prog ⟨s, ls ++ x0 :: blk, y :: rs⟩ ⟨s, ls, x0 :: blk ++ y :: rs⟩ := by
  have := lwalkL (P := prog) (s := s) (f := id) ls x0 blk.reverse rs y
    (fun w hw => hδ w (hy w (by simpa using hw)))
  simpa using this

/-! ## Entry facts (all by `decide` / `rfl`) -/

theorem sa_N : prog.δL sa sD1 = .go sa sD1 .R := rfl
theorem sa_H : prog.δL sa sH = .go sb sH .R := rfl
theorem sb_T : ∀ x, isTbl x = true → prog.δL sb x = .go sb x .R := by decide
theorem sb_H : prog.δL sb sH = .go sc sH .R := rfl
theorem sc_dg : ∀ y : Fin 2, prog.δL sc (dg y) = .go sd (dg y) .R := by decide
theorem sc_md : ∀ y : Fin 2, prog.δL sc (md y) = .go GOP0 (md y) .L := by decide
theorem sd_dg : ∀ y : Fin 2, prog.δL sd (dg y) = .go sd (dg y) .R := by decide

/-- `pk x` and the class reached from the marked digit `x` in the interior. -/
def pk (x : Fin 2) : Fin p := if x = 0 then pk0 else pk1
def gopW (x : Fin 2) : Fin p := if x = 0 then GOP1 else GOP2
theorem sd_md : ∀ x : Fin 2, prog.δL sd (md x) = .go (pk x) (md x) .R := by decide
theorem pk_H : ∀ x : Fin 2, prog.δL (pk x) sH = .go GOP3 sH .L := by decide
theorem pk_dg : ∀ x z : Fin 2, prog.δL (pk x) (dg z) = .go (gopW x) (dg z) .L := by decide

theorem GOL_ok (ℓ : Sym) (h : ℓ = sL ∨ ℓ = sLm) : prog.δL GOL ℓ = .go sa ℓ .R := by
  rcases h with rfl | rfl <;> rfl

theorem N_ok (N : List Sym) (hN : ∀ x ∈ N, x = sD1) : ∀ x ∈ N, (x == sD1) = true := by
  intro x hx; simp [hN x hx]

/-- From the `L` symbol to the first SIM cell (state `sc`). -/
theorem to_sim (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (N T S : List Sym) (hN : ∀ x ∈ N, x = sD1)
    (hT : ∀ x ∈ T, isTbl x = true) :
    LReach prog ⟨GOL, [], ℓ :: N ++ sH :: T ++ sH :: S⟩ ⟨sc, ℓ :: N ++ sH :: T ++ [sH], S⟩ := by
  have h1 := lstepR (P := prog) (ls := []) (rs := N ++ sH :: T ++ sH :: S) (GOL_ok ℓ hℓ)
  have h2 := walkRb (s := sa) (g := fun x => x == sD1)
    (fun x hx => by simp at hx; subst hx; exact sa_N) N [ℓ] (sH :: T ++ sH :: S) (N_ok N hN)
  have h3 := lstepR (P := prog) (ls := [ℓ] ++ N) (rs := T ++ sH :: S) sa_H
  have h4 := walkRb (s := sb) sb_T T ([ℓ] ++ N ++ [sH]) (sH :: S) hT
  have h5 := lstepR (P := prog) (ls := [ℓ] ++ N ++ [sH] ++ T) (rs := S) sb_H
  have := LReach.step_trans h1 ((by simpa using h2 : LReach prog _ _).trans
    (LReach.step_trans (by simpa using h3) (h4.trans (LReach.of_step h5))))
  simpa using this

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 2: the READ half. From the loop head (`GOL` on `L`) to the field reader:
find the head mark and its class `r`, go to the `ptr` block, skip `r` entries, mark `src`, read
`d, s1, s2, dir`, and branch exactly as `Machine.step` (to `SWf wr dir`, or to `VERD` = halt).
Table pieces are kept abstract (`TP`, `TQ`: plain table symbols) here.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

/-- Plain table symbols: digits and the plain bar. -/
def isPlain (x : Sym) : Bool := x.val < 2 || x.val == 4

/-- One table entry (raw fields). -/
structure Ent (n : Nat) where
  d : Fin 2
  s1 : Fin 2
  s2 : Fin 2
  dir : Fin 2
  q : Fin n

/-- One-hot field. -/
def oh (n q : Nat) : List Sym := List.replicate q sD0 ++ sD1 :: List.replicate (n - 1 - q) sD0

/-- The digits of an entry after its bar. -/
def edig {n : Nat} (e : Ent n) : List Sym := dg e.d :: dg e.s1 :: dg e.s2 :: dg e.dir :: oh n e.q.val

def ent {n : Nat} (bar : Sym) (e : Ent n) : List Sym := bar :: edig e

/-- The validity check of `Machine.step`, as the logical program implements it. -/
def okb (r : Fin 4) (s1 s2 dd : Fin 2) : Bool :=
  (r.val == 0 && s1.val == 0 && s2.val == 0 && dd.val == 1) ||
  (r.val == 3 && s1.val == 1 && s2.val == 1 && dd.val == 0) ||
  ((r.val == 1 || r.val == 2) && s1.val + s2.val == 1)

/-- What the SIM update writes: 0 = keep (end cells), 1 + b = digit `b`. -/
def wrOf (r : Fin 4) (s1 : Fin 2) : Fin 3 := if r.val == 1 || r.val == 2 then ⟨1 + s1.val, by omega⟩ else 0

def sym2 (s1 s2 : Fin 2) : Fin 4 := ⟨2 * s1.val + s2.val, by omega⟩

theorem RD_0 : ∀ r : Fin 4, prog.δL (RDf r) (dg 0) = .go VERD (dg 0) .R := by decide
theorem RD_1 : ∀ r : Fin 4, prog.δL (RDf r) (dg 1) = .go (REf r) (dg 1) .R := by decide
theorem RE_ : ∀ (r : Fin 4) (a : Fin 2), prog.δL (REf r) (dg a) = .go (RFf r a) (dg a) .R := by
  decide
theorem RF_ : ∀ (r : Fin 4) (a b : Fin 2), prog.δL (RFf r a) (dg b) = .go (RGf r (sym2 a b)) (dg b) .R := by
  decide
theorem RG_ : ∀ (r : Fin 4) (a b c : Fin 2), prog.δL (RGf r (sym2 a b)) (dg c) =
    .go (if okb r a b c then SWf (wrOf r a) c else VERD) (dg c) .R := by decide

/-- Reading the four fields of a defined entry. -/
theorem read_fields (r : Fin 4) (a b c : Fin 2) (ls rest : List Sym) :
    LReach prog ⟨RDf r, ls, dg 1 :: dg a :: dg b :: dg c :: rest⟩
      ⟨if okb r a b c then SWf (wrOf r a) c else VERD, ls ++ [dg 1, dg a, dg b, dg c], rest⟩ := by
  have h1 := lstepR (P := prog) (ls := ls) (rs := dg a :: dg b :: dg c :: rest) (RD_1 r)
  have h2 := lstepR (P := prog) (ls := ls ++ [dg 1]) (rs := dg b :: dg c :: rest) (RE_ r a)
  have h3 := lstepR (P := prog) (ls := ls ++ [dg 1] ++ [dg a]) (rs := dg c :: rest) (RF_ r a b)
  have h4 := lstepR (P := prog) (ls := ls ++ [dg 1] ++ [dg a] ++ [dg b]) (rs := rest) (RG_ r a b c)
  have := LReach.step_trans h1 (LReach.step_trans h2 (LReach.step_trans h3 (LReach.of_step h4)))
  simpa using this

/-- An undefined entry (`d = 0`): halt branch. -/
theorem read_none (r : Fin 4) (ls rest : List Sym) :
    LReach prog ⟨RDf r, ls, dg 0 :: rest⟩ ⟨VERD, ls ++ [dg 0], rest⟩ :=
  LReach.of_step (lstepR (RD_0 r))

/-! ## Skipping entries inside the ptr block -/

theorem SK_dig : ∀ (r : Fin 4) (k : Fin 3), k.val < r.val → ∀ x, isDig x = true →
    prog.δL (SKf r k) x = .go (SKf r k) x .R := by decide
theorem SK_bar0 : ∀ r : Fin 4, 0 < r.val → prog.δL (SKf r 0) sB = .go (RDf r) sBS .R := by decide
theorem SK_barS : ∀ (r : Fin 4) (k : Fin 3) (hk : k.val + 1 < r.val),
    prog.δL (SKf r ⟨k.val + 1, by have := r.isLt; omega⟩) sB = .go (SKf r k) sB .R := by decide
theorem GOP_ptr0 : prog.δL (GOPf 0) sBP = .go (RDf 0) sBB .R := by decide
theorem GOP_ptr : ∀ r : Fin 4, 0 < r.val →
    prog.δL (GOPf r) sBP = .go (SKf r ⟨r.val - 1, by have := r.isLt; omega⟩) sBP .R := by decide

theorem dg_dig : ∀ b : Fin 2, isDig (dg b) = true := by decide

theorem edig_dig {n : Nat} (e : Ent n) : ∀ x ∈ edig e, isDig x = true := by
  intro x hx
  simp only [edig, oh, List.mem_cons, List.mem_append, List.mem_replicate] at hx
  rcases hx with h | h | h | h | (⟨_, h⟩ | h | ⟨_, h⟩) <;> subst h <;> first | exact dg_dig _ | rfl

theorem skip_last {n : Nat} (r : Fin 4) (hr : 0 < r.val) (e : Ent n) (ls rest : List Sym) :
    LReach prog ⟨SKf r 0, ls, edig e ++ sB :: rest⟩ ⟨RDf r, ls ++ edig e ++ [sBS], rest⟩ := by
  have h1 := walkRb (s := SKf r 0) (SK_dig r 0 hr) (edig e) ls (sB :: rest) (edig_dig e)
  have h2 := lstepR (P := prog) (ls := ls ++ edig e) (rs := rest) (SK_bar0 r hr)
  exact h1.trans (LReach.of_step h2)

theorem skip_mid {n : Nat} (r : Fin 4) (k : Fin 3) (hk : k.val + 1 < r.val) (e : Ent n)
    (ls rest : List Sym) :
    LReach prog ⟨SKf r ⟨k.val + 1, by have := r.isLt; omega⟩, ls, edig e ++ sB :: rest⟩
      ⟨SKf r k, ls ++ edig e ++ [sB], rest⟩ := by
  have h1 := walkRb (s := SKf r ⟨k.val + 1, by have := r.isLt; omega⟩)
    (SK_dig r ⟨k.val + 1, by have := r.isLt; omega⟩ hk) (edig e) ls (sB :: rest) (edig_dig e)
  have h2 := lstepR (P := prog) (ls := ls ++ edig e) (rs := rest) (SK_barS r k hk)
  exact h1.trans (LReach.of_step h2)

/-- The four entries of a block with bars `b0 … b3`. -/
def blk4 {n : Nat} (b0 b1 b2 b3 : Sym) (e0 e1 e2 e3 : Ent n) : List Sym :=
  ent b0 e0 ++ ent b1 e1 ++ ent b2 e2 ++ ent b3 e3

/-- **ptr block, skip `r` entries, mark src**: the head ends on the `d` field of entry `r`. The
four cases, with the resulting bars spelled out. -/
theorem ptr_skip0 {n : Nat} (e0 e1 e2 e3 : Ent n) (ls rest : List Sym) :
    LReach prog ⟨GOPf 0, ls, blk4 sBP sB sB sB e0 e1 e2 e3 ++ rest⟩
      ⟨RDf 0, ls ++ [sBB], edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3 ++ rest⟩ := by
  have := LReach.of_step (lstepR (P := prog) (ls := ls)
    (rs := edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3 ++ rest) GOP_ptr0)
  simpa [blk4, ent] using this

theorem ptr_skip1 {n : Nat} (e0 e1 e2 e3 : Ent n) (ls rest : List Sym) :
    LReach prog ⟨GOPf 1, ls, blk4 sBP sB sB sB e0 e1 e2 e3 ++ rest⟩
      ⟨RDf 1, ls ++ ent sBP e0 ++ [sBS], edig e1 ++ ent sB e2 ++ ent sB e3 ++ rest⟩ := by
  have h1 := lstepR (P := prog) (ls := ls)
    (rs := edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3 ++ rest) (show prog.δL (GOPf 1) sBP = .go (SKf 1 0) sBP .R by decide)
  have h2 := skip_last 1 (by decide) e0 (ls ++ [sBP]) (edig e1 ++ ent sB e2 ++ ent sB e3 ++ rest)
  have := LReach.step_trans h1 (by simpa [ent] using h2)
  simpa [blk4, ent] using this

theorem ptr_skip2 {n : Nat} (e0 e1 e2 e3 : Ent n) (ls rest : List Sym) :
    LReach prog ⟨GOPf 2, ls, blk4 sBP sB sB sB e0 e1 e2 e3 ++ rest⟩
      ⟨RDf 2, ls ++ ent sBP e0 ++ ent sB e1 ++ [sBS], edig e2 ++ ent sB e3 ++ rest⟩ := by
  have h1 := lstepR (P := prog) (ls := ls)
    (rs := edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3 ++ rest) (show prog.δL (GOPf 2) sBP = .go (SKf 2 1) sBP .R by decide)
  have h2 := skip_mid 2 0 (by decide) e0 (ls ++ [sBP]) (edig e1 ++ ent sB e2 ++ ent sB e3 ++ rest)
  have h3 := skip_last 2 (by decide) e1 (ls ++ [sBP] ++ edig e0 ++ [sB]) (edig e2 ++ ent sB e3 ++ rest)
  have := LReach.step_trans h1 ((by simpa [ent] using h2 : LReach prog _ _).trans
    (by simpa [ent] using h3))
  simpa [blk4, ent] using this

theorem ptr_skip3 {n : Nat} (e0 e1 e2 e3 : Ent n) (ls rest : List Sym) :
    LReach prog ⟨GOPf 3, ls, blk4 sBP sB sB sB e0 e1 e2 e3 ++ rest⟩
      ⟨RDf 3, ls ++ ent sBP e0 ++ ent sB e1 ++ ent sB e2 ++ [sBS], edig e3 ++ rest⟩ := by
  have h1 := lstepR (P := prog) (ls := ls)
    (rs := edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3 ++ rest) (show prog.δL (GOPf 3) sBP = .go (SKf 3 2) sBP .R by decide)
  have h2 := skip_mid 3 1 (by decide) e0 (ls ++ [sBP]) (edig e1 ++ ent sB e2 ++ ent sB e3 ++ rest)
  have h3 := skip_mid 3 0 (by decide) e1 (ls ++ [sBP] ++ edig e0 ++ [sB]) (edig e2 ++ ent sB e3 ++ rest)
  have h4 := skip_last 3 (by decide) e2 (ls ++ [sBP] ++ edig e0 ++ [sB] ++ edig e1 ++ [sB])
    (edig e3 ++ rest)
  have := LReach.step_trans h1 ((by simpa [ent] using h2 : LReach prog _ _).trans
    ((by simpa [ent] using h3 : LReach prog _ _).trans (by simpa [ent] using h4)))
  simpa [blk4, ent] using this

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 3: from the loop head to the `d` field of the current entry, per class.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

def gopOK (x : Sym) : Bool := x.val != 6 && x.val != 7 && x.val != 10 && x.val != 11

theorem GOP_walk : ∀ (r : Fin 4) (x : Sym), gopOK x = true → prog.δL (GOPf r) x = .go (GOPf r) x .L := by
  decide
theorem plain_tbl : ∀ x, isPlain x = true → isTbl x = true := by decide
theorem plain_gop : ∀ x, isPlain x = true → gopOK x = true := by decide
theorem dg_gop : ∀ b : Fin 2, gopOK (dg b) = true := by decide
theorem md_gop : ∀ b : Fin 2, gopOK (md b) = true := by decide
theorem dg_plain : ∀ b : Fin 2, isPlain (dg b) = true := by decide

theorem edig_plain {n : Nat} (e : Ent n) : ∀ x ∈ edig e, isPlain x = true := by
  intro x hx
  simp only [edig, oh, List.mem_cons, List.mem_append, List.mem_replicate] at hx
  rcases hx with h | h | h | h | (⟨_, h⟩ | h | ⟨_, h⟩) <;> subst h <;> first | exact dg_plain _ | rfl

theorem ent_plain {n : Nat} (e : Ent n) : ∀ x ∈ ent sB e, isPlain x = true := by
  intro x hx
  simp only [ent, List.mem_cons] at hx
  rcases hx with h | h
  · subst h; rfl
  · exact edig_plain e x h

theorem blk_tbl {n : Nat} (e0 e1 e2 e3 : Ent n) :
    ∀ x ∈ blk4 sBP sB sB sB e0 e1 e2 e3, isTbl x = true := by
  intro x hx
  simp only [blk4, List.mem_append] at hx
  rcases hx with ((h | h) | h) | h
  · simp only [ent, List.mem_cons] at h
    rcases h with h | h
    · subst h; rfl
    · exact plain_tbl _ (edig_plain e0 x h)
  all_goals exact plain_tbl _ (ent_plain _ x h)

/-- The SIM row: cells `0 :: t ++ [0]`, the head cell marked. -/
def simS (h : Nat) (t : List (Fin 2)) : List Sym :=
  let cs := (0 : Fin 2) :: t ++ [0]
  (cs.take h).map dg ++ md (cs.getD h 0) :: (cs.drop (h + 1)).map dg

/-- The part of the region left of the table: `L`-symbol, `N`, `#`. -/
def hd (ℓ : Sym) (n : Nat) : List Sym := ℓ :: List.replicate n sD1 ++ [sH]

theorem to_sim' (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (n : Nat) (T S : List Sym)
    (hT : ∀ x ∈ T, isTbl x = true) :
    LReach prog ⟨GOL, [], hd ℓ n ++ T ++ sH :: S⟩ ⟨sc, hd ℓ n ++ T ++ [sH], S⟩ := by
  have := to_sim ℓ hℓ (List.replicate n sD1) T S (fun x hx => (List.mem_replicate.1 hx).2) hT
  simpa [hd] using this

/-- Walk left from the head cell (or `#`) back to the ptr bar. -/
theorem go_ptr (r : Fin 4) (A blk rs : List Sym) (y : Sym) (hy : gopOK y = true)
    (hb : ∀ x ∈ blk, gopOK x = true) :
    LReach prog ⟨GOPf r, A ++ sBP :: blk, y :: rs⟩ ⟨GOPf r, A, sBP :: blk ++ y :: rs⟩ :=
  walkLb (GOP_walk r) A blk rs sBP y (by
    intro w hw; simp only [List.mem_cons] at hw; rcases hw with h | h
    · subst h; exact hy
    · exact hb w h)

theorem blkrest_gop {n : Nat} (e0 e1 e2 e3 : Ent n) (TQ P : List Sym)
    (hQ : ∀ x ∈ TQ, isPlain x = true) (hP : ∀ x ∈ P, gopOK x = true) :
    ∀ x ∈ edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3 ++ TQ ++ sH :: P, gopOK x = true := by
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with ((((h | h) | h) | h) | h) | h | h
  · exact plain_gop _ (edig_plain e0 x h)
  · exact plain_gop _ (ent_plain e1 x h)
  · exact plain_gop _ (ent_plain e2 x h)
  · exact plain_gop _ (ent_plain e3 x h)
  · exact plain_gop _ (hQ x h)
  · subst h; rfl
  · exact hP x h

/-! ## Finding the head mark (from `sc` on SIM cell 0) and going back to the ptr bar -/

theorem find_lend (X R : List Sym) :
    LReach prog ⟨sc, X ++ [sH], md 0 :: R⟩ ⟨GOPf 0, X, sH :: md 0 :: R⟩ :=
  LReach.of_step (lstepL (sc_md 0))

theorem find_mid (X : List Sym) (P : List (Fin 2)) (a z : Fin 2) (R : List Sym) :
    LReach prog ⟨sc, X, dg 0 :: P.map dg ++ md a :: dg z :: R⟩
      ⟨gopW a, X ++ dg 0 :: P.map dg, md a :: dg z :: R⟩ := by
  have h1 := lstepR (P := prog) (ls := X) (rs := P.map dg ++ md a :: dg z :: R) (sc_dg 0)
  have h2 := walkRb (s := sd) (g := isDig) (fun x hx => by
      have : x = dg 0 ∨ x = dg 1 := by
        rcases x with ⟨v, hv⟩; simp [isDig] at hx
        rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
        · left; rfl
        · right; rfl
      rcases this with rfl | rfl
      · exact sd_dg 0
      · exact sd_dg 1)
    (P.map dg) (X ++ [dg 0]) (md a :: dg z :: R) (by intro y hy; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy; exact dg_dig b)
  have h3 := lstepR (P := prog) (ls := X ++ [dg 0] ++ P.map dg) (rs := dg z :: R) (sd_md a)
  have h4 := lstepL (P := prog) (ls := X ++ [dg 0] ++ P.map dg) (x := md a) (rs := R) (pk_dg a z)
  have := LReach.step_trans h1 (h2.trans (LReach.step_trans h3 (LReach.of_step h4)))
  simpa using this

theorem find_rend (X : List Sym) (P : List (Fin 2)) (R : List Sym) :
    LReach prog ⟨sc, X, dg 0 :: P.map dg ++ md 0 :: sH :: R⟩
      ⟨GOPf 3, X ++ dg 0 :: P.map dg, md 0 :: sH :: R⟩ := by
  have h1 := lstepR (P := prog) (ls := X) (rs := P.map dg ++ md 0 :: sH :: R) (sc_dg 0)
  have h2 := walkRb (s := sd) (g := isDig) (fun x hx => by
      have : x = dg 0 ∨ x = dg 1 := by
        rcases x with ⟨v, hv⟩; simp [isDig] at hx
        rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
        · left; rfl
        · right; rfl
      rcases this with rfl | rfl
      · exact sd_dg 0
      · exact sd_dg 1)
    (P.map dg) (X ++ [dg 0]) (md 0 :: sH :: R) (by intro y hy; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy; exact dg_dig b)
  have h3 := lstepR (P := prog) (ls := X ++ [dg 0] ++ P.map dg) (rs := sH :: R) (sd_md 0)
  have h4 := lstepL (P := prog) (ls := X ++ [dg 0] ++ P.map dg) (x := md 0) (rs := R) (pk_H 0)
  have := LReach.step_trans h1 (h2.trans (LReach.step_trans h3 (LReach.of_step h4)))
  have e : GOPf 3 = GOP3 := rfl
  rw [e]; simpa using this

/-- Split of a block after `ptr_skip r`: symbols up to and including the src bar, and the rest. -/
def skp {n : Nat} (r : Fin 4) (e0 e1 e2 e3 : Ent n) : List Sym × List Sym :=
  if r.val = 0 then ([sBB], edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3)
  else if r.val = 1 then (ent sBP e0 ++ [sBS], edig e1 ++ ent sB e2 ++ ent sB e3)
  else if r.val = 2 then (ent sBP e0 ++ ent sB e1 ++ [sBS], edig e2 ++ ent sB e3)
  else (ent sBP e0 ++ ent sB e1 ++ ent sB e2 ++ [sBS], edig e3)

theorem ptr_skip {n : Nat} (r : Fin 4) (e0 e1 e2 e3 : Ent n) (ls rest : List Sym) :
    LReach prog ⟨GOPf r, ls, blk4 sBP sB sB sB e0 e1 e2 e3 ++ rest⟩
      ⟨RDf r, ls ++ (skp r e0 e1 e2 e3).1, (skp r e0 e1 e2 e3).2 ++ rest⟩ := by
  rcases r with ⟨r, hr⟩
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa [skp] using ptr_skip0 e0 e1 e2 e3 ls rest
  · simpa [skp] using ptr_skip1 e0 e1 e2 e3 ls rest
  · simpa [skp] using ptr_skip2 e0 e1 e2 e3 ls rest
  · simpa [skp] using ptr_skip3 e0 e1 e2 e3 ls rest

/-- **Loop head to the `d` field** of entry `r` of the ptr block, given a find lemma for the SIM. -/
theorem to_RD {n : Nat} (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (r : Fin 4) (TP TQ : List Sym)
    (hP : ∀ x ∈ TP, isPlain x = true) (hQ : ∀ x ∈ TQ, isPlain x = true) (e0 e1 e2 e3 : Ent n)
    (S Spre Spost : List Sym) (y : Sym) (hy : gopOK y = true) (hS : ∀ x ∈ Spre, gopOK x = true)
    (hfind : ∀ X, LReach prog ⟨sc, X ++ [sH], S⟩ ⟨GOPf r, X ++ Spre, y :: Spost⟩) :
    LReach prog ⟨GOL, [], hd ℓ n ++ TP ++ blk4 sBP sB sB sB e0 e1 e2 e3 ++ TQ ++ sH :: S⟩
      ⟨RDf r, hd ℓ n ++ TP ++ (skp r e0 e1 e2 e3).1,
        (skp r e0 e1 e2 e3).2 ++ TQ ++ Spre ++ y :: Spost⟩ := by
  have hT : ∀ x ∈ TP ++ blk4 sBP sB sB sB e0 e1 e2 e3 ++ TQ, isTbl x = true := by
    intro x hx; simp only [List.mem_append] at hx
    rcases hx with (h | h) | h
    · exact plain_tbl _ (hP x h)
    · exact blk_tbl e0 e1 e2 e3 x h
    · exact plain_tbl _ (hQ x h)
  have h1 := to_sim' ℓ hℓ n (TP ++ blk4 sBP sB sB sB e0 e1 e2 e3 ++ TQ) S hT
  have h2 := hfind (hd ℓ n ++ TP ++ blk4 sBP sB sB sB e0 e1 e2 e3 ++ TQ)
  have hb : ∀ x ∈ edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3 ++ TQ ++ Spre, gopOK x = true := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with ((((h | h) | h) | h) | h) | h
    · exact plain_gop _ (edig_plain e0 x h)
    · exact plain_gop _ (ent_plain e1 x h)
    · exact plain_gop _ (ent_plain e2 x h)
    · exact plain_gop _ (ent_plain e3 x h)
    · exact plain_gop _ (hQ x h)
    · exact hS x h
  have h3 := go_ptr r (hd ℓ n ++ TP) (edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3 ++ TQ ++ Spre)
    Spost y hy hb
  have h4 := ptr_skip r e0 e1 e2 e3 (hd ℓ n ++ TP) (TQ ++ Spre ++ y :: Spost)
  have e1' : hd ℓ n ++ TP ++ blk4 sBP sB sB sB e0 e1 e2 e3 ++ TQ ++ Spre =
      hd ℓ n ++ TP ++ sBP :: (edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3 ++ TQ ++ Spre) := by
    simp [blk4, ent]
  have e2' : sBP :: (edig e0 ++ ent sB e1 ++ ent sB e2 ++ ent sB e3 ++ TQ ++ Spre) ++ y :: Spost =
      blk4 sBP sB sB sB e0 e1 e2 e3 ++ (TQ ++ Spre ++ y :: Spost) := by
    simp [blk4, ent]
  rw [e1'] at h2
  rw [e2'] at h3
  have e3' : hd ℓ n ++ TP ++ blk4 sBP sB sB sB e0 e1 e2 e3 ++ TQ ++ sH :: S =
      hd ℓ n ++ (TP ++ blk4 sBP sB sB sB e0 e1 e2 e3 ++ TQ) ++ sH :: S := by simp
  have e4' : hd ℓ n ++ (TP ++ blk4 sBP sB sB sB e0 e1 e2 e3 ++ TQ) ++ [sH] =
      hd ℓ n ++ TP ++ blk4 sBP sB sB sB e0 e1 e2 e3 ++ TQ ++ [sH] := by simp
  rw [e3']
  rw [e4'] at h1
  have := h1.trans (h2.trans (h3.trans h4))
  simpa using this

end DLBAParity.HwDec6.Loop

/-!
# S6U: the decoding of codes into machines, and `Machine.step` per head class.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

def cellOf (s1 s2 : Fin 2) : Cell :=
  if s1 = 0 then (if s2 = 0 then .lend else .work 0) else (if s2 = 0 then .work 1 else .rend)
def dirOf (b : Fin 2) : Dir := if b = 0 then .L else .R
def decE {n : Nat} (e : Ent n) : Option (Fin n × Cell × Dir) :=
  if e.d = 0 then none else some (e.q, cellOf e.s1 e.s2, dirOf e.dir)
def clsOf : Cell → Fin 4
  | .lend => 0
  | .work a => ⟨1 + a.val, by omega⟩
  | .rend => 3
/-- The machine of a code (block `s`, class `r`). -/
def decode {n : Nat} (C : Fin n → Fin 4 → Ent n) : Machine n := ⟨fun s c => decE (C s (clsOf c))⟩

theorem fin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide

theorem step_lend {n : Nat} (C : Fin n → Fin 4 → Ent n) (cur : Fin n) (t : List (Fin 2)) :
    step (decode C) ⟨cur, 0, t⟩ =
      if (C cur 0).d = 1 ∧ okb 0 (C cur 0).s1 (C cur 0).s2 (C cur 0).dir = true
      then some ⟨(C cur 0).q, 1, t⟩ else none := by
  generalize hE : C cur 0 = e
  have hδ : (decode C).δ cur .lend = decE e := by simp [decode, clsOf, hE]
  rcases e with ⟨d, s1, s2, dir, q⟩
  simp only [step, read, ite_true]
  rcases fin2 d with rfl | rfl <;> rcases fin2 s1 with rfl | rfl <;> rcases fin2 s2 with rfl | rfl <;>
    rcases fin2 dir with rfl | rfl <;> simp [decE, cellOf, dirOf, okb, hδ] <;> decide

theorem step_rend {n : Nat} (C : Fin n → Fin 4 → Ent n) (cur : Fin n) (t : List (Fin 2)) :
    step (decode C) ⟨cur, t.length + 1, t⟩ =
      if (C cur 3).d = 1 ∧ okb 3 (C cur 3).s1 (C cur 3).s2 (C cur 3).dir = true
      then some ⟨(C cur 3).q, t.length, t⟩ else none := by
  generalize hE : C cur 3 = e
  have hδ : (decode C).δ cur .rend = decE e := by simp [decode, clsOf, hE]
  have hr : read (⟨cur, t.length + 1, t⟩ : Config n) = .rend := by simp [read]
  rcases e with ⟨d, s1, s2, dir, q⟩
  simp only [step, hr, hδ]
  rcases fin2 d with rfl | rfl <;> rcases fin2 s1 with rfl | rfl <;> rcases fin2 s2 with rfl | rfl <;>
    rcases fin2 dir with rfl | rfl <;> simp [decE, cellOf, dirOf, okb, hδ] <;> decide

def clsW (a : Fin 2) : Fin 4 := ⟨1 + a.val, by omega⟩

theorem step_mid {n : Nat} (C : Fin n → Fin 4 → Ent n) (cur : Fin n) (A B : List (Fin 2))
    (a : Fin 2) :
    step (decode C) ⟨cur, A.length + 1, A ++ a :: B⟩ =
      if (C cur (clsW a)).d = 1 ∧ okb (clsW a) (C cur (clsW a)).s1 (C cur (clsW a)).s2
          (C cur (clsW a)).dir = true
      then some ⟨(C cur (clsW a)).q,
        if (C cur (clsW a)).dir = 0 then A.length else A.length + 2,
        A ++ (C cur (clsW a)).s1 :: B⟩ else none := by
  generalize hE : C cur (clsW a) = e
  have hδ : (decode C).δ cur (.work a) = decE e := by simp [decode, clsOf, ← hE, clsW]
  have hr : read (⟨cur, A.length + 1, A ++ a :: B⟩ : Config n) = .work a := DLBAParity.HwDec4.read_mid _ _ _ _
  rcases e with ⟨d, s1, s2, dir, q⟩
  simp only [step, hr, hδ]
  have hle : A.length + 1 ≤ (A ++ a :: B).length := by simp
  rcases fin2 a with rfl | rfl <;>
  rcases fin2 d with rfl | rfl <;> rcases fin2 s1 with rfl | rfl <;> rcases fin2 s2 with rfl | rfl <;>
    rcases fin2 dir with rfl | rfl <;> simp [decE, cellOf, dirOf, okb, clsW, hle] <;> decide

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 4: the WRITE half (SIM update + head move), then back to the src bar.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

/-- Not a marked digit (and a used code). -/
def notMk (x : Sym) : Bool := x.val != 2 && x.val != 3 && x.val != 10 && x.val != 11
/-- Not a src bar (and a used code). -/
def bkOK (x : Sym) : Bool := x.val != 5 && x.val != 7 && x.val != 10 && x.val != 11

/-- The value written on the SIM cell: keep (`w = 0`) or digit `w - 1`. -/
def wv (w : Fin 3) (x : Fin 2) : Fin 2 := if w.val = 0 then x else ⟨w.val - 1, by omega⟩

theorem SW_walk : ∀ (w : Fin 3) (d : Fin 2) (x : Sym), notMk x = true →
    prog.δL (SWf w d) x = .go (SWf w d) x .R := by decide
theorem SW_mdR : ∀ (w : Fin 3) (x : Fin 2), prog.δL (SWf w 1) (md x) = .go MK (dg (wv w x)) .R := by
  decide
theorem SW_mdL : ∀ (w : Fin 3) (x : Fin 2), prog.δL (SWf w 0) (md x) = .go MK (dg (wv w x)) .L := by
  decide
theorem MK_dg : ∀ y : Fin 2, prog.δL MK (dg y) = .go BK (md y) .L := by decide
theorem BK_walk : ∀ x, bkOK x = true → prog.δL BK x = .go BK x .L := by decide
theorem dg_bk : ∀ b : Fin 2, bkOK (dg b) = true := by decide
theorem md_bk : ∀ b : Fin 2, bkOK (md b) = true := by decide

/-- Write and move RIGHT, then walk back left to the src bar `sb`. -/
theorem write_R (w : Fin 3) (x y : Fin 2) (Lsrc Mid U V : List Sym) (sb : Sym)
    (hU : ∀ u ∈ U, notMk u = true) (hUb : ∀ u ∈ U, bkOK u = true)
    (hM : ∀ u ∈ Mid, bkOK u = true) :
    LReach prog ⟨SWf w 1, Lsrc ++ sb :: Mid, U ++ md x :: dg y :: V⟩
      ⟨BK, Lsrc, sb :: Mid ++ U ++ dg (wv w x) :: md y :: V⟩ := by
  have h1 := walkRb (SW_walk w 1) U (Lsrc ++ sb :: Mid) (md x :: dg y :: V) hU
  have h2 := lstepR (P := prog) (ls := Lsrc ++ sb :: Mid ++ U) (rs := dg y :: V) (SW_mdR w x)
  have h3 := lstepL (P := prog) (ls := Lsrc ++ sb :: Mid ++ U) (x := dg (wv w x)) (rs := V) (MK_dg y)
  have h4 := walkLb BK_walk Lsrc (Mid ++ U) (md y :: V) sb (dg (wv w x)) (by
    intro u hu; simp only [List.mem_cons, List.mem_append] at hu
    rcases hu with h | h | h
    · subst h; exact dg_bk _
    · exact hM u h
    · exact hUb u h)
  have := h1.trans (LReach.step_trans h2 (LReach.step_trans h3 (by simpa using h4)))
  simpa using this

/-- Write and move LEFT (onto the digit `y` left of the head), then back to the src bar. The
symbol `z` left of `y` exists (a SIM cell or `#`). -/
theorem write_L (w : Fin 3) (x y : Fin 2) (Lsrc Mid U V : List Sym) (sb z : Sym)
    (hU : ∀ u ∈ U ++ [z], notMk u = true) (hUb : ∀ u ∈ U ++ [z], bkOK u = true)
    (hM : ∀ u ∈ Mid, bkOK u = true) :
    LReach prog ⟨SWf w 0, Lsrc ++ sb :: Mid, U ++ z :: dg y :: md x :: V⟩
      ⟨BK, Lsrc, sb :: Mid ++ U ++ z :: md y :: dg (wv w x) :: V⟩ := by
  have hU' : ∀ u ∈ U ++ [z] ++ [dg y], notMk u = true := by
    intro u hu; simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with h | h
    · exact hU u (by simpa using h)
    · subst h; revert y; decide
  have h1 := walkRb (SW_walk w 0) (U ++ [z] ++ [dg y]) (Lsrc ++ sb :: Mid) (md x :: V) hU'
  have h2 := lstepL (P := prog) (ls := Lsrc ++ sb :: Mid ++ U ++ [z]) (x := dg y) (rs := V) (SW_mdL w x)
  have h3 := lstepL (P := prog) (ls := Lsrc ++ sb :: Mid ++ U) (x := z)
    (rs := dg (wv w x) :: V) (MK_dg y)
  have h4 := walkLb BK_walk Lsrc (Mid ++ U) (md y :: dg (wv w x) :: V) sb z (by
    intro u hu; simp only [List.mem_cons, List.mem_append] at hu
    rcases hu with h | h | h
    · subst h; exact hUb _ (by simp)
    · exact hM u h
    · exact hUb u (by simp [h]))
  have := h1.trans (LReach.step_trans (by simpa using h2) (LReach.step_trans (by simpa using h3)
    (by simpa using h4)))
  simpa using this

end DLBAParity.HwDec6.Loop

/-!
# S6U: the TABLE as rendered from a list of entries with a ptr index `P`, a src index `S`, and
`c` marked digits in the one-hot field of the src entry. Split lemmas and symbol predicates.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

def barS (pt sr : Bool) : Sym :=
  ⟨4 + (if sr then 1 else 0) + (if pt then 2 else 0), by split <;> split <;> omega⟩

theorem barS_ff : barS false false = sB := rfl
theorem barS_ft : barS false true = sBS := rfl
theorem barS_tf : barS true false = sBP := rfl
theorem barS_tt : barS true true = sBB := rfl

/-- One-hot field of `q` with the first `c ≤ q` digits marked. -/
def ohm (n q c : Nat) : List Sym :=
  List.replicate c sM0 ++ List.replicate (q - c) sD0 ++ sD1 :: List.replicate (n - 1 - q) sD0

def edigM {n : Nat} (e : Ent n) (c : Nat) : List Sym :=
  dg e.d :: dg e.s1 :: dg e.s2 :: dg e.dir :: ohm n e.q.val c

def entM {n : Nat} (bar : Sym) (e : Ent n) (c : Nat) : List Sym := bar :: edigM e c

theorem edigM_zero {n : Nat} (e : Ent n) : edigM e 0 = edig e := by
  simp [edigM, edig, ohm, oh]

/-- The table: entry `k` gets bar `barS (k = P) (k = S)` and `c` marks if `k = S`. -/
def tblA {n : Nat} : List (Ent n) → Nat → Nat → Nat → Nat → List Sym
  | [], _, _, _, _ => []
  | e :: es, k, P, S, c =>
    entM (barS (k == P) (k == S)) e (if k = S then c else 0) ++ tblA es (k + 1) P S c

theorem tblA_append {n : Nat} (P S c : Nat) :
    ∀ (es1 es2 : List (Ent n)) (k : Nat),
      tblA (es1 ++ es2) k P S c = tblA es1 k P S c ++ tblA es2 (k + es1.length) P S c
  | [], es2, k => by simp [tblA]
  | e :: es1, es2, k => by
    simp only [List.cons_append, tblA, List.append_assoc, List.length_cons]
    rw [tblA_append P S c es1 es2 (k + 1)]
    have : k + 1 + es1.length = k + (es1.length + 1) := by omega
    rw [this]

theorem tblA_split {n : Nat} (P S c : Nat) (es : List (Ent n)) (k : Nat) (hk : k < es.length) :
    tblA es 0 P S c = tblA (es.take k) 0 P S c ++
      entM (barS (k == P) (k == S)) es[k] (if k = S then c else 0) ++ tblA (es.drop (k + 1)) (k + 1) P S c := by
  have e1 : es = es.take k ++ es[k] :: es.drop (k + 1) := by
    simp
  conv => lhs; rw [e1]
  rw [tblA_append]
  simp only [tblA, List.length_take, Nat.zero_add, Nat.min_eq_left (Nat.le_of_lt hk),
    List.append_assoc]

/-! ## Symbol predicates on table segments -/

/-- Table symbols: digits, marked 0, bars. -/
def isT (x : Sym) : Bool := x.val < 3 || (4 ≤ x.val && x.val < 8)
/-- Not a ptr bar. -/
def noP (x : Sym) : Bool := x.val != 6 && x.val != 7
/-- Not a src bar. -/
def noS (x : Sym) : Bool := x.val != 5 && x.val != 7

theorem ohm_mem (n q c : Nat) : ∀ x ∈ ohm n q c, x = sM0 ∨ x = sD0 ∨ x = sD1 := by
  intro x hx
  simp only [ohm, List.mem_append, List.mem_cons, List.mem_replicate] at hx
  rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem edigM_mem {n : Nat} (e : Ent n) (c : Nat) :
    ∀ x ∈ edigM e c, x = sM0 ∨ ∃ b : Fin 2, x = dg b := by
  intro x hx
  simp only [edigM, List.mem_cons] at hx
  rcases hx with h | h | h | h | h
  · exact Or.inr ⟨_, h⟩
  · exact Or.inr ⟨_, h⟩
  · exact Or.inr ⟨_, h⟩
  · exact Or.inr ⟨_, h⟩
  · rcases ohm_mem _ _ _ x h with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨0, h⟩
    · exact Or.inr ⟨1, h⟩

/-- Every symbol of a table segment is a table symbol; bars carry ptr / src only at `P` / `S`. -/
theorem tblA_mem {n : Nat} (P S c : Nat) :
    ∀ (es : List (Ent n)) (k : Nat) (x : Sym), x ∈ tblA es k P S c →
      x = sM0 ∨ (∃ b : Fin 2, x = dg b) ∨
      ∃ j, k ≤ j ∧ j < k + es.length ∧ x = barS (j == P) (j == S)
  | [], _, _, h => by simp [tblA] at h
  | e :: es, k, x, h => by
    simp only [tblA, entM, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact Or.inr (Or.inr ⟨k, Nat.le_refl _, by simp, h⟩)
    · rcases edigM_mem e _ x h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases tblA_mem P S c es (k + 1) x h with h | h | ⟨j, h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, by omega, by simp; omega, h3⟩)

theorem tblA_pred {n : Nat} (P S c : Nat) (g : Sym → Bool) (es : List (Ent n)) (k : Nat)
    (hM : g sM0 = true) (hD : ∀ b, g (dg b) = true)
    (hB : ∀ j, k ≤ j → j < k + es.length → g (barS (j == P) (j == S)) = true) :
    ∀ x ∈ tblA es k P S c, g x = true := by
  intro x hx
  rcases tblA_mem P S c es k x hx with h | ⟨b, h⟩ | ⟨j, h1, h2, h3⟩
  · subst h; exact hM
  · subst h; exact hD b
  · subst h3; exact hB j h1 h2

end DLBAParity.HwDec6.Loop
