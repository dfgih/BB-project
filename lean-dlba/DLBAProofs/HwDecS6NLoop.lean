import DLBAProofs.HwDecS4Base

/-!
# S6U build: the raw n-loop (a hole walks through the n-block; the body runs n times), generic.
-/
namespace DLBAParity.HwDec6.Raw
open DLBAParity.HwDec4

structure NLSpec {q : Nat} (M : Machine q) (B1 B2 B3 B4 B5 B6 body ex : Fin q) : Prop where
  b1a : M.δ B1 (.work 1) = some (B1, .work 1, .L)
  b1b : M.δ B1 (.work 0) = some (B2, .work 0, .L)
  h2 : H2Spec M B2 B3 B4 B5
  b4a : M.δ B4 (.work 1) = some (B4, .work 1, .R)
  b4b : M.δ B4 (.work 0) = some (B6, .work 0, .R)
  b6a : M.δ B6 (.work 1) = some (B6, .work 1, .R)
  b6b : M.δ B6 (.work 0) = some (body, .work 0, .L)
  b5a : M.δ B5 (.work 1) = some (B5, .work 1, .R)
  b5b : M.δ B5 (.work 0) = some (ex, .work 0, .L)

section nl
variable {q : Nat} {M : Machine q} {B1 B2 B3 B4 B5 B6 body ex : Fin q}

/-- Walk right over `1^r` and the first `1` of `L`, back onto it on reading the `0`. -/
theorem toLbit {S S' : Fin q} (ha : M.δ S (.work 1) = some (S, .work 1, .R))
    (hb : M.δ S (.work 0) = some (S', .work 0, .L)) (X : List (Fin 2)) (r : Nat) (T' : List (Fin 2)) :
    Reach M ⟨S, X.length + 1, X ++ List.replicate r 1 ++ 1 :: 0 :: T'⟩
      ⟨S', (X ++ List.replicate r 1).length + 1, X ++ List.replicate r 1 ++ 1 :: 0 :: T'⟩ := by
  have w := walkR M ha (r + 1) X (0 :: T')
  have s := stepL M (X ++ List.replicate (r + 1) 1) T' hb
  refine (Reach.cast w rfl (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans (Reach.cast (Reach.of_step s) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]))

theorem nloop (h : NLSpec M B1 B2 B3 B4 B5 B6 body ex) (n : Nat) (hn : 1 ≤ n) (rem : Nat → Nat)
    (T : Nat → List (Fin 2)) (hT : ∀ j, ∃ T', T j = 1 :: 0 :: T')
    (hbody : ∀ j, j < n → ∀ Y : List (Fin 2),
      Reach M ⟨body, (Y ++ 0 :: List.replicate (rem j) 1).length + 1, Y ++ 0 :: List.replicate (rem j) 1 ++ T j⟩
        ⟨B1, (Y ++ 0 :: List.replicate (rem (j + 1)) 1).length, Y ++ 0 :: List.replicate (rem (j + 1)) 1 ++ T (j + 1)⟩) :
    ∀ k j, j + k = n →
      Reach M ⟨B1, (hY n j ++ 0 :: List.replicate (rem j) 1).length, hY n j ++ 0 :: List.replicate (rem j) 1 ++ T j⟩
        ⟨ex, (List.replicate n 1 ++ 0 :: List.replicate (rem n) 1).length + 1,
          List.replicate n 1 ++ 0 :: List.replicate (rem n) 1 ++ T n⟩
  | k, j, hjk => by
    have w := walkL M h.b1a (rem j) (hY n j ++ [0]) (T j)
    have s := stepL M (hY n j) (List.replicate (rem j) 1 ++ T j) h.b1b
    have pre : Reach M ⟨B1, (hY n j ++ 0 :: List.replicate (rem j) 1).length, hY n j ++ 0 :: List.replicate (rem j) 1 ++ T j⟩
        ⟨B2, (hY n j).length, hY n j ++ 0 :: (List.replicate (rem j) 1 ++ T j)⟩ :=
      (Reach.cast w (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans (Reach.cast (Reach.of_step s) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]))
    obtain ⟨hlt, heq⟩ := hole_step2 h.h2 n j hn (by omega) (List.replicate (rem j) 1 ++ T j)
    obtain ⟨T', hT'⟩ := hT j
    by_cases hj : j < n
    · have a1 := hlt hj
      have w2 := walkR M h.b4a (n - j - 1) (List.replicate j 1 ++ [0]) (0 :: (List.replicate (rem j) 1 ++ T j))
      have s2 := stepR M (List.replicate j 1 ++ [0] ++ List.replicate (n - j - 1) 1) (List.replicate (rem j) 1 ++ T j) h.b4b
      have w3 := toLbit h.b6a h.b6b (List.replicate j 1 ++ [0] ++ List.replicate (n - j - 1) 1 ++ [0]) (rem j) T'
      have bd := hbody j hj (hY n (j + 1))
      have ih := nloop h n hn rem T hT hbody (k - 1) (j + 1) (by omega)
      have eY : hY n (j + 1) = List.replicate j 1 ++ 0 :: List.replicate (n - j - 1) 1 := by
        simp [hY]; omega
      refine pre.trans (a1.trans ?_)
      refine (Reach.cast w2 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
      refine (Reach.cast (Reach.of_step s2) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
      rw [eY] at bd ih
      rw [hT'] at bd
      refine (Reach.cast w3 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by simp [hT']) rfl rfl).trans ?_
      refine (Reach.cast bd (by simp <;> omega) (by simp) rfl rfl).trans ?_
      exact ih
    · have hjn : j = n := by omega
      have a1 := heq hjn
      have w3 := toLbit h.b5a h.b5b (List.replicate n 1 ++ [0]) (rem j) T'
      subst hjn
      refine pre.trans (a1.trans ?_)
      rw [hT']
      refine Reach.cast w3 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by simp) (by simp <;> omega) (by simp)

end nl
end DLBAParity.HwDec6.Raw

/-!
# S6U: finite encodings of structured state types into `Fin q` (core Lean, no Fintype).
An `Enc α` is an injection `α → Fin size` with a left inverse. Combinators: `Fin`, product, sum,
and transport along a retraction. Used to give the compiled raw machine a structured state type.
-/
namespace DLBAParity.HwDec6

structure Enc (α : Type) where
  size : Nat
  enc : α → Fin size
  dec : Fin size → α
  dec_enc : ∀ x, dec (enc x) = x

def Enc.fin (n : Nat) : Enc (Fin n) := ⟨n, id, id, fun _ => rfl⟩

theorem prod_lt {na nb a b : Nat} (ha : a < na) (hb : b < nb) : nb * a + b < na * nb := by
  have h1 : nb * a + b < nb * (a + 1) := by rw [Nat.mul_succ]; omega
  have h2 : nb * (a + 1) ≤ nb * na := Nat.mul_le_mul_left nb ha
  rw [Nat.mul_comm na nb]; omega

def Enc.prod {α β : Type} (ea : Enc α) (eb : Enc β) : Enc (α × β) where
  size := ea.size * eb.size
  enc x := ⟨eb.size * (ea.enc x.1).val + (eb.enc x.2).val, prod_lt (ea.enc x.1).isLt (eb.enc x.2).isLt⟩
  dec i :=
    have hb : 0 < eb.size := Nat.pos_of_ne_zero (fun h => by
      have := i.isLt; simp [h] at this)
    (ea.dec ⟨i.val / eb.size, (Nat.div_lt_iff_lt_mul hb).2 i.isLt⟩,
     eb.dec ⟨i.val % eb.size, Nat.mod_lt _ hb⟩)
  dec_enc x := by
    obtain ⟨a, b⟩ := x
    have hb : 0 < eb.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (eb.enc b).isLt
    have e1 : (eb.size * (ea.enc a).val + (eb.enc b).val) / eb.size = (ea.enc a).val := by
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt (eb.enc b).isLt, Nat.add_zero]
    have e2 : (eb.size * (ea.enc a).val + (eb.enc b).val) % eb.size = (eb.enc b).val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (eb.enc b).isLt]
    simp only [e1, e2, Fin.eta, ea.dec_enc, eb.dec_enc]

def Enc.sum {α β : Type} (ea : Enc α) (eb : Enc β) : Enc (α ⊕ β) where
  size := ea.size + eb.size
  enc
    | .inl a => ⟨(ea.enc a).val, by have := (ea.enc a).isLt; omega⟩
    | .inr b => ⟨ea.size + (eb.enc b).val, by have := (eb.enc b).isLt; omega⟩
  dec i := if h : i.val < ea.size then .inl (ea.dec ⟨i.val, h⟩)
    else .inr (eb.dec ⟨i.val - ea.size, by have := i.isLt; omega⟩)
  dec_enc x := by
    cases x with
    | inl a => simp [(ea.enc a).isLt, ea.dec_enc]
    | inr b =>
      have : ¬ ea.size + (eb.enc b).val < ea.size := by omega
      simp [this, eb.dec_enc]

/-- Transport along a retraction `g ∘ f = id`. -/
def Enc.map {α β : Type} (e : Enc β) (f : α → β) (g : β → α) (h : ∀ x, g (f x) = x) : Enc α :=
  ⟨e.size, fun x => e.enc (f x), fun i => g (e.dec i), fun x => by simp [e.dec_enc, h]⟩

theorem Enc.sum_inl_val {α β : Type} (ea : Enc α) (eb : Enc β) (a : α) :
    ((Enc.sum ea eb).enc (.inl a)).val = (ea.enc a).val := rfl

end DLBAParity.HwDec6

/-!
# S6U milestone 1a: compiling a LOGICAL machine (4-bit symbols) into a raw DLBA, generically.

A *program* `P : Prog p m` has `p` logical states acting on 4-bit symbols (`Sym = Fin 16`,
written most significant bit first) and `m` raw states acting on raw cells. A logical action is
`halt`, `go s' b d` (write `b`, move one SYMBOL in direction `d`), or `exit r b` (write `b`, step
one raw cell left of the symbol, continue in raw state `r`). Raw entries may target a logical
state (`Sum.inl s`): the head must then be on the first bit of a symbol.

`comp P : Machine (encSt p m).size` is the compiled raw machine. The theorems `lgoR`, `lgoL`,
`lexit` are the generic gadget lemmas: ONE proof for every logical entry. Raw state 0 is encoded
as `Fin` index 0 (`ix_raw0`), so a raw start state can be the machine's state 0.
-/
namespace DLBAParity.HwDec6
open DLBAParity.HwDec4

abbrev Sym := Fin 16

def bit (x : Sym) (k : Nat) : Fin 2 := ⟨x.val / 2 ^ k % 2, Nat.mod_lt _ (by decide)⟩

def ofBits (a1 a2 a3 a4 : Fin 2) : Sym :=
  ⟨8 * a1.val + 4 * a2.val + 2 * a3.val + a4.val, by
    have := a1.isLt; have := a2.isLt; have := a3.isLt; have := a4.isLt; omega⟩

theorem ofBits_bit : ∀ x : Sym, ofBits (bit x 3) (bit x 2) (bit x 1) (bit x 0) = x := by decide

/-- The raw code of a symbol, most significant bit first. -/
def cd (x : Sym) : List (Fin 2) := [bit x 3, bit x 2, bit x 1, bit x 0]

/-- Raw encoding of a list of symbols. -/
def encS : List Sym → List (Fin 2)
  | [] => []
  | x :: xs => cd x ++ encS xs

@[simp] theorem cd_length (x : Sym) : (cd x).length = 4 := rfl

@[simp] theorem encS_nil : encS [] = [] := rfl

@[simp] theorem encS_cons (x : Sym) (xs : List Sym) : encS (x :: xs) = cd x ++ encS xs := rfl

@[simp] theorem encS_length : ∀ xs : List Sym, (encS xs).length = 4 * xs.length
  | [] => rfl
  | x :: xs => by simp [encS_length xs]; omega

@[simp] theorem encS_append : ∀ xs ys : List Sym, encS (xs ++ ys) = encS xs ++ encS ys
  | [], _ => rfl
  | x :: xs, ys => by simp [encS_append xs ys]

theorem cd_inj {x y : Sym} (h : cd x = cd y) : x = y := by
  have := congrArg (fun l => ofBits (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0)) h
  simpa [cd, ofBits_bit] using this

inductive LAct (p m : Nat)
  | halt
  | go (s : Fin p) (b : Sym) (d : Dir)
  | exit (r : Fin m) (b : Sym)

structure Prog (p m : Nat) where
  δL : Fin p → Sym → LAct p m
  δR : Fin m → Cell → Option ((Fin p ⊕ Fin m) × Cell × Dir)

/-- What the write-back states remember: the next logical state and direction, or the exit. -/
inductive Kont (p m : Nat)
  | R (s : Fin p)
  | L (s : Fin p)
  | X (r : Fin m)

/-- Raw states of the compiled machine. -/
inductive St (p m : Nat)
  | raw (r : Fin m)
  | g0 (s : Fin p)
  | g1 (s : Fin p) (a1 : Fin 2)
  | g2 (s : Fin p) (a1 a2 : Fin 2)
  | g3 (s : Fin p) (a1 a2 a3 : Fin 2)
  | w3 (k : Kont p m) (b1 b2 b3 : Fin 2)
  | w2 (k : Kont p m) (b1 b2 : Fin 2)
  | w1 (k : Kont p m) (b1 : Fin 2)
  | mr (s : Fin p) (j : Fin 3)
  | ml (s : Fin p) (j : Fin 3)

def Kont.toS {p m : Nat} : Kont p m → Fin p ⊕ (Fin p ⊕ Fin m)
  | .R s => .inl s | .L s => .inr (.inl s) | .X r => .inr (.inr r)
def Kont.ofS {p m : Nat} : Fin p ⊕ (Fin p ⊕ Fin m) → Kont p m
  | .inl s => .R s | .inr (.inl s) => .L s | .inr (.inr r) => .X r

def encK (p m : Nat) : Enc (Kont p m) :=
  Enc.map (Enc.sum (Enc.fin p) (Enc.sum (Enc.fin p) (Enc.fin m))) Kont.toS Kont.ofS
    (fun x => by cases x <;> rfl)

abbrev B2 := Fin 2
abbrev StS (p m : Nat) :=
  Fin m ⊕ (Fin p ⊕ ((Fin p × B2) ⊕ ((Fin p × (B2 × B2)) ⊕ ((Fin p × (B2 × (B2 × B2))) ⊕
  ((Kont p m × (B2 × (B2 × B2))) ⊕ ((Kont p m × (B2 × B2)) ⊕ ((Kont p m × B2) ⊕
  ((Fin p × Fin 3) ⊕ (Fin p × Fin 3)))))))))

def St.toS {p m : Nat} : St p m → StS p m
  | .raw r => .inl r
  | .g0 s => .inr (.inl s)
  | .g1 s a => .inr (.inr (.inl (s, a)))
  | .g2 s a b => .inr (.inr (.inr (.inl (s, a, b))))
  | .g3 s a b c => .inr (.inr (.inr (.inr (.inl (s, a, b, c)))))
  | .w3 k a b c => .inr (.inr (.inr (.inr (.inr (.inl (k, a, b, c))))))
  | .w2 k a b => .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, a, b)))))))
  | .w1 k a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, a))))))))
  | .mr s j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, j)))))))))
  | .ml s j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, j)))))))))

def St.ofS {p m : Nat} : StS p m → St p m
  | .inl r => .raw r
  | .inr (.inl s) => .g0 s
  | .inr (.inr (.inl (s, a))) => .g1 s a
  | .inr (.inr (.inr (.inl (s, a, b)))) => .g2 s a b
  | .inr (.inr (.inr (.inr (.inl (s, a, b, c))))) => .g3 s a b c
  | .inr (.inr (.inr (.inr (.inr (.inl (k, a, b, c)))))) => .w3 k a b c
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, a, b))))))) => .w2 k a b
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k, a)))))))) => .w1 k a
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, j))))))))) => .mr s j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, j))))))))) => .ml s j

def encSt (p m : Nat) : Enc (St p m) :=
  let F := Enc.fin 2
  let K := encK p m
  Enc.map (Enc.sum (Enc.fin m) (Enc.sum (Enc.fin p) (Enc.sum ((Enc.fin p).prod F)
    (Enc.sum ((Enc.fin p).prod (F.prod F)) (Enc.sum ((Enc.fin p).prod (F.prod (F.prod F)))
    (Enc.sum (K.prod (F.prod (F.prod F))) (Enc.sum (K.prod (F.prod F)) (Enc.sum (K.prod F)
    (Enc.sum ((Enc.fin p).prod (Enc.fin 3)) ((Enc.fin p).prod (Enc.fin 3)))))))))))
    St.toS St.ofS (fun x => by cases x <;> rfl)

/-- Index of a structured raw state. -/
abbrev ix {p m : Nat} (x : St p m) : Fin (encSt p m).size := (encSt p m).enc x

theorem ix_raw0 {p m : Nat} (h : 0 < m) : (ix (St.raw (p := p) (m := m) ⟨0, h⟩)).val = 0 := rfl

def tgt {p m : Nat} : Fin p ⊕ Fin m → St p m
  | .inl s => .g0 s
  | .inr r => .raw r

def mrNext {p m : Nat} (s : Fin p) (j : Fin 3) : St p m :=
  if h : j.val < 2 then .mr s ⟨j.val + 1, by omega⟩ else .g0 s
def mlNext {p m : Nat} (s : Fin p) (j : Fin 3) : St p m :=
  if h : j.val < 2 then .ml s ⟨j.val + 1, by omega⟩ else .g0 s

/-- The raw transition function on structured states. -/
def rawδ {p m : Nat} (P : Prog p m) : St p m → Cell → Option (St p m × Cell × Dir)
  | .raw r, c => (P.δR r c).map fun t => (tgt t.1, t.2.1, t.2.2)
  | .g0 s, .work a => some (.g1 s a, .work a, .R)
  | .g1 s a1, .work a => some (.g2 s a1 a, .work a, .R)
  | .g2 s a1 a2, .work a => some (.g3 s a1 a2 a, .work a, .R)
  | .g3 s a1 a2 a3, .work a =>
    match P.δL s (ofBits a1 a2 a3 a) with
    | .halt => none
    | .go s' b .R => some (.w3 (.R s') (bit b 3) (bit b 2) (bit b 1), .work (bit b 0), .L)
    | .go s' b .L => some (.w3 (.L s') (bit b 3) (bit b 2) (bit b 1), .work (bit b 0), .L)
    | .exit r b => some (.w3 (.X r) (bit b 3) (bit b 2) (bit b 1), .work (bit b 0), .L)
  | .w3 k b1 b2 b3, .work _ => some (.w2 k b1 b2, .work b3, .L)
  | .w2 k b1 b2, .work _ => some (.w1 k b1, .work b2, .L)
  | .w1 (.R s) b1, .work _ => some (.mr s 0, .work b1, .R)
  | .w1 (.L s) b1, .work _ => some (.ml s 0, .work b1, .L)
  | .w1 (.X r) b1, .work _ => some (.raw r, .work b1, .L)
  | .mr s j, .work a => some (mrNext s j, .work a, .R)
  | .ml s j, .work a => some (mlNext s j, .work a, .L)
  | _, _ => none

/-- The compiled raw machine. -/
def comp {p m : Nat} (P : Prog p m) : Machine (encSt p m).size :=
  ⟨fun i c => (rawδ P ((encSt p m).dec i) c).map fun x => (ix x.1, x.2.1, x.2.2)⟩

theorem comp_δ {p m : Nat} (P : Prog p m) (x : St p m) (c : Cell) :
    (comp P).δ (ix x) c = (rawδ P x c).map fun y => (ix y.1, y.2.1, y.2.2) := by
  simp only [comp, ix, (encSt p m).dec_enc]

/-- A raw-part entry of the compiled machine. -/
theorem comp_raw {p m : Nat} (P : Prog p m) {r : Fin m} {c c' : Cell} {t : Fin p ⊕ Fin m} {d : Dir}
    (h : P.δR r c = some (t, c', d)) : (comp P).δ (ix (.raw r)) c = some (ix (tgt t), c', d) := by
  rw [comp_δ]; simp [rawδ, h]

theorem comp_raw_none {p m : Nat} (P : Prog p m) {r : Fin m} {c : Cell}
    (h : P.δR r c = none) : (comp P).δ (ix (.raw r)) c = none := by
  rw [comp_δ]; simp [rawδ, h]

theorem cR {p m : Nat} {P : Prog p m} {x y : St p m} {a b : Fin 2}
    (h : rawδ P x (.work a) = some (y, .work b, .R)) :
    (comp P).δ (ix x) (.work a) = some (ix y, .work b, .R) := by rw [comp_δ, h]; rfl

theorem cL {p m : Nat} {P : Prog p m} {x y : St p m} {a b : Fin 2}
    (h : rawδ P x (.work a) = some (y, .work b, .L)) :
    (comp P).δ (ix x) (.work a) = some (ix y, .work b, .L) := by rw [comp_δ, h]; rfl

/-- The common part of every logical step: read the 4 bits of `a`, write the 4 bits of `b` back
(right to left), finish in the write state `w1 k` on the first bit, which then holds `bit b 3`. -/
theorem gad_core {p m : Nat} {P : Prog p m} {s : Fin p} {a b : Sym} {k : Kont p m}
    (hk : rawδ P (.g3 s (bit a 3) (bit a 2) (bit a 1)) (.work (bit a 0)) =
      some (.w3 k (bit b 3) (bit b 2) (bit b 1), .work (bit b 0), .L))
    (A B : List (Fin 2)) :
    Reach (comp P) ⟨ix (.g0 s), A.length + 1, A ++ cd a ++ B⟩
      ⟨ix (.w1 k (bit b 3)), A.length + 1, A ++ bit a 3 :: bit b 2 :: bit b 1 :: bit b 0 :: B⟩ := by
  simp only [cd]
  have h1 := stepR (comp P) A (bit a 2 :: bit a 1 :: bit a 0 :: B)
    (cR (P := P) (x := .g0 s) (y := .g1 s (bit a 3)) rfl)
  have h2 := stepR (comp P) (A ++ [bit a 3]) (bit a 1 :: bit a 0 :: B)
    (cR (P := P) (x := .g1 s (bit a 3)) (y := .g2 s (bit a 3) (bit a 2)) rfl)
  have h3 := stepR (comp P) (A ++ [bit a 3, bit a 2]) (bit a 0 :: B)
    (cR (P := P) (x := .g2 s (bit a 3) (bit a 2)) (y := .g3 s (bit a 3) (bit a 2) (bit a 1)) rfl)
  have h4 := stepL (comp P) (A ++ [bit a 3, bit a 2, bit a 1]) B (cL hk)
  have h5 := stepL (comp P) (A ++ [bit a 3, bit a 2]) (bit b 0 :: B)
    (cL (P := P) (x := .w3 k (bit b 3) (bit b 2) (bit b 1)) (y := .w2 k (bit b 3) (bit b 2))
      (a := bit a 1) rfl)
  have h6 := stepL (comp P) (A ++ [bit a 3]) (bit b 1 :: bit b 0 :: B)
    (cL (P := P) (x := .w2 k (bit b 3) (bit b 2)) (y := .w1 k (bit b 3)) (a := bit a 2) rfl)
  simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
    List.cons_append, List.nil_append, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 ⊢
  exact Reach.step_trans h1 (Reach.step_trans h2 (Reach.step_trans h3 (Reach.step_trans h4
    (Reach.step_trans h5 (Reach.of_step h6)))))

theorem g3_goR {p m : Nat} {P : Prog p m} {s s' : Fin p} {a b : Sym}
    (h : P.δL s a = .go s' b .R) :
    rawδ P (.g3 s (bit a 3) (bit a 2) (bit a 1)) (.work (bit a 0)) =
      some (.w3 (.R s') (bit b 3) (bit b 2) (bit b 1), .work (bit b 0), .L) := by
  simp only [rawδ, ofBits_bit, h]

theorem g3_goL {p m : Nat} {P : Prog p m} {s s' : Fin p} {a b : Sym}
    (h : P.δL s a = .go s' b .L) :
    rawδ P (.g3 s (bit a 3) (bit a 2) (bit a 1)) (.work (bit a 0)) =
      some (.w3 (.L s') (bit b 3) (bit b 2) (bit b 1), .work (bit b 0), .L) := by
  simp only [rawδ, ofBits_bit, h]

/-- **Logical step right** (10 raw steps). -/
theorem lgoR {p m : Nat} {P : Prog p m} {s s' : Fin p} {a b : Sym}
    (h : P.δL s a = .go s' b .R) (A B : List (Fin 2)) :
    Reach (comp P) ⟨ix (.g0 s), A.length + 1, A ++ cd a ++ B⟩
      ⟨ix (.g0 s'), A.length + 5, A ++ cd b ++ B⟩ := by
  have h0 := gad_core (g3_goR h) A B
  have h7 := stepR (comp P) A (bit b 2 :: bit b 1 :: bit b 0 :: B)
    (cR (P := P) (x := .w1 (.R s') (bit b 3)) (y := .mr s' 0) (a := bit a 3) rfl)
  have h8 := stepR (comp P) (A ++ [bit b 3]) (bit b 1 :: bit b 0 :: B)
    (cR (P := P) (x := .mr s' 0) (y := .mr s' 1) (a := bit b 2) (b := bit b 2) rfl)
  have h9 := stepR (comp P) (A ++ [bit b 3, bit b 2]) (bit b 0 :: B)
    (cR (P := P) (x := .mr s' 1) (y := .mr s' 2) (a := bit b 1) (b := bit b 1) rfl)
  have h10 := stepR (comp P) (A ++ [bit b 3, bit b 2, bit b 1]) B
    (cR (P := P) (x := .mr s' 2) (y := .g0 s') (a := bit b 0) (b := bit b 0) rfl)
  simp only [cd, List.length_append, List.length_cons, List.length_nil, List.append_assoc,
    List.cons_append, List.nil_append, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at h0 h7 h8 h9 h10 ⊢
  exact h0.trans (Reach.step_trans h7 (Reach.step_trans h8 (Reach.step_trans h9 (Reach.of_step h10))))

/-- **Logical step left** (11 raw steps): the head ends on the first bit of the symbol `c` to the left. -/
theorem lgoL {p m : Nat} {P : Prog p m} {s s' : Fin p} {a b c : Sym}
    (h : P.δL s a = .go s' b .L) (A B : List (Fin 2)) :
    Reach (comp P) ⟨ix (.g0 s), A.length + 5, A ++ cd c ++ cd a ++ B⟩
      ⟨ix (.g0 s'), A.length + 1, A ++ cd c ++ cd b ++ B⟩ := by
  have h0 := gad_core (g3_goL h) (A ++ cd c) B
  have h7 := stepL (comp P) (A ++ [bit c 3, bit c 2, bit c 1, bit c 0]) (bit b 2 :: bit b 1 :: bit b 0 :: B)
    (cL (P := P) (x := .w1 (.L s') (bit b 3)) (y := .ml s' 0) (a := bit a 3) rfl)
  have h8 := stepL (comp P) (A ++ [bit c 3, bit c 2, bit c 1]) (bit b 3 :: bit b 2 :: bit b 1 :: bit b 0 :: B)
    (cL (P := P) (x := .ml s' 0) (y := .ml s' 1) (a := bit c 0) (b := bit c 0) rfl)
  have h9 := stepL (comp P) (A ++ [bit c 3, bit c 2]) (bit c 0 :: bit b 3 :: bit b 2 :: bit b 1 :: bit b 0 :: B)
    (cL (P := P) (x := .ml s' 1) (y := .ml s' 2) (a := bit c 1) (b := bit c 1) rfl)
  have h10 := stepL (comp P) (A ++ [bit c 3]) (bit c 1 :: bit c 0 :: bit b 3 :: bit b 2 :: bit b 1 :: bit b 0 :: B)
    (cL (P := P) (x := .ml s' 2) (y := .g0 s') (a := bit c 2) (b := bit c 2) rfl)
  simp only [cd, List.length_append, List.length_cons, List.length_nil, List.append_assoc,
    List.cons_append, List.nil_append, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at h0 h7 h8 h9 h10 ⊢
  exact h0.trans (Reach.step_trans h7 (Reach.step_trans h8 (Reach.step_trans h9 (Reach.of_step h10))))

/-- **Exit** to the raw part (7 raw steps): the head ends on the raw cell left of the symbol. -/
theorem lexit {p m : Nat} {P : Prog p m} {s : Fin p} {r : Fin m} {a b : Sym}
    (h : P.δL s a = .exit r b) (A B : List (Fin 2)) :
    Reach (comp P) ⟨ix (.g0 s), A.length + 1, A ++ cd a ++ B⟩
      ⟨ix (.raw r), A.length, A ++ cd b ++ B⟩ := by
  have hk : rawδ P (.g3 s (bit a 3) (bit a 2) (bit a 1)) (.work (bit a 0)) =
      some (.w3 (.X r) (bit b 3) (bit b 2) (bit b 1), .work (bit b 0), .L) := by
    simp only [rawδ, ofBits_bit, h]
  have h0 := gad_core hk A B
  have h7 := stepL (comp P) A (bit b 2 :: bit b 1 :: bit b 0 :: B)
    (cL (P := P) (x := .w1 (.X r) (bit b 3)) (y := .raw r) (a := bit a 3) rfl)
  simp only [cd, List.length_append, List.length_cons, List.length_nil, List.append_assoc,
    List.cons_append, List.nil_append, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at h0 h7 ⊢
  exact h0.trans (Reach.of_step h7)

end DLBAParity.HwDec6

/-!
# S6U milestone 1b: the LOGICAL semantics and its compilation theorem.

A logical configuration `⟨s, ls, rs⟩`: logical state `s`, the symbols `ls` left of the head, and
`rs` = the symbol under the head followed by the rest. It sits on the raw tape `A ++ encS ls ++
encS rs`, head on the first bit of the head symbol (`emb`). `lstep` moves one symbol; `LReach`
is its reflexive-transitive closure. **`LReach.comp`**: every logical run is a raw run of `comp P`,
for every raw prefix `A`. `lexitC`: leaving the region to the raw part.
-/
namespace DLBAParity.HwDec6
open DLBAParity.HwDec4

structure LConf (p : Nat) where
  s : Fin p
  ls : List Sym
  rs : List Sym

/-- One logical step (`none`: halt, an exit, or a move off the symbol list). -/
def lstep {p m : Nat} (P : Prog p m) (c : LConf p) : Option (LConf p) :=
  match c.rs with
  | [] => none
  | a :: rs' =>
    match P.δL c.s a with
    | .go s' b .R => some ⟨s', c.ls ++ [b], rs'⟩
    | .go s' b .L =>
      match c.ls.reverse with
      | [] => none
      | x :: lr => some ⟨s', lr.reverse, x :: b :: rs'⟩
    | _ => none

def lrun {p m : Nat} (P : Prog p m) : Nat → LConf p → Option (LConf p)
  | 0, c => some c
  | k + 1, c => (lstep P c).bind (lrun P k)

def LReach {p m : Nat} (P : Prog p m) (c c' : LConf p) : Prop := ∃ k, lrun P k c = some c'

/-- The raw configuration of a logical one, over the raw prefix `A`. -/
def emb {p m : Nat} (A : List (Fin 2)) (c : LConf p) : Config (encSt p m).size :=
  ⟨ix (.g0 c.s), A.length + 4 * c.ls.length + 1, A ++ encS c.ls ++ encS c.rs⟩

theorem LReach.refl {p m : Nat} (P : Prog p m) (c : LConf p) : LReach P c c := ⟨0, rfl⟩

theorem lrun_add {p m : Nat} (P : Prog p m) (a b : Nat) (c : LConf p) :
    lrun P (a + b) c = (lrun P a c).bind (lrun P b) := by
  induction a generalizing c with
  | zero => simp [lrun]
  | succ a ih =>
    rw [Nat.add_right_comm]
    show (lstep P c).bind (lrun P (a + b)) = ((lstep P c).bind (lrun P a)).bind (lrun P b)
    cases lstep P c with
    | none => rfl
    | some c' => exact ih c'

theorem LReach.trans {p m : Nat} {P : Prog p m} {a b c : LConf p}
    (h1 : LReach P a b) (h2 : LReach P b c) : LReach P a c := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨l, hl⟩ := h2
  exact ⟨k + l, by rw [lrun_add, hk, Option.bind_some, hl]⟩

theorem LReach.of_step {p m : Nat} {P : Prog p m} {a b : LConf p} (h : lstep P a = some b) :
    LReach P a b := ⟨1, by show (lstep P a).bind (lrun P 0) = some b; rw [h]; rfl⟩

theorem LReach.step_trans {p m : Nat} {P : Prog p m} {a b c : LConf p}
    (h : lstep P a = some b) (h2 : LReach P b c) : LReach P a c := (LReach.of_step h).trans h2

/-- **One logical step is a raw run.** -/
theorem lstep_comp {p m : Nat} {P : Prog p m} {c c' : LConf p} (h : lstep P c = some c')
    (A : List (Fin 2)) : Reach (comp P) (emb A c) (emb A c') := by
  obtain ⟨s, ls, rs⟩ := c
  cases rs with
  | nil => simp [lstep] at h
  | cons a rs' =>
    simp only [lstep] at h
    split at h
    · -- right
      rename_i s' b hδ
      cases h
      have := lgoR hδ (A ++ encS ls) (encS rs')
      refine Reach.cast this ?_ ?_ ?_ ?_ <;> simp [emb] <;> omega
    · -- left
      rename_i s' b hδ
      split at h
      · simp at h
      · rename_i x lr hrev
        cases h
        have hls : ls = lr.reverse ++ [x] := by
          have := congrArg List.reverse hrev; simpa using this
        subst hls
        have := lgoL (c := x) hδ (A ++ encS lr.reverse) (encS rs')
        refine Reach.cast this ?_ ?_ ?_ ?_ <;> simp [emb] <;> omega
    · simp at h

/-- **The compilation theorem**: a logical run is a raw run of the compiled machine. -/
theorem LReach.comp {p m : Nat} {P : Prog p m} {c c' : LConf p} (h : LReach P c c')
    (A : List (Fin 2)) : Reach (comp P) (emb A c) (emb A c') := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing c with
  | zero => cases hk; exact Reach.refl _ _
  | succ k ih =>
    simp only [lrun] at hk
    cases hs : lstep P c with
    | none => rw [hs] at hk; simp at hk
    | some c1 =>
      rw [hs, Option.bind_some] at hk
      exact (lstep_comp hs A).trans (ih hk)

/-- **Exit** from the logical region into the raw state `r`. -/
theorem lexitC {p m : Nat} {P : Prog p m} {s : Fin p} {r : Fin m} {a b : Sym} {ls rs : List Sym}
    (h : P.δL s a = .exit r b) (A : List (Fin 2)) :
    Reach (comp P) (emb A ⟨s, ls, a :: rs⟩)
      ⟨ix (.raw r), A.length + 4 * ls.length, A ++ encS ls ++ encS (b :: rs)⟩ := by
  have := lexit h (A ++ encS ls) (encS rs)
  refine Reach.cast this ?_ ?_ ?_ ?_ <;> simp [emb]

/-! ## The logical walk library -/

/-- Walk right over `ys` (every symbol rewritten by `f`, state kept). -/
theorem lwalkR {p m : Nat} {P : Prog p m} {s : Fin p} {f : Sym → Sym} :
    ∀ (ys ls rs : List Sym), (∀ y ∈ ys, P.δL s y = .go s (f y) .R) →
      LReach P ⟨s, ls, ys ++ rs⟩ ⟨s, ls ++ ys.map f, rs⟩
  | [], ls, rs, _ => by simpa using LReach.refl P _
  | y :: ys, ls, rs, h => by
    have h1 : lstep P ⟨s, ls, y :: ys ++ rs⟩ = some ⟨s, ls ++ [f y], ys ++ rs⟩ := by
      simp [lstep, h y (by simp)]
    have h2 := lwalkR ys (ls ++ [f y]) rs (fun z hz => h z (by simp [hz]))
    simpa using LReach.step_trans h1 h2

/-- A single logical step left. -/
theorem lstepL {p m : Nat} {P : Prog p m} {s s' : Fin p} {a b x : Sym} {ls rs : List Sym}
    (h : P.δL s a = .go s' b .L) :
    lstep P ⟨s, ls ++ [x], a :: rs⟩ = some ⟨s', ls, x :: b :: rs⟩ := by
  simp [lstep, h]

/-- A single logical step right. -/
theorem lstepR {p m : Nat} {P : Prog p m} {s s' : Fin p} {a b : Sym} {ls rs : List Sym}
    (h : P.δL s a = .go s' b .R) :
    lstep P ⟨s, ls, a :: rs⟩ = some ⟨s', ls ++ [b], rs⟩ := by
  simp [lstep, h]

/-- Walk left: the head starts on `y`, with the block `zs.reverse` and then `x` to its left; it
ends on `x`, every symbol of the block (and `y`) rewritten by `f`. -/
theorem lwalkL {p m : Nat} {P : Prog p m} {s : Fin p} {f : Sym → Sym} (ls : List Sym) (x : Sym) :
    ∀ (zs rs : List Sym) (y : Sym), (∀ w ∈ y :: zs, P.δL s w = .go s (f w) .L) →
      LReach P ⟨s, ls ++ x :: zs.reverse, y :: rs⟩ ⟨s, ls, x :: (zs.reverse ++ [y]).map f ++ rs⟩
  | [], rs, y, h => by
    have := lstepL (ls := ls) (x := x) (rs := rs) (h y (by simp))
    simpa using LReach.of_step this
  | z :: zs, rs, y, h => by
    have h1 := lstepL (ls := ls ++ x :: zs.reverse) (x := z) (rs := rs) (h y (by simp))
    have h2 := lwalkL ls x zs (f y :: rs) z (fun w hw => h w (by simp at hw ⊢; rcases hw with hw | hw <;> simp [hw]))
    simpa using LReach.step_trans (by simpa using h1) h2

end DLBAParity.HwDec6
