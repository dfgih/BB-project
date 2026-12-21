import CutPath
namespace BB.Cut.Route
open Dyck (Forest enc)

/- The first unpaid open encountered on a leftward scan fixes the prefix
   retained by a child step. Scan input is the reversal of the word. -/
def skip : W → W
  | [] => []
  | true::v => skip v
  | false::v => v.reverse
def scan : W → Nat → Option W
  | [],_ => none
  | false::v,n => scan v (n+1)
  | true::v,0 => some (skip v)
  | true::v,n+1 => scan v n

theorem revOne (x : Bool) : [x].reverse = [x] := rfl

theorem scanEnc (p : Forest) (u : W) (d : Nat) :
    scan ((enc p).reverse++u) d = scan u d := by
  induction p generalizing u d with
  | nil => rfl
  | snoc p c ip ic =>
    simp only [enc,List.reverse_append,List.reverse_cons,List.reverse_nil,revOne,
      List.append_assoc,List.cons_append,List.nil_append]
    change scan (false::((enc c).reverse ++ true::((enc p).reverse ++ u))) d = _
    rw [scan,ic,scan,ip]
theorem skipOpen (n : Nat) (u : W) :
    skip (List.replicate n true ++ false::u.reverse) = u := by
  induction n with
  | zero => exact List.reverse_reverse _
  | succ _ ih => exact ih

theorem scanSeg (u : W) (n : Nat) (p : Forest) :
    scan ((u++segment n p).reverse) 0 = some u := by
  simp only [segment,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,
    List.cons_append,List.nil_append]
  rw [scanEnc,List.replicate_succ,List.cons_append,scan,skipOpen]

def Check (v : W) (k : Nat) (w : W) (j : Nat) : Prop :=
  match v.reverse with
  | [] => False
  | false::t => w=t.reverse ∧ j=k+1
  | true::t =>
    match scan t 0 with
    | none => w=t.reverse ∧ j=k+1
    | some u => ∃ x, Copied (t.reverse.drop u.length ++ [false,true]) k x ∧ w=u++x ∧ j=0

theorem checked {v w k j} (a : Next v k w j) : Check v k w j := by
  cases a with
  | close v k => simp [Check]
  | root p k =>
    have h := scanEnc p [] 0
    rw [List.append_nil] at h
    simp [Check,h,scan]
  | @child u n p k x c =>
    simp only [Check,List.reverse_append,revOne,List.cons_append,List.nil_append]
    have h := scanSeg u n p
    rw [List.reverse_append] at h
    rw [h]
    exact ⟨x,by simpa [periodOf] using c,rfl,trivial⟩

theorem deterministic {v k w j y i} (a : Next v k w j) (b : Next v k y i) : w=y ∧ j=i := by
  have x := checked a
  have z := checked b
  unfold Check at x z
  cases h : v.reverse with
  | nil => simp [h] at x
  | cons d t =>
    rw [h] at x z
    cases d with
    | false => exact ⟨x.1.trans z.1.symm,x.2.trans z.2.symm⟩
    | true =>
      simp only at x z
      cases h2 : scan t 0 with
      | none => rw [h2] at x z; exact ⟨x.1.trans z.1.symm,x.2.trans z.2.symm⟩
      | some u =>
        rw [h2] at x z
        obtain ⟨g,c,rfl,rfl⟩ := x
        obtain ⟨h,d,rfl,rfl⟩ := z
        rw [sameCopy c d]
        exact ⟨rfl,rfl⟩

theorem after {v k w j z} (a : Next v k w j) (b : Path v k z) : Path w j z := by
  cases b with
  | terminal => have h := checked a;exact False.elim h
  | step c p =>
    obtain ⟨rfl,rfl⟩ := deterministic a c
    exact p

def join (p : Forest) : Forest → Forest
  | .nil => p
  | .snoc v c => .snoc (join p v) c
theorem encJoin (p q : Forest) : enc (join p q) = enc p ++ enc q := by
  induction q with
  | nil => simp [join,enc]
  | snoc q c ih _ => simp [join,enc,ih,List.append_assoc]

theorem carryNext (p : Forest) {v k w j} (a : Next v k w j) :
    Next (enc p ++ v) k (enc p ++ w) j := by
  cases a with
  | close v k =>
    rw [←List.append_assoc]
    exact .close _ _
  | root c k =>
    rw [←List.append_assoc,←encJoin]
    exact .root _ _
  | child u n q k c =>
    rw [←List.append_assoc,←List.append_assoc,←List.append_assoc]
    exact .child _ _ _ _ c

theorem carryPath (p : Forest) {v k z y} (a : Path v k z) (b : Path (enc p) z y) :
    Path (enc p ++ v) k y := by
  induction a with
  | terminal => simpa using b
  | step c _ ih => exact .step (carryNext p c) (ih b)

theorem oneRoot {v k z} (a : Path v k z) : Path (true::false::v) k (z+2) := by
  exact carryPath (.snoc .nil .nil) a
    (.step (.close [true] z) (.step (.root .nil (z+1)) (.terminal _)))

end BB.Cut.Route
