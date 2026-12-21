import DyckBase
namespace BB.Dyck

/-- A finite ordered forest written as preceding roots followed by a tree whose children are c. -/
inductive Forest where
  | nil
  | snoc (p c : Forest)
open Forest

def enc : Forest → W
  | nil => []
  | snoc p c => enc p ++ (true :: (enc c ++ [false]))
def node (c : Forest) : W := true :: (enc c ++ [false])
def block (u : W) : Nat → W
  | 0 => []
  | n+1 => u ++ block u n
def copies (p c : Forest) : Nat → Forest
  | 0 => p
  | n+1 => snoc (copies p c n) c
theorem block_snoc (u : W) (n : Nat) : block u (n+1) = block u n ++ u := by
  induction n with
  | zero => simp [block]
  | succ n ih => change u++block u (n+1)=(u++block u n)++u; rw [List.append_assoc,ih]
theorem encCopies (p c : Forest) (n : Nat) : enc (copies p c n) = enc p ++ block (node c) n := by
  induction n with
  | zero => simp [block,copies]
  | succ n ih =>
    change enc (copies p c n) ++ node c = _
    rw [ih,List.append_assoc,←block_snoc]

/-- A child forest may decrease and the resulting tree may then be repeated any finite number of times. -/
inductive Less : Forest → Forest → Prop where
  | drop (p c) : Less p (snoc p c)
  | under {p' p c} : Less p' p → Less p' (snoc p c)
  | many {c' c} (p n) : Less c' c → Less (copies p c' n) (snoc p c)

theorem accSnoc {c} (hc : Acc Less c) : ∀ p, Acc Less p → Acc Less (snoc p c) := by
  induction hc with
  | intro c _ ih =>
    intro p hp
    constructor
    intro y dec
    cases dec with
    | drop => exact hp
    | under e => exact hp.inv e
    | @many d _ _ n e =>
      induction n with
      | zero => exact hp
      | succ n hn => exact ih d e _ hn

theorem good (f : Forest) : Acc Less f := by
  induction f with
  | nil => constructor; intro _ hx; cases hx
  | snoc p c hp hc => exact accSnoc hc p hp

def Pref (x y : W) := ∃ t, y = x ++ t
def DyckPrefix (x : W) := ∃ f, Pref x (enc f)

theorem Pref.append {x y : W} (h : Pref x y) (l : W) : Pref (l++x) (l++y) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t,(List.append_assoc l x t).symm⟩
theorem Pref.extend {x y : W} (h : Pref x y) (t : W) : Pref x (y++t) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u++t,List.append_assoc x u t⟩
theorem Pref.trans {x y z : W} (h : Pref x y) (g : Pref y z) : Pref x z := by
  obtain ⟨t,rfl⟩ := g
  exact h.extend t
theorem Pref.init {v y : W} {x} (h : Pref (v++[x]) y) : Pref v y :=
  Pref.trans ⟨[x],rfl⟩ h

theorem Pref.split {v l r : W} (h : Pref (v++[true]) (l++r)) :
    Pref (v++[true]) l ∨ ∃ u, v=l++u ∧ Pref (u++[true]) r := by
  induction l generalizing v with
  | nil => exact .inr ⟨v,rfl,h⟩
  | cons x l ih =>
    cases v with
    | nil =>
      obtain ⟨z,hz⟩ := h
      simp at hz
      exact .inl ⟨l,by simp [hz.1]⟩
    | cons a v =>
      obtain ⟨z,hz⟩ := h
      simp only [List.cons_append,List.cons.injEq] at hz
      obtain ⟨rfl,e⟩ := hz
      rcases ih (v:=v) ⟨z,e⟩ with ⟨u,eu⟩|⟨u,rfl,hu⟩
      · exact .inl ⟨u,by simp only [List.cons_append,eu]⟩
      · exact .inr ⟨u,rfl,hu⟩

theorem chainPrefix (n) : DyckPrefix (List.replicate n true) := by
  induction n with
  | zero => exact ⟨nil,[],rfl⟩
  | succ n ih =>
    obtain ⟨c,t,eq⟩ := ih
    exact ⟨snoc nil c,t++[false],by simp [enc,eq,List.replicate_succ,List.append_assoc]⟩

def Cut (v : W) (f : Forest) : Prop :=
  (∃ p, v = enc p ∧ Less p f) ∨
  (∃ l c, v = l ++ (true::enc c) ∧
    ∀ n, ∃ g, Less g f ∧ Pref (l ++ block (node c) n) (enc g))

theorem cut {v : W} {f : Forest} (h : Pref (v++[true]) (enc f)) : Cut v f := by
  induction f generalizing v with
  | nil =>
    obtain ⟨z,hz⟩ := h
    simp [enc] at hz
  | snoc p c hp hc =>
    rw [enc] at h
    rcases h.split with g|⟨u,rfl,g⟩
    · rcases hp g with ⟨w,e,d⟩|⟨l,t,e,d⟩
      · exact .inl ⟨w,e,Less.under d⟩
      · refine .inr ⟨l,t,e,?_⟩
        intro n
        obtain ⟨f,d1,d2⟩ := d n
        exact ⟨f,Less.under d1,d2⟩
    cases u with
    | nil => exact .inl ⟨p,List.append_nil _,.drop _ _⟩
    | cons a u =>
      obtain ⟨z,hz⟩ := g
      simp only [List.cons_append,List.cons.injEq] at hz
      obtain ⟨rfl,e⟩ := hz
      have inner : Pref (u++[true]) (enc c) := by
        rcases Pref.split (v:=u) (l:=enc c) (r:=[false]) ⟨z,e⟩ with t|⟨w,_,t⟩
        · exact t
        · obtain ⟨s,se⟩ := t
          cases w <;> simp at se
      rcases hc inner with ⟨p',rfl,d⟩|⟨l,t,rfl,d⟩
      · refine .inr ⟨enc p,p',rfl,?_⟩
        intro n
        exact ⟨copies p p' n,.many p n d,[],by rw [encCopies,List.append_nil]⟩
      · refine .inr ⟨enc p ++ true::l,t,by simp [List.append_assoc],?_⟩
        intro n
        obtain ⟨g,dec,pp⟩ := d n
        refine ⟨snoc p g,.many p 1 dec,?_⟩
        rw [List.append_assoc,List.cons_append,enc]
        exact ((pp.extend [false]).append [true]).append (enc p)

end BB.Dyck
