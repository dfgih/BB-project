import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Proofs.LeftEndMono
import WilyCoyote.Proofs.RightEndMono
import WilyCoyote.Proofs.CRunsShort
import WilyCoyote.Proofs.EntryWordsZeroFree
import WilyCoyote.Proofs.ScanReach
import WilyCoyote.Proofs.VisitWordCorrect
import WilyCoyote.Proofs.VisitWordShape
import WilyCoyote.Proofs.BVisitDeterministic
import WilyCoyote.Proofs.RunFrame
import WilyCoyote.Proofs.RunFrameBack
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.ExitInA
import WilyCoyote.Proofs.EntryShape
namespace WilyCoyote.Solved
open Option
open Sym St
private theorem rp_add (m n : Nat) (x : Config × Int) :
   runP (m+n) x=(runP m x).bind (runP n):=by
 induction m generalizing x with
 |zero=>simp [runP]
 |succ m ih =>
   rw [Nat.succ_add]
   simp only [runP]
   cases h : stepP x with
  |none=>simp
  |some y=>simpa [h] using ih y
private theorem to_snoc (n : Nat) : twoOne n++[s2,s1]=twoOne (n+1):=by
 induction n with
 |zero=>rfl
 |succ n ih =>
   show s2::s1::(twoOne n++[s2,s1])=s2::s1::twoOne (n+1)
   rw [ih]
private theorem ot_snoc (n : Nat) : oneTwo n++[s1,s2]=oneTwo (n+1):=by
 induction n with
 |zero=>rfl
 |succ n ih =>
   show s1::s2::(oneTwo n++[s1,s2])=s1::s2::oneTwo (n+1)
   rw [ih]
private theorem s2_ot (n : Nat) : s2::oneTwo n=twoOne n++[s2]:=by
 induction n with
 |zero=>rfl
 |succ n ih =>
   show s2::s1::(s2::oneTwo n)=s2::s1::(twoOne n++[s2])
   rw [ih]
private theorem swlp :
   ∀ (t : Nat) (R : List Sym) (p : Int), p≤0 →
     runP (2*t) (⟨A,twoOne t,s1,R⟩, p) =
       some (⟨A,[],s1,oneTwo t++R⟩, p - 2*(t : Int)) ∧
     (∀ j≤2*t, ∀ f q, runP j (⟨A,twoOne t,s1,R⟩, p)=some (f, q)→q≤0):=by
 intro t
 induction t with
 |zero =>
   intro R p hp
   refine ⟨by simp [runP,twoOne,oneTwo],?_⟩
   intro j hj f q hrun
   have hj0 : j=0:=by omega
   subst hj0;simp [runP] at hrun;rcases hrun with ⟨_,rfl⟩;exact hp
 |succ t ih =>
   intro R p hp
   have h2 : runP 2 (⟨A,twoOne (t+1),s1,R⟩, p) =
       some (⟨A,twoOne t,s1,s1::s2::R⟩, p - 2):=by
     simp [runP,stepP,coyote,move,twoOne];omega
   have hs1 : runP 1 (⟨A,twoOne (t+1),s1,R⟩, p) =
       some (⟨A,s1::twoOne t,s2,s2::R⟩, p - 1):=by
     simp [runP,stepP,coyote,move,twoOne]
   have htail:=ih (s1::s2::R) (p - 2) (by omega)
   have hsp : 2*(t+1)=2+2*t:=by omega
   have hfr : oneTwo t++(s1::s2::R)=oneTwo (t+1)++R:=by
     rw [show (s1::s2::R)=[s1,s2]++R from rfl, ← List.append_assoc, ot_snoc]
   constructor
   · rw [hsp,rp_add,h2]
     simp only [bind_some,htail.1,hfr]
     congr 2;omega
   · intro j hj f q hrun
     by_cases hj0 : j=0
     · subst hj0;simp [runP] at hrun;rcases hrun with ⟨_,rfl⟩;exact hp
     · by_cases hj1 : j=1
       · subst hj1;rw [hs1] at hrun;injection hrun with heq;cases heq;omega
       · have hjeq : j=2+(j - 2):=by omega
         rw [hjeq,rp_add,h2] at hrun
         simp only [bind_some] at hrun
         exact htail.2 (j - 2) (by omega) f q hrun
private theorem wrp :
   ∀ (t : Nat) (L R : List Sym) (p : Int), p+2*(t : Int)≤0 →
     runP (4*t) (⟨A,L,s0,twoOne t++R⟩, p) =
       some (⟨A,twoOne t++L,s0,R⟩, p+2*(t : Int)) ∧
     (∀ j≤4*t, ∀ f q, runP j (⟨A,L,s0,twoOne t++R⟩, p)=some (f, q)→q≤0):=by
 intro t
 induction t with
 |zero =>
   intro L R p hp
   refine ⟨by simp [runP,twoOne],?_⟩
   intro j hj f q hrun
   have hj0 : j=0:=by omega
   subst hj0;simp [runP] at hrun;rcases hrun with ⟨_,rfl⟩;omega
 |succ t ih =>
   intro L R p hp
   have h4 : runP 4 (⟨A,L,s0,twoOne (t+1)++R⟩, p) =
       some (⟨A,s2::s1::L,s0,twoOne t++R⟩, p+2):=by
     simp [runP,stepP,coyote,move,twoOne];omega
   have h1 : runP 1 (⟨A,L,s0,twoOne (t+1)++R⟩, p) =
       some (⟨B,s1::L,s2,s1::(twoOne t++R)⟩, p+1):=by
     simp [runP,stepP,coyote,move,twoOne]
   have h2 : runP 2 (⟨A,L,s0,twoOne (t+1)++R⟩, p) =
       some (⟨C,s2::s1::L,s1,twoOne t++R⟩, p+2):=by
     simp [runP,stepP,coyote,move,twoOne];omega
   have h3 : runP 3 (⟨A,L,s0,twoOne (t+1)++R⟩, p) =
       some (⟨C,s1::L,s2,s0::(twoOne t++R)⟩, p+1):=by
     simp [runP,stepP,coyote,move,twoOne]
   have htail:=ih (s2::s1::L) R (p+2) (by omega)
   have hsp : 4*(t+1)=4+4*t:=by omega
   have hfl : twoOne t++(s2::s1::L)=twoOne (t+1)++L:=by
     rw [show (s2::s1::L)=[s2,s1]++L from rfl, ← List.append_assoc, to_snoc]
   constructor
   · rw [hsp,rp_add,h4]
     simp only [bind_some,htail.1,hfl]
     congr 2;omega
   · intro j hj f q hrun
     by_cases hj0 : j=0
     · subst hj0;simp [runP] at hrun;rcases hrun with ⟨_,rfl⟩;omega
     · by_cases hj1 : j=1
       · subst hj1;rw [h1] at hrun;injection hrun with heq;cases heq;omega
       · by_cases hj2 : j=2
         · subst hj2;rw [h2] at hrun;injection hrun with heq;cases heq;omega
         · by_cases hj3 : j=3
           · subst hj3;rw [h3] at hrun;injection hrun with heq;cases heq;omega
           · have hjeq : j=4+(j - 4):=by omega
             rw [hjeq,rp_add,h4] at hrun
             simp only [bind_some] at hrun
             exact htail.2 (j - 4) (by omega) f q hrun
private theorem le21 :
   ∀ (t : Nat) (l : List Sym),
     l.length=2*t →
     (∀ i, i<l.length→l.getD i s0=if (l.length - 1 - i) % 2=0 then s1 else s2) →
     l=twoOne t:=by
 intro t
 induction t with
 |zero =>
   intro l hlen _
   cases l with
  |nil=>rfl
  |cons=>simp at hlen
 |succ t ih =>
   intro l hlen halt
   cases l with
  |nil=>simp at hlen
  |cons a l1 =>
     cases l1 with
    |nil=>simp at hlen;omega
    |cons b rest =>
       have hlen' : rest.length=2*t:=by simp at hlen;omega
       have ha:=halt 0 (by simp)
       have hb:=halt 1 (by simp)
       simp only [List.getD_cons_zero,List.getD_cons_succ,List.length_cons] at ha hb
       have ha' : a=s2:=by
         have hmoda : (rest.length+1) % 2 ≠ 0:=by omega
         simpa [hmoda] using ha
       have hb' : b=s1:=by
         have hmodb : rest.length % 2=0:=by omega
         simpa [hmodb] using hb
       subst ha';subst hb'
       have hrest : rest=twoOne t:=ih rest hlen' (by
         intro i hi
         have h:=halt (i+2) (by simp;omega)
         simp only [List.getD_cons_succ,List.length_cons] at h
         have heq : rest.length - (i+1)=rest.length - 1 - i:=by omega
         simpa [heq] using h)
       rw [hrest];rfl
private theorem les121 (t : Nat) (l : List Sym)
   (hlen : l.length=2*t+1)
   (halt : ∀ i, i<l.length→l.getD i s0=if (l.length - 1 - i) % 2=0 then s1 else s2) :
   l=s1::twoOne t:=by
 cases l with
 |nil=>simp at hlen
 |cons a rest =>
   have hlen' : rest.length=2*t:=by simp at hlen;omega
   have ha:=halt 0 (by simp)
   simp only [List.getD_cons_zero,List.length_cons] at ha
   have ha' : a=s1:=by
     have hmoda : rest.length % 2=0:=by omega
     simpa [hmoda] using ha
   subst ha'
   have hrest : rest=twoOne t:=le21 t rest hlen' (by
     intro i hi
     have h:=halt (i+1) (by simp;omega)
     simp only [List.getD_cons_succ,List.length_cons] at h
     have heq : rest.length - (i+1)=rest.length - 1 - i:=by omega
     simpa [heq] using h)
   rw [hrest]
private theorem ehnz (n : Nat) (d c : Config)
   (hd : At n d 1) (hc : At (n+1) c 0) :
   c.head=s1∨c.head=s2:=by
 have hlo:=lo_run_le_zero n d 1 hd
 have hlen : 1≤d.left.length:=by omega
 have hInv:=LeftRegionInvariant n d 1 hd
 have h0:=hInv.1 0 (by omega) (by omega)
 have hstep : stepP (d, 1)=some (c, 0):=by
   simpa [runP] using runP_of_at_add n 1 d c 1 0 hd hc
 cases hl : d.left with
 |nil=>simp [hl] at hlen
 |cons a rest =>
   rw [hl] at h0;simp only [List.getD_cons_zero] at h0
   have hchead : c.head=a:=by
     cases d with
    |mk st l x r =>
       simp only at hl;subst hl
       cases st <;> cases x <;> cases r <;> simp [stepP,coyote,move] at hstep
       all_goals
         try (rcases hstep with ⟨rfl,_⟩;rfl)
         try (rcases hstep with ⟨_,hpos⟩;omega)
   rw [hchead,h0]
   split
   · exact Or.inl rfl
   · exact Or.inr rfl
private theorem rnez (n : Nat) (c : Config)
   (hc : At n c 0) (hn : 1≤n) : c.right ≠ []:=by
 have h1 : At 1 ⟨B,[s1],s0,[]⟩ 1:=rfl
 have hmono : ∀ m f q, At m f q→1≤m→1≤f.hiCell q:=by
   intro m
   induction m with
  |zero=>intro _ _ _ h;omega
  |succ m ih =>
     intro f q hfq hm
     by_cases hm0 : m=0
     · subst hm0
       rcases at_unique 1 f q ⟨B,[s1],s0,[]⟩ 1 hfq h1 with ⟨rfl,rfl⟩
       simp [Config.hiCell]
     · rcases at_predecessor m f q hfq with ⟨f',q',hf',hstep⟩
       have hprev:=ih f' q' hf' (by omega)
       have hstep_hi : f'.hiCell q'≤f.hiCell q:=by
         cases f' with
        |mk st l x r =>
           cases st <;> cases x <;> cases l <;> cases r <;>
             simp [stepP,coyote,move] at hstep
           all_goals
             rcases hstep with ⟨rfl,rfl⟩
             simp [Config.hiCell]
             try omega
       omega
 have hhi:=hmono n c 0 hc hn
 simp [Config.hiCell] at hhi
 intro hnil;simp [hnil] at hhi
private theorem czp :
   ∀ (m : Nat) (b v : Config) (idx : Nat) (a : Sym) (L : List Sym),
     b.left.drop idx=a::L →
     runP m (b, (idx : Int)+1)=some (v, 0) →
     (∀ j<m, ∀ f q, runP j (b, (idx : Int)+1)=some (f, q)→1≤q) →
     v.head=a:=by
 intro m
 induction m with
 |zero =>
   intro b v idx a L _ hrun _
   simp [runP] at hrun;rcases hrun with ⟨_,h0⟩;omega
 |succ m ih =>
   intro b v idx a L hdrop hrun hsafe
   simp only [runP] at hrun
   cases hst : stepP (b, (idx : Int)+1) with
  |none=>simp [hst] at hrun
  |some nxt =>
     rcases nxt with ⟨b1,p1⟩
     rw [hst] at hrun;simp only [bind_some] at hrun
     by_cases hm0 : m=0
     · subst hm0
       simp [runP] at hrun;rcases hrun with ⟨rfl,rfl⟩
       have hidx0 : idx=0:=by
         have:=stepP_pos b b1 ((idx : Int)+1) 0 hst;omega
       subst hidx0
       simp at hdrop
       cases b with
      |mk st l x r =>
         simp only at hdrop;subst hdrop
         cases st <;> cases x <;> cases r <;> simp [stepP,coyote,move] at hst
         all_goals
           try (rcases hst with ⟨rfl,_⟩;rfl)
           try (rcases hst with ⟨_,hpos⟩;omega)
     · have hp1_ge : 1≤p1:=hsafe 1 (by omega) b1 p1 (by simp [runP,hst])
       have hstep_res : ∃ idx1 : Nat, p1=(idx1 : Int)+1∧b1.left.drop idx1=a::L:=by
         cases b with
        |mk st l x r =>
           cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP,coyote,move] at hst
           all_goals
             rcases hst with ⟨rfl,rfl⟩
             first
            |(refine ⟨idx+1,by omega,?_⟩;exact hdrop)
            |(cases idx with
               |zero=>omega
               |succ idx' =>
                  refine ⟨idx',by omega,?_⟩
                  simp at hdrop
                  try exact hdrop)
       rcases hstep_res with ⟨idx1,hp1_eq,hdrop1⟩
       subst hp1_eq
       apply ih b1 v idx1 a L hdrop1 hrun
       intro j hj f q hfq
       exact hsafe (j+1) (by omega) f q (by simp [runP,hst,hfq])
private theorem at_17 : At 17 ⟨B,[s1,s2,s1],s1,[s2,s2]⟩ 1:=rfl
private theorem wlb_dangerRun_snoc (u : List Sym) (y : Sym) :
   dangerRun (u++[y])=dangerStep (dangerRun u) y:=by
 simp [dangerRun,List.foldl_append]
private theorem sma (a : Nat) (u v : List Sym) :
   scanMids a (u++v)=scanMids a u++scanMids (u.foldl dangerStep a) v:=by
 induction u generalizing a with
 |nil=>simp [scanMids]
 |cons x xs ih=>simp [scanMids,ih]
private theorem sml (a : Nat) (u : List Sym) :
   (scanMids a u).length=u.length:=by
 induction u generalizing a with
 |nil=>rfl
 |cons x xs ih=>simp [scanMids,ih]
private theorem dl_snoc (u : List Sym) (y : Sym) :
   (u++[y]).dropLast=u:=by
 induction u with
 |nil=>rfl
 |cons a tl ih =>
   cases tl with
  |nil=>rfl
  |cons b tl'=>simp [List.dropLast,ih]
private theorem gl_snoc (u : List Sym) (y : Sym) :
   (u++[y]).getLast?=some y:=by
 induction u with
 |nil=>rfl
 |cons a tl ih =>
   cases tl with
  |nil=>rfl
  |cons b tl'=>simpa using ih
private theorem so_sn (u : List Sym) (y : Sym) :
   scanOut (u++[y])=scanMids 0 u++[scanLast (dangerRun u) y]:=by
 simp [scanOut,gl_snoc,dl_snoc]
private theorem sol (u : List Sym) :
   (scanOut u).length=u.length:=by
 cases u with
 |nil=>rfl
 |cons x xs =>
   have hne : (x::xs) ≠ []:=by simp
   have hex : ∀ (l : List Sym), l ≠ []→∃ u' y, l=u'++[y]:=by
     intro l;induction l with
    |nil=>intro h;contradiction
    |cons a tl ih =>
       intro _
       cases tl with
      |nil=>exact ⟨[],a,rfl⟩
      |cons b tl'=>rcases ih (by simp) with ⟨u',y,h⟩;exact ⟨a::u',y,by simp [h]⟩
   rcases hex (x::xs) hne with ⟨u',y,h⟩
   rw [h,so_sn];simp [sml]
private theorem sm_ne0 (a : Nat) (u : List Sym) (hne : ∀ z ∈ u, z ≠ s0) :
   ∀ z ∈ scanMids a u, z ≠ s0:=by
 induction u generalizing a with
 |nil=>simp [scanMids]
 |cons x xs ih =>
   intro z hz
   simp only [scanMids,List.mem_cons] at hz
   rcases hz with rfl|hz
   · have hx : x ≠ s0:=hne x (by simp)
     cases a with
    |zero=>exact hx
    |succ a' =>
       cases a' with
      |zero=>cases x <;> simp [scanMid,flipSym] at hx ⊢
      |succ _=>exact hx
   · exact ih (dangerStep a x) (fun w hw=>hne w (by simp [hw])) z hz
private theorem so0 (u : List Sym) (h0 : dangerRun u=0) :
   scanOut u=scanMids 0 u:=by
 cases u with
 |nil=>rfl
 |cons a tl =>
   have hex : ∀ (l : List Sym), l ≠ []→∃ u' x, l=u'++[x]:=by
     intro l;induction l with
    |nil=>intro h;contradiction
    |cons x xs ih =>
       intro _
       cases xs with
      |nil=>exact ⟨[],x,rfl⟩
      |cons y ys=>rcases ih (by simp) with ⟨u',z,h⟩;exact ⟨x::u',z,by simp [h]⟩
   rcases hex (a::tl) (by simp) with ⟨u',x,h⟩
   rw [h] at h0 ⊢
   rw [so_sn,sma]
   rw [wlb_dangerRun_snoc] at h0
   have hlast : scanLast (dangerRun u') x=scanMid (dangerRun u') x:=by
     unfold dangerRun at h0 ⊢
     rcases ha : List.foldl dangerStep 0 u' with _|_|_|a' <;> cases x <;>
       simp_all [dangerStep,scanLast,scanMid,flipSym]
   unfold dangerRun at hlast ⊢
   simp [scanMids,hlast]
private theorem so1 (u : List Sym) (h1 : dangerRun u=1) :
   ∃ u' x, u=u'++[x] ∧
     scanOut u=scanMids 0 u'++[s0] ∧
     scanMids 0 u=scanMids 0 u'++[s1]:=by
 cases u with
 |nil=>simp [dangerRun] at h1
 |cons a tl =>
   have hex : ∀ (l : List Sym), l ≠ []→∃ u' x, l=u'++[x]:=by
     intro l;induction l with
    |nil=>intro h;contradiction
    |cons x xs ih =>
       intro _
       cases xs with
      |nil=>exact ⟨[],x,rfl⟩
      |cons y ys=>rcases ih (by simp) with ⟨u',z,h⟩;exact ⟨x::u',z,by simp [h]⟩
   rcases hex (a::tl) (by simp) with ⟨u',x,h⟩
   rw [h] at h1 ⊢
   refine ⟨u',x,rfl,?_,?_⟩
   · rw [so_sn]
     rw [wlb_dangerRun_snoc] at h1
     have hlast : scanLast (dangerRun u') x=s0:=by
       rcases ha : dangerRun u' with _|_|_|a' <;> cases x <;>
         simp_all [dangerStep,scanLast]
     rw [hlast]
   · rw [sma]
     rw [wlb_dangerRun_snoc] at h1
     have hmid : scanMid (dangerRun u') x=s1:=by
       rcases ha : dangerRun u' with _|_|_|a' <;> cases x <;>
         simp_all [dangerStep,scanMid,flipSym]
     unfold dangerRun at hmid
     simp [scanMids,hmid]
private theorem so2 (u : List Sym) (h2 : dangerRun u=2) :
   ∃ u' x, u=u'++[x] ∧
     scanOut u=scanMids 0 u'++[s2] ∧
     scanMids 0 u=scanMids 0 u'++[s2]:=by
 cases u with
 |nil=>simp [dangerRun] at h2
 |cons a tl =>
   have hex : ∀ (l : List Sym), l ≠ []→∃ u' x, l=u'++[x]:=by
     intro l;induction l with
    |nil=>intro h;contradiction
    |cons x xs ih =>
       intro _
       cases xs with
      |nil=>exact ⟨[],x,rfl⟩
      |cons y ys=>rcases ih (by simp) with ⟨u',z,h⟩;exact ⟨x::u',z,by simp [h]⟩
   rcases hex (a::tl) (by simp) with ⟨u',x,h⟩
   rw [h] at h2 ⊢
   refine ⟨u',x,rfl,?_,?_⟩
   · rw [so_sn]
     rw [wlb_dangerRun_snoc] at h2
     have hlast : scanLast (dangerRun u') x=s2:=by
       rcases ha : dangerRun u' with _|_|_|a' <;> cases x <;>
         simp_all [dangerStep,scanLast,scanMid,flipSym]
     rw [hlast]
   · rw [sma]
     rw [wlb_dangerRun_snoc] at h2
     have hmid : scanMid (dangerRun u') x=s2:=by
       rcases ha : dangerRun u' with _|_|_|a' <;> cases x <;>
         simp_all [dangerStep,scanMid,flipSym]
     unfold dangerRun at hmid
     simp [scanMids,hmid]
private theorem ss_le (u rest : List Sym) (y : Sym)
   (hy : y ≠ s0) (ha : dangerRun u≤2) :
   ∃ k≤3,
     runP k (scanCfg u (y::rest), (u.length : Int)+1) =
       some (scanCfg (u++[y]) rest, ((u++[y]).length : Int)+1) ∧
     StaysRight k (scanCfg u (y::rest)) ((u.length : Int)+1):=by
 have hrun' : dangerRun (u++[y])=dangerStep (dangerRun u) y:=wlb_dangerRun_snoc u y
 rcases (show dangerRun u=0∨dangerRun u=1∨dangerRun u=2 by omega) with h0|h1|h2
 · have hout : scanOut (u++[y])=scanOut u++[scanLast 0 y]:=by
     rw [so_sn,so0 u h0,h0]
   cases y with
  |s0=>exact absurd rfl hy
  |s1 =>
     refine ⟨1,by omega,?_,?_⟩
     · simp only [scanCfg, h0, hrun', hout, dangerStep, scanState, scanLast,
         List.headD_cons, List.tail_cons, List.reverse_append, List.reverse_singleton,
         List.singleton_append, runP, stepP, coyote, map_some, move, bind_some]
       cases rest <;> simp [List.headD,List.tail] <;> omega
     · intro j hj d e hrun
       rcases (show j=0∨j=1 by omega) with rfl|rfl
       · simp only [runP,some.injEq,Prod.mk.injEq] at hrun;omega
       · simp only [scanCfg, h0, scanState, List.headD_cons, List.tail_cons,
           runP, stepP, coyote, map_some, move, bind_some,
           some.injEq, Prod.mk.injEq] at hrun;omega
  |s2 =>
     refine ⟨1,by omega,?_,?_⟩
     · simp only [scanCfg, h0, hrun', hout, dangerStep, scanState, scanLast, scanMid,
         List.headD_cons, List.tail_cons, List.reverse_append, List.reverse_singleton,
         List.singleton_append, runP, stepP, coyote, map_some, move, bind_some]
       cases rest <;> simp [List.headD,List.tail] <;> omega
     · intro j hj d e hrun
       rcases (show j=0∨j=1 by omega) with rfl|rfl
       · simp only [runP,some.injEq,Prod.mk.injEq] at hrun;omega
       · simp only [scanCfg, h0, scanState, List.headD_cons, List.tail_cons,
           runP, stepP, coyote, map_some, move, bind_some,
           some.injEq, Prod.mk.injEq] at hrun;omega
 · obtain ⟨u',x,rfl,hout1,hmids1⟩:=so1 u h1
   have hout2 : scanOut ((u'++[x])++[y])=scanMids 0 u'++[s1,scanLast 1 y]:=by
     rw [so_sn,hmids1,h1,List.append_assoc];rfl
   have hrev1 : (scanOut (u'++[x])).reverse=s0::(scanMids 0 u').reverse:=by
     rw [hout1,List.reverse_append];rfl
   have hrev2 : (scanOut ((u'++[x])++[y])).reverse =
       scanLast 1 y::s1::(scanMids 0 u').reverse:=by
     rw [hout2,List.reverse_append];rfl
   cases y with
  |s0=>exact absurd rfl hy
  |s1 =>
     refine ⟨3,by omega,?_,?_⟩
     · simp only [scanCfg, h1, hrun', hrev1, hrev2, dangerStep, scanState, scanLast, scanMid,
         flipSym, List.headD_cons, List.tail_cons, runP, stepP, coyote, map_some, move,
         bind_some]
       cases rest <;> simp [List.headD,List.tail] <;> omega
     · intro j hj d e hrun
       rcases (show j=0∨j=1∨j=2∨j=3 by omega) with rfl|rfl|rfl|rfl <;>
         (simp only [scanCfg, h1, hrev1, scanState, List.headD_cons, List.tail_cons,
           runP, stepP, coyote, map_some, move, bind_some,
           some.injEq, Prod.mk.injEq, List.length_append, List.length_singleton] at hrun;
          omega)
  |s2 =>
     refine ⟨3,by omega,?_,?_⟩
     · simp only [scanCfg, h1, hrun', hrev1, hrev2, dangerStep, scanState, scanLast,
         List.headD_cons, List.tail_cons, runP, stepP, coyote, map_some, move,
         bind_some]
       cases rest <;> simp [List.headD,List.tail] <;> omega
     · intro j hj d e hrun
       rcases (show j=0∨j=1∨j=2∨j=3 by omega) with rfl|rfl|rfl|rfl <;>
         (simp only [scanCfg, h1, hrev1, scanState, List.headD_cons, List.tail_cons,
           runP, stepP, coyote, map_some, move, bind_some,
           some.injEq, Prod.mk.injEq, List.length_append, List.length_singleton] at hrun;
          omega)
 · obtain ⟨u',x,rfl,hout1,hmids1⟩:=so2 u h2
   have hout2 : scanOut ((u'++[x])++[y])=scanMids 0 u'++[s2,scanLast 2 y]:=by
     rw [so_sn,hmids1,h2,List.append_assoc];rfl
   have hrev1 : (scanOut (u'++[x])).reverse=s2::(scanMids 0 u').reverse:=by
     rw [hout1,List.reverse_append];rfl
   have hrev2 : (scanOut ((u'++[x])++[y])).reverse =
       scanLast 2 y::s2::(scanMids 0 u').reverse:=by
     rw [hout2,List.reverse_append];rfl
   cases y with
  |s0=>exact absurd rfl hy
  |s1 =>
     refine ⟨3,by omega,?_,?_⟩
     · simp only [scanCfg, h2, hrun', hrev1, hrev2, dangerStep, scanState, scanLast, scanMid,
         List.headD_cons, List.tail_cons, runP, stepP, coyote, map_some, move,
         bind_some]
       cases rest <;> simp [List.headD,List.tail] <;> omega
     · intro j hj d e hrun
       rcases (show j=0∨j=1∨j=2∨j=3 by omega) with rfl|rfl|rfl|rfl <;>
         (simp only [scanCfg, h2, hrev1, scanState, List.headD_cons, List.tail_cons,
           runP, stepP, coyote, map_some, move, bind_some,
           some.injEq, Prod.mk.injEq, List.length_append, List.length_singleton] at hrun;
          omega)
  |s2 =>
     refine ⟨1,by omega,?_,?_⟩
     · simp only [scanCfg, h2, hrun', hrev1, hrev2, dangerStep, scanState, scanLast, scanMid,
         List.headD_cons, List.tail_cons, runP, stepP, coyote, map_some, move,
         bind_some]
       cases rest <;> simp [List.headD,List.tail] <;> omega
     · intro j hj d e hrun
       rcases (show j=0∨j=1 by omega) with rfl|rfl <;>
         (simp only [scanCfg, h2, hrev1, scanState, List.headD_cons, List.tail_cons,
           runP, stepP, coyote, map_some, move, bind_some,
           some.injEq, Prod.mk.injEq, List.length_append, List.length_singleton] at hrun;
          omega)
private theorem dr_dm (u v : List Sym) (h : dangerRun u=3) :
   dangerRun (u++v)=3:=by
 induction v generalizing u with
 |nil=>simpa using h
 |cons y ys ih =>
   have h1 : dangerRun (u++[y])=3:=by
     rw [wlb_dangerRun_snoc,h];cases y <;> rfl
   have heq : u++(y::ys)=(u++[y])++ys:=by simp
   rw [heq]
   exact ih (u++[y]) h1
private theorem sr_le (u : List Sym) :
   ∀ rest, (∀ z ∈ u, z ≠ s0)→dangerRun u.dropLast≤2 →
     ∃ k≤3*u.length,
       runP k (scanCfg [] (u++rest), 1)=some (scanCfg u rest, (u.length : Int)+1) ∧
       StaysRight k (scanCfg [] (u++rest)) 1:=by
 suffices h : ∀ n (u : List Sym), u.length=n→∀ rest,
     (∀ z ∈ u, z ≠ s0)→dangerRun u.dropLast≤2 →
     ∃ k≤3*u.length,
       runP k (scanCfg [] (u++rest), 1)=some (scanCfg u rest, (u.length : Int)+1) ∧
       StaysRight k (scanCfg [] (u++rest)) 1 by
   exact fun rest hzf hdl=>h u.length u rfl rest hzf hdl
 intro n
 induction n with
 |zero =>
   intro u hlen rest _ _
   cases u with
  |nil =>
     refine ⟨0,by omega,by simp [runP],?_⟩
     intro j hj d e hrun
     have : j=0:=by omega
     subst this;simp [runP] at hrun;omega
  |cons _ _=>simp at hlen
 |succ m ih =>
   intro u hlen rest hzf hdl
   have hne : u ≠ []:=by intro h;subst h;simp at hlen
   have hex : ∀ (l : List Sym), l ≠ []→∃ u' y, l=u'++[y]:=by
     intro l;induction l with
    |nil=>intro h;contradiction
    |cons a tl ih' =>
       intro _
       cases tl with
      |nil=>exact ⟨[],a,rfl⟩
      |cons b tl'=>rcases ih' (by simp) with ⟨u',y,h⟩;exact ⟨a::u',y,by simp [h]⟩
   rcases hex u hne with ⟨u',y,rfl⟩
   rw [dl_snoc] at hdl
   have hlen' : u'.length=m:=by simp at hlen;omega
   have hzf' : ∀ z ∈ u', z ≠ s0:=fun z hz=>hzf z (by simp [hz])
   have hy : y ≠ s0:=hzf y (by simp)
   have hdl' : dangerRun u'.dropLast≤2:=by
     by_cases hu' : u'=[]
     · subst hu';simp [dangerRun]
     · rcases hex u' hu' with ⟨u'',x,rfl⟩
       rw [dl_snoc]
       apply Classical.byContradiction;intro hgt
       have h3 : dangerRun u''=3:=by
         have hle3 : ∀ (q : Nat) (l : List Sym), q≤3→l.foldl dangerStep q≤3:=by
           intro q l;induction l generalizing q with
          |nil=>intro hq;exact hq
          |cons a as ihl =>
             intro hq;apply ihl;cases a <;> simp [dangerStep] <;> split <;> try omega
             all_goals (split <;> omega)
         have:=hle3 0 u'' (by omega)
         unfold dangerRun at hgt ⊢;omega
       have:=dr_dm u'' [x] h3
       omega
   rcases ih u' hlen' (y::rest) hzf' hdl' with ⟨k1,hk1,hrun1,hstay1⟩
   rcases ss_le u' rest y hy hdl with ⟨k2,hk2,hrun2,hstay2⟩
   refine ⟨k1+k2,by simp;omega,?_,?_⟩
   · rw [List.append_assoc,List.singleton_append,rp_add,hrun1,bind_some,hrun2]
   · intro j hj d e hrun
     rw [List.append_assoc,List.singleton_append] at hrun
     by_cases h1 : j≤k1
     · exact hstay1 j h1 d e hrun
     · have hsp : j=k1+(j - k1):=by omega
       rw [hsp,rp_add,hrun1,bind_some] at hrun
       exact hstay2 (j - k1) (by omega) d e hrun
private theorem ast (l r : List Sym) (x : Sym) (p : Int) (hx : x ≠ s0) :
   stepP (⟨A,l,x,r⟩, p) =
     some (match l with
      |[]=>⟨A,[],s0,flipSym x::r⟩
      |y::l'=>⟨A,l',y,flipSym x::r⟩, p - 1):=by
 cases x with
 |s0=>exact absurd rfl hx
 |s1=>cases l <;> simp [stepP,coyote,move,flipSym]
 |s2=>cases l <;> simp [stepP,coyote,move,flipSym]
private theorem asw (l : List Sym) :
   ∀ (x : Sym) (r : List Sym), x ≠ s0→(∀ z ∈ l, z ≠ s0) →
     runP (l.length+1) (⟨A,l,x,r⟩, (l.length : Int)+1) =
       some (⟨A,[],s0,l.reverse.map flipSym++flipSym x::r⟩, 0) ∧
     ∀ j<l.length+1, ∀ d e,
       runP j (⟨A,l,x,r⟩, (l.length : Int)+1)=some (d, e)→1≤e:=by
 induction l with
 |nil =>
   intro x r hx _
   constructor
   · simp only [List.length_nil, Nat.zero_add, Int.ofNat_zero, Int.zero_add,
       runP, ast [] r x 1 hx, bind_some, List.reverse_nil,
       List.map_nil, List.nil_append];rfl
   · intro j hj d e hrun
     have : j=0:=by simp at hj;omega
     subst this
     simp only [runP,some.injEq,Prod.mk.injEq] at hrun
     rcases hrun with ⟨_,he⟩
     simp at he;omega
 |cons y l' ih =>
   intro x r hx hl
   have hy : y ≠ s0:=hl y (by simp)
   have hl' : ∀ z ∈ l', z ≠ s0:=fun z hz=>hl z (by simp [hz])
   have hstep : stepP (⟨A,y::l',x,r⟩, ((y::l').length : Int)+1) =
       some (⟨A,l',y,flipSym x::r⟩, (l'.length : Int)+1):=by
     rw [ast (y::l') r x _ hx];simp
   obtain ⟨ihRun,ihStay⟩:=ih y (flipSym x::r) hy hl'
   constructor
   · show runP (l'.length+1+1) (⟨A,y::l',x,r⟩, ((y::l').length : Int)+1)=_
     rw [runP,hstep,bind_some,ihRun]
     simp [List.reverse_cons,List.map_append]
   · intro j hj d e hrun
     cases j with
    |zero=>simp only [runP,some.injEq,Prod.mk.injEq] at hrun;omega
    |succ j' =>
       rw [runP,hstep,bind_some] at hrun
       exact ihStay j' (by simp at hj;omega) d e hrun
private theorem bv_le (w : List Sym) (hwne : w ≠ []) (hzf : ∀ z ∈ w, z ≠ s0) :
   (Dangerous w∧∃ k≤3*w.length,
     runP k (⟨B,[],w.headD s0,w.tail⟩, 1)=some (scanCfg w [], (w.length : Int)+1) ∧
     StaysRight k ⟨B,[],w.headD s0,w.tail⟩ 1 ∧
     stepP (scanCfg w [], (w.length : Int)+1)=none) ∨
   (¬ Dangerous w∧∃ m≤4*w.length+11, ∃ c,
     runP m (⟨B,[],w.headD s0,w.tail⟩, 1)=some (c, 0) ∧
     ∀ j<m, ∀ d e, runP j (⟨B,[],w.headD s0,w.tail⟩, 1)=some (d, e)→1≤e):=by
 have hc0 : scanCfg [] w=⟨B,[],w.headD s0,w.tail⟩:=by
   cases w with
  |nil=>contradiction
  |cons x xs=>rfl
 have hle3 : ∀ u, dangerRun u≤3:=by
   intro u
   have : ∀ (q : Nat) (l : List Sym), q≤3→l.foldl dangerStep q≤3:=by
     intro q l;induction l generalizing q with
    |nil=>intro hq;exact hq
    |cons a as ih =>
       intro hq;apply ih;cases a <;> simp [dangerStep] <;> split <;> try omega
       all_goals (split <;> omega)
   exact this 0 u (by omega)
 have hdw:=hle3 w
 rcases (show dangerRun w=0∨dangerRun w=1∨dangerRun w=2∨dangerRun w=3 by omega)
   with h0|h1|h2|h3
 ·
   right
   refine ⟨by unfold Dangerous;omega,?_⟩
   have hdl : dangerRun w.dropLast≤2:=by
     apply Classical.byContradiction;intro hgt
     have h3' : dangerRun w.dropLast=3:=by have:=hle3 w.dropLast;omega
     have hex : ∀ (l : List Sym), l ≠ []→∃ u y, l=u++[y]∧l.dropLast=u:=by
       intro l;induction l with
      |nil=>intro h;contradiction
      |cons a tl ih =>
         intro _;cases tl with
        |nil=>exact ⟨[],a,rfl,rfl⟩
        |cons b tl'=>rcases ih (by simp) with ⟨u,y,h1',h2'⟩;exact ⟨a::u,y,by simp [h1'],by simp [List.dropLast,h2']⟩
     rcases hex w hwne with ⟨u,y,hwu,hdu⟩
     rw [hdu] at h3'
     have:=dr_dm u [y] h3'
     rw [← hwu] at this;omega
   rcases sr_le w [] hzf hdl with ⟨k,hk,hrk,hsk⟩
   simp only [List.append_nil,hc0] at hrk hsk
   have hout : scanOut w=scanMids 0 w:=so0 w h0
   have hlen : (scanMids 0 w).reverse.length=w.length:=by simp [sml]
   cases hrev : (scanMids 0 w).reverse with
  |nil =>
     rw [hrev] at hlen;simp at hlen
     cases w with|nil=>contradiction|cons _ _=>simp at hlen
  |cons x l' =>
     rw [hrev] at hlen
     have h1s : runP 1 (scanCfg w [], (w.length : Int)+1) =
         some (⟨A,l',x,[s2]⟩, (w.length : Int)):=by
       unfold scanCfg;rw [h0,hout,hrev];simp [scanState,runP,stepP,coyote,move]
     have hxne : x ≠ s0:=by
       apply sm_ne0 0 w hzf
       have : x ∈ (scanMids 0 w).reverse:=by rw [hrev];simp
       exact List.mem_reverse.mp this
     have hl'ne : ∀ z ∈ l', z ≠ s0:=by
       intro z hz;apply sm_ne0 0 w hzf
       have : z ∈ (scanMids 0 w).reverse:=by rw [hrev];simp [hz]
       exact List.mem_reverse.mp this
     have hlen' : (w.length : Int)=(l'.length : Int)+1:=by simp at hlen;omega
     obtain ⟨hSw,hss⟩:=asw l' x [s2] hxne hl'ne
     refine ⟨k+(1+(l'.length+1)), by simp at hlen hk ⊢;omega,
       ⟨A,[],s0,l'.reverse.map flipSym++flipSym x::[s2]⟩, ?_, ?_⟩
     · rw [rp_add,hrk,bind_some,rp_add,h1s,bind_some,hlen',hSw]
     · intro j hj d e hrun
       by_cases hj1 : j≤k
       · exact hsk j hj1 d e hrun
       · have hsp : j=k+(j - k):=by omega
         rw [hsp,rp_add,hrk,bind_some] at hrun
         have hj2 : 1≤j - k:=by omega
         have hsp2 : j - k=1+(j - k - 1):=by omega
         rw [hsp2,rp_add,h1s,bind_some,hlen'] at hrun
         exact hss (j - k - 1) (by omega) d e hrun
 ·
   right
   refine ⟨by unfold Dangerous;omega,?_⟩
   obtain ⟨u',y,rfl,hout1,_⟩:=so1 w h1
   have hdl : dangerRun (u'++[y]).dropLast≤2:=by
     rw [dl_snoc]
     apply Classical.byContradiction;intro hgt
     have h3' : dangerRun u'=3:=by have:=hle3 u';omega
     have:=dr_dm u' [y] h3';omega
   rcases sr_le (u'++[y]) [] hzf hdl with ⟨k,hk,hrk,hsk⟩
   simp only [List.append_nil,hc0] at hrk hsk
   have hrev : (scanOut (u'++[y])).reverse=s0::(scanMids 0 u').reverse:=by
     rw [hout1,List.reverse_append];rfl
   have hlen : (scanMids 0 u').reverse.length=u'.length:=by simp [sml]
   have hc1_ : scanCfg (u'++[y]) []=⟨A,s0::(scanMids 0 u').reverse,s0,[]⟩:=by
     simp [scanCfg,h1,scanState,hrev]
   have h12s : ∀ (L : List Sym) (p : Int), 1≤p →
       ∀ j<12, ∀ d e, runP j (⟨A,s0::L,s0,[]⟩, p+1)=some (d, e)→1≤e:=by
     intro L p hp j hj d e hrun
     rcases (show j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6 ∨
                  j=7∨j=8∨j=9∨j=10∨j=11 by omega) with
       rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
       (simp only [runP, stepP, coyote, map_some, move, bind_some,
         some.injEq, Prod.mk.injEq] at hrun;omega)
   cases hL : (scanMids 0 u').reverse with
  |nil =>
     have h12 : runP 12 (⟨A,[s0],s0,[]⟩, 2)=some (⟨A,[],s0,[s2,s1,s1,s2,s2]⟩, 0):=by
       simp [runP,stepP,coyote,move]
     have hpeq : ((u'++[y]).length : Int)+1=2:=by
       rw [hL] at hlen;simp at hlen ⊢;omega
     refine ⟨k+12, by rw [hL] at hlen;simp at hlen hk ⊢;omega, ⟨A,[],s0,[s2,s1,s1,s2,s2]⟩, ?_, ?_⟩
     · rw [rp_add,hrk,bind_some,hpeq,hc1_,hL,h12]
     · intro j hj d e hrun
       by_cases hj1 : j≤k
       · exact hsk j hj1 d e hrun
       · have hsp : j=k+(j - k):=by omega
         rw [hsp,rp_add,hrk,bind_some,hpeq,hc1_,hL] at hrun
         exact h12s [] 1 (by omega) (j - k) (by omega) d e hrun
  |cons x l' =>
     have hxne : x ≠ s0:=by
       apply sm_ne0 0 u' (fun z hz=>hzf z (by simp [hz]))
       have : x ∈ (scanMids 0 u').reverse:=by rw [hL];simp
       exact List.mem_reverse.mp this
     have hl'ne : ∀ z ∈ l', z ≠ s0:=by
       intro z hz;apply sm_ne0 0 u' (fun z hz=>hzf z (by simp [hz]))
       have : z ∈ (scanMids 0 u').reverse:=by rw [hL];simp [hz]
       exact List.mem_reverse.mp this
     have h12 : runP 12 (⟨A,s0::x::l',s0,[]⟩, ((x::l').length : Int)+2) =
         some (⟨A,l',x,[s2,s1,s1,s2,s2]⟩, (l'.length : Int)+1):=by
       simp [runP,stepP,coyote,move];omega
     have hpeq : ((u'++[y]).length : Int)+1=((x::l').length : Int)+2:=by
       rw [hL] at hlen;simp at hlen ⊢;omega
     obtain ⟨hSw,hss⟩:=asw l' x [s2,s1,s1,s2,s2] hxne hl'ne
     refine ⟨k+(12+(l'.length+1)), by rw [hL] at hlen;simp at hlen hk ⊢;omega, ⟨A,[],s0,l'.reverse.map flipSym++flipSym x::[s2,s1,s1,s2,s2]⟩, ?_, ?_⟩
     · rw [rp_add, hrk, bind_some, hpeq, hc1_, hL, rp_add, h12,
           bind_some, hSw]
     · intro j hj d e hrun
       by_cases hj1 : j≤k
       · exact hsk j hj1 d e hrun
       · have hsp : j=k+(j - k):=by omega
         rw [hsp,rp_add,hrk,bind_some,hpeq,hc1_,hL] at hrun
         by_cases hj2 : j - k<12
         · exact h12s (x::l') ((x::l').length+1) (by omega) (j - k) hj2 d e hrun
         · have hsp2 : j - k=12+(j - k - 12):=by omega
           rw [hsp2,rp_add,h12,bind_some] at hrun
           exact hss (j - k - 12) (by omega) d e hrun
 ·
   left
   have hdl : dangerRun w.dropLast≤2:=by
     apply Classical.byContradiction;intro hgt
     have h3' : dangerRun w.dropLast=3:=by have:=hle3 w.dropLast;omega
     have hex : ∀ (l : List Sym), l ≠ []→∃ u y, l=u++[y]∧l.dropLast=u:=by
       intro l;induction l with
      |nil=>intro h;contradiction
      |cons a tl ih =>
         intro _;cases tl with
        |nil=>exact ⟨[],a,rfl,rfl⟩
        |cons b tl'=>rcases ih (by simp) with ⟨u,y,h1',h2'⟩;exact ⟨a::u,y,by simp [h1'],by simp [List.dropLast,h2']⟩
     rcases hex w hwne with ⟨u,y,hwu,hdu⟩
     rw [hdu] at h3'
     have:=dr_dm u [y] h3'
     rw [← hwu] at this;omega
   rcases sr_le w [] hzf hdl with ⟨k,hk,hrk,hsk⟩
   simp only [List.append_nil,hc0] at hrk hsk
   refine ⟨h2,k,hk,hrk,hsk,?_⟩
   unfold scanCfg;simp [h2,scanState,stepP,coyote]
 ·
   right
   refine ⟨by unfold Dangerous;omega,?_⟩
   have hfirst : ∀ (l : List Sym), (∀ z ∈ l, z ≠ s0)→dangerRun l=3 →
       ∃ u1 y rest, l=(u1++[y])++rest∧dangerRun u1=2∧y=s2:=by
     intro l
     suffices h : ∀ n (l : List Sym), l.length=n→(∀ z ∈ l, z ≠ s0)→dangerRun l=3 →
         ∃ u1 y rest, l=(u1++[y])++rest∧dangerRun u1=2∧y=s2 by
       exact h l.length l rfl
     intro n
     induction n with
    |zero=>intro l hl _ h3';cases l with|nil=>simp [dangerRun] at h3'|cons _ _=>simp at hl
    |succ m ih =>
       intro l hl hzf' h3'
       have hne' : l ≠ []:=by intro h;subst h;simp at hl
       have hex : ∀ (xs : List Sym), xs ≠ []→∃ u' z, xs=u'++[z]:=by
         intro xs;induction xs with
        |nil=>intro h;contradiction
        |cons a tl ih' =>
           intro _;cases tl with
          |nil=>exact ⟨[],a,rfl⟩
          |cons b tl'=>rcases ih' (by simp) with ⟨u',z,h⟩;exact ⟨a::u',z,by simp [h]⟩
       rcases hex l hne' with ⟨u',z,rfl⟩
       have hz_ne : z ≠ s0:=hzf' z (by simp)
       by_cases hu'3 : dangerRun u'=3
       · rcases ih u' (by simp at hl;omega) (fun a ha=>hzf' a (by simp [ha])) hu'3 with ⟨u1,y,rest,hu1,h2',hy'⟩
         exact ⟨u1,y,rest++[z],by rw [hu1];simp [List.append_assoc],h2',hy'⟩
       · rw [wlb_dangerRun_snoc] at h3'
         have hu'le:=hle3 u'
         have h2' : dangerRun u'=2∧z=s2:=by
           rcases (show dangerRun u'=0∨dangerRun u'=1∨dangerRun u'=2 by omega) with h|h|h
           · rw [h] at h3';cases z with|s0=>exact absurd rfl hz_ne|s1=>simp [dangerStep] at h3'|s2=>simp [dangerStep] at h3'
           · rw [h] at h3';cases z with|s0=>exact absurd rfl hz_ne|s1=>simp [dangerStep] at h3'|s2=>simp [dangerStep] at h3'
           · rw [h] at h3';cases z with|s0=>exact absurd rfl hz_ne|s1=>exact absurd h3' (by decide)|s2=>exact ⟨h,rfl⟩
         exact ⟨u',z,[],by simp,h2'.1,h2'.2⟩
   rcases hfirst w hzf h3 with ⟨u1,y,rest,rfl,hu1_2,rfl⟩
   have hzf_u : ∀ z ∈ u1++[s2], z ≠ s0:=fun z hz=>hzf z (List.mem_append.mpr (Or.inl hz))
   have hdl_u : dangerRun (u1++[s2]).dropLast≤2:=by rw [dl_snoc,hu1_2];omega
   rcases sr_le (u1++[s2]) rest hzf_u hdl_u with ⟨k,hk,hrk,hsk⟩
   rw [hc0] at hrk hsk
   have hu3 : dangerRun (u1++[s2])=3:=by rw [wlb_dangerRun_snoc,hu1_2];simp [dangerStep]
   obtain ⟨u',x,hu1_eq,_,hmids1⟩:=so2 u1 hu1_2
   have hrev : (scanOut (u1++[s2])).reverse=s2::s2::(scanMids 0 u').reverse:=by
     rw [so_sn,hmids1,hu1_2,List.append_assoc];simp [scanLast,scanMid,List.reverse_append]
   have hlen_u' : (scanMids 0 u').reverse.length=u'.length:=by simp [sml]
   have hlen_u1 : (u1++[s2]).length=u'.length+2:=by rw [hu1_eq];simp
   have hpeq : ((u1++[s2]).length : Int)+1=((scanMids 0 u').reverse.length : Int)+3:=by
     rw [hlen_u1,hlen_u'];omega
   have hl_ne : ∀ z ∈ s2::(scanMids 0 u').reverse, z ≠ s0:=by
     intro z hz;simp only [List.mem_cons] at hz
     rcases hz with rfl|hz
     · decide
     · apply sm_ne0 0 u' (fun a ha=>hzf a (by rw [hu1_eq];simp [ha]))
       exact List.mem_reverse.mp hz
   cases rest with
  |nil =>
     have h3s : runP 3 (scanCfg (u1++[s2]) [], ((scanMids 0 u').reverse.length : Int)+3) =
         some (⟨A,s2::(scanMids 0 u').reverse,s2,[s2,s2]⟩,
               ((s2::(scanMids 0 u').reverse).length : Int)+1):=by
       simp [scanCfg,hu3,scanState,hrev,runP,stepP,coyote,move];omega
     obtain ⟨hSw,hss⟩:=asw (s2::(scanMids 0 u').reverse) s2 [s2,s2] (by decide) hl_ne
     refine ⟨k+(3+((s2::(scanMids 0 u').reverse).length+1)), ?_, ⟨A,[],s0,(s2::(scanMids 0 u').reverse).reverse.map flipSym++flipSym s2::[s2,s2]⟩, ?_, ?_⟩
     · simp [hu1_eq,hlen_u'] at hk ⊢;omega
     · rw [rp_add,hrk,bind_some,hpeq,rp_add,h3s,bind_some,hSw]
     · intro j hj d e hrun
       by_cases hj1 : j≤k
       · exact hsk j hj1 d e hrun
       · have hsp : j=k+(j - k):=by omega
         rw [hsp,rp_add,hrk,bind_some,hpeq] at hrun
         by_cases hj2 : j - k<3
         · rcases (show j - k=0∨j - k=1∨j - k=2 by omega) with h'|h'|h' <;>
             (rw [h'] at hrun;simp [scanCfg,hu3,scanState,hrev,runP,stepP,coyote,move] at hrun;omega)
         · have hsp2 : j - k=3+(j - k - 3):=by omega
           rw [hsp2,rp_add,h3s,bind_some] at hrun
           exact hss (j - k - 3) (by omega) d e hrun
  |cons rx rt =>
     have hrx : rx ≠ s0:=hzf rx (by simp)
     have h1s : runP 1 (scanCfg (u1++[s2]) (rx::rt), ((scanMids 0 u').reverse.length : Int)+3) =
         some (⟨A,s2::(scanMids 0 u').reverse,s2,flipSym rx::rt⟩,
               ((s2::(scanMids 0 u').reverse).length : Int)+1):=by
       cases rx with
      |s0=>exact absurd rfl hrx
      |s1=>simp [scanCfg,hu3,scanState,hrev,flipSym,runP,stepP,coyote,move];omega
      |s2=>simp [scanCfg,hu3,scanState,hrev,flipSym,runP,stepP,coyote,move];omega
     obtain ⟨hSw,hss⟩:=asw (s2::(scanMids 0 u').reverse) s2 (flipSym rx::rt) (by decide) hl_ne
     refine ⟨k+(1+((s2::(scanMids 0 u').reverse).length+1)), ?_, ⟨A,[],s0,(s2::(scanMids 0 u').reverse).reverse.map flipSym++flipSym s2::flipSym rx::rt⟩, ?_, ?_⟩
     · simp [hu1_eq,hlen_u'] at hk ⊢;omega
     · rw [rp_add,hrk,bind_some,hpeq,rp_add,h1s,bind_some,hSw]
     · intro j hj d e hrun
       by_cases hj1 : j≤k
       · exact hsk j hj1 d e hrun
       · have hsp : j=k+(j - k):=by omega
         rw [hsp,rp_add,hrk,bind_some,hpeq] at hrun
         have hj2 : 1≤j - k:=by omega
         have hsp2 : j - k=1+(j - k - 1):=by omega
         rw [hsp2,rp_add,h1s,bind_some] at hrun
         exact hss (j - k - 1) (by omega) d e hrun
private theorem wlb_twoOne_length (t : Nat) : (twoOne t).length=2*t:=by
 induction t with
 |zero=>rfl
 |succ k ih=>simp [twoOne,ih];omega
private theorem ts1 (k : Nat) (c : Config)
   (hc : At k c 0) (hA : c.state=A) (hs1 : c.head=s1) (hR : c.right ≠ []) :
   ∃ turn e1 c' L1,
     At (k+c.left.length+1) turn (-(c.left.length : Int) - 1) ∧
     turn.width=c.width+1 ∧
     At (k+3*c.left.length+2) e1 0 ∧
     At (k+3*c.left.length+3) c' 1 ∧
     c'.state=C ∧
     c'.left=s2::L1 ∧
     L1.length=c.left.length+1 ∧
     c'.head::c'.right=c.right ∧
     c'.width=c.width+1:=by
 have hInv:=LeftRegionInvariant k c 0 hc
 have hAlt : ∀ i, i<c.left.length →
     c.left.getD i s0=if (c.left.length - 1 - i) % 2=0 then s1 else s2:=by
   intro i hi;exact hInv.1 i hi (by omega)
 have heven : c.left.length % 2=0:=(hInv.2.1 (by omega)).2.1 hA hs1
 obtain ⟨t,ht⟩ : ∃ t, c.left.length=2*t:=⟨c.left.length / 2,by omega⟩
 have hleft : c.left=twoOne t:=le21 t c.left ht hAlt
 cases hR_eq : c.right with
 |nil=>contradiction
 |cons rx rxs =>
   have hc_eq : c=⟨A,twoOne t,s1,rx::rxs⟩:=by cases c;simp_all
   have hS:=swlp t (rx::rxs) 0 (by omega)
   have hT : runP 1 (⟨A,[],s1,oneTwo t++(rx::rxs)⟩, -(2*(t : Int))) =
       some (⟨A,[],s0,twoOne t++(s2::rx::rxs)⟩, -(2*(t : Int)) - 1):=by
     simp [runP,stepP,coyote,move]
     rw [← List.cons_append,s2_ot,List.append_assoc];rfl
   have hW:=wrp t [] (s2::rx::rxs) (-(2*(t : Int)) - 1) (by omega)
   have hE : runP 1 (⟨A,twoOne t++[],s0,s2::rx::rxs⟩, -1) =
       some (⟨B,s1::twoOne t,s2,rx::rxs⟩, 0):=by
     simp [runP,stepP,coyote,move]
   have hC : runP 1 (⟨B,s1::twoOne t,s2,rx::rxs⟩, 0) =
       some (⟨C,s2::s1::twoOne t,rx,rxs⟩, 1):=by
     simp [runP,stepP,coyote,move]
   have htt : runP (2*t+1) (c, 0) =
       some (⟨A,[],s0,twoOne t++(s2::rx::rxs)⟩, -(2*(t : Int)) - 1):=by
     rw [hc_eq,rp_add,hS.1];simp only [bind_some,Int.zero_sub,hT]
   have hte1 : runP (6*t+2) (c, 0) =
       some (⟨B,s1::twoOne t,s2,rx::rxs⟩, 0):=by
     rw [show 6*t+2=(2*t+1)+4*t+1 by omega,
         rp_add, rp_add, htt]
     simp only [bind_some]
     have hW1 : runP (4*t) (⟨A,[],s0,twoOne t++(s2::rx::rxs)⟩, -(2*(t : Int)) - 1) =
         some (⟨A,twoOne t++[],s0,s2::rx::rxs⟩, -1):=by
       rw [hW.1];congr 2;omega
     rw [hW1];simp only [bind_some,hE]
   have h_to_c' : runP (6*t+3) (c, 0) =
       some (⟨C,s2::s1::twoOne t,rx,rxs⟩, 1):=by
     rw [show 6*t+3=(6*t+2)+1 by omega,rp_add,hte1]
     simp only [bind_some,hC]
   refine ⟨⟨A,[],s0,twoOne t++(s2::rx::rxs)⟩,
           ⟨B,s1::twoOne t,s2,rx::rxs⟩,
           ⟨C,s2::s1::twoOne t,rx,rxs⟩,
           s1::twoOne t,
     ?_, ?_, ?_, ?_, rfl, rfl, ?_, rfl, ?_⟩
   · have:=at_add k (2*t+1) c _ 0 _ hc htt
     simpa [ht,Nat.add_assoc] using this
   · rw [hc_eq];simp [Config.width,wlb_twoOne_length];omega
   · have:=at_add k (6*t+2) c _ 0 0 hc hte1
     have heq : k+3*c.left.length+2=k+(6*t+2):=by omega
     rwa [heq]
   · have:=at_add k (6*t+3) c _ 0 1 hc h_to_c'
     have heq : k+3*c.left.length+3=k+(6*t+3):=by omega
     rwa [heq]
   · simp [wlb_twoOne_length,ht]
   · rw [hc_eq];simp [Config.width,wlb_twoOne_length];omega
private theorem ts2 (k : Nat) (c : Config)
   (hc : At k c 0) (hA : c.state=A) (hs2 : c.head=s2) (hR : c.right ≠ []) :
   ∃ turn d' c',
     At (k+c.left.length+1) turn (-(c.left.length : Int) - 1) ∧
     turn.width=c.width+1 ∧
     At (k+3*c.left.length+3) d' 0 ∧
     At (k+3*c.left.length+4) c' 1 ∧
     c'.state=B ∧
     c'.left.length=c.left.length+2 ∧
     c'.head::c'.right=c.right ∧
     c'.width=c.width+1:=by
 have hInv:=LeftRegionInvariant k c 0 hc
 have hAlt : ∀ i, i<c.left.length →
     c.left.getD i s0=if (c.left.length - 1 - i) % 2=0 then s1 else s2:=by
   intro i hi;exact hInv.1 i hi (by omega)
 have hodd : c.left.length % 2=1:=(hInv.2.1 (by omega)).2.2.2.1 hA hs2
 obtain ⟨t,ht⟩ : ∃ t, c.left.length=2*t+1:=⟨c.left.length / 2,by omega⟩
 have hleft : c.left=s1::twoOne t:=les121 t c.left ht hAlt
 cases hR_eq : c.right with
 |nil=>contradiction
 |cons rx rxs =>
   have hc_eq : c=⟨A,s1::twoOne t,s2,rx::rxs⟩:=by cases c;simp_all
   have hStep0 : runP 1 (c, 0)=some (⟨A,twoOne t,s1,s1::rx::rxs⟩, -1):=by
     rw [hc_eq];simp [runP,stepP,coyote,move]
   have hS:=swlp t (s1::rx::rxs) (-1) (by omega)
   have hT : runP 1 (⟨A,[],s1,oneTwo t++(s1::rx::rxs)⟩, -1 - 2*(t : Int)) =
       some (⟨A,[],s0,twoOne (t+1)++(rx::rxs)⟩, -1 - 2*(t : Int) - 1):=by
     simp [runP,stepP,coyote,move]
     have hr : s2::(oneTwo t++(s1::rx::rxs))=twoOne (t+1)++(rx::rxs):=by
       rw [← List.cons_append, s2_ot,
           show (s1::rx::rxs)=[s1]++(rx::rxs) from rfl,
           List.append_assoc, ← List.append_assoc [s2] [s1],
           show ([s2]++[s1] : List Sym)=[s2,s1] from rfl,
           ← List.append_assoc, to_snoc]
     rw [hr]
   have hW:=wrp (t+1) [] (rx::rxs) (-1 - 2*(t : Int) - 1) (by omega)
   have hB : runP 1 (⟨A,twoOne (t+1)++[],s0,rx::rxs⟩, 0) =
       some (⟨B,s1::twoOne (t+1),rx,rxs⟩, 1):=by
     simp [runP,stepP,coyote,move]
   have htt : runP (2*t+2) (c, 0) =
       some (⟨A,[],s0,twoOne (t+1)++(rx::rxs)⟩, -1 - 2*(t : Int) - 1):=by
     rw [show 2*t+2=1+2*t+1 by omega,rp_add,rp_add,hStep0]
     simp only [bind_some,hS.1,hT]
   have h_to_d' : runP (6*t+6) (c, 0) =
       some (⟨A,twoOne (t+1)++[],s0,rx::rxs⟩, 0):=by
     rw [show 6*t+6=(2*t+2)+4*(t+1) by omega,rp_add,htt]
     simp only [bind_some]
     rw [hW.1];congr 2;omega
   have h_to_c' : runP (6*t+7) (c, 0) =
       some (⟨B,s1::twoOne (t+1),rx,rxs⟩, 1):=by
     rw [show 6*t+7=(6*t+6)+1 by omega,rp_add,h_to_d']
     simp only [bind_some,hB]
   refine ⟨⟨A,[],s0,twoOne (t+1)++(rx::rxs)⟩,
           ⟨A,twoOne (t+1)++[],s0,rx::rxs⟩,
           ⟨B,s1::twoOne (t+1),rx,rxs⟩,
           ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_⟩
   · have:=at_add k (2*t+2) c _ 0 _ hc htt
     have heq1 : k+c.left.length+1=k+(2*t+2):=by omega
     have heq2 : -(c.left.length : Int) - 1=-1 - 2*(t : Int) - 1:=by omega
     rw [heq1,heq2];exact this
   · rw [hc_eq];simp [Config.width,wlb_twoOne_length];omega
   · have:=at_add k (6*t+6) c _ 0 0 hc h_to_d'
     have heq : k+3*c.left.length+3=k+(6*t+6):=by omega
     rwa [heq]
   · have:=at_add k (6*t+7) c _ 0 1 hc h_to_c'
     have heq : k+3*c.left.length+4=k+(6*t+7):=by omega
     rwa [heq]
   · simp [wlb_twoOne_length,ht];omega
   · rw [hc_eq];simp [Config.width,wlb_twoOne_length];omega
private theorem wlb_width_step_ge (c c' : Config) (p q : Int)
   (h : stepP (c, p)=some (c', q)) : c.width≤c'.width:=by
 rcases c with ⟨s,l,x,r⟩
 cases s <;> cases x <;> cases l <;> cases r <;>
   simp [stepP,coyote,move,Config.width] at h ⊢
 all_goals (rcases h with ⟨rfl,rfl⟩;simp <;> omega)
private theorem wm (n m : Nat) (c d : Config) (p q : Int)
   (hle : n≤m) (hn : At n c p) (hm : At m d q) : c.width≤d.width:=by
 have hrun : runP (m - n) (c, p)=some (d, q):=by
   apply runP_of_at_add n (m - n) c d p q hn;rwa [Nat.add_sub_of_le hle]
 suffices ∀ k (c d : Config) (p q : Int), runP k (c, p)=some (d, q)→c.width≤d.width from
   this (m - n) c d p q hrun
 intro k
 induction k with
 |zero=>intro c d p q h;simp [runP] at h;rcases h with ⟨rfl,_⟩;omega
 |succ k' ih =>
   intro c d p q h
   simp only [runP] at h
   cases hst : stepP (c, p) with
  |none=>rw [hst] at h;simp at h
  |some cp' =>
     rw [hst] at h;simp only [bind_some] at h
     exact Nat.le_trans (wlb_width_step_ge c cp'.1 p cp'.2 hst) (ih cp'.1 d cp'.2 q h)
private theorem aor (n : Nat) (c : Config) (h : run coyote n init=some c) :
   ∃ p, At n c p:=by
 suffices ∀ k (a b : Config) (p : Int), run coyote k a=some b →
     ∃ q, runP k (a, p)=some (b, q) from this n init c 0 h
 intro k
 induction k with
 |zero=>intro a b p h;simp [run] at h;subst h;exact ⟨p,rfl⟩
 |succ k' ih =>
   intro a b p h
   simp only [run] at h
   cases hs : step coyote a with
  |none=>rw [hs] at h;simp at h
  |some a' =>
     rw [hs] at h;simp only [bind_some] at h
     have hsp : ∃ p', stepP (a, p)=some (a', p'):=by
       unfold stepP;unfold step at hs
       cases hc : coyote a.state a.head with
      |none=>rw [hc] at hs;simp at hs
      |some tr =>
         rw [hc] at hs;simp only [map_some,some.injEq] at hs
         subst hs;exact ⟨_,rfl⟩
     rcases hsp with ⟨p',hp'⟩
     rcases ih a' b p' h with ⟨q,hq⟩
     exact ⟨q,by simp [runP,hp',hq]⟩
private def wlb_check_upto : Nat→Option Config→Bool
 |0, some c=>decide (2*0≤3*c.width ^ 2)
 |0, none=>true
 |n+1, some c =>
   decide (2*(n+1)≤3*c.width ^ 2) && wlb_check_upto n (run coyote n init)
 |n+1, none=>wlb_check_upto n (run coyote n init)
private def cl : Nat→Nat→Config→Bool
 |0, _, _=>true
 |fuel+1, k, c =>
   decide (2*k≤3*c.width ^ 2) &&
   match step coyote c with
  |none=>true
  |some c'=>cl fuel (k+1) c'
private theorem cls : ∀ fuel k c,
   cl fuel k c=true →
   ∀ j<fuel, ∀ d, run coyote j c=some d→2*(k+j)≤3*d.width ^ 2:=by
 intro fuel
 induction fuel with
 |zero=>intro k c _ j hj;omega
 |succ fuel' ih =>
   intro k c hchk j hj d hrun
   simp only [cl,Bool.and_eq_true,decide_eq_true_eq] at hchk
   cases j with
  |zero =>
     simp [run] at hrun;subst hrun;simpa using hchk.1
  |succ j' =>
     simp only [run] at hrun
     cases hs : step coyote c with
    |none=>rw [hs] at hrun;simp at hrun
    |some c' =>
       rw [hs] at hrun hchk;simp only [bind_some] at hrun
       have:=ih (k+1) c' hchk.2 j' (by omega) d hrun
       omega
private theorem early (n : Nat) (hn : n≤63) (c : Config) (p : Int) (hat : At n c p) :
   2*n≤3*c.width ^ 2:=by
 have hchk : cl 64 0 init=true:=by decide
 have hrun : run coyote n init=some c:=by
   suffices ∀ k (a b : Config) (p q : Int), runP k (a, p)=some (b, q)→run coyote k a=some b from
     this n init c 0 p hat
   intro k;induction k with
  |zero=>intro a b p q h;simp [runP] at h;rcases h with ⟨rfl,_⟩;rfl
  |succ k' ih =>
     intro a b p q h;simp only [runP] at h
     cases hst : stepP (a, p) with
    |none=>rw [hst] at h;simp at h
    |some ap' =>
       rw [hst] at h;simp only [bind_some] at h
       have hs : step coyote a=some ap'.1:=by
         unfold stepP at hst;unfold step
         cases hc : coyote a.state a.head with
        |none=>rw [hc] at hst;simp at hst
        |some tr=>rw [hc] at hst;simp at hst;rcases hst with ⟨rfl,_⟩;rfl
       simp [run,hs,ih ap'.1 b ap'.2 q h]
 have:=cls 64 0 init hchk n (by omega) c hrun
 simpa using this
private theorem wlb_hi_step_ge (c c' : Config) (p q : Int)
   (h : stepP (c, p)=some (c', q)) : c.hiCell p≤c'.hiCell q:=by
 rcases c with ⟨s,l,x,r⟩
 cases s <;> cases x <;> cases l <;> cases r <;>
   simp [stepP,coyote,move,Config.hiCell] at h ⊢
 all_goals (rcases h with ⟨rfl,rfl⟩;simp <;> omega)
private theorem wlb_hi_mono (n m : Nat) (c d : Config) (p q : Int)
   (hle : n≤m) (hn : At n c p) (hm : At m d q) : c.hiCell p≤d.hiCell q:=by
 have hrun : runP (m - n) (c, p)=some (d, q):=by
   apply runP_of_at_add n (m - n) c d p q hn;rwa [Nat.add_sub_of_le hle]
 suffices ∀ k (c d : Config) (p q : Int), runP k (c, p)=some (d, q)→c.hiCell p≤d.hiCell q from
   this (m - n) c d p q hrun
 intro k
 induction k with
 |zero=>intro c d p q h;simp [runP] at h;rcases h with ⟨rfl,rfl⟩;omega
 |succ k' ih =>
   intro c d p q h
   simp only [runP] at h
   cases hst : stepP (c, p) with
  |none=>rw [hst] at h;simp at h
  |some cp' =>
     rw [hst] at h;simp only [bind_some] at h
     exact Int.le_trans (wlb_hi_step_ge c cp'.1 p cp'.2 hst) (ih cp'.1 d cp'.2 q h)
private theorem at_62 :
   At 62 ⟨A,[s2,s1,s2,s1],s0,[s1,s1,s2,s1,s1,s2,s2]⟩ 0:=by
 have h1 : runP 15 (⟨B,[s1,s2,s1],s1,[s2,s2]⟩, 1) =
     some (⟨A,[s2,s2,s1,s1,s1,s1,s2,s1],s1,[s2]⟩, 6):=rfl
 have h2 : runP 15 (⟨A,[s2,s2,s1,s1,s1,s1,s2,s1],s1,[s2]⟩, 6) =
     some (⟨C,[s2,s1,s2,s1],s2,[s2,s2,s1,s1,s2,s2]⟩, 1):=rfl
 have h3 : runP 15 (⟨C,[s2,s1,s2,s1],s2,[s2,s2,s1,s1,s2,s2]⟩, 1) =
     some (⟨A,[s2,s1,s2,s1],s0,[s1,s1,s2,s1,s1,s2,s2]⟩, 0):=rfl
 have ha1:=at_add 17 15 _ _ 1 6 at_17 h1
 have ha2:=at_add 32 15 _ _ 6 1 ha1 h2
 exact at_add 47 15 _ _ 1 0 ha2 h3
private theorem at_63 :
   At 63 ⟨B,[s1,s2,s1,s2,s1],s1,[s1,s2,s1,s1,s2,s2]⟩ 1 :=
 at_add 62 1 _ _ 0 1 at_62 rfl
private theorem cstep (n0 : Nat) (d0 b0 : Config)
   (hge : 63≤n0) (hd0 : At (n0 - 1) d0 0) (hb0 : At n0 b0 1) (hb0B : b0.state=B)
   (hinv : 2*n0+2*(b0.left.length - 1)+8*(b0.right.length+1)+30≤3*b0.width ^ 2) :
   ∀ n c p, n0≤n→At n c p →
     (2*n≤3*c.width ^ 2) ∨
     (∃ n1 d1 b1, n0<n1∧n1≤n∧At (n1 - 1) d1 0∧At n1 b1 1∧b1.state=B ∧
       2*n1+2*(b1.left.length - 1)+8*(b1.right.length+1)+30≤3*b1.width ^ 2):=by
 intro n c p hle hat
 have hsd0 : stepP (d0, 0)=some (b0, 1):=by
   have:=runP_of_at_add (n0 - 1) 1 d0 b0 0 1 hd0 (by simpa [Nat.sub_add_cancel (by omega : 1≤n0)] using hb0)
   simpa [runP] using this
 have hbl1g : 1≤b0.left.length:=by
   cases d0 with
  |mk st l x r =>
     cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP,coyote,move] at hsd0
     all_goals
       first
      |(rcases hsd0 with ⟨_,hpos⟩;omega)
      |(rcases hsd0 with ⟨rfl,_⟩;simp)
 have hb0h : 7≤b0.right.length+1:=by
   have hmono:=wlb_hi_mono 63 n0 _ b0 1 1 hge at_63 hb0
   simp [Config.hiCell] at hmono;omega
 have hb0w : b0.width=(b0.left.length - 1)+(b0.right.length+1)+1:=by
   simp [Config.width];omega
 let L:=b0.left.length - 1
 let h:=b0.right.length+1
 let w:=b0.width
 have hzf : ∀ z ∈ (b0.head::b0.right), z ≠ s0 :=
   EntryWordsZeroFree (n0 - 1) b0 d0 hd0
     (by simpa [Nat.sub_add_cancel (by omega : 1≤n0)] using hb0) hb0B (by omega)
 have hbv_cases:=bv_le (b0.head::b0.right) (by simp) hzf
 rcases hbv_cases with ⟨_,k,hk,hrk,hsk,hhalt⟩|⟨_,mB,hmB,v0',hrm,hsm⟩
 ·
   have hframe:=RunFrame k B b0.head b0.right b0.left (scanCfg (b0.head::b0.right) [])
     (((b0.head::b0.right).length : Int)+1) hrk hsk
   have hb0_eq : b0=⟨B,b0.left,b0.head,b0.right⟩:=by cases b0;simp only at hb0B;subst hb0B;rfl
   rw [← hb0_eq] at hframe
   have hhalt_full : stepP (⟨(scanCfg (b0.head::b0.right) []).state,
       (scanCfg (b0.head::b0.right) []).left++b0.left,
       (scanCfg (b0.head::b0.right) []).head,
       (scanCfg (b0.head::b0.right) []).right⟩,
       (((b0.head::b0.right).length : Int)+1))=none:=by
     unfold stepP at hhalt ⊢
     cases hcoy : coyote (scanCfg (b0.head::b0.right) []).state (scanCfg (b0.head::b0.right) []).head with
    |none=>simp
    |some tr=>rw [hcoy] at hhalt;simp at hhalt
   have hn_le : n≤n0+k:=by
     apply Classical.byContradiction;intro hgt
     have hrun_n:=runP_of_at_add n0 (n - n0) b0 c 1 p hb0 (by rwa [Nat.add_sub_of_le hle])
     rw [show n - n0=k+1+(n - n0 - k - 1) by omega,
         rp_add, rp_add, hframe] at hrun_n
     simp only [bind_some,runP] at hrun_n
     rw [hhalt_full] at hrun_n
     simp at hrun_n
   have hw_le:=wm n0 n b0 c 1 p hle hb0 hat
   have hw_sq : b0.width ^ 2≤c.width ^ 2:=Nat.pow_le_pow_left hw_le 2
   left
   simp only [List.length_cons] at hk
   omega
 ·
   simp only [List.length_cons] at hmB
   simp only [List.headD_cons,List.tail_cons] at hrm hsm
   have hmB_pos : 1≤mB:=by
     cases mB with
    |zero=>simp [runP] at hrm
    |succ _=>omega
   have hv0_ex : ∃ u0 v0, At (n0+mB - 1) u0 1∧At (n0+mB) v0 0∧v0.left.length=L:=by
     have hsp : mB=(mB - 1)+1:=by omega
     rw [hsp,rp_add] at hrm
     cases hprev : runP (mB - 1) (⟨B,[],b0.head,b0.right⟩, 1) with
    |none=>rw [hprev] at hrm;simp at hrm
    |some cm =>
       rcases cm with ⟨cm_c,cm_p⟩
       rw [hprev] at hrm
       have hst_cm : stepP (cm_c, cm_p)=some (v0', 0):=by
         simp only [bind_some,runP] at hrm
         cases hs : stepP (cm_c, cm_p) with
        |none=>rw [hs] at hrm;simp at hrm
        |some xy=>rw [hs] at hrm;simpa [runP] using hrm
       have hcm_p : cm_p=1:=by
         have hge1:=hsm (mB - 1) (by omega) cm_c cm_p hprev
         have hdp:=stepP_pos cm_c v0' cm_p 0 hst_cm
         omega
       subst hcm_p
       have hlen0 : cm_c.left.length=0:=by
         have:=left_len_run_at (mB - 1) B b0.head b0.right 1 cm_c 1
           hprev (fun j hj d e hd=>hsm j (by omega) d e hd)
         simpa using this
       have hcm_nil : cm_c.left=[]:=List.eq_nil_of_length_eq_zero hlen0
       have hfr:=RunFrame (mB - 1) B b0.head b0.right b0.left cm_c 1
         hprev (fun j hj d e hd=>hsm j (by omega) d e hd)
       have hb0_eq : b0=⟨B,b0.left,b0.head,b0.right⟩:=by cases b0;simp only at hb0B;subst hb0B;rfl
       rw [← hb0_eq] at hfr
       have hu0 : At (n0+mB - 1) ⟨cm_c.state,cm_c.left++b0.left,cm_c.head,cm_c.right⟩ 1:=by
         have:=at_add n0 (mB - 1) b0 _ 1 1 hb0 hfr
         have heq : n0+mB - 1=n0+(mB - 1):=by omega
         rwa [heq]
       have hst_full : ∃ v0, stepP (⟨cm_c.state,cm_c.left++b0.left,cm_c.head,cm_c.right⟩, 1)=some (v0, 0) ∧
           v0.left.length=L:=by
         cases cm_c with
        |mk st l x r =>
           simp only at hcm_nil;subst hcm_nil
           cases hbl_eq : b0.left with
          |nil=>rw [hbl_eq] at hbl1g;simp at hbl1g
          |cons bl0 bls =>
             cases st <;> cases x <;> simp [stepP,coyote,move] at hst_cm ⊢
             all_goals
               first
              |(rcases hst_cm with ⟨_,hpos⟩;omega)
              |(simp [L,hbl_eq])
       rcases hst_full with ⟨v0,hv0_st,hv0l⟩
       have hv0_at : At (n0+mB) v0 0:=by
         have:=at_add (n0+mB - 1) 1 _ v0 1 0 hu0 (by simpa [runP] using hv0_st)
         simpa [Nat.sub_add_cancel (by omega : 1≤n0+mB)] using this
       exact ⟨_,v0,hu0,hv0_at,hv0l⟩
   rcases hv0_ex with ⟨u0,v0,hu0,hv0,hv0l⟩
   have hinv' : 2*n0+2*L+8*h+30≤3*w ^ 2:=hinv
   by_cases hp1 : n<n0+mB+L+1
   · left
     have hw_le:=wm n0 n b0 c 1 p hle hb0 hat
     have hw_sq : w ^ 2≤c.width ^ 2:=Nat.pow_le_pow_left hw_le 2
     omega
   ·
     have hv0A : v0.state=A:=ExitInA (n0+mB - 1) v0 u0 hu0
       (by simpa [Nat.sub_add_cancel (by omega : 1≤n0+mB)] using hv0)
     have hv0h:=ehnz (n0+mB - 1) u0 v0 hu0
       (by simpa [Nat.sub_add_cancel (by omega : 1≤n0+mB)] using hv0)
     have hv0s1 : v0.head=s1:=by
       have hbl1 : ∃ L0, b0.left=s1::L0:=by
         cases d0 with
        |mk st l x r =>
           cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP,coyote,move] at hsd0
           all_goals
             first
            |(rcases hsd0 with ⟨_,hpos⟩;omega)
            |(rcases hsd0 with ⟨rfl,_⟩;simp at hb0B;try exact ⟨_,rfl⟩)
       rcases hbl1 with ⟨L0,hbl0⟩
       have hrf : runP mB (b0, 1)=some (v0, 0):=runP_of_at_add n0 mB b0 v0 1 0 hb0 hv0
       have hsf : ∀ j<mB, ∀ d e, runP j (b0, 1)=some (d, e)→1≤e:=by
         intro j hj d e hd
         have hfr:=RunFrame j B b0.head b0.right b0.left
         cases hjm : runP j (⟨B,[],b0.head,b0.right⟩, 1) with
        |none =>
           have hsp : mB=j+(mB - j):=by omega
           rw [hsp,rp_add,hjm] at hrm;simp at hrm
        |some de' =>
           have hfr':=hfr de'.1 de'.2 hjm (fun i hi f q hf=>hsm i (by omega) f q hf)
           have hb0_eq : b0=⟨B,b0.left,b0.head,b0.right⟩:=by cases b0;simp only at hb0B;subst hb0B;rfl
           rw [← hb0_eq] at hfr'
           rw [hfr'] at hd;injection hd with hp';cases hp'
           exact hsm j hj de'.1 de'.2 hjm
       exact czp mB b0 v0 0 s1 L0 (by simp [hbl0]) hrf hsf
     have hv0r : v0.right ≠ []:=rnez (n0+mB) v0 hv0 (by omega)
     have hv0w : w≤v0.width:=wm n0 (n0+mB) b0 v0 1 0 (by omega) hb0 hv0
     rcases ts1 (n0+mB) v0 hv0 hv0A hv0s1 hv0r with
       ⟨turn1,e1,c1,L1,ht1,ht1w,he1,hc1,hc1C,hc1_l,hL1l,hc1w,hc1wd⟩
     rw [hv0l] at ht1 he1 hc1 hL1l
     have hcw1 : w+1≤c.width:=by
       have:=wm (n0+mB+L+1) n turn1 c _ p (by omega) ht1 hat
       omega
     have hw1_sq : (w+1) ^ 2≤c.width ^ 2:=Nat.pow_le_pow_left hcw1 2
     have h3w1 : 3*(w+1) ^ 2=3*w ^ 2+6*w+3:=by
       simp [Nat.pow_succ,Nat.mul_add,Nat.add_mul];omega
     have hw_eq : w=L+h+1:=hb0w
     by_cases hp2 : n<n0+mB+3*L+6
     · left;omega
     ·
       have hc1s:=EntryShape (n0+mB+3*L+2) c1 e1 he1 hc1 (by omega)
       rcases hc1s with hB|⟨_,hc1s2,hc1rn,hc1rs⟩
       · rw [hc1C] at hB;cases hB
       ·
         cases hc1_r : c1.right with
        |nil=>contradiction
        |cons y1 r1 =>
           have hy1ne : y1 ≠ s0:=by rw [Config.rightSym,hc1_r] at hc1rs;simpa using hc1rs
           have hc1e : c1=⟨C,s2::L1,s2,y1::r1⟩:=by cases c1;simp_all
           have h3:=runP_three_cVisit s2 L1 r1 y1 hy1ne 1
           let v1 : Config:=⟨A,L1,s2,s1::(if y1=s1 then s2 else s1)::r1⟩
           have hv1a : At (n0+mB+3*L+6) v1 0:=by
             have:=at_add (n0+mB+3*L+3) 3 c1 v1 1 0 hc1 (by rw [hc1e];simpa [v1] using h3)
             simpa [Nat.add_assoc] using this
           have hv1l : v1.left.length=L+1:=hL1l
           have hv1s2 : v1.head=s2:=rfl
           have hv1w : w+1≤v1.width:=by
             have:=wm (n0+mB+L+1) (n0+mB+3*L+6) turn1 v1 _ 0 (by omega) ht1 hv1a
             omega
           rcases ts2 (n0+mB+3*L+6) v1 hv1a rfl hv1s2 (by simp [v1]) with
             ⟨turn2,d1,b1,ht2,ht2w,hd1,hb1,hb1B,hb1l,hb1w,hb1wd⟩
           rw [hv1l] at ht2 hd1 hb1 hb1l
           by_cases hp3 : n<n0+mB+4*L+8
           · left;omega
           ·
             have hturn2_eq : n0+mB+3*L+6+(L+1)+1=n0+mB+4*L+8:=by omega
             rw [hturn2_eq] at ht2
             have hcw2 : w+2≤c.width:=by
               have:=wm (n0+mB+4*L+8) n turn2 c _ p (by omega) ht2 hat
               omega
             have hw2_sq : (w+2) ^ 2≤c.width ^ 2:=Nat.pow_le_pow_left hcw2 2
             have h3w2 : 3*(w+2) ^ 2=3*w ^ 2+12*w+12:=by
               simp [Nat.pow_succ,Nat.mul_add,Nat.add_mul];omega
             let n1:=n0+mB+6*L+13
             have hb1e : n0+mB+3*L+6+3*(L+1)+4=n1:=by omega
             have hd1e : n0+mB+3*L+6+3*(L+1)+3=n1 - 1:=by omega
             rw [hb1e] at hb1
             rw [hd1e] at hd1
             by_cases hp4 : n<n1
             · left;omega
             ·
               right
               refine ⟨n1,d1,b1,by omega,by omega,hd1,hb1,hb1B,?_⟩
               have hb1_L : b1.left.length - 1=L+2:=by omega
               have hb0_h7 : 7≤h:=hb0h
               have hb1hg : h≤b1.right.length+1:=by
                 have hmono:=wlb_hi_mono n0 n1 b0 b1 1 1 (by omega) hb0 hb1
                 simp [Config.hiCell] at hmono;omega
               let h1:=b1.right.length+1
               have hb1we : b1.width=L+2+h1+1:=by
                 simp [Config.width];omega
               have hdh : h1=h+(h1 - h):=by omega
               let dh:=h1 - h
               have hw_diff : b1.width=w+2+dh:=by omega
               have hsq_ge : 3*w ^ 2+12*w+12+8*dh≤3*b1.width ^ 2:=by
                 rw [hw_diff]
                 have h1_sq : (w+2+dh) ^ 2=(w+2) ^ 2+2*(w+2)*dh+dh ^ 2:=by
                   have hcm : dh*(w+2)=(w+2)*dh:=Nat.mul_comm dh (w+2)
                   have hsq : ∀ x, x ^ 2=x*x:=Nat.pow_two
                   have h2 : 2*(w+2)*dh=(w+2)*dh+(w+2)*dh:=by
                     rw [Nat.two_mul,Nat.add_mul]
                   rw [hsq,hsq,hsq,Nat.add_mul (w+2) dh,Nat.mul_add (w+2) (w+2) dh,Nat.mul_add dh (w+2) dh,hcm,h2]
                   omega
                 rw [h1_sq,Nat.mul_add,Nat.mul_add,h3w2]
                 have h2w : 8*dh≤3*(2*(w+2)*dh):=by
                   have : 8≤6*(w+2):=by omega
                   calc 8*dh≤6*(w+2)*dh:=Nat.mul_le_mul_right dh this
                     _=3*(2*(w+2)*dh):=by
                       rw [← Nat.mul_assoc,← Nat.mul_assoc]
                 omega
               omega
private theorem fbv : ∀ (D : Nat) (n0 n : Nat) (d0 b0 c : Config) (p : Int),
   n - n0≤D→63≤n0→n0≤n →
   At (n0 - 1) d0 0→At n0 b0 1→b0.state=B →
   2*n0+2*(b0.left.length - 1)+8*(b0.right.length+1)+30≤3*b0.width ^ 2 →
   At n c p→2*n≤3*c.width ^ 2:=by
 intro D
 induction D with
 |zero =>
   intro n0 n d0 b0 c p hD hge hle hd0 hb0 hb0B hinv hat
   have heq : n=n0:=by omega
   subst heq
   have hce:=(at_unique n c p b0 1 hat hb0).1
   subst hce;omega
 |succ D' ih =>
   intro n0 n d0 b0 c p hD hge hle hd0 hb0 hb0B hinv hat
   rcases cstep n0 d0 b0 hge hd0 hb0 hb0B hinv n c p hle hat with hdone|hnext
   · exact hdone
   · rcases hnext with ⟨n1,d1,b1,hgt,hle1,hd1,hb1,hb1B,hinv1⟩
     exact ih n1 n d1 b1 c p (by omega) (by omega) hle1 hd1 hb1 hb1B hinv1 hat
theorem WidthLowerBound : Targets.WidthLowerBound:=by
 intro n c hrun
 rcases aor n c hrun with ⟨p,hat⟩
 by_cases h63 : n≤63
 · exact early n h63 c p hat
 · exact fbv (n - 63) 63 n _ _ c p (by omega) (by omega) (by omega)
     at_62 at_63 rfl (by decide) hat
end WilyCoyote.Solved
