import General
import Encoding
import Extensional

namespace MDA.Transfer
open MDA.Core MDA.General MDA.Masks MDA.Encoding
variable {n : Nat}
def view (n a : Nat) : Sub n := fun i => mem a i.val
def Rep (a : Nat) (U : Sub n) : Prop :=
  (∀ i, mem a i → i < n) ∧ view n a = U

theorem Rep.atPoint {a : Nat} {U : Sub n} (r : Rep a U) (i : Fin n) :
    mem a i.val ↔ U i := by
 change view n a i ↔ _
 rw [r.2]

theorem bounded {a : Nat} (h : a < 2^n) : Rep a (view n a) := by
 refine ⟨?_,rfl⟩
 intro i hi
 apply Classical.byContradiction
 intro hn
 have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
 exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h le)).symm.trans hi)

theorem encoded (U : Sub n) : Rep (encode U).val U :=
 ⟨(bounded (encode U).isLt).1,roundtrip U⟩

theorem Rep.eq {a b : Nat} {U : Sub n} (r : Rep a U) (q : Rep b U) : a = b := by
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases h : i < n
 · have e := (r.atPoint ⟨i,h⟩).trans (q.atPoint ⟨i,h⟩).symm
   change a.testBit i = true ↔ b.testBit i = true at e
   cases x : a.testBit i <;> cases y : b.testBit i <;> simp_all
 · have x : ¬ mem a i := fun p => h (r.1 i p)
   have y : ¬ mem b i := fun p => h (q.1 i p)
   simp [mem] at x y
   exact x.trans y.symm

variable {m : Core.Space}
theorem unionList (h : m.valid = true) (P : Nat → Prop) (l : List Nat)
    (sub : ∀ a ∈ l, a ∈ m.opens) :
    ∃ b ∈ m.opens, ∀ i, mem b i ↔ ∃ a ∈ l, P a ∧ mem a i := by
 simp only [Core.Space.valid,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
 induction l with
 | nil => exact ⟨0,h.1.1,by simp [mem]⟩
 | cons a l ih =>
   obtain ⟨b,hb,p⟩ := ih (fun x hx => sub x (by simp [hx]))
   by_cases ha : P a
   · refine ⟨a ||| b,(h.2 a (sub a (by simp))).2 b hb |>.2,?_⟩
     intro i
     simp [Masks.join,p,ha]
   · exact ⟨b,hb,fun i => by simp [p,ha]⟩

def IsOpen (m : Core.Space) (U : Sub m.n) := ∃ a ∈ m.opens, view m.n a = U

def space (m : Core.Space) (h : m.valid = true) : MDA.Space (Fin m.n) where
 opens := IsOpen m
 empty := by
   simp only [Core.Space.valid,Bool.and_eq_true,List.contains_iff_mem] at h
   exact ⟨0,h.1.1,by funext i; simp [view,mem]⟩
 total := by
   simp only [Core.Space.valid,Bool.and_eq_true,List.contains_iff_mem] at h
   exact ⟨m.full,h.1.2,by funext i; simp [view,mem,Core.Space.full,i.isLt]⟩
 inter := by
   rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
   simp only [Core.Space.valid,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
   exact ⟨a &&& b,((h.2 a ha).2 b hb).1,by funext i; exact propext (Masks.meet a b i.val)⟩
 unions := by
   intro B hb
   obtain ⟨a,ha,p⟩ := unionList h (fun k => B (view m.n k)) m.opens (fun _ q => q)
   refine ⟨a,ha,?_⟩
   funext i
   apply propext
   refine (p i.val).trans ?_
   constructor
   · rintro ⟨k,_,b,r⟩
     exact ⟨_,b,r⟩
   · rintro ⟨U,b,r⟩
     obtain ⟨k,hk,rfl⟩ := hb U b
     exact ⟨k,hk,b,r⟩

variable (h : m.valid = true)
include h
theorem op {a : Nat} {U : Sub m.n} (r : Rep a U) :
    a ∈ m.opens ↔ (space m h).opens U := by
 constructor
 · exact fun p => ⟨a,p,r.2⟩
 · rintro ⟨b,hb,e⟩
   rw [r.eq ⟨valid_points h b hb,e⟩]
   exact hb

omit h in
theorem complement {a : Nat} {U : Sub m.n} (r : Rep a U) :
    Rep (m.compl a) (fun i => ¬ U i) := by
 constructor
 · intro i p
   apply Classical.byContradiction
   intro hi
   have q : ¬ mem a i := fun t => hi (r.1 i t)
   simp [mem] at q
   simp [Core.Space.compl,Core.Space.full,mem,Nat.testBit_xor,hi,q] at p
 · funext i
   exact propext ((Masks.compl m.n a i.val i.isLt).trans (not_congr (r.atPoint i)))

theorem closed {a : Nat} {U : Sub m.n} (r : Rep a U) :
    a ∈ m.domain .C ↔ (space m h).opens (fun i => ¬ U i) := by
 rw [← op h (complement r)]
 simp only [Core.Space.domain,List.mem_map]
 have inv : ∀ b, m.compl (m.compl b) = b := by
   intro b
   simp [Core.Space.compl,←Nat.xor_assoc]
 constructor
 · rintro ⟨b,hb,rfl⟩
   rwa [inv]
 · exact fun p => ⟨_,p,inv _⟩

omit h in
def RF (a : Nat) (B : Family (Fin n)) :=
 ∀ (u : Nat) (U : Sub n), Rep u U → (mem a u ↔ B U)

def Fits (n : Nat) : (d : Dom) → Nat → Value (Fin n) d → Prop
 | .X, a, i => a = i.val
 | .S, a, U => Rep a U
 | .O, a, U => Rep a U
 | .C, a, U => Rep a U
 | .F, a, B => RF a B

omit h in
theorem rf (a : Fin (2^(2^n))) : RF a.val (family a) := by
 intro u U r
 rw [r.eq (encoded U)]
 exact Iff.rfl

theorem domains (d : Dom) :
    (∀ a ∈ m.domain d, ∃ v, allowed (space m h) d v ∧ Fits m.n d a v) ∧
    (∀ v, allowed (space m h) d v → ∃ a ∈ m.domain d, Fits m.n d a v) := by
 cases d with
 | X =>
   simp only [Core.Space.domain,List.mem_range,allowed,Fits]
   exact ⟨fun a p => ⟨⟨a,p⟩,trivial,rfl⟩,fun i _ => ⟨_,i.isLt,rfl⟩⟩
 | S =>
   simp only [Core.Space.domain,List.mem_range,allowed,Fits]
   exact ⟨fun a p => ⟨_,trivial,bounded p⟩,fun U _ => ⟨_,(encode U).isLt,encoded U⟩⟩
 | O =>
   exact ⟨fun a p => ⟨view m.n a,⟨a,p,rfl⟩,valid_points h a p,rfl⟩,
    fun U p => ⟨_,(op h (encoded U)).mpr p,encoded U⟩⟩
 | C =>
   constructor
   · intro a p
     have pa := p
     simp only [Core.Space.domain,List.mem_map] at p
     obtain ⟨b,hb,rfl⟩ := p
     have r := complement (m:=m) (U:=view m.n b) (a:=b) ⟨valid_points h b hb,rfl⟩
     exact ⟨_,(closed h r).mp pa,r⟩
   · exact fun U p => ⟨_,(closed h (encoded U)).mpr p,encoded U⟩
 | F =>
   simp only [Core.Space.domain,List.mem_range,allowed,Fits]
   constructor
   · exact fun a p => ⟨_,trivial,rf (n:=m.n) ⟨a,p⟩⟩
   · intro B _
     obtain ⟨a,rfl⟩ := families B
     exact ⟨_,a.isLt,rf a⟩

structure Agree (s : Scope) (e : Env) (g : Assignment (Fin n)) : Prop where
 pt : ∀ x, s x = some .X → ∃ i, g.point x = some i ∧ e x = i.val
 sets : ∀ x, isSet s x = true → Rep (e x) (g.region x)
 fam : ∀ x, s x = some .F → RF (e x) (g.family x)

omit h in
theorem changeEnv {s : Scope} {e : Env} {g : Assignment (Fin n)} (r : Agree s e g)
    (x : String) (d : Dom) (a : Nat) (v : Value (Fin n) d) (p : Fits n d a v) :
    Agree (Core.bind s x (some d)) (Core.bind e x a) (extend g x d v) := by
 constructor
 · intro y hy
   by_cases eq : y = x
   · subst y
     cases d <;> simp [Core.bind] at hy
     exact ⟨v,by simp [extend,update],by simpa [Core.bind] using p⟩
   · obtain ⟨i,u,w⟩ := r.pt y (by simpa [Core.bind,eq] using hy)
     exact ⟨i,by cases d <;> simp [extend,update,eq,u],by simp [Core.bind,eq,w]⟩
 · intro y hy
   by_cases eq : y = x
   · subst y
     cases d <;> simp [Core.bind,isSet] at hy <;> simpa [Core.bind,extend,update,Fits] using p
   · have t := r.sets y (by simpa [isSet,Core.bind,eq] using hy)
     cases d <;> simpa [Core.bind,extend,update,eq] using t
 · intro y hy
   by_cases eq : y = x
   · subst y
     cases d <;> simp [Core.bind] at hy
     simpa [Core.bind,extend,update,Fits] using p
   · have t := r.fam y (by simpa [Core.bind,eq] using hy)
     cases d <;> simpa [Core.bind,extend,update,eq] using t

variable {s : Scope} {e : Env} {g : Assignment (Fin m.n)}
theorem terms (r : Agree s e g) (t : Term) (ok : t.ok s = true) :
    Rep (t.val m e) (General.denote (space m h) g t) := by
 induction t with
 | var x => exact r.sets x ok
 | sing x =>
   obtain ⟨i,p,q⟩ := r.pt x (by simpa [Term.ok] using ok)
   constructor
   · intro j hj
     have eq := (Masks.sing (e x) j).mp hj
     rw [← eq,q]
     exact i.isLt
   · funext j
     apply propext
     refine (Masks.sing (e x) j.val).trans ?_
     simp [General.denote,p,q,Fin.ext_iff]
 | unionF f =>
   have b := r.fam f (by simpa [Term.ok] using ok)
   constructor
   · intro i p
     obtain ⟨a,ha,_,u⟩ := (Families.member_union m.n (e f) i).mp p
     exact (bounded ha).1 _ u
   · funext i
     apply propext
     refine (Families.member_union m.n (e f) i.val).trans ?_
     constructor
     · rintro ⟨a,ha,p,u⟩
       exact ⟨_,(b _ _ (bounded ha)).mp p,u⟩
     · rintro ⟨U,p,u⟩
       exact ⟨_,(encode U).isLt,(b _ _ (encoded U)).mpr p,((encoded U).atPoint i).mpr u⟩
 | neg a ha => exact complement (ha ok)
 | meet a b ha hb =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   constructor
   · exact fun i u => (ha p).1 i ((Masks.meet _ _ i).mp u).1
   · funext i
     exact propext ((Masks.meet _ _ _).trans (and_congr ((ha p).atPoint i) ((hb q).atPoint i)))
 | join a b ha hb =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   constructor
   · exact fun i u => ((Masks.join _ _ i).mp u).elim ((ha p).1 i) ((hb q).1 i)
   · funext i
     exact propext ((Masks.join _ _ _).trans (or_congr ((ha p).atPoint i) ((hb q).atPoint i)))
 | interior a ha =>
   have t := ha ok
   constructor
   · intro i p
     obtain ⟨b,hb,_,u⟩ := (Masks.interior_spec (a.val m e) i m.opens).mp p
     exact valid_points h b hb i u
   · funext i
     apply propext
     refine (Masks.interior_spec (a.val m e) i.val m.opens).trans ?_
     constructor
     · rintro ⟨b,hb,sub,p⟩
       exact ⟨view _ b,⟨b,hb,rfl⟩,fun j q => (t.atPoint j).mp (sub _ q),p⟩
     · rintro ⟨U,⟨b,hb,rfl⟩,sub,p⟩
       exact ⟨b,hb,fun j q => (t.atPoint ⟨j,valid_points h b hb j q⟩).mpr (sub _ q),p⟩
 | cl a ha =>
   have t := ha ok
   constructor
   · have inside : Rep (m.inside (m.compl (a.val m e))) (view m.n (m.inside (m.compl (a.val m e)))) := by
       refine ⟨?_,rfl⟩
       intro i p
       obtain ⟨b,hb,_,u⟩ := (Masks.interior_spec (m.compl (a.val m e)) i m.opens).mp p
       exact valid_points h b hb i u
     exact (complement inside).1
   · funext i
     apply propext
     refine (Masks.closure_spec (a.val m e) i.val m.n m.opens i.isLt (valid_points h)).trans ?_
     constructor
     · rintro p U ⟨b,hb,rfl⟩ q
       obtain ⟨j,u,w⟩ := p b hb q
       let k : Fin m.n := ⟨j,valid_points h b hb j u⟩
       exact ⟨k,u,(t.atPoint k).mp w⟩
     · intro p b hb q
       obtain ⟨j,u,w⟩ := p (view _ b) ⟨b,hb,rfl⟩ q
       exact ⟨j.val,u,(t.atPoint j).mpr w⟩

theorem atoms (r : Agree s e g) (a : Atom) (ok : a.ok s = true) :
    a.holds m e ↔ General.atom (space m h) g a := by
 cases a with
 | eq x y =>
   simp [Atom.ok] at ok
   obtain ⟨i,p,q⟩ := r.pt x ok.1
   obtain ⟨j,u,w⟩ := r.pt y ok.2
   simp [Atom.holds,General.atom,p,q,u,w,Fin.ext_iff]
 | mem x a =>
   simp only [Atom.ok,Bool.and_eq_true,beq_iff_eq] at ok
   obtain ⟨i,p,q⟩ := r.pt x ok.1
   simp [Atom.holds,General.atom,p,q]
   exact (terms h r a ok.2).atPoint i
 | member a f =>
   simp only [Atom.ok,Bool.and_eq_true,beq_iff_eq] at ok
   exact r.fam f ok.2 _ _ (terms h r a ok.1)
 | opened a => exact op h (terms h r a ok)
 | closed a => exact closed h (terms h r a ok)
 | sub a b =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   have u := terms h r a p
   have v := terms h r b q
   constructor
   · exact fun f i z => (v.atPoint i).mp (f _ ((u.atPoint i).mpr z))
   · intro f j z
     let i : Fin m.n := ⟨j,u.1 j z⟩
     exact (v.atPoint i).mpr (f i ((u.atPoint i).mp z))
 | disj a b =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   have u := terms h r a p
   have v := terms h r b q
   constructor
   · exact fun f i z => f _ ⟨(u.atPoint i).mpr z.1,(v.atPoint i).mpr z.2⟩
   · intro f j z
     let i : Fin m.n := ⟨j,u.1 j z.1⟩
     exact f i ⟨(u.atPoint i).mp z.1,(v.atPoint i).mp z.2⟩
 | same a b =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   have u := terms h r a p
   have v := terms h r b q
   change (∀ i, (a.val m e).testBit i = (b.val m e).testBit i) ↔ _
   rw [← bitEq]
   constructor
   · intro eq i
     have w := u.2.symm.trans ((congrArg (view m.n) eq).trans v.2)
     exact Iff.of_eq (congrFun w i)
   · intro f
     exact u.eq ⟨v.1,v.2.trans (funext fun i => propext (f i).symm)⟩

theorem formulas (r : Agree s e g) (f : Formula) (ok : f.ok s = true) :
    f.holds m e ↔ General.holds (space m h) g f := by
 induction f generalizing s e g with
 | atom a => exact atoms h r a ok
 | neg a ha => exact not_congr (ha r ok)
 | conj a b ha hb =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   exact and_congr (ha r p) (hb r q)
 | disj a b ha hb =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   exact or_congr (ha r p) (hb r q)
 | imp a b ha hb =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   exact imp_congr (ha r p) (hb r q)
 | iff a b ha hb =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   exact iff_congr (ha r p) (hb r q)
 | univ x d a ha =>
   have body := (Bool.and_eq_true_iff.mp ok).2
   constructor
   · intro p v hv
     obtain ⟨k,hk,u⟩ := (domains h d).2 v hv
     exact (ha (changeEnv r x d k v u) body).mp (p k hk)
   · intro p k hk
     obtain ⟨v,hv,u⟩ := (domains h d).1 k hk
     exact (ha (changeEnv r x d k v u) body).mpr (p v hv)
 | exist x d a ha =>
   have body := (Bool.and_eq_true_iff.mp ok).2
   constructor
   · rintro ⟨k,hk,p⟩
     obtain ⟨v,hv,u⟩ := (domains h d).1 k hk
     exact ⟨v,hv,(ha (changeEnv r x d k v u) body).mp p⟩
   · rintro ⟨v,hv,p⟩
     obtain ⟨k,hk,u⟩ := (domains h d).2 v hv
     exact ⟨k,hk,(ha (changeEnv r x d k v u) body).mpr p⟩

theorem transfer (f : Formula) (ok : f.ok (fun _ => none) = true) :
    f.run m (fun _ => 0) = true ↔ satisfies (space m h) f := by
 have r : Agree (fun _ => none) (fun _ => 0) (initial (Fin m.n)) := by
   constructor <;> simp [isSet]
 rw [satisfies,and_iff_right ok]
 exact (Core.correct m _ f).trans (formulas h r f ok)

#print axioms transfer
end MDA.Transfer

namespace MDA.Transfer
open MDA.Core
-- Reuse an existing model certificate without a second evaluation of its formulas.
theorem countermodel {m : Core.Space} {a b : Formula} {l r : String}
    (c : Refuted m a b l r) :
    ∃ t : MDA.Space (Fin m.n), a.text = l ∧ b.text = r ∧
      General.satisfies t a ∧ ¬ General.satisfies t b := by
 obtain ⟨h,oa,ob,la,lb,ha,hb⟩ := c
 refine ⟨space m h,la,lb,?_,?_⟩
 · exact (transfer h a oa).mp ((Core.correct m _ a).mpr ha)
 · exact fun p => hb ((Core.correct m _ b).mp ((transfer h b ob).mpr p))

theorem reject {m : Core.Space} {a b : Formula} {l r : String}
    (c : Refuted m a b l r) :
    ¬ (∀ (X : Type) (t : MDA.Space X), General.satisfies t a → General.satisfies t b) := by
 obtain ⟨t,_,_,ha,hb⟩ := countermodel c
 exact fun p => hb (p _ t ha)

#print axioms countermodel
#print axioms reject
end MDA.Transfer
