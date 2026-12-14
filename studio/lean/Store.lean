import Std.Data.HashMap.Lemmas
import Budget
import Word32
namespace MDA.Store
open MDA.Core MDA.Budget

-- Model a single table shared by siblings. Never pop a local on exit.
abbrev Table := Std.HashMap String Nat
def read (t : Table) : Env := fun x => t[x]?.getD 0
def write (t : Table) (x : String) (v : Nat) : Table := t.insert x v
def agrees (s : Scope) (e : Env) (t : Table) :=
  ∀ x, s x ≠ none → t[x]? = some (e x)

variable {s : Scope} {e : Env} {t : Table}

theorem lookup (a : agrees s e t) (x : String) (h : s x ≠ none) :
    read t x = e x := by simp [read,a x h]

theorem setBound {x : String} (ok : isSet s x = true) : s x ≠ none := by
 intro h
 simp [isSet,h] at ok

theorem terms (a : agrees s e t) (m : Core.Space) (u : Term) (ok : u.ok s = true) :
    u.val m (read t) = u.val m e := by
 induction u with
 | var x => exact lookup a x (setBound ok)
 | sing x | unionF x =>
   simp [Term.ok] at ok
   simp only [Term.val,lookup a x (by simp [ok])]
 | neg u h | cl u h | interior u h => simp only [Term.val,h ok]
 | meet u v hu hv | join u v hu hv =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   simp only [Term.val,hu p,hv q]

theorem atoms (a : agrees s e t) (m : Core.Space) (u : Atom) (ok : u.ok s = true) :
    u.run m (read t) = u.run m e := by
 cases u with
 | eq x y =>
   simp [Atom.ok] at ok
   simp only [Atom.run,lookup a x (by simp [ok.1]),lookup a y (by simp [ok.2])]
 | mem x u =>
   simp only [Atom.ok,Bool.and_eq_true,beq_iff_eq] at ok
   simp only [Atom.run,terms a m u ok.2,lookup a x (by simp [ok.1])]
 | member u x =>
   simp only [Atom.ok,Bool.and_eq_true,beq_iff_eq] at ok
   simp only [Atom.run,terms a m u ok.1,lookup a x (by simp [ok.2])]
 | sub u v | disj u v | same u v =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   simp only [Atom.run,terms a m u p,terms a m v q]
 | opened u | closed u => simp only [Atom.run,terms a m u ok]

abbrev Action := Table → Nat → Table × Option (Bool × Nat)
def ret (b : Bool) : Action := fun t fuel => (t,some (b,fuel))
def charge (n : Nat) (p : Action) : Action := fun t fuel =>
 if n ≤ fuel then p t (fuel-n) else (t,none)
def seqA (p : Action) (k : Bool → Action) : Action := fun t fuel =>
 let (u,r) := p t fuel
 match r with
 | none => (u,none)
 | some (b,left) => k b u left

def Sim (s : Scope) (e : Env) (a : Action) (p : Program) :=
 ∀ t fuel, agrees s e t →
   agrees s e (a t fuel).1 ∧ (a t fuel).2 = execute p fuel

theorem simRet (b : Bool) : Sim s e (ret b) (.done b) :=
 fun _ _ h => ⟨h,rfl⟩

theorem simCharge {a : Action} {p : Program} (n : Nat) (h : Sim s e a p) :
    Sim s e (charge n a) (.pay n p) := by
 intro t fuel r
 simp only [charge,execute]
 by_cases le : n ≤ fuel
 · simpa only [if_pos le] using h t (fuel-n) r
 · simp [le,r]

theorem simSeq {a : Action} {p : Program} {k : Bool → Action} {l : Bool → Program}
    (h : Sim s e a p) (g : ∀ b, Sim s e (k b) (l b)) :
    Sim s e (seqA a k) (.branch p l) := by
 intro t fuel r
 obtain ⟨u,v⟩ := h t fuel r
 simp only [seqA,execute,← v]
 cases hr : (a t fuel).2 with
 | none => exact ⟨u,rfl⟩
 | some z => exact g z.1 _ z.2 u

-- Even an empty domain must return without writing the quantified name.
def loop (all : Bool) (x : String) (body : Action) : List Nat → Action
 | [] => ret all
 | v :: vs => seqA (fun t => body (write t x v)) fun b =>
     if b == all then loop all x body vs else ret b

theorem simWrite {x : String} {d : Dom} {a : Action} {p : Program} (v : Nat)
    (fresh : s x = none)
    (h : Sim (Core.bind s x (some d)) (Core.bind e x v) a p) :
    Sim s e (fun t => a (write t x v)) p := by
 intro t fuel r
 have init : agrees (Core.bind s x (some d)) (Core.bind e x v) (write t x v) := by
   intro y hy
   by_cases eq : y = x
   · simp [eq,write,Core.bind]
   · simpa [write,Core.bind,eq,Ne.symm eq,Std.HashMap.getElem?_insert] using r y (by simpa [Core.bind,eq] using hy)
 obtain ⟨after,z⟩ := h _ fuel init
 refine ⟨?_,z⟩
 intro y hy
 have ne : y ≠ x := fun eq => hy (eq ▸ fresh)
 simpa [Core.bind,ne] using after y (by simpa [Core.bind,ne] using hy)

theorem simLoop {x : String} {d : Dom} {a : Action} {p : Nat → Program}
    (all : Bool) (vs : List Nat) (fresh : s x = none)
    (h : ∀ v ∈ vs, Sim (Core.bind s x (some d)) (Core.bind e x v) a (p v)) :
    Sim s e (loop all x a vs) (scan all p vs) := by
 induction vs with
 | nil => exact simRet _
 | cons v vs ih =>
   rw [loop,scan]
   apply simSeq (simWrite v fresh (h v (by simp)))
   intro b
   split
   · exact ih (fun w hw => h w (by simp [hw]))
   · exact simRet _

def Supported (m : Core.Space) : Formula → Prop
 | .atom _ => True
 | .neg a => Supported m a
 | .conj a b | .disj a b | .imp a b | .iff a b => Supported m a ∧ Supported m b
 | .univ _ d a | .exist _ d a => (d = .F → m.n ≤ 3) ∧ Supported m a

structure Context (m : Core.Space) (s : Scope) (e : Env) : Prop where
 valid : m.valid = true
 size : m.n ≤ 5
 model : ∃ g : General.Assignment (Fin m.n), Transfer.Agree s e g
 fam : ∀ x, s x = some .F → m.n ≤ 3 ∧ e x ∈ m.domain .F

variable {m : Core.Space}
theorem Context.enter (ctx : Context m s e) (x : String) (d : Dom)
    (small : d = .F → m.n ≤ 3) (v : Nat) (hv : v ∈ m.domain d) :
    Context m (Core.bind s x (some d)) (Core.bind e x v) := by
 obtain ⟨g,r⟩ := ctx.model
 obtain ⟨u,_,p⟩ := (Transfer.domains ctx.valid d).1 v hv
 refine ⟨ctx.valid,ctx.size,⟨_,Transfer.changeEnv r x d v u p⟩,?_⟩
 intro y hy
 by_cases eq : y = x
 · subst y
   simp [Core.bind] at hy
   subst d
   exact ⟨small rfl,by simpa [Core.bind] using hv⟩
 · simpa [Core.bind,eq] using ctx.fam y (by simpa [Core.bind,eq] using hy)

theorem word_read (ctx : Context m s e) (r : agrees s e t) (u : Atom) (ok : u.ok s = true) :
    Word32.evalAtom m (read t) u = u.run m e := by
 obtain ⟨g,p⟩ := ctx.model
 have rel : Transfer.Agree s (read t) g := by
   constructor
   · intro x hx
     rw [lookup r x (by simp [hx])]
     exact p.pt x hx
   · intro x hx
     rw [lookup r x (setBound hx)]
     exact p.sets x hx
   · intro x hx
     rw [lookup r x (by simp [hx])]
     exact p.fam x hx
 have fa : ∀ x, s x = some .F → m.n ≤ 3 ∧ read t x ∈ m.domain .F := by
   intro x hx
   rw [lookup r x (by simp [hx])]
   exact ctx.fam x hx
 have eq := (Word32.atom_correct ctx.valid rel ctx.size fa u ok).trans
   ((Transfer.atoms ctx.valid p u ok).symm.trans (Atom.correct m e u).symm)
 cases a : Word32.evalAtom m (read t) u <;> cases b : u.run m e <;> simp_all

def run (m : Core.Space) : Formula → Action
 | .atom a => charge (atomCost a) (fun t => ret (Word32.evalAtom m (read t) a) t)
 | .neg a => charge 1 (seqA (run m a) fun b => ret (!b))
 | .conj a b => charge 1 (seqA (run m a) fun x => if x then run m b else ret false)
 | .disj a b => charge 1 (seqA (run m a) fun x => if x then ret true else run m b)
 | .imp a b => charge 1 (seqA (run m a) fun x => if x then run m b else ret true)
 | .iff a b => charge 1 (seqA (run m a) fun x => seqA (run m b) fun y => ret (x == y))
 | .univ x d a => charge 1 (loop true x (run m a) (m.domain d))
 | .exist x d a => charge 1 (loop false x (run m a) (m.domain d))

theorem simulation (ctx : Context m s e) (f : Formula) (ok : f.ok s = true) (support : Supported m f) :
    Sim s e (run m f) (compile m e f) := by
 induction f generalizing s e with
 | atom a =>
   apply simCharge
   intro t fuel r
   exact ⟨r,by simp [ret,execute,word_read ctx r a ok]⟩
 | neg a ha =>
   rw [run,compile]
   exact simCharge _ (simSeq (ha ctx ok support) (fun _ => simRet _))
 | conj a b ha hb | disj a b ha hb | imp a b ha hb =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   rw [run,compile]
   apply simCharge
   apply simSeq (ha ctx p support.1)
   intro x
   cases x <;> first | exact hb ctx q support.2 | exact simRet _
 | iff a b ha hb =>
   obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
   rw [run,compile]
   exact simCharge _ (simSeq (ha ctx p support.1) (fun _ => simSeq (hb ctx q support.2) (fun _ => simRet _)))
 | univ x d a ha | exist x d a ha =>
   obtain ⟨fresh,body⟩ := Bool.and_eq_true_iff.mp ok
   rw [run,compile]
   apply simCharge
   exact simLoop (d:=d) _ _ (by simpa using fresh) (fun v hv => ha (ctx.enter x d support.1 v hv) body support.2)

-- A closed formula cannot observe entries left by an earlier call.
theorem init (valid : m.valid = true) (size : m.n ≤ 5) :
    Context m (fun _ => none) (fun _ => 0) := by
 refine ⟨valid,size,⟨General.initial _,?_⟩,by simp⟩
 constructor <;> simp [isSet]

theorem closed (m : Core.Space) (valid : m.valid = true) (size : m.n ≤ 5) (f : Formula) (ok : f.ok (fun _ => none) = true)
    (support : Supported m f) (t : Table) (fuel : Nat) :
    (run m f t fuel).2 = execute (compile m (fun _ => 0) f) fuel :=
 (simulation (init valid size) f ok support t fuel (by simp [agrees])).2

theorem sound (m : Core.Space) (valid : m.valid = true) (size : m.n ≤ 5)
    (f : Formula) (ok : f.ok (fun _ => none) = true)
    (support : Supported m f) (t : Table) (fuel left : Nat) (b : Bool)
    (result : (run m f t fuel).2 = some (b,left)) :
    (b = true ↔ General.satisfies (Transfer.space m valid) f) ∧
    left + cost (compile m (fun _ => 0) f) = fuel := by
 rw [closed m valid size f ok support] at result
 exact Budget.sound m valid f ok fuel left b result

theorem exhausted (m : Core.Space) (valid : m.valid = true) (size : m.n ≤ 5) (f : Formula) (ok : f.ok (fun _ => none) = true)
    (support : Supported m f) (t : Table) (fuel : Nat) :
    (run m f t fuel).2 = none ↔ fuel < cost (compile m (fun _ => 0) f) := by
 rw [closed m valid size f ok support, Budget.exhausted]

#print axioms simulation
#print axioms sound
#print axioms exhausted
end MDA.Store

-- Concrete failure if the freshness condition were removed.
namespace MDA.Store.Regression
open MDA.Core
def model : Core.Space := ⟨2,[0,1,3]⟩
def shadow : Formula := .univ "x" .X (.conj
  (.exist "x" .X (.atom (.eq "x" "x")))
  (.atom (.opened (.sing "x"))))
example : model.valid = true := by decide
example : shadow.ok (fun _ => none) = false := by decide
example : shadow.run model (fun _ => 0) = false := by decide
#guard ((run model shadow {} 100).2.map Prod.fst) == some true
end MDA.Store.Regression
