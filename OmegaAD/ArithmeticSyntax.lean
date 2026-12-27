import OmegaAD.Arithmetic

noncomputable section
namespace OmegaAD.Logic
open Continuum Forcing Value Pattern
variable {Γ : Type} {C : Context Γ} {g : Guard} {s t u : Γ → I}
    {P : Type} [Preorder P]

theorem Pack.valid (Y : Forcing.Name P) : (canonical Y).laws = ⊤ := by
  apply Value.ext
  intro p
  refine iff_of_true ?_ True.intro
  simp only [laws,base,step,origin,recurse,inf_at,all_at,imp_at,bi_at]
  refine ⟨?_,?_,?_,?_⟩
  · intro a _ _ h
    exact ⟨fun _ _ e => Bool.false_ne_true ((Start.even h).symm.trans e),
      fun _ _ => nat_start h⟩
  · intro a
    refine ⟨?_,fun _ _ => nat_inc a⟩
    intro q _
    change odd (inc a) = true ↔ ∀ r ≤ q, ¬odd a = true
    rw [odd_inc]
    cases odd a <;> simp
    exact ⟨q,le_rfl⟩
  · intro a c q _
    exact canonical_J Y a c 0 q
  · intro a i c q _ h r _
    change NatI i at h
    obtain ⟨n,rfl⟩ := h
    rw [← nat_succ,canonical_J,jump_succ,some_at]
    constructor
    · rintro rfl s _
      exact ⟨s,le_rfl,_,(canonical_J Y _ _ _ s).mpr rfl,rfl⟩
    · intro e
      obtain ⟨s,_,d,k,f⟩ := e r le_rfl
      change inc d = c at f
      exact f.symm.trans (congrArg inc ((canonical_J Y _ _ _ s).mp k))

def Term.jT [HasPair g] (a : Term g C s) (n : Term g C t) (c : Term g C u) :
    Test g C (fun w x => w.pack.J (s x) (t x) (u x)) :=
  (a.ixT (n.ixT c)).mem (.u .jump)

def lawsT (C : Context Γ) : Test paired C (fun w _ => w.pack.laws) := by
  let a := Term.last paired C
  let n := Term.last paired C.addVar
  let c := Term.last paired C.addVar.addVar
  let d := Term.last paired C.addVar.addVar.addVar
  unfold Pack.laws
  apply Test.and
  · unfold Pack.base
    apply Test.all
    exact a.start.imp ((a.mem (.u .odds)).neg.and ((a.mem (.u .finite)).bi
      (a.eqT (Term.zero _ _))))
  apply Test.and
  · unfold Pack.step
    apply Test.all
    exact ((a.succ.mem (.u .odds)).bi (a.mem (.u .odds)).neg).and
      ((a.succ.mem (.u .finite)).bi (a.mem (.u .finite)))
  apply Test.and
  · unfold Pack.origin
    apply Test.all
    apply Test.all
    exact (a.up.jT (Term.zero _ _) n).bi (n.eqT a.up)
  unfold Pack.recurse
  apply Test.all
  apply Test.all
  apply Test.all
  apply (n.up.mem (.u .finite)).imp
  apply (a.up.up.jT n.up.succ c).bi
  apply Test.ex
  exact (a.up.up.up.jT n.up.up d).and (d.succ.eqT c.up)

def arithmetic : Guard where
  holds w p := w.guard.atCond p ∧ w.pack.laws.atCond p
  down l h := ⟨Value.down _ l h.1,Value.down _ l h.2⟩

instance : HasPair arithmetic := ⟨fun h => h.1⟩

def Test.arith {f : Sem Γ} (t : Test arithmetic C f) :
    Test paired C (fun w x => w.pack.lawsᶜ ⊔ f w x) where
  raw := .neg (.and (lawsT C).raw (.neg t.raw))
  sound w p ok x := by
    simp only [Raw.eval,compl_inf,compl_compl,imp_at]
    constructor
    · intro h q k a
      have b := paired.down k ok
      exact (t.sound w q ⟨b,a⟩ x).mp (h q k (((lawsT C).sound w q b x).mpr a))
    · intro h q k a
      have b := paired.down k ok
      have u := ((lawsT C).sound w q b x).mp a
      exact (t.sound w q ⟨b,u⟩ x).mpr (h q k u)

def Term.natI (x : Term arithmetic C s) : Fact arithmetic C (fun y => NatI (s y)) :=
  (x.mem (.u .finite)).congr fun _ _ h _ => Pack.natural h.2 _

def Term.oddT (x : Term arithmetic C s) : Fact arithmetic C (fun y => odd (s y) = true) :=
  (x.mem (.u .odds)).congr fun _ _ h _ => Pack.parity h.2 _

def Term.jumpT {n : Γ → ℕ} (a : Term arithmetic C s)
    (i : Term arithmetic C (fun x => nat (n x))) :
    Term arithmetic C (fun x => OmegaAD.jump (s x) (n x)) where
  graph := fun {_} {_} {_} h {_} z =>
    ((a.shift h).jT (i.shift h) z.term).congr fun _ _ ok _ =>
      Pack.jump_at ok.2 _ _ _

end OmegaAD.Logic
