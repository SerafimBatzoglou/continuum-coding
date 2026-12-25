import Continuum.IdealTags

/-! # Both signs of the stationarity tag against all names for clubs -/

noncomputable section
open scoped Flypitch bSet
namespace Continuum.FiniteHeight.Template.Boolean
open Cardinal Language SmallName SmallName.Internal Value bSet
open Iteration.Final Tower.Eval BooleanTest.Game

variable {P : Type} [Preorder P] [Nonempty P] {p q : P} {m n : ℕ}
    {F : Language.Matrix (Params m)}
open Language.Matrix (add)
variable {α : Type} {v : α → Obj P} {a : Fin (m+1) → α} {b : Fin m → α}

open StationaryName
variable {i x d w : Entry m P}

theorem Responds.hit (h : Responds F p) (l : q ≤ p)
    (g : (rowValue F i.val x.val d.val w.val).atCond q)
    (one : (singletonValue d.val).atCond q) : (Tower.Full.stationary (subsetRead x)).atCond q := by
  rw [Tower.Full.stationary_iff]
  intro r k C hc
  apply Value.regular
  intro s u
  obtain ⟨o,v,_,t⟩ := h (ask x i x d w x d w (write C)) s (u.trans (k.trans l))
  have y := v.trans u
  have meet : (hitValue x.val (write C).val).atCond o :=
    (imp_at ..).mp t.2.2.2.2.1 o le_rfl ⟨Value.down _ (y.trans k) g,
      Value.down _ (y.trans k) one, (write_club C).mpr (hc.down y)⟩
  have a := (hit_iff (Value.down _ (y.trans k) (local_set g.2.1))).mp meet
  rw [write,Coordinates.trace_write] at a
  exact ⟨o,v,a⟩

theorem Responds.miss (h : Responds F p) (l : q ≤ p)
    (g : (rowValue F i.val x.val d.val w.val).atCond q)
    (zero : (d.val =ᴮ z P).atCond q) :
    ((Tower.Full.stationary (subsetRead x))ᶜ).atCond q := by
  intro r k a
  obtain ⟨s,u,y,t⟩ := h (ask x i x d w x d w x) r (k.trans l)
  have c : (clubValue m (y .club).val ⊓ (hitValue x.val (y .club).val)ᶜ).atCond s :=
    (imp_at ..).mp t.2.2.2.2.2 s le_rfl
      ⟨Value.down _ (u.trans k) g,Value.down _ (u.trans k) zero⟩
  exact c.2 s le_rfl (meets_of_stationary (Value.down _ (u.trans k) (local_set g.2.1))
    ((Tower.Full.stationary_iff _).mp (Value.down _ u a)) c.1)

def sign (s : Bool) (x : Value P) := if s then x else xᶜ

theorem Responds.tags (h : Responds F p) (l : q ≤ p) (s : Bool) (x : Entry m P) :
    (taggedValue F s x.val).atCond q ↔ (x.val ⊆ᴮ topSet P m ⊓
      sign s (Tower.Full.stationary (subsetRead x))).atCond q := by
  constructor
  · intro t
    apply Value.regular
    intro r k
    obtain ⟨a,b,i,c⟩ := (some_at ..).mp t r k
    obtain ⟨o,u,d,e⟩ := (some_at ..).mp c a le_rfl
    obtain ⟨y,v,w,f,g⟩ := (some_at ..).mp e o le_rfl
    have yp := v.trans (u.trans (b.trans (k.trans l)))
    refine ⟨y,v.trans (u.trans b),g.2.1,?_⟩
    cases s
    · exact h.miss (i := i) (x := x) (d := d) (w := w) yp g f
    · exact h.hit (i := i) (x := x) (d := d) (w := w) yp g f
  · intro t
    apply Value.regular
    intro r k
    obtain ⟨a,b,y,c⟩ := h (fun _ => x) r (k.trans l)
    let j := y .index
    let d := y .e
    let w := y .u
    have g : (rowValue F j.val x.val d.val w.val).atCond a :=
      (imp_at ..).mp c.2.2.1 a le_rfl (Value.down _ (b.trans k) t.1)
    obtain ⟨o,u,f⟩ := g.2.2.1 a le_rfl
    have G := Value.down _ u g
    have oq := u.trans (b.trans k)
    have A := Value.down _ oq t.2
    refine ⟨o,u.trans b,pick_at j (pick_at d (pick_at w ⟨?_,G⟩))⟩
    cases s
    · exact f.resolve_right fun one => A o le_rfl
        (h.hit (i := j) (x := x) (d := d) (w := w) (oq.trans l) G one)
    · exact f.resolve_left fun zero =>
        h.miss (i := j) (x := x) (d := d) (w := w) (oq.trans l) G zero o le_rfl A

end Continuum.FiniteHeight.Template.Boolean
end
