module

public import Continuum.HeightTable
public import Continuum.LevelTree

/-! # Bounded checks for ordinal trees and their three predicate bits -/

@[expose] public section
namespace Continuum.FiniteHeight.Trees
open Language Cardinal
variable {height : ℕ}

variable {ρ : Cardinal.{0}}

def Valid (L R : Continuum.Index ρ → Continuum.Index ρ → Prop) : Prop :=
  (∀ i, ∃ u, L u i) ∧
  (∀ u i j, L u i → L u j → i = j) ∧
  (∀ u v, R u v → ∃ i j, L u i ∧ L v j ∧ i < j) ∧
  (∀ u v w, R u v → R v w → R u w) ∧
  (∀ i j v, i < j → L v j → ∃ u, L u i ∧ R u v) ∧
  (∀ u v w, R u w → R v w → R u v ∨ u = v ∨ R v u)

theorem valid_iff (L R : Continuum.Index ρ → Continuum.Index ρ → Prop) :
    Valid L R ↔ ∃ T : LevelTree ρ, L = (fun u i => u ∈ T.level i) ∧ R = T.pred := by
  constructor
  · rintro ⟨onto,dis,ty,tr,prev,lin⟩
    have ne {u v i} (l : L u i) (r : L v i) (p : R u v) : False := by
      obtain ⟨a,b,ha,hb,lt⟩ := ty _ _ p
      exact lt.ne ((dis _ _ _ ha l).trans (dis _ _ _ r hb))
    let T : LevelTree ρ := {
      level := fun i => {u | L u i}
      pred := R
      onto := onto
      disjoint := fun {_ _ _} => dis _ _ _
      typed := fun {_ _} => ty _ _
      trans := fun {_ _ _} => tr _ _ _
      previous := by
        intro i j v lt hv
        obtain ⟨u,l,p⟩ := prev i j v lt hv
        refine ⟨u,⟨l,p⟩,?_⟩
        rintro w ⟨hw,pw⟩
        rcases lin _ _ _ pw p with h|h|h
        · exact (ne hw l h).elim
        · exact h
        · exact (ne l hw h).elim
      linear := fun {_ _ _} => lin _ _ _ }
    exact ⟨T,rfl,rfl⟩
  · rintro ⟨T,rfl,rfl⟩
    exact ⟨T.onto,fun _ _ _ => T.disjoint,fun _ _ => T.typed,fun _ _ _ => T.trans,
      fun _ _ _ lt hv => (T.previous lt hv).exists,fun _ _ _ => T.linear⟩

variable (h : ρ ≤ base height)

def Rep (a b : V height) (T : LevelTree ρ) : Prop :=
  (Codec.ordinal h).relation (Codec.ordinal h) a = (fun u i => u ∈ T.level i) ∧
  (Codec.ordinal h).relation (Codec.ordinal h) b = T.pred

theorem total (T : LevelTree ρ) : ∃ a b, Rep h a b T := by
  obtain ⟨a,l⟩ := (Codec.ordinal h).relation_onto (Codec.ordinal h) (fun u i => u ∈ T.level i)
  obtain ⟨b,r⟩ := (Codec.ordinal h).relation_onto (Codec.ordinal h) T.pred
  exact ⟨a,b,l,r⟩

universe u v
variable {Γ : Type u} {X : Type v} {C : Context height Γ} {a b : Γ → V height}

noncomputable def check (c : C.Ref (fun _ => Codec.carrier h)) (A : C.Ref a) (B : C.Ref b) :
    C.Bounded (fun γ => ∃ T, Rep h (a γ) (b γ) T) := by
  let e := (Codec.ordinal h).val
  let d := Codec.domain h c
  let d₂ := d.up e
  let d₃ := d₂.up e
  let d₄ := d₃.up e
  let X := C.bind e
  let Y := X.bind e
  let Z := Y.bind e
  let x := (C.last e).up e
  let y := X.last e
  let z := Y.last e
  let w := Z.last e
  let L := (A.up e).up e
  let R := (B.up e).up e
  let u := x.up e
  let v := y.up e
  let l := L.up e
  let r := R.up e
  let onto := d.all (d₂.ex (L.link y x))
  let dis := d.all (d₂.all (d₃.all ((l.link u v).imp ((l.link u z).imp (v.eq z)))))
  let step := ((l.up e).link (u.up e) (z.up e)).and
    (((l.up e).link (v.up e) w).and ((z.up e).inside w))
  let typed := d.all (d₂.all ((R.link x y).imp (d₃.ex (d₄.ex step))))
  let trans := d.all (d₂.all (d₃.all ((r.link u v).imp ((r.link v z).imp (r.link u z)))))
  let prev := d.all (d₂.all (d₃.all ((u.inside v).imp ((l.link z v).imp (d₄.ex
    (((l.up e).link w (u.up e)).and ((r.up e).link w (z.up e))))))))
  let lin := d.all (d₂.all (d₃.all ((r.link u z).imp ((r.link v z).imp
    ((r.link u v).or ((u.eq v).or (r.link v u)))))))
  apply (onto.and (dis.and (typed.and (trans.and (prev.and lin))))).congr
  intro γ
  refine Iff.trans ?_ (valid_iff ((Codec.ordinal h).relation (Codec.ordinal h) (a γ))
    ((Codec.ordinal h).relation (Codec.ordinal h) (b γ)))
  simp only [Valid,e,Codec.ordinal_mem,(Codec.ordinal h).inj.eq_iff]
  rfl

noncomputable def someTree (c : C.Ref (fun _ => Codec.carrier h))
    (p : Γ → LevelTree ρ → Prop) (f : (C.extend (Rep h)).Code (fun z => p z.1 z.2.x)) :
    C.Code (fun γ => ∃ T, p γ T) :=
  Context.two _ (total h) (check h ((c.up id).up id)
    ((C.last id).up id) ((C.bind id).last id)).code p f

theorem zero_iff (i : Continuum.Index ρ) : (¬ ∃ j : Continuum.Index ρ, j < i) ↔ Continuum.Index.rank i = 0 := by
  constructor
  · intro no
    by_contra ne
    have lt : 0 < Continuum.Index.rank i := bot_lt_iff_ne_bot.mpr ne
    exact no ⟨Continuum.Index.ofOrd 0 (lt.trans (Continuum.Index.rank_lt i)),
      Continuum.Index.rank_lt_rank.mp (by rw [Continuum.Index.rank_ofOrd]; exact lt)⟩
  · rintro eq ⟨j,lt⟩
    have t := Continuum.Index.rank_lt_rank.mpr lt
    rw [eq] at t
    exact not_lt_of_ge bot_le t

structure Named (C : Context height Γ) (T : Γ → LevelTree ρ) where
  L : Γ → V height
  R : Γ → V height
  height : C.Ref L
  pred : C.Ref R
  valid : ∀ γ, Rep h (L γ) (R γ) (T γ)

namespace Named
variable {h} {T : Γ → LevelTree ρ}

def fresh (C : Context height Γ) (h : ρ ≤ base height) :
    Named h (C.extend (Rep h)) (fun z => z.2.x) :=
  ⟨fun z => z.2.a,fun z => z.2.b,C.first _,C.second _,fun z => z.2.valid⟩

def up (t : Named h C T) (e : X → V height) : Named h (C.bind e) (fun z => T z.1) :=
  ⟨fun z => t.L z.1,fun z => t.R z.1,t.height.up e,t.pred.up e,fun z => t.valid z.1⟩

def extend (t : Named h C T) (S : V height → V height → X → Prop) :
    Named h (C.extend S) (fun z => T z.1) :=
  ⟨fun z => t.L z.1,fun z => t.R z.1,t.height.extend S,t.pred.extend S,fun z => t.valid z.1⟩

noncomputable def level (t : Named h C T) (x y : Γ → Continuum.Index ρ)
    (u : C.Ref (fun γ => (Codec.ordinal h).val (x γ)))
    (v : C.Ref (fun γ => (Codec.ordinal h).val (y γ))) :
    C.Bounded (fun γ => x γ ∈ (T γ).level (y γ)) :=
  (t.height.link u v).congr fun γ =>
    iff_of_eq (congrFun (congrFun (t.valid γ).1 (x γ)) (y γ))

noncomputable def before (t : Named h C T) (x y : Γ → Continuum.Index ρ)
    (u : C.Ref (fun γ => (Codec.ordinal h).val (x γ)))
    (v : C.Ref (fun γ => (Codec.ordinal h).val (y γ))) :
    C.Bounded (fun γ => (T γ).pred (x γ) (y γ)) :=
  (t.pred.link u v).congr fun γ =>
    iff_of_eq (congrFun (congrFun (t.valid γ).2 (x γ)) (y γ))

noncomputable def bit (t : Named h C T) (c : C.Ref (fun _ => Codec.carrier h))
    (k : Fin 3) (x y : Γ → Continuum.Index ρ)
    (u : C.Ref (fun γ => (Codec.ordinal h).val (x γ)))
    (v : C.Ref (fun γ => (Codec.ordinal h).val (y γ))) :
    C.Bounded (fun γ => (T γ).bit k (x γ) (y γ) = true) := by
  rcases k with ⟨k,hk⟩
  match k with
  | 0 =>
    let d := Codec.domain h c
    let e := (Codec.ordinal h).val
    let node := d.ex ((t.up e).level (fun z => x z.1) Prod.snd (u.up e) (C.last e))
    let empty := (d.ex ((C.last e).inside (v.up e))).neg
    apply (node.and empty).congr
    intro γ
    change _ ↔ (T γ).bit 0 _ _ = true
    simp only [e,Codec.ordinal_mem,zero_iff,LevelTree.bit_zero,LevelTree.node]
  | 1 => exact (t.before x y u v).congr fun γ => ((T γ).bit_one _ _).symm
  | 2 => exact (t.level x y u v).congr fun γ => ((T γ).bit_two _ _).symm
  | _+3 => omega

/-- A set of nodes meeting each level in which all choices at distinct
levels are ordered gives a branch by selection. -/
theorem hits_iff (T : LevelTree ρ) :
    (∃ S : Set (Continuum.Index ρ), (∀ i, ∃ x, x ∈ S ∧ x ∈ T.level i) ∧
      ∀ i j x y, i < j → x ∈ S → x ∈ T.level i → y ∈ S → y ∈ T.level j → T.pred x y)
      ↔ T.HasBranch := by
  constructor
  · rintro ⟨S,hit,ord⟩
    choose f hf lev using hit
    exact ⟨f,lev,fun i j lt => ord i j _ _ lt (hf i) (lev i) (hf j) (lev j)⟩
  · rintro ⟨f,lev,p⟩
    refine ⟨Set.range f,fun i => ⟨f i,⟨i,rfl⟩,lev i⟩,?_⟩
    rintro i j _ _ lt ⟨k,rfl⟩ hk ⟨l,rfl⟩ hl
    rw [← T.disjoint (lev k) hk,← T.disjoint (lev l) hl] at lt
    exact p lt

noncomputable def branch (t : Named h C T) (c : C.Ref (fun _ => Codec.carrier h)) :
    C.Code (fun γ => (T γ).HasBranch) := by
  let e := (Codec.ordinal h).val
  let d := (Codec.domain h c).up id
  let A := C.bind id
  let B := A.bind e
  let D := B.bind e
  let E := D.bind e
  let s := ((C.last id).up e).up e
  let i := (A.last e).up e
  let j := B.last e
  let tr := ((t.up id).up e).up e
  let good := (j.inside s).and (tr.level Prod.snd (fun z => z.1.2) j i)
  let hit := d.all ((d.up e).ex good)
  let u := (D.last e).up e
  let v := E.last e
  let r := (s.up e).up e
  let tree := (tr.up e).up e
  let levx := tree.level (fun z => z.1.2) (fun z => z.1.1.1.2) u ((i.up e).up e)
  let levy := tree.level Prod.snd (fun z => z.1.1.2) v ((j.up e).up e)
  let ord := tree.before (fun z => z.1.2) Prod.snd u v
  let test := (((i.inside j).up e).up e).imp ((u.inside r).imp
    (levx.imp ((v.inside r).imp (levy.imp ord))))
  let chain := d.all ((d.up e).all (((d.up e).up e).all ((((d.up e).up e).up e).all test)))
  apply (Context.any (hit.and chain).code).congr
  intro γ
  rw [← hits_iff]
  simp only [e,Codec.ordinal_mem]
  exact ((Codec.ordinal h).view_onto.exists (p := fun S =>
    (∀ i, ∃ x, x ∈ S ∧ x ∈ (T γ).level i) ∧ ∀ i j x y,
      i < j → x ∈ S → x ∈ (T γ).level i → y ∈ S → y ∈ (T γ).level j → (T γ).pred x y)).symm

end Named
end Continuum.FiniteHeight.Trees
