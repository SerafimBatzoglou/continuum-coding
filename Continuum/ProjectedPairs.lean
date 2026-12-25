import Continuum.ProjectedPathsSplit

/-! # Bounding the possible labels of a path and separating pairs on one high level -/

noncomputable section
namespace Continuum.Preparation.Batch.Grove
open Cardinal Set Value BooleanTest StationaryName
open Iteration.Final (Same)
open BooleanTest.Game (pick_at left_at right_at)
variable {P : Type} [Preorder P] {θ ρ : Cardinal.{0}} {p q r : P}
    {i j k h : Index ρ}

variable {x y z : Path P ρ} {T U V : Level P θ ρ}

variable {I J : Type}


variable {R : Type} [Preorder R] {τ : Cardinal.{0}} {G : Ranked R P ρ}
    {a c d : R} {u : Set I}

variable {π : Projection R P} {μ β : Cardinal.{0}} {B : Levels P β μ}
  {X : Path R μ} {u v : Index β} {o t h₀ : Index μ}

variable {S : Set (Index β)} {z : Index μ × Index μ}

def AtLabel (π : Projection R P) (B : Levels P β μ) (X : Path R μ)
    (h : Index μ) (b : Index β) (r : R) :=
  (node (moveTree π B) (h,b)).atCond r ∧ Agree r h X (project π (B h b))

def LabelBound (π : Projection R P) (B : Levels P β μ) (X : Path R μ)
    (h : Index μ) (p : P) (S : Set (Index β)) :=
  ∀ r b, AtLabel π B X h b r → Compatible p (π.proj r) → b ∈ S

theorem label_bound (s : Pools P θ τ ρ) (cc : π.QuotientCC ρ) (B : Levels P β μ)
    (X : Path R μ) (h : Index μ) (p : P) :
    ∃ q ≤ p, ∃ S : Set (Index β), #S ≤ τ ∧ LabelBound π B X h q S := by
  let A b r := cone (π.proj r) ⊓ Value.const P (AtLabel π B X h b r)
  obtain ⟨q,k,S,small,w⟩ := s.labels cc p A (fun _ _ _ _ m => m.1) (by
    intro q _ i j ne x y m n z d e _
    have a : AtLabel π B X h i x := m.2
    have b : AtLabel π B X h j y := n.2
    exact ne (unique_label (Value.down _ d a.1) (Value.down _ e b.1)
      ((a.2.down d).symm.trans (b.2.down e))))
  refine ⟨q,k,S,small,?_⟩
  rintro r b n ⟨t,l,g⟩
  exact w t l b r ⟨fun _ d => ⟨_,le_rfl,d.trans g⟩,n⟩

def Separates (B : Levels P β μ) (h : Index μ) (z : Index μ × Index μ)
    (u v : Index β) (p : P) :=
  Agree p z.1 (B h u) (B h v) ∧ (B h u z.2).atCond p ∧ (B h v z.2)ᶜ.atCond p

theorem Opposite.separates (w : Opposite B π X a z p) (m : CofinalPath (moveTree π B) a X)
    (bound : LabelBound π B X h₀ q S) (pq : p ≤ q) (lt : z.2 < h₀) :
    ∃ r ≤ p, ∃ u v : S, Separates B h₀ z u.val v.val r := by
  obtain ⟨le,b,d,e,da,ea,pd,pe,y,t,g,n⟩ := w
  obtain ⟨f,l,k⟩ := π.lift _ _ pd
  obtain ⟨r,j,u,nu,gu⟩ := ((m h₀).down (l.trans da)).label
  have rp := (π.mono j).trans k
  obtain ⟨o,h,k'⟩ := π.lift _ _ (rp.trans pe)
  obtain ⟨s,i,v,nv,gv⟩ := ((m h₀).down (h.trans ea)).label
  have sr := (π.mono i).trans k'
  have a' : u ∈ S := bound r u ⟨nu,gu⟩ ⟨_,rp.trans pq,le_rfl⟩
  have b' : v ∈ S := bound s v ⟨nv,gv⟩ ⟨_,sr.trans (rp.trans pq),le_rfl⟩
  have lo := le.trans lt.le
  have y' : Agree (π.proj r) z.1 (B h₀ u) (B z.1 b) :=
    agree_iff.mp ((gu.symm.cut lo).trans (y.down (j.trans l)))
  have t' : Agree (π.proj s) z.1 (B h₀ v) (B z.1 b) :=
    agree_iff.mp ((gv.symm.cut lo).trans (t.down (i.trans h)))
  refine ⟨_,sr.trans rp,⟨u,a'⟩,⟨v,b'⟩,(y'.down sr).trans t'.symm,
    Value.down (B h₀ u z.2) sr ((gu _ lt r le_rfl).mp (Value.down _ (j.trans l) g)),?_⟩
  intro z' d' h'
  obtain ⟨x,xs,y''⟩ := π.lift _ _ d'
  exact n x (xs.trans (i.trans h)) ((gv _ lt x xs).mpr (Value.down (B h₀ v z.2) y'' h'))

end Continuum.Preparation.Batch.Grove
end
