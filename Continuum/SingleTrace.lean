import Continuum.RelativeCardinals

/-! # The local chain condition of an unused tree through a forcing with small traces -/

noncomputable section
namespace Continuum.Preparation.Batch
open Cardinal Set Value BooleanTest StationaryName
open BooleanTest.Game (left_at right_at pick_at)
variable {θ τ ρ : Cardinal.{0}} {P V I X Y : Type} [Preorder P]
  {p q r : P} {s : X → Set V} {idx : X → Index ρ} {W : X → P → Prop} {root : Set V}
variable {R : Type} [Preorder R] {π : Projection R P} {a : R}
open Grove (Node Levels SingleCC Agree branchAt moveTree agree_iff)
variable {B : Levels P θ ρ}

theorem Pools.single_pair (s₀ : Pools P θ τ ρ) (h : Room τ s idx W root p)
    (small : ∀ x, #(s x) < θ) (down : ∀ x q z, z ≤ q → W x q → W x z)
    (cc : SingleCC B p) (N : X → Node θ ρ) :
    ∃ q ≤ p, ∃ x y, idx x < idx y ∧ W x q ∧ W y q ∧ s x ∩ s y ⊆ root ∧
      Agree q (min (N x).1 (N y).1) (branchAt B (N x)) (branchAt B (N y)) := by
  obtain ⟨F,hist⟩ := s₀.rows h small
  let M (i : Index ρ) (v : Node θ ρ) := Value.close fun q =>
    ∃ t : (F i).row.dom, q ≤ t.val ∧ N ((F i).val t) = v
  have tot (i) : (⨆ v, M i v).atCond p := by
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,m,z,k,y⟩ := (F i).row.pred q l
    let t : (F i).row.dom := ⟨r,m⟩
    exact ⟨z,k,N ((F i).val t),fun _ l => ⟨_,le_rfl,t,l.trans y,rfl⟩⟩
  obtain ⟨q,l,i,j,g,v,w,m,n,e⟩ := cc M tot
  obtain ⟨y,k,b,d,rfl⟩ := m q le_rfl
  obtain ⟨z,f,c,u,rfl⟩ := n y k
  obtain ⟨t,sub⟩ := hist i j g b c ⟨z,f.trans d,u⟩
  exact ⟨z,f.trans (k.trans l),_,_,t,down _ _ _ (f.trans d) ((F i).ok b),
    down _ _ _ u ((F j).ok c),sub,e.down (f.trans k)⟩



theorem Traces.single (t : Traces π θ τ V) (s₀ : Pools P θ τ ρ)
    (cc : ∀ q ≤ π.proj a, SingleCC B q) : SingleCC (moveTree π B) a := by
  intro X tot
  let U := Index ρ × t.good × Node θ ρ
  let S (x : U) := t.supp x.2.1.val
  let W (x : U) q := q ≤ π.proj x.2.1.val ∧ x.2.1.val ≤ a ∧ (X x.1 x.2.2).atCond x.2.1.val
  have small (x : U) : #(S x) < θ := t.small _
  have down (x : U) (q z) (l : z ≤ q) (h : W x q) : W x z := ⟨l.trans h.1,h.2⟩
  have many : Abundant Prod.fst W (π.proj a) := by
    intro q l j
    obtain ⟨b,k,e⟩ := π.lift _ _ l
    obtain ⟨z,d,v,h⟩ := (some_at ..).mp (tot j) b k
    obtain ⟨y,c,o⟩ := t.dense z
    exact ⟨_,(π.mono (c.trans d)).trans e,(j,⟨y,o⟩,v),
      ⟨le_rfl,c.trans (d.trans k),Value.down _ c h⟩,le_rfl⟩
  obtain ⟨q,l,D,m,r⟩ := s₀.root_search many small down
  obtain ⟨p,k,b,h⟩ := s₀.thin r down (fun x => t.color D m x.2.1) (mk_ord_toType _).le
  obtain ⟨w,e,x,y,g,⟨vx,fx⟩,⟨vy,fy⟩,sub,o⟩ := s₀.single_pair h small
    (fun _ _ _ l h => ⟨down _ _ _ l h.1,h.2⟩) (cc p (k.trans l)) (fun x => x.2.2)
  obtain ⟨z,c,d,u⟩ := t.join D m _ _ sub (fx.trans fy.symm) w vx.1 vy.1
  exact ⟨z,c.trans vx.2.1,x.1,y.1,g,x.2.2,y.2.2,Value.down _ c vx.2.2,
    Value.down _ d vy.2.2,agree_iff.mpr (o.down u)⟩

end Continuum.Preparation.Batch
end
