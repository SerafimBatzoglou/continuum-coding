import SingularGoodCuts
/-! Local comparison and its complement on the full square of the hereditary domain. -/
noncomputable section
namespace Singular.Orders
open Continuum Language Godel Ranks Syntax Cardinal Ordinal

variable {A : V} {b : Bool}

theorem existsInitial (h : Canonical A) (y : D b) : ∃ S, Initial h b y S := by
  let L := book h b
  let f := fun j : {j : Pos // j < L.first y} => name b (L.atPos j.val)
  refine ⟨ZFSet.range f,fun z => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,(L.earliest _).trans_lt j.property,rfl⟩
  · rintro ⟨x,m,rfl⟩
    exact ⟨⟨_,m⟩,by change name b (L.atPos (L.first x)) = _; rw [L.hit]⟩

def Admitted : Bool → Z → Z → Prop
  | false, _, x => x = x
  | true, k, x => x ⊆ k

def Less (b : Bool) (k x y W : Z) :=
  Admitted b k x ∧ Admitted b k y ∧ ∃ S ∈ W, ∃ B ∈ W, Cut b k S B ∧ x ∈ S ∧ ¬ y ∈ S

def Sign (b : Bool) : Bool → Z → Z → Z → Z → Prop
  | true, k, x, y, W => Less b k x y W
  | false, k, x, y, W =>
    ¬ Admitted b k x ∨ ¬ Admitted b k y ∨ x = y ∨ Less b k y x W

variable {W : Type 1} {α : Type} {v : Env W α} {a c d e : W → Z}

theorem synAdmit (b : Bool) (k : Term v a) (z : Term v c) :
    Built v (fun w => Admitted b (a w) (c w)) := by
  cases b
  · exact relEq z z
  · exact relSub z k

theorem synLess (b : Bool) (k : Term v a) (x : Term v c) (y : Term v d) (u : Term v e) :
    Built v (fun w => Less b (a w) (c w) (d w) (e w)) := by
  unfold Less
  repeat' first | apply synAdmit | apply synCut | matrixStep

abbrev Key := Option Bool
def args {X : Type 1} (k x y : X) : Key → X := Matrix.add (duoArgs x y) k

theorem signSyntax (b s : Bool) : ∃ p : Matrix (Option Key), ∀ w, p.eval belongs w ↔
    Sign b s (w (some none)) (w (some (some false))) (w (some (some true))) (w none) := by
  apply liftToMatrix
  cases s <;> simp only [Sign] <;> repeat' first | apply synLess | apply synAdmit | matrixStep

def comparison (b s : Bool) : Existential Key := ⟨(signSyntax b s).choose⟩

theorem inH (p : Existential Key) (u : Key → V) :
    p.inClass u ↔ p.inV (Subtype.val ∘ u) := by
  have aux (Y : Z → Prop) (e : Y = Height.At μ) (r : Key → Subtype Y) :
      p.inClass r ↔ p.inV (Subtype.val ∘ r) := by
    subst Y
    let v : Option Key → Key ⊕ Unit := fun i => i.elim (.inr ()) Sum.inl
    have eq {X : Type 1} (s : Key → X) (t : Unit → X) :
        (Sum.elim s t) ∘ v = Matrix.add s (t ()) := by funext i; cases i <;> rfl
    have m := smallWitness (aleph0_le_aleph ω) (p.check.rename v) r
    simp only [Matrix.eval_rename,eq] at m
    exact Iff.trans ⟨fun ⟨w,h⟩ => ⟨fun _ => w,h⟩,fun ⟨w,h⟩ => ⟨w (),h⟩⟩
      (Iff.trans m ⟨fun ⟨w,h⟩ => ⟨w (),h⟩,fun ⟨w,h⟩ => ⟨fun _ => w,h⟩⟩)
  exact aux _ height u

theorem sign_iff (b s : Bool) (x y : V) :
    (comparison b s).inClass (args top x y) ↔ ∃ W, Sign b s top.val x.val y.val W := by
  rw [inH]
  exact exists_congr fun _ => (signSyntax b s).choose_spec _

theorem admitted (b : Bool) (x : V) :
    Admitted b top.val x.val ↔ ∃ u : D b, encode b u = x := by
  cases b
  · exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩
  · constructor
    · intro u
      exact ⟨⟨x,(subset_iff ..).mpr u⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact (subset_iff ..).mp (show Subsets top from u).property

def Precedes (h : Canonical A) (b : Bool) (x y : V) :=
  ∃ u v : D b, encode b u = x ∧ encode b v = y ∧ (book h b).before u v

theorem less_iff (h : Canonical A) (b : Bool) (x y : V) :
    (∃ W, Less b top.val x.val y.val W) ↔ Precedes h b x y := by
  let L := book h b
  constructor
  · rintro ⟨W,p,q,S,_,B,_,c,m,n⟩
    obtain ⟨u,rfl⟩ := (admitted b x).mp p
    obtain ⟨v,rfl⟩ := (admitted b y).mp q
    obtain ⟨t,r⟩ := exactCut h c
    obtain ⟨a,i,e⟩ := (r _).mp m
    obtain rfl := name_inj b (show name b a = name b u from e)
    exact ⟨_,_,rfl,rfl,lt_of_lt_of_le i (le_of_not_gt fun l => n ((r _).mpr ⟨v,l,rfl⟩))⟩
  · rintro ⟨u,v,rfl,rfl,lt⟩
    obtain ⟨S,s⟩ := existsInitial h v
    obtain ⟨B,c⟩ := buildCut h v s
    refine ⟨{S,B},(admitted ..).mpr ⟨_,rfl⟩,(admitted ..).mpr ⟨_,rfl⟩,
      S,by simp,B,by simp,c,(s _).mpr ⟨u,lt,rfl⟩,?_⟩
    intro m
    obtain ⟨x,l,e⟩ := (s (name b v)).mp m
    obtain rfl := name_inj b e
    exact lt_irrefl _ l

theorem yes (h : Canonical A) (b : Bool) (x y : V) :
    (comparison b true).inClass (args top x y) ↔ Precedes h b x y :=
  (sign_iff ..).trans (less_iff h b x y)

theorem negative (h : Canonical A) (b : Bool) (x y : V) :
    (comparison b false).inClass (args top x y) ↔ ¬Precedes h b x y := by
  rw [sign_iff]
  simp only [Sign]
  constructor
  · rintro ⟨W,n⟩ ⟨u,v,rfl,rfl,l⟩
    rcases n with m|m|m|m
    · exact m ((admitted ..).mpr ⟨u,rfl⟩)
    · exact m ((admitted ..).mpr ⟨v,rfl⟩)
    · obtain rfl := name_inj b (show name b u = name b v from m)
      exact lt_irrefl _ l
    · obtain ⟨r,s,p,q,t⟩ := (less_iff h b _ _).mp ⟨W,m⟩
      obtain rfl := inj b p
      obtain rfl := inj b q
      exact lt_asymm l t
  · intro n
    by_cases m : Admitted b top.val x.val
    · by_cases k : Admitted b top.val y.val
      · obtain ⟨u,rfl⟩ := (admitted b x).mp m
        obtain ⟨v,rfl⟩ := (admitted b y).mp k
        let L := book h b
        rcases lt_trichotomy (L.first u) (L.first v) with l|l|l
        · exact (n ⟨_,_,rfl,rfl,l⟩).elim
        · obtain rfl := L.first_inj l
          exact ⟨∅,.inr (.inr (.inl rfl))⟩
        · obtain ⟨W,t⟩ := (less_iff h b (encode b v) (encode b u)).mpr ⟨_,_,rfl,rfl,l⟩
          exact ⟨W,.inr (.inr (.inr t))⟩
      · exact ⟨∅,.inr (.inl k)⟩
    · exact ⟨∅,.inl m⟩

end Singular.Orders
end
