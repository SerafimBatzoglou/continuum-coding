import SingularParamCuts
noncomputable section
namespace Singular.Wide.Ordering
open Continuum Language Godel Ranks Syntax Cardinal Ordinal
open Param (Space Record)
variable {κ : Cardinal.{0}} {A : Z}
variable {b : Bool}

theorem existsInitial (h : Canonical κ A) (y : D κ b) : ∃ S, Initial h b y S := by
  let L := book h b
  let f := fun j : {j : (Pos κ) // j < L.first y} => name b (L.atPos j.val)
  refine ⟨ZFSet.range f,fun z => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,(L.earliest _).trans_lt j.property,rfl⟩
  · rintro ⟨x,m,rfl⟩
    exact ⟨⟨_,m⟩,by change name b (L.atPos (L.first x)) = _; rw [L.hit]⟩

open Orders (Admitted synAdmit Key args)
def Less (b : Bool) (k x y W : Z) :=
  Admitted b k x ∧ Admitted b k y ∧ ∃ S ∈ W, ∃ B ∈ W, Cut b k S B ∧ x ∈ S ∧ ¬ y ∈ S

def Sign (b : Bool) : Bool → Z → Z → Z → Z → Prop
  | true, k, x, y, W => Less b k x y W
  | false, k, x, y, W =>
    ¬ Admitted b k x ∨ ¬ Admitted b k y ∨ x = y ∨ Less b k y x W

variable {W : Type 1} {α : Type} {v : Env W α} {a c d e : W → Z}

theorem synLess (b : Bool) (k : Term v a) (x : Term v c) (y : Term v d) (u : Term v e) :
    Built v (fun w => Less b (a w) (c w) (d w) (e w)) := by
  unfold Less
  repeat' first | apply synAdmit | apply synCut | matrixStep

theorem signSyntax (b s : Bool) : ∃ p : Matrix (Option Key), ∀ w, p.eval belongs w ↔
    Sign b s (w (some none)) (w (some (some false))) (w (some (some true))) (w none) := by
  apply liftToMatrix
  cases s <;> simp only [Sign] <;> repeat' first | apply synLess | apply synAdmit | matrixStep

def comparison (b s : Bool) : Existential Key := ⟨(signSyntax b s).choose⟩

theorem inH (inf : ℵ₀ ≤ κ) (p : Existential Key) (u : Key → Space κ) :
    p.inClass u ↔ p.inV (Subtype.val ∘ u) := by
  have aux (Y : Z → Prop) (e : Y = Height.At (Order.succ κ)) (r : Key → Subtype Y) :
      p.inClass r ↔ p.inV (Subtype.val ∘ r) := by
    subst Y
    let v : Option Key → Key ⊕ Unit := fun i => i.elim (.inr ()) Sum.inl
    have eq {X : Type 1} (s : Key → X) (t : Unit → X) :
        (Sum.elim s t) ∘ v = Matrix.add s (t ()) := by funext i; cases i <;> rfl
    have m := smallWitness inf (p.check.rename v) r
    simp only [Matrix.eval_rename,eq] at m
    exact Iff.trans ⟨fun ⟨w,h⟩ => ⟨fun _ => w,h⟩,fun ⟨w,h⟩ => ⟨w (),h⟩⟩
      (Iff.trans m ⟨fun ⟨w,h⟩ => ⟨w (),h⟩,fun ⟨w,h⟩ => ⟨fun _ => w,h⟩⟩)
  exact aux _ rfl u

theorem sign_iff (inf : ℵ₀ ≤ κ) (b s : Bool) (x y : Space κ) :
    (comparison b s).inClass (args (Param.point inf) x y) ↔ ∃ W, Sign b s κ.ord.toZFSet x.val y.val W := by
  rw [inH inf]
  exact exists_congr fun _ => (signSyntax b s).choose_spec _

theorem admitted (b : Bool) (x : Space κ) :
    Admitted b κ.ord.toZFSet x.val ↔ ∃ u : D κ b, encode b u = x := by
  cases b
  · exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩
  · constructor
    · intro u
      exact ⟨⟨x,u⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact (show Sub κ from u).property

def Precedes (h : Canonical κ A) (b : Bool) (x y : Space κ) :=
  ∃ u v : D κ b, encode b u = x ∧ encode b v = y ∧ (book h b).before u v

theorem less_iff (h : Canonical κ A) (b : Bool) (x y : Space κ) :
    (∃ W, Less b κ.ord.toZFSet x.val y.val W) ↔ Precedes h b x y := by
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

theorem yes (h : Canonical κ A) (b : Bool) (x y : Space κ) :
    (comparison b true).inClass (args (Param.point h.inf) x y) ↔ Precedes h b x y :=
  (sign_iff h.inf ..).trans (less_iff h b x y)

theorem negative (h : Canonical κ A) (b : Bool) (x y : Space κ) :
    (comparison b false).inClass (args (Param.point h.inf) x y) ↔ ¬Precedes h b x y := by
  rw [sign_iff h.inf]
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
    by_cases m : Admitted b κ.ord.toZFSet x.val
    · by_cases k : Admitted b κ.ord.toZFSet y.val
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


end Singular.Wide.Ordering
end
