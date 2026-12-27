import SingularWideTrim
noncomputable section
namespace SingularProduct.Moving.Selector
open Continuum Cardinal Set LevelTree ContinuumChoice Value
variable {κ : Cardinal.{0}} {S : Scale κ} {T : Table κ} {Q X : Type} [Preorder Q]
    {E : Selector κ Q X} {p q : Total S T Q X}

theorem smallFlag {i : Page κ} {b : Bool} {p : E.Visible S T} :
    ((E.stored S T).side S.singular i b).atCond p ↔ (E.flag i S.singular b).atCond p.out.2 := by
  have h := Book.sideAt (s := S.singular) (i := i) (b := b) (p := p.out)
    (View.project (E.produce S T).fields) (E.produce S T).small
  rw [Book.lift_small] at h
  exact h.symm.trans E.flagAt

def asks (E : Selector κ Q X) (S : Scale κ) (T : Table κ) (n : ℕ)
    (i : Tag (S.prev n)) (a : (rows S T n i).Node) :=
  ((E.stored S T).side S.singular (S.page n i.1) i.2)ᶜ ⊔
    (E.stored S T).cell (S.page n i.1) a.height a.val

theorem askAt {n : ℕ} {i : Tag (S.prev n)} (m : i ∈ (p.1 n).supp) :
    (E.asks S T n i ((p.1 n).val i)).atCond ⟨p⟩ := by
  let a := (p.1 n).val i
  have up : ∀ v ≤ p, (E.flag (S.page n i.1) S.singular i.2).atCond v.2 →
      ((E.produce S T).cell (S.page n i.1) a.height a.val).atCond v := by
    intro v l h
    exact E.atRaw ⟨n,i.1,rfl,i.2,h,a,rfl,rfl,(l.1 n).1 m,(l.1 n).2 _ m⟩
  rw [asks,imp_at]
  intro r l f
  apply Value.regular
  intro v k
  obtain ⟨u,d,j⟩ := (View.project (E.produce S T).fields).lift p v (k.trans l)
  exact ⟨_,j,up _ d (smallFlag.mp ((Book.side _ _ _ _).down (j.trans k) f))⟩

def Requires (E : Selector κ Q X) (q p : Total S T Q X) :=
  p.2 ≤ q.2 ∧ ∀ n i, i ∈ (q.1 n).supp →
    (E.asks S T n i ((q.1 n).val i)).atCond ⟨p⟩

theorem meetAllowed (h : E.Requires q p) (n : ℕ) (i : Tag (S.prev n))
    (a : i ∈ (p.1 n).supp) (b : i ∈ (q.1 n).supp) (on : i ∈ E.allowed S p.2 n) :
    Compatible ((p.1 n).val i) ((q.1 n).val i) := by
  obtain ⟨v,l,f⟩ := on
  let r : Total S T Q X := (p.1,v)
  have d : r ≤ p := ⟨le_rfl,l⟩
  have t := (imp_at ..).mp (h.2 n i b) ⟨r⟩ ((View.project _).mono d) (smallFlag.mpr f)
  obtain ⟨w,z,u⟩ := t r le_rfl
  obtain ⟨_,c,_,e,m⟩ := E.node u ((E.flag _ _ _).down z.2 f)
  have eq : c = (q.1 n).val i := Node.ext e
  rw [eq] at m
  exact ⟨_,(z.1 n).2 _ a,m⟩

theorem compatibleTrim (h : E.Requires q p) : Compatible p (E.trim q p.2) := by
  have ok (n : ℕ) : Compatible (p.1 n) ((E.trim q p.2).1 n) :=
    Product.compatible (S.wide n).le fun i e => meetAllowed h n i e.1 e.2.1 e.2.2
  choose f a b using ok
  exact ⟨(f,p.2),⟨a,le_rfl⟩,⟨b,le_rfl⟩⟩

theorem enough (h : E.Requires q p) : (⟨p⟩ : E.Visible S T) ≤ ⟨q⟩ := by
  intro x g a
  apply x.regular
  intro r l
  have d : E.Requires q r :=
    ⟨l.2.trans h.1,fun n i m => (E.asks _ _ _ _ _).down ((View.project _).mono l) (h.2 n i m)⟩
  obtain ⟨t,k,e⟩ := compatibleTrim d
  exact ⟨t,k,x.down e (trimmed d.1 g a)⟩

end SingularProduct.Moving.Selector
end
