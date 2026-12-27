import OmegaAD.Compare

noncomputable section
namespace OmegaAD.Tree
open Continuum Value Forcing Logic Pattern StationaryName Cardinal
variable {P : Type} [Preorder P] {p q : P} {e : Table} {T : I → Ground} {f : Paint}
  {n : ℕ} {C : Forcing.Name P}

def single (R : Rel P) : Product P 1 := fun a x b y => R a (x 0) b (y 0)

def Primal (e : Table) (T : I → Ground) (P : Type) [Preorder P] :=
  ∀ (R : Rel P) (p : P), (Rel.normal R).atCond p → (Sus (single R)).atCond p →
    ∃ q ≤ p, ∃ D : Roots T, source e D.support ∧ Nonempty (Copy D R q)

def occurs (e : Table) (T : I → Ground) (C : Forcing.Name P) (q : P) (a : I) (s : S) :=
  ∃ D : Roots T, D.support = s ∧ source e D.support ∧ Nonempty (Copy D (read C a) q)

theorem valid_down (h : (valid tests C).atCond p) (k : q ≤ p) :
    (valid tests C).atCond q := Value.down _ k h

theorem block (h : (valid tests C).atCond p) (pos : 1 ≤ n) (sm : n ≤ 5)
    (v : Vec I n) (Y : Forcing.Name P) :
    (ordinary C Y v (tag C v)).atCond p := by
  have u := (target h).2.2.2 Y
  have k : (stage n C Y).atCond p := by
    match n with
    | 0 => omega
    | 1 => exact u.2.1
    | 2 => exact u.2.2.1
    | 3 => exact u.2.2.2.1
    | 4 => exact u.2.2.2.2.1
    | 5 => exact u.2.2.2.2.2
    | _+6 => omega
  exact (all_at ..).mp k v

theorem left (h : (valid tests C).atCond p) (pos : 1 ≤ n) (sm : n ≤ 5)
    {v : Vec I n} (inc : StrictMono v) (t : (tag C v).atCond p) :
    (Sus (level (read C) v)).atCond p := by
  apply (all_at ..).mpr
  intro Y
  have u := (imp_at ..).mp (block h pos sm v Y) p le_rfl inc
  exact (imp_at ..).mp u.1 p le_rfl t

theorem right (h : (valid tests C).atCond p) (pos : 1 ≤ n) (sm : n ≤ 5)
    {v : Vec I n} (inc : StrictMono v) (q : P) (k : q ≤ p)
    (t : ((tag C v)ᶜ).atCond q) :
    (special (level (read C) v) (color C v)).atCond q := by
  have u := (imp_at ..).mp (block h pos sm v C) q k inc
  apply Value.regular
  intro r l
  obtain ⟨s,m,b⟩ := u.2 r l
  exact ⟨s,m,b.resolve_left (t s (m.trans l))⟩

theorem single_eq (F : Forest P) (i : I) :
    level F (fun _ : Fin 1 => i) = single (F i) := by
  funext a x b y
  apply Value.ext
  intro p
  rw [level,all_at]
  exact ⟨fun u => u 0,fun u j => by obtain rfl := Subsingleton.elim j 0; exact u⟩

theorem occurs_dense (pr : Primal e T P) (h : (valid tests C).atCond p) (a : I) :
    ∃ q ≤ p, ∃ s, occurs e T C q a s := by
  have n := (all_at ..).mp ((target h).2.2.2 C).1 a
  have m : StrictMono (fun _ : Fin 1 => a) :=
    fun i j l => (l.ne (Subsingleton.elim i j)).elim
  have u := left h le_rfl (by decide) m (by change (⊤ : Value P).atCond p; trivial)
  rw [single_eq] at u
  obtain ⟨q,k,D,s,t⟩ := pr _ _ n u
  exact ⟨q,k,D.support,D,rfl,s,t⟩

theorem compare_support (cp : ClosurePoints ℵ₁ P) (r : Protected e T P)
    (paint : Paints e T f) (h : (valid tests C).atCond p)
    (pos : 1 ≤ n) (sm : n ≤ 5) {v : Vec I n} (inc : StrictMono v)
    {s : Fin n → S} (o : ∀ j, occurs e T C p (v j) (s j)) :
    column C p (supp v) ↔ source e (Finset.univ.biUnion s) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt pos⟩
  choose D hs _ w using o
  let E := fun j => (w j).some
  let G := Bundle.diagram D (v := v) (F := read C) cp E
  have u := G.tag_iff cp r paint (tag C v) (color C v) (left h pos sm inc) (right h pos sm inc)
  rw [Bundle.support_eq,Bundle.support,show (fun j => (D j).support) = s from funext hs] at u
  exact (tag_at p pos sm inc).symm.trans u

end OmegaAD.Tree
