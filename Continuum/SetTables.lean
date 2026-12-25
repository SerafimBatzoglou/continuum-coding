import Continuum.SetTrees

/-! # Quantifying over clubs and the entire nested table supply -/

noncomputable section
namespace Continuum.FiniteHeight.Tower.Full
open Value SmallName BooleanTest Iteration.Final Eval StationaryName Set

variable {P : Type} [Preorder P] [Nonempty P] {p : P} {i n : ℕ}

def club (c : Points i → Value P) :=
  (⨅ u, ⨆ v : Ici u, c v.val) ⊓
    ⨅ u, ((⨆ v : Iio u, c v.val) ⊓
      ⨅ v, ⨅ _ : v < u, ⨆ w : Ioo v u, c w.val)ᶜ ⊔ c u

omit [Nonempty P] in
theorem club_iff (c : Points i → Value P) : (club c).atCond p ↔ ClubAt c p := by
  simp only [club,inf_at,all_at,imp_at,and_imp,ClubAt]
  exact and_congr_right fun _ => ⟨fun h q l u => h u q l,fun h u q l => h q l u⟩

def stationary (Y : Points i → Value P) :=
  ((points P i).existsRel fun c => club c ⊓ (⨆ j, Y j ⊓ c j)ᶜ)ᶜ

theorem stationary_iff (Y : Points i → Value P) :
    (stationary Y).atCond p ↔ StationaryAt Y p := by
  rw [stationary,Coordinates.existsRel_eq]
  constructor
  · intro h q l c hc
    apply Value.regular
    intro r k
    obtain ⟨s,d,g⟩ := Value.casesAt (⨆ j, Y j ⊓ c j) r
    rcases g with g|g
    · exact ⟨s,d,g⟩
    · exact (h s (d.trans (k.trans l)) (le_cone.mp (le_iSup_of_le c
        (le_cone.mpr ⟨Value.down _ (d.trans k) ((club_iff c).mpr hc),g⟩)))).elim
  · intro h q l m
    obtain ⟨s,k,c,a,b⟩ := (some_at ..).mp m q le_rfl
    exact b s le_rfl (h s (k.trans l) c ((club_iff c).mp a))

def visit (Z : Cells i P) (a : Table.Address (base i)) (b : Bool) :=
  (points P i).existsRel fun c => club c ⊓
    ⨅ j, (c j)ᶜ ⊔ Z j (Table.column (Table.enumeration a) j) b

theorem visit_eq (Z : Cells i P) (a : Table.Address (base i)) (b : Bool) :
    visit Z a b = hit Z a b := by
  apply Value.ext
  intro p
  rw [visit,Coordinates.existsRel_eq,some_at]
  constructor
  · intro h q l
    obtain ⟨r,k,c,u,v⟩ := h q l
    exact ⟨r,k,c,(club_iff c).mp u,fun s d j => (imp_at ..).mp ((all_at ..).mp v j) s d⟩
  · intro h q l
    obtain ⟨r,k,c,u,v⟩ := h q l
    exact ⟨r,k,c,(club_iff c).mpr u,(all_at ..).mpr fun j => (imp_at ..).mpr fun s d => v s d j⟩

def table (Z : Cells i P) :=
  ⨅ u, ⨅ v, ⨅ b, ⨅ d, (Z u v b ⊓ Z u v d)ᶜ ⊔ Value.const P (b = d)

omit [Nonempty P] in
theorem table_iff (Z : Cells i P) : (table Z).atCond p ↔ Functional Z p := by
  simp only [table,all_at,imp_at,inf_at,and_imp]
  exact ⟨fun h q l a b c d => h a b c d q l,fun h a b c d q l => h q l a b c d⟩

def allCells (P : Type) [Preorder P] [Nonempty P] (i : ℕ) (F : Cells i P → Value P) :=
  (points P i).ternary (points P i) (digit P) F

def link (Y : Cells i P) (Z : Cells (i+1) P) :=
  ⨅ u, ⨅ v, ⨅ s, reads (Z u v s) (visit Y (cell i (u,v,s)))

theorem link_iff (Y : Cells i P) (Z : Cells (i+1) P) :
    (link Y Z).atCond p ↔ step Y Z p := by
  simp only [link,all_at,step,show visit Y = hit Y by funext a b; exact visit_eq Y a b]

def tables (y : Points 1 → Value P) : (n : ℕ) → Cells (n+1) P → Value P
  | 0, Z => table Z ⊓ ⨅ u, ⨅ v, ⨅ s, reads (Z u v s) (lit (y (triple 1 (u,v,s))))
  | n+1, Z => table Z ⊓ allCells P (n+1) fun Y => tables y n Y ⊓ link Y Z

theorem tables_of (y : Points 1 → Value P) (Z : Cells (n+1) P) :
    supply y n Z p → (tables y n Z).atCond p := by
  induction n with
  | zero =>
    simp only [supply,tables,inf_at,table_iff,all_at,reads_iff,imp_self]
  | succ n ih =>
    rw [supply,tables,allCells,Coordinates.ternary_eq]
    rintro ⟨funct,Y,ok,e⟩
    exact ⟨(table_iff _).mpr funct,le_cone.mp (le_iSup_of_le Y
      (le_cone.mpr ⟨ih Y ok,(link_iff ..).mpr e⟩))⟩

theorem supply_dense (y : Points 1 → Value P) (Z : Cells (n+1) P) :
    (tables y n Z).atCond p → ∀ q ≤ p, ∃ r ≤ q, supply y n Z r := by
  induction n generalizing p with
  | zero =>
    intro h q l
    refine ⟨q,le_rfl,?_⟩
    have z := Value.down _ l h
    simpa only [supply,tables,inf_at,table_iff,all_at,reads_iff] using z
  | succ n ih =>
    rw [tables,allCells,Coordinates.ternary_eq,inf_at,some_at]
    rintro ⟨funct,a⟩ q l
    obtain ⟨s,d,Y,f,b⟩ := a q l
    obtain ⟨r,k,g⟩ := ih Y f s le_rfl
    refine ⟨r,k.trans d,?_⟩
    rw [supply]
    exact ⟨(table_iff _).mp (Value.down _ (k.trans (d.trans l)) funct),
      Y,g,(link_iff ..).mp (Value.down _ k b)⟩

end Continuum.FiniteHeight.Tower.Full
end
