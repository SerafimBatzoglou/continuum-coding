import OmegaAD.Product

noncomputable section
namespace OmegaAD.Logic
open Continuum Value Tree
variable {Γ : Type} {C : Context Γ} {s t : Γ → I} {n : ℕ} {u : Γ → ℕ}

def Term.vup (a : Term arithmetic C s) (n : ℕ) :
    Term arithmetic (C.nums n) (s ∘ Prod.fst) := a.shift (Shift.nums _ n)

structure Tuple (C : Context Γ) (v : Γ → Vec I n) where
  obj : ∀ i, Term arithmetic C (fun a => v a i)

namespace Tuple
variable {v : Γ → Vec I n}
def last (C : Context Γ) (n : ℕ) : Tuple (C.tuple n) Prod.snd :=
  ⟨fun i => (Ref.term (C := C.tuple n) ⟨Sum.inr i,fun _ => rfl⟩)⟩
def up (x : Tuple C v) : Tuple C.addVar (v ∘ Prod.fst) := ⟨fun i => (x.obj i).up⟩
def nup (x : Tuple C v) : Tuple C.addNat (v ∘ Prod.fst) := ⟨fun i => (x.obj i).nup⟩
def vup (x : Tuple C v) (k : ℕ) : Tuple (C.nums k) (v ∘ Prod.fst) :=
  ⟨fun i => (x.obj i).vup k⟩

def code (x : Tuple C v) : Term arithmetic C (fun a => encode (v a)) := by
  induction n with
  | zero => exact Term.zero _ C
  | succ n ih =>
    let y : Tuple C (fun a => Fin.tail (v a)) := ⟨fun i => x.obj i.succ⟩
    exact (x.obj 0).ixT (ih y)

def mono (x : Tuple C v) : Fact arithmetic C (fun a => StrictMono (v a)) := by
  let u := fun a i j => i < j → v a i < v a j
  let m := Fact.fin (C := C) (g := arithmetic) (F := fun a i => ∀ j, u a i j) (fun i =>
    Fact.fin (F := fun a j => u a i j) fun j =>
      Fact.implies (Test.constant _ _ (i < j)) ((x.obj i).lt (x.obj j)))
  exact Fact.change m fun _ => ⟨fun h {_ _} => h _ _,fun h _ _ e => h e⟩

def tagT (x : Tuple C v) :
    Test arithmetic C (fun w a => tag (Forcing.fromRows w.A) (v a)) := by
  match n with
  | 0 | 1 | 2 | 3 => exact Test.trivial _ _
  | 4 => exact (x.obj 0).quadT (x.obj 1) (x.obj 2) (x.obj 3)
  | 5 => exact (Test.trivial arithmetic C).neg.cast fun _ _ => compl_top
  | _+6 => exact Test.trivial _ _
end Tuple

structure Numbers (C : Context Γ) (v : Γ → Vec ℕ n) where
  obj : ∀ i, Num C (fun a => v a i)

namespace Numbers
variable {v : Γ → Vec ℕ n}
def last (C : Context Γ) (n : ℕ) : Numbers (C.nums n) Prod.snd :=
  ⟨fun i => ⟨Ref.term (C := C.nums n) ⟨Sum.inr i,fun _ => rfl⟩⟩⟩
def up (x : Numbers C v) : Numbers C.addVar (v ∘ Prod.fst) := ⟨fun i => (x.obj i).up⟩
def nup (x : Numbers C v) : Numbers C.addNat (v ∘ Prod.fst) := ⟨fun i => (x.obj i).nup⟩
def vup (x : Numbers C v) (k : ℕ) : Numbers (C.nums k) (v ∘ Prod.fst) :=
  ⟨fun i => ⟨(x.obj i).obj.vup k⟩⟩
def code (x : Numbers C v) : Term arithmetic C (fun a => nums (v a)) :=
  Tuple.code (v := fun a => nat ∘ v a) ⟨fun i => (x.obj i).obj⟩
def legal (x : Numbers C v) (a : Term arithmetic C s) :
    Fact arithmetic C (fun z => Labels (s z) (v z)) :=
  Fact.fin (F := fun z i => Label (s z) (v z i)) (fun i => (x.obj i).label a)
def mem (x : Numbers C v) (a : Term arithmetic C s) :
    Test arithmetic C (fun w z => member w.Y (s z) (v z)) :=
  (x.legal a).and ((a.ixT x.code).mem (.u .y))
end Numbers

variable {v : Γ → Vec I n} {r q : Γ → Vec ℕ n}
def Tuple.levelT (i : Tuple C v) (a : Term arithmetic C s) (x : Numbers C r)
    (b : Term arithmetic C t) (y : Numbers C q) :
    Test arithmetic C (fun w z => level (Tree.read (Forcing.fromRows w.A)) (v z)
      (s z) (r z) (t z) (q z)) := by
  unfold level
  apply Test.eachFin
  exact fun j => (i.obj j).edge a (x.obj j) b (y.obj j)

def Tuple.colorT (i : Tuple C v) (a : Term arithmetic C s) (x : Numbers C r) (k : Num C u) :
    Test arithmetic C (fun w z => color (Forcing.fromRows w.A) (v z) (s z) (r z) (u z)) :=
  ((Term.numeral _ C 8).ixT ((Term.numeral _ C n).ixT
    (i.code.ixT ((a.ixT x.code).ixT k.obj)))).cert

end OmegaAD.Logic
