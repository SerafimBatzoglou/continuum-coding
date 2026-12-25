import Continuum.TraceRules

/-! # Full product preservation by the two lower forcings before selection -/

noncomputable section
namespace Continuum.Preparation
open Cardinal Set Value BooleanTest Sealing

variable {θ ρ κ μ : Cardinal.{0}} {P R I S : Type} [Preorder P] [Preorder R] [Preorder S]
    {π : Projection R P} {A : Arithmetic θ ρ} {Z : I → Stem ρ → Value P}

theorem TreesAt.lift_traces {V : Type} (t : TreesAt A Z) (cl : ShortClosed ρ P)
    (reg : RegularHeight θ) (closed : ShortClosed θ R) (T : TraceRule θ π V) :
    TreesAt A (pullTrees π Z) := by
  refine ⟨initial_lift π t,?_⟩
  intro x u small X total valid
  let B := Index ρ × R × (u → Stem ρ)
  let W (a : B) (p : P) := p ≤ π.proj a.2.1 ∧ a.2.1 ≤ x ∧
    ∀ i, (X a.1 i (a.2.2 i)).atCond a.2.1
  let s (a : B) := T.supp a.2.1
  have many : Abundant Prod.fst W (π.proj x) := by
    intro p l j
    obtain ⟨r,k,g⟩ := π.lift x p l
    obtain ⟨z,d,h⟩ := Batch.together reg closed small r
      (fun i b => ∃ w, (X j i w).atCond b)
      (fun i b v => (some_at ..).mp (total j i) b (v.trans k))
      (fun _ _ _ v m => m.imp fun _ => Value.down _ v)
    choose f hf using h
    exact ⟨π.proj z,(π.mono d).trans g,(j,z,f),⟨le_rfl,d.trans k,hf⟩,le_rfl⟩
  have sz (a : B) : #(s a) < θ := T.small _
  obtain ⟨p,l,r,c,h⟩ := root_search A cl many sz
  let f (a : B) := T.trace r c a.2.1
  obtain ⟨q,k,e,g⟩ := h.thin A cl f (mk_ord_toType _).le
  obtain ⟨p',_,a,b,ne,⟨ha,ea⟩,⟨hb,eb⟩,_,_,sub,w,wa,wb,m⟩ := g.pair t cl sz
    (fun _ _ _ l h => ⟨⟨l.trans h.1.1,h.1.2⟩,h.2⟩) u small (fun a => a.2.2)
    (fun a _ h _ i => (Z i.val _).down h.1.1 (valid _ i _ a.2.1 h.1.2.1 (h.1.2.2 i)))
  obtain ⟨z,d,v,y⟩ := T.join r c _ _ sub (ea.trans eb.symm) p' ha.1 hb.1
  refine ⟨z,d.trans ha.2.1,a.1,b.1,ne,a.2.2,b.2.2,w,wa,wb,?_⟩
  intro i
  exact ⟨Value.down _ d (ha.2.2 i),Value.down _ v (hb.2.2 i),(Z i.val _).down y (m i)⟩

end Continuum.Preparation
end
