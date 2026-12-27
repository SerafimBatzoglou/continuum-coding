import OmegaAD.PatternInput

/-! Transfer from the external tagged tail pattern. To analyze a
putative uncountable antichain we first raise all its members, then
thin to one common tuple at a fixed intervening level. -/
noncomputable section
namespace OmegaAD.Tail
open Continuum Tree Pattern Cardinal Set
variable {e : Table} {U : Tail.Forest}

theorem protect (h : Free (good e) U) : FS.GroundCC e (trees U) := by
  intro D ok f
  obtain ⟨a,m⟩ := bound D.tree
  let b := inc (max a D.height)
  have hb : D.height < b := (le_max_right ..).trans_lt (inc_higher _)
  have below (j) : D.tree j < b := ((m j).trans_le (le_max_left ..)).trans (inc_higher _)
  have high (i : I) : ∃ w : D.Cond, w ≤ f i ∧ b < w.level := by
    let c := inc (max b (f i).level)
    obtain ⟨z,u,t⟩ := D.above_node (f i).belongs
      (show (f i).level < c from (le_max_right ..).trans_lt (inc_higher _))
    exact ⟨⟨c,z,u⟩,Or.inr t,(le_max_left ..).trans_lt (inc_higher _)⟩
  choose w le hi using high
  choose v leg ed using fun i => D.lower_node (w i).belongs hb (hi i)
  have big : ℵ₀ < #(univ : Set I) := by
    rw [mk_univ,show #I = ℵ₁ from mk_ord_toType _]
    exact aleph0_lt_aleph_one
  obtain ⟨s,_,size,same⟩ := Delta.thin le_rfl univ big v mk_le_aleph0
  obtain ⟨o⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans size).ne'
  let E := Roots.reroot (D := D) ⟨b,v o,leg o⟩
  have inj : Function.Injective (fun j => (D.tree j,v o j)) := E.distinct
  have line (t : s) (j) : (U (D.tree j)).pred b (w t).level ((w t).tuple j) = v o j :=
    (((tail (below j)).mp (ed t j)).2).trans
      (congrFun (same _ t.property _ o.property) j)
  obtain ⟨i,j,n,l,k⟩ := h D.X D.tree ⟨D.nonempty,ok⟩ b (v o) below inj s size
    (fun t => (w t).level) (fun t => (w t).tuple) (fun t => hi t) line
  have e : w j ≤ w i := by
    rcases l.eq_or_lt with l|l
    · left
      have t : (w j).tuple = (w i).tuple := by
        funext x
        have g := k x
        rw [l,(U _).self ((below x).trans (hi j))] at g
        exact g
      generalize w i = y at t l ⊢
      generalize w j = z at t l ⊢
      cases y
      cases z
      congr
      exact l.symm
    · exact Or.inr fun x => (tail ((below x).trans (hi i))).mpr ⟨l,k x⟩
  exact ⟨i,j,fun u => n (Subtype.ext u),w j,e.trans (le i),le j⟩

theorem realize (as22 : AS22) (e : Table) (g : Diamond e.guess) :
    ∃ (T : I → Ground) (f : Paint), FS.GroundCC e T ∧ Paints e T f := by
  obtain ⟨U,u,c⟩ := as22 e.guess g (good e) (good_ok e)
  obtain ⟨f,w⟩ := paint c
  exact ⟨trees U,f,protect u,w⟩

end OmegaAD.Tail
