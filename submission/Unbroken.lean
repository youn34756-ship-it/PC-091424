import Intact
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}
variable {R : ℝ → ℝ → ℝ} {y u v : ℝ}
variable {M X Y : ℕ → ℝ}

theorem Sheet.unbroken (s : Sheet w R) (m : ℝ) : ¬ Broken w R m := by
  intro e
  let D := {t | Broken w R t}
  have h : D.Nonempty := ⟨m,e⟩
  have b : BddBelow D := ⟨1,fun t ht => ht.1⟩
  obtain ⟨N,_,cn,p⟩ := exists_seq_tendsto_sInf h b
  have q : ¬ Broken w R (sInf D) :=
    s.firstIntact fun t lt g => lt.not_ge (csInf_le b (show t ∈ D from g))
  choose A B g using fun n => s.island (p n)
  obtain ⟨x,_,φ,i,ca⟩ := isCompact_Icc.tendsto_subseq (fun n => Ioo_subset_Icc_self (g n).left.1)
  obtain ⟨y,_,ψ,j,cb⟩ := isCompact_Icc.tendsto_subseq
    (fun n => Ioo_subset_Icc_self (g (φ n)).right.1)
  have cm := (cn.comp i.tendsto_atTop).comp j.tendsto_atTop
  have cx := ca.comp j.tendsto_atTop
  have l : x ≤ y := le_of_tendsto_of_tendsto cx cb
    (Eventually.of_forall fun n => (g (φ (ψ n))).lt.le)
  rcases l.eq_or_lt with a|a
  · subst y
    exact s.noShrink cm cx cb (fun n => g _)
  exact s.noWide cm cx cb (fun n => g _) q a

theorem Sheet.outer (s : Sheet w R) (hm : 1 ≤ m) (hx : x ∈ inside)
    (k : Good w x (R m x)) :
    (∀ z ∈ Ioo 0 x, Good w z (R m z)) ∨ (∀ z ∈ Ioo x 1, Good w z (R m z)) := by
  by_contra! bad
  obtain ⟨⟨a,ha,p⟩,⟨b,hb,q⟩⟩ := bad
  exact s.unbroken m ⟨hm,a,b,x,⟨⟨ha.1,ha.2.trans hx.2⟩,p⟩,⟨⟨hx.1.trans hb.1,hb.2⟩,q⟩,
    ha.2,hb.1,k⟩
#print axioms Sheet.unbroken
#print axioms Sheet.outer
end Gravity
