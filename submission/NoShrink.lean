import Island
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}
variable {R : ℝ → ℝ → ℝ} {y u v : ℝ}
variable {M X Y : ℕ → ℝ}

theorem Sheet.noShrink (s : Sheet w R) (cm : Tendsto M atTop (𝓝 m))
    (cx : Tendsto X atTop (𝓝 x)) (cy : Tendsto Y atTop (𝓝 x))
    (g : ∀ n, Island w R (M n) (X n) (Y n)) : False := by
  have hx := (s.badLimit cm cx (fun n => (g n).level) (fun n => (g n).left)).1
  have a := s.startLimit cm cx hx fun n => (g n).start s
  have b := s.finishLimit cm cy hx fun n => (g n).finish s
  obtain ⟨p,l,r,z,j⟩ := meetGap s.pos s.small hx a b
  obtain ⟨u,v,_,_,d⟩ := doubleData s.pos s.small hx p z j l r
  have c := s.traceCont hx p
  have k (n : ℕ) : ∃ t ∈ Ioo (X n) (Y n),
      0 < leftEnd w (X n) (R (M n) (X n)) → 0 < rightEnd w (Y n) (R (M n) (Y n)) →
      0 ≤ DG3 w t (R (M n) t) := by
    by_cases h : 0 < leftEnd w (X n) (R (M n) (X n)) ∧ 0 < rightEnd w (Y n) (R (M n) (Y n))
    · obtain ⟨t,ht,e⟩ := (g n).rise s h.1 h.2
      exact ⟨t,ht,fun _ _ => e⟩
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (g n).lt
    exact ⟨t,ht,fun i j => (h ⟨i,j⟩).elim⟩
  choose Z hz h using k
  have cz : Tendsto Z atTop (𝓝 x) := tendsto_of_tendsto_of_tendsto_of_le_of_le cx cy
    (fun n => (hz n).1.le) (fun n => (hz n).2.le)
  apply d.not_ge
  apply ge_of_tendsto (c.rate.tendsto.comp (cm.prodMk_nhds cz))
  filter_upwards [(c.left.tendsto.comp (cm.prodMk_nhds cx)).eventually (lt_mem_nhds u),
    (c.right.tendsto.comp (cm.prodMk_nhds cy)).eventually (lt_mem_nhds v)] with n i j
  exact h n i j

def Broken (w : ℝ) (R : ℝ → ℝ → ℝ) (m : ℝ) :=
  1 ≤ m ∧ ∃ a b z : ℝ, BadAt w R m a ∧ BadAt w R m b ∧ a < z ∧ z < b ∧ Good w z (R m z)

theorem Sheet.island (s : Sheet w R) (e : Broken w R m) : ∃ x y, Island w R m x y := by
  obtain ⟨p,a,b,z,ha,hb,u,v,k⟩ := e
  let D := {y : ℝ | BadAt w R m y}
  have c : IsClosed D := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨X,h,t⟩ := mem_closure_iff_seq_limit.mp hx
    exact s.badLimit tendsto_const_nhds t (fun _ => p) h
  obtain ⟨x,hx,q⟩ := (isCompact_Icc.inter_right c).exists_isGreatest
    (show (Icc a z ∩ D).Nonempty from ⟨a,⟨le_rfl,u.le⟩,ha⟩)
  obtain ⟨y,hy,r⟩ := (isCompact_Icc.inter_right c).exists_isLeast
    (show (Icc z b ∩ D).Nonempty from ⟨b,⟨v.le,le_rfl⟩,hb⟩)
  have i : x < z := hx.1.2.lt_of_ne fun f => hx.2.2 (f.symm ▸ k)
  have j : z < y := hy.1.1.lt_of_ne fun f => hy.2.2 (f ▸ k)
  refine ⟨x,y,p,i.trans j,hx.2,hy.2,?_⟩
  intro t ht
  by_contra g
  have d : t ∈ D := ⟨⟨hx.2.1.1.trans ht.1,ht.2.trans hy.2.1.2⟩,g⟩
  rcases le_total t z with l|l
  · exact ht.1.not_ge (q ⟨⟨hx.1.1.trans ht.1.le,l⟩,d⟩)
  exact ht.2.not_ge (r ⟨⟨l,ht.2.le.trans hy.1.2⟩,d⟩)
#print axioms Sheet.noShrink
#print axioms Sheet.island
end Gravity
