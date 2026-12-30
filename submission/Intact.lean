import NoShrink
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}
variable {R : ℝ → ℝ → ℝ} {y u v : ℝ}
variable {M X Y : ℕ → ℝ}

theorem Sheet.localEvent (s : Sheet w R) (hm : 1 < m) (e : BadAt w R m x)
    (g : ∀ᶠ y in 𝓝 x, ∃ᶠ t in 𝓝[<] m, Good w y (R t y)) :
    Exceptional w x (R m x) := by
  apply flatLocal s.pos s.small (s.slice m) (s.level _ hm.le) e.1 _ e.2
  filter_upwards [g,Ioo_mem_nhds e.1.1 e.1.2] with y h k
  obtain ⟨N,t,p⟩ := exists_seq_forall_of_frequently h
  have c : Continuous (fun u => R u y) := s.cont.comp (continuous_id.prodMk continuous_const)
  exact mildClosed s.pos s.small k tendsto_const_nhds ((c.tendsto m).comp
    (t.mono_right nhdsWithin_le_nhds)) (Eventually.of_forall fun n => (p n).mild)

theorem Sheet.firstIntact (s : Sheet w R)
    (past : ∀ t, t < m → ¬ Broken w R t) : ¬ Broken w R m := by
  rintro ⟨p,a,b,z,ha,hb,u,v,k⟩
  have hm := ha.high s p
  obtain ⟨θ,c,o⟩ := s.onset
  have gt : θ < m := by
    rcases lt_trichotomy θ m with lt|eq|gt
    · exact lt
    · subst θ
      exact False.elim ((u.trans v).ne ((o.only s ha).symm.trans (o.only s hb)))
    exact False.elim (ha.2 (o.first m p gt a ha.1))
  have no (x : ℝ) (b : BadAt w R m x) (e : Exceptional w x (R m x)) : False :=
    gt.ne (s.eventUnique o.high.le p o.interior b.1 o.event e).2
  have i : z ∈ inside := ⟨ha.1.1.trans u,v.trans hb.1.2⟩
  have j : ∀ᶠ t in 𝓝 m, Good w z (R t z) :=
    goodOpen s.pos s.small continuousAt_const
      (show Continuous (fun t => R t z) from s.cont.comp
        (continuous_id.prodMk continuous_const)).continuousAt i k
  have f : ∀ᶠ t in 𝓝[<] m, (∀ x ∈ Ioo 0 z, Good w x (R t x)) ∨
      (∀ x ∈ Ioo z 1, Good w x (R t x)) := by
    filter_upwards [j.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT hm] with t h q
    by_contra! bad
    obtain ⟨⟨x,hx,g⟩,⟨y,hy,r⟩⟩ := bad
    exact past t q.2 ⟨q.1.le,x,y,z,⟨⟨hx.1,hx.2.trans i.2⟩,g⟩,
      ⟨⟨i.1.trans hy.1,hy.2⟩,r⟩,hx.2,hy.1,h⟩
  rcases frequently_or_distrib.mp f.frequently with h|h
  · apply no a ha (s.localEvent hm ha _)
    filter_upwards [Ioo_mem_nhds ha.1.1 u] with y hy
    exact h.mono fun t l => l y hy
  · apply no b hb (s.localEvent hm hb _)
    filter_upwards [Ioo_mem_nhds v hb.1.2] with y hy
    exact h.mono fun t l => l y hy

theorem Sheet.noWide (s : Sheet w R) (cm : Tendsto M atTop (𝓝 m))
    (cx : Tendsto X atTop (𝓝 x)) (cy : Tendsto Y atTop (𝓝 y))
    (g : ∀ n, Island w R (M n) (X n) (Y n)) (ne : ¬ Broken w R m) (lt : x < y) :
    False := by
  have p := ge_of_tendsto cm (Eventually.of_forall fun n => (g n).level)
  have a := s.badLimit cm cx (fun n => (g n).level) (fun n => (g n).left)
  have b := s.badLimit cm cy (fun n => (g n).level) (fun n => (g n).right)
  have i : Ioo x y ⊆ inside := Ioo_subset_Ioo a.1.1.le b.1.2.le
  have h (z : ℝ) (hz : z ∈ Ioo x y) : Mild w z (R m z) := by
    have c : Continuous (fun u => R u z) := s.cont.comp (continuous_id.prodMk continuous_const)
    apply mildClosed s.pos s.small (i hz) tendsto_const_nhds ((c.tendsto m).comp cm)
    filter_upwards [cx.eventually (gt_mem_nhds hz.1),cy.eventually (lt_mem_nhds hz.2)] with n u v
    exact ((g n).all z ⟨u,v⟩).mild
  have t (z : ℝ) (hz : z ∈ Ioo x y) : Exceptional w z (R m z) := by
    apply flatLocal s.pos s.small (s.slice m) (s.level m p) (i hz) _
      (fun k => ne ⟨p,x,y,z,a,b,hz.1,hz.2,k⟩)
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
    exact h u hu
  obtain ⟨u,hu,j⟩ := exists_between lt
  obtain ⟨v,k,hv⟩ := exists_between j
  have hu' : u ∈ Ioo x y := ⟨hu,j⟩
  have hv' : v ∈ Ioo x y := ⟨hu.trans k,hv⟩
  exact k.ne (uniqueEvent s.pos s.small (i hu') (i hv') (t _ hu') (t _ hv')).1
#print axioms Sheet.firstIntact
#print axioms Sheet.noWide
end Gravity
