import SingleBelt
open Set
noncomputable section
namespace Gravity
set_option maxHeartbeats 1600000
variable {R F P D Q : ℝ → ℝ} {l r i j : ℝ}

structure Gap (P D R : ℝ → ℝ) (l r : ℝ) : Prop where
  l0 : 0 ≤ l
  r1 : r ≤ 1
  lt : l < r
  pl : P l = 0
  pr : P r = 0
  dl : D l = 0
  dr : D r = 0
  pos : ∃ x ∈ Ioo l r, 0 < P x
  line : ∃ t a : ℝ, ∀ z ∈ Ioo l r, R z = t*z+a

structure Potential (F R P D Q : ℝ → ℝ) : Prop where
  cp : ContinuousOn P (Icc (0:ℝ) 1)
  cd : ContinuousOn D (Icc (0:ℝ) 1)
  dp : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt P (D z) z
  dd : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt D (Q z) z
  positive : ∀ z ∈ Ioo (0:ℝ) 1, 0 < Q z → R z < F z
  negative : ∀ z ∈ Ioo (0:ℝ) 1, Q z < 0 → F z < R z

theorem gapDip (h : Potential F R P D Q) (g : Gap P D R l r) :
    ∃ u v x : ℝ, l < u ∧ x < r ∧ Dip F R u v x := by
  obtain ⟨c,hc,pc⟩ := g.pos
  have hc0 := g.l0.trans_lt hc.1
  have hc1 := hc.2.trans_le g.r1
  obtain ⟨a,ha,da⟩ := exists_hasDerivAt_eq_slope P D hc.1
    (h.cp.mono (Icc_subset_Icc g.l0 hc1.le))
    (fun x hx => h.dp x (Ioo_subset_Ioo g.l0 hc1.le hx))
  obtain ⟨b,hb,db⟩ := exists_hasDerivAt_eq_slope P D hc.2
    (h.cp.mono (Icc_subset_Icc hc0.le g.r1))
    (fun x hx => h.dp x (Ioo_subset_Ioo hc0.le g.r1 hx))
  rw [g.pl,sub_zero] at da
  rw [g.pr,zero_sub] at db
  have pa : 0 < D a := da.symm ▸ div_pos pc (sub_pos.mpr hc.1)
  have nb : D b < 0 := db.symm ▸ div_neg_of_neg_of_pos (neg_lt_zero.mpr pc) (sub_pos.mpr hc.2)
  have ab := ha.2.trans hb.1
  have a0 := g.l0.trans_lt ha.1
  have b1 := hb.2.trans_le g.r1
  have a1 := ab.trans b1
  have b0 := a0.trans ab
  obtain ⟨u,hu,du⟩ := exists_hasDerivAt_eq_slope D Q ha.1
    (h.cd.mono (Icc_subset_Icc g.l0 a1.le))
    (fun x hx => h.dd x (Ioo_subset_Ioo g.l0 a1.le hx))
  obtain ⟨v,hv,dv⟩ := exists_hasDerivAt_eq_slope D Q ab
    (h.cd.mono (Icc_subset_Icc a0.le b1.le))
    (fun x hx => h.dd x (Ioo_subset_Ioo a0.le b1.le hx))
  obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope D Q hb.2
    (h.cd.mono (Icc_subset_Icc b0.le g.r1))
    (fun x hx => h.dd x (Ioo_subset_Ioo b0.le g.r1 hx))
  have u0 := g.l0.trans_lt hu.1
  have x1 := hx.2.trans_le g.r1
  refine ⟨u,v,x,hu.1,hx.2,u0,hu.2.trans hv.1,hv.2.trans hx.1,x1,?_,?_,?_,?_⟩
  · apply h.positive u ⟨u0,hu.2.trans a1⟩
    rw [du,g.dl,sub_zero]
    exact div_pos pa (sub_pos.mpr ha.1)
  · apply h.negative v ⟨a0.trans hv.1,hv.2.trans b1⟩
    rw [dv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (nb.trans pa)) (sub_pos.mpr ab)
  · apply h.positive x ⟨b0.trans hx.1,x1⟩
    rw [dx,g.dr,zero_sub]
    exact div_pos (neg_pos.mpr nb) (sub_pos.mpr hb.2)
  · obtain ⟨t,s,f⟩ := g.line
    exact ⟨t,s,fun z hz => f z ⟨hu.1.trans_le hz.1,hz.2.trans_lt hx.2⟩⟩

theorem atMostOneGap (caps : OuterCaps F) (cf : ContinuousOn F (Icc (0:ℝ) 1))
    (cr : ContinuousOn R (Icc (0:ℝ) 1)) (h : ConcaveOn ℝ (Icc (0:ℝ) 1) R)
    (nn : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ R z) (pot : Potential F R P D Q)
    (g : Gap P D R l r) (k : Gap P D R i j) : ¬ r ≤ i := by
  intro sep
  obtain ⟨_,_,_,_,xr,a⟩ := gapDip pot g
  obtain ⟨_,_,_,iu,_,b⟩ := gapDip pot k
  exact singleBelt caps cf cr h nn a b ((xr.trans_le sep).trans iu).le
#print axioms atMostOneGap
end Gravity
