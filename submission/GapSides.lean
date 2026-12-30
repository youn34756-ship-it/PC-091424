import CapCont
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}

theorem Good.mild (e : Good w x r) : Mild w x r := ⟨e.1,e.2.1.le,e.2.2.1.le,e.2.2.2.le⟩


theorem minDGT (d : HasDerivAt F a x) (e : F x = 0)
    (h : ∀ᶠ z in 𝓝[>] x, 0 ≤ F z) :
    0 ≤ a := by
  apply ge_of_tendsto (d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))
  filter_upwards [h,self_mem_nhdsWithin] with z p q
  rw [slope_def_field,e,sub_zero]
  exact div_nonneg p (sub_nonneg.mpr (le_of_lt q))

theorem maxDGT (d : HasDerivAt F a x) (e : F x = 0)
    (h : ∀ᶠ z in 𝓝[>] x, F z ≤ 0) :
    a ≤ 0 := by
  apply le_of_tendsto (d.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))
  filter_upwards [h,self_mem_nhdsWithin] with z p q
  rw [slope_def_field,e,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg p (sub_nonneg.mpr (le_of_lt q))

theorem minDLT (d : HasDerivAt F a x) (e : F x = 0)
    (h : ∀ᶠ z in 𝓝[<] x, 0 ≤ F z) :
    a ≤ 0 := by
  apply le_of_tendsto (d.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x))
  filter_upwards [h,self_mem_nhdsWithin] with z p q
  rw [slope_def_field,e,sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos p (sub_nonpos.mpr (le_of_lt q))

theorem maxDLT (d : HasDerivAt F a x) (e : F x = 0)
    (h : ∀ᶠ z in 𝓝[<] x, F z ≤ 0) :
    0 ≤ a := by
  apply ge_of_tendsto (d.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x))
  filter_upwards [h,self_mem_nhdsWithin] with z p q
  rw [slope_def_field,e,sub_zero]
  exact div_nonneg_of_nonpos (by exact p) (sub_nonpos.mpr (le_of_lt q))

theorem startData (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (hx : x ∈ inside)
    (h : ∀ᶠ z in 𝓝[>] x, Good w z (F z)) (e : ¬ Good w x (F x)) :
    StartGap w x (F x) := by
  have j := mildClosed hw hw' hx (show Tendsto (fun x : ℝ => x) (𝓝[Ioi x] x) (𝓝 x) from nhdsWithin_le_nhds) (cf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (h.mono fun z p => p.mild)
  refine ⟨j,?_⟩
  obtain ⟨p,u,v,c⟩ := j
  rcases c.eq_or_lt with z|k
  · right
    refine ⟨z,?_⟩
    have a := maxDGT (G2D hw hw' cf lev hx p) z (h.mono fun _ g => g.2.2.2.le)
    rwa [zeroDG2 hx p z,div_le_iff₀ p,zero_mul] at a
  left
  rcases u.eq_or_lt with d|d
  · exact d.symm
  rcases v.eq_or_lt with b|b
  · have a := minDGT (rightEndD hw hw' cf lev hx p) b.symm
      (h.mono fun _ g => g.2.2.1.le)
    exact False.elim ((mul_neg_of_pos_of_neg (sub_pos.mpr hx.2) (curveNeg hw hw' hx p k)).not_ge a)
  exact False.elim (e ⟨p,d,b,k⟩)

theorem endData (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (hx : x ∈ inside)
    (h : ∀ᶠ z in 𝓝[<] x, Good w z (F z)) (e : ¬ Good w x (F x)) :
    EndGap w x (F x) := by
  have j := mildClosed hw hw' hx (show Tendsto (fun x : ℝ => x) (𝓝[Iio x] x) (𝓝 x) from nhdsWithin_le_nhds) (cf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (h.mono fun z p => p.mild)
  refine ⟨j,?_⟩
  obtain ⟨p,u,v,c⟩ := j
  rcases c.eq_or_lt with z|k
  · right
    refine ⟨z,?_⟩
    have a := maxDLT (G2D hw hw' cf lev hx p) z (h.mono fun _ g => g.2.2.2.le)
    rwa [zeroDG2 hx p z,le_div_iff₀ p,zero_mul] at a
  left
  rcases v.eq_or_lt with d|d
  · exact d.symm
  rcases u.eq_or_lt with b|b
  · have a := minDLT (leftEndD hw hw' cf lev hx p) b.symm
      (h.mono fun _ g => g.2.1.le)
    exact False.elim ((mul_pos_of_neg_of_neg (neg_neg_of_pos hx.1) (curveNeg hw hw' hx p k)).not_ge a)
  exact False.elim (e ⟨p,b,d,k⟩)
#print axioms startData
#print axioms endData
end Gravity
