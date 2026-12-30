import Pull
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

theorem secondNecessary {f g : ℝ → ℝ} {c : ℝ}
    (m : IsLocalMin f x) (h : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y)
    (hg : HasDerivAt g c x) : 0 ≤ c := by
  have z := m.hasDerivAt_eq_zero h.self_of_nhds
  by_contra! bad
  have s := eventually_nhdsWithin_iff.mp (hg.tendsto_slope.eventually (gt_mem_nhds bad))
  have e : ∀ᶠ y in 𝓝 x, f x ≤ f y := m
  obtain ⟨d,hd,o⟩ := Metric.eventually_nhds_iff.mp ((h.and s).and e)
  obtain ⟨b,hb,hb'⟩ := exists_between (show x < x+d by linarith)
  have r (y : ℝ) (p : y ∈ Icc x b) := o (y:=y) (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr p.1)]
    linarith [p.2])
  obtain ⟨y,j,k⟩ := exists_hasDerivAt_eq_slope f g hb
    (fun y p => (r y p).1.1.continuousAt.continuousWithinAt)
    (fun y p => (r y (Ioo_subset_Icc_self p)).1.1)
  have a : _root_.slope g x y < 0 := (r y (Ioo_subset_Icc_self j)).1.2 j.1.ne'
  rw [slope_def_field,z,sub_zero,k] at a
  exact a.not_ge (div_nonneg (div_nonneg (sub_nonneg.mpr (r b ⟨hb.le,le_rfl⟩).2)
    (sub_nonneg.mpr hb.le)) (sub_nonneg.mpr j.1.le))

theorem impossible (hu : 0 < x) (hv : x < 1) (hr : 0 < r)
    (p : x*(1-x) < r^2) (hw : 0 < w) (hw' : w < 1)
    (d : w*drive x r t - (1-w)*drive (1-x) r (-t)=0)
    (dd : 0 ≤ w*(mass x r*second (x/r) t)+(1-w)*(mass (1-x) r*second ((1-x)/r) (-t))) :
    False := by
  have v := sub_pos.mpr hv
  have a : 0 < w*mass x r := by unfold mass; positivity
  have b : 0 < (1-w)*mass (1-x) r := by
    have h := sub_pos.mpr hw'
    unfold mass
    positivity
  rw [driveEq hu hr,driveEq v hr] at d
  have e := fromJets (t:=t) (div_pos hu hr) (div_pos v hr) (by field_simp; linarith)
    a b (by
      apply (mul_eq_zero.mp (show 3*r*(w*mass x r*(slope (x/r)-t)-
        (1-w)*mass (1-x) r*(slope ((1-x)/r)+t))=0 by linarith)).resolve_left
      positivity)
    (c:=(w*(mass x r*second (x/r) t)+(1-w)*(mass (1-x) r*second ((1-x)/r) (-t)))/
      (3*(w*mass x r+(1-w)*mass (1-x) r))) (by
      have j := add_pos a b
      field_simp
      ring)
  exact e.not_ge (div_nonneg dd (by have j := add_pos a b; positivity))
#print axioms impossible

end Gravity

