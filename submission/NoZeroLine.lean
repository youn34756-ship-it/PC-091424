import TiltReduction
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}

variable {F : ℝ → ℝ}

theorem lineFlat (h : TwoCaps w m F a b) (g : goodTilt p)
    (i : Ioo c d ⊆ inside) (j : ∀ z ∈ Ioo c d, F z = tilted p z)
    (hx : x ∈ Ioo c d) : Exceptional w x (F x) := by
  have u (y : ℝ) (hy : y ∈ Ioo c d) : 0 < F y := by
    rw [j y hy]
    exact tiltHeight g (Ioo_subset_Icc_self (i hy))
  have v (y : ℝ) (hy : y ∈ Ioo c d) : tangent w y (F y) = p.2*p.1 := by
    apply (levelD h.hw h.hw' h.cont h.level (i hy) (u y hy)).unique
    have e : HasDerivAt (tilted p) (p.2*p.1) y := by
      apply (((hasDerivAt_id' y).const_mul (p.2*p.1)).add_const p.2).congr_deriv
      ring
    apply e.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact j z hz
  have f (y : ℝ) (hy : y ∈ Ioo c d) : G2 w y (F y) = 0 := by
    have a : curvatureAt w y (F y) = 0 := by
      apply (tangentD h.hw h.hw' h.cont h.level (i hy) (u y hy)).unique
      apply (hasDerivAt_const y (p.2*p.1)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact v z hz
    rw [normCurve (i hy) (u y hy)] at a
    exact (div_eq_zero_iff.mp ((div_eq_zero_iff.mp a).resolve_right
      (forcePositive h.hw h.hw' (i hy) (u y hy)).ne')).resolve_right (u y hy).ne'
  have z : DG2 w x (F x) = 0 := by
    apply (G2D h.hw h.hw' h.cont h.level (i hx) (u x hx)).unique
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact f y hy
  rw [zeroDG2 (i hx) (u x hx) (f x hx)] at z
  refine ⟨u x hx,?_,?_,f x hx,(div_eq_zero_iff.mp z).resolve_right (u x hx).ne'⟩
  · rw [leftEnd,v x hx,j x hx,tilted]
    linarith [g.2]
  rw [rightEnd,v x hx,j x hx,tilted]
  nlinarith [mul_lt_mul_of_pos_left g.1 g.2]

theorem noZeroLine (h : TwoCaps w m F a b) (g : goodTilt p)
    (i : Ioo c d ⊆ inside) (k : c < d) :
    ∃ x ∈ Ioo c d, rawQ w m p x ≠ 0 := by
  by_contra! bad
  have j (z : ℝ) (hz : z ∈ Ioo c d) : F z = tilted p z := by
    have a := Ioo_subset_Icc_self (i hz)
    have d := tiltHeight g a
    have e := bad z hz
    rw [rawEq] at e
    have y := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left d.ne')
    have v := (h.level _ a).2.2 _ d
    exact le_antisymm (le_of_not_gt fun q => (v.1.mp q).ne' y)
      (le_of_not_gt fun q => (v.2.mp q).ne y)
  obtain ⟨x,u,v⟩ := exists_between k
  obtain ⟨y,t,r⟩ := exists_between v
  have hx : x ∈ Ioo c d := ⟨u,v⟩
  have hy : y ∈ Ioo c d := ⟨u.trans t,r⟩
  exact t.ne (uniqueEvent h.hw h.hw' (i hx) (i hy)
    (lineFlat h g i j hx) (lineFlat h g i j hy)).1
#print axioms noZeroLine
end Gravity
