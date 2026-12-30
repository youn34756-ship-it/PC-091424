import RadiusCone
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {R S : ℝ → ℝ} {w x r : ℝ}

def radialLoad (w : ℝ) (R : ℝ → ℝ) (x : ℝ) := R x^2 * fieldAt w x (R x)
def radialTotal (w : ℝ) (R : ℝ → ℝ) := ∫ x, radialLoad w R x ∂dx
def multiplier (w : ℝ) (R : ℝ → ℝ) := radialTotal w R / size R

theorem fieldPositive (hw : 0 < w) (hw' : w < 1) (hx : x ∈ Ioo (0:ℝ) 1) (r : ℝ) :
    0 < fieldAt w x r := by
  have := hx.1
  have := sub_pos.mpr hx.2
  have := sub_pos.mpr hw'
  unfold fieldAt pull
  positivity

theorem fieldAlong (cr : ContinuousOn R unitH) (w : ℝ) :
    ContinuousOn (fun x => fieldAt w x (R x)) (Ioo (0:ℝ) 1) := by
  have k := cr.mono Ioo_subset_Icc_self
  have h0 : ContinuousOn (fun x => pull x (R x)) (Ioo (0:ℝ) 1) := by
    apply continuousOn_id.div (((continuousOn_id.pow 2).add (k.pow 2)).sqrt.pow 3)
    intro z hz
    have := hz.1
    dsimp
    positivity
  have h1 : ContinuousOn (fun x => pull (1-x) (R x)) (Ioo (0:ℝ) 1) := by
    apply (continuousOn_const.sub continuousOn_id).div
      ((((continuousOn_const.sub continuousOn_id).pow 2).add (k.pow 2)).sqrt.pow 3)
    intro z hz
    have := sub_pos.mpr hz.2
    dsimp
    positivity
  exact (continuousOn_const.mul h0).add (continuousOn_const.mul h1)

theorem poleBound (hx : 0 < x) (r : ℝ) : r^2*pull x r ≤ 1 := by
  have h : 0 < x^2+r^2 := by positivity
  have j : x ≤ √(x^2+r^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold pull
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,pow_succ _ 2,Real.sq_sqrt h.le]
  exact mul_le_mul (by nlinarith) j hx.le h.le

theorem loadBound (hw : 0 < w) (hw' : w < 1) (hx : x ∈ Ioo (0:ℝ) 1) (R : ℝ → ℝ) :
    ‖radialLoad w R x‖ ≤ 1 := by
  have s := fieldPositive hw hw' hx (R x)
  unfold radialLoad
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) s.le)]
  unfold fieldAt
  linarith [mul_le_mul_of_nonneg_left (poleBound hx.1 (R x)) hw.le,
    mul_le_mul_of_nonneg_left (poleBound (sub_pos.mpr hx.2) (R x)) (sub_nonneg.mpr hw'.le)]

theorem loadMeas (h : ContinuousOn R unitH) (w : ℝ) : AEStronglyMeasurable (radialLoad w R) dx :=
  (((h.mono Ioo_subset_Icc_self).pow 2).mul (fieldAlong h w)).aestronglyMeasurable measurableSet_Ioo

theorem oneDx : Integrable (fun _ => (1:ℝ)) dx := by
  rw [dxUnit]
  exact (continuousOn_const : ContinuousOn (fun _ => (1:ℝ)) unitH).integrableOn_Icc

theorem loadInt (hw : 0 < w) (hw' : w < 1) (h : ContinuousOn R unitH) :
    Integrable (radialLoad w R) dx :=
  oneDx.mono' (loadMeas h w) (openAE.mono fun _ hx => loadBound hw hw' hx R)

theorem totalPos (hw : 0 < w) (hw' : w < 1) (h : Admissible R) (v : 0 < size R) :
    0 < radialTotal w R := by
  have hp (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : 0 < radialLoad w R z :=
    mul_pos (sq_pos_of_pos (positiveRadius h v z hz)) (fieldPositive hw hw' hz _)
  apply (integral_pos_iff_support_of_nonneg_ae (openAE.mono fun z hz => (hp z hz).le)
    (loadInt hw hw' h.cont)).mpr
  have sub : Ioo (0:ℝ) 1 ⊆ Function.support (radialLoad w R) := fun z hz => (hp z hz).ne'
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [dx,Measure.restrict_apply_self,Real.volume_Ioo]
  simp
#print axioms totalPos
end Gravity
