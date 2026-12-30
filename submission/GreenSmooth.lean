import GreenSplit
open Set MeasureTheory Filter
open scoped Interval Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {Q R : ℝ → ℝ} {w μ x : ℝ}

theorem greenCont (h : IntegrableOn Q unitH) :
    ContinuousOn (potential Q) unitH ∧ ContinuousOn (greenD Q) unitH := by
  have a : ContinuousOn (greenL Q) unitH := unitPrim (greenLI h)
  have b : ContinuousOn (greenR Q) unitH :=
    (continuousOn_const.sub (unitPrim (greenRI h))).congr (fun _ hx => greenRight h hx)
  exact ⟨(((continuousOn_id.sub continuousOn_const).mul a).sub (continuousOn_id.mul b)).congr
    (fun _ hx => greenEq h hx),a.sub b⟩

theorem greenDerivs (h : IntegrableOn Q unitH) (c : ContinuousOn Q (Ioo (0:ℝ) 1))
    (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (potential Q) (greenD Q x) x ∧ HasDerivAt (greenD Q) (Q x) x := by
  have j : HasDerivAt (greenL Q) (Q x*x) x :=
    unitDeriv (greenLI h) (c.mul continuousOn_id) hx
  have k : HasDerivAt (greenR Q) (-(Q x*(1-x))) x := by
    apply ((unitDeriv (greenRI h) (c.mul (continuousOn_const.sub continuousOn_id)) hx).const_sub
      (greenR Q 0)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
    exact greenRight h hz
  constructor
  · have q := (((hasDerivAt_id' x).sub_const 1).fun_mul j).sub ((hasDerivAt_id' x).fun_mul k)
    have u : potential Q =ᶠ[𝓝 x] fun y => (y-1)*greenL Q y-y*greenR Q y := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
      exact greenEq h hz
    apply (q.congr_of_eventuallyEq u).congr_deriv
    unfold greenD
    ring
  · apply (j.sub k).congr_deriv
    ring

theorem sourceCont (cr : ContinuousOn R unitH)
    (src : ∀ x ∈ Ioo (0:ℝ) 1, Q x = R x*(fieldAt w x (R x)-μ)) :
    ContinuousOn Q (Ioo (0:ℝ) 1) := by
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
  exact (k.mul (((continuousOn_const.mul h0).add (continuousOn_const.mul h1)).sub
    continuousOn_const)).congr src

#print axioms sourceCont
#print axioms greenDerivs
end Gravity
