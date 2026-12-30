import Cost
import Exist
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

open MeasureTheory
variable {R S : ℝ → ℝ}
abbrev dx := volume.restrict (Ioo (0:ℝ) 1)
def loss (w : ℝ) (R : ℝ → ℝ) (x : ℝ) := both w x (R x)
def attraction (w : ℝ) (R : ℝ → ℝ) := 1 - ∫ x, loss w R x ∂dx
def penalty (w m : ℝ) (R : ℝ → ℝ) (x : ℝ) := 2*loss w R x + m*(R x)^2

theorem oneInt (F : ℝ → ℝ) (hf : Continuous F) (pf : ∀ x ∈ Ioo (0:ℝ) 1, 0 < F x)
    (cr : ContinuousOn R (Icc 0 1)) :
    Integrable (fun x => cost (F x) (R x)) dx := by
  have c : ContinuousOn (fun x => cost (F x) (R x)) (Ioo (0:ℝ) 1) := by
    unfold cost
    exact hf.continuousOn.div (((hf.pow 2).continuousOn.add
      ((cr.mono Ioo_subset_Icc_self).pow 2)).sqrt) (by
        intro y e
        have k := pf y e
        dsimp
        positivity)
  have d : IntegrableOn (fun _ => (1:ℝ)) (Ioo (0:ℝ) 1) volume := 
    (show ContinuousOn (fun _ : ℝ => (1:ℝ)) (Icc 0 1) from continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine Integrable.mono' d (c.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with y e
  have k := pf y e
  dsimp [cost]
  rw [abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).mpr (Real.le_sqrt_of_sq_le (by nlinarith))

theorem lossInt (w : ℝ) (cr : ContinuousOn R (Icc 0 1)) :
    Integrable (loss w R) dx :=
  ((oneInt id continuous_id (fun _ e => e.1) cr).const_mul w).add
    ((oneInt (fun x => 1-x) (continuous_const.sub continuous_id)
      (fun _ e => sub_pos.mpr e.2) cr).const_mul (1-w))

theorem squareInt (cr : ContinuousOn R (Icc 0 1)) :
    Integrable (fun x => R x^2) dx :=
  (show IntegrableOn (fun x => R x^2) (Icc 0 1) volume from
    (cr.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem penInt (w m : ℝ) (cr : ContinuousOn R (Icc 0 1)) :
    Integrable (penalty w m R) dx :=
  ((lossInt w cr).const_mul 2).add ((squareInt cr).const_mul m)

theorem penVal (w m : ℝ) (cr : ContinuousOn R (Icc 0 1)) :
    (∫ x, penalty w m R x ∂dx) = 2*(1-attraction w R)+m*size R := by
  unfold penalty attraction size
  rw [integral_add ((lossInt w cr).const_mul 2) ((squareInt cr).const_mul m),
    integral_const_mul,integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,sub_sub_cancel]
#print axioms penVal

end Gravity

