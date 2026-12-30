import FarBound
open Set Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a t w μ x n : ℝ}

def residual (w μ t a z : ℝ) := (t*z+a)*(along w t a z - μ)
def beltLoss (w μ t a z : ℝ) := μ-along w t a z +
  3*(t*z+a)^2*(w*mass z (t*z+a)+(1-w)*mass (1-z) (t*z+a))
def residualD (w μ t a z : ℝ) :=
  t*(along w t a z - μ)+(t*z+a)*speed w t a z

theorem residual_D (r : 0 < t*x+a) :
    HasDerivAt (residual w μ t a) (residualD w μ t a x) x := by
  have g := (((hasDerivAt_id' x).const_mul t).add_const a).fun_mul ((alongD r w).sub_const μ)
  apply g.congr_deriv
  unfold residualD
  ring

theorem lossStrict (hx : 0 < x) (hx' : x < 1) (r : 0 < t*x+a)
    (hw : 0 < w) (hw' : w < 1) :
    0 < beltLoss w μ t a x+residual w μ t a x/(t*x+a) := by
  have h := sub_pos.mpr hx'
  have g := sub_pos.mpr hw'
  unfold beltLoss residual mass
  rw [mul_div_cancel_left₀ _ r.ne']
  have e : 0 < 3*(t*x+a)^2*(w*mass x (t*x+a)+(1-w)*mass (1-x) (t*x+a)) := by
    unfold mass
    positivity
  unfold mass at e
  linarith

theorem weightedEuler (hx : 0 < x) (hx' : x < 1) (r : 0 < t*x+a) (w μ : ℝ) :
    a*beltLoss w μ t a x - (residual w μ t a x + x*residualD w μ t a x) =
      (t*x+a)*(2*μ-(1-w)*(-drive (1-x) (t*x+a) 0)) := by
  have j := nearEuler hx r
  have k := farEuler hx' r
  unfold farJ at k
  unfold beltLoss residual residualD along fieldAt speed
  linear_combination -(t*x+a)*w*j - (t*x+a)*(1-w)*k

theorem outerStrict (ha : 0 < a) (hb : 0 < a+t) (hx : 0 < x) (hxn : x ≤ n) (hn' : n < 1)
    (hw : 0 < w) (hw' : w < 1) (m : IsLocalMin (along w t a) n) (hμ : along w t a n < μ) :
    0 < a*beltLoss w μ t a x - (residual w μ t a x + x*residualD w μ t a x) := by
  have g := hxn.trans_lt hn'
  have r := radiusPos ha hb hx g
  rw [weightedEuler hx g r]
  exact mul_pos r (by linarith [farBound ha hb hx hxn hn' hw hw' m])

#print axioms outerStrict
end Gravity
