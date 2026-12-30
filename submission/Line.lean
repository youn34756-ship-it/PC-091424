import AtMinimum
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

def fieldAt (w x r : ℝ) := w*pull x r+(1-w)*pull (1-x) r
def along (w t c x : ℝ) := fieldAt w x (t*x+c)
def speed (w t c x : ℝ) := w*drive x (t*x+c) t-(1-w)*drive (1-x) (t*x+c) (-t)

theorem rightPull {c : ℝ} (h : 0 < t*x+c) :
    HasDerivAt (fun z => pull (1-z) (t*z+c)) (-drive (1-x) (t*x+c) (-t)) x := by
  have p := pullD (hasDerivAt_id' (1-x))
    ((((hasDerivAt_id' (1-x)).const_sub 1).const_mul t).add_const c) (by simpa)
  have j := p.comp x ((hasDerivAt_id' x).const_sub 1)
  simpa [Function.comp_def] using j

theorem rightDrive {c : ℝ} (h : 0 < t*x+c) (k : x < 1) :
    HasDerivAt (fun z => drive (1-z) (t*z+c) (-t))
      (-(mass (1-x) (t*x+c) * second ((1-x)/(t*x+c)) (-t))) x := by
  have p := driveD (hasDerivAt_id' (1-x))
    ((((hasDerivAt_id' (1-x)).const_sub 1).const_mul t).add_const c)
    (sub_pos.mpr k) (by simpa)
  have j := p.comp x ((hasDerivAt_id' x).const_sub 1)
  simpa [Function.comp_def] using j

theorem alongD {c : ℝ} (h : 0 < t*x+c) (w : ℝ) :
    HasDerivAt (along w t c) (speed w t c x) x := by
  have j := pullD (hasDerivAt_id' x) (((hasDerivAt_id' x).const_mul t).add_const c) h
  apply ((j.const_mul w).add ((rightPull h).const_mul (1-w))).congr_deriv
  simp [speed,sub_eq_add_neg]

theorem noMinimum {c : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hx : 0 < x) (hx' : x < 1) (h : 0 < t*x+c) (e : x*(1-x)<(t*x+c)^2) :
    ¬ IsLocalMin (along w t c) x := by
  intro m
  have g : ∀ᶠ y in 𝓝 x, HasDerivAt (along w t c) (speed w t c y) y :=
    ((((continuous_const.mul continuous_id).add continuous_const :
      Continuous (fun y : ℝ => t*y+c)).continuousAt.eventually (lt_mem_nhds h))).mono fun _ k => alongD k w
  have j := driveD (hasDerivAt_id' x) (((hasDerivAt_id' x).const_mul t).add_const c) hx h
  rw [mul_one] at j
  have i := (j.const_mul w).sub ((rightDrive h hx').const_mul (1-w))
  have n := secondNecessary (g:=speed w t c) m g (by apply i.congr_deriv; simp :
    HasDerivAt (speed w t c) (w*(mass x (t*x+c)*second (x/(t*x+c)) t)+
      (1-w)*(mass (1-x) (t*x+c)*second ((1-x)/(t*x+c)) (-t))) x)
  exact impossible hx hx' h e hw hw' (m.hasDerivAt_eq_zero (alongD h w)) n
#print axioms noMinimum

end Gravity

