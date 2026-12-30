import FarSigns
import ImplicitSlope
import DoubleInflection
import BorderSigns
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F : ℝ → ℝ}

def weightAt (w x r : ℝ) := w/(√(x^2+r^2))^3
def ordinate (w x r : ℝ) := w*acc x r (tangent w x r)+(1-w)*acc (1-x) r (-(tangent w x r))
def curvatureAt (w x r : ℝ) := ordinate w x r / forceScale w x r

theorem accelLevel {t : ℝ} (cf : HasDerivAt F t x) (hx : x ∈ inside)
    (hr : 0 < F x) (w : ℝ) :
    HasDerivAt (fun z => forceAlong w z (F z) t)
      (w*acc x (F x) t+(1-w)*acc (1-x) (F x) (-t)) x := by
  have g : HasDerivAt (fun z => F (1-z)) (-t) (1-x) := by
    have a := ((hasDerivAt_id' (1-x)).const_sub 1)
    have b : HasDerivAt F t (1-(1-x)) := by rwa [sub_sub_cancel]
    apply (b.comp (1-x) a).congr_deriv
    ring
  have j := driveD (hasDerivAt_id' (1-x)) g (sub_pos.mpr hx.2) (by rwa [sub_sub_cancel])
  simp only [sub_sub_cancel] at j
  have k := j.comp x ((hasDerivAt_id' x).const_sub 1)
  have l := driveD (hasDerivAt_id' x) cf hx.1 hr
  simp only [Function.comp_def,sub_sub_cancel] at k
  apply ((l.const_mul w).sub (k.const_mul (1-w))).congr_deriv
  unfold acc
  ring

theorem scaleCont {α : Type} [TopologicalSpace α] {z : α} {A B : α → ℝ}
    (ca : ContinuousAt A z) (cb : ContinuousAt B z) (hb : 0 < B z) (w : ℝ) :
    ContinuousAt (fun x => forceScale w (A x) (B x)) z := by
  unfold forceScale mass
  fun_prop (disch := positivity)

theorem tangentCont {α : Type} [TopologicalSpace α] {z : α} {A B : α → ℝ}
    (ca : ContinuousAt A z) (cb : ContinuousAt B z) (ha : A z ∈ inside) (hb : 0 < B z)
    (hw : 0 < w) (hw' : w < 1) :
    ContinuousAt (fun x => tangent w (A x) (B x)) z := by
  apply ContinuousAt.div _ (scaleCont ca cb hb w) (forcePositive hw hw' ha hb).ne'
  unfold forceAlong drive
  fun_prop (disch := positivity)

theorem tangentD (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (hx : x ∈ inside) (h : 0 < F x) :
    HasDerivAt (fun z => tangent w z (F z)) (curvatureAt w x (F x)) x := by
  have j := levelD hw hw' cf lev hx h
  have k := scaleCont continuousAt_id cf.continuousAt h w
  apply ratioDerivative (accelLevel j hx h w) k (forcePositive hw hw' hx h).ne'
  filter_upwards [Ioo_mem_nhds hx.1 hx.2,cf.continuousAt.eventually (lt_mem_nhds h)] with z hz p
  dsimp only [id_eq]
  rw [tangentZero hw hw' hx h,forceAffine]
  have g := tangentZero hw hw' hz p
  rw [forceAffine] at g
  linarith

theorem weightPos (hw : 0 < w) (hr : 0 < r) (x : ℝ) : 0 < weightAt w x r := by
  unfold weightAt
  positivity

theorem driveNorm (hr : 0 < r) (w x t : ℝ) :
    w*drive x r t = weightAt w x r * jet1 (x/r) t/(1+(x/r)^2) := by
  have p : 0 < x^2+r^2 := by positivity
  have g : 0 < 1+(x/r)^2 := by positivity
  unfold drive weightAt jet1
  field_simp
  rw [Real.sq_sqrt p.le]
  ring

theorem accNorm (hr : 0 < r) (hx : 0 < x) (w t : ℝ) :
    w*acc x r t = weightAt w x r * jet2 (x/r) t/(1+(x/r)^2)^2/r := by
  have p : 0 < x^2+r^2 := by positivity
  have g : 0 < 1+(x/r)^2 := by positivity
  unfold acc mass second weightAt jet2
  field_simp
  rw [Real.sq_sqrt p.le]
  ring
#print axioms tangentD
#print axioms accNorm
end Gravity
