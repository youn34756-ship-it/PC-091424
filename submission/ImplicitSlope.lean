import BranchResult
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F : ℝ → ℝ}

theorem ratioDerivative {f g k : ℝ → ℝ} {u : ℝ} (d : HasDerivAt f u x)
    (c : ContinuousAt k x) (h : k x ≠ 0)
    (e : ∀ᶠ z in 𝓝 x, f z - f x = (g z-g x)*k z) :
    HasDerivAt g (u / k x) x := by
  rw [hasDerivAt_iff_tendsto_slope] at d ⊢
  apply (d.div (c.tendsto.mono_left nhdsWithin_le_nhds) h).congr'
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,
    (c.eventually_ne h).filter_mono nhdsWithin_le_nhds] with z ez hz
  rw [Pi.div_apply,slope_def_field,slope_def_field,ez]
  field_simp

def crossRate (z a b : ℝ) :=
  let p := √(z^2+a^2)
  let q := √(z^2+b^2)
  z*(a+b)*(p^2+p*q+q^2)/((p+q)*p^3*q^3)

theorem crossDiff (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    pull x a-pull x b = (b-a)*crossRate x a b := by
  have p : 0 < x^2+a^2 := by positivity
  have q : 0 < x^2+b^2 := by positivity
  have j : (b-a)*(a+b) = (√(x^2+b^2)-√(x^2+a^2))*(√(x^2+b^2)+√(x^2+a^2)) := by
    nlinarith [Real.sq_sqrt p.le,Real.sq_sqrt q.le]
  unfold pull crossRate
  dsimp only
  field_simp
  linear_combination -x*((√(x^2+a^2))^2+√(x^2+a^2)*√(x^2+b^2)+(√(x^2+b^2))^2)*j

theorem crossDiag (x : ℝ) (hr : 0 < r) : crossRate x r r = 3*r*mass x r := by
  unfold crossRate mass
  dsimp only
  field_simp
  ring

theorem crossCont {A : ℝ → ℝ} (c : ContinuousAt F x) (d : ContinuousAt A x)
    (h : 0 < F x) (hr : 0 < r) :
    ContinuousAt (fun z => crossRate (A z) r (F z)) x := by
  unfold crossRate
  dsimp only
  fun_prop (disch := positivity)

def forceScale (w x r : ℝ) := 3*r*(w*mass x r+(1-w)*mass (1-x) r)
def forceAlong (w x r t : ℝ) := w*drive x r t - (1-w)*drive (1-x) r (-t)
def tangent (w x r : ℝ) := forceAlong w x r 0 / forceScale w x r

theorem forcePositive (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (hr : 0 < r) :
    0 < forceScale w x r := by
  have := hx.1
  have := sub_pos.mpr hx.2
  have := sub_pos.mpr hw'
  unfold forceScale mass
  positivity

theorem forceAffine (w x r t : ℝ) :
    forceAlong w x r t = forceAlong w x r 0 - t*forceScale w x r := by
  unfold forceAlong forceScale drive mass
  ring

theorem tangentZero (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (hr : 0 < r) :
    forceAlong w x r (tangent w x r) = 0 := by
  rw [forceAffine,tangent,div_mul_cancel₀ _ (forcePositive hw hw' hx hr).ne',sub_self]

theorem levelD (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (hx : x ∈ inside) (h : 0 < F x) :
    HasDerivAt F (tangent w x (F x)) x := by
  let k (z : ℝ) := w*crossRate z (F x) (F z)+(1-w)*crossRate (1-z) (F x) (F z)
  have ck : ContinuousAt k x := (continuousAt_const.mul (crossCont cf.continuousAt
      continuousAt_id h h)).add (continuousAt_const.mul (crossCont cf.continuousAt
        (continuousAt_const.sub continuousAt_id) h h))
  have j : k x = forceScale w x (F x) := by
    unfold k forceScale
    rw [crossDiag _ h,crossDiag _ h]
    ring
  have d : HasDerivAt (fun z => fieldAt w z (F x)) (forceAlong w x (F x) 0) x := by
    have a := alongD (show 0 < 0*x+F x by simpa) w
    unfold along at a
    simpa [speed,forceAlong] using a
  unfold tangent
  rw [←j]
  apply ratioDerivative d ck (by rw [j]; exact (forcePositive hw hw' hx h).ne')
  filter_upwards [Ioo_mem_nhds hx.1 hx.2,cf.continuousAt.eventually (lt_mem_nhds h)] with z hz p
  rw [(lev x (Ioo_subset_Icc_self hx)).2.1 h,← (lev z (Ioo_subset_Icc_self hz)).2.1 p]
  unfold k fieldAt
  linear_combination w * crossDiff h p z + (1-w) * crossDiff h p (1-z)
#print axioms levelD
end Gravity
