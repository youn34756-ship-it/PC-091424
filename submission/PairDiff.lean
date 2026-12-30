import PoleDiff
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}

theorem back2D (f : HasDerivAt F (T x) x) (g : HasDerivAt T b x) (h : 0 < F x) (w : ℝ) :
    HasDerivAt (fun y => J2 w (1-y) (F y) (-T y))
      (-((J3 w (1-x) (F x) (-T x)+1*(-T x)*J2 w (1-x) (F x) (-T x))/F x +
        b*S2 w (1-x) (F x) (-T x))) x := by
  have d := (hasDerivAt_id' (1-x)).const_sub 1
  have a : HasDerivAt (fun u => F (1-u)) (-(T (1-(1-x)))) (1-x) := by
    have j : HasDerivAt F (T x) (1-(1-x)) := by rwa [sub_sub_cancel]
    apply (j.comp _ d).congr_deriv
    rw [sub_sub_cancel]
    ring
  have c : HasDerivAt (fun u => -T (1-u)) b (1-x) := by
    have j : HasDerivAt T b (1-(1-x)) := by rwa [sub_sub_cancel]
    apply (j.comp _ d).neg.congr_deriv
    ring
  have k := (J2D a c (by rwa [sub_sub_cancel]) w).comp x ((hasDerivAt_id' x).const_sub 1)
  simpa only [Function.comp_def,sub_sub_cancel,mul_neg_one] using k

theorem back3D (f : HasDerivAt F (T x) x) (g : HasDerivAt T b x) (h : 0 < F x) (w : ℝ) :
    HasDerivAt (fun y => J3 w (1-y) (F y) (-T y))
      (-((J4 w (1-x) (F x) (-T x)+2*(-T x)*J3 w (1-x) (F x) (-T x))/F x +
        b*S3 w (1-x) (F x) (-T x))) x := by
  have d := (hasDerivAt_id' (1-x)).const_sub 1
  have a : HasDerivAt (fun u => F (1-u)) (-(T (1-(1-x)))) (1-x) := by
    have j : HasDerivAt F (T x) (1-(1-x)) := by rwa [sub_sub_cancel]
    apply (j.comp _ d).congr_deriv
    rw [sub_sub_cancel]
    ring
  have c : HasDerivAt (fun u => -T (1-u)) b (1-x) := by
    have j : HasDerivAt T b (1-(1-x)) := by rwa [sub_sub_cancel]
    apply (j.comp _ d).neg.congr_deriv
    ring
  have k := (J3D a c (by rwa [sub_sub_cancel]) w).comp x ((hasDerivAt_id' x).const_sub 1)
  simpa only [Function.comp_def,sub_sub_cancel,mul_neg_one] using k

def G2 (w x r : ℝ) :=
  J2 w x r (tangent w x r) + J2 (1-w) (1-x) r (-tangent w x r)

def G3 (w x r : ℝ) :=
  J3 w x r (tangent w x r) - J3 (1-w) (1-x) r (-tangent w x r)

def G4 (w x r : ℝ) :=
  J4 w x r (tangent w x r) + J4 (1-w) (1-x) r (-tangent w x r)

theorem normCurve (hx : x ∈ inside) (h : 0 < r) :
    curvatureAt w x r = G2 w x r/r/forceScale w x r := by
  unfold curvatureAt ordinate G2 J2
  rw [accNorm h hx.1,accNorm h (sub_pos.mpr hx.2),←add_div]

def DG2 (w x r : ℝ) :=
  (G3 w x r+1*tangent w x r*G2 w x r)/r +
    curvatureAt w x r * (S2 w x r (tangent w x r) - S2 (1-w) (1-x) r (-tangent w x r))

theorem G2D (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (hx : x ∈ inside) (h : 0 < F x) :
    HasDerivAt (fun z => G2 w z (F z)) (DG2 w x (F x)) x := by
  have f := levelD hw hw' cf lev hx h
  have g := tangentD hw hw' cf lev hx h
  apply ((J2D f g h w).add (back2D f g h (1-w))).congr_deriv
  unfold DG2 G2 G3
  ring

def DG3 (w x r : ℝ) :=
  (G4 w x r+2*tangent w x r*G3 w x r)/r +
    curvatureAt w x r * (S3 w x r (tangent w x r) + S3 (1-w) (1-x) r (-tangent w x r))

theorem G3D (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (hx : x ∈ inside) (h : 0 < F x) :
    HasDerivAt (fun z => G3 w z (F z)) (DG3 w x (F x)) x := by
  have f := levelD hw hw' cf lev hx h
  have g := tangentD hw hw' cf lev hx h
  apply ((J3D f g h w).sub (back3D f g h (1-w))).congr_deriv
  unfold DG3 G3 G4
  ring

theorem zeroDG2 (hx : x ∈ inside) (h : 0 < r)
    (z : G2 w x r = 0) : DG2 w x r = G3 w x r / r := by
  simp [DG2,normCurve hx h,z]

theorem zeroDG3 (hx : x ∈ inside) (h : 0 < r)
    (z : G2 w x r = 0) (j : G3 w x r = 0) : DG3 w x r = G4 w x r / r := by
  simp [DG3,normCurve hx h,z,j]
#print axioms G2D
#print axioms G3D
end Gravity
