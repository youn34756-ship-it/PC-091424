import Revolve
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {A B : Set Body} {a b x y z u v w V : ℝ} {R S : ℝ → ℝ}

theorem radPolar (p : Plane) (h : 0 < p.1) : rad (polarCoord.symm p) = p.1 := by
  rw [polarCoord_symm_apply,rad]
  dsimp only
  rw [mul_pow,mul_pow,←mul_add,add_comm (cos _ ^2),Real.sin_sq_add_cos_sq,mul_one,
    Real.sqrt_sq h.le]

theorem diskIntegral (g : ℝ → ℝ) (hr : 0 ≤ x) :
    (∫ p in disk x, g (rad p)) = (∫ r in (0:ℝ)..x, r*g r)*(2*π) := by
  let f := fun p : Plane => (disk x).indicator (fun q => g (rad q)) p
  let q := fun r : ℝ => (Iic x).indicator (fun z => z*g z) r
  have h : (∫ p in polarCoord.target, p.1 • f (polarCoord.symm p)) =
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, q p.1 * (1:ℝ) := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have i := radPolar p hp.1
    have j : polarCoord.symm p ∈ disk x ↔ p.1 ≤ x := by change rad _ ≤ _ ↔ _;rw [i]
    simp only [smul_eq_mul,f,q,Set.indicator,mem_Iic,j,i,mul_one]
    split <;> simp
  rw [integral_comp_polarCoord_symm] at h
  unfold f at h
  rw [integral_indicator (diskCompact x).measurableSet,Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (fun r => q r) (fun _ => (1:ℝ)),setIntegral_const,
    Real.volume_real_Ioo,smul_eq_mul,mul_one,show π - -π = 2*π by ring,
    max_eq_left (by positivity)] at h
  have d : (∫ r in Ioi (0:ℝ), q r) = ∫ r in (0:ℝ)..x, r*g r := by
    unfold q
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
        intervalIntegral.integral_of_le hr]
    rw [show Iic x ∩ Ioi (0:ℝ) = Ioc 0 x by ext y;simp [and_comm]]
  rwa [d] at h

theorem diskArea (h : 0 ≤ x) : volume.real (disk x) = π*x^2 := by
  have i := diskIntegral (fun _ => 1) h
  simp only [setIntegral_const,smul_eq_mul,mul_one] at i
  have j := integral_pow (a:=(0:ℝ)) (b:=x) 1
  simp only [pow_one] at j
  rw [i,j]
  norm_num
  ring

theorem revolveVolume (g : Admissible R) : volume.real (revolve R) = π*size R :=
  (revolveSolid g).volumeByArea fun _ hx => by
    rw [sectionRevolve _ (Ioo_subset_Icc_self hx),diskArea (g.nn _ (Ioo_subset_Icc_self hx))]

theorem costSlope (hx : 0 < x) (r : ℝ) :
    HasDerivAt (fun t => 1-cost x t) (r*pull x r) r := by
  have p : 0 < x^2+r^2 := by positivity
  have d := (((hasDerivAt_id' r).fun_pow 2).const_add (x^2)).sqrt p.ne'
  apply (((hasDerivAt_const r x).div d (by positivity)).const_sub 1).congr_deriv
  unfold pull
  norm_num
  field_simp
#print axioms diskArea
#print axioms costSlope
end Gravity
