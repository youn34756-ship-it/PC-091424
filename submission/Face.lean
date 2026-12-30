import GreenSmooth
open Set MeasureTheory
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {Q R : ℝ → ℝ} {t a : ℝ}

theorem linearTest (h : ConeTest Q R) (cr : ContinuousOn R unitH)
    (rc : ConcaveOn ℝ unitH R) (b : 0 ≤ a) (e : 0 ≤ t+a)
    (m : a ≤ R 0) (n : t+a ≤ R 1) :
    dualVal Q (fun z => t*z+a) = 0 := by
  let f (z : ℝ) := t*z+a
  have cf : ContinuousOn f unitH := by unfold f; fun_prop
  have conc : ConcaveOn ℝ unitH f := by
    refine ⟨rc.1,?_⟩
    intro x _ y _ u v _ _ j
    simp only [f,smul_eq_mul]
    linarith [congrArg (fun k => k*a) j]
  have h1 := h.test f cf conc (fun z hz => by
    unfold f
    linarith [mul_nonneg (sub_nonneg.mpr hz.2) b,mul_nonneg hz.1 e])
  have h2 : dualVal Q (fun z => R z-f z) ≤ 0 := by
    apply h.test _ (cr.sub cf)
    · refine ⟨rc.1,?_⟩
      intro x hx y hy u v hu hv j
      have g := rc.2 hx hy hu hv j
      simp only [smul_eq_mul,Pi.sub_apply,f] at g ⊢
      linarith [congrArg (fun k => k*a) j]
    · intro z hz
      have g := rc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel 1 z)
      simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at g
      simp only [Pi.sub_apply,f]
      linarith [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr hz.2),
        mul_le_mul_of_nonneg_left n hz.1]
  have i : Integrable (fun z => Q z*R z) (volume.restrict unitH) :=
    h.int.mul_continuousOn cr isCompact_Icc
  have j : Integrable (fun z => Q z*f z) (volume.restrict unitH) :=
    h.int.mul_continuousOn cf isCompact_Icc
  have eq := h.orth
  unfold dualVal at *
  simp only [mul_sub] at h2
  rw [integral_sub i j] at h2
  exact le_antisymm h1 (by change 0 ≤ ∫ z in unitH, Q z*f z; linarith)

theorem faceLeft (h : ConeTest Q R) (cr : ContinuousOn R unitH)
    (rc : ConcaveOn ℝ unitH R) (r0 : 0 < R 0) (r1 : 0 ≤ R 1) :
    greenD Q 0 = 0 := by
  have t := linearTest h cr rc (t:=-R 0) r0.le (by linarith) le_rfl (by linarith)
  have j : R 0 * greenR Q 0 = 0 := by
    unfold greenR
    rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc,
       ← integral_const_mul]
    refine Eq.trans ?_ t
    apply setIntegral_congr_fun measurableSet_Icc
    intro z _
    dsimp
    ring
  unfold greenD greenL
  rw [intervalIntegral.integral_same,(mul_eq_zero.mp j).resolve_left r0.ne',sub_zero]

theorem faceRight (h : ConeTest Q R) (cr : ContinuousOn R unitH)
    (rc : ConcaveOn ℝ unitH R) (r0 : 0 ≤ R 0) (r1 : 0 < R 1) :
    greenD Q 1 = 0 := by
  have t := linearTest h cr rc (t:=R 1) (a:=0) le_rfl (by linarith) r0 (by linarith)
  have j : R 1 * greenL Q 1 = 0 := by
    unfold greenL
    rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc,
       ← integral_const_mul]
    refine Eq.trans ?_ t
    apply setIntegral_congr_fun measurableSet_Icc
    intro z _
    dsimp
    ring
  unfold greenD greenR
  rw [intervalIntegral.integral_same,(mul_eq_zero.mp j).resolve_left r1.ne',sub_zero]
#print axioms faceLeft
#print axioms faceRight
end Gravity
