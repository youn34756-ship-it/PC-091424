import FirstVariation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.Monotone
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2400000
variable {R : ℝ → ℝ} {x y : ℝ}

abbrev inside := Ioo (0:ℝ) 1

theorem ratios (h : Admissible R) (hx : x ∈ unitH) (hy : y ∈ unitH) (e : x ≤ y) :
    x*R y ≤ y*R x ∧ (1-y)*R x ≤ (1-x)*R y := by
  have o : (0:ℝ) ∈ unitH := left_mem_Icc.mpr zero_le_one
  have i : (1:ℝ) ∈ unitH := right_mem_Icc.mpr zero_le_one
  rcases e.eq_or_lt with rfl|z
  · exact ⟨le_rfl,le_rfl⟩
  constructor
  · rcases hx.1.eq_or_lt with a|a
    · rw [←a,zero_mul]; exact mul_nonneg hy.1 (h.nn _ o)
    have q := h.conc.slope_anti_adjacent o hy a z
    rw [div_le_div_iff₀ (sub_pos.mpr z) (sub_pos.mpr a)] at q
    linarith [mul_nonneg (sub_nonneg.mpr z.le) (h.nn 0 o)]
  · rcases hy.2.eq_or_lt with b|b
    · rw [b,sub_self,zero_mul]; exact mul_nonneg (sub_nonneg.mpr hx.2) (h.nn _ i)
    have q := h.conc.slope_anti_adjacent hx i z b
    rw [div_le_div_iff₀ (sub_pos.mpr b) (sub_pos.mpr z)] at q
    linarith [mul_nonneg (sub_nonneg.mpr z.le) (h.nn 1 i)]

theorem heightLower (h : Admissible R) (hx : x ∈ unitH)
    (hy : y ∈ Icc (1/4:ℝ) (3/4)) : R x / 4 ≤ R y := by
  have y0 : y ∈ unitH := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rcases le_total x y with a|a
  · linarith [(ratios h hx y0 a).2,mul_le_mul_of_nonneg_right hy.2 (h.nn x hx),
      mul_nonneg hx.1 (h.nn y y0)]
  · linarith [(ratios h y0 hx a).1,mul_le_mul_of_nonneg_right hy.1 (h.nn x hx),
      mul_le_mul_of_nonneg_right hx.2 (h.nn y y0)]

theorem heightBound (h : Admissible R) (hx : x ∈ unitH) : R x ≤ √(32*size R) := by
  let I := Icc (1/4:ℝ) (3/4)
  have sub : I ⊆ unitH := fun z hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have u : (∫ z in I, (R x/4)^2) ≤ (∫ z in I, R z^2) :=
    setIntegral_mono_on continuousOn_const.integrableOn_Icc
      ((h.cont.mono sub).pow 2).integrableOn_Icc measurableSet_Icc
      (fun z hz => pow_le_pow_left₀ (div_nonneg (h.nn _ hx) (by norm_num)) (heightLower h hx hz) 2)
  have k : (∫ z in I, R z^2) ≤ size R := by
    rw [sizeDx,dxUnit]
    exact setIntegral_mono_set (h.cont.pow 2).integrableOn_Icc
      (ae_of_all _ (fun z => sq_nonneg _)) (Eventually.of_forall sub)
  have z := u.trans k
  unfold I at z
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc] at z
  rw [max_eq_left (by norm_num : (0:ℝ) ≤ 3/4-1/4)] at z
  apply Real.le_sqrt_of_sq_le
  linarith
#print axioms heightBound
end Gravity
