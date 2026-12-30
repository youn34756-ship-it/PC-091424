import Residual
open Set Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {a t w μ c x l d p n : ℝ} {E Z : ℝ → ℝ}

theorem gains {f : ℝ → ℝ} (lt : l < p)
    (h : ∀ x ∈ Icc l p, DifferentiableAt ℝ f x)
    (g : ∀ x ∈ Ioo l p, ∃ y : ℝ, HasDerivAt f y x ∧ 0 < y) :
    f l < f p := by
  have j : StrictMonoOn f (Icc l p) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l p)
    · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨y,dy,hy⟩ := g x hx
      rwa [dy.deriv]
  exact j (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) lt

theorem squareD (x c : ℝ) : HasDerivAt (fun y : ℝ => (y-c)^2) (2*(x-c)) x := by
  apply (((hasDerivAt_id' x).sub_const c).pow 2).congr_deriv
  simp

theorem squareRatioD (x c : ℝ) (r : 0 < t*x+a) :
    HasDerivAt (fun z => (z-c)^2/(t*z+a))
      ((x-c)*((t*x+a)+(t*c+a))/(t*x+a)^2) x := by
  apply ((squareD x c).fun_div (((hasDerivAt_id' x).const_mul t).add_const a) r.ne').congr_deriv
  ring

theorem tailGain (ha : 0 < a) (hb : 0 < a+t) (hl : 0 < l) (hp : p < 1) (lt : l < p)
    (hw : 0 < w) (hw' : w < 1) (hc : 0 < t*c+a) (cl : c ≤ l)
    (hZ : ∀ x ∈ Icc l p, HasDerivAt Z (residual w μ t a x) x)
    (hE : ∀ x ∈ Icc l p, HasDerivAt E (beltLoss w μ t a x*(x-c)^2) x)
    (pos : ∀ x ∈ Icc l p, 0 ≤ Z x) (zp : Z p = 0) :
    E l < E p := by
  let f (x : ℝ) := E x+Z x*((x-c)^2/(t*x+a))
  have df (x : ℝ) (hx : x ∈ Icc l p) := (hE x hx).add ((hZ x hx).fun_mul
    (squareRatioD x c (radiusPos ha hb (hl.trans_le hx.1) (hx.2.trans_lt hp))))
  have inc : f l < f p := by
    apply gains lt (fun x hx => (df x hx).differentiableAt)
    intro x hx
    have k := Ioo_subset_Icc_self hx
    have h := cl.trans_lt hx.1
    have r := radiusPos ha hb (hl.trans hx.1) (hx.2.trans hp)
    refine ⟨_,df x k,?_⟩
    have m := lossStrict (μ:=μ) (hl.trans hx.1) (hx.2.trans hp) r hw hw'
    have s := mul_pos m (sq_pos_of_pos (sub_pos.mpr h))
    have g := mul_nonneg (pos x k) (show 0 ≤ (x-c)*((t*x+a)+(t*c+a))/(t*x+a)^2 by
      have := sub_pos.mpr h
      positivity)
    convert add_pos_of_pos_of_nonneg s g using 1
    ring
  unfold f at inc
  rw [zp,zero_mul,add_zero] at inc
  have r := radiusPos ha hb hl (lt.trans hp)
  exact lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (pos l (left_mem_Icc.mpr lt.le)) (by positivity))) inc

#print axioms tailGain
end Gravity
