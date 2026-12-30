import Variation
open Set Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a t w μ c x l d p n : ℝ} {E : ℝ → ℝ}

theorem frontGain (ha : 0 < a) (hb : 0 < a+t) (hl : 0 < l) (ld : l < d) (dn : d ≤ n)
    (hn : n < 1) (hw : 0 < w) (hw' : w < 1)
    (m : IsLocalMin (along w t a) n) (hμ : along w t a n < μ)
    (dc : d ≤ c) (z : residual w μ t a l = 0)
    (pos : ∀ x ∈ Icc l d, 0 ≤ residual w μ t a x)
    (hE : ∀ x ∈ Icc l d, HasDerivAt E (beltLoss w μ t a x*(x-c)^2) x) :
    E l < E d := by
  let f (x : ℝ) := a * E x-x*residual w μ t a x*(x-c)^2
  have df (x : ℝ) (hx : x ∈ Icc l d) := ((hE x hx).const_mul a).sub
    (((hasDerivAt_id' x).fun_mul (residual_D (w:=w) (μ:=μ)
      (radiusPos ha hb (hl.trans_le hx.1) ((hx.2.trans dn).trans_lt hn)))).fun_mul (squareD x c))
  have inc : f l < f d := by
    apply gains ld (fun x hx => (df x hx).differentiableAt)
    intro x hx
    have k := Ioo_subset_Icc_self hx
    have h := hx.2.trans_le dc
    have r := hl.trans hx.1
    refine ⟨_,df x k,?_⟩
    have e := outerStrict ha hb r (k.2.trans dn) hn hw hw' m hμ
    have q := mul_pos e (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne))
    have s := mul_nonneg (mul_nonneg r.le (pos x k))
      (show 0 ≤ 2*(c-x) by linarith)
    convert add_pos_of_pos_of_nonneg q s using 1
    ring
  unfold f at inc
  rw [z,mul_zero,zero_mul,sub_zero] at inc
  have g := pos d (right_mem_Icc.mpr ld.le)
  have hd := hl.trans ld
  apply lt_of_mul_lt_mul_left _ ha.le
  exact inc.trans_le (sub_le_self _ (by positivity))

theorem middleGain (ha : 0 < a) (hb : 0 < a+t) (hl : 0 < l) (hp : p < 1) (lt : l < p)
    (hw : 0 < w) (hw' : w < 1) (pc : p ≤ c)
    (neg : ∀ x ∈ Icc l p, residual w μ t a x ≤ 0)
    (hE : ∀ x ∈ Icc l p, HasDerivAt E (beltLoss w μ t a x*(x-c)^2) x) :
    E l < E p := by
  apply gains lt (fun x hx => (hE x hx).differentiableAt)
  intro x hx
  have h := Ioo_subset_Icc_self hx
  have r := radiusPos ha hb (hl.trans hx.1) (hx.2.trans hp)
  refine ⟨_,hE x h,mul_pos ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx.2.trans_le pc).ne))⟩
  have e := lossStrict (μ:=μ) (hl.trans hx.1) (hx.2.trans hp) r hw hw'
  linarith [div_nonpos_of_nonpos_of_nonneg (neg x h) r.le]

#print axioms frontGain
#print axioms middleGain
end Gravity
