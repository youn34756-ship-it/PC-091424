import Bounds
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

variable {μ : ℝ}

theorem nonincr (hx : 0 ≤ x) (hr : 0 ≤ r) (h : r < t) : pull x t ≤ pull x r := by
  rcases hx.eq_or_lt with z|z
  · simp [←z,pull]
  exact (pullAnti z hr h).le

theorem decreasing (hw : 0 < w) (hw' : w < 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (h : r < t) : fieldAt w x t < fieldAt w x r := by
  rcases hx.1.eq_or_lt with z|z
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (nonincr hx.1 hr h) hw.le)
      (mul_lt_mul_of_pos_left (pullAnti (show 0 < 1-x by linarith) hr h) (sub_pos.mpr hw'))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (pullAnti z hr h) hw)
    (mul_le_mul_of_nonneg_left (nonincr (sub_nonneg.mpr hx.2) hr h) (sub_nonneg.mpr hw'.le))

theorem largeR (hμ : 0 < μ) (hx : x ≤ 1) (hr : 1 < r) (n : 1/μ < r) :
    pull x r < μ := by
  have j : r ≤ √(x^2+r^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have q : r ≤ (√(x^2+r^2))^3 := by
    have a : 0 ≤ r := by linarith
    have b : 1 ≤ r^2 := by nlinarith
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left b a] : r ≤ r^3)
      (pow_le_pow_left₀ a j _)
  have l := (div_lt_iff₀ hμ).mp (n.trans_le q)
  apply (div_lt_iff₀ (show 0 < (√(x^2+r^2))^3 by linarith)).mpr
  linarith

theorem curveContinuous (x w : ℝ) (hr : 0 < r) : ContinuousAt (fieldAt w x) r := by
  have k (y : ℝ) : ContinuousAt (pull y) r := by
    unfold pull
    exact continuousAt_const.div
      (((continuousAt_const.add (continuousAt_id.pow 2)).sqrt).pow 3)
      (by dsimp; positivity)
  exact (continuousAt_const.mul (k x)).add (continuousAt_const.mul (k (1-x)))

def IsRadius (w μ x r : ℝ) : Prop :=
  0 ≤ r ∧ (0 < r → fieldAt w x r = μ) ∧
  (∀ y : ℝ, 0 < y → (y < r ↔ μ < fieldAt w x y) ∧ (r < y ↔ fieldAt w x y < μ))

theorem solve (hw : 0 < w) (hw' : w < 1) (hx : x ∈ Icc (0:ℝ) 1) (hμ : 0 < μ) :
    ∃ r, IsRadius w μ x r := by
  by_cases h : ∃ a, 0 < a ∧ μ ≤ fieldAt w x a
  · obtain ⟨a,ha,ea⟩ := h
    obtain ⟨b,hb⟩ := exists_gt (max a (max 1 (1/μ)))
    obtain ⟨ab,hb⟩ := max_lt_iff.mp hb
    obtain ⟨bl,bm⟩ := max_lt_iff.mp hb
    have c : ContinuousOn (fieldAt w x) (Icc a b) :=
      fun y e => (curveContinuous x w (ha.trans_le e.1)).continuousWithinAt
    have g : fieldAt w x b < μ := by
      have i := mul_lt_mul_of_pos_left (largeR hμ hx.2 bl bm) hw
      have j := mul_lt_mul_of_pos_left (largeR hμ (show 1-x ≤ 1 by linarith [hx.1]) bl bm)
        (sub_pos.mpr hw')
      unfold fieldAt
      linarith
    obtain ⟨r,e,k⟩ := intermediate_value_Icc' ab.le c (show μ ∈ Icc _ _ from ⟨g.le,ea⟩)
    have hr := ha.trans_le e.1
    refine ⟨r,hr.le,fun _ => k,fun y hy => ?_⟩
    rw [←k]
    rcases lt_trichotomy y r with l|l|l
    · simp [l,l.not_gt,decreasing hw hw' hx hy.le l,(decreasing hw hw' hx hy.le l).not_gt]
    · simp [l]
    · simp [l,l.not_gt,decreasing hw hw' hx hr.le l,(decreasing hw hw' hx hr.le l).not_gt]
  push Not at h
  refine ⟨0,le_rfl,fun z => (lt_irrefl _ z).elim,fun y hy => ?_⟩
  simp [hy,hy.not_gt,h y hy,(h y hy).not_gt]
#print axioms solve

end Gravity

