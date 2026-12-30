import BeltMatrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set Real MeasureTheory
noncomputable section
namespace Gravity
set_option maxHeartbeats 2400000
variable {a t w μ l d p n e r n' : ℝ} {Z Y : ℝ → ℝ}

theorem beltContinuous (ha : 0 < a) (hb : 0 < a+t) (w μ : ℝ) :
    Continuous (beltLoss w μ t a) ∧ Continuous (residual w μ t a) := by
  have j (x : ℝ) : √(x^2+(t*x+a)^2) ≠ 0 := by
    rcases eq_or_ne x 0 with rfl|h
    · simp; positivity
    · positivity
  have k (x : ℝ) : √((1-x)^2+(t*x+a)^2) ≠ 0 := by
    rcases eq_or_ne (1-x) 0 with h|h
    · have hx : x = 1 := by linarith
      rw [hx,mul_one,add_comm t a]
      positivity
    · positivity
  unfold beltLoss residual along fieldAt pull mass
  constructor <;> fun_prop (disch := intro x; first | exact pow_ne_zero _ (j x) | exact pow_ne_zero _ (k x))

theorem stableIntegral (h : BeltData a t w μ l d p e r n n' Z Y)
    (u : (∫ x in l..r, residual w μ t a x) = 0)
    (v : (∫ x in l..r, x*residual w μ t a x) = 0) :
    0 < (∫ x in l..r, beltLoss w μ t a x) ∧
    0 < (∫ x in l..r, beltLoss w μ t a x)*(∫ x in l..r, x^2*beltLoss w μ t a x) -
      (∫ x in l..r, x*beltLoss w μ t a x)^2 := by
  obtain ⟨f,g⟩ := beltContinuous h.left.ha h.left.hb w μ
  have z := stableBelt h
    (fun x _ => (f.integral_hasStrictDerivAt l x).hasDerivAt)
    (fun x _ => ((continuous_id'.mul f).integral_hasStrictDerivAt l x).hasDerivAt)
    (fun x _ => (((continuous_id'.pow 2).mul f).integral_hasStrictDerivAt l x).hasDerivAt)
    (fun x _ => (g.integral_hasStrictDerivAt l x).hasDerivAt)
    (fun x _ => ((continuous_id'.mul g).integral_hasStrictDerivAt l x).hasDerivAt)
    (by simpa using u) (by simpa using v)
  simpa using z

#print axioms stableIntegral
end Gravity
