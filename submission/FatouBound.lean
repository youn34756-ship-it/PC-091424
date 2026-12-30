import Objective
import Clamped
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000

theorem fatouBound {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {u : ℕ → ℝ} {b : ℝ}
    (hf : ∀ n, Integrable (f n) dx) (hg : AEStronglyMeasurable g dx)
    (p : ∀ n, 0 ≤ᵐ[dx] f n) (q : 0 ≤ᵐ[dx] g)
    (h : ∀ᵐ z ∂dx, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (ub : ∀ n, (∫ z, f n z ∂dx) ≤ u n) (lim : Tendsto u atTop (𝓝 b)) :
    Integrable g dx ∧ (∫ z, g z ∂dx) ≤ b := by
  have b0 : 0 ≤ b := ge_of_tendsto lim
    (Eventually.of_forall fun n => (integral_nonneg_of_ae (p n)).trans (ub n))
  have bound : (∫⁻ z, ENNReal.ofReal (g z) ∂dx) ≤ ENNReal.ofReal b := by
    have e : (fun z => ENNReal.ofReal (g z)) =ᵐ[dx]
        (fun z => liminf (fun n => ENNReal.ofReal (f n z)) atTop) := by
      filter_upwards [h] with z hz
      exact (ENNReal.tendsto_ofReal hz).liminf_eq.symm
    rw [lintegral_congr_ae e]
    apply le_trans (lintegral_liminf_le' (μ:=dx)
      (f:=fun n z => ENNReal.ofReal (f n z)) (fun n => (hf n).aemeasurable.ennreal_ofReal))
    refine le_trans ?_ (ENNReal.tendsto_ofReal lim).liminf_eq.le
    refine liminf_le_liminf ?_
    apply Eventually.of_forall
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (p n)]
    exact ENNReal.ofReal_le_ofReal (ub n)
  have gi : Integrable g dx :=
    ⟨hg,(hasFiniteIntegral_iff_ofReal q).mpr (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal gi q] at bound
  exact ⟨gi,(ENNReal.ofReal_le_ofReal_iff b0).mp bound⟩
#print axioms fatouBound
end Gravity
