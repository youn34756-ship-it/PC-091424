import CompactRadius
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {f : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {w M x : ℝ}

theorem sizeLimit (ad : ∀ n, Admissible (f n)) (p : 0 < M) (bd : ∀ n, size (f n) ≤ M)
    (lim : ∀ x ∈ inside, Tendsto (fun n => f n x) atTop (𝓝 (R x))) :
    Tendsto (fun n => size (f n)) atTop (𝓝 (size R)) := by
  simp only [sizeDx]
  have g : Integrable (fun _ => 32*M) dx := by
    rw [dxUnit]
    exact continuousOn_const.integrableOn_Icc
  apply tendsto_integral_of_dominated_convergence _
    (fun n => (squareInt (ad n).cont).aestronglyMeasurable) g _
    (openAE.mono (fun x hx => (lim x hx).pow 2))
  intro n
  filter_upwards [closedAE] with x hx
  have q := (heightBound (ad n) hx).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (bd n) (by norm_num : (0:ℝ) ≤ 32)))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ ((ad n).nn _ hx) q 2).trans_eq (Real.sq_sqrt (by positivity))

theorem costRange (hx : 0 < x) (r : ℝ) : 0 ≤ cost x r ∧ cost x r ≤ 1 := by
  unfold cost
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (Real.le_sqrt_of_sq_le (by nlinarith))⟩

theorem bothBounds (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (r : ℝ) :
    0 ≤ both w x r ∧ both w x r ≤ 1 := by
  obtain ⟨a,b⟩ := costRange hx.1 r
  obtain ⟨c,d⟩ := costRange (sub_pos.mpr hx.2) r
  unfold both
  exact ⟨add_nonneg (mul_nonneg hw.le a) (mul_nonneg (sub_nonneg.mpr hw'.le) c),
    by linarith [mul_le_mul_of_nonneg_left b hw.le,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hw'.le)]⟩

theorem bothContinuous (hx : x ∈ inside) (w : ℝ) : Continuous (both w x) := by
  have a := hx.1
  have b := sub_pos.mpr hx.2
  unfold both cost
  fun_prop (disch := intros; positivity)

theorem attractionLimit (hw : 0 < w) (hw' : w < 1) (ad : ∀ n, Admissible (f n))
    (lim : ∀ x ∈ inside, Tendsto (fun n => f n x) atTop (𝓝 (R x))) :
    Tendsto (fun n => attraction w (f n)) atTop (𝓝 (attraction w R)) := by
  have k : Tendsto (fun n => ∫ x, loss w (f n) x ∂dx) atTop (𝓝 (∫ x, loss w R x ∂dx)) := by
    apply tendsto_integral_of_dominated_convergence _
      (fun n => (lossInt w (ad n).cont).aestronglyMeasurable) oneDx
    · intro n
      filter_upwards [openAE] with x hx
      obtain ⟨a,b⟩ := bothBounds hw hw' hx (f n x)
      rwa [loss,Real.norm_eq_abs,abs_of_nonneg a]
    · filter_upwards [openAE] with x hx
      exact ((bothContinuous hx w).tendsto _).comp (lim x hx)
  exact k.const_sub 1

theorem attractionBound (hw : 0 < w) (hw' : w < 1) (R : ℝ → ℝ) :
    attraction w R ≤ 1 := sub_le_self _ (integral_nonneg_of_ae
      (openAE.mono fun _ hx => (bothBounds hw hw' hx _).1))
#print axioms attractionLimit
#print axioms sizeLimit
end Gravity
