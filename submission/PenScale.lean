import PenPositive
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {w μ t : ℝ} {R : ℝ → ℝ}

theorem scaleIneq (hw : 0 < w) (hw' : w < 1) (h : Admissible R)
    (b : PenBest w μ R) (ht : 0 ≤ t) :
    0 ≤ (1-t^2)*(radialTotal w (scaled R t)-μ*size (scaled R t)) := by
  have a := h.scaling ht
  have f := lossInt w a.cont
  have j := lossInt w h.cont
  have q := loadInt hw hw' a.cont
  have k : (∫ x, (2*t^2)*(loss w (scaled R t) x-loss w R x) ∂dx) ≤
      ∫ x, (1-t^2)*radialLoad w (scaled R t) x ∂dx := by
    apply integral_mono_ae ((f.sub j).const_mul _) (q.const_mul _)
    filter_upwards [openAE] with x hx
    have z := h.nn x (Ioo_subset_Icc_self hx)
    have u := supportBoth hw hw' hx (mul_nonneg ht z) z
    simp only [loss,scaled,radialLoad,Pi.sub_apply]
    linarith [mul_le_mul_of_nonneg_left u (sq_nonneg t)]
  rw [integral_const_mul,integral_const_mul,integral_sub f j] at k
  have e := b _ a
  unfold score attraction at e
  rw [sizeScaled] at e
  rw [sizeScaled]
  unfold radialTotal
  linarith [mul_le_mul_of_nonneg_left e (sq_nonneg t)]

theorem scaleLimit (hw : 0 < w) (hw' : w < 1) (h : Admissible R)
    (v : 0 < size R) (μ : ℝ) {s : ℕ → ℝ} (p : ∀ n, 0 ≤ s n) (l : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun n => radialTotal w (scaled R (s n))-μ*size (scaled R (s n)))
      atTop (𝓝 (radialTotal w R-μ*size R)) := by
  have g : Tendsto (fun n => radialTotal w (scaled R (s n))) atTop (𝓝 (radialTotal w R)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => loadMeas (h.scaling (p n)).cont w) oneDx
      (fun n => openAE.mono fun _ hx => loadBound hw hw' hx (scaled R (s n)))
    filter_upwards [openAE] with x hx
    have z : Tendsto (fun n => scaled R (s n) x) atTop (𝓝 (R x)) := by
      simpa [scaled] using l.mul_const (R x)
    exact (z.pow 2).mul ((curveContinuous x w (positiveRadius h v x hx)).tendsto.comp z)
  have d : Tendsto (fun n => size (scaled R (s n))) atTop (𝓝 (size R)) := by
    simpa only [sizeScaled,one_pow,one_mul] using (l.pow 2).mul_const (size R)
  exact g.sub (d.const_mul μ)

theorem correctMultiplier (hw : 0 < w) (hw' : w < 1) (h : Admissible R)
    (v : 0 < size R) (b : PenBest w μ R) : multiplier w R = μ := by
  let s (n : ℕ) := step n / 2
  have sl : Tendsto s atTop (𝓝 0) := by simpa [s] using stepLimit.div_const 2
  have pos (n : ℕ) : 0 < s n := half_pos (stepPos n)
  have up (n : ℕ) : s n < 1 := by
    unfold s step
    rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have f : 0 ≤ radialTotal w R-μ*size R := by
    apply ge_of_tendsto (scaleLimit hw hw' h v μ (s:=fun n => 1-s n)
      (fun n => sub_nonneg.mpr (up n).le) (by simpa using sl.const_sub 1))
    refine Eventually.of_forall fun n => ?_
    have g := scaleIneq hw hw' h b (sub_nonneg.mpr (up n).le)
    exact nonneg_of_mul_nonneg_right g (by nlinarith [pos n,up n])
  have j : radialTotal w R-μ*size R ≤ 0 := by
    apply le_of_tendsto (scaleLimit hw hw' h v μ (s:=fun n => 1+s n)
      (fun n => by have := pos n; positivity) (by simpa using sl.const_add 1))
    refine Eventually.of_forall fun n => ?_
    have g := scaleIneq hw hw' h b (show 0 ≤ 1+s n by linarith [pos n])
    by_contra! e
    exact (mul_neg_of_neg_of_pos (show 1-(1+s n)^2 < 0 by nlinarith [pos n]) e).not_ge g
  exact (div_eq_iff v.ne').mpr (by linarith)
#print axioms correctMultiplier
end Gravity
