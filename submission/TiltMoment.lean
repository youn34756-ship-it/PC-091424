import TiltClip
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}

variable {p q : Tilt}
def moment (n : ℕ) (f : ℝ → ℝ) := ∫ x, x^n*f x ∂dx

theorem skipPoint (a : ℝ) : ∀ᵐ x ∂dx, x ≠ a := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

theorem unitBound (n : ℕ) (hx : x ∈ unitH) (u : ℝ) : ‖x^n*u‖ ≤ ‖u‖ := by
  rw [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)

theorem unitInt (C : ℝ) : Integrable (fun _ => C) dx := by
  rw [dxUnit]
  exact continuousOn_const.integrableOn_Icc

theorem momentInt {f : ℝ → ℝ} (g : Measurable f) (h : ∀ x ∈ unitH, ‖f x‖ ≤ a) (n : ℕ) :
    Integrable (fun x => x^n*f x) dx :=
  (unitInt a).mono' ((measurable_id.pow_const n).mul g).aestronglyMeasurable
    (closedAE.mono fun x hx => (unitBound n hx _).trans (h x hx))

theorem momentCont {f : Tilt → ℝ → ℝ}
    (g : ∀ q, Measurable (f q)) (b : ∃ C, ∀ᶠ q in 𝓝 p, ∀ x ∈ unitH, ‖f q x‖ ≤ C)
    (c : ∀ᵐ x ∂dx, ContinuousAt (fun q => f q x) p) (n : ℕ) :
    ContinuousAt (fun q => moment n (f q)) p := by
  obtain ⟨C,h⟩ := b
  apply tendsto_integral_filter_of_dominated_convergence (F:=fun q x => x^n*f q x)
    (fun _ => C) _ _ (unitInt C)
  · exact c.mono fun x hx => tendsto_const_nhds.mul hx.tendsto
  · exact Eventually.of_forall fun q =>
      ((measurable_id.pow_const n).mul (g q)).aestronglyMeasurable
  · exact h.mono fun q k => closedAE.mono fun x hx => (unitBound n hx _).trans (k x hx)

theorem secBound (hp : goodTilt p) (w m a b : ℝ) :
    ∃ C, ∀ᶠ q in 𝓝 p, ∀ x ∈ unitH, ‖cutRate w m a b p q x‖ ≤ C := by
  obtain ⟨C,h⟩ := tiltBound hp (f:=secQ w m p) fun q hq x hx => secSmooth w m hp hq hx
  exact ⟨C,h.mono fun q k x hx => (cutBound _ _ _ _ _ _ _).trans (k x hx)⟩

theorem rateCont (hp : goodTilt p) (hx : x ∈ unitH)
    (e : x ∈ Icc a b ∨ rawQ w m p x ≠ 0) :
    ContinuousAt (fun q => cutRate w m a b p q x) p := by
  have g : ContinuousAt (fun q => (q,x)) p := continuousAt_id.prodMk_nhds continuousAt_const
  have c : ContinuousAt (fun q => rawQ w m q x) p := (rawSmooth w m hp hx).comp (f:=fun q => (q,x)) g
  apply ContinuousAt.mul _ (show ContinuousAt (fun q => secQ w m p q x) p from
    (secSmooth w m hp hp hx).comp (f:=fun q => (q,x)) g)
  by_cases h : a ≤ x ∧ x ≤ b
  · simp only [ite_eq_left h]; exact continuousAt_const
  simp only [ite_eq_right h]
  rcases lt_or_gt_of_ne (e.resolve_left h) with j|j
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [c.eventually (gt_mem_nhds j)] with q k
    simp [clipScale,not_lt.mpr j.le,not_lt.mpr (le_of_lt k)]
  · apply (continuousAt_const (y:=(1:ℝ))).congr
    filter_upwards [c.eventually (lt_mem_nhds j)] with q k
    simp [clipScale,j,show 0 < rawQ w m q x from k]
#print axioms momentCont
#print axioms rateCont
end Gravity
