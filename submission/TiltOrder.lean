import TiltDensity
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}

theorem tiltStrict {f g : ℝ → ℝ} (hf : Integrable f dx) (hg : Integrable g dx)
    (i : 0 ≤ a) (j : a < b) (k : b ≤ 1) (h : ∀ x ∈ inside, f x ≤ g x)
    (e : ∀ x ∈ Ioo a b, f x < g x) : (∫ x, f x ∂dx) < ∫ x, g x ∂dx := by
  rw [←sub_pos,←integral_sub hg hf]
  apply (integral_pos_iff_support_of_nonneg_ae
    (openAE.mono fun x hx => sub_nonneg.mpr (h x hx)) (hg.sub hf)).mpr
  have u : Ioo a b ⊆ Function.support (fun x => g x - f x) :=
    fun x hx => (sub_pos.mpr (e x hx)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono u)
  unfold dx
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (Ioo_subset_Ioo i k),
    Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr j)

theorem tiltAnti (hw : 0 < w) (hw' : w < 1) (hs : -1 < s) (m : ℝ)
    (a : 0 ≤ U s) (b : U s < V s) (c : V s ≤ 1) :
    StrictAntiOn (tiltMass (tiltMom w m U V 0) (tiltMom w m U V 1) s) (Ioi 0) := by
  intro u hu v hv k
  obtain ⟨i,ri⟩ := massIntegral hs hu w m U V
  obtain ⟨j,rj⟩ := massIntegral hs hv w m U V
  have g (x : ℝ) (h : x ∈ inside) : fieldAt w x (tilted (s,v) x)-m <
      fieldAt w x (tilted (s,u) x)-m := by
    apply sub_lt_sub_right
    apply fieldAnti hw hw' h.1 h.2 (tiltHeight (p:=(s,u)) ⟨hs,hu⟩ (Ioo_subset_Icc_self h)).le
    have l := mul_lt_mul_of_pos_right k (risePos hs (Ioo_subset_Icc_self h))
    unfold riseFactor at l
    unfold tilted;dsimp;linarith
  rw [←ri,←rj]
  apply tiltStrict j i a b c
  · intro x h
    rw [massFormula hs hv (Ioo_subset_Icc_self h),massFormula hs hu (Ioo_subset_Icc_self h)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    split
    · exact (g x h).le
    exact max_le_max (g x h).le le_rfl
  intro x h
  have d := Ioo_subset_Ioo a c h
  have y := Ioo_subset_Icc_self d
  rw [massFormula hs hv y,massFormula hs hu y,ite_eq_left (And.intro h.1.le h.2.le),
      ite_eq_left (And.intro h.1.le h.2.le)]
  exact mul_lt_mul_of_pos_left (g x d) (sq_pos_of_pos (risePos hs y))

theorem tiltHigh (hw : 0 < w) (hw' : w < 1) (hm : 0 < m) (hs : -1 < s)
    (a : 0 ≤ U s) (b : U s < V s) (c : V s ≤ 1) :
    ∃ u, 0 < u ∧ tiltMass (tiltMom w m U V 0) (tiltMom w m U V 1) s u < 0 := by
  have cc : Continuous (riseFactor s) := by unfold riseFactor;fun_prop
  obtain ⟨y,hy,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) cc.continuousOn
  have p := risePos hs hy
  let u := (2+1/m)/riseFactor s y
  have hu : 0 < u := by unfold u; positivity
  have f (x : ℝ) (hx : x ∈ inside) : fieldAt w x (tilted (s,u) x)-m < 0 := by
    have l : 2+1/m ≤ tilted (s,u) x := by
      have z : u * riseFactor s y = 2+1/m := div_mul_cancel₀ _ p.ne'
      rw [←z]
      have t := mul_le_mul_of_nonneg_left (h (Ioo_subset_Icc_self hx)) hu.le
      unfold riseFactor at *
      unfold tilted;dsimp;linarith
    have z := one_div_pos.mpr hm
    have d : 1 < tilted (s,u) x := by linarith
    have e : 1/m < tilted (s,u) x := by linarith
    have i := mul_lt_mul_of_pos_left (largeR hm hx.2.le d e) hw
    have j := mul_lt_mul_of_pos_left (largeR hm (show 1-x ≤ 1 by linarith [hx.1]) d e)
      (sub_pos.mpr hw')
    unfold fieldAt
    linarith
  obtain ⟨i,k⟩ := massIntegral hs hu w m U V
  refine ⟨u,hu,?_⟩
  rw [←k,←show (∫ _ : ℝ, (0:ℝ) ∂dx) = 0 by simp]
  apply tiltStrict i (unitInt 0) a b c
  · intro x hx
    rw [massFormula hs hu (Ioo_subset_Icc_self hx)]
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    split
    · exact (f x hx).le
    exact max_le (f x hx).le le_rfl
  intro x hx
  have d := Ioo_subset_Ioo a c hx
  have j := Ioo_subset_Icc_self d
  rw [massFormula hs hu j,ite_eq_left (And.intro hx.1.le hx.2.le)]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (risePos hs j)) (f x d)
#print axioms tiltHigh
#print axioms tiltAnti
end Gravity
