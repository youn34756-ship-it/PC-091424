import StationaryMass
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {R : ℝ → ℝ} {w μ x : ℝ}

def smallTest (w : ℝ) (R : ℝ → ℝ) (x : ℝ) := min x (1-x) * fieldAt w x (R x)
theorem oneAd : Admissible (fun _ => 1) :=
  ⟨continuousOn_const,concaveOn_const _ (convex_Icc 0 1),fun _ _ => zero_le_one⟩

theorem smallMeas (w : ℝ) (h : Admissible R) : AEStronglyMeasurable (smallTest w R) dx :=
  ((show ContinuousOn (fun x : ℝ => min x (1-x)) inside by fun_prop).mul
    (fieldAlong h.cont w)).aestronglyMeasurable measurableSet_Ioo

theorem smallPos (hw : 0 < w) (hw' : w < 1) (R : ℝ → ℝ) :
    0 ≤ᵐ[dx] smallTest w R := by
  filter_upwards [openAE] with z hz
  exact mul_nonneg (le_min hz.1.le (sub_nonneg.mpr hz.2.le)) (fieldPositive hw hw' hz _).le

theorem tentLower (h : Admissible R) (hx : x ∈ unitH) {z : ℝ} (hz : z ∈ unitH) :
    min z (1-z)*R x ≤ R z := by
  rcases le_total z x with a|a
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (h.nn _ hx)).trans
      ((ratios h hz hx a).1.trans (mul_le_of_le_one_left (h.nn _ hz) hx.2))
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (h.nn _ hx)).trans
      ((ratios h hx hz a).2.trans (mul_le_of_le_one_left (h.nn _ hz) (sub_le_self _ hx.1)))

theorem Stationary.small (s : Stationary w μ R) (hw : 0 < w) (hw' : w < 1) (p : 0 < μ) :
    Integrable (smallTest w R) dx ∧ (∫ x, smallTest w R x ∂dx) ≤ μ := by
  obtain ⟨x,hx,k⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) s.adm.cont
  have a : 0 < R x := (positiveRadius s.adm s.pos (1/2) (by constructor <;> norm_num)).trans_le
    (k (show (1/2:ℝ) ∈ unitH by constructor <;> norm_num))
  obtain ⟨i,j⟩ := s.tested oneAd
  have e : smallTest w R ≤ᵐ[dx] fun z => (R x)⁻¹ * testedField w R (fun _ => 1) z := by
    filter_upwards [openAE] with z hz
    rw [le_inv_mul_iff₀ a]
    unfold smallTest testedField
    rw [←mul_assoc,mul_comm (R x),mul_one]
    exact mul_le_mul_of_nonneg_right (tentLower s.adm hx (Ioo_subset_Icc_self hz))
      (fieldPositive hw hw' hz _).le
  have ii : Integrable (smallTest w R) dx := by
    apply (i.const_mul (R x)⁻¹).mono' (smallMeas w s.adm)
    filter_upwards [e,smallPos hw hw' R] with z hz q
    rwa [Real.norm_eq_abs,abs_of_nonneg q]
  have u : pairing R (fun _ => 1) ≤ R x := by
    have g := (pairInt s.adm.cont oneAd.cont)
    have b := oneDx.const_mul (R x)
    have v : ∀ᵐ z ∂dx, R z*1 ≤ R x*1 := closedAE.mono (fun _ hz => by simpa using k hz)
    have d := integral_mono_ae g b v
    rwa [integral_const_mul,dxOne,mul_one] at d
  refine ⟨ii,(integral_mono_ae ii (i.const_mul (R x)⁻¹) e).trans ?_⟩
  rw [integral_const_mul,inv_mul_le_iff₀ a,mul_comm (R x)]
  exact j.trans (mul_le_mul_of_nonneg_left u p.le)

theorem smallZero (hw : 0 < w) (hw' : w < 1) (z : EqOn R (fun _ => 0) unitH)
    (i : Integrable (smallTest w R) dx) : False := by
  have b : (0:ℝ) < 1/2 := by norm_num
  have h : IntegrableOn (smallTest w R) (Ioo (0:ℝ) (1/2)) :=
    (show IntegrableOn (smallTest w R) inside volume from i).mono_set (Ioo_subset_Ioo le_rfl (by norm_num : (1:ℝ)/2 ≤ 1))
  have k : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo (0:ℝ) (1/2)) := by
    apply Integrable.mono' (Integrable.const_mul h w⁻¹) (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1/2))] with x hx
    have a := hx.1
    have j : x ≤ 1-x := by linarith [hx.2]
    have m : 0 < 1-x := a.trans_le j
    have g := sub_pos.mpr hw'
    have y : x ∈ unitH := ⟨a.le,by linarith⟩
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a),le_inv_mul_iff₀ hw]
    unfold smallTest fieldAt
    rw [min_eq_left j,z y]
    dsimp
    rw [mul_add]
    apply le_add_of_le_of_nonneg
    · unfold pull
      rw [zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq a.le]
      exact le_of_eq (by field_simp)
    · unfold pull; positivity
  have j := (intervalIntegrable_iff_integrableOn_Icc_of_le b.le).mpr
    ((integrableOn_Icc_iff_integrableOn_Ioo).mpr k)
  have d := (intervalIntegrable_inv_iff.mp j).resolve_left b.ne
  rw [uIcc_of_le b.le] at d
  exact d (left_mem_Icc.mpr b.le)
#print axioms Stationary.small
#print axioms smallZero
end Gravity
