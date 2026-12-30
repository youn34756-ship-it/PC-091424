import Face
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
open Set MeasureTheory Real
open scoped Interval
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {Q R : ℝ → ℝ} {w μ a b c s β : ℝ}

theorem affineClosed (cr : ContinuousOn R unitH) (a0 : 0 ≤ a) (b1 : b ≤ 1)
    (ab : a < b) {t d : ℝ} (e : ∀ x ∈ Ioo a b, R x = t*x+d) :
    ∀ x ∈ Icc a b, R x = t*x+d := by
  have u := (cr.mono (Icc_subset_Icc a0 b1)).sub
    (show ContinuousOn (fun z => t*z+d) (Icc a b) by fun_prop)
  have h := u.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=(0:ℝ)))
  have j : closure (Ioo a b) ⊆ _ :=
    h.closure_subset_iff.mpr (fun z hz => ⟨Ioo_subset_Icc_self hz,sub_eq_zero.mpr (e z hz)⟩)
  rw [closure_Ioo ab.ne] at j
  exact fun _ hx => sub_eq_zero.mp (j hx).2

theorem coneEq {z : ℝ} (hz : 0 < z) (hs : 0 < s) :
    s*z*pull z (s*z) = (s / (√(1+s^2))^3)*z⁻¹ := by
  unfold pull
  rw [show z^2+(s*z)^2=z^2*(1+s^2) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hz.le]
  field_simp

theorem noCone (h : IntegrableOn Q unitH) (cr : ContinuousOn R unitH)
    (src : ∀ x ∈ Ioo (0:ℝ) 1, Q x = R x*(fieldAt w x (R x)-μ))
    (a0 : 0 ≤ a) (b1 : b ≤ 1) (ab : a < b) (hc : c = a ∨ c = b)
    (hs : 0 < s) (hb : 0 < β) (line : ∀ z ∈ Ioo a b, R z = s*|z-c|)
    (pole : ∀ z ∈ Ioo a b, β*pull |z-c| (R z) ≤ fieldAt w z (R z)) : False := by
  let C := β*(s / (√(1+s^2))^3)
  have pos : 0 < C := by unfold C; positivity
  have sub : Ioo a b ⊆ unitH := Ioo_subset_Icc_self.trans (Icc_subset_Icc a0 b1)
  have u : Integrable R (volume.restrict (Ioo a b)) :=
    cr.integrableOn_Icc.mono_set sub
  have v : Integrable Q (volume.restrict (Ioo a b)) := h.mono_set sub
  have g := (v.add (u.const_mul μ)).const_mul C⁻¹
  have k : IntegrableOn (fun x => (x-c)⁻¹) (Ioo a b) := by
    apply Integrable.mono' g (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioo a b) from measurableSet_Ioo)]
      with z hz
    have hp : 0 < |z-c| := abs_pos.mpr (sub_ne_zero.mpr (by
      rcases hc with rfl|rfl
      · exact hz.1.ne'
      · exact hz.2.ne))
    have r := line z hz
    have t : 0 < R z := r.symm ▸ mul_pos hs hp
    have q : C*|z-c|⁻¹ ≤ R z * fieldAt w z (R z) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (pole z hz) t.le)
      rw [r,← mul_assoc, mul_comm (s*|z-c|) β,mul_assoc β (s*|z-c|),coneEq hp hs]
      exact le_of_eq (by unfold C; ring)
    simp only [Real.norm_eq_abs,abs_inv,Pi.add_apply]
    rw [le_inv_mul_iff₀ pos,src z (Ioo_subset_Ioo a0 b1 hz)]
    linarith
  have j : IntervalIntegrable (fun x => (x-c)⁻¹) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ab.le).mpr
      ((integrableOn_Icc_iff_integrableOn_Ioo).mpr k)
  have n := (intervalIntegrable_sub_inv_iff.mp j).resolve_left ab.ne
  rw [uIcc_of_le ab.le] at n
  rcases hc with rfl|rfl
  · exact n (left_mem_Icc.mpr ab.le)
  · exact n (right_mem_Icc.mpr ab.le)
#print axioms noCone
end Gravity
