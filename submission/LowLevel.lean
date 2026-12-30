import StationaryClosed
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {R S F : ℝ → ℝ} {w μ θ : ℝ}

def LowConcavity (w θ : ℝ) : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ θ → ∀ F : ℝ → ℝ, Continuous F →
    (∀ x ∈ unitH, IsRadius w μ x (F x)) → ConcaveOn ℝ unitH F

theorem belowThreshold (s : Stationary w μ R) (a : Admissible F)
    (j : ∀ x ∈ unitH, IsRadius w μ x (F x)) : EqOn R F unitH := by
  let Q := fun x => R x * (fieldAt w x (R x)-μ)
  let G := fun x => Q x*(F x-R x)
  have p (x : ℝ) (hx : x ∈ inside) (e : R x ≠ F x) : 0 < G x := by
    have r := positiveRadius s.adm s.pos x hx
    have k := (j x (Ioo_subset_Icc_self hx)).2.2 _ r
    unfold G Q
    rcases lt_or_gt_of_ne e with z|z
    · exact mul_pos (mul_pos r (sub_pos.mpr (k.1.mp z))) (sub_pos.mpr z)
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg r (sub_neg.mpr (k.2.mp z)))
        (sub_neg.mpr z)
  have nn : 0 ≤ᵐ[dx] G := by
    filter_upwards [openAE] with x hx
    rcases eq_or_ne (R x) (F x) with e|e
    · simp [G,e]
    · exact (p x hx e).le
  have t (B : ℝ → ℝ) (c : Admissible B) : Integrable (fun x => Q x*B x) dx := by
    rw [dxUnit]
    exact s.variational.int.mul_continuousOn c.cont isCompact_Icc
  have e : G = (fun x => Q x*F x) - (fun x => Q x*R x) := by
    funext x; simp [G,mul_sub]
  have i : Integrable G dx := e.symm ▸ (t F a).sub (t R s.adm)
  have z : (∫ x, G x ∂dx) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae nn)
    rw [e]
    simp only [Pi.sub_apply]
    rw [integral_sub (t F a) (t R s.adm),dxUnit]
    have g : dualVal Q F ≤ 0 := s.variational.test _ a.cont a.conc a.nn
    change dualVal Q F - dualVal Q R ≤ 0
    rw [show dualVal Q R = 0 from s.variational.orth,sub_zero]
    exact g
  have g := (integral_eq_zero_iff_of_nonneg_ae nn i).mp z
  have u : R =ᵐ[dx] F := by
    filter_upwards [g,openAE] with x ex hx
    exact Classical.byContradiction (fun ne => (p x hx ne).ne' ex)
  rw [dxUnit] at u
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one u s.adm.cont a.cont

theorem lowUnique (hw : 0 < w) (hw' : w < 1) (h : LowConcavity w θ)
    (p : 0 < μ) (e : μ ≤ θ) (r : Stationary w μ R) (s : Stationary w μ S) : EqOn R S unitH := by
  obtain ⟨F,c,k⟩ := family hw hw' p
  have u : Continuous (F μ) := c.comp (continuous_const.prodMk continuous_id)
  have f : Admissible (F μ) := ⟨u.continuousOn,h μ p e (F μ) u (k μ le_rfl),
    fun x hx => (k μ le_rfl x hx).1⟩
  exact (belowThreshold r f (k μ le_rfl)).trans (belowThreshold s f (k μ le_rfl)).symm
#print axioms lowUnique
end Gravity
