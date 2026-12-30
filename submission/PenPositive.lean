import PenExist
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {w μ : ℝ} {R S : ℝ → ℝ}

theorem vanishRadius (h : Admissible S) (e : size S = 0) :
    EqOn S (fun _ => 0) unitH := by
  rw [sizeDx] at e
  have k := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all dx (fun z => sq_nonneg (S z))) (squareInt h.cont)).mp e
  have z : S =ᵐ[dx] fun _ => 0 := by
    filter_upwards [k] with x hx
    exact sq_eq_zero_iff.mp hx
  rw [dxUnit] at z
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one z h.cont continuousOn_const

theorem penPositive (hw : 0 < w) (hw' : w < 1) (h : Admissible R) (v : 0 < size R)
    (k : Admissible S) (b : PenBest w (multiplier w R) S) : 0 < size S := by
  by_contra! t
  have e := le_antisymm t k.sizeNN
  have z := vanishRadius k e
  let f (x : ℝ) := 2*loss w S x - 2*loss w R x-radialLoad w R x
  have p (x : ℝ) (hx : x ∈ inside) : 0 < f x := by
    have r := positiveRadius h v x hx
    have u := strictBoth hw hw' hx r.le le_rfl r.ne'
    unfold f radialLoad loss
    rw [z (Ioo_subset_Icc_self hx)]
    dsimp only
    linarith
  have i := (lossInt w k.cont).const_mul (2:ℝ)
  have j := (lossInt w h.cont).const_mul (2:ℝ)
  have l := loadInt hw hw' h.cont
  have a : Integrable (fun x => 2*loss w S x-2*loss w R x) dx := i.sub j
  have fi : Integrable f dx := a.sub l
  have d : 0 < (∫ x, f x ∂dx) := by
    apply (integral_pos_iff_support_of_nonneg_ae (openAE.mono (fun x hx => (p x hx).le)) fi).mpr
    have sub : Ioo (0:ℝ) 1 ⊆ Function.support f := fun z hz => (p z hz).ne'
    refine lt_of_lt_of_le ?_ (measure_mono sub)
    rw [dx,Measure.restrict_apply_self,Real.volume_Ioo]
    simp
  unfold f at d
  rw [integral_sub a l,integral_sub i j,integral_const_mul,integral_const_mul] at d
  have y := b R h
  unfold score attraction multiplier at y
  rw [e,mul_zero,div_mul_cancel₀ _ v.ne'] at y
  unfold radialTotal at y
  linarith
#print axioms penPositive
end Gravity
