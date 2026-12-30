import Family
import OneBelt
import ConeTest
open Set MeasureTheory
noncomputable section
namespace Gravity
set_option maxHeartbeats 1600000
variable {w μ c : ℝ} {Q R D : ℝ → ℝ}

theorem tentNonnegative (h : ConeTest Q R) (hc : c ∈ unitH) : 0 ≤ potential Q c := by
  apply neg_nonneg.mpr
  apply h.test
  · unfold tent; fun_prop
  · refine ⟨convex_Icc 0 1,?_⟩
    intro x _ y _ a b ha hb e
    simp only [tent,smul_eq_mul]
    have k : a*min x c + b*min y c ≤ min (a*x+b*y) c := by
      apply le_min
      · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
      · linarith [mul_le_mul_of_nonneg_left (min_le_right x c) ha,
          mul_le_mul_of_nonneg_left (min_le_right y c) hb,congrArg (fun u => u*c) e]
    linarith
  · intro x hx
    exact sub_nonneg.mpr (le_min (mul_le_of_le_one_left hx.1 hc.2)
      (mul_le_of_le_one_right hc.1 hx.2))

theorem potentialEnd (Q : ℝ → ℝ) {c : ℝ} (e : c=0 ∨ c=1) : potential Q c = 0 := by
  have z : ∀ᵐ x ∂volume.restrict unitH, Q x * tent c x = 0 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet unitH from measurableSet_Icc)]
      with x hx
    rcases e with rfl|rfl
    · simp [tent,min_eq_right hx.1]
    · simp [tent,min_eq_left hx.2]
  unfold potential dualVal
  rw [integral_eq_zero_of_ae z,neg_zero]

structure GreenData (Q D : ℝ → ℝ) : Prop where
  cp : ContinuousOn (potential Q) unitH
  cd : ContinuousOn D unitH
  dp : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (potential Q) (D x) x
  dd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt D (Q x) x
  d0 : D 0 = 0
  d1 : D 1 = 0

theorem beltReduction (hw : 0 < w) (hw' : w < 1) (hm : 0 < μ)
    (caps : ∀ F : ℝ → ℝ, Continuous F → (∀ x ∈ unitH, IsRadius w μ x (F x)) → OuterCaps F)
    (cr : ContinuousOn R unitH) (h : ConcaveOn ℝ unitH R)
    (nn : ∀ z ∈ unitH, 0 ≤ R z) (rp : ∀ z ∈ Ioo (0:ℝ) 1, 0 < R z)
    (test : ConeTest Q R) (g : GreenData Q D)
    (src : ∀ x ∈ Ioo (0:ℝ) 1, Q x = R x*(fieldAt w x (R x)-μ)) :
    ∃ l r t a : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
      (∀ x ∈ Ioo l r, R x = t*x+a) ∧
      ∀ x ∈ Ioo (0:ℝ) l ∪ Ioo r 1, fieldAt w x (R x) = μ := by
  obtain ⟨F,f,j⟩ := family hw hw' hm
  have cf : Continuous (F μ) := f.comp (continuous_const.prodMk continuous_id)
  apply oneBelt (P:=potential Q) (D:=D) (caps (F μ) cf (j μ le_rfl)) cf.continuousOn cr h nn rp _ src
  refine ⟨⟨g.cp,g.cd,g.dp,g.dd,?_,?_⟩,potentialEnd Q (.inl rfl),potentialEnd Q (.inr rfl),
    g.d0,g.d1,(fun _ hx => tentNonnegative test hx),?_⟩
  · intro x hx q
    rw [src x hx] at q
    apply ((j μ le_rfl x (Ioo_subset_Icc_self hx)).2.2 _ (rp x hx)).1.mpr
    exact sub_pos.mp (pos_of_mul_pos_right q (rp x hx).le)
  · intro x hx q
    rw [src x hx] at q
    apply ((j μ le_rfl x (Ioo_subset_Icc_self hx)).2.2 _ (rp x hx)).2.mpr
    exact sub_neg.mp (neg_of_mul_neg_right q (rp x hx).le)
  · exact fun _ _ hl hr lr p => straight test cr h nn hl hr lr p
#print axioms beltReduction
end Gravity
