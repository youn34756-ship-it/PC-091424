import TiltMoment
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}

variable {p q : Tilt} {l r : ℝ}
theorem cutIntegrable (hp : goodTilt p) (w m a b : ℝ) (n : ℕ) :
    Integrable (fun x => x^n*cutQ w m a b p x) dx := by
  obtain ⟨C,h⟩ := tiltBound hp (f:=rawQ w m) fun q hq x hx => rawSmooth w m hq hx
  apply momentInt (a:=C) (cutMeas _ _ _ _ _)
  intro x hx
  have k := h.self_of_nhds x hx
  unfold cutQ
  split
  · exact k
  rcases le_total 0 (rawQ w m p x) with i|i
  · rwa [max_eq_left i]
  rw [max_eq_right i,norm_zero]
  exact (norm_nonneg _).trans k

theorem momentChange (hp : goodTilt p) (w m a b : ℝ) (n : ℕ) :
    ∀ᶠ q in 𝓝 p, moment n (cutQ w m a b p) - moment n (cutQ w m a b q) =
      moment n (cutRate w m a b p q)*(q.2-p.2) +
      moment (n+1) (cutRate w m a b p q)*(q.2*q.1-p.2*p.1) := by
  obtain ⟨C,h⟩ := secBound hp w m a b
  obtain ⟨S,i,_,j⟩ := tiltBox hp
  filter_upwards [h,i] with q k e
  have g := j q e
  have u := momentInt (rateMeas w m a b p q) k
  unfold moment
  rw [←integral_sub (cutIntegrable hp w m a b n) (cutIntegrable g w m a b n),
    ←integral_mul_const,←integral_mul_const,
    ←integral_add ((u n).mul_const _) ((u (n+1)).mul_const _)]
  apply integral_congr_ae
  filter_upwards [closedAE] with x hx
  rw [←mul_sub,cutSub hp g hx]
  unfold tilted
  ring

structure Wings (w m a b : ℝ) (p : Tilt) (l r : ℝ) : Prop where
  valid : goodTilt p
  edges : 0 < l ∧ l < a ∧ a < b ∧ b < r ∧ r < 1
  neg : ∀ x ∈ inside, x < l ∨ r < x → rawQ w m p x < 0
  pos : ∀ x, l < x → x < r → x ≤ a ∨ b ≤ x → 0 < rawQ w m p x

theorem Wings.clear (h : Wings w m a b p l r) :
    ∀ᵐ x ∂dx, x ∈ Icc a b ∨ rawQ w m p x ≠ 0 := by
  filter_upwards [openAE,skipPoint l,skipPoint r] with x hx u v
  by_cases d : x ∈ Icc a b
  · exact Or.inl d
  right
  rcases lt_or_gt_of_ne u with k|k
  · exact (h.neg x hx (Or.inl k)).ne
  rcases lt_or_gt_of_ne v with i|i
  · exact (h.pos x k i (by by_contra! f;exact d ⟨f.1.le,f.2.le⟩)).ne'
  exact (h.neg x hx (Or.inr i)).ne

theorem Wings.diag (h : Wings w m a b p l r) (n : ℕ) :
    moment n (cutRate w m a b p p) = ∫ x in l..r, x^n*beltLoss w m (p.2*p.1) p.2 x := by
  obtain ⟨i,j,k,f,g⟩ := h.edges
  let B := fun x => x^n*beltLoss w m (p.2*p.1) p.2 x
  have e : (∫ x, (Ioo l r).indicator B x ∂dx) = ∫ x in l..r, B x := by
    rw [integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le (by linarith : l ≤ r),integral_Ioc_eq_integral_Ioo]
    unfold dx
    rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo i.le g.le)]
  rw [←e]
  apply integral_congr_ae
  filter_upwards [openAE,skipPoint l,skipPoint r] with x hx u v
  unfold cutRate
  rw [secDiag h.valid (Ioo_subset_Icc_self hx)]
  by_cases z : x ∈ Ioo l r
  · rw [Set.indicator_of_mem z]
    unfold B
    split
    · rw [one_mul]
    next d =>
      have w' := h.pos x z.1 z.2 (by by_contra! e;exact d ⟨e.1.le,e.2.le⟩)
      simp [clipScale,w']
  · have o : x < l ∨ r < x := by
      by_contra! e
      exact z ⟨e.1.lt_of_ne u.symm,e.2.lt_of_ne v⟩
    have t := h.neg x hx o
    have d : ¬(a ≤ x ∧ x ≤ b) := fun q => z ⟨j.trans_le q.1,q.2.trans_lt f⟩
    rw [Set.indicator_of_notMem z]
    simp [d,clipScale,not_lt.mpr t.le]
#print axioms momentChange
#print axioms Wings.diag
end Gravity
