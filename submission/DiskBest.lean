import DiskIntegral
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {A B : Set Body} {a b x y z u v w V : ℝ} {R S : ℝ → ℝ}

def sliceScore (w z : ℝ) (E : Set Plane) := ∫ p in E, fieldAt w z (rad p)

theorem sliceCont (w : ℝ) (h : x ∈ inside) :
    Continuous (fun p => fieldAt w x (rad p)) := (fieldContInner w h).comp radCont

theorem polarCost (hx : x ∈ inside) (hr : 0 ≤ z) (w : ℝ) :
    sliceScore w x (disk z) = (1-both w x z)*(2*π) := by
  have c (y : ℝ) (p : 0 < y) : cost y 0 = 1 := by
    simp [cost,Real.sqrt_sq p.le,p.ne']
  have d (r : ℝ) : HasDerivAt (fun t => w*(1-cost x t)+(1-w)*(1-cost (1-x) t))
      (r*fieldAt w x r) r := by
    apply (((costSlope hx.1 r).const_mul w).add
      ((costSlope (sub_pos.mpr hx.2) r).const_mul (1-w))).congr_deriv
    unfold fieldAt
    ring
  have k : IntervalIntegrable (fun r => r*fieldAt w x r) volume 0 z :=
    (continuous_id'.mul (fieldContInner w hx)).intervalIntegrable _ _
  unfold sliceScore
  rw [diskIntegral (fieldAt w x) hr,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r) k,
      c _ hx.1,c _ (sub_pos.mpr hx.2)]
  unfold both
  ring

theorem equalInt {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (i : Integrable f μ) (j : Integrable g μ) (k : f ≤ᵐ[μ] g)
    (e : (∫ x, f x ∂μ) = ∫ x, g x ∂μ) : f =ᵐ[μ] g := by
  have z : (∫ x, (g-f) x ∂μ) = 0 := by
    simp only [Pi.sub_apply,integral_sub j i,e,sub_self]
  have h := (integral_eq_zero_iff_of_nonneg_ae (k.mono fun _ h => sub_nonneg.mpr h)
    (j.sub i)).mp z
  exact h.mono fun _ q => (sub_eq_zero.mp q).symm

theorem diskBest {E : Set Plane} (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside)
    (hr : 0 ≤ z) (c : IsCompact E) (h : volume.real E = π*z^2) :
    sliceScore w x E ≤ sliceScore w x (disk z) ∧
    (sliceScore w x E = sliceScore w x (disk z) → E ≤ᵐ[volume] disk z) := by
  let t := fieldAt w x z
  let f := fun p => fieldAt w x (rad p)-t
  have b (A : Set Plane) (k : IsCompact A) :
      Integrable (A.indicator f) ∧ (∫ p, A.indicator f p) = sliceScore w x A-volume.real A*t := by
    have i := (sliceCont w hx).continuousOn.integrableOn_compact k (μ:=volume)
    have j : IntegrableOn (fun _ => t) A := integrableOn_const k.measure_lt_top.ne
    refine ⟨(i.sub j).integrable_indicator k.measurableSet,?_⟩
    rw [integral_indicator k.measurableSet]
    unfold f
    rw [integral_sub i j,setIntegral_const,smul_eq_mul]
    rfl
  obtain ⟨i,p⟩ := b E c
  obtain ⟨j,q⟩ := b _ (diskCompact z)
  have d (y : Plane) (hy : y ∉ disk z) : f y < 0 :=
    sub_neg.mpr (fieldAnti hw hw' hx.1 hx.2 hr (lt_of_not_ge hy))
  have k : E.indicator f ≤ᵐ[volume] (disk z).indicator f := by
    apply Eventually.of_forall
    intro y
    by_cases a : y ∈ disk z
    · rw [Set.indicator_of_mem a]
      by_cases l : y ∈ E
      · rw [Set.indicator_of_mem l]
      rw [Set.indicator_of_notMem l]
      apply sub_nonneg.mpr
      rcases (show rad y ≤ z from a).eq_or_lt with e|e
      · rw [e]
      exact (fieldAnti hw hw' hx.1 hx.2 (radNN _) e).le
    rw [Set.indicator_of_notMem a]
    by_cases l : y ∈ E
    · rw [Set.indicator_of_mem l];exact (d y a).le
    rw [Set.indicator_of_notMem l]
  rw [h] at p
  rw [diskArea hr] at q
  constructor
  · have g := integral_mono_ae i j k
    rwa [p,q,sub_le_sub_iff_right] at g
  intro e
  have u := equalInt i j k (by rw [p,q,e])
  filter_upwards [u] with y hy
  intro l
  by_contra m
  rw [Set.indicator_of_mem l,Set.indicator_of_notMem m] at hy
  exact (d y m).ne hy
#print axioms diskBest
#print axioms polarCost
end Gravity
