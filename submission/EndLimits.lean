import SubRadius
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {G : ℝ → ℝ} {f : ℕ → ℝ → ℝ}

structure InteriorLimit (G : ℝ → ℝ) : Prop where
  nn : ∀ x ∈ inside, 0 ≤ G x
  conc : ConcaveOn ℝ inside G
  first : AntitoneOn (fun x => G x / x) inside
  last : MonotoneOn (fun x => G x / (1-x)) inside

theorem innerLimit (ad : ∀ n, Admissible (f n))
    (lim : ∀ x ∈ inside, Tendsto (fun n => f n x) atTop (𝓝 (G x))) : InteriorLimit G := by
  have q (x y : ℝ) (hx : x ∈ inside) (hy : y ∈ inside) (e : x ≤ y) (n : ℕ) :=
    ratios (ad n) (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) e
  refine ⟨fun x hx => ge_of_tendsto (lim x hx) (Eventually.of_forall
    fun n => (ad n).nn x (Ioo_subset_Icc_self hx)),⟨convex_Ioo 0 1,?_⟩,?_,?_⟩
  · intro x hx y hy a b ha hb s
    have u := (convex_Ioo (𝕜:=ℝ) 0 1) hx hy ha hb s
    simp only [smul_eq_mul] at u ⊢
    apply le_of_tendsto_of_tendsto (((lim x hx).const_mul a).add ((lim y hy).const_mul b)) (lim _ u)
    exact Eventually.of_forall fun n => (ad n).conc.2 (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) ha hb s
  · intro x hx y hy e
    rw [div_le_div_iff₀ hy.1 hx.1]
    have c := le_of_tendsto_of_tendsto ((lim y hy).const_mul x) ((lim x hx).const_mul y)
      (Eventually.of_forall fun n => (q x y hx hy e n).1)
    linarith
  · intro x hx y hy e
    rw [div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]
    have c := le_of_tendsto_of_tendsto ((lim x hx).const_mul (1-y)) ((lim y hy).const_mul (1-x))
      (Eventually.of_forall fun n => (q x y hx hy e n).2)
    linarith

theorem continuousExtension (h : InteriorLimit G) :
    ∃ R : ℝ → ℝ, ContinuousOn R unitH ∧ EqOn R G inside := by
  let u := fun x : ℝ => G x/(1-x)
  let v := fun x : ℝ => G x/x
  let a := sInf (u '' inside)
  let b := sInf (v '' inside)
  have l : Tendsto u (𝓝[>] 0) (𝓝 a) := h.last.tendsto_nhdsWithin_Ioo_right
    (nonempty_Ioo.mpr zero_lt_one) ⟨0,by
      rintro _ ⟨x,hx,rfl⟩
      exact div_nonneg (h.nn x hx) (sub_nonneg.mpr hx.2.le)⟩
  have r : Tendsto v (𝓝[<] 1) (𝓝 b) := h.first.tendsto_nhdsWithin_Ioo_left
    (nonempty_Ioo.mpr zero_lt_one) ⟨0,by
      rintro _ ⟨x,hx,rfl⟩
      exact div_nonneg (h.nn x hx) hx.1.le⟩
  let R := fun x : ℝ => if x=0 then a else if x=1 then b else G x
  have e : EqOn R G inside := by
    intro x hx
    simp [R,hx.1.ne',hx.2.ne]
  have t : ContinuousOn R inside := (h.conc.continuousOn isOpen_Ioo).congr e
  have c0 : ContinuousWithinAt R (Ioi 0) 0 := by
    have z := l.mul ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_sub 1)
    change Tendsto R (𝓝[>] 0) (𝓝 (R 0))
    rw [show R 0 = a*(1-0) by simp [R]]
    apply z.congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α:=ℝ))] with x hx
    exact (div_mul_cancel₀ _ (sub_pos.mpr hx.2).ne').trans (e hx).symm
  have c1 : ContinuousWithinAt R (Iio 1) 1 := by
    have z := r.mul (show Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds)
    change Tendsto R (𝓝[<] 1) (𝓝 (R 1))
    rw [show R 1 = b*1 by simp [R]]
    apply z.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α:=ℝ))] with x hx
    exact (div_mul_cancel₀ _ hx.1.ne').trans (e hx).symm
  refine ⟨R,?_,e⟩
  intro x hx
  rcases hx.1.eq_or_lt with z|z
  · subst x
    exact c0.insert.mono (fun y hy => hy.1.eq_or_lt.imp Eq.symm id)
  rcases hx.2.eq_or_lt with j|j
  · subst x
    exact c1.insert.mono (fun y hy => hy.2.eq_or_lt)
  exact (t.continuousAt (isOpen_Ioo.mem_nhds ⟨z,j⟩)).continuousWithinAt
#print axioms continuousExtension
end Gravity
