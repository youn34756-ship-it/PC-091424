import BrunnPlane
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {A B : Set Body} {a b x y z u v w V : ℝ} {R S : ℝ → ℝ}

structure Solid (A : Set Body) : Prop where
  compact : IsCompact A
  convex : Convex ℝ A
  slab : ∀ p ∈ A, p.1 ∈ unitH
  bottom : ((0:ℝ), (0:Plane)) ∈ A
  top : ((1:ℝ), (0:Plane)) ∈ A

theorem Solid.axis (h : Solid A) (hz : z ∈ unitH) : (z,(0:Plane)) ∈ A := by
  have k := h.convex h.bottom h.top (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel 1 z)
  simpa [Prod.smul_mk] using k

def equivRadius (A : Set Body) (z : ℝ) := √(volume.real (sectionAt A z))/√π

theorem equivNN (A : Set Body) (z : ℝ) : 0 ≤ equivRadius A z := by
  unfold equivRadius;positivity

theorem equivArea (A : Set Body) (z : ℝ) : π*(equivRadius A z)^2 = volume.real (sectionAt A z) := by
  rw [equivRadius,div_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt measureReal_nonneg]
  field_simp

theorem Solid.concave (h : Solid A) : ConcaveOn ℝ unitH (equivRadius A) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb s
  have mix : Mixes (sectionAt A x) (sectionAt A y) (sectionAt A (a*x+b*y)) a b :=
    fun p hp q hq => h.convex (show (x,p) ∈ A from hp) (show (y,q) ∈ A from hq) ha hb s
  have v := brunnPlane (sectionCompact h.compact _) (sectionConvex h.convex _) ⟨0,h.axis hx⟩
    (sectionCompact h.compact _) (sectionConvex h.convex _) ⟨0,h.axis hy⟩
    (sectionCompact h.compact _) (sectionConvex h.convex _) mix ha hb
  simp only [smul_eq_mul,equivRadius,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right v (by positivity)

theorem Solid.interiorRadius (h : Solid A) : InteriorLimit (equivRadius A) := by
  have c := h.concave
  refine ⟨fun x _ => equivNN A x,c.subset Ioo_subset_Icc_self (convex_Ioo _ _),?_,?_⟩
  · intro x hx y hy e
    rcases e.eq_or_lt with f|f
    · rw [f]
    have i := c.slope_anti_adjacent (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hy) hx.1 f
    rw [div_le_div_iff₀ (sub_pos.mpr f) (sub_pos.mpr hx.1)] at i
    rw [div_le_div_iff₀ hy.1 hx.1]
    linarith [mul_nonneg (sub_nonneg.mpr f.le) (equivNN A 0)]
  intro x hx y hy e
  rcases e.eq_or_lt with f|f
  · rw [f]
  have i := c.slope_anti_adjacent (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr zero_le_one) f hy.2
  rw [div_le_div_iff₀ (sub_pos.mpr hy.2) (sub_pos.mpr f)] at i
  rw [div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]
  linarith [mul_nonneg (sub_nonneg.mpr f.le) (equivNN A 1)]

theorem Solid.sectionEmpty (h : Solid A) (hx : x ∉ unitH) : sectionAt A x = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun y hy => hx (h.slab (x,y) hy)

theorem Solid.volumeByArea (h : Solid A)
    (e : ∀ x ∈ inside, π*R x^2 = volume.real (sectionAt A x)) :
    volume.real A = π*size R := by
  rw [(sectionsVolume h.compact.measurableSet h.compact.measure_lt_top.ne).2,sizeDx,
    ←integral_const_mul]
  have i : (∫ x in unitH, volume.real (sectionAt A x)) = ∫ x, volume.real (sectionAt A x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [h.sectionEmpty hx]
  rw [←i,←dxUnit]
  exact integral_congr_ae (openAE.mono fun x hx => (e x hx).symm)

theorem Solid.radius (h : Solid A) :
    ∃ R : ℝ → ℝ, Admissible R ∧ volume.real A = π*size R ∧
      ∀ z ∈ inside, π*R z^2 = volume.real (sectionAt A z) := by
  obtain ⟨R,c,e⟩ := continuousExtension h.interiorRadius
  have j : ∀ z ∈ inside, π*R z^2 = volume.real (sectionAt A z) :=
    fun z hz => by rw [e hz,equivArea]
  exact ⟨R,extendAdmissible h.interiorRadius c e,h.volumeByArea j,j⟩
#print axioms Solid.radius
end Gravity
