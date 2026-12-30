import FatouBound
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {R S : ℝ → ℝ} {t ε : ℝ}

structure Admissible (R : ℝ → ℝ) : Prop where
  cont : ContinuousOn R unitH
  conc : ConcaveOn ℝ unitH R
  nn : ∀ x ∈ unitH, 0 ≤ R x

def enlarged (R S : ℝ → ℝ) (ε x : ℝ) := R x+ε*S x
def scaled (R : ℝ → ℝ) (t x : ℝ) := t*R x
def pairing (R S : ℝ → ℝ) := ∫ x, R x*S x ∂dx

theorem openAE : ∀ᵐ x ∂dx, x ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo

theorem closedAE : ∀ᵐ x ∂dx, x ∈ unitH := openAE.mono (fun _ h => Ioo_subset_Icc_self h)

theorem dxUnit : dx = volume.restrict unitH := Measure.restrict_congr_set Ioo_ae_eq_Icc

theorem Admissible.scaling (h : Admissible R) (e : 0 ≤ t) : Admissible (scaled R t) :=
  ⟨continuousOn_const.mul h.cont,h.conc.smul e,fun x hx => mul_nonneg e (h.nn x hx)⟩

theorem Admissible.expand (h : Admissible R) (k : Admissible S) (e : 0 ≤ ε) :
    Admissible (enlarged R S ε) :=
  ⟨h.cont.add (k.scaling e).cont,h.conc.add (k.scaling e).conc,
    fun x hx => add_nonneg (h.nn x hx) ((k.scaling e).nn x hx)⟩

theorem sizeDx (R : ℝ → ℝ) : size R = ∫ x, (R x)^2 ∂dx := by
  unfold size dx
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

theorem Admissible.sizeNN (_h : Admissible R) : 0 ≤ size R := by
  rw [sizeDx]
  exact integral_nonneg (fun x => sq_nonneg _)

theorem Admissible.pairNN (h : Admissible R) (k : Admissible S) : 0 ≤ pairing R S :=
  integral_nonneg_of_ae (closedAE.mono fun x hx => mul_nonneg (h.nn x hx) (k.nn x hx))

theorem pairInt (h : ContinuousOn R unitH) (k : ContinuousOn S unitH) :
    Integrable (fun x => R x*S x) dx := by
  rw [dxUnit]
  exact (h.mul k).integrableOn_Icc

theorem sizeScaled (R : ℝ → ℝ) (t : ℝ) : size (scaled R t) = t^2*size R := by
  simp only [sizeDx,scaled,mul_pow,integral_const_mul]

theorem sizeExpanded (h : Admissible R) (k : Admissible S) (ε : ℝ) :
    size (enlarged R S ε) = size R + ε*(2*pairing R S+ε*size S) := by
  rw [sizeDx,sizeDx,sizeDx]
  have eq : (fun x => enlarged R S ε x ^2) =
      fun x => R x ^2 + ((2*ε)*(R x*S x) + ε^2*(S x)^2) := by
    funext x; unfold enlarged; ring
  have f := (pairInt h.cont k.cont).const_mul (2*ε)
  have g := (squareInt k.cont).const_mul (ε^2)
  have t : Integrable (fun x => (2*ε)*(R x*S x) + ε^2*(S x)^2) dx := f.add g
  rw [eq,integral_add (squareInt h.cont) t,integral_add f g,integral_const_mul,
    integral_const_mul]
  unfold pairing
  ring

theorem expandLe (h : Admissible R) (k : Admissible S) (e : 0 ≤ ε) :
    size R ≤ size (enlarged R S ε) := by
  rw [sizeExpanded h k]
  have := h.pairNN k
  have := k.sizeNN
  exact le_add_of_nonneg_right (by positivity)

theorem positiveRadius (h : Admissible R) (v : 0 < size R) :
    ∀ x ∈ Ioo (0:ℝ) 1, 0 < R x := by
  intro x hx
  by_contra! bad
  have van (z : ℝ) (hz : z ∈ unitH) : R z = 0 := by
    apply le_antisymm _ (h.nn z hz)
    have o : (0:ℝ) ∈ unitH := left_mem_Icc.mpr zero_le_one
    have i : (1:ℝ) ∈ unitH := right_mem_Icc.mpr zero_le_one
    rcases lt_trichotomy z x with a|a|a
    · have j := h.conc.slope_anti_adjacent hz i a hx.2
      have q := (div_nonneg (sub_nonneg.mpr (bad.trans (h.nn 1 i))) (sub_nonneg.mpr hx.2.le)).trans j
      rw [le_div_iff₀ (sub_pos.mpr a),zero_mul] at q
      linarith
    · rwa [a]
    · have j := h.conc.slope_anti_adjacent o hz hx.1 a
      have q := j.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bad.trans (h.nn 0 o))) (sub_nonneg.mpr hx.1.le))
      rw [div_le_iff₀ (sub_pos.mpr a),zero_mul] at q
      linarith
  rw [sizeDx] at v
  exact v.ne' (integral_eq_zero_of_ae (closedAE.mono fun z hz => by simp [van z hz]))

#print axioms positiveRadius
end Gravity
