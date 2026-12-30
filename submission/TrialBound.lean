import Trial
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2400000
variable {R S : ℝ → ℝ} {w ε x r t : ℝ}

def slopeTest (w : ℝ) (R S : ℝ → ℝ) (ε x : ℝ) :=
  (R x*S x)*fieldAt w x (enlarged R S ε x)
def factor (R S : ℝ → ℝ) (ε : ℝ) :=
  (2*pairing R S+ε*size S)/(2*size R)
def majorTest (w : ℝ) (R S : ℝ → ℝ) (ε x : ℝ) :=
  ε⁻¹*(loss w R x-loss w (trial R S ε) x)+factor R S ε*radialLoad w (trial R S ε) x

theorem supportBoth (hw : 0 < w) (hw' : w < 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    2*both w x r+fieldAt w x r*r^2 ≤ 2*both w x t+fieldAt w x r*t^2 := by
  rcases eq_or_ne r t with rfl|e
  · exact le_rfl
  · exact (strictBoth hw hw' hx hr ht e).le

theorem normalizedSquare (h : Admissible R) (k : Admissible S)
    (v : 0 < size R) (e : 0 < ε) (x : ℝ) :
    enlarged R S ε x ^ 2 = (1+2*ε*factor R S ε)*(trial R S ε x)^2 := by
  have b := v.trans_le (expandLe h k e.le)
  have q : 1+2*ε*factor R S ε = size (enlarged R S ε) / size R := by
    rw [sizeExpanded h k]
    unfold factor
    field_simp
  rw [q]
  unfold trial scaled
  rw [mul_pow,Real.sq_sqrt (div_nonneg v.le b.le)]
  field_simp

theorem compareTrial (hw : 0 < w) (hw' : w < 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (h : Admissible R) (k : Admissible S) (v : 0 < size R) (e : 0 < ε) :
    slopeTest w R S ε x ≤ majorTest w R S ε x := by
  have j := Ioo_subset_Icc_self hx
  have er := (h.expand k e.le).nn x j
  have tr := (trialAd h k e.le).nn x j
  have g := supportBoth hw hw' hx er (h.nn x j)
  have f := supportBoth hw hw' hx tr er
  have q : 2*ε*slopeTest w R S ε x ≤
      2*both w x (R x)-2*both w x (enlarged R S ε x) := by
    have eq : (enlarged R S ε x)^2 = (R x)^2+2*ε*(R x*S x)+ε^2*(S x)^2 := by
      unfold enlarged
      ring
    rw [eq] at g
    unfold slopeTest
    linarith [mul_nonneg (fieldPositive hw hw' hx (enlarged R S ε x)).le
      (mul_nonneg (sq_nonneg ε) (sq_nonneg (S x)))]
  rw [normalizedSquare h k v e] at f
  apply le_of_mul_le_mul_left _ e
  unfold majorTest loss radialLoad
  rw [mul_add,← mul_assoc, mul_inv_cancel₀ e.ne',one_mul]
  linarith

theorem slopeMeas (h : Admissible R) (k : Admissible S) (e : 0 ≤ ε) (w : ℝ) :
    AEStronglyMeasurable (slopeTest w R S ε) dx :=
  (((h.cont.mul k.cont).mono Ioo_subset_Icc_self).mul
    (fieldAlong (h.expand k e).cont w)).aestronglyMeasurable measurableSet_Ioo

theorem slopePos (hw : 0 < w) (hw' : w < 1) (h : Admissible R) (k : Admissible S) (ε : ℝ) :
    0 ≤ᵐ[dx] slopeTest w R S ε := by
  filter_upwards [openAE] with x hx
  have j := Ioo_subset_Icc_self hx
  exact mul_nonneg (mul_nonneg (h.nn x j) (k.nn x j)) (fieldPositive hw hw' hx _).le
#print axioms compareTrial
end Gravity
