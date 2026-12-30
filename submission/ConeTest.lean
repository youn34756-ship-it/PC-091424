import FirstPeak
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Set MeasureTheory
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {Q R S : ℝ → ℝ} {l c δ : ℝ}

def dualVal (Q R : ℝ → ℝ) := ∫ z in unitH, Q z * R z
def potential (Q : ℝ → ℝ) (c : ℝ) := -dualVal Q (tent c)

structure ConeTest (Q R : ℝ → ℝ) : Prop where
  int : IntegrableOn Q unitH
  orth : dualVal Q R = 0
  test : ∀ S : ℝ → ℝ, ContinuousOn S unitH → ConcaveOn ℝ unitH S →
    (∀ x ∈ unitH, 0 ≤ S x) → dualVal Q S ≤ 0

theorem estimateVar (g : ConeTest Q R) (cr : ContinuousOn R unitH) (cs : ContinuousOn S unitH)
    (neg : dualVal Q S ≤ 0) (d : 0 < δ)
    (he : ∀ z ∈ unitH, |R z - S z - δ*tent c z| ≤ δ*(c-l)) :
    potential Q c ≤ (c-l)*(∫ z in unitH, |Q z|) := by
  have f : Integrable (fun z => Q z*R z) (volume.restrict unitH) :=
    g.int.mul_continuousOn cr isCompact_Icc
  have j : Integrable (fun z => Q z*S z) (volume.restrict unitH) :=
    g.int.mul_continuousOn cs isCompact_Icc
  have k : Integrable (fun z => Q z*tent c z) (volume.restrict unitH) :=
    g.int.mul_continuousOn (by unfold tent; fun_prop) isCompact_Icc
  have a : Integrable Q (volume.restrict unitH) := g.int
  have i := integral_mono_ae ((f.sub j).sub (k.const_mul δ))
    (a.abs.const_mul (δ*(c-l))) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet unitH from measurableSet_Icc)]
        with z hz
      simp only [Pi.sub_apply]
      have q := mul_le_mul_of_nonneg_right (he z hz) (abs_nonneg (Q z))
      rw [← abs_mul] at q
      exact le_trans (by apply le_of_eq; ring) ((le_abs_self _).trans q))
  simp only [Pi.sub_apply] at i
  rw [integral_sub (f.sub' j) (k.const_mul δ), integral_sub f j,integral_const_mul,integral_const_mul] at i
  have eq := g.orth
  unfold potential dualVal at *
  apply le_of_mul_le_mul_left _ d
  linarith

theorem noPeak (g : ConeTest Q R) (cr : ContinuousOn R unitH) (h : ConcaveOn ℝ unitH R)
    (nn : ∀ x ∈ unitH, 0 ≤ R x) {p : ℝ} (m : FirstPeak R p c) : potential Q c ≤ 0 := by
  by_contra! e
  let M := ∫ z in unitH, |Q z|
  have n : 0 ≤ M := integral_nonneg (fun z => abs_nonneg (Q z))
  have q : 0 < M+1 := by linarith
  obtain ⟨δ,l,d,hl,lc,s,k⟩ := peakNear h cr m (div_pos e q)
  have v := varCont cr hl m.mem p δ
  have a := estimateVar g cr v (g.test _ v (varConcave h hl m.mem m.top k)
    (varNonnegative h hl m.mem m.top k nn)) d (varError h hl m.mem lc d m.top k)
  change potential Q c ≤ (c-l)*M at a
  linarith [(lt_div_iff₀ q).mp s]

theorem straight (g : ConeTest Q R) (cr : ContinuousOn R unitH) (h : ConcaveOn ℝ unitH R)
    (nn : ∀ x ∈ unitH, 0 ≤ R x) {r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (lr : l < r)
    (pos : ∀ x ∈ Ioo l r, 0 < potential Q x) :
    ∃ t a : ℝ, ∀ z ∈ Ioo l r, R z = t*z+a := by
  rcases affineOrPeak h cr hl hr lr with a|⟨p,c,hc,m⟩
  · exact a
  exact False.elim ((pos c hc).not_ge (noPeak g cr h nn m))
#print axioms straight
end Gravity
