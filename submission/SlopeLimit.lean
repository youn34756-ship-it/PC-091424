import TrialBound
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {R S : ℝ → ℝ} {w ε : ℝ}

def BestRadius (w : ℝ) (R : ℝ → ℝ) := ∀ S : ℝ → ℝ,
  Admissible S → size S = size R → attraction w S ≤ attraction w R

theorem slopeUpper (hw : 0 < w) (hw' : w < 1) (h : Admissible R) (k : Admissible S)
    (v : 0 < size R) (e : 0 < ε) (opt : BestRadius w R) :
    Integrable (slopeTest w R S ε) dx ∧
    (∫ x, slopeTest w R S ε x ∂dx) ≤ factor R S ε * radialTotal w (trial R S ε) := by
  have a := trialAd h k e.le
  have f := lossInt w h.cont
  have g := lossInt w a.cont
  have t := loadInt hw hw' a.cont
  have i : Integrable (fun x => loss w R x-loss w (trial R S ε) x) dx := f.sub g
  have j : Integrable (majorTest w R S ε) dx := (i.const_mul ε⁻¹).add (t.const_mul _)
  have l : slopeTest w R S ε ≤ᵐ[dx] majorTest w R S ε :=
    openAE.mono fun _ hx => compareTrial hw hw' hx h k v e
  have p : Integrable (slopeTest w R S ε) dx := by
    apply j.mono' (slopeMeas h k e.le w)
    filter_upwards [l,slopePos hw hw' h k ε] with x hx hx'
    rwa [Real.norm_eq_abs,abs_of_nonneg hx']
  refine ⟨p,(integral_mono_ae p j l).trans ?_⟩
  have b := opt _ a (trialVol h k v e.le)
  unfold attraction at b
  unfold majorTest radialTotal
  rw [integral_add (i.const_mul _) (t.const_mul _),integral_const_mul,integral_const_mul,integral_sub f g]
  exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr e.le) (by linarith))

theorem slopeLimit (hw : 0 < w) (hw' : w < 1) (h : Admissible R) (k : Admissible S)
    (v : 0 < size R) (opt : BestRadius w R) :
    Integrable (slopeTest w R S 0) dx ∧
    (∫ x, slopeTest w R S 0 x ∂dx) ≤ multiplier w R * pairing R S := by
  have j (n : ℕ) := slopeUpper hw hw' h k v (stepPos n) opt
  refine fatouBound (u:=fun n => factor R S (step n)*radialTotal w (trial R S (step n)))
    (fun n => (j n).1) (slopeMeas h k le_rfl w)
    (fun n => slopePos hw hw' h k _) (slopePos hw hw' h k _) ?_ (fun n => (j n).2) ?_
  · filter_upwards [openAE] with x hx
    have g := ((curveContinuous x w (positiveRadius h v x hx)).tendsto.comp
      (enlargeLimit R S x)).const_mul (R x*S x)
    simpa [Function.comp_def,slopeTest,enlarged] using g
  · have t : Tendsto (fun n => factor R S (step n)) atTop (𝓝 (pairing R S / size R)) := by
      have a := ((stepLimit.mul_const (size S)).const_add (2*pairing R S)).div_const (2*size R)
      have e : (2*pairing R S+0*size S)/(2*size R) = pairing R S / size R := by
        field_simp
        ring
      rw [e] at a
      exact a
    convert t.mul (loadLimit hw hw' h k v) using 2
    unfold multiplier
    ring
#print axioms slopeLimit
end Gravity
