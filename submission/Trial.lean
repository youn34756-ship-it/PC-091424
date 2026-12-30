import RadialLoad
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {R S : ℝ → ℝ} {w ε : ℝ}

def trial (R S : ℝ → ℝ) (ε : ℝ) :=
  scaled (enlarged R S ε) (√(size R / size (enlarged R S ε)))

def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem stepPos (n : ℕ) : 0 < step n := by unfold step; positivity
theorem stepLimit : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem trialAd (h : Admissible R) (k : Admissible S) (e : 0 ≤ ε) :
    Admissible (trial R S ε) := (h.expand k e).scaling (Real.sqrt_nonneg _)

theorem trialVol (h : Admissible R) (k : Admissible S) (v : 0 < size R) (e : 0 ≤ ε) :
    size (trial R S ε) = size R := by
  have b := v.trans_le (expandLe h k e)
  unfold trial
  rw [sizeScaled,sq_sqrt (div_nonneg v.le b.le),div_mul_cancel₀ _ b.ne']

theorem enlargeLimit (R S : ℝ → ℝ) (x : ℝ) :
    Tendsto (fun n => enlarged R S (step n) x) atTop (𝓝 (R x)) := by
  simpa [enlarged] using (tendsto_const_nhds (x:=R x) (f:=atTop (α:=ℕ))).add
    (stepLimit.mul_const (S x))

theorem trialLimit (h : Admissible R) (k : Admissible S) (v : 0 < size R) (x : ℝ) :
    Tendsto (fun n => trial R S (step n) x) atTop (𝓝 (R x)) := by
  have a : Tendsto (fun n => size (enlarged R S (step n))) atTop (𝓝 (size R)) := by
    simp_rw [sizeExpanded h k]
    simpa using (stepLimit.mul ((stepLimit.mul_const (size S)).const_add (2*pairing R S))).const_add (size R)
  have t : Tendsto (fun n => √(size R/size (enlarged R S (step n)))) atTop (𝓝 1) := by
    simpa [div_self v.ne'] using ((tendsto_const_nhds (x:=size R)).div a v.ne').sqrt
  simpa [trial,scaled] using t.mul (enlargeLimit R S x)

theorem loadLimit (hw : 0 < w) (hw' : w < 1) (h : Admissible R) (k : Admissible S) (v : 0 < size R) :
    Tendsto (fun n => radialTotal w (trial R S (step n))) atTop (𝓝 (radialTotal w R)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => loadMeas (trialAd h k (stepPos n).le).cont w) oneDx
    (fun n => openAE.mono fun _ hx => loadBound hw hw' hx (trial R S (step n)))
  filter_upwards [openAE] with x hx
  have j := trialLimit h k v x
  exact (j.pow 2).mul ((curveContinuous x w (positiveRadius h v x hx)).tendsto.comp j)
#print axioms loadLimit
end Gravity
