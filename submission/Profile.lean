import Volume
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

variable {R : ℝ → ℝ} {μ : ℝ}

theorem chord (hw : 0 < w) (hw' : w < 1) (cf : ContinuousOn R (Icc 0 1))
    (hp : ∀ x ∈ Ioo 0 1, 0 < R x)
    (k : ∀ x ∈ Ioo 0 1, fieldAt w x (R x) = μ) (m : μ ≤ 1)
    {a b y z : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (e : y < z)
    (ha : 0 < a) (hb : 0 < b) (s : a+b = 1) : a*R y+b*R z < R (a*y+b*z) := by
  let t := (R z-R y)/(z-y)
  let c := R y-t*y
  have f : t*y+c = R y := by unfold c; ring
  have g : t*z+c = R z := by
    have o : t*(z-y)=R z-R y := div_mul_cancel₀ _ (sub_ne_zero.mpr e.ne')
    unfold c
    linarith
  have j : t*(a*y+b*z)+c = a*R y+b*R z := by
    calc
      _ = a*(t*y+c)+b*(t*z+c) := by linarith [congrArg (fun x => x*c) s]
      _ = _ := by rw [f,g]
  rw [←j]
  exact strictInside hw hw' hy.1 hz.2 (cf.mono (Icc_subset_Icc hy.1 hz.2))
    (fun u p => hp u (Ioo_subset_Ioo hy.1 hz.2 p))
    (fun u p => k u (Ioo_subset_Ioo hy.1 hz.2 p)) m f.le g.le
    (by nlinarith [congrArg (fun v => v*y) s]) (by nlinarith [congrArg (fun v => v*z) s])

theorem concaveLevel (hw : 0 < w) (hw' : w < 1) (cf : ContinuousOn R (Icc 0 1))
    (hp : ∀ x ∈ Ioo 0 1, 0 < R x)
    (k : ∀ x ∈ Ioo 0 1, fieldAt w x (R x) = μ)
    (vol : 17/54 ≤ ∫ x in (0:ℝ)..1, R x ^ 2) : StrictConcaveOn ℝ (Icc 0 1) R := by
  refine ⟨convex_Icc _ _,?_⟩
  intro y hy z hz e a b ha hb s
  simp only [smul_eq_mul]
  have m := big hw hw' cf k vol
  rcases lt_or_gt_of_ne e with lt|gt
  · exact chord hw hw' cf hp k m hy hz lt ha hb s
  rw [add_comm,add_comm (a*y)]
  exact chord hw hw' cf hp k m hz hy gt hb ha ((add_comm _ _).trans s)
#print axioms concaveLevel

end Gravity

