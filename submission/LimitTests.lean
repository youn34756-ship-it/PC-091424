import NoCollapse
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2400000
variable {R S : ℝ → ℝ} {w μ M x : ℝ} {f : ℕ → ℝ → ℝ} {m : ℕ → ℝ}

theorem fieldContInner (w : ℝ) (hx : x ∈ inside) : Continuous (fieldAt w x) := by
  have a := hx.1
  have b := sub_pos.mpr hx.2
  unfold fieldAt pull
  fun_prop (disch := intros; positivity)

theorem noCollapse (hw : 0 < w) (hw' : w < 1) (p : ∀ n, 0 < m n)
    (s : ∀ n, Stationary w (m n) (f n)) (ml : Tendsto m atTop (𝓝 μ))
    (a : Admissible R) (t : ∀ x ∈ inside, Tendsto (fun n => f n x) atTop (𝓝 (R x))) :
    0 < size R := by
  have k := fatouBound (f:=fun n => smallTest w (f n)) (u:=m)
    (fun n => ((s n).small hw hw' (p n)).1) (smallMeas w a)
    (fun n => smallPos hw hw' _) (smallPos hw hw' R)
    (by
      filter_upwards [openAE] with x hx
      exact (((fieldContInner w hx).tendsto _).comp (t x hx)).const_mul (min x (1-x)))
    (fun n => ((s n).small hw hw' (p n)).2) ml
  exact a.sizeNN.lt_of_ne (fun e => smallZero hw hw' (vanishRadius a e.symm) k.1)

theorem pairLimit (ad : ∀ n, Admissible (f n)) (p : 0 < M) (bd : ∀ n, size (f n) ≤ M)
    (k : Admissible S) (t : ∀ x ∈ inside, Tendsto (fun n => f n x) atTop (𝓝 (R x))) :
    Tendsto (fun n => pairing (f n) S) atTop (𝓝 (pairing R S)) := by
  have b : Integrable (fun x => √(32*M)*S x) dx := by
    rw [dxUnit]
    exact (continuousOn_const.mul k.cont).integrableOn_Icc
  apply tendsto_integral_of_dominated_convergence _
    (fun n => (pairInt (ad n).cont k.cont).aestronglyMeasurable) b _
    (openAE.mono (fun x hx => (t x hx).mul_const (S x)))
  intro n
  filter_upwards [closedAE] with x hx
  have g := k.nn x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ((ad n).nn x hx) g)]
  exact mul_le_mul_of_nonneg_right ((heightBound (ad n) hx).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (bd n) (by norm_num)))) g

theorem limitTest (hw : 0 < w) (hw' : w < 1)
    (s : ∀ n, Stationary w (m n) (f n)) (ml : Tendsto m atTop (𝓝 μ))
    (p : 0 < M) (bd : ∀ n, size (f n) ≤ M)
    (a : Admissible R) (t : ∀ x ∈ inside, Tendsto (fun n => f n x) atTop (𝓝 (R x)))
    (k : Admissible S) : Integrable (testedField w R S) dx ∧
      (∫ x, testedField w R S x ∂dx) ≤ μ*pairing R S := by
  refine fatouBound (f:=fun n => testedField w (f n) S)
    (fun n => ((s n).tested k).1) (testedMeas w a k)
    (fun n => testedPos hw hw' (s n).adm k) (testedPos hw hw' a k) ?_
    (fun n => ((s n).tested k).2) (ml.mul (pairLimit (fun n => (s n).adm) p bd k t))
  filter_upwards [openAE] with x hx
  exact ((t x hx).mul_const (S x)).mul (((fieldContInner w hx).tendsto _).comp (t x hx))

theorem limitRadial (hw : 0 < w) (hw' : w < 1)
    (s : ∀ n, Stationary w (m n) (f n)) (ml : Tendsto m atTop (𝓝 μ))
    (p : 0 < M) (bd : ∀ n, size (f n) ≤ M)
    (t : ∀ x ∈ inside, Tendsto (fun n => f n x) atTop (𝓝 (R x))) :
    radialTotal w R = μ*size R := by
  have g : Tendsto (fun n => radialTotal w (f n)) atTop (𝓝 (radialTotal w R)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => loadMeas (s n).adm.cont w) oneDx
      (fun n => openAE.mono fun _ hx => loadBound hw hw' hx (f n))
    filter_upwards [openAE] with x hx
    exact ((t x hx).pow 2).mul (((fieldContInner w hx).tendsto _).comp (t x hx))
  have eq : (fun n => radialTotal w (f n)) = fun n => m n * size (f n) :=
    funext fun n => (s n).radial
  rw [eq] at g
  exact tendsto_nhds_unique g (ml.mul (sizeLimit (fun n => (s n).adm) p bd t))
#print axioms limitRadial
#print axioms limitTest
#print axioms noCollapse
end Gravity
