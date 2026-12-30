import TiltOrder
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}

theorem tiltLow (hw : 0 < w) (hw' : w < 1) (hs : -1 < s) (m : ℝ)
    (U V : ℝ → ℝ) :
    ∃ u, 0 < u ∧ 0 < tiltMass (tiltMom w m U V 0) (tiltMom w m U V 1) s u := by
  by_contra! h
  let B (x : ℝ) := (riseFactor s x)^2*m
  have bi : Integrable B dx := by
    rw [dxUnit]
    exact (show Continuous B by unfold B riseFactor;fun_prop).continuousOn.integrableOn_Icc
  obtain ⟨y,hy,k⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (show ContinuousOn (riseFactor s) unitH by unfold riseFactor;fun_prop)
  let c := (riseFactor s y)^2
  have pc : 0 < c := sq_pos_of_pos (risePos hs hy)
  have aux (u : ℝ) (hu : 0 < u) :
      Integrable (smallTest w (tilted (s,u))) dx ∧
      (∫ x, smallTest w (tilted (s,u)) x ∂dx) ≤ c⁻¹*(∫ x, B x ∂dx) := by
    obtain ⟨i,j⟩ := massIntegral hs hu w m U V
    have d := (i.add bi).const_mul c⁻¹
    have a : smallTest w (tilted (s,u)) ≤ᵐ[dx]
        (fun x => c⁻¹*(massDensity w m (U s) (V s) s u x+B x)) := by
      filter_upwards [openAE] with x hx
      have q := Ioo_subset_Icc_self hx
      rw [le_inv_mul_iff₀ pc,massFormula hs hu q]
      have e : c*min x (1-x) ≤ (riseFactor s x)^2 :=
        (mul_le_of_le_one_right pc.le ((min_le_left _ _).trans hx.2.le)).trans
          (pow_le_pow_left₀ (risePos hs hy).le (k q) 2)
      unfold smallTest B
      rw [←mul_assoc,←mul_add]
      refine (mul_le_mul_of_nonneg_right e (fieldPositive hw hw' hx _).le).trans ?_
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      split
      · exact le_of_eq (by ring)
      · linarith [le_max_left (fieldAt w x (tilted (s,u) x) - m) (0:ℝ)]
    have f : Integrable (smallTest w (tilted (s,u))) dx := by
      apply d.mono' (by unfold smallTest tilted fieldAt pull;fun_prop)
      filter_upwards [a,smallPos hw hw' (tilted (s,u))] with x hx px
      rwa [Real.norm_eq_abs,abs_of_nonneg px]
    refine ⟨f,(integral_mono_ae f d a).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add i bi,j]
    exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_left (h u hu)) (inv_nonneg.mpr pc.le)
  obtain ⟨f,_,p,t⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have z : Admissible (fun _ => 0) :=
    ⟨continuousOn_const,concaveOn_const _ (convex_Icc 0 1),fun _ _ => le_rfl⟩
  apply smallZero hw hw' (R:=fun _ => 0) (fun _ _ => rfl)
  refine (fatouBound (f:=fun n => smallTest w (tilted (s,f n))) (fun n => (aux _ (p n)).1)
    (smallMeas w z) (fun n => smallPos hw hw' _) (smallPos hw hw' _) ?_
    (fun n => (aux _ (p n)).2) tendsto_const_nhds).1
  filter_upwards [openAE] with x hx
  have r : Tendsto (fun n => tilted (s,f n) x) atTop (𝓝 0) := by
    simpa [tilted] using (((t.mul_const s).mul_const x).add t)
  exact (((fieldContInner w hx).tendsto _).comp r).const_mul (min x (1-x))

theorem tiltRadial (hw : 0 < w) (hw' : w < 1) (hm : 0 < m)
    (cu : ∀ s, -1 < s → ContinuousAt U s)
    (cv : ∀ s, -1 < s → ContinuousAt V s)
    (inside : ∀ s, -1 < s → 0 ≤ U s ∧ U s < V s ∧ V s ≤ 1) :
    RadialSystem (tiltMom w m U V 0) (tiltMom w m U V 1) where
  ci s _u hs hu := tiltMomCont ⟨hs,hu⟩ (cu s hs) (cv s hs) w m 0
  cj s _u hs hu := tiltMomCont ⟨hs,hu⟩ (cu s hs) (cv s hs) w m 1
  anti s hs := tiltAnti hw hw' hs m (inside s hs).1 (inside s hs).2.1 (inside s hs).2.2
  lo _s hs := tiltLow hw hw' hs m U V
  hi s hs := tiltHigh hw hw' hm hs (inside s hs).1 (inside s hs).2.1 (inside s hs).2.2
#print axioms tiltRadial
end Gravity
