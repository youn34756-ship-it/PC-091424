import TiltWings
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}

variable {p q : Tilt} {l r : ℝ} {U V : ℝ → ℝ}

def tiltMom (w m : ℝ) (U V : ℝ → ℝ) (n : ℕ) (s t : ℝ) :=
  moment n (cutQ w m (U s) (V s) (s,t))

theorem fenceNear (hp : goodTilt p) (hx : x ∈ unitH) (k : 0 < rawQ w m p x)
    (c : ContinuousAt U p.1) (e : U p.1 = x) :
    ∀ᶠ q in 𝓝 p, ∀ z : ℝ, (x ≤ z ∧ z ≤ U q.1) ∨ (U q.1 ≤ z ∧ z ≤ x) →
    0 < rawQ w m q z := by
  have j := (rawSmooth w m hp hx).eventually (lt_mem_nhds k)
  obtain ⟨δ,g,h⟩ := Metric.eventually_nhds_iff.mp j
  have t : ContinuousAt (fun q : Tilt => U q.1) p := c.comp continuous_fst.continuousAt
  filter_upwards [Metric.ball_mem_nhds p g,t.eventually (Metric.ball_mem_nhds (U p.1) g)]
    with q i f
  intro z hz
  apply h (y:=(q,z))
  change dist (U q.1) (U p.1) < δ at f
  rw [e,Real.dist_eq,abs_lt] at f
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨i,?_⟩
  rw [Real.dist_eq,abs_lt]
  rcases hz with b|b <;> constructor <;> linarith [b.1,b.2]

theorem freeze (h : Wings w m (U p.1) (V p.1) p l r)
    (cu : ContinuousAt U p.1) (cv : ContinuousAt V p.1) :
    ∀ᶠ q in 𝓝 p, cutQ w m (U q.1) (V q.1) q = cutQ w m (U p.1) (V p.1) q := by
  obtain ⟨i,j,k,f,g⟩ := h.edges
  have a := fenceNear h.valid (show U p.1 ∈ unitH from ⟨by linarith,by linarith⟩)
    (h.pos _ j (k.trans f) (Or.inl le_rfl)) cu rfl
  have b := fenceNear h.valid (show V p.1 ∈ unitH from ⟨by linarith,by linarith⟩)
    (h.pos _ (j.trans k) f (Or.inr le_rfl)) cv rfl
  filter_upwards [a,b] with q u v
  funext z
  unfold cutQ
  split_ifs with ha hb hc
  · rfl
  · rw [max_eq_left]
    rcases not_and_or.mp hb with l|l
    · exact (u z (Or.inr ⟨ha.1,(lt_of_not_ge l).le⟩)).le
    exact (v z (Or.inl ⟨(lt_of_not_ge l).le,ha.2⟩)).le
  · rw [max_eq_left]
    rcases not_and_or.mp ha with l|l
    · exact (u z (Or.inl ⟨hc.1,(lt_of_not_ge l).le⟩)).le
    exact (v z (Or.inr ⟨(lt_of_not_ge l).le,hc.2⟩)).le
  · rfl

theorem Wings.rawMoment (h : Wings w m a b p l r) (n : ℕ) :
    moment n (cutQ w m a b p) = ∫ x in l..r, x^n*rawQ w m p x := by
  obtain ⟨i,j,k,f,g⟩ := h.edges
  let B := fun x => x^n*rawQ w m p x
  have e : (∫ x, (Ioo l r).indicator B x ∂dx) = ∫ x in l..r, B x := by
    rw [integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le (by linarith : l ≤ r),integral_Ioc_eq_integral_Ioo]
    unfold dx
    rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo i.le g.le)]
  rw [←e]
  apply integral_congr_ae
  filter_upwards [openAE,skipPoint l,skipPoint r] with x hx u v
  unfold cutQ
  by_cases z : x ∈ Ioo l r
  · rw [Set.indicator_of_mem z]
    unfold B
    split
    · rfl
    next d =>
      have w' := h.pos x z.1 z.2 (by by_contra! e;exact d ⟨e.1.le,e.2.le⟩)
      rw [max_eq_left w'.le]
  · have o : x < l ∨ r < x := by
      by_contra! e
      exact z ⟨e.1.lt_of_ne u.symm,e.2.lt_of_ne v⟩
    have d : ¬(a ≤ x ∧ x ≤ b) := fun q => z ⟨j.trans_le q.1,q.2.trans_lt f⟩
    rw [Set.indicator_of_notMem z]
    simp [d,max_eq_right (h.neg x hx o).le]
#print axioms freeze
#print axioms Wings.rawMoment
end Gravity
