import TiltStable
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}

theorem tiltMomCont (hp : goodTilt p) (cu : ContinuousAt U p.1) (cv : ContinuousAt V p.1)
    (w m : ℝ) (n : ℕ) : ContinuousAt (Function.uncurry (tiltMom w m U V n)) p := by
  let f (q : Tilt) := cutQ w m (U q.1) (V q.1) q
  apply momentCont (f:=f) (fun q => cutMeas _ _ _ _ _)
  · obtain ⟨C,h⟩ := tiltBound hp (f:=rawQ w m) fun _ g _ hx => rawSmooth w m g hx
    refine ⟨C,?_⟩
    filter_upwards [h] with q k
    intro x hx
    have j := k x hx
    unfold f cutQ
    split
    · exact j
    rcases le_total 0 (rawQ w m q x) with i|i
    · rwa [max_eq_left i]
    rw [max_eq_right i,norm_zero]
    exact (norm_nonneg _).trans j
  filter_upwards [openAE,skipPoint (U p.1),skipPoint (V p.1)] with z hz i j
  have c : ContinuousAt (fun q => rawQ w m q z) p :=
    (rawSmooth w m hp (Ioo_subset_Icc_self hz)).comp (f:=fun q => (q,z))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  have a : ContinuousAt (fun q : Tilt => U q.1) p := cu.comp continuous_fst.continuousAt
  have b : ContinuousAt (fun q : Tilt => V q.1) p := cv.comp continuous_fst.continuousAt
  rcases lt_or_gt_of_ne i with g|g
  · apply (show ContinuousAt (fun q => max (rawQ w m q z) 0) p from c.max continuousAt_const).congr
    filter_upwards [a.eventually (lt_mem_nhds g)] with q h
    simp [f,cutQ,not_le.mpr (show z < U q.1 from h)]
  rcases lt_or_gt_of_ne j with k|k
  · apply c.congr
    filter_upwards [a.eventually (gt_mem_nhds g),b.eventually (lt_mem_nhds k)] with q h l
    simp [f,cutQ,show U q.1 ≤ z from le_of_lt h,show z ≤ V q.1 from le_of_lt l]
  · apply (show ContinuousAt (fun q => max (rawQ w m q z) 0) p from c.max continuousAt_const).congr
    filter_upwards [b.eventually (gt_mem_nhds k)] with q h
    simp [f,cutQ,not_le.mpr (show V q.1 < z from h)]

def riseFactor (s x : ℝ) := 1+s*x
def massDensity (w m a b s u x : ℝ) := riseFactor s x * cutQ w m a b (s,u) x/u

theorem risePos (h : -1 < s) (hx : x ∈ unitH) : 0 < riseFactor s x := by
  simpa [tilted,riseFactor,add_comm] using
    tiltHeight (p:=(s,1)) ⟨h,zero_lt_one⟩ hx

theorem massFormula (hs : -1 < s) (hu : 0 < u) (hx : x ∈ unitH) :
    massDensity w m a b s u x =
    (riseFactor s x)^2 * (if a ≤ x ∧ x ≤ b then fieldAt w x (tilted (s,u) x) - m
      else max (fieldAt w x (tilted (s,u) x) - m) 0) := by
  have g := tiltHeight (p:=(s,u)) ⟨hs,hu⟩ hx
  unfold massDensity cutQ
  rw [rawEq]
  split
  · unfold riseFactor tilted;dsimp;field_simp;ring
  · rw [←show tilted (s,u) x * max (fieldAt w x (tilted (s,u) x)-m) 0 =
        max (tilted (s,u) x * (fieldAt w x (tilted (s,u) x)-m)) 0 by
          rw [mul_max_of_nonneg _ _ g.le,mul_zero]]
    generalize max (fieldAt w x (tilted (s,u) x)-m) 0 = z
    unfold riseFactor tilted
    dsimp
    field_simp
    ring

theorem massIntegral (hs : -1 < s) (hu : 0 < u) (w m : ℝ) (U V : ℝ → ℝ) :
    Integrable (massDensity w m (U s) (V s) s u) dx ∧
    (∫ z, massDensity w m (U s) (V s) s u z ∂dx) =
      tiltMass (tiltMom w m U V 0) (tiltMom w m U V 1) s u := by
  let Q := cutQ w m (U s) (V s) (s,u)
  have i := cutIntegrable (p:=(s,u)) ⟨hs,hu⟩ w m (U s) (V s) 0
  have j := cutIntegrable (p:=(s,u)) ⟨hs,hu⟩ w m (U s) (V s) 1
  have e : massDensity w m (U s) (V s) s u = fun z => (z^0*Q z+s*(z^1*Q z))/u := by
    funext z; unfold massDensity riseFactor Q;ring
  rw [e]
  refine ⟨(i.add (j.const_mul s)).div_const u,?_⟩
  rw [integral_div,integral_add i (j.const_mul s),integral_const_mul]
  rfl
#print axioms massIntegral
end Gravity
