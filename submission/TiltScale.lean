import TiltSign
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}

variable {I J : ℝ → ℝ → ℝ}
def tiltMass (I J : ℝ → ℝ → ℝ) (s u : ℝ) := (I s u + s*J s u)/u

structure RadialSystem (I J : ℝ → ℝ → ℝ) : Prop where
  ci : ∀ s u : ℝ, -1 < s → 0 < u → ContinuousAt (Function.uncurry I) (s,u)
  cj : ∀ s u : ℝ, -1 < s → 0 < u → ContinuousAt (Function.uncurry J) (s,u)
  anti : ∀ s : ℝ, -1 < s → StrictAntiOn (tiltMass I J s) (Ioi 0)
  lo : ∀ s : ℝ, -1 < s → ∃ u, 0 < u ∧ 0 < tiltMass I J s u
  hi : ∀ s : ℝ, -1 < s → ∃ u, 0 < u ∧ tiltMass I J s u < 0

def TiltRoot (I J : ℝ → ℝ → ℝ) (s u : ℝ) := -1 < s ∧ 0 < u ∧ I s u = 0 ∧ J s u = 0

theorem RadialSystem.cm (r : RadialSystem I J) (hs : -1 < s) (hu : 0 < u) :
    ContinuousAt (Function.uncurry (tiltMass I J)) (s,u) :=
  ((r.ci s u hs hu).add (continuous_fst.continuousAt.mul (r.cj s u hs hu))).div
    continuous_snd.continuousAt hu.ne'

theorem RadialSystem.solve (r : RadialSystem I J) (hs : -1 < s) :
    ∃ u : ℝ, 0 < u ∧ tiltMass I J s u = 0 := by
  obtain ⟨a,ha,i⟩ := r.lo s hs
  obtain ⟨b,hb,j⟩ := r.hi s hs
  have ab : a ≤ b := le_of_not_gt fun k => (r.anti s hs hb ha k).not_ge (j.trans i).le
  have c : ContinuousOn (tiltMass I J s) (Icc a b) := fun x hx =>
    ((r.cm hs (ha.trans_le hx.1)).comp (f:=fun u => (s,u))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨u,hu,k⟩ := intermediate_value_Icc' ab c (show (0:ℝ) ∈ Icc _ _ from ⟨j.le,i.le⟩)
  exact ⟨u,ha.trans_le hu.1,k⟩

theorem RadialSystem.scale (r : RadialSystem I J) :
    ∃ A : ℝ → ℝ, ∀ t : ℝ, -1 < t →
      0 < A t ∧ tiltMass I J t (A t) = 0 ∧ ContinuousAt A t := by
  have g (x : ℝ) : ∃ y, -1 < x → 0 < y ∧ tiltMass I J x y = 0 := by
    by_cases e : -1 < x
    · obtain ⟨y,k⟩ := r.solve e
      exact ⟨y,fun _ => k⟩
    exact ⟨1,fun h => (e h).elim⟩
  choose A h using g
  refine ⟨A,fun t p => ⟨(h t p).1,(h t p).2,?_⟩⟩
  have c (u : ℝ) (k : 0 < u) : ContinuousAt (fun x => tiltMass I J x u) t :=
    (r.cm p k).comp (f:=fun x => (x,u)) (continuous_id.prodMk continuous_const).continuousAt
  apply tendsto_order.mpr
  constructor
  · intro u k
    by_cases hu : 0 < u
    · have i := r.anti t p hu (h t p).1 k
      rw [(h t p).2] at i
      filter_upwards [lt_mem_nhds p,(c u hu).eventually (lt_mem_nhds i)] with x hx e
      by_contra! bad
      have j := (r.anti x hx).antitoneOn (h x hx).1 hu bad
      rw [(h x hx).2] at j
      exact j.not_gt e
    filter_upwards [lt_mem_nhds p] with x hx
    exact (le_of_not_gt hu).trans_lt (h x hx).1
  · intro u k
    have hu := (h t p).1.trans k
    have i := r.anti t p (h t p).1 hu k
    rw [(h t p).2] at i
    filter_upwards [lt_mem_nhds p,(c u hu).eventually (gt_mem_nhds i)] with x hx e
    by_contra! bad
    have j := (r.anti x hx).antitoneOn hu (h x hx).1 bad
    rw [(h x hx).2] at j
    exact j.not_gt e
#print axioms RadialSystem.scale
end Gravity
