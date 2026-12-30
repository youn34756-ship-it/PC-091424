import Onset
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}
variable {R : ℝ → ℝ → ℝ} {y u v : ℝ}
variable {M X Y : ℕ → ℝ}

structure Island (w : ℝ) (R : ℝ → ℝ → ℝ) (m x y : ℝ) : Prop where
  level : 1 ≤ m
  lt : x < y
  left : BadAt w R m x
  right : BadAt w R m y
  all : ∀ z ∈ Ioo x y, Good w z (R m z)

theorem Island.start (g : Island w R m x y) (s : Sheet w R) : StartGap w x (R m x) := by
  apply startData s.pos s.small (s.slice m) (s.level m g.level) g.left.1 _ g.left.2
  filter_upwards [Ioo_mem_nhdsGT g.lt] with z h
  exact g.all z h

theorem Island.finish (g : Island w R m x y) (s : Sheet w R) : EndGap w y (R m y) := by
  apply endData s.pos s.small (s.slice m) (s.level m g.level) g.right.1 _ g.right.2
  filter_upwards [Ioo_mem_nhdsLT g.lt] with z h
  exact g.all z h

theorem Sheet.traceCont (s : Sheet w R) (hx : x ∈ inside) (p : 0 < R m x) :
    CapContinuous w Prod.snd (Function.uncurry R) (m,x) :=
  capCont s.pos s.small continuous_snd.continuousAt s.cont.continuousAt hx p


theorem Sheet.startLimit (s : Sheet w R) (cm : Tendsto M atTop (𝓝 m))
    (cx : Tendsto X atTop (𝓝 x)) (hx : x ∈ inside)
    (k : ∀ n, StartGap w (X n) (R (M n) (X n))) :
    StartGap w x (R m x) := by
  have t := cm.prodMk_nhds cx
  have b : Tendsto (fun n => R (M n) (X n)) atTop (𝓝 (R m x)) :=
    (s.cont.tendsto _).comp t
  have a := mildClosed s.pos s.small hx cx b (Eventually.of_forall fun n => (k n).1)
  have c := s.traceCont hx a.1
  refine ⟨a,or_iff_not_imp_left.mpr fun ne => ?_⟩
  have j := (c.left.tendsto.comp t).eventually (eventually_ne_nhds ne)
  exact ⟨tendsto_nhds_unique (c.two.tendsto.comp t) (tendsto_const_nhds.congr'
    (j.mono fun n h => ((k n).2.resolve_left h).1.symm)),
    le_of_tendsto (c.three.tendsto.comp t) (j.mono fun n h => ((k n).2.resolve_left h).2)⟩

theorem Sheet.finishLimit (s : Sheet w R) (cm : Tendsto M atTop (𝓝 m))
    (cx : Tendsto X atTop (𝓝 x)) (hx : x ∈ inside)
    (k : ∀ n, EndGap w (X n) (R (M n) (X n))) :
    EndGap w x (R m x) := by
  have t := cm.prodMk_nhds cx
  have b : Tendsto (fun n => R (M n) (X n)) atTop (𝓝 (R m x)) :=
    (s.cont.tendsto _).comp t
  have a := mildClosed s.pos s.small hx cx b (Eventually.of_forall fun n => (k n).1)
  have c := s.traceCont hx a.1
  refine ⟨a,or_iff_not_imp_left.mpr fun ne => ?_⟩
  have j := (c.right.tendsto.comp t).eventually (eventually_ne_nhds ne)
  exact ⟨tendsto_nhds_unique (c.two.tendsto.comp t) (tendsto_const_nhds.congr'
    (j.mono fun n h => ((k n).2.resolve_left h).1.symm)),
    ge_of_tendsto (c.three.tendsto.comp t) (j.mono fun n h => ((k n).2.resolve_left h).2)⟩

theorem Island.rise (g : Island w R m x y) (s : Sheet w R)
    (l : 0 < leftEnd w x (R m x)) (r : 0 < rightEnd w y (R m y)) :
    ∃ z ∈ Ioo x y, 0 ≤ DG3 w z (R m z) := by
  have a := g.start s
  have b := g.finish s
  have i : Icc x y ⊆ inside := Icc_subset_Ioo g.left.1.1 g.right.1.2
  have d (z : ℝ) (hz : z ∈ Icc x y) : HasDerivAt (fun u => G3 w u (R m u)) (DG3 w z (R m z)) z := by
    apply G3D s.pos s.small (s.slice m) (s.level m g.level) (i hz)
    rcases hz.1.eq_or_lt with e|p
    · exact e ▸ a.1.1
    rcases hz.2.eq_or_lt with e|q
    · rw [e];exact b.1.1
    exact (g.all z ⟨p,q⟩).1
  obtain ⟨z,hz,k⟩ := exists_hasDerivAt_eq_slope _ _ g.lt
    (fun z hz => (d z hz).continuousAt.continuousWithinAt)
    (fun z hz => d z (Ioo_subset_Icc_self hz))
  refine ⟨z,hz,?_⟩
  rw [k]
  exact div_nonneg (sub_nonneg.mpr ((a.2.resolve_left l.ne').2.trans (b.2.resolve_left r.ne').2))
    (sub_nonneg.mpr g.lt.le)
#print axioms Island.rise
end Gravity
