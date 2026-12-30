import GapData
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}

variable {α : Type} [TopologicalSpace α] {z : α} {A B : α → ℝ}

structure CapContinuous (w : ℝ) (A B : α → ℝ) (z : α) : Prop where
  left : ContinuousAt (fun y => leftEnd w (A y) (B y)) z
  right : ContinuousAt (fun y => rightEnd w (A y) (B y)) z
  two : ContinuousAt (fun y => G2 w (A y) (B y)) z
  three : ContinuousAt (fun y => G3 w (A y) (B y)) z
  rate : ContinuousAt (fun y => DG3 w (A y) (B y)) z

theorem capCont (hw : 0 < w) (hw' : w < 1)
    (ca : ContinuousAt A z) (cb : ContinuousAt B z) (ha : A z ∈ inside) (hb : 0 < B z) :
    CapContinuous w A B z := by
  have ct := tangentCont ca cb ha hb hw hw'
  have cc : ContinuousAt (fun y => curvatureAt w (A y) (B y)) z := by
    apply ContinuousAt.div _ (scaleCont ca cb hb w) (forcePositive hw hw' ha hb).ne'
    have p := ha.1
    have q := sub_pos.mpr ha.2
    unfold ordinate acc mass second
    fun_prop (disch := positivity)
  have d : ContinuousAt (fun y => G3 w (A y) (B y)) z := by
    unfold G3 J3 weightAt jet3
    fun_prop (disch := positivity)
  refine ⟨cb.sub (ca.mul ct),cb.add ((continuousAt_const.sub ca).mul ct),?_,d,?_⟩
  · unfold G2 J2 weightAt jet2
    fun_prop (disch := positivity)
  · unfold DG3 G4 J4 S3 weightAt jet4 jetT3
    fun_prop (disch := positivity)

theorem goodOpen (hw : 0 < w) (hw' : w < 1)
    (ca : ContinuousAt A z) (cb : ContinuousAt B z) (ha : A z ∈ inside)
    (e : Good w (A z) (B z)) : ∀ᶠ y in 𝓝 z, Good w (A y) (B y) := by
  have c := capCont hw hw' ca cb ha e.1
  exact (cb.eventually (lt_mem_nhds e.1)).and
    ((c.left.eventually (lt_mem_nhds e.2.1)).and ((c.right.eventually (lt_mem_nhds e.2.2.1)).and
    (c.two.eventually (gt_mem_nhds e.2.2.2))))

theorem mildClosed (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside)
    {ι : Type} {l : Filter ι} [l.NeBot] {X R : ι → ℝ}
    (a : Tendsto X l (𝓝 x)) (b : Tendsto R l (𝓝 r))
    (e : ∀ᶠ i in l, Mild w (X i) (R i)) :
    Mild w x r := by
  have p : 0 < r := by
    rcases (ge_of_tendsto b (e.mono fun _ h => h.1.le)).eq_or_lt with v|v
    · subst r
      have j := (a.prodMk_nhds b).eventually (nearAxis hw hw' hx)
      obtain ⟨i,h,k⟩ := (j.and e).exists
      exact False.elim (h ⟨k.1,k.2.1,k.2.2.1,k.2.2.2⟩)
    exact v
  have u := a.prodMk_nhds b
  have c := capCont hw hw' (continuous_fst.continuousAt (x:=(x,r))) continuous_snd.continuousAt hx p
  exact ⟨p,ge_of_tendsto (c.left.tendsto.comp u) (e.mono fun _ h => h.2.1),
    ge_of_tendsto (c.right.tendsto.comp u) (e.mono fun _ h => h.2.2.1),
    le_of_tendsto (c.two.tendsto.comp u) (e.mono fun _ h => h.2.2.2)⟩
#print axioms capCont
end Gravity
