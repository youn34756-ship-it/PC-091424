import SupportCap
open Set Filter
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {R F : ℝ → ℝ} {u v x i j k : ℝ}

/-- A positive-negative-positive test on an affine part of a radius. -/
structure Dip (F R : ℝ → ℝ) (u v x : ℝ) : Prop where
  l : 0 < u
  uv : u < v
  vx : v < x
  r : x < 1
  pu : R u < F u
  nv : F v < R v
  px : R x < F x
  line : ∃ t a : ℝ, ∀ z ∈ Icc u x, R z = t*z+a

theorem singleBelt (caps : OuterCaps F) (cf : ContinuousOn F (Icc (0:ℝ) 1))
    (cr : ContinuousOn R (Icc (0:ℝ) 1)) (h : ConcaveOn ℝ (Icc (0:ℝ) 1) R)
    (nn : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ R z)
    (a : Dip F R u v x) (b : Dip F R i j k) (sep : x ≤ i) : False := by
  have vj := (a.vx.trans_le sep).trans b.uv
  have vl := a.l.trans a.uv
  have jr := b.vx.trans b.r
  have sub : Icc v j ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc vl.le jr.le
  obtain ⟨c,hc,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr vj.le)
    ((cf.sub cr).mono sub)
  have z (y : ℝ) (hy : y ∈ Icc v j) : F y-R y ≤ F c-R c := m hy
  have pos : R c < F c := by
    linarith [z x ⟨a.vx.le,sep.trans b.uv.le⟩,a.px]
  have vc : v < c := hc.1.lt_of_ne (by intro e; rw [← e] at pos; exact a.nv.not_ge pos.le)
  have cj : c < j := hc.2.lt_of_ne (by intro e; rw [e] at pos; exact b.nv.not_ge pos.le)
  have localMax : ∀ᶠ y in 𝓝 c, F y-R y ≤ F c-R c := by
    filter_upwards [Icc_mem_nhds vc cj] with y hy
    exact z y hy
  rcases capAtPeak caps h nn ⟨vl.trans vc,cj.trans jr⟩ pos localMax with left|right
  · obtain ⟨t,d,g⟩ := a.line
    have pu := a.pu
    have nv := a.nv
    rw [g u ⟨le_rfl,(a.uv.trans a.vx).le⟩] at pu
    rw [g v ⟨a.uv.le,a.vx.le⟩] at nv
    rcases le_total x c with xc|cx
    · have px := a.px
      rw [g x ⟨(a.uv.trans a.vx).le,le_rfl⟩] at px
      exact dipImpossible left a.l.le a.uv a.vx xc pu nv px
    · rw [g c ⟨(a.uv.trans vc).le,cx⟩] at pos
      exact dipImpossible left a.l.le a.uv vc le_rfl pu nv pos
  · obtain ⟨t,d,g⟩ := b.line
    have pk := b.px
    have nj := b.nv
    rw [g k ⟨(b.uv.trans b.vx).le,le_rfl⟩] at pk
    rw [g j ⟨b.uv.le,b.vx.le⟩] at nj
    rcases le_total c i with ci|ic
    · have pi := b.pu
      rw [g i ⟨le_rfl,(b.uv.trans b.vx).le⟩] at pi
      exact dipImpossible right ci b.uv b.vx b.r.le pi nj pk
    · rw [g c ⟨ic,(cj.trans b.vx).le⟩] at pos
      exact dipImpossible right le_rfl cj b.vx b.r.le pos nj pk
#print axioms singleBelt
end Gravity
