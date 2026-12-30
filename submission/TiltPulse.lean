import TiltEdges
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}

variable {Q Z : ℝ → ℝ} {e : ℝ}

structure Pulse (Q : ℝ → ℝ) (l d e r : ℝ) : Prop where
  ld : l < d
  de : d ≤ e
  er : e < r
  zl : Q l = 0
  zr : Q r = 0
  plus : ∀ x ∈ Ioo l d, 0 < Q x
  minus : ∀ x ∈ Icc d e, Q x ≤ 0
  plus' : ∀ x ∈ Ioo e r, 0 < Q x
  dip : ∃ x ∈ Icc d e, Q x < 0

theorem Paired.pulse (h : TwoCaps w m F a b) (k : Summits F U V a b)
    (g : Paired w m U V s u) :
    ∃ l r d e, Wings w m (U s) (V s) (s,u) l r ∧ Pulse (rawQ w m (s,u)) l d e r := by
  obtain ⟨d,e,z⟩ := g.block h k
  obtain ⟨i,j,q⟩ := z.order
  obtain ⟨l,r,f,t,v⟩ := k.wings h ⟨g.1,g.2.1⟩ (z.left _ ⟨le_rfl,i⟩) (z.right _ ⟨q,le_rfl⟩)
  obtain ⟨_,l',_,r',_⟩ := f.edges
  refine ⟨l,r,d,e,f,l'.trans i,j,q.trans r',t,v,?_,z.neg,?_,z.dip⟩
  · intro x hx
    rcases le_total (U s) x with o|o
    · exact z.left _ ⟨o,hx.2⟩
    exact f.pos x hx.1 (by linarith [hx.2]) (Or.inl o)
  intro x hx
  rcases le_total x (V s) with o|o
  · exact z.right _ ⟨hx.1,o⟩
  exact f.pos x (by linarith [hx.1]) hx.2 (Or.inr o)

theorem Pulse.close (g : Pulse Q l d e r) (cq : Continuous Q) :
    (∀ x ∈ Icc l d, 0 ≤ Q x) ∧ ∀ x ∈ Icc e r, 0 ≤ Q x := by
  constructor
  · intro x hx
    rcases hx.1.eq_or_lt with i|i
    · rw [←i,g.zl]
    rcases hx.2.eq_or_lt with j|j
    · subst x
      apply ge_of_tendsto ((cq.tendsto d).mono_left (nhdsWithin_le_nhds (s:=Iio d)))
      filter_upwards [Ioo_mem_nhdsLT g.ld] with y hy
      exact (g.plus _ hy).le
    exact (g.plus _ ⟨i,j⟩).le
  intro x hx
  rcases hx.2.eq_or_lt with i|i
  · rw [i,g.zr]
  rcases hx.1.eq_or_lt with j|j
  · subst x
    apply ge_of_tendsto ((cq.tendsto e).mono_left (nhdsWithin_le_nhds (s:=Ioi e)))
    filter_upwards [Ioo_mem_nhdsGT g.er] with y hy
    exact (g.plus' _ hy).le
  exact (g.plus' _ ⟨j,i⟩).le

theorem Pulse.split (g : Pulse Q l d e r) (cq : Continuous Q) (m : (∫ x in l..r, Q x) = 0) :
    ∃ Z : ℝ → ℝ, ∃ p ∈ Ioo d e, (∀ z, HasDerivAt Z (Q z) z) ∧ Z p = 0 ∧
      (∀ z ∈ Icc l p, 0 ≤ Z z) ∧ ∀ z ∈ Icc p r, Z z ≤ 0 := by
  let W (z : ℝ) := ∫ x in l..z, Q x
  have dz (z : ℝ) : HasDerivAt W (Q z) z := (cq.integral_hasStrictDerivAt l z).hasDerivAt
  have c : Continuous W := continuous_iff_continuousAt.mpr fun z => (dz z).continuousAt
  have strict {i j : ℝ} (k : ∀ x ∈ Ioo i j, 0 < Q x) : StrictMonoOn W (Icc i j) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) c.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(dz x).deriv]
    exact k x hx
  have h : AntitoneOn W (Icc d e) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) c.continuousOn
      (fun z _ => (dz z).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(dz x).deriv]
    exact g.minus x (Ioo_subset_Icc_self hx)
  have a : W l = 0 := by simp [W]
  have b : W r = 0 := m
  have ld := left_mem_Icc.mpr g.ld.le
  have er := right_mem_Icc.mpr g.er.le
  have i : 0 < W d := a ▸ strict g.plus ld (right_mem_Icc.mpr g.ld.le) g.ld
  have j : W e < 0 := b ▸ strict g.plus' (left_mem_Icc.mpr g.er.le) er g.er
  obtain ⟨p,hp,t⟩ := intermediate_value_Icc' g.de c.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨j.le,i.le⟩)
  refine ⟨W,p,⟨hp.1.lt_of_ne (fun e => i.ne' (e.symm ▸ t)),
    hp.2.lt_of_ne (fun e => j.ne (e ▸ t))⟩,dz,t,?_,?_⟩
  · intro z hz
    rcases le_total z d with f|f
    · exact a.ge.trans ((strict g.plus).monotoneOn ld ⟨hz.1,f⟩ hz.1)
    exact t.ge.trans (h ⟨f,hz.2.trans hp.2⟩ hp hz.2)
  intro z hz
  rcases le_total e z with f|f
  · exact ((strict g.plus').monotoneOn ⟨f,hz.2⟩ er hz.2).trans b.le
  exact (h hp ⟨hp.1.trans hz.1,f⟩ hz.1).trans t.le
#print axioms Paired.pulse
#print axioms Pulse.split
end Gravity
