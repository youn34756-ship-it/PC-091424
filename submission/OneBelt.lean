import Complement
open Set Filter
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1600000
variable {R F P D Q : ℝ → ℝ} {w μ : ℝ}

theorem oneBelt (caps : OuterCaps F) (cf : ContinuousOn F (Icc (0:ℝ) 1))
    (cr : ContinuousOn R (Icc (0:ℝ) 1)) (h : ConcaveOn ℝ (Icc (0:ℝ) 1) R)
    (nn : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ R z) (rp : ∀ z ∈ Ioo (0:ℝ) 1, 0 < R z)
    (pot : Complementarity F R P D Q)
    (src : ∀ x ∈ Ioo (0:ℝ) 1, Q x = R x*(fieldAt w x (R x)-μ)) :
    ∃ l r t a : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
      (∀ x ∈ Ioo l r, R x = t*x+a) ∧
      ∀ x ∈ Ioo (0:ℝ) l ∪ Ioo r 1, fieldAt w x (R x) = μ := by
  have free (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (e : ∀ᶠ z in 𝓝 x, P z = 0) :
      fieldAt w x (R x) = μ := by
    have m := zeroSource pot hx e
    rw [src x hx] at m
    exact sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left (rp x hx).ne')
  by_cases k : ∃ x ∈ Ioo (0:ℝ) 1, 0 < P x
  · obtain ⟨x,hx,px⟩ := k
    obtain ⟨l,r,g,lx,xr,_⟩ := makeGap pot hx px
    obtain ⟨t,a,line⟩ := g.line
    refine ⟨l,r,t,a,g.l0,g.lt.le,g.r1,line,?_⟩
    have zero (z : ℝ) (hz : z ∈ Ioo (0:ℝ) l ∪ Ioo r 1) : P z = 0 := by
      have z01 : z ∈ Ioo (0:ℝ) 1 := by
        rcases hz with a|a
        · exact ⟨a.1,(a.2.trans g.lt).trans_le g.r1⟩
        · exact ⟨(g.l0.trans_lt g.lt).trans a.1,a.2⟩
      by_contra pz
      obtain ⟨i,j,b,iz,zj,bb⟩ := makeGap pot z01 ((pot.pn z (Ioo_subset_Icc_self z01)).lt_of_ne (Ne.symm pz))
      rcases hz with left|right
      · apply atMostOneGap caps cf cr h nn pot.toPotential b g
        by_contra! lj
        exact g.pl.not_gt (bb l ⟨iz.trans left.2,lj⟩)
      · apply atMostOneGap caps cf cr h nn pot.toPotential g b
        by_contra! ir
        exact g.pr.not_gt (bb r ⟨ir,right.1.trans zj⟩)
    intro y hy
    have y01 : y ∈ Ioo (0:ℝ) 1 := by
      rcases hy with a|a
      · exact ⟨a.1,(a.2.trans g.lt).trans_le g.r1⟩
      · exact ⟨(g.l0.trans_lt g.lt).trans a.1,a.2⟩
    apply free y y01
    exact Filter.eventually_of_mem ((isOpen_Ioo.union isOpen_Ioo).mem_nhds hy) zero
  · push Not at k
    refine ⟨0,0,0,0,le_rfl,le_rfl,zero_le_one,by simp,?_⟩
    intro x hx
    simp only [Ioo_self,empty_union] at hx
    apply free x hx
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact le_antisymm (k z hz) (pot.pn z (Ioo_subset_Icc_self hz))
#print axioms oneBelt
end Gravity
