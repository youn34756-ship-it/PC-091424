import RootGeometry
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}
variable {R Q P D : ℝ → ℝ}

def stationQ (w m : ℝ) (R : ℝ → ℝ) (x : ℝ) := R x*(fieldAt w x (R x)-m)

theorem stationaryComp (h : TwoCaps w m F a b) (g : Stationary w m R) :
    Complementarity F R (potential (stationQ w m R)) (greenD (stationQ w m R)) (stationQ w m R) := by
  have cr := g.adm.cont
  have rc := g.adm.conc
  have nn := g.adm.nn
  have rp := positiveRadius g.adm g.pos
  have z := clamped h.hw h.hw' cr rc nn rp g.variational (μ:=m) (fun _ _ => rfl)
  refine ⟨⟨z.cp,z.cd,z.dp,z.dd,?_,?_⟩,potentialEnd _ (.inl rfl),potentialEnd _ (.inr rfl),
    z.d0,z.d1,(fun _ hx => tentNonnegative g.variational hx),?_⟩
  · intro x hx q
    apply ((h.level x (Ioo_subset_Icc_self hx)).2.2 _ (rp x hx)).1.mpr
    exact sub_pos.mp (pos_of_mul_pos_right q (rp x hx).le)
  · intro x hx q
    apply ((h.level x (Ioo_subset_Icc_self hx)).2.2 _ (rp x hx)).2.mpr
    exact sub_neg.mp (neg_of_mul_neg_right q (rp x hx).le)
  exact fun _ _ hl hr lr p => straight g.variational cr rc nn hl hr lr p

theorem stationaryGap (h : TwoCaps w m F a b) (g : Stationary w m R)
    (ne : ¬ ConcaveOn ℝ unitH F) (pot : Complementarity F R P D (stationQ w m R)) :
    ∃ l r, Gap P D R l r ∧ (∀ z ∈ Ioo l r, 0 < P z) ∧
      ∀ y ∈ Ioo (0:ℝ) l ∪ Ioo r 1, R y = F y := by
  have caps := (capsSolved h.hw h.hw').1 _ (zero_lt_one.trans h.high) F h.cont h.level
  have free (x : ℝ) (hx : x ∈ inside) (e : ∀ᶠ z in 𝓝 x, P z = 0) : R x = F x := by
    have i := zeroSource pot hx e
    have p := positiveRadius g.adm g.pos x hx
    have j := (h.level x (Ioo_subset_Icc_self hx)).2.2 _ p
    have z := sub_eq_zero.mp ((mul_eq_zero.mp i).resolve_left p.ne')
    exact le_antisymm (le_of_not_gt fun k => (j.2.mp k).ne z)
      (le_of_not_gt fun k => (j.1.mp k).ne' z)
  have i : ∃ x ∈ inside, 0 < P x := by
    by_contra! bad
    apply ne
    apply g.adm.conc.congr
    have d : EqOn R F inside := by
      intro x hx
      apply free _ hx
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
      exact le_antisymm (bad _ hz) (pot.pn _ (Ioo_subset_Icc_self hz))
    have v := (g.adm.cont.sub h.cont.continuousOn).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_singleton (x:=(0:ℝ)))
    have e : closure inside ⊆ _ := v.closure_subset_iff.mpr
      (fun x hx => ⟨Ioo_subset_Icc_self hx,sub_eq_zero.mpr (d hx)⟩)
    rw [inside,closure_Ioo zero_ne_one] at e
    exact fun _ hx => sub_eq_zero.mp (e hx).2
  obtain ⟨x,hx,px⟩ := i
  obtain ⟨l,r,j,lx,xr,o⟩ := makeGap pot hx px
  refine ⟨l,r,j,o,?_⟩
  have zero (z : ℝ) (hz : z ∈ Ioo (0:ℝ) l ∪ Ioo r 1) : P z = 0 := by
    have z01 : z ∈ inside := by
      rcases hz with a|a
      · exact ⟨a.1,(a.2.trans j.lt).trans_le j.r1⟩
      · exact ⟨(j.l0.trans_lt j.lt).trans a.1,a.2⟩
    by_contra pz
    obtain ⟨i,k,f,iz,zj,bb⟩ := makeGap pot z01 ((pot.pn z (Ioo_subset_Icc_self z01)).lt_of_ne (Ne.symm pz))
    rcases hz with left|right
    · apply atMostOneGap caps h.cont.continuousOn g.adm.cont g.adm.conc g.adm.nn pot.toPotential f j
      by_contra! lj
      exact j.pl.not_gt (bb l ⟨iz.trans left.2,lj⟩)
    · apply atMostOneGap caps h.cont.continuousOn g.adm.cont g.adm.conc g.adm.nn pot.toPotential j f
      by_contra! ir
      exact j.pr.not_gt (bb r ⟨ir,right.1.trans zj⟩)
  intro y hy
  apply free _ _ (Filter.eventually_of_mem ((isOpen_Ioo.union isOpen_Ioo).mem_nhds hy) zero)
  rcases hy with v|v
  · exact ⟨v.1,(v.2.trans j.lt).trans_le j.r1⟩
  exact ⟨(j.l0.trans_lt j.lt).trans v.1,v.2⟩
#print axioms stationaryGap
end Gravity
