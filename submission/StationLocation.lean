import StationWings
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}
variable {R Q P D : ℝ → ℝ}

theorem gapPair (pot : Potential F R P D (stationQ w m R)) (j : Gap P D R l r)
    (line : ∀ y ∈ Icc l r, R y = tilted (s,u) y)
    (i : Wings w m (U s) (V s) (s,u) l r) : Paired w m U V s u := by
  have f := Icc_subset_Icc j.l0 j.r1
  have c := rawContinuous w m i.valid
  have d (z : ℝ) (hz : z ∈ Ioo l r) : HasDerivAt D (rawQ w m (s,u) z) z := by
    have v := pot.dd _ (Ioo_subset_Ioo j.l0 j.r1 hz)
    unfold stationQ at v
    rw [line z (Ioo_subset_Icc_self hz)] at v
    exact v
  have e (z : ℝ) (hz : z ∈ Ioo l r) :
      HasDerivAt (fun x => x*D x-P x) (z*rawQ w m (s,u) z) z := by
    apply (((hasDerivAt_id' z).mul (d z hz)).sub
      (pot.dp _ (Ioo_subset_Ioo j.l0 j.r1 hz))).congr_deriv
    ring
  have j0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le j.lt.le
    (pot.cd.mono f) d (c.intervalIntegrable _ _)
  have j1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le j.lt.le
    ((continuousOn_id.mul (pot.cd.mono f)).sub (pot.cp.mono f)) e
    ((continuous_id'.mul c).intervalIntegrable _ _)
  refine ⟨i.valid.1,i.valid.2,?_,?_⟩
  · unfold tiltMom
    rw [i.rawMoment]
    simpa [j.dr,j.dl] using j0
  unfold tiltMom
  rw [i.rawMoment]
  simpa [j.dr,j.dl,j.pr,j.pl] using j1

theorem closeExterior (c : ContinuousOn R unitH) (f : Continuous F)
    (hl : 0 ≤ l) (hr : r ≤ 1) (d : l < r) (k : EqOn R F (Ioo l r)) :
    EqOn R F (Icc l r) := by
  have z := (c.sub f.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x:=(0:ℝ)))
  have i : Ioo l r ⊆ unitH := Ioo_subset_Icc_self.trans (Icc_subset_Icc hl hr)
  have e : closure (Ioo l r) ⊆ _ := z.closure_subset_iff.mpr
    (fun _ hx => ⟨i hx,sub_eq_zero.mpr (k hx)⟩)
  rw [closure_Ioo d.ne] at e
  exact fun _ hx => sub_eq_zero.mp (e hx).2

theorem stationaryLocation (w : ℝ) : StationaryLocation w := by
  intro m a b F U V h ne k R g
  have pot := stationaryComp h g
  obtain ⟨l,r,j,z,f⟩ := stationaryGap h g ne pot
  obtain ⟨s,u,i,d,line⟩ := tiltedLine h g j
  have e := gapWings h k i pot.toPotential j z f d line
  have q := gapPair pot.toPotential j line e
  refine ⟨s,u,l,r,q,e,?_⟩
  intro x hx
  split
  next y => exact line x y
  next y =>
    obtain ⟨i,b,c,g',v⟩ := e.edges
    rcases not_and_or.mp y with o|o
    · exact closeExterior g.adm.cont h.cont le_rfl (j.lt.le.trans j.r1) i
        (fun x hx => f x (.inl hx)) ⟨hx.1,(lt_of_not_ge o).le⟩
    exact closeExterior g.adm.cont h.cont (j.l0.trans j.lt.le) le_rfl v
      (fun x hx => f x (.inr hx)) ⟨(lt_of_not_ge o).le,hx.2⟩

theorem stationaryUnique (hw : 0 < w) (hw' : w < 1) : LevelUnique w :=
  tiltLevel hw hw' (rootGeometry w) (stationaryLocation w)

#print axioms stationaryLocation
#print axioms stationaryUnique
end Gravity
