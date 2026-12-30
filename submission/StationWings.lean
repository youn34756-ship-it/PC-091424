import StationSummit
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}
variable {R Q P D : ℝ → ℝ}

theorem gapNear (pot : Potential F R P D Q) (g : Gap P D R l r)
    (h : ∀ x ∈ Ioo l r, 0 < P x) (hx : x ∈ Ioo l r) :
    (∃ z ∈ Ioo l x, 0 < Q z) ∧ ∃ z ∈ Ioo x r, 0 < Q z := by
  have a := g.l0.trans_lt hx.1
  have b := hx.2.trans_le g.r1
  constructor
  · obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope P D hx.1
      (pot.cp.mono (Icc_subset_Icc g.l0 b.le))
      (fun z hz => pot.dp z (Ioo_subset_Ioo g.l0 b.le hz))
    obtain ⟨z,hz,k⟩ := exists_hasDerivAt_eq_slope D Q hy.1
      (pot.cd.mono (Icc_subset_Icc g.l0 (hy.2.trans b).le))
      (fun z hz => pot.dd z (Ioo_subset_Ioo g.l0 (hy.2.trans b).le hz))
    refine ⟨z,⟨hz.1,hz.2.trans hy.2⟩,?_⟩
    rw [k,g.dl,sub_zero,e,g.pl,sub_zero]
    exact div_pos (div_pos (h _ hx) (sub_pos.mpr hx.1)) (sub_pos.mpr hy.1)
  obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope P D hx.2
    (pot.cp.mono (Icc_subset_Icc a.le g.r1))
    (fun z hz => pot.dp z (Ioo_subset_Ioo a.le g.r1 hz))
  obtain ⟨z,hz,k⟩ := exists_hasDerivAt_eq_slope D Q hy.2
    (pot.cd.mono (Icc_subset_Icc (a.trans hy.1).le g.r1))
    (fun z hz => pot.dd z (Ioo_subset_Ioo (a.trans hy.1).le g.r1 hz))
  refine ⟨z,⟨hy.1.trans hz.1,hz.2⟩,?_⟩
  rw [k,g.dr,zero_sub,e,g.pr,zero_sub,neg_div (r-x),neg_neg]
  exact div_pos (div_pos (h _ hx) (sub_pos.mpr hx.2)) (sub_pos.mpr hy.2)

theorem gapWings (h : TwoCaps w m F a b) (k : Summits F U V a b) (g : goodTilt (s,u))
    (pot : Potential F R P D (stationQ w m R)) (j : Gap P D R l r)
    (z : ∀ x ∈ Ioo l r, 0 < P x)
    (free : ∀ y ∈ Ioo (0:ℝ) l ∪ Ioo r 1, R y = F y)
    (sup : ∀ x ∈ unitH, R x ≤ tilted (s,u) x)
    (line : ∀ y ∈ Icc l r, R y = tilted (s,u) y) :
    Wings w m (U s) (V s) (s,u) l r := by
  obtain ⟨i,q⟩ := gapSummits h k g pot j line
  obtain ⟨v,t,wg,_,_⟩ := k.wings h g i q
  obtain ⟨o,y,uv,tt,t1⟩ := wg.edges
  have off (x : ℝ) (hx : x ∈ inside) (g' : x < l ∨ r < x) : rawQ w m (s,u) x ≤ 0 := by
    have e := free x (g'.imp (fun b => ⟨hx.1,b⟩) (fun b => ⟨b,hx.2⟩))
    have a := Ioo_subset_Icc_self hx
    exact le_of_not_gt fun b => ((rawPosIff h g a).1.mp b).not_ge (e ▸ sup x a)
  have insidePos (x : ℝ) (hx : x ∈ Ioo l r) (p : 0 < stationQ w m R x) :
      0 < rawQ w m (s,u) x := by
    unfold stationQ at p
    rw [line x (Ioo_subset_Icc_self hx)] at p
    exact p
  have left : l = v := by
    rcases lt_trichotomy l v with e|e|e
    · obtain ⟨x,lx,xv⟩ := exists_between (lt_min e j.lt)
      obtain ⟨d,f⟩ := lt_min_iff.mp xv
      obtain ⟨a,ha,p⟩ := (gapNear pot j z ⟨lx,f⟩).1
      have ar := ha.2.trans f
      exact False.elim ((wg.neg a ⟨j.l0.trans_lt ha.1,ar.trans_le j.r1⟩
        (Or.inl (ha.2.trans d))).not_ge (insidePos a ⟨ha.1,ar⟩ p).le)
    · exact e
    obtain ⟨x,vx,xl⟩ := exists_between (lt_min e y)
    obtain ⟨d,f⟩ := lt_min_iff.mp xl
    have xt := (f.trans uv).trans tt
    exact False.elim ((off x ⟨o.trans vx,xt.trans t1⟩ (Or.inl d)).not_gt (wg.pos x vx xt (Or.inl f.le)))
  have right : r = t := by
    rcases lt_trichotomy r t with e|e|e
    · obtain ⟨x,hx,xt⟩ := exists_between (max_lt e tt)
      obtain ⟨d,f⟩ := max_lt_iff.mp hx
      have vx := (y.trans uv).trans f
      exact False.elim ((off x ⟨o.trans vx,xt.trans t1⟩ (Or.inr d)).not_gt (wg.pos x vx xt (Or.inr f.le)))
    · exact e
    obtain ⟨x,hx,xr⟩ := exists_between (max_lt e j.lt)
    obtain ⟨d,f⟩ := max_lt_iff.mp hx
    obtain ⟨a,ha,p⟩ := (gapNear pot j z ⟨f,xr⟩).2
    have la := f.trans ha.1
    exact False.elim ((wg.neg a ⟨j.l0.trans_lt la,ha.2.trans_le j.r1⟩
      (Or.inr (d.trans ha.1))).not_ge (insidePos a ⟨la,ha.2⟩ p).le)
  rwa [left,right]
#print axioms gapWings
end Gravity
