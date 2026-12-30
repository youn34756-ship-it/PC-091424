import StationLine
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}
variable {R Q P D : ℝ → ℝ}

theorem summitInside (h : TwoCaps w m F a b) (k : Summits F U V a b) (hs : -1 < s)
    (hu : 0 < u) (i : 0 ≤ l) (j : r ≤ 1) (hx : x ∈ Ioo l r)
    (left : rawQ w m (s,u) l < 0) (right : rawQ w m (s,u) r < 0)
    (pos : 0 < rawQ w m (s,u) x) :
    ∃ y ∈ Ioo l r, 0 < rawQ w m (s,u) y ∧ (y = U s ∨ y = V s) := by
  have g : Icc l r ⊆ unitH := Icc_subset_Icc i j
  have c : ContinuousOn (capRatio F s) (Icc l r) :=
    h.cont.continuousOn.div (show ContinuousOn (riseFactor s) (Icc l r) by
      unfold riseFactor;fun_prop) (fun z hz => (risePos hs (g hz)).ne')
  obtain ⟨y,hy,e⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hx.1.trans hx.2).le) c
  have z := Ioo_subset_Icc_self hx
  have q := ((ratioSign h hs hu (g z)).1.mp pos).trans_le (e z)
  have v := (ratioSign h hs hu (g hy)).1.mpr q
  have a := hy.1.lt_of_ne fun d => left.not_ge (d.symm ▸ v.le)
  have b := hy.2.lt_of_ne fun d => right.not_ge (d ▸ v.le)
  exact ⟨y,⟨a,b⟩,v,k.peak h hs ⟨i.trans_lt a,b.trans_le j⟩ (hu.trans q)
    (Filter.eventually_of_mem (Icc_mem_nhds a b) (fun _ ht => e ht))⟩

theorem gapSummits (h : TwoCaps w m F a b) (k : Summits F U V a b) (g : goodTilt (s,u))
    (pot : Potential F R P D Q) (gap : Gap P D R l r)
    (line : ∀ z ∈ Icc l r, R z = tilted (s,u) z) :
    0 < rawQ w m (s,u) (U s) ∧ 0 < rawQ w m (s,u) (V s) := by
  obtain ⟨x,y,z,lx,zr,t⟩ := gapDip pot gap
  have xpos : 0 < rawQ w m (s,u) x :=
    (rawPosIff h g ⟨t.l.le,by linarith [t.uv,t.vx,t.r]⟩).1.mpr
      ((line x ⟨lx.le,by linarith [t.uv,t.vx]⟩).symm.trans_lt t.pu)
  have zpos : 0 < rawQ w m (s,u) z :=
    (rawPosIff h g ⟨by linarith [t.l,t.uv,t.vx],t.r.le⟩).1.mpr
      ((line z ⟨by linarith [t.uv,t.vx],zr.le⟩).symm.trans_lt t.px)
  have y0 := t.l.trans t.uv
  have y1 := t.vx.trans t.r
  have yneg : rawQ w m (s,u) y < 0 :=
    (rawPosIff h g ⟨y0.le,y1.le⟩).2.mpr
      (t.nv.trans_eq (line y ⟨(lx.trans t.uv).le,(t.vx.trans zr).le⟩))
  obtain ⟨left,right⟩ := rawEnds h g
  obtain ⟨i,hi,p,pi⟩ := summitInside h k g.1 g.2 le_rfl y1.le ⟨t.l,t.uv⟩ left yneg xpos
  obtain ⟨j,hj,q,qj⟩ := summitInside h k g.1 g.2 y0.le le_rfl ⟨t.vx,t.r⟩ yneg right zpos
  have ij := hi.2.trans hj.1
  have o : U s < V s := (k.order h g.1).2.1
  rcases pi with e|e <;> rcases qj with f|f <;> subst i j
  · exact (lt_irrefl _ ij).elim
  · exact ⟨p,q⟩
  · exact (o.not_ge ij.le).elim
  · exact (lt_irrefl _ ij).elim
#print axioms gapSummits
end Gravity
