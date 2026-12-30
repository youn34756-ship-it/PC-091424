import TiltChord
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}

theorem Summits.wings (h : TwoCaps w m F a b) (k : Summits F U V a b)
    (g : goodTilt (s,u))
    (pl : 0 < rawQ w m (s,u) (U s)) (pr : 0 < rawQ w m (s,u) (V s)) :
    ∃ l r, Wings w m (U s) (V s) (s,u) l r ∧
      rawQ w m (s,u) l = 0 ∧ rawQ w m (s,u) r = 0 := by
  obtain ⟨i,j,z⟩ := k.order h g.1
  change 0 ≤ U s at i
  change V s ≤ 1 at z
  have t := (k.left s g.1).2.domain.2
  have d := (k.right s g.1).2.domain.1
  have c := (rawContinuous w m g)
  obtain ⟨n,f⟩ := rawEnds h g
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc i c.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨n.le,pl.le⟩)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' z c.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨f.le,pr.le⟩)
  have h0 := hl.1.lt_of_ne (fun e => n.ne (e.symm ▸ el))
  have h1 := hr.2.lt_of_ne (fun e => f.ne (e ▸ er))
  have x := hl.2.lt_of_ne (fun e => pl.ne' (e ▸ el))
  have y := hr.1.lt_of_ne (fun e => pr.ne' (e.symm ▸ er))
  have L {X Y Z : ℝ} := capBetween (x:=X) (y:=Y) (z:=Z) h g (Icc_subset_Icc le_rfl (h.edges.2.1.trans h.edges.2.2).le)
    h.left.concaveOn
  have R {X Y Z : ℝ} := capBetween (x:=X) (y:=Y) (z:=Z) h g (Icc_subset_Icc (h.edges.1.trans h.edges.2.1).le le_rfl)
    h.right.concaveOn
  refine ⟨l,r,⟨g,⟨h0,x,j,y,h1⟩,?_,?_⟩,el,er⟩
  · intro q hq e
    rcases e with v|v
    · by_contra! pos
      exact (L ⟨hq.1.le,(v.trans x).le.trans t⟩ ⟨i,t⟩ v x pos pl.le (Or.inr pl)).ne' el
    by_contra! pos
    exact (R ⟨d,z⟩ ⟨d.trans (y.trans v).le,hq.2.le⟩ y v pr.le pos (Or.inl pr)).ne' er
  intro q lq qr e
  rcases e with v|v
  · rcases v.eq_or_lt with u|u
    · rwa [u]
    exact L ⟨h0.le,x.le.trans t⟩ ⟨i,t⟩ lq u el.ge pl.le (Or.inr pl)
  rcases v.eq_or_lt with u|u
  · rwa [←u]
  exact R ⟨d,z⟩ ⟨d.trans y.le,h1.le⟩ u qr pr.le er.ge (Or.inl pr)
#print axioms Summits.wings
end Gravity
