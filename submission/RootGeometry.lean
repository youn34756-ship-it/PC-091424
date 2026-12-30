import TiltMinimum
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}

theorem rootGeometry (w : ℝ) : RootGeometry w := by
  intro m a b F U V h k s u g
  obtain ⟨l,r,d,e,i,j⟩ := g.pulse h k
  have t : goodTilt (s,u) := i.valid
  have c := rawContinuous w m t
  obtain ⟨z,y⟩ := j.close c
  obtain ⟨l0,_,_,_,r1⟩ := i.edges
  obtain ⟨n,⟨dn,ne⟩,nmin,nlow⟩ := pulseMin j t l0 r1
  have f : moment 0 (cutQ w m (U s) (V s) (s,u)) = 0 := g.2.2.1
  rw [i.rawMoment] at f
  simp only [pow_zero,one_mul] at f
  obtain ⟨Z,p,⟨dp,pe⟩,dz,zp,left,right⟩ := j.split c f
  have ld := j.ld
  have er := j.er
  have hu := g.2.1
  have hu' : 0 < u+u*s := by nlinarith [mul_lt_mul_of_pos_left g.1 hu]
  refine ⟨l,r,d,p,e,n,1-n,Z,fun x => -Z (1-x),i,?_,?_⟩
  · exact ⟨hu,hu',l0,ld,dp,by linarith,dn.le,by linarith,h.hw,h.hw',nmin,nlow,j.zl,
      z,fun x hx => j.minus x ⟨hx.1,hx.2.trans pe.le⟩,fun x _ => dz x,left,zp⟩
  · refine ⟨hu',by linarith,by linarith,by linarith,by linarith,by linarith,
      by linarith,by linarith,sub_pos.mpr h.hw',by linarith [h.hw],
      flipMinimum nmin,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [flipAlong,sub_sub_cancel];exact nlow
    · rw [flipResid,sub_sub_cancel];exact j.zr
    · intro x hx
      rw [flipResid]
      exact y (1-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    · intro x hx
      rw [flipResid]
      exact j.minus (1-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    · intro x _
      exact flipPrimitive dz x
    · intro x hx
      exact neg_nonneg.mpr (right (1-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    · rw [sub_sub_cancel,zp,neg_zero]

theorem uniquePair (h : TwoCaps w m F a b) (k : Summits F U V a b)
    (p : Paired w m U V s u) (q : Paired w m U V t v) : s = t ∧ u = v :=
  h.unique k (rootGeometry w m a b F U V h k) p q

theorem singleRemaining {W : ℝ} (hw : 0 < w) (hw' : w < 1) (v : 0 < W)
    (k : StationaryLocation w) :
    ∃ R : ℝ → ℝ, Admissible R ∧ size R = W ∧ SingleProfile w R ∧ BestRadius w R ∧
      ∀ S : ℝ → ℝ, Admissible S → size S = W → ¬ EqOn R S unitH →
        attraction w S < attraction w R :=
  tiltReduction hw hw' v (rootGeometry w) k
#print axioms rootGeometry
#print axioms uniquePair
#print axioms singleRemaining
end Gravity
