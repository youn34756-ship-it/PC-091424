import TiltScale
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}

variable {I J : ℝ → ℝ → ℝ}

def StableZero (I J : ℝ → ℝ → ℝ) (s u : ℝ) :=
  ∃ A B C : ℝ × ℝ → ℝ, ContinuousAt A (s,u) ∧ ContinuousAt B (s,u) ∧
    ContinuousAt C (s,u) ∧ 0 < A (s,u) ∧ 0 < A (s,u)*C (s,u)-B (s,u)^2 ∧
    ∀ᶠ q in 𝓝 (s,u), I q.1 q.2 = -A q*(q.2-u)-B q*(q.2*q.1-u*s) ∧
                      J q.1 q.2 = -B q*(q.2-u)-C q*(q.2*q.1-u*s)

theorem StableZero.down {L : ℝ → ℝ} (h : StableZero I J s (L s)) (p : -1 < s)
    (g : ∀ t : ℝ, -1 < t → 0 < L t ∧ tiltMass I J t (L t) = 0 ∧ ContinuousAt L t) :
    Downward (fun t => J t (L t)) s := by
  obtain ⟨A,B,C,ca,cb,cc,i,j,e⟩ := h
  have c := (continuousAt_id (x:=s)).prodMk_nhds (g s p).2.2
  have d : ContinuousAt (fun q => A q*C q-B q^2) (s,L s) := by fun_prop
  have k : ContinuousAt (fun q => A q+(s+q.1)*B q+s*q.1*C q) (s,L s) := by fun_prop
  filter_upwards [lt_mem_nhds p,c.eventually e,c.eventually (d.eventually (lt_mem_nhds j)),
    c.eventually (k.eventually (lt_mem_nhds (tiltPositive i j s)))] with t pt eq a b
  have y := (g t pt).2.1
  unfold tiltMass at y
  exact tiltSign (g t pt).1 a b ((div_eq_zero_iff.mp y).resolve_right (g t pt).1.ne') eq.1 eq.2

theorem RadialSystem.unique (r : RadialSystem I J)
    (k : ∀ s u, TiltRoot I J s u → StableZero I J s u)
    (p : TiltRoot I J s u) (q : TiltRoot I J t v) : s = t ∧ u = v := by
  obtain ⟨L,g⟩ := r.scale
  let f (s : ℝ) := J s (L s)
  have c : ContinuousOn f (Ioi (-1)) := by
    intro x hx
    exact ((r.cj x (L x) hx (g x hx).1).comp (f:=fun t => (t,L t))
      (continuousAt_id.prodMk_nhds (g x hx).2.2)).continuousWithinAt
  have d (x : ℝ) (hx : -1 < x) (z : f x = 0) : Downward f x := by
    have a := (div_eq_zero_iff.mp (g x hx).2.1).resolve_right (g x hx).1.ne'
    unfold f at z
    rw [z,mul_zero,add_zero] at a
    exact (k _ _ ⟨hx,(g x hx).1,a,z⟩).down hx g
  have l (x y : ℝ) (h : TiltRoot I J x y) : L x = y := by
    apply (r.anti x h.1).injOn (g x h.1).1 h.2.1
    rw [(g x h.1).2.1]
    simp [tiltMass,h.2.2.1,h.2.2.2]
  have e := onlyZero c d p.1 q.1 (by unfold f;rw [l s u p,p.2.2.2])
    (by unfold f;rw [l t v q,q.2.2.2])
  exact ⟨e,(l s u p).symm.trans ((congrArg L e).trans (l t v q))⟩
#print axioms RadialSystem.unique
end Gravity
