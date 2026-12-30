import SlopeLimit
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {R S : ℝ → ℝ} {w : ℝ}

def firstForce (w : ℝ) (R : ℝ → ℝ) (x : ℝ) :=
  R x * (fieldAt w x (R x)-multiplier w R)

theorem forceEq (w : ℝ) (R S : ℝ → ℝ) :
    (fun x => firstForce w R x*S x) =
    fun x => slopeTest w R S 0 x - multiplier w R * (R x * S x) := by
  funext x
  simp only [firstForce,slopeTest,enlarged,zero_mul,add_zero]
  ring

theorem forceValue (hw : 0 < w) (hw' : w < 1) (h : Admissible R) (k : Admissible S)
    (v : 0 < size R) (opt : BestRadius w R) :
    Integrable (fun x => firstForce w R x*S x) dx ∧
    dualVal (firstForce w R) S = (∫ x, slopeTest w R S 0 x ∂dx)-multiplier w R*pairing R S := by
  have f := (slopeLimit hw hw' h k v opt).1
  have g := (pairInt h.cont k.cont).const_mul (multiplier w R)
  constructor
  · rw [forceEq]
    exact f.sub g
  · unfold dualVal pairing
    rw [←dxUnit,forceEq,integral_sub f g,integral_const_mul]

theorem firstVariation (hw : 0 < w) (hw' : w < 1) (h : Admissible R)
    (v : 0 < size R) (opt : BestRadius w R) : ConeTest (firstForce w R) R := by
  constructor
  · have a : Admissible (fun _ => 1) := ⟨continuousOn_const,concaveOn_const _ h.conc.1,
        fun _ _ => zero_le_one⟩
    have i := (forceValue hw hw' h a v opt).1
    simpa only [mul_one,dxUnit,IntegrableOn] using i
  · rw [(forceValue hw hw' h h v opt).2]
    have b : pairing R R = size R := by simp only [pairing,sizeDx,pow_two]
    have e : slopeTest w R R 0 = radialLoad w R := by
      funext z
      simp [slopeTest,enlarged,radialLoad,pow_two]
    rw [b,e,multiplier,div_mul_cancel₀ _ v.ne']
    exact sub_self _
  · intro S c j n
    have a : Admissible S := ⟨c,j,n⟩
    rw [(forceValue hw hw' h a v opt).2]
    exact sub_nonpos.mpr (slopeLimit hw hw' h a v opt).2

def LevelGeometry (w : ℝ) : Prop :=
  ∀ m : ℝ, 0 < m → ∀ F : ℝ → ℝ, Continuous F →
    (∀ x ∈ unitH, IsRadius w m x (F x)) → OuterCaps F

def SingleProfile (w : ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ l r m t a : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧ 0 < m ∧
      (∀ x ∈ Ioo l r, R x = t*x+a) ∧
      ∀ x ∈ Ioo (0:ℝ) l ∪ Ioo r 1, fieldAt w x (R x) = m

/-- First variation, complementarity and the component count for fixed volume.
Only the geometry of the unconstrained level curves is supplied separately. -/
theorem optimizerStructure (hw : 0 < w) (hw' : w < 1)
    (caps : LevelGeometry w) (h : Admissible R)
    (v : 0 < size R) (opt : BestRadius w R) : SingleProfile w R := by
  have p : 0 < multiplier w R := div_pos (totalPos hw hw' h v) v
  obtain ⟨l,r,t,a,b,d,e,f,g⟩ := stationaryStructure hw hw' p (caps _ p)
    h.cont h.conc h.nn (positiveRadius h v) (firstVariation hw hw' h v opt) (fun _ _ => rfl)
  exact ⟨l,r,_,t,a,b,d,e,p,f,g⟩
#print axioms firstVariation
#print axioms optimizerStructure
end Gravity
