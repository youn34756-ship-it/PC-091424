import PenScale
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {R S : ℝ → ℝ} {w μ V : ℝ}

structure Stationary (w μ : ℝ) (R : ℝ → ℝ) : Prop where
  adm : Admissible R
  pos : 0 < size R
  variational : ConeTest (fun x => R x*(fieldAt w x (R x)-μ)) R

def LevelUnique (w : ℝ) : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ R S : ℝ → ℝ, Stationary w μ R → Stationary w μ S → EqOn R S unitH

theorem stationaryBest (hw : 0 < w) (hw' : w < 1) (a : Admissible R)
    (v : 0 < size R) (b : BestRadius w R) : Stationary w (multiplier w R) R :=
  ⟨a,v,firstVariation hw hw' a v b⟩

theorem stationaryPenalty (hw : 0 < w) (hw' : w < 1) (a : Admissible R)
    (v : 0 < size R) (s : Admissible S) (p : PenBest w (multiplier w R) S) :
    Stationary w (multiplier w R) S := by
  have y := penPositive hw hw' a v s p
  rw [←correctMultiplier hw hw' s y p]
  exact stationaryBest hw hw' s y p.best

theorem scoreAgree (e : EqOn R S unitH) (w μ : ℝ) : score w μ R = score w μ S := by
  have l : loss w R =ᵐ[dx] loss w S :=
    closedAE.mono fun x hx => congrArg (both w x) (e hx)
  have k : (fun x => R x^2) =ᵐ[dx] (fun x => S x^2) :=
    closedAE.mono fun _ hx => congrArg (fun r : ℝ => r^2) (e hx)
  unfold score attraction
  rw [sizeDx,sizeDx,integral_congr_ae l,integral_congr_ae k]

theorem uniqueTransfer (hw : 0 < w) (hw' : w < 1) (u : LevelUnique w)
    (a : Admissible R) (v : 0 < size R) (b : BestRadius w R)
    (s : Admissible S) (k : size S = size R) (best : BestRadius w S) : EqOn R S unitH := by
  have g := stationaryBest hw hw' a v b
  have m : 0 < multiplier w R := div_pos (totalPos hw hw' a v) v
  obtain ⟨T,t,p⟩ := penExists hw hw' m
  have e := u _ m R T g (stationaryPenalty hw hw' a v t p)
  have pe : PenBest w (multiplier w R) S := by
    have i := scoreAgree e w (multiplier w R)
    have j : score w (multiplier w R) R = score w (multiplier w R) S := by
      unfold score
      rw [k,le_antisymm (best R a k.symm) (b S s k)]
    intro B hb
    exact (p B hb).trans_eq (i.symm.trans j)
  exact u _ m R S g (stationaryPenalty hw hw' a v s pe)

/-- The all-volume reduced statement, conditional on the two global
level-curve and stationary-branch results in the manuscript. -/
theorem allVolumes (hw : 0 < w) (hw' : w < 1) (v : 0 < V)
    (geometry : LevelGeometry w) (uniqueness : LevelUnique w) :
    ∃ R : ℝ → ℝ, Admissible R ∧ size R = V ∧ SingleProfile w R ∧ BestRadius w R ∧
      ∀ S : ℝ → ℝ, Admissible S → size S = V → ¬ EqOn R S unitH →
        attraction w S < attraction w R := by
  obtain ⟨R,a,e,b⟩ := bestExists hw hw' v
  have p : 0 < size R := e.symm ▸ v
  refine ⟨R,a,e,optimizerStructure hw hw' geometry a p b,b,?_⟩
  intro S s k ne
  apply lt_of_not_ge
  intro z
  have best : BestRadius w S := fun X x t => (b X x (t.trans (k.trans e.symm))).trans z
  exact ne (uniqueTransfer hw hw' uniqueness a p b s (k.trans e.symm) best)
#print axioms allVolumes
end Gravity
