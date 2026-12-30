import Rearrange
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {A B : Set Body} {a b x y z u v w V : ℝ} {R S : ℝ → ℝ}

variable {G ρ : ℝ}

/-- Coordinates in Body are (height, horizontal pair). -/
def poleKernel (i : ℝ) (p : Body) :=
  |p.1-i| / (√(p.2.1^2+p.2.2^2+(p.1-i)^2))^3

def gravity (G ρ i : ℝ) (A : Set Body) := G*ρ*∫ p in A, poleKernel i p

def goalValue (G ρ w : ℝ) (A : Set Body) :=
  w*gravity G ρ 0 A+(1-w)*gravity G ρ 1 A

theorem poleNonneg (i : ℝ) (p : Body) : 0 ≤ poleKernel i p := by
  unfold poleKernel; positivity

theorem kernelSplit (p : Body) (hp : p.1 ∈ unitH) (w : ℝ) :
    gravityField w p = w*poleKernel 0 p + (1-w)*poleKernel 1 p := by
  unfold gravityField fieldAt pull poleKernel
  rw [radSq,sub_zero,abs_of_nonneg hp.1,abs_of_nonpos (sub_nonpos.mpr hp.2),neg_sub,
      show (p.1-1)^2=(1-p.1)^2 by ring]
  ring

theorem poleIntegrable (h : Solid A) (hw : 0 < w) (hw' : w < 1) :
    IntegrableOn (poleKernel 0) A ∧ IntegrableOn (poleKernel 1) A := by
  have j : IntegrableOn (gravityField w) A :=
    (integrable_indicator_iff h.compact.measurableSet).mp (bodyInt h hw hw')
  have k (i : ℝ) : Measurable (poleKernel i) := by unfold poleKernel;fun_prop
  constructor
  · apply (j.const_mul w⁻¹).mono' (k 0).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) h.compact.measurableSet] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (poleNonneg _ _),le_inv_mul_iff₀ hw,kernelSplit p (h.slab p hp)]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hw'.le) (poleNonneg _ _))
  apply (j.const_mul (1-w)⁻¹).mono' (k 1).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) h.compact.measurableSet] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (poleNonneg _ _),le_inv_mul_iff₀ (sub_pos.mpr hw'),
    kernelSplit p (h.slab p hp)]
  exact le_add_of_nonneg_left (mul_nonneg hw.le (poleNonneg _ _))

theorem goalEq (h : Solid A) (hw : 0 < w) (hw' : w < 1) (G ρ : ℝ) :
    goalValue G ρ w A = G*ρ*bodyScore w A := by
  obtain ⟨i,j⟩ := poleIntegrable h hw hw'
  have e : gravityField w =ᵐ[volume.restrict A] fun p => w*poleKernel 0 p+(1-w)*poleKernel 1 p :=
    (ae_restrict_mem h.compact.measurableSet).mono fun p hp => kernelSplit p (h.slab p hp) w
  unfold goalValue gravity bodyScore
  rw [integral_congr_ae e,integral_add (i.const_mul w) (j.const_mul (1-w)),
    integral_const_mul,integral_const_mul]
  ring

theorem revolveEq (e : EqOn R S unitH) : revolve R = revolve S := by
  ext p
  exact ⟨fun h => ⟨h.1,h.2.trans_eq (e h.1)⟩,fun h => ⟨h.1,h.2.trans_eq (e h.1).symm⟩⟩

theorem solidSolution (hw : 0 < w) (hw' : w < 1) (v : 0 < V) (g : 0 < G) (d : 0 < ρ) :
    ∃ R : ℝ → ℝ, Admissible R ∧ SingleProfile w R ∧
      Solid (revolve R) ∧ volume.real (revolve R) = V ∧
      ∀ B : Set Body, Solid B → volume.real B = V → B ≠ revolve R →
        goalValue G ρ w B < goalValue G ρ w (revolve R) := by
  obtain ⟨R,h,k,j,_,f⟩ := radiusSolution hw hw' (div_pos v Real.pi_pos)
  have r := revolveSolid h
  refine ⟨R,h,j,r,by rw [revolveVolume h,k,mul_div_cancel₀ _ Real.pi_pos.ne'],?_⟩
  intro B b e ne
  obtain ⟨S,l,o,q,t⟩ := strictRearrangement b (v.trans_eq e.symm) hw hw'
  rw [goalEq b hw hw',goalEq r hw hw',revolveAttraction h hw hw']
  apply mul_lt_mul_of_pos_left _ (mul_pos g d)
  by_cases eq : EqOn R S unitH
  · have y := revolveEq eq
    rw [←revolveAttraction h hw hw',y,revolveAttraction l hw hw']
    exact q.lt_of_ne (fun u => ne ((t u).trans y.symm))
  have z : size S = V/π := (eq_div_iff Real.pi_pos.ne').mpr (by linarith)
  exact q.trans_lt (mul_lt_mul_of_pos_right (f S l z eq) (by positivity))
#print axioms poleIntegrable
#print axioms solidSolution
end Gravity
