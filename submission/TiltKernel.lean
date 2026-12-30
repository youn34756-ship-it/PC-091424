import TiltUnique
import BeltIntegral
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}

abbrev Tilt := ℝ × ℝ
def tilted (p : Tilt) (z : ℝ) := p.2*p.1*z+p.2
def goodTilt (p : Tilt) := -1 < p.1 ∧ 0 < p.2

theorem tiltHeight {p : Tilt} (e : goodTilt p) (h : x ∈ unitH) : 0 < tilted p x := by
  have a : 0 < p.1*x+1 := by
    rcases lt_or_eq_of_le h.1 with g|g
    · nlinarith [mul_lt_mul_of_pos_right e.1 g,h.2]
    · rw [←g];norm_num
  unfold tilted
  nlinarith [mul_pos e.2 a]

theorem tiltBox {p : Tilt} (h : goodTilt p) :
    ∃ S ∈ 𝓝 p, IsCompact S ∧ ∀ q ∈ S, goodTilt q := by
  obtain ⟨a,u,v⟩ := exists_between h.1
  obtain ⟨b,i,j⟩ := exists_between h.2
  exact ⟨Icc a (p.1+1) ×ˢ Icc b (p.2+1), prod_mem_nhds (Icc_mem_nhds v (by linarith))
    (Icc_mem_nhds j (by linarith)),isCompact_Icc.prod isCompact_Icc,
    fun q hq => ⟨u.trans_le hq.1.1,i.trans_le hq.2.1⟩⟩

def rawQ (w m : ℝ) (p : Tilt) (x : ℝ) := residual w m (p.2*p.1) p.2 x
def secQ (w m : ℝ) (p q : Tilt) (x : ℝ) :=
  m-fieldAt w x (tilted q x) + tilted p x *
    (w*crossRate x (tilted p x) (tilted q x)+(1-w)*crossRate (1-x) (tilted p x) (tilted q x))

variable {p q : Tilt}

theorem rawEq (w m : ℝ) (p : Tilt) (x : ℝ) :
    rawQ w m p x = tilted p x*(fieldAt w x (tilted p x)-m) := rfl

theorem secDiff (hp : goodTilt p) (hq : goodTilt q) (hx : x ∈ unitH) (w m : ℝ) :
    rawQ w m p x-rawQ w m q x = secQ w m p q x*(tilted q x-tilted p x) := by
  have a := tiltHeight hp hx
  have b := tiltHeight hq hx
  rw [rawEq,rawEq]
  unfold secQ fieldAt
  linear_combination tilted p x*w*crossDiff a b x + tilted p x*(1-w)*crossDiff a b (1-x)

theorem secDiag (hp : goodTilt p) (hx : x ∈ unitH) (w m : ℝ) :
    secQ w m p p x = beltLoss w m (p.2*p.1) p.2 x := by
  unfold secQ
  rw [crossDiag _ (tiltHeight hp hx),crossDiag _ (tiltHeight hp hx)]
  unfold beltLoss along tilted
  ring

theorem rawSmooth (w m : ℝ) (hp : goodTilt p) (hx : x ∈ unitH) :
    ContinuousAt (fun y : Tilt × ℝ => rawQ w m y.1 y.2) (p,x) := by
  have h := tiltHeight hp hx
  simp only [rawEq]
  have c : Continuous (fun y : Tilt × ℝ => tilted y.1 y.2) := by unfold tilted;fun_prop
  unfold fieldAt pull
  fun_prop (disch := positivity)

theorem secSmooth (w m : ℝ) (hp : goodTilt p) (hq : goodTilt q) (hx : x ∈ unitH) :
    ContinuousAt (fun y : Tilt × ℝ => secQ w m p y.1 y.2) (q,x) := by
  have a := tiltHeight hp hx
  have b := tiltHeight hq hx
  have c : Continuous (fun y : Tilt × ℝ => tilted y.1 y.2) := by unfold tilted;fun_prop
  have d : Continuous (fun y : Tilt × ℝ => tilted p y.2) := by unfold tilted;fun_prop
  unfold secQ crossRate fieldAt pull
  dsimp only
  fun_prop (disch := positivity)

theorem tiltBound (hp : goodTilt p) {f : Tilt → ℝ → ℝ}
    (h : ∀ q, goodTilt q → ∀ x ∈ unitH, ContinuousAt (Function.uncurry f) (q,x)) :
    ∃ C, ∀ᶠ q in 𝓝 p, ∀ x ∈ unitH, ‖f q x‖ ≤ C := by
  obtain ⟨S,i,k,l⟩ := tiltBox hp
  have c : ContinuousOn (Function.uncurry f) (S ×ˢ unitH) := fun y hy =>
    (h _ (l _ hy.1) _ hy.2).continuousWithinAt
  obtain ⟨C,hC⟩ := (k.prod isCompact_Icc).exists_bound_of_continuousOn c
  exact ⟨C,Filter.eventually_of_mem i fun q hq x hx => hC (q,x) ⟨hq,hx⟩⟩
#print axioms secDiff
#print axioms secSmooth
end Gravity
