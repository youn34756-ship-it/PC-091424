import Trim
open Set
noncomputable section
namespace Gravity
set_option maxHeartbeats 2400000
variable {R : ℝ → ℝ} {l c p δ : ℝ}
def variation (R : ℝ → ℝ) (p δ l c z : ℝ) :=
  tipped R (p+δ) (min z l)+tipped R p (max z c)+
    (p+tipped R p c-tipped R (p+δ) l)*z-tipped R p c

def tent (c z : ℝ) := min z c-c*z

theorem varConcave (h : ConcaveOn ℝ unitH R) (hl : l ∈ unitH) (hc : c ∈ unitH)
    (m : IsMaxOn (tipped R p) unitH c) (k : IsMaxOn (tipped R (p+δ)) unitH l) :
    ConcaveOn ℝ unitH (variation R p δ l c) := by
  have g := (trimLeft (tipConcave h _) hl k).add (trimRight (tipConcave h _) hc m)
  refine ⟨g.1,?_⟩
  intro x hx y hy a b ha hb e
  have z := g.2 hx hy ha hb e
  simp only [Pi.add_apply,smul_eq_mul,variation] at z ⊢
  linarith [congrArg (fun u : ℝ => u*tipped R p c) e]

theorem varCont (cr : ContinuousOn R unitH) (hl : l ∈ unitH) (hc : c ∈ unitH) (p δ : ℝ) :
    ContinuousOn (variation R p δ l c) unitH := by
  have a : ContinuousOn (fun z => R (min z l)) unitH :=
    cr.comp (continuous_id.min continuous_const).continuousOn (fun _ hz => minMemH hz hl)
  have b : ContinuousOn (fun z => R (max z c)) unitH :=
    cr.comp (continuous_id.max continuous_const).continuousOn (fun _ hz => maxMemH hz hc)
  unfold variation tipped
  exact (((a.sub (continuousOn_const.mul (continuous_id.min continuous_const).continuousOn)).add
    (b.sub (continuousOn_const.mul (continuous_id.max continuous_const).continuousOn))).add
    (continuousOn_const.mul continuousOn_id)).sub continuousOn_const

theorem varNonnegative (h : ConcaveOn ℝ unitH R) (hl : l ∈ unitH) (hc : c ∈ unitH)
    (m : IsMaxOn (tipped R p) unitH c) (k : IsMaxOn (tipped R (p+δ)) unitH l)
    (nn : ∀ z ∈ unitH, 0 ≤ R z) (z : ℝ) (hz : z ∈ unitH) :
    0 ≤ variation R p δ l c z := by
  have o : (0:ℝ) ∈ unitH := left_mem_Icc.mpr zero_le_one
  have i : (1:ℝ) ∈ unitH := right_mem_Icc.mpr zero_le_one
  have a : variation R p δ l c 0 = R 0 := by
    unfold variation tipped
    rw [min_eq_left hl.1,max_eq_right hc.1]
    ring
  have b : variation R p δ l c 1 = R 1 := by
    unfold variation tipped
    rw [min_eq_right hl.2,max_eq_left hc.2]
    ring
  have g := (varConcave h hl hc m k).2 o i (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel 1 z)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,a,b] at g
  exact (add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (nn 0 o)) (mul_nonneg hz.1 (nn 1 i))).trans g

theorem varError (h : ConcaveOn ℝ unitH R) (hl : l ∈ unitH) (hc : c ∈ unitH) (lc : l ≤ c) (d : 0 < δ)
    (m : IsMaxOn (tipped R p) unitH c) (k : IsMaxOn (tipped R (p+δ)) unitH l)
    (z : ℝ) (hz : z ∈ unitH) :
    |R z - variation R p δ l c z - δ*tent c z| ≤ δ*(c-l) := by
  have a : tipped R p l ≤ tipped R p c := m hl
  have b : tipped R (p+δ) c ≤ tipped R (p+δ) l := k hc
  have g : tipped R p z ≤ tipped R p c := m hz
  have f : tipped R (p+δ) z ≤ tipped R (p+δ) l := k hz
  have u := mul_le_mul_of_nonneg_right a hz.1
  have v := mul_le_mul_of_nonneg_right b hz.1
  have q := mul_nonneg (mul_nonneg d.le (sub_nonneg.mpr lc)) (sub_nonneg.mpr hz.2)
  have r := mul_nonneg d.le (sub_nonneg.mpr lc)
  unfold variation tent
  rcases le_total z l with zl|lz
  · rw [min_eq_left zl,max_eq_right (zl.trans lc),min_eq_left (zl.trans lc)]
    unfold tipped at *
    rw [abs_le]
    constructor <;> linarith
  rw [min_eq_right lz]
  rcases le_total z c with zc|cz
  · rw [max_eq_right zc,min_eq_left zc]
    have lq := toPeak (tipConcave h p) hc m hl lz zc
    unfold tipped at *
    rw [abs_le]
    constructor <;> linarith [mul_nonneg d.le (sub_nonneg.mpr zc)]
  rw [max_eq_left cz,min_eq_right cz]
  unfold tipped at *
  rw [abs_le]
  constructor <;> linarith
#print axioms varError
#print axioms varConcave
end Gravity
