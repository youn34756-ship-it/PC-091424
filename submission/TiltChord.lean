import TiltBlock
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}

theorem rawEnds (h : TwoCaps w m F a b) (g : goodTilt p) :
    rawQ w m p 0 < 0 ∧ rawQ w m p 1 < 0 := by
  have q : pull 1 0 = 1 := by norm_num [pull]
  have e (r : ℝ) : pull 0 r = 0 := by simp [pull]
  have i := tiltHeight g (show (0:ℝ) ∈ unitH from ⟨le_rfl,zero_le_one⟩)
  have j := tiltHeight g (show (1:ℝ) ∈ unitH from ⟨zero_le_one,le_rfl⟩)
  have u := mul_lt_mul_of_pos_left (pullAnti zero_lt_one le_rfl i) (sub_pos.mpr h.hw')
  have v := mul_lt_mul_of_pos_left (pullAnti zero_lt_one le_rfl j) h.hw
  rw [q] at u v
  rw [rawEq,rawEq]
  unfold fieldAt
  rw [sub_zero,sub_self,e,e]
  exact ⟨mul_neg_of_pos_of_neg i (by linarith [h.high,h.hw]),
    mul_neg_of_pos_of_neg j (by linarith [h.high,h.hw'])⟩

theorem rawPosIff (h : TwoCaps w m F a b) (g : goodTilt p) (hx : x ∈ unitH) :
    (0 < rawQ w m p x ↔ tilted p x < F x) ∧
    (rawQ w m p x < 0 ↔ F x < tilted p x) := by
  have r := tiltHeight g hx
  have j := (h.level _ hx).2.2 _ r
  rw [rawEq,mul_pos_iff_of_pos_left r,show ∀ t : ℝ, tilted p x*t < 0 ↔ t < 0 from
    fun t => ⟨fun h => neg_of_mul_neg_right h r.le,fun h => mul_neg_of_pos_of_neg r h⟩,
    sub_pos,sub_neg,j.1,j.2]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem capBetween (h : TwoCaps w m F a b) (g : goodTilt p)
    (i : Icc l r ⊆ unitH) (k : ConcaveOn ℝ (Icc l r) F)
    (hx : x ∈ Icc l r) (hz : z ∈ Icc l r) (xy : x < y) (yz : y < z)
    (u : 0 ≤ rawQ w m p x) (v : 0 ≤ rawQ w m p z)
    (q : 0 < rawQ w m p x ∨ 0 < rawQ w m p z) :
    0 < rawQ w m p y := by
  have t := k.slope_anti_adjacent hx hz xy yz
  have x' := rawPosIff h g (i hx)
  have z' := rawPosIff h g (i hz)
  have y' := rawPosIff h g (i ⟨hx.1.trans xy.le,yz.le.trans hz.2⟩)
  have j : tilted p x ≤ F x := le_of_not_gt fun e => u.not_gt (x'.2.mpr e)
  have l : tilted p z ≤ F z := le_of_not_gt fun e => v.not_gt (z'.2.mpr e)
  rw [y'.1]
  by_contra! bad
  unfold tilted at j l bad
  rcases q with e|e
  · have w' := x'.1.mp e
    unfold tilted at w'
    have d : (F y-F x)/(y-x) < p.2*p.1 := (div_lt_iff₀ (sub_pos.mpr xy)).mpr (by linarith)
    have f : p.2*p.1 ≤ (F z-F y)/(z-y) := (le_div_iff₀ (sub_pos.mpr yz)).mpr (by linarith)
    exact d.not_ge (f.trans t)
  have w' := z'.1.mp e
  unfold tilted at w'
  have d : (F y-F x)/(y-x) ≤ p.2*p.1 := (div_le_iff₀ (sub_pos.mpr xy)).mpr (by linarith)
  have f : p.2*p.1 < (F z-F y)/(z-y) := (lt_div_iff₀ (sub_pos.mpr yz)).mpr (by linarith)
  exact f.not_ge (t.trans d)
#print axioms capBetween
end Gravity
