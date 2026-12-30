import CriticalData
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}

variable {y s : ℝ}
def Exceptional (w x r : ℝ) := 0 < r ∧ 0 ≤ leftEnd w x r ∧ 0 ≤ rightEnd w x r ∧
  G2 w x r = 0 ∧ G3 w x r = 0

theorem eventRadius (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (e : Exceptional w x r) :
    3*r^2 = 2*x*(1-x) ∧ weightAt w x r = weightAt (1-w) (1-x) r := by
  obtain ⟨hr,l,k,h,j⟩ := e
  obtain ⟨_,_,a,b,_⟩ := doubleData hw hw' hx hr h j l k
  field_simp at a
  exact ⟨by linarith,b⟩

theorem eventOrder (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (hy : y ∈ inside)
    (e : Exceptional w x r) (f : Exceptional w y s) : y ≤ x := by
  by_contra! lt
  obtain ⟨a,b⟩ := eventRadius hw hw' hx e
  obtain ⟨c,d⟩ := eventRadius hw hw' hy f
  have u : x^2+r^2 < y^2+s^2 := by nlinarith [hx.1]
  have v : (1-y)^2+s^2 < (1-x)^2+r^2 := by nlinarith [hy.2]
  have h (t p q : ℝ) (ht : 0 < t) (hp : 0 < p) (hq : p < q) :
      t/(√q)^3 < t/(√p)^3 := by
    apply div_lt_div_of_pos_left ht (by positivity)
    exact pow_lt_pow_left₀ (Real.sqrt_lt_sqrt hp.le hq) (by positivity) (by decide)
  have j := e.1
  have k := f.1
  have i : weightAt w y s < weightAt w x r := h _ _ _ hw (by positivity) u
  rw [b,d] at i
  exact i.not_ge (h _ _ _ (sub_pos.mpr hw') (by positivity) v).le

theorem uniqueEvent (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (hy : y ∈ inside)
    (e : Exceptional w x r) (f : Exceptional w y s) : x = y ∧ r = s := by
  have a := le_antisymm (eventOrder hw hw' hy hx f e) (eventOrder hw hw' hx hy e f)
  subst y
  have b := (eventRadius hw hw' hx e).1
  have c := (eventRadius hw hw' hx f).1
  exact ⟨rfl,by nlinarith [e.1,f.1]⟩

#print axioms uniqueEvent
end Gravity
