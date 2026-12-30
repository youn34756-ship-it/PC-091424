import GapTest
open Set Filter
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1600000
variable {R F P D Q : ℝ → ℝ} {x l r : ℝ}

structure Complementarity (F R P D Q : ℝ → ℝ) extends Potential F R P D Q where
  p0 : P 0 = 0
  p1 : P 1 = 0
  d0 : D 0 = 0
  d1 : D 1 = 0
  pn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ P x
  comp : ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → l < r → (∀ z ∈ Ioo l r, 0 < P z) →
    ∃ t a : ℝ, ∀ z ∈ Ioo l r, R z = t*z+a

theorem clampZero (h : Complementarity F R P D Q) (hx : x ∈ Icc (0:ℝ) 1)
    (e : P x = 0) : D x = 0 := by
  rcases hx.1.eq_or_lt with a|a
  · exact a ▸ h.d0
  rcases hx.2.eq_or_lt with b|b
  · rw [b]; exact h.d1
  have m : IsLocalMin P x := by
    filter_upwards [Icc_mem_nhds a b] with z hz
    exact e.le.trans (h.pn z hz)
  exact m.hasDerivAt_eq_zero (h.dp x ⟨a,b⟩)

theorem makeGap (h : Complementarity F R P D Q) (hx : x ∈ Ioo (0:ℝ) 1) (px : 0 < P x) :
    ∃ l r : ℝ, Gap P D R l r ∧ l < x ∧ x < r ∧ ∀ z ∈ Ioo l r, 0 < P z := by
  let S := Icc (0:ℝ) 1 ∩ P ⁻¹' ({0} : Set ℝ)
  have cl : IsClosed S := h.cp.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have o : (0:ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one,h.p0⟩
  have i : (1:ℝ) ∈ S := ⟨right_mem_Icc.mpr zero_le_one,h.p1⟩
  obtain ⟨l,hl⟩ := (isCompact_Icc.inter_right cl : IsCompact (Icc (0:ℝ) x ∩ S)).exists_isGreatest
    ⟨0,left_mem_Icc.mpr hx.1.le,o⟩
  obtain ⟨r,hr⟩ := (isCompact_Icc.inter_right cl : IsCompact (Icc x (1:ℝ) ∩ S)).exists_isLeast
    ⟨1,right_mem_Icc.mpr hx.2.le,i⟩
  have pl : P l = 0 := hl.1.2.2
  have pr : P r = 0 := hr.1.2.2
  have lx := hl.1.1.2.lt_of_ne (by intro e; rw [e] at pl; linarith)
  have xr := hr.1.1.1.lt_of_ne (by intro e; rw [← e] at pr; linarith)
  have l0 := hl.1.1.1
  have r1 := hr.1.1.2
  have pos (z : ℝ) (hz : z ∈ Ioo l r) : 0 < P z := by
    have k : z ∈ Icc (0:ℝ) 1 := ⟨l0.trans hz.1.le,hz.2.le.trans r1⟩
    apply (h.pn z k).lt_of_ne
    intro eq
    have zs : z ∈ S := ⟨k,eq.symm⟩
    rcases le_total z x with a|a
    · exact hz.1.not_ge (hl.2 ⟨⟨k.1,a⟩,zs⟩)
    · exact hz.2.not_ge (hr.2 ⟨⟨a,k.2⟩,zs⟩)
  exact ⟨l,r,⟨l0,r1,lx.trans xr,pl,pr,clampZero h hl.1.2.1 pl,clampZero h hr.1.2.1 pr,
    ⟨x,⟨lx,xr⟩,px⟩,h.comp l r l0 r1 (lx.trans xr) pos⟩,lx,xr,pos⟩

theorem zeroSource (h : Complementarity F R P D Q) (hx : x ∈ Ioo (0:ℝ) 1)
    (e : ∀ᶠ z in 𝓝 x, P z = 0) : Q x = 0 := by
  have dg : D =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [e,Icc_mem_nhds hx.1 hx.2] with z ez hz
    exact clampZero h hz ez
  exact (h.dd x hx).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq dg)
#print axioms makeGap
#print axioms zeroSource
end Gravity
