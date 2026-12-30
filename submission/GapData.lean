import NearAxis
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}

def Mild (w x r : ℝ) := 0 < r ∧ 0 ≤ leftEnd w x r ∧ 0 ≤ rightEnd w x r ∧ G2 w x r ≤ 0

def StartGap (w x r : ℝ) := Mild w x r ∧
  (leftEnd w x r = 0 ∨ G2 w x r = 0 ∧ G3 w x r ≤ 0)

def EndGap (w x r : ℝ) := Mild w x r ∧
  (rightEnd w x r = 0 ∨ G2 w x r = 0 ∧ 0 ≤ G3 w x r)

theorem leftEndD (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (hx : x ∈ inside) (h : 0 < F x) :
    HasDerivAt (fun z => leftEnd w z (F z)) (-x * curvatureAt w x (F x)) x := by
  have a := levelD hw hw' cf lev hx h
  have b := tangentD hw hw' cf lev hx h
  apply (a.sub ((hasDerivAt_id' x).mul b)).congr_deriv
  ring

theorem rightEndD (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (hx : x ∈ inside) (h : 0 < F x) :
    HasDerivAt (fun z => rightEnd w z (F z)) ((1-x) * curvatureAt w x (F x)) x := by
  have a := levelD hw hw' cf lev hx h
  have b := tangentD hw hw' cf lev hx h
  apply (a.add (((hasDerivAt_id' x).const_sub 1).mul b)).congr_deriv
  ring

theorem curveNeg (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (h : 0 < r)
    (z : G2 w x r < 0) : curvatureAt w x r < 0 := by
  rw [normCurve hx h]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos z h) (forcePositive hw hw' hx h)

theorem flatLocal (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (hx : x ∈ inside)
    (weak : ∀ᶠ z in 𝓝 x, Mild w z (F z)) (bad : ¬ Good w x (F x)) :
    Exceptional w x (F x) := by
  obtain ⟨p,l,r,c⟩ := weak.self_of_nhds
  have j : G2 w x (F x) = 0 := by
    by_contra ne
    have n := c.lt_of_ne ne
    have a := curveNeg hw hw' hx p n
    rcases l.eq_or_lt with e|u
    · have d : IsLocalMin (fun z => leftEnd w z (F z)) x :=
        weak.mono fun z h => e.ge.trans h.2.1
      exact (mul_pos_of_neg_of_neg (neg_neg_of_pos hx.1) a).ne'
        (d.hasDerivAt_eq_zero (leftEndD hw hw' cf lev hx p))
    rcases r.eq_or_lt with e|v
    · have d : IsLocalMin (fun z => rightEnd w z (F z)) x :=
        weak.mono fun z h => e.ge.trans h.2.2.1
      exact (mul_neg_of_pos_of_neg (sub_pos.mpr hx.2) a).ne
        (d.hasDerivAt_eq_zero (rightEndD hw hw' cf lev hx p))
    exact bad ⟨p,u,v,n⟩
  have d : IsLocalMax (fun z => G2 w z (F z)) x :=
    weak.mono fun z h => h.2.2.2.trans j.ge
  have q := d.hasDerivAt_eq_zero (G2D hw hw' cf lev hx p)
  rw [zeroDG2 hx p j] at q
  exact ⟨p,l,r,j,(div_eq_zero_iff.mp q).resolve_right p.ne'⟩

theorem meetGap (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside)
    (a : StartGap w x r) (b : EndGap w x r) : Exceptional w x r := by
  obtain ⟨h,l,k,_⟩ := a.1
  rcases a.2 with u|⟨u,t⟩ <;> rcases b.2 with v|⟨v,q⟩
  · unfold leftEnd at u
    unfold rightEnd at v
    have d : tangent w x r = 0 := by linarith
    rw [d] at u
    linarith
  · exact False.elim ((leftCross hw hw' hx h v u).not_ge q)
  · exact False.elim ((rightCross hw hw' hx h u v).not_ge t)
  · exact ⟨h,l,k,u,le_antisymm t q⟩
#print axioms flatLocal
#print axioms meetGap
end Gravity
