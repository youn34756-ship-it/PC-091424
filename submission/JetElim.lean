import JetSmall
import JetThin
import JetLower
import JetWide
import JetTop0
import JetTop1
import JetTop2
import JetTop3
import JetTop4
noncomputable section
namespace Gravity.Jets
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {p d t x y b k z h q : ℝ}

theorem idScale {a c : ℝ} (l : a ≤ x) (r : x < c) :
    ∃ u : ℝ, 0 ≤ u ∧ x = (a+c*u)/(1+u) := by
  let u := (x-a)/(c-x)
  have o : 0 ≤ u := div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r.le)
  refine ⟨u,o,?_⟩
  rw [eq_div_iff (by positivity : 1+u ≠ 0)]
  unfold u
  have g := sub_pos.mpr r
  field_simp
  ring

theorem upperPos (hp : 13 ≤ p) (lo : 4/3 ≤ b) (hi : b < 2) (l : -1/8 ≤ k) (r : k < b/p) :
    0 < middle b p k := by
  obtain ⟨z,hz,hb⟩ := idScale lo hi
  obtain ⟨q,hq,hk⟩ := idScale l r
  have pp : 0 < p := by linarith
  have hh := sub_nonneg.mpr hp
  have a0 := signJetTop0 z (p-13) hz hh
  have a1 := signJetTop1 z (p-13) hz hh
  have a2 := signJetTop2 z (p-13) hz hh
  have a3 := signJetTop3 z (p-13) hz hh
  have a4 := signJetTop4 z (p-13) hz hh
  rw [show 13+(p-13)=p by ring,←hb] at a0 a1 a2 a3 a4
  have eq : k = (b*q/p-1/8)/(1+q) := hk.trans (by ring)
  rw [eq]
  apply pos_of_mul_pos_right _ (show 0 ≤ (8*p*(1+q))^4 by positivity)
  rw [upperID b pp hq]
  positivity

theorem nonzero (hp : 13 ≤ p) (lo : 4/3 ≤ b) (hi : b ≤ p) (l : -1 < k) (r : k < b/p)
    (m : wide b p k = 0) (n : middle b p k = 0) : False := by
  rcases lt_or_ge b 2 with e|e
  · rcases lt_or_ge k (-1/8) with g|g
    · obtain ⟨z,hz,hb⟩ := idScale lo e
      obtain ⟨q,hq,hk⟩ := idScale l.le g
      have a := signJetLower z (p-13) q hz (sub_nonneg.mpr hp) hq
      rw [show 13+(p-13)=p by ring,←hb,show (-1-q/8)/(1+q)=k by rw [hk];ring,m] at a
      simp at a
    · exact (upperPos hp lo e g r).ne' n
  · obtain ⟨q,hq,hk⟩ := idScale l.le r
    let z := b-2
    let h := p-(15+z)/2
    have hz : 0 ≤ z := sub_nonneg.mpr e
    have hh : 0 ≤ h := by dsimp [h,z];linarith
    have a := signJetWide z h q hz hh hq
    have c : ((15+z)/2+h)=p := by unfold h;ring
    have f : 2+z=b := by unfold z;ring
    rw [c,f,show (b*q/p-1)/(1+q)=k by rw [hk];ring,m] at a
    simp at a

theorem extraFactor (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ x) (hp : 1 ≤ x*y)
    (l : -1 < y*t) (r : x*t < 1)
    (m : minor2 (x-y) (x*y) t = 0) (n : minor3 (x-y) (x*y) t = 0) :
    high (x-y) (x*y) ≠ 0 := by
  intro e
  rcases lt_or_ge (x*y) 13 with k|k
  · obtain ⟨q,hq,hk⟩ := idScale hp k
    have a := signJetSmall (x-y) q (sub_nonneg.mpr hxy) hq
    rw [←hk,e] at a
    simp at a
  rcases lt_or_ge (y^2) (4/3) with i|i
  · obtain ⟨z,hz,hb⟩ := idScale (sq_nonneg y) i
    have a := signJetThin z (x*y-13) hz (sub_nonneg.mpr k)
    have g : 4*z/(3*(1+z))=y^2 := by calc
      _ = (0+4/3*z)/(1+z) := by field_simp;ring
      _ = _ := hb.symm
    rw [g,show 13+(x*y-13)=x*y by ring,scalesmall,e] at a
    simp at a
  have g : y*t < y^2/(x*y) := by
    rw [lt_div_iff₀ (mul_pos hx hy)]
    linarith [mul_lt_mul_of_pos_right r (pow_pos hy 2)]
  exact nonzero k i (by nlinarith) l g (by rw [scalewide,m,zero_mul])
    (by rw [scalemiddle,n,zero_mul])
#print axioms extraFactor
end Gravity.Jets
