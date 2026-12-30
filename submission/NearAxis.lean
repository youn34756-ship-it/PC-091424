import GoodWide
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 550000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}

def rawBend (x r t : ℝ) :=
  -3*t^2*x^3 + 12*t^2*x*r^2 + 24*t*x^2*r - 6*t*r^3 + 6*x^3 - 9*x*r^2

theorem rawPos (hw : 0 < w) (hr : 0 < r) (e : 0 < rawBend x r t) :
    0 < J2 w x r t := by
  apply div_pos (mul_pos (weightPos hw hr _) _) (by positivity)
  rw [show jet2 (x/r) t = rawBend x r t / r^3 by unfold jet2 rawBend;field_simp]
  exact div_pos e (by positivity)

theorem nearAxis (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), ¬ (0 < p.2 ∧ 0 ≤ leftEnd w p.1 p.2 ∧ 0 ≤ rightEnd w p.1 p.2 ∧ G2 w p.1 p.2 ≤ 0) := by
  have a := hx.1
  have b := sub_pos.mpr hx.2
  have aux (y : ℝ) (h : 0 < y) : ∃ d : ℝ, 0 < d ∧ ∀ z r t : ℝ,
      |z-y| < d → |r| < d → |t| < d → 0 < rawBend z r t := by
    have c : Continuous (fun p : ℝ × ℝ × ℝ => rawBend p.1 p.2.1 p.2.2) := by
      unfold rawBend
      fun_prop
    have u : 0 < rawBend y 0 0 := by simp [rawBend]; positivity
    obtain ⟨d,hd,k⟩ := Metric.eventually_nhds_iff.mp
      ((c.continuousAt (x:=(y,0,0))).eventually (lt_mem_nhds u))
    exact ⟨d,hd,fun z r t hz hr ht => k (y:=(z,r,t)) (by
      simpa [Prod.dist_eq,Real.dist_eq] using And.intro hz (And.intro hr ht))⟩
  obtain ⟨d,hd,k⟩ := aux x a
  obtain ⟨e,he,j⟩ := aux (1-x) b
  let s := min d e
  have hs : 0 < s := lt_min hd he
  have g : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), |p.1-x| < s ∧ |p.2| < s ∧ p.1 ∈ inside ∧
      p.2 < p.1*s ∧ p.2 < (1-p.1)*s := by
    have i : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), dist p (x,0) < s := Metric.ball_mem_nhds _ hs
    have u : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), p.2 < p.1*s :=
      ((continuous_snd.continuousAt (x:=(x,(0:ℝ)))).eventually_lt (continuous_fst.mul (continuous_const (y:=s))).continuousAt
        (mul_pos a hs))
    have v : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), p.2 < (1-p.1)*s :=
      ((continuous_snd.continuousAt (x:=(x,(0:ℝ)))).eventually_lt
        (((continuous_const (y:=(1:ℝ))).sub continuous_fst).mul (continuous_const (y:=s))).continuousAt (mul_pos b hs))
    filter_upwards [i,u,v,(continuous_fst.continuousAt (x:=(x,(0:ℝ)))).eventually (Ioo_mem_nhds hx.1 hx.2)]
      with p hp hu hv ht
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at hp
    exact ⟨hp.1,hp.2,ht,hu,hv⟩
  filter_upwards [g] with p hp
  obtain ⟨z,r,h,u,v⟩ := hp
  rintro ⟨hr,l,m,n⟩
  unfold leftEnd at l
  unfold rightEnd at m
  have q : |tangent w p.1 p.2| < s := by
    rw [abs_lt]
    exact ⟨lt_of_mul_lt_mul_left (by linarith) (sub_nonneg.mpr h.2.le),
      lt_of_mul_lt_mul_left (by linarith) h.1.le⟩
  have i := k _ _ _ (lt_of_lt_of_le z (min_le_left _ _))
    (lt_of_lt_of_le r (min_le_left _ _)) (lt_of_lt_of_le q (min_le_left _ _))
  have f := j (1-p.1) p.2 (-tangent w p.1 p.2)
    (by rw [show 1-p.1-(1-x) = -(p.1-x) by ring,abs_neg]; exact z.trans_le (min_le_right _ _))
    (r.trans_le (min_le_right _ _)) (by rw [abs_neg]; exact q.trans_le (min_le_right _ _))
  exact n.not_gt (add_pos (rawPos hw hr i) (rawPos (sub_pos.mpr hw') hr f))
#print axioms nearAxis
end Gravity
