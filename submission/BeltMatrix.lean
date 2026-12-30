import FullGain
open Set Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 2400000
variable {a t w μ c l d p n e r n' : ℝ} {Z Y F G T A B C U V : ℝ → ℝ}

theorem centerBounds (lr : l < r) (pos : ∀ x ∈ Icc l r, 0 < T x)
    (f : ∀ x ∈ Icc l r, HasDerivAt F (T x) x)
    (g : ∀ x ∈ Icc l r, HasDerivAt G (x*T x) x) :
    0 < F r-F l ∧ l < (G r-G l)/(F r-F l) ∧ (G r-G l)/(F r-F l) < r := by
  have flt := gains lr (fun x hx => (f x hx).differentiableAt)
    (fun x hx => ⟨_,f x (Ioo_subset_Icc_self hx),pos x (Ioo_subset_Icc_self hx)⟩)
  have a : G l-l*F l < G r-l*F r := by
    apply gains (f:=fun x => G x-l*F x) lr
      (fun x hx => ((g x hx).sub ((f x hx).const_mul l)).differentiableAt)
    intro x hx
    have k := Ioo_subset_Icc_self hx
    exact ⟨_,(g x k).sub ((f x k).const_mul l), by
      linarith [mul_pos (sub_pos.mpr hx.1) (pos x k)]⟩
  have b : r*F l-G l < r*F r-G r := by
    apply gains (f:=fun x => r*F x-G x) lr
      (fun x hx => (((f x hx).const_mul r).sub (g x hx)).differentiableAt)
    intro x hx
    have k := Ioo_subset_Icc_self hx
    exact ⟨_,((f x k).const_mul r).sub (g x k), by
      linarith [mul_pos (sub_pos.mpr hx.2) (pos x k)]⟩
  have h := sub_pos.mpr flt
  exact ⟨h,(lt_div_iff₀ h).mpr (by linarith),(div_lt_iff₀ h).mpr (by linarith)⟩

theorem stableBelt (h : BeltData a t w μ l d p e r n n' Z Y)
    (f : ∀ x ∈ Icc l r, HasDerivAt A (beltLoss w μ t a x) x)
    (g : ∀ x ∈ Icc l r, HasDerivAt B (x*beltLoss w μ t a x) x)
    (j : ∀ x ∈ Icc l r, HasDerivAt C (x^2*beltLoss w μ t a x) x)
    (u : ∀ x ∈ Icc l r, HasDerivAt U (residual w μ t a x) x)
    (v : ∀ x ∈ Icc l r, HasDerivAt V (x*residual w μ t a x) x)
    (u0 : U r = U l) (v0 : V r = V l) :
    0 < A r-A l ∧ 0 < (A r-A l)*(C r-C l)-(B r-B l)^2 := by
  have hl := h.left.hl
  have hr : r < 1 := by linarith [h.right.hl]
  have lr : l < r := by linarith [h.left.ld,h.left.dp,h.right.ld,h.right.dp]
  let T (x : ℝ) := (t*x+a)*beltLoss w μ t a x + residual w μ t a x
  let F (x : ℝ) := a*A x+t*B x+U x
  let G (x : ℝ) := a*B x+t*C x+V x
  have s : ∀ x ∈ Icc l r, 0 < T x := by
    intro x hx
    have i := hl.trans_le hx.1
    have k := hx.2.trans_lt hr
    have R := radiusPos h.left.ha h.left.hb i k
    have z := mul_pos R (lossStrict (μ:=μ) i k R h.left.hw h.left.hw')
    rw [mul_add,mul_div_cancel₀ _ R.ne'] at z
    exact z
  have df : ∀ x ∈ Icc l r, HasDerivAt F (T x) x := by
    intro x hx
    apply ((((f x hx).const_mul a).add ((g x hx).const_mul t)).add (u x hx)).congr_deriv
    unfold T
    ring
  have dg : ∀ x ∈ Icc l r, HasDerivAt G (x*T x) x := by
    intro x hx
    apply ((((g x hx).const_mul a).add ((j x hx).const_mul t)).add (v x hx)).congr_deriv
    unfold T
    ring
  obtain ⟨b,i,k⟩ := centerBounds lr s df dg
  let c := (G r-G l)/(F r-F l)
  have rc := radiusPos h.left.ha h.left.hb (hl.trans i) (k.trans hr)
  apply matrixPositive (a:=a) (t:=t) (Q:=G r-G l) b rc
  · unfold F; rw [u0]; ring
  · unfold G; rw [v0]; ring
  · exact (div_mul_cancel₀ _ b.ne').symm
  · have q : ∀ x ∈ Icc l r, HasDerivAt (fun z => C z-2*c*B z+c^2*A z)
        (beltLoss w μ t a x*(x-c)^2) x := by
      intro x hx
      apply (((j x hx).sub ((g x hx).const_mul (2*c))).add ((f x hx).const_mul (c^2))).congr_deriv
      ring
    have y := fullGain h rc q
    change 0 < (C r-C l)-2*c*(B r-B l)+c^2*(A r-A l)
    linarith
#print axioms stableBelt
end Gravity
