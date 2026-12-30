import PoleJets
noncomputable section
namespace Gravity.Jets
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

def sumJetSmall (z h : ℝ) :=
  1536 * h^6 * z^8 +
  924584 * h^6 * z^6 +
  144812842 * h^6 * z^4 +
  2706168991 * h^6 * z^2 +
  401400243692 * h^6 +
  9216 * h^5 * z^8 +
  4093680 * h^5 * z^6 +
  472076076 * h^5 * z^4 +
  22636132434 * h^5 * z^2 +
  247168474392 * h^5 +
  23040 * h^4 * z^8 +
  7152600 * h^4 * z^6 +
  559116774 * h^4 * z^4 +
  13558509129 * h^4 * z^2 +
  62398804836 * h^4 +
  30720 * h^3 * z^8 +
  6165280 * h^3 * z^6 +
  285860648 * h^3 * z^4 +
  3127205468 * h^3 * z^2 +
  8234182672 * h^3 +
  23040 * h^2 * z^8 +
  2648280 * h^2 * z^6 +
  58748502 * h^2 * z^4 +
  343239489 * h^2 * z^2 +
  596829684 * h^2 +
  9216 * h * z^8 +
  490224 * h * z^6 +
  4878828 * h * z^4 +
  17876658 * h * z^2 +
  22459224 * h +
  1536 * z^8 +
  23720 * z^6 +
  137434 * z^4 +
  354103 * z^2 +
  342332
theorem signJetSmall (z h : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    0 < -high z ((1+13*h)/(1+h)) := by
  have e : -high z ((1+13*h)/(1+h)) = sumJetSmall z h/((h + 1)^6) := by
    unfold sumJetSmall high
    field_simp
    ring
  rw [e]
  have a : 0 < sumJetSmall z h := by
    unfold sumJetSmall
    positivity
  exact div_pos a (by positivity)
#print axioms signJetSmall

end Gravity.Jets
