import PoleJets
noncomputable section
namespace Gravity.Jets
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

def sumJetLower (z h q : ℝ) :=
  104544 * h^3 * q^3 * z^3 +
  203328 * h^3 * q^3 * z^2 +
  117600 * h^3 * q^3 * z +
  18816 * h^3 * q^3 +
  664416 * h^3 * q^2 * z^3 +
  1537344 * h^3 * q^2 * z^2 +
  1155168 * h^3 * q^2 * z +
  282240 * h^3 * q^2 +
  1057536 * h^3 * q * z^3 +
  2605824 * h^3 * q * z^2 +
  2112768 * h^3 * q * z +
  564480 * h^3 * q +
  497664 * h^3 * z^3 +
  1271808 * h^3 * z^2 +
  1075200 * h^3 * z +
  301056 * h^3 +
  4406211 * h^2 * q^3 * z^3 +
  8696889 * h^2 * q^3 * z^2 +
  5170473 * h^2 * q^3 * z +
  879795 * h^2 * q^3 +
  26397792 * h^2 * q^2 * z^3 +
  61182864 * h^2 * q^2 * z^2 +
  46072320 * h^2 * q^2 * z +
  11287248 * h^2 * q^2 +
  40544064 * h^2 * q * z^3 +
  99959616 * h^2 * q * z^2 +
  81100992 * h^2 * q * z +
  21685440 * h^2 * q +
  18413568 * h^2 * z^3 +
  47056896 * h^2 * z^2 +
  39782400 * h^2 * z +
  11139072 * h^2 +
  60724296 * h * q^3 * z^3 +
  121311738 * h * q^3 * z^2 +
  73627932 * h * q^3 * z +
  13065066 * h * q^3 +
  346159872 * h * q^2 * z^3 +
  804238560 * h * q^2 * z^2 +
  607201728 * h * q^2 * z +
  149196768 * h * q^2 +
  513713664 * h * q * z^3 +
  1268376192 * h * q * z^2 +
  1030525440 * h * q * z +
  275936640 * h * q +
  224944128 * h * z^3 +
  575354880 * h * z^2 +
  486764544 * h * z +
  136378368 * h +
  274414797 * q^3 * z^3 +
  553964913 * q^3 * z^2 +
  341733147 * q^3 * z +
  62508663 * q^3 +
  1498663296 * q^2 * z^3 +
  3492993456 * q^2 * z^2 +
  2645521536 * q^2 * z +
  652153936 * q^2 +
  2150359488 * q * z^3 +
  5322093120 * q * z^2 +
  4333535808 * q * z +
  1162750400 * q +
  906246144 * z^3 +
  2322266112 * z^2 +
  1967745024 * z +
  552036352
theorem signJetLower (z h q : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hq : 0 ≤ q) :
    0 < -wide ((4/3+2*z)/(1+z)) (13+h) ((-1-q/8)/(1+q)) := by
  have e : -wide ((4/3+2*z)/(1+z)) (13+h) ((-1-q/8)/(1+q)) = sumJetLower z h q/(13824*(q + 1)^3*(z + 1)^3) := by
    unfold sumJetLower wide
    field_simp
    ring
  rw [e]
  have a : 0 < sumJetLower z h q := by
    unfold sumJetLower
    positivity
  exact div_pos a (by positivity)
#print axioms signJetLower

end Gravity.Jets
