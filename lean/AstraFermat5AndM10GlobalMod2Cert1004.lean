namespace AstraFermat5AndM10GlobalMod2Cert1004

-- Integer model of signed SSRA followed by SRSHR. The bounds below
-- separately certify that the input to SRSHR is representable in Int32.
def corrected (x : Int) : Int := 13107*x + (13107*x)/65536

theorem signed_headroom (x : Int) (lo : -163840 ≤ x) (hi : x < 163840) :
    -2147483648 ≤ corrected x ∧ corrected x ≤ 2147483647 := by
  unfold corrected
  omega

theorem signed_round (x : Int) (lo : -163840 ≤ x) (hi : x < 163840) :
    (corrected x + 32768)/65536 = (x+2)/5 := by
  unfold corrected
  omega

theorem shift_origin (x k : Int) :
    (x - 5*k + 2)/5 + k = (x+2)/5 := by omega

theorem exact_multiples (k : Int) : (5*k + 2)/5 = k := by omega

theorem cyclotomic_witnesses :
    7 % 9 ≠ 1 ∧ 7 % 9 ≠ 8 ∧ 7^3 % 9 = 1 ∧
    11^4 % 25 ≠ 1 ∧ 11^5 % 25 = 1 := by decide

end AstraFermat5AndM10GlobalMod2Cert1004
