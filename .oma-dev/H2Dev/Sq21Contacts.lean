import H2Dev.Sq21Coords

/-! # Sq21.Contacts: the 27 contact equalities at `m*`, by the Kronecker certificate. -/

namespace Sq21

set_option profiler true in
theorem kron_1_2 : kronCheck P156L (contactPE [] [] N2x []) 640 160 = true := by
  decide +kernel

theorem contact_1_2 :
    (evalL [] mstar - evalL N2x mstar) ^ 2 + (evalL [] mstar - evalL [] mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_1_2

set_option profiler true in
theorem kron_1_6 : kronCheck P156L (contactPE [] [] N6x N6y) 640 160 = true := by
  decide +kernel

theorem contact_1_6 :
    (evalL [] mstar - evalL N6x mstar) ^ 2 + (evalL [] mstar - evalL N6y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_1_6

set_option profiler true in
theorem kron_2_4 : kronCheck P156L (contactPE N2x [] N4x N4y) 640 160 = true := by
  decide +kernel

theorem contact_2_4 :
    (evalL N2x mstar - evalL N4x mstar) ^ 2 + (evalL [] mstar - evalL N4y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_2_4

theorem kron_2_7 : kronCheck P156L (contactPE N2x [] N7x N7y) 640 160 = true := by
  decide +kernel

theorem contact_2_7 :
    (evalL N2x mstar - evalL N7x mstar) ^ 2 + (evalL [] mstar - evalL N7y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_2_7

theorem kron_3_4 : kronCheck P156L (contactPE N3x [] N4x N4y) 640 160 = true := by
  decide +kernel

theorem contact_3_4 :
    (evalL N3x mstar - evalL N4x mstar) ^ 2 + (evalL [] mstar - evalL N4y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_3_4

theorem kron_3_5 : kronCheck P156L (contactPE N3x [] Dn N5y) 640 160 = true := by
  decide +kernel

theorem contact_3_5 :
    (evalL N3x mstar - evalL Dn mstar) ^ 2 + (evalL [] mstar - evalL N5y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_3_5

theorem kron_3_8 : kronCheck P156L (contactPE N3x [] N8x N8y) 640 160 = true := by
  decide +kernel

theorem contact_3_8 :
    (evalL N3x mstar - evalL N8x mstar) ^ 2 + (evalL [] mstar - evalL N8y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_3_8

theorem kron_4_7 : kronCheck P156L (contactPE N4x N4y N7x N7y) 640 160 = true := by
  decide +kernel

theorem contact_4_7 :
    (evalL N4x mstar - evalL N7x mstar) ^ 2 + (evalL N4y mstar - evalL N7y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_4_7

theorem kron_5_8 : kronCheck P156L (contactPE Dn N5y N8x N8y) 640 160 = true := by
  decide +kernel

theorem contact_5_8 :
    (evalL Dn mstar - evalL N8x mstar) ^ 2 + (evalL N5y mstar - evalL N8y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_5_8

theorem kron_6_7 : kronCheck P156L (contactPE N6x N6y N7x N7y) 640 160 = true := by
  decide +kernel

theorem contact_6_7 :
    (evalL N6x mstar - evalL N7x mstar) ^ 2 + (evalL N6y mstar - evalL N7y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_6_7

theorem kron_6_11 : kronCheck P156L (contactPE N6x N6y [] N11y) 640 160 = true := by
  decide +kernel

theorem contact_6_11 :
    (evalL N6x mstar - evalL [] mstar) ^ 2 + (evalL N6y mstar - evalL N11y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_6_11

theorem kron_7_9 : kronCheck P156L (contactPE N7x N7y N9x N9y) 640 160 = true := by
  decide +kernel

theorem contact_7_9 :
    (evalL N7x mstar - evalL N9x mstar) ^ 2 + (evalL N7y mstar - evalL N9y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_7_9

theorem kron_7_12 : kronCheck P156L (contactPE N7x N7y N12x N12y) 640 160 = true := by
  decide +kernel

theorem contact_7_12 :
    (evalL N7x mstar - evalL N12x mstar) ^ 2 + (evalL N7y mstar - evalL N12y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_7_12

theorem kron_8_9 : kronCheck P156L (contactPE N8x N8y N9x N9y) 640 160 = true := by
  decide +kernel

theorem contact_8_9 :
    (evalL N8x mstar - evalL N9x mstar) ^ 2 + (evalL N8y mstar - evalL N9y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_8_9

theorem kron_8_10 : kronCheck P156L (contactPE N8x N8y Dn N10y) 640 160 = true := by
  decide +kernel

theorem contact_8_10 :
    (evalL N8x mstar - evalL Dn mstar) ^ 2 + (evalL N8y mstar - evalL N10y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_8_10

theorem kron_9_12 : kronCheck P156L (contactPE N9x N9y N12x N12y) 640 160 = true := by
  decide +kernel

theorem contact_9_12 :
    (evalL N9x mstar - evalL N12x mstar) ^ 2 + (evalL N9y mstar - evalL N12y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_9_12

theorem kron_9_13 : kronCheck P156L (contactPE N9x N9y N13x N13y) 640 160 = true := by
  decide +kernel

theorem contact_9_13 :
    (evalL N9x mstar - evalL N13x mstar) ^ 2 + (evalL N9y mstar - evalL N13y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_9_13

theorem kron_10_13 : kronCheck P156L (contactPE Dn N10y N13x N13y) 640 160 = true := by
  decide +kernel

theorem contact_10_13 :
    (evalL Dn mstar - evalL N13x mstar) ^ 2 + (evalL N10y mstar - evalL N13y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_10_13

theorem kron_10_14 : kronCheck P156L (contactPE Dn N10y Dn N14y) 640 160 = true := by
  decide +kernel

theorem contact_10_14 :
    (evalL Dn mstar - evalL Dn mstar) ^ 2 + (evalL N10y mstar - evalL N14y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_10_14

theorem kron_11_16 : kronCheck P156L (contactPE [] N11y N16x N16y) 640 160 = true := by
  decide +kernel

theorem contact_11_16 :
    (evalL [] mstar - evalL N16x mstar) ^ 2 + (evalL N11y mstar - evalL N16y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_11_16

theorem kron_12_16 : kronCheck P156L (contactPE N12x N12y N16x N16y) 640 160 = true := by
  decide +kernel

theorem contact_12_16 :
    (evalL N12x mstar - evalL N16x mstar) ^ 2 + (evalL N12y mstar - evalL N16y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_12_16

theorem kron_13_17 : kronCheck P156L (contactPE N13x N13y N17x N17y) 640 160 = true := by
  decide +kernel

theorem contact_13_17 :
    (evalL N13x mstar - evalL N17x mstar) ^ 2 + (evalL N13y mstar - evalL N17y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_13_17

theorem kron_14_17 : kronCheck P156L (contactPE Dn N14y N17x N17y) 640 160 = true := by
  decide +kernel

theorem contact_14_17 :
    (evalL Dn mstar - evalL N17x mstar) ^ 2 + (evalL N14y mstar - evalL N17y mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_14_17

theorem kron_16_19 : kronCheck P156L (contactPE N16x N16y [] Dn) 640 160 = true := by
  decide +kernel

theorem contact_16_19 :
    (evalL N16x mstar - evalL [] mstar) ^ 2 + (evalL N16y mstar - evalL Dn mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_16_19

theorem kron_16_20 : kronCheck P156L (contactPE N16x N16y N20x Dn) 640 160 = true := by
  decide +kernel

theorem contact_16_20 :
    (evalL N16x mstar - evalL N20x mstar) ^ 2 + (evalL N16y mstar - evalL Dn mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_16_20

theorem kron_17_21 : kronCheck P156L (contactPE N17x N17y N21x Dn) 640 160 = true := by
  decide +kernel

theorem contact_17_21 :
    (evalL N17x mstar - evalL N21x mstar) ^ 2 + (evalL N17y mstar - evalL Dn mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_17_21

theorem kron_20_21 : kronCheck P156L (contactPE N20x Dn N21x Dn) 640 160 = true := by
  decide +kernel

theorem contact_20_21 :
    (evalL N20x mstar - evalL N21x mstar) ^ 2 + (evalL Dn mstar - evalL Dn mstar) ^ 2 =
      mstar ^ 2 * (evalL Dn mstar) ^ 2 :=
  contact_of_kron _ _ _ _ kron_20_21

set_option profiler true in
theorem Dn_encLo_pos : 0 < hev mloN B300 (posL Dn) - hev mhiN B300 (negL Dn) := by
  decide +kernel

/-- The common denominator is positive at `m*`. -/
theorem Dn_pos : 0 < evalL Dn mstar := evalL_mstar_pos Dn Dn_encLo_pos

end Sq21
