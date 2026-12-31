import OMAReductions.R_OeisA253187_conjecture_2_R2_H2_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 149 of H4 of OeisA253187.conjecture_2.R2.H2.R1.
  The leftover is the same statement for n > 149.
-/

namespace OMA.R_OeisA253187_conjecture_2_R2_H2_R1_H4_R1

private theorem exists_0 : ∃ x y z : ℤ, 24*(0 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 1, by norm_num⟩
private theorem exists_1 : ∃ x y z : ℤ, 24*(1 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 5, by norm_num⟩
private theorem exists_2 : ∃ x y z : ℤ, 24*(2 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 7, by norm_num⟩
private theorem exists_3 : ∃ x y z : ℤ, 24*(3 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 5, by norm_num⟩
private theorem exists_4 : ∃ x y z : ℤ, 24*(4 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 7, by norm_num⟩
private theorem exists_5 : ∃ x y z : ℤ, 24*(5 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 11, by norm_num⟩
private theorem exists_6 : ∃ x y z : ℤ, 24*(6 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 1, by norm_num⟩
private theorem exists_7 : ∃ x y z : ℤ, 24*(7 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 13, by norm_num⟩
private theorem exists_8 : ∃ x y z : ℤ, 24*(8 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 7, by norm_num⟩
private theorem exists_9 : ∃ x y z : ℤ, 24*(9 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 13, by norm_num⟩
private theorem exists_10 : ∃ x y z : ℤ, 24*(10 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 6, 5, by norm_num⟩
private theorem exists_11 : ∃ x y z : ℤ, 24*(11 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 11, by norm_num⟩
private theorem exists_12 : ∃ x y z : ℤ, 24*(12 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 17, by norm_num⟩
private theorem exists_13 : ∃ x y z : ℤ, 24*(13 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 13, by norm_num⟩
private theorem exists_14 : ∃ x y z : ℤ, 24*(14 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 17, by norm_num⟩
private theorem exists_15 : ∃ x y z : ℤ, 24*(15 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 19, by norm_num⟩
private theorem exists_16 : ∃ x y z : ℤ, 24*(16 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 2, 19, by norm_num⟩
private theorem exists_17 : ∃ x y z : ℤ, 24*(17 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 19, by norm_num⟩
private theorem exists_18 : ∃ x y z : ℤ, 24*(18 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 17, by norm_num⟩
private theorem exists_19 : ∃ x y z : ℤ, 24*(19 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 13, by norm_num⟩
private theorem exists_20 : ∃ x y z : ℤ, 24*(20 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 9, 1, by norm_num⟩
private theorem exists_21 : ∃ x y z : ℤ, 24*(21 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 19, by norm_num⟩
private theorem exists_22 : ∃ x y z : ℤ, 24*(22 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 23, by norm_num⟩
private theorem exists_23 : ∃ x y z : ℤ, 24*(23 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 2, 23, by norm_num⟩
private theorem exists_24 : ∃ x y z : ℤ, 24*(24 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 23, by norm_num⟩
private theorem exists_25 : ∃ x y z : ℤ, 24*(25 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 9, 11, by norm_num⟩
private theorem exists_26 : ∃ x y z : ℤ, 24*(26 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 25, by norm_num⟩
private theorem exists_27 : ∃ x y z : ℤ, 24*(27 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 19, by norm_num⟩
private theorem exists_28 : ∃ x y z : ℤ, 24*(28 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 25, by norm_num⟩
private theorem exists_29 : ∃ x y z : ℤ, 24*(29 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨2, 3, 25, by norm_num⟩
private theorem exists_30 : ∃ x y z : ℤ, 24*(30 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 11, 1, by norm_num⟩
private theorem exists_31 : ∃ x y z : ℤ, 24*(31 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 11, 5, by norm_num⟩
private theorem exists_32 : ∃ x y z : ℤ, 24*(32 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 25, by norm_num⟩
private theorem exists_33 : ∃ x y z : ℤ, 24*(33 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨2, 5, 25, by norm_num⟩
private theorem exists_34 : ∃ x y z : ℤ, 24*(34 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 23, by norm_num⟩
private theorem exists_35 : ∃ x y z : ℤ, 24*(35 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 29, by norm_num⟩
private theorem exists_36 : ∃ x y z : ℤ, 24*(36 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 2, 29, by norm_num⟩
private theorem exists_37 : ∃ x y z : ℤ, 24*(37 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 29, by norm_num⟩
private theorem exists_38 : ∃ x y z : ℤ, 24*(38 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 25, by norm_num⟩
private theorem exists_39 : ∃ x y z : ℤ, 24*(39 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 4, 29, by norm_num⟩
private theorem exists_40 : ∃ x y z : ℤ, 24*(40 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 31, by norm_num⟩
private theorem exists_41 : ∃ x y z : ℤ, 24*(41 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 29, by norm_num⟩
private theorem exists_42 : ∃ x y z : ℤ, 24*(42 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 31, by norm_num⟩
private theorem exists_43 : ∃ x y z : ℤ, 24*(43 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 13, 5, by norm_num⟩
private theorem exists_44 : ∃ x y z : ℤ, 24*(44 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 13, 7, by norm_num⟩
private theorem exists_45 : ∃ x y z : ℤ, 24*(45 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 11, 19, by norm_num⟩
private theorem exists_46 : ∃ x y z : ℤ, 24*(46 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 31, by norm_num⟩
private theorem exists_47 : ∃ x y z : ℤ, 24*(47 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 29, by norm_num⟩
private theorem exists_48 : ∃ x y z : ℤ, 24*(48 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 12, 17, by norm_num⟩
private theorem exists_49 : ∃ x y z : ℤ, 24*(49 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 13, 13, by norm_num⟩
private theorem exists_50 : ∃ x y z : ℤ, 24*(50 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 14, 5, by norm_num⟩
private theorem exists_51 : ∃ x y z : ℤ, 24*(51 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 35, by norm_num⟩
private theorem exists_52 : ∃ x y z : ℤ, 24*(52 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 31, by norm_num⟩
private theorem exists_53 : ∃ x y z : ℤ, 24*(53 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 35, by norm_num⟩
private theorem exists_54 : ∃ x y z : ℤ, 24*(54 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 13, 17, by norm_num⟩
private theorem exists_55 : ∃ x y z : ℤ, 24*(55 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 9, 29, by norm_num⟩
private theorem exists_56 : ∃ x y z : ℤ, 24*(56 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 11, 25, by norm_num⟩
private theorem exists_57 : ∃ x y z : ℤ, 24*(57 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 37, by norm_num⟩
private theorem exists_58 : ∃ x y z : ℤ, 24*(58 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 15, 7, by norm_num⟩
private theorem exists_59 : ∃ x y z : ℤ, 24*(59 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 37, by norm_num⟩
private theorem exists_60 : ∃ x y z : ℤ, 24*(60 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 9, 31, by norm_num⟩
private theorem exists_61 : ∃ x y z : ℤ, 24*(61 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 15, 11, by norm_num⟩
private theorem exists_62 : ∃ x y z : ℤ, 24*(62 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 12, 25, by norm_num⟩
private theorem exists_63 : ∃ x y z : ℤ, 24*(63 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 37, by norm_num⟩
private theorem exists_64 : ∃ x y z : ℤ, 24*(64 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 13, 23, by norm_num⟩
private theorem exists_65 : ∃ x y z : ℤ, 24*(65 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 11, 29, by norm_num⟩
private theorem exists_66 : ∃ x y z : ℤ, 24*(66 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 6, 37, by norm_num⟩
private theorem exists_67 : ∃ x y z : ℤ, 24*(67 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 8, 35, by norm_num⟩
private theorem exists_68 : ∃ x y z : ℤ, 24*(68 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 13, 25, by norm_num⟩
private theorem exists_69 : ∃ x y z : ℤ, 24*(69 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 37, by norm_num⟩
private theorem exists_70 : ∃ x y z : ℤ, 24*(70 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 41, by norm_num⟩
private theorem exists_71 : ∃ x y z : ℤ, 24*(71 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 9, 35, by norm_num⟩
private theorem exists_72 : ∃ x y z : ℤ, 24*(72 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 41, by norm_num⟩
private theorem exists_73 : ∃ x y z : ℤ, 24*(73 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 17, 5, by norm_num⟩
private theorem exists_74 : ∃ x y z : ℤ, 24*(74 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 17, 7, by norm_num⟩
private theorem exists_75 : ∃ x y z : ℤ, 24*(75 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 14, 25, by norm_num⟩
private theorem exists_76 : ∃ x y z : ℤ, 24*(76 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 41, by norm_num⟩
private theorem exists_77 : ∃ x y z : ℤ, 24*(77 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 43, by norm_num⟩
private theorem exists_78 : ∃ x y z : ℤ, 24*(78 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 15, 23, by norm_num⟩
private theorem exists_79 : ∃ x y z : ℤ, 24*(79 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 43, by norm_num⟩
private theorem exists_80 : ∃ x y z : ℤ, 24*(80 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨2, 3, 43, by norm_num⟩
private theorem exists_81 : ∃ x y z : ℤ, 24*(81 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 11, 35, by norm_num⟩
private theorem exists_82 : ∃ x y z : ℤ, 24*(82 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 41, by norm_num⟩
private theorem exists_83 : ∃ x y z : ℤ, 24*(83 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 43, by norm_num⟩
private theorem exists_84 : ∃ x y z : ℤ, 24*(84 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 17, 17, by norm_num⟩
private theorem exists_85 : ∃ x y z : ℤ, 24*(85 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨2, 17, 17, by norm_num⟩
private theorem exists_86 : ∃ x y z : ℤ, 24*(86 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 6, 43, by norm_num⟩
private theorem exists_87 : ∃ x y z : ℤ, 24*(87 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 11, 37, by norm_num⟩
private theorem exists_88 : ∃ x y z : ℤ, 24*(88 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 18, 13, by norm_num⟩
private theorem exists_89 : ∃ x y z : ℤ, 24*(89 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 43, by norm_num⟩
private theorem exists_90 : ∃ x y z : ℤ, 24*(90 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 9, 41, by norm_num⟩
private theorem exists_91 : ∃ x y z : ℤ, 24*(91 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 15, 29, by norm_num⟩
private theorem exists_92 : ∃ x y z : ℤ, 24*(92 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 47, by norm_num⟩
private theorem exists_93 : ∃ x y z : ℤ, 24*(93 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 13, 35, by norm_num⟩
private theorem exists_94 : ∃ x y z : ℤ, 24*(94 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 47, by norm_num⟩
private theorem exists_95 : ∃ x y z : ℤ, 24*(95 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 19, 11, by norm_num⟩
private theorem exists_96 : ∃ x y z : ℤ, 24*(96 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 15, 31, by norm_num⟩
private theorem exists_97 : ∃ x y z : ℤ, 24*(97 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 9, 43, by norm_num⟩
private theorem exists_98 : ∃ x y z : ℤ, 24*(98 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 47, by norm_num⟩
private theorem exists_99 : ∃ x y z : ℤ, 24*(99 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 13, 37, by norm_num⟩
private theorem exists_100 : ∃ x y z : ℤ, 24*(100 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 49, by norm_num⟩
private theorem exists_101 : ∃ x y z : ℤ, 24*(101 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 2, 49, by norm_num⟩
private theorem exists_102 : ∃ x y z : ℤ, 24*(102 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 49, by norm_num⟩
private theorem exists_103 : ∃ x y z : ℤ, 24*(103 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 18, 23, by norm_num⟩
private theorem exists_104 : ∃ x y z : ℤ, 24*(104 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 47, by norm_num⟩
private theorem exists_105 : ∃ x y z : ℤ, 24*(105 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 19, 19, by norm_num⟩
private theorem exists_106 : ∃ x y z : ℤ, 24*(106 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 49, by norm_num⟩
private theorem exists_107 : ∃ x y z : ℤ, 24*(107 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 11, 43, by norm_num⟩
private theorem exists_108 : ∃ x y z : ℤ, 24*(108 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 8, 47, by norm_num⟩
private theorem exists_109 : ∃ x y z : ℤ, 24*(109 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 6, 49, by norm_num⟩
private theorem exists_110 : ∃ x y z : ℤ, 24*(110 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 21, 1, by norm_num⟩
private theorem exists_111 : ∃ x y z : ℤ, 24*(111 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 21, 5, by norm_num⟩
private theorem exists_112 : ∃ x y z : ℤ, 24*(112 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 49, by norm_num⟩
private theorem exists_113 : ∃ x y z : ℤ, 24*(113 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 15, 37, by norm_num⟩
private theorem exists_114 : ∃ x y z : ℤ, 24*(114 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨2, 15, 37, by norm_num⟩
private theorem exists_115 : ∃ x y z : ℤ, 24*(115 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 21, 11, by norm_num⟩
private theorem exists_116 : ∃ x y z : ℤ, 24*(116 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 19, 25, by norm_num⟩
private theorem exists_117 : ∃ x y z : ℤ, 24*(117 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 53, by norm_num⟩
private theorem exists_118 : ∃ x y z : ℤ, 24*(118 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 2, 53, by norm_num⟩
private theorem exists_119 : ∃ x y z : ℤ, 24*(119 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 53, by norm_num⟩
private theorem exists_120 : ∃ x y z : ℤ, 24*(120 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 9, 49, by norm_num⟩
private theorem exists_121 : ∃ x y z : ℤ, 24*(121 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 4, 53, by norm_num⟩
private theorem exists_122 : ∃ x y z : ℤ, 24*(122 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 11, 47, by norm_num⟩
private theorem exists_123 : ∃ x y z : ℤ, 24*(123 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 53, by norm_num⟩
private theorem exists_124 : ∃ x y z : ℤ, 24*(124 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨2, 5, 53, by norm_num⟩
private theorem exists_125 : ∃ x y z : ℤ, 24*(125 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 19, 29, by norm_num⟩
private theorem exists_126 : ∃ x y z : ℤ, 24*(126 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 55, by norm_num⟩
private theorem exists_127 : ∃ x y z : ℤ, 24*(127 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 2, 55, by norm_num⟩
private theorem exists_128 : ∃ x y z : ℤ, 24*(128 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 55, by norm_num⟩
private theorem exists_129 : ∃ x y z : ℤ, 24*(129 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 53, by norm_num⟩
private theorem exists_130 : ∃ x y z : ℤ, 24*(130 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 11, 49, by norm_num⟩
private theorem exists_131 : ∃ x y z : ℤ, 24*(131 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨2, 11, 49, by norm_num⟩
private theorem exists_132 : ∃ x y z : ℤ, 24*(132 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 5, 55, by norm_num⟩
private theorem exists_133 : ∃ x y z : ℤ, 24*(133 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 15, 43, by norm_num⟩
private theorem exists_134 : ∃ x y z : ℤ, 24*(134 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 13, 47, by norm_num⟩
private theorem exists_135 : ∃ x y z : ℤ, 24*(135 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 6, 55, by norm_num⟩
private theorem exists_136 : ∃ x y z : ℤ, 24*(136 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 21, 25, by norm_num⟩
private theorem exists_137 : ∃ x y z : ℤ, 24*(137 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 9, 53, by norm_num⟩
private theorem exists_138 : ∃ x y z : ℤ, 24*(138 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 7, 55, by norm_num⟩
private theorem exists_139 : ∃ x y z : ℤ, 24*(139 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 23, 13, by norm_num⟩
private theorem exists_140 : ∃ x y z : ℤ, 24*(140 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 20, 31, by norm_num⟩
private theorem exists_141 : ∃ x y z : ℤ, 24*(141 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 19, 35, by norm_num⟩
private theorem exists_142 : ∃ x y z : ℤ, 24*(142 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 13, 49, by norm_num⟩
private theorem exists_143 : ∃ x y z : ℤ, 24*(143 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨1, 22, 23, by norm_num⟩
private theorem exists_144 : ∃ x y z : ℤ, 24*(144 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 23, 17, by norm_num⟩
private theorem exists_145 : ∃ x y z : ℤ, 24*(145 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 1, 59, by norm_num⟩
private theorem exists_146 : ∃ x y z : ℤ, 24*(146 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 9, 55, by norm_num⟩
private theorem exists_147 : ∃ x y z : ℤ, 24*(147 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 3, 59, by norm_num⟩
private theorem exists_148 : ∃ x y z : ℤ, 24*(148 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 15, 47, by norm_num⟩
private theorem exists_149 : ∃ x y z : ℤ, 24*(149 : ℤ)+7 = 6*x^2+6*y^2+z^2 :=
  ⟨0, 17, 43, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) :
    ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2 := by
  interval_cases n
  · exact exists_0
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) :
    ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2 := by
  interval_cases n
  · exact exists_20
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) :
    ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2 := by
  interval_cases n
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) :
    ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2 := by
  interval_cases n
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) :
    ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2 := by
  interval_cases n
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) :
    ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2 := by
  interval_cases n
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) :
    ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2 := by
  interval_cases n
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
private theorem exists_block_140_149 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 149) :
    ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2 := by
  interval_cases n
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 149) :
    ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20)
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40)
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60)
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80)
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100)
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120)
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140)
  exact exists_block_140_149 n h140 hN

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 149 → ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2

def H2 : Prop :=
  ∀ n : ℕ, 149 < n → ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2

theorem H1_holds : H1 := by
  intro n hN
  exact exists_of_range n (Nat.zero_le n) hN

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_2_R2_H2_R1.H4 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 149 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_OeisA253187_conjecture_2_R2_H2_R1_H4_R1
