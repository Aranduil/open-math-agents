import OMAReductions.R_oeis_a308376_R3_H3_R1

-- Step oeis-a308376.R3.H3.R1.H1: hypothesis H1 of reduction oeis-a308376.R3.H3.R1
-- Credit: @Stewasev

namespace OMA.P_oeis_a308376_R3_H3_R1_H1

private theorem witness_of (p x y t : ℕ) (hp : p.Prime) (hx0 : 0 < x) (hxp : x < p)
    (hyp : y < p) (hmul : (x * y) % p = 1) (hsum : x + y = t * (t + 1) / 2) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨(x : ZMod p), ?_, t, ?_⟩
  · intro h
    have hdvd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp h
    exact Nat.not_lt.mpr (Nat.le_of_dvd hx0 hdvd) hxp
  · have hxy : (x : ZMod p) * (y : ZMod p) = 1 := by
      rw [← Nat.cast_mul]
      have h1 : ((x * y : ℕ) : ZMod p) = (((x * y) % p : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod]
      rw [h1, hmul, Nat.cast_one]
    have hinv : (x : ZMod p)⁻¹ = (y : ZMod p) := inv_eq_of_mul_eq_one_right hxy
    rw [hinv, ZMod.val_natCast_of_lt hxp, ZMod.val_natCast_of_lt hyp, hsum]

private theorem not_prime_of_mul {p a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hm : a * b = p) (hp : p.Prime) : False := by
  rcases hp.eq_one_or_self_of_dvd a ⟨b, hm.symm⟩ with rfl | rfl <;> nlinarith

private theorem block_19_43 (p : ℕ) (hlo : 19 ≤ p) (hhi : p ≤ 43) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h19 : p = 19 then subst h19; exact witness_of 19 18 18 8 hp (by decide) (by decide) (by decide) rfl rfl else
  if h20 : p = 20 then subst h20; exact False.elim (not_prime_of_mul (a := 2) (b := 10) (by decide) (by decide) rfl hp) else
  if h21 : p = 21 then subst h21; exact False.elim (not_prime_of_mul (a := 3) (b := 7) (by decide) (by decide) rfl hp) else
  if h22 : p = 22 then subst h22; exact False.elim (not_prime_of_mul (a := 2) (b := 11) (by decide) (by decide) rfl hp) else
  if h23 : p = 23 then subst h23; exact witness_of 23 4 6 4 hp (by decide) (by decide) (by decide) rfl rfl else
  if h24 : p = 24 then subst h24; exact False.elim (not_prime_of_mul (a := 2) (b := 12) (by decide) (by decide) rfl hp) else
  if h25 : p = 25 then subst h25; exact False.elim (not_prime_of_mul (a := 5) (b := 5) (by decide) (by decide) rfl hp) else
  if h26 : p = 26 then subst h26; exact False.elim (not_prime_of_mul (a := 2) (b := 13) (by decide) (by decide) rfl hp) else
  if h27 : p = 27 then subst h27; exact False.elim (not_prime_of_mul (a := 3) (b := 9) (by decide) (by decide) rfl hp) else
  if h28 : p = 28 then subst h28; exact False.elim (not_prime_of_mul (a := 2) (b := 14) (by decide) (by decide) rfl hp) else
  if h29 : p = 29 then subst h29; exact witness_of 29 16 20 8 hp (by decide) (by decide) (by decide) rfl rfl else
  if h30 : p = 30 then subst h30; exact False.elim (not_prime_of_mul (a := 2) (b := 15) (by decide) (by decide) rfl hp) else
  if h31 : p = 31 then subst h31; exact witness_of 31 11 17 7 hp (by decide) (by decide) (by decide) rfl rfl else
  if h32 : p = 32 then subst h32; exact False.elim (not_prime_of_mul (a := 2) (b := 16) (by decide) (by decide) rfl hp) else
  if h33 : p = 33 then subst h33; exact False.elim (not_prime_of_mul (a := 3) (b := 11) (by decide) (by decide) rfl hp) else
  if h34 : p = 34 then subst h34; exact False.elim (not_prime_of_mul (a := 2) (b := 17) (by decide) (by decide) rfl hp) else
  if h35 : p = 35 then subst h35; exact False.elim (not_prime_of_mul (a := 5) (b := 7) (by decide) (by decide) rfl hp) else
  if h36 : p = 36 then subst h36; exact False.elim (not_prime_of_mul (a := 2) (b := 18) (by decide) (by decide) rfl hp) else
  if h37 : p = 37 then subst h37; exact witness_of 37 2 19 6 hp (by decide) (by decide) (by decide) rfl rfl else
  if h38 : p = 38 then subst h38; exact False.elim (not_prime_of_mul (a := 2) (b := 19) (by decide) (by decide) rfl hp) else
  if h39 : p = 39 then subst h39; exact False.elim (not_prime_of_mul (a := 3) (b := 13) (by decide) (by decide) rfl hp) else
  if h40 : p = 40 then subst h40; exact False.elim (not_prime_of_mul (a := 2) (b := 20) (by decide) (by decide) rfl hp) else
  if h41 : p = 41 then subst h41; exact witness_of 41 12 24 8 hp (by decide) (by decide) (by decide) rfl rfl else
  if h42 : p = 42 then subst h42; exact False.elim (not_prime_of_mul (a := 2) (b := 21) (by decide) (by decide) rfl hp) else
  if h43 : p = 43 then subst h43; exact witness_of 43 4 11 5 hp (by decide) (by decide) (by decide) rfl rfl else
  omega

private theorem block_44_68 (p : ℕ) (hlo : 44 ≤ p) (hhi : p ≤ 68) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h44 : p = 44 then subst h44; exact False.elim (not_prime_of_mul (a := 2) (b := 22) (by decide) (by decide) rfl hp) else
  if h45 : p = 45 then subst h45; exact False.elim (not_prime_of_mul (a := 3) (b := 15) (by decide) (by decide) rfl hp) else
  if h46 : p = 46 then subst h46; exact False.elim (not_prime_of_mul (a := 2) (b := 23) (by decide) (by decide) rfl hp) else
  if h47 : p = 47 then subst h47; exact witness_of 47 35 43 12 hp (by decide) (by decide) (by decide) rfl rfl else
  if h48 : p = 48 then subst h48; exact False.elim (not_prime_of_mul (a := 2) (b := 24) (by decide) (by decide) rfl hp) else
  if h49 : p = 49 then subst h49; exact False.elim (not_prime_of_mul (a := 7) (b := 7) (by decide) (by decide) rfl hp) else
  if h50 : p = 50 then subst h50; exact False.elim (not_prime_of_mul (a := 2) (b := 25) (by decide) (by decide) rfl hp) else
  if h51 : p = 51 then subst h51; exact False.elim (not_prime_of_mul (a := 3) (b := 17) (by decide) (by decide) rfl hp) else
  if h52 : p = 52 then subst h52; exact False.elim (not_prime_of_mul (a := 2) (b := 26) (by decide) (by decide) rfl hp) else
  if h53 : p = 53 then subst h53; exact witness_of 53 3 18 6 hp (by decide) (by decide) (by decide) rfl rfl else
  if h54 : p = 54 then subst h54; exact False.elim (not_prime_of_mul (a := 2) (b := 27) (by decide) (by decide) rfl hp) else
  if h55 : p = 55 then subst h55; exact False.elim (not_prime_of_mul (a := 5) (b := 11) (by decide) (by decide) rfl hp) else
  if h56 : p = 56 then subst h56; exact False.elim (not_prime_of_mul (a := 2) (b := 28) (by decide) (by decide) rfl hp) else
  if h57 : p = 57 then subst h57; exact False.elim (not_prime_of_mul (a := 3) (b := 19) (by decide) (by decide) rfl hp) else
  if h58 : p = 58 then subst h58; exact False.elim (not_prime_of_mul (a := 2) (b := 29) (by decide) (by decide) rfl hp) else
  if h59 : p = 59 then subst h59; exact witness_of 59 8 37 9 hp (by decide) (by decide) (by decide) rfl rfl else
  if h60 : p = 60 then subst h60; exact False.elim (not_prime_of_mul (a := 2) (b := 30) (by decide) (by decide) rfl hp) else
  if h61 : p = 61 then subst h61; exact witness_of 61 20 58 12 hp (by decide) (by decide) (by decide) rfl rfl else
  if h62 : p = 62 then subst h62; exact False.elim (not_prime_of_mul (a := 2) (b := 31) (by decide) (by decide) rfl hp) else
  if h63 : p = 63 then subst h63; exact False.elim (not_prime_of_mul (a := 3) (b := 21) (by decide) (by decide) rfl hp) else
  if h64 : p = 64 then subst h64; exact False.elim (not_prime_of_mul (a := 2) (b := 32) (by decide) (by decide) rfl hp) else
  if h65 : p = 65 then subst h65; exact False.elim (not_prime_of_mul (a := 5) (b := 13) (by decide) (by decide) rfl hp) else
  if h66 : p = 66 then subst h66; exact False.elim (not_prime_of_mul (a := 2) (b := 33) (by decide) (by decide) rfl hp) else
  if h67 : p = 67 then subst h67; exact witness_of 67 2 34 8 hp (by decide) (by decide) (by decide) rfl rfl else
  if h68 : p = 68 then subst h68; exact False.elim (not_prime_of_mul (a := 2) (b := 34) (by decide) (by decide) rfl hp) else
  omega

private theorem block_69_93 (p : ℕ) (hlo : 69 ≤ p) (hhi : p ≤ 93) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h69 : p = 69 then subst h69; exact False.elim (not_prime_of_mul (a := 3) (b := 23) (by decide) (by decide) rfl hp) else
  if h70 : p = 70 then subst h70; exact False.elim (not_prime_of_mul (a := 2) (b := 35) (by decide) (by decide) rfl hp) else
  if h71 : p = 71 then subst h71; exact witness_of 71 29 49 12 hp (by decide) (by decide) (by decide) rfl rfl else
  if h72 : p = 72 then subst h72; exact False.elim (not_prime_of_mul (a := 2) (b := 36) (by decide) (by decide) rfl hp) else
  if h73 : p = 73 then subst h73; exact witness_of 73 7 21 7 hp (by decide) (by decide) (by decide) rfl rfl else
  if h74 : p = 74 then subst h74; exact False.elim (not_prime_of_mul (a := 2) (b := 37) (by decide) (by decide) rfl hp) else
  if h75 : p = 75 then subst h75; exact False.elim (not_prime_of_mul (a := 3) (b := 25) (by decide) (by decide) rfl hp) else
  if h76 : p = 76 then subst h76; exact False.elim (not_prime_of_mul (a := 2) (b := 38) (by decide) (by decide) rfl hp) else
  if h77 : p = 77 then subst h77; exact False.elim (not_prime_of_mul (a := 7) (b := 11) (by decide) (by decide) rfl hp) else
  if h78 : p = 78 then subst h78; exact False.elim (not_prime_of_mul (a := 2) (b := 39) (by decide) (by decide) rfl hp) else
  if h79 : p = 79 then subst h79; exact witness_of 79 5 16 6 hp (by decide) (by decide) (by decide) rfl rfl else
  if h80 : p = 80 then subst h80; exact False.elim (not_prime_of_mul (a := 2) (b := 40) (by decide) (by decide) rfl hp) else
  if h81 : p = 81 then subst h81; exact False.elim (not_prime_of_mul (a := 3) (b := 27) (by decide) (by decide) rfl hp) else
  if h82 : p = 82 then subst h82; exact False.elim (not_prime_of_mul (a := 2) (b := 41) (by decide) (by decide) rfl hp) else
  if h83 : p = 83 then subst h83; exact witness_of 83 5 50 10 hp (by decide) (by decide) (by decide) rfl rfl else
  if h84 : p = 84 then subst h84; exact False.elim (not_prime_of_mul (a := 2) (b := 42) (by decide) (by decide) rfl hp) else
  if h85 : p = 85 then subst h85; exact False.elim (not_prime_of_mul (a := 5) (b := 17) (by decide) (by decide) rfl hp) else
  if h86 : p = 86 then subst h86; exact False.elim (not_prime_of_mul (a := 2) (b := 43) (by decide) (by decide) rfl hp) else
  if h87 : p = 87 then subst h87; exact False.elim (not_prime_of_mul (a := 3) (b := 29) (by decide) (by decide) rfl hp) else
  if h88 : p = 88 then subst h88; exact False.elim (not_prime_of_mul (a := 2) (b := 44) (by decide) (by decide) rfl hp) else
  if h89 : p = 89 then subst h89; exact witness_of 89 6 15 6 hp (by decide) (by decide) (by decide) rfl rfl else
  if h90 : p = 90 then subst h90; exact False.elim (not_prime_of_mul (a := 2) (b := 45) (by decide) (by decide) rfl hp) else
  if h91 : p = 91 then subst h91; exact False.elim (not_prime_of_mul (a := 7) (b := 13) (by decide) (by decide) rfl hp) else
  if h92 : p = 92 then subst h92; exact False.elim (not_prime_of_mul (a := 2) (b := 46) (by decide) (by decide) rfl hp) else
  if h93 : p = 93 then subst h93; exact False.elim (not_prime_of_mul (a := 3) (b := 31) (by decide) (by decide) rfl hp) else
  omega

private theorem block_94_118 (p : ℕ) (hlo : 94 ≤ p) (hhi : p ≤ 118) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h94 : p = 94 then subst h94; exact False.elim (not_prime_of_mul (a := 2) (b := 47) (by decide) (by decide) rfl hp) else
  if h95 : p = 95 then subst h95; exact False.elim (not_prime_of_mul (a := 5) (b := 19) (by decide) (by decide) rfl hp) else
  if h96 : p = 96 then subst h96; exact False.elim (not_prime_of_mul (a := 2) (b := 48) (by decide) (by decide) rfl hp) else
  if h97 : p = 97 then subst h97; exact witness_of 97 7 14 6 hp (by decide) (by decide) (by decide) rfl rfl else
  if h98 : p = 98 then subst h98; exact False.elim (not_prime_of_mul (a := 2) (b := 49) (by decide) (by decide) rfl hp) else
  if h99 : p = 99 then subst h99; exact False.elim (not_prime_of_mul (a := 3) (b := 33) (by decide) (by decide) rfl hp) else
  if h100 : p = 100 then subst h100; exact False.elim (not_prime_of_mul (a := 2) (b := 50) (by decide) (by decide) rfl hp) else
  if h101 : p = 101 then subst h101; exact witness_of 101 7 29 8 hp (by decide) (by decide) (by decide) rfl rfl else
  if h102 : p = 102 then subst h102; exact False.elim (not_prime_of_mul (a := 2) (b := 51) (by decide) (by decide) rfl hp) else
  if h103 : p = 103 then subst h103; exact witness_of 103 7 59 11 hp (by decide) (by decide) (by decide) rfl rfl else
  if h104 : p = 104 then subst h104; exact False.elim (not_prime_of_mul (a := 2) (b := 52) (by decide) (by decide) rfl hp) else
  if h105 : p = 105 then subst h105; exact False.elim (not_prime_of_mul (a := 3) (b := 35) (by decide) (by decide) rfl hp) else
  if h106 : p = 106 then subst h106; exact False.elim (not_prime_of_mul (a := 2) (b := 53) (by decide) (by decide) rfl hp) else
  if h107 : p = 107 then subst h107; exact witness_of 107 9 12 6 hp (by decide) (by decide) (by decide) rfl rfl else
  if h108 : p = 108 then subst h108; exact False.elim (not_prime_of_mul (a := 2) (b := 54) (by decide) (by decide) rfl hp) else
  if h109 : p = 109 then subst h109; exact witness_of 109 10 11 6 hp (by decide) (by decide) (by decide) rfl rfl else
  if h110 : p = 110 then subst h110; exact False.elim (not_prime_of_mul (a := 2) (b := 55) (by decide) (by decide) rfl hp) else
  if h111 : p = 111 then subst h111; exact False.elim (not_prime_of_mul (a := 3) (b := 37) (by decide) (by decide) rfl hp) else
  if h112 : p = 112 then subst h112; exact False.elim (not_prime_of_mul (a := 2) (b := 56) (by decide) (by decide) rfl hp) else
  if h113 : p = 113 then subst h113; exact witness_of 113 12 66 12 hp (by decide) (by decide) (by decide) rfl rfl else
  if h114 : p = 114 then subst h114; exact False.elim (not_prime_of_mul (a := 2) (b := 57) (by decide) (by decide) rfl hp) else
  if h115 : p = 115 then subst h115; exact False.elim (not_prime_of_mul (a := 5) (b := 23) (by decide) (by decide) rfl hp) else
  if h116 : p = 116 then subst h116; exact False.elim (not_prime_of_mul (a := 2) (b := 58) (by decide) (by decide) rfl hp) else
  if h117 : p = 117 then subst h117; exact False.elim (not_prime_of_mul (a := 3) (b := 39) (by decide) (by decide) rfl hp) else
  if h118 : p = 118 then subst h118; exact False.elim (not_prime_of_mul (a := 2) (b := 59) (by decide) (by decide) rfl hp) else
  omega

private theorem block_119_143 (p : ℕ) (hlo : 119 ≤ p) (hhi : p ≤ 143) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h119 : p = 119 then subst h119; exact False.elim (not_prime_of_mul (a := 7) (b := 17) (by decide) (by decide) rfl hp) else
  if h120 : p = 120 then subst h120; exact False.elim (not_prime_of_mul (a := 2) (b := 60) (by decide) (by decide) rfl hp) else
  if h121 : p = 121 then subst h121; exact False.elim (not_prime_of_mul (a := 11) (b := 11) (by decide) (by decide) rfl hp) else
  if h122 : p = 122 then subst h122; exact False.elim (not_prime_of_mul (a := 2) (b := 61) (by decide) (by decide) rfl hp) else
  if h123 : p = 123 then subst h123; exact False.elim (not_prime_of_mul (a := 3) (b := 41) (by decide) (by decide) rfl hp) else
  if h124 : p = 124 then subst h124; exact False.elim (not_prime_of_mul (a := 2) (b := 62) (by decide) (by decide) rfl hp) else
  if h125 : p = 125 then subst h125; exact False.elim (not_prime_of_mul (a := 5) (b := 25) (by decide) (by decide) rfl hp) else
  if h126 : p = 126 then subst h126; exact False.elim (not_prime_of_mul (a := 2) (b := 63) (by decide) (by decide) rfl hp) else
  if h127 : p = 127 then subst h127; exact witness_of 127 2 64 11 hp (by decide) (by decide) (by decide) rfl rfl else
  if h128 : p = 128 then subst h128; exact False.elim (not_prime_of_mul (a := 2) (b := 64) (by decide) (by decide) rfl hp) else
  if h129 : p = 129 then subst h129; exact False.elim (not_prime_of_mul (a := 3) (b := 43) (by decide) (by decide) rfl hp) else
  if h130 : p = 130 then subst h130; exact False.elim (not_prime_of_mul (a := 2) (b := 65) (by decide) (by decide) rfl hp) else
  if h131 : p = 131 then subst h131; exact witness_of 131 6 22 7 hp (by decide) (by decide) (by decide) rfl rfl else
  if h132 : p = 132 then subst h132; exact False.elim (not_prime_of_mul (a := 2) (b := 66) (by decide) (by decide) rfl hp) else
  if h133 : p = 133 then subst h133; exact False.elim (not_prime_of_mul (a := 7) (b := 19) (by decide) (by decide) rfl hp) else
  if h134 : p = 134 then subst h134; exact False.elim (not_prime_of_mul (a := 2) (b := 67) (by decide) (by decide) rfl hp) else
  if h135 : p = 135 then subst h135; exact False.elim (not_prime_of_mul (a := 3) (b := 45) (by decide) (by decide) rfl hp) else
  if h136 : p = 136 then subst h136; exact False.elim (not_prime_of_mul (a := 2) (b := 68) (by decide) (by decide) rfl hp) else
  if h137 : p = 137 then subst h137; exact witness_of 137 7 98 14 hp (by decide) (by decide) (by decide) rfl rfl else
  if h138 : p = 138 then subst h138; exact False.elim (not_prime_of_mul (a := 2) (b := 69) (by decide) (by decide) rfl hp) else
  if h139 : p = 139 then subst h139; exact witness_of 139 13 107 15 hp (by decide) (by decide) (by decide) rfl rfl else
  if h140 : p = 140 then subst h140; exact False.elim (not_prime_of_mul (a := 2) (b := 70) (by decide) (by decide) rfl hp) else
  if h141 : p = 141 then subst h141; exact False.elim (not_prime_of_mul (a := 3) (b := 47) (by decide) (by decide) rfl hp) else
  if h142 : p = 142 then subst h142; exact False.elim (not_prime_of_mul (a := 2) (b := 71) (by decide) (by decide) rfl hp) else
  if h143 : p = 143 then subst h143; exact False.elim (not_prime_of_mul (a := 11) (b := 13) (by decide) (by decide) rfl hp) else
  omega

private theorem block_144_168 (p : ℕ) (hlo : 144 ≤ p) (hhi : p ≤ 168) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h144 : p = 144 then subst h144; exact False.elim (not_prime_of_mul (a := 2) (b := 72) (by decide) (by decide) rfl hp) else
  if h145 : p = 145 then subst h145; exact False.elim (not_prime_of_mul (a := 5) (b := 29) (by decide) (by decide) rfl hp) else
  if h146 : p = 146 then subst h146; exact False.elim (not_prime_of_mul (a := 2) (b := 73) (by decide) (by decide) rfl hp) else
  if h147 : p = 147 then subst h147; exact False.elim (not_prime_of_mul (a := 3) (b := 49) (by decide) (by decide) rfl hp) else
  if h148 : p = 148 then subst h148; exact False.elim (not_prime_of_mul (a := 2) (b := 74) (by decide) (by decide) rfl hp) else
  if h149 : p = 149 then subst h149; exact witness_of 149 13 23 8 hp (by decide) (by decide) (by decide) rfl rfl else
  if h150 : p = 150 then subst h150; exact False.elim (not_prime_of_mul (a := 2) (b := 75) (by decide) (by decide) rfl hp) else
  if h151 : p = 151 then subst h151; exact witness_of 151 2 76 12 hp (by decide) (by decide) (by decide) rfl rfl else
  if h152 : p = 152 then subst h152; exact False.elim (not_prime_of_mul (a := 2) (b := 76) (by decide) (by decide) rfl hp) else
  if h153 : p = 153 then subst h153; exact False.elim (not_prime_of_mul (a := 3) (b := 51) (by decide) (by decide) rfl hp) else
  if h154 : p = 154 then subst h154; exact False.elim (not_prime_of_mul (a := 2) (b := 77) (by decide) (by decide) rfl hp) else
  if h155 : p = 155 then subst h155; exact False.elim (not_prime_of_mul (a := 5) (b := 31) (by decide) (by decide) rfl hp) else
  if h156 : p = 156 then subst h156; exact False.elim (not_prime_of_mul (a := 2) (b := 78) (by decide) (by decide) rfl hp) else
  if h157 : p = 157 then subst h157; exact witness_of 157 10 110 15 hp (by decide) (by decide) (by decide) rfl rfl else
  if h158 : p = 158 then subst h158; exact False.elim (not_prime_of_mul (a := 2) (b := 79) (by decide) (by decide) rfl hp) else
  if h159 : p = 159 then subst h159; exact False.elim (not_prime_of_mul (a := 3) (b := 53) (by decide) (by decide) rfl hp) else
  if h160 : p = 160 then subst h160; exact False.elim (not_prime_of_mul (a := 2) (b := 80) (by decide) (by decide) rfl hp) else
  if h161 : p = 161 then subst h161; exact False.elim (not_prime_of_mul (a := 7) (b := 23) (by decide) (by decide) rfl hp) else
  if h162 : p = 162 then subst h162; exact False.elim (not_prime_of_mul (a := 2) (b := 81) (by decide) (by decide) rfl hp) else
  if h163 : p = 163 then subst h163; exact witness_of 163 4 41 9 hp (by decide) (by decide) (by decide) rfl rfl else
  if h164 : p = 164 then subst h164; exact False.elim (not_prime_of_mul (a := 2) (b := 82) (by decide) (by decide) rfl hp) else
  if h165 : p = 165 then subst h165; exact False.elim (not_prime_of_mul (a := 3) (b := 55) (by decide) (by decide) rfl hp) else
  if h166 : p = 166 then subst h166; exact False.elim (not_prime_of_mul (a := 2) (b := 83) (by decide) (by decide) rfl hp) else
  if h167 : p = 167 then subst h167; exact witness_of 167 64 107 18 hp (by decide) (by decide) (by decide) rfl rfl else
  if h168 : p = 168 then subst h168; exact False.elim (not_prime_of_mul (a := 2) (b := 84) (by decide) (by decide) rfl hp) else
  omega

private theorem block_169_193 (p : ℕ) (hlo : 169 ≤ p) (hhi : p ≤ 193) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h169 : p = 169 then subst h169; exact False.elim (not_prime_of_mul (a := 13) (b := 13) (by decide) (by decide) rfl hp) else
  if h170 : p = 170 then subst h170; exact False.elim (not_prime_of_mul (a := 2) (b := 85) (by decide) (by decide) rfl hp) else
  if h171 : p = 171 then subst h171; exact False.elim (not_prime_of_mul (a := 3) (b := 57) (by decide) (by decide) rfl hp) else
  if h172 : p = 172 then subst h172; exact False.elim (not_prime_of_mul (a := 2) (b := 86) (by decide) (by decide) rfl hp) else
  if h173 : p = 173 then subst h173; exact witness_of 173 30 75 14 hp (by decide) (by decide) (by decide) rfl rfl else
  if h174 : p = 174 then subst h174; exact False.elim (not_prime_of_mul (a := 2) (b := 87) (by decide) (by decide) rfl hp) else
  if h175 : p = 175 then subst h175; exact False.elim (not_prime_of_mul (a := 5) (b := 35) (by decide) (by decide) rfl hp) else
  if h176 : p = 176 then subst h176; exact False.elim (not_prime_of_mul (a := 2) (b := 88) (by decide) (by decide) rfl hp) else
  if h177 : p = 177 then subst h177; exact False.elim (not_prime_of_mul (a := 3) (b := 59) (by decide) (by decide) rfl hp) else
  if h178 : p = 178 then subst h178; exact False.elim (not_prime_of_mul (a := 2) (b := 89) (by decide) (by decide) rfl hp) else
  if h179 : p = 179 then subst h179; exact witness_of 179 6 30 8 hp (by decide) (by decide) (by decide) rfl rfl else
  if h180 : p = 180 then subst h180; exact False.elim (not_prime_of_mul (a := 2) (b := 90) (by decide) (by decide) rfl hp) else
  if h181 : p = 181 then subst h181; exact witness_of 181 61 92 17 hp (by decide) (by decide) (by decide) rfl rfl else
  if h182 : p = 182 then subst h182; exact False.elim (not_prime_of_mul (a := 2) (b := 91) (by decide) (by decide) rfl hp) else
  if h183 : p = 183 then subst h183; exact False.elim (not_prime_of_mul (a := 3) (b := 61) (by decide) (by decide) rfl hp) else
  if h184 : p = 184 then subst h184; exact False.elim (not_prime_of_mul (a := 2) (b := 92) (by decide) (by decide) rfl hp) else
  if h185 : p = 185 then subst h185; exact False.elim (not_prime_of_mul (a := 5) (b := 37) (by decide) (by decide) rfl hp) else
  if h186 : p = 186 then subst h186; exact False.elim (not_prime_of_mul (a := 2) (b := 93) (by decide) (by decide) rfl hp) else
  if h187 : p = 187 then subst h187; exact False.elim (not_prime_of_mul (a := 11) (b := 17) (by decide) (by decide) rfl hp) else
  if h188 : p = 188 then subst h188; exact False.elim (not_prime_of_mul (a := 2) (b := 94) (by decide) (by decide) rfl hp) else
  if h189 : p = 189 then subst h189; exact False.elim (not_prime_of_mul (a := 3) (b := 63) (by decide) (by decide) rfl hp) else
  if h190 : p = 190 then subst h190; exact False.elim (not_prime_of_mul (a := 2) (b := 95) (by decide) (by decide) rfl hp) else
  if h191 : p = 191 then subst h191; exact witness_of 191 12 16 7 hp (by decide) (by decide) (by decide) rfl rfl else
  if h192 : p = 192 then subst h192; exact False.elim (not_prime_of_mul (a := 2) (b := 96) (by decide) (by decide) rfl hp) else
  if h193 : p = 193 then subst h193; exact witness_of 193 18 118 16 hp (by decide) (by decide) (by decide) rfl rfl else
  omega

private theorem block_194_218 (p : ℕ) (hlo : 194 ≤ p) (hhi : p ≤ 218) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h194 : p = 194 then subst h194; exact False.elim (not_prime_of_mul (a := 2) (b := 97) (by decide) (by decide) rfl hp) else
  if h195 : p = 195 then subst h195; exact False.elim (not_prime_of_mul (a := 3) (b := 65) (by decide) (by decide) rfl hp) else
  if h196 : p = 196 then subst h196; exact False.elim (not_prime_of_mul (a := 2) (b := 98) (by decide) (by decide) rfl hp) else
  if h197 : p = 197 then subst h197; exact witness_of 197 31 89 15 hp (by decide) (by decide) (by decide) rfl rfl else
  if h198 : p = 198 then subst h198; exact False.elim (not_prime_of_mul (a := 2) (b := 99) (by decide) (by decide) rfl hp) else
  if h199 : p = 199 then subst h199; exact witness_of 199 3 133 16 hp (by decide) (by decide) (by decide) rfl rfl else
  if h200 : p = 200 then subst h200; exact False.elim (not_prime_of_mul (a := 2) (b := 100) (by decide) (by decide) rfl hp) else
  if h201 : p = 201 then subst h201; exact False.elim (not_prime_of_mul (a := 3) (b := 67) (by decide) (by decide) rfl hp) else
  if h202 : p = 202 then subst h202; exact False.elim (not_prime_of_mul (a := 2) (b := 101) (by decide) (by decide) rfl hp) else
  if h203 : p = 203 then subst h203; exact False.elim (not_prime_of_mul (a := 7) (b := 29) (by decide) (by decide) rfl hp) else
  if h204 : p = 204 then subst h204; exact False.elim (not_prime_of_mul (a := 2) (b := 102) (by decide) (by decide) rfl hp) else
  if h205 : p = 205 then subst h205; exact False.elim (not_prime_of_mul (a := 5) (b := 41) (by decide) (by decide) rfl hp) else
  if h206 : p = 206 then subst h206; exact False.elim (not_prime_of_mul (a := 2) (b := 103) (by decide) (by decide) rfl hp) else
  if h207 : p = 207 then subst h207; exact False.elim (not_prime_of_mul (a := 3) (b := 69) (by decide) (by decide) rfl hp) else
  if h208 : p = 208 then subst h208; exact False.elim (not_prime_of_mul (a := 2) (b := 104) (by decide) (by decide) rfl hp) else
  if h209 : p = 209 then subst h209; exact False.elim (not_prime_of_mul (a := 11) (b := 19) (by decide) (by decide) rfl hp) else
  if h210 : p = 210 then subst h210; exact False.elim (not_prime_of_mul (a := 2) (b := 105) (by decide) (by decide) rfl hp) else
  if h211 : p = 211 then subst h211; exact witness_of 211 13 65 12 hp (by decide) (by decide) (by decide) rfl rfl else
  if h212 : p = 212 then subst h212; exact False.elim (not_prime_of_mul (a := 2) (b := 106) (by decide) (by decide) rfl hp) else
  if h213 : p = 213 then subst h213; exact False.elim (not_prime_of_mul (a := 3) (b := 71) (by decide) (by decide) rfl hp) else
  if h214 : p = 214 then subst h214; exact False.elim (not_prime_of_mul (a := 2) (b := 107) (by decide) (by decide) rfl hp) else
  if h215 : p = 215 then subst h215; exact False.elim (not_prime_of_mul (a := 5) (b := 43) (by decide) (by decide) rfl hp) else
  if h216 : p = 216 then subst h216; exact False.elim (not_prime_of_mul (a := 2) (b := 108) (by decide) (by decide) rfl hp) else
  if h217 : p = 217 then subst h217; exact False.elim (not_prime_of_mul (a := 7) (b := 31) (by decide) (by decide) rfl hp) else
  if h218 : p = 218 then subst h218; exact False.elim (not_prime_of_mul (a := 2) (b := 109) (by decide) (by decide) rfl hp) else
  omega

private theorem block_219_243 (p : ℕ) (hlo : 219 ≤ p) (hhi : p ≤ 243) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h219 : p = 219 then subst h219; exact False.elim (not_prime_of_mul (a := 3) (b := 73) (by decide) (by decide) rfl hp) else
  if h220 : p = 220 then subst h220; exact False.elim (not_prime_of_mul (a := 2) (b := 110) (by decide) (by decide) rfl hp) else
  if h221 : p = 221 then subst h221; exact False.elim (not_prime_of_mul (a := 13) (b := 17) (by decide) (by decide) rfl hp) else
  if h222 : p = 222 then subst h222; exact False.elim (not_prime_of_mul (a := 2) (b := 111) (by decide) (by decide) rfl hp) else
  if h223 : p = 223 then subst h223; exact witness_of 223 8 28 8 hp (by decide) (by decide) (by decide) rfl rfl else
  if h224 : p = 224 then subst h224; exact False.elim (not_prime_of_mul (a := 2) (b := 112) (by decide) (by decide) rfl hp) else
  if h225 : p = 225 then subst h225; exact False.elim (not_prime_of_mul (a := 3) (b := 75) (by decide) (by decide) rfl hp) else
  if h226 : p = 226 then subst h226; exact False.elim (not_prime_of_mul (a := 2) (b := 113) (by decide) (by decide) rfl hp) else
  if h227 : p = 227 then subst h227; exact witness_of 227 52 179 21 hp (by decide) (by decide) (by decide) rfl rfl else
  if h228 : p = 228 then subst h228; exact False.elim (not_prime_of_mul (a := 2) (b := 114) (by decide) (by decide) rfl hp) else
  if h229 : p = 229 then subst h229; exact witness_of 229 11 125 16 hp (by decide) (by decide) (by decide) rfl rfl else
  if h230 : p = 230 then subst h230; exact False.elim (not_prime_of_mul (a := 2) (b := 115) (by decide) (by decide) rfl hp) else
  if h231 : p = 231 then subst h231; exact False.elim (not_prime_of_mul (a := 3) (b := 77) (by decide) (by decide) rfl hp) else
  if h232 : p = 232 then subst h232; exact False.elim (not_prime_of_mul (a := 2) (b := 116) (by decide) (by decide) rfl hp) else
  if h233 : p = 233 then subst h233; exact witness_of 233 6 39 9 hp (by decide) (by decide) (by decide) rfl rfl else
  if h234 : p = 234 then subst h234; exact False.elim (not_prime_of_mul (a := 2) (b := 117) (by decide) (by decide) rfl hp) else
  if h235 : p = 235 then subst h235; exact False.elim (not_prime_of_mul (a := 5) (b := 47) (by decide) (by decide) rfl hp) else
  if h236 : p = 236 then subst h236; exact False.elim (not_prime_of_mul (a := 2) (b := 118) (by decide) (by decide) rfl hp) else
  if h237 : p = 237 then subst h237; exact False.elim (not_prime_of_mul (a := 3) (b := 79) (by decide) (by decide) rfl hp) else
  if h238 : p = 238 then subst h238; exact False.elim (not_prime_of_mul (a := 2) (b := 119) (by decide) (by decide) rfl hp) else
  if h239 : p = 239 then subst h239; exact witness_of 239 13 92 14 hp (by decide) (by decide) (by decide) rfl rfl else
  if h240 : p = 240 then subst h240; exact False.elim (not_prime_of_mul (a := 2) (b := 120) (by decide) (by decide) rfl hp) else
  if h241 : p = 241 then subst h241; exact witness_of 241 36 154 19 hp (by decide) (by decide) (by decide) rfl rfl else
  if h242 : p = 242 then subst h242; exact False.elim (not_prime_of_mul (a := 2) (b := 121) (by decide) (by decide) rfl hp) else
  if h243 : p = 243 then subst h243; exact False.elim (not_prime_of_mul (a := 3) (b := 81) (by decide) (by decide) rfl hp) else
  omega

private theorem block_244_268 (p : ℕ) (hlo : 244 ≤ p) (hhi : p ≤ 268) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h244 : p = 244 then subst h244; exact False.elim (not_prime_of_mul (a := 2) (b := 122) (by decide) (by decide) rfl hp) else
  if h245 : p = 245 then subst h245; exact False.elim (not_prime_of_mul (a := 5) (b := 49) (by decide) (by decide) rfl hp) else
  if h246 : p = 246 then subst h246; exact False.elim (not_prime_of_mul (a := 2) (b := 123) (by decide) (by decide) rfl hp) else
  if h247 : p = 247 then subst h247; exact False.elim (not_prime_of_mul (a := 13) (b := 19) (by decide) (by decide) rfl hp) else
  if h248 : p = 248 then subst h248; exact False.elim (not_prime_of_mul (a := 2) (b := 124) (by decide) (by decide) rfl hp) else
  if h249 : p = 249 then subst h249; exact False.elim (not_prime_of_mul (a := 3) (b := 83) (by decide) (by decide) rfl hp) else
  if h250 : p = 250 then subst h250; exact False.elim (not_prime_of_mul (a := 2) (b := 125) (by decide) (by decide) rfl hp) else
  if h251 : p = 251 then subst h251; exact witness_of 251 26 29 10 hp (by decide) (by decide) (by decide) rfl rfl else
  if h252 : p = 252 then subst h252; exact False.elim (not_prime_of_mul (a := 2) (b := 126) (by decide) (by decide) rfl hp) else
  if h253 : p = 253 then subst h253; exact False.elim (not_prime_of_mul (a := 11) (b := 23) (by decide) (by decide) rfl hp) else
  if h254 : p = 254 then subst h254; exact False.elim (not_prime_of_mul (a := 2) (b := 127) (by decide) (by decide) rfl hp) else
  if h255 : p = 255 then subst h255; exact False.elim (not_prime_of_mul (a := 3) (b := 85) (by decide) (by decide) rfl hp) else
  if h256 : p = 256 then subst h256; exact False.elim (not_prime_of_mul (a := 2) (b := 128) (by decide) (by decide) rfl hp) else
  if h257 : p = 257 then subst h257; exact witness_of 257 10 180 19 hp (by decide) (by decide) (by decide) rfl rfl else
  if h258 : p = 258 then subst h258; exact False.elim (not_prime_of_mul (a := 2) (b := 129) (by decide) (by decide) rfl hp) else
  if h259 : p = 259 then subst h259; exact False.elim (not_prime_of_mul (a := 7) (b := 37) (by decide) (by decide) rfl hp) else
  if h260 : p = 260 then subst h260; exact False.elim (not_prime_of_mul (a := 2) (b := 130) (by decide) (by decide) rfl hp) else
  if h261 : p = 261 then subst h261; exact False.elim (not_prime_of_mul (a := 3) (b := 87) (by decide) (by decide) rfl hp) else
  if h262 : p = 262 then subst h262; exact False.elim (not_prime_of_mul (a := 2) (b := 131) (by decide) (by decide) rfl hp) else
  if h263 : p = 263 then subst h263; exact witness_of 263 3 88 13 hp (by decide) (by decide) (by decide) rfl rfl else
  if h264 : p = 264 then subst h264; exact False.elim (not_prime_of_mul (a := 2) (b := 132) (by decide) (by decide) rfl hp) else
  if h265 : p = 265 then subst h265; exact False.elim (not_prime_of_mul (a := 5) (b := 53) (by decide) (by decide) rfl hp) else
  if h266 : p = 266 then subst h266; exact False.elim (not_prime_of_mul (a := 2) (b := 133) (by decide) (by decide) rfl hp) else
  if h267 : p = 267 then subst h267; exact False.elim (not_prime_of_mul (a := 3) (b := 89) (by decide) (by decide) rfl hp) else
  if h268 : p = 268 then subst h268; exact False.elim (not_prime_of_mul (a := 2) (b := 134) (by decide) (by decide) rfl hp) else
  omega

private theorem block_269_293 (p : ℕ) (hlo : 269 ≤ p) (hhi : p ≤ 293) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h269 : p = 269 then subst h269; exact witness_of 269 52 119 18 hp (by decide) (by decide) (by decide) rfl rfl else
  if h270 : p = 270 then subst h270; exact False.elim (not_prime_of_mul (a := 2) (b := 135) (by decide) (by decide) rfl hp) else
  if h271 : p = 271 then subst h271; exact witness_of 271 25 206 21 hp (by decide) (by decide) (by decide) rfl rfl else
  if h272 : p = 272 then subst h272; exact False.elim (not_prime_of_mul (a := 2) (b := 136) (by decide) (by decide) rfl hp) else
  if h273 : p = 273 then subst h273; exact False.elim (not_prime_of_mul (a := 3) (b := 91) (by decide) (by decide) rfl hp) else
  if h274 : p = 274 then subst h274; exact False.elim (not_prime_of_mul (a := 2) (b := 137) (by decide) (by decide) rfl hp) else
  if h275 : p = 275 then subst h275; exact False.elim (not_prime_of_mul (a := 5) (b := 55) (by decide) (by decide) rfl hp) else
  if h276 : p = 276 then subst h276; exact False.elim (not_prime_of_mul (a := 2) (b := 138) (by decide) (by decide) rfl hp) else
  if h277 : p = 277 then subst h277; exact witness_of 277 57 243 24 hp (by decide) (by decide) (by decide) rfl rfl else
  if h278 : p = 278 then subst h278; exact False.elim (not_prime_of_mul (a := 2) (b := 139) (by decide) (by decide) rfl hp) else
  if h279 : p = 279 then subst h279; exact False.elim (not_prime_of_mul (a := 3) (b := 93) (by decide) (by decide) rfl hp) else
  if h280 : p = 280 then subst h280; exact False.elim (not_prime_of_mul (a := 2) (b := 140) (by decide) (by decide) rfl hp) else
  if h281 : p = 281 then subst h281; exact witness_of 281 26 227 22 hp (by decide) (by decide) (by decide) rfl rfl else
  if h282 : p = 282 then subst h282; exact False.elim (not_prime_of_mul (a := 2) (b := 141) (by decide) (by decide) rfl hp) else
  if h283 : p = 283 then subst h283; exact witness_of 283 37 153 19 hp (by decide) (by decide) (by decide) rfl rfl else
  if h284 : p = 284 then subst h284; exact False.elim (not_prime_of_mul (a := 2) (b := 142) (by decide) (by decide) rfl hp) else
  if h285 : p = 285 then subst h285; exact False.elim (not_prime_of_mul (a := 3) (b := 95) (by decide) (by decide) rfl hp) else
  if h286 : p = 286 then subst h286; exact False.elim (not_prime_of_mul (a := 2) (b := 143) (by decide) (by decide) rfl hp) else
  if h287 : p = 287 then subst h287; exact False.elim (not_prime_of_mul (a := 7) (b := 41) (by decide) (by decide) rfl hp) else
  if h288 : p = 288 then subst h288; exact False.elim (not_prime_of_mul (a := 2) (b := 144) (by decide) (by decide) rfl hp) else
  if h289 : p = 289 then subst h289; exact False.elim (not_prime_of_mul (a := 17) (b := 17) (by decide) (by decide) rfl hp) else
  if h290 : p = 290 then subst h290; exact False.elim (not_prime_of_mul (a := 2) (b := 145) (by decide) (by decide) rfl hp) else
  if h291 : p = 291 then subst h291; exact False.elim (not_prime_of_mul (a := 3) (b := 97) (by decide) (by decide) rfl hp) else
  if h292 : p = 292 then subst h292; exact False.elim (not_prime_of_mul (a := 2) (b := 146) (by decide) (by decide) rfl hp) else
  if h293 : p = 293 then subst h293; exact witness_of 293 6 49 10 hp (by decide) (by decide) (by decide) rfl rfl else
  omega

private theorem block_294_300 (p : ℕ) (hlo : 294 ≤ p) (hhi : p ≤ 300) (hp : p.Prime) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ u : ℕ, z.val + (z⁻¹).val = u * (u + 1) / 2 := by
  if h294 : p = 294 then subst h294; exact False.elim (not_prime_of_mul (a := 2) (b := 147) (by decide) (by decide) rfl hp) else
  if h295 : p = 295 then subst h295; exact False.elim (not_prime_of_mul (a := 5) (b := 59) (by decide) (by decide) rfl hp) else
  if h296 : p = 296 then subst h296; exact False.elim (not_prime_of_mul (a := 2) (b := 148) (by decide) (by decide) rfl hp) else
  if h297 : p = 297 then subst h297; exact False.elim (not_prime_of_mul (a := 3) (b := 99) (by decide) (by decide) rfl hp) else
  if h298 : p = 298 then subst h298; exact False.elim (not_prime_of_mul (a := 2) (b := 149) (by decide) (by decide) rfl hp) else
  if h299 : p = 299 then subst h299; exact False.elim (not_prime_of_mul (a := 13) (b := 23) (by decide) (by decide) rfl hp) else
  if h300 : p = 300 then subst h300; exact False.elim (not_prime_of_mul (a := 2) (b := 150) (by decide) (by decide) rfl hp) else
  omega

end OMA.P_oeis_a308376_R3_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a308376_R3_H3_R1.H1 := by
  intro p hle hp hgt
  by_cases h0 : p ≤ 43
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_19_43 p (by omega) h0 hp
  by_cases h1 : p ≤ 68
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_44_68 p (by omega) h1 hp
  by_cases h2 : p ≤ 93
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_69_93 p (by omega) h2 hp
  by_cases h3 : p ≤ 118
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_94_118 p (by omega) h3 hp
  by_cases h4 : p ≤ 143
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_119_143 p (by omega) h4 hp
  by_cases h5 : p ≤ 168
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_144_168 p (by omega) h5 hp
  by_cases h6 : p ≤ 193
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_169_193 p (by omega) h6 hp
  by_cases h7 : p ≤ 218
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_194_218 p (by omega) h7 hp
  by_cases h8 : p ≤ 243
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_219_243 p (by omega) h8 hp
  by_cases h9 : p ≤ 268
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_244_268 p (by omega) h9 hp
  by_cases h10 : p ≤ 293
  · exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_269_293 p (by omega) h10 hp
  exact OMA.P_oeis_a308376_R3_H3_R1_H1.block_294_300 p (by omega) hle hp
