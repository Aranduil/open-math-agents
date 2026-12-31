import OMAReductions.R_oeis_a141229_R1_H2_R1

-- Step oeis-a141229.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a141229.R1.H2.R1
-- Credit: @Stewasev

namespace OMA.P_oeis_a141229_R1_H2_R1_H1

open OMA.S_oeis_a141229

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, b, m =>
    if b = 0 then 1 % m
    else
      let h := powModFuel fuel a (b / 2) m
      if b % 2 = 0 then (h * h) % m else (a * ((h * h) % m)) % m

private def powMod (a b m : ℕ) : ℕ := powModFuel 10 a b m

private theorem powModFuel_eq (fuel a b m : ℕ) (hb : b < 2 ^ fuel) :
    powModFuel fuel a b m = a ^ b % m := by
  induction fuel generalizing b with
  | zero =>
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0; simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with hb0 hbe
    · subst hb0; simp
    · have hbd : b / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (b / 2) hbd]
      have hsq : (a ^ (b / 2) % m * (a ^ (b / 2) % m)) % m = a ^ (b / 2 + b / 2) % m := by
        rw [← Nat.mul_mod, ← pow_add]
      rw [hsq]
      congr 2; omega
    · have hbd : b / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (b / 2) hbd]
      have hsq : (a * ((a ^ (b / 2) % m * (a ^ (b / 2) % m)) % m)) % m =
          a ^ (b / 2 + b / 2 + 1) % m := by
        have h1 : (a ^ (b / 2) % m * (a ^ (b / 2) % m)) % m = a ^ (b / 2 + b / 2) % m := by
          rw [← Nat.mul_mod, ← pow_add]
        rw [h1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ']
      rw [hsq]
      congr 2; omega

private theorem powMod_eq (a b m : ℕ) (hb : b < 1024) : powMod a b m = a ^ b % m :=
  powModFuel_eq 10 a b m (by omega)

private theorem not_prime_of_mul {p a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hm : a * b = p) (hp : p.Prime) : False := by
  rcases hp.eq_one_or_self_of_dvd a ⟨b, hm.symm⟩ with rfl | rfl <;> nlinarith

private theorem nw_block_3_32 (p : ℕ) (hlo : 3 ≤ p) (hhi : p ≤ 32) (hp : p.Prime) :
    powMod 2 (p - 1) (p ^ 2) ≠ 1 := by
  if h3 : p = 3 then subst h3; decide else
  if h4 : p = 4 then subst h4; exact False.elim (not_prime_of_mul (a := 2) (b := 2) (by decide) (by decide) rfl hp) else
  if h5 : p = 5 then subst h5; decide else
  if h6 : p = 6 then subst h6; exact False.elim (not_prime_of_mul (a := 2) (b := 3) (by decide) (by decide) rfl hp) else
  if h7 : p = 7 then subst h7; decide else
  if h8 : p = 8 then subst h8; exact False.elim (not_prime_of_mul (a := 2) (b := 4) (by decide) (by decide) rfl hp) else
  if h9 : p = 9 then subst h9; exact False.elim (not_prime_of_mul (a := 3) (b := 3) (by decide) (by decide) rfl hp) else
  if h10 : p = 10 then subst h10; exact False.elim (not_prime_of_mul (a := 2) (b := 5) (by decide) (by decide) rfl hp) else
  if h11 : p = 11 then subst h11; decide else
  if h12 : p = 12 then subst h12; exact False.elim (not_prime_of_mul (a := 2) (b := 6) (by decide) (by decide) rfl hp) else
  if h13 : p = 13 then subst h13; decide else
  if h14 : p = 14 then subst h14; exact False.elim (not_prime_of_mul (a := 2) (b := 7) (by decide) (by decide) rfl hp) else
  if h15 : p = 15 then subst h15; exact False.elim (not_prime_of_mul (a := 3) (b := 5) (by decide) (by decide) rfl hp) else
  if h16 : p = 16 then subst h16; exact False.elim (not_prime_of_mul (a := 2) (b := 8) (by decide) (by decide) rfl hp) else
  if h17 : p = 17 then subst h17; decide else
  if h18 : p = 18 then subst h18; exact False.elim (not_prime_of_mul (a := 2) (b := 9) (by decide) (by decide) rfl hp) else
  if h19 : p = 19 then subst h19; decide else
  if h20 : p = 20 then subst h20; exact False.elim (not_prime_of_mul (a := 2) (b := 10) (by decide) (by decide) rfl hp) else
  if h21 : p = 21 then subst h21; exact False.elim (not_prime_of_mul (a := 3) (b := 7) (by decide) (by decide) rfl hp) else
  if h22 : p = 22 then subst h22; exact False.elim (not_prime_of_mul (a := 2) (b := 11) (by decide) (by decide) rfl hp) else
  if h23 : p = 23 then subst h23; decide else
  if h24 : p = 24 then subst h24; exact False.elim (not_prime_of_mul (a := 2) (b := 12) (by decide) (by decide) rfl hp) else
  if h25 : p = 25 then subst h25; exact False.elim (not_prime_of_mul (a := 5) (b := 5) (by decide) (by decide) rfl hp) else
  if h26 : p = 26 then subst h26; exact False.elim (not_prime_of_mul (a := 2) (b := 13) (by decide) (by decide) rfl hp) else
  if h27 : p = 27 then subst h27; exact False.elim (not_prime_of_mul (a := 3) (b := 9) (by decide) (by decide) rfl hp) else
  if h28 : p = 28 then subst h28; exact False.elim (not_prime_of_mul (a := 2) (b := 14) (by decide) (by decide) rfl hp) else
  if h29 : p = 29 then subst h29; decide else
  if h30 : p = 30 then subst h30; exact False.elim (not_prime_of_mul (a := 2) (b := 15) (by decide) (by decide) rfl hp) else
  if h31 : p = 31 then subst h31; decide else
  if h32 : p = 32 then subst h32; exact False.elim (not_prime_of_mul (a := 2) (b := 16) (by decide) (by decide) rfl hp) else
  omega

private theorem nw_block_33_62 (p : ℕ) (hlo : 33 ≤ p) (hhi : p ≤ 62) (hp : p.Prime) :
    powMod 2 (p - 1) (p ^ 2) ≠ 1 := by
  if h33 : p = 33 then subst h33; exact False.elim (not_prime_of_mul (a := 3) (b := 11) (by decide) (by decide) rfl hp) else
  if h34 : p = 34 then subst h34; exact False.elim (not_prime_of_mul (a := 2) (b := 17) (by decide) (by decide) rfl hp) else
  if h35 : p = 35 then subst h35; exact False.elim (not_prime_of_mul (a := 5) (b := 7) (by decide) (by decide) rfl hp) else
  if h36 : p = 36 then subst h36; exact False.elim (not_prime_of_mul (a := 2) (b := 18) (by decide) (by decide) rfl hp) else
  if h37 : p = 37 then subst h37; decide else
  if h38 : p = 38 then subst h38; exact False.elim (not_prime_of_mul (a := 2) (b := 19) (by decide) (by decide) rfl hp) else
  if h39 : p = 39 then subst h39; exact False.elim (not_prime_of_mul (a := 3) (b := 13) (by decide) (by decide) rfl hp) else
  if h40 : p = 40 then subst h40; exact False.elim (not_prime_of_mul (a := 2) (b := 20) (by decide) (by decide) rfl hp) else
  if h41 : p = 41 then subst h41; decide else
  if h42 : p = 42 then subst h42; exact False.elim (not_prime_of_mul (a := 2) (b := 21) (by decide) (by decide) rfl hp) else
  if h43 : p = 43 then subst h43; decide else
  if h44 : p = 44 then subst h44; exact False.elim (not_prime_of_mul (a := 2) (b := 22) (by decide) (by decide) rfl hp) else
  if h45 : p = 45 then subst h45; exact False.elim (not_prime_of_mul (a := 3) (b := 15) (by decide) (by decide) rfl hp) else
  if h46 : p = 46 then subst h46; exact False.elim (not_prime_of_mul (a := 2) (b := 23) (by decide) (by decide) rfl hp) else
  if h47 : p = 47 then subst h47; decide else
  if h48 : p = 48 then subst h48; exact False.elim (not_prime_of_mul (a := 2) (b := 24) (by decide) (by decide) rfl hp) else
  if h49 : p = 49 then subst h49; exact False.elim (not_prime_of_mul (a := 7) (b := 7) (by decide) (by decide) rfl hp) else
  if h50 : p = 50 then subst h50; exact False.elim (not_prime_of_mul (a := 2) (b := 25) (by decide) (by decide) rfl hp) else
  if h51 : p = 51 then subst h51; exact False.elim (not_prime_of_mul (a := 3) (b := 17) (by decide) (by decide) rfl hp) else
  if h52 : p = 52 then subst h52; exact False.elim (not_prime_of_mul (a := 2) (b := 26) (by decide) (by decide) rfl hp) else
  if h53 : p = 53 then subst h53; decide else
  if h54 : p = 54 then subst h54; exact False.elim (not_prime_of_mul (a := 2) (b := 27) (by decide) (by decide) rfl hp) else
  if h55 : p = 55 then subst h55; exact False.elim (not_prime_of_mul (a := 5) (b := 11) (by decide) (by decide) rfl hp) else
  if h56 : p = 56 then subst h56; exact False.elim (not_prime_of_mul (a := 2) (b := 28) (by decide) (by decide) rfl hp) else
  if h57 : p = 57 then subst h57; exact False.elim (not_prime_of_mul (a := 3) (b := 19) (by decide) (by decide) rfl hp) else
  if h58 : p = 58 then subst h58; exact False.elim (not_prime_of_mul (a := 2) (b := 29) (by decide) (by decide) rfl hp) else
  if h59 : p = 59 then subst h59; decide else
  if h60 : p = 60 then subst h60; exact False.elim (not_prime_of_mul (a := 2) (b := 30) (by decide) (by decide) rfl hp) else
  if h61 : p = 61 then subst h61; decide else
  if h62 : p = 62 then subst h62; exact False.elim (not_prime_of_mul (a := 2) (b := 31) (by decide) (by decide) rfl hp) else
  omega

private theorem nw_block_63_92 (p : ℕ) (hlo : 63 ≤ p) (hhi : p ≤ 92) (hp : p.Prime) :
    powMod 2 (p - 1) (p ^ 2) ≠ 1 := by
  if h63 : p = 63 then subst h63; exact False.elim (not_prime_of_mul (a := 3) (b := 21) (by decide) (by decide) rfl hp) else
  if h64 : p = 64 then subst h64; exact False.elim (not_prime_of_mul (a := 2) (b := 32) (by decide) (by decide) rfl hp) else
  if h65 : p = 65 then subst h65; exact False.elim (not_prime_of_mul (a := 5) (b := 13) (by decide) (by decide) rfl hp) else
  if h66 : p = 66 then subst h66; exact False.elim (not_prime_of_mul (a := 2) (b := 33) (by decide) (by decide) rfl hp) else
  if h67 : p = 67 then subst h67; decide else
  if h68 : p = 68 then subst h68; exact False.elim (not_prime_of_mul (a := 2) (b := 34) (by decide) (by decide) rfl hp) else
  if h69 : p = 69 then subst h69; exact False.elim (not_prime_of_mul (a := 3) (b := 23) (by decide) (by decide) rfl hp) else
  if h70 : p = 70 then subst h70; exact False.elim (not_prime_of_mul (a := 2) (b := 35) (by decide) (by decide) rfl hp) else
  if h71 : p = 71 then subst h71; decide else
  if h72 : p = 72 then subst h72; exact False.elim (not_prime_of_mul (a := 2) (b := 36) (by decide) (by decide) rfl hp) else
  if h73 : p = 73 then subst h73; decide else
  if h74 : p = 74 then subst h74; exact False.elim (not_prime_of_mul (a := 2) (b := 37) (by decide) (by decide) rfl hp) else
  if h75 : p = 75 then subst h75; exact False.elim (not_prime_of_mul (a := 3) (b := 25) (by decide) (by decide) rfl hp) else
  if h76 : p = 76 then subst h76; exact False.elim (not_prime_of_mul (a := 2) (b := 38) (by decide) (by decide) rfl hp) else
  if h77 : p = 77 then subst h77; exact False.elim (not_prime_of_mul (a := 7) (b := 11) (by decide) (by decide) rfl hp) else
  if h78 : p = 78 then subst h78; exact False.elim (not_prime_of_mul (a := 2) (b := 39) (by decide) (by decide) rfl hp) else
  if h79 : p = 79 then subst h79; decide else
  if h80 : p = 80 then subst h80; exact False.elim (not_prime_of_mul (a := 2) (b := 40) (by decide) (by decide) rfl hp) else
  if h81 : p = 81 then subst h81; exact False.elim (not_prime_of_mul (a := 3) (b := 27) (by decide) (by decide) rfl hp) else
  if h82 : p = 82 then subst h82; exact False.elim (not_prime_of_mul (a := 2) (b := 41) (by decide) (by decide) rfl hp) else
  if h83 : p = 83 then subst h83; decide else
  if h84 : p = 84 then subst h84; exact False.elim (not_prime_of_mul (a := 2) (b := 42) (by decide) (by decide) rfl hp) else
  if h85 : p = 85 then subst h85; exact False.elim (not_prime_of_mul (a := 5) (b := 17) (by decide) (by decide) rfl hp) else
  if h86 : p = 86 then subst h86; exact False.elim (not_prime_of_mul (a := 2) (b := 43) (by decide) (by decide) rfl hp) else
  if h87 : p = 87 then subst h87; exact False.elim (not_prime_of_mul (a := 3) (b := 29) (by decide) (by decide) rfl hp) else
  if h88 : p = 88 then subst h88; exact False.elim (not_prime_of_mul (a := 2) (b := 44) (by decide) (by decide) rfl hp) else
  if h89 : p = 89 then subst h89; decide else
  if h90 : p = 90 then subst h90; exact False.elim (not_prime_of_mul (a := 2) (b := 45) (by decide) (by decide) rfl hp) else
  if h91 : p = 91 then subst h91; exact False.elim (not_prime_of_mul (a := 7) (b := 13) (by decide) (by decide) rfl hp) else
  if h92 : p = 92 then subst h92; exact False.elim (not_prime_of_mul (a := 2) (b := 46) (by decide) (by decide) rfl hp) else
  omega

private theorem nw_block_93_122 (p : ℕ) (hlo : 93 ≤ p) (hhi : p ≤ 122) (hp : p.Prime) :
    powMod 2 (p - 1) (p ^ 2) ≠ 1 := by
  if h93 : p = 93 then subst h93; exact False.elim (not_prime_of_mul (a := 3) (b := 31) (by decide) (by decide) rfl hp) else
  if h94 : p = 94 then subst h94; exact False.elim (not_prime_of_mul (a := 2) (b := 47) (by decide) (by decide) rfl hp) else
  if h95 : p = 95 then subst h95; exact False.elim (not_prime_of_mul (a := 5) (b := 19) (by decide) (by decide) rfl hp) else
  if h96 : p = 96 then subst h96; exact False.elim (not_prime_of_mul (a := 2) (b := 48) (by decide) (by decide) rfl hp) else
  if h97 : p = 97 then subst h97; decide else
  if h98 : p = 98 then subst h98; exact False.elim (not_prime_of_mul (a := 2) (b := 49) (by decide) (by decide) rfl hp) else
  if h99 : p = 99 then subst h99; exact False.elim (not_prime_of_mul (a := 3) (b := 33) (by decide) (by decide) rfl hp) else
  if h100 : p = 100 then subst h100; exact False.elim (not_prime_of_mul (a := 2) (b := 50) (by decide) (by decide) rfl hp) else
  if h101 : p = 101 then subst h101; decide else
  if h102 : p = 102 then subst h102; exact False.elim (not_prime_of_mul (a := 2) (b := 51) (by decide) (by decide) rfl hp) else
  if h103 : p = 103 then subst h103; decide else
  if h104 : p = 104 then subst h104; exact False.elim (not_prime_of_mul (a := 2) (b := 52) (by decide) (by decide) rfl hp) else
  if h105 : p = 105 then subst h105; exact False.elim (not_prime_of_mul (a := 3) (b := 35) (by decide) (by decide) rfl hp) else
  if h106 : p = 106 then subst h106; exact False.elim (not_prime_of_mul (a := 2) (b := 53) (by decide) (by decide) rfl hp) else
  if h107 : p = 107 then subst h107; decide else
  if h108 : p = 108 then subst h108; exact False.elim (not_prime_of_mul (a := 2) (b := 54) (by decide) (by decide) rfl hp) else
  if h109 : p = 109 then subst h109; decide else
  if h110 : p = 110 then subst h110; exact False.elim (not_prime_of_mul (a := 2) (b := 55) (by decide) (by decide) rfl hp) else
  if h111 : p = 111 then subst h111; exact False.elim (not_prime_of_mul (a := 3) (b := 37) (by decide) (by decide) rfl hp) else
  if h112 : p = 112 then subst h112; exact False.elim (not_prime_of_mul (a := 2) (b := 56) (by decide) (by decide) rfl hp) else
  if h113 : p = 113 then subst h113; decide else
  if h114 : p = 114 then subst h114; exact False.elim (not_prime_of_mul (a := 2) (b := 57) (by decide) (by decide) rfl hp) else
  if h115 : p = 115 then subst h115; exact False.elim (not_prime_of_mul (a := 5) (b := 23) (by decide) (by decide) rfl hp) else
  if h116 : p = 116 then subst h116; exact False.elim (not_prime_of_mul (a := 2) (b := 58) (by decide) (by decide) rfl hp) else
  if h117 : p = 117 then subst h117; exact False.elim (not_prime_of_mul (a := 3) (b := 39) (by decide) (by decide) rfl hp) else
  if h118 : p = 118 then subst h118; exact False.elim (not_prime_of_mul (a := 2) (b := 59) (by decide) (by decide) rfl hp) else
  if h119 : p = 119 then subst h119; exact False.elim (not_prime_of_mul (a := 7) (b := 17) (by decide) (by decide) rfl hp) else
  if h120 : p = 120 then subst h120; exact False.elim (not_prime_of_mul (a := 2) (b := 60) (by decide) (by decide) rfl hp) else
  if h121 : p = 121 then subst h121; exact False.elim (not_prime_of_mul (a := 11) (b := 11) (by decide) (by decide) rfl hp) else
  if h122 : p = 122 then subst h122; exact False.elim (not_prime_of_mul (a := 2) (b := 61) (by decide) (by decide) rfl hp) else
  omega

private theorem nw_block_123_152 (p : ℕ) (hlo : 123 ≤ p) (hhi : p ≤ 152) (hp : p.Prime) :
    powMod 2 (p - 1) (p ^ 2) ≠ 1 := by
  if h123 : p = 123 then subst h123; exact False.elim (not_prime_of_mul (a := 3) (b := 41) (by decide) (by decide) rfl hp) else
  if h124 : p = 124 then subst h124; exact False.elim (not_prime_of_mul (a := 2) (b := 62) (by decide) (by decide) rfl hp) else
  if h125 : p = 125 then subst h125; exact False.elim (not_prime_of_mul (a := 5) (b := 25) (by decide) (by decide) rfl hp) else
  if h126 : p = 126 then subst h126; exact False.elim (not_prime_of_mul (a := 2) (b := 63) (by decide) (by decide) rfl hp) else
  if h127 : p = 127 then subst h127; decide else
  if h128 : p = 128 then subst h128; exact False.elim (not_prime_of_mul (a := 2) (b := 64) (by decide) (by decide) rfl hp) else
  if h129 : p = 129 then subst h129; exact False.elim (not_prime_of_mul (a := 3) (b := 43) (by decide) (by decide) rfl hp) else
  if h130 : p = 130 then subst h130; exact False.elim (not_prime_of_mul (a := 2) (b := 65) (by decide) (by decide) rfl hp) else
  if h131 : p = 131 then subst h131; decide else
  if h132 : p = 132 then subst h132; exact False.elim (not_prime_of_mul (a := 2) (b := 66) (by decide) (by decide) rfl hp) else
  if h133 : p = 133 then subst h133; exact False.elim (not_prime_of_mul (a := 7) (b := 19) (by decide) (by decide) rfl hp) else
  if h134 : p = 134 then subst h134; exact False.elim (not_prime_of_mul (a := 2) (b := 67) (by decide) (by decide) rfl hp) else
  if h135 : p = 135 then subst h135; exact False.elim (not_prime_of_mul (a := 3) (b := 45) (by decide) (by decide) rfl hp) else
  if h136 : p = 136 then subst h136; exact False.elim (not_prime_of_mul (a := 2) (b := 68) (by decide) (by decide) rfl hp) else
  if h137 : p = 137 then subst h137; decide else
  if h138 : p = 138 then subst h138; exact False.elim (not_prime_of_mul (a := 2) (b := 69) (by decide) (by decide) rfl hp) else
  if h139 : p = 139 then subst h139; decide else
  if h140 : p = 140 then subst h140; exact False.elim (not_prime_of_mul (a := 2) (b := 70) (by decide) (by decide) rfl hp) else
  if h141 : p = 141 then subst h141; exact False.elim (not_prime_of_mul (a := 3) (b := 47) (by decide) (by decide) rfl hp) else
  if h142 : p = 142 then subst h142; exact False.elim (not_prime_of_mul (a := 2) (b := 71) (by decide) (by decide) rfl hp) else
  if h143 : p = 143 then subst h143; exact False.elim (not_prime_of_mul (a := 11) (b := 13) (by decide) (by decide) rfl hp) else
  if h144 : p = 144 then subst h144; exact False.elim (not_prime_of_mul (a := 2) (b := 72) (by decide) (by decide) rfl hp) else
  if h145 : p = 145 then subst h145; exact False.elim (not_prime_of_mul (a := 5) (b := 29) (by decide) (by decide) rfl hp) else
  if h146 : p = 146 then subst h146; exact False.elim (not_prime_of_mul (a := 2) (b := 73) (by decide) (by decide) rfl hp) else
  if h147 : p = 147 then subst h147; exact False.elim (not_prime_of_mul (a := 3) (b := 49) (by decide) (by decide) rfl hp) else
  if h148 : p = 148 then subst h148; exact False.elim (not_prime_of_mul (a := 2) (b := 74) (by decide) (by decide) rfl hp) else
  if h149 : p = 149 then subst h149; decide else
  if h150 : p = 150 then subst h150; exact False.elim (not_prime_of_mul (a := 2) (b := 75) (by decide) (by decide) rfl hp) else
  if h151 : p = 151 then subst h151; decide else
  if h152 : p = 152 then subst h152; exact False.elim (not_prime_of_mul (a := 2) (b := 76) (by decide) (by decide) rfl hp) else
  omega

private theorem nw_block_153_182 (p : ℕ) (hlo : 153 ≤ p) (hhi : p ≤ 182) (hp : p.Prime) :
    powMod 2 (p - 1) (p ^ 2) ≠ 1 := by
  if h153 : p = 153 then subst h153; exact False.elim (not_prime_of_mul (a := 3) (b := 51) (by decide) (by decide) rfl hp) else
  if h154 : p = 154 then subst h154; exact False.elim (not_prime_of_mul (a := 2) (b := 77) (by decide) (by decide) rfl hp) else
  if h155 : p = 155 then subst h155; exact False.elim (not_prime_of_mul (a := 5) (b := 31) (by decide) (by decide) rfl hp) else
  if h156 : p = 156 then subst h156; exact False.elim (not_prime_of_mul (a := 2) (b := 78) (by decide) (by decide) rfl hp) else
  if h157 : p = 157 then subst h157; decide else
  if h158 : p = 158 then subst h158; exact False.elim (not_prime_of_mul (a := 2) (b := 79) (by decide) (by decide) rfl hp) else
  if h159 : p = 159 then subst h159; exact False.elim (not_prime_of_mul (a := 3) (b := 53) (by decide) (by decide) rfl hp) else
  if h160 : p = 160 then subst h160; exact False.elim (not_prime_of_mul (a := 2) (b := 80) (by decide) (by decide) rfl hp) else
  if h161 : p = 161 then subst h161; exact False.elim (not_prime_of_mul (a := 7) (b := 23) (by decide) (by decide) rfl hp) else
  if h162 : p = 162 then subst h162; exact False.elim (not_prime_of_mul (a := 2) (b := 81) (by decide) (by decide) rfl hp) else
  if h163 : p = 163 then subst h163; decide else
  if h164 : p = 164 then subst h164; exact False.elim (not_prime_of_mul (a := 2) (b := 82) (by decide) (by decide) rfl hp) else
  if h165 : p = 165 then subst h165; exact False.elim (not_prime_of_mul (a := 3) (b := 55) (by decide) (by decide) rfl hp) else
  if h166 : p = 166 then subst h166; exact False.elim (not_prime_of_mul (a := 2) (b := 83) (by decide) (by decide) rfl hp) else
  if h167 : p = 167 then subst h167; decide else
  if h168 : p = 168 then subst h168; exact False.elim (not_prime_of_mul (a := 2) (b := 84) (by decide) (by decide) rfl hp) else
  if h169 : p = 169 then subst h169; exact False.elim (not_prime_of_mul (a := 13) (b := 13) (by decide) (by decide) rfl hp) else
  if h170 : p = 170 then subst h170; exact False.elim (not_prime_of_mul (a := 2) (b := 85) (by decide) (by decide) rfl hp) else
  if h171 : p = 171 then subst h171; exact False.elim (not_prime_of_mul (a := 3) (b := 57) (by decide) (by decide) rfl hp) else
  if h172 : p = 172 then subst h172; exact False.elim (not_prime_of_mul (a := 2) (b := 86) (by decide) (by decide) rfl hp) else
  if h173 : p = 173 then subst h173; decide else
  if h174 : p = 174 then subst h174; exact False.elim (not_prime_of_mul (a := 2) (b := 87) (by decide) (by decide) rfl hp) else
  if h175 : p = 175 then subst h175; exact False.elim (not_prime_of_mul (a := 5) (b := 35) (by decide) (by decide) rfl hp) else
  if h176 : p = 176 then subst h176; exact False.elim (not_prime_of_mul (a := 2) (b := 88) (by decide) (by decide) rfl hp) else
  if h177 : p = 177 then subst h177; exact False.elim (not_prime_of_mul (a := 3) (b := 59) (by decide) (by decide) rfl hp) else
  if h178 : p = 178 then subst h178; exact False.elim (not_prime_of_mul (a := 2) (b := 89) (by decide) (by decide) rfl hp) else
  if h179 : p = 179 then subst h179; decide else
  if h180 : p = 180 then subst h180; exact False.elim (not_prime_of_mul (a := 2) (b := 90) (by decide) (by decide) rfl hp) else
  if h181 : p = 181 then subst h181; decide else
  if h182 : p = 182 then subst h182; exact False.elim (not_prime_of_mul (a := 2) (b := 91) (by decide) (by decide) rfl hp) else
  omega

private theorem nw_block_183_212 (p : ℕ) (hlo : 183 ≤ p) (hhi : p ≤ 212) (hp : p.Prime) :
    powMod 2 (p - 1) (p ^ 2) ≠ 1 := by
  if h183 : p = 183 then subst h183; exact False.elim (not_prime_of_mul (a := 3) (b := 61) (by decide) (by decide) rfl hp) else
  if h184 : p = 184 then subst h184; exact False.elim (not_prime_of_mul (a := 2) (b := 92) (by decide) (by decide) rfl hp) else
  if h185 : p = 185 then subst h185; exact False.elim (not_prime_of_mul (a := 5) (b := 37) (by decide) (by decide) rfl hp) else
  if h186 : p = 186 then subst h186; exact False.elim (not_prime_of_mul (a := 2) (b := 93) (by decide) (by decide) rfl hp) else
  if h187 : p = 187 then subst h187; exact False.elim (not_prime_of_mul (a := 11) (b := 17) (by decide) (by decide) rfl hp) else
  if h188 : p = 188 then subst h188; exact False.elim (not_prime_of_mul (a := 2) (b := 94) (by decide) (by decide) rfl hp) else
  if h189 : p = 189 then subst h189; exact False.elim (not_prime_of_mul (a := 3) (b := 63) (by decide) (by decide) rfl hp) else
  if h190 : p = 190 then subst h190; exact False.elim (not_prime_of_mul (a := 2) (b := 95) (by decide) (by decide) rfl hp) else
  if h191 : p = 191 then subst h191; decide else
  if h192 : p = 192 then subst h192; exact False.elim (not_prime_of_mul (a := 2) (b := 96) (by decide) (by decide) rfl hp) else
  if h193 : p = 193 then subst h193; decide else
  if h194 : p = 194 then subst h194; exact False.elim (not_prime_of_mul (a := 2) (b := 97) (by decide) (by decide) rfl hp) else
  if h195 : p = 195 then subst h195; exact False.elim (not_prime_of_mul (a := 3) (b := 65) (by decide) (by decide) rfl hp) else
  if h196 : p = 196 then subst h196; exact False.elim (not_prime_of_mul (a := 2) (b := 98) (by decide) (by decide) rfl hp) else
  if h197 : p = 197 then subst h197; decide else
  if h198 : p = 198 then subst h198; exact False.elim (not_prime_of_mul (a := 2) (b := 99) (by decide) (by decide) rfl hp) else
  if h199 : p = 199 then subst h199; decide else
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
  if h211 : p = 211 then subst h211; decide else
  if h212 : p = 212 then subst h212; exact False.elim (not_prime_of_mul (a := 2) (b := 106) (by decide) (by decide) rfl hp) else
  omega

private theorem nw_block_213_242 (p : ℕ) (hlo : 213 ≤ p) (hhi : p ≤ 242) (hp : p.Prime) :
    powMod 2 (p - 1) (p ^ 2) ≠ 1 := by
  if h213 : p = 213 then subst h213; exact False.elim (not_prime_of_mul (a := 3) (b := 71) (by decide) (by decide) rfl hp) else
  if h214 : p = 214 then subst h214; exact False.elim (not_prime_of_mul (a := 2) (b := 107) (by decide) (by decide) rfl hp) else
  if h215 : p = 215 then subst h215; exact False.elim (not_prime_of_mul (a := 5) (b := 43) (by decide) (by decide) rfl hp) else
  if h216 : p = 216 then subst h216; exact False.elim (not_prime_of_mul (a := 2) (b := 108) (by decide) (by decide) rfl hp) else
  if h217 : p = 217 then subst h217; exact False.elim (not_prime_of_mul (a := 7) (b := 31) (by decide) (by decide) rfl hp) else
  if h218 : p = 218 then subst h218; exact False.elim (not_prime_of_mul (a := 2) (b := 109) (by decide) (by decide) rfl hp) else
  if h219 : p = 219 then subst h219; exact False.elim (not_prime_of_mul (a := 3) (b := 73) (by decide) (by decide) rfl hp) else
  if h220 : p = 220 then subst h220; exact False.elim (not_prime_of_mul (a := 2) (b := 110) (by decide) (by decide) rfl hp) else
  if h221 : p = 221 then subst h221; exact False.elim (not_prime_of_mul (a := 13) (b := 17) (by decide) (by decide) rfl hp) else
  if h222 : p = 222 then subst h222; exact False.elim (not_prime_of_mul (a := 2) (b := 111) (by decide) (by decide) rfl hp) else
  if h223 : p = 223 then subst h223; decide else
  if h224 : p = 224 then subst h224; exact False.elim (not_prime_of_mul (a := 2) (b := 112) (by decide) (by decide) rfl hp) else
  if h225 : p = 225 then subst h225; exact False.elim (not_prime_of_mul (a := 3) (b := 75) (by decide) (by decide) rfl hp) else
  if h226 : p = 226 then subst h226; exact False.elim (not_prime_of_mul (a := 2) (b := 113) (by decide) (by decide) rfl hp) else
  if h227 : p = 227 then subst h227; decide else
  if h228 : p = 228 then subst h228; exact False.elim (not_prime_of_mul (a := 2) (b := 114) (by decide) (by decide) rfl hp) else
  if h229 : p = 229 then subst h229; decide else
  if h230 : p = 230 then subst h230; exact False.elim (not_prime_of_mul (a := 2) (b := 115) (by decide) (by decide) rfl hp) else
  if h231 : p = 231 then subst h231; exact False.elim (not_prime_of_mul (a := 3) (b := 77) (by decide) (by decide) rfl hp) else
  if h232 : p = 232 then subst h232; exact False.elim (not_prime_of_mul (a := 2) (b := 116) (by decide) (by decide) rfl hp) else
  if h233 : p = 233 then subst h233; decide else
  if h234 : p = 234 then subst h234; exact False.elim (not_prime_of_mul (a := 2) (b := 117) (by decide) (by decide) rfl hp) else
  if h235 : p = 235 then subst h235; exact False.elim (not_prime_of_mul (a := 5) (b := 47) (by decide) (by decide) rfl hp) else
  if h236 : p = 236 then subst h236; exact False.elim (not_prime_of_mul (a := 2) (b := 118) (by decide) (by decide) rfl hp) else
  if h237 : p = 237 then subst h237; exact False.elim (not_prime_of_mul (a := 3) (b := 79) (by decide) (by decide) rfl hp) else
  if h238 : p = 238 then subst h238; exact False.elim (not_prime_of_mul (a := 2) (b := 119) (by decide) (by decide) rfl hp) else
  if h239 : p = 239 then subst h239; decide else
  if h240 : p = 240 then subst h240; exact False.elim (not_prime_of_mul (a := 2) (b := 120) (by decide) (by decide) rfl hp) else
  if h241 : p = 241 then subst h241; decide else
  if h242 : p = 242 then subst h242; exact False.elim (not_prime_of_mul (a := 2) (b := 121) (by decide) (by decide) rfl hp) else
  omega

private theorem nw_block_243_272 (p : ℕ) (hlo : 243 ≤ p) (hhi : p ≤ 272) (hp : p.Prime) :
    powMod 2 (p - 1) (p ^ 2) ≠ 1 := by
  if h243 : p = 243 then subst h243; exact False.elim (not_prime_of_mul (a := 3) (b := 81) (by decide) (by decide) rfl hp) else
  if h244 : p = 244 then subst h244; exact False.elim (not_prime_of_mul (a := 2) (b := 122) (by decide) (by decide) rfl hp) else
  if h245 : p = 245 then subst h245; exact False.elim (not_prime_of_mul (a := 5) (b := 49) (by decide) (by decide) rfl hp) else
  if h246 : p = 246 then subst h246; exact False.elim (not_prime_of_mul (a := 2) (b := 123) (by decide) (by decide) rfl hp) else
  if h247 : p = 247 then subst h247; exact False.elim (not_prime_of_mul (a := 13) (b := 19) (by decide) (by decide) rfl hp) else
  if h248 : p = 248 then subst h248; exact False.elim (not_prime_of_mul (a := 2) (b := 124) (by decide) (by decide) rfl hp) else
  if h249 : p = 249 then subst h249; exact False.elim (not_prime_of_mul (a := 3) (b := 83) (by decide) (by decide) rfl hp) else
  if h250 : p = 250 then subst h250; exact False.elim (not_prime_of_mul (a := 2) (b := 125) (by decide) (by decide) rfl hp) else
  if h251 : p = 251 then subst h251; decide else
  if h252 : p = 252 then subst h252; exact False.elim (not_prime_of_mul (a := 2) (b := 126) (by decide) (by decide) rfl hp) else
  if h253 : p = 253 then subst h253; exact False.elim (not_prime_of_mul (a := 11) (b := 23) (by decide) (by decide) rfl hp) else
  if h254 : p = 254 then subst h254; exact False.elim (not_prime_of_mul (a := 2) (b := 127) (by decide) (by decide) rfl hp) else
  if h255 : p = 255 then subst h255; exact False.elim (not_prime_of_mul (a := 3) (b := 85) (by decide) (by decide) rfl hp) else
  if h256 : p = 256 then subst h256; exact False.elim (not_prime_of_mul (a := 2) (b := 128) (by decide) (by decide) rfl hp) else
  if h257 : p = 257 then subst h257; decide else
  if h258 : p = 258 then subst h258; exact False.elim (not_prime_of_mul (a := 2) (b := 129) (by decide) (by decide) rfl hp) else
  if h259 : p = 259 then subst h259; exact False.elim (not_prime_of_mul (a := 7) (b := 37) (by decide) (by decide) rfl hp) else
  if h260 : p = 260 then subst h260; exact False.elim (not_prime_of_mul (a := 2) (b := 130) (by decide) (by decide) rfl hp) else
  if h261 : p = 261 then subst h261; exact False.elim (not_prime_of_mul (a := 3) (b := 87) (by decide) (by decide) rfl hp) else
  if h262 : p = 262 then subst h262; exact False.elim (not_prime_of_mul (a := 2) (b := 131) (by decide) (by decide) rfl hp) else
  if h263 : p = 263 then subst h263; decide else
  if h264 : p = 264 then subst h264; exact False.elim (not_prime_of_mul (a := 2) (b := 132) (by decide) (by decide) rfl hp) else
  if h265 : p = 265 then subst h265; exact False.elim (not_prime_of_mul (a := 5) (b := 53) (by decide) (by decide) rfl hp) else
  if h266 : p = 266 then subst h266; exact False.elim (not_prime_of_mul (a := 2) (b := 133) (by decide) (by decide) rfl hp) else
  if h267 : p = 267 then subst h267; exact False.elim (not_prime_of_mul (a := 3) (b := 89) (by decide) (by decide) rfl hp) else
  if h268 : p = 268 then subst h268; exact False.elim (not_prime_of_mul (a := 2) (b := 134) (by decide) (by decide) rfl hp) else
  if h269 : p = 269 then subst h269; decide else
  if h270 : p = 270 then subst h270; exact False.elim (not_prime_of_mul (a := 2) (b := 135) (by decide) (by decide) rfl hp) else
  if h271 : p = 271 then subst h271; decide else
  if h272 : p = 272 then subst h272; exact False.elim (not_prime_of_mul (a := 2) (b := 136) (by decide) (by decide) rfl hp) else
  omega

private theorem nw_block_273_300 (p : ℕ) (hlo : 273 ≤ p) (hhi : p ≤ 300) (hp : p.Prime) :
    powMod 2 (p - 1) (p ^ 2) ≠ 1 := by
  if h273 : p = 273 then subst h273; exact False.elim (not_prime_of_mul (a := 3) (b := 91) (by decide) (by decide) rfl hp) else
  if h274 : p = 274 then subst h274; exact False.elim (not_prime_of_mul (a := 2) (b := 137) (by decide) (by decide) rfl hp) else
  if h275 : p = 275 then subst h275; exact False.elim (not_prime_of_mul (a := 5) (b := 55) (by decide) (by decide) rfl hp) else
  if h276 : p = 276 then subst h276; exact False.elim (not_prime_of_mul (a := 2) (b := 138) (by decide) (by decide) rfl hp) else
  if h277 : p = 277 then subst h277; decide else
  if h278 : p = 278 then subst h278; exact False.elim (not_prime_of_mul (a := 2) (b := 139) (by decide) (by decide) rfl hp) else
  if h279 : p = 279 then subst h279; exact False.elim (not_prime_of_mul (a := 3) (b := 93) (by decide) (by decide) rfl hp) else
  if h280 : p = 280 then subst h280; exact False.elim (not_prime_of_mul (a := 2) (b := 140) (by decide) (by decide) rfl hp) else
  if h281 : p = 281 then subst h281; decide else
  if h282 : p = 282 then subst h282; exact False.elim (not_prime_of_mul (a := 2) (b := 141) (by decide) (by decide) rfl hp) else
  if h283 : p = 283 then subst h283; decide else
  if h284 : p = 284 then subst h284; exact False.elim (not_prime_of_mul (a := 2) (b := 142) (by decide) (by decide) rfl hp) else
  if h285 : p = 285 then subst h285; exact False.elim (not_prime_of_mul (a := 3) (b := 95) (by decide) (by decide) rfl hp) else
  if h286 : p = 286 then subst h286; exact False.elim (not_prime_of_mul (a := 2) (b := 143) (by decide) (by decide) rfl hp) else
  if h287 : p = 287 then subst h287; exact False.elim (not_prime_of_mul (a := 7) (b := 41) (by decide) (by decide) rfl hp) else
  if h288 : p = 288 then subst h288; exact False.elim (not_prime_of_mul (a := 2) (b := 144) (by decide) (by decide) rfl hp) else
  if h289 : p = 289 then subst h289; exact False.elim (not_prime_of_mul (a := 17) (b := 17) (by decide) (by decide) rfl hp) else
  if h290 : p = 290 then subst h290; exact False.elim (not_prime_of_mul (a := 2) (b := 145) (by decide) (by decide) rfl hp) else
  if h291 : p = 291 then subst h291; exact False.elim (not_prime_of_mul (a := 3) (b := 97) (by decide) (by decide) rfl hp) else
  if h292 : p = 292 then subst h292; exact False.elim (not_prime_of_mul (a := 2) (b := 146) (by decide) (by decide) rfl hp) else
  if h293 : p = 293 then subst h293; decide else
  if h294 : p = 294 then subst h294; exact False.elim (not_prime_of_mul (a := 2) (b := 147) (by decide) (by decide) rfl hp) else
  if h295 : p = 295 then subst h295; exact False.elim (not_prime_of_mul (a := 5) (b := 59) (by decide) (by decide) rfl hp) else
  if h296 : p = 296 then subst h296; exact False.elim (not_prime_of_mul (a := 2) (b := 148) (by decide) (by decide) rfl hp) else
  if h297 : p = 297 then subst h297; exact False.elim (not_prime_of_mul (a := 3) (b := 99) (by decide) (by decide) rfl hp) else
  if h298 : p = 298 then subst h298; exact False.elim (not_prime_of_mul (a := 2) (b := 149) (by decide) (by decide) rfl hp) else
  if h299 : p = 299 then subst h299; exact False.elim (not_prime_of_mul (a := 13) (b := 23) (by decide) (by decide) rfl hp) else
  if h300 : p = 300 then subst h300; exact False.elim (not_prime_of_mul (a := 2) (b := 150) (by decide) (by decide) rfl hp) else
  omega

private theorem not_wieferich_le_300 (p : ℕ) (hle : p ≤ 300) (hp : p.Prime) (h3 : 3 ≤ p) :
    2 ^ (p - 1) % p ^ 2 ≠ 1 := by
  rw [← powMod_eq 2 (p - 1) (p ^ 2) (by omega)]
  by_cases h0 : p ≤ 32
  · exact nw_block_3_32 p (by omega) h0 hp
  by_cases h1 : p ≤ 62
  · exact nw_block_33_62 p (by omega) h1 hp
  by_cases h2 : p ≤ 92
  · exact nw_block_63_92 p (by omega) h2 hp
  by_cases h3 : p ≤ 122
  · exact nw_block_93_122 p (by omega) h3 hp
  by_cases h4 : p ≤ 152
  · exact nw_block_123_152 p (by omega) h4 hp
  by_cases h5 : p ≤ 182
  · exact nw_block_153_182 p (by omega) h5 hp
  by_cases h6 : p ≤ 212
  · exact nw_block_183_212 p (by omega) h6 hp
  by_cases h7 : p ≤ 242
  · exact nw_block_213_242 p (by omega) h7 hp
  by_cases h8 : p ≤ 272
  · exact nw_block_243_272 p (by omega) h8 hp
  exact nw_block_273_300 p (by omega) hle hp

private theorem gcd_mod_self (a m : ℕ) : Nat.gcd (a % m) m = Nat.gcd a m :=
  (Nat.gcd_rec m a).symm.trans (Nat.gcd_comm m a)

private theorem mem_coset_self {m x : ℕ} (hm : 0 < m) (hx : x < m) : x ∈ coset m x := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, ?_⟩
  simp [Nat.mod_eq_of_lt hx]

private theorem gcd_mul_pow_two_of_odd {m : ℕ} (hm : Odd m) (x j : ℕ) :
    Nat.gcd (x * 2 ^ j) m = Nat.gcd x m := by
  have hcop : Nat.Coprime (2 ^ j) m := (Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hm)).pow_left j
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hd1 : Nat.gcd (x * 2 ^ j) m ∣ x * 2 ^ j := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (x * 2 ^ j) m ∣ m := Nat.gcd_dvd_right _ _
    exact (hcop.symm.coprime_dvd_left hd2).dvd_of_dvd_mul_right hd1
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

private theorem coset_gcd {m x y : ℕ} (hm : Odd m) (hy : y ∈ coset m x) :
    Nat.gcd y m = Nat.gcd x m := by
  rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  rw [gcd_mod_self, gcd_mul_pow_two_of_odd hm]

private theorem coset_ne_of_gcd_ne {m x y : ℕ} (hm : Odd m) (hx : x < m)
    (hgcd : Nat.gcd x m ≠ Nat.gcd y m) : coset m x ≠ coset m y := by
  intro heq
  have hmem : x ∈ coset m y := heq ▸ mem_coset_self hm.pos hx
  exact hgcd (coset_gcd hm hmem)

private theorem p_dvd_choose_two {p : ℕ} (hp : p.Prime) (hodd : Odd p) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right]
  have h2 : 2 ∣ p - 1 := by
    rcases hodd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  rcases h2 with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hk, ← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]

private theorem two_pow_not_one_mod_p3 {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) :
    ((2 : ZMod (p ^ 3)) ^ (p * (p - 1))) ≠ 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    apply ZMod.pow_card_sub_one_eq_one
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    rcases hodd with ⟨k, rfl⟩
    omega
  have hdvd1 : p ∣ 2 ^ (p - 1) - 1 := by
    have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hcast : ((2 ^ (p - 1) - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hflt, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).mp hcast
  rcases hdvd1 with ⟨k, hk⟩
  have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have ha : 2 ^ (p - 1) = 1 + k * p := by rw [mul_comm k p]; omega
  have hndvd : ¬ p ∣ k := by
    intro ⟨m, hm⟩
    apply hnw
    have heq : 2 ^ (p - 1) = 1 + m * p ^ 2 := by
      rw [ha, hm]; ring
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith)]
  intro hpow1
  have hpow : ((1 + k * p : ℕ) : ZMod (p ^ 3)) ^ p = 1 := by
    rw [← ha, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm (p - 1) p]
    exact hpow1
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_comm, add_pow] at hpow
  have hsum : ∑ i ∈ Finset.range (p + 1), ((k : ZMod (p ^ 3)) * (p : ZMod (p ^ 3))) ^ i *
      (1 : ZMod (p ^ 3)) ^ (p - i) * (p.choose i : ZMod (p ^ 3)) =
      1 + (k : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ 2 := by
    have hsplit : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Icc 2 p)) := by
      ext i; simp [Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hzero : ∑ i ∈ Finset.Icc 2 p, ((k : ZMod (p ^ 3)) * (p : ZMod (p ^ 3))) ^ i *
        (1 : ZMod (p ^ 3)) ^ (p - i) * (p.choose i : ZMod (p ^ 3)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hp3_dvd : p ^ 3 ∣ p ^ i * p.choose i := by
        by_cases hi2 : i = 2
        · subst hi2
          rcases p_dvd_choose_two hp hodd with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          rw [hm]; ring
        · have hi3 : 3 ≤ i := by omega
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hi3) _
      have h0 : ((p ^ i * p.choose i : ℕ) : ZMod (p ^ 3)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hp3_dvd
      push_cast at h0
      calc
        ((k : ZMod (p ^ 3)) * (p : ZMod (p ^ 3))) ^ i * (1 : ZMod (p ^ 3)) ^ (p - i) *
            (p.choose i : ZMod (p ^ 3))
          = (k : ZMod (p ^ 3)) ^ i * ((p : ZMod (p ^ 3)) ^ i * (p.choose i : ZMod (p ^ 3))) := by
            rw [mul_pow, one_pow, mul_one]; ring
        _ = 0 := by rw [h0, mul_zero]
    rw [hzero, add_zero]
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    ring
  rw [hsum] at hpow
  have hkp2 : ((k * p ^ 2 : ℕ) : ZMod (p ^ 3)) = 0 := by
    push_cast
    exact add_left_cancel (a := (1 : ZMod (p ^ 3))) (by rw [hpow, add_zero])
  have hdvd3 : p ^ 3 ∣ k * p ^ 2 := (ZMod.natCast_eq_zero_iff _ _).mp hkp2
  rcases hdvd3 with ⟨m, hm⟩
  have hpm : k = p * m := by
    have : k * p ^ 2 = (p * m) * p ^ 2 := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this
  exact hndvd ⟨m, hpm⟩

private theorem orderOf_two_unit_pow {p e : ℕ} [NeZero (p ^ e)] (hp : p.Prime) (hodd : Odd p)
    (hprim : orderOf (2 : ZMod p) = p - 1)
    (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) (he1 : 1 ≤ e) (he3 : e ≤ 3) :
    orderOf (ZMod.unitOfCoprime 2 ((Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hodd)).pow_right e)) =
      Fintype.card (ZMod (p ^ e))ˣ := by
  have hcop : Nat.Coprime 2 (p ^ e) := (Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hodd)).pow_right e
  set u := ZMod.unitOfCoprime 2 hcop
  have hcard : Fintype.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  have hdvd_card : orderOf u ∣ p ^ (e - 1) * (p - 1) := by
    rw [← hcard]
    exact orderOf_dvd_card
  have hbase_dvd : p - 1 ∣ orderOf u := by
    rw [← hprim, orderOf_dvd_iff_pow_eq_one]
    have hu : (u : ZMod (p ^ e)) ^ orderOf u = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    have h2 : (2 : ZMod (p ^ e)) ^ orderOf u = 1 := by simpa [u] using hu
    have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)) h2
    rw [map_pow, map_ofNat, map_one] at hcast
    exact hcast
  rcases hbase_dvd with ⟨d, hd⟩
  have hd_dvd : d ∣ p ^ (e - 1) := by
    rw [hd, mul_comm (p - 1) d] at hdvd_card
    exact (Nat.mul_dvd_mul_iff_right (by have := hp.two_le; omega : 0 < p - 1)).mp hdvd_card
  rw [hcard, hd]
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have he_cases : e = 1 ∨ e = 2 ∨ e = 3 := by omega
  rcases he_cases with rfl | rfl | rfl
  · simp at hd_dvd
    rw [hd_dvd]; ring
  · simp only [Nat.reduceSub, pow_one] at hd_dvd ⊢
    rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl
    · exfalso
      have hu : (u : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
        have := pow_orderOf_eq_one u
        rw [hd, mul_one] at this
        simpa using congrArg Units.val this
      have h2 : ((2 ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) := by
        simpa [u] using hu
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
      rw [Nat.mod_eq_of_lt (show 1 < p ^ 2 by have := hp.two_le; nlinarith)] at hmod
      exact hnw hmod
    · ring
  · simp only [Nat.reduceSub] at hd_dvd ⊢
    rcases (Nat.dvd_prime_pow hp).mp hd_dvd with ⟨j, hj2, rfl⟩
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exfalso
      have hu : (u : ZMod (p ^ 3)) ^ (p - 1) = 1 := by
        have := pow_orderOf_eq_one u
        rw [hd, pow_zero, mul_one] at this
        simpa using congrArg Units.val this
      have h2 : (2 : ZMod (p ^ 3)) ^ (p * (p - 1)) = 1 := by
        rw [mul_comm, pow_mul]
        have : (2 : ZMod (p ^ 3)) ^ (p - 1) = 1 := by simpa [u] using hu
        rw [this, one_pow]
      exact two_pow_not_one_mod_p3 hp hodd hnw h2
    · exfalso
      have hu : (u : ZMod (p ^ 3)) ^ (p * (p - 1)) = 1 := by
        have := pow_orderOf_eq_one u
        rw [hd, pow_one, mul_comm] at this
        simpa using congrArg Units.val this
      have h2 : (2 : ZMod (p ^ 3)) ^ (p * (p - 1)) = 1 := by simpa [u] using hu
      exact two_pow_not_one_mod_p3 hp hodd hnw h2
    · ring

private theorem exists_pow_two_mod {p e a b : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (he1 : 1 ≤ e) (he3 : e ≤ 3)
    (ha : Nat.Coprime a (p ^ e)) (hb : Nat.Coprime b (p ^ e)) :
    ∃ j < p ^ e, (a * 2 ^ j) % (p ^ e) = b % (p ^ e) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcop2 : Nat.Coprime 2 (p ^ e) := (Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hodd)).pow_right e
  set u := ZMod.unitOfCoprime 2 hcop2
  have hord : orderOf u = Fintype.card (ZMod (p ^ e))ˣ :=
    orderOf_two_unit_pow hp hodd hprim hnw he1 he3
  have hinj : Function.Injective (fun j : Fin (orderOf u) => u ^ j.1) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    ext
    dsimp at hij ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : u ^ (j - i) = 1 := by
        have hsub : u ^ i * u ^ (j - i) = u ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hij]
        exact mul_left_cancel hsub
      have hle := orderOf_le_of_pow_eq_one (by omega) h1
      omega
    · have h1 : u ^ (i - j) = 1 := by
        have hsub : u ^ j * u ^ (i - j) = u ^ j * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hij]
        exact mul_left_cancel hsub
      have hle := orderOf_le_of_pow_eq_one (by omega) h1
      omega
  have hsurj : Function.Surjective (fun j : Fin (orderOf u) => u ^ j.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hord]⟩ |>.2
  set ua := ZMod.unitOfCoprime a ha
  set ub := ZMod.unitOfCoprime b hb
  rcases hsurj (ua⁻¹ * ub) with ⟨⟨j, hj⟩, hjeq⟩
  dsimp at hjeq
  have hlt : j < p ^ e := by
    have hcard_le : Fintype.card (ZMod (p ^ e))ˣ < p ^ e := by
      rw [ZMod.card_units_eq_totient]
      exact Nat.totient_lt (p ^ e) (by have := hp.two_le; exact one_lt_pow₀ (by omega) (by omega))
    omega
  refine ⟨j, hlt, ?_⟩
  have hmul : ua * u ^ j = ub := by
    rw [hjeq, mul_inv_cancel_left]
  have hval := congrArg Units.val hmul
  have hcast : ((a * 2 ^ j : ℕ) : ZMod (p ^ e)) = ((b : ℕ) : ZMod (p ^ e)) := by
    simpa [ua, ub, u] using hval
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast

private theorem coset_eq_of_unit_mul {p r u : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hr : r ≤ 2) (hu : Nat.Coprime u (p ^ (3 - r))) :
    coset (p ^ 3) (p ^ r * u) = coset (p ^ 3) (p ^ r) := by
  have he1 : 1 ≤ 3 - r := by omega
  have he3 : 3 - r ≤ 3 := by omega
  have hp3 : p ^ 3 = p ^ r * p ^ (3 - r) := by rw [← pow_add]; congr 1; omega
  have hpow_le : p ^ (3 - r) ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by omega)
  ext y
  simp only [coset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hcop_uj : Nat.Coprime (u * 2 ^ j) (p ^ (3 - r)) :=
      hu.mul_left ((Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hodd)).pow_left j |>.pow_right (3 - r))
    rcases exists_pow_two_mod hp hodd hprim hnw he1 he3 (Nat.coprime_one_left _) hcop_uj with ⟨k, hk, hkeq⟩
    refine ⟨k, lt_of_lt_of_le hk hpow_le, ?_⟩
    rw [one_mul] at hkeq
    rw [hp3, mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hkeq]
  · rintro ⟨j, hj, rfl⟩
    have hcop_2j : Nat.Coprime (2 ^ j) (p ^ (3 - r)) :=
      (Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hodd)).pow_left j |>.pow_right (3 - r)
    rcases exists_pow_two_mod hp hodd hprim hnw he1 he3 hu hcop_2j with ⟨k, hk, hkeq⟩
    refine ⟨k, lt_of_lt_of_le hk hpow_le, ?_⟩
    rw [hp3, mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hkeq]

private theorem inSeq_of_non_wieferich {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) :
    InSeq (p ^ 3) := by
  have hodd3 : Odd (p ^ 3) := hodd.pow
  refine ⟨hodd3, ?_⟩
  unfold A006694
  have hsub : 2 * ((p ^ 3 - 1) / 2) + 1 = p ^ 3 := by
    rcases hodd3 with ⟨m, hm⟩
    omega
  rw [hsub]
  suffices hnum : numCosets (p ^ 3) = 4 by omega
  unfold numCosets
  have himg : (Finset.range (p ^ 3)).image (coset (p ^ 3)) =
      {coset (p ^ 3) 0, coset (p ^ 3) 1, coset (p ^ 3) p, coset (p ^ 3) (p ^ 2)} := by
    ext c
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hx0 : x = 0
      · left; subst hx0; rfl
      · by_cases hp1 : ¬ p ∣ x
        · right; left
          have hcop : Nat.Coprime x (p ^ 3) :=
            (hp.coprime_iff_not_dvd.mpr hp1).symm.pow_right 3
          simpa using coset_eq_of_unit_mul hp hodd hprim hnw (r := 0) (by omega) hcop
        · push_neg at hp1
          rcases hp1 with ⟨u, rfl⟩
          by_cases hp2 : ¬ p ∣ u
          · right; right; left
            have hcop : Nat.Coprime u (p ^ 2) :=
              (hp.coprime_iff_not_dvd.mpr hp2).symm.pow_right 2
            simpa using coset_eq_of_unit_mul hp hodd hprim hnw (r := 1) (by omega) hcop
          · push_neg at hp2
            rcases hp2 with ⟨v, rfl⟩
            right; right; right
            have hndvd : ¬ p ∣ v := by
              rintro ⟨w, rfl⟩
              have hw0 : w = 0 := by
                by_contra hw
                have : p ^ 3 ≤ p * (p * (p * w)) := by
                  have : 1 ≤ w := by omega
                  calc p ^ 3 = p * (p * (p * 1)) := by ring
                    _ ≤ p * (p * (p * w)) := by gcongr
                omega
              subst hw0; simp at hx0
            have hcop : Nat.Coprime v (p ^ 1) :=
              (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 1
            have heq : p * (p * v) = p ^ 2 * v := by ring
            rw [heq]
            simpa using coset_eq_of_unit_mul hp hodd hprim hnw (r := 2) (by omega) hcop
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, pow_pos hp.pos 3, rfl⟩
      · exact ⟨1, one_lt_pow₀ hp.one_lt (by omega), rfl⟩
      · exact ⟨p, by have := hp.two_le; calc p = p * 1 := by ring
          _ < p * p ^ 2 := by nlinarith
          _ = p ^ 3 := by ring, rfl⟩
      · exact ⟨p ^ 2, by have := hp.two_le; calc p ^ 2 = p ^ 2 * 1 := by ring
          _ < p ^ 2 * p := by nlinarith
          _ = p ^ 3 := by ring, rfl⟩
  rw [himg]
  have hp1 : 1 < p := hp.one_lt
  have hlt0 : 0 < p ^ 3 := pow_pos hp.pos 3
  have hlt1 : 1 < p ^ 3 := one_lt_pow₀ hp1 (by omega)
  have hltp : p < p ^ 3 := by
    have := hp.two_le
    calc p = p * 1 := by ring
      _ < p * p ^ 2 := by nlinarith
      _ = p ^ 3 := by ring
  have hltp2 : p ^ 2 < p ^ 3 := by
    have := hp.two_le
    calc p ^ 2 = p ^ 2 * 1 := by ring
      _ < p ^ 2 * p := by nlinarith
      _ = p ^ 3 := by ring
  have hg0 : Nat.gcd 0 (p ^ 3) = p ^ 3 := Nat.gcd_zero_left _
  have hg1 : Nat.gcd 1 (p ^ 3) = 1 := Nat.gcd_one_left _
  have hgp : Nat.gcd p (p ^ 3) = p := Nat.gcd_eq_left ⟨p ^ 2, by ring⟩
  have hgp2 : Nat.gcd (p ^ 2) (p ^ 3) = p ^ 2 := Nat.gcd_eq_left ⟨p, by ring⟩
  have hne01 : coset (p ^ 3) 0 ≠ coset (p ^ 3) 1 := coset_ne_of_gcd_ne hodd3 hlt0 (by rw [hg0, hg1]; omega)
  have hne0p : coset (p ^ 3) 0 ≠ coset (p ^ 3) p := coset_ne_of_gcd_ne hodd3 hlt0 (by rw [hg0, hgp]; omega)
  have hne0p2 : coset (p ^ 3) 0 ≠ coset (p ^ 3) (p ^ 2) := coset_ne_of_gcd_ne hodd3 hlt0 (by rw [hg0, hgp2]; omega)
  have hne1p : coset (p ^ 3) 1 ≠ coset (p ^ 3) p := coset_ne_of_gcd_ne hodd3 hlt1 (by rw [hg1, hgp]; omega)
  have hne1p2 : coset (p ^ 3) 1 ≠ coset (p ^ 3) (p ^ 2) := coset_ne_of_gcd_ne hodd3 hlt1 (by rw [hg1, hgp2]; have := hp.two_le; nlinarith)
  have hnepp2 : coset (p ^ 3) p ≠ coset (p ^ 3) (p ^ 2) := coset_ne_of_gcd_ne hodd3 hltp (by rw [hgp, hgp2]; have := hp.two_le; nlinarith)
  simp [Finset.card_insert_of_notMem, hne01, hne0p, hne0p2, hne1p, hne1p2, hnepp2]

end OMA.P_oeis_a141229_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a141229_R1_H2_R1.H1 := by
  intro p hle hp hin
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hord := hin.2
    have h0 : (2 : ZMod 2) = 0 := by decide
    rw [h0] at hord
    have hz : orderOf (0 : ZMod 2) = 0 := by
      rw [orderOf_eq_zero_iff]
      intro hfin
      rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨n, hn, hpow⟩
      rw [zero_pow (by omega)] at hpow
      exact zero_ne_one hpow
    omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  exact OMA.P_oeis_a141229_R1_H2_R1_H1.inSeq_of_non_wieferich hp hodd hin.2
    (OMA.P_oeis_a141229_R1_H2_R1_H1.not_wieferich_le_300 p hle hp h3)
