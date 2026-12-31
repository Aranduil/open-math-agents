import OMAReductions.R_oeis_a291123_R1_H4_R1
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a291123.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a291123.R1.H4.R1
-- Credit: @Stewasev

namespace OMA.P_oeis_a291123_R1_H4_R1_H1

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem block_0_24 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 24) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h0 : n = 0 then subst h0; exact ⟨1, 0, 1, prime_3, rfl⟩ else
  if h1 : n = 1 then subst h1; exact ⟨1, 1, 2, prime_3, rfl⟩ else
  if h2 : n = 2 then subst h2; exact ⟨1, 0, 3, prime_3, rfl⟩ else
  if h3 : n = 3 then subst h3; exact ⟨1, 2, 3, prime_3, rfl⟩ else
  if h4 : n = 4 then subst h4; exact ⟨1, 1, 4, prime_3, rfl⟩ else
  if h5 : n = 5 then subst h5; exact ⟨3, 1, 2, prime_7, rfl⟩ else
  if h6 : n = 6 then subst h6; exact ⟨1, 0, 5, prime_3, rfl⟩ else
  if h7 : n = 7 then subst h7; exact ⟨1, 2, 5, prime_3, rfl⟩ else
  if h8 : n = 8 then subst h8; exact ⟨3, 1, 4, prime_7, rfl⟩ else
  if h9 : n = 9 then subst h9; exact ⟨1, 1, 6, prime_3, rfl⟩ else
  if h10 : n = 10 then subst h10; exact ⟨1, 4, 5, prime_3, rfl⟩ else
  if h11 : n = 11 then subst h11; exact ⟨1, 3, 6, prime_3, rfl⟩ else
  if h12 : n = 12 then subst h12; exact ⟨1, 0, 7, prime_3, rfl⟩ else
  if h13 : n = 13 then subst h13; exact ⟨1, 2, 7, prime_3, rfl⟩ else
  if h14 : n = 14 then subst h14; exact ⟨3, 4, 5, prime_7, rfl⟩ else
  if h15 : n = 15 then subst h15; exact ⟨1, 5, 6, prime_3, rfl⟩ else
  if h16 : n = 16 then subst h16; exact ⟨1, 1, 8, prime_3, rfl⟩ else
  if h17 : n = 17 then subst h17; exact ⟨3, 2, 7, prime_7, rfl⟩ else
  if h18 : n = 18 then subst h18; exact ⟨1, 3, 8, prime_3, rfl⟩ else
  if h19 : n = 19 then subst h19; exact ⟨3, 5, 6, prime_7, rfl⟩ else
  if h20 : n = 20 then subst h20; exact ⟨1, 0, 9, prime_3, rfl⟩ else
  if h21 : n = 21 then subst h21; exact ⟨1, 2, 9, prime_3, rfl⟩ else
  if h22 : n = 22 then subst h22; exact ⟨1, 5, 8, prime_3, rfl⟩ else
  if h23 : n = 23 then subst h23; exact ⟨5, 3, 6, prime_11, rfl⟩ else
  if h24 : n = 24 then subst h24; exact ⟨1, 4, 9, prime_3, rfl⟩ else
  omega

private theorem block_25_49 (n : ℕ) (hlo : 25 ≤ n) (hhi : n ≤ 49) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h25 : n = 25 then subst h25; exact ⟨1, 1, 10, prime_3, rfl⟩ else
  if h26 : n = 26 then subst h26; exact ⟨3, 5, 8, prime_7, rfl⟩ else
  if h27 : n = 27 then subst h27; exact ⟨1, 3, 10, prime_3, rfl⟩ else
  if h28 : n = 28 then subst h28; exact ⟨1, 7, 8, prime_3, rfl⟩ else
  if h29 : n = 29 then subst h29; exact ⟨1, 6, 9, prime_3, rfl⟩ else
  if h30 : n = 30 then subst h30; exact ⟨1, 0, 11, prime_3, rfl⟩ else
  if h31 : n = 31 then subst h31; exact ⟨1, 2, 11, prime_3, rfl⟩ else
  if h32 : n = 32 then subst h32; exact ⟨3, 7, 8, prime_7, rfl⟩ else
  if h33 : n = 33 then subst h33; exact ⟨3, 6, 9, prime_7, rfl⟩ else
  if h34 : n = 34 then subst h34; exact ⟨1, 4, 11, prime_3, rfl⟩ else
  if h35 : n = 35 then subst h35; exact ⟨3, 2, 11, prime_7, rfl⟩ else
  if h36 : n = 36 then subst h36; exact ⟨1, 1, 12, prime_3, rfl⟩ else
  if h37 : n = 37 then subst h37; exact ⟨1, 7, 10, prime_3, rfl⟩ else
  if h38 : n = 38 then subst h38; exact ⟨1, 3, 12, prime_3, rfl⟩ else
  if h39 : n = 39 then subst h39; exact ⟨1, 6, 11, prime_3, rfl⟩ else
  if h40 : n = 40 then subst h40; exact ⟨3, 1, 12, prime_7, rfl⟩ else
  if h41 : n = 41 then subst h41; exact ⟨3, 7, 10, prime_7, rfl⟩ else
  if h42 : n = 42 then subst h42; exact ⟨1, 0, 13, prime_3, rfl⟩ else
  if h43 : n = 43 then subst h43; exact ⟨1, 2, 13, prime_3, rfl⟩ else
  if h44 : n = 44 then subst h44; exact ⟨9, 1, 4, prime_19, rfl⟩ else
  if h45 : n = 45 then subst h45; exact ⟨1, 9, 10, prime_3, rfl⟩ else
  if h46 : n = 46 then subst h46; exact ⟨1, 4, 13, prime_3, rfl⟩ else
  if h47 : n = 47 then subst h47; exact ⟨3, 2, 13, prime_7, rfl⟩ else
  if h48 : n = 48 then subst h48; exact ⟨1, 7, 12, prime_3, rfl⟩ else
  if h49 : n = 49 then subst h49; exact ⟨1, 1, 14, prime_3, rfl⟩ else
  omega

private theorem block_50_74 (n : ℕ) (hlo : 50 ≤ n) (hhi : n ≤ 74) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h50 : n = 50 then subst h50; exact ⟨3, 4, 13, prime_7, rfl⟩ else
  if h51 : n = 51 then subst h51; exact ⟨1, 3, 14, prime_3, rfl⟩ else
  if h52 : n = 52 then subst h52; exact ⟨3, 7, 12, prime_7, rfl⟩ else
  if h53 : n = 53 then subst h53; exact ⟨3, 1, 14, prime_7, rfl⟩ else
  if h54 : n = 54 then subst h54; exact ⟨5, 0, 13, prime_11, rfl⟩ else
  if h55 : n = 55 then subst h55; exact ⟨1, 5, 14, prime_3, rfl⟩ else
  if h56 : n = 56 then subst h56; exact ⟨1, 0, 15, prime_3, rfl⟩ else
  if h57 : n = 57 then subst h57; exact ⟨1, 2, 15, prime_3, rfl⟩ else
  if h58 : n = 58 then subst h58; exact ⟨1, 8, 13, prime_3, rfl⟩ else
  if h59 : n = 59 then subst h59; exact ⟨3, 5, 14, prime_7, rfl⟩ else
  if h60 : n = 60 then subst h60; exact ⟨1, 4, 15, prime_3, rfl⟩ else
  if h61 : n = 61 then subst h61; exact ⟨1, 7, 14, prime_3, rfl⟩ else
  if h62 : n = 62 then subst h62; exact ⟨3, 8, 13, prime_7, rfl⟩ else
  if h63 : n = 63 then subst h63; exact ⟨5, 3, 14, prime_11, rfl⟩ else
  if h64 : n = 64 then subst h64; exact ⟨1, 1, 16, prime_3, rfl⟩ else
  if h65 : n = 65 then subst h65; exact ⟨1, 6, 15, prime_3, rfl⟩ else
  if h66 : n = 66 then subst h66; exact ⟨1, 3, 16, prime_3, rfl⟩ else
  if h67 : n = 67 then subst h67; exact ⟨1, 10, 13, prime_3, rfl⟩ else
  if h68 : n = 68 then subst h68; exact ⟨3, 1, 16, prime_7, rfl⟩ else
  if h69 : n = 69 then subst h69; exact ⟨1, 9, 14, prime_3, rfl⟩ else
  if h70 : n = 70 then subst h70; exact ⟨1, 5, 16, prime_3, rfl⟩ else
  if h71 : n = 71 then subst h71; exact ⟨3, 10, 13, prime_7, rfl⟩ else
  if h72 : n = 72 then subst h72; exact ⟨1, 0, 17, prime_3, rfl⟩ else
  if h73 : n = 73 then subst h73; exact ⟨1, 2, 17, prime_3, rfl⟩ else
  if h74 : n = 74 then subst h74; exact ⟨3, 5, 16, prime_7, rfl⟩ else
  omega

private theorem block_75_99 (n : ℕ) (hlo : 75 ≤ n) (hhi : n ≤ 99) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h75 : n = 75 then subst h75; exact ⟨11, 5, 6, prime_23, rfl⟩ else
  if h76 : n = 76 then subst h76; exact ⟨1, 4, 17, prime_3, rfl⟩ else
  if h77 : n = 77 then subst h77; exact ⟨3, 2, 17, prime_7, rfl⟩ else
  if h78 : n = 78 then subst h78; exact ⟨1, 12, 13, prime_3, rfl⟩ else
  if h79 : n = 79 then subst h79; exact ⟨1, 11, 14, prime_3, rfl⟩ else
  if h80 : n = 80 then subst h80; exact ⟨3, 4, 17, prime_7, rfl⟩ else
  if h81 : n = 81 then subst h81; exact ⟨1, 1, 18, prime_3, rfl⟩ else
  if h82 : n = 82 then subst h82; exact ⟨3, 12, 13, prime_7, rfl⟩ else
  if h83 : n = 83 then subst h83; exact ⟨1, 3, 18, prime_3, rfl⟩ else
  if h84 : n = 84 then subst h84; exact ⟨1, 9, 16, prime_3, rfl⟩ else
  if h85 : n = 85 then subst h85; exact ⟨3, 1, 18, prime_7, rfl⟩ else
  if h86 : n = 86 then subst h86; exact ⟨9, 4, 13, prime_19, rfl⟩ else
  if h87 : n = 87 then subst h87; exact ⟨1, 5, 18, prime_3, rfl⟩ else
  if h88 : n = 88 then subst h88; exact ⟨1, 8, 17, prime_3, rfl⟩ else
  if h89 : n = 89 then subst h89; exact ⟨9, 1, 14, prime_19, rfl⟩ else
  if h90 : n = 90 then subst h90; exact ⟨1, 0, 19, prime_3, rfl⟩ else
  if h91 : n = 91 then subst h91; exact ⟨1, 2, 19, prime_3, rfl⟩ else
  if h92 : n = 92 then subst h92; exact ⟨1, 12, 15, prime_3, rfl⟩ else
  if h93 : n = 93 then subst h93; exact ⟨1, 7, 18, prime_3, rfl⟩ else
  if h94 : n = 94 then subst h94; exact ⟨1, 4, 19, prime_3, rfl⟩ else
  if h95 : n = 95 then subst h95; exact ⟨3, 2, 19, prime_7, rfl⟩ else
  if h96 : n = 96 then subst h96; exact ⟨3, 12, 15, prime_7, rfl⟩ else
  if h97 : n = 97 then subst h97; exact ⟨1, 10, 17, prime_3, rfl⟩ else
  if h98 : n = 98 then subst h98; exact ⟨3, 4, 19, prime_7, rfl⟩ else
  if h99 : n = 99 then subst h99; exact ⟨1, 6, 19, prime_3, rfl⟩ else
  omega

private theorem block_100_124 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 124) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h100 : n = 100 then subst h100; exact ⟨1, 1, 20, prime_3, rfl⟩ else
  if h101 : n = 101 then subst h101; exact ⟨1, 9, 18, prime_3, rfl⟩ else
  if h102 : n = 102 then subst h102; exact ⟨1, 3, 20, prime_3, rfl⟩ else
  if h103 : n = 103 then subst h103; exact ⟨3, 6, 19, prime_7, rfl⟩ else
  if h104 : n = 104 then subst h104; exact ⟨3, 1, 20, prime_7, rfl⟩ else
  if h105 : n = 105 then subst h105; exact ⟨1, 14, 15, prime_3, rfl⟩ else
  if h106 : n = 106 then subst h106; exact ⟨1, 5, 20, prime_3, rfl⟩ else
  if h107 : n = 107 then subst h107; exact ⟨9, 10, 13, prime_19, rfl⟩ else
  if h108 : n = 108 then subst h108; exact ⟨1, 12, 17, prime_3, rfl⟩ else
  if h109 : n = 109 then subst h109; exact ⟨3, 14, 15, prime_7, rfl⟩ else
  if h110 : n = 110 then subst h110; exact ⟨1, 0, 21, prime_3, rfl⟩ else
  if h111 : n = 111 then subst h111; exact ⟨1, 2, 21, prime_3, rfl⟩ else
  if h112 : n = 112 then subst h112; exact ⟨1, 7, 20, prime_3, rfl⟩ else
  if h113 : n = 113 then subst h113; exact ⟨5, 9, 18, prime_11, rfl⟩ else
  if h114 : n = 114 then subst h114; exact ⟨1, 4, 21, prime_3, rfl⟩ else
  if h115 : n = 115 then subst h115; exact ⟨1, 10, 19, prime_3, rfl⟩ else
  if h116 : n = 116 then subst h116; exact ⟨3, 7, 20, prime_7, rfl⟩ else
  if h117 : n = 117 then subst h117; exact ⟨5, 14, 15, prime_11, rfl⟩ else
  if h118 : n = 118 then subst h118; exact ⟨3, 4, 21, prime_7, rfl⟩ else
  if h119 : n = 119 then subst h119; exact ⟨1, 6, 21, prime_3, rfl⟩ else
  if h120 : n = 120 then subst h120; exact ⟨1, 9, 20, prime_3, rfl⟩ else
  if h121 : n = 121 then subst h121; exact ⟨1, 1, 22, prime_3, rfl⟩ else
  if h122 : n = 122 then subst h122; exact ⟨5, 0, 21, prime_11, rfl⟩ else
  if h123 : n = 123 then subst h123; exact ⟨1, 3, 22, prime_3, rfl⟩ else
  if h124 : n = 124 then subst h124; exact ⟨3, 9, 20, prime_7, rfl⟩ else
  omega

private theorem block_125_149 (n : ℕ) (hlo : 125 ≤ n) (hhi : n ≤ 149) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h125 : n = 125 then subst h125; exact ⟨3, 1, 22, prime_7, rfl⟩ else
  if h126 : n = 126 then subst h126; exact ⟨1, 8, 21, prime_3, rfl⟩ else
  if h127 : n = 127 then subst h127; exact ⟨1, 5, 22, prime_3, rfl⟩ else
  if h128 : n = 128 then subst h128; exact ⟨9, 8, 17, prime_19, rfl⟩ else
  if h129 : n = 129 then subst h129; exact ⟨11, 9, 14, prime_23, rfl⟩ else
  if h130 : n = 130 then subst h130; exact ⟨1, 11, 20, prime_3, rfl⟩ else
  if h131 : n = 131 then subst h131; exact ⟨3, 5, 22, prime_7, rfl⟩ else
  if h132 : n = 132 then subst h132; exact ⟨1, 0, 23, prime_3, rfl⟩ else
  if h133 : n = 133 then subst h133; exact ⟨1, 2, 23, prime_3, rfl⟩ else
  if h134 : n = 134 then subst h134; exact ⟨3, 11, 20, prime_7, rfl⟩ else
  if h135 : n = 135 then subst h135; exact ⟨1, 10, 21, prime_3, rfl⟩ else
  if h136 : n = 136 then subst h136; exact ⟨1, 4, 23, prime_3, rfl⟩ else
  if h137 : n = 137 then subst h137; exact ⟨1, 15, 18, prime_3, rfl⟩ else
  if h138 : n = 138 then subst h138; exact ⟨5, 8, 21, prime_11, rfl⟩ else
  if h139 : n = 139 then subst h139; exact ⟨1, 14, 19, prime_3, rfl⟩ else
  if h140 : n = 140 then subst h140; exact ⟨3, 4, 23, prime_7, rfl⟩ else
  if h141 : n = 141 then subst h141; exact ⟨1, 6, 23, prime_3, rfl⟩ else
  if h142 : n = 142 then subst h142; exact ⟨1, 13, 20, prime_3, rfl⟩ else
  if h143 : n = 143 then subst h143; exact ⟨3, 14, 19, prime_7, rfl⟩ else
  if h144 : n = 144 then subst h144; exact ⟨1, 1, 24, prime_3, rfl⟩ else
  if h145 : n = 145 then subst h145; exact ⟨3, 6, 23, prime_7, rfl⟩ else
  if h146 : n = 146 then subst h146; exact ⟨1, 3, 24, prime_3, rfl⟩ else
  if h147 : n = 147 then subst h147; exact ⟨5, 10, 21, prime_11, rfl⟩ else
  if h148 : n = 148 then subst h148; exact ⟨1, 8, 23, prime_3, rfl⟩ else
  if h149 : n = 149 then subst h149; exact ⟨5, 15, 18, prime_11, rfl⟩ else
  omega

private theorem block_150_174 (n : ℕ) (hlo : 150 ≤ n) (hhi : n ≤ 174) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h150 : n = 150 then subst h150; exact ⟨1, 5, 24, prime_3, rfl⟩ else
  if h151 : n = 151 then subst h151; exact ⟨1, 11, 22, prime_3, rfl⟩ else
  if h152 : n = 152 then subst h152; exact ⟨3, 8, 23, prime_7, rfl⟩ else
  if h153 : n = 153 then subst h153; exact ⟨1, 17, 18, prime_3, rfl⟩ else
  if h154 : n = 154 then subst h154; exact ⟨1, 16, 19, prime_3, rfl⟩ else
  if h155 : n = 155 then subst h155; exact ⟨3, 11, 22, prime_7, rfl⟩ else
  if h156 : n = 156 then subst h156; exact ⟨1, 0, 25, prime_3, rfl⟩ else
  if h157 : n = 157 then subst h157; exact ⟨1, 2, 25, prime_3, rfl⟩ else
  if h158 : n = 158 then subst h158; exact ⟨3, 16, 19, prime_7, rfl⟩ else
  if h159 : n = 159 then subst h159; exact ⟨1, 14, 21, prime_3, rfl⟩ else
  if h160 : n = 160 then subst h160; exact ⟨1, 4, 25, prime_3, rfl⟩ else
  if h161 : n = 161 then subst h161; exact ⟨3, 2, 25, prime_7, rfl⟩ else
  if h162 : n = 162 then subst h162; exact ⟨5, 5, 24, prime_11, rfl⟩ else
  if h163 : n = 163 then subst h163; exact ⟨1, 13, 22, prime_3, rfl⟩ else
  if h164 : n = 164 then subst h164; exact ⟨1, 9, 24, prime_3, rfl⟩ else
  if h165 : n = 165 then subst h165; exact ⟨1, 6, 25, prime_3, rfl⟩ else
  if h166 : n = 166 then subst h166; exact ⟨5, 16, 19, prime_11, rfl⟩ else
  if h167 : n = 167 then subst h167; exact ⟨3, 13, 22, prime_7, rfl⟩ else
  if h168 : n = 168 then subst h168; exact ⟨1, 12, 23, prime_3, rfl⟩ else
  if h169 : n = 169 then subst h169; exact ⟨1, 1, 26, prime_3, rfl⟩ else
  if h170 : n = 170 then subst h170; exact ⟨9, 11, 20, prime_19, rfl⟩ else
  if h171 : n = 171 then subst h171; exact ⟨1, 3, 26, prime_3, rfl⟩ else
  if h172 : n = 172 then subst h172; exact ⟨1, 8, 25, prime_3, rfl⟩ else
  if h173 : n = 173 then subst h173; exact ⟨3, 1, 26, prime_7, rfl⟩ else
  if h174 : n = 174 then subst h174; exact ⟨1, 11, 24, prime_3, rfl⟩ else
  omega

private theorem block_175_199 (n : ℕ) (hlo : 175 ≤ n) (hhi : n ≤ 199) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h175 : n = 175 then subst h175; exact ⟨1, 5, 26, prime_3, rfl⟩ else
  if h176 : n = 176 then subst h176; exact ⟨3, 8, 25, prime_7, rfl⟩ else
  if h177 : n = 177 then subst h177; exact ⟨1, 15, 22, prime_3, rfl⟩ else
  if h178 : n = 178 then subst h178; exact ⟨3, 11, 24, prime_7, rfl⟩ else
  if h179 : n = 179 then subst h179; exact ⟨3, 5, 26, prime_7, rfl⟩ else
  if h180 : n = 180 then subst h180; exact ⟨5, 12, 23, prime_11, rfl⟩ else
  if h181 : n = 181 then subst h181; exact ⟨1, 7, 26, prime_3, rfl⟩ else
  if h182 : n = 182 then subst h182; exact ⟨1, 0, 27, prime_3, rfl⟩ else
  if h183 : n = 183 then subst h183; exact ⟨1, 2, 27, prime_3, rfl⟩ else
  if h184 : n = 184 then subst h184; exact ⟨5, 8, 25, prime_11, rfl⟩ else
  if h185 : n = 185 then subst h185; exact ⟨3, 7, 26, prime_7, rfl⟩ else
  if h186 : n = 186 then subst h186; exact ⟨1, 4, 27, prime_3, rfl⟩ else
  if h187 : n = 187 then subst h187; exact ⟨3, 2, 27, prime_7, rfl⟩ else
  if h188 : n = 188 then subst h188; exact ⟨9, 8, 23, prime_19, rfl⟩ else
  if h189 : n = 189 then subst h189; exact ⟨1, 9, 26, prime_3, rfl⟩ else
  if h190 : n = 190 then subst h190; exact ⟨1, 19, 20, prime_3, rfl⟩ else
  if h191 : n = 191 then subst h191; exact ⟨1, 6, 27, prime_3, rfl⟩ else
  if h192 : n = 192 then subst h192; exact ⟨1, 12, 25, prime_3, rfl⟩ else
  if h193 : n = 193 then subst h193; exact ⟨1, 17, 22, prime_3, rfl⟩ else
  if h194 : n = 194 then subst h194; exact ⟨3, 19, 20, prime_7, rfl⟩ else
  if h195 : n = 195 then subst h195; exact ⟨3, 6, 27, prime_7, rfl⟩ else
  if h196 : n = 196 then subst h196; exact ⟨1, 1, 28, prime_3, rfl⟩ else
  if h197 : n = 197 then subst h197; exact ⟨3, 17, 22, prime_7, rfl⟩ else
  if h198 : n = 198 then subst h198; exact ⟨1, 3, 28, prime_3, rfl⟩ else
  if h199 : n = 199 then subst h199; exact ⟨1, 11, 26, prime_3, rfl⟩ else
  omega

private theorem block_200_224 (n : ℕ) (hlo : 200 ≤ n) (hhi : n ≤ 224) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h200 : n = 200 then subst h200; exact ⟨1, 15, 24, prime_3, rfl⟩ else
  if h201 : n = 201 then subst h201; exact ⟨5, 9, 26, prime_11, rfl⟩ else
  if h202 : n = 202 then subst h202; exact ⟨1, 5, 28, prime_3, rfl⟩ else
  if h203 : n = 203 then subst h203; exact ⟨3, 11, 26, prime_7, rfl⟩ else
  if h204 : n = 204 then subst h204; exact ⟨3, 15, 24, prime_7, rfl⟩ else
  if h205 : n = 205 then subst h205; exact ⟨1, 14, 25, prime_3, rfl⟩ else
  if h206 : n = 206 then subst h206; exact ⟨3, 5, 28, prime_7, rfl⟩ else
  if h207 : n = 207 then subst h207; exact ⟨1, 10, 27, prime_3, rfl⟩ else
  if h208 : n = 208 then subst h208; exact ⟨1, 7, 28, prime_3, rfl⟩ else
  if h209 : n = 209 then subst h209; exact ⟨3, 14, 25, prime_7, rfl⟩ else
  if h210 : n = 210 then subst h210; exact ⟨1, 0, 29, prime_3, rfl⟩ else
  if h211 : n = 211 then subst h211; exact ⟨1, 2, 29, prime_3, rfl⟩ else
  if h212 : n = 212 then subst h212; exact ⟨3, 7, 28, prime_7, rfl⟩ else
  if h213 : n = 213 then subst h213; exact ⟨1, 18, 23, prime_3, rfl⟩ else
  if h214 : n = 214 then subst h214; exact ⟨1, 4, 29, prime_3, rfl⟩ else
  if h215 : n = 215 then subst h215; exact ⟨3, 2, 29, prime_7, rfl⟩ else
  if h216 : n = 216 then subst h216; exact ⟨1, 9, 28, prime_3, rfl⟩ else
  if h217 : n = 217 then subst h217; exact ⟨3, 18, 23, prime_7, rfl⟩ else
  if h218 : n = 218 then subst h218; exact ⟨1, 12, 27, prime_3, rfl⟩ else
  if h219 : n = 219 then subst h219; exact ⟨1, 6, 29, prime_3, rfl⟩ else
  if h220 : n = 220 then subst h220; exact ⟨1, 16, 25, prime_3, rfl⟩ else
  if h221 : n = 221 then subst h221; exact ⟨9, 7, 26, prime_19, rfl⟩ else
  if h222 : n = 222 then subst h222; exact ⟨3, 12, 27, prime_7, rfl⟩ else
  if h223 : n = 223 then subst h223; exact ⟨3, 6, 29, prime_7, rfl⟩ else
  if h224 : n = 224 then subst h224; exact ⟨3, 16, 25, prime_7, rfl⟩ else
  omega

private theorem block_225_249 (n : ℕ) (hlo : 225 ≤ n) (hhi : n ≤ 249) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h225 : n = 225 then subst h225; exact ⟨1, 1, 30, prime_3, rfl⟩ else
  if h226 : n = 226 then subst h226; exact ⟨1, 8, 29, prime_3, rfl⟩ else
  if h227 : n = 227 then subst h227; exact ⟨1, 3, 30, prime_3, rfl⟩ else
  if h228 : n = 228 then subst h228; exact ⟨5, 9, 28, prime_11, rfl⟩ else
  if h229 : n = 229 then subst h229; exact ⟨3, 1, 30, prime_7, rfl⟩ else
  if h230 : n = 230 then subst h230; exact ⟨3, 8, 29, prime_7, rfl⟩ else
  if h231 : n = 231 then subst h231; exact ⟨1, 5, 30, prime_3, rfl⟩ else
  if h232 : n = 232 then subst h232; exact ⟨1, 20, 23, prime_3, rfl⟩ else
  if h233 : n = 233 then subst h233; exact ⟨9, 17, 22, prime_19, rfl⟩ else
  if h234 : n = 234 then subst h234; exact ⟨1, 19, 24, prime_3, rfl⟩ else
  if h235 : n = 235 then subst h235; exact ⟨1, 10, 29, prime_3, rfl⟩ else
  if h236 : n = 236 then subst h236; exact ⟨3, 20, 23, prime_7, rfl⟩ else
  if h237 : n = 237 then subst h237; exact ⟨1, 7, 30, prime_3, rfl⟩ else
  if h238 : n = 238 then subst h238; exact ⟨1, 13, 28, prime_3, rfl⟩ else
  if h239 : n = 239 then subst h239; exact ⟨3, 10, 29, prime_7, rfl⟩ else
  if h240 : n = 240 then subst h240; exact ⟨1, 0, 31, prime_3, rfl⟩ else
  if h241 : n = 241 then subst h241; exact ⟨1, 2, 31, prime_3, rfl⟩ else
  if h242 : n = 242 then subst h242; exact ⟨3, 13, 28, prime_7, rfl⟩ else
  if h243 : n = 243 then subst h243; exact ⟨5, 5, 30, prime_11, rfl⟩ else
  if h244 : n = 244 then subst h244; exact ⟨1, 4, 31, prime_3, rfl⟩ else
  if h245 : n = 245 then subst h245; exact ⟨1, 9, 30, prime_3, rfl⟩ else
  if h246 : n = 246 then subst h246; exact ⟨1, 12, 29, prime_3, rfl⟩ else
  if h247 : n = 247 then subst h247; exact ⟨5, 10, 29, prime_11, rfl⟩ else
  if h248 : n = 248 then subst h248; exact ⟨3, 4, 31, prime_7, rfl⟩ else
  if h249 : n = 249 then subst h249; exact ⟨1, 6, 31, prime_3, rfl⟩ else
  omega

private theorem block_250_274 (n : ℕ) (hlo : 250 ≤ n) (hhi : n ≤ 274) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h250 : n = 250 then subst h250; exact ⟨3, 12, 29, prime_7, rfl⟩ else
  if h251 : n = 251 then subst h251; exact ⟨9, 2, 29, prime_19, rfl⟩ else
  if h252 : n = 252 then subst h252; exact ⟨1, 15, 28, prime_3, rfl⟩ else
  if h253 : n = 253 then subst h253; exact ⟨1, 22, 23, prime_3, rfl⟩ else
  if h254 : n = 254 then subst h254; exact ⟨1, 21, 24, prime_3, rfl⟩ else
  if h255 : n = 255 then subst h255; exact ⟨1, 11, 30, prime_3, rfl⟩ else
  if h256 : n = 256 then subst h256; exact ⟨1, 1, 32, prime_3, rfl⟩ else
  if h257 : n = 257 then subst h257; exact ⟨3, 22, 23, prime_7, rfl⟩ else
  if h258 : n = 258 then subst h258; exact ⟨1, 3, 32, prime_3, rfl⟩ else
  if h259 : n = 259 then subst h259; exact ⟨1, 14, 29, prime_3, rfl⟩ else
  if h260 : n = 260 then subst h260; exact ⟨3, 1, 32, prime_7, rfl⟩ else
  if h261 : n = 261 then subst h261; exact ⟨5, 6, 31, prime_11, rfl⟩ else
  if h262 : n = 262 then subst h262; exact ⟨1, 5, 32, prime_3, rfl⟩ else
  if h263 : n = 263 then subst h263; exact ⟨1, 18, 27, prime_3, rfl⟩ else
  if h264 : n = 264 then subst h264; exact ⟨5, 15, 28, prime_11, rfl⟩ else
  if h265 : n = 265 then subst h265; exact ⟨1, 10, 31, prime_3, rfl⟩ else
  if h266 : n = 266 then subst h266; exact ⟨3, 5, 32, prime_7, rfl⟩ else
  if h267 : n = 267 then subst h267; exact ⟨1, 13, 30, prime_3, rfl⟩ else
  if h268 : n = 268 then subst h268; exact ⟨1, 7, 32, prime_3, rfl⟩ else
  if h269 : n = 269 then subst h269; exact ⟨3, 10, 31, prime_7, rfl⟩ else
  if h270 : n = 270 then subst h270; exact ⟨5, 3, 32, prime_11, rfl⟩ else
  if h271 : n = 271 then subst h271; exact ⟨3, 13, 30, prime_7, rfl⟩ else
  if h272 : n = 272 then subst h272; exact ⟨1, 0, 33, prime_3, rfl⟩ else
  if h273 : n = 273 then subst h273; exact ⟨1, 2, 33, prime_3, rfl⟩ else
  if h274 : n = 274 then subst h274; exact ⟨1, 16, 29, prime_3, rfl⟩ else
  omega

private theorem block_275_299 (n : ℕ) (hlo : 275 ≤ n) (hhi : n ≤ 299) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h275 : n = 275 then subst h275; exact ⟨5, 18, 27, prime_11, rfl⟩ else
  if h276 : n = 276 then subst h276; exact ⟨1, 4, 33, prime_3, rfl⟩ else
  if h277 : n = 277 then subst h277; exact ⟨1, 22, 25, prime_3, rfl⟩ else
  if h278 : n = 278 then subst h278; exact ⟨3, 16, 29, prime_7, rfl⟩ else
  if h279 : n = 279 then subst h279; exact ⟨1, 21, 26, prime_3, rfl⟩ else
  if h280 : n = 280 then subst h280; exact ⟨3, 4, 33, prime_7, rfl⟩ else
  if h281 : n = 281 then subst h281; exact ⟨1, 6, 33, prime_3, rfl⟩ else
  if h282 : n = 282 then subst h282; exact ⟨1, 20, 27, prime_3, rfl⟩ else
  if h283 : n = 283 then subst h283; exact ⟨3, 21, 26, prime_7, rfl⟩ else
  if h284 : n = 284 then subst h284; exact ⟨5, 0, 33, prime_11, rfl⟩ else
  if h285 : n = 285 then subst h285; exact ⟨3, 6, 33, prime_7, rfl⟩ else
  if h286 : n = 286 then subst h286; exact ⟨1, 11, 32, prime_3, rfl⟩ else
  if h287 : n = 287 then subst h287; exact ⟨11, 3, 30, prime_23, rfl⟩ else
  if h288 : n = 288 then subst h288; exact ⟨1, 8, 33, prime_3, rfl⟩ else
  if h289 : n = 289 then subst h289; exact ⟨1, 1, 34, prime_3, rfl⟩ else
  if h290 : n = 290 then subst h290; exact ⟨3, 11, 32, prime_7, rfl⟩ else
  if h291 : n = 291 then subst h291; exact ⟨1, 3, 34, prime_3, rfl⟩ else
  if h292 : n = 292 then subst h292; exact ⟨3, 8, 33, prime_7, rfl⟩ else
  if h293 : n = 293 then subst h293; exact ⟨3, 1, 34, prime_7, rfl⟩ else
  if h294 : n = 294 then subst h294; exact ⟨5, 20, 27, prime_11, rfl⟩ else
  if h295 : n = 295 then subst h295; exact ⟨1, 5, 34, prime_3, rfl⟩ else
  if h296 : n = 296 then subst h296; exact ⟨9, 1, 32, prime_19, rfl⟩ else
  if h297 : n = 297 then subst h297; exact ⟨1, 10, 33, prime_3, rfl⟩ else
  if h298 : n = 298 then subst h298; exact ⟨1, 13, 32, prime_3, rfl⟩ else
  if h299 : n = 299 then subst h299; exact ⟨3, 5, 34, prime_7, rfl⟩ else
  omega

private theorem block_300_300 (n : ℕ) (hlo : 300 ≤ n) (hhi : n ≤ 300) :
    ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3 := by
  if h300 : n = 300 then subst h300; exact ⟨1, 24, 25, prime_3, rfl⟩ else
  omega

end OMA.P_oeis_a291123_R1_H4_R1_H1

theorem OMA.solution : OMA.R_oeis_a291123_R1_H4_R1.H1 := by
  intro n hn
  by_cases h0 : n ≤ 24
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_0_24 n (by omega) h0
  by_cases h1 : n ≤ 49
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_25_49 n (by omega) h1
  by_cases h2 : n ≤ 74
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_50_74 n (by omega) h2
  by_cases h3 : n ≤ 99
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_75_99 n (by omega) h3
  by_cases h4 : n ≤ 124
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_100_124 n (by omega) h4
  by_cases h5 : n ≤ 149
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_125_149 n (by omega) h5
  by_cases h6 : n ≤ 174
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_150_174 n (by omega) h6
  by_cases h7 : n ≤ 199
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_175_199 n (by omega) h7
  by_cases h8 : n ≤ 224
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_200_224 n (by omega) h8
  by_cases h9 : n ≤ 249
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_225_249 n (by omega) h9
  by_cases h10 : n ≤ 274
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_250_274 n (by omega) h10
  by_cases h11 : n ≤ 299
  · exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_275_299 n (by omega) h11
  exact OMA.P_oeis_a291123_R1_H4_R1_H1.block_300_300 n (by omega) hn
