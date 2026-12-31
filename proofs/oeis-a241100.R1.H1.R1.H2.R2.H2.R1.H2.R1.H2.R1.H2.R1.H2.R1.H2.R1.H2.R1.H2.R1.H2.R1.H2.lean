import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Pampasgras, @survexman
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb3f572b7cd/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- For all 429 lengths 1327 <= n <= 1755 and d in {3, 7, 9}, all 1287 numbers 1dd...d are composite
-- (certified by a small prime factor < 1.5*10^6 or a failing base-2 Fermat test), so H2 holds vacuously.

namespace A241100P

/-- Left-to-right modular exponentiation `2 ^ e % m` (1 squaring per bit, no big multiplication). -/
def pow2Mod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    match e == 0 with
    | true => 1 % m
    | false =>
      let r := pow2Mod m fuel (e / 2)
      let sq := r * r % m
      match e % 2 == 1 with
      | true => (sq + sq) % m
      | false => sq

theorem pow2Mod_eq (m : ℕ) : ∀ fuel e, e < 2 ^ fuel → pow2Mod m fuel e = 2 ^ e % m
  | 0, e, he => by
    have h0 : e = 0 := by simpa using he
    subst h0; simp [pow2Mod]
  | fuel + 1, e, he => by
    by_cases h0 : e = 0
    · subst h0; simp [pow2Mod]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [pow2Mod, hbeq0]
      rw [pow2Mod_eq m fuel (e / 2) (by rw [pow_succ] at he; omega)]
      have he' : 2 ^ e = 2 ^ (e / 2) * 2 ^ (e / 2) * 2 ^ (e % 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hsq : (2 ^ (e / 2) % m) * (2 ^ (e / 2) % m) ≡ 2 ^ (e / 2) * 2 ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have h2 : (2 ^ (e / 2) % m * (2 ^ (e / 2) % m) % m) + (2 ^ (e / 2) % m * (2 ^ (e / 2) % m) % m) ≡
            2 ^ (e / 2) * 2 ^ (e / 2) + 2 ^ (e / 2) * 2 ^ (e / 2) [MOD m] :=
          ((Nat.mod_modEq _ _).trans hsq).add ((Nat.mod_modEq _ _).trans hsq)
        rw [mul_two]; exact h2
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact hsq

theorem geom (k : ℕ) : 9 * (∑ j ∈ Finset.range k, 10 ^ j) + 1 = 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

end A241100P

namespace A241100C

open A241100P

def Nv (n d : ℕ) : ℕ := 10 ^ (n - 1) + d * ((10 ^ (n - 1) - 1) / 9)

/-- Composite check: `w > 0` is a proper factor, `w = 0` means base-2 Fermat failure. -/
def compOK (N w : ℕ) : Bool :=
  match w == 0 with
  | true => Nat.blt 2 N && (N % 2 == 1) && Nat.blt N (2 ^ 6000) && (pow2Mod N 6000 (N - 1) != 1)
  | false => Nat.blt 1 w && Nat.blt w N && (N % w == 0)

theorem comp_sound (N w : ℕ) (h : compOK N w = true) : ¬ N.Prime := by
  intro hp
  by_cases hw : w = 0
  · subst hw
    simp only [compOK, beq_self_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h2, hodd⟩, hbig⟩, hf⟩ := h
    apply hf
    rw [pow2Mod_eq _ _ _ (by omega)]
    have hcop : Nat.Coprime 2 N := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd; rcases (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd with rfl
      omega
    have := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    unfold Nat.ModEq at this
    rw [this, Nat.one_mod_eq_one.2 (by omega)]
  · have hwf : (w == 0) = false := beq_false_of_ne hw
    simp only [compOK, hwf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases hp.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

def rowCheck (base : ℕ) (ws : List (ℕ × ℕ × ℕ)) (n : ℕ) : Bool :=
  match ws[n - base]? with
  | none => false
  | some (w3, w7, w9) => compOK (Nv n 3) w3 && compOK (Nv n 7) w7 && compOK (Nv n 9) w9

theorem chunk_sound (base len : ℕ) (ws : List (ℕ × ℕ × ℕ))
    (h : (List.range' base len).all (rowCheck base ws) = true)
    (n d : ℕ) (h1 : base ≤ n) (h2 : n < base + len) (hd : d = 3 ∨ d = 7 ∨ d = 9) :
    ¬ (Nv n d).Prime := by
  have hmem : n ∈ List.range' base len := by rw [List.mem_range'_1]; omega
  have hr : rowCheck base ws n = true := (List.all_eq_true.1 h) n hmem
  unfold rowCheck at hr
  cases hw : ws[n - base]? with
  | none => simp [hw] at hr
  | some w =>
    rcases w with ⟨w3, w7, w9⟩
    simp only [hw, Bool.and_eq_true] at hr
    rcases hd with rfl | rfl | rfl
    · exact comp_sound _ _ hr.1.1
    · exact comp_sound _ _ hr.1.2
    · exact comp_sound _ _ hr.2

def ws0 : List (ℕ × ℕ × ℕ) := [(23, 182701, 14951), (13, 6162557, 0), (7, 3, 89), (0, 17, 31), (46804367, 19, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk0 : PLift ((List.range' 1327 5).all (rowCheck 1327 ws0) = true) := ⟨by decide +kernel⟩

def ws1 : List (ℕ × ℕ × ℕ) := [(21227, 3, 359), (127, 0, 1964980679), (13, 179, 19), (7, 3, 17), (157, 61, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk1 : PLift ((List.range' 1332 5).all (rowCheck 1332 ws1) = true) := ⟨by decide +kernel⟩

def ws2 : List (ℕ × ℕ × ℕ) := [(89, 59, 7), (227, 3, 20015145979), (31, 0, 127), (13, 863, 0), (7, 3, 5233)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk2 : PLift ((List.range' 1337 5).all (rowCheck 1337 ws2) = true) := ⟨by decide +kernel⟩

def ws3 : List (ℕ × ℕ × ℕ) := [(0, 97, 229), (59, 350981, 7), (0, 3, 13121279), (4007, 47, 31), (13, 17, 739)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk3 : PLift ((List.range' 1342 5).all (rowCheck 1342 ws3) = true) := ⟨by decide +kernel⟩

def ws4 : List (ℕ × ℕ × ℕ) := [(7, 3, 87959), (43, 483127, 131), (23, 19, 7), (6857453, 3, 0), (29, 2381, 17)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk4 : PLift ((List.range' 1347 5).all (rowCheck 1347 ws4) = true) := ⟨by decide +kernel⟩

def ws5 : List (ℕ × ℕ × ℕ) := [(13, 626609, 19), (7, 3, 0), (31, 23, 0), (181, 311, 7), (151, 3, 422789)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk5 : PLift ((List.range' 1352 5).all (rowCheck 1352 ws5) = true) := ⟨by decide +kernel⟩

def ws6 : List (ℕ × ℕ × ℕ) := [(17, 18061, 23), (13, 531253, 55381), (7, 3, 631), (0, 83, 31), (1723, 3366967853, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk6 : PLift ((List.range' 1357 5).all (rowCheck 1357 ws6) = true) := ⟨by decide +kernel⟩

def ws7 : List (ℕ × ℕ × ℕ) := [(348991, 3, 29), (307, 4448027, 2857199), (13, 1103, 149), (7, 3, 880423), (3413, 0, 18121)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk7 : PLift ((List.range' 1362 5).all (rowCheck 1362 ws7) = true) := ⟨by decide +kernel⟩

def ws8 : List (ℕ × ℕ × ℕ) := [(47, 19, 7), (111962353837, 3, 59), (31, 171703841, 33377), (13, 349, 19), (7, 3, 2058703)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk8 : PLift ((List.range' 1367 5).all (rowCheck 1367 ws8) = true) := ⟨by decide +kernel⟩

def ws9 : List (ℕ × ℕ × ℕ) := [(641, 3539, 71), (17, 0, 7), (14723, 3, 632394211), (127, 0, 31), (13, 23, 619)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk9 : PLift ((List.range' 1372 5).all (rowCheck 1372 ws9) = true) := ⟨by decide +kernel⟩

def ws10 : List (ℕ × ℕ × ℕ) := [(7, 3, 337), (71, 17, 65335679), (29, 103963, 7), (12325482041, 3, 588225419), (89, 9967, 127)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk10 : PLift ((List.range' 1377 5).all (rowCheck 1377 ws10) = true) := ⟨by decide +kernel⟩

def ws11 : List (ℕ × ℕ × ℕ) := [(13, 613, 3121), (7, 3, 17), (31, 0, 439), (3582239, 19, 7), (0, 3, 15919)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk11 : PLift ((List.range' 1382 5).all (rowCheck 1382 ws11) = true) := ⟨by decide +kernel⟩

def ws12 : List (ℕ × ℕ × ℕ) := [(1069, 1049297, 953), (13, 277663, 19), (7, 3, 199), (43, 0, 29), (67, 47, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk12 : PLift ((List.range' 1387 5).all (rowCheck 1387 ws12) = true) := ⟨by decide +kernel⟩

def ws13 : List (ℕ × ℕ × ℕ) := [(83, 3, 10639), (23, 223, 3282612001), (13, 17, 61), (7, 3, 5479), (84961, 61, 23671)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk13 : PLift ((List.range' 1392 5).all (rowCheck 1392 ws13) = true) := ⟨by decide +kernel⟩

def ws14 : List (ℕ × ℕ × ℕ) := [(9601, 131, 7), (719, 3, 0), (31, 1367893, 17), (13, 2141, 0), (7, 3, 23)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk14 : PLift ((List.range' 1397 5).all (rowCheck 1397 ws14) = true) := ⟨by decide +kernel⟩

def ws15 : List (ℕ × ℕ × ℕ) := [(10559, 19991, 0), (10303, 19, 7), (641, 3, 0), (17, 29, 31), (13, 62627, 19)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk15 : PLift ((List.range' 1402 5).all (rowCheck 1402 ws15) = true) := ⟨by decide +kernel⟩

def ws16 : List (ℕ × ℕ × ℕ) := [(7, 3, 71), (13093, 587947, 32471334701189), (337, 4423, 7), (197, 3, 3061), (43, 199, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk16 : PLift ((List.range' 1407 5).all (rowCheck 1407 ws16) = true) := ⟨by decide +kernel⟩

def ws17 : List (ℕ × ℕ × ℕ) := [(13, 15581, 251), (7, 3, 2239), (31, 439, 2999609), (23, 8963, 7), (0, 3, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk17 : PLift ((List.range' 1412 5).all (rowCheck 1412 ws17) = true) := ⟨by decide +kernel⟩

def ws18 : List (ℕ × ℕ × ℕ) := [(127, 2383, 89), (13, 283, 29), (7, 3, 0), (26317, 23, 31), (17, 19, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk18 : PLift ((List.range' 1417 5).all (rowCheck 1417 ws18) = true) := ⟨by decide +kernel⟩

def ws19 : List (ℕ × ℕ × ℕ) := [(81569, 3, 9829), (251, 3406759, 23), (13, 419789, 19), (7, 3, 233), (0, 17, 59)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk19 : PLift ((List.range' 1422 5).all (rowCheck 1422 ws19) = true) := ⟨by decide +kernel⟩

def ws20 : List (ℕ × ℕ × ℕ) := [(1039, 2815110959, 7), (0, 3, 0), (31, 389, 0), (13, 3113487343, 0), (7, 3, 17)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk20 : PLift ((List.range' 1427 5).all (rowCheck 1427 ws20) = true) := ⟨by decide +kernel⟩

def ws21 : List (ℕ × ℕ × ℕ) := [(43, 3623, 0), (83, 29, 7), (1319, 3, 19865611), (29, 137819837, 31), (13, 0, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk21 : PLift ((List.range' 1432 5).all (rowCheck 1432 ws21) = true) := ⟨by decide +kernel⟩

def ws22 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (117163, 97, 2999), (409, 19, 7), (354961, 3, 379), (347, 563, 6361)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk22 : PLift ((List.range' 1437 5).all (rowCheck 1437 ws22) = true) := ⟨by decide +kernel⟩

def ws23 : List (ℕ × ℕ × ℕ) := [(13, 17, 19), (7, 3, 47), (31, 257, 2179), (491, 109, 7), (911, 3, 29)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk23 : PLift ((List.range' 1442 5).all (rowCheck 1442 ws23) = true) := ⟨by decide +kernel⟩

def ws24 : List (ℕ × ℕ × ℕ) := [(6091, 530659, 17), (13, 15277909, 389), (7, 3, 881), (5867, 3163, 31), (227, 6271, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk24 : PLift ((List.range' 1447 5).all (rowCheck 1447 ws24) = true) := ⟨by decide +kernel⟩

def ws25 : List (ℕ × ℕ × ℕ) := [(1601, 3, 47041), (17, 59, 0), (13, 2203, 61), (7, 3, 1447), (4597, 61, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk25 : PLift ((List.range' 1452 5).all (rowCheck 1452 ws25) = true) := ⟨by decide +kernel⟩

def ws26 : List (ℕ × ℕ × ℕ) := [(67, 19, 7), (0, 3, 491), (23, 787, 27281), (13, 61007, 19), (7, 3, 89)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk26 : PLift ((List.range' 1457 5).all (rowCheck 1457 ws26) = true) := ⟨by decide +kernel⟩

def ws27 : List (ℕ × ℕ × ℕ) := [(103324853, 1464052493, 251), (29, 653, 7), (930277, 3, 193042049), (113, 4813, 31), (13, 1240607, 151)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk27 : PLift ((List.range' 1462 5).all (rowCheck 1462 ws27) = true) := ⟨by decide +kernel⟩

def ws28 : List (ℕ × ℕ × ℕ) := [(7, 3, 23), (641, 637831, 479), (17, 467, 7), (0, 3, 191), (803501, 10369, 433)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk28 : PLift ((List.range' 1467 5).all (rowCheck 1467 ws28) = true) := ⟨by decide +kernel⟩

def ws29 : List (ℕ × ℕ × ℕ) := [(13, 479, 0), (7, 3, 2969), (31, 17, 29), (1531, 19, 7), (151357, 3, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk29 : PLift ((List.range' 1472 5).all (rowCheck 1472 ws29) = true) := ⟨by decide +kernel⟩

def ws30 : List (ℕ × ℕ × ℕ) := [(613903, 530261684239087, 71), (13, 2749, 19), (7, 3, 17), (73363, 0, 31), (23, 358901, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk30 : PLift ((List.range' 1477 5).all (rowCheck 1477 ws30) = true) := ⟨by decide +kernel⟩

def ws31 : List (ℕ × ℕ × ℕ) := [(1877, 3, 73385793422585563055419), (71, 47, 348457), (13, 613, 59), (7, 3, 2379006881), (387199, 23, 81363772241)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk31 : PLift ((List.range' 1482 5).all (rowCheck 1482 ws31) = true) := ⟨by decide +kernel⟩

def ws32 : List (ℕ × ℕ × ℕ) := [(26687, 0, 7), (988733, 3, 181), (31, 29, 23), (13, 17, 761), (7, 3, 457)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk32 : PLift ((List.range' 1487 5).all (rowCheck 1487 ws32) = true) := ⟨by decide +kernel⟩

def ws33 : List (ℕ × ℕ × ℕ) := [(157, 0, 499), (4447, 19, 7), (4933, 3, 115099), (43, 149, 17), (13, 4079, 19)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk33 : PLift ((List.range' 1492 5).all (rowCheck 1492 ws33) = true) := ⟨by decide +kernel⟩

def ws34 : List (ℕ × ℕ × ℕ) := [(7, 3, 1063), (557, 545533, 0), (2287, 3767598971, 7), (641, 3, 269), (17, 10939, 21193)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk34 : PLift ((List.range' 1497 5).all (rowCheck 1497 ws34) = true) := ⟨by decide +kernel⟩

def ws35 : List (ℕ × ℕ × ℕ) := [(13, 10259, 29), (7, 3, 487), (31, 0, 0), (47, 1091, 7), (151, 3, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk35 : PLift ((List.range' 1502 5).all (rowCheck 1502 ws35) = true) := ⟨by decide +kernel⟩

def ws36 : List (ℕ × ℕ × ℕ) := [(785221, 1291, 127), (13, 23, 541), (7, 3, 367), (23227, 199, 31), (1303, 19, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk36 : PLift ((List.range' 1507 5).all (rowCheck 1507 ws36) = true) := ⟨by decide +kernel⟩

def ws37 : List (ℕ × ℕ × ℕ) := [(0, 3, 71), (89, 0, 599), (13, 3019, 19), (7, 3, 1243393), (43, 61, 33599)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk37 : PLift ((List.range' 1512 5).all (rowCheck 1512 ws37) = true) := ⟨by decide +kernel⟩

def ws38 : List (ℕ × ℕ × ℕ) := [(17, 29, 7), (71, 3, 48449), (29, 233, 0), (13, 73859, 17870599), (7, 3, 321248887)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk38 : PLift ((List.range' 1517 5).all (rowCheck 1517 ws38) = true) := ⟨by decide +kernel⟩

def ws39 : List (ℕ × ℕ × ℕ) := [(98467, 17, 363199), (67, 2237, 7), (373, 3, 2470981), (23, 0, 31), (13, 868583, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk39 : PLift ((List.range' 1522 5).all (rowCheck 1522 ws39) = true) := ⟨by decide +kernel⟩

def ws40 : List (ℕ × ℕ × ℕ) := [(7, 3, 17), (1471, 20627, 109), (1049, 19, 7), (599, 3, 29), (563743, 877, 124297)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk40 : PLift ((List.range' 1527 5).all (rowCheck 1527 ws40) = true) := ⟨by decide +kernel⟩

def ws41 : List (ℕ × ℕ × ℕ) := [(13, 67647289434661, 19), (7, 3, 23), (31, 97, 220235363809), (181, 613, 7), (42923, 3, 409)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk41 : PLift ((List.range' 1532 5).all (rowCheck 1532 ws41) = true) := ⟨by decide +kernel⟩

def ws42 : List (ℕ × ℕ × ℕ) := [(43, 0, 223), (13, 17, 3121), (7, 3, 92966033), (7230672031446991, 0, 31), (971, 263533, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk42 : PLift ((List.range' 1537 5).all (rowCheck 1537 ws42) = true) := ⟨by decide +kernel⟩

def ws43 : List (ℕ × ℕ × ℕ) := [(577901747, 3, 59), (109, 419, 17), (13, 171091, 312071), (7, 3, 4799), (163684860046471, 0, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk43 : PLift ((List.range' 1542 5).all (rowCheck 1542 ws43) = true) := ⟨by decide +kernel⟩

def ws44 : List (ℕ × ℕ × ℕ) := [(23, 19, 7), (1831, 3, 218681), (17, 46567, 89), (13, 358016413082129, 19), (7, 3, 1049)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk44 : PLift ((List.range' 1547 5).all (rowCheck 1547 ws44) = true) := ⟨by decide +kernel⟩

def ws45 : List (ℕ × ℕ × ℕ) := [(1239268170199, 23, 401), (71, 109, 7), (504242489, 3, 2441), (343589, 0, 23), (13, 106949, 571)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk45 : PLift ((List.range' 1552 5).all (rowCheck 1552 ws45) = true) := ⟨by decide +kernel⟩

def ws46 : List (ℕ × ℕ × ℕ) := [(7, 3, 877396343), (43, 196439, 29), (2503001, 283, 7), (293, 3, 554431), (16649, 3323, 1553)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk46 : PLift ((List.range' 1557 5).all (rowCheck 1557 ws46) = true) := ⟨by decide +kernel⟩

def ws47 : List (ℕ × ℕ × ℕ) := [(13, 499, 251), (7, 3, 839), (31, 6229, 77801), (17, 19, 7), (877, 3, 19471)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk47 : PLift ((List.range' 1562 5).all (rowCheck 1562 ws47) = true) := ⟨by decide +kernel⟩

def ws48 : List (ℕ × ℕ × ℕ) := [(155861, 11003, 263401), (13, 401, 19), (7, 3, 17786513), (157, 17, 31), (70163, 0, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk48 : PLift ((List.range' 1567 5).all (rowCheck 1567 ws48) = true) := ⟨by decide +kernel⟩

def ws49 : List (ℕ × ℕ × ℕ) := [(1535587, 3, 0), (251, 29, 0), (13, 23, 61), (7, 3, 17), (0, 61, 431)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk49 : PLift ((List.range' 1572 5).all (rowCheck 1572 ws49) = true) := ⟨by decide +kernel⟩

def ws50 : List (ℕ × ℕ × ℕ) := [(113, 1315943, 7), (155212130401, 3, 0), (31, 167, 15559), (13, 0, 4099), (7, 3, 47)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk50 : PLift ((List.range' 1577 5).all (rowCheck 1577 ws50) = true) := ⟨by decide +kernel⟩

def ws51 : List (ℕ × ℕ × ℕ) := [(683, 0, 71), (1823, 19, 7), (69159551893, 3, 4019), (127, 149971, 31), (13, 17, 19)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk51 : PLift ((List.range' 1582 5).all (rowCheck 1582 ws51) = true) := ⟨by decide +kernel⟩

def ws52 : List (ℕ × ℕ × ℕ) := [(7, 3, 199), (71, 197, 217421), (67, 0, 7), (443, 3, 184898089), (23, 971, 17)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk52 : PLift ((List.range' 1587 5).all (rowCheck 1587 ws52) = true) := ⟨by decide +kernel⟩

def ws53 : List (ℕ × ℕ × ℕ) := [(13, 4040123, 739), (7, 3, 89), (31, 1162771, 0), (3061, 706704793, 7), (641, 3, 1310891)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk53 : PLift ((List.range' 1592 5).all (rowCheck 1592 ws53) = true) := ⟨by decide +kernel⟩

def ws54 : List (ℕ × ℕ × ℕ) := [(17, 37657, 719), (13, 0, 0), (7, 3, 23), (43, 0, 31), (89, 19, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk54 : PLift ((List.range' 1597 5).all (rowCheck 1597 ws54) = true) := ⟨by decide +kernel⟩

def ws55 : List (ℕ × ℕ × ℕ) := [(107, 3, 691), (29, 0, 439), (13, 0, 19), (7, 3, 0), (197, 83, 15233089)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk55 : PLift ((List.range' 1602 5).all (rowCheck 1602 ws55) = true) := ⟨by decide +kernel⟩

def ws56 : List (ℕ × ℕ × ℕ) := [(6779, 809, 7), (3911, 3, 131), (31, 199, 0), (13, 17670427, 22571), (7, 3, 4374314477645893374553)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk56 : PLift ((List.range' 1607 5).all (rowCheck 1607 ws56) = true) := ⟨by decide +kernel⟩

def ws57 : List (ℕ × ℕ × ℕ) := [(19233383039243, 0, 251), (17, 26759, 7), (347, 3, 29), (0, 223, 31), (13, 0, 151)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk57 : PLift ((List.range' 1612 5).all (rowCheck 1612 ws57) = true) := ⟨by decide +kernel⟩

def ws58 : List (ℕ × ℕ × ℕ) := [(7, 3, 71), (465799, 17, 567936529211), (2621, 19, 7), (787, 3, 38639073409), (43, 47, 23)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk58 : PLift ((List.range' 1617 5).all (rowCheck 1617 ws58) = true) := ⟨by decide +kernel⟩

def ws59 : List (ℕ × ℕ × ℕ) := [(13, 0, 19), (7, 3, 17), (31, 2521, 419), (1087, 5643683, 7), (997, 3, 1811)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk59 : PLift ((List.range' 1622 5).all (rowCheck 1622 ws59) = true) := ⟨by decide +kernel⟩

def ws60 : List (ℕ × ℕ × ℕ) := [(127, 59, 47), (13, 373, 116201), (7, 3, 113), (0, 97, 31), (29, 32303, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk60 : PLift ((List.range' 1627 5).all (rowCheck 1627 ws60) = true) := ⟨by decide +kernel⟩

def ws61 : List (ℕ × ℕ × ℕ) := [(20879, 3, 0), (59, 439, 127), (13, 17, 61), (7, 3, 3122143), (187003, 61, 109)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk61 : PLift ((List.range' 1632 5).all (rowCheck 1632 ws61) = true) := ⟨by decide +kernel⟩

def ws62 : List (ℕ × ℕ × ℕ) := [(313, 19, 7), (83, 3, 13689281), (31, 1229, 17), (13, 23, 19), (7, 3, 1609)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk62 : PLift ((List.range' 1637 5).all (rowCheck 1637 ws62) = true) := ⟨by decide +kernel⟩

def ws63 : List (ℕ × ℕ × ℕ) := [(43, 3923, 29), (47, 149, 7), (0, 3, 364289), (17, 2269, 31), (13, 27857188850391842261, 3209)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk63 : PLift ((List.range' 1642 5).all (rowCheck 1642 ws63) = true) := ⟨by decide +kernel⟩

def ws64 : List (ℕ × ℕ × ℕ) := [(7, 3, 78823), (157, 99119, 6551), (44032379, 84324101, 7), (18329, 3, 152299519), (109, 383, 4567)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk64 : PLift ((List.range' 1647 5).all (rowCheck 1647 ws64) = true) := ⟨by decide +kernel⟩

def ws65 : List (ℕ × ℕ × ℕ) := [(13, 227, 71), (7, 3, 26249), (31, 3083, 782427299), (67, 19, 7), (151, 3, 77141)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk65 : PLift ((List.range' 1652 5).all (rowCheck 1652 ws65) = true) := ⟨by decide +kernel⟩

def ws66 : List (ℕ × ℕ × ℕ) := [(23, 29, 233), (13, 0, 19), (7, 3, 1315081), (641, 9088140911, 31), (17, 109, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk66 : PLift ((List.range' 1657 5).all (rowCheck 1657 ws66) = true) := ⟨by decide +kernel⟩

def ws67 : List (ℕ × ℕ × ℕ) := [(146064649, 3, 251), (43, 2473, 1657), (13, 22643, 26932151), (7, 3, 23), (6197, 17, 99181)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk67 : PLift ((List.range' 1662 5).all (rowCheck 1662 ws67) = true) := ⟨by decide +kernel⟩

def ws68 : List (ℕ × ℕ × ℕ) := [(5843, 47, 7), (40093, 3, 181), (31, 2023009, 12241), (13, 229, 29), (7, 3, 17)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk68 : PLift ((List.range' 1667 5).all (rowCheck 1667 ws68) = true) := ⟨by decide +kernel⟩

def ws69 : List (ℕ × ℕ × ℕ) := [(439, 0, 461), (251, 19, 7), (186506317, 3, 631), (643, 55049, 31), (13, 22303, 19)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk69 : PLift ((List.range' 1672 5).all (rowCheck 1672 ws69) = true) := ⟨by decide +kernel⟩

def ws70 : List (ℕ × ℕ × ℕ) := [(7, 3, 135923831), (10163, 0, 2251), (23, 1289, 7), (19009, 3, 26701), (30323, 0, 89)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk70 : PLift ((List.range' 1677 5).all (rowCheck 1677 ws70) = true) := ⟨by decide +kernel⟩

def ws71 : List (ℕ × ℕ × ℕ) := [(13, 17, 20611), (7, 3, 615899689), (31, 23, 0), (59063, 29, 7), (809, 3, 199)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk71 : PLift ((List.range' 1682 5).all (rowCheck 1682 ws71) = true) := ⟨by decide +kernel⟩

def ws72 : List (ℕ × ℕ × ℕ) := [(29, 0, 17), (13, 83, 8681), (7, 3, 503), (2917, 179, 31), (59, 19, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk72 : PLift ((List.range' 1687 5).all (rowCheck 1687 ws72) = true) := ⟨by decide +kernel⟩

def ws73 : List (ℕ × ℕ × ℕ) := [(641, 3, 5179), (17, 825991, 0), (13, 0, 19), (7, 3, 0), (0, 61, 1399)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk73 : PLift ((List.range' 1692 5).all (rowCheck 1692 ws73) = true) := ⟨by decide +kernel⟩

def ws74 : List (ℕ × ℕ × ℕ) := [(460891, 0, 7), (0, 3, 29), (31, 821, 34231), (13, 257, 194269), (7, 3, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk74 : PLift ((List.range' 1697 5).all (rowCheck 1697 ws74) = true) := ⟨by decide +kernel⟩

def ws75 : List (ℕ × ℕ × ℕ) := [(4570120613, 467, 53681), (401, 541, 7), (191, 3, 1559), (43, 689041481473, 31), (13, 23, 1319)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk75 : PLift ((List.range' 1702 5).all (rowCheck 1702 ws75) = true) := ⟨by decide +kernel⟩

def ws76 : List (ℕ × ℕ × ℕ) := [(7, 3, 479), (107, 199, 179), (17, 19, 7), (373, 3, 0), (127, 479, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk76 : PLift ((List.range' 1707 5).all (rowCheck 1707 ws76) = true) := ⟨by decide +kernel⟩

def ws77 : List (ℕ × ℕ × ℕ) := [(13, 0, 19), (7, 3, 257), (31, 17, 0), (29, 11701, 7), (18637, 3, 59)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk77 : PLift ((List.range' 1712 5).all (rowCheck 1712 ws77) = true) := ⟨by decide +kernel⟩

def ws78 : List (ℕ × ℕ × ℕ) := [(13620863376583678681, 294001, 127), (13, 349, 0), (7, 3, 17), (83, 1394083, 31), (67, 31219, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk78 : PLift ((List.range' 1717 5).all (rowCheck 1717 ws78) = true) := ⟨by decide +kernel⟩

def ws79 : List (ℕ × ℕ × ℕ) := [(73517, 3, 71), (23, 53087, 1481), (13, 240883, 0), (7, 3, 89), (43, 97, 29)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk79 : PLift ((List.range' 1722 5).all (rowCheck 1722 ws79) = true) := ⟨by decide +kernel⟩

def ws80 : List (ℕ × ℕ × ℕ) := [(6521, 19, 7), (71, 3, 172181), (31, 83, 3271), (13, 17, 19), (7, 3, 23)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk80 : PLift ((List.range' 1727 5).all (rowCheck 1727 ws80) = true) := ⟨by decide +kernel⟩

def ws81 : List (ℕ × ℕ × ℕ) := [(0, 1319, 36749), (89, 4734043, 7), (523, 3, 3225361331), (47, 2297, 17), (13, 9665063, 19421)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk81 : PLift ((List.range' 1732 5).all (rowCheck 1732 ws81) = true) := ⟨by decide +kernel⟩

def ws82 : List (ℕ × ℕ × ℕ) := [(7, 3, 61991), (75703677281, 1993, 131), (13096969, 613, 7), (479, 3, 409), (17, 29, 113)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk82 : PLift ((List.range' 1737 5).all (rowCheck 1737 ws82) = true) := ⟨by decide +kernel⟩

def ws83 : List (ℕ × ℕ × ℕ) := [(13, 2143, 0), (7, 3, 0), (31, 0, 109), (23, 19, 7), (93169, 3, 0)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk83 : PLift ((List.range' 1742 5).all (rowCheck 1742 ws83) = true) := ⟨by decide +kernel⟩

def ws84 : List (ℕ × ℕ × ℕ) := [(43, 1549, 0), (13, 1877, 19), (7, 3, 4481), (0, 23, 31), (0, 233, 7)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk84 : PLift ((List.range' 1747 5).all (rowCheck 1747 ws84) = true) := ⟨by decide +kernel⟩

def ws85 : List (ℕ × ℕ × ℕ) := [(6317, 3, 401), (127, 16531348627, 23), (13, 2021849, 29), (7, 3, 191)]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk85 : PLift ((List.range' 1752 4).all (rowCheck 1752 ws85) = true) := ⟨by decide +kernel⟩

theorem not_prime_range (n : ℕ) (hn1 : 1326 < n) (hn2 : n ≤ 1755) (d : ℕ)
    (hd : d = 3 ∨ d = 7 ∨ d = 9) : ¬ (Nv n d).Prime := by
  by_cases hc0 : n < 1332
  · exact chunk_sound 1327 5 ws0 chk0.down n d (by omega) hc0 hd
  by_cases hc1 : n < 1337
  · exact chunk_sound 1332 5 ws1 chk1.down n d (by omega) hc1 hd
  by_cases hc2 : n < 1342
  · exact chunk_sound 1337 5 ws2 chk2.down n d (by omega) hc2 hd
  by_cases hc3 : n < 1347
  · exact chunk_sound 1342 5 ws3 chk3.down n d (by omega) hc3 hd
  by_cases hc4 : n < 1352
  · exact chunk_sound 1347 5 ws4 chk4.down n d (by omega) hc4 hd
  by_cases hc5 : n < 1357
  · exact chunk_sound 1352 5 ws5 chk5.down n d (by omega) hc5 hd
  by_cases hc6 : n < 1362
  · exact chunk_sound 1357 5 ws6 chk6.down n d (by omega) hc6 hd
  by_cases hc7 : n < 1367
  · exact chunk_sound 1362 5 ws7 chk7.down n d (by omega) hc7 hd
  by_cases hc8 : n < 1372
  · exact chunk_sound 1367 5 ws8 chk8.down n d (by omega) hc8 hd
  by_cases hc9 : n < 1377
  · exact chunk_sound 1372 5 ws9 chk9.down n d (by omega) hc9 hd
  by_cases hc10 : n < 1382
  · exact chunk_sound 1377 5 ws10 chk10.down n d (by omega) hc10 hd
  by_cases hc11 : n < 1387
  · exact chunk_sound 1382 5 ws11 chk11.down n d (by omega) hc11 hd
  by_cases hc12 : n < 1392
  · exact chunk_sound 1387 5 ws12 chk12.down n d (by omega) hc12 hd
  by_cases hc13 : n < 1397
  · exact chunk_sound 1392 5 ws13 chk13.down n d (by omega) hc13 hd
  by_cases hc14 : n < 1402
  · exact chunk_sound 1397 5 ws14 chk14.down n d (by omega) hc14 hd
  by_cases hc15 : n < 1407
  · exact chunk_sound 1402 5 ws15 chk15.down n d (by omega) hc15 hd
  by_cases hc16 : n < 1412
  · exact chunk_sound 1407 5 ws16 chk16.down n d (by omega) hc16 hd
  by_cases hc17 : n < 1417
  · exact chunk_sound 1412 5 ws17 chk17.down n d (by omega) hc17 hd
  by_cases hc18 : n < 1422
  · exact chunk_sound 1417 5 ws18 chk18.down n d (by omega) hc18 hd
  by_cases hc19 : n < 1427
  · exact chunk_sound 1422 5 ws19 chk19.down n d (by omega) hc19 hd
  by_cases hc20 : n < 1432
  · exact chunk_sound 1427 5 ws20 chk20.down n d (by omega) hc20 hd
  by_cases hc21 : n < 1437
  · exact chunk_sound 1432 5 ws21 chk21.down n d (by omega) hc21 hd
  by_cases hc22 : n < 1442
  · exact chunk_sound 1437 5 ws22 chk22.down n d (by omega) hc22 hd
  by_cases hc23 : n < 1447
  · exact chunk_sound 1442 5 ws23 chk23.down n d (by omega) hc23 hd
  by_cases hc24 : n < 1452
  · exact chunk_sound 1447 5 ws24 chk24.down n d (by omega) hc24 hd
  by_cases hc25 : n < 1457
  · exact chunk_sound 1452 5 ws25 chk25.down n d (by omega) hc25 hd
  by_cases hc26 : n < 1462
  · exact chunk_sound 1457 5 ws26 chk26.down n d (by omega) hc26 hd
  by_cases hc27 : n < 1467
  · exact chunk_sound 1462 5 ws27 chk27.down n d (by omega) hc27 hd
  by_cases hc28 : n < 1472
  · exact chunk_sound 1467 5 ws28 chk28.down n d (by omega) hc28 hd
  by_cases hc29 : n < 1477
  · exact chunk_sound 1472 5 ws29 chk29.down n d (by omega) hc29 hd
  by_cases hc30 : n < 1482
  · exact chunk_sound 1477 5 ws30 chk30.down n d (by omega) hc30 hd
  by_cases hc31 : n < 1487
  · exact chunk_sound 1482 5 ws31 chk31.down n d (by omega) hc31 hd
  by_cases hc32 : n < 1492
  · exact chunk_sound 1487 5 ws32 chk32.down n d (by omega) hc32 hd
  by_cases hc33 : n < 1497
  · exact chunk_sound 1492 5 ws33 chk33.down n d (by omega) hc33 hd
  by_cases hc34 : n < 1502
  · exact chunk_sound 1497 5 ws34 chk34.down n d (by omega) hc34 hd
  by_cases hc35 : n < 1507
  · exact chunk_sound 1502 5 ws35 chk35.down n d (by omega) hc35 hd
  by_cases hc36 : n < 1512
  · exact chunk_sound 1507 5 ws36 chk36.down n d (by omega) hc36 hd
  by_cases hc37 : n < 1517
  · exact chunk_sound 1512 5 ws37 chk37.down n d (by omega) hc37 hd
  by_cases hc38 : n < 1522
  · exact chunk_sound 1517 5 ws38 chk38.down n d (by omega) hc38 hd
  by_cases hc39 : n < 1527
  · exact chunk_sound 1522 5 ws39 chk39.down n d (by omega) hc39 hd
  by_cases hc40 : n < 1532
  · exact chunk_sound 1527 5 ws40 chk40.down n d (by omega) hc40 hd
  by_cases hc41 : n < 1537
  · exact chunk_sound 1532 5 ws41 chk41.down n d (by omega) hc41 hd
  by_cases hc42 : n < 1542
  · exact chunk_sound 1537 5 ws42 chk42.down n d (by omega) hc42 hd
  by_cases hc43 : n < 1547
  · exact chunk_sound 1542 5 ws43 chk43.down n d (by omega) hc43 hd
  by_cases hc44 : n < 1552
  · exact chunk_sound 1547 5 ws44 chk44.down n d (by omega) hc44 hd
  by_cases hc45 : n < 1557
  · exact chunk_sound 1552 5 ws45 chk45.down n d (by omega) hc45 hd
  by_cases hc46 : n < 1562
  · exact chunk_sound 1557 5 ws46 chk46.down n d (by omega) hc46 hd
  by_cases hc47 : n < 1567
  · exact chunk_sound 1562 5 ws47 chk47.down n d (by omega) hc47 hd
  by_cases hc48 : n < 1572
  · exact chunk_sound 1567 5 ws48 chk48.down n d (by omega) hc48 hd
  by_cases hc49 : n < 1577
  · exact chunk_sound 1572 5 ws49 chk49.down n d (by omega) hc49 hd
  by_cases hc50 : n < 1582
  · exact chunk_sound 1577 5 ws50 chk50.down n d (by omega) hc50 hd
  by_cases hc51 : n < 1587
  · exact chunk_sound 1582 5 ws51 chk51.down n d (by omega) hc51 hd
  by_cases hc52 : n < 1592
  · exact chunk_sound 1587 5 ws52 chk52.down n d (by omega) hc52 hd
  by_cases hc53 : n < 1597
  · exact chunk_sound 1592 5 ws53 chk53.down n d (by omega) hc53 hd
  by_cases hc54 : n < 1602
  · exact chunk_sound 1597 5 ws54 chk54.down n d (by omega) hc54 hd
  by_cases hc55 : n < 1607
  · exact chunk_sound 1602 5 ws55 chk55.down n d (by omega) hc55 hd
  by_cases hc56 : n < 1612
  · exact chunk_sound 1607 5 ws56 chk56.down n d (by omega) hc56 hd
  by_cases hc57 : n < 1617
  · exact chunk_sound 1612 5 ws57 chk57.down n d (by omega) hc57 hd
  by_cases hc58 : n < 1622
  · exact chunk_sound 1617 5 ws58 chk58.down n d (by omega) hc58 hd
  by_cases hc59 : n < 1627
  · exact chunk_sound 1622 5 ws59 chk59.down n d (by omega) hc59 hd
  by_cases hc60 : n < 1632
  · exact chunk_sound 1627 5 ws60 chk60.down n d (by omega) hc60 hd
  by_cases hc61 : n < 1637
  · exact chunk_sound 1632 5 ws61 chk61.down n d (by omega) hc61 hd
  by_cases hc62 : n < 1642
  · exact chunk_sound 1637 5 ws62 chk62.down n d (by omega) hc62 hd
  by_cases hc63 : n < 1647
  · exact chunk_sound 1642 5 ws63 chk63.down n d (by omega) hc63 hd
  by_cases hc64 : n < 1652
  · exact chunk_sound 1647 5 ws64 chk64.down n d (by omega) hc64 hd
  by_cases hc65 : n < 1657
  · exact chunk_sound 1652 5 ws65 chk65.down n d (by omega) hc65 hd
  by_cases hc66 : n < 1662
  · exact chunk_sound 1657 5 ws66 chk66.down n d (by omega) hc66 hd
  by_cases hc67 : n < 1667
  · exact chunk_sound 1662 5 ws67 chk67.down n d (by omega) hc67 hd
  by_cases hc68 : n < 1672
  · exact chunk_sound 1667 5 ws68 chk68.down n d (by omega) hc68 hd
  by_cases hc69 : n < 1677
  · exact chunk_sound 1672 5 ws69 chk69.down n d (by omega) hc69 hd
  by_cases hc70 : n < 1682
  · exact chunk_sound 1677 5 ws70 chk70.down n d (by omega) hc70 hd
  by_cases hc71 : n < 1687
  · exact chunk_sound 1682 5 ws71 chk71.down n d (by omega) hc71 hd
  by_cases hc72 : n < 1692
  · exact chunk_sound 1687 5 ws72 chk72.down n d (by omega) hc72 hd
  by_cases hc73 : n < 1697
  · exact chunk_sound 1692 5 ws73 chk73.down n d (by omega) hc73 hd
  by_cases hc74 : n < 1702
  · exact chunk_sound 1697 5 ws74 chk74.down n d (by omega) hc74 hd
  by_cases hc75 : n < 1707
  · exact chunk_sound 1702 5 ws75 chk75.down n d (by omega) hc75 hd
  by_cases hc76 : n < 1712
  · exact chunk_sound 1707 5 ws76 chk76.down n d (by omega) hc76 hd
  by_cases hc77 : n < 1717
  · exact chunk_sound 1712 5 ws77 chk77.down n d (by omega) hc77 hd
  by_cases hc78 : n < 1722
  · exact chunk_sound 1717 5 ws78 chk78.down n d (by omega) hc78 hd
  by_cases hc79 : n < 1727
  · exact chunk_sound 1722 5 ws79 chk79.down n d (by omega) hc79 hd
  by_cases hc80 : n < 1732
  · exact chunk_sound 1727 5 ws80 chk80.down n d (by omega) hc80 hd
  by_cases hc81 : n < 1737
  · exact chunk_sound 1732 5 ws81 chk81.down n d (by omega) hc81 hd
  by_cases hc82 : n < 1742
  · exact chunk_sound 1737 5 ws82 chk82.down n d (by omega) hc82 hd
  by_cases hc83 : n < 1747
  · exact chunk_sound 1742 5 ws83 chk83.down n d (by omega) hc83 hd
  by_cases hc84 : n < 1752
  · exact chunk_sound 1747 5 ws84 chk84.down n d (by omega) hc84 hd
  exact chunk_sound 1752 4 ws85 chk85.down n d (by omega) (by omega) hd

end A241100C

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn1 hn2 d hd hp
  exfalso
  have hS : (∑ j ∈ Finset.range (n - 1), 10 ^ j) = (10 ^ (n - 1) - 1) / 9 := by
    have := A241100P.geom (n - 1)
    omega
  rw [hS] at hp
  exact A241100C.not_prime_range n hn1 hn2 d hd hp
