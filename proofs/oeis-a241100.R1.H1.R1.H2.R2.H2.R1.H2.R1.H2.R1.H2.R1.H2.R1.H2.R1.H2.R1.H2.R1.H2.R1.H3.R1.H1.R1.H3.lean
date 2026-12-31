import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1
-- Credit: @Pampasgras, @survexman
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb3f572b7cd/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- For all 1149 lengths 1758 <= n <= 2906 and d in {3, 7, 9}, all 3447 numbers 1dd...d are composite
-- (certified by a small prime factor < 5*10^7 or a failing base-2 Fermat test via left-to-right pow2Mod), so H3 holds vacuously.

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
  | true => Nat.blt 2 N && (N % 2 == 1) && Nat.blt N (2 ^ 10000) && (pow2Mod N 10000 (N - 1) != 1)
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


def ws0 : List (ℕ × ℕ × ℕ) := [(65437, 3, 0), (31, 47, 127), (13, 2393, 2860631), (7, 3, 0), (8317, 17, 251), (71, 19, 7), (1187, 3, 434921), (457, 227, 31), (13, 13729, 19), (7, 3, 17), (43, 401, 269), (22807, 29, 7), (883, 3, 1041421), (29, 1289, 3463), (13, 23, 155171)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk0 : PLift ((List.range' 1758 15).all (rowCheck 1758 ws0) = true) := ⟨by decide +kernel⟩
def ws1 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (31, 203051, 59), (984421, 727, 7), (557, 3, 38351), (89, 0, 311), (13, 17, 439511)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk1 : PLift ((List.range' 1773 6).all (rowCheck 1773 ws1) = true) := ⟨by decide +kernel⟩
def ws2 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (0, 1777, 31), (47, 19, 7), (643, 3, 29)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk2 : PLift ((List.range' 1779 4).all (rowCheck 1779 ws2) = true) := ⟨by decide +kernel⟩
def ws3 : List (ℕ × ℕ × ℕ) := [(119929, 0, 17), (13, 197, 19), (7, 3, 199), (5525453, 491, 0), (67, 131, 7), (641, 3, 3229)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk3 : PLift ((List.range' 1783 6).all (rowCheck 1783 ws3) = true) := ⟨by decide +kernel⟩
def ws4 : List (ℕ × ℕ × ℕ) := [(17, 653, 0), (13, 613, 0), (7, 3, 431), (997, 1019, 71), (163, 1481, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk4 : PLift ((List.range' 1789 5).all (rowCheck 1789 ws4) = true) := ⟨by decide +kernel⟩
def ws5 : List (ℕ × ℕ × ℕ) := [(26308439, 3, 0), (127, 121259, 31), (13, 3586529, 1113019), (7, 3, 23), (71, 0, 229), (29, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk5 : PLift ((List.range' 1794 6).all (rowCheck 1794 ws5) = true) := ⟨by decide +kernel⟩
def ws6 : List (ℕ × ℕ × ℕ) := [(0, 3, 76829), (113, 59, 127), (13, 0, 19), (7, 3, 19553), (31, 263, 4909), (17, 47, 7), (151, 3, 9049)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk6 : PLift ((List.range' 1800 7).all (rowCheck 1800 ws6) = true) := ⟨by decide +kernel⟩
def ws7 : List (ℕ × ℕ × ℕ) := [(59, 199, 0), (13, 15675421, 149), (7, 3, 3479857), (43, 17, 29), (23, 83, 7), (2293, 3, 251), (179, 0, 89), (13, 373, 61), (7, 3, 17), (32957, 23, 264331), (4657, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk7 : PLift ((List.range' 1807 11).all (rowCheck 1807 ws7) = true) := ⟨by decide +kernel⟩
def ws8 : List (ℕ × ℕ × ℕ) := [(0, 3, 379), (31, 0, 23), (13, 311, 19), (7, 3, 19183), (307, 97, 439), (251, 6599743, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk8 : PLift ((List.range' 1818 6).all (rowCheck 1818 ws8) = true) := ⟨by decide +kernel⟩
def ws9 : List (ℕ × ℕ × ℕ) := [(0, 3, 12239), (14969, 29, 31), (13, 17, 659), (7, 3, 71)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk9 : PLift ((List.range' 1824 4).all (rowCheck 1824 ws9) = true) := ⟨by decide +kernel⟩
def ws10 : List (ℕ × ℕ × ℕ) := [(4241, 0, 0), (599, 3346373, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk10 : PLift ((List.range' 1828 2).all (rowCheck 1828 ws10) = true) := ⟨by decide +kernel⟩
def ws11 : List (ℕ × ℕ × ℕ) := [(22307, 3, 0), (43, 270937, 17), (13, 7583, 59), (7, 3, 9137), (31, 349, 0), (7207, 19, 7), (266009, 3, 389), (17, 223, 46122943), (13, 23, 19)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk11 : PLift ((List.range' 1830 9).all (rowCheck 1830 ws11) = true) := ⟨by decide +kernel⟩
def ws12 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (188843, 2953, 31), (0, 283, 7), (2711, 3, 1609), (83, 21859, 127), (13, 557, 2969), (7, 3, 252983)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk12 : PLift ((List.range' 1839 7).all (rowCheck 1839 ws12) = true) := ⟨by decide +kernel⟩
def ws13 : List (ℕ × ℕ × ℕ) := [(0, 587, 0), (409, 1543, 7), (311, 3, 181)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk13 : PLift ((List.range' 1846 3).all (rowCheck 1846 ws13) = true) := ⟨by decide +kernel⟩
def ws14 : List (ℕ × ℕ × ℕ) := [(31, 0, 1327), (13, 0, 191)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk14 : PLift ((List.range' 1849 2).all (rowCheck 1849 ws14) = true) := ⟨by decide +kernel⟩
def ws15 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (43, 83, 109), (17, 19, 7), (0, 3, 821)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk15 : PLift ((List.range' 1851 4).all (rowCheck 1851 ws15) = true) := ⟨by decide +kernel⟩
def ws16 : List (ℕ × ℕ × ℕ) := [(23, 0, 31), (13, 0, 19), (7, 3, 47), (1895321, 17, 4691), (1273681, 59, 7), (13963, 3, 169361)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk16 : PLift ((List.range' 1855 6).all (rowCheck 1855 ws16) = true) := ⟨by decide +kernel⟩
def ws17 : List (ℕ × ℕ × ℕ) := [(431, 0, 911), (13, 0, 71), (7, 3, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk17 : PLift ((List.range' 1861 3).all (rowCheck 1861 ws17) = true) := ⟨by decide +kernel⟩
def ws18 : List (ℕ × ℕ × ℕ) := [(31, 1303, 0), (59, 298819, 7), (78401, 3, 29), (107, 28277, 1471), (13, 179, 131), (7, 3, 359), (5801, 0, 31), (503, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk18 : PLift ((List.range' 1864 8).all (rowCheck 1864 ws18) = true) := ⟨by decide +kernel⟩
def ws19 : List (ℕ × ℕ × ℕ) := [(0, 3, 6089), (43, 15661, 647), (13, 17, 19), (7, 3, 367), (82009, 61, 732041), (23, 109, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk19 : PLift ((List.range' 1872 6).all (rowCheck 1872 ws19) = true) := ⟨by decide +kernel⟩
def ws20 : List (ℕ × ℕ × ℕ) := [(0, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk20 : PLift ((List.range' 1878 1).all (rowCheck 1878 ws20) = true) := ⟨by decide +kernel⟩
def ws21 : List (ℕ × ℕ × ℕ) := [(31, 0, 17), (13, 3917, 2039), (7, 3, 785377), (157, 23, 2081), (29, 0, 7), (83, 3, 199)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk21 : PLift ((List.range' 1879 6).all (rowCheck 1879 ws21) = true) := ⟨by decide +kernel⟩
def ws22 : List (ℕ × ℕ × ℕ) := [(17, 0, 23), (13, 15644177, 179), (7, 3, 0), (809, 17107, 7079), (257, 19, 7), (653, 3, 59)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk22 : PLift ((List.range' 1885 6).all (rowCheck 1885 ws22) = true) := ⟨by decide +kernel⟩
def ws23 : List (ℕ × ℕ × ℕ) := [(439, 0, 0), (13, 613, 19), (7, 3, 2287), (31, 52363, 29), (181, 9792841, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk23 : PLift ((List.range' 1891 5).all (rowCheck 1891 ws23) = true) := ⟨by decide +kernel⟩
def ws24 : List (ℕ × ℕ × ℕ) := [(373, 3, 0), (12143, 47, 71), (13, 229, 185621), (7, 3, 1087), (197, 1225061, 31), (17, 1213, 7), (4233401, 3, 650851), (71, 35327, 47), (13, 23, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk24 : PLift ((List.range' 1896 9).all (rowCheck 1896 ws24) = true) := ⟨by decide +kernel⟩
def ws25 : List (ℕ × ℕ × ℕ) := [(7, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk25 : PLift ((List.range' 1905 1).all (rowCheck 1905 ws25) = true) := ⟨by decide +kernel⟩
def ws26 : List (ℕ × ℕ × ℕ) := [(0, 17, 0), (354661, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk26 : PLift ((List.range' 1906 2).all (rowCheck 1906 ws26) = true) := ⟨by decide +kernel⟩
def ws27 : List (ℕ × ℕ × ℕ) := [(0, 3, 213361), (31, 29, 13934719), (13, 0, 19), (7, 3, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk27 : PLift ((List.range' 1908 4).all (rowCheck 1908 ws27) = true) := ⟨by decide +kernel⟩
def ws28 : List (ℕ × ℕ × ℕ) := [(0, 0, 251), (113, 92233, 7), (49999, 3, 30931), (43, 5039, 31), (13, 3747719, 151), (7, 3, 10079), (1627, 97, 1361), (47, 13949093, 7), (107, 3, 8731)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk28 : PLift ((List.range' 1912 9).all (rowCheck 1912 ws28) = true) := ⟨by decide +kernel⟩
def ws29 : List (ℕ × ℕ × ℕ) := [(23, 0, 7753), (13, 17, 29), (7, 3, 7537), (31, 1867, 3552641), (83, 19, 7), (677, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk29 : PLift ((List.range' 1921 6).all (rowCheck 1921 ws29) = true) := ⟨by decide +kernel⟩
def ws30 : List (ℕ × ℕ × ℕ) := [(269, 0, 17), (13, 0, 19), (7, 3, 23), (3733157, 1181, 31), (1063, 18853381, 7), (991, 3, 71)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk30 : PLift ((List.range' 1927 6).all (rowCheck 1927 ws30) = true) := ⟨by decide +kernel⟩
def ws31 : List (ℕ × ℕ × ℕ) := [(17, 0, 0), (13, 83, 61)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk31 : PLift ((List.range' 1933 2).all (rowCheck 1933 ws31) = true) := ⟨by decide +kernel⟩
def ws32 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (43, 61, 0), (6793, 29, 7), (71, 3, 116471), (29, 149, 9721), (13, 1217, 3769), (7, 3, 263)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk32 : PLift ((List.range' 1935 7).all (rowCheck 1935 ws32) = true) := ⟨by decide +kernel⟩
def ws33 : List (ℕ × ℕ × ℕ) := [(289067, 0, 414031), (23, 19, 7), (31307, 3, 409), (591287, 0, 31), (13, 10177, 19), (7, 3, 457), (641, 23, 59), (17, 1313293, 7), (3559, 3, 29), (69821, 240967, 23), (13, 379, 401), (7, 3, 1759)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk33 : PLift ((List.range' 1942 12).all (rowCheck 1942 ws33) = true) := ⟨by decide +kernel⟩
def ws34 : List (ℕ × ℕ × ℕ) := [(31, 17, 0), (163, 1289, 7), (151, 3, 149), (43, 28859, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk34 : PLift ((List.range' 1954 4).all (rowCheck 1954 ws34) = true) := ⟨by decide +kernel⟩
def ws35 : List (ℕ × ℕ × ℕ) := [(13, 1950679, 0), (7, 3, 17), (157, 15473, 31), (650291, 19, 7), (2228813, 3, 251), (127, 0, 3943), (13, 11602433, 19), (7, 3, 113), (83, 1235701, 509)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk35 : PLift ((List.range' 1958 9).all (rowCheck 1958 ws35) = true) := ⟨by decide +kernel⟩
def ws36 : List (ℕ × ℕ × ℕ) := [(29, 0, 7), (2113973, 3, 0), (31, 877, 127), (13, 17, 20789), (7, 3, 88513), (108013, 1021, 17359), (71, 4329301, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk36 : PLift ((List.range' 1967 7).all (rowCheck 1967 ws36) = true) := ⟨by decide +kernel⟩
def ws37 : List (ℕ × ℕ × ℕ) := [(0, 3, 0), (109, 59, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk37 : PLift ((List.range' 1974 2).all (rowCheck 1974 ws37) = true) := ⟨by decide +kernel⟩
def ws38 : List (ℕ × ℕ × ℕ) := [(13, 0, 0), (7, 3, 87281), (43, 7243, 29), (479, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk38 : PLift ((List.range' 1976 4).all (rowCheck 1976 ws38) = true) := ⟨by decide +kernel⟩
def ws39 : List (ℕ × ℕ × ℕ) := [(641, 3, 0), (17, 1259, 223), (13, 283, 19), (7, 3, 199), (31, 0, 2789), (67, 109, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk39 : PLift ((List.range' 1980 6).all (rowCheck 1980 ws39) = true) := ⟨by decide +kernel⟩
def ws40 : List (ℕ × ℕ × ℕ) := [(20993471, 3, 0), (23, 108413, 2111), (13, 1153, 0), (7, 3, 89)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk40 : PLift ((List.range' 1986 4).all (rowCheck 1986 ws40) = true) := ⟨by decide +kernel⟩
def ws41 : List (ℕ × ℕ × ℕ) := [(0, 0, 31), (179, 227, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk41 : PLift ((List.range' 1990 2).all (rowCheck 1990 ws41) = true) := ⟨by decide +kernel⟩
def ws42 : List (ℕ × ℕ × ℕ) := [(0, 3, 2215349), (419, 29, 0), (13, 613, 61), (7, 3, 23), (643, 61, 29932421), (17, 19, 7), (197, 3, 131), (31, 2333, 75377), (13, 373, 19)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk42 : PLift ((List.range' 1992 9).all (rowCheck 1992 ws42) = true) := ⟨by decide +kernel⟩
def ws43 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (0, 17, 71), (311, 563, 7), (877, 3, 1291), (127, 199, 31), (13, 204887, 29), (7, 3, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk43 : PLift ((List.range' 2001 7).all (rowCheck 2001 ws43) = true) := ⟨by decide +kernel⟩
def ws44 : List (ℕ × ℕ × ℕ) := [(71, 3691, 0), (23, 0, 7), (3976361, 3, 2188729), (47, 809, 127), (13, 629723, 251), (7, 3, 30241)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk44 : PLift ((List.range' 2008 6).all (rowCheck 2008 ws44) = true) := ⟨by decide +kernel⟩
def ws45 : List (ℕ × ℕ × ℕ) := [(31, 23, 0), (0, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk45 : PLift ((List.range' 2014 2).all (rowCheck 2014 ws45) = true) := ⟨by decide +kernel⟩
def ws46 : List (ℕ × ℕ × ℕ) := [(227, 3, 0), (881, 84811, 23), (13, 17, 19), (7, 3, 11807), (43, 0, 31), (3361, 29, 7), (46351, 3, 3061)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk46 : PLift ((List.range' 2016 7).all (rowCheck 2016 ws46) = true) := ⟨by decide +kernel⟩
def ws47 : List (ℕ × ℕ × ℕ) := [(29, 0, 17), (13, 5297, 2749), (7, 3, 1017617), (107, 1037143, 229), (3989, 9859, 7), (1009, 3, 181), (17, 1429, 8537)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk47 : PLift ((List.range' 2023 7).all (rowCheck 2023 ws47) = true) := ⟨by decide +kernel⟩
def ws48 : List (ℕ × ℕ × ℕ) := [(13, 0, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk48 : PLift ((List.range' 2030 1).all (rowCheck 2030 ws48) = true) := ⟨by decide +kernel⟩
def ws49 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (443, 28933, 216791), (487, 19, 7), (0, 3, 29), (3480049, 47, 31), (13, 23, 19), (7, 3, 71)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk49 : PLift ((List.range' 2031 7).all (rowCheck 2031 ws49) = true) := ⟨by decide +kernel⟩
def ws50 : List (ℕ × ℕ × ℕ) := [(157, 0, 598159), (59, 1539859, 7), (7561, 3, 191), (43, 453451, 47), (13, 1423, 419), (7, 3, 383), (31, 1117, 0), (17, 613, 7), (42841, 3, 2069)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk50 : PLift ((List.range' 2038 9).all (rowCheck 2038 ws50) = true) := ⟨by decide +kernel⟩
def ws51 : List (ℕ × ℕ × ℕ) := [(127, 131, 0), (13, 2647, 359), (7, 3, 337), (0, 17, 31), (29, 19, 7), (1601, 3, 35896849)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk51 : PLift ((List.range' 2047 6).all (rowCheck 2047 ws51) = true) := ⟨by decide +kernel⟩
def ws52 : List (ℕ × ℕ × ℕ) := [(23, 0, 127), (13, 179369, 19), (7, 3, 17), (15077, 61, 3391), (47, 83, 7), (0, 3, 1301)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk52 : PLift ((List.range' 2053 6).all (rowCheck 2053 ws52) = true) := ⟨by decide +kernel⟩
def ws53 : List (ℕ × ℕ × ℕ) := [(31, 223, 0), (13, 499, 0), (7, 3, 23)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk53 : PLift ((List.range' 2059 3).all (rowCheck 2059 ws53) = true) := ⟨by decide +kernel⟩
def ws54 : List (ℕ × ℕ × ℕ) := [(43, 0, 29), (19609, 4223717, 7), (0, 3, 59)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk54 : PLift ((List.range' 2062 3).all (rowCheck 2062 ws54) = true) := ⟨by decide +kernel⟩
def ws55 : List (ℕ × ℕ × ℕ) := [(6095083, 0, 31), (13, 17, 151), (7, 3, 188359), (0, 1128779, 109), (457, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk55 : PLift ((List.range' 2065 5).all (rowCheck 2065 ws55) = true) := ⟨by decide +kernel⟩
def ws56 : List (ℕ × ℕ × ℕ) := [(3710281, 3, 0), (0, 439, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk56 : PLift ((List.range' 2070 2).all (rowCheck 2070 ws56) = true) := ⟨by decide +kernel⟩
def ws57 : List (ℕ × ℕ × ℕ) := [(13, 0, 19), (7, 3, 167), (31, 0, 3980579)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk57 : PLift ((List.range' 2072 3).all (rowCheck 2072 ws57) = true) := ⟨by decide +kernel⟩
def ws58 : List (ℕ × ℕ × ℕ) := [(23, 0, 7), (431, 3, 5861), (17, 29, 89), (13, 197, 1151), (7, 3, 2953), (0, 23, 31), (337, 47, 7), (373, 3, 199), (43, 103067, 23), (13, 529939, 739), (7, 3, 52103), (503351, 10333, 510199), (631, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk58 : PLift ((List.range' 2075 13).all (rowCheck 2075 ws58) = true) := ⟨by decide +kernel⟩
def ws59 : List (ℕ × ℕ × ℕ) := [(224209, 3, 0), (31, 3407, 880247), (13, 1559, 19), (7, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk59 : PLift ((List.range' 2088 4).all (rowCheck 2088 ws59) = true) := ⟨by decide +kernel⟩
def ws60 : List (ℕ × ℕ × ℕ) := [(578587, 5693, 0), (17, 109, 7), (0, 3, 37339)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk60 : PLift ((List.range' 2092 3).all (rowCheck 2092 ws60) = true) := ⟨by decide +kernel⟩
def ws61 : List (ℕ × ℕ × ℕ) := [(47629, 0, 31), (13, 613, 0), (7, 3, 330823)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk61 : PLift ((List.range' 2095 3).all (rowCheck 2095 ws61) = true) := ⟨by decide +kernel⟩
def ws62 : List (ℕ × ℕ × ℕ) := [(0, 17, 0), (38261, 8009, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk62 : PLift ((List.range' 2098 2).all (rowCheck 2098 ws62) = true) := ⟨by decide +kernel⟩
def ws63 : List (ℕ × ℕ × ℕ) := [(7501961, 3, 0), (8191, 3137, 1753), (13, 23, 89449), (7, 3, 17), (31, 199, 149), (593, 19, 7), (151, 3, 33733741), (29, 21563, 71), (13, 9707869, 19), (7, 3, 6301129), (439, 97, 31), (89209, 983, 7), (5987, 3, 251), (71, 7673, 0), (13, 17, 61), (7, 3, 1297), (157, 61, 17491)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk63 : PLift ((List.range' 2100 17).all (rowCheck 2100 ws63) = true) := ⟨by decide +kernel⟩
def ws64 : List (ℕ × ℕ × ℕ) := [(67, 0, 7), (0, 3, 29)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk64 : PLift ((List.range' 2117 2).all (rowCheck 2117 ws64) = true) := ⟨by decide +kernel⟩
def ws65 : List (ℕ × ℕ × ℕ) := [(23, 0, 17), (13, 1367, 2621), (7, 3, 89), (0, 557, 59), (251, 19, 7), (997, 3, 2228081), (17, 5519, 31), (13, 229, 19), (7, 3, 23), (307, 2393, 131)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk65 : PLift ((List.range' 2119 10).all (rowCheck 2119 ws65) = true) := ⟨by decide +kernel⟩
def ws66 : List (ℕ × ℕ × ℕ) := [(89, 0, 7), (83, 3, 0), (127, 2713, 13751), (13, 20599, 461), (7, 3, 47)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk66 : PLift ((List.range' 2129 5).all (rowCheck 2129 ws66) = true) := ⟨by decide +kernel⟩
def ws67 : List (ℕ × ℕ × ℕ) := [(31, 0, 4679), (29, 2707, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk67 : PLift ((List.range' 2134 2).all (rowCheck 2134 ws67) = true) := ⟨by decide +kernel⟩
def ws68 : List (ℕ × ℕ × ℕ) := [(0, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk68 : PLift ((List.range' 2136 1).all (rowCheck 2136 ws68) = true) := ⟨by decide +kernel⟩
def ws69 : List (ℕ × ℕ × ℕ) := [(113, 0, 127), (13, 0, 2381), (7, 3, 4999)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk69 : PLift ((List.range' 2137 3).all (rowCheck 2137 ws69) = true) := ⟨by decide +kernel⟩
def ws70 : List (ℕ × ℕ × ℕ) := [(641, 0, 31), (17, 19, 7), (0, 3, 71), (3607, 1783, 755569), (13, 571, 19), (7, 3, 4591), (43, 17, 29), (569, 613, 7), (71, 3, 409), (31, 59, 23)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk70 : PLift ((List.range' 2140 10).all (rowCheck 2140 ws70) = true) := ⟨by decide +kernel⟩
def ws71 : List (ℕ × ℕ × ℕ) := [(13, 0, 0), (7, 3, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk71 : PLift ((List.range' 2150 2).all (rowCheck 2150 ws71) = true) := ⟨by decide +kernel⟩
def ws72 : List (ℕ × ℕ × ℕ) := [(0, 240739, 401), (167, 0, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk72 : PLift ((List.range' 2152 2).all (rowCheck 2152 ws72) = true) := ⟨by decide +kernel⟩
def ws73 : List (ℕ × ℕ × ℕ) := [(0, 3, 2129), (59, 0, 31)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk73 : PLift ((List.range' 2154 2).all (rowCheck 2154 ws73) = true) := ⟨by decide +kernel⟩
def ws74 : List (ℕ × ℕ × ℕ) := [(13, 461, 0), (7, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk74 : PLift ((List.range' 2156 2).all (rowCheck 2156 ws74) = true) := ⟨by decide +kernel⟩
def ws75 : List (ℕ × ℕ × ℕ) := [(311, 22051, 0), (19979, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk75 : PLift ((List.range' 2158 2).all (rowCheck 2158 ws75) = true) := ⟨by decide +kernel⟩
def ws76 : List (ℕ × ℕ × ℕ) := [(0, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk76 : PLift ((List.range' 2160 1).all (rowCheck 2160 ws76) = true) := ⟨by decide +kernel⟩
def ws77 : List (ℕ × ℕ × ℕ) := [(0, 29, 0), (13, 17, 19), (7, 3, 38431), (31, 14051, 919), (35449, 2185363, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk77 : PLift ((List.range' 2161 5).all (rowCheck 2161 ws77) = true) := ⟨by decide +kernel⟩
def ws78 : List (ℕ × ℕ × ℕ) := [(7907, 3, 0), (43, 20441, 17), (13, 23, 25799), (7, 3, 11801), (0, 7459, 31), (83, 296773, 7), (641, 3, 4861)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk78 : PLift ((List.range' 2166 7).all (rowCheck 2166 ws78) = true) := ⟨by decide +kernel⟩
def ws79 : List (ℕ × ℕ × ℕ) := [(17, 47, 0), (13, 0, 29)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk79 : PLift ((List.range' 2173 2).all (rowCheck 2173 ws79) = true) := ⟨by decide +kernel⟩
def ws80 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (1997, 61, 109), (56737, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk80 : PLift ((List.range' 2175 3).all (rowCheck 2175 ws80) = true) := ⟨by decide +kernel⟩
def ws81 : List (ℕ × ℕ × ℕ) := [(0, 3, 0), (31, 15221333, 47), (13, 83, 19), (7, 3, 199)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk81 : PLift ((List.range' 2178 4).all (rowCheck 2178 ws81) = true) := ⟨by decide +kernel⟩
def ws82 : List (ℕ × ℕ × ℕ) := [(14318237, 349, 0), (67, 1399, 7), (266027, 3, 0), (23, 719, 31)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk82 : PLift ((List.range' 2182 4).all (rowCheck 2182 ws82) = true) := ⟨by decide +kernel⟩
def ws83 : List (ℕ × ℕ × ℕ) := [(13, 373, 0), (7, 3, 3886031), (43, 17383, 0), (17, 29, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk83 : PLift ((List.range' 2186 4).all (rowCheck 2186 ws83) = true) := ⟨by decide +kernel⟩
def ws84 : List (ℕ × ℕ × ℕ) := [(6427, 3, 0), (29, 0, 503)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk84 : PLift ((List.range' 2190 2).all (rowCheck 2190 ws84) = true) := ⟨by decide +kernel⟩
def ws85 : List (ℕ × ℕ × ℕ) := [(13, 0, 1279), (7, 3, 23), (31, 17, 0), (47, 19, 7), (5039, 3, 379)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk85 : PLift ((List.range' 2192 5).all (rowCheck 2192 ws85) = true) := ⟨by decide +kernel⟩
def ws86 : List (ℕ × ℕ × ℕ) := [(165799, 34301, 0), (13, 613, 19), (7, 3, 17), (0, 1423, 31), (8233, 109, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk86 : PLift ((List.range' 2197 5).all (rowCheck 2197 ws86) = true) := ⟨by decide +kernel⟩
def ws87 : List (ℕ × ℕ × ℕ) := [(0, 3, 29), (2969, 199, 223), (13, 46549, 991), (7, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk87 : PLift ((List.range' 2202 4).all (rowCheck 2202 ws87) = true) := ⟨by decide +kernel⟩
def ws88 : List (ℕ × ℕ × ℕ) := [(12973, 97, 0), (23, 59, 7), (5711, 3, 181), (31, 1063, 89), (13, 17, 1441679), (7, 3, 104801), (83, 23, 71), (59, 19, 7), (13942289, 3, 0), (127, 233, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk88 : PLift ((List.range' 2206 10).all (rowCheck 2206 ws88) = true) := ⟨by decide +kernel⟩
def ws89 : List (ℕ × ℕ × ℕ) := [(13, 0, 19), (7, 3, 0), (71, 1279, 616321), (29, 47, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk89 : PLift ((List.range' 2216 4).all (rowCheck 2216 ws89) = true) := ⟨by decide +kernel⟩
def ws90 : List (ℕ × ℕ × ℕ) := [(467, 3, 0), (17, 83, 127), (13, 0, 1019), (7, 3, 313), (31, 179, 389), (25121, 25667, 7), (420613, 3, 971), (229, 1511, 359)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk90 : PLift ((List.range' 2220 8).all (rowCheck 2220 ws90) = true) := ⟨by decide +kernel⟩
def ws91 : List (ℕ × ℕ × ℕ) := [(13, 36433, 0), (7, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk91 : PLift ((List.range' 2228 2).all (rowCheck 2228 ws91) = true) := ⟨by decide +kernel⟩
def ws92 : List (ℕ × ℕ × ℕ) := [(43, 0, 29), (1387189, 19, 7), (1973, 3, 3449), (1801, 22901, 0), (13, 23, 19)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk92 : PLift ((List.range' 2230 5).all (rowCheck 2230 ws92) = true) := ⟨by decide +kernel⟩
def ws93 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (641, 61, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk93 : PLift ((List.range' 2235 2).all (rowCheck 2235 ws93) = true) := ⟨by decide +kernel⟩
def ws94 : List (ℕ × ℕ × ℕ) := [(17, 0, 7), (107, 3, 59), (31, 2351, 167)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk94 : PLift ((List.range' 2237 3).all (rowCheck 2237 ws94) = true) := ⟨by decide +kernel⟩
def ws95 : List (ℕ × ℕ × ℕ) := [(13, 0, 0), (7, 3, 367), (227, 17, 179), (150211, 167, 7), (28111, 3, 1609), (57601, 29, 31)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk95 : PLift ((List.range' 2240 6).all (rowCheck 2240 ws95) = true) := ⟨by decide +kernel⟩
def ws96 : List (ℕ × ℕ × ℕ) := [(13, 0, 46051), (7, 3, 17), (2026841, 1433, 3259), (67, 19, 7), (0, 3, 761), (23, 6947, 457), (13, 67169, 19), (7, 3, 89), (31, 2521, 229), (181, 775037, 7), (151, 3, 5059), (127, 2069, 4463), (13, 17, 29), (7, 3, 23)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk96 : PLift ((List.range' 2246 14).all (rowCheck 2246 ws96) = true) := ⟨by decide +kernel⟩
def ws97 : List (ℕ × ℕ × ℕ) := [(0, 5347, 31), (89, 0, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk97 : PLift ((List.range' 2260 2).all (rowCheck 2260 ws97) = true) := ⟨by decide +kernel⟩
def ws98 : List (ℕ × ℕ × ℕ) := [(0, 3, 251), (1471, 446189, 17), (13, 283, 4951), (7, 3, 10881511)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk98 : PLift ((List.range' 2262 4).all (rowCheck 2262 ws98) = true) := ⟨by decide +kernel⟩
def ws99 : List (ℕ × ℕ × ℕ) := [(0, 0, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk99 : PLift ((List.range' 2266 1).all (rowCheck 2266 ws99) = true) := ⟨by decide +kernel⟩
def ws100 : List (ℕ × ℕ × ℕ) := [(0, 19, 7), (373, 3, 1531), (17, 0, 2089), (13, 786553, 19), (7, 3, 47)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk100 : PLift ((List.range' 2267 5).all (rowCheck 2267 ws100) = true) := ⟨by decide +kernel⟩
def ws101 : List (ℕ × ℕ × ℕ) := [(43, 0, 955309), (23, 29, 7), (191, 3, 0), (29, 27017, 31)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk101 : PLift ((List.range' 2272 4).all (rowCheck 2272 ws101) = true) := ⟨by decide +kernel⟩
def ws102 : List (ℕ × ℕ × ℕ) := [(13, 491, 0), (7, 3, 12409), (0, 23, 9931)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk102 : PLift ((List.range' 2276 3).all (rowCheck 2276 ws102) = true) := ⟨by decide +kernel⟩
def ws103 : List (ℕ × ℕ × ℕ) := [(163, 0, 7), (1009, 3, 199), (307, 223, 23), (13, 4283, 71), (7, 3, 0), (31, 563, 109), (17, 19, 7), (859321, 3, 29)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk103 : PLift ((List.range' 2279 8).all (rowCheck 2279 ws103) = true) := ⟨by decide +kernel⟩
def ws104 : List (ℕ × ℕ × ℕ) := [(47, 0, 0), (13, 34693, 19)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk104 : PLift ((List.range' 2287 2).all (rowCheck 2287 ws104) = true) := ⟨by decide +kernel⟩
def ws105 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (283, 17, 31), (107, 0, 7), (197, 3, 691)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk105 : PLift ((List.range' 2289 4).all (rowCheck 2289 ws105) = true) := ⟨by decide +kernel⟩
def ws106 : List (ℕ × ℕ × ℕ) := [(43, 86069, 0), (13, 569, 61), (7, 3, 17), (0, 61, 59), (14321, 1733, 7), (16895507, 3, 414871)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk106 : PLift ((List.range' 2293 6).all (rowCheck 2293 ws106) = true) := ⟨by decide +kernel⟩
def ws107 : List (ℕ × ℕ × ℕ) := [(31, 0, 977), (13, 23, 0), (7, 3, 113), (148721, 97, 8493671), (29, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk107 : PLift ((List.range' 2299 5).all (rowCheck 2299 ws107) = true) := ⟨by decide +kernel⟩
def ws108 : List (ℕ × ℕ × ℕ) := [(0, 3, 269), (89, 1213, 31), (13, 17, 19), (7, 3, 4402159), (3449, 0, 963689), (263, 109, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk108 : PLift ((List.range' 2304 6).all (rowCheck 2304 ws108) = true) := ⟨by decide +kernel⟩
def ws109 : List (ℕ × ℕ × ℕ) := [(0, 3, 0), (500471, 47, 17), (13, 2393, 251)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk109 : PLift ((List.range' 2310 3).all (rowCheck 2310 ws109) = true) := ⟨by decide +kernel⟩
def ws110 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (31, 2267, 29), (67, 14653, 7), (3434681, 3, 911), (17, 6779, 47), (13, 1663, 3121), (7, 3, 7673), (467879, 0, 31)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk110 : PLift ((List.range' 2313 8).all (rowCheck 2313 ws110) = true) := ⟨by decide +kernel⟩
def ws111 : List (ℕ × ℕ × ℕ) := [(0, 19, 7), (53147, 3, 0), (71, 59, 337697)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk111 : PLift ((List.range' 2321 3).all (rowCheck 2321 ws111) = true) := ⟨by decide +kernel⟩
def ws112 : List (ℕ × ℕ × ℕ) := [(13, 0, 19), (7, 3, 23)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk112 : PLift ((List.range' 2324 2).all (rowCheck 2324 ws112) = true) := ⟨by decide +kernel⟩
def ws113 : List (ℕ × ℕ × ℕ) := [(0, 0, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk113 : PLift ((List.range' 2326 1).all (rowCheck 2326 ws113) = true) := ⟨by decide +kernel⟩
def ws114 : List (ℕ × ℕ × ℕ) := [(24029, 4567, 7), (0, 3, 2909), (31, 29, 881), (13, 227, 739), (7, 3, 1223), (557, 0, 911101)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk114 : PLift ((List.range' 2327 6).all (rowCheck 2327 ws114) = true) := ⟨by decide +kernel⟩
def ws115 : List (ℕ × ℕ × ℕ) := [(17, 0, 7), (140759, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk115 : PLift ((List.range' 2333 2).all (rowCheck 2333 ws115) = true) := ⟨by decide +kernel⟩
def ws116 : List (ℕ × ℕ × ℕ) := [(43, 0, 31), (13, 13525961, 5659), (7, 3, 0), (14563, 17, 3752591), (23, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk116 : PLift ((List.range' 2335 5).all (rowCheck 2335 ws116) = true) := ⟨by decide +kernel⟩
def ws117 : List (ℕ × ℕ × ℕ) := [(0, 3, 0), (127, 24547, 89), (13, 62753, 19), (7, 3, 17), (31, 23, 45076939), (161459, 12923123, 7), (1762751, 3, 7309)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk117 : PLift ((List.range' 2340 7).all (rowCheck 2340 ws117) = true) := ⟨by decide +kernel⟩
def ws118 : List (ℕ × ℕ × ℕ) := [(179, 0, 23), (13, 100517, 117109), (7, 3, 48865903), (157, 11353, 31), (9301247, 613, 7), (0, 3, 71)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk118 : PLift ((List.range' 2347 6).all (rowCheck 2347 ws118) = true) := ⟨by decide +kernel⟩
def ws119 : List (ℕ × ℕ × ℕ) := [(0, 3739699, 233), (13, 17, 59), (7, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk119 : PLift ((List.range' 2353 3).all (rowCheck 2353 ws119) = true) := ⟨by decide +kernel⟩
def ws120 : List (ℕ × ℕ × ℕ) := [(43, 61, 0), (1187, 19, 7), (71, 3, 5039), (29, 0, 17), (13, 78707, 19)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk120 : PLift ((List.range' 2356 5).all (rowCheck 2356 ws120) = true) := ⟨by decide +kernel⟩
def ws121 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (31534169, 0, 251), (743, 366463, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk121 : PLift ((List.range' 2361 3).all (rowCheck 2361 ws121) = true) := ⟨by decide +kernel⟩
def ws122 : List (ℕ × ℕ × ℕ) := [(641, 3, 0), (17, 0, 31), (13, 23, 151), (7, 3, 25423)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk122 : PLift ((List.range' 2364 4).all (rowCheck 2364 ws122) = true) := ⟨by decide +kernel⟩
def ws123 : List (ℕ × ℕ × ℕ) := [(751711, 401, 0), (191, 1997, 7), (5617333, 3, 29)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk123 : PLift ((List.range' 2368 3).all (rowCheck 2368 ws123) = true) := ⟨by decide +kernel⟩
def ws124 : List (ℕ × ℕ × ℕ) := [(1327, 0, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk124 : PLift ((List.range' 2371 1).all (rowCheck 2371 ws124) = true) := ⟨by decide +kernel⟩
def ws125 : List (ℕ × ℕ × ℕ) := [(13, 197, 0), (7, 3, 505097), (31, 1579, 145069), (2984621, 19, 7), (83, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk125 : PLift ((List.range' 2372 5).all (rowCheck 2372 ws125) = true) := ⟨by decide +kernel⟩
def ws126 : List (ℕ × ℕ × ℕ) := [(43, 0, 15193), (13, 2048471, 19), (7, 3, 199), (20563, 0, 31), (17, 59, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk126 : PLift ((List.range' 2377 5).all (rowCheck 2377 ws126) = true) := ⟨by decide +kernel⟩
def ws127 : List (ℕ × ℕ × ℕ) := [(4409, 3, 0), (23, 149, 0), (13, 48935323, 1281971), (7, 3, 89)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk127 : PLift ((List.range' 2382 4).all (rowCheck 2382 ws127) = true) := ⟨by decide +kernel⟩
def ws128 : List (ℕ × ℕ × ℕ) := [(2243, 17, 0), (29, 0, 7), (7001, 3, 131), (31, 27001019, 127), (13, 2999, 7901), (7, 3, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk128 : PLift ((List.range' 2386 6).all (rowCheck 2386 ws128) = true) := ⟨by decide +kernel⟩
def ws129 : List (ℕ × ℕ × ℕ) := [(0, 0, 109), (71, 19, 7), (56921, 3, 46313681), (1021, 647, 31), (13, 48533, 19), (7, 3, 311), (43, 97, 29)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk129 : PLift ((List.range' 2392 7).all (rowCheck 2392 ws129) = true) := ⟨by decide +kernel⟩
def ws130 : List (ℕ × ℕ × ℕ) := [(4861, 0, 7), (0, 3, 149), (257, 199, 839), (13, 17, 46351), (7, 3, 457)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk130 : PLift ((List.range' 2399 5).all (rowCheck 2399 ws130) = true) := ⟨by decide +kernel⟩
def ws131 : List (ℕ × ℕ × ℕ) := [(31, 0, 0), (23, 283, 7), (151, 3, 359), (109, 877, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk131 : PLift ((List.range' 2404 4).all (rowCheck 2404 ws131) = true) := ⟨by decide +kernel⟩
def ws132 : List (ℕ × ℕ × ℕ) := [(13, 38461, 0), (7, 3, 47), (0, 23, 31), (419, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk132 : PLift ((List.range' 2408 4).all (rowCheck 2408 ws132) = true) := ⟨by decide +kernel⟩
def ws133 : List (ℕ × ℕ × ℕ) := [(0, 3, 59), (17, 29, 23), (13, 349, 19), (7, 3, 0), (3391, 61, 8191), (83, 109, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk133 : PLift ((List.range' 2412 6).all (rowCheck 2412 ws133) = true) := ⟨by decide +kernel⟩
def ws134 : List (ℕ × ℕ × ℕ) := [(0, 3, 327419), (31, 0, 10303), (13, 2837, 179), (7, 3, 344353)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk134 : PLift ((List.range' 2418 4).all (rowCheck 2418 ws134) = true) := ⟨by decide +kernel⟩
def ws135 : List (ℕ × ℕ × ℕ) := [(0, 562273, 71), (251, 0, 7), (643, 3, 479), (47, 8297, 31), (13, 83, 29)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk135 : PLift ((List.range' 2422 5).all (rowCheck 2422 ws135) = true) := ⟨by decide +kernel⟩
def ws136 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (71, 479, 43979291), (17, 19, 7), (1151, 3, 3061), (149, 191669, 127), (13, 23, 19), (7, 3, 0), (31, 17, 1111259), (131, 695293, 7), (293, 3, 431)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk136 : PLift ((List.range' 2427 10).all (rowCheck 2427 ws136) = true) := ⟨by decide +kernel⟩
def ws137 : List (ℕ × ℕ × ℕ) := [(89, 131, 0), (13, 485029, 491), (7, 3, 17), (43, 269, 31), (163, 29, 7), (877, 3, 0), (29, 227, 486569), (13, 2029, 18321839), (7, 3, 863)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk137 : PLift ((List.range' 2437 9).all (rowCheck 2437 ws137) = true) := ⟨by decide +kernel⟩
def ws138 : List (ℕ × ℕ × ℕ) := [(44453, 2756549, 0), (67, 19, 7), (17881, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk138 : PLift ((List.range' 2446 3).all (rowCheck 2446 ws138) = true) := ⟨by decide +kernel⟩
def ws139 : List (ℕ × ℕ × ℕ) := [(23, 47, 0), (13, 17, 19), (7, 3, 6073), (1601, 184837, 1831), (467, 613, 7), (373, 3, 29), (229, 8543, 17), (13, 0, 67751), (7, 3, 23), (83, 12519893, 116201), (409, 2213, 7), (641, 3, 419)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk139 : PLift ((List.range' 2449 12).all (rowCheck 2449 ws139) = true) := ⟨by decide +kernel⟩
def ws140 : List (ℕ × ℕ × ℕ) := [(17, 0, 4657), (13, 73277, 251), (7, 3, 1481), (31, 0, 5569), (1039, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk140 : PLift ((List.range' 2461 5).all (rowCheck 2461 ws140) = true) := ⟨by decide +kernel⟩
def ws141 : List (ℕ × ℕ × ℕ) := [(1279, 3, 0), (127, 83, 7703), (13, 257, 19), (7, 3, 2441), (4717717, 197, 31), (23, 110771, 7), (2963, 3, 67211), (113, 3257, 89), (13, 0, 61), (7, 3, 487), (20959, 23, 40471), (17, 6571, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk141 : PLift ((List.range' 2466 12).all (rowCheck 2466 ws141) = true) := ⟨by decide +kernel⟩
def ws142 : List (ℕ × ℕ × ℕ) := [(0, 3, 199), (31, 7565603, 23), (13, 0, 19801), (7, 3, 257), (43, 17, 29), (10902701, 19, 7), (359, 3, 659), (167, 12011, 31), (13, 4261, 19), (7, 3, 17), (197, 75269, 499), (2511169, 9377, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk142 : PLift ((List.range' 2478 12).all (rowCheck 2478 ws142) = true) := ⟨by decide +kernel⟩
def ws143 : List (ℕ × ℕ × ℕ) := [(0, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk143 : PLift ((List.range' 2490 1).all (rowCheck 2490 ws143) = true) := ⟨by decide +kernel⟩
def ws144 : List (ℕ × ℕ × ℕ) := [(919, 0, 5953), (13, 0, 71)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk144 : PLift ((List.range' 2491 2).all (rowCheck 2491 ws144) = true) := ⟨by decide +kernel⟩
def ws145 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (31, 97, 536749), (0, 47, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk145 : PLift ((List.range' 2493 3).all (rowCheck 2493 ws145) = true) := ⟨by decide +kernel⟩
def ws146 : List (ℕ × ℕ × ℕ) := [(0, 3, 4999), (2441, 29, 0), (13, 17, 3057959), (7, 3, 24799)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk146 : PLift ((List.range' 2496 4).all (rowCheck 2496 ws146) = true) := ⟨by decide +kernel⟩
def ws147 : List (ℕ × ℕ × ℕ) := [(0, 199, 31), (379, 19, 7), (0, 3, 49261), (43, 223, 17), (13, 613, 19), (7, 3, 2325919)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk147 : PLift ((List.range' 2500 6).all (rowCheck 2500 ws147) = true) := ⟨by decide +kernel⟩
def ws148 : List (ℕ × ℕ × ℕ) := [(157, 5136611, 0), (389, 1213, 7), (0, 3, 30871), (17, 439, 4217), (13, 8423, 29)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk148 : PLift ((List.range' 2506 5).all (rowCheck 2506 ws148) = true) := ⟨by decide +kernel⟩
def ws149 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (11489, 49081, 251), (67, 0, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk149 : PLift ((List.range' 2511 3).all (rowCheck 2511 ws149) = true) := ⟨by decide +kernel⟩
def ws150 : List (ℕ × ℕ × ℕ) := [(0, 3, 0), (23, 6577, 31), (13, 1423, 151), (7, 3, 89)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk150 : PLift ((List.range' 2514 4).all (rowCheck 2514 ws150) = true) := ⟨by decide +kernel⟩
def ws151 : List (ℕ × ℕ × ℕ) := [(0, 41221, 131), (487, 19, 7), (15733, 3, 1861), (72689, 108967, 5737), (13, 2273, 19), (7, 3, 23), (31, 0, 9739), (17, 29, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk151 : PLift ((List.range' 2518 8).all (rowCheck 2518 ws151) = true) := ⟨by decide +kernel⟩
def ws152 : List (ℕ × ℕ × ℕ) := [(0, 3, 0), (29, 1427, 71), (13, 277223, 59)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk152 : PLift ((List.range' 2526 3).all (rowCheck 2526 ws152) = true) := ⟨by decide +kernel⟩
def ws153 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (0, 17, 31), (643, 149, 7), (1009, 3, 2239)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk153 : PLift ((List.range' 2529 4).all (rowCheck 2529 ws153) = true) := ⟨by decide +kernel⟩
def ws154 : List (ℕ × ℕ × ℕ) := [(71, 1481, 0), (13, 0, 61), (7, 3, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk154 : PLift ((List.range' 2533 3).all (rowCheck 2533 ws154) = true) := ⟨by decide +kernel⟩
def ws155 : List (ℕ × ℕ × ℕ) := [(755569, 61, 0), (23, 19, 7), (1058507, 3, 29), (31, 0, 1646111)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk155 : PLift ((List.range' 2536 4).all (rowCheck 2536 ws155) = true) := ⟨by decide +kernel⟩
def ws156 : List (ℕ × ℕ × ℕ) := [(13, 0, 19), (7, 3, 0), (653, 23, 174091), (5101, 28411, 7), (57751, 3, 47486501)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk156 : PLift ((List.range' 2540 5).all (rowCheck 2540 ws156) = true) := ⟨by decide +kernel⟩
def ws157 : List (ℕ × ℕ × ℕ) := [(43, 0, 23), (13, 17, 0), (7, 3, 47)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk157 : PLift ((List.range' 2545 3).all (rowCheck 2545 ws157) = true) := ⟨by decide +kernel⟩
def ws158 : List (ℕ × ℕ × ℕ) := [(439, 0, 149), (2777, 83, 7), (53239, 3, 10889), (127, 1173281, 17), (13, 65167, 311), (7, 3, 5907607), (31, 2942881, 135781), (29, 19, 7), (107, 3, 409), (17, 0, 127), (13, 373, 19), (7, 3, 1063), (5471, 1697, 31), (59, 971, 7), (16196519, 3, 71), (47, 1373, 6263), (13, 23, 974749), (7, 3, 179801), (43, 8669, 29)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk158 : PLift ((List.range' 2548 19).all (rowCheck 2548 ws158) = true) := ⟨by decide +kernel⟩
def ws159 : List (ℕ × ℕ × ℕ) := [(0, 131, 7), (71, 3, 181), (31, 23017, 4409), (13, 3361741, 8134349), (7, 3, 167), (283, 823, 269), (17, 19, 7), (2969, 3, 379), (1439, 167, 31), (13, 9719, 19), (7, 3, 199), (0, 17, 4410691), (67, 24923, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk159 : PLift ((List.range' 2567 13).all (rowCheck 2567 ws159) = true) := ⟨by decide +kernel⟩
def ws160 : List (ℕ × ℕ × ℕ) := [(4872083, 3, 0), (23, 29, 20722577), (13, 229, 981941), (7, 3, 17), (31, 285421, 40350881), (113, 13879, 7), (197, 3, 59), (43, 47, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk160 : PLift ((List.range' 2580 8).all (rowCheck 2580 ws160) = true) := ⟨by decide +kernel⟩
def ws161 : List (ℕ × ℕ × ℕ) := [(13, 0, 541), (7, 3, 23), (5693081, 83, 31), (7243, 19, 7), (0, 3, 461), (127, 389, 47), (13, 17, 19)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk161 : PLift ((List.range' 2588 7).all (rowCheck 2588 ws161) = true) := ⟨by decide +kernel⟩
def ws162 : List (ℕ × ℕ × ℕ) := [(7, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk162 : PLift ((List.range' 2595 1).all (rowCheck 2595 ws162) = true) := ⟨by decide +kernel⟩
def ws163 : List (ℕ × ℕ × ℕ) := [(0, 61, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk163 : PLift ((List.range' 2596 1).all (rowCheck 2596 ws163) = true) := ⟨by decide +kernel⟩
def ws164 : List (ℕ × ℕ × ℕ) := [(8513, 0, 7), (5387, 3, 179), (31, 199, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk164 : PLift ((List.range' 2597 3).all (rowCheck 2597 ws164) = true) := ⟨by decide +kernel⟩
def ws165 : List (ℕ × ℕ × ℕ) := [(13, 0, 0), (7, 3, 2351), (677, 1117, 1471), (23, 23831, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk165 : PLift ((List.range' 2600 4).all (rowCheck 2600 ws165) = true) := ⟨by decide +kernel⟩
def ws166 : List (ℕ × ℕ × ℕ) := [(5591, 3, 0), (17, 117917, 31), (13, 613, 51991), (7, 3, 367), (43, 23, 109), (47, 19, 7), (557, 3, 191), (29, 0, 23)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk166 : PLift ((List.range' 2604 8).all (rowCheck 2604 ws166) = true) := ⟨by decide +kernel⟩
def ws167 : List (ℕ × ℕ × ℕ) := [(13, 0, 19), (7, 3, 225721), (31, 17176721, 2381), (181, 5569, 7), (45013, 3, 0), (233, 809, 138191)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk167 : PLift ((List.range' 2612 6).all (rowCheck 2612 ws167) = true) := ⟨by decide +kernel⟩
def ws168 : List (ℕ × ℕ × ℕ) := [(13, 754583, 0), (7, 3, 631), (641, 0, 31), (17, 17497, 7), (83, 3, 29), (109, 22123, 919), (13, 1940473, 13859), (7, 3, 7759), (306511, 17, 929), (5701, 19, 7), (1559, 3, 11471)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk168 : PLift ((List.range' 2618 11).all (rowCheck 2618 ws168) = true) := ⟨by decide +kernel⟩
def ws169 : List (ℕ × ℕ × ℕ) := [(31, 10733, 0), (13, 23, 19), (7, 3, 17), (0, 42657731, 71), (916561, 47, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk169 : PLift ((List.range' 2629 5).all (rowCheck 2629 ws169) = true) := ⟨by decide +kernel⟩
def ws170 : List (ℕ × ℕ × ℕ) := [(0, 3, 3061), (127, 0, 31), (13, 3931, 569), (7, 3, 113)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk170 : PLift ((List.range' 2634 4).all (rowCheck 2634 ws170) = true) := ⟨by decide +kernel⟩
def ws171 : List (ℕ × ℕ × ℕ) := [(71, 787, 0), (29, 0, 7), (373, 3, 90089), (1523, 2237, 127), (13, 17, 2085191)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk171 : PLift ((List.range' 2638 5).all (rowCheck 2638 ws171) = true) := ⟨by decide +kernel⟩
def ws172 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (31, 0, 59), (67, 19, 7), (19779889, 3, 1609)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk172 : PLift ((List.range' 2643 4).all (rowCheck 2643 ws172) = true) := ⟨by decide +kernel⟩
def ws173 : List (ℕ × ℕ × ℕ) := [(23, 0, 17), (13, 3671, 19), (7, 3, 89), (43, 9013, 29), (167, 0, 7), (347, 3, 44771), (17, 107377, 1151), (13, 839, 61), (7, 3, 23), (615187, 61, 29169391), (89, 613, 7), (1086203, 3, 157019), (31, 42197, 6449), (13, 1560443, 1949), (7, 3, 6062279)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk173 : PLift ((List.range' 2647 15).all (rowCheck 2647 ws173) = true) := ⟨by decide +kernel⟩
def ws174 : List (ℕ × ℕ × ℕ) := [(107, 0, 251), (83, 19, 7), (6653, 3, 27122609), (0, 29, 31), (13, 197, 19), (7, 3, 71)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk174 : PLift ((List.range' 2662 6).all (rowCheck 2662 ws174) = true) := ⟨by decide +kernel⟩
def ws175 : List (ℕ × ℕ × ℕ) := [(0, 51899, 0), (17, 227, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk175 : PLift ((List.range' 2668 2).all (rowCheck 2668 ws175) = true) := ⟨by decide +kernel⟩
def ws176 : List (ℕ × ℕ × ℕ) := [(176089, 3, 0), (43, 59, 17215217), (13, 83, 28871), (7, 3, 0), (31, 17, 719), (7246501, 31957, 7), (1307, 3, 199), (59, 2903, 23), (13, 557, 29), (7, 3, 17), (32717, 2393, 31), (5233, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk176 : PLift ((List.range' 2670 12).all (rowCheck 2670 ws176) = true) := ⟨by decide +kernel⟩
def ws177 : List (ℕ × ℕ × ℕ) := [(26599841, 3, 0), (229, 0, 127), (13, 646837, 19), (7, 3, 47), (467, 97, 2129), (13121279, 283, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk177 : PLift ((List.range' 2682 6).all (rowCheck 2682 ws177) = true) := ⟨by decide +kernel⟩
def ws178 : List (ℕ × ℕ × ℕ) := [(0, 3, 2309), (31, 6661, 0), (13, 17, 1129), (7, 3, 3361), (43, 155027, 5449), (87959, 29, 7), (227, 3, 167491), (29, 21467, 17), (13, 23, 149), (7, 3, 2030657), (4283, 199, 439), (25981, 19, 7), (41315191, 3, 5591)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk178 : PLift ((List.range' 2688 13).all (rowCheck 2688 ws178) = true) := ⟨by decide +kernel⟩
def ws179 : List (ℕ × ℕ × ℕ) := [(17, 0, 7456481), (13, 0, 19)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk179 : PLift ((List.range' 2701 2).all (rowCheck 2701 ws179) = true) := ⟨by decide +kernel⟩
def ws180 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (31, 4759, 679369), (1481, 13723, 7), (151, 3, 29), (139627, 0, 311)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk180 : PLift ((List.range' 2703 5).all (rowCheck 2703 ws180) = true) := ⟨by decide +kernel⟩
def ws181 : List (ℕ × ℕ × ℕ) := [(13, 269, 0), (7, 3, 599)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk181 : PLift ((List.range' 2708 2).all (rowCheck 2708 ws181) = true) := ⟨by decide +kernel⟩
def ws182 : List (ℕ × ℕ × ℕ) := [(0, 0, 31)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk182 : PLift ((List.range' 2710 1).all (rowCheck 2710 ws182) = true) := ⟨by decide +kernel⟩
def ws183 : List (ℕ × ℕ × ℕ) := [(67, 0, 7), (0, 3, 251), (23, 83, 31799), (13, 571, 61), (7, 3, 29569), (641, 61, 109), (17, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk183 : PLift ((List.range' 2711 7).all (rowCheck 2711 ws183) = true) := ⟨by decide +kernel⟩
def ws184 : List (ℕ × ℕ × ℕ) := [(0, 3, 2389), (31, 0, 2671)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk184 : PLift ((List.range' 2718 2).all (rowCheck 2718 ws184) = true) := ⟨by decide +kernel⟩
def ws185 : List (ℕ × ℕ × ℕ) := [(13, 0, 19), (7, 3, 23), (0, 17, 987029), (29, 903451, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk185 : PLift ((List.range' 2720 4).all (rowCheck 2720 ws185) = true) := ⟨by decide +kernel⟩
def ws186 : List (ℕ × ℕ × ℕ) := [(0, 3, 5279), (2857199, 47, 31), (13, 0, 1439), (7, 3, 17), (293, 439, 1021), (880423, 59, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk186 : PLift ((List.range' 2724 6).all (rowCheck 2724 ws186) = true) := ⟨by decide +kernel⟩
def ws187 : List (ℕ × ℕ × ℕ) := [(0, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk187 : PLift ((List.range' 2730 1).all (rowCheck 2730 ws187) = true) := ⟨by decide +kernel⟩
def ws188 : List (ℕ × ℕ × ℕ) := [(109, 0, 47), (13, 157543, 11161), (7, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk188 : PLift ((List.range' 2731 3).all (rowCheck 2731 ws188) = true) := ⟨by decide +kernel⟩
def ws189 : List (ℕ × ℕ × ℕ) := [(31, 0, 29), (23, 19, 7), (77999, 3, 1257251), (33377, 0, 71), (13, 17, 19), (7, 3, 300719), (157, 23, 31), (2058703, 109, 7), (947, 3, 81649), (71, 2579, 17), (13, 373, 4919), (7, 3, 21503)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk189 : PLift ((List.range' 2734 12).all (rowCheck 2734 ws189) = true) := ⟨by decide +kernel⟩
def ws190 : List (ℕ × ℕ × ℕ) := [(6791, 907549, 0), (47, 0, 7), (563, 3, 181), (17, 29, 113), (13, 311, 7159), (7, 3, 21089)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk190 : PLift ((List.range' 2746 6).all (rowCheck 2746 ws190) = true) := ⟨by decide +kernel⟩
def ws191 : List (ℕ × ℕ × ℕ) := [(1319, 0, 401), (337, 19, 7), (4001, 3, 6091), (43, 7995073, 31), (13, 21407, 19), (7, 3, 1831), (7877, 179, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk191 : PLift ((List.range' 2752 7).all (rowCheck 2752 ws191) = true) := ⟨by decide +kernel⟩
def ws192 : List (ℕ × ℕ × ℕ) := [(0, 613, 7), (10358893, 3, 59), (127, 0, 4057), (13, 23, 29), (7, 3, 193031), (31, 197, 359), (17, 11981, 7), (587, 3, 1181), (439, 653, 127), (13, 401, 59141), (7, 3, 881), (10064237, 17, 31), (15919, 19, 7), (295199, 3, 71), (251, 5287517, 4759), (13, 2114197, 19), (7, 3, 17), (43, 61, 179), (67, 29, 7), (71, 3, 131), (23, 2381, 897263)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk192 : PLift ((List.range' 2759 21).all (rowCheck 2759 ws192) = true) := ⟨by decide +kernel⟩
def ws193 : List (ℕ × ℕ × ℕ) := [(13, 0, 0), (7, 3, 89)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk193 : PLift ((List.range' 2780 2).all (rowCheck 2780 ws193) = true) := ⟨by decide +kernel⟩
def ws194 : List (ℕ × ℕ × ℕ) := [(197, 97, 0), (1123, 541, 7), (1009, 3, 270689), (1699, 129229, 31), (13, 17, 3121), (7, 3, 23), (997, 712447, 0), (89, 19, 7), (425197, 3, 29), (23671, 47207, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk194 : PLift ((List.range' 2782 10).all (rowCheck 2782 ws194) = true) := ⟨by decide +kernel⟩
def ws195 : List (ℕ × ℕ × ℕ) := [(13, 0, 19), (7, 3, 157951), (31, 7219, 51659), (181, 83, 7), (1723, 3, 7584041), (17, 199, 2663), (13, 161611, 1109), (7, 3, 0), (68449, 5323, 31), (23, 28607, 7), (2441, 3, 3001), (127, 457607, 8081)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk195 : PLift ((List.range' 2792 12).all (rowCheck 2792 ws195) = true) := ⟨by decide +kernel⟩
def ws196 : List (ℕ × ℕ × ℕ) := [(13, 35153, 0), (7, 3, 11759287)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk196 : PLift ((List.range' 2804 2).all (rowCheck 2804 ws196) = true) := ⟨by decide +kernel⟩
def ws197 : List (ℕ × ℕ × ℕ) := [(0, 23, 0), (29, 19, 7), (5279, 3, 1699), (31, 96179, 23), (13, 229, 19)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk197 : PLift ((List.range' 2806 5).all (rowCheck 2806 ws197) = true) := ⟨by decide +kernel⟩
def ws198 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (641, 0, 251), (17, 261271, 7), (3067, 3, 206039)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk198 : PLift ((List.range' 2811 4).all (rowCheck 2811 ws198) = true) := ⟨by decide +kernel⟩
def ws199 : List (ℕ × ℕ × ℕ) := [(1301, 0, 31), (13, 28289, 151), (7, 3, 233), (43, 17, 29), (3061, 809, 7), (41679721, 3, 839), (107, 3593, 46320649), (13, 3547, 739), (7, 3, 17), (31, 1151, 109), (131, 19, 7), (373, 3, 16187959), (83, 131, 334561), (13, 23, 19), (7, 3, 593)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk199 : PLift ((List.range' 2815 15).all (rowCheck 2815 ws199) = true) := ⟨by decide +kernel⟩
def ws200 : List (ℕ × ℕ × ℕ) := [(0, 0, 31)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk200 : PLift ((List.range' 2830 1).all (rowCheck 2830 ws200) = true) := ⟨by decide +kernel⟩
def ws201 : List (ℕ × ℕ × ℕ) := [(0, 3361, 7), (34213, 3, 1759), (89, 29, 1452433), (13, 17, 61), (7, 3, 2831377)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk201 : PLift ((List.range' 2831 5).all (rowCheck 2831 ws201) = true) := ⟨by decide +kernel⟩
def ws202 : List (ℕ × ℕ × ℕ) := [(0, 61, 0), (160723, 41189, 7), (29683, 3, 3061), (31, 1487, 17)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk202 : PLift ((List.range' 2836 4).all (rowCheck 2836 ws202) = true) := ⟨by decide +kernel⟩
def ws203 : List (ℕ × ℕ × ℕ) := [(13, 0, 269), (7, 3, 0), (359, 8077183, 71), (67, 19, 7), (191, 3, 149), (17, 59, 31), (13, 563, 19), (7, 3, 313), (71, 41999, 9644891), (233, 109, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk203 : PLift ((List.range' 2840 10).all (rowCheck 2840 ws203) = true) := ⟨by decide +kernel⟩
def ws204 : List (ℕ × ℕ × ℕ) := [(0, 3, 1709), (59, 0, 127)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk204 : PLift ((List.range' 2850 2).all (rowCheck 2850 ws204) = true) := ⟨by decide +kernel⟩
def ws205 : List (ℕ × ℕ × ℕ) := [(13, 263, 0), (7, 3, 23), (31, 124979, 0), (1721, 1682287, 7), (151, 3, 6329)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk205 : PLift ((List.range' 2852 5).all (rowCheck 2852 ws205) = true) := ⟨by decide +kernel⟩
def ws206 : List (ℕ × ℕ × ℕ) := [(0, 1279, 1806017), (13, 0, 4538561), (7, 3, 457), (43, 37747, 31), (17, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk206 : PLift ((List.range' 2857 5).all (rowCheck 2857 ws206) = true) := ⟨by decide +kernel⟩
def ws207 : List (ℕ × ℕ × ℕ) := [(0, 3, 251), (29, 47, 0), (13, 1741, 19), (7, 3, 5639), (31231427, 17, 431), (23, 467, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk207 : PLift ((List.range' 2862 6).all (rowCheck 2862 ws207) = true) := ⟨by decide +kernel⟩
def ws208 : List (ℕ × ℕ × ℕ) := [(83, 3, 0), (31, 1559, 47), (13, 44029, 0), (7, 3, 17), (14243, 23, 558251), (251, 1039, 7), (107, 3, 29), (149, 1289, 23)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk208 : PLift ((List.range' 2868 8).all (rowCheck 2868 ws208) = true) := ⟨by decide +kernel⟩
def ws209 : List (ℕ × ℕ × ℕ) := [(13, 0, 59), (7, 3, 71), (0, 97, 419), (379, 19, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk209 : PLift ((List.range' 2876 4).all (rowCheck 2876 ws209) = true) := ⟨by decide +kernel⟩
def ws210 : List (ℕ × ℕ × ℕ) := [(197, 3, 0), (43, 13151, 0), (13, 17, 19), (7, 3, 33863), (31, 2521, 8171), (47, 3023, 7)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk210 : PLift ((List.range' 2880 6).all (rowCheck 2880 ws210) = true) := ⟨by decide +kernel⟩
def ws211 : List (ℕ × ℕ × ℕ) := [(0, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk211 : PLift ((List.range' 2886 1).all (rowCheck 2886 ws211) = true) := ⟨by decide +kernel⟩
def ws212 : List (ℕ × ℕ × ℕ) := [(127, 0, 17), (13, 56891, 25819), (7, 3, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk212 : PLift ((List.range' 2887 3).all (rowCheck 2887 ws212) = true) := ⟨by decide +kernel⟩
def ws213 : List (ℕ × ℕ × ℕ) := [(49147963, 0, 31), (29, 28176913, 7), (0, 3, 30636469)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk213 : PLift ((List.range' 2890 3).all (rowCheck 2890 ws213) = true) := ⟨by decide +kernel⟩
def ws214 : List (ℕ × ℕ × ℕ) := [(17, 0, 127), (13, 23, 61), (7, 3, 191), (157, 61, 0), (881, 19, 7), (809, 3, 45017389), (31, 1108603, 2039)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk214 : PLift ((List.range' 2893 7).all (rowCheck 2893 ws214) = true) := ⟨by decide +kernel⟩
def ws215 : List (ℕ × ℕ × ℕ) := [(13, 0, 19), (7, 3, 1447), (43, 1327, 29), (401, 59, 7), (0, 3, 18371), (12923, 311, 31)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk215 : PLift ((List.range' 2900 6).all (rowCheck 2900 ws215) = true) := ⟨by decide +kernel⟩
def ws216 : List (ℕ × ℕ × ℕ) := [(13, 479, 0)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def chk216 : PLift ((List.range' 2906 1).all (rowCheck 2906 ws216) = true) := ⟨by decide +kernel⟩

theorem not_prime_range (n : ℕ) (hn1 : 1757 < n) (hn2 : n ≤ 2906) (d : ℕ)
    (hd : d = 3 ∨ d = 7 ∨ d = 9) : ¬ (Nv n d).Prime := by
  by_cases h_0_216 : n < 2310
  ·
    by_cases h_0_108 : n < 2065
    ·
      by_cases h_0_54 : n < 1912
      ·
        by_cases h_0_27 : n < 1849
        ·
          by_cases h_0_13 : n < 1807
          ·
            by_cases h_0_6 : n < 1789
            ·
              by_cases h_0_3 : n < 1779
              ·
                by_cases h_0_1 : n < 1773
                ·
                  exact chunk_sound 1758 15 ws0 chk0.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1773 6 ws1 chk1.down n d (by omega) (by omega) hd
              ·
                by_cases h_2_3 : n < 1783
                ·
                  exact chunk_sound 1779 4 ws2 chk2.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1783 6 ws3 chk3.down n d (by omega) (by omega) hd
            ·
              by_cases h_4_6 : n < 1800
              ·
                by_cases h_4_5 : n < 1794
                ·
                  exact chunk_sound 1789 5 ws4 chk4.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1794 6 ws5 chk5.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 1800 7 ws6 chk6.down n d (by omega) (by omega) hd
          ·
            by_cases h_7_13 : n < 1830
            ·
              by_cases h_7_10 : n < 1824
              ·
                by_cases h_7_8 : n < 1818
                ·
                  exact chunk_sound 1807 11 ws7 chk7.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1818 6 ws8 chk8.down n d (by omega) (by omega) hd
              ·
                by_cases h_9_10 : n < 1828
                ·
                  exact chunk_sound 1824 4 ws9 chk9.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1828 2 ws10 chk10.down n d (by omega) (by omega) hd
            ·
              by_cases h_11_13 : n < 1846
              ·
                by_cases h_11_12 : n < 1839
                ·
                  exact chunk_sound 1830 9 ws11 chk11.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1839 7 ws12 chk12.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 1846 3 ws13 chk13.down n d (by omega) (by omega) hd
        ·
          by_cases h_14_27 : n < 1879
          ·
            by_cases h_14_20 : n < 1864
            ·
              by_cases h_14_17 : n < 1855
              ·
                by_cases h_14_15 : n < 1851
                ·
                  exact chunk_sound 1849 2 ws14 chk14.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1851 4 ws15 chk15.down n d (by omega) (by omega) hd
              ·
                by_cases h_16_17 : n < 1861
                ·
                  exact chunk_sound 1855 6 ws16 chk16.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1861 3 ws17 chk17.down n d (by omega) (by omega) hd
            ·
              by_cases h_18_20 : n < 1878
              ·
                by_cases h_18_19 : n < 1872
                ·
                  exact chunk_sound 1864 8 ws18 chk18.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1872 6 ws19 chk19.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 1878 1 ws20 chk20.down n d (by omega) (by omega) hd
          ·
            by_cases h_21_27 : n < 1905
            ·
              by_cases h_21_24 : n < 1891
              ·
                by_cases h_21_22 : n < 1885
                ·
                  exact chunk_sound 1879 6 ws21 chk21.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1885 6 ws22 chk22.down n d (by omega) (by omega) hd
              ·
                by_cases h_23_24 : n < 1896
                ·
                  exact chunk_sound 1891 5 ws23 chk23.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1896 9 ws24 chk24.down n d (by omega) (by omega) hd
            ·
              by_cases h_25_27 : n < 1908
              ·
                by_cases h_25_26 : n < 1906
                ·
                  exact chunk_sound 1905 1 ws25 chk25.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1906 2 ws26 chk26.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 1908 4 ws27 chk27.down n d (by omega) (by omega) hd
      ·
        by_cases h_28_54 : n < 1992
        ·
          by_cases h_28_41 : n < 1958
          ·
            by_cases h_28_34 : n < 1935
            ·
              by_cases h_28_31 : n < 1927
              ·
                by_cases h_28_29 : n < 1921
                ·
                  exact chunk_sound 1912 9 ws28 chk28.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1921 6 ws29 chk29.down n d (by omega) (by omega) hd
              ·
                by_cases h_30_31 : n < 1933
                ·
                  exact chunk_sound 1927 6 ws30 chk30.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1933 2 ws31 chk31.down n d (by omega) (by omega) hd
            ·
              by_cases h_32_34 : n < 1954
              ·
                by_cases h_32_33 : n < 1942
                ·
                  exact chunk_sound 1935 7 ws32 chk32.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1942 12 ws33 chk33.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 1954 4 ws34 chk34.down n d (by omega) (by omega) hd
          ·
            by_cases h_35_41 : n < 1980
            ·
              by_cases h_35_38 : n < 1974
              ·
                by_cases h_35_36 : n < 1967
                ·
                  exact chunk_sound 1958 9 ws35 chk35.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1967 7 ws36 chk36.down n d (by omega) (by omega) hd
              ·
                by_cases h_37_38 : n < 1976
                ·
                  exact chunk_sound 1974 2 ws37 chk37.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1976 4 ws38 chk38.down n d (by omega) (by omega) hd
            ·
              by_cases h_39_41 : n < 1990
              ·
                by_cases h_39_40 : n < 1986
                ·
                  exact chunk_sound 1980 6 ws39 chk39.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 1986 4 ws40 chk40.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 1990 2 ws41 chk41.down n d (by omega) (by omega) hd
        ·
          by_cases h_42_54 : n < 2031
          ·
            by_cases h_42_48 : n < 2016
            ·
              by_cases h_42_45 : n < 2008
              ·
                by_cases h_42_43 : n < 2001
                ·
                  exact chunk_sound 1992 9 ws42 chk42.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2001 7 ws43 chk43.down n d (by omega) (by omega) hd
              ·
                by_cases h_44_45 : n < 2014
                ·
                  exact chunk_sound 2008 6 ws44 chk44.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2014 2 ws45 chk45.down n d (by omega) (by omega) hd
            ·
              by_cases h_46_48 : n < 2030
              ·
                by_cases h_46_47 : n < 2023
                ·
                  exact chunk_sound 2016 7 ws46 chk46.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2023 7 ws47 chk47.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2030 1 ws48 chk48.down n d (by omega) (by omega) hd
          ·
            by_cases h_49_54 : n < 2053
            ·
              by_cases h_49_51 : n < 2047
              ·
                by_cases h_49_50 : n < 2038
                ·
                  exact chunk_sound 2031 7 ws49 chk49.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2038 9 ws50 chk50.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2047 6 ws51 chk51.down n d (by omega) (by omega) hd
            ·
              by_cases h_52_54 : n < 2062
              ·
                by_cases h_52_53 : n < 2059
                ·
                  exact chunk_sound 2053 6 ws52 chk52.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2059 3 ws53 chk53.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2062 3 ws54 chk54.down n d (by omega) (by omega) hd
    ·
      by_cases h_55_108 : n < 2182
      ·
        by_cases h_55_81 : n < 2137
        ·
          by_cases h_55_68 : n < 2098
          ·
            by_cases h_55_61 : n < 2088
            ·
              by_cases h_55_58 : n < 2072
              ·
                by_cases h_55_56 : n < 2070
                ·
                  exact chunk_sound 2065 5 ws55 chk55.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2070 2 ws56 chk56.down n d (by omega) (by omega) hd
              ·
                by_cases h_57_58 : n < 2075
                ·
                  exact chunk_sound 2072 3 ws57 chk57.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2075 13 ws58 chk58.down n d (by omega) (by omega) hd
            ·
              by_cases h_59_61 : n < 2095
              ·
                by_cases h_59_60 : n < 2092
                ·
                  exact chunk_sound 2088 4 ws59 chk59.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2092 3 ws60 chk60.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2095 3 ws61 chk61.down n d (by omega) (by omega) hd
          ·
            by_cases h_62_68 : n < 2129
            ·
              by_cases h_62_65 : n < 2117
              ·
                by_cases h_62_63 : n < 2100
                ·
                  exact chunk_sound 2098 2 ws62 chk62.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2100 17 ws63 chk63.down n d (by omega) (by omega) hd
              ·
                by_cases h_64_65 : n < 2119
                ·
                  exact chunk_sound 2117 2 ws64 chk64.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2119 10 ws65 chk65.down n d (by omega) (by omega) hd
            ·
              by_cases h_66_68 : n < 2136
              ·
                by_cases h_66_67 : n < 2134
                ·
                  exact chunk_sound 2129 5 ws66 chk66.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2134 2 ws67 chk67.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2136 1 ws68 chk68.down n d (by omega) (by omega) hd
        ·
          by_cases h_69_81 : n < 2160
          ·
            by_cases h_69_75 : n < 2154
            ·
              by_cases h_69_72 : n < 2150
              ·
                by_cases h_69_70 : n < 2140
                ·
                  exact chunk_sound 2137 3 ws69 chk69.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2140 10 ws70 chk70.down n d (by omega) (by omega) hd
              ·
                by_cases h_71_72 : n < 2152
                ·
                  exact chunk_sound 2150 2 ws71 chk71.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2152 2 ws72 chk72.down n d (by omega) (by omega) hd
            ·
              by_cases h_73_75 : n < 2158
              ·
                by_cases h_73_74 : n < 2156
                ·
                  exact chunk_sound 2154 2 ws73 chk73.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2156 2 ws74 chk74.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2158 2 ws75 chk75.down n d (by omega) (by omega) hd
          ·
            by_cases h_76_81 : n < 2173
            ·
              by_cases h_76_78 : n < 2166
              ·
                by_cases h_76_77 : n < 2161
                ·
                  exact chunk_sound 2160 1 ws76 chk76.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2161 5 ws77 chk77.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2166 7 ws78 chk78.down n d (by omega) (by omega) hd
            ·
              by_cases h_79_81 : n < 2178
              ·
                by_cases h_79_80 : n < 2175
                ·
                  exact chunk_sound 2173 2 ws79 chk79.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2175 3 ws80 chk80.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2178 4 ws81 chk81.down n d (by omega) (by omega) hd
      ·
        by_cases h_82_108 : n < 2246
        ·
          by_cases h_82_95 : n < 2216
          ·
            by_cases h_82_88 : n < 2197
            ·
              by_cases h_82_85 : n < 2190
              ·
                by_cases h_82_83 : n < 2186
                ·
                  exact chunk_sound 2182 4 ws82 chk82.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2186 4 ws83 chk83.down n d (by omega) (by omega) hd
              ·
                by_cases h_84_85 : n < 2192
                ·
                  exact chunk_sound 2190 2 ws84 chk84.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2192 5 ws85 chk85.down n d (by omega) (by omega) hd
            ·
              by_cases h_86_88 : n < 2206
              ·
                by_cases h_86_87 : n < 2202
                ·
                  exact chunk_sound 2197 5 ws86 chk86.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2202 4 ws87 chk87.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2206 10 ws88 chk88.down n d (by omega) (by omega) hd
          ·
            by_cases h_89_95 : n < 2235
            ·
              by_cases h_89_92 : n < 2228
              ·
                by_cases h_89_90 : n < 2220
                ·
                  exact chunk_sound 2216 4 ws89 chk89.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2220 8 ws90 chk90.down n d (by omega) (by omega) hd
              ·
                by_cases h_91_92 : n < 2230
                ·
                  exact chunk_sound 2228 2 ws91 chk91.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2230 5 ws92 chk92.down n d (by omega) (by omega) hd
            ·
              by_cases h_93_95 : n < 2240
              ·
                by_cases h_93_94 : n < 2237
                ·
                  exact chunk_sound 2235 2 ws93 chk93.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2237 3 ws94 chk94.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2240 6 ws95 chk95.down n d (by omega) (by omega) hd
        ·
          by_cases h_96_108 : n < 2279
          ·
            by_cases h_96_102 : n < 2267
            ·
              by_cases h_96_99 : n < 2262
              ·
                by_cases h_96_97 : n < 2260
                ·
                  exact chunk_sound 2246 14 ws96 chk96.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2260 2 ws97 chk97.down n d (by omega) (by omega) hd
              ·
                by_cases h_98_99 : n < 2266
                ·
                  exact chunk_sound 2262 4 ws98 chk98.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2266 1 ws99 chk99.down n d (by omega) (by omega) hd
            ·
              by_cases h_100_102 : n < 2276
              ·
                by_cases h_100_101 : n < 2272
                ·
                  exact chunk_sound 2267 5 ws100 chk100.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2272 4 ws101 chk101.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2276 3 ws102 chk102.down n d (by omega) (by omega) hd
          ·
            by_cases h_103_108 : n < 2293
            ·
              by_cases h_103_105 : n < 2289
              ·
                by_cases h_103_104 : n < 2287
                ·
                  exact chunk_sound 2279 8 ws103 chk103.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2287 2 ws104 chk104.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2289 4 ws105 chk105.down n d (by omega) (by omega) hd
            ·
              by_cases h_106_108 : n < 2304
              ·
                by_cases h_106_107 : n < 2299
                ·
                  exact chunk_sound 2293 6 ws106 chk106.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2299 5 ws107 chk107.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2304 6 ws108 chk108.down n d (by omega) (by omega) hd
  ·
    by_cases h_109_216 : n < 2596
    ·
      by_cases h_109_162 : n < 2427
      ·
        by_cases h_109_135 : n < 2368
        ·
          by_cases h_109_122 : n < 2335
          ·
            by_cases h_109_115 : n < 2326
            ·
              by_cases h_109_112 : n < 2321
              ·
                by_cases h_109_110 : n < 2313
                ·
                  exact chunk_sound 2310 3 ws109 chk109.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2313 8 ws110 chk110.down n d (by omega) (by omega) hd
              ·
                by_cases h_111_112 : n < 2324
                ·
                  exact chunk_sound 2321 3 ws111 chk111.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2324 2 ws112 chk112.down n d (by omega) (by omega) hd
            ·
              by_cases h_113_115 : n < 2333
              ·
                by_cases h_113_114 : n < 2327
                ·
                  exact chunk_sound 2326 1 ws113 chk113.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2327 6 ws114 chk114.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2333 2 ws115 chk115.down n d (by omega) (by omega) hd
          ·
            by_cases h_116_122 : n < 2356
            ·
              by_cases h_116_119 : n < 2347
              ·
                by_cases h_116_117 : n < 2340
                ·
                  exact chunk_sound 2335 5 ws116 chk116.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2340 7 ws117 chk117.down n d (by omega) (by omega) hd
              ·
                by_cases h_118_119 : n < 2353
                ·
                  exact chunk_sound 2347 6 ws118 chk118.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2353 3 ws119 chk119.down n d (by omega) (by omega) hd
            ·
              by_cases h_120_122 : n < 2364
              ·
                by_cases h_120_121 : n < 2361
                ·
                  exact chunk_sound 2356 5 ws120 chk120.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2361 3 ws121 chk121.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2364 4 ws122 chk122.down n d (by omega) (by omega) hd
        ·
          by_cases h_123_135 : n < 2399
          ·
            by_cases h_123_129 : n < 2382
            ·
              by_cases h_123_126 : n < 2372
              ·
                by_cases h_123_124 : n < 2371
                ·
                  exact chunk_sound 2368 3 ws123 chk123.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2371 1 ws124 chk124.down n d (by omega) (by omega) hd
              ·
                by_cases h_125_126 : n < 2377
                ·
                  exact chunk_sound 2372 5 ws125 chk125.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2377 5 ws126 chk126.down n d (by omega) (by omega) hd
            ·
              by_cases h_127_129 : n < 2392
              ·
                by_cases h_127_128 : n < 2386
                ·
                  exact chunk_sound 2382 4 ws127 chk127.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2386 6 ws128 chk128.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2392 7 ws129 chk129.down n d (by omega) (by omega) hd
          ·
            by_cases h_130_135 : n < 2412
            ·
              by_cases h_130_132 : n < 2408
              ·
                by_cases h_130_131 : n < 2404
                ·
                  exact chunk_sound 2399 5 ws130 chk130.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2404 4 ws131 chk131.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2408 4 ws132 chk132.down n d (by omega) (by omega) hd
            ·
              by_cases h_133_135 : n < 2422
              ·
                by_cases h_133_134 : n < 2418
                ·
                  exact chunk_sound 2412 6 ws133 chk133.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2418 4 ws134 chk134.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2422 5 ws135 chk135.down n d (by omega) (by omega) hd
      ·
        by_cases h_136_162 : n < 2514
        ·
          by_cases h_136_149 : n < 2490
          ·
            by_cases h_136_142 : n < 2461
            ·
              by_cases h_136_139 : n < 2446
              ·
                by_cases h_136_137 : n < 2437
                ·
                  exact chunk_sound 2427 10 ws136 chk136.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2437 9 ws137 chk137.down n d (by omega) (by omega) hd
              ·
                by_cases h_138_139 : n < 2449
                ·
                  exact chunk_sound 2446 3 ws138 chk138.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2449 12 ws139 chk139.down n d (by omega) (by omega) hd
            ·
              by_cases h_140_142 : n < 2478
              ·
                by_cases h_140_141 : n < 2466
                ·
                  exact chunk_sound 2461 5 ws140 chk140.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2466 12 ws141 chk141.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2478 12 ws142 chk142.down n d (by omega) (by omega) hd
          ·
            by_cases h_143_149 : n < 2500
            ·
              by_cases h_143_146 : n < 2493
              ·
                by_cases h_143_144 : n < 2491
                ·
                  exact chunk_sound 2490 1 ws143 chk143.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2491 2 ws144 chk144.down n d (by omega) (by omega) hd
              ·
                by_cases h_145_146 : n < 2496
                ·
                  exact chunk_sound 2493 3 ws145 chk145.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2496 4 ws146 chk146.down n d (by omega) (by omega) hd
            ·
              by_cases h_147_149 : n < 2511
              ·
                by_cases h_147_148 : n < 2506
                ·
                  exact chunk_sound 2500 6 ws147 chk147.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2506 5 ws148 chk148.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2511 3 ws149 chk149.down n d (by omega) (by omega) hd
        ·
          by_cases h_150_162 : n < 2545
          ·
            by_cases h_150_156 : n < 2533
            ·
              by_cases h_150_153 : n < 2526
              ·
                by_cases h_150_151 : n < 2518
                ·
                  exact chunk_sound 2514 4 ws150 chk150.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2518 8 ws151 chk151.down n d (by omega) (by omega) hd
              ·
                by_cases h_152_153 : n < 2529
                ·
                  exact chunk_sound 2526 3 ws152 chk152.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2529 4 ws153 chk153.down n d (by omega) (by omega) hd
            ·
              by_cases h_154_156 : n < 2540
              ·
                by_cases h_154_155 : n < 2536
                ·
                  exact chunk_sound 2533 3 ws154 chk154.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2536 4 ws155 chk155.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2540 5 ws156 chk156.down n d (by omega) (by omega) hd
          ·
            by_cases h_157_162 : n < 2580
            ·
              by_cases h_157_159 : n < 2567
              ·
                by_cases h_157_158 : n < 2548
                ·
                  exact chunk_sound 2545 3 ws157 chk157.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2548 19 ws158 chk158.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2567 13 ws159 chk159.down n d (by omega) (by omega) hd
            ·
              by_cases h_160_162 : n < 2595
              ·
                by_cases h_160_161 : n < 2588
                ·
                  exact chunk_sound 2580 8 ws160 chk160.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2588 7 ws161 chk161.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2595 1 ws162 chk162.down n d (by omega) (by omega) hd
    ·
      by_cases h_163_216 : n < 2746
      ·
        by_cases h_163_189 : n < 2682
        ·
          by_cases h_163_176 : n < 2634
          ·
            by_cases h_163_169 : n < 2612
            ·
              by_cases h_163_166 : n < 2600
              ·
                by_cases h_163_164 : n < 2597
                ·
                  exact chunk_sound 2596 1 ws163 chk163.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2597 3 ws164 chk164.down n d (by omega) (by omega) hd
              ·
                by_cases h_165_166 : n < 2604
                ·
                  exact chunk_sound 2600 4 ws165 chk165.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2604 8 ws166 chk166.down n d (by omega) (by omega) hd
            ·
              by_cases h_167_169 : n < 2629
              ·
                by_cases h_167_168 : n < 2618
                ·
                  exact chunk_sound 2612 6 ws167 chk167.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2618 11 ws168 chk168.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2629 5 ws169 chk169.down n d (by omega) (by omega) hd
          ·
            by_cases h_170_176 : n < 2662
            ·
              by_cases h_170_173 : n < 2643
              ·
                by_cases h_170_171 : n < 2638
                ·
                  exact chunk_sound 2634 4 ws170 chk170.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2638 5 ws171 chk171.down n d (by omega) (by omega) hd
              ·
                by_cases h_172_173 : n < 2647
                ·
                  exact chunk_sound 2643 4 ws172 chk172.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2647 15 ws173 chk173.down n d (by omega) (by omega) hd
            ·
              by_cases h_174_176 : n < 2670
              ·
                by_cases h_174_175 : n < 2668
                ·
                  exact chunk_sound 2662 6 ws174 chk174.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2668 2 ws175 chk175.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2670 12 ws176 chk176.down n d (by omega) (by omega) hd
        ·
          by_cases h_177_189 : n < 2718
          ·
            by_cases h_177_183 : n < 2708
            ·
              by_cases h_177_180 : n < 2701
              ·
                by_cases h_177_178 : n < 2688
                ·
                  exact chunk_sound 2682 6 ws177 chk177.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2688 13 ws178 chk178.down n d (by omega) (by omega) hd
              ·
                by_cases h_179_180 : n < 2703
                ·
                  exact chunk_sound 2701 2 ws179 chk179.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2703 5 ws180 chk180.down n d (by omega) (by omega) hd
            ·
              by_cases h_181_183 : n < 2711
              ·
                by_cases h_181_182 : n < 2710
                ·
                  exact chunk_sound 2708 2 ws181 chk181.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2710 1 ws182 chk182.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2711 7 ws183 chk183.down n d (by omega) (by omega) hd
          ·
            by_cases h_184_189 : n < 2730
            ·
              by_cases h_184_186 : n < 2724
              ·
                by_cases h_184_185 : n < 2720
                ·
                  exact chunk_sound 2718 2 ws184 chk184.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2720 4 ws185 chk185.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2724 6 ws186 chk186.down n d (by omega) (by omega) hd
            ·
              by_cases h_187_189 : n < 2734
              ·
                by_cases h_187_188 : n < 2731
                ·
                  exact chunk_sound 2730 1 ws187 chk187.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2731 3 ws188 chk188.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2734 12 ws189 chk189.down n d (by omega) (by omega) hd
      ·
        by_cases h_190_216 : n < 2850
        ·
          by_cases h_190_203 : n < 2806
          ·
            by_cases h_190_196 : n < 2782
            ·
              by_cases h_190_193 : n < 2759
              ·
                by_cases h_190_191 : n < 2752
                ·
                  exact chunk_sound 2746 6 ws190 chk190.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2752 7 ws191 chk191.down n d (by omega) (by omega) hd
              ·
                by_cases h_192_193 : n < 2780
                ·
                  exact chunk_sound 2759 21 ws192 chk192.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2780 2 ws193 chk193.down n d (by omega) (by omega) hd
            ·
              by_cases h_194_196 : n < 2804
              ·
                by_cases h_194_195 : n < 2792
                ·
                  exact chunk_sound 2782 10 ws194 chk194.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2792 12 ws195 chk195.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2804 2 ws196 chk196.down n d (by omega) (by omega) hd
          ·
            by_cases h_197_203 : n < 2831
            ·
              by_cases h_197_200 : n < 2815
              ·
                by_cases h_197_198 : n < 2811
                ·
                  exact chunk_sound 2806 5 ws197 chk197.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2811 4 ws198 chk198.down n d (by omega) (by omega) hd
              ·
                by_cases h_199_200 : n < 2830
                ·
                  exact chunk_sound 2815 15 ws199 chk199.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2830 1 ws200 chk200.down n d (by omega) (by omega) hd
            ·
              by_cases h_201_203 : n < 2840
              ·
                by_cases h_201_202 : n < 2836
                ·
                  exact chunk_sound 2831 5 ws201 chk201.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2836 4 ws202 chk202.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2840 10 ws203 chk203.down n d (by omega) (by omega) hd
        ·
          by_cases h_204_216 : n < 2886
          ·
            by_cases h_204_210 : n < 2868
            ·
              by_cases h_204_207 : n < 2857
              ·
                by_cases h_204_205 : n < 2852
                ·
                  exact chunk_sound 2850 2 ws204 chk204.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2852 5 ws205 chk205.down n d (by omega) (by omega) hd
              ·
                by_cases h_206_207 : n < 2862
                ·
                  exact chunk_sound 2857 5 ws206 chk206.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2862 6 ws207 chk207.down n d (by omega) (by omega) hd
            ·
              by_cases h_208_210 : n < 2880
              ·
                by_cases h_208_209 : n < 2876
                ·
                  exact chunk_sound 2868 8 ws208 chk208.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2876 4 ws209 chk209.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2880 6 ws210 chk210.down n d (by omega) (by omega) hd
          ·
            by_cases h_211_216 : n < 2893
            ·
              by_cases h_211_213 : n < 2890
              ·
                by_cases h_211_212 : n < 2887
                ·
                  exact chunk_sound 2886 1 ws211 chk211.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2887 3 ws212 chk212.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2890 3 ws213 chk213.down n d (by omega) (by omega) hd
            ·
              by_cases h_214_216 : n < 2906
              ·
                by_cases h_214_215 : n < 2900
                ·
                  exact chunk_sound 2893 7 ws214 chk214.down n d (by omega) (by omega) hd
                ·
                  exact chunk_sound 2900 6 ws215 chk215.down n d (by omega) (by omega) hd
              ·
                exact chunk_sound 2906 1 ws216 chk216.down n d (by omega) (by omega) hd

end A241100C

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro n hn1 hn2 d hd hp
  exfalso
  have hS : (∑ j ∈ Finset.range (n - 1), 10 ^ j) = (10 ^ (n - 1) - 1) / 9 := by
    have := A241100P.geom (n - 1)
    omega
  rw [hS] at hp
  exact A241100C.not_prime_range n hn1 hn2 d hd hp
