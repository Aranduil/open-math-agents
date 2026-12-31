import OMAReductions.R_oeis_a375204_R3
import Mathlib

/-!
Reflection and descent reductions for oeis-a375204.R3.H2.

Reuses the six_residues (reflect_three, rotate_five) argument from
oeis-a375204.R3 and the conic-cover, Davenport-Cassels descent, and
mod-7/mod-21 reflection-cascade lemmas from oeis-a375204.R3.H1.R1, then
applies new denominator-5, 7, 11, 13, and 17 reflections valid on the full
region n < 12 * h^2 together with the p ≡ 3 (mod 4) divisibility descent
and finite tables covering all m ≤ 753 and all 49 * m exceptions.
-/
namespace OMA.R_oeis_a375204_R3_H2_R1

open OMA.S_oeis_a375204

private def Rep (n x : ℕ) : Prop := ∃ y z : ℤ, (n : ℤ) = (x : ℤ)^2 + y^2 + z^2

private noncomputable def h (n : ℕ) : ℕ := (a n).toNat

private theorem h_rep {n : ℕ} (ex : ∃ x, Rep n x) :
    Rep n (h n) ∧ ∀ x, Rep n x → h n ≤ x := by
  classical
  have ha : a n = (Nat.find ex : ℕ) := by
    unfold a
    simp [Rep] at ex ⊢
    split <;> rename_i hh
    · rfl
    · exact (hh ex).elim
  simp only [h, ha, Int.toNat_natCast]
  exact ⟨Nat.find_spec ex, fun _ hx => Nat.find_min' ex hx⟩

private theorem h_zero {n : ℕ} (no : ¬ ∃ x, Rep n x) : h n = 0 := by
  classical
  have hno : ¬ ∃ x : ℕ, ∃ y z : ℤ, (n : ℤ) = (x : ℤ)^2 + y^2 + z^2 := no
  simp [h, a, hno]

private theorem h_le_of_rep {n x : ℕ} (hr : Rep n x) : h n ≤ x :=
  (h_rep ⟨x, hr⟩).2 x hr

private theorem least_barrier {n : ℕ} (ex : ∃ x, Rep n x) :
    ∀ x y z : ℤ, x^2 + y^2 + z^2 = (n : ℤ) → (h n : ℤ) ≤ |x| := by
  intro x y z eq
  have rep : Rep n x.natAbs := ⟨y, z, by simpa only [Int.natCast_natAbs, sq_abs] using eq.symm⟩
  have lb := (h_rep ex).2 _ rep
  rw [← Int.natCast_natAbs]
  exact_mod_cast lb

private theorem sq_mod8_cases (v : ℤ) : v^2 % 8 = 0 ∨ v^2 % 8 = 1 ∨ v^2 % 8 = 4 := by
  have h1 : v % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have h2 : 0 ≤ v % 8 := Int.emod_nonneg _ (by decide)
  rw [pow_two, Int.mul_emod]
  interval_cases v % 8 <;> decide

private theorem mod8_seven_ok {n : ℕ} (hn : n % 8 = 7) : 6 * (h n)^2 ≤ n := by
  have no : ¬ ∃ x, Rep n x := by
    rintro ⟨x, y, z, he⟩
    have hm : ((x : ℤ)^2 + y^2 + z^2) % 8 = 7 := by rw [← he]; omega
    rcases sq_mod8_cases (x : ℤ) with hx | hx | hx <;>
    rcases sq_mod8_cases y with hy | hy | hy <;>
    rcases sq_mod8_cases z with hz | hz | hz <;> omega
  simp [h_zero no]

private theorem isSquare_ok {n : ℕ} (hs : IsSquare n) : 6 * (h n)^2 ≤ n := by
  obtain ⟨k, rfl⟩ := hs
  have hr : Rep (k * k) 0 := ⟨0, k, by push_cast; ring⟩
  have hz : h (k * k) = 0 := Nat.eq_zero_of_le_zero (h_le_of_rep hr)
  simp [hz]

private theorem rep_of_sq_mul {p m : ℕ} (hp : 0 < p) (ex : ∃ x, Rep (p * p * m) x) :
    ∃ x, Rep m x := by
  classical
  have hex_d : ∃ d : ℕ, 0 < d ∧ ∃ X Y Z : ℤ, X^2 + Y^2 + Z^2 = (d : ℤ)^2 * (m : ℤ) := by
    obtain ⟨x, y, z, he⟩ := ex
    exact ⟨p, hp, x, y, z, by push_cast at he; linear_combination -he⟩
  let d := Nat.find hex_d
  obtain ⟨hd_pos, X, Y, Z, hXYZ⟩ := Nat.find_spec hex_d
  have hd_eq : d = 1 := by
    by_contra hne
    have round_half (v : ℤ) : ∃ a : ℤ, 2 * (v - d * a) ≤ d ∧ -(d : ℤ) ≤ 2 * (v - d * a) := by
      have hdZ : (0 : ℤ) < d := by exact_mod_cast hd_pos
      let a := (v + (d : ℤ) / 2) / (d : ℤ)
      refine ⟨a, ?_, ?_⟩
      · have hmod := Int.emod_lt_of_pos (v + (d : ℤ) / 2) hdZ
        have hdm := Int.mul_ediv_add_emod (v + (d : ℤ) / 2) (d : ℤ)
        dsimp [a]; omega
      · have hmod := Int.emod_nonneg (v + (d : ℤ) / 2) hdZ.ne'
        have hdm := Int.mul_ediv_add_emod (v + (d : ℤ) / 2) (d : ℤ)
        dsimp [a]; omega
    obtain ⟨a, ha1, ha2⟩ := round_half X
    obtain ⟨b, hb1, hb2⟩ := round_half Y
    obtain ⟨c, hc1, hc2⟩ := round_half Z
    set u := X - d * a
    set v := Y - d * b
    set w := Z - d * c
    set K := u^2 + v^2 + w^2
    have hK_lt : K < (d : ℤ)^2 := by
      have h1 : 4 * u^2 ≤ (d : ℤ)^2 := by nlinarith
      have h2 : 4 * v^2 ≤ (d : ℤ)^2 := by nlinarith
      have h3 : 4 * w^2 ≤ (d : ℤ)^2 := by nlinarith
      have h4 : 4 * K ≤ 3 * (d : ℤ)^2 := by dsimp [K]; linarith
      have hdZ : (0 : ℤ) < d := by exact_mod_cast hd_pos
      nlinarith
    have hK_nn : 0 ≤ K := by positivity
    by_cases hK0 : K = 0
    · have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]
      have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]
      have hw0 : w = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]
      have hX : X = d * a := by omega
      have hY : Y = d * b := by omega
      have hZ : Z = d * c := by omega
      have habc : a^2 + b^2 + c^2 = (m : ℤ) := by
        have hdZ : (d : ℤ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hd_pos.ne')
        have : (d : ℤ)^2 * (a^2 + b^2 + c^2) = (d : ℤ)^2 * (m : ℤ) := by
          rw [hX, hY, hZ] at hXYZ; linear_combination hXYZ
        exact mul_left_cancel₀ hdZ this
      have hmin : d ≤ 1 := Nat.find_min' hex_d (m := 1) ⟨by decide, a, b, c, by simpa using habc⟩
      omega
    · have hK_pos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK0)
      set d'Z : ℤ := (d : ℤ) * ((m : ℤ) + a^2 + b^2 + c^2) - 2 * (a * X + b * Y + c * Z)
      have hKd : K = (d : ℤ) * d'Z := by
        dsimp [K, u, v, w, d'Z]
        linear_combination hXYZ
      have hdZ : (0 : ℤ) < d := by exact_mod_cast hd_pos
      have hd'_posZ : 0 < d'Z := by nlinarith
      have hd'_ltZ : d'Z < (d : ℤ) := by nlinarith
      set s : ℤ := a^2 + b^2 + c^2 - (m : ℤ)
      set X' : ℤ := d'Z * a + s * u
      set Y' : ℤ := d'Z * b + s * v
      set Z' : ℤ := d'Z * c + s * w
      have hdot : 2 * (a * u + b * v + c * w) = -(d : ℤ) * s - d'Z := by
        dsimp [u, v, w, s, d'Z]; ring
      have he' : X'^2 + Y'^2 + Z'^2 = d'Z^2 * (m : ℤ) := by
        dsimp [X', Y', Z']
        linear_combination d'Z * s * hdot + s^2 * hKd
      set d' := d'Z.toNat
      have hd'_cast : (d' : ℤ) = d'Z := Int.toNat_of_nonneg hd'_posZ.le
      have hlt : d' < d := by exact_mod_cast (hd'_cast.symm ▸ hd'_ltZ)
      have hpos' : 0 < d' := by exact_mod_cast (hd'_cast.symm ▸ hd'_posZ)
      have hmin : d ≤ d' := Nat.find_min' hex_d (m := d') ⟨hpos', X', Y', Z', by rw [hd'_cast]; exact he'⟩
      omega
  have hd_eq' : Nat.find hex_d = 1 := hd_eq
  rw [hd_eq'] at hXYZ
  exact ⟨X.natAbs, Y, Z, by simpa only [Int.natCast_natAbs, sq_abs, Nat.cast_one, one_pow, one_mul] using hXYZ.symm⟩

private def smallList : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (13, 0, 2, 3), (33, 1, 4, 4), (37, 0, 1, 6), (42, 1, 4, 5), (57, 2, 2, 7), (58, 0, 3, 7),
  (67, 3, 3, 7), (73, 0, 3, 8), (78, 2, 5, 7), (82, 0, 1, 9), (93, 2, 5, 8), (97, 0, 4, 9),
  (102, 1, 1, 10), (118, 1, 6, 9), (123, 1, 1, 11), (133, 4, 6, 9), (138, 1, 4, 11), (147, 1, 5, 11),
  (157, 0, 6, 11), (163, 1, 9, 9), (177, 2, 2, 13), (178, 0, 3, 13), (187, 3, 3, 13), (193, 0, 7, 12),
  (202, 0, 9, 11), (213, 1, 4, 14), (217, 3, 8, 12), (222, 1, 5, 14), (237, 2, 8, 13), (238, 2, 3, 15),
  (253, 3, 10, 12), (258, 1, 1, 16), (262, 1, 6, 15), (267, 5, 11, 11), (273, 1, 4, 16), (277, 0, 9, 14),
  (282, 1, 5, 16), (283, 3, 7, 15), (298, 0, 3, 17), (307, 1, 9, 15), (313, 0, 12, 13), (318, 1, 11, 14),
  (322, 3, 12, 13), (337, 0, 9, 16), (357, 1, 10, 16), (358, 3, 5, 18), (363, 1, 1, 19), (373, 0, 7, 18),
  (382, 3, 7, 18), (393, 1, 14, 14), (397, 0, 6, 19), (402, 1, 1, 20), (403, 3, 13, 15), (417, 1, 4, 20),
  (418, 3, 3, 20), (433, 0, 12, 17), (438, 7, 10, 17), (442, 0, 1, 21), (453, 1, 14, 16), (457, 0, 4, 21),
  (462, 1, 10, 19), (478, 1, 6, 21), (483, 1, 11, 19), (493, 0, 3, 22), (498, 4, 11, 19), (502, 3, 3, 22),
  (507, 5, 11, 19), (517, 6, 9, 20), (523, 1, 9, 21), (537, 2, 2, 23), (538, 0, 3, 23), (547, 3, 3, 23),
  (553, 2, 15, 18), (562, 0, 11, 21), (573, 2, 13, 20), (577, 0, 1, 24), (582, 2, 7, 23), (597, 1, 14, 20),
  (598, 6, 11, 21), (613, 0, 17, 18), (618, 1, 16, 19), (622, 3, 17, 18), (627, 1, 1, 25), (633, 2, 2, 25),
  (637, 0, 14, 21), (642, 1, 4, 25), (643, 3, 3, 25), (658, 1, 9, 24), (667, 1, 15, 21), (673, 0, 12, 23),
  (678, 1, 1, 26), (682, 3, 12, 23), (697, 0, 11, 24), (717, 4, 5, 26), (718, 3, 15, 22), (723, 1, 19, 19),
  (733, 0, 2, 27), (742, 2, 3, 27), (753, 8, 8, 25)
]

private def checkSmallEntry (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (t.2.1 * t.2.1 + t.2.2.1 * t.2.2.1 + t.2.2.2 * t.2.2.2 == t.1) && (6 * t.2.1 * t.2.1 ≤ t.1)

set_option maxRecDepth 4000 in
private theorem smallList_all : smallList.all checkSmallEntry = true := by decide

private theorem smallList_ok :
    ∀ t ∈ smallList, t.2.1^2 + t.2.2.1^2 + t.2.2.2^2 = t.1 ∧ 6 * t.2.1^2 ≤ t.1 := by
  intro t ht
  have hc := List.all_eq_true.mp smallList_all t ht
  simp only [checkSmallEntry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  exact ⟨by nlinarith [hc.1], by nlinarith [hc.2]⟩

private def checkSmallCover (m : ℕ) : Bool :=
  (m % 4 == 0) || (m % 9 == 0) || (m % 3 == 2) || (m % 5 != 2 && m % 5 != 3) ||
  (m % 8 == 7) || (m == 3) || (m == 22) || (m == 43) || (m == 142) || (m == 427) ||
  smallList.any (fun t => t.1 == m)

set_option maxRecDepth 4000 in
private theorem smallList_cover_bool : (List.range 754).all checkSmallCover = true := by decide

private theorem small_bound {m : ℕ} (hm : m ≤ 753) (h4 : ¬4 ∣ m) (h9 : ¬9 ∣ m)
    (h3 : m % 3 ≠ 2) (h5 : m % 5 = 2 ∨ m % 5 = 3)
    (hexc : m ≠ 3 ∧ m ≠ 22 ∧ m ≠ 43 ∧ m ≠ 142 ∧ m ≠ 427) : 6 * (h m)^2 ≤ m := by
  by_cases h8 : m % 8 = 7
  · exact mod8_seven_ok h8
  have hmem_r : m ∈ List.range 754 := List.mem_range.mpr (by omega)
  have hc := List.all_eq_true.mp smallList_cover_bool m hmem_r
  simp only [checkSmallCover, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    List.any_eq_true] at hc
  have ⟨t, ht, htm⟩ : ∃ t ∈ smallList, t.1 = m := by
    rcases hc with (((((((((e|e)|e)|e)|e)|e)|e)|e)|e)|e)|⟨t, ht, htm⟩
    · exact absurd (Nat.dvd_of_mod_eq_zero e) h4
    · exact absurd (Nat.dvd_of_mod_eq_zero e) h9
    · exact absurd e h3
    · rcases h5 with r | r <;> omega
    · exact absurd e h8
    · exact absurd e hexc.1
    · exact absurd e hexc.2.1
    · exact absurd e hexc.2.2.1
    · exact absurd e hexc.2.2.2.1
    · exact absurd e hexc.2.2.2.2
    · exact ⟨t, ht, htm⟩
  obtain ⟨heq, hle⟩ := smallList_ok t ht
  rw [htm] at heq hle
  have hr : Rep m t.2.1 := ⟨t.2.2.1, t.2.2.2, by exact_mod_cast heq.symm⟩
  have hh := h_le_of_rep hr
  nlinarith [Nat.pow_le_pow_left hh 2]

private theorem triple_bounds {n : ℕ} {x y z : ℤ}
    (bar : ∀ a b c : ℤ, a^2 + b^2 + c^2 = (n : ℤ) → (h n : ℤ) ≤ |a|)
    (e : x^2 + y^2 + z^2 = (n : ℤ)) (sx : 0 ≤ x) (sy : 0 ≤ y) (sz : 0 ≤ z)
    (pos : 0 < (h n : ℤ)) (near : (n : ℤ) < 6 * (h n : ℤ)^2) :
    ((h n : ℤ) ≤ x ∧ x < 2 * (h n : ℤ)) ∧
    ((h n : ℤ) ≤ y ∧ y < 2 * (h n : ℤ)) ∧
    ((h n : ℤ) ≤ z ∧ z < 2 * (h n : ℤ)) := by
  have lx := bar x y z e
  have ly := bar y z x (by linarith only [e])
  have lz := bar z x y (by linarith only [e])
  rw [abs_of_nonneg sx] at lx
  rw [abs_of_nonneg sy] at ly
  rw [abs_of_nonneg sz] at lz
  have sqx := pow_le_pow_left₀ pos.le lx 2
  have sqy := pow_le_pow_left₀ pos.le ly 2
  have sqz := pow_le_pow_left₀ pos.le lz 2
  refine ⟨⟨lx, ?_⟩, ⟨ly, ?_⟩, lz, ?_⟩ <;> by_contra! huge <;>
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 2 * (h n : ℤ) by omega) huge 2]

private theorem sum_lt_17_quarter {x y z H : ℤ} (sx : 0 ≤ x) (sy : 0 ≤ y) (sz : 0 ≤ z)
    (hpos : 0 < H) (hsq : x^2 + y^2 + z^2 < 6 * H^2) : 4 * (x + y + z) < 17 * H := by
  have hcs : (x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  nlinarith [sq_nonneg (4 * (x + y + z) - 17 * H)]

private theorem refl_step {n : ℕ} {q u v w : ℤ} (hs : u^2 + v^2 + w^2 = 2 * q)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = n) (hd : q ∣ u * x + v * y + w * z) :
    ∃ k : ℤ, q * k = u * x + v * y + w * z ∧
      (x - k * u)^2 + (y - k * v)^2 + (z - k * w)^2 = n := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, hk.symm, ?_⟩
  linear_combination he - 2 * k * hk + k^2 * hs

private theorem refl_beat {n : ℕ} {q u v w x y z : ℤ} (hq : 0 < q)
    (hs : u^2 + v^2 + w^2 = 2 * q)
    (he : x^2 + y^2 + z^2 = (n : ℤ))
    (bar : ∀ a b c : ℤ, a^2 + b^2 + c^2 = (n : ℤ) → (h n : ℤ) ≤ |a|)
    (hd : q ∣ u * x + v * y + w * z)
    (hb : |q * x - (u * x + v * y + w * z) * u| < q * (h n : ℤ) ∨
          |q * y - (u * x + v * y + w * z) * v| < q * (h n : ℤ) ∨
          |q * z - (u * x + v * y + w * z) * w| < q * (h n : ℤ)) : False := by
  obtain ⟨k, hk, he'⟩ := refl_step hs he hd
  rcases hb with h1 | h2 | h3
  · have lb := bar (x - k * u) (y - k * v) (z - k * w) he'
    have eq : q * (x - k * u) = q * x - (u * x + v * y + w * z) * u := by linear_combination -u * hk
    rw [← eq, abs_mul, abs_of_pos hq] at h1
    nlinarith
  · have lb := bar (y - k * v) (x - k * u) (z - k * w) (by linarith only [he'])
    have eq : q * (y - k * v) = q * y - (u * x + v * y + w * z) * v := by linear_combination -v * hk
    rw [← eq, abs_mul, abs_of_pos hq] at h2
    nlinarith
  · have lb := bar (z - k * w) (x - k * u) (y - k * v) (by linarith only [he'])
    have eq : q * (z - k * w) = q * z - (u * x + v * y + w * z) * w := by linear_combination -w * hk
    rw [← eq, abs_mul, abs_of_pos hq] at h3
    nlinarith

private theorem q7_sorted_no_hit {n : ℕ} (near : n < 6 * (h n)^2)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = (n : ℤ))
    (hx : 0 ≤ x) (xy : x ≤ y) (yz : y ≤ z) :
    ¬ (7 : ℤ) ∣ (3 * x + 2 * y - z) ∧
    ¬ (7 : ℤ) ∣ (3 * x - y + 2 * z) ∧
    ¬ (7 : ℤ) ∣ (2 * x + 3 * y - z) ∧
    ¬ (7 : ℤ) ∣ (-x + 3 * y + 2 * z) ∧
    ¬ (7 : ℤ) ∣ (2 * x - y + 3 * z) ∧
    ¬ (7 : ℤ) ∣ (-x + 2 * y + 3 * z) := by
  have ex : ∃ t, Rep n t := ⟨x.natAbs, y, z, by simpa only [Int.natCast_natAbs, sq_abs] using he.symm⟩
  have bar := least_barrier ex
  have ph : 0 < (h n : ℤ) := by
    apply Int.natCast_pos.mpr
    by_contra! bad
    have := Nat.eq_zero_of_le_zero bad
    simp [this] at near
  have nearZ : (n : ℤ) < 6 * (h n : ℤ)^2 := by exact_mod_cast near
  obtain ⟨⟨lx, hx2⟩, ⟨ly, hy2⟩, ⟨lz, hz2⟩⟩ := triple_bounds bar he hx (by omega) (by omega) ph nearZ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd
    exact refl_beat (q := 7) (u := 3) (v := 2) (w := -1) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd
    exact refl_beat (q := 7) (u := 3) (v := -1) (w := 2) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd
    exact refl_beat (q := 7) (u := 2) (v := 3) (w := -1) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd
    exact refl_beat (q := 7) (u := -1) (v := 3) (w := 2) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd
    exact refl_beat (q := 7) (u := 2) (v := -1) (w := 3) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd
    exact refl_beat (q := 7) (u := -1) (v := 2) (w := 3) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))

private theorem q7Chk356_ok :
    (List.range 7).all (fun a => (List.range 7).all (fun b => (List.range 7).all (fun c =>
      let s := (a * a + b * b + c * c) % 7
      !((s == 3 || s == 5 || s == 6) &&
        (3 * a + 2 * b + 6 * c) % 7 != 0 && (3 * a + 6 * b + 2 * c) % 7 != 0 &&
        (2 * a + 3 * b + 6 * c) % 7 != 0 && (6 * a + 3 * b + 2 * c) % 7 != 0 &&
        (2 * a + 6 * b + 3 * c) % 7 != 0 && (6 * a + 2 * b + 3 * c) % 7 != 0) ||
      (a == b && b == c)))) = true := by decide

private theorem q7Chk0_ok :
    (List.range 7).all (fun a => (List.range 7).all (fun b => (List.range 7).all (fun c =>
      let s := (a * a + b * b + c * c) % 7
      !((s == 0) &&
        (3 * a + 2 * b + 6 * c) % 7 != 0 && (3 * a + 6 * b + 2 * c) % 7 != 0 &&
        (2 * a + 3 * b + 6 * c) % 7 != 0 && (6 * a + 3 * b + 2 * c) % 7 != 0 &&
        (2 * a + 6 * b + 3 * c) % 7 != 0 && (6 * a + 2 * b + 3 * c) % 7 != 0) ||
      ((b == (2 * a) % 7 && c == (4 * a) % 7) || (b == (4 * a) % 7 && c == (2 * a) % 7))))) = true := by decide

private theorem sort3_nat (x y z : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a^2 + b^2 + c^2 = x^2 + y^2 + z^2 ∧
      ((a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨
       (a = y ∧ b = x ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨
       (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x)) := by
  rcases le_total x y with xy | yx
  · rcases le_total y z with yz | zy
    · exact ⟨x, y, z, xy, yz, by ring, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · rcases le_total x z with xz | zx
      · exact ⟨x, z, y, xz, zy, by ring, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨z, x, y, zx, xy, by ring, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
  · rcases le_total x z with xz | zx
    · exact ⟨y, x, z, yx, xz, by ring, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    · rcases le_total y z with yz | zy
      · exact ⟨y, z, x, yz, zx, by ring, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
      · exact ⟨z, y, x, zy, yx, by ring, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩

private theorem zmod_eq_of_mod_eq {m u v : ℕ} (h : u % m = v % m) : (u : ZMod m) = (v : ZMod m) := by
  have eu : (u : ZMod m) = ((u % m : ℕ) : ZMod m) := by
    conv_lhs => rw [← Nat.div_add_mod u m]
    simp
  have ev : (v : ZMod m) = ((v % m : ℕ) : ZMod m) := by
    conv_lhs => rw [← Nat.div_add_mod v m]
    simp
  rw [eu, ev, h]

private theorem sum3_sq_mod {q a b c n : ℕ} (he : a^2 + b^2 + c^2 = n) :
    (a % q * (a % q) + b % q * (b % q) + c % q * (c % q)) % q = n % q := by
  rw [← he, pow_two, pow_two, pow_two]
  conv_rhs => rw [Nat.add_mod, Nat.add_mod (a * a), Nat.mul_mod a a, Nat.mul_mod b b, Nat.mul_mod c c]
  rw [Nat.add_mod, Nat.add_mod (a % q * (a % q))]

private theorem not_lin_mod {q a b c : ℕ} {p r s : ℤ} {c1 c2 c3 : ℕ}
    (hd : ¬ (q : ℤ) ∣ p * a + r * b + s * c)
    (h1 : (q : ℤ) ∣ (c1 : ℤ) - p) (h2 : (q : ℤ) ∣ (c2 : ℤ) - r) (h3 : (q : ℤ) ∣ (c3 : ℤ) - s) :
    (c1 * (a % q) + c2 * (b % q) + c3 * (c % q)) % q ≠ 0 := by
  intro hz; apply hd
  obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2; obtain ⟨k3, hk3⟩ := h3
  have hzZ : ((c1 : ℤ) * ((a % q : ℕ) : ℤ) + (c2 : ℤ) * ((b % q : ℕ) : ℤ) + (c3 : ℤ) * ((c % q : ℕ) : ℤ)) % (q : ℤ) = 0 := by exact_mod_cast hz
  have hdv : (q : ℤ) ∣ (c1 : ℤ) * ((a % q : ℕ) : ℤ) + (c2 : ℤ) * ((b % q : ℕ) : ℤ) + (c3 : ℤ) * ((c % q : ℕ) : ℤ) := Int.dvd_of_emod_eq_zero hzZ
  have da : (q : ℤ) ∣ (a : ℤ) - (a % q : ℕ) := ⟨(a / q : ℕ), by have := Nat.div_add_mod a q; omega⟩
  have db : (q : ℤ) ∣ (b : ℤ) - (b % q : ℕ) := ⟨(b / q : ℕ), by have := Nat.div_add_mod b q; omega⟩
  have dc : (q : ℤ) ∣ (c : ℤ) - (c % q : ℕ) := ⟨(c / q : ℕ), by have := Nat.div_add_mod c q; omega⟩
  obtain ⟨ja, hja⟩ := da; obtain ⟨jb, hjb⟩ := db; obtain ⟨jc, hjc⟩ := dc
  obtain ⟨kz, hkz⟩ := hdv
  refine ⟨kz + c1 * ja + c2 * jb + c3 * jc - k1 * a - k2 * b - k3 * c, ?_⟩
  linear_combination hkz + c1 * hja + c2 * hjb + c3 * hjc - a * hk1 - b * hk2 - c * hk3

private theorem q7_forced_356 {n : ℕ} (near : n < 6 * (h n)^2)
    (hm : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    {x y z : ℕ} (he : x^2 + y^2 + z^2 = n) :
    (x : ZMod 7) = y ∧ (y : ZMod 7) = z := by
  obtain ⟨a, b, c, ab, bc, hsq, hperm⟩ := sort3_nat x y z
  have hsqN : a^2 + b^2 + c^2 = n := hsq.trans he
  have hsqZ : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = (n : ℤ) := by exact_mod_cast hsqN
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ :=
    q7_sorted_no_hit near hsqZ (by positivity) (by exact_mod_cast ab) (by exact_mod_cast bc)
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp q7Chk356_ok (a % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      (b % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    (c % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hmod_s := sum3_sq_mod (q := 7) hsqN
  have hab_bc : a % 7 = b % 7 ∧ b % 7 = c % 7 := by
    have e1 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := 3) (r := 2) (s := -1) (c1 := 3) (c2 := 2) (c3 := 6) (by rwa [show (3:ℤ)*a + 2*b + (-1)*c = 3*a + 2*b - c by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
    have e2 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := 3) (r := -1) (s := 2) (c1 := 3) (c2 := 6) (c3 := 2) (by rwa [show (3:ℤ)*a + (-1)*b + 2*c = 3*a - b + 2*c by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
    have e3 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := 2) (r := 3) (s := -1) (c1 := 2) (c2 := 3) (c3 := 6) (by rwa [show (2:ℤ)*a + 3*b + (-1)*c = 2*a + 3*b - c by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
    have e4 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := -1) (r := 3) (s := 2) (c1 := 6) (c2 := 3) (c3 := 2) (by rwa [show (-1:ℤ)*a + 3*b + 2*c = -a + 3*b + 2*c by ring]) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
    have e5 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := 2) (r := -1) (s := 3) (c1 := 2) (c2 := 6) (c3 := 3) (by rwa [show (2:ℤ)*a + (-1)*b + 3*c = 2*a - b + 3*c by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
    have e6 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := -1) (r := 2) (s := 3) (c1 := 6) (c2 := 2) (c3 := 3) (by rwa [show (-1:ℤ)*a + 2*b + 3*c = -a + 2*b + 3*c by ring]) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
      beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hc
    rcases hc with ((((((hs | h1) | h2) | h3) | h4) | h5) | h6) | good
    · rw [hmod_s] at hs; rcases hm with h | h | h <;> simp [h] at hs
    · exact absurd h1 e1
    · exact absurd h2 e2
    · exact absurd h3 e3
    · exact absurd h4 e4
    · exact absurd h5 e5
    · exact absurd h6 e6
    · exact good
  have hab : (a : ZMod 7) = b := zmod_eq_of_mod_eq hab_bc.1
  have hbc : (b : ZMod 7) = c := zmod_eq_of_mod_eq hab_bc.2
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨hab, hbc⟩
  · exact ⟨hab.trans hbc, hbc.symm⟩
  · exact ⟨hab.symm, hab.trans hbc⟩
  · exact ⟨(hab.trans hbc).symm, hab⟩
  · exact ⟨hbc, (hab.trans hbc).symm⟩
  · exact ⟨hbc.symm, hab.symm⟩

private theorem q7_forced_0 {n : ℕ} (near : n < 6 * (h n)^2) (hm : n % 7 = 0)
    {x y z : ℕ} (he : x^2 + y^2 + z^2 = n) :
    ((y : ZMod 7) = 2 * x ∧ (z : ZMod 7) = 4 * x) ∨
    ((y : ZMod 7) = 4 * x ∧ (z : ZMod 7) = 2 * x) := by
  obtain ⟨a, b, c, ab, bc, hsq, hperm⟩ := sort3_nat x y z
  have hsqN : a^2 + b^2 + c^2 = n := hsq.trans he
  have hsqZ : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = (n : ℤ) := by exact_mod_cast hsqN
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ :=
    q7_sorted_no_hit near hsqZ (by positivity) (by exact_mod_cast ab) (by exact_mod_cast bc)
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp q7Chk0_ok (a % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      (b % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    (c % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hmod_s : (a % 7 * (a % 7) + b % 7 * (b % 7) + c % 7 * (c % 7)) % 7 = 0 := by
    rw [sum3_sq_mod (q := 7) hsqN, hm]
  have h0m : (b % 7 = (2 * (a % 7)) % 7 ∧ c % 7 = (4 * (a % 7)) % 7) ∨
             (b % 7 = (4 * (a % 7)) % 7 ∧ c % 7 = (2 * (a % 7)) % 7) := by
    have e1 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := 3) (r := 2) (s := -1) (c1 := 3) (c2 := 2) (c3 := 6) (by rwa [show (3:ℤ)*a + 2*b + (-1)*c = 3*a + 2*b - c by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
    have e2 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := 3) (r := -1) (s := 2) (c1 := 3) (c2 := 6) (c3 := 2) (by rwa [show (3:ℤ)*a + (-1)*b + 2*c = 3*a - b + 2*c by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
    have e3 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := 2) (r := 3) (s := -1) (c1 := 2) (c2 := 3) (c3 := 6) (by rwa [show (2:ℤ)*a + 3*b + (-1)*c = 2*a + 3*b - c by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
    have e4 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := -1) (r := 3) (s := 2) (c1 := 6) (c2 := 3) (c3 := 2) (by rwa [show (-1:ℤ)*a + 3*b + 2*c = -a + 3*b + 2*c by ring]) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
    have e5 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := 2) (r := -1) (s := 3) (c1 := 2) (c2 := 6) (c3 := 3) (by rwa [show (2:ℤ)*a + (-1)*b + 3*c = 2*a - b + 3*c by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
    have e6 := not_lin_mod (q := 7) (a := a) (b := b) (c := c) (p := -1) (r := 2) (s := 3) (c1 := 6) (c2 := 2) (c3 := 3) (by rwa [show (-1:ℤ)*a + 2*b + 3*c = -a + 2*b + 3*c by ring]) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
      beq_iff_eq, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hc
    rcases hc with ((((((hs | h1) | h2) | h3) | h4) | h5) | h6) | good
    · rw [hmod_s] at hs; exact absurd rfl hs
    · exact absurd h1 e1
    · exact absurd h2 e2
    · exact absurd h3 e3
    · exact absurd h4 e4
    · exact absurd h5 e5
    · exact absurd h6 e6
    · exact good
  have mul_eq_z7 (u v k : ℕ) (h : u % 7 = (k * (v % 7)) % 7) : (u : ZMod 7) = (k : ZMod 7) * (v : ZMod 7) := by
    have : u % 7 = (k * v) % 7 := by rw [h, Nat.mul_mod k (v % 7) 7, Nat.mod_mod, ← Nat.mul_mod k v 7]
    simpa [Nat.cast_mul] using zmod_eq_of_mod_eq (m := 7) (u := u) (v := k * v) this
  have h0 : ((b : ZMod 7) = 2 * a ∧ (c : ZMod 7) = 4 * a) ∨
            ((b : ZMod 7) = 4 * a ∧ (c : ZMod 7) = 2 * a) := by
    rcases h0m with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simpa using mul_eq_z7 b a 2 h1, by simpa using mul_eq_z7 c a 4 h2⟩
    · exact Or.inr ⟨by simpa using mul_eq_z7 b a 4 h1, by simpa using mul_eq_z7 c a 2 h2⟩
  have h12 : ((c : ZMod 7) = 2 * a ∧ (b : ZMod 7) = 4 * a) ∨
             ((c : ZMod 7) = 4 * a ∧ (b : ZMod 7) = 2 * a) := h0.symm.imp And.symm And.symm
  have h21 : ((a : ZMod 7) = 2 * b ∧ (c : ZMod 7) = 4 * b) ∨
             ((a : ZMod 7) = 4 * b ∧ (c : ZMod 7) = 2 * b) := by
    rcases h0 with ⟨hb, hc'⟩ | ⟨hb, hc'⟩
    · right; rw [hb, hc']
      exact ⟨by rw [← mul_assoc, show (4 : ZMod 7) * 2 = 1 by decide, one_mul],
             by rw [← mul_assoc, show (2 : ZMod 7) * 2 = 4 by decide]⟩
    · left; rw [hb, hc']
      exact ⟨by rw [← mul_assoc, show (2 : ZMod 7) * 4 = 1 by decide, one_mul],
             by rw [← mul_assoc, show (4 : ZMod 7) * 4 = 2 by decide]⟩
  have h23 : ((c : ZMod 7) = 2 * b ∧ (a : ZMod 7) = 4 * b) ∨
             ((c : ZMod 7) = 4 * b ∧ (a : ZMod 7) = 2 * b) := h21.symm.imp And.symm And.symm
  have h31 : ((a : ZMod 7) = 2 * c ∧ (b : ZMod 7) = 4 * c) ∨
             ((a : ZMod 7) = 4 * c ∧ (b : ZMod 7) = 2 * c) := by
    rcases h0 with ⟨hb, hc'⟩ | ⟨hb, hc'⟩
    · left; rw [hb, hc']
      exact ⟨by rw [← mul_assoc, show (2 : ZMod 7) * 4 = 1 by decide, one_mul],
             by rw [← mul_assoc, show (4 : ZMod 7) * 4 = 2 by decide]⟩
    · right; rw [hb, hc']
      exact ⟨by rw [← mul_assoc, show (4 : ZMod 7) * 2 = 1 by decide, one_mul],
             by rw [← mul_assoc, show (2 : ZMod 7) * 2 = 4 by decide]⟩
  have h32 : ((b : ZMod 7) = 2 * c ∧ (a : ZMod 7) = 4 * c) ∨
             ((b : ZMod 7) = 4 * c ∧ (a : ZMod 7) = 2 * c) := h31.symm.imp And.symm And.symm
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact h0
  · exact h12
  · exact h21
  · exact h31
  · exact h23
  · exact h32

private theorem natAbs_cast_pm (m : ℕ) (v : ℤ) :
    ((v.natAbs : ℕ) : ZMod m) = (v : ZMod m) ∨ ((v.natAbs : ℕ) : ZMod m) = -(v : ZMod m) := by
  by_cases hv : 0 ≤ v
  · left
    have h1 : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv
    have := congrArg (fun t : ℤ => (t : ZMod m)) h1
    simpa using this
  · right
    have h1 : (v.natAbs : ℤ) = -v := Int.ofNat_natAbs_of_nonpos (by omega)
    have := congrArg (fun t : ℤ => (t : ZMod m)) h1
    simpa using this

private theorem q7_abs_356 {n : ℕ} (near : n < 6 * (h n)^2)
    (hm : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = n) :
    ((x : ZMod 7) = y ∨ (x : ZMod 7) = -y) ∧ ((y : ZMod 7) = z ∨ (y : ZMod 7) = -z) := by
  have heN : x.natAbs^2 + y.natAbs^2 + z.natAbs^2 = n := by
    zify; simpa only [sq_abs] using he
  obtain ⟨e1, e2⟩ := q7_forced_356 near hm heN
  rcases natAbs_cast_pm 7 x with hx | hx <;>
  rcases natAbs_cast_pm 7 y with hy | hy <;>
  rcases natAbs_cast_pm 7 z with hz | hz <;>
    simp_all [neg_eq_iff_eq_neg]

private theorem sq_mod3_zero {a b : ℕ} (h : (a^2 + b^2) % 3 = 0) : a % 3 = 0 ∧ b % 3 = 0 := by
  have h1 : (a % 3 * (a % 3) + b % 3 * (b % 3)) % 3 = 0 := by
    rw [pow_two, pow_two] at h
    rw [Nat.add_mod, Nat.mul_mod a a, Nat.mul_mod b b] at h
    rw [Nat.add_mod]; exact h
  have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt _ (by decide)
  set ma := a % 3
  set mb := b % 3
  interval_cases ma <;> interval_cases mb <;> omega

private theorem not_dvd3_of_not_dvd9 {n x y z : ℕ} (hm3 : n % 3 = 0) (hn9 : ¬ 9 ∣ n)
    (he : x^2 + y^2 + z^2 = n) : ¬ 3 ∣ x ∧ ¬ 3 ∣ y ∧ ¬ 3 ∣ z := by
  have aux (a b c : ℕ) (hsq : a^2 + b^2 + c^2 = n) (ha : 3 ∣ a) : False := by
    obtain ⟨u, rfl⟩ := ha
    have ha2 : (3 * u)^2 % 3 = 0 := by rw [show (3 * u)^2 = 3 * (3 * u^2) by ring]; omega
    have hbc : (b^2 + c^2) % 3 = 0 := by omega
    obtain ⟨hb0, hc0⟩ := sq_mod3_zero hbc
    obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero hb0
    obtain ⟨w, rfl⟩ := Nat.dvd_of_mod_eq_zero hc0
    exact hn9 ⟨u^2 + v^2 + w^2, by nlinarith⟩
  exact ⟨fun hx => aux x y z he hx,
         fun hy => aux y x z (by linarith) hy,
         fun hz => aux z x y (by linarith) hz⟩

private theorem q3_h53 : (5 : ZMod 7) * 3 = 1 := by decide
private theorem q3_bad1 : ¬ ((1 : ZMod 7) - 2 * 5 = -1 - 2 * 5 ∨ (1 : ZMod 7) - 2 * 5 = -(-1 - 2 * 5)) := by decide
private theorem q3_bad2 : ¬ ((-1 : ZMod 7) - 2 * 5 = 1 - 2 * 5 ∨ (-1 : ZMod 7) - 2 * 5 = -(1 - 2 * 5)) := by decide
private theorem q3_bad3 : ¬ ((1 : ZMod 7) - 2 * (5 * (-1)) = -1 - 2 * (5 * (-1)) ∨ (1 : ZMod 7) - 2 * (5 * (-1)) = -(-1 - 2 * (5 * (-1)))) := by decide
private theorem q3_bad4 : ¬ ((-1 : ZMod 7) - 2 * (5 * (-1)) = 1 - 2 * (5 * (-1)) ∨ (-1 : ZMod 7) - 2 * (5 * (-1)) = -(1 - 2 * (5 * (-1)))) := by decide
private theorem q3_s1 : (1 : ZMod 7) + 1 + (-1) = 1 := by decide
private theorem q3_s2 : (1 : ZMod 7) + (-1) + 1 = 1 := by decide
private theorem q3_s3 : (1 : ZMod 7) + (-1) + (-1) = -1 := by decide
private theorem q3_s4 : (-1 : ZMod 7) + 1 + 1 = 1 := by decide
private theorem q3_s5 : (-1 : ZMod 7) + 1 + (-1) = -1 := by decide
private theorem q3_s6 : (-1 : ZMod 7) + (-1) + 1 = -1 := by decide

private theorem q3_forced_21 {n : ℕ} (near : n < 6 * (h n)^2)
    (hm7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    (hm3 : n % 3 = 0) (hn9 : ¬ 9 ∣ n)
    {x y z : ℕ} (he : x^2 + y^2 + z^2 = n) :
    ∃ r : ZMod 21,
      ((x : ZMod 21) = r ∨ (x : ZMod 21) = -r) ∧
      ((y : ZMod 21) = r ∨ (y : ZMod 21) = -r) ∧
      ((z : ZMod 21) = r ∨ (z : ZMod 21) = -r) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨hx7, hy7⟩ := q7_forced_356 near hm7 he
  obtain ⟨hnx3, hny3, hnz3⟩ := not_dvd3_of_not_dvd9 hm3 hn9 he
  have mk_s (v : ℕ) (hv : ¬ 3 ∣ v) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (s * v) % 3 = 1 := by
    have : v % 3 = 1 ∨ v % 3 = 2 := by omega
    rcases this with e | e
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨s1, hs1, h1⟩ := mk_s x hnx3
  obtain ⟨s2, hs2, h2⟩ := mk_s y hny3
  obtain ⟨s3, hs3, h3⟩ := mk_s z hnz3
  have heZ : (s1 * x)^2 + (s2 * y)^2 + (s3 * z)^2 = (n : ℤ) := by
    have hsq1 : s1^2 = 1 := by rcases hs1 with rfl|rfl <;> norm_num
    have hsq2 : s2^2 = 1 := by rcases hs2 with rfl|rfl <;> norm_num
    have hsq3 : s3^2 = 1 := by rcases hs3 with rfl|rfl <;> norm_num
    have he0 : (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2 = (n : ℤ) := by exact_mod_cast he
    nlinarith
  have hd3 : (3 : ℤ) ∣ s1 * x + s2 * y + s3 * z := by omega
  obtain ⟨k, hk⟩ := hd3
  have he' : (s1 * x - 2 * k)^2 + (s2 * y - 2 * k)^2 + (s3 * z - 2 * k)^2 = (n : ℤ) := by
    linear_combination heZ - 4 * k * hk
  obtain ⟨p1, p2⟩ := q7_abs_356 near hm7 he'
  have hx_ne : (x : ZMod 7) ≠ 0 := by
    intro hz
    have hne : (n : ZMod 7) = (x : ZMod 7)^2 + (y : ZMod 7)^2 + (z : ZMod 7)^2 := by
      have := congrArg (fun t : ℕ => (t : ZMod 7)) he.symm
      simpa using this
    rw [← hy7, ← hx7, hz] at hne
    have h0 : (n : ZMod 7) = 0 := by linear_combination hne
    have := (ZMod.natCast_eq_zero_iff n 7).mp h0
    omega
  set t : ZMod 7 := (k : ZMod 7) * (x : ZMod 7)⁻¹
  have hk7 : (3 : ZMod 7) * t = (s1 : ZMod 7) + s2 + s3 := by
    have hZ : (3 : ZMod 7) * (k : ZMod 7) = ((s1 : ZMod 7) + s2 + s3) * (x : ZMod 7) := by
      have := congrArg (fun v : ℤ => (v : ZMod 7)) hk
      push_cast at this
      rw [← hy7, ← hx7] at this
      linear_combination -this
    calc (3 : ZMod 7) * t
        = ((3 : ZMod 7) * (k : ZMod 7)) * (x : ZMod 7)⁻¹ := by dsimp [t]; ring
      _ = ((s1 : ZMod 7) + s2 + s3) * ((x : ZMod 7) * (x : ZMod 7)⁻¹) := by rw [hZ]; ring
      _ = (s1 : ZMod 7) + s2 + s3 := by rw [mul_inv_cancel₀ hx_ne, mul_one]
  have cast_eq (si : ℤ) (vi : ℕ) (hv : (vi : ZMod 7) = (x : ZMod 7)) :
      ((si * (vi : ℤ) - 2 * k : ℤ) : ZMod 7) = ((si : ZMod 7) - 2 * t) * (x : ZMod 7) := by
    push_cast; rw [hv]; dsimp [t]
    calc (si : ZMod 7) * (x : ZMod 7) - 2 * (k : ZMod 7)
        = (si : ZMod 7) * (x : ZMod 7) - 2 * (k : ZMod 7) * ((x : ZMod 7)⁻¹ * (x : ZMod 7)) := by
            rw [inv_mul_cancel₀ hx_ne, mul_one]
      _ = ((si : ZMod 7) - 2 * ((k : ZMod 7) * (x : ZMod 7)⁻¹)) * (x : ZMod 7) := by ring
  have mul_cancel (u v : ZMod 7) (hu : u * (x : ZMod 7) = v * (x : ZMod 7)) : u = v :=
    mul_right_cancel₀ hx_ne hu
  have q1 : (s1 : ZMod 7) - 2 * t = (s2 : ZMod 7) - 2 * t ∨ (s1 : ZMod 7) - 2 * t = -((s2 : ZMod 7) - 2 * t) := by
    rw [cast_eq s1 x rfl, cast_eq s2 y hx7.symm] at p1
    rcases p1 with e | e
    · exact Or.inl (mul_cancel _ _ e)
    · exact Or.inr (mul_cancel _ _ (by linear_combination e))
  have q2 : (s2 : ZMod 7) - 2 * t = (s3 : ZMod 7) - 2 * t ∨ (s2 : ZMod 7) - 2 * t = -((s3 : ZMod 7) - 2 * t) := by
    rw [cast_eq s2 y hx7.symm, cast_eq s3 z (hy7.symm.trans hx7.symm)] at p2
    rcases p2 with e | e
    · exact Or.inl (mul_cancel _ _ e)
    · exact Or.inr (mul_cancel _ _ (by linear_combination e))
  have hs_eq : s1 = s2 ∧ s2 = s3 := by
    have t_of (c : ZMod 7) (hc : (3 : ZMod 7) * t = c) : t = 5 * c := by
      rw [← hc, ← mul_assoc, q3_h53, one_mul]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exfalso; have ht := t_of 1 (by simpa [q3_s1] using hk7); rw [ht] at q2; exact q3_bad1 (by simpa using q2)
    · exfalso; have ht := t_of 1 (by simpa [q3_s2] using hk7); rw [ht] at q1; exact q3_bad1 (by simpa using q1)
    · exfalso; have ht := t_of (-1) (by simpa [q3_s3] using hk7); rw [ht] at q1; exact q3_bad3 (by simpa using q1)
    · exfalso; have ht := t_of 1 (by simpa [q3_s4] using hk7); rw [ht] at q1; exact q3_bad2 (by simpa using q1)
    · exfalso; have ht := t_of (-1) (by simpa [q3_s5] using hk7); rw [ht] at q1; exact q3_bad4 (by simpa using q1)
    · exfalso; have ht := t_of (-1) (by simpa [q3_s6] using hk7); rw [ht] at q2; exact q3_bad4 (by simpa using q2)
    · exact ⟨rfl, rfl⟩
  have hxy3 : x % 3 = y % 3 := by
    rcases hs_eq.1 with rfl
    rcases hs1 with rfl | rfl <;> (simp at h1 h2; omega)
  have hyz3 : y % 3 = z % 3 := by
    rcases hs_eq.2 with rfl
    rcases hs2 with rfl | rfl <;> (simp at h2 h3; omega)
  have eq21 (u v : ℕ) (h7 : (u : ZMod 7) = (v : ZMod 7)) (h3' : u % 3 = v % 3) :
      (u : ZMod 21) = (v : ZMod 21) := by
    have d7 : (7 : ℤ) ∣ (u : ℤ) - v := by
      have hz7 : (((u : ℤ) - v : ℤ) : ZMod 7) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact sub_eq_zero.mpr h7
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hz7
    have d3 : (3 : ℤ) ∣ (u : ℤ) - v := by omega
    have d21 : (21 : ℤ) ∣ (u : ℤ) - v := by omega
    have hz : (((u : ℤ) - v : ℤ) : ZMod 21) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 21).mpr d21
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hz
    exact sub_eq_zero.mp hz
  refine ⟨(x : ZMod 21), Or.inl rfl, Or.inl (eq21 y x hx7.symm hxy3.symm),
    Or.inl (eq21 z x (hy7.symm.trans hx7.symm) (hyz3.symm.trans hxy3.symm))⟩

private theorem q21_abs_forced {n : ℕ} (near : n < 6 * (h n)^2)
    (hm7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) (hm3 : n % 3 = 0) (hn9 : ¬ 9 ∣ n)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = n) :
    ∃ r : ZMod 21,
      ((x : ZMod 21) = r ∨ (x : ZMod 21) = -r) ∧
      ((y : ZMod 21) = r ∨ (y : ZMod 21) = -r) ∧
      ((z : ZMod 21) = r ∨ (z : ZMod 21) = -r) := by
  have heN : x.natAbs^2 + y.natAbs^2 + z.natAbs^2 = n := by
    zify; simpa only [sq_abs] using he
  obtain ⟨r, hx, hy, hz⟩ := q3_forced_21 near hm7 hm3 hn9 heN
  have pm (v : ℤ) (hv : ((v.natAbs : ℕ) : ZMod 21) = r ∨ ((v.natAbs : ℕ) : ZMod 21) = -r) :
      (v : ZMod 21) = r ∨ (v : ZMod 21) = -r := by
    rcases natAbs_cast_pm 21 v with e | e
    · rwa [← e]
    · rcases hv with h | h
      · exact Or.inr (by rw [e] at h; linear_combination -h)
      · exact Or.inl (by rw [e] at h; linear_combination -h)
  exact ⟨r, pm x hx, pm y hy, pm z hz⟩

-- Projective normalization & conic coverage for ANY odd prime q!
private def pnorm {q : ℕ} (v : ZMod q × ZMod q × ZMod q) : ZMod q × ZMod q × ZMod q :=
  if v.1 ≠ 0 then (1, v.2.1 * v.1⁻¹, v.2.2 * v.1⁻¹)
  else if v.2.1 ≠ 0 then (0, 1, v.2.2 * v.2.1⁻¹)
  else (0, 0, 1)

private theorem pnorm_idem {q : ℕ} [Fact q.Prime] (v : ZMod q × ZMod q × ZMod q) : pnorm (pnorm v) = pnorm v := by
  unfold pnorm
  by_cases h1 : v.1 ≠ 0
  · rw [if_pos h1]; dsimp; rw [if_pos (one_ne_zero : (1 : ZMod q) ≠ 0)]; simp
  · by_cases h2 : v.2.1 ≠ 0
    · rw [if_neg h1, if_pos h2]; dsimp; rw [if_neg (not_not.mpr rfl), if_pos (one_ne_zero : (1 : ZMod q) ≠ 0)]; simp
    · rw [if_neg h1, if_neg h2]; dsimp; rw [if_neg (not_not.mpr rfl), if_neg (not_not.mpr rfl)]

private theorem pnorm_ne_zero {q : ℕ} [Fact q.Prime] (v : ZMod q × ZMod q × ZMod q) : pnorm v ≠ 0 := by
  unfold pnorm
  by_cases h1 : v.1 ≠ 0
  · rw [if_pos h1]; intro h; exact one_ne_zero (congrArg Prod.fst h)
  · by_cases h2 : v.2.1 ≠ 0
    · rw [if_neg h1, if_pos h2]; intro h; exact one_ne_zero (congrArg (fun x => x.2.1) h)
    · rw [if_neg h1, if_neg h2]; intro h; exact one_ne_zero (congrArg (fun x => x.2.2) h)

private theorem pnorm_eq_iff {q : ℕ} [Fact q.Prime]
    {a b : ZMod q × ZMod q × ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) :
    pnorm a = pnorm b ↔ ∃ t : ZMod q, t ≠ 0 ∧ a = (t * b.1, t * b.2.1, t * b.2.2) := by
  constructor
  · intro he
    unfold pnorm at he
    by_cases ha1 : a.1 ≠ 0 <;> by_cases hb1 : b.1 ≠ 0
    · rw [if_pos ha1, if_pos hb1] at he
      have h2 : a.2.1 * a.1⁻¹ = b.2.1 * b.1⁻¹ := congrArg (fun x : ZMod q × ZMod q × ZMod q => x.2.1) he
      have h3 : a.2.2 * a.1⁻¹ = b.2.2 * b.1⁻¹ := congrArg (fun x : ZMod q × ZMod q × ZMod q => x.2.2) he
      refine ⟨a.1 * b.1⁻¹, mul_ne_zero ha1 (inv_ne_zero hb1), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · simp [hb1]
      · dsimp; have := congrArg (· * a.1) h2; simp only [mul_assoc, inv_mul_cancel₀ ha1, mul_one] at this; linear_combination this
      · dsimp; have := congrArg (· * a.1) h3; simp only [mul_assoc, inv_mul_cancel₀ ha1, mul_one] at this; linear_combination this
    · rw [if_pos ha1, if_neg hb1] at he; split_ifs at he <;> simp at he
    · rw [if_neg ha1, if_pos hb1] at he; split_ifs at he <;> simp at he
    · push Not at ha1 hb1
      have ha1' : ¬ a.1 ≠ 0 := by simp [ha1]
      have hb1' : ¬ b.1 ≠ 0 := by simp [hb1]
      rw [if_neg ha1', if_neg hb1'] at he
      by_cases ha2 : a.2.1 ≠ 0 <;> by_cases hb2 : b.2.1 ≠ 0
      · rw [if_pos ha2, if_pos hb2] at he
        have h3 : a.2.2 * a.2.1⁻¹ = b.2.2 * b.2.1⁻¹ := by simpa [Prod.ext_iff] using he
        refine ⟨a.2.1 * b.2.1⁻¹, mul_ne_zero ha2 (inv_ne_zero hb2), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
        · simp [ha1, hb1]
        · simp [hb2]
        · dsimp; have := congrArg (· * a.2.1) h3; simp only [mul_assoc, inv_mul_cancel₀ ha2, mul_one] at this; linear_combination this
      · rw [if_pos ha2, if_neg hb2] at he; simp at he
      · rw [if_neg ha2, if_pos hb2] at he; simp at he
      · push Not at ha2 hb2
        have ha3 : a.2.2 ≠ 0 := fun h => ha (Prod.ext ha1 (Prod.ext ha2 h))
        have hb3 : b.2.2 ≠ 0 := fun h => hb (Prod.ext hb1 (Prod.ext hb2 h))
        refine ⟨a.2.2 * b.2.2⁻¹, mul_ne_zero ha3 (inv_ne_zero hb3), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
        · simp [ha1, hb1]
        · simp [ha2, hb2]
        · simp [hb3]
  · rintro ⟨t, ht, rfl⟩
    unfold pnorm
    by_cases hb1 : b.1 ≠ 0
    · have htb1 : t * b.1 ≠ 0 := mul_ne_zero ht hb1
      rw [if_pos htb1, if_pos hb1]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp; field_simp [ht, hb1]
      · dsimp; field_simp [ht, hb1]
    · push Not at hb1
      have htb1 : ¬ t * b.1 ≠ 0 := by simp [hb1]
      have hb1' : ¬ b.1 ≠ 0 := by simp [hb1]
      rw [if_neg htb1, if_neg hb1']
      by_cases hb2 : b.2.1 ≠ 0
      · have htb2 : t * b.2.1 ≠ 0 := mul_ne_zero ht hb2
        rw [if_pos htb2, if_pos hb2]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        dsimp; field_simp [ht, hb2]
      · push Not at hb2
        have htb2 : ¬ t * b.2.1 ≠ 0 := by simp [hb2]
        have hb2' : ¬ b.2.1 ≠ 0 := by simp [hb2]
        rw [if_neg htb2, if_neg hb2']

private theorem isotropic_cover {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (U : List (ZMod q × ZMod q × ZMod q))
    (hcard : (U.map pnorm).toFinset.card = q + 1)
    (hiso : ∀ u ∈ U, u ≠ 0 ∧ u.1^2 + u.2.1^2 + u.2.2^2 = 0)
    (u0 v0 w0 : ZMod q × ZMod q × ZMod q)
    (hu0 : u0 ∈ U)
    (hf1 : u0.1^2 + u0.2.1^2 + u0.2.2^2 = 0)
    (hf2 : v0.1^2 + v0.2.1^2 + v0.2.2^2 = 0)
    (hf3 : w0.1^2 + w0.2.1^2 + w0.2.2^2 = -1)
    (hd12 : u0.1 * v0.1 + u0.2.1 * v0.2.1 + u0.2.2 * v0.2.2 = 1)
    (hd13 : u0.1 * w0.1 + u0.2.1 * w0.2.1 + u0.2.2 * w0.2.2 = 0)
    (hd23 : v0.1 * w0.1 + v0.2.1 * w0.2.1 + v0.2.2 * w0.2.2 = 0)
    {w : ZMod q × ZMod q × ZMod q} (hw : w ≠ 0) (hwiso : w.1^2 + w.2.1^2 + w.2.2^2 = 0) :
    ∃ u ∈ U, pnorm u = pnorm w := by
  classical
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hdv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by rw [Nat.cast_ofNat]; exact h2)
    have hp := (Fact.out : q.Prime).two_le
    have := Nat.le_of_dvd (by decide) hdv
    omega
  let S : Finset (ZMod q × ZMod q × ZMod q) := (U.map pnorm).toFinset
  have hSU : S.card = q + 1 := hcard
  have hw_in : pnorm w ∈ S := by
    let C : Finset (ZMod q × ZMod q × ZMod q) :=
      Finset.univ.filter (fun p => p ≠ 0 ∧ p.1^2 + p.2.1^2 + p.2.2^2 = 0 ∧ pnorm p = p)
    have hsub : S ⊆ C := by
      intro p hp
      have : ∃ u ∈ U, pnorm u = p := by simpa [S] using hp
      obtain ⟨u, hu, rfl⟩ := this
      obtain ⟨hunz, hu0'⟩ := hiso u hu
      have hpnorm_nz : pnorm u ≠ 0 := pnorm_ne_zero u
      obtain ⟨t, ht, heq⟩ := (pnorm_eq_iff hunz hpnorm_nz).mp (pnorm_idem u).symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpnorm_nz, ?_, pnorm_idem u⟩
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun x : ZMod q × ZMod q × ZMod q => x.2.1) heq
      have h3 := congrArg (fun x : ZMod q × ZMod q × ZMod q => x.2.2) heq
      dsimp at h1 h2 h3
      have hsq : t^2 * ((pnorm u).1^2 + (pnorm u).2.1^2 + (pnorm u).2.2^2) = 0 := by
        rw [← hu0', h1, h2, h3]; ring
      exact (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 ht)
    have hCcard : C.card ≤ q + 1 := by
      let dot (a b : ZMod q × ZMod q × ZMod q) : ZMod q := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
      have span_eq (p : ZMod q × ZMod q × ZMod q) :
          ∃ α β γ : ZMod q,
            p = (α * u0.1 + β * v0.1 + γ * w0.1,
                 α * u0.2.1 + β * v0.2.1 + γ * w0.2.1,
                 α * u0.2.2 + β * v0.2.2 + γ * w0.2.2) := by
        refine ⟨dot p v0, dot p u0, -dot p w0, ?_⟩
        let M : Matrix (Fin 3) (Fin 3) (ZMod q) := Matrix.of fun i j =>
          if i.val = 0 then (if j.val = 0 then u0.1 else if j.val = 1 then u0.2.1 else u0.2.2)
          else if i.val = 1 then (if j.val = 0 then v0.1 else if j.val = 1 then v0.2.1 else v0.2.2)
          else (if j.val = 0 then w0.1 else if j.val = 1 then w0.2.1 else w0.2.2)
        let N : Matrix (Fin 3) (Fin 3) (ZMod q) := Matrix.of fun i j =>
          if j.val = 0 then (if i.val = 0 then v0.1 else if i.val = 1 then v0.2.1 else v0.2.2)
          else if j.val = 1 then (if i.val = 0 then u0.1 else if i.val = 1 then u0.2.1 else u0.2.2)
          else -(if i.val = 0 then w0.1 else if i.val = 1 then w0.2.1 else w0.2.2)
        have hMN : M * N = 1 := by
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          fin_cases i <;> fin_cases j <;> simp [M, N]
          · linear_combination hd12
          · linear_combination hf1
          · linear_combination -hd13
          · linear_combination hf2
          · linear_combination hd12
          · linear_combination -hd23
          · linear_combination hd23
          · linear_combination hd13
          · linear_combination -hf3
        have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
        let vp : Fin 3 → ZMod q := fun i =>
          if i.val = 0 then p.1 else if i.val = 1 then p.2.1 else p.2.2
        have hv' : N.mulVec (M.mulVec vp) = vp := by
          have := congrArg (fun A : Matrix (Fin 3) (Fin 3) (ZMod q) => A.mulVec vp) hNM
          simpa [Matrix.mulVec_mulVec] using this
        have h0 := congrFun hv' 0
        have h1 := congrFun hv' 1
        have h2 := congrFun hv' 2
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, N, vp] at h0 h1 h2
        dsimp [dot]
        exact Prod.ext (by linear_combination -h0) (Prod.ext (by linear_combination -h1) (by linear_combination -h2))
      have dot_iso (α β γ : ZMod q) :
          let p := (α * u0.1 + β * v0.1 + γ * w0.1,
                    α * u0.2.1 + β * v0.2.1 + γ * w0.2.1,
                    α * u0.2.2 + β * v0.2.2 + γ * w0.2.2)
          p.1^2 + p.2.1^2 + p.2.2^2 = 2 * α * β - γ^2 := by
        dsimp
        linear_combination α^2 * hf1 + β^2 * hf2 + γ^2 * hf3 + 2 * α * β * hd12 + 2 * α * γ * hd13 + 2 * β * γ * hd23
      let f (p : ZMod q × ZMod q × ZMod q) : ZMod q := dot p w0 * (dot p u0)⁻¹
      have hne_dot (p : ZMod q × ZMod q × ZMod q) (hp : p ∈ C) (hne : p ≠ pnorm u0) : dot p u0 ≠ 0 := by
        intro hd0
        obtain ⟨_, hpnz, hpiso, hpn⟩ := Finset.mem_filter.mp hp
        obtain ⟨α, β, γ, rfl⟩ := span_eq p
        have hβ : β = 0 := by
          have hdu : dot (α * u0.1 + β * v0.1 + γ * w0.1, α * u0.2.1 + β * v0.2.1 + γ * w0.2.1, α * u0.2.2 + β * v0.2.2 + γ * w0.2.2) u0 = β := by
            dsimp [dot]; linear_combination α * hf1 + β * hd12 + γ * hd13
          rw [hdu] at hd0; exact hd0
        subst hβ
        have hγ2 : γ^2 = 0 := by
          have := dot_iso α 0 γ; dsimp at this; rw [hpiso] at this; linear_combination this
        have hγ : γ = 0 := pow_eq_zero_iff (n := 2) (by decide) |>.mp hγ2
        subst hγ
        have hα : α ≠ 0 := by intro h; subst h; simp at hpnz
        have heq := (pnorm_eq_iff (a := (α * u0.1 + 0 * v0.1 + 0 * w0.1, α * u0.2.1 + 0 * v0.2.1 + 0 * w0.2.1, α * u0.2.2 + 0 * v0.2.2 + 0 * w0.2.2)) (b := u0) hpnz (hiso u0 hu0).1).mpr ⟨α, hα, by simp⟩
        rw [hpn] at heq
        exact hne heq
      have hinj : Set.InjOn f (C.erase (pnorm u0) : Set (ZMod q × ZMod q × ZMod q)) := by
        intro p hp p' hp' hfeq
        have hp_ne : p ≠ pnorm u0 := (Finset.mem_erase.mp hp).1
        have hp'_ne : p' ≠ pnorm u0 := (Finset.mem_erase.mp hp').1
        have hpC := (Finset.mem_erase.mp hp).2
        have hp'C := (Finset.mem_erase.mp hp').2
        have hb := hne_dot p hpC hp_ne
        have hb' := hne_dot p' hp'C hp'_ne
        obtain ⟨_, hpnz, hpiso, hpn⟩ := Finset.mem_filter.mp hpC
        obtain ⟨_, hp'nz, hp'iso, hp'n⟩ := Finset.mem_filter.mp hp'C
        obtain ⟨α, β, γ, rfl⟩ := span_eq p
        obtain ⟨α', β', γ', rfl⟩ := span_eq p'
        have hdu : dot (α * u0.1 + β * v0.1 + γ * w0.1, α * u0.2.1 + β * v0.2.1 + γ * w0.2.1, α * u0.2.2 + β * v0.2.2 + γ * w0.2.2) u0 = β := by
          dsimp [dot]; linear_combination α * hf1 + β * hd12 + γ * hd13
        have hdw : dot (α * u0.1 + β * v0.1 + γ * w0.1, α * u0.2.1 + β * v0.2.1 + γ * w0.2.1, α * u0.2.2 + β * v0.2.2 + γ * w0.2.2) w0 = -γ := by
          dsimp [dot]; linear_combination α * hd13 + β * hd23 + γ * hf3
        have hdu' : dot (α' * u0.1 + β' * v0.1 + γ' * w0.1, α' * u0.2.1 + β' * v0.2.1 + γ' * w0.2.1, α' * u0.2.2 + β' * v0.2.2 + γ' * w0.2.2) u0 = β' := by
          dsimp [dot]; linear_combination α' * hf1 + β' * hd12 + γ' * hd13
        have hdw' : dot (α' * u0.1 + β' * v0.1 + γ' * w0.1, α' * u0.2.1 + β' * v0.2.1 + γ' * w0.2.1, α' * u0.2.2 + β' * v0.2.2 + γ' * w0.2.2) w0 = -γ' := by
          dsimp [dot]; linear_combination α' * hd13 + β' * hd23 + γ' * hf3
        dsimp [f] at hfeq
        rw [hdu, hdw, hdu', hdw'] at hfeq
        rw [hdu] at hb; rw [hdu'] at hb'
        set t : ZMod q := β * β'⁻¹
        have ht : t ≠ 0 := mul_ne_zero hb (inv_ne_zero hb')
        have hβeq : β = t * β' := by simp [t, hb']
        have hγeq : γ = t * γ' := by
          have := congrArg (· * β) hfeq
          simp only [mul_assoc, inv_mul_cancel₀ hb, mul_one] at this
          linear_combination -this
        have hαeq : α = t * α' := by
          have e1 : 2 * α * β = γ^2 := by have := dot_iso α β γ; dsimp at this; rw [hpiso] at this; linear_combination -this
          have e2 : 2 * α' * β' = γ'^2 := by have := dot_iso α' β' γ'; dsimp at this; rw [hp'iso] at this; linear_combination -this
          have hmul : (2 * β) * α = (2 * β) * (t * α') := by
            calc (2 * β) * α = 2 * α * β := by ring
            _ = γ^2 := e1
            _ = t^2 * γ'^2 := by rw [hγeq]; ring
            _ = t^2 * (2 * α' * β') := by rw [e2]
            _ = (2 * (t * β')) * (t * α') := by ring
            _ = (2 * β) * (t * α') := by rw [← hβeq]
          exact mul_left_cancel₀ (mul_ne_zero h2ne hb) hmul
        have hprop := (pnorm_eq_iff hpnz hp'nz).mpr ⟨t, ht, by
          rw [hαeq, hβeq, hγeq]
          exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))⟩
        rwa [hpn, hp'n] at hprop
      have hcard_er : (C.erase (pnorm u0)).card ≤ q := by
        calc (C.erase (pnorm u0)).card
            ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
          _ = q := ZMod.card q
      have hmem0 : pnorm u0 ∈ C := hsub (by simpa [S] using List.mem_map_of_mem (f := pnorm) hu0)
      have := Finset.card_erase_add_one hmem0
      omega
    have hSC : S = C := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [hSC]
    have hpnz : pnorm w ≠ 0 := pnorm_ne_zero w
    obtain ⟨t, ht, heq⟩ := (pnorm_eq_iff hw hpnz).mp (pnorm_idem w).symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpnz, ?_, pnorm_idem w⟩
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x : ZMod q × ZMod q × ZMod q => x.2.1) heq
    have h3 := congrArg (fun x : ZMod q × ZMod q × ZMod q => x.2.2) heq
    dsimp at h1 h2 h3
    have hsq : t^2 * ((pnorm w).1^2 + (pnorm w).2.1^2 + (pnorm w).2.2^2) = 0 := by
      rw [← hwiso, h1, h2, h3]; ring
    exact (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 ht)
  simpa [S] using hw_in

-- Pure-integer cross-product check implies pnorm Nodup (avoids ZMod inv in decide!)
private theorem cross_ne_zero_implies_pnorm_ne {q : ℕ} [Fact q.Prime]
    {a b : ℤ × ℤ × ℤ}
    (ha : ((a.1 : ZMod q), (a.2.1 : ZMod q), (a.2.2 : ZMod q)) ≠ 0)
    (hb : ((b.1 : ZMod q), (b.2.1 : ZMod q), (b.2.2 : ZMod q)) ≠ 0)
    (hc : (a.2.1 * b.2.2 - a.2.2 * b.2.1) % (q : ℤ) ≠ 0 ∨
          (a.2.2 * b.1 - a.1 * b.2.2) % (q : ℤ) ≠ 0 ∨
          (a.1 * b.2.1 - a.2.1 * b.1) % (q : ℤ) ≠ 0) :
    pnorm ((a.1 : ZMod q), (a.2.1 : ZMod q), (a.2.2 : ZMod q)) ≠
    pnorm ((b.1 : ZMod q), (b.2.1 : ZMod q), (b.2.2 : ZMod q)) := by
  intro he
  obtain ⟨t, _, hprop⟩ := (pnorm_eq_iff ha hb).mp he
  have h1 : (a.1 : ZMod q) = t * b.1 := congrArg Prod.fst hprop
  have h2 : (a.2.1 : ZMod q) = t * b.2.1 := congrArg (fun x : ZMod q × ZMod q × ZMod q => x.2.1) hprop
  have h3 : (a.2.2 : ZMod q) = t * b.2.2 := congrArg (fun x : ZMod q × ZMod q × ZMod q => x.2.2) hprop
  have dz (u : ℤ) (hu : (u : ZMod q) = 0) : u % (q : ℤ) = 0 :=
    Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd u q).mp hu)
  rcases hc with h | h | h
  · exact h (dz _ (by push_cast; rw [h2, h3]; ring))
  · exact h (dz _ (by push_cast; rw [h3, h1]; ring))
  · exact h (dz _ (by push_cast; rw [h1, h2]; ring))

private def crossNZ (q : ℤ) (a b : ℤ × ℤ × ℤ) : Bool :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1) % q != 0 ||
  (a.2.2 * b.1 - a.1 * b.2.2) % q != 0 ||
  (a.1 * b.2.1 - a.2.1 * b.1) % q != 0

private theorem cover_from_pairwise {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (U : List (ℤ × ℤ × ℤ))
    (hlen : U.length = q + 1)
    (hiso : ∀ u ∈ U, u.1^2 + u.2.1^2 + u.2.2^2 = 2 * (q : ℤ) ∧
      (u.1 % (q : ℤ) ≠ 0 ∨ u.2.1 % (q : ℤ) ≠ 0 ∨ u.2.2 % (q : ℤ) ≠ 0))
    (hpw : U.Pairwise (fun a b => crossNZ q a b = true))
    (u0 v0 w0 : ZMod q × ZMod q × ZMod q)
    (hu0 : u0 ∈ U.map (fun u : ℤ × ℤ × ℤ => ((u.1 : ZMod q), (u.2.1 : ZMod q), (u.2.2 : ZMod q))))
    (hf1 : u0.1^2 + u0.2.1^2 + u0.2.2^2 = 0)
    (hf2 : v0.1^2 + v0.2.1^2 + v0.2.2^2 = 0)
    (hf3 : w0.1^2 + w0.2.1^2 + w0.2.2^2 = -1)
    (hd12 : u0.1 * v0.1 + u0.2.1 * v0.2.1 + u0.2.2 * v0.2.2 = 1)
    (hd13 : u0.1 * w0.1 + u0.2.1 * w0.2.1 + u0.2.2 * w0.2.2 = 0)
    (hd23 : v0.1 * w0.1 + v0.2.1 * w0.2.1 + v0.2.2 * w0.2.2 = 0)
    {x y z : ℤ} (hsq : IsSquare (-((x : ZMod q)^2 + (y : ZMod q)^2 + (z : ZMod q)^2)))
    (hnz : ((x : ZMod q), (y : ZMod q), (z : ZMod q)) ≠ 0) :
    ∃ u ∈ U, (q : ℤ) ∣ u.1 * x + u.2.1 * y + u.2.2 * z := by
  have hiso_nz (u : ℤ × ℤ × ℤ) (hu : u ∈ U) : ((u.1 : ZMod q), (u.2.1 : ZMod q), (u.2.2 : ZMod q)) ≠ 0 := by
    intro h0
    have h1 : (u.1 : ZMod q) = 0 := congrArg Prod.fst h0
    have h2 : (u.2.1 : ZMod q) = 0 := congrArg (fun p : ZMod q × ZMod q × ZMod q => p.2.1) h0
    have h3 : (u.2.2 : ZMod q) = 0 := congrArg (fun p : ZMod q × ZMod q × ZMod q => p.2.2) h0
    have d1 := Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd u.1 q).mp h1)
    have d2 := Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd u.2.1 q).mp h2)
    have d3 := Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd u.2.2 q).mp h3)
    rcases (hiso u hu).2 with r | r | r <;> contradiction
  let f : ℤ × ℤ × ℤ → ZMod q × ZMod q × ZMod q := fun u => pnorm ((u.1 : ZMod q), (u.2.1 : ZMod q), (u.2.2 : ZMod q))
  have hnd : (U.map f).Nodup := by
    refine List.pairwise_map.mpr (hpw.imp_of_mem ?_)
    intro a b ha hb hc
    simp only [crossNZ, Bool.or_eq_true, bne_iff_ne] at hc
    exact cross_ne_zero_implies_pnorm_ne (hiso_nz a ha) (hiso_nz b hb) (by rcases hc with (h|h)|h <;> tauto)
  have hcard : (U.map f).toFinset.card = q + 1 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  obtain ⟨s, hs⟩ := hsq
  have hsum : (x : ZMod q)^2 + (y : ZMod q)^2 + (z : ZMod q)^2 + s^2 = 0 := by linear_combination -hs
  have hex_w : ∃ w : ZMod q × ZMod q × ZMod q,
      w ≠ 0 ∧ w.1^2 + w.2.1^2 + w.2.2^2 = 0 ∧
      w.1 * (x : ZMod q) + w.2.1 * (y : ZMod q) + w.2.2 * (z : ZMod q) = 0 := by
    have hpair : (x : ZMod q)^2 + (y : ZMod q)^2 ≠ 0 ∨
                 (y : ZMod q)^2 + (z : ZMod q)^2 ≠ 0 ∨
                 (z : ZMod q)^2 + (x : ZMod q)^2 ≠ 0 := by
      by_contra! hall
      have h2ne : (2 : ZMod q) ≠ 0 := by
        intro h2
        have hdv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by rw [Nat.cast_ofNat]; exact h2)
        have hp := (Fact.out : q.Prime).two_le
        have := Nat.le_of_dvd (by decide) hdv
        omega
      have h2s : (2 : ZMod q) * ((x : ZMod q)^2 + (y : ZMod q)^2 + (z : ZMod q)^2) = 0 := by
        linear_combination hall.1 + hall.2.1 + hall.2.2
      have h0 := (mul_eq_zero.mp h2s).resolve_left h2ne
      have hx0 : (x : ZMod q) = 0 := (pow_eq_zero_iff (n := 2) (by decide)).mp (by linear_combination h0 - hall.2.1)
      have hy0 : (y : ZMod q) = 0 := (pow_eq_zero_iff (n := 2) (by decide)).mp (by linear_combination h0 - hall.2.2)
      have hz0 : (z : ZMod q) = 0 := (pow_eq_zero_iff (n := 2) (by decide)).mp (by linear_combination h0 - hall.1)
      exact hnz (Prod.ext hx0 (Prod.ext hy0 hz0))
    rcases hpair with hxy | hyz | hzx
    · refine ⟨((x : ZMod q) * z + y * s, y * z - x * s, -(x^2 + y^2)), ?_, ?_, ?_⟩
      · intro h; apply hxy; have h3 := congrArg (fun p : ZMod q × ZMod q × ZMod q => p.2.2) h; dsimp at h3; linear_combination -h3
      · dsimp; linear_combination ((x : ZMod q)^2 + (y : ZMod q)^2) * hsum
      · dsimp; ring
    · refine ⟨(-(y^2 + z^2), (y : ZMod q) * x + z * s, z * x - y * s), ?_, ?_, ?_⟩
      · intro h; apply hyz; have h1 := congrArg Prod.fst h; dsimp at h1; linear_combination -h1
      · dsimp; linear_combination ((y : ZMod q)^2 + (z : ZMod q)^2) * hsum
      · dsimp; ring
    · refine ⟨((x : ZMod q) * y - z * s, -(z^2 + x^2), z * y + x * s), ?_, ?_, ?_⟩
      · intro h; apply hzx; have h2 := congrArg (fun p : ZMod q × ZMod q × ZMod q => p.2.1) h; dsimp at h2; linear_combination -h2
      · dsimp; linear_combination ((z : ZMod q)^2 + (x : ZMod q)^2) * hsum
      · dsimp; ring
  obtain ⟨w, hwnz, hwiso, hwdot⟩ := hex_w
  let UZ := U.map (fun u : ℤ × ℤ × ℤ => ((u.1 : ZMod q), (u.2.1 : ZMod q), (u.2.2 : ZMod q)))
  have hcardZ : (UZ.map pnorm).toFinset.card = q + 1 := by
    have : UZ.map pnorm = U.map f := by rw [List.map_map]; rfl
    rwa [this]
  have hisoZ : ∀ u ∈ UZ, u ≠ 0 ∧ u.1^2 + u.2.1^2 + u.2.2^2 = 0 := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    refine ⟨hiso_nz a ha, ?_⟩
    have := congrArg (fun v : ℤ => (v : ZMod q)) (hiso a ha).1
    push_cast at this; simpa using this
  obtain ⟨uZ, huZ, hp⟩ := isotropic_cover hq2 UZ hcardZ hisoZ u0 v0 w0 hu0 hf1 hf2 hf3 hd12 hd13 hd23 hwnz hwiso
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp huZ
  obtain ⟨t, _, heq⟩ := (pnorm_eq_iff (hiso_nz u hu) hwnz).mp hp
  refine ⟨u, hu, (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_⟩
  push_cast
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg (fun p : ZMod q × ZMod q × ZMod q => p.2.1) heq
  have h3 := congrArg (fun p : ZMod q × ZMod q × ZMod q => p.2.2) heq
  dsimp at h1 h2 h3
  rw [h1, h2, h3]
  linear_combination t * hwdot

private def checkBreak (_q m qinv : ℕ) (U : List (ℤ × ℤ × ℤ)) : Bool :=
  let sgn : List ℤ := [1, -1]
  U.all (fun u =>
    sgn.all (fun a1 => sgn.all (fun a2 => sgn.all (fun a3 =>
      let dot := u.1 * a1 + u.2.1 * a2 + u.2.2 * a3
      let t := ((qinv : ℤ) * dot) % (m : ℤ)
      let y1 := (a1 - t * u.1) % (m : ℤ)
      let y2 := (a2 - t * u.2.1) % (m : ℤ)
      let y3 := (a3 - t * u.2.2) % (m : ℤ)
      let ny2 := (-(a2 - t * u.2.1)) % (m : ℤ)
      let ny3 := (-(a3 - t * u.2.2)) % (m : ℤ)
      !((y1 == y2 || y1 == ny2) && (y2 == y3 || y2 == ny3))))))

private theorem refl_breaks_mod {n q m qinv : ℕ} [NeZero m] (U : List (ℤ × ℤ × ℤ)) (hneU : U ≠ [])
    (hcover : ∀ x y z : ℤ, IsSquare (-((x : ZMod q)^2 + (y : ZMod q)^2 + (z : ZMod q)^2)) →
      ((x : ZMod q), (y : ZMod q), (z : ZMod q)) ≠ 0 →
      ∃ u ∈ U, (q : ℤ) ∣ u.1 * x + u.2.1 * y + u.2.2 * z)
    (hnorm : ∀ u ∈ U, u.1^2 + u.2.1^2 + u.2.2^2 = 2 * (q : ℤ))
    (hbad : ∀ x y z : ℤ, x^2 + y^2 + z^2 = n →
      ∃ r : ZMod m,
        ((x : ZMod m) = r ∨ (x : ZMod m) = -r) ∧
        ((y : ZMod m) = r ∨ (y : ZMod m) = -r) ∧
        ((z : ZMod m) = r ∨ (z : ZMod m) = -r))
    (hqinv : (qinv : ℤ) * (q : ℤ) % (m : ℤ) = 1 % (m : ℤ))
    (hnm : ∀ x y z : ℤ, x^2 + y^2 + z^2 = n →
      ∀ r : ZMod m,
        ((x : ZMod m) = r ∨ (x : ZMod m) = -r) →
        ((y : ZMod m) = r ∨ (y : ZMod m) = -r) →
        ((z : ZMod m) = r ∨ (z : ZMod m) = -r) → IsUnit r)
    (hbrk : checkBreak q m qinv U = true)
    (hsq_n : IsSquare (-(n : ZMod q)))
    (hex : ∃ x, Rep n x) : False := by
  obtain ⟨y0, z0, he0⟩ := (h_rep hex).1
  set x : ℤ := (h n : ℤ)
  have he : x^2 + y0^2 + z0^2 = (n : ℤ) := by simpa [x] using he0.symm
  have hgetu : ∃ u ∈ U, (q : ℤ) ∣ u.1 * x + u.2.1 * y0 + u.2.2 * z0 := by
    by_cases hnz : ((x : ZMod q), (y0 : ZMod q), (z0 : ZMod q)) = 0
    · obtain ⟨u, hu⟩ : ∃ u, u ∈ U := by
        cases hU : U with
        | nil => exact absurd hU hneU
        | cons a as => exact ⟨a, List.mem_cons_self⟩
      refine ⟨u, hu, (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_⟩
      have h1 : (x : ZMod q) = 0 := congrArg Prod.fst hnz
      have h2 : (y0 : ZMod q) = 0 := congrArg (fun p : ZMod q × ZMod q × ZMod q => p.2.1) hnz
      have h3 : (z0 : ZMod q) = 0 := congrArg (fun p : ZMod q × ZMod q × ZMod q => p.2.2) hnz
      push_cast; simp [h1, h2, h3]
    · apply hcover x y0 z0 _ hnz
      have : (x : ZMod q)^2 + (y0 : ZMod q)^2 + (z0 : ZMod q)^2 = (n : ZMod q) := by
        have := congrArg (fun t : ℤ => (t : ZMod q)) he
        simpa using this
      rw [this]; exact hsq_n
  obtain ⟨u, hu, hd⟩ := hgetu
  obtain ⟨k, hk, he'⟩ := refl_step (hnorm u hu) he hd
  obtain ⟨r, hx, hy, hz⟩ := hbad x y0 z0 he
  obtain ⟨r', hx', hy', hz'⟩ := hbad (x - k * u.1) (y0 - k * u.2.1) (z0 - k * u.2.2) he'
  obtain ⟨ur, hur⟩ := hnm x y0 z0 he r hx hy hz
  have hinv_q : ((qinv : ℤ) : ZMod m) * (q : ZMod m) = 1 := by
    have := congrArg (fun v : ℤ => (v : ZMod m)) hqinv
    have e1 : (((qinv : ℤ) * (q : ℤ) % (m : ℤ) : ℤ) : ZMod m) = ((qinv : ℤ) : ZMod m) * (q : ZMod m) := by
      have hm := Int.mul_ediv_add_emod ((qinv : ℤ) * (q : ℤ)) (m : ℤ)
      have := congrArg (fun v : ℤ => (v : ZMod m)) hm
      push_cast at this; simp
    have e2 : (((1 : ℤ) % (m : ℤ) : ℤ) : ZMod m) = 1 := by
      have hm := Int.mul_ediv_add_emod (1 : ℤ) (m : ℤ)
      have := congrArg (fun v : ℤ => (v : ZMod m)) hm
      push_cast at this; simp
    rw [e1, e2] at this; exact this
  have mk_s (v : ℤ) (hv : (v : ZMod m) = r ∨ (v : ZMod m) = -r) :
      ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ (v : ZMod m) = (a : ZMod m) * r := by
    rcases hv with e | e
    · exact ⟨1, Or.inl rfl, by simp [e]⟩
    · exact ⟨-1, Or.inr rfl, by simp [e]⟩
  obtain ⟨a1, ha1, eq1⟩ := mk_s x hx
  obtain ⟨a2, ha2, eq2⟩ := mk_s y0 hy
  obtain ⟨a3, ha3, eq3⟩ := mk_s z0 hz
  set t : ℤ := ((qinv : ℤ) * (u.1 * a1 + u.2.1 * a2 + u.2.2 * a3)) % (m : ℤ)
  have htZ : (t : ZMod m) = ((qinv : ℤ) : ZMod m) * ((u.1 : ZMod m) * a1 + (u.2.1 : ZMod m) * a2 + (u.2.2 : ZMod m) * a3) := by
    have hm := Int.mul_ediv_add_emod ((qinv : ℤ) * (u.1 * a1 + u.2.1 * a2 + u.2.2 * a3)) (m : ℤ)
    have := congrArg (fun v : ℤ => (v : ZMod m)) hm
    push_cast at this; simp [t]
  have hkZ : (k : ZMod m) = (t : ZMod m) * r := by
    have hZ : (q : ZMod m) * (k : ZMod m) = ((u.1 : ZMod m) * a1 + (u.2.1 : ZMod m) * a2 + (u.2.2 : ZMod m) * a3) * r := by
      have := congrArg (fun v : ℤ => (v : ZMod m)) hk
      push_cast at this; rw [eq1, eq2, eq3] at this; linear_combination this
    calc (k : ZMod m) = (((qinv : ℤ) : ZMod m) * (q : ZMod m)) * k := by rw [hinv_q, one_mul]
    _ = ((qinv : ℤ) : ZMod m) * ((q : ZMod m) * k) := by ring
    _ = (t : ZMod m) * r := by rw [hZ, htZ]; ring
  set e : ZMod m := r' * ((ur⁻¹ : (ZMod m)ˣ) : ZMod m)
  have div_r (v : ℤ) (a ui : ℤ) (ev : (v : ZMod m) = (a : ZMod m) * r)
      (hp : ((v - k * ui : ℤ) : ZMod m) = r' ∨ ((v - k * ui : ℤ) : ZMod m) = -r') :
      ((a - t * ui : ℤ) : ZMod m) = e ∨ ((a - t * ui : ℤ) : ZMod m) = -e := by
    push_cast at hp ⊢
    rw [ev, hkZ] at hp
    rcases hp with h | h
    · left
      have : ((a : ZMod m) - (t : ZMod m) * (ui : ZMod m)) * r = r' := by linear_combination h
      calc (a : ZMod m) - (t : ZMod m) * (ui : ZMod m)
          = ((a : ZMod m) - (t : ZMod m) * (ui : ZMod m)) * ((ur * ur⁻¹ : (ZMod m)ˣ) : ZMod m) := by simp
        _ = (((a : ZMod m) - (t : ZMod m) * (ui : ZMod m)) * r) * ((ur⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [Units.val_mul, hur]; ring
        _ = e := by rw [this]
    · right
      have : ((a : ZMod m) - (t : ZMod m) * (ui : ZMod m)) * r = -r' := by linear_combination h
      calc (a : ZMod m) - (t : ZMod m) * (ui : ZMod m)
          = ((a : ZMod m) - (t : ZMod m) * (ui : ZMod m)) * ((ur * ur⁻¹ : (ZMod m)ˣ) : ZMod m) := by simp
        _ = (((a : ZMod m) - (t : ZMod m) * (ui : ZMod m)) * r) * ((ur⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [Units.val_mul, hur]; ring
        _ = -e := by rw [this]; simp [e]
  have hy1 := div_r x a1 u.1 eq1 hx'
  have hy2 := div_r y0 a2 u.2.1 eq2 hy'
  have hy3 := div_r z0 a3 u.2.2 eq3 hz'
  have eq_mod (p s : ℤ) (hp : (p : ZMod m) = (s : ZMod m)) : p % (m : ℤ) = s % (m : ℤ) := by
    have hz : ((p - s : ℤ) : ZMod m) = 0 := by push_cast; exact sub_eq_zero.mpr hp
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (p - s) m).mp hz
    have hps : p = s + (m : ℤ) * c := by linarith
    rw [hps, Int.add_mul_emod_self_left]
  have hc12 : ((a1 - t * u.1 : ℤ) % (m : ℤ) = (a2 - t * u.2.1 : ℤ) % (m : ℤ)) ∨
              ((a1 - t * u.1 : ℤ) % (m : ℤ) = (-(a2 - t * u.2.1) : ℤ) % (m : ℤ)) := by
    rcases hy1 with p1 | p1 <;> rcases hy2 with p2 | p2
    · exact Or.inl (eq_mod _ _ (p1.trans p2.symm))
    · exact Or.inr (eq_mod _ _ (by rw [Int.cast_neg, p1, p2, neg_neg]))
    · exact Or.inr (eq_mod _ _ (by rw [Int.cast_neg, p1, p2]))
    · exact Or.inl (eq_mod _ _ (p1.trans p2.symm))
  have hc23 : ((a2 - t * u.2.1 : ℤ) % (m : ℤ) = (a3 - t * u.2.2 : ℤ) % (m : ℤ)) ∨
              ((a2 - t * u.2.1 : ℤ) % (m : ℤ) = (-(a3 - t * u.2.2) : ℤ) % (m : ℤ)) := by
    rcases hy2 with p2 | p2 <;> rcases hy3 with p3 | p3
    · exact Or.inl (eq_mod _ _ (p2.trans p3.symm))
    · exact Or.inr (eq_mod _ _ (by rw [Int.cast_neg, p2, p3, neg_neg]))
    · exact Or.inr (eq_mod _ _ (by rw [Int.cast_neg, p2, p3]))
    · exact Or.inl (eq_mod _ _ (p2.trans p3.symm))
  have hm_a1 : a1 ∈ ([1, -1] : List ℤ) := by rcases ha1 with rfl|rfl <;> simp
  have hm_a2 : a2 ∈ ([1, -1] : List ℤ) := by rcases ha2 with rfl|rfl <;> simp
  have hm_a3 : a3 ∈ ([1, -1] : List ℤ) := by rcases ha3 with rfl|rfl <;> simp
  have hcb := List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hbrk u hu) a1 hm_a1)
      a2 hm_a2)
    a3 hm_a3
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcb
  rcases hcb with (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rcases hc12 with r | r <;> contradiction
  · rcases hc23 with r | r <;> contradiction

private def U11 : List (ℤ × ℤ × ℤ) :=
[
  (3, 3, 2), (3, 3, -2), (3, -3, 2), (-3, 3, 2), (2, 3, 3), (2, 3, -3),
  (2, -3, 3), (-2, 3, 3), (3, 2, 3), (3, 2, -3), (3, -2, 3), (-3, 2, 3)
]

private def U17 : List (ℤ × ℤ × ℤ) :=
[
  (0, 5, 3), (0, 5, -3), (3, 5, 0), (3, -5, 0), (3, 0, 5), (3, 0, -5),
  (3, 4, 3), (3, 4, -3), (3, -4, 3), (-3, 4, 3), (4, 3, 3), (4, 3, -3),
  (4, -3, 3), (-4, 3, 3), (3, 3, 4), (3, 3, -4), (3, -3, 4), (-3, 3, 4)
]

private def U23 : List (ℤ × ℤ × ℤ) :=
[
  (6, 3, 1), (6, 3, -1), (6, -3, 1), (-6, 3, 1), (1, 6, 3), (1, 6, -3),
  (1, -6, 3), (-1, 6, 3), (3, 1, 6), (3, 1, -6), (3, -1, 6), (-3, 1, 6),
  (1, 3, 6), (1, 3, -6), (1, -3, 6), (-1, 3, 6), (3, 6, 1), (3, 6, -1),
  (3, -6, 1), (-3, 6, 1), (6, 1, 3), (6, 1, -3), (6, -1, 3), (-6, 1, 3)
]

private def U47 : List (ℤ × ℤ × ℤ) :=
[
  (9, 2, 3), (9, 2, -3), (9, -2, 3), (-9, 2, 3), (2, 3, 9), (2, 3, -9),
  (2, -3, 9), (-2, 3, 9), (3, 2, 9), (3, 2, -9), (3, -2, 9), (-3, 2, 9),
  (3, 9, 2), (3, 9, -2), (3, -9, 2), (-3, 9, 2), (2, 9, 3), (2, 9, -3),
  (2, -9, 3), (-2, 9, 3), (9, 3, 2), (9, 3, -2), (9, -3, 2), (-9, 3, 2),
  (6, 7, 3), (6, 7, -3), (6, -7, 3), (-6, 7, 3), (3, 6, 7), (3, 6, -7),
  (3, -6, 7), (-3, 6, 7), (3, 7, 6), (3, 7, -6), (3, -7, 6), (-3, 7, 6),
  (7, 6, 3), (7, 6, -3), (7, -6, 3), (-7, 6, 3), (6, 3, 7), (6, 3, -7),
  (6, -3, 7), (-6, 3, 7), (7, 3, 6), (7, 3, -6), (7, -3, 6), (-7, 3, 6)
]

private theorem U11_len : U11.length = 12 := by decide
private theorem U11_iso : ∀ u ∈ U11, u.1^2 + u.2.1^2 + u.2.2^2 = 2 * (11 : ℤ) ∧ (u.1 % 11 ≠ 0 ∨ u.2.1 % 11 ≠ 0 ∨ u.2.2 % 11 ≠ 0) := by decide
private theorem U11_pw : U11.Pairwise (fun a b => crossNZ 11 a b = true) := by decide
private theorem U11_brk7 : checkBreak 11 7 2 U11 = true := by decide
private theorem U11_norm : ∀ u ∈ U11, u.1^2 + u.2.1^2 + u.2.2^2 = 2 * (11 : ℤ) := fun u hu => (U11_iso u hu).1

private theorem U17_len : U17.length = 18 := by decide
private theorem U17_iso : ∀ u ∈ U17, u.1^2 + u.2.1^2 + u.2.2^2 = 2 * (17 : ℤ) ∧ (u.1 % 17 ≠ 0 ∨ u.2.1 % 17 ≠ 0 ∨ u.2.2 % 17 ≠ 0) := by decide
private theorem U17_pw : U17.Pairwise (fun a b => crossNZ 17 a b = true) := by decide
private theorem U17_brk21 : checkBreak 17 21 5 U17 = true := by decide
private theorem U17_norm : ∀ u ∈ U17, u.1^2 + u.2.1^2 + u.2.2^2 = 2 * (17 : ℤ) := fun u hu => (U17_iso u hu).1

private theorem U23_len : U23.length = 24 := by decide
private theorem U23_iso : ∀ u ∈ U23, u.1^2 + u.2.1^2 + u.2.2^2 = 2 * (23 : ℤ) ∧ (u.1 % 23 ≠ 0 ∨ u.2.1 % 23 ≠ 0 ∨ u.2.2 % 23 ≠ 0) := by decide
private theorem U23_pw : U23.Pairwise (fun a b => crossNZ 23 a b = true) := by decide
private theorem U23_brk7 : checkBreak 23 7 4 U23 = true := by decide
private theorem U23_norm : ∀ u ∈ U23, u.1^2 + u.2.1^2 + u.2.2^2 = 2 * (23 : ℤ) := fun u hu => (U23_iso u hu).1

private theorem U47_len : U47.length = 48 := by decide
private theorem U47_iso : ∀ u ∈ U47, u.1^2 + u.2.1^2 + u.2.2^2 = 2 * (47 : ℤ) ∧ (u.1 % 47 ≠ 0 ∨ u.2.1 % 47 ≠ 0 ∨ u.2.2 % 47 ≠ 0) := by decide
set_option maxRecDepth 4000 in
private theorem U47_pw : U47.Pairwise (fun a b => crossNZ 47 a b = true) := by decide
set_option maxRecDepth 4000 in
private theorem U47_brk21 : checkBreak 47 21 17 U47 = true := by decide
private theorem U47_norm : ∀ u ∈ U47, u.1^2 + u.2.1^2 + u.2.2^2 = 2 * (47 : ℤ) := fun u hu => (U47_iso u hu).1

private theorem U11_mem0 : ((3 : ZMod 11), (3 : ZMod 11), (2 : ZMod 11)) ∈ U11.map (fun u : ℤ × ℤ × ℤ => ((u.1 : ZMod 11), (u.2.1 : ZMod 11), (u.2.2 : ZMod 11))) := by
  exact List.mem_map.mpr ⟨(3, 3, 2), by decide, by decide⟩
private theorem U17_mem0 : ((0 : ZMod 17), (5 : ZMod 17), (3 : ZMod 17)) ∈ U17.map (fun u : ℤ × ℤ × ℤ => ((u.1 : ZMod 17), (u.2.1 : ZMod 17), (u.2.2 : ZMod 17))) := by
  exact List.mem_map.mpr ⟨(0, 5, 3), by decide, by decide⟩
private theorem U23_mem0 : ((6 : ZMod 23), (3 : ZMod 23), (1 : ZMod 23)) ∈ U23.map (fun u : ℤ × ℤ × ℤ => ((u.1 : ZMod 23), (u.2.1 : ZMod 23), (u.2.2 : ZMod 23))) := by
  exact List.mem_map.mpr ⟨(6, 3, 1), by decide, by decide⟩
private theorem U47_mem0 : ((9 : ZMod 47), (2 : ZMod 47), (3 : ZMod 47)) ∈ U47.map (fun u : ℤ × ℤ × ℤ => ((u.1 : ZMod 47), (u.2.1 : ZMod 47), (u.2.2 : ZMod 47))) := by
  exact List.mem_map.mpr ⟨(9, 2, 3), by decide, by decide⟩

private theorem U11_f1 : ((3 : ZMod 11), (3 : ZMod 11), (2 : ZMod 11)).1^2 + ((3 : ZMod 11), (3 : ZMod 11), (2 : ZMod 11)).2.1^2 + ((3 : ZMod 11), (3 : ZMod 11), (2 : ZMod 11)).2.2^2 = 0 := by decide
private theorem U11_f2 : ((2 : ZMod 11), (9 : ZMod 11), (6 : ZMod 11)).1^2 + ((2 : ZMod 11), (9 : ZMod 11), (6 : ZMod 11)).2.1^2 + ((2 : ZMod 11), (9 : ZMod 11), (6 : ZMod 11)).2.2^2 = 0 := by decide
private theorem U11_f3 : ((0 : ZMod 11), (8 : ZMod 11), (10 : ZMod 11)).1^2 + ((0 : ZMod 11), (8 : ZMod 11), (10 : ZMod 11)).2.1^2 + ((0 : ZMod 11), (8 : ZMod 11), (10 : ZMod 11)).2.2^2 = -1 := by decide
private theorem U11_d12 : ((3 : ZMod 11) * 2 + 3 * 9 + 2 * 6) = 1 := by decide
private theorem U11_d13 : ((3 : ZMod 11) * 0 + 3 * 8 + 2 * 10) = 0 := by decide
private theorem U11_d23 : ((2 : ZMod 11) * 0 + 9 * 8 + 6 * 10) = 0 := by decide
private theorem U11_cover : ∀ x y z : ℤ,
    IsSquare (-((x : ZMod 11)^2 + (y : ZMod 11)^2 + (z : ZMod 11)^2)) →
    ((x : ZMod 11), (y : ZMod 11), (z : ZMod 11)) ≠ 0 →
    ∃ u ∈ U11, (11 : ℤ) ∣ u.1 * x + u.2.1 * y + u.2.2 * z := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact fun x y z => cover_from_pairwise (by decide) U11 U11_len U11_iso U11_pw (3, 3, 2) (2, 9, 6) (0, 8, 10)
    U11_mem0 U11_f1 U11_f2 U11_f3 U11_d12 U11_d13 U11_d23

private theorem U17_f1 : ((0 : ZMod 17), (5 : ZMod 17), (3 : ZMod 17)).1^2 + ((0 : ZMod 17), (5 : ZMod 17), (3 : ZMod 17)).2.1^2 + ((0 : ZMod 17), (5 : ZMod 17), (3 : ZMod 17)).2.2^2 = 0 := by decide
private theorem U17_f2 : ((0 : ZMod 17), (12 : ZMod 17), (3 : ZMod 17)).1^2 + ((0 : ZMod 17), (12 : ZMod 17), (3 : ZMod 17)).2.1^2 + ((0 : ZMod 17), (12 : ZMod 17), (3 : ZMod 17)).2.2^2 = 0 := by decide
private theorem U17_f3 : ((13 : ZMod 17), (0 : ZMod 17), (0 : ZMod 17)).1^2 + ((13 : ZMod 17), (0 : ZMod 17), (0 : ZMod 17)).2.1^2 + ((13 : ZMod 17), (0 : ZMod 17), (0 : ZMod 17)).2.2^2 = -1 := by decide
private theorem U17_d12 : ((0 : ZMod 17) * 0 + 5 * 12 + 3 * 3) = 1 := by decide
private theorem U17_d13 : ((0 : ZMod 17) * 13 + 5 * 0 + 3 * 0) = 0 := by decide
private theorem U17_d23 : ((0 : ZMod 17) * 13 + 12 * 0 + 3 * 0) = 0 := by decide
private theorem U17_cover : ∀ x y z : ℤ,
    IsSquare (-((x : ZMod 17)^2 + (y : ZMod 17)^2 + (z : ZMod 17)^2)) →
    ((x : ZMod 17), (y : ZMod 17), (z : ZMod 17)) ≠ 0 →
    ∃ u ∈ U17, (17 : ℤ) ∣ u.1 * x + u.2.1 * y + u.2.2 * z := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact fun x y z => cover_from_pairwise (by decide) U17 U17_len U17_iso U17_pw (0, 5, 3) (0, 12, 3) (13, 0, 0)
    U17_mem0 U17_f1 U17_f2 U17_f3 U17_d12 U17_d13 U17_d23

private theorem U23_f1 : ((6 : ZMod 23), (3 : ZMod 23), (1 : ZMod 23)).1^2 + ((6 : ZMod 23), (3 : ZMod 23), (1 : ZMod 23)).2.1^2 + ((6 : ZMod 23), (3 : ZMod 23), (1 : ZMod 23)).2.2^2 = 0 := by decide
private theorem U23_f2 : ((2 : ZMod 23), (22 : ZMod 23), (15 : ZMod 23)).1^2 + ((2 : ZMod 23), (22 : ZMod 23), (15 : ZMod 23)).2.1^2 + ((2 : ZMod 23), (22 : ZMod 23), (15 : ZMod 23)).2.2^2 = 0 := by decide
private theorem U23_f3 : ((0 : ZMod 23), (4 : ZMod 23), (11 : ZMod 23)).1^2 + ((0 : ZMod 23), (4 : ZMod 23), (11 : ZMod 23)).2.1^2 + ((0 : ZMod 23), (4 : ZMod 23), (11 : ZMod 23)).2.2^2 = -1 := by decide
private theorem U23_d12 : ((6 : ZMod 23) * 2 + 3 * 22 + 1 * 15) = 1 := by decide
private theorem U23_d13 : ((6 : ZMod 23) * 0 + 3 * 4 + 1 * 11) = 0 := by decide
private theorem U23_d23 : ((2 : ZMod 23) * 0 + 22 * 4 + 15 * 11) = 0 := by decide
private theorem U23_cover : ∀ x y z : ℤ,
    IsSquare (-((x : ZMod 23)^2 + (y : ZMod 23)^2 + (z : ZMod 23)^2)) →
    ((x : ZMod 23), (y : ZMod 23), (z : ZMod 23)) ≠ 0 →
    ∃ u ∈ U23, (23 : ℤ) ∣ u.1 * x + u.2.1 * y + u.2.2 * z := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact fun x y z => cover_from_pairwise (by decide) U23 U23_len U23_iso U23_pw (6, 3, 1) (2, 22, 15) (0, 4, 11)
    U23_mem0 U23_f1 U23_f2 U23_f3 U23_d12 U23_d13 U23_d23

private theorem U47_f1 : ((9 : ZMod 47), (2 : ZMod 47), (3 : ZMod 47)).1^2 + ((9 : ZMod 47), (2 : ZMod 47), (3 : ZMod 47)).2.1^2 + ((9 : ZMod 47), (2 : ZMod 47), (3 : ZMod 47)).2.2^2 = 0 := by decide
private theorem U47_f2 : ((34 : ZMod 47), (29 : ZMod 47), (20 : ZMod 47)).1^2 + ((34 : ZMod 47), (29 : ZMod 47), (20 : ZMod 47)).2.1^2 + ((34 : ZMod 47), (29 : ZMod 47), (20 : ZMod 47)).2.2^2 = 0 := by decide
private theorem U47_f3 : ((0 : ZMod 47), (16 : ZMod 47), (5 : ZMod 47)).1^2 + ((0 : ZMod 47), (16 : ZMod 47), (5 : ZMod 47)).2.1^2 + ((0 : ZMod 47), (16 : ZMod 47), (5 : ZMod 47)).2.2^2 = -1 := by decide
private theorem U47_d12 : ((9 : ZMod 47) * 34 + 2 * 29 + 3 * 20) = 1 := by decide
private theorem U47_d13 : ((9 : ZMod 47) * 0 + 2 * 16 + 3 * 5) = 0 := by decide
private theorem U47_d23 : ((34 : ZMod 47) * 0 + 29 * 16 + 20 * 5) = 0 := by decide
private theorem U47_cover : ∀ x y z : ℤ,
    IsSquare (-((x : ZMod 47)^2 + (y : ZMod 47)^2 + (z : ZMod 47)^2)) →
    ((x : ZMod 47), (y : ZMod 47), (z : ZMod 47)) ≠ 0 →
    ∃ u ∈ U47, (47 : ℤ) ∣ u.1 * x + u.2.1 * y + u.2.2 * z := by
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  exact fun x y z => cover_from_pairwise (by decide) U47 U47_len U47_iso U47_pw (9, 2, 3) (34, 29, 20) (0, 16, 5)
    U47_mem0 U47_f1 U47_f2 U47_f3 U47_d12 U47_d13 U47_d23

private theorem q7_unit_of_bad {n m : ℕ} [NeZero m] (h7 : ¬ 7 ∣ n) (hm_dvd : 7 ∣ m)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = n) (r : ZMod m)
    (hx : (x : ZMod m) = r ∨ (x : ZMod m) = -r)
    (hy : (y : ZMod m) = r ∨ (y : ZMod m) = -r)
    (hz : (z : ZMod m) = r ∨ (z : ZMod m) = -r) : ¬ 7 ∣ r.val := by
  intro hd
  have hch := ZMod.castHom hm_dvd (ZMod 7)
  have cast_r : hch r = 0 := by
    have hr : ((r.val : ℕ) : ZMod m) = r := ZMod.natCast_zmod_val r
    rw [← hr, map_natCast]
    exact (ZMod.natCast_eq_zero_iff r.val 7).mpr hd
  have hsq (v : ℤ) (hv : (v : ZMod m) = r ∨ (v : ZMod m) = -r) : (v : ZMod 7) = 0 := by
    rcases hv with e | e <;> (have := congrArg hch e; simp only [map_intCast, map_neg, cast_r, neg_zero] at this; exact this)
  have hn0 : (n : ZMod 7) = 0 := by
    have : (n : ZMod 7) = (x : ZMod 7)^2 + (y : ZMod 7)^2 + (z : ZMod 7)^2 := by
      have := congrArg (fun v : ℤ => (v : ZMod 7)) he.symm
      simpa using this
    rw [this, hsq x hx, hsq y hy, hsq z hz]; ring
  exact h7 ((ZMod.natCast_eq_zero_iff n 7).mp hn0)

private theorem mod7_bad {n : ℕ} (near : n < 6 * (h n)^2)
    (hm7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) :
    ∀ x y z : ℤ, x^2 + y^2 + z^2 = n →
      ∃ r : ZMod 7, ((x : ZMod 7) = r ∨ (x : ZMod 7) = -r) ∧
        ((y : ZMod 7) = r ∨ (y : ZMod 7) = -r) ∧ ((z : ZMod 7) = r ∨ (z : ZMod 7) = -r) := by
  intro x y z he
  obtain ⟨e1, e2⟩ := q7_abs_356 near hm7 he
  refine ⟨(x : ZMod 7), Or.inl rfl, ?_, ?_⟩
  · rcases e1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  · rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2
    · exact Or.inl (h1.trans h2).symm
    · exact Or.inr (by rw [h1, h2, neg_neg])
    · exact Or.inr (by rw [h1, h2, neg_neg])
    · exact Or.inl (by rw [h1, h2, neg_neg])

private theorem mod7_kill_11 {n : ℕ} (hm7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    (hsq : IsSquare (-(n : ZMod 11))) : 6 * (h n)^2 ≤ n := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_contra! near
  by_cases ex : ∃ x, Rep n x
  · exact refl_breaks_mod (q := 11) (m := 7) (qinv := 2) U11 (by decide) U11_cover U11_norm
      (mod7_bad near hm7) (by decide)
      (fun x y z he r hx hy hz => by
        have hnd := q7_unit_of_bad (by omega) (dvd_refl 7) he r hx hy hz
        exact IsUnit.mk0 r (fun hr => hnd (by rw [hr]; simp)))
      U11_brk7 hsq ex
  · simp [h_zero ex] at near

private theorem mod7_kill_23 {n : ℕ} (hm7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    (hsq : IsSquare (-(n : ZMod 23))) : 6 * (h n)^2 ≤ n := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_contra! near
  by_cases ex : ∃ x, Rep n x
  · exact refl_breaks_mod (q := 23) (m := 7) (qinv := 4) U23 (by decide) U23_cover U23_norm
      (mod7_bad near hm7) (by decide)
      (fun x y z he r hx hy hz => by
        have hnd := q7_unit_of_bad (by omega) (dvd_refl 7) he r hx hy hz
        exact IsUnit.mk0 r (fun hr => hnd (by rw [hr]; simp)))
      U23_brk7 hsq ex
  · simp [h_zero ex] at near

private theorem mod21_unit {n : ℕ} (hm7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) (hn9 : ¬ 9 ∣ n)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = n) (r : ZMod 21)
    (hx : (x : ZMod 21) = r ∨ (x : ZMod 21) = -r)
    (hy : (y : ZMod 21) = r ∨ (y : ZMod 21) = -r)
    (hz : (z : ZMod 21) = r ∨ (z : ZMod 21) = -r) : IsUnit r := by
  have hnd7 : ¬ 7 ∣ r.val := q7_unit_of_bad (by omega) (by decide : 7 ∣ 21) he r hx hy hz
  have hnd3 : ¬ 3 ∣ r.val := by
    intro hd
    have hch := ZMod.castHom (by decide : 3 ∣ 21) (ZMod 3)
    have cr3 : hch r = 0 := by
      have hr : ((r.val : ℕ) : ZMod 21) = r := ZMod.natCast_zmod_val r
      rw [← hr, map_natCast]
      exact (ZMod.natCast_eq_zero_iff r.val 3).mpr hd
    have d3 (v : ℤ) (hv : (v : ZMod 21) = r ∨ (v : ZMod 21) = -r) : (3 : ℤ) ∣ v := by
      have hz3 : (v : ZMod 3) = 0 := by
        rcases hv with e | e <;> (have := congrArg hch e; simp only [map_intCast, map_neg, cr3, neg_zero] at this; exact this)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp hz3
    obtain ⟨u, hu⟩ := d3 x hx; obtain ⟨v, hv⟩ := d3 y hy; obtain ⟨w, hw⟩ := d3 z hz
    apply hn9
    have : (n : ℤ) = 9 * (u^2 + v^2 + w^2) := by rw [← he, hu, hv, hw]; ring
    have hd9Z : (9 : ℤ) ∣ (n : ℤ) := ⟨u^2 + v^2 + w^2, this⟩
    exact_mod_cast hd9Z
  have hcop : Nat.Coprime r.val 21 := by
    change Nat.Coprime r.val (3 * 7)
    exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd3).symm
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd7).symm
  rw [← ZMod.natCast_zmod_val r]
  exact (ZMod.isUnit_iff_coprime r.val 21).mpr hcop

private theorem mod21_kill_17 {n : ℕ} (hm7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    (hm3 : n % 3 = 0) (hn9 : ¬ 9 ∣ n) (hsq : IsSquare (-(n : ZMod 17))) : 6 * (h n)^2 ≤ n := by
  by_contra! near
  by_cases ex : ∃ x, Rep n x
  · exact refl_breaks_mod (q := 17) (m := 21) (qinv := 5) U17 (by decide) U17_cover U17_norm
      (fun x y z he => q21_abs_forced near hm7 hm3 hn9 he) (by decide)
      (fun x y z he r hx hy hz => mod21_unit hm7 hn9 he r hx hy hz)
      U17_brk21 hsq ex
  · simp [h_zero ex] at near

private theorem mod21_kill_47 {n : ℕ} (hm7 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    (hm3 : n % 3 = 0) (hn9 : ¬ 9 ∣ n) (hsq : IsSquare (-(n : ZMod 47))) : 6 * (h n)^2 ≤ n := by
  by_contra! near
  by_cases ex : ∃ x, Rep n x
  · exact refl_breaks_mod (q := 47) (m := 21) (qinv := 17) U47 (by decide) U47_cover U47_norm
      (fun x y z he => q21_abs_forced near hm7 hm3 hn9 he) (by decide)
      (fun x y z he r hx hy hz => mod21_unit hm7 hn9 he r hx hy hz)
      U47_brk21 hsq ex
  · simp [h_zero ex] at near

private theorem q11_sorted_no_hit {n : ℕ} (near : n < 6 * (h n)^2)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = (n : ℤ))
    (hx : 0 ≤ x) (xy : x ≤ y) (yz : y ≤ z) :
    ¬ (11 : ℤ) ∣ (2 * x - 3 * y - 3 * z) ∧
    ¬ (11 : ℤ) ∣ (2 * x - 3 * y + 3 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x - 3 * y - 2 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x - 3 * y + 2 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x - 2 * y - 3 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x - 2 * y + 3 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x + 2 * y + 3 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x + 3 * y - 2 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x + 3 * y + 2 * z) := by
  have ex : ∃ t, Rep n t := ⟨x.natAbs, y, z, by simpa only [Int.natCast_natAbs, sq_abs] using he.symm⟩
  have bar := least_barrier ex
  have ph : 0 < (h n : ℤ) := by
    apply Int.natCast_pos.mpr
    by_contra! bad
    have := Nat.eq_zero_of_le_zero bad
    simp [this] at near
  have nearZ : (n : ℤ) < 6 * (h n : ℤ)^2 := by exact_mod_cast near
  obtain ⟨⟨lx, hx2⟩, ⟨ly, hy2⟩, ⟨lz, hz2⟩⟩ := triple_bounds bar he hx (by omega) (by omega) ph nearZ
  have hsum : 4 * (x + y + z) < 17 * (h n : ℤ) := sum_lt_17_quarter hx (by omega) (by omega) ph (by linarith only [he, nearZ])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd; exact refl_beat (q := 11) (u := 2) (v := -3) (w := -3) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 11) (u := 2) (v := -3) (w := 3) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := -3) (w := -2) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := -3) (w := 2) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := -2) (w := -3) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := -2) (w := 3) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := 2) (w := 3) (by decide) (by norm_num) he bar
      hd (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := 3) (w := -2) (by decide) (by norm_num) he bar
      (by convert hd using 1; ring) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := 3) (w := 2) (by decide) (by norm_num) he bar
      hd (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))

set_option maxRecDepth 4000 in
private theorem q11ChkTgt_ok :
    (List.range 11).all (fun a => (List.range 11).all (fun b => (List.range 11).all (fun c =>
      let s := (a * a + b * b + c * c) % 11
      !((s == 2 || s == 6 || s == 7 || s == 8 || s == 10) &&
        (2*a + 8*b + 8*c) % 11 != 0 && (2*a + 8*b + 3*c) % 11 != 0 && (3*a + 8*b + 9*c) % 11 != 0 &&
        (3*a + 8*b + 2*c) % 11 != 0 && (3*a + 9*b + 8*c) % 11 != 0 && (3*a + 9*b + 3*c) % 11 != 0 &&
        (3*a + 2*b + 3*c) % 11 != 0 && (3*a + 3*b + 9*c) % 11 != 0 && (3*a + 3*b + 2*c) % 11 != 0) ||
      ((b == a && c == (9 * a) % 11) || (b == (3 * a) % 11 && c == 0) || (b == (10 * a) % 11 && c == (4 * a) % 11))))) = true := by decide

set_option maxRecDepth 4000 in
private theorem q11Chk0_ok :
    (List.range 11).all (fun a => (List.range 11).all (fun b => (List.range 11).all (fun c =>
      let s := (a * a + b * b + c * c) % 11
      !((s == 0) &&
        (2*a + 8*b + 8*c) % 11 != 0 && (2*a + 8*b + 3*c) % 11 != 0 && (3*a + 8*b + 9*c) % 11 != 0 &&
        (3*a + 8*b + 2*c) % 11 != 0 && (3*a + 9*b + 8*c) % 11 != 0 && (3*a + 9*b + 3*c) % 11 != 0 &&
        (3*a + 2*b + 3*c) % 11 != 0 && (3*a + 3*b + 9*c) % 11 != 0 && (3*a + 3*b + 2*c) % 11 != 0) ||
      ((b == (7 * a) % 11 && c == (4 * a) % 11) || (b == (7 * a) % 11 && c == (7 * a) % 11) || (b == (8 * a) % 11 && c == (10 * a) % 11))))) = true := by decide

private theorem q11_forced_sorted {n : ℕ} (near : n < 6 * (h n)^2)
    {x y z : ℕ} (xy : x ≤ y) (yz : y ≤ z) (he : x^2 + y^2 + z^2 = n) :
    ((n % 11 = 2 ∨ n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10) →
      ((y : ZMod 11) = x ∧ (z : ZMod 11) = 9 * x) ∨
      ((y : ZMod 11) = 3 * x ∧ (z : ZMod 11) = 0) ∨
      ((y : ZMod 11) = 10 * x ∧ (z : ZMod 11) = 4 * x)) ∧
    (n % 11 = 0 →
      ((y : ZMod 11) = 7 * x ∧ (z : ZMod 11) = 4 * x) ∨
      ((y : ZMod 11) = 7 * x ∧ (z : ZMod 11) = 7 * x) ∨
      ((y : ZMod 11) = 8 * x ∧ (z : ZMod 11) = 10 * x)) := by
  have heZ : (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2 = (n : ℤ) := by exact_mod_cast he
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ :=
    q11_sorted_no_hit near heZ (by positivity) (by exact_mod_cast xy) (by exact_mod_cast yz)
  have hmod_s := sum3_sq_mod (q := 11) he
  have e1 := not_lin_mod (q := 11) (a := x) (b := y) (c := z) (p := 2) (r := -3) (s := -3) (c1 := 2) (c2 := 8) (c3 := 8) (by rwa [show (2:ℤ)*x + (-3)*y + (-3)*z = 2*x - 3*y - 3*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have e2 := not_lin_mod (q := 11) (a := x) (b := y) (c := z) (p := 2) (r := -3) (s := 3) (c1 := 2) (c2 := 8) (c3 := 3) (by rwa [show (2:ℤ)*x + (-3)*y + 3*z = 2*x - 3*y + 3*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have e3 := not_lin_mod (q := 11) (a := x) (b := y) (c := z) (p := 3) (r := -3) (s := -2) (c1 := 3) (c2 := 8) (c3 := 9) (by rwa [show (3:ℤ)*x + (-3)*y + (-2)*z = 3*x - 3*y - 2*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have e4 := not_lin_mod (q := 11) (a := x) (b := y) (c := z) (p := 3) (r := -3) (s := 2) (c1 := 3) (c2 := 8) (c3 := 2) (by rwa [show (3:ℤ)*x + (-3)*y + 2*z = 3*x - 3*y + 2*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have e5 := not_lin_mod (q := 11) (a := x) (b := y) (c := z) (p := 3) (r := -2) (s := -3) (c1 := 3) (c2 := 9) (c3 := 8) (by rwa [show (3:ℤ)*x + (-2)*y + (-3)*z = 3*x - 2*y - 3*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have e6 := not_lin_mod (q := 11) (a := x) (b := y) (c := z) (p := 3) (r := -2) (s := 3) (c1 := 3) (c2 := 9) (c3 := 3) (by rwa [show (3:ℤ)*x + (-2)*y + 3*z = 3*x - 2*y + 3*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have e7 := not_lin_mod (q := 11) (a := x) (b := y) (c := z) (p := 3) (r := 2) (s := 3) (c1 := 3) (c2 := 2) (c3 := 3) d7 ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have e8 := not_lin_mod (q := 11) (a := x) (b := y) (c := z) (p := 3) (r := 3) (s := -2) (c1 := 3) (c2 := 3) (c3 := 9) (by rwa [show (3:ℤ)*x + 3*y + (-2)*z = 3*x + 3*y - 2*z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have e9 := not_lin_mod (q := 11) (a := x) (b := y) (c := z) (p := 3) (r := 3) (s := 2) (c1 := 3) (c2 := 3) (c3 := 2) d9 ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have mul_eq_z11 (u v k : ℕ) (h : u % 11 = (k * (v % 11)) % 11) : (u : ZMod 11) = (k : ZMod 11) * (v : ZMod 11) := by
    have : u % 11 = (k * v) % 11 := by rw [h, Nat.mul_mod k (v % 11) 11, Nat.mod_mod, ← Nat.mul_mod k v 11]
    simpa [Nat.cast_mul] using zmod_eq_of_mod_eq (m := 11) (u := u) (v := k * v) this
  constructor
  · intro hm
    have hc := List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp q11ChkTgt_ok (x % 11) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
        (y % 11) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      (z % 11) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
      beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hc
    rcases hc with (((((((((hs | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · rw [hmod_s] at hs; rcases hm with h | h | h | h | h <;> simp [h] at hs
    · exact absurd h1 e1
    · exact absurd h2 e2
    · exact absurd h3 e3
    · exact absurd h4 e4
    · exact absurd h5 e5
    · exact absurd h6 e6
    · exact absurd h7 e7
    · exact absurd h8 e8
    · exact absurd h9 e9
    · exact Or.inl ⟨zmod_eq_of_mod_eq h1, by simpa using mul_eq_z11 z x 9 h2⟩
    · exact Or.inr (Or.inl ⟨by simpa using mul_eq_z11 y x 3 h1, by simpa using zmod_eq_of_mod_eq (m := 11) (u := z) (v := 0) (by omega)⟩)
    · exact Or.inr (Or.inr ⟨by simpa using mul_eq_z11 y x 10 h1, by simpa using mul_eq_z11 z x 4 h2⟩)
  · intro hm
    have hc := List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp q11Chk0_ok (x % 11) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
        (y % 11) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      (z % 11) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
      beq_iff_eq, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hc
    rcases hc with (((((((((hs | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · rw [hmod_s] at hs; rw [hm] at hs; exact absurd rfl hs
    · exact absurd h1 e1
    · exact absurd h2 e2
    · exact absurd h3 e3
    · exact absurd h4 e4
    · exact absurd h5 e5
    · exact absurd h6 e6
    · exact absurd h7 e7
    · exact absurd h8 e8
    · exact absurd h9 e9
    · exact Or.inl ⟨by simpa using mul_eq_z11 y x 7 h1, by simpa using mul_eq_z11 z x 4 h2⟩
    · exact Or.inr (Or.inl ⟨by simpa using mul_eq_z11 y x 7 h1, by simpa using mul_eq_z11 z x 7 h2⟩)
    · exact Or.inr (Or.inr ⟨by simpa using mul_eq_z11 y x 8 h1, by simpa using mul_eq_z11 z x 10 h2⟩)


-- Section: R3.lean six_residues (adapted cleanly with decide)
private theorem reflect_three_6 {n : ℕ} {x y z : ℤ}
    (bar : ∀ a b c : ℤ, a^2 + b^2 + c^2 = (n : ℤ) → (h n : ℤ) ≤ |a|)
    (e : x^2 + y^2 + z^2 = (n : ℤ))
    (bx : (h n : ℤ) ≤ x ∧ x < 2 * (h n : ℤ))
    (by' : (h n : ℤ) ≤ y ∧ y < 2 * (h n : ℤ))
    (bz : (h n : ℤ) ≤ z ∧ z < 2 * (h n : ℤ))
    (dv : (3 : ℤ) ∣ x + y - z) : False := by
  obtain ⟨q, hq⟩ := dv
  let d := 2 * q
  have hd : 3 * d = 2 * (x + y - z) := by dsimp [d]; omega
  have eq : (x - d)^2 + (y - d)^2 + (-z - d)^2 = x^2 + y^2 + z^2 := by linear_combination d * hd
  by_cases hxy : x ≤ y
  · have hh := bar (x - d) (y - d) (-z - d) (eq.trans e)
    have lt : |x - d| < (h n : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    omega
  · have hh := bar (y - d) (x - d) (-z - d) (by linarith only [eq, e])
    have lt : |y - d| < (h n : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    omega

private def turns5 (x y : ℤ) : Prop := (5 : ℤ) ∣ 3 * x - 4 * y ∧ (5 : ℤ) ∣ 4 * x + 3 * y

private theorem rotate_five_6 {n : ℕ} {x y z : ℤ}
    (bar : ∀ a b c : ℤ, a^2 + b^2 + c^2 = (n : ℤ) → (h n : ℤ) ≤ |a|)
    (e : x^2 + y^2 + z^2 = (n : ℤ))
    (bx : (h n : ℤ) ≤ x ∧ x < 2 * (h n : ℤ))
    (by' : (h n : ℤ) ≤ y ∧ y < 2 * (h n : ℤ))
    (dv : turns5 x y) : False := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := dv
  have sum : (5 * u)^2 + (5 * v)^2 = 25 * (x^2 + y^2) := by rw [← hu, ← hv]; ring
  have hh := bar u v z (by nlinarith only [sum, e])
  have lt : |u| < (h n : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  omega

private theorem three_mod_cert : ∀ a b c : ZMod 3, a^2 + b^2 + c^2 = 2 →
    a + b - c = 0 ∨ b + c - a = 0 ∨ c + a - b = 0 := by decide

private theorem three_mod_6 (x y z : ℤ) (hm : ((x^2 + y^2 + z^2 : ℤ) : ZMod 3) = 2) :
    (3 : ℤ) ∣ x + y - z ∨ (3 : ℤ) ∣ y + z - x ∨ (3 : ℤ) ∣ z + x - y := by
  push_cast at hm
  have hh := three_mod_cert x y z hm
  have dv (v : ℤ) : (3 : ℤ) ∣ v ↔ (v : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).symm
  simpa only [dv, Int.cast_sub, Int.cast_add] using hh

private theorem five_mod_cert : ∀ a b c : ZMod 5, (a^2 + b^2 + c^2 ≠ 2 ∧ a^2 + b^2 + c^2 ≠ 3) →
    (3 * a - 4 * b = 0 ∧ 4 * a + 3 * b = 0) ∨ (3 * b - 4 * a = 0 ∧ 4 * b + 3 * a = 0) ∨
    (3 * a - 4 * c = 0 ∧ 4 * a + 3 * c = 0) ∨ (3 * c - 4 * a = 0 ∧ 4 * c + 3 * a = 0) ∨
    (3 * b - 4 * c = 0 ∧ 4 * b + 3 * c = 0) ∨ (3 * c - 4 * b = 0 ∧ 4 * c + 3 * b = 0) := by decide

private theorem five_mod_6 (x y z : ℤ) (hm : ((x^2 + y^2 + z^2 : ℤ) : ZMod 5) ≠ 2 ∧
    ((x^2 + y^2 + z^2 : ℤ) : ZMod 5) ≠ 3) :
    turns5 x y ∨ turns5 y x ∨ turns5 x z ∨ turns5 z x ∨ turns5 y z ∨ turns5 z y := by
  push_cast at hm
  have hh := five_mod_cert x y z hm
  have dv (v : ℤ) : (5 : ℤ) ∣ v ↔ (v : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).symm
  simpa only [turns5, dv, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hh

private theorem six_residues (n : ℕ)
    (res : (n : ZMod 3) = 2 ∨ ((n : ZMod 5) ≠ 2 ∧ (n : ZMod 5) ≠ 3)) : 6 * (h n)^2 ≤ n := by
  by_cases ex : ∃ x, Rep n x
  · obtain ⟨b, c, ec⟩ := (h_rep ex).1
    set x := ((h n : ℕ) : ℤ)
    set y := |b|
    set z := |c|
    have eq : x^2 + y^2 + z^2 = (n : ℤ) := by simpa [x, y, z] using ec.symm
    have bar := least_barrier ex
    by_contra! small
    have near : (n : ℤ) < 6 * x^2 := by dsimp [x]; exact_mod_cast small
    have ph : 0 < x := by
      apply Int.natCast_pos.mpr
      by_contra! bad
      simp [Nat.eq_zero_of_le_zero bad] at small
    obtain ⟨bx, by', bz⟩ := triple_bounds bar eq ph.le (abs_nonneg _) (abs_nonneg _) ph near
    rcases res with r | r
    · have hm : ((x^2 + y^2 + z^2 : ℤ) : ZMod 3) = 2 := by rw [eq]; exact_mod_cast r
      rcases three_mod_6 x y z hm with d | d | d
      · exact reflect_three_6 bar eq bx by' bz d
      · exact reflect_three_6 bar (by linarith only [eq]) by' bz bx d
      · exact reflect_three_6 bar (by linarith only [eq]) bz bx by' d
    · have hm : ((x^2 + y^2 + z^2 : ℤ) : ZMod 5) ≠ 2 ∧ ((x^2 + y^2 + z^2 : ℤ) : ZMod 5) ≠ 3 := by
        rw [eq]; exact_mod_cast r
      rcases five_mod_6 x y z hm with d | d | d | d | d | d
      · exact rotate_five_6 bar eq bx by' d
      · exact rotate_five_6 (z := z) bar (by linarith only [eq]) by' bx d
      · exact rotate_five_6 (z := y) bar (by linarith only [eq]) bx bz d
      · exact rotate_five_6 (z := y) bar (by linarith only [eq]) bz bx d
      · exact rotate_five_6 (z := x) bar (by linarith only [eq]) by' bz d
      · exact rotate_five_6 (z := x) bar (by linarith only [eq]) bz by' d
  · simp [h_zero ex]

-- Section: p ≡ 3 (mod 4) divisibility descent
private theorem p_dvd_n_imp_sq_dvd {n p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hd : p ∣ h n) (hpn : p ∣ n) (ex : ∃ x, Rep n x) :
    p^2 ∣ n ∧ h n = p * h (n / p^2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, z, he⟩ := (h_rep ex).1
  have hpyz : (y : ZMod p)^2 + (z : ZMod p)^2 = 0 := by
    have := congrArg (fun t : ℤ => (t : ZMod p)) he
    push_cast at this
    have e1 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
    have e2 : (h n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (h n) p).mpr hd
    rw [e1, e2] at this
    linear_combination -this
  have hneg : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff.not]
    exact fun h => h hp4
  have hz0 : (z : ZMod p) = 0 := by
    by_contra hznz
    apply hneg
    refine ⟨(y : ZMod p) * (z : ZMod p)⁻¹, ?_⟩
    have hmul : ((y : ZMod p) * (z : ZMod p)⁻¹)^2 = -1 := by
      have : (z : ZMod p)^2 ≠ 0 := pow_ne_zero 2 hznz
      field_simp [hznz]
      linear_combination hpyz
    rw [← sq]; exact hmul.symm
  have hy0 : (y : ZMod p) = 0 := by
    rw [hz0] at hpyz
    exact (pow_eq_zero_iff (n := 2) (by decide)).mp (by linear_combination hpyz)
  obtain ⟨y', hy'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0
  obtain ⟨z', hz'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz0
  obtain ⟨x', hx'⟩ := hd
  have hsq_dvd : p^2 ∣ n := by
    have hZ : (n : ℤ) = (p : ℤ)^2 * ((x' : ℤ)^2 + y'^2 + z'^2) := by
      rw [he, hx', hy', hz']; push_cast; ring
    have hdZ : (p : ℤ)^2 ∣ (n : ℤ) := ⟨(x' : ℤ)^2 + y'^2 + z'^2, hZ⟩
    exact_mod_cast hdZ
  refine ⟨hsq_dvd, ?_⟩
  set m := n / p^2
  have hnm : n = p^2 * m := (Nat.mul_div_cancel' hsq_dvd).symm
  have hrm : Rep m x' := by
    refine ⟨y', z', ?_⟩
    have hZ : (p : ℤ)^2 * (m : ℤ) = (p : ℤ)^2 * ((x' : ℤ)^2 + y'^2 + z'^2) := by
      have : (n : ℤ) = (p : ℤ)^2 * (m : ℤ) := by exact_mod_cast hnm
      rw [← this, he, hx', hy', hz']; push_cast; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) hZ
  have hle1 : h m ≤ x' := h_le_of_rep hrm
  obtain ⟨ym, zm, hem⟩ := (h_rep ⟨x', hrm⟩).1
  have hrn : Rep n (p * h m) := ⟨(p : ℤ) * ym, (p : ℤ) * zm, by
    rw [hnm]; push_cast; linear_combination (p : ℤ)^2 * hem⟩
  have hle2 : h n ≤ p * h m := h_le_of_rep hrn
  rw [hx'] at hle2 ⊢
  have : h m = x' := le_antisymm hle1 (Nat.le_of_mul_le_mul_left hle2 hp.pos)
  rw [this]

-- Section: Packed finite table for 12 * h(m)^2 <= m, m < 754
private def xt12 (m : ℕ) : ℕ := (455369309648863878065564057011643932952777730546598507930716445249288441743754130984918991348711388767394351889839266141462313601543122285458469200108845424326882868311074587663171042678024557444366064652650537740810518902599615303040894138149727420560548243382319680501211184314545721859299567216523336004681860852709434858746654402398651984243045909877737667279387195028895012430437342505037694374448516324327152148394001481154185073758820185975232623689383530945018737450558714276036937905236024182790598343108157465888260785511438239488550397578788286540521447484533536423575250037063415227850003915660142048553941175823922042062721280382461092569900443270468755175203844085529175158203968716932660216889954552879141983825543978403571187723611479026066298934204812758328822378356296719148760392193479876604260302290873896916517624869387325487360958881965134489886651432023391265118331399322709286074882938831830640498375294482840396441135486153086981003052741070427822332302336917092402204271397224164100857364955556230515390166871958313239324076437558556763784980366750290588152183948951608487169095877487248659147009294336 >>> (5 * m)) % 32
private def yt12 (m : ℕ) : ℕ := (910815920067027979748294993139688750971613721827297112203150047039593522973652825339111749319083638444664392475780279652158842245777101310367959581487353651443398659034882546757434670596415511863392494315797486012276346292625398673839340582886221557587740095502130653865191964083965061260281381414410203959588797509774652300890398450020552895242815733716836364753039801791396148197056488670179470337123603041322537236973005369742434745607676651353178263670131340358794802960376900603200757626650790196917564018225566423467286558229171551705355129751883560137572371215360332353691459908931632045845217305957134403267964244529258578110357160532006583889893623491655537905031745751536931458098890588076260247975065334094190978470309809886180047628761328262284348287567537245506089166844851673269109837060998073537996461925450089032390628485380623800192486052718291666730333587412344689437856437860057173575987374191403272246250676847581953528808276160012751713525562988462517261601852130717120339559744118786685689562849314944941649669364482964323151855000571940088342072959907958579746029325354890913451938758608729840023318299648 >>> (5 * m)) % 32
private def zt12 (m : ℕ) : ℕ := (6147665252567488696116507197382478129113666205136556623427174267068905529777729038997835699293477055149105085927151458927976330981195743747201809586504481965551893001758556191213348509363710313760536103251397156560053620393727285935694508559170784367979846244860089111567198754407528796731392318975700115397715692986224575785837323939384464826897825032406684335206023287180012633252915910502290970625456819651042727346648295360551278678844650992735616301905761259110024117591957094208499814778276703735899136805860685887293137441903640975853816633094828180998699726974504026004345387039426507462698732622506628799763785210710351714258578659256544915180136744338908920517867448219244660971094147567337781749321910843493638969061032807715335834372941749719166587427761359595854206684440078677915755683809535090049954203589384721982140843580759881595602516682024776622313814974476434233345318915202765493967622610665629487048309954986545419607563764801624022637757903845818810710575741280387684543773074702474497999027781460951866097560779790559608184966079002608908997162441234723675875845792605620972624535256786640253340990047264 >>> (5 * m)) % 32

set_option maxRecDepth 5000 in
private theorem small12_ok : ∀ m : Fin 754,
    (m.val % 4 == 0 || m.val % 9 == 0 || m.val % 25 == 0 || m.val % 8 == 7 || m.val == 3 || m.val == 6 || m.val == 11 || m.val == 22 || m.val == 43 || m.val == 67 || m.val == 70 || m.val == 133 || m.val == 142 || m.val == 267 || m.val == 427 || m.val == 438 || m.val == 753 ||
      (decide (xt12 m.val ^ 2 + yt12 m.val ^ 2 + zt12 m.val ^ 2 = m.val) && decide (12 * xt12 m.val ^ 2 ≤ m.val))) = true := by decide

private theorem mod8_seven_12 {n : ℕ} (hn : n % 8 = 7) : 12 * (h n)^2 ≤ n := by
  have no : ¬ ∃ x, Rep n x := by
    rintro ⟨x, y, z, he⟩
    have hm : ((x : ℤ)^2 + y^2 + z^2) % 8 = 7 := by rw [← he]; omega
    rcases sq_mod8_cases (x : ℤ) with hx | hx | hx <;>
    rcases sq_mod8_cases y with hy | hy | hy <;>
    rcases sq_mod8_cases z with hz | hz | hz <;> omega
  simp [h_zero no]

private theorem isSquare_12 {n : ℕ} (hs : IsSquare n) : 12 * (h n)^2 ≤ n := by
  obtain ⟨k, rfl⟩ := hs
  have hr : Rep (k * k) 0 := ⟨0, k, by push_cast; ring⟩
  have hz : h (k * k) = 0 := Nat.eq_zero_of_le_zero (h_le_of_rep hr)
  simp [hz]

private theorem small_bound_12 {m : ℕ} (hm : m ≤ 753) (h4 : ¬4 ∣ m) (h9 : ¬9 ∣ m) (h25 : ¬25 ∣ m)
    (hexc : m ≠ 3 ∧ m ≠ 6 ∧ m ≠ 11 ∧ m ≠ 22 ∧ m ≠ 43 ∧ m ≠ 67 ∧ m ≠ 70 ∧ m ≠ 133 ∧ m ≠ 142 ∧ m ≠ 267 ∧ m ≠ 427 ∧ m ≠ 438 ∧ m ≠ 753) : 12 * (h m)^2 ≤ m := by
  by_cases h8 : m % 8 = 7
  · exact mod8_seven_12 h8
  have hc := small12_ok ⟨m, by omega⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ((((((((((((((((e|e)|e)|e)|e)|e)|e)|e)|e)|e)|e)|e)|e)|e)|e)|e)|e)|⟨heq, hle⟩
  · exact absurd (Nat.dvd_of_mod_eq_zero e) h4
  · exact absurd (Nat.dvd_of_mod_eq_zero e) h9
  · exact absurd (Nat.dvd_of_mod_eq_zero e) h25
  · exact absurd e h8
  · exact absurd e hexc.1
  · exact absurd e hexc.2.1
  · exact absurd e hexc.2.2.1
  · exact absurd e hexc.2.2.2.1
  · exact absurd e hexc.2.2.2.2.1
  · exact absurd e hexc.2.2.2.2.2.1
  · exact absurd e hexc.2.2.2.2.2.2.1
  · exact absurd e hexc.2.2.2.2.2.2.2.1
  · exact absurd e hexc.2.2.2.2.2.2.2.2.1
  · exact absurd e hexc.2.2.2.2.2.2.2.2.2.1
  · exact absurd e hexc.2.2.2.2.2.2.2.2.2.2.1
  · exact absurd e hexc.2.2.2.2.2.2.2.2.2.2.2.1
  · exact absurd e hexc.2.2.2.2.2.2.2.2.2.2.2.2
  · have hr : Rep m (xt12 m) := ⟨yt12 m, zt12 m, by exact_mod_cast heq.symm⟩
    have hh := h_le_of_rep hr
    nlinarith [Nat.pow_le_pow_left hh 2]

private theorem bad49_ok {m : ℕ} (hm : m = 3 ∨ m = 6 ∨ m = 11 ∨ m = 22 ∨ m = 43 ∨ m = 67 ∨ m = 70 ∨ m = 133 ∨ m = 142 ∨ m = 267 ∨ m = 427 ∨ m = 438 ∨ m = 753) : 12 * (h (49 * m))^2 ≤ 49 * m := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hr : Rep (49 * 3) 1 := ⟨5, 11, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 6) 1 := ⟨2, 17, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 11) 1 := ⟨3, 23, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 22) 3 := ⟨13, 30, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 43) 1 := ⟨9, 45, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 67) 3 := ⟨5, 57, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 70) 6 := ⟨37, 45, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 133) 1 := ⟨54, 60, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 142) 1 := ⟨51, 66, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 267) 5 := ⟨17, 113, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 427) 3 := ⟨85, 117, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 438) 2 := ⟨73, 127, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]
  · have hr : Rep (49 * 753) 1 := ⟨100, 164, by norm_num⟩
    have := h_le_of_rep hr; nlinarith [Nat.pow_le_pow_left this 2]

-- Section: Elementary bounds and O(3, Z[1/q]) reflections for n < 12 * h^2 (q = 5, 7, 11, 13, 17)
private theorem bounds_12 {n : ℕ} {x y z : ℤ}
    (bar : ∀ a b c : ℤ, a^2 + b^2 + c^2 = (n : ℤ) → (h n : ℤ) ≤ |a|)
    (he : x^2 + y^2 + z^2 = (n : ℤ))
    (hx : 0 ≤ x) (xy : x ≤ y) (yz : y ≤ z)
    (ph : 0 < (h n : ℤ)) (near : (n : ℤ) < 12 * (h n : ℤ)^2) :
    (h n : ℤ) ≤ x ∧ x < 2 * (h n : ℤ) ∧
    y^2 + z^2 < 11 * (h n : ℤ)^2 ∧ 2 * y^2 < 11 * (h n : ℤ)^2 ∧ z^2 < 10 * (h n : ℤ)^2 ∧
    2 * x^2 + z^2 < 12 * (h n : ℤ)^2 ∧ x^2 + 2 * y^2 < 12 * (h n : ℤ)^2 := by
  have lx := bar x y z he
  rw [abs_of_nonneg hx] at lx
  have sqx := pow_le_pow_left₀ ph.le lx 2
  have sqxy := pow_le_pow_left₀ hx xy 2
  have sqyz := pow_le_pow_left₀ (hx.trans xy) yz 2
  refine ⟨lx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! big; nlinarith [pow_le_pow_left₀ (show 0 ≤ 2 * (h n : ℤ) by omega) big 2]
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

private theorem q5_12_no_hit {n : ℕ} (near : n < 12 * (h n)^2)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = (n : ℤ))
    (hx : 0 ≤ x) (xy : x ≤ y) (yz : y ≤ z) :
    ¬ (5 : ℤ) ∣ (4 * x - 3 * y) := by
  have ex : ∃ t, Rep n t := ⟨x.natAbs, y, z, by simpa only [Int.natCast_natAbs, sq_abs] using he.symm⟩
  have bar := least_barrier ex
  have ph : 0 < (h n : ℤ) := by
    apply Int.natCast_pos.mpr; by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at near
  have nearZ : (n : ℤ) < 12 * (h n : ℤ)^2 := by exact_mod_cast near
  obtain ⟨lx, xhi, _, y2, _, _, _⟩ := bounds_12 bar he hx xy yz ph nearZ
  intro hd
  have hd' : (5 : ℤ) ∣ 1 * x + 3 * y + 0 * z := by
    have : 1 * x + 3 * y + 0 * z = 5 * x - (4 * x - 3 * y) := by ring
    rw [this]; exact dvd_sub (dvd_mul_right 5 x) hd
  exact refl_beat (q := 5) (u := 1) (v := 3) (w := 0) (by decide) (by norm_num) he bar hd'
    (Or.inl (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩))

private theorem q7_12_sorted_no_hit {n : ℕ} (near : n < 12 * (h n)^2)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = (n : ℤ))
    (hx : 0 ≤ x) (xy : x ≤ y) (yz : y ≤ z) :
    ¬ (7 : ℤ) ∣ (x + 2 * y + 3 * z) ∧
    ¬ (7 : ℤ) ∣ (x - 2 * y + 3 * z) ∧
    ¬ (7 : ℤ) ∣ (x + 3 * y + 2 * z) ∧
    ¬ (7 : ℤ) ∣ (x - 3 * y - 2 * z) ∧
    ¬ (7 : ℤ) ∣ (2 * x + y + 3 * z) ∧
    ¬ (7 : ℤ) ∣ (2 * x - y - 3 * z) ∧
    ¬ (7 : ℤ) ∣ (2 * x + 3 * y - z) ∧
    ¬ (7 : ℤ) ∣ (2 * x - 3 * y - z) ∧
    ¬ (7 : ℤ) ∣ (3 * x + y + 2 * z) ∧
    ¬ (7 : ℤ) ∣ (3 * x - y + 2 * z) ∧
    ¬ (7 : ℤ) ∣ (3 * x + 2 * y - z) ∧
    ¬ (7 : ℤ) ∣ (3 * x - 2 * y + z) := by
  have ex : ∃ t, Rep n t := ⟨x.natAbs, y, z, by simpa only [Int.natCast_natAbs, sq_abs] using he.symm⟩
  have bar := least_barrier ex
  have ph : 0 < (h n : ℤ) := by
    apply Int.natCast_pos.mpr; by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at near
  have nearZ : (n : ℤ) < 12 * (h n : ℤ)^2 := by exact_mod_cast near
  obtain ⟨lx, xhi, yz2, y2, z2, _, _⟩ := bounds_12 bar he hx xy yz ph nearZ
  have h2y3z : 2 * y + 3 * z < 13 * (h n : ℤ) := by
    nlinarith [sq_nonneg (3 * y - 2 * z), sq_nonneg (2 * y + 3 * z - 13 * (h n : ℤ))]
  have h3y2z : 3 * y + 2 * z < 13 * (h n : ℤ) := by
    nlinarith [sq_nonneg (2 * y - 3 * z), sq_nonneg (3 * y + 2 * z - 13 * (h n : ℤ))]
  have h2z : 2 * z < 10 * (h n : ℤ) := by nlinarith
  have h4y : 4 * y < 10 * (h n : ℤ) := by nlinarith
  have h3z : 3 * z < 11 * (h n : ℤ) := by nlinarith
  have h3y : 3 * y < 9 * (h n : ℤ) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd; exact refl_beat (q := 7) (u := 1) (v := 2) (w := 3) (by decide) (by norm_num) he bar
      (by rwa [show (1:ℤ)*x + 2*y + 3*z = x + 2*y + 3*z by ring]) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd; exact refl_beat (q := 7) (u := 1) (v := -2) (w := 3) (by decide) (by norm_num) he bar
      (by rwa [show (1:ℤ)*x + (-2)*y + 3*z = x - 2*y + 3*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 7) (u := 1) (v := 3) (w := 2) (by decide) (by norm_num) he bar
      (by rwa [show (1:ℤ)*x + 3*y + 2*z = x + 3*y + 2*z by ring]) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd; exact refl_beat (q := 7) (u := 1) (v := -3) (w := -2) (by decide) (by norm_num) he bar
      (by rwa [show (1:ℤ)*x + (-3)*y + (-2)*z = x - 3*y - 2*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 7) (u := 2) (v := 1) (w := 3) (by decide) (by norm_num) he bar
      (by rwa [show (2:ℤ)*x + 1*y + 3*z = 2*x + y + 3*z by ring]) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 7) (u := 2) (v := -1) (w := -3) (by decide) (by norm_num) he bar
      (by rwa [show (2:ℤ)*x + (-1)*y + (-3)*z = 2*x - y - 3*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 7) (u := 2) (v := 3) (w := -1) (by decide) (by norm_num) he bar
      (by rwa [show (2:ℤ)*x + 3*y + (-1)*z = 2*x + 3*y - z by ring]) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd; exact refl_beat (q := 7) (u := 2) (v := -3) (w := -1) (by decide) (by norm_num) he bar
      (by rwa [show (2:ℤ)*x + (-3)*y + (-1)*z = 2*x - 3*y - z by ring]) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 7) (u := 3) (v := 1) (w := 2) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x + 1*y + 2*z = 3*x + y + 2*z by ring]) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 7) (u := 3) (v := -1) (w := 2) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x + (-1)*y + 2*z = 3*x - y + 2*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 7) (u := 3) (v := 2) (w := -1) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x + 2*y + (-1)*z = 3*x + 2*y - z by ring]) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 7) (u := 3) (v := -2) (w := 1) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x + (-2)*y + 1*z = 3*x - 2*y + z by ring]) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))

private theorem q7_12_chk356_ok :
    (List.range 7).all (fun a => (List.range 7).all (fun b => (List.range 7).all (fun c =>
      let s := (a * a + b * b + c * c) % 7
      !((s == 3 || s == 5 || s == 6) &&
        (a + 2*b + 3*c) % 7 != 0 && (a + 5*b + 3*c) % 7 != 0 && (a + 3*b + 2*c) % 7 != 0 &&
        (a + 4*b + 5*c) % 7 != 0 && (2*a + b + 3*c) % 7 != 0 && (2*a + 6*b + 4*c) % 7 != 0 &&
        (2*a + 3*b + 6*c) % 7 != 0 && (2*a + 4*b + 6*c) % 7 != 0 && (3*a + b + 2*c) % 7 != 0 &&
        (3*a + 6*b + 2*c) % 7 != 0 && (3*a + 2*b + 6*c) % 7 != 0 && (3*a + 5*b + c) % 7 != 0) ||
      ((a == 0 && c == (5*b) % 7) || (b == 0 && c == (5*a) % 7) ||
       (b == a && c == a) || (b == a && c == (2*a) % 7) ||
       (b == (2*a) % 7 && c == (6*a) % 7) || (b == (4*a) % 7 && c == (3*a) % 7))))) = true := by decide

private theorem q7_12_chk0_ok :
    (List.range 7).all (fun a => (List.range 7).all (fun b => (List.range 7).all (fun c =>
      let s := (a * a + b * b + c * c) % 7
      !((s == 0) &&
        (a + 2*b + 3*c) % 7 != 0 && (a + 5*b + 3*c) % 7 != 0 && (a + 3*b + 2*c) % 7 != 0 &&
        (a + 4*b + 5*c) % 7 != 0 && (2*a + b + 3*c) % 7 != 0 && (2*a + 6*b + 4*c) % 7 != 0 &&
        (2*a + 3*b + 6*c) % 7 != 0 && (2*a + 4*b + 6*c) % 7 != 0 && (3*a + b + 2*c) % 7 != 0 &&
        (3*a + 6*b + 2*c) % 7 != 0 && (3*a + 2*b + 6*c) % 7 != 0 && (3*a + 5*b + c) % 7 != 0) ||
      ((b == (2*a) % 7 && c == (4*a) % 7) || (b == (3*a) % 7 && c == (5*a) % 7) ||
       (b == (4*a) % 7 && c == (2*a) % 7) || (b == (5*a) % 7 && c == (4*a) % 7))))) = true := by decide

private theorem q7_12_forced_356 {n : ℕ} (near : n < 12 * (h n)^2)
    (hm : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)
    {x y z : ℕ} (xy : x ≤ y) (yz : y ≤ z) (he : x^2 + y^2 + z^2 = n) :
    ((x : ZMod 7) = 0 ∧ (z : ZMod 7) = 5 * y) ∨
    ((y : ZMod 7) = 0 ∧ (z : ZMod 7) = 5 * x) ∨
    ((y : ZMod 7) = x ∧ (z : ZMod 7) = x) ∨
    ((y : ZMod 7) = x ∧ (z : ZMod 7) = 2 * x) ∨
    ((y : ZMod 7) = 2 * x ∧ (z : ZMod 7) = 6 * x) ∨
    ((y : ZMod 7) = 4 * x ∧ (z : ZMod 7) = 3 * x) := by
  have heZ : (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2 = (n : ℤ) := by exact_mod_cast he
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ :=
    q7_12_sorted_no_hit near heZ (by positivity) (by exact_mod_cast xy) (by exact_mod_cast yz)
  have hmod_s := sum3_sq_mod (q := 7) he
  have e1 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 1) (r := 2) (s := 3) (c1 := 1) (c2 := 2) (c3 := 3) (by rwa [show (1:ℤ)*x+2*y+3*z = x+2*y+3*z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have e2 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 1) (r := -2) (s := 3) (c1 := 1) (c2 := 5) (c3 := 3) (by rwa [show (1:ℤ)*x+(-2)*y+3*z = x-2*y+3*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have e3 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 1) (r := 3) (s := 2) (c1 := 1) (c2 := 3) (c3 := 2) (by rwa [show (1:ℤ)*x+3*y+2*z = x+3*y+2*z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have e4 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 1) (r := -3) (s := -2) (c1 := 1) (c2 := 4) (c3 := 5) (by rwa [show (1:ℤ)*x+(-3)*y+(-2)*z = x-3*y-2*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have e5 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 2) (r := 1) (s := 3) (c1 := 2) (c2 := 1) (c3 := 3) (by rwa [show (2:ℤ)*x+1*y+3*z = 2*x+y+3*z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have e6 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 2) (r := -1) (s := -3) (c1 := 2) (c2 := 6) (c3 := 4) (by rwa [show (2:ℤ)*x+(-1)*y+(-3)*z = 2*x-y-3*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have e7 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 2) (r := 3) (s := -1) (c1 := 2) (c2 := 3) (c3 := 6) (by rwa [show (2:ℤ)*x+3*y+(-1)*z = 2*x+3*y-z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have e8 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 2) (r := -3) (s := -1) (c1 := 2) (c2 := 4) (c3 := 6) (by rwa [show (2:ℤ)*x+(-3)*y+(-1)*z = 2*x-3*y-z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have e9 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 3) (r := 1) (s := 2) (c1 := 3) (c2 := 1) (c3 := 2) (by rwa [show (3:ℤ)*x+1*y+2*z = 3*x+y+2*z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have e10 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 3) (r := -1) (s := 2) (c1 := 3) (c2 := 6) (c3 := 2) (by rwa [show (3:ℤ)*x+(-1)*y+2*z = 3*x-y+2*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have e11 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 3) (r := 2) (s := -1) (c1 := 3) (c2 := 2) (c3 := 6) (by rwa [show (3:ℤ)*x+2*y+(-1)*z = 3*x+2*y-z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have e12 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 3) (r := -2) (s := 1) (c1 := 3) (c2 := 5) (c3 := 1) (by rwa [show (3:ℤ)*x+(-2)*y+1*z = 3*x-2*y+z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have mul_eq_z7 (u v k : ℕ) (h : u % 7 = (k * (v % 7)) % 7) : (u : ZMod 7) = (k : ZMod 7) * (v : ZMod 7) := by
    have : u % 7 = (k * v) % 7 := by rw [h, Nat.mul_mod k (v % 7) 7, Nat.mod_mod, ← Nat.mul_mod k v 7]
    simpa [Nat.cast_mul] using zmod_eq_of_mod_eq (m := 7) (u := u) (v := k * v) this
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp q7_12_chk356_ok (x % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      (y % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    (z % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
    beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hc
  rcases hc with ((((((((((((hs | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | good
  · rw [hmod_s] at hs; rcases hm with h | h | h <;> simp [h] at hs
  · exact absurd (by simpa [one_mul] using h1) e1
  · exact absurd (by simpa [one_mul] using h2) e2
  · exact absurd (by simpa [one_mul] using h3) e3
  · exact absurd (by simpa [one_mul] using h4) e4
  · exact absurd (by simpa [one_mul] using h5) e5
  · exact absurd h6 e6
  · exact absurd h7 e7
  · exact absurd h8 e8
  · exact absurd (by simpa [one_mul] using h9) e9
  · exact absurd h10 e10
  · exact absurd h11 e11
  · exact absurd (by simpa [one_mul] using h12) e12
  · rcases good with (((((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩)
    · exact Or.inl ⟨by simpa using zmod_eq_of_mod_eq (m := 7) (u := x) (v := 0) (by omega), by simpa using mul_eq_z7 z y 5 hb⟩
    · exact Or.inr (Or.inl ⟨by simpa using zmod_eq_of_mod_eq (m := 7) (u := y) (v := 0) (by omega), by simpa using mul_eq_z7 z x 5 hb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨zmod_eq_of_mod_eq ha, zmod_eq_of_mod_eq hb⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨zmod_eq_of_mod_eq ha, by simpa using mul_eq_z7 z x 2 hb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using mul_eq_z7 y x 2 ha, by simpa using mul_eq_z7 z x 6 hb⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simpa using mul_eq_z7 y x 4 ha, by simpa using mul_eq_z7 z x 3 hb⟩))))

private theorem q7_12_forced_0 {n : ℕ} (near : n < 12 * (h n)^2) (hm : n % 7 = 0)
    {x y z : ℕ} (xy : x ≤ y) (yz : y ≤ z) (he : x^2 + y^2 + z^2 = n) :
    ((y : ZMod 7) = 2 * x ∧ (z : ZMod 7) = 4 * x) ∨
    ((y : ZMod 7) = 3 * x ∧ (z : ZMod 7) = 5 * x) ∨
    ((y : ZMod 7) = 4 * x ∧ (z : ZMod 7) = 2 * x) ∨
    ((y : ZMod 7) = 5 * x ∧ (z : ZMod 7) = 4 * x) := by
  have heZ : (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2 = (n : ℤ) := by exact_mod_cast he
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ :=
    q7_12_sorted_no_hit near heZ (by positivity) (by exact_mod_cast xy) (by exact_mod_cast yz)
  have hmod_s := sum3_sq_mod (q := 7) he
  have e1 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 1) (r := 2) (s := 3) (c1 := 1) (c2 := 2) (c3 := 3) (by rwa [show (1:ℤ)*x+2*y+3*z = x+2*y+3*z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have e2 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 1) (r := -2) (s := 3) (c1 := 1) (c2 := 5) (c3 := 3) (by rwa [show (1:ℤ)*x+(-2)*y+3*z = x-2*y+3*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have e3 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 1) (r := 3) (s := 2) (c1 := 1) (c2 := 3) (c3 := 2) (by rwa [show (1:ℤ)*x+3*y+2*z = x+3*y+2*z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have e4 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 1) (r := -3) (s := -2) (c1 := 1) (c2 := 4) (c3 := 5) (by rwa [show (1:ℤ)*x+(-3)*y+(-2)*z = x-3*y-2*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have e5 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 2) (r := 1) (s := 3) (c1 := 2) (c2 := 1) (c3 := 3) (by rwa [show (2:ℤ)*x+1*y+3*z = 2*x+y+3*z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have e6 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 2) (r := -1) (s := -3) (c1 := 2) (c2 := 6) (c3 := 4) (by rwa [show (2:ℤ)*x+(-1)*y+(-3)*z = 2*x-y-3*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have e7 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 2) (r := 3) (s := -1) (c1 := 2) (c2 := 3) (c3 := 6) (by rwa [show (2:ℤ)*x+3*y+(-1)*z = 2*x+3*y-z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have e8 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 2) (r := -3) (s := -1) (c1 := 2) (c2 := 4) (c3 := 6) (by rwa [show (2:ℤ)*x+(-3)*y+(-1)*z = 2*x-3*y-z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have e9 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 3) (r := 1) (s := 2) (c1 := 3) (c2 := 1) (c3 := 2) (by rwa [show (3:ℤ)*x+1*y+2*z = 3*x+y+2*z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have e10 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 3) (r := -1) (s := 2) (c1 := 3) (c2 := 6) (c3 := 2) (by rwa [show (3:ℤ)*x+(-1)*y+2*z = 3*x-y+2*z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have e11 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 3) (r := 2) (s := -1) (c1 := 3) (c2 := 2) (c3 := 6) (by rwa [show (3:ℤ)*x+2*y+(-1)*z = 3*x+2*y-z by ring]) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have e12 := not_lin_mod (q := 7) (a := x) (b := y) (c := z) (p := 3) (r := -2) (s := 1) (c1 := 3) (c2 := 5) (c3 := 1) (by rwa [show (3:ℤ)*x+(-2)*y+1*z = 3*x-2*y+z by ring]) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have mul_eq_z7 (u v k : ℕ) (h : u % 7 = (k * (v % 7)) % 7) : (u : ZMod 7) = (k : ZMod 7) * (v : ZMod 7) := by
    have : u % 7 = (k * v) % 7 := by rw [h, Nat.mul_mod k (v % 7) 7, Nat.mod_mod, ← Nat.mul_mod k v 7]
    simpa [Nat.cast_mul] using zmod_eq_of_mod_eq (m := 7) (u := u) (v := k * v) this
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp q7_12_chk0_ok (x % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      (y % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    (z % 7) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
    beq_iff_eq, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hc
  rcases hc with ((((((((((((hs | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | good
  · rw [hmod_s, hm] at hs; exact absurd rfl hs
  · exact absurd (by simpa [one_mul] using h1) e1
  · exact absurd (by simpa [one_mul] using h2) e2
  · exact absurd (by simpa [one_mul] using h3) e3
  · exact absurd (by simpa [one_mul] using h4) e4
  · exact absurd (by simpa [one_mul] using h5) e5
  · exact absurd h6 e6
  · exact absurd h7 e7
  · exact absurd h8 e8
  · exact absurd (by simpa [one_mul] using h9) e9
  · exact absurd h10 e10
  · exact absurd h11 e11
  · exact absurd (by simpa [one_mul] using h12) e12
  · rcases good with (((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩)
    · exact Or.inl ⟨by simpa using mul_eq_z7 y x 2 ha, by simpa using mul_eq_z7 z x 4 hb⟩
    · exact Or.inr (Or.inl ⟨by simpa using mul_eq_z7 y x 3 ha, by simpa using mul_eq_z7 z x 5 hb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simpa using mul_eq_z7 y x 4 ha, by simpa using mul_eq_z7 z x 2 hb⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simpa using mul_eq_z7 y x 5 ha, by simpa using mul_eq_z7 z x 4 hb⟩))

private theorem q11_12_no_hit {n : ℕ} (near : n < 12 * (h n)^2)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = (n : ℤ))
    (hx : 0 ≤ x) (xy : x ≤ y) (yz : y ≤ z) :
    ¬ (11 : ℤ) ∣ (2 * x - 3 * y - 3 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x - 2 * y + 3 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x - 2 * y - 3 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x + 3 * y + 2 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x - 3 * y + 2 * z) ∧
    ¬ (11 : ℤ) ∣ (3 * x - 3 * y - 2 * z) := by
  have ex : ∃ t, Rep n t := ⟨x.natAbs, y, z, by simpa only [Int.natCast_natAbs, sq_abs] using he.symm⟩
  have bar := least_barrier ex
  have ph : 0 < (h n : ℤ) := by
    apply Int.natCast_pos.mpr; by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at near
  have nearZ : (n : ℤ) < 12 * (h n : ℤ)^2 := by exact_mod_cast near
  obtain ⟨lx, xhi, yz2, y2, z2, h2xz, hx2y⟩ := bounds_12 bar he hx xy yz ph nearZ
  have h7y : 7 * y < 17 * (h n : ℤ) := by by_contra! b; nlinarith only [y2, pow_le_pow_left₀ (show 0 ≤ 17 * (h n : ℤ) by omega) b 2]
  have h3x2z : 3 * x + 2 * z < 11 * (h n : ℤ) := by
    by_contra! b; nlinarith only [h2xz, sq_nonneg (4 * x - 3 * z), pow_le_pow_left₀ (show 0 ≤ 11 * (h n : ℤ) by omega) b 2]
  have h4yz : 4 * (y + z) < 20 * (h n : ℤ) := by
    by_contra! b; nlinarith only [yz2, sq_nonneg (y - z), pow_le_pow_left₀ (show 0 ≤ 20 * (h n : ℤ) by omega) b 2]
  have h7z : 7 * z < 23 * (h n : ℤ) := by by_contra! b; nlinarith only [z2, pow_le_pow_left₀ (show 0 ≤ 23 * (h n : ℤ) by omega) b 2]
  have h2x3y : 2 * x + 3 * y < 11 * (h n : ℤ) := by
    by_contra! b; nlinarith only [hx2y, sq_nonneg (3 * x - 4 * y), pow_le_pow_left₀ (show 0 ≤ 11 * (h n : ℤ) by omega) b 2]
  have h6z : 6 * z < 22 * (h n : ℤ) := by by_contra! b; nlinarith only [z2, pow_le_pow_left₀ (show 0 ≤ 22 * (h n : ℤ) by omega) b 2]
  have h2z : 2 * z < 14 * (h n : ℤ) := by by_contra! b; nlinarith only [z2, pow_le_pow_left₀ (show 0 ≤ 14 * (h n : ℤ) by omega) b 2]
  have h4y : 4 * y < 20 * (h n : ℤ) := by by_contra! b; nlinarith only [y2, pow_le_pow_left₀ (show 0 ≤ 20 * (h n : ℤ) by omega) b 2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd; exact refl_beat (q := 11) (u := 2) (v := -3) (w := -3) (by decide) (by norm_num) he bar
      (by rwa [show (2:ℤ)*x+(-3)*y+(-3)*z = 2*x-3*y-3*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := -2) (w := 3) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x+(-2)*y+3*z = 3*x-2*y+3*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := -2) (w := -3) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x+(-2)*y+(-3)*z = 3*x-2*y-3*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := 3) (w := 2) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x+3*y+2*z = 3*x+3*y+2*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := -3) (w := 2) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x+(-3)*y+2*z = 3*x-3*y+2*z by ring]) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd; exact refl_beat (q := 11) (u := 3) (v := -3) (w := -2) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x+(-3)*y+(-2)*z = 3*x-3*y-2*z by ring]) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))

private theorem q13_12_no_hit {n : ℕ} (near : n < 12 * (h n)^2)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = (n : ℤ))
    (hx : 0 ≤ x) (xy : x ≤ y) (yz : y ≤ z) :
    ¬ (13 : ℤ) ∣ (x + 3 * y + 4 * z) ∧
    ¬ (13 : ℤ) ∣ (x + 4 * y + 3 * z) ∧
    ¬ (13 : ℤ) ∣ (3 * x - y - 4 * z) ∧
    ¬ (13 : ℤ) ∣ (3 * x - 4 * y - z) ∧
    ¬ (13 : ℤ) ∣ (4 * x - y + 3 * z) ∧
    ¬ (13 : ℤ) ∣ (4 * x + 3 * y - z) := by
  have ex : ∃ t, Rep n t := ⟨x.natAbs, y, z, by simpa only [Int.natCast_natAbs, sq_abs] using he.symm⟩
  have bar := least_barrier ex
  have ph : 0 < (h n : ℤ) := by
    apply Int.natCast_pos.mpr; by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at near
  have nearZ : (n : ℤ) < 12 * (h n : ℤ)^2 := by exact_mod_cast near
  obtain ⟨lx, xhi, yz2, _, _, _, _⟩ := bounds_12 bar he hx xy yz ph nearZ
  have h3y4z : 3 * y + 4 * z < 25 * (h n : ℤ) := by
    nlinarith [sq_nonneg (4 * y - 3 * z), sq_nonneg (3 * y + 4 * z - 25 * (h n : ℤ))]
  have h4y3z : 4 * y + 3 * z < 25 * (h n : ℤ) := by
    nlinarith [sq_nonneg (3 * y - 4 * z), sq_nonneg (4 * y + 3 * z - 25 * (h n : ℤ))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd; exact refl_beat (q := 13) (u := 1) (v := 3) (w := 4) (by decide) (by norm_num) he bar
      (by rwa [show (1:ℤ)*x+3*y+4*z = x+3*y+4*z by ring]) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd; exact refl_beat (q := 13) (u := 1) (v := 4) (w := 3) (by decide) (by norm_num) he bar
      (by rwa [show (1:ℤ)*x+4*y+3*z = x+4*y+3*z by ring]) (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩))
  · intro hd; exact refl_beat (q := 13) (u := 3) (v := -1) (w := -4) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x+(-1)*y+(-4)*z = 3*x-y-4*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 13) (u := 3) (v := -4) (w := -1) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x+(-4)*y+(-1)*z = 3*x-4*y-z by ring]) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 13) (u := 4) (v := -1) (w := 3) (by decide) (by norm_num) he bar
      (by rwa [show (4:ℤ)*x+(-1)*y+3*z = 4*x-y+3*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 13) (u := 4) (v := 3) (w := -1) (by decide) (by norm_num) he bar
      (by rwa [show (4:ℤ)*x+3*y+(-1)*z = 4*x+3*y-z by ring]) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))

private theorem q17_12_no_hit {n : ℕ} (near : n < 12 * (h n)^2)
    {x y z : ℤ} (he : x^2 + y^2 + z^2 = (n : ℤ))
    (hx : 0 ≤ x) (xy : x ≤ y) (yz : y ≤ z) :
    ¬ (17 : ℤ) ∣ (3 * y - 5 * z) ∧
    ¬ (17 : ℤ) ∣ (5 * y + 3 * z) ∧
    ¬ (17 : ℤ) ∣ (3 * x - 5 * z) ∧
    ¬ (17 : ℤ) ∣ (3 * x - 5 * y) ∧
    ¬ (17 : ℤ) ∣ (5 * x + 3 * z) ∧
    ¬ (17 : ℤ) ∣ (5 * x + 3 * y) ∧
    ¬ (17 : ℤ) ∣ (3 * x - 3 * y - 4 * z) := by
  have ex : ∃ t, Rep n t := ⟨x.natAbs, y, z, by simpa only [Int.natCast_natAbs, sq_abs] using he.symm⟩
  have bar := least_barrier ex
  have ph : 0 < (h n : ℤ) := by
    apply Int.natCast_pos.mpr; by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at near
  have nearZ : (n : ℤ) < 12 * (h n : ℤ)^2 := by exact_mod_cast near
  obtain ⟨lx, xhi, _, y2, z2, _, _⟩ := bounds_12 bar he hx xy yz ph nearZ
  have h7y : 7 * y < 17 * (h n : ℤ) := by nlinarith
  have h8z : 8 * z < 32 * (h n : ℤ) := by nlinarith
  have h8y : 8 * y < 32 * (h n : ℤ) := by nlinarith
  have h11y : 11 * y < 29 * (h n : ℤ) := by nlinarith
  have hz17 : z < 17 * (h n : ℤ) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd; exact refl_beat (q := 17) (u := 0) (v := 3) (w := -5) (by decide) (by norm_num) he bar
      (by rwa [show (0:ℤ)*x+3*y+(-5)*z = 3*y-5*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 17) (u := 0) (v := 5) (w := 3) (by decide) (by norm_num) he bar
      (by rwa [show (0:ℤ)*x+5*y+3*z = 5*y+3*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 17) (u := 3) (v := 0) (w := -5) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x+0*y+(-5)*z = 3*x-5*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 17) (u := 3) (v := -5) (w := 0) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x+(-5)*y+0*z = 3*x-5*y by ring]) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 17) (u := 5) (v := 0) (w := 3) (by decide) (by norm_num) he bar
      (by rwa [show (5:ℤ)*x+0*y+3*z = 5*x+3*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 17) (u := 5) (v := 3) (w := 0) (by decide) (by norm_num) he bar
      (by rwa [show (5:ℤ)*x+3*y+0*z = 5*x+3*y by ring]) (Or.inr (Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)))
  · intro hd; exact refl_beat (q := 17) (u := 3) (v := -3) (w := -4) (by decide) (by norm_num) he bar
      (by rwa [show (3:ℤ)*x+(-3)*y+(-4)*z = 3*x-3*y-4*z by ring]) (Or.inr (Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)))

/-- Regime n < 6 * a(n)^2 with p ≥ 7 dividing a(n): weaker than R3.H1 (and
R3.H1.R1), concluding only 6 * a(n)^2 ≤ n after unconditionally eliminating
n % 3 = 2, n % 5 ∈ {0, 1, 4}, n % 8 = 7, squares, non-squarefree q^2 * m
for m ≤ 753 outside {3, 22, 43, 142, 427}, and 78.3%–95.0% of n % 7 ∈
{3, 5, 6} via the mod-7/mod-21 reflection cascades. -/
def H1 : Prop := ∀ n p : ℕ, 753 < n → ¬4 ∣ n → ¬9 ∣ n → ¬25 ∣ n →
    (n : ZMod 3) ≠ 2 → ((n : ZMod 5) = 2 ∨ (n : ZMod 5) = 3) →
    n % 8 ≠ 7 → ¬IsSquare n → p.Prime → 5 < p → p ∣ (a n).toNat →
    (p % 4 = 3 → p ∣ n → p^2 ∣ n ∧ (a n).toNat = p * (a (n / p^2)).toNat ∧
      ((753 < n / p^2 ∧ ¬p ∣ (a (n / p^2)).toNat) ∨ (11 ≤ p ∧ (n / p^2 = 3 ∨ n / p^2 = 6 ∨ n / p^2 = 11 ∨ n / p^2 = 22 ∨ n / p^2 = 43 ∨ n / p^2 = 67 ∨ n / p^2 = 70 ∨ n / p^2 = 133 ∨ n / p^2 = 142 ∨ n / p^2 = 267 ∨ n / p^2 = 427 ∨ n / p^2 = 438 ∨ n / p^2 = 753)))) →
    (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 → ¬IsSquare (-(n : ZMod 11)) ∧ ¬IsSquare (-(n : ZMod 23))) →
    (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 → (n : ZMod 3) = 0 →
      ¬IsSquare (-(n : ZMod 17)) ∧ ¬IsSquare (-(n : ZMod 47))) →
    (∀ q : ℕ, q.Prime → 7 ≤ q → q^2 ∣ n →
      753 < n / q^2 ∨ n / q^2 = 3 ∨ n / q^2 = 22 ∨ n / q^2 = 43 ∨ n / q^2 = 142 ∨ n / q^2 = 427) →
    (∀ x y z : ℕ, x^2 + y^2 + z^2 = n →
      (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 → (x : ZMod 7) = y ∧ (y : ZMod 7) = z) ∧
      (n % 7 = 0 → ((y : ZMod 7) = 2 * x ∧ (z : ZMod 7) = 4 * x) ∨
        ((y : ZMod 7) = 4 * x ∧ (z : ZMod 7) = 2 * x))) →
    6 * (a n).toNat^2 ≤ n

/-- Leftover regime 6 * a(n)^2 ≤ n < 12 * a(n)^2 with n % 7 ∈ {3, 5, 6} and
p ≥ 7 dividing a(n): twelve denominator-7 reflections restrict every sorted
representation to 6 of 28 projective lines mod 7 (78.6% eliminated), alongside
the denominator-5, 11, 13, and 17 reflection filters, mod-8, square,
p ≡ 3 (mod 4) divisibility, and small-quotient descent reductions. -/
def H2 : Prop := ∀ n p : ℕ, 753 < n → ¬4 ∣ n → ¬9 ∣ n → ¬25 ∣ n →
    n % 8 ≠ 7 → ¬IsSquare n → p.Prime → 5 < p → p ∣ (a n).toNat →
    6 * (a n).toNat^2 ≤ n → (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) →
    (p % 4 = 3 → p ∣ n → p^2 ∣ n ∧ (a n).toNat = p * (a (n / p^2)).toNat ∧
      ((753 < n / p^2 ∧ ¬p ∣ (a (n / p^2)).toNat) ∨ (11 ≤ p ∧ (n / p^2 = 3 ∨ n / p^2 = 6 ∨ n / p^2 = 11 ∨ n / p^2 = 22 ∨ n / p^2 = 43 ∨ n / p^2 = 67 ∨ n / p^2 = 70 ∨ n / p^2 = 133 ∨ n / p^2 = 142 ∨ n / p^2 = 267 ∨ n / p^2 = 427 ∨ n / p^2 = 438 ∨ n / p^2 = 753)))) →
    (∀ q : ℕ, q.Prime → 7 ≤ q → q^2 ∣ n → 753 < n / q^2 ∨ n / q^2 = 3 ∨ n / q^2 = 6 ∨ n / q^2 = 11 ∨ n / q^2 = 22 ∨ n / q^2 = 43 ∨ n / q^2 = 67 ∨ n / q^2 = 70 ∨ n / q^2 = 133 ∨ n / q^2 = 142 ∨ n / q^2 = 267 ∨ n / q^2 = 427 ∨ n / q^2 = 438 ∨ n / q^2 = 753) →
    (∀ x y z : ℕ, x ≤ y → y ≤ z → x^2+y^2+z^2 = n →
      (((x : ZMod 7)=0 ∧ (z : ZMod 7)=5*y) ∨ ((y : ZMod 7)=0 ∧ (z : ZMod 7)=5*x) ∨
       ((y : ZMod 7)=x ∧ (z : ZMod 7)=x) ∨ ((y : ZMod 7)=x ∧ (z : ZMod 7)=2*x) ∨
       ((y : ZMod 7)=2*x ∧ (z : ZMod 7)=6*x) ∨ ((y : ZMod 7)=4*x ∧ (z : ZMod 7)=3*x)) ∧
      ¬(5:ℤ)∣(4*x-3*y) ∧ ¬(11:ℤ)∣(2*x-3*y-3*z) ∧ ¬(11:ℤ)∣(3*x-2*y+3*z) ∧
      ¬(11:ℤ)∣(3*x-2*y-3*z) ∧ ¬(11:ℤ)∣(3*x+3*y+2*z) ∧ ¬(11:ℤ)∣(3*x-3*y+2*z) ∧
      ¬(11:ℤ)∣(3*x-3*y-2*z) ∧ ¬(13:ℤ)∣(x+3*y+4*z) ∧ ¬(13:ℤ)∣(x+4*y+3*z) ∧
      ¬(13:ℤ)∣(3*x-y-4*z) ∧ ¬(13:ℤ)∣(3*x-4*y-z) ∧ ¬(13:ℤ)∣(4*x-y+3*z) ∧
      ¬(13:ℤ)∣(4*x+3*y-z) ∧ ¬(17:ℤ)∣(3*y-5*z) ∧ ¬(17:ℤ)∣(5*y+3*z) ∧
      ¬(17:ℤ)∣(3*x-5*z) ∧ ¬(17:ℤ)∣(3*x-5*y) ∧ ¬(17:ℤ)∣(5*x+3*z) ∧
      ¬(17:ℤ)∣(5*x+3*y) ∧ ¬(17:ℤ)∣(3*x-3*y-4*z)) →
    12 * (a n).toNat^2 ≤ n

/-- Leftover regime 6 * a(n)^2 ≤ n < 12 * a(n)^2 with n % 7 = 0 and p ≥ 7
dividing a(n): twelve denominator-7 reflections restrict every sorted
representation to 4 of 8 projective lines mod 7 (50% eliminated), alongside
the denominator-5, 11, 13, and 17 reflection filters, mod-8, square,
p ≡ 3 (mod 4) divisibility, and small-quotient descent reductions. -/
def H3 : Prop := ∀ n p : ℕ, 753 < n → ¬4 ∣ n → ¬9 ∣ n → ¬25 ∣ n →
    n % 8 ≠ 7 → ¬IsSquare n → p.Prime → 5 < p → p ∣ (a n).toNat →
    6 * (a n).toNat^2 ≤ n → n % 7 = 0 →
    (p % 4 = 3 → p ∣ n → p^2 ∣ n ∧ (a n).toNat = p * (a (n / p^2)).toNat ∧
      ((753 < n / p^2 ∧ ¬p ∣ (a (n / p^2)).toNat) ∨ (11 ≤ p ∧ (n / p^2 = 3 ∨ n / p^2 = 6 ∨ n / p^2 = 11 ∨ n / p^2 = 22 ∨ n / p^2 = 43 ∨ n / p^2 = 67 ∨ n / p^2 = 70 ∨ n / p^2 = 133 ∨ n / p^2 = 142 ∨ n / p^2 = 267 ∨ n / p^2 = 427 ∨ n / p^2 = 438 ∨ n / p^2 = 753)))) →
    (∀ q : ℕ, q.Prime → 7 ≤ q → q^2 ∣ n → 753 < n / q^2 ∨ n / q^2 = 3 ∨ n / q^2 = 6 ∨ n / q^2 = 11 ∨ n / q^2 = 22 ∨ n / q^2 = 43 ∨ n / q^2 = 67 ∨ n / q^2 = 70 ∨ n / q^2 = 133 ∨ n / q^2 = 142 ∨ n / q^2 = 267 ∨ n / q^2 = 427 ∨ n / q^2 = 438 ∨ n / q^2 = 753) →
    (∀ x y z : ℕ, x ≤ y → y ≤ z → x^2+y^2+z^2 = n →
      (((y : ZMod 7)=2*x ∧ (z : ZMod 7)=4*x) ∨ ((y : ZMod 7)=3*x ∧ (z : ZMod 7)=5*x) ∨
       ((y : ZMod 7)=4*x ∧ (z : ZMod 7)=2*x) ∨ ((y : ZMod 7)=5*x ∧ (z : ZMod 7)=4*x)) ∧
      ¬(5:ℤ)∣(4*x-3*y) ∧ ¬(11:ℤ)∣(2*x-3*y-3*z) ∧ ¬(11:ℤ)∣(3*x-2*y+3*z) ∧
      ¬(11:ℤ)∣(3*x-2*y-3*z) ∧ ¬(11:ℤ)∣(3*x+3*y+2*z) ∧ ¬(11:ℤ)∣(3*x-3*y+2*z) ∧
      ¬(11:ℤ)∣(3*x-3*y-2*z) ∧ ¬(13:ℤ)∣(x+3*y+4*z) ∧ ¬(13:ℤ)∣(x+4*y+3*z) ∧
      ¬(13:ℤ)∣(3*x-y-4*z) ∧ ¬(13:ℤ)∣(3*x-4*y-z) ∧ ¬(13:ℤ)∣(4*x-y+3*z) ∧
      ¬(13:ℤ)∣(4*x+3*y-z) ∧ ¬(17:ℤ)∣(3*y-5*z) ∧ ¬(17:ℤ)∣(5*y+3*z) ∧
      ¬(17:ℤ)∣(3*x-5*z) ∧ ¬(17:ℤ)∣(3*x-5*y) ∧ ¬(17:ℤ)∣(5*x+3*z) ∧
      ¬(17:ℤ)∣(5*x+3*y) ∧ ¬(17:ℤ)∣(3*x-3*y-4*z)) →
    12 * (a n).toNat^2 ≤ n

/-- Leftover regime 6 * a(n)^2 ≤ n < 12 * a(n)^2 with n % 7 ∈ {1, 2, 4} and
p ≥ 7 dividing a(n): enforces the denominator-5, 11 (eliminating 77.3% of
directions on n % 11 ∈ {2, 6, 7, 8, 10} and 50% on n % 11 = 0), 13, and 17
reflection filters on all sorted representations, alongside the mod-8, square,
p ≡ 3 (mod 4) divisibility, and small-quotient descent reductions. -/
def H4 : Prop := ∀ n p : ℕ, 753 < n → ¬4 ∣ n → ¬9 ∣ n → ¬25 ∣ n →
    n % 8 ≠ 7 → ¬IsSquare n → p.Prime → 5 < p → p ∣ (a n).toNat →
    6 * (a n).toNat^2 ≤ n → (n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) →
    (p % 4 = 3 → p ∣ n → p^2 ∣ n ∧ (a n).toNat = p * (a (n / p^2)).toNat ∧
      ((753 < n / p^2 ∧ ¬p ∣ (a (n / p^2)).toNat) ∨ (11 ≤ p ∧ (n / p^2 = 3 ∨ n / p^2 = 6 ∨ n / p^2 = 11 ∨ n / p^2 = 22 ∨ n / p^2 = 43 ∨ n / p^2 = 67 ∨ n / p^2 = 70 ∨ n / p^2 = 133 ∨ n / p^2 = 142 ∨ n / p^2 = 267 ∨ n / p^2 = 427 ∨ n / p^2 = 438 ∨ n / p^2 = 753)))) →
    (∀ q : ℕ, q.Prime → 7 ≤ q → q^2 ∣ n → 753 < n / q^2 ∨ n / q^2 = 3 ∨ n / q^2 = 6 ∨ n / q^2 = 11 ∨ n / q^2 = 22 ∨ n / q^2 = 43 ∨ n / q^2 = 67 ∨ n / q^2 = 70 ∨ n / q^2 = 133 ∨ n / q^2 = 142 ∨ n / q^2 = 267 ∨ n / q^2 = 427 ∨ n / q^2 = 438 ∨ n / q^2 = 753) →
    (∀ x y z : ℕ, x ≤ y → y ≤ z → x^2 + y^2 + z^2 = n →
      ¬(5 : ℤ) ∣ (4 * x - 3 * y) ∧
      ¬(11 : ℤ) ∣ (2 * x - 3 * y - 3 * z) ∧ ¬(11 : ℤ) ∣ (3 * x - 2 * y + 3 * z) ∧
      ¬(11 : ℤ) ∣ (3 * x - 2 * y - 3 * z) ∧ ¬(11 : ℤ) ∣ (3 * x + 3 * y + 2 * z) ∧
      ¬(11 : ℤ) ∣ (3 * x - 3 * y + 2 * z) ∧ ¬(11 : ℤ) ∣ (3 * x - 3 * y - 2 * z) ∧
      ¬(13 : ℤ) ∣ (x + 3 * y + 4 * z) ∧ ¬(13 : ℤ) ∣ (x + 4 * y + 3 * z) ∧
      ¬(13 : ℤ) ∣ (3 * x - y - 4 * z) ∧ ¬(13 : ℤ) ∣ (3 * x - 4 * y - z) ∧
      ¬(13 : ℤ) ∣ (4 * x - y + 3 * z) ∧ ¬(13 : ℤ) ∣ (4 * x + 3 * y - z) ∧
      ¬(17 : ℤ) ∣ (3 * y - 5 * z) ∧ ¬(17 : ℤ) ∣ (5 * y + 3 * z) ∧
      ¬(17 : ℤ) ∣ (3 * x - 5 * z) ∧ ¬(17 : ℤ) ∣ (3 * x - 5 * y) ∧
      ¬(17 : ℤ) ∣ (5 * x + 3 * z) ∧ ¬(17 : ℤ) ∣ (5 * x + 3 * y) ∧
      ¬(17 : ℤ) ∣ (3 * x - 3 * y - 4 * z)) →
    12 * (a n).toNat^2 ≤ n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a375204_R3.H2 := by
  intro hh1 hh2 hh3 hh4 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hn h4 h9 h25 hp hp5 hpa
    change 12 * (h n)^2 ≤ n
    by_cases h8 : n % 8 = 7
    · exact mod8_seven_12 h8
    by_cases hsq : IsSquare n
    · exact isSquare_12 hsq
    by_cases ex : ∃ x, Rep n x
    · -- First eliminate q^2 | n with m = n / q^2 <= 753 and m not in bad12
      by_cases hq_sm : ∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q^2 ∣ n ∧ n / q^2 ≤ 753 ∧
          ¬ (n / q^2 = 3 ∨ n / q^2 = 6 ∨ n / q^2 = 11 ∨ n / q^2 = 22 ∨ n / q^2 = 43 ∨ n / q^2 = 67 ∨ n / q^2 = 70 ∨ n / q^2 = 133 ∨ n / q^2 = 142 ∨ n / q^2 = 267 ∨ n / q^2 = 427 ∨ n / q^2 = 438 ∨ n / q^2 = 753)
      · obtain ⟨q, hq, hq7, hdvd, hms, hnotexc⟩ := hq_sm
        set m := n / q^2
        have hnm : n = q * q * m := by
          calc n = q^2 * m := (Nat.mul_div_cancel' hdvd).symm
            _ = q * q * m := by rw [pow_two]
        have hm4 : ¬4 ∣ m := fun hd => h4 (dvd_trans hd ⟨q * q, by linarith⟩)
        have hm9 : ¬9 ∣ m := fun hd => h9 (dvd_trans hd ⟨q * q, by linarith⟩)
        have hm25 : ¬25 ∣ m := fun hd => h25 (dvd_trans hd ⟨q * q, by linarith⟩)
        push Not at hnotexc
        have hm_b := small_bound_12 hms hm4 hm9 hm25 hnotexc
        by_cases exm : ∃ x, Rep m x
        · obtain ⟨y, z, he⟩ := (h_rep exm).1
          have hr : Rep n (q * h m) := ⟨(q : ℤ) * y, (q : ℤ) * z, by
            rw [hnm]; push_cast; linear_combination (q : ℤ)^2 * he⟩
          have hle := h_le_of_rep hr
          have : q^2 * (h m)^2 = (q * h m)^2 := by ring
          nlinarith [Nat.pow_le_pow_left hle 2, pow_two q]
        · exact absurd (rep_of_sq_mul hq.pos (hnm ▸ ex)) exm
      push Not at hq_sm
      have hsq_all : ∀ q : ℕ, q.Prime → 7 ≤ q → q^2 ∣ n → 753 < n / q^2 ∨ n / q^2 = 3 ∨ n / q^2 = 6 ∨ n / q^2 = 11 ∨ n / q^2 = 22 ∨ n / q^2 = 43 ∨ n / q^2 = 67 ∨ n / q^2 = 70 ∨ n / q^2 = 133 ∨ n / q^2 = 142 ∨ n / q^2 = 267 ∨ n / q^2 = 427 ∨ n / q^2 = 438 ∨ n / q^2 = 753 := by
        intro q hq hq7 hdvd
        by_cases hgt : 753 < n / q^2
        · exact Or.inl hgt
        · exact Or.inr (hq_sm q hq hq7 hdvd (by omega))
      -- Eliminate p = 7, 7 | n, n / 49 <= 753 (even for bad12!)
      by_cases hp7_sm : p = 7 ∧ 7 ∣ n ∧ n / 49 ≤ 753
      · obtain ⟨rfl, h7n, hms⟩ := hp7_sm
        obtain ⟨hsq7, hheq⟩ := p_dvd_n_imp_sq_dvd hp (by decide) hpa h7n ex
        set m := n / 49
        have hnm : n = 49 * m := by
          have := (Nat.mul_div_cancel' hsq7).symm; norm_num at this; exact this
        have hm4 : ¬4 ∣ m := fun hd => h4 (dvd_trans hd ⟨49, by linarith⟩)
        have hm9 : ¬9 ∣ m := fun hd => h9 (dvd_trans hd ⟨49, by linarith⟩)
        have hm25 : ¬25 ∣ m := fun hd => h25 (dvd_trans hd ⟨49, by linarith⟩)
        by_cases hexc : m ≠ 3 ∧ m ≠ 6 ∧ m ≠ 11 ∧ m ≠ 22 ∧ m ≠ 43 ∧ m ≠ 67 ∧ m ≠ 70 ∧ m ≠ 133 ∧ m ≠ 142 ∧ m ≠ 267 ∧ m ≠ 427 ∧ m ≠ 438 ∧ m ≠ 753
        · have hm_b := small_bound_12 hms hm4 hm9 hm25 hexc
          have h49m : 12 * (7 * h m)^2 = 49 * (12 * (h m)^2) := by ring
          have hheq' : h n = 7 * h m := by simpa [m, show (7 : ℕ)^2 = 49 by decide] using hheq
          rw [hheq', hnm, h49m]; exact Nat.mul_le_mul_left 49 hm_b
        · have hbad : m = 3 ∨ m = 6 ∨ m = 11 ∨ m = 22 ∨ m = 43 ∨ m = 67 ∨ m = 70 ∨ m = 133 ∨ m = 142 ∨ m = 267 ∨ m = 427 ∨ m = 438 ∨ m = 753 := by tauto
          rw [hnm]; exact bad49_ok hbad
      -- Eliminate p % 4 = 3, p | n, p | h (n / p^2) (via ih!)
      by_cases hp_rec : p % 4 = 3 ∧ p ∣ n ∧ 753 < n / p^2 ∧ p ∣ h (n / p^2)
      · obtain ⟨hp4, hpn, hmb, hpm⟩ := hp_rec
        obtain ⟨hsqp, hheq⟩ := p_dvd_n_imp_sq_dvd hp hp4 hpa hpn ex
        set m := n / p^2
        have hnm : n = p^2 * m := (Nat.mul_div_cancel' hsqp).symm
        have hm_pos : 0 < m := by omega
        have hmlt : m < n := by
          have hp7 : 7 ≤ p := by
            by_contra! hlt
            interval_cases p <;> first | omega | exact absurd hp (by decide)
          have hp2 : 49 ≤ p^2 := by nlinarith
          nlinarith
        have hm4 : ¬4 ∣ m := fun hd => h4 (dvd_trans hd ⟨p^2, by linarith⟩)
        have hm9 : ¬9 ∣ m := fun hd => h9 (dvd_trans hd ⟨p^2, by linarith⟩)
        have hm25 : ¬25 ∣ m := fun hd => h25 (dvd_trans hd ⟨p^2, by linarith⟩)
        have hm_b : 12 * (h m)^2 ≤ m := ih m hmlt p hmb hm4 hm9 hm25 hp hp5 hpm
        have hpm2 : 12 * (p * h m)^2 = p^2 * (12 * (h m)^2) := by ring
        rw [hheq, hnm, hpm2]; exact Nat.mul_le_mul_left (p^2) hm_b
      -- Also note: when p % 4 = 3 and p | n, either n / p^2 > 753 OR (p >= 11 and n / p^2 in bad12)!
      have hp_info : p % 4 = 3 → p ∣ n → p^2 ∣ n ∧ (a n).toNat = p * (a (n / p^2)).toNat ∧
          ((753 < n / p^2 ∧ ¬p ∣ (a (n / p^2)).toNat) ∨ (11 ≤ p ∧ (n / p^2 = 3 ∨ n / p^2 = 6 ∨ n / p^2 = 11 ∨ n / p^2 = 22 ∨ n / p^2 = 43 ∨ n / p^2 = 67 ∨ n / p^2 = 70 ∨ n / p^2 = 133 ∨ n / p^2 = 142 ∨ n / p^2 = 267 ∨ n / p^2 = 427 ∨ n / p^2 = 438 ∨ n / p^2 = 753))) := by
        intro hp4 hpn
        obtain ⟨hsqp, hheq⟩ := p_dvd_n_imp_sq_dvd hp hp4 hpa hpn ex
        refine ⟨hsqp, hheq, ?_⟩
        by_cases hgt : 753 < n / p^2
        · exact Or.inl ⟨hgt, fun hpm => hp_rec ⟨hp4, hpn, hgt, hpm⟩⟩
        · have hp11 : 11 ≤ p := by
            by_contra! hlt
            have hp7 : p = 7 := by
              interval_cases p <;> first | rfl | omega | exact absurd hp (by decide)
            exact hp7_sm ⟨hp7, hp7 ▸ hpn, by rw [hp7] at hgt; norm_num at hgt; omega⟩
          have hbad := (hsq_all p hp (by omega) hsqp).resolve_left hgt
          exact Or.inr ⟨hp11, hbad⟩
      -- Regime A: prove 6 * (h n)^2 <= n unconditionally + hh1!
      have h6 : 6 * (h n)^2 ≤ n := by
        by_contra! near6
        have h3ne : (n : ZMod 3) ≠ 2 := fun h3 => (six_residues n (Or.inl h3)).not_gt near6
        have h5ok : (n : ZMod 5) = 2 ∨ (n : ZMod 5) = 3 := by
          by_contra! hno; exact (six_residues n (Or.inr hno)).not_gt near6
        have hsq6 : ∀ q : ℕ, q.Prime → 7 ≤ q → q^2 ∣ n →
            753 < n / q^2 ∨ n / q^2 = 3 ∨ n / q^2 = 22 ∨ n / q^2 = 43 ∨ n / q^2 = 142 ∨ n / q^2 = 427 := by
          intro q hq hq7 hdvd
          by_cases hgt : 753 < n / q^2
          · exact Or.inl hgt
          · right
            by_contra! hnotexc
            set m := n / q^2
            have hnm : n = q * q * m := by
              calc n = q^2 * m := (Nat.mul_div_cancel' hdvd).symm
                _ = q * q * m := by rw [pow_two]
            have hm4 : ¬4 ∣ m := fun hd => h4 (dvd_trans hd ⟨q * q, by linarith⟩)
            have hm9 : ¬9 ∣ m := fun hd => h9 (dvd_trans hd ⟨q * q, by linarith⟩)
            have hq3 : q % 3 = 1 ∨ q % 3 = 2 := by
              have hnd : ¬3 ∣ q := fun hd => by rcases (Nat.dvd_prime hq).mp hd with e | e <;> omega
              omega
            have hq2_3 : (q * q) % 3 = 1 := by rw [Nat.mul_mod]; rcases hq3 with e | e <;> rw [e]
            have hm3 : m % 3 ≠ 2 := by
              have hn3 : n % 3 ≠ 2 := fun h2 => h3ne (by rw [zmod_eq_of_mod_eq (m := 3) (u := n) (v := 2) (by omega)]; decide)
              rw [hnm, Nat.mul_mod, hq2_3, one_mul, Nat.mod_mod] at hn3; exact hn3
            have hq5 : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by
              have hnd : ¬5 ∣ q := fun hd => by rcases (Nat.dvd_prime hq).mp hd with e | e <;> omega
              omega
            have hq2_5 : (q * q) % 5 = 1 ∨ (q * q) % 5 = 4 := by
              rw [Nat.mul_mod]; rcases hq5 with e | e | e | e <;> rw [e] <;> decide
            have hm5 : m % 5 = 2 ∨ m % 5 = 3 := by
              have hn5 : n % 5 = 2 ∨ n % 5 = 3 := by
                have := Nat.mod_lt n (by decide : 0 < 5)
                have h5' : ((n % 5 : ℕ) : ZMod 5) = 2 ∨ ((n % 5 : ℕ) : ZMod 5) = 3 := by
                  have e : (n : ZMod 5) = ((n % 5 : ℕ) : ZMod 5) := zmod_eq_of_mod_eq (by simp)
                  rwa [e] at h5ok
                set r5 := n % 5
                interval_cases r5 <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; rcases h5' with q | q <;> exact absurd q (by decide))
              rw [hnm, Nat.mul_mod] at hn5
              have := Nat.mod_lt m (by decide : 0 < 5)
              set rm5 := m % 5
              rcases hq2_5 with ep | ep <;> rw [ep] at hn5 <;> interval_cases rm5 <;> omega
            have hmb6 := small_bound (by omega) hm4 hm9 hm3 hm5 hnotexc
            by_cases exm : ∃ x, Rep m x
            · obtain ⟨y, z, he⟩ := (h_rep exm).1
              have hr : Rep n (q * h m) := ⟨(q : ℤ) * y, (q : ℤ) * z, by
                rw [hnm]; push_cast; linear_combination (q : ℤ)^2 * he⟩
              have hle := h_le_of_rep hr
              nlinarith [Nat.pow_le_pow_left hle 2]
            · exact absurd (rep_of_sq_mul hq.pos (hnm ▸ ex)) exm
        have h1123 : (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) →
            ¬IsSquare (-(n : ZMod 11)) ∧ ¬IsSquare (-(n : ZMod 23)) := by
          intro h356
          exact ⟨fun h11 => (mod7_kill_11 h356 h11).not_gt near6,
                 fun h23 => (mod7_kill_23 h356 h23).not_gt near6⟩
        have h1747 : (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) → (n : ZMod 3) = 0 →
            ¬IsSquare (-(n : ZMod 17)) ∧ ¬IsSquare (-(n : ZMod 47)) := by
          intro h356 h30
          have hm3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff n 3).mp h30)
          exact ⟨fun h17 => (mod21_kill_17 h356 hm3 h9 h17).not_gt near6,
                 fun h47 => (mod21_kill_47 h356 hm3 h9 h47).not_gt near6⟩
        have hreps6 : ∀ x y z : ℕ, x^2 + y^2 + z^2 = n →
            (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 → (x : ZMod 7) = y ∧ (y : ZMod 7) = z) ∧
            (n % 7 = 0 → ((y : ZMod 7) = 2 * x ∧ (z : ZMod 7) = 4 * x) ∨
              ((y : ZMod 7) = 4 * x ∧ (z : ZMod 7) = 2 * x)) :=
          fun x y z he => ⟨fun h356 => q7_forced_356 near6 h356 he, fun h70 => q7_forced_0 near6 h70 he⟩
        exact near6.not_ge (hh1 n p hn h4 h9 h25 h3ne h5ok h8 hsq hp hp5 hpa hp_info h1123 h1747 hsq6 hreps6)
      -- Regime B: 6 * (h n)^2 <= n < 12 * (h n)^2
      by_contra! near12
      have h7lt : n % 7 < 7 := Nat.mod_lt _ (by decide)
      have hfilters (x y z : ℕ) (xy : x ≤ y) (yz : y ≤ z) (he : x^2 + y^2 + z^2 = n) :
          ¬(5 : ℤ) ∣ (4 * x - 3 * y) ∧
          ¬(11 : ℤ) ∣ (2 * x - 3 * y - 3 * z) ∧ ¬(11 : ℤ) ∣ (3 * x - 2 * y + 3 * z) ∧
          ¬(11 : ℤ) ∣ (3 * x - 2 * y - 3 * z) ∧ ¬(11 : ℤ) ∣ (3 * x + 3 * y + 2 * z) ∧
          ¬(11 : ℤ) ∣ (3 * x - 3 * y + 2 * z) ∧ ¬(11 : ℤ) ∣ (3 * x - 3 * y - 2 * z) ∧
          ¬(13 : ℤ) ∣ (x + 3 * y + 4 * z) ∧ ¬(13 : ℤ) ∣ (x + 4 * y + 3 * z) ∧
          ¬(13 : ℤ) ∣ (3 * x - y - 4 * z) ∧ ¬(13 : ℤ) ∣ (3 * x - 4 * y - z) ∧
          ¬(13 : ℤ) ∣ (4 * x - y + 3 * z) ∧ ¬(13 : ℤ) ∣ (4 * x + 3 * y - z) ∧
          ¬(17 : ℤ) ∣ (3 * y - 5 * z) ∧ ¬(17 : ℤ) ∣ (5 * y + 3 * z) ∧
          ¬(17 : ℤ) ∣ (3 * x - 5 * z) ∧ ¬(17 : ℤ) ∣ (3 * x - 5 * y) ∧
          ¬(17 : ℤ) ∣ (5 * x + 3 * z) ∧ ¬(17 : ℤ) ∣ (5 * x + 3 * y) ∧
          ¬(17 : ℤ) ∣ (3 * x - 3 * y - 4 * z) := by
        have heZ : (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2 = (n : ℤ) := by exact_mod_cast he
        have hx0 : (0 : ℤ) ≤ x := by positivity
        have xyZ : (x : ℤ) ≤ y := by exact_mod_cast xy
        have yzZ : (y : ℤ) ≤ z := by exact_mod_cast yz
        have h5 := q5_12_no_hit near12 heZ hx0 xyZ yzZ
        obtain ⟨k1, k2, k3, k4, k5, k6⟩ := q11_12_no_hit near12 heZ hx0 xyZ yzZ
        obtain ⟨m1, m2, m3, m4, m5, m6⟩ := q13_12_no_hit near12 heZ hx0 xyZ yzZ
        obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := q17_12_no_hit near12 heZ hx0 xyZ yzZ
        exact ⟨h5, k1, k2, k3, k4, k5, k6, m1, m2, m3, m4, m5, m6, s1, s2, s3, s4, s5, s6, s7⟩
      by_cases h356 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6
      · exact near12.not_ge (hh2 n p hn h4 h9 h25 h8 hsq hp hp5 hpa h6 h356 hp_info hsq_all
          (fun x y z xy yz he => ⟨q7_12_forced_356 near12 h356 xy yz he, hfilters x y z xy yz he⟩))
      · by_cases h70 : n % 7 = 0
        · exact near12.not_ge (hh3 n p hn h4 h9 h25 h8 hsq hp hp5 hpa h6 h70 hp_info hsq_all
            (fun x y z xy yz he => ⟨q7_12_forced_0 near12 h70 xy yz he, hfilters x y z xy yz he⟩))
        · have h124 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by omega
          exact near12.not_ge (hh4 n p hn h4 h9 h25 h8 hsq hp hp5 hpa h6 h124 hp_info hsq_all hfilters)
    · simp [h_zero ex]

end OMA.R_oeis_a375204_R3_H2_R1
