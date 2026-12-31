import OMAReductions.R_OeisA81091_conjectureA81091_R2_H2_R1_H1_R1

/-
Certify 300 distinct primes of the form 2^n + 2^i + 1 with 0 < i < n <= 2*i
using Proth primality witnesses (a, n, i) with a^((p-1)/2) = p - 1 (mod p).
-/

namespace Proth81091_300

open OeisA81091

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let r := powModFuel k ((a * a) % m) (e / 2) m
      if e % 2 = 1 then (a * r) % m else r

private theorem powModFuel_eq (k : ℕ) : ∀ a e m : ℕ, e < 2 ^ k →
    powModFuel k a e m = a ^ e % m := by
  induction k with
  | zero =>
    intro a e m he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ k ih =>
    intro a e m he
    unfold powModFuel
    split_ifs with he0 hodd
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at he; omega
      rw [ih ((a * a) % m) (e / 2) m hlt]
      have h1 : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [h1, Nat.mul_mod_mod]
      congr 1
      have hdiv : 2 * (e / 2) + 1 = e := by omega
      rw [← pow_succ', hdiv]
    · have hlt : e / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at he; omega
      rw [ih ((a * a) % m) (e / 2) m hlt]
      have h1 : ((a * a) % m) ^ (e / 2) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [h1]
      have hdiv : 2 * (e / 2) = e := by omega
      rw [hdiv]

private theorem two_pow_dvd_of_not_half {d i k : ℕ} (hi : 0 < i)
    (hd : d ∣ 2 ^ i * k) (hnd : ¬ (d ∣ 2 ^ (i - 1) * k)) : 2 ^ i ∣ d := by
  set g := Nat.gcd d (2 ^ i)
  have hg_dvd_pow : g ∣ 2 ^ i := Nat.gcd_dvd_right d (2 ^ i)
  obtain ⟨v, hvi, hgv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_pow
  by_cases hv : v < i
  · exfalso
    have hg_pos : 0 < g := by rw [hgv]; positivity
    have hcop : Nat.Coprime (d / g) (2 ^ i / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d (2 ^ i))
    have hp_eq : g * (2 ^ i / g) = 2 ^ i := Nat.mul_div_cancel' hg_dvd_pow
    have hd' : d / g ∣ (2 ^ i / g) * k := by
      have hmul : g * (d / g) ∣ g * ((2 ^ i / g) * k) := by
        rw [hd_eq, ← mul_assoc, hp_eq]; exact hd
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul
    have hdk : d / g ∣ k := hcop.dvd_of_dvd_mul_left hd'
    have hg_half : g ∣ 2 ^ (i - 1) := by
      rw [hgv]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hdh : d ∣ 2 ^ (i - 1) * k := by
      rw [← hd_eq]
      exact mul_dvd_mul hg_half hdk
    exact hnd hdh
  · have hveq : v = i := by omega
    rw [hveq] at hgv
    rw [← hgv]
    exact Nat.gcd_dvd_left d (2 ^ i)

private theorem proth_prime {n i a : ℕ} (hi0 : 0 < i) (hin : i < n) (h2i : n ≤ 2 * i)
    (hw : powModFuel n a (2 ^ (n - 1) + 2 ^ (i - 1)) (2 ^ n + 2 ^ i + 1) = 2 ^ n + 2 ^ i) :
    (2 ^ n + 2 ^ i + 1).Prime := by
  set p := 2 ^ n + 2 ^ i + 1
  set h := 2 ^ (n - 1) + 2 ^ (i - 1)
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have h2i_eq : 2 ^ i = 2 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have h2h : 2 * h = 2 ^ n + 2 ^ i := by omega
  have he_lt : h < 2 ^ n := by
    have : 2 ^ (i - 1) < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hpow : a ^ h % p = 2 ^ n + 2 ^ i := by
    rw [← powModFuel_eq n a h p he_lt]; exact hw
  have hp_ge : 2 ≤ p := by
    have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega
  have hp_odd : p % 2 = 1 := by omega
  by_contra hnp
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ p := Nat.minFac_dvd p
  have hqsq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hqdvd
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hpdvd : p ∣ a ^ h + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]
    have : (2 ^ n + 2 ^ i + 1 % p) % p = 0 := by
      rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
      exact Nat.mod_self p
    exact this
  have hqdvd_a : q ∣ a ^ h + 1 := dvd_trans hqdvd hpdvd
  set x : ZMod q := (a : ZMod q)
  have hxh : x ^ h = -1 := by
    have h0 : ((a ^ h + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (a ^ h + 1) q).mpr hqdvd_a
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hneg1_ne : (-1 : ZMod q) ≠ 1 := by
    intro heq
    have h20 : ((2 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        calc (1 : ZMod q) + 1 = 1 + (-1) := by rw [heq]
          _ = 0 := add_neg_cancel 1
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using this
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    have hle2 : q ≤ 2 := Nat.le_of_dvd (by decide) hq2
    have hge2 : 2 ≤ q := hq.two_le
    omega
  have hx_pm1 : x ^ (p - 1) = 1 := by
    have hpm1 : p - 1 = h * 2 := by omega
    rw [hpm1, pow_mul, hxh]
    norm_num
  have hx0 : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by omega : p - 1 ≠ 0)] at hx_pm1
    exact zero_ne_one hx_pm1
  have hd_dvd : orderOf x ∣ p - 1 := orderOf_dvd_of_pow_eq_one hx_pm1
  have hd_not_h : ¬ (orderOf x ∣ h) := by
    intro hdh
    have hx1 : x ^ h = 1 := orderOf_dvd_iff_pow_eq_one.mp hdh
    rw [hxh] at hx1
    exact hneg1_ne hx1
  have hpm1_fac : p - 1 = 2 ^ i * (2 ^ (n - i) + 1) := by
    have hsplit : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
      rw [← pow_add, show i + (n - i) = n by omega]
    have : p - 1 = 2 ^ n + 2 ^ i := by omega
    rw [this, hsplit]; ring
  have hh_fac : h = 2 ^ (i - 1) * (2 ^ (n - i) + 1) := by
    have hsplit : 2 ^ (n - 1) = 2 ^ (i - 1) * 2 ^ (n - i) := by
      rw [← pow_add, show (i - 1) + (n - i) = n - 1 by omega]
    show 2 ^ (n - 1) + 2 ^ (i - 1) = _
    rw [hsplit]; ring
  have h2i_dvd_ord : 2 ^ i ∣ orderOf x := by
    rw [hpm1_fac] at hd_dvd
    rw [hh_fac] at hd_not_h
    exact two_pow_dvd_of_not_half hi0 hd_dvd hd_not_h
  have hflt : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hord_dvd_q : orderOf x ∣ q - 1 := orderOf_dvd_of_pow_eq_one hflt
  have h2i_dvd_q : 2 ^ i ∣ q - 1 := dvd_trans h2i_dvd_ord hord_dvd_q
  have hq_ge2 : 2 ≤ q := hq.two_le
  have h2i_le : 2 ^ i ≤ q - 1 := Nat.le_of_dvd (by omega) h2i_dvd_q
  have hsq_le : (2 ^ i + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2n_le : 2 ^ n ≤ 2 ^ (2 * i) := Nat.pow_le_pow_right (by decide) h2i
  have h2i_pos : 0 < 2 ^ i := by positivity
  have hexp : (2 ^ i + 1) ^ 2 = 2 ^ (2 * i) + 2 * 2 ^ i + 1 := by
    rw [pow_mul']; ring
  omega

private theorem bits_count_two_mul {m : ℕ} (hm : m ≠ 0) :
    (2 * m).bits.count true = m.bits.count true := by
  have hbit : Nat.bit false m = 2 * m := congrFun Nat.bit_false m
  rw [← hbit, Nat.bits_append_bit m false (fun h => absurd h hm)]
  simp

private theorem bits_count_two_mul_add_one (m : ℕ) :
    (2 * m + 1).bits.count true = m.bits.count true + 1 := by
  have hbit : Nat.bit true m = 2 * m + 1 := congrFun Nat.bit_true m
  rw [← hbit, Nat.bits_append_bit m true (fun _ => rfl)]
  simp

private theorem bits_count_pow_two_mul : ∀ (k m : ℕ), m ≠ 0 →
    (2 ^ k * m).bits.count true = m.bits.count true
  | 0, m, _ => by simp
  | k + 1, m, hm => by
    rw [pow_succ', mul_assoc, bits_count_two_mul (by positivity)]
    exact bits_count_pow_two_mul k m hm

private theorem bits_count_three {n i : ℕ} (hi0 : 0 < i) (hin : i < n) :
    (2 ^ n + 2 ^ i + 1).bits.count true = 3 := by
  have h1 : 2 ^ n + 2 ^ i + 1 = 2 * (2 ^ (i - 1) * (2 ^ (n - i) + 1)) + 1 := by
    have ha : 2 ^ n = 2 * (2 ^ (i - 1) * 2 ^ (n - i)) := by
      rw [← pow_add, ← pow_succ', show (i - 1) + (n - i) + 1 = n by omega]
    have hb : 2 ^ i = 2 * 2 ^ (i - 1) := by
      rw [← pow_succ', show (i - 1) + 1 = i by omega]
    rw [ha, hb]; ring
  have h2 : 2 ^ (n - i) + 1 = 2 * (2 ^ (n - i - 1) * 1) + 1 := by
    rw [mul_one, ← pow_succ', show (n - i - 1) + 1 = n - i by omega]
  rw [h1, bits_count_two_mul_add_one, bits_count_pow_two_mul (i - 1) _ (by positivity)]
  rw [h2, bits_count_two_mul_add_one, bits_count_pow_two_mul (n - i - 1) 1 (by decide)]
  decide

private def valOf (t : ℕ × ℕ × ℕ) : ℕ := 2 ^ t.1 + 2 ^ t.2.1 + 1

private def checkOne (t : ℕ × ℕ × ℕ) : Bool :=
  let n := t.1
  let i := t.2.1
  let a := t.2.2
  decide (0 < i ∧ i < n ∧ n ≤ 2 * i ∧ n ≤ 195) &&
    Nat.beq (powModFuel n a (2 ^ (n - 1) + 2 ^ (i - 1)) (2 ^ n + 2 ^ i + 1)) (2 ^ n + 2 ^ i)

private def isSorted : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | t₁ :: t₂ :: rest =>
    decide (t₁.1 < t₂.1 ∨ (t₁.1 = t₂.1 ∧ t₁.2.1 < t₂.2.1)) && isSorted (t₂ :: rest)

private theorem valOf_lt_of_lex {t₁ t₂ : ℕ × ℕ × ℕ}
    (h1 : t₁.2.1 < t₁.1)
    (hlex : t₁.1 < t₂.1 ∨ (t₁.1 = t₂.1 ∧ t₁.2.1 < t₂.2.1)) :
    valOf t₁ < valOf t₂ := by
  unfold valOf
  rcases hlex with hlt | ⟨heq, hilt⟩
  · have hpow1 : 2 ^ t₁.2.1 < 2 ^ t₁.1 := Nat.pow_lt_pow_right (by decide) h1
    have hpow2 : 2 ^ (t₁.1 + 1) ≤ 2 ^ t₂.1 := Nat.pow_le_pow_right (by decide) hlt
    rw [pow_succ'] at hpow2
    have hpos : 0 < 2 ^ t₂.2.1 := by positivity
    omega
  · rw [heq]
    have hpow : 2 ^ t₁.2.1 < 2 ^ t₂.2.1 := Nat.pow_lt_pow_right (by decide) hilt
    omega

private theorem map_valOf_pairwise_lt : ∀ L : List (ℕ × ℕ × ℕ),
    isSorted L = true →
    (∀ t ∈ L, t.2.1 < t.1) →
    (L.map valOf).Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | t₁ :: t₂ :: rest, hs, hall => by
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hih := map_valOf_pairwise_lt (t₂ :: rest) hs.2 (fun t ht => hall t (List.mem_cons_of_mem _ ht))
    have h12 : valOf t₁ < valOf t₂ := valOf_lt_of_lex (hall t₁ List.mem_cons_self) hs.1
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, hih⟩
    intro y hy
    rw [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact h12
    · exact lt_trans h12 ((List.pairwise_cons.mp hih).1 y hy')

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 3), (3, 2, 2), (5, 3, 3), (6, 3, 5), (6, 5, 5), (7, 6, 5),
    (9, 6, 5), (9, 7, 3), (9, 8, 7), (10, 7, 5), (11, 6, 5), (13, 12, 11),
    (14, 11, 5), (15, 13, 3), (17, 11, 3), (17, 14, 5), (17, 15, 3), (18, 9, 5),
    (18, 13, 5), (19, 10, 5), (19, 15, 3), (19, 18, 5), (20, 17, 19), (21, 12, 7),
    (23, 14, 5), (23, 17, 3), (23, 18, 5), (26, 17, 5), (26, 21, 5), (27, 15, 3),
    (27, 17, 3), (27, 21, 3), (27, 22, 5), (27, 25, 3), (28, 21, 11), (29, 15, 3),
    (29, 18, 5), (30, 17, 5), (30, 19, 5), (30, 25, 5), (31, 22, 5), (31, 27, 3),
    (31, 30, 5), (33, 19, 3), (33, 20, 7), (33, 28, 23), (34, 19, 5), (34, 27, 5),
    (35, 26, 5), (35, 29, 3), (36, 33, 7), (37, 27, 3), (37, 36, 11), (38, 23, 5),
    (39, 25, 3), (39, 30, 5), (41, 39, 3), (42, 23, 5), (42, 31, 5), (42, 33, 5),
    (42, 41, 5), (45, 27, 3), (45, 34, 5), (45, 42, 5), (46, 43, 5), (47, 30, 5),
    (47, 35, 3), (49, 30, 5), (50, 29, 5), (51, 29, 3), (51, 34, 5), (51, 41, 3),
    (53, 36, 7), (53, 38, 5), (53, 42, 5), (53, 47, 3), (54, 33, 5), (54, 45, 5),
    (55, 34, 5), (55, 51, 3), (57, 40, 29), (57, 46, 5), (57, 55, 3), (59, 47, 3),
    (60, 33, 7), (60, 41, 7), (61, 51, 3), (65, 47, 3), (66, 59, 5), (66, 63, 5),
    (67, 37, 3), (67, 54, 5), (67, 66, 5), (68, 41, 11), (68, 65, 19), (69, 36, 7),
    (69, 43, 3), (69, 44, 7), (69, 55, 3), (69, 58, 5), (70, 67, 5), (71, 66, 5),
    (73, 39, 3), (73, 52, 7), (73, 55, 3), (74, 57, 5), (75, 55, 3), (75, 61, 3),
    (75, 66, 5), (77, 51, 3), (77, 75, 3), (78, 51, 5), (79, 57, 3), (81, 44, 7),
    (81, 52, 11), (82, 75, 5), (83, 53, 3), (84, 81, 7), (85, 52, 7), (86, 71, 5),
    (87, 59, 3), (87, 67, 3), (87, 73, 3), (87, 85, 3), (90, 57, 5), (90, 65, 5),
    (90, 75, 5), (91, 57, 3), (91, 61, 3), (91, 66, 5), (91, 70, 5), (91, 85, 3),
    (92, 81, 7), (93, 55, 3), (93, 67, 3), (93, 79, 3), (94, 81, 5), (95, 63, 3),
    (97, 55, 3), (98, 65, 5), (98, 93, 5), (99, 66, 5), (99, 93, 3), (101, 62, 5),
    (103, 90, 5), (105, 54, 5), (105, 62, 5), (106, 69, 5), (106, 79, 5), (106, 91, 5),
    (107, 62, 5), (107, 74, 5), (107, 77, 3), (107, 89, 3), (107, 90, 5), (110, 83, 5),
    (110, 89, 5), (111, 90, 5), (113, 60, 7), (113, 63, 3), (113, 66, 5), (113, 80, 11),
    (113, 84, 7), (113, 90, 5), (114, 69, 5), (114, 77, 5), (114, 79, 5), (114, 95, 5),
    (115, 79, 3), (118, 91, 5), (118, 111, 5), (119, 66, 5), (119, 107, 3), (119, 110, 5),
    (121, 79, 3), (121, 100, 7), (123, 89, 3), (123, 118, 5), (125, 66, 5), (125, 102, 5),
    (125, 116, 29), (126, 67, 5), (126, 85, 5), (126, 109, 5), (127, 93, 3), (127, 102, 5),
    (127, 105, 3), (127, 106, 5), (129, 86, 5), (129, 127, 3), (130, 99, 5), (131, 87, 3),
    (131, 89, 3), (132, 81, 7), (135, 75, 3), (135, 102, 5), (135, 126, 5), (135, 129, 3),
    (136, 121, 7), (137, 92, 43), (137, 114, 5), (137, 134, 5), (138, 85, 5), (138, 109, 5),
    (143, 87, 3), (143, 95, 3), (143, 114, 5), (143, 126, 5), (146, 129, 5), (147, 77, 3),
    (147, 90, 5), (147, 93, 3), (147, 95, 3), (147, 101, 3), (147, 129, 3), (149, 78, 5),
    (149, 119, 3), (149, 138, 5), (150, 79, 5), (150, 99, 5), (150, 135, 5), (151, 81, 3),
    (151, 90, 5), (151, 109, 3), (151, 127, 3), (151, 147, 3), (153, 82, 5), (153, 139, 3),
    (154, 87, 5), (154, 99, 5), (154, 117, 5), (155, 89, 3), (155, 122, 5), (156, 133, 11),
    (157, 79, 3), (157, 151, 3), (158, 143, 5), (159, 107, 3), (159, 135, 3), (161, 92, 11),
    (161, 99, 3), (161, 122, 5), (162, 93, 5), (162, 145, 5), (162, 147, 5), (162, 153, 5),
    (163, 82, 5), (163, 106, 5), (163, 150, 5), (165, 111, 3), (165, 151, 3), (165, 162, 5),
    (166, 117, 5), (166, 141, 5), (167, 86, 5), (167, 90, 5), (167, 111, 3), (168, 105, 7),
    (169, 90, 5), (170, 89, 5), (171, 141, 3), (171, 154, 5), (172, 117, 59), (173, 102, 5),
    (173, 155, 3), (174, 115, 5), (174, 151, 5), (174, 165, 5), (175, 114, 5), (175, 121, 3),
    (175, 133, 3), (175, 142, 5), (175, 147, 3), (177, 130, 5), (180, 113, 7), (180, 133, 11),
    (181, 138, 5), (183, 130, 5), (183, 138, 5), (183, 155, 3), (183, 166, 5), (183, 174, 5),
    (184, 129, 23), (186, 137, 5), (186, 145, 5), (186, 153, 5), (186, 155, 5), (187, 175, 3),
    (188, 101, 11), (188, 173, 29), (189, 108, 7), (189, 170, 5), (190, 189, 5), (191, 111, 3),
    (191, 150, 5), (191, 158, 5), (193, 115, 3), (193, 132, 11), (194, 167, 5), (195, 135, 3)
  ]

set_option maxRecDepth 8000 in
private theorem witnesses_len : witnesses.length = 300 := by decide +kernel

set_option maxRecDepth 8000 in
private theorem witnesses_sorted : isSorted witnesses = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem witnesses_valid : witnesses.all checkOne = true := by decide +kernel

private theorem exists_bound : ∃ N : ℕ, 300 ≤ (({p : ℕ | A p}) ∩ Set.Iio N).ncard := by
  refine ⟨2 ^ 197, ?_⟩
  set P : List ℕ := witnesses.map valOf
  have hall : ∀ t ∈ witnesses, checkOne t = true := List.all_eq_true.mp witnesses_valid
  have hlt_all : ∀ t ∈ witnesses, t.2.1 < t.1 := by
    intro t ht
    have h := hall t ht
    simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2.1
  have hpw : P.Pairwise (· < ·) := map_valOf_pairwise_lt witnesses witnesses_sorted hlt_all
  have hnodup : P.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hcard : P.toFinset.card = 300 := by
    rw [List.toFinset_card_of_nodup hnodup]
    simp [P, witnesses_len]
  have hsub : (P.toFinset : Set ℕ) ⊆ {p : ℕ | A p} ∩ Set.Iio (2 ^ 197) := by
    intro p hp
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    have hc := hall t ht
    simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hc
    obtain ⟨⟨hi0, hin, h2i, hnmax⟩, hpm⟩ := hc
    refine ⟨⟨proth_prime hi0 hin h2i hpm, bits_count_three hi0 hin⟩, ?_⟩
    show valOf t < 2 ^ 197
    unfold valOf
    have h1 : 2 ^ t.2.1 < 2 ^ t.1 := Nat.pow_lt_pow_right (by decide) hin
    have h2 : 2 ^ t.1 ≤ 2 ^ 195 := Nat.pow_le_pow_right (by decide) hnmax
    have h3 : 1 ≤ 2 ^ 195 := Nat.one_le_pow 195 2 (by decide)
    have h4 : 2 ^ 197 = 4 * 2 ^ 195 := by
      rw [show 197 = 195 + 2 by decide, pow_add]; ring
    omega
  have hfin : ({p : ℕ | A p} ∩ Set.Iio (2 ^ 197)).Finite :=
    (Set.finite_Iio (2 ^ 197)).subset Set.inter_subset_right
  calc 300 = P.toFinset.card := hcard.symm
    _ = (P.toFinset : Set ℕ).ncard := (Set.ncard_coe_finset P.toFinset).symm
    _ ≤ ({p : ℕ | A p} ∩ Set.Iio (2 ^ 197)).ncard := Set.ncard_le_ncard hsub hfin

end Proth81091_300

open Proth81091_300 in
theorem OMA.solution : OMA.R_OeisA81091_conjectureA81091_R2_H2_R1_H1_R1.H2 := by
  intro m _ hm
  obtain ⟨N, hN⟩ := exists_bound
  exact ⟨N, le_trans hm hN⟩
