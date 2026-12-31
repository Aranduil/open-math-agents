import OMAStatements.S_mo_348370

/-!
# Disproof of MO 348370

We show that the number of elements of reduced norm `n` in a maximal order `O` of the definite
quaternion algebra `B_{p,∞}` does not depend only on `p`, `n`, and `|Oˣ|`, even for prime `n`.

Specifically, for `p = 37`, the quaternion algebra `D37 = QuaternionAlgebra ℚ (-2) 0 (-37)` is
ramified precisely at `37` and `∞`, and contains two maximal orders `O0` and `O1` of reduced
discriminant `37` (Gram determinant `37^2 = 1369`) both having unit group `{±1}` (`unitCount = 2`),
yet `normRepCount O0 2 = 2` (from `±i`) while `normRepCount O1 2 = 0`.
-/

namespace Disproof348370

open OMA.S_mo_348370

abbrev D37 := QuaternionAlgebra ℚ (-2) 0 (-37)

/-! ### Basic quaternion identities -/

lemma normSq_D37 (x : D37) :
    normSq x = x.re ^ 2 + 2 * x.imI ^ 2 + 37 * x.imJ ^ 2 + 74 * x.imK ^ 2 := by
  unfold normSq; ring

lemma normSq_mul {R : Type*} [CommRing R] {a b : R} (x y : QuaternionAlgebra R a 0 b) :
    normSq (x * y) = normSq x * normSq y := by
  unfold normSq
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

lemma normSq_one {R : Type*} [CommRing R] {a b : R} :
    normSq (1 : QuaternionAlgebra R a 0 b) = 1 := by
  unfold normSq
  simp

lemma char_quad_D37 (x : D37) :
    x * x - (2 * x.re) • x + (normSq x) • (1 : D37) = 0 := by
  apply QuaternionAlgebra.ext <;>
    simp only [normSq, QuaternionAlgebra.re_add, QuaternionAlgebra.re_sub,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.re_one, QuaternionAlgebra.re_zero,
      QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_sub,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.imI_one, QuaternionAlgebra.imI_zero,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_sub,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imJ_zero,
      QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_sub,
      QuaternionAlgebra.imK_smul, QuaternionAlgebra.imK_one, QuaternionAlgebra.imK_zero,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, smul_eq_mul] <;>
    ring

lemma mul_star_eq_normSq (x : D37) :
    x * star x = (normSq x) • (1 : D37) := by
  apply QuaternionAlgebra.ext <;>
    simp only [normSq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul] <;>
    ring

lemma star_mul_eq_normSq (x : D37) :
    star x * x = (normSq x) • (1 : D37) := by
  apply QuaternionAlgebra.ext <;>
    simp only [normSq, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul] <;>
    ring

lemma star_eq_trace_sub (x : D37) :
    star x = (2 * x.re) • (1 : D37) - x := by
  apply QuaternionAlgebra.ext <;>
    simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
      QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul] <;>
    ring

/-! ### Part 1: `D37` is ramified precisely at `p = 37` and `∞` -/

lemma toZMod_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    PadicInt.toZMod z = 0 ↔ (p : ℤ_[p]) ∣ z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, PadicInt.isUnit_iff, ← PadicInt.norm_lt_one_iff_dvd]
  exact ⟨fun h => lt_of_le_of_ne (PadicInt.norm_le_one z) h, ne_of_lt⟩

lemma ramified_infty :
    ∀ x : QuaternionAlgebra ℝ ((-2 : ℚ) : ℝ) 0 ((-37 : ℚ) : ℝ),
      normSq x = 0 → x = 0 := by
  intro x hx
  have h : x.re ^ 2 + 2 * x.imI ^ 2 + 37 * x.imJ ^ 2 + 74 * x.imK ^ 2 = 0 := by
    unfold normSq at hx; push_cast at hx; linarith
  have h0 : x.re = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h1 : x.imI = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h2 : x.imJ = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h3 : x.imK = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  exact QuaternionAlgebra.ext h0 h1 h2 h3

lemma neg_two_not_sq_mod37 :
    ∀ u v : ZMod 37, u ^ 2 + 2 * v ^ 2 = 0 → u = 0 ∧ v = 0 := by
  decide

lemma ramified_at_37 [Fact (Nat.Prime 37)] :
    ¬ ∃ x : QuaternionAlgebra ℚ_[37] ((-2 : ℚ) : ℚ_[37]) 0 ((-37 : ℚ) : ℚ_[37]),
      x ≠ 0 ∧ normSq x = 0 := by
  rintro ⟨x, hx0, hnorm⟩
  have hne : x.re ≠ 0 ∨ x.imI ≠ 0 ∨ x.imJ ≠ 0 ∨ x.imK ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (QuaternionAlgebra.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  let m : ℝ := max (max ‖x.re‖ ‖x.imI‖) (max ‖x.imJ‖ ‖x.imK‖)
  have hm_pos : 0 < m := by
    rcases hne with h | h | h | h
    · exact lt_of_lt_of_le (norm_pos_iff.mpr h) (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact lt_of_lt_of_le (norm_pos_iff.mpr h) (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact lt_of_lt_of_le (norm_pos_iff.mpr h) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact lt_of_lt_of_le (norm_pos_iff.mpr h) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hex_max : ∃ c : ℚ_[37], c ≠ 0 ∧ ‖c‖ = m ∧
      (c = x.re ∨ c = x.imI ∨ c = x.imJ ∨ c = x.imK) := by
    by_cases h1 : max ‖x.re‖ ‖x.imI‖ ≥ max ‖x.imJ‖ ‖x.imK‖
    · by_cases h2 : ‖x.re‖ ≥ ‖x.imI‖
      · have hEq : ‖x.re‖ = m := by simp [m, max_eq_left h1, max_eq_left h2]
        exact ⟨x.re, norm_pos_iff.mp (hEq ▸ hm_pos), hEq, Or.inl rfl⟩
      · have hEq : ‖x.imI‖ = m := by
          simp [m, max_eq_left h1, max_eq_right (le_of_not_ge h2)]
        exact ⟨x.imI, norm_pos_iff.mp (hEq ▸ hm_pos), hEq, Or.inr (Or.inl rfl)⟩
    · by_cases h2 : ‖x.imJ‖ ≥ ‖x.imK‖
      · have hEq : ‖x.imJ‖ = m := by
          simp [m, max_eq_right (le_of_not_ge h1), max_eq_left h2]
        exact ⟨x.imJ, norm_pos_iff.mp (hEq ▸ hm_pos), hEq, Or.inr (Or.inr (Or.inl rfl))⟩
      · have hEq : ‖x.imK‖ = m := by
          simp [m, max_eq_right (le_of_not_ge h1), max_eq_right (le_of_not_ge h2)]
        exact ⟨x.imK, norm_pos_iff.mp (hEq ▸ hm_pos), hEq, Or.inr (Or.inr (Or.inr rfl))⟩
  rcases hex_max with ⟨c, hc0, hcm, hcmem⟩
  let y0 : ℤ_[37] := ⟨x.re / c, by
    rw [norm_div, hcm]
    exact div_le_one_of_le₀ (le_trans (le_max_left _ _) (le_max_left _ _)) hm_pos.le⟩
  let y1 : ℤ_[37] := ⟨x.imI / c, by
    rw [norm_div, hcm]
    exact div_le_one_of_le₀ (le_trans (le_max_right _ _) (le_max_left _ _)) hm_pos.le⟩
  let y2 : ℤ_[37] := ⟨x.imJ / c, by
    rw [norm_div, hcm]
    exact div_le_one_of_le₀ (le_trans (le_max_left _ _) (le_max_right _ _)) hm_pos.le⟩
  let y3 : ℤ_[37] := ⟨x.imK / c, by
    rw [norm_div, hcm]
    exact div_le_one_of_le₀ (le_trans (le_max_right _ _) (le_max_right _ _)) hm_pos.le⟩
  have hy_eq : y0 ^ 2 + 2 * y1 ^ 2 + 37 * y2 ^ 2 + 74 * y3 ^ 2 = 0 := by
    apply Subtype.ext
    change (x.re / c) ^ 2 + 2 * (x.imI / c) ^ 2 + 37 * (x.imJ / c) ^ 2 + 74 * (x.imK / c) ^ 2 = 0
    unfold normSq at hnorm; push_cast at hnorm
    have hcalc : (x.re / c) ^ 2 + 2 * (x.imI / c) ^ 2 + 37 * (x.imJ / c) ^ 2 +
        74 * (x.imK / c) ^ 2 =
        (x.re ^ 2 - -2 * x.imI ^ 2 - -37 * x.imJ ^ 2 + -2 * -37 * x.imK ^ 2) / c ^ 2 := by
      field_simp [hc0]; ring
    rw [hcalc, hnorm, zero_div]
  have hy_unit : ‖y0‖ = 1 ∨ ‖y1‖ = 1 ∨ ‖y2‖ = 1 ∨ ‖y3‖ = 1 := by
    rcases hcmem with rfl | rfl | rfl | rfl
    · left; change ‖x.re / x.re‖ = 1; rw [div_self hc0, norm_one]
    · right; left; change ‖x.imI / x.imI‖ = 1; rw [div_self hc0, norm_one]
    · right; right; left; change ‖x.imJ / x.imJ‖ = 1; rw [div_self hc0, norm_one]
    · right; right; right; change ‖x.imK / x.imK‖ = 1; rw [div_self hc0, norm_one]
  have hmod1 : (PadicInt.toZMod y0) ^ 2 + 2 * (PadicInt.toZMod y1) ^ 2 = 0 := by
    have h := congr_arg PadicInt.toZMod hy_eq
    simp only [map_add, map_mul, map_pow, map_zero, map_ofNat] at h
    have h37 : (37 : ZMod 37) = 0 := rfl
    have h74 : (74 : ZMod 37) = 0 := rfl
    rw [h37, h74] at h; simpa using h
  have ⟨hz0, hz1⟩ := neg_two_not_sq_mod37 _ _ hmod1
  have ⟨z0, hz0'⟩ : (37 : ℤ_[37]) ∣ y0 := (toZMod_eq_zero_iff_dvd y0).mp hz0
  have ⟨z1, hz1'⟩ : (37 : ℤ_[37]) ∣ y1 := (toZMod_eq_zero_iff_dvd y1).mp hz1
  have hz0'' : y0 = 37 * z0 := by simpa only [Nat.cast_ofNat] using hz0'
  have hz1'' : y1 = 37 * z1 := by simpa only [Nat.cast_ofNat] using hz1'
  have hy_eq2 : 37 * z0 ^ 2 + 74 * z1 ^ 2 + y2 ^ 2 + 2 * y3 ^ 2 = 0 := by
    have hmul : (37 : ℤ_[37]) * (37 * z0 ^ 2 + 74 * z1 ^ 2 + y2 ^ 2 + 2 * y3 ^ 2) = 0 := by
      calc (37 : ℤ_[37]) * (37 * z0 ^ 2 + 74 * z1 ^ 2 + y2 ^ 2 + 2 * y3 ^ 2)
          = (37 * z0) ^ 2 + 2 * (37 * z1) ^ 2 + 37 * y2 ^ 2 + 74 * y3 ^ 2 := by ring
        _ = y0 ^ 2 + 2 * y1 ^ 2 + 37 * y2 ^ 2 + 74 * y3 ^ 2 := by rw [← hz0'', ← hz1'']
        _ = 0 := hy_eq
    have h37ne : (37 : ℤ_[37]) ≠ 0 := by
      intro h
      have h' : ((37 : ℕ) : ℤ_[37]) = 0 := by exact_mod_cast h
      have hn := congr_arg norm h'
      rw [PadicInt.norm_p, norm_zero] at hn
      norm_num at hn
    exact (mul_eq_zero.mp hmul).resolve_left h37ne
  have hmod2 : (PadicInt.toZMod y2) ^ 2 + 2 * (PadicInt.toZMod y3) ^ 2 = 0 := by
    have h := congr_arg PadicInt.toZMod hy_eq2
    simp only [map_add, map_mul, map_pow, map_zero, map_ofNat] at h
    have h37 : (37 : ZMod 37) = 0 := rfl
    have h74 : (74 : ZMod 37) = 0 := rfl
    rw [h37, h74] at h; simpa using h
  have ⟨hz2, hz3⟩ := neg_two_not_sq_mod37 _ _ hmod2
  have hdvd0 : ‖y0‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd y0).mpr ((toZMod_eq_zero_iff_dvd y0).mp hz0)
  have hdvd1 : ‖y1‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd y1).mpr ((toZMod_eq_zero_iff_dvd y1).mp hz1)
  have hdvd2 : ‖y2‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd y2).mpr ((toZMod_eq_zero_iff_dvd y2).mp hz2)
  have hdvd3 : ‖y3‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd y3).mpr ((toZMod_eq_zero_iff_dvd y3).mp hz3)
  rcases hy_unit with h | h | h | h <;> linarith

lemma split_at_2 [Fact (Nat.Prime 2)] :
    ∃ x : QuaternionAlgebra ℚ_[2] ((-2 : ℚ) : ℚ_[2]) 0 ((-37 : ℚ) : ℚ_[2]),
      x ≠ 0 ∧ normSq x = 0 := by
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 + Polynomial.C 39
  have hF1 : Polynomial.aeval (1 : ℤ_[2]) F = 40 := by
    simp [F]; norm_num
  have hF'1 : Polynomial.aeval (1 : ℤ_[2]) F.derivative = 2 := by
    simp only [F, Polynomial.derivative_X_pow, Polynomial.derivative_C, map_add,
      map_mul, map_pow, Polynomial.aeval_X, add_zero]
    norm_num
  have hnorm40 : ‖(40 : ℤ_[2])‖ = 1 / 8 := by
    rw [PadicInt.norm_def]
    have h40 : ((40 : ℤ_[2]) : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 3 * ((5 : ℤ) : ℚ_[2]) := by
      change ((40 : ℕ) : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 3 * ((5 : ℤ) : ℚ_[2])
      norm_num
    rw [h40, norm_mul, norm_pow, Padic.norm_p]
    have h5 : ‖((5 : ℤ) : ℚ_[2])‖ = 1 :=
      (Padic.norm_intCast_eq_one_iff (p := 2) (z := 5)).mpr (by decide)
    rw [h5]; norm_num
  have hnorm2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
    have h2 : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := rfl
    rw [h2, PadicInt.norm_p]; norm_num
  have hlt : ‖Polynomial.aeval (1 : ℤ_[2]) F‖ <
      ‖Polynomial.aeval (1 : ℤ_[2]) F.derivative‖ ^ 2 := by
    rw [hF1, hF'1, hnorm40, hnorm2]; norm_num
  obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hlt
  have hz' : (algebraMap ℤ_[2] ℚ_[2] z) ^ 2 + 39 = 0 := by
    have h1 : z ^ 2 + 39 = 0 := by simpa [F] using hz
    have h2 := congr_arg (algebraMap ℤ_[2] ℚ_[2]) h1
    simpa only [map_add, map_pow, map_ofNat, map_zero] using h2
  refine ⟨⟨algebraMap ℤ_[2] ℚ_[2] z, 1, 1, 0⟩, ?_, ?_⟩
  · intro h
    have := congr_arg QuaternionAlgebra.imI h
    simp at this
  · dsimp only [normSq]; push_cast; linear_combination hz'

lemma exists_sol_zmod_quad {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq37 : q ≠ 37) :
    ∃ u v : ZMod q, (u ≠ 0 ∨ v ≠ 0) ∧ u ^ 2 + 2 * v ^ 2 + 37 = 0 := by
  have hqp : q.Prime := Fact.out
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ q := hqp.two_le
    omega
  have h37ne : (37 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 37 := (ZMod.natCast_eq_zero_iff 37 q).mp h
    have h37p : Nat.Prime 37 := by decide
    rcases h37p.eq_one_or_self_of_dvd q hd with h1 | h1
    · exact hqp.ne_one h1
    · exact hq37 h1
  let S : Finset (ZMod q) := Finset.univ.image (fun u : ZMod q => u ^ 2)
  let T : Finset (ZMod q) := Finset.univ.image (fun v : ZMod q => -37 - 2 * v ^ 2)
  have hS_bound : q + 1 ≤ 2 * S.card := by
    have hfib : ∀ y ∈ S, (Finset.univ.filter (fun u : ZMod q => u ^ 2 = y)).card ≤
        if y = 0 then 1 else 2 := by
      intro y hy
      split_ifs with hy0
      · subst hy0
        have hsub : Finset.univ.filter (fun u : ZMod q => u ^ 2 = 0) ⊆ {0} := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hu ⊢
          exact sq_eq_zero_iff.mp hu
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · obtain ⟨u0, hu0⟩ := Finset.mem_image.mp hy
        have hsub : Finset.univ.filter (fun u : ZMod q => u ^ 2 = y) ⊆ {u0, -u0} := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hu ⊢
          have hsq : (u - u0) * (u + u0) = 0 := by linear_combination hu - hu0.2
          rcases mul_eq_zero.mp hsq with h | h
          · left; exact sub_eq_zero.mp h
          · right; exact eq_neg_of_add_eq_zero_left h
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have h0S : (0 : ZMod q) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
    have hsum : ∑ y ∈ S, (Finset.univ.filter (fun u : ZMod q => u ^ 2 = y)).card =
        Fintype.card (ZMod q) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u; simp [S]
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hua hub
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hua hub
        exact hab (hua.symm.trans hub)
    have hsum_le : ∑ y ∈ S, (Finset.univ.filter (fun u : ZMod q => u ^ 2 = y)).card ≤
        ∑ y ∈ S, (if y = 0 then 1 else 2) := Finset.sum_le_sum hfib
    have hsum_if : ∑ y ∈ S, (if y = 0 then 1 else 2) = 2 * S.card - 1 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have h1 : (S.filter (· = 0)).card = 1 := by
        have : S.filter (· = 0) = {0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ h0S, h⟩⟩
        rw [this]; simp
      have h2 : (S.filter (· ≠ 0)).card = S.card - 1 := by
        have htot := Finset.card_filter_add_card_filter_not (s := S) (p := (· = 0))
        have hfilt : S.filter (fun x => ¬ x = 0) = S.filter (· ≠ 0) := rfl
        rw [h1, hfilt] at htot
        omega
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
      rw [h1, h2, smul_eq_mul, smul_eq_mul]
      omega
    have hcard : Fintype.card (ZMod q) = q := ZMod.card q
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    omega
  have hT_eq : T.card = S.card := by
    have hT_img : T = S.image (fun s => -37 - 2 * s) := by
      ext y; simp [S, T]
    rw [hT_img, Finset.card_image_of_injective]
    intro a b hab
    have h2 : 2 * a = 2 * b := by linear_combination -hab
    exact mul_left_cancel₀ h2ne h2
  have hnot_disj : ¬ Disjoint S T := by
    intro hd
    have hle : (S ∪ T).card ≤ Fintype.card (ZMod q) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hd, hT_eq, ZMod.card q] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨y, hyS, hyT⟩ := hnot_disj
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hyS
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hyT
  have heq : u ^ 2 + 2 * v ^ 2 + 37 = 0 := by linear_combination -hv
  refine ⟨u, v, ?_, heq⟩
  by_contra h
  push Not at h
  rw [h.1, h.2] at heq
  simp at heq
  exact h37ne heq

lemma split_at_odd_ne_37 (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq37 : q ≠ 37) :
    ∃ x : QuaternionAlgebra ℚ_[q] ((-2 : ℚ) : ℚ_[q]) 0 ((-37 : ℚ) : ℚ_[q]),
      x ≠ 0 ∧ normSq x = 0 := by
  have hqp : q.Prime := Fact.out
  obtain ⟨u0, v0, hne, heq⟩ := exists_sol_zmod_quad (q := q) hq2 hq37
  let a : ℤ_[q] := (u0.val : ℤ_[q])
  let b : ℤ_[q] := (v0.val : ℤ_[q])
  have ha_mod : PadicInt.toZMod a = u0 := by simp [a]
  have hb_mod : PadicInt.toZMod b = v0 := by simp [b]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ q := hqp.two_le
    omega
  rcases hne with hu | hv
  · let c : ℤ_[q] := 2 * b ^ 2 + 37
    let F : Polynomial ℤ_[q] := Polynomial.X ^ 2 + Polynomial.C c
    have hFa : Polynomial.aeval a F = a ^ 2 + c := by
      simp only [F, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    have hFa_mod : PadicInt.toZMod (Polynomial.aeval a F) = 0 := by
      rw [hFa]
      simp only [c, map_add, map_mul, map_pow, map_ofNat, ha_mod, hb_mod]
      linear_combination heq
    have hFa_lt : ‖Polynomial.aeval a F‖ < 1 :=
      (PadicInt.norm_lt_one_iff_dvd _).mpr ((toZMod_eq_zero_iff_dvd _).mp hFa_mod)
    have hF'a : Polynomial.aeval a F.derivative = 2 * a := by
      simp only [F, Polynomial.derivative_X_pow, Polynomial.derivative_C, map_add,
        map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, add_zero]
      change (2 : ℤ_[q]) * a ^ (2 - 1) = 2 * a
      ring
    have hF'a_mod : PadicInt.toZMod (Polynomial.aeval a F.derivative) ≠ 0 := by
      rw [hF'a, map_mul, map_ofNat, ha_mod]
      exact mul_ne_zero h2ne hu
    have hF'a_eq : ‖Polynomial.aeval a F.derivative‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => hF'a_mod ?_)
      exact (toZMod_eq_zero_iff_dvd _).mpr ((PadicInt.norm_lt_one_iff_dvd _).mp hlt)
    have hlt : ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a F.derivative‖ ^ 2 := by
      rw [hF'a_eq]; norm_num; exact hFa_lt
    obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hlt
    have hz' : (algebraMap ℤ_[q] ℚ_[q] z) ^ 2 + 2 * (algebraMap ℤ_[q] ℚ_[q] b) ^ 2 + 37 = 0 := by
      have h1 : z ^ 2 + (2 * b ^ 2 + 37) = 0 := by
        have h0 : Polynomial.aeval z F = z ^ 2 + c := by
          simp only [F, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
        rw [h0] at hz; exact hz
      have h2 := congr_arg (algebraMap ℤ_[q] ℚ_[q]) h1
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at h2
      linear_combination h2
    refine ⟨⟨algebraMap ℤ_[q] ℚ_[q] z, algebraMap ℤ_[q] ℚ_[q] b, 1, 0⟩, ?_, ?_⟩
    · intro h; have := congr_arg QuaternionAlgebra.imJ h; simp at this
    · dsimp only [normSq]; push_cast; linear_combination hz'
  · let c : ℤ_[q] := a ^ 2 + 37
    let F : Polynomial ℤ_[q] := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C c
    have hFb : Polynomial.aeval b F = 2 * b ^ 2 + c := by
      simp only [F, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    have hFb_mod : PadicInt.toZMod (Polynomial.aeval b F) = 0 := by
      rw [hFb]
      simp only [c, map_add, map_mul, map_pow, map_ofNat, ha_mod, hb_mod]
      linear_combination heq
    have hFb_lt : ‖Polynomial.aeval b F‖ < 1 :=
      (PadicInt.norm_lt_one_iff_dvd _).mpr ((toZMod_eq_zero_iff_dvd _).mp hFb_mod)
    have hF'b : Polynomial.aeval b F.derivative = 4 * b := by
      simp only [F, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, zero_mul, zero_add, map_add, map_mul, map_pow,
        Polynomial.aeval_X, Polynomial.aeval_C, add_zero]
      change (2 : ℤ_[q]) * ((2 : ℤ_[q]) * b ^ (2 - 1)) = 4 * b
      ring
    have hF'b_mod : PadicInt.toZMod (Polynomial.aeval b F.derivative) ≠ 0 := by
      have h4ne : (4 : ZMod q) ≠ 0 := by
        have : (4 : ZMod q) = 2 * 2 := by ring
        rw [this]; exact mul_ne_zero h2ne h2ne
      rw [hF'b, map_mul, map_ofNat, hb_mod]
      exact mul_ne_zero h4ne hv
    have hF'b_eq : ‖Polynomial.aeval b F.derivative‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => hF'b_mod ?_)
      exact (toZMod_eq_zero_iff_dvd _).mpr ((PadicInt.norm_lt_one_iff_dvd _).mp hlt)
    have hlt : ‖Polynomial.aeval b F‖ < ‖Polynomial.aeval b F.derivative‖ ^ 2 := by
      rw [hF'b_eq]; norm_num; exact hFb_lt
    obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hlt
    have hz' : (algebraMap ℤ_[q] ℚ_[q] a) ^ 2 + 2 * (algebraMap ℤ_[q] ℚ_[q] z) ^ 2 + 37 = 0 := by
      have h1 : 2 * z ^ 2 + (a ^ 2 + 37) = 0 := by
        have h0 : Polynomial.aeval z F = 2 * z ^ 2 + c := by
          simp only [F, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
        rw [h0] at hz; exact hz
      have h2 := congr_arg (algebraMap ℤ_[q] ℚ_[q]) h1
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at h2
      linear_combination h2
    refine ⟨⟨algebraMap ℤ_[q] ℚ_[q] a, algebraMap ℤ_[q] ℚ_[q] z, 1, 0⟩, ?_, ?_⟩
    · intro h; have := congr_arg QuaternionAlgebra.imJ h; simp at this
    · dsimp only [normSq]; push_cast; linear_combination hz'

lemma isRamified_D37 : IsRamifiedAtPAndInfty 37 (-2) (-37) := by
  refine ⟨by norm_num, by norm_num, ramified_infty, ?_⟩
  intro q _
  constructor
  · intro h hq
    subst hq
    exact ramified_at_37 h
  · intro hne
    by_cases h2 : q = 2
    · subst h2; exact split_at_2
    · exact split_at_odd_ne_37 q h2 hne

/-! ### Part 2: Integrality and maximality criterion for orders in `D37` -/

lemma rat_mul_den_eq_num (r : ℚ) : (r.den : ℚ) * r = (r.num : ℚ) := by
  have hne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  calc (r.den : ℚ) * r = (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by
        rw [Rat.num_div_den]
    _ = (r.num : ℚ) := mul_div_cancel₀ _ hne

lemma rat_isIntegral_imp_int (r : ℚ) (hr : IsIntegral ℤ r) : ∃ k : ℤ, r = (k : ℚ) := by
  obtain ⟨p, hp, hpeval⟩ := hr
  have h1 : (r.den : ℤ) ∣ r.num ^ p.natDegree := by
    have hev : ∑ i ∈ Finset.range p.natDegree, (p.coeff i : ℚ) * r ^ i + r ^ p.natDegree = 0 := by
      have h : Polynomial.eval₂ (algebraMap ℤ ℚ) r p = 0 := hpeval
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree,
        map_one, one_mul] at h
      simpa only [eq_intCast] using h
    have hmul : (r.den : ℚ) ^ p.natDegree *
        (∑ i ∈ Finset.range p.natDegree, (p.coeff i : ℚ) * r ^ i + r ^ p.natDegree) = 0 := by
      rw [hev, mul_zero]
    have hpow : (r.den : ℚ) ^ p.natDegree * r ^ p.natDegree = (r.num : ℚ) ^ p.natDegree := by
      rw [← mul_pow, rat_mul_den_eq_num]
    have hsum : (r.den : ℚ) ^ p.natDegree *
        ∑ i ∈ Finset.range p.natDegree, (p.coeff i : ℚ) * r ^ i =
        (((r.den : ℤ) * ∑ i ∈ Finset.range p.natDegree,
          p.coeff i * r.num ^ i * (r.den : ℤ) ^ (p.natDegree - 1 - i) : ℤ) : ℚ) := by
      rw [Finset.mul_sum]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hlt : i < p.natDegree := Finset.mem_range.mp hi
      have hexp : (r.den : ℚ) ^ p.natDegree =
          (r.den : ℚ) * (r.den : ℚ) ^ (p.natDegree - 1 - i) * (r.den : ℚ) ^ i := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      calc (r.den : ℚ) ^ p.natDegree * ((p.coeff i : ℚ) * r ^ i)
          = (r.den : ℚ) * (r.den : ℚ) ^ (p.natDegree - 1 - i) * (p.coeff i : ℚ) *
              ((r.den : ℚ) ^ i * r ^ i) := by rw [hexp]; ring
        _ = (r.den : ℚ) * ((p.coeff i : ℚ) * (r.num : ℚ) ^ i *
              (r.den : ℚ) ^ (p.natDegree - 1 - i)) := by
            rw [← mul_pow, rat_mul_den_eq_num]; ring
    rw [mul_add, hpow, hsum] at hmul
    have hint : ((r.den : ℤ) * ∑ i ∈ Finset.range p.natDegree,
        p.coeff i * r.num ^ i * (r.den : ℤ) ^ (p.natDegree - 1 - i) +
        r.num ^ p.natDegree : ℤ) = 0 := by exact_mod_cast hmul
    refine ⟨-(∑ i ∈ Finset.range p.natDegree,
      p.coeff i * r.num ^ i * (r.den : ℤ) ^ (p.natDegree - 1 - i)), ?_⟩
    linarith
  have hcop : IsCoprime (r.den : ℤ) r.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact r.reduced
  have hcop_pow : IsCoprime (r.den : ℤ) (r.num ^ p.natDegree) := hcop.pow_right
  have hu : IsUnit (r.den : ℤ) := hcop_pow.isUnit_of_dvd' (dvd_refl _) h1
  have hden1 : r.den = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  refine ⟨r.num, ?_⟩
  rw [← Rat.num_div_den r, hden1]; simp

lemma order_int_trd_nrd {O : Subring D37} (hO : IsOrder O) {x : D37} (hx : x ∈ O) :
    (∃ t : ℤ, 2 * x.re = t) ∧ (∃ n : ℤ, normSq x = n) := by
  classical
  obtain ⟨B, hB⟩ := hO
  have hfg : (Submodule.span ℤ (Set.range B)).FG :=
    ⟨Finset.univ.image B, by simp⟩
  let S : Subalgebra ℤ D37 :=
    { O with algebraMap_mem' := fun z => intCast_mem O z }
  have hS_sub : S.toSubmodule = Submodule.span ℤ (Set.range B) := by
    ext y
    change y ∈ (O : Set D37) ↔ y ∈ Submodule.span ℤ (Set.range B)
    rw [hB]; rfl
  have hnoeth : IsNoetherian ℤ S.toSubmodule := by
    rw [hS_sub]
    exact isNoetherian_of_fg_of_noetherian _ hfg
  have hint : IsIntegral ℤ x := isIntegral_of_submodule_noetherian S hnoeth x hx
  obtain ⟨p, hp, hpeval⟩ := hint
  by_cases hsc : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0
  · have hx_eq : x = algebraMap ℚ D37 x.re := by
      apply QuaternionAlgebra.ext <;> simp [hsc.1, hsc.2.1, hsc.2.2]
    have hr_int : IsIntegral ℤ x.re := by
      refine ⟨p, hp, ?_⟩
      have h0 : Polynomial.aeval (algebraMap ℚ D37 x.re) p = 0 := hx_eq ▸ hpeval
      have hre := congr_arg QuaternionAlgebra.re h0
      have hmap : ∀ f : Polynomial ℤ,
          (Polynomial.aeval (algebraMap ℚ D37 x.re) f).re =
            Polynomial.eval₂ (algebraMap ℤ ℚ) x.re f := by
        intro f
        induction f using Polynomial.induction_on' with
        | add f g hf hg =>
          rw [map_add, QuaternionAlgebra.re_add, Polynomial.eval₂_add, hf, hg]
        | monomial n a =>
          rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial]
          have h1 : (algebraMap ℤ D37 a) * (algebraMap ℚ D37 x.re) ^ n =
              algebraMap ℚ D37 ((algebraMap ℤ ℚ a) * x.re ^ n) := by
            rw [map_mul, map_pow]; rfl
          rw [h1]; rfl
      rw [hmap] at hre
      exact hre
    obtain ⟨k, hk⟩ := rat_isIntegral_imp_int x.re hr_int
    refine ⟨⟨2 * k, by rw [hk]; push_cast; ring⟩, ⟨k ^ 2, ?_⟩⟩
    rw [normSq_D37, hsc.1, hsc.2.1, hsc.2.2, hk]; push_cast; ring
  · let q : Polynomial ℚ :=
      Polynomial.X ^ 2 - Polynomial.C (2 * x.re) * Polynomial.X + Polynomial.C (normSq x)
    have hq_deg : q.natDegree = 2 := by
      unfold q; compute_degree!
    have hq_monic : q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hq_deg]
      simp [q]
    have hq_eval : Polynomial.aeval x q = 0 := by
      simp only [q, map_add, map_sub, map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, sq]
      have hterm : (2 : ℚ) • (1 : D37) * x.re • (1 : D37) * x = (2 * x.re) • x := by
        rw [Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc,
          Algebra.smul_mul_assoc, one_mul, smul_smul]
      rw [hterm]
      exact char_quad_D37 x
    let pQ : Polynomial ℚ := p.map (algebraMap ℤ ℚ)
    have hpQ_eval : Polynomial.aeval x pQ = 0 := by
      have : Polynomial.aeval x pQ = Polynomial.aeval x p := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      rw [this]; exact hpeval
    let r : Polynomial ℚ := pQ %ₘ q
    have hdiv : r + q * (pQ /ₘ q) = pQ := Polynomial.modByMonic_add_div pQ q
    have hr_eval : Polynomial.aeval x r = 0 := by
      have := congr_arg (Polynomial.aeval x) hdiv
      rw [map_add, map_mul, hq_eval, zero_mul, add_zero, hpQ_eval] at this
      exact this
    have hr_deg : r.degree < 2 := by
      have hlt := Polynomial.degree_modByMonic_lt pQ hq_monic
      rwa [Polynomial.degree_eq_natDegree hq_monic.ne_zero, hq_deg] at hlt
    have hr_form : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp
      · have h0 : r.coeff (n + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr_deg (by
            exact_mod_cast Nat.le_add_left 2 n))
        have h1 : (Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X).coeff
            (n + 2) = 0 := by
          simp
        rw [h0, h1]
    have hr_zero : r = 0 := by
      rw [hr_form] at hr_eval
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hr_eval
      have hc1 : r.coeff 1 = 0 := by
        by_contra hc1
        have hI := congr_arg QuaternionAlgebra.imI hr_eval
        have hJ := congr_arg QuaternionAlgebra.imJ hr_eval
        have hK := congr_arg QuaternionAlgebra.imK hr_eval
        simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul,
          QuaternionAlgebra.imI_one, QuaternionAlgebra.imI_zero,
          QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul,
          QuaternionAlgebra.imJ_one, QuaternionAlgebra.imJ_zero,
          QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul,
          QuaternionAlgebra.imK_one, QuaternionAlgebra.imK_zero,
          smul_eq_mul, mul_zero, zero_add] at hI hJ hK
        exact hsc ⟨(mul_eq_zero.mp hI).resolve_left hc1,
          (mul_eq_zero.mp hJ).resolve_left hc1,
          (mul_eq_zero.mp hK).resolve_left hc1⟩
      have hc0 : r.coeff 0 = 0 := by
        have hre := congr_arg QuaternionAlgebra.re hr_eval
        simp only [hc1, zero_smul, add_zero, QuaternionAlgebra.re_smul,
          QuaternionAlgebra.re_one, QuaternionAlgebra.re_zero, smul_eq_mul, mul_one] at hre
        exact hre
      rw [hr_form, hc0, hc1]; simp
    have hqdvd : pQ = q * (pQ /ₘ q) := by
      rw [hr_zero, zero_add] at hdiv; exact hdiv.symm
    let d : ℝ := Real.sqrt ((normSq x - x.re ^ 2 : ℚ) : ℝ)
    have hd_nonneg : 0 ≤ ((normSq x - x.re ^ 2 : ℚ) : ℝ) := by
      have : normSq x - x.re ^ 2 = 2 * x.imI ^ 2 + 37 * x.imJ ^ 2 + 74 * x.imK ^ 2 := by
        rw [normSq_D37]; ring
      rw [this]; push_cast; positivity
    have hd_sq : d ^ 2 = ((normSq x - x.re ^ 2 : ℚ) : ℝ) := Real.sq_sqrt hd_nonneg
    let α : ℂ := ((x.re : ℚ) : ℂ) + Complex.I * (d : ℂ)
    let β : ℂ := ((x.re : ℚ) : ℂ) - Complex.I * (d : ℂ)
    have hαβ_sum : α + β = ((2 * x.re : ℚ) : ℂ) := by
      simp only [α, β]; push_cast; ring
    have hαβ_prod : α * β = ((normSq x : ℚ) : ℂ) := by
      have hd_sqC : (d : ℂ) ^ 2 = ((normSq x : ℚ) : ℂ) - ((x.re : ℚ) : ℂ) ^ 2 := by
        have := congr_arg (fun t : ℝ => (t : ℂ)) hd_sq
        push_cast at this ⊢; exact this
      simp only [α, β]
      calc (((x.re : ℚ) : ℂ) + Complex.I * ↑d) * (((x.re : ℚ) : ℂ) - Complex.I * ↑d)
          = ((x.re : ℚ) : ℂ) ^ 2 - Complex.I ^ 2 * (d : ℂ) ^ 2 := by ring
        _ = ((x.re : ℚ) : ℂ) ^ 2 + (d : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = ((normSq x : ℚ) : ℂ) := by rw [hd_sqC]; ring
    have hqα : Polynomial.aeval α q = 0 := by
      simp only [q, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        eq_ratCast]
      push_cast at hαβ_sum ⊢
      rw [← hαβ_sum, ← hαβ_prod]; ring
    have hqβ : Polynomial.aeval β q = 0 := by
      simp only [q, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        eq_ratCast]
      push_cast at hαβ_sum ⊢
      rw [← hαβ_sum, ← hαβ_prod]; ring
    have hα_int : IsIntegral ℤ α := by
      refine ⟨p, hp, ?_⟩
      change Polynomial.aeval α p = 0
      have : Polynomial.aeval α p = Polynomial.aeval α pQ := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      rw [this, hqdvd, map_mul, hqα, zero_mul]
    have hβ_int : IsIntegral ℤ β := by
      refine ⟨p, hp, ?_⟩
      change Polynomial.aeval β p = 0
      have : Polynomial.aeval β p = Polynomial.aeval β pQ := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      rw [this, hqdvd, map_mul, hqβ, zero_mul]
    have hsum_int : IsIntegral ℤ (2 * x.re : ℚ) := by
      have hC : IsIntegral ℤ ((2 * x.re : ℚ) : ℂ) := hαβ_sum ▸ hα_int.add hβ_int
      obtain ⟨f, hf, hfev⟩ := hC
      refine ⟨f, hf, ?_⟩
      apply (algebraMap ℚ ℂ).injective
      rw [map_zero, Polynomial.hom_eval₂]
      exact hfev
    have hprod_int : IsIntegral ℤ (normSq x : ℚ) := by
      have hC : IsIntegral ℤ ((normSq x : ℚ) : ℂ) := hαβ_prod ▸ hα_int.mul hβ_int
      obtain ⟨f, hf, hfev⟩ := hC
      refine ⟨f, hf, ?_⟩
      apply (algebraMap ℚ ℂ).injective
      rw [map_zero, Polynomial.hom_eval₂]
      exact hfev
    exact ⟨rat_isIntegral_imp_int _ hsum_int, rat_isIntegral_imp_int _ hprod_int⟩

lemma int_coords_coprime_37_aux (a0 a1 a2 a3 n : ℤ) (d : ℕ) (hd : 0 < d)
    (heq : a0 ^ 2 + 2 * a1 ^ 2 + 37 * a2 ^ 2 + 74 * a3 ^ 2 = (d : ℤ) ^ 2 * n) :
    ∀ k : ℕ, 37 ^ k ∣ d → (37 : ℤ) ^ k ∣ a0 ∧ (37 : ℤ) ^ k ∣ a1 ∧
      (37 : ℤ) ^ k ∣ a2 ∧ (37 : ℤ) ^ k ∣ a3 := by
  intro k
  induction k generalizing a0 a1 a2 a3 d with
  | zero => intro _; simp
  | succ k ih =>
    intro hdvd
    have h37d : 37 ∣ d := dvd_trans (dvd_pow_self 37 (Nat.succ_ne_zero k)) hdvd
    obtain ⟨d', rfl⟩ := h37d
    have hd'_pos : 0 < d' := Nat.pos_of_mul_pos_left hd
    have h37z : (37 : ZMod 37) = 0 := by decide
    have h74z : (74 : ZMod 37) = 0 := by decide
    have hmod1 : ((a0 : ZMod 37) ^ 2 + 2 * (a1 : ZMod 37) ^ 2) = 0 := by
      have h := congr_arg (Int.cast (R := ZMod 37)) heq
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        Nat.cast_mul, Nat.cast_ofNat, h37z, h74z, zero_mul, add_zero, zero_pow two_ne_zero] at h
      exact h
    have ⟨hz0, hz1⟩ := neg_two_not_sq_mod37 _ _ hmod1
    obtain ⟨b0, rfl⟩ : (37 : ℤ) ∣ a0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a0 37).mp hz0
    obtain ⟨b1, rfl⟩ : (37 : ℤ) ∣ a1 := (ZMod.intCast_zmod_eq_zero_iff_dvd a1 37).mp hz1
    have heq2 : 37 * b0 ^ 2 + 74 * b1 ^ 2 + a2 ^ 2 + 2 * a3 ^ 2 = 37 * (d' : ℤ) ^ 2 * n := by
      have : (37 : ℤ) * (37 * b0 ^ 2 + 74 * b1 ^ 2 + a2 ^ 2 + 2 * a3 ^ 2) =
          37 * (37 * (d' : ℤ) ^ 2 * n) := by
        push_cast at heq; linarith
      linarith
    have hmod2 : ((a2 : ZMod 37) ^ 2 + 2 * (a3 : ZMod 37) ^ 2) = 0 := by
      have h := congr_arg (Int.cast (R := ZMod 37)) heq2
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        h37z, h74z, zero_mul, zero_add] at h
      exact h
    have ⟨hz2, hz3⟩ := neg_two_not_sq_mod37 _ _ hmod2
    obtain ⟨b2, rfl⟩ : (37 : ℤ) ∣ a2 := (ZMod.intCast_zmod_eq_zero_iff_dvd a2 37).mp hz2
    obtain ⟨b3, rfl⟩ : (37 : ℤ) ∣ a3 := (ZMod.intCast_zmod_eq_zero_iff_dvd a3 37).mp hz3
    have heq3 : b0 ^ 2 + 2 * b1 ^ 2 + 37 * b2 ^ 2 + 74 * b3 ^ 2 = (d' : ℤ) ^ 2 * n := by
      linarith
    have hdvd' : 37 ^ k ∣ d' := by
      rw [pow_succ'] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 37)).mp hdvd
    obtain ⟨h0, h1, h2, h3⟩ := ih b0 b1 b2 b3 d' hd'_pos heq3 hdvd'
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left 37 h0, mul_dvd_mul_left 37 h1,
      mul_dvd_mul_left 37 h2, mul_dvd_mul_left 37 h3⟩

lemma coords_den_coprime_37 (x : D37) (hn : ∃ n : ℤ, normSq x = n) :
    ¬ 37 ∣ x.re.den ∧ ¬ 37 ∣ x.imI.den ∧ ¬ 37 ∣ x.imJ.den ∧ ¬ 37 ∣ x.imK.den := by
  obtain ⟨n, hn⟩ := hn
  let d : ℕ := x.re.den * x.imI.den * x.imJ.den * x.imK.den
  have hd_pos : 0 < d := by
    have := x.re.pos; have := x.imI.pos; have := x.imJ.pos; have := x.imK.pos
    positivity
  let a0 : ℤ := x.re.num * (x.imI.den * x.imJ.den * x.imK.den : ℕ)
  let a1 : ℤ := x.imI.num * (x.re.den * x.imJ.den * x.imK.den : ℕ)
  let a2 : ℤ := x.imJ.num * (x.re.den * x.imI.den * x.imK.den : ℕ)
  let a3 : ℤ := x.imK.num * (x.re.den * x.imI.den * x.imJ.den : ℕ)
  have h0 : (a0 : ℚ) = (d : ℚ) * x.re := by
    simp only [a0, d]; push_cast
    linear_combination -(x.imI.den : ℚ) * (x.imJ.den : ℚ) * (x.imK.den : ℚ) *
      rat_mul_den_eq_num x.re
  have h1 : (a1 : ℚ) = (d : ℚ) * x.imI := by
    simp only [a1, d]; push_cast
    linear_combination -(x.re.den : ℚ) * (x.imJ.den : ℚ) * (x.imK.den : ℚ) *
      rat_mul_den_eq_num x.imI
  have h2 : (a2 : ℚ) = (d : ℚ) * x.imJ := by
    simp only [a2, d]; push_cast
    linear_combination -(x.re.den : ℚ) * (x.imI.den : ℚ) * (x.imK.den : ℚ) *
      rat_mul_den_eq_num x.imJ
  have h3 : (a3 : ℚ) = (d : ℚ) * x.imK := by
    simp only [a3, d]; push_cast
    linear_combination -(x.re.den : ℚ) * (x.imI.den : ℚ) * (x.imJ.den : ℚ) *
      rat_mul_den_eq_num x.imK
  have heqQ : ((a0 ^ 2 + 2 * a1 ^ 2 + 37 * a2 ^ 2 + 74 * a3 ^ 2 : ℤ) : ℚ) =
      (((d : ℤ) ^ 2 * n : ℤ) : ℚ) := by
    push_cast; rw [h0, h1, h2, h3]
    have hns := normSq_D37 x
    rw [hn] at hns
    linear_combination (d : ℚ) ^ 2 * (-hns)
  have heq : a0 ^ 2 + 2 * a1 ^ 2 + 37 * a2 ^ 2 + 74 * a3 ^ 2 = (d : ℤ) ^ 2 * n := by
    exact_mod_cast heqQ
  have hprime37 : Nat.Prime 37 := by decide
  have helper : ∀ (r : ℚ) (m : ℕ), 0 < m → d = r.den * m →
      (∀ k, 37 ^ k ∣ d → (37 : ℤ) ^ k ∣ r.num * (m : ℤ)) → ¬ 37 ∣ r.den := by
    intro r m hm hd_eq hall h37r
    have : Fact (Nat.Prime 37) := ⟨hprime37⟩
    have hkr : 1 ≤ padicValNat 37 r.den := one_le_padicValNat_of_dvd r.den_nz h37r
    let k := padicValNat 37 r.den + padicValNat 37 m
    have hdvd_d : 37 ^ k ∣ d := by
      rw [hd_eq, pow_add]
      exact mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd
    have hdvd_prod := hall k hdvd_d
    have hcop : IsCoprime ((37 : ℤ) ^ k) r.num := by
      have hc1 : Nat.Coprime 37 r.num.natAbs :=
        hprime37.coprime_iff_not_dvd.mpr fun h =>
          hprime37.not_dvd_one (r.reduced ▸ Nat.dvd_gcd h h37r)
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hc1)).pow_left
    have hdvd_mZ : (37 : ℤ) ^ k ∣ (m : ℤ) := hcop.dvd_of_dvd_mul_left hdvd_prod
    have hdvd_m : 37 ^ k ∣ m := by exact_mod_cast hdvd_mZ
    have hle := (padicValNat_dvd_iff_le (Nat.ne_of_gt hm)).mp hdvd_m
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact helper x.re (x.imI.den * x.imJ.den * x.imK.den)
      (by have := x.imI.pos; have := x.imJ.pos; have := x.imK.pos; positivity)
      (by simp [d]; ring)
      (fun k hk => by
        simpa [a0] using (int_coords_coprime_37_aux a0 a1 a2 a3 n d hd_pos heq k hk).1)
  · exact helper x.imI (x.re.den * x.imJ.den * x.imK.den)
      (by have := x.re.pos; have := x.imJ.pos; have := x.imK.pos; positivity)
      (by simp [d]; ring)
      (fun k hk => by
        simpa [a1] using (int_coords_coprime_37_aux a0 a1 a2 a3 n d hd_pos heq k hk).2.1)
  · exact helper x.imJ (x.re.den * x.imI.den * x.imK.den)
      (by have := x.re.pos; have := x.imI.pos; have := x.imK.pos; positivity)
      (by simp [d]; ring)
      (fun k hk => by
        simpa [a2] using (int_coords_coprime_37_aux a0 a1 a2 a3 n d hd_pos heq k hk).2.2.1)
  · exact helper x.imK (x.re.den * x.imI.den * x.imJ.den)
      (by have := x.re.pos; have := x.imI.pos; have := x.imJ.pos; positivity)
      (by simp [d]; ring)
      (fun k hk => by
        simpa [a3] using (int_coords_coprime_37_aux a0 a1 a2 a3 n d hd_pos heq k hk).2.2.2)

/-- Coordinate vector of `x : D37` in the standard basis `(1, i, j, k)`. -/
def stdCoord (x : D37) : Fin 4 → ℚ
  | 0 => x.re
  | 1 => x.imI
  | 2 => x.imJ
  | 3 => x.imK

/-- Standard trace-norm Gram matrix `diag(2, 4, 74, 148)`. -/
def diagG : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.diagonal ![2, 4, 74, 148]

/-- Reduced trace bilinear form `2 * (x * star y).re`. -/
def traceForm (x y : D37) : ℚ := 2 * (x * star y).re

lemma traceForm_eq (x y : D37) :
    traceForm x y =
      2 * x.re * y.re + 4 * x.imI * y.imI + 74 * x.imJ * y.imJ + 148 * x.imK * y.imK := by
  unfold traceForm
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

lemma gram_eq_mul_diag_mul (B : Fin 4 → D37) :
    Matrix.of (fun r s => traceForm (B r) (B s)) =
      Matrix.of (fun r t => stdCoord (B r) t) * diagG *
        (Matrix.of (fun r t => stdCoord (B r) t)).transpose := by
  ext r s
  simp [Matrix.mul_apply, diagG, Fin.sum_univ_four, stdCoord, traceForm_eq]
  ring

lemma rat_den_not_dvd_add (p : ℕ) (hp : p.Prime) (x y : ℚ)
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x + y).den := by
  intro h
  have hp_mul : p ∣ x.den * y.den := dvd_trans h (Rat.add_den_dvd x y)
  rcases hp.dvd_mul.mp hp_mul with h1 | h1
  · exact hx h1
  · exact hy h1

lemma rat_den_not_dvd_mul (p : ℕ) (hp : p.Prime) (x y : ℚ)
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x * y).den := by
  intro h
  have hp_mul : p ∣ x.den * y.den := dvd_trans h (Rat.mul_den_dvd x y)
  rcases hp.dvd_mul.mp hp_mul with h1 | h1
  · exact hx h1
  · exact hy h1

lemma det_den_not_dvd_37 (C : Matrix (Fin 4) (Fin 4) ℚ)
    (hC : ∀ i j, ¬ 37 ∣ (C i j).den) : ¬ 37 ∣ C.det.den := by
  have hp : Nat.Prime 37 := by decide
  rw [Matrix.det_apply]
  have hsum : ∀ s : Finset (Equiv.Perm (Fin 4)),
      ¬ 37 ∣ (∑ σ ∈ s, (Equiv.Perm.sign σ : ℚ) * ∏ i : Fin 4, C (σ i) i).den := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply rat_den_not_dvd_add 37 hp _ _ _ ih
      have hsign : ¬ 37 ∣ ((Equiv.Perm.sign a : ℤ) : ℚ).den := by simp [hp.not_dvd_one]
      have hprod : ¬ 37 ∣ (∏ i : Fin 4, C (a i) i).den := by
        rw [Fin.prod_univ_four]
        exact rat_den_not_dvd_mul 37 hp _ _
          (rat_den_not_dvd_mul 37 hp _ _
            (rat_den_not_dvd_mul 37 hp _ _ (hC _ _) (hC _ _)) (hC _ _))
          (hC _ _)
      have : (Equiv.Perm.sign a : ℚ) = ((Equiv.Perm.sign a : ℤ) : ℚ) := rfl
      rw [this]
      exact rat_den_not_dvd_mul 37 hp _ _ hsign hprod
  simpa [Units.smul_def, zsmul_eq_mul] using hsum Finset.univ

lemma isMaximalOrder_of_det_eq {O : Subring D37} (B : Module.Basis (Fin 4) ℚ D37)
    (hOB : (O : Set D37) = (Submodule.span ℤ (Set.range B) : Set D37))
    (hdet : (Matrix.of (fun r t => stdCoord (B r) t)).det = 1 / 8) :
    IsMaximalOrder O := by
  refine ⟨⟨B, hOB⟩, ?_⟩
  intro O' hO' hle
  obtain ⟨B', hOB'⟩ := hO'
  have hB'_mem : ∀ s : Fin 4, B' s ∈ O' := by
    intro s
    change B' s ∈ (O' : Set D37)
    rw [hOB']
    exact Submodule.subset_span ⟨s, rfl⟩
  have hB_mem_O' : ∀ r : Fin 4, B r ∈ O' := by
    intro r
    apply hle
    change B r ∈ (O : Set D37)
    rw [hOB]
    exact Submodule.subset_span ⟨r, rfl⟩
  have hcoeff : ∀ r : Fin 4, ∃ a : Fin 4 → ℤ, B r = ∑ s : Fin 4, (a s : ℤ) • B' s := by
    intro r
    have hmem : B r ∈ Submodule.span ℤ (Set.range B') := by
      change B r ∈ (Submodule.span ℤ (Set.range B') : Set D37)
      rw [← hOB']
      exact hB_mem_O' r
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  choose A hA using hcoeff
  let AM : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of A
  let AMQ : Matrix (Fin 4) (Fin 4) ℚ := AM.map (Int.castRingHom ℚ)
  let MB : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of (fun r t => stdCoord (B r) t)
  let MB' : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of (fun s t => stdCoord (B' s) t)
  have hMB_eq : MB = AMQ * MB' := by
    ext r t
    simp only [MB, MB', AMQ, AM, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
      Int.coe_castRingHom]
    rw [hA r]
    fin_cases t <;> simp [Fin.sum_univ_four, stdCoord]
  have hG'_int : ∀ r s : Fin 4, ∃ g : ℤ, traceForm (B' r) (B' s) = g := by
    intro r s
    have hstar_mem : star (B' s) ∈ O' := by
      obtain ⟨t, ht⟩ := (order_int_trd_nrd ⟨B', hOB'⟩ (hB'_mem s)).1
      rw [star_eq_trace_sub, ht]
      have h1 : (t : ℚ) • (1 : D37) = (t : D37) := by
        apply QuaternionAlgebra.ext <;> simp
      rw [h1]
      exact O'.sub_mem (intCast_mem O' t) (hB'_mem s)
    exact (order_int_trd_nrd ⟨B', hOB'⟩ (O'.mul_mem (hB'_mem r) hstar_mem)).1
  choose G'Z hG'Z using hG'_int
  let G'M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of G'Z
  have hdet_diag : diagG.det = 64 * 37 ^ 2 := by
    simp [diagG, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num
  have hG'_detQ : (G'M.det : ℚ) = MB'.det ^ 2 * (64 * 37 ^ 2) := by
    have h1 : G'M.map (Int.castRingHom ℚ) = MB' * diagG * MB'.transpose := by
      rw [← gram_eq_mul_diag_mul]
      ext r s
      simp [G'M, hG'Z]
    have h2 := congr_arg Matrix.det h1
    have hmap : (G'M.map (Int.castRingHom ℚ)).det = (G'M.det : ℚ) :=
      ((Int.castRingHom ℚ).map_det G'M).symm
    rw [hmap, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_diag] at h2
    rw [h2]; ring
  have hdet_rel : (AM.det : ℚ) * MB'.det = 1 / 8 := by
    have h1 := congr_arg Matrix.det hMB_eq
    have hmap : AMQ.det = (AM.det : ℚ) := ((Int.castRingHom ℚ).map_det AM).symm
    rw [Matrix.det_mul, hmap, hdet] at h1
    simpa using h1.symm
  have hdet_Z : (AM.det : ℤ) ^ 2 * G'M.det = 37 ^ 2 := by
    have hQ : (((AM.det : ℤ) ^ 2 * G'M.det : ℤ) : ℚ) = ((37 ^ 2 : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_pow, hG'_detQ]
      have : (AM.det : ℚ) ^ 2 * MB'.det ^ 2 = (1 / 8 : ℚ) ^ 2 := by
        rw [← mul_pow, hdet_rel]
      norm_num
      linear_combination (64 * 37 ^ 2 : ℚ) * this
    exact_mod_cast hQ
  have hMB'_cop : ¬ 37 ∣ MB'.det.den := by
    apply det_den_not_dvd_37
    intro s t
    have hns := (order_int_trd_nrd ⟨B', hOB'⟩ (hB'_mem s)).2
    have hc := coords_den_coprime_37 (B' s) hns
    fin_cases t <;> simp [MB', stdCoord, hc]
  have h37_dvd_G' : (37 : ℤ) ^ 2 ∣ G'M.det := by
    have hQ : (((MB'.det.den : ℤ) ^ 2 * G'M.det : ℤ) : ℚ) =
        ((MB'.det.num ^ 2 * 64 * 37 ^ 2 : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hG'_detQ]
      have hm := rat_mul_den_eq_num MB'.det
      have hm2 : (MB'.det.den : ℚ) ^ 2 * MB'.det ^ 2 = (MB'.det.num : ℚ) ^ 2 := by
        rw [← mul_pow, hm]
      push_cast
      linear_combination (64 * 37 ^ 2 : ℚ) * hm2
    have hZ : (MB'.det.den : ℤ) ^ 2 * G'M.det = MB'.det.num ^ 2 * 64 * 37 ^ 2 := by
      exact_mod_cast hQ
    have h37_dvd_prod : (37 : ℤ) ^ 2 ∣ (MB'.det.den : ℤ) ^ 2 * G'M.det :=
      ⟨MB'.det.num ^ 2 * 64, by linarith⟩
    have hp37 : Nat.Prime 37 := by decide
    have hcop : IsCoprime ((37 : ℤ) ^ 2) ((MB'.det.den : ℤ) ^ 2) := by
      have hc1 : Nat.Coprime 37 MB'.det.den := hp37.coprime_iff_not_dvd.mpr hMB'_cop
      have hc2 : IsCoprime (37 : ℤ) (MB'.det.den : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr hc1
      exact hc2.pow_left.pow_right
    exact hcop.dvd_of_dvd_mul_left h37_dvd_prod
  obtain ⟨k, hk⟩ := h37_dvd_G'
  have hdetA_sq : AM.det ^ 2 = 1 := by
    have hmul : AM.det ^ 2 * k = 1 := by nlinarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · nlinarith [sq_nonneg AM.det]
  have hA_unit : IsUnit AM :=
    (Matrix.isUnit_iff_isUnit_det AM).mpr ⟨⟨AM.det, AM.det, by nlinarith, by nlinarith⟩, rfl⟩
  obtain ⟨Ainv, hAinv⟩ := hA_unit
  apply le_antisymm _ hle
  intro x hx
  have hmem : x ∈ Submodule.span ℤ (Set.range B') := by
    change x ∈ (Submodule.span ℤ (Set.range B') : Set D37)
    rw [← hOB']; exact hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, rfl⟩ := hmem
  change ∑ s : Fin 4, c s • B' s ∈ (O : Set D37)
  rw [hOB]
  apply Submodule.sum_mem
  intro s _
  apply Submodule.smul_mem
  have hBs : B' s = ∑ r : Fin 4, ((↑Ainv⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) s r) • B r := by
    have hinv_eq : (↑Ainv⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) * AM = 1 := by
      rw [← hAinv]; exact Units.inv_mul Ainv
    calc B' s = ∑ t : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℤ) s t) • B' t := by
          simp [Matrix.one_apply]
      _ = ∑ t : Fin 4, (∑ r : Fin 4, (↑Ainv⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) s r * AM r t) • B' t := by
          rw [← hinv_eq]; rfl
      _ = ∑ r : Fin 4, ((↑Ainv⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) s r) •
            (∑ t : Fin 4, AM r t • B' t) := by
          simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
          rw [Finset.sum_comm]
      _ = ∑ r : Fin 4, ((↑Ainv⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) s r) • B r := by
          apply Finset.sum_congr rfl; intro r _; rw [hA r]; rfl
  rw [hBs]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-! ### Part 3: Explicit maximal orders `O0` and `O1` in `D37` -/

noncomputable def mkBasisD37 (vec : Fin 4 → D37) (coord : D37 →ₗ[ℚ] (Fin 4 → ℚ))
    (hleft : ∀ x : D37, ∑ i : Fin 4, coord x i • vec i = x)
    (hright : ∀ c : Fin 4 → ℚ, coord (∑ i : Fin 4, c i • vec i) = c) :
    Module.Basis (Fin 4) ℚ D37 :=
  Module.Basis.ofEquivFun
    { toFun := coord
      invFun := fun c => ∑ i : Fin 4, c i • vec i
      left_inv := hleft
      right_inv := hright
      map_add' := coord.map_add
      map_smul' := coord.map_smul }

lemma mkBasisD37_apply (vec : Fin 4 → D37) (coord : D37 →ₗ[ℚ] (Fin 4 → ℚ))
    (hleft : ∀ x, ∑ i, coord x i • vec i = x)
    (hright : ∀ c, coord (∑ i, c i • vec i) = c) (i : Fin 4) :
    mkBasisD37 vec coord hleft hright i = vec i := by
  simp [mkBasisD37, Module.Basis.ofEquivFun, Pi.single_apply]

lemma mem_span_int_iff_coord_int (vec : Fin 4 → D37) (coord : D37 →ₗ[ℚ] (Fin 4 → ℚ))
    (hleft : ∀ x, ∑ i, coord x i • vec i = x)
    (hright : ∀ c, coord (∑ i, c i • vec i) = c) (x : D37) :
    x ∈ Submodule.span ℤ (Set.range (mkBasisD37 vec coord hleft hright)) ↔
      ∀ i : Fin 4, ∃ z : ℤ, coord x i = (z : ℚ) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ i
    refine ⟨c i, ?_⟩
    have hsum : ∑ j : Fin 4, c j • mkBasisD37 vec coord hleft hright j =
        ∑ j : Fin 4, (c j : ℚ) • vec j := by
      apply Finset.sum_congr rfl; intro j _
      rw [mkBasisD37_apply, Int.cast_smul_eq_zsmul]
    rw [hsum, hright]
  · intro hall
    choose c hc using hall
    refine ⟨c, ?_⟩
    have hsum : ∑ j : Fin 4, c j • mkBasisD37 vec coord hleft hright j =
        ∑ j : Fin 4, coord x j • vec j := by
      apply Finset.sum_congr rfl; intro j _
      rw [mkBasisD37_apply, hc j, Int.cast_smul_eq_zsmul]
    rw [hsum, hleft]

/-! #### Maximal order `O0` -/

def B0_vec : Fin 4 → D37
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨1 / 2, 1 / 2, 1 / 2, 0⟩
  | 3 => ⟨1 / 2, 1 / 4, 0, 1 / 4⟩

def coord0Fun (x : D37) : Fin 4 → ℚ
  | 0 => x.re - x.imJ - 2 * x.imK
  | 1 => x.imI - x.imJ - x.imK
  | 2 => 2 * x.imJ
  | 3 => 4 * x.imK

def coord0 : D37 →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun := coord0Fun
  map_add' x y := by ext i; fin_cases i <;> simp [coord0Fun] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [coord0Fun] <;> ring

lemma coord0_left (x : D37) : ∑ i : Fin 4, coord0 x i • B0_vec i = x := by
  apply QuaternionAlgebra.ext <;>
    simp [Fin.sum_univ_four, coord0, coord0Fun, B0_vec] <;> ring

lemma coord0_right (c : Fin 4 → ℚ) : coord0 (∑ i : Fin 4, c i • B0_vec i) = c := by
  ext i; fin_cases i <;>
    simp [Fin.sum_univ_four, coord0, coord0Fun, B0_vec] <;> ring

noncomputable def B0 : Module.Basis (Fin 4) ℚ D37 :=
  mkBasisD37 B0_vec coord0 coord0_left coord0_right

def O0 : Subring D37 where
  carrier := {x : D37 | ∀ i : Fin 4, ∃ z : ℤ, coord0 x i = z}
  one_mem' := by
    intro i; fin_cases i
    · exact ⟨1, by simp [coord0, coord0Fun]⟩
    · exact ⟨0, by simp [coord0, coord0Fun]⟩
    · exact ⟨0, by simp [coord0, coord0Fun]⟩
    · exact ⟨0, by simp [coord0, coord0Fun]⟩
  zero_mem' := fun i => ⟨0, by fin_cases i <;> simp [coord0, coord0Fun]⟩
  add_mem' {x y} hx hy i := by
    obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [coord0.map_add, ha, hb]⟩
  neg_mem' {x} hx i := by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨-a, by simp [coord0.map_neg, ha]⟩
  mul_mem' {x y} hx hy := by
    choose a ha using hx
    choose b hb using hy
    have hx_eq : x = ∑ i : Fin 4, (a i : ℚ) • B0_vec i := by
      rw [← coord0_left x]; apply Finset.sum_congr rfl; intro i _; rw [ha i]
    have hy_eq : y = ∑ i : Fin 4, (b i : ℚ) • B0_vec i := by
      rw [← coord0_left y]; apply Finset.sum_congr rfl; intro i _; rw [hb i]
    rw [hx_eq, hy_eq]
    intro i
    fin_cases i
    · refine ⟨a 0 * b 0 - 2 * a 1 * b 1 - 2 * a 1 * b 2 - 10 * a 2 * b 2 -
        a 3 * b 1 - a 3 * b 2 - 5 * a 3 * b 3, ?_⟩
      simp [Fin.sum_univ_four, coord0, coord0Fun, B0_vec]
      ring
    · refine ⟨a 0 * b 1 + a 1 * b 0 + a 1 * b 3 + a 2 * b 1 +
        5 * a 2 * b 3 - 5 * a 3 * b 2, ?_⟩
      simp [Fin.sum_univ_four, coord0, coord0Fun, B0_vec]
      ring
    · refine ⟨a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 2 * b 2 +
        a 3 * b 1 + a 3 * b 2, ?_⟩
      simp [Fin.sum_univ_four, coord0, coord0Fun, B0_vec]
      ring
    · refine ⟨a 0 * b 3 + 2 * a 1 * b 2 - 2 * a 2 * b 1 + a 3 * b 0 +
        a 3 * b 2 + a 3 * b 3, ?_⟩
      simp [Fin.sum_univ_four, coord0, coord0Fun, B0_vec]
      ring

lemma isMaximalOrder_O0 : IsMaximalOrder O0 := by
  apply isMaximalOrder_of_det_eq B0
  · ext x
    exact (mem_span_int_iff_coord_int B0_vec coord0 coord0_left coord0_right x).symm
  · have hM : Matrix.of (fun r t => stdCoord (B0 r) t) =
        !![1, 0, 0, 0; 0, 1, 0, 0; (1 / 2 : ℚ), 1 / 2, 1 / 2, 0; 1 / 2, 1 / 4, 0, 1 / 4] := by
      ext r t
      fin_cases r <;> fin_cases t <;>
        simp [B0, mkBasisD37_apply, B0_vec, stdCoord]
    rw [hM, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three]
    norm_num

/-! #### Maximal order `O1` -/

def B1_vec : Fin 4 → D37
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨1 / 2, 7 / 6, -1 / 6, 0⟩
  | 2 => ⟨0, 2 / 3, 1 / 3, 0⟩
  | 3 => ⟨1 / 2, -3 / 4, 0, 1 / 4⟩

def coord1Fun (x : D37) : Fin 4 → ℚ
  | 0 => x.re - (1 / 3) * x.imI + (2 / 3) * x.imJ - 3 * x.imK
  | 1 => (2 / 3) * x.imI - (4 / 3) * x.imJ + 2 * x.imK
  | 2 => (1 / 3) * x.imI + (7 / 3) * x.imJ + x.imK
  | 3 => 4 * x.imK

def coord1 : D37 →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun := coord1Fun
  map_add' x y := by ext i; fin_cases i <;> simp [coord1Fun] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [coord1Fun] <;> ring

lemma coord1_left (x : D37) : ∑ i : Fin 4, coord1 x i • B1_vec i = x := by
  apply QuaternionAlgebra.ext <;>
    simp [Fin.sum_univ_four, coord1, coord1Fun, B1_vec] <;> ring

lemma coord1_right (c : Fin 4 → ℚ) : coord1 (∑ i : Fin 4, c i • B1_vec i) = c := by
  ext i; fin_cases i <;>
    simp [Fin.sum_univ_four, coord1, coord1Fun, B1_vec] <;> ring

noncomputable def B1 : Module.Basis (Fin 4) ℚ D37 :=
  mkBasisD37 B1_vec coord1 coord1_left coord1_right

def O1 : Subring D37 where
  carrier := {x : D37 | ∀ i : Fin 4, ∃ z : ℤ, coord1 x i = z}
  one_mem' := by
    intro i; fin_cases i
    · exact ⟨1, by simp [coord1, coord1Fun]⟩
    · exact ⟨0, by simp [coord1, coord1Fun]⟩
    · exact ⟨0, by simp [coord1, coord1Fun]⟩
    · exact ⟨0, by simp [coord1, coord1Fun]⟩
  zero_mem' := fun i => ⟨0, by fin_cases i <;> simp [coord1, coord1Fun]⟩
  add_mem' {x y} hx hy i := by
    obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [coord1.map_add, ha, hb]⟩
  neg_mem' {x} hx i := by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨-a, by simp [coord1.map_neg, ha]⟩
  mul_mem' {x y} hx hy := by
    choose a ha using hx
    choose b hb using hy
    have hx_eq : x = ∑ i : Fin 4, (a i : ℚ) • B1_vec i := by
      rw [← coord1_left x]; apply Finset.sum_congr rfl; intro i _; rw [ha i]
    have hy_eq : y = ∑ i : Fin 4, (b i : ℚ) • B1_vec i := by
      rw [← coord1_left y]; apply Finset.sum_congr rfl; intro i _; rw [hb i]
    rw [hx_eq, hy_eq]
    intro i
    fin_cases i
    · refine ⟨a 0 * b 0 - 4 * a 1 * b 1 - a 1 * b 2 + 2 * a 1 * b 3 + 2 * a 2 * b 1 -
        5 * a 2 * b 2 - a 2 * b 3 + a 3 * b 1 + 3 * a 3 * b 2 - 6 * a 3 * b 3, ?_⟩
      simp [Fin.sum_univ_four, coord1, coord1Fun, B1_vec]
      ring
    · refine ⟨a 0 * b 1 + a 1 * b 0 + a 1 * b 1 + a 1 * b 2 - a 2 * b 1 +
        3 * a 2 * b 3 + a 3 * b 1 - 3 * a 3 * b 2, ?_⟩
      simp [Fin.sum_univ_four, coord1, coord1Fun, B1_vec]
      ring
    · refine ⟨a 0 * b 2 + a 1 * b 2 - 2 * a 1 * b 3 + a 2 * b 0 +
        a 2 * b 3 + 2 * a 3 * b 1, ?_⟩
      simp [Fin.sum_univ_four, coord1, coord1Fun, B1_vec]
      ring
    · refine ⟨a 0 * b 3 + 2 * a 1 * b 2 - 2 * a 2 * b 1 + a 2 * b 3 +
        a 3 * b 0 + a 3 * b 1 - a 3 * b 2 + a 3 * b 3, ?_⟩
      simp [Fin.sum_univ_four, coord1, coord1Fun, B1_vec]
      ring

lemma isMaximalOrder_O1 : IsMaximalOrder O1 := by
  apply isMaximalOrder_of_det_eq B1
  · ext x
    exact (mem_span_int_iff_coord_int B1_vec coord1 coord1_left coord1_right x).symm
  · have hM : Matrix.of (fun r t => stdCoord (B1 r) t) =
        !![1, 0, 0, 0; (1 / 2 : ℚ), 7 / 6, -1 / 6, 0;
           0, 2 / 3, 1 / 3, 0; 1 / 2, -3 / 4, 0, 1 / 4] := by
      ext r t
      fin_cases r <;> fin_cases t <;>
        simp [B1, mkBasisD37_apply, B1_vec, stdCoord]
    rw [hM, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three]
    norm_num

/-! ### Part 4: Unit counts and norm-2 representation counts -/

lemma isUnit_iff_normSq_eq_one {O : Subring D37} (hO : IsOrder O) (u : O) :
    IsUnit u ↔ normSq (u : D37) = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have hmul : (u : D37) * (v : D37) = 1 := congr_arg Subtype.val huv
    have hns : normSq (u : D37) * normSq (v : D37) = 1 := by
      rw [← normSq_mul, hmul, normSq_one]
    obtain ⟨nu, hnu⟩ := (order_int_trd_nrd hO u.2).2
    obtain ⟨nv, hnv⟩ := (order_int_trd_nrd hO v.2).2
    have hnu_nn : 0 ≤ (nu : ℚ) := by
      rw [← hnu, normSq_D37]; positivity
    have hprod : nu * nv = 1 := by
      have : ((nu * nv : ℤ) : ℚ) = (1 : ℚ) := by push_cast; rw [← hnu, ← hnv]; exact hns
      exact_mod_cast this
    have hnu_ge : 0 ≤ nu := by exact_mod_cast hnu_nn
    have hnu1 : nu = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · omega
    rw [hnu, hnu1]; norm_num
  · intro hns
    have hstar_mem : star (u : D37) ∈ O := by
      obtain ⟨t, ht⟩ := (order_int_trd_nrd hO u.2).1
      rw [star_eq_trace_sub, ht]
      have h1 : (t : ℚ) • (1 : D37) = (t : D37) := by
        apply QuaternionAlgebra.ext <;> simp
      rw [h1]
      exact O.sub_mem (intCast_mem O t) u.2
    let v : O := ⟨star (u : D37), hstar_mem⟩
    refine ⟨⟨u, v, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext; change (u : D37) * star (u : D37) = 1
      rw [mul_star_eq_normSq, hns, one_smul]
    · apply Subtype.ext; change star (u : D37) * (u : D37) = 1
      rw [star_mul_eq_normSq, hns, one_smul]

lemma O0_normSq_le_two {x : D37} (hx : x ∈ O0) (hns : normSq x ≤ 2) :
    ∃ c0 c1 : ℤ, x = ⟨(c0 : ℚ), (c1 : ℚ), 0, 0⟩ ∧ c0 ^ 2 + 2 * c1 ^ 2 ≤ 2 := by
  choose c hc using hx
  have hx_eq : x = ∑ i : Fin 4, (c i : ℚ) • B0_vec i := by
    rw [← coord0_left x]; apply Finset.sum_congr rfl; intro i _; rw [hc i]
  have hre : x.re = c 0 + (c 2 : ℚ) / 2 + (c 3 : ℚ) / 2 := by
    rw [hx_eq]; simp [Fin.sum_univ_four, B0_vec]; ring
  have hI : x.imI = c 1 + (c 2 : ℚ) / 2 + (c 3 : ℚ) / 4 := by
    rw [hx_eq]; simp [Fin.sum_univ_four, B0_vec]; ring
  have hJ : x.imJ = (c 2 : ℚ) / 2 := by
    rw [hx_eq]; simp [Fin.sum_univ_four, B0_vec]; ring
  have hK : x.imK = (c 3 : ℚ) / 4 := by
    rw [hx_eq]; simp [Fin.sum_univ_four, B0_vec]; ring
  rw [normSq_D37, hre, hI, hJ, hK] at hns
  have hc3_sq : (c 3 : ℚ) ^ 2 ≤ 16 / 37 := by
    nlinarith [sq_nonneg ((c 0 : ℚ) + (c 2 : ℚ) / 2 + (c 3 : ℚ) / 2),
      sq_nonneg ((c 1 : ℚ) + (c 2 : ℚ) / 2 + (c 3 : ℚ) / 4),
      sq_nonneg ((c 2 : ℚ) / 2)]
  have hc3 : c 3 = 0 := by
    have hZ : 37 * c 3 ^ 2 ≤ 16 := by
      have : ((37 * c 3 ^ 2 : ℤ) : ℚ) ≤ (16 : ℚ) := by push_cast; linarith
      exact_mod_cast this
    nlinarith
  have hc2_sq : (c 2 : ℚ) ^ 2 ≤ 8 / 37 := by
    rw [hc3] at hns; simp at hns
    nlinarith [sq_nonneg ((c 0 : ℚ) + (c 2 : ℚ) / 2),
      sq_nonneg ((c 1 : ℚ) + (c 2 : ℚ) / 2)]
  have hc2 : c 2 = 0 := by
    have hZ : 37 * c 2 ^ 2 ≤ 8 := by
      have : ((37 * c 2 ^ 2 : ℤ) : ℚ) ≤ (8 : ℚ) := by push_cast; linarith
      exact_mod_cast this
    nlinarith
  refine ⟨c 0, c 1, ?_, ?_⟩
  · apply QuaternionAlgebra.ext <;> simp [hre, hI, hJ, hK, hc2, hc3]
  · rw [hc2, hc3] at hns; simp at hns
    have : ((c 0 ^ 2 + 2 * c 1 ^ 2 : ℤ) : ℚ) ≤ (2 : ℚ) := by push_cast; linarith
    exact_mod_cast this

lemma O1_normSq_le_two {x : D37} (hx : x ∈ O1) (hns : normSq x ≤ 2) :
    ∃ c0 : ℤ, x = ⟨(c0 : ℚ), 0, 0, 0⟩ ∧ c0 ^ 2 ≤ 2 := by
  choose c hc using hx
  have hx_eq : x = ∑ i : Fin 4, (c i : ℚ) • B1_vec i := by
    rw [← coord1_left x]; apply Finset.sum_congr rfl; intro i _; rw [hc i]
  have hre : x.re = c 0 + (c 1 : ℚ) / 2 + (c 3 : ℚ) / 2 := by
    rw [hx_eq]; simp [Fin.sum_univ_four, B1_vec]; ring
  have hI : x.imI = (7 * (c 1 : ℚ) + 4 * (c 2 : ℚ)) / 6 - 3 * (c 3 : ℚ) / 4 := by
    rw [hx_eq]; simp [Fin.sum_univ_four, B1_vec]; ring
  have hJ : x.imJ = (2 * (c 2 : ℚ) - (c 1 : ℚ)) / 6 := by
    rw [hx_eq]; simp [Fin.sum_univ_four, B1_vec]; ring
  have hK : x.imK = (c 3 : ℚ) / 4 := by
    rw [hx_eq]; simp [Fin.sum_univ_four, B1_vec]; ring
  rw [normSq_D37, hre, hI, hJ, hK] at hns
  have hc3_sq : (c 3 : ℚ) ^ 2 ≤ 16 / 37 := by
    nlinarith [sq_nonneg ((c 0 : ℚ) + (c 1 : ℚ) / 2 + (c 3 : ℚ) / 2),
      sq_nonneg ((7 * (c 1 : ℚ) + 4 * (c 2 : ℚ)) / 6 - 3 * (c 3 : ℚ) / 4),
      sq_nonneg ((2 * (c 2 : ℚ) - (c 1 : ℚ)) / 6)]
  have hc3 : c 3 = 0 := by
    have hZ : 37 * c 3 ^ 2 ≤ 16 := by
      have : ((37 * c 3 ^ 2 : ℤ) : ℚ) ≤ (16 : ℚ) := by push_cast; linarith
      exact_mod_cast this
    nlinarith
  rw [hc3] at hns; simp at hns
  let t : ℤ := 2 * c 2 - c 1
  have ht_sq : 37 * t ^ 2 ≤ 72 := by
    have hQ : (37 : ℚ) * ((2 * (c 2 : ℚ) - (c 1 : ℚ)) / 6) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg ((c 0 : ℚ) + (c 1 : ℚ) / 2),
        sq_nonneg ((7 * (c 1 : ℚ) + 4 * (c 2 : ℚ)) / 6)]
    have : ((37 * t ^ 2 : ℤ) : ℚ) ≤ (72 : ℚ) := by
      simp only [t]; push_cast; linarith
    exact_mod_cast this
  have ht_cases : t = 0 ∨ t = 1 ∨ t = -1 := by
    have hle1 : t ^ 2 ≤ 1 := by nlinarith
    have hge : -1 ≤ t := by nlinarith
    have hle : t ≤ 1 := by nlinarith
    omega
  have h12 : 72 * c 2 ^ 2 - 56 * c 2 * t + 15 * t ^ 2 ≤ 8 := by
    have hQ : 2 * ((7 * (c 1 : ℚ) + 4 * (c 2 : ℚ)) / 6) ^ 2 +
        37 * ((2 * (c 2 : ℚ) - (c 1 : ℚ)) / 6) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg ((c 0 : ℚ) + (c 1 : ℚ) / 2)]
    have hc1_eq : (c 1 : ℚ) = 2 * (c 2 : ℚ) - (t : ℚ) := by
      simp only [t]; push_cast; ring
    rw [hc1_eq] at hQ
    have : ((72 * c 2 ^ 2 - 56 * c 2 * t + 15 * t ^ 2 : ℤ) : ℚ) ≤ (8 : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  rcases ht_cases with ht0 | ht1 | htm1
  · have hc2 : c 2 = 0 := by rw [ht0] at h12; nlinarith
    have hc1 : c 1 = 0 := by simp only [t] at ht0; omega
    refine ⟨c 0, ?_, ?_⟩
    · apply QuaternionAlgebra.ext <;> simp [hre, hI, hJ, hK, hc1, hc2, hc3]
    · rw [hc1, hc2] at hns; simp at hns
      have : ((c 0 ^ 2 : ℤ) : ℚ) ≤ (2 : ℚ) := by push_cast; linarith
      exact_mod_cast this
  · rw [ht1] at h12
    rcases le_or_gt (c 2) 0 with h | h <;> nlinarith
  · rw [htm1] at h12
    rcases le_or_gt 0 (c 2) with h | h <;> nlinarith

lemma unitCount_O0 : unitCount O0 = 2 := by
  unfold unitCount
  have hset : {u : O0 | IsUnit u} = {(1 : O0), (-1 : O0)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [isUnit_iff_normSq_eq_one isMaximalOrder_O0.1]
    constructor
    · intro hns
      obtain ⟨c0, c1, hx, _⟩ := O0_normSq_le_two u.2 (by linarith)
      have heq : c0 ^ 2 + 2 * c1 ^ 2 = 1 := by
        rw [normSq_D37, hx] at hns
        have : ((c0 ^ 2 + 2 * c1 ^ 2 : ℤ) : ℚ) = (1 : ℚ) := by
          push_cast; simpa using hns
        exact_mod_cast this
      have hc1 : c1 = 0 := by nlinarith
      have hc0 : c0 = 1 ∨ c0 = -1 := by
        have hsq : (c0 - 1) * (c0 + 1) = 0 := by rw [hc1] at heq; linarith
        rcases mul_eq_zero.mp hsq with h | h
        · left; linarith
        · right; linarith
      rcases hc0 with rfl | rfl
      · left; apply Subtype.ext; rw [hx, hc1]; apply QuaternionAlgebra.ext <;> simp
      · right; apply Subtype.ext; rw [hx, hc1]; apply QuaternionAlgebra.ext <;> simp
    · rintro (rfl | rfl)
      · exact normSq_one
      · change normSq (-1 : D37) = 1; unfold normSq; simp
  rw [hset, Set.ncard_pair]
  intro h
  have := congr_arg (fun z : O0 => (z : D37).re) h
  norm_num at this

lemma unitCount_O1 : unitCount O1 = 2 := by
  unfold unitCount
  have hset : {u : O1 | IsUnit u} = {(1 : O1), (-1 : O1)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [isUnit_iff_normSq_eq_one isMaximalOrder_O1.1]
    constructor
    · intro hns
      obtain ⟨c0, hx, _⟩ := O1_normSq_le_two u.2 (by linarith)
      have heq : c0 ^ 2 = 1 := by
        rw [normSq_D37, hx] at hns
        have : ((c0 ^ 2 : ℤ) : ℚ) = (1 : ℚ) := by push_cast; simpa using hns
        exact_mod_cast this
      have hc0 : c0 = 1 ∨ c0 = -1 := by
        have hsq : (c0 - 1) * (c0 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hsq with h | h
        · left; linarith
        · right; linarith
      rcases hc0 with rfl | rfl
      · left; apply Subtype.ext; rw [hx]; apply QuaternionAlgebra.ext <;> simp
      · right; apply Subtype.ext; rw [hx]; apply QuaternionAlgebra.ext <;> simp
    · rintro (rfl | rfl)
      · exact normSq_one
      · change normSq (-1 : D37) = 1; unfold normSq; simp
  rw [hset, Set.ncard_pair]
  intro h
  have := congr_arg (fun z : O1 => (z : D37).re) h
  norm_num at this

lemma normRepCount_O0_two : normRepCount O0 2 = 2 := by
  unfold normRepCount
  have hset : {x : D37 | x ∈ O0 ∧ normSq x = ((2 : ℕ) : ℚ)} =
      {⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hns⟩
      obtain ⟨c0, c1, hxeq, _⟩ := O0_normSq_le_two hx (by norm_num at hns; linarith)
      have heq : c0 ^ 2 + 2 * c1 ^ 2 = 2 := by
        rw [normSq_D37, hxeq] at hns
        have : ((c0 ^ 2 + 2 * c1 ^ 2 : ℤ) : ℚ) = (2 : ℚ) := by
          push_cast; simpa using hns
        exact_mod_cast this
      have hc1_lo : -1 ≤ c1 := by nlinarith
      have hc1_hi : c1 ≤ 1 := by nlinarith
      have hc0_lo : -1 ≤ c0 := by nlinarith
      have hc0_hi : c0 ≤ 1 := by nlinarith
      have hcases : c0 = 0 ∧ (c1 = 1 ∨ c1 = -1) := by
        interval_cases c1 <;> interval_cases c0 <;> simp_all
      rcases hcases with ⟨rfl, rfl | rfl⟩
      · left; rw [hxeq]; simp
      · right; rw [hxeq]; simp
    · rintro (rfl | rfl)
      · refine ⟨?_, by rw [normSq_D37]; norm_num⟩
        intro i; fin_cases i
        · exact ⟨0, by simp [coord0, coord0Fun]⟩
        · exact ⟨1, by simp [coord0, coord0Fun]⟩
        · exact ⟨0, by simp [coord0, coord0Fun]⟩
        · exact ⟨0, by simp [coord0, coord0Fun]⟩
      · refine ⟨?_, by rw [normSq_D37]; norm_num⟩
        intro i; fin_cases i
        · exact ⟨0, by simp [coord0, coord0Fun]⟩
        · exact ⟨-1, by simp [coord0, coord0Fun]⟩
        · exact ⟨0, by simp [coord0, coord0Fun]⟩
        · exact ⟨0, by simp [coord0, coord0Fun]⟩
  rw [hset, Set.ncard_pair]
  intro h
  have := congr_arg QuaternionAlgebra.imI h
  norm_num at this

lemma normRepCount_O1_two : normRepCount O1 2 = 0 := by
  unfold normRepCount
  have hset : {x : D37 | x ∈ O1 ∧ normSq x = ((2 : ℕ) : ℚ)} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, hns⟩
    obtain ⟨c0, hxeq, _⟩ := O1_normSq_le_two hx (by norm_num at hns; linarith)
    have heq : c0 ^ 2 = 2 := by
      rw [normSq_D37, hxeq] at hns
      have : ((c0 ^ 2 : ℤ) : ℚ) = (2 : ℚ) := by push_cast; simpa using hns
      exact_mod_cast this
    have h1 : -1 ≤ c0 := by nlinarith
    have h2 : c0 ≤ 1 := by nlinarith
    interval_cases c0 <;> norm_num at heq
  rw [hset, Set.ncard_empty]

/-! ### Part 5: Final disproof -/

theorem disproof :
    ¬ (∃ f : ℕ → ℕ → ℕ → ℕ,
        ∀ (p : ℕ) [Fact p.Prime] (a b : ℚ),
          IsRamifiedAtPAndInfty p a b →
          ∀ (O : Subring (QuaternionAlgebra ℚ a 0 b)),
            IsMaximalOrder O →
            ∀ n : ℕ, n.Prime →
              normRepCount O n = f p n (unitCount O)) := by
  rintro ⟨f, hf⟩
  have h37 : Fact (Nat.Prime 37) := ⟨by decide⟩
  have h0 := hf 37 (-2) (-37) isRamified_D37 O0 isMaximalOrder_O0 2 Nat.prime_two
  have h1 := hf 37 (-2) (-37) isRamified_D37 O1 isMaximalOrder_O1 2 Nat.prime_two
  rw [unitCount_O0, normRepCount_O0_two] at h0
  rw [unitCount_O1, normRepCount_O1_two] at h1
  omega

end Disproof348370

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348370.main) :=
  Disproof348370.disproof
