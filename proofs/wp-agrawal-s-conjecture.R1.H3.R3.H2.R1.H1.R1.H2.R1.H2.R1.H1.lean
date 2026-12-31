import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, n =>
    if n = 0 then 1
    else
      let half := powModAux m fuel ((b * b) % m) (n / 2)
      if n % 2 = 1 then (b * half) % m else half

private lemma powModAux_spec (m : ℕ) (hm : 1 < m) :
    ∀ fuel b n, n < 2 ^ fuel → powModAux m fuel b n = (b ^ n) % m
  | 0, b, n, hn => by
    have : n = 0 := by simp at hn; omega
    subst this; unfold powModAux; simp [Nat.mod_eq_of_lt hm]
  | fuel + 1, b, n, hn => by
    unfold powModAux
    by_cases h0 : n = 0
    · simp [h0, Nat.mod_eq_of_lt hm]
    · simp only [h0, ↓reduceIte]
      have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      have ih := powModAux_spec m hm fuel ((b * b) % m) (n / 2) hlt
      rw [ih, ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases h1 : n % 2 = 1
      · simp only [h1, ↓reduceIte]
        rw [Nat.mul_mod_mod, ← pow_succ']
        congr 2; omega
      · simp only [h1, ↓reduceIte]
        congr 2; omega

private def isOk (n : ℕ) : Bool :=
  n % 2 == 0 || n % 7 == 0 || n == 703 || n == 817 || n == 1105 ||
  powModAux n 11 7 (n - 1) != 1 ||
  ((List.range 36).all fun d => d < 2 || n < 9 * d || n % d != 0)

private lemma check_all : (List.range 618).all (fun i => isOk (619 + i)) = true := by
  decide +kernel

private lemma mem_candidates {n : ℕ} (hlo : 618 < n) (hhi : n ≤ 1236) (hnp : ¬ n.Prime)
    (hodd : Odd n) (hcop : Nat.Coprime n 7) (h9 : 9 * n.minFac ≤ n)
    (hf : 7 ^ (n - 1) ≡ 1 [MOD n]) :
    n = 703 ∨ n = 817 ∨ n = 1105 := by
  have hok : isOk n = true := by
    have := List.all_eq_true.mp check_all (n - 619) (List.mem_range.mpr (by omega))
    simpa [show 619 + (n - 619) = n by omega] using this
  unfold isOk at hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hok
  rcases hok with (((((h2 | h7) | h703) | h817) | h1105) | hpm) | hnd
  · obtain ⟨k, hk⟩ := hodd; omega
  · have : 7 ∣ n := Nat.dvd_of_mod_eq_zero h7
    have := Nat.dvd_gcd this (dvd_refl 7)
    rw [hcop.gcd_eq_one] at this; omega
  · exact Or.inl h703
  · exact Or.inr (Or.inl h817)
  · exact Or.inr (Or.inr h1105)
  · exfalso
    have heq := powModAux_spec n (by omega) 11 7 (n - 1) (by norm_num; omega)
    have hmod : 7 ^ (n - 1) % n = 1 := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < n)] using hf
    exact hpm (heq.trans hmod)
  · exfalso
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm_lt : n.minFac < 36 := by nlinarith
    rcases hnd n.minFac hm_lt with (hlt2 | hlt9) | hne
    · have := hm_prime.two_le; omega
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private lemma not_dvd_817 {k : ℕ} (hk : 0 < k) :
    ¬ ((X : (ZMod 817)[X]) ^ 7 - 1) ^ k ∣ (X - 1) ^ 817 - (X ^ 817 - 1) := by
  intro hdvd
  let φ : (ZMod 817)[X] →+* ZMod 43 :=
    Polynomial.eval₂RingHom (ZMod.castHom (by decide : 43 ∣ 817) (ZMod 43)) 4
  have hφX : φ X = 4 := Polynomial.eval₂_X _ _
  have hmap := map_dvd φ hdvd
  have h47 : (4 : ZMod 43) ^ 7 = 1 := by decide
  have hL : φ (((X : (ZMod 817)[X]) ^ 7 - 1) ^ k) = 0 := by
    rw [map_pow, map_sub, map_pow, map_one, hφX, h47, sub_self, zero_pow hk.ne']
  have hR : φ ((X - 1 : (ZMod 817)[X]) ^ 817 - (X ^ 817 - 1)) =
      (4 - 1 : ZMod 43) ^ 817 - ((4 : ZMod 43) ^ 817 - 1) := by
    rw [map_sub, map_pow, map_sub, map_one, map_sub, map_pow, map_one, hφX]
  rw [hL, hR, zero_dvd_iff] at hmap
  have h3_42 : (3 : ZMod 43) ^ 42 = 1 := by decide
  have h3_817 : (4 - 1 : ZMod 43) ^ 817 = (3 : ZMod 43) ^ 19 := by
    rw [show (4 - 1 : ZMod 43) = 3 by decide, show (817 : ℕ) = 42 * 19 + 19 by norm_num,
      pow_add, pow_mul, h3_42, one_pow, one_mul]
  have h4_817 : (4 : ZMod 43) ^ 817 = (4 : ZMod 43) ^ 5 := by
    rw [show (817 : ℕ) = 7 * 116 + 5 by norm_num, pow_add, pow_mul, h47, one_pow, one_mul]
  rw [h3_817, h4_817] at hmap
  have hne : ((3 : ZMod 43) ^ 19 - ((4 : ZMod 43) ^ 5 - 1)) ≠ 0 := by decide
  exact hne hmap

private def shiftMat : Matrix (Fin 7) (Fin 7) (ZMod 19) :=
  Matrix.of fun i j => if j = i + 1 then 1 else 0

private lemma not_dvd_703 {k : ℕ} (hk : 0 < k) :
    ¬ ((X : (ZMod 703)[X]) ^ 7 - 1) ^ k ∣ (X - 1) ^ 703 - (X ^ 703 - 1) := by
  intro hdvd
  let g : ZMod 703 →+* Matrix (Fin 7) (Fin 7) (ZMod 19) :=
    (Matrix.scalar (Fin 7)).comp (ZMod.castHom (by decide : 19 ∣ 703) (ZMod 19))
  have hcomm : ∀ r, Commute (g r) shiftMat := fun r => by
    rw [Commute, SemiconjBy]
    ext i j
    simp only [g, RingHom.comp_apply, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact mul_comm _ _
  let φ : (ZMod 703)[X] →+* Matrix (Fin 7) (Fin 7) (ZMod 19) :=
    Polynomial.eval₂RingHom' g shiftMat hcomm
  have hφX : φ X = shiftMat := Polynomial.eval₂_X g shiftMat
  have hmap := map_dvd φ hdvd
  have hS7 : shiftMat ^ 7 = 1 := by decide
  have hL : φ (((X : (ZMod 703)[X]) ^ 7 - 1) ^ k) = 0 := by
    rw [map_pow, map_sub, map_pow, map_one, hφX, hS7, sub_self, zero_pow hk.ne']
  have hR : φ ((X - 1 : (ZMod 703)[X]) ^ 703 - (X ^ 703 - 1)) =
      (shiftMat - 1) ^ 703 - (shiftMat ^ 703 - 1) := by
    rw [map_sub, map_pow, map_sub, map_one, map_sub, map_pow, map_one, hφX]
  rw [hL, hR, zero_dvd_iff] at hmap
  have h19 : (shiftMat - 1) ^ 19 = shiftMat ^ 5 - 1 := by
    have hsplit : (shiftMat - 1) ^ 19 =
        (shiftMat - 1) ^ 1 * (shiftMat - 1) ^ 2 * ((((shiftMat - 1) ^ 2) ^ 2) ^ 2) ^ 2 := by
      simp only [← pow_mul, ← pow_add]
    rw [hsplit]
    decide
  have h703_lhs : (shiftMat - 1) ^ 703 = (shiftMat ^ 5 - 1) ^ 37 := by
    rw [show (703 : ℕ) = 19 * 37 by norm_num, pow_mul, h19]
  have h703_rhs : shiftMat ^ 703 = shiftMat ^ 3 := by
    rw [show (703 : ℕ) = 7 * 100 + 3 by norm_num, pow_add, pow_mul, hS7, one_pow, one_mul]
  rw [h703_lhs, h703_rhs] at hmap
  have hne : (shiftMat ^ 5 - 1) ^ 37 - (shiftMat ^ 3 - 1) ≠ 0 := by
    have hsplit : (shiftMat ^ 5 - 1) ^ 37 =
        (shiftMat ^ 5 - 1) ^ 1 * ((shiftMat ^ 5 - 1) ^ 2) ^ 2 *
          (((((shiftMat ^ 5 - 1) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
      simp only [← pow_mul, ← pow_add]
    rw [hsplit]
    decide
  exact hne hmap

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hnp hodd hcop _ h9 _ hf _ hpoly
  rcases mem_candidates hlo hhi hnp hodd hcop h9 hf with rfl | rfl | rfl
  · exact absurd hpoly (not_dvd_703 (Nat.minFac_pos 703))
  · exact absurd hpoly (not_dvd_817 (Nat.minFac_pos 817))
  · decide
