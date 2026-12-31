import OMAReductions.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1_H2_R1
import Mathlib

/-!
Thue's lemma for `x^2 ≡ 2 (mod q)`: since `q % 8 = 7`, two is a square modulo `q`.
Pigeonhole on the `(⌊√q⌋ + 1)^2 > q` pairs `(u, v)` gives a nonzero short pair `(a, b)` with
`a ≡ x b`, so `q ∣ 2 b^2 - a^2`. The bounds force `2 b^2 - a^2 ∈ {0, q}`, and `0` is excluded by
the irrationality of `√2`.
-/

/-- `a^2 = 2 b^2` over `ℤ` forces `b = 0`. -/
private lemma b_eq_zero_of_sq_eq_two_mul_sq {a b : ℤ} (h : a ^ 2 = 2 * b ^ 2) : b = 0 := by
  by_contra hb
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  apply irrational_sqrt_two
  refine ⟨|(a : ℚ) / b|, ?_⟩
  push_cast
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hb')]
  exact_mod_cast h

theorem OMA.solution : OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R1_H2_R1.H1 := by
  intro q hq h7
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h7)
  set m := Nat.sqrt q with hm
  have hlt : q < (m + 1) * (m + 1) := Nat.lt_succ_sqrt q
  have hle : m * m ≤ q := Nat.sqrt_le q
  have hmq : m * m ≠ q := by
    intro h
    have hdvd : m ∣ q := ⟨m, h.symm⟩
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | h1
    · rw [h1] at h; exact hq.one_lt.ne' (by omega)
    · rw [h1] at h
      have := hq.one_lt
      nlinarith
  let f : Fin (m + 1) × Fin (m + 1) → ZMod q :=
    fun p => ((p.1 : ℕ) : ZMod q) - x * ((p.2 : ℕ) : ZMod q)
  have hcard : Fintype.card (ZMod q) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact hlt
  obtain ⟨p1, p2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have h11 := p1.1.isLt
  have h12 := p1.2.isLt
  have h21 := p2.1.isLt
  have h22 := p2.2.isLt
  set a : ℤ := ((p1.1 : ℕ) : ℤ) - ((p2.1 : ℕ) : ℤ) with ha
  set b : ℤ := ((p1.2 : ℕ) : ℤ) - ((p2.2 : ℕ) : ℤ) with hb
  have hab : (a : ZMod q) = x * (b : ZMod q) := by
    simp only [f] at heq
    rw [ha, hb]
    push_cast
    linear_combination heq
  have hdiv : (q : ℤ) ∣ 2 * b ^ 2 - a ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hab, hx]
    ring
  have hmq' : (m : ℤ) * m < q := by exact_mod_cast lt_of_le_of_ne hle hmq
  have ha2 : a ^ 2 < q := by
    have h1 : a ≤ m := by rw [ha]; omega
    have h2 : -(m : ℤ) ≤ a := by rw [ha]; omega
    nlinarith
  have hb2 : b ^ 2 < q := by
    have h1 : b ≤ m := by rw [hb]; omega
    have h2 : -(m : ℤ) ≤ b := by rw [hb]; omega
    nlinarith
  obtain ⟨k, hk⟩ := hdiv
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hk0 : -1 < k := by nlinarith [sq_nonneg b]
  have hk2 : k < 2 := by nlinarith [sq_nonneg a]
  have hkk : k = 0 ∨ k = 1 := by omega
  rcases hkk with rfl | rfl
  · exfalso
    have hb0 : b = 0 := b_eq_zero_of_sq_eq_two_mul_sq (a := a) (by rw [mul_zero] at hk; linarith)
    have ha0 : a = 0 := by
      have : a ^ 2 = 0 := by rw [hb0] at hk; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    apply hne
    have e1 : (p1.1 : ℕ) = p2.1 := by rw [ha] at ha0; omega
    have e2 : (p1.2 : ℕ) = p2.2 := by rw [hb] at hb0; omega
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  · have hb0 : b ≠ 0 := by
      intro h0
      rw [h0] at hk
      nlinarith [sq_nonneg a]
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at hk
      have h2b : (q : ℤ) = 2 * b ^ 2 := by linarith
      have : (q : ℤ) % 2 = 0 := by rw [h2b]; omega
      omega
    refine ⟨|a|, |b|, abs_pos.mpr ha0, abs_pos.mpr hb0, by rwa [sq_abs], by rwa [sq_abs], ?_⟩
    rw [sq_abs, sq_abs]
    linarith
