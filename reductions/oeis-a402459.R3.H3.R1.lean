import OMAReductions.R_oeis_a402459_R3

-- Reduction oeis-a402459.R3.H3.R1 of step oeis-a402459.R3.H3
-- Credit: @Magicalliuning

/-!
# Positive-carry even-length branch of OEIS A402459: residues, factorization, suffix bound, and finite range

Source: https://oeis.org/A402459 and the two-block formulation of
@mn4wdrvvbk-concorde in `oeis-a402459.R3`. This reduces the positive-carry
even-length branch `oeis-a402459.R3.H3` (total word length `2 * n`, with
`y = 3^n - u`, `0 < c`, `a + c + 1 = 2 * u`, `u^2 + b + 1 = 3^n * (c + 1)`,
and `2 * x^2 + 2 * (b + 3^n * a) + 1 = (3^n)^2`).

We prove unconditionally:
* Exact modular locks `u % 27 ∈ {7, 11, 16, 20}` (sharpening `u % 9 ∈ {2, 7}`)
  and `b % 9 = 4`, together with `3^n * (2 * c + 1) ≤ 2 * u^2 + 1`,
  `u^2 < 3^n * (c + 1)`, and `100 * c < 3^n`.
* Complement non-vanishing: every base-3 digit of `u^2` below position `n` is
  nonzero (`∀ j < n, u^2 / 3^j % 3 ≠ 0`), and the odd-power suffix bound
  `∀ j, 2 * j + 1 ≤ n → 3^(2 * j + 1) ≤ ((2 * u - 1) % 3^(2 * j + 1) + 1)^2 + 2`
  extends verbatim from `R3.H2` to all positive-carry witnesses in `R3.H3`.
* Repunit factorization `2 * d * e + 1 = (3^n)^2` (`d = 3^n - u - x`,
  `e = 3^n - u + x`, `6 ∣ (e - d)`, `292 * 3^n < 1000 * d < 344 * 3^n`,
  `1456 * 3^n < 1000 * e < 1708 * 3^n`) and product split `d = p * q` with
  `p ∣ 3^n - 1`, `q ∣ 3^n + 1`, `p^2 < 2 * 3^n * u`, `q^2 < 2 * 3^n * u`,
  `3^n < 24 * p^2 * u`, and `3^n < 24 * q^2 * u`.
* Kernel-checked finite-range elimination of all `n ≤ 17` (word length
  `L = 2 * n ≤ 34`, proving `18 ≤ n`) via 4 shared depth-15 3-adic
  square-lifting trees rooted at `u % 27 ∈ {7, 11, 16, 20}` and 8 exact
  quadratic-residue filters on `2 * x^2`.

We then split `R3.H3` by the parity of the half-length `n` into `H1` (`n = 2 * k`,
`18 ≤ n`, where `8 ∣ d * e`) and `H2` (`n = 2 * k + 1`, `19 ≤ n`, where `4 ∣ d * e`).
Both `H1` and `H2` remain open.
-/

namespace OMA.R_oeis_a402459_R3_H3_R1

/-! ### Modular residues, complement non-vanishing, and suffix bound -/

private lemma complement {x y m : ℕ} (hm : 0 < m) (hd : m ∣ x + y + 1) :
    x % m + y % m + 1 = m := by
  have h : m ∣ x % m + y % m + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    exact Eq.trans (((Nat.mod_modEq x m).add (Nat.mod_modEq y m)).add_right 1)
      (Nat.mod_eq_zero_of_dvd hd)
  have ha := Nat.mod_lt x hm
  have hb := Nat.mod_lt y hm
  obtain ⟨k, hk⟩ := h
  rcases k with _ | _ | k
  · simp at hk
  · simpa using hk
  · rw [Nat.mul_succ, Nat.mul_succ] at hk
    omega

private lemma u_sq_no_zero {n u b c : ℕ}
    (heq : u ^ 2 + b + 1 = 3 ^ n * (c + 1))
    (hb : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) :
    ∀ j < n, u ^ 2 / 3 ^ j % 3 ≠ 0 := by
  intro j hj
  let d := 3 ^ j
  let e := 3 * d
  have he_eq : e = 3 ^ (j + 1) := (pow_succ' 3 j).symm
  have hdvd : e ∣ u ^ 2 + b + 1 := by
    rw [he_eq, heq]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _
  have hcomp := complement (by dsimp [e, d]; positivity) hdvd
  have hb_div : b % e / d = b / d % 3 := by
    dsimp only [e]; rw [mul_comm 3 d, Nat.mod_mul_right_div_self]
  have hb_lt : b % e < 2 * d := by
    have h1 : b % e / d < 2 := by rw [hb_div]; have := hb j; dsimp only [d]; omega
    exact (Nat.div_lt_iff_lt_mul (by dsimp [d]; positivity)).mp h1
  have hu_ge : d ≤ u ^ 2 % e := by dsimp only [e] at hcomp hb_lt ⊢; omega
  have hu_div : u ^ 2 % e / d = u ^ 2 / d % 3 := by
    dsimp only [e]; rw [mul_comm 3 d, Nat.mod_mul_right_div_self]
  have hge1 : 1 ≤ u ^ 2 % e / d := (Nat.le_div_iff_mul_le (by dsimp [d]; positivity)).mpr (by omega)
  rw [hu_div] at hge1
  dsimp only [d] at hge1
  omega

private lemma residue_mod27 {n u b c x : ℕ}
    (hn : 2 ≤ n) (h10 : 10 * u < 3 ^ n) (h3x : 3 ∣ x)
    (hc : 0 < c) (heq : u ^ 2 + b + 1 = 3 ^ n * (c + 1)) (hb2 : 2 * b < 3 ^ n)
    (hb_dig : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1)
    (hx : 2 * x ^ 2 + 4 * u * 3 ^ n = (3 ^ n) ^ 2 + 2 * u ^ 2 + 1) :
    (u % 27 = 7 ∨ u % 27 = 11 ∨ u % 27 = 16 ∨ u % 27 = 20) ∧ b % 9 = 4 ∧
      3 ^ n * (2 * c + 1) ≤ 2 * u ^ 2 + 1 ∧ u ^ 2 < 3 ^ n * (c + 1) ∧
      100 * c < 3 ^ n ∧ 5 ≤ n := by
  have h9T : 9 ∣ 3 ^ n := by
    have := Nat.pow_dvd_pow 3 hn
    simpa using this
  have h9x : 9 ∣ 2 * x ^ 2 := by
    obtain ⟨q, rfl⟩ := h3x
    exact ⟨2 * q ^ 2, by ring⟩
  have h9_lhs : 9 ∣ 2 * x ^ 2 + 4 * u * 3 ^ n :=
    dvd_add h9x (dvd_mul_of_dvd_right h9T _)
  have h9_T2 : 9 ∣ (3 ^ n) ^ 2 := by
    rw [sq]; exact dvd_mul_of_dvd_left h9T _
  have h9_u : 9 ∣ 2 * u ^ 2 + 1 := by
    have hsum : 9 ∣ (3 ^ n) ^ 2 + (2 * u ^ 2 + 1) := by
      have : (3 ^ n) ^ 2 + (2 * u ^ 2 + 1) = 2 * x ^ 2 + 4 * u * 3 ^ n := by omega
      rw [this]; exact h9_lhs
    exact (Nat.dvd_add_right h9_T2).mp hsum
  have hu9 : u % 9 = 2 ∨ u % 9 = 7 := by
    have hmod : (2 * (u % 9) ^ 2 + 1) % 9 = 0 := by
      have h0 : (2 * u ^ 2 + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9_u
      rw [Nat.add_mod, Nat.mul_mod 2 (u ^ 2), Nat.pow_mod u 2 9, ← Nat.mul_mod, ← Nat.add_mod] at h0
      exact h0
    have hchk : ∀ r ∈ List.range 9, (2 * r ^ 2 + 1) % 9 = 0 → r = 2 ∨ r = 7 := by decide
    exact hchk (u % 9) (List.mem_range.mpr (Nat.mod_lt u (by decide))) hmod
  have hb9 : b % 9 = 4 := by
    have h9_sum : 9 ∣ u ^ 2 + b + 1 := by
      rw [heq]; exact dvd_mul_of_dvd_left h9T _
    have h0 : (u ^ 2 % 9 + b % 9 + 1) % 9 = 0 := by
      have h1 : (u ^ 2 + b + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9_sum
      omega
    have hu2_9 : u ^ 2 % 9 = 4 := by
      rw [Nat.pow_mod]
      rcases hu9 with h | h <;> rw [h]
    rw [hu2_9] at h0
    omega
  have hlo : 3 ^ n * (2 * c + 1) ≤ 2 * u ^ 2 + 1 := by
    have h2 : 2 * u ^ 2 + 2 * b + 2 = 2 * (3 ^ n * (c + 1)) := by linarith only [heq]
    have hmul : 2 * (3 ^ n * (c + 1)) = 3 ^ n * (2 * c + 1) + 3 ^ n := by ring
    linarith only [h2, hmul, hb2]
  have hhi : u ^ 2 < 3 ^ n * (c + 1) := by omega
  have hn5 : 5 ≤ n := by
    by_contra hlt
    have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · have : u = 0 := by omega
      subst this; nlinarith only [hlo, hc]
    · have : u ≤ 2 := by omega
      have : 2 * u ^ 2 + 1 ≤ 9 := by nlinarith only [this]
      nlinarith only [hlo, hc, this]
    · have : u ≤ 8 := by omega
      have : 2 * u ^ 2 + 1 ≤ 129 := by nlinarith only [this]
      nlinarith only [hlo, hc, this]
  have h100c : 100 * c + 50 < 3 ^ n := by
    have hT243 : 243 ≤ 3 ^ n := by
      calc 243 = 3 ^ 5 := by decide
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn5
    have h50 : 100 * u ^ 2 + 50 < (3 ^ n) ^ 2 := by
      have hsq2 : 100 * u ^ 2 ≤ (3 ^ n - 1) ^ 2 := by
        have : 10 * u ≤ 3 ^ n - 1 := by omega
        calc 100 * u ^ 2 = (10 * u) ^ 2 := by ring
          _ ≤ (3 ^ n - 1) ^ 2 := Nat.pow_le_pow_left this 2
      have hexp : (3 ^ n - 1) ^ 2 + 2 * 3 ^ n = (3 ^ n) ^ 2 + 1 := by
        zify [show 1 ≤ 3 ^ n by omega]; ring
      nlinarith only [hsq2, hexp, hT243]
    have h3 : 3 ^ n * (50 * (2 * c + 1)) < 3 ^ n * 3 ^ n := by nlinarith only [h50, hlo]
    have h4 := Nat.lt_of_mul_lt_mul_left h3
    omega
  have hu27 : u % 27 = 7 ∨ u % 27 = 11 ∨ u % 27 = 16 ∨ u % 27 = 20 := by
    have hnz : u ^ 2 / 9 % 3 ≠ 0 := by
      have := u_sq_no_zero heq hb_dig 2 (by omega)
      simpa using this
    have hmod27 : (u % 27) ^ 2 % 27 / 9 ≠ 0 := by
      have h1 : (u % 27) ^ 2 % 27 = u ^ 2 % 27 := (Nat.pow_mod u 2 27).symm
      rw [h1, show (27 : ℕ) = 9 * 3 by decide, Nat.mod_mul_right_div_self]
      exact hnz
    have hmod9 : u % 27 % 9 = u % 9 := Nat.mod_mod_of_dvd u (by decide)
    have hchk : ∀ r ∈ List.range 27, (r % 9 = 2 ∨ r % 9 = 7) → r ^ 2 % 27 / 9 ≠ 0 →
        r = 7 ∨ r = 11 ∨ r = 16 ∨ r = 20 := by decide
    exact hchk (u % 27) (List.mem_range.mpr (Nat.mod_lt u (by decide))) (hmod9 ▸ hu9) hmod27
  exact ⟨hu27, hb9, hlo, hhi, by omega, hn5⟩

private lemma leading_bound {B : ℕ} (hb : ∀ i : ℕ, B / 3 ^ i % 3 ≤ 1) (k : ℕ) :
    2 * (B % 3 ^ k) < 3 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [pow_succ']
    have hd : B % (3 * 3 ^ k) / 3 ^ k = B / 3 ^ k % 3 := by
      rw [mul_comm 3 (3 ^ k), Nat.mod_mul_right_div_self]
    have hlt2 : B % (3 * 3 ^ k) / 3 ^ k ≤ 1 := by rw [hd]; exact hb k
    have hmod : B % (3 * 3 ^ k) % 3 ^ k = B % 3 ^ k :=
      Nat.mod_mod_of_dvd B (dvd_mul_left (3 ^ k) 3)
    have hdiv := Nat.div_add_mod (B % (3 * 3 ^ k)) (3 ^ k)
    rw [hmod] at hdiv
    have hmul : 3 ^ k * (B % (3 * 3 ^ k) / 3 ^ k) ≤ 3 ^ k := by
      simpa using Nat.mul_le_mul_left (3 ^ k) hlt2
    linarith only [ih, hdiv, hmul]

private lemma suffix_core {q r s : ℕ} (hq : q % 4 = 3) (hr : r < q)
    (hr' : q ≤ 2 * r + 1) (he : 4 * r ≡ s ^ 2 [MOD q]) : q ≤ s ^ 2 + 2 := by
  by_contra hlt
  have hs : s ^ 2 + 2 < q := by omega
  have hx : 4 * r % q = s ^ 2 := Eq.trans he (Nat.mod_eq_of_lt (by omega))
  have hy := Nat.mod_add_div (4 * r) q
  rw [hx] at hy
  have hq_lt : 4 * r / q < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hz : s ^ 2 % 4 = 0 ∨ s ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have h4 : ∀ t ∈ List.range 4, t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by decide
    exact h4 (s % 4) (List.mem_range.mpr (Nat.mod_lt s (by decide)))
  interval_cases (4 * r / q) <;> omega

private lemma suffix_h3 {n u b c : ℕ} (hu : 0 < u)
    (heq : u ^ 2 + b + 1 = 3 ^ n * (c + 1))
    (hb : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1)
    (j : ℕ) (hj : 2 * j + 1 ≤ n) :
    3 ^ (2 * j + 1) ≤ ((2 * u - 1) % 3 ^ (2 * j + 1) + 1) ^ 2 + 2 := by
  let q := 3 ^ (2 * j + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq4 : q % 4 = 3 := by
    have h : 3 ^ 2 ≡ 1 [MOD 4] := by decide
    have hv := (h.pow j).mul_left 3
    rw [one_pow, mul_one, ← pow_mul, ← pow_succ'] at hv
    exact hv
  have hd : q ∣ u ^ 2 + b + 1 := by
    rw [heq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hj) _
  have hcomp := complement hq hd
  have hb_bd : 2 * (b % q) < q := leading_bound hb (2 * j + 1)
  apply suffix_core (r := u ^ 2 % q) hq4 (Nat.mod_lt _ hq) (by omega)
  have hv := (Nat.mod_modEq (2 * u - 1) q).add_right 1
  rw [show 2 * u - 1 + 1 = 2 * u by omega] at hv
  apply (Nat.ModEq.mul_left 4 (Nat.mod_modEq (u ^ 2) q)).trans
  rw [show 4 * u ^ 2 = (2 * u) ^ 2 by ring]
  exact (hv.pow 2).symm

/-! ### Even-length repunit factorization and product divisor split -/

private lemma even_window {n u x : ℕ}
    (hn : 5 ≤ n) (hu : 0 < u) (h10 : 10 * u < 3 ^ n) (h3x : 3 ∣ x)
    (hx : 2 * x ^ 2 + 4 * u * 3 ^ n = (3 ^ n) ^ 2 + 2 * u ^ 2 + 1) :
    ∃ d e : ℕ,
      2 * d * e + 1 = (3 ^ n) ^ 2 ∧
      2 * d ^ 2 + (3 ^ n) ^ 2 + 4 * u * d = 4 * 3 ^ n * d + 1 ∧
      e = d + 2 * x ∧ d + e + 2 * u = 2 * 3 ^ n ∧
      (e - d) % 6 = 0 ∧
      292 * 3 ^ n < 1000 * d ∧ 1000 * d < 344 * 3 ^ n ∧
      1456 * 3 ^ n < 1000 * e ∧ 1000 * e < 1708 * 3 ^ n := by
  let T := 3 ^ n
  have hT_ge : 243 ≤ T := by
    dsimp [T]
    calc 243 = 3 ^ 5 := by decide
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h10u : 10 * u < T := h10
  have hx_eq : 2 * x ^ 2 + 4 * u * T = T ^ 2 + 2 * u ^ 2 + 1 := hx
  have hx_hi : 1000 * x + 1000 * u < 708 * T := by
    by_contra hge
    have hle : 708 * T - 1000 * u ≤ 1000 * x := by omega
    have hsq : (708 * T - 1000 * u) ^ 2 ≤ (1000 * x) ^ 2 := Nat.pow_le_pow_left hle 2
    have hexp : (708 * T - 1000 * u) ^ 2 + 2 * 708 * T * (1000 * u) =
        (708 * T) ^ 2 + (1000 * u) ^ 2 := by
      zify [show 1000 * u ≤ 708 * T by omega]; ring
    nlinarith only [hx_eq, hsq, hexp, hT_ge]
  have hx_lo : 656 * T < 1000 * x + 1000 * u := by
    by_contra hle
    have hle' : 1000 * x ≤ 656 * T - 1000 * u := by omega
    have hsq : (1000 * x) ^ 2 ≤ (656 * T - 1000 * u) ^ 2 := Nat.pow_le_pow_left hle' 2
    have hexp : (656 * T - 1000 * u) ^ 2 + 2 * 656 * T * (1000 * u) =
        (656 * T) ^ 2 + (1000 * u) ^ 2 := by
      zify [show 1000 * u ≤ 656 * T by omega]; ring
    have h10uT : 10 * u * T < T * T := Nat.mul_lt_mul_of_pos_right h10u (by omega)
    nlinarith only [hx_eq, hsq, hexp, h10uT, hT_ge]
  let d := T - u - x
  have hd_eq : T = d + u + x := by dsimp [d]; omega
  let e := d + 2 * x
  have hfac : 2 * d * e + 1 = T ^ 2 := by
    dsimp [e]; rw [hd_eq] at hx_eq ⊢; nlinarith only [hx_eq]
  have hquad : 2 * d ^ 2 + T ^ 2 + 4 * u * d = 4 * T * d + 1 := by
    rw [hd_eq] at hx_eq ⊢; nlinarith only [hx_eq]
  have hsum : d + e + 2 * u = 2 * T := by dsimp [e]; omega
  have hmod6 : (e - d) % 6 = 0 := by
    obtain ⟨q, rfl⟩ := h3x
    have : e - d = 6 * q := by dsimp [e]; omega
    omega
  refine ⟨d, e, hfac, hquad, rfl, hsum, hmod6, by omega, by omega, by omega, by omega⟩

private lemma split_product {T d e u : ℕ}
    (hu : 4 ≤ u) (hT : 243 ≤ T) (hd_lo : 292 * T < 1000 * d) (hd_hi : 1000 * d < 344 * T)
    (he : 2 * d * e + 1 = T ^ 2) (hquad : 2 * d ^ 2 + T ^ 2 + 4 * u * d = 4 * T * d + 1) :
    ∃ p q : ℕ, p * q = d ∧ p ∣ T - 1 ∧ q ∣ T + 1 ∧
      p ^ 2 < 2 * T * u ∧ q ^ 2 < 2 * T * u ∧
      T < 24 * p ^ 2 * u ∧ T < 24 * q ^ 2 * u := by
  have hT1 : T - 1 + 1 = T := by omega
  have hdv : d ∣ (T - 1) * (T + 1) := by
    refine ⟨2 * e, ?_⟩
    have h := congrArg (fun z => z * (T + 1)) hT1
    nlinarith only [h, he]
  obtain ⟨p, q, hp, hq, hpq⟩ := Nat.dvd_mul.mp hdv
  subst hpq
  have factor_est : ∀ g m : ℕ, (m + 1 = T ∨ m = T + 1) → g ∣ p * q → g ∣ m →
      g ^ 2 < 2 * T * u := by
    intro g m hm hgd hgm
    have hdu_lo : 292 * T * u < 1000 * (p * q) * u :=
      Nat.mul_lt_mul_of_pos_right hd_lo (by omega)
    have hdu_hi : 1000 * (p * q) * u < 344 * T * u :=
      Nat.mul_lt_mul_of_pos_right hd_hi (by omega)
    have hTu : 4 * T ≤ T * u := by nlinarith only [hu, hT]
    have hbounds : 2 * (p * q) ^ 2 + m ^ 2 < 4 * m * (p * q) ∧
        4 * m * (p * q) < 2 * (p * q) ^ 2 + m ^ 2 + 2 * T * u := by
      rcases hm with rfl | rfl
      · constructor <;> nlinarith only [hquad, hd_lo, hd_hi, hdu_lo, hdu_hi, hTu, hT]
      · constructor <;> nlinarith only [hquad, hd_lo, hd_hi, hdu_lo, hdu_hi, hTu, hT]
    have hdiv : g ^ 2 ∣ 4 * m * (p * q) - (2 * (p * q) ^ 2 + m ^ 2) := by
      apply Nat.dvd_sub
      · rw [mul_assoc, sq]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hgm hgd) 4
      · exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgd 2) 2) (pow_dvd_pow_of_dvd hgm 2)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hbounds.1) hdiv
    omega
  have hp_hi : p ^ 2 < 2 * T * u := factor_est p (T - 1) (Or.inl hT1) (dvd_mul_right p q) hp
  have hq_hi : q ^ 2 < 2 * T * u := factor_est q (T + 1) (Or.inr rfl) (dvd_mul_left q p) hq
  have lower_est : ∀ a b : ℕ, 292 * T < 1000 * (a * b) → b ^ 2 < 2 * T * u →
      T < 24 * a ^ 2 * u := by
    intro a b hab hb
    have hsq : (292 * T) ^ 2 < (1000 * (a * b)) ^ 2 := Nat.pow_lt_pow_left hab (by decide)
    have h1 : 1000000 * a ^ 2 * b ^ 2 < 1000000 * a ^ 2 * (2 * T * u) := by
      have ha_pos : 0 < a := by
        by_contra h0; have : a = 0 := by omega
        rw [this, zero_mul] at hab; omega
      exact Nat.mul_lt_mul_of_pos_left hb (by positivity)
    nlinarith only [hsq, h1, hT]
  exact ⟨p, q, rfl, hp, hq, hp_hi, hq_hi, lower_est p q hd_lo hq_hi,
    lower_est q p (by rw [mul_comm q p]; exact hd_lo) hp_hi⟩

/-! ### Four-root depth-15 kernel elimination of all `n ≤ 17` (`18 ≤ n`, `L = 2 * n ≥ 36`) -/

private lemma mod_2sq_eq (x m : ℕ) : (2 * x ^ 2) % m = (2 * (x % m) ^ 2) % m := by
  rw [Nat.mul_mod 2 (x ^ 2), Nat.pow_mod x 2 m, ← Nat.mul_mod]

private lemma ok2_mod5 (x : ℕ) :
    let r := (2 * x ^ 2) % 5
    (Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 3) = true := by
  dsimp only; rw [mod_2sq_eq]
  have h : ∀ k ∈ List.range 5,
      let r := (2 * k ^ 2) % 5
      (Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 3) = true := by decide
  exact h _ (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok2_mod7 (x : ℕ) :
    let r := (2 * x ^ 2) % 7
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 4) = true := by
  dsimp only; rw [mod_2sq_eq]
  have h : ∀ k ∈ List.range 7,
      let r := (2 * k ^ 2) % 7
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 4) = true := by decide
  exact h _ (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok2_mod11 (x : ℕ) :
    let r := (2 * x ^ 2) % 11
    (Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 6 || Nat.beq r 7 || Nat.beq r 8 || Nat.beq r 10) = true := by
  dsimp only; rw [mod_2sq_eq]
  have h : ∀ k ∈ List.range 11,
      let r := (2 * k ^ 2) % 11
      (Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 6 || Nat.beq r 7 || Nat.beq r 8 || Nat.beq r 10) = true := by decide
  exact h _ (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok2_mod13 (x : ℕ) :
    let r := (2 * x ^ 2) % 13
    (Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 5 || Nat.beq r 6 || Nat.beq r 7 || Nat.beq r 8 || Nat.beq r 11) = true := by
  dsimp only; rw [mod_2sq_eq]
  have h : ∀ k ∈ List.range 13,
      let r := (2 * k ^ 2) % 13
      (Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 5 || Nat.beq r 6 || Nat.beq r 7 || Nat.beq r 8 || Nat.beq r 11) = true := by decide
  exact h _ (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok2_mod16 (x : ℕ) :
    let r := (2 * x ^ 2) % 16
    (Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 8) = true := by
  dsimp only; rw [mod_2sq_eq]
  have h : ∀ k ∈ List.range 16,
      let r := (2 * k ^ 2) % 16
      (Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 8) = true := by decide
  exact h _ (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok2_mod17 (x : ℕ) :
    let r := (2 * x ^ 2) % 17
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 4 || Nat.beq r 8 ||
     Nat.beq r 9 || Nat.beq r 13 || Nat.beq r 15 || Nat.beq r 16) = true := by
  dsimp only; rw [mod_2sq_eq]
  have h : ∀ k ∈ List.range 17,
      let r := (2 * k ^ 2) % 17
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 4 || Nat.beq r 8 ||
       Nat.beq r 9 || Nat.beq r 13 || Nat.beq r 15 || Nat.beq r 16) = true := by decide
  exact h _ (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok2_mod19 (x : ℕ) :
    let r := (2 * x ^ 2) % 19
    (Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 3 || Nat.beq r 8 || Nat.beq r 10 ||
     Nat.beq r 12 || Nat.beq r 13 || Nat.beq r 14 || Nat.beq r 15 || Nat.beq r 18) = true := by
  dsimp only; rw [mod_2sq_eq]
  have h : ∀ k ∈ List.range 19,
      let r := (2 * k ^ 2) % 19
      (Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 3 || Nat.beq r 8 || Nat.beq r 10 ||
       Nat.beq r 12 || Nat.beq r 13 || Nat.beq r 14 || Nat.beq r 15 || Nat.beq r 18) = true := by decide
  exact h _ (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma ok2_mod23 (x : ℕ) :
    let r := (2 * x ^ 2) % 23
    (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 3 || Nat.beq r 4 || Nat.beq r 6 ||
     Nat.beq r 8 || Nat.beq r 9 || Nat.beq r 12 || Nat.beq r 13 || Nat.beq r 16 || Nat.beq r 18) = true := by
  dsimp only; rw [mod_2sq_eq]
  have h : ∀ k ∈ List.range 23,
      let r := (2 * k ^ 2) % 23
      (Nat.beq r 0 || Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 3 || Nat.beq r 4 || Nat.beq r 6 ||
       Nat.beq r 8 || Nat.beq r 9 || Nat.beq r 12 || Nat.beq r 13 || Nat.beq r 16 || Nat.beq r 18) = true := by decide
  exact h _ (List.mem_range.mpr (Nat.mod_lt x (by decide)))

private lemma child_mod (u d : ℕ) (hd : 0 < d) :
    u % (3 * d) = u % d ∨ u % (3 * d) = u % d + d ∨ u % (3 * d) = u % d + 2 * d := by
  have hdiv := Nat.div_add_mod (u % (3 * d)) d
  have hmod : u % (3 * d) % d = u % d := Nat.mod_mod_of_dvd u (dvd_mul_left d 3)
  have hq : u % (3 * d) / d < 3 :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact Nat.mod_lt u (by positivity))
  rw [hmod] at hdiv
  have h3 : ∀ t < 3, t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases h3 _ hq with h | h | h <;> rw [h] at hdiv <;> omega

private lemma tree_root_sound {depth n u a b c x r0 : ℕ}
    (hn7 : 7 ≤ n) (hn_hi : n ≤ depth + 7)
    (h10 : 10 * u < 3 ^ n) (hc : 0 < c) (ha_eq : a + c + 1 = 2 * u)
    (heq : u ^ 2 + b + 1 = 3 ^ n * (c + 1)) (ha2 : 2 * a < 3 ^ n) (hb2 : 2 * b < 3 ^ n)
    (ha_dig : ∀ i : ℕ, a / 3 ^ i % 3 ≤ 1) (hb_dig : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1)
    (hx : 2 * x ^ 2 + 4 * u * 3 ^ n = (3 ^ n) ^ 2 + 2 * u ^ 2 + 1)
    (hr0 : u % 243 = r0)
    (F : ℕ → ℕ → Bool)
    (hF : F = fun d0 r =>
      let has2 : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
          (fun _ g z => !Nat.beq z 0 && (Nat.beq (z % 3) 2 || g (z / 3)))
      let okX2 : ℕ → Bool := fun z =>
        let r5 := z % 5
        let r7 := z % 7
        let r11 := z % 11
        let r13 := z % 13
        let r16 := z % 16
        let r17 := z % 17
        let r19 := z % 19
        let r23 := z % 23
        (Nat.beq r5 0 || Nat.beq r5 2 || Nat.beq r5 3) &&
        (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
        (Nat.beq r11 0 || Nat.beq r11 2 || Nat.beq r11 6 || Nat.beq r11 7 ||
         Nat.beq r11 8 || Nat.beq r11 10) &&
        (Nat.beq r13 0 || Nat.beq r13 2 || Nat.beq r13 5 || Nat.beq r13 6 ||
         Nat.beq r13 7 || Nat.beq r13 8 || Nat.beq r13 11) &&
        (Nat.beq r16 0 || Nat.beq r16 2 || Nat.beq r16 8) &&
        (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
         Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
         Nat.beq r17 16) &&
        (Nat.beq r19 0 || Nat.beq r19 2 || Nat.beq r19 3 || Nat.beq r19 8 ||
         Nat.beq r19 10 || Nat.beq r19 12 || Nat.beq r19 13 || Nat.beq r19 14 ||
         Nat.beq r19 15 || Nat.beq r19 18) &&
        (Nat.beq r23 0 || Nat.beq r23 1 || Nat.beq r23 2 || Nat.beq r23 3 ||
         Nat.beq r23 4 || Nat.beq r23 6 || Nat.beq r23 8 || Nat.beq r23 9 ||
         Nat.beq r23 12 || Nat.beq r23 13 || Nat.beq r23 16 || Nat.beq r23 18)
      let checkNode : ℕ → ℕ → Bool := fun e z =>
        let T := 9 * e
        let u2 := z * z
        Nat.ble T (10 * z) || Nat.blt u2 T ||
        Nat.beq (u2 / e % 3) 0 || Nat.beq (u2 / (3 * e) % 3) 0 ||
        (let c' := u2 / T
         let b' := T - 1 - u2 % T
         Nat.ble T (2 * b') || Nat.blt (2 * z) (c' + 1) ||
         (let a' := 2 * z - c' - 1
          Nat.ble T (2 * a') || has2 18 a' ||
          !okX2 (T * T + 2 * u2 + 1 - 4 * z * T)))
      let walk : ℕ → ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ g d s =>
            let e := 3 * d
            let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkNode e z && g e z)
            br s && br (s + d) && br (s + 2 * d))
      checkNode 243 r && walk d0 243 r)
    (hpass : F depth r0 = true) : False := by
  subst hF
  let has2 : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g z => !Nat.beq z 0 && (Nat.beq (z % 3) 2 || g (z / 3)))
  have hhas2_false : ∀ k z, (∀ i, z / 3 ^ i % 3 ≤ 1) → has2 k z = false := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro z hz
      change (!Nat.beq z 0 && (Nat.beq (z % 3) 2 || has2 k (z / 3))) = false
      have h0 : z % 3 ≤ 1 := by simpa using hz 0
      have hneq2 : Nat.beq (z % 3) 2 = false := by
        apply Bool.eq_false_iff.mpr; intro h; rw [Nat.beq_eq] at h; omega
      have hup : ∀ i, (z / 3) / 3 ^ i % 3 ≤ 1 := by
        intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hz (i + 1)
      rw [hneq2, ih (z / 3) hup]; simp
  let okX2 : ℕ → Bool := fun z =>
    let r5 := z % 5
    let r7 := z % 7
    let r11 := z % 11
    let r13 := z % 13
    let r16 := z % 16
    let r17 := z % 17
    let r19 := z % 19
    let r23 := z % 23
    (Nat.beq r5 0 || Nat.beq r5 2 || Nat.beq r5 3) &&
    (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
    (Nat.beq r11 0 || Nat.beq r11 2 || Nat.beq r11 6 || Nat.beq r11 7 ||
     Nat.beq r11 8 || Nat.beq r11 10) &&
    (Nat.beq r13 0 || Nat.beq r13 2 || Nat.beq r13 5 || Nat.beq r13 6 ||
     Nat.beq r13 7 || Nat.beq r13 8 || Nat.beq r13 11) &&
    (Nat.beq r16 0 || Nat.beq r16 2 || Nat.beq r16 8) &&
    (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
     Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
     Nat.beq r17 16) &&
    (Nat.beq r19 0 || Nat.beq r19 2 || Nat.beq r19 3 || Nat.beq r19 8 ||
     Nat.beq r19 10 || Nat.beq r19 12 || Nat.beq r19 13 || Nat.beq r19 14 ||
     Nat.beq r19 15 || Nat.beq r19 18) &&
    (Nat.beq r23 0 || Nat.beq r23 1 || Nat.beq r23 2 || Nat.beq r23 3 ||
     Nat.beq r23 4 || Nat.beq r23 6 || Nat.beq r23 8 || Nat.beq r23 9 ||
     Nat.beq r23 12 || Nat.beq r23 13 || Nat.beq r23 16 || Nat.beq r23 18)
  have hokX2 : okX2 (2 * x ^ 2) = true := by
    dsimp only [okX2]
    rw [ok2_mod5 x, ok2_mod7 x, ok2_mod11 x, ok2_mod13 x, ok2_mod16 x,
      ok2_mod17 x, ok2_mod19 x, ok2_mod23 x]
    rfl
  let checkNode : ℕ → ℕ → Bool := fun e z =>
    let T := 9 * e
    let u2 := z * z
    Nat.ble T (10 * z) || Nat.blt u2 T ||
    Nat.beq (u2 / e % 3) 0 || Nat.beq (u2 / (3 * e) % 3) 0 ||
    (let c' := u2 / T
     let b' := T - 1 - u2 % T
     Nat.ble T (2 * b') || Nat.blt (2 * z) (c' + 1) ||
     (let a' := 2 * z - c' - 1
      Nat.ble T (2 * a') || has2 18 a' ||
      !okX2 (T * T + 2 * u2 + 1 - 4 * z * T)))
  have hno0 := u_sq_no_zero heq hb_dig
  have hT_eq : 9 * 3 ^ (n - 2) = 3 ^ n := by
    have : (9 : ℕ) = 3 ^ 2 := by decide
    rw [this, ← pow_add, show 2 + (n - 2) = n by omega]
  have h3e_eq : 3 * 3 ^ (n - 2) = 3 ^ (n - 1) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have hcheck_false : checkNode (3 ^ (n - 2)) u = false := by
    dsimp only [checkNode]
    rw [hT_eq, h3e_eq, show u * u = u ^ 2 by ring]
    have h1 : Nat.ble (3 ^ n) (10 * u) = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.ble_eq] at h; omega
    have h2 : Nat.blt (u ^ 2) (3 ^ n) = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.blt_eq] at h
      have hc2 : 2 ≤ c + 1 := by omega
      have hge : 2 * 3 ^ n ≤ 3 ^ n * (c + 1) := by nlinarith only [hc2, show 0 < 3 ^ n by positivity]
      omega
    have h3 : Nat.beq (u ^ 2 / 3 ^ (n - 2) % 3) 0 = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.beq_eq] at h
      exact hno0 (n - 2) (by omega) h
    have h4 : Nat.beq (u ^ 2 / 3 ^ (n - 1) % 3) 0 = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.beq_eq] at h
      exact hno0 (n - 1) (by omega) h
    have hdiv_c : u ^ 2 / 3 ^ n = c := by
      have hrem : u ^ 2 = (3 ^ n - 1 - b) + 3 ^ n * c := by
        have : 3 ^ n * (c + 1) = 3 ^ n * c + 3 ^ n := by ring
        omega
      rw [hrem, Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ n),
        Nat.div_eq_of_lt (by omega : 3 ^ n - 1 - b < 3 ^ n), zero_add]
    have hmod_b : 3 ^ n - 1 - u ^ 2 % 3 ^ n = b := by
      have hcomp := complement (by positivity : 0 < 3 ^ n) ⟨c + 1, by rw [heq]⟩
      have hb_mod : b % 3 ^ n = b := Nat.mod_eq_of_lt (by omega)
      omega
    have h5 : Nat.ble (3 ^ n) (2 * b) = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.ble_eq] at h; omega
    have h6 : Nat.blt (2 * u) (c + 1) = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.blt_eq] at h; omega
    have ha_sub : 2 * u - c - 1 = a := by omega
    have h7 : Nat.ble (3 ^ n) (2 * a) = false := by
      apply Bool.eq_false_iff.mpr; intro h; rw [Nat.ble_eq] at h; omega
    have h8 : has2 18 a = false := hhas2_false 18 a ha_dig
    have h9 : 3 ^ n * 3 ^ n + 2 * u ^ 2 + 1 - 4 * u * 3 ^ n = 2 * x ^ 2 := by
      have hsq : 3 ^ n * 3 ^ n = (3 ^ n) ^ 2 := (sq (3 ^ n)).symm
      rw [hsq]
      omega
    rw [h1, h2, h3, h4, hdiv_c, hmod_b, h5, h6, ha_sub, h7, h8, h9, hokX2]
    rfl
  let walk : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
      (fun _ g d s =>
        let e := 3 * d
        let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkNode e z && g e z)
        br s && br (s + d) && br (s + 2 * d))
  have hwalk : ∀ steps j, j < n - 2 → n - 2 ≤ j + steps →
      walk steps (3 ^ j) (u % 3 ^ j) = true → checkNode (3 ^ (n - 2)) u = true := by
    intro steps
    induction steps with
    | zero => intro j hj hle _; omega
    | succ steps ih =>
      intro j hj hle hw
      let d := 3 ^ j
      let e := 3 * d
      let s := u % e
      change ((Nat.beq ((u % d) * (u % d) / d % 3) 0 || (checkNode e (u % d) && walk steps e (u % d))) &&
              (Nat.beq ((u % d + d) * (u % d + d) / d % 3) 0 ||
                (checkNode e (u % d + d) && walk steps e (u % d + d))) &&
              (Nat.beq ((u % d + 2 * d) * (u % d + 2 * d) / d % 3) 0 ||
                (checkNode e (u % d + 2 * d) && walk steps e (u % d + 2 * d)))) = true at hw
      rw [Bool.and_eq_true, Bool.and_eq_true] at hw
      have hs : (Nat.beq (s * s / d % 3) 0 || (checkNode e s && walk steps e s)) = true := by
        rcases child_mod u d (by dsimp [d]; positivity) with h | h | h
        · dsimp only [s, e]; rw [h]; exact hw.1.1
        · dsimp only [s, e]; rw [h]; exact hw.1.2
        · dsimp only [s, e]; rw [h]; exact hw.2
      rw [Bool.or_eq_true] at hs
      have hss_nz : s * s / d % 3 ≠ 0 := by
        have hmod_eq : s * s % e = u ^ 2 % e := by
          rw [sq]; exact (Nat.mod_modEq u e).mul (Nat.mod_modEq u e)
        have h1 : s * s / d % 3 = s * s % e / d := by
          dsimp only [e]; rw [mul_comm 3 d, Nat.mod_mul_right_div_self]
        have h2 : u ^ 2 % e / d = u ^ 2 / d % 3 := by
          dsimp only [e]; rw [mul_comm 3 d, Nat.mod_mul_right_div_self]
        rw [h1, hmod_eq, h2]
        exact hno0 j (by omega)
      have hnext : (checkNode e s && walk steps e s) = true := hs.resolve_left (by
        intro h0; rw [Nat.beq_eq] at h0; exact hss_nz h0)
      rw [Bool.and_eq_true] at hnext
      have he_pow : e = 3 ^ (j + 1) := (pow_succ' 3 j).symm
      by_cases hhit : j + 1 = n - 2
      · have hu_lt : u < 3 ^ (n - 2) := by
          have : 9 * u < 9 * 3 ^ (n - 2) := by rw [hT_eq]; omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hs_eq : s = u := by
          dsimp only [s]; rw [he_pow, hhit]; exact Nat.mod_eq_of_lt hu_lt
        rw [he_pow, hhit, hs_eq] at hnext
        exact hnext.1
      · have hw_next : walk steps (3 ^ (j + 1)) (u % 3 ^ (j + 1)) = true := by
          dsimp only [s] at hnext; rw [he_pow] at hnext; exact hnext.2
        exact ih (j + 1) (by omega) (by omega) hw_next
  change (checkNode 243 r0 && walk depth 243 r0) = true at hpass
  rw [Bool.and_eq_true] at hpass
  by_cases hn7eq : n = 7
  · subst hn7eq
    have hu_lt : u < 243 := by
      have : 3 ^ 7 = 2187 := by decide
      omega
    have hu_eq : u = r0 := by rw [← hr0, Nat.mod_eq_of_lt hu_lt]
    have htrue : checkNode (3 ^ (7 - 2)) u = true := by
      rw [show (3 ^ (7 - 2) : ℕ) = 243 by decide, hu_eq]; exact hpass.1
    rw [hcheck_false] at htrue
    exact Bool.false_ne_true htrue
  · have hstart : walk depth (3 ^ 5) (u % 3 ^ 5) = true := by
      rw [show (3 ^ 5 : ℕ) = 243 by decide, hr0]; exact hpass.2
    have htrue := hwalk depth 5 (by omega) (by omega) hstart
    rw [hcheck_false] at htrue
    exact Bool.false_ne_true htrue

private lemma kill_n5_n6 {n u a b c : ℕ}
    (hn : n = 5 ∨ n = 6) (h10 : 10 * u < 3 ^ n) (hc : 0 < c)
    (hu27 : u % 27 = 7 ∨ u % 27 = 11 ∨ u % 27 = 16 ∨ u % 27 = 20)
    (ha_eq : a + c + 1 = 2 * u) (heq : u ^ 2 + b + 1 = 3 ^ n * (c + 1)) (hb2 : 2 * b < 3 ^ n)
    (ha_dig : ∀ i : ℕ, a / 3 ^ i % 3 ≤ 1) (hb_dig : ∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) : False := by
  have hno0 := u_sq_no_zero heq hb_dig
  have ha0 : a % 3 ≤ 1 := by simpa using ha_dig 0
  rcases hn with rfl | rfl
  · have h35 : 3 ^ 5 = 243 := by decide
    have hu_lt : u < 25 := by omega
    have hu_val : u = 7 ∨ u = 11 ∨ u = 16 ∨ u = 20 := by omega
    rcases hu_val with rfl | rfl | rfl | rfl
    · nlinarith only [heq, hb2, hc, h35]
    · nlinarith only [heq, hb2, hc, h35]
    · exact hno0 3 (by decide) (by decide)
    · have hc1 : c = 1 := by nlinarith only [heq, hb2, hc, h35]
      omega
  · have h36 : 3 ^ 6 = 729 := by decide
    have hu_lt : u < 73 := by omega
    have hno3 := hno0 3 (by decide)
    have hno4 := hno0 4 (by decide)
    have hu_ge : 27 ≤ u := by
      by_contra hlt
      have hu26 : u ≤ 26 := by omega
      nlinarith only [heq, hb2, hc, h36, show u ^ 2 ≤ 676 by nlinarith only [hu26]]
    have hcases : u = 34 ∨ u = 38 ∨ u = 43 ∨ u = 47 ∨ u = 61 ∨ u = 65 ∨ u = 70 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hno3 (by decide)
    · have hc1 : c = 1 := by nlinarith only [heq, hb2, hc, h36]
      omega
    · have hc2 : c = 2 := by nlinarith only [heq, hb2, hc, h36]
      omega
    · exact hno3 (by decide)
    · exact hno4 (by decide)
    · exact hno3 (by decide)
    · exact hno4 (by decide)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem kernel_h3_part1 (F : ℕ → ℕ → Bool)
    (hF : F = fun d0 r =>
      let has2 : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
          (fun _ g z => !Nat.beq z 0 && (Nat.beq (z % 3) 2 || g (z / 3)))
      let okX2 : ℕ → Bool := fun z =>
        let r5 := z % 5; let r7 := z % 7; let r11 := z % 11; let r13 := z % 13
        let r16 := z % 16; let r17 := z % 17; let r19 := z % 19; let r23 := z % 23
        (Nat.beq r5 0 || Nat.beq r5 2 || Nat.beq r5 3) &&
        (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
        (Nat.beq r11 0 || Nat.beq r11 2 || Nat.beq r11 6 || Nat.beq r11 7 ||
         Nat.beq r11 8 || Nat.beq r11 10) &&
        (Nat.beq r13 0 || Nat.beq r13 2 || Nat.beq r13 5 || Nat.beq r13 6 ||
         Nat.beq r13 7 || Nat.beq r13 8 || Nat.beq r13 11) &&
        (Nat.beq r16 0 || Nat.beq r16 2 || Nat.beq r16 8) &&
        (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
         Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
         Nat.beq r17 16) &&
        (Nat.beq r19 0 || Nat.beq r19 2 || Nat.beq r19 3 || Nat.beq r19 8 ||
         Nat.beq r19 10 || Nat.beq r19 12 || Nat.beq r19 13 || Nat.beq r19 14 ||
         Nat.beq r19 15 || Nat.beq r19 18) &&
        (Nat.beq r23 0 || Nat.beq r23 1 || Nat.beq r23 2 || Nat.beq r23 3 ||
         Nat.beq r23 4 || Nat.beq r23 6 || Nat.beq r23 8 || Nat.beq r23 9 ||
         Nat.beq r23 12 || Nat.beq r23 13 || Nat.beq r23 16 || Nat.beq r23 18)
      let checkNode : ℕ → ℕ → Bool := fun e z =>
        let T := 9 * e
        let u2 := z * z
        Nat.ble T (10 * z) || Nat.blt u2 T ||
        Nat.beq (u2 / e % 3) 0 || Nat.beq (u2 / (3 * e) % 3) 0 ||
        (let c' := u2 / T
         let b' := T - 1 - u2 % T
         Nat.ble T (2 * b') || Nat.blt (2 * z) (c' + 1) ||
         (let a' := 2 * z - c' - 1
          Nat.ble T (2 * a') || has2 18 a' ||
          !okX2 (T * T + 2 * u2 + 1 - 4 * z * T)))
      let walk : ℕ → ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ g d s =>
            let e := 3 * d
            let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkNode e z && g e z)
            br s && br (s + d) && br (s + 2 * d))
      checkNode 243 r && walk d0 243 r) :
    F 8 11 = true ∧ F 8 20 = true ∧ F 8 38 = true ∧ F 8 43 = true := by
  subst hF; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem kernel_h3_part2 (F : ℕ → ℕ → Bool)
    (hF : F = fun d0 r =>
      let has2 : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
          (fun _ g z => !Nat.beq z 0 && (Nat.beq (z % 3) 2 || g (z / 3)))
      let okX2 : ℕ → Bool := fun z =>
        let r5 := z % 5; let r7 := z % 7; let r11 := z % 11; let r13 := z % 13
        let r16 := z % 16; let r17 := z % 17; let r19 := z % 19; let r23 := z % 23
        (Nat.beq r5 0 || Nat.beq r5 2 || Nat.beq r5 3) &&
        (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
        (Nat.beq r11 0 || Nat.beq r11 2 || Nat.beq r11 6 || Nat.beq r11 7 ||
         Nat.beq r11 8 || Nat.beq r11 10) &&
        (Nat.beq r13 0 || Nat.beq r13 2 || Nat.beq r13 5 || Nat.beq r13 6 ||
         Nat.beq r13 7 || Nat.beq r13 8 || Nat.beq r13 11) &&
        (Nat.beq r16 0 || Nat.beq r16 2 || Nat.beq r16 8) &&
        (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
         Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
         Nat.beq r17 16) &&
        (Nat.beq r19 0 || Nat.beq r19 2 || Nat.beq r19 3 || Nat.beq r19 8 ||
         Nat.beq r19 10 || Nat.beq r19 12 || Nat.beq r19 13 || Nat.beq r19 14 ||
         Nat.beq r19 15 || Nat.beq r19 18) &&
        (Nat.beq r23 0 || Nat.beq r23 1 || Nat.beq r23 2 || Nat.beq r23 3 ||
         Nat.beq r23 4 || Nat.beq r23 6 || Nat.beq r23 8 || Nat.beq r23 9 ||
         Nat.beq r23 12 || Nat.beq r23 13 || Nat.beq r23 16 || Nat.beq r23 18)
      let checkNode : ℕ → ℕ → Bool := fun e z =>
        let T := 9 * e
        let u2 := z * z
        Nat.ble T (10 * z) || Nat.blt u2 T ||
        Nat.beq (u2 / e % 3) 0 || Nat.beq (u2 / (3 * e) % 3) 0 ||
        (let c' := u2 / T
         let b' := T - 1 - u2 % T
         Nat.ble T (2 * b') || Nat.blt (2 * z) (c' + 1) ||
         (let a' := 2 * z - c' - 1
          Nat.ble T (2 * a') || has2 18 a' ||
          !okX2 (T * T + 2 * u2 + 1 - 4 * z * T)))
      let walk : ℕ → ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ g d s =>
            let e := 3 * d
            let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkNode e z && g e z)
            br s && br (s + d) && br (s + 2 * d))
      checkNode 243 r && walk d0 243 r) :
    F 8 74 = true ∧ F 8 88 = true ∧ F 8 92 = true ∧ F 8 101 = true := by
  subst hF; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem kernel_h3_part3 (F : ℕ → ℕ → Bool)
    (hF : F = fun d0 r =>
      let has2 : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
          (fun _ g z => !Nat.beq z 0 && (Nat.beq (z % 3) 2 || g (z / 3)))
      let okX2 : ℕ → Bool := fun z =>
        let r5 := z % 5; let r7 := z % 7; let r11 := z % 11; let r13 := z % 13
        let r16 := z % 16; let r17 := z % 17; let r19 := z % 19; let r23 := z % 23
        (Nat.beq r5 0 || Nat.beq r5 2 || Nat.beq r5 3) &&
        (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
        (Nat.beq r11 0 || Nat.beq r11 2 || Nat.beq r11 6 || Nat.beq r11 7 ||
         Nat.beq r11 8 || Nat.beq r11 10) &&
        (Nat.beq r13 0 || Nat.beq r13 2 || Nat.beq r13 5 || Nat.beq r13 6 ||
         Nat.beq r13 7 || Nat.beq r13 8 || Nat.beq r13 11) &&
        (Nat.beq r16 0 || Nat.beq r16 2 || Nat.beq r16 8) &&
        (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
         Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
         Nat.beq r17 16) &&
        (Nat.beq r19 0 || Nat.beq r19 2 || Nat.beq r19 3 || Nat.beq r19 8 ||
         Nat.beq r19 10 || Nat.beq r19 12 || Nat.beq r19 13 || Nat.beq r19 14 ||
         Nat.beq r19 15 || Nat.beq r19 18) &&
        (Nat.beq r23 0 || Nat.beq r23 1 || Nat.beq r23 2 || Nat.beq r23 3 ||
         Nat.beq r23 4 || Nat.beq r23 6 || Nat.beq r23 8 || Nat.beq r23 9 ||
         Nat.beq r23 12 || Nat.beq r23 13 || Nat.beq r23 16 || Nat.beq r23 18)
      let checkNode : ℕ → ℕ → Bool := fun e z =>
        let T := 9 * e
        let u2 := z * z
        Nat.ble T (10 * z) || Nat.blt u2 T ||
        Nat.beq (u2 / e % 3) 0 || Nat.beq (u2 / (3 * e) % 3) 0 ||
        (let c' := u2 / T
         let b' := T - 1 - u2 % T
         Nat.ble T (2 * b') || Nat.blt (2 * z) (c' + 1) ||
         (let a' := 2 * z - c' - 1
          Nat.ble T (2 * a') || has2 18 a' ||
          !okX2 (T * T + 2 * u2 + 1 - 4 * z * T)))
      let walk : ℕ → ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ g d s =>
            let e := 3 * d
            let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkNode e z && g e z)
            br s && br (s + d) && br (s + 2 * d))
      checkNode 243 r && walk d0 243 r) :
    F 8 142 = true ∧ F 8 151 = true ∧ F 8 155 = true ∧ F 8 169 = true := by
  subst hF; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem kernel_h3_part4 (F : ℕ → ℕ → Bool)
    (hF : F = fun d0 r =>
      let has2 : ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
          (fun _ g z => !Nat.beq z 0 && (Nat.beq (z % 3) 2 || g (z / 3)))
      let okX2 : ℕ → Bool := fun z =>
        let r5 := z % 5; let r7 := z % 7; let r11 := z % 11; let r13 := z % 13
        let r16 := z % 16; let r17 := z % 17; let r19 := z % 19; let r23 := z % 23
        (Nat.beq r5 0 || Nat.beq r5 2 || Nat.beq r5 3) &&
        (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
        (Nat.beq r11 0 || Nat.beq r11 2 || Nat.beq r11 6 || Nat.beq r11 7 ||
         Nat.beq r11 8 || Nat.beq r11 10) &&
        (Nat.beq r13 0 || Nat.beq r13 2 || Nat.beq r13 5 || Nat.beq r13 6 ||
         Nat.beq r13 7 || Nat.beq r13 8 || Nat.beq r13 11) &&
        (Nat.beq r16 0 || Nat.beq r16 2 || Nat.beq r16 8) &&
        (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
         Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
         Nat.beq r17 16) &&
        (Nat.beq r19 0 || Nat.beq r19 2 || Nat.beq r19 3 || Nat.beq r19 8 ||
         Nat.beq r19 10 || Nat.beq r19 12 || Nat.beq r19 13 || Nat.beq r19 14 ||
         Nat.beq r19 15 || Nat.beq r19 18) &&
        (Nat.beq r23 0 || Nat.beq r23 1 || Nat.beq r23 2 || Nat.beq r23 3 ||
         Nat.beq r23 4 || Nat.beq r23 6 || Nat.beq r23 8 || Nat.beq r23 9 ||
         Nat.beq r23 12 || Nat.beq r23 13 || Nat.beq r23 16 || Nat.beq r23 18)
      let checkNode : ℕ → ℕ → Bool := fun e z =>
        let T := 9 * e
        let u2 := z * z
        Nat.ble T (10 * z) || Nat.blt u2 T ||
        Nat.beq (u2 / e % 3) 0 || Nat.beq (u2 / (3 * e) % 3) 0 ||
        (let c' := u2 / T
         let b' := T - 1 - u2 % T
         Nat.ble T (2 * b') || Nat.blt (2 * z) (c' + 1) ||
         (let a' := 2 * z - c' - 1
          Nat.ble T (2 * a') || has2 18 a' ||
          !okX2 (T * T + 2 * u2 + 1 - 4 * z * T)))
      let walk : ℕ → ℕ → ℕ → Bool :=
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ g d s =>
            let e := 3 * d
            let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkNode e z && g e z)
            br s && br (s + d) && br (s + 2 * d))
      checkNode 243 r && walk d0 243 r) :
    F 8 200 = true ∧ F 8 205 = true ∧ F 8 223 = true ∧ F 8 232 = true := by
  subst hF; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma mod8_pow_even (k : ℕ) : (3 ^ (2 * k)) % 8 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  have : (3 ^ 2) % 8 = 1 := by decide
  rw [this, one_pow]; decide

private lemma mod8_pow_odd (k : ℕ) : (3 ^ (2 * k + 1)) % 8 = 3 := by
  rw [pow_succ, Nat.mul_mod, mod8_pow_even k]

/-- Even half-length positive-carry branch (`n = 2 * k ≥ 16`, total length `4 * k ≥ 32`),
with exact mod-27 locks, repunit divisor split `d = p * q`, `8 ∣ d * e`, and odd-power suffix bound. -/
def H1 : Prop :=
  ∀ k u a b c x p q e : ℕ,
    let n := 2 * k
    let T := 3 ^ n
    let d := p * q
    16 ≤ n → 0 < u → 10 * u < T → 3 ∣ x → 0 < c →
    (u % 27 = 7 ∨ u % 27 = 11 ∨ u % 27 = 16 ∨ u % 27 = 20) → b % 9 = 4 →
    a + c + 1 = 2 * u → u ^ 2 + b + 1 = T * (c + 1) →
    T * (2 * c + 1) ≤ 2 * u ^ 2 + 1 → 100 * c < T →
    2 * a < T → 2 * b < T →
    (∀ i : ℕ, a / 3 ^ i % 3 ≤ 1) → (∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) →
    (∀ j : ℕ, j < n → u ^ 2 / 3 ^ j % 3 ≠ 0) →
    (∀ j : ℕ, 2 * j + 1 ≤ n → 3 ^ (2 * j + 1) ≤ ((2 * u - 1) % 3 ^ (2 * j + 1) + 1) ^ 2 + 2) →
    p ∣ T - 1 → q ∣ T + 1 →
    p ^ 2 < 2 * T * u → q ^ 2 < 2 * T * u → T < 24 * p ^ 2 * u → T < 24 * q ^ 2 * u →
    2 * d * e + 1 = T ^ 2 → 8 ∣ d * e →
    e = d + 2 * x → d + e + 2 * u = 2 * T → (e - d) % 6 = 0 →
    292 * T < 1000 * d → 1000 * d < 344 * T → 1456 * T < 1000 * e → 1000 * e < 1708 * T →
    False

/-- Odd half-length positive-carry branch (`n = 2 * k + 1 ≥ 17`, total length `4 * k + 2 ≥ 34`),
with exact mod-27 locks, repunit divisor split `d = p * q`, `4 ∣ d * e`, and odd-power suffix bound. -/
def H2 : Prop :=
  ∀ k u a b c x p q e : ℕ,
    let n := 2 * k + 1
    let T := 3 ^ n
    let d := p * q
    17 ≤ n → 0 < u → 10 * u < T → 3 ∣ x → 0 < c →
    (u % 27 = 7 ∨ u % 27 = 11 ∨ u % 27 = 16 ∨ u % 27 = 20) → b % 9 = 4 →
    a + c + 1 = 2 * u → u ^ 2 + b + 1 = T * (c + 1) →
    T * (2 * c + 1) ≤ 2 * u ^ 2 + 1 → 100 * c < T →
    2 * a < T → 2 * b < T →
    (∀ i : ℕ, a / 3 ^ i % 3 ≤ 1) → (∀ i : ℕ, b / 3 ^ i % 3 ≤ 1) →
    (∀ j : ℕ, j < n → u ^ 2 / 3 ^ j % 3 ≠ 0) →
    (∀ j : ℕ, 2 * j + 1 ≤ n → 3 ^ (2 * j + 1) ≤ ((2 * u - 1) % 3 ^ (2 * j + 1) + 1) ^ 2 + 2) →
    p ∣ T - 1 → q ∣ T + 1 →
    p ^ 2 < 2 * T * u → q ^ 2 < 2 * T * u → T < 24 * p ^ 2 * u → T < 24 * q ^ 2 * u →
    2 * d * e + 1 = T ^ 2 → 4 ∣ d * e →
    e = d + 2 * x → d + e + 2 * u = 2 * T → (e - d) % 6 = 0 →
    292 * T < 1000 * d → 1000 * d < 344 * T → 1456 * T < 1000 * e → 1000 * e < 1708 * T →
    False

theorem main : H1 → H2 → OMA.R_oeis_a402459_R3.H3 := by
  intro h1 h2 n u a b c x hn2 hu h10 h3x hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_raw
  have hx_eq : 2 * x ^ 2 + 4 * u * 3 ^ n = (3 ^ n) ^ 2 + 2 * u ^ 2 + 1 := by
    nlinarith only [hx_raw, ha_eq, heq]
  obtain ⟨hu27, hb9, hlo_u2, _, h100c, hn5⟩ :=
    residue_mod27 hn2 h10 h3x hc heq hb2 hb_dig hx_eq
  have hn16 : 16 ≤ n := by
    by_contra hlt
    have hn7 : 7 ≤ n := by
      by_contra hlt7
      exact kill_n5_n6 (by omega) h10 hc hu27 ha_eq heq hb2 ha_dig hb_dig
    have hno0 := u_sq_no_zero heq hb_dig
    have hmod243_3 : (u % 243) ^ 2 / 27 % 3 ≠ 0 := by
      have h1 : (u % 243) ^ 2 % 243 = u ^ 2 % 243 := (Nat.pow_mod u 2 243).symm
      have h2 : ∀ z, z / 27 % 3 = z % 243 / 27 % 3 := fun z => by
        rw [show (243 : ℕ) = 27 * 9 by decide, Nat.mod_mul_right_div_self,
          Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
      rw [h2, h1, ← h2]
      exact hno0 3 (by omega)
    have hmod243_4 : (u % 243) ^ 2 / 81 % 3 ≠ 0 := by
      have h1 : (u % 243) ^ 2 % 243 = u ^ 2 % 243 := (Nat.pow_mod u 2 243).symm
      have h2 : ∀ z, z / 81 % 3 = z % 243 / 81 := fun z => by
        rw [show (243 : ℕ) = 81 * 3 by decide, Nat.mod_mul_right_div_self]
      rw [h2, h1, ← h2]
      exact hno0 4 (by omega)
    have hmod27 : u % 243 % 27 = u % 27 := Nat.mod_mod_of_dvd u (by decide)
    have hchk243 : ∀ r : Fin 243,
        (r.val % 27 = 7 ∨ r.val % 27 = 11 ∨ r.val % 27 = 16 ∨ r.val % 27 = 20) →
        r.val ^ 2 / 27 % 3 ≠ 0 → r.val ^ 2 / 81 % 3 ≠ 0 →
        r.val = 11 ∨ r.val = 20 ∨ r.val = 38 ∨ r.val = 43 ∨ r.val = 74 ∨ r.val = 88 ∨ r.val = 92 ∨ r.val = 101 ∨
        r.val = 142 ∨ r.val = 151 ∨ r.val = 155 ∨ r.val = 169 ∨ r.val = 200 ∨ r.val = 205 ∨ r.val = 223 ∨ r.val = 232 := by
      decide +kernel
    have hu243 := hchk243 ⟨u % 243, Nat.mod_lt u (by decide)⟩
      (hmod27 ▸ hu27) hmod243_3 hmod243_4
    have hrun : ∀ F : ℕ → ℕ → Bool,
        (F = fun d0 r =>
          let has2 : ℕ → ℕ → Bool :=
            Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
              (fun _ g z => !Nat.beq z 0 && (Nat.beq (z % 3) 2 || g (z / 3)))
          let okX2 : ℕ → Bool := fun z =>
            let r5 := z % 5; let r7 := z % 7; let r11 := z % 11; let r13 := z % 13
            let r16 := z % 16; let r17 := z % 17; let r19 := z % 19; let r23 := z % 23
            (Nat.beq r5 0 || Nat.beq r5 2 || Nat.beq r5 3) &&
            (Nat.beq r7 0 || Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) &&
            (Nat.beq r11 0 || Nat.beq r11 2 || Nat.beq r11 6 || Nat.beq r11 7 ||
             Nat.beq r11 8 || Nat.beq r11 10) &&
            (Nat.beq r13 0 || Nat.beq r13 2 || Nat.beq r13 5 || Nat.beq r13 6 ||
             Nat.beq r13 7 || Nat.beq r13 8 || Nat.beq r13 11) &&
            (Nat.beq r16 0 || Nat.beq r16 2 || Nat.beq r16 8) &&
            (Nat.beq r17 0 || Nat.beq r17 1 || Nat.beq r17 2 || Nat.beq r17 4 ||
             Nat.beq r17 8 || Nat.beq r17 9 || Nat.beq r17 13 || Nat.beq r17 15 ||
             Nat.beq r17 16) &&
            (Nat.beq r19 0 || Nat.beq r19 2 || Nat.beq r19 3 || Nat.beq r19 8 ||
             Nat.beq r19 10 || Nat.beq r19 12 || Nat.beq r19 13 || Nat.beq r19 14 ||
             Nat.beq r19 15 || Nat.beq r19 18) &&
            (Nat.beq r23 0 || Nat.beq r23 1 || Nat.beq r23 2 || Nat.beq r23 3 ||
             Nat.beq r23 4 || Nat.beq r23 6 || Nat.beq r23 8 || Nat.beq r23 9 ||
             Nat.beq r23 12 || Nat.beq r23 13 || Nat.beq r23 16 || Nat.beq r23 18)
          let checkNode : ℕ → ℕ → Bool := fun e z =>
            let T := 9 * e
            let u2 := z * z
            Nat.ble T (10 * z) || Nat.blt u2 T ||
            Nat.beq (u2 / e % 3) 0 || Nat.beq (u2 / (3 * e) % 3) 0 ||
            (let c' := u2 / T
             let b' := T - 1 - u2 % T
             Nat.ble T (2 * b') || Nat.blt (2 * z) (c' + 1) ||
             (let a' := 2 * z - c' - 1
              Nat.ble T (2 * a') || has2 18 a' ||
              !okX2 (T * T + 2 * u2 + 1 - 4 * z * T)))
          let walk : ℕ → ℕ → ℕ → Bool :=
            Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
              (fun _ g d s =>
                let e := 3 * d
                let br := fun z => Nat.beq (z * z / d % 3) 0 || (checkNode e z && g e z)
                br s && br (s + d) && br (s + 2 * d))
          checkNode 243 r && walk d0 243 r) →
        False := by
      intro F hF
      have hp1 := kernel_h3_part1 F hF
      have hp2 := kernel_h3_part2 F hF
      have hp3 := kernel_h3_part3 F hF
      have hp4 := kernel_h3_part4 F hF
      rcases hu243 with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp1.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp1.2.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp1.2.2.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp1.2.2.2
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp2.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp2.2.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp2.2.2.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp2.2.2.2
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp3.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp3.2.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp3.2.2.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp3.2.2.2
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp4.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp4.2.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp4.2.2.1
      · exact tree_root_sound (depth := 8) hn7 (by omega) h10 hc ha_eq heq ha2 hb2 ha_dig hb_dig hx_eq hr F hF hp4.2.2.2
    exact hrun _ rfl
  have hu4 : 4 ≤ u := by
    by_contra hlt
    have hu_le : u ≤ 3 := by omega
    have hu2_le : 2 * u ^ 2 + 1 ≤ 19 := by nlinarith only [hu_le]
    have hT_ge : 243 ≤ 3 ^ n := by
      calc 243 = 3 ^ 5 := by decide
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn5
    nlinarith only [hlo_u2, hu2_le, hT_ge, hc]
  have hT_ge : 243 ≤ 3 ^ n := by
    calc 243 = 3 ^ 5 := by decide
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn5
  obtain ⟨d, e, hfac, hquad, he_eq, hsum_de, hmod6, hd_lo, hd_hi, he_lo, he_hi⟩ :=
    even_window hn5 hu h10 h3x hx_eq
  obtain ⟨p, q, hpq, hp, hq, hp_hi, hq_hi, hp_lo, hq_lo⟩ :=
    split_product hu4 hT_ge hd_lo hd_hi hfac hquad
  subst hpq
  have hno0 := u_sq_no_zero heq hb_dig
  have hsuf := suffix_h3 hu heq hb_dig
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn_eq : n = 2 * k := by omega
    subst hn_eq
    have hdvd8 : 8 ∣ p * q * e := by
      have hmod16 : (3 ^ (2 * k)) ^ 2 % 16 = 1 := by
        have h8 := mod8_pow_even k
        obtain ⟨t, ht⟩ : 8 ∣ 3 ^ (2 * k) - 1 := by omega
        have h1 : 3 ^ (2 * k) = 8 * t + 1 := by
          have : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
          omega
        rw [h1, show (8 * t + 1) ^ 2 = 16 * (4 * t ^ 2 + t) + 1 by ring]
        omega
      have h16 : (2 * (p * q * e)) % 16 = 0 := by
        have : 2 * (p * q * e) + 1 = (3 ^ (2 * k)) ^ 2 := by linarith only [hfac]
        omega
      omega
    exact h1 k u a b c x p q e hn16 hu h10 h3x hc hu27 hb9 ha_eq heq hlo_u2 h100c ha2 hb2
      ha_dig hb_dig hno0 hsuf hp hq hp_hi hq_hi hp_lo hq_lo hfac hdvd8 he_eq hsum_de hmod6
      hd_lo hd_hi he_lo he_hi
  · subst hk
    have hdvd4 : 4 ∣ p * q * e := by
      have hmod8 : (3 ^ (2 * k + 1)) ^ 2 % 8 = 1 := by
        rw [Nat.pow_mod, mod8_pow_odd k]
      have h8 : (2 * (p * q * e)) % 8 = 0 := by
        have : 2 * (p * q * e) + 1 = (3 ^ (2 * k + 1)) ^ 2 := by linarith only [hfac]
        omega
      omega
    exact h2 k u a b c x p q e (by omega) hu h10 h3x hc hu27 hb9 ha_eq heq hlo_u2 h100c ha2 hb2
      ha_dig hb_dig hno0 hsuf hp hq hp_hi hq_hi hp_lo hq_lo hfac hdvd4 he_eq hsum_de hmod6
      hd_lo hd_hi he_lo he_hi

end OMA.R_oeis_a402459_R3_H3_R1
