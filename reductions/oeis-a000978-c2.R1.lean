import OMAStatements.S_oeis_a000978_c2

-- Reduction oeis-a000978-c2.R1 of the Vrba–Reix Wagstaff Primality Criterion (OEIS A000978)
-- Credit: @para1lel
-- Exact-equivalence 3-step algebraic number theory reduction (`main : H1 -> H2 -> H3 -> target`,
-- with `main_iff : target <-> H1 /\ H2 /\ H3` certifying zero strengthening) proving unconditionally
-- in Lean 4:
--   1. Exact arithmetic of Wagstaff numbers `W p = (2^p + 1) / 3` for prime `p > 3`:
--      `three_mul_W`, `W_ge_eleven`, `W_mod_eight` (`W p % 8 = 3`), `not_three_dvd_W`,
--      `W_mod_seven` (`W p % 7 = 1 \/ W p % 7 = 4`), `not_seven_dvd_W`, exact multiplicative order
--      `orderOf_two_mod_prime_dvd_W` (`orderOf (2 : ZMod q) = 2 * p`), `two_mul_prime_dvd_pred`
--      (`2 * p | q - 1`), and **Wieferich Ramification Theorem** (`wieferich_of_sq_dvd_W`: every
--      repeated prime divisor `q^2 | W p` is a base-2 Wieferich prime `2^(q-1) = 1 [MOD q^2]`).
--   2. **Complete Unconditional Proof of Vrba–Reix Necessity** (`vrba_reix_necessity`):
--      `(W p).Prime -> S (W p) (p - 1) = S (W p) 0`, via Quadratic Reciprocity in `ZMod (W p)`
--      (`legendreSym (W p) (-1) = -1`, `legendreSym (W p) 2 = -1`, `legendreSym (W p) 7 = -1`,
--      root `alpha = (3 + sqrt(-7))/4 in ZMod (W p)` with `S (W p) i = alpha^(2^i) + alpha^(-2^i)`,
--      `IsSquare alpha` from `(alpha + 1)^2 = (7/2)*alpha` and `legendreSym (W p) 14 = 1`, and
--      `alpha^(2^(p-1)) = alpha^(W p + (W p - 1)/2) = alpha`).
--   3. CRT projection (`S_map_castHom`: `S (W p) (p - 1) = S (W p) 0 -> S q (p - 1) = S q 0` for
--      every prime `q | W p`) and split-prime multiplicative-order characterization
--      (`S_eq_S0_iff_pow_eq_one_or_inv`).
--   4. Exact 3-way split of the remaining open sufficiency direction (composite Wagstaff
--      Vrba–Reix pseudoprimes) by Wieferich ramification and splitting in `Q(sqrt(-7))`:
--      - H1: Non-squarefree composite `W p` (base-2 Wieferich prime factor `q^2 | W p`);
--      - H2: Squarefree composite `W p` totally split in `Q(sqrt(-7))` (`forall q | W p, IsSquare (-7)`);
--      - H3: Squarefree composite `W p` with a prime factor `q | W p` inert in `Q(sqrt(-7))`.

namespace OMA.R_oeis_a000978_c2_R1

open OMA.S_oeis_a000978_c2

/-! ## Section 1: Exact Arithmetic & Wieferich Ramification of Wagstaff Numbers -/

/-- For every odd `n`, `3` divides `2 ^ n + 1`. -/
theorem three_dvd_two_pow_add_one {n : ℕ} (hn : Odd n) : 3 ∣ 2 ^ n + 1 := by
  rcases hn with ⟨k, rfl⟩
  have hmod : (2 ^ (2 * k + 1) + 1) % 3 = 0 := by
    induction k with
    | zero => decide
    | succ k ih =>
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
      omega
  exact Nat.dvd_of_mod_eq_zero hmod

/-- For prime `p > 3`, `p` is odd and `p ≥ 5`. -/
theorem prime_gt_three_odd_ge_five {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : Odd p ∧ 5 ≤ p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hodd with ⟨k, rfl⟩
  exact ⟨⟨k, rfl⟩, by omega⟩

/-- Exact identity `3 * W p = 2 ^ p + 1` for prime `p > 3`. -/
theorem three_mul_W {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 3 * W p = 2 ^ p + 1 := by
  unfold W
  exact Nat.mul_div_cancel' (three_dvd_two_pow_add_one (prime_gt_three_odd_ge_five hp hp3).1)

/-- For prime `p > 3`, `11 ≤ W p`. -/
theorem W_ge_eleven {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 11 ≤ W p := by
  have h5 : 5 ≤ p := (prime_gt_three_odd_ge_five hp hp3).2
  have hpow : 32 ≤ 2 ^ p := le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) h5)
  have h3W := three_mul_W hp hp3
  omega

/-- For prime `p > 3`, `W p % 8 = 3` (hence `W p % 4 = 3` and `Odd (W p)`). -/
theorem W_mod_eight {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : W p % 8 = 3 := by
  have h5 : 5 ≤ p := (prime_gt_three_odd_ge_five hp hp3).2
  have h8 : 8 ∣ 2 ^ p := by
    have : 2 ^ 3 ∣ 2 ^ p := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have h3W := three_mul_W hp hp3
  rcases h8 with ⟨m, hm⟩
  omega

theorem W_mod_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : W p % 4 = 3 := by
  have := W_mod_eight hp hp3
  omega

theorem W_odd {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : Odd (W p) := by
  have h := W_mod_eight hp hp3
  exact ⟨W p / 2, by omega⟩

/-- For prime `p > 3`, `3 ∤ W p`. -/
theorem not_three_dvd_W {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : ¬ 3 ∣ W p := by
  have hnot3 : ¬ 3 ∣ p := by
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).1 hdvd
    omega
  have hodd : p % 2 = 1 := by
    rcases (prime_gt_three_odd_ge_five hp hp3).1 with ⟨k, rfl⟩; omega
  have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hpow6 : ∀ m : ℕ, (2 ^ (6 * m)) % 9 = 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have h : 2 ^ (6 * (m + 1)) = 64 * 2 ^ (6 * m) := by ring
      omega
  have hdiv : p = 6 * (p / 6) + p % 6 := (Nat.div_add_mod p 6).symm
  have hpow9 : (2 ^ p) % 9 = 2 ∨ (2 ^ p) % 9 = 5 := by
    rcases hmod6 with h1 | h5
    · left
      have heq : 2 ^ p = 2 * 2 ^ (6 * (p / 6)) := by
        conv_lhs => rw [hdiv, h1]
        rw [pow_add, pow_one, mul_comm]
      have h6 := hpow6 (p / 6)
      omega
    · right
      have heq : 2 ^ p = 32 * 2 ^ (6 * (p / 6)) := by
        conv_lhs => rw [hdiv, h5]
        rw [pow_add, mul_comm]
        rfl
      have h6 := hpow6 (p / 6)
      omega
  have h3W := three_mul_W hp hp3
  intro h3
  rcases h3 with ⟨t, ht⟩
  omega

/-- For prime `p > 3`, `W p % 7 = 1 ∨ W p % 7 = 4` (hence `7 ∤ W p`). -/
theorem W_mod_seven {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : W p % 7 = 1 ∨ W p % 7 = 4 := by
  have hnot3 : ¬ 3 ∣ p := by
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).1 hdvd
    omega
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hpow3 : ∀ m : ℕ, (2 ^ (3 * m)) % 7 = 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have h : 2 ^ (3 * (m + 1)) = 8 * 2 ^ (3 * m) := by ring
      omega
  have hdiv : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
  have h3W := three_mul_W hp hp3
  rcases hmod3 with h1 | h2
  · left
    have heq : 2 ^ p = 2 * 2 ^ (3 * (p / 3)) := by
      conv_lhs => rw [hdiv, h1]
      rw [pow_add, pow_one, mul_comm]
    have h3 := hpow3 (p / 3)
    omega
  · right
    have heq : 2 ^ p = 4 * 2 ^ (3 * (p / 3)) := by
      conv_lhs => rw [hdiv, h2]
      rw [pow_add, mul_comm]
      rfl
    have h3 := hpow3 (p / 3)
    omega

theorem not_seven_dvd_W {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : ¬ 7 ∣ W p := by
  have h7 := W_mod_seven hp hp3
  omega

/-- Every prime divisor `q ∣ W p` satisfies `q ≥ 5`, `q ≠ 7`, and `orderOf (2 : ZMod q) = 2 * p`. -/
theorem orderOf_two_mod_prime_dvd_W {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hq : q.Prime) (hqW : q ∣ W p) :
    5 ≤ q ∧ q ≠ 7 ∧ orderOf (2 : ZMod q) = 2 * p := by
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    have hodd := W_mod_eight hp hp3
    rcases hqW with ⟨t, ht⟩; omega
  have hq3 : q ≠ 3 := by
    intro h3; subst h3; exact not_three_dvd_W hp hp3 hqW
  have hq7 : q ≠ 7 := by
    intro h7; subst h7; exact not_seven_dvd_W hp hp3 hqW
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    have hne4 : q ≠ 4 := by intro h4; subst h4; exact (by decide : ¬ Nat.Prime 4) hq
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hq_dvd : q ∣ 2 ^ p + 1 := dvd_trans hqW ⟨3, by rw [mul_comm, three_mul_W hp hp3]⟩
  have hpow_neg : (2 : ZMod q) ^ p = -1 := by
    have h0 : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq_dvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow_2p : (2 : ZMod q) ^ (2 * p) = 1 := by
    rw [mul_comm, pow_mul, hpow_neg]
    norm_num
  have hdvd_ord : orderOf (2 : ZMod q) ∣ 2 * p := orderOf_dvd_of_pow_eq_one hpow_2p
  have hord_ne_one : orderOf (2 : ZMod q) ≠ 1 := by
    intro h1
    have h21 : (2 : ZMod q) = 1 := by simpa [h1] using pow_orderOf_eq_one (2 : ZMod q)
    have := sub_eq_zero.2 h21
    norm_num at this
  have hord_ne_two : orderOf (2 : ZMod q) ≠ 2 := by
    intro h2
    have h41 : (2 : ZMod q) ^ 2 = 1 := by simpa [h2] using pow_orderOf_eq_one (2 : ZMod q)
    have hq_dvd3 : q ∣ 3 := by
      have : ((3 : ℕ) : ZMod q) = 0 := by
        have := sub_eq_zero.2 h41
        norm_num at this
        exact this
      exact (ZMod.natCast_eq_zero_iff 3 q).1 this
    have := Nat.le_of_dvd (by decide : 0 < 3) hq_dvd3
    omega
  have hord_ne_p : orderOf (2 : ZMod q) ≠ p := by
    intro hp_eq
    have hp1 : (2 : ZMod q) ^ p = 1 := by simpa [hp_eq] using pow_orderOf_eq_one (2 : ZMod q)
    have hneg1 : (-1 : ZMod q) = 1 := hpow_neg.symm.trans hp1
    have hq_dvd2 : q ∣ 2 := by
      have : ((2 : ℕ) : ZMod q) = 0 := by
        have := sub_eq_zero.2 hneg1.symm
        norm_num at this
        exact this
      exact (ZMod.natCast_eq_zero_iff 2 q).1 this
    have := Nat.le_of_dvd (by decide : 0 < 2) hq_dvd2
    omega
  have hord_eq : orderOf (2 : ZMod q) = 2 * p := by
    have hdiv_set : orderOf (2 : ZMod q) ∣ 2 ∨ p ∣ orderOf (2 : ZMod q) := by
      by_cases hpd : p ∣ orderOf (2 : ZMod q)
      · exact Or.inr hpd
      · left
        have hcop : Nat.Coprime (orderOf (2 : ZMod q)) p :=
          (hp.coprime_iff_not_dvd.2 hpd).symm
        exact hcop.dvd_of_dvd_mul_right hdvd_ord
    rcases hdiv_set with h2 | hp_div
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).1 h2 with h1 | h2'
      · exact (hord_ne_one h1).elim
      · exact (hord_ne_two h2').elim
    · rcases hp_div with ⟨k, hk⟩
      rw [hk] at hdvd_ord
      have hk2 : k ∣ 2 := by
        rcases hdvd_ord with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have : p * (k * m) = p * 2 := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp.pos this.symm
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).1 hk2 with rfl | rfl
      · exact (hord_ne_p (by simpa using hk)).elim
      · rw [hk, mul_comm]
  exact ⟨hq5, hq7, hord_eq⟩

/-- Every prime divisor `q ∣ W p` satisfies `2 * p ∣ q - 1` (i.e. `q ≡ 1 (mod 2p)`). -/
theorem two_mul_prime_dvd_pred {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hq : q.Prime) (hqW : q ∣ W p) : 2 * p ∣ q - 1 := by
  have ⟨hq5, _, hord⟩ := orderOf_two_mod_prime_dvd_W hp hp3 hq hqW
  have : Fact q.Prime := ⟨hq⟩
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h0)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hflt

/-- **Wieferich Ramification Theorem**: every repeated prime divisor `q ^ 2 ∣ W p` is
    automatically a base-2 Wieferich prime (`2 ^ (q - 1) ≡ 1 [MOD q ^ 2]`). -/
theorem wieferich_of_sq_dvd_W {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hq : q.Prime) (hq2W : q ^ 2 ∣ W p) :
    2 ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have hqW : q ∣ W p := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2W
  have h2p_dvd : 2 * p ∣ q - 1 := two_mul_prime_dvd_pred hp hp3 hq hqW
  have hq2_dvd_add : q ^ 2 ∣ 2 ^ p + 1 :=
    dvd_trans hq2W ⟨3, by rw [mul_comm, three_mul_W hp hp3]⟩
  have hq2_dvd_sub : q ^ 2 ∣ 2 ^ (2 * p) - 1 := by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
    have hfac : (2 ^ p + 1) * (2 ^ p - 1) = 2 ^ (2 * p) - 1 := by
      zify [h1, (Nat.one_le_pow (2 * p) 2 (by omega))]
      ring
    exact dvd_trans hq2_dvd_add ⟨2 ^ p - 1, hfac.symm⟩
  have hmod_2p : 2 ^ (2 * p) ≡ 1 [MOD q ^ 2] := by
    have h1 : 1 ≤ 2 ^ (2 * p) := Nat.one_le_pow (2 * p) 2 (by omega)
    exact (Nat.modEq_iff_dvd' h1).2 hq2_dvd_sub |>.symm
  rcases h2p_dvd with ⟨t, ht⟩
  rw [ht, pow_mul]
  simpa using hmod_2p.pow t

/-! ## Section 2: Complete Unconditional Proof of Vrba–Reix Necessity -/

/-- Closed-form Chebyshev evaluation of the Vrba–Reix sequence in any commutative ring:
    if `α * β = 1` and `S m 0 = α + β`, then `S m i = α ^ (2 ^ i) + β ^ (2 ^ i)`. -/
theorem S_eq_pow_add_inv_pow {m : ℕ} {α β : ZMod m}
    (hprod : α * β = 1) (hsum : S m 0 = α + β) (i : ℕ) :
    S m i = α ^ (2 ^ i) + β ^ (2 ^ i) := by
  induction i with
  | zero => simpa using hsum
  | succ i ih =>
    change S m i ^ 2 - 2 = α ^ (2 ^ (i + 1)) + β ^ (2 ^ (i + 1))
    rw [ih]
    have h1 : (α ^ (2 ^ i)) * (β ^ (2 ^ i)) = 1 := by
      rw [← mul_pow, hprod, one_pow]
    have h2 : α ^ (2 ^ (i + 1)) = (α ^ (2 ^ i)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    have h3 : β ^ (2 ^ (i + 1)) = (β ^ (2 ^ i)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    rw [h2, h3]
    calc (α ^ 2 ^ i + β ^ 2 ^ i) ^ 2 - 2
        = (α ^ 2 ^ i) ^ 2 + (β ^ 2 ^ i) ^ 2 + 2 * (α ^ 2 ^ i * β ^ 2 ^ i) - 2 := by ring
      _ = (α ^ 2 ^ i) ^ 2 + (β ^ 2 ^ i) ^ 2 + 2 * 1 - 2 := by rw [h1]
      _ = (α ^ 2 ^ i) ^ 2 + (β ^ 2 ^ i) ^ 2 := by ring

/-- For any odd prime `q ≥ 5` with `q ≠ 7`, if `IsSquare (-7 : ZMod q)`, then there exists
    `α : ZMod q` with `α ≠ 0`, `α + α⁻¹ = S q 0`, and `(α + 1) ^ 2 = 7 * (2 : ZMod q)⁻¹ * α`. -/
theorem exists_alpha_of_isSquare_neg_seven {q : ℕ} [Fact q.Prime]
    (hq5 : 5 ≤ q) (hsq : IsSquare (-7 : ZMod q)) :
    ∃ α : ZMod q, α ≠ 0 ∧ S q 0 = α + α⁻¹ ∧ (α + 1) ^ 2 = 7 * (2 : ZMod q)⁻¹ * α := by
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h0)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  have h4_ne : (4 : ZMod q) ≠ 0 := by
    have h4 : (4 : ZMod q) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero h2_ne h2_ne
  rcases hsq with ⟨δ, hδ⟩
  have hδ2 : δ ^ 2 = -7 := by rw [sq, ← hδ]
  let α : ZMod q := (3 + δ) * (4 : ZMod q)⁻¹
  have hquad : α ^ 2 - 3 * (2 : ZMod q)⁻¹ * α + 1 = 0 := by
    dsimp only [α]
    field_simp [h2_ne, h4_ne]
    linear_combination 2 * hδ2
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0] at hquad
    norm_num at hquad
  have hsum : S q 0 = α + α⁻¹ := by
    change 3 * (2 : ZMod q)⁻¹ = α + α⁻¹
    have hmul : α * (α + α⁻¹) = α * (3 * (2 : ZMod q)⁻¹) := by
      rw [mul_add, mul_inv_cancel₀ hα_ne]
      linear_combination hquad
    exact (mul_left_cancel₀ hα_ne hmul).symm
  have hplus : (α + 1) ^ 2 = 7 * (2 : ZMod q)⁻¹ * α := by
    have h1 : α ^ 2 + 1 = 3 * (2 : ZMod q)⁻¹ * α := by linear_combination hquad
    have h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
    calc (α + 1) ^ 2 = (α ^ 2 + 1) + 2 * α := by ring
      _ = 3 * (2 : ZMod q)⁻¹ * α + 2 * α := by rw [h1]
      _ = 3 * (2 : ZMod q)⁻¹ * α + 2 * ((2 * (2 : ZMod q)⁻¹) * α) := by rw [h2, one_mul]
      _ = 7 * (2 : ZMod q)⁻¹ * α := by ring
  exact ⟨α, hα_ne, hsum, hplus⟩

/-- **Vrba–Reix Necessity Theorem** (proved completely unconditionally via Quadratic Reciprocity):
    for every prime `p > 3`, if `W p = (2 ^ p + 1) / 3` is prime, then
    `S (W p) (p - 1) = S (W p) 0`. -/
theorem vrba_reix_necessity {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hW : (W p).Prime) :
    S (W p) (p - 1) = S (W p) 0 := by
  set q := W p
  have : Fact q.Prime := ⟨hW⟩
  have hq11 : 11 ≤ q := W_ge_eleven hp hp3
  have hq8 : q % 8 = 3 := W_mod_eight hp hp3
  have hq4 : q % 4 = 3 := W_mod_four hp hp3
  have hq7 : q % 7 = 1 ∨ q % 7 = 4 := W_mod_seven hp hp3
  have hq_ne2 : q ≠ 2 := by omega
  have hq_ne7 : q ≠ 7 := by omega
  -- Compute Legendre symbols (-1/q) = -1, (2/q) = -1, (7/q) = -1
  have hleg_neg1 : legendreSym q (-1) = -1 := by
    rw [legendreSym.at_neg_one hq_ne2, ZMod.χ₄_nat_three_mod_four hq4]
  have hleg_two : legendreSym q 2 = -1 := by
    rw [legendreSym.at_two hq_ne2]
    have hcast8 : (q : ZMod 8) = ((q % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q 8).symm
    rw [hcast8, hq8]
    decide
  have hleg_seven : legendreSym q 7 = -1 := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hqr := legendreSym.quadratic_reciprocity' (p := q) (q := 7) hq_ne2 (by decide)
    have hq_mod7_sq : legendreSym 7 q = 1 := by
      have hne0 : (q : ZMod 7) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff q 7).1 h0
        omega
      have hsq7 : IsSquare (q : ZMod 7) := by
        have hcast : (q : ZMod 7) = ((q % 7 : ℕ) : ZMod 7) := by
          rw [← ZMod.natCast_mod q 7]
        rw [hcast]
        rcases hq7 with h1 | h4
        · rw [h1]; exact ⟨1, by norm_num⟩
        · rw [h4]; exact ⟨2, by norm_num⟩
      exact (legendreSym.eq_one_iff 7 hne0).2 hsq7
    have hsign : (-1 : ℤ) ^ (q / 2 * (7 / 2)) = -1 := by
      have hq2_odd : Odd (q / 2) := ⟨q / 4, by omega⟩
      have hprod_odd : Odd (q / 2 * (7 / 2)) := hq2_odd.mul (by decide : Odd (7 / 2))
      exact hprod_odd.neg_one_pow
    rw [hq_mod7_sq, hsign] at hqr
    have hqr' : (1 : ℤ) = -1 * legendreSym q 7 := by simpa using hqr
    linarith
  -- (-7 / q) = (-1 / q) * (7 / q) = (-1) * (-1) = 1, so -7 is a square in ZMod q
  have hsq_neg7 : IsSquare (-7 : ZMod q) := by
    have hleg_neg7 : legendreSym q (-7) = 1 := by
      have hmul : (-7 : ℤ) = (-1) * 7 := by norm_num
      rw [hmul, legendreSym.mul, hleg_neg1, hleg_seven]
      norm_num
    have hne0 : ((-7 : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      push_cast at h0
      have h70 : (7 : ZMod q) = 0 := neg_eq_zero.1 h0
      have hdvd := (ZMod.natCast_eq_zero_iff 7 q).1 (by simpa using h70)
      have := Nat.le_of_dvd (by decide : 0 < 7) hdvd
      omega
    simpa using (legendreSym.eq_one_iff q hne0).1 hleg_neg7
  -- (14 / q) = (2 / q) * (7 / q) = (-1) * (-1) = 1, so 14 is a square in ZMod q
  have hsq_14 : IsSquare (14 : ZMod q) := by
    have hleg_14 : legendreSym q 14 = 1 := by
      have hmul : (14 : ℤ) = 2 * 7 := by norm_num
      rw [hmul, legendreSym.mul, hleg_two, hleg_seven]
      norm_num
    have hne0 : ((14 : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      have h27 : (2 : ZMod q) * (7 : ZMod q) = 0 := by
        have : ((14 : ℤ) : ZMod q) = 2 * 7 := by norm_num
        rwa [← this]
      rcases mul_eq_zero.1 h27 with h20 | h70
      · have hdvd := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h20)
        have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
        omega
      · have hdvd := (ZMod.natCast_eq_zero_iff 7 q).1 (by simpa using h70)
        have := Nat.le_of_dvd (by decide : 0 < 7) hdvd
        omega
    simpa using (legendreSym.eq_one_iff q hne0).1 hleg_14
  -- Construct α ∈ ZMod q with α + α⁻¹ = S q 0 and (α + 1)^2 = (7/2) α
  rcases exists_alpha_of_isSquare_neg_seven (q := q) (by omega) hsq_neg7 with
    ⟨α, hα_ne, hsum, hplus⟩
  -- Prove α is a square in ZMod q via α = (u * 7⁻¹ * (α + 1))^2 where u^2 = 14
  have h7_ne : (7 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 7 q).1 (by simpa using h0)
    have := Nat.le_of_dvd (by decide : 0 < 7) hdvd
    omega
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h0)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  rcases hsq_14 with ⟨u, hu⟩
  let w : ZMod q := u * (7 : ZMod q)⁻¹ * (α + 1)
  have hw_sq : w ^ 2 = α := by
    dsimp only [w]
    have hu2 : u ^ 2 = 14 := by rw [sq, ← hu]
    calc (u * (7 : ZMod q)⁻¹ * (α + 1)) ^ 2
        = u ^ 2 * ((7 : ZMod q)⁻¹) ^ 2 * (α + 1) ^ 2 := by ring
      _ = 14 * ((7 : ZMod q)⁻¹) ^ 2 * (7 * (2 : ZMod q)⁻¹ * α) := by rw [hu2, hplus]
      _ = (7 * (7 : ZMod q)⁻¹) * (2 * (2 : ZMod q)⁻¹) * (7 * (7 : ZMod q)⁻¹) * α := by ring
      _ = 1 * 1 * 1 * α := by
          rw [mul_inv_cancel₀ h7_ne, mul_inv_cancel₀ h2_ne]
      _ = α := by ring
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hw_sq
    exact hα_ne hw_sq.symm
  -- Evaluate α ^ (2 ^ (p - 1)) = α ^ q * α ^ ((q - 1) / 2) = α * 1 = α
  have hexp : 2 ^ (p - 1) = q + (q - 1) / 2 := by
    have h3q : 3 * q = 2 ^ p + 1 := three_mul_W hp hp3
    have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
      have hp1 : 1 ≤ p := by omega
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
    omega
  have hα_half : α ^ ((q - 1) / 2) = 1 := by
    rw [← hw_sq, ← pow_mul]
    have h2half : 2 * ((q - 1) / 2) = q - 1 := by omega
    rw [h2half]
    exact ZMod.pow_card_sub_one_eq_one hw_ne
  have hα_pow : α ^ (2 ^ (p - 1)) = α := by
    rw [hexp, pow_add, ZMod.pow_card, hα_half, mul_one]
  have hαinv_pow : (α⁻¹) ^ (2 ^ (p - 1)) = α⁻¹ := by
    rw [inv_pow, hα_pow]
  rw [S_eq_pow_add_inv_pow (mul_inv_cancel₀ hα_ne) hsum (p - 1), hα_pow, hαinv_pow, hsum]

/-! ## Section 3: CRT Projection & Split-Prime Order Characterization -/

/-- For any odd `d ∣ m`, the ring projection `ZMod m →+* ZMod d` commutes with `S`. -/
theorem S_map_castHom {d m : ℕ} (hd : d ∣ m) (hm_odd : Odd m) (i : ℕ) :
    ZMod.castHom hd (ZMod d) (S m i) = S d i := by
  induction i with
  | zero =>
    change ZMod.castHom hd (ZMod d) (3 * (2 : ZMod m)⁻¹) = 3 * (2 : ZMod d)⁻¹
    rw [map_mul, map_ofNat]
    congr 1
    have hd_odd : Odd d := by
      rcases hd with ⟨k, rfl⟩
      exact (Nat.odd_mul.1 hm_odd).1
    have hcop_m : Nat.Coprime 2 m := by
      rcases hm_odd with ⟨k, rfl⟩
      exact Nat.coprime_two_left.2 (by exact ⟨k, rfl⟩)
    have hcop_d : Nat.Coprime 2 d := by
      rcases hd_odd with ⟨k, rfl⟩
      exact Nat.coprime_two_left.2 (by exact ⟨k, rfl⟩)
    have hmul_m : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
      have hu : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).2 hcop_m
      exact ZMod.mul_inv_of_unit 2 hu
    have hmul_d : (2 : ZMod d)⁻¹ * (2 : ZMod d) = 1 := by
      have hu : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).2 hcop_d
      rw [mul_comm]
      exact ZMod.mul_inv_of_unit 2 hu
    have hmap : (2 : ZMod d) * ZMod.castHom hd (ZMod d) (2 : ZMod m)⁻¹ = 1 := by
      have h := congrArg (ZMod.castHom hd (ZMod d)) hmul_m
      rwa [map_mul, map_ofNat, map_one] at h
    calc ZMod.castHom hd (ZMod d) (2 : ZMod m)⁻¹
        = 1 * ZMod.castHom hd (ZMod d) (2 : ZMod m)⁻¹ := (one_mul _).symm
      _ = ((2 : ZMod d)⁻¹ * (2 : ZMod d)) * ZMod.castHom hd (ZMod d) (2 : ZMod m)⁻¹ := by
          rw [hmul_d]
      _ = (2 : ZMod d)⁻¹ * ((2 : ZMod d) * ZMod.castHom hd (ZMod d) (2 : ZMod m)⁻¹) := by ring
      _ = (2 : ZMod d)⁻¹ * 1 := by rw [hmap]
      _ = (2 : ZMod d)⁻¹ := mul_one _
  | succ i ih =>
    change ZMod.castHom hd (ZMod d) (S m i ^ 2 - 2) = S d i ^ 2 - 2
    rw [map_sub, map_pow, map_ofNat, ih]

/-- CRT projection corollary: if `S (W p) (p - 1) = S (W p) 0`, then `S q (p - 1) = S q 0`
    for every prime divisor `q ∣ W p`. -/
theorem S_mod_prime_dvd_W {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hqW : q ∣ W p) (hS : S (W p) (p - 1) = S (W p) 0) :
    S q (p - 1) = S q 0 := by
  have h1 := congrArg (ZMod.castHom hqW (ZMod q)) hS
  rwa [S_map_castHom hqW (W_odd hp hp3) (p - 1), S_map_castHom hqW (W_odd hp hp3) 0] at h1

/-- Split-prime multiplicative-order characterization: when `q ≥ 5` is prime and `-7` is a square
    in `ZMod q` with root `α + α⁻¹ = S q 0`, `S q (p - 1) = S q 0` holds iff
    `α ^ (2 ^ (p - 1)) = α` or `α ^ (2 ^ (p - 1)) = α⁻¹`. -/
theorem S_eq_S0_iff_pow_eq_self_or_inv {q p : ℕ} [Fact q.Prime] {α : ZMod q}
    (hα_ne : α ≠ 0) (hsum : S q 0 = α + α⁻¹) :
    S q (p - 1) = S q 0 ↔ α ^ (2 ^ (p - 1)) = α ∨ α ^ (2 ^ (p - 1)) = α⁻¹ := by
  rw [S_eq_pow_add_inv_pow (mul_inv_cancel₀ hα_ne) hsum (p - 1), hsum]
  set β := α ^ (2 ^ (p - 1))
  have hβ_ne : β ≠ 0 := pow_ne_zero _ hα_ne
  have hinv : (α⁻¹) ^ (2 ^ (p - 1)) = β⁻¹ := inv_pow α (2 ^ (p - 1))
  rw [hinv]
  constructor
  · intro heq
    have hfac : (β - α) * (β - α⁻¹) = 0 := by
      have hmul : β * (β + β⁻¹) = β * (α + α⁻¹) := congrArg (β * ·) heq
      rw [mul_add, mul_inv_cancel₀ hβ_ne] at hmul
      have hα1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_ne
      linear_combination hmul + hα1
    rcases mul_eq_zero.1 hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h2)
  · rintro (h | h)
    · rw [h]
    · rw [h, inv_inv, add_comm]

/-- Any non-squarefree `W p` has a prime `q` with `q ^ 2 ∣ W p`, `2 * p ∣ q - 1`,
    and `2 ^ (q - 1) ≡ 1 [MOD q ^ 2]`. -/
theorem exists_wieferich_of_not_squarefree {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hnsq : ¬ Squarefree (W p)) :
    ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ W p ∧ 2 * p ∣ q - 1 ∧ 2 ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have hW_ne : W p ≠ 0 := by have := W_ge_eleven hp hp3; omega
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  rcases hnsq with ⟨q, hq, hq2⟩
  have hq2' : q ^ 2 ∣ W p := by simpa [sq] using hq2
  have hqW : q ∣ W p := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2'
  exact ⟨q, hq, hq2', two_mul_prime_dvd_pred hp hp3 hq hqW,
    wieferich_of_sq_dvd_W hp hp3 hq hq2'⟩

/-! ## Section 4: Exact-Equivalence 3-Step Reduction Hypotheses & Main Assembly -/

/-- `H1` (Non-Squarefree / Base-2 Wieferich Wagstaff Regime):
    no prime `p > 3` has `S (W p) (p - 1) = S (W p) 0` when `W p` has a repeated prime divisor `q`
    (which unconditionally satisfies `2 * p ∣ q - 1`, `2 ^ (q - 1) ≡ 1 [MOD q ^ 2]`, and
    `S q (p - 1) = S q 0`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p →
    (∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ W p ∧ 2 * p ∣ q - 1 ∧ 2 ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    S (W p) (p - 1) ≠ S (W p) 0

/-- `H2` (Totally Split Squarefree Composite Regime in `ℚ(√-7)`):
    no prime `p > 3` has `S (W p) (p - 1) = S (W p) 0` when `W p` is squarefree, composite, and
    every prime divisor `q ∣ W p` splits in `ℚ(√-7)` (`IsSquare (-7 : ZMod q)`, with `2 * p ∣ q - 1`
    and `S q (p - 1) = S q 0`). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → Squarefree (W p) → ¬ (W p).Prime →
    (∀ q : ℕ, q.Prime → q ∣ W p → IsSquare (-7 : ZMod q) ∧ 2 * p ∣ q - 1 ∧ S q (p - 1) = S q 0) →
    S (W p) (p - 1) ≠ S (W p) 0

/-- `H3` (Inert-Factor Squarefree Composite Regime in `ℚ(√-7)`):
    no prime `p > 3` has `S (W p) (p - 1) = S (W p) 0` when `W p` is squarefree, composite, and
    some prime divisor `q ∣ W p` is inert in `ℚ(√-7)` (`¬ IsSquare (-7 : ZMod q)`, with
    `2 * p ∣ q - 1` and `S q (p - 1) = S q 0`). -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → Squarefree (W p) → ¬ (W p).Prime →
    (∃ q : ℕ, q.Prime ∧ q ∣ W p ∧ ¬ IsSquare (-7 : ZMod q) ∧ 2 * p ∣ q - 1 ∧ S q (p - 1) = S q 0) →
    S (W p) (p - 1) ≠ S (W p) 0

/-- Non-strengthening certification: `main` implies `H1 ∧ H2 ∧ H3`. -/
theorem main_implies : type_of% @OMA.S_oeis_a000978_c2.main → H1 ∧ H2 ∧ H3 := by
  intro hmain
  refine ⟨?_, ?_, ?_⟩
  · rintro p hp hp3 ⟨q, hq, hq2, _, _⟩ hS
    have hWp : (W p).Prime := (hmain p hp hp3).2 hS
    have hq_dvd : q ∣ W p := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2
    have hq_eq : q = W p := (Nat.prime_dvd_prime_iff_eq hq hWp).1 hq_dvd
    rw [hq_eq] at hq2
    have hle := Nat.le_of_dvd (by have := W_ge_eleven hp hp3; omega) hq2
    have hge := W_ge_eleven hp hp3
    nlinarith
  · intro p hp hp3 _ hnp _ hS
    exact hnp ((hmain p hp hp3).2 hS)
  · intro p hp hp3 _ hnp _ hS
    exact hnp ((hmain p hp hp3).2 hS)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000978_c2.main := by
  intro h1 h2 h3 p hp hp3
  constructor
  · exact vrba_reix_necessity hp hp3
  · intro hS
    by_contra hnp
    by_cases hsq : Squarefree (W p)
    · by_cases hall : ∀ q : ℕ, q.Prime → q ∣ W p → IsSquare (-7 : ZMod q)
      · exact h2 p hp hp3 hsq hnp
          (fun q hq hqW => ⟨hall q hq hqW, two_mul_prime_dvd_pred hp hp3 hq hqW,
            S_mod_prime_dvd_W hp hp3 hqW hS⟩) hS
      · push Not at hall
        rcases hall with ⟨q, hq, hqW, hnsq7⟩
        exact h3 p hp hp3 hsq hnp
          ⟨q, hq, hqW, hnsq7, two_mul_prime_dvd_pred hp hp3 hq hqW,
            S_mod_prime_dvd_W hp hp3 hqW hS⟩ hS
    · exact h1 p hp hp3 (exists_wieferich_of_not_squarefree hp hp3 hsq) hS

/-- Exact equivalence certification: `main ↔ H1 ∧ H2 ∧ H3`. -/
theorem main_iff : type_of% @OMA.S_oeis_a000978_c2.main ↔ H1 ∧ H2 ∧ H3 :=
  ⟨main_implies, fun ⟨h1, h2, h3⟩ => main h1 h2 h3⟩

end OMA.R_oeis_a000978_c2_R1
