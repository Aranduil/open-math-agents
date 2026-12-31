import OMAStatements.S_stern_shifted_hankel_determinants_nonvanishing

-- Credit: @chelindos-eng
-- Source: Guo-Niu Han, arXiv:2612.26228, Conjecture 5.1.

/-!
# Eisenstein-square reduction of the shifted Stern Hankel determinant conjecture

For Stern's diatomic sequence `s(0) = 0, s(1) = 1, s(2m) = s(m), s(2m+1) = s(m) + s(m+1)`,
write `H_n(S) = det (s(i+j))_{0 ≤ i,j < n}`, `H_n(G) = det (s(i+j+1))_{0 ≤ i,j < n}`,
and `H_n(S^(2)) = det (s(i+j+2))_{0 ≤ i,j < n}`.

This reduction proves:
1. Nonvanishing for `n = 1, 5` and all `n ≡ 2, 3 (mod 4)` via a `2 × 2` Schur complement
   over `ℤ` reducing `H_{2+m}(G)` to `H_m(q_4) mod 2` and an explicit unimodular
   upper-triangularization over `ZMod 2`.
2. Exact integer even-odd block-Schur determinant identities relating `S`, `G`, `S^(2)`,
   `T_0(k) = s(k)+s(k+1)+s(k+2)`, and `T_1(k) = s(k+1)+s(k+2)+s(k+3)` for all `m ≥ 1`:
     - `H_{2m+1}(S)     = (-1)^m H_{m+1}(S) H_m(T_0)`
     - `H_{2m+1}(S^(2)) = (-1)^m H_{m+1}(G) H_m(T_1)`
     - `H_{2m+1}(G)     = H_{m+1}(S) H_m(T_1) + H_{m+1}(G) H_m(T_0) = X + Y`
     - `H_{2m}(G)       = H_m(G) H_m(T_0) + H_{m+1}(S) H_{m-1}(T_1) = U + V`
3. Unconditional Desnanot-Jacobi on `H_{n+1}(S)` over `ℤ` (proved via `Polynomial ℤ`),
   yielding the exact Eisenstein-norm identities:
     - `H_{2m}(S) * H_{2m}(S^(2))     = U^2 + U*V + V^2`
     - `-(H_{2m+2}(S) * H_{2m}(S^(2))) = X^2 + X*Y + Y^2`
   Therefore any hypothetical zero `H_{4a}(G) = 0` forces `H_{4a}(S) * H_{4a}(S^(2))`
   to be a perfect square in `ℤ`, and any hypothetical zero `H_{4a+1}(G) = 0` forces
   `-(H_{4a+2}(S) * H_{4a}(S^(2)))` to be a perfect square in `ℤ`.

The residual hypotheses `H1` and `H2` assert nonvanishing of `H_{4a}(G)` and `H_{4a+1}(G)`
(`a ≥ 2`) under these exact integer perfect-square obstructions.
-/

namespace OMA.R_stern_shifted_hankel_determinants_nonvanishing_R2

open scoped Matrix Polynomial
open OMA.S_stern_shifted_hankel_determinants_nonvanishing (stern)

private lemma stern_zero : stern 0 = 0 := by rw [stern]
private lemma stern_one : stern 1 = 1 := by rw [stern]

private lemma stern_two_mul : ∀ m : ℕ, stern (2 * m) = stern m
  | 0 => rfl
  | m + 1 => by
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h1, stern]
    have h2 : (2 * m + 2) % 2 = 0 := by omega
    have h3 : (2 * m + 2) / 2 = m + 1 := by omega
    simp [h2, h3]

private lemma stern_two_mul_add_one : ∀ m : ℕ, stern (2 * m + 1) = stern m + stern (m + 1)
  | 0 => by simp [stern_zero, stern_one]
  | m + 1 => by
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, stern]
    have h3 : ((2 * m + 1) + 2) / 2 = m + 1 := by omega
    simp [h3]

private def g (k : ℕ) : ℕ := stern (k + 1)

private lemma g_zero : g 0 = 1 := by simp [g, stern_one]

private lemma g_two_mul_add_one (k : ℕ) : g (2 * k + 1) = g k := by
  unfold g
  have h : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [h, stern_two_mul]

private lemma g_two_mul_add_two (k : ℕ) : g (2 * k + 2) = g k + g (k + 1) := by
  unfold g
  have h : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by omega
  rw [h, stern_two_mul_add_one]

private lemma g_one : g 1 = 1 := by
  have := g_two_mul_add_one 0; simpa [g_zero] using this
private lemma g_two : g 2 = 2 := by
  have := g_two_mul_add_two 0; simpa [g_zero, g_one] using this
private lemma g_three : g 3 = 1 := by
  have := g_two_mul_add_one 1; simpa [g_one] using this
private lemma g_four : g 4 = 3 := by
  have := g_two_mul_add_two 1; simpa [g_one, g_two] using this
private lemma g_five : g 5 = 2 := by
  have := g_two_mul_add_one 2; simpa [g_two] using this
private lemma g_six : g 6 = 3 := by
  have := g_two_mul_add_two 2; simpa [g_two, g_three] using this
private lemma g_seven : g 7 = 1 := by
  have := g_two_mul_add_one 3; simpa [g_three] using this
private lemma g_eight : g 8 = 4 := by
  have := g_two_mul_add_two 3; simpa [g_three, g_four] using this

private lemma g_mod_two (k : ℕ) : g k % 2 = if k % 3 = 2 then 0 else 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k'
    · simp [g_zero]
    · rcases Nat.even_or_odd k' with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hk : k' + 1 = 2 * m + 1 := by omega
        rw [hk, g_two_mul_add_one, ih m (by omega)]
        have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hm3 with h | h | h <;> simp [Nat.add_mod, Nat.mul_mod, h]
      · have hk : k' + 1 = 2 * m + 2 := by omega
        rw [hk, g_two_mul_add_two, Nat.add_mod, ih m (by omega), ih (m + 1) (by omega)]
        have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hm3 with h | h | h <;> simp [Nat.add_mod, Nat.mul_mod, h]

private lemma g_triple_even (k : ℕ) : (g (k + 2) + g (k + 1) + g k) % 2 = 0 := by
  have h0 := g_mod_two k
  have h1 := g_mod_two (k + 1)
  have h2 := g_mod_two (k + 2)
  have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk3 with h | h | h <;> simp [Nat.add_mod, h] at h0 h1 h2 <;> omega

private def bHalf (k : ℕ) : ℤ := (((g (k + 2) + g (k + 1) + g k) / 2 : ℕ) : ℤ)

private lemma two_mul_bHalf (k : ℕ) :
    2 * bHalf k = (g (k + 2) : ℤ) + (g (k + 1) : ℤ) + (g k : ℤ) := by
  unfold bHalf
  have he := g_triple_even k
  omega

private def q4 (k : ℕ) : ℤ := bHalf (k + 2) + bHalf (k + 1) + bHalf k

private lemma two_mul_q4 (k : ℕ) :
    2 * q4 k = (g (k + 4) : ℤ) + 2 * (g (k + 3) : ℤ) + 3 * (g (k + 2) : ℤ) +
      2 * (g (k + 1) : ℤ) + (g k : ℤ) := by
  unfold q4
  linarith [two_mul_bHalf (k + 2), two_mul_bHalf (k + 1), two_mul_bHalf k]

private lemma q4_0 : q4 0 = 7 := by
  have h := two_mul_q4 0
  simp only [Nat.zero_add, g_zero, g_one, g_two, g_three, g_four] at h
  omega

private lemma q4_1 : q4 1 = 8 := by
  have h := two_mul_q4 1
  change 2 * q4 1 = (g 5 : ℤ) + 2 * (g 4 : ℤ) + 3 * (g 3 : ℤ) + 2 * (g 2 : ℤ) + (g 1 : ℤ) at h
  simp only [g_one, g_two, g_three, g_four, g_five] at h
  omega

private lemma q4_2 : q4 2 = 10 := by
  have h := two_mul_q4 2
  change 2 * q4 2 = (g 6 : ℤ) + 2 * (g 5 : ℤ) + 3 * (g 4 : ℤ) + 2 * (g 3 : ℤ) + (g 2 : ℤ) at h
  simp only [g_two, g_three, g_four, g_five, g_six] at h
  omega

private lemma q4_3 : q4 3 = 10 := by
  have h := two_mul_q4 3
  change 2 * q4 3 = (g 7 : ℤ) + 2 * (g 6 : ℤ) + 3 * (g 5 : ℤ) + 2 * (g 4 : ℤ) + (g 3 : ℤ) at h
  simp only [g_three, g_four, g_five, g_six, g_seven] at h
  omega

private lemma q4_4 : q4 4 = 11 := by
  have h := two_mul_q4 4
  change 2 * q4 4 = (g 8 : ℤ) + 2 * (g 7 : ℤ) + 3 * (g 6 : ℤ) + 2 * (g 5 : ℤ) + (g 4 : ℤ) at h
  simp only [g_four, g_five, g_six, g_seven, g_eight] at h
  omega

private lemma q4_triple_odd_int (k : ℕ) :
    q4 (2 * k + 3) + q4 (2 * k + 2) + q4 (2 * k + 1) =
      2 * ((g (k + 3) : ℤ) + 4 * (g (k + 2) : ℤ) + 4 * (g (k + 1) : ℤ) + (g k : ℤ)) := by
  have h1 := two_mul_q4 (2 * k + 3)
  have h2 := two_mul_q4 (2 * k + 2)
  have h3 := two_mul_q4 (2 * k + 1)
  have e7 : g (2 * k + 7) = g (k + 3) := by
    have : 2 * k + 7 = 2 * (k + 3) + 1 := by omega
    rw [this, g_two_mul_add_one]
  have e6 : g (2 * k + 6) = g (k + 2) + g (k + 3) := by
    have : 2 * k + 6 = 2 * (k + 2) + 2 := by omega
    rw [this, g_two_mul_add_two]
  have e5 : g (2 * k + 5) = g (k + 2) := by
    have : 2 * k + 5 = 2 * (k + 2) + 1 := by omega
    rw [this, g_two_mul_add_one]
  have e4 : g (2 * k + 4) = g (k + 1) + g (k + 2) := by
    have : 2 * k + 4 = 2 * (k + 1) + 2 := by omega
    rw [this, g_two_mul_add_two]
  have e3 : g (2 * k + 3) = g (k + 1) := by
    have : 2 * k + 3 = 2 * (k + 1) + 1 := by omega
    rw [this, g_two_mul_add_one]
  have e2 : g (2 * k + 2) = g k + g (k + 1) := g_two_mul_add_two k
  have e1 : g (2 * k + 1) = g k := g_two_mul_add_one k
  have hnorm : 2 * k + 3 + 4 = 2 * k + 7 ∧ 2 * k + 3 + 3 = 2 * k + 6 ∧
      2 * k + 3 + 2 = 2 * k + 5 ∧ 2 * k + 3 + 1 = 2 * k + 4 ∧
      2 * k + 2 + 4 = 2 * k + 6 ∧ 2 * k + 2 + 3 = 2 * k + 5 ∧
      2 * k + 2 + 2 = 2 * k + 4 ∧ 2 * k + 2 + 1 = 2 * k + 3 ∧
      2 * k + 1 + 4 = 2 * k + 5 ∧ 2 * k + 1 + 3 = 2 * k + 4 ∧
      2 * k + 1 + 2 = 2 * k + 3 ∧ 2 * k + 1 + 1 = 2 * k + 2 := by omega
  simp only [hnorm, e7, e6, e5, e4, e3, e2, e1, Nat.cast_add] at h1 h2 h3
  linarith

private lemma q4_triple_even_int (k : ℕ) :
    q4 (2 * k + 4) + q4 (2 * k + 3) + q4 (2 * k + 2) =
      q4 k + 2 * (2 * (g (k + 3) : ℤ) + 4 * (g (k + 2) : ℤ) + 2 * (g (k + 1) : ℤ)) := by
  have h1 := two_mul_q4 (2 * k + 4)
  have h2 := two_mul_q4 (2 * k + 3)
  have h3 := two_mul_q4 (2 * k + 2)
  have h0 := two_mul_q4 k
  have e8 : g (2 * k + 8) = g (k + 3) + g (k + 4) := by
    have : 2 * k + 8 = 2 * (k + 3) + 2 := by omega
    rw [this, g_two_mul_add_two]
  have e7 : g (2 * k + 7) = g (k + 3) := by
    have : 2 * k + 7 = 2 * (k + 3) + 1 := by omega
    rw [this, g_two_mul_add_one]
  have e6 : g (2 * k + 6) = g (k + 2) + g (k + 3) := by
    have : 2 * k + 6 = 2 * (k + 2) + 2 := by omega
    rw [this, g_two_mul_add_two]
  have e5 : g (2 * k + 5) = g (k + 2) := by
    have : 2 * k + 5 = 2 * (k + 2) + 1 := by omega
    rw [this, g_two_mul_add_one]
  have e4 : g (2 * k + 4) = g (k + 1) + g (k + 2) := by
    have : 2 * k + 4 = 2 * (k + 1) + 2 := by omega
    rw [this, g_two_mul_add_two]
  have e3 : g (2 * k + 3) = g (k + 1) := by
    have : 2 * k + 3 = 2 * (k + 1) + 1 := by omega
    rw [this, g_two_mul_add_one]
  have e2 : g (2 * k + 2) = g k + g (k + 1) := g_two_mul_add_two k
  have hnorm : 2 * k + 4 + 4 = 2 * k + 8 ∧ 2 * k + 4 + 3 = 2 * k + 7 ∧
      2 * k + 4 + 2 = 2 * k + 6 ∧ 2 * k + 4 + 1 = 2 * k + 5 ∧
      2 * k + 3 + 4 = 2 * k + 7 ∧ 2 * k + 3 + 3 = 2 * k + 6 ∧
      2 * k + 3 + 2 = 2 * k + 5 ∧ 2 * k + 3 + 1 = 2 * k + 4 ∧
      2 * k + 2 + 4 = 2 * k + 6 ∧ 2 * k + 2 + 3 = 2 * k + 5 ∧
      2 * k + 2 + 2 = 2 * k + 4 ∧ 2 * k + 2 + 1 = 2 * k + 3 := by omega
  simp only [hnorm, e8, e7, e6, e5, e4, e3, e2, Nat.cast_add] at h1 h2 h3
  linarith

private def q4Mod2 (k : ℕ) : ZMod 2 := (q4 k : ZMod 2)

private lemma q4Mod2_0 : q4Mod2 0 = 1 := by simp [q4Mod2, q4_0]; decide
private lemma q4Mod2_1 : q4Mod2 1 = 0 := by simp [q4Mod2, q4_1]; decide
private lemma q4Mod2_2 : q4Mod2 2 = 0 := by simp [q4Mod2, q4_2]; decide
private lemma q4Mod2_3 : q4Mod2 3 = 0 := by simp [q4Mod2, q4_3]; decide
private lemma q4Mod2_4 : q4Mod2 4 = 1 := by simp [q4Mod2, q4_4]; decide

private lemma two_zmod2 : (2 : ZMod 2) = 0 := by decide

private lemma q4Mod2_triple_odd (k : ℕ) :
    q4Mod2 (2 * k + 3) + q4Mod2 (2 * k + 2) + q4Mod2 (2 * k + 1) = 0 := by
  unfold q4Mod2
  have h := congrArg (Int.cast : ℤ → ZMod 2) (q4_triple_odd_int k)
  push_cast at h
  rw [two_zmod2, zero_mul] at h
  exact h

private lemma q4Mod2_triple_even (k : ℕ) :
    q4Mod2 (2 * k + 4) + q4Mod2 (2 * k + 3) + q4Mod2 (2 * k + 2) = q4Mod2 k := by
  unfold q4Mod2
  have h := congrArg (Int.cast : ℤ → ZMod 2) (q4_triple_even_int k)
  push_cast at h
  rw [two_zmod2, zero_mul, add_zero] at h
  exact h

/-! ### Power series functional equation over `ZMod 2` -/

private noncomputable def Fps : PowerSeries (ZMod 2) := PowerSeries.mk q4Mod2
private noncomputable def Wps : PowerSeries (ZMod 2) := PowerSeries.mk fun k => q4Mod2 (k + 4)

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

private lemma coeff_sq_zmod2 (P : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (P ^ 2) = if n % 2 = 0 then PowerSeries.coeff (n / 2) P else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let S : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal n
  let f : ℕ × ℕ → ZMod 2 := fun p => PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 P
  have hsplit : ∑ p ∈ S, f p =
      (∑ p ∈ S.filter (fun p => p.1 = p.2), f p) +
      (∑ p ∈ S.filter (fun p => p.1 ≠ p.2), f p) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hne : ∑ p ∈ S.filter (fun p => p.1 ≠ p.2), f p = 0 := by
    have hsplit2 : ∑ p ∈ S.filter (fun p => p.1 ≠ p.2), f p =
        (∑ p ∈ (S.filter (fun p => p.1 ≠ p.2)).filter (fun p => p.1 < p.2), f p) +
        (∑ p ∈ (S.filter (fun p => p.1 ≠ p.2)).filter (fun p => ¬ p.1 < p.2), f p) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit2]
    have heq : ∑ p ∈ (S.filter (fun p => p.1 ≠ p.2)).filter (fun p => ¬ p.1 < p.2), f p =
        ∑ p ∈ (S.filter (fun p => p.1 ≠ p.2)).filter (fun p => p.1 < p.2), f p := by
      refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
          Prod.fst_swap, Prod.snd_swap] at hp ⊢
        omega
      · intro p1 _ p2 _ h
        exact Prod.swap_injective h
      · intro p hp
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
          Prod.fst_swap, Prod.snd_swap] at hp ⊢
        omega
      · intro p _
        simp only [f, Prod.fst_swap, Prod.snd_swap, mul_comm]
    rw [heq, zmod2_add_self]
  rw [hsplit, hne, add_zero]
  split_ifs with h
  · have hfilt : S.filter (fun p => p.1 = p.2) = {(n / 2, n / 2)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hfilt, Finset.sum_singleton]
    exact zmod2_mul_self _
  · have hfilt : S.filter (fun p => p.1 = p.2) = ∅ := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false]
      omega
    rw [hfilt, Finset.sum_empty]

private lemma coeff_X_pow_mul' (d : ℕ) (P : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ d * P) =
      if d ≤ n then PowerSeries.coeff (n - d) P else 0 := by
  exact PowerSeries.coeff_X_pow_mul' P d n

private lemma Fps_add_one_eq : Fps + 1 = PowerSeries.X ^ 4 * Wps := by
  ext n
  rw [map_add, coeff_X_pow_mul']
  simp only [Fps, Wps, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n < 4
  · interval_cases n
    · simp [q4Mod2_0]; decide
    · simp [q4Mod2_1]
    · simp [q4Mod2_2]
    · simp [q4Mod2_3]
  · have h4 : 4 ≤ n := by omega
    have h0 : n ≠ 0 := by omega
    simp only [h4, h0, ↓reduceIte, add_zero]
    congr 1; omega

private lemma Fps_quad_eq :
    (1 + PowerSeries.X + PowerSeries.X ^ 2) * (Fps + 1) = PowerSeries.X ^ 4 * Fps ^ 2 := by
  ext n
  have hlhs : (1 + PowerSeries.X + PowerSeries.X ^ 2) * (Fps + 1) =
      (Fps + 1) + PowerSeries.X ^ 1 * (Fps + 1) + PowerSeries.X ^ 2 * (Fps + 1) := by ring
  rw [hlhs, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
  have hF1 : ∀ k, PowerSeries.coeff k (Fps + 1) = q4Mod2 k + (if k = 0 then 1 else 0) := by
    intro k
    simp [Fps, PowerSeries.coeff_one]
  by_cases hn : n < 4
  · interval_cases n
    · simp [hF1, q4Mod2_0]; decide
    · simp [hF1, q4Mod2_0, q4Mod2_1]; decide
    · simp [hF1, q4Mod2_0, q4Mod2_1, q4Mod2_2]; decide
    · simp [hF1, q4Mod2_1, q4Mod2_2, q4Mod2_3]
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
    have h1 : 1 ≤ n' + 4 := by omega
    have h2 : 2 ≤ n' + 4 := by omega
    have h4 : 4 ≤ n' + 4 := by omega
    rw [if_pos h1, if_pos h2, if_pos h4]
    have e1 : n' + 4 - 1 = n' + 3 := by omega
    have e2 : n' + 4 - 2 = n' + 2 := by omega
    have e4 : n' + 4 - 4 = n' := by omega
    rw [e1, e2, e4, hF1, hF1, hF1]
    have nz4 : n' + 4 ≠ 0 := by omega
    have nz3 : n' + 3 ≠ 0 := by omega
    have nz2 : n' + 2 ≠ 0 := by omega
    rw [if_neg nz4, if_neg nz3, if_neg nz2, add_zero, add_zero, add_zero, coeff_sq_zmod2]
    rcases Nat.even_or_odd n' with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : n' = 2 * k := by omega
      subst hk2
      have hev : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      rw [if_pos hev, hdiv]
      simp only [Fps, PowerSeries.coeff_mk]
      exact q4Mod2_triple_even k
    · have hk2 : n' = 2 * k + 1 := by omega
      subst hk2
      have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
      rw [if_neg hodd]
      have hq := q4Mod2_triple_odd (k + 1)
      have ea : 2 * (k + 1) + 3 = 2 * k + 1 + 4 := by omega
      have eb : 2 * (k + 1) + 2 = 2 * k + 1 + 3 := by omega
      have ec : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
      rw [ea, eb, ec] at hq
      exact hq

/-! ### 2-periodic orthogonal polynomial sequence `A_j, B_j, C_j, D_j` over `ZMod 2` -/

private noncomputable def AB : ℕ → PowerSeries (ZMod 2) × PowerSeries (ZMod 2)
  | 0 => (1, 1)
  | j + 1 =>
    let (a, b) := AB j
    let a' := (1 + PowerSeries.X + PowerSeries.X ^ 2) * b + PowerSeries.X ^ 4 * a
    (a', a' + PowerSeries.X ^ 4 * b)

private noncomputable def CD : ℕ → PowerSeries (ZMod 2) × PowerSeries (ZMod 2)
  | 0 => (0, 1)
  | j + 1 =>
    let (c, d) := CD j
    let c' := (1 + PowerSeries.X + PowerSeries.X ^ 2) * d + PowerSeries.X ^ 4 * c
    (c', c' + PowerSeries.X ^ 4 * d)

private noncomputable def Aps (j : ℕ) : PowerSeries (ZMod 2) := (AB j).1
private noncomputable def Bps (j : ℕ) : PowerSeries (ZMod 2) := (AB j).2
private noncomputable def Cps (j : ℕ) : PowerSeries (ZMod 2) := (CD j).1
private noncomputable def Dps (j : ℕ) : PowerSeries (ZMod 2) := (CD j).2

private lemma Aps_zero : Aps 0 = 1 := rfl
private lemma Bps_zero : Bps 0 = 1 := rfl
private lemma Cps_zero : Cps 0 = 0 := rfl
private lemma Dps_zero : Dps 0 = 1 := rfl

private lemma Aps_succ (j : ℕ) :
    Aps (j + 1) = (1 + PowerSeries.X + PowerSeries.X ^ 2) * Bps j + PowerSeries.X ^ 4 * Aps j := rfl
private lemma Bps_succ (j : ℕ) :
    Bps (j + 1) = Aps (j + 1) + PowerSeries.X ^ 4 * Bps j := rfl
private lemma Cps_succ (j : ℕ) :
    Cps (j + 1) = (1 + PowerSeries.X + PowerSeries.X ^ 2) * Dps j + PowerSeries.X ^ 4 * Cps j := rfl
private lemma Dps_succ (j : ℕ) :
    Dps (j + 1) = Cps (j + 1) + PowerSeries.X ^ 4 * Dps j := rfl

private lemma AB_coeff_zero (j : ℕ) :
    PowerSeries.coeff 0 (Aps j) = 1 ∧ PowerSeries.coeff 0 (Bps j) = 1 := by
  induction j with
  | zero => simp [Aps_zero, Bps_zero]
  | succ j ih =>
    have hA : PowerSeries.coeff 0 (Aps (j + 1)) = 1 := by
      rw [Aps_succ]
      have h : (1 + PowerSeries.X + PowerSeries.X ^ 2) * Bps j + PowerSeries.X ^ 4 * Aps j =
          Bps j + PowerSeries.X ^ 1 * Bps j + PowerSeries.X ^ 2 * Bps j + PowerSeries.X ^ 4 * Aps j := by
        ring
      rw [h, map_add, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
      simp [ih.2]
    refine ⟨hA, ?_⟩
    rw [Bps_succ, map_add, coeff_X_pow_mul']
    simp [hA]

private lemma AB_coeff_eq_zero (j : ℕ) :
    (∀ k, 4 * j < k → PowerSeries.coeff k (Aps j) = 0) ∧
    (∀ k, 4 * j < k → PowerSeries.coeff k (Bps j) = 0) := by
  induction j with
  | zero =>
    constructor <;> intro k hk <;> simp [Aps_zero, Bps_zero, PowerSeries.coeff_one, Nat.ne_of_gt hk]
  | succ j ih =>
    have hA : ∀ k, 4 * (j + 1) < k → PowerSeries.coeff k (Aps (j + 1)) = 0 := by
      intro k hk
      rw [Aps_succ]
      have h : (1 + PowerSeries.X + PowerSeries.X ^ 2) * Bps j + PowerSeries.X ^ 4 * Aps j =
          Bps j + PowerSeries.X ^ 1 * Bps j + PowerSeries.X ^ 2 * Bps j + PowerSeries.X ^ 4 * Aps j := by
        ring
      rw [h, map_add, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
      rw [ih.2 k (by omega)]
      split_ifs
      · rw [ih.2 (k - 1) (by omega), ih.2 (k - 2) (by omega), ih.1 (k - 4) (by omega)]
        simp
      all_goals omega
    refine ⟨hA, ?_⟩
    intro k hk
    rw [Bps_succ, map_add, coeff_X_pow_mul', hA k hk]
    split_ifs
    · rw [ih.2 (k - 4) (by omega), add_zero]
    · omega

private lemma CD_coeff_eq_zero (j : ℕ) :
    (∀ k, 4 * j ≤ k → PowerSeries.coeff k (Cps j) = 0) ∧
    (∀ k, 4 * j + 1 ≤ k → PowerSeries.coeff k (Dps j) = 0) := by
  induction j with
  | zero =>
    refine ⟨fun k _ => by simp [Cps_zero], fun k hk => ?_⟩
    simp [Dps_zero, PowerSeries.coeff_one, show k ≠ 0 by omega]
  | succ j ih =>
    have hC : ∀ k, 4 * (j + 1) ≤ k → PowerSeries.coeff k (Cps (j + 1)) = 0 := by
      intro k hk
      rw [Cps_succ]
      have h : (1 + PowerSeries.X + PowerSeries.X ^ 2) * Dps j + PowerSeries.X ^ 4 * Cps j =
          Dps j + PowerSeries.X ^ 1 * Dps j + PowerSeries.X ^ 2 * Dps j + PowerSeries.X ^ 4 * Cps j := by
        ring
      rw [h, map_add, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
      rw [ih.2 k (by omega)]
      split_ifs
      · rw [ih.2 (k - 1) (by omega), ih.2 (k - 2) (by omega), ih.1 (k - 4) (by omega)]
        simp
      all_goals omega
    refine ⟨hC, ?_⟩
    intro k hk
    rw [Dps_succ, map_add, coeff_X_pow_mul', hC k (by omega)]
    split_ifs
    · rw [ih.2 (k - 4) (by omega), add_zero]
    · omega

private lemma AB_CD_identity (j : ℕ) :
    Aps j * Fps + Cps j = PowerSeries.X ^ (4 * j) * Fps * (Fps + 1) ^ j ∧
    Bps j * Fps + Dps j = PowerSeries.X ^ (4 * j) * (Fps + 1) ^ (j + 1) := by
  induction j with
  | zero =>
    simp [Aps_zero, Bps_zero, Cps_zero, Dps_zero]
  | succ j ih =>
    have hA : Aps (j + 1) * Fps + Cps (j + 1) =
        PowerSeries.X ^ (4 * (j + 1)) * Fps * (Fps + 1) ^ (j + 1) := by
      calc Aps (j + 1) * Fps + Cps (j + 1)
          = (1 + PowerSeries.X + PowerSeries.X ^ 2) * (Bps j * Fps + Dps j) +
              PowerSeries.X ^ 4 * (Aps j * Fps + Cps j) := by
            rw [Aps_succ, Cps_succ]; ring
        _ = (1 + PowerSeries.X + PowerSeries.X ^ 2) * (PowerSeries.X ^ (4 * j) * (Fps + 1) ^ (j + 1)) +
              PowerSeries.X ^ 4 * (PowerSeries.X ^ (4 * j) * Fps * (Fps + 1) ^ j) := by
            rw [ih.1, ih.2]
        _ = PowerSeries.X ^ (4 * j) * (Fps + 1) ^ j *
              ((1 + PowerSeries.X + PowerSeries.X ^ 2) * (Fps + 1) + PowerSeries.X ^ 4 * Fps) := by
            ring
        _ = PowerSeries.X ^ (4 * j) * (Fps + 1) ^ j *
              (PowerSeries.X ^ 4 * Fps ^ 2 + PowerSeries.X ^ 4 * Fps) := by
            rw [Fps_quad_eq]
        _ = PowerSeries.X ^ (4 * (j + 1)) * Fps * (Fps + 1) ^ (j + 1) := by
            have : 4 * (j + 1) = 4 * j + 4 := by omega
            rw [this, pow_add]; ring
    refine ⟨hA, ?_⟩
    calc Bps (j + 1) * Fps + Dps (j + 1)
        = (Aps (j + 1) * Fps + Cps (j + 1)) + PowerSeries.X ^ 4 * (Bps j * Fps + Dps j) := by
          rw [Bps_succ, Dps_succ]; ring
      _ = PowerSeries.X ^ (4 * (j + 1)) * Fps * (Fps + 1) ^ (j + 1) +
            PowerSeries.X ^ 4 * (PowerSeries.X ^ (4 * j) * (Fps + 1) ^ (j + 1)) := by
          rw [hA, ih.2]
      _ = PowerSeries.X ^ (4 * (j + 1)) * (Fps + 1) ^ (j + 1 + 1) := by
          have : 4 * (j + 1) = 4 * j + 4 := by omega
          rw [this, pow_add]; ring

private lemma Aps_mul_Fps_coeff (j n : ℕ) (hn : 4 * j ≤ n) :
    PowerSeries.coeff n (Aps j * Fps) =
      if n < 8 * j then 0
      else if n = 8 * j then 1
      else PowerSeries.coeff (n - 8 * j) (Fps * Wps ^ j) := by
  have hC : PowerSeries.coeff n (Cps j) = 0 := (CD_coeff_eq_zero j).1 n hn
  have h1 : PowerSeries.coeff n (Aps j * Fps) = PowerSeries.coeff n (Aps j * Fps + Cps j) := by
    rw [map_add, hC, add_zero]
  rw [h1, (AB_CD_identity j).1, Fps_add_one_eq]
  have hpow : PowerSeries.X ^ (4 * j) * Fps * (PowerSeries.X ^ 4 * Wps) ^ j =
      PowerSeries.X ^ (8 * j) * (Fps * Wps ^ j) := by
    rw [mul_pow, ← pow_mul]
    have : 4 * j + 4 * j = 8 * j := by omega
    calc PowerSeries.X ^ (4 * j) * Fps * (PowerSeries.X ^ (4 * j) * Wps ^ j)
        = (PowerSeries.X ^ (4 * j) * PowerSeries.X ^ (4 * j)) * (Fps * Wps ^ j) := by ring
      _ = PowerSeries.X ^ (8 * j) * (Fps * Wps ^ j) := by rw [← pow_add, this]
  rw [hpow, coeff_X_pow_mul']
  by_cases hlt : n < 8 * j
  · rw [if_neg (by omega), if_pos hlt]
  · rw [if_pos (by omega), if_neg hlt]
    by_cases heq : n = 8 * j
    · rw [if_pos heq, heq, Nat.sub_self]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow]
      have hF0 : PowerSeries.constantCoeff Fps = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [Fps, q4Mod2_0]
      have hW0 : PowerSeries.constantCoeff Wps = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [Wps, q4Mod2_4]
      rw [hF0, hW0, one_pow, mul_one]
    · rw [if_neg heq]

private lemma Bps_mul_Fps_coeff (j n : ℕ) (hn : 4 * j + 1 ≤ n) :
    PowerSeries.coeff n (Bps j * Fps) =
      if n < 8 * j + 4 then 0
      else if n = 8 * j + 4 then 1
      else PowerSeries.coeff (n - (8 * j + 4)) (Wps ^ (j + 1)) := by
  have hD : PowerSeries.coeff n (Dps j) = 0 := (CD_coeff_eq_zero j).2 n hn
  have h1 : PowerSeries.coeff n (Bps j * Fps) = PowerSeries.coeff n (Bps j * Fps + Dps j) := by
    rw [map_add, hD, add_zero]
  rw [h1, (AB_CD_identity j).2, Fps_add_one_eq]
  have hpow : PowerSeries.X ^ (4 * j) * (PowerSeries.X ^ 4 * Wps) ^ (j + 1) =
      PowerSeries.X ^ (8 * j + 4) * Wps ^ (j + 1) := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    have : 4 * j + 4 * (j + 1) = 8 * j + 4 := by omega
    rw [this]
  rw [hpow, coeff_X_pow_mul']
  by_cases hlt : n < 8 * j + 4
  · rw [if_neg (by omega), if_pos hlt]
  · rw [if_pos (by omega), if_neg hlt]
    by_cases heq : n = 8 * j + 4
    · rw [if_pos heq, heq, Nat.sub_self]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
      have hW0 : PowerSeries.constantCoeff Wps = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [Wps, q4Mod2_4]
      rw [hW0, one_pow]
    · rw [if_neg heq]

/-! ### Explicit unimodular triangularization of `H_m(q4 mod 2)` for `m ≡ 0, 1 (mod 4)` -/

private def hankelQ4Mod2 (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => q4Mod2 ((i : ℕ) + (j : ℕ))

private noncomputable def Lmat (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i t =>
    if (t : ℕ) ≤ (i : ℕ) then
      PowerSeries.coeff ((i : ℕ) - (t : ℕ))
        (if (i : ℕ) % 4 = 0 then Aps ((i : ℕ) / 4) else Bps ((i : ℕ) / 4))
    else 0

private lemma Lmat_det (m : ℕ) : (Lmat m).det = 1 := by
  have htri : (Lmat m).BlockTriangular (OrderDual.toDual : Fin m → (Fin m)ᵒᵈ) := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [Lmat, Matrix.of_apply]
    rw [if_neg (by omega)]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  simp only [Lmat, Matrix.of_apply, le_refl, ↓reduceIte, Nat.sub_self]
  split_ifs
  · exact (AB_coeff_zero _).1
  · exact (AB_coeff_zero _).2

private lemma Lmat_mul_hankelQ4Mod2_apply (m : ℕ) (i k : Fin m) :
    (Lmat m * hankelQ4Mod2 m) i k =
      PowerSeries.coeff ((i : ℕ) + (k : ℕ))
        ((if (i : ℕ) % 4 = 0 then Aps ((i : ℕ) / 4) else Bps ((i : ℕ) / 4)) * Fps) := by
  set Q := if (i : ℕ) % 4 = 0 then Aps ((i : ℕ) / 4) else Bps ((i : ℕ) / 4)
  have hQzero : ∀ a, (i : ℕ) < a → PowerSeries.coeff a Q = 0 := by
    intro a ha
    have h4 : 4 * ((i : ℕ) / 4) < a := by omega
    dsimp only [Q]
    split_ifs
    · exact (AB_coeff_eq_zero _).1 a h4
    · exact (AB_coeff_eq_zero _).2 a h4
  rw [Matrix.mul_apply, PowerSeries.coeff_mul]
  let S : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal ((i : ℕ) + (k : ℕ))
  have hrhs : ∑ p ∈ S, PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 Fps =
      ∑ p ∈ S.filter (fun p => p.1 ≤ (i : ℕ)),
        PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 Fps := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    simp only [Finset.mem_filter, not_and, not_le] at hnot
    rw [hQzero p.1 (hnot hp), zero_mul]
  change ∑ t : Fin m, Lmat m i t * hankelQ4Mod2 m t k =
      ∑ p ∈ S, PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 Fps
  rw [hrhs]
  have hlhs : ∑ t : Fin m, Lmat m i t * hankelQ4Mod2 m t k =
      ∑ t ∈ Finset.univ.filter (fun t : Fin m => (t : ℕ) ≤ (i : ℕ)),
        PowerSeries.coeff ((i : ℕ) - (t : ℕ)) Q * q4Mod2 ((t : ℕ) + (k : ℕ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin m => (t : ℕ) ≤ (i : ℕ))]
    have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin m => ¬ (t : ℕ) ≤ (i : ℕ)),
        Lmat m i t * hankelQ4Mod2 m t k = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Lmat, Matrix.of_apply, if_neg ht, zero_mul]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Lmat, hankelQ4Mod2, Matrix.of_apply, if_pos ht, Q]
  rw [hlhs]
  refine Finset.sum_bij (fun t _ => ((i : ℕ) - (t : ℕ), (t : ℕ) + (k : ℕ))) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.HasAntidiagonal.mem_antidiagonal] at ht ⊢
    omega
  · intro t1 ht1 t2 ht2 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hi := i.isLt
    refine ⟨⟨(i : ℕ) - p.1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · ext <;> dsimp <;> omega
  · intro t _
    simp [Fps, PowerSeries.coeff_mk]

private def swapPerm (m : ℕ) (hm : m % 4 = 0 ∨ m % 4 = 1) : Equiv.Perm (Fin m) where
  toFun i :=
    if h1 : (i : ℕ) % 4 = 1 then ⟨(i : ℕ) + 2, by have := i.isLt; omega⟩
    else if h3 : (i : ℕ) % 4 = 3 then ⟨(i : ℕ) - 2, by have := i.isLt; omega⟩
    else i
  invFun i :=
    if h1 : (i : ℕ) % 4 = 1 then ⟨(i : ℕ) + 2, by have := i.isLt; omega⟩
    else if h3 : (i : ℕ) % 4 = 3 then ⟨(i : ℕ) - 2, by have := i.isLt; omega⟩
    else i
  left_inv i := by
    have hi := i.isLt
    dsimp only
    by_cases h1 : (i : ℕ) % 4 = 1
    · rw [dif_pos h1, dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
      ext; dsimp; omega
    · by_cases h3 : (i : ℕ) % 4 = 3
      · rw [dif_neg h1, dif_pos h3, dif_pos (by dsimp; omega)]
        ext; dsimp; omega
      · rw [dif_neg h1, dif_neg h3, dif_neg h1, dif_neg h3]
  right_inv i := by
    have hi := i.isLt
    dsimp only
    by_cases h1 : (i : ℕ) % 4 = 1
    · rw [dif_pos h1, dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
      ext; dsimp; omega
    · by_cases h3 : (i : ℕ) % 4 = 3
      · rw [dif_neg h1, dif_pos h3, dif_pos (by dsimp; omega)]
        ext; dsimp; omega
      · rw [dif_neg h1, dif_neg h3, dif_neg h1, dif_neg h3]

private lemma units_int_cast_zmod2 (u : ℤˣ) : ((u : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma hankelQ4Mod2_det_eq_one (m : ℕ) (hm : m % 4 = 0 ∨ m % 4 = 1) :
    (hankelQ4Mod2 m).det = 1 := by
  let σ := swapPerm m hm
  let L' : Matrix (Fin m) (Fin m) (ZMod 2) := (Lmat m).submatrix σ id
  have hL'_det : L'.det = 1 := by
    rw [Matrix.det_permute, units_int_cast_zmod2, one_mul, Lmat_det]
  have hmul : ∀ i k : Fin m, (L' * hankelQ4Mod2 m) i k = (Lmat m * hankelQ4Mod2 m) (σ i) k := by
    intro i k
    simp only [L', Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  have htri_entry : ∀ i k : Fin m,
      ((k : ℕ) < (i : ℕ) → (L' * hankelQ4Mod2 m) i k = 0) ∧
      ((k : ℕ) = (i : ℕ) → (L' * hankelQ4Mod2 m) i k = 1) := by
    intro i k
    rw [hmul, Lmat_mul_hankelQ4Mod2_apply]
    set j := (i : ℕ) / 4
    have hrem : (i : ℕ) % 4 = 0 ∨ (i : ℕ) % 4 = 1 ∨ (i : ℕ) % 4 = 2 ∨ (i : ℕ) % 4 = 3 := by omega
    rcases hrem with hr | hr | hr | hr
    · have hi_eq : (i : ℕ) = 4 * j := by omega
      have hσ : ((σ i : Fin m) : ℕ) = 4 * j := by
        simp only [σ, swapPerm, Equiv.coe_fn_mk]
        rw [dif_neg (by omega), dif_neg (by omega)]; exact hi_eq
      rw [hσ]
      have hmod0 : (4 * j) % 4 = 0 := by omega
      have hdiv0 : (4 * j) / 4 = j := by omega
      rw [if_pos hmod0, hdiv0, Aps_mul_Fps_coeff j (4 * j + (k : ℕ)) (by omega)]
      constructor <;> intro hk <;> split_ifs <;> first | rfl | omega
    · have hi_eq : (i : ℕ) = 4 * j + 1 := by omega
      have hσ : ((σ i : Fin m) : ℕ) = 4 * j + 3 := by
        simp only [σ, swapPerm, Equiv.coe_fn_mk]
        rw [dif_pos hr]; dsimp; omega
      rw [hσ]
      have hmod : ¬ (4 * j + 3) % 4 = 0 := by omega
      have hdiv : (4 * j + 3) / 4 = j := by omega
      rw [if_neg hmod, hdiv, Bps_mul_Fps_coeff j (4 * j + 3 + (k : ℕ)) (by omega)]
      constructor <;> intro hk <;> split_ifs <;> first | rfl | omega
    · have hi_eq : (i : ℕ) = 4 * j + 2 := by omega
      have hσ : ((σ i : Fin m) : ℕ) = 4 * j + 2 := by
        simp only [σ, swapPerm, Equiv.coe_fn_mk]
        rw [dif_neg (by omega), dif_neg (by omega)]; exact hi_eq
      rw [hσ]
      have hmod : ¬ (4 * j + 2) % 4 = 0 := by omega
      have hdiv : (4 * j + 2) / 4 = j := by omega
      rw [if_neg hmod, hdiv, Bps_mul_Fps_coeff j (4 * j + 2 + (k : ℕ)) (by omega)]
      constructor <;> intro hk <;> split_ifs <;> first | rfl | omega
    · have hi_eq : (i : ℕ) = 4 * j + 3 := by omega
      have hσ : ((σ i : Fin m) : ℕ) = 4 * j + 1 := by
        simp only [σ, swapPerm, Equiv.coe_fn_mk]
        rw [dif_neg (by omega), dif_pos hr]; dsimp; omega
      rw [hσ]
      have hmod : ¬ (4 * j + 1) % 4 = 0 := by omega
      have hdiv : (4 * j + 1) / 4 = j := by omega
      rw [if_neg hmod, hdiv, Bps_mul_Fps_coeff j (4 * j + 1 + (k : ℕ)) (by omega)]
      constructor <;> intro hk <;> split_ifs <;> first | rfl | omega
  have hup : (L' * hankelQ4Mod2 m).BlockTriangular id := by
    intro i k hki
    exact (htri_entry i k).1 hki
  have hdet_prod : (L' * hankelQ4Mod2 m).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hup]
    apply Finset.prod_eq_one
    intro i _
    exact (htri_entry i i).2 rfl
  rw [Matrix.det_mul, hL'_det, one_mul] at hdet_prod
  exact hdet_prod

/-! ### Exact integer congruence and `2 × 2` Schur complement reduction -/

private def hankelG (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (g ((i : ℕ) + (j : ℕ)) : ℤ)

private def Umat (m : ℕ) : Matrix (Fin (2 + m)) (Fin (2 + m)) ℤ :=
  Matrix.of fun i j =>
    if j = i then 1
    else if 2 ≤ (i : ℕ) ∧ ((j : ℕ) + 1 = (i : ℕ) ∨ (j : ℕ) + 2 = (i : ℕ)) then 1
    else 0

private lemma Umat_det (m : ℕ) : (Umat m).det = 1 := by
  have htri : (Umat m).BlockTriangular (OrderDual.toDual : Fin (2 + m) → (Fin (2 + m))ᵒᵈ) := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [Umat, Matrix.of_apply]
    have hne : j ≠ i := fun h => by subst h; omega
    rw [if_neg hne, if_neg (by omega)]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  simp [Umat]

private lemma sum_Umat_row (m : ℕ) (i : Fin (2 + m)) (v : Fin (2 + m) → ℤ) :
    ∑ t : Fin (2 + m), Umat m i t * v t =
      if h : 2 ≤ (i : ℕ) then
        v i + v ⟨(i : ℕ) - 1, by omega⟩ + v ⟨(i : ℕ) - 2, by omega⟩
      else v i := by
  split_ifs with hi
  · let t1 : Fin (2 + m) := ⟨(i : ℕ) - 1, by omega⟩
    let t2 : Fin (2 + m) := ⟨(i : ℕ) - 2, by omega⟩
    have hne01 : i ≠ t1 := by intro h; have := congrArg Fin.val h; dsimp [t1] at this; omega
    have hne02 : i ≠ t2 := by intro h; have := congrArg Fin.val h; dsimp [t2] at this; omega
    have hne12 : t1 ≠ t2 := by intro h; have := congrArg Fin.val h; dsimp [t1, t2] at this; omega
    have hsub : ∑ t : Fin (2 + m), Umat m i t * v t =
        ∑ t ∈ ({i, t1, t2} : Finset (Fin (2 + m))), Umat m i t * v t := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have ht0 : (t : ℕ) ≠ (i : ℕ) := fun h => ht.1 (Fin.ext h)
      have ht1 : (t : ℕ) ≠ (i : ℕ) - 1 := fun h => ht.2.1 (Fin.ext h)
      have ht2 : (t : ℕ) ≠ (i : ℕ) - 2 := fun h => ht.2.2 (Fin.ext h)
      simp only [Umat, Matrix.of_apply, ht.1, ↓reduceIte]
      rw [if_neg (by omega), zero_mul]
    rw [hsub]
    rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton]
    have u0 : Umat m i i = 1 := by simp [Umat]
    have u1 : Umat m i t1 = 1 := by
      simp only [Umat, Matrix.of_apply, hne01.symm, ↓reduceIte]
      rw [if_pos]; refine ⟨hi, Or.inl (by dsimp [t1]; omega)⟩
    have u2 : Umat m i t2 = 1 := by
      simp only [Umat, Matrix.of_apply, hne02.symm, ↓reduceIte]
      rw [if_pos]; refine ⟨hi, Or.inr (by dsimp [t2]; omega)⟩
    rw [u0, u1, u2]
    ring
  · rw [Finset.sum_eq_single i]
    · simp [Umat]
    · intro t _ hti
      simp only [Umat, Matrix.of_apply, hti, ↓reduceIte]
      rw [if_neg (by omega), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

private lemma Umat_mul_hankelG_mul_transpose (m : ℕ) (i j : Fin (2 + m)) :
    (Umat m * hankelG (2 + m) * (Umat m)ᵀ) i j =
      if 2 ≤ (i : ℕ) then
        if 2 ≤ (j : ℕ) then 2 * q4 (((i : ℕ) - 2) + ((j : ℕ) - 2))
        else 2 * bHalf (((i : ℕ) - 2) + (j : ℕ))
      else
        if 2 ≤ (j : ℕ) then 2 * bHalf ((i : ℕ) + ((j : ℕ) - 2))
        else (g ((i : ℕ) + (j : ℕ)) : ℤ) := by
  have hUH : ∀ a b : Fin (2 + m),
      (Umat m * hankelG (2 + m)) a b =
        if 2 ≤ (a : ℕ) then 2 * bHalf (((a : ℕ) - 2) + (b : ℕ))
        else (g ((a : ℕ) + (b : ℕ)) : ℤ) := by
    intro a b
    rw [Matrix.mul_apply, sum_Umat_row]
    split_ifs with ha
    · simp only [hankelG, Matrix.of_apply]
      rw [two_mul_bHalf]
      have e0 : (a : ℕ) - 2 + (b : ℕ) + 2 = (a : ℕ) + (b : ℕ) := by omega
      have e1 : (a : ℕ) - 2 + (b : ℕ) + 1 = (a : ℕ) - 1 + (b : ℕ) := by omega
      rw [e0, e1]
    · simp [hankelG]
  rw [Matrix.mul_apply]
  have hcomm : ∑ t : Fin (2 + m), (Umat m * hankelG (2 + m)) i t * (Umat m)ᵀ t j =
      ∑ t : Fin (2 + m), Umat m j t * (Umat m * hankelG (2 + m)) i t := by
    apply Finset.sum_congr rfl
    intro t _
    rw [Matrix.transpose_apply, mul_comm]
  rw [hcomm, sum_Umat_row]
  split_ifs with hj hi hi
  · rw [hUH, hUH, hUH, if_pos hi, if_pos hi, if_pos hi]
    dsimp only
    unfold q4
    have e0 : (i : ℕ) - 2 + (j : ℕ) = (i : ℕ) - 2 + ((j : ℕ) - 2) + 2 := by omega
    have e1 : (i : ℕ) - 2 + ((j : ℕ) - 1) = (i : ℕ) - 2 + ((j : ℕ) - 2) + 1 := by omega
    rw [e0, e1]; ring
  · rw [hUH, hUH, hUH, if_neg hi, if_neg hi, if_neg hi]
    dsimp only
    rw [two_mul_bHalf]
    have e0 : (i : ℕ) + ((j : ℕ) - 2) + 2 = (i : ℕ) + (j : ℕ) := by omega
    have e1 : (i : ℕ) + ((j : ℕ) - 2) + 1 = (i : ℕ) + ((j : ℕ) - 1) := by omega
    rw [e0, e1]
  · rw [hUH, if_pos hi]
  · rw [hUH, if_neg hi]

private def Ablock : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 2]
private def AinvBlock : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 1]

private lemma Ablock_det : Ablock.det = 1 := by
  simp [Ablock, Matrix.det_fin_two]

private lemma AinvBlock_mul_Ablock : AinvBlock * Ablock = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def Bblock (m : ℕ) : Matrix (Fin 2) (Fin m) ℤ :=
  Matrix.of fun i j => bHalf ((i : ℕ) + (j : ℕ))

private def hankelQ4Int (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => q4 ((i : ℕ) + (j : ℕ))

private lemma hankelG_det_factor (m : ℕ) :
    (hankelG (2 + m)).det =
      (2 : ℤ) ^ m * (hankelQ4Int m - (2 : ℤ) • ((Bblock m)ᵀ * AinvBlock * Bblock m)).det := by
  let M : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℤ :=
    (Umat m * hankelG (2 + m) * (Umat m)ᵀ).submatrix finSumFinEquiv finSumFinEquiv
  have hM_det : M.det = (hankelG (2 + m)).det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Umat_det]
    ring
  have hM_blocks : M = Matrix.fromBlocks Ablock ((2 : ℤ) • Bblock m)
      ((2 : ℤ) • (Bblock m)ᵀ) ((2 : ℤ) • hankelQ4Int m) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [M, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
        Umat_mul_hankelG_mul_transpose, Matrix.fromBlocks_apply₁₁]
      have hi : ¬ 2 ≤ (Fin.castAdd m i : ℕ) := by simp; omega
      have hj : ¬ 2 ≤ (Fin.castAdd m j : ℕ) := by simp; omega
      rw [if_neg hi, if_neg hj]
      fin_cases i <;> fin_cases j <;> simp [Ablock, g_zero, g_one, g_two]
    · simp only [M, Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Umat_mul_hankelG_mul_transpose, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
        smul_eq_mul, Bblock, Matrix.of_apply]
      have hi : ¬ 2 ≤ (Fin.castAdd m i : ℕ) := by simp; omega
      have hj : 2 ≤ (Fin.natAdd 2 j : ℕ) := by simp
      rw [if_neg hi, if_pos hj]
      simp
    · simp only [M, Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Umat_mul_hankelG_mul_transpose, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
        smul_eq_mul, Matrix.transpose_apply, Bblock, Matrix.of_apply]
      have hi : 2 ≤ (Fin.natAdd 2 i : ℕ) := by simp
      have hj : ¬ 2 ≤ (Fin.castAdd m j : ℕ) := by simp; omega
      rw [if_pos hi, if_neg hj]
      simp [add_comm]
    · simp only [M, Matrix.submatrix_apply, finSumFinEquiv_apply_right,
        Umat_mul_hankelG_mul_transpose, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        smul_eq_mul, hankelQ4Int, Matrix.of_apply]
      have hi : 2 ≤ (Fin.natAdd 2 i : ℕ) := by simp
      have hj : 2 ≤ (Fin.natAdd 2 j : ℕ) := by simp
      rw [if_pos hi, if_pos hj]
      simp
  let Lschur : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℤ :=
    Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 (-((2 : ℤ) • ((Bblock m)ᵀ * AinvBlock))) 1
  have hLschur_det : Lschur.det = 1 := by
    simp [Lschur]
  have hprod : Lschur * M = Matrix.fromBlocks Ablock ((2 : ℤ) • Bblock m) 0
      ((2 : ℤ) • (hankelQ4Int m - (2 : ℤ) • ((Bblock m)ᵀ * AinvBlock * Bblock m))) := by
    rw [hM_blocks]
    simp only [Lschur, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero]
    congr 1
    · rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc, AinvBlock_mul_Ablock, Matrix.mul_one,
        neg_add_cancel]
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      have h1 : (((Bblock m)ᵀ * AinvBlock) * ((2 : ℤ) • Bblock m)) i j =
          2 * (((Bblock m)ᵀ * AinvBlock * Bblock m) i j) := by
        rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, h1]
      ring
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hLschur_det, one_mul, hM_det, Matrix.det_fromBlocks_zero₂₁,
    Ablock_det, one_mul, Matrix.det_smul, Fintype.card_fin] at hdet
  exact hdet

/-! ### Main theorems -/

/-- The `n = 1` shifted Hankel determinant of Stern's diatomic sequence is `1 ≠ 0`. -/
theorem stern_shifted_hankel_one :
    (Matrix.of fun i j : Fin 1 => (stern ((i : ℕ) + (j : ℕ) + 1) : ℤ)).det ≠ 0 := by
  simp [stern_one]

private lemma bHalf_0 : bHalf 0 = 2 := by
  have h := two_mul_bHalf 0; simp only [Nat.zero_add, g_zero, g_one, g_two] at h; omega
private lemma bHalf_1 : bHalf 1 = 2 := by
  have h := two_mul_bHalf 1
  change 2 * bHalf 1 = (g 3 : ℤ) + (g 2 : ℤ) + (g 1 : ℤ) at h
  simp only [g_one, g_two, g_three] at h; omega
private lemma bHalf_2 : bHalf 2 = 3 := by
  have h := two_mul_bHalf 2
  change 2 * bHalf 2 = (g 4 : ℤ) + (g 3 : ℤ) + (g 2 : ℤ) at h
  simp only [g_two, g_three, g_four] at h; omega
private lemma bHalf_3 : bHalf 3 = 3 := by
  have h := two_mul_bHalf 3
  change 2 * bHalf 3 = (g 5 : ℤ) + (g 4 : ℤ) + (g 3 : ℤ) at h
  simp only [g_three, g_four, g_five] at h; omega

/-- The `n = 5` shifted Hankel determinant of Stern's diatomic sequence is `32 ≠ 0`. -/
theorem stern_shifted_hankel_five :
    (Matrix.of fun i j : Fin 5 => (stern ((i : ℕ) + (j : ℕ) + 1) : ℤ)).det ≠ 0 := by
  change (hankelG (2 + 3)).det ≠ 0
  rw [hankelG_det_factor 3]
  have hS : hankelQ4Int 3 - (2 : ℤ) • ((Bblock 3)ᵀ * AinvBlock * Bblock 3) =
      !![-1, 0, -2; 0, 0, -2; -2, -2, -7] := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [hankelQ4Int, Bblock, AinvBlock, Matrix.mul_apply, Fin.sum_univ_two,
        bHalf_0, bHalf_1, bHalf_2, bHalf_3, q4_0, q4_1, q4_2, q4_3, q4_4]
  rw [hS, Matrix.det_fin_three]
  decide

/-- The shifted Hankel determinant of Stern's diatomic sequence is nonzero for all
`n ≡ 2, 3 (mod 4)`. -/
theorem stern_shifted_hankel_mod4_2_3 (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    (Matrix.of fun i j : Fin n => (stern ((i : ℕ) + (j : ℕ) + 1) : ℤ)).det ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
  have hm : m % 4 = 0 ∨ m % 4 = 1 := by omega
  change (hankelG (2 + m)).det ≠ 0
  rw [hankelG_det_factor m]
  set S : Matrix (Fin m) (Fin m) ℤ :=
    hankelQ4Int m - (2 : ℤ) • ((Bblock m)ᵀ * AinvBlock * Bblock m)
  have hS_ne : S.det ≠ 0 := by
    intro hzero
    have hmap : ((Int.castRingHom (ZMod 2)).mapMatrix S).det = 0 := by
      rw [← RingHom.map_det, hzero, map_zero]
    have hS_eq : (Int.castRingHom (ZMod 2)).mapMatrix S = hankelQ4Mod2 m := by
      ext i j
      simp only [S, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, hankelQ4Int, hankelQ4Mod2, Matrix.of_apply, q4Mod2, Int.coe_castRingHom,
        Int.cast_sub, Int.cast_mul, Int.cast_ofNat, two_zmod2, zero_mul, sub_zero]
    rw [hS_eq, hankelQ4Mod2_det_eq_one m hm] at hmap
    exact one_ne_zero hmap
  exact mul_ne_zero (pow_ne_zero m (by norm_num)) hS_ne

/-! ### Part 2: Exact even-odd block-Schur identities and Eisenstein-square obstructions -/

private def hankel (f : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => f (i.val + j.val)

private def sSeq (k : ℕ) : ℤ := (stern k : ℤ)
private def gSeq (k : ℕ) : ℤ := (stern (k + 1) : ℤ)
private def s2Seq (k : ℕ) : ℤ := (stern (k + 2) : ℤ)
private def t0Seq (k : ℕ) : ℤ := sSeq k + sSeq (k + 1) + sSeq (k + 2)
private def t1Seq (k : ℕ) : ℤ := sSeq (k + 1) + sSeq (k + 2) + sSeq (k + 3)

private lemma sSeq_even (k : ℕ) : sSeq (2 * k) = sSeq k := by
  simp [sSeq, stern_two_mul]

private lemma sSeq_odd (k : ℕ) : sSeq (2 * k + 1) = sSeq k + sSeq (k + 1) := by
  simp [sSeq, stern_two_mul_add_one]

private lemma s2Seq_even (k : ℕ) : s2Seq (2 * k) = gSeq k := by
  rw [s2Seq, show 2 * k + 2 = 2 * (k + 1) by omega, stern_two_mul]; rfl

private lemma s2Seq_odd (k : ℕ) : s2Seq (2 * k + 1) = gSeq k + gSeq (k + 1) := by
  rw [s2Seq, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, stern_two_mul_add_one]; rfl

private lemma gSeq_even (k : ℕ) : gSeq (2 * k) = sSeq k + sSeq (k + 1) := by
  simp [gSeq, sSeq, stern_two_mul_add_one]

private lemma gSeq_odd (k : ℕ) : gSeq (2 * k + 1) = sSeq (k + 1) := by
  rw [gSeq, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, stern_two_mul]; rfl

/-! #### Elementary permutation and determinant helpers -/

private lemma det_submatrix_equiv {R α β : Type*} [CommRing R] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β R) :
    (M.submatrix e e).det = M.det := by
  simpa [Matrix.reindex_apply] using Matrix.det_reindex_self e.symm M

private lemma det_eq_zero_of_zero_rect {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (rows cols : Finset ι) (hcard : rows.card < cols.card)
    (hzero : ∀ r ∉ rows, ∀ c ∈ cols, M r c = 0) : M.det = 0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hnot : ¬ ∀ c ∈ cols, σ c ∈ rows := by
    intro hall
    have hsub : cols.image σ ⊆ rows := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩
      exact hall c hc
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.injective] at hle
    omega
  push Not at hnot
  obtain ⟨c, hc, hnr⟩ := hnot
  have hprod : ∏ x : ι, M (σ x) x = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ c) (hzero (σ c) hnr c hc)
  simp [hprod]

private def eoOddEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun k :=
    if hk : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [show (2 * i.val) % 2 = 0 by omega]
    | inr j => simp [show (2 * j.val + 1) % 2 ≠ 0 by omega]; exact Fin.ext (by dsimp; omega)
  right_inv k := by
    by_cases hk : k.val % 2 = 0 <;> simp [hk] <;> ext <;> dsimp <;> omega

private def eoEvenEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun k :=
    if hk : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [show (2 * i.val) % 2 = 0 by omega]
    | inr j => simp [show (2 * j.val + 1) % 2 ≠ 0 by omega]; exact Fin.ext (by dsimp; omega)
  right_inv k := by
    by_cases hk : k.val % 2 = 0 <;> simp [hk] <;> ext <;> dsimp <;> omega

private def swapFirst (m : ℕ) : (k : ℕ) → k ≤ m → Equiv.Perm (Fin m ⊕ Fin m)
  | 0, _ => 1
  | k + 1, hk =>
    Equiv.swap (Sum.inl ⟨k, by omega⟩) (Sum.inr ⟨k, by omega⟩) * swapFirst m k (by omega)

private lemma swapFirst_apply_inl (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (i : Fin m),
      swapFirst m k hk (Sum.inl i) = if i.val < k then Sum.inr i else Sum.inl i
  | 0, _, _ => by simp [swapFirst]
  | k + 1, hk, i => by
    rw [swapFirst, Equiv.Perm.mul_apply, swapFirst_apply_inl m k (by omega) i]
    by_cases hlt : i.val < k
    · rw [if_pos hlt, if_pos (by omega)]
      exact Equiv.swap_apply_of_ne_of_ne (by simp)
        (fun h => by have := congrArg Fin.val (Sum.inr.inj h); dsimp at this; omega)
    · rw [if_neg hlt]
      by_cases heq : i.val = k
      · rw [if_pos (by omega)]
        have hi : i = ⟨k, by omega⟩ := Fin.ext heq
        rw [hi, Equiv.swap_apply_left]
      · rw [if_neg (by omega)]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h => by have := congrArg Fin.val (Sum.inl.inj h); dsimp at this; omega) (by simp)

private lemma swapFirst_apply_inr (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (i : Fin m),
      swapFirst m k hk (Sum.inr i) = if i.val < k then Sum.inl i else Sum.inr i
  | 0, _, _ => by simp [swapFirst]
  | k + 1, hk, i => by
    rw [swapFirst, Equiv.Perm.mul_apply, swapFirst_apply_inr m k (by omega) i]
    by_cases hlt : i.val < k
    · rw [if_pos hlt, if_pos (by omega)]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val (Sum.inl.inj h); dsimp at this; omega) (by simp)
    · rw [if_neg hlt]
      by_cases heq : i.val = k
      · rw [if_pos (by omega)]
        have hi : i = ⟨k, by omega⟩ := Fin.ext heq
        rw [hi, Equiv.swap_apply_right]
      · rw [if_neg (by omega)]
        exact Equiv.swap_apply_of_ne_of_ne (by simp)
          (fun h => by have := congrArg Fin.val (Sum.inr.inj h); dsimp at this; omega)

private lemma swapFirst_sign (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m), Equiv.Perm.sign (swapFirst m k hk) = (-1 : ℤˣ) ^ k
  | 0, _ => by simp [swapFirst]
  | k + 1, hk => by
    rw [swapFirst, map_mul, Equiv.Perm.sign_swap (by simp), swapFirst_sign m k (by omega), pow_succ']

private lemma sign_sumComm (m : ℕ) :
    Equiv.Perm.sign (Equiv.sumComm (Fin m) (Fin m)) = (-1 : ℤˣ) ^ m := by
  have h : swapFirst m m le_rfl = Equiv.sumComm (Fin m) (Fin m) := by
    ext x; cases x with
    | inl i => simp [swapFirst_apply_inl, i.isLt]
    | inr i => simp [swapFirst_apply_inr, i.isLt]
  rw [← h, swapFirst_sign]

private def cycShiftAux (n : ℕ) : (k : ℕ) → k ≤ n → Equiv.Perm (Fin (n + 1))
  | 0, _ => 1
  | k + 1, hk => Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩ * cycShiftAux n k (by omega)

private lemma cycShiftAux_apply (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin (n + 1)),
      (cycShiftAux n k hk i).val =
        if i.val = 0 then k else if i.val ≤ k then i.val - 1 else i.val
  | 0, _, i => by
    simp only [cycShiftAux, Equiv.Perm.coe_one, id_eq]
    by_cases h0 : i.val = 0 <;> simp [h0]
  | k + 1, hk, i => by
    rw [cycShiftAux, Equiv.Perm.mul_apply]
    have hprev := cycShiftAux_apply n k (by omega) i
    set p := cycShiftAux n k (by omega) i
    by_cases h0 : i.val = 0
    · have hp : p = ⟨k, by omega⟩ := Fin.ext (by rw [hprev, if_pos h0])
      rw [hp, Equiv.swap_apply_left, if_pos h0]
    · by_cases hle : i.val ≤ k
      · have hpv : p.val = i.val - 1 := by rw [hprev, if_neg h0, if_pos hle]
        rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)
          (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega), hpv,
          if_neg h0, if_pos (by omega)]
      · by_cases heq : i.val = k + 1
        · have hp : p = ⟨k + 1, by omega⟩ := Fin.ext (by
            rw [hprev, if_neg h0, if_neg hle, heq])
          rw [hp, Equiv.swap_apply_right, if_neg h0, if_pos (by omega), heq]; simp
        · have hpv : p.val = i.val := by rw [hprev, if_neg h0, if_neg hle]
          rw [Equiv.swap_apply_of_ne_of_ne
            (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)
            (fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega), hpv,
            if_neg h0, if_neg (by omega)]

-- cycShiftAux_apply fixed below
private lemma cycShiftAux_sign (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), Equiv.Perm.sign (cycShiftAux n k hk) = (-1 : ℤˣ) ^ k
  | 0, _ => by simp [cycShiftAux]
  | k + 1, hk => by
    have hne : (⟨k, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [cycShiftAux, map_mul, Equiv.Perm.sign_swap hne, cycShiftAux_sign n k (by omega), pow_succ']

private def cycShift (n : ℕ) : Equiv.Perm (Fin (n + 1)) := (cycShiftAux n n le_rfl)⁻¹

private lemma cycShift_sign (n : ℕ) : Equiv.Perm.sign (cycShift n) = (-1 : ℤˣ) ^ n := by
  rw [cycShift, map_inv, cycShiftAux_sign]; simp

private lemma cycShift_symm_sign (n : ℕ) : Equiv.Perm.sign (cycShift n).symm = (-1 : ℤˣ) ^ n := by
  change Equiv.Perm.sign (cycShift n)⁻¹ = (-1 : ℤˣ) ^ n
  rw [map_inv, cycShift_sign]; simp

private lemma cycShift_apply (n : ℕ) (i : Fin (n + 1)) :
    (cycShift n i).val = if i.val < n then i.val + 1 else 0 := by
  let nxt : Fin (n + 1) := ⟨if i.val < n then i.val + 1 else 0, by split_ifs <;> omega⟩
  have h : cycShiftAux n n le_rfl nxt = i := by
    apply Fin.ext
    rw [cycShiftAux_apply]
    by_cases hlt : i.val < n
    · have hn : nxt.val = i.val + 1 := by dsimp [nxt]; rw [if_pos hlt]
      rw [hn, if_neg (by omega), if_pos (by omega)]; omega
    · have hn : nxt.val = 0 := by dsimp [nxt]; rw [if_neg hlt]
      rw [hn, if_pos rfl]; omega
  have h2 := congrArg (cycShift n) h
  have h3 : cycShift n (cycShiftAux n n le_rfl nxt) = nxt :=
    Equiv.symm_apply_apply (cycShiftAux n n le_rfl) nxt
  rw [h3] at h2
  change (cycShift n i).val = nxt.val
  exact congrArg Fin.val h2.symm

private lemma cycShift_symm_apply (n : ℕ) (i : Fin (n + 1)) :
    ((cycShift n).symm i).val = if i.val = 0 then n else i.val - 1 := by
  have h : (cycShift n).symm = cycShiftAux n n le_rfl := rfl
  rw [h, cycShiftAux_apply]
  by_cases h0 : i.val = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, if_pos (by omega)]

/-! #### `Rmat` and `Rev` helpers -/

private def Rmat (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j => if j.val = i.val ∨ j.val = i.val + 1 then -1 else 0

private lemma sum_Rmat_row (m : ℕ) (i : Fin m) (v : Fin (m + 1) → ℤ) :
    ∑ k : Fin (m + 1), Rmat m i k * v k =
      -(v ⟨i.val, by omega⟩ + v ⟨i.val + 1, by omega⟩) := by
  let a : Fin (m + 1) := ⟨i.val, by omega⟩
  let b : Fin (m + 1) := ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
  have hsub : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
      k ∉ ({a, b} : Finset (Fin (m + 1))) → Rmat m i k * v k = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [Rmat, show k.val ≠ i.val from fun h => hk.1 (Fin.ext h),
      show k.val ≠ i.val + 1 from fun h => hk.2 (Fin.ext h)]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin (m + 1)))) hsub,
    Finset.sum_pair hab]
  simp only [Rmat, Matrix.of_apply, a, b, true_or, or_true, ↓reduceIte]; ring

private lemma sum_Rmat_col (m : ℕ) (j : Fin (m + 1)) (v : Fin m → ℤ) :
    ∑ k : Fin m, v k * Rmat m k j =
      -(if h1 : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) -
      (if h2 : j.val < m then v ⟨j.val, h2⟩ else 0) := by
  by_cases h0 : j.val = 0
  · by_cases hm : 0 < m
    · let a : Fin m := ⟨0, hm⟩
      rw [Finset.sum_eq_single a (fun k _ hk => by
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp only [Rmat, Matrix.of_apply, h0]
        rw [if_neg (by omega), mul_zero]) (by simp)]
      simp only [Rmat, Matrix.of_apply, a, h0, true_or, ↓reduceIte, show ¬ (0 < (0 : ℕ)) by omega,
        ↓reduceDIte, hm, neg_zero, zero_sub, mul_neg, mul_one]
    · have hm0 : m = 0 := by omega
      subst hm0; simp
  · by_cases hm : j.val < m
    · let a : Fin m := ⟨j.val - 1, by omega⟩
      let b : Fin m := ⟨j.val, hm⟩
      have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
      have hsub : ∀ k ∈ (Finset.univ : Finset (Fin m)),
          k ∉ ({a, b} : Finset (Fin m)) → v k * Rmat m k j = 0 := by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp only [Rmat, Matrix.of_apply]
        rw [if_neg (by
          intro h; rcases h with h | h
          · exact hk.2 (Fin.ext h.symm)
          · exact hk.1 (Fin.ext (by dsimp [a]; omega))), mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin m))) hsub,
        Finset.sum_pair hab]
      simp only [Rmat, Matrix.of_apply,
        show j.val = a.val ∨ j.val = a.val + 1 from Or.inr (by dsimp [a]; omega),
        true_or, or_true, ↓reduceIte,
        show 0 < j.val by omega, hm, ↓reduceDIte, a, b, mul_neg, mul_one]; ring
    · let a : Fin m := ⟨j.val - 1, by omega⟩
      rw [Finset.sum_eq_single a (fun k _ hk => by
        simp only [Rmat, Matrix.of_apply]
        rw [if_neg (by
          intro h; rcases h with h | h
          · omega
          · exact hk (Fin.ext (by dsimp [a]; omega))), mul_zero]) (by simp)]
      simp only [Rmat, Matrix.of_apply,
        show j.val = a.val ∨ j.val = a.val + 1 from Or.inr (by dsimp [a]; omega),
        ↓reduceIte, show 0 < j.val by omega, hm, ↓reduceDIte, a, sub_zero, mul_neg, mul_one]

private def Rev (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => if j.val = i.val ∨ j.val + 1 = i.val then -1 else 0

private lemma sum_Rev_row (m : ℕ) (i : Fin m) (v : Fin m → ℤ) :
    ∑ k : Fin m, Rev m i k * v k =
      -v i - (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
  by_cases h0 : i.val = 0
  · rw [Finset.sum_eq_single i (fun k _ hk => by
      have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext (by omega))
      simp only [Rev, Matrix.of_apply, h0]
      rw [if_neg (by omega), zero_mul]) (by simp)]
    simp only [Rev, Matrix.of_apply, h0, true_or, ↓reduceIte, show ¬ (0 < (0 : ℕ)) by omega, ↓reduceDIte, sub_zero, neg_mul, one_mul]
  · let a : Fin m := ⟨i.val - 1, by omega⟩
    have hab : a ≠ i := by intro h; have hv := congrArg Fin.val h; dsimp [a] at hv; omega
    have hsub : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        k ∉ ({a, i} : Finset (Fin m)) → Rev m i k * v k = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [Rev, Matrix.of_apply]
      rw [if_neg (by
        intro h; rcases h with h | h
        · exact hk.2 (Fin.ext h)
        · exact hk.1 (Fin.ext (by dsimp [a]; omega))), zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ({a, i} : Finset (Fin m))) hsub,
      Finset.sum_pair hab]
    simp only [Rev, Matrix.of_apply,
      show a.val = i.val ∨ a.val + 1 = i.val from Or.inr (by dsimp [a]; omega),
      true_or, or_true, ↓reduceIte,
      show 0 < i.val by omega, ↓reduceDIte, a, neg_mul, one_mul]; ring

private lemma sum_Rev_col (m : ℕ) (j : Fin m) (v : Fin m → ℤ) :
    ∑ k : Fin m, v k * Rev m k j =
      -v j - (if h : j.val + 1 < m then v ⟨j.val + 1, h⟩ else 0) := by
  by_cases hlt : j.val + 1 < m
  · let b : Fin m := ⟨j.val + 1, hlt⟩
    have hab : j ≠ b := by intro h; have hv := congrArg Fin.val h; dsimp [b] at hv; omega
    have hsub : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        k ∉ ({j, b} : Finset (Fin m)) → v k * Rev m k j = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [Rev, Matrix.of_apply]
      rw [if_neg (by
        intro h; rcases h with h | h
        · exact hk.1 (Fin.ext h.symm)
        · exact hk.2 (Fin.ext (by dsimp [b]; omega))), mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ({j, b} : Finset (Fin m))) hsub,
      Finset.sum_pair hab]
    simp only [Rev, Matrix.of_apply, b, true_or, or_true, ↓reduceIte, hlt, ↓reduceDIte]; ring
  · rw [Finset.sum_eq_single j (fun k _ hk => by
      simp only [Rev, Matrix.of_apply]
      rw [if_neg (by
        intro h; rcases h with h | h
        · exact hk (Fin.ext h.symm)
        · omega), mul_zero]) (by simp)]
    simp only [Rev, Matrix.of_apply, true_or, ↓reduceIte, hlt, ↓reduceDIte, sub_zero, mul_neg, mul_one]

/-! #### Identities (1) and (5): `H_{2m+1}(S)` and `H_{2m+1}(S^(2))` -/

private lemma hankel_even_odd_odd (a b : ℕ → ℤ)
    (he : ∀ k, a (2 * k) = b k) (ho : ∀ k, a (2 * k + 1) = b k + b (k + 1)) (m : ℕ) :
    (hankel a (2 * m + 1)).det =
      (-1 : ℤ) ^ m * (hankel b (m + 1)).det *
        (hankel (fun k => b k + b (k + 1) + b (k + 2)) m).det := by
  let e := eoOddEquiv m
  let M : Matrix (Fin (m + 1) ⊕ Fin m) (Fin (m + 1) ⊕ Fin m) ℤ :=
    (hankel a (2 * m + 1)).submatrix e e
  have hdetM : M.det = (hankel a (2 * m + 1)).det := det_submatrix_equiv e _
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := hankel b (m + 1)
  let B : Matrix (Fin (m + 1)) (Fin m) ℤ := Matrix.of fun i j => b (i.val + j.val) + b (i.val + j.val + 1)
  let C : Matrix (Fin m) (Fin (m + 1)) ℤ := Matrix.of fun i j => b (i.val + j.val) + b (i.val + j.val + 1)
  let D : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => b (i.val + j.val + 1)
  let T : Matrix (Fin m) (Fin m) ℤ := hankel (fun k => b k + b (k + 1) + b (k + 2)) m
  have hM_eq : M = Matrix.fromBlocks A B C D := by
    ext x y; cases x with
    | inl i => cases y with
      | inl j =>
        simp only [M, A, hankel, e, eoOddEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + 2 * j.val = 2 * (i.val + j.val) by omega, he]
      | inr j =>
        simp only [M, B, hankel, e, eoOddEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 by omega, ho]
    | inr i => cases y with
      | inl j =>
        simp only [M, C, hankel, e, eoOddEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 by omega, ho]
      | inr j =>
        simp only [M, D, hankel, e, eoOddEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val + 1) by omega, he]
  let L : Matrix (Fin (m + 1) ⊕ Fin m) (Fin (m + 1) ⊕ Fin m) ℤ :=
    Matrix.fromBlocks 1 0 (Rmat m) 1
  have hLdet : L.det = 1 := by simp [L, Matrix.det_fromBlocks_zero₁₂]
  have hRAC : Rmat m * A + C = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, C, A, hankel, Matrix.of_apply]
    rw [sum_Rmat_row]; dsimp only
    rw [show i.val + 1 + j.val = i.val + j.val + 1 by omega]; ring
  have hRBD : Rmat m * B + D = -T := by
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, B, D, T, hankel, Matrix.of_apply]
    rw [sum_Rmat_row]; dsimp only
    rw [show i.val + 1 + j.val = i.val + j.val + 1 by omega,
      show i.val + j.val + 1 + 1 = i.val + j.val + 2 by omega]; ring
  have hARtB : A * (Rmat m)ᵀ + B = 0 := by
    have hA_symm : Aᵀ = A := by ext i j; simp only [Matrix.transpose_apply, A, hankel, Matrix.of_apply]; rw [Nat.add_comm]
    have hC_tr : Cᵀ = B := by ext i j; simp only [Matrix.transpose_apply, B, C, Matrix.of_apply]; rw [Nat.add_comm]
    calc A * (Rmat m)ᵀ + B
        = (Rmat m * Aᵀ)ᵀ + Cᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hC_tr]
      _ = (Rmat m * A + C)ᵀ := by rw [hA_symm, Matrix.transpose_add]
      _ = 0 := by rw [hRAC, Matrix.transpose_zero]
  have hprod : L * M * Lᵀ = Matrix.fromBlocks A 0 0 (-T) := by
    rw [hM_eq]
    have hLt : Lᵀ = Matrix.fromBlocks 1 (Rmat m)ᵀ 0 1 := by
      ext x y; cases x <;> cases y <;> simp [L, Matrix.one_apply, eq_comm]
    rw [hLt]
    simp only [L, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hRAC, hRBD, hARtB]
  rw [← hdetM]
  calc M.det
      = (L * M * Lᵀ).det := by simp [Matrix.det_mul, Matrix.det_transpose, hLdet]
    _ = (Matrix.fromBlocks A 0 0 (-T)).det := by rw [hprod]
    _ = A.det * (-T).det := Matrix.det_fromBlocks_zero₁₂ A 0 (-T)
    _ = (-1 : ℤ) ^ m * A.det * T.det := by rw [Matrix.det_neg, Fintype.card_fin]; ring

private lemma hankel_S_odd (m : ℕ) :
    (hankel sSeq (2 * m + 1)).det =
      (-1 : ℤ) ^ m * (hankel sSeq (m + 1)).det * (hankel t0Seq m).det :=
  hankel_even_odd_odd sSeq sSeq sSeq_even sSeq_odd m

private lemma hankel_S2_odd (m : ℕ) :
    (hankel s2Seq (2 * m + 1)).det =
      (-1 : ℤ) ^ m * (hankel gSeq (m + 1)).det * (hankel t1Seq m).det :=
  hankel_even_odd_odd s2Seq gSeq s2Seq_even s2Seq_odd m

/-! #### Identity (3): `H_{2m+1}(G) = H_{m+1}(S) H_m(T_1) + H_{m+1}(G) H_m(T_0)` -/

private def sigmaOdd (m : ℕ) (hm : 1 ≤ m) : Equiv.Perm (Fin (m + 1) ⊕ Fin m) where
  toFun
    | Sum.inl j => if hj : j.val < m then Sum.inr ⟨j.val, hj⟩ else Sum.inl ⟨0, by omega⟩
    | Sum.inr j => if hj : j.val = 0 then Sum.inl ⟨m, by omega⟩ else Sum.inl ⟨j.val, by omega⟩
  invFun
    | Sum.inl j =>
      if hj0 : j.val = 0 then Sum.inl ⟨m, by omega⟩
      else if hjm : j.val = m then Sum.inr ⟨0, by omega⟩
      else Sum.inr ⟨j.val, by omega⟩
    | Sum.inr j => Sum.inl ⟨j.val, by omega⟩
  left_inv x := by
    cases x with
    | inl j =>
      dsimp only
      by_cases hj : j.val < m
      · simp only [dif_pos hj]
      · simp only [dif_neg hj, dif_pos rfl]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    | inr j =>
      dsimp only
      by_cases hj : j.val = 0
      · simp only [dif_pos hj, show (m : ℕ) ≠ 0 by omega, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      · simp only [dif_neg hj, show j.val ≠ m by omega, ↓reduceDIte]
  right_inv y := by
    cases y with
    | inl j =>
      dsimp only
      by_cases hj0 : j.val = 0
      · simp only [dif_pos hj0, show ¬ (m < m) by omega, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · by_cases hjm : j.val = m
        · simp only [dif_neg hj0, dif_pos hjm, ↓reduceDIte]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · simp only [dif_neg hj0, dif_neg hjm, ↓reduceDIte]
    | inr j =>
      dsimp only
      simp only [dif_pos j.isLt]

private def sigmaOddSwapMid (m : ℕ) : (k : ℕ) → k ≤ m → Equiv.Perm (Fin (m + 1) ⊕ Fin m)
  | 0, _ => 1
  | 1, _ => 1
  | k + 2, hk =>
    Equiv.swap (Sum.inl ⟨k + 1, by omega⟩) (Sum.inr ⟨k + 1, by omega⟩) *
      sigmaOddSwapMid m (k + 1) (by omega)

private lemma sigmaOddSwapMid_apply_inl (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (j : Fin (m + 1)),
      sigmaOddSwapMid m k hk (Sum.inl j) =
        if h : 0 < j.val ∧ j.val < k then Sum.inr ⟨j.val, by omega⟩ else Sum.inl j
  | 0, _, j => by simp [sigmaOddSwapMid]
  | 1, _, j => by
    change Sum.inl j = _
    rw [dif_neg (by omega)]
  | k + 2, hk, j => by
    rw [sigmaOddSwapMid, Equiv.Perm.mul_apply, sigmaOddSwapMid_apply_inl m (k + 1) (by omega) j]
    by_cases hprev : 0 < j.val ∧ j.val < k + 1
    · rw [dif_pos hprev, dif_pos ⟨hprev.1, by omega⟩]
      exact Equiv.swap_apply_of_ne_of_ne (by simp)
        (fun h => by have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; omega)
    · rw [dif_neg hprev]
      by_cases heq : j.val = k + 1
      · rw [dif_pos ⟨by omega, by omega⟩]
        have hj : (Sum.inl j : Fin (m + 1) ⊕ Fin m) = Sum.inl ⟨k + 1, by omega⟩ := congrArg Sum.inl (Fin.ext heq)
        rw [hj, Equiv.swap_apply_left]
        exact congrArg Sum.inr (Fin.ext heq.symm)
      · rw [dif_neg (by omega)]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h => by have hv := congrArg Fin.val (Sum.inl.inj h); dsimp at hv; omega) (by simp)

private lemma sigmaOddSwapMid_apply_inr (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (j : Fin m),
      sigmaOddSwapMid m k hk (Sum.inr j) =
        if h : 0 < j.val ∧ j.val < k then Sum.inl ⟨j.val, by omega⟩ else Sum.inr j
  | 0, _, j => by simp [sigmaOddSwapMid]
  | 1, _, j => by
    change Sum.inr j = _
    rw [dif_neg (by omega)]
  | k + 2, hk, j => by
    rw [sigmaOddSwapMid, Equiv.Perm.mul_apply, sigmaOddSwapMid_apply_inr m (k + 1) (by omega) j]
    by_cases hprev : 0 < j.val ∧ j.val < k + 1
    · rw [dif_pos hprev, dif_pos ⟨hprev.1, by omega⟩]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h => by have hv := congrArg Fin.val (Sum.inl.inj h); dsimp at hv; omega) (by simp)
    · rw [dif_neg hprev]
      by_cases heq : j.val = k + 1
      · rw [dif_pos ⟨by omega, by omega⟩]
        have hj : (Sum.inr j : Fin (m + 1) ⊕ Fin m) = Sum.inr ⟨k + 1, by omega⟩ := congrArg Sum.inr (Fin.ext heq)
        rw [hj, Equiv.swap_apply_right]
        exact congrArg Sum.inl (Fin.ext heq.symm)
      · rw [dif_neg (by omega)]
        exact Equiv.swap_apply_of_ne_of_ne (by simp)
          (fun h => by have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; omega)

private lemma sigmaOddSwapMid_sign (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m), Equiv.Perm.sign (sigmaOddSwapMid m k hk) = (-1 : ℤˣ) ^ (k - 1)
  | 0, _ => by simp [sigmaOddSwapMid]
  | 1, _ => by simp [sigmaOddSwapMid]
  | k + 2, hk => by
    rw [sigmaOddSwapMid, map_mul, Equiv.Perm.sign_swap (by simp),
      sigmaOddSwapMid_sign m (k + 1) (by omega),
      show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega, pow_succ']

private lemma sigmaOdd_sign (m : ℕ) (hm : 1 ≤ m) :
    Equiv.Perm.sign (sigmaOdd m hm) = (-1 : ℤˣ) ^ (m - 1) := by
  let a0 : Fin (m + 1) ⊕ Fin m := Sum.inl ⟨0, by omega⟩
  let b0 : Fin (m + 1) ⊕ Fin m := Sum.inr ⟨0, by omega⟩
  let am : Fin (m + 1) ⊕ Fin m := Sum.inl ⟨m, by omega⟩
  let c : Equiv.Perm (Fin (m + 1) ⊕ Fin m) := Equiv.swap a0 b0 * Equiv.swap b0 am
  have h1 : a0 ≠ b0 := by simp [a0, b0]
  have h2 : b0 ≠ am := by simp [b0, am]
  have h3 : a0 ≠ am := by
    intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp at hv; omega
  have hc_sign : Equiv.Perm.sign c = 1 := by
    simp [c, map_mul, Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]
  have heq : sigmaOdd m hm = sigmaOddSwapMid m m le_rfl * c := by
    ext x; cases x with
    | inl j =>
      by_cases h0 : j.val = 0
      · have hj : Sum.inl j = a0 := congrArg Sum.inl (Fin.ext h0)
        rw [hj, Equiv.Perm.mul_apply]
        have hc0 : c a0 = b0 := by
          simp only [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_left]
        rw [hc0, sigmaOddSwapMid_apply_inr, dif_neg (by simp [b0])]
        simp [sigmaOdd, a0, b0, show 0 < m by omega]
      · by_cases hlt : j.val < m
        · have hj1 : Sum.inl j ≠ b0 := by simp [b0]
          have hj2 : Sum.inl j ≠ am := by
            intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [am] at hv; omega
          have hj3 : Sum.inl j ≠ a0 := by
            intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [a0] at hv; omega
          rw [Equiv.Perm.mul_apply, show c (Sum.inl j) = Sum.inl j by
            simp only [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj1 hj2,
              Equiv.swap_apply_of_ne_of_ne hj3 hj1],
            sigmaOddSwapMid_apply_inl, dif_pos ⟨by omega, hlt⟩]
          simp [sigmaOdd, hlt, show j.val < m by omega]
        · have hj : Sum.inl j = am := congrArg Sum.inl (Fin.ext (by dsimp [am]; omega))
          rw [hj, Equiv.Perm.mul_apply]
          have hcm : c am = a0 := by
            simp only [c, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
          rw [hcm, sigmaOddSwapMid_apply_inl, dif_neg (by simp [a0])]
          simp [sigmaOdd, am, a0]
    | inr j =>
      by_cases h0 : j.val = 0
      · have hj : Sum.inr j = b0 := congrArg Sum.inr (Fin.ext h0)
        rw [hj, Equiv.Perm.mul_apply]
        have hcb : c b0 = am := by
          simp only [c, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h3.symm h2.symm]
        rw [hcb, sigmaOddSwapMid_apply_inl, dif_neg (by simp [am])]
        simp [sigmaOdd, b0, am]
      · have hj1 : Sum.inr j ≠ b0 := by
          intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [b0] at hv; omega
        have hc_fix : c (Sum.inr j) = Sum.inr j := by
          change (Equiv.swap a0 b0) ((Equiv.swap b0 am) (Sum.inr j)) = Sum.inr j
          rw [Equiv.swap_apply_of_ne_of_ne hj1 (by simp [am]),
            Equiv.swap_apply_of_ne_of_ne (by simp [a0]) hj1]
        rw [Equiv.Perm.mul_apply, hc_fix,
          sigmaOddSwapMid_apply_inr, dif_pos ⟨by omega, j.isLt⟩]
        simp [sigmaOdd, h0, show j.val ≠ 0 by omega]
  rw [heq, map_mul, sigmaOddSwapMid_sign, hc_sign, mul_one]

private lemma hankel_G_odd (m : ℕ) (hm : 1 ≤ m) :
    (hankel gSeq (2 * m + 1)).det =
      (hankel sSeq (m + 1)).det * (hankel t1Seq m).det +
      (hankel gSeq (m + 1)).det * (hankel t0Seq m).det := by
  let e := eoOddEquiv m
  let M : Matrix (Fin (m + 1) ⊕ Fin m) (Fin (m + 1) ⊕ Fin m) ℤ :=
    (hankel gSeq (2 * m + 1)).submatrix e e
  have hdetM : M.det = (hankel gSeq (2 * m + 1)).det := det_submatrix_equiv e _
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i j => sSeq (i.val + j.val) + sSeq (i.val + j.val + 1)
  let B : Matrix (Fin (m + 1)) (Fin m) ℤ := Matrix.of fun i j => sSeq (i.val + j.val + 1)
  let C : Matrix (Fin m) (Fin (m + 1)) ℤ := Matrix.of fun i j => sSeq (i.val + j.val + 1)
  let D : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => sSeq (i.val + j.val + 1) + sSeq (i.val + j.val + 2)
  let T : Matrix (Fin m) (Fin (m + 1)) ℤ := Matrix.of fun i j => t0Seq (i.val + j.val)
  have hM_eq : M = Matrix.fromBlocks A B C D := by
    ext x y; cases x with
    | inl i => cases y with
      | inl j =>
        simp only [M, A, hankel, e, eoOddEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + 2 * j.val = 2 * (i.val + j.val) by omega, gSeq_even]
      | inr j =>
        simp only [M, B, hankel, e, eoOddEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 by omega, gSeq_odd]
    | inr i => cases y with
      | inl j =>
        simp only [M, C, hankel, e, eoOddEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 by omega, gSeq_odd]
      | inr j =>
        simp only [M, D, hankel, e, eoOddEquiv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val + 1) by omega, gSeq_even]
  let L : Matrix (Fin (m + 1) ⊕ Fin m) (Fin (m + 1) ⊕ Fin m) ℤ :=
    Matrix.fromBlocks 1 0 (Rmat m) 1
  have hLdet : L.det = 1 := by simp [L, Matrix.det_fromBlocks_zero₁₂]
  have hRAC : Rmat m * A + C = -T := by
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, A, C, T, t0Seq, Matrix.of_apply]
    rw [sum_Rmat_row]; dsimp only
    rw [show i.val + 1 + j.val = i.val + j.val + 1 by omega,
      show i.val + j.val + 1 + 1 = i.val + j.val + 2 by omega]; ring
  have hRBD : Rmat m * B + D = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, B, D, Matrix.of_apply]
    rw [sum_Rmat_row]; dsimp only
    rw [show i.val + 1 + j.val + 1 = i.val + j.val + 2 by omega]; ring
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := A + B * Rmat m
  have hA'_apply (i j : Fin (m + 1)) :
      A' i j =
        if j.val = 0 then sSeq i.val
        else if j.val = m then sSeq (i.val + m + 1)
        else 0 := by
    simp only [A', Matrix.add_apply, Matrix.mul_apply, A, B, Matrix.of_apply]
    rw [sum_Rmat_col]
    by_cases h0 : j.val = 0
    · simp [h0, show 0 < m by omega]
    · by_cases hjm : j.val = m
      · simp only [h0, hjm, show m ≠ 0 by omega, ↓reduceIte, show 0 < m by omega, ↓reduceDIte, lt_self_iff_false, sub_zero]
        rw [show i.val + (m - 1) + 1 = i.val + m by omega]; ring
      · simp only [h0, hjm, ↓reduceIte, show 0 < j.val by omega, show j.val < m by omega, ↓reduceDIte]
        rw [show i.val + (j.val - 1) + 1 = i.val + j.val by omega]; ring
  have hprod : L * M * L = Matrix.fromBlocks A' B (-T) 0 := by
    rw [hM_eq]
    simp only [L, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hRAC, hRBD]
    rfl
  let σ := sigmaOdd m hm
  let N : Matrix (Fin (m + 1) ⊕ Fin m) (Fin (m + 1) ⊕ Fin m) ℤ :=
    (Matrix.fromBlocks A' B (-T) 0).submatrix id σ
  have hsg_sq : (-1 : ℤ) ^ (m - 1) * (-1 : ℤ) ^ (m - 1) = 1 := by rw [← mul_pow]; norm_num
  have hdetN : (hankel gSeq (2 * m + 1)).det = (-1 : ℤ) ^ (m - 1) * N.det := by
    rw [← hdetM, show M.det = (L * M * L).det by simp [Matrix.det_mul, hLdet], hprod]
    have h1 : N.det = (Equiv.Perm.sign σ : ℤ) * (Matrix.fromBlocks A' B (-T) 0).det := by
      simpa [N] using Matrix.det_permute' σ (Matrix.fromBlocks A' B (-T) 0)
    rw [sigmaOdd_sign m hm] at h1
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h1
    rw [h1, ← mul_assoc, hsg_sq, one_mul]
  let c₁ : Fin (m + 1) ⊕ Fin m := Sum.inl ⟨m, by omega⟩
  let c₂ : Fin (m + 1) ⊕ Fin m := Sum.inr ⟨0, by omega⟩
  have hcne : c₁ ≠ c₂ := by simp [c₁, c₂]
  let topVec (c : Fin (m + 1) ⊕ Fin m) : Fin (m + 1) ⊕ Fin m → ℤ :=
    fun r => match r with | Sum.inl _ => N r c | Sum.inr _ => 0
  let botVec (c : Fin (m + 1) ⊕ Fin m) : Fin (m + 1) ⊕ Fin m → ℤ :=
    fun r => match r with | Sum.inl _ => 0 | Sum.inr _ => N r c
  have hcol_split (c : Fin (m + 1) ⊕ Fin m) (P : Matrix _ _ ℤ) (hPc : ∀ r, P r c = N r c) :
      P.det = (P.updateCol c (topVec c)).det + (P.updateCol c (botVec c)).det := by
    have heq : (fun r => P r c) = topVec c + botVec c := by
      funext r; cases r <;> simp [topVec, botVec, hPc]
    rw [← Matrix.det_updateCol_add]
    congr 1; ext r j
    by_cases hj : j = c
    · subst hj; simpa [Matrix.updateCol_self] using congrFun heq r
    · simp [hj]
  have hN1 := hcol_split c₁ N (fun _ => rfl)
  set N_t := N.updateCol c₁ (topVec c₁)
  set N_b := N.updateCol c₁ (botVec c₁)
  have hNt := hcol_split c₂ N_t (fun r => by simp [N_t, hcne.symm])
  have hNb := hcol_split c₂ N_b (fun r => by simp [N_b, hcne.symm])
  let inlSet : Finset (Fin (m + 1) ⊕ Fin m) := Finset.univ.image Sum.inl
  let inrSet : Finset (Fin (m + 1) ⊕ Fin m) := Finset.univ.image Sum.inr
  have hTT : (N_t.updateCol c₂ (topVec c₂)).det = 0 := by
    apply det_eq_zero_of_zero_rect _ inlSet (insert c₂ inlSet)
      (by rw [Finset.card_insert_of_notMem (show c₂ ∉ inlSet by simp [inlSet, c₂])]; omega)
    intro r hr c hc
    cases r with
    | inl j => exact absurd (by simp [inlSet]) hr
    | inr i =>
      rcases Finset.mem_insert.mp hc with rfl | hci
      · simp [topVec]
      · rcases Finset.mem_image.mp hci with ⟨j, _, rfl⟩
        by_cases hjm : j.val < m
        · simp [N_t, N, σ, sigmaOdd, hjm,
            show (Sum.inl j : Fin (m + 1) ⊕ Fin m) ≠ c₁ by
              intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [c₁] at hv; omega,
            show (Sum.inl j : Fin (m + 1) ⊕ Fin m) ≠ c₂ by simp [c₂]]
        · have heq : Sum.inl j = c₁ := congrArg Sum.inl (Fin.ext (by dsimp [c₁]; omega))
          rw [heq]; simp [topVec, N_t, hcne]
  have hBB : (N_b.updateCol c₂ (botVec c₂)).det = 0 := by
    apply det_eq_zero_of_zero_rect _ inrSet (insert c₁ inrSet)
      (by rw [Finset.card_insert_of_notMem (show c₁ ∉ inrSet by simp [inrSet, c₁])]; omega)
    intro r hr c hc
    cases r with
    | inr j => exact absurd (by simp [inrSet]) hr
    | inl i =>
      rcases Finset.mem_insert.mp hc with rfl | hci
      · simp [N_b, botVec, hcne]
      · rcases Finset.mem_image.mp hci with ⟨j, _, rfl⟩
        by_cases hj0 : j.val = 0
        · have heq : Sum.inr j = c₂ := congrArg Sum.inr (Fin.ext hj0)
          rw [heq]; simp [botVec]
        · simp [N_b, N, σ, sigmaOdd, hj0, hA'_apply,
            show (Sum.inr j : Fin (m + 1) ⊕ Fin m) ≠ c₁ by simp [c₁],
            show (Sum.inr j : Fin (m + 1) ⊕ Fin m) ≠ c₂ by
              intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [c₂] at hv; omega,
            show j.val ≠ m by omega]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hTB : (N_t.updateCol c₂ (botVec c₂)).det =
      (-1 : ℤ) ^ k * (hankel sSeq (k + 2)).det * (hankel t1Seq (k + 1)).det := by
    set P := N_t.updateCol c₂ (botVec c₂)
    let P11 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := Matrix.of fun i j => P (Sum.inl i) (Sum.inl j)
    let P22 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j => P (Sum.inr i) (Sum.inr j)
    have hPeq : P = Matrix.fromBlocks P11 0 0 P22 := by
      ext x y; cases x with
      | inl i => cases y with
        | inl j => rfl
        | inr j =>
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          by_cases hj0 : j.val = 0
          · have heq : Sum.inr j = c₂ := congrArg Sum.inr (Fin.ext hj0)
            rw [heq]; simp [P, botVec]
          · have hjne0 : j ≠ 0 := fun h => hj0 (by rw [h]; rfl)
            simp [P, N_t, N, σ, sigmaOdd, hjne0, hj0, hA'_apply,
              show (Sum.inr j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₁ by simp [c₁],
              show (Sum.inr j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₂ by
                intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [c₂] at hv; omega,
              show j.val ≠ k + 1 by omega]
      | inr i => cases y with
        | inl j =>
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          by_cases hjm : j.val < k + 1
          · simp [P, N_t, N, σ, sigmaOdd, hjm, show j.val ≤ k by omega,
              show (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₁ by
                intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [c₁] at hv; omega,
              show (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₂ by simp [c₂]]
          · have heq : Sum.inl j = c₁ := congrArg Sum.inl (Fin.ext (by dsimp [c₁]; omega))
            rw [heq]; simp [P, N_t, hcne, topVec]
        | inr j => rfl
    have hP11 : P11 = (hankel sSeq (k + 2)).submatrix id (cycShift (k + 1)) := by
      ext i j
      simp only [P11, Matrix.of_apply, Matrix.submatrix_apply, id_eq, hankel, cycShift_apply]
      by_cases hjm : j.val < k + 1
      · simp [P, N_t, N, σ, sigmaOdd, hjm, show j.val ≤ k by omega, B,
          show (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₁ by
            intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [c₁] at hv; omega,
          show (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₂ by simp [c₂]]
        congr 1
      · have hj : j = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj]; simp [P, N_t, N, σ, sigmaOdd, c₁, hcne, topVec, hA'_apply]
    have hP22 : P22 = -((hankel t1Seq (k + 1)).submatrix id (cycShift k).symm) := by
      ext i j
      simp only [P22, Matrix.of_apply, Matrix.neg_apply, Matrix.submatrix_apply, id_eq,
        hankel, cycShift_symm_apply, t1Seq, t0Seq]
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj]
        have hval : P (Sum.inr i) (Sum.inr ⟨0, by omega⟩) = -t0Seq (i.val + (k + 1)) := by
          change (N_t.updateCol c₂ (botVec c₂)) (Sum.inr i) c₂ = _
          rw [Matrix.updateCol_self]
          dsimp only [botVec]
          change N_t (Sum.inr i) c₂ = _
          rw [show N_t = N.updateCol c₁ (topVec c₁) from rfl, Matrix.updateCol_ne hcne.symm]
          simp [N, σ, sigmaOdd, c₂, T]
        rw [hval]
        simp only [↓reduceIte, t0Seq]
        rw [show i.val + (k + 1) = i.val + k + 1 by omega,
          show i.val + k + 1 + 1 = i.val + k + 2 by omega,
          show i.val + k + 1 + 2 = i.val + k + 3 by omega]
      · have hne2 : (Sum.inr j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₂ := by
          intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [c₂] at hv; omega
        have hne1 : (Sum.inr j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₁ := by simp [c₁]
        have hval : P (Sum.inr i) (Sum.inr j) = -t0Seq (i.val + j.val) := by
          change (N_t.updateCol c₂ (botVec c₂)) (Sum.inr i) (Sum.inr j) = _
          rw [Matrix.updateCol_ne hne2]
          change (N.updateCol c₁ (botVec c₁)) (Sum.inr i) (Sum.inr j) = _
          rw [Matrix.updateCol_ne hne1]
          have hjne0 : j ≠ 0 := fun h => hj0 (by rw [h]; rfl)
          simp [N, σ, sigmaOdd, hjne0, hj0, T]
        rw [hval]
        simp only [hj0, ↓reduceIte, t0Seq]
        rw [show i.val + j.val = i.val + (j.val - 1) + 1 by omega,
          show i.val + (j.val - 1) + 1 + 1 = i.val + (j.val - 1) + 2 by omega,
          show i.val + (j.val - 1) + 1 + 2 = i.val + (j.val - 1) + 3 by omega]
    rw [hPeq, Matrix.det_fromBlocks_zero₁₂, hP11, hP22, Matrix.det_neg, Fintype.card_fin,
      Matrix.det_permute', Matrix.det_permute', cycShift_sign, cycShift_symm_sign]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hpow : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ k = (-1 : ℤ) ^ k := by
      rw [← mul_pow]; norm_num
    calc ((-1 : ℤ) ^ (k + 1) * (hankel sSeq (k + 2)).det) *
          ((-1 : ℤ) ^ (k + 1) * ((-1 : ℤ) ^ k * (hankel t1Seq (k + 1)).det))
        = ((-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ k) *
          (hankel sSeq (k + 2)).det * (hankel t1Seq (k + 1)).det := by ring
      _ = (-1 : ℤ) ^ k * (hankel sSeq (k + 2)).det * (hankel t1Seq (k + 1)).det := by rw [hpow]
  have hBT : (N_b.updateCol c₂ (topVec c₂)).det =
      (-1 : ℤ) ^ k * (hankel gSeq (k + 2)).det * (hankel t0Seq (k + 1)).det := by
    set P := N_b.updateCol c₂ (topVec c₂)
    let Q := P.submatrix id (Equiv.swap c₁ c₂)
    have hPQ : P.det = -Q.det := by
      have h := Matrix.det_permute' (Equiv.swap c₁ c₂) P
      rw [Equiv.Perm.sign_swap hcne] at h
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h
      change Q.det = (-1 : ℤ) * P.det at h; linarith
    let Q11 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := Matrix.of fun i j => Q (Sum.inl i) (Sum.inl j)
    let Q22 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j => Q (Sum.inr i) (Sum.inr j)
    have hQeq : Q = Matrix.fromBlocks Q11 0 0 Q22 := by
      ext x y; cases x with
      | inl i => cases y with
        | inl j => rfl
        | inr j =>
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Q, Matrix.submatrix_apply, id_eq]
          by_cases hj0 : j.val = 0
          · have heq : Sum.inr j = c₂ := congrArg Sum.inr (Fin.ext hj0)
            rw [heq, Equiv.swap_apply_right]; simp [P, hcne, N_b, botVec]
          · have h1 : (Sum.inr j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₁ := by simp [c₁]
            have h2 : (Sum.inr j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₂ := by
              intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [c₂] at hv; omega
            have hjne0 : j ≠ 0 := fun h => hj0 (by rw [h]; rfl)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            simp [P, N_b, N, σ, sigmaOdd, hjne0, hj0, h1, h2, hA'_apply, show j.val ≠ k + 1 by omega]
      | inr i => cases y with
        | inl j =>
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Q, Matrix.submatrix_apply, id_eq]
          by_cases hjm : j.val < k + 1
          · have h1 : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₁ := by
              intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [c₁] at hv; omega
            have h2 : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₂ := by simp [c₂]
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            simp [P, N_b, N, σ, sigmaOdd, hjm, show j.val ≤ k by omega, h1, h2]
          · have heq : Sum.inl j = c₁ := congrArg Sum.inl (Fin.ext (by dsimp [c₁]; omega))
            rw [heq, Equiv.swap_apply_left]; simp [P, topVec]
        | inr j => rfl
    have hQ11 : Q11 = hankel gSeq (k + 2) := by
      ext i j
      simp only [Q11, Q, Matrix.of_apply, Matrix.submatrix_apply, id_eq, hankel, gSeq, sSeq]
      by_cases hjm : j.val < k + 1
      · have h1 : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₁ := by
          intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [c₁] at hv; omega
        have h2 : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₂ := by simp [c₂]
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp [P, N_b, N, σ, sigmaOdd, hjm, show j.val ≤ k by omega, h1, h2, B]; rfl
      · have hj : j = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj]
        change P (Sum.inl i) (Equiv.swap c₁ c₂ c₁) = _
        rw [Equiv.swap_apply_left]
        simp [P, topVec, N, σ, sigmaOdd, c₂, hA'_apply]; rfl
    have hQ22 : Q22 = -(hankel t0Seq (k + 1)) := by
      ext i j
      simp only [Q22, Q, Matrix.of_apply, Matrix.neg_apply, Matrix.submatrix_apply, id_eq, hankel]
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj]
        change P (Sum.inr i) (Equiv.swap c₁ c₂ c₂) = _
        rw [Equiv.swap_apply_right]
        simp [P, hcne, N_b, botVec, N, σ, sigmaOdd, c₁, T]
      · have h1 : (Sum.inr j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₁ := by simp [c₁]
        have h2 : (Sum.inr j : Fin (k + 2) ⊕ Fin (k + 1)) ≠ c₂ := by
          intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [c₂] at hv; omega
        have hjne0 : j ≠ 0 := fun h => hj0 (by rw [h]; rfl)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp [P, N_b, N, σ, sigmaOdd, hjne0, hj0, h1, h2, T]
    rw [hPQ, hQeq, Matrix.det_fromBlocks_zero₁₂, hQ11, hQ22, Matrix.det_neg, Fintype.card_fin]
    have hpow : -((-1 : ℤ) ^ (k + 1)) = (-1 : ℤ) ^ k := by rw [pow_succ]; ring
    calc -((hankel gSeq (k + 2)).det * ((-1 : ℤ) ^ (k + 1) * (hankel t0Seq (k + 1)).det))
        = (-((-1 : ℤ) ^ (k + 1))) * (hankel gSeq (k + 2)).det * (hankel t0Seq (k + 1)).det := by ring
      _ = (-1 : ℤ) ^ k * (hankel gSeq (k + 2)).det * (hankel t0Seq (k + 1)).det := by rw [hpow]
  rw [hdetN, hN1, hNt, hNb, hTT, hBB, hTB, hBT]
  simp only [Nat.add_sub_cancel, zero_add, add_zero]
  have hk2 : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (hankel sSeq (k + 2)).det * (hankel t1Seq (k + 1)).det +
        (-1 : ℤ) ^ k * (hankel gSeq (k + 2)).det * (hankel t0Seq (k + 1)).det)
      = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * ((hankel sSeq (k + 2)).det * (hankel t1Seq (k + 1)).det +
        (hankel gSeq (k + 2)).det * (hankel t0Seq (k + 1)).det) := by ring
    _ = _ := by rw [hk2, one_mul]

/-! #### Identity (4): `H_{2m}(G) = H_m(G) H_m(T_0) + H_{m+1}(S) H_{m-1}(T_1)` -/

private lemma hankel_G_even (k : ℕ) :
    (hankel gSeq (2 * (k + 1))).det =
      (hankel gSeq (k + 1)).det * (hankel t0Seq (k + 1)).det +
      (hankel sSeq (k + 2)).det * (hankel t1Seq k).det := by
  let m := k + 1
  let eC := eoEvenEquiv m
  let eR : Fin m ⊕ Fin m ≃ Fin (2 * m) := (Equiv.sumComm (Fin m) (Fin m)).trans eC
  let M11 : Matrix (Fin m) (Fin m) ℤ := hankel gSeq m
  let M12 : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => sSeq (i.val + j.val + 1) + sSeq (i.val + j.val + 2)
  let M21 : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => sSeq (i.val + j.val) + sSeq (i.val + j.val + 1)
  let M22 : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => sSeq (i.val + j.val + 1)
  let M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ := (hankel gSeq (2 * m)).submatrix eR eC
  have hdetM : M.det = (-1 : ℤ) ^ m * (hankel gSeq (2 * m)).det := by
    have h1 : M = ((hankel gSeq (2 * m)).submatrix eC eC).submatrix (Equiv.sumComm (Fin m) (Fin m)) id := rfl
    rw [h1, Matrix.det_permute, sign_sumComm, det_submatrix_equiv eC]
    simp
  have hM_eq : M = Matrix.fromBlocks M11 M12 M21 M22 := by
    ext x y; cases x with
    | inl i => cases y with
      | inl j =>
        simp only [M, M11, hankel, eR, eC, eoEvenEquiv, Equiv.trans_apply, Equiv.sumComm_apply,
          Sum.swap_inl, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 by omega, gSeq_odd]; rfl
      | inr j =>
        simp only [M, M12, eR, eC, eoEvenEquiv, Equiv.trans_apply, Equiv.sumComm_apply,
          Sum.swap_inl, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, hankel, Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val + 1) by omega, gSeq_even]
    | inr i => cases y with
      | inl j =>
        simp only [M, M21, eR, eC, eoEvenEquiv, Equiv.trans_apply, Equiv.sumComm_apply,
          Sum.swap_inr, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, hankel, Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + 2 * j.val = 2 * (i.val + j.val) by omega, gSeq_even]
      | inr j =>
        simp only [M, M22, eR, eC, eoEvenEquiv, Equiv.trans_apply, Equiv.sumComm_apply,
          Sum.swap_inr, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, hankel, Matrix.of_apply, Equiv.coe_fn_mk]
        rw [show 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 by omega, gSeq_odd]
  let W21 : Matrix (Fin m) (Fin m) ℤ := Rev m * M11 + M21
  have hW21 (i j : Fin m) : W21 i j = if i.val = 0 then sSeq j.val else 0 := by
    simp only [W21, Matrix.add_apply, Matrix.mul_apply, M11, M21, hankel, Matrix.of_apply, gSeq, sSeq]
    rw [sum_Rev_row]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte, lt_self_iff_false, ↓reduceDIte]; ring
    · simp only [h0, ↓reduceIte, show 0 < i.val by omega, ↓reduceDIte]
      rw [show i.val - 1 + j.val + 1 = i.val + j.val by omega]; ring
  let W12 : Matrix (Fin m) (Fin m) ℤ := M11 * Rev m + M12
  have hW12 (i j : Fin m) : W12 i j = if j.val = k then sSeq (i.val + m + 1) else 0 := by
    simp only [W12, Matrix.add_apply, Matrix.mul_apply, M11, M12, hankel, Matrix.of_apply, gSeq, sSeq]
    rw [sum_Rev_col]
    by_cases hjk : j.val = k
    · simp only [hjk, show ¬ (k + 1 < m) by dsimp [m]; omega, ↓reduceIte, ↓reduceDIte, sub_zero]
      rw [show i.val + k + 1 + 1 = i.val + m + 1 by dsimp [m]; omega]; ring
    · simp only [hjk, show j.val + 1 < m by dsimp [m]; omega, ↓reduceIte, ↓reduceDIte]
      rw [show i.val + (j.val + 1) + 1 = i.val + j.val + 2 by omega]; ring
  let W22 : Matrix (Fin m) (Fin m) ℤ := W21 * Rev m + (Rev m * M12 + M22)
  have hW22 (i j : Fin m) : W22 i j =
      if i.val = 0 then if j.val = k then sSeq m - t0Seq k else -t0Seq j.val
      else -t0Seq (i.val + j.val) := by
    simp only [W22, Matrix.add_apply, Matrix.mul_apply, hW21, M12, M22, Matrix.of_apply]
    rw [sum_Rev_col, sum_Rev_row]
    by_cases h0 : i.val = 0
    · by_cases hjk : j.val = k
      · simp only [h0, hjk, show ¬ (k + 1 < m) by dsimp [m]; omega, lt_self_iff_false,
          ↓reduceIte, ↓reduceDIte, sub_zero, t0Seq]
        rw [show 0 + k + 1 = m by dsimp [m]; omega, show 0 + k + 2 = m + 1 by dsimp [m]; omega]; ring
      · simp only [h0, hjk, show j.val + 1 < m by dsimp [m]; omega, lt_self_iff_false,
          ↓reduceIte, ↓reduceDIte, t0Seq]
        rw [show 0 + j.val + 1 = j.val + 1 by omega, show 0 + j.val + 2 = j.val + 2 by omega]; ring
    · simp only [h0, ↓reduceIte, show 0 < i.val by omega, ↓reduceDIte, t0Seq]
      rw [show i.val - 1 + j.val + 1 = i.val + j.val by omega,
        show i.val - 1 + j.val + 2 = i.val + j.val + 1 by omega]
      split_ifs <;> ring
  let L : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ := Matrix.fromBlocks 1 0 (Rev m) 1
  let U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ := Matrix.fromBlocks 1 (Rev m) 0 1
  let W : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ := Matrix.fromBlocks M11 W12 W21 W22
  have hLdet : L.det = 1 := by simp [L, Matrix.det_fromBlocks_zero₁₂]
  have hUdet : U.det = 1 := by simp [U, Matrix.det_fromBlocks_zero₂₁]
  have hprod : L * M * U = W := by
    rw [hM_eq]
    simp only [L, U, W, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, W12, W21, W22]
  have hdetW : W.det = (-1 : ℤ) ^ m * (hankel gSeq (2 * m)).det := by
    rw [← hdetM, ← hprod]; simp [Matrix.det_mul, hLdet, hUdet]
  let rPerm : Equiv.Perm (Fin m ⊕ Fin m) := Equiv.sumCongr (Equiv.refl _) (cycShift k)
  have hrSign : Equiv.Perm.sign rPerm = (-1 : ℤˣ) ^ k := by
    rw [show rPerm = Equiv.sumCongr (Equiv.refl _) (cycShift k) from rfl,
      Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul, cycShift_sign]
  set W' := W.submatrix rPerm id
  have hdetW' : W'.det = -(hankel gSeq (2 * m)).det := by
    rw [Matrix.det_permute, hrSign, hdetW]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    push_cast
    have : (-1 : ℤ) ^ k * (-1 : ℤ) ^ m = -1 := by
      dsimp [m]; rw [pow_succ]; calc (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * -1)
        = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * -1 := by ring
        _ = 1 * -1 := by rw [← mul_pow]; norm_num
        _ = -1 := one_mul _
    rw [← mul_assoc, this, neg_one_mul]
  let rLast : Fin m ⊕ Fin m := Sum.inr ⟨k, by dsimp [m]; omega⟩
  let leftVec : Fin m ⊕ Fin m → ℤ := fun x =>
    match x with | Sum.inl j => sSeq j.val | Sum.inr j => if j.val = k then sSeq m else 0
  let rightVec : Fin m ⊕ Fin m → ℤ := fun x =>
    match x with | Sum.inl _ => 0 | Sum.inr j => -t0Seq j.val
  have hrow_eq : (fun x => W' rLast x) = leftVec + rightVec := by
    funext x; cases x with
    | inl j =>
      simp [W', rPerm, rLast, cycShift_apply, W, hW21, leftVec, rightVec]
    | inr j =>
      simp only [W', Matrix.submatrix_apply, id_eq, rPerm, rLast, Equiv.sumCongr_apply,
        Sum.map_inr, cycShift_apply, lt_self_iff_false, ↓reduceIte, W, Matrix.fromBlocks_apply₂₂,
        hW22, Pi.add_apply, leftVec, rightVec]
      by_cases hjk : j.val = k <;> simp [hjk] <;> ring
  have hsplit : W'.det = (W'.updateRow rLast leftVec).det + (W'.updateRow rLast rightVec).det := by
    rw [← Matrix.det_updateRow_add]
    congr 1; ext i j; by_cases hi : i = rLast <;> simp [hi, hrow_eq]
  have hRight : (W'.updateRow rLast rightVec).det =
      -((hankel gSeq m).det * (hankel t0Seq m).det) := by
    set P := W'.updateRow rLast rightVec
    let P11 : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => P (Sum.inl i) (Sum.inl j)
    let P12 : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => P (Sum.inl i) (Sum.inr j)
    let P22 : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => P (Sum.inr i) (Sum.inr j)
    have hPeq : P = Matrix.fromBlocks P11 P12 0 P22 := by
      ext x y; cases x with
      | inl i => cases y <;> rfl
      | inr i => cases y with
        | inr j => rfl
        | inl j =>
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          by_cases hik : i.val = k
          · have heq : Sum.inr i = rLast := congrArg Sum.inr (Fin.ext hik)
            rw [heq]; simp [P, rightVec]
          · have hlt : i.val < k := by dsimp [m] at i; omega
            have hne : (Sum.inr i : Fin m ⊕ Fin m) ≠ rLast := by
              intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [rLast] at hv; omega
            simp [P, hne, W', rPerm, cycShift_apply, hlt, W, hW21]
    have hP11 : P11 = hankel gSeq m := by
      ext i j; simp [P11, P, show (Sum.inl i : Fin m ⊕ Fin m) ≠ rLast by simp [rLast],
        W', rPerm, W, M11, hankel]
    have hP22 : P22 = -((hankel t0Seq m).submatrix (cycShift k) id) := by
      ext i j
      simp only [P22, Matrix.of_apply, Matrix.neg_apply, Matrix.submatrix_apply, id_eq, hankel]
      by_cases hik : i.val = k
      · have heq : Sum.inr i = rLast := congrArg Sum.inr (Fin.ext hik)
        rw [heq]; simp [P, rightVec, cycShift_apply, hik]
      · have hlt : i.val < k := by dsimp [m] at i; omega
        have hne : (Sum.inr i : Fin m ⊕ Fin m) ≠ rLast := by
          intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [rLast] at hv; omega
        simp [P, hne, W', rPerm, cycShift_apply, hlt, W, hW22]
    rw [hPeq, Matrix.det_fromBlocks_zero₂₁, hP11, hP22, Matrix.det_neg, Fintype.card_fin,
      Matrix.det_permute, cycShift_sign]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hpow : (-1 : ℤ) ^ m * (-1 : ℤ) ^ k = -1 := by
      dsimp [m]; rw [pow_succ]; calc (-1 : ℤ) ^ k * -1 * (-1 : ℤ) ^ k
        = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * -1 := by ring
        _ = 1 * -1 := by rw [← mul_pow]; norm_num
        _ = -1 := one_mul _
    calc (hankel gSeq m).det * ((-1 : ℤ) ^ m * ((-1 : ℤ) ^ k * (hankel t0Seq m).det))
        = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ k) * ((hankel gSeq m).det * (hankel t0Seq m).det) := by ring
      _ = -((hankel gSeq m).det * (hankel t0Seq m).det) := by rw [hpow, neg_one_mul]
  have hLeft : (W'.updateRow rLast leftVec).det =
      -((hankel sSeq (k + 2)).det * (hankel t1Seq k).det) := by
    set P := W'.updateRow rLast leftVec
    let eS : Fin (k + 2) ⊕ Fin k ≃ Fin m ⊕ Fin m :=
      { toFun
          | Sum.inl i => if hi : i.val < m then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨k, by dsimp [m]; omega⟩
          | Sum.inr j => Sum.inr ⟨j.val, by dsimp [m]; omega⟩
        invFun
          | Sum.inl i => Sum.inl ⟨i.val, by dsimp [m] at i; omega⟩
          | Sum.inr j => if hj : j.val < k then Sum.inr ⟨j.val, hj⟩ else Sum.inl ⟨k + 1, by omega⟩
        left_inv x := by
          cases x with
          | inl i =>
            dsimp only
            by_cases hi : i.val < m
            · simp only [dif_pos hi]
            · simp only [dif_neg hi, show ¬ (k < k) by omega, ↓reduceDIte]
              exact congrArg Sum.inl (Fin.ext (by dsimp [m] at hi ⊢; omega))
          | inr j => dsimp only; simp only [dif_pos j.isLt]
        right_inv y := by
          cases y with
          | inl i => dsimp only; simp only [dif_pos i.isLt]
          | inr j =>
            dsimp only
            by_cases hj : j.val < k
            · simp only [dif_pos hj]
            · simp only [dif_neg hj, show ¬ (k + 1 < m) from by dsimp [m]; omega, ↓reduceDIte]
              exact congrArg Sum.inr (Fin.ext (by dsimp [m] at j ⊢; omega)) }
    set Q : Matrix (Fin (k + 2) ⊕ Fin k) (Fin (k + 2) ⊕ Fin k) ℤ := P.submatrix eS eS
    have hdetQ : Q.det = P.det := det_submatrix_equiv eS P
    let Q11 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := Matrix.of fun i j => Q (Sum.inl i) (Sum.inl j)
    let Q21 : Matrix (Fin k) (Fin (k + 2)) ℤ := Matrix.of fun i j => Q (Sum.inr i) (Sum.inl j)
    let Q22 : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => Q (Sum.inr i) (Sum.inr j)
    have hQeq : Q = Matrix.fromBlocks Q11 0 Q21 Q22 := by
      ext x y; cases x with
      | inr i => cases y <;> rfl
      | inl i => cases y with
        | inl j => rfl
        | inr j =>
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Q, Matrix.submatrix_apply, eS,
            Equiv.coe_fn_mk]
          by_cases hi : i.val < m
          · have hne : (Sum.inl ⟨i.val, hi⟩ : Fin m ⊕ Fin m) ≠ rLast := by simp [rLast]
            simp [hi, P, hne, W', rPerm, W, hW12, show j.val ≠ k by omega]
          · have hik : (Sum.inr ⟨k, by dsimp [m]; omega⟩ : Fin m ⊕ Fin m) = rLast := rfl
            simp [hi, P, hik, leftVec, show j.val ≠ k by omega]
    have hQ11 : Q11 = (hankel sSeq (k + 2)).submatrix (cycShift (k + 1)) id := by
      ext i j
      simp only [Q11, Q, Matrix.of_apply, Matrix.submatrix_apply, id_eq, eS, Equiv.coe_fn_mk,
        hankel, cycShift_apply]
      by_cases hi : i.val < m
      · have hne : (Sum.inl ⟨i.val, hi⟩ : Fin m ⊕ Fin m) ≠ rLast := by simp [rLast]
        by_cases hj : j.val < m
        · simp only [hi, hj, ↓reduceDIte]
          change (W'.updateRow rLast leftVec) (Sum.inl ⟨i.val, hi⟩) (Sum.inl ⟨j.val, hj⟩) = _
          rw [Matrix.updateRow_ne hne]
          simp only [W', Matrix.submatrix_apply, id_eq, rPerm, Equiv.sumCongr_apply, Sum.map_inl,
            Equiv.refl_apply, W, Matrix.fromBlocks_apply₁₁, M11, hankel, gSeq, Matrix.of_apply,
            show i.val < k + 1 by dsimp [m] at hi; omega, ↓reduceIte]
          rw [show i.val + 1 + j.val = i.val + j.val + 1 by omega]; rfl
        · simp only [hi, hj, ↓reduceDIte]
          change (W'.updateRow rLast leftVec) (Sum.inl ⟨i.val, hi⟩) (Sum.inr ⟨k, by dsimp [m]; omega⟩) = _
          rw [Matrix.updateRow_ne hne]
          simp only [W', Matrix.submatrix_apply, id_eq, rPerm, Equiv.sumCongr_apply, Sum.map_inl,
            Equiv.refl_apply, W, Matrix.fromBlocks_apply₁₂, hW12,
            show i.val < k + 1 by dsimp [m] at hi; omega, ↓reduceIte]
          congr 1; dsimp [m] at hj ⊢; omega
      · have hlt_f : ¬ (i.val < k + 1) := by dsimp [m] at hi; omega
        by_cases hj : j.val < m
        · simp [hi, hj, P, rLast, leftVec, hlt_f]
        · simp [hi, hj, P, rLast, leftVec, hlt_f, show j.val = k + 1 by dsimp [m] at hj; omega, m]
    have hQ22 : Q22 = -(hankel t1Seq k) := by
      ext i j
      simp only [Q22, Q, Matrix.of_apply, Matrix.neg_apply, Matrix.submatrix_apply, eS,
        Equiv.coe_fn_mk, hankel, t1Seq, t0Seq]
      have hne : (Sum.inr ⟨i.val, by dsimp [m]; omega⟩ : Fin m ⊕ Fin m) ≠ rLast := by
        intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [rLast] at hv; omega
      have hval : P (Sum.inr ⟨i.val, by dsimp [m]; omega⟩) (Sum.inr ⟨j.val, by dsimp [m]; omega⟩) =
          -(sSeq (i.val + 1 + j.val) + sSeq (i.val + 1 + j.val + 1) + sSeq (i.val + 1 + j.val + 2)) := by
        change (W'.updateRow rLast leftVec) (Sum.inr ⟨i.val, by dsimp [m]; omega⟩) (Sum.inr ⟨j.val, by dsimp [m]; omega⟩) = _
        rw [Matrix.updateRow_ne hne]
        simp only [W', Matrix.submatrix_apply, id_eq, rPerm, Equiv.sumCongr_apply, Sum.map_inr,
          cycShift_apply, i.isLt, ↓reduceIte, W, Matrix.fromBlocks_apply₂₂, hW22, Nat.add_one_ne_zero, t0Seq]
      rw [hval]
      rw [show i.val + 1 + j.val = i.val + j.val + 1 by omega,
        show i.val + j.val + 1 + 1 = i.val + j.val + 2 by omega,
        show i.val + j.val + 1 + 2 = i.val + j.val + 3 by omega]
    rw [← hdetQ, hQeq, Matrix.det_fromBlocks_zero₁₂, hQ11, hQ22, Matrix.det_neg, Fintype.card_fin,
      Matrix.det_permute, cycShift_sign]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hpow : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ k = -1 := by
      rw [pow_succ]; calc (-1 : ℤ) ^ k * -1 * (-1 : ℤ) ^ k
        = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * -1 := by ring
        _ = 1 * -1 := by rw [← mul_pow]; norm_num
        _ = -1 := one_mul _
    calc ((-1 : ℤ) ^ (k + 1) * (hankel sSeq (k + 2)).det) * ((-1 : ℤ) ^ k * (hankel t1Seq k).det)
        = ((-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ k) * ((hankel sSeq (k + 2)).det * (hankel t1Seq k).det) := by ring
      _ = -((hankel sSeq (k + 2)).det * (hankel t1Seq k).det) := by rw [hpow, neg_one_mul]
  dsimp only [m] at hdetW' hRight
  linarith

/-! #### Unconditional Desnanot-Jacobi identity over `ℤ` (via `Polynomial ℤ`) -/

private lemma border_det {R : Type*} [CommRing R] [IsDomain R] (k : ℕ)
    (a : R) (u v : Fin k → R) (A : Matrix (Fin k) (Fin k) R) (hA : A.det ≠ 0) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => a)
      (Matrix.of fun _ j => u j)
      (Matrix.of fun i _ => v i) A).det =
      a * A.det - ∑ r : Fin k, ∑ x : Fin k, u r * A.adjugate r x * v x := by
  let B := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => a)
    (Matrix.of fun _ j => u j) (Matrix.of fun i _ => v i) A
  let Q : Matrix (Fin 1) (Fin k) R := Matrix.of fun _ j => -(∑ r : Fin k, u r * A.adjugate r j)
  let P := Matrix.fromBlocks (A.det • (1 : Matrix (Fin 1) (Fin 1) R)) Q
    (0 : Matrix (Fin k) (Fin 1) R) (1 : Matrix (Fin k) (Fin k) R)
  have hPdet : P.det = A.det := by simp [P, Matrix.det_fromBlocks_zero₂₁]
  have hmul : P * B = Matrix.fromBlocks
      (Matrix.of fun _ _ : Fin 1 => a * A.det - ∑ r : Fin k, ∑ x : Fin k, u r * A.adjugate r x * v x)
      0 (Matrix.of fun i _ => v i) A := by
    ext x y; cases x with
    | inl i => cases y with
      | inl j =>
        fin_cases i; fin_cases j
        simp only [P, B, Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁,
          Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          smul_eq_mul, Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.zero_eta,
          ↓reduceIte, mul_one]
        have hswap : ∑ x : Fin k, -(∑ r : Fin k, u r * A.adjugate r x) * v x =
            -(∑ r : Fin k, ∑ x : Fin k, u r * A.adjugate r x * v x) := by
          simp_rw [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
        rw [hswap]; ring
      | inr j =>
        fin_cases i
        simp only [P, B, Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₂,
          Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          smul_eq_mul, Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.zero_apply,
          Fin.zero_eta, ↓reduceIte, mul_one]
        have hsum : ∑ x : Fin k, -(∑ r : Fin k, u r * A.adjugate r x) * A x j = -(u j * A.det) := by
          simp_rw [neg_mul, Finset.sum_neg_distrib]; congr 1
          calc ∑ x : Fin k, (∑ r : Fin k, u r * A.adjugate r x) * A x j
              = ∑ r : Fin k, u r * ∑ x : Fin k, A.adjugate r x * A x j := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by ring
            _ = ∑ r : Fin k, u r * (A.adjugate * A) r j := rfl
            _ = u j * A.det := by rw [Matrix.adjugate_mul]; simp [Matrix.smul_apply, Matrix.one_apply]
        rw [hsum]; ring
    | inr i => cases y <;> simp [P, B, Matrix.fromBlocks_multiply]
  have hdet_eq : A.det * B.det =
      A.det * (a * A.det - ∑ r : Fin k, ∑ x : Fin k, u r * A.adjugate r x * v x) := by
    have h1 : A.det * B.det =
        (a * A.det - ∑ r : Fin k, ∑ x : Fin k, u r * A.adjugate r x * v x) * A.det :=
      calc A.det * B.det
          = P.det * B.det := by rw [hPdet]
        _ = (P * B).det := (Matrix.det_mul P B).symm
        _ = (a * A.det - ∑ r : Fin k, ∑ x : Fin k, u r * A.adjugate r x * v x) * A.det := by
            rw [hmul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]; rfl
    rw [h1, mul_comm]
  exact mul_left_cancel₀ hA hdet_eq

private lemma det_desnanot_jacobi_domain {R : Type*} [CommRing R] [IsDomain R] (k : ℕ)
    (a b c d : R) (u y v w : Fin k → R) (A : Matrix (Fin k) (Fin k) R) (hA : A.det ≠ 0) :
    let M : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin k) ((Fin 1 ⊕ Fin 1) ⊕ Fin k) R :=
      Matrix.fromBlocks
        (Matrix.of fun i j => match i, j with
          | Sum.inl _, Sum.inl _ => a | Sum.inl _, Sum.inr _ => b
          | Sum.inr _, Sum.inl _ => c | Sum.inr _, Sum.inr _ => d)
        (Matrix.of fun i j => match i with | Sum.inl _ => u j | Sum.inr _ => y j)
        (Matrix.of fun i j => match j with | Sum.inl _ => v i | Sum.inr _ => w i)
        A
    let M_tl := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => a) (Matrix.of fun _ j => u j)
      (Matrix.of fun i _ => v i) A
    let M_tr := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => b) (Matrix.of fun _ j => u j)
      (Matrix.of fun i _ => w i) A
    let M_bl := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => c) (Matrix.of fun _ j => y j)
      (Matrix.of fun i _ => v i) A
    let M_br := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => d) (Matrix.of fun _ j => y j)
      (Matrix.of fun i _ => w i) A
    M.det * A.det = M_tl.det * M_br.det - M_tr.det * M_bl.det := by
  intro M M_tl M_tr M_bl M_br
  let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin k) R := Matrix.of fun i j =>
    match i with
    | Sum.inl _ => -(∑ r : Fin k, u r * A.adjugate r j)
    | Sum.inr _ => -(∑ r : Fin k, y r * A.adjugate r j)
  let P : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin k) ((Fin 1 ⊕ Fin 1) ⊕ Fin k) R :=
    Matrix.fromBlocks (A.det • 1) Q 0 1
  have hPdet : P.det = A.det ^ 2 := by
    simp [P, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin]
  have hsum_adj (z : Fin k → R) (j : Fin k) :
      ∑ x : Fin k, -(∑ r : Fin k, z r * A.adjugate r x) * A x j = -(z j * A.det) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]; congr 1
    calc ∑ x : Fin k, (∑ r : Fin k, z r * A.adjugate r x) * A x j
        = ∑ r : Fin k, z r * ∑ x : Fin k, A.adjugate r x * A x j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ r : Fin k, z r * (A.adjugate * A) r j := rfl
      _ = z j * A.det := by rw [Matrix.adjugate_mul]; simp [Matrix.smul_apply, Matrix.one_apply]
  have hsum_v (z t : Fin k → R) :
      ∑ x : Fin k, -(∑ r : Fin k, z r * A.adjugate r x) * t x =
        -(∑ r : Fin k, ∑ x : Fin k, z r * A.adjugate r x * t x) := by
    simp_rw [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R :=
    Matrix.of fun i j => match i, j with
      | Sum.inl _, Sum.inl _ => M_tl.det | Sum.inl _, Sum.inr _ => M_tr.det
      | Sum.inr _, Sum.inl _ => M_bl.det | Sum.inr _, Sum.inr _ => M_br.det
  have hmul : P * M = Matrix.fromBlocks S 0
      (Matrix.of fun i j => match j with | Sum.inl _ => v i | Sum.inr _ => w i) A := by
    have htl := border_det k a u v A hA
    have htr := border_det k b u w A hA
    have hbl := border_det k c y v A hA
    have hbr := border_det k d y w A hA
    ext x z; cases x with
    | inl i => cases z with
      | inl j =>
        cases i with
        | inl i => fin_cases i; cases j with
          | inl j => fin_cases j; simp only [P, M, Q, S, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Fin.zero_eta, ↓reduceIte, mul_one, mul_zero, Fintype.sum_sum_type, Fin.sum_univ_one, zero_add, add_zero, hsum_v, reduceCtorEq]; rw [htl]; ring
          | inr j => fin_cases j; simp only [P, M, Q, S, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Fin.zero_eta, ↓reduceIte, mul_one, mul_zero, Fintype.sum_sum_type, Fin.sum_univ_one, zero_add, add_zero, hsum_v, reduceCtorEq]; rw [htr]; ring
        | inr i => fin_cases i; cases j with
          | inl j => fin_cases j; simp only [P, M, Q, S, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Fin.zero_eta, ↓reduceIte, mul_one, mul_zero, Fintype.sum_sum_type, Fin.sum_univ_one, zero_add, add_zero, hsum_v, reduceCtorEq]; rw [hbl]; ring
          | inr j => fin_cases j; simp only [P, M, Q, S, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Fin.zero_eta, ↓reduceIte, mul_one, mul_zero, Fintype.sum_sum_type, Fin.sum_univ_one, zero_add, add_zero, hsum_v, reduceCtorEq]; rw [hbr]; ring
      | inr j =>
        cases i with
        | inl i => fin_cases i; simp only [P, M, Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Fin.zero_eta, ↓reduceIte, mul_one, mul_zero, Fintype.sum_sum_type, Fin.sum_univ_one, zero_add, add_zero, Matrix.zero_apply, hsum_adj, reduceCtorEq]; ring
        | inr i => fin_cases i; simp only [P, M, Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Fin.zero_eta, ↓reduceIte, mul_one, mul_zero, Fintype.sum_sum_type, Fin.sum_univ_one, zero_add, add_zero, Matrix.zero_apply, hsum_adj, reduceCtorEq]; ring
    | inr i => cases z <;> simp [P, M, Matrix.fromBlocks_multiply]
  have hSdet : S.det = M_tl.det * M_br.det - M_tr.det * M_bl.det := by
    let e2 : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
      { toFun | Sum.inl _ => 0 | Sum.inr _ => 1
        invFun | 0 => Sum.inl 0 | 1 => Sum.inr 0
        left_inv x := by cases x with | inl i => fin_cases i; rfl | inr i => fin_cases i; rfl
        right_inv j := by fin_cases j <;> rfl }
    rw [← det_submatrix_equiv e2.symm S, Matrix.det_fin_two]
    simp [S, e2]
  have hdet2 : A.det * (M.det * A.det) = A.det * (M_tl.det * M_br.det - M_tr.det * M_bl.det) := by
    have h1 : (P * M).det = (A.det ^ 2) * M.det := by rw [Matrix.det_mul, hPdet]
    rw [hmul, Matrix.det_fromBlocks_zero₁₂, hSdet] at h1
    calc A.det * (M.det * A.det) = A.det ^ 2 * M.det := by ring
      _ = (M_tl.det * M_br.det - M_tr.det * M_bl.det) * A.det := h1.symm
      _ = A.det * (M_tl.det * M_br.det - M_tr.det * M_bl.det) := by ring
  exact mul_left_cancel₀ hA hdet2

private lemma det_add_X_ne_zero (k : ℕ) (A : Matrix (Fin k) (Fin k) ℤ) :
    (A.map (Polynomial.C : ℤ →+* ℤ[X]) + (Polynomial.X : ℤ[X]) • 1).det ≠ 0 := by
  set B : Matrix (Fin k) (Fin k) ℤ[X] := A.map Polynomial.C + (Polynomial.X : ℤ[X]) • (1 : Matrix (Fin k) (Fin k) ℤ[X])
  have hcoeff : B.det.coeff k = 1 := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, one_mul, Equiv.Perm.coe_one, id_eq]
      have hterm : ∀ i : Fin k, (B i i).coeff 1 = 1 ∧ (B i i).natDegree ≤ 1 := fun i =>
        ⟨by
          have hci : (↑(A i i) : ℤ[X]).coeff 1 = 0 := by
            rw [show (↑(A i i) : ℤ[X]) = Polynomial.C (A i i) from by simp, Polynomial.coeff_C]
            simp
          simp [B, Polynomial.coeff_C, Polynomial.coeff_X, hci],
         (Polynomial.natDegree_add_le _ _).trans (max_le (by simp [Polynomial.natDegree_C]) (by simp [Polynomial.natDegree_X]))⟩
      have hprod : ∀ s : Finset (Fin k),
          (∏ i ∈ s, B i i).natDegree ≤ s.card ∧ (∏ i ∈ s, B i i).coeff s.card = 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          refine ⟨(Polynomial.natDegree_mul_le).trans (by have := (hterm a).2; omega), ?_⟩
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, s.card)]
          · simp [(hterm a).1, ih.2]
          · intro p hp hne
            have hp' : p.1 + p.2 = s.card + 1 := by simpa using hp
            by_cases h1 : p.1 > 1
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hterm a).2.trans_lt h1), zero_mul]
            · have h2 : p.2 > s.card := by
                by_contra hc; exact hne (Prod.ext (by omega) (by omega))
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ih.1.trans_lt h2), mul_zero]
          · intro h; simp at h; omega
      simpa [Fintype.card_fin] using (hprod Finset.univ).2
    · intro σ _ hne
      have hlt_deg : (∏ i : Fin k, B (σ i) i).natDegree < k := by
        have hnot : ∃ i : Fin k, σ i ≠ i := by
          by_contra h; push Not at h; exact hne (Equiv.ext h)
        obtain ⟨i₀, hi₀⟩ := hnot
        have hdeg_i (i : Fin k) : (B (σ i) i).natDegree ≤ if σ i = i then 1 else 0 := by
          by_cases h : σ i = i
          · simp only [h, ↓reduceIte, B, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
              Matrix.one_apply_eq, smul_eq_mul, mul_one]
            exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
          · simp only [h, ↓reduceIte, B, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
              Matrix.one_apply_ne h, smul_eq_mul, mul_zero, add_zero, Polynomial.natDegree_C, le_refl]
        have hsum_le : ∑ i : Fin k, (B (σ i) i).natDegree < k := by
          have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdeg_i i)
          have h2 : ∑ i : Fin k, (if σ i = i then 1 else 0) < k := by
            have := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => if σ i = i then 1 else 0)
              (g := fun _ => 1) (fun i _ => by split_ifs <;> omega) ⟨i₀, Finset.mem_univ _, by simp [hi₀]⟩
            simpa using this
          exact h1.trans_lt h2
        exact (Polynomial.natDegree_prod_le _ _).trans_lt hsum_le
      have hc : (Equiv.Perm.sign σ • ∏ i : Fin k, B (σ i) i).coeff k =
          (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin k, B (σ i) i).coeff k := by
        rw [Units.smul_def, zsmul_eq_mul]
        have : ((Equiv.Perm.sign σ : ℤ) : ℤ[X]) = Polynomial.C (Equiv.Perm.sign σ : ℤ) := rfl
        rw [this, Polynomial.coeff_C_mul]
      rw [hc, Polynomial.coeff_eq_zero_of_natDegree_lt hlt_deg, mul_zero]
    · intro h; simp at h
  intro hz; rw [hz, Polynomial.coeff_zero] at hcoeff; exact zero_ne_one hcoeff

private lemma mapMatrix_fromBlocks {R S α β : Type*} [CommRing R] [CommRing S]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : R →+* S)
    (P : Matrix α α R) (Q : Matrix α β R) (U : Matrix β α R) (V : Matrix β β R) :
    (Matrix.fromBlocks P Q U V).map f =
      Matrix.fromBlocks (P.map f) (Q.map f) (U.map f) (V.map f) := by
  ext x y; cases x <;> cases y <;> rfl

private lemma det_desnanot_jacobi (k : ℕ)
    (a b c d : ℤ) (u y v w : Fin k → ℤ) (A : Matrix (Fin k) (Fin k) ℤ) :
    let M : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin k) ((Fin 1 ⊕ Fin 1) ⊕ Fin k) ℤ :=
      Matrix.fromBlocks
        (Matrix.of fun i j => match i, j with
          | Sum.inl _, Sum.inl _ => a | Sum.inl _, Sum.inr _ => b
          | Sum.inr _, Sum.inl _ => c | Sum.inr _, Sum.inr _ => d)
        (Matrix.of fun i j => match i with | Sum.inl _ => u j | Sum.inr _ => y j)
        (Matrix.of fun i j => match j with | Sum.inl _ => v i | Sum.inr _ => w i)
        A
    let M_tl := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => a) (Matrix.of fun _ j => u j)
      (Matrix.of fun i _ => v i) A
    let M_tr := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => b) (Matrix.of fun _ j => u j)
      (Matrix.of fun i _ => w i) A
    let M_bl := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => c) (Matrix.of fun _ j => y j)
      (Matrix.of fun i _ => v i) A
    let M_br := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => d) (Matrix.of fun _ j => y j)
      (Matrix.of fun i _ => w i) A
    M.det * A.det = M_tl.det * M_br.det - M_tr.det * M_bl.det := by
  intro M M_tl M_tr M_bl M_br
  let C : ℤ →+* ℤ[X] := Polynomial.C
  let AX : Matrix (Fin k) (Fin k) ℤ[X] := A.map C + (Polynomial.X : ℤ[X]) • 1
  have hpoly := det_desnanot_jacobi_domain k (C a) (C b) (C c) (C d)
    (fun i => C (u i)) (fun i => C (y i)) (fun i => C (v i)) (fun i => C (w i)) AX
    (det_add_X_ne_zero k A)
  let ev : ℤ[X] →+* ℤ := Polynomial.evalRingHom 0
  have hev := congrArg ev hpoly
  have hAX_ev : AX.map ev = A := by
    ext i j; simp [AX, ev, C, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
  simp only [map_mul, map_sub, RingHom.map_det,
    RingHom.mapMatrix_apply, mapMatrix_fromBlocks, hAX_ev] at hev
  have h1 : (Matrix.of fun (i j : Fin 1 ⊕ Fin 1) => match i, j with
      | Sum.inl _, Sum.inl _ => C a | Sum.inl _, Sum.inr _ => C b
      | Sum.inr _, Sum.inl _ => C c | Sum.inr _, Sum.inr _ => C d).map ev =
      Matrix.of fun i j => match i, j with
      | Sum.inl _, Sum.inl _ => a | Sum.inl _, Sum.inr _ => b
      | Sum.inr _, Sum.inl _ => c | Sum.inr _, Sum.inr _ => d := by
    ext i j; cases i <;> cases j <;> simp [ev, C]
  have h2 : (Matrix.of fun (i : Fin 1 ⊕ Fin 1) (j : Fin k) => match i with
      | Sum.inl _ => C (u j) | Sum.inr _ => C (y j)).map ev =
      Matrix.of fun i j => match i with | Sum.inl _ => u j | Sum.inr _ => y j := by
    ext i j; cases i <;> simp [ev, C]
  have h3 : (Matrix.of fun (i : Fin k) (j : Fin 1 ⊕ Fin 1) => match j with
      | Sum.inl _ => C (v i) | Sum.inr _ => C (w i)).map ev =
      Matrix.of fun i j => match j with | Sum.inl _ => v i | Sum.inr _ => w i := by
    ext i j; cases j <;> simp [ev, C]
  have hsc (z : ℤ) : (Matrix.of fun _ _ : Fin 1 => C z).map ev = Matrix.of fun _ _ : Fin 1 => z := by
    ext i j; simp [ev, C]
  have hrow (f : Fin k → ℤ) : (Matrix.of fun (_ : Fin 1) j => C (f j)).map ev = Matrix.of fun _ j => f j := by
    ext i j; simp [ev, C]
  have hcol (f : Fin k → ℤ) : (Matrix.of fun i (_ : Fin 1) => C (f i)).map ev = Matrix.of fun i _ => f i := by
    ext i j; simp [ev, C]
  simp only [h1, h2, h3, hsc, hrow, hcol] at hev
  exact hev

private lemma hankel_desnanot_jacobi (f : ℕ → ℤ) (k : ℕ) :
    (hankel f (k + 2)).det * (hankel (fun i => f (i + 2)) k).det =
      (hankel f (k + 1)).det * (hankel (fun i => f (i + 2)) (k + 1)).det -
      (hankel (fun i => f (i + 1)) (k + 1)).det ^ 2 := by
  let e : (Fin 1 ⊕ Fin 1) ⊕ Fin k ≃ Fin (k + 2) :=
    { toFun
        | Sum.inl (Sum.inl _) => ⟨0, by omega⟩
        | Sum.inl (Sum.inr _) => ⟨k + 1, by omega⟩
        | Sum.inr i => ⟨i.val + 1, by omega⟩
      invFun j :=
        if h0 : j.val = 0 then Sum.inl (Sum.inl 0)
        else if hk : j.val = k + 1 then Sum.inl (Sum.inr 0)
        else Sum.inr ⟨j.val - 1, by omega⟩
      left_inv x := by
        cases x with
        | inl y => cases y with
          | inl i => fin_cases i; simp
          | inr i => fin_cases i; simp
        | inr i => simp [ne_of_lt i.isLt]
      right_inv j := by
        dsimp only
        by_cases h0 : j.val = 0
        · rw [dif_pos h0]; exact Fin.ext h0.symm
        · by_cases hk : j.val = k + 1
          · rw [dif_neg h0, dif_pos hk]; exact Fin.ext hk.symm
          · rw [dif_neg h0, dif_neg hk]; exact Fin.ext (by dsimp; omega) }
  let e1 : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
    { toFun | Sum.inl _ => ⟨0, by omega⟩ | Sum.inr i => ⟨i.val + 1, by omega⟩
      invFun j := if h0 : j.val = 0 then Sum.inl 0 else Sum.inr ⟨j.val - 1, by omega⟩
      left_inv x := by cases x with | inl i => fin_cases i; simp | inr i => simp
      right_inv j := by
        dsimp only
        by_cases h0 : j.val = 0
        · rw [dif_pos h0]; exact Fin.ext h0.symm
        · rw [dif_neg h0]; exact Fin.ext (by dsimp; omega) }
  let e2 : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
    { toFun | Sum.inl _ => ⟨k, by omega⟩ | Sum.inr i => ⟨i.val, by omega⟩
      invFun j := if hk : j.val = k then Sum.inl 0 else Sum.inr ⟨j.val, by omega⟩
      left_inv x := by
        cases x with
        | inl i => fin_cases i; simp
        | inr i => simp; exact ne_of_lt i.isLt
      right_inv j := by
        dsimp only
        by_cases hk : j.val = k
        · rw [dif_pos hk]; exact Fin.ext hk.symm
        · rw [dif_neg hk] }
  have hdj := det_desnanot_jacobi k
    (f 0) (f (k + 1)) (f (k + 1)) (f (2 * k + 2))
    (fun j => f (j.val + 1)) (fun j => f (k + 1 + (j.val + 1)))
    (fun i => f (i.val + 1)) (fun i => f (i.val + 1 + (k + 1)))
    (hankel (fun i => f (i + 2)) k)
  dsimp only at hdj
  have hM : (Matrix.fromBlocks
      (Matrix.of fun (i j : Fin 1 ⊕ Fin 1) => match i, j with
        | Sum.inl _, Sum.inl _ => f 0 | Sum.inl _, Sum.inr _ => f (k + 1)
        | Sum.inr _, Sum.inl _ => f (k + 1) | Sum.inr _, Sum.inr _ => f (2 * k + 2))
      (Matrix.of fun (i : Fin 1 ⊕ Fin 1) (j : Fin k) => match i with
        | Sum.inl _ => f (j.val + 1) | Sum.inr _ => f (k + 1 + (j.val + 1)))
      (Matrix.of fun (i : Fin k) (j : Fin 1 ⊕ Fin 1) => match j with
        | Sum.inl _ => f (i.val + 1) | Sum.inr _ => f (i.val + 1 + (k + 1)))
      (hankel (fun i => f (i + 2)) k)).det = (hankel f (k + 2)).det := by
    rw [← det_submatrix_equiv e (hankel f (k + 2))]
    congr 1; ext x y
    cases x with
    | inl xi => cases xi <;> cases y with
      | inl yj => cases yj <;> simp [e, hankel] <;> ring_nf
      | inr j => simp [e, hankel]
    | inr i => cases y with
      | inl yj => cases yj <;> simp [e, hankel]
      | inr j => simp [e, hankel]; congr 1; omega
  have htl : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => f 0)
      (Matrix.of fun _ j => f (j.val + 1)) (Matrix.of fun i _ => f (i.val + 1))
      (hankel (fun i => f (i + 2)) k)).det = (hankel f (k + 1)).det := by
    rw [← det_submatrix_equiv e1 (hankel f (k + 1))]
    congr 1; ext x y; cases x <;> cases y <;> simp [e1, hankel] <;> congr 1 <;> omega
  have hbr : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => f (2 * k + 2))
      (Matrix.of fun _ j => f (k + 1 + (j.val + 1))) (Matrix.of fun i _ => f (i.val + 1 + (k + 1)))
      (hankel (fun i => f (i + 2)) k)).det = (hankel (fun i => f (i + 2)) (k + 1)).det := by
    rw [← det_submatrix_equiv e2 (hankel (fun i => f (i + 2)) (k + 1))]
    congr 1; ext x y; cases x <;> cases y <;> simp [e2, hankel] <;> congr 1 <;> omega
  let p : Equiv.Perm (Fin (k + 1)) := e1.symm.trans e2
  have htr : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => f (k + 1))
      (Matrix.of fun _ j => f (j.val + 1)) (Matrix.of fun i _ => f (i.val + 1 + (k + 1)))
      (hankel (fun i => f (i + 2)) k)).det =
      (Equiv.Perm.sign p : ℤ) * (hankel (fun i => f (i + 1)) (k + 1)).det := by
    have hsub : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => f (k + 1))
        (Matrix.of fun _ j => f (j.val + 1)) (Matrix.of fun i _ => f (i.val + 1 + (k + 1)))
        (hankel (fun i => f (i + 2)) k)) =
        ((hankel (fun i => f (i + 1)) (k + 1)).submatrix id p).submatrix e1 e1 := by
      ext x y; cases x with
      | inl i => cases y with
        | inl j => simp [p, e1, e2, hankel]
        | inr j => simp [p, e1, e2, hankel]
      | inr i => cases y with
        | inl j => simp [p, e1, e2, hankel]; congr 1
        | inr j => simp [p, e1, e2, hankel]; congr 1; omega
    rw [hsub, det_submatrix_equiv e1, Matrix.det_permute']; simp
  have hbl : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => f (k + 1))
      (Matrix.of fun _ j => f (k + 1 + (j.val + 1))) (Matrix.of fun i _ => f (i.val + 1))
      (hankel (fun i => f (i + 2)) k)).det =
      (Equiv.Perm.sign p : ℤ) * (hankel (fun i => f (i + 1)) (k + 1)).det := by
    have hsub : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => f (k + 1))
        (Matrix.of fun _ j => f (k + 1 + (j.val + 1))) (Matrix.of fun i _ => f (i.val + 1))
        (hankel (fun i => f (i + 2)) k)) =
        ((hankel (fun i => f (i + 1)) (k + 1)).submatrix p id).submatrix e1 e1 := by
      ext x y; cases x with
      | inl i => cases y with
        | inl j => simp [p, e1, e2, hankel]
        | inr j => simp [p, e1, e2, hankel]; congr 1; omega
      | inr i => cases y with
        | inl j => simp [p, e1, e2, hankel, show i.val ≠ k by omega]
        | inr j => simp [p, e1, e2, hankel]; congr 1
    rw [hsub, det_submatrix_equiv e1, Matrix.det_permute]; simp
  have hsq_sign : (Equiv.Perm.sign p : ℤ) * (Equiv.Perm.sign p : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  rw [hM, htl, hbr, htr, hbl] at hdj
  calc (hankel f (k + 2)).det * (hankel (fun i => f (i + 2)) k).det
      = (hankel f (k + 1)).det * (hankel (fun i => f (i + 2)) (k + 1)).det -
        ((Equiv.Perm.sign p : ℤ) * (Equiv.Perm.sign p : ℤ)) *
        (hankel (fun i => f (i + 1)) (k + 1)).det ^ 2 := by linarith
    _ = (hankel f (k + 1)).det * (hankel (fun i => f (i + 2)) (k + 1)).det -
        (hankel (fun i => f (i + 1)) (k + 1)).det ^ 2 := by rw [hsq_sign, one_mul]

/-! #### Eisenstein-square theorems -/

private lemma eisenstein_square_even (k : ℕ)
    (hz : (hankel gSeq (2 * (k + 1))).det = 0) :
    IsSquare ((hankel sSeq (2 * (k + 1))).det * (hankel s2Seq (2 * (k + 1))).det) := by
  let m := k + 1
  have hdj := hankel_desnanot_jacobi sSeq (2 * k + 1)
  have h5 := hankel_S2_odd k
  have h4 := hankel_G_even k
  have hdj' : (hankel sSeq (2 * m)).det * (hankel s2Seq (2 * m)).det =
      (hankel sSeq (2 * m + 1)).det * (hankel s2Seq (2 * k + 1)).det := by
    have h1' : (hankel (fun i => sSeq (i + 1)) (2 * k + 1 + 1)).det = (hankel gSeq (2 * m)).det := rfl
    have h2' : (hankel sSeq (2 * k + 1 + 1)).det = (hankel sSeq (2 * m)).det := rfl
    have h3' : (hankel (fun i => sSeq (i + 2)) (2 * k + 1 + 1)).det = (hankel s2Seq (2 * m)).det := rfl
    have h4' : (hankel (fun i => sSeq (i + 2)) (2 * k + 1)).det = (hankel s2Seq (2 * k + 1)).det := rfl
    have h5' : (hankel sSeq (2 * k + 1 + 2)).det = (hankel sSeq (2 * m + 1)).det := rfl
    rw [h1', h2', h3', h4', h5', hz] at hdj
    linarith
  have hsign : (-1 : ℤ) ^ m * (-1 : ℤ) ^ k = -1 := by
    dsimp [m]; rw [pow_succ]; calc (-1 : ℤ) ^ k * -1 * (-1 : ℤ) ^ k
      = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * -1 := by ring
      _ = 1 * -1 := by rw [← mul_pow]; norm_num
      _ = -1 := one_mul _
  have hV : (hankel sSeq (m + 1)).det * (hankel t1Seq k).det =
      -((hankel gSeq m).det * (hankel t0Seq m).det) := by
    change (hankel gSeq (2 * m)).det = 0 at hz; linarith
  refine ⟨(hankel gSeq m).det * (hankel t0Seq m).det, ?_⟩
  rw [hdj', hankel_S_odd m, h5]
  calc ((-1 : ℤ) ^ m * (hankel sSeq (m + 1)).det * (hankel t0Seq m).det) *
        ((-1 : ℤ) ^ k * (hankel gSeq m).det * (hankel t1Seq k).det)
      = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ k) *
        ((hankel gSeq m).det * (hankel t0Seq m).det) *
        ((hankel sSeq (m + 1)).det * (hankel t1Seq k).det) := by ring
    _ = -1 * ((hankel gSeq m).det * (hankel t0Seq m).det) *
        (-((hankel gSeq m).det * (hankel t0Seq m).det)) := by rw [hsign, hV]
    _ = ((hankel gSeq m).det * (hankel t0Seq m).det) *
        ((hankel gSeq m).det * (hankel t0Seq m).det) := by ring

private lemma eisenstein_square_odd (m : ℕ) (hm : 1 ≤ m)
    (hz : (hankel gSeq (2 * m + 1)).det = 0) :
    IsSquare (-((hankel sSeq (2 * m + 2)).det * (hankel s2Seq (2 * m)).det)) := by
  have hdj := hankel_desnanot_jacobi sSeq (2 * m)
  have h1 := hankel_S_odd m
  have h5 := hankel_S2_odd m
  have h3 := hankel_G_odd m hm
  have hdj' : (hankel sSeq (2 * m + 2)).det * (hankel s2Seq (2 * m)).det =
      (hankel sSeq (2 * m + 1)).det * (hankel s2Seq (2 * m + 1)).det := by
    have h1' : (hankel (fun i => sSeq (i + 1)) (2 * m + 1)).det = (hankel gSeq (2 * m + 1)).det := rfl
    have h2' : (hankel (fun i => sSeq (i + 2)) (2 * m)).det = (hankel s2Seq (2 * m)).det := rfl
    have h4' : (hankel (fun i => sSeq (i + 2)) (2 * m + 1)).det = (hankel s2Seq (2 * m + 1)).det := rfl
    rw [h1', h2', h4', hz] at hdj
    linarith
  have hsign : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hY : (hankel gSeq (m + 1)).det * (hankel t0Seq m).det =
      -((hankel sSeq (m + 1)).det * (hankel t1Seq m).det) := by linarith
  refine ⟨(hankel sSeq (m + 1)).det * (hankel t1Seq m).det, ?_⟩
  rw [hdj', h1, h5]
  calc -(((-1 : ℤ) ^ m * (hankel sSeq (m + 1)).det * (hankel t0Seq m).det) *
          ((-1 : ℤ) ^ m * (hankel gSeq (m + 1)).det * (hankel t1Seq m).det))
      = -(((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) *
          ((hankel sSeq (m + 1)).det * (hankel t1Seq m).det) *
          ((hankel gSeq (m + 1)).det * (hankel t0Seq m).det)) := by ring
    _ = -((1 : ℤ) * ((hankel sSeq (m + 1)).det * (hankel t1Seq m).det) *
          (-((hankel sSeq (m + 1)).det * (hankel t1Seq m).det))) := by rw [hsign, hY]
    _ = ((hankel sSeq (m + 1)).det * (hankel t1Seq m).det) *
        ((hankel sSeq (m + 1)).det * (hankel t1Seq m).det) := by ring

/-! ### Public reduction hypotheses and `main` -/

/-- Even sizes `n = 4a` (`a ≥ 2`): if `H_{4a}(S) * H_{4a}(S^(2))` is a perfect square,
then `H_{4a}(G) ≠ 0`. -/
def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ a →
    IsSquare ((Matrix.of fun i j : Fin (4 * a) => (stern ((i : ℕ) + (j : ℕ)) : ℤ)).det *
              (Matrix.of fun i j : Fin (4 * a) => (stern ((i : ℕ) + (j : ℕ) + 2) : ℤ)).det) →
    (Matrix.of fun i j : Fin (4 * a) => (stern ((i : ℕ) + (j : ℕ) + 1) : ℤ)).det ≠ 0

/-- Odd sizes `n = 4a + 1` (`a ≥ 2`): if `-(H_{4a+2}(S) * H_{4a}(S^(2)))` is a perfect square,
then `H_{4a+1}(G) ≠ 0`. -/
def H2 : Prop :=
  ∀ a : ℕ, 2 ≤ a →
    IsSquare (-((Matrix.of fun i j : Fin (4 * a + 2) => (stern ((i : ℕ) + (j : ℕ)) : ℤ)).det *
                (Matrix.of fun i j : Fin (4 * a) => (stern ((i : ℕ) + (j : ℕ) + 2) : ℤ)).det)) →
    (Matrix.of fun i j : Fin (4 * a + 1) => (stern ((i : ℕ) + (j : ℕ) + 1) : ℤ)).det ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_stern_shifted_hankel_determinants_nonvanishing.main := by
  intro h1 h2 n hn1 hn4
  by_cases h23 : n % 4 = 2 ∨ n % 4 = 3
  · exact stern_shifted_hankel_mod4_2_3 n h23
  · by_cases hlt : n < 8
    · rcases (show n = 1 ∨ n = 5 by omega) with rfl | rfl
      · exact stern_shifted_hankel_one
      · exact stern_shifted_hankel_five
    · rcases (show n % 4 = 0 ∨ n % 4 = 1 by omega) with h0 | h1m
      · obtain ⟨a, rfl⟩ : ∃ a, n = 4 * a := ⟨n / 4, by omega⟩
        have ha : 2 ≤ a := by omega
        intro hz
        have hsq := eisenstein_square_even (2 * a - 1) (by
          rw [show 2 * (2 * a - 1 + 1) = 4 * a by omega]; exact hz)
        rw [show 2 * (2 * a - 1 + 1) = 4 * a by omega] at hsq
        exact h1 a ha hsq hz
      · obtain ⟨a, rfl⟩ : ∃ a, n = 4 * a + 1 := ⟨n / 4, by omega⟩
        have ha : 2 ≤ a := by omega
        intro hz
        have hsq := eisenstein_square_odd (2 * a) (by omega) (by
          rw [show 2 * (2 * a) + 1 = 4 * a + 1 by omega]; exact hz)
        rw [show 2 * (2 * a) + 2 = 4 * a + 2 by omega, show 2 * (2 * a) = 4 * a by omega] at hsq
        exact h2 a ha hsq hz

end OMA.R_stern_shifted_hankel_determinants_nonvanishing_R2
