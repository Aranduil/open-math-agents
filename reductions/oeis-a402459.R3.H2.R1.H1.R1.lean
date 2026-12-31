import OMAReductions.R_oeis_a402459_R3_H2_R1

-- Reduction oeis-a402459.R3.H2.R1.H1.R1 of step oeis-a402459.R3.H2.R1.H1
-- Credit: @Magicalliuning

/-!
# Even-half-length zero-carry branch of OEIS A402459 (`R3.H2.R1.H1`):
# 7-trit top-down prefix lock, 3/4-way repunit split, 2-adic lock, run exclusions, and weight laws

Source: https://oeis.org/A402459, the two-block reduction `oeis-a402459.R3`
of @mn4wdrvvbk-concorde, and `oeis-a402459.R3.H2.R1` of @PythonProgrammer77.
This reduces the even half-length branch `oeis-a402459.R3.H2.R1.H1` (`n = 2 * k ≥ 94`).

Assuming no forbidden digit `2` occurs in either block (`(2 * u - 1) / 3^i % 3 ≤ 1`
and `(T - 1 - u^2) / 3^i % 3 ≤ 1`), we prove unconditionally:
* **7-trit top-down Cantor prefix lock**: a kernel-checked interval elimination at
  depth `D = 8` (`3^8 = 6561`) uniquely pins the leading 7 base-3 digits of `2 * u - 1`
  to `(1111001)_3 = 1081` (`(2 * u - 1) / 3^(k - 6) = 1081`), the leading 6 digits of `u`
  to `(202000)_3 = 540` (`u / 3^(k - 6) = 540`), and the leading 7 digits of `u^2` to
  `(1122112)_3 = 1202` (`3607 * T ≤ 6561 * u^2 < 3609 * T`, narrowing `u^2 / T` to a
  `0.000305` window — 230x sharper than `100 * u^2 < 57 * T`).
* **Exact 2-adic lock and 3/4-way repunit factorization**: both `d` and `e` are even;
  `a ∣ 3^(2 * k) - 1 = (3^k - 1) * (3^k + 1)` splits as `a = a1 * a2`. Splitting by the
  parity of `k`:
  - `H1` (`k = 2 * m`, `n = 4 * m ≥ 96`): `16 ∣ d * e` and `a1 = a1a * a1b` with
    `a1a ∣ 3^m - 1`, `a1b ∣ 3^m + 1`, giving a 4-way repunit factorization `d = a1a * a1b * a2 * b`.
  - `H2` (`k = 2 * m + 1`, `n = 4 * m + 2 ≥ 94`): exact 2-adic valuation forces `8 ∣ d * e`,
    `u % 2 = 0` (`u % 54 ∈ {20, 34}`), and `(e - d) % 36 ∈ {6, 30}`.
* **Mod-4 and mod-16 parity locks**: arbitrary-position forbidden `0`-runs and `1`-runs in
  `2 * u - 1` (extending the odd-position suffix bound to all positions `q ≤ n`).
* **Quantitative digit-weight laws**: two-state carry automaton (`ta ≤ 2 * t2 + 1`,
  `2 * t2 ≤ ta + 2`), logarithmic lower bound `n + 2 ≤ 2^(ta + 2)`, sharp quadratic
  upper bound `ts ≤ 2 * t2^2 + 5 * t2 + 3` on `u^2 - (T - 1) / 2` via `wt2 n m ≤ wt n (4 * m)`,
  and the sharp 4-block quadratic lower bound `14 * n ≤ 13 * (t + 1)^2 + 238` on `t = wt n u`.

Both `H1` and `H2` remain open.
-/

namespace OMA.R_oeis_a402459_R3_H2_R1_H1_R1

/-! ### Base-3 digit weights via `Finset.card` (zero auxiliary definitions) -/

private lemma card_wt_zero (x : ℕ) :
    ((Finset.range 0).filter fun i => x / 3 ^ i % 3 ≠ 0).card = 0 := by simp

private lemma card_wt_succ (n x : ℕ) :
    ((Finset.range (n + 1)).filter fun i => x / 3 ^ i % 3 ≠ 0).card =
      (if x % 3 = 0 then 0 else 1) +
      ((Finset.range n).filter fun i => (x / 3) / 3 ^ i % 3 ≠ 0).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]
  split_ifs <;> omega

private lemma card_wt2_zero (x : ℕ) :
    ((Finset.range 0).filter fun i => x / 3 ^ i % 3 = 2).card = 0 := by simp

private lemma card_wt2_succ (n x : ℕ) :
    ((Finset.range (n + 1)).filter fun i => x / 3 ^ i % 3 = 2).card =
      (if x % 3 = 2 then 1 else 0) +
      ((Finset.range n).filter fun i => (x / 3) / 3 ^ i % 3 = 2).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]
  split_ifs <;> omega

private lemma wt_zero_val (n : ℕ) :
    ((Finset.range n).filter fun i => (0 : ℕ) / 3 ^ i % 3 ≠ 0).card = 0 := by
  simp

private lemma wt_le_len (n x : ℕ) :
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card ≤ n := by
  simpa using Finset.card_filter_le (Finset.range n) (fun i => x / 3 ^ i % 3 ≠ 0)

private lemma wt_add (n a b : ℕ) :
    ((Finset.range n).filter fun i => (a + b) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range n).filter fun i => a / 3 ^ i % 3 ≠ 0).card +
      ((Finset.range n).filter fun i => b / 3 ^ i % 3 ≠ 0).card := by
  have aux : ∀ m z,
      ((Finset.range m).filter fun i => (z + 1) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range m).filter fun i => z / 3 ^ i % 3 ≠ 0).card + 1 := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [card_wt_succ, card_wt_succ]
      by_cases h : z % 3 = 2
      · rw [show (z + 1) / 3 = z / 3 + 1 by omega, if_neg (show z % 3 ≠ 0 by omega)]
        have := ih (z / 3)
        split <;> omega
      · rw [show (z + 1) / 3 = z / 3 by omega]
        split <;> split <;> omega
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    rw [card_wt_succ, card_wt_succ, card_wt_succ]
    have hh := ih (a / 3) (b / 3)
    rcases lt_or_ge (a % 3 + b % 3) 3 with h | h
    · rw [show (a + b) / 3 = a / 3 + b / 3 by omega]
      split <;> split <;> split <;> omega
    · rw [show (a + b) / 3 = a / 3 + b / 3 + 1 by omega,
        if_neg (show a % 3 ≠ 0 by omega), if_neg (show b % 3 ≠ 0 by omega)]
      have := aux n (a / 3 + b / 3)
      split <;> omega

private lemma wt_split (k n x : ℕ) :
    ((Finset.range (k + n)).filter fun i => x / 3 ^ i % 3 ≠ 0).card =
      ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card +
      ((Finset.range n).filter fun i => (x / 3 ^ k) / 3 ^ i % 3 ≠ 0).card := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, card_wt_succ, card_wt_succ, ih, Nat.div_div_eq_div_mul, ← pow_succ', add_assoc]

private lemma wt_mono {k n : ℕ} (h : k ≤ n) (x : ℕ) :
    ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card ≤
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wt_split]
  omega

private lemma wt_cap {x k : ℕ} (hx : x < 3 ^ k) (n : ℕ) :
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card ≤ k := by
  have ht := wt_mono (Nat.le_add_left n k) x
  rw [wt_split, Nat.div_eq_of_lt hx, wt_zero_val] at ht
  have := wt_le_len k x
  omega

private lemma wt_trim {x k : ℕ} (hx : x < 3 ^ k) (n : ℕ) :
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card ≤
    ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card := by
  have ht := wt_mono (Nat.le_add_left n k) x
  rw [wt_split, Nat.div_eq_of_lt hx, wt_zero_val] at ht
  omega

private lemma wt_eq_of_lt {x k n : ℕ} (hx : x < 3 ^ k) (hkn : k ≤ n) :
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card =
    ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card :=
  le_antisymm (wt_trim hx n) (wt_mono hkn x)

private lemma wt_shift (k n x : ℕ) :
    ((Finset.range (k + n)).filter fun i => (3 ^ k * x) / 3 ^ i % 3 ≠ 0).card =
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, pow_succ', mul_assoc, card_wt_succ,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    simp [ih]

private lemma wt_move (k n x : ℕ) :
    ((Finset.range n).filter fun i => (3 ^ k * x) / 3 ^ i % 3 ≠ 0).card ≤
    ((Finset.range n).filter fun i => x / 3 ^ i % 3 ≠ 0).card :=
  (wt_mono (Nat.le_add_left n k) _).trans_eq (wt_shift k n x)

private lemma wt_mod_eq (q x : ℕ) :
    ((Finset.range q).filter fun i => (x % 3 ^ q) / 3 ^ i % 3 ≠ 0).card =
    ((Finset.range q).filter fun i => x / 3 ^ i % 3 ≠ 0).card := by
  induction q generalizing x with
  | zero => simp
  | succ q ih =>
    have hmod : x % 3 ^ (q + 1) % 3 = x % 3 := by
      rw [pow_succ', Nat.mod_mod_of_dvd _ (dvd_mul_right 3 _)]
    have hdiv : x % 3 ^ (q + 1) / 3 = x / 3 % 3 ^ q := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [card_wt_succ, card_wt_succ, hmod, hdiv, ih]

private lemma wt_smallmul {u : ℕ} (hu : u ≤ 4) (n k z : ℕ) (hz : z < 3 ^ k) :
    ((Finset.range n).filter fun i => (u * z) / 3 ^ i % 3 ≠ 0).card ≤
    2 * ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card := by
  induction k generalizing z with
  | zero =>
    have : z = 0 := by simpa using hz
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hz
    have hm := ih (z / 3) (by omega)
    have he : u * z = u * (z % 3) + 3 ^ 1 * (u * (z / 3)) := by
      symm; linear_combination u * (Nat.mod_add_div z 3)
    rw [he, card_wt_succ]
    have ht := wt_add n (u * (z % 3)) (3 ^ 1 * (u * (z / 3)))
    have hs := wt_move 1 n (u * (z / 3))
    split
    · rename_i h
      have : ((Finset.range n).filter fun i => (u * (z % 3)) / 3 ^ i % 3 ≠ 0).card = 0 := by
        simp [h]
      omega
    · have := wt_cap (k := 2) (x := u * (z % 3)) (by
        have := Nat.mul_le_mul hu (show z % 3 ≤ 2 by omega)
        omega) n
      omega

private lemma wt_cross (n k l x y : ℕ) (hx : x < 3 ^ k) (hy : y < 3 ^ l) :
    ((Finset.range n).filter fun i => (2 * x * y) / 3 ^ i % 3 ≠ 0).card ≤
    2 * ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card *
      ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hx
    have hm := ih (x / 3) (by omega)
    have he : 2 * x * y = 2 * (x % 3) * y + 3 ^ 1 * (2 * (x / 3) * y) := by
      symm; linear_combination 2 * y * (Nat.mod_add_div x 3)
    rw [he, card_wt_succ]
    have ht := wt_add n (2 * (x % 3) * y) (3 ^ 1 * (2 * (x / 3) * y))
    have hs := wt_move 1 n (2 * (x / 3) * y)
    split
    · rename_i h
      have : ((Finset.range n).filter fun i => (2 * (x % 3) * y) / 3 ^ i % 3 ≠ 0).card = 0 := by
        simp [h]
      rw [zero_add]; omega
    · have hu := wt_smallmul (u := 2 * (x % 3)) (by omega) n l y hy
      nlinarith only [hu, ht, hs, hm]

private lemma wt_sq (n k x : ℕ) (hx : x < 3 ^ k) :
    ((Finset.range n).filter fun i => (x ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
    ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card *
      (((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card + 1) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hx
    have hz : x / 3 < 3 ^ k := by omega
    have hm := ih (x / 3) hz
    let d := x % 3
    let z := x / 3
    have he : x ^ 2 = d ^ 2 + (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2) := by
      calc x ^ 2 = (d + 3 * z) ^ 2 := by rw [show d + 3 * z = x from Nat.mod_add_div x 3]
        _ = _ := by ring
    have h1 := wt_add n (d ^ 2) (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2)
    have h2 := wt_add n (3 ^ 1 * (2 * d * z)) (3 ^ 2 * z ^ 2)
    have h3 := wt_move 1 n (2 * d * z)
    have h4 := wt_move 2 n (z ^ 2)
    change ((Finset.range n).filter fun i => (z ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card *
      (((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card + 1) at hm
    rw [he, card_wt_succ]
    change ((Finset.range n).filter fun i => _ / 3 ^ i % 3 ≠ 0).card ≤
      ((if d = 0 then 0 else 1) + ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card) *
      ((if d = 0 then 0 else 1) + ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card + 1)
    split
    · rename_i h
      have hv : ((Finset.range n).filter fun i => (d ^ 2) / 3 ^ i % 3 ≠ 0).card = 0 := by simp [h]
      have hu : ((Finset.range n).filter fun i => (2 * d * z) / 3 ^ i % 3 ≠ 0).card = 0 := by simp [h]
      simp only [zero_add]
      omega
    · have hd : d ≤ 2 := by dsimp [d]; omega
      have hu := wt_smallmul (u := 2 * d) (by omega) n k z hz
      have hv := wt_cap (k := 2) (x := d ^ 2) (by nlinarith) n
      nlinarith only [h1, h2, h3, h4, hu, hv, hm]

private lemma wt_two_binary (n k z : ℕ) (hz : z < 3 ^ k) (h2 : ∀ i, z / 3 ^ i % 3 ≤ 1) :
    ((Finset.range n).filter fun i => (2 * z) / 3 ^ i % 3 ≠ 0).card ≤
    ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card := by
  induction k generalizing z with
  | zero =>
    have : z = 0 := by simpa using hz
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hz
    have h2' : ∀ i, (z / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h2 (i + 1)
    have hm := ih (z / 3) (by omega) h2'
    have he : 2 * z = 2 * (z % 3) + 3 * (2 * (z / 3)) := by
      symm; linear_combination 2 * (Nat.mod_add_div z 3)
    have hd : z % 3 ≤ 1 := by simpa using h2 0
    rw [he, card_wt_succ]
    have ht := wt_add n (2 * (z % 3)) (3 * (2 * (z / 3)))
    have hs := show ((Finset.range n).filter fun i => (3 * (2 * (z / 3))) / 3 ^ i % 3 ≠ 0).card ≤
        ((Finset.range n).filter fun i => (2 * (z / 3)) / 3 ^ i % 3 ≠ 0).card by
      simpa [pow_one] using wt_move 1 n (2 * (z / 3))
    have hcases : z % 3 = 0 ∨ z % 3 = 1 := by omega
    rcases hcases with h | h
    · rw [h]; simp only [mul_zero, ↓reduceIte, zero_add] at ht ⊢
      have hz0 : ((Finset.range n).filter fun i => (0 : ℕ) / 3 ^ i % 3 ≠ 0).card = 0 := by simp
      omega
    · rw [h] at ht ⊢
      have hc := wt_cap (k := 1) (x := 2) (by decide) n
      simp only [mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at ht ⊢
      omega

private lemma wt_sq_binary (n k x : ℕ) (hx : x < 3 ^ k) (h2 : ∀ i, x / 3 ^ i % 3 ≤ 1) :
    2 * ((Finset.range n).filter fun i => (x ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
    ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card *
      (((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card + 1) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hx
    have hz : x / 3 < 3 ^ k := by omega
    have h2' : ∀ i, (x / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h2 (i + 1)
    have hm := ih (x / 3) hz h2'
    have hd : x % 3 ≤ 1 := by simpa using h2 0
    let d := x % 3
    let z := x / 3
    have he : x ^ 2 = d ^ 2 + (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2) := by
      calc x ^ 2 = (d + 3 * z) ^ 2 := by rw [show d + 3 * z = x from Nat.mod_add_div x 3]
        _ = _ := by ring
    have h1 := wt_add n (d ^ 2) (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2)
    have h2a := wt_add n (3 ^ 1 * (2 * d * z)) (3 ^ 2 * z ^ 2)
    have h3 := wt_move 1 n (2 * d * z)
    have h4 := wt_move 2 n (z ^ 2)
    change 2 * ((Finset.range n).filter fun i => (z ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
      ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card *
      (((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card + 1) at hm
    have hstep :
        ((Finset.range n).filter fun i => (x ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        ((Finset.range n).filter fun i => (d ^ 2) / 3 ^ i % 3 ≠ 0).card +
        ((Finset.range n).filter fun i => (2 * d * z) / 3 ^ i % 3 ≠ 0).card +
        ((Finset.range n).filter fun i => (z ^ 2) / 3 ^ i % 3 ≠ 0).card := by
      rw [he]; omega
    rw [card_wt_succ]
    change 2 * ((Finset.range n).filter fun i => (x ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
      ((if d = 0 then 0 else 1) + ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card) *
      ((if d = 0 then 0 else 1) + ((Finset.range k).filter fun i => z / 3 ^ i % 3 ≠ 0).card + 1)
    have hd_cases : d = 0 ∨ d = 1 := by change x % 3 = 0 ∨ x % 3 = 1; omega
    rcases hd_cases with h | h
    · simp only [h, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, wt_zero_val, zero_add, ↓reduceIte] at hstep ⊢
      omega
    · have h1c := wt_cap (k := 1) (x := 1) (by decide) n
      have h2z := wt_two_binary n k z hz h2'
      simp only [h, one_pow, mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hstep ⊢
      nlinarith only [hstep, h1c, h2z, hm]

/-! ### Complement equivalence, digit bounds, and modular power helper -/

private lemma pow3_mod2 (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pow3_mod4 (k : ℕ) : 3 ^ k % 4 = 1 ∨ 3 ^ k % 4 = 3 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private lemma pow3_mod16 (k : ℕ) :
    3 ^ k % 16 = 1 ∨ 3 ^ k % 16 = 3 ∨ 3 ^ k % 16 = 9 ∨ 3 ^ k % 16 = 11 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> decide

private lemma comp_digits_iff {n m : ℕ} (hm : m < 3 ^ n) :
    (∀ i < n, (3 ^ n - 1 - m) / 3 ^ i % 3 ≤ 1) ↔ (∀ i < n, 1 ≤ m / 3 ^ i % 3) := by
  have hsum : ∀ k x y, x + y + 1 = 3 ^ k →
      ((∀ i < k, y / 3 ^ i % 3 ≤ 1) ↔ (∀ i < k, 1 ≤ x / 3 ^ i % 3)) := by
    intro k
    induction k with
    | zero => intro _ _ _; constructor <;> intro _ i hi <;> omega
    | succ k ih =>
      intro x y hxy
      rw [pow_succ'] at hxy
      have h0 : x % 3 + y % 3 = 2 := by omega
      have hdiv : x / 3 + y / 3 + 1 = 3 ^ k := by omega
      have hrec := ih (x / 3) (y / 3) hdiv
      constructor
      · intro hy i hi
        cases i with
        | zero =>
          have := hy 0 (by omega); simp only [pow_zero, Nat.div_one] at this ⊢; omega
        | succ i =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          refine hrec.mp (fun j hj => ?_) i (by omega)
          have := hy (j + 1) (by omega)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
      · intro hx i hi
        cases i with
        | zero =>
          have := hx 0 (by omega); simp only [pow_zero, Nat.div_one] at this ⊢; omega
        | succ i =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          refine hrec.mpr (fun j hj => ?_) i (by omega)
          have := hx (j + 1) (by omega)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
  exact hsum n m (3 ^ n - 1 - m) (by omega)

private lemma binary_bound {k x : ℕ} (hx : x < 3 ^ k) (h2 : ∀ i, x / 3 ^ i % 3 ≤ 1) :
    2 * x < 3 ^ k := by
  induction k generalizing x with
  | zero => simp at hx; omega
  | succ k ih =>
    rw [pow_succ'] at hx ⊢
    have h0 : x % 3 ≤ 1 := by simpa using h2 0
    have h' : ∀ i, (x / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h2 (i + 1)
    have hih := ih (by omega : x / 3 < 3 ^ k) h'
    omega

private lemma lower_of_no_zero {k x : ℕ} (h : ∀ i < k, 1 ≤ x / 3 ^ i % 3) :
    3 ^ k - 1 ≤ 2 * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h0 : 1 ≤ x % 3 := by simpa using h 0 (by omega)
    have h' : ∀ i < k, 1 ≤ (x / 3) / 3 ^ i % 3 := by
      intro i hi; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h (i + 1) (by omega)
    have hih := ih h'
    rw [pow_succ']
    have hp : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    omega

private lemma wt2_eq_wt_shift {n m : ℕ} (hm : m < 3 ^ n) (h : ∀ i < n, 1 ≤ m / 3 ^ i % 3) :
    ((Finset.range n).filter fun i => m / 3 ^ i % 3 = 2).card =
    ((Finset.range n).filter fun i => (m - (3 ^ n - 1) / 2) / 3 ^ i % 3 ≠ 0).card := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have h0 : 1 ≤ m % 3 := by simpa using h 0 (by omega)
    have h' : ∀ i < n, 1 ≤ (m / 3) / 3 ^ i % 3 := by
      intro i hi; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h (i + 1) (by omega)
    have hp1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have hp2 : 3 ^ n % 2 = 1 := pow3_mod2 n
    have hsub_ge : (3 ^ n - 1) / 2 ≤ m / 3 := by
      have := lower_of_no_zero h'; omega
    have hstep : (3 ^ (n + 1) - 1) / 2 = 3 * ((3 ^ n - 1) / 2) + 1 := by
      rw [pow_succ']; omega
    have hm_dec : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    have hdiff : m - (3 ^ (n + 1) - 1) / 2 = 3 * (m / 3 - (3 ^ n - 1) / 2) + (m % 3 - 1) := by
      omega
    have hmod_diff : (m - (3 ^ (n + 1) - 1) / 2) % 3 = m % 3 - 1 := by
      rw [hdiff]; omega
    have hdiv_diff : (m - (3 ^ (n + 1) - 1) / 2) / 3 = m / 3 - (3 ^ n - 1) / 2 := by
      rw [hdiff]; omega
    rw [card_wt2_succ, card_wt_succ, hmod_diff, hdiv_diff]
    have hih := ih (by rw [pow_succ'] at hm; omega : m / 3 < 3 ^ n) h'
    rw [hih]
    have : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with hv | hv <;> simp [hv]

/-! ### 7-trit top-down Cantor prefix lock (`p = 1081`, `u / 3^(k - 6) = 540`, `q ∈ {3607, 3608}`) -/

private lemma prefix_lock_kernel :
    let isBin7 : ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun z => Nat.beq z 0)
        (fun _ g z => !Nat.beq (z % 3) 2 && g (z / 3)) 7
    let noZero8 : ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
        (fun _ g z => !Nat.beq (z % 3) 0 && g (z / 3)) 8
    let checkP : ℕ → Bool := fun p =>
      !isBin7 p ||
      let qlo := 6561 * (4 * p * p) / (16 * 531441)
      let qhi := 6561 * ((2 * p + 1) * (2 * p + 1) + 1) / (16 * 531441)
      (List.range (qhi + 1 - qlo)).all fun j =>
        let q := qlo + j
        !(Nat.ble 6561 (2 * q + 2) && Nat.blt q 6561 && noZero8 q) ||
          (Nat.beq p 1081 && (Nat.beq q 3607 || Nat.beq q 3608))
    (List.range 1458).all checkP = true := by
  decide +kernel

private lemma top_down_prefix_lock {k u : ℕ}
    (hk : 47 ≤ k)
    (hlo : 3 ^ (k + k) ≤ 2 * u ^ 2 + 1) (hhi : u ^ 2 < 3 ^ (k + k))
    (ha : ∀ i : ℕ, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hm : ∀ j < k + k, 1 ≤ u ^ 2 / 3 ^ j % 3) :
    u / 3 ^ (k - 6) = 540 ∧ (2 * u - 1) / 3 ^ (k - 6) = 1081 ∧
      3607 * 3 ^ (k + k) ≤ 6561 * u ^ 2 ∧ 6561 * u ^ 2 < 3609 * 3 ^ (k + k) := by
  let K := 3 ^ (k - 6)
  have hK_ge : 6561 ≤ K := by
    dsimp [K]
    calc 6561 = 3 ^ 8 := by decide
      _ ≤ 3 ^ (k - 6) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3k : 3 ^ k = 729 * K := by
    dsimp [K]
    conv_lhs => rw [show k = 6 + (k - 6) by omega]
    rw [pow_add]; ring
  have hT_eq : 3 ^ (k + k) = 531441 * K ^ 2 := by
    rw [pow_add, h3k]; ring
  have hu_lt : u < 3 ^ k := by
    by_contra hge
    have hsq : (3 ^ k) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [sq, ← pow_add] at hsq
    omega
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0] at hlo
    have : 2 ≤ 3 ^ (k + k) := by
      calc 2 ≤ 3 ^ 1 := by decide
        _ ≤ 3 ^ (k + k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let p := (2 * u - 1) / K
  have hp_lt : p < 1458 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr
    omega
  have hrem_dig : ∀ i, ((2 * u - 1) % K) / 3 ^ i % 3 ≤ 1 := by
    intro i
    by_cases hi : i < k - 6
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ k - 6 by omega)
      dsimp only [K]
      rw [hj, show i + 1 + j = i + (1 + j) by omega, pow_add,
        Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (show 3 ∣ 3 ^ (1 + j) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
      exact ha i
    · have hlt : (2 * u - 1) % K < 3 ^ i :=
        lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hlt]; decide
  have h2rem : 2 * ((2 * u - 1) % K) < K :=
    binary_bound (Nat.mod_lt _ (by omega)) hrem_dig
  have hdec : 2 * u - 1 = (2 * u - 1) % K + K * p := (Nat.mod_add_div (2 * u - 1) K).symm
  have hKp : K * p = p * K := mul_comm K p
  have hp_lo_u : p * K < 2 * u := by
    have h1 : K * p ≤ 2 * u - 1 := by omega
    have hsub : 2 * u - 1 + 1 = 2 * u := by omega
    linarith only [h1, hKp, hsub]
  have hp_hi_u : 4 * u ≤ (2 * p + 1) * K + 1 := by
    have h1 : 2 * (2 * u - 1) = 2 * ((2 * u - 1) % K) + 2 * (p * K) := by linarith only [hdec, hKp]
    have hsub : 2 * (2 * u - 1) + 2 = 4 * u := by omega
    linarith only [h1, h2rem, hsub]
  have h4u2_lo : 4 * p * p * K ^ 2 < 16 * u ^ 2 := by
    have hsq : (p * K) ^ 2 < (2 * u) ^ 2 := Nat.pow_lt_pow_left hp_lo_u (by decide)
    nlinarith only [hsq]
  have h4u2_hi : 16 * u ^ 2 < ((2 * p + 1) * (2 * p + 1) + 1) * K ^ 2 := by
    have hsq : (4 * u) ^ 2 ≤ ((2 * p + 1) * K + 1) ^ 2 := Nat.pow_le_pow_left hp_hi_u 2
    have herr : 2 * (2 * p + 1) * K + 1 < K ^ 2 := by nlinarith only [hp_lt, hK_ge]
    nlinarith only [hsq, herr]
  let S := 3 ^ (k + k - 8)
  have hTS : 3 ^ (k + k) = 6561 * S := by
    dsimp [S]
    conv_lhs => rw [show k + k = 8 + (k + k - 8) by omega]
    rw [pow_add]; ring
  let q := u ^ 2 / S
  have hq_lt : q < 6561 := by
    apply (Nat.div_lt_iff_lt_mul (by dsimp [S]; positivity)).mpr
    rw [← hTS]; exact hhi
  have hq_lo_eq : q * 3 ^ (k + k) ≤ 6561 * u ^ 2 := by
    have h1 : S * q ≤ u ^ 2 := Nat.mul_div_le (u ^ 2) S
    rw [hTS]; nlinarith only [h1]
  have hq_hi_eq : 6561 * u ^ 2 < (q + 1) * 3 ^ (k + k) := by
    have h1 : u ^ 2 < S * (q + 1) := by
      have hlt := Nat.lt_div_mul_add (a := u ^ 2) (by dsimp [S]; positivity : 0 < S)
      have hcm : u ^ 2 / S * S = S * q := mul_comm (u ^ 2 / S) S
      linarith only [hlt, hcm]
    rw [hTS]; nlinarith only [h1]
  have hq_half : 6561 ≤ 2 * q + 2 := by
    have h1 : 6561 * 3 ^ (k + k) ≤ 2 * (6561 * u ^ 2) + 6561 := by linarith only [hlo]
    have h2 : 6561 < 3 ^ (k + k) := by rw [hT_eq]; nlinarith only [hK_ge]
    nlinarith only [h1, h2, hq_hi_eq]
  have hq_ge_lo : 6561 * (4 * p * p) / (16 * 531441) ≤ q := by
    have h1 : 6561 * (4 * p * p) * K ^ 2 < (q + 1) * (16 * 531441) * K ^ 2 := by
      have := Nat.mul_lt_mul_of_pos_left h4u2_lo (by decide : 0 < 6561)
      rw [hT_eq] at hq_hi_eq
      nlinarith only [this, hq_hi_eq]
    have h2 : 6561 * (4 * p * p) < (q + 1) * (16 * 531441) :=
      Nat.lt_of_mul_lt_mul_right h1
    have h3 : 6561 * (4 * p * p) / (16 * 531441) < q + 1 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 16 * 531441)).mpr h2
    omega
  have hq_le_hi : q ≤ 6561 * ((2 * p + 1) * (2 * p + 1) + 1) / (16 * 531441) := by
    have h1 : q * (16 * 531441) * K ^ 2 < 6561 * ((2 * p + 1) * (2 * p + 1) + 1) * K ^ 2 := by
      have := Nat.mul_lt_mul_of_pos_left h4u2_hi (by decide : 0 < 6561)
      rw [hT_eq] at hq_lo_eq
      nlinarith only [this, hq_lo_eq]
    have h2 : q * (16 * 531441) < 6561 * ((2 * p + 1) * (2 * p + 1) + 1) :=
      Nat.lt_of_mul_lt_mul_right h1
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 16 * 531441)).mpr (by omega)
  have hisBin : ∀ l z, z < 3 ^ l → (∀ i, z / 3 ^ i % 3 ≤ 1) →
      Nat.rec (motive := fun _ => ℕ → Bool) (fun w => Nat.beq w 0)
        (fun _ g w => !Nat.beq (w % 3) 2 && g (w / 3)) l z = true := by
    intro l
    induction l with
    | zero => intro z hz _; have hz0 : z = 0 := by simpa using hz
              subst hz0; rfl
    | succ l ih =>
      intro z hz hdig
      change (!Nat.beq (z % 3) 2 &&
        Nat.rec (motive := fun _ => ℕ → Bool) (fun w => Nat.beq w 0)
          (fun _ g w => !Nat.beq (w % 3) 2 && g (w / 3)) l (z / 3)) = true
      have h0 : z % 3 ≤ 1 := by simpa using hdig 0
      have hne2 : Nat.beq (z % 3) 2 = false := by
        apply Bool.eq_false_iff.mpr; intro h; rw [Nat.beq_eq] at h; omega
      have hup : ∀ i, (z / 3) / 3 ^ i % 3 ≤ 1 := by
        intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hdig (i + 1)
      rw [hne2, ih (z / 3) (by rw [pow_succ'] at hz; omega) hup]; rfl
  have hp_dig : ∀ i, p / 3 ^ i % 3 ≤ 1 := by
    intro i; dsimp only [p, K]; rw [Nat.div_div_eq_div_mul, ← pow_add]; exact ha (k - 6 + i)
  have hp_bin : Nat.rec (motive := fun _ => ℕ → Bool) (fun w => Nat.beq w 0)
      (fun _ g w => !Nat.beq (w % 3) 2 && g (w / 3)) 7 p = true :=
    hisBin 7 p (by omega) hp_dig
  have hnoZero : ∀ l z, (∀ i < l, 1 ≤ z / 3 ^ i % 3) →
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
        (fun _ g w => !Nat.beq (w % 3) 0 && g (w / 3)) l z = true := by
    intro l
    induction l with
    | zero => intro _ _; rfl
    | succ l ih =>
      intro z hz
      change (!Nat.beq (z % 3) 0 &&
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun _ g w => !Nat.beq (w % 3) 0 && g (w / 3)) l (z / 3)) = true
      have h0 : 1 ≤ z % 3 := by simpa using hz 0 (by omega)
      have hne0 : Nat.beq (z % 3) 0 = false := by
        apply Bool.eq_false_iff.mpr; intro h; rw [Nat.beq_eq] at h; omega
      have hup : ∀ i < l, 1 ≤ (z / 3) / 3 ^ i % 3 := by
        intro i hi; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hz (i + 1) (by omega)
      rw [hne0, ih (z / 3) hup]; rfl
  have hq_nz : Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ g w => !Nat.beq (w % 3) 0 && g (w / 3)) 8 q = true := by
    refine hnoZero 8 q fun i hi => ?_
    dsimp only [q, S]; rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact hm (k + k - 8 + i) (by omega)
  have hker : p = 1081 ∧ (q = 3607 ∨ q = 3608) := by
    have hP := List.all_eq_true.mp prefix_lock_kernel p (List.mem_range.mpr hp_lt)
    dsimp only at hP
    rw [hp_bin] at hP
    simp only [Bool.not_true, Bool.false_or] at hP
    let qlo := 6561 * (4 * p * p) / (16 * 531441)
    let qhi := 6561 * ((2 * p + 1) * (2 * p + 1) + 1) / (16 * 531441)
    have hQ := List.all_eq_true.mp hP (q - qlo) (List.mem_range.mpr (by dsimp [qlo, qhi]; omega))
    rw [show qlo + (q - qlo) = q by dsimp [qlo]; omega] at hQ
    have hok : (Nat.ble 6561 (2 * q + 2) && Nat.blt q 6561 &&
        Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
          (fun _ g w => !Nat.beq (w % 3) 0 && g (w / 3)) 8 q) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
      exact ⟨⟨hq_half, hq_lt⟩, hq_nz⟩
    rw [hok] at hQ
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hQ
    exact hQ
  obtain ⟨hp1081, hq_val⟩ := hker
  have hu_div540 : u / K = 540 := by
    rw [hp1081] at hp_lo_u hp_hi_u
    have h1 : 540 * K ≤ u := by omega
    have h2 : u < 541 * K := by omega
    have hlo' : 540 ≤ u / K := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr h1
    have hhi' : u / K < 541 := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr h2
    omega
  refine ⟨hu_div540, hp1081, ?_, ?_⟩
  · rcases hq_val with hq | hq <;> rw [hq] at hq_lo_eq <;> nlinarith only [hq_lo_eq]
  · rcases hq_val with hq | hq <;> rw [hq] at hq_hi_eq <;> nlinarith only [hq_hi_eq]

/-! ### Mod-4 and mod-16 parity locks and forbidden runs in `2 * u - 1` -/

private lemma block_extract {n p r m : ℕ} (h : ∀ i < n, 1 ≤ m / 3 ^ i % 3)
    (hpr : p + r ≤ n) :
    ∀ i < r, 1 ≤ (m % 3 ^ (p + r) / 3 ^ p) / 3 ^ i % 3 := by
  intro i hi
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  have heq : m % 3 ^ (p + r) / 3 ^ (p + i) % 3 = m / 3 ^ (p + i) % 3 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show p + i + 1 ≤ p + r by omega)
    rw [hj, show p + i + 1 + j = (p + i) + (1 + j) by omega, pow_add,
      Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (show 3 ∣ 3 ^ (1 + j) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
  rw [heq]; exact h (p + i) (by omega)

private lemma zero_gap_parity_lock {n p r m A B : ℕ}
    (hm : ∀ i < n, 1 ≤ m / 3 ^ i % 3)
    (heq : 4 * m = A + 3 ^ (p + r) * B)
    (hA : A < 3 ^ p) (hpr : p + r ≤ n) (hr : 2 ≤ r) :
    A % 4 = 2 := by
  let U := m % 3 ^ (p + r)
  let U0 := U % 3 ^ p
  let U1 := U / 3 ^ p
  have hU_dec : U = U0 + 3 ^ p * U1 := (Nat.mod_add_div U (3 ^ p)).symm
  have hU1_dig : ∀ i < r, 1 ≤ U1 / 3 ^ i % 3 := block_extract hm hpr
  have hU1_lo : 3 ^ r ≤ 2 * U1 + 1 := by
    have h1 := lower_of_no_zero hU1_dig
    have h2 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
    omega
  have h4U_mod : (4 * U) % 3 ^ (p + r) = A := by
    have hA' : A < 3 ^ (p + r) := lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide) (by omega))
    calc (4 * U) % 3 ^ (p + r) = (4 * m) % 3 ^ (p + r) := by simp [U, Nat.mul_mod]
      _ = A := by rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA']
  let k := (4 * U) / 3 ^ (p + r)
  have hk_eq : 4 * U = A + k * 3 ^ (p + r) := by
    have := Nat.mod_add_div (4 * U) (3 ^ (p + r))
    rw [h4U_mod, mul_comm] at this; exact this.symm
  have hk_lt : k < 4 := by
    have hU_lt : U < 3 ^ (p + r) := Nat.mod_lt m (by positivity)
    exact Nat.lt_of_mul_lt_mul_right (show k * 3 ^ (p + r) < 4 * 3 ^ (p + r) by omega)
  have h4U0_mod : (4 * U0) % 3 ^ p = A := by
    have hp : 3 ^ p ∣ 3 ^ (p + r) := Nat.pow_dvd_pow 3 (by omega)
    calc (4 * U0) % 3 ^ p = (4 * U) % 3 ^ p := by
          rw [hU_dec, show 4 * (U0 + 3 ^ p * U1) = 4 * U0 + 3 ^ p * (4 * U1) by ring,
            Nat.add_mul_mod_self_left]
      _ = (4 * m) % 3 ^ p := by
          rw [Nat.mul_mod, Nat.mul_mod 4 m, Nat.mod_mod_of_dvd m hp]
      _ = A := by
          obtain ⟨t, ht⟩ := hp
          rw [heq, ht, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  let c := (4 * U0) / 3 ^ p
  have hc_eq : 4 * U0 = A + c * 3 ^ p := by
    have := Nat.mod_add_div (4 * U0) (3 ^ p)
    rw [h4U0_mod, mul_comm] at this; exact this.symm
  have hc_lt : c < 4 := by
    have : U0 < 3 ^ p := Nat.mod_lt U (by positivity)
    exact Nat.lt_of_mul_lt_mul_right (show c * 3 ^ p < 4 * 3 ^ p by omega)
  have hrel : 4 * U1 + c = k * 3 ^ r := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ p)
    calc 3 ^ p * (4 * U1 + c) = (A + c * 3 ^ p) + 4 * (3 ^ p * U1) - A := by
          rw [add_assoc, Nat.add_sub_cancel_left]; ring
      _ = 4 * U0 + 4 * (3 ^ p * U1) - A := by rw [← hc_eq]
      _ = 4 * U - A := by rw [hU_dec]; ring_nf
      _ = k * 3 ^ (p + r) := by omega
      _ = 3 ^ p * (k * 3 ^ r) := by rw [pow_add]; ring
  have h9 : 9 ≤ 3 ^ r := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hk_ge : 2 ≤ k := by
    by_contra hk1
    have : k * 3 ^ r ≤ 1 * 3 ^ r := Nat.mul_le_mul_right _ (by omega)
    linarith only [hU1_lo, hrel, h9, this]
  have hk_eq2 : k = 2 := by
    by_contra hne
    have hk3 : k = 3 := by omega
    rw [hk3] at hrel
    let s := r - 2
    have hpow_r : 3 ^ r = 9 * 3 ^ s := by
      have : r = s + 2 := by omega
      rw [this, pow_add]; ring
    have hs_pos : 1 ≤ 3 ^ s := Nat.one_le_pow s 3 (by decide)
    let q := U1 / 3 ^ s
    have hq_lo : 6 ≤ q := by
      by_contra hlt
      have : U1 < 6 * 3 ^ s :=
        (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ s)).mp (by omega)
      linarith only [hrel, hpow_r, hs_pos, hc_lt, this]
    have hq_hi : q < 7 := by
      have : U1 < 7 * 3 ^ s := by linarith only [hrel, hpow_r, hs_pos]
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ s)).mpr this
    have hq6 : q = 6 := by omega
    have hdig := hU1_dig s (by omega)
    change 1 ≤ q % 3 at hdig
    rw [hq6] at hdig; omega
  rw [hk_eq2] at hrel
  have hp3_2 : 3 ^ r % 2 = 1 := pow3_mod2 r
  have hc2 : c = 2 := by
    have h4 : 2 * 3 ^ r = 4 * (3 ^ r / 2) + 2 := by omega
    have h5 : 4 * U1 + c = 4 * (3 ^ r / 2) + 2 := hrel.trans h4
    have aux : ∀ x y z : ℕ, 4 * x + y = 4 * z + 2 → y < 4 → y = 2 := by omega
    exact aux U1 c (3 ^ r / 2) h5 hc_lt
  have h2p : (2 * 3 ^ p) % 4 = 2 := by
    rcases pow3_mod4 p with h | h <;> simp [Nat.mul_mod, h]
  have hA4 : (A + 2 * 3 ^ p) % 4 = 0 := by
    rw [hc2] at hc_eq; rw [← hc_eq]; omega
  rw [Nat.add_mod, h2p] at hA4; omega

private lemma one_run_parity_lock {n p r m A B : ℕ}
    (hm : ∀ i < n, 1 ≤ m / 3 ^ i % 3)
    (heq : 16 * m = A + 3 ^ (p + r) * B)
    (hA : A < 3 ^ p) (hpr : p + r ≤ n) (hr : 4 ≤ r) :
    A % 16 = 2 ∨ A % 16 = 6 ∨ A % 16 = 8 := by
  let U := m % 3 ^ (p + r)
  let U0 := U % 3 ^ p
  let U1 := U / 3 ^ p
  have hU_dec : U = U0 + 3 ^ p * U1 := (Nat.mod_add_div U (3 ^ p)).symm
  have hU1_dig : ∀ i < r, 1 ≤ U1 / 3 ^ i % 3 := block_extract hm hpr
  have hU1_lo : 3 ^ r ≤ 2 * U1 + 1 := by
    have h1 := lower_of_no_zero hU1_dig
    have h2 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
    omega
  have h16U_mod : (16 * U) % 3 ^ (p + r) = A := by
    have hA' : A < 3 ^ (p + r) := lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide) (by omega))
    calc (16 * U) % 3 ^ (p + r) = (16 * m) % 3 ^ (p + r) := by simp [U, Nat.mul_mod]
      _ = A := by rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA']
  let k := (16 * U) / 3 ^ (p + r)
  have hk_eq : 16 * U = A + k * 3 ^ (p + r) := by
    have := Nat.mod_add_div (16 * U) (3 ^ (p + r))
    rw [h16U_mod, mul_comm] at this; exact this.symm
  have hk_lt : k < 16 := by
    have hU_lt : U < 3 ^ (p + r) := Nat.mod_lt m (by positivity)
    exact Nat.lt_of_mul_lt_mul_right (show k * 3 ^ (p + r) < 16 * 3 ^ (p + r) by omega)
  have h16U0_mod : (16 * U0) % 3 ^ p = A := by
    have hp : 3 ^ p ∣ 3 ^ (p + r) := Nat.pow_dvd_pow 3 (by omega)
    calc (16 * U0) % 3 ^ p = (16 * U) % 3 ^ p := by
          rw [hU_dec, show 16 * (U0 + 3 ^ p * U1) = 16 * U0 + 3 ^ p * (16 * U1) by ring,
            Nat.add_mul_mod_self_left]
      _ = (16 * m) % 3 ^ p := by
          rw [Nat.mul_mod, Nat.mul_mod 16 m, Nat.mod_mod_of_dvd m hp]
      _ = A := by
          obtain ⟨t, ht⟩ := hp
          rw [heq, ht, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  let c := (16 * U0) / 3 ^ p
  have hc_eq : 16 * U0 = A + c * 3 ^ p := by
    have := Nat.mod_add_div (16 * U0) (3 ^ p)
    rw [h16U0_mod, mul_comm] at this; exact this.symm
  have hc_lt : c < 16 := by
    have : U0 < 3 ^ p := Nat.mod_lt U (by positivity)
    exact Nat.lt_of_mul_lt_mul_right (show c * 3 ^ p < 16 * 3 ^ p by omega)
  have hrel : 16 * U1 + c = k * 3 ^ r := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ p)
    calc 3 ^ p * (16 * U1 + c) = (A + c * 3 ^ p) + 16 * (3 ^ p * U1) - A := by
          rw [add_assoc, Nat.add_sub_cancel_left]; ring
      _ = 16 * U0 + 16 * (3 ^ p * U1) - A := by rw [← hc_eq]
      _ = 16 * U - A := by rw [hU_dec]; ring_nf
      _ = k * 3 ^ (p + r) := by omega
      _ = 3 ^ p * (k * 3 ^ r) := by rw [pow_add]; ring
  have h81 : 81 ≤ 3 ^ r := by
    calc 81 = 3 ^ 4 := by decide
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hk_ge : 8 ≤ k := by
    by_contra hlt
    have : k * 3 ^ r ≤ 7 * 3 ^ r := Nat.mul_le_mul_right _ (by omega)
    linarith only [hU1_lo, hrel, h81, this]
  have hk_good : k = 8 ∨ k = 10 ∨ k = 14 := by
    by_cases hr4 : r = 4
    · rw [hr4] at hrel hU1_dig
      have hdiv16 : ∀ x y m : ℕ, 16 * x + y = m → y < 16 → x = m / 16 := by omega
      have hcases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hcases with hk | hk | hk | hk | hk | hk | hk | hk
      · exact Or.inl hk
      · rw [hk, show (3 : ℕ) ^ 4 = 81 by decide] at hrel
        have hU : U1 = 45 := hdiv16 U1 c (9 * 81) hrel hc_lt
        have := hU1_dig 0 (by omega); rw [hU] at this; omega
      · exact Or.inr (Or.inl hk)
      · rw [hk, show (3 : ℕ) ^ 4 = 81 by decide] at hrel
        have hU : U1 = 55 := hdiv16 U1 c (11 * 81) hrel hc_lt
        have := hU1_dig 1 (by omega); rw [hU] at this; omega
      · rw [hk, show (3 : ℕ) ^ 4 = 81 by decide] at hrel
        have hU : U1 = 60 := hdiv16 U1 c (12 * 81) hrel hc_lt
        have := hU1_dig 0 (by omega); rw [hU] at this; omega
      · rw [hk, show (3 : ℕ) ^ 4 = 81 by decide] at hrel
        have hU : U1 = 65 := hdiv16 U1 c (13 * 81) hrel hc_lt
        have := hU1_dig 1 (by omega); rw [hU] at this; omega
      · exact Or.inr (Or.inr hk)
      · rw [hk, show (3 : ℕ) ^ 4 = 81 by decide] at hrel
        have hU : U1 = 75 := hdiv16 U1 c (15 * 81) hrel hc_lt
        have := hU1_dig 0 (by omega); rw [hU] at this; omega
    · have hr5 : 5 ≤ r := by omega
      let s := r - 4
      have hpow_r : 3 ^ r = 81 * 3 ^ s := by
        have : r = s + 4 := by omega
        rw [this, pow_add]; ring
      have hs3 : 3 ≤ 3 ^ s := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
      let q := U1 / 3 ^ s
      have hq_exact : q = (81 * k) / 16 := by
        rw [hpow_r] at hrel
        have hlo : 16 * ((81 * k) / 16) * 3 ^ s ≤ 16 * U1 := by
          have hdm : 16 * ((81 * k) / 16) + k = 81 * k := by omega
          have hstep : 16 * ((81 * k) / 16) * 3 ^ s + k * 3 ^ s = k * (81 * 3 ^ s) := by
            calc 16 * ((81 * k) / 16) * 3 ^ s + k * 3 ^ s
                = (16 * ((81 * k) / 16) + k) * 3 ^ s := by ring
              _ = 81 * k * 3 ^ s := by rw [hdm]
              _ = k * (81 * 3 ^ s) := by ring
          have hkc : c < k * 3 ^ s := by nlinarith only [hk_ge, hs3, hc_lt]
          omega
        have hhi : 16 * U1 < 16 * ((81 * k) / 16 + 1) * 3 ^ s := by
          have hlt : 81 * k < 16 * ((81 * k) / 16 + 1) := by omega
          have := Nat.mul_lt_mul_of_pos_right hlt (show 0 < 3 ^ s by positivity)
          linarith only [hrel, this]
        have h1 : (81 * k) / 16 ≤ q :=
          (Nat.le_div_iff_mul_le (by positivity : 0 < 3 ^ s)).mpr (by linarith only [hlo])
        have h2 : q < (81 * k) / 16 + 1 :=
          (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ s)).mpr (by linarith only [hhi])
        omega
      have hdig : ∀ j < 4, 1 ≤ q / 3 ^ j % 3 := by
        intro j hj
        have h1 := hU1_dig (s + j) (by omega)
        rwa [pow_add, ← Nat.div_div_eq_div_mul] at h1
      have hcases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hcases with hk | hk | hk | hk | hk | hk | hk | hk
      · exact Or.inl hk
      · rw [hk] at hq_exact; have hq : q = 45 := by omega
        have := hdig 0 (by omega); rw [hq] at this; omega
      · exact Or.inr (Or.inl hk)
      · rw [hk] at hq_exact; have hq : q = 55 := by omega
        have := hdig 1 (by omega); rw [hq] at this; omega
      · rw [hk] at hq_exact; have hq : q = 60 := by omega
        have := hdig 0 (by omega); rw [hq] at this; omega
      · rw [hk] at hq_exact; have hq : q = 65 := by omega
        have := hdig 1 (by omega); rw [hq] at this; omega
      · exact Or.inr (Or.inr hk)
      · rw [hk] at hq_exact; have hq : q = 75 := by omega
        have := hdig 0 (by omega); rw [hq] at this; omega
  have hc_good : c = 8 ∨ c = 10 ∨ c = 14 := by
    have hpr16 := pow3_mod16 r
    have hcm : c = (k * (3 ^ r % 16)) % 16 := by
      have := congrArg (· % 16) hrel
      have h1 := Nat.mod_eq_of_lt hc_lt
      simpa [Nat.mul_mod, Nat.add_mod, h1] using this
    rcases hk_good with hk | hk | hk <;>
      rcases hpr16 with hr16 | hr16 | hr16 | hr16 <;>
      rw [hk, hr16] at hcm <;> omega
  have hpp16 := pow3_mod16 p
  have hAm : (A % 16 + c * (3 ^ p % 16)) % 16 = 0 := by
    have := congrArg (· % 16) hc_eq
    simpa [Nat.mul_mod, Nat.add_mod] using this.symm
  rcases hc_good with hc | hc | hc <;>
    rcases hpp16 with hp16 | hp16 | hp16 | hp16 <;>
    rw [hc, hp16] at hAm <;> omega

private lemma binary_zero_run_forbid {n u p q a_lo a_hi : ℕ}
    (hu : 0 < u) (husq : u ^ 2 < 3 ^ n)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hw : ∀ i, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1)
    (he : 2 * u - 1 = a_lo + 3 ^ q * a_hi)
    (hlo : a_lo < 3 ^ p) (hqn : q ≤ n)
    (hgap : (p = 0 ∧ 3 ≤ q) ∨ (1 ≤ p ∧ 2 * p + 1 ≤ q)) : False := by
  have hm : ∀ i < n, 1 ≤ u ^ 2 / 3 ^ i % 3 :=
    (comp_digits_iff husq).mp (fun i _ => hw i)
  have h2u : 2 * u = (a_lo + 1) + 3 ^ q * a_hi := by omega
  have h4 : 4 * u ^ 2 = (a_lo + 1) ^ 2 +
      3 ^ q * (2 * (a_lo + 1) * a_hi + 3 ^ q * a_hi ^ 2) := by
    have : (2 * u) ^ 2 = 4 * u ^ 2 := by ring
    rw [← this, h2u]; ring
  rcases hgap with ⟨rfl, hq3⟩ | ⟨hp1, hq⟩
  · have ha0 : a_lo = 0 := by simpa using hlo
    rw [ha0] at h4
    have h4' : 4 * u ^ 2 = 1 + 3 ^ (1 + (q - 1)) * (2 * 1 * a_hi + 3 ^ q * a_hi ^ 2) := by
      rw [show 1 + (q - 1) = q by omega]; simpa using h4
    have hlock := zero_gap_parity_lock hm h4' (by decide : 1 < 3 ^ 1) (by omega) (by omega)
    omega
  · have ha_dig : ∀ i, a_lo / 3 ^ i % 3 ≤ 1 := by
      intro i
      by_cases hip : i < p
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ q by omega)
        have hmod : a_lo = (2 * u - 1) % 3 ^ q := by
          rw [he, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))]
        rw [hmod, hj, show i + 1 + j = i + (1 + j) by omega, pow_add,
          Nat.mod_mul_right_div_self,
          Nat.mod_mod_of_dvd _ (show 3 ∣ 3 ^ (1 + j) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
        exact ha i
      · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))]
        decide
    have h2alo : 2 * a_lo < 3 ^ p := binary_bound hlo ha_dig
    by_cases hp_eq1 : p = 1
    · subst hp_eq1
      have ha_cases : a_lo = 0 ∨ a_lo = 1 := by omega
      rcases ha_cases with rfl | rfl
      · have h4' : 4 * u ^ 2 = (0 + 1) ^ 2 +
            3 ^ (1 + (q - 1)) * (2 * (0 + 1) * a_hi + 3 ^ q * a_hi ^ 2) := by
          rwa [show 1 + (q - 1) = q by omega]
        have hlock := zero_gap_parity_lock hm h4' (by decide : (0 + 1) ^ 2 < 3 ^ 1) (by omega) (by omega)
        omega
      · have h9dvd : 9 ∣ 3 ^ q := by
          calc 9 = 3 ^ 2 := by decide
            _ ∣ 3 ^ q := Nat.pow_dvd_pow 3 (by omega)
        obtain ⟨t, ht⟩ := h9dvd
        have hmod9 : (4 * u ^ 2) % 9 = 4 := by
          rw [h4, ht, mul_assoc, Nat.add_mul_mod_self_left]; decide
        have hu9 : u ^ 2 % 9 = 1 := by
          have := Nat.mod_lt (u ^ 2) (by decide : 0 < 9)
          rw [Nat.mul_mod] at hmod9; omega
        have hd1 := hm 1 (by omega)
        have hdiv3 : u ^ 2 / 3 ^ 1 % 3 = u ^ 2 % 9 / 3 := by
          rw [pow_one, show (9 : ℕ) = 3 * 3 by decide, Nat.mod_mul_right_div_self]
        rw [hdiv3, hu9] at hd1; omega
    · have hp2 : 2 ≤ p := by omega
      have hsq_lt : (a_lo + 1) ^ 2 < 3 ^ (2 * p - 1) := by
        have hp9 : 9 ≤ 3 ^ p := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hp2
        have h1 : 2 * (a_lo + 1) ≤ 3 ^ p + 1 := by omega
        have h2 : 4 * (a_lo + 1) ^ 2 ≤ (3 ^ p + 1) ^ 2 := by nlinarith only [h1]
        have h3 : 3 ^ (2 * p) = 3 * 3 ^ (2 * p - 1) := by
          conv_lhs => rw [show 2 * p = (2 * p - 1) + 1 by omega]
          rw [pow_succ']
        have h4' : (3 ^ p) ^ 2 = 3 ^ (2 * p) := by rw [← pow_mul]; ring_nf
        nlinarith only [h2, h3, h4', hp9]
      have h4' : 4 * u ^ 2 = (a_lo + 1) ^ 2 +
          3 ^ ((2 * p - 1) + (q - (2 * p - 1))) * (2 * (a_lo + 1) * a_hi + 3 ^ q * a_hi ^ 2) := by
        rwa [show (2 * p - 1) + (q - (2 * p - 1)) = q by omega]
      have hlock := zero_gap_parity_lock hm h4' hsq_lt (by omega) (by omega)
      have hsq4 : (a_lo + 1) ^ 2 % 4 = 0 ∨ (a_lo + 1) ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have hchk : ∀ r ∈ List.range 4, r ^ 2 % 4 = 0 ∨ r ^ 2 % 4 = 1 := by decide
        exact hchk _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      omega

private lemma binary_one_run_forbid {n u p q a_lo a_hi : ℕ}
    (hu : 0 < u) (husq : u ^ 2 < 3 ^ n)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hw : ∀ i, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1)
    (he : 2 * u - 1 = a_lo + (3 ^ q - 3 ^ p) / 2 + 3 ^ q * a_hi)
    (hlo : a_lo < 3 ^ p) (hpq : p ≤ q) (hqn : q ≤ n)
    (hgap : (p = 0 ∧ 5 ≤ q) ∨ (1 ≤ p ∧ 2 * p + 4 ≤ q)) : False := by
  have hm : ∀ i < n, 1 ≤ u ^ 2 / 3 ^ i % 3 :=
    (comp_digits_iff husq).mp (fun i _ => hw i)
  have hp_le_q : 3 ^ p ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hpq
  have hdiff_even : 2 ∣ 3 ^ q - 3 ^ p := by
    have := pow3_mod2 q; have := pow3_mod2 p; omega
  have h2alo : 2 * a_lo < 3 ^ p := by
    refine binary_bound hlo fun i => ?_
    by_cases hip : i < p
    · have hmod : (2 * u - 1) % 3 ^ p = a_lo := by
        have hdvd : 3 ^ p ∣ (3 ^ q - 3 ^ p) / 2 := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hpq
          rw [ht, pow_add]
          have hev : 2 ∣ (3 ^ t - 1) := by have := pow3_mod2 t; omega
          obtain ⟨s, hs⟩ := hev
          refine ⟨s, ?_⟩
          have : 3 ^ p * 3 ^ t - 3 ^ p = 3 ^ p * (3 ^ t - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one]
          rw [this, hs, show 3 ^ p * (2 * s) = 2 * (3 ^ p * s) by ring,
            Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        obtain ⟨s, hs⟩ := hdvd
        obtain ⟨t, ht⟩ := Nat.pow_dvd_pow 3 hpq
        rw [he, hs, ht, show a_lo + 3 ^ p * s + 3 ^ p * t * a_hi =
            a_lo + 3 ^ p * (s + t * a_hi) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ p by omega)
      rw [← hmod, hj, show i + 1 + j = i + (1 + j) by omega, pow_add,
        Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (show 3 ∣ 3 ^ (1 + j) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
      exact ha i
    · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))]
      decide
  have h2u_int : (4 * u : ℤ) = (2 * (a_lo : ℤ) + 2 - 3 ^ p) +
      (3 : ℤ) ^ q * (2 * (a_hi : ℤ) + 1) := by
    have hnat : 4 * u + 3 ^ p = 2 * a_lo + 2 + 3 ^ q + 2 * 3 ^ q * a_hi := by
      have hsub : 2 * ((3 ^ q - 3 ^ p) / 2) = 3 ^ q - 3 ^ p := Nat.mul_div_cancel' hdiff_even
      have h2e : 2 * (2 * u - 1) = 2 * a_lo + 2 * ((3 ^ q - 3 ^ p) / 2) + 2 * 3 ^ q * a_hi := by
        calc 2 * (2 * u - 1) = 2 * (a_lo + (3 ^ q - 3 ^ p) / 2 + 3 ^ q * a_hi) := congrArg (2 * ·) he
          _ = 2 * a_lo + 2 * ((3 ^ q - 3 ^ p) / 2) + 2 * 3 ^ q * a_hi := by ring
      omega
    have hz : (4 * u + 3 ^ p : ℤ) = 2 * a_lo + 2 + 3 ^ q + 2 * 3 ^ q * a_hi := by
      exact_mod_cast hnat
    linarith only [hz]
  let d : ℕ := Int.natAbs (2 * (a_lo : ℤ) + 2 - 3 ^ p)
  have hA_eq : ((d ^ 2 : ℕ) : ℤ) = (2 * (a_lo : ℤ) + 2 - 3 ^ p) ^ 2 := by
    dsimp [d]; exact_mod_cast Int.natAbs_sq (2 * (a_lo : ℤ) + 2 - 3 ^ p)
  have h16_int : (16 * u ^ 2 : ℤ) = (d ^ 2 : ℕ) +
      (3 : ℤ) ^ q * (2 * (2 * (a_lo : ℤ) + 2 - 3 ^ p) * (2 * (a_hi : ℤ) + 1) +
        (3 : ℤ) ^ q * (2 * (a_hi : ℤ) + 1) ^ 2) := by
    have h1 : (4 * u : ℤ) ^ 2 = 16 * u ^ 2 := by ring
    rw [← h1, h2u_int]; linarith only [hA_eq]
  have hAB : ∀ (p' : ℕ), d ^ 2 < 3 ^ p' → p' + 4 ≤ q → False := by
    intro p' hdlt hp'q
    have hlt_n : d ^ 2 < 3 ^ q := lt_of_lt_of_le hdlt (Nat.pow_le_pow_right (by decide) (by omega))
    have hle : d ^ 2 ≤ 16 * u ^ 2 := by
      by_contra hgt
      have hdiv : ((3 : ℤ) ^ q) ∣ ((d ^ 2 : ℕ) - (16 * u ^ 2 : ℤ)) :=
        ⟨-(2 * (2 * (a_lo : ℤ) + 2 - 3 ^ p) * (2 * (a_hi : ℤ) + 1) +
          (3 : ℤ) ^ q * (2 * (a_hi : ℤ) + 1) ^ 2), by linarith only [h16_int]⟩
      have hdiv_n : 3 ^ q ∣ (d ^ 2 - 16 * u ^ 2) := by
        have hcast : ((d ^ 2 - 16 * u ^ 2 : ℕ) : ℤ) = (d ^ 2 : ℕ) - (16 * u ^ 2 : ℤ) := by
          rw [Nat.cast_sub (by omega : 16 * u ^ 2 ≤ d ^ 2)]; push_cast; rfl
        rw [← hcast] at hdiv; exact_mod_cast hdiv
      have := Nat.le_of_dvd (by omega : 0 < d ^ 2 - 16 * u ^ 2) hdiv_n
      omega
    have hdiv : ((3 : ℤ) ^ q) ∣ ((16 * u ^ 2 : ℤ) - (d ^ 2 : ℕ)) :=
      ⟨2 * (2 * (a_lo : ℤ) + 2 - 3 ^ p) * (2 * (a_hi : ℤ) + 1) +
        (3 : ℤ) ^ q * (2 * (a_hi : ℤ) + 1) ^ 2, by linarith only [h16_int]⟩
    have hdiv_n : 3 ^ q ∣ (16 * u ^ 2 - d ^ 2) := by
      have hcast : ((16 * u ^ 2 - d ^ 2 : ℕ) : ℤ) = (16 * u ^ 2 : ℤ) - (d ^ 2 : ℕ) := by
        rw [Nat.cast_sub hle]; push_cast; rfl
      rw [← hcast] at hdiv; exact_mod_cast hdiv
    obtain ⟨B, hB⟩ := hdiv_n
    have hB' : 16 * u ^ 2 = d ^ 2 + 3 ^ (p' + (q - p')) * B := by
      rw [show p' + (q - p') = q by omega]; omega
    have hlock := one_run_parity_lock hm hB' hdlt (by omega) (by omega)
    have hsq16 : d ^ 2 % 16 = 0 ∨ d ^ 2 % 16 = 1 ∨ d ^ 2 % 16 = 4 ∨ d ^ 2 % 16 = 9 := by
      rw [Nat.pow_mod]
      have hchk : ∀ r ∈ List.range 16, r ^ 2 % 16 = 0 ∨ r ^ 2 % 16 = 1 ∨
          r ^ 2 % 16 = 4 ∨ r ^ 2 % 16 = 9 := by decide
      exact hchk _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    omega
  rcases hgap with ⟨rfl, hq5⟩ | ⟨hp1, hq⟩
  · have ha0 : a_lo = 0 := by simpa using hlo
    have hd1 : d = 1 := by simp [d, ha0]
    exact hAB 1 (by rw [hd1]; decide) (by omega)
  · have hp3 : 3 ≤ 3 ^ p := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hp1
    have hd_lt : d < 3 ^ p := by
      have hp3z : (3 : ℤ) ≤ (3 : ℤ) ^ p := by exact_mod_cast hp3
      have h2z : 2 * (a_lo : ℤ) < 3 ^ p := by exact_mod_cast h2alo
      have hz : ((d : ℕ) : ℤ) < (3 : ℤ) ^ p := by dsimp [d]; omega
      exact_mod_cast hz
    have hsq_lt : d ^ 2 < 3 ^ (2 * p) := by
      rw [mul_comm 2 p, pow_mul]
      exact Nat.pow_lt_pow_left hd_lt (by decide : 2 ≠ 0)
    exact hAB (2 * p) hsq_lt (by omega)

/-! ### Automaton link, logarithmic lower bound, and quadratic `wt2(u^2)` upper bound -/

private lemma wt_a_log_lower_bound {n u : ℕ}
    (hu : 0 < u) (husq : u ^ 2 < 3 ^ n)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hw : ∀ i, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1) :
    n + 2 ≤ 2 ^ (((Finset.range n).filter fun i => (2 * u - 1) / 3 ^ i % 3 ≠ 0).card + 2) := by
  let a := 2 * u - 1
  suffices aux : ∀ q ≤ n,
      q + 2 ≤ 2 ^ (((Finset.range q).filter fun i => a / 3 ^ i % 3 ≠ 0).card + 2) from
    aux n le_rfl
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hqn
    by_cases hq2 : q ≤ 2
    · have : 4 ≤ 2 ^ (((Finset.range q).filter fun i => a / 3 ^ i % 3 ≠ 0).card + 2) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 2 ≤ ((Finset.range q).filter fun i => a / 3 ^ i % 3 ≠ 0).card + 2 by omega)
        norm_num at this; exact this
      omega
    · have hq3 : 3 ≤ q := by omega
      let r := a % 3 ^ q
      have hr_ne : r ≠ 0 := by
        intro hz
        exact binary_zero_run_forbid hu husq ha hw
          (p := 0) (q := q) (a_lo := 0) (a_hi := a / 3 ^ q)
          (by have := Nat.mod_add_div a (3 ^ q); change a % 3 ^ q = 0 at hz; omega)
          (by decide) hqn (Or.inl ⟨rfl, hq3⟩)
      have hex : ∃ p, r < 3 ^ p := ⟨q, Nat.mod_lt a (by positivity)⟩
      classical
      let p := Nat.find hex
      have hp_lt : r < 3 ^ p := Nat.find_spec hex
      have hp_pos : 1 ≤ p := by
        by_contra hc; have : p = 0 := by omega
        rw [this, pow_zero] at hp_lt; omega
      have hp_le_q : p ≤ q := Nat.find_min' hex (Nat.mod_lt a (by positivity))
      have hprev : 3 ^ (p - 1) ≤ r := by
        have := Nat.find_min hex (show p - 1 < p by omega); omega
      have hq_le_2p : q ≤ 2 * p := by
        by_contra hc
        exact binary_zero_run_forbid hu husq ha hw
          (p := p) (q := q) (a_lo := r) (a_hi := a / 3 ^ q)
          (Nat.mod_add_div a (3 ^ q)).symm hp_lt hqn (Or.inr ⟨hp_pos, by omega⟩)
      have htop_dig : r / 3 ^ (p - 1) % 3 ≠ 0 := by
        have h1 : 1 ≤ r / 3 ^ (p - 1) :=
          (Nat.le_div_iff_mul_le (by positivity : 0 < 3 ^ (p - 1))).mpr (by omega)
        have h2 : r / 3 ^ (p - 1) < 3 := by
          apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ (p - 1))).mpr
          rw [← pow_succ', show p - 1 + 1 = p by omega]; exact hp_lt
        omega
      have hwt_step :
          ((Finset.range (p - 1)).filter fun i => a / 3 ^ i % 3 ≠ 0).card + 1 ≤
          ((Finset.range q).filter fun i => a / 3 ^ i % 3 ≠ 0).card := by
        have h1 : ((Finset.range (p - 1)).filter fun i => a / 3 ^ i % 3 ≠ 0).card =
            ((Finset.range (p - 1)).filter fun i => r / 3 ^ i % 3 ≠ 0).card := by
          rw [← wt_mod_eq (p - 1) a, ← wt_mod_eq (p - 1) r,
            Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 3 (by omega))]
        have h2 : ((Finset.range p).filter fun i => r / 3 ^ i % 3 ≠ 0).card =
            ((Finset.range (p - 1)).filter fun i => r / 3 ^ i % 3 ≠ 0).card + 1 := by
          have := wt_split (p - 1) 1 r
          rw [show p - 1 + 1 = p by omega] at this
          rw [this, card_wt_succ, card_wt_zero, add_zero, if_neg htop_dig]
        have h3 := wt_mono hp_le_q r
        have h4 : ((Finset.range q).filter fun i => r / 3 ^ i % 3 ≠ 0).card =
            ((Finset.range q).filter fun i => a / 3 ^ i % 3 ≠ 0).card := wt_mod_eq q a
        omega
      have hih := ih (p - 1) (by omega) (by omega)
      calc q + 2 ≤ 2 * ((p - 1) + 2) := by omega
        _ ≤ 2 * 2 ^ (((Finset.range (p - 1)).filter fun i => a / 3 ^ i % 3 ≠ 0).card + 2) :=
            Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (((Finset.range (p - 1)).filter fun i => a / 3 ^ i % 3 ≠ 0).card + 1 + 2) := by
            rw [← pow_succ']
        _ ≤ 2 ^ (((Finset.range q).filter fun i => a / 3 ^ i % 3 ≠ 0).card + 2) :=
            Nat.pow_le_pow_right (by decide) (by omega)

private lemma wt_a_automaton_bounds {H u : ℕ} (hu : 0 < u) (hH : 1 ≤ H)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1) :
    ((Finset.range H).filter fun i => (2 * u - 1) / 3 ^ i % 3 ≠ 0).card ≤
      2 * ((Finset.range H).filter fun i => u / 3 ^ i % 3 = 2).card + 1 ∧
    2 * ((Finset.range H).filter fun i => u / 3 ^ i % 3 = 2).card ≤
      ((Finset.range H).filter fun i => (2 * u - 1) / 3 ^ i % 3 ≠ 0).card + 2 := by
  have aux : ∀ k v c, c ≤ 1 → (∀ i, (2 * v + c) / 3 ^ i % 3 ≤ 1) →
      ∃ cout, cout ≤ 1 ∧
        ((Finset.range k).filter fun i => (2 * v + c) / 3 ^ i % 3 ≠ 0).card + cout =
        2 * ((Finset.range k).filter fun i => v / 3 ^ i % 3 = 2).card + c := by
    intro k
    induction k with
    | zero => intro v c hc _; exact ⟨c, hc, by simp⟩
    | succ k ih =>
      intro v c hc h
      have h0 : (2 * v + c) % 3 ≤ 1 := by simpa using h 0
      have hdiv : (2 * v + c) / 3 = 2 * (v / 3) + (2 * (v % 3) + c) / 3 := by
        have := Nat.mod_add_div v 3; omega
      have h' : ∀ i, (2 * (v / 3) + (2 * (v % 3) + c) / 3) / 3 ^ i % 3 ≤ 1 := by
        intro i; rw [← hdiv, Nat.div_div_eq_div_mul, ← pow_succ']; exact h (i + 1)
      have hdu : v % 3 ≤ 2 := by omega
      have hnc_le : (2 * (v % 3) + c) / 3 ≤ 1 := by omega
      obtain ⟨cout, hcout, heq⟩ := ih (v / 3) ((2 * (v % 3) + c) / 3) hnc_le h'
      refine ⟨cout, hcout, ?_⟩
      rw [card_wt_succ, card_wt2_succ, hdiv]
      have hm2 : (2 * v + c) % 3 = (2 * (v % 3) + c) % 3 := by omega
      rw [hm2] at h0 ⊢
      rcases (show c = 0 ∨ c = 1 by omega) with hcv | hcv <;>
        rcases (show v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 by omega) with hdv | hdv | hdv <;>
        simp [hcv, hdv] at heq h0 ⊢ <;> omega
  have h0 : (2 * u - 1) % 3 ≤ 1 := by simpa using ha 0
  have hrem : u % 3 = 1 ∨ u % 3 = 2 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hH
  rw [add_comm 1 m]
  rcases hrem with hd1 | hd2
  · have hdiv : (2 * u - 1) / 3 = 2 * (u / 3) + 0 := by have := Nat.mod_add_div u 3; omega
    have h' : ∀ i, (2 * (u / 3) + 0) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [← hdiv, Nat.div_div_eq_div_mul, ← pow_succ']; exact ha (i + 1)
    obtain ⟨cout, hcout, heq⟩ := aux m (u / 3) 0 (by decide) h'
    have hmod : (2 * u - 1) % 3 = 1 := by omega
    rw [card_wt_succ, card_wt2_succ, hdiv, hmod]
    simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hd1, zero_add]
    omega
  · have hdiv : (2 * u - 1) / 3 = 2 * (u / 3) + 1 := by have := Nat.mod_add_div u 3; omega
    have h' : ∀ i, (2 * (u / 3) + 1) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [← hdiv, Nat.div_div_eq_div_mul, ← pow_succ']; exact ha (i + 1)
    obtain ⟨cout, hcout, heq⟩ := aux m (u / 3) 1 (by decide) h'
    have hmod : (2 * u - 1) % 3 = 0 := by omega
    rw [card_wt_succ, card_wt2_succ, hdiv, hmod]
    simp only [↓reduceIte, hd2, zero_add]
    omega

private lemma wt2_le_wt_four_exact {n m : ℕ} (h : ∀ i < n, 1 ≤ m / 3 ^ i % 3) :
    ((Finset.range n).filter fun i => m / 3 ^ i % 3 = 2).card ≤
    ((Finset.range n).filter fun i => (4 * m) / 3 ^ i % 3 ≠ 0).card := by
  let Φ (prev c : ℕ) : ℕ := if prev = 1 ∧ c = 0 then 1 else 0
  have aux : ∀ k x prev c, prev ≤ 2 → c ≤ 1 → (prev = 0 → c = 0) →
      (∀ i < k, 1 ≤ x / 3 ^ i % 3) →
      ((Finset.range k).filter fun i => x / 3 ^ i % 3 = 2).card ≤
        ((Finset.range k).filter fun i => (4 * x + prev + c) / 3 ^ i % 3 ≠ 0).card + Φ prev c := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _; simp
    | succ k ih =>
      intro x prev c hp hc h0c hx
      have hd0 : 1 ≤ x % 3 := by simpa using hx 0 (by omega)
      have hd0_le : x % 3 ≤ 2 := by omega
      have hx' : ∀ i < k, 1 ≤ (x / 3) / 3 ^ i % 3 := by
        intro i hi; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hx (i + 1) (by omega)
      let d := x % 3
      let c' := (d + prev + c) / 3
      have hdiv : (4 * x + prev + c) / 3 = 4 * (x / 3) + d + c' := by
        have := Nat.mod_add_div x 3
        change (4 * x + prev + c) / 3 = 4 * (x / 3) + (x % 3) + (x % 3 + prev + c) / 3
        omega
      have hmod : (4 * x + prev + c) % 3 = (d + prev + c) % 3 := by
        have := Nat.mod_add_div x 3
        change (4 * x + prev + c) % 3 = (x % 3 + prev + c) % 3
        omega
      have hc'_le : c' ≤ 1 := by dsimp [c', d]; omega
      have hstep := ih (x / 3) d c' hd0_le hc'_le (by dsimp [d]; omega) hx'
      rw [card_wt2_succ, card_wt_succ, hdiv, hmod]
      change (if d = 2 then 1 else 0) +
          ((Finset.range k).filter fun i => (x / 3) / 3 ^ i % 3 = 2).card ≤
        (if (d + prev + c) % 3 = 0 then 0 else 1) +
          ((Finset.range k).filter fun i => (4 * (x / 3) + d + c') / 3 ^ i % 3 ≠ 0).card + Φ prev c
      have hphi : (if d = 2 then 1 else 0) + Φ d c' ≤
          (if (d + prev + c) % 3 = 0 then 0 else 1) + Φ prev c := by
        dsimp only [Φ, c']
        rcases (show d = 1 ∨ d = 2 by omega) with hdv | hdv <;>
          (rcases (show prev = 0 ∨ prev = 1 ∨ prev = 2 by omega) with hpv | hpv | hpv) <;>
          (rcases (show c = 0 ∨ c = 1 by omega) with hcv | hcv) <;>
          simp [hdv, hpv, hcv] at h0c ⊢
      omega
  have := aux n m 0 0 (by decide) (by decide) (fun _ => rfl) h
  simpa [Φ] using this

private lemma ts_le_quadratic_t2 {n u : ℕ}
    (hn : 2 ≤ n) (hu : 0 < u) (husq : u ^ 2 < 3 ^ n)
    (ha : ∀ i, (2 * u - 1) / 3 ^ i % 3 ≤ 1)
    (hw : ∀ i, (3 ^ n - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1) :
    ((Finset.range n).filter fun i => (u ^ 2 - (3 ^ n - 1) / 2) / 3 ^ i % 3 ≠ 0).card ≤
      2 * ((Finset.range n).filter fun i => u / 3 ^ i % 3 = 2).card ^ 2 +
      5 * ((Finset.range n).filter fun i => u / 3 ^ i % 3 = 2).card + 3 := by
  have hm : ∀ i < n, 1 ≤ u ^ 2 / 3 ^ i % 3 := (comp_digits_iff husq).mp (fun i _ => hw i)
  have hsh := wt2_eq_wt_shift husq hm
  have h1 := (wt2_le_wt_four_exact hm).trans (wt_mono (Nat.le_succ n) _)
  have ha_lt : 2 * u - 1 < 3 ^ n := by
    have h9 : 9 ≤ 3 ^ n := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
    have : 2 * u ≤ 3 ^ n := by
      by_contra hgt; nlinarith only [husq, h9, show 3 ^ n + 1 ≤ 2 * u by omega]
    omega
  have h4eq : 4 * u ^ 2 = (2 * u - 1) ^ 2 + (2 * (2 * u - 1) + 1) := by
    have : 2 * u = (2 * u - 1) + 1 := by omega
    calc 4 * u ^ 2 = (2 * u) ^ 2 := by ring
      _ = ((2 * u - 1) + 1) ^ 2 := by conv_lhs => rw [this]
      _ = _ := by ring
  have hw1 := wt_add (n + 1) ((2 * u - 1) ^ 2) (2 * (2 * u - 1) + 1)
  have hw2 := wt_add (n + 1) (2 * (2 * u - 1)) 1
  have hw_sq := wt_sq_binary (n + 1) n (2 * u - 1) ha_lt ha
  have hw_two := wt_two_binary (n + 1) n (2 * u - 1) ha_lt ha
  have hw_one := wt_cap (k := 1) (x := 1) (by decide) (n + 1)
  have hw_a := (wt_a_automaton_bounds hu (by omega : 1 ≤ n) ha).1
  rw [h4eq] at h1
  rw [← hsh]
  nlinarith only [h1, hw1, hw2, hw_sq, hw_two, hw_one, hw_a]

/-! ### Sharp 4-block quadratic lower bound (`14 * n ≤ 13 * (t + 1)^2 + 238`) -/

private lemma cat_wt {x y k l : ℕ} (hx : x < 3 ^ k) (hy : y < 3 ^ l) :
    x + 3 ^ k * y < 3 ^ (k + l) ∧
      ((Finset.range (k + l)).filter fun i => (x + 3 ^ k * y) / 3 ^ i % 3 ≠ 0).card =
      ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card +
      ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card := by
  constructor
  · rw [pow_add]
    have := Nat.mul_le_mul_left (3 ^ k) (Nat.succ_le_of_lt hy)
    rw [Nat.mul_succ] at this; omega
  · induction k generalizing x with
    | zero =>
      have : x = 0 := by simpa using hx
      simp [this]
    | succ k ih =>
      rw [pow_succ] at hx
      rw [Nat.succ_add, pow_succ', mul_assoc, card_wt_succ, card_wt_succ,
        Nat.add_mul_div_left _ _ (by decide : 0 < 3),
        ih (by omega : x / 3 < 3 ^ k), Nat.add_mul_mod_self_left, add_assoc]

private lemma cut_wt {z k l : ℕ} (hz : z < 3 ^ (k + l)) :
    ∃ x y, x < 3 ^ k ∧ y < 3 ^ l ∧ z = x + 3 ^ k * y ∧
      ((Finset.range (k + l)).filter fun i => z / 3 ^ i % 3 ≠ 0).card =
      ((Finset.range k).filter fun i => x / 3 ^ i % 3 ≠ 0).card +
      ((Finset.range l).filter fun i => y / 3 ^ i % 3 ≠ 0).card := by
  rw [pow_add, mul_comm] at hz
  have hp : 0 < 3 ^ k := by positivity
  have hx := Nat.mod_lt z hp
  have hy := (Nat.div_lt_iff_lt_mul hp).mpr hz
  exact ⟨_, _, hx, hy, (Nat.mod_add_div z _).symm, by
    simpa only [Nat.mod_add_div] using (cat_wt hx hy).2⟩

private lemma core_opt_sharp {wA wB wC wD t m : ℕ}
    (ht : t = wA + wB + wC + wD)
    (hl_m : m ≤ wA * (wA + 1) + 2 * wA * wB)
    (hr_m : m ≤ wD * (wD + 1) + 2 * wD * wC)
    (hm_m : 3 * m + 2 * wA * wD + 2 * wB * wC ≤ t * (t + 1)) :
    56 * m ≤ 13 * (t + 1) ^ 2 := by
  by_cases hm0 : m = 0
  · rw [hm0]; omega
  · have hopt : 12 * (m : ℤ) * ((t : ℤ) + 1) ^ 2 + 4 * (m : ℤ) ^ 2 ≤
        3 * (((t : ℤ) + 1) ^ 2) ^ 2 := by
      let aZ : ℤ := 2 * wA + 1
      let bZ : ℤ := 2 * wB
      let cZ : ℤ := 2 * wC
      let dZ : ℤ := 2 * wD + 1
      let SZ : ℤ := 2 * (t + 1)
      let MZ : ℤ := 4 * m
      have hSZ : SZ = aZ + bZ + cZ + dZ := by dsimp [SZ, aZ, bZ, cZ, dZ]; omega
      have hlZ : MZ ≤ aZ * (aZ + 2 * bZ) := by
        have : (m : ℤ) ≤ wA * (wA + 1) + 2 * wA * wB := by exact_mod_cast hl_m
        dsimp [MZ, aZ, bZ]; nlinarith
      have hrZ : MZ ≤ dZ * (dZ + 2 * cZ) := by
        have : (m : ℤ) ≤ wD * (wD + 1) + 2 * wD * wC := by exact_mod_cast hr_m
        dsimp [MZ, dZ, cZ]; nlinarith
      have hmZ : 3 * MZ + 2 * aZ * dZ + 2 * bZ * cZ ≤ SZ ^ 2 := by
        have : 3 * (m : ℤ) + 2 * wA * wD + 2 * wB * wC ≤ t * (t + 1) := by exact_mod_cast hm_m
        have hle : (wA : ℤ) + wD ≤ t := by exact_mod_cast (show wA + wD ≤ t by omega)
        dsimp [MZ, SZ, aZ, bZ, cZ, dZ]; nlinarith
      have hprod : MZ ^ 2 ≤ aZ * dZ * (aZ + 2 * bZ) * (dZ + 2 * cZ) := by
        have ha0 : 0 ≤ aZ := by dsimp [aZ]; omega
        have hb0 : 0 ≤ bZ := by dsimp [bZ]; omega
        have hM0 : 0 ≤ MZ := by dsimp [MZ]; omega
        calc MZ ^ 2 = MZ * MZ := sq MZ
          _ ≤ (aZ * (aZ + 2 * bZ)) * (dZ * (dZ + 2 * cZ)) :=
              mul_le_mul hlZ hrZ hM0 (by positivity)
          _ = aZ * dZ * (aZ + 2 * bZ) * (dZ + 2 * cZ) := by ring
      have hamgm : 4 * (6 * aZ * dZ) * (2 * (aZ + 2 * bZ) * (dZ + 2 * cZ)) ≤
          (6 * aZ * dZ + 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ)) ^ 2 := by
        nlinarith only [sq_nonneg (6 * aZ * dZ - 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ))]
      have hsum : 6 * aZ * dZ + 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ) ≤
          SZ ^ 2 + 4 * aZ * dZ + 4 * bZ * cZ := by
        rw [hSZ]; nlinarith only [sq_nonneg (aZ + bZ - cZ - dZ)]
      have htop : SZ ^ 2 + 4 * aZ * dZ + 4 * bZ * cZ ≤ 3 * SZ ^ 2 - 6 * MZ := by linarith only [hmZ]
      have hchain : 0 ≤ 6 * aZ * dZ + 2 * (aZ + 2 * bZ) * (dZ + 2 * cZ) := by
        dsimp [aZ, bZ, cZ, dZ]; positivity
      have hsq := pow_le_pow_left₀ hchain (hsum.trans htop) 2
      have hf : 48 * MZ ^ 2 ≤ (3 * SZ ^ 2 - 6 * MZ) ^ 2 := by nlinarith only [hprod, hamgm, hsq]
      dsimp [MZ, SZ] at hf; nlinarith only [hf]
    by_contra hlt
    have hltZ : (13 * ((t + 1) ^ 2 : ℕ) : ℤ) < 56 * (m : ℤ) := by
      exact_mod_cast (show 13 * (t + 1) ^ 2 < 56 * m by omega)
    have huZ : ((t : ℤ) + 1) ^ 2 = (((t + 1) ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [← huZ] at hltZ
    have hpos : (0 : ℤ) < 13 * ((t : ℤ) + 1) ^ 2 + 4 * m := by positivity
    have hneg : 3 * (13 * ((t : ℤ) + 1) ^ 2 - 56 * m) * (13 * ((t : ℤ) + 1) ^ 2 + 4 * m) < 0 := by
      nlinarith only [hltZ, hpos]
    have hid : 169 * (3 * (((t : ℤ) + 1) ^ 2) ^ 2 - 12 * m * ((t : ℤ) + 1) ^ 2 - 4 * m ^ 2) +
        4 * m ^ 2 =
        3 * (13 * ((t : ℤ) + 1) ^ 2 - 56 * m) * (13 * ((t : ℤ) + 1) ^ 2 + 4 * m) := by ring
    nlinarith only [hopt, hneg, hid, sq_nonneg (m : ℤ)]

private lemma dense_four_sharp {L y : ℕ} (hy : y ^ 2 < 3 ^ L)
    (hw : ∀ j < L, 1 ≤ y ^ 2 / 3 ^ j % 3) :
    14 * L ≤ 13 * (((Finset.range L).filter fun i => y / 3 ^ i % 3 ≠ 0).card + 1) ^ 2 + 238 := by
  have hwt_y2 : ((Finset.range L).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card = L := by
    have hfilt : (Finset.range L).filter (fun i => y ^ 2 / 3 ^ i % 3 ≠ 0) = Finset.range L := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hi; have := hw i hi; omega
    rw [hfilt, Finset.card_range]
  let H := (L + 1) / 2
  let k := H / 4
  have hl : L ≤ 2 * H := by omega
  have hb : y < 3 ^ H := by
    by_contra hh
    have hs := Nat.pow_le_pow_left (show 3 ^ H ≤ y by omega) 2
    rw [← pow_mul, mul_comm H 2] at hs
    have := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hl
    omega
  let l := H - 3 * k
  have hkl : k ≤ l := by omega
  have hh : H = (k + k + l) + k := by omega
  obtain ⟨R, D, hR, hD, eR, wR⟩ := cut_wt (k := k + k + l) (l := k) (z := y) (by rwa [← hh])
  obtain ⟨U, C, hU, hC, eU, wU⟩ := cut_wt hR
  obtain ⟨A, B, hA, hB, eV, wV⟩ := cut_wt hU
  let wA := ((Finset.range k).filter fun i => A / 3 ^ i % 3 ≠ 0).card
  let wB := ((Finset.range k).filter fun i => B / 3 ^ i % 3 ≠ 0).card
  let wC := ((Finset.range l).filter fun i => C / 3 ^ i % 3 ≠ 0).card
  let wD := ((Finset.range k).filter fun i => D / 3 ^ i % 3 ≠ 0).card
  let t := ((Finset.range H).filter fun i => y / 3 ^ i % 3 ≠ 0).card
  have ht_eq : t = wA + wB + wC + wD := by
    dsimp only [t, wA, wB, wC, wD]; rw [hh, wR, wU, wV]
  have hW : L ≤ ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card := by
    rw [← hwt_y2]; exact wt_mono hl (y ^ 2)
  have hlower :
      ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card + 2 * k ≤
      2 * H + wA * (wA + 1) + 2 * wA * wB := by
    let z := C + 3 ^ l * D
    let v := B ^ 2 + 2 * (A + 3 ^ k * B) * z + 3 ^ (2 * k) * z ^ 2
    have hy_eq : y = A + 3 ^ k * B + 3 ^ (2 * k) * z := by
      dsimp only [z]; rw [eR, eU, eV, show 2 * k = k + k by omega, pow_add (3 : ℕ) (k + k) l]; ring
    have eq : y ^ 2 = A ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * v := by
      rw [hy_eq]; dsimp only [v]; rw [mul_comm 2 k, pow_mul]; ring
    have hu : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k) * v) / 3 ^ i % 3 ≠ 0).card ≤
        2 * H - 2 * k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 * k ≤ 2 * H by omega)
      rw [hm, wt_shift, Nat.add_sub_cancel_left]; exact wt_le_len _ _
    rw [eq]
    have h1 := wt_add (2 * H) (A ^ 2 + 3 ^ k * (2 * A * B)) (3 ^ (2 * k) * v)
    have h2 := wt_add (2 * H) (A ^ 2) (3 ^ k * (2 * A * B))
    have h3 : ((Finset.range (2 * H)).filter fun i => (A ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wA * (wA + 1) := wt_sq (2 * H) k A hA
    have h4 : ((Finset.range (2 * H)).filter fun i => (3 ^ k * (2 * A * B)) / 3 ^ i % 3 ≠ 0).card ≤
        2 * wA * wB := (wt_move k (2 * H) _).trans (wt_cross (2 * H) k k A B hA hB)
    omega
  have hupper :
      ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card + 2 * k ≤
      2 * H + 1 + wD * (wD + 1) + 2 * wD * wC := by
    let s := 2 * k + l
    have hU2 : U < 3 ^ (2 * k) := by rwa [two_mul]
    have hr : U + 3 ^ (2 * k) * C < 3 ^ s := (cat_wt hU2 hC).1
    have hud : D * U < 3 ^ s := by
      have h1 := Nat.mul_lt_mul_of_lt_of_lt hD hU2
      rw [← pow_add] at h1
      exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega))
    let z := (U + 3 ^ (2 * k) * C) ^ 2 + 2 * 3 ^ s * (D * U)
    have hz : z < 3 ^ (2 * s + 1) := by
      rw [pow_succ, mul_comm 2 s, pow_mul]
      dsimp only [z]
      nlinarith only [Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0),
        Nat.mul_lt_mul_of_pos_left hud (show 0 < 3 ^ s by positivity)]
    have hy_eq : y = U + 3 ^ (2 * k) * C + 3 ^ s * D := by
      dsimp only [s]; rw [eR, eU, two_mul]
    have eq : y ^ 2 = z + (3 ^ (2 * s) * D ^ 2 + 3 ^ (s + 2 * k) * (2 * D * C)) := by
      rw [hy_eq, pow_add, mul_comm 2 s, pow_mul (3 : ℕ) s 2]; dsimp only [z]; ring
    rw [eq]
    have h1 := wt_add (2 * H) z (3 ^ (2 * s) * D ^ 2 + 3 ^ (s + 2 * k) * (2 * D * C))
    have h2 := wt_add (2 * H) (3 ^ (2 * s) * D ^ 2) (3 ^ (s + 2 * k) * (2 * D * C))
    have h3 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * s) * D ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wD * (wD + 1) := (wt_move (2 * s) (2 * H) _).trans (wt_sq (2 * H) k D hD)
    have h4 : ((Finset.range (2 * H)).filter fun i => (3 ^ (s + 2 * k) * (2 * D * C)) / 3 ^ i % 3 ≠ 0).card ≤
        2 * wD * wC := (wt_move (s + 2 * k) (2 * H) _).trans (wt_cross (2 * H) k l D C hD hC)
    have h5 := wt_cap hz (2 * H)
    dsimp only [s] at h5; omega
  have hmid :
      ((Finset.range (2 * H)).filter fun i => y ^ 2 / 3 ^ i % 3 ≠ 0).card +
        2 * wA * wD + 2 * wB * wC ≤
      2 * k + (l - k) + 2 + t * (t + 1) := by
    let r := l - k
    let s := 2 * k + l
    have hs : s = 3 * k + r := by dsimp [s, r]; omega
    let mid := 3 ^ r * (2 * A * D) + 2 * B * C
    have hmid_lt : mid < 3 ^ (2 * k + r + 2) := by
      have h1 : A * D < 3 ^ (2 * k) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hA hD
      have h2 : B * C < 3 ^ (2 * k + r) := by
        rw [show 2 * k + r = k + l by dsimp [r]; omega, pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt hB hC
      have h3 : 3 ^ r * (2 * A * D) < 2 * 3 ^ (2 * k + r) := by
        have := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < 2))
          (by positivity : 0 < 3 ^ r)
        rw [show 3 ^ r * (2 * (A * D)) = 3 ^ r * (2 * A * D) by ring,
          show 3 ^ r * (2 * 3 ^ (2 * k)) = 2 * 3 ^ (2 * k + r) by rw [pow_add]; ring] at this
        exact this
      have h4 : 3 ^ (2 * k + r + 2) = 9 * 3 ^ (2 * k + r) := by rw [pow_add]; ring
      have hp0 : 0 < 3 ^ (2 * k + r) := by positivity
      dsimp only [mid]; linarith only [h2, h3, h4, hp0]
    have hy_eq : y = A + 3 ^ k * B + 3 ^ (2 * k) * C + 3 ^ s * D := by
      dsimp only [s]; rw [eR, eU, eV, two_mul]
    have eq : y ^ 2 = 3 ^ (3 * k) * mid +
        (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2 +
         3 ^ k * (2 * A * B) + 3 ^ (2 * k) * (2 * A * C) +
         3 ^ (s + k) * (2 * B * D) + 3 ^ (s + 2 * k) * (2 * C * D)) := by
      have hp1 : 3 ^ (2 * k) = 3 ^ k * 3 ^ k := by rw [two_mul, pow_add]
      have hp2 : 3 ^ s = 3 ^ (3 * k) * 3 ^ r := by rw [hs, pow_add]
      have hp4 : 3 ^ (4 * k) = (3 ^ (2 * k)) ^ 2 := by rw [← pow_mul]; ring_nf
      have hps2 : 3 ^ (2 * s) = (3 ^ s) ^ 2 := by rw [← pow_mul]; ring_nf
      have hps1 : 3 ^ (s + k) = 3 ^ s * 3 ^ k := pow_add _ _ _
      have hps3 : 3 ^ (s + 2 * k) = 3 ^ s * 3 ^ (2 * k) := pow_add _ _ _
      rw [hy_eq, hp4, hps2, hps1, hps3, hp1, hp2]; dsimp only [mid]; ring
    have h0 := (wt_move (3 * k) (2 * H) mid).trans (wt_cap hmid_lt (2 * H))
    have h1 : ((Finset.range (2 * H)).filter fun i => (A ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wA * (wA + 1) := wt_sq (2 * H) k A hA
    have h2 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k) * B ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wB * (wB + 1) := (wt_move (2 * k) (2 * H) _).trans (wt_sq (2 * H) k B hB)
    have h3 : ((Finset.range (2 * H)).filter fun i => (3 ^ (4 * k) * C ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wC * (wC + 1) := (wt_move (4 * k) (2 * H) _).trans (wt_sq (2 * H) l C hC)
    have h4 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * s) * D ^ 2) / 3 ^ i % 3 ≠ 0).card ≤
        wD * (wD + 1) := (wt_move (2 * s) (2 * H) _).trans (wt_sq (2 * H) k D hD)
    have h5 : ((Finset.range (2 * H)).filter fun i => (3 ^ k * (2 * A * B)) / 3 ^ i % 3 ≠ 0).card ≤
        2 * wA * wB := (wt_move k (2 * H) _).trans (wt_cross (2 * H) k k A B hA hB)
    have h6 : ((Finset.range (2 * H)).filter fun i => (3 ^ (2 * k) * (2 * A * C)) / 3 ^ i % 3 ≠ 0).card ≤
        2 * wA * wC := (wt_move (2 * k) (2 * H) _).trans (wt_cross (2 * H) k l A C hA hC)
    have h7 : ((Finset.range (2 * H)).filter fun i => (3 ^ (s + k) * (2 * B * D)) / 3 ^ i % 3 ≠ 0).card ≤
        2 * wB * wD := (wt_move (s + k) (2 * H) _).trans (wt_cross (2 * H) k k B D hB hD)
    have h8 : ((Finset.range (2 * H)).filter fun i => (3 ^ (s + 2 * k) * (2 * C * D)) / 3 ^ i % 3 ≠ 0).card ≤
        2 * wC * wD := (wt_move (s + 2 * k) (2 * H) _).trans (wt_cross (2 * H) l k C D hC hD)
    have t1 := wt_add (2 * H) (3 ^ (3 * k) * mid)
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2 +
       3 ^ k * (2 * A * B) + 3 ^ (2 * k) * (2 * A * C) +
       3 ^ (s + k) * (2 * B * D) + 3 ^ (s + 2 * k) * (2 * C * D))
    have t2 := wt_add (2 * H)
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2 +
       3 ^ k * (2 * A * B) + 3 ^ (2 * k) * (2 * A * C) + 3 ^ (s + k) * (2 * B * D))
      (3 ^ (s + 2 * k) * (2 * C * D))
    have t3 := wt_add (2 * H)
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2 +
       3 ^ k * (2 * A * B) + 3 ^ (2 * k) * (2 * A * C)) (3 ^ (s + k) * (2 * B * D))
    have t4 := wt_add (2 * H)
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2 +
       3 ^ k * (2 * A * B)) (3 ^ (2 * k) * (2 * A * C))
    have t5 := wt_add (2 * H)
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 + 3 ^ (2 * s) * D ^ 2)
      (3 ^ k * (2 * A * B))
    have t6 := wt_add (2 * H)
      (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2) (3 ^ (2 * s) * D ^ 2)
    have t7 := wt_add (2 * H) (A ^ 2 + 3 ^ (2 * k) * B ^ 2) (3 ^ (4 * k) * C ^ 2)
    have t8 := wt_add (2 * H) (A ^ 2) (3 ^ (2 * k) * B ^ 2)
    rw [eq, ht_eq]
    have hsum_all :
        ((Finset.range (2 * H)).filter fun i =>
          (3 ^ (3 * k) * mid + (A ^ 2 + 3 ^ (2 * k) * B ^ 2 + 3 ^ (4 * k) * C ^ 2 +
           3 ^ (2 * s) * D ^ 2 + 3 ^ k * (2 * A * B) + 3 ^ (2 * k) * (2 * A * C) +
           3 ^ (s + k) * (2 * B * D) + 3 ^ (s + 2 * k) * (2 * C * D))) / 3 ^ i % 3 ≠ 0).card ≤
        (2 * k + r + 2) + wA * (wA + 1) + wB * (wB + 1) + wC * (wC + 1) + wD * (wD + 1) +
        2 * wA * wB + 2 * wA * wC + 2 * wB * wD + 2 * wC * wD := by
      linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, t1, t2, t3, t4, t5, t6, t7, t8]
    have hident : wA * (wA + 1) + wB * (wB + 1) + wC * (wC + 1) + wD * (wD + 1) +
        2 * wA * wB + 2 * wA * wC + 2 * wB * wD + 2 * wC * wD + 2 * wA * wD + 2 * wB * wC =
        (wA + wB + wC + wD) * (wA + wB + wC + wD + 1) := by ring
    dsimp only [r] at hsum_all
    linarith only [hsum_all, hident]
  let m := L + 2 * k - (2 * H + 2)
  have hcore : 56 * m ≤ 13 * (t + 1) ^ 2 := by
    by_cases hm0 : m = 0
    · rw [hm0]; omega
    · exact core_opt_sharp ht_eq (by omega) (by omega) (by omega)
  have hd : L ≤ 4 * m + 17 := by dsimp only [m, k, H]; omega
  have ht_le : t ≤ ((Finset.range L).filter fun i => y / 3 ^ i % 3 ≠ 0).card :=
    wt_mono (by dsimp [H]; omega : H ≤ L) y
  have hsq_le : (t + 1) ^ 2 ≤ (((Finset.range L).filter fun i => y / 3 ^ i % 3 ≠ 0).card + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  nlinarith only [hcore, hd, hsq_le]

/-! ### Exact 2-adic lock and 3/4-way repunit factorization -/

private lemma mod16_pow_4 (m : ℕ) : 3 ^ (4 * m) % 16 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  have : (3 ^ 4) % 16 = 1 := by decide
  rw [this, one_pow]; decide

private lemma mod8_pow_2 (k : ℕ) : 3 ^ (2 * k) % 8 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  have : (3 ^ 2) % 8 = 1 := by decide
  rw [this, one_pow]; decide

private lemma even_de_and_parity {k d e : ℕ}
    (hd_lt : d < e) (hfac : 2 * d * e + 1 = (3 ^ (k + k)) ^ 2)
    (hdiff : (e - d) % 18 = 6 ∨ (e - d) % 18 = 12) :
    2 ∣ d ∧ 2 ∣ e ∧ 8 ∣ d * e := by
  have h8 : 3 ^ (k + k) % 8 = 1 := by rw [← two_mul]; exact mod8_pow_2 k
  obtain ⟨t, ht⟩ : 8 ∣ 3 ^ (k + k) - 1 := by omega
  have hT_ge : 1 ≤ 3 ^ (k + k) := Nat.one_le_pow _ _ (by decide)
  have hT_eq : 3 ^ (k + k) = 8 * t + 1 := by omega
  have hmod16 : (3 ^ (k + k)) ^ 2 % 16 = 1 := by
    rw [hT_eq, show (8 * t + 1) ^ 2 = 16 * (4 * t ^ 2 + t) + 1 by ring]; omega
  have h8de : 8 ∣ d * e := by
    have : (2 * (d * e)) % 16 = 0 := by
      have : 2 * (d * e) + 1 = (3 ^ (k + k)) ^ 2 := by linarith only [hfac]
      omega
    omega
  have hsame : d % 2 = e % 2 := by
    have : (e - d) % 2 = 0 := by omega
    omega
  have hd2 : 2 ∣ d := by
    by_contra hodd
    have h1 : d % 2 = 1 := by omega
    have h2 : e % 2 = 1 := by omega
    have hprod : (d * e) % 2 = 1 := by rw [Nat.mul_mod, h1, h2]
    omega
  have he2 : 2 ∣ e := by omega
  exact ⟨hd2, he2, h8de⟩

/-! ### Target hypotheses and main reduction theorem -/

/-- Doubly-even half-length branch (`k = 2 * m`, `n = 4 * m ≥ 96`, total length `8 * m ≥ 192`):
4-way repunit split `d = a1a * a1b * a2 * b`, `16 ∣ d * e`, 7-trit top-down prefix lock,
forbidden `0`/`1`-runs, automaton & quadratic `wt2(u^2)` laws, and sharp 4-block density. -/
def H1 : Prop :=
  ∀ m a1a a1b a2 b e : ℕ,
    let k := 2 * m
    let n := k + k
    let T := 3 ^ n
    let a := a1a * a1b * a2
    let d := a * b
    let u := T - (d + e) / 2
    let t := ((Finset.range n).filter fun i => u / 3 ^ i % 3 ≠ 0).card
    let t2 := ((Finset.range n).filter fun i => u / 3 ^ i % 3 = 2).card
    let ta := ((Finset.range n).filter fun i => (2 * u - 1) / 3 ^ i % 3 ≠ 0).card
    let ts := ((Finset.range n).filter fun i => (u ^ 2 - (T - 1) / 2) / 3 ^ i % 3 ≠ 0).card
    24 ≤ m → 96 ≤ n →
    a1a ∣ 3 ^ m - 1 → a1b ∣ 3 ^ m + 1 → a2 ∣ 3 ^ k + 1 → b ∣ T + 1 →
    T < 200 * a ^ 4 → T < 200 * b ^ 4 → 25 * a ^ 4 < 36 * T ^ 3 → 25 * b ^ 4 < 36 * T ^ 3 →
    292 * T < 1000 * d → 1000 * d < 295 * T → 2 * d * e + 1 = T ^ 2 →
    2 ∣ d → 2 ∣ e → 16 ∣ d * e → ((e - d) % 18 = 6 ∨ (e - d) % 18 = 12) →
    3 ^ 46 ≤ u → (u % 27 = 7 ∨ u % 27 = 20) →
    u / 3 ^ (k - 6) = 540 → (2 * u - 1) / 3 ^ (k - 6) = 1081 →
    3607 * T ≤ 6561 * u ^ 2 → 6561 * u ^ 2 < 3609 * T →
    (∀ i : ℕ, (2 * u - 1) / 3 ^ i % 3 ≤ 1) → (∀ i : ℕ, (T - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1) →
    (∀ j : ℕ, j < n → u ^ 2 / 3 ^ j % 3 ≠ 0) →
    (∀ p q al ah : ℕ, 2 * u - 1 = al + 3 ^ q * ah → al < 3 ^ p → q ≤ n →
      (p = 0 ∧ 3 ≤ q) ∨ (1 ≤ p ∧ 2 * p + 1 ≤ q) → False) →
    (∀ p q al ah : ℕ, 2 * u - 1 = al + (3 ^ q - 3 ^ p) / 2 + 3 ^ q * ah → al < 3 ^ p →
      p ≤ q → q ≤ n → (p = 0 ∧ 5 ≤ q) ∨ (1 ≤ p ∧ 2 * p + 4 ≤ q) → False) →
    ta ≤ 2 * t2 + 1 → 2 * t2 ≤ ta + 2 → n + 2 ≤ 2 ^ (ta + 2) →
    ts ≤ 2 * t2 ^ 2 + 5 * t2 + 3 →
    14 * n ≤ 13 * (t + 1) ^ 2 + 238 →
    False

/-- Singly-even half-length branch (`k = 2 * m + 1`, `n = 4 * m + 2 ≥ 94`, total length `8 * m + 4 ≥ 188`):
3-way repunit split `d = a1 * a2 * b`, `8 ∣ d * e`, exact parity lock `u % 54 ∈ {20, 34}` and
`(e - d) % 36 ∈ {6, 30}`, 7-trit top-down prefix lock, forbidden runs, and weight laws. -/
def H2 : Prop :=
  ∀ m a1 a2 b e : ℕ,
    let k := 2 * m + 1
    let n := k + k
    let T := 3 ^ n
    let a := a1 * a2
    let d := a * b
    let u := T - (d + e) / 2
    let t := ((Finset.range n).filter fun i => u / 3 ^ i % 3 ≠ 0).card
    let t2 := ((Finset.range n).filter fun i => u / 3 ^ i % 3 = 2).card
    let ta := ((Finset.range n).filter fun i => (2 * u - 1) / 3 ^ i % 3 ≠ 0).card
    let ts := ((Finset.range n).filter fun i => (u ^ 2 - (T - 1) / 2) / 3 ^ i % 3 ≠ 0).card
    23 ≤ m → 94 ≤ n →
    a1 ∣ 3 ^ k - 1 → a2 ∣ 3 ^ k + 1 → b ∣ T + 1 →
    T < 200 * a ^ 4 → T < 200 * b ^ 4 → 25 * a ^ 4 < 36 * T ^ 3 → 25 * b ^ 4 < 36 * T ^ 3 →
    292 * T < 1000 * d → 1000 * d < 295 * T → 2 * d * e + 1 = T ^ 2 →
    2 ∣ d → 2 ∣ e → 8 ∣ d * e → ((e - d) % 36 = 6 ∨ (e - d) % 36 = 30) →
    3 ^ 46 ≤ u → (u % 54 = 20 ∨ u % 54 = 34) →
    u / 3 ^ (k - 6) = 540 → (2 * u - 1) / 3 ^ (k - 6) = 1081 →
    3607 * T ≤ 6561 * u ^ 2 → 6561 * u ^ 2 < 3609 * T →
    (∀ i : ℕ, (2 * u - 1) / 3 ^ i % 3 ≤ 1) → (∀ i : ℕ, (T - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1) →
    (∀ j : ℕ, j < n → u ^ 2 / 3 ^ j % 3 ≠ 0) →
    (∀ p q al ah : ℕ, 2 * u - 1 = al + 3 ^ q * ah → al < 3 ^ p → q ≤ n →
      (p = 0 ∧ 3 ≤ q) ∨ (1 ≤ p ∧ 2 * p + 1 ≤ q) → False) →
    (∀ p q al ah : ℕ, 2 * u - 1 = al + (3 ^ q - 3 ^ p) / 2 + 3 ^ q * ah → al < 3 ^ p →
      p ≤ q → q ≤ n → (p = 0 ∧ 5 ≤ q) ∨ (1 ≤ p ∧ 2 * p + 4 ≤ q) → False) →
    ta ≤ 2 * t2 + 1 → 2 * t2 ≤ ta + 2 → n + 2 ≤ 2 ^ (ta + 2) →
    ts ≤ 2 * t2 ^ 2 + 5 * t2 + 3 →
    14 * n ≤ 13 * (t + 1) ^ 2 + 238 →
    False

theorem main : H1 → H2 → OMA.R_oeis_a402459_R3_H2_R1.H1 := by
  intro h1 h2 k a b e n T d u hn93 ha hb ha1 hb1 ha2 hb2 hd_lo hd_hi hfac hdiff hu46 hu27
    husq h2u2 _ _
  by_contra hno
  simp only [not_exists, not_or] at hno
  have ha_dig : ∀ i : ℕ, (2 * u - 1) / 3 ^ i % 3 ≤ 1 := by
    intro i; have := (hno i).1
    have hlt := Nat.mod_lt ((2 * u - 1) / 3 ^ i) (by decide : 0 < 3)
    omega
  have hb_dig : ∀ i : ℕ, (T - 1 - u ^ 2) / 3 ^ i % 3 ≤ 1 := by
    intro i; have := (hno i).2
    have hlt := Nat.mod_lt ((T - 1 - u ^ 2) / 3 ^ i) (by decide : 0 < 3)
    omega
  have hk47 : 47 ≤ k := by omega
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity : 0 < 3 ^ 46) hu46
  have hm : ∀ j < n, 1 ≤ u ^ 2 / 3 ^ j % 3 := (comp_digits_iff husq).mp (fun i _ => hb_dig i)
  have hno0 : ∀ j < n, u ^ 2 / 3 ^ j % 3 ≠ 0 := fun j hj => by have := hm j hj; omega
  obtain ⟨hu540, ha1081, hq_lo, hq_hi⟩ := top_down_prefix_lock hk47 h2u2 husq ha_dig hm
  have hzero_run : ∀ p q al ah : ℕ, 2 * u - 1 = al + 3 ^ q * ah → al < 3 ^ p → q ≤ n →
      (p = 0 ∧ 3 ≤ q) ∨ (1 ≤ p ∧ 2 * p + 1 ≤ q) → False :=
    fun _ _ _ _ he hlo hqn hg => binary_zero_run_forbid hu_pos husq ha_dig hb_dig he hlo hqn hg
  have hone_run : ∀ p q al ah : ℕ, 2 * u - 1 = al + (3 ^ q - 3 ^ p) / 2 + 3 ^ q * ah →
      al < 3 ^ p → p ≤ q → q ≤ n → (p = 0 ∧ 5 ≤ q) ∨ (1 ≤ p ∧ 2 * p + 4 ≤ q) → False :=
    fun _ _ _ _ he hlo hpq hqn hg =>
      binary_one_run_forbid hu_pos husq ha_dig hb_dig he hlo hpq hqn hg
  obtain ⟨haut1, haut2⟩ := wt_a_automaton_bounds hu_pos (by omega : 1 ≤ n) ha_dig
  have hlog := wt_a_log_lower_bound hu_pos husq ha_dig hb_dig
  have hts := ts_le_quadratic_t2 (by omega : 2 ≤ n) hu_pos husq ha_dig hb_dig
  have hfour := dense_four_sharp husq hm
  have hd_lt_e : d < e := by
    have h1 : (1000 * d) ^ 2 < (295 * T) ^ 2 := Nat.pow_lt_pow_left hd_hi (by decide)
    have h2 : 2 * d * d < T ^ 2 := by nlinarith only [h1]
    by_contra hle
    have h3 : 2 * d * e ≤ 2 * d * d := Nat.mul_le_mul_left (2 * d) (by omega)
    omega
  obtain ⟨hd2, he2, h8de⟩ := even_de_and_parity hd_lt_e hfac hdiff
  have ha_split : a ∣ (3 ^ k - 1) * (3 ^ k + 1) := by
    have h3k_ge : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hprod : (3 ^ k - 1) * (3 ^ k + 1) = T - 1 := by
      have : T = 3 ^ k * 3 ^ k := pow_add 3 k k
      zify [h3k_ge, show 1 ≤ T by dsimp [T]; exact Nat.one_le_pow _ _ (by decide)]
      rw [this]; push_cast; ring
    rwa [hprod]
  obtain ⟨a1, a2, ha1_dvd, ha2_dvd, ha_eq⟩ := Nat.dvd_mul.mp ha_split
  rcases Nat.even_or_odd k with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
  · have hk_eq : k = 2 * m := by omega
    subst hk_eq
    have ha1_split : a1 ∣ (3 ^ m - 1) * (3 ^ m + 1) := by
      have h3m_ge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      have hprod : (3 ^ m - 1) * (3 ^ m + 1) = 3 ^ (2 * m) - 1 := by
        zify [h3m_ge, show 1 ≤ 3 ^ (2 * m) by exact Nat.one_le_pow _ _ (by decide)]
        rw [show (3 : ℤ) ^ (2 * m) = (3 : ℤ) ^ m * (3 : ℤ) ^ m by rw [two_mul, pow_add]]
        ring
      rwa [hprod]
    obtain ⟨a1a, a1b, ha1a_dvd, ha1b_dvd, ha1_eq⟩ := Nat.dvd_mul.mp ha1_split
    have h16de : 16 ∣ d * e := by
      have hT16 : T % 16 = 1 := by
        dsimp only [T, n]; rw [show 2 * m + 2 * m = 4 * m by omega]; exact mod16_pow_4 m
      obtain ⟨q, hq⟩ : 16 ∣ T - 1 := by omega
      have hT_ge : 1 ≤ T := Nat.one_le_pow _ _ (by decide)
      have hTeq : T = 16 * q + 1 := by omega
      have h32 : T ^ 2 % 32 = 1 := by
        rw [hTeq, show (16 * q + 1) ^ 2 = 32 * (8 * q ^ 2 + q) + 1 by ring]; omega
      have : (2 * (d * e)) % 32 = 0 := by
        have : 2 * (d * e) + 1 = T ^ 2 := by linarith only [hfac]
        omega
      omega
    have ha_tot : a = a1a * a1b * a2 := by rw [← ha_eq, ← ha1_eq]
    subst ha_tot
    exact h1 m a1a a1b a2 b e (by omega) (by omega) ha1a_dvd ha1b_dvd ha2_dvd hb
      ha1 hb1 ha2 hb2 hd_lo hd_hi hfac hd2 he2 h16de hdiff hu46 hu27 hu540 ha1081
      hq_lo hq_hi ha_dig hb_dig hno0 hzero_run hone_run haut1 haut2 hlog hts hfour
  · subst hm_eq
    obtain ⟨d', hd'⟩ := hd2
    obtain ⟨e', he'⟩ := he2
    have hT16 : T % 16 = 9 := by
      dsimp only [T, n]
      rw [show (2 * m + 1) + (2 * m + 1) = 4 * m + 2 by omega, pow_add, Nat.mul_mod,
        mod16_pow_4 m]
      decide
    obtain ⟨q, hq⟩ : 16 ∣ T - 9 := by omega
    have hT_ge : 9 ≤ T := by
      dsimp only [T, n]
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ ((2 * m + 1) + (2 * m + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hTeq : T = 16 * q + 9 := by omega
    have h32 : T ^ 2 % 32 = 17 := by
      rw [hTeq, show (16 * q + 9) ^ 2 = 32 * (8 * q ^ 2 + 9 * q + 2) + 17 by ring]; omega
    have hde_mod4 : (d' * e') % 4 = 2 := by
      have h8 : 8 * (d' * e') + 1 = T ^ 2 := by
        have : 2 * d * e = 8 * (d' * e') := by rw [hd', he']; ring
        linarith only [this, hfac]
      omega
    have hpar : d' % 2 ≠ e' % 2 := by
      intro hsame
      have h1 : (d' * e') % 4 = (d' % 4 * (e' % 4)) % 4 := Nat.mul_mod d' e' 4
      have h2 := Nat.mod_lt d' (by decide : 0 < 4)
      have h3 := Nat.mod_lt e' (by decide : 0 < 4)
      have hchk : ∀ x ∈ List.range 4, ∀ y ∈ List.range 4, x % 2 = y % 2 → (x * y) % 4 ≠ 2 := by decide
      exact hchk (d' % 4) (List.mem_range.mpr h2) (e' % 4) (List.mem_range.mpr h3) (by omega)
        (by rw [← h1, hde_mod4])
    have hu_even : u % 2 = 0 := by
      have hT2 : T % 2 = 1 := pow3_mod2 n
      have hsum : (d + e) / 2 = d' + e' := by rw [hd', he']; omega
      have hlt : d' + e' < T := by
        have : u = T - (d' + e') := by dsimp [u]; rw [hsum]
        omega
      have hu_eq : u = T - (d' + e') := by dsimp [u]; rw [hsum]
      omega
    have hu54 : u % 54 = 20 ∨ u % 54 = 34 := by
      have h27 : u % 54 % 27 = u % 27 := Nat.mod_mod_of_dvd u (by decide)
      have h2 : u % 54 % 2 = u % 2 := Nat.mod_mod_of_dvd u (by decide)
      omega
    have hdiff36 : (e - d) % 36 = 6 ∨ (e - d) % 36 = 30 := by
      have h4 : (e - d) % 4 = 2 := by
        have : e - d = 2 * (e' - d') := by omega
        omega
      have h18 : (e - d) % 36 % 18 = (e - d) % 18 := Nat.mod_mod_of_dvd (e - d) (by decide)
      have h4' : (e - d) % 36 % 4 = (e - d) % 4 := Nat.mod_mod_of_dvd (e - d) (by decide)
      omega
    subst ha_eq
    exact h2 m a1 a2 b e (by omega) (by omega) ha1_dvd ha2_dvd hb
      ha1 hb1 ha2 hb2 hd_lo hd_hi hfac ⟨d', hd'⟩ ⟨e', he'⟩ h8de hdiff36 hu46 hu54
      hu540 ha1081 hq_lo hq_hi ha_dig hb_dig hno0 hzero_run hone_run haut1 haut2 hlog hts hfour

end OMA.R_oeis_a402459_R3_H2_R1_H1_R1
