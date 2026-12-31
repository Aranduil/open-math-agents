import OMAStatements.S_oeis_a320410_c2
import Mathlib

/-!
Proof of the corrected edition of A320410.

Write `[d0; d1, …]` for continued fractions. Two identities carry the proof. For a positive
integer `c` and a real `τ > 1` put `u = 24c + 1/τ`. Then

  `[1; 1, 1, 5, 1, 1, 1, 24c, τ] = (57u + 37)/(37u + 24)`  and
  `[6; 6, 6, 6c, 4τ] = 4 (57u + 37)/(37u + 24)`.

So multiplying by `4` turns the block of partial quotients `1, 1, 1, 5, 1, 1, 1, 24c` followed by
the complete quotient `τ` into the block `6, 6, 6, 6c` followed by `4τ`.

Existence. Let `A` be the sequence with `A n = 5` for `n ≡ 3 (mod 8)`, `A n = 24 A (n/2)` for
`n ≡ 7 (mod 8)` and `A n = 1` otherwise; it is the sequence of the corrected formula. A real
number `t` with partial quotients `A` exists (`exists_tails`, by a limit of finite continued
fractions along an ultrafilter). The complete quotient of `t` at position `8i` is of the first
form with `c = A (4i+3)`, because `A (8i+7) = 24 A (4i+3)`; so by induction the complete quotient
of `4t` at position `4i` is four times that of `t` at position `8i`, and the partial quotients of
`4t` are `6, 6, 6, 6 A (4i+3)` on the block starting at `4i`, that is `6 A`.

Uniqueness. Let `t` be any constant of the entry with partial quotients `q`. First
`q 0 = q 1 = q 2 = 1` by direct estimates (`start`). Then by strong induction on `i` the complete
quotient of `4t` at `4i` is four times that of `t` at `8i`: the partial quotients of `4t` at
`4i, 4i+1, 4i+2` are `6` since `q` is `1` there (known from earlier blocks), so the second
identity read backwards gives the first form for the complete quotient of `t` at `8i`, with
`c = q (4i+3)` and `τ` a quarter of the complete quotient of `4t` at `4i+4`, which is at least
`6`. Hence `q` is `1, 1, 1, 5, 1, 1, 1, 24 q (4i+3)` on the block starting at `8i` (`blocks`), and
`q = A` (`digits_eq`). Two real numbers with the same positive partial quotients are equal
(`uniq`).
-/

open OMA.S_oeis_a320410_c2 Filter Topology

namespace P320410

/-- One step of the expansion: a complete quotient `d + 1/y` with `y > 1` has partial quotient `d`
and next complete quotient `y`. -/
lemma step {x y : ℝ} {m : ℕ} {d : ℤ} (h : complete x m = d + 1 / y) (hy : 1 < y) :
    quotientAt x m = d ∧ complete x (m + 1) = y := by
  have hy0 : 0 < y := by linarith
  have h1 : 1 / y < 1 := by rw [div_lt_one hy0]; exact hy
  have h0 : 0 < 1 / y := by positivity
  have hf : ⌊complete x m⌋ = d := by
    rw [Int.floor_eq_iff]
    constructor <;> rw [h] <;> linarith
  refine ⟨hf, ?_⟩
  show (complete x m - (⌊complete x m⌋ : ℤ))⁻¹ = y
  rw [hf, h]
  simp

/-- If all partial quotients are positive, the complete quotients obey the usual relation. -/
lemma tails {x : ℝ} (h : ∀ n, 0 < quotientAt x n) (n : ℕ) :
    complete x n = quotientAt x n + 1 / complete x (n + 1) ∧ 1 < complete x (n + 1) := by
  have h1 : 1 ≤ complete x (n + 1) := Int.floor_pos.mp (h (n + 1))
  have e : complete x (n + 1) = (complete x n - (⌊complete x n⌋ : ℤ))⁻¹ := rfl
  have f1 : complete x n - (⌊complete x n⌋ : ℤ) < 1 := by
    have := Int.lt_floor_add_one (complete x n)
    linarith
  have f0 : 0 < complete x n - (⌊complete x n⌋ : ℤ) := by
    rw [e] at h1
    exact inv_pos.mp (by linarith)
  refine ⟨?_, ?_⟩
  · rw [e, one_div, inv_inv]
    unfold quotientAt
    ring
  · rw [e]
    exact (one_lt_inv₀ f0).mpr f1

/-- Finite continued fractions `[b n; b (n+1), …, b (n+k)]`. -/
noncomputable def cf (b : ℕ → ℤ) : ℕ → ℕ → ℝ
  | 0, n => b n
  | k + 1, n => b n + 1 / cf b k (n + 1)

lemma cf_bd (b : ℕ → ℤ) (hb : ∀ n, 1 ≤ b n) (k n : ℕ) :
    (1 : ℝ) ≤ cf b k n ∧ cf b k n ≤ b n + 1 := by
  have hbn : (1 : ℝ) ≤ b n := by exact_mod_cast hb n
  induction k generalizing n with
  | zero => exact ⟨hbn, by simp [cf]⟩
  | succ k ih =>
    obtain ⟨h1, -⟩ := ih (n + 1) (by exact_mod_cast hb (n + 1))
    have h0 : 0 < 1 / cf b k (n + 1) := by positivity
    have h2 : 1 / cf b k (n + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact h1
    constructor <;> simp only [cf] <;> linarith

/-- Every sequence of positive integers is the sequence of partial quotients of a real number;
here in the form of its complete quotients. -/
lemma exists_tails (b : ℕ → ℤ) (hb : ∀ n, 1 ≤ b n) :
    ∃ T : ℕ → ℝ, ∀ n, T n = b n + 1 / T (n + 1) ∧ 1 < T (n + 1) := by
  have key : ∀ n, ∃ x ∈ Set.Icc (1 : ℝ) (b n + 1),
      Tendsto (fun m : ℕ => cf b (m - n) n) (hyperfilter ℕ) (𝓝 x) := by
    intro n
    obtain ⟨x, hx, hle⟩ := isCompact_Icc.ultrafilter_le_nhds
      ((hyperfilter ℕ).map (fun m : ℕ => cf b (m - n) n)) (by
        rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
        exact Filter.univ_mem' fun m : ℕ => cf_bd b hb (m - n) n)
    exact ⟨x, hx, hle⟩
  choose T hT1 hT2 using key
  have rel : ∀ n, T n = b n + 1 / T (n + 1) := by
    intro n
    have hne : T (n + 1) ≠ 0 := by have := (hT1 (n + 1)).1; linarith
    have ht : Tendsto (fun m : ℕ => (b n : ℝ) + 1 / cf b (m - (n + 1)) (n + 1)) (hyperfilter ℕ)
        (𝓝 (b n + 1 / T (n + 1))) :=
      (tendsto_const_nhds.div (hT2 (n + 1)) hne).const_add _
    have he : (fun m : ℕ => cf b (m - n) n) =ᶠ[(hyperfilter ℕ : Filter ℕ)]
        fun m : ℕ => (b n : ℝ) + 1 / cf b (m - (n + 1)) (n + 1) := by
      have hev : ∀ᶠ m in atTop, n < m := eventually_gt_atTop n
      filter_upwards [Nat.hyperfilter_le_atTop hev] with m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = n + 1 + k := ⟨m - (n + 1), by omega⟩
      have e1 : n + 1 + k - n = k + 1 := by omega
      have e2 : n + 1 + k - (n + 1) = k := by omega
      rw [e1, e2]
      rfl
    exact tendsto_nhds_unique ((hT2 n).congr' he) ht
  refine ⟨T, fun n => ⟨rel n, ?_⟩⟩
  have h1 : (1 : ℝ) ≤ b (n + 1) := by exact_mod_cast hb (n + 1)
  have h2 : 0 < 1 / T (n + 1 + 1) := by
    have := (hT1 (n + 1 + 1)).1
    positivity
  rw [rel (n + 1)]
  linarith

/-- The complete quotients of the first term of such a sequence are the sequence. -/
lemma digits_of_tails {b : ℕ → ℤ} {T : ℕ → ℝ}
    (hT : ∀ n, T n = b n + 1 / T (n + 1) ∧ 1 < T (n + 1)) (n : ℕ) :
    complete (T 0) n = T n ∧ quotientAt (T 0) n = b n := by
  have hc : complete (T 0) n = T n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨e, h1⟩ := hT n
      exact (step (ih.trans e) h1).2
  obtain ⟨e, h1⟩ := hT n
  exact ⟨hc, (step (hc.trans e) h1).1⟩

/-- Two such sequences with the same partial quotients start with the same number. -/
lemma uniq {b : ℕ → ℤ} (hb : ∀ n, 1 ≤ b n) {T S : ℕ → ℝ}
    (hT : ∀ n, T n = b n + 1 / T (n + 1) ∧ 1 < T (n + 1))
    (hS : ∀ n, S n = b n + 1 / S (n + 1) ∧ 1 < S (n + 1)) : T 0 = S 0 := by
  have bound : ∀ k n, |T n - S n| ≤ (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro n
      obtain ⟨e1, h1⟩ := hT n
      obtain ⟨e2, h2⟩ := hS n
      have a1 : 0 < 1 / T (n + 1) := by positivity
      have a2 : 1 / T (n + 1) < 1 := by rw [div_lt_one (by linarith)]; exact h1
      have a3 : 0 < 1 / S (n + 1) := by positivity
      have a4 : 1 / S (n + 1) < 1 := by rw [div_lt_one (by linarith)]; exact h2
      rw [e1, e2, abs_le, pow_zero]
      constructor <;> linarith
    | succ k ih =>
      intro n
      obtain ⟨e1, -⟩ := hT n
      obtain ⟨e2, -⟩ := hS n
      obtain ⟨e3, -⟩ := hT (n + 1)
      obtain ⟨e4, -⟩ := hS (n + 1)
      obtain ⟨-, h5⟩ := hT (n + 1)
      obtain ⟨-, h6⟩ := hS (n + 1)
      have hb1 : (1 : ℝ) ≤ b (n + 1) := by exact_mod_cast hb (n + 1)
      have p1 : 2 ≤ (b (n + 1) : ℝ) * T (n + 1 + 1) + 1 := by nlinarith
      have p2 : 2 ≤ (b (n + 1) : ℝ) * S (n + 1 + 1) + 1 := by nlinarith
      have key : T n - S n = (T (n + 1 + 1) - S (n + 1 + 1)) /
          (((b (n + 1) : ℝ) * T (n + 1 + 1) + 1) * ((b (n + 1) : ℝ) * S (n + 1 + 1) + 1)) := by
        have q1 : (b (n + 1) : ℝ) * T (n + 1 + 1) + 1 ≠ 0 := by linarith
        have q2 : (b (n + 1) : ℝ) * S (n + 1 + 1) + 1 ≠ 0 := by linarith
        have q3 : T (n + 1 + 1) ≠ 0 := by linarith
        have q4 : S (n + 1 + 1) ≠ 0 := by linarith
        have r1 : T (n + 1) = ((b (n + 1) : ℝ) * T (n + 1 + 1) + 1) / T (n + 1 + 1) := by
          rw [e3]; field_simp
        have r2 : S (n + 1) = ((b (n + 1) : ℝ) * S (n + 1 + 1) + 1) / S (n + 1 + 1) := by
          rw [e4]; field_simp
        rw [e1, e2, r1, r2]
        field_simp
        ring
      rw [key, abs_div, pow_succ]
      have hden : 4 ≤ |((b (n + 1) : ℝ) * T (n + 1 + 1) + 1) *
          ((b (n + 1) : ℝ) * S (n + 1 + 1) + 1)| := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith
      have hnum := ih (n + 1 + 1)
      rw [div_le_iff₀ (by linarith)]
      have hk : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      nlinarith
  by_contra hne
  have hpos : 0 < |T 0 - S 0| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 4 : ℝ) < 1)
  exact absurd (bound k 0) (not_le.mpr hk)

/-- The sequence of the entry. -/
def A (n : ℕ) : ℤ :=
  if n % 8 = 3 then 5 else if n % 8 = 7 then 24 * A (n / 2) else 1
decreasing_by omega

lemma A_pos (n : ℕ) : 1 ≤ A n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [A]
    split_ifs with h1 h2
    · norm_num
    · have := ih (n / 2) (by omega)
      linarith
    · norm_num

lemma A_small (n : ℕ) (h : n % 4 ≠ 3) : A n = 1 := by
  rw [A, if_neg (by omega), if_neg (by omega)]

lemma A_three (n : ℕ) (h : n % 8 = 3) : A n = 5 := by
  rw [A, if_pos h]

lemma A_seven (i : ℕ) : A (8 * i + 7) = 24 * A (4 * i + 3) := by
  rw [A, if_neg (by omega), if_pos (by omega)]
  have : (8 * i + 7) / 2 = 4 * i + 3 := by omega
  rw [this]

lemma A_hit (k n : ℕ) (h : (n + 1) % 2 ^ (k + 3) = 2 ^ (k + 2)) : A n = 5 * 24 ^ k := by
  induction k generalizing n with
  | zero =>
    norm_num at h
    rw [A_three n (by omega)]
    norm_num
  | succ k ih =>
    have hQ : 0 < 2 ^ k := by positivity
    have e1 : 2 ^ (k + 1 + 3) = 16 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 1 + 2) = 8 * 2 ^ k := by ring
    have e3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
    have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [e1, e2] at h
    have hd := Nat.div_add_mod (n + 1) (16 * 2 ^ k)
    rw [h] at hd
    generalize (n + 1) / (16 * 2 ^ k) = j at hd
    generalize 2 ^ k = Q at *
    have hm : 16 * Q * j = 16 * (Q * j) := by ring
    rw [hm] at hd
    obtain ⟨m, hQj⟩ : ∃ m, Q * j = m := ⟨_, rfl⟩
    rw [hQj] at hd
    obtain ⟨i, rfl⟩ : ∃ i, n = 8 * i + 7 := ⟨n / 8, by omega⟩
    rw [A_seven, ih (4 * i + 3) (by
      rw [e3, e4]
      have : 4 * i + 3 + 1 = 4 * Q + 8 * Q * j := by
        have : 8 * Q * j = 8 * m := by rw [← hQj]; ring
        omega
      rw [this, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega))]
    ring

lemma A_hit_exists (n : ℕ) (h : n % 4 = 3) : ∃ k : ℕ, (n + 1) % 2 ^ (k + 3) = 2 ^ (k + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h3 : n % 8 = 3
    · exact ⟨0, by norm_num; omega⟩
    · obtain ⟨k, hk⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      have e1 : 2 ^ (k + 1 + 3) = 16 * 2 ^ k := by ring
      have e2 : 2 ^ (k + 1 + 2) = 8 * 2 ^ k := by ring
      have e3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
      have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      have hQ : 0 < 2 ^ k := by positivity
      rw [e3, e4] at hk
      rw [e1, e2]
      have hd := Nat.div_add_mod (n / 2 + 1) (8 * 2 ^ k)
      rw [hk] at hd
      generalize (n / 2 + 1) / (8 * 2 ^ k) = j at hd
      generalize 2 ^ k = Q at *
      have : n + 1 = 8 * Q + 16 * Q * j := by
        have e5 : 8 * Q * j = 8 * (Q * j) := by ring
        have e6 : 16 * Q * j = 16 * (Q * j) := by ring
        rw [e5] at hd
        rw [e6]
        generalize Q * j = m at *
        omega
      rw [this, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)

lemma A_miss (n : ℕ) (h : ¬ ∃ k : ℕ, (n + 1) % 2 ^ (k + 3) = 2 ^ (k + 2)) : A n = 1 :=
  A_small n fun h4 => h (A_hit_exists n h4)

/-- The first block identity: the number `(57u + 37)/(37u + 24)` with `u = 24c + 1/τ` has partial
quotients `1, 1, 1, 5, 1, 1, 1, 24c` and then the complete quotient `τ`. -/
lemma blockT (x : ℝ) (m : ℕ) (u τ : ℝ) (c : ℤ) (hc : 1 ≤ c) (hτ : 1 < τ)
    (hu : u = 24 * c + 1 / τ) (h : complete x m = (57 * u + 37) / (37 * u + 24)) :
    quotientAt x m = 1 ∧ quotientAt x (m + 1) = 1 ∧ quotientAt x (m + 2) = 1 ∧
    quotientAt x (m + 3) = 5 ∧ quotientAt x (m + 4) = 1 ∧ quotientAt x (m + 5) = 1 ∧
    quotientAt x (m + 6) = 1 ∧ quotientAt x (m + 7) = 24 * c ∧ complete x (m + 8) = τ := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hτ0 : 0 < 1 / τ := by positivity
  have hu0 : 24 ≤ u := by rw [hu]; linarith
  have hu1 : 0 < u := by linarith
  obtain ⟨q0, h1⟩ := step (x := x) (m := m) (d := 1) (y := (37 * u + 24) / (20 * u + 13))
    (by rw [h]; push_cast; field_simp; ring) (by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨q1, h2⟩ := step (x := x) (m := m + 1) (d := 1) (y := (20 * u + 13) / (17 * u + 11))
    (by rw [h1]; push_cast; field_simp; ring) (by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨q2, h3⟩ := step (x := x) (m := m + 2) (d := 1) (y := (17 * u + 11) / (3 * u + 2))
    (by rw [h2]; push_cast; field_simp; ring) (by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨q3, h4⟩ := step (x := x) (m := m + 3) (d := 5) (y := (3 * u + 2) / (2 * u + 1))
    (by rw [h3]; push_cast; field_simp; ring) (by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨q4, h5⟩ := step (x := x) (m := m + 4) (d := 1) (y := (2 * u + 1) / (u + 1))
    (by rw [h4]; push_cast; field_simp; ring) (by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨q5, h6⟩ := step (x := x) (m := m + 5) (d := 1) (y := (u + 1) / u)
    (by rw [h5]; push_cast; field_simp; ring) (by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨q6, h7⟩ := step (x := x) (m := m + 6) (d := 1) (y := u)
    (by rw [h6]; push_cast; field_simp) (by linarith)
  obtain ⟨q7, h8⟩ := step (x := x) (m := m + 7) (d := 24 * c) (y := τ)
    (by rw [h7, hu]; push_cast; ring) hτ
  exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, h8⟩

/-- The second block identity: four times that number has partial quotients `6, 6, 6, 6c` and then
the complete quotient `4τ`. -/
lemma blockY (x : ℝ) (m : ℕ) (u τ : ℝ) (c : ℤ) (hc : 1 ≤ c) (hτ : 1 < τ)
    (hu : u = 24 * c + 1 / τ) (h : complete x m = 4 * ((57 * u + 37) / (37 * u + 24))) :
    quotientAt x m = 6 ∧ quotientAt x (m + 1) = 6 ∧ quotientAt x (m + 2) = 6 ∧
    quotientAt x (m + 3) = 6 * c ∧ complete x (m + 4) = 4 * τ := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hτ0 : 0 < 1 / τ := by positivity
  have hu0 : 24 ≤ u := by rw [hu]; linarith
  have hu1 : 0 < u := by linarith
  obtain ⟨q0, h1⟩ := step (x := x) (m := m) (d := 6) (y := (37 * u + 24) / (6 * u + 4))
    (by rw [h]; push_cast; field_simp; ring) (by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨q1, h2⟩ := step (x := x) (m := m + 1) (d := 6) (y := (6 * u + 4) / u)
    (by rw [h1]; push_cast; field_simp; ring) (by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨q2, h3⟩ := step (x := x) (m := m + 2) (d := 6) (y := u / 4)
    (by rw [h2]; push_cast; field_simp) (by linarith)
  obtain ⟨q3, h4⟩ := step (x := x) (m := m + 3) (d := 6 * c) (y := 4 * τ)
    (by rw [h3, hu]; push_cast; field_simp; ring) (by linarith)
  exact ⟨q0, q1, q2, q3, h4⟩

/-- Closed form of eight steps of the relation with partial quotients `1, 1, 1, 5, 1, 1, 1`. -/
lemma chainT (t0 t1 t2 t3 t4 t5 t6 u : ℝ) (hu : 0 < u)
    (e6 : t6 = 1 + 1 / u) (e5 : t5 = 1 + 1 / t6) (e4 : t4 = 1 + 1 / t5) (e3 : t3 = 5 + 1 / t4)
    (e2 : t2 = 1 + 1 / t3) (e1 : t1 = 1 + 1 / t2) (e0 : t0 = 1 + 1 / t1) :
    t0 = (57 * u + 37) / (37 * u + 24) := by
  have r6 : t6 = (u + 1) / u := by rw [e6]; field_simp
  have r5 : t5 = (2 * u + 1) / (u + 1) := by rw [e5, r6]; field_simp; ring
  have r4 : t4 = (3 * u + 2) / (2 * u + 1) := by rw [e4, r5]; field_simp; ring
  have r3 : t3 = (17 * u + 11) / (3 * u + 2) := by rw [e3, r4]; field_simp; ring
  have r2 : t2 = (20 * u + 13) / (17 * u + 11) := by rw [e2, r3]; field_simp; ring
  have r1 : t1 = (37 * u + 24) / (20 * u + 13) := by rw [e1, r2]; field_simp; ring
  rw [e0, r1]; field_simp; ring

/-- Closed form of four steps of the relation with partial quotients `6, 6, 6`. -/
lemma chainY (y0 y1 y2 u : ℝ) (hu : 0 < u)
    (e2 : y2 = 6 + 1 / (u / 4)) (e1 : y1 = 6 + 1 / y2) (e0 : y0 = 6 + 1 / y1) :
    y0 = 4 * ((57 * u + 37) / (37 * u + 24)) := by
  have r2 : y2 = (6 * u + 4) / u := by rw [e2]; field_simp
  have r1 : y1 = (37 * u + 24) / (6 * u + 4) := by rw [e1, r2]; field_simp; ring
  rw [e0, r1]; field_simp; ring

/-- The first three partial quotients of a constant of the entry are `1`. -/
lemma start (q0 q1 q2 : ℤ) (h0 : 1 ≤ q0) (h1 : 1 ≤ q1) (h2 : 1 ≤ q2) (T1 T2 T3 Y1 Y2 : ℝ)
    (hT1 : 1 < T1) (hT2 : 1 < T2) (hT3 : 1 < T3) (hY1 : 1 < Y1) (hY2 : 1 < Y2)
    (e : 4 * ((q0 : ℝ) + 1 / T1) = 6 * q0 + 1 / Y1) (eT1 : T1 = q1 + 1 / T2)
    (eT2 : T2 = q2 + 1 / T3) (eY1 : Y1 = 6 * q1 + 1 / Y2) : q0 = 1 ∧ q1 = 1 ∧ q2 = 1 := by
  have a1 : 0 < 1 / T1 := by positivity
  have a2 : 1 / T1 < 1 := by rw [div_lt_one (by linarith)]; exact hT1
  have a3 : 0 < 1 / Y1 := by positivity
  have a4 : 0 < 1 / T2 := by positivity
  have a5 : 0 < 1 / T3 := by positivity
  have a6 : 0 < 1 / Y2 := by positivity
  have r0 : q0 = 1 := by
    have : (q0 : ℝ) < 2 := by linarith
    have : q0 < 2 := by exact_mod_cast this
    omega
  subst r0
  push_cast at e
  have r1 : q1 = 1 := by
    by_contra hne
    have : (2 : ℝ) ≤ q1 := by exact_mod_cast (show (2 : ℤ) ≤ q1 by omega)
    have h2T : 2 ≤ T1 := by linarith
    have : 1 / T1 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2T
    linarith
  subst r1
  push_cast at eT1 eY1
  have r2 : q2 = 1 := by
    by_contra hne
    have : (2 : ℝ) ≤ q2 := by exact_mod_cast (show (2 : ℤ) ≤ q2 by omega)
    have h2T : 2 ≤ T2 := by linarith
    have b1 : 1 / T2 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2T
    have b2 : T1 ≤ 3 / 2 := by linarith
    have b3 : 2 / 3 ≤ 1 / T1 := by rw [le_div_iff₀ (by linarith)]; linarith
    have b4 : (6 : ℝ) ≤ Y1 := by linarith
    have b5 : 1 / Y1 ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) b4
    linarith
  exact ⟨rfl, rfl, r2⟩

/-- The block structure of the partial quotients of a constant of the entry. -/
lemma blocks {t : ℝ} (hpos : ∀ n, 0 < quotientAt t n)
    (hsix : ∀ n, quotientAt (4 * t) n = 6 * quotientAt t n) (i : ℕ) :
    complete (4 * t) (4 * i) = 4 * complete t (8 * i) ∧
    (quotientAt t (8 * i) = 1 ∧ quotientAt t (8 * i + 1) = 1 ∧ quotientAt t (8 * i + 2) = 1 ∧
      quotientAt t (8 * i + 3) = 5 ∧ quotientAt t (8 * i + 4) = 1 ∧
      quotientAt t (8 * i + 5) = 1 ∧ quotientAt t (8 * i + 6) = 1 ∧
      quotientAt t (8 * i + 7) = 24 * quotientAt t (4 * i + 3)) ∧
    complete (4 * t) (4 * i + 4) = 4 * complete t (8 * i + 8) := by
  have hT := tails hpos
  have hpos4 : ∀ n, 0 < quotientAt (4 * t) n := by
    intro n
    rw [hsix]
    have := hpos n
    omega
  have hY : ∀ n, complete (4 * t) n = 6 * (quotientAt t n : ℝ) + 1 / complete (4 * t) (n + 1) ∧
      1 < complete (4 * t) (n + 1) := by
    intro n
    obtain ⟨e, h⟩ := tails hpos4 n
    rw [hsix] at e
    push_cast at e
    exact ⟨e, h⟩
  have hq : ∀ n, (1 : ℝ) ≤ quotientAt t n := fun n => by exact_mod_cast hpos n
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hC : complete (4 * t) (4 * i) = 4 * complete t (8 * i) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rfl
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        obtain ⟨-, -, h3⟩ := ih j (by omega)
        exact h3
    have h123 : quotientAt t (4 * i) = 1 ∧ quotientAt t (4 * i + 1) = 1 ∧
        quotientAt t (4 * i + 2) = 1 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · obtain ⟨eT0, gT1⟩ := hT 0
        obtain ⟨eT1, gT2⟩ := hT 1
        obtain ⟨eT2, gT3⟩ := hT 2
        obtain ⟨eY0, gY1⟩ := hY 0
        obtain ⟨eY1, gY2⟩ := hY 1
        exact start _ _ _ (hpos 0) (hpos 1) (hpos 2) _ _ _ _ _ gT1 gT2 gT3 gY1 gY2
          (by rw [← eT0, ← eY0]; rfl) eT1 eT2 eY1
      · obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
        · obtain ⟨-, ⟨b0, b1, b2, -⟩, -⟩ := ih j (by omega)
          have e : 4 * (2 * j) = 8 * j := by ring
          rw [e]
          exact ⟨b0, b1, b2⟩
        · obtain ⟨-, ⟨-, -, -, -, b4, b5, b6, -⟩, -⟩ := ih j (by omega)
          have e : 4 * (2 * j + 1) = 8 * j + 4 := by ring
          rw [e]
          exact ⟨b4, b5, b6⟩
    obtain ⟨g0, g1, g2⟩ := h123
    obtain ⟨eY0, -⟩ := hY (4 * i)
    obtain ⟨eY1, -⟩ := hY (4 * i + 1)
    obtain ⟨eY2, -⟩ := hY (4 * i + 2)
    obtain ⟨eY3, gY4⟩ := hY (4 * i + 3)
    obtain ⟨eY4, gY5⟩ := hY (4 * i + 4)
    rw [g0] at eY0
    rw [g1] at eY1
    rw [g2] at eY2
    push_cast at eY0 eY1 eY2
    have hy4 : 6 ≤ complete (4 * t) (4 * i + 4) := by
      have := hq (4 * i + 4)
      have : 0 < 1 / complete (4 * t) (4 * i + 4 + 1) := by positivity
      linarith
    have hτ : 1 < complete (4 * t) (4 * i + 4) / 4 := by linarith
    have hu : 24 * (quotientAt t (4 * i + 3) : ℝ) + 1 / (complete (4 * t) (4 * i + 4) / 4) =
        24 * ((quotientAt t (4 * i + 3) : ℤ) : ℝ) + 1 / (complete (4 * t) (4 * i + 4) / 4) := rfl
    have hu0 : 0 < 24 * (quotientAt t (4 * i + 3) : ℝ) +
        1 / (complete (4 * t) (4 * i + 4) / 4) := by
      have := hq (4 * i + 3)
      have : 0 < 1 / (complete (4 * t) (4 * i + 4) / 4) := by positivity
      linarith
    have hne : complete (4 * t) (4 * i + 4) ≠ 0 := by linarith
    have eY3' : complete (4 * t) (4 * i + 3) = 6 * (quotientAt t (4 * i + 3) : ℝ) +
        1 / complete (4 * t) (4 * i + 4) := eY3
    have hw : complete (4 * t) (4 * i + 3) = (24 * (quotientAt t (4 * i + 3) : ℝ) +
        1 / (complete (4 * t) (4 * i + 4) / 4)) / 4 := by
      rw [eY3']; field_simp; ring
    have eY2' : complete (4 * t) (4 * i + 2) = 6 + 1 / complete (4 * t) (4 * i + 3) := by
      rw [eY2]; norm_num
    have eY1' : complete (4 * t) (4 * i + 1) = 6 + 1 / complete (4 * t) (4 * i + 2) := by
      rw [eY1]; norm_num
    have eY0' : complete (4 * t) (4 * i) = 6 + 1 / complete (4 * t) (4 * i + 1) := by
      rw [eY0]; norm_num
    rw [hw] at eY2'
    have hclosed := chainY (complete (4 * t) (4 * i)) (complete (4 * t) (4 * i + 1))
      (complete (4 * t) (4 * i + 2)) _ hu0 eY2' eY1' eY0'
    have hx : complete t (8 * i) = (57 * (24 * (quotientAt t (4 * i + 3) : ℝ) +
        1 / (complete (4 * t) (4 * i + 4) / 4)) + 37) / (37 * (24 * (quotientAt t (4 * i + 3) : ℝ) +
        1 / (complete (4 * t) (4 * i + 4) / 4)) + 24) := by
      rw [hC] at hclosed
      linarith
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
      blockT t (8 * i) _ _ _ (hpos (4 * i + 3)) hτ hu hx
    refine ⟨hC, ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩, ?_⟩
    rw [c8]
    ring

lemma digits_eq {t : ℝ} (hpos : ∀ n, 0 < quotientAt t n)
    (hsix : ∀ n, quotientAt (4 * t) n = 6 * quotientAt t n) (n : ℕ) : quotientAt t n = A n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 8 ∧ n = 8 * i + j := ⟨n / 8, n % 8, by omega, by omega⟩
    obtain ⟨-, ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩, -⟩ := blocks hpos hsix i
    interval_cases j
    · rw [A_small _ (by omega)]; exact c0
    · rw [A_small _ (by omega)]; exact c1
    · rw [A_small _ (by omega)]; exact c2
    · rw [A_three _ (by omega)]; exact c3
    · rw [A_small _ (by omega)]; exact c4
    · rw [A_small _ (by omega)]; exact c5
    · rw [A_small _ (by omega)]; exact c6
    · rw [A_seven, c7, ih (4 * i + 3) (by omega)]

/-- A constant of the entry exists. -/
lemma exists_const : ∃ t : ℝ, IsConstant t ∧ ∀ n, quotientAt t n = A n := by
  obtain ⟨T, hT⟩ := exists_tails A A_pos
  have hd := digits_of_tails hT
  have hblock : ∀ i, complete (4 * T 0) (4 * i) = 4 * T (8 * i) ∧
      quotientAt (4 * T 0) (4 * i) = 6 ∧ quotientAt (4 * T 0) (4 * i + 1) = 6 ∧
      quotientAt (4 * T 0) (4 * i + 2) = 6 ∧
      quotientAt (4 * T 0) (4 * i + 3) = 6 * A (4 * i + 3) := by
    have hstep : ∀ i, complete (4 * T 0) (4 * i) = 4 * T (8 * i) →
        (quotientAt (4 * T 0) (4 * i) = 6 ∧ quotientAt (4 * T 0) (4 * i + 1) = 6 ∧
        quotientAt (4 * T 0) (4 * i + 2) = 6 ∧
        quotientAt (4 * T 0) (4 * i + 3) = 6 * A (4 * i + 3)) ∧
        complete (4 * T 0) (4 * (i + 1)) = 4 * T (8 * (i + 1)) := by
      intro i hi
      obtain ⟨e0, -⟩ := hT (8 * i)
      obtain ⟨e1, -⟩ := hT (8 * i + 1)
      obtain ⟨e2, -⟩ := hT (8 * i + 2)
      obtain ⟨e3, -⟩ := hT (8 * i + 3)
      obtain ⟨e4, -⟩ := hT (8 * i + 4)
      obtain ⟨e5, -⟩ := hT (8 * i + 5)
      obtain ⟨e6, -⟩ := hT (8 * i + 6)
      obtain ⟨e7, g8⟩ := hT (8 * i + 7)
      rw [A_small _ (by omega)] at e0 e1 e2 e4 e5 e6
      rw [A_three _ (by omega)] at e3
      rw [A_seven] at e7
      push_cast at e0 e1 e2 e3 e4 e5 e6 e7
      have hc : (1 : ℝ) ≤ A (4 * i + 3) := by exact_mod_cast A_pos (4 * i + 3)
      have hu0 : 0 < T (8 * i + 7) := by
        have : 0 < 1 / T (8 * i + 7 + 1) := by positivity
        linarith
      have hclosed := chainT _ _ _ _ _ _ _ _ hu0 e6 e5 e4 e3 e2 e1 e0
      obtain ⟨c0, c1, c2, c3, c4⟩ := blockY (4 * T 0) (4 * i) (T (8 * i + 7)) (T (8 * i + 8))
        (A (4 * i + 3)) (A_pos _) g8 e7 (by rw [hi, hclosed])
      exact ⟨⟨c0, c1, c2, c3⟩, c4⟩
    intro i
    have hC : complete (4 * T 0) (4 * i) = 4 * T (8 * i) := by
      induction i with
      | zero => rfl
      | succ i ih => exact (hstep i ih).2
    exact ⟨hC, (hstep i hC).1⟩
  refine ⟨T 0, ⟨fun n => ?_, fun n => ?_⟩, fun n => (hd n).2⟩
  · rw [(hd n).2]
    have := A_pos n
    omega
  · rw [(hd n).2]
    obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 4 ∧ n = 4 * i + j := ⟨n / 4, n % 4, by omega, by omega⟩
    obtain ⟨-, c0, c1, c2, c3⟩ := hblock i
    interval_cases j
    · rw [A_small _ (by omega)]; exact c0
    · rw [A_small _ (by omega)]; exact c1
    · rw [A_small _ (by omega)]; exact c2
    · exact c3

end P320410

theorem OMA.solution : type_of% @OMA.S_oeis_a320410_c2.main := by
  obtain ⟨t0, h0, hA0⟩ := P320410.exists_const
  have key : ∀ t, IsConstant t → ∀ n, quotientAt t n = P320410.A n :=
    fun t ht => P320410.digits_eq ht.1 ht.2
  refine ⟨⟨t0, h0, fun t ht => ?_⟩, fun t ht => ⟨fun k n h => ?_, fun n h => ?_⟩⟩
  · have h1 : ∀ n, complete t n = P320410.A n + 1 / complete t (n + 1) ∧
        1 < complete t (n + 1) := fun n => by
      have := P320410.tails ht.1 n
      rwa [key t ht] at this
    have h2 : ∀ n, complete t0 n = P320410.A n + 1 / complete t0 (n + 1) ∧
        1 < complete t0 (n + 1) := fun n => by
      have := P320410.tails h0.1 n
      rwa [hA0] at this
    exact P320410.uniq P320410.A_pos h1 h2
  · rw [key t ht, P320410.A_hit k n h]
  · rw [key t ht, P320410.A_miss n h]
