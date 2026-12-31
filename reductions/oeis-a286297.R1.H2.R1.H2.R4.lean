import OMAReductions.R_oeis_a286297_R1_H2_R1

-- Reduction oeis-a286297.R1.H2.R1.H2.R4 of the higher-value step
-- Credit: @Magicalliuning
-- Liuning Peng with Antigravity (Gemini)

/-!
# Residue-class balance for two omitted columns and positive-slope test for one

For a value `v ≥ 2` and ray-indexed rows `r i` (`i = row + column`), suppose two
distinct columns `c < e` omit `v`, with spacing `d = (e - c).toNat > 0`.
Write `U i` for `i + J < r i + C` (with `J = (-c).toNat`, `C = c.toNat`),
and `M x`, `Y x` for the row and opposite-label indicators of the `U`-marks.

Combining `exact_tail_Y` and `shifted_tail_Y` yields a cutoff `H` and a
`d`-periodic signature `s : ℕ → ℕ` with `s q ≤ 2` such that for all `x ≥ H`:
- `U'(x) = M'(x) + Y'(x)`,
- `U'(x + d) + Y'(x) = s (x % d)`,
- `M'(x + d) + Y'(x) + Y'(x + d) = s (x % d)`.

Summing over residue classes mod `d` gives `U_cnt(N) + Y_cnt(N) = (S/d) N + O(1)`
where `S = ∑_{q < d} s q`, hence `P(n) + R(n) = (S/d) n^2 + O(n)` for the
quadratic hinge sums `P, Q, R`. Together with the exact tail `P = Q + R + O(n)`
and the parent projection inequalities (`Q + 2R = n^2 + o(n^2)` and
`P = (√2/2) n^2 + o(n^2)`), this forces `S = d` (equivalently
`#{q : s q = 0} = #{q : s q = 2}`), bounded complementary discrepancy
`|U_cnt(N) + Y_cnt(N) - N| ≤ K` (equivalently `|Y_cnt(N) - R_cnt(N)| ≤ K`),
bounded tilt `|M_cnt(N) + 2 Y_cnt(N) - N| ≤ K`, and an exact positive integer
slope `q ≥ 1` for the truncated flux `F_c(n) = q n + O(1)`.

As a corollary, for every spacing `d ∈ {1, 2, 3}` we prove `#{s = 0} = 0`
(via the `M`-density bound `10 * #{s = 0} < 3 * d` coming from `√2 > 7/5`),
forcing `s ≡ 1` and forbidding two right marks at spacing `d` past `H`
(`¬(¬U x ∧ ¬U (x + d))`) with no monotonicity assumption on `r i - i`. We also
prove residue rigidity on all `s = 0` classes (`¬U ∧ ¬M ∧ ¬Y`) and `s = 2`
classes (`U ∧ ¬M ∧ Y`), and show that in any single-omission exact tail, the
integer slope of the shifted flux is strictly positive (`1 ≤ q`), strengthening
the arbitrary-slope test of `R1.H2.R1.H2.R3`.

Both hypotheses `H1` and `H2` remain OPEN. No pending file is imported.
-/

namespace OMA.R_oeis_a286297_R1_H2_R1_H2_R4
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

private lemma split_bound (G : ℕ → ℝ) (A : ℝ) (_ha : 0 ≤ A)
    (h : ∀ n : ℕ, 24 ≤ n → ∃ i j : ℕ, i + j ≤ n ∧ 3 * i ≤ 2 * n ∧ 3 * j ≤ 2 * n ∧
      |G n| ≤ |G i| + |G j| + A * n)
    (h0 : G 0 = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |G n| ≤ ε * n^2 + B * n := by
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * A / ε)
  let B := ∑ n ∈ range (K + 24), |G n|
  have hb : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B, hb, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < K + 24
    · by_cases hz : n = 0
      · simp [hz, h0]
      have h₁ : |G n| ≤ B :=
        single_le_sum (f := fun i => |G i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
      have h₂ : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith [mul_nonneg he.le (sq_nonneg (n : ℝ))]
    obtain ⟨i, j, hij, hi, hj, hg⟩ := h n (by omega)
    have hn' : 3 * A ≤ ε * n := by
      have hp := (div_lt_iff₀ he).mp hK
      have hk : (K : ℝ) ≤ n := by exact_mod_cast (by omega : K ≤ n)
      nlinarith
    have hsum : (i : ℝ) + j ≤ n := by exact_mod_cast hij
    have hi' : 3 * (i : ℝ) ≤ 2 * n := by exact_mod_cast hi
    have hj' : 3 * (j : ℝ) ≤ 2 * n := by exact_mod_cast hj
    have hs : 3 * ((i : ℝ)^2 + j^2) ≤ 2 * (n : ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℝ) i),
        mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α := ℝ) j),
        mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg (α := ℝ) n)]
    linarith [ih i (by omega), ih j (by omega), mul_le_mul_of_nonneg_left hs he.le,
      mul_le_mul_of_nonneg_left hsum hb,
      mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) n)]

private lemma sqrt_split (a d : ℝ) (h : 0 ≤ a - Real.sqrt 2 * d)
    (hh : a - Real.sqrt 2 * d ≤ 4) :
    Real.sqrt 2 / 2 * (2 * d)^2 + a^2 ≤ (Real.sqrt 2 - 1) * (a + 2 * d)^2 + 16 ∧
    Real.sqrt 2 / 2 * a^2 + 2 * d^2 ≤ (1 - Real.sqrt 2 / 2) * (a + 2 * d)^2 + 16 := by
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7 / 5 < s := sqrt_bounds_Q.1
  have h₂ : s < 3 / 2 := sqrt_bounds_Q.2
  change 0 ≤ a - s * d at h
  change a - s * d ≤ 4 at hh
  have h₃ : (a - s * d)^2 ≤ 16 := by nlinarith
  change s / 2 * (2 * d)^2 + a^2 ≤ (s - 1) * (a + 2 * d)^2 + 16 ∧
    s / 2 * a^2 + 2 * d^2 ≤ (1 - s / 2) * (a + 2 * d)^2 + 16
  constructor
  · have hm : (2 - s) * (a - s * d)^2 ≤ 16 := by nlinarith [sq_nonneg (a - s * d)]
    linear_combination hm + (-2 * a * d - (2 - s) * d^2) * hs
  · have hm : (s - 1) * (a - s * d)^2 ≤ 16 := by nlinarith [sq_nonneg (a - s * d)]
    linear_combination hm + (2 * a * d - (s - 1) * d^2) * hs

/-- General-offset version of the quadratic projection asymptotic. -/
private lemma proj_control (P Q R : ℕ → ℕ) (J K : ℕ)
    (h0 : P 0 = 0)
    (center : ∀ p a, Q (p + a) ≤ P p + a * a)
    (far : ∀ a d, R (a + 2 * d) ≤ P a + 2 * d * d)
    (right : ∀ a d, (a + 2 * d) * (a + 2 * d) + R a ≤
      P (a + 2 * d) + (a + J) * (a + J) + 2 * d * d + J)
    (gap : ∀ n, P n ≤ Q n + R n + K * n)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1) ∧
      |(Q n : ℝ) + 2 * R n - (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1) := by
  let s := Real.sqrt 2
  let G (n : ℕ) := (P n : ℝ) - s / 2 * n^2
  let M (n : ℕ) := (Q n : ℝ) - (s - 1) * n^2
  let Y (n : ℕ) := (R n : ℝ) - (1 - s / 2) * n^2
  let A : ℝ := K + (J : ℝ)^2 + 2 * J + 30
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hG (n : ℕ) : G n ≤ M n + Y n + A * n := by
    have h : (P n : ℝ) ≤ Q n + (R n : ℝ) + K * n := by exact_mod_cast gap n
    have hj : (0 : ℝ) ≤ ((J : ℝ)^2 + 2 * J + 30) * n := by positivity
    dsimp [G, M, Y, A]; linarith
  have hsplit (n : ℕ) : ∃ a p : ℕ, n = a + p ∧ p ≤ 2 * a ∧ a ≤ p + 4 ∧
      M n ≤ G p + A * (n + 1) ∧ Y n ≤ G a + A * (n + 1) ∧ Y a ≤ G n + A * (n + 1) := by
    obtain ⟨a, d, hn, hl, hu, h₁, h₂⟩ := rounding_Y n
    refine ⟨a, 2 * d, hn, by omega, h₂, ?_⟩
    have hq : (Q (2 * d + a) : ℝ) ≤ P (2 * d) + (a : ℝ) * a := by exact_mod_cast center (2 * d) a
    have hr : (R (a + 2 * d) : ℝ) ≤ P a + 2 * (d : ℝ) * d := by exact_mod_cast far a d
    have hy : ((a : ℝ) + 2 * d) * ((a : ℝ) + 2 * d) + R a ≤
        (P (a + 2 * d) : ℝ) + ((a : ℝ) + J) * ((a : ℝ) + J) + 2 * d * d + J := by
      exact_mod_cast right a d
    rw [Nat.add_comm (2 * d)] at hq
    subst n
    obtain ⟨u, v⟩ := sqrt_split a d hl hu
    have h1a : (1 : ℝ) ≤ (a : ℝ) + 2 * d + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) d]
    have hk : (0 : ℝ) ≤ K * ((a : ℝ) + 2 * d + 1) := by positivity
    have hjj : (J : ℝ)^2 + 2 * J * a + J ≤ ((J : ℝ)^2 + 2 * J) * ((a : ℝ) + 2 * d + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) d,
        Nat.cast_nonneg (α := ℝ) J, sq_nonneg (J : ℝ)]
    have h30 : (16 : ℝ) ≤ 30 * ((a : ℝ) + 2 * d + 1) := by linarith
    dsimp [G, M, Y, A, s]
    push_cast
    have hnn : (0 : ℝ) ≤ ((J : ℝ)^2 + 2 * J) * ((a : ℝ) + 2 * d + 1) := by positivity
    constructor
    · nlinarith only [hq, u, h1a, hk, hnn, h30]
    constructor
    · nlinarith only [hr, v, h1a, hk, hnn, h30]
    · nlinarith only [hy, u, v, h1a, hk, hjj, h30,
        Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) d]
  have splitG (n : ℕ) (hn : 24 ≤ n) :
      ∃ i j : ℕ, i + j ≤ n ∧ 3 * i ≤ 2 * n ∧ 3 * j ≤ 2 * n ∧
      |G n| ≤ |G i| + |G j| + 5 * A * n := by
    obtain ⟨a, p, h₁, h₂, h₃, m, y, z⟩ := hsplit n
    obtain ⟨b, q, h₄, h₅, h₆, m', _, _⟩ := hsplit a
    have h7 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h8 : (a : ℝ) ≤ n := by exact_mod_cast (by omega : a ≤ n)
    rcases le_total 0 (G n) with hp | hp
    · refine ⟨a, p, by omega, by omega, by omega, ?_⟩
      rw [abs_of_nonneg hp]
      linarith [hG n, le_abs_self (G a), le_abs_self (G p), mul_le_mul_of_nonneg_left h7 ha]
    refine ⟨a, q, by omega, by omega, by omega, ?_⟩
    rw [abs_of_nonpos hp]
    linarith [hG a, neg_le_abs (G a), le_abs_self (G q), mul_le_mul_of_nonneg_left h7 ha,
      mul_le_mul_of_nonneg_left h8 ha]
  obtain ⟨B, hb, bd⟩ := split_bound G (5 * A) (by positivity) splitG (by simp [G, h0]) (ε / 3) (by positivity)
  refine ⟨3 * B + 5 * A, by positivity, fun n => ?_⟩
  have mono (i : ℕ) (hi : i ≤ n) : |G i| ≤ ε / 3 * n^2 + B * n := by
    apply (bd i).trans; gcongr
  have hPn : |G n| ≤ ε * n^2 + (3 * B + 5 * A) * (n + 1) := by
    have := bd n
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hPn, ?_⟩
  have eq : (Q n : ℝ) + 2 * R n - (n : ℝ)^2 = M n + 2 * Y n := by dsimp [M, Y]; ring
  rw [eq]
  obtain ⟨a, p, h₁, _, _, m, y, _⟩ := hsplit n
  have hp := abs_le.mp (mono p (by omega))
  have hj := abs_le.mp (mono a (by omega))
  have hh := abs_le.mp (bd n)
  rw [abs_le]
  constructor <;> linarith [hG n, mul_nonneg ha (Nat.cast_nonneg (α := ℝ) n)]

lemma image_hinge (U : ℕ → Prop) (g : ℕ → ℕ)
    (hg : ∀ i, i ≤ g i) (gi : Set.InjOn g {i | U i}) (n : ℕ) :
    (∑ t ∈ range n, (if ∃ i, U i ∧ g i = t then n - t else 0)) =
      ∑ i ∈ (range n).filter U, (n - g i) := by
  refine le_antisymm (weight_image_Y U g hg gi n) ?_
  let F := (range n).filter U
  have hi : Set.InjOn g ↑F := gi.mono (fun _ h => (mem_filter.mp h).2)
  rw [← sum_image (f := fun t => n - t) hi, ← sum_filter]
  apply le_trans _ (sum_le_sum_of_subset (f := fun t => n - t)
    (show ((F.image g).filter (· < n)) ⊆ _ from ?_))
  · refine le_of_eq (Eq.symm (sum_subset (filter_subset _ _) ?_))
    intro t ht h
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h' => h (mem_filter.mpr ⟨ht, h'⟩))
  · intro t h
    obtain ⟨hm, ht⟩ := mem_filter.mp h
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr ht, i, (mem_filter.mp hi').2, rfl⟩

lemma double_sum_eq_hinge (f : ℕ → ℕ) (n : ℕ) :
    (∑ m ∈ range (n + 1), ∑ x ∈ range m, f x) = ∑ x ∈ range n, f x * (n - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun x => f x * (n + 1 - x)),
      sum_range_succ f n, show n + 1 - n = 1 by omega, mul_one, ← add_assoc]
    congr 1
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have := mem_range.mp hx
    rw [show n + 1 - x = n - x + 1 by omega, mul_add, mul_one]

lemma count_succ (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range (n + 1), (f j : ℤ)) = (∑ j ∈ range n, (f j : ℤ)) + f n := by
  simp [sum_range_succ]

lemma affine_tail (b : ℕ → ℤ) (H : ℕ) (h : ∀ x, H ≤ x → b x = 0) :
    ∃ q z : ℤ, ∀ n : ℕ, H ≤ n →
      (∑ x ∈ range n, b x * ((n - x : ℕ) : ℤ)) = q * n + z := by
  refine ⟨∑ x ∈ range H, b x, -(∑ x ∈ range H, b x * (x : ℤ)), fun n hn => ?_⟩
  rw [← sum_subset (range_mono hn) (by
    intro i _ hi
    rw [h i (by simp at hi; omega), zero_mul]), sum_mul, ← sub_eq_add_neg, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub ((mem_range.mp hi).le.trans hn), mul_sub]

/-- Exact tail for a single omitted column yields projection moments and positive slope. -/
lemma single_omission_props {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (J C : ℕ) (miss : ∀ i, r i + C ≠ i + J) :
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    let P (n : ℕ) := 2 * ∑ i ∈ (range n).filter U, (n - i)
    let Q (n : ℕ) := 2 * ∑ x ∈ range n, if M x then n - x else 0
    let R (n : ℕ) := 2 * ∑ x ∈ range n, if Y x then n - x else 0
    ∃ (H : ℕ) (q z : ℤ), 1 ≤ q ∧
      (∀ x ≥ H, (if U x then (1 : ℕ) else 0) =
        (if M x then 1 else 0) + (if Y x then 1 else 0)) ∧
      (∀ n ≥ H, (P n : ℤ) - Q n - R n = 2 * q * n + 2 * z) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1) ∧
        |(Q n : ℝ) + 2 * R n - (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1)) := by
  intro U M Y P Q R
  let f (i : ℕ) := r i + C - (i + J)
  let Uf (n : ℕ) := (range n).filter U
  have hu (n i : ℕ) : i ∈ Uf n ↔ i < n ∧ i ∈ Uf (i + 1) := by simp [Uf]
  have hi (n i : ℕ) (h : i ∈ Uf n) : i + J < r i + C := (mem_filter.mp h).2
  have fi : Set.InjOn f {i | U i} := by
    intro i h₁ j h₂ e
    change i + J < r i + C at h₁; change j + J < r j + C at h₂; dsimp [f] at e
    exact projection_inj_Y r hr i j (Or.inl (by omega))
  have gi : Set.InjOn (fun i => i + f i) {i | U i} := by
    intro i h₁ j h₂ e
    change i + J < r i + C at h₁; change j + J < r j + C at h₂; dsimp [f] at e
    exact row_inj_Y r hr (by omega)
  have wi : Set.InjOn (fun i => i + 2 * f i) {i | U i} := by
    intro i h₁ j h₂ e
    change i + J < r i + C at h₁; change j + J < r j + C at h₂; dsimp [f] at e
    exact projection_inj_Y r hr i j (Or.inr (by omega))
  have hQ (n : ℕ) : Q n = 2 * ∑ i ∈ Uf n, (n - (i + f i)) := by
    dsimp [Q, Uf]
    congr 1
    have eqM (x : ℕ) : M x ↔ ∃ i, U i ∧ i + f i = x := by
      dsimp [M, U, f]; constructor <;> rintro ⟨i, h, e⟩ <;> exact ⟨i, h, by omega⟩
    rw [show (∑ x ∈ range n, if M x then n - x else 0) =
      ∑ x ∈ range n, if ∃ i, U i ∧ i + f i = x then n - x else 0 from
      sum_congr rfl (fun x _ => if_congr (eqM x) rfl rfl)]
    refine (image_hinge U (fun i => i + f i) (fun i => by omega) gi n).trans ?_
    exact sum_congr (by ext i; simp) (fun _ _ => rfl)
  have hR (n : ℕ) : R n = 2 * ∑ i ∈ Uf n, (n - (i + 2 * f i)) := by
    dsimp [R, Uf]
    congr 1
    have eqY (x : ℕ) : Y x ↔ ∃ i, U i ∧ i + 2 * f i = x := by
      dsimp [Y, U, f]; constructor <;> rintro ⟨i, h, e⟩ <;> exact ⟨i, h, by omega⟩
    rw [show (∑ x ∈ range n, if Y x then n - x else 0) =
      ∑ x ∈ range n, if ∃ i, U i ∧ i + 2 * f i = x then n - x else 0 from
      sum_congr rfl (fun x _ => if_congr (eqY x) rfl rfl)]
    refine (image_hinge U (fun i => i + 2 * f i) (fun i => by omega) wi n).trans ?_
    exact sum_congr (by ext i; simp) (fun _ _ => rfl)
  obtain ⟨H, hH⟩ := exact_tail_Y r hr J C miss
  let b (x : ℕ) : ℤ := (if U x then 1 else 0) - (if M x then 1 else 0) - (if Y x then 1 else 0)
  have hb (x : ℕ) (hx : H ≤ x) : b x = 0 := by
    have hh := hH x hx
    dsimp [b, U, M, Y]
    by_cases h1 : x + J < r x + C <;> by_cases h2 : ∃ i, i + J < r i + C ∧ r i + C = x + J <;>
      by_cases h3 : ∃ i, i + J < r i + C ∧ 2 * (r i + C) = x + 2 * J + i <;>
      simp [h1, h2, h3] at hh ⊢
  obtain ⟨q, z, hz⟩ := affine_tail b H hb
  have hline (n : ℕ) (hn : H ≤ n) : (P n : ℤ) - Q n - R n = 2 * q * n + 2 * z := by
    have hsum := hz n hn
    have hP' : (∑ x ∈ range n, (if U x then (1 : ℤ) else 0) * ((n - x : ℕ) : ℤ)) =
        ∑ i ∈ Uf n, ((n - i : ℕ) : ℤ) := by
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
    have hM' : (∑ x ∈ range n, (if M x then (1 : ℤ) else 0) * ((n - x : ℕ) : ℤ)) =
        ∑ x ∈ range n, ((if M x then n - x else 0 : ℕ) : ℤ) := by
      apply sum_congr rfl; intro x _; split_ifs <;> simp
    have hY' : (∑ x ∈ range n, (if Y x then (1 : ℤ) else 0) * ((n - x : ℕ) : ℤ)) =
        ∑ x ∈ range n, ((if Y x then n - x else 0 : ℕ) : ℤ) := by
      apply sum_congr rfl; intro x _; split_ifs <;> simp
    simp only [b, sub_mul, sum_sub_distrib, hP', hM', hY'] at hsum
    have hPz : (P n : ℤ) = 2 * ∑ i ∈ Uf n, ((n - i : ℕ) : ℤ) := by dsimp [P, Uf]; push_cast; rfl
    have hQz : (Q n : ℤ) = 2 * ∑ x ∈ range n, ((if M x then n - x else 0 : ℕ) : ℤ) := by
      dsimp [Q]; push_cast; rfl
    have hRz : (R n : ℤ) = 2 * ∑ x ∈ range n, ((if Y x then n - x else 0 : ℕ) : ℤ) := by
      dsimp [R]; push_cast; rfl
    linarith only [hsum, hPz, hQz, hRz]
  have left := left_weight_Y Uf hu ∅ (notMem_empty _) f
    (fun n i h => ⟨by have := hi n i h; dsimp [f]; omega, notMem_empty _⟩)
    (fun n => fi.mono (fun _ h => (mem_filter.mp h).2))
  have hcenter (p a : ℕ) : Q (p + a) + a ≤ P p + a * a := by
    have h := left p a 1; simp at h; rw [hQ]; dsimp [P, Uf] at *; omega
  have hfar (a b' : ℕ) : R (a + 2 * b') + 2 * b' ≤ P a + 2 * b' * b' := by
    have h := left a b' 2; simp at h; rw [hR]; dsimp [P, Uf] at *; omega
  have hright (a b' : ℕ) : (a + 2 * b') * (a + 2 * b') + R a ≤
      P (a + 2 * b') + (a + 2 * J) * (a + 2 * J) + 2 * b' * b' + 2 * J := by
    rw [hR]
    exact right_weight_Y Uf hu (2 * J) f (fun i => 2 * r i - i) (fun i => i + J - (r i + C))
      (fun i j e => by
        have := (hr i).1; have := (hr j).1
        exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega)))
      (fun n i h => by have := hi n i h; dsimp [f]; omega)
      (fun n i h => by
        have hm := miss i; simp [Uf, U] at h; have := (hr i).1; omega)
      (fun n i h j h' e => by
        simp [Uf, U] at h h'
        exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))) a b'
  have hpos : 1 ≤ q := by
    by_contra! hq0
    let K0 := (∑ n ∈ range H, P n) + 2 * z.natAbs
    have hcrowd (n : ℕ) : P n ≤ Q n + R n + 0 * n + K0 := by
      by_cases hn : H ≤ n
      · have := hline n hn
        have : 2 * q * (n : ℤ) ≤ 0 := by nlinarith [Int.natCast_nonneg n]
        omega
      have : P n ≤ ∑ k ∈ range H, P k :=
        single_le_sum (f := P) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      omega
    exact moment_Y P Q R (2 * J) 0 K0 (fun n => weight_cap_Y (Uf n) n)
      (fun p a => by have := hcenter p a; omega)
      (fun a b' => by have := hfar a b'; omega)
      hright hcrowd
  let K1 := (∑ n ∈ range H, P n) + 2 * q.natAbs + 2 * z.natAbs
  have hgap (n : ℕ) : P n ≤ Q n + R n + K1 * n := by
    by_cases hn : n = 0
    · subst hn; simp [P]
    by_cases hh : H ≤ n
    · have hl := hline n hh
      have h1 : (1 : ℤ) ≤ n := by omega
      have hqa : q ≤ (q.natAbs : ℤ) := by omega
      have hza : z ≤ (z.natAbs : ℤ) := by omega
      have h2 : 2 * q * (n : ℤ) ≤ 2 * (q.natAbs : ℤ) * n := by
        nlinarith only [hqa, Int.natCast_nonneg n]
      have h3 : 2 * z ≤ 2 * (z.natAbs : ℤ) * n := by
        nlinarith only [hza, h1, Int.natCast_nonneg z.natAbs]
      have h4 : (2 * (q.natAbs : ℤ) + 2 * z.natAbs) ≤ (K1 : ℤ) := by
        have hS : (0 : ℤ) ≤ ((∑ k ∈ range H, P k : ℕ) : ℤ) := Int.natCast_nonneg _
        have hKz : (K1 : ℤ) = ((∑ k ∈ range H, P k : ℕ) : ℤ) + 2 * q.natAbs + 2 * z.natAbs := by
          dsimp [K1]
        linarith only [hS, hKz]
      have h5 : (2 * (q.natAbs : ℤ) + 2 * z.natAbs) * n ≤ (K1 : ℤ) * n :=
        mul_le_mul_of_nonneg_right h4 (Int.natCast_nonneg n)
      have h6 : (P n : ℤ) ≤ (Q n : ℤ) + R n + K1 * n := by linarith only [hl, h2, h3, h5]
      exact_mod_cast h6
    have : P n ≤ ∑ k ∈ range H, P k :=
      single_le_sum (f := P) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have : K1 ≤ K1 * n := Nat.le_mul_of_pos_right K1 (by omega)
    dsimp [K1] at *; omega
  refine ⟨H, q, z, hpos, hH, hline, fun ε he => ?_⟩
  exact proj_control P Q R (2 * J) K1 (by simp [P])
    (fun p a => by have := hcenter p a; omega)
    (fun a b' => by have := hfar a b'; omega)
    hright hgap ε he

lemma periodic_sum_bound (s : ℕ → ℕ) (d : ℕ) (hd : 0 < d) (hper : ∀ x, s (x % d) = s x)
    (n : ℕ) :
    (∑ x ∈ range n, s x) = (n / d) * (∑ q ∈ range d, s q) + ∑ q ∈ range (n % d), s q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · simp [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
    have e : n = (n - d) + d := by omega
    conv_lhs => rw [e, sum_range_add]
    have hblk : (∑ x ∈ range d, s (n - d + x)) = ∑ q ∈ range d, s q := by
      have bij : ∀ x ∈ range d, s (n - d + x) = s ((n - d + x) % d) := fun x _ => (hper _).symm
      rw [sum_congr rfl bij]
      refine sum_bij (fun x _ => (n - d + x) % d)
        (fun x _ => mem_range.mpr (Nat.mod_lt _ hd)) ?_ ?_ (fun _ _ => rfl)
      · intro x hx y hy eq
        have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
        have h1 := Nat.div_add_mod (n - d + x) d
        have h2 := Nat.div_add_mod (n - d + y) d
        have hm1 : (n - d + x) % d = (n - d + y) % d := eq
        have hx_le : x < d := hx'; have hy_le : y < d := hy'
        by_contra hne
        have hq : (n - d + x) / d = (n - d + y) / d := by
          rcases lt_trichotomy ((n - d + x) / d) ((n - d + y) / d) with lt | eqq | lt
          · have : d * ((n - d + x) / d) + d ≤ d * ((n - d + y) / d) := by
              have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt lt); linarith
            omega
          · exact eqq
          · have : d * ((n - d + y) / d) + d ≤ d * ((n - d + x) / d) := by
              have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt lt); linarith
            omega
        rw [hq] at h1
        omega
      · intro q hq
        have hq' := mem_range.mp hq
        have hm := Nat.mod_lt (n - d) hd
        refine ⟨(q + d - (n - d) % d) % d, mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
          show (n - d) % d + (q + d - (n - d) % d) = q + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hq']
    have hdiv : n / d = (n - d) / d + 1 := by
      conv_lhs => rw [e]
      exact Nat.add_div_right _ hd
    have hmod : n % d = (n - d) % d := by
      conv_lhs => rw [e]
      exact Nat.add_mod_right _ d
    rw [hblk, ih (n - d) (by omega), hdiv, hmod, Nat.add_mul, one_mul]
    omega

/-- In the two-omissions case, the residue signature satisfies `∑_{q<d} s q = d`
(i.e. `#{q : s q = 0} = #{q : s q = 2}`), giving bounded complementary discrepancy,
bounded tilt, and an exact positive integer slope. -/
theorem two_omissions_structure {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let d := (e - c).toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    let P (n : ℕ) := 2 * ∑ i ∈ (range n).filter U, (n - i)
    ∃ (H K : ℕ) (s : ℕ → ℕ) (q : ℤ),
      0 < d ∧ 1 ≤ q ∧ (∀ t, s t ≤ 2) ∧ (∀ t, s (t % d) = s t) ∧ (∑ t ∈ range d, s t = d) ∧
      (∀ x ≥ H, (if U x then (1 : ℕ) else 0) = (if M x then 1 else 0) + (if Y x then 1 else 0)) ∧
      (∀ x ≥ H, (if U (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = s (x % d)) ∧
      (∀ x ≥ H, (if M (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) +
        (if Y (x + d) then 1 else 0) = s (x % d)) ∧
      (∀ N : ℕ, |(((range N).filter U).card : ℤ) + (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ N : ℕ, |(((range N).filter M).card : ℤ) + 2 * (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ n : ℕ, |((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) - q * n| ≤ K) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1)) := by
  intro J C d U M Y P
  have hd : 0 < d := by dsimp [d]; omega
  have miss (x : ℕ) : r x + C ≠ x + J := fun h =>
    mc (occurs_at_Y r hr c x (by dsimp [J, C] at h; omega))
  have other (x : ℕ) : r x + (C + d) ≠ x + J := fun h =>
    me (occurs_at_Y r hr e x (by dsimp [J, C, d] at h; omega))
  let Q (n : ℕ) := 2 * ∑ x ∈ range n, if M x then n - x else 0
  let R (n : ℕ) := 2 * ∑ x ∈ range n, if Y x then n - x else 0
  obtain ⟨H1, q, z, hq, hex1, hline, hproj⟩ := single_omission_props r hr J C miss
  change ∀ x ≥ H1, (if U x then (1 : ℕ) else 0) = (if M x then 1 else 0) + (if Y x then 1 else 0) at hex1
  change ∀ n ≥ H1, (P n : ℤ) - Q n - R n = 2 * q * n + 2 * z at hline
  change ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
    |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1) ∧
    |(Q n : ℝ) + 2 * R n - (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1) at hproj
  obtain ⟨H2, hsh⟩ := shifted_tail_Y r hr J C d other
  let H := max H1 H2
  let U' (x : ℕ) := if U x then (1 : ℕ) else 0
  let M' (x : ℕ) := if M x then (1 : ℕ) else 0
  let Y' (x : ℕ) := if Y x then (1 : ℕ) else 0
  have h1 (x : ℕ) (hx : H ≤ x) : U' x = M' x + Y' x := hex1 x (le_trans (le_max_left _ _) hx)
  have h2 (x : ℕ) (hx : H ≤ x) : U' (x + 2 * d) = M' (x + d) + Y' x := by
    have := hsh x (le_trans (le_max_right _ _) hx)
    dsimp [U', M', Y', U, M, Y]; convert this using 2
  have hdiff (x k : ℕ) (hx : H ≤ x) :
      U' (x + d + k * d) + Y' (x + k * d) = U' (x + d) + Y' x :=
    difference_Y U' M' Y' H d h1 h2 x k hx
  let s (t : ℕ) : ℕ :=
    let r0 := t % d
    let base := H + (r0 + d - H % d) % d
    U' (base + d) + Y' base
  have hs_le (t : ℕ) : s t ≤ 2 := by dsimp [s, U', Y']; split_ifs <;> omega
  have hs_per (t : ℕ) : s (t % d) = s t := by simp [s]
  have hs_eq (x : ℕ) (hx : H ≤ x) : U' (x + d) + Y' x = s (x % d) := by
    let base := H + (x % d + d - H % d) % d
    have hbase_ge : H ≤ base := Nat.le_add_right _ _
    have hbase_mod : base % d = x % d := by
      have hm1 := Nat.mod_lt H hd; have hm2 := Nat.mod_lt x hd
      dsimp [base]
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
        show H % d + (x % d + d - H % d) = x % d + d by omega,
        Nat.add_mod_right, Nat.mod_mod]
    have hbase_le : base ≤ x + d := by
      have := Nat.mod_lt (x % d + d - H % d) hd; dsimp [base]; omega
    rcases le_or_gt base x with h | h
    · have hmd : d ∣ (x - base) := (Nat.modEq_iff_dvd' h).mp hbase_mod
      obtain ⟨k, hk⟩ := hmd
      have hx' : x = base + k * d := by rw [mul_comm]; omega
      have hres := hdiff base k hbase_ge
      rw [show base + d + k * d = x + d by omega, show base + k * d = x by omega] at hres
      rw [hres]
      dsimp only [s, base]
      rw [Nat.mod_mod]
    · have hmd : d ∣ (base - x) := (Nat.modEq_iff_dvd' h.le).mp hbase_mod.symm
      obtain ⟨k, hk⟩ := hmd
      have hk1 : k = 1 := by
        rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | h2
        · simp at hk; omega
        · rfl
        · have hdx : d * k ≤ d := by omega
          have h2d : 2 * d ≤ d * k := by
            calc 2 * d = d * 2 := mul_comm _ _
              _ ≤ d * k := Nat.mul_le_mul_left d h2
          omega
      have hbx : base = x + d := by rw [hk1, mul_one] at hk; omega
      have hd1 := hdiff x 1 hx
      rw [show x + d + 1 * d = base + d by omega, show x + 1 * d = base by omega] at hd1
      rw [← hd1]
      dsimp only [s, base]
      rw [Nat.mod_mod]
  let S := ∑ t ∈ range d, s t
  let Uc (N : ℕ) := ((range N).filter U).card
  let Mc (N : ℕ) := ((range N).filter M).card
  let Yc (N : ℕ) := ((range N).filter Y).card
  have hUc (N : ℕ) : Uc N = ∑ x ∈ range N, U' x := by
    dsimp [Uc, U']; rw [← sum_filter]; simp only [sum_const, smul_eq_mul, mul_one]
  have hMc (N : ℕ) : Mc N = ∑ x ∈ range N, M' x := by
    dsimp [Mc, M']; rw [← sum_filter]; simp only [sum_const, smul_eq_mul, mul_one]
  have hYc (N : ℕ) : Yc N = ∑ x ∈ range N, Y' x := by
    dsimp [Yc, Y']; rw [← sum_filter]; simp only [sum_const, smul_eq_mul, mul_one]
  have hlin_sum (N : ℕ) :
      |(d : ℤ) * ((Uc N : ℤ) + Yc N) - (S : ℤ) * N| ≤ (d : ℤ) * (3 * H + 8 * d) := by
    have hs_le' : S ≤ 2 * d := by
      calc S ≤ ∑ _t ∈ range d, 2 := sum_le_sum (fun t _ => hs_le t)
        _ = 2 * d := by simp [mul_comm]
    by_cases hN : N ≤ H + d
    · have hu : Uc N ≤ N := (card_filter_le _ _).trans_eq (card_range N)
      have hy : Yc N ≤ N := (card_filter_le _ _).trans_eq (card_range N)
      rw [abs_le]
      constructor <;> nlinarith [Int.natCast_nonneg d, Int.natCast_nonneg H]
    let m := N - (H + d)
    have hsplit_s : (∑ x ∈ range m, s ((H + x) % d)) =
        (∑ x ∈ range (H + m), s x) - (∑ x ∈ range H, s x) := by
      have : (∑ x ∈ range (H + m), s x) = (∑ x ∈ range H, s x) + ∑ x ∈ range m, s (H + x) :=
        sum_range_add s H m
      have hcongr : (∑ x ∈ range m, s ((H + x) % d)) = ∑ x ∈ range m, s (H + x) :=
        sum_congr rfl (fun x _ => hs_per _)
      rw [hcongr]; omega
    have heq_sum : (∑ x ∈ range m, U' (H + x + d)) + (∑ x ∈ range m, Y' (H + x)) =
        ∑ x ∈ range m, s ((H + x) % d) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun x _ => hs_eq (H + x) (Nat.le_add_right _ _))
    have hu_eq : (∑ x ∈ range (H + d + m), U' x) =
        (∑ x ∈ range (H + d), U' x) + ∑ x ∈ range m, U' (H + x + d) := by
      rw [sum_range_add]
      congr 1; exact sum_congr rfl (fun x _ => by congr 1; omega)
    have hy_eq : (∑ x ∈ range (H + m), Y' x) =
        (∑ x ∈ range H, Y' x) + ∑ x ∈ range m, Y' (H + x) := sum_range_add Y' H m
    have hy_tail : (∑ x ∈ range (H + m), Y' x) ≤ Yc N ∧
        Yc N ≤ (∑ x ∈ range (H + m), Y' x) + d := by
      rw [hYc]
      have hsplitY : (∑ x ∈ range N, Y' x) =
          (∑ x ∈ range (H + m), Y' x) + ∑ x ∈ range d, Y' (H + m + x) := by
        rw [show N = (H + m) + d by omega, sum_range_add]
      rw [hsplitY]
      have : (∑ x ∈ range d, Y' (H + m + x)) ≤ d := by
        calc _ ≤ ∑ _x ∈ range d, 1 := sum_le_sum (fun x _ => by dsimp [Y']; split_ifs <;> omega)
          _ = d := by simp
      omega
    have hu_bd : (∑ x ∈ range (H + d), U' x) ≤ H + d := by
      calc _ ≤ ∑ _x ∈ range (H + d), 1 := sum_le_sum (fun x _ => by dsimp [U']; split_ifs <;> omega)
        _ = H + d := by simp
    have hy_bd : (∑ x ∈ range H, Y' x) ≤ H := by
      calc _ ≤ ∑ _x ∈ range H, 1 := sum_le_sum (fun x _ => by dsimp [Y']; split_ifs <;> omega)
        _ = H := by simp
    have hs_bd : (∑ x ∈ range H, s x) ≤ 2 * H := by
      calc _ ≤ ∑ _x ∈ range H, 2 := sum_le_sum (fun x _ => hs_le x)
        _ = 2 * H := by simp [mul_comm]
    have hp := periodic_sum_bound s d hd hs_per (H + m)
    have hrem : (∑ q ∈ range ((H + m) % d), s q) ≤ 2 * d := by
      calc _ ≤ ∑ _q ∈ range ((H + m) % d), 2 := sum_le_sum (fun q _ => hs_le q)
        _ = 2 * ((H + m) % d) := by simp [mul_comm]
        _ ≤ 2 * d := Nat.mul_le_mul_left 2 (Nat.mod_lt _ hd).le
    have hdiv_lo : (H + m) ≤ d * ((H + m) / d) + d := by
      have h1 := Nat.div_add_mod (H + m) d; have h2 := Nat.mod_lt (H + m) hd; omega
    have hdiv_hi : d * ((H + m) / d) ≤ H + m := Nat.mul_div_le (H + m) d
    have hN' : H + d + m = N := by omega
    rw [hN', ← hUc] at hu_eq
    have hsum_int : ((Uc N : ℤ) + Yc N) - ((H + m) / d : ℕ) * (S : ℤ) ≤ 3 * H + 4 * d ∧
        ((H + m) / d : ℕ) * (S : ℤ) - ((Uc N : ℤ) + Yc N) ≤ 3 * H + 4 * d := by
      have hm_eq : (∑ x ∈ range m, s ((H + x) % d)) = (∑ x ∈ range (H + m), s x) - (∑ x ∈ range H, s x) := hsplit_s
      have hss : (∑ x ∈ range H, s x) ≤ ∑ x ∈ range (H + m), s x := by
        rw [sum_range_add]; omega
      have hp' : (∑ x ∈ range (H + m), s x) = (H + m) / d * S + ∑ q ∈ range ((H + m) % d), s q := hp
      have hsum_nat : (∑ x ∈ range m, U' (H + x + d)) + (∑ x ∈ range m, Y' (H + x)) +
          (∑ x ∈ range H, s x) = ((H + m) / d) * S + ∑ q ∈ range ((H + m) % d), s q := by
        omega
      have heq_UY : (Uc N : ℤ) + Yc N = (∑ x ∈ range (H + d), (U' x : ℤ)) +
          (∑ x ∈ range m, (U' (H + x + d) : ℤ)) + (Yc N : ℤ) := by
        have hnat : Uc N = (∑ x ∈ range (H + d), U' x) + ∑ x ∈ range m, U' (H + x + d) := hu_eq
        exact_mod_cast (by omega : Uc N + Yc N = (∑ x ∈ range (H + d), U' x) +
          (∑ x ∈ range m, U' (H + x + d)) + Yc N)
      have heq_Y : (∑ x ∈ range (H + m), (Y' x : ℤ)) = (∑ x ∈ range H, (Y' x : ℤ)) +
          (∑ x ∈ range m, (Y' (H + x) : ℤ)) := by exact_mod_cast hy_eq
      have heq_sum : (∑ x ∈ range m, (U' (H + x + d) : ℤ)) + (∑ x ∈ range m, (Y' (H + x) : ℤ)) +
          (∑ x ∈ range H, (s x : ℤ)) = ((H + m) / d : ℕ) * (S : ℤ) +
          (∑ q ∈ range ((H + m) % d), (s q : ℤ)) := by exact_mod_cast hsum_nat
      have hbd_U : (∑ x ∈ range (H + d), (U' x : ℤ)) ≤ H + d := by exact_mod_cast hu_bd
      have hbd_Y : (∑ x ∈ range H, (Y' x : ℤ)) ≤ H := by exact_mod_cast hy_bd
      have hbd_s : (∑ x ∈ range H, (s x : ℤ)) ≤ 2 * H := by exact_mod_cast hs_bd
      have hbd_r : (∑ q ∈ range ((H + m) % d), (s q : ℤ)) ≤ 2 * d := by exact_mod_cast hrem
      have htl1 : (∑ x ∈ range (H + m), (Y' x : ℤ)) ≤ Yc N := by exact_mod_cast hy_tail.1
      have htl2 : (Yc N : ℤ) ≤ (∑ x ∈ range (H + m), (Y' x : ℤ)) + d := by exact_mod_cast hy_tail.2
      have hnn1 : (0 : ℤ) ≤ ∑ x ∈ range (H + d), (U' x : ℤ) := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
      have hnn2 : (0 : ℤ) ≤ ∑ x ∈ range H, (Y' x : ℤ) := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
      have hnn3 : (0 : ℤ) ≤ ∑ x ∈ range H, (s x : ℤ) := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
      have hnn4 : (0 : ℤ) ≤ ∑ q ∈ range ((H + m) % d), (s q : ℤ) := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
      have hd0_z : (0 : ℤ) ≤ d := Int.natCast_nonneg _
      have hH0_z : (0 : ℤ) ≤ H := Int.natCast_nonneg _
      exact ⟨by linarith only [heq_UY, heq_Y, heq_sum, hbd_U, hbd_Y, hbd_s, hbd_r, htl2, hnn3, hd0_z, hH0_z],
             by linarith only [heq_UY, heq_Y, heq_sum, hbd_s, htl1, hnn1, hnn2, hnn4, hd0_z, hH0_z]⟩
    have hlin_sum_step :
        (d : ℤ) * ((Uc N : ℤ) + Yc N) - (S : ℤ) * N ≤ (d : ℤ) * (3 * H + 8 * d) ∧
        -((d : ℤ) * (3 * H + 8 * d)) ≤ (d : ℤ) * ((Uc N : ℤ) + Yc N) - (S : ℤ) * N := by
      have hS0 : (0 : ℤ) ≤ S := Int.natCast_nonneg _
      have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
      have hhm1 : (d : ℤ) * ((H + m) / d : ℕ) ≤ (N : ℤ) := by exact_mod_cast (by omega : d * ((H + m) / d) ≤ N)
      have hhm2 : (N : ℤ) ≤ (d : ℤ) * ((H + m) / d : ℕ) + 2 * d := by
        exact_mod_cast (by omega : N ≤ d * ((H + m) / d) + 2 * d)
      have hm1 : (S : ℤ) * ((d : ℤ) * ((H + m) / d : ℕ)) ≤ (S : ℤ) * N :=
        mul_le_mul_of_nonneg_left hhm1 hS0
      have hm2 : (S : ℤ) * N ≤ (S : ℤ) * ((d : ℤ) * ((H + m) / d : ℕ) + 2 * d) :=
        mul_le_mul_of_nonneg_left hhm2 hS0
      have hS2 : (S : ℤ) * (2 * d) ≤ 4 * d * d := by
        have hSz : (S : ℤ) ≤ 2 * d := by exact_mod_cast hs_le'
        nlinarith only [hSz, hd0]
      have hd1 : (d : ℤ) * (((Uc N : ℤ) + Yc N) - ((H + m) / d : ℕ) * (S : ℤ)) ≤
          (d : ℤ) * (3 * H + 4 * d) := mul_le_mul_of_nonneg_left hsum_int.1 hd0
      have hd2 : (d : ℤ) * (((H + m) / d : ℕ) * (S : ℤ) - ((Uc N : ℤ) + Yc N)) ≤
          (d : ℤ) * (3 * H + 4 * d) := mul_le_mul_of_nonneg_left hsum_int.2 hd0
      constructor
      · linarith only [hd1, hm1, sq_nonneg (d : ℤ)]
      · linarith only [hd2, hm2, hS2]
    exact abs_le.mpr ⟨hlin_sum_step.2, hlin_sum_step.1⟩
  -- Prove S = d using projection control!
  have hS_eq : S = d := by
    let C1 : ℤ := (d : ℤ) * (3 * H + 8 * d)
    have hquad (n : ℕ) :
        |(d : ℤ) * ((P n : ℤ) + R n) - (S : ℤ) * (n : ℤ)^2| ≤
          (2 * C1 + S) * (n + 1) := by
      have hP2 : (P n : ℤ) = 2 * ∑ m ∈ range (n + 1), (Uc m : ℤ) := by
        dsimp [P]; rw [show ∑ i ∈ (range n).filter U, (n - i) = ∑ x ∈ range n, U' x * (n - x) by
          simp [U', sum_filter], ← double_sum_eq_hinge]
        push_cast; congr 1; apply sum_congr rfl; intro m _; rw [hUc]; push_cast; rfl
      have hR2 : (R n : ℤ) = 2 * ∑ m ∈ range (n + 1), (Yc m : ℤ) := by
        dsimp [R]; rw [show ∑ x ∈ range n, (if Y x then n - x else 0) =
          ∑ x ∈ range n, Y' x * (n - x) by apply sum_congr rfl; intro x _; dsimp [Y']; split_ifs <;> simp,
          ← double_sum_eq_hinge]
        push_cast; congr 1; apply sum_congr rfl; intro m _; rw [hYc]; push_cast; rfl
      have htri : 2 * ∑ m ∈ range (n + 1), (m : ℤ) = (n : ℤ)^2 + n := by
        have heq_all : ∀ k : ℕ, 2 * ∑ m ∈ range (k + 1), m = k * (k + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [sum_range_succ, mul_add, ih]
            ring
        have htz : ((2 * ∑ m ∈ range (n + 1), m : ℕ) : ℤ) = ((n * (n + 1) : ℕ) : ℤ) :=
          congrArg Nat.cast (heq_all n)
        push_cast at htz
        linarith only [htz]
      have hsum_abs : |(∑ m ∈ range (n + 1), ((d : ℤ) * ((Uc m : ℤ) + Yc m) - (S : ℤ) * m))| ≤
          (n + 1) * C1 := by
        calc _ ≤ ∑ m ∈ range (n + 1), |(d : ℤ) * ((Uc m : ℤ) + Yc m) - (S : ℤ) * m| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ range (n + 1), C1 := sum_le_sum (fun m _ => hlin_sum m)
          _ = (n + 1) * C1 := by simp
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at hsum_abs
      have habs := abs_le.mp hsum_abs
      have hd1 : (d : ℤ) * ((P n : ℤ) + R n) - (S : ℤ) * (n : ℤ)^2 =
          2 * ((d : ℤ) * ((∑ m ∈ range (n + 1), (Uc m : ℤ)) + ∑ m ∈ range (n + 1), (Yc m : ℤ)) -
            (S : ℤ) * ∑ m ∈ range (n + 1), (m : ℤ)) + (S : ℤ) * n := by
        rw [hP2, hR2]
        linear_combination (S : ℤ) * htri
      have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      have hS0 : (0 : ℤ) ≤ S := Int.natCast_nonneg S
      rw [abs_le, hd1]
      constructor <;> nlinarith only [habs.1, habs.2, hn0, hS0]
    have hne : S = d := by
      by_contra hdiff'
      let ε : ℝ := 1 / (8 * (d : ℝ))
      have he : 0 < ε := by dsimp [ε]; positivity
      obtain ⟨B, hB, hbd⟩ := hproj ε he
      have hB2 := (hbd · |>.2)
      obtain ⟨n, hn⟩ := exists_nat_gt (16 * (d : ℝ) * (B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10) + H1 + 10)
      have hnH : H1 ≤ n := by
        have : (H1 : ℝ) < n := by
          have : (0 : ℝ) ≤ B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10 := by
            have : (0 : ℝ) ≤ C1 := by dsimp [C1]; positivity
            positivity
          nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
        exact_mod_cast this.le
      have hl : (P n : ℝ) - Q n - R n = 2 * q * n + 2 * z := by exact_mod_cast hline n hnH
      have hq' := abs_le.mp (show |(d : ℝ) * ((P n : ℝ) + R n) - (S : ℝ) * (n : ℝ)^2| ≤
        (2 * C1 + S) * (n + 1) by exact_mod_cast hquad n)
      have hp' := abs_le.mp (hB2 n)
      have hPR : |(d : ℝ) * ((Q n : ℝ) + 2 * R n) - (S : ℝ) * (n : ℝ)^2| ≤
          (2 * (C1 : ℝ) + S + 2 * d * q.natAbs + 2 * d * z.natAbs) * (n + 1) := by
        have heq : (Q n : ℝ) + 2 * R n = (P n : ℝ) + R n - 2 * q * n - 2 * z := by linarith only [hl]
        rw [heq, abs_le]
        have hqabs : |(q : ℝ)| = (q.natAbs : ℝ) := by
          have := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs q)
          simp at this ⊢
        have hzabs : |(z : ℝ)| = (z.natAbs : ℝ) := by
          have := congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs z)
          simp at this ⊢
        have hqq : |2 * (q : ℝ) * n| ≤ 2 * (q.natAbs : ℝ) * n := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), hqabs]
        have hzz : |2 * (z : ℝ)| ≤ 2 * (z.natAbs : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hzabs]
        have hqa := abs_le.mp hqq; have hza := abs_le.mp hzz
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hdq1 : -(2 * (d : ℝ) * q.natAbs * n) ≤ 2 * d * q * n := by
          nlinarith only [hqa.1, hd0]
        have hdq2 : 2 * (d : ℝ) * q * n ≤ 2 * d * q.natAbs * n := by
          nlinarith only [hqa.2, hd0]
        have hdz1 : -(2 * (d : ℝ) * z.natAbs) ≤ 2 * d * z := by
          nlinarith only [hza.1, hd0]
        have hdz2 : 2 * (d : ℝ) * z ≤ 2 * d * z.natAbs := by
          nlinarith only [hza.2, hd0]
        have hdq0 : (0 : ℝ) ≤ 2 * (d : ℝ) * q.natAbs := by positivity
        have hdz0 : (0 : ℝ) ≤ 2 * (d : ℝ) * z.natAbs * n := by positivity
        constructor <;> linarith only [hq'.1, hq'.2, hdq1, hdq2, hdz1, hdz2, hdq0, hdz0]
      have hdiff_r : (1 : ℝ) ≤ |(S : ℝ) - d| := by
        have h1z : (1 : ℤ) ≤ |(S : ℤ) - d| := by
          rcases lt_or_gt_of_ne hdiff' with hlt | hgt
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        have h1r : (1 : ℝ) ≤ (|(S : ℤ) - d| : ℝ) := by exact_mod_cast h1z
        simp at h1r ⊢; exact h1r
      have hnn : (n : ℝ)^2 ≤ |(S : ℝ) - d| * (n : ℝ)^2 := by
        nlinarith only [hdiff_r, sq_nonneg (n : ℝ)]
      have htri2 : |(S : ℝ) - d| * (n : ℝ)^2 ≤
          |(d : ℝ) * ((Q n : ℝ) + 2 * R n) - (S : ℝ) * (n : ℝ)^2| +
          (d : ℝ) * |(Q n : ℝ) + 2 * R n - (n : ℝ)^2| := by
        have e : ((S : ℝ) - d) * (n : ℝ)^2 =
            -((d : ℝ) * ((Q n : ℝ) + 2 * R n) - (S : ℝ) * (n : ℝ)^2) +
            (d : ℝ) * ((Q n : ℝ) + 2 * R n - (n : ℝ)^2) := by ring
        calc |(S : ℝ) - d| * (n : ℝ)^2
            = |((S : ℝ) - d) * (n : ℝ)^2| := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
          _ = |-((d : ℝ) * ((Q n : ℝ) + 2 * R n) - (S : ℝ) * (n : ℝ)^2) +
                (d : ℝ) * ((Q n : ℝ) + 2 * R n - (n : ℝ)^2)| := by rw [e]
          _ ≤ |-((d : ℝ) * ((Q n : ℝ) + 2 * R n) - (S : ℝ) * (n : ℝ)^2)| +
                |(d : ℝ) * ((Q n : ℝ) + 2 * R n - (n : ℝ)^2)| := abs_add_le _ _
          _ = _ := by rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
      have hdm : (d : ℝ) * (ε * (n : ℝ)^2) = (n : ℝ)^2 / 8 := by
        dsimp [ε]
        have hdne : (d : ℝ) ≠ 0 := by positivity
        field_simp [hdne]
      have hlin_bd : (2 * (C1 : ℝ) + S + 2 * d * q.natAbs + 2 * d * z.natAbs + d * B) * (n + 1) <
          (n : ℝ)^2 / 2 := by
        have hn' : (d : ℝ) * (B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10) * 16 < n := by
          linarith only [hn, Nat.cast_nonneg (α := ℝ) H1]
        have hposC : (0 : ℝ) ≤ C1 := by dsimp [C1]; positivity
        have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hM0 : (0 : ℝ) ≤ (d : ℝ) * (B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10) := by
          positivity
        have hle : 2 * (C1 : ℝ) + S + 2 * d * q.natAbs + 2 * d * z.natAbs + d * B ≤
            (d : ℝ) * (B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10) := by
          nlinarith only [hposC, hB, h1d, Nat.cast_nonneg (α := ℝ) S,
            Nat.cast_nonneg (α := ℝ) q.natAbs, Nat.cast_nonneg (α := ℝ) z.natAbs]
        have hM1 : (1 : ℝ) ≤ (d : ℝ) * (B + 2 * C1 + S + 2 * q.natAbs + 2 * z.natAbs + 10) := by
          nlinarith only [hposC, hB, h1d, Nat.cast_nonneg (α := ℝ) S,
            Nat.cast_nonneg (α := ℝ) q.natAbs, Nat.cast_nonneg (α := ℝ) z.natAbs]
        have hn1 : (1 : ℝ) ≤ n := by linarith only [hn', hM1]
        nlinarith only [hn', hle, hn1, hM0]
      have hbp : (d : ℝ) * |(Q n : ℝ) + 2 * R n - (n : ℝ)^2| ≤
          (d : ℝ) * (ε * (n : ℝ)^2 + B * (n + 1)) :=
        mul_le_mul_of_nonneg_left (hB2 n) (Nat.cast_nonneg (α := ℝ) d)
      nlinarith only [hPR, htri2, hnn, hdm, hlin_bd, hbp]
    exact hne
  -- Now deduce constant bounds for U+Y-N, M+2Y-N, and F-q*n!
  let K : ℕ := 5 * H + 8 * d + 3 * H * H + q.natAbs * H + q.natAbs + z.natAbs + 10
  have hUY0 (N : ℕ) : |((Uc N : ℤ) + Yc N) - N| ≤ 3 * H + 8 * d := by
    have h := hlin_sum N
    rw [hS_eq] at h
    have hd1 : (0 : ℤ) < d := by exact_mod_cast hd
    have : (d : ℤ) * ((Uc N : ℤ) + Yc N - N) = (d : ℤ) * ((Uc N : ℤ) + Yc N) - (d : ℤ) * N := by ring
    rw [← this, abs_mul, abs_of_pos hd1] at h
    exact le_of_mul_le_mul_left h hd1
  have hUY (N : ℕ) : |((Uc N : ℤ) + Yc N) - N| ≤ K := by
    have hKge : (3 * H + 8 * d : ℤ) ≤ K := by
      exact_mod_cast (show 3 * H + 8 * d ≤ K by dsimp [K]; omega)
    exact (hUY0 N).trans hKge
  have hUMY (N : ℕ) : |((Uc N : ℤ) - Mc N - Yc N)| ≤ 2 * H := by
    have hstep (x : ℕ) (hx : H ≤ x) : (U' x : ℤ) - M' x - Y' x = 0 := by
      have := h1 x hx; omega
    have hbd (x : ℕ) : |(U' x : ℤ) - M' x - Y' x| ≤ 2 := by
      dsimp [U', M', Y']; by_cases a : U x <;> by_cases b : M x <;> by_cases c : Y x <;> simp [a, b, c]
    rw [hUc, hMc, hYc]
    push_cast
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    calc |∑ x ∈ range N, ((U' x : ℤ) - M' x - Y' x)|
        ≤ ∑ x ∈ range N, |(U' x : ℤ) - M' x - Y' x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ range H, |(U' x : ℤ) - M' x - Y' x| := by
          by_cases hN : N ≤ H
          · exact sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun _ _ _ => abs_nonneg _)
          · rw [← sum_subset (range_mono (le_of_not_ge hN))]
            intro x _ hx
            have := hstep x (by simp at hx; omega); simp [this]
      _ ≤ ∑ _x ∈ range H, (2 : ℤ) := sum_le_sum (fun x _ => hbd x)
      _ = 2 * H := by simp [mul_comm]
  have hMY (N : ℕ) : |((Mc N : ℤ) + 2 * Yc N) - N| ≤ K := by
    have a1 := abs_le.mp (hUY0 N)
    have a2 := abs_le.mp (hUMY N)
    have hKge : (5 * H + 8 * d : ℤ) ≤ K := by
      exact_mod_cast (show 5 * H + 8 * d ≤ K by dsimp [K]; omega)
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hKge]
  have hF (n : ℕ) : |((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
      (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
      (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) - q * n| ≤ K := by
    have hP_eq : (P n : ℤ) = 2 * ∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ) := by
      dsimp [P]; push_cast; rfl
    have hQ_eq : (Q n : ℤ) = 2 * ∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ) := by
      dsimp [Q]; rw [sum_filter]; push_cast; rfl
    have hR_eq : (R n : ℤ) = 2 * ∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ) := by
      dsimp [R]; rw [sum_filter]; push_cast; rfl
    by_cases hn : H1 ≤ n
    · have hl := hline n hn
      rw [hP_eq, hQ_eq, hR_eq] at hl
      have heq_z : (∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
          (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
          (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ)) - q * n = z := by linarith only [hl]
      rw [heq_z]
      have hKge : (z.natAbs : ℤ) ≤ K := by
        exact_mod_cast (show z.natAbs ≤ K by dsimp [K]; omega)
      have hz_abs : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
      linarith only [hz_abs, hKge]
    have hsum_le (p : ℕ → Prop) [DecidablePred p] :
        (∑ i ∈ (range n).filter p, ((n - i : ℕ) : ℤ)) ≤ (n : ℤ) * n := by
      calc _ ≤ ∑ _i ∈ (range n).filter p, (n : ℤ) := sum_le_sum (fun _ _ => by omega)
        _ = ((range n).filter p).card * (n : ℤ) := by simp
        _ ≤ (n : ℤ) * n := by
            have : ((range n).filter p).card ≤ n := (card_filter_le _ _).trans_eq (card_range n)
            nlinarith [Int.natCast_nonneg n]
    have hsum_nn (p : ℕ → Prop) [DecidablePred p] :
        (0 : ℤ) ≤ ∑ i ∈ (range n).filter p, ((n - i : ℕ) : ℤ) :=
      sum_nonneg (fun _ _ => by omega)
    have hnnU := hsum_nn U; have hnnM := hsum_nn M; have hnnY := hsum_nn Y
    have hleU := hsum_le U; have hleM := hsum_le M; have hleY := hsum_le Y
    have hn2 : (n : ℤ) * n ≤ (H : ℤ) * H := by nlinarith [show (n : ℤ) ≤ H by omega]
    have hqn : |(q : ℤ) * n| ≤ (q.natAbs : ℤ) * H := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg n), Int.abs_eq_natAbs q]
      exact mul_le_mul_of_nonneg_left (by omega : (n : ℤ) ≤ H) (Int.natCast_nonneg q.natAbs)
    have hqa := abs_le.mp hqn
    have hKge : 3 * ((H : ℤ) * H) + (q.natAbs : ℤ) * H ≤ K := by
      exact_mod_cast (show 3 * (H * H) + q.natAbs * H ≤ K by dsimp [K]; rw [mul_assoc]; omega)
    have hH2 : (0 : ℤ) ≤ (H : ℤ) * H := mul_self_nonneg _
    rw [abs_le]; constructor <;> linarith only [hnnU, hnnM, hnnY, hleU, hleM, hleY, hn2, hH2, hqa.1, hqa.2, hKge]
  exact ⟨H, K, s, q, hd, hq, hs_le, hs_per, hS_eq, h1, hs_eq,
    fun x hx => by
      have h1d := h1 (x + d) (by omega)
      have hsd := hs_eq x hx
      dsimp only [U', M', Y'] at h1d hsd
      omega,
    hUY, hMY, hF, fun ε he => ⟨(hproj ε he).choose, (hproj ε he).choose_spec.1,
      fun n => ((hproj ε he).choose_spec.2 n).1⟩⟩

/-- For adjacent omitted columns (`e = c + 1`, `d = 1`), the residue signature
is identically `1`, forbidding consecutive right marks `¬(¬U x ∧ ¬U (x + 1))`
for all `x ≥ H`. -/
theorem two_omissions_adj_no_RR {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |c + 1| ≤ n ∧ V n (c + 1) = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    ∃ H : ℕ, ∀ x ≥ H,
      (if U (x + 1) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = 1 ∧
      (if M (x + 1) then (1 : ℕ) else 0) + (if Y x then 1 else 0) +
        (if Y (x + 1) then 1 else 0) = 1 ∧
      ¬ (¬ U x ∧ ¬ U (x + 1)) := by
  intro J C U M Y
  obtain ⟨H, _, s, _, _, _, _, hper, hsum, hex, hstep, hMY, _, _, _, _⟩ :=
    two_omissions_structure r hr c (c + 1) (by omega) mc me
  have hd : (c + 1 - c).toNat = 1 := by omega
  rw [hd] at hsum hstep hMY hper
  simp only [range_one, sum_singleton] at hsum
  refine ⟨H + 1, fun x hx => ?_⟩
  have hx' : H ≤ x := by omega
  have h1 := hstep x hx'
  have h2 := hMY x hx'
  have h0 : x % 1 = 0 := Nat.mod_one x
  rw [h0, hsum] at h1 h2
  refine ⟨h1, h2, ?_⟩
  rintro ⟨hux, hux1⟩
  have hex' := hex x hx'
  rw [if_neg hux] at hex'
  rw [if_neg hux1] at h1
  omega

/-- Residue-class rigidity for two omitted columns: `s = 0` classes contain only
right marks (`¬U ∧ ¬M ∧ ¬Y`), `s = 2` classes contain only left marks ending in
`Y` (`U ∧ ¬M ∧ Y`), `#{s = 0} = #{s = 2}`, and the density of `M` forces
`10 * #{s = 0} < 3 * d` (in particular `s ≡ 1` and no `R, R` at spacing `d`
for all `d ∈ {1, 2, 3}`), with no monotonicity assumption on `r i - i`. -/
theorem two_omissions_residue_rigidity {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let d := (e - c).toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    let P (n : ℕ) := 2 * ∑ i ∈ (range n).filter U, (n - i)
    ∃ (H K : ℕ) (s : ℕ → ℕ) (q : ℤ),
      0 < d ∧ 1 ≤ q ∧ (∀ t, s t ≤ 2) ∧ (∀ t, s (t % d) = s t) ∧ (∑ t ∈ range d, s t = d) ∧
      ((range d).filter (fun t => s t = 0)).card = ((range d).filter (fun t => s t = 2)).card ∧
      10 * ((range d).filter (fun t => s t = 0)).card < 3 * d ∧
      (∀ x ≥ H, s (x % d) = 0 → ¬ U x ∧ ¬ M x ∧ ¬ Y x) ∧
      (∀ x ≥ H, s (x % d) = 2 → U x ∧ ¬ M x ∧ Y x) ∧
      (∀ x ≥ H, (if U x then (1 : ℕ) else 0) = (if M x then 1 else 0) + (if Y x then 1 else 0)) ∧
      (∀ x ≥ H, (if U (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = s (x % d)) ∧
      (∀ x ≥ H, (if M (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) +
        (if Y (x + d) then 1 else 0) = s (x % d)) ∧
      (∀ N : ℕ, |(((range N).filter U).card : ℤ) + (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ N : ℕ, |(((range N).filter M).card : ℤ) + 2 * (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ n : ℕ, |((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) - q * n| ≤ K) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1)) := by
  intro J C d U M Y P
  obtain ⟨H0, K, s, q, hd, hq, hs_le, hs_per, hS_eq, hex, hstep, hMY, hUY, hMYc, hF, hP⟩ :=
    two_omissions_structure r hr c e hlt mc me
  let S0 := (range d).filter (fun t => s t = 0)
  let S1 := (range d).filter (fun t => s t = 1)
  let S2 := (range d).filter (fun t => s t = 2)
  have hpart_card : S0.card + S1.card + S2.card = d := by
    have hsum : (∑ t ∈ range d, (1 : ℕ)) =
        (∑ t ∈ range d, ((if s t = 0 then 1 else 0) + (if s t = 1 then 1 else 0) +
          (if s t = 2 then 1 else 0))) := by
      apply sum_congr rfl; intro t _
      have := hs_le t
      rcases (show s t = 0 ∨ s t = 1 ∨ s t = 2 by omega) with h | h | h <;> simp [h]
    simp only [sum_const, card_range, smul_eq_mul, mul_one, sum_add_distrib, ← sum_filter] at hsum
    dsimp [S0, S1, S2]; omega
  have hpart_sum : S1.card + 2 * S2.card = d := by
    have hsum : (∑ t ∈ range d, s t) =
        (∑ t ∈ range d, ((if s t = 1 then 1 else 0) + 2 * (if s t = 2 then 1 else 0))) := by
      apply sum_congr rfl; intro t _
      have := hs_le t
      rcases (show s t = 0 ∨ s t = 1 ∨ s t = 2 by omega) with h | h | h <;> simp [h]
    rw [hS_eq, sum_add_distrib, ← mul_sum] at hsum
    have h1 : (∑ t ∈ range d, if s t = 1 then (1 : ℕ) else 0) = S1.card := by
      rw [← sum_filter]; simp [S1]
    have h2 : (∑ t ∈ range d, if s t = 2 then (1 : ℕ) else 0) = S2.card := by
      rw [← sum_filter]; simp [S2]
    omega
  have h02 : S0.card = S2.card := by omega
  have hS1_eq : S1.card + 2 * S0.card = d := by omega
  have hrig0 (x : ℕ) (hx : H0 + d ≤ x) (hs0 : s (x % d) = 0) : ¬ U x ∧ ¬ M x ∧ ¬ Y x := by
    have hst := hstep (x - d) (by omega)
    have hxd : x - d + d = x := by omega
    have hmod : (x - d) % d = x % d := by
      conv_rhs => rw [← hxd]
      exact (Nat.add_mod_right (x - d) d).symm
    rw [hxd, hmod, hs0] at hst
    have hux : ¬ U x := fun h => by rw [if_pos h] at hst; omega
    have he := hex x (by omega)
    rw [if_neg hux] at he
    exact ⟨hux, fun h => by rw [if_pos h] at he; omega, fun h => by rw [if_pos h] at he; omega⟩
  have hrig2 (x : ℕ) (hx : H0 + d ≤ x) (hs2 : s (x % d) = 2) : U x ∧ ¬ M x ∧ Y x := by
    have hst1 := hstep (x - d) (by omega)
    have hxd : x - d + d = x := by omega
    have hmod : (x - d) % d = x % d := by
      conv_rhs => rw [← hxd]
      exact (Nat.add_mod_right (x - d) d).symm
    rw [hxd, hmod, hs2] at hst1
    have hux : U x := by by_contra h; rw [if_neg h] at hst1; split_ifs at hst1 <;> omega
    have hst2 := hstep x (by omega)
    rw [hs2] at hst2
    have hyx : Y x := by by_contra h; rw [if_neg h] at hst2; split_ifs at hst2 <;> omega
    have he := hex x (by omega)
    rw [if_pos hux, if_pos hyx] at he
    exact ⟨hux, fun h => by rw [if_pos h] at he; omega, hyx⟩
  have h10 : 10 * S0.card < 3 * d := by
    by_contra hge
    let ind1 (t : ℕ) : ℕ := if s t = 1 then 1 else 0
    have hind_per (t : ℕ) : ind1 (t % d) = ind1 t := by dsimp [ind1]; rw [hs_per]
    have hM_bd (N : ℕ) : d * ((range N).filter M).card ≤ S1.card * N + d * (H0 + 2 * d) := by
      have hsub : ((range N).filter M).card ≤ (H0 + d) + ∑ x ∈ range N, ind1 x := by
        have hle1 : ((range N).filter M).card ≤
            ((range (H0 + d)).card) + ∑ x ∈ range N, ind1 x := by
          have : (range N).filter M ⊆ range (H0 + d) ∪ (range N).filter (fun x => s (x % d) = 1) := by
            intro x hx
            obtain ⟨hxN, hMx⟩ := mem_filter.mp hx
            by_cases hlt' : x < H0 + d
            · exact mem_union_left _ (mem_range.mpr hlt')
            · refine mem_union_right _ (mem_filter.mpr ⟨hxN, ?_⟩)
              have hle2 := hs_le (x % d)
              rcases (show s (x % d) = 0 ∨ s (x % d) = 1 ∨ s (x % d) = 2 by omega) with h0 | h1 | h2
              · exact ((hrig0 x (by omega) h0).2.1 hMx).elim
              · exact h1
              · exact ((hrig2 x (by omega) h2).2.1 hMx).elim
          have hc := (card_le_card this).trans (card_union_le _ _)
          have hci : ((range N).filter (fun x => s (x % d) = 1)).card = ∑ x ∈ range N, ind1 x := by
            have hpd : ∀ t, s (t % d) = s t := hs_per
            dsimp [ind1]; rw [← sum_filter]; simp [hpd]
          rw [hci] at hc; exact hc
        simpa [card_range] using hle1
      have hper_s := periodic_sum_bound ind1 d hd hind_per N
      have hind_d : (∑ q ∈ range d, ind1 q) = S1.card := by
        dsimp [ind1, S1]; rw [← sum_filter]; simp
      have hrem_le : (∑ q ∈ range (N % d), ind1 q) ≤ S1.card := by
        calc _ ≤ ∑ q ∈ range d, ind1 q := sum_le_sum_of_subset (range_mono (Nat.mod_lt _ hd).le)
          _ = S1.card := hind_d
      rw [hind_d] at hper_s
      have hdiv : d * (N / d) ≤ N := Nat.mul_div_le N d
      have hmul1 : d * ((N / d) * S1.card) ≤ S1.card * N := by
        calc d * ((N / d) * S1.card) = S1.card * (d * (N / d)) := by ring
          _ ≤ S1.card * N := Nat.mul_le_mul_left _ hdiv
      have hS1d : S1.card ≤ d := by omega
      have hmul2 : d * S1.card ≤ d * d := Nat.mul_le_mul_left _ hS1d
      calc d * ((range N).filter M).card
          ≤ d * ((H0 + d) + ((N / d) * S1.card + S1.card)) := Nat.mul_le_mul_left d (by omega)
        _ = d * (H0 + d) + d * ((N / d) * S1.card) + d * S1.card := by ring
        _ ≤ d * (H0 + d) + S1.card * N + d * d := by omega
        _ = S1.card * N + d * (H0 + 2 * d) := by ring
    let C0 : ℤ := (d : ℤ) * (3 * K + H0 + 2 * d)
    have hUM_bd (m : ℕ) : (d : ℤ) * (2 * (((range m).filter U).card : ℤ) - m) ≤
        (S1.card : ℤ) * m + C0 := by
      have a1 := abs_le.mp (hUY m)
      have a2 := abs_le.mp (hMYc m)
      have h1z : 2 * (((range m).filter U).card : ℤ) - m ≤ (((range m).filter M).card : ℤ) + 3 * K := by
        linarith only [a1.2, a2.1]
      have h2z : (d : ℤ) * (((range m).filter M).card : ℤ) ≤
          (S1.card : ℤ) * m + (d : ℤ) * (H0 + 2 * d) := by exact_mod_cast hM_bd m
      have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
      have hm1 := mul_le_mul_of_nonneg_left h1z hd0
      dsimp [C0]; linarith only [hm1, h2z]
    have hP_bd (n : ℕ) : (d : ℤ) * (2 * (P n : ℤ) - (n : ℤ)^2) ≤
        (S1.card : ℤ) * (n : ℤ)^2 + (2 * C0 + 2 * (d : ℤ)) * (n + 1) := by
      have hP2 : (P n : ℤ) = 2 * ∑ m ∈ range (n + 1), (((range m).filter U).card : ℤ) := by
        dsimp [P]
        have he : (∑ i ∈ (range n).filter U, (n - i)) =
            ∑ x ∈ range n, (if U x then (1 : ℕ) else 0) * (n - x) := by simp [sum_filter]
        rw [he, ← double_sum_eq_hinge]
        push_cast; congr 1; apply sum_congr rfl; intro m _
        have : (∑ x ∈ range m, if U x then (1 : ℕ) else 0) = ((range m).filter U).card := by
          rw [← sum_filter]; simp
        exact_mod_cast this
      have htri : 2 * ∑ m ∈ range (n + 1), (m : ℤ) = (n : ℤ)^2 + n := by
        have heq_all : ∀ k : ℕ, 2 * ∑ m ∈ range (k + 1), m = k * (k + 1) := by
          intro k; induction k with
          | zero => simp
          | succ k ih => rw [sum_range_succ, mul_add, ih]; ring
        have htz : ((2 * ∑ m ∈ range (n + 1), m : ℕ) : ℤ) = ((n * (n + 1) : ℕ) : ℤ) :=
          congrArg Nat.cast (heq_all n)
        push_cast at htz; linarith only [htz]
      have hsum : ∑ m ∈ range (n + 1), ((d : ℤ) * (2 * (((range m).filter U).card : ℤ) - m)) ≤
          ∑ m ∈ range (n + 1), ((S1.card : ℤ) * m + C0) := sum_le_sum (fun m _ => hUM_bd m)
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const,
        card_range, nsmul_eq_mul] at hsum
      have hsum2 : 2 * ((d : ℤ) * (2 * ∑ m ∈ range (n + 1), (((range m).filter U).card : ℤ) -
          ∑ m ∈ range (n + 1), (m : ℤ))) ≤
          2 * ((S1.card : ℤ) * ∑ m ∈ range (n + 1), (m : ℤ) + (n + 1 : ℕ) * C0) := by
        linarith only [hsum]
      have hS1d : (S1.card : ℤ) ≤ d := by exact_mod_cast (by omega : S1.card ≤ d)
      have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      have hsn : (S1.card : ℤ) * n ≤ (d : ℤ) * n := mul_le_mul_of_nonneg_right hS1d hn0
      have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
      push_cast at hsum2
      rw [hP2]
      have heq_l : 2 * ((d : ℤ) * (2 * ∑ m ∈ range (n + 1), (((range m).filter U).card : ℤ) -
          ∑ m ∈ range (n + 1), (m : ℤ))) =
          (d : ℤ) * (2 * (2 * ∑ m ∈ range (n + 1), (((range m).filter U).card : ℤ))) -
          (d : ℤ) * (2 * ∑ m ∈ range (n + 1), (m : ℤ)) := by ring
      have heq_r : 2 * ((S1.card : ℤ) * ∑ m ∈ range (n + 1), (m : ℤ) + ((n : ℤ) + 1) * C0) =
          (S1.card : ℤ) * (2 * ∑ m ∈ range (n + 1), (m : ℤ)) + 2 * C0 * ((n : ℤ) + 1) := by ring
      rw [heq_l, heq_r, htri] at hsum2
      nlinarith only [hsum2, hsn, hd0, hn0]
    let gap : ℝ := Real.sqrt 2 - 7 / 5
    have hgap : 0 < gap := by dsimp [gap]; linarith [sqrt_bounds_Q.1]
    obtain ⟨B, hB, hBbd⟩ := hP (gap / 4) (by positivity)
    let M0 : ℝ := 2 * (d : ℝ) * B + 2 * (C0 : ℝ) + 2 * (d : ℝ)
    have hM0_nn : 0 ≤ M0 := by dsimp [M0, C0]; positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * M0 / gap + 2)
    have hn1 : (1 : ℝ) ≤ n := by linarith only [hn, div_nonneg (show 0 ≤ 4 * M0 by linarith) hgap.le]
    have hPr := (abs_le.mp (hBbd n)).1
    have hPb : (d : ℝ) * (2 * (P n : ℝ) - (n : ℝ)^2) ≤
        (S1.card : ℝ) * (n : ℝ)^2 + (2 * (C0 : ℝ) + 2 * (d : ℝ)) * (n + 1) := by
      exact_mod_cast hP_bd n
    have hS1_le : (S1.card : ℝ) ≤ (2 / 5 : ℝ) * d := by
      have : 5 * S1.card ≤ 2 * d := by omega
      have : (5 : ℝ) * S1.card ≤ 2 * d := by exact_mod_cast this
      linarith
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hlo1 : (d : ℝ) * ((2 / 5 + gap / 2) * (n : ℝ)^2 - 2 * B * (n + 1)) ≤
        (d : ℝ) * (2 * (P n : ℝ) - (n : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ hd_pos.le
      dsimp [gap] at *; linarith only [hPr]
    have hhi1 : (S1.card : ℝ) * (n : ℝ)^2 ≤ (2 / 5 : ℝ) * d * (n : ℝ)^2 :=
      mul_le_mul_of_nonneg_right hS1_le (sq_nonneg _)
    have hgap_n : 4 * M0 < gap * (n : ℝ) := by
      have := (div_lt_iff₀ hgap).mp (by linarith only [hn] : 4 * M0 / gap < n)
      linarith only [this]
    have hmul_gap : (d : ℝ) * (gap / 2) * (n : ℝ)^2 ≤ M0 * (n + 1) := by
      dsimp [M0]; linarith only [hlo1, hPb, hhi1]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hM_lt : M0 * ((n : ℝ) + 1) < (gap / 2) * (n : ℝ)^2 := by
      nlinarith only [hgap_n, hn1, hM0_nn, hgap]
    have hge1 : (gap / 2) * (n : ℝ)^2 ≤ (d : ℝ) * (gap / 2) * (n : ℝ)^2 := by
      have : (0 : ℝ) ≤ (gap / 2) * (n : ℝ)^2 := by positivity
      nlinarith only [hd1, this]
    linarith only [hmul_gap, hM_lt, hge1]
  exact ⟨H0 + d, K, s, q, hd, hq, hs_le, hs_per, hS_eq, h02, h10, hrig0, hrig2,
    fun x hx => hex x (by omega), fun x hx => hstep x (by omega), fun x hx => hMY x (by omega),
    hUY, hMYc, hF, hP⟩

/-- For any two omitted columns at gap `d ∈ {1, 2, 3}`, the residue signature
is identically `1` and no two right marks occur at spacing `d` past `H`
(with no monotonicity assumption on `r i - i`). -/
theorem two_omissions_gap_le3_no_RR {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e) (hgap : (e - c).toNat ≤ 3)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let d := (e - c).toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    ∃ H : ℕ, ∀ x ≥ H,
      (if U (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = 1 ∧
      (if M (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) +
        (if Y (x + d) then 1 else 0) = 1 ∧
      ¬ (¬ U x ∧ ¬ U (x + d)) := by
  intro J C d U M Y
  obtain ⟨H, _, s, _, hd, _, hs_le, hper, hsum, h02, h10, _, _, hex, hstep, hMY, _, _, _, _⟩ :=
    two_omissions_residue_rigidity r hr c e hlt mc me
  change 0 < d at hd
  change ∀ t, s (t % d) = s t at hper
  change ((range d).filter (fun t => s t = 0)).card = ((range d).filter (fun t => s t = 2)).card at h02
  change 10 * ((range d).filter (fun t => s t = 0)).card < 3 * d at h10
  have hS0 : ((range d).filter (fun t => s t = 0)).card = 0 := by omega
  have hS2 : ((range d).filter (fun t => s t = 2)).card = 0 := by omega
  have hs1 (t : ℕ) : s t = 1 := by
    have hm := Nat.mod_lt t hd
    rw [← hper t]
    have hle := hs_le (t % d)
    have hne0 : s (t % d) ≠ 0 := fun h0 => by
      have : 0 < ((range d).filter (fun u => s u = 0)).card :=
        card_pos.mpr ⟨t % d, mem_filter.mpr ⟨mem_range.mpr hm, h0⟩⟩
      omega
    have hne2 : s (t % d) ≠ 2 := fun h2 => by
      have : 0 < ((range d).filter (fun u => s u = 2)).card :=
        card_pos.mpr ⟨t % d, mem_filter.mpr ⟨mem_range.mpr hm, h2⟩⟩
      omega
    omega
  refine ⟨H, fun x hx => ?_⟩
  have h1 := hstep x hx
  have h2 := hMY x hx
  rw [hs1] at h1 h2
  refine ⟨h1, h2, ?_⟩
  rintro ⟨hux, huxd⟩
  have he := hex x hx
  rw [if_neg hux] at he
  rw [if_neg huxd] at h1
  omega

private lemma cone_succ (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range (n + 1), (f j : ℤ) * (((n + 1) - j : ℕ) : ℤ)) =
      (∑ j ∈ range n, (f j : ℤ) * ((n - j : ℕ) : ℤ)) + (∑ j ∈ range (n + 1), (f j : ℤ)) := by
  rw [count_succ, sum_range_succ, show n + 1 - n = 1 by omega, Nat.cast_one, mul_one, ← add_assoc]
  congr 1; rw [← sum_add_distrib]
  apply sum_congr rfl; intro i hi
  have := mem_range.mp hi
  rw [show n + 1 - i = n - i + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

private lemma short_window (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (a n : ℕ) :
    0 ≤ (∑ j ∈ range (n + a), (f j : ℤ)) - (∑ j ∈ range n, (f j : ℤ)) ∧
    (∑ j ∈ range (n + a), (f j : ℤ)) - (∑ j ∈ range n, (f j : ℤ)) ≤ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc, count_succ]
    have := hf (n + a); omega

private lemma short_area (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (a n : ℕ) :
    0 ≤ (∑ j ∈ range (n + a), (f j : ℤ) * (((n + a) - j : ℕ) : ℤ)) -
        (∑ j ∈ range n, (f j : ℤ) * ((n - j : ℕ) : ℤ)) - a * (∑ j ∈ range n, (f j : ℤ)) ∧
    (∑ j ∈ range (n + a), (f j : ℤ) * (((n + a) - j : ℕ) : ℤ)) -
        (∑ j ∈ range n, (f j : ℤ) * ((n - j : ℕ) : ℤ)) - a * (∑ j ∈ range n, (f j : ℤ)) ≤
      (a : ℤ)^2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have b := short_window f hf (a + 1) n
    rw [← Nat.add_assoc] at b
    rw [← Nat.add_assoc, cone_succ]
    push_cast at *
    constructor <;> linarith [Int.natCast_nonneg a]

private lemma adjust (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (a b : ℕ) :
    ∃ K : ℤ, ∀ n : ℕ,
      |(∑ j ∈ range (n + a), (f j : ℤ) * (((n + a) - j : ℕ) : ℤ)) -
       (∑ j ∈ range (n + b), (f j : ℤ) * (((n + b) - j : ℕ) : ℤ)) -
       ((a : ℤ) - b) * (∑ j ∈ range (n + b), (f j : ℤ))| ≤ K := by
  refine ⟨(a : ℤ)^2 + (b : ℤ)^2 + |(a : ℤ) - b| * b, fun n => ?_⟩
  have u := short_area f hf a n
  have v := short_area f hf b n
  have w := short_window f hf b n
  have e : |(∑ j ∈ range (n + b), (f j : ℤ)) - (∑ j ∈ range n, (f j : ℤ))| ≤ (b : ℤ) := by
    rw [abs_le]; omega
  have h := mul_le_mul_of_nonneg_left e (abs_nonneg ((a : ℤ) - b))
  rw [← abs_mul, abs_le] at h
  rw [abs_le]
  constructor <;> linarith only [u.1, u.2, v.1, v.2, h.1, h.2, sq_nonneg (a : ℤ), sq_nonneg (b : ℤ)]

private lemma side_agreement {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) (J C : ℕ) :
    ∃ H, ∀ i, H < r i → (i + J < r i + C ↔ i < r i) := by
  obtain ⟨A, hA⟩ := narrow_band_Y r hr J 0 (J + 1)
  obtain ⟨B, hB⟩ := narrow_band_Y r hr 0 0 C
  refine ⟨A + B, fun i hi => ?_⟩
  constructor
  · intro e; by_contra! hn; have := hB i (by omega) (by omega); omega
  · intro e; by_contra! hn; have := hA i (by omega) (by omega); omega

private lemma slope_from_line (r : ℕ → ℕ) (J C H1 : ℕ) (q0 z0 : ℤ)
    (hex1 : ∀ x ≥ H1,
      (if x + J < r x + C then (1 : ℕ) else 0) =
      (if ∃ i, i + J < r i + C ∧ r i + C = x + J then (1 : ℕ) else 0) +
      (if ∃ i, i + J < r i + C ∧ 2 * (r i + C) = x + 2 * J + i then (1 : ℕ) else 0))
    (hline : ∀ n ≥ H1,
      ((2 * ∑ i ∈ (range n).filter (fun i => i + J < r i + C), (n - i) : ℕ) : ℤ) -
      ((2 * ∑ x ∈ range n, if ∃ i, i + J < r i + C ∧ r i + C = x + J then n - x else 0 : ℕ) : ℤ) -
      ((2 * ∑ x ∈ range n, if ∃ i, i + J < r i + C ∧ 2 * (r i + C) = x + 2 * J + i then n - x else 0 : ℕ) : ℤ) =
      2 * q0 * n + 2 * z0)
    (n : ℕ) (hn : H1 ≤ n) :
    (∑ j ∈ range n,
      (((if j + J < r j + C then (1 : ℕ) else 0 : ℕ) : ℤ) -
       ((if ∃ i, i + J < r i + C ∧ r i + C = j + J then (1 : ℕ) else 0 : ℕ) : ℤ) -
       ((if ∃ i, i + J < r i + C ∧ 2 * (r i + C) = j + 2 * J + i then (1 : ℕ) else 0 : ℕ) : ℤ))) = q0 := by
  let Uc (i : ℕ) := if i + J < r i + C then (1 : ℕ) else 0
  let Mc (x : ℕ) := if ∃ i, i + J < r i + C ∧ r i + C = x + J then (1 : ℕ) else 0
  let Yc (x : ℕ) := if ∃ i, i + J < r i + C ∧ 2 * (r i + C) = x + 2 * J + i then (1 : ℕ) else 0
  have hl1 := hline n hn
  have hl2 := hline (n + 1) (by omega)
  have hstep_cone (f : ℕ → ℕ) (k : ℕ) :
      (∑ x ∈ range (k + 1), (f x : ℤ) * ((k + 1 - x : ℕ) : ℤ)) -
      (∑ x ∈ range k, (f x : ℤ) * ((k - x : ℕ) : ℤ)) = ∑ x ∈ range (k + 1), (f x : ℤ) := by
    linarith [cone_succ f k]
  have hU' (k : ℕ) : (∑ x ∈ range k, (Uc x : ℤ) * ((k - x : ℕ) : ℤ)) =
      ∑ i ∈ (range k).filter (fun i => i + J < r i + C), ((k - i : ℕ) : ℤ) := by
    simp only [Uc, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
  have hM' (k : ℕ) : (∑ x ∈ range k, (Mc x : ℤ) * ((k - x : ℕ) : ℤ)) =
      ∑ x ∈ range k, ((if ∃ i, i + J < r i + C ∧ r i + C = x + J then
        k - x else 0 : ℕ) : ℤ) := by
    apply sum_congr rfl; intro x _; dsimp [Mc]; split_ifs <;> simp
  have hY' (k : ℕ) : (∑ x ∈ range k, (Yc x : ℤ) * ((k - x : ℕ) : ℤ)) =
      ∑ x ∈ range k, ((if ∃ i, i + J < r i + C ∧ 2 * (r i + C) = x + 2 * J + i then
        k - x else 0 : ℕ) : ℤ) := by
    apply sum_congr rfl; intro x _; dsimp [Yc]; split_ifs <;> simp
  have hsU := hstep_cone Uc n
  have hsM := hstep_cone Mc n
  have hsY := hstep_cone Yc n
  have htop : (Uc n : ℤ) - Mc n - Yc n = 0 := by
    have hh := hex1 n hn
    dsimp [Uc, Mc, Yc]
    by_cases h1 : n + J < r n + C <;>
      by_cases h2 : ∃ i, i + J < r i + C ∧ r i + C = n + J <;>
      by_cases h3 : ∃ i, i + J < r i + C ∧ 2 * (r i + C) = n + 2 * J + i <;>
      simp [h1, h2, h3] at hh ⊢
  rw [count_succ] at hsU hsM hsY
  rw [hU' n, hU' (n + 1)] at hsU
  rw [hM' n, hM' (n + 1)] at hsM
  rw [hY' n, hY' (n + 1)] at hsY
  have hl1' : 2 * (∑ i ∈ (range n).filter (fun i => i + J < r i + C), ((n - i : ℕ) : ℤ)) -
      2 * (∑ x ∈ range n, ((if ∃ i, i + J < r i + C ∧ r i + C = x + J then n - x else 0 : ℕ) : ℤ)) -
      2 * (∑ x ∈ range n, ((if ∃ i, i + J < r i + C ∧ 2 * (r i + C) = x + 2 * J + i then n - x else 0 : ℕ) : ℤ)) =
      2 * q0 * n + 2 * z0 := by exact_mod_cast hl1
  have hl2' : 2 * (∑ i ∈ (range (n + 1)).filter (fun i => i + J < r i + C), ((n + 1 - i : ℕ) : ℤ)) -
      2 * (∑ x ∈ range (n + 1), ((if ∃ i, i + J < r i + C ∧ r i + C = x + J then n + 1 - x else 0 : ℕ) : ℤ)) -
      2 * (∑ x ∈ range (n + 1), ((if ∃ i, i + J < r i + C ∧ 2 * (r i + C) = x + 2 * J + i then n + 1 - x else 0 : ℕ) : ℤ)) =
      2 * q0 * (n + 1) + 2 * z0 := by exact_mod_cast hl2
  push_cast at hl1' hl2' hsU hsM hsY
  change (∑ j ∈ range n, ((Uc j : ℤ) - Mc j - Yc j)) = q0
  rw [sum_sub_distrib, sum_sub_distrib]
  linarith only [hl1', hl2', hsU, hsM, hsY, htop]

private lemma hit_unique_col {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (covered : ∀ t : ℤ, t ≠ c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (t : ℤ) (ht : t ≠ c) : ∃ i : ℕ, (i : ℤ) - r i = t := by
  obtain ⟨n, hn, hv⟩ := covered t ht
  have hle : (n : ℤ) + t ≥ 0 := by have := abs_le.mp hn; omega
  let i := ((n : ℤ) + t).toNat
  have hi_eq : (i : ℤ) = (n : ℤ) + t := Int.toNat_of_nonneg hle
  have hi : i ≤ 2 * n := by have := abs_le.mp hn; omega
  have heq : (n : ℤ)^2 + n + t = ((n * n + i : ℕ) : ℤ) := by
    push_cast; rw [pow_two]; linarith only [hi_eq]
  unfold V at hv; rw [heq, Int.toNat_natCast] at hv
  have hri := actual_left_injective (hr i).1 hi ((hr i).2.trans hv.symm)
  exact ⟨i, by omega⟩

private lemma sum_mem_indicator_eq (T : Finset ℕ) (n : ℕ) (hsub : T ⊆ range n) :
    (∑ j ∈ range n, ((if j ∈ T then (1 : ℕ) else 0 : ℕ) : ℤ)) = (T.card : ℤ) := by
  have : (∑ j ∈ range n, (if j ∈ T then (1 : ℕ) else 0)) = T.card := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]; simp
  exact_mod_cast this

private lemma single_omission_slope_nonneg {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (hc0 : 0 ≤ c) (covered : ∀ t : ℤ, t ≠ c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (H H1 : ℕ) (q0 : ℤ)
    (hsum_const : ∀ n, H1 ≤ n →
      (∑ j ∈ range n,
        (((if j + (-c).toNat < r j + c.toNat then (1 : ℕ) else 0 : ℕ) : ℤ) -
         ((if ∃ i, i + (-c).toNat < r i + c.toNat ∧ r i + c.toNat = j + (-c).toNat then (1 : ℕ) else 0 : ℕ) : ℤ) -
         ((if ∃ i, i + (-c).toNat < r i + c.toNat ∧ 2 * (r i + c.toNat) = j + 2 * (-c).toNat + i then (1 : ℕ) else 0 : ℕ) : ℤ))) = q0)
    (hAc_const : ∀ n, H ≤ n →
      ((∑ j ∈ range (n + 2 * c.toNat), ((if j < r j then (1 : ℕ) else 0 : ℕ) : ℤ)) -
       (∑ j ∈ range (n + (c.toNat + (-c).toNat)), ((if ∃ i, i < r i ∧ r i = j then (1 : ℕ) else 0 : ℕ) : ℤ)) -
       (∑ j ∈ range (n + 2 * (-c).toNat), ((if ∃ i, i < r i ∧ 2 * r i = j + i then (1 : ℕ) else 0 : ℕ) : ℤ))) =
      ((∑ j ∈ range (H + 2 * c.toNat), ((if j < r j then (1 : ℕ) else 0 : ℕ) : ℤ)) -
       (∑ j ∈ range (H + (c.toNat + (-c).toNat)), ((if ∃ i, i < r i ∧ r i = j then (1 : ℕ) else 0 : ℕ) : ℤ)) -
       (∑ j ∈ range (H + 2 * (-c).toNat), ((if ∃ i, i < r i ∧ 2 * r i = j + i then (1 : ℕ) else 0 : ℕ) : ℤ)))) :
    let U (t : ℕ) := if t < r t then (1 : ℕ) else 0
    let M (t : ℕ) := if ∃ i, i < r i ∧ r i = t then (1 : ℕ) else 0
    let Y (t : ℕ) := if ∃ i, i < r i ∧ 2 * r i = t + i then (1 : ℕ) else 0
    let J := (-c).toNat
    let C := c.toNat
    ((∑ j ∈ range (H + 2 * C), (U j : ℤ)) -
     (∑ j ∈ range (H + (C + J)), (M j : ℤ)) -
     (∑ j ∈ range (H + 2 * J), (Y j : ℤ))) - c = q0 := by
  intro U M Y J C
  let Uc (i : ℕ) := if i + J < r i + C then (1 : ℕ) else 0
  let Mc (x : ℕ) := if ∃ i, i + J < r i + C ∧ r i + C = x + J then (1 : ℕ) else 0
  let Yc (x : ℕ) := if ∃ i, i + J < r i + C ∧ 2 * (r i + C) = x + 2 * J + i then (1 : ℕ) else 0
  let Ac (n : ℕ) := (∑ j ∈ range (n + 2 * C), (U j : ℤ)) -
    (∑ j ∈ range (n + (C + J)), (M j : ℤ)) - (∑ j ∈ range (n + 2 * J), (Y j : ℤ))
  change Ac H - c = q0
  have hJ0 : J = 0 := by dsimp [J]; omega
  have hcC : (C : ℤ) = c := by dsimp [C]; omega
  have hex_col (p : ℕ) (hp : p < C) : ∃ i, r i + p = i := by
    obtain ⟨i, hi⟩ := hit_unique_col r hr c covered (p : ℤ) (by omega)
    exact ⟨i, by omega⟩
  choose idx hidx using fun p : Fin C => hex_col p.1 p.2
  let S : Finset ℕ := Finset.univ.image idx
  have hS_card : S.card = C := by
    rw [card_image_of_injective _ (fun p₁ p₂ e => by
      apply Fin.ext; have h1 := hidx p₁; have h2 := hidx p₂; rw [e] at h1; omega)]
    simp
  let N := H + H1 + 2 * C + (S.sup (fun i => 2 * r i + 2 * C + 1)) + 1
  have hmem_S (i : ℕ) : i ∈ S ↔ (r i ≤ i ∧ i < r i + C) := by
    constructor
    · intro hi
      obtain ⟨p, _, rfl⟩ := mem_image.mp hi
      have := hidx p; omega
    · rintro ⟨h1, h2⟩
      refine mem_image.mpr ⟨⟨i - r i, by omega⟩, mem_univ _, ?_⟩
      exact projection_inj_Y r hr _ _ (Or.inl (by have hp := hidx ⟨i - r i, by omega⟩; dsimp at hp; omega))
  have hS_sub : S ⊆ range (N + 2 * C) := fun i hi => by
    have hle := le_sup (f := fun i => 2 * r i + 2 * C + 1) hi
    have : i ≤ 2 * r i := (hr i).1
    exact mem_range.mpr (by dsimp [N]; omega)
  have hS_subM : S.image r ⊆ range (N + C) := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hle := le_sup (f := fun i => 2 * r i + 2 * C + 1) hi
    exact mem_range.mpr (by dsimp [N]; omega)
  have hS_subY : S.image (fun i => 2 * r i - i) ⊆ range N := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hle := le_sup (f := fun i => 2 * r i + 2 * C + 1) hi
    exact mem_range.mpr (by dsimp [N]; omega)
  have hU_eq : (∑ j ∈ range (N + 2 * C), (Uc j : ℤ)) =
      (∑ j ∈ range (N + 2 * C), (U j : ℤ)) + C := by
    have h1 : ∀ j, Uc j = U j + if j ∈ S then 1 else 0 := fun j => by
      dsimp [Uc, U]; rw [hJ0, add_zero]
      by_cases hj : j ∈ S
      · have hms := (hmem_S j).mp hj
        rw [if_pos (by omega), if_neg (by omega), if_pos hj]
      · have hn : ¬ (r j ≤ j ∧ j < r j + C) := fun h => hj ((hmem_S j).mpr h)
        by_cases hlt : j < r j
        · rw [if_pos (by omega), if_pos hlt, if_neg hj]
        · rw [if_neg (by omega), if_neg hlt, if_neg hj]
    simp_rw [h1, Nat.cast_add, sum_add_distrib]
    rw [sum_mem_indicator_eq S (N + 2 * C) hS_sub, hS_card]
  have hM_eq : (∑ j ∈ range (N + 2 * C), (Mc j : ℤ)) =
      (∑ j ∈ range (N + C), (M j : ℤ)) + C := by
    have hlo : ∀ j < C, Mc j = 0 := fun j hj => by
      dsimp [Mc]; rw [if_neg]; rintro ⟨i, _, he⟩; omega
    have hhi : ∀ j, Mc (j + C) = M j + if j ∈ S.image r then 1 else 0 := fun j => by
      dsimp [Mc, M]; rw [hJ0, add_zero]
      have e1 : (∃ i, i < r i + C ∧ r i + C = j + C + 0) ↔
          (∃ i, i < r i ∧ r i = j) ∨ j ∈ S.image r := by
        constructor
        · rintro ⟨i, h1, h2⟩
          rcases lt_or_ge i (r i) with h | h
          · exact Or.inl ⟨i, h, by omega⟩
          · exact Or.inr (mem_image.mpr ⟨i, (hmem_S i).mpr ⟨h, by omega⟩, by omega⟩)
        · rintro (⟨i, h1, h2⟩ | hj)
          · exact ⟨i, by omega, by omega⟩
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
            have := (hmem_S i).mp hi; exact ⟨i, by omega, by omega⟩
      have hdisj : ¬ ((∃ i, i < r i ∧ r i = j) ∧ j ∈ S.image r) := by
        rintro ⟨⟨i, hi, rfl⟩, hj⟩
        obtain ⟨k, hk, he⟩ := mem_image.mp hj
        have := row_inj_Y r hr he; subst k
        have := (hmem_S i).mp hk; omega
      simp only [add_zero] at e1 ⊢
      by_cases ha : ∃ i, i < r i ∧ r i = j <;> by_cases hb : j ∈ S.image r
      · exact (hdisj ⟨ha, hb⟩).elim
      · have ha' : ∃ i, i < r i + C ∧ r i + C = j + C := e1.mpr (Or.inl ha)
        rw [if_pos ha', if_pos ha, if_neg hb]
      · have ha' : ∃ i, i < r i + C ∧ r i + C = j + C := e1.mpr (Or.inr hb)
        rw [if_pos ha', if_neg ha, if_pos hb]
      · have ha' : ¬ ∃ i, i < r i + C ∧ r i + C = j + C := fun h =>
          (e1.mp h).elim ha hb
        rw [if_neg ha', if_neg ha, if_neg hb]
    have hsplit : (∑ j ∈ range (N + 2 * C), (Mc j : ℤ)) =
        (∑ j ∈ range C, (Mc j : ℤ)) + ∑ j ∈ range (N + C), (Mc (j + C) : ℤ) := by
      rw [show N + 2 * C = C + (N + C) by omega, sum_range_add]
      congr 1; exact sum_congr rfl (fun j _ => by rw [Nat.add_comm])
    rw [hsplit, sum_eq_zero (fun j hj => by simp [hlo j (mem_range.mp hj)]), zero_add]
    simp_rw [hhi, Nat.cast_add, sum_add_distrib]
    have hinj : (S.image r).card = C := by
      rw [card_image_of_injOn (fun i _ j _ e => row_inj_Y r hr e), hS_card]
    rw [sum_mem_indicator_eq (S.image r) (N + C) hS_subM, hinj]
  have hY_eq : (∑ j ∈ range (N + 2 * C), (Yc j : ℤ)) =
      (∑ j ∈ range N, (Y j : ℤ)) + C := by
    have hlo : ∀ j < 2 * C, Yc j = 0 := fun j hj => by
      dsimp [Yc]; rw [if_neg]; rintro ⟨i, _, he⟩; have := (hr i).1; omega
    have hhi : ∀ j, Yc (j + 2 * C) = Y j + if j ∈ S.image (fun i => 2 * r i - i) then 1 else 0 :=
      fun j => by
        dsimp [Yc, Y]; simp only [hJ0, add_zero, Nat.mul_zero]
        have e1 : (∃ i, i < r i + C ∧ 2 * (r i + C) = j + 2 * C + i) ↔
            (∃ i, i < r i ∧ 2 * r i = j + i) ∨ j ∈ S.image (fun i => 2 * r i - i) := by
          constructor
          · rintro ⟨i, h1, h2⟩
            rcases lt_or_ge i (r i) with h | h
            · exact Or.inl ⟨i, h, by omega⟩
            · exact Or.inr (mem_image.mpr ⟨i, (hmem_S i).mpr ⟨h, by omega⟩, by omega⟩)
          · rintro (⟨i, h1, h2⟩ | hj)
            · exact ⟨i, by omega, by omega⟩
            · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
              have := (hmem_S i).mp hi; have := (hr i).1; exact ⟨i, by omega, by omega⟩
        have hdisj : ¬ ((∃ i, i < r i ∧ 2 * r i = j + i) ∧
            j ∈ S.image (fun i => 2 * r i - i)) := by
          rintro ⟨⟨i, hi, he1⟩, hj⟩
          obtain ⟨k, hk, he2⟩ := mem_image.mp hj
          have := (hr k).1
          have := projection_inj_Y r hr i k (Or.inr (by omega)); subst k
          have := (hmem_S i).mp hk; omega
        by_cases ha : ∃ i, i < r i ∧ 2 * r i = j + i <;>
          by_cases hb : j ∈ S.image (fun i => 2 * r i - i)
        · exact (hdisj ⟨ha, hb⟩).elim
        · have ha' := e1.mpr (Or.inl ha); rw [if_pos ha', if_pos ha, if_neg hb]
        · have ha' := e1.mpr (Or.inr hb); rw [if_pos ha', if_neg ha, if_pos hb]
        · have ha' : ¬ ∃ i, i < r i + C ∧ 2 * (r i + C) = j + 2 * C + i :=
            fun h => (e1.mp h).elim ha hb
          rw [if_neg ha', if_neg ha, if_neg hb]
    have hsplit : (∑ j ∈ range (N + 2 * C), (Yc j : ℤ)) =
        (∑ j ∈ range (2 * C), (Yc j : ℤ)) + ∑ j ∈ range N, (Yc (j + 2 * C) : ℤ) := by
      rw [show N + 2 * C = 2 * C + N by omega, sum_range_add]
      congr 1; exact sum_congr rfl (fun j _ => by rw [Nat.add_comm])
    rw [hsplit, sum_eq_zero (fun j hj => by simp [hlo j (mem_range.mp hj)]), zero_add]
    simp_rw [hhi, Nat.cast_add, sum_add_distrib]
    have hinj : (S.image (fun i => 2 * r i - i)).card = C := by
      rw [card_image_of_injOn (fun i _ j _ e => by
        have := (hr i).1; have := (hr j).1
        exact projection_inj_Y r hr i j (Or.inr (by omega))), hS_card]
    rw [sum_mem_indicator_eq (S.image (fun i => 2 * r i - i)) N hS_subY, hinj]
  have hAcN : Ac N = Ac H := hAc_const N (by dsimp [N]; omega)
  have hqN := hsum_const (N + 2 * C) (by dsimp [N]; omega)
  rw [sum_sub_distrib, sum_sub_distrib] at hqN
  have hAc_def : Ac N = (∑ j ∈ range (N + 2 * C), (U j : ℤ)) -
      (∑ j ∈ range (N + C), (M j : ℤ)) - (∑ j ∈ range N, (Y j : ℤ)) := by
    dsimp [Ac]; rw [hJ0]; simp only [add_zero, Nat.mul_zero]
  linarith only [hAcN, hAc_def, hqN, hU_eq, hM_eq, hY_eq, hcC]

private lemma single_omission_slope_neg {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (hc0 : c < 0) (covered : ∀ t : ℤ, t ≠ c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (miss : ∀ i : ℕ, r i + c.toNat ≠ i + (-c).toNat)
    (H H1 : ℕ) (q0 : ℤ)
    (hsum_const : ∀ n, H1 ≤ n →
      (∑ j ∈ range n,
        (((if j + (-c).toNat < r j + c.toNat then (1 : ℕ) else 0 : ℕ) : ℤ) -
         ((if ∃ i, i + (-c).toNat < r i + c.toNat ∧ r i + c.toNat = j + (-c).toNat then (1 : ℕ) else 0 : ℕ) : ℤ) -
         ((if ∃ i, i + (-c).toNat < r i + c.toNat ∧ 2 * (r i + c.toNat) = j + 2 * (-c).toNat + i then (1 : ℕ) else 0 : ℕ) : ℤ))) = q0)
    (hAc_const : ∀ n, H ≤ n →
      ((∑ j ∈ range (n + 2 * c.toNat), ((if j < r j then (1 : ℕ) else 0 : ℕ) : ℤ)) -
       (∑ j ∈ range (n + (c.toNat + (-c).toNat)), ((if ∃ i, i < r i ∧ r i = j then (1 : ℕ) else 0 : ℕ) : ℤ)) -
       (∑ j ∈ range (n + 2 * (-c).toNat), ((if ∃ i, i < r i ∧ 2 * r i = j + i then (1 : ℕ) else 0 : ℕ) : ℤ))) =
      ((∑ j ∈ range (H + 2 * c.toNat), ((if j < r j then (1 : ℕ) else 0 : ℕ) : ℤ)) -
       (∑ j ∈ range (H + (c.toNat + (-c).toNat)), ((if ∃ i, i < r i ∧ r i = j then (1 : ℕ) else 0 : ℕ) : ℤ)) -
       (∑ j ∈ range (H + 2 * (-c).toNat), ((if ∃ i, i < r i ∧ 2 * r i = j + i then (1 : ℕ) else 0 : ℕ) : ℤ)))) :
    let U (t : ℕ) := if t < r t then (1 : ℕ) else 0
    let M (t : ℕ) := if ∃ i, i < r i ∧ r i = t then (1 : ℕ) else 0
    let Y (t : ℕ) := if ∃ i, i < r i ∧ 2 * r i = t + i then (1 : ℕ) else 0
    let J := (-c).toNat
    let C := c.toNat
    ((∑ j ∈ range (H + 2 * C), (U j : ℤ)) -
     (∑ j ∈ range (H + (C + J)), (M j : ℤ)) -
     (∑ j ∈ range (H + 2 * J), (Y j : ℤ))) - c = q0 + 1 := by
  intro U M Y J C
  let Uc (i : ℕ) := if i + J < r i + C then (1 : ℕ) else 0
  let Mc (x : ℕ) := if ∃ i, i + J < r i + C ∧ r i + C = x + J then (1 : ℕ) else 0
  let Yc (x : ℕ) := if ∃ i, i + J < r i + C ∧ 2 * (r i + C) = x + 2 * J + i then (1 : ℕ) else 0
  let Ac (n : ℕ) := (∑ j ∈ range (n + 2 * C), (U j : ℤ)) -
    (∑ j ∈ range (n + (C + J)), (M j : ℤ)) - (∑ j ∈ range (n + 2 * J), (Y j : ℤ))
  change Ac H - c = q0 + 1
  have hC0 : C = 0 := by dsimp [C]; omega
  have hcJ : (J : ℤ) = -c := by dsimp [J]; omega
  have hex_col (p : ℕ) (hp : p < J - 1) : ∃ i, r i = i + (p + 1) := by
    obtain ⟨i, hi⟩ := hit_unique_col r hr c covered (-((p + 1 : ℕ) : ℤ)) (by omega)
    exact ⟨i, by omega⟩
  choose idx hidx using fun p : Fin (J - 1) => hex_col p.1 p.2
  let S : Finset ℕ := Finset.univ.image idx
  have hS_card : S.card = J - 1 := by
    rw [card_image_of_injective _ (fun p₁ p₂ e => by
      apply Fin.ext; have h1 := hidx p₁; have h2 := hidx p₂; rw [e] at h1; omega)]
    simp
  let N := H + H1 + 2 * J + (S.sup (fun i => 2 * r i + 2 * J + 1)) + 1
  have hmem_S (i : ℕ) : i ∈ S ↔ (i < r i ∧ r i < i + J) := by
    constructor
    · intro hi
      obtain ⟨p, _, rfl⟩ := mem_image.mp hi
      have := hidx p; omega
    · rintro ⟨h1, h2⟩
      refine mem_image.mpr ⟨⟨r i - i - 1, by omega⟩, mem_univ _, ?_⟩
      exact projection_inj_Y r hr _ _ (Or.inl (by have hp := hidx ⟨r i - i - 1, by omega⟩; dsimp at hp; omega))
  have hS_sub : S ⊆ range N := fun i hi => by
    have hle := le_sup (f := fun i => 2 * r i + 2 * J + 1) hi
    have := (hr i).1; exact mem_range.mpr (by dsimp [N]; omega)
  have hS_subM : S.image r ⊆ range (N + J) := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hle := le_sup (f := fun i => 2 * r i + 2 * J + 1) hi
    exact mem_range.mpr (by dsimp [N]; omega)
  have hS_subY : S.image (fun i => 2 * r i - i) ⊆ range (N + 2 * J) := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hle := le_sup (f := fun i => 2 * r i + 2 * J + 1) hi
    exact mem_range.mpr (by dsimp [N]; omega)
  have hU_eq : (∑ j ∈ range N, (U j : ℤ)) =
      (∑ j ∈ range N, (Uc j : ℤ)) + (J - 1 : ℕ) := by
    have h1 : ∀ j, U j = Uc j + if j ∈ S then 1 else 0 := fun j => by
      dsimp [Uc, U]; rw [hC0, add_zero]
      have hmj : r j + C ≠ j + J := miss j
      rw [hC0, add_zero] at hmj
      by_cases hj : j ∈ S
      · have hms := (hmem_S j).mp hj
        rw [if_pos hms.1, if_neg (by omega), if_pos hj]
      · have hn : ¬ (j < r j ∧ r j < j + J) := fun h => hj ((hmem_S j).mpr h)
        by_cases hlt : j + J < r j
        · rw [if_pos (by omega), if_pos hlt, if_neg hj]
        · rw [if_neg (by omega), if_neg hlt, if_neg hj]
    simp_rw [h1, Nat.cast_add, sum_add_distrib]
    rw [sum_mem_indicator_eq S N hS_sub, hS_card]
  have hM_eq : (∑ j ∈ range (N + J), (M j : ℤ)) =
      (∑ j ∈ range N, (Mc j : ℤ)) + (J - 1 : ℕ) := by
    have hlo : ∀ j < J, M j = (if j ∈ S.image r then 1 else 0) := fun j hj => by
      dsimp [M]
      by_cases h1 : ∃ i, i < r i ∧ r i = j
      · obtain ⟨i, hi, rfl⟩ := h1
        rw [if_pos ⟨i, hi, rfl⟩, if_pos (mem_image.mpr ⟨i, (hmem_S i).mpr ⟨hi, by omega⟩, rfl⟩)]
      · have hn : j ∉ S.image r := by
          intro hmem; obtain ⟨i, hi, he⟩ := mem_image.mp hmem
          have := (hmem_S i).mp hi; exact h1 ⟨i, this.1, he⟩
        rw [if_neg h1, if_neg hn]
    have hhi : ∀ j, M (j + J) = Mc j + if (j + J) ∈ S.image r then 1 else 0 := fun j => by
      dsimp [Mc, M]; simp only [hC0, add_zero]
      have e1 : (∃ i, i < r i ∧ r i = j + J) ↔
          (∃ i, i + J < r i ∧ r i = j + J) ∨ (j + J) ∈ S.image r := by
        constructor
        · rintro ⟨i, h1, h2⟩
          rcases lt_or_ge (i + J) (r i) with h | h
          · exact Or.inl ⟨i, h, h2⟩
          · have hmi : r i + C ≠ i + J := miss i
            rw [hC0, add_zero] at hmi
            exact Or.inr (mem_image.mpr ⟨i, (hmem_S i).mpr ⟨h1, by omega⟩, h2⟩)
        · rintro (⟨i, h1, h2⟩ | hj)
          · exact ⟨i, by omega, h2⟩
          · obtain ⟨i, hi, he⟩ := mem_image.mp hj
            have := (hmem_S i).mp hi; exact ⟨i, this.1, he⟩
      have hdisj : ¬ ((∃ i, i + J < r i ∧ r i = j + J) ∧ (j + J) ∈ S.image r) := by
        rintro ⟨⟨i, hi, he1⟩, hj⟩
        obtain ⟨k, hk, he2⟩ := mem_image.mp hj
        have := row_inj_Y r hr (he1.trans he2.symm); subst k
        have := (hmem_S i).mp hk; omega
      by_cases ha : ∃ i, i + J < r i ∧ r i = j + J <;> by_cases hb : (j + J) ∈ S.image r
      · exact (hdisj ⟨ha, hb⟩).elim
      · have ha' := e1.mpr (Or.inl ha); rw [if_pos ha', if_pos ha, if_neg hb]
      · have ha' := e1.mpr (Or.inr hb); rw [if_pos ha', if_neg ha, if_pos hb]
      · have ha' : ¬ ∃ i, i < r i ∧ r i = j + J := fun h => (e1.mp h).elim ha hb
        rw [if_neg ha', if_neg ha, if_neg hb]
    have hsplit : (∑ j ∈ range (N + J), (M j : ℤ)) =
        (∑ j ∈ range J, (M j : ℤ)) + ∑ j ∈ range N, (M (j + J) : ℤ) := by
      rw [show N + J = J + N by omega, sum_range_add]
      congr 1; exact sum_congr rfl (fun j _ => by rw [Nat.add_comm])
    have hS_split : (∑ j ∈ range J, ((if j ∈ S.image r then 1 else 0 : ℕ) : ℤ)) +
        (∑ j ∈ range N, ((if (j + J) ∈ S.image r then 1 else 0 : ℕ) : ℤ)) =
        (∑ j ∈ range (N + J), ((if j ∈ S.image r then 1 else 0 : ℕ) : ℤ)) := by
      have he := sum_range_add (fun j => ((if j ∈ S.image r then 1 else 0 : ℕ) : ℤ)) J N
      rw [show N + J = J + N by omega, he]
      congr 1; exact sum_congr rfl (fun j _ => by rw [Nat.add_comm])
    have h1s : (∑ j ∈ range J, (M j : ℤ)) =
        ∑ j ∈ range J, ((if j ∈ S.image r then 1 else 0 : ℕ) : ℤ) :=
      sum_congr rfl (fun j hj => by rw [hlo j (mem_range.mp hj)])
    have h2s : (∑ j ∈ range N, (M (j + J) : ℤ)) =
        (∑ j ∈ range N, (Mc j : ℤ)) +
        ∑ j ∈ range N, ((if (j + J) ∈ S.image r then 1 else 0 : ℕ) : ℤ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun j _ => by rw [hhi j, Nat.cast_add])
    have hinj : (S.image r).card = J - 1 := by
      rw [card_image_of_injOn (fun i _ j _ e => row_inj_Y r hr e), hS_card]
    have hSm := sum_mem_indicator_eq (S.image r) (N + J) hS_subM
    rw [hinj] at hSm
    linarith only [hsplit, h1s, h2s, hS_split, hSm]
  have hY_eq : (∑ j ∈ range (N + 2 * J), (Y j : ℤ)) =
      (∑ j ∈ range N, (Yc j : ℤ)) + (J - 1 : ℕ) := by
    have hlo : ∀ j < 2 * J, Y j = (if j ∈ S.image (fun i => 2 * r i - i) then 1 else 0) :=
      fun j hj => by
        dsimp [Y]
        by_cases h1 : ∃ i, i < r i ∧ 2 * r i = j + i
        · obtain ⟨i, hi, he⟩ := h1
          rw [if_pos ⟨i, hi, he⟩, if_pos (mem_image.mpr ⟨i, (hmem_S i).mpr ⟨hi, by omega⟩, by omega⟩)]
        · have hn : j ∉ S.image (fun i => 2 * r i - i) := by
            intro hmem; obtain ⟨i, hi, he⟩ := mem_image.mp hmem
            have := (hmem_S i).mp hi; exact h1 ⟨i, this.1, by omega⟩
          rw [if_neg h1, if_neg hn]
    have hhi : ∀ j, Y (j + 2 * J) = Yc j +
        if (j + 2 * J) ∈ S.image (fun i => 2 * r i - i) then 1 else 0 := fun j => by
      dsimp [Yc, Y]; simp only [hC0, add_zero]
      have e1 : (∃ i, i < r i ∧ 2 * r i = j + 2 * J + i) ↔
          (∃ i, i + J < r i ∧ 2 * r i = j + 2 * J + i) ∨
          (j + 2 * J) ∈ S.image (fun i => 2 * r i - i) := by
        constructor
        · rintro ⟨i, h1, h2⟩
          rcases lt_or_ge (i + J) (r i) with h | h
          · exact Or.inl ⟨i, h, h2⟩
          · have hmi : r i + C ≠ i + J := miss i
            rw [hC0, add_zero] at hmi
            exact Or.inr (mem_image.mpr ⟨i, (hmem_S i).mpr ⟨h1, by omega⟩, by omega⟩)
        · rintro (⟨i, h1, h2⟩ | hj)
          · exact ⟨i, by omega, h2⟩
          · obtain ⟨i, hi, he⟩ := mem_image.mp hj
            have := (hmem_S i).mp hi; exact ⟨i, this.1, by omega⟩
      have hdisj : ¬ ((∃ i, i + J < r i ∧ 2 * r i = j + 2 * J + i) ∧
          (j + 2 * J) ∈ S.image (fun i => 2 * r i - i)) := by
        rintro ⟨⟨i, hi, he1⟩, hj⟩
        obtain ⟨k, hk, he2⟩ := mem_image.mp hj
        have := (hr k).1
        have := projection_inj_Y r hr i k (Or.inr (by omega)); subst k
        have := (hmem_S i).mp hk; omega
      by_cases ha : ∃ i, i + J < r i ∧ 2 * r i = j + 2 * J + i <;>
        by_cases hb : (j + 2 * J) ∈ S.image (fun i => 2 * r i - i)
      · exact (hdisj ⟨ha, hb⟩).elim
      · have ha' := e1.mpr (Or.inl ha); rw [if_pos ha', if_pos ha, if_neg hb]
      · have ha' := e1.mpr (Or.inr hb); rw [if_pos ha', if_neg ha, if_pos hb]
      · have ha' : ¬ ∃ i, i < r i ∧ 2 * r i = j + 2 * J + i := fun h => (e1.mp h).elim ha hb
        rw [if_neg ha', if_neg ha, if_neg hb]
    have hsplit : (∑ j ∈ range (N + 2 * J), (Y j : ℤ)) =
        (∑ j ∈ range (2 * J), (Y j : ℤ)) + ∑ j ∈ range N, (Y (j + 2 * J) : ℤ) := by
      rw [show N + 2 * J = 2 * J + N by omega, sum_range_add]
      congr 1; exact sum_congr rfl (fun j _ => by rw [Nat.add_comm])
    have hS_split : (∑ j ∈ range (2 * J), ((if j ∈ S.image (fun i => 2 * r i - i) then 1 else 0 : ℕ) : ℤ)) +
        (∑ j ∈ range N, ((if (j + 2 * J) ∈ S.image (fun i => 2 * r i - i) then 1 else 0 : ℕ) : ℤ)) =
        (∑ j ∈ range (N + 2 * J), ((if j ∈ S.image (fun i => 2 * r i - i) then 1 else 0 : ℕ) : ℤ)) := by
      have he := sum_range_add
        (fun j => ((if j ∈ S.image (fun i => 2 * r i - i) then 1 else 0 : ℕ) : ℤ)) (2 * J) N
      rw [show N + 2 * J = 2 * J + N by omega, he]
      congr 1; exact sum_congr rfl (fun j _ => by rw [Nat.add_comm])
    have h1s : (∑ j ∈ range (2 * J), (Y j : ℤ)) =
        ∑ j ∈ range (2 * J), ((if j ∈ S.image (fun i => 2 * r i - i) then 1 else 0 : ℕ) : ℤ) :=
      sum_congr rfl (fun j hj => by rw [hlo j (mem_range.mp hj)])
    have h2s : (∑ j ∈ range N, (Y (j + 2 * J) : ℤ)) =
        (∑ j ∈ range N, (Yc j : ℤ)) +
        ∑ j ∈ range N, ((if (j + 2 * J) ∈ S.image (fun i => 2 * r i - i) then 1 else 0 : ℕ) : ℤ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun j _ => by rw [hhi j, Nat.cast_add])
    have hinj : (S.image (fun i => 2 * r i - i)).card = J - 1 := by
      rw [card_image_of_injOn (fun i _ j _ e => by
        have := (hr i).1; have := (hr j).1
        exact projection_inj_Y r hr i j (Or.inr (by omega))), hS_card]
    have hSm := sum_mem_indicator_eq (S.image (fun i => 2 * r i - i)) (N + 2 * J) hS_subY
    rw [hinj] at hSm
    linarith only [hsplit, h1s, h2s, hS_split, hSm]
  have hAcN : Ac N = Ac H := hAc_const N (by dsimp [N]; omega)
  have hqN := hsum_const N (by dsimp [N]; omega)
  rw [sum_sub_distrib, sum_sub_distrib] at hqN
  have hAc_def : Ac N = (∑ j ∈ range N, (U j : ℤ)) -
      (∑ j ∈ range (N + J), (M j : ℤ)) - (∑ j ∈ range (N + 2 * J), (Y j : ℤ)) := by
    dsimp [Ac]; rw [hC0]; simp only [Nat.mul_zero, add_zero, zero_add]
  have hJ1 : ((J - 1 : ℕ) : ℤ) = (J : ℤ) - 1 := by omega
  linarith only [hAcN, hAc_def, hqN, hU_eq, hM_eq, hY_eq, hcJ, hJ1]

/-- Refute the balanced, residue-rigid two-omissions structure (with
`∑_{q<d} s q = d`, `#{s=0} = #{s=2}`, `10 * #{s=0} < 3 * d`, pure right/left
classification on `s=0`/`s=2` residue classes, bounded complementary
discrepancy, bounded tilt, positive linear flux, and `(√2/2) n²` input moment). -/
def H1 : Prop := ∀ v : ℕ, 2 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ c e : ℤ, c < e →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
    let J := (-c).toNat
    let C := c.toNat
    let d := (e - c).toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    let P (n : ℕ) := 2 * ∑ i ∈ (range n).filter U, (n - i)
    (∃ (H K : ℕ) (s : ℕ → ℕ) (q : ℤ),
      0 < d ∧ 1 ≤ q ∧ (∀ t, s t ≤ 2) ∧ (∀ t, s (t % d) = s t) ∧ (∑ t ∈ range d, s t = d) ∧
      ((range d).filter (fun t => s t = 0)).card = ((range d).filter (fun t => s t = 2)).card ∧
      10 * ((range d).filter (fun t => s t = 0)).card < 3 * d ∧
      (∀ x ≥ H, s (x % d) = 0 → ¬ U x ∧ ¬ M x ∧ ¬ Y x) ∧
      (∀ x ≥ H, s (x % d) = 2 → U x ∧ ¬ M x ∧ Y x) ∧
      (∀ x ≥ H, (if U x then (1 : ℕ) else 0) = (if M x then 1 else 0) + (if Y x then 1 else 0)) ∧
      (∀ x ≥ H, (if U (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = s (x % d)) ∧
      (∀ x ≥ H, (if M (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) +
        (if Y (x + d) then 1 else 0) = s (x % d)) ∧
      (∀ N : ℕ, |(((range N).filter U).card : ℤ) + (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ N : ℕ, |(((range N).filter M).card : ℤ) + 2 * (((range N).filter Y).card : ℤ) - N| ≤ K) ∧
      (∀ n : ℕ, |((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) - q * n| ≤ K) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
        |(P n : ℝ) - Real.sqrt 2 / 2 * (n : ℝ)^2| ≤ ε * n^2 + B * (n + 1))) →
    False

/-- Exclude a bounded error from every positive integer slope in the
single-exception case, using only the negative-column projections. -/
def H2 : Prop := ∀ v : ℕ, 2 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ c : ℤ, (∀ t : ℤ, t ≠ c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
    let U (t : ℕ) := if t < r t then (1 : ℕ) else 0
    let M (t : ℕ) := if ∃ i, i < r i ∧ r i = t then (1 : ℕ) else 0
    let Y (t : ℕ) := if ∃ i, i < r i ∧ 2 * r i = t + i then (1 : ℕ) else 0
    ∀ q B : ℤ, 1 ≤ q → ∀ H : ℕ, ∃ n ≥ H,
      B < |((∑ j ∈ range n, (U j : ℤ) * ((n - j : ℕ) : ℤ)) -
           (∑ j ∈ range n, (M j : ℤ) * ((n - j : ℕ) : ℤ)) -
           (∑ j ∈ range n, (Y j : ℤ) * ((n - j : ℕ) : ℤ))) +
           c * ((∑ j ∈ range n, (M j : ℤ)) + 2 * (∑ j ∈ range n, (Y j : ℤ)) - n) - q * n|

/-- Shift the exact tail back to cut zero while keeping the slope strictly positive
(in fact `q = q0 ≥ 1` for `c ≥ 0` and `q = q0 + 1 ≥ 2` for `c < 0`). -/
theorem single_omission_pos_strip {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (covered : ∀ t : ℤ, t ≠ c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) :
    let U (t : ℕ) := if t < r t then (1 : ℕ) else 0
    let M (t : ℕ) := if ∃ i, i < r i ∧ r i = t then (1 : ℕ) else 0
    let Y (t : ℕ) := if ∃ i, i < r i ∧ 2 * r i = t + i then (1 : ℕ) else 0
    ∃ q B : ℤ, 1 ≤ q ∧ ∃ H0 : ℕ, ∀ n ≥ H0,
      |((∑ j ∈ range n, (U j : ℤ) * ((n - j : ℕ) : ℤ)) -
        (∑ j ∈ range n, (M j : ℤ) * ((n - j : ℕ) : ℤ)) -
        (∑ j ∈ range n, (Y j : ℤ) * ((n - j : ℕ) : ℤ))) +
        c * ((∑ j ∈ range n, (M j : ℤ)) + 2 * (∑ j ∈ range n, (Y j : ℤ)) - n) - q * n| ≤ B := by
  intro U M Y
  let J := (-c).toNat
  let C := c.toNat
  have miss (i : ℕ) : r i + C ≠ i + J := fun e =>
    mc (occurs_at_Y r hr c i (by dsimp [J, C] at e; omega))
  obtain ⟨A, agree⟩ := side_agreement r hr J C
  obtain ⟨H1, q0, z0, hq0, hex1, hline, _⟩ := single_omission_props r hr J C miss
  let H := 2 * A + H1 + 1
  have hsh (i : ℕ) (hi : H ≤ i) : U (i + 2 * C) = M (i + (C + J)) + Y (i + 2 * J) := by
    have e := hex1 (i + 2 * C) (by omega)
    have p := agree (i + 2 * C) (by have := (hr (i + 2 * C)).1; omega)
    have m : (∃ x, x + J < r x + C ∧ r x + C = i + 2 * C + J) ↔
        ∃ x, x < r x ∧ r x = i + (C + J) := by
      constructor <;> rintro ⟨x, hx, he⟩
      · exact ⟨x, (agree x (by omega)).mp hx, by omega⟩
      · exact ⟨x, (agree x (by omega)).mpr hx, by omega⟩
    have y : (∃ x, x + J < r x + C ∧ 2 * (r x + C) = i + 2 * C + 2 * J + x) ↔
        ∃ x, x < r x ∧ 2 * r x = i + 2 * J + x := by
      constructor <;> rintro ⟨x, hx, he⟩
      · exact ⟨x, (agree x (by omega)).mp hx, by omega⟩
      · exact ⟨x, (agree x (by omega)).mpr hx, by omega⟩
    dsimp [U, M, Y]
    rw [if_congr p rfl rfl, if_congr m rfl rfl, if_congr y rfl rfl] at e
    exact e
  let Ac (n : ℕ) := (∑ j ∈ range (n + 2 * C), (U j : ℤ)) -
    (∑ j ∈ range (n + (C + J)), (M j : ℤ)) - (∑ j ∈ range (n + 2 * J), (Y j : ℤ))
  let Wc (n : ℕ) := (∑ j ∈ range (n + 2 * C), (U j : ℤ) * (((n + 2 * C) - j : ℕ) : ℤ)) -
    (∑ j ∈ range (n + (C + J)), (M j : ℤ) * (((n + (C + J)) - j : ℕ) : ℤ)) -
    (∑ j ∈ range (n + 2 * J), (Y j : ℤ) * (((n + 2 * J) - j : ℕ) : ℤ))
  have step (n : ℕ) (hn : H ≤ n) : Ac (n + 1) = Ac n ∧ Wc (n + 1) = Wc n + Ac (n + 1) := by
    constructor
    · unfold Ac
      rw [Nat.succ_add, Nat.succ_add, Nat.succ_add, count_succ, count_succ, count_succ, hsh n hn]
      push_cast; ring
    · unfold Wc Ac
      rw [Nat.succ_add, Nat.succ_add, Nat.succ_add, cone_succ, cone_succ, cone_succ]; ring
  have wline (n : ℕ) (hn : H ≤ n) : Ac n = Ac H ∧ Wc n = Wc H + Ac H * ((n : ℤ) - H) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      obtain ⟨e, h⟩ := step n hn
      rw [h, e, ih.1, ih.2]; push_cast; exact ⟨rfl, by ring⟩
  -- Prove 1 ≤ Ac H - c by comparing Ac n with q0 for sufficiently large n.
  have hslope_pos : 1 ≤ Ac H - c := by
    have hsum_const := slope_from_line r J C H1 q0 z0 hex1 hline
    have hAc_const (n : ℕ) (hn : H ≤ n) : Ac n = Ac H := (wline n hn).1
    rcases le_or_gt 0 c with hc0 | hc0
    · have hEq := single_omission_slope_nonneg r hr c hc0 covered H H1 q0 hsum_const hAc_const
      dsimp only [Ac, U, M, Y, C, J] at hEq ⊢
      omega
    · have hEq := single_omission_slope_neg r hr c hc0 covered miss H H1 q0 hsum_const hAc_const
      dsimp only [Ac, U, M, Y, C, J] at hEq ⊢
      omega
  obtain ⟨B, hb⟩ := adjust M (by intro i; dsimp [M]; split <;> omega) (C + J) (2 * C)
  obtain ⟨D, hd⟩ := adjust Y (by intro i; dsimp [Y]; split <;> omega) (2 * J) (2 * C)
  refine ⟨Ac H - c, B + D + |Wc H - Ac H * (H + 2 * (C : ℤ))|, hslope_pos, H + 2 * C, fun t ht => ?_⟩
  let n := t - 2 * C
  have eq : t = n + 2 * C := by dsimp [n]; omega
  have e := (wline n (by omega)).2
  have a := abs_le.mp (hb n)
  have b := abs_le.mp (hd n)
  have v := abs_le.mp (le_refl |Wc H - Ac H * (H + 2 * (C : ℤ))|)
  have hc : (C : ℤ) - J = c := by dsimp [J, C]; omega
  rw [eq, ← hc, abs_le]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at a b ⊢
  constructor <;> linarith only [a.1, a.2, b.1, b.2, e, v.1, v.2]

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1.H2 := by
  intro h₁ h₂ v hv ih c d partialCover
  choose r hr using fun i => actual_left_rays i v
  by_contra miss
  have covered (t : ℤ) (ht : t ≠ c) : ∃ n : ℕ, |t| ≤ n ∧ V n t = v := by
    by_cases he : t = d
    swap
    · exact partialCover t ht he
    by_contra absent
    rcases lt_or_gt_of_ne ht with lt | lt
    · exact h₁ v hv ih t c lt r hr (two_omissions_residue_rigidity r hr t c lt absent miss)
    · exact h₁ v hv ih c t lt r hr (two_omissions_residue_rigidity r hr c t lt miss absent)
  obtain ⟨q, B, hq, H0, hb⟩ := single_omission_pos_strip r hr c miss covered
  obtain ⟨n, hn, e⟩ := h₂ v hv ih c covered r hr q B hq H0
  exact (hb n hn).not_gt e

end OMA.R_oeis_a286297_R1_H2_R1_H2_R4

