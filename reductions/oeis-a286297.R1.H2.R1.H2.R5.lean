import OMAReductions.R_oeis_a286297_R1_H2_R1

-- Reduction oeis-a286297.R1.H2.R1.H2.R5 of the higher-value step
-- Credit: @Magicalliuning
-- Liuning Peng with Antigravity (Gemini)

/-!
# Unconditional triangle-slack bootstrap and `L¹ √(log T)` lower bound under two omitted columns

For any value `v` (in particular `v ≥ 2`) with ray-indexed rows `r i` (`i = row + column`),
suppose two distinct columns `c < e` omit `v`. Writing `J = (-c).toNat`, `C = c.toNat`,
`U i := i + J < r i + C`, and `j i := r i + C - (i + J)`, we prove **unconditionally**
(using zero finite search and zero measure theory):

1. **Residue-class rigidity (`two_omissions_residue_rigidity`)**: periodic signature mod
   `d = (e - c).toNat` with `∑ s = d`, `#{s=0} = #{s=2}`, `O(1)` complementary discrepancy,
   and positive linear flux `q ≥ 1`.
2. **Triangle-slack bootstrap (`two_omissions_bootstrap`)**: linear bounds `CA(t), CB(t) = O(t)`
   on triangle-slack sums, `O(√(t+1))` discrepancy on all three projections `U, M, Y`, and the
   master identity
   `|CA(t) + CA((√2 - 1) t) + 2 CB(t) - CB((2 - √2) t) - √2 (q - 1/2) t| ≤ C_S √(t+1)`.
3. **Uniform pending bound (`two_omissions_pending_bound`)**: at most `q - 1` future marks
   `i > T` have `j i ≤ ε * T`.
4. **Macroscopic `L²` lower bound (`two_omissions_l2_lower`)**:
   `∑_{i < T, U i} (j i - i / √2)² ≥ c₀ T²` for all large `T`.
5. **Macroscopic `L¹ √(log₂ T)` secant lower bound (`two_omissions_l1_log_lower`)**:
   via dyadic secant comparison against right-slopes in `ℤ[√2]`, `norm_sqrt2_half_int`,
   and discrete Cauchy-Schwarz,
   `c₁ * log₂ T ≤ (1 + (∑_{i < 10 T, U i} |j i - i / √2|) / T)²` for all large `T`.

Consequently, any sub-`√(log₂ T)` `L¹` deviation along infinitely many scales (in particular,
any `O(T)` linear `L¹` deviation `two_omissions_refuted_by_linear_dev`) refutes two omitted
columns (`H1`), reducing `oeis-a286297.R1.H2.R1.H2` to `H1` together with the single-omission
positive-slope strip test `H2` (`single_omission_pos_strip`).

Both hypotheses `H1` and `H2` remain OPEN. No pending file is imported.
-/

namespace OMA.R_oeis_a286297_R1_H2_R1_H2_R5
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


section Sec_Elem

private noncomputable def s2 : ℝ := Real.sqrt 2
private noncomputable def u0 : ℝ := s2 - 1
private noncomputable def v0 : ℝ := 2 - s2

private lemma s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma s2_pos : 0 < s2 := by unfold s2; positivity
private lemma s2_gt : (7 : ℝ) / 5 < s2 := sqrt_bounds_Q.1
private lemma s2_lt : s2 < 3 / 2 := sqrt_bounds_Q.2
private lemma u0_pos : 0 < u0 := by unfold u0; linarith [s2_gt]
private lemma v0_pos : 0 < v0 := by unfold v0; linarith [s2_lt]
private lemma u0_lt_one : u0 < 1 := by unfold u0; linarith [s2_lt]
private lemma v0_lt_one : v0 < 1 := by unfold v0; linarith [s2_gt]
private lemma u0_add_v0 : u0 + v0 = 1 := by unfold u0 v0; ring
private lemma v0_eq_s2_mul_u0 : v0 = s2 * u0 := by
  unfold u0 v0; nlinarith [s2_sq]
private lemma u0_sq_eq : u0 ^ 2 = 3 - 2 * s2 := by
  unfold u0; linear_combination s2_sq
private lemma v0_sq_eq : v0 ^ 2 = 6 - 4 * s2 := by
  unfold v0; linear_combination s2_sq
private lemma future_coeff_eq : u0 + u0 ^ 2 + 2 * v0 - v0 ^ 2 = s2 := by
  unfold u0 v0; ring
private lemma quad_cancel_1 : (v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4 = 0 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold u0 v0
  nlinarith [s2_sq]
private lemma quad_cancel_2 : u0 ^ 2 / (2 * s2) + v0 ^ 2 / 4 - v0 / 4 = 0 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold u0 v0
  nlinarith [s2_sq]
private lemma quad_cancel_3 : 1 / (2 * s2) + v0 / 4 = 1 / 2 := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  field_simp [hs]
  unfold v0
  nlinarith [s2_sq]

/-- Nonnegative triangle slack `Δ(a, b) = max 0 a + max 0 b - max 0 (a + b)`. -/
private def tri (a b : ℝ) : ℝ := max 0 a + max 0 b - max 0 (a + b)

private lemma tri_nonneg (a b : ℝ) : 0 ≤ tri a b := by
  unfold tri
  rcases le_total 0 (a + b) with h | h
  · rw [max_eq_right h]; linarith [le_max_right (0 : ℝ) a, le_max_right (0 : ℝ) b]
  · rw [max_eq_left h]; linarith [le_max_left (0 : ℝ) a, le_max_left (0 : ℝ) b]

private lemma tri_zero_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : tri a b = 0 := by
  unfold tri
  have hab : a + b ≤ 0 := by linarith
  simp [max_eq_left ha, max_eq_left hb, max_eq_left hab]

private lemma tri_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : tri a b = 0 := by
  unfold tri
  have hab : 0 ≤ a + b := by linarith
  simp [max_eq_right ha, max_eq_right hb, max_eq_right hab]

private lemma tri_eq_of_neg_pos {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a + b ≤ 0) :
    tri a b = b := by
  unfold tri
  simp [max_eq_left ha, max_eq_right hb, max_eq_left hab]

private lemma tri_le_height (a b x y t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    tri (a * t - x) (b * t - y) ≤ |b * x - a * y| / (a + b) := by
  have hab : 0 < a + b := by linarith
  rw [le_div_iff₀ hab]
  unfold tri
  rcases le_total 0 (a * t - x) with h1 | h1 <;>
    rcases le_total 0 (b * t - y) with h2 | h2 <;>
    rcases le_total 0 ((a * t - x) + (b * t - y)) with h3 | h3
  · rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; linarith
  · rw [max_eq_right h1, max_eq_right h2, max_eq_left h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; nlinarith
  · rw [max_eq_right h1, max_eq_left h2, max_eq_right h3]
    have h4 : (a + b) * (-(b * t - y)) ≤ a * y - b * x := by nlinarith
    have h5 : a * y - b * x ≤ |b * x - a * y| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    linarith
  · rw [max_eq_right h1, max_eq_left h2, max_eq_left h3]
    have h4 : (a + b) * (a * t - x) ≤ a * y - b * x := by nlinarith
    have h5 : a * y - b * x ≤ |b * x - a * y| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    linarith
  · rw [max_eq_left h1, max_eq_right h2, max_eq_right h3]
    have h4 : (a + b) * (-(a * t - x)) ≤ b * x - a * y := by nlinarith
    linarith [le_abs_self (b * x - a * y)]
  · rw [max_eq_left h1, max_eq_right h2, max_eq_left h3]
    have h4 : (a + b) * (b * t - y) ≤ b * x - a * y := by nlinarith
    linarith [le_abs_self (b * x - a * y)]
  · rw [max_eq_left h1, max_eq_left h2, max_eq_right h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; nlinarith
  · rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
    have : 0 ≤ |b * x - a * y| := abs_nonneg _; linarith

private lemma tri_support_zero {a b x y t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : t ≤ min (x / a) (y / b) ∨ max (x / a) (y / b) ≤ t) :
    tri (a * t - x) (b * t - y) = 0 := by
  rcases h with hle | hge
  · have h1 : a * t ≤ x := (le_div_iff₀ ha).mp (hle.trans (min_le_left _ _)) |> fun h => by linarith
    have h2 : b * t ≤ y := (le_div_iff₀ hb).mp (hle.trans (min_le_right _ _)) |> fun h => by linarith
    exact tri_zero_of_nonpos (by linarith) (by linarith)
  · have h1 : x ≤ a * t := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hge) |> fun h => by linarith
    have h2 : y ≤ b * t := (div_le_iff₀ hb).mp ((le_max_right _ _).trans hge) |> fun h => by linarith
    exact tri_zero_of_nonneg (by linarith) (by linarith)

/-- Exact grid-sum upper bound for a single triangle on `k * δ` (`k ∈ range M`). -/
private lemma grid_sum_tri_le (a b x y δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ k ∈ range M, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
  let L := min (x / a) (y / b)
  let R := max (x / a) (y / b)
  have hRL : R - L = |b * x - a * y| / (a * b) := by
    dsimp [L, R]
    rw [max_sub_min_eq_abs, abs_sub_comm]
    have h1 : x / a - y / b = (b * x - a * y) / (a * b) := by field_simp [ha.ne', hb.ne']
    rw [h1, abs_div, abs_of_pos (mul_pos ha hb)]
  let P (k : ℕ) : Prop := L < (k : ℝ) * δ ∧ (k : ℝ) * δ < R
  let S := (range M).filter P
  have hsum_eq : ∑ k ∈ range M, tri (a * (k * δ) - x) (b * (k * δ) - y) =
      ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) := by
    rw [← sum_subset (filter_subset P (range M))]
    intro k hk hnot
    have hout : (k : ℝ) * δ ≤ L ∨ R ≤ (k : ℝ) * δ := by
      have hnp : ¬ (L < (k : ℝ) * δ ∧ (k : ℝ) * δ < R) := fun hp => hnot (mem_filter.mpr ⟨hk, hp⟩)
      push Not at hnp
      rcases le_or_gt ((k : ℝ) * δ) L with hle | hgt
      · exact Or.inl hle
      · exact Or.inr (hnp hgt)
    exact tri_support_zero ha hb hout
  have hcard : (S.card : ℝ) ≤ (R - L) / δ + 1 := by
    by_cases hne : S.Nonempty
    · let kmin := S.min' hne
      let kmax := S.max' hne
      have hmin_mem : kmin ∈ S := min'_mem S hne
      have hmax_mem : kmax ∈ S := max'_mem S hne
      have hsub : S ⊆ Icc kmin kmax := fun k hk =>
        mem_Icc.mpr ⟨min'_le S k hk, le_max' S k hk⟩
      have hcle : S.card ≤ kmax - kmin + 1 := by
        have := card_le_card hsub
        rw [Nat.card_Icc] at this
        have : kmin ≤ kmax := min'_le S kmax hmax_mem
        omega
      have hmin_p := (mem_filter.mp hmin_mem).2
      have hmax_p := (mem_filter.mp hmax_mem).2
      have hdiff : ((kmax - kmin : ℕ) : ℝ) * δ < R - L := by
        have hk : kmin ≤ kmax := min'_le S kmax hmax_mem
        rw [Nat.cast_sub hk]
        linarith [hmin_p.1, hmax_p.2]
      have hdiv : ((kmax - kmin : ℕ) : ℝ) ≤ (R - L) / δ :=
        le_of_lt ((lt_div_iff₀ hδ).mpr hdiff)
      have hcR : (S.card : ℝ) ≤ ((kmax - kmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcle
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      have : 0 ≤ (R - L) / δ := div_nonneg (by rw [hRL]; positivity) hδ.le
      linarith
  have hbound : ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      (S.card : ℝ) * (|b * x - a * y| / (a + b)) := by
    calc ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y)
        ≤ ∑ _k ∈ S, (|b * x - a * y| / (a + b)) :=
          sum_le_sum (fun k _ => tri_le_height a b x y (k * δ) ha hb)
      _ = (S.card : ℝ) * (|b * x - a * y| / (a + b)) := by
          rw [sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have hH_nn : 0 ≤ |b * x - a * y| / (a + b) := by positivity
  have h1 : δ * ∑ k ∈ S, tri (a * (k * δ) - x) (b * (k * δ) - y) ≤
      δ * ((R - L) / δ + 1) * (|b * x - a * y| / (a + b)) := by
    have := mul_le_mul_of_nonneg_right hcard hH_nn
    have := hbound.trans this
    have := mul_le_mul_of_nonneg_left this hδ.le
    linarith
  have h2 : δ * ((R - L) / δ + 1) * (|b * x - a * y| / (a + b)) =
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
    rw [hRL]
    have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
    have hsum : a + b ≠ 0 := (by linarith : 0 < a + b).ne'
    have hsq : |b * x - a * y| * |b * x - a * y| = (b * x - a * y) ^ 2 := by
      rw [← sq, sq_abs]
    field_simp [hδ.ne', hab, hsum]
    nlinarith [hsq]
  linarith

/-- Norm lower bound in `ℤ[√2]` away from any strict half-integer multiple of `√2`. -/
private lemma norm_sqrt2_half_int (a b E : ℤ) :
    (1 : ℝ) / (2 * |2 * (a : ℝ) - (2 * b - 2 * E + 1) * s2|) ≤
      |((a : ℝ) + (b : ℝ) * s2) - ((E : ℝ) - 1 / 2) * s2| := by
  let p : ℤ := 2 * a
  let q : ℤ := 2 * b - 2 * E + 1
  have hnorm_int : 2 ≤ |p ^ 2 - 2 * q ^ 2| := by
    have hp4 : p ^ 2 % 4 = 0 := by
      have : p ^ 2 = 4 * a ^ 2 := by dsimp [p]; ring
      omega
    have hq4 : (2 * q ^ 2) % 4 = 2 := by
      have : 2 * q ^ 2 = 4 * (2 * (b - E) ^ 2 + 2 * (b - E)) + 2 := by dsimp [q]; ring
      omega
    have hmod : (p ^ 2 - 2 * q ^ 2) % 4 = 2 := by omega
    by_contra! hlt
    have h1 : p ^ 2 - 2 * q ^ 2 = -1 ∨ p ^ 2 - 2 * q ^ 2 = 0 ∨ p ^ 2 - 2 * q ^ 2 = 1 := by
      have := abs_lt.mp hlt; omega
    rcases h1 with h | h | h <;> omega
  have hnorm_real : (2 : ℝ) ≤ |((p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2)| := by
    exact_mod_cast hnorm_int
  have hfac : ((p : ℝ) + (q : ℝ) * s2) * ((p : ℝ) - (q : ℝ) * s2) =
      (p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 := by
    linear_combination -(q : ℝ) ^ 2 * s2_sq
  have habs_prod : |(p : ℝ) + (q : ℝ) * s2| * |(p : ℝ) - (q : ℝ) * s2| =
      |(p : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2| := by
    rw [← abs_mul, hfac]
  have hconj_pos : 0 < |(p : ℝ) - (q : ℝ) * s2| := by
    by_contra! hle
    have h0 : |(p : ℝ) - (q : ℝ) * s2| = 0 := le_antisymm hle (abs_nonneg _)
    rw [h0, mul_zero] at habs_prod
    linarith
  have hrew : ((a : ℝ) + (b : ℝ) * s2) - ((E : ℝ) - 1 / 2) * s2 =
      ((p : ℝ) + (q : ℝ) * s2) / 2 := by
    dsimp [p, q]; push_cast; ring
  have hconj_eq : 2 * (a : ℝ) - (2 * (b : ℝ) - 2 * (E : ℝ) + 1) * s2 =
      (p : ℝ) - (q : ℝ) * s2 := by
    dsimp [p, q]; push_cast; ring
  rw [hrew, hconj_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  nlinarith [habs_prod, hnorm_real]

/-- Exact bound for the complete-distance hinge sum `FJ(z) = ∑_{k=1}^{⌊z⌋} (z - k)`. -/
private noncomputable def FJ (z : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊z⌋₊, (z - (k : ℝ))

private lemma FJ_approx {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ FJ z - (z ^ 2 / 2 - z / 2) ∧ FJ z - (z ^ 2 / 2 - z / 2) ≤ 1 / 8 := by
  let m := ⌊z⌋₊
  let f := z - (m : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le hz)
  have hf1 : f < 1 := by
    have := Nat.lt_floor_add_one z
    dsimp [f, m]; linarith
  have hsum : FJ z = (m : ℝ) * z - (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    unfold FJ
    change ∑ k ∈ Icc 1 m, (z - (k : ℝ)) = _
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have htri : ∑ k ∈ Icc 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      clear hf0 hf1
      induction m with
      | zero => simp
      | succ n ih =>
        have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp), ih]
        push_cast; ring
    rw [htri]
  have hdiff : FJ z - (z ^ 2 / 2 - z / 2) = f * (1 - f) / 2 := by
    rw [hsum]
    have hz' : z = (m : ℝ) + f := by dsimp [f]; ring
    rw [hz']; ring
  rw [hdiff]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (f - 1 / 2)]

private lemma FJ_eq_sum_range {z : ℝ} (hz : 0 ≤ z) {N : ℕ} (hN : ⌊z⌋₊ < N) :
    FJ z = ∑ k ∈ Ico 1 N, max 0 (z - (k : ℝ)) := by
  unfold FJ
  have hsub : Icc 1 ⌊z⌋₊ ⊆ Ico 1 N := by
    intro k hk; simp only [mem_Icc, mem_Ico] at hk ⊢; omega
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro k hk
    have hkle : (k : ℝ) ≤ z := by
      have h1 : (k : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.mp hk).2
      exact h1.trans (Nat.floor_le hz)
    exact (max_eq_right (sub_nonneg.mpr hkle)).symm
  · intro k hk hnot
    have hkgt : ⌊z⌋₊ < k := by
      simp only [mem_Ico, mem_Icc] at hk hnot; omega
    have hkz : z < (k : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkgt
      linarith [Nat.lt_floor_add_one z]
    exact max_eq_left (sub_nonpos.mpr hkz.le)

/-- Future-mark contribution upper bound `f(j) ≤ √2 * t` (exact because `u₀² = v₀²/2`). -/
private lemma future_tri_le (t j : ℝ) (ht : 0 ≤ t) (hj : 0 ≤ j) :
    max 0 (u0 * t - j) + max 0 (u0 ^ 2 * t - j) +
      2 * max 0 (v0 * t - 2 * j) - max 0 (v0 ^ 2 * t - 2 * j) ≤ s2 * t := by
  have huv2 : v0 ^ 2 * t - 2 * j = 2 * (u0 ^ 2 * t - j) := by
    rw [u0_sq_eq, v0_sq_eq]; ring
  have h2max : max 0 (v0 ^ 2 * t - 2 * j) = 2 * max 0 (u0 ^ 2 * t - j) := by
    rw [huv2, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
  rw [h2max]
  have hsum : u0 + 2 * v0 - u0 ^ 2 = s2 := by
    rw [u0_sq_eq]; unfold u0 v0; ring
  have hu2_nn : 0 ≤ u0 ^ 2 * t := mul_nonneg (sq_nonneg u0) ht
  rcases le_total j (u0 ^ 2 * t) with h1 | h1
  · have ha : 0 ≤ u0 * t - j := by
      have : u0 ^ 2 ≤ u0 := by nlinarith [u0_pos, u0_lt_one]
      nlinarith
    have hb : 0 ≤ v0 * t - 2 * j := by
      have : 2 * u0 ^ 2 ≤ v0 := by rw [u0_sq_eq]; unfold v0; linarith [s2_gt, s2_lt]
      nlinarith
    have hc : 0 ≤ u0 ^ 2 * t - j := by linarith
    rw [max_eq_right ha, max_eq_right hb, max_eq_right hc]
    nlinarith [hsum]
  · have hc : u0 ^ 2 * t - j ≤ 0 := by linarith
    rw [max_eq_left hc]
    rcases le_total (2 * j) (v0 * t) with h2 | h2
    · have hb : 0 ≤ v0 * t - 2 * j := by linarith
      have ha : max 0 (u0 * t - j) ≤ u0 * t - j := by
        have h' : 0 ≤ u0 * t - j := by
          have : v0 ≤ 2 * u0 := by unfold u0 v0; linarith [s2_gt]
          nlinarith
        rw [max_eq_right h']
      rw [max_eq_right hb]
      nlinarith [hsum, h1, ha]
    · have hb : v0 * t - 2 * j ≤ 0 := by linarith
      rw [max_eq_left hb]
      have ha : max 0 (u0 * t - j) ≤ u0 * t := by
        rcases le_total 0 (u0 * t - j) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; exact mul_nonneg u0_pos.le ht
      have hus : u0 ≤ s2 := by unfold u0; linarith
      nlinarith

end Sec_Elem

section Sec_Hsum

/-- Real-valued hinge sum of a subset `P ⊆ ℕ` evaluated at `t ≥ 0`. -/
private noncomputable def Hsum (P : ℕ → Prop) (t : ℝ) : ℝ :=
  ∑ x ∈ (range (⌊t⌋₊ + 1)).filter P, (t - (x : ℝ))

private lemma filter_congr_dec {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    @Finset.filter α P (Classical.decPred P) s = s.filter P := by
  ext x; simp

private lemma Hsum_eq_sum_range_max (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : ⌊t⌋₊ < N) :
    Hsum P t = ∑ x ∈ (range N).filter P, max 0 (t - (x : ℝ)) := by
  unfold Hsum
  rw [filter_congr_dec]
  have hsub : (range (⌊t⌋₊ + 1)).filter P ⊆ (range N).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro x hx
    have hxle : (x : ℝ) ≤ t := by
      have h1 : x ≤ ⌊t⌋₊ := by have := mem_range.mp (mem_filter.mp hx).1; omega
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le ht)
    exact (max_eq_right (sub_nonneg.mpr hxle)).symm
  · intro x hx hnot
    have hxgt : ⌊t⌋₊ < x := by
      have hxP := (mem_filter.mp hx).2
      simp only [mem_filter, mem_range, hxP, and_true] at hnot
      omega
    have hxt : t < (x : ℝ) := by
      have h1 : (⌊t⌋₊ : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hxgt
      linarith [Nat.lt_floor_add_one t]
    exact max_eq_left (sub_nonpos.mpr hxt.le)

private lemma Hsum_nat (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P (n : ℝ) = ∑ x ∈ (range n).filter P, ((n - x : ℕ) : ℝ) := by
  unfold Hsum
  rw [Nat.floor_natCast, filter_congr_dec]
  have hsub : (range n).filter P ⊆ (range (n + 1)).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro x hx
    have hxn : x < n := mem_range.mp (mem_filter.mp hx).1
    rw [Nat.cast_sub hxn.le]
  · intro x hx hnot
    have hxn : x = n := by
      have h1 := mem_range.mp (mem_filter.mp hx).1
      have h2 := (mem_filter.mp hx).2
      simp only [mem_filter, mem_range, h2, and_true] at hnot
      omega
    subst hxn; simp

private lemma Hsum_interp (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (_ht : 0 ≤ t) :
    Hsum P t = Hsum P (⌊t⌋₊ : ℝ) + (t - (⌊t⌋₊ : ℝ)) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) := by
  unfold Hsum
  rw [Nat.floor_natCast, filter_congr_dec]
  have hsplit : ∀ x ∈ (range (⌊t⌋₊ + 1)).filter P,
      (t - (x : ℝ)) = ((⌊t⌋₊ : ℝ) - (x : ℝ)) + (t - (⌊t⌋₊ : ℝ)) := fun x _ => by ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]

private lemma Hsum_subgradient (P : ℕ → Prop) [DecidablePred P] {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    Hsum P t + (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * (x - t) ≤ Hsum P x := by
  let N := max ⌊t⌋₊ ⌊x⌋₊ + 1
  rw [Hsum_eq_sum_range_max P ht (N := N) (by dsimp [N]; omega),
      Hsum_eq_sum_range_max P hx (N := N) (by dsimp [N]; omega)]
  have hcard : (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * (x - t) =
      ∑ k ∈ (range N).filter P, if k ≤ ⌊t⌋₊ then (x - t) else 0 := by
    rw [← sum_filter]
    have heq : ((range N).filter P).filter (fun k => k ≤ ⌊t⌋₊) = (range (⌊t⌋₊ + 1)).filter P := by
      ext k; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hP⟩, hk⟩; exact ⟨by omega, hP⟩
      · rintro ⟨hk, hP⟩; exact ⟨⟨by omega, hP⟩, by omega⟩
    rw [heq, sum_const, nsmul_eq_mul]
  rw [hcard, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases hk : k ≤ ⌊t⌋₊
  · rw [if_pos hk]
    have hkt : (k : ℝ) ≤ t := (Nat.cast_le.mpr hk).trans (Nat.floor_le ht)
    rw [max_eq_right (sub_nonneg.mpr hkt)]
    linarith [le_max_right (0 : ℝ) (x - (k : ℝ))]
  · rw [if_neg hk, add_zero]
    have htk : t < (k : ℝ) := by
      have : (⌊t⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show ⌊t⌋₊ + 1 ≤ k by omega)
      linarith [Nat.lt_floor_add_one t]
    rw [max_eq_left (sub_nonpos.mpr htk.le)]
    exact le_max_left 0 _

private lemma Hsum_shift_diff (P : ℕ → Prop) [DecidablePred P] {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) ≤ Hsum P (t + (d : ℝ)) - Hsum P t ∧
    Hsum P (t + (d : ℝ)) - Hsum P t ≤
      (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) ^ 2 := by
  have htd : 0 ≤ t + (d : ℝ) := by positivity
  have hlo : (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) ≤ Hsum P (t + (d : ℝ)) - Hsum P t := by
    have := Hsum_subgradient P ht htd
    linarith
  have hhi : Hsum P (t + (d : ℝ)) - Hsum P t ≤
      (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) ^ 2 := by
    have hsub := Hsum_subgradient P htd ht
    have hfl : ⌊t + (d : ℝ)⌋₊ = ⌊t⌋₊ + d := Nat.floor_add_natCast ht d
    have hcard_diff : ((range (⌊t⌋₊ + d + 1)).filter P).card ≤
        ((range (⌊t⌋₊ + 1)).filter P).card + d := by
      have hss : (range (⌊t⌋₊ + d + 1)).filter P ⊆
          (range (⌊t⌋₊ + 1)).filter P ∪ Ico (⌊t⌋₊ + 1) (⌊t⌋₊ + d + 1) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
        have hklt := mem_range.mp hk1
        by_cases hle : k < ⌊t⌋₊ + 1
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hle, hk2⟩)
        · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hklt⟩)
      have hc := (card_le_card hss).trans (card_union_le _ _)
      rw [Nat.card_Ico] at hc; omega
    have hcR : (((range (⌊t + (d : ℝ)⌋₊ + 1)).filter P).card : ℝ) ≤
        (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) + (d : ℝ) := by
      rw [hfl]; exact_mod_cast hcard_diff
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  exact ⟨hlo, hhi⟩

private lemma Hsum_nonneg (P : ℕ → Prop) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Hsum P t := by
  unfold Hsum
  apply sum_nonneg
  intro x hx
  have h1 : x ≤ ⌊t⌋₊ := by have := mem_range.mp (mem_filter.mp hx).1; omega
  linarith [(Nat.cast_le.mpr h1).trans (Nat.floor_le ht)]

private lemma Hsum_le_sq (P : ℕ → Prop) {t : ℝ} (ht : 0 ≤ t) : Hsum P t ≤ t * (t + 1) := by
  unfold Hsum
  calc ∑ x ∈ (range (⌊t⌋₊ + 1)).filter P, (t - (x : ℝ))
      ≤ ∑ _x ∈ (range (⌊t⌋₊ + 1)).filter P, t :=
        sum_le_sum (fun x _ => by linarith [Nat.cast_nonneg (α := ℝ) x])
    _ = (((range (⌊t⌋₊ + 1)).filter P).card : ℝ) * t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        exact_mod_cast (card_filter_le _ _).trans (by rw [card_range])
    _ ≤ (t + 1) * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        push_cast; linarith [Nat.floor_le ht]
    _ = t * (t + 1) := by ring

private lemma Hsum_nat_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Hsum P ((n + 1 : ℕ) : ℝ) = Hsum P (n : ℝ) + (((range (n + 1)).filter P).card : ℝ) := by
  rw [Hsum_nat, Hsum_nat]
  have h1 : ∑ x ∈ (range (n + 1)).filter P, ((n + 1 - x : ℕ) : ℝ) =
      ∑ x ∈ (range (n + 1)).filter P, (((n - x : ℕ) : ℝ) + 1) := by
    apply sum_congr rfl
    intro x hx
    have hxn : x ≤ n := by have := mem_range.mp (mem_filter.mp hx).1; omega
    have hsub : n + 1 - x = (n - x) + 1 := by omega
    rw [hsub]; push_cast; ring
  rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hsub : (range n).filter P ⊆ (range (n + 1)).filter P :=
    filter_subset_filter P (range_mono (by omega))
  rw [← sum_subset hsub]
  intro x hx hnot
  have hxn : x = n := by
    have h1 := mem_range.mp (mem_filter.mp hx).1
    have h2 := (mem_filter.mp hx).2
    simp only [mem_filter, mem_range, h2, and_true] at hnot; omega
  subst hxn; simp

end Sec_Hsum

section Sec_Master

/-- Every positive distance `k ≥ 1` strictly to the left of `c` is attained by a unique
mark `i` with `U i` whenever `c < e` are both omitted by `v`. -/
private lemma left_dist_surj {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ i : ℕ, i + (-c).toNat < r i + c.toNat ∧
      r i + c.toNat - (i + (-c).toNat) = k := by
  have hck : c - (k : ℤ) < c := by omega
  have hcov : ∃ n : ℕ, |c - (k : ℤ)| ≤ n ∧ V n (c - (k : ℤ)) = v :=
    ((three_columns_Y v (c - (k : ℤ)) c e hck hlt).resolve_right (not_or.mpr ⟨mc, me⟩))
  obtain ⟨n, hle, hV⟩ := hcov
  have hni : 0 ≤ (n : ℤ) + (c - (k : ℤ)) := by rw [abs_le] at hle; omega
  let i := ((n : ℤ) + (c - (k : ℤ))).toNat
  have hi_eq : (i : ℤ) = (n : ℤ) + (c - (k : ℤ)) := Int.toNat_of_nonneg hni
  have hi2n : i ≤ 2 * n := by rw [abs_le] at hle; omega
  have hidx : ((n : ℤ) ^ 2 + n + (c - (k : ℤ))).toNat = n * n + i := by
    have : (n : ℤ) ^ 2 + n + (c - (k : ℤ)) = ((n * n + i : ℕ) : ℤ) := by
      push_cast; linarith [hi_eq]
    rw [this, Int.toNat_natCast]
  have ha_eq : a (n * n + i) = v := by
    unfold V at hV; rwa [hidx] at hV
  have hri : r i = n := actual_left_injective (hr i).1 hi2n ((hr i).2.trans ha_eq.symm)
  refine ⟨i, ?_, ?_⟩ <;> omega

/-- Contraction lemma on `[0, ∞)` for `|f(t)| ≤ α |f(ρ t)| + M (t + 1)` with `0 < ρ < 1`,
`0 ≤ α`, `α * ρ < 1` (used for both `CB` with `α = 1/2, ρ = v0` and `D` with `α = 1, ρ = u0`). -/
private lemma linear_contraction (f : ℝ → ℝ) (α ρ M B0 : ℝ)
    (hα : 0 ≤ α) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hαρ : α * ρ < 1) (_hM : 0 ≤ M) (hB0 : 0 ≤ B0)
    (hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |f t| ≤ B0)
    (hstep : ∀ t : ℝ, 1 ≤ t → |f t| ≤ α * |f (ρ * t)| + M * t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → |f t| ≤ K * (t + 1) := by
  let K := max B0 (max (α * B0 + M) (M / (1 - α * ρ)))
  have hK0 : 0 ≤ K := le_trans hB0 (le_max_left _ _)
  have hKB : B0 ≤ K := le_max_left _ _
  have hKs : α * B0 + M ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKrat : M / (1 - α * ρ) ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1m : 0 < 1 - α * ρ := by linarith
  have hKstep : α * ρ * K + M ≤ K := by
    have := (div_le_iff₀ h1m).mp hKrat
    linarith
  have hind : ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → t ≤ (1 / ρ) ^ n → |f t| ≤ K * t := by
    intro n
    induction n with
    | zero =>
      intro t ht1 htle
      have ht : t = 1 := by simp at htle; linarith
      subst ht; simpa using (hsmall 1 zero_le_one le_rfl).trans hKB
    | succ n ih =>
      intro t ht1 htle
      have hst := hstep t ht1
      by_cases hρt : 1 ≤ ρ * t
      · have hle_n : ρ * t ≤ (1 / ρ) ^ n := by
          rw [pow_succ] at htle
          have h1 : ρ * (1 / ρ) = 1 := mul_one_div_cancel hρ0.ne'
          have h2 : ρ * t ≤ ρ * ((1 / ρ) ^ n * (1 / ρ)) := mul_le_mul_of_nonneg_left htle hρ0.le
          have h3 : ρ * ((1 / ρ) ^ n * (1 / ρ)) = (1 / ρ) ^ n := by
            calc ρ * ((1 / ρ) ^ n * (1 / ρ)) = (1 / ρ) ^ n * (ρ * (1 / ρ)) := by ring
              _ = (1 / ρ) ^ n := by rw [h1, mul_one]
          linarith
        have hih := ih (ρ * t) hρt hle_n
        have hmul : α * |f (ρ * t)| ≤ α * (K * (ρ * t)) := mul_le_mul_of_nonneg_left hih hα
        have hcomb : α * (K * (ρ * t)) + M * t = (α * ρ * K + M) * t := by ring
        nlinarith [hst, hmul, hcomb, hKstep]
      · have hsm := hsmall (ρ * t) (mul_nonneg hρ0.le (by linarith)) (by linarith)
        have hmul : α * |f (ρ * t)| ≤ α * B0 := mul_le_mul_of_nonneg_left hsm hα
        have h1 : α * B0 + M * t ≤ (α * B0 + M) * t := by nlinarith [mul_nonneg hα hB0, ht1]
        nlinarith [hst, hmul, hKs, h1, ht1]
  refine ⟨K, hK0, fun t ht => ?_⟩
  by_cases ht1 : t ≤ 1
  · have := (hsmall t ht ht1).trans hKB
    nlinarith [hK0, ht]
  · push Not at ht1
    have hinv_gt : 1 < 1 / ρ := (one_lt_div hρ0).mpr hρ1
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t hinv_gt
    have hle := hind n t ht1.le hn.le
    nlinarith [hK0]

/-- Exact `d`-periodic sum of `Hsum U (t + d) + Hsum Y t`: linear up to `O(1)`. -/
private lemma periodic_hinge_sum (U Y : ℕ → Prop) [DecidablePred U] [DecidablePred Y]
    (H d : ℕ) (hd : 0 < d) (s : ℕ → ℕ)
    (_hs_per : ∀ t, s (t % d) = s t) (hS_eq : ∑ t ∈ range d, s t = d)
    (hstep : ∀ x ≥ H, (if U (x + d) then (1 : ℕ) else 0) + (if Y x then 1 else 0) = s (x % d)) :
    ∃ (μ B : ℝ), 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
      |Hsum U (t + (d : ℝ)) + Hsum Y t - (t ^ 2 / 2 + μ * t)| ≤ B := by
  let g (k : ℕ) : ℝ :=
    (((range (k + d + 1)).filter U).card : ℝ) + (((range (k + 1)).filter Y).card : ℝ) - (k : ℝ)
  have hg_step (k : ℕ) (hk : H ≤ k) :
      g (k + 1) - g k = (s ((k + 1) % d) : ℝ) - 1 := by
    dsimp [g]
    have hU : (((range (k + 1 + d + 1)).filter U).card : ℝ) =
        (((range (k + d + 1)).filter U).card : ℝ) + (if U (k + d + 1) then (1 : ℝ) else 0) := by
      have : k + 1 + d + 1 = (k + d + 1) + 1 := by omega
      rw [this, range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]; push_cast; ring
      · simp
    have hY : (((range (k + 1 + 1)).filter Y).card : ℝ) =
        (((range (k + 1)).filter Y).card : ℝ) + (if Y (k + 1) then (1 : ℝ) else 0) := by
      rw [range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]; push_cast; ring
      · simp
    have hst := hstep (k + 1) (by omega)
    have hstR : (if U (k + d + 1) then (1 : ℝ) else 0) + (if Y (k + 1) then (1 : ℝ) else 0) =
        (s ((k + 1) % d) : ℝ) := by
      have h1 : k + d + 1 = k + 1 + d := by omega
      rw [h1]
      have hnat : ((if U (k + 1 + d) then (1 : ℕ) else 0) + (if Y (k + 1) then 1 else 0) : ℝ) =
          (s ((k + 1) % d) : ℝ) := by exact_mod_cast hst
      split_ifs at hnat ⊢ <;> norm_num at hnat ⊢ <;> linarith
    push_cast; linarith
  have hsum_s (a : ℕ) : ∑ r ∈ range d, (s ((a + r) % d) : ℝ) = (d : ℝ) := by
    have hbij : ∑ r ∈ range d, s ((a + r) % d) = ∑ t ∈ range d, s t := by
      refine sum_nbij (fun r => (a + r) % d) ?_ ?_ ?_ ?_
      · intro r _; exact mem_range.mpr (Nat.mod_lt _ hd)
      · intro r1 hr1 r2 hr2 heq
        have h1 := mem_range.mp hr1; have h2 := mem_range.mp hr2
        have hma := Nat.mod_lt a hd
        have hm1 : (a + r1) % d = (a % d + r1) % d := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
        have hm2 : (a + r2) % d = (a % d + r2) % d := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt h2]
        have heq' : (a % d + r1) % d = (a % d + r2) % d := by
          change (a + r1) % d = (a + r2) % d at heq
          rwa [hm1, hm2] at heq
        have hmod_if (r : ℕ) (hr : r < d) :
            (a % d + r) % d = if a % d + r < d then a % d + r else a % d + r - d := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have hsub : a % d + r = (a % d + r - d) + d := by omega
            have hlt' : a % d + r - d < d := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
        rw [hmod_if r1 h1, hmod_if r2 h2] at heq'
        split_ifs at heq' <;> omega
      · intro t ht
        have ht' := mem_range.mp ht
        let r := (t + d - a % d) % d
        refine ⟨r, mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
        dsimp [r]
        have hma := Nat.mod_lt a hd
        rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
        have h1 : a % d + (t + d - a % d) = t + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht']
      · intro r _; rfl
    have hnat : ∑ r ∈ range d, s ((a + r) % d) = d := hbij.trans hS_eq
    exact_mod_cast hnat
  have hg_per (k : ℕ) (hk : H ≤ k) : g (k + d) = g k := by
    have htel : ∀ m, ∑ r ∈ range m, (g (k + r + 1) - g (k + r)) = g (k + m) - g k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; ring
    have hsum : ∑ r ∈ range d, (g (k + r + 1) - g (k + r)) = 0 := by
      have h1 : ∑ r ∈ range d, (g (k + r + 1) - g (k + r)) =
          ∑ r ∈ range d, ((s ((k + 1 + r) % d) : ℝ) - 1) := by
        apply sum_congr rfl; intro r _
        have := hg_step (k + r) (by omega)
        rwa [show k + r + 1 = k + 1 + r by omega] at this ⊢
      rw [h1, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, hsum_s (k + 1), sub_self]
    linarith [htel d]
  have hg_per_mul (m r : ℕ) : g (H + m * d + r) = g (H + r) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show H + (m + 1) * d + r = (H + m * d + r) + d by ring,
          hg_per _ (by omega), ih]
  let avg : ℝ := (∑ r ∈ range d, g (H + r)) / (d : ℝ)
  have hsum_blk (m : ℕ) : ∑ k ∈ range (m * d), (g (H + k) - avg) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (m + 1) * d = m * d + d by ring, sum_range_add, ih, zero_add]
      have h1 : ∑ r ∈ range d, (g (H + (m * d + r)) - avg) =
          ∑ r ∈ range d, (g (H + r) - avg) := by
        apply sum_congr rfl; intro r _
        rw [show H + (m * d + r) = H + m * d + r by omega, hg_per_mul]
      rw [h1, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      dsimp [avg]
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp [hdR]; ring
  let M_g : ℝ := (∑ r ∈ range d, |g (H + r) - avg|) + (∑ k ∈ range H, |g k - avg|) + 1
  have hMg_nn : 0 ≤ M_g := by
    dsimp [M_g]; positivity
  have hsum_g_bdd (n : ℕ) : |∑ k ∈ range n, (g k - avg)| ≤ M_g := by
    by_cases hn : n ≤ H
    · calc |∑ k ∈ range n, (g k - avg)|
          ≤ ∑ k ∈ range n, |g k - avg| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range H, |g k - avg| :=
            sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => abs_nonneg _)
        _ ≤ M_g := by dsimp [M_g]; linarith [sum_nonneg (s := range d) (fun r _ => abs_nonneg (g (H + r) - avg))]
    · push Not at hn
      let q := (n - H) / d
      let rem := (n - H) % d
      have hrem : rem < d := Nat.mod_lt _ hd
      have hn_eq : n = H + (q * d + rem) := by
        have hdiv := Nat.div_add_mod (n - H) d
        rw [mul_comm] at hdiv
        dsimp [q, rem]; omega
      rw [hn_eq, sum_range_add, sum_range_add]
      have hblk := hsum_blk q
      have htail : ∑ r ∈ range rem, (g (H + (q * d + r)) - avg) =
          ∑ r ∈ range rem, (g (H + r) - avg) := by
        apply sum_congr rfl; intro r _
        rw [show H + (q * d + r) = H + q * d + r by omega, hg_per_mul]
      rw [hblk, zero_add, htail]
      have h1 : |∑ k ∈ range H, (g k - avg)| ≤ ∑ k ∈ range H, |g k - avg| := abs_sum_le_sum_abs _ _
      have h2 : |∑ r ∈ range rem, (g (H + r) - avg)| ≤ ∑ r ∈ range d, |g (H + r) - avg| :=
        (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum_of_subset_of_nonneg (range_mono hrem.le) (fun _ _ _ => abs_nonneg _))
      have htri := abs_add_le (∑ k ∈ range H, (g k - avg)) (∑ r ∈ range rem, (g (H + r) - avg))
      dsimp [M_g]; linarith
  -- Connect Hsum U (n + d) + Hsum Y n to ∑_{k < n} (g k + k)
  have hnat_eq (n : ℕ) :
      Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) =
        Hsum U (d : ℝ) + ∑ k ∈ range n, (g k + (k : ℝ)) := by
    induction n with
    | zero =>
      have hY0 : Hsum Y (0 : ℝ) = 0 := by
        have := Hsum_nat Y 0; simpa using this
      simp [hY0]
    | succ n ih =>
      rw [show n + 1 + d = (n + d) + 1 by omega, Hsum_nat_succ, Hsum_nat_succ, sum_range_succ]
      dsimp [g]; linarith [ih]
  have hsum_k (n : ℕ) : ∑ k ∈ range n, (k : ℝ) = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hnat_bdd (n : ℕ) :
      |Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) -
        ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ))| ≤ |Hsum U (d : ℝ)| + M_g := by
    rw [hnat_eq]
    have hsplit : ∑ k ∈ range n, (g k + (k : ℝ)) =
        (∑ k ∈ range n, (g k - avg)) + avg * (n : ℝ) + ∑ k ∈ range n, (k : ℝ) := by
      have h1 : ∑ k ∈ range n, (g k + (k : ℝ)) =
          ∑ k ∈ range n, ((g k - avg) + avg + (k : ℝ)) :=
        sum_congr rfl (fun k _ => by ring)
      rw [h1, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm]
    rw [hsplit, hsum_k]
    have hrew : Hsum U (d : ℝ) + ((∑ k ∈ range n, (g k - avg)) + avg * (n : ℝ) +
        ((n : ℝ) ^ 2 / 2 - (n : ℝ) / 2)) - ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ)) =
        Hsum U (d : ℝ) + ∑ k ∈ range n, (g k - avg) := by ring
    rw [hrew]
    linarith [abs_add_le (Hsum U (d : ℝ)) (∑ k ∈ range n, (g k - avg)), hsum_g_bdd n]
  -- Now interpolate to real t ≥ 0
  let B := |Hsum U (d : ℝ)| + 3 * M_g + 2 * |avg| + 2
  refine ⟨avg - 1 / 2, B, by dsimp [B]; positivity, fun t ht => ?_⟩
  let n := ⌊t⌋₊
  let θ := t - (n : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le ht)
  have hθ1 : θ < 1 := by dsimp [θ, n]; linarith [Nat.lt_floor_add_one t]
  have hfl : ⌊t + (d : ℝ)⌋₊ = n + d := Nat.floor_add_natCast ht d
  have hU_int := Hsum_interp U (by positivity : 0 ≤ t + (d : ℝ))
  rw [hfl] at hU_int
  have hY_int : Hsum Y t = Hsum Y (n : ℝ) + θ * (((range (n + 1)).filter Y).card : ℝ) := Hsum_interp Y ht
  have hθd : t + (d : ℝ) - ((n + d : ℕ) : ℝ) = θ := by dsimp [θ]; push_cast; ring
  rw [hθd] at hU_int
  have hcomb : Hsum U (t + (d : ℝ)) + Hsum Y t =
      (Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ)) + θ * (g n + (n : ℝ)) := by
    rw [hU_int, hY_int]; dsimp [g]; ring
  have ht_eq : t = (n : ℝ) + θ := by dsimp [θ]; ring
  have hdiff : Hsum U (t + (d : ℝ)) + Hsum Y t - (t ^ 2 / 2 + (avg - 1 / 2) * t) =
      (Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) - ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ))) +
      θ * g n - θ ^ 2 / 2 - (avg - 1 / 2) * θ := by
    rw [hcomb, ht_eq]; ring
  rw [hdiff]
  have h1 := hnat_bdd n
  have h2 : |θ * g n| ≤ 2 * M_g + |avg| := by
    rw [abs_mul, abs_of_nonneg hθ0]
    have hgn : |g n| ≤ 2 * M_g + |avg| := by
      have h1' : g n - avg = (∑ k ∈ range (n + 1), (g k - avg)) - ∑ k ∈ range n, (g k - avg) := by
        rw [sum_range_succ]; ring
      have h2' : |g n - avg| ≤ 2 * M_g := by
        rw [h1']; exact (abs_sub _ _).trans (by linarith [hsum_g_bdd (n + 1), hsum_g_bdd n])
      have := abs_add_le (g n - avg) avg; simp at this; linarith
    nlinarith [abs_nonneg (g n)]
  have h3 : |θ ^ 2 / 2| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have h4 : |(avg - 1 / 2) * θ| ≤ |avg| + 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hθ0]
    have : |avg - 1 / 2| ≤ |avg| + 1 / 2 := by
      have := abs_sub avg (1 / 2 : ℝ); rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    nlinarith [abs_nonneg (avg - 1 / 2)]
  have htri1 := abs_sub ((Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) -
      ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ))) + θ * g n - θ ^ 2 / 2) ((avg - 1 / 2) * θ)
  have htri2 := abs_sub ((Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) -
      ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ))) + θ * g n) (θ ^ 2 / 2)
  have htri3 := abs_add_le (Hsum U ((n + d : ℕ) : ℝ) + Hsum Y (n : ℝ) -
      ((n : ℝ) ^ 2 / 2 + (avg - 1 / 2) * (n : ℝ))) (θ * g n)
  dsimp [B]; linarith only [htri1, htri2, htri3, h1, h2, h3, h4]

/-- Generic image-reindexing identity for `Hsum` under an injective map `f : ℕ → ℕ` (`i ≤ f i`). -/
private lemma Hsum_image_eq (U P : ℕ → Prop) [DecidablePred U] [DecidablePred P] (f : ℕ → ℕ)
    (hge : ∀ i, U i → i ≤ f i)
    (hinj : ∀ i1 i2, U i1 → U i2 → f i1 = f i2 → i1 = i2)
    (hiff : ∀ x, P x ↔ ∃ i, U i ∧ f i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : ⌊t⌋₊ < N) :
    Hsum P t = ∑ i ∈ (range N).filter U, max 0 (t - (f i : ℝ)) := by
  rw [Hsum_eq_sum_range_max P ht hN]
  let Q (i : ℕ) : Prop := f i < N
  let S1 := ((range N).filter U).filter Q
  have hsplit : ∑ i ∈ (range N).filter U, max 0 (t - (f i : ℝ)) =
      ∑ i ∈ S1, max 0 (t - (f i : ℝ)) := by
    rw [← sum_subset (filter_subset Q ((range N).filter U))]
    intro i hi hnot
    have hfi : N ≤ f i := by
      have : ¬ Q i := fun hq => hnot (mem_filter.mpr ⟨hi, hq⟩)
      dsimp [Q] at this; omega
    have htlt : t < (f i : ℝ) := by
      have h1 : (⌊t⌋₊ : ℝ) + 1 ≤ (f i : ℝ) := by exact_mod_cast (show ⌊t⌋₊ + 1 ≤ f i by omega)
      linarith [Nat.lt_floor_add_one t]
    exact max_eq_left (sub_nonpos.mpr htlt.le)
  rw [hsplit]
  symm
  refine sum_nbij f ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hiU, hfi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr hfi, (hiff (f i)).mpr ⟨i, (mem_filter.mp hiU).2, rfl⟩⟩
  · intro i1 hi1 i2 hi2 he
    exact hinj i1 i2 (mem_filter.mp (mem_filter.mp hi1).1).2 (mem_filter.mp (mem_filter.mp hi2).1).2 he
  · intro x hx
    obtain ⟨hxr, hPx⟩ := mem_filter.mp hx
    obtain ⟨i, hiU, hfi⟩ := (hiff x).mp hPx
    have hxN := mem_range.mp hxr
    have hfiN : f i < N := by rw [hfi]; exact hxN
    have hiN : i < N := lt_of_le_of_lt (hge i hiU) hfiN
    exact ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hiN, hiU⟩, hfiN⟩, hfi⟩
  · intro i _; rfl

/-- Reindex `FJ z` as a sum over `(range N).filter U` via a bijection `j : U → ℕ₊` with inverse `invJ`. -/
private lemma FJ_eq_sum_U (U : ℕ → Prop) [DecidablePred U] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    {t z : ℝ} (hz : 0 ≤ z) (hzt : z ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    FJ z = ∑ i ∈ (range N).filter U, max 0 (z - (j i : ℝ)) := by
  have hfl : ⌊z⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hzt
  rw [FJ_eq_sum_range hz (N := ⌊t⌋₊ + 2) (by omega)]
  let Q (i : ℕ) : Prop := j i < ⌊t⌋₊ + 2
  let S1 := ((range N).filter U).filter Q
  have hsplit : ∑ i ∈ (range N).filter U, max 0 (z - (j i : ℝ)) =
      ∑ i ∈ S1, max 0 (z - (j i : ℝ)) := by
    rw [← sum_subset (filter_subset Q ((range N).filter U))]
    intro i hi hnot
    have hge : ⌊t⌋₊ + 2 ≤ j i := by
      have : ¬ Q i := fun hq => hnot (mem_filter.mpr ⟨hi, hq⟩)
      dsimp [Q] at this; omega
    have hzlt : z < (j i : ℝ) := by
      have h1 : (⌊z⌋₊ : ℝ) + 1 ≤ (j i : ℝ) := by exact_mod_cast (show ⌊z⌋₊ + 1 ≤ j i by omega)
      linarith [Nat.lt_floor_add_one z]
    exact max_eq_left (sub_nonpos.mpr hzlt.le)
  rw [hsplit]
  refine sum_nbij invJ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
    have hi := hinv k hk1
    have hsup : invJ k ≤ (Icc 1 (⌊t⌋₊ + 1)).sup invJ :=
      le_sup (f := invJ) (mem_Icc.mpr ⟨hk1, by omega⟩)
    have hNlt : invJ k < N := by omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hNlt, hi.1⟩, by dsimp [Q]; omega⟩
  · intro k1 hk1 k2 hk2 he
    have h1 := hinv k1 (mem_Ico.mp hk1).1
    have h2 := hinv k2 (mem_Ico.mp hk2).1
    rw [← h1.2, ← h2.2, he]
  · intro i hi
    obtain ⟨hiU, hilt⟩ := mem_filter.mp hi
    have hUi := (mem_filter.mp hiU).2
    have hj1 : 1 ≤ j i := hj_pos i hUi
    have hi' := hinv (j i) hj1
    exact ⟨j i, mem_Ico.mpr ⟨hj1, hilt⟩, hj_inj _ _ hi'.1 hUi hi'.2⟩
  · intro k hk
    rw [(hinv k (mem_Ico.mp hk).1).2]

/-- Exact `CA` and `CB` identities for opaque predicates `U, M, Y` and bijection `j : U → ℕ₊`. -/
private lemma CA_sum_identity (U M : ℕ → Prop) [DecidablePred U] [DecidablePred M] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    (hM_inj : ∀ i1 i2, U i1 → U i2 → i1 + j i1 = i2 + j i2 → i1 = i2)
    (hM_iff : ∀ x, M x ↔ ∃ i, U i ∧ i + j i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    ∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ)) =
      Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t := by
  have hvt : v0 * t ≤ t := by nlinarith [v0_lt_one]
  have hut : u0 * t ≤ t := by nlinarith [u0_lt_one]
  have hN1 : ⌊v0 * t⌋₊ < N := lt_of_le_of_lt (Nat.floor_mono hvt) (by omega)
  have hN2 : ⌊t⌋₊ < N := by omega
  rw [Hsum_eq_sum_range_max U (mul_nonneg v0_pos.le ht) hN1,
      FJ_eq_sum_U U j invJ hj_pos hj_inj hinv (mul_nonneg u0_pos.le ht) hut hN,
      Hsum_image_eq U M (fun i => i + j i) (fun _ _ => by omega) hM_inj hM_iff ht hN2,
      ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  unfold tri
  have hsum : (v0 * t - (i : ℝ)) + (u0 * t - (j i : ℝ)) = t - ((i + j i : ℕ) : ℝ) := by
    push_cast; linear_combination t * u0_add_v0
  rw [hsum]

private lemma CB_sum_identity (U Y : ℕ → Prop) [DecidablePred U] [DecidablePred Y] (j invJ : ℕ → ℕ)
    (hj_pos : ∀ i, U i → 1 ≤ j i)
    (hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2)
    (hinv : ∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k)
    (hY_inj : ∀ i1 i2, U i1 → U i2 → i1 + 2 * j i1 = i2 + 2 * j i2 → i1 = i2)
    (hY_iff : ∀ x, Y x ↔ ∃ i, U i ∧ i + 2 * j i = x)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N) :
    ∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ)) =
      Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t := by
  have hvt : v0 * t ≤ t := by nlinarith [v0_lt_one]
  have hut : u0 * t ≤ t := by nlinarith [u0_lt_one]
  have hN1 : ⌊u0 * t⌋₊ < N := lt_of_le_of_lt (Nat.floor_mono hut) (by omega)
  have hN2 : ⌊t⌋₊ < N := by omega
  have h2 : 2 * FJ (v0 * t / 2) = ∑ i ∈ (range N).filter U, max 0 (v0 * t - 2 * (j i : ℝ)) := by
    rw [FJ_eq_sum_U U j invJ hj_pos hj_inj hinv (div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num))
        (by linarith) hN, mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]; congr 1; ring
  rw [Hsum_eq_sum_range_max U (mul_nonneg u0_pos.le ht) hN1, h2,
      Hsum_image_eq U Y (fun i => i + 2 * j i) (fun _ _ => by omega) hY_inj hY_iff ht hN2,
      ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  unfold tri
  have hsum : (u0 * t - (i : ℝ)) + (v0 * t - 2 * (j i : ℝ)) = t - ((i + 2 * j i : ℕ) : ℝ) := by
    push_cast; linear_combination t * u0_add_v0
  rw [hsum]

/-- Real-valued exact-tail flux approximation `|Hsum U t - Hsum M t - Hsum Y t - q * t| ≤ B_F`. -/
private lemma flux_real_from_exact (U M Y : ℕ → Prop) [DecidablePred U] [DecidablePred M] [DecidablePred Y]
    (H K : ℕ) (q : ℤ)
    (hex : ∀ x ≥ H, (if U x then (1 : ℕ) else 0) = (if M x then 1 else 0) + (if Y x then 1 else 0))
    (hF : ∀ n : ℕ, |((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
      (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
      (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) - q * n| ≤ K) :
    ∃ B_F : ℝ, 0 ≤ B_F ∧ ∀ t : ℝ, 0 ≤ t →
      |Hsum U t - Hsum M t - Hsum Y t - (q : ℝ) * t| ≤ B_F := by
  let Δ (n : ℕ) : ℤ := (((range n).filter U).card : ℤ) -
    (((range n).filter M).card : ℤ) - (((range n).filter Y).card : ℤ)
  have hΔ_const (n : ℕ) (hn : H ≤ n) : Δ n = Δ H := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hstep_k : Δ (k + 1) = Δ k := by
        dsimp [Δ]
        have hc (P : ℕ → Prop) [DecidablePred P] : (((range (k + 1)).filter P).card : ℤ) =
            (((range k).filter P).card : ℤ) + (if P k then 1 else 0) := by
          rw [range_add_one, filter_insert]
          split_ifs with hp
          · rw [card_insert_of_notMem (by simp)]; push_cast; ring
          · simp
        rw [hc U, hc M, hc Y]
        have he := hex k hk
        have heZ : (if U k then (1 : ℤ) else 0) =
            (if M k then 1 else 0) + (if Y k then 1 else 0) := by
          have : ((if U k then (1 : ℕ) else 0) : ℤ) =
              ((if M k then (1 : ℕ) else 0) : ℤ) + ((if Y k then (1 : ℕ) else 0) : ℤ) := by
            exact_mod_cast he
          split_ifs at this ⊢ <;> omega
        omega
      exact hstep_k.trans ih
  have hFn_eq (n : ℕ) :
      Hsum U (n : ℝ) - Hsum M (n : ℝ) - Hsum Y (n : ℝ) =
        (((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
          (∑ i ∈ (range n).filter M, ((n - i : ℕ) : ℤ)) -
          (∑ i ∈ (range n).filter Y, ((n - i : ℕ) : ℤ))) : ℝ) := by
    rw [Hsum_nat, Hsum_nat, Hsum_nat]; push_cast; rfl
  have hFn_bd (n : ℕ) : |Hsum U (n : ℝ) - Hsum M (n : ℝ) - Hsum Y (n : ℝ) - (q : ℝ) * (n : ℝ)| ≤ (K : ℝ) := by
    rw [hFn_eq]; exact_mod_cast hF n
  have hΔ_eq_q : Δ H = q := by
    have hstepF (n : ℕ) :
        (Hsum U ((n + 1 : ℕ) : ℝ) - Hsum M ((n + 1 : ℕ) : ℝ) - Hsum Y ((n + 1 : ℕ) : ℝ)) -
        (Hsum U (n : ℝ) - Hsum M (n : ℝ) - Hsum Y (n : ℝ)) = (Δ (n + 1) : ℝ) := by
      rw [Hsum_nat_succ, Hsum_nat_succ, Hsum_nat_succ]; dsimp [Δ]; push_cast; ring
    have htel (m : ℕ) :
        (Hsum U ((H + m : ℕ) : ℝ) - Hsum M ((H + m : ℕ) : ℝ) - Hsum Y ((H + m : ℕ) : ℝ)) -
        (Hsum U (H : ℝ) - Hsum M (H : ℝ) - Hsum Y (H : ℝ)) = (m : ℝ) * (Δ H : ℝ) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show H + (m + 1) = (H + m) + 1 by omega]
        have hs := hstepF (H + m)
        rw [hΔ_const (H + m + 1) (by omega)] at hs
        have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hm1]; linarith
    let m := 2 * K + 2
    have h1 := htel m
    have hF1 := hFn_bd (H + m)
    have hF2 := hFn_bd H
    have hdiff : |(m : ℝ) * ((Δ H : ℝ) - (q : ℝ))| ≤ 2 * (K : ℝ) := by
      have hHm : ((H + m : ℕ) : ℝ) = (H : ℝ) + (m : ℝ) := Nat.cast_add H m
      have hrew : (m : ℝ) * ((Δ H : ℝ) - (q : ℝ)) =
          (Hsum U ((H + m : ℕ) : ℝ) - Hsum M ((H + m : ℕ) : ℝ) - Hsum Y ((H + m : ℕ) : ℝ) -
            (q : ℝ) * ((H + m : ℕ) : ℝ)) -
          (Hsum U (H : ℝ) - Hsum M (H : ℝ) - Hsum Y (H : ℝ) - (q : ℝ) * (H : ℝ)) := by
        rw [hHm] at h1 ⊢; linarith
      rw [hrew]; exact (abs_sub _ _).trans (by linarith)
    have hdiffZ : (m : ℤ) * |Δ H - q| ≤ 2 * (K : ℤ) := by
      have h1' : (((m : ℤ) * |Δ H - q| : ℤ) : ℝ) ≤ (((2 * (K : ℤ) : ℤ) : ℝ)) := by
        push_cast
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hdiff
        exact hdiff
      exact_mod_cast h1'
    by_contra hne
    have hge1 : 1 ≤ |Δ H - q| := by
      have hnz : Δ H - q ≠ 0 := sub_ne_zero.mpr hne
      rcases lt_or_gt_of_ne hnz with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    dsimp [m] at hdiffZ; nlinarith
  let supΔ : ℕ := (range (H + 1)).sup (fun n => (Δ n).natAbs)
  let MΔ : ℝ := (supΔ : ℝ) + |(q : ℝ)| + 1
  have hMΔ_nn : 0 ≤ MΔ := by dsimp [MΔ]; positivity
  refine ⟨(K : ℝ) + MΔ, by positivity, fun t ht => ?_⟩
  let n := ⌊t⌋₊
  let θ := t - (n : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le ht)
  have hθ1 : θ < 1 := by dsimp [θ, n]; linarith [Nat.lt_floor_add_one t]
  have hU : Hsum U t = Hsum U (n : ℝ) + θ * (((range (n + 1)).filter U).card : ℝ) := Hsum_interp U ht
  have hM : Hsum M t = Hsum M (n : ℝ) + θ * (((range (n + 1)).filter M).card : ℝ) := Hsum_interp M ht
  have hY : Hsum Y t = Hsum Y (n : ℝ) + θ * (((range (n + 1)).filter Y).card : ℝ) := Hsum_interp Y ht
  have hΔr : (Δ (n + 1) : ℝ) = (((range (n + 1)).filter U).card : ℝ) -
      (((range (n + 1)).filter M).card : ℝ) - (((range (n + 1)).filter Y).card : ℝ) := by
    dsimp [Δ]; push_cast; ring
  have ht_eq : t = (n : ℝ) + θ := by dsimp [θ]; ring
  have hrew : Hsum U t - Hsum M t - Hsum Y t - (q : ℝ) * t =
      (Hsum U (n : ℝ) - Hsum M (n : ℝ) - Hsum Y (n : ℝ) - (q : ℝ) * (n : ℝ)) +
      θ * ((Δ (n + 1) : ℝ) - (q : ℝ)) := by
    rw [hU, hM, hY, hΔr, ht_eq]; ring
  rw [hrew]
  have hΔb : |(Δ (n + 1) : ℝ) - (q : ℝ)| ≤ MΔ := by
    by_cases hn : H ≤ n + 1
    · rw [hΔ_const (n + 1) hn, hΔ_eq_q, sub_self, abs_zero]; exact hMΔ_nn
    · push Not at hn
      have hsup : (Δ (n + 1)).natAbs ≤ supΔ :=
        le_sup (f := fun k => (Δ k).natAbs) (mem_range.mpr (by omega))
      have h1 : |(Δ (n + 1) : ℝ)| ≤ (supΔ : ℝ) := by
        have habs : |(Δ (n + 1) : ℝ)| = ((Δ (n + 1)).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [habs]; exact_mod_cast hsup
      have := abs_sub (Δ (n + 1) : ℝ) (q : ℝ)
      dsimp [MΔ]; linarith
  have h2 : |θ * ((Δ (n + 1) : ℝ) - (q : ℝ))| ≤ MΔ := by
    rw [abs_mul, abs_of_nonneg hθ0]; nlinarith [abs_nonneg ((Δ (n + 1) : ℝ) - (q : ℝ))]
  linarith [abs_add_le (Hsum U (n : ℝ) - Hsum M (n : ℝ) - Hsum Y (n : ℝ) - (q : ℝ) * (n : ℝ))
    (θ * ((Δ (n + 1) : ℝ) - (q : ℝ))), hFn_bd n]

private lemma master_alg_identity
    (d_t d_u d_v d_uu d_uv g_t g_u g_v ca_t ca_u cb_t cb_u cb_v e_t e_u e_v lam l0 d t : ℝ) :
    (ca_t + ca_u + 2 * cb_t - cb_v) - s2 * lam * t - d * (e_t - e_u - e_v) =
    (d_t - d_u - d_v - (lam * t - ca_t - cb_t)) +
    (d_u - d_uu - d_uv - (lam * (u0 * t) - ca_u - cb_u)) -
    (d_t + g_t - (l0 * t - d * e_t)) +
    (d_u + g_u - (l0 * (u0 * t) - d * e_u)) +
    (d_v + g_v - (l0 * (v0 * t) - d * e_v)) +
    (g_t - (d_u - cb_t - (v0 / 2) * t)) -
    (g_u - (d_uu - cb_u - (v0 / 2) * (u0 * t))) -
    (g_v - (d_uv - cb_v - (v0 / 2) * (v0 * t))) := by
  have h1u : 1 + u0 = s2 := by unfold u0; ring
  linear_combination (lam * t) * h1u + (l0 * t + v0 / 2 * t) * u0_add_v0

private lemma sumD_alg_id (dt du gt l0t de cb v2t : ℝ) :
    dt + du = (dt + gt - (l0t - de)) - (gt - (du - cb - v2t)) + l0t - de + cb + v2t := by ring

private lemma Hsum_discrepancy_sqrt (U : ℕ → Prop) [DecidablePred U] (K_D : ℝ) (hKD_nn : 0 ≤ K_D)
    (hKD : ∀ t : ℝ, 0 ≤ t → |Hsum U t - t ^ 2 / (2 * s2)| ≤ K_D * (t + 1)) :
    ∀ t : ℝ, 0 ≤ t →
      |(((range (⌊t⌋₊ + 1)).filter U).card : ℝ) - t / s2| ≤
        (Real.sqrt (6 * s2 * K_D) + 1) * Real.sqrt (t + 1) := by
  intro t ht
  set cnt : ℝ := (((range (⌊t⌋₊ + 1)).filter U).card : ℝ)
  set e : ℝ := cnt - t / s2
  set x : ℝ := s2 * cnt
  have hcnt_nn : 0 ≤ cnt := Nat.cast_nonneg _
  have hcnt_le : cnt ≤ t + 1 := by
    have : ((range (⌊t⌋₊ + 1)).filter U).card ≤ ⌊t⌋₊ + 1 :=
      (card_filter_le _ _).trans (by rw [card_range])
    have h1 : (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) ≤ (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast this
    change (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) ≤ t + 1
    linarith [Nat.floor_le ht]
  have hx_nn : 0 ≤ x := mul_nonneg s2_pos.le hcnt_nn
  have hsub : Hsum U t + cnt * (x - t) ≤ Hsum U x := Hsum_subgradient U ht hx_nn
  have hcalc : cnt * (x - t) - (x ^ 2 / (2 * s2) - t ^ 2 / (2 * s2)) = e ^ 2 / s2 := by
    have hs : s2 ≠ 0 := s2_pos.ne'
    have hxe : x = s2 * (e + t / s2) := by
      have : cnt = e + t / s2 := by simp only [e]; ring
      rw [show x = s2 * cnt from rfl, this]
    have hce : cnt = e + t / s2 := by simp only [e]; ring
    rw [hxe, hce]
    field_simp [hs]
    nlinarith [s2_sq]
  have hkey : e ^ 2 / s2 ≤ (Hsum U x - x ^ 2 / (2 * s2)) - (Hsum U t - t ^ 2 / (2 * s2)) := by
    linarith
  have hDx := (abs_le.mp (hKD x hx_nn)).2
  have hDt := (abs_le.mp (hKD t ht)).1
  have hx_le : x + t + 2 ≤ 6 * (t + 1) := by
    have : x = s2 * cnt := rfl
    nlinarith [s2_lt, hcnt_le]
  have hsq_bd : e ^ 2 ≤ (6 * s2 * K_D) * (t + 1) := by
    have h2 : e ^ 2 / s2 ≤ 6 * K_D * (t + 1) := by nlinarith
    rw [div_le_iff₀ s2_pos] at h2; linarith
  have hsqrt_le : |e| ≤ Real.sqrt (6 * s2 * K_D) * Real.sqrt (t + 1) := by
    rw [← Real.sqrt_mul (by have := s2_pos; positivity), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_bd
  nlinarith [Real.sqrt_nonneg (t + 1)]

/-- Abstract analytic bootstrap: given `CA, CB ≥ 0` satisfying the exact identities with
`Hsum U, Hsum M, Hsum Y`, derives `O(t)` hinge bounds, `O(√(t+1))` discrepancy, and
the `O(√(t+1))` master triangle-slack approximation. -/
private lemma bootstrap_analytic_core (U M Y : ℕ → Prop) [DecidablePred U] [DecidablePred M] [DecidablePred Y]
    (CA CB : ℝ → ℝ) (d : ℕ) (q : ℤ)
    (hq : 1 ≤ q) (B_F μ B_per : ℝ) (hBF_nn : 0 ≤ B_F) (hBper_nn : 0 ≤ B_per)
    (hCA_nn : ∀ t, 0 ≤ CA t) (hCB_nn : ∀ t, 0 ≤ CB t)
    (hCA_id : ∀ t, 0 ≤ t → CA t = Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t)
    (hCB_id : ∀ t, 0 ≤ t → CB t = Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t)
    (hflux : ∀ t, 0 ≤ t → |Hsum U t - Hsum M t - Hsum Y t - (q : ℝ) * t| ≤ B_F)
    (hper : ∀ t, 0 ≤ t → |Hsum U (t + (d : ℝ)) + Hsum Y t - (t ^ 2 / 2 + μ * t)| ≤ B_per) :
    ∃ (K_A K_B K_D C_e0 C_S : ℝ),
      0 ≤ K_A ∧ 0 ≤ K_B ∧ 0 ≤ K_D ∧ 0 ≤ C_e0 ∧ 0 ≤ C_S ∧
      (∀ t, 0 ≤ t → CA t ≤ K_A * (t + 1) ∧ CB t ≤ K_B * (t + 1) ∧
        |CA t + CA (u0 * t) + 2 * CB t - CB (v0 * t) - s2 * ((q : ℝ) - 1 / 2) * t| ≤
          C_S * Real.sqrt (t + 1)) ∧
      (∀ t, 0 ≤ t →
        |Hsum U t - t ^ 2 / (2 * s2)| ≤ K_D * (t + 1) ∧
        |(((range (⌊t⌋₊ + 1)).filter U).card : ℝ) - t / s2| ≤ C_e0 * Real.sqrt (t + 1)) := by
  let D (t : ℝ) : ℝ := Hsum U t - t ^ 2 / (2 * s2)
  let G (t : ℝ) : ℝ := Hsum Y t - (v0 / 4) * t ^ 2
  let e0 (t : ℝ) : ℝ := (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) - t / s2
  let lam : ℝ := (q : ℝ) - 1 / 2
  let S (t : ℝ) : ℝ := CA t + CA (u0 * t) + 2 * CB t - CB (v0 * t)
  let l0 : ℝ := μ - (d : ℝ) / s2
  let B_H : ℝ := B_per + (d : ℝ) ^ 2
  let B_S : ℝ := 2 * (B_F + 1) + 3 + 3 * B_H
  have hBH_nn : 0 ≤ B_H := by dsimp [B_H]; positivity
  have hBS_nn : 0 ≤ B_S := by dsimp [B_S]; positivity
  have hlam_nn : 0 ≤ lam := by
    have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp [lam]; linarith
  have hWD (t : ℝ) (ht : 0 ≤ t) :
      |D t - D (u0 * t) - D (v0 * t) - (lam * t - CA t - CB t)| ≤ B_F + 1 := by
    have h1 := hCA_id t ht; have h2 := hCB_id t ht
    have h3 := FJ_approx (mul_nonneg u0_pos.le ht)
    have h4 := FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num : (0 : ℝ) ≤ 2))
    have h5 := abs_le.mp (hflux t ht)
    have hrew : D t - D (u0 * t) - D (v0 * t) - (lam * t - CA t - CB t) =
        (Hsum U t - Hsum M t - Hsum Y t - (q : ℝ) * t) +
        (FJ (u0 * t) - ((u0 * t) ^ 2 / 2 - u0 * t / 2)) +
        2 * (FJ (v0 * t / 2) - ((v0 * t / 2) ^ 2 / 2 - (v0 * t / 2) / 2)) := by
      dsimp [D, lam]; rw [h1, h2]
      linear_combination t ^ 2 * quad_cancel_1 - (t / 2) * u0_add_v0
    rw [hrew, abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hGD (t : ℝ) (ht : 0 ≤ t) : |G t - (D (u0 * t) - CB t - (v0 / 2) * t)| ≤ 1 := by
    have h4 := FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num : (0 : ℝ) ≤ 2))
    have hrew : G t - (D (u0 * t) - CB t - (v0 / 2) * t) =
        2 * (FJ (v0 * t / 2) - ((v0 * t / 2) ^ 2 / 2 - (v0 * t / 2) / 2)) := by
      dsimp [G, D]; rw [hCB_id t ht]; linear_combination t ^ 2 * quad_cancel_2
    rw [hrew, abs_le]; constructor <;> linarith [h4.1, h4.2]
  have hHG (t : ℝ) (ht : 0 ≤ t) : |D t + G t - (l0 * t - (d : ℝ) * e0 t)| ≤ B_H := by
    have hp := abs_le.mp (hper t ht)
    have hsh := Hsum_shift_diff U ht d
    have hrew : D t + G t - (l0 * t - (d : ℝ) * e0 t) =
        (Hsum U (t + (d : ℝ)) + Hsum Y t - (t ^ 2 / 2 + μ * t)) -
        ((Hsum U (t + (d : ℝ)) - Hsum U t) - (d : ℝ) * (((range (⌊t⌋₊ + 1)).filter U).card : ℝ)) := by
      dsimp [D, G, l0, e0]; linear_combination -t ^ 2 * quad_cancel_3
    rw [hrew, abs_le]; dsimp [B_H]; constructor <;> linarith only [hp.1, hp.2, hsh.1, hsh.2]
  have hMaster (t : ℝ) (ht : 0 ≤ t) :
      |S t - s2 * lam * t - (d : ℝ) * (e0 t - e0 (u0 * t) - e0 (v0 * t))| ≤ B_S := by
    have htu := mul_nonneg u0_pos.le ht; have htv := mul_nonneg v0_pos.le ht
    have w1 := abs_le.mp (hWD t ht); have w2 := abs_le.mp (hWD (u0 * t) htu)
    have g1 := abs_le.mp (hGD t ht); have g2 := abs_le.mp (hGD (u0 * t) htu); have g3 := abs_le.mp (hGD (v0 * t) htv)
    have hh1 := abs_le.mp (hHG t ht); have hh2 := abs_le.mp (hHG (u0 * t) htu); have hh3 := abs_le.mp (hHG (v0 * t) htv)
    have hcomm : u0 * (v0 * t) = v0 * (u0 * t) := by ring
    rw [hcomm] at g3
    have hrew := master_alg_identity (D t) (D (u0 * t)) (D (v0 * t)) (D (u0 * (u0 * t))) (D (v0 * (u0 * t)))
      (G t) (G (u0 * t)) (G (v0 * t)) (CA t) (CA (u0 * t)) (CB t) (CB (u0 * t)) (CB (v0 * t))
      (e0 t) (e0 (u0 * t)) (e0 (v0 * t)) lam l0 (d : ℝ) t
    change |(CA t + CA (u0 * t) + 2 * CB t - CB (v0 * t)) - s2 * lam * t -
        (d : ℝ) * (e0 t - e0 (u0 * t) - e0 (v0 * t))| ≤ B_S
    rw [hrew, abs_le]; dsimp [B_S]
    constructor <;> linarith only [w1.1, w1.2, w2.1, w2.2, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2,
      hh1.1, hh1.2, hh2.1, hh2.2, hh3.1, hh3.2]
  have hCo (t : ℝ) (ht : 0 ≤ t) : |e0 t| ≤ t + 1 := by
    have hcard_nn : 0 ≤ (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) := Nat.cast_nonneg _
    have hcard_le : (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) ≤ t + 1 := by
      have : ((range (⌊t⌋₊ + 1)).filter U).card ≤ ⌊t⌋₊ + 1 :=
        (card_filter_le _ _).trans (by rw [card_range])
      have h1 : (((range (⌊t⌋₊ + 1)).filter U).card : ℝ) ≤ (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast this
      linarith [Nat.floor_le ht]
    have ht_div_nn : 0 ≤ t / s2 := div_nonneg ht s2_pos.le
    have ht_div_le : t / s2 ≤ t := by rw [div_le_iff₀ s2_pos]; nlinarith [s2_gt]
    dsimp [e0]; rw [abs_le]; constructor <;> linarith
  have hCB_lin : ∃ K_B : ℝ, 0 ≤ K_B ∧ ∀ t : ℝ, 0 ≤ t → CB t ≤ K_B * (t + 1) := by
    let M_B : ℝ := (s2 * lam + 5 * (d : ℝ) + B_S) / 2
    have hMB_nn : 0 ≤ M_B := by dsimp [M_B]; have := s2_pos; positivity
    have hCB_sm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |CB t| ≤ 5 := by
      intro t ht ht1
      rw [abs_of_nonneg (hCB_nn t), hCB_id t ht]
      have h1 := Hsum_le_sq U (mul_nonneg u0_pos.le ht)
      have h2 := Hsum_nonneg Y ht
      have h3 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num : (0 : ℝ) ≤ 2))).2
      have hu1 : u0 * t ≤ 1 := by nlinarith only [u0_pos, u0_lt_one, ht, ht1]
      have h4 : u0 * t * (u0 * t + 1) ≤ 2 := by nlinarith only [hu1, mul_nonneg u0_pos.le ht]
      have hv1 : v0 * t / 2 ≤ 1 := by nlinarith only [v0_pos, v0_lt_one, ht, ht1]
      have h5 : (v0 * t / 2) ^ 2 / 2 - (v0 * t / 2) / 2 ≤ 1 := by
        nlinarith only [hv1, div_nonneg (mul_nonneg v0_pos.le ht) (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [h1, h2, h3, h4, h5]
    have hCB_st : ∀ t : ℝ, 1 ≤ t → |CB t| ≤ (1 / 2) * |CB (v0 * t)| + M_B * t := by
      intro t ht1
      have ht0 : 0 ≤ t := by linarith
      rw [abs_of_nonneg (hCB_nn t), abs_of_nonneg (hCB_nn (v0 * t))]
      have hm := (abs_le.mp (hMaster t ht0)).2
      have h1 := abs_le.mp (hCo t ht0)
      have h2 := abs_le.mp (hCo (u0 * t) (mul_nonneg u0_pos.le ht0))
      have h3 := abs_le.mp (hCo (v0 * t) (mul_nonneg v0_pos.le ht0))
      have htri : e0 t - e0 (u0 * t) - e0 (v0 * t) ≤ 5 * t := by
        have huv : u0 * t + v0 * t = t := by linear_combination t * u0_add_v0
        linarith only [h1.2, h2.1, h3.1, huv, ht1]
      have herr : (d : ℝ) * (e0 t - e0 (u0 * t) - e0 (v0 * t)) ≤ 5 * (d : ℝ) * t := by
        nlinarith [Nat.cast_nonneg (α := ℝ) d, htri]
      dsimp [S] at hm; dsimp [M_B]
      nlinarith only [hm, herr, hCA_nn t, hCA_nn (u0 * t), hBS_nn, ht1]
    obtain ⟨K_B, hKB_nn, hKB⟩ := linear_contraction CB (1 / 2) v0 M_B 5
      (by norm_num) v0_pos v0_lt_one (by linarith [v0_lt_one]) hMB_nn (by norm_num) hCB_sm hCB_st
    exact ⟨K_B, hKB_nn, fun t ht => (le_abs_self _).trans (hKB t ht)⟩
  obtain ⟨K_B, hKB_nn, hKB⟩ := hCB_lin
  let K_A : ℝ := s2 * lam + K_B + 5 * (d : ℝ) + B_S
  have hKA_nn : 0 ≤ K_A := by dsimp [K_A]; have := s2_pos; positivity
  have hKA (t : ℝ) (ht : 0 ≤ t) : CA t ≤ K_A * (t + 1) := by
    have hm := (abs_le.mp (hMaster t ht)).2
    have hcbv := hKB (v0 * t) (mul_nonneg v0_pos.le ht)
    have h1 := abs_le.mp (hCo t ht)
    have h2 := abs_le.mp (hCo (u0 * t) (mul_nonneg u0_pos.le ht))
    have h3 := abs_le.mp (hCo (v0 * t) (mul_nonneg v0_pos.le ht))
    have htri : e0 t - e0 (u0 * t) - e0 (v0 * t) ≤ 5 * (t + 1) := by
      have huv : u0 * t + v0 * t = t := by linear_combination t * u0_add_v0
      linarith only [h1.2, h2.1, h3.1, huv, ht]
    have herr : (d : ℝ) * (e0 t - e0 (u0 * t) - e0 (v0 * t)) ≤ 5 * (d : ℝ) * (t + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d, htri]
    have hvt : v0 * t + 1 ≤ t + 1 := by nlinarith [v0_lt_one, ht]
    dsimp [S] at hm; dsimp [K_A]
    nlinarith only [hm, herr, hcbv, hvt, hCA_nn (u0 * t), hCB_nn t, hKB_nn, hBS_nn, s2_pos, hlam_nn, ht]
  have hD_lin : ∃ K_D : ℝ, 0 ≤ K_D ∧ ∀ t : ℝ, 0 ≤ t → |D t| ≤ K_D * (t + 1) := by
    have hD_sm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |D t| ≤ 3 := by
      intro t ht ht1
      dsimp [D]; rw [abs_le]
      have h1 := Hsum_nonneg U ht; have h2 := Hsum_le_sq U ht
      have h3 : t ^ 2 / (2 * s2) ≤ 1 := by rw [div_le_iff₀ (by linarith [s2_pos])]; nlinarith [s2_gt]
      have h4 : 0 ≤ t ^ 2 / (2 * s2) := div_nonneg (sq_nonneg t) (by linarith [s2_pos])
      constructor <;> nlinarith
    let M_D : ℝ := |l0| + 2 * (d : ℝ) + 2 * K_B + v0 / 2 + B_H + 1
    have hMD_nn : 0 ≤ M_D := by dsimp [M_D]; have := v0_pos; positivity
    have hD_st : ∀ t : ℝ, 1 ≤ t → |D t| ≤ 1 * |D (u0 * t)| + M_D * t := by
      intro t ht1
      have ht0 : 0 ≤ t := by linarith
      have hg := abs_le.mp (hGD t ht0); have hh := abs_le.mp (hHG t ht0)
      have hcb := hKB t ht0; have hcb0 := hCB_nn t; have he := abs_le.mp (hCo t ht0)
      have hsumD := sumD_alg_id (D t) (D (u0 * t)) (G t) (l0 * t) ((d : ℝ) * e0 t) (CB t) ((v0 / 2) * t)
      have hbd : |D t + D (u0 * t)| ≤ M_D * t := by
        rw [hsumD, abs_le]
        have hl0 : -(|l0| * t) ≤ l0 * t ∧ l0 * t ≤ |l0| * t :=
          ⟨by nlinarith only [neg_le_abs l0, ht0], by nlinarith only [le_abs_self l0, ht0]⟩
        have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
        have hde : -(2 * (d : ℝ) * t) ≤ (d : ℝ) * e0 t ∧ (d : ℝ) * e0 t ≤ 2 * (d : ℝ) * t :=
          ⟨by nlinarith only [he.1, ht1, hd0], by nlinarith only [he.2, ht1, hd0]⟩
        have hcb2 : CB t ≤ 2 * K_B * t := by nlinarith only [hcb, hKB_nn, ht1]
        dsimp [M_D]
        have hBHt : B_H ≤ B_H * t := by nlinarith only [hBH_nn, ht1]
        have hKBt : 0 ≤ 2 * K_B * t := by nlinarith only [hKB_nn, ht0]
        have hv0t : 0 ≤ v0 / 2 * t := by nlinarith only [v0_pos, ht0]
        constructor <;> linarith only [hg.1, hg.2, hh.1, hh.2, hcb2, hcb0, hBHt, hKBt, hv0t, hl0.1, hl0.2, hde.1, hde.2, ht1]
      have htri := abs_le.mp hbd; have hdu := abs_le.mp (le_refl |D (u0 * t)|)
      rw [one_mul, abs_le]; constructor <;> linarith only [htri.1, htri.2, hdu.1, hdu.2]
    exact linear_contraction D 1 u0 M_D 3 zero_le_one u0_pos u0_lt_one (by linarith [u0_lt_one])
      hMD_nn (by norm_num) hD_sm hD_st
  obtain ⟨K_D, hKD_nn, hKD⟩ := hD_lin
  let C_e0 : ℝ := Real.sqrt (6 * s2 * K_D) + 1
  have hCe0_nn : 0 ≤ C_e0 := by dsimp [C_e0]; positivity
  have he0_sqrt : ∀ t : ℝ, 0 ≤ t → |e0 t| ≤ C_e0 * Real.sqrt (t + 1) :=
    Hsum_discrepancy_sqrt U K_D hKD_nn hKD
  let C_S : ℝ := 3 * (d : ℝ) * C_e0 + B_S
  have hCS_nn : 0 ≤ C_S := by dsimp [C_S]; positivity
  have hS_approx (t : ℝ) (ht : 0 ≤ t) : |S t - s2 * lam * t| ≤ C_S * Real.sqrt (t + 1) := by
    have hm := abs_le.mp (hMaster t ht)
    have h1 := he0_sqrt t ht
    have h2 := he0_sqrt (u0 * t) (mul_nonneg u0_pos.le ht)
    have h3 := he0_sqrt (v0 * t) (mul_nonneg v0_pos.le ht)
    have hu_sq : Real.sqrt (u0 * t + 1) ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by nlinarith [u0_lt_one])
    have hv_sq : Real.sqrt (v0 * t + 1) ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by nlinarith [v0_lt_one])
    have h1sq : (1 : ℝ) ≤ Real.sqrt (t + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by linarith)
    have herr : |(d : ℝ) * (e0 t - e0 (u0 * t) - e0 (v0 * t))| ≤
        3 * (d : ℝ) * C_e0 * Real.sqrt (t + 1) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      have htri : |e0 t - e0 (u0 * t) - e0 (v0 * t)| ≤ |e0 t| + |e0 (u0 * t)| + |e0 (v0 * t)| := by
        linarith [abs_sub (e0 t - e0 (u0 * t)) (e0 (v0 * t)), abs_sub (e0 t) (e0 (u0 * t))]
      have hsum : |e0 t - e0 (u0 * t) - e0 (v0 * t)| ≤ 3 * C_e0 * Real.sqrt (t + 1) := by
        nlinarith only [htri, h1, h2, h3, hu_sq, hv_sq, hCe0_nn]
      have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) d)
      linarith only [hmul]
    have herr' := abs_le.mp herr
    have hBSt : B_S ≤ B_S * Real.sqrt (t + 1) := by nlinarith only [hBS_nn, h1sq]
    rw [abs_le]; dsimp [C_S]
    constructor <;> linarith only [hm.1, hm.2, herr'.1, herr'.2, hBSt]
  exact ⟨K_A, K_B, K_D, C_e0, C_S, hKA_nn, hKB_nn, hKD_nn, hCe0_nn, hCS_nn,
    fun t ht => ⟨hKA t ht, hKB t ht, hS_approx t ht⟩,
    fun t ht => ⟨hKD t ht, he0_sqrt t ht⟩⟩

/-- Master bootstrap under two omitted columns `c < e` for ANY `v : ℕ`:
proves `O(t)` quadratic-centered hinge sums `D, CA, CB`, pointwise `O(√(t+1))`
discrepancy for all three projections `U, M, Y`, and the exact triangle-slack
master approximation `|CA(t) + CA(u₀ t) + 2 CB(t) - CB(v₀ t) - √2 (q - 1/2) t| ≤ C_S √(t + 1)`. -/
private theorem two_omissions_bootstrap {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let j (i : ℕ) := r i + C - (i + J)
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    ∃ (q : ℤ) (invJ : ℕ → ℕ) (K_A K_B K_D C_e C_S : ℝ),
      1 ≤ q ∧
      (∀ k, 1 ≤ k → U (invJ k) ∧ j (invJ k) = k) ∧
      0 ≤ K_A ∧ 0 ≤ K_B ∧ 0 ≤ K_D ∧ 0 ≤ C_e ∧ 0 ≤ C_S ∧
      (∀ t : ℝ, 0 ≤ t → ∀ N : ℕ, max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N →
        (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) ≤ K_A * (t + 1) ∧
        (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) ≤ K_B * (t + 1) ∧
        |(∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
         (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
         2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
         (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) -
         s2 * ((q : ℝ) - 1 / 2) * t| ≤ C_S * Real.sqrt (t + 1)) ∧
      (∀ t : ℝ, 0 ≤ t →
        |Hsum U t - t ^ 2 / (2 * s2)| ≤ K_D * (t + 1) ∧
        |(((range (⌊t⌋₊ + 1)).filter U).card : ℝ) - t / s2| ≤ C_e * Real.sqrt (t + 1)) ∧
      (∀ n : ℕ,
        |(((range n).filter U).card : ℝ) - (n : ℝ) / s2| ≤ C_e * Real.sqrt ((n : ℝ) + 1) ∧
        |(((range n).filter M).card : ℝ) - (n : ℝ) / (1 + s2)| ≤ C_e * Real.sqrt ((n : ℝ) + 1) ∧
        |(((range n).filter Y).card : ℝ) - (n : ℝ) / (2 + s2)| ≤ C_e * Real.sqrt ((n : ℝ) + 1)) := by
  intro J C U j M Y
  let d := (e - c).toNat
  obtain ⟨H, K, s, q, hd, hq, _hs_le, hs_per, hS_eq, _h02, _h10, _hrig0, _hrig2,
    hex, hstep, _hMY, hUY, hMYc, hF, _hP⟩ :=
    two_omissions_residue_rigidity r hr c e hlt mc me
  change 0 < d at hd
  change ∀ t, s (t % d) = s t at hs_per
  change ∑ t ∈ range d, s t = d at hS_eq
  have hsurj (k : ℕ) : ∃ i, 1 ≤ k → U i ∧ j i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨i, h1, h2⟩ := left_dist_surj r hr c e hlt mc me k hk
      exact ⟨i, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose invJ hinvJ using hsurj
  have hj_pos : ∀ i, U i → 1 ≤ j i := fun i h => by dsimp [U, j] at h ⊢; omega
  have hj_inj : ∀ i1 i2, U i1 → U i2 → j i1 = j i2 → i1 = i2 := fun i1 i2 h1 h2 he =>
    projection_inj_Y r hr i1 i2 (Or.inl (by dsimp [U, j] at h1 h2 he; omega))
  have hM_inj : ∀ i1 i2, U i1 → U i2 → i1 + j i1 = i2 + j i2 → i1 = i2 := fun i1 i2 h1 h2 he =>
    row_inj_Y r hr (by dsimp [U, j] at h1 h2 he; omega)
  have hY_inj : ∀ i1 i2, U i1 → U i2 → i1 + 2 * j i1 = i2 + 2 * j i2 → i1 = i2 := fun i1 i2 h1 h2 he =>
    projection_inj_Y r hr i1 i2 (Or.inr (by dsimp [U, j] at h1 h2 he; omega))
  have hM_iff : ∀ x, M x ↔ ∃ i, U i ∧ i + j i = x := fun x =>
    ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, by dsimp [U, j] at hi he ⊢; omega⟩,
     fun ⟨i, hi, he⟩ => ⟨i, hi, by dsimp [U, j] at hi he ⊢; omega⟩⟩
  have hY_iff : ∀ x, Y x ↔ ∃ i, U i ∧ i + 2 * j i = x := fun x =>
    ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, by dsimp [U, j] at hi he ⊢; omega⟩,
     fun ⟨i, hi, he⟩ => ⟨i, hi, by dsimp [U, j] at hi he ⊢; omega⟩⟩
  let N0 (t : ℝ) : ℕ := max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1)
  let CA (t : ℝ) : ℝ := ∑ i ∈ (range (N0 t)).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))
  let CB (t : ℝ) : ℝ := ∑ i ∈ (range (N0 t)).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))
  have hCA_id (t : ℝ) (ht : 0 ≤ t) : CA t = Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t :=
    CA_sum_identity U M j invJ hj_pos hj_inj hinvJ hM_inj hM_iff ht le_rfl
  have hCB_id (t : ℝ) (ht : 0 ≤ t) : CB t = Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t :=
    CB_sum_identity U Y j invJ hj_pos hj_inj hinvJ hY_inj hY_iff ht le_rfl
  obtain ⟨B_F, hBF_nn, hflux⟩ := flux_real_from_exact U M Y H K q hex hF
  obtain ⟨μ, B_per, hBper_nn, hper⟩ := periodic_hinge_sum U Y H d hd s hs_per hS_eq hstep
  obtain ⟨K_A, K_B, K_D, C_e0, C_S, hKA_nn, hKB_nn, hKD_nn, hCe0_nn, hCS_nn, hS_bd, hD_bd⟩ :=
    bootstrap_analytic_core U M Y CA CB d q hq B_F μ B_per hBF_nn hBper_nn
      (fun t => sum_nonneg (fun _ _ => tri_nonneg _ _))
      (fun t => sum_nonneg (fun _ _ => tri_nonneg _ _))
      hCA_id hCB_id hflux hper
  let C_e : ℝ := 2 * C_e0 + 3 * (K : ℝ) + 4
  have hCe_nn : 0 ≤ C_e := by dsimp [C_e]; positivity
  refine ⟨q, invJ, K_A, K_B, K_D, C_e, C_S, hq, hinvJ,
    hKA_nn, hKB_nn, hKD_nn, hCe_nn, hCS_nn, ?_, ?_, ?_⟩
  · intro t ht N hN
    have hN_u : N0 (u0 * t) ≤ N := by
      have hfl : ⌊u0 * t⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (by nlinarith [u0_lt_one])
      have hsup : (Icc 1 (⌊u0 * t⌋₊ + 1)).sup invJ ≤ (Icc 1 (⌊t⌋₊ + 1)).sup invJ :=
        Finset.sup_mono (Icc_subset_Icc_right (by omega))
      dsimp [N0] at hN ⊢; omega
    have hN_v : N0 (v0 * t) ≤ N := by
      have hfl : ⌊v0 * t⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (by nlinarith [v0_lt_one])
      have hsup : (Icc 1 (⌊v0 * t⌋₊ + 1)).sup invJ ≤ (Icc 1 (⌊t⌋₊ + 1)).sup invJ :=
        Finset.sup_mono (Icc_subset_Icc_right (by omega))
      dsimp [N0] at hN ⊢; omega
    have h1 := CA_sum_identity U M j invJ hj_pos hj_inj hinvJ hM_inj hM_iff ht hN
    rw [← hCA_id t ht] at h1
    have h2 := CA_sum_identity U M j invJ hj_pos hj_inj hinvJ hM_inj hM_iff (mul_nonneg u0_pos.le ht) hN_u
    rw [← hCA_id (u0 * t) (mul_nonneg u0_pos.le ht)] at h2
    have h3 := CB_sum_identity U Y j invJ hj_pos hj_inj hinvJ hY_inj hY_iff ht hN
    rw [← hCB_id t ht] at h3
    have h4 := CB_sum_identity U Y j invJ hj_pos hj_inj hinvJ hY_inj hY_iff (mul_nonneg v0_pos.le ht) hN_v
    rw [← hCB_id (v0 * t) (mul_nonneg v0_pos.le ht)] at h4
    rw [h1, h2, h3, h4]
    exact hS_bd t ht
  · intro t ht
    refine ⟨(hD_bd t ht).1, (hD_bd t ht).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (by dsimp [C_e]; linarith only [hCe0_nn, Nat.cast_nonneg (α := ℝ) K]) (Real.sqrt_nonneg _)
  · intro n
    have h1sq : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have he_n := (hD_bd (n : ℝ) (Nat.cast_nonneg n)).2
    rw [Nat.floor_natCast] at he_n
    have hcard_diff : (((range (n + 1)).filter U).card : ℝ) - (((range n).filter U).card : ℝ) ∈
        Set.Icc (0 : ℝ) 1 := by
      rw [range_add_one, filter_insert]
      split_ifs with hp
      · rw [card_insert_of_notMem (by simp)]; push_cast; simp
      · simp
    have hU_n : |(((range n).filter U).card : ℝ) - (n : ℝ) / s2| ≤ (C_e0 + 1) * Real.sqrt ((n : ℝ) + 1) := by
      have he' := abs_le.mp he_n
      rw [abs_le]; constructor <;> nlinarith only [he'.1, he'.2, hcard_diff.1, hcard_diff.2, h1sq]
    have hUY_n : |(((range n).filter U).card : ℝ) + (((range n).filter Y).card : ℝ) - (n : ℝ)| ≤ (K : ℝ) := by
      exact_mod_cast hUY n
    have hMY_n : |(((range n).filter M).card : ℝ) + 2 * (((range n).filter Y).card : ℝ) - (n : ℝ)| ≤ (K : ℝ) := by
      exact_mod_cast hMYc n
    have hY_id : (1 : ℝ) / s2 + 1 / (2 + s2) = 1 := by
      have h1 : s2 ≠ 0 := s2_pos.ne'
      have h2 : (2 : ℝ) + s2 ≠ 0 := by linarith [s2_pos]
      field_simp [h1, h2]; nlinarith [s2_sq]
    have hM_id : (1 : ℝ) / (1 + s2) + 2 / (2 + s2) = 1 := by
      have h1 : (1 : ℝ) + s2 ≠ 0 := by linarith [s2_pos]
      have h2 : (2 : ℝ) + s2 ≠ 0 := by linarith [s2_pos]
      field_simp [h1, h2]; nlinarith [s2_sq]
    have hY_n : |(((range n).filter Y).card : ℝ) - (n : ℝ) / (2 + s2)| ≤
        (C_e0 + (K : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by
      have h1 := abs_le.mp hU_n; have h2 := abs_le.mp hUY_n
      have hrew : (((range n).filter Y).card : ℝ) - (n : ℝ) / (2 + s2) =
          ((((range n).filter U).card : ℝ) + (((range n).filter Y).card : ℝ) - (n : ℝ)) -
          ((((range n).filter U).card : ℝ) - (n : ℝ) / s2) := by
        linear_combination -(n : ℝ) * hY_id
      rw [hrew, abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h1sq]
    have hM_n : |(((range n).filter M).card : ℝ) - (n : ℝ) / (1 + s2)| ≤
        (2 * C_e0 + 3 * (K : ℝ) + 3) * Real.sqrt ((n : ℝ) + 1) := by
      have h1 := abs_le.mp hY_n; have h2 := abs_le.mp hMY_n
      have hrew : (((range n).filter M).card : ℝ) - (n : ℝ) / (1 + s2) =
          ((((range n).filter M).card : ℝ) + 2 * (((range n).filter Y).card : ℝ) - (n : ℝ)) -
          2 * ((((range n).filter Y).card : ℝ) - (n : ℝ) / (2 + s2)) := by
        linear_combination -(n : ℝ) * hM_id
      rw [hrew, abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h1sq]
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hsq_nn : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
    exact ⟨hU_n.trans (mul_le_mul_of_nonneg_right (by dsimp [C_e]; linarith only [hCe0_nn, hK_nn]) hsq_nn),
           hM_n.trans (mul_le_mul_of_nonneg_right (by dsimp [C_e]; linarith only [hCe0_nn, hK_nn]) hsq_nn),
           hY_n.trans (mul_le_mul_of_nonneg_right (by dsimp [C_e]; linarith only [hCe0_nn, hK_nn]) hsq_nn)⟩

end Sec_Master

section Sec_PendingL2

private lemma tri_of_nonpos_sum {a b : ℝ} (ha : a ≤ 0) (hab : a + b ≤ 0) :
    tri a b = max 0 b := by
  unfold tri
  rw [max_eq_left ha, max_eq_left hab]; ring

private lemma tri_future_exact {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a + b ≤ 0) :
    tri a b = b := by
  unfold tri
  rw [max_eq_left ha, max_eq_right hb, max_eq_left hab]; ring

private lemma tri_future_zero {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    tri a b = 0 := by
  unfold tri
  rw [max_eq_left ha, max_eq_left hb, max_eq_left (by linarith)]; ring

private lemma pending_iter (f : ℕ → ℝ) (A B : ℝ) (_hB : 0 ≤ B) :
    ∀ k : ℕ, 1 ≤ k →
      f 0 ≤ (1 / 2) * f 1 - A + B →
      (∀ m, 1 ≤ m → m < k → f m ≤ (1 / 2) * f (m + 1) + B) →
      f 0 ≤ (1 / 2) ^ k * f k - A + (2 - (1 / 2) ^ (k - 1)) * B := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro h0 _
    norm_num; linarith
  | succ k hk ih =>
    intro h0 hstep
    have hprev := ih h0 (fun m hm1 hmk => hstep m hm1 (by omega))
    have hk_st := hstep k hk (by omega)
    have hpow_nn : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have hmul : (1 / 2) ^ k * f k ≤ (1 / 2) ^ k * ((1 / 2) * f (k + 1) + B) :=
      mul_le_mul_of_nonneg_left hk_st hpow_nn
    have hpow_eq : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ]; ring
    have hpow_succ : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) := pow_succ _ _
    have hsub_eq : k + 1 - 1 = k := by omega
    rw [hsub_eq, hpow_succ]
    rw [hpow_eq] at hprev
    linarith

private lemma pending_bound_from_bootstrap (U : ℕ → Prop) [DecidablePred U] (j invJ : ℕ → ℕ)
    (q : ℤ) (hq : 1 ≤ q) (K_A K_B C_S : ℝ)
    (_hKA_nn : 0 ≤ K_A) (hKB_nn : 0 ≤ K_B) (hCS_nn : 0 ≤ C_S)
    (hS_bd : ∀ t : ℝ, 0 ≤ t → ∀ N : ℕ, max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N →
      (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) ≤ K_A * (t + 1) ∧
      (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) ≤ K_B * (t + 1) ∧
      |(∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
       (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
       2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
       (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) -
       s2 * ((q : ℝ) - 1 / 2) * t| ≤ C_S * Real.sqrt (t + 1)) :
    ∃ (ε : ℝ) (T₀ : ℕ), 0 < ε ∧
      ∀ T : ℕ, T₀ ≤ T → ∀ P : Finset ℕ,
        (∀ i ∈ P, U i ∧ T < i ∧ (j i : ℝ) ≤ ε * (T : ℝ)) →
        P.card ≤ q.toNat - 1 := by
  have h2v_gt : (1 : ℝ) < 2 / v0 := by rw [one_lt_div v0_pos]; linarith [v0_lt_one]
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (10 * K_B + 1) h2v_gt
  let k : ℕ := max k0 1
  have hk1 : 1 ≤ k := le_max_right k0 1
  have hk_pow : (v0 / 2) ^ k * K_B ≤ 1 / 10 := by
    have hmono : (2 / v0) ^ k0 ≤ (2 / v0) ^ k :=
      pow_le_pow_right₀ h2v_gt.le (le_max_left k0 1)
    have hgt : 10 * K_B + 1 < (2 / v0) ^ k := lt_of_lt_of_le hk0 hmono
    have hinv : (v0 / 2) ^ k * (2 / v0) ^ k = 1 := by
      rw [← mul_pow]; field_simp [v0_pos.ne']; simp
    have hpos1 : (0 : ℝ) < (v0 / 2) ^ k := by have := v0_pos; positivity
    have hpos2 : (0 : ℝ) < (2 / v0) ^ k := by have := v0_pos; positivity
    nlinarith only [hgt, hinv, hpos1, hpos2, hKB_nn]
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let ε : ℝ := min (v0 ^ (k + 2) / 2) (1 / (40 * (q : ℝ)))
  have hε_pos : 0 < ε := lt_min (by have := v0_pos; positivity) (by positivity)
  have hε_v : ε ≤ v0 ^ (k + 2) / 2 := min_le_left _ _
  have hε_q : 4 * (q : ℝ) * ε ≤ 1 / 10 := by
    have h1 : ε ≤ 1 / (40 * (q : ℝ)) := min_le_right _ _
    have h2 : 4 * (q : ℝ) * ε ≤ 4 * (q : ℝ) * (1 / (40 * (q : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 4 * (q : ℝ) * (1 / (40 * (q : ℝ))) = 1 / 10 := by field_simp [(by linarith : (q : ℝ) ≠ 0)]; ring
    linarith
  let T₀ : ℕ := ⌈10 * K_B + 100 * C_S ^ 2 + 100⌉₊ + 1
  refine ⟨ε, T₀, hε_pos, fun T hT P hP => ?_⟩
  by_contra hcard
  have hge : q.toNat ≤ P.card := by omega
  obtain ⟨P', hP'sub, hP'card⟩ := Finset.exists_subset_card_eq hge
  have hP' : ∀ i ∈ P', U i ∧ T < i ∧ (j i : ℝ) ≤ ε * (T : ℝ) := fun i hi => hP i (hP'sub hi)
  let N : ℕ := max (T + 1) (max ((Icc 1 (T + 1)).sup invJ + 1) (P'.sup id + 1))
  have hP'U : P' ⊆ (range N).filter U := by
    intro i hi
    have hsup : i ≤ P'.sup id := le_sup (f := id) hi
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [N]; omega), (hP' i hi).1⟩
  let Q := ((range N).filter U) \ P'
  let CAQ (t : ℝ) : ℝ := ∑ i ∈ Q, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))
  let CBQ (t : ℝ) : ℝ := ∑ i ∈ Q, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))
  have hCAQ_nn (t : ℝ) : 0 ≤ CAQ t := sum_nonneg (fun _ _ => tri_nonneg _ _)
  have hCBQ_nn (t : ℝ) : 0 ≤ CBQ t := sum_nonneg (fun _ _ => tri_nonneg _ _)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 1 ≤ T := by dsimp [T₀] at hT; omega
    exact_mod_cast this
  have hstep_m (m : ℕ) (hm : m ≤ k) :
      let tm : ℝ := v0 ^ m * (T : ℝ)
      2 * CBQ tm - CBQ (v0 * tm) ≤
        -(s2 / 2) * tm + 4 * (q : ℝ) * ε * (T : ℝ) + C_S * Real.sqrt ((T : ℝ) + 1) := by
    intro tm
    have htm_nn : 0 ≤ tm := mul_nonneg (pow_nonneg v0_pos.le m) hT_pos.le
    have hvpow_le : v0 ^ m ≤ 1 := pow_le_one₀ v0_pos.le v0_lt_one.le
    have htm_le : tm ≤ (T : ℝ) := by dsimp [tm]; nlinarith [hvpow_le, hT_pos]
    have hfl_le : ⌊tm⌋₊ ≤ T := by
      have : ⌊tm⌋₊ ≤ ⌊(T : ℝ)⌋₊ := Nat.floor_mono htm_le
      rwa [Nat.floor_natCast] at this
    have hN_ok : max (⌊tm⌋₊ + 1) ((Icc 1 (⌊tm⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hsup : (Icc 1 (⌊tm⌋₊ + 1)).sup invJ ≤ (Icc 1 (T + 1)).sup invJ :=
        Finset.sup_mono (Icc_subset_Icc_right (by omega))
      dsimp [N]; omega
    have hSb := (abs_le.mp (hS_bd tm htm_nn N hN_ok).2.2).2
    have hsplit_sum (g : ℕ → ℝ) :
        ∑ i ∈ (range N).filter U, g i = (∑ i ∈ Q, g i) + ∑ i ∈ P', g i :=
      (Finset.sum_sdiff hP'U).symm
    have hS_P' : ∀ i ∈ P',
        tri (v0 * tm - (i : ℝ)) (u0 * tm - (j i : ℝ)) +
        tri (v0 * (u0 * tm) - (i : ℝ)) (u0 * (u0 * tm) - (j i : ℝ)) +
        2 * tri (u0 * tm - (i : ℝ)) (v0 * tm - 2 * (j i : ℝ)) -
        tri (u0 * (v0 * tm) - (i : ℝ)) (v0 * (v0 * tm) - 2 * (j i : ℝ)) ≥
        s2 * tm - 4 * ε * (T : ℝ) := by
      intro i hi
      obtain ⟨_, hiT, hji⟩ := hP' i hi
      have hiR : (T : ℝ) < (i : ℝ) := by exact_mod_cast hiT
      have hj_nn : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg _
      have hv_mono : v0 ^ (k + 2) ≤ v0 ^ (m + 2) :=
        pow_le_pow_of_le_one v0_pos.le v0_lt_one.le (by omega)
      have hj_v2 : 2 * (j i : ℝ) ≤ v0 ^ 2 * tm := by
        have h1 : 2 * (j i : ℝ) ≤ v0 ^ (k + 2) * (T : ℝ) := by nlinarith only [hji, hε_v, hT_pos]
        have h2 : v0 ^ (m + 2) * (T : ℝ) = v0 ^ 2 * tm := by dsimp [tm]; ring
        nlinarith only [h1, h2, hv_mono, hT_pos]
      have hj_u2 : (j i : ℝ) ≤ u0 ^ 2 * tm := by
        have hsq : v0 ^ 2 = 2 * u0 ^ 2 := by rw [v0_sq_eq, u0_sq_eq]; ring
        rw [hsq] at hj_v2; linarith only [hj_v2]
      have hj_v : 2 * (j i : ℝ) ≤ v0 * tm := by
        have hv2 : v0 ^ 2 ≤ v0 := by nlinarith only [v0_pos, v0_lt_one]
        nlinarith only [hj_v2, hv2, htm_nn]
      have hj_u : (j i : ℝ) ≤ u0 * tm := by
        have hu2 : u0 ^ 2 ≤ u0 := by nlinarith only [u0_pos, u0_lt_one]
        nlinarith only [hj_u2, hu2, htm_nn]
      have hv_tm : v0 * tm ≤ tm := by nlinarith only [v0_lt_one, htm_nn]
      have hu_tm : u0 * tm ≤ tm := by nlinarith only [u0_lt_one, htm_nn]
      have hvu_tm : v0 * (u0 * tm) ≤ tm :=
        (mul_le_of_le_one_left (mul_nonneg u0_pos.le htm_nn) v0_lt_one.le).trans hu_tm
      have huv_tm : u0 * (v0 * tm) ≤ tm :=
        (mul_le_of_le_one_left (mul_nonneg v0_pos.le htm_nn) u0_lt_one.le).trans hv_tm
      have ht1 : tri (v0 * tm - (i : ℝ)) (u0 * tm - (j i : ℝ)) = u0 * tm - (j i : ℝ) :=
        tri_future_exact (by linarith only [hv_tm, htm_le, hiR]) (by linarith only [hj_u])
          (by have : v0 * tm + u0 * tm = tm := by linear_combination tm * u0_add_v0
              linarith only [this, htm_le, hiR, hj_nn])
      have ht2 : tri (v0 * (u0 * tm) - (i : ℝ)) (u0 * (u0 * tm) - (j i : ℝ)) = u0 ^ 2 * tm - (j i : ℝ) := by
        have hu2eq : u0 * (u0 * tm) = u0 ^ 2 * tm := by ring
        have h : tri (v0 * (u0 * tm) - (i : ℝ)) (u0 * (u0 * tm) - (j i : ℝ)) = u0 * (u0 * tm) - (j i : ℝ) :=
          tri_future_exact (by linarith only [hvu_tm, htm_le, hiR]) (by linarith only [hu2eq, hj_u2])
            (by have : v0 * (u0 * tm) + u0 * (u0 * tm) = u0 * tm := by linear_combination (u0 * tm) * u0_add_v0
                linarith only [this, hu_tm, htm_le, hiR, hj_nn])
        linarith only [h, hu2eq]
      have ht3 : tri (u0 * tm - (i : ℝ)) (v0 * tm - 2 * (j i : ℝ)) = v0 * tm - 2 * (j i : ℝ) :=
        tri_future_exact (by linarith only [hu_tm, htm_le, hiR]) (by linarith only [hj_v])
          (by have : u0 * tm + v0 * tm = tm := by linear_combination tm * u0_add_v0
              linarith only [this, htm_le, hiR, hj_nn])
      have ht4 : tri (u0 * (v0 * tm) - (i : ℝ)) (v0 * (v0 * tm) - 2 * (j i : ℝ)) = v0 ^ 2 * tm - 2 * (j i : ℝ) := by
        have hv2eq : v0 * (v0 * tm) = v0 ^ 2 * tm := by ring
        have h : tri (u0 * (v0 * tm) - (i : ℝ)) (v0 * (v0 * tm) - 2 * (j i : ℝ)) = v0 * (v0 * tm) - 2 * (j i : ℝ) :=
          tri_future_exact (by linarith only [huv_tm, htm_le, hiR]) (by linarith only [hv2eq, hj_v2])
            (by have : u0 * (v0 * tm) + v0 * (v0 * tm) = v0 * tm := by linear_combination (v0 * tm) * u0_add_v0
                linarith only [this, hv_tm, htm_le, hiR, hj_nn])
        linarith only [h, hv2eq]
      rw [ht1, ht2, ht3, ht4]
      have hcomb : (u0 * tm - (j i : ℝ)) + (u0 ^ 2 * tm - (j i : ℝ)) +
          2 * (v0 * tm - 2 * (j i : ℝ)) - (v0 ^ 2 * tm - 2 * (j i : ℝ)) =
          s2 * tm - 4 * (j i : ℝ) := by
        linear_combination tm * future_coeff_eq
      linarith only [hcomb, hji]
    have hsum_P' : (q : ℝ) * s2 * tm - 4 * (q : ℝ) * ε * (T : ℝ) ≤
        (∑ i ∈ P', tri (v0 * tm - (i : ℝ)) (u0 * tm - (j i : ℝ))) +
        (∑ i ∈ P', tri (v0 * (u0 * tm) - (i : ℝ)) (u0 * (u0 * tm) - (j i : ℝ))) +
        2 * (∑ i ∈ P', tri (u0 * tm - (i : ℝ)) (v0 * tm - 2 * (j i : ℝ))) -
        (∑ i ∈ P', tri (u0 * (v0 * tm) - (i : ℝ)) (v0 * (v0 * tm) - 2 * (j i : ℝ))) := by
      have hq_cast : (P'.card : ℝ) = (q : ℝ) := by
        rw [hP'card]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ q)
      have hrew : (∑ i ∈ P', tri (v0 * tm - (i : ℝ)) (u0 * tm - (j i : ℝ))) +
          (∑ i ∈ P', tri (v0 * (u0 * tm) - (i : ℝ)) (u0 * (u0 * tm) - (j i : ℝ))) +
          2 * (∑ i ∈ P', tri (u0 * tm - (i : ℝ)) (v0 * tm - 2 * (j i : ℝ))) -
          (∑ i ∈ P', tri (u0 * (v0 * tm) - (i : ℝ)) (v0 * (v0 * tm) - 2 * (j i : ℝ))) =
          ∑ i ∈ P', (tri (v0 * tm - (i : ℝ)) (u0 * tm - (j i : ℝ)) +
            tri (v0 * (u0 * tm) - (i : ℝ)) (u0 * (u0 * tm) - (j i : ℝ)) +
            2 * tri (u0 * tm - (i : ℝ)) (v0 * tm - 2 * (j i : ℝ)) -
            tri (u0 * (v0 * tm) - (i : ℝ)) (v0 * (v0 * tm) - 2 * (j i : ℝ))) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      rw [hrew]
      calc (q : ℝ) * s2 * tm - 4 * (q : ℝ) * ε * (T : ℝ)
          = (P'.card : ℝ) * (s2 * tm - 4 * ε * (T : ℝ)) := by rw [hq_cast]; ring
        _ = ∑ _i ∈ P', (s2 * tm - 4 * ε * (T : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum (fun i hi => hS_P' i hi)
    rw [hsplit_sum, hsplit_sum, hsplit_sum, hsplit_sum] at hSb
    have hsq_le : Real.sqrt (tm + 1) ≤ Real.sqrt ((T : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have h1 := hCAQ_nn tm; have h2 := hCAQ_nn (u0 * tm)
    change 2 * CBQ tm - CBQ (v0 * tm) ≤ _
    dsimp [CAQ, CBQ] at h1 h2 ⊢
    nlinarith only [hSb, hsum_P', h1, h2, hsq_le, hCS_nn]
  let f (m : ℕ) : ℝ := CBQ (v0 ^ m * (T : ℝ))
  let A : ℝ := (s2 / 4) * (T : ℝ)
  let B : ℝ := 2 * (q : ℝ) * ε * (T : ℝ) + (C_S / 2) * Real.sqrt ((T : ℝ) + 1)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hf0 : f 0 ≤ (1 / 2) * f 1 - A + B := by
    have h0 := hstep_m 0 (Nat.zero_le k)
    dsimp [f, A, B]
    simp only [pow_zero, one_mul, pow_one] at h0 ⊢
    linarith
  have hfm : ∀ m, 1 ≤ m → m < k → f m ≤ (1 / 2) * f (m + 1) + B := by
    intro m _ hmk
    have hm := hstep_m m hmk.le
    have hpow : v0 * (v0 ^ m * (T : ℝ)) = v0 ^ (m + 1) * (T : ℝ) := by rw [pow_succ']; ring
    have htm_nn : 0 ≤ v0 ^ m * (T : ℝ) := mul_nonneg (pow_nonneg v0_pos.le m) hT_pos.le
    dsimp [f, B]
    dsimp only at hm
    rw [hpow] at hm
    nlinarith only [hm, s2_pos, htm_nn]
  have hiter := pending_iter f A B hB_nn k hk1 hf0 hfm
  have hfk_le : f k ≤ K_B * (v0 ^ k * (T : ℝ) + 1) := by
    have htk_nn : 0 ≤ v0 ^ k * (T : ℝ) := mul_nonneg (pow_nonneg v0_pos.le k) hT_pos.le
    have htk_le : v0 ^ k * (T : ℝ) ≤ (T : ℝ) := by
      have : v0 ^ k ≤ 1 := pow_le_one₀ v0_pos.le v0_lt_one.le
      nlinarith [hT_pos]
    have hfl_le : ⌊v0 ^ k * (T : ℝ)⌋₊ ≤ T := by
      have : ⌊v0 ^ k * (T : ℝ)⌋₊ ≤ ⌊(T : ℝ)⌋₊ := Nat.floor_mono htk_le
      rwa [Nat.floor_natCast] at this
    have hN_ok : max (⌊v0 ^ k * (T : ℝ)⌋₊ + 1) ((Icc 1 (⌊v0 ^ k * (T : ℝ)⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hsup : (Icc 1 (⌊v0 ^ k * (T : ℝ)⌋₊ + 1)).sup invJ ≤ (Icc 1 (T + 1)).sup invJ :=
        Finset.sup_mono (Icc_subset_Icc_right (by omega))
      dsimp [N]; omega
    have hCB_k := (hS_bd (v0 ^ k * (T : ℝ)) htk_nn N hN_ok).2.1
    have hsub_le : f k ≤ ∑ i ∈ (range N).filter U,
        tri (u0 * (v0 ^ k * (T : ℝ)) - (i : ℝ)) (v0 * (v0 ^ k * (T : ℝ)) - 2 * (j i : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => tri_nonneg _ _)
    exact hsub_le.trans hCB_k
  have hpow2_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hterm_k : (1 / 2 : ℝ) ^ k * f k ≤ (1 / 10) * (T : ℝ) + K_B := by
    have h1 : (1 / 2 : ℝ) ^ k * f k ≤ (1 / 2 : ℝ) ^ k * (K_B * (v0 ^ k * (T : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hfk_le (by positivity)
    have h2 : (1 / 2 : ℝ) ^ k * (K_B * (v0 ^ k * (T : ℝ) + 1)) =
        ((v0 / 2) ^ k * K_B) * (T : ℝ) + (1 / 2 : ℝ) ^ k * K_B := by
      have : (v0 / 2) ^ k = (1 / 2 : ℝ) ^ k * v0 ^ k := by rw [← mul_pow]; congr 1; ring
      rw [this]; ring
    nlinarith only [h1, h2, hk_pow, hpow2_le, hKB_nn, hT_pos]
  have h2B : (2 - (1 / 2 : ℝ) ^ (k - 1)) * B ≤ 2 * B := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - 1) := by positivity
    nlinarith only [this, hB_nn]
  have hf0_nn : 0 ≤ f 0 := hCBQ_nn _
  have hamgm : C_S * Real.sqrt ((T : ℝ) + 1) ≤ 10 * C_S ^ 2 + ((T : ℝ) + 1) / 40 := by
    have hsq : 0 ≤ (10 * C_S - Real.sqrt ((T : ℝ) + 1) / 2) ^ 2 := sq_nonneg _
    have hsq2 : Real.sqrt ((T : ℝ) + 1) ^ 2 = (T : ℝ) + 1 := Real.sq_sqrt (by linarith)
    nlinarith only [hsq, hsq2]
  have hT_big : 10 * K_B + 100 * C_S ^ 2 + 100 < (T : ℝ) := by
    have h1 : 10 * K_B + 100 * C_S ^ 2 + 100 ≤ (⌈10 * K_B + 100 * C_S ^ 2 + 100⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈10 * K_B + 100 * C_S ^ 2 + 100⌉₊ : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  dsimp [A, B] at hiter h2B
  nlinarith only [hf0_nn, hiter, hterm_k, h2B, hε_q, s2_gt, hamgm, hT_big, hT_pos]

/-- Unconditional pending-mark bound under two omitted columns:
at most `q - 1` future marks `i > T` can have left distance `j i ≤ ε * T`. -/
theorem two_omissions_pending_bound {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let j (i : ℕ) := r i + C - (i + J)
    ∃ (q : ℤ) (ε : ℝ) (T₀ : ℕ), 1 ≤ q ∧ 0 < ε ∧
      ∀ T : ℕ, T₀ ≤ T → ∀ P : Finset ℕ,
        (∀ i ∈ P, U i ∧ T < i ∧ (j i : ℝ) ≤ ε * (T : ℝ)) →
        P.card ≤ q.toNat - 1 := by
  intro J C U j
  obtain ⟨q, invJ, K_A, K_B, _K_D, _C_e, C_S, hq, _hinvJ, hKA_nn, hKB_nn, _hKD_nn, _hCe_nn, hCS_nn,
    hS_bd, _, _⟩ := two_omissions_bootstrap r hr c e hlt mc me
  obtain ⟨ε, T₀, hε, hbd⟩ := pending_bound_from_bootstrap U j invJ q hq K_A K_B C_S hKA_nn hKB_nn hCS_nn hS_bd
  exact ⟨q, ε, T₀, hq, hε, hbd⟩

private lemma grid_sum_past_le (x y δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      (tri (v0 * ((m : ℝ) * δ) - x) (u0 * ((m : ℝ) * δ) - y) +
       tri (v0 * (u0 * ((m : ℝ) * δ)) - x) (u0 * (u0 * ((m : ℝ) * δ)) - y) +
       2 * tri (u0 * ((m : ℝ) * δ) - x) (v0 * ((m : ℝ) * δ) - 2 * y)) ≤
      12 * (y - x / s2) ^ 2 + 5 * δ * |y - x / s2| := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  have h1 := grid_sum_tri_le v0 u0 x y δ v0_pos u0_pos hδ M
  have h2 := grid_sum_tri_le (v0 * u0) (u0 ^ 2) x y δ (mul_pos v0_pos u0_pos) (sq_pos_of_pos u0_pos) hδ M
  have h3 := grid_sum_tri_le u0 v0 x (2 * y) δ u0_pos v0_pos hδ M
  have h2_eq : ∑ m ∈ range M, tri (v0 * (u0 * ((m : ℝ) * δ)) - x) (u0 * (u0 * ((m : ℝ) * δ)) - y) =
      ∑ m ∈ range M, tri ((v0 * u0) * ((m : ℝ) * δ) - x) (u0 ^ 2 * ((m : ℝ) * δ) - y) := by
    apply sum_congr rfl; intro m _; congr 1 <;> ring
  have hsplit : δ * ∑ m ∈ range M,
      (tri (v0 * ((m : ℝ) * δ) - x) (u0 * ((m : ℝ) * δ) - y) +
       tri (v0 * (u0 * ((m : ℝ) * δ)) - x) (u0 * (u0 * ((m : ℝ) * δ)) - y) +
       2 * tri (u0 * ((m : ℝ) * δ) - x) (v0 * ((m : ℝ) * δ) - 2 * y)) =
      (δ * ∑ m ∈ range M, tri (v0 * ((m : ℝ) * δ) - x) (u0 * ((m : ℝ) * δ) - y)) +
      (δ * ∑ m ∈ range M, tri ((v0 * u0) * ((m : ℝ) * δ) - x) (u0 ^ 2 * ((m : ℝ) * δ) - y)) +
      2 * (δ * ∑ m ∈ range M, tri (u0 * ((m : ℝ) * δ) - x) (v0 * ((m : ℝ) * δ) - 2 * y)) := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h2_eq]; ring
  rw [hsplit]
  set Δ : ℝ := y - x / s2
  have hd1 : u0 * x - v0 * y = -v0 * Δ := by
    dsimp [Δ]; field_simp [hs]; rw [v0_eq_s2_mul_u0]; nlinarith [s2_sq]
  have hd2 : u0 ^ 2 * x - v0 * u0 * y = -(u0 * v0) * Δ := by
    have : u0 ^ 2 * x - v0 * u0 * y = u0 * (u0 * x - v0 * y) := by ring
    rw [this, hd1]; ring
  have hd3 : v0 * x - u0 * (2 * y) = -(2 * u0) * Δ := by
    have hvx : v0 * x = 2 * u0 * (x / s2) := by
      rw [v0_eq_s2_mul_u0]; field_simp [hs]; linear_combination u0 * x * s2_sq
    dsimp [Δ]; linarith only [hvx]
  have h1' : (u0 * x - v0 * y) ^ 2 / (v0 * u0 * (v0 + u0)) + δ * |u0 * x - v0 * y| / (v0 + u0) ≤
      2 * Δ ^ 2 + δ * |Δ| := by
    have hvu : v0 + u0 = 1 := by linarith [u0_add_v0]
    rw [hd1, hvu, mul_one, div_one, abs_mul, abs_neg, abs_of_pos v0_pos]
    have hq : (-v0 * Δ) ^ 2 / (v0 * u0) = s2 * Δ ^ 2 := by
      have hv0 : v0 ≠ 0 := v0_pos.ne'; have hu0 : u0 ≠ 0 := u0_pos.ne'
      rw [v0_eq_s2_mul_u0]; field_simp [hv0, hu0]
    rw [hq]
    have ha : s2 * Δ ^ 2 ≤ 2 * Δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (sq_nonneg Δ)
    have hb : δ * (v0 * |Δ|) ≤ δ * |Δ| :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg Δ) v0_lt_one.le) hδ.le
    linarith only [ha, hb]
  have h2' : (u0 ^ 2 * x - v0 * u0 * y) ^ 2 / (v0 * u0 * u0 ^ 2 * (v0 * u0 + u0 ^ 2)) +
      δ * |u0 ^ 2 * x - v0 * u0 * y| / (v0 * u0 + u0 ^ 2) ≤ 4 * Δ ^ 2 + δ * |Δ| := by
    have hsum : v0 * u0 + u0 ^ 2 = u0 := by linear_combination u0 * u0_add_v0
    rw [hd2, hsum, abs_mul, abs_neg, abs_of_pos (mul_pos u0_pos v0_pos)]
    have hq : (-(u0 * v0) * Δ) ^ 2 / (v0 * u0 * u0 ^ 2 * u0) = (2 + s2) * Δ ^ 2 := by
      have hv0 : v0 ≠ 0 := v0_pos.ne'; have hu0 : u0 ≠ 0 := u0_pos.ne'
      have hu_inv : v0 / u0 ^ 2 = 2 + s2 := by
        rw [div_eq_iff (sq_pos_of_pos u0_pos).ne', u0_sq_eq]; unfold v0; nlinarith [s2_sq]
      calc (-(u0 * v0) * Δ) ^ 2 / (v0 * u0 * u0 ^ 2 * u0)
          = (v0 / u0 ^ 2) * Δ ^ 2 := by field_simp [hv0, hu0]
        _ = (2 + s2) * Δ ^ 2 := by rw [hu_inv]
    have hl : δ * (u0 * v0 * |Δ|) / u0 = δ * (v0 * |Δ|) := by field_simp [u0_pos.ne']
    rw [hq, hl]
    have ha : (2 + s2) * Δ ^ 2 ≤ 4 * Δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (sq_nonneg Δ)
    have hb : δ * (v0 * |Δ|) ≤ δ * |Δ| :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg Δ) v0_lt_one.le) hδ.le
    linarith only [ha, hb]
  have h3' : (v0 * x - u0 * (2 * y)) ^ 2 / (u0 * v0 * (u0 + v0)) +
      δ * |v0 * x - u0 * (2 * y)| / (u0 + v0) ≤ 3 * Δ ^ 2 + (3 / 2) * δ * |Δ| := by
    rw [hd3, u0_add_v0, mul_one, div_one, abs_mul, abs_neg, abs_of_pos (by linarith [u0_pos] : 0 < 2 * u0)]
    have hq : (-(2 * u0) * Δ) ^ 2 / (u0 * v0) = (2 * s2) * Δ ^ 2 := by
      have hv0 : v0 ≠ 0 := v0_pos.ne'; have hu0 : u0 ≠ 0 := u0_pos.ne'
      rw [v0_eq_s2_mul_u0]; field_simp [hv0, hu0, hs]; nlinarith [s2_sq]
    have hu_lt : 2 * u0 ≤ 3 / 2 := by unfold u0; linarith [s2_lt]
    rw [hq]
    have ha : (2 * s2) * Δ ^ 2 ≤ 3 * Δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (sq_nonneg Δ)
    have hb : δ * (2 * u0 * |Δ|) ≤ (3 / 2) * δ * |Δ| := by
      have h' : 2 * u0 * |Δ| ≤ (3 / 2) * |Δ| := mul_le_mul_of_nonneg_right hu_lt (abs_nonneg Δ)
      have h'' := mul_le_mul_of_nonneg_left h' hδ.le
      linarith only [h'']
    linarith only [ha, hb]
  linarith only [h1, h2, h3, h1', h2', h3']

/-- Unconditional macroscopic `L²` lower bound under two omitted columns:
`∑_{i < T, U i} (j i - i / √2)² ≥ c₀ * T²` for all sufficiently large `T`. -/
theorem two_omissions_l2_lower {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let j (i : ℕ) := r i + C - (i + J)
    ∃ (c₀ : ℝ) (T₀ : ℕ), 0 < c₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      c₀ * (T : ℝ) ^ 2 ≤ ∑ i ∈ (range T).filter U, ((j i : ℝ) - (i : ℝ) / Real.sqrt 2) ^ 2 := by
  intro J C U j
  obtain ⟨q, invJ, K_A, K_B, _K_D, _C_e, C_S, hq, _hinvJ, hKA_nn, hKB_nn, _hKD_nn, _hCe_nn, hCS_nn,
    hS_bd, _, _⟩ := two_omissions_bootstrap r hr c e hlt mc me
  obtain ⟨ε, T₁, hε_pos, hpend⟩ :=
    pending_bound_from_bootstrap U j invJ q hq K_A K_B C_S hKA_nn hKB_nn hCS_nn hS_bd
  let α : ℝ := min (ε / 2) (1 / 2)
  have hα_pos : 0 < α := lt_min (by linarith) (by norm_num)
  have hα_le_half : α ≤ 1 / 2 := min_le_right _ _
  have hα_le_eps : α ≤ ε / 2 := min_le_left _ _
  let c₀ : ℝ := α ^ 2 / 100
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let T₀ : ℕ := max (T₁ + 2) (⌈1000 * C_S ^ 2 / α ^ 2 + 100 / α + 10⌉₊ + 2)
  refine ⟨c₀, T₀, hc₀_pos, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := by dsimp [T₀] at hT; omega
  have hT_sub : T₁ ≤ T - 1 := by dsimp [T₀] at hT; omega
  have hTR : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  let T_win : ℝ := α * (T : ℝ)
  have hTwin_pos : 0 < T_win := mul_pos hα_pos (by linarith)
  have hTwin_le : T_win ≤ (T : ℝ) := by dsimp [T_win]; nlinarith [hα_le_half, hTR]
  let N : ℕ := max (T + 1) ((Icc 1 (T + 1)).sup invJ + 1)
  let Past := (range T).filter U
  let Fut := ((range N).filter U) \ Past
  let FutSmall := Fut.filter (fun i => (j i : ℝ) ≤ u0 * T_win)
  let FutBig := Fut.filter (fun i => ¬ ((j i : ℝ) ≤ u0 * T_win))
  have hPast_sub : Past ⊆ (range N).filter U :=
    filter_subset_filter U (range_mono (by dsimp [N]; omega))
  have hFutSmall_card : FutSmall.card ≤ q.toNat - 1 := by
    apply hpend (T - 1) hT_sub FutSmall
    intro i hi
    obtain ⟨hiF, hji⟩ := mem_filter.mp hi
    obtain ⟨hiU, hiNotP⟩ := mem_sdiff.mp hiF
    have hUi : U i := (mem_filter.mp hiU).2
    have hiGe : T ≤ i := by
      by_contra hlt'
      exact hiNotP (mem_filter.mpr ⟨mem_range.mpr (by omega), hUi⟩)
    refine ⟨hUi, by omega, ?_⟩
    have hTm1 : (T : ℝ) / 2 ≤ ((T - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hu1 : u0 * T_win ≤ T_win := by nlinarith [u0_lt_one, hTwin_pos]
    have htw : T_win ≤ ε * ((T - 1 : ℕ) : ℝ) := by dsimp [T_win]; nlinarith [hα_le_eps, hTm1, hε_pos]
    linarith
  have hpoint (t : ℝ) (ht0 : 0 ≤ t) (htw : t ≤ T_win) :
      (s2 / 2) * t - C_S * Real.sqrt (T_win + 1) ≤
        ∑ i ∈ Past, (tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ)) +
          tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ)) +
          2 * tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) := by
    have htT : t ≤ (T : ℝ) := htw.trans hTwin_le
    have hfl_le : ⌊t⌋₊ ≤ T := by
      have : ⌊t⌋₊ ≤ ⌊(T : ℝ)⌋₊ := Nat.floor_mono htT
      rwa [Nat.floor_natCast] at this
    have hN_ok : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invJ ≤ (Icc 1 (T + 1)).sup invJ :=
        Finset.sup_mono (Icc_subset_Icc_right (by omega))
      dsimp [N]; omega
    have hSlo := (abs_le.mp (hS_bd t ht0 N hN_ok).2.2).1
    let term (i : ℕ) : ℝ :=
      tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ)) +
      tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ)) +
      2 * tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ)) -
      tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))
    have hS_eq : (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
        (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
        2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
        (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) =
        (∑ i ∈ Past, term i) + (∑ i ∈ Fut, term i) := by
      have h1 : (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
          (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
          2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
          (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) =
          ∑ i ∈ (range N).filter U, term i := by
        dsimp [term]; rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      rw [h1, ← Finset.sum_sdiff hPast_sub, add_comm]
    have hFut_split : ∑ i ∈ Fut, term i = (∑ i ∈ FutSmall, term i) + (∑ i ∈ FutBig, term i) :=
      (sum_filter_add_sum_filter_not Fut (fun i => (j i : ℝ) ≤ u0 * T_win) term).symm
    have hBig0 : ∑ i ∈ FutBig, term i = 0 := by
      apply sum_eq_zero; intro i hi
      obtain ⟨hiF, hnot⟩ := mem_filter.mp hi
      have hji : u0 * T_win < (j i : ℝ) := lt_of_not_ge hnot
      obtain ⟨hiU, hiNotP⟩ := mem_sdiff.mp hiF
      have hiGe : T ≤ i := by
        by_contra hlt'
        exact hiNotP (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hiU).2⟩)
      have hiR : t ≤ (i : ℝ) := htT.trans (by exact_mod_cast hiGe)
      have hv2u : v0 ≤ 2 * u0 := by unfold u0 v0; linarith [s2_gt]
      have hut : u0 * t ≤ t := mul_le_of_le_one_left ht0 u0_lt_one.le
      have hvt : v0 * t ≤ t := mul_le_of_le_one_left ht0 v0_lt_one.le
      have hvut : v0 * (u0 * t) ≤ t :=
        (mul_le_of_le_one_left (mul_nonneg u0_pos.le ht0) v0_lt_one.le).trans hut
      have huvt : u0 * (v0 * t) ≤ t :=
        (mul_le_of_le_one_left (mul_nonneg v0_pos.le ht0) u0_lt_one.le).trans hvt
      have hutw : u0 * t ≤ u0 * T_win := mul_le_mul_of_nonneg_left htw u0_pos.le
      have hu2tw : u0 * (u0 * t) ≤ u0 * T_win :=
        (mul_le_of_le_one_left (mul_nonneg u0_pos.le ht0) u0_lt_one.le).trans hutw
      have hvtw : v0 * t ≤ 2 * (u0 * T_win) := by
        have h1 : v0 * t ≤ (2 * u0) * t := mul_le_mul_of_nonneg_right hv2u ht0
        linarith only [h1, hutw]
      have hv2tw : v0 * (v0 * t) ≤ 2 * (u0 * T_win) :=
        (mul_le_of_le_one_left (mul_nonneg v0_pos.le ht0) v0_lt_one.le).trans hvtw
      have ht1 : tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ)) = 0 :=
        tri_future_zero (by linarith only [hvt, hiR]) (by linarith only [hutw, hji])
      have ht2 : tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ)) = 0 :=
        tri_future_zero (by linarith only [hvut, hiR]) (by linarith only [hu2tw, hji])
      have ht3 : tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ)) = 0 :=
        tri_future_zero (by linarith only [hut, hiR]) (by linarith only [hvtw, hji])
      have ht4 : tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ)) = 0 :=
        tri_future_zero (by linarith only [huvt, hiR]) (by linarith only [hv2tw, hji])
      dsimp [term]; rw [ht1, ht2, ht3, ht4]; ring
    have hSmall_le : ∑ i ∈ FutSmall, term i ≤ ((q : ℝ) - 1) * s2 * t := by
      have hterm_le : ∀ i ∈ FutSmall, term i ≤ s2 * t := by
        intro i hi
        obtain ⟨hiF, _⟩ := mem_filter.mp hi
        obtain ⟨hiU, hiNotP⟩ := mem_sdiff.mp hiF
        have hiGe : T ≤ i := by
          by_contra hlt'
          exact hiNotP (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hiU).2⟩)
        have hiR : t ≤ (i : ℝ) := htT.trans (by exact_mod_cast hiGe)
        have hj_nn : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg _
        have hut : u0 * t ≤ t := mul_le_of_le_one_left ht0 u0_lt_one.le
        have hvt : v0 * t ≤ t := mul_le_of_le_one_left ht0 v0_lt_one.le
        have hvut : v0 * (u0 * t) ≤ t :=
          (mul_le_of_le_one_left (mul_nonneg u0_pos.le ht0) v0_lt_one.le).trans hut
        have huvt : u0 * (v0 * t) ≤ t :=
          (mul_le_of_le_one_left (mul_nonneg v0_pos.le ht0) u0_lt_one.le).trans hvt
        have h1 : tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ)) = max 0 (u0 * t - (j i : ℝ)) :=
          tri_of_nonpos_sum (by linarith only [hvt, hiR])
            (by have : v0 * t + u0 * t = t := by linear_combination t * u0_add_v0
                linarith only [this, hiR, hj_nn])
        have h2 : tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ)) = max 0 (u0 ^ 2 * t - (j i : ℝ)) := by
          have heq : u0 * (u0 * t) = u0 ^ 2 * t := by ring
          rw [tri_of_nonpos_sum (by linarith only [hvut, hiR])
            (by have : v0 * (u0 * t) + u0 * (u0 * t) = u0 * t := by linear_combination (u0 * t) * u0_add_v0
                linarith only [this, hut, hiR, hj_nn]), heq]
        have h3 : tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ)) = max 0 (v0 * t - 2 * (j i : ℝ)) :=
          tri_of_nonpos_sum (by linarith only [hut, hiR])
            (by have : u0 * t + v0 * t = t := by linear_combination t * u0_add_v0
                linarith only [this, hiR, hj_nn])
        have h4 : tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ)) = max 0 (v0 ^ 2 * t - 2 * (j i : ℝ)) := by
          have heq : v0 * (v0 * t) = v0 ^ 2 * t := by ring
          rw [tri_of_nonpos_sum (by linarith only [huvt, hiR])
            (by have : u0 * (v0 * t) + v0 * (v0 * t) = v0 * t := by linear_combination (v0 * t) * u0_add_v0
                linarith only [this, hvt, hiR, hj_nn]), heq]
        dsimp [term]; rw [h1, h2, h3, h4]
        exact future_tri_le t (j i : ℝ) ht0 hj_nn
      calc ∑ i ∈ FutSmall, term i
          ≤ ∑ _i ∈ FutSmall, (s2 * t) := sum_le_sum hterm_le
        _ = (FutSmall.card : ℝ) * (s2 * t) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((q : ℝ) - 1) * (s2 * t) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg s2_pos.le ht0)
            have h1 : (FutSmall.card : ℝ) ≤ ((q.toNat - 1 : ℕ) : ℝ) := by exact_mod_cast hFutSmall_card
            have h2 : ((q.toNat - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
              have hq1 : 1 ≤ q.toNat := by omega
              rw [Nat.cast_sub hq1, Nat.cast_one]
              have : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ q)
              linarith
            linarith
        _ = ((q : ℝ) - 1) * s2 * t := by ring
    have hPast_le : ∑ i ∈ Past, term i ≤
        ∑ i ∈ Past, (tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ)) +
          tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ)) +
          2 * tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) := by
      apply sum_le_sum; intro i _; dsimp [term]; linarith [tri_nonneg (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))]
    have hsq_le : Real.sqrt (t + 1) ≤ Real.sqrt (T_win + 1) := Real.sqrt_le_sqrt (by linarith)
    rw [hS_eq, hFut_split, hBig0, add_zero] at hSlo
    nlinarith only [hSlo, hSmall_le, hPast_le, hsq_le, hCS_nn]
  let L2 : ℝ := ∑ i ∈ Past, ((j i : ℝ) - (i : ℝ) / s2) ^ 2
  let L1 : ℝ := ∑ i ∈ Past, |(j i : ℝ) - (i : ℝ) / s2|
  have hL1_nn : 0 ≤ L1 := sum_nonneg (fun _ _ => abs_nonneg _)
  let M : ℕ := max 20 (⌈1000 * (L1 + 1) / T_win⌉₊ + 1)
  have hM20 : 20 ≤ M := le_max_left _ _
  have hMR : (20 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM20
  let δ : ℝ := T_win / (M : ℝ)
  have hδ_pos : 0 < δ := div_pos hTwin_pos (by linarith)
  have hMδ : (M : ℝ) * δ = T_win := mul_div_cancel₀ T_win (by linarith)
  have hδL1 : 5 * δ * L1 ≤ (1 / 100) * T_win ^ 2 := by
    have hM_ge : 1000 * (L1 + 1) / T_win ≤ (M : ℝ) := by
      have h1 : 1000 * (L1 + 1) / T_win ≤ (⌈1000 * (L1 + 1) / T_win⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈1000 * (L1 + 1) / T_win⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 20 _))
      linarith
    have h1 : 1000 * (L1 + 1) ≤ (M : ℝ) * T_win := (div_le_iff₀ hTwin_pos).mp hM_ge
    have h2 : δ * L1 ≤ T_win ^ 2 / 1000 := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < M) (by norm_num)]
      nlinarith only [h1, hTwin_pos, hL1_nn]
    linarith only [h2, sq_nonneg T_win]
  have hLHS_sum : (s2 / 5) * T_win ^ 2 - T_win * C_S * Real.sqrt (T_win + 1) ≤
      δ * ∑ m ∈ range M, ((s2 / 2) * ((m : ℝ) * δ) - C_S * Real.sqrt (T_win + 1)) := by
    have htri_sum : ∑ m ∈ range M, (m : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
      clear hδL1 hM20 hMR hδ_pos hMδ hpoint
      induction M with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    have hrew : δ * ∑ m ∈ range M, ((s2 / 2) * ((m : ℝ) * δ) - C_S * Real.sqrt (T_win + 1)) =
        (s2 / 2) * δ ^ 2 * ((M : ℝ) * ((M : ℝ) - 1) / 2) - (M : ℝ) * δ * C_S * Real.sqrt (T_win + 1) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have hpull : ∑ m ∈ range M, (s2 / 2) * ((m : ℝ) * δ) = (s2 / 2) * δ * ∑ m ∈ range M, (m : ℝ) := by
        rw [mul_sum]; apply sum_congr rfl; intro m _; ring
      rw [hpull, htri_sum]; ring
    rw [hrew, hMδ]
    have hsq_eq : δ ^ 2 * ((M : ℝ) * ((M : ℝ) - 1)) = T_win ^ 2 * (1 - 1 / (M : ℝ)) := by
      have hMne : (M : ℝ) ≠ 0 := by linarith
      dsimp [δ]; field_simp [hMne]
    have h19 : (4 : ℝ) / 5 ≤ 1 - 1 / (M : ℝ) := by
      have : 1 / (M : ℝ) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hMR
      linarith
    have hmain : (s2 / 5) * T_win ^ 2 ≤ (s2 / 2) * δ ^ 2 * ((M : ℝ) * ((M : ℝ) - 1) / 2) := by
      have : (s2 / 2) * δ ^ 2 * ((M : ℝ) * ((M : ℝ) - 1) / 2) = (s2 / 4) * (δ ^ 2 * ((M : ℝ) * ((M : ℝ) - 1))) := by ring
      rw [this, hsq_eq]
      have hmul := mul_le_mul_of_nonneg_left h19 (show 0 ≤ (s2 / 4) * T_win ^ 2 by have := s2_pos; positivity)
      linarith only [hmul]
    linarith
  have hmid : δ * ∑ m ∈ range M, ((s2 / 2) * ((m : ℝ) * δ) - C_S * Real.sqrt (T_win + 1)) ≤
      12 * L2 + 5 * δ * L1 := by
    have hle1 : δ * ∑ m ∈ range M, ((s2 / 2) * ((m : ℝ) * δ) - C_S * Real.sqrt (T_win + 1)) ≤
        δ * ∑ m ∈ range M, ∑ i ∈ Past,
          (tri (v0 * ((m : ℝ) * δ) - (i : ℝ)) (u0 * ((m : ℝ) * δ) - (j i : ℝ)) +
           tri (v0 * (u0 * ((m : ℝ) * δ)) - (i : ℝ)) (u0 * (u0 * ((m : ℝ) * δ)) - (j i : ℝ)) +
           2 * tri (u0 * ((m : ℝ) * δ) - (i : ℝ)) (v0 * ((m : ℝ) * δ) - 2 * (j i : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hδ_pos.le
      apply sum_le_sum; intro m hm
      have hm_lt : (m : ℝ) < (M : ℝ) := by exact_mod_cast mem_range.mp hm
      have ht_le : (m : ℝ) * δ ≤ T_win := by
        rw [← hMδ]; exact mul_le_mul_of_nonneg_right hm_lt.le hδ_pos.le
      exact hpoint ((m : ℝ) * δ) (mul_nonneg (Nat.cast_nonneg m) hδ_pos.le) ht_le
    have hswap : δ * ∑ m ∈ range M, ∑ i ∈ Past,
        (tri (v0 * ((m : ℝ) * δ) - (i : ℝ)) (u0 * ((m : ℝ) * δ) - (j i : ℝ)) +
         tri (v0 * (u0 * ((m : ℝ) * δ)) - (i : ℝ)) (u0 * (u0 * ((m : ℝ) * δ)) - (j i : ℝ)) +
         2 * tri (u0 * ((m : ℝ) * δ) - (i : ℝ)) (v0 * ((m : ℝ) * δ) - 2 * (j i : ℝ))) =
        ∑ i ∈ Past, (δ * ∑ m ∈ range M,
          (tri (v0 * ((m : ℝ) * δ) - (i : ℝ)) (u0 * ((m : ℝ) * δ) - (j i : ℝ)) +
           tri (v0 * (u0 * ((m : ℝ) * δ)) - (i : ℝ)) (u0 * (u0 * ((m : ℝ) * δ)) - (j i : ℝ)) +
           2 * tri (u0 * ((m : ℝ) * δ) - (i : ℝ)) (v0 * ((m : ℝ) * δ) - 2 * (j i : ℝ)))) := by
      rw [sum_comm, mul_sum]
    have hle2 : ∑ i ∈ Past, (δ * ∑ m ∈ range M,
        (tri (v0 * ((m : ℝ) * δ) - (i : ℝ)) (u0 * ((m : ℝ) * δ) - (j i : ℝ)) +
         tri (v0 * (u0 * ((m : ℝ) * δ)) - (i : ℝ)) (u0 * (u0 * ((m : ℝ) * δ)) - (j i : ℝ)) +
         2 * tri (u0 * ((m : ℝ) * δ) - (i : ℝ)) (v0 * ((m : ℝ) * δ) - 2 * (j i : ℝ)))) ≤
        12 * L2 + 5 * δ * L1 := by
      calc _ ≤ ∑ i ∈ Past, (12 * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 + 5 * δ * |(j i : ℝ) - (i : ℝ) / s2|) :=
            sum_le_sum (fun i _ => grid_sum_past_le (i : ℝ) (j i : ℝ) δ hδ_pos M)
        _ = 12 * L2 + 5 * δ * L1 := by
            dsimp [L2, L1]; rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact hle1.trans (hswap ▸ hle2)
  have hCS_sm : C_S * Real.sqrt (T_win + 1) ≤ (s2 / 10) * T_win := by
    have hT_big : 1000 * C_S ^ 2 / α ^ 2 + 100 / α + 10 ≤ (T : ℝ) := by
      have h1 : 1000 * C_S ^ 2 / α ^ 2 + 100 / α + 10 ≤ (⌈1000 * C_S ^ 2 / α ^ 2 + 100 / α + 10⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈1000 * C_S ^ 2 / α ^ 2 + 100 / α + 10⌉₊ : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (le_trans (by omega : ⌈1000 * C_S ^ 2 / α ^ 2 + 100 / α + 10⌉₊ ≤ T₀) hT)
      linarith
    have hTwin_ge1 : 1 ≤ T_win := by
      have : 100 / α ≤ (T : ℝ) := by
        have : 0 ≤ 1000 * C_S ^ 2 / α ^ 2 := by positivity
        linarith
      dsimp [T_win]
      have := (div_le_iff₀ hα_pos).mp this
      linarith
    have hTw_lin : 1000 * C_S ^ 2 ≤ T_win := by
      have h1 : 1000 * C_S ^ 2 / α ^ 2 ≤ (T : ℝ) := by
        have : 0 ≤ 100 / α := by positivity
        linarith
      have h2 : 1000 * C_S ^ 2 ≤ (T : ℝ) * α ^ 2 := (div_le_iff₀ (sq_pos_of_pos hα_pos)).mp h1
      have h3 : (T : ℝ) * α ^ 2 ≤ T_win := by
        have hα2 : α ^ 2 ≤ α := by nlinarith only [hα_pos, hα_le_half]
        have hmul := mul_le_mul_of_nonneg_left hα2 (by linarith : (0 : ℝ) ≤ (T : ℝ))
        dsimp [T_win]; linarith only [hmul]
      linarith only [h2, h3]
    have hsq_bd : (C_S * Real.sqrt (T_win + 1)) ^ 2 ≤ ((s2 / 10) * T_win) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), mul_pow, div_pow, s2_sq]
      have htw2 : T_win + 1 ≤ 2 * T_win := by linarith only [hTwin_ge1]
      have h1 : C_S ^ 2 * (T_win + 1) ≤ (T_win / 1000) * (2 * T_win) := by
        nlinarith only [hTw_lin, htw2, sq_nonneg C_S, hTwin_pos]
      nlinarith only [h1, sq_nonneg T_win]
    have hlhs_nn : 0 ≤ C_S * Real.sqrt (T_win + 1) := mul_nonneg hCS_nn (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ (s2 / 10) * T_win := by have := s2_pos; positivity
    nlinarith only [hsq_bd, hlhs_nn, hrhs_nn, sq_nonneg ((s2 / 10) * T_win - C_S * Real.sqrt (T_win + 1))]
  have h12L2 : (12 / 100) * T_win ^ 2 ≤ 12 * L2 := by
    have hCS_mul : T_win * (C_S * Real.sqrt (T_win + 1)) ≤ T_win * ((s2 / 10) * T_win) :=
      mul_le_mul_of_nonneg_left hCS_sm hTwin_pos.le
    nlinarith only [hLHS_sum, hmid, hδL1, hCS_mul, s2_gt, sq_nonneg T_win]
  have hL2_eq : L2 = ∑ i ∈ (range T).filter U, ((j i : ℝ) - (i : ℝ) / Real.sqrt 2) ^ 2 := rfl
  rw [← hL2_eq]
  dsimp [c₀, T_win] at h12L2 ⊢
  nlinarith only [h12L2]

end Sec_PendingL2

section Sec_L1Helpers

/-- Grid-point count inside a half-open interval `[L, R)`. -/
private lemma grid_card_Ico_le (t0 δ L R : ℝ) (hδ : 0 < δ) (hLR : L ≤ R) (M : ℕ) :
    δ * (((range M).filter (fun m : ℕ => L ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < R)).card : ℝ) ≤
      (R - L) + δ := by
  let P (m : ℕ) : Prop := L ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < R
  let S := (range M).filter P
  change δ * (S.card : ℝ) ≤ (R - L) + δ
  by_cases hne : S.Nonempty
  · let mmin := S.min' hne
    let mmax := S.max' hne
    have hmin_mem : mmin ∈ S := min'_mem S hne
    have hmax_mem : mmax ∈ S := max'_mem S hne
    have hle_mm : mmin ≤ mmax := min'_le S mmax hmax_mem
    have hsub : S ⊆ Icc mmin mmax := fun m hm =>
      mem_Icc.mpr ⟨min'_le S m hm, le_max' S m hm⟩
    have hcle : S.card ≤ mmax - mmin + 1 := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this; omega
    have hmin_p := (mem_filter.mp hmin_mem).2
    have hmax_p := (mem_filter.mp hmax_mem).2
    have hdiff : ((mmax - mmin : ℕ) : ℝ) * δ < R - L := by
      rw [Nat.cast_sub hle_mm]
      linarith [hmin_p.1, hmax_p.2]
    have hcR : (S.card : ℝ) ≤ ((mmax - mmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcle
    have hmul : δ * (S.card : ℝ) ≤ δ * (((mmax - mmin : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hcR hδ.le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, mul_zero]
    linarith

/-- Grid-averaged secant error of a single hinge `max 0 (α * t - z)` against its right-slope. -/
private lemma hinge_secant_grid_le (α z t0 h δ : ℝ) (hα : 0 < α) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(max 0 (α * (t0 + (m : ℝ) * δ + h) - z) - max 0 (α * (t0 + (m : ℝ) * δ) - z)) / h -
        (if z ≤ α * (t0 + (m : ℝ) * δ) then α else 0)| ≤
      α * (h + δ) := by
  let P (m : ℕ) : Prop := z / α - h ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < z / α
  let S := (range M).filter P
  let term (m : ℕ) : ℝ :=
    |(max 0 (α * (t0 + (m : ℝ) * δ + h) - z) - max 0 (α * (t0 + (m : ℝ) * δ) - z)) / h -
      (if z ≤ α * (t0 + (m : ℝ) * δ) then α else 0)|
  have hzero : ∀ m ∈ range M, m ∉ S → term m = 0 := by
    intro m hm hnot
    have hnp : ¬ P m := fun hp => hnot (mem_filter.mpr ⟨hm, hp⟩)
    dsimp [P] at hnp
    set t := t0 + (m : ℝ) * δ
    dsimp [term]
    by_cases hle : z / α ≤ t
    · have h1 : z ≤ α * t := by linarith [(div_le_iff₀ hα).mp hle]
      have h2 : z ≤ α * (t + h) := by nlinarith [hα, hh]
      rw [max_eq_right (sub_nonneg.mpr h2), max_eq_right (sub_nonneg.mpr h1), if_pos h1]
      have hq : (α * (t + h) - z - (α * t - z)) / h = α := by field_simp [hh.ne']; ring
      rw [hq, sub_self, abs_zero]
    · push Not at hle
      have hlo : t < z / α - h := by
        by_contra! hge
        exact hnp ⟨hge, hle⟩
      have h1 : α * t < z := by linarith [(lt_div_iff₀ hα).mp hle]
      have h2 : α * (t + h) < z := by
        have : t + h < z / α := by linarith
        linarith [(lt_div_iff₀ hα).mp this]
      rw [max_eq_left (sub_nonpos.mpr h2.le), max_eq_left (sub_nonpos.mpr h1.le), if_neg (not_le.mpr h1)]
      simp
  have hle_α : ∀ m ∈ S, term m ≤ α := by
    intro m hm
    have hp := (mem_filter.mp hm).2
    set t := t0 + (m : ℝ) * δ
    have h1 : α * t < z := by linarith [(lt_div_iff₀ hα).mp hp.2]
    have h2 : α * (t + h) - z ≤ α * h := by linarith
    dsimp [term]
    rw [max_eq_left (sub_nonpos.mpr h1.le), if_neg (not_le.mpr h1), sub_zero, sub_zero]
    have hnn : 0 ≤ max 0 (α * (t + h) - z) / h := div_nonneg (le_max_left _ _) hh.le
    rw [abs_of_nonneg hnn, div_le_iff₀ hh]
    exact max_le (by positivity) h2
  have hsum_eq : ∑ m ∈ range M, term m = ∑ m ∈ S, term m :=
    (sum_subset (filter_subset P (range M)) hzero).symm
  have hsum_le : ∑ m ∈ S, term m ≤ (S.card : ℝ) * α := by
    calc ∑ m ∈ S, term m
        ≤ ∑ _m ∈ S, α := sum_le_sum hle_α
      _ = (S.card : ℝ) * α := by rw [sum_const, nsmul_eq_mul]
  have hcard := grid_card_Ico_le t0 δ (z / α - h) (z / α) hδ (by linarith) M
  have hsub : z / α - (z / α - h) = h := by ring
  rw [hsub] at hcard
  change δ * ∑ m ∈ range M, term m ≤ α * (h + δ)
  rw [hsum_eq]
  calc δ * ∑ m ∈ S, term m
      ≤ δ * ((S.card : ℝ) * α) := mul_le_mul_of_nonneg_left hsum_le hδ.le
    _ = α * (δ * (S.card : ℝ)) := by ring
    _ ≤ α * (h + δ) := mul_le_mul_of_nonneg_left hcard hα.le

/-- Right-slope of a triangle tent `tri (a * t - x) (b * t - y)`. -/
private noncomputable def triSlope (a b x y t : ℝ) : ℝ :=
  (if x ≤ a * t then a else 0) + (if y ≤ b * t then b else 0) -
    (if x + y ≤ (a + b) * t then a + b else 0)

/-- Indicator of whether a triangle tent `tri (a * t - x) (b * t - y)` is active at `t`. -/
private noncomputable def triActive (a b x y t : ℝ) : ℝ :=
  if (x ≤ a * t ↔ y ≤ b * t) then 0 else 1

private lemma triActive_nonneg (a b x y t : ℝ) : 0 ≤ triActive a b x y t := by
  unfold triActive; split_ifs <;> norm_num

private lemma triActive_le_one (a b x y t : ℝ) : triActive a b x y t ≤ 1 := by
  unfold triActive; split_ifs <;> norm_num

/-- Grid-sum bound for `triActive`. -/
private lemma triActive_grid_le (a b x y t0 δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M, triActive a b x y (t0 + (m : ℝ) * δ) ≤
      |b * x - a * y| / (a * b) + δ := by
  let L := min (x / a) (y / b)
  let R := max (x / a) (y / b)
  have hRL : R - L = |b * x - a * y| / (a * b) := by
    dsimp [L, R]
    rw [max_sub_min_eq_abs, abs_sub_comm]
    have h1 : x / a - y / b = (b * x - a * y) / (a * b) := by field_simp [ha.ne', hb.ne']
    rw [h1, abs_div, abs_of_pos (mul_pos ha hb)]
  let P (m : ℕ) : Prop := L ≤ t0 + (m : ℝ) * δ ∧ t0 + (m : ℝ) * δ < R
  let S := (range M).filter P
  have hle : ∑ m ∈ range M, triActive a b x y (t0 + (m : ℝ) * δ) ≤ (S.card : ℝ) := by
    have hsub : ∑ m ∈ range M, triActive a b x y (t0 + (m : ℝ) * δ) =
        ∑ m ∈ S, triActive a b x y (t0 + (m : ℝ) * δ) := by
      rw [← sum_subset (filter_subset P (range M))]
      intro m hm hnot
      have hnp : ¬ P m := fun hp => hnot (mem_filter.mpr ⟨hm, hp⟩)
      unfold triActive
      rw [if_pos]
      set t := t0 + (m : ℝ) * δ
      dsimp [P] at hnp
      by_contra hne
      have hmem : L ≤ t ∧ t < R := by
        by_cases hx : x ≤ a * t
        · have hy : ¬ (y ≤ b * t) := fun h => hne ⟨fun _ => h, fun _ => hx⟩
          push Not at hy
          have h1 : x / a ≤ t := (div_le_iff₀ ha).mpr (by linarith)
          have h2 : t < y / b := (lt_div_iff₀ hb).mpr (by linarith)
          exact ⟨(min_le_left _ _).trans h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
        · have hy : y ≤ b * t := by
            by_contra hny
            exact hne ⟨fun h => (hx h).elim, fun h => (hny h).elim⟩
          push Not at hx
          have h1 : y / b ≤ t := (div_le_iff₀ hb).mpr (by linarith)
          have h2 : t < x / a := (lt_div_iff₀ ha).mpr (by linarith)
          exact ⟨(min_le_right _ _).trans h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
      exact hnp hmem
    rw [hsub]
    calc ∑ m ∈ S, triActive a b x y (t0 + (m : ℝ) * δ)
        ≤ ∑ _m ∈ S, (1 : ℝ) := sum_le_sum (fun m _ => triActive_le_one _ _ _ _ _)
      _ = (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hcard := grid_card_Ico_le t0 δ L R hδ (min_le_max) M
  rw [hRL] at hcard
  exact (mul_le_mul_of_nonneg_left hle hδ.le).trans hcard

/-- Grid-averaged secant error for a single triangle tent against its right-slope. -/
private lemma tri_secant_wide_grid_le (a b x y t0 h δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope a b x y (t0 + (m : ℝ) * δ)| ≤
      2 * (a + b) * (h + δ) := by
  have hab : 0 < a + b := by linarith
  have h1 := hinge_secant_grid_le a x t0 h δ ha hh hδ M
  have h2 := hinge_secant_grid_le b y t0 h δ hb hh hδ M
  have h3 := hinge_secant_grid_le (a + b) (x + y) t0 h δ hab hh hδ M
  have hpt : ∀ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope a b x y (t0 + (m : ℝ) * δ)| ≤
      |(max 0 (a * (t0 + (m : ℝ) * δ + h) - x) - max 0 (a * (t0 + (m : ℝ) * δ) - x)) / h -
        (if x ≤ a * (t0 + (m : ℝ) * δ) then a else 0)| +
      |(max 0 (b * (t0 + (m : ℝ) * δ + h) - y) - max 0 (b * (t0 + (m : ℝ) * δ) - y)) / h -
        (if y ≤ b * (t0 + (m : ℝ) * δ) then b else 0)| +
      |(max 0 ((a + b) * (t0 + (m : ℝ) * δ + h) - (x + y)) -
        max 0 ((a + b) * (t0 + (m : ℝ) * δ) - (x + y))) / h -
        (if x + y ≤ (a + b) * (t0 + (m : ℝ) * δ) then a + b else 0)| := by
    intro m _
    set t := t0 + (m : ℝ) * δ
    unfold tri triSlope
    have hs1 : (a * (t + h) - x) + (b * (t + h) - y) = (a + b) * (t + h) - (x + y) := by ring
    have hs2 : (a * t - x) + (b * t - y) = (a + b) * t - (x + y) := by ring
    rw [hs1, hs2]
    set d1 := (max 0 (a * (t + h) - x) - max 0 (a * t - x)) / h - (if x ≤ a * t then a else 0)
    set d2 := (max 0 (b * (t + h) - y) - max 0 (b * t - y)) / h - (if y ≤ b * t then b else 0)
    set d3 := (max 0 ((a + b) * (t + h) - (x + y)) - max 0 ((a + b) * t - (x + y))) / h -
      (if x + y ≤ (a + b) * t then a + b else 0)
    have heq : ((max 0 (a * (t + h) - x) + max 0 (b * (t + h) - y) -
        max 0 ((a + b) * (t + h) - (x + y))) -
        (max 0 (a * t - x) + max 0 (b * t - y) - max 0 ((a + b) * t - (x + y)))) / h -
        ((if x ≤ a * t then a else 0) + (if y ≤ b * t then b else 0) -
        (if x + y ≤ (a + b) * t then a + b else 0)) = d1 + d2 - d3 := by
      dsimp [d1, d2, d3]; ring
    rw [heq]
    have ht1 := abs_sub (d1 + d2) d3
    have ht2 := abs_add_le d1 d2
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  linarith

/-- Shifted version of `grid_sum_tri_le` on `t0 + m * δ`. -/
private lemma grid_sum_tri_shift_le (a b x y t0 δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y) ≤
      (b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b) := by
  have h := grid_sum_tri_le a b (x - a * t0) (y - b * t0) δ ha hb hδ M
  have hcancel : b * (x - a * t0) - a * (y - b * t0) = b * x - a * y := by ring
  rw [hcancel] at h
  have hcong : ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y) =
      ∑ m ∈ range M, tri (a * ((m : ℝ) * δ) - (x - a * t0)) (b * ((m : ℝ) * δ) - (y - b * t0)) := by
    apply sum_congr rfl; intro m _; congr 1 <;> ring
  rw [hcong]; exact h

/-- Grid-averaged secant size for a narrow triangle tent (without subtracting a slope). -/
private lemma tri_secant_narrow_grid_le (a b x y t0 h δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h| ≤
      (2 / h) * ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) := by
  have hpt : ∀ m ∈ range M,
      |(tri (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y) -
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) / h| ≤
      (1 / h) * (tri (a * ((t0 + h) + (m : ℝ) * δ) - x) (b * ((t0 + h) + (m : ℝ) * δ) - y) +
        tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)) := by
    intro m _
    have hnn1 := tri_nonneg (a * (t0 + (m : ℝ) * δ + h) - x) (b * (t0 + (m : ℝ) * δ + h) - y)
    have hnn2 := tri_nonneg (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)
    have hrew : t0 + (m : ℝ) * δ + h = (t0 + h) + (m : ℝ) * δ := by ring
    rw [abs_div, abs_of_pos hh, div_eq_mul_inv, mul_comm, one_div]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
    rw [← hrew]
    rw [abs_le]; constructor <;> linarith
  have h1 := grid_sum_tri_shift_le a b x y (t0 + h) δ ha hb hδ M
  have h2 := grid_sum_tri_shift_le a b x y t0 δ ha hb hδ M
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  have hcalc : δ * ((1 / h) * ((∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
        (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
        ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y))) =
      (1 / h) * ((δ * ∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
        (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
        (δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y))) := by
    ring
  rw [hcalc] at hmul
  have hadd : (1 / h) * ((δ * ∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
        (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
        (δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y))) ≤
      (2 / h) * ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) := by
    have hle := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 1 / h)
    calc (1 / h) * ((δ * ∑ m ∈ range M, tri (a * ((t0 + h) + (m : ℝ) * δ) - x)
            (b * ((t0 + h) + (m : ℝ) * δ) - y)) +
            (δ * ∑ m ∈ range M, tri (a * (t0 + (m : ℝ) * δ) - x) (b * (t0 + (m : ℝ) * δ) - y)))
        ≤ (1 / h) * (((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) +
            ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b))) := hle
      _ = (2 / h) * ((b * x - a * y) ^ 2 / (a * b * (a + b)) + δ * |b * x - a * y| / (a + b)) := by ring
  exact hmul.trans hadd

/-- Integer and `√2`-integer parts of `triSlope` when `a = a1 + a2 * √2`, `b = b1 + b2 * √2`. -/
private noncomputable def triSlopeA (a1 b1 : ℤ) (a b x y t : ℝ) : ℤ :=
  (if x ≤ a * t then a1 else 0) + (if y ≤ b * t then b1 else 0) -
    (if x + y ≤ (a + b) * t then a1 + b1 else 0)

private noncomputable def triSlopeB (a2 b2 : ℤ) (a b x y t : ℝ) : ℤ :=
  (if x ≤ a * t then a2 else 0) + (if y ≤ b * t then b2 else 0) -
    (if x + y ≤ (a + b) * t then a2 + b2 else 0)

private lemma triSlope_int_eq (a1 a2 b1 b2 : ℤ) (a b x y t : ℝ)
    (ha : a = (a1 : ℝ) + (a2 : ℝ) * s2) (hb : b = (b1 : ℝ) + (b2 : ℝ) * s2) :
    (triSlopeA a1 b1 a b x y t : ℝ) + (triSlopeB a2 b2 a b x y t : ℝ) * s2 =
      triSlope a b x y t := by
  unfold triSlopeA triSlopeB triSlope
  push_cast
  split_ifs <;> (try simp only [ha, hb]) <;> ring

private lemma abs_tri_ite_le (u v : ℝ) (p q r : Prop) :
    |(if p then u else 0) + (if q then v else 0) - (if r then u + v else 0)| ≤ 2 * (|u| + |v|) := by
  have h1 := abs_add_le u v
  have h2 := abs_nonneg u
  have h3 := abs_nonneg v
  split_ifs
  · rw [sub_self, abs_zero]; linarith
  · rw [sub_zero]; linarith
  · rw [add_zero, show u - (u + v) = -v by ring, abs_neg]; linarith
  · rw [add_zero, sub_zero]; linarith
  · rw [zero_add, show v - (u + v) = -u by ring, abs_neg]; linarith
  · rw [zero_add, sub_zero]; linarith
  · rw [add_zero, zero_sub, abs_neg]; linarith
  · rw [add_zero, sub_self, abs_zero]; linarith

private lemma triSlope_int_abs_le (a1 a2 b1 b2 : ℤ) (a b x y t : ℝ) :
    |(triSlopeA a1 b1 a b x y t : ℝ)| + |(triSlopeB a2 b2 a b x y t : ℝ)| ≤
      2 * (|(a1 : ℝ)| + |(b1 : ℝ)| + |(a2 : ℝ)| + |(b2 : ℝ)|) * triActive a b x y t := by
  unfold triSlopeA triSlopeB triActive
  by_cases heq : (x ≤ a * t ↔ y ≤ b * t)
  · rw [if_pos heq, mul_zero]
    by_cases hx : x ≤ a * t
    · have hy : y ≤ b * t := heq.mp hx
      have hxy : x + y ≤ (a + b) * t := by linarith
      simp only [hx, hy, hxy, ↓reduceIte, sub_self, Int.cast_zero, abs_zero, add_zero]; norm_num
    · have hy : ¬ (y ≤ b * t) := fun h => hx (heq.mpr h)
      have hxy : ¬ (x + y ≤ (a + b) * t) := by push Not at hx hy ⊢; linarith
      simp only [hx, hy, hxy, ↓reduceIte, add_zero, sub_self, Int.cast_zero, abs_zero]; norm_num
  · rw [if_neg heq, mul_one]
    have hA : |(((if x ≤ a * t then a1 else 0) + (if y ≤ b * t then b1 else 0) -
        (if x + y ≤ (a + b) * t then a1 + b1 else 0) : ℤ) : ℝ)| ≤
        2 * (|(a1 : ℝ)| + |(b1 : ℝ)|) := by
      push_cast; exact abs_tri_ite_le (a1 : ℝ) (b1 : ℝ) _ _ _
    have hB : |(((if x ≤ a * t then a2 else 0) + (if y ≤ b * t then b2 else 0) -
        (if x + y ≤ (a + b) * t then a2 + b2 else 0) : ℤ) : ℝ)| ≤
        2 * (|(a2 : ℝ)| + |(b2 : ℝ)|) := by
      push_cast; exact abs_tri_ite_le (a2 : ℝ) (b2 : ℝ) _ _ _
    linarith

/-- Discrete Cauchy-Schwarz for positive averages: `M^2 ≤ (∑ g) * (∑ g⁻¹)`. -/
private lemma cauchy_schwarz_inv {M : ℕ} (g : ℕ → ℝ) (hg : ∀ m ∈ range M, 0 < g m) :
    (M : ℝ) ^ 2 ≤ (∑ m ∈ range M, g m) * (∑ m ∈ range M, (g m)⁻¹) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range M)
    (fun m => Real.sqrt (g m)) (fun m => (Real.sqrt (g m))⁻¹)
  have hlhs : ∑ m ∈ range M, Real.sqrt (g m) * (Real.sqrt (g m))⁻¹ = (M : ℝ) := by
    have h1 : ∀ m ∈ range M, Real.sqrt (g m) * (Real.sqrt (g m))⁻¹ = 1 := fun m hm =>
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hg m hm)).ne'
    rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hr1 : ∑ m ∈ range M, (Real.sqrt (g m)) ^ 2 = ∑ m ∈ range M, g m :=
    sum_congr rfl (fun m hm => Real.sq_sqrt (hg m hm).le)
  have hr2 : ∑ m ∈ range M, ((Real.sqrt (g m))⁻¹) ^ 2 = ∑ m ∈ range M, (g m)⁻¹ :=
    sum_congr rfl (fun m hm => by rw [inv_pow, Real.sq_sqrt (hg m hm).le])
  rw [hlhs, hr1, hr2] at hcs
  exact hcs

private lemma sum_range_pow_two (n : ℕ) :
    ∑ k ∈ range (n + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ, ih, pow_succ, pow_succ]; ring

/-- Geometric sum of powers of 2 up to `Δ`. -/
private lemma dyadic_wide_sum_le (k_lo k_hi : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ Δ), (2 : ℝ) ^ k ≤ 2 * Δ := by
  let S := (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ Δ)
  change ∑ k ∈ S, (2 : ℝ) ^ k ≤ 2 * Δ
  by_cases hne : S.Nonempty
  · let km := S.max' hne
    have hkm_mem : km ∈ S := max'_mem S hne
    have hkm_le : (2 : ℝ) ^ km ≤ Δ := (mem_filter.mp hkm_mem).2
    have hsub : S ⊆ range (km + 1) := fun k hk =>
      mem_range.mpr (Nat.lt_succ_of_le (le_max' S k hk))
    have hle1 : ∑ k ∈ S, (2 : ℝ) ^ k ≤ ∑ k ∈ range (km + 1), (2 : ℝ) ^ k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    rw [sum_range_pow_two km, pow_succ] at hle1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; linarith

/-- Geometric sum of inverse powers of 2 above `k_lo`. -/
private lemma dyadic_inv_sum_le (k_lo k_hi : ℕ) :
    ∑ k ∈ Ico k_lo k_hi, (1 : ℝ) / (2 : ℝ) ^ k ≤ 2 / (2 : ℝ) ^ k_lo := by
  by_cases hle : k_lo ≤ k_hi
  · have hsum_geo (m : ℕ) :
        ∑ j ∈ range m, ((1 : ℝ) / 2) ^ j = 2 - 2 * ((1 : ℝ) / 2) ^ m := by
      induction m with
      | zero => norm_num
      | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
    have hshift : ∑ k ∈ Ico k_lo k_hi, (1 : ℝ) / (2 : ℝ) ^ k =
        (1 / (2 : ℝ) ^ k_lo) * ∑ j ∈ range (k_hi - k_lo), ((1 : ℝ) / 2) ^ j := by
      rw [mul_sum]
      symm
      refine sum_nbij (fun j => k_lo + j) ?_ ?_ ?_ ?_
      · intro j hj; exact mem_Ico.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
      · intro j1 _ j2 _ he; dsimp only at he; omega
      · intro k hk; obtain ⟨h1, h2⟩ := mem_Ico.mp hk
        exact ⟨k - k_lo, mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro j _
        rw [pow_add, one_div_pow]
        field_simp
    rw [hshift, hsum_geo]
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (k_hi - k_lo) := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k_lo := by positivity
    have : 2 - 2 * ((1 : ℝ) / 2) ^ (k_hi - k_lo) ≤ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 / (2 : ℝ) ^ k_lo)
    have h2eq : (1 : ℝ) / (2 : ℝ) ^ k_lo * 2 = 2 / (2 : ℝ) ^ k_lo := by ring
    linarith
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity

/-- Geometric sum of `Δ^2 / 2^k` for `2^k > Δ`. -/
private lemma dyadic_narrow_sum_le (k_lo k_hi : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), Δ ^ 2 / (2 : ℝ) ^ k ≤ 2 * Δ := by
  let S := (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k)
  change ∑ k ∈ S, Δ ^ 2 / (2 : ℝ) ^ k ≤ 2 * Δ
  by_cases hne : S.Nonempty
  · let km := S.min' hne
    have hkm_mem : km ∈ S := min'_mem S hne
    have hkm_gt : Δ < (2 : ℝ) ^ km := (mem_filter.mp hkm_mem).2
    have hsub : S ⊆ Ico km k_hi := fun k hk =>
      mem_Ico.mpr ⟨min'_le S k hk, (mem_Ico.mp (mem_filter.mp hk).1).2⟩
    have hle1 : ∑ k ∈ S, (1 : ℝ) / (2 : ℝ) ^ k ≤ ∑ k ∈ Ico km k_hi, (1 : ℝ) / (2 : ℝ) ^ k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hle2 := hle1.trans (dyadic_inv_sum_le km k_hi)
    have hrew : ∑ k ∈ S, Δ ^ 2 / (2 : ℝ) ^ k = Δ ^ 2 * ∑ k ∈ S, (1 : ℝ) / (2 : ℝ) ^ k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [hrew]
    have hmul : Δ ^ 2 * ∑ k ∈ S, (1 : ℝ) / (2 : ℝ) ^ k ≤ Δ ^ 2 * (2 / (2 : ℝ) ^ km) :=
      mul_le_mul_of_nonneg_left hle2 (sq_nonneg Δ)
    have hfin : Δ ^ 2 * (2 / (2 : ℝ) ^ km) ≤ 2 * Δ := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ km := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith only [hkm_gt, hΔ]
    exact hmul.trans hfin
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; linarith

end Sec_L1Helpers

section Sec_BundledS

/-- Single-mark contribution to `S(t) = CA(t) + CA(u₀ t) + 2 CB(t) - CB(v₀ t)`. -/
private noncomputable def S_term (x y t : ℝ) : ℝ :=
  tri (v0 * t - x) (u0 * t - y) +
  tri (v0 * (u0 * t) - x) (u0 * (u0 * t) - y) +
  2 * tri (u0 * t - x) (v0 * t - 2 * y) -
  tri (u0 * (v0 * t) - x) (v0 * (v0 * t) - 2 * y)

private noncomputable def S_slope (x y t : ℝ) : ℝ :=
  triSlope v0 u0 x y t +
  triSlope (v0 * u0) (u0 ^ 2) x y t +
  2 * triSlope u0 v0 x (2 * y) t -
  triSlope (u0 * v0) (v0 ^ 2) x (2 * y) t

private noncomputable def S_slopeA (x y t : ℝ) : ℤ :=
  triSlopeA 2 (-1) v0 u0 x y t +
  triSlopeA (-4) 3 (v0 * u0) (u0 ^ 2) x y t +
  2 * triSlopeA (-1) 2 u0 v0 x (2 * y) t -
  triSlopeA (-4) 6 (u0 * v0) (v0 ^ 2) x (2 * y) t

private noncomputable def S_slopeB (x y t : ℝ) : ℤ :=
  triSlopeB (-1) 1 v0 u0 x y t +
  triSlopeB 3 (-2) (v0 * u0) (u0 ^ 2) x y t +
  2 * triSlopeB 1 (-1) u0 v0 x (2 * y) t -
  triSlopeB 3 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t

private noncomputable def S_act (x y t : ℝ) : ℝ :=
  triActive v0 u0 x y t +
  triActive (v0 * u0) (u0 ^ 2) x y t +
  triActive u0 v0 x (2 * y) t +
  triActive (u0 * v0) (v0 ^ 2) x (2 * y) t

private lemma S_act_nonneg (x y t : ℝ) : 0 ≤ S_act x y t := by
  unfold S_act
  have h1 := triActive_nonneg v0 u0 x y t
  have h2 := triActive_nonneg (v0 * u0) (u0 ^ 2) x y t
  have h3 := triActive_nonneg u0 v0 x (2 * y) t
  have h4 := triActive_nonneg (u0 * v0) (v0 ^ 2) x (2 * y) t
  linarith

private lemma S_act_le_four (x y t : ℝ) : S_act x y t ≤ 4 := by
  unfold S_act
  have h1 := triActive_le_one v0 u0 x y t
  have h2 := triActive_le_one (v0 * u0) (u0 ^ 2) x y t
  have h3 := triActive_le_one u0 v0 x (2 * y) t
  have h4 := triActive_le_one (u0 * v0) (v0 ^ 2) x (2 * y) t
  linarith

private lemma v0_repr : v0 = ((2 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * s2 := by unfold v0; push_cast; ring
private lemma u0_repr : u0 = ((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * s2 := by unfold u0; push_cast; ring
private lemma v0u0_repr : v0 * u0 = ((-4 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) * s2 := by
  unfold v0 u0; push_cast; nlinarith [s2_sq]
private lemma u0v0_repr : u0 * v0 = ((-4 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) * s2 := by
  rw [mul_comm]; exact v0u0_repr
private lemma u0sq_repr : u0 ^ 2 = ((3 : ℤ) : ℝ) + ((-2 : ℤ) : ℝ) * s2 := by
  rw [u0_sq_eq]; push_cast; ring
private lemma v0sq_repr : v0 ^ 2 = ((6 : ℤ) : ℝ) + ((-4 : ℤ) : ℝ) * s2 := by
  rw [v0_sq_eq]; push_cast; ring

private lemma S_slope_eq_int (x y t : ℝ) :
    (S_slopeA x y t : ℝ) + (S_slopeB x y t : ℝ) * s2 = S_slope x y t := by
  have h1 := triSlope_int_eq 2 (-1) (-1) 1 v0 u0 x y t v0_repr u0_repr
  have h2 := triSlope_int_eq (-4) 3 3 (-2) (v0 * u0) (u0 ^ 2) x y t v0u0_repr u0sq_repr
  have h3 := triSlope_int_eq (-1) 1 2 (-1) u0 v0 x (2 * y) t u0_repr v0_repr
  have h4 := triSlope_int_eq (-4) 3 6 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t u0v0_repr v0sq_repr
  unfold S_slopeA S_slopeB S_slope
  push_cast
  linarith

private lemma S_slope_abs_le (x y t : ℝ) :
    |(S_slopeA x y t : ℝ)| + |(S_slopeB x y t : ℝ)| ≤ 34 * S_act x y t := by
  have h1 := triSlope_int_abs_le 2 (-1) (-1) 1 v0 u0 x y t
  have h2 := triSlope_int_abs_le (-4) 3 3 (-2) (v0 * u0) (u0 ^ 2) x y t
  have h3 := triSlope_int_abs_le (-1) 1 2 (-1) u0 v0 x (2 * y) t
  have h4 := triSlope_int_abs_le (-4) 3 6 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t
  norm_num at h1 h2 h3 h4
  unfold S_slopeA S_slopeB S_act
  push_cast
  set a1 := (triSlopeA 2 (-1) v0 u0 x y t : ℝ)
  set a2 := (triSlopeA (-4) 3 (v0 * u0) (u0 ^ 2) x y t : ℝ)
  set a3 := (triSlopeA (-1) 2 u0 v0 x (2 * y) t : ℝ)
  set a4 := (triSlopeA (-4) 6 (u0 * v0) (v0 ^ 2) x (2 * y) t : ℝ)
  set b1 := (triSlopeB (-1) 1 v0 u0 x y t : ℝ)
  set b2 := (triSlopeB 3 (-2) (v0 * u0) (u0 ^ 2) x y t : ℝ)
  set b3 := (triSlopeB 1 (-1) u0 v0 x (2 * y) t : ℝ)
  set b4 := (triSlopeB 3 (-4) (u0 * v0) (v0 ^ 2) x (2 * y) t : ℝ)
  have hA : |a1 + a2 + 2 * a3 - a4| ≤ |a1| + |a2| + 2 * |a3| + |a4| := by
    have t1 := abs_sub (a1 + a2 + 2 * a3) a4
    have t2 := abs_add_le (a1 + a2) (2 * a3)
    have t3 := abs_add_le a1 a2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  have hB : |b1 + b2 + 2 * b3 - b4| ≤ |b1| + |b2| + 2 * |b3| + |b4| := by
    have t1 := abs_sub (b1 + b2 + 2 * b3) b4
    have t2 := abs_add_le (b1 + b2) (2 * b3)
    have t3 := abs_add_le b1 b2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  have hn1 := triActive_nonneg v0 u0 x y t
  have hn2 := triActive_nonneg (v0 * u0) (u0 ^ 2) x y t
  have hn3 := triActive_nonneg u0 v0 x (2 * y) t
  have hn4 := triActive_nonneg (u0 * v0) (v0 ^ 2) x (2 * y) t
  linarith

private lemma S_act_grid_le (x y t0 δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M, S_act x y (t0 + (m : ℝ) * δ) ≤ 20 * |y - x / s2| + 4 * δ := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  have hv0 : v0 ≠ 0 := v0_pos.ne'
  have hu0 : u0 ≠ 0 := u0_pos.ne'
  have h1 := triActive_grid_le v0 u0 x y t0 δ v0_pos u0_pos hδ M
  have h2 := triActive_grid_le (v0 * u0) (u0 ^ 2) x y t0 δ (mul_pos v0_pos u0_pos) (sq_pos_of_pos u0_pos) hδ M
  have h3 := triActive_grid_le u0 v0 x (2 * y) t0 δ u0_pos v0_pos hδ M
  have h4 := triActive_grid_le (u0 * v0) (v0 ^ 2) x (2 * y) t0 δ (mul_pos u0_pos v0_pos) (sq_pos_of_pos v0_pos) hδ M
  set Δ : ℝ := y - x / s2
  have hd1 : u0 * x - v0 * y = -v0 * Δ := by
    dsimp [Δ]; field_simp [hs]; rw [v0_eq_s2_mul_u0]; nlinarith [s2_sq]
  have hd2 : u0 ^ 2 * x - v0 * u0 * y = -(u0 * v0) * Δ := by
    have : u0 ^ 2 * x - v0 * u0 * y = u0 * (u0 * x - v0 * y) := by ring
    rw [this, hd1]; ring
  have hd3 : v0 * x - u0 * (2 * y) = -(2 * u0) * Δ := by
    have hvx : v0 * x = 2 * u0 * (x / s2) := by
      rw [v0_eq_s2_mul_u0]; field_simp [hs]; rw [s2_sq]; ring
    dsimp [Δ]; linarith only [hvx]
  have hd4 : v0 ^ 2 * x - u0 * v0 * (2 * y) = -(2 * u0 * v0) * Δ := by
    have : v0 ^ 2 * x - u0 * v0 * (2 * y) = v0 * (v0 * x - u0 * (2 * y)) := by ring
    rw [this, hd3]; ring
  have hb1 : |u0 * x - v0 * y| / (v0 * u0) ≤ 3 * |Δ| := by
    rw [hd1, abs_mul, abs_neg, abs_of_pos v0_pos]
    have hq : v0 * |Δ| / (v0 * u0) = (1 / u0) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 1 / u0 = s2 + 1 := by rw [div_eq_iff hu0]; unfold u0; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hb2 : |u0 ^ 2 * x - v0 * u0 * y| / (v0 * u0 * u0 ^ 2) ≤ 6 * |Δ| := by
    rw [hd2, abs_mul, abs_neg, abs_of_pos (mul_pos u0_pos v0_pos)]
    have hq : u0 * v0 * |Δ| / (v0 * u0 * u0 ^ 2) = (1 / u0 ^ 2) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 1 / u0 ^ 2 = 3 + 2 * s2 := by
      rw [div_eq_iff (sq_pos_of_pos u0_pos).ne', u0_sq_eq]; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hb3 : |v0 * x - u0 * (2 * y)| / (u0 * v0) ≤ 4 * |Δ| := by
    rw [hd3, abs_mul, abs_neg, abs_of_pos (by linarith [u0_pos] : 0 < 2 * u0)]
    have hq : 2 * u0 * |Δ| / (u0 * v0) = (2 / v0) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 2 / v0 = 2 + s2 := by rw [div_eq_iff hv0]; unfold v0; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hb4 : |v0 ^ 2 * x - u0 * v0 * (2 * y)| / (u0 * v0 * v0 ^ 2) ≤ 6 * |Δ| := by
    rw [hd4, abs_mul, abs_neg, abs_of_pos (by have := u0_pos; have := v0_pos; positivity)]
    have hq : 2 * u0 * v0 * |Δ| / (u0 * v0 * v0 ^ 2) = (2 / v0 ^ 2) * |Δ| := by field_simp [hv0, hu0]
    have hinv : 2 / v0 ^ 2 = 3 + 2 * s2 := by
      rw [div_eq_iff (sq_pos_of_pos v0_pos).ne', v0_sq_eq]; nlinarith [s2_sq]
    rw [hq, hinv]; exact mul_le_mul_of_nonneg_right (by linarith [s2_lt]) (abs_nonneg Δ)
  have hsplit : δ * ∑ m ∈ range M, S_act x y (t0 + (m : ℝ) * δ) =
      (δ * ∑ m ∈ range M, triActive v0 u0 x y (t0 + (m : ℝ) * δ)) +
      (δ * ∑ m ∈ range M, triActive (v0 * u0) (u0 ^ 2) x y (t0 + (m : ℝ) * δ)) +
      (δ * ∑ m ∈ range M, triActive u0 v0 x (2 * y) (t0 + (m : ℝ) * δ)) +
      (δ * ∑ m ∈ range M, triActive (u0 * v0) (v0 ^ 2) x (2 * y) (t0 + (m : ℝ) * δ)) := by
    unfold S_act; rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]; ring
  rw [hsplit]
  have hΔ_nn : 0 ≤ |Δ| := abs_nonneg Δ
  linarith

private lemma S_secant_wide_grid_le (x y t0 h δ : ℝ) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h -
        S_slope x y (t0 + (m : ℝ) * δ)| ≤
      10 * (h + δ) := by
  have h1 := tri_secant_wide_grid_le v0 u0 x y t0 h δ v0_pos u0_pos hh hδ M
  have h2 := tri_secant_wide_grid_le (v0 * u0) (u0 ^ 2) x y t0 h δ (mul_pos v0_pos u0_pos) (sq_pos_of_pos u0_pos) hh hδ M
  have h3 := tri_secant_wide_grid_le u0 v0 x (2 * y) t0 h δ u0_pos v0_pos hh hδ M
  have h4 := tri_secant_wide_grid_le (u0 * v0) (v0 ^ 2) x (2 * y) t0 h δ (mul_pos u0_pos v0_pos) (sq_pos_of_pos v0_pos) hh hδ M
  have hpt : ∀ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h -
        S_slope x y (t0 + (m : ℝ) * δ)| ≤
      |(tri (v0 * (t0 + (m : ℝ) * δ + h) - x) (u0 * (t0 + (m : ℝ) * δ + h) - y) -
        tri (v0 * (t0 + (m : ℝ) * δ) - x) (u0 * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope v0 u0 x y (t0 + (m : ℝ) * δ)| +
      |(tri ((v0 * u0) * (t0 + (m : ℝ) * δ + h) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ + h) - y) -
        tri ((v0 * u0) * (t0 + (m : ℝ) * δ) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ) - y)) / h -
        triSlope (v0 * u0) (u0 ^ 2) x y (t0 + (m : ℝ) * δ)| +
      2 * |(tri (u0 * (t0 + (m : ℝ) * δ + h) - x) (v0 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri (u0 * (t0 + (m : ℝ) * δ) - x) (v0 * (t0 + (m : ℝ) * δ) - 2 * y)) / h -
        triSlope u0 v0 x (2 * y) (t0 + (m : ℝ) * δ)| +
      |(tri ((u0 * v0) * (t0 + (m : ℝ) * δ + h) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri ((u0 * v0) * (t0 + (m : ℝ) * δ) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ) - 2 * y)) / h -
        triSlope (u0 * v0) (v0 ^ 2) x (2 * y) (t0 + (m : ℝ) * δ)| := by
    intro m _
    set t := t0 + (m : ℝ) * δ
    unfold S_term S_slope
    have r2a : v0 * (u0 * (t + h)) = (v0 * u0) * (t + h) := by ring
    have r2b : u0 * (u0 * (t + h)) = u0 ^ 2 * (t + h) := by ring
    have r2c : v0 * (u0 * t) = (v0 * u0) * t := by ring
    have r2d : u0 * (u0 * t) = u0 ^ 2 * t := by ring
    have r4a : u0 * (v0 * (t + h)) = (u0 * v0) * (t + h) := by ring
    have r4b : v0 * (v0 * (t + h)) = v0 ^ 2 * (t + h) := by ring
    have r4c : u0 * (v0 * t) = (u0 * v0) * t := by ring
    have r4d : v0 * (v0 * t) = v0 ^ 2 * t := by ring
    rw [r2a, r2b, r2c, r2d, r4a, r4b, r4c, r4d]
    set d1 := (tri (v0 * (t + h) - x) (u0 * (t + h) - y) - tri (v0 * t - x) (u0 * t - y)) / h -
      triSlope v0 u0 x y t
    set d2 := (tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) -
      tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y)) / h - triSlope (v0 * u0) (u0 ^ 2) x y t
    set d3 := (tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
      tri (u0 * t - x) (v0 * t - 2 * y)) / h - triSlope u0 v0 x (2 * y) t
    set d4 := (tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y) -
      tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y)) / h - triSlope (u0 * v0) (v0 ^ 2) x (2 * y) t
    have heq : ((tri (v0 * (t + h) - x) (u0 * (t + h) - y) +
        tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) +
        2 * tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
        tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y)) -
        (tri (v0 * t - x) (u0 * t - y) +
        tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y) +
        2 * tri (u0 * t - x) (v0 * t - 2 * y) -
        tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y))) / h -
        (triSlope v0 u0 x y t + triSlope (v0 * u0) (u0 ^ 2) x y t +
        2 * triSlope u0 v0 x (2 * y) t - triSlope (u0 * v0) (v0 ^ 2) x (2 * y) t) =
        d1 + d2 + 2 * d3 - d4 := by
      dsimp [d1, d2, d3, d4]; ring
    rw [heq]
    have t1 := abs_sub (d1 + d2 + 2 * d3) d4
    have t2 := abs_add_le (d1 + d2) (2 * d3)
    have t3 := abs_add_le d1 d2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  have hcoeff : 2 * (v0 + u0) + 2 * (v0 * u0 + u0 ^ 2) + 2 * (2 * (u0 + v0)) + 2 * (u0 * v0 + v0 ^ 2) ≤ 10 := by
    have h1' : v0 + u0 = 1 := by linarith [u0_add_v0]
    have h2' : v0 * u0 + u0 ^ 2 = u0 := by linear_combination u0 * u0_add_v0
    have h4' : u0 * v0 + v0 ^ 2 = v0 := by linear_combination v0 * u0_add_v0
    rw [h1', h2', h4', u0_add_v0]; linarith [u0_add_v0]
  have hhd_nn : 0 ≤ h + δ := by linarith
  have htot : 2 * (v0 + u0) * (h + δ) + 2 * (v0 * u0 + u0 ^ 2) * (h + δ) +
      2 * (2 * (u0 + v0) * (h + δ)) + 2 * (u0 * v0 + v0 ^ 2) * (h + δ) ≤ 10 * (h + δ) := by
    nlinarith only [hcoeff, hhd_nn]
  linarith

private lemma S_narrow_alg_bound (x y δ : ℝ) (hδ : 0 < δ) :
    ((u0 * x - v0 * y) ^ 2 / (v0 * u0 * (v0 + u0)) + δ * |u0 * x - v0 * y| / (v0 + u0) ≤
      2 * (y - x / s2) ^ 2 + δ * |y - x / s2|) ∧
    ((u0 ^ 2 * x - v0 * u0 * y) ^ 2 / (v0 * u0 * u0 ^ 2 * (v0 * u0 + u0 ^ 2)) +
      δ * |u0 ^ 2 * x - v0 * u0 * y| / (v0 * u0 + u0 ^ 2) ≤ 4 * (y - x / s2) ^ 2 + δ * |y - x / s2|) ∧
    ((v0 * x - u0 * (2 * y)) ^ 2 / (u0 * v0 * (u0 + v0)) +
      δ * |v0 * x - u0 * (2 * y)| / (u0 + v0) ≤ 3 * (y - x / s2) ^ 2 + 2 * δ * |y - x / s2|) ∧
    ((v0 ^ 2 * x - u0 * v0 * (2 * y)) ^ 2 / (u0 * v0 * v0 ^ 2 * (u0 * v0 + v0 ^ 2)) +
      δ * |v0 ^ 2 * x - u0 * v0 * (2 * y)| / (u0 * v0 + v0 ^ 2) ≤ 6 * (y - x / s2) ^ 2 + 2 * δ * |y - x / s2|) := by
  have hs : s2 ≠ 0 := s2_pos.ne'
  have hv0 : v0 ≠ 0 := v0_pos.ne'
  have hu0 : u0 ≠ 0 := u0_pos.ne'
  set Δ : ℝ := y - x / s2
  have hd1 : u0 * x - v0 * y = -v0 * Δ := by
    dsimp [Δ]; field_simp [hs]; rw [v0_eq_s2_mul_u0]; nlinarith [s2_sq]
  have hd2 : u0 ^ 2 * x - v0 * u0 * y = -(u0 * v0) * Δ := by
    have : u0 ^ 2 * x - v0 * u0 * y = u0 * (u0 * x - v0 * y) := by ring
    rw [this, hd1]; ring
  have hd3 : v0 * x - u0 * (2 * y) = -(2 * u0) * Δ := by
    have hvx : v0 * x = 2 * u0 * (x / s2) := by
      rw [v0_eq_s2_mul_u0]; field_simp [hs]; rw [s2_sq]; ring
    dsimp [Δ]; linarith only [hvx]
  have hd4 : v0 ^ 2 * x - u0 * v0 * (2 * y) = -(2 * u0 * v0) * Δ := by
    have : v0 ^ 2 * x - u0 * v0 * (2 * y) = v0 * (v0 * x - u0 * (2 * y)) := by ring
    rw [this, hd3]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hvu : v0 + u0 = 1 := by linarith [u0_add_v0]
    rw [hd1, hvu, mul_one, div_one, abs_mul, abs_neg, abs_of_pos v0_pos]
    have hq : (-v0 * Δ) ^ 2 / (v0 * u0) = s2 * Δ ^ 2 := by rw [v0_eq_s2_mul_u0]; field_simp [hv0, hu0]
    rw [hq]
    have ha := mul_le_mul_of_nonneg_right (show s2 ≤ 2 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg Δ) v0_lt_one.le) hδ.le
    linarith only [ha, hb]
  · have hsum : v0 * u0 + u0 ^ 2 = u0 := by linear_combination u0 * u0_add_v0
    rw [hd2, hsum, abs_mul, abs_neg, abs_of_pos (mul_pos u0_pos v0_pos)]
    have hq : (-(u0 * v0) * Δ) ^ 2 / (v0 * u0 * u0 ^ 2 * u0) = (2 + s2) * Δ ^ 2 := by
      have hu_inv : v0 / u0 ^ 2 = 2 + s2 := by
        rw [div_eq_iff (sq_pos_of_pos u0_pos).ne', u0_sq_eq]; unfold v0; nlinarith [s2_sq]
      calc (-(u0 * v0) * Δ) ^ 2 / (v0 * u0 * u0 ^ 2 * u0)
          = (v0 / u0 ^ 2) * Δ ^ 2 := by field_simp [hv0, hu0]
        _ = (2 + s2) * Δ ^ 2 := by rw [hu_inv]
    have hl : δ * (u0 * v0 * |Δ|) / u0 = δ * (v0 * |Δ|) := by field_simp [hu0]
    rw [hq, hl]
    have ha := mul_le_mul_of_nonneg_right (show 2 + s2 ≤ 4 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg Δ) v0_lt_one.le) hδ.le
    linarith only [ha, hb]
  · rw [hd3, u0_add_v0, mul_one, div_one, abs_mul, abs_neg, abs_of_pos (by linarith [u0_pos] : 0 < 2 * u0)]
    have hq : (-(2 * u0) * Δ) ^ 2 / (u0 * v0) = (2 * s2) * Δ ^ 2 := by
      rw [v0_eq_s2_mul_u0]; field_simp [hv0, hu0, hs]; nlinarith [s2_sq]
    rw [hq]
    have ha := mul_le_mul_of_nonneg_right (show 2 * s2 ≤ 3 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb : δ * (2 * u0 * |Δ|) ≤ 2 * δ * |Δ| := by
      have h' := mul_le_mul_of_nonneg_right (show 2 * u0 ≤ 2 by linarith [u0_lt_one]) (abs_nonneg Δ)
      have h'' := mul_le_mul_of_nonneg_left h' hδ.le
      linarith only [h'']
    linarith only [ha, hb]
  · have hsum : u0 * v0 + v0 ^ 2 = v0 := by linear_combination v0 * u0_add_v0
    rw [hd4, hsum, abs_mul, abs_neg, abs_of_pos (by have := u0_pos; have := v0_pos; positivity)]
    have hq : (-(2 * u0 * v0) * Δ) ^ 2 / (u0 * v0 * v0 ^ 2 * v0) = (2 * s2 + 2) * Δ ^ 2 := by
      have hv_inv : 4 * u0 / v0 ^ 2 = 2 * s2 + 2 := by
        rw [div_eq_iff (sq_pos_of_pos v0_pos).ne', v0_sq_eq]; unfold u0; nlinarith [s2_sq]
      calc (-(2 * u0 * v0) * Δ) ^ 2 / (u0 * v0 * v0 ^ 2 * v0)
          = (4 * u0 / v0 ^ 2) * Δ ^ 2 := by field_simp [hv0, hu0]; ring
        _ = (2 * s2 + 2) * Δ ^ 2 := by rw [hv_inv]
    have hl : δ * (2 * u0 * v0 * |Δ|) / v0 = δ * (2 * u0 * |Δ|) := by field_simp [hv0]
    rw [hq, hl]
    have ha := mul_le_mul_of_nonneg_right (show 2 * s2 + 2 ≤ 6 by linarith [s2_lt]) (sq_nonneg Δ)
    have hb : δ * (2 * u0 * |Δ|) ≤ 2 * δ * |Δ| := by
      have h' := mul_le_mul_of_nonneg_right (show 2 * u0 ≤ 2 by linarith [u0_lt_one]) (abs_nonneg Δ)
      have h'' := mul_le_mul_of_nonneg_left h' hδ.le
      linarith only [h'']
    linarith only [ha, hb]

private lemma S_secant_narrow_grid_le (x y t0 h δ : ℝ) (hh : 0 < h) (hδ : 0 < δ) (M : ℕ) :
    δ * ∑ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h| ≤
      (40 / h) * (y - x / s2) ^ 2 + (16 * δ / h) * |y - x / s2| := by
  have h1 := tri_secant_narrow_grid_le v0 u0 x y t0 h δ v0_pos u0_pos hh hδ M
  have h2 := tri_secant_narrow_grid_le (v0 * u0) (u0 ^ 2) x y t0 h δ (mul_pos v0_pos u0_pos) (sq_pos_of_pos u0_pos) hh hδ M
  have h3 := tri_secant_narrow_grid_le u0 v0 x (2 * y) t0 h δ u0_pos v0_pos hh hδ M
  have h4 := tri_secant_narrow_grid_le (u0 * v0) (v0 ^ 2) x (2 * y) t0 h δ (mul_pos u0_pos v0_pos) (sq_pos_of_pos v0_pos) hh hδ M
  have hpt : ∀ m ∈ range M,
      |(S_term x y (t0 + (m : ℝ) * δ + h) - S_term x y (t0 + (m : ℝ) * δ)) / h| ≤
      |(tri (v0 * (t0 + (m : ℝ) * δ + h) - x) (u0 * (t0 + (m : ℝ) * δ + h) - y) -
        tri (v0 * (t0 + (m : ℝ) * δ) - x) (u0 * (t0 + (m : ℝ) * δ) - y)) / h| +
      |(tri ((v0 * u0) * (t0 + (m : ℝ) * δ + h) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ + h) - y) -
        tri ((v0 * u0) * (t0 + (m : ℝ) * δ) - x) (u0 ^ 2 * (t0 + (m : ℝ) * δ) - y)) / h| +
      2 * |(tri (u0 * (t0 + (m : ℝ) * δ + h) - x) (v0 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri (u0 * (t0 + (m : ℝ) * δ) - x) (v0 * (t0 + (m : ℝ) * δ) - 2 * y)) / h| +
      |(tri ((u0 * v0) * (t0 + (m : ℝ) * δ + h) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ + h) - 2 * y) -
        tri ((u0 * v0) * (t0 + (m : ℝ) * δ) - x) (v0 ^ 2 * (t0 + (m : ℝ) * δ) - 2 * y)) / h| := by
    intro m _
    set t := t0 + (m : ℝ) * δ
    unfold S_term
    have r2a : v0 * (u0 * (t + h)) = (v0 * u0) * (t + h) := by ring
    have r2b : u0 * (u0 * (t + h)) = u0 ^ 2 * (t + h) := by ring
    have r2c : v0 * (u0 * t) = (v0 * u0) * t := by ring
    have r2d : u0 * (u0 * t) = u0 ^ 2 * t := by ring
    have r4a : u0 * (v0 * (t + h)) = (u0 * v0) * (t + h) := by ring
    have r4b : v0 * (v0 * (t + h)) = v0 ^ 2 * (t + h) := by ring
    have r4c : u0 * (v0 * t) = (u0 * v0) * t := by ring
    have r4d : v0 * (v0 * t) = v0 ^ 2 * t := by ring
    rw [r2a, r2b, r2c, r2d, r4a, r4b, r4c, r4d]
    set d1 := (tri (v0 * (t + h) - x) (u0 * (t + h) - y) - tri (v0 * t - x) (u0 * t - y)) / h
    set d2 := (tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) -
      tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y)) / h
    set d3 := (tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
      tri (u0 * t - x) (v0 * t - 2 * y)) / h
    set d4 := (tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y) -
      tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y)) / h
    have heq : ((tri (v0 * (t + h) - x) (u0 * (t + h) - y) +
        tri ((v0 * u0) * (t + h) - x) (u0 ^ 2 * (t + h) - y) +
        2 * tri (u0 * (t + h) - x) (v0 * (t + h) - 2 * y) -
        tri ((u0 * v0) * (t + h) - x) (v0 ^ 2 * (t + h) - 2 * y)) -
        (tri (v0 * t - x) (u0 * t - y) +
        tri ((v0 * u0) * t - x) (u0 ^ 2 * t - y) +
        2 * tri (u0 * t - x) (v0 * t - 2 * y) -
        tri ((u0 * v0) * t - x) (v0 ^ 2 * t - 2 * y))) / h = d1 + d2 + 2 * d3 - d4 := by
      dsimp [d1, d2, d3, d4]; ring
    rw [heq]
    have t1 := abs_sub (d1 + d2 + 2 * d3) d4
    have t2 := abs_add_le (d1 + d2) (2 * d3)
    have t3 := abs_add_le d1 d2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  obtain ⟨hb1, hb2, hb3, hb4⟩ := S_narrow_alg_bound x y δ hδ
  set Δ : ℝ := y - x / s2
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
  have h2h : (0 : ℝ) ≤ 2 / h := by positivity
  have hc1 := h1.trans (mul_le_mul_of_nonneg_left hb1 h2h)
  have hc2 := h2.trans (mul_le_mul_of_nonneg_left hb2 h2h)
  have hc3 := h3.trans (mul_le_mul_of_nonneg_left hb3 h2h)
  have hc4 := h4.trans (mul_le_mul_of_nonneg_left hb4 h2h)
  have hcomb : (2 / h) * (2 * Δ ^ 2 + δ * |Δ|) + (2 / h) * (4 * Δ ^ 2 + δ * |Δ|) +
      2 * ((2 / h) * (3 * Δ ^ 2 + 2 * δ * |Δ|)) + (2 / h) * (6 * Δ ^ 2 + 2 * δ * |Δ|) =
      (36 / h) * Δ ^ 2 + (16 * δ / h) * |Δ| := by ring
  have h36 : (36 / h) * Δ ^ 2 ≤ (40 / h) * Δ ^ 2 := by
    have : (36 : ℝ) / h ≤ 40 / h := div_le_div_of_nonneg_right (by norm_num) hh.le
    exact mul_le_mul_of_nonneg_right this (sq_nonneg Δ)
  linarith only [hmul, hc1, hc2, hc3, hc4, hcomb, h36]

end Sec_BundledS

section Sec_L1Log

private lemma dyadic_sum_powers_le (k_lo k_hi : ℕ) :
    ∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k_hi := by
  have hsub : Ico k_lo k_hi ⊆ range k_hi := fun k hk => mem_range.mpr (mem_Ico.mp hk).2
  have hle : ∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k ≤ ∑ k ∈ range k_hi, (2 : ℝ) ^ k :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsum : ∑ k ∈ range k_hi, (2 : ℝ) ^ k = (2 : ℝ) ^ k_hi - 1 := by
    clear hsub hle
    induction k_hi with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  linarith

private lemma norm_bound_from_g (A B q : ℤ) (N_act : ℝ) (hN : 0 ≤ N_act) (hq : 1 ≤ q)
    (hAB : |(A : ℝ)| + |(B : ℝ)| ≤ 34 * N_act) :
    (210 * (N_act + (q : ℝ)))⁻¹ ≤ |((A : ℝ) + (B : ℝ) * s2) - s2 * ((q : ℝ) - 1 / 2)| := by
  have hnorm := norm_sqrt2_half_int A B q
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : 0 < 2 * |2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2| := by
    have hnz : 2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2 ≠ 0 := by
      intro h0
      have h4 : (2 * (A : ℝ)) ^ 2 = 2 * (2 * (B : ℝ) - 2 * (q : ℝ) + 1) ^ 2 := by
        have h5 : 2 * (A : ℝ) = (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2 := sub_eq_zero.mp h0
        rw [h5, mul_pow, s2_sq]; ring
      have h4Z : (2 * A) ^ 2 = 2 * (2 * B - 2 * q + 1) ^ 2 := by exact_mod_cast h4
      have hmod1 : ((2 * A) ^ 2) % 4 = 0 := by
        have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
        omega
      have hmod2 : (2 * (2 * B - 2 * q + 1) ^ 2) % 4 = 2 := by
        have : 2 * (2 * B - 2 * q + 1) ^ 2 = 4 * (2 * (B - q) ^ 2 + 2 * (B - q)) + 2 := by ring
        omega
      omega
    exact mul_pos (by norm_num) (abs_pos.mpr hnz)
  have hden_le : 2 * |2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2| ≤ 210 * (N_act + (q : ℝ)) := by
    have ht1 := abs_sub (2 * (A : ℝ)) ((2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos s2_pos] at ht1
    have ht2 : |2 * (B : ℝ) - 2 * (q : ℝ) + 1| ≤ 2 * |(B : ℝ)| + 2 * (q : ℝ) + 1 := by
      have t1 := abs_add_le (2 * (B : ℝ) - 2 * (q : ℝ)) (1 : ℝ)
      have t2 := abs_sub (2 * (B : ℝ)) (2 * (q : ℝ))
      rw [abs_of_pos zero_lt_one] at t1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by linarith : (0 : ℝ) < q)] at t2
      linarith
    have hs3 : |2 * (B : ℝ) - 2 * (q : ℝ) + 1| * s2 ≤ (2 * |(B : ℝ)| + 2 * (q : ℝ) + 1) * (3 / 2) := by
      have hnn : 0 ≤ 2 * |(B : ℝ)| + 2 * (q : ℝ) + 1 := by positivity
      have h1 := mul_le_mul_of_nonneg_right ht2 s2_pos.le
      have h2 := mul_le_mul_of_nonneg_left s2_lt.le hnn
      linarith
    linarith [abs_nonneg (A : ℝ), abs_nonneg (B : ℝ)]
  have hinv_le : (210 * (N_act + (q : ℝ)))⁻¹ ≤
      (2 * |2 * (A : ℝ) - (2 * (B : ℝ) - 2 * (q : ℝ) + 1) * s2|)⁻¹ :=
    inv_anti₀ hden_pos hden_le
  have hcomm : ((q : ℝ) - 1 / 2) * s2 = s2 * ((q : ℝ) - 1 / 2) := by ring
  rw [one_div, hcomm] at hnorm
  exact hinv_le.trans hnorm

private lemma FutFar_S_term_zero {T i j : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3 * (T : ℝ)) (hi : 10 * T ≤ i) (hj : 2 * (T : ℝ) < (j : ℝ)) :
    S_term (i : ℝ) (j : ℝ) t = 0 := by
  have hiR : 10 * (T : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hut : u0 * t ≤ t := mul_le_of_le_one_left ht0 u0_lt_one.le
  have hvt : v0 * t ≤ t := mul_le_of_le_one_left ht0 v0_lt_one.le
  have hvut : v0 * (u0 * t) ≤ t := (mul_le_of_le_one_left (mul_nonneg u0_pos.le ht0) v0_lt_one.le).trans hut
  have huvt : u0 * (v0 * t) ≤ t := (mul_le_of_le_one_left (mul_nonneg v0_pos.le ht0) u0_lt_one.le).trans hvt
  have hu3 : u0 * t ≤ 2 * (T : ℝ) := by
    have hu_half : u0 ≤ 1 / 2 := by unfold u0; linarith [s2_lt]
    have h1 : u0 * t ≤ (1 / 2) * t := mul_le_mul_of_nonneg_right hu_half ht0
    linarith only [h1, ht3, hT_nn]
  have hu23 : u0 * (u0 * t) ≤ 2 * (T : ℝ) :=
    (mul_le_of_le_one_left (mul_nonneg u0_pos.le ht0) u0_lt_one.le).trans hu3
  have hv3 : v0 * t ≤ 4 * (T : ℝ) := by linarith only [hvt, ht3, hT_nn]
  have hv23 : v0 * (v0 * t) ≤ 4 * (T : ℝ) :=
    (mul_le_of_le_one_left (mul_nonneg v0_pos.le ht0) v0_lt_one.le).trans hv3
  have ht1 : tri (v0 * t - (i : ℝ)) (u0 * t - (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [hvt, ht3, hiR, hT_nn]) (by linarith only [hu3, hj])
  have ht2 : tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [hvut, ht3, hiR, hT_nn]) (by linarith only [hu23, hj])
  have ht3' : tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [hut, ht3, hiR, hT_nn]) (by linarith only [hv3, hj])
  have ht4 : tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j : ℝ)) = 0 :=
    tri_future_zero (by linarith only [huvt, ht3, hiR, hT_nn]) (by linarith only [hv23, hj])
  unfold S_term; rw [ht1, ht2, ht3', ht4]; ring

private lemma dyadic_k_step_bound (Past10 FutAct : Finset ℕ) (hDisj : Disjoint Past10 FutAct)
    (j : ℕ → ℕ) (q : ℤ) (hq : 1 ≤ q) (C_S T_R δ h : ℝ)
    (hT_pos : 0 < T_R) (hδ_pos : 0 < δ) (hh_pos : 0 < h) (hh_le_T : h ≤ T_R)
    (M : ℕ) (hMδ : (M : ℝ) * δ = T_R)
    (hS_approx : ∀ t : ℝ, 0 ≤ t → t ≤ 3 * T_R →
      |(∑ i ∈ Past10 ∪ FutAct, S_term (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2) * t| ≤
        C_S * Real.sqrt (3 * T_R + 1)) :
    δ * ∑ m ∈ range M,
      (210 * ((∑ i ∈ Past10 ∪ FutAct, S_act (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) + (q : ℝ)))⁻¹ ≤
      T_R * (2 * C_S * Real.sqrt (3 * T_R + 1) / h) +
      (FutAct.card : ℝ) * (10 * (h + δ)) +
      (∑ _i ∈ Past10.filter (fun i => h ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * (h + δ)) +
      (∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < h),
        ((40 / h) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
         (16 * δ / h) * |(j i : ℝ) - (i : ℝ) / s2|)) := by
  let Act := Past10 ∪ FutAct
  let PastW := Past10.filter (fun i => h ≤ |(j i : ℝ) - (i : ℝ) / s2|)
  let PastN := Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < h)
  let Wide := FutAct ∪ PastW
  have hDisjW : Disjoint FutAct PastW := hDisj.symm.mono_right (filter_subset _ _)
  have hDisjWN : Disjoint Wide PastN := by
    rw [disjoint_union_left]
    exact ⟨hDisj.symm.mono_right (filter_subset _ _),
           disjoint_filter.mpr (fun _ _ h1 h2 => not_lt.mpr h1 h2)⟩
  have hAct_eq : Act = Wide ∪ PastN := by
    ext _i
    simp only [Act, Wide, PastW, PastN, mem_union, mem_filter]
    by_cases hlt' : |(j _i : ℝ) - (_i : ℝ) / s2| < h
    · have hnot : ¬ h ≤ |(j _i : ℝ) - (_i : ℝ) / s2| := not_le.mpr hlt'
      tauto
    · have hge' : h ≤ |(j _i : ℝ) - (_i : ℝ) / s2| := le_of_not_gt hlt'
      tauto
  have hpt : ∀ m ∈ range M,
      (210 * ((∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) + (q : ℝ)))⁻¹ ≤
        2 * C_S * Real.sqrt (3 * T_R + 1) / h +
        (∑ i ∈ Wide, |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h -
          S_slope (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)|) +
        (∑ i ∈ PastN, |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h|) := by
    intro m hm
    set t := T_R + (m : ℝ) * δ
    have hm_lt : (m : ℝ) < (M : ℝ) := by exact_mod_cast mem_range.mp hm
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht2 : t ≤ 2 * T_R := by
      have : (m : ℝ) * δ ≤ T_R := by rw [← hMδ]; exact mul_le_mul_of_nonneg_right hm_lt.le hδ_pos.le
      dsimp [t]; linarith
    have hth3 : t + h ≤ 3 * T_R := by linarith
    let A_m : ℤ := ∑ i ∈ Wide, S_slopeA (i : ℝ) (j i : ℝ) t
    let B_m : ℤ := ∑ i ∈ Wide, S_slopeB (i : ℝ) (j i : ℝ) t
    have hAB_eq : (A_m : ℝ) + (B_m : ℝ) * s2 = ∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t := by
      dsimp [A_m, B_m]; push_cast; rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => S_slope_eq_int (i : ℝ) (j i : ℝ) t)
    have hAB_bd : |(A_m : ℝ)| + |(B_m : ℝ)| ≤ 34 * ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t := by
      have hA : |(A_m : ℝ)| ≤ ∑ i ∈ Wide, |(S_slopeA (i : ℝ) (j i : ℝ) t : ℝ)| := by
        dsimp [A_m]; push_cast; exact abs_sum_le_sum_abs _ _
      have hB : |(B_m : ℝ)| ≤ ∑ i ∈ Wide, |(S_slopeB (i : ℝ) (j i : ℝ) t : ℝ)| := by
        dsimp [B_m]; push_cast; exact abs_sum_le_sum_abs _ _
      have hW_sub : Wide ⊆ Act := by rw [hAct_eq]; exact subset_union_left
      calc |(A_m : ℝ)| + |(B_m : ℝ)|
          ≤ ∑ i ∈ Wide, (|(S_slopeA (i : ℝ) (j i : ℝ) t : ℝ)| + |(S_slopeB (i : ℝ) (j i : ℝ) t : ℝ)|) := by
            rw [sum_add_distrib]; linarith
        _ ≤ ∑ i ∈ Wide, (34 * S_act (i : ℝ) (j i : ℝ) t) := sum_le_sum (fun i _ => S_slope_abs_le _ _ _)
        _ = 34 * ∑ i ∈ Wide, S_act (i : ℝ) (j i : ℝ) t := by rw [← mul_sum]
        _ ≤ 34 * ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hW_sub (fun _ _ _ => S_act_nonneg _ _ _)) (by norm_num)
    have hN_nn : 0 ≤ ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t := sum_nonneg (fun _ _ => S_act_nonneg _ _ _)
    have hnorm := norm_bound_from_g A_m B_m q (∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) t) hN_nn hq hAB_bd
    rw [hAB_eq] at hnorm
    have hboot1 := hS_approx (t + h) (by linarith) hth3
    have hboot2 := hS_approx t ht0 (by linarith)
    have hboot_sec : |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
        (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - s2 * ((q : ℝ) - 1 / 2)| ≤
        2 * C_S * Real.sqrt (3 * T_R + 1) / h := by
      have hrew : ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
          (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - s2 * ((q : ℝ) - 1 / 2) =
          (((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - s2 * ((q : ℝ) - 1 / 2) * (t + h)) -
          ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2) * t)) / h := by
        field_simp [hh_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hh_pos]
      apply div_le_div_of_nonneg_right _ hh_pos.le
      exact (abs_sub _ _).trans (by linarith)
    have hdiff_split : ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
        (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t) =
        (∑ i ∈ Wide, ((S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h -
          S_slope (i : ℝ) (j i : ℝ) t)) +
        (∑ i ∈ PastN, (S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h) := by
      rw [hAct_eq, Finset.sum_union hDisjWN, Finset.sum_union hDisjWN]
      simp only [sum_sub_distrib, sub_div, add_div, sum_div]
      ring
    have hdiff_abs : |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
        (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)| ≤
        (∑ i ∈ Wide, |(S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h -
          S_slope (i : ℝ) (j i : ℝ) t|) +
        (∑ i ∈ PastN, |(S_term (i : ℝ) (j i : ℝ) (t + h) - S_term (i : ℝ) (j i : ℝ) t) / h|) := by
      rw [hdiff_split]
      exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
    have htri : |(∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2)| ≤
        |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
          (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - s2 * ((q : ℝ) - 1 / 2)| +
        |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) -
          (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h - (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)| := by
      have h1 := abs_sub_le (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)
        (((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h)
        (s2 * ((q : ℝ) - 1 / 2))
      have h2 : |(∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t) -
          ((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h| =
          |((∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) (t + h)) - (∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t)) / h -
          (∑ i ∈ Wide, S_slope (i : ℝ) (j i : ℝ) t)| := abs_sub_comm _ _
      linarith only [h1, h2]
    linarith only [hnorm, htri, hboot_sec, hdiff_abs]
  have hsum_m := mul_le_mul_of_nonneg_left (sum_le_sum hpt) hδ_pos.le
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      mul_add, mul_add] at hsum_m
  have hboot_m : δ * ((M : ℝ) * (2 * C_S * Real.sqrt (3 * T_R + 1) / h)) =
      T_R * (2 * C_S * Real.sqrt (3 * T_R + 1) / h) := by
    rw [← mul_assoc, mul_comm δ (M : ℝ), hMδ]
  have hW_m : δ * ∑ m ∈ range M, ∑ i ∈ Wide,
        |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h -
          S_slope (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)| ≤
      (FutAct.card : ℝ) * (10 * (h + δ)) + ∑ i ∈ PastW, 10 * (h + δ) := by
    rw [sum_comm, mul_sum]
    calc _ ≤ ∑ i ∈ Wide, (10 * (h + δ)) :=
          sum_le_sum (fun i _ => S_secant_wide_grid_le (i : ℝ) (j i : ℝ) T_R h δ hh_pos hδ_pos M)
      _ = (∑ _i ∈ FutAct, 10 * (h + δ)) + (∑ _i ∈ PastW, 10 * (h + δ)) := Finset.sum_union hDisjW
      _ = (FutAct.card : ℝ) * (10 * (h + δ)) + ∑ _i ∈ PastW, 10 * (h + δ) := by
          rw [sum_const, nsmul_eq_mul]
  have hN_m : δ * ∑ m ∈ range M, ∑ i ∈ PastN,
        |(S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ + h) -
          S_term (i : ℝ) (j i : ℝ) (T_R + (m : ℝ) * δ)) / h| ≤
      ∑ i ∈ PastN, ((40 / h) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
        (16 * δ / h) * |(j i : ℝ) - (i : ℝ) / s2|) := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum (fun i _ => S_secant_narrow_grid_le (i : ℝ) (j i : ℝ) T_R h δ hh_pos hδ_pos M)
  linarith only [hsum_m, hboot_m, hW_m, hN_m]

private lemma dyadic_past_sum_le (Past10 : Finset ℕ) (j : ℕ → ℕ) (k_lo k_hi : ℕ) (δ : ℝ) (hδ_pos : 0 < δ) :
    (∑ k ∈ Ico k_lo k_hi,
        ∑ _i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ)) ≤
      20 * (∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|) +
      10 * (Past10.card : ℝ) * ((k_hi - k_lo : ℕ) : ℝ) * δ ∧
    (∑ k ∈ Ico k_lo k_hi,
        ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
          ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
           (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|)) ≤
      80 * (∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|) +
      16 * ((k_hi - k_lo : ℕ) : ℝ) * δ * (∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|) := by
  let L1_10 : ℝ := ∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|
  let K_dyad : ℕ := k_hi - k_lo
  constructor
  · have hswap : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ) =
        ∑ i ∈ Past10,
          ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|),
            10 * ((2 : ℝ) ^ k + δ) := by
      simp only [sum_filter]; exact sum_comm
    rw [hswap]
    have hi_bd : ∀ i ∈ Past10,
        ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ) ≤
        20 * |(j i : ℝ) - (i : ℝ) / s2| + 10 * (K_dyad : ℝ) * δ := by
      intro i _
      have hsplit : ∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|),
            10 * ((2 : ℝ) ^ k + δ) =
          10 * (∑ k ∈ (Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), (2 : ℝ) ^ k) +
          10 * (((Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|)).card : ℝ) * δ := by
        have h1' : ∀ k, 10 * ((2 : ℝ) ^ k + δ) = 10 * (2 : ℝ) ^ k + 10 * δ := fun k => by ring
        simp only [h1', sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
      rw [hsplit]
      have hgeo := dyadic_wide_sum_le k_lo k_hi |(j i : ℝ) - (i : ℝ) / s2| (abs_nonneg _)
      have hcard : (((Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|)).card : ℝ) ≤ (K_dyad : ℝ) := by
        have : ((Ico k_lo k_hi).filter (fun k => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|)).card ≤ (Ico k_lo k_hi).card :=
          card_filter_le _ _
        rw [Nat.card_Ico] at this; exact_mod_cast this
      nlinarith only [hgeo, hcard, hδ_pos]
    calc _ ≤ ∑ i ∈ Past10, (20 * |(j i : ℝ) - (i : ℝ) / s2| + 10 * (K_dyad : ℝ) * δ) := sum_le_sum hi_bd
      _ = 20 * L1_10 + 10 * (Past10.card : ℝ) * (K_dyad : ℝ) * δ := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; dsimp [L1_10]; ring
  · have hswap : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) =
        ∑ i ∈ Past10,
          ∑ k ∈ (Ico k_lo k_hi).filter (fun k => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) := by
      simp only [sum_filter]; exact sum_comm
    rw [hswap]
    have hi_bd : ∀ i ∈ Past10,
        ∑ k ∈ (Ico k_lo k_hi).filter (fun k => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
          ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
           (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) ≤
        80 * |(j i : ℝ) - (i : ℝ) / s2| + 16 * (K_dyad : ℝ) * δ * |(j i : ℝ) - (i : ℝ) / s2| := by
      intro i _
      set Δ := |(j i : ℝ) - (i : ℝ) / s2|
      have hsq : ((j i : ℝ) - (i : ℝ) / s2) ^ 2 = Δ ^ 2 := (sq_abs _).symm
      rw [hsq]
      have hsplit : ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * Δ ^ 2 + (16 * δ / (2 : ℝ) ^ k) * Δ) =
          40 * (∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), Δ ^ 2 / (2 : ℝ) ^ k) +
          16 * δ * Δ * (∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) / (2 : ℝ) ^ k) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
        congr 1 <;> (apply sum_congr rfl; intro k _; ring)
      rw [hsplit]
      have hgeo := dyadic_narrow_sum_le k_lo k_hi Δ (abs_nonneg _)
      have hinv : ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) / (2 : ℝ) ^ k ≤ (K_dyad : ℝ) := by
        calc _ ≤ ∑ _k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) :=
              sum_le_sum (fun k _ => div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
          _ = (((Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k)).card : ℝ) := by
              rw [sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (K_dyad : ℝ) := by
              have : ((Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k)).card ≤ (Ico k_lo k_hi).card :=
                card_filter_le _ _
              rw [Nat.card_Ico] at this; exact_mod_cast this
      have h16 : 16 * δ * Δ * ∑ k ∈ (Ico k_lo k_hi).filter (fun k => Δ < (2 : ℝ) ^ k), (1 : ℝ) / (2 : ℝ) ^ k ≤
          16 * δ * Δ * (K_dyad : ℝ) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      linarith only [hgeo, h16]
    calc _ ≤ ∑ i ∈ Past10, (80 * |(j i : ℝ) - (i : ℝ) / s2| + 16 * (K_dyad : ℝ) * δ * |(j i : ℝ) - (i : ℝ) / s2|) :=
          sum_le_sum hi_bd
      _ = 80 * L1_10 + 16 * (K_dyad : ℝ) * δ * L1_10 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]

private lemma dyadic_err_terms_le (T L L1 L2 k_lo k_hi : ℕ) (C_S K_A FA_card δ : ℝ)
    (hCS_nn : 0 ≤ C_S) (hKA_nn : 0 ≤ K_A) (hFA_nn : 0 ≤ FA_card)
    (hT_pos : 0 < (T : ℝ)) (hT_lo : 2 ^ L ≤ T) (hT_hi : T < 2 ^ (L + 1))
    (hL1 : 2000 * (C_S + 1) ^ 2 < (2 : ℝ) ^ L1)
    (hL2 : 2000 * (18 * K_A + 1) < (2 : ℝ) ^ L2)
    (hFA : FA_card ≤ 18 * K_A)
    (hklo_ge : L + L1 ≤ k_lo * 2) (hkhi_le : k_hi + L2 ≤ L)
    (hδFA : 10 * FA_card * ((k_hi - k_lo : ℕ) : ℝ) * δ ≤ (T : ℝ)) :
    (∑ k ∈ Ico k_lo k_hi, (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k)) ≤ (T : ℝ) ∧
    (∑ k ∈ Ico k_lo k_hi, FA_card * (10 * ((2 : ℝ) ^ k + δ))) ≤ 2 * (T : ℝ) := by
  constructor
  · have hpull : ∑ k ∈ Ico k_lo k_hi, (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k) =
        (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1)) * ∑ k ∈ Ico k_lo k_hi, (1 : ℝ) / (2 : ℝ) ^ k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [hpull]
    have hgeo := dyadic_inv_sum_le k_lo k_hi
    have hmul := mul_le_mul_of_nonneg_left hgeo
      (mul_nonneg hT_pos.le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCS_nn) (Real.sqrt_nonneg (3 * (T : ℝ) + 1))))
    have hcs_le : 4 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k_lo ≤ 1 := by
      have hsq : (4 * C_S * Real.sqrt (3 * (T : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ k_lo) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
        have h3T : 3 * (T : ℝ) + 1 ≤ 8 * (2 : ℝ) ^ L := by
          have hT_hiR : (T : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hT_hi
          rw [pow_succ] at hT_hiR
          have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
          linarith
        have hpow_ge : (2 : ℝ) ^ L * (2 : ℝ) ^ L1 ≤ (2 : ℝ) ^ (k_lo * 2) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hklo_ge
        have hCS_bd : 16 * C_S ^ 2 * 8 ≤ (2 : ℝ) ^ L1 := by
          have : 16 * C_S ^ 2 * 8 ≤ 2000 * (C_S + 1) ^ 2 := by nlinarith only [hCS_nn]
          linarith only [this, hL1]
        have h1' : (4 : ℝ) ^ 2 * C_S ^ 2 * (3 * (T : ℝ) + 1) ≤ (16 * C_S ^ 2 * 8) * (2 : ℝ) ^ L := by
          have := mul_le_mul_of_nonneg_left h3T (show 0 ≤ (4 : ℝ) ^ 2 * C_S ^ 2 by positivity)
          linarith
        have h2' : (16 * C_S ^ 2 * 8) * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ L1 * (2 : ℝ) ^ L :=
          mul_le_mul_of_nonneg_right hCS_bd (by positivity)
        linarith only [h1', h2', hpow_ge, show (2 : ℝ) ^ L1 * (2 : ℝ) ^ L = (2 : ℝ) ^ L * (2 : ℝ) ^ L1 by ring]
      rw [div_le_one (by positivity)]
      have hnn1 : 0 ≤ 4 * C_S * Real.sqrt (3 * (T : ℝ) + 1) :=
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCS_nn) (Real.sqrt_nonneg _)
      have hnn2 : (0 : ℝ) ≤ (2 : ℝ) ^ k_lo := by positivity
      nlinarith only [hsq, hnn1, hnn2, sq_nonneg ((2 : ℝ) ^ k_lo - 4 * C_S * Real.sqrt (3 * (T : ℝ) + 1))]
    have hrew2 : (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1)) * (2 / (2 : ℝ) ^ k_lo) =
        (T : ℝ) * (4 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k_lo) := by ring
    rw [hrew2] at hmul
    exact hmul.trans (by nlinarith only [hcs_le, hT_pos])
  · have hrew : ∑ k ∈ Ico k_lo k_hi, FA_card * (10 * ((2 : ℝ) ^ k + δ)) =
        10 * FA_card * (∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k) +
        10 * FA_card * ((k_hi - k_lo : ℕ) : ℝ) * δ := by
      have h1' : ∀ k ∈ Ico k_lo k_hi, FA_card * (10 * ((2 : ℝ) ^ k + δ)) =
          10 * FA_card * (2 : ℝ) ^ k + 10 * FA_card * δ := fun k _ => by ring
      rw [sum_congr rfl h1', sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    rw [hrew]
    have hA : 10 * FA_card * (∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k) ≤ (T : ℝ) := by
      have hpow := dyadic_sum_powers_le k_lo k_hi
      have hpow_T : (2 : ℝ) ^ k_hi * (2 : ℝ) ^ L2 ≤ (T : ℝ) := by
        have h1' : (2 : ℝ) ^ (k_hi + L2) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hkhi_le
        have h2' : (2 : ℝ) ^ L ≤ (T : ℝ) := by exact_mod_cast hT_lo
        rw [pow_add] at h1'; linarith
      have hFA' : 10 * FA_card ≤ (2 : ℝ) ^ L2 := by
        have : 10 * FA_card ≤ 2000 * (18 * K_A + 1) := by nlinarith only [hFA, hKA_nn]
        linarith only [this, hL2]
      calc 10 * FA_card * (∑ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k)
          ≤ 10 * FA_card * (2 : ℝ) ^ k_hi := mul_le_mul_of_nonneg_left hpow (by linarith)
        _ ≤ (2 : ℝ) ^ L2 * (2 : ℝ) ^ k_hi := mul_le_mul_of_nonneg_right hFA' (by positivity)
        _ ≤ (T : ℝ) := by linarith only [hpow_T, show (2 : ℝ) ^ L2 * (2 : ℝ) ^ k_hi = (2 : ℝ) ^ k_hi * (2 : ℝ) ^ L2 by ring]
    linarith only [hA, hδFA]

/-- Unconditional `L¹ √(log T)` secant lower bound under two omitted columns `c < e`
for ANY value `v : ℕ`. -/
theorem two_omissions_l1_log_lower {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let j (i : ℕ) := r i + C - (i + J)
    ∃ (c₁ : ℝ) (T₀ : ℕ), 0 < c₁ ∧ ∀ T : ℕ, T₀ ≤ T →
      c₁ * (Nat.log 2 T : ℝ) ≤
        (1 + (∑ i ∈ (range (10 * T)).filter U, |(j i : ℝ) - (i : ℝ) / Real.sqrt 2|) / (T : ℝ)) ^ 2 := by
  intro J C U j
  obtain ⟨q, invJ, K_A, _K_B, _K_D, _C_e, C_S, hq, _hinvJ, hKA_nn, _hKB_nn, _hKD_nn, _hCe_nn, hCS_nn,
    hS_bd, _, _⟩ := two_omissions_bootstrap r hr c e hlt mc me
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let C_avg : ℝ := 210 * ((q : ℝ) + 72 * K_A + 21)
  have hCavg_pos : 0 < C_avg := by dsimp [C_avg]; positivity
  let c₁ : ℝ := 1 / (4800 * C_avg)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  obtain ⟨L1, hL1⟩ := pow_unbounded_of_one_lt (2000 * (C_S + 1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨L2, hL2⟩ := pow_unbounded_of_one_lt (2000 * (18 * K_A + 1)) (by norm_num : (1 : ℝ) < 2)
  let L₀ : ℕ := max 48 (max (3 * L1 + 3) (4 * L2 + 4))
  let T₀ : ℕ := 2 ^ L₀
  refine ⟨c₁, T₀, hc₁_pos, fun T hT => ?_⟩
  let L : ℕ := Nat.log 2 T
  have hL_ge : L₀ ≤ L := by
    have h2pos : 1 < (2 : ℕ) := by norm_num
    have hlog := Nat.log_mono_right (b := 2) hT
    rwa [Nat.log_pow h2pos] at hlog
  have hL48 : 48 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hT_lo : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by
    have : 0 < 2 ^ L₀ := Nat.pos_of_ne_zero (by positivity)
    omega)
  have hT_hi : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have hT1 : 1 ≤ T := le_trans (Nat.one_le_pow L 2 (by norm_num)) hT_lo
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  let k_lo : ℕ := (2 * L) / 3 + 1
  let k_hi : ℕ := (3 * L) / 4
  have hk_le : k_lo ≤ k_hi := by dsimp [k_lo, k_hi]; omega
  have hK_dyad : (L : ℝ) / 24 ≤ ((k_hi - k_lo : ℕ) : ℝ) := by
    have hnat : L ≤ 24 * (k_hi - k_lo) := by dsimp [k_lo, k_hi]; omega
    have hR : (L : ℝ) ≤ 24 * ((k_hi - k_lo : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hk_hi_le_T : ∀ k ∈ Ico k_lo k_hi, (2 : ℝ) ^ k ≤ (T : ℝ) := by
    intro k hk
    have hkl : k ≤ L := by have := (mem_Ico.mp hk).2; dsimp [k_hi] at this; omega
    have h1 : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hkl
    have h2 : 2 ^ k ≤ T := h1.trans hT_lo
    exact_mod_cast h2
  let N : ℕ := max (10 * T + 1) ((Icc 1 (6 * T + 1)).sup invJ + 1)
  let Past10 := (range (10 * T)).filter U
  let Fut := ((range N).filter U) \ Past10
  let FutAct := Fut.filter (fun i => (j i : ℝ) ≤ 2 * (T : ℝ))
  let FutFar := Fut.filter (fun i => ¬ ((j i : ℝ) ≤ 2 * (T : ℝ)))
  let Act := Past10 ∪ FutAct
  have hPast_sub : Past10 ⊆ (range N).filter U :=
    filter_subset_filter U (range_mono (by dsimp [N]; omega))
  have hDisj : Disjoint Past10 FutAct :=
    disjoint_sdiff_self_right.mono_right (filter_subset _ _)
  have hAct_sub : Act ⊆ (range N).filter U :=
    union_subset hPast_sub ((filter_subset _ _).trans sdiff_subset)
  have hFutAct_card : (FutAct.card : ℝ) ≤ 18 * K_A := by
    have hN6 : max (⌊6 * (T : ℝ)⌋₊ + 1) ((Icc 1 (⌊6 * (T : ℝ)⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hfl : ⌊6 * (T : ℝ)⌋₊ = 6 * T := by
        have : (6 * (T : ℝ)) = ((6 * T : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      rw [hfl]; dsimp [N]; omega
    have hCA6 := (hS_bd (6 * (T : ℝ)) (by positivity) N hN6).1
    have hFut_sub : FutAct ⊆ (range N).filter U := (filter_subset _ _).trans sdiff_subset
    have hterm_ge : ∀ i ∈ FutAct, (2 / 5) * (T : ℝ) ≤
        tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) := by
      intro i hi
      obtain ⟨hiF, hji⟩ := mem_filter.mp hi
      obtain ⟨hiU, hiNotP⟩ := mem_sdiff.mp hiF
      have hiGe : 10 * T ≤ i := by
        by_contra hlt'
        exact hiNotP (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hiU).2⟩)
      have hiR : 10 * (T : ℝ) ≤ (i : ℝ) := by exact_mod_cast hiGe
      have hu6 : (12 / 5) * (T : ℝ) ≤ u0 * (6 * (T : ℝ)) := by
        have hu_lo : (2 : ℝ) / 5 ≤ u0 := by unfold u0; linarith [s2_gt]
        nlinarith only [hu_lo, hT_pos]
      have hv6 : v0 * (6 * (T : ℝ)) ≤ 6 * (T : ℝ) := by nlinarith only [v0_lt_one, hT_pos]
      have htr : tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) =
          u0 * (6 * (T : ℝ)) - (j i : ℝ) :=
        tri_future_exact (by linarith only [hv6, hiR, hT_pos])
          (by linarith only [hu6, hji, hT_pos])
          (by have : v0 * (6 * (T : ℝ)) + u0 * (6 * (T : ℝ)) = 6 * (T : ℝ) := by
                linear_combination (6 * (T : ℝ)) * u0_add_v0
              linarith only [this, hiR, hT_pos, Nat.cast_nonneg (α := ℝ) (j i)])
      linarith only [htr, hu6, hji]
    have hsum_lo : (FutAct.card : ℝ) * ((2 / 5) * (T : ℝ)) ≤
        ∑ i ∈ (range N).filter U, tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) :=
      calc (FutAct.card : ℝ) * ((2 / 5) * (T : ℝ))
          = ∑ _i ∈ FutAct, ((2 / 5) * (T : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ FutAct, tri (v0 * (6 * (T : ℝ)) - (i : ℝ)) (u0 * (6 * (T : ℝ)) - (j i : ℝ)) :=
            sum_le_sum hterm_ge
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hFut_sub (fun _ _ _ => tri_nonneg _ _)
    have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    nlinarith only [hsum_lo, hCA6, hKA_nn, hTge1, hT_pos]
  have hS_eq_Act (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 3 * (T : ℝ)) :
      (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
      (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
      2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
      (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) =
      ∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t := by
    have h1 : (∑ i ∈ (range N).filter U, tri (v0 * t - (i : ℝ)) (u0 * t - (j i : ℝ))) +
        (∑ i ∈ (range N).filter U, tri (v0 * (u0 * t) - (i : ℝ)) (u0 * (u0 * t) - (j i : ℝ))) +
        2 * (∑ i ∈ (range N).filter U, tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (j i : ℝ))) -
        (∑ i ∈ (range N).filter U, tri (u0 * (v0 * t) - (i : ℝ)) (v0 * (v0 * t) - 2 * (j i : ℝ))) =
        ∑ i ∈ (range N).filter U, S_term (i : ℝ) (j i : ℝ) t := by
      unfold S_term; rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    rw [h1, ← Finset.sum_sdiff hPast_sub,
        ← sum_filter_add_sum_filter_not Fut (fun i => (j i : ℝ) ≤ 2 * (T : ℝ))]
    have hFar0 : ∑ i ∈ FutFar, S_term (i : ℝ) (j i : ℝ) t = 0 := by
      apply sum_eq_zero; intro i hi
      obtain ⟨hiF, hnot⟩ := mem_filter.mp hi
      obtain ⟨hiU, hiNotP⟩ := mem_sdiff.mp hiF
      have hiGe : 10 * T ≤ i := by
        by_contra hlt'
        exact hiNotP (mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hiU).2⟩)
      exact FutFar_S_term_zero ht0 ht3 hiGe (lt_of_not_ge hnot)
    change ∑ i ∈ FutAct, S_term (i : ℝ) (j i : ℝ) t + ∑ i ∈ FutFar, S_term (i : ℝ) (j i : ℝ) t +
      ∑ i ∈ Past10, S_term (i : ℝ) (j i : ℝ) t = ∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t
    rw [hFar0, add_zero, add_comm, Finset.sum_union hDisj]
  have hS_approx_Act (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 3 * (T : ℝ)) :
      |(∑ i ∈ Act, S_term (i : ℝ) (j i : ℝ) t) - s2 * ((q : ℝ) - 1 / 2) * t| ≤
        C_S * Real.sqrt (3 * (T : ℝ) + 1) := by
    have hfl : ⌊t⌋₊ ≤ 6 * T := by
      have : ⌊t⌋₊ ≤ ⌊((6 * T : ℕ) : ℝ)⌋₊ := Nat.floor_mono (by push_cast; linarith)
      rwa [Nat.floor_natCast] at this
    have hNok : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invJ + 1) ≤ N := by
      have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invJ ≤ (Icc 1 (6 * T + 1)).sup invJ :=
        Finset.sup_mono (Icc_subset_Icc_right (by omega))
      dsimp [N]; omega
    have hb := (hS_bd t ht0 N hNok).2.2
    rw [hS_eq_Act t ht0 ht3] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hCS_nn)
  let L1_10 : ℝ := ∑ i ∈ Past10, |(j i : ℝ) - (i : ℝ) / s2|
  have hL1_nn : 0 ≤ L1_10 := sum_nonneg (fun _ _ => abs_nonneg _)
  let E : ℝ := 1 + L1_10 / (T : ℝ)
  have hE_ge1 : 1 ≤ E := by
    have hnn : 0 ≤ L1_10 / (T : ℝ) := by positivity
    dsimp [E]; linarith
  let K_dyad : ℕ := k_hi - k_lo
  let M : ℕ := max 1 (⌈1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)⌉₊ + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let δ : ℝ := (T : ℝ) / (M : ℝ)
  have hδ_pos : 0 < δ := div_pos hT_pos hMR_pos
  have hMδ : (M : ℝ) * δ = (T : ℝ) := mul_div_cancel₀ (T : ℝ) hMR_pos.ne'
  have hδ_tiny : δ * (((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)) ≤ (T : ℝ) / 1000 := by
    have hM_ge : 1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) ≤ (M : ℝ) := by
      have h1 : _ ≤ (⌈1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈1000 * ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1)⌉₊ : ℝ) ≤ (M : ℝ) := by
        dsimp [M]; exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 1 _))
      linarith
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hMR_pos (by norm_num)]
    nlinarith only [hM_ge, hT_pos]
  let g (m : ℕ) : ℝ := 210 * ((∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) + (q : ℝ))
  have hg_pos : ∀ m ∈ range M, 0 < g m := fun m _ => by
    dsimp [g]
    have hnn : 0 ≤ ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) :=
      sum_nonneg (fun _ _ => S_act_nonneg _ _ _)
    linarith
  have hg_sum : δ * ∑ m ∈ range M, g m ≤ C_avg * E * (T : ℝ) := by
    have hrew : δ * ∑ m ∈ range M, g m =
        210 * ((∑ i ∈ Past10, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
               (∑ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
               (T : ℝ) * (q : ℝ)) := by
      dsimp [g]
      rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have hswap : ∑ m ∈ range M, ∑ i ∈ Act, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) =
          (∑ i ∈ Past10, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (∑ i ∈ FutAct, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) := by
        rw [sum_comm, Finset.sum_union hDisj]
      rw [hswap]
      have hmul1 : δ * ((∑ i ∈ Past10, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (∑ i ∈ FutAct, ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (M : ℝ) * (q : ℝ)) =
          (∑ i ∈ Past10, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          (∑ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)) +
          ((M : ℝ) * δ) * (q : ℝ) := by
        rw [mul_add, mul_add, mul_sum, mul_sum]; ring
      rw [← mul_assoc, mul_comm δ 210, mul_assoc, hmul1, hMδ]
    have hP_bd : ∑ i ∈ Past10, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) ≤
        20 * L1_10 + (T : ℝ) := by
      calc _ ≤ ∑ i ∈ Past10, (20 * |(j i : ℝ) - (i : ℝ) / s2| + 4 * δ) :=
            sum_le_sum (fun i _ => S_act_grid_le (i : ℝ) (j i : ℝ) (T : ℝ) δ hδ_pos M)
        _ = 20 * L1_10 + 4 * (δ * (Past10.card : ℝ)) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; dsimp [L1_10]; ring
        _ ≤ 20 * L1_10 + (T : ℝ) := by
            have h1 : (Past10.card : ℝ) ≤ ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
              have hnn : (0 : ℝ) ≤ (FutAct.card : ℝ) + L1_10 + 1 := by positivity
              have hk1 : (1 : ℝ) ≤ (K_dyad : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K_dyad]
              nlinarith only [hnn, hk1, Nat.cast_nonneg (α := ℝ) Past10.card]
            have h2 := mul_le_mul_of_nonneg_left h1 hδ_pos.le
            linarith only [h2, hδ_tiny, hT_pos]
    have hF_bd : ∑ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) ≤
        72 * K_A * (T : ℝ) := by
      have h1 : ∀ i ∈ FutAct, δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ) ≤ 4 * (T : ℝ) := by
        intro i _
        calc δ * ∑ m ∈ range M, S_act (i : ℝ) (j i : ℝ) ((T : ℝ) + (m : ℝ) * δ)
            ≤ δ * ∑ _m ∈ range M, (4 : ℝ) :=
              mul_le_mul_of_nonneg_left (sum_le_sum (fun m _ => S_act_le_four _ _ _)) hδ_pos.le
          _ = 4 * ((M : ℝ) * δ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
          _ = 4 * (T : ℝ) := by rw [hMδ]
      calc _ ≤ ∑ _i ∈ FutAct, (4 * (T : ℝ)) := sum_le_sum h1
        _ = (FutAct.card : ℝ) * (4 * (T : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (18 * K_A) * (4 * (T : ℝ)) := mul_le_mul_of_nonneg_right hFutAct_card (by positivity)
        _ = 72 * K_A * (T : ℝ) := by ring
    rw [hrew]
    have hET : E * (T : ℝ) = (T : ℝ) + L1_10 := by dsimp [E]; field_simp [hT_pos.ne']
    have htot : 210 * (20 * L1_10 + (T : ℝ) + 72 * K_A * (T : ℝ) + (T : ℝ) * (q : ℝ)) ≤ C_avg * ((T : ℝ) + L1_10) := by
      dsimp [C_avg]
      nlinarith only [hL1_nn, hKA_nn, hqR, hT_pos]
    rw [mul_assoc, hET]
    linarith only [hP_bd, hF_bd, htot]
  have hk_bound : ∀ k ∈ Ico k_lo k_hi,
      δ * ∑ m ∈ range M, (g m)⁻¹ ≤
        (T : ℝ) * (2 * C_S * Real.sqrt (3 * (T : ℝ) + 1) / (2 : ℝ) ^ k) +
        (FutAct.card : ℝ) * (10 * ((2 : ℝ) ^ k + δ)) +
        (∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ)) +
        (∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
          ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
           (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|)) :=
    fun k hk => dyadic_k_step_bound Past10 FutAct hDisj j q hq C_S (T : ℝ) δ ((2 : ℝ) ^ k)
      hT_pos hδ_pos (by positivity) (hk_hi_le_T k hk) M hMδ hS_approx_Act
  have hsum_k : ((K_dyad : ℕ) : ℝ) * (δ * ∑ m ∈ range M, (g m)⁻¹) ≤ 100 * (T : ℝ) * E := by
    have h1 := sum_le_sum hk_bound
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h1
    have hP_nn : (0 : ℝ) ≤ (Past10.card : ℝ) := Nat.cast_nonneg _
    have hF_nn : (0 : ℝ) ≤ (FutAct.card : ℝ) := Nat.cast_nonneg _
    have hK_nn : (0 : ℝ) ≤ (K_dyad : ℝ) := Nat.cast_nonneg _
    have hklo_ge : L + L1 ≤ k_lo * 2 := by
      have hL1_le : 3 * L1 + 3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
      dsimp [k_lo]; omega
    have hkhi_le : k_hi + L2 ≤ L := by
      have hL2_le : 4 * L2 + 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
      dsimp [k_hi]; omega
    have hδFA : 10 * (FutAct.card : ℝ) * (K_dyad : ℝ) * δ ≤ (T : ℝ) := by
      have h1' : (FutAct.card : ℝ) * (K_dyad : ℝ) ≤
          ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
        nlinarith only [hP_nn, hF_nn, hL1_nn, hK_nn]
      have h2' := mul_le_mul_of_nonneg_left h1' hδ_pos.le
      linarith only [h2', hδ_tiny, hT_pos]
    obtain ⟨hterm1, hterm2⟩ := dyadic_err_terms_le T L L1 L2 k_lo k_hi C_S K_A (FutAct.card : ℝ) δ
      hCS_nn hKA_nn hF_nn hT_pos hT_lo hT_hi hL1 hL2 hFutAct_card hklo_ge hkhi_le hδFA
    obtain ⟨hp3, hp4⟩ := dyadic_past_sum_le Past10 j k_lo k_hi δ hδ_pos
    have hterm3 : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ) ≤
        20 * L1_10 + (T : ℝ) := by
      have h1' : (Past10.card : ℝ) * (K_dyad : ℝ) ≤
          ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
        nlinarith only [hP_nn, hF_nn, hL1_nn, hK_nn]
      have h2' := mul_le_mul_of_nonneg_left h1' hδ_pos.le
      have hp3' : (∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => (2 : ℝ) ^ k ≤ |(j i : ℝ) - (i : ℝ) / s2|), 10 * ((2 : ℝ) ^ k + δ)) ≤
          20 * L1_10 + 10 * (Past10.card : ℝ) * (K_dyad : ℝ) * δ := hp3
      linarith only [hp3', h2', hδ_tiny, hT_pos]
    have hterm4 : ∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|) ≤
        80 * L1_10 + (T : ℝ) := by
      have h1' : L1_10 * (K_dyad : ℝ) ≤
          ((Past10.card : ℝ) + (FutAct.card : ℝ) + L1_10 + 1) * ((K_dyad : ℝ) + 1) := by
        nlinarith only [hP_nn, hF_nn, hL1_nn, hK_nn]
      have h2' := mul_le_mul_of_nonneg_left h1' hδ_pos.le
      have hp4' : (∑ k ∈ Ico k_lo k_hi,
          ∑ i ∈ Past10.filter (fun i => |(j i : ℝ) - (i : ℝ) / s2| < (2 : ℝ) ^ k),
            ((40 / (2 : ℝ) ^ k) * ((j i : ℝ) - (i : ℝ) / s2) ^ 2 +
             (16 * δ / (2 : ℝ) ^ k) * |(j i : ℝ) - (i : ℝ) / s2|)) ≤
          80 * L1_10 + 16 * (K_dyad : ℝ) * δ * L1_10 := hp4
      linarith only [hp4', h2', hδ_tiny, hT_pos]
    have hET : (T : ℝ) * E = (T : ℝ) + L1_10 := by dsimp [E]; field_simp [hT_pos.ne']
    have htot : (T : ℝ) + 2 * (T : ℝ) + (20 * L1_10 + (T : ℝ)) + (80 * L1_10 + (T : ℝ)) ≤ 100 * ((T : ℝ) + L1_10) := by
      linarith only [hT_pos, hL1_nn]
    rw [mul_assoc, hET]
    exact h1.trans (by linarith only [hterm1, hterm2, hterm3, hterm4, htot])
  have hcs := cauchy_schwarz_inv g hg_pos
  have hTsq : (T : ℝ) ^ 2 ≤ (δ * ∑ m ∈ range M, g m) * (δ * ∑ m ∈ range M, (g m)⁻¹) := by
    have h1 : (δ * ∑ m ∈ range M, g m) * (δ * ∑ m ∈ range M, (g m)⁻¹) =
        δ ^ 2 * ((∑ m ∈ range M, g m) * (∑ m ∈ range M, (g m)⁻¹)) := by ring
    have h2 : (T : ℝ) ^ 2 = δ ^ 2 * (M : ℝ) ^ 2 := by rw [← hMδ]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
  have hprod : ((K_dyad : ℕ) : ℝ) * (T : ℝ) ^ 2 ≤ (C_avg * E * (T : ℝ)) * (100 * (T : ℝ) * E) := by
    have h1 : ((K_dyad : ℕ) : ℝ) * (T : ℝ) ^ 2 ≤
        (δ * ∑ m ∈ range M, g m) * (((K_dyad : ℕ) : ℝ) * (δ * ∑ m ∈ range M, (g m)⁻¹)) := by
      have hmul := mul_le_mul_of_nonneg_left hTsq (Nat.cast_nonneg (α := ℝ) K_dyad)
      linarith only [hmul]
    have h2 : (δ * ∑ m ∈ range M, g m) * (((K_dyad : ℕ) : ℝ) * (δ * ∑ m ∈ range M, (g m)⁻¹)) ≤
        (C_avg * E * (T : ℝ)) * (100 * (T : ℝ) * E) :=
      mul_le_mul hg_sum hsum_k
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hδ_pos.le (sum_nonneg (fun m hm => inv_nonneg.mpr (hg_pos m hm).le))))
        (by positivity)
    exact h1.trans h2
  have hcancel : ((K_dyad : ℕ) : ℝ) ≤ 100 * C_avg * E ^ 2 := by
    have hT2_pos : 0 < (T : ℝ) ^ 2 := sq_pos_of_pos hT_pos
    have hrew : (C_avg * E * (T : ℝ)) * (100 * (T : ℝ) * E) = (100 * C_avg * E ^ 2) * (T : ℝ) ^ 2 := by ring
    rw [hrew] at hprod
    exact le_of_mul_le_mul_right hprod hT2_pos
  have hL_bd : (L : ℝ) / 24 ≤ 100 * C_avg * E ^ 2 := hK_dyad.trans hcancel
  have hfin : c₁ * (L : ℝ) ≤ E ^ 2 := by
    dsimp [c₁]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4800 * C_avg)]
    nlinarith only [hL_bd, hCavg_pos]
  exact hfin

/-- Immediate refutation corollary: if under two omitted columns `c < e` for value `v`,
the `L¹` deviation `∑_{i < 10 T, U i} |j i - i / √2|` satisfies `O(T)` along infinitely many `T`
(or for all `T ≥ T₁`), we reach a contradiction. -/
theorem two_omissions_refuted_by_linear_dev {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c e : ℤ) (hlt : c < e)
    (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (me : ¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v)
    (B : ℝ)
    (hdev : ∀ T₁ : ℕ, ∃ T : ℕ, T₁ ≤ T ∧
      let J := (-c).toNat
      let C := c.toNat
      let U (i : ℕ) := i + J < r i + C
      let j (i : ℕ) := r i + C - (i + J)
      ∑ i ∈ (range (10 * T)).filter U, |(j i : ℝ) - (i : ℝ) / Real.sqrt 2| ≤ B * (T : ℝ)) :
    False := by
  obtain ⟨c₁, T₀, hc₁, hlog⟩ := two_omissions_l1_log_lower r hr c e hlt mc me
  let B' := max B 0
  let L₁ : ℕ := ⌈(1 + B') ^ 2 / c₁⌉₊ + 1
  obtain ⟨T, hT, hB⟩ := hdev (max T₀ (2 ^ L₁))
  have hT_ge0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT_ge2 : 2 ^ L₁ ≤ T := le_trans (le_max_right _ _) hT
  have hlogT := hlog T hT_ge0
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 1 ≤ T := le_trans (Nat.one_le_pow L₁ 2 (by norm_num)) hT_ge2
    exact_mod_cast this
  have hL_ge : L₁ ≤ Nat.log 2 T := by
    have h2 : 1 < (2 : ℕ) := by norm_num
    have h := Nat.log_mono_right (b := 2) hT_ge2
    rwa [Nat.log_pow h2] at h
  have hdiv : (∑ i ∈ (range (10 * T)).filter (fun i => i + (-c).toNat < r i + c.toNat),
      |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / Real.sqrt 2|) / (T : ℝ) ≤ B' := by
    rw [div_le_iff₀ hT_pos]
    exact hB.trans (mul_le_mul_of_nonneg_right (le_max_left B 0) hT_pos.le)
  have hE_le : (1 + (∑ i ∈ (range (10 * T)).filter (fun i => i + (-c).toNat < r i + c.toNat),
      |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / Real.sqrt 2|) / (T : ℝ)) ^ 2 ≤ (1 + B') ^ 2 := by
    have hnn : 0 ≤ 1 + (∑ i ∈ (range (10 * T)).filter (fun i => i + (-c).toNat < r i + c.toNat),
        |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / Real.sqrt 2|) / (T : ℝ) := by
      have : 0 ≤ (∑ i ∈ (range (10 * T)).filter (fun i => i + (-c).toNat < r i + c.toNat),
          |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / Real.sqrt 2|) / (T : ℝ) :=
        div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) hT_pos.le
      linarith
    have hle : 1 + (∑ i ∈ (range (10 * T)).filter (fun i => i + (-c).toNat < r i + c.toNat),
        |((r i + c.toNat - (i + (-c).toNat) : ℕ) : ℝ) - (i : ℝ) / Real.sqrt 2|) / (T : ℝ) ≤ 1 + B' := by linarith
    exact sq_le_sq' (by linarith) hle
  have hbig : (1 + B') ^ 2 < c₁ * (Nat.log 2 T : ℝ) := by
    have h1 : (1 + B') ^ 2 / c₁ < (L₁ : ℝ) := by
      have hceil := Nat.le_ceil ((1 + B') ^ 2 / c₁)
      dsimp [L₁]; push_cast; linarith
    have h2 : (L₁ : ℝ) ≤ (Nat.log 2 T : ℝ) := by exact_mod_cast hL_ge
    have h3 : (1 + B') ^ 2 / c₁ < (Nat.log 2 T : ℝ) := lt_of_lt_of_le h1 h2
    linarith [(div_lt_iff₀ hc₁).mp h3]
  linarith

end Sec_L1Log

/-- Sub-`√(log₂ T)` `L¹` deviation along infinitely many scales (in particular, any `O(T)` linear
`L¹` deviation) under two omitted columns for `v ≥ 2`. -/
def H1 : Prop := ∀ v : ℕ, 2 ≤ v →
  (∀ w : ℕ, w < v → ∀ t : ℤ, ∃ n : ℕ, |t| ≤ n ∧ V n t = w) →
  ∀ c e : ℤ, c < e →
    (¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v) →
    (¬ ∃ n : ℕ, |e| ≤ n ∧ V n e = v) →
  ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v) →
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let j (i : ℕ) := r i + C - (i + J)
    ∀ ε : ℝ, 0 < ε → ∀ T₁ : ℕ, ∃ T : ℕ, T₁ ≤ T ∧
      (1 + (∑ i ∈ (range (10 * T)).filter U, |(j i : ℝ) - (i : ℝ) / Real.sqrt 2|) / (T : ℝ)) ^ 2 ≤
        ε * (Nat.log 2 T : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1.H2 := by
  intro h₁ h₂ v hv ih c d partialCover
  choose r hr using fun i => actual_left_rays i v
  by_contra miss
  have covered (t : ℤ) (ht : t ≠ c) : ∃ n : ℕ, |t| ≤ n ∧ V n t = v := by
    by_cases he : t = d
    swap
    · exact partialCover t ht he
    by_contra absent
    have refute (c₁ c₂ : ℤ) (hlt : c₁ < c₂)
        (m₁ : ¬ ∃ n : ℕ, |c₁| ≤ n ∧ V n c₁ = v)
        (m₂ : ¬ ∃ n : ℕ, |c₂| ≤ n ∧ V n c₂ = v) : False := by
      obtain ⟨c₀, T₀, hc₀, hlog⟩ := two_omissions_l1_log_lower r hr c₁ c₂ hlt m₁ m₂
      obtain ⟨T, hT, hsmall⟩ := h₁ v hv ih c₁ c₂ hlt m₁ m₂ r hr (c₀ / 2) (by positivity) (max T₀ 2)
      have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
      have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hT
      have hlogT := hlog T hT0
      have hLpos : (1 : ℝ) ≤ (Nat.log 2 T : ℝ) := by
        have h1 : 1 ≤ Nat.log 2 T := by
          have := Nat.log_mono_right (b := 2) hT2
          simpa [show Nat.log 2 2 = 1 by decide] using this
        exact_mod_cast h1
      nlinarith only [hlogT, hsmall, hc₀, hLpos]
    rcases lt_or_gt_of_ne ht with lt | lt
    · exact refute t c lt absent miss
    · exact refute c t lt miss absent
  obtain ⟨q, B, hq, H0, hb⟩ := single_omission_pos_strip r hr c miss covered
  obtain ⟨n, hn, e⟩ := h₂ v hv ih c covered r hr q B hq H0
  exact (hb n hn).not_gt e

end OMA.R_oeis_a286297_R1_H2_R1_H2_R5
