import OMAStatements.S_mo_352095_c2
import Mathlib

/-!
Proof outline. Every rectangle has exactly one form: lowest (then leftmost) vertex `p`, sides `a (r, s)` and
`b (-s, r)` with `r ≥ 1`, `s ≥ 0` coprime and `a, b ≥ 1` (`f_eq_card`). For fixed `(r, s)` with `0 < s < r` the
number of rectangles is `n⁴ W(r, s) + O(n³ / r)`, `W(r, s) = (3 r - s) / (12 r² (r + s))` (`G_est`, by telescoping
power sums). The sum of `W` over all pairs `0 < s < r ≤ N` is asymptotic to `(4 log 2 - 1) / 12 · log N`
(`A_lim`), and Moebius inversion with dominated convergence gives the factor `6 / π²` for coprime pairs (`B_lim`).
-/

namespace OMA.S_mo_352095_c2

/-! Step 2: power sums of truncated arithmetic progressions, and the inner sum. -/

theorem tel (g : ℕ → ℝ) (M q : ℝ) (hq : 0 ≤ q) (hM : 0 ≤ M) (hg : ∀ k : ℕ, g k = max (M - k * q) 0)
    (N : ℕ) (hN : M ≤ N * q) :
    (2 * q * ∑ k ∈ Finset.range N, g (k + 1) ≤ M ^ 2 ∧
      M ^ 2 ≤ 2 * q * (∑ k ∈ Finset.range N, g (k + 1) + M)) ∧
    (3 * q * ∑ k ∈ Finset.range N, g (k + 1) ^ 2 ≤ M ^ 3 ∧
      M ^ 3 ≤ 3 * q * (∑ k ∈ Finset.range N, g (k + 1) ^ 2 + M ^ 2)) ∧
    (4 * q * ∑ k ∈ Finset.range N, g (k + 1) ^ 3 ≤ M ^ 4 ∧
      M ^ 4 ≤ 4 * q * (∑ k ∈ Finset.range N, g (k + 1) ^ 3 + M ^ 3)) := by
  have h0 : g 0 = M := by rw [hg]; simp [hM]
  have hNz : g N = 0 := by rw [hg]; exact max_eq_right (by linarith)
  have hn : ∀ k, 0 ≤ g k := fun k => by rw [hg]; exact le_max_right _ _
  have hs : ∀ k, g (k + 1) ≤ g k ∧ g k - g (k + 1) ≤ q ∧ (g (k + 1) = 0 ∨ g k - g (k + 1) = q) := by
    intro k
    rw [hg, hg]; push_cast
    rcases le_total (M - k * q) 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; simp [hq]
    · rw [max_eq_left h]
      rcases le_total (M - (k + 1) * q) 0 with h' | h'
      · rw [max_eq_right h']; exact ⟨h, by linarith, Or.inl rfl⟩
      · rw [max_eq_left h']; exact ⟨by linarith, by linarith, Or.inr (by ring)⟩
  have main : ∀ p : ℕ, (∀ k, (p + 1) * q * g (k + 1) ^ p ≤ g k ^ (p + 1) - g (k + 1) ^ (p + 1) ∧
        g k ^ (p + 1) - g (k + 1) ^ (p + 1) ≤ (p + 1) * q * g k ^ p) → p ≠ 0 →
      ((p + 1) * q * ∑ k ∈ Finset.range N, g (k + 1) ^ p ≤ M ^ (p + 1) ∧
      M ^ (p + 1) ≤ (p + 1) * q * (∑ k ∈ Finset.range N, g (k + 1) ^ p + M ^ p)) := by
    intro p hp hp0
    have t : ∑ k ∈ Finset.range N, (g k ^ (p + 1) - g (k + 1) ^ (p + 1)) = M ^ (p + 1) := by
      rw [Finset.sum_range_sub', h0, hNz]; simp
    have t2 : ∑ k ∈ Finset.range N, g k ^ p = ∑ k ∈ Finset.range N, g (k + 1) ^ p + M ^ p := by
      have a := Finset.sum_range_succ (fun k => g k ^ p) N
      rw [Finset.sum_range_succ', h0, hNz, zero_pow hp0] at a
      linarith
    constructor
    · rw [← t, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => (hp k).1
    · rw [← t2, ← t, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => (hp k).2
  refine ⟨?_, ?_, ?_⟩
  · have := main 1 ?_ one_ne_zero
    · norm_num at this; exact this
    intro k
    obtain ⟨a, b, c⟩ := hs k
    have y := hn (k + 1)
    have x := hn k
    generalize g k = X at *
    generalize g (k + 1) = Y at *
    norm_num
    constructor
    · rcases c with c | c
      · subst c; nlinarith [sq_nonneg X]
      · rw [← c]; nlinarith [sq_nonneg (X - Y)]
    · nlinarith [mul_nonneg x (sub_nonneg.2 b), sq_nonneg (X - Y)]
  · have := main 2 ?_ two_ne_zero
    · norm_num at this; exact this
    intro k
    obtain ⟨a, b, c⟩ := hs k
    have y := hn (k + 1)
    have x := hn k
    generalize g k = X at *
    generalize g (k + 1) = Y at *
    norm_num
    have e : X ^ 3 - Y ^ 3 = (X - Y) * (X ^ 2 + X * Y + Y ^ 2) := by ring
    rw [e]
    have d : 0 ≤ X - Y := by linarith
    constructor
    · rcases c with c | c
      · subst c; simp; positivity
      · rw [← c]
        have := mul_nonneg d (show 0 ≤ X ^ 2 + X * Y - 2 * Y ^ 2 by nlinarith)
        linarith
    · have h1 : X ^ 2 + X * Y + Y ^ 2 ≤ 3 * X ^ 2 := by nlinarith
      have := mul_le_mul b h1 (by positivity) hq
      linarith
  · have := main 3 ?_ three_ne_zero
    · norm_num at this; exact this
    intro k
    obtain ⟨a, b, c⟩ := hs k
    have y := hn (k + 1)
    have x := hn k
    generalize g k = X at *
    generalize g (k + 1) = Y at *
    norm_num
    have e : X ^ 4 - Y ^ 4 = (X - Y) * (X ^ 3 + X ^ 2 * Y + X * Y ^ 2 + Y ^ 3) := by ring
    rw [e]
    have d : 0 ≤ X - Y := by linarith
    have i1 : Y ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ y a 3
    have i2 : Y ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ y a 2
    have j1 : X ^ 2 * Y ≤ X ^ 2 * X := mul_le_mul_of_nonneg_left a (sq_nonneg _)
    have j2 : X * Y ^ 2 ≤ X * X ^ 2 := mul_le_mul_of_nonneg_left i2 x
    have j3 : Y ^ 2 * Y ≤ X ^ 2 * Y := mul_le_mul_of_nonneg_right i2 y
    have j4 : Y * Y ^ 2 ≤ X * Y ^ 2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
    constructor
    · rcases c with c | c
      · subst c; simp; positivity
      · rw [← c]
        have := mul_nonneg d (show 0 ≤ X ^ 3 + X ^ 2 * Y + X * Y ^ 2 - 3 * Y ^ 3 by nlinarith)
        linarith
    · have h1 : X ^ 3 + X ^ 2 * Y + X * Y ^ 2 + Y ^ 3 ≤ 4 * X ^ 3 := by nlinarith
      have := mul_le_mul b h1 (by positivity) hq
      linarith

/-- Number of positions of the rectangles with sides `(a+1)(r,s)` and `(b+1)(-s,r)`, summed over `a, b`. -/
def G (n r s : ℕ) : ℕ := ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
  (n - ((a + 1) * r + (b + 1) * s)) * (n - ((a + 1) * s + (b + 1) * r))

theorem G_comm (n r s : ℕ) : G n r s = G n s r := by
  unfold G
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem G_le (n r s : ℕ) : G n r s ≤ n ^ 4 := by
  unfold G
  calc _ ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, n * n :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = n ^ 4 := by simp; ring

theorem split3 (n : ℕ) (h : ℕ → ℕ → ℕ) (hs : ∀ a b, h a b = h b a) (h0 : ∀ a b, n ≤ a → h a b = 0) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, h a b =
      2 * ∑ k ∈ Finset.range n, ∑ b ∈ Finset.range n, h (b + 1 + k) b + ∑ b ∈ Finset.range n, h b b := by
  have e1 : ∀ a ∈ Finset.range n, ∑ b ∈ Finset.range n, h a b =
      ∑ b ∈ Finset.range n, (if b < a then h a b else 0) +
      ∑ b ∈ Finset.range n, (if a < b then h a b else 0) + h a a := by
    intro a ha
    have : h a a = ∑ b ∈ Finset.range n, if a = b then h a b else 0 := by
      rw [Finset.sum_ite_eq, if_pos ha]
    rw [this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with c | c | c
    · simp [c, c.ne, c.le.not_gt]
    · simp [c]
    · simp [c, c.ne', c.le.not_gt]
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e2 : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, (if b < a then h a b else 0) =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, (if a < b then h a b else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs]
  have e3 : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, (if b < a then h a b else 0) =
      ∑ k ∈ Finset.range n, ∑ b ∈ Finset.range n, h (b + 1 + k) b := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range n) (t := Finset.range n)
      (f := fun k b => h (b + 1 + k) b)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb := Finset.mem_range.1 hb
    obtain ⟨m, rfl⟩ : ∃ m, n = b + 1 + m := ⟨n - (b + 1), by omega⟩
    rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range (b + 1)), zero_add]
    · rw [show b + 1 + m = m + (b + 1) by ring, Finset.sum_range_add (n := m),
        Finset.sum_eq_zero (s := Finset.range (b + 1)), add_zero]
      · exact Finset.sum_congr rfl fun k _ => by rw [if_pos (by omega)]
      · intro k _; exact h0 _ _ (by omega)
    · intro a ha; rw [if_neg]; have := Finset.mem_range.1 ha; omega
  rw [← e2, e3]; ring

/-- The main term of the inner sum. -/
noncomputable def W (r s : ℕ) : ℝ := (3 * r - s) / (12 * r ^ 2 * (r + s))

theorem cast_tsub (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left]; exact sub_nonneg.2 (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right]; · simp
    exact sub_nonpos.2 (by exact_mod_cast h)

/-- One summand of the inner sum, off the diagonal (`a = b + 1 + k`). -/
def hh (n r s k b : ℕ) : ℕ :=
  (n - ((b + 1 + k + 1) * r + (b + 1) * s)) * (n - ((b + 1 + k + 1) * s + (b + 1) * r))

/-- One summand of the inner sum, on the diagonal. -/
def dd (n r s b : ℕ) : ℕ :=
  (n - ((b + 1) * r + (b + 1) * s)) * (n - ((b + 1) * s + (b + 1) * r))

theorem G_split (n r s : ℕ) (hr0 : 0 < r) :
    (G n r s : ℝ) = 2 * ∑ k ∈ Finset.range n, ∑ b ∈ Finset.range n, (hh n r s k b : ℝ)
      + ∑ b ∈ Finset.range n, (dd n r s b : ℝ) := by
  have hsp := split3 n (fun a b => (n - ((a + 1) * r + (b + 1) * s)) * (n - ((a + 1) * s + (b + 1) * r)))
    (fun a b => by
      rw [mul_comm]; congr 2 <;> ring)
    (fun a b h => by
      rw [Nat.sub_eq_zero_of_le, zero_mul]
      nlinarith)
  have h2 : G n r s = 2 * ∑ k ∈ Finset.range n, ∑ b ∈ Finset.range n, hh n r s k b
      + ∑ b ∈ Finset.range n, dd n r s b := hsp
  rw [h2]; push_cast; rfl

theorem diag_est (n r s : ℕ) (hr0 : 0 < r) :
    ∑ b ∈ Finset.range n, (dd n r s b : ℝ) ≤ n ^ 3 / (3 * r) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = r + s := ⟨_, rfl⟩
  have hT1 : (r : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨-, ⟨d1, -⟩, -⟩ := tel (fun k => max ((n : ℝ) - k * T) 0) n T hT0.le hn0 (fun _ => rfl) n
    (by nlinarith)
  have : ∀ b : ℕ, (dd n r s b : ℝ) = max ((n : ℝ) - (b + 1 : ℕ) * T) 0 ^ 2 := by
    intro b
    unfold dd
    rw [Nat.cast_mul, cast_tsub, cast_tsub, sq]; push_cast; rw [hT]
    congr 2 <;> ring
  simp only [this]
  rw [le_div_iff₀ (by positivity)]
  have p : 0 ≤ ∑ b ∈ Finset.range n, max ((n : ℝ) - (b + 1 : ℕ) * T) 0 ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := mul_le_mul_of_nonneg_right hT1 p
  linarith

theorem hh_eq (n r s k b : ℕ) (hr : s < r) (x : ℝ) (hx : x = max ((n : ℝ) - (k + 1 : ℕ) * r) 0) :
    (hh n r s k b : ℝ) = max (x - (b + 1 : ℕ) * ((r : ℝ) + s)) 0 ^ 2 +
      ((k + 1 : ℕ) * ((r : ℝ) - s)) * max (x - (b + 1 : ℕ) * ((r : ℝ) + s)) 0 := by
  have hr' : (s : ℝ) < r := by exact_mod_cast hr
  have f1 : max ((n : ℝ) - ((b + 1 + k + 1) * r + (b + 1) * s : ℕ)) 0
      = max (x - (b + 1 : ℕ) * ((r : ℝ) + s)) 0 := by
    have p : (0 : ℝ) ≤ (b + 1 : ℕ) * ((r : ℝ) + s) := by positivity
    rw [hx]
    have q : (n : ℝ) - ((b + 1 + k + 1) * r + (b + 1) * s : ℕ)
      = ((n : ℝ) - (k + 1 : ℕ) * r) - (b + 1 : ℕ) * ((r : ℝ) + s) := by push_cast; ring
    rw [q]
    rcases le_total ((n : ℝ) - (k + 1 : ℕ) * r) 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [max_eq_left h]
  unfold hh
  rw [Nat.cast_mul, cast_tsub, cast_tsub, ← f1]
  have q : (n : ℝ) - ((b + 1 + k + 1) * s + (b + 1) * r : ℕ)
      = ((n : ℝ) - ((b + 1 + k + 1) * r + (b + 1) * s : ℕ)) + (k + 1 : ℕ) * ((r : ℝ) - s) := by
    push_cast; ring
  have p : (0 : ℝ) ≤ (k + 1 : ℕ) * ((r : ℝ) - s) := mul_nonneg (by positivity) (by linarith)
  rw [q]
  rcases le_total ((n : ℝ) - ((b + 1 + k + 1) * r + (b + 1) * s : ℕ)) 0 with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

theorem inner_est (n r s k : ℕ) (hr : s < r) (x : ℝ)
    (hx : x = max ((n : ℝ) - (k + 1 : ℕ) * r) 0) (T : ℝ) (hT : T = r + s) :
    (∑ b ∈ Finset.range n, (hh n r s k b : ℝ)
        ≤ x ^ 3 / (3 * T) + (r - s) / (2 * T * r) * (n * x ^ 2 - x ^ 3)) ∧
      x ^ 3 / (3 * T) + (r - s) / (2 * T * r) * (n * x ^ 2 - x ^ 3)
        - x ^ 2 - n * x ≤ ∑ b ∈ Finset.range n, (hh n r s k b : ℝ) := by
  have hr' : (s : ℝ) < r := by exact_mod_cast hr
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr0 : (0 : ℝ) < r := by linarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hT1 : (r : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hgp : 0 ≤ x := by rw [hx]; exact le_max_right _ _
  have hgle : x ≤ n := by
    rw [hx]; refine max_le ?_ hn0
    have : (0:ℝ) ≤ (k + 1 : ℕ) * r := by positivity
    linarith
  have hkgk : (k + 1 : ℕ) * r * x = (n - x) * x := by
    rw [hx]
    rcases max_cases ((n : ℝ) - (k + 1 : ℕ) * r) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> ring
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ b : ℕ, u b = max (x - b * T) 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨⟨d1, d2⟩, ⟨e1, e2⟩, -⟩ := tel u x T hT0.le hgp hu n (by nlinarith)
  have key : ∀ b : ℕ, (hh n r s k b : ℝ)
      = u (b + 1) ^ 2 + ((k + 1 : ℕ) * ((r : ℝ) - s)) * u (b + 1) := by
    intro b; rw [hh_eq n r s k b hr x hx, hu, hT]
  simp only [key]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  generalize ∑ b ∈ Finset.range n, u (b + 1) = S1 at *
  generalize ∑ b ∈ Finset.range n, u (b + 1) ^ 2 = S2 at *
  have hK0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  generalize ((k + 1 : ℕ) : ℝ) = K at *
  have hKd : 0 ≤ K * ((r : ℝ) - s) := mul_nonneg hK0 (by linarith)
  have v1 : S2 ≤ x ^ 3 / (3 * T) := by rw [le_div_iff₀ (by positivity)]; linarith
  have v2 : x ^ 3 / (3 * T) - x ^ 2 ≤ S2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have w1 : S1 ≤ x ^ 2 / (2 * T) := by rw [le_div_iff₀ (by positivity)]; linarith
  have w2 : x ^ 2 / (2 * T) - x ≤ S1 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have id : K * (r - s) * (x ^ 2 / (2 * T)) = (r - s) / (2 * T * r) * (n * x ^ 2 - x ^ 3) := by
    field_simp
    linear_combination ((r : ℝ) - s) * x * hkgk
  have hKx : K * (r - s) * x ≤ n * x := by
    have : K * r * x ≤ n * x := by rw [hkgk]; nlinarith
    have : 0 ≤ K * s * x := by positivity
    linarith
  rw [← id]
  constructor
  · have := mul_le_mul_of_nonneg_left w1 hKd
    linarith
  · have := mul_le_mul_of_nonneg_left w2 hKd
    linarith

theorem G_est (n r s : ℕ) (hr : s < r) :
    |(G n r s : ℝ) - n ^ 4 * W r s| ≤ 4 * n ^ 3 / r := by
  have hs' : (0 : ℝ) ≤ s := by positivity
  have hr' : (s : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr0 : (0 : ℝ) < r := by linarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = r + s := ⟨_, rfl⟩
  have hT1 : (r : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ k : ℕ, g k = max ((n : ℝ) - k * r) 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := tel g n r hr0.le hn0 hg n (by nlinarith)
  have hdiag := diag_est n r s (by omega)
  have hdiag0 : 0 ≤ ∑ b ∈ Finset.range n, (dd n r s b : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hin := fun k => inner_est n r s k hr (g (k + 1)) (hg (k + 1)) T hT
  have up := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => (hin k).1
  have lo := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => (hin k).2
  rw [G_split n r s (by omega)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at up lo
  set S1 := ∑ k ∈ Finset.range n, g (k + 1)
  set S2 := ∑ k ∈ Finset.range n, g (k + 1) ^ 2
  set S3 := ∑ k ∈ Finset.range n, g (k + 1) ^ 3
  set X := ∑ k ∈ Finset.range n, ∑ b ∈ Finset.range n, (hh n r s k b : ℝ)
  set Y := ∑ b ∈ Finset.range n, (dd n r s b : ℝ)
  have m1 : S1 ≤ n ^ 2 / (2 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have m2 : S2 ≤ n ^ 3 / (3 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have m2' : n ^ 3 / (3 * r) - n ^ 2 ≤ S2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have m3 : S3 ≤ n ^ 4 / (4 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have m3' : n ^ 4 / (4 * r) - n ^ 3 ≤ S3 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have hc0 : 0 ≤ ((r : ℝ) - s) / (2 * T * r) := div_nonneg (by linarith) (by positivity)
  have hc1 : ((r : ℝ) - s) / (2 * T * r) ≤ 1 / (2 * r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hW : (n : ℝ) ^ 4 * W r s = 2 * (n ^ 4 / (4 * r) / (3 * T) +
      (r - s) / (2 * T * r) * (n * (n ^ 3 / (3 * r)) - n ^ 4 / (4 * r))) := by
    unfold W; subst hT; field_simp; ring
  rw [hW]
  generalize ((r : ℝ) - s) / (2 * T * r) = c at *
  have n3 : (0 : ℝ) ≤ n ^ 3 := by positivity
  have z1 : S3 / (3 * T) ≤ n ^ 4 / (4 * r) / (3 * T) := by gcongr
  have z2 : n ^ 4 / (4 * r) / (3 * T) - n ^ 3 / (3 * r) ≤ S3 / (3 * T) := by
    have : (n ^ 4 / (4 * r) - n ^ 3) / (3 * T) ≤ S3 / (3 * T) := by gcongr
    rw [sub_div] at this
    have : (n : ℝ) ^ 3 / (3 * T) ≤ n ^ 3 / (3 * r) := by gcongr
    linarith
  have z3 : c * (n * S2 - S3) ≤ c * (n * (n ^ 3 / (3 * r)) - n ^ 4 / (4 * r)) + n ^ 3 / (2 * r) := by
    have h1 : n * S2 - S3 ≤ n * (n ^ 3 / (3 * r)) - n ^ 4 / (4 * r) + n ^ 3 := by
      have := mul_le_mul_of_nonneg_left m2 hn0
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc0
    have h3 := mul_le_mul_of_nonneg_right hc1 n3
    have h4 : 1 / (2 * (r : ℝ)) * n ^ 3 = n ^ 3 / (2 * r) := by ring
    linarith
  have z4 : c * (n * (n ^ 3 / (3 * r)) - n ^ 4 / (4 * r)) - n ^ 3 / (2 * r) ≤ c * (n * S2 - S3) := by
    have h1 : n * (n ^ 3 / (3 * r)) - n ^ 4 / (4 * r) - n ^ 3 ≤ n * S2 - S3 := by
      have := mul_le_mul_of_nonneg_left m2' hn0
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc0
    have h3 := mul_le_mul_of_nonneg_right hc1 n3
    have h4 : 1 / (2 * (r : ℝ)) * n ^ 3 = n ^ 3 / (2 * r) := by ring
    linarith
  have z5 : n * S1 ≤ n ^ 3 / (2 * r) := by
    have := mul_le_mul_of_nonneg_left m1 hn0
    have h4 : (n : ℝ) * (n ^ 2 / (2 * r)) = n ^ 3 / (2 * r) := by ring
    linarith
  have u1 : (n : ℝ) ^ 3 / (3 * r) = n ^ 3 / r / 3 := by field_simp
  have u2 : (n : ℝ) ^ 3 / (2 * r) = n ^ 3 / r / 2 := by field_simp
  have u3 : 4 * (n : ℝ) ^ 3 / r = 4 * (n ^ 3 / r) := by ring
  have u4 : 0 ≤ (n : ℝ) ^ 3 / r := by positivity
  rw [u3]
  rw [u1] at hdiag m2 z2
  rw [u2] at z3 z4 z5
  rw [abs_le]
  constructor <;> linarith

/-! Steps 3 to 5: the sum of the main terms over coprime pairs. -/

section Limits
open Filter Topology Asymptotics

theorem h_sub : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1)) - Real.log n) atTop
    (𝓝 Real.eulerMascheroniConstant) := by
  refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
  congr 1
  unfold harmonic
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [one_div]

/-- `W` on the pairs `0 < s < r`, zero elsewhere. -/
noncomputable def w (r s : ℕ) : ℝ := if 0 < s ∧ s < r then W r s else 0

noncomputable def A (N : ℕ) : ℝ := ∑ r ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1), w r s

noncomputable def B (N : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1), if Nat.Coprime r s then w r s else 0

theorem w_nonneg (r s : ℕ) : 0 ≤ w r s := by
  unfold w W
  split_ifs with h
  · have : (s : ℝ) < r := by exact_mod_cast h.2
    have : (0 : ℝ) ≤ s := by positivity
    exact div_nonneg (by linarith) (by positivity)
  · exact le_rfl

theorem A_mono : Monotone A := by
  intro a b h
  have hh : Finset.range (a + 1) ⊆ Finset.range (b + 1) := Finset.range_mono (by omega)
  unfold A
  calc _ ≤ ∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (b + 1), w r s :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg hh fun _ _ _ => w_nonneg _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hh fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => w_nonneg _ _

theorem A_nonneg (N : ℕ) : 0 ≤ A N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w_nonneg _ _

theorem A_eq (N : ℕ) : A N = ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range m, W (m + 1) (s + 1) := by
  unfold A
  rw [Finset.sum_range_succ', Finset.sum_eq_zero (s := Finset.range (N + 1)) (f := fun s => w 0 s)
    (fun s _ => by simp [w]), add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm := Finset.mem_range.1 hm
  rw [Finset.sum_range_succ']
  have z : w (m + 1) 0 = 0 := by simp [w]
  rw [z, add_zero]
  obtain ⟨k, rfl⟩ : ∃ k, N = m + k := ⟨N - m, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range k), add_zero]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have := Finset.mem_range.1 hs
    unfold w; rw [if_pos (by omega)]
  · intro s _; unfold w; rw [if_neg (by omega)]

theorem y_lim : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * ∑ s ∈ Finset.range m, W (m + 1) (s + 1)) atTop
    (𝓝 ((4 * Real.log 2 - 1) / 12)) := by
  have t1 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have e : ∀ m : ℕ, ((m : ℝ) + 1) * ∑ s ∈ Finset.range m, W (m + 1) (s + 1) =
      (4 * (((∑ i ∈ Finset.range (m + 1 + m), (1 : ℝ) / (i + 1)) - Real.log (m + 1 + m : ℕ))
        - ((∑ i ∈ Finset.range (m + 1), (1 : ℝ) / (i + 1)) - Real.log (m + 1 : ℕ))
        + Real.log (2 - 1 / ((m : ℝ) + 1))) - (1 - 1 / ((m : ℝ) + 1))) / 12 := by
    intro m
    have l : Real.log (2 - 1 / ((m : ℝ) + 1)) = Real.log (m + 1 + m : ℕ) - Real.log (m + 1 : ℕ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; push_cast; field_simp; ring
    rw [l, Finset.sum_range_add (n := m + 1)]
    have p : ∀ s : ℕ, ((m : ℝ) + 1) * W (m + 1) (s + 1)
        = (4 * (1 / (((m + 1 + s : ℕ) : ℝ) + 1)) - 1 / ((m : ℝ) + 1)) / 12 := by
      intro s; unfold W; push_cast; field_simp; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ => p s, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have q : (m : ℝ) * (1 / ((m : ℝ) + 1)) = 1 - 1 / ((m : ℝ) + 1) := by field_simp; ring
    rw [q]; ring
  simp only [e]
  have a1 := h_sub.comp (tendsto_atTop_mono (fun m : ℕ => (by omega : m ≤ m + 1 + m)) tendsto_id)
  have a2 := h_sub.comp (tendsto_add_atTop_nat 1)
  have a3 : Tendsto (fun m : ℕ => Real.log (2 - 1 / ((m : ℝ) + 1))) atTop (𝓝 (Real.log 2)) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).sub t1
    rw [sub_zero] at this
    exact this.log two_ne_zero
  have := ((((a1.sub a2).add a3).const_mul 4).sub ((tendsto_const_nhds (x := (1 : ℝ))).sub t1)).div_const 12
  rw [show (4 * Real.log 2 - 1) / 12 = (4 * (Real.eulerMascheroniConstant - Real.eulerMascheroniConstant
    + Real.log 2) - (1 - 0)) / 12 by ring]
  exact this

theorem logN : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem h_div : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1)) / Real.log n) atTop
    (𝓝 1) := by
  have := (h_sub.div_atTop logN).add_const 1
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [logN.eventually_gt_atTop 0] with n hn
  field_simp; ring

theorem A_lim : Tendsto (fun N : ℕ => A N / Real.log N) atTop (𝓝 ((4 * Real.log 2 - 1) / 12)) := by
  set K := (4 * Real.log 2 - 1) / 12
  have o : (fun m : ℕ => ∑ s ∈ Finset.range m, W (m + 1) (s + 1) - K * (1 / ((m : ℝ) + 1)))
      =o[atTop] fun m : ℕ => (1 : ℝ) / (m + 1) := by
    rw [isLittleO_iff_tendsto' (Eventually.of_forall fun m h => absurd h (by positivity))]
    have := y_lim.sub_const K
    rw [sub_self] at this
    refine this.congr fun m => ?_
    field_simp
  have hh : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1)) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have s := (o.sum_range (fun m => by positivity) hh).tendsto_div_nhds_zero
  have t := (s.mul h_div).add (h_div.const_mul K)
  rw [zero_mul, zero_add, mul_one] at t
  refine t.congr' ?_
  filter_upwards [logN.eventually_gt_atTop 0, hh.eventually_gt_atTop 0] with n h1 h2
  rw [A_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp; ring

theorem sum_mult (N d : ℕ) (hd : 0 < d) (F : ℕ → ℝ) :
    ∑ r ∈ Finset.range (N + 1), (if d ∣ r then F r else 0) =
      ∑ r ∈ Finset.range (N / d + 1), F (d * r) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun r _ => d * r) ?_ ?_ ?_ ?_
  · intro r hr
    have := Finset.mem_range.1 hr
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, dvd_mul_right _ _⟩
    have h2 : r ≤ N / d := by omega
    have := (Nat.le_div_iff_mul_le hd).1 h2
    rw [mul_comm] at this; omega
  · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hd h
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨h1, k, rfl⟩ := hb
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_range]
    have : k ≤ N / d := (Nat.le_div_iff_mul_le hd).2 (by rw [mul_comm]; omega)
    omega
  · intro _ _; rfl

theorem mu_sum (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius) (x := n)
  rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h
  exact_mod_cast h.symm

theorem w_mul (d r s : ℕ) (hd : 0 < d) : w (d * r) (d * s) = ((d : ℝ) ^ 2)⁻¹ * w r s := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold w
  by_cases h : 0 < s ∧ s < r
  · rw [if_pos h, if_pos ⟨Nat.mul_pos hd h.1, Nat.mul_lt_mul_of_pos_left h.2 hd⟩]
    have hr : (0 : ℝ) < r := by exact_mod_cast h.1.trans h.2
    have hs : (0 : ℝ) < s := by exact_mod_cast h.1
    unfold W; push_cast; field_simp
  · rw [if_neg h, if_neg, mul_zero]
    rintro ⟨a, b⟩
    exact h ⟨Nat.pos_of_mul_pos_left a, lt_of_mul_lt_mul_left b (Nat.zero_le _)⟩

theorem B_eq (N : ℕ) : B N = ∑ d ∈ Finset.Icc 1 N,
    (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) ^ 2)⁻¹ * A (N / d) := by
  have p : ∀ r ∈ Finset.range (N + 1), ∀ s ∈ Finset.range (N + 1),
      (if Nat.Coprime r s then w r s else 0) =
      ∑ d ∈ Finset.Icc 1 N, if d ∣ r then (if d ∣ s then
        (ArithmeticFunction.moebius d : ℝ) * w r s else 0) else 0 := by
    intro r hr s _
    have hr := Finset.mem_range.1 hr
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · simp [w]
    have hg : Nat.gcd r s ≠ 0 := (Nat.gcd_pos_of_pos_left s h0).ne'
    have e : (Finset.Icc 1 N).filter (fun d => d ∣ r ∧ d ∣ s) = (Nat.gcd r s).divisors := by
      ext d
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, hg⟩
      · rintro ⟨h, _⟩
        have := Nat.le_of_dvd h0 h.1
        have := Nat.pos_of_dvd_of_pos h.1 h0
        exact ⟨by omega, h⟩
    simp only [← ite_and]
    rw [← Finset.sum_filter, e, ← Finset.sum_mul, mu_sum, ite_mul, one_mul, zero_mul]
  unfold B
  rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl (p r hr)]
  simp only [Finset.sum_comm (s := Finset.range (N + 1)) (t := Finset.Icc 1 N)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd := (Finset.mem_Icc.1 hd).1
  have q : ∀ r ∈ Finset.range (N + 1), (∑ s ∈ Finset.range (N + 1), if d ∣ r then (if d ∣ s then
        (ArithmeticFunction.moebius d : ℝ) * w r s else 0) else 0) =
      if d ∣ r then ∑ s ∈ Finset.range (N / d + 1), (ArithmeticFunction.moebius d : ℝ) * w r (d * s)
        else 0 := by
    intro r _
    split_ifs
    · exact sum_mult N d hd (fun s => (ArithmeticFunction.moebius d : ℝ) * w r s)
    · simp
  rw [Finset.sum_congr rfl q, sum_mult N d hd (fun r => ∑ s ∈ Finset.range (N / d + 1),
    (ArithmeticFunction.moebius d : ℝ) * w r (d * s))]
  unfold A
  simp only [w_mul d _ _ hd, Finset.mul_sum, mul_assoc]

theorem A_div_lim (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => A (N / d) / Real.log N) atTop (𝓝 ((4 * Real.log 2 - 1) / 12)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have m : Tendsto (fun N : ℕ => N / d) atTop atTop := Nat.tendsto_div_const_atTop hd.ne'
  have m' : Tendsto (fun N : ℕ => (N : ℝ) / d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hd'
  have r1 : Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / ((N : ℝ) / d)) atTop (𝓝 1) := by
    refine (tendsto_nat_floor_div_atTop.comp m').congr fun N => ?_
    simp only [Function.comp, Nat.floor_div_natCast, Nat.floor_natCast]
  have r2 := r1.log one_ne_zero
  have r3 : Tendsto (fun N : ℕ => Real.log (N / d : ℕ) / Real.log N) atTop (𝓝 1) := by
    have := ((r2.sub_const (Real.log d)).div_atTop logN).add_const 1
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [logN.eventually_gt_atTop 0, m.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with N h1 h2 h3
    have h2' : (0 : ℝ) < (N / d : ℕ) := by exact_mod_cast h2
    have h3' : (0 : ℝ) < N := by exact_mod_cast h3
    rw [Real.log_div h2'.ne' (by positivity), Real.log_div h3'.ne' hd'.ne']
    field_simp; ring
  have := (A_lim.comp m).mul r3
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [(logN.comp m).eventually_gt_atTop 0] with N h1
  simp only [Function.comp] at h1 ⊢
  field_simp

theorem mu_tsum : ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) ^ 2)⁻¹ = 6 / Real.pi ^ 2 := by
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at h1
  have h2 : LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 =
      ((∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    unfold LSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn]
      push_cast
      rw [div_eq_mul_inv]; norm_cast
  rw [h2] at h1
  have h3 : Real.pi ^ 2 / 6 * ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) ^ 2)⁻¹ = 1 := by
    exact_mod_cast h1
  have := Real.pi_pos
  field_simp at h3 ⊢
  linarith

theorem B_lim : Tendsto (fun N : ℕ => B N / Real.log N) atTop
    (𝓝 (6 / Real.pi ^ 2 * ((4 * Real.log 2 - 1) / 12))) := by
  set K := (4 * Real.log 2 - 1) / 12 with hK
  have e : ∀ N : ℕ, B N / Real.log N = ∑' d : ℕ,
      (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) ^ 2)⁻¹ * (A (N / d) / Real.log N) := by
    intro N
    rw [B_eq, Finset.sum_div, tsum_eq_sum (s := Finset.Icc 1 N)]
    · exact Finset.sum_congr rfl fun d _ => by rw [mul_div_assoc]
    · intro d hd
      rw [Finset.mem_Icc] at hd
      rcases Nat.eq_zero_or_pos d with rfl | h0
      · simp
      · rw [Nat.div_eq_of_lt (by omega)]; simp [A, w]
  simp only [e]
  rw [← mu_tsum, ← tsum_mul_right]
  have hs : Summable fun d : ℕ => (K + 1) * ((d : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.2 one_lt_two).mul_left _
  refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | h0
    · simp
    · exact (A_div_lim d h0).const_mul _
  · filter_upwards [A_lim.eventually_lt_const (lt_add_one K), logN.eventually_gt_atTop 0] with N h1 h2 d
    have m : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have a : A (N / d) / Real.log N ≤ K + 1 :=
      (div_le_div_of_nonneg_right (A_mono (Nat.div_le_self N d)) h2.le).trans h1.le
    have a0 : 0 ≤ A (N / d) / Real.log N := div_nonneg (A_nonneg _) h2.le
    have i : (0 : ℝ) ≤ ((d : ℝ) ^ 2)⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg i, abs_of_nonneg a0, mul_comm (K + 1)]
    exact mul_le_mul (mul_le_of_le_one_left i m) a a0 i

end Limits

/-! Step 1: the count. -/

/-- The rectangle with lowest vertex `(i, j)` and sides `(X, Y)`, `(-Z, V)`. -/
def vert (i j X Y Z V : ℤ) : Finset (ℤ × ℤ) :=
  {(i, j), (i + X, j + Y), (i + X - Z, j + Y + V), (i - Z, j + V)}

theorem mem_vert (i j X Y Z V a b : ℤ) : (a, b) ∈ vert i j X Y Z V ↔
    (a = i ∧ b = j) ∨ (a = i + X ∧ b = j + Y) ∨ (a = i + X - Z ∧ b = j + Y + V) ∨
      (a = i - Z ∧ b = j + V) := by
  unfold vert
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

theorem vert_inj (i j X Y Z V i' j' X' Y' Z' V' : ℤ) (hX : 0 < X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hV : 0 < V)
    (hX' : 0 < X') (hY' : 0 ≤ Y') (hZ' : 0 ≤ Z') (hV' : 0 < V')
    (h : vert i j X Y Z V = vert i' j' X' Y' Z' V') :
    i = i' ∧ j = j' ∧ X = X' ∧ Y = Y' ∧ Z = Z' ∧ V = V' := by
  have a1 : (i, j) ∈ vert i' j' X' Y' Z' V' := by rw [← h, mem_vert]; omega
  have a2 : (i', j') ∈ vert i j X Y Z V := by rw [h, mem_vert]; omega
  have a3 : (i + X, j + Y) ∈ vert i' j' X' Y' Z' V' := by rw [← h, mem_vert]; omega
  have a4 : (i + X - Z, j + Y + V) ∈ vert i' j' X' Y' Z' V' := by rw [← h, mem_vert]; omega
  have a5 : (i - Z, j + V) ∈ vert i' j' X' Y' Z' V' := by rw [← h, mem_vert]; omega
  rw [mem_vert] at a1 a2 a3 a4 a5
  have e1 : i = i' ∧ j = j' := by clear a3 a4 a5; omega
  obtain ⟨rfl, rfl⟩ := e1
  clear a1 a2
  have e2 : X = X' ∧ Y = Y' := by omega
  obtain ⟨rfl, rfl⟩ := e2
  omega

/-- Parameters `((r, s), (a, b), (i, j))`: sides `(a+1)(r, s)` and `(b+1)(-s, r)`, lowest vertex `(i, j)`. -/
def D (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ (Finset.range n ×ˢ Finset.range n) ×ˢ
    (Finset.range n ×ˢ Finset.range n)).filter fun t =>
    (Nat.Coprime t.1.1 t.1.2 ∧ 0 < t.1.1) ∧
    ((t.2.1.2 + 1) * t.1.2 ≤ t.2.2.1 ∧ t.2.2.1 + (t.2.1.1 + 1) * t.1.1 < n) ∧
      t.2.2.2 + ((t.2.1.1 + 1) * t.1.2 + (t.2.1.2 + 1) * t.1.1) < n

theorem mem_D (n r s a b i j : ℕ) : ((r, s), (a, b), (i, j)) ∈ D n ↔
    ((r < n + 1 ∧ s < n + 1) ∧ (a < n ∧ b < n) ∧ i < n ∧ j < n) ∧
    (Nat.Coprime r s ∧ 0 < r) ∧ ((b + 1) * s ≤ i ∧ i + (a + 1) * r < n) ∧
      j + ((a + 1) * s + (b + 1) * r) < n := by
  unfold D
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]

theorem D_card (n : ℕ) : (D n).card = ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
    if Nat.Coprime r s ∧ 0 < r then G n r s else 0 := by
  unfold D
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : Nat.Coprime r s ∧ 0 < r
  · rw [if_pos h, Finset.sum_product, Finset.sum_product]
    unfold G
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.card_filter]
    have : (Finset.range n ×ˢ Finset.range n).filter (fun x : ℕ × ℕ =>
        (Nat.Coprime r s ∧ 0 < r) ∧ ((b + 1) * s ≤ x.1 ∧ x.1 + (a + 1) * r < n) ∧ x.2 + ((a + 1) * s + (b + 1) * r) < n) =
        Finset.Ico ((b + 1) * s) (n - (a + 1) * r) ×ˢ Finset.range (n - ((a + 1) * s + (b + 1) * r)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      rw [and_iff_right h]
      omega
    rw [this, Finset.card_product, Nat.card_Ico, Finset.card_range, Nat.sub_sub]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun x _ => if_neg fun hh => h hh.1

def par (p u v : ℤ × ℤ) : Finset (ℤ × ℤ) := {p, p + u, p + u + v, p + v}

theorem par_swap (p u v : ℤ × ℤ) : par p u v = par p v u := by
  unfold par
  rw [show p + v + u = p + u + v by abel]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem par_neg (p u v : ℤ × ℤ) : par p u v = par (p + u) (-u) v := by
  unfold par
  rw [show p + u + -u = p by abel]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Direction in the half-open upper half-plane. -/
def Up (u : ℤ × ℤ) : Prop := 0 < u.2 ∨ (u.2 = 0 ∧ 0 < u.1)

theorem up_or (u : ℤ × ℤ) (h : u ≠ 0) : Up u ∨ Up (-u) := by
  obtain ⟨x, y⟩ := u
  have : ¬ (x = 0 ∧ y = 0) := fun h' => h (by rw [h'.1, h'.2]; rfl)
  simp only [Up, Prod.neg_mk]
  omega

theorem normal_aux (p u v : ℤ × ℤ) (hu : Up u) (hv : Up v) (h : u.1 * v.1 + u.2 * v.2 = 0)
    (hu1 : 0 < u.1) : ∃ i j X Y Z V : ℤ, par p u v = vert i j X Y Z V ∧
      0 < X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 < V ∧ X * Z = Y * V := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  obtain ⟨p1, p2⟩ := p
  simp only [Up] at *
  have h2 : 0 ≤ u2 := by omega
  have h3 : 0 ≤ v2 := by omega
  have h4 : v1 ≤ 0 := by
    by_contra hc
    have := mul_pos hu1 (not_le.1 hc)
    have := mul_nonneg h2 h3
    omega
  refine ⟨p1, p2, u1, u2, -v1, v2, ?_, hu1, h2, by omega, by omega, by linarith⟩
  unfold par vert
  simp [add_assoc]

theorem normal (S : Finset (ℤ × ℤ)) (h : IsRectangle S) : ∃ i j X Y Z V : ℤ, S = vert i j X Y Z V ∧
      0 < X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 < V ∧ X * Z = Y * V := by
  obtain ⟨P, Q, R, T, rfl, h1, h2, h3, h4⟩ := h
  have e : ({P, Q, R, T} : Finset (ℤ × ℤ)) = par P (Q - P) (T - P) := by
    unfold par
    rw [show P + (Q - P) = Q by abel, show P + (T - P) = T by abel, ← h3, show Q + (R - Q) = R by abel]
  rw [e]
  have hu0 : Q - P ≠ 0 := sub_ne_zero.2 h1.symm
  have hv0 : T - P ≠ 0 := sub_ne_zero.2 h2.symm
  have h5 : (Q - P).1 * (T - P).1 + (Q - P).2 * (T - P).2 = 0 := h4
  clear e h1 h2 h3 h4
  generalize Q - P = u at *
  generalize T - P = v at *
  have s1 : ∃ p u', par P u v = par p u' v ∧ Up u' ∧ u'.1 * v.1 + u'.2 * v.2 = 0 := by
    rcases up_or u hu0 with h | h
    · exact ⟨P, u, rfl, h, h5⟩
    · exact ⟨P + u, -u, par_neg _ _ _, h, by simp only [Prod.fst_neg, Prod.snd_neg]; linarith⟩
  obtain ⟨p, u', e1, hu, h6⟩ := s1
  have s2 : ∃ p' v', par p u' v = par p' u' v' ∧ Up v' ∧ u'.1 * v'.1 + u'.2 * v'.2 = 0 := by
    rcases up_or v hv0 with h | h
    · exact ⟨p, v, rfl, h, h6⟩
    · exact ⟨p + v, -v, by rw [par_swap, par_neg, par_swap], h, by
        simp only [Prod.fst_neg, Prod.snd_neg]; linarith⟩
  obtain ⟨p', v', e2, hv, h7⟩ := s2
  rw [e1, e2]
  by_cases hu1 : 0 < u'.1
  · exact normal_aux _ _ _ hu hv h7 hu1
  · rw [par_swap]
    refine normal_aux _ _ _ hv hu (by linarith) ?_
    by_contra hc
    unfold Up at hu hv
    have a1 : 0 < u'.2 := by omega
    have a2 : 0 < v'.2 := by omega
    have := mul_pos a1 a2
    have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hu1) (not_lt.1 hc)
    omega

theorem vert_rect (i j X Y Z V : ℤ) (hX : 0 < X) (hV : 0 < V) (h : X * Z = Y * V) :
    IsRectangle (vert i j X Y Z V) := by
  refine ⟨(i, j), (i + X, j + Y), (i + X - Z, j + Y + V), (i - Z, j + V), rfl, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Prod.fst h; simp only at this; omega
  · intro h; have := congrArg Prod.snd h; simp only at this; omega
  · ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  · simp only; linear_combination -h

theorem mem_grid (n : ℕ) (a b : ℤ) : (a, b) ∈ grid n ↔ (0 ≤ a ∧ a < n) ∧ 0 ≤ b ∧ b < n := by
  unfold grid; simp only [Finset.mem_product, Finset.mem_Ico]

theorem mem_rectangles (n : ℕ) (S : Finset (ℤ × ℤ)) :
    S ∈ rectangles n ↔ S ⊆ grid n ∧ IsRectangle S := by
  unfold rectangles
  simp only [Finset.mem_filter, Finset.mem_powerset]

theorem f_eq_card (n : ℕ) : f n = (D n).card := by
  symm
  unfold f
  refine Finset.card_bij (fun t _ => vert t.2.2.1 t.2.2.2 (((t.2.1.1 + 1) * t.1.1 : ℕ))
    ((t.2.1.1 + 1) * t.1.2 : ℕ) ((t.2.1.2 + 1) * t.1.2 : ℕ) ((t.2.1.2 + 1) * t.1.1 : ℕ)) ?_ ?_ ?_
  · rintro ⟨⟨r, s⟩, ⟨a, b⟩, i, j⟩ ht
    rw [mem_D] at ht
    obtain ⟨-, ⟨hc, hr⟩, ⟨h1, h2⟩, h3⟩ := ht
    have p1 : 0 < (a + 1) * r := by positivity
    have p2 : 0 < (b + 1) * r := by positivity
    have p3 : (a + 1) * r * ((b + 1) * s) = (a + 1) * s * ((b + 1) * r) := by ring
    simp only
    generalize (a + 1) * r = X at *
    generalize (a + 1) * s = Y at *
    generalize (b + 1) * s = Z at *
    generalize (b + 1) * r = V at *
    rw [mem_rectangles]
    refine ⟨?_, vert_rect _ _ _ _ _ _ (by omega) (by omega) (by exact_mod_cast p3)⟩
    rintro ⟨x, y⟩ hx
    rw [mem_vert] at hx
    rw [mem_grid]
    omega
  · rintro ⟨⟨r, s⟩, ⟨a, b⟩, i, j⟩ ht ⟨⟨r', s'⟩, ⟨a', b'⟩, i', j'⟩ ht' h
    rw [mem_D] at ht ht'
    obtain ⟨-, ⟨hc, hr⟩, -⟩ := ht
    obtain ⟨-, ⟨hc', hr'⟩, -⟩ := ht'
    simp only at h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := vert_inj _ _ _ _ _ _ _ _ _ _ _ _
      (by exact_mod_cast (by positivity : 0 < (a + 1) * r)) (by positivity) (by positivity)
      (by exact_mod_cast (by positivity : 0 < (b + 1) * r))
      (by exact_mod_cast (by positivity : 0 < (a' + 1) * r')) (by positivity) (by positivity)
      (by exact_mod_cast (by positivity : 0 < (b' + 1) * r')) h
    have e1 : i = i' := by exact_mod_cast e1
    have e2 : j = j' := by exact_mod_cast e2
    have e3 : (a + 1) * r = (a' + 1) * r' := by exact_mod_cast e3
    have e4 : (a + 1) * s = (a' + 1) * s' := by exact_mod_cast e4
    have e6 : (b + 1) * r = (b' + 1) * r' := by exact_mod_cast e6
    have ga : a + 1 = a' + 1 := by
      have := Nat.gcd_mul_left (a + 1) r s
      rw [e3, e4, Nat.gcd_mul_left, hc, hc'] at this
      omega
    rw [ga] at e3 e4
    have er : r = r' := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) e3
    have es : s = s' := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) e4
    subst er es
    have gb := Nat.eq_of_mul_eq_mul_right hr e6
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    rw [e1, e2]
  · intro S hS
    rw [mem_rectangles] at hS
    obtain ⟨hsub, hR⟩ := hS
    obtain ⟨i, j, X, Y, Z, V, rfl, hX, hY, hZ, hV, hXV⟩ := normal S hR
    have m1 := hsub ((mem_vert i j X Y Z V i j).2 (by omega))
    have m2 := hsub ((mem_vert i j X Y Z V (i + X) (j + Y)).2 (by omega))
    have m3 := hsub ((mem_vert i j X Y Z V (i + X - Z) (j + Y + V)).2 (by omega))
    have m4 := hsub ((mem_vert i j X Y Z V (i - Z) (j + V)).2 (by omega))
    rw [mem_grid] at m1 m2 m3 m4
    lift X to ℕ using hX.le
    lift Y to ℕ using hY
    lift Z to ℕ using hZ
    lift V to ℕ using hV.le
    lift i to ℕ using m1.1.1
    lift j to ℕ using m1.2.1
    have hX : 0 < X := by exact_mod_cast hX
    have hV : 0 < V := by exact_mod_cast hV
    have hXV : X * Z = Y * V := by exact_mod_cast hXV
    obtain ⟨r, s, hc, h1, h2⟩ := Nat.exists_coprime X Y
    have hg : 0 < Nat.gcd X Y := Nat.gcd_pos_of_pos_left _ hX
    generalize Nat.gcd X Y = g at *
    subst h1 h2
    have hr : 0 < r := Nat.pos_of_mul_pos_right hX
    have h3 : r * Z = s * V := by
      refine Nat.eq_of_mul_eq_mul_left hg ?_
      linarith
    obtain ⟨b, rfl⟩ : r ∣ V := hc.dvd_of_dvd_mul_left ⟨Z, h3.symm⟩
    have h4 : Z = b * s := by
      refine Nat.eq_of_mul_eq_mul_left hr ?_
      rw [h3]; ring
    subst h4
    have hb : 0 < b := Nat.pos_of_mul_pos_left hV
    obtain ⟨a, rfl⟩ : ∃ a, g = a + 1 := ⟨g - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have q1 : r * (a + 1) = (a + 1) * r := mul_comm _ _
    have q2 : s * (a + 1) = (a + 1) * s := mul_comm _ _
    have q3 : r * (b + 1) = (b + 1) * r := mul_comm _ _
    have l1 : r ≤ (a + 1) * r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have l2 : s ≤ (a + 1) * s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have l3 : a + 1 ≤ (a + 1) * r := Nat.le_mul_of_pos_right _ hr
    have l4 : b + 1 ≤ (b + 1) * r := Nat.le_mul_of_pos_right _ hr
    refine ⟨((r, s), (a, b), (i, j)), ?_, by simp only [q1, q2, q3]⟩
    rw [mem_D]
    refine ⟨?_, ⟨hc, hr⟩, ?_⟩
    · omega
    · omega

/-! Step 6: assembly. -/

/-- The contribution of the slopes strictly between 0 and 1. -/
def C (n : ℕ) : ℕ := ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
  if Nat.Coprime r s then (if 0 < s ∧ s < r then G n r s else 0) else 0

theorem f_eq (n : ℕ) (hn : 0 < n) : f n = 2 * C n + G n 1 0 + G n 1 1 := by
  rw [f_eq_card, D_card]
  have p : ∀ r s : ℕ, (if Nat.Coprime r s ∧ 0 < r then G n r s else 0) =
      (if Nat.Coprime r s then (if 0 < s ∧ s < r then G n r s else 0) else 0) +
      (if Nat.Coprime s r then (if 0 < r ∧ r < s then G n s r else 0) else 0) +
      (if r = 1 then (if s = 0 then G n 1 0 else 0) else 0) +
      (if r = 1 then (if s = 1 then G n 1 1 else 0) else 0) := by
    intro r s
    rw [G_comm n s r]
    by_cases hc : Nat.Coprime r s
    · have hd : Nat.Coprime s r := hc.symm
      have he : (if Nat.Coprime r s ∧ 0 < r then G n r s else 0) = if 0 < r then G n r s else 0 :=
        if_congr (and_iff_right hc) rfl rfl
      rw [he, if_pos hc, if_pos hd]
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · have : r = 1 := by simpa using hc
        subst this; simp
      · rcases lt_trichotomy r s with h | h | h
        · rcases Nat.eq_zero_or_pos r with rfl | hr
          · simp
          · have a1 : ¬ s < r := by omega
            have a2 : s ≠ 0 := by omega
            have a3 : ¬ (r = 1 ∧ s = 1) := by omega
            simp only [hr, h, a1, a2, true_and, and_false, if_true, if_false, ← ite_and, a3]
            simp
        · subst h
          have : r = 1 := by simpa using hc
          subst this; simp
        · have a1 : ¬ r < s := by omega
          have a2 : r ≠ 1 := by omega
          have a3 : 0 < r := by omega
          simp [hs, h, a1, a2, a3]
    · have a1 : ¬ (r = 1 ∧ s = 0) := by rintro ⟨rfl, rfl⟩; exact hc (by simp)
      have a2 : ¬ (r = 1 ∧ s = 1) := by rintro ⟨rfl, rfl⟩; exact hc (by simp)
      have hd : ¬ Nat.Coprime s r := fun h => hc h.symm
      rw [if_neg (fun h => hc h.1), if_neg hc, if_neg hd]
      simp only [← ite_and, a1, a2, if_false]
  simp only [p, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun r s => if Nat.Coprime s r then (if 0 < r ∧ r < s then G n s r else 0) else 0)]
  have z : ∀ (t c : ℕ), t < n + 1 → ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
      (if r = 1 then (if s = t then c else 0) else 0) = c := by
    intro t c ht
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by omega))
      (fun r _ hr => Finset.sum_eq_zero fun s _ => if_neg hr),
      Finset.sum_eq_single_of_mem t (Finset.mem_range.2 ht) (fun s _ hs => by simp [hs])]
    simp
  rw [z 0 _ (by omega), z 1 _ (by omega)]
  unfold C; ring

theorem C_est (n : ℕ) (hn : 0 < n) : |(C n : ℝ) - n ^ 4 * B n| ≤ 8 * n ^ 4 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold C B
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have q : ∀ r ∈ Finset.range (n + 1), |(∑ s ∈ Finset.range (n + 1),
      (if Nat.Coprime r s then (if 0 < s ∧ s < r then (G n r s : ℝ) else 0) else 0)) - (n : ℝ) ^ 4 *
      ∑ s ∈ Finset.range (n + 1), (if Nat.Coprime r s then w r s else 0)| ≤ 4 * n ^ 3 := by
    intro r _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hc0 : (0 : ℝ) ≤ 4 * n ^ 3 / r := by positivity
    have t : ∀ s ∈ Finset.range (n + 1),
        |(if Nat.Coprime r s then (if 0 < s ∧ s < r then (G n r s : ℝ) else 0) else 0) - (n : ℝ) ^ 4 *
          (if Nat.Coprime r s then w r s else 0)| ≤ if s < r then 4 * (n : ℝ) ^ 3 / r else 0 := by
      intro s _
      have hx : (0 : ℝ) ≤ if s < r then 4 * (n : ℝ) ^ 3 / r else 0 := by split_ifs <;> simp [hc0]
      by_cases h1 : Nat.Coprime r s
      · unfold w
        by_cases h2 : 0 < s ∧ s < r
        · simp only [if_pos h1, if_pos h2, if_pos h2.2]
          exact G_est n r s h2.2
        · simp only [if_pos h1, if_neg h2]; simpa using hx
      · simp only [if_neg h1]; simpa using hx
    refine (Finset.sum_le_sum t).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have c : (((Finset.range (n + 1)).filter fun s => s < r).card : ℝ) ≤ r := by
      have : ((Finset.range (n + 1)).filter fun s => s < r) ⊆ Finset.range r := fun s hs =>
        Finset.mem_range.2 (Finset.mem_filter.1 hs).2
      have := Finset.card_le_card this
      rw [Finset.card_range] at this
      exact_mod_cast this
    refine (mul_le_mul_of_nonneg_right c hc0).trans ?_
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have : (0 : ℝ) < r := by exact_mod_cast hr
      rw [mul_div_cancel₀ _ this.ne']
  refine (Finset.sum_le_sum q).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith [pow_pos (by linarith : (0 : ℝ) < n) 3]

section Final
open Filter Topology

theorem final : Tendsto (fun n : ℕ => (f n : ℝ) / ((n : ℝ) ^ 4 * Real.log n)) atTop
      (𝓝 ((4 * Real.log 2 - 1) / Real.pi ^ 2)) := by
  have h1 : Tendsto (fun n : ℕ => (f n : ℝ) / ((n : ℝ) ^ 4 * Real.log n) - 2 * (B n / Real.log n)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (18 : ℝ))).div_atTop logN)
    filter_upwards [logN.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hl hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (f n : ℝ) / ((n : ℝ) ^ 4 * Real.log n) - 2 * (B n / Real.log n) =
        ((f n : ℝ) - 2 * (n ^ 4 * B n)) / ((n : ℝ) ^ 4 * Real.log n) := by field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 4 * Real.log n),
      div_le_div_iff₀ (by positivity) hl]
    have a : |(f n : ℝ) - 2 * ((n : ℝ) ^ 4 * B n)| ≤ 18 * (n : ℝ) ^ 4 := by
      have g1 : (G n 1 0 : ℝ) ≤ n ^ 4 := by exact_mod_cast G_le n 1 0
      have g2 : (G n 1 1 : ℝ) ≤ n ^ 4 := by exact_mod_cast G_le n 1 1
      have g3 : (0 : ℝ) ≤ G n 1 0 := Nat.cast_nonneg _
      have g4 : (0 : ℝ) ≤ G n 1 1 := Nat.cast_nonneg _
      have c := abs_le.1 (C_est n hn)
      rw [f_eq n hn]; push_cast
      rw [abs_le]; constructor <;> linarith [c.1, c.2]
    calc _ ≤ 18 * (n : ℝ) ^ 4 * Real.log n := mul_le_mul_of_nonneg_right a hl.le
      _ = _ := by ring
  have h2 := h1.add (B_lim.const_mul 2)
  have e : (4 * Real.log 2 - 1) / Real.pi ^ 2 =
      0 + 2 * (6 / Real.pi ^ 2 * ((4 * Real.log 2 - 1) / 12)) := by ring
  rw [e]
  exact h2.congr fun n => by ring

end Final

end OMA.S_mo_352095_c2

theorem OMA.solution : type_of% @OMA.S_mo_352095_c2.main := OMA.S_mo_352095_c2.final
