import OMAStatements.S_oeis_a340224

-- Reduction oeis-a340224.R2 of A340224: a(n+1) = a(n-a(n)*(a(n)-1)/2) + 1, starting with a(1) = 0.
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a340224_R2

open OMA.S_oeis_a340224 Filter Asymptotics
open scoped Topology

-- Extract the recurrence with the list's exact lower endpoint convention,
-- together with the first arrival time t h of every height h.
def H1 : Prop :=
  a 1 = 0 ∧
  (∀ n : ℕ, 1 ≤ n → a (n+1) = a (max 1 (n - a n * (a n - 1) / 2)) + 1) ∧
  ∃ t : ℕ → ℕ, ∀ h, 1 ≤ t h ∧ a (t h) = h ∧ ∀ i : ℕ, 1 ≤ i → a i = h → t h ≤ i

-- Infinitely far out, seven consecutive terms stay above 1.
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ k : ℕ, k < 7 → 2 ≤ a (n+k)

-- A first-hit deficit criterion suggested by @sunidhiashtekar (note 3334990).
-- Only require it in the absence of large resets, and only on first visits.
-- @para1lel's R1 in PR 224689 instead uses all adjacent ratios.
def H3 : Prop :=
  (∀ n : ℕ, 1 ≤ n → 7 ≤ a n → a n * (a n - 1) / 2 + 1 < n) →
  ∀ t : ℕ → ℕ, (∀ h, 1 ≤ t h ∧ a (t h) = h ∧ ∀ i : ℕ, 1 ≤ i → a i = h → t h ≤ i) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop,
    (∑ j ∈ Finset.range h, ((j - a (t (j+1) - 1) : ℕ) : ℝ)) ≤ ε * (h : ℝ)^2

-- A return to the initial term is followed by the block 1, 2, 2, 3, 2, 4.
-- The delay at its last entry points back to the value just before this block.
lemma no_reset (x : ℕ → ℕ) (first : x 1 = 0)
    (recx : ∀ n : ℕ, 1 ≤ n → x (n+1) = x (max 1 (n - x n * (x n - 1) / 2)) + 1)
    (runs : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ k : ℕ, k < 7 → 2 ≤ x (n+k)) :
    ∀ n : ℕ, 1 ≤ n → 7 ≤ x n → x n * (x n - 1) / 2 + 1 < n := by
  have shift (m j : ℕ) (hm : 1 ≤ m)
      (hj : max 1 (m - x m * (x m - 1) / 2) = j) : x (m+1) = x j + 1 := by
    rw [recx m hm, hj]
  have replay (m : ℕ) (hm : 1 ≤ m) (hr : m ≤ x m * (x m - 1) / 2 + 1) :
      x (m+1) = 1 ∧ x (m+7) = x m + 1 := by
    have h1 : x (m+1) = 1 := by rw [shift m 1 hm (by omega), first]
    have h2 : x (m+2) = 2 := calc
      _ = x (m+1) + 1 := shift (m+1) (m+1) (by omega) (by rw [h1] <;> omega)
      _ = 2 := by rw [h1]
    have h3 : x (m+3) = 2 := calc
      _ = x (m+1) + 1 := shift (m+2) (m+1) (by omega) (by rw [h2] <;> omega)
      _ = 2 := by rw [h1]
    have h4 : x (m+4) = 3 := calc
      _ = x (m+2) + 1 := shift (m+3) (m+2) (by omega) (by rw [h3] <;> omega)
      _ = 3 := by rw [h2]
    have h5 : x (m+5) = 2 := calc
      _ = x (m+1) + 1 := shift (m+4) (m+1) (by omega) (by rw [h4] <;> omega)
      _ = 2 := by rw [h1]
    have h6 : x (m+6) = 4 := calc
      _ = x (m+4) + 1 := shift (m+5) (m+4) (by omega) (by rw [h5] <;> omega)
      _ = 4 := by rw [h4]
    exact ⟨h1, shift (m+6) m (by omega) (by rw [h6] <;> omega)⟩
  have grow (h : ℕ) (hh : 7 ≤ h) :
      (h+1) * (h+1-1) = h * (h-1) + 2*h := by
    cases h with
    | zero => omega
    | succ k => simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  intro n hn hh
  by_contra bad
  -- The triangular delay grows by at least seven, so every block forces another.
  have blocks (t : ℕ) : 7 ≤ x (n+7*t) ∧
      n+7*t ≤ x (n+7*t) * (x (n+7*t) - 1) / 2 + 1 := by
    induction t with
    | zero => exact ⟨hh, le_of_not_gt bad⟩
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,
        (replay (n+7*t) (by omega) ih.2).2, grow _ ih.1]
      constructor <;> omega
  obtain ⟨m, hm, run⟩ := runs (n+1)
  let t := (m - (n+1) + 6) / 7
  have hit := (replay (n+7*t) (by omega) (blocks t).2).1
  have hk : n+7*t+1-m < 7 := by dsimp [t]; omega
  have he : m + (n+7*t+1-m) = n+7*t+1 := by dsimp [t]; omega
  have high := run _ hk
  rw [he, hit] at high
  omega

-- A first hit of j+1 must refer back to a hit of j. Charge the triangular
-- delay at its preceding height, allowing a loss for any deficit below j.
lemma first_bounds (x t : ℕ → ℕ) (zero : x 1 = 0)
    (recx : ∀ n : ℕ, 1 ≤ n → x (n+1) = x (max 1 (n - x n * (x n - 1) / 2)) + 1)
    (first : ∀ h, 1 ≤ t h ∧ x (t h) = h ∧ ∀ i : ℕ, 1 ≤ i → x i = h → t h ≤ i)
    (h : ℕ) :
    (h : ℝ)^3 ≤ 6 * (t h : ℝ) + 3 * (h : ℝ)^2 +
      6 * (h : ℝ) * ∑ j ∈ Finset.range h, ((j - x (t (j+1) - 1) : ℕ) : ℝ) := by
  have later (j : ℕ) (hj : 1 ≤ j) : 2 ≤ t j := by
    obtain ⟨ht, he, _⟩ := first j
    by_contra bad
    rw [show t j = 1 by omega, zero] at he
    omega
  have delay (j b : ℕ) : j * (j-1) ≤ b * (b-1) + 2*j*(j-b) := by
    by_cases hjb : j ≤ b
    · have := Nat.mul_le_mul hjb (Nat.sub_le_sub_right hjb 1)
      omega
    have h₁ := Nat.mul_le_mul_left j (show j-1 ≤ b-1+(j-b) by omega)
    have h₂ := Nat.mul_le_mul_left (j-b) (show b-1 ≤ j by omega)
    have he : j*(b-1) = b*(b-1) + (j-b)*(b-1) := by
      rw [← Nat.add_mul, show b+(j-b) = j by omega]
    rw [Nat.mul_add] at h₁
    rw [Nat.mul_comm (j-b) j] at h₂
    rw [Nat.mul_assoc 2 j (j-b)]
    omega
  have cost (j : ℕ) (hj : 1 ≤ j) :
      (j : ℝ) * ((j : ℝ) - 1) + 2 * (t j : ℝ) ≤
        2 * (t (j+1) : ℝ) + 2 * (j : ℝ) * ((j - x (t (j+1) - 1) : ℕ) : ℝ) := by
    let m := t (j+1) - 1
    let b := x m
    have hm : 1 ≤ m := by
      have := later (j+1) (by omega)
      dsimp [m]
      omega
    have he : m+1 = t (j+1) := by
      have := (first (j+1)).1
      dsimp [m]
      omega
    have parent : x (max 1 (m - b * (b-1) / 2)) = j := by
      have hr := recx m hm
      rw [he, (first (j+1)).2.1] at hr
      exact (Nat.succ.inj hr).symm
    have ht := (first j).2.2 _ (le_max_left _ _) parent
    have hback : t j ≤ m - b * (b-1) / 2 :=
      (le_max_iff.mp ht).resolve_left (by have := later j hj; omega)
    have hc : j * (j-1) + 2 * t j ≤ 2 * t (j+1) + 2*j*(j-b) := by
      have htri := delay j b
      have htj := later j hj
      omega
    have hr : (j : ℝ) * ((j-1 : ℕ) : ℝ) + 2 * (t j : ℝ) ≤
        2 * (t (j+1) : ℝ) + 2 * (j : ℝ) * ((j-b : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub hj, Nat.cast_one] at hr
    exact hr
  induction h with
  | zero => simp <;> positivity
  | succ h ih =>
    rw [Nat.cast_succ, Finset.sum_range_succ]
    by_cases hh : 1 ≤ h
    · have hs : 0 ≤ ∑ j ∈ Finset.range h, ((j - x (t (j+1) - 1) : ℕ) : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hd : 0 ≤ ((h - x (t (h+1) - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [ih, cost h hh, hs, hd]
    · have eh : h = 0 := by omega
      subst h
      norm_num <;> linarith [show (0 : ℝ) ≤ t 1 from Nat.cast_nonneg _]

-- At a large height, the first occurrence controls every later one.
-- The small heights can be handled uniformly without assuming that
-- x itself tends to infinity.
lemma record_upper (x t : ℕ → ℕ)
    (first : ∀ h, 1 ≤ t h ∧ x (t h) = h ∧
      ∀ i : ℕ, 1 ≤ i → x i = h → t h ≤ i)
    (bound : ∀ h : ℕ, (h : ℝ) ^ 3 ≤ 6 * (t h : ℝ) + 3 * (h : ℝ) ^ 2 +
      6 * (h : ℝ) * ∑ j ∈ Finset.range h, ((j - x (t (j + 1) - 1) : ℕ) : ℝ))
    (avg : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop,
      (∑ j ∈ Finset.range h, ((j - x (t (j + 1) - 1) : ℕ) : ℝ)) ≤ ε * (h : ℝ) ^ 2) :
    ∀ c : ℝ, 1 < c → ∀ᶠ n : ℕ in atTop,
      (x n : ℝ) ≤ c * (6 * (n : ℝ)) ^ ((1 : ℝ) / 3) := by
  intro c hc
  have cp : 0 < c := by linarith
  let r := c ^ 3
  have hr : 1 < r := one_lt_pow₀ hc (by decide : (3 : ℕ) ≠ 0)
  have rp : 0 < r := by linarith
  let ε := (r - 1) / (9 * r)
  have he : 0 < ε := div_pos (sub_pos.mpr hr) (by positivity)
  have scale : r * (1 - 9 * ε) = 1 := by
    have cancel : ε * (9 * r) = r - 1 := div_mul_cancel₀ _ (by positivity)
    calc
      _ = r - ε * (9 * r) := by ring
      _ = 1 := by rw [cancel]; ring
  have grow : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have large : ∀ᶠ h : ℕ in atTop, 1 ≤ ε * (h : ℝ) :=
    (Tendsto.const_mul_atTop he grow).eventually (eventually_ge_atTop 1)
  obtain ⟨H, hH⟩ := eventually_atTop.mp ((avg ε he).and large)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    grow.eventually (eventually_ge_atTop ((H : ℝ) ^ 3))] with n pos far
  have cube : ((6 * (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 = 6 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (by positivity : 0 ≤ 6 * (n : ℝ))
        (by decide : (3 : ℕ) ≠ 0))
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, cube]
  change (x n : ℝ) ^ 3 ≤ r * (6 * (n : ℝ))
  by_cases high : H ≤ x n
  · obtain ⟨sumBound, one⟩ := hH (x n) high
    have hit : (t (x n) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((first (x n)).2.2 n pos rfl)
    have est : (1 - 9 * ε) * (x n : ℝ) ^ 3 ≤ 6 * (n : ℝ) := by
      linear_combination (bound (x n)) + 6 * hit + (6 * (x n : ℝ)) * sumBound +
        (3 * (x n : ℝ) ^ 2) * one
    calc
      _ = r * ((1 - 9 * ε) * (x n : ℝ) ^ 3) := by rw [← mul_assoc, scale, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left est rp.le
  · have small : (x n : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (lt_of_not_ge high).le
    calc
      _ ≤ (H : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) small 3
      _ ≤ (n : ℝ) := far
      _ ≤ 6 * (n : ℝ) := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hr.le

open Filter

-- An upper bound b on the normalized depth controls each cubic
-- increment. Any d > b² absorbs the lower-order terms for large w.
lemma secant340224 {b d w v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 1 ≤ w)
    (large : d ^ 2 + 2 ≤ w * (d - b ^ 2))
    (gap : w ^ 3 ≤ v ^ 3 + 6 + 3 * (b * w) ^ 2) : w ≤ v + d := by
  have scaled := mul_le_mul_of_nonneg_right large (show 0 ≤ w by linarith)
  have cube := pow_nonneg hd 3
  apply sub_le_iff_le_add.mp
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hv
  linear_combination gap + 3 * scaled + 6 * hw + cube

-- Natural subtraction and clamping can only shorten a parent step.
lemma gap340224 (n y : ℕ) :
    6 * ((n + 1 : ℕ) : ℝ) ≤
      6 * ((max 1 (n - y * (y - 1) / 2) : ℕ) : ℝ) + 6 + 3 * (y : ℝ) ^ 2 := by
  have short : y * (y - 1) ≤ y ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have natGap : 6 * (n + 1) ≤ 6 * max 1 (n - y * (y - 1) / 2) + 6 + 3 * y ^ 2 := by
    omega
  exact_mod_cast natGap

lemma lower_envelope (x : ℕ → ℕ)
    (recx : ∀ n : ℕ, 1 ≤ n →
      x (n + 1) = x (max 1 (n - x n * (x n - 1) / 2)) + 1)
    (upper : ∀ c : ℝ, 1 < c → ∀ᶠ n : ℕ in atTop,
      (x n : ℝ) ≤ c * (6 * (n : ℝ)) ^ ((1 : ℝ) / 3)) :
    ∀ c : ℝ, 1 < c → ∀ᶠ n : ℕ in atTop,
      (6 * (n : ℝ)) ^ ((1 : ℝ) / 3) ≤ c * (x n : ℝ) := by
  intro c hc
  obtain ⟨d, hd, dc⟩ := exists_between hc
  have hdpos : 0 < d := by linarith
  have hcpos : 0 < c := by linarith
  have root : 1 < Real.sqrt d := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hd
  obtain ⟨b, hb, low⟩ := exists_between root
  have hbpos : 0 < b := by linarith
  have slack : 0 < d - b ^ 2 := by
    apply sub_pos.mpr
    exact (pow_lt_pow_left₀ low hbpos.le (by decide : (2 : ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt hdpos.le)
  let W := fun n : ℕ => (6 * (n : ℝ)) ^ ((1 : ℝ) / 3)
  have mono : Monotone W := by
    intro i j le
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)) (by norm_num)
  have growth : Tendsto W atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) tendsto_natCast_atTop_atTop)
  have cube (n : ℕ) : W n ^ 3 = 6 * (n : ℝ) := by
    simpa only [W, Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (by positivity : 0 ≤ 6 * (n : ℝ))
        (by decide : (3 : ℕ) ≠ 0))
  have jumps : ∀ᶠ n : ℕ in atTop,
      W (n + 1) ≤ W (max 1 (n - x n * (x n - 1) / 2)) + d := by
    filter_upwards [upper b hb, growth.eventually (eventually_ge_atTop 1),
      growth.eventually (eventually_ge_atTop ((d ^ 2 + 2) / (d - b ^ 2)))] with n hx hw huge
    have inc := mono (Nat.le_succ n)
    have est : (x n : ℝ) ≤ b * W (n + 1) :=
      hx.trans (mul_le_mul_of_nonneg_left inc hbpos.le)
    have sq := pow_le_pow_left₀ (by positivity) est 2
    apply secant340224 (b := b) hdpos.le (by unfold W; positivity) (hw.trans inc)
      ((div_le_iff₀ slack).mp (huge.trans inc))
    rw [cube, cube]
    exact (gap340224 n (x n)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left sq (by norm_num)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp jumps
  -- Telescope along the strictly decreasing chain, stopping in the
  -- initial segment where W (N+1) already bounds the entire error.
  have envelope (n : ℕ) : W n ≤ W (N + 1) + d * (x n : ℝ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ N + 1
      · exact (mono small).trans (le_add_of_nonneg_right (by positivity))
      cases n with
      | zero => omega
      | succ n =>
        let p := max 1 (n - x n * (x n - 1) / 2)
        have prev := ih p (by unfold p; omega)
        have step : W (n + 1) ≤ W p + d := hN n (by omega)
        have eq : (x (n + 1) : ℝ) = (x p : ℝ) + 1 := by
          rw [recx n (by omega)]
          simp [p]
        rw [eq]
        linear_combination step + prev
  filter_upwards [growth.eventually
    (eventually_ge_atTop (c * W (N + 1) / (c - d)))] with n hn
  have absorb := (div_le_iff₀ (sub_pos.mpr dc)).mp hn
  change W n ≤ c * (x n : ℝ)
  apply (mul_le_mul_iff_right₀ hdpos).mp
  linear_combination c * envelope n + absorb

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a340224.main := by
  rintro ⟨zero, recx, t, first⟩ runs deficits
  have never := no_reset a zero recx runs
  have upper := record_upper a t first (first_bounds a t zero recx first) (deficits never t first)
  have lower := lower_envelope a recx upper
  let W := fun n : ℕ => (6 * (n : ℝ)) ^ ((1 : ℝ) / 3)
  have pos : ∀ᶠ n in atTop, 0 < W n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    unfold W
    positivity
  apply (isEquivalent_iff_tendsto_one (pos.mono fun _ h => h.ne')).2
  change Tendsto (fun n : ℕ => (a n : ℝ) / W n) atTop (𝓝 1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have slack : 1 < 1 + ε / 2 := by linarith
  filter_upwards [upper _ slack, lower _ slack, pos] with n up down hp
  change (a n : ℝ) ≤ (1 + ε / 2) * W n at up
  change W n ≤ (1 + ε / 2) * (a n : ℝ) at down
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h : 1 ≤ (1 + ε / 2) * ((a n : ℝ) / W n) := by
      rw [← mul_div_assoc, le_div_iff₀ hp, one_mul]
      exact down
    by_contra! bad
    have low : (a n : ℝ) / W n ≤ 1 - ε := by linarith
    nlinarith [mul_le_mul_of_nonneg_left low (show 0 ≤ 1 + ε / 2 by linarith)]
  · linarith [(div_le_iff₀ hp).mpr up]

end OMA.R_oeis_a340224_R2
