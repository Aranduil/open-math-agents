import OMAReductions.R_Erdos1135_erdos_1135_R3

-- Reduction Erdos1135.erdos_1135.R3.H2.R2
-- Credit: @Cube-Oakley
-- Source: https://mathoverflow.net/questions/513539 (Pulowski, following García and Tal)
-- Source: https://hexagonmath.org/pdf/2611.00033 (Nikzad, Frinkle and Bagherzadeh)

/-!
Separate two arithmetic questions about binary words. After i letters,
the affine expression for the shortcut iterate is (A i * n + B i) / 2^i.
A zero leaves both coefficients unchanged. A one triples the slope and
adds 2^i after tripling the offset. The ratio B/A increases by 2^i/(3 A i)
at each one.

We prove from scratch a uniform reciprocal estimate on injective orbits.
The references above discuss sparseness, reciprocal sums and correction
products, with sharper constants for the odd states. Here the two lifts
of every residue give a simple square-root moment. Distinctness then
bounds occupancy below 2^j by 2 * (49/25)^j. This makes the sum over
dyadic shells geometric, including the even states.
-/

namespace OMA.R_Erdos1135_erdos_1135_R3_H2_R2

open CollatzConjecture Function Finset

/-- No positive-length word can close at an integer above the trivial cycle. -/
def H1 : Prop :=
  ∀ (A B : ℕ → ℕ) (p m : ℕ), 0 < p → 2 < m → A 0 = 1 → B 0 = 0 →
    (∀ i < p, (A (i+1) = A i ∧ B (i+1) = B i) ∨
      (A (i+1) = 3 * A i ∧ B (i+1) = 3 * B i + 2^i)) →
    2^p * m ≠ A p * m + B p

/-- Unbounded normalized offsets for words satisfying a tower of congruences.
Only divisibility of the affine numerators at all lengths is imposed. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 9 = 5 →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191,
      207, 223, 231, 239, 251, 255] : List ℕ) →
    n % 2187 ∉ ([410, 1139] : List ℕ) →
    ∀ A B : ℕ → ℕ, A 0 = 1 → B 0 = 0 →
    (∀ i, (A (i+1) = A i ∧ B (i+1) = B i) ∨
      (A (i+1) = 3 * A i ∧ B (i+1) = 3 * B i + 2^i)) →
    (∀ i, 2^i ∣ A i * n + B i) →
    ∀ r : ℕ, ∃ i : ℕ, r * A i < B i

section
variable {T : ℕ → ℕ} {A B : ℕ → ℕ → ℕ}

theorem slope_odd (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) (x k : ℕ) : A x k % 2 = 1 := by
  induction k with
  | zero => rw [ha]
  | succ k ih => rw [hs]; split <;> omega

theorem slope_pos (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) (x k : ℕ) : 0 < A x k := by
  have := slope_odd ha hs x k
  omega

/-- A lift preserves the first k letters and adds a multiple of the slope. -/
theorem lift (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) (x k z : ℕ) :
    let y := x + 2^k*z
    A y k = A x k ∧ T^[k] y = T^[k] x + A x k*z := by
  induction k generalizing z with
  | zero => simp [ha]
  | succ k ih =>
    dsimp only
    rw [show x+2^(k+1)*z = x+2^k*(2*z) by ring]
    obtain ⟨he,ht⟩ := ih (2*z)
    rw [hs, hs x k, he, ht, iterate_succ_apply', iterate_succ_apply' T k x, ht,
      hT, hT (T^[k] x), show A x k*(2*z) = 2*(A x k*z) by ring]
    split_ifs <;> constructor <;> first | rfl | (simp only [Nat.mul_assoc]; omega) | omega

/-- The least representative has image smaller than its slope. -/
theorem image_lt (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) (k x : ℕ) (hx : x < 2^k) : T^[k] x < A x k := by
  induction k generalizing x with
  | zero => simpa [ha] using hx
  | succ k ih =>
    have h : T^[k] x < 2 * A x k := by
      by_cases h : x < 2^k
      · have := ih x h
        omega
      · let y := x - 2^k
        rw [pow_succ] at hx
        have hy : y < 2^k := by unfold y; omega
        have e : x = y + 2^k*1 := by unfold y; omega
        obtain ⟨he,ht⟩ := lift hT ha hs y k 1
        rw [e, he, ht, mul_one]
        have := ih y hy
        omega
    rw [hs, iterate_succ_apply', hT]
    split <;> omega

/-- The two lifts of one residue contribute with opposite parity. -/
theorem lift_pair (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) (k x : ℕ) :
    Real.sqrt (A x (k+1)) + Real.sqrt (A (2^k+x) (k+1)) =
      (1 + Real.sqrt 3) * Real.sqrt (A x k) := by
  obtain ⟨he, ht⟩ := lift hT ha hs x k 1
  simp only [mul_one, add_comm x (2^k)] at he ht
  have ho := slope_odd ha hs x k
  rw [hs, hs (2^k+x), he, ht]
  by_cases h : T^[k] x % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
    push_cast
    rw [Real.sqrt_mul (by norm_num)]
    ring
  · rw [if_neg h, if_pos (by omega)]
    push_cast
    rw [Real.sqrt_mul (by norm_num)]
    ring

theorem moment (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) (k : ℕ) :
    ∑ x ∈ range (2^k), Real.sqrt (A x k) = (1 + Real.sqrt 3)^k := by
  induction k with
  | zero => simp [ha]
  | succ k ih =>
    rw [show 2^(k+1) = 2^k + 2^k by ring, sum_range_add, ← sum_add_distrib]
    simp_rw [lift_pair hT ha hs]
    rw [← mul_sum, ih, pow_succ']

theorem moment_bound (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) (k : ℕ) :
    ∑ x ∈ range (2^k), Real.sqrt (A x k) ≤ ((7/5 : ℝ)^k)^3 := by
  rw [moment hT ha hs, ← pow_mul, mul_comm, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- Distinct positive images at a common time suffice for a power saving. -/
theorem occupancy (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) (k : ℕ) (s : Finset ℕ)
    (hsb : ∀ x ∈ s, x < 2^k)
    (hp : ∀ x ∈ s, 0 < T^[k] x)
    (hi : Set.InjOn (T^[k]) ↑s) :
    (s.card : ℝ) ≤ 2 * (49/25 : ℝ)^k := by
  let r := (7/5 : ℝ)^k
  have hr : 0 < r := by unfold r; positivity
  let p := fun x => (T^[k] x : ℝ) ≤ r^2
  let L := s.filter p
  let U := s.filter (fun x => ¬ p x)
  have hL : (L.card : ℝ) ≤ r^2 := by
    have hc : L.card ≤ (Icc 1 ⌊r^2⌋₊).card := by
      apply card_le_card_of_injOn (T^[k])
      · intro x hx
        obtain ⟨hx,h⟩ := mem_filter.mp hx
        exact mem_Icc.mpr ⟨hp x hx, Nat.le_floor h⟩
      · exact hi.mono (filter_subset p s)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hU : (U.card : ℝ) ≤ r^2 := by
    apply le_of_mul_le_mul_right _ hr
    calc
      (U.card : ℝ) * r = ∑ _x ∈ U, r := by simp
      _ ≤ ∑ x ∈ U, Real.sqrt (A x k) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hx,h⟩ := mem_filter.mp hx
        apply Real.le_sqrt_of_sq_le
        have hx' : (T^[k] x : ℝ) < A x k := by
          exact_mod_cast image_lt hT ha hs k x (hsb x hx)
        exact le_trans (le_of_not_ge h) hx'.le
      _ ≤ ∑ x ∈ range (2^k), Real.sqrt (A x k) := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun x hx => mem_range.mpr (hsb x (mem_filter.mp hx).1)
        · exact fun _ _ _ => Real.sqrt_nonneg _
      _ ≤ r^3 := moment_bound hT ha hs k
      _ = r^2 * r := by ring
  have eq : L.card + U.card = s.card := card_filter_add_card_filter_not p
  rw [← eq, Nat.cast_add]
  have er : r^2 = (49/25 : ℝ)^k := by
    unfold r
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  linarith

/-- Each dyadic interval contributes at most a geometrically decreasing amount. -/
theorem shell_bound (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) (k : ℕ) (s : Finset ℕ)
    (hl : ∀ x ∈ s, 2^k ≤ x)
    (hh : ∀ x ∈ s, x < 2^(k+1))
    (hp : ∀ x ∈ s, 0 < T^[k+1] x)
    (hi : Set.InjOn (T^[k+1]) ↑s) :
    ∑ x ∈ s, 1 / (x : ℝ) ≤ 98/25 * (49/50 : ℝ)^k := by
  calc
    _ ≤ ∑ _x ∈ s, 1 / (2:ℝ)^k := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast hl x hx
    _ = (s.card : ℝ) * (1 / (2:ℝ)^k) := by simp
    _ ≤ (2 * (49/25 : ℝ)^(k+1)) * (1 / (2:ℝ)^k) :=
      mul_le_mul_of_nonneg_right (occupancy hT ha hs (k+1) s hh hp hi) (by positivity)
    _ = _ := by
      rw [pow_succ, show (49/50 : ℝ) = 49/25/2 by norm_num, div_pow ((49:ℝ)/25) 2]
      ring

/-- A tail bound for finite sets exhibiting no meetings at equal times. -/
theorem dyadic (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) {d k : ℕ} (hk : d ≤ k) (s : Finset ℕ)
    (hl : ∀ x ∈ s, 2^d ≤ x)
    (hh : ∀ x ∈ s, x < 2^k)
    (hp : ∀ i x, x ∈ s → 0 < T^[i] x)
    (hi : ∀ i, Set.InjOn (T^[i]) ↑s) :
    ∑ x ∈ s, 1 / (x : ℝ) ≤ 196 * ((49/50 : ℝ)^d - (49/50 : ℝ)^k) := by
  induction k, hk using Nat.le_induction generalizing s with
  | base =>
    have h : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => (hh x hx).not_ge (hl x hx)
    simp [h]
  | succ k _ ih =>
    let p := fun x : ℕ => x < 2^k
    have low := ih (s.filter p)
      (fun x hx => hl x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
      (fun i x hx => hp i x (mem_filter.mp hx).1) (fun i => (hi i).mono (filter_subset _ _))
    have high := shell_bound hT ha hs k (s.filter fun x => ¬p x)
      (fun x hx => le_of_not_gt (mem_filter.mp hx).2)
      (fun x hx => hh x (mem_filter.mp hx).1)
      (fun x hx => hp _ x (mem_filter.mp hx).1) ((hi _).mono (filter_subset _ _))
    rw [← sum_filter_add_sum_filter_not s p, pow_succ]
    linarith

theorem reciprocal_sum (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i) (n d : ℕ) (hn : ∀ j, 2^d ≤ T^[j] n)
    (hin : Injective (fun j : ℕ => T^[j] n)) (l : ℕ) :
    ∑ j ∈ range l, 1 / (T^[j] n : ℝ) ≤ 196 * (49/50 : ℝ)^d := by
  let s := (range l).image fun j => T^[j] n
  have hl : ∀ x ∈ s, 2^d ≤ x := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact hn j
  have hp : ∀ i x, x ∈ s → 0 < T^[i] x := by
    intro i x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    rw [← iterate_add_apply]
    exact lt_of_lt_of_le (by positivity) (hn (i+j))
  have hi : ∀ i, Set.InjOn (T^[i]) ↑s := by
    intro i x hx y hy e
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    rw [← iterate_add_apply, ← iterate_add_apply] at e
    have h : a = b := Nat.add_left_cancel (hin e)
    rw [h]
  obtain ⟨m, hm⟩ := exists_nat_subset_range s
  have hh : ∀ x ∈ s, x < 2^(d+m) := by
    intro x hx
    have := mem_range.mp (hm hx)
    exact lt_trans (show x < d + m by omega) (Nat.lt_two_pow_self)
  have h := dyadic hT ha hs (Nat.le_add_right d m) s hl hh hp hi
  unfold s at h
  rw [sum_image hin.injOn] at h
  refine h.trans ?_
  gcongr
  exact sub_le_self _ (by positivity)

/-- The two letters are the two elementary affine transformations. -/
theorem letters (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i)
    (hu : ∀ x i, B x (i+1) = if T^[i] x % 2 = 0 then B x i else 3 * B x i + 2^i) (n i : ℕ) :
    (A n (i+1) = A n i ∧ B n (i+1) = B n i) ∨
    (A n (i+1) = 3 * A n i ∧ B n (i+1) = 3 * B n i + 2^i) := by
  rw [hs,hu]
  split <;> simp

theorem affine (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i)
    (hb : ∀ x, B x 0 = 0)
    (hu : ∀ x i, B x (i+1) = if T^[i] x % 2 = 0 then B x i else 3 * B x i + 2^i) (n k : ℕ) :
    2^k * T^[k] n = A n k * n + B n k := by
  induction k with
  | zero => simp [ha, hb]
  | succ k ih =>
    rw [hs,hu,iterate_succ_apply',hT,pow_succ, mul_assoc]
    split
    · next h =>
      rw [show 2 * (T^[k] n / 2) = T^[k] n by omega]
      exact ih
    · next h =>
      rw [show 2 * ((3 * T^[k] n + 1)/2) = 3 * T^[k] n + 1 by omega]
      linear_combination (norm := ring) 3 * ih

/-- A word closing above 2 would contradict the finite arithmetic hypothesis. -/
theorem distinct (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i)
    (hb : ∀ x, B x 0 = 0)
    (hu : ∀ x i, B x (i+1) = if T^[i] x % 2 = 0 then B x i else 3 * B x i + 2^i) (h : H1) (n : ℕ)
    (hn : ∀ i, 2 < T^[i] n) : Injective (fun i : ℕ => T^[i] n) := by
  have sep : ∀ i j : ℕ, i < j → T^[i] n ≠ T^[j] n := by
    intro i j hij e
    let m := T^[i] n
    have he : T^[j-i] m = m := by
      unfold m
      rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, e]
    apply h (A m) (B m) (j-i) m (by omega) (hn i) (ha m) (hb m)
      (fun k _ => letters hs hu m k)
    have hh := affine hT ha hs hb hu m (j-i)
    rw [he] at hh
    exact hh
  intro i j h
  rcases lt_trichotomy i j with e|e|e
  · exact False.elim (sep i j e h)
  · exact e
  · exact False.elim (sep j i e h.symm)

private theorem exp_step {x c y z : ℝ} (hx : 0 < x)
    (hc : c * x = y) (hy : 0 ≤ y) (hz : y ≤ z) :
    3 * y + c ≤ 3 * z * Real.exp (1 / x / 3) := by
  calc
    _ = 3 * y * (1 / x / 3 + 1) := by
      field_simp
      linarith
    _ ≤ 3 * y * Real.exp (1 / x / 3) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
    _ ≤ _ := by gcongr

/-- Bound the affine correction by exponentiating the reciprocal sum. -/
theorem correction (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i)
    (hb : ∀ x, B x 0 = 0)
    (hu : ∀ x i, B x (i+1) = if T^[i] x % 2 = 0 then B x i else 3 * B x i + 2^i) (n : ℕ) (hn : ∀ j, 0 < T^[j] n) (i : ℕ) :
    (A n i : ℝ) * n + B n i ≤ (A n i : ℝ) * n *
      Real.exp ((∑ j ∈ range i, 1 / (T^[j] n : ℝ)) / 3) := by
  induction i with
  | zero => simp [hb]
  | succ i ih =>
    rw [sum_range_succ, add_div, Real.exp_add, hs n i, hu n i]
    have hp : (0:ℝ) < T^[i] n := by exact_mod_cast hn i
    split
    · refine ih.trans ?_
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
    · have he : (2:ℝ)^i * (T^[i] n : ℝ) = (A n i : ℝ) * n + B n i := by
        exact_mod_cast affine hT ha hs hb hu n i
      have hh := exp_step hp he (by positivity) ih
      push_cast
      linarith only [hh]

/-- A bounded normalized offset on any injective positive trajectory. -/
theorem bounded (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (ha : ∀ x, A x 0 = 1)
    (hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i)
    (hb : ∀ x, B x 0 = 0)
    (hu : ∀ x i, B x (i+1) = if T^[i] x % 2 = 0 then B x i else 3 * B x i + 2^i) (n d : ℕ) (hn : ∀ i, 2^d ≤ T^[i] n)
    (hi : Injective (fun i : ℕ => T^[i] n)) (k : ℕ) :
    (B n k : ℝ) ≤ ((n:ℝ) * Real.exp (196 * (49/50 : ℝ)^d / 3)) * A n k := by
  have hp : ∀ i, 0 < T^[i] n := fun i => lt_of_lt_of_le (by positivity) (hn i)
  apply le_trans (le_add_of_nonneg_left (show 0 ≤ (A n k:ℝ)*n by positivity))
  apply (correction hT ha hs hb hu n hp k).trans
  rw [mul_comm _ (A n k : ℝ), ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (reciprocal_sum hT ha hs n d hn hi k) (by norm_num))

end

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R3.H2 := by
  intro h1 h2 n hn h9 h256 h2187
  by_contra h
  let T : ℕ → ℕ := fun x => if x%2 = 0 then x/2 else (3*x+1)/2
  have hT : ∀ x, T x = if x%2 = 0 then x/2 else (3*x+1)/2 := fun _ => rfl
  have hn' : ∀ i : ℕ, 2 < T^[i] n := by
    intro i
    obtain ⟨k,hk⟩ := OMA.R_Erdos1135_erdos_1135_R3.accelerated_iterate T hT n i
    have hn' : n ≤ collatzStep^[k] n := le_of_not_gt fun e => h ⟨k,e⟩
    omega
  let A : ℕ → ℕ → ℕ := fun x => Nat.rec 1
    (fun i a => if T^[i] x % 2 = 0 then a else 3*a)
  let B : ℕ → ℕ → ℕ := fun x => Nat.rec 0
    (fun i b => if T^[i] x % 2 = 0 then b else 3*b+2^i)
  have ha : ∀ x, A x 0 = 1 := fun _ => rfl
  have hs : ∀ x i, A x (i+1) = if T^[i] x % 2 = 0 then A x i else 3 * A x i :=
    fun _ _ => rfl
  have hb : ∀ x, B x 0 = 0 := fun _ => rfl
  have hu : ∀ x i, B x (i+1) = if T^[i] x % 2 = 0 then B x i else 3 * B x i + 2^i :=
    fun _ _ => rfl
  have hi := distinct hT ha hs hb hu h1 n hn'
  have hd (i : ℕ) : 2^i ∣ A n i * n + B n i :=
    ⟨T^[i] n, (affine hT ha hs hb hu n i).symm⟩
  obtain ⟨r,hr⟩ := exists_nat_gt ((n:ℝ) * Real.exp (196 * (49/50 : ℝ)^1 / 3))
  obtain ⟨i, he⟩ := h2 n hn h9 h256 h2187 (A n) (B n) (ha n) (hb n)
    (letters hs hu n) hd r
  have hbi := bounded hT ha hs hb hu n 1 (fun i => by simpa using (hn' i).le) hi i
  have hri := (Nat.cast_lt (α := ℝ)).mpr he
  rw [Nat.cast_mul] at hri
  exact hri.not_ge (hbi.trans (mul_le_mul_of_nonneg_right hr.le (by positivity)))

end OMA.R_Erdos1135_erdos_1135_R3_H2_R2
