import OMAReductions.R_oeis_a007377_R1_H2_R2

-- Reduction oeis-a007377.R1.H2.R2.H2.R1 of step oeis-a007377.R1.H2.R2.H2
-- Credit: @MonMothma1ABY

/-!
A sliding Fourier test for the residual exponents of A007377.

For a zero-free power with D digits, put u = 2^k / 10^D. The fractional parts
of 10^i u stay above 1/9 for i < D, since the units digit is at least two.
This also eliminates the entire leading interval [1/10, 1/9].

The cosine polynomial in trig_factor is nonpositive on the surviving arc,
with constant coefficient 40. Its tenth mode telescopes against the first.
Consequently every window of b ≥ 80 positions has a harmonic h from 1 to 9
whose shifted cosine average is at most -1/32.

The sums in both hypotheses use only upper positions. We take 129 windows with
stride b/128. A harmonic meeting the threshold in the next window already
meets half that threshold in the current one. The mixed moment in H2 thus
prevents the witnessing harmonic from changing. H1 rules out persistence
of a single harmonic, allowing a different escape window for each one.
-/

namespace OMA.R_oeis_a007377_R1_H2_R2_H2_R1

/-- Each individual harmonic has at least one window without a large negative bias.
The window is allowed to depend on the harmonic. -/
def H1 : Prop :=
  ∀ k : ℕ, 10 ^ 9 < k →
    (∀ i : Fin (2 * (k / 8)), 2 ^ k / 10 ^ i.val % 10 ≠ 0) →
    ∀ D : ℕ, 10 ^ D < 9 * 2 ^ k → 2 ^ k < 10 ^ D →
    let d := (D - 2 * (k / 8)) / 256
    let b := 128 * d
    let u := (2 : ℝ) ^ k / 10 ^ D
    let S := fun h t : ℕ => -32 * ∑ j ∈ Finset.range b,
      Real.cos ((h:ℝ) * (2 * Real.pi * (10 ^ (t*d+j) * u - 1 / 18)))
    ∀ h : ℕ, 1 ≤ h → h ≤ 9 → ∃ t : ℕ, t ≤ 128 ∧ S h t < (b:ℝ)

/-- Mixed fourth moments of distinct harmonics. Only the negative parts of the
cosine sums enter. There is no diagonal moment bound. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ^ 9 < k →
    (∀ i : Fin (2 * (k / 8)), 2 ^ k / 10 ^ i.val % 10 ≠ 0) →
    ∀ D : ℕ, 10 ^ D < 9 * 2 ^ k → 2 ^ k < 10 ^ D →
    let d := (D - 2 * (k / 8)) / 256
    let b := 128 * d
    let u := (2 : ℝ) ^ k / 10 ^ D
    let S := fun h t : ℕ => -32 * ∑ j ∈ Finset.range b,
      Real.cos ((h:ℝ) * (2 * Real.pi * (10 ^ (t*d+j) * u - 1 / 18)))
    ∀ h g : ℕ, 1 ≤ h → h ≤ 9 → 1 ≤ g → g ≤ 9 → h ≠ g →
      4 * (∑ t ∈ Finset.range 128, (max 0 (S h t) * max 0 (S g t)) ^ 2) < (b:ℝ) ^ 4

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65d3faec976c138e2cde25c5a6dbb0a7d4ed45f8/proofs/oeis-a007377.R1.H2.R2.H1.lean#L27-L31 (via LTS Wiki)
private lemma zero_mem_of_position {n i : ℕ} (size : 10 ^ i ≤ n)
    (zero : n / 10 ^ i % 10 = 0) : 0 ∈ Nat.digits 10 n := by
  have hi := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr size
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 10), List.getD_eq_getElem _ 0 hi] at zero
  exact zero ▸ List.getElem_mem hi

private lemma rem_sep (n : ℕ) (hu : 2 ≤ n % 10)
    (h : 0 ∉ Nat.digits 10 n) (j : ℕ) (hj : 10 ^ j ≤ n) :
    10 ^ (j+1) < 9 * (n % 10 ^ (j+1)) := by
  induction j with
  | zero => norm_num; omega
  | succ j ih =>
    have hn : n / 10 ^ (j+1) % 10 ≠ 0 := fun z => h (zero_mem_of_position hj z)
    have hi := ih ((Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_succ j)).trans hj)
    have hm := Nat.mod_add_div (n % 10 ^ (j+1+1)) (10 ^ (j+1))
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (Nat.le_succ (j+1))),
        pow_succ 10 (j+1), Nat.mod_mul_right_div_self] at hm
    have hs := Nat.mul_le_mul_left (10 ^ (j+1)) (show 1 ≤ n / 10 ^ (j+1) % 10 by omega)
    rw [pow_succ 10 (j+1)]
    omega

open Real

private lemma arc_bound (x : ℝ) (lo : 1 / 9 < x) (hi : x < 1) :
    50 * Real.cos (2 * π * (x - 1 / 18)) ≤ 47 := by
  have p := Real.pi_pos
  have c : 50 * Real.cos (π / 9) ≤ 47 := by
    have t := Real.cos_three_mul (π / 9)
    rw [show 3 * (π / 9) = π / 3 by ring, Real.cos_pi_div_three] at t
    by_contra! h
    generalize Real.cos (π / 9) = y at t h
    have hy : (47:ℝ) / 50 < y := by linarith
    have hs := mul_pos (sub_pos.mpr hy)
      (show 0 < 4 * (y ^ 2 + y * (47 / 50) + (47 / 50) ^ 2) - 3 by nlinarith [sq_nonneg y])
    linarith
  let t := 2 * π * (x - 1 / 18)
  have hl : π / 9 ≤ t := by dsimp [t]; nlinarith
  have hr : π / 9 ≤ 2 * π - t := by dsimp [t]; nlinarith
  change 50 * Real.cos t ≤ 47
  rcases le_total t π with h | h
  · linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h hl]
  · rw [← Real.cos_two_pi_sub t]
    linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hr]

private lemma harmonic_rec (t a : ℝ) :
    Real.cos ((a + 1) * t) = 2 * Real.cos (a*t) * Real.cos t - Real.cos ((a - 1) * t) := by
  rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub]
  ring

-- The two squared factors are the squared moduli of geometric sums
-- of lengths five and three, the second taken at twice the angle.
set_option maxHeartbeats 1000000 in
private lemma trig_factor (t : ℝ) :
    40 + 115 * Real.cos t + 151 * Real.cos (2 * t) + 172 * Real.cos (3 * t) +
      187 * Real.cos (4 * t) + 205 * Real.cos (5 * t) + 185 * Real.cos (6 * t) +
      130 * Real.cos (7 * t) + 87 * Real.cos (8 * t) + 53 * Real.cos (9 * t) + 25 * Real.cos (10 * t) =
    (50 * Real.cos t - 47) * (1 + Real.cos t) *
      (1 + 2 * Real.cos t + 2 * Real.cos (2 * t)) ^ 2 * (1 + 2 * Real.cos (2 * t)) ^ 2 := by
  have c3 : Real.cos (3 * t) = 2 * Real.cos (2 * t) * Real.cos t - Real.cos t := by
    convert harmonic_rec t 2 using 1 <;> norm_num
  have c4 : Real.cos (4 * t) = 2 * Real.cos (3 * t) * Real.cos t - Real.cos (2 * t) := by
    convert harmonic_rec t 3 using 1 <;> norm_num
  have c5 : Real.cos (5 * t) = 2 * Real.cos (4 * t) * Real.cos t - Real.cos (3 * t) := by
    convert harmonic_rec t 4 using 1 <;> norm_num
  have c6 : Real.cos (6 * t) = 2 * Real.cos (5 * t) * Real.cos t - Real.cos (4 * t) := by
    convert harmonic_rec t 5 using 1 <;> norm_num
  have c7 : Real.cos (7 * t) = 2 * Real.cos (6 * t) * Real.cos t - Real.cos (5 * t) := by
    convert harmonic_rec t 6 using 1 <;> norm_num
  have c8 : Real.cos (8 * t) = 2 * Real.cos (7 * t) * Real.cos t - Real.cos (6 * t) := by
    convert harmonic_rec t 7 using 1 <;> norm_num
  have c9 : Real.cos (9 * t) = 2 * Real.cos (8 * t) * Real.cos t - Real.cos (7 * t) := by
    convert harmonic_rec t 8 using 1 <;> norm_num
  have c10 : Real.cos (10 * t) = 2 * Real.cos (9 * t) * Real.cos t - Real.cos (8 * t) := by
    convert harmonic_rec t 9 using 1 <;> norm_num
  rw [c10, c9, c8, c7, c6, c5, c4, c3, Real.cos_two_mul]
  ring

private lemma mod_arc (n j : ℕ) (hu : 2 ≤ n % 10) (h : 0 ∉ Nat.digits 10 n)
    (hj : 10 ^ j ≤ n) :
    50 * Real.cos (2 * π * ((n : ℝ) / 10 ^ (j+1) - 1 / 18)) ≤ 47 := by
  have hc := rem_sep n hu h j hj
  have hl : 1 / (9:ℝ) < (n % 10 ^ (j+1) : ℕ) / (10 : ℝ) ^ (j+1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm _ (9:ℝ)]
    exact_mod_cast hc
  have hb : (↑(n % 10 ^ (j+1) : ℕ) : ℝ) / 10 ^ (j+1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.mod_lt n (by positivity : 0 < (10:ℕ) ^ (j+1))
  have e : (n:ℝ) = ↑(n % 10 ^ (j+1) : ℕ) +
      10 ^ (j+1) * (↑(n / 10 ^ (j+1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div n (10^(j+1))).symm
  have he : 2 * π * ((n:ℝ) / 10 ^ (j+1) - 1 / 18) =
      2 * π * ((↑(n % 10 ^ (j+1) : ℕ) : ℝ) / 10 ^ (j+1) - 1 / 18) +
        ↑(n / 10 ^ (j+1) : ℕ) * (2 * π) := by
    conv_lhs => rw [e]
    field_simp
    ring
  rw [he, Real.cos_add_nat_mul_two_pi]
  exact arc_bound _ hl hb

private lemma two_units {k : ℕ} (hk : 0 < k) (hf : 0 ∉ Nat.digits 10 (2 ^ k)) :
    2 ≤ 2 ^ k % 10 := by
  have hne : 2 ^ k % 10 ≠ 0 := fun h => hf (zero_mem_of_position (i := 0)
    (n := 2 ^ k) (by simpa using (Nat.one_le_two_pow (n := k))) (by simpa using h))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ] at *
  omega

private lemma angle_next (u : ℝ) (i : ℕ) :
    Real.cos (10 * (2 * π * (10 ^ i * u - 1 / 18))) =
      -Real.cos (2 * π * (10 ^ (i+1) * u - 1 / 18)) := by
  rw [← Real.cos_sub_pi]
  congr 1
  rw [pow_succ]
  ring

private lemma front_arc (n : ℕ) (hu : 2 ≤ n % 10) (h : 0 ∉ Nat.digits 10 n)
    (i : ℕ) (hi : i < (Nat.digits 10 n).length) :
    50 * Real.cos (2 * π * (10 ^ i * ((n:ℝ) / 10 ^ (Nat.digits 10 n).length) - 1 / 18)) ≤ 47 := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, (Nat.digits 10 n).length = i + (j+1) :=
    ⟨(Nat.digits 10 n).length - i - 1, by omega⟩
  have he : (10:ℝ) ^ i * ((n:ℝ) / 10 ^ (Nat.digits 10 n).length) = (n:ℝ) / 10 ^ (j+1) := by
    rw [hj, pow_add]
    field_simp
  rw [he]
  exact mod_arc n j hu h ((Nat.lt_digits_length_iff (by decide : 1 < 10) n).mp (by omega))

private lemma leading_band (n : ℕ) (hu : 2 ≤ n % 10) (h : 0 ∉ Nat.digits 10 n)
    (hd : 0 < (Nat.digits 10 n).length) : 10 ^ (Nat.digits 10 n).length < 9 * n := by
  have ht : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by decide)
  obtain ⟨j,hj⟩ : ∃ j : ℕ, (Nat.digits 10 n).length = j+1 :=
    ⟨(Nat.digits 10 n).length - 1, by omega⟩
  have hr := rem_sep n hu h j ((Nat.lt_digits_length_iff (by decide : 1 < 10) n).mp (by omega))
  rw [← hj, Nat.mod_eq_of_lt ht] at hr
  exact hr

-- The frequency shift leaves only a boundary term of size at most 50.
set_option maxHeartbeats 600000 in
private lemma block_bound (f : ℕ → ℝ) (b : ℕ)
    (good : ∀ j < b, 50 * Real.cos (f j) ≤ 47)
    (step : ∀ j, Real.cos (10 * f j) = -Real.cos (f (j+1))) :
    90 * (∑ j ∈ Finset.range b, Real.cos (1 * f j)) +
      151 * (∑ j ∈ Finset.range b, Real.cos (2 * f j)) +
      172 * (∑ j ∈ Finset.range b, Real.cos (3 * f j)) +
      187 * (∑ j ∈ Finset.range b, Real.cos (4 * f j)) +
      205 * (∑ j ∈ Finset.range b, Real.cos (5 * f j)) +
      185 * (∑ j ∈ Finset.range b, Real.cos (6 * f j)) +
      130 * (∑ j ∈ Finset.range b, Real.cos (7 * f j)) +
      87 * (∑ j ∈ Finset.range b, Real.cos (8 * f j)) +
      53 * (∑ j ∈ Finset.range b, Real.cos (9 * f j)) ≤
      -(40 * (b:ℝ)) + 25 * (Real.cos (f b) - Real.cos (f 0)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hh := ih (fun j hj => good j (by omega))
    have hp : (50 * Real.cos (f b) - 47) * (1 + Real.cos (f b)) *
        (1 + 2 * Real.cos (f b) + 2 * Real.cos (2 * f b)) ^ 2 *
        (1 + 2 * Real.cos (2 * f b)) ^ 2 ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (good b (by omega)))
        (by linarith [Real.neg_one_le_cos (f b)])
    rw [← trig_factor (f b), step b] at hp
    simp only [Finset.sum_range_succ, Nat.cast_succ, one_mul] at hh ⊢
    linarith only [hh, hp]

-- The nine weights sum to 1260 and 40b - 50 ≥ 1260b/32 when b ≥ 80.
private lemma biased_mode (f : ℕ → ℝ) (b : ℕ) (hb : 80 ≤ b)
    (good : ∀ j < b, 50 * Real.cos (f j) ≤ 47)
    (step : ∀ j, Real.cos (10 * f j) = -Real.cos (f (j+1))) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 9 ∧
      32 * (∑ j ∈ Finset.range b, Real.cos ((h:ℝ) * f j)) ≤ -(b:ℝ) := by
  have a := block_bound f b good step
  have h1 := Real.cos_le_one (f b)
  have h2 := Real.neg_one_le_cos (f 0)
  have hh : (80:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  by_contra! neg
  have t1 := neg 1 (by decide) (by decide)
  have t2 := neg 2 (by decide) (by decide)
  have t3 := neg 3 (by decide) (by decide)
  have t4 := neg 4 (by decide) (by decide)
  have t5 := neg 5 (by decide) (by decide)
  have t6 := neg 6 (by decide) (by decide)
  have t7 := neg 7 (by decide) (by decide)
  have t8 := neg 8 (by decide) (by decide)
  have t9 := neg 9 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

private lemma slide_lower (f : ℕ → ℝ) (b d : ℕ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) :
    (∑ j ∈ Finset.range b, f (d+j)) - 2 * (d:ℝ) ≤ (∑ j ∈ Finset.range b, f j) := by
  have e := Finset.sum_range_add f d b
  rw [add_comm d b, Finset.sum_range_add f b d] at e
  have hi : (∑ j ∈ Finset.range d, f (b+j)) ≤ (d:ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.range d) (fun j _ => (hf (b+j)).2)
  have lo : -(d:ℝ) ≤ (∑ j ∈ Finset.range d, f j) := by
    simpa using Finset.sum_le_sum (s := Finset.range d) (fun j _ => (hf j).1)
  linarith

private lemma slide_upper (f : ℕ → ℝ) (b d : ℕ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) :
    (∑ j ∈ Finset.range b, f j) ≤ (∑ j ∈ Finset.range b, f (d+j)) + 2 * (d:ℝ) := by
  have e := slide_lower (fun i => -f i) b d (by
    intro i
    constructor <;> linarith [(hf i).1, (hf i).2])
  simp only [Finset.sum_neg_distrib] at e
  linarith

-- One change of witness would contribute at least B^4/4 at time t alone.
private lemma cannot_switch (S : ℕ → ℕ → ℝ) (B : ℝ) (hb : 0 < B)
    (m : ∀ h g : ℕ, 1 ≤ h → h ≤ 9 → 1 ≤ g → g ≤ 9 → h ≠ g →
      4 * (∑ t ∈ Finset.range 128, (max 0 (S h t) * max 0 (S g t)) ^ 2) < B ^ 4)
    (slide : ∀ g t, S g (t+1) ≤ S g t + B / 2)
    (h g t : ℕ) (hl : 1 ≤ h) (hu : h ≤ 9) (gl : 1 ≤ g) (gu : g ≤ 9)
    (ht : t < 128) (p : B ≤ S h t) (q : B ≤ S g (t+1)) : h = g := by
  by_contra ne
  have s := m h g hl hu gl gu ne
  have z : (max 0 (S h t) * max 0 (S g t)) ^ 2 ≤
      ∑ i ∈ Finset.range 128, (max 0 (S h i) * max 0 (S g i)) ^ 2 :=
    Finset.single_le_sum (f := fun i => (max 0 (S h i) * max 0 (S g i)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_range.mpr ht)
  have p' : B ≤ max 0 (S h t) := p.trans (le_max_right _ _)
  have q' : B / 2 ≤ max 0 (S g t) :=
    le_trans (by linarith [slide g t] : B / 2 ≤ S g t) (le_max_right _ _)
  have r := mul_le_mul p' q' (by positivity) (le_trans hb.le p')
  have r2 := pow_le_pow_left₀ (by positivity) r 2
  linarith only [s, z, r2]

private lemma window_escape (S : ℕ → ℕ → ℝ) (B : ℝ) (hb : 0 < B)
    (escape : ∀ h : ℕ, 1 ≤ h → h ≤ 9 → ∃ t : ℕ, t ≤ 128 ∧ S h t < B)
    (m : ∀ h g : ℕ, 1 ≤ h → h ≤ 9 → 1 ≤ g → g ≤ 9 → h ≠ g →
      4 * (∑ t ∈ Finset.range 128, (max 0 (S h t) * max 0 (S g t)) ^ 2) < B ^ 4)
    (slide : ∀ g t, S g (t+1) ≤ S g t + B / 2)
    (bad : ∀ t : ℕ, t ≤ 128 → ∃ h : ℕ, 1 ≤ h ∧ h ≤ 9 ∧ B ≤ S h t) : False := by
  obtain ⟨h,hl,hu,p⟩ := bad 0 (by decide)
  have persists : ∀ t : ℕ, t ≤ 128 → B ≤ S h t := by
    intro t ht
    induction t with
    | zero => exact p
    | succ t ih =>
      obtain ⟨g,gl,gu,q⟩ := bad (t+1) ht
      have e := cannot_switch S B hb m slide h g t hl hu gl gu ht (ih (by omega)) q
      exact e.symm ▸ q
  obtain ⟨t,ht,r⟩ := escape h hl hu
  exact (persists t ht).not_gt r

-- There is room for the upper windows by 10^3 ≤ 2^10.
private lemma high_region (k : ℕ) : 10 ^ (2 * (k / 8) + k / 20) ≤ 2 ^ k := by
  have ha : 10 * (2 * (k / 8) + k / 20) ≤ 3 * k := by omega
  apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
  rw [← pow_mul, mul_comm _ 10, ← pow_mul, mul_comm k 10]
  refine (Nat.pow_le_pow_right (by decide) ha).trans ?_
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private lemma grid (u : ℝ) (d : ℕ) (hd : 1 ≤ d)
    (arc : ∀ i < 256 * d, 50 * Real.cos (2 * π * (10 ^ i * u - 1 / 18)) ≤ 47) :
    let b := 128 * d
    let S := fun h t : ℕ => -32 * ∑ j ∈ Finset.range b,
      Real.cos ((h:ℝ) * (2 * π * (10 ^ (t*d+j) * u - 1 / 18)))
    (∀ h : ℕ, 1 ≤ h → h ≤ 9 → ∃ t : ℕ, t ≤ 128 ∧ S h t < (b:ℝ)) →
    (∀ h g : ℕ, 1 ≤ h → h ≤ 9 → 1 ≤ g → g ≤ 9 → h ≠ g →
      4 * (∑ t ∈ Finset.range 128, (max 0 (S h t) * max 0 (S g t)) ^ 2) < (b:ℝ) ^ 4) → False := by
  intro b S escape m
  have hb : 80 ≤ b := by dsimp [b]; omega
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  apply window_escape S (b:ℝ) bp escape m
  · intro g t
    let f := fun j : ℕ => Real.cos ((g:ℝ) * (2 * π * (10 ^ (t*d+j) * u - 1 / 18)))
    have hl := slide_upper f b d (fun _ => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
    have e : S g (t+1) = -32 * ∑ j ∈ Finset.range b, f (d+j) := by
      simp only [S, f, Nat.add_mul, one_mul, Nat.add_assoc]
    rw [e]
    change _ ≤ -32 * (∑ j ∈ Finset.range b, f j) + (b:ℝ) / 2
    have bc : (b:ℝ) = 128 * (d:ℝ) := by simp [b]
    linarith
  · intro t ht
    let f := fun j : ℕ => 2 * π * (10 ^ (t*d+j) * u - 1 / 18)
    have good : ∀ j < b, 50 * Real.cos (f j) ≤ 47 := by
      intro j hj
      have e := Nat.mul_le_mul_right d ht
      exact arc _ (by dsimp [b] at hj; omega : t*d+j < 256*d)
    obtain ⟨h,l,r,z⟩ := biased_mode f b hb good (fun j => angle_next u (t*d+j))
    refine ⟨h,l,r,?_⟩
    change (b:ℝ) ≤ -32 * (∑ j ∈ Finset.range b, Real.cos ((h:ℝ) * f j))
    linarith

theorem main : H1 → H2 → OMA.R_oeis_a007377_R1_H2_R2.H2 := by
  intro h₁ h₂ k hk low
  by_contra hf
  let D := (Nat.digits 10 (2 ^ k)).length
  have len : 2 * (k / 8) + k / 20 < D :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (high_region k)
  have hu := two_units (show 0 < k by omega) hf
  have lo : 10 ^ D < 9 * 2 ^ k := leading_band _ hu hf (by change 0 < D; omega)
  have hi : 2 ^ k < 10 ^ D := Nat.lt_base_pow_length_digits (by decide)
  let d := (D - 2 * (k / 8)) / 256
  have hd : 1 ≤ d := by dsimp [d]; omega
  apply grid ((2:ℝ)^k / 10^D) d hd _ (h₁ k hk low D lo hi) (h₂ k hk low D lo hi)
  intro i h
  have h' : i < D := by dsimp [d] at h; omega
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using front_arc (2 ^ k) hu hf i h'

end OMA.R_oeis_a007377_R1_H2_R2_H2_R1
