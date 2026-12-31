import OMAReductions.R_oeis_a165722_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a165722.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @BAIPIAOKER
-- Uses: the R1 digit identities and @thread3d's division into two lower blocks.
-- Related work: @StarrySky123123 and @parton69 on earlier digit ranges.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/299535
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/409699
-- Source: https://oeis.org/A165722

/-!
The middle block has a uniform margin of 417, attained at k = 4547.
The same computation certifies the two adjacent blocks. To relate the top
one to R1, subtract the digit areas at the two cuts and compare the boundary
fractions strictly. This gives a criterion for every k ≥ 2. Both residue
inequalities then follow up to 8800, with no probabilistic assumptions.
-/

namespace OMA.Decimal

open OMA.R_oeis_a165722_R1

private theorem size (k : ℕ) (hk : 0 < k) : 16 ^ k < 10 ^ (121 * k / 100 + 1) := by
  by_contra! he
  have hh := Nat.pow_le_pow_left he 100
  rw [← pow_mul, ← pow_mul, Nat.mul_comm k 100, pow_mul 16] at hh
  have h1 : (16 ^ 100) ^ k < (10 ^ 121) ^ k :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  rw [← pow_mul 10] at h1
  exact (not_lt_of_ge hh) (h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem units (k : ℕ) : 16 ^ k % 10 ≠ 0 := by
  intro e
  have h := dvd_trans (by decide : 5 ∣ 10) (Nat.dvd_iff_mod_eq_zero.mpr e)
  exact (by decide : ¬ 5 ∣ 16) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)

/-- The cut fraction strictly dominates the final fraction. -/
private theorem carry (k : ℕ) (hk : 2 ≤ k) :
    ((16 ^ k : ℕ) : ℚ) / 10 ^ (2 * k) <
      ((16 ^ k % 10 ^ (3 * k / 5) : ℕ) : ℚ) / 10 ^ (3 * k / 5) := by
  have hr : 0 < 16 ^ k % 10 ^ (3 * k / 5) := by
    apply Nat.pos_of_ne_zero
    intro e
    apply units k
    apply Nat.dvd_iff_mod_eq_zero.mp
    exact dvd_trans (dvd_pow_self 10 (by omega)) (Nat.dvd_iff_mod_eq_zero.mpr e)
  have hy : 16 ^ k < 10 ^ (2 * k - 3 * k / 5) :=
    lt_of_lt_of_le (size k (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : 16 ^ k * 10 ^ (3 * k / 5) < 10 ^ (2 * k) := by
    have h := Nat.mul_lt_mul_of_pos_right hy (by positivity : 0 < 10 ^ (3 * k / 5))
    rwa [← pow_add, Nat.sub_add_cancel (by omega : 3 * k / 5 ≤ 2 * k)] at h
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have he : 16 ^ k * 10 ^ (3 * k / 5) < 16 ^ k % 10 ^ (3 * k / 5) * 10 ^ (2 * k) :=
    hc.trans_le (Nat.le_mul_of_pos_left _ hr)
  exact_mod_cast he

/-- A pointwise integer criterion for the entire upper branch of R1. -/
theorem upper_iff (k : ℕ) (hk : 2 ≤ k) :
    (9 * ∑ j ∈ Finset.Ico (3 * k / 5) (2 * k),
      ((2 ^ (4 * k - (j + 1)) % 5 ^ (j + 1) : ℕ) : ℚ) / 5 ^ (j + 1) ≤ 3 * (k : ℚ)) ↔
      (Nat.digits 10 (16 ^ k / 10 ^ (3 * k / 5))).sum < 3 * k := by
  let y := 16 ^ k
  let h := 3 * k / 5
  let f (j : ℕ) : ℚ := ((y % 10 ^ (j + 1) : ℕ) : ℚ) / 10 ^ (j + 1)
  have he : ∑ j ∈ Finset.Ico h (2 * k), f j =
      ∑ j ∈ Finset.Ico (3 * k / 5) (2 * k),
        ((2 ^ (4 * k - (j + 1)) % 5 ^ (j + 1) : ℕ) : ℚ) / 5 ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact power_remainder (by have := Finset.mem_Ico.mp hj; omega)
  have cut : h ≤ 2 * k := by dsimp [h]; omega
  rw [← he, Finset.sum_Ico_eq_sub f cut]
  have a := digit_area y h
  have b := digit_area y (2 * k)
  have hy : y < 10 ^ (2 * k) :=
    lt_of_lt_of_le (size k (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.div_eq_of_lt hy, Nat.digits_zero, List.sum_nil, Nat.cast_zero, zero_add,
    Nat.mod_eq_of_lt hy] at b
  have c : (y : ℚ) / 10 ^ (2 * k) < ((y % 10 ^ h : ℕ) : ℚ) / 10 ^ h := carry k hk
  have d : ((y % 10 ^ h : ℕ) : ℚ) / 10 ^ h < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.mod_lt y (by positivity : 0 < 10 ^ h))
  have e : 0 ≤ (y : ℚ) / 10 ^ (2 * k) := by positivity
  change _ ↔ (Nat.digits 10 (y / 10 ^ h)).sum < 3 * k
  dsimp only [f]
  constructor
  · intro hr
    have lt : ((Nat.digits 10 (y / 10 ^ h)).sum : ℚ) < 3 * (k : ℚ) := by
      linarith only [a, b, c, hr]
    exact_mod_cast lt
  · intro hd
    have le : ((Nat.digits 10 (y / 10 ^ h)).sum : ℚ) + 1 ≤ 3 * (k : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt hd
    linarith only [a, b, d, e, le]

/-
In a chunk, the quotient at position i contributes 1 and -10 in
consecutive digit differences. Its net contribution is -9.
Primitive Nat operations keep kernel reduction of each chunk small.
-/
private def piece (x : ℕ) : ℕ :=
  Nat.sub x (Nat.mul 9
    (Nat.add (Nat.add (Nat.div x 10) (Nat.div x 100))
     (Nat.add (Nat.add (Nat.div x 1000) (Nat.div x 10000))
     (Nat.add (Nat.add (Nat.div x 100000) (Nat.div x 1000000))
     (Nat.add (Nat.add (Nat.div x 10000000) (Nat.div x 100000000))
     (Nat.add (Nat.add (Nat.div x 1000000000) (Nat.div x 10000000000))
     (Nat.add (Nat.add (Nat.div x 100000000000) (Nat.div x 1000000000000))
     (Nat.add (Nat.add (Nat.div x 10000000000000) (Nat.div x 100000000000000))
     (Nat.add (Nat.add (Nat.div x 1000000000000000) (Nat.div x 10000000000000000))
     (Nat.div x 100000000000000000))))))))))

private theorem diff (x : ℕ) :
    (Nat.digits 10 x).sum + 10 * (x / 10) = x + (Nat.digits 10 (x / 10)).sum := by
  rw [step x]
  omega

set_option maxHeartbeats 1500000 in
private theorem piece_eq (x : ℕ) (hx : x < 1000000000000000000) :
    piece x = (Nat.digits 10 x).sum := by
  change x - 9 * ((x / 10 + x / 100) + ((x / 1000 + x / 10000) + ((x / 100000 + x / 1000000) +
    ((x / 10000000 + x / 100000000) + ((x / 1000000000 + x / 10000000000) + ((x / 100000000000 + x / 1000000000000) +
    ((x / 10000000000000 + x / 100000000000000) + ((x / 1000000000000000 + x / 10000000000000000) + x / 100000000000000000)))))))) = _
  have h0 := diff x
  have h1 := diff (x / 10)
  have h2 := diff (x / 100)
  have h3 := diff (x / 1000)
  have h4 := diff (x / 10000)
  have h5 := diff (x / 100000)
  have h6 := diff (x / 1000000)
  have h7 := diff (x / 10000000)
  have h8 := diff (x / 100000000)
  have h9 := diff (x / 1000000000)
  have h10 := diff (x / 10000000000)
  have h11 := diff (x / 100000000000)
  have h12 := diff (x / 1000000000000)
  have h13 := diff (x / 10000000000000)
  have h14 := diff (x / 100000000000000)
  have h15 := diff (x / 1000000000000000)
  have h16 := diff (x / 10000000000000000)
  have h17 := diff (x / 100000000000000000)
  norm_num only [Nat.div_div_eq_div_mul, Nat.reduceMul] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  rw [Nat.div_eq_of_lt hx, Nat.digits_zero, List.sum_nil] at h17
  have e : x = (Nat.digits 10 x).sum + 9 * ((x / 10 + x / 100) + ((x / 1000 + x / 10000) + ((x / 100000 + x / 1000000) +
    ((x / 10000000 + x / 100000000) + ((x / 1000000000 + x / 10000000000) + ((x / 100000000000 + x / 1000000000000) +
    ((x / 10000000000000 + x / 100000000000000) + ((x / 1000000000000000 + x / 10000000000000000) + x / 100000000000000000)))))))) := by
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
  exact Nat.sub_eq_of_eq_add e

private def total : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, x => Nat.add (piece (Nat.mod x 1000000000000000000))
      (total j (Nat.div x 1000000000000000000))

private theorem total_eq (d x : ℕ) (hx : x < 10 ^ (18 * d)) :
    total d x = (Nat.digits 10 x).sum := by
  induction d generalizing x with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at hx
    simp [total, show x = 0 by omega]
  | succ d ih =>
    rw [Nat.mul_succ, Nat.pow_add] at hx
    have hq : x / 1000000000000000000 < 10 ^ (18 * d) :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 1000000000000000000)).mpr hx
    have hr : x % 1000000000000000000 < 1000000000000000000 :=
      Nat.mod_lt _ (by decide)
    have h := A165722R1H1Helpers.digsum_add_mul_pow
      (x / 10 ^ 18) (x % 10 ^ 18) 18 hr
    rw [Nat.mod_add_div] at h
    change piece (x % 1000000000000000000) + total d (x / 1000000000000000000) = _
    rw [piece_eq _ hr, ih _ hq]
    exact h.symm

private def low (k : ℕ) : ℕ :=
  total ((3 * k / 10 + 17) / 18) (16 ^ k % 10 ^ (3 * k / 10))

private def mid (k : ℕ) : ℕ :=
  total ((3 * k / 5 - 3 * k / 10 + 17) / 18)
    ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))

private def high (k : ℕ) : ℕ :=
  total ((61 * k / 100 + 19) / 18) (16 ^ k / 10 ^ (3 * k / 5))

private theorem low_eq (k : ℕ) :
    low k = (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 10))).sum := by
  apply total_eq
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem mid_eq (k : ℕ) :
    mid k = (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum := by
  apply total_eq
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 ^ (3 * k / 10))).mpr
  rw [← Nat.pow_add]
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem high_eq (k : ℕ) (hk : 0 < k) :
    high k = (Nat.digits 10 (16 ^ k / 10 ^ (3 * k / 5))).sum := by
  apply total_eq
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 ^ (3 * k / 5))).mpr
  rw [← Nat.pow_add]
  exact lt_of_lt_of_le (size k hk) (Nat.pow_le_pow_right (by decide) (by omega))

private def good (k : ℕ) : Bool :=
  decide (low k + 335 ≤ 3 * k / 2) &&
  (decide (mid k + 417 ≤ 3 * k - 3 * k / 2) && decide (high k + 821 ≤ 3 * k))

private def early (k : ℕ) : Bool :=
  decide (total ((3 * k / 5 + 17) / 18) (16 ^ k % 10 ^ (3 * k / 5)) ≤ 3 * k) &&
  decide (high k < 3 * k)

private def Band (P : ℕ → Bool) (l r : ℕ) : Prop :=
  ∀ x, l ≤ x → x < r → P x = true

private theorem Band.pack {P : ℕ → Bool} {l r : ℕ}
    (h : ∀ i : Fin (r-l), P (l+i.val) = true) : Band P l r := by
  intro x hx hy
  have hh := h ⟨x-l, by omega⟩
  change P (l+(x-l)) = true at hh
  rwa [Nat.add_sub_of_le hx] at hh

private theorem Band.join {P : ℕ → Bool} {l m r : ℕ}
    (ha : Band P l m) (hb : Band P m r) : Band P l r := by
  intro x hx hy
  rcases lt_or_ge x m with e | e
  · exact ha x hx e
  · exact hb x e hy

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_603 : Band early 603 683 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_683 : Band early 683 763 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_763 : Band early 763 843 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_843 : Band early 843 923 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_923 : Band early 923 1003 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1003 : Band early 1003 1083 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1083 : Band early 1083 1163 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1163 : Band early 1163 1243 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1243 : Band early 1243 1323 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1323 : Band early 1323 1403 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1403 : Band early 1403 1483 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1483 : Band early 1483 1563 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1563 : Band early 1563 1643 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1643 : Band early 1643 1723 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1723 : Band early 1723 1803 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1803 : Band early 1803 1883 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1883 : Band early 1883 1963 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_1963 : Band early 1963 2043 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2043 : Band early 2043 2123 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2123 : Band early 2123 2203 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2203 : Band early 2203 2283 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2283 : Band early 2283 2363 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2363 : Band early 2363 2443 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2443 : Band early 2443 2523 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2523 : Band early 2523 2603 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2603 : Band early 2603 2683 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2683 : Band early 2683 2763 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2763 : Band early 2763 2843 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2843 : Band early 2843 2923 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_2923 : Band early 2923 3003 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3003 : Band early 3003 3083 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3083 : Band early 3083 3163 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3163 : Band early 3163 3243 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3243 : Band early 3243 3323 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3323 : Band early 3323 3403 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3403 : Band early 3403 3483 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3483 : Band early 3483 3563 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3563 : Band early 3563 3643 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3643 : Band early 3643 3723 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3723 : Band early 3723 3803 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3803 : Band early 3803 3883 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3883 : Band early 3883 3963 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_3963 : Band early 3963 4043 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_4043 : Band early 4043 4123 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_4123 : Band early 4123 4203 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_4203 : Band early 4203 4283 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_4283 : Band early 4283 4363 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem early_4363 : Band early 4363 4401 :=
  Band.pack (by decide +kernel)

private theorem early_all : Band early 603 4401 :=
  (Band.join
    (Band.join
      (Band.join
        (Band.join
          (Band.join (Band.join early_603 early_683) (Band.join early_763 early_843))
          (Band.join (Band.join early_923 early_1003) (Band.join early_1083 early_1163)))
        (Band.join
          (Band.join (Band.join early_1243 early_1323) (Band.join early_1403 early_1483))
          (Band.join (Band.join early_1563 early_1643) (Band.join early_1723 early_1803))))
      (Band.join
        (Band.join
          (Band.join (Band.join early_1883 early_1963) (Band.join early_2043 early_2123))
          (Band.join (Band.join early_2203 early_2283) (Band.join early_2363 early_2443)))
        (Band.join
          (Band.join (Band.join early_2523 early_2603) (Band.join early_2683 early_2763))
          (Band.join (Band.join early_2843 early_2923) (Band.join early_3003 early_3083)))))
    (Band.join
      (Band.join
        (Band.join (Band.join early_3163 early_3243) (Band.join early_3323 early_3403))
        (Band.join (Band.join early_3483 early_3563) (Band.join early_3643 early_3723)))
      (Band.join
        (Band.join (Band.join early_3803 early_3883) (Band.join early_3963 early_4043))
        (Band.join (Band.join early_4123 early_4203) (Band.join early_4283 early_4363)))))

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4401 : Band good 4401 4441 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4441 : Band good 4441 4481 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4481 : Band good 4481 4521 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4521 : Band good 4521 4561 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4561 : Band good 4561 4601 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4601 : Band good 4601 4641 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4641 : Band good 4641 4681 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4681 : Band good 4681 4721 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4721 : Band good 4721 4761 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4761 : Band good 4761 4801 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4801 : Band good 4801 4841 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4841 : Band good 4841 4881 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4881 : Band good 4881 4921 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4921 : Band good 4921 4961 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_4961 : Band good 4961 5001 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5001 : Band good 5001 5041 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5041 : Band good 5041 5081 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5081 : Band good 5081 5121 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5121 : Band good 5121 5161 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5161 : Band good 5161 5201 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5201 : Band good 5201 5241 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5241 : Band good 5241 5281 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5281 : Band good 5281 5321 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5321 : Band good 5321 5361 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5361 : Band good 5361 5401 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5401 : Band good 5401 5441 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5441 : Band good 5441 5481 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5481 : Band good 5481 5521 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5521 : Band good 5521 5561 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5561 : Band good 5561 5601 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5601 : Band good 5601 5641 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5641 : Band good 5641 5681 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5681 : Band good 5681 5721 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5721 : Band good 5721 5761 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5761 : Band good 5761 5801 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5801 : Band good 5801 5841 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5841 : Band good 5841 5881 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5881 : Band good 5881 5921 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5921 : Band good 5921 5961 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_5961 : Band good 5961 6001 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6001 : Band good 6001 6041 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6041 : Band good 6041 6081 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6081 : Band good 6081 6121 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6121 : Band good 6121 6161 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6161 : Band good 6161 6201 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6201 : Band good 6201 6241 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6241 : Band good 6241 6281 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6281 : Band good 6281 6321 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6321 : Band good 6321 6361 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6361 : Band good 6361 6401 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6401 : Band good 6401 6441 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6441 : Band good 6441 6481 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6481 : Band good 6481 6521 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6521 : Band good 6521 6561 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6561 : Band good 6561 6601 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6601 : Band good 6601 6641 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6641 : Band good 6641 6681 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6681 : Band good 6681 6721 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6721 : Band good 6721 6761 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6761 : Band good 6761 6801 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6801 : Band good 6801 6841 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6841 : Band good 6841 6881 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6881 : Band good 6881 6921 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6921 : Band good 6921 6961 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_6961 : Band good 6961 7001 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7001 : Band good 7001 7041 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7041 : Band good 7041 7081 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7081 : Band good 7081 7121 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7121 : Band good 7121 7161 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7161 : Band good 7161 7201 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7201 : Band good 7201 7241 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7241 : Band good 7241 7281 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7281 : Band good 7281 7321 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7321 : Band good 7321 7361 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7361 : Band good 7361 7401 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7401 : Band good 7401 7441 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7441 : Band good 7441 7481 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7481 : Band good 7481 7521 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7521 : Band good 7521 7561 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7561 : Band good 7561 7601 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7601 : Band good 7601 7641 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7641 : Band good 7641 7681 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7681 : Band good 7681 7721 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7721 : Band good 7721 7761 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7761 : Band good 7761 7801 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7801 : Band good 7801 7841 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7841 : Band good 7841 7881 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7881 : Band good 7881 7921 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7921 : Band good 7921 7961 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_7961 : Band good 7961 8001 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8001 : Band good 8001 8041 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8041 : Band good 8041 8081 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8081 : Band good 8081 8121 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8121 : Band good 8121 8161 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8161 : Band good 8161 8201 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8201 : Band good 8201 8241 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8241 : Band good 8241 8281 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8281 : Band good 8281 8321 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8321 : Band good 8321 8361 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8361 : Band good 8361 8401 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8401 : Band good 8401 8441 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8441 : Band good 8441 8481 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8481 : Band good 8481 8521 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8521 : Band good 8521 8561 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8561 : Band good 8561 8601 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8601 : Band good 8601 8641 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8641 : Band good 8641 8681 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8681 : Band good 8681 8721 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8721 : Band good 8721 8761 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem good_8761 : Band good 8761 8801 :=
  Band.pack (by decide +kernel)

private theorem good_all : Band good 4401 8801 :=
  (Band.join
    (Band.join
      (Band.join
        (Band.join
          (Band.join
            (Band.join (Band.join good_4401 good_4441) (Band.join good_4481 good_4521))
            (Band.join (Band.join good_4561 good_4601) (Band.join good_4641 good_4681)))
          (Band.join
            (Band.join (Band.join good_4721 good_4761) (Band.join good_4801 good_4841))
            (Band.join (Band.join good_4881 good_4921) (Band.join good_4961 good_5001))))
        (Band.join
          (Band.join
            (Band.join (Band.join good_5041 good_5081) (Band.join good_5121 good_5161))
            (Band.join (Band.join good_5201 good_5241) (Band.join good_5281 good_5321)))
          (Band.join
            (Band.join (Band.join good_5361 good_5401) (Band.join good_5441 good_5481))
            (Band.join (Band.join good_5521 good_5561) (Band.join good_5601 good_5641)))))
      (Band.join
        (Band.join
          (Band.join
            (Band.join (Band.join good_5681 good_5721) (Band.join good_5761 good_5801))
            (Band.join (Band.join good_5841 good_5881) (Band.join good_5921 good_5961)))
          (Band.join
            (Band.join (Band.join good_6001 good_6041) (Band.join good_6081 good_6121))
            (Band.join (Band.join good_6161 good_6201) (Band.join good_6241 good_6281))))
        (Band.join
          (Band.join
            (Band.join (Band.join good_6321 good_6361) (Band.join good_6401 good_6441))
            (Band.join (Band.join good_6481 good_6521) (Band.join good_6561 good_6601)))
          (Band.join
            (Band.join (Band.join good_6641 good_6681) (Band.join good_6721 good_6761))
            (Band.join (Band.join good_6801 good_6841) (Band.join good_6881 good_6921))))))
    (Band.join
      (Band.join
        (Band.join
          (Band.join
            (Band.join (Band.join good_6961 good_7001) (Band.join good_7041 good_7081))
            (Band.join (Band.join good_7121 good_7161) (Band.join good_7201 good_7241)))
          (Band.join
            (Band.join (Band.join good_7281 good_7321) (Band.join good_7361 good_7401))
            (Band.join (Band.join good_7441 good_7481) (Band.join good_7521 good_7561))))
        (Band.join
          (Band.join
            (Band.join (Band.join good_7601 good_7641) (Band.join good_7681 good_7721))
            (Band.join (Band.join good_7761 good_7801) (Band.join good_7841 good_7881)))
          (Band.join
            (Band.join (Band.join good_7921 good_7961) (Band.join good_8001 good_8041))
            (Band.join (Band.join good_8081 good_8121) (Band.join good_8161 good_8201)))))
      (Band.join
        (Band.join
          (Band.join (Band.join good_8241 good_8281) (Band.join good_8321 good_8361))
          (Band.join (Band.join good_8401 good_8441) (Band.join good_8481 good_8521)))
        (Band.join
          (Band.join (Band.join good_8561 good_8601) (Band.join good_8641 good_8681))
          (Band.join good_8721 good_8761)))))

/-- Simultaneous margins for all three blocks on the new interval. -/
theorem margins (k : ℕ) (hlo : 4400 < k) (hhi : k ≤ 8800) :
    (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 10))).sum + 335 ≤ 3 * k / 2 ∧
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum + 417 ≤
      3 * k - 3 * k / 2 ∧
    (Nat.digits 10 (16 ^ k / 10 ^ (3 * k / 5))).sum + 821 ≤ 3 * k := by
  have h := good_all k hlo (by omega)
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, low_eq, mid_eq,
    high_eq k (by omega)] at h
  exact h

private theorem pair (k : ℕ) (hlo : 602 < k) (hhi : k ≤ 8800) :
    (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 5))).sum ≤ 3 * k ∧
    (Nat.digits 10 (16 ^ k / 10 ^ (3 * k / 5))).sum < 3 * k := by
  by_cases h : k ≤ 4400
  · have a := early_all k hlo (by omega)
    have b : 16 ^ k % 10 ^ (3 * k / 5) < 10 ^ (18 * ((3 * k / 5 + 17) / 18)) :=
      lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [early, Bool.and_eq_true, decide_eq_true_eq, total_eq _ _ b,
      high_eq k (by omega)] at a
    exact a
  · have m := margins k (by omega) hhi
    rw [A165722R1H1Helpers.digsum_mod_pow_split (16 ^ k) (3 * k / 10) (3 * k / 5) (by omega)]
    omega

/-- Both hypotheses of the first reduction on the finite interval. -/
theorem residues (k : ℕ) (hlo : 602 < k) (hhi : k ≤ 8800) :
    (9 * ∑ j ∈ Finset.range (3 * k / 5),
      ((2 ^ (4 * k - (j + 1)) % 5 ^ (j + 1) : ℕ) : ℚ) / 5 ^ (j + 1) ≤ 3 * (k : ℚ)) ∧
    (9 * ∑ j ∈ Finset.Ico (3 * k / 5) (2 * k),
      ((2 ^ (4 * k - (j + 1)) % 5 ^ (j + 1) : ℕ) : ℚ) / 5 ^ (j + 1) ≤ 3 * (k : ℚ)) := by
  obtain ⟨a, b⟩ := pair k hlo hhi
  exact ⟨A165722R1H1Helpers.lower_sum_le_of_digsum a, (upper_iff k (by omega)).mpr b⟩

/-- The original digit-sum inequality through the last certified exponent. -/
theorem through (k : ℕ) (hlo : 223 < k) (hhi : k ≤ 8800) :
    (Nat.digits 10 (16 ^ k - 1)).sum < 6 * k := by
  by_cases h : k ≤ 602
  · exact initial_range ⟨k, by omega⟩ hlo
  obtain ⟨a, b⟩ := pair k (by omega) hhi
  have c := A165722R1H1Helpers.digsum_add_mul_pow
    (16 ^ k / 10 ^ (3 * k / 5)) (16 ^ k % 10 ^ (3 * k / 5))
    (3 * k / 5) (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_add_div] at c
  have e := subtract_one (units k)
  omega

end OMA.Decimal

theorem OMA.solution : OMA.R_oeis_a165722_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi
  have hm := (OMA.Decimal.margins k hlo hhi).2.1
  omega
