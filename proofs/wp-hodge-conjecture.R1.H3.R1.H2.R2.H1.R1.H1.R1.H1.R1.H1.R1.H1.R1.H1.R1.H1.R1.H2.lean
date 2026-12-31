import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.Complex.Basic

/-
Constructive uniform discrete Cauchy-Riemann interpolation theorem on finite panels
in `ℂ^k`, resolving
`wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2`:
1. Two adjacent applications of the one-scale discrete Cauchy-Riemann bound at `(y, v)`
   and `(y, i • v)` yield the exact second-difference bound
   `‖g(y + v) - 2 • g(y) + g(y - v)‖ ≤ 2 C t^2`.
2. Telescoping second differences along an `M`-step ray `q + m • v` and its rotated ray
   `q + m • (i • v)` yields `‖g(q + i M v) - g(q) - i (g(q + M v) - g(q))‖ ≤ 2 C (M t)^2`.
3. Along inward-pointing Gaussian axial rays inside `ball 0 5`, the same telescoping
   estimate combined with `‖g‖ ≤ C` on `ball 0 6` and three single-point discrete
   Cauchy-Riemann rotations gives a uniform axial Lipschitz bound `≤ 8 C t` across the
   entire fine Gaussian lattice `G_t ∩ ball 0 5`.
4. Defining `a(x) := round_{2t}((1 - 20t) • x)` on a coarse Gaussian lattice `G_{2t}`
   and taking `p` to be `G_t` together with the finite union of subdivided rays for all
   coarse displacements `H ∈ G_{2t} - G_{2t}` closes the uniform error bound
   `2 C ‖h‖^2 + δ` constructively for every `x ∈ ball 0 4` and `‖h‖ ≤ 1`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.HodgeDiscreteCrInterpSub2

open Metric
open scoped BigOperators Classical

/- Section 1: Algebraic second-difference and ray telescoping bounds -/

private lemma second_diff_of_cr {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : D → E) (y v : D) (K : ℝ)
    (h1 : ‖g (y + Complex.I • v) - g y - Complex.I • (g (y + v) - g y)‖ ≤ K)
    (h2 : ‖g (y + Complex.I • (Complex.I • v)) - g y -
      Complex.I • (g (y + Complex.I • v) - g y)‖ ≤ K) :
    ‖g (y + v) - (2 : ℂ) • g y + g (y - v)‖ ≤ 2 * K := by
  have hii : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hii, ← sub_eq_add_neg] at h2
  have hid : g (y + v) - (2 : ℂ) • g y + g (y - v) =
      Complex.I • (g (y + Complex.I • v) - g y - Complex.I • (g (y + v) - g y)) +
        (g (y - v) - g y - Complex.I • (g (y + Complex.I • v) - g y)) := by
    rw [smul_sub, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
    abel
  rw [hid]
  have htri := norm_add_le
    (Complex.I • (g (y + Complex.I • v) - g y - Complex.I • (g (y + v) - g y)))
    (g (y - v) - g y - Complex.I • (g (y + Complex.I • v) - g y))
  rw [norm_smul, Complex.norm_I, one_mul] at htri
  linarith only [htri, h1, h2]

private lemma sum_range_nat_cast_real (M : ℕ) :
    (∑ m ∈ Finset.range M, (m : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma ray_telesc_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℕ → E) (N : ℕ) :
    (f N - f 0) - (N : ℂ) • (f 1 - f 0) =
      ∑ m ∈ Finset.range N, ((f (m + 1) - f m) - (f 1 - f 0)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, add_smul, one_smul]
    abel

private lemma ray_telesc_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℕ → E) (M : ℕ) (B : ℝ)
    (hstep : ∀ m, 1 ≤ m → m < M → ‖f (m + 1) - (2 : ℂ) • f m + f (m - 1)‖ ≤ B) :
    ‖(f M - f 0) - (M : ℂ) • (f 1 - f 0)‖ ≤ (M : ℝ) * ((M : ℝ) - 1) / 2 * B := by
  let d : ℕ → E := fun m => f (m + 1) - f m
  have hdiff : ∀ m, m < M → ‖d m - d 0‖ ≤ (m : ℝ) * B := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hlt
      have hprev : ‖d m - d 0‖ ≤ (m : ℝ) * B := ih (Nat.lt_of_succ_lt hlt)
      have h1 : ‖d (m + 1) - d m‖ ≤ B := by
        have hs := hstep (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hlt
        have heq : d (m + 1) - d m = f (m + 1 + 1) - (2 : ℂ) • f (m + 1) + f m := by
          dsimp [d]
          rw [two_smul]
          abel
        simpa [heq] using hs
      have hdecomp : d (m + 1) - d 0 = (d (m + 1) - d m) + (d m - d 0) := by abel
      rw [hdecomp]
      have htri := norm_add_le (d (m + 1) - d m) (d m - d 0)
      rw [Nat.cast_succ]
      linarith only [htri, h1, hprev]
  rw [ray_telesc_id]
  calc ‖∑ m ∈ Finset.range M, (d m - d 0)‖
      ≤ ∑ m ∈ Finset.range M, ‖d m - d 0‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range M, (m : ℝ) * B :=
        Finset.sum_le_sum fun m hm => hdiff m (Finset.mem_range.mp hm)
    _ = (∑ m ∈ Finset.range M, (m : ℝ)) * B := (Finset.sum_mul _ _ _).symm
    _ = (M : ℝ) * ((M : ℝ) - 1) / 2 * B := by rw [sum_range_nat_cast_real]

private lemma ray_cr_bound {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : D → E) (q v : D) (M : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (h0 : ‖g (q + Complex.I • v) - g q - Complex.I • (g (q + v) - g q)‖ ≤ K)
    (hray1 : ∀ m, 1 ≤ m → m < M →
      ‖g (q + ((m + 1 : ℕ) : ℂ) • v) - (2 : ℂ) • g (q + (m : ℂ) • v) +
        g (q + ((m - 1 : ℕ) : ℂ) • v)‖ ≤ 2 * K)
    (hray2 : ∀ m, 1 ≤ m → m < M →
      ‖g (q + ((m + 1 : ℕ) : ℂ) • (Complex.I • v)) - (2 : ℂ) • g (q + (m : ℂ) • (Complex.I • v)) +
        g (q + ((m - 1 : ℕ) : ℂ) • (Complex.I • v))‖ ≤ 2 * K) :
    ‖g (q + (M : ℂ) • (Complex.I • v)) - g q -
      Complex.I • (g (q + (M : ℂ) • v) - g q)‖ ≤ 2 * (M : ℝ) ^ 2 * K := by
  have hb1 : ‖(g (q + (M : ℂ) • v) - g q) - (M : ℂ) • (g (q + v) - g q)‖ ≤
      (M : ℝ) * ((M : ℝ) - 1) * K := by
    have h := ray_telesc_bound (fun m => g (q + (m : ℂ) • v)) M (2 * K) hray1
    simpa [Nat.cast_zero, zero_smul, add_zero, Nat.cast_one, one_smul,
      show (M : ℝ) * ((M : ℝ) - 1) / 2 * (2 * K) = (M : ℝ) * ((M : ℝ) - 1) * K by ring] using h
  have hb2 : ‖(g (q + (M : ℂ) • (Complex.I • v)) - g q) -
      (M : ℂ) • (g (q + Complex.I • v) - g q)‖ ≤ (M : ℝ) * ((M : ℝ) - 1) * K := by
    have h := ray_telesc_bound (fun m => g (q + (m : ℂ) • (Complex.I • v))) M (2 * K) hray2
    simpa [Nat.cast_zero, zero_smul, add_zero, Nat.cast_one, one_smul,
      show (M : ℝ) * ((M : ℝ) - 1) / 2 * (2 * K) = (M : ℝ) * ((M : ℝ) - 1) * K by ring] using h
  let A := g (q + (M : ℂ) • (Complex.I • v)) - g q
  let B := g (q + (M : ℂ) • v) - g q
  let U := g (q + Complex.I • v) - g q
  let W := g (q + v) - g q
  have hid : A - Complex.I • B =
      (M : ℂ) • (U - Complex.I • W) + (A - (M : ℂ) • U) - Complex.I • (B - (M : ℂ) • W) := by
    have hsm : (M : ℂ) • (Complex.I • W) = Complex.I • ((M : ℂ) • W) :=
      smul_comm (M : ℂ) Complex.I W
    have h1 : Complex.I • (B - (M : ℂ) • W) = Complex.I • B - Complex.I • ((M : ℂ) • W) :=
      smul_sub Complex.I B ((M : ℂ) • W)
    have h2 : (M : ℂ) • (U - Complex.I • W) = (M : ℂ) • U - Complex.I • ((M : ℂ) • W) := by
      rw [smul_sub, hsm]
    rw [h1, h2]
    abel
  change ‖A - Complex.I • B‖ ≤ 2 * (M : ℝ) ^ 2 * K
  rw [hid]
  have h1 := norm_sub_le
    ((M : ℂ) • (U - Complex.I • W) + (A - (M : ℂ) • U))
    (Complex.I • (B - (M : ℂ) • W))
  have h2 := norm_add_le
    ((M : ℂ) • (U - Complex.I • W))
    (A - (M : ℂ) • U)
  have h3 : ‖(M : ℂ) • (U - Complex.I • W)‖ ≤ (M : ℝ) * K := by
    rw [norm_smul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg M)
  have h4 : ‖Complex.I • (B - (M : ℂ) • W)‖ ≤ (M : ℝ) * ((M : ℝ) - 1) * K := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hb1
  have hdiff : 2 * (M : ℝ) ^ 2 * K -
      ((M : ℝ) * K + (M : ℝ) * ((M : ℝ) - 1) * K + (M : ℝ) * ((M : ℝ) - 1) * K) =
      (M : ℝ) * K := by ring
  have hnn : 0 ≤ (M : ℝ) * K := mul_nonneg (Nat.cast_nonneg M) hK
  linarith only [h1, h2, h3, h4, hb2, hdiff, hnn]

/- Section 2: Inward Gaussian unit directions inside `ball 0 5` -/

private noncomputable def inwardDir (z : ℂ) : ℂ :=
  if |z.im| ≤ |z.re| then
    if 0 ≤ z.re then -1 else 1
  else
    if 0 ≤ z.im then -Complex.I else Complex.I

private lemma norm_inwardDir (z : ℂ) : ‖inwardDir z‖ = 1 := by
  unfold inwardDir
  split_ifs <;> simp

private lemma inwardDir_mem_units (z : ℂ) :
    inwardDir z = 1 ∨ inwardDir z = -1 ∨ inwardDir z = Complex.I ∨ inwardDir z = -Complex.I := by
  unfold inwardDir
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))

private lemma norm_add_inwardDir_lt_five {z : ℂ} (hz : ‖z‖ < 5) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖z + (s : ℂ) * inwardDir z‖ < 5 := by
  have hsq : z.re ^ 2 + z.im ^ 2 < 25 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]
    have h2 : ‖z‖ ^ 2 < 5 ^ 2 := by nlinarith only [hz, norm_nonneg z]
    rw [Complex.normSq_apply] at h1
    nlinarith only [h1, h2]
  suffices hgoal : (z + (s : ℂ) * inwardDir z).re ^ 2 + (z + (s : ℂ) * inwardDir z).im ^ 2 < 25 by
    have hns : Complex.normSq (z + (s : ℂ) * inwardDir z) < 25 := by
      rw [Complex.normSq_apply]
      nlinarith only [hgoal]
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith only [hns, norm_nonneg (z + (s : ℂ) * inwardDir z)]
  unfold inwardDir
  by_cases hcmp : |z.im| ≤ |z.re|
  · rw [if_pos hcmp]
    by_cases hre : 0 ≤ z.re
    · rw [if_pos hre]
      have hre_eq : (z + (s : ℂ) * (-1)).re = z.re - s := by simp [sub_eq_add_neg]
      have him_eq : (z + (s : ℂ) * (-1)).im = z.im := by simp
      rw [hre_eq, him_eq]
      have him_le : |z.im| ≤ z.re := by rwa [abs_of_nonneg hre] at hcmp
      by_cases h1 : 1 ≤ z.re
      · nlinarith only [hsq, hs0, hs1, h1]
      · have him_sq : z.im ^ 2 ≤ 1 := by
          have := sq_abs z.im
          nlinarith only [this, him_le, h1, abs_nonneg z.im]
        nlinarith only [hre, h1, hs0, hs1, him_sq]
    · rw [if_neg hre]
      have hre_eq : (z + (s : ℂ) * 1).re = z.re + s := by simp
      have him_eq : (z + (s : ℂ) * 1).im = z.im := by simp
      rw [hre_eq, him_eq]
      have hre_neg : z.re < 0 := not_le.mp hre
      have him_le : |z.im| ≤ -z.re := by rwa [abs_of_neg hre_neg] at hcmp
      by_cases h1 : 1 ≤ -z.re
      · nlinarith only [hsq, hs0, hs1, h1]
      · have him_sq : z.im ^ 2 ≤ 1 := by
          have := sq_abs z.im
          nlinarith only [this, him_le, h1, abs_nonneg z.im]
        nlinarith only [hre_neg, h1, hs0, hs1, him_sq]
  · rw [if_neg hcmp]
    have hlt : |z.re| < |z.im| := not_le.mp hcmp
    by_cases him : 0 ≤ z.im
    · rw [if_pos him]
      have hre_eq : (z + (s : ℂ) * (-Complex.I)).re = z.re := by simp
      have him_eq : (z + (s : ℂ) * (-Complex.I)).im = z.im - s := by simp [sub_eq_add_neg]
      rw [hre_eq, him_eq]
      have hre_le : |z.re| ≤ z.im := by
        rw [abs_of_nonneg him] at hlt
        exact hlt.le
      by_cases h1 : 1 ≤ z.im
      · nlinarith only [hsq, hs0, hs1, h1]
      · have hre_sq : z.re ^ 2 ≤ 1 := by
          have := sq_abs z.re
          nlinarith only [this, hre_le, h1, abs_nonneg z.re]
        nlinarith only [him, h1, hs0, hs1, hre_sq]
    · rw [if_neg him]
      have hre_eq : (z + (s : ℂ) * Complex.I).re = z.re := by simp
      have him_eq : (z + (s : ℂ) * Complex.I).im = z.im + s := by simp
      rw [hre_eq, him_eq]
      have him_neg : z.im < 0 := not_le.mp him
      have hre_le : |z.re| ≤ -z.im := by
        rw [abs_of_neg him_neg] at hlt
        exact hlt.le
      by_cases h1 : 1 ≤ -z.im
      · nlinarith only [hsq, hs0, hs1, h1]
      · have hre_sq : z.re ^ 2 ≤ 1 := by
          have := sq_abs z.re
          nlinarith only [this, hre_le, h1, abs_nonneg z.re]
        nlinarith only [him_neg, h1, hs0, hs1, hre_sq]

/- Section 3: Gaussian lattice, finite grid finset, and coordinatewise rounding -/

private noncomputable def gridPt {k : ℕ} (s : ℝ) (z : Fin k → ℤ × ℤ) : Fin k → ℂ :=
  fun j => ⟨((z j).1 : ℝ) * s, ((z j).2 : ℝ) * s⟩

private lemma gridPt_zero {k : ℕ} (s : ℝ) : gridPt (k := k) s 0 = 0 := by
  funext j
  apply Complex.ext <;> simp [gridPt]

private lemma gridPt_add {k : ℕ} (s : ℝ) (z₁ z₂ : Fin k → ℤ × ℤ) :
    gridPt s (fun j => ((z₁ j).1 + (z₂ j).1, (z₁ j).2 + (z₂ j).2)) =
      gridPt s z₁ + gridPt s z₂ := by
  funext j
  apply Complex.ext <;> simp [gridPt, add_mul]

private lemma gridPt_sub {k : ℕ} (s : ℝ) (z₁ z₂ : Fin k → ℤ × ℤ) :
    gridPt s (fun j => ((z₁ j).1 - (z₂ j).1, (z₁ j).2 - (z₂ j).2)) =
      gridPt s z₁ - gridPt s z₂ := by
  funext j
  apply Complex.ext <;> simp [gridPt, sub_mul]

private lemma gridPt_mul_I {k : ℕ} (s : ℝ) (z : Fin k → ℤ × ℤ) :
    gridPt s (fun j => (-(z j).2, (z j).1)) = Complex.I • gridPt s z := by
  funext j
  apply Complex.ext <;> simp [gridPt]

private lemma gridPt_double {k : ℕ} (t : ℝ) (z : Fin k → ℤ × ℤ) :
    gridPt (2 * t) z = gridPt t (fun j => (2 * (z j).1, 2 * (z j).2)) := by
  funext j
  apply Complex.ext <;> simp [gridPt] <;> ring

private noncomputable def basisVec {k : ℕ} (j : Fin k) (u : ℂ) : Fin k → ℂ :=
  fun l => if l = j then u else 0

private lemma gridPt_step_re {k : ℕ} (t : ℝ) (z : Fin k → ℤ × ℤ) (j : Fin k) (d : ℤ) :
    gridPt t (Function.update z j ((z j).1 + d, (z j).2)) =
      gridPt t z + ((d : ℝ) * t : ℂ) • basisVec j (1 : ℂ) := by
  funext l
  by_cases hlj : l = j
  · subst hlj
    apply Complex.ext <;> simp [gridPt, add_mul, basisVec]
  · apply Complex.ext <;> simp [gridPt, basisVec, hlj]

private lemma gridPt_step_im {k : ℕ} (t : ℝ) (z : Fin k → ℤ × ℤ) (j : Fin k) (d : ℤ) :
    gridPt t (Function.update z j ((z j).1, (z j).2 + d)) =
      gridPt t z + ((d : ℝ) * t : ℂ) • basisVec j Complex.I := by
  funext l
  by_cases hlj : l = j
  · subst hlj
    apply Complex.ext <;> simp [gridPt, add_mul, basisVec]
  · apply Complex.ext <;> simp [gridPt, basisVec, hlj]

private noncomputable def gridFinset (k : ℕ) (s : ℝ) (N : ℕ) : Finset (Fin k → ℂ) :=
  (Finset.univ : Finset (Fin k → Fin (2 * N + 1) × Fin (2 * N + 1))).image
    (fun f => gridPt s (fun j => (((f j).1.val : ℤ) - (N : ℤ), ((f j).2.val : ℤ) - (N : ℤ))))

private lemma mem_gridFinset_of_bound {k : ℕ} {s : ℝ} {N : ℕ} {z : Fin k → ℤ × ℤ}
    (hb : ∀ j, |(z j).1| ≤ (N : ℤ) ∧ |(z j).2| ≤ (N : ℤ)) :
    gridPt s z ∈ gridFinset k s N := by
  rw [gridFinset, Finset.mem_image]
  let f : Fin k → Fin (2 * N + 1) × Fin (2 * N + 1) := fun j =>
    (⟨((z j).1 + (N : ℤ)).toNat, by
        have h := (hb j).1
        rw [abs_le] at h
        omega⟩,
     ⟨((z j).2 + (N : ℤ)).toNat, by
        have h := (hb j).2
        rw [abs_le] at h
        omega⟩)
  refine ⟨f, Finset.mem_univ f, ?_⟩
  congr 1
  funext j
  have h1 := (hb j).1
  have h2 := (hb j).2
  rw [abs_le] at h1 h2
  ext <;> dsimp [f] <;> omega

private lemma mem_gridFinset_of_norm_lt {k : ℕ} {s : ℝ} {N : ℕ} (hs : 0 < s)
    (hNs : (6 : ℝ) ≤ (N : ℝ) * s) {z : Fin k → ℤ × ℤ}
    (hnorm : ‖gridPt s z‖ < 6) :
    gridPt s z ∈ gridFinset k s N := by
  refine mem_gridFinset_of_bound fun j => ?_
  have hj : ‖gridPt s z j‖ < 6 := lt_of_le_of_lt (norm_le_pi_norm (gridPt s z) j) hnorm
  have hre : |(gridPt s z j).re| < 6 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hj
  have him : |(gridPt s z j).im| < 6 := lt_of_le_of_lt (Complex.abs_im_le_norm _) hj
  simp only [gridPt, abs_mul, abs_of_pos hs] at hre him
  have h1 : |((z j).1 : ℝ)| ≤ (N : ℝ) := by nlinarith only [hre, hNs, hs]
  have h2 : |((z j).2 : ℝ)| ≤ (N : ℝ) := by nlinarith only [him, hNs, hs]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

private noncomputable def roundInt (r : ℝ) : ℤ := ⌊r + 1 / 2⌋

private lemma roundInt_zero : roundInt 0 = 0 := by
  unfold roundInt
  norm_num

private lemma abs_roundInt_sub_le (r : ℝ) : |(roundInt r : ℝ) - r| ≤ 1 / 2 := by
  unfold roundInt
  have h1 : (⌊r + 1 / 2⌋ : ℝ) ≤ r + 1 / 2 := Int.floor_le _
  have h2 : r + 1 / 2 < (⌊r + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

private noncomputable def roundGrid {k : ℕ} (eta eps : ℝ) (x : Fin k → ℂ) : Fin k → ℤ × ℤ :=
  fun j => (roundInt (((1 - eps) * (x j).re) / eta), roundInt (((1 - eps) * (x j).im) / eta))

private lemma roundGrid_zero {k : ℕ} (eta eps : ℝ) :
    roundGrid (k := k) eta eps 0 = 0 := by
  funext j
  simp [roundGrid, roundInt_zero]

private lemma norm_gridPt_roundGrid_sub_le {k : ℕ} {eta eps : ℝ} (heta : 0 < eta)
    (x : Fin k → ℂ) :
    ‖gridPt eta (roundGrid eta eps x) - ((1 - eps : ℝ) : ℂ) • x‖ ≤ eta := by
  rw [pi_norm_le_iff_of_nonneg heta.le]
  intro j
  have hre : |((roundInt (((1 - eps) * (x j).re) / eta) : ℝ) * eta) - (1 - eps) * (x j).re| ≤
      eta / 2 := by
    have h := abs_roundInt_sub_le (((1 - eps) * (x j).re) / eta)
    have heq : (roundInt (((1 - eps) * (x j).re) / eta) : ℝ) * eta - (1 - eps) * (x j).re =
        ((roundInt (((1 - eps) * (x j).re) / eta) : ℝ) - ((1 - eps) * (x j).re) / eta) * eta := by
      field_simp [heta.ne']
    rw [heq, abs_mul, abs_of_pos heta]
    nlinarith only [h, heta]
  have him : |((roundInt (((1 - eps) * (x j).im) / eta) : ℝ) * eta) - (1 - eps) * (x j).im| ≤
      eta / 2 := by
    have h := abs_roundInt_sub_le (((1 - eps) * (x j).im) / eta)
    have heq : (roundInt (((1 - eps) * (x j).im) / eta) : ℝ) * eta - (1 - eps) * (x j).im =
        ((roundInt (((1 - eps) * (x j).im) / eta) : ℝ) - ((1 - eps) * (x j).im) / eta) * eta := by
      field_simp [heta.ne']
    rw [heq, abs_mul, abs_of_pos heta]
    nlinarith only [h, heta]
  have hsq : Complex.normSq ((gridPt eta (roundGrid eta eps x) - ((1 - eps : ℝ) : ℂ) • x) j) ≤
      eta ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero, gridPt, roundGrid]
    have hre2 : (((roundInt ((1 - eps) * (x j).re / eta) : ℝ) * eta - (1 - eps) * (x j).re) ^ 2) ≤
        (eta / 2) ^ 2 := by
      have := sq_abs ((roundInt ((1 - eps) * (x j).re / eta) : ℝ) * eta - (1 - eps) * (x j).re)
      nlinarith only [this, hre, abs_nonneg ((roundInt ((1 - eps) * (x j).re / eta) : ℝ) * eta - (1 - eps) * (x j).re)]
    have him2 : (((roundInt ((1 - eps) * (x j).im / eta) : ℝ) * eta - (1 - eps) * (x j).im) ^ 2) ≤
        (eta / 2) ^ 2 := by
      have := sq_abs ((roundInt ((1 - eps) * (x j).im / eta) : ℝ) * eta - (1 - eps) * (x j).im)
      nlinarith only [this, him, abs_nonneg ((roundInt ((1 - eps) * (x j).im / eta) : ℝ) * eta - (1 - eps) * (x j).im)]
    nlinarith only [hre2, him2, heta]
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith only [hsq, heta, norm_nonneg ((gridPt eta (roundGrid eta eps x) - ((1 - eps : ℝ) : ℂ) • x) j)]

/- Section 4: Uniform axial Lipschitz bound and coordinatewise lattice walk on `G_t` -/

private lemma norm_basisVec {k : ℕ} (j : Fin k) (u : ℂ) :
    ‖basisVec j u‖ = ‖u‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
    intro l
    dsimp [basisVec]
    split_ifs
    · exact le_rfl
    · simp
  · have h := norm_le_pi_norm (basisVec j u) j
    simpa [basisVec] using h

private lemma norm_pi_single_unit {k : ℕ} (j : Fin k) {t : ℝ} (ht : 0 < t)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ‖((t : ℂ) • basisVec j u : Fin k → ℂ)‖ = t := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_basisVec, hu, mul_one]

private lemma mul_I_mem_units {u : ℂ}
    (hu : u = 1 ∨ u = -1 ∨ u = Complex.I ∨ u = -Complex.I) :
    Complex.I * u = 1 ∨ Complex.I * u = -1 ∨
      Complex.I * u = Complex.I ∨ Complex.I * u = -Complex.I := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (mul_one _)))
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inl Complex.I_mul_I)
  · exact Or.inl (by rw [mul_neg, Complex.I_mul_I, neg_neg])

private lemma gridPt_add_single_unit {k : ℕ} (t : ℝ) (z : Fin k → ℤ × ℤ) (j : Fin k)
    {u : ℂ} (hu : u = 1 ∨ u = -1 ∨ u = Complex.I ∨ u = -Complex.I) :
    ∃ z' : Fin k → ℤ × ℤ, gridPt t z + (t : ℂ) • basisVec j u = gridPt t z' := by
  rcases hu with rfl | rfl | rfl | rfl
  · refine ⟨Function.update z j ((z j).1 + 1, (z j).2), ?_⟩
    simpa using (gridPt_step_re t z j 1).symm
  · refine ⟨Function.update z j ((z j).1 + (-1), (z j).2), ?_⟩
    have h1 : gridPt t z + (t : ℂ) • basisVec j (-1 : ℂ) =
        gridPt t z + (((-1 : ℤ) : ℝ) * t : ℂ) • basisVec j (1 : ℂ) := by
      congr 1; funext l
      by_cases hlj : l = j
      · subst hlj; simp [basisVec]
      · simp [basisVec, hlj]
    exact h1.trans (gridPt_step_re t z j (-1)).symm
  · refine ⟨Function.update z j ((z j).1, (z j).2 + 1), ?_⟩
    simpa using (gridPt_step_im t z j 1).symm
  · refine ⟨Function.update z j ((z j).1, (z j).2 + (-1)), ?_⟩
    have h1 : gridPt t z + (t : ℂ) • basisVec j (-Complex.I) =
        gridPt t z + (((-1 : ℤ) : ℝ) * t : ℂ) • basisVec j Complex.I := by
      congr 1; funext l
      by_cases hlj : l = j
      · subst hlj; simp [basisVec]
      · simp [basisVec, hlj]
    exact h1.trans (gridPt_step_im t z j (-1)).symm

private lemma grid_cr_dir {n k : ℕ} {C t : ℝ} {N : ℕ}
    {p : Finset (Fin k → ℂ)} {g : (Fin k → ℂ) → (Fin (n + 1) → ℂ)}
    (htpos : 0 < t) (htle : t ≤ 1 / 200) (hNt : (6 : ℝ) ≤ (N : ℝ) * t)
    (hGsub : gridFinset k t N ⊆ p)
    (hg_cr : ∀ x ∈ p, x ∈ ball 0 5 → ∀ v : Fin k → ℂ,
      x + v ∈ p → x + Complex.I • v ∈ p → t / 2 ≤ ‖v‖ → ‖v‖ ≤ t →
      ‖g (x + Complex.I • v) - g x - Complex.I • (g (x + v) - g x)‖ ≤ C * t ^ 2)
    (z' : Fin k → ℤ × ℤ) (hz' : ‖gridPt t z'‖ < 5) (j : Fin k)
    (u : ℂ) (hu : u = 1 ∨ u = -1 ∨ u = Complex.I ∨ u = -Complex.I) :
    ‖g (gridPt t z' + (t : ℂ) • basisVec j (Complex.I * u)) - g (gridPt t z') -
      Complex.I • (g (gridPt t z' + (t : ℂ) • basisVec j u) - g (gridPt t z'))‖ ≤ C * t ^ 2 := by
  have hu_norm : ‖u‖ = 1 := by rcases hu with rfl | rfl | rfl | rfl <;> simp
  have hiu := mul_I_mem_units hu
  have hv_norm : ‖((t : ℂ) • basisVec j u : Fin k → ℂ)‖ = t :=
    norm_pi_single_unit j htpos hu_norm
  have hiu_eq : Complex.I • ((t : ℂ) • basisVec j u : Fin k → ℂ) =
      (t : ℂ) • basisVec j (Complex.I * u) := by
    funext l
    by_cases hlj : l = j
    · subst hlj; simp [basisVec]; ring
    · simp [basisVec, hlj]
  have hp0 : gridPt t z' ∈ p := hGsub (mem_gridFinset_of_norm_lt htpos hNt (by linarith only [hz']))
  have hp1 : gridPt t z' + (t : ℂ) • basisVec j u ∈ p := by
    obtain ⟨z1, hz1⟩ := gridPt_add_single_unit t z' j hu
    have hz1_lt : ‖gridPt t z1‖ < 6 := by
      rw [← hz1]
      have htri := norm_add_le (gridPt t z') ((t : ℂ) • basisVec j u)
      linarith only [htri, hz', hv_norm, htle]
    rw [hz1]
    exact hGsub (mem_gridFinset_of_norm_lt htpos hNt hz1_lt)
  have hp2 : gridPt t z' + Complex.I • ((t : ℂ) • basisVec j u) ∈ p := by
    rw [hiu_eq]
    obtain ⟨z2, hz2⟩ := gridPt_add_single_unit t z' j hiu
    have hz2_lt : ‖gridPt t z2‖ < 6 := by
      rw [← hz2]
      have htri := norm_add_le (gridPt t z') ((t : ℂ) • basisVec j (Complex.I * u))
      have hiu_norm : ‖((t : ℂ) • basisVec j (Complex.I * u) : Fin k → ℂ)‖ = t :=
        norm_pi_single_unit j htpos (by rw [norm_mul, Complex.norm_I, hu_norm, one_mul])
      linarith only [htri, hz', hiu_norm, htle]
    rw [hz2]
    exact hGsub (mem_gridFinset_of_norm_lt htpos hNt hz2_lt)
  have hcr := hg_cr (gridPt t z') hp0 (by simpa [Metric.mem_ball, dist_zero_right] using hz')
    ((t : ℂ) • basisVec j u) hp1 hp2 (by linarith only [hv_norm, htpos]) (by linarith only [hv_norm])
  rwa [hiu_eq] at hcr

private lemma grid_axial_lip_inward {n k : ℕ} {C t : ℝ} {N : ℕ}
    {p : Finset (Fin k → ℂ)} {g : (Fin k → ℂ) → (Fin (n + 1) → ℂ)}
    (hC : 1 ≤ C) (htpos : 0 < t) (htle : t ≤ 1 / 200)
    (hNt : (6 : ℝ) ≤ (N : ℝ) * t)
    (hGsub : gridFinset k t N ⊆ p)
    (hg_bd : ∀ x ∈ p, x ∈ ball 0 6 → ‖g x‖ ≤ C)
    (hg_cr : ∀ x ∈ p, x ∈ ball 0 5 → ∀ v : Fin k → ℂ,
      x + v ∈ p → x + Complex.I • v ∈ p → t / 2 ≤ ‖v‖ → ‖v‖ ≤ t →
      ‖g (x + Complex.I • v) - g x - Complex.I • (g (x + v) - g x)‖ ≤ C * t ^ 2)
    (z : Fin k → ℤ × ℤ) (hy5 : ‖gridPt t z‖ < 5) (j : Fin k) :
    ‖g (gridPt t z + (t : ℂ) • basisVec j (inwardDir (gridPt t z j))) - g (gridPt t z)‖ ≤
      5 * C * t := by
  let y := gridPt t z
  let u₀ : ℂ := inwardDir (y j)
  have hu₀_unit : u₀ = 1 ∨ u₀ = -1 ∨ u₀ = Complex.I ∨ u₀ = -Complex.I :=
    inwardDir_mem_units (y j)
  let v₀ : Fin k → ℂ := (t : ℂ) • basisVec j u₀
  let M : ℕ := ⌊1 / t⌋₊
  have h1t : (200 : ℝ) ≤ 1 / t := (le_div_iff₀ htpos).mpr (by linarith only [htle])
  have hM_ge : 200 ≤ M := Nat.le_floor h1t
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMt_le : (M : ℝ) * t ≤ 1 :=
    (le_div_iff₀ htpos).mp (Nat.floor_le (by positivity))
  have hMt_ge : (1 : ℝ) / 2 ≤ (M : ℝ) * t := by
    have h1 : 1 / t < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
    have h2 : 1 < ((M : ℝ) + 1) * t := (div_lt_iff₀ htpos).mp h1
    nlinarith only [h2, htle]
  have hgrid_m : ∀ m : ℕ, ∃ zm : Fin k → ℤ × ℤ, y + (m : ℂ) • v₀ = gridPt t zm := by
    intro m
    induction m with
    | zero => exact ⟨z, by simp [y]⟩
    | succ m ih =>
      obtain ⟨zm, hzm⟩ := ih
      have hstep : y + ((m + 1 : ℕ) : ℂ) • v₀ = gridPt t zm + (t : ℂ) • basisVec j u₀ := by
        rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, hzm]
      rw [hstep]
      exact gridPt_add_single_unit t zm j hu₀_unit
  have hnorm_m : ∀ m : ℕ, m ≤ M → ‖y + (m : ℂ) • v₀‖ < 5 := by
    intro m hm
    rw [pi_norm_lt_iff (by norm_num)]
    intro l
    by_cases hlj : l = j
    · subst hlj
      have heq : (y + (m : ℂ) • v₀) l = y l + (((m : ℝ) * t : ℝ) : ℂ) * u₀ := by
        simp [v₀, basisVec]; ring
      rw [heq]
      have hyl : ‖y l‖ < 5 := lt_of_le_of_lt (norm_le_pi_norm y l) hy5
      have hm_le : (m : ℝ) * t ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) htpos.le) hMt_le
      exact norm_add_inwardDir_lt_five hyl (mul_nonneg (Nat.cast_nonneg m) htpos.le) hm_le
    · have heq : (y + (m : ℂ) • v₀) l = y l := by
        simp [v₀, basisVec, hlj]
      rw [heq]
      exact lt_of_le_of_lt (norm_le_pi_norm y l) hy5
  have hsd : ∀ m, 1 ≤ m → m < M →
      ‖g (y + ((m + 1 : ℕ) : ℂ) • v₀) - (2 : ℂ) • g (y + (m : ℂ) • v₀) +
        g (y + ((m - 1 : ℕ) : ℂ) • v₀)‖ ≤ 2 * (C * t ^ 2) := by
    intro m hm1 hmM
    obtain ⟨zm, hzm⟩ := hgrid_m m
    have hzm5 : ‖gridPt t zm‖ < 5 := by rw [← hzm]; exact hnorm_m m (Nat.le_of_lt hmM)
    have hiu₀ := mul_I_mem_units hu₀_unit
    have hc1 := grid_cr_dir htpos htle hNt hGsub hg_cr zm hzm5 j u₀ hu₀_unit
    have hc2 := grid_cr_dir htpos htle hNt hGsub hg_cr zm hzm5 j (Complex.I * u₀) hiu₀
    have hiu_eq : (t : ℂ) • basisVec j (Complex.I * u₀) = Complex.I • v₀ := by
      funext l
      by_cases hlj : l = j
      · subst hlj; simp [v₀, basisVec]; ring
      · simp [v₀, basisVec, hlj]
    have hiu2_eq : (t : ℂ) • basisVec j (Complex.I * (Complex.I * u₀)) =
        Complex.I • (Complex.I • v₀) := by
      funext l
      by_cases hlj : l = j
      · subst hlj; simp [v₀, basisVec]; ring
      · simp [v₀, basisVec, hlj]
    rw [← hzm, hiu_eq] at hc1
    rw [← hzm, hiu2_eq, hiu_eq] at hc2
    have h2d := second_diff_of_cr g (y + (m : ℂ) • v₀) v₀ (C * t ^ 2) hc1 hc2
    have hplus : y + (m : ℂ) • v₀ + v₀ = y + ((m + 1 : ℕ) : ℂ) • v₀ := by
      rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
    have hminus : y + (m : ℂ) • v₀ - v₀ = y + ((m - 1 : ℕ) : ℂ) • v₀ := by
      have hm_eq : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
        have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
        exact_mod_cast this
      rw [hm_eq, add_smul, one_smul]
      abel
    rwa [hplus, hminus] at h2d
  have htel := ray_telesc_bound (fun m => g (y + (m : ℂ) • v₀)) M (2 * (C * t ^ 2)) hsd
  have hgy0 : ‖g y‖ ≤ C :=
    hg_bd y (hGsub (mem_gridFinset_of_norm_lt htpos hNt (by linarith only [hy5])))
      (by simpa [Metric.mem_ball, dist_zero_right] using (by linarith only [hy5] : ‖y‖ < 6))
  have hgyM : ‖g (y + (M : ℂ) • v₀)‖ ≤ C := by
    obtain ⟨zM, hzM⟩ := hgrid_m M
    have hM5 : ‖y + (M : ℂ) • v₀‖ < 5 := hnorm_m M le_rfl
    rw [hzM]
    exact hg_bd (gridPt t zM) (hGsub (mem_gridFinset_of_norm_lt htpos hNt (by rw [← hzM]; linarith only [hM5])))
      (by simpa [Metric.mem_ball, dist_zero_right, ← hzM] using (by linarith only [hM5] : ‖y + (M : ℂ) • v₀‖ < 6))
  have hsimp : ‖(g (y + (M : ℂ) • v₀) - g y) - (M : ℂ) • (g (y + v₀) - g y)‖ ≤
      (M : ℝ) * ((M : ℝ) - 1) * (C * t ^ 2) := by
    simpa [Nat.cast_zero, zero_smul, add_zero, Nat.cast_one, one_smul,
      show (M : ℝ) * ((M : ℝ) - 1) / 2 * (2 * (C * t ^ 2)) =
        (M : ℝ) * ((M : ℝ) - 1) * (C * t ^ 2) by ring] using htel
  have hrev : (M : ℝ) * ‖g (y + v₀) - g y‖ ≤
      ‖g (y + (M : ℂ) • v₀) - g y‖ +
        ‖(g (y + (M : ℂ) • v₀) - g y) - (M : ℂ) • (g (y + v₀) - g y)‖ := by
    have hnormM : (M : ℝ) * ‖g (y + v₀) - g y‖ = ‖(M : ℂ) • (g (y + v₀) - g y)‖ := by
      rw [norm_smul, Complex.norm_natCast]
    rw [hnormM]
    have hid : (M : ℂ) • (g (y + v₀) - g y) =
        (g (y + (M : ℂ) • v₀) - g y) -
          ((g (y + (M : ℂ) • v₀) - g y) - (M : ℂ) • (g (y + v₀) - g y)) := by abel
    conv_lhs => rw [hid]
    exact norm_sub_le (g (y + (M : ℂ) • v₀) - g y)
      ((g (y + (M : ℂ) • v₀) - g y) - (M : ℂ) • (g (y + v₀) - g y))
  have hdiff_le : ‖g (y + (M : ℂ) • v₀) - g y‖ ≤ 2 * C := by
    have htri := norm_sub_le (g (y + (M : ℂ) • v₀)) (g y)
    linarith only [htri, hgy0, hgyM]
  have hstep1 : (M : ℝ) * ‖g (y + v₀) - g y‖ ≤ (M : ℝ) * (5 * C * t) := by
    have h1 : 2 * C ≤ 4 * C * ((M : ℝ) * t) := by nlinarith only [hC, hMt_ge]
    have h2 : (M : ℝ) * ((M : ℝ) - 1) * (C * t ^ 2) ≤ (M : ℝ) * (C * t) := by
      have h3 : ((M : ℝ) - 1) * t ≤ 1 := by nlinarith only [hMt_le, htpos]
      have h4 : 0 ≤ (M : ℝ) * (C * t) := by positivity
      have h5 : (M : ℝ) * ((M : ℝ) - 1) * (C * t ^ 2) = (M : ℝ) * (C * t) * (((M : ℝ) - 1) * t) := by
        ring
      nlinarith only [h3, h4, h5]
    linarith only [hrev, hdiff_le, hsimp, h1, h2]
  exact le_of_mul_le_mul_left hstep1 hM_pos

private lemma grid_axial_lip {n k : ℕ} {C t : ℝ} {N : ℕ}
    {p : Finset (Fin k → ℂ)} {g : (Fin k → ℂ) → (Fin (n + 1) → ℂ)}
    (hC : 1 ≤ C) (htpos : 0 < t) (htle : t ≤ 1 / 200)
    (hNt : (6 : ℝ) ≤ (N : ℝ) * t)
    (hGsub : gridFinset k t N ⊆ p)
    (hg_bd : ∀ x ∈ p, x ∈ ball 0 6 → ‖g x‖ ≤ C)
    (hg_cr : ∀ x ∈ p, x ∈ ball 0 5 → ∀ v : Fin k → ℂ,
      x + v ∈ p → x + Complex.I • v ∈ p → t / 2 ≤ ‖v‖ → ‖v‖ ≤ t →
      ‖g (x + Complex.I • v) - g x - Complex.I • (g (x + v) - g x)‖ ≤ C * t ^ 2)
    (z : Fin k → ℤ × ℤ) (hy5 : ‖gridPt t z‖ < 5) (j : Fin k)
    (w : ℂ) (hw : w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I) :
    ‖g (gridPt t z + (t : ℂ) • basisVec j w) - g (gridPt t z)‖ ≤ 8 * C * t := by
  let y := gridPt t z
  let u₀ : ℂ := inwardDir (y j)
  have hu₀_unit : u₀ = 1 ∨ u₀ = -1 ∨ u₀ = Complex.I ∨ u₀ = -Complex.I :=
    inwardDir_mem_units (y j)
  have hlip0 : ‖g (y + (t : ℂ) • basisVec j u₀) - g y‖ ≤ 5 * C * t :=
    grid_axial_lip_inward hC htpos htle hNt hGsub hg_bd hg_cr z hy5 j
  have hrot : ∀ (u : ℂ) (B : ℝ),
      (u = 1 ∨ u = -1 ∨ u = Complex.I ∨ u = -Complex.I) →
      ‖g (y + (t : ℂ) • basisVec j u) - g y‖ ≤ B →
      ‖g (y + (t : ℂ) • basisVec j (Complex.I * u)) - g y‖ ≤ B + C * t ^ 2 := by
    intro u B hu hB
    have hcr := grid_cr_dir htpos htle hNt hGsub hg_cr z hy5 j u hu
    have hid : g (y + (t : ℂ) • basisVec j (Complex.I * u)) - g y =
        (g (y + (t : ℂ) • basisVec j (Complex.I * u)) - g y -
          Complex.I • (g (y + (t : ℂ) • basisVec j u) - g y)) +
        Complex.I • (g (y + (t : ℂ) • basisVec j u) - g y) := by abel
    rw [hid]
    have htri := norm_add_le
      (g (y + (t : ℂ) • basisVec j (Complex.I * u)) - g y -
        Complex.I • (g (y + (t : ℂ) • basisVec j u) - g y))
      (Complex.I • (g (y + (t : ℂ) • basisVec j u) - g y))
    rw [norm_smul, Complex.norm_I, one_mul] at htri
    linarith only [htri, hcr, hB]
  have hiu1 := mul_I_mem_units hu₀_unit
  have hiu2 := mul_I_mem_units hiu1
  have hlip1 := hrot u₀ (5 * C * t) hu₀_unit hlip0
  have hlip2 := hrot (Complex.I * u₀) (5 * C * t + C * t ^ 2) hiu1 hlip1
  have hlip3 := hrot (Complex.I * (Complex.I * u₀)) (5 * C * t + C * t ^ 2 + C * t ^ 2) hiu2 hlip2
  have hCt0 : 0 ≤ C * t := by positivity
  have hCt2 : C * t ^ 2 ≤ C * t := by
    have ht1 : t ≤ 1 := by linarith only [htle]
    have ht2 : t ^ 2 ≤ t := by nlinarith only [htpos, ht1]
    exact mul_le_mul_of_nonneg_left ht2 (by linarith only [hC])
  have hcover : w = u₀ ∨ w = Complex.I * u₀ ∨ w = Complex.I * (Complex.I * u₀) ∨
      w = Complex.I * (Complex.I * (Complex.I * u₀)) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; ring
    rcases hu₀_unit with h | h | h | h <;> rcases hw with rfl | rfl | rfl | rfl <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (by ring_nf; rw [Complex.I_sq])))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (Or.inr (by ring_nf; rw [hI3])))
    · exact Or.inr (Or.inr (Or.inl (by ring_nf; rw [Complex.I_sq]; ring)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (by ring_nf; rw [hI3]; ring)))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (Or.inr (by ring_nf; rw [hI4])))
    · exact Or.inr (Or.inl hI2.symm)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (by ring_nf; rw [hI3])))
    · exact Or.inr (Or.inl (by rw [mul_neg, hI2, neg_neg]))
    · exact Or.inr (Or.inr (Or.inr (by ring_nf; rw [hI4])))
    · exact Or.inr (Or.inr (Or.inl (by ring_nf; rw [hI3]; ring)))
    · exact Or.inl rfl
  dsimp only [y] at hlip0 hlip1 hlip2 hlip3
  rcases hcover with rfl | rfl | rfl | rfl
  · linarith only [hlip0, hCt0]
  · linarith only [hlip1, hCt2, hCt0]
  · linarith only [hlip2, hCt2, hCt0]
  · linarith only [hlip3, hCt2]

private lemma int_abs_sub_step_le {d : ℤ} {m : ℕ} (hd : |d| ≤ ((m + 1 : ℕ) : ℤ))
    (hle : ¬ |d| ≤ (m : ℤ)) :
    |d - (if 0 ≤ d then (1 : ℤ) else -1)| ≤ (m : ℤ) := by
  by_cases h0 : 0 ≤ d
  · rw [if_pos h0]
    rw [abs_of_nonneg h0] at hd hle
    have hpos : 0 ≤ d - 1 := by omega
    rw [abs_of_nonneg hpos]
    omega
  · rw [if_neg h0]
    have hneg : d < 0 := not_le.mp h0
    rw [abs_of_neg hneg] at hd hle
    have hle0 : d - (-1) ≤ 0 := by omega
    rw [abs_of_nonpos hle0]
    omega

private lemma grid_coord_walk_re {n k : ℕ} {C t : ℝ} {g : (Fin k → ℂ) → (Fin (n + 1) → ℂ)}
    (hlip : ∀ (z : Fin k → ℤ × ℤ), ‖gridPt t z‖ < 5 → ∀ (j : Fin k) (w : ℂ),
      (w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I) →
      ‖g (gridPt t z + (t : ℂ) • basisVec j w) - g (gridPt t z)‖ ≤ 8 * C * t)
    (j : Fin k) (z : Fin k → ℤ × ℤ) (d : ℤ) (m : ℕ) (hd : |d| ≤ (m : ℤ))
    (hsafe : ∀ s : ℤ, |s| ≤ (m : ℤ) → ‖gridPt t (Function.update z j ((z j).1 + s, (z j).2))‖ < 5) :
    ‖g (gridPt t (Function.update z j ((z j).1 + d, (z j).2))) - g (gridPt t z)‖ ≤
      (m : ℝ) * (8 * C * t) := by
  induction m generalizing z d with
  | zero =>
    have hd0 : d = 0 := by
      have : |d| ≤ 0 := by simpa using hd
      exact abs_nonpos_iff.mp this
    subst hd0
    have hupd : Function.update z j ((z j).1 + 0, (z j).2) = z := by
      funext l
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [Function.update_of_ne hlj]
    rw [hupd, sub_self, norm_zero]
    simp
  | succ m ih =>
    by_cases hle : |d| ≤ (m : ℤ)
    · have hprev := ih z d hle (fun s hs => hsafe s (le_trans hs (by omega)))
      have hz0 : Function.update z j ((z j).1 + 0, (z j).2) = z := by
        funext l
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [Function.update_of_ne hlj]
      have hnn : 0 ≤ 8 * C * t := by
        have hsafe0 : ‖gridPt t z‖ < 5 := by
          rw [← hz0]
          exact hsafe 0 (by simp; omega)
        exact le_trans (norm_nonneg _) (hlip z hsafe0 j 1 (Or.inl rfl))
      rw [Nat.cast_succ]
      nlinarith only [hprev, hnn]
    · let step : ℤ := if 0 ≤ d then 1 else -1
      let d' : ℤ := d - step
      have hd'_le : |d'| ≤ (m : ℤ) := int_abs_sub_step_le hd hle
      let z1 := Function.update z j ((z j).1 + d', (z j).2)
      have hz1_upd : Function.update z1 j ((z1 j).1 + step, (z1 j).2) =
          Function.update z j ((z j).1 + d, (z j).2) := by
        funext l
        by_cases hlj : l = j
        · subst hlj
          simp only [z1, Function.update_self]
          ext
          · dsimp [d']; omega
          · rfl
        · simp [z1, Function.update_of_ne hlj]
      have h1 : ‖g (gridPt t z1) - g (gridPt t z)‖ ≤ (m : ℝ) * (8 * C * t) :=
        ih z d' hd'_le (fun s hs => hsafe s (le_trans hs (by omega)))
      have hz1_safe : ‖gridPt t z1‖ < 5 := hsafe d' (le_trans hd'_le (by omega))
      have hstep_eq : gridPt t (Function.update z j ((z j).1 + d, (z j).2)) =
          gridPt t z1 + (t : ℂ) • basisVec j (if 0 ≤ d then (1 : ℂ) else -1) := by
        rw [← hz1_upd, gridPt_step_re]
        congr 1; funext l
        by_cases hlj : l = j
        · subst hlj
          dsimp [step]
          split_ifs <;> simp [basisVec]
        · simp [basisVec, hlj]
      have h2 : ‖g (gridPt t (Function.update z j ((z j).1 + d, (z j).2))) - g (gridPt t z1)‖ ≤
          8 * C * t := by
        rw [hstep_eq]
        refine hlip z1 hz1_safe j _ ?_
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      have hdecomp : g (gridPt t (Function.update z j ((z j).1 + d, (z j).2))) - g (gridPt t z) =
          (g (gridPt t (Function.update z j ((z j).1 + d, (z j).2))) - g (gridPt t z1)) +
            (g (gridPt t z1) - g (gridPt t z)) := by abel
      rw [hdecomp]
      have htri := norm_add_le
        (g (gridPt t (Function.update z j ((z j).1 + d, (z j).2))) - g (gridPt t z1))
        (g (gridPt t z1) - g (gridPt t z))
      rw [Nat.cast_succ]
      linarith only [htri, h1, h2]

private lemma grid_coord_walk_im {n k : ℕ} {C t : ℝ} {g : (Fin k → ℂ) → (Fin (n + 1) → ℂ)}
    (hlip : ∀ (z : Fin k → ℤ × ℤ), ‖gridPt t z‖ < 5 → ∀ (j : Fin k) (w : ℂ),
      (w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I) →
      ‖g (gridPt t z + (t : ℂ) • basisVec j w) - g (gridPt t z)‖ ≤ 8 * C * t)
    (j : Fin k) (z : Fin k → ℤ × ℤ) (d : ℤ) (m : ℕ) (hd : |d| ≤ (m : ℤ))
    (hsafe : ∀ s : ℤ, |s| ≤ (m : ℤ) → ‖gridPt t (Function.update z j ((z j).1, (z j).2 + s))‖ < 5) :
    ‖g (gridPt t (Function.update z j ((z j).1, (z j).2 + d))) - g (gridPt t z)‖ ≤
      (m : ℝ) * (8 * C * t) := by
  induction m generalizing z d with
  | zero =>
    have hd0 : d = 0 := by
      have : |d| ≤ 0 := by simpa using hd
      exact abs_nonpos_iff.mp this
    subst hd0
    have hupd : Function.update z j ((z j).1, (z j).2 + 0) = z := by
      funext l
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [Function.update_of_ne hlj]
    rw [hupd, sub_self, norm_zero]
    simp
  | succ m ih =>
    by_cases hle : |d| ≤ (m : ℤ)
    · have hprev := ih z d hle (fun s hs => hsafe s (le_trans hs (by omega)))
      have hz0 : Function.update z j ((z j).1, (z j).2 + 0) = z := by
        funext l
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [Function.update_of_ne hlj]
      have hnn : 0 ≤ 8 * C * t := by
        have hsafe0 : ‖gridPt t z‖ < 5 := by
          rw [← hz0]
          exact hsafe 0 (by simp; omega)
        exact le_trans (norm_nonneg _) (hlip z hsafe0 j 1 (Or.inl rfl))
      rw [Nat.cast_succ]
      nlinarith only [hprev, hnn]
    · let step : ℤ := if 0 ≤ d then 1 else -1
      let d' : ℤ := d - step
      have hd'_le : |d'| ≤ (m : ℤ) := int_abs_sub_step_le hd hle
      let z1 := Function.update z j ((z j).1, (z j).2 + d')
      have hz1_upd : Function.update z1 j ((z1 j).1, (z1 j).2 + step) =
          Function.update z j ((z j).1, (z j).2 + d) := by
        funext l
        by_cases hlj : l = j
        · subst hlj
          simp only [z1, Function.update_self]
          ext
          · rfl
          · dsimp [d']; omega
        · simp [z1, Function.update_of_ne hlj]
      have h1 : ‖g (gridPt t z1) - g (gridPt t z)‖ ≤ (m : ℝ) * (8 * C * t) :=
        ih z d' hd'_le (fun s hs => hsafe s (le_trans hs (by omega)))
      have hz1_safe : ‖gridPt t z1‖ < 5 := hsafe d' (le_trans hd'_le (by omega))
      have hstep_eq : gridPt t (Function.update z j ((z j).1, (z j).2 + d)) =
          gridPt t z1 + (t : ℂ) • basisVec j (if 0 ≤ d then Complex.I else -Complex.I) := by
        rw [← hz1_upd, gridPt_step_im]
        congr 1; funext l
        by_cases hlj : l = j
        · subst hlj
          dsimp [step]
          split_ifs <;> simp [basisVec]
        · simp [basisVec, hlj]
      have h2 : ‖g (gridPt t (Function.update z j ((z j).1, (z j).2 + d))) - g (gridPt t z1)‖ ≤
          8 * C * t := by
        rw [hstep_eq]
        refine hlip z1 hz1_safe j _ ?_
        split_ifs
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have hdecomp : g (gridPt t (Function.update z j ((z j).1, (z j).2 + d))) - g (gridPt t z) =
          (g (gridPt t (Function.update z j ((z j).1, (z j).2 + d))) - g (gridPt t z1)) +
            (g (gridPt t z1) - g (gridPt t z)) := by abel
      rw [hdecomp]
      have htri := norm_add_le
        (g (gridPt t (Function.update z j ((z j).1, (z j).2 + d))) - g (gridPt t z1))
        (g (gridPt t z1) - g (gridPt t z))
      rw [Nat.cast_succ]
      linarith only [htri, h1, h2]

private lemma grid_walk_lip {n k : ℕ} {C t : ℝ} {g : (Fin k → ℂ) → (Fin (n + 1) → ℂ)}
    (htpos : 0 < t)
    (hlip : ∀ (z : Fin k → ℤ × ℤ), ‖gridPt t z‖ < 5 → ∀ (j : Fin k) (w : ℂ),
      (w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I) →
      ‖g (gridPt t z + (t : ℂ) • basisVec j w) - g (gridPt t z)‖ ≤ 8 * C * t)
    (z₁ z₂ : Fin k → ℤ × ℤ)
    (hnorm1 : ‖gridPt t z₁‖ < 5 - 20 * t)
    (hclose : ∀ j, |(z₂ j).1 - (z₁ j).1| ≤ 8 ∧ |(z₂ j).2 - (z₁ j).2| ≤ 8) :
    ‖g (gridPt t z₂) - g (gridPt t z₁)‖ ≤ (16 * k : ℝ) * (8 * C * t) := by
  let mix : ℕ → Fin k → ℤ × ℤ := fun m j => if j.val < m then z₂ j else z₁ j
  have hmix_norm : ∀ (z' : Fin k → ℤ × ℤ),
      (∀ j, |(z' j).1 - (z₁ j).1| ≤ 8 ∧ |(z' j).2 - (z₁ j).2| ≤ 8) →
      ‖gridPt t z'‖ < 5 := by
    intro z' hzd
    rw [pi_norm_lt_iff (by norm_num)]
    intro j
    have hj1 : ‖gridPt t z₁ j‖ < 5 - 20 * t :=
      lt_of_le_of_lt (norm_le_pi_norm (gridPt t z₁) j) hnorm1
    have hdiff_le : ‖gridPt t z' j - gridPt t z₁ j‖ ≤ 16 * t := by
      have hre : |(gridPt t z' j - gridPt t z₁ j).re| ≤ 8 * t := by
        simp only [Complex.sub_re, gridPt, ← sub_mul, abs_mul, abs_of_pos htpos]
        have h1 : |((z' j).1 : ℝ) - ((z₁ j).1 : ℝ)| ≤ 8 := by exact_mod_cast (hzd j).1
        nlinarith only [h1, htpos]
      have him : |(gridPt t z' j - gridPt t z₁ j).im| ≤ 8 * t := by
        simp only [Complex.sub_im, gridPt, ← sub_mul, abs_mul, abs_of_pos htpos]
        have h2 : |((z' j).2 : ℝ) - ((z₁ j).2 : ℝ)| ≤ 8 := by exact_mod_cast (hzd j).2
        nlinarith only [h2, htpos]
      have hsq : Complex.normSq (gridPt t z' j - gridPt t z₁ j) ≤ (16 * t) ^ 2 := by
        rw [Complex.normSq_apply]
        have hre2 := sq_abs (gridPt t z' j - gridPt t z₁ j).re
        have him2 := sq_abs (gridPt t z' j - gridPt t z₁ j).im
        nlinarith only [hre, him, hre2, him2,
          abs_nonneg (gridPt t z' j - gridPt t z₁ j).re,
          abs_nonneg (gridPt t z' j - gridPt t z₁ j).im]
      rw [Complex.normSq_eq_norm_sq] at hsq
      nlinarith only [hsq, htpos, norm_nonneg (gridPt t z' j - gridPt t z₁ j)]
    have htri := norm_add_le (gridPt t z' j - gridPt t z₁ j) (gridPt t z₁ j)
    rw [sub_add_cancel] at htri
    linarith only [htri, hdiff_le, hj1, htpos]
  have hstep_m : ∀ m : ℕ, m ≤ k →
      ‖g (gridPt t (mix m)) - g (gridPt t z₁)‖ ≤ (16 * m : ℝ) * (8 * C * t) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : mix 0 = z₁ := by funext j; simp [mix]
      rw [h0, sub_self, norm_zero]
      simp
    | succ m ih =>
      intro hmk
      have hprev := ih (Nat.le_of_succ_le hmk)
      let j : Fin k := ⟨m, hmk⟩
      let zm := mix m
      let zmid := Function.update zm j ((zm j).1 + ((z₂ j).1 - (z₁ j).1), (zm j).2)
      have hzm_j : zm j = z₁ j := by simp [zm, mix, j]
      have hmix_succ : mix (m + 1) =
          Function.update zmid j ((zmid j).1, (zmid j).2 + ((z₂ j).2 - (z₁ j).2)) := by
        funext l
        by_cases hlj : l = j
        · subst hlj
          simp only [mix, zmid, Function.update_self, hzm_j, j, Nat.lt_succ_self, ↓reduceIte]
          ext <;> dsimp <;> omega
        · have hlne : l.val ≠ m := fun h => hlj (Fin.ext h)
          have hlt_iff : l.val < m + 1 ↔ l.val < m := by omega
          simp [mix, zmid, zm, Function.update_of_ne hlj, hlt_iff]
      have hbound_zm : ∀ l, |(zm l).1 - (z₁ l).1| ≤ 8 ∧ |(zm l).2 - (z₁ l).2| ≤ 8 := by
        intro l
        dsimp [zm, mix]
        split_ifs
        · exact hclose l
        · simp
      have hw1 : ‖g (gridPt t zmid) - g (gridPt t zm)‖ ≤ (8 : ℝ) * (8 * C * t) := by
        refine grid_coord_walk_re hlip j zm ((z₂ j).1 - (z₁ j).1) 8 (hclose j).1 fun s hs => ?_
        refine hmix_norm _ fun l => ?_
        by_cases hlj : l = j
        · subst hlj
          simp only [Function.update_self, hzm_j]
          exact ⟨by simpa using hs, by simp⟩
        · simp only [Function.update_of_ne hlj]
          exact hbound_zm l
      have hw2 : ‖g (gridPt t (mix (m + 1))) - g (gridPt t zmid)‖ ≤ (8 : ℝ) * (8 * C * t) := by
        rw [hmix_succ]
        refine grid_coord_walk_im hlip j zmid ((z₂ j).2 - (z₁ j).2) 8 (hclose j).2 fun s hs => ?_
        refine hmix_norm _ fun l => ?_
        by_cases hlj : l = j
        · subst hlj
          simp only [Function.update_self, zmid, hzm_j]
          exact ⟨by simpa using (hclose j).1, by simpa using hs⟩
        · simp only [Function.update_of_ne hlj, zmid]
          exact hbound_zm l
      have hdecomp : g (gridPt t (mix (m + 1))) - g (gridPt t z₁) =
          (g (gridPt t (mix (m + 1))) - g (gridPt t zmid)) +
          ((g (gridPt t zmid) - g (gridPt t zm)) + (g (gridPt t zm) - g (gridPt t z₁))) := by
        abel
      rw [hdecomp]
      have htri1 := norm_add_le (g (gridPt t (mix (m + 1))) - g (gridPt t zmid))
        ((g (gridPt t zmid) - g (gridPt t zm)) + (g (gridPt t zm) - g (gridPt t z₁)))
      have htri2 := norm_add_le (g (gridPt t zmid) - g (gridPt t zm))
        (g (gridPt t zm) - g (gridPt t z₁))
      rw [Nat.cast_succ]
      linarith only [htri1, htri2, hw1, hw2, hprev]
  have hmk : mix k = z₂ := by
    funext j
    simp [mix, j.isLt]
  simpa [hmk] using hstep_m k le_rfl

/- Section 5: Ray panel construction and main theorem -/

private noncomputable def rayPoints {k : ℕ} (t : ℝ) (q H : Fin k → ℂ) : Finset (Fin k → ℂ) :=
  let M : ℕ := Nat.ceil (‖H‖ / t)
  let v : Fin k → ℂ := ((M : ℂ)⁻¹) • H
  (Finset.range (M + 1)).biUnion fun m =>
    { q + (m : ℂ) • v,
      q + (m : ℂ) • v + Complex.I • v,
      q + (m : ℂ) • (Complex.I • v),
      q + (m : ℂ) • (Complex.I • v) - v }

private lemma ray_cr_of_panel {n k : ℕ} {C t : ℝ}
    {p : Finset (Fin k → ℂ)} {g : (Fin k → ℂ) → (Fin (n + 1) → ℂ)}
    (hC : 1 ≤ C) (htpos : 0 < t)
    (hg_cr : ∀ x ∈ p, x ∈ ball 0 5 → ∀ v : Fin k → ℂ,
      x + v ∈ p → x + Complex.I • v ∈ p → t / 2 ≤ ‖v‖ → ‖v‖ ≤ t →
      ‖g (x + Complex.I • v) - g x - Complex.I • (g (x + v) - g x)‖ ≤ C * t ^ 2)
    (q H : Fin k → ℂ) (h2t : 2 * t ≤ ‖H‖)
    (hq5 : ‖q‖ < 5) (hqH5 : ‖q + H‖ < 5) (hqiH5 : ‖q + Complex.I • H‖ < 5)
    (hray_sub : rayPoints t q H ⊆ p) :
    ‖g (q + Complex.I • H) - g q - Complex.I • (g (q + H) - g q)‖ ≤
      2 * C * (‖H‖ + t) ^ 2 := by
  let M : ℕ := Nat.ceil (‖H‖ / t)
  let v : Fin k → ℂ := ((M : ℂ)⁻¹) • H
  have hHt_ge2 : (2 : ℝ) ≤ ‖H‖ / t := (le_div_iff₀ htpos).mpr (by linarith only [h2t])
  have hM_ge2 : 2 ≤ M := by
    have h1 : (2 : ℝ) ≤ (M : ℝ) := le_trans hHt_ge2 (Nat.le_ceil _)
    exact_mod_cast h1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMv : (M : ℂ) • v = H := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hM_ne, one_smul]
  have hv_norm : ‖v‖ = ‖H‖ / (M : ℝ) := by
    dsimp [v]
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  have hv_le : ‖v‖ ≤ t := by
    rw [hv_norm, div_le_iff₀ hM_pos]
    have h1 := (div_le_iff₀ htpos).mp (Nat.le_ceil (‖H‖ / t))
    linarith only [h1]
  have hMt_lt : (M : ℝ) * t < ‖H‖ + t := by
    have hlt : (M : ℝ) < ‖H‖ / t + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_lt_mul_of_pos_right hlt htpos
    rw [add_mul, div_mul_cancel₀ _ htpos.ne', one_mul] at hmul
    exact hmul
  have hv_ge : t / 2 ≤ ‖v‖ := by
    rw [hv_norm, le_div_iff₀ hM_pos]
    have hcomm : t / 2 * (M : ℝ) = (M : ℝ) * t / 2 := by ring
    linarith only [hcomm, hMt_lt, h2t, norm_nonneg H]
  have hray_pt1 : ∀ m, m ≤ M → q + (m : ℂ) • v ∈ p := fun m hm => by
    apply hray_sub
    rw [rayPoints, Finset.mem_biUnion]
    exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), by simp [M, v]⟩
  have hray_pt2 : ∀ m, m ≤ M → q + (m : ℂ) • v + Complex.I • v ∈ p := fun m hm => by
    apply hray_sub
    rw [rayPoints, Finset.mem_biUnion]
    exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), by simp [M, v]⟩
  have hray_pt3 : ∀ m, m ≤ M → q + (m : ℂ) • (Complex.I • v) ∈ p := fun m hm => by
    apply hray_sub
    rw [rayPoints, Finset.mem_biUnion]
    exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), by simp [M, v]⟩
  have hray_pt4 : ∀ m, m ≤ M → q + (m : ℂ) • (Complex.I • v) - v ∈ p := fun m hm => by
    apply hray_sub
    rw [rayPoints, Finset.mem_biUnion]
    exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), by simp [M, v]⟩
  have hx_m_ball5 : ∀ m, m ≤ M → q + (m : ℂ) • v ∈ ball 0 5 := by
    intro m hm
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hm0 : m = 0
    · subst hm0; simpa using hq5
    · let α : ℝ := (m : ℝ) / (M : ℝ)
      have hconv : q + (m : ℂ) • v = ((1 - α : ℝ) : ℂ) • q + (α : ℂ) • (q + H) := by
        have h1 : (m : ℂ) • v = (α : ℂ) • H := by
          dsimp [v, α]
          rw [smul_smul]
          congr 1
          simp [div_eq_mul_inv]
        rw [h1, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_add]
        abel
      rw [hconv]
      have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) hM_pos
      have hα1 : α ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hm)
      have htri := norm_add_le (((1 - α : ℝ) : ℂ) • q) ((α : ℂ) • (q + H))
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hα1]), Real.norm_of_nonneg hα0.le] at htri
      nlinarith only [htri, hq5, hqH5, hα0, hα1]
  have hy_m_ball5 : ∀ m, m ≤ M → q + (m : ℂ) • (Complex.I • v) ∈ ball 0 5 := by
    intro m hm
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hm0 : m = 0
    · subst hm0; simpa using hq5
    · let α : ℝ := (m : ℝ) / (M : ℝ)
      have hconv : q + (m : ℂ) • (Complex.I • v) =
          ((1 - α : ℝ) : ℂ) • q + (α : ℂ) • (q + Complex.I • H) := by
        have h1 : (m : ℂ) • (Complex.I • v) = (α : ℂ) • (Complex.I • H) := by
          dsimp [v, α]
          rw [smul_comm Complex.I ((M : ℂ)⁻¹), smul_smul]
          congr 1
          simp [div_eq_mul_inv]
        rw [h1, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_add]
        abel
      rw [hconv]
      have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) hM_pos
      have hα1 : α ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hm)
      have htri := norm_add_le (((1 - α : ℝ) : ℂ) • q) ((α : ℂ) • (q + Complex.I • H))
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hα1]), Real.norm_of_nonneg hα0.le] at htri
      nlinarith only [htri, hq5, hqiH5, hα0, hα1]
  have hcr0 : ‖g (q + Complex.I • v) - g q - Complex.I • (g (q + v) - g q)‖ ≤ C * t ^ 2 :=
    hg_cr q (by simpa using hray_pt1 0 (Nat.zero_le M)) (by simpa using hx_m_ball5 0 (Nat.zero_le M))
      v (by simpa using hray_pt1 1 (by omega)) (by simpa using hray_pt3 1 (by omega)) hv_ge hv_le
  have hray1 : ∀ m, 1 ≤ m → m < M →
      ‖g (q + ((m + 1 : ℕ) : ℂ) • v) - (2 : ℂ) • g (q + (m : ℂ) • v) +
        g (q + ((m - 1 : ℕ) : ℂ) • v)‖ ≤ 2 * (C * t ^ 2) := by
    intro m hm1 hmM
    have hplus : q + (m : ℂ) • v + v = q + ((m + 1 : ℕ) : ℂ) • v := by
      rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
    have hminus : q + (m : ℂ) • v - v = q + ((m - 1 : ℕ) : ℂ) • v := by
      have hm_eq : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
        have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
        exact_mod_cast this
      rw [hm_eq, add_smul, one_smul]; abel
    have hii : Complex.I • (Complex.I • v) = -v := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have hc1 := hg_cr (q + (m : ℂ) • v) (hray_pt1 m hmM.le) (hx_m_ball5 m hmM.le) v
      (by rw [hplus]; exact hray_pt1 (m + 1) hmM) (hray_pt2 m hmM.le) hv_ge hv_le
    have hc2 := hg_cr (q + (m : ℂ) • v) (hray_pt1 m hmM.le) (hx_m_ball5 m hmM.le) (Complex.I • v)
      (hray_pt2 m hmM.le)
      (by rw [hii, ← sub_eq_add_neg, hminus]; exact hray_pt1 (m - 1) (by omega))
      (by rwa [norm_smul, Complex.norm_I, one_mul])
      (by rwa [norm_smul, Complex.norm_I, one_mul])
    have h2d := second_diff_of_cr g (q + (m : ℂ) • v) v (C * t ^ 2) hc1 hc2
    rwa [hplus, hminus] at h2d
  have hray2 : ∀ m, 1 ≤ m → m < M →
      ‖g (q + ((m + 1 : ℕ) : ℂ) • (Complex.I • v)) -
        (2 : ℂ) • g (q + (m : ℂ) • (Complex.I • v)) +
        g (q + ((m - 1 : ℕ) : ℂ) • (Complex.I • v))‖ ≤ 2 * (C * t ^ 2) := by
    intro m hm1 hmM
    have hplus : q + (m : ℂ) • (Complex.I • v) + Complex.I • v =
        q + ((m + 1 : ℕ) : ℂ) • (Complex.I • v) := by
      rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
    have hminus : q + (m : ℂ) • (Complex.I • v) - Complex.I • v =
        q + ((m - 1 : ℕ) : ℂ) • (Complex.I • v) := by
      have hm_eq : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
        have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
        exact_mod_cast this
      rw [hm_eq, add_smul, one_smul]; abel
    have hii : Complex.I • (Complex.I • v) = -v := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have hiii : Complex.I • (Complex.I • (Complex.I • v)) = -(Complex.I • v) := by
      rw [hii, smul_neg]
    have hc1 := hg_cr (q + (m : ℂ) • (Complex.I • v)) (hray_pt3 m hmM.le)
      (hy_m_ball5 m hmM.le) (Complex.I • v)
      (by rw [hplus]; exact hray_pt3 (m + 1) hmM)
      (by rw [hii, ← sub_eq_add_neg]; exact hray_pt4 m hmM.le)
      (by rwa [norm_smul, Complex.norm_I, one_mul])
      (by rwa [norm_smul, Complex.norm_I, one_mul])
    have hc2 := hg_cr (q + (m : ℂ) • (Complex.I • v)) (hray_pt3 m hmM.le)
      (hy_m_ball5 m hmM.le) (Complex.I • (Complex.I • v))
      (by rw [hii, ← sub_eq_add_neg]; exact hray_pt4 m hmM.le)
      (by rw [hiii, ← sub_eq_add_neg, hminus]; exact hray_pt3 (m - 1) (by omega))
      (by rwa [hii, norm_neg])
      (by rwa [hii, norm_neg])
    have h2d := second_diff_of_cr g (q + (m : ℂ) • (Complex.I • v)) (Complex.I • v)
      (C * t ^ 2) hc1 hc2
    rwa [hplus, hminus] at h2d
  have hmain := ray_cr_bound g q v M (C * t ^ 2) (by positivity) hcr0 hray1 hray2
  have hqM1 : q + (M : ℂ) • v = q + H := by rw [hMv]
  have hqM2 : q + (M : ℂ) • (Complex.I • v) = q + Complex.I • H := by
    rw [smul_comm (M : ℂ) Complex.I, hMv]
  rw [hqM1, hqM2] at hmain
  have hsq : 2 * (M : ℝ) ^ 2 * (C * t ^ 2) ≤ 2 * C * (‖H‖ + t) ^ 2 := by
    have heq : 2 * (M : ℝ) ^ 2 * (C * t ^ 2) = 2 * C * ((M : ℝ) * t) ^ 2 := by ring
    have hsq1 : ((M : ℝ) * t) ^ 2 ≤ (‖H‖ + t) ^ 2 := by
      have hnn : 0 ≤ (M : ℝ) * t := mul_nonneg hM_pos.le htpos.le
      nlinarith only [hMt_lt, hnn, htpos, norm_nonneg H]
    rw [heq]
    nlinarith only [hC, hsq1]
  exact le_trans hmain hsq

private lemma nonzero_gridPt_norm_ge {k : ℕ} {eta : ℝ} (heta : 0 < eta)
    {z : Fin k → ℤ × ℤ} (hne : gridPt eta z ≠ 0) :
    eta ≤ ‖gridPt eta z‖ := by
  have hex : ∃ j, z j ≠ (0, 0) := by
    by_contra hall
    apply hne
    funext j
    have hj : z j = (0, 0) := by
      by_contra hjne
      exact hall ⟨j, hjne⟩
    apply Complex.ext <;> simp [gridPt, hj]
  obtain ⟨j, hj⟩ := hex
  have h1 : (1 : ℝ) ≤ ((z j).1 : ℝ) ^ 2 + ((z j).2 : ℝ) ^ 2 := by
    have hne' : (z j).1 ≠ 0 ∨ (z j).2 ≠ 0 := by
      by_contra h0
      apply hj
      ext <;> tauto
    rcases hne' with h1 | h2
    · have habs : (1 : ℤ) ≤ |(z j).1| := Int.one_le_abs h1
      have hsq : |(z j).1| ^ 2 = (z j).1 ^ 2 := sq_abs _
      have hz1 : (1 : ℤ) ≤ (z j).1 ^ 2 := by nlinarith only [habs, hsq]
      have h1r : (1 : ℝ) ≤ ((z j).1 : ℝ) ^ 2 := by exact_mod_cast hz1
      nlinarith only [h1r]
    · have habs : (1 : ℤ) ≤ |(z j).2| := Int.one_le_abs h2
      have hsq : |(z j).2| ^ 2 = (z j).2 ^ 2 := sq_abs _
      have hz2 : (1 : ℤ) ≤ (z j).2 ^ 2 := by nlinarith only [habs, hsq]
      have h2r : (1 : ℝ) ≤ ((z j).2 : ℝ) ^ 2 := by exact_mod_cast hz2
      nlinarith only [h2r]
  have hj_norm : eta ≤ ‖gridPt eta z j‖ := by
    have hsq : eta ^ 2 ≤ Complex.normSq (gridPt eta z j) := by
      rw [Complex.normSq_apply]
      simp only [gridPt]
      nlinarith only [h1, heta]
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith only [hsq, heta, norm_nonneg (gridPt eta z j)]
  exact le_trans hj_norm (norm_le_pi_norm (gridPt eta z) j)

private lemma h2_proof :
    OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n k C δ hC hδ
  let E := Fin (n + 1) → ℂ
  let D := Fin k → ℂ
  by_cases hk : k = 0
  · subst hk
    let t : ℝ := min 1 (δ / 2)
    have htpos : 0 < t := lt_min zero_lt_one (half_pos hδ)
    refine ⟨t, {0}, fun _ => 0, htpos, min_le_left _ _,
      le_trans (min_le_right _ _) (by linarith only [hδ]), rfl, ?_, ?_, ?_⟩
    · intro x _
      exact ⟨Finset.mem_singleton_self 0, by simp [Metric.mem_ball]⟩
    · intro x _ y _
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp only [sub_self, norm_zero, zero_add, mul_zero]
      have ht_half : t ≤ δ / 2 := min_le_right _ _
      linarith only [ht_half]
    · intro g _ x _ h _
      simp only [sub_self, smul_zero, norm_zero]
      have hnn : 0 ≤ 2 * C * ‖h‖ ^ 2 := by positivity
      linarith only [hnn, hδ]
  · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    let eta : ℝ := min (1 / 100) (δ / (200 * ((k : ℝ) + 1) * C))
    have heta_pos : 0 < eta := lt_min (by norm_num) (by positivity)
    have heta_le1 : eta ≤ 1 / 100 := min_le_left _ _
    have heta_le2 : eta ≤ δ / (200 * ((k : ℝ) + 1) * C) := min_le_right _ _
    let t : ℝ := eta / 2
    have htpos : 0 < t := half_pos heta_pos
    have htle : t ≤ 1 / 200 := by dsimp [t]; linarith only [heta_le1]
    have ht1 : t ≤ 1 := by linarith only [htle]
    have heta_mul : 200 * ((k : ℝ) + 1) * C * eta ≤ δ := by
      have hden : 0 < 200 * ((k : ℝ) + 1) * C := by positivity
      have h := (le_div_iff₀ hden).mp heta_le2
      linarith only [h]
    have htδ : t ≤ δ := by
      have h1 : t ≤ eta := by dsimp [t]; linarith only [heta_pos]
      have hge : (1 : ℝ) ≤ 200 * ((k : ℝ) + 1) * C := by nlinarith only [hC, hk_nn]
      have h2 : eta ≤ 200 * ((k : ℝ) + 1) * C * eta := by nlinarith only [hge, heta_pos]
      linarith only [h1, h2, heta_mul]
    let eps : ℝ := 10 * eta
    have heps_le : eps ≤ 1 / 10 := by dsimp [eps]; linarith only [heta_le1]
    let Nt : ℕ := Nat.ceil (6 / t)
    have hNt : (6 : ℝ) ≤ (Nt : ℝ) * t :=
      (div_le_iff₀ htpos).mp (Nat.le_ceil (6 / t))
    let Neta : ℕ := Nat.ceil (6 / eta)
    have hNeta : (6 : ℝ) ≤ (Neta : ℝ) * eta :=
      (div_le_iff₀ heta_pos).mp (Nat.le_ceil (6 / eta))
    let Gt : Finset D := gridFinset k t Nt
    let Geta : Finset D := gridFinset k eta Neta
    let p : Finset D :=
      Gt ∪ Geta.biUnion (fun q => Geta.biUnion (fun q1 => rayPoints t q (q1 - q)))
    let a : D → D := fun x => gridPt eta (roundGrid eta eps x)
    have ha0 : a 0 = 0 := by
      dsimp [a]
      rw [roundGrid_zero, gridPt_zero]
    have ha_approx : ∀ x : D, ‖a x - ((1 - eps : ℝ) : ℂ) • x‖ ≤ eta :=
      fun x => norm_gridPt_roundGrid_sub_le heta_pos x
    have ha_norm : ∀ x : D, x ∈ ball 0 5 → ‖a x‖ < 5 - 40 * eta := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have h1 := ha_approx x
      have h2 : ‖((1 - eps : ℝ) : ℂ) • x‖ < (1 - eps) * 5 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [heps_le])]
        nlinarith only [hx, heps_le]
      have htri := norm_add_le (a x - ((1 - eps : ℝ) : ℂ) • x) (((1 - eps : ℝ) : ℂ) • x)
      rw [sub_add_cancel] at htri
      have heps_def : eps = 10 * eta := rfl
      linarith only [htri, h1, h2, heps_def, heta_pos]
    have ha_mem_Geta : ∀ x : D, x ∈ ball 0 5 → a x ∈ Geta := by
      intro x hx
      have hlt : ‖a x‖ < 6 := by linarith only [ha_norm x hx, heta_pos]
      exact mem_gridFinset_of_norm_lt heta_pos hNeta hlt
    have ha_mem_Gt : ∀ x : D, x ∈ ball 0 5 → a x ∈ Gt := by
      intro x hx
      have hlt : ‖a x‖ < 6 := by linarith only [ha_norm x hx, heta_pos]
      have heq : a x = gridPt t (fun j => (2 * (roundGrid eta eps x j).1,
          2 * (roundGrid eta eps x j).2)) := by
        dsimp [a]
        rw [show eta = 2 * t by dsimp [t]; ring, gridPt_double]
      rw [heq]
      exact mem_gridFinset_of_norm_lt htpos hNt (by rwa [← heq])
    refine ⟨t, p, a, htpos, ht1, htδ, ha0, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨Finset.mem_union_left _ (ha_mem_Gt x hx),
        by rw [Metric.mem_ball, dist_zero_right]; linarith only [ha_norm x hx, heta_pos]⟩
    · intro x _ y _
      have hx := ha_approx x
      have hy := ha_approx y
      have hdiff : ((1 - eps : ℝ) : ℂ) • (x - y) =
          (a x - a y) - (a x - ((1 - eps : ℝ) : ℂ) • x) +
            (a y - ((1 - eps : ℝ) : ℂ) • y) := by
        rw [smul_sub]; abel
      have h1 : (1 - eps) * ‖x - y‖ ≤ ‖a x - a y‖ + 2 * eta := by
        have hnorm : ‖((1 - eps : ℝ) : ℂ) • (x - y)‖ = (1 - eps) * ‖x - y‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [heps_le])]
        rw [← hnorm, hdiff]
        have htri1 := norm_add_le
          ((a x - a y) - (a x - ((1 - eps : ℝ) : ℂ) • x))
          (a y - ((1 - eps : ℝ) : ℂ) • y)
        have htri2 := norm_sub_le (a x - a y) (a x - ((1 - eps : ℝ) : ℂ) • x)
        linarith only [htri1, htri2, hx, hy]
      have h2 : ‖x - y‖ ≤ 2 * (1 - eps) * ‖x - y‖ := by
        nlinarith only [heps_le, norm_nonneg (x - y)]
      have h3 : 4 * eta + 2 * t ≤ δ := by
        have h4 : 4 * eta + 2 * t = 5 * eta := by dsimp [t]; ring
        have h5 : (5 : ℝ) ≤ 200 * ((k : ℝ) + 1) * C := by nlinarith only [hC, hk_nn]
        have h6 : 5 * eta ≤ 200 * ((k : ℝ) + 1) * C * eta := by nlinarith only [h5, heta_pos]
        linarith only [h4, h6, heta_mul]
      linarith only [h1, h2, h3]
    · intro g ⟨hg_bd, hg_cr⟩ x hx4 h hh1
      have hGt_sub : Gt ⊆ p := Finset.subset_union_left
      have hlip : ∀ (z : Fin k → ℤ × ℤ), ‖gridPt t z‖ < 5 → ∀ (j : Fin k) (w : ℂ),
          (w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I) →
          ‖g (gridPt t z + (t : ℂ) • basisVec j w) - g (gridPt t z)‖ ≤ 8 * C * t :=
        fun z hz j w hw => grid_axial_lip hC htpos htle hNt hGt_sub hg_bd hg_cr z hz j w hw
      have hx5 : x ∈ ball 0 5 := by
        rw [Metric.mem_ball, dist_zero_right] at hx4 ⊢; linarith only [hx4]
      have hxh5 : x + h ∈ ball 0 5 := by
        rw [Metric.mem_ball, dist_zero_right] at hx4 ⊢
        have htri := norm_add_le x h
        linarith only [htri, hx4, hh1]
      have hxih5 : x + Complex.I • h ∈ ball 0 5 := by
        rw [Metric.mem_ball, dist_zero_right] at hx4 ⊢
        have htri := norm_add_le x (Complex.I • h)
        rw [norm_smul, Complex.norm_I, one_mul] at htri
        linarith only [htri, hx4, hh1]
      let zq := roundGrid eta eps x
      let zq1 := roundGrid eta eps (x + h)
      let zq2 := roundGrid eta eps (x + Complex.I • h)
      let q : D := a x
      let q1 : D := a (x + h)
      let q2 : D := a (x + Complex.I • h)
      let H : D := q1 - q
      let zH : Fin k → ℤ × ℤ := fun j => ((zq1 j).1 - (zq j).1, (zq1 j).2 - (zq j).2)
      have hH_grid : H = gridPt eta zH := (gridPt_sub eta zq1 zq).symm
      let zq_iH : Fin k → ℤ × ℤ := fun j => ((zq j).1 - (zH j).2, (zq j).2 + (zH j).1)
      have hqiH_grid : q + Complex.I • H = gridPt eta zq_iH := by
        change gridPt eta zq + Complex.I • H = gridPt eta zq_iH
        have h1 : Complex.I • H = gridPt eta (fun j => (-(zH j).2, (zH j).1)) := by
          rw [hH_grid, gridPt_mul_I]
        rw [h1, ← gridPt_add]
        funext j
        apply Complex.ext <;> simp [gridPt, zq_iH, sub_eq_add_neg]
      have hqiH_q2 : ‖(q + Complex.I • H) - q2‖ ≤ 4 * eta := by
        let lam : ℂ := ((1 - eps : ℝ) : ℂ)
        have hcomm : lam • (Complex.I • h) = Complex.I • (lam • h) :=
          smul_comm lam Complex.I h
        have hid : (q + Complex.I • H) - q2 =
            (a x - lam • x) +
            Complex.I • ((a (x + h) - lam • (x + h)) - (a x - lam • x)) -
            (a (x + Complex.I • h) - lam • (x + Complex.I • h)) := by
          have h1 : lam • (x + h) = lam • x + lam • h := smul_add lam x h
          have h2 : lam • (x + Complex.I • h) = lam • x + Complex.I • (lam • h) := by
            rw [smul_add, hcomm]
          change (a x + Complex.I • (a (x + h) - a x)) - a (x + Complex.I • h) = _
          simp only [h1, h2, smul_sub, smul_add]
          abel
        rw [hid]
        have h1 : ‖a x - lam • x‖ ≤ eta := ha_approx x
        have h2 : ‖a (x + h) - lam • (x + h)‖ ≤ eta := ha_approx (x + h)
        have h3 : ‖a (x + Complex.I • h) - lam • (x + Complex.I • h)‖ ≤ eta :=
          ha_approx (x + Complex.I • h)
        have ht1 := norm_sub_le
          ((a x - lam • x) + Complex.I • ((a (x + h) - lam • (x + h)) - (a x - lam • x)))
          (a (x + Complex.I • h) - lam • (x + Complex.I • h))
        have ht2 := norm_add_le
          (a x - lam • x)
          (Complex.I • ((a (x + h) - lam • (x + h)) - (a x - lam • x)))
        rw [norm_smul, Complex.norm_I, one_mul] at ht2
        have ht3 := norm_sub_le (a (x + h) - lam • (x + h)) (a x - lam • x)
        linarith only [ht1, ht2, ht3, h1, h2, h3]
      have hqiH_norm : ‖q + Complex.I • H‖ < 5 - 36 * eta := by
        have hq2_lt : ‖q2‖ < 5 - 40 * eta := ha_norm (x + Complex.I • h) hxih5
        have htri := norm_add_le ((q + Complex.I • H) - q2) q2
        rw [sub_add_cancel] at htri
        linarith only [htri, hqiH_q2, hq2_lt]
      have hwalk_lip : ‖g q2 - g (q + Complex.I • H)‖ ≤ 64 * (k : ℝ) * C * eta := by
        let z1t : Fin k → ℤ × ℤ := fun j => (2 * (zq_iH j).1, 2 * (zq_iH j).2)
        let z2t : Fin k → ℤ × ℤ := fun j => (2 * (zq2 j).1, 2 * (zq2 j).2)
        have h2t_eq : eta = 2 * t := by dsimp [t]; ring
        have hz1t : gridPt t z1t = q + Complex.I • H := by
          rw [hqiH_grid]
          conv_rhs => rw [h2t_eq, gridPt_double]
        have hz2t : gridPt t z2t = q2 := by
          change gridPt t z2t = gridPt eta zq2
          conv_rhs => rw [h2t_eq, gridPt_double]
        have hnorm1t : ‖gridPt t z1t‖ < 5 - 20 * t := by
          rw [hz1t]
          have h20 : 20 * t = 10 * eta := by dsimp [t]; ring
          linarith only [hqiH_norm, h20, heta_pos]
        have hclose : ∀ j, |(z2t j).1 - (z1t j).1| ≤ 8 ∧ |(z2t j).2 - (z1t j).2| ≤ 8 := by
          intro j
          have hj : ‖(q + Complex.I • H) j - q2 j‖ ≤ 4 * eta :=
            le_trans (norm_le_pi_norm ((q + Complex.I • H) - q2) j) hqiH_q2
          have hre := le_trans (Complex.abs_re_le_norm _) hj
          have him := le_trans (Complex.abs_im_le_norm _) hj
          rw [hqiH_grid] at hre him
          have hre' : |((zq_iH j).1 : ℝ) - ((zq2 j).1 : ℝ)| ≤ 4 := by
            have hre1 : |((zq_iH j).1 : ℝ) - ((zq2 j).1 : ℝ)| * eta ≤ 4 * eta := by
              have heq : (gridPt eta zq_iH j - q2 j).re =
                  (((zq_iH j).1 : ℝ) - ((zq2 j).1 : ℝ)) * eta := by
                simp only [Complex.sub_re, gridPt, q2, a, zq2, sub_mul]
              rw [heq, abs_mul, abs_of_pos heta_pos] at hre
              exact hre
            nlinarith only [hre1, heta_pos]
          have him' : |((zq_iH j).2 : ℝ) - ((zq2 j).2 : ℝ)| ≤ 4 := by
            have him1 : |((zq_iH j).2 : ℝ) - ((zq2 j).2 : ℝ)| * eta ≤ 4 * eta := by
              have heq : (gridPt eta zq_iH j - q2 j).im =
                  (((zq_iH j).2 : ℝ) - ((zq2 j).2 : ℝ)) * eta := by
                simp only [Complex.sub_im, gridPt, q2, a, zq2, sub_mul]
              rw [heq, abs_mul, abs_of_pos heta_pos] at him
              exact him
            nlinarith only [him1, heta_pos]
          have hreZ : |(zq_iH j).1 - (zq2 j).1| ≤ 4 := by exact_mod_cast hre'
          have himZ : |(zq_iH j).2 - (zq2 j).2| ≤ 4 := by exact_mod_cast him'
          dsimp [z1t, z2t]
          constructor <;> rw [abs_le] at hreZ himZ ⊢ <;> omega
        have hw := grid_walk_lip htpos hlip z1t z2t hnorm1t hclose
        rw [hz1t, hz2t] at hw
        have heq : (16 * (k : ℝ)) * (8 * C * t) = 64 * (k : ℝ) * C * eta := by
          dsimp [t]; ring
        linarith only [hw, heq]
      change ‖g q2 - g q - Complex.I • (g q1 - g q)‖ ≤ 2 * C * ‖h‖ ^ 2 + δ
      by_cases hH0 : H = 0
      · have hq1q : q1 = q := sub_eq_zero.mp hH0
        have hqiHq : q + Complex.I • H = q := by rw [hH0, smul_zero, add_zero]
        rw [hq1q, sub_self, smul_zero, sub_zero]
        rw [hqiHq] at hwalk_lip
        have hnn : 0 ≤ 2 * C * ‖h‖ ^ 2 := by positivity
        have herr : 64 * (k : ℝ) * C * eta ≤ δ := by
          have hCe : 0 ≤ C * eta := by positivity
          have hcoef : 64 * (k : ℝ) ≤ 200 * ((k : ℝ) + 1) := by linarith only [hk_nn]
          have h1 : 64 * (k : ℝ) * (C * eta) ≤ 200 * ((k : ℝ) + 1) * (C * eta) :=
            mul_le_mul_of_nonneg_right hcoef hCe
          have heq1 : 64 * (k : ℝ) * (C * eta) = 64 * (k : ℝ) * C * eta := by ring
          have heq2 : 200 * ((k : ℝ) + 1) * (C * eta) = 200 * ((k : ℝ) + 1) * C * eta := by ring
          linarith only [h1, heq1, heq2, heta_mul]
        linarith only [hwalk_lip, hnn, herr]
      · have hH_ge : eta ≤ ‖H‖ := by
          rw [hH_grid] at hH0 ⊢
          exact nonzero_gridPt_norm_ge heta_pos hH0
        have h2t : 2 * t ≤ ‖H‖ := by dsimp [t]; linarith only [hH_ge]
        have hq5 : ‖q‖ < 5 := by linarith only [ha_norm x hx5, heta_pos]
        have hqH5 : ‖q + H‖ < 5 := by
          have hqH : q + H = q1 := by dsimp [H]; abel
          rw [hqH]
          linarith only [ha_norm (x + h) hxh5, heta_pos]
        have hqiH5 : ‖q + Complex.I • H‖ < 5 := by linarith only [hqiH_norm, heta_pos]
        have hray_sub : rayPoints t q H ⊆ p := by
          intro y hy
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨q, ha_mem_Geta x hx5, ?_⟩
          rw [Finset.mem_biUnion]
          refine ⟨q1, ha_mem_Geta (x + h) hxh5, ?_⟩
          exact hy
        have hray_main := ray_cr_of_panel hC htpos hg_cr q H h2t hq5 hqH5 hqiH5 hray_sub
        have hqH : q + H = q1 := by dsimp [H]; abel
        rw [hqH] at hray_main
        have hH_le : ‖H‖ ≤ ‖h‖ + 2 * eta := by
          have hid : H = ((1 - eps : ℝ) : ℂ) • h +
              (a (x + h) - ((1 - eps : ℝ) : ℂ) • (x + h)) -
              (a x - ((1 - eps : ℝ) : ℂ) • x) := by
            dsimp [H, q1, q]
            rw [smul_add]; abel
          rw [hid]
          have ht1 := norm_sub_le
            (((1 - eps : ℝ) : ℂ) • h + (a (x + h) - ((1 - eps : ℝ) : ℂ) • (x + h)))
            (a x - ((1 - eps : ℝ) : ℂ) • x)
          have ht2 := norm_add_le
            (((1 - eps : ℝ) : ℂ) • h)
            (a (x + h) - ((1 - eps : ℝ) : ℂ) • (x + h))
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [heps_le])] at ht2
          have h1 := ha_approx (x + h)
          have h2 := ha_approx x
          have heps0 : 0 ≤ eps := by dsimp [eps]; linarith only [heta_pos]
          nlinarith only [ht1, ht2, h1, h2, heps0, norm_nonneg h]
        have hsq_bound : 2 * C * (‖H‖ + t) ^ 2 ≤ 2 * C * ‖h‖ ^ 2 + 15 * C * eta := by
          have h1 : ‖H‖ + t ≤ ‖h‖ + 5 / 2 * eta := by dsimp [t]; linarith only [hH_le]
          have h2 : (‖H‖ + t) ^ 2 ≤ (‖h‖ + 5 / 2 * eta) ^ 2 := by
            nlinarith only [h1, norm_nonneg H, htpos, norm_nonneg h, heta_pos]
          have h3 : (‖h‖ + 5 / 2 * eta) ^ 2 - ‖h‖ ^ 2 ≤ 15 / 2 * eta := by
            nlinarith only [hh1, heta_le1, heta_pos, norm_nonneg h]
          nlinarith only [h2, h3, hC]
        have hfinal : g q2 - g q - Complex.I • (g q1 - g q) =
            (g q2 - g (q + Complex.I • H)) +
            (g (q + Complex.I • H) - g q - Complex.I • (g q1 - g q)) := by abel
        rw [hfinal]
        have htri := norm_add_le (g q2 - g (q + Complex.I • H))
          (g (q + Complex.I • H) - g q - Complex.I • (g q1 - g q))
        have herr : 64 * (k : ℝ) * C * eta + 15 * C * eta ≤ δ := by
          have hCe : 0 ≤ C * eta := by positivity
          have hcoef : 64 * (k : ℝ) + 15 ≤ 200 * ((k : ℝ) + 1) := by linarith only [hk_nn]
          have h1 : (64 * (k : ℝ) + 15) * (C * eta) ≤ 200 * ((k : ℝ) + 1) * (C * eta) :=
            mul_le_mul_of_nonneg_right hcoef hCe
          have heq1 : (64 * (k : ℝ) + 15) * (C * eta) = 64 * (k : ℝ) * C * eta + 15 * C * eta := by ring
          have heq2 : 200 * ((k : ℝ) + 1) * (C * eta) = 200 * ((k : ℝ) + 1) * C * eta := by ring
          linarith only [h1, heq1, heq2, heta_mul]
        linarith only [htri, hwalk_lip, hray_main, hsq_bound, herr]

end OMA.HodgeDiscreteCrInterpSub2

theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.HodgeDiscreteCrInterpSub2.h2_proof
