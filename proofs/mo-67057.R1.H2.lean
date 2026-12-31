import OMAReductions.R_mo_67057_R1
import Mathlib

/-!
# Proof of `mo-67057.R1.H2` via Roth's Theorem (1955)

We prove `OMA.R_mo_67057_R1.H2`: for every homogeneous binary form `F ∈ ℤ[X, Y]` of degree `r ≥ 3`
that is squarefree in `ℚ[X, Y]`, there exists `C₂ : ℤ` such that for every `h > C₂` and every
primitive solution `(x, y) ∈ primSols F h`, `max |x| |y| ≤ |h|^2`.

## Structure of the Proof

1. **Module 1 (`RothPart1`)**: Siegel's lemma over `ℤ` via pigeonhole and an elementary Chebyshev
   tail bound on the product box `∏_{j < m} {0, ..., d j}` using symmetry `k ↦ d - k`.
2. **Module 2 (`RothPart2`)**: Divided partial derivatives `divDeriv α P` over `ℤ, ℚ, ℝ` with
   exact multivariate Taylor and Leibniz identities, the multivariate constant-ratio lemma
   (`pderiv_ratio_const`), the generalized Wronskian lemma (`exists_generalized_wronskian_ne_zero`),
   primitive integer factorization across disjoint variable blocks with exact height
   multiplicativity, and the qualitative existential form of Roth's Lemma (`roth_lemma`).
3. **Module 3 (`RothPart3`)**: Construction of the auxiliary polynomial in `m = 2048 * D`
   variables vanishing to index `(1/2 - 1/64) * m` at `(α, ..., α)` and proof of Roth's theorem
   with exponent `9/4` (`roth_theorem_9_4`) for every real algebraic irrational `α`.
4. **Module 4 (`RothPart4`)**: Dehomogenization and squarefreeness transfer for binary forms,
   complex factorization into `d ∈ {r - 1, r}` distinct roots, per-root lower bounds (non-real,
   rational, and real irrational via `roth_theorem_9_4`), yielding `c_F * M^3 ≤ h^4` and hence
   `M ≤ h^2` for all `h > C₂`.
-/

namespace RothPart1

open Finset

-- ### 1. Siegel's Lemma

/-- Siegel's lemma over `ℤ`: given `M` homogeneous linear equations in `N` unknowns with `0 < M < N`
and integer coefficients bounded by `A ≥ 1`, there exists a nonzero integer vector `x : Fin N → ℤ`
satisfying `∀ i, ∑ j, L i j * x j = 0` with `∀ j, |x j| ≤ B` whenever `(B + 1)^N > (2 * N * A * B + 1)^M`.
In fact, with the explicit choice `B = ⌊(N * A)^(M / (N - M))⌋ + 1` (or any `B : ℕ` satisfying
`(2 * N * A * B + 1)^M < (B + 1)^N`), we obtain a nonzero solution with `|x j| ≤ B`. -/
theorem siegel_lemma {M N : ℕ} (L : Fin M → Fin N → ℤ) (A B : ℕ)
    (hA : ∀ i j, (L i j).natAbs ≤ A)
    (hcard : (2 * N * A * B + 1) ^ M < (B + 1) ^ N) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ B) ∧
      ∀ i : Fin M, ∑ j : Fin N, L i j * x j = 0 := by
  classical
  -- Map `y : Fin N → Fin (B + 1)` to `Fin M → Fin (2 * N * A * B + 1)` by shifting by `N * A * B`.
  let S := N * A * B
  have hsum_bound : ∀ (y : Fin N → Fin (B + 1)) (i : Fin M),
      0 ≤ (∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ) ∧
      (∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ) < (2 * S + 1 : ℤ) := by
    intro y i
    have habs : (∑ j : Fin N, L i j * (y j : ℤ)).natAbs ≤ S := by
      calc (∑ j : Fin N, L i j * (y j : ℤ)).natAbs
          ≤ ∑ j : Fin N, (L i j * (y j : ℤ)).natAbs := by
            have := Finset.abs_sum_le_sum_abs (f := fun j : Fin N => L i j * (y j : ℤ)) Finset.univ
            exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using this)
        _ = ∑ j : Fin N, (L i j).natAbs * (y j : ℕ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ ≤ ∑ _j : Fin N, A * B := by
            refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hA i j) (Nat.lt_succ_iff.mp (y j).isLt)
        _ = N * (A * B) := by simp
        _ = S := by simp [S, mul_assoc]
    have hle1 : -(S : ℤ) ≤ ∑ j : Fin N, L i j * (y j : ℤ) := by
      have := neg_abs_le (∑ j : Fin N, L i j * (y j : ℤ))
      have h1 : |∑ j : Fin N, L i j * (y j : ℤ)| ≤ (S : ℤ) := by
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr habs
      linarith
    have hle2 : ∑ j : Fin N, L i j * (y j : ℤ) ≤ (S : ℤ) := by
      have := le_abs_self (∑ j : Fin N, L i j * (y j : ℤ))
      have h1 : |∑ j : Fin N, L i j * (y j : ℤ)| ≤ (S : ℤ) := by
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr habs
      linarith
    omega
  let f : (Fin N → Fin (B + 1)) → (Fin M → Fin (2 * S + 1)) := fun y i =>
    ⟨((∑ j : Fin N, L i j * (y j : ℤ)) + (S : ℤ)).toNat, by
      have hb := hsum_bound y i
      omega⟩
  have hlt : Fintype.card (Fin M → Fin (2 * S + 1)) < Fintype.card (Fin N → Fin (B + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have h2S : 2 * S + 1 = 2 * N * A * B + 1 := by simp [S, mul_assoc]
    rw [h2S]
    exact hcard
  obtain ⟨y₁, y₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨fun j => (y₁ j : ℤ) - (y₂ j : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hne
    funext j
    have hj := hall j
    exact Fin.ext (by omega)
  · intro j
    dsimp only
    have h1 := (y₁ j).isLt
    have h2 := (y₂ j).isLt
    omega
  · intro i
    have hi : (f y₁ i).val = (f y₂ i).val := congrArg Fin.val (congrFun hfeq i)
    dsimp only [f] at hi
    have hb1 := hsum_bound y₁ i
    have hb2 := hsum_bound y₂ i
    have hsum_eq : ∑ j : Fin N, L i j * (y₁ j : ℤ) = ∑ j : Fin N, L i j * (y₂ j : ℤ) := by
      omega
    calc ∑ j : Fin N, L i j * ((y₁ j : ℤ) - (y₂ j : ℤ))
        = ∑ j : Fin N, (L i j * (y₁ j : ℤ) - L i j * (y₂ j : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin N, L i j * (y₁ j : ℤ)) - ∑ j : Fin N, L i j * (y₂ j : ℤ) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hsum_eq

/-- Explicit convenient form of Siegel's lemma when `2 * M ≤ N`:
there is a nonzero integer solution with `|x j| ≤ 2 * N * A`!
Wait: for `2 * M ≤ N`, test `B = 2 * N * A + 1`:
`(2 * N * A * B + 1)^M < (B^2)^M = B^(2M) ≤ B^N < (B + 1)^N`! -/
theorem siegel_lemma_half {M N : ℕ} (L : Fin M → Fin N → ℤ) (A : ℕ)
    (hN : 0 < N) (hMN : 2 * M ≤ N) (hA : ∀ i j, (L i j).natAbs ≤ A) :
    ∃ x : Fin N → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ 2 * N * A + 1) ∧
      ∀ i : Fin M, ∑ j : Fin N, L i j * x j = 0 := by
  let B := 2 * N * A + 1
  apply siegel_lemma L A B hA
  have hB1 : 1 ≤ B := by omega
  have h1 : 2 * N * A * B + 1 ≤ B * B := by
    dsimp [B]
    nlinarith
  have h2 : (2 * N * A * B + 1) ^ M ≤ B ^ (2 * M) := by
    calc (2 * N * A * B + 1) ^ M
        ≤ (B * B) ^ M := Nat.pow_le_pow_left h1 M
      _ = (B ^ 2) ^ M := by rw [sq]
      _ = B ^ (2 * M) := by rw [← pow_mul]
  have h3 : B ^ (2 * M) ≤ B ^ N := Nat.pow_le_pow_right hB1 hMN
  have h4 : B ^ N < (B + 1) ^ N := Nat.pow_lt_pow_left (Nat.lt_succ_self B) (by omega)
  omega

-- ### 2. Chebyshev Tail Bound on the Product Grid

/-- Centered linear coordinate on `{0, ..., d}` sums to zero by `k ↦ d - k`. -/
lemma sum_centered_range (d : ℕ) (hd : 0 < d) :
    ∑ k ∈ Finset.range (d + 1), ((k : ℝ) / (d : ℝ) - 1 / 2) = 0 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsym : ∑ k ∈ Finset.range (d + 1), ((k : ℝ) / (d : ℝ) - 1 / 2) =
      ∑ k ∈ Finset.range (d + 1), (((d - k : ℕ) : ℝ) / (d : ℝ) - 1 / 2) := by
    symm
    exact Finset.sum_range_reflect (fun k => (k : ℝ) / (d : ℝ) - 1 / 2) (d + 1)
  have hadd : (∑ k ∈ Finset.range (d + 1), ((k : ℝ) / (d : ℝ) - 1 / 2)) +
      (∑ k ∈ Finset.range (d + 1), (((d - k : ℕ) : ℝ) / (d : ℝ) - 1 / 2)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_sub hkd]
    field_simp [hdR]
    ring
  linarith

/-- Variance of a single coordinate on `{0, ..., d}` is at most `(1/4) * (d + 1)`. -/
lemma sum_sq_centered_range (d : ℕ) (hd : 0 < d) :
    ∑ k ∈ Finset.range (d + 1), ((k : ℝ) / (d : ℝ) - 1 / 2) ^ 2 ≤
      (1 / 4 : ℝ) * ((d + 1 : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  calc ∑ k ∈ Finset.range (d + 1), ((k : ℝ) / (d : ℝ) - 1 / 2) ^ 2
      ≤ ∑ _k ∈ Finset.range (d + 1), (1 / 4 : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkd : (k : ℝ) ≤ d := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        have h0 : (0 : ℝ) ≤ (k : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg k) hdR.le
        have h1 : (k : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdR).mpr hkd
        nlinarith
    _ = (1 / 4 : ℝ) * ((d + 1 : ℕ) : ℝ) := by
        simp [mul_comm]

/-- Sum of a single-coordinate function over a product grid `Fintype.piFinset`. -/
lemma sum_piFinset_single {m : ℕ} (s : Fin m → Finset ℕ) (i : Fin m) (f : ℕ → ℝ) :
    ∑ α ∈ Fintype.piFinset s, f (α i) =
      (∑ k ∈ s i, f k) * (∏ j ∈ Finset.univ.erase i, ((s j).card : ℝ)) := by
  classical
  have h1 : ∑ α ∈ Fintype.piFinset s, f (α i) =
      ∑ α ∈ Fintype.piFinset s, ∏ j : Fin m, (if j = i then f (α j) else 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
  rw [h1, ← Finset.prod_univ_sum (t := s) (f := fun j k => if j = i then f k else 1)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hji]

/-- Sum of a two-coordinate product function over a product grid `Fintype.piFinset` for `i ≠ l`. -/
lemma sum_piFinset_pair {m : ℕ} (s : Fin m → Finset ℕ) {i l : Fin m} (hil : i ≠ l)
    (f g : ℕ → ℝ) :
    ∑ α ∈ Fintype.piFinset s, f (α i) * g (α l) =
      (∑ k ∈ s i, f k) * (∑ k ∈ s l, g k) *
        (∏ j ∈ (Finset.univ.erase i).erase l, ((s j).card : ℝ)) := by
  classical
  have h1 : ∑ α ∈ Fintype.piFinset s, f (α i) * g (α l) =
      ∑ α ∈ Fintype.piFinset s,
        ∏ j : Fin m, (if j = i then f (α j) else if j = l then g (α j) else 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩)]
    have hrest : ∏ j ∈ (Finset.univ.erase i).erase l,
        (if j = i then f (α j) else if j = l then g (α j) else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hji, hjl]
    simp [hil.symm, hrest]
  rw [h1, ← Finset.prod_univ_sum (t := s) (f := fun j k => if j = i then f k else if j = l then g k else 1)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩)]
  rw [mul_assoc]
  congr 1
  · simp
  · congr 1
    · simp [hil.symm]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjl : j ≠ l := (Finset.mem_erase.mp hj).1
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hji, hjl]

/-- Chebyshev tail bound on the product grid `∏_j {0, ..., d j}`:
the number of grid points with `∑_j α_j / d_j ≤ (1/2 - δ) * m` is at most
`card(Box) / (4 * δ^2 * m)`. -/
theorem chebyshev_grid_tail {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 0 < d j)
    {δ : ℝ} (hδ : 0 < δ) :
    let Box := Fintype.piFinset (fun j : Fin m => Finset.range (d j + 1))
    let Low := Box.filter (fun α => ∑ j : Fin m, (α j : ℝ) / (d j : ℝ) ≤ (1 / 2 - δ) * (m : ℝ))
    (Low.card : ℝ) * (4 * δ ^ 2 * (m : ℝ)) ≤ (Box.card : ℝ) := by
  classical
  intro Box Low
  let s : Fin m → Finset ℕ := fun j => Finset.range (d j + 1)
  let c : Fin m → ℕ → ℝ := fun j k => (k : ℝ) / (d j : ℝ) - 1 / 2
  have hBox_card : (Box.card : ℝ) = ∏ j : Fin m, ((s j).card : ℝ) := by
    simp only [Box, s, Fintype.card_piFinset, Nat.cast_prod]
  -- Second moment of `∑ j, c j (α j)` over `Box`:
  have hvar : ∑ α ∈ Box, (∑ j : Fin m, c j (α j)) ^ 2 ≤ (m : ℝ) / 4 * (Box.card : ℝ) := by
    have hexpand : ∑ α ∈ Box, (∑ j : Fin m, c j (α j)) ^ 2 =
        ∑ i : Fin m, ∑ l : Fin m, ∑ α ∈ Box, c i (α i) * c l (α l) := by
      calc ∑ α ∈ Box, (∑ j : Fin m, c j (α j)) ^ 2
          = ∑ α ∈ Box, ∑ i : Fin m, ∑ l : Fin m, c i (α i) * c l (α l) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [sq, Finset.sum_mul_sum]
        _ = ∑ i : Fin m, ∑ α ∈ Box, ∑ l : Fin m, c i (α i) * c l (α l) := Finset.sum_comm
        _ = ∑ i : Fin m, ∑ l : Fin m, ∑ α ∈ Box, c i (α i) * c l (α l) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hexpand]
    have hoff : ∀ i l : Fin m, i ≠ l → ∑ α ∈ Box, c i (α i) * c l (α l) = 0 := by
      intro i l hil
      change ∑ α ∈ Fintype.piFinset s, c i (α i) * c l (α l) = 0
      rw [sum_piFinset_pair s hil]
      have h0 : ∑ k ∈ s i, c i k = 0 := sum_centered_range (d i) (hd i)
      simp [h0]
    have hdiag : ∀ i : Fin m, ∑ α ∈ Box, c i (α i) * c i (α i) ≤ (1 / 4 : ℝ) * (Box.card : ℝ) := by
      intro i
      change ∑ α ∈ Fintype.piFinset s, (c i (α i)) * (c i (α i)) ≤ _
      have hsq : ∑ α ∈ Fintype.piFinset s, c i (α i) * c i (α i) =
          (∑ k ∈ s i, (c i k) ^ 2) * (∏ j ∈ Finset.univ.erase i, ((s j).card : ℝ)) := by
        simpa only [sq] using sum_piFinset_single s i (fun k => c i k * c i k)
      rw [hsq, hBox_card, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      simpa only [s, c, Finset.card_range] using sum_sq_centered_range (d i) (hd i)
    calc ∑ i : Fin m, ∑ l : Fin m, ∑ α ∈ Box, c i (α i) * c l (α l)
        = ∑ i : Fin m, ∑ α ∈ Box, c i (α i) * c i (α i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · intro l _ hli; exact hoff i l hli.symm
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ ≤ ∑ _i : Fin m, (1 / 4 : ℝ) * (Box.card : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
      _ = (m : ℝ) / 4 * (Box.card : ℝ) := by simp; ring
  -- Markov inequality on `Low`:
  have hmarkov : (Low.card : ℝ) * (δ * (m : ℝ)) ^ 2 ≤ ∑ α ∈ Box, (∑ j : Fin m, c j (α j)) ^ 2 := by
    calc (Low.card : ℝ) * (δ * (m : ℝ)) ^ 2
        = ∑ _α ∈ Low, (δ * (m : ℝ)) ^ 2 := by simp
      _ ≤ ∑ α ∈ Low, (∑ j : Fin m, c j (α j)) ^ 2 := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hle : ∑ j : Fin m, (α j : ℝ) / (d j : ℝ) ≤ (1 / 2 - δ) * (m : ℝ) :=
            (Finset.mem_filter.mp hα).2
          have hsumc : ∑ j : Fin m, c j (α j) =
              (∑ j : Fin m, (α j : ℝ) / (d j : ℝ)) - (m : ℝ) / 2 := by
            simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            ring
          have hneg : ∑ j : Fin m, c j (α j) ≤ -(δ * (m : ℝ)) := by linarith
          have hnonneg : 0 ≤ δ * (m : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg m)
          nlinarith
      _ ≤ ∑ α ∈ Box, (∑ j : Fin m, c j (α j)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hcomb : (Low.card : ℝ) * (δ * (m : ℝ)) ^ 2 ≤ (m : ℝ) / 4 * (Box.card : ℝ) :=
      hmarkov.trans hvar
    have hmul : (Low.card : ℝ) * (4 * δ ^ 2 * (m : ℝ)) * (m : ℝ) ≤ (Box.card : ℝ) * (m : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hmR

end RothPart1

namespace RothPart2

open Finset

-- ### 1. Height and coordinate-wise degree bounds

noncomputable def polyHeight {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : ℕ :=
  P.support.sup fun β => (MvPolynomial.coeff β P).natAbs

lemma coeff_natAbs_le_polyHeight {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (β : Fin m →₀ ℕ) :
    (MvPolynomial.coeff β P).natAbs ≤ polyHeight P := by
  by_cases hβ : β ∈ P.support
  · exact Finset.le_sup (f := fun γ => (MvPolynomial.coeff γ P).natAbs) hβ
  · have h0 : MvPolynomial.coeff β P = 0 := MvPolynomial.notMem_support_iff.mp hβ
    simp [h0]

lemma polyHeight_le_iff {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (B : ℕ) :
    polyHeight P ≤ B ↔ ∀ β : Fin m →₀ ℕ, (MvPolynomial.coeff β P).natAbs ≤ B := by
  constructor
  · intro h β
    exact (coeff_natAbs_le_polyHeight P β).trans h
  · intro h
    exact Finset.sup_le fun β _ => h β

lemma polyHeight_pos_of_ne_zero {m : ℕ} {P : MvPolynomial (Fin m) ℤ} (hP : P ≠ 0) :
    0 < polyHeight P := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨β, hβ⟩ := hne
  have hc : MvPolynomial.coeff β P ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
  have hpos : 0 < (MvPolynomial.coeff β P).natAbs := Int.natAbs_pos.mpr hc
  exact lt_of_lt_of_le hpos (coeff_natAbs_le_polyHeight P β)

def DegLe {R : Type*} [CommRing R] {m : ℕ} (P : MvPolynomial (Fin m) R) (d : Fin m → ℕ) : Prop :=
  ∀ β ∈ P.support, ∀ j : Fin m, β j ≤ d j

lemma degLe_zero {R : Type*} [CommRing R] {m : ℕ} (d : Fin m → ℕ) :
    DegLe (0 : MvPolynomial (Fin m) R) d := by
  intro β hβ
  simp at hβ

lemma degLe_add {R : Type*} [CommRing R] {m : ℕ} {P Q : MvPolynomial (Fin m) R} {d : Fin m → ℕ}
    (hP : DegLe P d) (hQ : DegLe Q d) : DegLe (P + Q) d := by
  intro β hβ j
  rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h | h
  · exact hP β h j
  · exact hQ β h j

lemma degLe_neg {R : Type*} [CommRing R] {m : ℕ} {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ}
    (hP : DegLe P d) : DegLe (-P) d := by
  intro β hβ j
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero] at hβ
  exact hP β (MvPolynomial.mem_support_iff.mpr hβ) j

lemma degLe_smul {R : Type*} [CommRing R] {m : ℕ} {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ}
    (c : R) (hP : DegLe P d) : DegLe (c • P) d := by
  intro β hβ j
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hβ
  have hne : MvPolynomial.coeff β P ≠ 0 := fun h => hβ (by simp [h])
  exact hP β (MvPolynomial.mem_support_iff.mpr hne) j

lemma degLe_mul {R : Type*} [CommRing R] {m : ℕ} {P Q : MvPolynomial (Fin m) R}
    {d₁ d₂ : Fin m → ℕ} (hP : DegLe P d₁) (hQ : DegLe Q d₂) :
    DegLe (P * Q) (fun j => d₁ j + d₂ j) := by
  intro β hβ j
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hβ)
  simpa only [Finsupp.add_apply] using Nat.add_le_add (hP a ha j) (hQ b hb j)

lemma degLe_sum {R : Type*} [CommRing R] {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) R) (d : Fin m → ℕ)
    (hf : ∀ i ∈ s, DegLe (f i) d) : DegLe (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degLe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact degLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma degLe_prod {R : Type*} [CommRing R] {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) R) (d : Fin m → ℕ)
    (hf : ∀ i ∈ s, DegLe (f i) d) : DegLe (∏ i ∈ s, f i) (fun j => s.card * d j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul]
    intro β hβ j
    have h1 : β = 0 := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hβ
      by_contra hne
      exact hβ (if_neg (Ne.symm hne))
    simp [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := degLe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    intro β hβ j
    have := h1 β hβ j
    linarith

lemma degLe_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ} (hP : DegLe P d) :
    DegLe (MvPolynomial.map f P) d := by
  intro β hβ j
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hβ
  have hne : MvPolynomial.coeff β P ≠ 0 := fun h => hβ (by simp [h])
  exact hP β (MvPolynomial.mem_support_iff.mpr hne) j

lemma support_card_le_of_degLe {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ} (hP : DegLe P d) :
    P.support.card ≤ ∏ j : Fin m, (d j + 1) := by
  classical
  let Box : Finset (Fin m → ℕ) := Fintype.piFinset fun j => Finset.range (d j + 1)
  have hcard : Box.card = ∏ j : Fin m, (d j + 1) := by
    simp [Box, Fintype.card_piFinset]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun β : Fin m →₀ ℕ => (β : Fin m → ℕ)) ?_ ?_
  · intro β hβ
    refine Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_
    exact Nat.lt_succ_of_le (hP β hβ j)
  · intro a _ b _ hab
    ext j
    exact congrFun hab j

lemma polyHeight_add_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    polyHeight (P + Q) ≤ polyHeight P + polyHeight Q := by
  rw [polyHeight_le_iff]
  intro β
  rw [MvPolynomial.coeff_add]
  exact (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (coeff_natAbs_le_polyHeight P β) (coeff_natAbs_le_polyHeight Q β))

lemma polyHeight_neg {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    polyHeight (-P) = polyHeight P := by
  apply le_antisymm
  · rw [polyHeight_le_iff]
    intro β
    rw [MvPolynomial.coeff_neg, Int.natAbs_neg]
    exact coeff_natAbs_le_polyHeight P β
  · rw [polyHeight_le_iff]
    intro β
    have := coeff_natAbs_le_polyHeight (-P) β
    rwa [MvPolynomial.coeff_neg, Int.natAbs_neg] at this

lemma polyHeight_sum_le {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ) :
    polyHeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, polyHeight_le_iff]
    intro β; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyHeight_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma polyHeight_mul_le {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    polyHeight (P * Q) ≤ P.support.card * polyHeight P * polyHeight Q := by
  classical
  rw [polyHeight_le_iff]
  intro β
  rw [MvPolynomial.coeff_mul]
  have h1 : (∑ x ∈ HasAntidiagonal.antidiagonal β, MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q).natAbs ≤
      ∑ x ∈ (HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support),
        (MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q).natAbs := by
    have hfilt : ∑ x ∈ HasAntidiagonal.antidiagonal β, MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q =
        ∑ x ∈ (HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support),
          MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x hx hnot
      have h0 : MvPolynomial.coeff x.1 P = 0 := by
        rw [Finset.mem_filter] at hnot
        exact MvPolynomial.notMem_support_iff.mp (fun hm => hnot ⟨hx, hm⟩)
      simp [h0]
    rw [hfilt]
    have := Finset.abs_sum_le_sum_abs
      (f := fun x : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q)
      ((HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support))
    exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using this)
  have hcard : ((HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support)).card ≤ P.support.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hfst
      have hx1 : x.1 + x.2 = β := mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have hy1 : y.1 + y.2 = β := mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      have h2 : x.2 = y.2 := add_left_cancel (by rw [hx1, ← hy1, hfst])
      exact Prod.ext hfst h2
  calc (∑ x ∈ HasAntidiagonal.antidiagonal β, MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q).natAbs
      ≤ ∑ x ∈ (HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support),
          (MvPolynomial.coeff x.1 P * MvPolynomial.coeff x.2 Q).natAbs := h1
    _ ≤ ∑ _x ∈ (HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support),
          polyHeight P * polyHeight Q := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (coeff_natAbs_le_polyHeight P x.1) (coeff_natAbs_le_polyHeight Q x.2)
    _ = ((HasAntidiagonal.antidiagonal β).filter (fun x => x.1 ∈ P.support)).card * (polyHeight P * polyHeight Q) := by
        simp
    _ ≤ P.support.card * (polyHeight P * polyHeight Q) := Nat.mul_le_mul_right _ hcard
    _ = P.support.card * polyHeight P * polyHeight Q := by ring

-- ### 2. Divided Partial Derivatives (`divDeriv`)

/-- Divided partial derivative `(1/α!) ∂^α P`, defined directly over any commutative ring `R`. -/
noncomputable def divDeriv {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R :=
  ∑ β ∈ P.support,
    if α ≤ β then
      MvPolynomial.monomial (β - α)
        ((∏ j : Fin m, (Nat.choose (β j) (α j) : R)) * MvPolynomial.coeff β P)
    else 0

lemma coeff_divDeriv {R : Type*} [CommRing R] {m : ℕ} (α γ : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) R) :
    MvPolynomial.coeff γ (divDeriv α P) =
      (∏ j : Fin m, (Nat.choose ((γ + α) j) (α j) : R)) * MvPolynomial.coeff (γ + α) P := by
  classical
  unfold divDeriv
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : γ + α ∈ P.support
  · rw [Finset.sum_eq_single (γ + α)]
    · have hle : α ≤ γ + α := le_add_left le_rfl
      rw [if_pos hle, add_tsub_cancel_right, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro β _ hne
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial]
        split_ifs with hsub
        · exfalso
          apply hne
          have h1 : β - α + α = β := tsub_add_cancel_of_le hle
          rw [← h1, hsub]
        · rfl
      · simp
    · intro habs; exact absurd hmem habs
  · have hzero : MvPolynomial.coeff (γ + α) P = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun β hβ => ?_
    split_ifs with hle
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with hsub
      · exfalso
        apply hmem
        have h1 : β - α + α = β := tsub_add_cancel_of_le hle
        rw [← hsub, h1]
        exact hβ
      · rfl
    · simp

lemma divDeriv_zero {R : Type*} [CommRing R] {m : ℕ} (P : MvPolynomial (Fin m) R) :
    divDeriv 0 P = P := by
  ext γ
  rw [coeff_divDeriv]
  simp

lemma divDeriv_zero_poly {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ) :
    divDeriv α (0 : MvPolynomial (Fin m) R) = 0 := by
  ext γ
  simp [coeff_divDeriv]

lemma divDeriv_add {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ)
    (P Q : MvPolynomial (Fin m) R) :
    divDeriv α (P + Q) = divDeriv α P + divDeriv α Q := by
  ext γ
  simp only [MvPolynomial.coeff_add, coeff_divDeriv]
  ring

lemma divDeriv_neg {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) R) :
    divDeriv α (-P) = -divDeriv α P := by
  ext γ
  simp only [MvPolynomial.coeff_neg, coeff_divDeriv]
  ring

lemma divDeriv_smul {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ) (c : R)
    (P : MvPolynomial (Fin m) R) :
    divDeriv α (c • P) = c • divDeriv α P := by
  ext γ
  simp only [MvPolynomial.coeff_smul, coeff_divDeriv, smul_eq_mul]
  ring

lemma divDeriv_sum {R : Type*} [CommRing R] {m : ℕ} {ι : Type*} (α : Fin m →₀ ℕ)
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) :
    divDeriv α (∑ i ∈ s, f i) = ∑ i ∈ s, divDeriv α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divDeriv_zero_poly]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, divDeriv_add, ih]

lemma divDeriv_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (α : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (divDeriv α P) = divDeriv α (MvPolynomial.map f P) := by
  ext γ
  simp [MvPolynomial.coeff_map, coeff_divDeriv, map_mul, map_prod]

lemma divDeriv_monomial {R : Type*} [CommRing R] {m : ℕ} (α β : Fin m →₀ ℕ) (c : R) :
    divDeriv α (MvPolynomial.monomial β c) =
      if α ≤ β then
        MvPolynomial.monomial (β - α) ((∏ j : Fin m, (Nat.choose (β j) (α j) : R)) * c)
      else 0 := by
  ext γ
  rw [coeff_divDeriv, MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h3
  · rw [MvPolynomial.coeff_monomial]
    have hsub : β - α = γ := by
      rw [h1, add_tsub_cancel_right]
    rw [if_pos hsub, ← h1]
  · exfalso
    exact h2 (h1 ▸ le_add_left le_rfl)
  · rw [MvPolynomial.coeff_monomial]
    split_ifs with hsub
    · exfalso
      apply h1
      have := tsub_add_cancel_of_le h3
      rw [hsub] at this
      exact this.symm
    · simp
  · simp

lemma divDeriv_divDeriv {R : Type*} [CommRing R] {m : ℕ} (α β : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) R) :
    divDeriv α (divDeriv β P) =
      (∏ j : Fin m, (Nat.choose ((α + β) j) (α j) : R)) • divDeriv (α + β) P := by
  ext γ
  simp only [MvPolynomial.coeff_smul, coeff_divDeriv, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, add_assoc]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Finsupp.add_apply]
  norm_cast
  have hle1 : α j ≤ (α j + β j) := Nat.le_add_right _ _
  have hle2 : α j + β j ≤ γ j + (α j + β j) := Nat.le_add_left _ _
  congr 1
  have hfac1 := Nat.choose_mul_factorial_mul_factorial hle2
  have hfac2 := Nat.choose_mul_factorial_mul_factorial hle1
  have hfac3 := Nat.choose_mul_factorial_mul_factorial (show α j ≤ γ j + α j by omega)
  have hfac4 := Nat.choose_mul_factorial_mul_factorial (show β j ≤ γ j + (α j + β j) by omega)
  rw [show γ j + (α j + β j) - (α j + β j) = γ j by omega] at hfac1
  rw [show α j + β j - α j = β j by omega] at hfac2
  rw [show γ j + α j - α j = γ j by omega] at hfac3
  rw [show γ j + (α j + β j) - β j = γ j + α j by omega] at hfac4
  have hpos : 0 < (γ j).factorial * (α j).factorial * (β j).factorial := by positivity
  have heq1 : (γ j + α j).choose (α j) * (γ j + (α j + β j)).choose (β j) *
      ((γ j).factorial * (α j).factorial * (β j).factorial) =
      (γ j + (α j + β j)).factorial := by
    calc (γ j + α j).choose (α j) * (γ j + (α j + β j)).choose (β j) *
          ((γ j).factorial * (α j).factorial * (β j).factorial)
        = (γ j + (α j + β j)).choose (β j) * (β j).factorial *
          ((γ j + α j).choose (α j) * (α j).factorial * (γ j).factorial) := by ring
      _ = (γ j + (α j + β j)).choose (β j) * (β j).factorial * (γ j + α j).factorial := by
          rw [hfac3]
      _ = (γ j + (α j + β j)).factorial := hfac4
  have heq2 : (α j + β j).choose (α j) * (γ j + (α j + β j)).choose (α j + β j) *
      ((γ j).factorial * (α j).factorial * (β j).factorial) =
      (γ j + (α j + β j)).factorial := by
    calc (α j + β j).choose (α j) * (γ j + (α j + β j)).choose (α j + β j) *
          ((γ j).factorial * (α j).factorial * (β j).factorial)
        = (γ j + (α j + β j)).choose (α j + β j) *
          ((α j + β j).choose (α j) * (α j).factorial * (β j).factorial) * (γ j).factorial := by ring
      _ = (γ j + (α j + β j)).choose (α j + β j) * (α j + β j).factorial * (γ j).factorial := by
          rw [hfac2]
      _ = (γ j + (α j + β j)).factorial := hfac1
  exact Nat.eq_of_mul_eq_mul_right hpos (heq1.trans heq2.symm)

/-- Leibniz product rule for divided partial derivatives. -/
lemma divDeriv_mul {R : Type*} [CommRing R] {m : ℕ} (γ : Fin m →₀ ℕ)
    (P Q : MvPolynomial (Fin m) R) :
    divDeriv γ (P * Q) =
      ∑ ab ∈ HasAntidiagonal.antidiagonal γ, divDeriv ab.1 P * divDeriv ab.2 Q := by
  classical
  -- Prove by bilinearity on monomials!
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial v d =>
      rw [MvPolynomial.monomial_mul, divDeriv_monomial]
      have hterm : ∀ ab : (Fin m →₀ ℕ) × (Fin m →₀ ℕ),
          divDeriv ab.1 (MvPolynomial.monomial u c) * divDeriv ab.2 (MvPolynomial.monomial v d) =
          if ab.1 ≤ u ∧ ab.2 ≤ v then
            MvPolynomial.monomial ((u - ab.1) + (v - ab.2))
              (((∏ j : Fin m, (Nat.choose (u j) (ab.1 j) : R)) *
                (∏ j : Fin m, (Nat.choose (v j) (ab.2 j) : R))) * (c * d))
          else 0 := by
        intro ab
        rw [divDeriv_monomial, divDeriv_monomial]
        by_cases h1 : ab.1 ≤ u <;> by_cases h2 : ab.2 ≤ v
        · simp only [h1, h2, and_self, ↓reduceIte, MvPolynomial.monomial_mul]
          congr 1; ring
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [hterm]
      ext w
      rw [MvPolynomial.coeff_sum]
      by_cases hle : γ ≤ u + v
      · rw [if_pos hle, MvPolynomial.coeff_monomial]
        by_cases hw : u + v - γ = w
        · rw [if_pos hw]
          have hchoose : (∏ j : Fin m, (Nat.choose ((u + v) j) (γ j) : R)) =
              ∑ ab ∈ HasAntidiagonal.antidiagonal γ,
                (∏ j : Fin m, (Nat.choose (u j) (ab.1 j) : R)) *
                (∏ j : Fin m, (Nat.choose (v j) (ab.2 j) : R)) := by
            have h1 : (∏ j : Fin m, (Nat.choose ((u + v) j) (γ j) : R)) =
                ∏ j : Fin m, ∑ k ∈ HasAntidiagonal.antidiagonal (γ j),
                  (Nat.choose (u j) k.1 : R) * (Nat.choose (v j) k.2 : R) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              simp only [Finsupp.add_apply]
              rw [Nat.add_choose_eq]
              push_cast
              rfl
            rw [h1, Finset.prod_univ_sum]
            -- Biject `Fintype.piFinset (fun j => antidiagonal (γ j))` with `antidiagonal γ`!
            refine Finset.sum_bij
              (fun f _ => (Finsupp.equivFunOnFinite.symm (fun j => (f j).1),
                           Finsupp.equivFunOnFinite.symm (fun j => (f j).2)))
              ?_ ?_ ?_ ?_
            · intro f hf
              rw [HasAntidiagonal.mem_antidiagonal]
              ext j
              have hj := HasAntidiagonal.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hf j)
              simpa [Finsupp.equivFunOnFinite] using hj
            · intro f₁ _ f₂ _ hfeq
              funext j
              have h1' : (f₁ j).1 = (f₂ j).1 := by
                have := congrArg (fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => p.1 j) hfeq
                simpa [Finsupp.equivFunOnFinite] using this
              have h2' : (f₁ j).2 = (f₂ j).2 := by
                have := congrArg (fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => p.2 j) hfeq
                simpa [Finsupp.equivFunOnFinite] using this
              exact Prod.ext h1' h2'
            · intro ab hab
              have hab' := HasAntidiagonal.mem_antidiagonal.mp hab
              refine ⟨fun j => (ab.1 j, ab.2 j), ?_, ?_⟩
              · refine Fintype.mem_piFinset.mpr fun j => HasAntidiagonal.mem_antidiagonal.mpr ?_
                have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
                simpa using this
              · ext j <;> simp [Finsupp.equivFunOnFinite]
            · intro f _
              simp [Finset.prod_mul_distrib]
          rw [hchoose, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hab' := mem_antidiagonal.mp hab
          by_cases h12 : ab.1 ≤ u ∧ ab.2 ≤ v
          · rw [if_pos h12, MvPolynomial.coeff_monomial]
            have hsub : u - ab.1 + (v - ab.2) = w := by
              rw [← hw]
              ext j
              have h1 := h12.1 j
              have h2 := h12.2 j
              have h3 : ab.1 j + ab.2 j = γ j := by
                have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
                simpa using this
              simp only [Finsupp.add_apply, Finsupp.tsub_apply]
              omega
            rw [if_pos hsub]
          · rw [if_neg h12, MvPolynomial.coeff_zero]
            have hzero : (∏ j : Fin m, (Nat.choose (u j) (ab.1 j) : R)) *
                (∏ j : Fin m, (Nat.choose (v j) (ab.2 j) : R)) = 0 := by
              push Not at h12
              by_cases h1 : ab.1 ≤ u
              · have h2 := h12 h1
                obtain ⟨j, hj⟩ : ∃ j, v j < ab.2 j := by
                  by_contra hall
                  push Not at hall
                  exact h2 fun j => hall j
                have hprod : (∏ i : Fin m, (Nat.choose (v i) (ab.2 i) : R)) = 0 := by
                  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                  simp [Nat.choose_eq_zero_of_lt hj]
                rw [hprod, mul_zero]
              · obtain ⟨j, hj⟩ : ∃ j, u j < ab.1 j := by
                  by_contra hall
                  push Not at hall
                  exact h1 fun j => hall j
                have hprod : (∏ i : Fin m, (Nat.choose (u i) (ab.1 i) : R)) = 0 := by
                  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                  simp [Nat.choose_eq_zero_of_lt hj]
                rw [hprod, zero_mul]
            rw [hzero, zero_mul]
        · rw [if_neg hw]
          symm
          refine Finset.sum_eq_zero fun ab hab => ?_
          split_ifs with h12
          · rw [MvPolynomial.coeff_monomial, if_neg]
            intro heq
            apply hw
            rw [← heq]
            have hab' := mem_antidiagonal.mp hab
            ext j
            have h1 := h12.1 j
            have h2 := h12.2 j
            have h3 : ab.1 j + ab.2 j = γ j := by
              have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
              simpa using this
            simp only [Finsupp.add_apply, Finsupp.tsub_apply]
            omega
          · simp
      · rw [if_neg hle, MvPolynomial.coeff_zero]
        symm
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hnot : ¬ (ab.1 ≤ u ∧ ab.2 ≤ v) := by
          rintro ⟨h1, h2⟩
          apply hle
          have hab' := mem_antidiagonal.mp hab
          rw [← hab']
          exact add_le_add h1 h2
        rw [if_neg hnot, MvPolynomial.coeff_zero]
    | add Q₁ Q₂ ih₁ ih₂ =>
      simp only [mul_add, divDeriv_add, ih₁, ih₂, Finset.sum_add_distrib]
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [add_mul, divDeriv_add, ih₁, ih₂, Finset.sum_add_distrib]

/-- Connection to Mathlib's `MvPolynomial.pderiv`: `divDeriv (single j 1) P = pderiv j P`. -/
lemma divDeriv_single_one_eq_pderiv {R : Type*} [CommRing R] {m : ℕ} (j : Fin m)
    (P : MvPolynomial (Fin m) R) :
    divDeriv (Finsupp.single j 1) P = MvPolynomial.pderiv j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [divDeriv_monomial, MvPolynomial.pderiv_monomial]
    by_cases h : Finsupp.single j 1 ≤ u
    · have huj : 1 ≤ u j := by simpa using h j
      rw [if_pos h]
      have hprod : (∏ i : Fin m, (Nat.choose (u i) (Finsupp.single j 1 i) : R)) = (u j : R) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have herase : ∏ i ∈ Finset.univ.erase j,
            (Nat.choose (u i) (Finsupp.single j 1 i) : R) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [Finsupp.single_eq_of_ne hij]
        simp [herase]
      rw [hprod, mul_comm]
    · have huj : u j = 0 := by
        by_contra hne
        apply h
        intro i
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [Finsupp.single_eq_of_ne hij]
      rw [if_neg h, huj]
      simp
  | add P₁ P₂ ih₁ ih₂ =>
    rw [divDeriv_add, map_add, ih₁, ih₂]

/-- Exact multivariate Taylor formula via `divDeriv` (no calculus required!). -/
lemma eval_eq_taylor_divDeriv {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (d : Fin m → ℕ) (hP : DegLe P d) (x ξ : Fin m → R) :
    let Box := Fintype.piFinset fun j : Fin m => Finset.range (d j + 1)
    MvPolynomial.eval x P =
      ∑ α ∈ Box,
        MvPolynomial.eval ξ (divDeriv (Finsupp.equivFunOnFinite.symm α) P) *
          ∏ j : Fin m, (x j - ξ j) ^ (α j) := by
  classical
  intro Box
  -- Reduce by linearity to `P = ∑ β ∈ P.support, monomial β (coeff β P)`.
  have hPeq : P = ∑ β ∈ P.support, MvPolynomial.monomial β (MvPolynomial.coeff β P) :=
    P.as_sum
  conv_lhs => rw [hPeq]
  rw [map_sum]
  have hterm : ∀ β ∈ P.support,
      MvPolynomial.eval x (MvPolynomial.monomial β (MvPolynomial.coeff β P)) =
      ∑ α ∈ Box,
        MvPolynomial.eval ξ (divDeriv (Finsupp.equivFunOnFinite.symm α)
          (MvPolynomial.monomial β (MvPolynomial.coeff β P))) *
          ∏ j : Fin m, (x j - ξ j) ^ (α j) := by
    intro β hβ
    rw [MvPolynomial.eval_monomial]
    have hexp : (∏ j : Fin m, x j ^ β j) =
        ∏ j : Fin m, ∑ k ∈ Finset.range (d j + 1),
          if k ≤ β j then (Nat.choose (β j) k : R) * (x j - ξ j) ^ k * (ξ j) ^ (β j - k) else 0 := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hbd : β j ≤ d j := hP β hβ j
      have h1 : x j = (x j - ξ j) + ξ j := by ring
      conv_lhs => rw [h1, add_pow]
      have hsub : Finset.range (β j + 1) ⊆ Finset.range (d j + 1) :=
        Finset.range_mono (Nat.succ_le_succ hbd)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkle : k ≤ β j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_pos hkle]; ring
      · intro k _ hk
        have hgt : ¬ k ≤ β j := by
          intro hle; exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        rw [if_neg hgt]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hexp,
      Finset.prod_univ_sum (t := fun j => Finset.range (d j + 1)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [divDeriv_monomial]
    let αf : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm α
    by_cases hle : αf ≤ β
    · have hle' : ∀ j, α j ≤ β j := fun j => by simpa [αf] using hle j
      rw [if_pos hle, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hite : (∏ j : Fin m,
          if α j ≤ β j then (Nat.choose (β j) (α j) : R) * (x j - ξ j) ^ α j * ξ j ^ (β j - α j) else 0) =
          (∏ j : Fin m, (Nat.choose (β j) (α j) : R)) *
          (∏ j : Fin m, (x j - ξ j) ^ α j) *
          (∏ j : Fin m, ξ j ^ (β j - α j)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [if_pos (hle' j)]
      rw [hite]
      have hsub_eq : (∏ j : Fin m, ξ j ^ (β - αf) j) = ∏ j : Fin m, ξ j ^ (β j - α j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [αf]
      have hch_eq : (∏ j : Fin m, (Nat.choose (β j) (αf j) : R)) =
          ∏ j : Fin m, (Nat.choose (β j) (α j) : R) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [αf]
      rw [hsub_eq, hch_eq]
      ring
    · rw [if_neg hle, map_zero, zero_mul]
      obtain ⟨j, hj⟩ : ∃ j, ¬ α j ≤ β j := by
        by_contra hall
        push Not at hall
        exact hle fun j => by simpa [αf] using hall j
      have hz : (∏ i : Fin m,
          if α i ≤ β i then (Nat.choose (β i) (α i) : R) * (x i - ξ i) ^ α i * ξ i ^ (β i - α i) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [hz, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [hPeq]
  rw [divDeriv_sum, map_sum]

lemma degLe_divDeriv {R : Type*} [CommRing R] {m : ℕ} {P : MvPolynomial (Fin m) R}
    {d : Fin m → ℕ} (hP : DegLe P d) (α : Fin m →₀ ℕ) :
    DegLe (divDeriv α P) d := by
  intro γ hγ j
  rw [MvPolynomial.mem_support_iff, coeff_divDeriv] at hγ
  have hne : MvPolynomial.coeff (γ + α) P ≠ 0 := fun h => hγ (by simp [h])
  have hle := hP (γ + α) (MvPolynomial.mem_support_iff.mpr hne) j
  simp only [Finsupp.add_apply] at hle
  omega

lemma polyHeight_divDeriv_le {m : ℕ} {P : MvPolynomial (Fin m) ℤ} {d : Fin m → ℕ}
    (hP : DegLe P d) (α : Fin m →₀ ℕ) :
    polyHeight (divDeriv α P) ≤ (∏ j : Fin m, 2 ^ (d j)) * polyHeight P := by
  rw [polyHeight_le_iff]
  intro γ
  rw [coeff_divDeriv, Int.natAbs_mul]
  by_cases hmem : γ + α ∈ P.support
  · have hprod : (∏ j : Fin m, (Nat.choose ((γ + α) j) (α j) : ℤ)).natAbs ≤
        ∏ j : Fin m, 2 ^ (d j) := by
      have hcast : (∏ j : Fin m, (Nat.choose ((γ + α) j) (α j) : ℤ)).natAbs =
          ∏ j : Fin m, Nat.choose ((γ + α) j) (α j) := by
        rw [← Nat.cast_prod, Int.natAbs_natCast]
      rw [hcast]
      refine Finset.prod_le_prod' fun j _ => ?_
      have hle : (γ + α) j ≤ d j := hP (γ + α) hmem j
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) hle)
    exact Nat.mul_le_mul hprod (coeff_natAbs_le_polyHeight P (γ + α))
  · have h0 : MvPolynomial.coeff (γ + α) P = 0 := MvPolynomial.notMem_support_iff.mp hmem
    simp [h0]

-- ### 3. Weighted Vanishing Predicate `VanishesBelow`

/-- `P` has weighted index at least `θ` at `ξ` with respect to degree weights `d`:
every divided partial derivative `divDeriv α P` with `∑ j, α_j / d_j < θ` vanishes at `ξ`. -/
def VanishesBelow {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (ξ : Fin m → R) (d : Fin m → ℕ) (θ : ℝ) : Prop :=
  ∀ α : Fin m →₀ ℕ, (∑ j : Fin m, (α j : ℝ) / (d j : ℝ)) < θ →
    MvPolynomial.eval ξ (divDeriv α P) = 0

lemma vanishesBelow_of_le {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ₁ θ₂ : ℝ}
    (h : VanishesBelow P ξ d θ₂) (hle : θ₁ ≤ θ₂) : VanishesBelow P ξ d θ₁ :=
  fun α hα => h α (lt_of_lt_of_le hα hle)

lemma vanishesBelow_nonpos {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (ξ : Fin m → R) (d : Fin m → ℕ) {θ : ℝ} (hθ : θ ≤ 0) :
    VanishesBelow P ξ d θ := by
  intro α hα
  exfalso
  have h0 : (0 : ℝ) ≤ ∑ j : Fin m, (α j : ℝ) / (d j : ℝ) :=
    Finset.sum_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

lemma vanishesBelow_add {R : Type*} [CommRing R] {m : ℕ}
    {P Q : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ : ℝ}
    (hP : VanishesBelow P ξ d θ) (hQ : VanishesBelow Q ξ d θ) :
    VanishesBelow (P + Q) ξ d θ := by
  intro α hα
  rw [divDeriv_add, map_add, hP α hα, hQ α hα, add_zero]

lemma vanishesBelow_neg {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ : ℝ}
    (hP : VanishesBelow P ξ d θ) : VanishesBelow (-P) ξ d θ := by
  intro α hα
  rw [divDeriv_neg, map_neg, hP α hα, neg_zero]

lemma vanishesBelow_smul {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ : ℝ}
    (c : R) (hP : VanishesBelow P ξ d θ) : VanishesBelow (c • P) ξ d θ := by
  intro α hα
  rw [divDeriv_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hP α hα, mul_zero]

lemma vanishesBelow_sum {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) (ξ : Fin m → R) (d : Fin m → ℕ) (θ : ℝ)
    (hf : ∀ i ∈ s, VanishesBelow (f i) ξ d θ) : VanishesBelow (∑ i ∈ s, f i) ξ d θ := by
  intro α hα
  rw [divDeriv_sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi α hα

lemma vanishesBelow_mul {R : Type*} [CommRing R] {m : ℕ}
    {P Q : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ₁ θ₂ : ℝ}
    (hP : VanishesBelow P ξ d θ₁) (hQ : VanishesBelow Q ξ d θ₂) :
    VanishesBelow (P * Q) ξ d (θ₁ + θ₂) := by
  intro γ hγ
  rw [divDeriv_mul, map_sum]
  refine Finset.sum_eq_zero fun ab hab => ?_
  rw [map_mul]
  have hab' := mem_antidiagonal.mp hab
  have hsum : (∑ j : Fin m, (ab.1 j : ℝ) / (d j : ℝ)) +
      (∑ j : Fin m, (ab.2 j : ℝ) / (d j : ℝ)) =
      ∑ j : Fin m, (γ j : ℝ) / (d j : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ab.1 j + ab.2 j = γ j := by
      have := congrArg (fun f : Fin m →₀ ℕ => f j) hab'
      simpa using this
    rw [← add_div, ← Nat.cast_add, hj]
  by_cases h1 : (∑ j : Fin m, (ab.1 j : ℝ) / (d j : ℝ)) < θ₁
  · rw [hP ab.1 h1, zero_mul]
  · have h2 : (∑ j : Fin m, (ab.2 j : ℝ) / (d j : ℝ)) < θ₂ := by linarith
    rw [hQ ab.2 h2, mul_zero]

lemma vanishesBelow_prod {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) (ξ : Fin m → R) (d : Fin m → ℕ)
    (θ : ι → ℝ) (hf : ∀ i ∈ s, VanishesBelow (f i) ξ d (θ i)) :
    VanishesBelow (∏ i ∈ s, f i) ξ d (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact vanishesBelow_nonpos _ _ _ le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact vanishesBelow_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma vanishesBelow_divDeriv {R : Type*} [CommRing R] [CharZero R] [IsDomain R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ : ℝ}
    (hP : VanishesBelow P ξ d θ) (β : Fin m →₀ ℕ) :
    VanishesBelow (divDeriv β P) ξ d (θ - ∑ j : Fin m, (β j : ℝ) / (d j : ℝ)) := by
  intro α hα
  rw [divDeriv_divDeriv, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hsum : (∑ j : Fin m, ((α + β) j : ℝ) / (d j : ℝ)) < θ := by
    have heq : (∑ j : Fin m, ((α + β) j : ℝ) / (d j : ℝ)) =
        (∑ j : Fin m, (α j : ℝ) / (d j : ℝ)) + (∑ j : Fin m, (β j : ℝ) / (d j : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finsupp.add_apply, Nat.cast_add, add_div]
    linarith
  rw [hP (α + β) hsum, mul_zero]

lemma vanishesBelow_scale_weights {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {r : ℕ} (hr : 0 < r) {θ : ℝ} :
    VanishesBelow P ξ (fun j => r * d j) (θ / (r : ℝ)) ↔ VanishesBelow P ξ d θ := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsum : ∀ α : Fin m →₀ ℕ,
      (∑ j : Fin m, (α j : ℝ) / ((r * d j : ℕ) : ℝ)) =
        (∑ j : Fin m, (α j : ℝ) / (d j : ℝ)) / (r : ℝ) := by
    intro α
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [div_div, mul_comm]
  constructor <;> intro h α hα
  · apply h α
    rw [hsum]
    exact div_lt_div_of_pos_right hα hrR
  · apply h α
    rw [hsum] at hα
    exact (div_lt_div_iff_of_pos_right hrR).mp hα

/-- Any nonzero polynomial has some divided derivative not vanishing at `ξ` (by Taylor expansion). -/
lemma exists_eval_divDeriv_ne_zero {R : Type*} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin m) R} (hP : P ≠ 0) (ξ : Fin m → R) :
    ∃ α : Fin m →₀ ℕ, MvPolynomial.eval ξ (divDeriv α P) ≠ 0 := by
  classical
  -- Use `d j = sup of β j over support P`, then apply Taylor at `X`? Even simpler:
  -- Work by induction on total degree or use `P(X + ξ) ≠ 0` directly via `MvPolynomial.aeval`!
  -- Actually `eval_eq_taylor_divDeriv` over `MvPolynomial (Fin m) R` itself, with `x j = X j` and `ξ' j = C (ξ j)`!
  let d : Fin m → ℕ := fun j => P.support.sup fun β => β j
  have hdeg : DegLe P d := fun β hβ j => Finset.le_sup (f := fun γ : Fin m →₀ ℕ => γ j) hβ
  have hdegC : DegLe (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R)) P) d :=
    degLe_map (MvPolynomial.C (σ := Fin m) (R := R)) hdeg
  by_contra hall
  push Not at hall
  have hzero : MvPolynomial.eval MvPolynomial.X
      (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R)) P) = 0 := by
    rw [eval_eq_taylor_divDeriv _ d hdegC MvPolynomial.X (fun j => MvPolynomial.C (ξ j))]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [← divDeriv_map]
    have hev : MvPolynomial.eval (fun j => MvPolynomial.C (ξ j))
        (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R))
          (divDeriv (Finsupp.equivFunOnFinite.symm α) P)) =
        MvPolynomial.C (MvPolynomial.eval ξ (divDeriv (Finsupp.equivFunOnFinite.symm α) P)) := by
      rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
    rw [hev, hall, map_zero, zero_mul]
  have hid : MvPolynomial.eval MvPolynomial.X
      (MvPolynomial.map (MvPolynomial.C (σ := Fin m) (R := R)) P) = P := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact hP (hid.symm.trans hzero)

-- ### 1. Constant-ratio lemma (`pderiv_ratio_const`)

private lemma leadingCoeff_derivative_of_pos {K : Type*} [Field K] [CharZero K]
    {f : Polynomial K} (hf : 0 < f.natDegree) :
    f.derivative.natDegree = f.natDegree - 1 ∧
      f.derivative.leadingCoeff = (f.natDegree : K) * f.leadingCoeff := by
  have hcast : ((f.natDegree - 1 : ℕ) : K) + 1 = (f.natDegree : K) := by
    exact_mod_cast Nat.sub_add_cancel hf
  have hne : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have h1 : f.natDegree - 1 + 1 = f.natDegree := Nat.sub_add_cancel hf
    rw [h1]
    have hlc : f.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by
        rw [h0, Polynomial.natDegree_zero] at hf; omega
    have hdeg : (f.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Polynomial.leadingCoeff, hcast]
    exact mul_ne_zero hlc hdeg
  have hle : f.derivative.natDegree ≤ f.natDegree - 1 := Polynomial.natDegree_derivative_le _
  have hge : f.natDegree - 1 ≤ f.derivative.natDegree := Polynomial.le_natDegree_of_ne_zero hne
  have heq : f.derivative.natDegree = f.natDegree - 1 := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_derivative, Nat.sub_add_cancel hf, mul_comm,
    ← Polynomial.leadingCoeff, hcast]

/-- Univariate constant-ratio lemma over a field of characteristic zero. -/
lemma poly_derivative_ratio_const {K : Type*} [Field K] [CharZero K]
    (g Δ : Polynomial K) (hΔ : Δ ≠ 0)
    (h : Δ * g.derivative = g * Δ.derivative) :
    ∃ q : K, g = Polynomial.C q * Δ := by
  let q := g / Δ
  let r := g % Δ
  have hdiv : g = Δ * q + r := by
    have := EuclideanDomain.div_add_mod g Δ
    simpa [q, r] using this.symm
  have hr_deg : r.degree < Δ.degree := Polynomial.degree_mod_lt g hΔ
  have hdiff : Δ * (Δ * q.derivative + r.derivative) = r * Δ.derivative := by
    have h1 : g.derivative = Δ.derivative * q + Δ * q.derivative + r.derivative := by
      conv_lhs => rw [hdiv]
      rw [Polynomial.derivative_add, Polynomial.derivative_mul]
    rw [h1] at h
    conv_rhs at h => rw [hdiv]
    linear_combination h
  have hqd : q.derivative = 0 := by
    by_contra hqne
    have h1 : r.derivative.degree < (Δ * q.derivative).degree := by
      have hrl : r.derivative.degree ≤ r.degree := Polynomial.degree_derivative_le
      have hlt : r.derivative.degree < Δ.degree := lt_of_le_of_lt hrl hr_deg
      rw [Polynomial.degree_mul]
      have h0 : (0 : WithBot ℕ) ≤ q.derivative.degree :=
        Polynomial.zero_le_degree_iff.mpr hqne
      calc r.derivative.degree < Δ.degree := hlt
        _ = Δ.degree + 0 := (add_zero _).symm
        _ ≤ Δ.degree + q.derivative.degree := add_le_add_right h0 _
    have hdeg_lhs : (Δ * (Δ * q.derivative + r.derivative)).degree =
        Δ.degree + Δ.degree + q.derivative.degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_add_eq_left_of_degree_lt h1,
        Polynomial.degree_mul, add_assoc]
    have hdeg_rhs : (r * Δ.derivative).degree < Δ.degree + Δ.degree := by
      rcases eq_or_ne r 0 with hr0 | hrne
      · rw [hr0, zero_mul, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hΔ]
        exact WithBot.bot_lt_coe _
      · rcases eq_or_ne Δ.derivative 0 with hd0 | hdne
        · rw [hd0, mul_zero, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hΔ]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hrne,
            Polynomial.degree_eq_natDegree hdne, Polynomial.degree_eq_natDegree hΔ]
          have hrn : r.natDegree < Δ.natDegree := by
            rw [Polynomial.degree_eq_natDegree hrne, Polynomial.degree_eq_natDegree hΔ] at hr_deg
            exact WithBot.coe_lt_coe.mp hr_deg
          have hdn : Δ.derivative.natDegree ≤ Δ.natDegree :=
            (Polynomial.natDegree_derivative_le Δ).trans (Nat.sub_le _ _)
          have hlt : r.natDegree + Δ.derivative.natDegree < Δ.natDegree + Δ.natDegree := by omega
          exact_mod_cast hlt
    rw [hdiff] at hdeg_lhs
    have h0 : (0 : WithBot ℕ) ≤ q.derivative.degree :=
      Polynomial.zero_le_degree_iff.mpr hqne
    have hge : Δ.degree + Δ.degree ≤ (r * Δ.derivative).degree := by
      rw [hdeg_lhs]
      simpa [add_zero] using add_le_add_right h0 (Δ.degree + Δ.degree)
    exact not_lt_of_ge hge hdeg_rhs
  rw [hqd, mul_zero, zero_add] at hdiff
  have hr0 : r = 0 := by
    by_contra hrne
    have hnat : r.natDegree < Δ.natDegree := by
      rw [Polynomial.degree_eq_natDegree hrne, Polynomial.degree_eq_natDegree hΔ] at hr_deg
      exact WithBot.coe_lt_coe.mp hr_deg
    have hΔpos : 0 < Δ.natDegree := by omega
    by_cases hrpos : r.natDegree = 0
    · have hrd : r.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hrpos, Polynomial.derivative_C]
      rw [hrd, mul_zero] at hdiff
      have hΔd : Δ.derivative ≠ 0 := by
        intro h0
        have := Polynomial.derivative_eq_zero.mp h0
        omega
      exact (mul_ne_zero hrne hΔd) hdiff.symm
    · have hrpos' : 0 < r.natDegree := by omega
      have hlc1 : (Δ * r.derivative).leadingCoeff =
          Δ.leadingCoeff * ((r.natDegree : K) * r.leadingCoeff) := by
        rw [Polynomial.leadingCoeff_mul, (leadingCoeff_derivative_of_pos hrpos').2]
      have hlc2 : (r * Δ.derivative).leadingCoeff =
          r.leadingCoeff * ((Δ.natDegree : K) * Δ.leadingCoeff) := by
        rw [Polynomial.leadingCoeff_mul, (leadingCoeff_derivative_of_pos hΔpos).2]
      have hlceq := congrArg Polynomial.leadingCoeff hdiff
      rw [hlc1, hlc2] at hlceq
      have hne1 : Δ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hΔ
      have hne2 : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hrne
      have hdeg_eq : (r.natDegree : K) = (Δ.natDegree : K) := by
        have hsub : ((r.natDegree : K) - (Δ.natDegree : K)) * (Δ.leadingCoeff * r.leadingCoeff) = 0 := by
          linear_combination hlceq
        have h0 := (mul_eq_zero.mp hsub).resolve_right (mul_ne_zero hne1 hne2)
        exact sub_eq_zero.mp h0
      have hnat_eq : r.natDegree = Δ.natDegree := Nat.cast_injective hdeg_eq
      omega
  have hq_const : q = Polynomial.C (q.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hqd)
  refine ⟨q.coeff 0, ?_⟩
  conv_lhs => rw [hdiv, hr0, add_zero, hq_const, mul_comm]

/-- Multivariate constant-ratio lemma in `MvPolynomial (Fin m) ℚ`. -/
theorem pderiv_ratio_const : ∀ (m : ℕ) (g Δ : MvPolynomial (Fin m) ℚ),
    Δ ≠ 0 →
    (∀ j : Fin m, Δ * MvPolynomial.pderiv j g = g * MvPolynomial.pderiv j Δ) →
    ∃ q : ℚ, g = MvPolynomial.C q * Δ := by
  intro m
  induction m with
  | zero =>
    intro g Δ hΔ _
    have hg : g = MvPolynomial.C (MvPolynomial.coeff 0 g) := by
      ext β; have hβ : β = 0 := Subsingleton.elim β 0; subst hβ; simp
    have hΔc : Δ = MvPolynomial.C (MvPolynomial.coeff 0 Δ) := by
      ext β; have hβ : β = 0 := Subsingleton.elim β 0; subst hβ; simp
    have hcne : MvPolynomial.coeff 0 Δ ≠ 0 := by
      intro h0; apply hΔ; rw [hΔc, h0, map_zero]
    refine ⟨MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ, ?_⟩
    calc g = MvPolynomial.C (MvPolynomial.coeff 0 g) := hg
      _ = MvPolynomial.C (MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ * MvPolynomial.coeff 0 Δ) := by
          rw [div_mul_cancel₀ _ hcne]
      _ = MvPolynomial.C (MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ) *
            MvPolynomial.C (MvPolynomial.coeff 0 Δ) := map_mul MvPolynomial.C _ _
      _ = MvPolynomial.C (MvPolynomial.coeff 0 g / MvPolynomial.coeff 0 Δ) * Δ := by rw [← hΔc]
  | succ m ih =>
    intro g Δ hΔ hpderiv
    let e := MvPolynomial.finSuccEquiv ℚ m
    let K := FractionRing (MvPolynomial (Fin m) ℚ)
    let ι : MvPolynomial (Fin m) ℚ →+* K := algebraMap _ K
    have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
    let g₁ : Polynomial (MvPolynomial (Fin m) ℚ) := e g
    let Δ₁ : Polynomial (MvPolynomial (Fin m) ℚ) := e Δ
    have hΔ₁ : Δ₁ ≠ 0 := fun h => hΔ (e.injective (by simpa [Δ₁] using h))
    have hderiv0 : ∀ P : MvPolynomial (Fin (m + 1)) ℚ,
        (e P).derivative = e (MvPolynomial.pderiv 0 P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c =>
        simp [e, MvPolynomial.finSuccEquiv_apply]
      | add P₁ P₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.derivative_add, ih₁, ih₂, map_add, map_add]
      | mul_X P i ihP =>
        rw [map_mul, Polynomial.derivative_mul, ihP, Derivation.leibniz]
        simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.pderiv_X]
        refine Fin.cases ?_ ?_ i
        · simp [e, MvPolynomial.finSuccEquiv_X_zero]; ring
        · intro j
          have h0 : e (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) :=
            MvPolynomial.finSuccEquiv_X_succ
          rw [h0, Polynomial.derivative_C]
          simp [Fin.succ_ne_zero]; ring
    have h1 : Δ₁ * g₁.derivative = g₁ * Δ₁.derivative := by
      rw [hderiv0 g, hderiv0 Δ, ← map_mul, ← map_mul]
      exact congrArg e (hpderiv 0)
    have h1K : Δ₁.map ι * (g₁.map ι).derivative = g₁.map ι * (Δ₁.map ι).derivative := by
      rw [Polynomial.derivative_map, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul, h1]
    have hΔK : Δ₁.map ι ≠ 0 := by
      intro h0
      apply hΔ₁
      exact Polynomial.map_injective ι hι_inj (by simpa using h0)
    obtain ⟨qK, hqK⟩ := poly_derivative_ratio_const (g₁.map ι) (Δ₁.map ι) hΔK h1K
    obtain ⟨⟨a, ⟨b, hbmem⟩⟩, hqab⟩ :=
      IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) qK
    have hb : b ≠ 0 := nonZeroDivisors.ne_zero hbmem
    have hbg_K : (Polynomial.C b * g₁).map ι = (Polynomial.C a * Δ₁).map ι := by
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hqK,
        ← mul_assoc, ← Polynomial.C_mul]
      have hcomm : ι b * qK = ι a := by simpa [ι, mul_comm] using hqab
      rw [hcomm]
    have hbg1 : Polynomial.C b * g₁ = Polynomial.C a * Δ₁ :=
      Polynomial.map_injective ι hι_inj hbg_K
    let a' : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.rename Fin.succ a
    let b' : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.rename Fin.succ b
    have heC : ∀ u : MvPolynomial (Fin m) ℚ, e (MvPolynomial.rename Fin.succ u) = Polynomial.C u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C c =>
        simp [e, MvPolynomial.finSuccEquiv_apply]
      | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
      | mul_X u j ihu =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, ihu]
        have hX : e (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) :=
          MvPolynomial.finSuccEquiv_X_succ
        rw [hX, ← Polynomial.C_mul]
    have hbg : b' * g = a' * Δ := by
      apply e.injective
      rw [map_mul, map_mul, heC b, heC a]
      exact hbg1
    have hba_pderiv : ∀ j : Fin m, b * MvPolynomial.pderiv j a = a * MvPolynomial.pderiv j b := by
      intro j
      have hp_ren : ∀ u : MvPolynomial (Fin m) ℚ,
          MvPolynomial.pderiv j.succ (MvPolynomial.rename Fin.succ u) =
            MvPolynomial.rename Fin.succ (MvPolynomial.pderiv j u) := by
        intro u
        induction u using MvPolynomial.induction_on with
        | C c => simp
        | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X u i ihu =>
          rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, Derivation.leibniz]
          simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_X, ihu]
          by_cases hij : i = j
          · subst hij; simp
          · have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective m h)
            simp [hij, hij']
      have hd := congrArg (MvPolynomial.pderiv j.succ) hbg
      rw [Derivation.leibniz, Derivation.leibniz] at hd
      simp only [smul_eq_mul] at hd
      have hmul : (b' * MvPolynomial.pderiv j.succ a' - a' * MvPolynomial.pderiv j.succ b') * (Δ * Δ) = 0 := by
        have hstep := hpderiv j.succ
        linear_combination b' * Δ * (-hd) + b' * b' * hstep +
          (b' * MvPolynomial.pderiv j.succ Δ + Δ * MvPolynomial.pderiv j.succ b') * hbg
      have hΔ2 : Δ * Δ ≠ 0 := mul_ne_zero hΔ hΔ
      have h0' : b' * MvPolynomial.pderiv j.succ a' = a' * MvPolynomial.pderiv j.succ b' :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hΔ2)
      rw [hp_ren a, hp_ren b, ← map_mul, ← map_mul] at h0'
      exact MvPolynomial.rename_injective _ (Fin.succ_injective m) h0'
    obtain ⟨q, hq⟩ := ih a b hb hba_pderiv
    refine ⟨q, ?_⟩
    have ha' : a' = MvPolynomial.C q * b' := by
      dsimp only [a', b']
      rw [hq, map_mul, MvPolynomial.rename_C]
    have hb' : b' ≠ 0 := by
      intro h0
      exact hb (MvPolynomial.rename_injective _ (Fin.succ_injective m) (by simpa [b'] using h0))
    rw [ha'] at hbg
    have hmul' : b' * (g - MvPolynomial.C q * Δ) = 0 := by linear_combination hbg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_left hb')

-- ### 2. Zero-error arithmetic sum lemma for Roth's Lemma

lemma sum_max_sub_div_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d + 1) :
    (r : ℝ) * (θ ^ 2 / 2) ≤ ∑ t : Fin r, max 0 (θ - (t.val : ℝ) / (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsum_range : ∑ t : Fin r, max 0 (θ - (t.val : ℝ) / (d : ℝ)) =
      ∑ t ∈ Finset.range r, max 0 (θ - (t : ℝ) / (d : ℝ)) :=
    Fin.sum_univ_eq_sum_range (fun t : ℕ => max 0 (θ - (t : ℝ) / (d : ℝ))) r
  rw [hsum_range]
  by_cases hcase : ((r - 1 : ℕ) : ℝ) ≤ θ * (d : ℝ)
  · have hsum_eq : ∑ t ∈ Finset.range r, max 0 (θ - (t : ℝ) / (d : ℝ)) =
        ∑ t ∈ Finset.range r, (θ - (t : ℝ) / (d : ℝ)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htr : t ≤ r - 1 := by
        have := Finset.mem_range.mp ht; omega
      have hle : (t : ℝ) ≤ θ * (d : ℝ) := (Nat.cast_le.mpr htr).trans hcase
      have hge : 0 ≤ θ - (t : ℝ) / (d : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hdR]; exact hle
      exact max_eq_right hge
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div]
    have htri : (∑ t ∈ Finset.range r, (t : ℝ)) = (r : ℝ) * ((r - 1 : ℕ) : ℝ) / 2 := by
      have h2 : 2 * (∑ t ∈ Finset.range r, t) = r * (r - 1) := by
        rw [Finset.sum_range_id, Nat.mul_div_cancel']
        exact Nat.even_mul_pred_self r |>.two_dvd
      have h2R : (2 : ℝ) * (∑ t ∈ Finset.range r, (t : ℝ)) = (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by
        have hcast := congrArg (Nat.cast (R := ℝ)) h2
        simpa [Nat.cast_mul, Nat.cast_sum] using hcast
      linarith
    rw [htri]
    have h1 : (r : ℝ) * ((r - 1 : ℕ) : ℝ) / 2 / (d : ℝ) ≤ (r : ℝ) * θ / 2 := by
      rw [div_le_iff₀ hdR]
      have hmul := mul_le_mul_of_nonneg_left hcase (Nat.cast_nonneg r)
      linarith
    have h2 : (r : ℝ) * (θ ^ 2 / 2) ≤ (r : ℝ) * (θ / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
      nlinarith
    linarith
  · push Not at hcase
    let k := ⌊θ * (d : ℝ)⌋₊
    have hk_le : (k : ℝ) ≤ θ * (d : ℝ) := Nat.floor_le (mul_nonneg hθ0 hdR.le)
    have hlt_succ : θ * (d : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt_r : k + 1 ≤ r := by
      have hlt : (k : ℝ) < ((r - 1 : ℕ) : ℝ) := lt_of_le_of_lt hk_le hcase
      have hltN : k < r - 1 := Nat.cast_lt.mp hlt
      omega
    have hsub : ∑ t ∈ Finset.range (k + 1), (θ - (t : ℝ) / (d : ℝ)) ≤
        ∑ t ∈ Finset.range r, max 0 (θ - (t : ℝ) / (d : ℝ)) := by
      calc ∑ t ∈ Finset.range (k + 1), (θ - (t : ℝ) / (d : ℝ))
          ≤ ∑ t ∈ Finset.range (k + 1), max 0 (θ - (t : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum fun t _ => le_max_right _ _
        _ ≤ ∑ t ∈ Finset.range r, max 0 (θ - (t : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_lt_r)
              fun _ _ _ => le_max_left _ _
    have heval : ∑ t ∈ Finset.range (k + 1), (θ - (t : ℝ) / (d : ℝ)) =
        ((k + 1 : ℕ) : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2 / (d : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div]
      congr 1
      have h2 : 2 * (∑ t ∈ Finset.range (k + 1), t) = (k + 1) * k := by
        rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_div_cancel']
        exact Nat.even_mul_pred_self (k + 1) |>.two_dvd
      have h2R : (2 : ℝ) * (∑ t ∈ Finset.range (k + 1), (t : ℝ)) =
          ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
        have hcast := congrArg (Nat.cast (R := ℝ)) h2
        simpa [Nat.cast_mul, Nat.cast_sum] using hcast
      have hsum_eq : (∑ t ∈ Finset.range (k + 1), (t : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2 := by
        linarith
      rw [hsum_eq]
    have halg : (θ ^ 2 * (d : ℝ) + θ) / 2 ≤
        ((k + 1 : ℕ) : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2 / (d : ℝ) := by
      rw [← mul_le_mul_iff_left₀ hdR]
      have hlhs : (θ ^ 2 * (d : ℝ) + θ) / 2 * (d : ℝ) = ((θ * (d : ℝ)) ^ 2 + θ * (d : ℝ)) / 2 := by
        ring
      have hrhs : (((k + 1 : ℕ) : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2 / (d : ℝ)) * (d : ℝ) =
          ((k : ℝ) + 1) * (θ * (d : ℝ)) - ((k : ℝ) + 1) * (k : ℝ) / 2 := by
        push_cast
        field_simp [hdR.ne']
      rw [hlhs, hrhs]
      nlinarith
    have hfinal : (r : ℝ) * (θ ^ 2 / 2) ≤ (θ ^ 2 * (d : ℝ) + θ) / 2 := by
      have hrdR : (r : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hrd
      have hθsq : θ ^ 2 ≤ θ := by nlinarith
      nlinarith
    exact hfinal.trans (halg.trans (heval ▸ hsub))

-- ### 3. Base case `m = 1`: linear power divisibility over `ℤ[X]`

lemma isPrimitive_linear {p : ℤ} {q : ℕ} (hcop : IsCoprime p (q : ℤ)) :
    (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p).IsPrimitive := by
  intro r hr
  obtain ⟨g, hg⟩ := hr
  have h0 : r ∣ -p := by
    have hc := congrArg (fun f => f.coeff 0) hg
    simp at hc
    exact ⟨g.coeff 0, hc⟩
  have h0' : r ∣ p := dvd_neg.mp h0
  have h1 : r ∣ (q : ℤ) := by
    have hc := congrArg (fun f => f.coeff 1) hg
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero] at hc
    exact ⟨g.coeff 1, hc⟩
  obtain ⟨u, v, huv⟩ := hcop
  have hdvd1 : r ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right h0' u) (dvd_mul_of_dvd_right h1 v)
  exact isUnit_of_dvd_one hdvd1

private lemma isPrimitive_pow {f : Polynomial ℤ} (hf : f.IsPrimitive) (k : ℕ) :
    (f ^ k).IsPrimitive := by
  induction k with
  | zero => simp [Polynomial.isPrimitive_one]
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hf

lemma linear_pow_dvd_int_poly {P : Polynomial ℤ} {p : ℤ} {q k : ℕ}
    (hq : 0 < q) (hcop : IsCoprime p (q : ℤ))
    (hdivQ : (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k ∣ P.map (Int.castRingHom ℚ)) :
    (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ k ∣ P := by
  have hprim : ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ k).IsPrimitive :=
    isPrimitive_pow (isPrimitive_linear hcop) k
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ)]
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmap : ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ k).map (Int.castRingHom ℚ) =
      Polynomial.C ((q : ℚ) ^ k) * (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k := by
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_X]
    have hlin : Polynomial.C ((Int.castRingHom ℚ) (q : ℤ)) * Polynomial.X -
        Polynomial.C ((Int.castRingHom ℚ) p) =
        Polynomial.C (q : ℚ) * (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) := by
      rw [mul_sub, ← Polynomial.C_mul]
      have hqp : (q : ℚ) * ((p : ℚ) / (q : ℚ)) = (p : ℚ) := mul_div_cancel₀ _ hq0
      rw [hqp]
      simp
    rw [hlin, mul_pow, Polynomial.C_pow]
  change ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ k).map (Int.castRingHom ℚ) ∣
    P.map (Int.castRingHom ℚ)
  rw [hmap]
  obtain ⟨Q, hQ⟩ := hdivQ
  refine ⟨Polynomial.C (((q : ℚ) ^ k)⁻¹) * Q, ?_⟩
  rw [hQ]
  have hqk : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k hq0
  calc (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k * Q
      = Polynomial.C ((q : ℚ) ^ k) * Polynomial.C (((q : ℚ) ^ k)⁻¹) *
          ((Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k * Q) := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hqk, map_one, one_mul]
    _ = Polynomial.C ((q : ℚ) ^ k) * (Polynomial.X - Polynomial.C ((p : ℚ) / (q : ℚ))) ^ k *
          (Polynomial.C (((q : ℚ) ^ k)⁻¹) * Q) := by ring

-- ### 4. Generalized Wronskian Lemma (arbitrary `m`) and 1D Wronskian

lemma pderiv_divDeriv_eq {m : ℕ} (k : Fin m) (α : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) ℚ) :
    MvPolynomial.pderiv k (divDeriv α P) =
      ((α k + 1 : ℕ) : ℚ) • divDeriv (α + Finsupp.single k 1) P := by
  let ek : Fin m →₀ ℕ := Finsupp.single k 1
  change MvPolynomial.pderiv k (divDeriv α P) = ((α k + 1 : ℕ) : ℚ) • divDeriv (α + ek) P
  rw [← divDeriv_single_one_eq_pderiv, divDeriv_divDeriv, add_comm ek α]
  congr 1
  have hprod : (∏ j : Fin m, (Nat.choose ((α + ek) j) (ek j) : ℚ)) =
      (Nat.choose ((α + ek) k) (ek k) : ℚ) := by
    refine Finset.prod_eq_single k (fun j _ hjk => ?_) (fun h => absurd (Finset.mem_univ k) h)
    have h0 : ek j = 0 := by simp [ek, Ne.symm hjk]
    simp [h0]
  rw [hprod]
  simp [ek, Finsupp.single_eq_same, Nat.choose_one_right]

/-- Generalized Wronskian Lemma over `MvPolynomial (Fin m) ℚ`:
for any `r` `ℚ`-linearly independent polynomials `f : Fin r → MvPolynomial (Fin m) ℚ`,
there exist multi-indices `α : Fin r → (Fin m →₀ ℕ)` of total order `∑ j, α s j ≤ s.val`
whose generalized Wronskian determinant `det (divDeriv (α s) (f t))` is nonzero. -/
theorem exists_generalized_wronskian_ne_zero {m : ℕ} :
    ∀ (r : ℕ) (f : Fin r → MvPolynomial (Fin m) ℚ),
      LinearIndependent ℚ f →
      ∃ α : Fin r → (Fin m →₀ ℕ),
        (∀ s : Fin r, (∑ j : Fin m, α s j) ≤ s.val) ∧
        (Matrix.of fun s t : Fin r => divDeriv (α s) (f t)).det ≠ 0 := by
  intro r
  induction r with
  | zero =>
    intro f _
    refine ⟨Fin.elim0, fun s => Fin.elim0 s, ?_⟩
    simp
  | succ r ih =>
    intro f hf
    let f' : Fin r → MvPolynomial (Fin m) ℚ := fun t => f t.castSucc
    have hf' : LinearIndependent ℚ f' := hf.comp Fin.castSucc (Fin.castSucc_injective r)
    obtain ⟨α', hα'ord, hΔ⟩ := ih f' hf'
    let B : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) ℚ) :=
      Matrix.of fun s t => divDeriv (α' s) (f' t)
    let Δ : MvPolynomial (Fin m) ℚ := B.det
    have hΔne : Δ ≠ 0 := hΔ
    let M : (Fin m →₀ ℕ) → Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin m) ℚ) :=
      fun β => Matrix.of fun s t =>
        Fin.lastCases (divDeriv β (f t)) (fun s' => divDeriv (α' s') (f t)) s
    let minor : Fin (r + 1) → MvPolynomial (Fin m) ℚ := fun j =>
      (-1 : MvPolynomial (Fin m) ℚ) ^ (r + j.val) *
        (Matrix.of fun s t : Fin r => divDeriv (α' s) (f (j.succAbove t))).det
    have hdet_exp : ∀ β : Fin m →₀ ℕ,
        (M β).det = ∑ j : Fin (r + 1), minor j * divDeriv β (f j) := by
      intro β
      rw [Matrix.det_succ_row (M β) (Fin.last r)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrow : M β (Fin.last r) j = divDeriv β (f j) := by simp [M]
      have hsub : (M β).submatrix (Fin.last r).succAbove j.succAbove =
          Matrix.of fun s t : Fin r => divDeriv (α' s) (f (j.succAbove t)) := by
        ext s t
        simp [M, Fin.succAbove_last]
      rw [hrow, hsub]
      simp only [minor, Fin.val_last]
      ring
    have hminor_last : minor (Fin.last r) = Δ := by
      simp only [minor, Fin.val_last]
      have hsign : (-1 : MvPolynomial (Fin m) ℚ) ^ (r + r) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      have hmat : (Matrix.of fun s t : Fin r => divDeriv (α' s) (f ((Fin.last r).succAbove t))) = B := by
        ext s t
        simp [B, f', Fin.succAbove_last]
      rw [hsign, one_mul, hmat]
    by_contra hall
    push Not at hall
    have hzero_le : ∀ β : Fin m →₀ ℕ, (∑ j : Fin m, β j) ≤ r → (M β).det = 0 := by
      intro β hβ
      let α : Fin (r + 1) → (Fin m →₀ ℕ) := Fin.lastCases β α'
      have hord : ∀ s : Fin (r + 1), (∑ j : Fin m, α s j) ≤ s.val := by
        intro s
        refine Fin.lastCases ?_ ?_ s
        · simpa [α] using hβ
        · intro s'
          simpa [α] using hα'ord s'
      have hM : (Matrix.of fun s t : Fin (r + 1) => divDeriv (α s) (f t)) = M β := by
        ext s t
        refine Fin.lastCases ?_ ?_ s <;> simp [M, α]
      rw [← hM]
      exact hall α hord
    have hrow_zero : ∀ s : Fin r, ∑ j : Fin (r + 1), minor j * divDeriv (α' s) (f j) = 0 := by
      intro s
      rw [← hdet_exp (α' s)]
      refine Matrix.det_zero_of_row_eq (i := Fin.last r) (j := s.castSucc) (Fin.castSucc_ne_last s).symm ?_
      ext t
      simp [M]
    have hratio : ∀ (t : Fin r) (k : Fin m),
        Δ * MvPolynomial.pderiv k (minor t.castSucc) = minor t.castSucc * MvPolynomial.pderiv k Δ := by
      intro t k
      have hderiv_row : ∀ s : Fin r,
          ∑ j : Fin (r + 1), MvPolynomial.pderiv k (minor j) * divDeriv (α' s) (f j) = 0 := by
        intro s
        have h0 := congrArg (MvPolynomial.pderiv k) (hrow_zero s)
        rw [map_zero, map_sum] at h0
        have hleib : ∑ j : Fin (r + 1), MvPolynomial.pderiv k (minor j * divDeriv (α' s) (f j)) =
            (∑ j : Fin (r + 1), MvPolynomial.pderiv k (minor j) * divDeriv (α' s) (f j)) +
            (∑ j : Fin (r + 1), minor j * MvPolynomial.pderiv k (divDeriv (α' s) (f j))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Derivation.leibniz]
          simp only [smul_eq_mul]
          ring
        rw [hleib] at h0
        have hsec : ∑ j : Fin (r + 1), minor j * MvPolynomial.pderiv k (divDeriv (α' s) (f j)) = 0 := by
          have hfac : ∑ j : Fin (r + 1), minor j * MvPolynomial.pderiv k (divDeriv (α' s) (f j)) =
              MvPolynomial.C ((α' s k + 1 : ℕ) : ℚ) *
                ∑ j : Fin (r + 1), minor j * divDeriv (α' s + Finsupp.single k 1) (f j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pderiv_divDeriv_eq, MvPolynomial.smul_eq_C_mul]
            ring
          rw [hfac, ← hdet_exp (α' s + Finsupp.single k 1)]
          let ek : Fin m →₀ ℕ := Finsupp.single k 1
          have hord1 : (∑ j : Fin m, (α' s + ek) j) ≤ r := by
            have hsum_add : (∑ j : Fin m, (α' s + ek) j) = (∑ j : Fin m, α' s j) + 1 := by
              have h1 : (∑ j : Fin m, ek j) = 1 := by
                rw [Finset.sum_eq_single k (fun j _ hjk => by simp [ek, Ne.symm hjk])
                  (fun h => absurd (Finset.mem_univ k) h)]
                simp [ek]
              rw [← h1, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => rfl
            have hs := hα'ord s
            have hsr : s.val < r := s.isLt
            omega
          rw [hzero_le _ hord1, mul_zero]
        rw [hsec, add_zero] at h0
        exact h0
      let v : Fin r → MvPolynomial (Fin m) ℚ := fun i =>
        Δ * MvPolynomial.pderiv k (minor i.castSucc) - minor i.castSucc * MvPolynomial.pderiv k Δ
      have hBv : B.mulVec v = 0 := by
        ext s
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B, Matrix.of_apply, f', v]
        have h1 := hrow_zero s
        have h2 := hderiv_row s
        rw [Fin.sum_univ_castSucc, hminor_last] at h1
        rw [Fin.sum_univ_castSucc, hminor_last] at h2
        have hlhs : ∑ i : Fin r, divDeriv (α' s) (f i.castSucc) *
              (Δ * MvPolynomial.pderiv k (minor i.castSucc) -
                minor i.castSucc * MvPolynomial.pderiv k Δ) =
            Δ * (∑ i : Fin r, MvPolynomial.pderiv k (minor i.castSucc) * divDeriv (α' s) (f i.castSucc)) -
            (MvPolynomial.pderiv k Δ) *
              (∑ i : Fin r, minor i.castSucc * divDeriv (α' s) (f i.castSucc)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hlhs]
        have h1' : ∑ i : Fin r, minor i.castSucc * divDeriv (α' s) (f i.castSucc) =
            -(Δ * divDeriv (α' s) (f (Fin.last r))) := eq_neg_of_add_eq_zero_left h1
        have h2' : ∑ i : Fin r, MvPolynomial.pderiv k (minor i.castSucc) * divDeriv (α' s) (f i.castSucc) =
            -(MvPolynomial.pderiv k Δ * divDeriv (α' s) (f (Fin.last r))) :=
          eq_neg_of_add_eq_zero_left h2
        rw [h1', h2']
        ring
      have hΔv : Δ • v = 0 := by
        have h1 := congrArg B.adjugate.mulVec hBv
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        exact h1
      have hvt : Δ * v t = 0 := by
        have := congrFun hΔv t
        simpa [smul_eq_mul] using this
      exact sub_eq_zero.mp ((mul_eq_zero.mp hvt).resolve_left hΔne)
    have hconst : ∀ t : Fin r, ∃ q : ℚ, minor t.castSucc = MvPolynomial.C q * Δ :=
      fun t => pderiv_ratio_const m (minor t.castSucc) Δ hΔne (hratio t)
    choose q hq using hconst
    have h0det : (M 0).det = 0 := hzero_le 0 (by simp)
    rw [hdet_exp 0, Fin.sum_univ_castSucc, hminor_last] at h0det
    let cvec : Fin (r + 1) → ℚ := Fin.lastCases (1 : ℚ) q
    have hsum_zero : ∑ j : Fin (r + 1), cvec j • f j = 0 := by
      have hΔmul : Δ * (∑ j : Fin (r + 1), cvec j • f j) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [cvec, Fin.lastCases_castSucc, Fin.lastCases_last, one_smul]
        rw [mul_add, Finset.mul_sum]
        have hterm : ∑ i : Fin r, Δ * (q i • f i.castSucc) =
            ∑ i : Fin r, minor i.castSucc * divDeriv 0 (f i.castSucc) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hq i, divDeriv_zero, MvPolynomial.smul_eq_C_mul]
          ring
        rw [hterm, ← divDeriv_zero (f (Fin.last r))]
        exact h0det
      exact (mul_eq_zero.mp hΔmul).resolve_left hΔne
    have h1eq0 : cvec (Fin.last r) = 0 :=
      Fintype.linearIndependent_iff.mp hf cvec hsum_zero (Fin.last r)
    simp [cvec] at h1eq0

/-- 1D Wronskian corollary: for `r` linearly independent univariate polynomials in `MvPolynomial (Fin 1) ℚ`,
the standard Wronskian `det (divDeriv (single 0 s) (g t))` is nonzero. -/
theorem wronskian_one_ne_zero {r : ℕ} (g : Fin r → MvPolynomial (Fin 1) ℚ)
    (hg : LinearIndependent ℚ g) :
    (Matrix.of fun s t : Fin r => divDeriv (Finsupp.single 0 s.val) (g t)).det ≠ 0 := by
  obtain ⟨α, hαord, hdet⟩ := exists_generalized_wronskian_ne_zero r g hg
  have hlt : ∀ s : Fin r, α s 0 < r := by
    intro s
    have h1 := hαord s
    simp only [Fin.sum_univ_one] at h1
    omega
  let φ : Fin r → Fin r := fun s => ⟨α s 0, hlt s⟩
  have hα_eq : ∀ s : Fin r, α s = Finsupp.single 0 (φ s).val := by
    intro s
    refine Finsupp.ext fun j => ?_
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp [φ]
  have hinj : Function.Injective φ := by
    intro s₁ s₂ hφ
    by_contra hne
    apply hdet
    refine Matrix.det_zero_of_row_eq hne ?_
    ext t
    simp only [Matrix.of_apply]
    rw [hα_eq s₁, hα_eq s₂, hφ]
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)
  have hsub : (Matrix.of fun s t : Fin r => divDeriv (α s) (g t)) =
      (Matrix.of fun s t : Fin r => divDeriv (Finsupp.single 0 s.val) (g t)).submatrix σ id := by
    ext s t
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    rw [hα_eq s]
    rfl
  rw [hsub, Matrix.det_permute] at hdet
  intro h0
  rw [h0, mul_zero] at hdet
  exact hdet rfl

-- ### 5. Variable Splitting, Outer Product, and Primitive Integer Factorization

noncomputable def embLeft {R : Type*} [CommRing R] {m : ℕ} :
    MvPolynomial (Fin m) R →+* MvPolynomial (Fin (m + 1)) R :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

noncomputable def embRight {R : Type*} [CommRing R] {m : ℕ} :
    MvPolynomial (Fin 1) R →+* MvPolynomial (Fin (m + 1)) R :=
  (MvPolynomial.rename (fun _ : Fin 1 => Fin.last m)).toRingHom

noncomputable def splitLeft {m : ℕ} (γ : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : Fin m => γ j.castSucc)

noncomputable def splitRight {m : ℕ} (γ : Fin (m + 1) →₀ ℕ) : Fin 1 →₀ ℕ :=
  Finsupp.single 0 (γ (Fin.last m))

noncomputable def joinIdx {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) : Fin (m + 1) →₀ ℕ :=
  Finsupp.mapDomain Fin.castSucc α + Finsupp.single (Fin.last m) (β 0)

@[simp] lemma joinIdx_castSucc {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) (j : Fin m) :
    joinIdx α β j.castSucc = α j := by
  simp only [joinIdx, Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective m),
    Finsupp.single_apply, if_neg (Fin.castSucc_ne_last j).symm, add_zero]

@[simp] lemma joinIdx_last {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    joinIdx α β (Fin.last m) = β 0 := by
  simp only [joinIdx, Finsupp.add_apply, Finsupp.single_eq_same]
  have h0 : Finsupp.mapDomain Fin.castSucc α (Fin.last m) = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj
  rw [h0, zero_add]

lemma joinIdx_split {m : ℕ} (γ : Fin (m + 1) →₀ ℕ) :
    joinIdx (splitLeft γ) (splitRight γ) = γ := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [splitRight]
  · intro i
    simp [splitLeft]

lemma splitLeft_joinIdx {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    splitLeft (joinIdx α β) = α := by
  ext j; simp [splitLeft]

lemma splitRight_joinIdx {m : ℕ} (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    splitRight (joinIdx α β) = β := by
  refine Finsupp.ext fun j => ?_
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  simp [splitRight]

lemma joinIdx_add {m : ℕ} (α₁ α₂ : Fin m →₀ ℕ) (β₁ β₂ : Fin 1 →₀ ℕ) :
    joinIdx (α₁ + α₂) (β₁ + β₂) = joinIdx α₁ β₁ + joinIdx α₂ β₂ := by
  ext j
  refine Fin.lastCases ?_ ?_ j <;> simp

lemma embLeft_monomial {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ) (c : R) :
    embLeft (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (Finsupp.mapDomain Fin.castSucc α) c := by
  simp [embLeft, AlgHom.toRingHom_eq_coe, MvPolynomial.rename_monomial]

lemma embRight_monomial {R : Type*} [CommRing R] {m : ℕ} (β : Fin 1 →₀ ℕ) (c : R) :
    embRight (m := m) (MvPolynomial.monomial β c) =
      MvPolynomial.monomial (Finsupp.single (Fin.last m) (β 0)) c := by
  simp only [embRight, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_monomial]
  congr 1
  have hβ : β = Finsupp.single 0 (β 0) := by
    refine Finsupp.ext fun i => ?_
    have hi : i = 0 := Fin.eq_zero i; subst hi; simp
  conv_lhs => rw [hβ, Finsupp.mapDomain_single]

/-- Exact outer-product coefficient identity for `embLeft U * embRight V`. -/
lemma coeff_joinIdx_embLeft_mul_embRight {R : Type*} [CommRing R] {m : ℕ}
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R)
    (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    MvPolynomial.coeff (joinIdx α β) (embLeft U * embRight V) =
      MvPolynomial.coeff α U * MvPolynomial.coeff β V := by
  induction U using MvPolynomial.induction_on' with
  | monomial u c₁ =>
    induction V using MvPolynomial.induction_on' with
    | monomial v c₂ =>
      rw [embLeft_monomial, embRight_monomial, MvPolynomial.monomial_mul]
      change MvPolynomial.coeff (joinIdx α β) (MvPolynomial.monomial (joinIdx u v) (c₁ * c₂)) =
        MvPolynomial.coeff α (MvPolynomial.monomial u c₁) *
          MvPolynomial.coeff β (MvPolynomial.monomial v c₂)
      simp only [MvPolynomial.coeff_monomial]
      by_cases h1 : u = α
      · subst h1
        by_cases h2 : v = β
        · subst h2; simp
        · have hne : joinIdx u v ≠ joinIdx u β := fun h => h2 (by
            have := congrArg splitRight h
            simpa [splitRight_joinIdx] using this)
          simp [h2, hne]
      · have hne : joinIdx u v ≠ joinIdx α β := fun h => h1 (by
          have := congrArg splitLeft h
          simpa [splitLeft_joinIdx] using this)
        simp [h1, hne]
    | add V₁ V₂ ih₁ ih₂ =>
      rw [map_add, mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, mul_add, ih₁, ih₂]
  | add U₁ U₂ ih₁ ih₂ =>
    rw [map_add, add_mul, MvPolynomial.coeff_add, MvPolynomial.coeff_add, add_mul, ih₁, ih₂]

lemma embLeft_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (U : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (embLeft U) = embLeft (MvPolynomial.map f U) := by
  simp [embLeft, AlgHom.toRingHom_eq_coe, MvPolynomial.map_rename]

lemma embRight_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (V : MvPolynomial (Fin 1) R) :
    MvPolynomial.map f (embRight (m := m) V) = embRight (MvPolynomial.map f V) := by
  simp [embRight, AlgHom.toRingHom_eq_coe, MvPolynomial.map_rename]

lemma eval_embLeft {R : Type*} [CommRing R] {m : ℕ}
    (ξ : Fin (m + 1) → R) (U : MvPolynomial (Fin m) R) :
    MvPolynomial.eval ξ (embLeft U) = MvPolynomial.eval (fun j => ξ j.castSucc) U := by
  simp [embLeft, AlgHom.toRingHom_eq_coe, MvPolynomial.eval_rename, Function.comp_def]

lemma eval_embRight {R : Type*} [CommRing R] {m : ℕ}
    (ξ : Fin (m + 1) → R) (V : MvPolynomial (Fin 1) R) :
    MvPolynomial.eval ξ (embRight (m := m) V) = MvPolynomial.eval (fun _ => ξ (Fin.last m)) V := by
  simp [embRight, AlgHom.toRingHom_eq_coe, MvPolynomial.eval_rename, Function.comp_def]

lemma divDeriv_joinIdx_embLeft_mul_embRight {R : Type*} [CommRing R] {m : ℕ}
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R)
    (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    divDeriv (joinIdx α β) (embLeft U * embRight V) =
      embLeft (divDeriv α U) * embRight (divDeriv β V) := by
  ext γ
  rw [← joinIdx_split γ]
  set α' := splitLeft γ
  set β' := splitRight γ
  rw [coeff_divDeriv, coeff_joinIdx_embLeft_mul_embRight, ← joinIdx_add,
    coeff_joinIdx_embLeft_mul_embRight, coeff_divDeriv, coeff_divDeriv]
  rw [Fin.prod_univ_castSucc]
  simp only [joinIdx_castSucc, joinIdx_last]
  have h1 : (∏ j : Fin 1, (Nat.choose ((β' + β) j) (β j) : R)) =
      (Nat.choose ((β' + β) 0) (β 0) : R) := Fin.prod_univ_one _
  rw [h1]
  simp only [Finsupp.add_apply]
  ring

lemma degLe_of_embLeft_mul_embRight {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    {U : MvPolynomial (Fin m) R} {V : MvPolynomial (Fin 1) R} {d : Fin (m + 1) → ℕ}
    (hU : U ≠ 0) (hV : V ≠ 0) (hUV : DegLe (embLeft U * embRight V) d) :
    DegLe U (fun j => d j.castSucc) ∧ DegLe V (fun _ => d (Fin.last m)) := by
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hU
  obtain ⟨β₀, hβ₀⟩ := MvPolynomial.support_nonempty.mpr hV
  constructor
  · intro α hα j
    have hmem : joinIdx α β₀ ∈ (embLeft U * embRight V).support := by
      rw [MvPolynomial.mem_support_iff, coeff_joinIdx_embLeft_mul_embRight]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα) (MvPolynomial.mem_support_iff.mp hβ₀)
    have hle := hUV (joinIdx α β₀) hmem j.castSucc
    simpa using hle
  · intro β hβ j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hmem : joinIdx α₀ β ∈ (embLeft U * embRight V).support := by
      rw [MvPolynomial.mem_support_iff, coeff_joinIdx_embLeft_mul_embRight]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα₀) (MvPolynomial.mem_support_iff.mp hβ)
    have hle := hUV (joinIdx α₀ β) hmem (Fin.last m)
    simpa using hle

/-- Exact height multiplicativity for polynomials in disjoint variable blocks (no Gelfond lemma needed!). -/
lemma polyHeight_embLeft_mul_embRight {m : ℕ}
    (U : MvPolynomial (Fin m) ℤ) (V : MvPolynomial (Fin 1) ℤ) :
    polyHeight (embLeft U * embRight V) = polyHeight U * polyHeight V := by
  apply le_antisymm
  · rw [polyHeight_le_iff]
    intro γ
    rw [← joinIdx_split γ, coeff_joinIdx_embLeft_mul_embRight, Int.natAbs_mul]
    exact Nat.mul_le_mul (coeff_natAbs_le_polyHeight U _) (coeff_natAbs_le_polyHeight V _)
  · by_cases hU : U = 0
    · simp [hU, polyHeight]
    by_cases hV : V = 0
    · simp [hV, polyHeight]
    obtain ⟨α, _, hαmax⟩ := Finset.exists_mem_eq_sup U.support
      (MvPolynomial.support_nonempty.mpr hU) (fun γ => (MvPolynomial.coeff γ U).natAbs)
    obtain ⟨β, _, hβmax⟩ := Finset.exists_mem_eq_sup V.support
      (MvPolynomial.support_nonempty.mpr hV) (fun γ => (MvPolynomial.coeff γ V).natAbs)
    have h1 : polyHeight U * polyHeight V =
        (MvPolynomial.coeff (joinIdx α β) (embLeft U * embRight V)).natAbs := by
      rw [coeff_joinIdx_embLeft_mul_embRight, Int.natAbs_mul, ← hαmax, ← hβmax]
      rfl
    rw [h1]
    exact coeff_natAbs_le_polyHeight _ _

/-- Splitting the vanishing index of a product in disjoint variable blocks. -/
lemma vanishesBelow_mul_split {m : ℕ}
    {U : MvPolynomial (Fin m) ℚ} {V : MvPolynomial (Fin 1) ℚ}
    {ξ : Fin (m + 1) → ℚ} {d : Fin (m + 1) → ℕ} {θ : ℝ}
    (hU : U ≠ 0) (hV : V ≠ 0)
    (hUV : VanishesBelow (embLeft U * embRight V) ξ d θ) :
    ∃ θ₁ θ₂ : ℝ, 0 ≤ θ₁ ∧ 0 ≤ θ₂ ∧ θ ≤ θ₁ + θ₂ ∧
      VanishesBelow U (fun j => ξ j.castSucc) (fun j => d j.castSucc) θ₁ ∧
      VanishesBelow V (fun _ => ξ (Fin.last m)) (fun _ => d (Fin.last m)) θ₂ := by
  classical
  have hmin : ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℚ) (hP : P ≠ 0)
      (ζ : Fin n → ℚ) (w : Fin n → ℕ),
      ∃ α₀ : Fin n →₀ ℕ,
        MvPolynomial.eval ζ (divDeriv α₀ P) ≠ 0 ∧
        VanishesBelow P ζ w (∑ j : Fin n, (α₀ j : ℝ) / (w j : ℝ)) := by
    intro n P hP ζ w
    let degP : Fin n → ℕ := fun j => P.support.sup fun γ => γ j
    let Box : Finset (Fin n →₀ ℕ) :=
      (Fintype.piFinset fun j : Fin n => Finset.range (degP j + 1)).image
        Finsupp.equivFunOnFinite.symm
    let NonZero : Finset (Fin n →₀ ℕ) := Box.filter fun α => MvPolynomial.eval ζ (divDeriv α P) ≠ 0
    have hmemBox : ∀ α : Fin n →₀ ℕ, MvPolynomial.eval ζ (divDeriv α P) ≠ 0 → α ∈ Box := by
      intro α hα
      have hne : divDeriv α P ≠ 0 := fun h0 => hα (by rw [h0, map_zero])
      obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hne
      rw [MvPolynomial.mem_support_iff, coeff_divDeriv] at hγ
      have hPne : MvPolynomial.coeff (γ + α) P ≠ 0 := fun h0 => hγ (by simp [h0])
      have hPmem : γ + α ∈ P.support := MvPolynomial.mem_support_iff.mpr hPne
      refine Finset.mem_image.mpr ⟨(α : Fin n → ℕ), ?_, by ext j; rfl⟩
      refine Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_
      have hle1 : α j ≤ (γ + α) j := by simp
      have hle2 : (γ + α) j ≤ degP j := Finset.le_sup (f := fun β : Fin n →₀ ℕ => β j) hPmem
      omega
    have hneNZ : NonZero.Nonempty := by
      obtain ⟨α, hα⟩ := exists_eval_divDeriv_ne_zero hP ζ
      exact ⟨α, Finset.mem_filter.mpr ⟨hmemBox α hα, hα⟩⟩
    obtain ⟨α₀, hα₀mem, hα₀min⟩ :=
      Finset.exists_min_image NonZero (fun α => ∑ j : Fin n, (α j : ℝ) / (w j : ℝ)) hneNZ
    refine ⟨α₀, (Finset.mem_filter.mp hα₀mem).2, ?_⟩
    intro α hαlt
    by_contra hne
    have hmem : α ∈ NonZero := Finset.mem_filter.mpr ⟨hmemBox α hne, hne⟩
    exact not_lt_of_ge (hα₀min α hmem) hαlt
  obtain ⟨α₀, hα₀ne, hUvan⟩ := hmin U hU (fun j => ξ j.castSucc) (fun j => d j.castSucc)
  obtain ⟨β₀, hβ₀ne, hVvan⟩ := hmin V hV (fun _ => ξ (Fin.last m)) (fun _ => d (Fin.last m))
  refine ⟨∑ j : Fin m, (α₀ j : ℝ) / (d j.castSucc : ℝ),
    ∑ j : Fin 1, (β₀ j : ℝ) / (d (Fin.last m) : ℝ),
    Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    ?_, hUvan, hVvan⟩
  by_contra hlt
  push Not at hlt
  have hsum_eq : (∑ j : Fin (m + 1), (joinIdx α₀ β₀ j : ℝ) / (d j : ℝ)) =
      (∑ j : Fin m, (α₀ j : ℝ) / (d j.castSucc : ℝ)) +
        (∑ j : Fin 1, (β₀ j : ℝ) / (d (Fin.last m) : ℝ)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]
    simp
  have h0 := hUV (joinIdx α₀ β₀) (by linarith)
  rw [divDeriv_joinIdx_embLeft_mul_embRight, map_mul, eval_embLeft, eval_embRight] at h0
  exact mul_ne_zero hα₀ne hβ₀ne h0

/-- Primitive integer factorization of a split polynomial `W.map ℚ = embLeft U * embRight V`. -/
lemma factor_int_split {m : ℕ} {W : MvPolynomial (Fin (m + 1)) ℤ}
    {U : MvPolynomial (Fin m) ℚ} {V : MvPolynomial (Fin 1) ℚ}
    (hW : W ≠ 0)
    (hfac : MvPolynomial.map (Int.castRingHom ℚ) W = embLeft U * embRight V) :
    ∃ (U₀ : MvPolynomial (Fin m) ℤ) (V₀ : MvPolynomial (Fin 1) ℤ),
      W = embLeft U₀ * embRight V₀ ∧ U₀ ≠ 0 ∧ V₀ ≠ 0 := by
  classical
  -- Step 1: Clear denominators of U
  let D : ℕ := ∏ α ∈ U.support, (MvPolynomial.coeff α U).den
  have hDpos : 0 < D := Finset.prod_pos fun α _ => (MvPolynomial.coeff α U).pos
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let U' : MvPolynomial (Fin m) ℤ :=
    ∑ α ∈ U.support, MvPolynomial.monomial α
      ((MvPolynomial.coeff α U).num * ((D / (MvPolynomial.coeff α U).den : ℕ) : ℤ))
  have hU'map : MvPolynomial.map (Int.castRingHom ℚ) U' = ((D : ℚ)) • U := by
    ext α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [U', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_sum]
    by_cases hmem : α ∈ U.support
    · rw [Finset.sum_eq_single α (fun β _ hβα => by simp [hβα]) (fun h => absurd hmem h)]
      simp only [ite_true, map_mul, eq_intCast, Int.cast_natCast]
      set q := MvPolynomial.coeff α U
      have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem (fun β => (MvPolynomial.coeff β U).den) hmem
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hmul : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      calc (q.num : ℚ) * ((D / q.den : ℕ) : ℚ)
          = (q.num : ℚ) / (q.den : ℚ) * ((q.den : ℚ) * ((D / q.den : ℕ) : ℚ)) := by
            field_simp [hden_ne]
        _ = q * (D : ℚ) := by rw [hmul, Rat.num_div_den]
        _ = (D : ℚ) * q := mul_comm _ _
    · rw [Finset.sum_eq_zero (fun β hβ => by simp [show β ≠ α from fun h => hmem (h ▸ hβ)])]
      have h0 : MvPolynomial.coeff α U = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
  have hU'ne : U' ≠ 0 := by
    intro h0
    have hU0 : U = 0 := by
      have h1 : ((D : ℚ)) • U = 0 := by rw [← hU'map, h0, map_zero]
      exact (smul_eq_zero.mp h1).resolve_left hDQ
    have hW0 : MvPolynomial.map (Int.castRingHom ℚ) W = 0 := by rw [hfac, hU0, map_zero, zero_mul]
    exact hW (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hW0))
  -- Step 2: Divide U' by the gcd of its coefficients to obtain primitive U₀
  let g : ℕ := U'.support.gcd (fun α => (MvPolynomial.coeff α U').natAbs)
  have hgpos : 0 < g := by
    by_contra hg0
    have hg0' : g = 0 := by omega
    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hU'ne
    have hdvd : g ∣ (MvPolynomial.coeff α U').natAbs := Finset.gcd_dvd hα
    rw [hg0', zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact MvPolynomial.mem_support_iff.mp hα hdvd
  let U₀ : MvPolynomial (Fin m) ℤ :=
    ∑ α ∈ U'.support, MvPolynomial.monomial α (MvPolynomial.coeff α U' / (g : ℤ))
  have hU'eq : U' = MvPolynomial.C (g : ℤ) * U₀ := by
    ext α
    rw [MvPolynomial.coeff_C_mul]
    simp only [U₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hmem : α ∈ U'.support
    · rw [Finset.sum_eq_single α (fun β _ hβα => by simp [hβα]) (fun h => absurd hmem h)]
      simp only [ite_true]
      have hdvdN : g ∣ (MvPolynomial.coeff α U').natAbs := Finset.gcd_dvd hmem
      have hdvdZ : (g : ℤ) ∣ MvPolynomial.coeff α U' := Int.natCast_dvd.mpr hdvdN
      exact (Int.mul_ediv_cancel' hdvdZ).symm
    · rw [Finset.sum_eq_zero (fun β hβ => by simp [show β ≠ α from fun h => hmem (h ▸ hβ)])]
      have h0 : MvPolynomial.coeff α U' = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
  have hU₀gcd : U₀.support.gcd (fun α => (MvPolynomial.coeff α U₀).natAbs) = 1 := by
    set g₀ := U₀.support.gcd (fun α => (MvPolynomial.coeff α U₀).natAbs)
    have hdvd : g * g₀ ∣ g := by
      refine Finset.dvd_gcd fun α hα => ?_
      have hcoeff : MvPolynomial.coeff α U' = (g : ℤ) * MvPolynomial.coeff α U₀ := by
        rw [hU'eq, MvPolynomial.coeff_C_mul]
      rw [hcoeff, Int.natAbs_mul, Int.natAbs_natCast]
      have hmem0 : α ∈ U₀.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        rw [h0, mul_zero] at hcoeff
        exact MvPolynomial.mem_support_iff.mp hα hcoeff
      exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd hmem0)
    have hle : g * g₀ ≤ g := Nat.le_of_dvd hgpos hdvd
    have hg₀pos : 0 < g₀ := by
      by_contra h0
      have h0' : g₀ = 0 := by omega
      have hU₀ne : U₀ ≠ 0 := fun h => hU'ne (by rw [hU'eq, h, mul_zero])
      obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hU₀ne
      have hd : g₀ ∣ (MvPolynomial.coeff α U₀).natAbs := Finset.gcd_dvd hα
      rw [h0', zero_dvd_iff, Int.natAbs_eq_zero] at hd
      exact MvPolynomial.mem_support_iff.mp hα hd
    nlinarith
  -- Step 3: Set V'' = (g / D) • V so W.map ℚ = embLeft (U₀.map ℚ) * embRight V''
  let V'' : MvPolynomial (Fin 1) ℚ := ((g : ℚ) / (D : ℚ)) • V
  have hfac2 : MvPolynomial.map (Int.castRingHom ℚ) W =
      embLeft (MvPolynomial.map (Int.castRingHom ℚ) U₀) * embRight V'' := by
    have hU₀map : MvPolynomial.map (Int.castRingHom ℚ) U₀ = ((D : ℚ) / (g : ℚ)) • U := by
      have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
      have h1 : ((g : ℚ)) • MvPolynomial.map (Int.castRingHom ℚ) U₀ = ((D : ℚ)) • U := by
        rw [← hU'map, hU'eq, map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul]
        simp
      have h2 := congrArg (fun x => ((g : ℚ)⁻¹) • x) h1
      simp only [smul_smul, inv_mul_cancel₀ hgQ, one_smul] at h2
      simpa [div_eq_inv_mul] using h2
    rw [hU₀map, hfac]
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
    have hL : embLeft (((D : ℚ) / (g : ℚ)) • U) =
        MvPolynomial.C ((D : ℚ) / (g : ℚ)) * embLeft U := by
      rw [MvPolynomial.smul_eq_C_mul, map_mul]
      simp [embLeft, AlgHom.toRingHom_eq_coe]
    have hR : embRight (m := m) V'' =
        MvPolynomial.C ((g : ℚ) / (D : ℚ)) * embRight V := by
      dsimp only [V'']
      rw [MvPolynomial.smul_eq_C_mul, map_mul]
      simp [embRight, AlgHom.toRingHom_eq_coe]
    rw [hL, hR]
    have hmul1 : MvPolynomial.C (σ := Fin (m + 1)) ((D : ℚ) / (g : ℚ)) *
        MvPolynomial.C ((g : ℚ) / (D : ℚ)) = 1 := by
      rw [← map_mul MvPolynomial.C]
      have h1 : (D : ℚ) / (g : ℚ) * ((g : ℚ) / (D : ℚ)) = 1 := by field_simp [hDQ, hgQ]
      rw [h1, map_one]
    calc embLeft U * embRight V
        = 1 * (embLeft U * embRight V) := (one_mul _).symm
      _ = (MvPolynomial.C ((D : ℚ) / (g : ℚ)) * MvPolynomial.C ((g : ℚ) / (D : ℚ))) *
            (embLeft U * embRight V) := by rw [hmul1]
      _ = (MvPolynomial.C ((D : ℚ) / (g : ℚ)) * embLeft U) *
            (MvPolynomial.C ((g : ℚ) / (D : ℚ)) * embRight V) := by ring
  -- Step 4: Every coefficient of V'' has denominator 1
  have hden1 : ∀ β : Fin 1 →₀ ℕ, (MvPolynomial.coeff β V'').den = 1 := by
    intro β
    set q := MvPolynomial.coeff β V''
    have hdvd_all : ∀ α ∈ U₀.support, q.den ∣ (MvPolynomial.coeff α U₀).natAbs := by
      intro α _
      have heq := congrArg (MvPolynomial.coeff (joinIdx α β)) hfac2
      rw [MvPolynomial.coeff_map, coeff_joinIdx_embLeft_mul_embRight, MvPolynomial.coeff_map] at heq
      have heq' : ((MvPolynomial.coeff (joinIdx α β) W : ℤ) : ℚ) =
          ((MvPolynomial.coeff α U₀ : ℤ) : ℚ) * q := by
        simpa using heq
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hQ : ((MvPolynomial.coeff (joinIdx α β) W * (q.den : ℤ) : ℤ) : ℚ) =
          ((MvPolynomial.coeff α U₀ * q.num : ℤ) : ℚ) := by
        push_cast
        have hqmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
        calc ((MvPolynomial.coeff (joinIdx α β) W : ℤ) : ℚ) * (q.den : ℚ)
            = ((MvPolynomial.coeff α U₀ : ℤ) : ℚ) * (q * (q.den : ℚ)) := by rw [heq']; ring
          _ = ((MvPolynomial.coeff α U₀ : ℤ) : ℚ) * (q.num : ℚ) := by rw [hqmul]
      have hZ : MvPolynomial.coeff (joinIdx α β) W * (q.den : ℤ) = MvPolynomial.coeff α U₀ * q.num :=
        Int.cast_injective hQ
      have hdvd_prod : q.den ∣ (MvPolynomial.coeff α U₀).natAbs * q.num.natAbs := by
        rw [← Int.natAbs_mul, ← hZ, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_left q.den _
      exact q.reduced.symm.dvd_of_dvd_mul_right hdvd_prod
    have hdvd1 : q.den ∣ 1 := by
      rw [← hU₀gcd]
      exact Finset.dvd_gcd hdvd_all
    exact Nat.dvd_one.mp hdvd1
  let V₀ : MvPolynomial (Fin 1) ℤ :=
    ∑ β ∈ V''.support, MvPolynomial.monomial β (MvPolynomial.coeff β V'').num
  have hV₀map : MvPolynomial.map (Int.castRingHom ℚ) V₀ = V'' := by
    ext β
    rw [MvPolynomial.coeff_map]
    simp only [V₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_sum]
    by_cases hmem : β ∈ V''.support
    · rw [Finset.sum_eq_single β (fun γ _ hγβ => by simp [hγβ]) (fun h => absurd hmem h)]
      simp only [ite_true, Int.coe_castRingHom]
      have h1 := hden1 β
      have hq : ((MvPolynomial.coeff β V'').num : ℚ) / ((MvPolynomial.coeff β V'').den : ℚ) =
          MvPolynomial.coeff β V'' := Rat.num_div_den _
      rw [h1, Nat.cast_one, div_one] at hq
      exact hq
    · rw [Finset.sum_eq_zero (fun γ hγ => by simp [show γ ≠ β from fun h => hmem (h ▸ hγ)])]
      have h0 : MvPolynomial.coeff β V'' = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
  have hWeq : W = embLeft U₀ * embRight V₀ := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_mul, embLeft_map, embRight_map, hV₀map, hfac2]
  have hU₀ne : U₀ ≠ 0 := fun h => hW (by rw [hWeq, h, map_zero, zero_mul])
  have hV₀ne : V₀ ≠ 0 := fun h => hW (by rw [hWeq, h, map_zero, mul_zero])
  exact ⟨U₀, V₀, hWeq, hU₀ne, hV₀ne⟩

-- ### 6. Univariate Base Case (`roth_lemma_one_bound`)

private noncomputable def mvOneToPoly {R : Type*} [CommRing R] :
    MvPolynomial (Fin 1) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 => Polynomial.X)

private lemma coeff_mvOneToPoly {R : Type*} [CommRing R] (P : MvPolynomial (Fin 1) R) (k : ℕ) :
    (mvOneToPoly P).coeff k = MvPolynomial.coeff (Finsupp.single 0 k) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
    have hα : α = Finsupp.single 0 (α 0) := by
      refine Finsupp.ext fun j => ?_
      have hj : j = 0 := Fin.eq_zero j; subst hj; simp
    have heval : mvOneToPoly (MvPolynomial.monomial α c) = Polynomial.monomial (α 0) c := by
      simp only [mvOneToPoly, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_one, Polynomial.C_mul_X_pow_eq_monomial]
    rw [heval, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : α 0 = k
    · have h1 : α = Finsupp.single 0 k := by rw [hα, h]
      rw [if_pos h, if_pos h1]
    · have h1 : α ≠ Finsupp.single 0 k := fun heq => h (by
        have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq; simpa using this)
      rw [if_neg h, if_neg h1]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, ih₁, ih₂]

private lemma mvOneToPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Fin 1) R) :
    mvOneToPoly (MvPolynomial.map f P) = (mvOneToPoly P).map f := by
  ext k
  rw [coeff_mvOneToPoly, Polynomial.coeff_map, MvPolynomial.coeff_map, coeff_mvOneToPoly]

/-- Univariate Roth bound: if `Q ∈ ℤ[X_0]` is nonzero of degree `≤ D` (`1 ≤ D`) and vanishes to
weighted index `≥ θ > 0` at a reduced fraction `p/q` (`q > 0`, `IsCoprime p q`), then
`q ^ ⌈θ * D⌉₊ ≤ polyHeight Q`. -/
theorem roth_lemma_one_bound {Q : MvPolynomial (Fin 1) ℤ} {D : ℕ} {p : ℤ} {q : ℕ} {θ : ℝ}
    (hQ : Q ≠ 0) (hdeg : DegLe Q (fun _ => D)) (hD : 1 ≤ D)
    (hq : 0 < q) (hcop : IsCoprime p (q : ℤ)) (_hθ : 0 < θ)
    (hvan : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) Q)
      (fun _ => (p : ℚ) / (q : ℚ)) (fun _ => D) θ) :
    q ^ ⌈θ * (D : ℝ)⌉₊ ≤ polyHeight Q := by
  classical
  set k := ⌈θ * (D : ℝ)⌉₊
  set r : ℚ := (p : ℚ) / (q : ℚ)
  let Q₁ : Polynomial ℤ := mvOneToPoly Q
  let Q_Q : MvPolynomial (Fin 1) ℚ := MvPolynomial.map (Int.castRingHom ℚ) Q
  have hQ₁ne : Q₁ ≠ 0 := by
    intro h0
    apply hQ
    ext α
    have hα : α = Finsupp.single 0 (α 0) := by
      refine Finsupp.ext fun j => ?_
      have hj : j = 0 := Fin.eq_zero j; subst hj; simp
    rw [hα, ← coeff_mvOneToPoly]
    change Q₁.coeff (α 0) = _
    rw [h0, Polynomial.coeff_zero, MvPolynomial.coeff_zero]
  have hdivQ : (Polynomial.X - Polynomial.C r) ^ k ∣ Q₁.map (Int.castRingHom ℚ) := by
    rw [← mvOneToPoly_map]
    let Q_P : MvPolynomial (Fin 1) (Polynomial ℚ) := MvPolynomial.map Polynomial.C Q_Q
    have hdegP : DegLe Q_P (fun _ => D) :=
      degLe_map Polynomial.C (degLe_map (Int.castRingHom ℚ) hdeg)
    have htay := eval_eq_taylor_divDeriv Q_P (fun _ => D) hdegP
      (fun _ => Polynomial.X) (fun _ => Polynomial.C r)
    have hlhs : MvPolynomial.eval (fun _ => Polynomial.X) Q_P = mvOneToPoly Q_Q := by
      simp [Q_P, mvOneToPoly, MvPolynomial.eval_map]
    rw [hlhs] at htay
    rw [htay]
    refine Finset.dvd_sum fun α _ => ?_
    rw [Fin.prod_univ_one]
    by_cases hlt : α 0 < k
    · have hαlt : ((α 0 : ℕ) : ℝ) < θ * (D : ℝ) := Nat.lt_ceil.mp hlt
      have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
      have hwlt : (∑ j : Fin 1, ((Finsupp.equivFunOnFinite.symm α) j : ℝ) / ((D : ℕ) : ℝ)) < θ := by
        rw [Fin.sum_univ_one]
        simpa [div_lt_iff₀ hDR] using hαlt
      have hzero : MvPolynomial.eval (fun _ => r)
          (divDeriv (Finsupp.equivFunOnFinite.symm α) Q_Q) = 0 := hvan _ hwlt
      have hevC : MvPolynomial.eval (fun _ => Polynomial.C r)
          (divDeriv (Finsupp.equivFunOnFinite.symm α) Q_P) =
          Polynomial.C (MvPolynomial.eval (fun _ => r)
            (divDeriv (Finsupp.equivFunOnFinite.symm α) Q_Q)) := by
        rw [← divDeriv_map Polynomial.C, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
          MvPolynomial.eval_eq', map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_mul, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
      rw [hevC, hzero, map_zero, zero_mul]
      exact dvd_zero _
    · have hge : k ≤ α 0 := by omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hge) _
  obtain ⟨R, hR⟩ := linear_pow_dvd_int_poly hq hcop hdivQ
  have hRne : R ≠ 0 := fun h0 => hQ₁ne (by rw [hR, h0, mul_zero])
  have hlin_lc : (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p).leadingCoeff = (q : ℤ) := by
    have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hdeg1 : (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p).natDegree = 1 := by
      have h1 : (Polynomial.C (q : ℤ) * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul_X _ hqZ]
      have h2 : (Polynomial.C p).natDegree = 0 := Polynomial.natDegree_C p
      have hlt : (Polynomial.C p).degree < (Polynomial.C (q : ℤ) * Polynomial.X).degree := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.C_ne_zero.mpr hqZ) Polynomial.X_ne_zero),
          h1]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      rw [sub_eq_add_neg]
      have hlt' : (-Polynomial.C p).degree < (Polynomial.C (q : ℤ) * Polynomial.X).degree := by
        rwa [Polynomial.degree_neg]
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt', h1]
    rw [Polynomial.leadingCoeff, hdeg1]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero]
  have hlc : Q₁.leadingCoeff = (q : ℤ) ^ k * R.leadingCoeff := by
    rw [hR, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hlin_lc]
  have hRlc_pos : 1 ≤ R.leadingCoeff.natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hRne))
  have hqk_le : q ^ k ≤ Q₁.leadingCoeff.natAbs := by
    rw [hlc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right (q ^ k) hRlc_pos
  have hlc_le : Q₁.leadingCoeff.natAbs ≤ polyHeight Q := by
    rw [Polynomial.leadingCoeff, coeff_mvOneToPoly]
    exact coeff_natAbs_le_polyHeight Q _
  exact hqk_le.trans hlc_le

-- ### 7. Height Bound on Products and Determinants, and Full Roth's Lemma

private lemma polyHeight_prod_le {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℤ) (d : Fin m → ℕ) (B : ℕ)
    (hdeg : ∀ i ∈ s, DegLe (f i) d)
    (hB : ∀ i ∈ s, polyHeight (f i) ≤ B) :
    polyHeight (∏ i ∈ s, f i) ≤ ((∏ j : Fin m, 2 ^ (d j)) * B) ^ s.card := by
  classical
  set T := ∏ j : Fin m, 2 ^ (d j)
  have hcard : ∀ i ∈ s, (f i).support.card ≤ T := fun i hi =>
    (support_card_le_of_degLe (hdeg i hi)).trans
      (Finset.prod_le_prod' fun j _ => Nat.lt_two_pow_self)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, polyHeight_le_iff]
    intro β
    rw [MvPolynomial.coeff_one]
    split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hmul := polyHeight_mul_le (f a) (∏ i ∈ s, f i)
    have ha1 := hcard a (Finset.mem_insert_self a s)
    have ha2 := hB a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hB i (Finset.mem_insert_of_mem hi))
      (fun i hi => hcard i (Finset.mem_insert_of_mem hi))
    calc polyHeight (f a * ∏ i ∈ s, f i)
        ≤ (f a).support.card * polyHeight (f a) * polyHeight (∏ i ∈ s, f i) := hmul
      _ ≤ (T * B) * (T * B) ^ s.card :=
          Nat.mul_le_mul (Nat.mul_le_mul ha1 ha2) ih'

private lemma polyHeight_units_smul {m : ℕ} (u : ℤˣ) (P : MvPolynomial (Fin m) ℤ) :
    polyHeight (u • P) = polyHeight P := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa using polyHeight_neg P

private lemma ratio_chain {m : ℕ} {d : Fin (m + 2) → ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hrat : ∀ j : Fin (m + 1), (d j.succ : ℝ) ≤ γ * (d j.castSucc : ℝ)) :
    ∀ k : Fin (m + 1), (d (Fin.last (m + 1)) : ℝ) ≤ γ * (d k.castSucc : ℝ) := by
  have hstep : ∀ (a b : ℕ) (ha : a < m + 2) (hb : b < m + 2), a + 1 ≤ b →
      (d ⟨b, hb⟩ : ℝ) ≤ γ * (d ⟨a, ha⟩ : ℝ) := by
    intro a b ha hb hab
    induction b, hab using Nat.le_induction with
    | base =>
      have h := hrat ⟨a, by omega⟩
      simpa [Fin.succ, Fin.castSucc] using h
    | succ b hle ih =>
      have h1 := hrat ⟨b, by omega⟩
      have h2 := ih (by omega)
      have h1' : (d ⟨b + 1, hb⟩ : ℝ) ≤ γ * (d ⟨b, by omega⟩ : ℝ) := by
        simpa [Fin.succ, Fin.castSucc] using h1
      calc (d ⟨b + 1, hb⟩ : ℝ)
          ≤ γ * (d ⟨b, by omega⟩ : ℝ) := h1'
        _ ≤ γ * (γ * (d ⟨a, ha⟩ : ℝ)) := mul_le_mul_of_nonneg_left h2 hγ0
        _ ≤ 1 * (γ * (d ⟨a, ha⟩ : ℝ)) :=
            mul_le_mul_of_nonneg_right hγ1 (mul_nonneg hγ0 (Nat.cast_nonneg _))
        _ = γ * (d ⟨a, ha⟩ : ℝ) := one_mul _
  intro k
  exact hstep k.val (m + 1) (by omega) (by omega) (by have := k.isLt; omega)

/-- **Roth's Lemma (1955), qualitative existential form:**
For every `m ≥ 0` (working in `m + 1` variables) and every `η > 0`, there exist `γ ∈ (0, 1]`
and `B ≥ 1` such that no nonzero integer polynomial `P` of coordinate degrees `≤ d` satisfying
the degree-ratio decay `d_{j+1} ≤ γ d_j` and height-denominator domination
`(H(P) * ∏ 2^{d_i})^B < q_j^{d_j}` can vanish to weighted index `≥ η` at reduced rationals `p_j / q_j`. -/
theorem roth_lemma : ∀ (m : ℕ) (η : ℝ), 0 < η →
    ∃ (γ : ℝ) (B : ℕ), 0 < γ ∧ γ ≤ 1 ∧ 1 ≤ B ∧
      ∀ (P : MvPolynomial (Fin (m + 1)) ℤ) (d : Fin (m + 1) → ℕ)
        (p : Fin (m + 1) → ℤ) (q : Fin (m + 1) → ℕ),
        P ≠ 0 →
        DegLe P d →
        (∀ j, 1 ≤ d j) →
        (∀ j, 0 < q j) →
        (∀ j, IsCoprime (p j) (q j : ℤ)) →
        (∀ j : Fin m, (d j.succ : ℝ) ≤ γ * (d j.castSucc : ℝ)) →
        (∀ j : Fin (m + 1),
          ((polyHeight P : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (d i))) ^ B < (q j : ℝ) ^ (d j)) →
        ¬ VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
            (fun j => (p j : ℚ) / (q j : ℚ)) d η := by
  intro m
  induction m with
  | zero =>
    intro η hη
    let B := ⌈1 / η⌉₊ + 1
    refine ⟨1, B, zero_lt_one, le_rfl, by omega, ?_⟩
    intro P d p q hP hdeg hd hq hcop _ hdom hvan
    have hdeg0 : DegLe P (fun _ => d 0) := fun α hα j => by
      rw [Fin.eq_zero j]; exact hdeg α hα 0
    have hvan0 : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
        (fun _ => (p 0 : ℚ) / (q 0 : ℚ)) (fun _ => d 0) η := by
      have hξ : (fun j : Fin 1 => (p j : ℚ) / (q j : ℚ)) = (fun _ => (p 0 : ℚ) / (q 0 : ℚ)) :=
        funext fun j => by rw [Fin.eq_zero j]
      intro α hα
      rw [← hξ]
      apply hvan α
      simpa [Fin.sum_univ_one] using hα
    have h1 : q 0 ^ ⌈η * (d 0 : ℝ)⌉₊ ≤ polyHeight P :=
      roth_lemma_one_bound hP hdeg0 (hd 0) (hq 0) (hcop 0) hη hvan0
    have hB_ge : 1 ≤ η * (B : ℝ) := by
      have hceil : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil (1 / η)
      have hle : (⌈1 / η⌉₊ : ℝ) ≤ (B : ℝ) := by
        dsimp only [B]; push_cast; linarith
      have := (div_le_iff₀ hη).mp (hceil.trans hle)
      linarith
    set k := ⌈η * (d 0 : ℝ)⌉₊
    have hdk : d 0 ≤ B * k := by
      have hk : η * (d 0 : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
      have hR : (d 0 : ℝ) ≤ (B : ℝ) * (k : ℝ) := by
        calc (d 0 : ℝ) = 1 * (d 0 : ℝ) := (one_mul _).symm
          _ ≤ (η * (B : ℝ)) * (d 0 : ℝ) :=
              mul_le_mul_of_nonneg_right hB_ge (Nat.cast_nonneg _)
          _ = (B : ℝ) * (η * (d 0 : ℝ)) := by ring
          _ ≤ (B : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
      exact_mod_cast hR
    have hq_ge1 : (1 : ℝ) ≤ (q 0 : ℝ) := by exact_mod_cast hq 0
    have hpow : (q 0 : ℝ) ^ (d 0) ≤ (polyHeight P : ℝ) ^ B := by
      calc (q 0 : ℝ) ^ (d 0)
          ≤ (q 0 : ℝ) ^ (B * k) := pow_le_pow_right₀ hq_ge1 hdk
        _ = ((q 0 : ℝ) ^ k) ^ B := by rw [mul_comm, pow_mul]
        _ ≤ (polyHeight P : ℝ) ^ B := by
            gcongr
            exact_mod_cast h1
    have h2ge1 : (1 : ℝ) ≤ ∏ i : Fin 1, (2 : ℝ) ^ (d i) := by
      rw [Fin.prod_univ_one]
      exact one_le_pow₀ (by norm_num)
    have hHge0 : (0 : ℝ) ≤ (polyHeight P : ℝ) := Nat.cast_nonneg _
    have hle_dom : (polyHeight P : ℝ) ^ B ≤
        ((polyHeight P : ℝ) * (∏ i : Fin 1, (2 : ℝ) ^ (d i))) ^ B := by
      gcongr
      exact le_mul_of_one_le_right hHge0 h2ge1
    exact not_lt_of_ge (hpow.trans hle_dom) (hdom 0)
  | succ m ih =>
    intro η hη
    let η₀ := min η 1
    have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
    have hη₀_le1 : η₀ ≤ 1 := min_le_right η 1
    have hη₀_leη : η₀ ≤ η := min_le_left η 1
    let η' := η₀ ^ 2 / 16
    have hη'_pos : 0 < η' := by positivity
    obtain ⟨γ', B', hγ'_pos, hγ'_le1, hB'_ge1, hIH⟩ := ih η' hη'_pos
    let γ := min γ' (η₀ / 2)
    have hγ_pos : 0 < γ := lt_min hγ'_pos (by linarith)
    have hγ_le1 : γ ≤ 1 := (min_le_left _ _).trans hγ'_le1
    have hγ_leγ' : γ ≤ γ' := min_le_left _ _
    have hγ_leη2 : γ ≤ η₀ / 2 := min_le_right _ _
    let K := ⌈1 / η'⌉₊ + 1
    let B := max (4 * B') (3 * K)
    have hB_ge1 : 1 ≤ B := le_trans (by omega) (le_max_left (4 * B') (3 * K))
    refine ⟨γ, B, hγ_pos, hγ_le1, hB_ge1, ?_⟩
    intro P d p q hP hdeg hd hq hcop hrat hdom hvan
    have hvan0 : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
        (fun j => (p j : ℚ) / (q j : ℚ)) d η₀ := vanishesBelow_of_le hvan hη₀_leη
    -- Step 1: Decompose P.map ℚ = ∑_{t : Fin r} embLeft (u t) * embRight (v t) with u, v linearly independent
    let dm := d (Fin.last (m + 1))
    have hdm_pos : 1 ≤ dm := hd (Fin.last (m + 1))
    let Pcoeff : Fin (dm + 1) → MvPolynomial (Fin (m + 1)) ℚ := fun k =>
      ∑ α ∈ P.support.image splitLeft,
        MvPolynomial.monomial α
          ((MvPolynomial.coeff (joinIdx α (Finsupp.single 0 k.val)) P : ℤ) : ℚ)
    have hP_decomp_raw : MvPolynomial.map (Int.castRingHom ℚ) P =
        ∑ k : Fin (dm + 1), embLeft (Pcoeff k) * embRight (MvPolynomial.X 0 ^ k.val) := by
      ext γ'
      rw [← joinIdx_split γ', MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
      set α := splitLeft γ'
      set β := splitRight γ'
      have hterm : ∀ k : Fin (dm + 1),
          MvPolynomial.coeff (joinIdx α β)
            (embLeft (Pcoeff k) * embRight (MvPolynomial.X 0 ^ k.val)) =
          if β 0 = k.val then MvPolynomial.coeff α (Pcoeff k) else 0 := by
        intro k
        rw [coeff_joinIdx_embLeft_mul_embRight]
        have hX : MvPolynomial.X (R := ℚ) (0 : Fin 1) ^ k.val =
            MvPolynomial.monomial (Finsupp.single 0 k.val) (1 : ℚ) := by
          rw [MvPolynomial.X_pow_eq_monomial]
        rw [hX, MvPolynomial.coeff_monomial]
        have hiff : Finsupp.single (0 : Fin 1) k.val = β ↔ β 0 = k.val := by
          constructor
          · intro h; have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h; simpa using this.symm
          · intro h; refine Finsupp.ext fun j => ?_; have hj : j = 0 := Fin.eq_zero j; subst hj; simp [h]
        by_cases h : β 0 = k.val
        · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
        · rw [if_neg (fun he => h (hiff.mp he)), if_neg h, mul_zero]
      simp only [hterm]
      by_cases hβle : β 0 ≤ dm
      · let k₀ : Fin (dm + 1) := ⟨β 0, by omega⟩
        rw [Finset.sum_eq_single k₀ (fun k _ hk => if_neg (fun h => hk (Fin.ext h.symm)))
          (fun h => absurd (Finset.mem_univ k₀) h), if_pos rfl]
        simp only [Pcoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hmem : α ∈ P.support.image splitLeft
        · rw [Finset.sum_eq_single α (fun a _ ha => if_neg ha) (fun h => absurd hmem h), if_pos rfl]
          have hβeq : Finsupp.single 0 k₀.val = β := by
            refine Finsupp.ext fun j => ?_; have hj : j = 0 := Fin.eq_zero j; subst hj; simp [k₀]
          rw [hβeq]; rfl
        · rw [Finset.sum_eq_zero (fun a ha => if_neg (fun h => hmem (by rwa [← h])))]
          have hnot : joinIdx α β ∉ P.support := fun h =>
            hmem (Finset.mem_image.mpr ⟨joinIdx α β, h, splitLeft_joinIdx α β⟩)
          have h0 := MvPolynomial.notMem_support_iff.mp hnot
          simp [h0]
      · rw [Finset.sum_eq_zero (fun k _ => if_neg (fun h => hβle (by omega)))]
        have hnot : joinIdx α β ∉ P.support := fun h => by
          have hle := hdeg (joinIdx α β) h (Fin.last (m + 1))
          simp only [joinIdx_last] at hle
          exact hβle hle
        have h0 := MvPolynomial.notMem_support_iff.mp hnot
        simp [h0]
    let Msub : Submodule ℚ (MvPolynomial (Fin (m + 1)) ℚ) :=
      Submodule.span ℚ (Set.range Pcoeff)
    have hfinM : Module.Finite ℚ Msub :=
      Module.Finite.span_of_finite ℚ (Set.finite_range Pcoeff)
    let r := Module.finrank ℚ Msub
    let b : Module.Basis (Fin r) ℚ Msub := Module.finBasis ℚ Msub
    have hr_le : r ≤ dm + 1 := by
      have hspan : Module.finrank ℚ Msub ≤ (Finset.univ.image Pcoeff).card := by
        simpa [Msub] using finrank_span_le_card (R := ℚ) (s := Set.range Pcoeff)
      exact hspan.trans (by simpa using (Finset.card_image_le (s := Finset.univ) (f := Pcoeff)))
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr0' : r = 0 := by omega
      have hsub_bot : Msub = ⊥ := Submodule.finrank_eq_zero.mp hr0'
      have hall0 : ∀ k : Fin (dm + 1), Pcoeff k = 0 := by
        intro k
        have hmem : Pcoeff k ∈ Msub := Submodule.subset_span (Set.mem_range_self k)
        rw [hsub_bot, Submodule.mem_bot] at hmem
        exact hmem
      have hP0 : MvPolynomial.map (Int.castRingHom ℚ) P = 0 := by
        rw [hP_decomp_raw]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hall0 k, map_zero, zero_mul]
      exact hP (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hP0))
    let u : Fin r → MvPolynomial (Fin (m + 1)) ℚ := fun t => (b t : MvPolynomial (Fin (m + 1)) ℚ)
    let ccoef : Fin (dm + 1) → Fin r → ℚ := fun k t =>
      b.repr ⟨Pcoeff k, Submodule.subset_span (Set.mem_range_self k)⟩ t
    let v : Fin r → MvPolynomial (Fin 1) ℚ := fun t =>
      ∑ k : Fin (dm + 1), MvPolynomial.C (ccoef k t) * MvPolynomial.X 0 ^ k.val
    have hu_li : LinearIndependent ℚ u :=
      b.linearIndependent.map' Msub.subtype (Submodule.ker_subtype Msub)
    have hv_li : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hgk : ∀ k : Fin (dm + 1), ∑ t : Fin r, g t * ccoef k t = 0 := by
        intro k
        have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 0 k.val)) hg
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
        have hterm : ∀ t : Fin r,
            MvPolynomial.coeff (Finsupp.single 0 k.val) (g t • v t) = g t * ccoef k t := by
          intro t
          rw [MvPolynomial.coeff_smul, smul_eq_mul]
          congr 1
          simp only [v, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single k (fun k' _ hk' => ?_) (fun h => absurd (Finset.mem_univ k) h)]
          · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial, if_pos rfl]
          · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial, if_neg]
            intro heq
            apply hk'
            ext
            have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq
            simpa using this
        simpa [hterm] using hcoeff
      let φ : Msub →ₗ[ℚ] ℚ := b.constr ℚ g
      have hφ_zero : ∀ x : Msub, φ x = 0 := by
        intro ⟨x, hx⟩
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨k, rfl⟩ := hy
          have hrep := (b.sum_repr ⟨Pcoeff k, Submodule.subset_span (Set.mem_range_self k)⟩).symm
          conv_lhs => rw [hrep]
          rw [map_sum]
          have : ∑ t : Fin r, φ (ccoef k t • b t) = ∑ t : Fin r, g t * ccoef k t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_smul, smul_eq_mul, Module.Basis.constr_basis, mul_comm]
          rw [this, hgk k]
        | zero => exact map_zero φ
        | add x y hx hy ihx ihy =>
          change φ (⟨x, hx⟩ + ⟨y, hy⟩) = 0
          rw [map_add, ihx, ihy, add_zero]
        | smul a x hx ihx =>
          change φ (a • ⟨x, hx⟩) = 0
          rw [map_smul, ihx, smul_zero]
      intro t
      have := hφ_zero (b t)
      simpa [φ] using this
    have hP_uv : MvPolynomial.map (Int.castRingHom ℚ) P =
        ∑ t : Fin r, embLeft (u t) * embRight (v t) := by
      rw [hP_decomp_raw]
      have hPk : ∀ k : Fin (dm + 1), Pcoeff k = ∑ t : Fin r, (ccoef k t) • u t := by
        intro k
        have h := (b.sum_repr ⟨Pcoeff k, Submodule.subset_span (Set.mem_range_self k)⟩).symm
        have hsub := congrArg Msub.subtype h
        rw [map_sum] at hsub
        simp only [map_smul, Submodule.subtype_apply] at hsub
        exact hsub
      calc ∑ k : Fin (dm + 1), embLeft (Pcoeff k) * embRight (MvPolynomial.X 0 ^ k.val)
          = ∑ k : Fin (dm + 1), ∑ t : Fin r,
              MvPolynomial.C (ccoef k t) * embLeft (u t) * embRight (MvPolynomial.X 0 ^ k.val) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hPk k, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [MvPolynomial.smul_eq_C_mul, map_mul]
            simp [embLeft, AlgHom.toRingHom_eq_coe]
        _ = ∑ t : Fin r, ∑ k : Fin (dm + 1),
              embLeft (u t) * (MvPolynomial.C (ccoef k t) * embRight (MvPolynomial.X 0 ^ k.val)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ t : Fin r, embLeft (u t) * embRight (v t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            simp [v, map_sum, map_mul, embRight, AlgHom.toRingHom_eq_coe]
    -- Step 2: Construct generalized Wronskian W over ℤ and factor W = embLeft U₀ * embRight V₀
    obtain ⟨α, hαord, hUdet⟩ := exists_generalized_wronskian_ne_zero r u hu_li
    have hVdet := wronskian_one_ne_zero v hv_li
    let M_int : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (m + 2)) ℤ) :=
      Matrix.of fun s t => divDeriv (joinIdx (α s) (Finsupp.single 0 t.val)) P
    let W : MvPolynomial (Fin (m + 2)) ℤ := M_int.det
    let Umat : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (m + 1)) ℚ) :=
      Matrix.of fun s k => divDeriv (α s) (u k)
    let Vmat : Matrix (Fin r) (Fin r) (MvPolynomial (Fin 1) ℚ) :=
      Matrix.of fun t k => divDeriv (Finsupp.single 0 t.val) (v k)
    have hWfac : MvPolynomial.map (Int.castRingHom ℚ) W = embLeft Umat.det * embRight Vmat.det := by
      rw [show W = M_int.det from rfl, RingHom.map_det]
      have hMprod : M_int.map (MvPolynomial.map (Int.castRingHom ℚ)) =
          (Umat.map embLeft) * (Vmat.map embRight).transpose := by
        ext s t
        simp only [Matrix.map_apply, M_int, Matrix.of_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Umat, Vmat]
        rw [divDeriv_map, hP_uv, divDeriv_sum]
        simp_rw [divDeriv_joinIdx_embLeft_mul_embRight]
      change (M_int.map (MvPolynomial.map (Int.castRingHom ℚ))).det = _
      rw [hMprod, Matrix.det_mul, Matrix.det_transpose]
      congr 1
      · exact (RingHom.map_det embLeft Umat).symm
      · exact (RingHom.map_det embRight Vmat).symm
    have hWne : W ≠ 0 := by
      intro h0
      have h0Q : MvPolynomial.map (Int.castRingHom ℚ) W = 0 := by rw [h0, map_zero]
      rw [hWfac] at h0Q
      have hembL : embLeft (m := m + 1) Umat.det ≠ 0 := fun h =>
        hUdet (MvPolynomial.rename_injective _ (Fin.castSucc_injective (m + 1))
          (by simpa [embLeft, AlgHom.toRingHom_eq_coe] using h))
      have hembR : embRight (m := m + 1) Vmat.det ≠ 0 := by
        intro h
        apply hVdet
        have hinj : Function.Injective (fun _ : Fin 1 => Fin.last (m + 1)) := fun a b _ =>
          (Fin.eq_zero a).trans (Fin.eq_zero b).symm
        exact MvPolynomial.rename_injective _ hinj
          (by simpa [embRight, AlgHom.toRingHom_eq_coe] using h)
      exact mul_ne_zero hembL hembR h0Q
    obtain ⟨U₀, V₀, hWUV, hU₀ne, hV₀ne⟩ := factor_int_split hWne hWfac
    -- Step 3: Degree and Height bounds on W, U₀, V₀
    have hM_deg : ∀ s t : Fin r, DegLe (M_int s t) d := fun s t => degLe_divDeriv hdeg _
    have hW_deg : DegLe W (fun j => r * d j) := by
      rw [show W = M_int.det from rfl, Matrix.det_apply]
      refine degLe_sum Finset.univ _ _ fun σ _ => ?_
      have hprod := degLe_prod Finset.univ (fun i : Fin r => M_int (σ i) i) d (fun i _ => hM_deg (σ i) i)
      simp only [Finset.card_univ, Fintype.card_fin] at hprod
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simpa [h1] using hprod
      · simpa [h1] using degLe_neg hprod
    obtain ⟨hU₀_deg, hV₀_deg⟩ := degLe_of_embLeft_mul_embRight hU₀ne hV₀ne (hWUV ▸ hW_deg)
    let T := ∏ j : Fin (m + 2), 2 ^ (d j)
    have hW_ht : polyHeight W ≤ (polyHeight P * T ^ 3) ^ r := by
      rw [show W = M_int.det from rfl, Matrix.det_apply]
      have hterm : ∀ σ : Equiv.Perm (Fin r),
          polyHeight ((Equiv.Perm.sign σ) • ∏ i : Fin r, M_int (σ i) i) ≤
            (T * (T * polyHeight P)) ^ r := by
        intro σ
        rw [polyHeight_units_smul]
        have h := polyHeight_prod_le Finset.univ (fun i : Fin r => M_int (σ i) i) d
          (T * polyHeight P) (fun i _ => hM_deg (σ i) i)
          (fun i _ => polyHeight_divDeriv_le hdeg _)
        simpa [T, Finset.card_univ, Fintype.card_fin] using h
      have hsum := (polyHeight_sum_le Finset.univ _).trans
        (Finset.sum_le_card_nsmul Finset.univ _ ((T * (T * polyHeight P)) ^ r) (fun σ _ => hterm σ))
      simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at hsum
      have hfac_le : r.factorial ≤ T ^ r := by
        have h1 : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
        have h2 : r ≤ T := by
          have hr1 : r ≤ 2 ^ dm := hr_le.trans Nat.lt_two_pow_self
          have h2T : 2 ^ dm ≤ T := by
            have hmem : Fin.last (m + 1) ∈ (Finset.univ : Finset (Fin (m + 2))) := Finset.mem_univ _
            have hdvd := Finset.dvd_prod_of_mem (fun j : Fin (m + 2) => 2 ^ (d j)) hmem
            have hTpos : 0 < T := Finset.prod_pos fun j _ => pow_pos (by omega) _
            exact Nat.le_of_dvd hTpos hdvd
          exact hr1.trans h2T
        exact h1.trans (Nat.pow_le_pow_left h2 r)
      calc polyHeight (∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ) • ∏ i : Fin r, M_int (σ i) i)
          ≤ r.factorial * (T * (T * polyHeight P)) ^ r := hsum
        _ ≤ T ^ r * (T * (T * polyHeight P)) ^ r := Nat.mul_le_mul_right _ hfac_le
        _ = (polyHeight P * T ^ 3) ^ r := by rw [← mul_pow]; congr 1; ring
    have hht_split : polyHeight U₀ * polyHeight V₀ = polyHeight W := by
      rw [hWUV, polyHeight_embLeft_mul_embRight]
    have hU₀_ht : polyHeight U₀ ≤ polyHeight W := by
      rw [← hht_split]
      exact Nat.le_mul_of_pos_right _ (polyHeight_pos_of_ne_zero hV₀ne)
    have hV₀_ht : polyHeight V₀ ≤ polyHeight W := by
      rw [← hht_split]
      exact Nat.le_mul_of_pos_left _ (polyHeight_pos_of_ne_zero hU₀ne)
    -- Step 4: Vanishing index of W is at least r * (η₀^2 / 8)
    have hratio_last : ∀ k : Fin (m + 1), (dm : ℝ) ≤ γ * (d k.castSucc : ℝ) :=
      ratio_chain hγ_pos.le hγ_le1 hrat
    have hM_van : ∀ s t : Fin r,
        VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) (M_int s t))
          (fun j => (p j : ℚ) / (q j : ℚ)) d (max 0 (η₀ / 2 - (t.val : ℝ) / (dm : ℝ))) := by
      intro s t
      have h1 : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) (M_int s t))
          (fun j => (p j : ℚ) / (q j : ℚ)) d
          (η₀ - ∑ j : Fin (m + 2), ((joinIdx (α s) (Finsupp.single 0 t.val)) j : ℝ) / (d j : ℝ)) := by
        simp only [M_int, Matrix.of_apply]
        rw [divDeriv_map]
        exact vanishesBelow_divDeriv hvan0 _
      have hα_sum : (∑ j : Fin (m + 1), (α s j : ℝ) / (d j.castSucc : ℝ)) ≤ γ := by
        have hdmR : (0 : ℝ) < dm := Nat.cast_pos.mpr (by omega)
        have hle1 : ∀ j : Fin (m + 1),
            (α s j : ℝ) / (d j.castSucc : ℝ) ≤ (α s j : ℝ) * (γ / (dm : ℝ)) := by
          intro j
          have hdjR : (0 : ℝ) < d j.castSucc := Nat.cast_pos.mpr (by have := hd j.castSucc; omega)
          rw [div_le_iff₀ hdjR]
          have hratj := hratio_last j
          have h1' : (α s j : ℝ) * (dm : ℝ) ≤ (α s j : ℝ) * (γ * (d j.castSucc : ℝ)) :=
            mul_le_mul_of_nonneg_left hratj (Nat.cast_nonneg _)
          have h2' : (α s j : ℝ) * (γ / (dm : ℝ)) * (d j.castSucc : ℝ) =
              ((α s j : ℝ) * (γ * (d j.castSucc : ℝ))) / (dm : ℝ) := by ring
          rw [h2', le_div_iff₀ hdmR]
          exact h1'
        calc (∑ j : Fin (m + 1), (α s j : ℝ) / (d j.castSucc : ℝ))
            ≤ ∑ j : Fin (m + 1), (α s j : ℝ) * (γ / (dm : ℝ)) :=
              Finset.sum_le_sum fun j _ => hle1 j
          _ = (∑ j : Fin (m + 1), (α s j : ℝ)) * (γ / (dm : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (s.val : ℝ) * (γ / (dm : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hγ_pos.le hdmR.le)
              exact_mod_cast hαord s
          _ ≤ (dm : ℝ) * (γ / (dm : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hγ_pos.le hdmR.le)
              have hs : s.val ≤ dm := by have := s.isLt; omega
              exact_mod_cast hs
          _ = γ := mul_div_cancel₀ γ hdmR.ne'
      have hjoin_sum : (∑ j : Fin (m + 2),
            ((joinIdx (α s) (Finsupp.single 0 t.val)) j : ℝ) / (d j : ℝ)) =
          (∑ j : Fin (m + 1), (α s j : ℝ) / (d j.castSucc : ℝ)) + (t.val : ℝ) / (dm : ℝ) := by
        rw [Fin.sum_univ_castSucc]
        simp [dm]
      by_cases hneg : η₀ / 2 - (t.val : ℝ) / (dm : ℝ) ≤ 0
      · rw [max_eq_left hneg]
        exact vanishesBelow_nonpos _ _ _ le_rfl
      · rw [max_eq_right (le_of_not_ge hneg)]
        refine vanishesBelow_of_le h1 ?_
        rw [hjoin_sum]
        linarith
    have hW_van : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) W)
        (fun j => (p j : ℚ) / (q j : ℚ)) d ((r : ℝ) * (η₀ ^ 2 / 8)) := by
      rw [show W = M_int.det from rfl, Matrix.det_apply, map_sum]
      refine vanishesBelow_sum Finset.univ _ _ _ _ fun σ _ => ?_
      have hprod_van : VanishesBelow (∏ i : Fin r, MvPolynomial.map (Int.castRingHom ℚ) (M_int (σ i) i))
          (fun j => (p j : ℚ) / (q j : ℚ)) d
          (∑ i : Fin r, max 0 (η₀ / 2 - (i.val : ℝ) / (dm : ℝ))) :=
        vanishesBelow_prod Finset.univ _ _ _ _ fun i _ => hM_van (σ i) i
      have hsum_ge : (r : ℝ) * (η₀ ^ 2 / 8) ≤
          ∑ i : Fin r, max 0 (η₀ / 2 - (i.val : ℝ) / (dm : ℝ)) := by
        have h := sum_max_sub_div_ge (θ := η₀ / 2) (by linarith) (by linarith) hdm_pos hr_pos hr_le
        have heq : (r : ℝ) * ((η₀ / 2) ^ 2 / 2) = (r : ℝ) * (η₀ ^ 2 / 8) := by ring
        linarith
      have hprod_van' := vanishesBelow_of_le hprod_van hsum_ge
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simpa [h1, map_prod] using hprod_van'
      · simpa [h1, map_prod] using vanishesBelow_neg hprod_van'
    have hW_van_scaled : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) W)
        (fun j => (p j : ℚ) / (q j : ℚ)) (fun j => r * d j) (η₀ ^ 2 / 8) := by
      have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (r : ℝ) * (η₀ ^ 2 / 8) / (r : ℝ) = η₀ ^ 2 / 8 := mul_div_cancel_left₀ _ hrR
      rw [← heq]
      exact (vanishesBelow_scale_weights (by omega : 0 < r)).mpr hW_van
    -- Step 5: Split W.map ℚ = embLeft (U₀.map ℚ) * embRight (V₀.map ℚ) and contradict IH or Base Case
    have hW_split_Q : MvPolynomial.map (Int.castRingHom ℚ) W =
        embLeft (MvPolynomial.map (Int.castRingHom ℚ) U₀) *
          embRight (MvPolynomial.map (Int.castRingHom ℚ) V₀) := by
      rw [hWUV, map_mul, embLeft_map, embRight_map]
    have hU₀Q_ne : MvPolynomial.map (Int.castRingHom ℚ) U₀ ≠ 0 := fun h0 =>
      hU₀ne (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
    have hV₀Q_ne : MvPolynomial.map (Int.castRingHom ℚ) V₀ ≠ 0 := fun h0 =>
      hV₀ne (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
    obtain ⟨θ₁, θ₂, _, _, hθsum, hU₀_van, hV₀_van⟩ :=
      vanishesBelow_mul_split hU₀Q_ne hV₀Q_ne (hW_split_Q ▸ hW_van_scaled)
    have hHge1 : (1 : ℝ) ≤ (polyHeight P : ℝ) := by exact_mod_cast polyHeight_pos_of_ne_zero hP
    have hTR : (T : ℝ) = ∏ i : Fin (m + 2), (2 : ℝ) ^ (d i) := by
      dsimp only [T]; push_cast; rfl
    have hTge1 : (1 : ℝ) ≤ (T : ℝ) := by
      rw [hTR]
      exact Finset.one_le_prod fun i _ => one_le_pow₀ (by norm_num)
    have hHTge1 : (1 : ℝ) ≤ (polyHeight P : ℝ) * (T : ℝ) := one_le_mul_of_one_le_of_one_le hHge1 hTge1
    by_cases hcase : η' ≤ θ₁
    · -- Contradict IH on U₀
      apply hIH U₀ (fun j => r * d j.castSucc) (fun j => p j.castSucc) (fun j => q j.castSucc)
        hU₀ne hU₀_deg
        (fun j => Nat.mul_pos (by omega) (by have := hd j.castSucc; omega))
        (fun j => hq j.castSucc)
        (fun j => hcop j.castSucc)
      · intro j
        have hj := hrat j.castSucc
        have hsucc : (j.castSucc).succ = j.succ.castSucc := rfl
        rw [hsucc] at hj
        push_cast
        have h1 : (d j.succ.castSucc : ℝ) ≤ γ' * (d j.castSucc.castSucc : ℝ) :=
          hj.trans (mul_le_mul_of_nonneg_right hγ_leγ' (Nat.cast_nonneg _))
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      · intro j
        have hprodU : (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc)) ≤ (T : ℝ) ^ r := by
          have h1 : (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc)) =
              (∏ i : Fin (m + 1), (2 : ℝ) ^ (d i.castSucc)) ^ r := by
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ => by rw [mul_comm, pow_mul]
          have hsub : (∏ i : Fin (m + 1), (2 : ℝ) ^ (d i.castSucc)) ≤ (T : ℝ) := by
            rw [hTR]
            conv_rhs => rw [Fin.prod_univ_castSucc]
            exact le_mul_of_one_le_right
              (Finset.prod_nonneg fun i _ => pow_nonneg (by norm_num) _)
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          rw [h1]
          exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => pow_nonneg (by norm_num) _) hsub r
        have hU_htR : (polyHeight U₀ : ℝ) ≤ ((polyHeight P : ℝ) * (T : ℝ) ^ 3) ^ r := by
          have h1 : polyHeight U₀ ≤ (polyHeight P * T ^ 3) ^ r := hU₀_ht.trans hW_ht
          exact_mod_cast h1
        have hbase : (polyHeight U₀ : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc)) ≤
            (((polyHeight P : ℝ) * (T : ℝ)) ^ 4) ^ r := by
          calc (polyHeight U₀ : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc))
              ≤ ((polyHeight P : ℝ) * (T : ℝ) ^ 3) ^ r * (T : ℝ) ^ r :=
                mul_le_mul hU_htR hprodU (Finset.prod_nonneg fun _ _ => pow_nonneg (by norm_num) _)
                  (pow_nonneg (by positivity) _)
            _ = ((polyHeight P : ℝ) * (T : ℝ) ^ 4) ^ r := by rw [← mul_pow]; congr 1; ring
            _ ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ 4) ^ r := by
                gcongr
                have hP4 : (polyHeight P : ℝ) ≤ (polyHeight P : ℝ) ^ 4 :=
                  le_self_pow₀ hHge1 (by omega)
                calc (polyHeight P : ℝ) * (T : ℝ) ^ 4
                    ≤ (polyHeight P : ℝ) ^ 4 * (T : ℝ) ^ 4 :=
                      mul_le_mul_of_nonneg_right hP4 (pow_nonneg (by linarith) _)
                  _ = ((polyHeight P : ℝ) * (T : ℝ)) ^ 4 := (mul_pow _ _ _).symm
        calc ((polyHeight U₀ : ℝ) * (∏ i : Fin (m + 1), (2 : ℝ) ^ (r * d i.castSucc))) ^ B'
            ≤ ((((polyHeight P : ℝ) * (T : ℝ)) ^ 4) ^ r) ^ B' := by gcongr
          _ = (((polyHeight P : ℝ) * (T : ℝ)) ^ (4 * B')) ^ r := by
              rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
          _ ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r := by
              gcongr
              exact le_max_left (4 * B') (3 * K)
          _ < ((q j.castSucc : ℝ) ^ (d j.castSucc)) ^ r := by
              gcongr
              simpa [← hTR] using hdom j.castSucc
          _ = (q j.castSucc : ℝ) ^ (r * d j.castSucc) := by rw [← pow_mul, mul_comm]
      · exact vanishesBelow_of_le hU₀_van hcase
    · -- Contradict Base Case on V₀
      have hθ₂ : η' ≤ θ₂ := by dsimp only [η'] at *; linarith
      have h1 : q (Fin.last (m + 1)) ^ ⌈η' * ((r * dm : ℕ) : ℝ)⌉₊ ≤ polyHeight V₀ :=
        roth_lemma_one_bound hV₀ne hV₀_deg (Nat.mul_pos (by omega) hdm_pos)
          (hq (Fin.last (m + 1))) (hcop (Fin.last (m + 1))) hη'_pos
          (vanishesBelow_of_le hV₀_van hθ₂)
      have hK_ge : 1 ≤ η' * (K : ℝ) := by
        have hceil : 1 / η' ≤ (⌈1 / η'⌉₊ : ℝ) := Nat.le_ceil (1 / η')
        have hle : (⌈1 / η'⌉₊ : ℝ) ≤ (K : ℝ) := by
          dsimp only [K]; push_cast; linarith
        have := (div_le_iff₀ hη'_pos).mp (hceil.trans hle)
        linarith
      set k := ⌈η' * ((r * dm : ℕ) : ℝ)⌉₊
      have hrdk : r * dm ≤ K * k := by
        have hk : η' * ((r * dm : ℕ) : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
        have hR : ((r * dm : ℕ) : ℝ) ≤ (K : ℝ) * (k : ℝ) := by
          calc ((r * dm : ℕ) : ℝ) = 1 * ((r * dm : ℕ) : ℝ) := (one_mul _).symm
            _ ≤ (η' * (K : ℝ)) * ((r * dm : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hK_ge (Nat.cast_nonneg _)
            _ = (K : ℝ) * (η' * ((r * dm : ℕ) : ℝ)) := by ring
            _ ≤ (K : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
        exact_mod_cast hR
      have hqm_ge1 : (1 : ℝ) ≤ (q (Fin.last (m + 1)) : ℝ) := by
        exact_mod_cast hq (Fin.last (m + 1))
      have hV_htR : (polyHeight V₀ : ℝ) ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ 3) ^ r := by
        have h1' : (polyHeight V₀ : ℝ) ≤ ((polyHeight P : ℝ) * (T : ℝ) ^ 3) ^ r := by
          exact_mod_cast hV₀_ht.trans hW_ht
        refine h1'.trans ?_
        gcongr
        have hP3 : (polyHeight P : ℝ) ≤ (polyHeight P : ℝ) ^ 3 :=
          le_self_pow₀ hHge1 (by omega)
        calc (polyHeight P : ℝ) * (T : ℝ) ^ 3
            ≤ (polyHeight P : ℝ) ^ 3 * (T : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hP3 (pow_nonneg (by linarith) _)
          _ = ((polyHeight P : ℝ) * (T : ℝ)) ^ 3 := (mul_pow _ _ _).symm
      have hupper : (q (Fin.last (m + 1)) : ℝ) ^ (r * dm) ≤
          (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r := by
        calc (q (Fin.last (m + 1)) : ℝ) ^ (r * dm)
            ≤ (q (Fin.last (m + 1)) : ℝ) ^ (K * k) := pow_le_pow_right₀ hqm_ge1 hrdk
          _ = ((q (Fin.last (m + 1)) : ℝ) ^ k) ^ K := by rw [mul_comm, pow_mul]
          _ ≤ (polyHeight V₀ : ℝ) ^ K := by gcongr; exact_mod_cast h1
          _ ≤ ((((polyHeight P : ℝ) * (T : ℝ)) ^ 3) ^ r) ^ K := by gcongr
          _ = (((polyHeight P : ℝ) * (T : ℝ)) ^ (3 * K)) ^ r := by
              rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
          _ ≤ (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r := by
              gcongr
              exact le_max_right (4 * B') (3 * K)
      have hlower : (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r <
          (q (Fin.last (m + 1)) : ℝ) ^ (r * dm) := by
        calc (((polyHeight P : ℝ) * (T : ℝ)) ^ B) ^ r
            < ((q (Fin.last (m + 1)) : ℝ) ^ dm) ^ r := by
              gcongr
              simpa [← hTR, dm] using hdom (Fin.last (m + 1))
          _ = (q (Fin.last (m + 1)) : ℝ) ^ (r * dm) := by rw [← pow_mul, mul_comm]
      exact not_lt_of_ge hupper hlower

end RothPart2

namespace RothPart3

open Finset RothPart1 RothPart2

-- ### 1. Integer Power Representation for Algebraic Real Numbers

private lemma alg_pow_repr {α : ℝ} {f : Polynomial ℤ} (hD : 2 ≤ f.natDegree)
    (hroot : Polynomial.aeval α f = 0) :
    let D := f.natDegree
    let a₀ := f.leadingCoeff
    let Hf := 1 + ∑ k ∈ Finset.range (D + 1), (f.coeff k).natAbs
    ∀ n : ℕ, ∃ c : Fin D → ℤ,
      (a₀ : ℝ) ^ n * α ^ n = ∑ t : Fin D, (c t : ℝ) * α ^ t.val ∧
      ∀ t : Fin D, (c t).natAbs ≤ Hf ^ n := by
  intro D a₀ Hf n
  have hDpos : 0 < D := by omega
  have hlead_eq : (a₀ : ℝ) * α ^ D = - ∑ t : Fin D, (f.coeff t.val : ℝ) * α ^ t.val := by
    have hev : Polynomial.aeval α f = ∑ k ∈ Finset.range (D + 1), (f.coeff k : ℝ) * α ^ k := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self D)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    rw [Finset.sum_range_succ] at hev
    have hsum_fin : ∑ k ∈ Finset.range D, (f.coeff k : ℝ) * α ^ k =
        ∑ t : Fin D, (f.coeff t.val : ℝ) * α ^ t.val :=
      (Fin.sum_univ_eq_sum_range (fun k => (f.coeff k : ℝ) * α ^ k) D).symm
    rw [hsum_fin] at hev
    have ha0 : f.coeff D = a₀ := rfl
    rw [ha0] at hev
    linarith
  have hcoeff_pair : ∀ t : Fin D, a₀.natAbs + (f.coeff t.val).natAbs ≤ Hf := by
    intro t
    have htne : t.val ≠ D := ne_of_lt t.isLt
    have hsub : ({D, t.val} : Finset ℕ) ⊆ Finset.range (D + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hsum_le : ∑ k ∈ ({D, t.val} : Finset ℕ), (f.coeff k).natAbs ≤
        ∑ k ∈ Finset.range (D + 1), (f.coeff k).natAbs :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair htne.symm] at hsum_le
    change (f.coeff D).natAbs + (f.coeff t.val).natAbs ≤ Hf
    omega
  induction n with
  | zero =>
    refine ⟨fun t => if t.val = 0 then 1 else 0, ?_, ?_⟩
    · rw [pow_zero, pow_zero, one_mul]
      let t0 : Fin D := ⟨0, hDpos⟩
      rw [Finset.sum_eq_single t0 (fun t _ ht => by
        have h0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
        simp [h0]) (fun h => absurd (Finset.mem_univ t0) h)]
      simp [t0]
    · intro t
      dsimp only
      split_ifs <;> simp
  | succ n ih =>
    obtain ⟨c, hceq, hcbd⟩ := ih
    let tLast : Fin D := ⟨D - 1, by omega⟩
    let c' : Fin D → ℤ := fun t =>
      (if ht : 0 < t.val then a₀ * c ⟨t.val - 1, by omega⟩ else 0) -
        c tLast * f.coeff t.val
    refine ⟨c', ?_, ?_⟩
    · have hmul : (a₀ : ℝ) ^ (n + 1) * α ^ (n + 1) =
          ((a₀ : ℝ) * α) * ((a₀ : ℝ) ^ n * α ^ n) := by ring
      rw [hmul, hceq, Finset.mul_sum]
      have hsplit : ∑ t : Fin D, (a₀ : ℝ) * α * ((c t : ℝ) * α ^ t.val) =
          (∑ t ∈ Finset.univ.erase tLast, (a₀ : ℝ) * (c t : ℝ) * α ^ (t.val + 1)) +
          (c tLast : ℝ) * ((a₀ : ℝ) * α ^ D) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ tLast)]
        rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => by ring
        · have hD1 : tLast.val + 1 = D := by simp [tLast]; omega
          calc (a₀ : ℝ) * α * ((c tLast : ℝ) * α ^ tLast.val)
              = (c tLast : ℝ) * ((a₀ : ℝ) * (α ^ tLast.val * α)) := by ring
            _ = (c tLast : ℝ) * ((a₀ : ℝ) * α ^ (tLast.val + 1)) := by rw [pow_succ]
            _ = (c tLast : ℝ) * ((a₀ : ℝ) * α ^ D) := by rw [hD1]
      rw [hsplit, hlead_eq]
      have hshift : ∑ t : Fin D,
            ((if ht : 0 < t.val then a₀ * c ⟨t.val - 1, by omega⟩ else 0 : ℤ) : ℝ) * α ^ t.val =
          ∑ t ∈ Finset.univ.erase tLast, (a₀ : ℝ) * (c t : ℝ) * α ^ (t.val + 1) := by
        let t0 : Fin D := ⟨0, hDpos⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t0)]
        have h0val : ((if ht : 0 < t0.val then a₀ * c ⟨t0.val - 1, by omega⟩ else 0 : ℤ) : ℝ) *
            α ^ t0.val = 0 := by simp [t0]
        rw [h0val, zero_add]
        refine Finset.sum_bij (fun (t : Fin D) (ht : t ∈ Finset.univ.erase t0) =>
            (⟨t.val - 1, by omega⟩ : Fin D)) ?_ ?_ ?_ ?_
        · intro t ht
          have htne : t ≠ t0 := (Finset.mem_erase.mp ht).1
          have htpos : 0 < t.val := Nat.pos_of_ne_zero fun h => htne (Fin.ext h)
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [tLast] at hv
          omega
        · intro t₁ ht₁ t₂ ht₂ heq
          have h1 : 0 < t₁.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp ht₁).1 (Fin.ext h)
          have h2 : 0 < t₂.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp ht₂).1 (Fin.ext h)
          have hv := congrArg Fin.val heq
          dsimp at hv
          exact Fin.ext (by omega)
        · intro s hs
          have hsne : s ≠ tLast := (Finset.mem_erase.mp hs).1
          have hslt : s.val + 1 < D := by
            have := s.isLt
            by_contra hge
            apply hsne
            exact Fin.ext (by dsimp [tLast]; omega)
          refine ⟨⟨s.val + 1, hslt⟩, Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp [t0] at this; omega, Finset.mem_univ _⟩, ?_⟩
          exact Fin.ext (by simp)
        · intro t ht
          have htpos : 0 < t.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
          rw [dif_pos htpos, Int.cast_mul]
          have hsub : t.val - 1 + 1 = t.val := Nat.sub_add_cancel htpos
          rw [hsub]
      calc (∑ t ∈ Finset.univ.erase tLast, (a₀ : ℝ) * (c t : ℝ) * α ^ (t.val + 1)) +
              (c tLast : ℝ) * -∑ t : Fin D, (f.coeff t.val : ℝ) * α ^ t.val
          = (∑ t : Fin D,
              ((if ht : 0 < t.val then a₀ * c ⟨t.val - 1, by omega⟩ else 0 : ℤ) : ℝ) * α ^ t.val) -
            (∑ t : Fin D, ((c tLast * f.coeff t.val : ℤ) : ℝ) * α ^ t.val) := by
            rw [hshift, mul_neg, ← sub_eq_add_neg, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ => by push_cast; ring
        _ = ∑ t : Fin D, (c' t : ℝ) * α ^ t.val := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => by
              simp only [c', Int.cast_sub]
              ring
    · intro t
      dsimp only [c']
      have hsub := Int.natAbs_sub_le
        (if ht : 0 < t.val then a₀ * c ⟨t.val - 1, by omega⟩ else 0)
        (c tLast * f.coeff t.val)
      have h1 : (if ht : 0 < t.val then a₀ * c ⟨t.val - 1, by omega⟩ else 0).natAbs ≤
          a₀.natAbs * Hf ^ n := by
        split_ifs
        · rw [Int.natAbs_mul]
          exact Nat.mul_le_mul_left _ (hcbd _)
        · simp
      have h2 : (c tLast * f.coeff t.val).natAbs ≤ (f.coeff t.val).natAbs * Hf ^ n := by
        rw [Int.natAbs_mul, mul_comm]
        exact Nat.mul_le_mul_left _ (hcbd tLast)
      calc ((if ht : 0 < t.val then a₀ * c ⟨t.val - 1, by omega⟩ else 0) -
              c tLast * f.coeff t.val).natAbs
          ≤ a₀.natAbs * Hf ^ n + (f.coeff t.val).natAbs * Hf ^ n := hsub.trans (Nat.add_le_add h1 h2)
        _ = (a₀.natAbs + (f.coeff t.val).natAbs) * Hf ^ n := (Nat.add_mul _ _ _).symm
        _ ≤ Hf * Hf ^ n := Nat.mul_le_mul_right _ (hcoeff_pair t)
        _ = Hf ^ (n + 1) := (pow_succ' Hf n).symm

-- ### 2. Auxiliary Polynomial Construction via Siegel + Chebyshev

private lemma exists_aux_poly {α : ℝ} {f : Polynomial ℤ} (hf : f ≠ 0) (hD : 2 ≤ f.natDegree)
    (hroot : Polynomial.aeval α f = 0) :
    let D := f.natDegree
    let m := 2048 * D
    let Hf := 1 + ∑ k ∈ Finset.range (D + 1), (f.coeff k).natAbs
    ∀ (d : Fin m → ℕ), (∀ j, 1 ≤ d j) →
      ∃ P : MvPolynomial (Fin m) ℤ,
        P ≠ 0 ∧
        DegLe P d ∧
        polyHeight P ≤ (12 * Hf) ^ (∑ j : Fin m, d j) ∧
        VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => α) d
          ((1 / 2 - 1 / 64 : ℝ) * (m : ℝ)) := by
  classical
  intro D m Hf d hd
  let a₀ := f.leadingCoeff
  have ha0ne : a₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have ha0le : a₀.natAbs ≤ Hf := by
    have hmem : D ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_self D)
    have hle : (f.coeff D).natAbs ≤ ∑ k ∈ Finset.range (D + 1), (f.coeff k).natAbs :=
      Finset.single_le_sum (f := fun k => (f.coeff k).natAbs) (fun _ _ => Nat.zero_le _) hmem
    change (f.coeff D).natAbs ≤ Hf
    omega
  have hHfpos : 1 ≤ Hf := by omega
  let Box : Finset (Fin m → ℕ) := Fintype.piFinset fun j => Finset.range (d j + 1)
  let Low : Finset (Fin m → ℕ) :=
    Box.filter fun γ => ∑ j : Fin m, (γ j : ℝ) / (d j : ℝ) ≤ (1 / 2 - 1 / 64 : ℝ) * (m : ℝ)
  let N := Box.card
  let M := Low.card * D
  have hNpos : 0 < N := by
    dsimp only [N, Box]
    rw [Fintype.card_piFinset]
    exact Finset.prod_pos fun j _ => by simp
  have hcheb := chebyshev_grid_tail d (fun j => by have := hd j; omega) (by norm_num : (0 : ℝ) < 1 / 64)
  have h2MN : 2 * M ≤ N := by
    have hR : ((2 * M : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hm_eq : (4 : ℝ) * (1 / 64 : ℝ) ^ 2 * (m : ℝ) = 2 * (D : ℝ) := by
        dsimp only [m]; push_cast; ring
      have h1 : (Low.card : ℝ) * (2 * (D : ℝ)) ≤ (Box.card : ℝ) := by
        rw [← hm_eq]
        exact hcheb
      dsimp only [M, N]
      push_cast
      linarith
    exact_mod_cast hR
  let S := ∑ j : Fin m, d j
  have hSpos : 1 ≤ S := by
    have hle : d ⟨0, by dsimp [m]; omega⟩ ≤ S :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact le_trans (hd _) hle
  have hpow_repr := alg_pow_repr hD hroot
  choose c hceq hcbd using hpow_repr
  -- Bijections between `Fin N` and `Box`, and between `Fin M` and `Low × Fin D`
  let eBox : Fin N ≃ {β // β ∈ Box} := (Fintype.equivFinOfCardEq (Fintype.card_coe Box)).symm
  let eRow : Fin M ≃ {γ // γ ∈ Low} × Fin D :=
    (Fintype.equivFinOfCardEq (by simp [M, Fintype.card_prod, Fintype.card_coe])).symm
  let L : Fin M → Fin N → ℤ := fun i j =>
    let γ := (eRow i).1.1
    let t := (eRow i).2
    let β := (eBox j).1
    let e := ∑ k : Fin m, (β k - γ k)
    (∏ k : Fin m, (Nat.choose (β k) (γ k) : ℤ)) * a₀ ^ (S - e) * c e t
  have hLbd : ∀ i j, (L i j).natAbs ≤ (2 * Hf) ^ S := by
    intro i j
    dsimp only [L]
    set γ := (eRow i).1.1
    set t := (eRow i).2
    set β := (eBox j).1
    set e := ∑ k : Fin m, (β k - γ k)
    have hβle : ∀ k : Fin m, β k ≤ d k := fun k =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (eBox j).2 k))
    have heS : e ≤ S := Finset.sum_le_sum fun k _ => (Nat.sub_le _ _).trans (hβle k)
    have hbin : (∏ k : Fin m, (Nat.choose (β k) (γ k) : ℤ)).natAbs ≤ 2 ^ S := by
      have hcast : (∏ k : Fin m, (Nat.choose (β k) (γ k) : ℤ)).natAbs =
          ∏ k : Fin m, Nat.choose (β k) (γ k) := by
        rw [← Nat.cast_prod, Int.natAbs_natCast]
      rw [hcast]
      calc ∏ k : Fin m, Nat.choose (β k) (γ k)
          ≤ ∏ k : Fin m, 2 ^ (d k) :=
            Finset.prod_le_prod' fun k _ =>
              (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) (hβle k))
        _ = 2 ^ S := by rw [Finset.prod_pow_eq_pow_sum]
    have ha0pow : (a₀ ^ (S - e)).natAbs * (c e t).natAbs ≤ Hf ^ S := by
      rw [Int.natAbs_pow]
      calc a₀.natAbs ^ (S - e) * (c e t).natAbs
          ≤ Hf ^ (S - e) * Hf ^ e := Nat.mul_le_mul (Nat.pow_le_pow_left ha0le _) (hcbd e t)
        _ = Hf ^ (S - e + e) := (pow_add Hf _ _).symm
        _ = Hf ^ S := by rw [Nat.sub_add_cancel heS]
    rw [Int.natAbs_mul, Int.natAbs_mul, mul_assoc]
    calc (∏ k : Fin m, (Nat.choose (β k) (γ k) : ℤ)).natAbs *
            ((a₀ ^ (S - e)).natAbs * (c e t).natAbs)
        ≤ 2 ^ S * Hf ^ S := Nat.mul_le_mul hbin ha0pow
      _ = (2 * Hf) ^ S := (mul_pow 2 Hf S).symm
  obtain ⟨x, hxne, hxbd, hxeq⟩ := siegel_lemma_half L ((2 * Hf) ^ S) hNpos h2MN hLbd
  let P : MvPolynomial (Fin m) ℤ :=
    ∑ j : Fin N, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (eBox j).1) (x j)
  have hPcoeff : ∀ γ : Fin m →₀ ℕ, MvPolynomial.coeff γ P =
      if h : (γ : Fin m → ℕ) ∈ Box then x (eBox.symm ⟨γ, h⟩) else 0 := by
    intro γ
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hmem : (γ : Fin m → ℕ) ∈ Box
    · rw [dif_pos hmem]
      let j₀ : Fin N := eBox.symm ⟨γ, hmem⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hj => if_neg (fun heq => hj (by
        apply eBox.injective
        ext k
        have := congrArg (fun f : Fin m →₀ ℕ => f k) heq
        simpa [j₀] using this))) (fun h => absurd (Finset.mem_univ j₀) h)]
      have heq : Finsupp.equivFunOnFinite.symm (eBox j₀).1 = γ := by
        ext k; simp [j₀]
      rw [if_pos heq]
    · rw [dif_neg hmem]
      refine Finset.sum_eq_zero fun j _ => if_neg fun heq => hmem ?_
      have hfun : (γ : Fin m → ℕ) = (eBox j).1 := by
        funext k
        have := congrArg (fun f : Fin m →₀ ℕ => f k) heq
        simpa using this.symm
      rw [hfun]
      exact (eBox j).2
  have hPne : P ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hxne
    intro h0
    apply hj₀
    have hc := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (eBox j₀).1)) h0
    rw [MvPolynomial.coeff_zero, hPcoeff] at hc
    have hmem : ((Finsupp.equivFunOnFinite.symm (eBox j₀).1 : Fin m →₀ ℕ) : Fin m → ℕ) ∈ Box :=
      (eBox j₀).2
    rw [dif_pos hmem] at hc
    have heq : eBox.symm ⟨((Finsupp.equivFunOnFinite.symm (eBox j₀).1 : Fin m →₀ ℕ) : Fin m → ℕ), hmem⟩ = j₀ := by
      apply eBox.injective
      ext k
      simp
    rw [heq] at hc
    exact hc
  have hPdeg : DegLe P d := by
    intro γ hγ k
    rw [MvPolynomial.mem_support_iff, hPcoeff] at hγ
    by_cases hmem : (γ : Fin m → ℕ) ∈ Box
    · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hmem k))
    · rw [dif_neg hmem] at hγ; exact absurd rfl hγ
  have hPht : polyHeight P ≤ (12 * Hf) ^ S := by
    rw [polyHeight_le_iff]
    intro γ
    rw [hPcoeff]
    split_ifs with hmem
    · have hNle : N ≤ 2 ^ S := by
        dsimp only [N, Box]
        rw [Fintype.card_piFinset]
        calc ∏ j : Fin m, (Finset.range (d j + 1)).card
            = ∏ j : Fin m, (d j + 1) := by simp
          _ ≤ ∏ j : Fin m, 2 ^ (d j) := Finset.prod_le_prod' fun j _ => Nat.lt_two_pow_self
          _ = 2 ^ S := by rw [Finset.prod_pow_eq_pow_sum]
      calc (x (eBox.symm ⟨γ, hmem⟩)).natAbs
          ≤ 2 * N * (2 * Hf) ^ S + 1 := hxbd _
        _ ≤ 2 * 2 ^ S * (2 * Hf) ^ S + (4 * Hf) ^ S := by
            refine Nat.add_le_add ?_ (Nat.one_le_pow S (4 * Hf) (by omega))
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hNle)
        _ = 3 * (4 * Hf) ^ S := by
            have h1 : 2 ^ S * (2 * Hf) ^ S = (4 * Hf) ^ S := by rw [← mul_pow]; ring_nf
            rw [mul_assoc, h1]; ring
        _ ≤ 3 ^ S * (4 * Hf) ^ S :=
            Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 3)
        _ = (12 * Hf) ^ S := by rw [← mul_pow]; ring_nf
    · simp
  have hPvan : VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => α) d
      ((1 / 2 - 1 / 64 : ℝ) * (m : ℝ)) := by
    intro γ hγlt
    by_cases hbox : (γ : Fin m → ℕ) ∈ Box
    · have hlow : (γ : Fin m → ℕ) ∈ Low :=
        Finset.mem_filter.mpr ⟨hbox, hγlt.le⟩
      have ha0R : (a₀ : ℝ) ^ S ≠ 0 := pow_ne_zero S (Int.cast_ne_zero.mpr ha0ne)
      suffices hmul0 : (a₀ : ℝ) ^ S *
          MvPolynomial.eval (fun _ => α) (divDeriv γ (MvPolynomial.map (Int.castRingHom ℝ) P)) = 0 from
        (mul_eq_zero.mp hmul0).resolve_left ha0R
      dsimp only [P]
      rw [← divDeriv_map, divDeriv_sum, map_sum, map_sum, Finset.mul_sum]
      have hterm : ∀ j : Fin N,
          (a₀ : ℝ) ^ S * MvPolynomial.eval (fun _ => α)
            (MvPolynomial.map (Int.castRingHom ℝ)
              (divDeriv γ (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (eBox j).1) (x j)))) =
          ∑ t : Fin D, ((L (eRow.symm (⟨γ, hlow⟩, t)) j * x j : ℤ) : ℝ) * α ^ t.val := by
        intro j
        set β := (eBox j).1
        set βf : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm β
        have hβle : ∀ k : Fin m, β k ≤ d k := fun k =>
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (eBox j).2 k))
        rw [divDeriv_monomial]
        split_ifs with hle
        · rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
          have hcast_c : (Int.castRingHom ℝ) ((∏ k : Fin m, (Nat.choose (βf k) (γ k) : ℤ)) * x j) =
              (∏ k : Fin m, (Nat.choose (β k) (γ k) : ℝ)) * (x j : ℝ) := by
            simp only [map_mul, map_prod, eq_intCast, Int.cast_natCast]
            rfl
          have hprod_pow : (βf - γ).prod (fun (_ : Fin m) k => α ^ k) =
              α ^ (∑ k : Fin m, (β k - γ k)) := by
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_pow_eq_pow_sum]
            rfl
          rw [hcast_c, hprod_pow]
          set e := ∑ k : Fin m, (β k - γ k)
          have heS : e ≤ S := Finset.sum_le_sum fun k _ => (Nat.sub_le _ _).trans (hβle k)
          have ha_split : (a₀ : ℝ) ^ S * α ^ e =
              (a₀ : ℝ) ^ (S - e) * ((a₀ : ℝ) ^ e * α ^ e) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel heS]
          calc (a₀ : ℝ) ^ S * ((∏ k : Fin m, (Nat.choose (β k) (γ k) : ℝ)) * (x j : ℝ) * α ^ e)
              = (∏ k : Fin m, (Nat.choose (β k) (γ k) : ℝ)) * (x j : ℝ) *
                  ((a₀ : ℝ) ^ (S - e) * ((a₀ : ℝ) ^ e * α ^ e)) := by
                rw [← ha_split]; ring
            _ = (∏ k : Fin m, (Nat.choose (β k) (γ k) : ℝ)) * (x j : ℝ) *
                  ((a₀ : ℝ) ^ (S - e) * ∑ t : Fin D, (c e t : ℝ) * α ^ t.val) := by
                rw [(hceq e)]
            _ = ∑ t : Fin D, ((L (eRow.symm (⟨γ, hlow⟩, t)) j * x j : ℤ) : ℝ) * α ^ t.val := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                have hrow : eRow (eRow.symm (⟨γ, hlow⟩, t)) = (⟨γ, hlow⟩, t) := eRow.apply_symm_apply _
                simp only [L, hrow, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
                ring
        · rw [map_zero, map_zero, mul_zero]
          symm
          refine Finset.sum_eq_zero fun t _ => ?_
          have hex : ∃ k : Fin m, β k < γ k := by
            by_contra hall
            push Not at hall
            exact hle fun k => hall k
          obtain ⟨k₀, hk₀⟩ := hex
          have hchoose0 : Nat.choose ((eBox j).1 k₀) (γ k₀) = 0 := Nat.choose_eq_zero_of_lt hk₀
          have hprod0 : (∏ k : Fin m, (Nat.choose ((eBox j).1 k) (γ k) : ℤ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hchoose0])
          have hrow : eRow (eRow.symm (⟨γ, hlow⟩, t)) = (⟨γ, hlow⟩, t) := eRow.apply_symm_apply _
          dsimp only [L]
          rw [hrow, hprod0]
          simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [← Finset.sum_mul]
      have h0 := hxeq (eRow.symm (⟨γ, hlow⟩, t))
      have h0R : (∑ j : Fin N, ((L (eRow.symm (⟨γ, hlow⟩, t)) j * x j : ℤ) : ℝ)) = 0 := by
        exact_mod_cast h0
      rw [h0R, zero_mul]
    · have hex : ∃ k : Fin m, d k < γ k := by
        by_contra hall
        push Not at hall
        exact hbox (Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (Nat.lt_succ_of_le (hall k)))
      obtain ⟨k₀, hk₀⟩ := hex
      have hdiv0 : divDeriv γ (MvPolynomial.map (Int.castRingHom ℝ) P) = 0 := by
        ext ν
        rw [coeff_divDeriv, MvPolynomial.coeff_zero, MvPolynomial.coeff_map]
        have hnot : ν + γ ∉ P.support := fun hmem => by
          have hle := hPdeg (ν + γ) hmem k₀
          simp only [Finsupp.add_apply] at hle
          omega
        simp [MvPolynomial.notMem_support_iff.mp hnot]
      rw [hdiv0, map_zero]
  exact ⟨P, hPne, hPdeg, hPht, hPvan⟩

-- ### 3. Clearing Denominators for `eval (p/q) Q`

private lemma denom_clear_eval {m : ℕ} (Q : MvPolynomial (Fin m) ℤ) (d : Fin m → ℕ)
    (hdeg : DegLe Q d) (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ j, 0 < q j) :
    ∃ Z : ℤ,
      ((Z : ℚ)) = (∏ j : Fin m, (q j : ℚ) ^ (d j)) *
        MvPolynomial.eval (fun j => (p j : ℚ) / (q j : ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) Q) := by
  refine ⟨∑ γ ∈ Q.support, MvPolynomial.coeff γ Q *
      ∏ j : Fin m, (p j) ^ (γ j) * (q j : ℤ) ^ (d j - γ j), ?_⟩
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq', Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hprod : (∏ j : Fin m, (q j : ℚ) ^ (d j)) *
      (∏ j : Fin m, ((p j : ℚ) / (q j : ℚ)) ^ (γ j)) =
      ∏ j : Fin m, (p j : ℚ) ^ (γ j) * (q j : ℚ) ^ (d j - γ j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hle : γ j ≤ d j := hdeg γ hγ j
    have hqne : (q j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq j; omega)
    rw [div_pow, show d j = γ j + (d j - γ j) from (Nat.add_sub_of_le hle).symm, pow_add]
    field_simp [hqne]
    rw [Nat.add_sub_cancel_left, mul_comm]
  calc ((MvPolynomial.coeff γ Q : ℤ) : ℚ) *
          ∏ j : Fin m, (p j : ℚ) ^ (γ j) * (q j : ℚ) ^ (d j - γ j)
      = ((MvPolynomial.coeff γ Q : ℤ) : ℚ) *
          ((∏ j : Fin m, (q j : ℚ) ^ (d j)) * (∏ j : Fin m, ((p j : ℚ) / (q j : ℚ)) ^ (γ j))) := by
        rw [hprod]
    _ = (∏ j : Fin m, (q j : ℚ) ^ (d j)) *
          ((Int.castRingHom ℚ) (MvPolynomial.coeff γ Q) *
            ∏ j : Fin m, ((p j : ℚ) / (q j : ℚ)) ^ (γ j)) := by
        simp only [Int.coe_castRingHom]; ring

-- ### 3b. Taylor Vanishing Bound at `(p_j / q_j)`

private lemma taylor_vanish_at_pq {m' : ℕ} {α : ℝ} {Hf : ℕ} {L : ℝ}
    {P : MvPolynomial (Fin (m' + 1)) ℤ} {d : Fin (m' + 1) → ℕ}
    {p : Fin (m' + 1) → ℤ} {q : Fin (m' + 1) → ℕ}
    (hHf1 : 1 ≤ Hf) (hLpos : 0 < L)
    (hP_deg : DegLe P d)
    (hP_ht : polyHeight P ≤ (12 * Hf) ^ (∑ j : Fin (m' + 1), d j))
    (hP_van : VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => α) d
      ((1 / 2 - 1 / 64 : ℝ) * ((m' + 1 : ℕ) : ℝ)))
    (hd_ge1 : ∀ j : Fin (m' + 1), 1 ≤ d j)
    (hq_ge2 : ∀ j : Fin (m' + 1), 2 ≤ q j)
    (happrox : ∀ j : Fin (m' + 1), |α - (p j : ℝ) / (q j : ℝ)| ^ 4 * (q j : ℝ) ^ 9 < 1)
    (hd_log_le : ∀ j : Fin (m' + 1), (d j : ℝ) * Real.log (q j : ℝ) ≤ L)
    (hd_log_ge : ∀ j : Fin (m' + 1), (256 / 257 : ℝ) * L ≤ (d j : ℝ) * Real.log (q j : ℝ))
    (hS_le : ((∑ j : Fin (m' + 1), d j : ℕ) : ℝ) ≤
      ((m' + 1 : ℕ) : ℝ) * L / Real.log (q 0 : ℝ))
    (hlog_q0_pos : 0 < Real.log (q 0 : ℝ))
    (hlog_C1_lt : 40 * Real.log (((192 * Hf : ℕ) : ℝ) * (1 + |α|)) < Real.log (q 0 : ℝ)) :
    VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
      (fun j => (p j : ℚ) / (q j : ℚ)) d (1 / 64 : ℝ) := by
  classical
  set S := ∑ j : Fin (m' + 1), d j
  set mR : ℝ := ((m' + 1 : ℕ) : ℝ)
  set C_1 : ℝ := ((192 * Hf : ℕ) : ℝ) * (1 + |α|)
  have hmR_ge1 : (1 : ℝ) ≤ mR := by dsimp [mR]; exact_mod_cast Nat.succ_pos m'
  have hC1_ge2 : (2 : ℝ) ≤ C_1 := by
    have h1 : (1 : ℝ) ≤ 1 + |α| := by linarith [abs_nonneg α]
    have hHfR : (1 : ℝ) ≤ (Hf : ℝ) := by exact_mod_cast hHf1
    have h2 : (192 : ℝ) ≤ ((192 * Hf : ℕ) : ℝ) := by push_cast; linarith
    dsimp [C_1]
    nlinarith
  intro β hβlt
  let Q := divDeriv β P
  have hQ_deg : DegLe Q d := degLe_divDeriv hP_deg β
  have hQ_ht : polyHeight Q ≤ (24 * Hf) ^ S := by
    have h1 := polyHeight_divDeriv_le hP_deg β
    have hprod2 : (∏ j : Fin (m' + 1), 2 ^ (d j)) = 2 ^ S := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod2] at h1
    calc polyHeight Q ≤ 2 ^ S * polyHeight P := h1
      _ ≤ 2 ^ S * (12 * Hf) ^ S := Nat.mul_le_mul_left _ hP_ht
      _ = (24 * Hf) ^ S := by rw [← mul_pow]; ring_nf
  obtain ⟨Z, hZ⟩ := denom_clear_eval Q d hQ_deg p q (fun j => by have := hq_ge2 j; omega)
  suffices hZ0 : Z = 0 by
    have hprod_ne : (∏ j : Fin (m' + 1), (q j : ℚ) ^ (d j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ =>
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq_ge2 j; omega))
    rw [hZ0, Int.cast_zero] at hZ
    rw [← divDeriv_map]
    exact (mul_eq_zero.mp hZ.symm).resolve_left hprod_ne
  suffices hZlt1 : |(Z : ℝ)| < 1 by
    by_contra hZne
    have h1 : (1 : ℝ) ≤ |(Z : ℝ)| := by exact_mod_cast Int.one_le_abs hZne
    linarith
  have hZR : (Z : ℝ) = (∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) *
      MvPolynomial.eval (fun j => (p j : ℝ) / (q j : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) Q) := by
    have hcast := congrArg (Rat.cast (K := ℝ)) hZ
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_pow, Rat.cast_natCast] at hcast
    rw [hcast]
    congr 1
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq',
      Rat.cast_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp [Rat.cast_prod, Rat.cast_pow, Rat.cast_div]
  rw [hZR, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ => pow_nonneg (Nat.cast_nonneg _) _)]
  have htay := eval_eq_taylor_divDeriv (MvPolynomial.map (Int.castRingHom ℝ) Q) d
    (degLe_map _ hQ_deg) (fun j => (p j : ℝ) / (q j : ℝ)) (fun _ => α)
  rw [htay]
  let Box := Fintype.piFinset fun j : Fin (m' + 1) => Finset.range (d j + 1)
  have hBox_card : (Box.card : ℝ) ≤ (2 : ℝ) ^ S := by
    dsimp only [Box]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have hle : (∏ j : Fin (m' + 1), (Finset.range (d j + 1)).card) ≤ 2 ^ S := by
      simp only [Finset.card_range]
      calc ∏ j : Fin (m' + 1), (d j + 1)
          ≤ ∏ j : Fin (m' + 1), 2 ^ (d j) := Finset.prod_le_prod' fun j _ => Nat.lt_two_pow_self
        _ = 2 ^ S := by rw [Finset.prod_pow_eq_pow_sum]
    exact_mod_cast hle
  have hBox_pos : (0 : ℝ) < (Box.card : ℝ) := by
    dsimp only [Box]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact Finset.prod_pos fun j _ => by simp only [Finset.card_range]; exact Nat.cast_pos.mpr (Nat.succ_pos _)
  have hterm_lt : ∀ ν ∈ Box,
      (∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) *
        |MvPolynomial.eval (fun _ => α)
          (divDeriv (Finsupp.equivFunOnFinite.symm ν) (MvPolynomial.map (Int.castRingHom ℝ) Q)) *
          ∏ j : Fin (m' + 1), ((p j : ℝ) / (q j : ℝ) - α) ^ (ν j)| <
      (1 : ℝ) / (Box.card : ℝ) := by
    intro ν _
    set νf : Fin (m' + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm ν
    by_cases hlow : (∑ j : Fin (m' + 1), ((νf + β) j : ℝ) / (d j : ℝ)) <
        (1 / 2 - 1 / 64 : ℝ) * mR
    · have hzero : MvPolynomial.eval (fun _ => α)
          (divDeriv νf (MvPolynomial.map (Int.castRingHom ℝ) Q)) = 0 := by
        dsimp only [Q]
        rw [divDeriv_map, divDeriv_divDeriv, MvPolynomial.smul_eq_C_mul, map_mul,
          MvPolynomial.eval_C, hP_van (νf + β) hlow, mul_zero]
      rw [hzero, zero_mul, abs_zero, mul_zero]
      exact div_pos zero_lt_one hBox_pos
    · push Not at hlow
      have hν_weight : (15 / 32 : ℝ) * mR ≤ ∑ j : Fin (m' + 1), (ν j : ℝ) / (d j : ℝ) := by
        have hadd : (∑ j : Fin (m' + 1), ((νf + β) j : ℝ) / (d j : ℝ)) =
            (∑ j : Fin (m' + 1), (ν j : ℝ) / (d j : ℝ)) +
            (∑ j : Fin (m' + 1), (β j : ℝ) / (d j : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hνj : νf j = ν j := rfl
          simp only [Finsupp.add_apply, hνj, Nat.cast_add, add_div]
        linarith
      have hcoeff_bd : |MvPolynomial.eval (fun _ => α)
          (divDeriv νf (MvPolynomial.map (Int.castRingHom ℝ) Q))| ≤
          (((96 * Hf : ℕ) : ℝ) * (1 + |α|)) ^ S := by
        rw [← divDeriv_map]
        let R := divDeriv νf Q
        have hR_deg : DegLe R d := degLe_divDeriv hQ_deg νf
        have hR_ht : polyHeight R ≤ (48 * Hf) ^ S := by
          have h1 := polyHeight_divDeriv_le hQ_deg νf
          have hprod2 : (∏ j : Fin (m' + 1), 2 ^ (d j)) = 2 ^ S := by
            rw [Finset.prod_pow_eq_pow_sum]
          rw [hprod2] at h1
          calc polyHeight R ≤ 2 ^ S * polyHeight Q := h1
            _ ≤ 2 ^ S * (24 * Hf) ^ S := Nat.mul_le_mul_left _ hQ_ht
            _ = (48 * Hf) ^ S := by rw [← mul_pow]; ring_nf
        have hR_supp : (R.support.card : ℝ) ≤ (2 : ℝ) ^ S := by
          have h1 : R.support.card ≤ ∏ j : Fin (m' + 1), (d j + 1) :=
            support_card_le_of_degLe hR_deg
          have h2 : ∏ j : Fin (m' + 1), (d j + 1) ≤ 2 ^ S := by
            calc ∏ j : Fin (m' + 1), (d j + 1)
                ≤ ∏ j : Fin (m' + 1), 2 ^ (d j) :=
                  Finset.prod_le_prod' fun j _ => Nat.lt_two_pow_self
              _ = 2 ^ S := by rw [Finset.prod_pow_eq_pow_sum]
          exact_mod_cast h1.trans h2
        change |MvPolynomial.eval (fun _ => α) (MvPolynomial.map (Int.castRingHom ℝ) R)| ≤ _
        rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
        calc |∑ γ ∈ R.support, (Int.castRingHom ℝ) (MvPolynomial.coeff γ R) *
                ∏ j : Fin (m' + 1), α ^ (γ j)|
            ≤ ∑ γ ∈ R.support, |(Int.castRingHom ℝ) (MvPolynomial.coeff γ R) *
                ∏ j : Fin (m' + 1), α ^ (γ j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _γ ∈ R.support, (((48 * Hf : ℕ) : ℝ) ^ S * (1 + |α|) ^ S) := by
              refine Finset.sum_le_sum fun γ hγ => ?_
              rw [abs_mul]
              have hc : |((MvPolynomial.coeff γ R : ℤ) : ℝ)| ≤ ((48 * Hf : ℕ) : ℝ) ^ S := by
                have hle : (MvPolynomial.coeff γ R).natAbs ≤ (48 * Hf) ^ S :=
                  (coeff_natAbs_le_polyHeight R γ).trans hR_ht
                have hcast : |((MvPolynomial.coeff γ R : ℤ) : ℝ)| =
                    ((MvPolynomial.coeff γ R).natAbs : ℝ) := by
                  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
                rw [hcast]
                exact_mod_cast hle
              have hp : |∏ j : Fin (m' + 1), α ^ (γ j)| ≤ (1 + |α|) ^ S := by
                rw [Finset.abs_prod]
                calc ∏ j : Fin (m' + 1), |α ^ (γ j)|
                    = ∏ j : Fin (m' + 1), |α| ^ (γ j) := by
                      refine Finset.prod_congr rfl fun j _ => abs_pow α (γ j)
                  _ ≤ ∏ j : Fin (m' + 1), (1 + |α|) ^ (d j) := by
                      refine Finset.prod_le_prod (fun j _ => pow_nonneg (abs_nonneg α) _) fun j _ => ?_
                      have hle1 : |α| ^ (γ j) ≤ (1 + |α|) ^ (γ j) :=
                        pow_le_pow_left₀ (abs_nonneg α) (by linarith) _
                      have hle2 : (1 + |α|) ^ (γ j) ≤ (1 + |α|) ^ (d j) :=
                        pow_le_pow_right₀ (by linarith [abs_nonneg α]) (hR_deg γ hγ j)
                      exact hle1.trans hle2
                  _ = (1 + |α|) ^ S := by rw [Finset.prod_pow_eq_pow_sum]
              exact mul_le_mul hc hp (abs_nonneg _) (pow_nonneg (by positivity) _)
          _ = (R.support.card : ℝ) * (((48 * Hf : ℕ) : ℝ) ^ S * (1 + |α|) ^ S) := by simp
          _ ≤ (2 : ℝ) ^ S * (((48 * Hf : ℕ) : ℝ) ^ S * (1 + |α|) ^ S) :=
              mul_le_mul_of_nonneg_right hR_supp (by positivity)
          _ = (((96 * Hf : ℕ) : ℝ) * (1 + |α|)) ^ S := by
              rw [← mul_assoc, ← mul_pow, ← mul_pow]; congr 1; push_cast; ring
      rw [lt_div_iff₀ hBox_pos]
      suffices hpow4 :
          ((∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) *
            |MvPolynomial.eval (fun _ => α)
              (divDeriv νf (MvPolynomial.map (Int.castRingHom ℝ) Q)) *
              ∏ j : Fin (m' + 1), ((p j : ℝ) / (q j : ℝ) - α) ^ (ν j)| * (Box.card : ℝ)) ^ 4 < 1 by
        by_contra hge
        push Not at hge
        have h1 : (1 : ℝ) ≤ ((∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) *
            |MvPolynomial.eval (fun _ => α)
              (divDeriv νf (MvPolynomial.map (Int.castRingHom ℝ) Q)) *
              ∏ j : Fin (m' + 1), ((p j : ℝ) / (q j : ℝ) - α) ^ (ν j)| * (Box.card : ℝ)) ^ 4 :=
          one_le_pow₀ hge
        linarith
      have hpref_bd : |MvPolynomial.eval (fun _ => α)
            (divDeriv νf (MvPolynomial.map (Int.castRingHom ℝ) Q))| * (Box.card : ℝ) ≤ C_1 ^ S := by
        calc |MvPolynomial.eval (fun _ => α)
                (divDeriv νf (MvPolynomial.map (Int.castRingHom ℝ) Q))| * (Box.card : ℝ)
            ≤ (((96 * Hf : ℕ) : ℝ) * (1 + |α|)) ^ S * (2 : ℝ) ^ S :=
              mul_le_mul hcoeff_bd hBox_card hBox_pos.le (by positivity)
          _ = C_1 ^ S := by rw [← mul_pow]; congr 1; dsimp [C_1]; push_cast; ring
      have happrox_prod : (∏ j : Fin (m' + 1), |((p j : ℝ) / (q j : ℝ) - α) ^ (ν j)|) ^ 4 ≤
          (∏ j : Fin (m' + 1), (q j : ℝ) ^ (9 * ν j))⁻¹ := by
        rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
        rw [abs_pow, ← pow_mul, mul_comm (ν j) 4, pow_mul, abs_sub_comm]
        have hq9pos : (0 : ℝ) < (q j : ℝ) ^ 9 :=
          pow_pos (by exact_mod_cast (show 0 < q j by have := hq_ge2 j; omega)) 9
        have hle1 : |α - (p j : ℝ) / (q j : ℝ)| ^ 4 ≤ ((q j : ℝ) ^ 9)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hq9pos]
          exact (happrox j).le
        rw [pow_mul, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hle1 (ν j)
      have hmain_lt : (∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) ^ 4 * C_1 ^ (4 * S) <
          ∏ j : Fin (m' + 1), (q j : ℝ) ^ (9 * ν j) := by
        have hposL : 0 < (∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) ^ 4 * C_1 ^ (4 * S) :=
          mul_pos (pow_pos (Finset.prod_pos fun j _ =>
            pow_pos (by exact_mod_cast (show 0 < q j by have := hq_ge2 j; omega)) _) _)
            (pow_pos (by linarith) _)
        have hposR : 0 < ∏ j : Fin (m' + 1), (q j : ℝ) ^ (9 * ν j) :=
          Finset.prod_pos fun j _ =>
            pow_pos (by exact_mod_cast (show 0 < q j by have := hq_ge2 j; omega)) _
        rw [← Real.log_lt_log_iff hposL hposR]
        have hlogL : Real.log ((∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) ^ 4 * C_1 ^ (4 * S)) =
            4 * (∑ j : Fin (m' + 1), (d j : ℝ) * Real.log (q j : ℝ)) +
              (4 * (S : ℝ)) * Real.log C_1 := by
          rw [Real.log_mul (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ =>
              pow_ne_zero _ (by exact_mod_cast (show q j ≠ 0 by have := hq_ge2 j; omega))))
              (pow_ne_zero _ (by linarith)),
            Real.log_pow, Real.log_pow,
            Real.log_prod (fun j _ => pow_ne_zero _ (by exact_mod_cast (show q j ≠ 0 by have := hq_ge2 j; omega)))]
          simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
        have hlogR : Real.log (∏ j : Fin (m' + 1), (q j : ℝ) ^ (9 * ν j)) =
            9 * ∑ j : Fin (m' + 1), (ν j : ℝ) * Real.log (q j : ℝ) := by
          rw [Real.log_prod (fun j _ => pow_ne_zero _ (by exact_mod_cast (show q j ≠ 0 by have := hq_ge2 j; omega))),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.log_pow]
          push_cast
          ring
        rw [hlogL, hlogR]
        have hL1 : ∑ j : Fin (m' + 1), (d j : ℝ) * Real.log (q j : ℝ) ≤ mR * L := by
          calc ∑ j : Fin (m' + 1), (d j : ℝ) * Real.log (q j : ℝ)
              ≤ ∑ _j : Fin (m' + 1), L := Finset.sum_le_sum fun j _ => hd_log_le j
            _ = mR * L := by simp [mR]
        have hL2 : (4 * (S : ℝ)) * Real.log C_1 < (1 / 10 : ℝ) * mR * L := by
          have hlogC1_nn : 0 ≤ Real.log C_1 := Real.log_nonneg (by linarith)
          have h1 : (4 * (S : ℝ)) * Real.log C_1 ≤
              (4 * Real.log C_1 / Real.log (q 0 : ℝ)) * (mR * L) := by
            have hle := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS_le (by norm_num : (0 : ℝ) ≤ 4)) hlogC1_nn
            linarith [show 4 * (mR * L / Real.log (q 0 : ℝ)) * Real.log C_1 =
              (4 * Real.log C_1 / Real.log (q 0 : ℝ)) * (mR * L) by ring]
          have h3 : 4 * Real.log C_1 / Real.log (q 0 : ℝ) < 1 / 10 := by
            rw [div_lt_iff₀ hlog_q0_pos]; linarith
          have hmL_pos : 0 < mR * L := mul_pos (by linarith) hLpos
          nlinarith
        have hR1 : (1080 / 257 : ℝ) * mR * L ≤
            9 * ∑ j : Fin (m' + 1), (ν j : ℝ) * Real.log (q j : ℝ) := by
          have hterm_ge : ∀ j : Fin (m' + 1),
              ((ν j : ℝ) / (d j : ℝ)) * ((256 / 257 : ℝ) * L) ≤ (ν j : ℝ) * Real.log (q j : ℝ) := by
            intro j
            have hdj_pos : (0 : ℝ) < (d j : ℝ) := by exact_mod_cast (show 0 < d j by have := hd_ge1 j; omega)
            have h := mul_le_mul_of_nonneg_left (hd_log_ge j) (div_nonneg (Nat.cast_nonneg (ν j)) hdj_pos.le)
            have hrhs : (ν j : ℝ) / (d j : ℝ) * ((d j : ℝ) * Real.log (q j : ℝ)) =
                (ν j : ℝ) * Real.log (q j : ℝ) := by field_simp [hdj_pos.ne']
            linarith
          calc (1080 / 257 : ℝ) * mR * L
              = 9 * (((15 / 32 : ℝ) * mR) * ((256 / 257 : ℝ) * L)) := by ring
            _ ≤ 9 * ((∑ j : Fin (m' + 1), (ν j : ℝ) / (d j : ℝ)) * ((256 / 257 : ℝ) * L)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν_weight (by positivity)) (by norm_num)
            _ = 9 * ∑ j : Fin (m' + 1), ((ν j : ℝ) / (d j : ℝ)) * ((256 / 257 : ℝ) * L) := by
                rw [Finset.sum_mul]
            _ ≤ 9 * ∑ j : Fin (m' + 1), (ν j : ℝ) * Real.log (q j : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm_ge j) (by norm_num)
        have hmL_pos : 0 < mR * L := mul_pos (by linarith) hLpos
        linarith
      have hposR : 0 < ∏ j : Fin (m' + 1), (q j : ℝ) ^ (9 * ν j) :=
        Finset.prod_pos fun j _ =>
          pow_pos (by exact_mod_cast (show 0 < q j by have := hq_ge2 j; omega)) _
      calc ((∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) *
              |MvPolynomial.eval (fun _ => α)
                (divDeriv νf (MvPolynomial.map (Int.castRingHom ℝ) Q)) *
                ∏ j : Fin (m' + 1), ((p j : ℝ) / (q j : ℝ) - α) ^ (ν j)| * (Box.card : ℝ)) ^ 4
          = (∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) ^ 4 *
              (|MvPolynomial.eval (fun _ => α)
                (divDeriv νf (MvPolynomial.map (Int.castRingHom ℝ) Q))| * (Box.card : ℝ)) ^ 4 *
              (∏ j : Fin (m' + 1), |((p j : ℝ) / (q j : ℝ) - α) ^ (ν j)|) ^ 4 := by
            rw [abs_mul, Finset.abs_prod]
            ring
        _ ≤ (∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) ^ 4 * C_1 ^ (4 * S) *
              (∏ j : Fin (m' + 1), (q j : ℝ) ^ (9 * ν j))⁻¹ := by
            have h1 : (|MvPolynomial.eval (fun _ => α)
                (divDeriv νf (MvPolynomial.map (Int.castRingHom ℝ) Q))| * (Box.card : ℝ)) ^ 4 ≤
                C_1 ^ (4 * S) := by
              calc _ ≤ (C_1 ^ S) ^ 4 := pow_le_pow_left₀ (by positivity) hpref_bd 4
                _ = C_1 ^ (4 * S) := by rw [← pow_mul, mul_comm]
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) happrox_prod (by positivity) (by positivity)
        _ < (∏ j : Fin (m' + 1), (q j : ℝ) ^ (9 * ν j)) *
              (∏ j : Fin (m' + 1), (q j : ℝ) ^ (9 * ν j))⁻¹ :=
            mul_lt_mul_of_pos_right hmain_lt (inv_pos.mpr hposR)
        _ = 1 := mul_inv_cancel₀ hposR.ne'
  calc (∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) *
          |∑ ν ∈ Box, MvPolynomial.eval (fun _ => α)
            (divDeriv (Finsupp.equivFunOnFinite.symm ν) (MvPolynomial.map (Int.castRingHom ℝ) Q)) *
            ∏ j : Fin (m' + 1), ((p j : ℝ) / (q j : ℝ) - α) ^ (ν j)|
      ≤ (∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) *
          ∑ ν ∈ Box, |MvPolynomial.eval (fun _ => α)
            (divDeriv (Finsupp.equivFunOnFinite.symm ν) (MvPolynomial.map (Int.castRingHom ℝ) Q)) *
            ∏ j : Fin (m' + 1), ((p j : ℝ) / (q j : ℝ) - α) ^ (ν j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
    _ = ∑ ν ∈ Box, (∏ j : Fin (m' + 1), (q j : ℝ) ^ (d j)) *
          |MvPolynomial.eval (fun _ => α)
            (divDeriv (Finsupp.equivFunOnFinite.symm ν) (MvPolynomial.map (Int.castRingHom ℝ) Q)) *
            ∏ j : Fin (m' + 1), ((p j : ℝ) / (q j : ℝ) - α) ^ (ν j)| := Finset.mul_sum _ _ _
    _ < ∑ _ν ∈ Box, ((1 : ℝ) / (Box.card : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty ?_ hterm_lt
        exact Finset.card_pos.mp (by exact_mod_cast hBox_pos)
    _ = 1 := by simp [hBox_pos.ne']

-- ### 4. Roth's Theorem with Exponent `9/4`

/-- Pure natural-power form of Roth's Theorem with exponent `9/4`:
for every algebraic irrational `α : ℝ`, there are only finitely many reduced fractions `p / q`
with `|α - p / q| ^ 4 * q ^ 9 < 1`. -/
theorem roth_finite_9_4 (α : ℝ)
    (halg : ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval α f = 0)
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    ∃ Q₀ : ℕ, ∀ (p : ℤ) (q : ℕ), Q₀ < q → IsCoprime p (q : ℤ) →
      1 ≤ |α - (p : ℝ) / (q : ℝ)| ^ 4 * (q : ℝ) ^ 9 := by
  classical
  obtain ⟨f, hf, hroot⟩ := halg
  set D := f.natDegree
  have hD : 2 ≤ D := by
    by_contra hlt
    have hD1 : D = 0 ∨ D = 1 := by omega
    rcases hD1 with h0 | h1
    · have hfC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : f.coeff 0 ≠ 0 := fun h => hf (by rw [hfC, h, map_zero])
      rw [hfC, Polynomial.aeval_C] at hroot
      exact hc0 (by simpa using hroot)
    · have hlin : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
            Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
        · have hgt : f.natDegree < k + 2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero,
            Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
      have hc1 : f.coeff 1 ≠ 0 := fun h => by
        have hlc : f.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, show f.natDegree = 1 from h1]; exact h
        exact Polynomial.leadingCoeff_ne_zero.mpr hf hlc
      rw [hlin] at hroot
      simp at hroot
      let r0 : ℚ := -(f.coeff 0 : ℚ) / (f.coeff 1 : ℚ)
      have hr : (r0 : ℝ) = α := by
        have hc1R : (f.coeff 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc1
        dsimp only [r0]
        push_cast
        rw [div_eq_iff hc1R]
        linarith
      exact hirr r0 hr
  let m := 2048 * D
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  let m' := m - 1
  have hm_eq : m' + 1 = m := by dsimp [m']; omega
  let Hf := 1 + ∑ k ∈ Finset.range (D + 1), (f.coeff k).natAbs
  have hHf1 : 1 ≤ Hf := by dsimp [Hf]; omega
  have hHfR : (1 : ℝ) ≤ (Hf : ℝ) := by exact_mod_cast hHf1
  let C_ht : ℝ := (24 * Hf : ℕ)
  let C_1 : ℝ := (192 * Hf : ℕ) * (1 + |α|)
  have hCht_ge2 : (2 : ℝ) ≤ C_ht := by dsimp [C_ht]; push_cast; linarith
  have hC1_ge2 : (2 : ℝ) ≤ C_1 := by
    have h1 : (1 : ℝ) ≤ 1 + |α| := by linarith [abs_nonneg α]
    have h2 : (192 : ℝ) ≤ (192 * Hf : ℕ) := by push_cast; linarith
    dsimp [C_1]
    nlinarith
  obtain ⟨γ, B, hγpos, hγle1, hBge1, hRoth⟩ := roth_lemma m' (1 / 64 : ℝ) (by norm_num)
  by_contra hinf
  push Not at hinf
  -- Recursively choose `m` approximations `(p_j, q_j)` with `q_0` huge and `log q_{j+1} ≥ (2/γ) log q_j`
  have hstep : ∀ Q₀ : ℕ, ∃ pq : ℤ × ℕ,
      Q₀ < pq.2 ∧ IsCoprime pq.1 (pq.2 : ℤ) ∧
      |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ^ 4 * (pq.2 : ℝ) ^ 9 < 1 := fun Q₀ => by
    obtain ⟨p, q, h1, h2, h3⟩ := hinf Q₀
    exact ⟨(p, q), h1, h2, h3⟩
  let Qstart : ℕ :=
    ⌈Real.exp (max (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht) + 2)⌉₊ + 2
  let seq : ℕ → ℤ × ℕ :=
    Nat.rec (Classical.choose (hstep Qstart)) fun _ prev =>
      Classical.choose (hstep (⌈Real.exp ((2 / γ) * Real.log (prev.2 : ℝ) + 1)⌉₊ + prev.2))
  have hseq0 : Qstart < (seq 0).2 ∧ IsCoprime (seq 0).1 ((seq 0).2 : ℤ) ∧
      |α - ((seq 0).1 : ℝ) / ((seq 0).2 : ℝ)| ^ 4 * ((seq 0).2 : ℝ) ^ 9 < 1 :=
    Classical.choose_spec (hstep Qstart)
  have hseq_succ : ∀ n : ℕ,
      ⌈Real.exp ((2 / γ) * Real.log ((seq n).2 : ℝ) + 1)⌉₊ + (seq n).2 < (seq (n + 1)).2 ∧
      IsCoprime (seq (n + 1)).1 ((seq (n + 1)).2 : ℤ) ∧
      |α - ((seq (n + 1)).1 : ℝ) / ((seq (n + 1)).2 : ℝ)| ^ 4 * ((seq (n + 1)).2 : ℝ) ^ 9 < 1 :=
    fun n => Classical.choose_spec (hstep _)
  let p : Fin (m' + 1) → ℤ := fun j => (seq j.val).1
  let q : Fin (m' + 1) → ℕ := fun j => (seq j.val).2
  have hq_ge2 : ∀ j : Fin (m' + 1), 2 ≤ q j := by
    intro j
    have hmono : ∀ n : ℕ, Qstart < (seq n).2 := by
      intro n
      induction n with
      | zero => exact hseq0.1
      | succ n ih =>
        have h1 := (hseq_succ n).1
        omega
    have := hmono j.val
    dsimp [q, Qstart] at *
    omega
  have hq_mono : ∀ {a b : ℕ}, a ≤ b → (seq a).2 ≤ (seq b).2 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      have h1 := (hseq_succ b).1
      omega
  have hcop : ∀ j : Fin (m' + 1), IsCoprime (p j) (q j : ℤ) := by
    intro j
    cases h : j.val with
    | zero => simpa [p, q, h] using hseq0.2.1
    | succ n => simpa [p, q, h] using (hseq_succ n).2.1
  have happrox : ∀ j : Fin (m' + 1),
      |α - (p j : ℝ) / (q j : ℝ)| ^ 4 * (q j : ℝ) ^ 9 < 1 := by
    intro j
    cases h : j.val with
    | zero => simpa [p, q, h] using hseq0.2.2
    | succ n => simpa [p, q, h] using (hseq_succ n).2.2
  have hlog_q0_pos : 0 < Real.log (q 0 : ℝ) := by
    have h2 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (show 1 < q 0 by have := hq_ge2 0; omega)
    exact Real.log_pos h2
  have hlog_q_pos : ∀ j : Fin (m' + 1), 0 < Real.log (q j : ℝ) := by
    intro j
    have h2 : (1 : ℝ) < (q j : ℝ) := by exact_mod_cast (show 1 < q j by have := hq_ge2 j; omega)
    exact Real.log_pos h2
  have hlog_q0_le : ∀ j : Fin (m' + 1), Real.log (q 0 : ℝ) ≤ Real.log (q j : ℝ) := by
    intro j
    refine Real.log_le_log (by exact_mod_cast (show 0 < q 0 by have := hq_ge2 0; omega)) ?_
    exact_mod_cast hq_mono (Nat.zero_le j.val)
  have hlog_q_le_last : ∀ j : Fin (m' + 1), Real.log (q j : ℝ) ≤ Real.log (q (Fin.last m') : ℝ) := by
    intro j
    refine Real.log_le_log (by exact_mod_cast (show 0 < q j by have := hq_ge2 j; omega)) ?_
    exact_mod_cast hq_mono (Nat.le_of_lt_succ j.isLt)
  have hlog_q0_big : max (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht) + 2 <
      Real.log (q 0 : ℝ) := by
    have h1 : Real.exp (max (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht) + 2) <
        (q 0 : ℝ) := by
      have hlt : (Qstart : ℝ) < (q 0 : ℝ) := by exact_mod_cast hseq0.1
      have hceil : Real.exp (max (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht) + 2) ≤
          (⌈Real.exp (max (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht) + 2)⌉₊ : ℝ) :=
        Nat.le_ceil _
      dsimp only [Qstart] at hlt
      push_cast at hlt
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at hlog
  have hlog_ratio : ∀ j : Fin m',
      (2 / γ) * Real.log (q j.castSucc : ℝ) < Real.log (q j.succ : ℝ) := by
    intro j
    have hlt := (hseq_succ j.val).1
    have hexp : Real.exp ((2 / γ) * Real.log (q j.castSucc : ℝ) + 1) < (q j.succ : ℝ) := by
      have hceil : Real.exp ((2 / γ) * Real.log (q j.castSucc : ℝ) + 1) ≤
          (⌈Real.exp ((2 / γ) * Real.log (q j.castSucc : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have hltR : ((⌈Real.exp ((2 / γ) * Real.log ((seq j.val).2 : ℝ) + 1)⌉₊ + (seq j.val).2 : ℕ) : ℝ) <
          ((seq (j.val + 1)).2 : ℝ) := by exact_mod_cast hlt
      push_cast at hltR
      have hnonneg : (0 : ℝ) ≤ ((seq j.val).2 : ℝ) := Nat.cast_nonneg _
      simp only [q, Fin.val_castSucc, Fin.val_succ] at hceil ⊢
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    linarith
  -- Choose degrees `d j = ⌊L / log (q j)⌋₊` with `L = 256 * log (q (last))`
  let L : ℝ := 256 * Real.log (q (Fin.last m') : ℝ)
  have hLpos : 0 < L := mul_pos (by norm_num) (hlog_q_pos _)
  let d : Fin (m' + 1) → ℕ := fun j => ⌊L / Real.log (q j : ℝ)⌋₊
  have hd_ge256 : ∀ j : Fin (m' + 1), 256 ≤ d j := by
    intro j
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (hlog_q_pos j)]
    dsimp [L]
    linarith [hlog_q_le_last j]
  have hd_ge1 : ∀ j : Fin (m' + 1), 1 ≤ d j := fun j => le_trans (by omega) (hd_ge256 j)
  have hd_log_le : ∀ j : Fin (m' + 1), (d j : ℝ) * Real.log (q j : ℝ) ≤ L := by
    intro j
    have hfl : (d j : ℝ) ≤ L / Real.log (q j : ℝ) :=
      Nat.floor_le (div_nonneg hLpos.le (hlog_q_pos j).le)
    exact (le_div_iff₀ (hlog_q_pos j)).mp hfl
  have hd_log_ge : ∀ j : Fin (m' + 1), (256 / 257 : ℝ) * L ≤ (d j : ℝ) * Real.log (q j : ℝ) := by
    intro j
    have hlt : L / Real.log (q j : ℝ) < (d j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLlt : L < ((d j : ℝ) + 1) * Real.log (q j : ℝ) := (div_lt_iff₀ (hlog_q_pos j)).mp hlt
    have h256 : (256 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd_ge256 j
    have hle : (d j : ℝ) + 1 ≤ (257 / 256 : ℝ) * (d j : ℝ) := by linarith
    have hLle : L ≤ (257 / 256 : ℝ) * ((d j : ℝ) * Real.log (q j : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hle (hlog_q_pos j).le
      linarith
    linarith
  have hd_ratio : ∀ j : Fin m', (d j.succ : ℝ) ≤ γ * (d j.castSucc : ℝ) := by
    intro j
    have h1 : (d j.succ : ℝ) ≤ L / Real.log (q j.succ : ℝ) := by
      dsimp only [d]
      exact Nat.floor_le (div_nonneg hLpos.le (hlog_q_pos j.succ).le)
    have h2 : L / Real.log (q j.succ : ℝ) ≤ (γ / 2) * (L / Real.log (q j.castSucc : ℝ)) := by
      have hrat := hlog_ratio j
      rw [div_le_iff₀ (hlog_q_pos j.succ)]
      have hmul : (γ / 2) * (L / Real.log (q j.castSucc : ℝ)) *
          ((2 / γ) * Real.log (q j.castSucc : ℝ)) = L := by
        field_simp [hγpos.ne', (hlog_q_pos j.castSucc).ne']
      have hle := mul_le_mul_of_nonneg_left hrat.le
        (mul_nonneg (div_nonneg hγpos.le (by norm_num : (0 : ℝ) ≤ 2))
          (div_nonneg hLpos.le (hlog_q_pos j.castSucc).le))
      linarith
    have h3 : (256 / 257 : ℝ) * (L / Real.log (q j.castSucc : ℝ)) ≤ (d j.castSucc : ℝ) := by
      have hlogp := hlog_q_pos j.castSucc
      have h4 : (256 / 257 : ℝ) * (L / Real.log (q j.castSucc : ℝ)) * Real.log (q j.castSucc : ℝ) =
          (256 / 257 : ℝ) * L := by
        field_simp [hlogp.ne']
      have h5 : (256 / 257 : ℝ) * (L / Real.log (q j.castSucc : ℝ)) * Real.log (q j.castSucc : ℝ) ≤
          (d j.castSucc : ℝ) * Real.log (q j.castSucc : ℝ) := by linarith [hd_log_ge j.castSucc]
      exact le_of_mul_le_mul_right h5 hlogp
    have h4 : (γ / 2) * (L / Real.log (q j.castSucc : ℝ)) ≤ γ * (d j.castSucc : ℝ) := by
      have hnonneg : 0 ≤ L / Real.log (q j.castSucc : ℝ) :=
        div_nonneg hLpos.le (hlog_q_pos j.castSucc).le
      nlinarith
    exact h1.trans (h2.trans h4)
  -- Construct auxiliary polynomial `P` in `m' + 1 = m` variables via `exists_aux_poly`
  let eFin : Fin (m' + 1) ≃ Fin m := finCongr hm_eq
  let d_m : Fin m → ℕ := fun k => d (eFin.symm k)
  obtain ⟨P_m, hPm_ne, hPm_deg, hPm_ht, hPm_van⟩ :=
    exists_aux_poly hf hD hroot d_m (fun k => hd_ge1 (eFin.symm k))
  let P : MvPolynomial (Fin (m' + 1)) ℤ := MvPolynomial.rename eFin.symm P_m
  have hP_ne : P ≠ 0 := fun h0 =>
    hPm_ne (MvPolynomial.rename_injective eFin.symm eFin.symm.injective (by simpa [P] using h0))
  have hcoeff_ren : ∀ {R : Type} [CommRing R] (G : MvPolynomial (Fin m) R) (γ : Fin (m' + 1) →₀ ℕ),
      MvPolynomial.coeff γ (MvPolynomial.rename eFin.symm G) =
        MvPolynomial.coeff (Finsupp.mapDomain eFin γ) G := by
    intro R _ G γ
    induction G using MvPolynomial.induction_on' with
    | monomial β c =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.mapDomain eFin.symm β = γ ↔ β = Finsupp.mapDomain eFin γ := by
        constructor
        · intro h
          rw [← h, ← Finsupp.mapDomain_comp, show eFin ∘ eFin.symm = id from funext eFin.apply_symm_apply,
            Finsupp.mapDomain_id]
        · intro h
          rw [h, ← Finsupp.mapDomain_comp, show eFin.symm ∘ eFin = id from funext eFin.symm_apply_apply,
            Finsupp.mapDomain_id]
      by_cases h : β = Finsupp.mapDomain eFin γ
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun he => h (hiff.mp he)), if_neg h]
    | add G₁ G₂ ih₁ ih₂ =>
      rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ih₁, ih₂]
  have hP_coeff : ∀ γ : Fin (m' + 1) →₀ ℕ,
      MvPolynomial.coeff γ P = MvPolynomial.coeff (Finsupp.mapDomain eFin γ) P_m := by
    intro γ
    dsimp only [P]
    exact hcoeff_ren P_m γ
  have hP_deg : DegLe P d := by
    intro γ hγ j
    rw [MvPolynomial.mem_support_iff, hP_coeff] at hγ
    have hle := hPm_deg (Finsupp.mapDomain eFin γ) (MvPolynomial.mem_support_iff.mpr hγ) (eFin j)
    rw [Finsupp.mapDomain_apply eFin.injective] at hle
    simpa [d_m] using hle
  set S := ∑ j : Fin (m' + 1), d j
  have hS_eq : ∑ k : Fin m, d_m k = S := by
    dsimp [d_m, S]
    exact Equiv.sum_comp eFin.symm d
  have hP_ht : polyHeight P ≤ (12 * Hf) ^ S := by
    rw [polyHeight_le_iff]
    intro γ
    rw [hP_coeff, ← hS_eq]
    exact (coeff_natAbs_le_polyHeight P_m _).trans hPm_ht
  have hP_van : VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => α) d
      ((1 / 2 - 1 / 64 : ℝ) * (m : ℝ)) := by
    intro γ hγlt
    let γm : Fin m →₀ ℕ := Finsupp.mapDomain eFin γ
    have hγm_lt : (∑ k : Fin m, (γm k : ℝ) / (d_m k : ℝ)) < (1 / 2 - 1 / 64 : ℝ) * (m : ℝ) := by
      have heq : (∑ k : Fin m, (γm k : ℝ) / (d_m k : ℝ)) =
          ∑ j : Fin (m' + 1), (γ j : ℝ) / (d j : ℝ) := by
        rw [← Equiv.sum_comp eFin]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [γm, d_m, Finsupp.mapDomain_apply eFin.injective]
      rwa [heq]
    have hdiv_ren : divDeriv γ (MvPolynomial.map (Int.castRingHom ℝ) P) =
        MvPolynomial.rename eFin.symm (divDeriv γm (MvPolynomial.map (Int.castRingHom ℝ) P_m)) := by
      ext ν
      rw [coeff_divDeriv, MvPolynomial.coeff_map, hP_coeff, hcoeff_ren, coeff_divDeriv,
        MvPolynomial.coeff_map, Finsupp.mapDomain_add]
      congr 1
      rw [← Equiv.prod_comp eFin]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [γm, Finsupp.mapDomain_apply eFin.injective]
    rw [hdiv_ren, MvPolynomial.eval_rename]
    exact hPm_van γm hγm_lt
  -- Sum of degrees bound `S ≤ (m * L) / log q_0`
  have hS_le : (S : ℝ) ≤ (m : ℝ) * L / Real.log (q 0 : ℝ) := by
    have hmR : ((m' : ℝ) + 1) = (m : ℝ) := by exact_mod_cast hm_eq
    calc (S : ℝ) = ∑ j : Fin (m' + 1), (d j : ℝ) := by simp [S]
      _ ≤ ∑ j : Fin (m' + 1), L / Real.log (q j : ℝ) :=
          Finset.sum_le_sum fun j _ => Nat.floor_le (div_nonneg hLpos.le (hlog_q_pos j).le)
      _ ≤ ∑ _j : Fin (m' + 1), L / Real.log (q 0 : ℝ) :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left hLpos.le hlog_q0_pos (hlog_q0_le j)
      _ = ((m' : ℝ) + 1) * (L / Real.log (q 0 : ℝ)) := by simp
      _ = (m : ℝ) * L / Real.log (q 0 : ℝ) := by rw [hmR]; ring
  -- Verify height-denominator domination for Roth's Lemma
  have hdom : ∀ j : Fin (m' + 1),
      ((polyHeight P : ℝ) * (∏ i : Fin (m' + 1), (2 : ℝ) ^ (d i))) ^ B < (q j : ℝ) ^ (d j) := by
    intro j
    have hprod2 : (∏ i : Fin (m' + 1), (2 : ℝ) ^ (d i)) = (2 : ℝ) ^ S := by
      rw [Finset.prod_pow_eq_pow_sum]
    have hHT_le : (polyHeight P : ℝ) * (∏ i : Fin (m' + 1), (2 : ℝ) ^ (d i)) ≤ C_ht ^ S := by
      rw [hprod2]
      have hHle : (polyHeight P : ℝ) ≤ ((12 * Hf : ℕ) : ℝ) ^ S := by exact_mod_cast hP_ht
      calc (polyHeight P : ℝ) * (2 : ℝ) ^ S
          ≤ ((12 * Hf : ℕ) : ℝ) ^ S * (2 : ℝ) ^ S :=
            mul_le_mul_of_nonneg_right hHle (pow_nonneg (by norm_num) _)
        _ = C_ht ^ S := by
            rw [← mul_pow]; congr 1; dsimp [C_ht]; push_cast; ring
    have hLHS_le : ((polyHeight P : ℝ) * (∏ i : Fin (m' + 1), (2 : ℝ) ^ (d i))) ^ B ≤
        C_ht ^ (B * S) := by
      calc ((polyHeight P : ℝ) * (∏ i : Fin (m' + 1), (2 : ℝ) ^ (d i))) ^ B
          ≤ (C_ht ^ S) ^ B := by gcongr
        _ = C_ht ^ (B * S) := by rw [← pow_mul, mul_comm]
    suffices hstrict : C_ht ^ (B * S) < (q j : ℝ) ^ (d j) from lt_of_le_of_lt hLHS_le hstrict
    have hCht_pos : 0 < C_ht := by linarith
    have hqj_pos : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast (show 0 < q j by have := hq_ge2 j; omega)
    rw [← Real.log_lt_log_iff (pow_pos hCht_pos _) (pow_pos hqj_pos _),
      Real.log_pow, Real.log_pow]
    push_cast
    have hlogCht_nn : 0 ≤ Real.log C_ht := Real.log_nonneg (by linarith)
    have h1 : (B : ℝ) * (S : ℝ) * Real.log C_ht ≤
        (B : ℝ) * ((m : ℝ) * L / Real.log (q 0 : ℝ)) * Real.log C_ht := by
      have hBnn : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      have := mul_le_mul_of_nonneg_left hS_le hBnn
      exact mul_le_mul_of_nonneg_right this hlogCht_nn
    have h2 : 2 * (B : ℝ) * (m : ℝ) * Real.log C_ht < Real.log (q 0 : ℝ) := by
      have := le_max_right (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht)
      linarith
    have h3 : (B : ℝ) * ((m : ℝ) * L / Real.log (q 0 : ℝ)) * Real.log C_ht < (1 / 2 : ℝ) * L := by
      have heq : (B : ℝ) * ((m : ℝ) * L / Real.log (q 0 : ℝ)) * Real.log C_ht =
          ((B : ℝ) * (m : ℝ) * Real.log C_ht / Real.log (q 0 : ℝ)) * L := by ring
      rw [heq]
      refine mul_lt_mul_of_pos_right ?_ hLpos
      rw [div_lt_iff₀ hlog_q0_pos]
      linarith
    have h4 := hd_log_ge j
    linarith
  -- Verify `VanishesBelow (P.map ℚ) (p/q) d (1/64)` via `taylor_vanish_at_pq`
  have hvan_pq : VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
      (fun j => (p j : ℚ) / (q j : ℚ)) d (1 / 64 : ℝ) := by
    have hlogC1 : 40 * Real.log (((192 * Hf : ℕ) : ℝ) * (1 + |α|)) < Real.log (q 0 : ℝ) := by
      have := le_max_left (40 * Real.log C_1) (2 * (B : ℝ) * (m : ℝ) * Real.log C_ht)
      dsimp only [C_1] at this
      linarith
    exact taylor_vanish_at_pq hHf1 hLpos hP_deg hP_ht (by simpa [hm_eq] using hP_van)
      hd_ge1 hq_ge2 happrox hd_log_le hd_log_ge (by simpa [hm_eq, S] using hS_le)
      hlog_q0_pos hlogC1
  -- Contradict Roth's Lemma!
  exact hRoth P d p q hP_ne hP_deg hd_ge1 (fun j => by have := hq_ge2 j; omega)
    hcop hd_ratio hdom hvan_pq

/-- **Roth's Theorem (1955) with exponent `9/4` (pure natural-power form):**
for every real algebraic irrational `α`, there exists `c > 0` such that
`c ≤ |α - p / q| ^ 4 * q ^ 9` for all integers `p` and positive naturals `q`. -/
theorem roth_theorem_9_4 (α : ℝ)
    (halg : ∃ f : Polynomial ℤ, f ≠ 0 ∧ Polynomial.aeval α f = 0)
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c ≤ |α - (p : ℝ) / (q : ℝ)| ^ 4 * (q : ℝ) ^ 9 := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := roth_finite_9_4 α halg hirr
  let S_fin : Finset (ℤ × ℕ) :=
    insert (0, 1) ((Finset.Icc (1 : ℕ) Q₀).biUnion fun q =>
      (Finset.Icc (⌊(q : ℝ) * α⌋ - (q : ℤ) - 1) (⌈(q : ℝ) * α⌉ + (q : ℤ) + 1)).image fun p => (p, q))
  have hS_ne : S_fin.Nonempty := Finset.insert_nonempty _ _
  let val : ℤ × ℕ → ℝ := fun pq => |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ^ 4 * (pq.2 : ℝ) ^ 9
  let c : ℝ := min 1 (S_fin.inf' hS_ne val)
  have hval_pos : ∀ pq ∈ S_fin, 0 < val pq := by
    intro pq hpq
    have hq_pos : 0 < pq.2 := by
      simp only [S_fin, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hpq
      rcases hpq with rfl | ⟨q, ⟨hq1, _⟩, p, _, rfl⟩
      · omega
      · exact hq1
    have hne : α - (pq.1 : ℝ) / (pq.2 : ℝ) ≠ 0 := by
      intro h0
      have heq : (((pq.1 : ℚ) / (pq.2 : ℚ) : ℚ) : ℝ) = α := by
        push_cast; linarith
      exact hirr ((pq.1 : ℚ) / (pq.2 : ℚ)) heq
    have habs : 0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| := abs_pos.mpr hne
    have hqR : (0 : ℝ) < (pq.2 : ℝ) := Nat.cast_pos.mpr hq_pos
    exact mul_pos (pow_pos habs 4) (pow_pos hqR 9)
  have hc_pos : 0 < c := by
    refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]
    exact hval_pos
  refine ⟨c, hc_pos, ?_⟩
  intro p q hq
  let g : ℕ := Nat.gcd p.natAbs q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p.natAbs hq
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right p.natAbs q
  have hg_dvd_p : (g : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left p.natAbs q)
  let p' : ℤ := p / (g : ℤ)
  let q' : ℕ := q / g
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hg_dvd_q) hg_pos
  have hq'_le : q' ≤ q := Nat.div_le_self q g
  have hcop' : IsCoprime p' (q' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hnat : p'.natAbs = p.natAbs / g := by
      have hp_eq : p = (g : ℤ) * p' := (Int.mul_ediv_cancel' hg_dvd_p).symm
      have habs : p.natAbs = g * p'.natAbs := by
        rw [hp_eq, Int.natAbs_mul, Int.natAbs_natCast]
      rw [habs, Nat.mul_div_cancel_left _ hg_pos]
    change Nat.gcd p'.natAbs (q' : ℤ).natAbs = 1
    rw [Int.natAbs_natCast, hnat]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac : (p : ℝ) / (q : ℝ) = (p' : ℝ) / (q' : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hq'R : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq'_pos.ne'
    have hp_eq : (p : ℝ) = (g : ℝ) * (p' : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' hg_dvd_p).symm
    have hq_eq : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_q).symm
    rw [hp_eq, hq_eq]
    field_simp [hgR, hq'R]
  have hmono : val (p', q') ≤ |α - (p : ℝ) / (q : ℝ)| ^ 4 * (q : ℝ) ^ 9 := by
    dsimp only [val]
    rw [hfrac]
    gcongr
  refine le_trans ?_ hmono
  by_cases hbig : Q₀ < q'
  · exact (min_le_left _ _).trans (hQ₀ p' q' hbig hcop')
  · by_cases hfar : 1 ≤ |α - (p' : ℝ) / (q' : ℝ)|
    · have h1 : (1 : ℝ) ≤ val (p', q') := by
        dsimp only [val]
        have hq1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_pos
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hfar) (one_le_pow₀ hq1)
      exact (min_le_left _ _).trans h1
    · push Not at hfar
      have hmem : (p', q') ∈ S_fin := by
        simp only [S_fin, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
        right
        refine ⟨q', ⟨hq'_pos, by omega⟩, p', ⟨?_, ?_⟩, rfl⟩
        · have hq'R : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
          have hsub : -(q' : ℝ) < (q' : ℝ) * α - (p' : ℝ) ∧ (q' : ℝ) * α - (p' : ℝ) < (q' : ℝ) := by
            have h1 := abs_lt.mp hfar
            have hmul1 := mul_lt_mul_of_pos_left h1.1 hq'R
            have hmul2 := mul_lt_mul_of_pos_left h1.2 hq'R
            have heq : (q' : ℝ) * (α - (p' : ℝ) / (q' : ℝ)) = (q' : ℝ) * α - (p' : ℝ) := by
              field_simp [hq'R.ne']
            rw [heq] at hmul1 hmul2
            exact ⟨by linarith, by linarith⟩
          have hfl : ((⌊(q' : ℝ) * α⌋ : ℤ) : ℝ) ≤ (q' : ℝ) * α := Int.floor_le _
          have hR : ((⌊(q' : ℝ) * α⌋ - (q' : ℤ) - 1 : ℤ) : ℝ) ≤ (p' : ℝ) := by
            push_cast; linarith
          exact_mod_cast hR
        · have hq'R : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
          have hsub : -(q' : ℝ) < (q' : ℝ) * α - (p' : ℝ) := by
            have h1 := (abs_lt.mp hfar).1
            have hmul1 := mul_lt_mul_of_pos_left h1 hq'R
            have heq : (q' : ℝ) * (α - (p' : ℝ) / (q' : ℝ)) = (q' : ℝ) * α - (p' : ℝ) := by
              field_simp [hq'R.ne']
            rw [heq] at hmul1
            linarith
          have hce : (q' : ℝ) * α ≤ ((⌈(q' : ℝ) * α⌉ : ℤ) : ℝ) := Int.le_ceil _
          have hR : (p' : ℝ) ≤ ((⌈(q' : ℝ) * α⌉ + (q' : ℤ) + 1 : ℤ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast hR
      exact (min_le_right _ _).trans (Finset.inf'_le val hmem)

end RothPart3

namespace RothPart4

open Finset RothPart3 OMA.S_mo_67057 OMA.R_mo_67057_R1

-- ### 1. Dehomogenization and Squarefreeness Transfer for Homogeneous Binary Forms

private noncomputable def dehomog {R : Type*} [CommRing R] :
    MvPolynomial (Fin 2) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (1 : Polynomial R)]

private lemma dehomog_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : MvPolynomial (Fin 2) R) :
    dehomog (MvPolynomial.map φ F) = (dehomog F).map φ := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [dehomog]
  | add P Q ihP ihQ => rw [map_add, map_add, map_add, ihP, ihQ, Polynomial.map_add]
  | mul_X P i ihP =>
    rw [map_mul, MvPolynomial.map_X, map_mul, map_mul, ihP, Polynomial.map_mul]
    fin_cases i <;> simp [dehomog]

private lemma coeff_dehomog_of_isHomogeneous {R : Type*} [CommRing R] {r : ℕ}
    {F : MvPolynomial (Fin 2) R} (hF : F.IsHomogeneous r) (k : ℕ) :
    (dehomog F).coeff k =
      if k ≤ r then MvPolynomial.coeff (Finsupp.single 0 k + Finsupp.single 1 (r - k)) F else 0 := by
  classical
  have hdehom : dehomog F = ∑ γ ∈ F.support, Polynomial.monomial (γ 0) (MvPolynomial.coeff γ F) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [dehomog, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_pow, mul_one, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hdehom, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hkr : k ≤ r
  · rw [if_pos hkr]
    let γ₀ : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (r - k)
    have hγ₀_eq : ∀ γ ∈ F.support, γ 0 = k ↔ γ = γ₀ := by
      intro γ hγ
      have hdeg : γ 0 + γ 1 = r := by
        have h1 := hF (MvPolynomial.mem_support_iff.mp hγ)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h1
      constructor
      · intro h0
        ext j
        fin_cases j
        · simp [γ₀, h0]
        · simp [γ₀]; omega
      · intro heq; rw [heq]; simp [γ₀]
    by_cases hmem : γ₀ ∈ F.support
    · rw [Finset.sum_eq_single γ₀ (fun γ hγ hne => if_neg (fun h => hne ((hγ₀_eq γ hγ).mp h)))
        (fun h => absurd hmem h), if_pos (by simp [γ₀])]
    · rw [Finset.sum_eq_zero (fun γ hγ => if_neg (fun h => hmem ((hγ₀_eq γ hγ).mp h ▸ hγ)))]
      exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  · rw [if_neg hkr]
    refine Finset.sum_eq_zero fun γ hγ => if_neg fun h0 => hkr ?_
    have hdeg : γ 0 + γ 1 = r := by
      have h1 := hF (MvPolynomial.mem_support_iff.mp hγ)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h1
    omega

private lemma eq_of_isHomogeneous_of_dehomog_eq {R : Type*} [CommRing R] {r : ℕ}
    {A B : MvPolynomial (Fin 2) R}
    (hA : A.IsHomogeneous r) (hB : B.IsHomogeneous r)
    (heq : dehomog A = dehomog B) : A = B := by
  ext γ
  by_cases hdeg : γ 0 + γ 1 = r
  · have hγ : γ = Finsupp.single 0 (γ 0) + Finsupp.single 1 (r - γ 0) := by
      ext j
      fin_cases j
      · simp
      · simp; omega
    have hkr : γ 0 ≤ r := by omega
    have h1 := coeff_dehomog_of_isHomogeneous hA (γ 0)
    have h2 := coeff_dehomog_of_isHomogeneous hB (γ 0)
    rw [if_pos hkr] at h1 h2
    rw [hγ, ← h1, ← h2, heq]
  · have hA0 : MvPolynomial.coeff γ A = 0 := by
      by_contra hne
      have h1 : γ 0 + γ 1 = r := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hA hne
      exact hdeg h1
    have hB0 : MvPolynomial.coeff γ B = 0 := by
      by_contra hne
      have h1 : γ 0 + γ 1 = r := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hB hne
      exact hdeg h1
    rw [hA0, hB0]

private noncomputable def homog {R : Type*} [CommRing R] (g : Polynomial R) :
    MvPolynomial (Fin 2) R :=
  ∑ k ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C (g.coeff k) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (g.natDegree - k)

private lemma homog_isHomogeneous {R : Type*} [CommRing R] (g : Polynomial R) :
    (homog g).IsHomogeneous g.natDegree := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hkle : k ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hC : (MvPolynomial.C (g.coeff k) : MvPolynomial (Fin 2) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hX0 : (MvPolynomial.X (0 : Fin 2) ^ k : MvPolynomial (Fin 2) R).IsHomogeneous k := by
    simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow k
  have hX1 : (MvPolynomial.X (1 : Fin 2) ^ (g.natDegree - k) : MvPolynomial (Fin 2) R).IsHomogeneous
      (g.natDegree - k) := by
    simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow (g.natDegree - k)
  have h1 := (hC.mul hX0).mul hX1
  have hsum : 0 + k + (g.natDegree - k) = g.natDegree := by omega
  rwa [hsum] at h1

private lemma dehomog_homog {R : Type*} [CommRing R] (g : Polynomial R) :
    dehomog (homog g) = g := by
  simp only [homog, map_sum, map_mul, map_pow, dehomog, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_pow, mul_one]
  exact (Polynomial.as_sum_range_C_mul_X_pow g).symm

private lemma dehomog_degree_and_squarefree {r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hr : 3 ≤ r) (hF : F.IsHomogeneous r)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) :
    let f := dehomog F
    f ≠ 0 ∧ r - 1 ≤ f.natDegree ∧ f.natDegree ≤ r ∧
      Squarefree (f.map (Int.castRingHom ℚ)) := by
  intro f
  let FQ : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (Int.castRingHom ℚ) F
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hFQ_hom : FQ.IsHomogeneous r := hF.map (Int.castRingHom ℚ)
  have hdehomQ : dehomog FQ = fQ := dehomog_map (Int.castRingHom ℚ) F
  have hdeg_le : f.natDegree ≤ r := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeff_dehomog_of_isHomogeneous hF k, if_neg (by omega)]
  have hnot_unit_X1 : ¬ IsUnit (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) := by
    intro hu
    have h0 := hu.map (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ)))
    simp at h0
  have hdeg_ge : r - 1 ≤ f.natDegree := by
    by_contra hlt
    have hlt' : f.natDegree ≤ r - 2 := by omega
    have hX1_dvd : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) *
        MvPolynomial.X (1 : Fin 2) ∣ FQ := by
      let G : MvPolynomial (Fin 2) ℚ :=
        ∑ k ∈ Finset.range (r - 1),
          MvPolynomial.C ((f.coeff k : ℤ) : ℚ) * MvPolynomial.X 0 ^ k *
            MvPolynomial.X 1 ^ (r - 2 - k)
      refine ⟨G, ?_⟩
      have hG_hom : G.IsHomogeneous (r - 2) := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
        have hkle : k ≤ r - 2 := by have := Finset.mem_range.mp hk; omega
        have h1 := ((MvPolynomial.isHomogeneous_C (Fin 2) ((f.coeff k : ℤ) : ℚ)).mul
          (by simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow k)).mul
          (by simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (r - 2 - k))
        have hsum : 0 + k + (r - 2 - k) = r - 2 := by omega
        rwa [hsum] at h1
      have hRHS_hom : (MvPolynomial.X (1 : Fin 2) * MvPolynomial.X (1 : Fin 2) * G).IsHomogeneous r := by
        have h1 := ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).mul
          (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2))).mul hG_hom
        have hsum : 1 + 1 + (r - 2) = r := by omega
        rwa [hsum] at h1
      refine eq_of_isHomogeneous_of_dehomog_eq hFQ_hom hRHS_hom ?_
      rw [hdehomQ, map_mul, map_mul]
      have hX1d : dehomog (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = 1 := by
        simp [dehomog]
      rw [hX1d, one_mul, one_mul]
      simp only [G, map_sum, map_mul, map_pow, dehomog, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_pow, mul_one]
      have hfQ_deg : fQ.natDegree ≤ r - 2 := Polynomial.natDegree_map_le.trans hlt'
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := fQ) (n := r - 1) (by omega)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [fQ, Polynomial.coeff_map]
    exact hnot_unit_X1 (hsq _ hX1_dvd)
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg_ge
    omega
  have hfQ_ne : fQ ≠ 0 := fun h0 =>
    hf_ne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa [fQ] using h0))
  have hfQ_sq : Squarefree fQ := by
    intro g hg
    obtain ⟨q, hq⟩ := hg
    have hgne : g ≠ 0 := fun h0 => hfQ_ne (by rw [hq, h0, zero_mul, zero_mul])
    have hqne : q ≠ 0 := fun h0 => hfQ_ne (by rw [hq, h0, mul_zero])
    have hdeg_sum : g.natDegree + g.natDegree + q.natDegree ≤ r := by
      have h1 : fQ.natDegree = (g * g).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (mul_ne_zero hgne hgne) hqne]
      have h2 : (g * g).natDegree = g.natDegree + g.natDegree :=
        Polynomial.natDegree_mul hgne hgne
      have h3 : fQ.natDegree ≤ r := Polynomial.natDegree_map_le.trans hdeg_le
      omega
    let s := r - (g.natDegree + g.natDegree + q.natDegree)
    let G := homog g
    let Q := homog q
    have hRHS_hom : (G * G * (Q * MvPolynomial.X (1 : Fin 2) ^ s)).IsHomogeneous r := by
      have h1 := ((homog_isHomogeneous g).mul (homog_isHomogeneous g)).mul
        ((homog_isHomogeneous q).mul (by simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow s))
      have hsum : g.natDegree + g.natDegree + (q.natDegree + s) = r := by omega
      rwa [hsum] at h1
    have hFQ_eq : FQ = G * G * (Q * MvPolynomial.X (1 : Fin 2) ^ s) := by
      refine eq_of_isHomogeneous_of_dehomog_eq hFQ_hom hRHS_hom ?_
      rw [hdehomQ, map_mul, map_mul, map_mul, map_pow, dehomog_homog, dehomog_homog]
      have hX1d : dehomog (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = 1 := by
        simp [dehomog]
      rw [hX1d, one_pow, mul_one, hq]
    have hGu : IsUnit G := hsq G ⟨Q * MvPolynomial.X (1 : Fin 2) ^ s, hFQ_eq⟩
    have hgu : IsUnit (dehomog G) := hGu.map dehomog
    rwa [dehomog_homog] at hgu
  exact ⟨hf_ne, hdeg_ge, hdeg_le, hfQ_sq⟩

-- ### 2. Complex Root Factorization and Per-Root Lower Bound

private lemma eval_C_eq_pow_mul_dehomog {r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous r) (x y : ℤ) (hy : y ≠ 0) :
    ((MvPolynomial.eval ![x, y] F : ℤ) : ℂ) =
      (y : ℂ) ^ r *
        ((dehomog F).map (Int.castRingHom ℂ)).eval (((x : ℝ) / (y : ℝ) : ℝ) : ℂ) := by
  have hQ := OMA.R_mo_67057_R1.eval_eq_pow_mul_dehomog hF x y hy
  have hC := congrArg (algebraMap ℚ ℂ) hQ
  simp only [map_intCast, map_mul, map_pow] at hC
  rw [hC]
  congr 1
  have hpoly : MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, (1 : Polynomial ℚ)]
      (MvPolynomial.map (Int.castRingHom ℚ) F) = (dehomog F).map (Int.castRingHom ℚ) :=
    dehomog_map (Int.castRingHom ℚ) F
  rw [hpoly, Polynomial.eval_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
  have hdegC : ((dehomog F).map (Int.castRingHom ℂ)).natDegree =
      ((dehomog F).map (Int.castRingHom ℚ)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  rw [hdegC]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.coeff_map, map_mul, map_pow, map_div₀, map_intCast, eq_intCast]
  push_cast
  rfl

/-- **Main Theorem (`mo-67057.R1.H2`):** Large-height extinction for squarefree homogeneous binary
forms of degree `r ≥ 3`. -/
theorem thue_large_height_extinction : OMA.R_mo_67057_R1.H2 := by
  classical
  intro r F hr hF hsq
  set f := dehomog F
  obtain ⟨hf_ne, hdeg_ge, hdeg_le, hfQ_sq⟩ := dehomog_degree_and_squarefree hr hF hsq
  set d := f.natDegree
  have hd_ge2 : 2 ≤ d := by omega
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  let fC : Polynomial ℂ := f.map (Int.castRingHom ℂ)
  have hfC_eq : fC = fQ.map (algebraMap ℚ ℂ) := by
    dsimp only [fC, fQ]
    rw [Polynomial.map_map]
    congr 1
  have hfC_deg : fC.natDegree = d := by
    dsimp only [fC, d]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hfQ_sep : fQ.Separable := PerfectField.separable_iff_squarefree.mpr hfQ_sq
  have hfC_sep : fC.Separable := by
    rw [hfC_eq]
    exact hfQ_sep.map
  have hnodup : fC.roots.Nodup := Polynomial.nodup_roots hfC_sep
  have hsplits : fC.Splits := IsAlgClosed.splits fC
  have hcard_roots : fC.roots.card = d := by
    rw [← hfC_deg]
    exact hsplits.natDegree_eq_card_roots.symm
  -- Index the `d` distinct complex roots as `α : Fin d → ℂ`
  let rootList : List ℂ := fC.roots.toList
  have hlen : rootList.length = d := by
    simp [rootList, hcard_roots]
  have hlist_nodup : rootList.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact hnodup
  let α : Fin d → ℂ := fun i => rootList.get (i.cast hlen.symm)
  have hα_inj : Function.Injective α := by
    intro i j hij
    have h1 := (List.nodup_iff_injective_get.mp hlist_nodup) hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hα_root : ∀ i : Fin d, fC.eval (α i) = 0 := by
    intro i
    have hmem : α i ∈ fC.roots := by
      have : α i ∈ rootList := List.get_mem _ _
      exact Multiset.mem_toList.mp this
    exact (Polynomial.mem_roots (by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hfC_deg, Polynomial.natDegree_zero] at this
      omega)).mp hmem
  have hfC_eval : ∀ z : ℂ, fC.eval z = ((f.leadingCoeff : ℤ) : ℂ) * ∏ i : Fin d, (z - α i) := by
    intro z
    have hprod_eq : fC = Polynomial.C fC.leadingCoeff *
        (fC.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (hsplits.natDegree_eq_card_roots.symm)).symm
    have hlc : fC.leadingCoeff = ((f.leadingCoeff : ℤ) : ℂ) := by
      dsimp only [fC]
      exact Polynomial.leadingCoeff_map_of_injective Int.cast_injective f
    conv_lhs => rw [hprod_eq]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hlc, Polynomial.eval_multiset_prod]
    congr 1
    have hms : fC.roots = (List.ofFn α : Multiset ℂ) := by
      have hrl : (rootList : Multiset ℂ) = fC.roots := Multiset.coe_toList fC.roots
      rw [← hrl]
      congr 1
      refine List.ext_get (by simp [hlen]) fun n h1 h2 => ?_
      simp [α]
    rw [hms, Multiset.map_coe, Multiset.map_coe, Multiset.prod_coe]
    rw [List.map_map, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => by simp
  have hlc_ge1 : (1 : ℝ) ≤ |((f.leadingCoeff : ℤ) : ℝ)| := by
    have hne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    exact_mod_cast Int.one_le_abs hne
  -- Per-root Roth/rational/nonreal constant `c_i > 0`
  have hper_root : ∀ i : Fin d, ∃ c : ℝ, 0 < c ∧
      ∀ (x y : ℤ), y ≠ 0 → MvPolynomial.eval ![x, y] F ≠ 0 →
        c ≤ ‖(((x : ℝ) / (y : ℝ) : ℝ) : ℂ) - α i‖ ^ 4 * |(y : ℝ)| ^ 9 := by
    intro i
    by_cases him : (α i).im ≠ 0
    · refine ⟨|(α i).im| ^ 4, pow_pos (abs_pos.mpr him) 4, fun x y hy _ => ?_⟩
      have hnorm : |(α i).im| ≤ ‖(((x : ℝ) / (y : ℝ) : ℝ) : ℂ) - α i‖ := by
        have h1 := Complex.abs_im_le_norm ((((x : ℝ) / (y : ℝ) : ℝ) : ℂ) - α i)
        simpa using h1
      have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
      calc |(α i).im| ^ 4
          = |(α i).im| ^ 4 * 1 := (mul_one _).symm
        _ ≤ ‖(((x : ℝ) / (y : ℝ) : ℝ) : ℂ) - α i‖ ^ 4 * |(y : ℝ)| ^ 9 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hnorm 4) (one_le_pow₀ hy1)
              zero_le_one (pow_nonneg (norm_nonneg _) 4)
    · push Not at him
      have hα_real : α i = ((α i).re : ℂ) := by
        apply Complex.ext <;> simp [him]
      by_cases hrat : ∃ q_r : ℚ, (q_r : ℝ) = (α i).re
      · obtain ⟨q_r, hqr⟩ := hrat
        have hden_pos : (0 : ℝ) < (q_r.den : ℝ) := Nat.cast_pos.mpr q_r.pos
        refine ⟨1 / (q_r.den : ℝ) ^ 4, div_pos zero_lt_one (pow_pos hden_pos 4), fun x y hy hFne => ?_⟩
        have hne_rat : (x : ℚ) / (y : ℚ) ≠ q_r := by
          intro heq
          have hCeq : (((x : ℝ) / (y : ℝ) : ℝ) : ℂ) = α i := by
            rw [hα_real, ← hqr]
            have hR : ((x : ℝ) / (y : ℝ)) = (q_r : ℝ) := by
              have hcast := congrArg (Rat.cast (K := ℝ)) heq
              simpa [Rat.cast_div, Rat.cast_intCast] using hcast
            rw [hR]
          have hval := eval_C_eq_pow_mul_dehomog hF x y hy
          rw [hCeq, hα_root i, mul_zero] at hval
          exact hFne (Int.cast_eq_zero.mp hval)
        have hnum_ne : x * (q_r.den : ℤ) - q_r.num * y ≠ 0 := by
          intro h0
          apply hne_rat
          have hyQ : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
          have hdenQ : (q_r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q_r.pos.ne'
          have hQ : (x : ℚ) * (q_r.den : ℚ) = (q_r.num : ℚ) * (y : ℚ) := by
            have := congrArg (Int.cast (R := ℚ)) (sub_eq_zero.mp h0)
            simpa using this
          rw [div_eq_iff hyQ, ← Rat.num_div_den q_r]
          field_simp [hdenQ]
          linarith
        have hnum_ge1 : (1 : ℝ) ≤ |((x * (q_r.den : ℤ) - q_r.num * y : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs hnum_ne
        have hnorm_eq : ‖(((x : ℝ) / (y : ℝ) : ℝ) : ℂ) - α i‖ =
            |((x * (q_r.den : ℤ) - q_r.num * y : ℤ) : ℝ)| / ((q_r.den : ℝ) * |(y : ℝ)|) := by
          rw [hα_real, ← hqr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hyR : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
          have hqr_def : (q_r : ℝ) = (q_r.num : ℝ) / (q_r.den : ℝ) := Rat.cast_def q_r
          rw [hqr_def]
          have hsub : (x : ℝ) / (y : ℝ) - (q_r.num : ℝ) / (q_r.den : ℝ) =
              ((x * (q_r.den : ℤ) - q_r.num * y : ℤ) : ℝ) / ((q_r.den : ℝ) * (y : ℝ)) := by
            push_cast
            field_simp [hyR, hden_pos.ne']
          rw [hsub, abs_div, abs_mul, abs_of_pos hden_pos]
        have hnorm_ge : 1 / ((q_r.den : ℝ) * |(y : ℝ)|) ≤ ‖(((x : ℝ) / (y : ℝ) : ℝ) : ℂ) - α i‖ := by
          rw [hnorm_eq]
          exact div_le_div_of_nonneg_right hnum_ge1 (mul_nonneg hden_pos.le (abs_nonneg _))
        have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
        have hy_pos : (0 : ℝ) < |(y : ℝ)| := lt_of_lt_of_le zero_lt_one hy1
        calc 1 / (q_r.den : ℝ) ^ 4
            ≤ (1 / (q_r.den : ℝ) ^ 4) * |(y : ℝ)| ^ 5 :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy1)
          _ = (1 / ((q_r.den : ℝ) * |(y : ℝ)|)) ^ 4 * |(y : ℝ)| ^ 9 := by
              field_simp [hden_pos.ne', hy_pos.ne']
          _ ≤ ‖(((x : ℝ) / (y : ℝ) : ℝ) : ℂ) - α i‖ ^ 4 * |(y : ℝ)| ^ 9 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnorm_ge 4) (by positivity)
      · push Not at hrat
        have hrootR : Polynomial.aeval (α i).re f = 0 := by
          have h1 := hα_root i
          rw [hα_real] at h1
          have hcast : (((Polynomial.aeval (α i).re f : ℝ) : ℂ)) = fC.eval ((α i).re : ℂ) := by
            dsimp only [fC]
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_map,
              Polynomial.eval₂_eq_sum_range, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp
          rw [← hcast] at h1
          exact Complex.ofReal_eq_zero.mp h1
        obtain ⟨c, hcpos, hroth⟩ := roth_theorem_9_4 (α i).re ⟨f, hf_ne, hrootR⟩ hrat
        refine ⟨c, hcpos, fun x y hy _ => ?_⟩
        let p : ℤ := if 0 < y then x else -x
        let q : ℕ := y.natAbs
        have hq_pos : 0 < q := Int.natAbs_pos.mpr hy
        have hfrac : (p : ℝ) / (q : ℝ) = (x : ℝ) / (y : ℝ) := by
          dsimp only [p, q]
          by_cases hypos : 0 < y
          · rw [if_pos hypos]
            have hqeq : (y.natAbs : ℝ) = (y : ℝ) := by
              have hZ : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hypos.le
              rw [← Int.cast_natCast, hZ]
            rw [hqeq]
          · rw [if_neg hypos]
            have hqeq : (y.natAbs : ℝ) = -(y : ℝ) := by
              have hZ : (y.natAbs : ℤ) = -y := Int.ofNat_natAbs_of_nonpos (by omega)
              rw [← Int.cast_natCast, hZ, Int.cast_neg]
            rw [hqeq, Int.cast_neg, neg_div_neg_eq]
        have hqabs : (q : ℝ) = |(y : ℝ)| := by
          dsimp only [q]
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hnorm_eq : ‖(((x : ℝ) / (y : ℝ) : ℝ) : ℂ) - α i‖ = |(α i).re - (p : ℝ) / (q : ℝ)| := by
          conv_lhs => rw [hα_real]
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hfrac, abs_sub_comm]
        rw [hnorm_eq, ← hqabs]
        exact hroth p q hq_pos
  choose c_i hc_i_pos hc_i_bd using hper_root
  have hd_pos : 0 < d := by omega
  let i0 : Fin d := ⟨0, hd_pos⟩
  let c_root : ℝ := Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩ c_i
  have hc_root_pos : 0 < c_root := (Finset.lt_inf'_iff _).mpr fun i _ => hc_i_pos i
  -- Minimum root separation `δ_sep > 0`
  let offDiag : Finset (Fin d × Fin d) := Finset.univ.filter fun ij => ij.1 ≠ ij.2
  have hoff_ne : offDiag.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h
    have := congrArg Fin.val h
    simp at this
  let δ_sep : ℝ := offDiag.inf' hoff_ne fun ij => ‖α ij.1 - α ij.2‖
  have hδ_pos : 0 < δ_sep := by
    rw [Finset.lt_inf'_iff]
    intro ij hij
    have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne (hα_inj h))
  let R_max : ℝ := 1 + ∑ i : Fin d, ‖α i‖
  have hR_ge1 : (1 : ℝ) ≤ R_max := by
    dsimp [R_max]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (α i)]
  have hα_lt_R : ∀ i : Fin d, ‖α i‖ < R_max := by
    intro i
    have hle : ‖α i‖ ≤ ∑ j : Fin d, ‖α j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (α j)) (Finset.mem_univ i)
    dsimp [R_max]; linarith
  -- Global constant `c_F > 0` such that `c_F * M ^ 3 ≤ h ^ 4` for all `(x, y) ∈ primSols F h` with `y ≠ 0, h > 0`
  let c_far : ℝ := 1 / (2 : ℝ) ^ (4 * d)
  let c_near : ℝ := (δ_sep / 2) ^ (4 * (d - 1)) * (1 / (2 * R_max) ^ 3) * c_root
  let c_F : ℝ := min c_far c_near
  have hc_far_pos : 0 < c_far := by positivity
  have hc_near_pos : 0 < c_near := by positivity
  have hc_F_pos : 0 < c_F := lt_min hc_far_pos hc_near_pos
  refine ⟨max 1 (⌈1 / c_F⌉ + 1), ?_⟩
  intro h hh ⟨x, y⟩ hp
  obtain ⟨hcop, hFxy⟩ := hp
  have hh1_gt : 1 < h := lt_of_le_of_lt (le_max_left _ _) hh
  have hh_pos : 0 < h := by omega
  have hhR_pos : (0 : ℝ) < (h : ℝ) := Int.cast_pos.mpr hh_pos
  have hFne : MvPolynomial.eval ![x, y] F ≠ 0 := by rw [hFxy]; omega
  -- Case 1: y = 0
  by_cases hy0 : y = 0
  · subst hy0
    have hux : IsUnit x := isCoprime_zero_right.mp hcop
    have hx1 : x.natAbs = 1 := by
      rcases Int.isUnit_iff.mp hux with rfl | rfl <;> rfl
    have hh1 : 1 ≤ h.natAbs := by omega
    have hsq1 : 1 ≤ h.natAbs ^ 2 := by nlinarith
    simp [hx1, hsq1]
  -- Case 2: y ≠ 0; prove `c_F * (M : ℝ) ^ 3 ≤ (h : ℝ) ^ 4`
  set M := max x.natAbs y.natAbs
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by
    have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy0
    have hM1 : 1 ≤ M := le_trans hy1 (le_max_right _ _)
    exact_mod_cast hM1
  have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy0
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := lt_of_lt_of_le zero_lt_one hy1
  set t : ℝ := (x : ℝ) / (y : ℝ)
  have hh_norm : (h : ℝ) = |(y : ℝ)| ^ r * |((f.leadingCoeff : ℤ) : ℝ)| *
      ∏ i : Fin d, ‖(t : ℂ) - α i‖ := by
    have hC := eval_C_eq_pow_mul_dehomog hF x y hy0
    rw [hFxy, hfC_eval] at hC
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hC
    simp only [Complex.norm_intCast, Complex.norm_mul, Complex.norm_pow, Complex.norm_prod] at hnorm
    rw [abs_of_pos hhR_pos] at hnorm
    simpa [mul_assoc, t] using hnorm
  have hmain_bd : c_F * (M : ℝ) ^ 3 ≤ (h : ℝ) ^ 4 := by
    by_cases hfar : 2 * R_max * |(y : ℝ)| < |(x : ℝ)|
    · -- Branch 2: `|x| > 2 * R_max * |y|`
      have hM_eq : (M : ℝ) = |(x : ℝ)| := by
        have hlt : |(y : ℝ)| < |(x : ℝ)| := by nlinarith
        have hltN : y.natAbs < x.natAbs := by
          have hxR : (x.natAbs : ℝ) = |(x : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          have hyR : (y.natAbs : ℝ) = |(y : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          exact_mod_cast (by linarith : (y.natAbs : ℝ) < (x.natAbs : ℝ))
        have hmax : M = x.natAbs := max_eq_left hltN.le
        rw [hmax, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have ht_gt : 2 * R_max < |t| := by
        dsimp only [t]
        rw [abs_div, lt_div_iff₀ hy_pos]
        exact hfar
      have hfac : ∀ i : Fin d, |t| / 2 ≤ ‖(t : ℂ) - α i‖ := by
        intro i
        have htri : ‖(t : ℂ)‖ - ‖α i‖ ≤ ‖(t : ℂ) - α i‖ := norm_sub_norm_le _ _
        rw [Complex.norm_real, Real.norm_eq_abs] at htri
        have hltR := hα_lt_R i
        linarith
      have hprod_ge : (|t| / 2) ^ d ≤ ∏ i : Fin d, ‖(t : ℂ) - α i‖ := by
        have h1 : (|t| / 2) ^ d = ∏ _i : Fin d, (|t| / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h1]
        exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => hfac i
      have hh_ge : (1 / (2 : ℝ) ^ d) * (M : ℝ) ^ 2 ≤ (h : ℝ) := by
        have h1 : |(y : ℝ)| ^ r * (|t| / 2) ^ d =
            (1 / (2 : ℝ) ^ d) * |(y : ℝ)| ^ (r - d) * |(x : ℝ)| ^ d := by
          dsimp only [t]
          rw [abs_div, div_pow, div_pow, show r = (r - d) + d from (Nat.sub_add_cancel hdeg_le).symm,
            pow_add]
          field_simp [hy_pos.ne']
          rw [Nat.add_sub_cancel, mul_comm]
        have hM2 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ d := pow_le_pow_right₀ hM_ge1 hd_ge2
        calc (1 / (2 : ℝ) ^ d) * (M : ℝ) ^ 2
            ≤ (1 / (2 : ℝ) ^ d) * (1 * (M : ℝ) ^ d) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hM2 (by positivity)
          _ ≤ (1 / (2 : ℝ) ^ d) * (|(y : ℝ)| ^ (r - d) * |(x : ℝ)| ^ d) := by
              rw [hM_eq]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (one_le_pow₀ hy1) (pow_nonneg (abs_nonneg _) _)
          _ = |(y : ℝ)| ^ r * (|t| / 2) ^ d := by linarith
          _ ≤ |(y : ℝ)| ^ r * 1 * ∏ i : Fin d, ‖(t : ℂ) - α i‖ := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left hprod_ge (pow_nonneg hy_pos.le _)
          _ ≤ |(y : ℝ)| ^ r * |((f.leadingCoeff : ℤ) : ℝ)| * ∏ i : Fin d, ‖(t : ℂ) - α i‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              exact mul_le_mul_of_nonneg_left hlc_ge1 (pow_nonneg hy_pos.le _)
          _ = (h : ℝ) := hh_norm.symm
      have hM38 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 8 := pow_le_pow_right₀ hM_ge1 (by omega)
      calc c_F * (M : ℝ) ^ 3
          ≤ c_far * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ c_far * (M : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hM38 hc_far_pos.le
        _ = ((1 / (2 : ℝ) ^ d) * (M : ℝ) ^ 2) ^ 4 := by
            dsimp only [c_far]
            rw [mul_pow, div_pow, one_pow, ← pow_mul, ← pow_mul, mul_comm d 4]
        _ ≤ (h : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hh_ge 4
    · -- Branch 3: `|x| ≤ 2 * R_max * |y|`
      push Not at hfar
      have hM_le_y : (M : ℝ) ≤ 2 * R_max * |(y : ℝ)| := by
        have hxR : (x.natAbs : ℝ) = |(x : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hyR : (y.natAbs : ℝ) = |(y : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hM_max : (M : ℝ) = max |(x : ℝ)| |(y : ℝ)| := by
          dsimp only [M]; rw [Nat.cast_max, hxR, hyR]
        rw [hM_max]
        exact max_le hfar (by nlinarith)
      obtain ⟨k, _, hk_min⟩ :=
        Finset.exists_min_image Finset.univ (fun i : Fin d => ‖(t : ℂ) - α i‖)
          ⟨i0, Finset.mem_univ i0⟩
      have hother : ∀ j ∈ Finset.univ.erase k, δ_sep / 2 ≤ ‖(t : ℂ) - α j‖ := by
        intro j hj
        have hjk : k ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hmem_off : (k, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
        have hδ_le : δ_sep ≤ ‖α k - α j‖ := Finset.inf'_le _ hmem_off
        have htri : ‖α k - α j‖ ≤ ‖(t : ℂ) - α k‖ + ‖(t : ℂ) - α j‖ := by
          have heq : α k - α j = -((t : ℂ) - α k) + ((t : ℂ) - α j) := by ring
          rw [heq]
          exact (norm_add_le _ _).trans (by rw [norm_neg])
        have hkj : ‖(t : ℂ) - α k‖ ≤ ‖(t : ℂ) - α j‖ := hk_min j (Finset.mem_univ j)
        linarith
      have hprod_erase : (δ_sep / 2) ^ (d - 1) ≤ ∏ j ∈ Finset.univ.erase k, ‖(t : ℂ) - α j‖ := by
        have hcard_e : (Finset.univ.erase k).card = d - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
        have h1 : (δ_sep / 2) ^ (d - 1) = ∏ _j ∈ Finset.univ.erase k, (δ_sep / 2) := by
          rw [Finset.prod_const, hcard_e]
        rw [h1]
        exact Finset.prod_le_prod (fun _ _ => by positivity) hother
      have hh_ge : |(y : ℝ)| ^ r * ‖(t : ℂ) - α k‖ * (δ_sep / 2) ^ (d - 1) ≤ (h : ℝ) := by
        rw [hh_norm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        calc |(y : ℝ)| ^ r * ‖(t : ℂ) - α k‖ * (δ_sep / 2) ^ (d - 1)
            = |(y : ℝ)| ^ r * 1 * (‖(t : ℂ) - α k‖ * (δ_sep / 2) ^ (d - 1)) := by ring
          _ ≤ |(y : ℝ)| ^ r * |((f.leadingCoeff : ℤ) : ℝ)| *
                (‖(t : ℂ) - α k‖ * ∏ j ∈ Finset.univ.erase k, ‖(t : ℂ) - α j‖) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hlc_ge1 (pow_nonneg hy_pos.le _))
                (mul_le_mul_of_nonneg_left hprod_erase (norm_nonneg _))
                (by positivity) (by positivity)
      have hc_k : c_root ≤ ‖(t : ℂ) - α k‖ ^ 4 * |(y : ℝ)| ^ 9 :=
        (Finset.inf'_le c_i (Finset.mem_univ k)).trans (hc_i_bd k x y hy0 hFne)
      have hy3_ge : (1 / (2 * R_max) ^ 3) * (M : ℝ) ^ 3 ≤ |(y : ℝ)| ^ 3 := by
        have hdiv : (M : ℝ) / (2 * R_max) ≤ |(y : ℝ)| := (div_le_iff₀ (by linarith)).mpr (by linarith)
        calc (1 / (2 * R_max) ^ 3) * (M : ℝ) ^ 3
            = ((M : ℝ) / (2 * R_max)) ^ 3 := by rw [div_pow]; ring
          _ ≤ |(y : ℝ)| ^ 3 := pow_le_pow_left₀ (by positivity) hdiv 3
      have hy_exp : |(y : ℝ)| ^ 3 ≤ |(y : ℝ)| ^ (4 * r - 9) :=
        pow_le_pow_right₀ hy1 (by omega)
      calc c_F * (M : ℝ) ^ 3
          ≤ c_near * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (δ_sep / 2) ^ (4 * (d - 1)) * ((1 / (2 * R_max) ^ 3) * (M : ℝ) ^ 3) * c_root := by
            dsimp only [c_near]; ring
        _ ≤ (δ_sep / 2) ^ (4 * (d - 1)) * |(y : ℝ)| ^ (4 * r - 9) *
              (‖(t : ℂ) - α k‖ ^ 4 * |(y : ℝ)| ^ 9) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (hy3_ge.trans hy_exp) (by positivity))
              hc_k hc_root_pos.le (by positivity)
        _ = (|(y : ℝ)| ^ r * ‖(t : ℂ) - α k‖ * (δ_sep / 2) ^ (d - 1)) ^ 4 := by
            have hpow_y : |(y : ℝ)| ^ (4 * r - 9) * |(y : ℝ)| ^ 9 = (|(y : ℝ)| ^ r) ^ 4 := by
              rw [← pow_add, Nat.sub_add_cancel (by omega), ← pow_mul, mul_comm]
            have hpow_d : ((δ_sep / 2) ^ (d - 1)) ^ 4 = (δ_sep / 2) ^ (4 * (d - 1)) := by
              rw [← pow_mul, mul_comm]
            rw [mul_pow, mul_pow, hpow_d]
            calc (δ_sep / 2) ^ (4 * (d - 1)) * |(y : ℝ)| ^ (4 * r - 9) *
                    (‖(t : ℂ) - α k‖ ^ 4 * |(y : ℝ)| ^ 9)
                = (|(y : ℝ)| ^ (4 * r - 9) * |(y : ℝ)| ^ 9) * ‖(t : ℂ) - α k‖ ^ 4 *
                    (δ_sep / 2) ^ (4 * (d - 1)) := by ring
              _ = (|(y : ℝ)| ^ r) ^ 4 * ‖(t : ℂ) - α k‖ ^ 4 *
                    (δ_sep / 2) ^ (4 * (d - 1)) := by rw [hpow_y]
        _ ≤ (h : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hh_ge 4
  -- Deduce `M ≤ h.natAbs ^ 2` from `c_F * M ^ 3 ≤ h ^ 4` and `h > ⌈1 / c_F⌉ + 1`
  by_contra hgt
  push Not at hgt
  have hgtR : ((h.natAbs ^ 2 : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hgt
  have hh_eq : (h.natAbs : ℝ) = (h : ℝ) := by
    have hZ : (h.natAbs : ℤ) = h := Int.natAbs_of_nonneg hh_pos.le
    rw [← Int.cast_natCast, hZ]
  rw [Nat.cast_pow, hh_eq] at hgtR
  have hlt1 : c_F * (h : ℝ) ^ 6 < c_F * (M : ℝ) ^ 3 := by
    refine mul_lt_mul_of_pos_left ?_ hc_F_pos
    have : ((h : ℝ) ^ 2) ^ 3 < (M : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hgtR (sq_nonneg _) (by omega)
    simpa [← pow_mul] using this
  have hbig : 1 / c_F < (h : ℝ) := by
    have hceil : 1 / c_F ≤ ((⌈1 / c_F⌉ : ℤ) : ℝ) := Int.le_ceil _
    have hltZ : (⌈1 / c_F⌉ + 1 : ℤ) < h := lt_of_le_of_lt (le_max_right _ _) hh
    have hltR : ((⌈1 / c_F⌉ : ℤ) : ℝ) + 1 < (h : ℝ) := by exact_mod_cast hltZ
    linarith
  have hch_gt1 : 1 < c_F * (h : ℝ) := (div_lt_iff₀ hc_F_pos).mp hbig |> fun h' => by linarith
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ h by omega)
  have hch2_gt1 : 1 < c_F * (h : ℝ) ^ 2 := by nlinarith
  have hpow4_pos : 0 < (h : ℝ) ^ 4 := pow_pos hhR_pos 4
  have hlt_h4 : (h : ℝ) ^ 4 < c_F * (h : ℝ) ^ 6 := by
    calc (h : ℝ) ^ 4 = 1 * (h : ℝ) ^ 4 := (one_mul _).symm
      _ < (c_F * (h : ℝ) ^ 2) * (h : ℝ) ^ 4 := mul_lt_mul_of_pos_right hch2_gt1 hpow4_pos
      _ = c_F * (h : ℝ) ^ 6 := by ring
  linarith

end RothPart4

theorem OMA.solution : OMA.R_mo_67057_R1.H2 :=
  RothPart4.thue_large_height_extinction
