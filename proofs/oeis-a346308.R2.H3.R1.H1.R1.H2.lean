import OMAReductions.R_oeis_a346308_R2_H3_R1_H1_R1
import Mathlib

-- Step oeis-a346308.R2.H3.R1.H1.R1.H2
-- Reduction by @MonMothma1ABY.
-- We use the exponent 9/4 case of Roth's theorem. The credited declarations
-- below are adapted from the checked proof of mo-67057.R1.H2 via the LTS Wiki.
-- Parts 1 and 2 give the small integer kernel and the nonvanishing lemma.
-- Part 3 constructs the auxiliary polynomial and proves the rational bound.
-- BeattyRatio then specializes it to the two linear forms in this step.

namespace RothPart1

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L40-L109 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L115-L132 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L137-L152 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L155-L167 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L170-L184 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L187-L217 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L222-L294 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L500-L506 (via LTS Wiki)
noncomputable def divDeriv {R : Type*} [CommRing R] {m : ℕ} (α : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R :=
  ∑ β ∈ P.support,
    if α ≤ β then
      MvPolynomial.monomial (β - α)
        ((∏ j : Fin m, (Nat.choose (β j) (α j) : R)) * MvPolynomial.coeff β P)
    else 0

section

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

def DegLe (P : MvPolynomial (Fin m) R) (d : Fin m → ℕ) :=
  ∀ β ∈ P.support, ∀ j, β j ≤ d j

lemma degLe_map (f : R →+* S) {P : MvPolynomial (Fin m) R} {d : Fin m → ℕ}
    (h : DegLe P d) : DegLe (MvPolynomial.map f P) d := by
  intro β hβ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hβ
  exact h β (MvPolynomial.mem_support_iff.mpr fun e => hβ (by rw [e,map_zero]))

lemma coeff_divDeriv (α β : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) :
    MvPolynomial.coeff β (divDeriv α P) =
      (∏ j, (Nat.choose ((β+α) j) (α j) : R)) * MvPolynomial.coeff (β+α) P := by
  classical
  rw [divDeriv, MvPolynomial.coeff_sum, Finset.sum_eq_single (β+α)]
  · rw [if_pos (show α ≤ β+α from le_add_self), add_tsub_cancel_right,
      MvPolynomial.coeff_monomial, if_pos rfl]
  · intro γ _ hγ
    split_ifs with h
    · rw [MvPolynomial.coeff_monomial, if_neg]
      intro e
      exact hγ (e ▸ (tsub_add_cancel_of_le h).symm)
    · simp
  · intro h
    rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h]

lemma divDeriv_add (α : Fin m →₀ ℕ) (P Q : MvPolynomial (Fin m) R) :
    divDeriv α (P + Q) = divDeriv α P + divDeriv α Q := by
  ext
  simp only [coeff_divDeriv, MvPolynomial.coeff_add, mul_add]

lemma divDeriv_sum {ι : Type*} (α : Fin m →₀ ℕ) (s : Finset ι)
    (P : ι → MvPolynomial (Fin m) R) :
    divDeriv α (∑ i ∈ s, P i) = ∑ i ∈ s, divDeriv α (P i) := by
  ext
  simp only [coeff_divDeriv, MvPolynomial.coeff_sum, Finset.mul_sum]

lemma divDeriv_map (f : R →+* S) (α : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (divDeriv α P) = divDeriv α (MvPolynomial.map f P) := by
  ext
  simp only [coeff_divDeriv, MvPolynomial.coeff_map, map_mul, map_prod, map_natCast]

lemma divDeriv_monomial (α β : Fin m →₀ ℕ) (c : R) :
    divDeriv α (MvPolynomial.monomial β c) =
      if α ≤ β then MvPolynomial.monomial (β - α)
        ((∏ j, (Nat.choose (β j) (α j) : R)) * c) else 0 := by
  classical
  by_cases hc : c = 0
  · simp [hc, divDeriv]
  · simp [divDeriv, MvPolynomial.support_monomial, hc, MvPolynomial.coeff_monomial]

lemma divDeriv_zero (P : MvPolynomial (Fin m) R) : divDeriv 0 P = P := by
  ext
  simp [coeff_divDeriv]

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L660-L804 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L807-L835 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L838-L917 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L953-L956 (via LTS Wiki)
def VanishesBelow {R : Type*} [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m) R) (ξ : Fin m → R) (d : Fin m → ℕ) (θ : ℝ) : Prop :=
  ∀ α : Fin m →₀ ℕ, (∑ j : Fin m, (α j : ℝ) / (d j : ℝ)) < θ →
    MvPolynomial.eval ξ (divDeriv α P) = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L1071-L1106 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

lemma pderiv_divDeriv_eq {m : ℕ} (k : Fin m) (α : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) ℚ) :
    MvPolynomial.pderiv k (divDeriv α P) =
      ((α k + 1 : ℕ) : ℚ) • divDeriv (α + Finsupp.single k 1) P := by
  ext β
  rw [MvPolynomial.coeff_pderiv, coeff_divDeriv, MvPolynomial.coeff_smul, coeff_divDeriv,
    smul_eq_mul, add_right_comm β (Finsupp.single k 1), add_assoc β α]
  let u := β + (α + Finsupp.single k 1)
  have hprod : (∏ j ∈ univ.erase k, (Nat.choose (u j) ((α + Finsupp.single k 1 : Fin m →₀ ℕ) j) : ℚ)) =
      ∏ j ∈ univ.erase k, (Nat.choose (u j) (α j) : ℚ) := by
    refine prod_congr rfl fun j hj => ?_
    simp [(mem_erase.mp hj).1.symm]
  have h : (Nat.choose (u k) (α k + 1) : ℚ) * (α k + 1 : ℕ) =
      (Nat.choose (u k) (α k) : ℚ) * ((β k : ℚ) + 1) := by
    have hh := Nat.choose_succ_right_eq (u k) (α k)
    rw [show u k - α k = β k + 1 by simp [u]; omega] at hh
    exact_mod_cast hh
  rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase _ (fun j => (Nat.choose (u j)
    ((α + Finsupp.single k 1 : Fin m →₀ ℕ) j) : ℚ)) (mem_univ k), hprod]
  rw [show (α + Finsupp.single k 1 : Fin m →₀ ℕ) k = α k + 1 by simp]
  linear_combination - (∏ j ∈ univ.erase k, (Nat.choose (u j) (α j) : ℚ)) *
    MvPolynomial.coeff (β + (α + Finsupp.single k 1)) P * h

lemma leadingCoeff_derivative_of_pos {K : Type*} [Field K] [CharZero K] {p : Polynomial K}
    (h : 0 < p.natDegree) : 0 < p.natDegree ∧
      p.derivative.leadingCoeff = (p.natDegree : K) * p.leadingCoeff := by
  exact ⟨h, by rw [Polynomial.leadingCoeff_derivative]; ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L1134-L1226 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L1229-L1353 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L1527-L1694 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L1698-L1732 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

section
variable {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]

noncomputable def polyHeight (P : MvPolynomial (Fin m) ℤ) : ℕ :=
  P.support.sup fun γ => (MvPolynomial.coeff γ P).natAbs

lemma coeff_natAbs_le_polyHeight (P : MvPolynomial (Fin m) ℤ) (γ : Fin m →₀ ℕ) :
    (MvPolynomial.coeff γ P).natAbs ≤ polyHeight P := by
  by_cases h : γ ∈ P.support
  · exact Finset.le_sup (f := fun i => (MvPolynomial.coeff i P).natAbs) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h]

lemma polyHeight_le_iff {P : MvPolynomial (Fin m) ℤ} {a : ℕ} :
    polyHeight P ≤ a ↔ ∀ γ, (MvPolynomial.coeff γ P).natAbs ≤ a :=
  ⟨fun h γ => (coeff_natAbs_le_polyHeight P γ).trans h,
    fun h => Finset.sup_le_iff.mpr fun γ _ => h γ⟩

lemma polyHeight_pos_of_ne_zero {P : MvPolynomial (Fin m) ℤ} (hp : P ≠ 0) :
    0 < polyHeight P := by
  obtain ⟨γ,hγ⟩ := MvPolynomial.support_nonempty.mpr hp
  exact (Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hγ)).trans_le
    (coeff_natAbs_le_polyHeight P γ)

noncomputable def embLeft : MvPolynomial (Fin m) R →+* MvPolynomial (Fin (m+1)) R :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

noncomputable def embRight : MvPolynomial (Fin 1) R →+* MvPolynomial (Fin (m+1)) R :=
  (MvPolynomial.rename (fun _ => Fin.last m)).toRingHom

noncomputable def joinIdx (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) : Fin (m+1) →₀ ℕ :=
  α.mapDomain Fin.castSucc + β.mapDomain (fun _ => Fin.last m)

noncomputable def splitLeft (γ : Fin (m+1) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => γ i.castSucc

noncomputable def splitRight (γ : Fin (m+1) →₀ ℕ) : Fin 1 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => γ (Fin.last m)

lemma joinIdx_castSucc (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) (i : Fin m) :
    joinIdx α β i.castSucc = α i := by
  rw [joinIdx,Finsupp.add_apply,Finsupp.mapDomain_apply (Fin.castSucc_injective m),
    Finsupp.mapDomain_of_notMem_range,add_zero]
  rintro ⟨j,hj⟩
  exact Fin.castSucc_ne_last i hj.symm

lemma joinIdx_last (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    joinIdx α β (Fin.last m) = β 0 := by
  rw [joinIdx,Finsupp.add_apply,Finsupp.mapDomain_of_notMem_range,zero_add]
  · exact Finsupp.mapDomain_apply (f := fun _ : Fin 1 => Fin.last m)
      (fun _ _ _ => Subsingleton.elim _ _) β 0
  · rintro ⟨i,hi⟩
    exact Fin.castSucc_ne_last i hi

lemma splitLeft_joinIdx (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    splitLeft (joinIdx α β) = α :=
  Finsupp.ext (joinIdx_castSucc α β)

lemma splitRight_joinIdx (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ) :
    splitRight (joinIdx α β) = β := by
  refine Finsupp.ext fun i => ?_
  rw [Fin.eq_zero i]
  exact joinIdx_last α β

lemma joinIdx_split (γ : Fin (m+1) →₀ ℕ) : joinIdx (splitLeft γ) (splitRight γ) = γ := by
  ext i
  cases i using Fin.lastCases with
  | last => exact joinIdx_last _ _
  | cast j => exact joinIdx_castSucc _ _ _

lemma embLeft_monomial (α : Fin m →₀ ℕ) (x : R) :
    embLeft (MvPolynomial.monomial α x) = MvPolynomial.monomial (α.mapDomain Fin.castSucc) x :=
  MvPolynomial.rename_monomial _ _ _

lemma embRight_monomial (β : Fin 1 →₀ ℕ) (x : R) :
    embRight (m:=m) (MvPolynomial.monomial β x) =
      MvPolynomial.monomial (β.mapDomain fun _ => Fin.last m) x :=
  MvPolynomial.rename_monomial _ _ _

lemma eval_embLeft (f : Fin (m+1) → R) (U : MvPolynomial (Fin m) R) :
    MvPolynomial.eval f (embLeft U) = MvPolynomial.eval (fun j : Fin m => f j.castSucc) U :=
  MvPolynomial.eval_rename _ _ _

lemma eval_embRight (f : Fin (m+1) → R) (V : MvPolynomial (Fin 1) R) :
    MvPolynomial.eval f (embRight V) = MvPolynomial.eval (fun _ => f (Fin.last m)) V :=
  MvPolynomial.eval_rename _ _ _

lemma embLeft_map (f : R →+* S) (U : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (embLeft U) = embLeft (MvPolynomial.map f U) :=
  MvPolynomial.map_rename _ _ _

lemma embRight_map (f : R →+* S) (V : MvPolynomial (Fin 1) R) :
    MvPolynomial.map f (embRight (m:=m) V) = embRight (MvPolynomial.map f V) :=
  MvPolynomial.map_rename _ _ _

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L1807-L1836 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L1900-L1921 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

lemma divDeriv_joinIdx_embLeft_mul_embRight {R : Type*} [CommRing R] {m : ℕ}
    (α : Fin m →₀ ℕ) (β : Fin 1 →₀ ℕ)
    (U : MvPolynomial (Fin m) R) (V : MvPolynomial (Fin 1) R) :
    divDeriv (joinIdx α β) (embLeft U * embRight V) =
      embLeft (divDeriv α U) * embRight (divDeriv β V) := by
  ext γ
  have e : joinIdx (splitLeft γ) (splitRight γ) + joinIdx α β =
      joinIdx (splitLeft γ + α) (splitRight γ + β) := by
    simp only [joinIdx, Finsupp.mapDomain_add]
    abel
  rw [← joinIdx_split γ, coeff_divDeriv,e, coeff_joinIdx_embLeft_mul_embRight,
    coeff_joinIdx_embLeft_mul_embRight, coeff_divDeriv, coeff_divDeriv,
    Fin.prod_univ_castSucc, Fin.prod_univ_one]
  simp only [joinIdx_castSucc, joinIdx_last]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L1924-L1982 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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
    simp only [joinIdx_castSucc, joinIdx_last]
  have h0 := hUV (joinIdx α₀ β₀) (by linarith)
  rw [divDeriv_joinIdx_embLeft_mul_embRight, map_mul, eval_embLeft, eval_embRight] at h0
  exact mul_ne_zero hα₀ne hβ₀ne h0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L1985-L2159 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

section
variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def mvOneToPoly (P : MvPolynomial (Fin 1) R) : Polynomial R :=
  MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) P

lemma mvOne_monomial (α : Fin 1 →₀ ℕ) (x : R) :
    mvOneToPoly (MvPolynomial.monomial α x) = Polynomial.C x * Polynomial.X ^ (α 0) := by
  rw [mvOneToPoly, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_one]

lemma mvOne_add (P Q : MvPolynomial (Fin 1) R) :
    mvOneToPoly (P+Q) = mvOneToPoly P + mvOneToPoly Q :=
  MvPolynomial.eval₂_add _ _

lemma mvOneToPoly_map (f : R →+* S) (P : MvPolynomial (Fin 1) R) :
    mvOneToPoly (MvPolynomial.map f P) = (mvOneToPoly P).map f := by
  induction P using MvPolynomial.induction_on' with
  | monomial α x => simp [MvPolynomial.map_monomial, mvOne_monomial]
  | add _ _ hp hq => rw [map_add,mvOne_add,mvOne_add,Polynomial.map_add,hp,hq]

lemma coeff_mvOneToPoly (P : MvPolynomial (Fin 1) R) (n : ℕ) :
    (mvOneToPoly P).coeff n = MvPolynomial.coeff (Finsupp.single 0 n) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial α x =>
    have he : α = Finsupp.single 0 n ↔ α 0 = n := by
      constructor
      · rintro rfl; simp
      · intro h
        refine Finsupp.ext fun i => ?_
        rw [Fin.eq_zero i, h, Finsupp.single_eq_same]
    rw [mvOne_monomial, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    simp only [he, eq_comm (a := n) (b := α 0)]
  | add _ _ hp hq => rw [mvOne_add, Polynomial.coeff_add, MvPolynomial.coeff_add,hp,hq]

end

open Polynomial in
lemma linear_pow_dvd_int_poly {p : ℤ} {q k : ℕ} {Q : Polynomial ℤ}
    (hq : 0 < q) (hc : IsCoprime p (q : ℤ))
    (hd : (X - C ((p : ℚ) / q)) ^ k ∣ Q.map (Int.castRingHom ℚ)) :
    (C (q : ℤ) * X - C p)^k ∣ Q := by
  have hl : IsPrimitive (C (q : ℤ) * X - C p) := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro x hx
    have h := (C_dvd_iff_dvd_coeff _ _).mp hx
    exact hc.isUnit_of_dvd' (by simpa using h 0) (by simpa only [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_succ, sub_zero, mul_one] using h 1)
  have hpow (n : ℕ) : IsPrimitive ((C (q : ℤ) * X - C p)^n) := by
    induction n with
    | zero => rw [pow_zero]; exact isPrimitive_one
    | succ n ih => rw [pow_succ]; exact ih.mul hl
  apply (hpow k).dvd_of_fraction_map_dvd_fraction_map (K := ℚ)
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hqC : (C (q : ℚ) : Polynomial ℚ) * C ((p:ℚ)/q) = C (p:ℚ) := by
    rw [← map_mul, mul_div_cancel₀ _ hq']
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_C]
  rw [map_natCast (algebraMap ℤ ℚ)]
  change (C (q : ℚ) * X - C (p:ℚ))^k ∣ Q.map (Int.castRingHom ℚ)
  rw [← hqC, ← mul_sub, mul_pow]
  obtain ⟨g,hg⟩ := hd
  refine ⟨C ((q : ℚ)⁻¹)^k * g, ?_⟩
  rw [hg]
  have hi : (C (q : ℚ) : Polynomial ℚ)^k * C ((q : ℚ)⁻¹)^k = 1 := by
    rw [← mul_pow, ← map_mul, mul_inv_cancel₀ hq', map_one, one_pow]
  linear_combination -((X - C ((p:ℚ)/q))^k * g) * hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L2196-L2282 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

section

variable {m : ℕ} {ι : Type*} {R : Type*} [CommRing R] {d : Fin m → ℕ}

lemma degLe_sum (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) (d : Fin m → ℕ)
    (h : ∀ i ∈ s, DegLe (f i) d) : DegLe (∑ i ∈ s, f i) d := by
  intro β hβ j
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hβ
  by_contra H
  exact hβ (Finset.sum_eq_zero fun i hi => by
    by_contra he
    exact H (h i hi β (MvPolynomial.mem_support_iff.mpr he) j))

lemma degLe_neg {P : MvPolynomial (Fin m) R} (h : DegLe P d) : DegLe (-P) d := by
  intro β hβ
  exact h β (by simpa [MvPolynomial.mem_support_iff] using hβ)

lemma degLe_prod (s : Finset ι) (f : ι → MvPolynomial (Fin m) R) (d : Fin m → ℕ)
    (h : ∀ i ∈ s, DegLe (f i) d) :
    DegLe (∏ i ∈ s, f i) (fun j => s.card * d j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro β hβ j
    by_cases he : β = 0
    · simp [he]
    · simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one, Ne.symm he] at hβ
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha]
    intro β hβ j
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hβ)
    change u j + v j ≤ (s.card + 1) * d j
    rw [add_mul,one_mul,add_comm _ (d j)]
    exact Nat.add_le_add (h a (mem_insert_self _ _) u hu j)
      (ih (fun i hi => h i (mem_insert_of_mem hi)) v hv j)

lemma degLe_divDeriv {P : MvPolynomial (Fin m) R} (h : DegLe P d) (α : Fin m →₀ ℕ) :
    DegLe (divDeriv α P) d := by
  intro β hβ j
  rw [MvPolynomial.mem_support_iff, coeff_divDeriv] at hβ
  have e := h (β+α) (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hβ)) j
  exact (Nat.le_add_right _ (α j)).trans e

lemma degLe_of_embLeft_mul_embRight {U : MvPolynomial (Fin m) ℤ}
    {V : MvPolynomial (Fin 1) ℤ} {D : Fin (m+1) → ℕ} (hu : U ≠ 0) (hv : V ≠ 0)
    (h : DegLe (embLeft U * embRight V) D) :
    DegLe U (fun j => D j.castSucc) ∧ DegLe V (fun _ => D (Fin.last m)) := by
  have e (a) (ha : a ∈ U.support) (b) (hb : b ∈ V.support) :
      ∀ j, joinIdx a b j ≤ D j := by
    apply h
    rw [MvPolynomial.mem_support_iff, coeff_joinIdx_embLeft_mul_embRight]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha) (MvPolynomial.mem_support_iff.mp hb)
  constructor
  · intro a ha j
    obtain ⟨b,hb⟩ := MvPolynomial.support_nonempty.mpr hv
    simpa only [joinIdx_castSucc] using e a ha b hb j.castSucc
  · intro b hb j
    obtain ⟨a,ha⟩ := MvPolynomial.support_nonempty.mpr hu
    rw [Fin.eq_zero j]
    simpa only [joinIdx_last] using e a ha b hb (Fin.last m)

lemma card_degLe {P : MvPolynomial (Fin m) R} (h : DegLe P d) :
    P.support.card ≤ ∏ j, 2 ^ d j := by
  have hb : P.support.card ≤ (Fintype.piFinset fun j => range (d j + 1)).card := by
    apply card_le_card_of_injOn (fun β : Fin m →₀ ℕ => fun j => β j)
    · exact fun β hβ => Fintype.mem_piFinset.mpr fun j => mem_range.mpr (Nat.lt_succ_of_le (h β hβ j))
    · exact fun _ _ _ _ e => Finsupp.ext (congrFun e)
  simp only [Fintype.card_piFinset,card_range] at hb
  exact hb.trans (prod_le_prod' fun j _ => Nat.lt_two_pow_self)

lemma polyHeight_sum_le (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ) :
    polyHeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyHeight (f i) := by
  rw [polyHeight_le_iff]
  intro β
  rw [MvPolynomial.coeff_sum]
  exact (Int.natAbs_sum_le _ _).trans (sum_le_sum fun i _ => coeff_natAbs_le_polyHeight _ _)

lemma polyHeight_units_smul (u : ℤˣ) (P : MvPolynomial (Fin m) ℤ) :
    polyHeight (u • P) = polyHeight P := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · simp
  · simp [polyHeight]

lemma polyHeight_divDeriv_le {P : MvPolynomial (Fin m) ℤ} (h : DegLe P d)
    (α : Fin m →₀ ℕ) :
    polyHeight (divDeriv α P) ≤ (∏ j, 2 ^ d j) * polyHeight P := by
  rw [polyHeight_le_iff]
  intro β
  rw [coeff_divDeriv,Int.natAbs_mul]
  by_cases hm : β + α ∈ P.support
  · apply Nat.mul_le_mul _ (coeff_natAbs_le_polyHeight _ _)
    rw [← Nat.cast_prod, Int.natAbs_natCast]
    exact prod_le_prod' fun j _ => (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (h _ hm j))
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm]

lemma polyHeight_prod_le (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ) (d : Fin m → ℕ)
    (H : ℕ) (h : ∀ i ∈ s, DegLe (f i) d) (hb : ∀ i ∈ s, polyHeight (f i) ≤ H) :
    polyHeight (∏ i ∈ s, f i) ≤ ((∏ j, 2 ^ d j) * H) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [polyHeight_le_iff]
    intro β
    simp [MvPolynomial.coeff_one]
    split <;> simp
  | @insert a s ha ih =>
    have hA := h a (mem_insert_self _ _)
    have hB := hb a (mem_insert_self _ _)
    have hI := ih (fun i hi => h i (mem_insert_of_mem hi)) (fun i hi => hb i (mem_insert_of_mem hi))
    let P := ∏ i ∈ s, f i
    let T := ∏ j, 2 ^ d j
    rw [prod_insert ha,card_insert_of_notMem ha,pow_succ,polyHeight_le_iff]
    intro β
    rw [mul_comm (f a), (f a).as_sum, mul_sum, MvPolynomial.coeff_sum]
    refine (Int.natAbs_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (polyHeight P * H) ?_).trans ?_
    · intro γ _
      rw [MvPolynomial.coeff_mul_monomial']
      split
      · rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (coeff_natAbs_le_polyHeight _ _)
          ((coeff_natAbs_le_polyHeight _ _).trans hB)
      · simp
    · rw [smul_eq_mul]
      exact (Nat.mul_le_mul (card_degLe hA) (Nat.mul_le_mul_right H hI)).trans_eq (by ring)

end

section
variable {m : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    {P Q : MvPolynomial (Fin m) R} {ξ : Fin m → R} {d : Fin m → ℕ} {θ ψ : ℝ}

lemma divDeriv_twice (α β : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) R) :
    divDeriv β (divDeriv α P) =
      (∏ j, (Nat.choose (β j + α j) (α j) : R)) • divDeriv (β + α) P := by
  ext γ
  rw [coeff_divDeriv, coeff_divDeriv, MvPolynomial.coeff_smul, coeff_divDeriv, smul_eq_mul,
    add_assoc, ← mul_assoc, ← mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  simp only [Finsupp.add_apply, ← Nat.cast_mul]
  congr 1
  rw [mul_comm, mul_comm ((β j + α j).choose _), Nat.choose_mul (Nat.le_add_left _ _)]
  simp [← add_assoc]

lemma vanishesBelow_of_le (hp : VanishesBelow P ξ d θ) (h : ψ ≤ θ) : VanishesBelow P ξ d ψ :=
  fun α hα => hp α (hα.trans_le h)

lemma vanishesBelow_nonpos (P : MvPolynomial (Fin m) R) (ξ : Fin m → R)
    (d : Fin m → ℕ) (h : θ ≤ 0) : VanishesBelow P ξ d θ := by
  intro α hα
  exact False.elim ((hα.trans_le h).not_ge (by positivity))

lemma vanishesBelow_neg (hp : VanishesBelow P ξ d θ) : VanishesBelow (-P) ξ d θ := by
  intro α hα
  have e : divDeriv α (-P) = -divDeriv α P := by ext; simp [coeff_divDeriv]
  rw [e, map_neg, hp α hα, neg_zero]

lemma vanishesBelow_divDeriv (hp : VanishesBelow P ξ d θ) (α : Fin m →₀ ℕ) :
    VanishesBelow (divDeriv α P) ξ d (θ - ∑ j, (α j : ℝ) / d j) := by
  intro β hβ
  have hw : (∑ j, ((β + α : Fin m →₀ ℕ) j : ℝ) / d j) < θ := by
    simp only [Finsupp.add_apply, Nat.cast_add, add_div, sum_add_distrib]
    exact lt_sub_iff_add_lt.mp hβ
  rw [divDeriv_twice, MvPolynomial.smul_eq_C_mul, map_mul, hp _ hw, mul_zero]

lemma vanishesBelow_sum (s : Finset ι) (f : ι → MvPolynomial (Fin m) R)
    (ξ : Fin m → R) (d : Fin m → ℕ) (θ : ℝ)
    (h : ∀ i ∈ s, VanishesBelow (f i) ξ d θ) : VanishesBelow (∑ i ∈ s, f i) ξ d θ := by
  intro α hα
  rw [divDeriv_sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi α hα

lemma vanishesBelow_mul (hp : VanishesBelow P ξ d θ) (hq : VanishesBelow Q ξ d ψ) :
    VanishesBelow (P*Q) ξ d (θ+ψ) := by
  intro α hα
  rw [divDeriv_mul, map_sum]
  refine sum_eq_zero fun ab hab => ?_
  rw [map_mul]
  rw [← HasAntidiagonal.mem_antidiagonal.mp hab] at hα
  simp only [Finsupp.add_apply,Nat.cast_add,add_div,sum_add_distrib] at hα
  by_cases h : (∑ j, (ab.1 j:ℝ) / d j) < θ
  · rw [hp ab.1 h,zero_mul]
  · rw [hq ab.2 (by linarith),mul_zero]

lemma vanishesBelow_prod (s : Finset ι) (f : ι → MvPolynomial (Fin m) R)
    (ξ : Fin m → R) (d : Fin m → ℕ) (t : ι → ℝ)
    (h : ∀ i ∈ s, VanishesBelow (f i) ξ d (t i)) :
    VanishesBelow (∏ i ∈ s, f i) ξ d (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact vanishesBelow_nonpos _ _ _ (by simp)
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    exact vanishesBelow_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma vanishesBelow_scale_weights {r : ℕ} (hr : 0 < r) :
    VanishesBelow P ξ (fun j => r * d j) (θ / r) ↔ VanishesBelow P ξ d θ := by
  unfold VanishesBelow
  have hr' : (0 : ℝ) < r := by positivity
  simp only [Nat.cast_mul, mul_comm (r:ℝ), div_mul_eq_div_div, ← sum_div, div_lt_div_iff_of_pos_right hr']

end

lemma ratio_chain {m : ℕ} {γ : ℝ} {d : Fin (m+1) → ℕ} (_hγ : 0 ≤ γ) (h1 : γ ≤ 1)
    (h : ∀ j : Fin m, (d j.succ : ℝ) ≤ γ * d j.castSucc) :
    ∀ j : Fin m, (d (Fin.last m) : ℝ) ≤ γ * d j.castSucc := by
  have hanti : Antitone (fun j => (d j : ℝ)) :=
    Fin.antitone_iff_succ_le.mpr fun i => (h i).trans (mul_le_of_le_one_left (by positivity) h1)
  exact fun j => (hanti (Fin.le_last j.succ)).trans (h j)

lemma sum_max_sub_div_ge {θ : ℝ} {d r : ℕ} (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hrd : r ≤ d+1) :
    (r:ℝ) * (θ^2/2) ≤ ∑ i : Fin r, max 0 (θ - (i.val : ℝ) / d) := by
  have hd' : (0:ℝ) < d := by positivity
  cases r with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_eq_sum_range (fun i => max 0 (θ - (i:ℝ) / d))]
    by_cases hn : n = 0
    · subst n
      simp [max_eq_right ht]
      nlinarith
    have hn' : (0:ℝ) < n := by positivity
    have hnd : (n:ℝ) ≤ d := by exact_mod_cast (show n ≤ d by omega)
    let k := ⌈(n:ℝ) * θ⌉₊
    have hk : k ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_right hn'.le ht')
    have hl : (n:ℝ)*θ ≤ k := Nat.le_ceil _
    have hu : (k:ℝ) < (n:ℝ)*θ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsum : (∑ i ∈ range k, (i:ℝ))*2 = (k:ℝ)*(k-1:ℝ) := by
      by_cases hz : k=0
      · simp [hz]
      have h := congrArg (fun a : ℕ => (a:ℝ)) (Finset.sum_range_id_mul_two k)
      simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_sub (show 1 ≤ k by omega),
        Nat.cast_one] using h
    calc
      _ ≤ ∑ i ∈ range k, (θ - (i:ℝ) / n) := by
        rw [sum_sub_distrib, sum_const,card_range,nsmul_eq_mul, ← sum_div,Nat.cast_succ]
        field_simp
        nlinarith only [hsum, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le),
          mul_nonneg (mul_nonneg hn'.le ht) (sub_nonneg.mpr ht')]
      _ ≤ ∑ i ∈ range k, max 0 (θ - (i:ℝ) / d) := by
        refine sum_le_sum fun i _ => le_trans ?_ (le_max_right _ _)
        gcongr
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => le_max_left _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/mo-67057.R1.H2.lean#L2351-L2890 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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
        simp [dm,joinIdx_castSucc,joinIdx_last]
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

def mass (f : Polynomial ℤ) := 1 + ∑ k ∈ range (f.natDegree+1), (f.coeff k).natAbs

lemma coeff_mass (f : Polynomial ℤ) :
    (∑ i : Fin f.natDegree, (f.coeff i.val).natAbs) + f.leadingCoeff.natAbs ≤ mass f := by
  unfold mass Polynomial.leadingCoeff
  rw [sum_range_succ, Finset.sum_range]
  omega

-- Clearing the leading coefficient S times gives integral coordinates
-- for powers through S in the spanning set of powers below the degree.
lemma scaled_powers {f : Polynomial ℤ} {x : ℝ} (hd : 2 ≤ f.natDegree) (hx : Polynomial.aeval x f = 0)
    (S : ℕ) : ∀ s ≤ S, ∃ u : Fin f.natDegree → ℤ,
      (∀ k, (u k).natAbs ≤ mass f ^ S) ∧
        (f.leadingCoeff:ℝ)^S * x^s = ∑ k, (u k:ℝ) * x^k.val := by
  have hrec : (f.leadingCoeff:ℝ) * x^f.natDegree =
      -∑ i : Fin f.natDegree, (f.coeff i.val : ℝ) * x^i.val := by
    rw [Polynomial.aeval_eq_sum_range, sum_range_succ, sum_range] at hx
    simp only [zsmul_eq_mul] at hx
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hx)
  have hsmall (S s : ℕ) (h : s < f.natDegree) : ∃ u : Fin f.natDegree → ℤ,
      (∀ k, (u k).natAbs ≤ mass f ^ S) ∧
        (f.leadingCoeff:ℝ)^S * x^s = ∑ k, (u k:ℝ) * x^k.val := by
    let i : Fin f.natDegree := ⟨s,h⟩
    refine ⟨fun k => if k = i then f.leadingCoeff^S else 0,?_,?_⟩
    · intro k
      dsimp only
      split
      · rw [Int.natAbs_pow]
        exact Nat.pow_le_pow_left ((Nat.le_add_left _ _).trans (coeff_mass f)) _
      · simp
    · rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [i]
      · intro k _ hki; simp [hki]
  induction S with
  | zero =>
    intro s hs
    exact hsmall _ _ (by omega)
  | succ S ih =>
    intro s hs
    by_cases h : s < f.natDegree
    · exact hsmall _ _ h
    have he (i : Fin f.natDegree) := ih (s - f.natDegree + i.val) (by omega)
    choose u hu eu using he
    refine ⟨fun k => -∑ i, f.coeff i.val * u i k,?_,?_⟩
    · intro k
      rw [Int.natAbs_neg,pow_succ']
      refine (Int.natAbs_sum_le _ _).trans ?_
      have hm : (∑ i : Fin f.natDegree, (f.coeff i.val).natAbs) ≤ mass f :=
        (Nat.le_add_right _ _).trans (coeff_mass f)
      refine le_trans ?_ (Nat.mul_le_mul_right _ hm)
      rw [sum_mul]
      exact sum_le_sum fun i _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hu i k)
    · calc
        _ = (f.leadingCoeff:ℝ)^S * x^(s - f.natDegree) *
              ((f.leadingCoeff:ℝ) * x^f.natDegree) := by
          rw [pow_succ]
          conv_lhs => rhs; rw [← Nat.sub_add_cancel (le_of_not_gt h), pow_add]
          ring
        _ = -∑ i : Fin f.natDegree, (f.coeff i.val:ℝ) *
              ((f.leadingCoeff:ℝ)^S * x^(s - f.natDegree + i.val)) := by
          rw [hrec, mul_neg, mul_sum]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [pow_add];ring
        _ = _ := by
          simp_rw [eu, mul_sum, Int.cast_neg, Int.cast_sum, Int.cast_mul, neg_mul, sum_mul]
          rw [sum_neg_distrib, sum_comm]
          simp only [mul_assoc]

lemma small_kernel {ι κ : Type} [Fintype ι] [Fintype κ] (L : ι → κ → ℤ) (A : ℕ)
    (hN : 0 < Fintype.card κ) (hMN : 2 * Fintype.card ι ≤ Fintype.card κ)
    (hA : ∀ i j, (L i j).natAbs ≤ A) :
    ∃ x : κ → ℤ, (∃ j, x j ≠ 0) ∧ (∀ j, (x j).natAbs ≤ 2 * Fintype.card κ * A + 1) ∧
      ∀ i, ∑ j, L i j * x j = 0 := by
  let a := Fintype.equivFin ι
  let b := Fintype.equivFin κ
  obtain ⟨x,⟨j,hj⟩,hx,he⟩ :=
    siegel_lemma_half (fun i j => L (a.symm i) (b.symm j)) A hN hMN
      (fun _ _ => hA _ _)
  refine ⟨fun k => x (b k),⟨b.symm j,by simpa using hj⟩,fun k => hx _,?_⟩
  intro i
  simpa only [a.symm_apply_apply,b.apply_symm_apply] using
    ((b.symm.sum_comp (fun k => L i k * x (b k))).symm.trans (by simpa using he (a i)) :
      ∑ k, L i k * x (b k) = 0)

lemma height_absorb {N H S : ℕ} (hn : N ≤ 2^S) (hh : 1 ≤ H) (hs : 1 ≤ S) :
    2 * N * (2^S * H^S) + 1 ≤ (12*H)^S := by
  calc
    _ ≤ 2 * 2^S * (2^S * H^S) + (4*H)^S := by
      have : 1 ≤ (4*H)^S := Nat.one_le_pow _ _ (by omega)
      gcongr
    _ = 3 * (4*H)^S := by
      rw [show 4*H = 2*(2*H) by ring, mul_pow, mul_pow]
      ring
    _ ≤ 3^S * (4*H)^S := by
      have h : 3 ≤ (3:ℕ)^S := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) hs)
      gcongr
    _ = _ := by rw [← mul_pow];congr 1;ring

lemma monomial_equations {f : Polynomial ℤ} {x : ℝ} (hd : 2 ≤ f.natDegree)
    (hx : Polynomial.aeval x f = 0) {m S : ℕ} (α β : Fin m →₀ ℕ) (hb : ∑ j, β j ≤ S) :
    ∃ u : Fin f.natDegree → ℤ, (∀ k, (u k).natAbs ≤ 2^S * mass f ^ S) ∧
      ∀ a : ℤ, (f.leadingCoeff:ℝ)^S *
        MvPolynomial.eval (fun _ => x) (divDeriv α
          (MvPolynomial.map (Int.castRingHom ℝ) (MvPolynomial.monomial β a))) =
        ∑ k, ((u k * a : ℤ) : ℝ) * x^k.val := by
  classical
  by_cases h : α ≤ β
  · let c := ∏ j, (β j).choose (α j)
    have hc : c ≤ 2^S := by
      refine le_trans (prod_le_prod' fun j _ => Nat.choose_le_two_pow (β j) (α j)) ?_
      rw [prod_pow_eq_pow_sum]
      exact Nat.pow_le_pow_right (by decide) hb
    let n := ∑ j, (β-α) j
    have hn : n ≤ S := le_trans (sum_le_sum fun j _ => Nat.sub_le (β j) (α j)) hb
    obtain ⟨u,hu,he⟩ := scaled_powers hd hx S n hn
    refine ⟨fun k => (c:ℤ) * u k, fun k => ?_, fun a => ?_⟩
    · simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Nat.mul_le_mul hc (hu k)
    · rw [MvPolynomial.map_monomial,divDeriv_monomial, if_pos h,
        MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        prod_pow_eq_pow_sum, ← Nat.cast_prod]
      calc
        _ = (c : ℝ) * a * ((f.leadingCoeff:ℝ)^S * x^n) := by
          simp only [Int.coe_castRingHom, c,n]
          ring
        _ = _ := by rw [he, mul_sum];exact sum_congr rfl fun k _ => by push_cast;ring
  · refine ⟨fun _ => 0, by simp, fun a => ?_⟩
    rw [MvPolynomial.map_monomial, divDeriv_monomial, if_neg h]
    simp

-- Each low-index condition costs at most deg f integer equations.
-- The grid estimate leaves at least twice as many columns as rows.
set_option maxHeartbeats 1500000 in
lemma exists_aux_poly {f : Polynomial ℤ} {x : ℝ} (hf : f ≠ 0) (hd : 2 ≤ f.natDegree)
    (hx : Polynomial.aeval x f = 0) (d : Fin (2048 * f.natDegree) → ℕ)
    (hd1 : ∀ j, 1 ≤ d j) :
    ∃ P : MvPolynomial (Fin (2048 * f.natDegree)) ℤ, P ≠ 0 ∧ DegLe P d ∧
      polyHeight P ≤ (12 * mass f) ^ (∑ j, d j) ∧
      VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => x) d
        ((1/2 - 1/64 : ℝ) * ((2048 * f.natDegree : ℕ) : ℝ)) := by
  classical
  let m := 2048 * f.natDegree
  let S := ∑ j, d j
  let Box := Fintype.piFinset (fun j : Fin m => Finset.range (d j + 1))
  let Low := Box.filter (fun α => ∑ j : Fin m, (α j : ℝ) / (d j : ℝ) ≤
    (1 / 2 - 1/64) * (m : ℝ))
  have hcard : 2 * Fintype.card (↥Low × Fin f.natDegree) ≤ Fintype.card ↥Box := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
    have h : (Low.card : ℝ) * (4 * (1/64:ℝ) ^ 2 * (m : ℝ)) ≤ (Box.card : ℝ) :=
      chebyshev_grid_tail d hd1 (by norm_num)
    have he : 4 * (1/64:ℝ) ^ 2 * (m : ℝ) = 2 * f.natDegree := by
      dsimp [m]; push_cast; ring
    rw [he,mul_left_comm] at h
    exact_mod_cast h
  have hsize : Fintype.card ↥Box ≤ 2 ^ S := by
    rw [Fintype.card_coe]
    simp only [Box,Fintype.card_piFinset,card_range]
    rw [show S = ∑ j, d j from rfl, ← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun j _ => Nat.lt_two_pow_self
  have hpos : 0 < Fintype.card ↥Box := by
    simp only [Fintype.card_coe,Box,Fintype.card_piFinset,card_range]
    exact prod_pos fun _ _ => Nat.succ_pos _
  have hS : 1 ≤ S := by
    let j : Fin m := ⟨0,by unfold m;omega⟩
    exact (hd1 j).trans (single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ j))
  let t := fun b : ↥Box => (Finsupp.equivFunOnFinite.symm b.val : Fin m →₀ ℕ)
  have ht (b : ↥Box) (j : Fin m) : t b j ≤ d j :=
    Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp b.property j))
  have tinj : Function.Injective t := fun _ _ he =>
    Subtype.ext (Finsupp.equivFunOnFinite.symm.injective he)
  have he (a : ↥Low) (b : ↥Box) :=
    monomial_equations hd hx (Finsupp.equivFunOnFinite.symm a.val) (t b)
      (show ∑ j, t b j ≤ S from sum_le_sum fun j _ => ht b j)
  choose u hu eu using he
  obtain ⟨v,⟨b₀,hb₀⟩,hv,hl⟩ := small_kernel
    (fun a : ↥Low × Fin f.natDegree => fun b : ↥Box => u a.1 b a.2)
    (2^S * mass f ^ S) hpos hcard (fun a b => hu _ b _)
  let P := ∑ b : ↥Box, MvPolynomial.monomial (t b) (v b)
  have hcf (γ : Fin m →₀ ℕ) :
      MvPolynomial.coeff γ P = ∑ b : ↥Box, if t b = γ then v b else 0 := by
    simp only [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  have hcb (b : ↥Box) : MvPolynomial.coeff (t b) P = v b := by
    rw [hcf,sum_eq_single_of_mem b (mem_univ _), if_pos rfl]
    exact fun b' _ hn => if_neg (tinj.ne hn)
  have hmem (γ : Fin m →₀ ℕ) (hg : γ ∈ P.support) : ∃ b, t b = γ := by
    by_contra! hn
    exact MvPolynomial.mem_support_iff.mp hg ((hcf γ).trans
      (sum_eq_zero fun b _ => if_neg (hn b)))
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro hp
    exact hb₀ ((hcb b₀).symm.trans (by rw [hp,MvPolynomial.coeff_zero]))
  · intro γ hg
    obtain ⟨b,rfl⟩ := hmem γ hg
    exact ht b
  · unfold polyHeight
    refine Finset.sup_le_iff.mpr fun γ hg => ?_
    obtain ⟨b,rfl⟩ := hmem γ hg
    rw [hcb]
    exact (hv b).trans (height_absorb hsize (by unfold mass;omega) hS)
  · intro γ hg
    unfold P
    rw [map_sum, divDeriv_sum, map_sum]
    by_cases hb : (fun j => γ j) ∈ Box
    · let a : ↥Low := ⟨fun j => γ j, mem_filter.mpr ⟨hb,hg.le⟩⟩
      have hc : (f.leadingCoeff:ℝ)^S ≠ 0 :=
        pow_ne_zero _ (Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf))
      apply (mul_eq_zero.mp (show (f.leadingCoeff:ℝ)^S * _ = 0 from ?_)).resolve_left hc
      rw [mul_sum]
      have et : Finsupp.equivFunOnFinite.symm a.val = γ := by ext; rfl
      have hev := eu a
      rw [et] at hev
      refine (sum_congr rfl fun b _ => hev b (v b)).trans ?_
      rw [sum_comm]
      refine sum_eq_zero fun k _ => ?_
      rw [← sum_mul, ← Int.cast_sum, show ∑ b, u a b k * v b = 0 from hl (a,k), Int.cast_zero,
        zero_mul]
    · refine sum_eq_zero fun b _ => ?_
      have hh : ¬ γ ≤ t b := by
        intro e
        exact hb (Fintype.mem_piFinset.mpr fun j =>
          mem_range.mpr (Nat.lt_succ_of_le ((e j).trans (ht b j))))
      rw [MvPolynomial.map_monomial, divDeriv_monomial, if_neg hh, map_zero]

-- Surviving Taylor terms have weight at least 15m/32. Their decay
-- exponent is at least 270/257, enough for the denominator and height.
lemma exp_error {x : ℝ} {q : ℕ} (hq : 2 ≤ q) (h : |x|^4 * (q:ℝ)^9 < 1) :
    |x| ≤ Real.exp (-(9/4) * Real.log q) := by
  have hq' : (0:ℝ) < q := by positivity
  have he : Real.exp (-(9/4) * Real.log q)^4 * (q:ℝ)^9 = 1 := by
    rw [← Real.exp_nat_mul, show (q:ℝ)^9 = Real.exp ((9:ℕ) * Real.log q) by
      rw [Real.exp_nat_mul, Real.exp_log hq'], ← Real.exp_add]
    norm_num
    ring_nf
  by_contra! hh
  exact h.not_ge (he.ge.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le hh.le _) (by positivity)))

lemma decay {m : ℕ} {d q : Fin m → ℕ} {y : Fin m → ℝ} {L : ℝ}
    (hL : 0 < L) (hd : ∀ j, 1 ≤ d j) (hq : ∀ j, 2 ≤ q j)
    (hy : ∀ j, |y j|^4 * (q j:ℝ)^9 < 1)
    (hb : ∀ j, (256/257:ℝ)*L ≤ d j * Real.log (q j))
    (u : Fin m → ℕ) (hu : 15/32 * (m : ℝ) ≤ ∑ j, (u j : ℝ) / d j) :
    |∏ j, y j ^ u j| ≤ Real.exp (-(21/20) * m * L) := by
  have hs : (15/32 * (m:ℝ)) * (256/257*L) ≤ ∑ j, (u j : ℝ) * Real.log (q j) := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 256/257*L)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    have hj : (0:ℝ) < d j := by exact_mod_cast hd j
    refine (mul_le_mul_of_nonneg_left (hb j) (by positivity : 0 ≤ (u j:ℝ)/d j)).trans_eq ?_
    field_simp
  rw [abs_prod]
  calc
    _ ≤ ∏ j, Real.exp ((u j : ℝ) * (-(9/4) * Real.log (q j))) := by
      refine prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
      rw [abs_pow, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (exp_error (hq j) (hy j)) _
    _ = Real.exp (-(9/4) * ∑ j, (u j:ℝ)* Real.log (q j)) := by
      rw [← Real.exp_sum, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ (m:ℝ)*L by positivity])

lemma denominator {m : ℕ} {d q : Fin m → ℕ} {L : ℝ}
    (hq : ∀ j, 2 ≤ q j) (hl : ∀ j, (d j:ℝ) * Real.log (q j) ≤ L) :
    ∏ j, (q j:ℝ) ^ d j ≤ Real.exp ((m:ℝ)*L) := by
  have he (j : Fin m) : (q j:ℝ)^d j = Real.exp ((d j:ℝ)*Real.log (q j)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by have := hq j; positivity)]
  simp_rw [he, ← Real.exp_sum, Real.exp_le_exp]
  simpa using sum_le_card_nsmul univ _ L (fun j _ => hl j)

lemma strict_margin {m S : ℕ} {L C l : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hc : 0 < C) (hs : (S:ℝ) ≤ m * L / l) (hl : 0 < l) (h : 40 * Real.log C < l) :
    (C^S * Real.exp (-(21/20) * m * L)) * Real.exp (m * L) < 1 := by
  have h0 : (S:ℝ)*Real.log C ≤ (m:ℝ)*L/40 := by
    have e := (le_div_iff₀ hl).mp hs
    linarith [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) S)]
  rw [show C^S = Real.exp ((S:ℝ)*Real.log C) by rw [Real.exp_nat_mul, Real.exp_log hc],
    ← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith [show 0 < (m:ℝ) * L by positivity]

lemma small_eval {m : ℕ} {d q : Fin m → ℕ} (p : Fin m → ℤ)
    {P : MvPolynomial (Fin m) ℤ} (hP : DegLe P d) (hq : ∀ j, 2 ≤ q j)
    (h : |MvPolynomial.eval (fun j => (p j:ℝ) / q j)
         (MvPolynomial.map (Int.castRingHom ℝ) P)| * (∏ j, (q j:ℝ)^d j) < 1) :
    MvPolynomial.eval (fun j => (p j:ℚ) / q j)
         (MvPolynomial.map (Int.castRingHom ℚ) P) = 0 := by
  let D := ∏ j, (q j:ℝ)^d j
  have hp (j : Fin m) : 0 < (q j:ℝ) := by have := hq j; positivity
  have hD : 0 < D := prod_pos fun j _ => pow_pos (hp j) _
  let y := MvPolynomial.eval (fun j => (p j:ℝ) / q j)
         (MvPolynomial.map (Int.castRingHom ℝ) P)
  let a := ∑ β ∈ P.support, MvPolynomial.coeff β P *
    ∏ j, p j ^ β j * (q j:ℤ)^(d j - β j)
  have he : y * D = a := by
    unfold y a D
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq', sum_mul, Int.cast_sum]
    refine sum_congr rfl fun β hβ => ?_
    rw [mul_assoc, ← prod_mul_distrib, Int.cast_mul, Int.cast_prod]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    push_cast
    rw [div_pow, ← Nat.add_sub_of_le (hP β hβ j)]
    have hn := hp j
    simp only [Nat.add_sub_cancel_left, pow_add]
    field_simp
  have ha : |(a:ℝ)| < 1 := by
    rw [← he,abs_mul,abs_of_pos hD]
    exact h
  have haz : a = 0 := by
    by_contra hn
    exact ha.not_ge (by exact_mod_cast Int.one_le_abs hn)
  rw [haz, Int.cast_zero] at he
  have hy : y = 0 := (mul_eq_zero.mp he).resolve_right hD.ne'
  apply Rat.cast_injective (α:=ℝ)
  unfold y at hy
  rw [MvPolynomial.eval_map,MvPolynomial.eval₂_eq'] at hy ⊢
  simp only [Int.coe_castRingHom] at hy ⊢
  push_cast
  exact hy

lemma derivative_size {m : ℕ} {d : Fin m → ℕ} {P : MvPolynomial (Fin m) ℤ}
    {A : ℕ} (hp : DegLe P d) (hh : polyHeight P ≤ A ^ ∑ j, d j) (α : Fin m →₀ ℕ) :
    polyHeight (divDeriv α P) ≤ (2 * A) ^ ∑ j, d j := by
  refine (polyHeight_divDeriv_le hp α).trans ?_
  rw [prod_pow_eq_pow_sum, mul_pow]
  exact Nat.mul_le_mul_left _ hh

lemma eval_at_root {m : ℕ} {d : Fin m → ℕ} {P : MvPolynomial (Fin m) ℤ}
    {A : ℕ} (hp : DegLe P d) (hh : polyHeight P ≤ A ^ ∑ j, d j) (x : ℝ) :
    |MvPolynomial.eval (fun _ => x) (MvPolynomial.map (Int.castRingHom ℝ) P)| ≤
      ((2 * (A:ℝ)) * (1 + |x|)) ^ ∑ j, d j := by
  let S := ∑ j, d j
  have ht : (P.support.card:ℝ) ≤ 2^S := by
    have e := card_degLe hp
    rw [prod_pow_eq_pow_sum] at e
    exact_mod_cast e
  rw [MvPolynomial.eval_map,MvPolynomial.eval₂_eq']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hv (β) (hb : β ∈ P.support) :
      |(Int.castRingHom ℝ) (MvPolynomial.coeff β P) * ∏ j, x^β j| ≤
      (A:ℝ)^S * (1 + |x|)^S := by
    rw [abs_mul, Int.coe_castRingHom, prod_pow_eq_pow_sum, abs_pow]
    have he : |((MvPolynomial.coeff β P : ℤ) : ℝ)| ≤ (A:ℝ)^S := by
      have h := (coeff_natAbs_le_polyHeight P β).trans hh
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast h
    refine mul_le_mul he ?_ (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left one_pos.le) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (sum_le_sum (fun j _ => hp β hb j)))
  refine (sum_le_card_nsmul _ _ _ hv).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (A:ℝ)^S * (1 + |x|)^S)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, ← mul_pow]

lemma grid_card {m : ℕ} (d : Fin m → ℕ) :
    ((Fintype.piFinset (fun j => range (d j+1))).card:ℝ) ≤ 2^∑ j, d j := by
  have hb : (Fintype.piFinset (fun j => range (d j+1))).card ≤ 2^∑ j, d j := by
    rw [Fintype.card_piFinset, ← prod_pow_eq_pow_sum]
    simp only [card_range]
    exact prod_le_prod' fun _ _ => Nat.lt_two_pow_self
  exact_mod_cast hb

set_option maxHeartbeats 1200000 in
lemma taylor_vanish_at_pq {m : ℕ} [NeZero m] {p : Fin m → ℤ} {q d : Fin m → ℕ}
    {P : MvPolynomial (Fin m) ℤ} {H : ℕ} {x L : ℝ} (hH : 1 ≤ H) (hL : 0 < L)
    (hP : DegLe P d) (hht : polyHeight P ≤ (12 * H) ^ ∑ j, d j)
    (hv : VanishesBelow (MvPolynomial.map (Int.castRingHom ℝ) P) (fun _ => x) d
      ((1/2 - 1/64 : ℝ) * (m:ℝ)))
    (hd : ∀ j, 1 ≤ d j) (hq : ∀ j, 2 ≤ q j)
    (hb : ∀ j, |x - (p j:ℝ) / q j| ^ 4 * (q j:ℝ)^9 < 1)
    (hu : ∀ j, (d j:ℝ) * Real.log (q j) ≤ L)
    (hl : ∀ j, (256/257:ℝ) * L ≤ (d j:ℝ) * Real.log (q j))
    (hs : ((∑ j, d j : ℕ):ℝ) ≤ (m:ℝ) * L / Real.log (q 0))
    (hp : 0 < Real.log (q 0))
    (hc : 40 * Real.log (((192*H:ℕ):ℝ) * (1 + |x|)) < Real.log (q 0)) :
    VanishesBelow (MvPolynomial.map (Int.castRingHom ℚ) P)
      (fun j => (p j:ℚ) / q j) d (1/64) := by
  intro γ hγ
  let Q := divDeriv γ P
  let S := ∑ j, d j
  let y := fun j => (p j:ℝ) / q j
  let B := Fintype.piFinset (fun j => range (d j + 1))
  let A := (96*(H:ℝ)) * (1 + |x|)
  let E := Real.exp (-(21/20) * m * L)
  let Qr := MvPolynomial.map (Int.castRingHom ℝ) Q
  have hm : 0 < m := NeZero.pos _
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hQ : DegLe Q d := degLe_divDeriv hP γ
  have hQh : polyHeight Q ≤ (24 * H)^S := by
    rw [show 24 * H = 2 * (12 * H) by ring]
    exact derivative_size hP hht γ
  have hQr : DegLe Qr d := degLe_map _ hQ
  have hQv : VanishesBelow Qr (fun _ => x) d (15/32 * m) := by
    unfold Qr Q
    rw [divDeriv_map]
    exact vanishesBelow_of_le (vanishesBelow_divDeriv hv γ) (by linarith)
  have hA : 0 < A := by unfold A; positivity
  have hE : 0 < E := Real.exp_pos _
  have ht (β : Fin m → ℕ) :
      |MvPolynomial.eval (fun _ => x) (divDeriv (Finsupp.equivFunOnFinite.symm β) Qr) *
        ∏ j, (y j - x) ^ (β j)| ≤ A^S * E := by
    by_cases hlow : (∑ j, (β j:ℝ)/d j) < 15/32 * m
    · rw [hQv _ hlow,zero_mul,abs_zero]
      positivity
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · unfold Qr
      rw [← divDeriv_map]
      have h1 := eval_at_root (degLe_divDeriv hQ (Finsupp.equivFunOnFinite.symm β))
        (derivative_size hQ hQh _) x
      refine h1.trans_eq ?_
      dsimp [A,S]
      push_cast
      ring
    · refine decay (y := fun j => y j - x) hL hd hq ?_ hl β (le_of_not_gt hlow)
      intro j
      dsimp [y]
      rw [abs_sub_comm]
      exact hb j
  have hy : |MvPolynomial.eval y Qr| ≤ (((192 * H:ℕ):ℝ) * (1 + |x|))^S * E := by
    rw [eval_eq_taylor_divDeriv Qr d hQr y (fun _ => x)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul B _ _ (fun β _ => ht β)).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (grid_card d) (show 0 ≤ A^S * E by positivity)).trans_eq ?_
    rw [← mul_assoc, ← mul_pow]
    dsimp [A,S]
    push_cast
    ring
  rw [← divDeriv_map]
  apply small_eval p hQ hq
  have hd0 : 0 ≤ ∏ j, (q j:ℝ)^d j := by positivity
  exact lt_of_le_of_lt (mul_le_mul hy (denominator hq hu) hd0 (by positivity))
    (strict_margin hm hL (by positivity) hs hp hc)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f47d9cb68cd48e51a110c0080777a3c559eb208e/proofs/mo-67057.R1.H2.lean#L3647-L3989 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f47d9cb68cd48e51a110c0080777a3c559eb208e/proofs/mo-67057.R1.H2.lean#L3994-L4098 (via LTS Wiki)
set_option maxHeartbeats 12000000 in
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

namespace BeattyRatio

open Real

lemma algebraic_form (p : ℤ × ℤ × ℤ) :
    IsAlgebraic ℤ ((p.1:ℝ)*(1/√2)+p.2.1*(1/√3)-p.2.2) := by
  have ha (n : ℕ) : IsAlgebraic ℤ (√(n : ℝ)) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by positivity)]
    simpa using (isAlgebraic_intCast (R := ℤ) (A := ℝ) (n : ℤ))
  have h2 : IsAlgebraic ℤ (√2) := by simpa using ha 2
  have h3 : IsAlgebraic ℤ (√3) := by simpa using ha 3
  rw [one_div, one_div]
  exact ((IsAlgebraic.mul (isAlgebraic_intCast _) h2.inv).add
    (IsAlgebraic.mul (isAlgebraic_intCast _) h3.inv)).sub (isAlgebraic_intCast _)

lemma irrational_ratio {a b : ℝ} (hb : b ≠ 0)
    (h : ∀ i j : ℤ, i ≠ 0 → (i:ℝ)*a + j*b ≠ 0) :
    ∀ r : ℚ, (r:ℝ) ≠ a/b := by
  intro r hr
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hm : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hd]
  apply h (r.den : ℤ) (-r.num) (by exact_mod_cast r.den_ne_zero)
  rw [Int.cast_natCast, Int.cast_neg, (div_eq_iff hb).mp hr.symm, ← hm]
  ring

lemma lower_bound {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (h : c ≤ x^4) :
    1 ≤ (min 1 c)⁻¹ * x := by
  have hd : 0 < min 1 c := lt_min one_pos hc
  have he : min 1 c ≤ x := by
    by_contra! ht
    refine (pow_lt_pow_left₀ ht hx (by decide : 4 ≠ 0)).not_ge ?_
    calc
      (min 1 c)^4 = (min 1 c)^3 * min 1 c := by ring
      _ ≤ 1 * min 1 c :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hd.le (min_le_left _ _)) hd.le
      _ ≤ x^4 := by rw [one_mul]; exact (min_le_right _ _).trans h
  exact (inv_mul_cancel₀ hd.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left he (by positivity))

lemma signed_error {a b : ℝ} (hb : b ≠ 0) (i j : ℤ) (hi : i ≠ 0) :
    |a/b - ((-(i.sign * j) : ℤ) : ℝ) / (i.natAbs : ℝ)| * |b| * |(i:ℝ)| =
      |(i:ℝ)*a + j*b| := by
  have hm : (i.natAbs : ℝ) ≠ 0 := by exact_mod_cast (Int.natAbs_ne_zero.mpr hi)
  have hs : (i.sign : ℝ) * i = (i.natAbs : ℝ) := by
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_self]
  rw [← abs_mul, ← abs_mul, Int.cast_neg, Int.cast_mul]
  congr 1
  field_simp
  linear_combination (j:ℝ)*b*hs

-- With denominator |i| and numerator -sign(i)j the approximation
-- error times |b| |i| equals |ia+jb|. Since |i| ≥ 1, the fourth
-- power bound with exponent 9 also holds with exponent 12.
lemma binary_bound {a b : ℝ} (hb : b ≠ 0)
    (hr : ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c ≤ |a/b - (p:ℝ) / (q:ℝ)|^4 * (q:ℝ)^9) :
    ∃ K : ℝ, 0 < K ∧ ∀ i j : ℤ, i ≠ 0 →
      1 ≤ K * (i:ℝ)^2 * |i*a + j*b| := by
  obtain ⟨c,hc,hr⟩ := hr
  have hc' : 0 < c * |b|^4 := by positivity
  refine ⟨(min 1 (c * |b|^4))⁻¹, by positivity, ?_⟩
  intro i j hi
  have h := hr (-(i.sign * j)) i.natAbs (Int.natAbs_pos.mpr hi)
  have hu : 1 ≤ |(i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have ht : (i.natAbs:ℝ) = |(i:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [mul_assoc]
  apply lower_bound hc' (by positivity)
  let e := |a/b - ((-(i.sign * j) : ℤ) : ℝ) / (i.natAbs : ℝ)|
  calc
    _ ≤ e^4 * (i.natAbs:ℝ)^9 * |b|^4 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ e^4 * |(i:ℝ)|^12 * |b|^4 := by
      rw [ht]
      gcongr
      norm_num
    _ = _ := by
      rw [← signed_error hb i j hi, ← sq_abs (i:ℝ)]
      unfold e
      ring

end BeattyRatio

theorem OMA.solution : OMA.R_oeis_a346308_R2_H3_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a346308_R2_H3_R1_H1_R1.H2
  intro L p q hq hind
  have ha : IsAlgebraic ℤ (L p / L q) := by
    rw [div_eq_mul_inv]
    exact (BeattyRatio.algebraic_form p).mul (BeattyRatio.algebraic_form q).inv
  exact BeattyRatio.binary_bound hq
    (RothPart3.roth_theorem_9_4 (L p / L q) ha (BeattyRatio.irrational_ratio hq hind))
