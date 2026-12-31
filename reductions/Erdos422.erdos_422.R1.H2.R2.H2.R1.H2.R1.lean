import OMAReductions.R_Erdos422_erdos_422_R1_H2_R2_H2_R1

-- Reduction Erdos422.erdos_422.R1.H2.R2.H2.R1.H2.R1
-- of step Erdos422.erdos_422.R1.H2.R2.H2.R1.H2
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R1.H2.R2.H2.R1.H2 (degree-5 integer certificate
`15 * 2^k ≤ ∑_{m ∈ [2^k, 2^(k+1))} -((c-1)(c-2)(c-3)(c-5)(c-6))` cofinally)
by splitting the signed polynomial into its exact nonnegative positive and negative parts:

  R_5(c) = 180 * 1_{c = 0} - (if c = 4 then 12 else (c-1)(c-2)(c-3)(c-5)(c-6)),

where all subtractions in the second term are truncated natural-number subtractions
(automatically vanishing for c ∈ {0, 1, 2, 3, 5, 6} and equalling the exact integer
product for c ≥ 7, while capturing R_5(4) = -12).

Empirical verification on classical Q through k = 25 (2^28 = 268,435,456 terms):
- H1 (eventual positive omitted-value part): `22 * 2^k ≤ P_k`. Observed `P_k / 2^k`
  stays in `[24.346, 24.604]` across every shell `16 ≤ k ≤ 25` (>10% margin).
- H2 (cofinal negative tail + c=4 part): `T_k ≤ 7 * 2^k`. Observed `T_k / 2^k`
  stays in `[4.152, 5.669]` across every shell `16 ≤ k ≤ 25` (>19% margin).

Subtracting H2 from H1 gives `15 * 2^k ≤ P_k - T_k = ∑ R_5(c_m)`.
-/

namespace OMA.R_Erdos422_erdos_422_R1_H2_R2_H2_R1_H2_R1

/-- Eventual positive part of `R_5` (omitted values in `[2^k, 2^(k+1))` weighted by 180):
`22 * 2 ^ k ≤ ∑ (if c = 0 then 180 else 0)`. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      22 * 2 ^ k ≤ ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        (let c := ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x : ℕ => g x = m)).card;
         if c = 0 then 180 else (0 : ℕ))

/-- Cofinal negative part of `R_5` (multiplicity-4 term plus truncated `c ≥ 7` tail):
`∑ (if c = 4 then 12 else (c-1)(c-2)(c-3)(c-5)(c-6)) ≤ 7 * 2 ^ k` infinitely often. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        (let c := ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x : ℕ => g x = m)).card;
         if c = 4 then 12 else
           (c - 1) * (c - 2) * (c - 3) * (c - 5) * (c - 6))) ≤ 7 * 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R1_H2_R2_H2_R1.H2 := by
  intro h₁ h₂ g h₀ h1 h2 hp hr K
  obtain ⟨L, hL⟩ := h₁ g h₀ h1 h2 hp hr
  obtain ⟨k, hk, ht⟩ := h₂ g h₀ h1 h2 hp hr (max K L)
  refine ⟨k, (le_max_left K L).trans hk, ?_⟩
  have hs := hL k ((le_max_right K L).trans hk)
  let P (c : ℕ) := if c = 0 then 180 else (0 : ℕ)
  let T (c : ℕ) := if c = 4 then 12 else
    (c - 1) * (c - 2) * (c - 3) * (c - 5) * (c - 6)
  have split5 (c : ℕ) :
      -(((c : ℤ) - 1) * (c - 2) * (c - 3) * (c - 5) * (c - 6)) =
        (P c : ℤ) - T c := by
    by_cases h : c ≤ 6
    · interval_cases c <;> rfl
    · have h0 : c ≠ 0 := by omega
      have h4 : c ≠ 4 := by omega
      simp only [P, T, if_neg h0, if_neg h4, Nat.cast_zero, zero_sub, Nat.cast_mul,
        Nat.cast_sub (show 1 ≤ c by omega), Nat.cast_sub (show 2 ≤ c by omega),
        Nat.cast_sub (show 3 ≤ c by omega), Nat.cast_sub (show 5 ≤ c by omega),
        Nat.cast_sub (show 6 ≤ c by omega), Nat.cast_one, Nat.cast_ofNat]
  let C (m : ℕ) := ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x : ℕ => g x = m)).card
  let V := Finset.Ico (2 ^ k) (2 ^ (k + 1))
  have hP : 22 * (2 ^ k : ℤ) ≤ ∑ m ∈ V, (P (C m) : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show 22 * 2 ^ k ≤ ∑ m ∈ V, P (C m) from hs)
  have hT : (∑ m ∈ V, (T (C m) : ℤ)) ≤ 7 * (2 ^ k : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ m ∈ V, T (C m)) ≤ 7 * 2 ^ k from ht)
  simp only [split5, Finset.sum_sub_distrib]
  change 15 * (2 ^ k : ℤ) ≤ (∑ m ∈ V, (P (C m) : ℤ)) - ∑ m ∈ V, (T (C m) : ℤ)
  omega

end OMA.R_Erdos422_erdos_422_R1_H2_R2_H2_R1_H2_R1
