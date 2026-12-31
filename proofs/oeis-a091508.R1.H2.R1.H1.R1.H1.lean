import OMAReductions.R_oeis_a091508_R1_H2_R1_H1_R1

-- Credit: @ordinarybob
-- Source: https://oeis.org/A091508

namespace OMA.P_oeis_a091508_R1_H2_R1_H1_R1_H1

open OMA.S_oeis_a091508

private lemma b_one_odd (n : ℕ) (hodd : n % 2 = 1) : b n 1 = n + 2 := by
  change (if Nat.gcd 2 (b n 0) = 1 then b n 0 + 2 else b n 0 / Nat.gcd 2 (b n 0)) = n + 2
  have hgcd : Nat.gcd 2 n = 1 := by
    rw [Nat.gcd_rec, hodd]
    decide
  change (if Nat.gcd 2 n = 1 then n + 2 else n / Nat.gcd 2 n) = n + 2
  rw [if_pos hgcd]

private lemma b_two_odd (n : ℕ) (hodd : n % 2 = 1) :
    (n % 3 = 1 ∧ b n 2 = (n + 2) / 3) ∨ (n % 3 ≠ 1 ∧ b n 2 = n + 5) := by
  have h1 : b n 1 = n + 2 := b_one_odd n hodd
  have hstep : b n 2 = if Nat.gcd 3 (b n 1) = 1 then b n 1 + 3 else b n 1 / Nat.gcd 3 (b n 1) := rfl
  rw [h1] at hstep
  have hmod : (n + 2) % 3 = 0 ∨ (n + 2) % 3 = 1 ∨ (n + 2) % 3 = 2 := by omega
  rcases hmod with h0 | h1m | h2m
  · have hgcd : Nat.gcd 3 (n + 2) = 3 := by
      rw [Nat.gcd_rec, h0]
      decide
    simp only [hgcd, if_neg (by decide : ¬ 3 = 1)] at hstep
    left
    exact ⟨by omega, hstep⟩
  · have hgcd : Nat.gcd 3 (n + 2) = 1 := by
      rw [Nat.gcd_rec, h1m]
      decide
    rw [if_pos hgcd] at hstep
    right
    refine ⟨by omega, by omega⟩
  · have hgcd : Nat.gcd 3 (n + 2) = 1 := by
      rw [Nat.gcd_rec, h2m]
      decide
    rw [if_pos hgcd] at hstep
    right
    refine ⟨by omega, by omega⟩

private lemma b_three_odd (n : ℕ) (hodd : n % 2 = 1) :
    (n % 3 = 1 ∧ 3 * b n 3 = n + 14 ∧ b n 3 % 2 = 1) ∨
    (n % 3 ≠ 1 ∧ n % 4 = 1 ∧ 2 * b n 3 = n + 5 ∧ b n 3 % 2 = 1 ∧ b n 3 % 3 ≠ 0) ∨
    (n % 3 ≠ 1 ∧ n % 4 = 3 ∧ 4 * b n 3 = n + 5 ∧ b n 3 % 3 ≠ 0) := by
  have hstep : b n 3 = if Nat.gcd 4 (b n 2) = 1 then b n 2 + 4 else b n 2 / Nat.gcd 4 (b n 2) := rfl
  rcases b_two_odd n hodd with ⟨hm3, h2⟩ | ⟨hm3, h2⟩
  · rw [h2] at hstep
    have h2odd : ((n + 2) / 3) % 4 = 1 ∨ ((n + 2) / 3) % 4 = 3 := by omega
    have hgcd : Nat.gcd 4 ((n + 2) / 3) = 1 := by
      rcases h2odd with hr | hr <;> rw [Nat.gcd_rec, hr] <;> decide
    rw [if_pos hgcd] at hstep
    left
    omega
  · rw [h2] at hstep
    have hmod4 : (n + 5) % 4 = 2 ∨ (n + 5) % 4 = 0 := by omega
    rcases hmod4 with hr2 | hr0
    · have hgcd : Nat.gcd 4 (n + 5) = 2 := by
        rw [Nat.gcd_rec, hr2]
        decide
      simp only [hgcd, if_neg (by decide : ¬ 2 = 1)] at hstep
      right
      left
      omega
    · have hgcd : Nat.gcd 4 (n + 5) = 4 := by
        rw [Nat.gcd_rec, hr0]
        decide
      simp only [hgcd, if_neg (by decide : ¬ 4 = 1)] at hstep
      right
      right
      omega

end OMA.P_oeis_a091508_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a091508_R1_H2_R1_H1_R1.H1 := by
  intro n hn hodd
  have hcls := OMA.P_oeis_a091508_R1_H2_R1_H1_R1_H1.b_three_odd n hodd
  set y : ℕ := OMA.S_oeis_a091508.b n 3 with hy_def
  have hy39 : 39 ≤ y := by omega
  by_cases hgood : y % 2 = 1 ∧ y % 3 ≠ 0
  · let m : ℕ := 2 * y - 5
    have hm_odd : m % 2 = 1 := by omega
    have hm_cls := OMA.P_oeis_a091508_R1_H2_R1_H1_R1_H1.b_three_odd m hm_odd
    have hbm : OMA.S_oeis_a091508.b m 3 = y := by omega
    refine ⟨m, by omega, hm_odd, Or.inl ⟨by omega, by omega⟩, hbm, ?_⟩
    intro x hxodd hbx
    have hx_cls := OMA.P_oeis_a091508_R1_H2_R1_H1_R1_H1.b_three_odd x hxodd
    rw [hbx] at hx_cls
    omega
  · refine ⟨n, by omega, hodd, Or.inr ⟨hn, ?_⟩, rfl, ?_⟩
    · omega
    · intro x hxodd hbx
      have hx_cls := OMA.P_oeis_a091508_R1_H2_R1_H1_R1_H1.b_three_odd x hxodd
      rw [hbx] at hx_cls
      omega
