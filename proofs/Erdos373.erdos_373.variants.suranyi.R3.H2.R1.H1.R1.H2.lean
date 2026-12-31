import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/167796#reductions/Erdos373.erdos_373.variants.suranyi.R3.H2.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2bd007620882dd9892be5f755e9fc9eea5e3d3a4/reductions/Erdos373.erdos_373.variants.suranyi.R3.H2.R1.H1.R1.lean

-- Extend the finite search from the companion interval through 300.
-- Nine bisections suffice for the possible b between 7 and a.
namespace FiniteSuranyiUpper

-- Locate the possible value of b by binary search on a! * b!.
-- Running out of fuel never certifies an unchecked nonempty interval.
private def excludes (n a lo hi : ℕ) : ℕ → Bool
  | 0 => decide (hi < lo)
  | t + 1 =>
    if hi < lo then true else
    let m := (lo + hi) / 2
    if (Nat.factorial n) < (Nat.factorial a) * (Nat.factorial m) then excludes n a lo (m - 1) t
    else if (Nat.factorial a) * (Nat.factorial m) < (Nat.factorial n) then excludes n a (m + 1) hi t
    else false

private lemma excludes_sound (n a b : ℕ) (t : ℕ) :
    ∀ lo hi, lo ≤ b → b ≤ hi → excludes n a lo hi t = true → (Nat.factorial n) ≠ (Nat.factorial a) * (Nat.factorial b) := by
  induction t with
  | zero =>
    intro lo hi hl hh hc
    simp only [excludes, decide_eq_true_eq] at hc
    omega
  | succ t ih =>
    intro lo hi hl hh hc he
    rw [excludes, if_neg (not_lt.mpr (hl.trans hh))] at hc
    let m := (lo + hi) / 2
    change (if (Nat.factorial n) < (Nat.factorial a) * (Nat.factorial m) then excludes n a lo (m - 1) t else
        if (Nat.factorial a) * (Nat.factorial m) < (Nat.factorial n) then excludes n a (m + 1) hi t else false) = true at hc
    by_cases h₁ : (Nat.factorial n) < (Nat.factorial a) * (Nat.factorial m)
    · have hbm : b < m := by
        by_contra! hmb
        rw [he] at h₁
        exact (not_le.mpr h₁) (Nat.mul_le_mul_left ((Nat.factorial a)) (Nat.factorial_le hmb))
      rw [if_pos h₁] at hc
      exact ih lo (m-1) hl (by omega) hc he
    · rw [if_neg h₁] at hc
      by_cases h₂ : (Nat.factorial a) * (Nat.factorial m) < (Nat.factorial n)
      · have hmb : m < b := by
          by_contra! hbm
          rw [he] at h₂
          exact (not_le.mpr h₂) (Nat.mul_le_mul_left ((Nat.factorial a)) (Nat.factorial_le hbm))
        rw [if_pos h₂] at hc
        exact ih (m+1) hi hmb hh hc he
      · rw [if_neg h₂] at hc
        contradiction

private def row (n : ℕ) : Bool :=
  (List.range' 7 (n - 8)).all fun a => excludes n a 7 a 9

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
private lemma checked : (List.range' 151 150).all row = true := by
  decide +kernel

end FiniteSuranyiUpper

open FiniteSuranyiUpper

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R3_H2_R1_H1_R1.H2 := by
  intro n a b hlow hn _ ha hb hba hgap h7 he
  have han : a < n := by
    apply (Nat.factorial_lt (by omega : 0 < a)).mp
    rw [he]
    exact (lt_mul_of_one_lt_right (Nat.factorial_pos _) (Nat.one_lt_factorial.mpr hb))
  have hr := List.all_eq_true.mp checked n (List.mem_range'_1.mpr (by omega))
  have ht := List.all_eq_true.mp hr a (List.mem_range'_1.mpr (by omega))
  exact excludes_sound n a b 9 7 a h7 hba ht he
