import OMAReductions.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at n = 456.
-/

namespace OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators
open ZagierMZV
open ZagierMZV
open ZagierMZV
open ZagierMZV
open ZagierMZV

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 456 → ∀ T : Finset (List ℕ),
    (∀ s ∈ T, s.sum = n ∧ ∀ a ∈ s, a = 2 ∨ a = 3) →
    LinearIndependent ℚ (fun s : ↥T =>
      ∑' m : {f : Fin s.val.reverse.length → ℕ // StrictMono f},
        ∏ i : Fin s.val.reverse.length, 1 / ((m.val i : ℝ) + 1) ^ (s.val.reverse.get i))

open ZagierMZV

def H2 : Prop :=
  ∀ n : ℕ, 456 < n → n ≤ 608 → ∀ T : Finset (List ℕ),
    (∀ s ∈ T, s.sum = n ∧ ∀ a ∈ s, a = 2 ∨ a = 3) →
    LinearIndependent ℚ (fun s : ↥T =>
      ∑' m : {f : Fin s.val.reverse.length → ℕ // StrictMono f},
        ∏ i : Fin s.val.reverse.length, 1 / ((m.val i : ℝ) + 1) ^ (s.val.reverse.get i))

open ZagierMZV

theorem main : H1 → H2 → OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 456
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
