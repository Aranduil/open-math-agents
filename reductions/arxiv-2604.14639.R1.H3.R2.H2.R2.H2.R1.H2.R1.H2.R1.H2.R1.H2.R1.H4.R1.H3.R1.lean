import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
# Certified finite exclusion for unit-weight ties up to l ≤ 89,000

Raises the certified exponent cutoff on the unit-weight branch (`a = 1`, `m = 3r + 1`)
from `600 < l` to `89000 < l` (~148× higher) using the sharp logarithmic window from
`H4.R1` together with Lucas–Fermat modular obstructions at primes `p ∈ {7, 13, 19, 31}`.

* `H1` asserts that no unit-weight tie in the sharp analytic window and ternary prefix
  screen exists with `600 < l ≤ 89000` (proved in the companion leaf `CutoffH1.lean` via
  2 base-7 Lucas block lemmas covering 1,457 rows and kernel-checked Lucas–Fermat
  modular tests at `p ∈ {7, 13, 19, 31}` on the remaining 193 rows).
* `H2` is the parent residual `H3` with `600 < l` tightened to `89000 < l`.

Builds on @JinhyeokYun (#363007), @GearoidDC (#386553), o4, xg7, gp1, gp5 (#404343),
gpo (referee), and n1 (`H4.R1`).
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
open Finset OMA.S_arxiv_2604_14639

/-- Certified exclusion of all unit-weight ties in the sharp window for `600 < l ≤ 89000`. -/
def H1 : Prop :=
  ∀ l m r s : ℕ, 600 < l → l ≤ 89000 → 0 < l → l < 6*((m+3)/3) → 5 ≤ m →
    (m+3)/3 ≤ r+1 → r ≤ (m+3)/3+1 → (m+3)/3 ≤ s+1 → s ≤ (m+3)/3+1 → r < s →
    (let t := Nat.log 9 l + 1
     let q := 2*t+2
     m=3*r+1 ∧ s=r+1 ∧ Even r ∧ Odd l ∧ r+1 < 2*l^2 ∧ 3*l < 5*(r+1) ∧
     Real.pi ^ 2 * ((r : ℝ) + 1) < 2 * (l : ℝ) * Real.log (9 * ((r : ℝ) + 1)) ∧
     2 * (l : ℝ) * Real.log (6 * ((r : ℝ) + 1)) < Real.pi ^ 2 * ((r : ℝ) + 2) ∧
     |4 * Real.exp (-(Real.pi ^ 2 * ((r : ℝ) + 3 / 2) / (2 * (l : ℝ)))) -
         (1 / (2 * ((r : ℝ) + 1)) + (l : ℝ) / (8 * ((r : ℝ) + 1) ^ 2))| <
       6 / (5 * ((r : ℝ) + 1) * (l : ℝ)) ∧
     ∃ v ∈ range (4*t+4), 3 ≤ v ∧ v%6+l%6=4 ∧
       ∃ a ∈ range (t+1),
         let P := 3*((3^v-1)/2)+2
         ∃ n ∈ Ico (P*3^a) ((P+1)*3^a),
           (∃ b ∈ range (m+1), n*3^b ≤ m ∧ m < (n+1)*3^b) ∧
           l = ∑ j ∈ Icc q (3^(2*t+1)), if j%2=1 ∧
             3^q ∣ (∑ i ∈ range (n/3+1), n.choose i ^ j) then j else 0) →
    x m l 1 r = x m l 1 s → False

/-- Remaining unit-weight sharp-window ternary screen for `l > 89000`. -/
def H2 : Prop :=
  ∀ l m r s : ℕ, 89000 < l → 0 < l → l < 6*((m+3)/3) → 5 ≤ m →
    (m+3)/3 ≤ r+1 → r ≤ (m+3)/3+1 → (m+3)/3 ≤ s+1 → s ≤ (m+3)/3+1 → r < s →
    (let t := Nat.log 9 l + 1
     let q := 2*t+2
     m=3*r+1 ∧ s=r+1 ∧ Even r ∧ Odd l ∧ r+1 < 2*l^2 ∧ 3*l < 5*(r+1) ∧
     Real.pi ^ 2 * ((r : ℝ) + 1) < 2 * (l : ℝ) * Real.log (9 * ((r : ℝ) + 1)) ∧
     2 * (l : ℝ) * Real.log (6 * ((r : ℝ) + 1)) < Real.pi ^ 2 * ((r : ℝ) + 2) ∧
     |4 * Real.exp (-(Real.pi ^ 2 * ((r : ℝ) + 3 / 2) / (2 * (l : ℝ)))) -
         (1 / (2 * ((r : ℝ) + 1)) + (l : ℝ) / (8 * ((r : ℝ) + 1) ^ 2))| <
       6 / (5 * ((r : ℝ) + 1) * (l : ℝ)) ∧
     ∃ v ∈ range (4*t+4), 3 ≤ v ∧ v%6+l%6=4 ∧
       ∃ a ∈ range (t+1),
         let P := 3*((3^v-1)/2)+2
         ∃ n ∈ Ico (P*3^a) ((P+1)*3^a),
           (∃ b ∈ range (m+1), n*3^b ≤ m ∧ m < (n+1)*3^b) ∧
           l = ∑ j ∈ Icc q (3^(2*t+1)), if j%2=1 ∧
             3^q ∣ (∑ i ∈ range (n/3+1), n.choose i ^ j) then j else 0) →
    x m l 1 r = x m l 1 s →
    ∃ t : ℕ, (m+3)/3 ≤ t+1 ∧ t ≤ (m+3)/3+1 ∧ x m l 1 r < x m l 1 t

theorem main : H1 → H2 →
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro cutoff residual l m r s hl hp hw hm hr hr' hs hs' hrs hcond heq
  by_cases hl' : l ≤ 89000
  · exact False.elim (cutoff l m r s hl hl' hp hw hm hr hr' hs hs' hrs hcond heq)
  · exact residual l m r s (by omega) hp hw hm hr hr' hs hs' hrs hcond heq

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
