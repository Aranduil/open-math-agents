import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Sharp Gaussian–Poisson analytic window for unit-weight ties

Restricts the unit-weight ternary screen residual `H4` (from PR #404343 by gp5)
to the razor-thin analytic tie curve derived by Gaussian–Poisson summation on
the central binomial power sums.

* `H1` states the unconditional Gaussian–Poisson multiplicative descent and
  ascent criteria (`master_descent` and `master_ascent`) for even `k = 2h ≥ 100`,
  `l ≥ 12`, `3 l < 5 (2h + 1)`.
* `H2` is a tie-free elementary real-analysis lemma: whenever both `master_descent`
  and `master_ascent` fail at `(h, l)` with `2h + 1 < 2 l^2`, the pair satisfies
  the logarithmic window `tie_log_window` and the `6/5` sharp tie band `tie_band`.
* `H3` is the parent residual `H4` restricted to pairs `(l, r)` lying inside this
  analytic window. Together with `gp5/Joint.lean`, this shrinks the surviving
  pairs with `l ≤ X` from `O(X^(1/2) log X)` exponents and `O(X^(3/2))` rows per
  exponent to a 1D curve with at most one even `r` per `l`, at most one `l` per
  even `r`, and `O(X^(1/3))` total pairs, eliminating all previously known
  ternary-screen witnesses such as `(l = 3781, r = 9966)` and `(l = 2121, r = 797328)`.

Builds on the unit-weight reductions of @JinhyeokYun (#363007), @GearoidDC (#386553),
o4, xg7, gp1, gp5, and gpo.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
open Finset OMA.S_arxiv_2604_14639

/-- Gaussian–Poisson multiplicative descent and ascent criteria for even `k = 2 * h ≥ 100`. -/
def H1 : Prop :=
  ∀ h l : ℕ, 50 ≤ h → 12 ≤ l → 3 * l < 5 * (2 * h + 1) →
    let k : ℝ := 2 * (h : ℝ)
    let β0 := Real.pi ^ 2 * (k + 1) / (2 * (l : ℝ))
    let β1 := Real.pi ^ 2 * (k + 2) / (2 * (l : ℝ))
    (((1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
          (1 + 2 * Real.exp (-β0) / (1 - Real.exp (-3 * β0))) <
        (1 - 1 / (k + 2)) ^ l * Real.exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * Real.exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ)))) →
      (∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i) ^ l) *
          (∑ i ∈ range (2 * h + 1), ((2 * h).choose i) ^ l) <
        (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i) ^ l) *
          (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i) ^ l)) ∧
    (((1 - 1 / (k + 2)) ^ l * Real.exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * Real.exp (-β1) + 2 * Real.exp (-4 * β1)) <
        (1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * Real.exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ)))) →
      (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i) ^ l) *
          (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i) ^ l) <
        (∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i) ^ l) *
          (∑ i ∈ range (2 * h + 1), ((2 * h).choose i) ^ l))

/-- Tie-free real-analysis extraction of the log window and 6/5 tie band. -/
def H2 : Prop :=
  ∀ h l : ℕ, 50 ≤ h → 12 ≤ l → 2 * h + 1 < 2 * l ^ 2 → 3 * l < 5 * (2 * h + 1) →
    let k : ℝ := 2 * (h : ℝ)
    let β0 := Real.pi ^ 2 * (k + 1) / (2 * (l : ℝ))
    let β1 := Real.pi ^ 2 * (k + 2) / (2 * (l : ℝ))
    ¬ ((1 - 1 / (2 * k + 2)) ^ l * (1 + ((k + 1) / (2 * k + 1)) ^ l) *
          (1 + 2 * Real.exp (-β0) / (1 - Real.exp (-3 * β0))) <
        (1 - 1 / (k + 2)) ^ l * Real.exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * Real.exp (-β1) - 4 / (5 * (k + 2) * (l : ℝ)))) →
    ¬ ((1 - 1 / (k + 2)) ^ l * Real.exp ((l : ℝ) / (2 * (k + 2))) * Real.sqrt ((k + 2) / (k + 1)) *
          (1 - 2 * Real.exp (-β1) + 2 * Real.exp (-4 * β1)) <
        (1 - 1 / (2 * k + 2)) ^ l * (1 + 2 * Real.exp (-β0) - 4 / (5 * (k + 1) * (l : ℝ)))) →
    Real.pi ^ 2 * (k + 1) < 2 * (l : ℝ) * Real.log (9 * (k + 1)) ∧
    2 * (l : ℝ) * Real.log (6 * (k + 1)) < Real.pi ^ 2 * (k + 2) ∧
    |4 * Real.exp (-(Real.pi ^ 2 * (k + 3 / 2) / (2 * (l : ℝ)))) -
        (1 / (2 * (k + 1)) + (l : ℝ) / (8 * (k + 1) ^ 2))| <
      6 / (5 * (k + 1) * (l : ℝ))

/-- Remaining unit-weight ternary screen restricted to the sharp analytic tie band. -/
def H3 : Prop :=
  ∀ l m r s : ℕ, 600 < l → 0 < l → l < 6*((m+3)/3) → 5 ≤ m →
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

theorem main : H1 → H2 → H3 →
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro master extract residual l m r s hl hp hw hm hr hr' hs hs' hrs hcond heq
  obtain ⟨hmr, hsr, heven, hodd, hlo, hhi, hscreen⟩ := hcond
  subst hmr hsr
  obtain ⟨h, hr_eq⟩ := heven
  have hr2 : r = 2 * h := by omega
  have hh50 : 50 ≤ h := by omega
  have hl12 : 12 ≤ l := by omega
  have htie :
      (∑ i ∈ range (2 * h + 1), ((3 * (2 * h) + 1).choose i) ^ l) *
          (∑ i ∈ range (2 * h + 2), ((2 * h + 1).choose i) ^ l) =
        (∑ i ∈ range (2 * h + 2), ((3 * (2 * h) + 1).choose i) ^ l) *
          (∑ i ∈ range (2 * h + 1), ((2 * h).choose i) ^ l) := by
    have hD1 : (0 : ℝ) < ∑ i ∈ range (2 * h + 1), (((2 * h).choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
      OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l (2 * h)
    have hD2 : (0 : ℝ) < ∑ i ∈ range (2 * h + 2), (((2 * h + 1).choose i : ℝ) * (1 : ℝ) ^ i) ^ l :=
      OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l (2 * h + 1)
    have h' := heq
    rw [hr2] at h'
    unfold x at h'
    rw [div_eq_div_iff hD1.ne' hD2.ne'] at h'
    simp only [one_pow, mul_one] at h'
    exact_mod_cast h'
  obtain ⟨hdesc, hasc⟩ := master h l hh50 hl12 (by omega)
  obtain ⟨hw_lo, hw_hi, hband⟩ := extract h l hh50 hl12 (by omega) (by omega)
    (fun hc => (hdesc hc).ne' htie) (fun hc => (hasc hc).ne htie)
  have hrR : (r : ℝ) = 2 * (h : ℝ) := by exact_mod_cast hr2
  rw [← hrR] at hw_lo hw_hi hband
  exact residual l (3 * r + 1) r (r + 1) hl hp hw hm hr hr' hs hs' hrs
    ⟨rfl, rfl, ⟨h, hr_eq⟩, hodd, hlo, hhi, hw_lo, hw_hi, hband, hscreen⟩ heq

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
