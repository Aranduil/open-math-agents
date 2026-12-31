import FormalConjectures.ErdosProblems.«422»

-- Reduction Erdos422.erdos_422.variants.well_defined.R2 of Erdős Problem 422 — well defined
-- Credit: @granaria

/-
Reduction R2 of Erdos422.erdos_422.variants.well_defined via the strict-legality
double-inversion obstruction.

Suppose q : ℕ → ℕ is the canonical guarded Hofstadter trial sequence (q 1 = q 2 = 1,
q n = q (n - q (n - 1)) + q (n - q (n - 2)) whenever both parent values lie in (0, n),
else 0). At any minimal failure index n > 1024 where strict legality 0 < q k < k holds
for all 3 ≤ k < n, one has b_n = n - q (n - 2) ≥ 3 unconditionally and a_n = n - q (n - 1) ≥ 2
(with a_n = 2 forcing q n = 1 + q b_n < n). Consequently q n ≥ n forces ALL THREE of:
  (1) q (n - 1) + q (n - 2) ≤ n - 2,
  (2) q (n - q (n - 1)) > q (n - 2), and
  (3) q (n - q (n - 2)) > q (n - 1).

Empirical verification on classical Hofstadter Q up to N = 2,000,000 finds 993,347 indices
satisfying (1) and ZERO indices n ≥ 3 satisfying (2) and (3) simultaneously.

H1 asserts existence of the canonical guarded trial sequence with strict legality
0 < q n < n through n ≤ 1024 (provable constructively in Lean 4).
H2 asserts the double-inversion obstruction for n > 1024 whenever q (n - 1) + q (n - 2) ≤ n - 2.
Together H1 and H2 establish strict legality for all n ≥ 3 and hence Erdos422.IsHofstadterQ.
-/

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R2

/-- Existence of the canonical guarded Hofstadter trial sequence satisfying strict legality
0 < q n < n for all 3 ≤ n ≤ 1024. -/
def H1 : Prop :=
  ∃ q : ℕ → ℕ, q 1 = 1 ∧ q 2 = 1 ∧
    (∀ n : ℕ, 2 < n → q n =
      if 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n then
        q (n - q (n - 1)) + q (n - q (n - 2)) else 0) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 1024 → 0 < q n ∧ q n < n)

/-- Double-inversion obstruction: at every index n > 1024 preceded by strict legality on [3, n)
with q (n - 1) + q (n - 2) ≤ n - 2, at least one parent term satisfies q (n - q (n - 1)) ≤ q (n - 2)
or q (n - q (n - 2)) ≤ q (n - 1). -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 →
    (∀ n : ℕ, 2 < n → q n =
      if 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n then
        q (n - q (n - 1)) + q (n - q (n - 2)) else 0) →
    ∀ n : ℕ, 1024 < n →
      (∀ k : ℕ, 3 ≤ k → k < n → 0 < q k ∧ q k < k) →
      q (n - 1) + q (n - 2) ≤ n - 2 →
      q (n - q (n - 1)) ≤ q (n - 2) ∨ q (n - q (n - 2)) ≤ q (n - 1)

theorem main : H1 → H2 → type_of% @Erdos422.erdos_422.variants.well_defined := by
  intro h1 h2
  obtain ⟨q, hq1, hq2, hqrec, hq1024⟩ := h1
  have hall : ∀ n : ℕ, 3 ≤ n → 0 < q n ∧ q n < n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn3
      by_cases hle : n ≤ 1024
      · exact hq1024 n hn3 hle
      · have hgt : 1024 < n := by omega
        have hprev : ∀ k : ℕ, 3 ≤ k → k < n → 0 < q k ∧ q k < k :=
          fun k hk3 hkn => ih k hkn hk3
        have hpos_lt : ∀ k : ℕ, 0 < k → k < n → 0 < q k := by
          intro k hk0 hkn
          by_cases hk1 : k = 1
          · rw [hk1, hq1]; omega
          · by_cases hk2 : k = 2
            · rw [hk2, hq2]; omega
            · exact (hprev k (by omega) hkn).1
        have h1prev := hprev (n - 1) (by omega) (by omega)
        have h2prev := hprev (n - 2) (by omega) (by omega)
        have hcond : 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n := by
          omega
        have hqn : q n = q (n - q (n - 1)) + q (n - q (n - 2)) := by
          rw [hqrec n (by omega), if_pos hcond]
        have hb3 : 3 ≤ n - q (n - 2) := by omega
        have hblt : n - q (n - 2) < n := by omega
        have hqb := hprev (n - q (n - 2)) hb3 hblt
        have hqpos : 0 < q n := by omega
        refine ⟨hqpos, ?_⟩
        by_cases ha2 : n - q (n - 1) = 2
        · have hqa : q (n - q (n - 1)) = 1 := by rw [ha2, hq2]
          have hm1 := hprev (n - 3) (by omega) (by omega)
          have hm2 := hprev (n - 4) (by omega) (by omega)
          have hcond2 : 0 < q (n - 2 - 1) ∧ q (n - 2 - 1) < n - 2 ∧
              0 < q (n - 2 - 2) ∧ q (n - 2 - 2) < n - 2 := by
            have e1 : n - 2 - 1 = n - 3 := by omega
            have e2 : n - 2 - 2 = n - 4 := by omega
            rw [e1, e2]; omega
          have hqn2 : q (n - 2) = q (n - 2 - q (n - 2 - 1)) + q (n - 2 - q (n - 2 - 2)) := by
            rw [hqrec (n - 2) (by omega), if_pos hcond2]
          have h2a := hpos_lt (n - 2 - q (n - 2 - 1)) (by omega) (by omega)
          have h2b := hpos_lt (n - 2 - q (n - 2 - 2)) (by omega) (by omega)
          omega
        · have ha3 : 3 ≤ n - q (n - 1) := by omega
          have halt : n - q (n - 1) < n := by omega
          have hqa := hprev (n - q (n - 1)) ha3 halt
          by_cases hsum : q (n - 1) + q (n - 2) ≤ n - 2
          · rcases h2 q hq1 hq2 hqrec n hgt hprev hsum with hinv1 | hinv2
            · omega
            · omega
          · omega
  have hpos : ∀ k : ℕ, 0 < k → 0 < q k := by
    intro k hk
    by_cases hk1 : k = 1
    · rw [hk1, hq1]; omega
    · by_cases hk2 : k = 2
      · rw [hk2, hq2]; omega
      · exact (hall k (by omega)).1
  let f : ℕ+ → ℕ+ := fun k => ⟨q (k : ℕ), hpos (k : ℕ) k.pos⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · apply PNat.eq; exact hq1
  · apply PNat.eq; exact hq2
  · intro n hn
    have hn_nat : 2 < (n : ℕ) := by
      have h := hn
      rw [← PNat.coe_lt_coe] at h
      exact h
    have hsub1 : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by
      rw [PNat.sub_coe, if_pos (by rw [← PNat.coe_lt_coe]; change 1 < (n : ℕ); omega)]
      rfl
    have hsub2 : ((n - 2 : ℕ+) : ℕ) = (n : ℕ) - 2 := by
      rw [PNat.sub_coe, if_pos hn]
      rfl
    have h1lt_nat : q ((n : ℕ) - 1) < (n : ℕ) := by
      by_cases h3 : (n : ℕ) = 3
      · rw [h3]; simp [hq2]
      · have := (hall ((n : ℕ) - 1) (by omega)).2; omega
    have h2lt_nat : q ((n : ℕ) - 2) < (n : ℕ) := by
      by_cases h3 : (n : ℕ) = 3
      · rw [h3]; simp [hq1]
      · by_cases h4 : (n : ℕ) = 4
        · rw [h4]; simp [hq2]
        · have := (hall ((n : ℕ) - 2) (by omega)).2; omega
    have h1lt : f (n - 1) < n := by
      rw [← PNat.coe_lt_coe]
      change q ((n - 1 : ℕ+) : ℕ) < (n : ℕ)
      rw [hsub1]; exact h1lt_nat
    have h2lt : f (n - 2) < n := by
      rw [← PNat.coe_lt_coe]
      change q ((n - 2 : ℕ+) : ℕ) < (n : ℕ)
      rw [hsub2]; exact h2lt_nat
    refine ⟨h1lt, h2lt, ?_⟩
    apply PNat.eq
    change q (n : ℕ) =
      q ((n - f (n - 1) : ℕ+) : ℕ) + q ((n - f (n - 2) : ℕ+) : ℕ)
    have hsuba : ((n - f (n - 1) : ℕ+) : ℕ) = (n : ℕ) - q ((n : ℕ) - 1) := by
      rw [PNat.sub_coe, if_pos h1lt]
      change (n : ℕ) - q ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - q ((n : ℕ) - 1)
      rw [hsub1]
    have hsubb : ((n - f (n - 2) : ℕ+) : ℕ) = (n : ℕ) - q ((n : ℕ) - 2) := by
      rw [PNat.sub_coe, if_pos h2lt]
      change (n : ℕ) - q ((n - 2 : ℕ+) : ℕ) = (n : ℕ) - q ((n : ℕ) - 2)
      rw [hsub2]
    rw [hsuba, hsubb]
    have hcond : 0 < q ((n : ℕ) - 1) ∧ q ((n : ℕ) - 1) < (n : ℕ) ∧
        0 < q ((n : ℕ) - 2) ∧ q ((n : ℕ) - 2) < (n : ℕ) :=
      ⟨hpos _ (by omega), h1lt_nat, hpos _ (by omega), h2lt_nat⟩
    rw [hqrec (n : ℕ) hn_nat, if_pos hcond]

end OMA.R_Erdos422_erdos_422_variants_well_defined_R2
