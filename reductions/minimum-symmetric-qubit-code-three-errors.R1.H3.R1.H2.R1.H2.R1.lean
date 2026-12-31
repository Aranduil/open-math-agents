import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H2_R1

-- Reduction minimum-symmetric-qubit-code-three-errors.R1.H3.R1.H2.R1.H2.R1
-- of step minimum-symmetric-qubit-code-three-errors.R1.H3.R1.H2.R1.H2 (n = 36 twin)
-- Adapted from Chucheng Xiang's MIT-licensed `pi-qec-t3-exact` (doi:10.5281/zenodo.25003938)

/-!
`n = 36` twin of `minimum-symmetric-qubit-code-three-errors.R1.H3.R1.H1.R1.H2.R1`.
Splits `H2 := ¬ DickeFeasible36` (37-dimensional Dicke infeasibility for `n = 36, t = 3`) into
three modular steps matching the merged `n = 33` (`#378299`) and `n = 34` (`#378300`) reductions,
adapted to the 4-copy `(2, 2)` pure-state SDP + 2-vs-2 PPT hierarchy required at `n = 35, 36`:

- `H1`: Dicke-weight normalization bridge (`U : Fin 2 → ℕ → ℂ` → orthonormal `v : Fin 2 → Fin 37 → ℂ`).
- `H2`: Pure 4-copy `(2, 2)` pure-state + 2-vs-2 PPT dual soundness (certificate-independent weak duality).
- `H3`: Existence of the exact 4-copy `(2, 2)` pure-state + 2-vs-2 PPT dual certificate for `n = 36, t = 3`
  (instantiated from `pi-qec-t3-exact`, `exact_rational_4copy_cert_n36_t3.json.gz`).
-/

namespace OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H2_R1_H2_R1

open OMA.S_minimum_symmetric_qubit_code_three_errors

/-- `H1`: Dicke-weight normalization from binomial-weighted `U : Fin 2 → ℕ → ℂ` to an
orthonormal pair `v : Fin 2 → Fin 37 → ℂ` satisfying weight-6 Knill–Laflamme conditions. -/
def H1 : Prop :=
  (∃ U : Fin 2 → ℕ → ℂ,
    (∀ a b : Fin 2,
      (∑ k ∈ Finset.range 37, ((36 : ℕ).choose k : ℂ) * (star (U a k) * U b k)) =
        if a = b then 1 else 0) ∧
    (∀ P : Fin 36 → Pauli, pauliWeight P ≤ 6 →
      ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd
          (fun x => U a (Finset.univ.filter (fun i : Fin 36 => x i = true)).card)
          (applyPauli P (fun x => U b (Finset.univ.filter (fun i : Fin 36 => x i = true)).card)) =
            if a = b then lam else 0)) →
  ∃ v : Fin 2 → Fin 37 → ℂ,
    (∀ a b : Fin 2, (∑ k : Fin 37, star (v a k) * v b k) = if a = b then 1 else 0) ∧
    (∀ P : Fin 36 → Pauli, pauliWeight P ≤ 6 →
      ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd
          (fun x =>
            let k := (Finset.univ.filter (fun i : Fin 36 => x i = true)).card
            v a ⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 36))⟩ / (Real.sqrt ((36 : ℕ).choose k : ℝ) : ℂ))
          (applyPauli P (fun x =>
            let k := (Finset.univ.filter (fun i : Fin 36 => x i = true)).card
            v b ⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 36))⟩ / (Real.sqrt ((36 : ℕ).choose k : ℝ) : ℂ))) =
            if a = b then lam else 0)

/-- `H2`: Pure 4-copy `(2, 2)` pure-state + 2-vs-2 PPT dual soundness (certificate-independent weak duality). -/
def H2 : Prop :=
  let φ : (Fin 2 → Fin 37 → ℂ) → Fin 2 → (Fin 36 → Bool) → ℂ := fun v a x =>
    let k := (Finset.univ.filter (fun i : Fin 36 => x i = true)).card
    v a ⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 36))⟩ / (Real.sqrt ((36 : ℕ).choose k : ℝ) : ℂ)
  (∃ (y0 : ℚ) (S Q : (Fin 37 × Fin 37 × Fin 37 × Fin 37) → (Fin 37 × Fin 37 × Fin 37 × Fin 37) → ℂ),
    y0 < 0 ∧
    (∀ x : (Fin 37 × Fin 37 × Fin 37 × Fin 37) → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * S i j * x j).re) ∧
    (∀ x : (Fin 37 × Fin 37 × Fin 37 × Fin 37) → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * Q i j * x j).re) ∧
    (∀ v : Fin 2 → Fin 37 → ℂ,
      (∀ a b : Fin 2, (∑ k : Fin 37, star (v a k) * v b k) = if a = b then 1 else 0) →
      (∀ P : Fin 36 → Pauli, pauliWeight P ≤ 6 → ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd (φ v a) (applyPauli P (φ v b)) = if a = b then lam else 0) →
      let Φ : Fin 37 × Fin 37 → ℂ := fun p => v 0 p.1 * v 1 p.2 - v 1 p.1 * v 0 p.2
      let ρ : (Fin 37 × Fin 37) → (Fin 37 × Fin 37) → ℂ := fun p q => Φ p * star (Φ q)
      (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37, ∑ j : Fin 37 × Fin 37 × Fin 37 × Fin 37,
        (S i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (j.2.2.1, j.2.2.2) (i.2.2.1, i.2.2.2)) +
         Q i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (j.2.2.1, j.2.2.2))).re) ≤
        (y0 : ℝ) * (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37,
          (ρ (i.1, i.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (i.2.2.1, i.2.2.2)).re))) →
  ¬ ∃ v : Fin 2 → Fin 37 → ℂ,
      (∀ a b : Fin 2, (∑ k : Fin 37, star (v a k) * v b k) = if a = b then 1 else 0) ∧
      (∀ P : Fin 36 → Pauli, pauliWeight P ≤ 6 → ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd (φ v a) (applyPauli P (φ v b)) = if a = b then lam else 0)

/-- `H3`: Existence of the exact 4-copy `(2, 2)` pure-state + 2-vs-2 PPT dual certificate for `n = 36, t = 3`. -/
def H3 : Prop :=
  ∃ (y0 : ℚ) (S Q : (Fin 37 × Fin 37 × Fin 37 × Fin 37) → (Fin 37 × Fin 37 × Fin 37 × Fin 37) → ℂ),
    y0 < 0 ∧
    (∀ x : (Fin 37 × Fin 37 × Fin 37 × Fin 37) → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * S i j * x j).re) ∧
    (∀ x : (Fin 37 × Fin 37 × Fin 37 × Fin 37) → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * Q i j * x j).re) ∧
    (∀ v : Fin 2 → Fin 37 → ℂ,
      (∀ a b : Fin 2, (∑ k : Fin 37, star (v a k) * v b k) = if a = b then 1 else 0) →
      (∀ P : Fin 36 → Pauli, pauliWeight P ≤ 6 → ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd
          (fun x => let k := (Finset.univ.filter (fun i : Fin 36 => x i = true)).card; v a ⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 36))⟩ / (Real.sqrt ((36 : ℕ).choose k : ℝ) : ℂ))
          (applyPauli P (fun x => let k := (Finset.univ.filter (fun i : Fin 36 => x i = true)).card; v b ⟨k, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 36))⟩ / (Real.sqrt ((36 : ℕ).choose k : ℝ) : ℂ))) =
          if a = b then lam else 0) →
      let Φ : Fin 37 × Fin 37 → ℂ := fun p => v 0 p.1 * v 1 p.2 - v 1 p.1 * v 0 p.2
      let ρ : (Fin 37 × Fin 37) → (Fin 37 × Fin 37) → ℂ := fun p q => Φ p * star (Φ q)
      (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37, ∑ j : Fin 37 × Fin 37 × Fin 37 × Fin 37,
        (S i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (j.2.2.1, j.2.2.2) (i.2.2.1, i.2.2.2)) +
         Q i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (j.2.2.1, j.2.2.2))).re) ≤
        (y0 : ℝ) * (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37,
          (ρ (i.1, i.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (i.2.2.1, i.2.2.2)).re))

theorem main : H1 → H2 → H3 → OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 hU
  exact h2 h3 (h1 hU)

end OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H2_R1_H2_R1
