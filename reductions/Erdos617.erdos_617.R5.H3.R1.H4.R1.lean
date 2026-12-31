import OMAReductions.R_Erdos617_erdos_617_R5_H3_R1

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H3_R1_H4_R1

def H1 : Prop :=
  ∀ (δ : ℝ), 0.02222 ≤ δ → δ ≤ 0.02858 → ∀ (b : ℕ), 0 < b →
    ∀ {U : Type} [Fintype U] (adj : U → U → Prop) [DecidableRel adj] (Y : Finset U) (v t : U → ℝ),
      (∀ x, adj x x) → (∀ x y, adj x y → adj y x) →
      (∀ i ∈ Y, 0 < v i) → (∀ i ∈ Y, 1 ≤ t i) →
      (∀ I ⊆ Y, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬adj x y) → I.card ≤ b) →
      (∀ f : U → ℝ, (∀ i ∈ Y, 0 ≤ f i) →
        (∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if adj i j then 1 else 0) ≤
          (1 - δ) * (∑ i ∈ Y, (f i) ^ 2 / v i) + δ * (∑ i ∈ Y, t i * f i) ^ 2) →
      (∀ f : U → ℝ, (∀ i ∈ Y, 0 ≤ f i) → (∀ i ∈ Y, f i ≤ v i) →
        (∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if adj i j then 1 else 0) ≤
          (∑ i ∈ Y, t i * f i) ^ 2 - 2 * (1 - δ) * ((∑ i ∈ Y, t i * f i) - 1)) →
      (∀ i ∈ Y, t i = 1 ∨ 2 ≤ t i) →
      let m := ∑ i ∈ Y, v i
      let T := ∑ i ∈ Y, v i * (t i - 1)
      let S := ∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if adj i j then 1 else 0
      let A := S - 2 * m + (b : ℝ)
      let E := S - m
      A + 1.57 * T ≤ 1.004 → E + 1.57 * T ≤ 1.004 →
      m - (b : ℝ) ≤ 2.08 * δ ∧
        m - (b : ℝ) ≤ δ * (E * (1.062 + (0.564 + 5.8 * δ) * E) + T * (2 + 1.04 * δ + 1.7 * E + T))

def H2 : Prop :=
  (∀ (δ : ℝ), 0.02222 ≤ δ → δ ≤ 0.02858 → ∀ (b : ℕ), 0 < b →
    ∀ {U : Type} [Fintype U] (adj : U → U → Prop) [DecidableRel adj] (Y : Finset U) (v t : U → ℝ),
      (∀ x, adj x x) → (∀ x y, adj x y → adj y x) →
      (∀ i ∈ Y, 0 < v i) → (∀ i ∈ Y, 1 ≤ t i) →
      (∀ I ⊆ Y, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬adj x y) → I.card ≤ b) →
      (∀ f : U → ℝ, (∀ i ∈ Y, 0 ≤ f i) →
        (∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if adj i j then 1 else 0) ≤
          (1 - δ) * (∑ i ∈ Y, (f i) ^ 2 / v i) + δ * (∑ i ∈ Y, t i * f i) ^ 2) →
      (∀ f : U → ℝ, (∀ i ∈ Y, 0 ≤ f i) → (∀ i ∈ Y, f i ≤ v i) →
        (∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if adj i j then 1 else 0) ≤
          (∑ i ∈ Y, t i * f i) ^ 2 - 2 * (1 - δ) * ((∑ i ∈ Y, t i * f i) - 1)) →
      (∀ i ∈ Y, t i = 1 ∨ 2 ≤ t i) →
      let m := ∑ i ∈ Y, v i
      let T := ∑ i ∈ Y, v i * (t i - 1)
      let S := ∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if adj i j then 1 else 0
      let A := S - 2 * m + (b : ℝ)
      let E := S - m
      A + 1.57 * T ≤ 1.004 → E + 1.57 * T ≤ 1.004 →
      m - (b : ℝ) ≤ 2.08 * δ ∧
        m - (b : ℝ) ≤ δ * (E * (1.062 + (0.564 + 5.8 * δ) * E) + T * (2 + 1.04 * δ + 1.7 * E + T))) →
  ∀ (r : ℕ), 35 ≤ r → r < 46 → ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = r ^ 2 + 1 → ∀ coloring : Sym2 V → Fin r,
      ∃ (S : Finset V) (k : Fin r),
        S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R5_H3_R1.H4 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos617_erdos_617_R5_H3_R1_H4_R1
