import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1
/- 用上单位三角群的 Poincaré 不等式分解收缩情形。
改自 anthropics/formal-math 的 vp-vnp/Paper/Groups.lean。
Copyright 2026 Anthropic, PBC. Apache-2.0. -/
namespace OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1
open Finset MvPolynomial OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1
open scoped Classical

def H1 : Prop := ∀ (F : Type) [Field F], ((∃ (μ : ℕ) (s : ℝ), 2 ≤ μ ∧ 1 ≤ s ∧ s ^ 2 < μ ∧
    let A := Matrix (Fin μ) (Fin μ) (ZMod 2)
    ∀ w : A → A → ℝ, (∀ (n : ℕ) (f : Fin n → A), (fun i j => w (f i) (f j)) ∈ (price_sets F).choose n) →
      let R := fun r => univ.filter (fun W : A => W.rank = r)
      let D := fun r => √((∑ a : A, ∑ W ∈ R r, w a (a + W) ^ 2) / ((Fintype.card A : ℝ) * (R r).card))
      D μ ≤ s * D 1) ∧ (∀ (V : Type) (w : V → V → ℝ),
    (∀ (n : ℕ) (f : Fin n → V), (fun i j => w (f i) (f j)) ∈ (price_sets F).choose n) →
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (f : V → Y),
      (∀ x v : Y, ∃ m : Y, ∀ z : Y, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z v ^ 2) / 2 - dist x v ^ 2 / 4) ∧
      (∀ (n : ℕ) (g : Fin n → Y), (fun i j => dist (g i) (g j)) ∈ (price_sets F).choose n) ∧
      ∀ a b, dist (f a) (f b) = w a b)) →
  ∃ u : ℕ, 2 ≤ u ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, 2 ≤ l →
    let h := l * u
    let V := {a : Matrix.SpecialLinearGroup (Fin h) (ZMod 2) // ∀ i j, (j < i → a.1 i j = 0) ∧ a.1 i i = 1}
    ∀ [Fintype V] (x : Fin (h - 1) → V → V),
      (∀ j k, (x j k).1.1 = Matrix.transvection (⟨j.1, by omega⟩ : Fin h) ⟨j.1+1, by omega⟩ 1 * k.1.1) →
      ∀ w : V → V → ℝ, (∀ (n : ℕ) (f : Fin n → V), (fun i j => w (f i) (f j)) ∈ (price_sets F).choose n) →
        (∑ p, ∑ k, w p k ^ 2) / (Fintype.card V : ℝ) ^ 2 ≤
          C * ∑ j, (∑ k, w k (x j k) ^ 2) / (Fintype.card V : ℝ)

def H2 : Prop := ∀ (F : Type) [Field F], (∃ u : ℕ, 2 ≤ u ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, 2 ≤ l →
    let h := l * u
    let V := {a : Matrix.SpecialLinearGroup (Fin h) (ZMod 2) // ∀ i j, (j < i → a.1 i j = 0) ∧ a.1 i i = 1}
    ∀ [Fintype V] (x : Fin (h - 1) → V → V),
      (∀ j k, (x j k).1.1 = Matrix.transvection (⟨j.1, by omega⟩ : Fin h) ⟨j.1+1, by omega⟩ 1 * k.1.1) →
      ∀ w : V → V → ℝ, (∀ (n : ℕ) (f : Fin n → V), (fun i j => w (f i) (f j)) ∈ (price_sets F).choose n) →
        (∑ p, ∑ k, w p k ^ 2) / (Fintype.card V : ℝ) ^ 2 ≤
          C * ∑ j, (∑ k, w k (x j k) ^ 2) / (Fintype.card V : ℝ)) →
  ∀ G : ∀ n, MvPolynomial (Fin n × Fin n) F,
  (∀ {ι N V B : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (v : N → V) (w : N → B), Function.Surjective v → Function.Surjective w →
    ∀ (W : N → Bool → Bool → MvPolynomial ι F) (o : B → Option ι),
    (∀ i x y, W i x y ∈ ((match o (w i) with
      | none => Submodule.span F {1}
      | some j => Submodule.span F {X j, 1}) : Submodule F (MvPolynomial ι F))) →
    ∀ n : ℕ, 40 * Fintype.card N ≤ n →
    ∃ M : Fin n × Fin n → MvPolynomial ι F, (∀ q, (∃ b, M q = C b) ∨ ∃ (i : ι) (a b : F), M q = C a * X i + C b) ∧
      aeval M (G n) = ∑ x : V → Bool, ∑ r : B → Bool, ∏ i, W i (x (v i)) (r (w i))) →
  ∀ d : ℕ, ∃ N, ∀ n ≥ N, ∀ t ≤ n ^ d,
  ¬ ∃ l : ℕ → MvPolynomial (Fin n × Fin n) F,
    (∀ k < t, (∃ i, l k = X i) ∨ (∃ a, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < t, l k = G n

theorem main : H1 → H2 → OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1.H3 := by
  intro project applyBound F _ h
  exact applyBound F (project F h)

end OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1
