import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
Sub-reduction of canonical rooted-tree Wirtinger realization into four steps, closing three of the
four steps in this run:
1. Step one (proved): Euler-tour tree-to-linear-chain Wirtinger group retraction, eliminating
   all tree branching (p : Fin n -> Fin (n + 1)) of arbitrary vertex degree by retracting onto an
   unbranched linear chain presentation on edges (j.castSucc, j.succ).
2. Step two (proved): general cylindrical latitude-profile smooth embedding theorem on S2,
   proving IsSmoothEmbedding (global injectivity via 2D Cauchy-Schwarz circle separation,
   ContMDiff smoothness, and mfderiv injectivity on S2) from 1-variable smooth profile functions,
   eliminating all manifold differential geometry.
3. Step three (proved): closed-form smooth zero-y ribbon profile construction built from
   Real.smoothTransition bumps with pole desingularization, proving ContDiff smoothness, positive
   radius, non-vanishing velocity, and global 4D circle separation / nested ribbon crossing bounds
   for every linear chain (M, c). Together with step two, this unconditionally constructs the
   smooth ribbon 2-sphere embedding e : S2 -> E4 and proves IsSmoothEmbedding e.
4. Step four (sole open step): strictly easier than the parent target because arbitrary branching
   trees, manifold differential geometry, and constructing and proving IsSmoothEmbedding e are all
   closed; step four only asks for the fundamental-group retraction (x0, f, rho) of the complement
   of the fixed, concrete, axis-aligned surface e (with y identically zero and flat perpendicular
   crossings).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ (n : ℕ) (p : Fin n → Fin (n + 1)) (c : Fin n → Fin (n + 1) × Bool),
    2 ≤ n →
    (∀ i, p i ≤ i.castSucc) →
    (∀ i, (c i).1 ≠ p i ∧ (c i).1 ≠ i.succ) →
    let R := Set.range (fun i : Fin n =>
      FreeGroup.of (p i) * FreeGroup.mk [c i] * (FreeGroup.mk [c i] * FreeGroup.of i.succ)⁻¹)
    ∃ (M : ℕ) (c' : Fin M → Fin (M + 1) × Bool),
      4 ≤ M ∧
      (∀ j : Fin M, (c' j).1 ≠ j.castSucc ∧ (c' j).1 ≠ j.succ) ∧
      let R_lin := Set.range (fun j : Fin M =>
        FreeGroup.of j.castSucc * FreeGroup.mk [c' j] *
          (FreeGroup.mk [c' j] * FreeGroup.of j.succ)⁻¹)
      ∃ (φ : PresentedGroup R →* PresentedGroup R_lin)
        (ψ : PresentedGroup R_lin →* PresentedGroup R),
        Function.LeftInverse ψ φ

def H2 : Prop :=
  ∀ (x y z w R : ℝ → ℝ),
    (ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ z ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ R ∧
     (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < R t) ∧
     (∀ t ∈ Set.Icc (-1 : ℝ) 1, deriv z t ≠ 0 ∨ deriv w t ≠ 0) ∧
     (∀ t₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ t₂ ∈ Set.Icc (-1 : ℝ) 1,
       t₁ < t₂ → z t₁ = z t₂ → w t₁ = w t₂ →
         let ρ₁ := R t₁ * Real.sqrt (1 - t₁ ^ 2)
         let ρ₂ := R t₂ * Real.sqrt (1 - t₂ ^ 2)
         (ρ₁ + ρ₂) ^ 2 < (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 ∨
         (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 < (ρ₁ - ρ₂) ^ 2)) →
    IsSmoothEmbedding (fun q : S2 =>
      WithLp.toLp 2 ![x (q.val 2) + R (q.val 2) * q.val 0,
        y (q.val 2) + R (q.val 2) * q.val 1, z (q.val 2), w (q.val 2)])

def H3 : Prop :=
  ∀ (M : ℕ) (c : Fin M → Fin (M + 1) × Bool),
    4 ≤ M →
    (∀ j : Fin M, (c j).1 ≠ j.castSucc ∧ (c j).1 ≠ j.succ) →
    let b (a₁ a₂ a₃ a₄ t : ℝ) : ℝ :=
      Real.smoothTransition ((t - a₁) / (a₂ - a₁)) * Real.smoothTransition ((a₄ - t) / (a₄ - a₃))
    let S : ℝ := 20 * (M : ℝ) + 6
    let h : ℝ := 4 * ((M : ℝ) + 2)
    let s (u : ℝ) : ℝ := (S / 2) * (u + 1)
    let tj (j : Fin M) (u : ℝ) : ℝ := s u - (20 * (j.val : ℝ) + 2)
    let x (u : ℝ) : ℝ := ∑ j : Fin M,
      (8 * ((j.val : ℝ) + 1) * (b 2 (7/2) (17/2) (46/5) (tj j u) + b (54/5) (23/2) (33/2) 18 (tj j u)) +
       2 * b (18/5) (39/10) (33/5) (71/10) (tj j u) + 2 * b (129/10) (67/5) (161/10) (82/5) (tj j u))
    let y (_ : ℝ) : ℝ := 0
    let z (u : ℝ) : ℝ := h * s u + ∑ j : Fin M,
      ((h * (20 * (((c j).1.val : ℕ) : ℝ) + 2) + 4 * ((j.val : ℝ) + 1)) - h * s u) *
        b (73/10) (41/5) (59/5) (127/10) (tj j u)
    let w (u : ℝ) : ℝ := ∑ j : Fin M,
      (10 * (if (c j).2 then (1 : ℝ) else -1)) * (tj j u - 10) * b 4 (13/2) (27/2) 16 (tj j u)
    let R (u : ℝ) : ℝ := (1 - ∑ j : Fin M, (9 / 10 : ℝ) * b 2 (7/2) (33/2) 18 (tj j u)) *
      (1 + (1 / Real.sqrt (1 - u ^ 2) - 1) * b (1/2) (3/2) (S - 3/2) (S - 1/2) (s u))
    ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ z ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ R ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < R t) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, deriv z t ≠ 0 ∨ deriv w t ≠ 0) ∧
    (∀ t₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ t₂ ∈ Set.Icc (-1 : ℝ) 1,
      t₁ < t₂ → z t₁ = z t₂ → w t₁ = w t₂ →
        let ρ₁ := R t₁ * Real.sqrt (1 - t₁ ^ 2)
        let ρ₂ := R t₂ * Real.sqrt (1 - t₂ ^ 2)
        (ρ₁ + ρ₂) ^ 2 < (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 ∨
        (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 < (ρ₁ - ρ₂) ^ 2)

def H4 : Prop :=
  ∀ (M : ℕ) (c : Fin M → Fin (M + 1) × Bool),
    4 ≤ M →
    (∀ j : Fin M, (c j).1 ≠ j.castSucc ∧ (c j).1 ≠ j.succ) →
    let b (a₁ a₂ a₃ a₄ t : ℝ) : ℝ :=
      Real.smoothTransition ((t - a₁) / (a₂ - a₁)) * Real.smoothTransition ((a₄ - t) / (a₄ - a₃))
    let S : ℝ := 20 * (M : ℝ) + 6
    let h : ℝ := 4 * ((M : ℝ) + 2)
    let s (u : ℝ) : ℝ := (S / 2) * (u + 1)
    let tj (j : Fin M) (u : ℝ) : ℝ := s u - (20 * (j.val : ℝ) + 2)
    let x (u : ℝ) : ℝ := ∑ j : Fin M,
      (8 * ((j.val : ℝ) + 1) * (b 2 (7/2) (17/2) (46/5) (tj j u) + b (54/5) (23/2) (33/2) 18 (tj j u)) +
       2 * b (18/5) (39/10) (33/5) (71/10) (tj j u) + 2 * b (129/10) (67/5) (161/10) (82/5) (tj j u))
    let y (_ : ℝ) : ℝ := 0
    let z (u : ℝ) : ℝ := h * s u + ∑ j : Fin M,
      ((h * (20 * (((c j).1.val : ℕ) : ℝ) + 2) + 4 * ((j.val : ℝ) + 1)) - h * s u) *
        b (73/10) (41/5) (59/5) (127/10) (tj j u)
    let w (u : ℝ) : ℝ := ∑ j : Fin M,
      (10 * (if (c j).2 then (1 : ℝ) else -1)) * (tj j u - 10) * b 4 (13/2) (27/2) 16 (tj j u)
    let R (u : ℝ) : ℝ := (1 - ∑ j : Fin M, (9 / 10 : ℝ) * b 2 (7/2) (33/2) 18 (tj j u)) *
      (1 + (1 / Real.sqrt (1 - u ^ 2) - 1) * b (1/2) (3/2) (S - 3/2) (S - 1/2) (s u))
    let R_lin := Set.range (fun j : Fin M =>
      FreeGroup.of j.castSucc * FreeGroup.mk [c j] * (FreeGroup.mk [c j] * FreeGroup.of j.succ)⁻¹)
    let e : S2 → E4 := fun q =>
      WithLp.toLp 2 ![x (q.val 2) + R (q.val 2) * q.val 0,
        y (q.val 2) + R (q.val 2) * q.val 1, z (q.val 2), w (q.val 2)]
    ∃ (x₀ : ↥(Set.range e)ᶜ)
      (f : PresentedGroup R_lin →* FundamentalGroup (↥(Set.range e)ᶜ) x₀)
      (ρ : FundamentalGroup (↥(Set.range e)ᶜ) x₀ →* PresentedGroup R_lin),
      Function.LeftInverse ρ f

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n p c hn hp hc
  obtain ⟨M, c', hM, hc', φ, ψ, hψφ⟩ := h1 n p c hn hp hc
  have hvalid := h3 M c' hM hc'
  have he := h2 _ _ _ _ _ hvalid
  obtain ⟨x₀, f_lin, ρ_lin, hleft_lin⟩ := h4 M c' hM hc'
  refine ⟨_, x₀, he, f_lin.comp φ, ψ.comp ρ_lin, ?_⟩
  intro g
  change ψ (ρ_lin (f_lin (φ g))) = g
  rw [hleft_lin (φ g), hψφ g]

end OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2
