import OMAReductions.R_Erdos86_erdos_86_R1_H2_R3_H1_R1

-- Reduction Erdos86.erdos_86.R1.H2.R3.H1.R1.H2.R1 of step Erdos86.erdos_86.R1.H2.R3.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos86_erdos_86_R1_H2_R3_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos86_erdos_86_R1_H2_R3_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ 4 ≤ k ∧ k ≤ 8 ∧
  let F := (Fin k → ZMod 2) → Fin k → Prop
  let u (i : Fin k) : Fin k → ZMod 2 := Pi.single i (1 : ZMod 2)
  let edge (i : Fin k) := fun f : F => if f 0 i then (1 : ℝ) else 0
  let perm (σ : Equiv.Perm (Fin k)) (f : F) : F := fun x i => f (x ∘ σ.symm) (σ i)
  ∀ L : (F → ℝ) →ₗ[ℝ] ℝ, 0 < L 1 →
    (∀ g : F → ℝ, (∀ f : F, (∀ x i, f x i ↔ f (x + u i) i) → 0 ≤ g f) → 0 ≤ L g) →
    (∀ (g : F → ℝ) (y : Fin k → ZMod 2), L (fun f => g (fun x i => f (x+y) i)) = L g) →
    (∀ (g : F → ℝ) (σ : Equiv.Perm (Fin k)), L (g ∘ perm σ) = L g) →
    (∀ i j : Fin k, i ≠ j → 2000000 * L (fun f =>
      if f 0 i ∧ f 0 j ∧ f (u i) j ∧ f (u j) i then 1 else 0) ≤ L (edge j)) →
    (∀ (s : Set (Fin k)) (σ : Equiv.Perm (Fin k)), Function.Involutive σ →
      (∀ i ∈ s, σ i ∈ s → σ i = i) →
      ∀ g : F → ℝ, (∀ f h : F, (∀ x, (∀ j ∉ s, x j = 0) → ∀ i ∈ s, f x i ↔ h x i) →
        g f = g h) → 0 ≤ L (fun f => g f * g (perm σ f))) →
    ∀ i, L (edge i) < 592594 / 1000000 * L 1

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ 4 ≤ k ∧ k ≤ 8 ∧
  let F := (Fin k → ZMod 2) → Fin k → Prop
  let u (i : Fin k) : Fin k → ZMod 2 := Pi.single i (1 : ZMod 2)
  let edge (i : Fin k) := fun f : F => if f 0 i then (1 : ℝ) else 0
  let perm (σ : Equiv.Perm (Fin k)) (f : F) : F := fun x i => f (x ∘ σ.symm) (σ i)
  ∀ L : (F → ℝ) →ₗ[ℝ] ℝ, 0 < L 1 →
    (∀ g : F → ℝ, (∀ f : F, (∀ x i, f x i ↔ f (x + u i) i) → 0 ≤ g f) → 0 ≤ L g) →
    (∀ (g : F → ℝ) (y : Fin k → ZMod 2), L (fun f => g (fun x i => f (x+y) i)) = L g) →
    (∀ (g : F → ℝ) (σ : Equiv.Perm (Fin k)), L (g ∘ perm σ) = L g) →
    (∀ i j : Fin k, i ≠ j → 2000000 * L (fun f =>
      if f 0 i ∧ f 0 j ∧ f (u i) j ∧ f (u j) i then 1 else 0) ≤ L (edge j)) →
    (∀ (s : Set (Fin k)) (σ : Equiv.Perm (Fin k)), Function.Involutive σ →
      (∀ i ∈ s, σ i ∈ s → σ i = i) →
      ∀ g : F → ℝ, (∀ f h : F, (∀ x, (∀ j ∉ s, x j = 0) → ∀ i ∈ s, f x i ↔ h x i) →
        g f = g h) → 0 ≤ L (fun f => g f * g (perm σ f))) →
    ∀ i, L (edge i) < 592594 / 1000000 * L 1

theorem main : H1 → H2 →
    OMA.R_Erdos86_erdos_86_R1_H2_R3_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_Erdos86_erdos_86_R1_H2_R3_H1_R1_H2_R1
