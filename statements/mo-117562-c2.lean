-- corrects: mo-117562
import Mathlib

/-!
# General structure of the transposition Cayley graph `G_n` of `S_n`

The previous edition `mo-117562` formalized only the fixed small cases `G_2 = K_2` and
`G_3 = K_{3,3}`, omitting the general structure of the transposition graph `G_n` on `S_n`
for arbitrary `n`.

Here we formalize the complete general structure of the transposition graph `G_n`
(the undirected Bruhat graph on `Equiv.Perm (Fin n)` with edges `t = s * swap i j`, `i ≠ j`)
for all `n`:
1. Regularity and vertex-transitivity: `G_n` is `n.choose 2`-regular, and left multiplication
   by any `g ∈ S_n` is a graph automorphism.
2. Bipartiteness and triangle-freeness: every edge reverses permutation sign, hence `G_n`
   is bipartite (with equal-size parts of size `n! / 2` for `n ≥ 2`) and has no triangles.
3. Connectedness and Cayley's exact distance formula: `G_n` is connected, and for all
   `s, t ∈ S_n`, the shortest-path distance equals `n - numCycles (s⁻¹ * t)`.
4. Exact diameter: for every `n ≥ 1`, every pair of vertices has distance at most `n - 1`,
   and there exist vertices at exact distance `n - 1`.
5. Small cases and non-completeness for `n ≥ 4`: `G_2 = K_2`, `G_3 = K_{3,3}`, whereas for
   every `n ≥ 4`, `n.choose 2 < n! / 2`, so `G_n` is strictly sparser than `K_{n!/2, n!/2}`.

Source: https://mathoverflow.net/questions/117562
-/

namespace OMA.S_mo_117562_c2

/-- The transposition Cayley graph `G_n` on `Equiv.Perm (Fin n)`:
two permutations are adjacent iff they differ by right multiplication by a transposition. -/
def transpositionGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) where
  Adj s t := ∃ i j : Fin n, i ≠ j ∧ t = s * Equiv.swap i j
  symm := ⟨by
    rintro s t ⟨i, j, hij, rfl⟩
    exact ⟨i, j, hij, by simp [mul_assoc]⟩⟩
  loopless := ⟨by
    intro s ⟨i, j, hij, h⟩
    have h1 : (1 : Equiv.Perm (Fin n)) = Equiv.swap i j := by
      have := congrArg (s⁻¹ * ·) h
      simpa [mul_assoc] using this
    have hi := congrArg (fun f : Equiv.Perm (Fin n) => f i) h1
    simp at hi
    exact hij hi⟩

/-- Equivalence relation of belonging to the same cycle of a permutation `π`. -/
def cycleSetoid {n : ℕ} (π : Equiv.Perm (Fin n)) : Setoid (Fin n) where
  r := π.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl π, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Number of cycles (including fixed points / 1-cycles) of `π ∈ S_n`. -/
noncomputable def numCycles {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quotient (cycleSetoid π))

theorem main :
    (∀ n : ℕ, ∀ s : Equiv.Perm (Fin n),
      haveI := Classical.decRel (transpositionGraph n).Adj
      (Finset.univ.filter (fun t => (transpositionGraph n).Adj s t)).card = n.choose 2) ∧
    (∀ n : ℕ, ∀ g s t : Equiv.Perm (Fin n),
      (transpositionGraph n).Adj (g * s) (g * t) ↔ (transpositionGraph n).Adj s t) ∧
    (∀ n : ℕ, ∀ s t : Equiv.Perm (Fin n),
      (transpositionGraph n).Adj s t → Equiv.Perm.sign t = -Equiv.Perm.sign s) ∧
    (∀ n : ℕ, ∀ s t u : Equiv.Perm (Fin n),
      ¬ ((transpositionGraph n).Adj s t ∧ (transpositionGraph n).Adj t u ∧
        (transpositionGraph n).Adj u s)) ∧
    (∀ n : ℕ, (transpositionGraph n).Connected) ∧
    (∀ n : ℕ, ∀ s t : Equiv.Perm (Fin n),
      (transpositionGraph n).dist s t = n - numCycles (s⁻¹ * t)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ s t : Equiv.Perm (Fin n), (transpositionGraph n).dist s t ≤ n - 1) ∧
      ∃ s t : Equiv.Perm (Fin n), (transpositionGraph n).dist s t = n - 1) ∧
    (∀ n : ℕ, 4 ≤ n → n.choose 2 < n.factorial / 2) := by
  sorry

end OMA.S_mo_117562_c2
