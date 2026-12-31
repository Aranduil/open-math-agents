import OMAReductions.R_arxiv_2504_16205_R2
import Mathlib

/-!
# Proof of H1 for arxiv-2504.16205 (R2): prime-order bicirculants with cross-valence `s ≥ 2`

Credit: @bigdegenenergy

Every connected `d`-regular (`2 ≤ d`) bicirculant on `ZMod m × Fin 2` of prime orbit size `m`
with at least two distinct cross-orbit neighbors `(c₁, 1)` and `(c₂, 1)` of `(0, 0)` admits a
Hamiltonian cycle.

The translates of the two spokes form a spanning `2`-regular subgraph `H` of `G`. It is connected:
two steps in `H` lead from `(x, 0)` to `(x + δ, 0)` with `δ = c₁ - c₂ ≠ 0`, and `δ` generates
`ZMod m` since `m` is prime. So the Hamiltonian cycle of `H` is one of `G`.
-/

theorem OMA.solution : OMA.R_arxiv_2504_16205_R2.H1 := by
  intro m _ G d hp hinv _ _ _ ⟨c₁, c₂, hne, hc₁, hc₂⟩
  have := Fact.mk hp
  let f : ZMod m → ZMod m × Fin 2 → ZMod m × Fin 2 :=
    fun c a => (if a.2 = 0 then a.1 + c else a.1 - c, 1 - a.2)
  have hf : ∀ c a, f c (f c a) = a := fun c ⟨x, i⟩ => by fin_cases i <;> simp [f]
  let H : SimpleGraph (ZMod m × Fin 2) :=
    { Adj := fun a b => b = f c₁ a ∨ b = f c₂ a
      symm := ⟨fun a b h => by rcases h with rfl | rfl <;> simp [hf]⟩
      loopless := ⟨fun ⟨x, i⟩ h => by fin_cases i <;> simp [f, Prod.ext_iff] at h⟩ }
  have hG : ∀ c, G.Adj (0, 0) (c, 1) → ∀ a, G.Adj a (f c a) := fun c hc ⟨x, i⟩ => by
    fin_cases i
    · simpa [f, add_comm] using OMA.R_arxiv_2504_16205_R2.adj_shift hinv x _ _ hc
    · simpa [f] using (OMA.R_arxiv_2504_16205_R2.adj_shift hinv (x - c) _ _ hc).symm
  have hle : H ≤ G := by
    rintro a b (rfl | rfl)
    exacts [hG _ hc₁ a, hG _ hc₂ a]
  have h0 : ∀ k : ℕ, H.Reachable (0, 0) (k * (c₁ - c₂), 0) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : H.Adj (k * (c₁ - c₂), 0) (k * (c₁ - c₂) + c₁, 1) := .inl (by simp [f])
      have h2 : H.Adj (k * (c₁ - c₂) + c₁, 1) ((k + 1 : ℕ) * (c₁ - c₂), 0) :=
        .inr (by simp [f]; ring)
      exact ih.trans (h1.reachable.trans h2.reachable)
  have h3 : ∀ y : ZMod m, H.Reachable (0, 0) (y, 0) := fun y => by
    simpa [sub_ne_zero.2 hne] using h0 (y / (c₁ - c₂)).val
  obtain ⟨a, p, h⟩ := OMA.R_arxiv_2504_16205_R2.two_regular_connected_hamiltonian H
    (fun v => Set.ncard_pair (show f c₁ v ≠ f c₂ v by
      obtain ⟨x, i⟩ := v; fin_cases i <;> simp [f, hne]))
    ((SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨(0, 0), fun ⟨x, i⟩ => by
      fin_cases i
      · exact h3 x
      · exact (h3 (x - c₁)).trans
          (show H.Adj (x - c₁, 0) (x, 1) from .inl (by simp [f])).reachable⟩)
  exact ⟨a, p.map (.ofLE hle), h.map Function.bijective_id⟩
