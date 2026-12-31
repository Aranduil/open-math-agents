import OMAStatements.S_opg_universal_highly_arc_transitive_digraphs

/-!
An elementary finite witness for the exact written statement: the bidirected
triangle. The extra nonbacktracking condition in IsSArc makes every arc
determined by its first two vertices.

Scope: this does not formalize the intended infinite digraph construction.
The directed-arc definition in DeVos, Mohar and Samal, Highly arc-transitive
digraphs—structure and counterexamples, arXiv:1110.2945v2, Section1, has no
nonbacktracking restriction (non-refereed arXiv version,
https://doi.org/10.48550/arXiv.1110.2945).

Credit: @lzvxck, statement PR7084. Problem source: Cameron, Praeger and
Wormald, Universal highly arc transitive digraphs, Open Problem Garden
(2007, non-refereed),
https://www.openproblemgarden.org/op/universal_highly_arc_transitive_digraphs .
Adapted from the upstream proof by @MattGaiser with improvements by @synrize.
-/

namespace OMA.UniversalHAT

open OMA.S_opg_universal_highly_arc_transitive_digraphs

def triangle : Digraph (Fin 3) := ⟨fun a b => a ≠ b⟩

instance : DecidableRel triangle.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b))

lemma third_unique : ∀ a b c d : Fin 3,
    a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c = d := by decide +kernel

lemma ordered_pairs : ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
    ∃ σ : Fin 3 ≃ Fin 3, σ a = c ∧ σ b = d := by decide +kernel

lemma high : IsHighlyArcTransitive triangle := by
  intro s x y hx hy
  cases s with
  | zero =>
    let σ := Equiv.swap (x 0) (y 0)
    refine ⟨σ, fun _ _ => σ.injective.ne_iff, ?_⟩
    intro i
    rw [Fin.eq_zero i]
    exact Equiv.swap_apply_left _ _
  | succ t =>
    obtain ⟨σ, h0, h1⟩ := ordered_pairs (x 0) (x 1) (y 0) (y 1)
      (hx.1 0) (hy.1 0)
    refine ⟨σ, fun _ _ => σ.injective.ne_iff, ?_⟩
    have maps (i : ℕ) : ∀ hi : i < t + 2, σ (x ⟨i, hi⟩) = y ⟨i, hi⟩ := by
      induction i using Nat.twoStepInduction with
      | zero => intro hi; exact h0
      | one => intro hi; exact h1
      | more i ih0 ih1 =>
        intro hi
        refine third_unique (y ⟨i, by omega⟩) (y ⟨i+1, by omega⟩) _ _
          (hy.1 ⟨i, by omega⟩) ?_ ?_ (hy.2 i hi) (hy.1 ⟨i+1, by omega⟩)
        · rw [← ih0 (by omega)]
          exact σ.injective.ne (hx.2 i hi)
        · rw [← ih1 (by omega)]
          exact σ.injective.ne (hx.1 ⟨i+1, by omega⟩)
    exact fun i => maps i.val i.isLt

def tour (i : Fin 7) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

lemma universal : IsUniversal triangle := by
  have covers : ∀ a b : Fin 3, a ≠ b →
      ∃ i : Fin 6, altEdge tour true i = (a,b) := by decide +kernel
  intro a b c d hab hcd
  exact ⟨6, tour, true, by decide +kernel, covers a b hab, covers c d hcd⟩

end OMA.UniversalHAT

open OMA.UniversalHAT in
theorem OMA.solution : type_of% @OMA.S_opg_universal_highly_arc_transitive_digraphs.main :=
  ⟨Fin 3, triangle, fun _ h => h rfl, ⟨0, 1, by decide⟩,
    fun _ => ⟨Set.toFinite _, Set.toFinite _⟩, high, universal⟩
