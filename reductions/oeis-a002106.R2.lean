import OMAStatements.S_oeis_a002106

/-!
# Base-Degree Classification (`a 1 = 1`, `a 2 = 1`) and Degree Split (`3..7` vs. `8..12`) for OEIS A002106

Unconditionally proves the first two values of OEIS A002106 (conjugacy classes of transitive
subgroups of `S_n`):
1. `a 1 = 1`: `Equiv.Perm (Fin 1)` is a subsingleton, so `⊤` is the unique transitive subgroup of
   `S_1` and the quotient `Quotient (conjSetoid 1)` has cardinality `1`.
2. `a 2 = 1`: any transitive subgroup `H ≤ S_2` contains a permutation mapping `0 ↦ 1`, which
   must be the unique transposition `Equiv.swap 0 1`; since `S_2 = {1, swap 0 1}`, `H = ⊤` is the
   unique transitive subgroup of `S_2`, giving `a 2 = 1`.

Splits the remaining values cleanly into:
- `H1`: small-to-medium degrees `3..7` (`a 3 = 2`, `a 4 = 5`, `a 5 = 5`, `a 6 = 16`, `a 7 = 7`);
- `H2`: higher degrees `8..12` (`a 8 = 50`, `a 9 = 34`, `a 10 = 45`, `a 11 = 8`, `a 12 = 301`).
-/

namespace OMA.R_oeis_a002106_R2

open OMA.S_oeis_a002106

private lemma a_one : a 1 = 1 := by
  unfold a
  have hsub : Subsingleton (T 1) := by
    refine ⟨fun p q => Subtype.ext ?_⟩
    ext g
    have hg : g = 1 := Subsingleton.elim g 1
    subst hg
    simp
  have hne : Nonempty (T 1) := ⟨⟨⊤, fun x y => ⟨1, trivial, Subsingleton.elim _ _⟩⟩⟩
  have hqsub : Subsingleton (Quotient (conjSetoid 1)) := by
    refine ⟨fun x y => ?_⟩
    refine Quotient.inductionOn₂ x y fun p q => ?_
    rw [Subsingleton.elim p q]
  have hqne : Nonempty (Quotient (conjSetoid 1)) := ⟨Quotient.mk (conjSetoid 1) (Classical.choice hne)⟩
  convert (@Fintype.card_eq_one_iff (Quotient (conjSetoid 1)) _).mpr
    ⟨Classical.choice hqne, fun y => Subsingleton.elim y _⟩

private lemma perm_fin2_eq_one_or_swap (g : Equiv.Perm (Fin 2)) :
    g = 1 ∨ g = Equiv.swap 0 1 := by
  by_cases h0 : g 0 = 0
  · left
    apply Equiv.ext
    intro x
    fin_cases x
    · exact h0
    · have h1 : g 1 ≠ 0 := by
        intro h
        have := g.injective (h.trans h0.symm)
        exact absurd this (by decide)
      have hlt := (g 1).isLt
      have h0' : (g 1 : ℕ) ≠ 0 := fun h => h1 (Fin.ext h)
      change g 1 = 1
      exact Fin.ext (by omega)
  · right
    have hg0 : g 0 = 1 := by
      have hlt := (g 0).isLt
      have h0' : (g 0 : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      exact Fin.ext (by omega)
    apply Equiv.ext
    intro x
    fin_cases x
    · simpa using hg0
    · have h1 : g 1 ≠ 1 := by
        intro h
        have := g.injective (h.trans hg0.symm)
        exact absurd this (by decide)
      have hlt := (g 1).isLt
      have h1' : (g 1 : ℕ) ≠ 1 := fun h => h1 (Fin.ext h)
      simpa using (Fin.ext (by omega) : g 1 = 0)

private lemma a_two : a 2 = 1 := by
  unfold a
  have htop : ∀ p : T 2, p.1 = ⊤ := by
    intro p
    obtain ⟨h, hh, hh01⟩ := p.2 0 1
    have hswap : h = Equiv.swap 0 1 := by
      rcases perm_fin2_eq_one_or_swap h with rfl | hEq
      · exact absurd hh01 (by decide)
      · exact hEq
    rw [hswap] at hh
    ext g
    simp only [Subgroup.mem_top, iff_true]
    rcases perm_fin2_eq_one_or_swap g with rfl | rfl
    · exact p.1.one_mem
    · exact hh
  have hsub : Subsingleton (T 2) := ⟨fun p q => Subtype.ext ((htop p).trans (htop q).symm)⟩
  have hne : Nonempty (T 2) :=
    ⟨⟨⊤, fun x y => ⟨Equiv.swap x y, trivial, Equiv.swap_apply_left x y⟩⟩⟩
  have hqsub : Subsingleton (Quotient (conjSetoid 2)) := by
    refine ⟨fun x y => ?_⟩
    refine Quotient.inductionOn₂ x y fun p q => ?_
    rw [Subsingleton.elim p q]
  have hqne : Nonempty (Quotient (conjSetoid 2)) := ⟨Quotient.mk (conjSetoid 2) (Classical.choice hne)⟩
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨Classical.choice hqne, fun y => Subsingleton.elim y _⟩

/-- Transitive permutation group counts for degrees `3..7`. -/
def H1 : Prop :=
  a 3 = 2 ∧ a 4 = 5 ∧ a 5 = 5 ∧ a 6 = 16 ∧ a 7 = 7

/-- Transitive permutation group counts for degrees `8..12`. -/
def H2 : Prop :=
  a 8 = 50 ∧ a 9 = 34 ∧ a 10 = 45 ∧ a 11 = 8 ∧ a 12 = 301

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002106.main := by
  rintro ⟨h3, h4, h5, h6, h7⟩ ⟨h8, h9, h10, h11, h12⟩
  exact ⟨a_one, a_two, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end OMA.R_oeis_a002106_R2
