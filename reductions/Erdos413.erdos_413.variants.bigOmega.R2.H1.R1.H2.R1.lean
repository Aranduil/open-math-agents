import OMAReductions.R_Erdos413_erdos_413_variants_bigOmega_R2_H1_R1

/-
Decouple the two Buchstab survival conditions in
`Erdos413.erdos_413.variants.bigOmega.R2.H1.R1.H2` via a union bound:
- H1: at most 1/4 of A(M) has minFac(4m - 1)^3 ≤ 4m - 1;
- H2: at most 1/4 of A(M) has minFac(3m - 1)^3 ≤ 3m - 1.

Since B = B₁ ∪ B₂, `B.card ≤ B₁.card + B₂.card`, so `4 * B₁.card ≤ A.card` and
`4 * B₂.card ≤ A.card` imply `2 * B.card ≤ A.card`.

By Buchstab's function, as M → ∞ the conditional probability that an M^(3/10)-rough
integer fails to be (cM)^(1/3)-rough tends to 1 - (3 * ω(3)) / ((10/3) * ω(10/3)) ≈ 9.46%,
well below the 25% threshold in each decoupled hypothesis.
-/

namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R2_H1_R1_H2_R1

/-- Eventual Buchstab survival bound for the `4m - 1` coordinate alone:
at most one quarter of `A(M)` has a prime factor `p ≤ (4m - 1)^(1/3)`. -/
def H1 : Prop :=
  ∃ M₁ : ℕ, ∀ M ≥ M₁,
    let A := (Finset.Icc M (2 * M)).filter fun m =>
      (12 * m - 1).Prime ∧ (6 * m - 1).Prime ∧
      M ^ 3 < (4 * m - 1).minFac ^ 10 ∧ M ^ 3 < (3 * m - 1).minFac ^ 10
    let B₁ := A.filter fun m => (4 * m - 1).minFac ^ 3 ≤ 4 * m - 1
    4 * B₁.card ≤ A.card

/-- Eventual Buchstab survival bound for the `3m - 1` coordinate alone:
at most one quarter of `A(M)` has a prime factor `p ≤ (3m - 1)^(1/3)`. -/
def H2 : Prop :=
  ∃ M₂ : ℕ, ∀ M ≥ M₂,
    let A := (Finset.Icc M (2 * M)).filter fun m =>
      (12 * m - 1).Prime ∧ (6 * m - 1).Prime ∧
      M ^ 3 < (4 * m - 1).minFac ^ 10 ∧ M ^ 3 < (3 * m - 1).minFac ^ 10
    let B₂ := A.filter fun m => (3 * m - 1).minFac ^ 3 ≤ 3 * m - 1
    4 * B₂.card ≤ A.card

theorem main : H1 → H2 →
    OMA.R_Erdos413_erdos_413_variants_bigOmega_R2_H1_R1.H2 := by
  rintro ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
  refine ⟨max M₁ M₂, fun M hM => ?_⟩
  have hb₁ := h₁ M ((le_max_left _ _).trans hM)
  have hb₂ := h₂ M ((le_max_right _ _).trans hM)
  dsimp only at hb₁ hb₂ ⊢
  set A := (Finset.Icc M (2 * M)).filter fun m =>
    (12 * m - 1).Prime ∧ (6 * m - 1).Prime ∧
    M ^ 3 < (4 * m - 1).minFac ^ 10 ∧ M ^ 3 < (3 * m - 1).minFac ^ 10
  set B₁ := A.filter fun m => (4 * m - 1).minFac ^ 3 ≤ 4 * m - 1
  set B₂ := A.filter fun m => (3 * m - 1).minFac ^ 3 ≤ 3 * m - 1
  set B := A.filter fun m =>
    (4 * m - 1).minFac ^ 3 ≤ 4 * m - 1 ∨ (3 * m - 1).minFac ^ 3 ≤ 3 * m - 1
  have hsub : B ⊆ B₁ ∪ B₂ := by
    intro m hm
    obtain ⟨hmA, h⟩ := Finset.mem_filter.mp hm
    rcases h with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmA, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmA, h2⟩)
  have hcard : B.card ≤ B₁.card + B₂.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le B₁ B₂)
  omega

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R2_H1_R1_H2_R1
