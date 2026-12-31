import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R3

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R3.H2.R1 of step LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R3.H2
-- Credit: @adavidzh


namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R3_H2_R1

open SimpleGraph LovaszPlummerConjecture Finset
open scoped Classical
open OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R3

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (C : SimpleGraph V) (r : V), Nonempty V → (∀ x, G.degree x = 4) → C ≤ G →
    (∀ x, C.degree x = 2) → C.Connected →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ C.edgeSet ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ C.edgeSet, f ∉ M.edgeSet)) →
    ¬ (∃ x y z : V, (G \ C).Adj x y ∧ (G \ C).Adj y z ∧ (G \ C).Adj z x) →
    ∃ K : SimpleGraph V, C ≤ K ∧ K ≤ G ∧ Even
      (∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
          (fun H => H ≤ K ∧ ∀ x, H.degree x = 2),
        ((Finset.univ : Finset (Finset V)).filter (fun S => r ∈ S ∧
          ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S))).card)

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (C : SimpleGraph V) (r : V), ¬ Nonempty V → (∀ x, G.degree x = 4) → C ≤ G →
    (∀ x, C.degree x = 2) → C.Connected →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ C.edgeSet ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ C.edgeSet, f ∉ M.edgeSet)) →
    ¬ (∃ x y z : V, (G \ C).Adj x y ∧ (G \ C).Adj y z ∧ (G \ C).Adj z x) →
    ∃ K : SimpleGraph V, C ≤ K ∧ K ≤ G ∧ Even
      (∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
          (fun H => H ≤ K ∧ ∀ x, H.degree x = 2),
        ((Finset.univ : Finset (Finset V)).filter (fun S => r ∈ S ∧
          ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S))).card)

theorem main : H1 → H2 →
    OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4 C r
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 C r hc
  · exact @h2 V _inst1 _inst2 G _inst4 C r hc

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R3_H2_R1
