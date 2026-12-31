import OMAReductions.R_arxiv_2309_16252_R2_H1_R3_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (302, 604] at d = 453.
-/

namespace OMA.R_arxiv_2309_16252_R2_H1_R3_H1_R1_H2_R1_H2_R1_H1_R1

open Function Subgroup

def H1 : Prop :=
  ∀ d : ℕ, 302 < d → d ≤ 453 → ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∀ A : Subgroup G, A.Normal → Group.IsSolvable A → A = ⊥) →
    (∃ t : Finset G, t.card ≤ d ∧ closure (t : Set G) = ⊤) →
    ∀ (K : Subgroup G) [K.Normal],
      K = sInf {M : Subgroup G | Maximal (fun L => L.Normal ∧ L ≠ ⊤) M} →
      ∀ V : Subgroup G, V ≠ ⊤ → K ⊔ V = ⊤ → K.subgroupOf V ≤ frattini V →
        commutator V = ⊤ →
        (∃ t : Finset V, t.card ≤ d ∧ closure (t : Set V) = ⊤) →
        ∃ y : Fin (b + 1) → G, (⨆ i, V.map (MulAut.conj (y i)).toMonoidHom) = ⊤

variable {G : Type} [Group G]

def H2 : Prop :=
  ∀ d : ℕ, 453 < d → d ≤ 604 → ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∀ A : Subgroup G, A.Normal → Group.IsSolvable A → A = ⊥) →
    (∃ t : Finset G, t.card ≤ d ∧ closure (t : Set G) = ⊤) →
    ∀ (K : Subgroup G) [K.Normal],
      K = sInf {M : Subgroup G | Maximal (fun L => L.Normal ∧ L ≠ ⊤) M} →
      ∀ V : Subgroup G, V ≠ ⊤ → K ⊔ V = ⊤ → K.subgroupOf V ≤ frattini V →
        commutator V = ⊤ →
        (∃ t : Finset V, t.card ≤ d ∧ closure (t : Set V) = ⊤) →
        ∃ y : Fin (b + 1) → G, (⨆ i, V.map (MulAut.conj (y i)).toMonoidHom) = ⊤

variable {G : Type} [Group G]

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R2_H1_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 453
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2309_16252_R2_H1_R3_H1_R1_H2_R1_H2_R1_H1_R1
