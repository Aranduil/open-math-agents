import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R2

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1.R1.H2.R2.H2.R1 of step Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1.R1.H2.R2.H2

/-! Split the open range `180 ≤ A ≤ 199` (`90 ≤ m ≤ 99`) by edge-count parity (`A = 2m`
is even, so `A = 181` cannot occur):
* `H1`: exact `A = 180` (`m = 90`).
* `H2`: remaining `182 ≤ A ≤ 199` (`91 ≤ m ≤ 99`). -/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R2_H2_R1

open Finset
open scoped Classical

/-- Exact `m = 90` (`A = 180`). -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    (¬ ∃ x y : Fin 25, x ≠ y ∧ ∃ g : Fin 25 → Fin 5, ∀ u w, u ≠ x → u ≠ y → w ≠ x → w ≠ y → G.Adj u w →
      g u + 1 = g w ∨ g w + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 180 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

/-- Remaining `91 ≤ m ≤ 99` (`182 ≤ A ≤ 199`). -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    (¬ ∃ x y : Fin 25, x ≠ y ∧ ∃ g : Fin 25 → Fin 5, ∀ u w, u ≠ x → u ≠ y → w ≠ x → w ≠ y → G.Adj u w →
      g u + 1 = g w ∨ g w + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    182 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

/-- Since the ordered edge count `A` is even, `180 ≤ A ≤ 199` splits into `A = 180` and `182 ≤ A ≤ 199`. -/
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 G ht hm hdeg hfive h2ap c5 hlo hhi
  have even := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum G
  by_cases h180 : (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) = 180
  · exact h1 G ht hm hdeg hfive h2ap c5 h180
  · exact h2 G ht hm hdeg hfive h2ap c5 (by omega) hhi

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R2_H2_R1
