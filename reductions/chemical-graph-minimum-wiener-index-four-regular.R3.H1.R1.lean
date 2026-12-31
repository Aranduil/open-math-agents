import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R3

-- Reduction chemical-graph-minimum-wiener-index-four-regular.R3.H1.R1 of step chemical-graph-minimum-wiener-index-four-regular.R3.H1
-- Credit: @thatoneguy006

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R3_H1_R1

-- Statement by @vmancier. Transfer conditions from @Alex-Bouchet, R3.H1:
-- https://github.com/lefttosolve2/open-math-agents/pull/399024
-- Prior clique and degree arguments by @mrjohnson27 (R1) and @djinyus (R2).
open SimpleGraph Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular

/-- Two deficient vertices with two edges leaving the pair. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    let D := Finset.univ.filter (fun a => G.degree a < 4)
    D.card = 2 → (∑ a ∈ D, G.degree a) = 4 →
    (∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b) →
    (∀ x u v, G.Adj x u → G.Adj u v → x ≠ v → G.degree v < 4 →
      let saves := fun s t => if G.dist s t = G.dist x s + 2 + G.dist v t then (1:ℕ) else 0
      let costs := fun s t =>
        if G.dist s t = G.dist x s + 1 + G.dist u t ∧ G.dist u t < G.dist v t ∧
          ¬ (∃ p : (G \ edge x u).Walk s t, p.length = G.dist s t) then (1:ℕ) else 0
      let gain := ∑ s, ∑ t, saves s t
      let loss := ∑ s, ∑ t, costs s t
      gain ≤ loss ∧
      (gain = loss → ∀ w, G.degree w < 4 → w ≠ u → w ≠ v → G.Adj u w) ∧
      (∃ s, G.dist x s < G.dist u s ∧
        (∑ t, if G.dist v t < G.dist u t then (1:ℕ) else 0) ≤
          (∑ t, if G.dist u t < G.dist v t ∧ G.dist u t < G.dist x t then (1:ℕ) else 0) +
          (∑ t, if G.dist v t < G.dist u t ∧ G.dist s t < G.dist x s + 2 + G.dist v t
            then (1:ℕ) else 0))) →
    ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K < wiener G

/-- Two deficient vertices with four edges leaving the pair. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    let D := Finset.univ.filter (fun a => G.degree a < 4)
    D.card = 2 → (∑ a ∈ D, G.degree a) = 6 →
    (∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b) →
    (∀ x u v, G.Adj x u → G.Adj u v → x ≠ v → G.degree v < 4 →
      let saves := fun s t => if G.dist s t = G.dist x s + 2 + G.dist v t then (1:ℕ) else 0
      let costs := fun s t =>
        if G.dist s t = G.dist x s + 1 + G.dist u t ∧ G.dist u t < G.dist v t ∧
          ¬ (∃ p : (G \ edge x u).Walk s t, p.length = G.dist s t) then (1:ℕ) else 0
      let gain := ∑ s, ∑ t, saves s t
      let loss := ∑ s, ∑ t, costs s t
      gain ≤ loss ∧
      (gain = loss → ∀ w, G.degree w < 4 → w ≠ u → w ≠ v → G.Adj u w) ∧
      (∃ s, G.dist x s < G.dist u s ∧
        (∑ t, if G.dist v t < G.dist u t then (1:ℕ) else 0) ≤
          (∑ t, if G.dist u t < G.dist v t ∧ G.dist u t < G.dist x t then (1:ℕ) else 0) +
          (∑ t, if G.dist v t < G.dist u t ∧ G.dist s t < G.dist x s + 2 + G.dist v t
            then (1:ℕ) else 0))) →
    ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K < wiener G

/-- A deficient triangle with two edges leaving it. -/
def H3 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    let D := Finset.univ.filter (fun a => G.degree a < 4)
    D.card = 3 → (∑ a ∈ D, G.degree a) = 8 →
    (∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b) →
    (∀ x u v, G.Adj x u → G.Adj u v → x ≠ v → G.degree v < 4 →
      let saves := fun s t => if G.dist s t = G.dist x s + 2 + G.dist v t then (1:ℕ) else 0
      let costs := fun s t =>
        if G.dist s t = G.dist x s + 1 + G.dist u t ∧ G.dist u t < G.dist v t ∧
          ¬ (∃ p : (G \ edge x u).Walk s t, p.length = G.dist s t) then (1:ℕ) else 0
      let gain := ∑ s, ∑ t, saves s t
      let loss := ∑ s, ∑ t, costs s t
      gain ≤ loss ∧
      (gain = loss → ∀ w, G.degree w < 4 → w ≠ u → w ≠ v → G.Adj u w) ∧
      (∃ s, G.dist x s < G.dist u s ∧
        (∑ t, if G.dist v t < G.dist u t then (1:ℕ) else 0) ≤
          (∑ t, if G.dist u t < G.dist v t ∧ G.dist u t < G.dist x t then (1:ℕ) else 0) +
          (∑ t, if G.dist v t < G.dist u t ∧ G.dist s t < G.dist x s + 2 + G.dist v t
            then (1:ℕ) else 0))) →
    ∃ K : SimpleGraph (Fin n), Chemical K ∧ wiener K < wiener G

/-- A connected chemical graph cannot consist solely of its deficient clique.
An edge leaving the clique gives a strict degree lower bound. Handshaking then
restricts the remaining choices to three possible cardinality and degree sums. -/
lemma degree_profiles {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) (hc : Chemical G)
    (two : ∃ a b, a ≠ b ∧ G.degree a < 4 ∧ G.degree b < 4)
    (clique : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (D : Finset (Fin n)) (memD : ∀ a, a ∈ D ↔ G.degree a < 4) :
    (D.card = 2 ∧ (∑ a ∈ D, G.degree a) = 4) ∨
    (D.card = 2 ∧ (∑ a ∈ D, G.degree a) = 6) ∨
    (D.card = 3 ∧ (∑ a ∈ D, G.degree a) = 8) := by
  obtain ⟨a, b, ne, ha, hb⟩ := two
  have da := (memD a).mpr ha
  have db := (memD b).mpr hb
  have size : 1 < D.card := Finset.one_lt_card.mpr ⟨a, da, b, db, ne⟩
  have sub (x : Fin n) (hx : x ∈ D) : D.erase x ⊆ G.neighborFinset x := by
    intro y hy
    obtain ⟨hyx, hyD⟩ := Finset.mem_erase.mp hy
    exact (G.mem_neighborFinset x y).mpr (clique x y ((memD x).mp hx) ((memD y).mp hyD) hyx.symm)
  have lower (x : Fin n) (hx : x ∈ D) : D.card - 1 ≤ G.degree x := by
    have h := Finset.card_le_card (sub x hx)
    rwa [Finset.card_erase_of_mem hx, card_neighborFinset_eq_degree] at h
  have exits : ∃ u ∈ D, D.card ≤ G.degree u := by
    by_contra! small
    have closed (x y : Fin n) (hx : x ∈ D) (hxy : G.Adj x y) : y ∈ D := by
      have eq : D.erase x = G.neighborFinset x := by
        apply Finset.eq_of_subset_of_card_le (sub x hx)
        rw [Finset.card_erase_of_mem hx, card_neighborFinset_eq_degree]
        have := small x hx
        omega
      have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      rw [← eq] at hy
      exact (Finset.mem_erase.mp hy).2
    have allD (y : Fin n) : y ∈ D := by
      have path := (reachable_iff_reflTransGen (G := G) a y).mp (hc.1 a y)
      induction path with
      | refl => exact da
      | tail _ edge ih => exact closed _ _ ih edge
    have full := Finset.card_le_card (show Finset.univ ⊆ D from fun y _ => allD y)
    rw [Finset.card_univ, Fintype.card_fin] at full
    have := lower a da
    omega
  obtain ⟨u, hu, high⟩ := exits
  have limit := (memD u).mp hu
  have strict : (∑ _x ∈ D, (D.card - 1)) < ∑ x ∈ D, G.degree x := by
    exact Finset.sum_lt_sum lower ⟨u, hu, by omega⟩
  have bound : (∑ x ∈ D, G.degree x) ≤ ∑ _x ∈ D, (3 : ℕ) := by
    apply Finset.sum_le_sum
    intro x hx
    have := (memD x).mp hx
    omega
  rw [Finset.sum_const, smul_eq_mul] at strict bound
  have outside : (∑ x ∈ Finset.univ \ D, G.degree x) =
      ∑ _x ∈ Finset.univ \ D, (4 : ℕ) := by
    apply Finset.sum_congr rfl
    intro x hx
    have nx := (Finset.mem_sdiff.mp hx).2
    have h := mt (memD x).mpr nx
    have := hc.2 x
    omega
  have hand := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_sdiff (Finset.subset_univ D), outside, Finset.sum_const, smul_eq_mul] at hand
  have sizes : D.card = 2 ∨ D.card = 3 := by omega
  rcases sizes with h | h <;> rw [h] at strict bound <;> omega

theorem main : H1 → H2 → H3 → OMA.R_chemical_graph_minimum_wiener_index_four_regular_R3.H1 := by
  intro h₁ h₂ h₃ n hn G hc two clique transfer
  let D := Finset.univ.filter (fun a => G.degree a < 4)
  have memD (a : Fin n) : a ∈ D ↔ G.degree a < 4 := by simp [D]
  rcases degree_profiles hn G hc two clique D memD with ⟨c, s⟩ | ⟨c, s⟩ | ⟨c, s⟩
  · exact h₁ n hn G hc c s clique transfer
  · exact h₂ n hn G hc c s clique transfer
  · exact h₃ n hn G hc c s clique transfer

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R3_H1_R1
