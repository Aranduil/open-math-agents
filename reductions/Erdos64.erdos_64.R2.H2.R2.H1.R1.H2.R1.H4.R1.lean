import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1
import Mathlib

-- PROVENANCE by Odysseus, source erdos64/reductions/Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.H4.R1.lean, 2026-12-30

/-!
# 4-way reduction of Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.H4

Splits case `H4` (`c` has no neighbor in `D \ {a, b}`, `c–w–d2`, neither `a` nor `b` has a neighbor in `D \ {a, b}`)
into four exhaustive cases (up to direct 4-cycles):
- `H1`: `w` has a second neighbor `d3 ∈ D \ {a, b, d2}`.
- `H2`: `w` has no neighbor in `D \ {d2}`, and `a`'s third neighbor `u ∉ D` is adjacent to `d2`.
- `H3`: `w` has no neighbor in `D \ {d2}`, and `u` is not adjacent to `d2` but is adjacent to some `d3 ∈ D \ {a, b, d2}`.
- `H4`: `w` has no neighbor in `D \ {d2}`, and `u` has no neighbor in `D \ {a}`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1_H4_R1

open SimpleGraph Finset

private lemma c4_of_four {n : ℕ} {G : SimpleGraph (Fin n)}
    {x0 x1 x2 x3 : Fin n}
    (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3) (h30 : G.Adj x3 x0)
    (hne02 : x0 ≠ x2) (hne13 : x1 ≠ x3) :
    ∃ (k : ℕ) (v : Fin n) (γ : G.Walk v v), 2 ≤ k ∧ γ.IsCycle ∧ γ.length = 2^k := by
  have hne01 : x0 ≠ x1 := G.ne_of_adj h01
  have hne12 : x1 ≠ x2 := G.ne_of_adj h12
  have hne23 : x2 ≠ x3 := G.ne_of_adj h23
  have hne30 : x3 ≠ x0 := G.ne_of_adj h30
  let p : G.Walk x0 x0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
  refine ⟨2, x0, p, le_rfl, ?_, rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [p, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, Sym2.eq_iff, List.nodup_nil, and_true]
    tauto
  · simp [p]
  · simp only [p, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    tauto

private lemma exists_third_nbr {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u x y : Fin n} (hdeg : 3 ≤ G.degree u) :
    ∃ z, G.Adj u z ∧ z ≠ x ∧ z ≠ y := by
  by_contra hall
  push Not at hall
  have hsub : G.neighborFinset u ⊆ {x, y} := by
    intro z hz
    rw [mem_neighborFinset] at hz
    simp only [mem_insert, mem_singleton]
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr (hall z hz hzx)
  have hcard : (G.neighborFinset u).card ≤ ({x, y} : Finset (Fin n)).card := card_le_card hsub
  have h2 : ({x, y} : Finset (Fin n)).card ≤ 2 := card_le_two
  rw [card_neighborFinset_eq_degree] at hcard
  omega

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    ∀ a b c w d2 d3, a ∈ D → b ∈ D → c ∉ D → w ∉ D → d2 ∈ D → d3 ∈ D →
      w ≠ c → d2 ≠ a → d2 ≠ b → d3 ≠ a → d3 ≠ b → d3 ≠ d2 →
      G.Adj a b → G.Adj b c → G.Adj c a → G.Adj c w → G.Adj w d2 → G.Adj w d3 →
      (∀ d ∈ D, G.Adj c d → d = a ∨ d = b) →
      (∀ d ∈ D, G.Adj a d → d = b) →
      (∀ d ∈ D, G.Adj b d → d = a) →
      ∃ (k : ℕ) (v : Fin n) (γ : G.Walk v v), 2 ≤ k ∧ γ.IsCycle ∧ γ.length = 2^k

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    ∀ a b c w d2 u, a ∈ D → b ∈ D → c ∉ D → w ∉ D → d2 ∈ D → u ∉ D →
      w ≠ c → u ≠ c → u ≠ w → d2 ≠ a → d2 ≠ b →
      G.Adj a b → G.Adj b c → G.Adj c a → G.Adj c w → G.Adj w d2 → G.Adj a u → G.Adj u d2 →
      (∀ d ∈ D, G.Adj c d → d = a ∨ d = b) →
      (∀ d ∈ D, G.Adj a d → d = b) →
      (∀ d ∈ D, G.Adj b d → d = a) →
      (∀ d ∈ D, G.Adj w d → d = d2) →
      ∃ (k : ℕ) (v : Fin n) (γ : G.Walk v v), 2 ≤ k ∧ γ.IsCycle ∧ γ.length = 2^k

def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    ∀ a b c w d2 u d3, a ∈ D → b ∈ D → c ∉ D → w ∉ D → d2 ∈ D → u ∉ D → d3 ∈ D →
      w ≠ c → u ≠ c → u ≠ w → d2 ≠ a → d2 ≠ b → d3 ≠ a → d3 ≠ b → d3 ≠ d2 →
      G.Adj a b → G.Adj b c → G.Adj c a → G.Adj c w → G.Adj w d2 → G.Adj a u → G.Adj u d3 →
      ¬ G.Adj u d2 →
      (∀ d ∈ D, G.Adj c d → d = a ∨ d = b) →
      (∀ d ∈ D, G.Adj a d → d = b) →
      (∀ d ∈ D, G.Adj b d → d = a) →
      (∀ d ∈ D, G.Adj w d → d = d2) →
      ∃ (k : ℕ) (v : Fin n) (γ : G.Walk v v), 2 ≤ k ∧ γ.IsCycle ∧ γ.length = 2^k

def H4 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    ∀ a b c w d2 u, a ∈ D → b ∈ D → c ∉ D → w ∉ D → d2 ∈ D → u ∉ D →
      w ≠ c → u ≠ c → u ≠ w → d2 ≠ a → d2 ≠ b →
      G.Adj a b → G.Adj b c → G.Adj c a → G.Adj c w → G.Adj w d2 → G.Adj a u →
      (∀ d ∈ D, G.Adj c d → d = a ∨ d = b) →
      (∀ d ∈ D, G.Adj a d → d = b) →
      (∀ d ∈ D, G.Adj b d → d = a) →
      (∀ d ∈ D, G.Adj w d → d = d2) →
      (∀ d ∈ D, G.Adj u d → d = a) →
      ∃ (k : ℕ) (v : Fin n) (γ : G.Walk v v), 2 ≤ k ∧ γ.IsCycle ∧ γ.length = 2^k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n G _ hdeg D hD hdom a b c w d2 ha hb hc hwD hd2 hwc hd2a hd2b
    hab hbc hca hcw hwd2 hcOnly haOnly hbOnly
  have hne_ac : a ≠ c := fun h => hc (h ▸ ha)
  have hne_bc : b ≠ c := fun h => hc (h ▸ hb)
  have hne_wb : w ≠ b := fun h => hwD (h ▸ hb)
  have hne_wa : w ≠ a := fun h => hwD (h ▸ ha)
  by_cases hwD2 : ∃ d3 ∈ D, d3 ≠ d2 ∧ G.Adj w d3
  · rcases hwD2 with ⟨d3, hd3, hd32, hwd3⟩
    by_cases hd3a : d3 = a
    · subst hd3a
      exact c4_of_four hwd3.symm hcw.symm hbc.symm hab.symm hne_ac hne_wb
    · by_cases hd3b : d3 = b
      · subst hd3b
        exact c4_of_four hwd3.symm hcw.symm hca hab hne_bc hne_wa
      · exact h1 n G hdeg D hD hdom a b c w d2 d3 ha hb hc hwD hd2 hd3
          hwc hd2a hd2b hd3a hd3b hd32 hab hbc hca hcw hwd2 hwd3 hcOnly haOnly hbOnly
  · push Not at hwD2
    have hwOnly : ∀ d ∈ D, G.Adj w d → d = d2 := by
      intro d hd hwd
      by_contra hdd2
      exact hwD2 d hd hdd2 hwd
    obtain ⟨u, hau, hub, huc⟩ := exists_third_nbr (G := G) (x := b) (y := c) (hdeg a)
    have huD : u ∉ D := fun h => hub (haOnly u h hau)
    by_cases huw : u = w
    · subst huw
      exact c4_of_four hau hcw.symm hbc.symm hab.symm hne_ac hne_wb
    · by_cases hud2 : G.Adj u d2
      · exact h2 n G hdeg D hD hdom a b c w d2 u ha hb hc hwD hd2 huD
          hwc huc huw hd2a hd2b hab hbc hca hcw hwd2 hau hud2 hcOnly haOnly hbOnly hwOnly
      · by_cases huD3 : ∃ d3 ∈ D, d3 ≠ a ∧ d3 ≠ b ∧ d3 ≠ d2 ∧ G.Adj u d3
        · rcases huD3 with ⟨d3, hd3, hd3a, hd3b, hd32, hud3⟩
          exact h3 n G hdeg D hD hdom a b c w d2 u d3 ha hb hc hwD hd2 huD hd3
            hwc huc huw hd2a hd2b hd3a hd3b hd32 hab hbc hca hcw hwd2 hau hud3 hud2
            hcOnly haOnly hbOnly hwOnly
        · push Not at huD3
          by_cases hubAdj : G.Adj u b
          · exact c4_of_four hau hubAdj hbc hca (G.ne_of_adj hab) huc
          · have huOnly : ∀ d ∈ D, G.Adj u d → d = a := by
              intro d hd hud
              by_contra hda
              by_cases hdb : d = b
              · subst hdb; exact hubAdj hud
              · by_cases hdd2 : d = d2
                · subst hdd2; exact hud2 hud
                · exact huD3 d hd hda hdb hdd2 hud
            exact h4 n G hdeg D hD hdom a b c w d2 u ha hb hc hwD hd2 huD
              hwc huc huw hd2a hd2b hab hbc hca hcw hwd2 hau
              hcOnly haOnly hbOnly hwOnly huOnly

end OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1_H4_R1
