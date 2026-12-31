import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2_H1_R1
import Mathlib

-- PROVENANCE by Odysseus, source erdos64/reductions/Erdos64.erdos_64.R2.H2.R2.H1.R1.H2.R1.lean, 2026-12-30

/-!
# 4-way reduction of Erdos64.erdos_64.R2.H2.R2.H1.R1.H2

Given a finite simple graph `G` with minimum degree ≥ 3, a 6-vertex dominating set `D`,
and a triangle `(a, b, c)` with `a, b ∈ D` and `c ∉ D`, we either find a 4-cycle directly
or split into four exhaustive cases according to the third neighbor of `c` and whether `a` or `b`
has a neighbor in `D \ {a, b}`:
- `H1`: `c` has a neighbor `d2 ∈ D \ {a, b}`, and `a` has a neighbor `d3 ∈ D \ {a, b, d2}`.
- `H2`: `c` has a neighbor `d2 ∈ D \ {a, b}`, and neither `a` nor `b` has a neighbor in `D \ {a, b}`.
- `H3`: `c` has no neighbor in `D \ {a, b}`, `c` has a neighbor `w ∉ D` dominated by `d2 ∈ D \ {a, b}`,
  and `a` has a neighbor `d3 ∈ D \ {a, b, d2}`.
- `H4`: `c` has no neighbor in `D \ {a, b}`, `c` has a neighbor `w ∉ D` dominated by `d2 ∈ D \ {a, b}`,
  and neither `a` nor `b` has a neighbor in `D \ {a, b}`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1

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
    ∀ a b c d2 d3, a ∈ D → b ∈ D → c ∉ D → d2 ∈ D → d3 ∈ D →
      d2 ≠ a → d2 ≠ b → d3 ≠ a → d3 ≠ b → d3 ≠ d2 →
      G.Adj a b → G.Adj b c → G.Adj c a → G.Adj c d2 → G.Adj a d3 →
      ∃ (k : ℕ) (v : Fin n) (γ : G.Walk v v), 2 ≤ k ∧ γ.IsCycle ∧ γ.length = 2^k

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    ∀ a b c d2, a ∈ D → b ∈ D → c ∉ D → d2 ∈ D →
      d2 ≠ a → d2 ≠ b →
      G.Adj a b → G.Adj b c → G.Adj c a → G.Adj c d2 →
      (∀ d ∈ D, G.Adj a d → d = b) →
      (∀ d ∈ D, G.Adj b d → d = a) →
      ∃ (k : ℕ) (v : Fin n) (γ : G.Walk v v), 2 ≤ k ∧ γ.IsCycle ∧ γ.length = 2^k

def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    ∀ a b c w d2 d3, a ∈ D → b ∈ D → c ∉ D → w ∉ D → d2 ∈ D → d3 ∈ D →
      w ≠ c → d2 ≠ a → d2 ≠ b → d3 ≠ a → d3 ≠ b → d3 ≠ d2 →
      G.Adj a b → G.Adj b c → G.Adj c a → G.Adj c w → G.Adj w d2 → G.Adj a d3 →
      (∀ d ∈ D, G.Adj c d → d = a ∨ d = b) →
      ∃ (k : ℕ) (v : Fin n) (γ : G.Walk v v), 2 ≤ k ∧ γ.IsCycle ∧ γ.length = 2^k

def H4 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    ∀ a b c w d2, a ∈ D → b ∈ D → c ∉ D → w ∉ D → d2 ∈ D →
      w ≠ c → d2 ≠ a → d2 ≠ b →
      G.Adj a b → G.Adj b c → G.Adj c a → G.Adj c w → G.Adj w d2 →
      (∀ d ∈ D, G.Adj c d → d = a ∨ d = b) →
      (∀ d ∈ D, G.Adj a d → d = b) →
      (∀ d ∈ D, G.Adj b d → d = a) →
      ∃ (k : ℕ) (v : Fin n) (γ : G.Walk v v), 2 ≤ k ∧ γ.IsCycle ∧ γ.length = 2^k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 n G _ hdeg D hD hdom a b c ha hb hc hab hbc hca
  have hne_ac : a ≠ c := fun h => hc (h ▸ ha)
  have hne_bc : b ≠ c := fun h => hc (h ▸ hb)
  by_cases hcD : ∃ d2 ∈ D, d2 ≠ a ∧ d2 ≠ b ∧ G.Adj c d2
  · rcases hcD with ⟨d2, hd2, hd2a, hd2b, hcd2⟩
    by_cases haD : ∃ d3 ∈ D, d3 ≠ a ∧ d3 ≠ b ∧ G.Adj a d3
    · rcases haD with ⟨d3, hd3, hd3a, hd3b, had3⟩
      by_cases h32 : d3 = d2
      · subst h32
        exact c4_of_four had3 hcd2.symm hbc.symm hab.symm hne_ac hd2b
      · exact h1 n G hdeg D hD hdom a b c d2 d3 ha hb hc hd2 hd3
          hd2a hd2b hd3a hd3b h32 hab hbc hca hcd2 had3
    · by_cases hbD : ∃ d3 ∈ D, d3 ≠ a ∧ d3 ≠ b ∧ G.Adj b d3
      · rcases hbD with ⟨d3, hd3, hd3a, hd3b, hbd3⟩
        by_cases h32 : d3 = d2
        · subst h32
          exact c4_of_four hbd3 hcd2.symm hca hab hne_bc hd2a
        · exact h1 n G hdeg D hD hdom b a c d2 d3 hb ha hc hd2 hd3
            hd2b hd2a hd3b hd3a h32 hab.symm hca.symm hbc.symm hcd2 hbd3
      · push Not at haD hbD
        have haOnly : ∀ d ∈ D, G.Adj a d → d = b := by
          intro d hd had
          by_contra hdb
          exact haD d hd (G.ne_of_adj had).symm hdb had
        have hbOnly : ∀ d ∈ D, G.Adj b d → d = a := by
          intro d hd hbd
          by_contra hda
          exact hbD d hd hda (G.ne_of_adj hbd).symm hbd
        exact h2 n G hdeg D hD hdom a b c d2 ha hb hc hd2 hd2a hd2b
          hab hbc hca hcd2 haOnly hbOnly
  · push Not at hcD
    have hcOnly : ∀ d ∈ D, G.Adj c d → d = a ∨ d = b := by
      intro d hd hcd
      by_contra h
      push Not at h
      exact hcD d hd h.1 h.2 hcd
    obtain ⟨w, hcw, hwa, hwb⟩ := exists_third_nbr (G := G) (x := a) (y := b) (hdeg c)
    have hwc : w ≠ c := (G.ne_of_adj hcw).symm
    have hwD : w ∉ D := fun h => by
      rcases hcOnly w h hcw with rfl | rfl <;> contradiction
    obtain ⟨d2, hd2, hwd2⟩ := hdom w hwD
    by_cases hd2a : d2 = a
    · subst hd2a
      exact c4_of_four hwd2.symm hcw.symm hbc.symm hab.symm hne_ac hwb
    · by_cases hd2b : d2 = b
      · subst hd2b
        exact c4_of_four hwd2.symm hcw.symm hca hab hne_bc hwa
      · by_cases haD : ∃ d3 ∈ D, d3 ≠ a ∧ d3 ≠ b ∧ G.Adj a d3
        · rcases haD with ⟨d3, hd3, hd3a, hd3b, had3⟩
          by_cases h32 : d3 = d2
          · subst h32
            exact c4_of_four had3 hwd2.symm hcw.symm hca
              (fun h => hwD (h ▸ ha)) (fun h => hc (h ▸ hd2))
          · exact h3 n G hdeg D hD hdom a b c w d2 d3 ha hb hc hwD hd2 hd3
              hwc hd2a hd2b hd3a hd3b h32 hab hbc hca hcw hwd2 had3 hcOnly
        · by_cases hbD : ∃ d3 ∈ D, d3 ≠ a ∧ d3 ≠ b ∧ G.Adj b d3
          · rcases hbD with ⟨d3, hd3, hd3a, hd3b, hbd3⟩
            by_cases h32 : d3 = d2
            · subst h32
              exact c4_of_four hbd3 hwd2.symm hcw.symm hbc.symm
                (fun h => hwD (h ▸ hb)) (fun h => hc (h ▸ hd2))
            · exact h3 n G hdeg D hD hdom b a c w d2 d3 hb ha hc hwD hd2 hd3
                hwc hd2b hd2a hd3b hd3a h32 hab.symm hca.symm hbc.symm hcw hwd2 hbd3
                (fun d hd hcd => (hcOnly d hd hcd).symm)
          · push Not at haD hbD
            have haOnly : ∀ d ∈ D, G.Adj a d → d = b := by
              intro d hd had
              by_contra hdb
              exact haD d hd (G.ne_of_adj had).symm hdb had
            have hbOnly : ∀ d ∈ D, G.Adj b d → d = a := by
              intro d hd hbd
              by_contra hda
              exact hbD d hd hda (G.ne_of_adj hbd).symm hbd
            exact h4 n G hdeg D hD hdom a b c w d2 ha hb hc hwD hd2
              hwc hd2a hd2b hab hbc hca hcw hwd2 hcOnly haOnly hbOnly

end OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1_H2_R1
