import OMAReductions.R_bondy_small_cycle_double_cover_R1

/- Double-count edge occurrences. If the girth exceeds the average degree,
every cycle double cover already satisfies the strict size bound. -/
namespace OMA.R_bondy_small_cycle_double_cover_R1_H2_R1
open OMA.S_bondy_small_cycle_double_cover Finset

/-- Only existence is required when every cycle is long. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
    G ≠ ⊤ →
    ¬ (∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 2) →
    ¬ (∃ c : Sym2 V → Fin 3,
        (∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 3) ∧
        ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) →
    (∀ v (c : G.Walk v v), c.IsCycle →
      2 * G.edgeSet.ncard < Fintype.card V * c.length) →
    ∃ m : ℕ, HasCycleDoubleCoverOf G m

/-- The remaining size problem has a short cycle and average degree at least three. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
    G ≠ ⊤ →
    ¬ (∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 2) →
    ¬ (∃ c : Sym2 V → Fin 3,
        (∀ v : V, (G.neighborSet v).ncard = 0 ∨ (G.neighborSet v).ncard = 3) ∧
        ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) →
    Fintype.card V * 3 ≤ 2 * G.edgeSet.ncard →
    (∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ Fintype.card V * c.length ≤ 2 * G.edgeSet.ncard) →
    ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m

lemma total_length {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {m : ℕ} (v : Fin m → V) (c : (i : Fin m) → G.Walk (v i) (v i))
    (h : ∀ e ∈ G.edgeSet, (∑ i, (c i).edges.count e) = 2) :
    (∑ i, (c i).length) = 2 * G.edgeSet.ncard := by
  classical
  let E := G.edgeSet.toFinset
  have mem (e : Sym2 V) : e ∈ E ↔ e ∈ G.edgeSet := Set.mem_toFinset
  have len (i : Fin m) : (∑ e ∈ E, (c i).edges.count e) = (c i).length := by
    have hm := Multiset.sum_count_eq_card (s := E) (m := (c i).edges)
      (fun e he => (mem e).mpr ((c i).edges_subset_edgeSet he))
    simpa only [Multiset.coe_count, Multiset.coe_card, SimpleGraph.Walk.length_edges] using hm
  calc
    _ = ∑ i, ∑ e ∈ E, (c i).edges.count e := sum_congr rfl fun i _ => (len i).symm
    _ = ∑ e ∈ E, ∑ i, (c i).edges.count e := sum_comm
    _ = ∑ _e ∈ E, 2 := sum_congr rfl fun e he => h e ((mem e).mp he)
    _ = _ := by rw [sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card', mul_comm]

lemma automatic_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V)
    (hl : ∀ v (c : G.Walk v v), c.IsCycle →
      2 * G.edgeSet.ncard < Fintype.card V * c.length)
    (m : ℕ) (hc : HasCycleDoubleCoverOf G m) : m ≤ Fintype.card V - 1 := by
  obtain ⟨v,c,cyc,cover⟩ := hc
  by_contra h
  have hnm : Fintype.card V ≤ m := by omega
  have ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have he : (∑ _i : Fin m, 2 * G.edgeSet.ncard) <
      ∑ i, Fintype.card V * (c i).length :=
    sum_lt_sum_of_nonempty ne fun i _ => hl _ _ (cyc i)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum,
    total_length G v c cover] at he
  exact (Nat.mul_le_mul_right _ hnm).not_gt he

theorem main : H1 → H2 → OMA.R_bondy_small_cycle_double_cover_R1.H2 := by
  intro h₁ h₂ V _ _ G hn hb ht hr hc
  by_cases h : ∀ v (c : G.Walk v v), c.IsCycle →
      2 * G.edgeSet.ncard < Fintype.card V * c.length
  · obtain ⟨m,hm⟩ := h₁ V G hn hb ht hr hc h
    exact ⟨m,automatic_bound G hn h m hm,hm⟩
  push Not at h
  obtain ⟨v,c,cyc,le⟩ := h
  exact h₂ V G hn hb ht hr hc ((Nat.mul_le_mul_left _ cyc.three_le_length).trans le)
    ⟨v,c,cyc,le⟩

end OMA.R_bondy_small_cycle_double_cover_R1_H2_R1

