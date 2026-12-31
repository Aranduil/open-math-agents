import OMAReductions.R_Erdos128_erdos_128_R2_H3_R4
import Mathlib
/-! A universal antineighbourhood obstruction for weighted triangle-free sparse halves. The maximum-neighbourhood weighted fill gives every independent portion an explicit quadratic expansion inequality; in particular each independent set occupying at least three tenths has open neighbourhood over half the vertices in a counterexample. Both residuals retain the complete original hypotheses. No unrestricted proof is asserted. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R4_H2_R7
open Finset SimpleGraph
/- The small-independence residual, with the full fractional expansion profile. -/
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V ≤ 5*I.ncard) →
 (∀ (I : Set V),G.IsIndepSet I → ∀a:ℝ,0≤ a → a≤(I.ncard:ℝ) →
  5*((Fintype.card V:ℝ)-(({v|∃u∈I,G.Adj u v}:Set V).ncard:ℝ)-a)*(10*a-(Fintype.card V:ℝ))<2*(Fintype.card V:ℝ)^2) →
 (∀I:Set V,G.IsIndepSet I→10*I.ncard<3*Fintype.card V) →
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
/- The large-independence residual, now with strictly more than half the vertices in every large independent neighbourhood. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V ≤ 5*I.ncard) →
 (∀ (I : Set V),G.IsIndepSet I → ∀a:ℝ,0≤ a → a≤(I.ncard:ℝ) →
  5*((Fintype.card V:ℝ)-(({v|∃u∈I,G.Adj u v}:Set V).ncard:ℝ)-a)*(10*a-(Fintype.card V:ℝ))<2*(Fintype.card V:ℝ)^2) →
 (∃I:Set V,G.IsIndepSet I ∧ 3*Fintype.card V≤10*I.ncard) →
 (∀I:Set V,G.IsIndepSet I→3*Fintype.card V≤10*I.ncard→ Fintype.card V<2*({v|∃u∈I,G.Adj u v}:Set V).ncard) →
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2

/-! Unordered edge accounting. The induced degree-sum identity below is from the merged
@iskamag R2 formalization; compare also @ashnewmanjones's R1 identity. -/
namespace ErdosCycleFrame
open Finset SimpleGraph
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩


end ErdosCycleFrame


/-! Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
theorem quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

end ErdosRealRounding


/-! Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
theorem fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

end ErdosRealRounding


/-! Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast ErdosCycleFrame.two_mul_induce_edgeSet_ncard G S
    linarith [hSQ,hy_edge,hedge]
end ErdosRealRounding


namespace GraphAnti29
open Finset SimpleGraph
theorem weightedFill {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (w:V→ℝ)(nn:∀i,0≤ w i)(pos:0<(∑i,w i))(target r:ℝ)
 (tp:0<target)(tc:target≤(∑i,w i))(hq:target*(∑i,w i)+r^2≤2*r*(∑i,w i)):
 ∃x:V→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=target∧
  (∑i,∑j,if G.Adj i j then x i*x j else 0)≤ r^2:=by
 classical
 let T:=∑i,w i
 let d (i:V):ℝ:=∑j,if G.Adj i j then w j else 0
 have ne:(univ:Finset V).Nonempty:=by
  by_contra ng
  have em:(univ:Finset V)=∅:=not_nonempty_iff_eq_empty.mp ng
  have z:T=0:=by dsimp only[T];rw[em,sum_empty]
  exact (ne_of_gt pos) z
 obtain ⟨k,_,maxi⟩:=univ.exists_max_image d ne
 let S:=univ.filter (G.Adj k)
 let D:ℝ:=d k
 have dm:(∑j∈S,w j)=D:=by unfold S D d;rw[sum_filter]
 have non:0≤ D:=by rw[←dm];exact sum_nonneg fun i _=>nn i
 have total:(∑i,∑j,if G.Adj i j then w i*w j else 0)≤ D*T:=by
  calc
   _=∑i,w i*d i:=by
    apply sum_congr rfl;intro i _;unfold d;rw[mul_sum]
    apply sum_congr rfl;intro j _;by_cases e:G.Adj i j <;>simp[e]
   _≤∑i,w i*D:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (maxi i (mem_univ i)) (nn i)
   _=_:=by rw[←sum_mul,mul_comm]
 have ind (i:V)(hi:i∈S)(j:V)(hj:j∈S):¬G.Adj i j:=by
  intro ed
  exact tri {k,i,j} (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ed⟩)
 by_cases big:target≤ D
 · have dp:0<D:=by linarith
   let c:ℝ:=target/D
   let x:V→ℝ:=fun i=>if i∈S then c*w i else 0
   have c0:0≤ c:=div_nonneg tp.le dp.le
   have c1:c≤1:=(div_le_one₀ dp).mpr big
   refine ⟨x,?_ ,?_ ,?_⟩
   · intro i;by_cases h:i∈S
     · simp[x,h,mul_nonneg c0 (nn i),mul_le_of_le_one_left (nn i) c1]
     · simp[x,h,nn i]
   · unfold x;rw[←sum_filter,←mul_sum]
     have eq:univ.filter (fun i:V=>i∈S)=S:=by ext i;simp
     rw[eq,dm];exact div_mul_cancel₀ _ dp.ne'
   · have zero:(∑i:V,∑j:V,if G.Adj i j then x i*x j else 0)=0:=by
      apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
      by_cases a:i∈S <;>by_cases b:j∈S <;>simp[x,a,b,ind]
     rw[zero];positivity
 · have dp:0<T-D:=by dsimp only[T];linarith
   let t:= (target-D)/(T-D)
   have t0:0≤ t:=div_nonneg (by linarith) dp.le
   have t1:t≤1:= (div_le_one₀ dp).mpr (by dsimp only[T];linarith)
   let x:V→ℝ:=fun i=>if i∈S then w i else t*w i
   have tsum:t*(T-D)=target-D:=by dsimp only[t];field_simp
   have boundScalar:t*D*T≤ r^2:=by
    have mul:=mul_le_mul_of_nonneg_right hq non
    have sq:=mul_nonneg pos.le (sq_nonneg (D-r))
    have hh:D*(target-D)*T≤ r^2*(T-D):=by dsimp only[T]at *;nlinarith only[mul,sq]
    unfold t
    rw[show ((target-D)/(T-D))*D*T=D*(target-D)*T/(T-D) by ring]
    exact (div_le_iff₀ dp).mpr hh
   refine ⟨x,?_ ,?_ ,?_⟩
   · intro i;by_cases h:i∈S <;>simp[x,h,nn,mul_nonneg t0 (nn i),mul_le_of_le_one_left (nn i) t1]
   · rw[←sum_add_sum_compl S x]
     have f1:(∑i∈S,x i)=D:=by
      rw[←dm];apply sum_congr rfl;intro i hi;simp[x,hi]
     have f2:(∑i∈Sᶜ,x i)=t*(∑i∈Sᶜ,w i):=by
      rw[mul_sum];apply sum_congr rfl;intro i hi;simp[x,mem_compl.mp hi]
     rw[f1,f2]
     have hz:(∑i∈Sᶜ,w i)=T-D:=by
      have q:=sum_add_sum_compl S w;rw[dm]at q;change D+_ =T at q;linarith
     rw[hz];linarith only[tsum]
   · have qle:(∑i,∑j,if G.Adj i j then x i*x j else 0)≤ t*(∑i,∑j,if G.Adj i j then w i*w j else 0):=by
      simp only[mul_sum];apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
      by_cases e:G.Adj i j
      · by_cases s:i∈S <;>by_cases r:j∈S
        · exact False.elim (ind i s j r e)
        · simp[x,s,r,e];nlinarith only
        · simp[x,s,r,e];nlinarith only
        · simp only[x,s,r,if_false,e,if_true];nlinarith only[mul_le_mul_of_nonneg_right (show t*t≤ t by nlinarith only[mul_nonneg t0 (sub_nonneg.mpr t1)]) (mul_nonneg (nn i) (nn j))]
      · simp[e]
     have h:=mul_le_mul_of_nonneg_left total t0
     nlinarith only[qle,h,boundScalar]

theorem sparseOfAnticomplete {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (u v:V→ℝ)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)(box:∀i,u i+v i≤1)
 (ind:∀i j,G.Adj i j→ u i*u j=0)(anti:∀i j,G.Adj i j→ u i*v j=0)
 (condition:2*(Fintype.card V:ℝ)^2≤5*(∑i,v i)*(10*(∑i,u i)-(Fintype.card V:ℝ))):
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let N:ℝ:=Fintype.card V
 let a:=∑i,u i
 let c:=∑i,v i
 have finish (x:V→ℝ)(b:∀i,0≤ x i∧x i≤1)(sz:(∑i,x i)=N/2)
  (pay:25*(∑i,∑j,if G.Adj i j then x i*x j else 0)≤ N^2):
  ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  obtain ⟨S,ss,cost⟩:=ErdosRealRounding.round_to G x (N^2/50) (by positivity) b (by linarith) (by linarith only[pay])
  refine ⟨S,ss,?_⟩
  have q:50*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ N^2:=by linarith only[cost]
  dsimp only[N]at q;exact_mod_cast q
 by_cases zero:N=0
 · exact finish (fun _=>0) (fun _=>by norm_num) (by simp[zero]) (by simp[zero])
 have np:0<N:=lt_of_le_of_ne (by dsimp only[N];positivity) (Ne.symm zero)
 have ub (i):u i≤1:=by linarith only[box i,vn i]
 by_cases big:N/2≤ a
 · have ap:0<a:=by linarith
   let z:=N/(2*a)
   have z0:0≤ z:=by dsimp only[z];positivity
   have z1:z≤1:=(div_le_one₀ (by positivity)).mpr (by linarith)
   let x:V→ℝ:=fun i=>z*u i
   refine finish x (fun i=>⟨mul_nonneg z0 (un i),(mul_le_of_le_one_left (un i) z1).trans (ub i)⟩) ?_ ?_
   · dsimp only[x];rw[←mul_sum];change z*a=N/2;dsimp only[z];field_simp
   · have q:(∑i,∑j,if G.Adj i j then x i*x j else 0)=0:=by
      apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
      by_cases e:G.Adj i j
      · simp only[e,if_true,x];have h:=ind i j e;nlinarith only[congrArg (fun r:ℝ=>z*z*r) h]
      · simp[e]
     rw[q,mul_zero];positivity
 let d:=N/2-a
 let r:=N/5
 have dpos:0<d:=by dsimp only[d];linarith
 have cnon:0≤ c:=sum_nonneg fun i _=>vn i
 have sc:0<c*(a-N/10):=by change 2*N^2≤5*c*(10*a-N) at condition;nlinarith only[condition,sq_pos_of_pos np]
 have cp:0<c:=by
  by_contra! h
  have z:c=0:=le_antisymm h cnon
  rw[z,zero_mul]at sc;exact lt_irrefl _ sc
 have ap:0<a-N/10:=by by_contra! h;exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos cnon h)) sc
 have dc:d≤ c:=by
  by_contra! nb
  have mul:=mul_lt_mul_of_pos_right nb ap
  have sq:=sq_nonneg (a-3*N/10)
  dsimp only[d]at mul;change 2*N^2≤5*c*(10*a-N) at condition;nlinarith only[condition,mul,sq]
 have hq:d*c+r^2≤2*r*c:=by dsimp only[d,r];change 2*N^2≤5*c*(10*a-N) at condition;nlinarith only[condition]
 obtain ⟨y,yb,ym,yc⟩:=weightedFill G tri v vn cp d r dpos dc hq
 let x:V→ℝ:=fun i=>u i+y i
 have uny (i j)(e:G.Adj i j):u i*y j=0:=by
  rcases mul_eq_zero.mp (anti i j e) with z|z
  · simp[z]
  · have yz:y j=0:=le_antisymm (by simpa only[z] using (yb j).2) (yb j).1
    rw[yz,mul_zero]
 have eq:(∑i,∑j,if G.Adj i j then x i*x j else 0)=(∑i,∑j,if G.Adj i j then y i*y j else 0):=by
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases e:G.Adj i j
  · simp only[e,if_true,x];nlinarith only[ind i j e,uny i j e,uny j i e.symm]
  · simp[e]
 refine finish x (fun i=>⟨add_nonneg (un i) (yb i).1,by dsimp only[x];linarith only[box i,(yb i).2]⟩) ?_ ?_
 · dsimp only[x];rw[sum_add_distrib,ym];change a+d=N/2;dsimp only[d];ring
 · rw[eq];dsimp only[r]at yc;nlinarith only[yc]

theorem independentProfile {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (bad:∀S:Set V,2*S.ncard+1≥Fintype.card V→(Fintype.card V)^2<50*(G.induce S).edgeSet.ncard)
 (I:Set V)(hind:G.IsIndepSet I)(a:ℝ)(an:0≤ a)(ac:a≤(I.ncard:ℝ)):
 5*((Fintype.card V:ℝ)-(({v|∃u∈I,G.Adj u v}:Set V).ncard:ℝ)-a)*(10*a-(Fintype.card V:ℝ))<2*(Fintype.card V:ℝ)^2:=by
 classical
 let N:ℝ:=Fintype.card V
 let B:Finset V:=univ.filter (fun v=>∃u∈I,G.Adj u v)
 let J:=Bᶜ
 have inc:∀u∈I,u∈J:=by
  intro u hu;apply mem_compl.mpr;intro hb
  obtain ⟨v,hv,ed⟩:=(mem_filter.mp hb).2
  exact hind hv hu ed.ne ed
 have bb:B.card=({v|∃u∈I,G.Adj u v}:Set V).ncard:=by
  have eq:(B:Set V)={v|∃u∈I,G.Adj u v}:=by ext v;simp[B]
  rw[←eq,Set.ncard_coe_finset]
 let f:ℝ:=a/(I.ncard:ℝ)
 have f0:0≤ f:=div_nonneg an (by positivity)
 have f1:f≤1:=by
  by_cases hz:I.ncard=0
  · simp[f,hz]
  · exact (div_le_one₀ (by exact_mod_cast Nat.pos_of_ne_zero hz)).mpr ac
 let u:V→ℝ:=fun i=>if i∈I then f else 0
 let v:V→ℝ:=fun i=>(if i∈J then 1 else 0)-u i
 have un (i):0≤ u i:=by by_cases h:i∈I <;>simp[u,h,f0]
 have vn (i):0≤ v i:=by
  by_cases h:i∈I
  · simp[v,u,h,inc i h,f1]
  · simp[v,u,h];split <;>norm_num
 have box (i):u i+v i≤1:=by dsimp only[v];rw[add_sub_cancel];split <;>norm_num
 have ind (i j)(e:G.Adj i j):u i*u j=0:=by
  by_cases h:i∈I <;>by_cases q:j∈I <;>simp[u,h,q]
  exact False.elim (hind h q e.ne e)
 have cross (i j)(e:G.Adj i j):u i*v j=0:=by
  by_cases h:i∈I
  · have b:j∈B:=mem_filter.mpr ⟨mem_univ _,i,h,e⟩
    have cj:j∉J:=fun q=>mem_compl.mp q b
    have ij:j∉I:=fun q=>hind h q e.ne e
    simp[u,v,h,cj,ij]
  · simp[u,h]
 have um:(∑i,u i)=a:=by
  unfold u;rw[←sum_filter]
  have eq:univ.filter (fun i:V=>i∈I)=I.toFinset:=by ext i;simp
  rw[eq];simp only[sum_const,nsmul_eq_mul,←Set.ncard_eq_toFinset_card']
  change (I.ncard:ℝ)*f=a
  by_cases hz:I.ncard=0
  · have z:a=0:=le_antisymm (by simpa[hz]using ac) an
    simp[hz,z]
  · dsimp only[f];field_simp
 have vm:(∑i,v i)=N-(B.card:ℝ)-a:=by
  unfold v;rw[sum_sub_distrib,um,←sum_filter]
  have eq:univ.filter (fun i:V=>i∈J)=J:=by ext i;simp
  rw[eq];simp only[sum_const,nsmul_eq_mul,mul_one,J,card_compl]
  have hbcard:B.card≤ Fintype.card V:=card_le_univ B
  rw[Nat.cast_sub hbcard]
 by_contra! h
 rw[←bb]at h
 obtain ⟨S,sz,pay⟩:=sparseOfAnticomplete G tri u v un vn box ind cross (by rw[um,vm];exact h)
 exact (not_lt_of_ge pay) (bad (S:Set V) (by rw[Set.ncard_coe_finset,sz];omega))
end GraphAnti29

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R4.H2 := by
 intro small large V _ G hn hd hu halpha hc4 hc5 h2k2 hmin hI oldexpand bad tri
 classical
 have prof (I:Set V)(hi:G.IsIndepSet I)(a:ℝ)(an:0≤ a)(ac:a≤(I.ncard:ℝ)):
  5*((Fintype.card V:ℝ)-(({v|∃u∈I,G.Adj u v}:Set V).ncard:ℝ)-a)*(10*a-(Fintype.card V:ℝ))<2*(Fintype.card V:ℝ)^2:=
  GraphAnti29.independentProfile G tri bad I hi a an ac
 have contraS (sol:∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2):False:=by
  obtain ⟨S,sz,pay⟩:=sol
  exact (not_lt_of_ge pay) (bad (S:Set V) (by rw[Set.ncard_coe_finset,sz];omega))
 by_cases h:∀I:Set V,G.IsIndepSet I→10*I.ncard<3*Fintype.card V
 · exact contraS (small V G tri hn hd hu halpha hc4 hc5 h2k2 hmin hI prof h)
 · push_neg at h
   have new (I:Set V)(hi:G.IsIndepSet I)(big:3*Fintype.card V≤10*I.ncard):
     Fintype.card V<2*({v|∃u∈I,G.Adj u v}:Set V).ncard:=by
    let N:ℝ:=Fintype.card V
    have np:0<N:=by dsimp only[N];exact_mod_cast (show 0<Fintype.card V by omega)
    have rr:3*N≤10*(I.ncard:ℝ):=by dsimp only[N];exact_mod_cast big
    have b:=prof I hi (3*N/10) (by positivity) (by linarith)
    by_contra! q
    have qq:2*((({v|∃u∈I,G.Adj u v}:Set V).ncard:ℕ):ℝ)≤ N:=by dsimp only[N];exact_mod_cast q
    have c:0≤ N/2-(({v|∃u∈I,G.Adj u v}:Set V).ncard:ℝ):=by linarith
    have p:=mul_nonneg np.le c
    nlinarith only[b,p]
   exact contraS (large V G tri hn hd hu halpha hc4 hc5 h2k2 hmin hI prof h new)
end OMA.R_Erdos128_erdos_128_R2_H3_R4_H2_R7
