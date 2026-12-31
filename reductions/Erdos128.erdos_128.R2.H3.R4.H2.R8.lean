import OMAReductions.R_Erdos128_erdos_128_R2_H3_R4
import Mathlib
/-! An explicit quantitative pentagon-density obstruction, independent of graph-removal machinery.
Every finite triangle-free graph with ordered pentagon homomorphism count at most
n^5 / 23328000000 has an actual sparse half. The proof uses the two local half policies:
when the second-neighbourhood induced graph of a maximum-degree vertex has at most
n²/256 edges, a sparse half of cost at most n²/60 exists. For a top quantile vertex
remove edges of strictly higher-degree vertices except edges to this vertex (n²/900),
then light contacts into its neighbourhood (n²/450). The total n²/300 added-edge
budget exactly fills the gap from 1/60 to 1/50. In a counterexample the remaining
second-neighbourhood has more than n²/256 edges; ordered endpoints and heavy contact
choices inject into rooted pentagons. The top degree quantile has size floor(n/900)+1.
The merged @iskamag R2 already proves the unquantified pentagon-free case;
this is a stronger explicit elementary density threshold. Credit @damred,
@bigdegenenergy and @iskamag for earlier rounding and edge-count infrastructure.
No unrestricted sparse-half claim. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R4_H2_R8
open SimpleGraph Finset

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 12 ≤ Fintype.card V →
 73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
 500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
 (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
 (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
 (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
 (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
 (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
 (∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V ≤ 5*I.ncard) →
 (∀ I : Set V, G.IsIndepSet I → Fintype.card V ≤ 5*I.ncard → 2*Fintype.card V < 5*({v | ∃ u ∈ I, G.Adj u v} : Set V).ncard) →
 Fintype.card V^5<23328000000*({p:V×V×V×V×V|G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}:Set (V×V×V×V×V)).ncard →
 (∀I:Set V,G.IsIndepSet I→10*I.ncard<3*Fintype.card V) →
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 12 ≤ Fintype.card V →
 73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
 500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
 (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
 (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
 (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
 (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
 (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
 (∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V ≤ 5*I.ncard) →
 (∀ I : Set V, G.IsIndepSet I → Fintype.card V ≤ 5*I.ncard → 2*Fintype.card V < 5*({v | ∃ u ∈ I, G.Adj u v} : Set V).ncard) →
 Fintype.card V^5<23328000000*({p:V×V×V×V×V|G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}:Set (V×V×V×V×V)).ncard →
 (∃I:Set V,G.IsIndepSet I∧3*Fintype.card V≤10*I.ncard) →
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2
namespace ErdosCycleFrame
open Finset SimpleGraph
set_option maxHeartbeats 15000000 in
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
set_option maxHeartbeats 15000000 in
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
set_option maxHeartbeats 15000000 in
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
set_option maxHeartbeats 15000000 in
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


namespace LocalRootSparse29
open Finset SimpleGraph
open scoped Classical
set_option maxHeartbeats 15000000 in
theorem fiberSum {V:Type} [Fintype V] :
 let Fib (f:V→ Fin 3)(i:Fin 3):Type:= {v:V//f v=i};
 ∀(f:V→ Fin 3)(z:V→ℝ), ∑u:V,z u=∑i,∑u:Fib f i,z u.val:=by
 intro Fib f z
 calc
  _=∑q:(Σ i,Fib f i),z q.2.val:=(Equiv.sum_comp (Equiv.sigmaFiberEquiv f) z).symm
  _=_:=Fintype.sum_sigma (fun q:(Σ i,Fib f i)=>z q.2.val)
set_option maxHeartbeats 15000000 in
theorem massLift {V:Type} [Fintype V] :
 let Fib (f:V→ Fin 3)(i:Fin 3):Type:= {v:V//f v=i};
 let weight (f:V→ Fin 3)(i:Fin 3):ℝ:=Fintype.card (Fib f i);
 ∀(f:V→ Fin 3)(z:Fin 3→ℝ), ∑u:V,z (f u)=∑i,weight f i*z i:=by
 intro Fib weight f z
 rw[fiberSum f];apply sum_congr rfl;intro i _
 calc
  _=∑u:Fib f i,z i:=by apply sum_congr rfl;intro u _;rw[u.2]
  _=_:=by simp[weight,nsmul_eq_mul]
set_option maxHeartbeats 15000000 in
theorem weightSum {V:Type} [Fintype V] :
 let Fib (f:V→ Fin 3)(i:Fin 3):Type:= {v:V//f v=i};
 let weight (f:V→ Fin 3)(i:Fin 3):ℝ:=Fintype.card (Fib f i);
 ∀(f:V→ Fin 3), ∑i,weight f i=(Fintype.card V:ℝ):=by
 intro Fib weight f
 have e:=massLift f (fun _=>1)
 simpa using e.symm
set_option maxHeartbeats 15000000 in
theorem liftCost {V:Type} [Fintype V] (G:SimpleGraph V)(f:V→Fin 3)(z:Fin 3→ℝ):
 let Fib(i:Fin 3):Type:={v:V//f v=i}
 let E(i j:Fin 3):ℝ:=∑u:Fib i,∑v:Fib j,if G.Adj u.val v.val then 1 else 0
 (∑u:V,∑v:V,if G.Adj u v then z (f u)*z (f v) else 0)=∑i,∑j,E i j*z i*z j:=by
 intro Fib E
 rw[fiberSum f]
 calc
  _=∑i,∑u:Fib i,∑j,∑v:Fib j,if G.Adj u.val v.val then z i*z j else 0:=by
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro u _
   rw[fiberSum f];apply sum_congr rfl;intro j _;apply sum_congr rfl;intro v _
   rw[u.2,v.2]
  _=∑i,∑j,∑u:Fib i,∑v:Fib j,if G.Adj u.val v.val then z i*z j else 0:=by
   apply sum_congr rfl;intro i _;rw[sum_comm]
  _=_:=by
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
   have e:∀u:Fib i,∀v:Fib j,(if G.Adj u.val v.val then z i*z j else 0)=(if G.Adj u.val v.val then (1:ℝ) else 0)*(z i*z j):=by
    intro u v;split_ifs <;>ring
   simp_rw[e,←sum_mul]
   dsimp only[E];ring
set_option maxHeartbeats 15000000 in
theorem no5root {V:Type}(G:SimpleGraph V)(tri:G.CliqueFree 3)(v:V)
 (no5:∀u a b w:V,[v,u,a,b,w].Nodup→¬(G.Adj v u∧G.Adj u a∧G.Adj a b∧G.Adj b w∧G.Adj w v)):
 G.IsIndepSet {a|∃u,G.Adj v u∧G.Adj u a}:=by
 intro a ha b hb ne ed
 obtain ⟨u,vu,ua⟩:=ha;obtain ⟨w,vw,wb⟩:=hb
 have no3 (p q r:V)(pq:G.Adj p q)(qr:G.Adj q r)(rp:G.Adj r p):False:=
  tri {p,q,r} (is3Clique_triple_iff.mpr ⟨pq,rp.symm,qr⟩)
 have nd:[v,u,a,b,w].Nodup:=by
  simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,and_true,not_or,List.nodup_nil]
  refine ⟨⟨vu.ne,?_,?_,vw.ne⟩,⟨ua.ne,?_,?_⟩,⟨ed.ne,?_⟩,wb.ne.symm⟩
  · intro h;subst a;exact no3 v w b vw wb ed.symm
  · intro h;subst b;exact no3 v u a vu ua ed
  · intro h;subst b;exact no3 v w u vw wb vu.symm
  · intro h;subst w;exact no3 u a b ua ed wb.symm
  · intro h;subst w;exact no3 v u a vu ua vw.symm
 exact no5 u a b w nd ⟨vu,ua,ed,wb.symm,vw.symm⟩
-- Two scalar half policies, valid without normalization or any assumption on density.
set_option maxHeartbeats 15000000 in
theorem cheap (N a b c E z w:ℝ)
 (_n:0≤N)(_an:0≤a)(_bn:0≤b)(cn:0<c)(part:a+b+c=N)
 (smallA:a<N/2)(smallB:b<N/2)(_zn:0≤z)(_wn:0≤w)(Ebound:E+2*z≤a*c):
 let x:=N/2-a
 let y:=N/2-b
 z*(x/c)^2≤x^2*(a*y+w)/c^2 ∨ w+E*(y/c)+z*(y/c)^2≤x^2*(a*y+w)/c^2:=by
 intro x y
 have xp:0<x:=by dsimp only[x];linarith
 have yp:0<y:=by dsimp only[y];linarith
 have eq:x+y=c:=by dsimp only[x,y];linarith
 by_cases h:z≤a*y+w
 · left
   rw[div_pow,←mul_div_assoc]
   exact (div_le_div_iff_of_pos_right (sq_pos_of_pos cn)).mpr (by nlinarith only[mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)])
 · right
   have q:0≤y/c:=div_nonneg yp.le cn.le
   have le:E*(y/c)≤(a*c-2*z)*(y/c):=mul_le_mul_of_nonneg_right (by linarith) q
   have key:w+(a*c-2*z)*(y/c)+z*(y/c)^2≤x^2*(a*y+w)/c^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos cn)).mpr
    have ident:(w+(a*c-2*z)*(y/c)+z*(y/c)^2)*c^2=(w+a*y)*c^2-z*y*(2*c-y):=by field_simp [cn.ne'];ring
    rw[ident]
    have rem:0≤(z-(a*y+w))*y*(2*x+y):=mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) yp.le) (by linarith)
    rw[←eq]
    nlinarith only[rem]
   linarith only[le,key]
set_option maxHeartbeats 15000000 in
theorem gap (N a x y c w:ℝ)(_n:0≤N)(_an:0≤a)(xn:0≤x)(yn:0≤y)(cn:0<c)
 (ax:a+x=N/2)(cy:c=x+y)(ww:512*w≤7*N^2):
 x^2*(a*y+w)/c^2≤N^2/50:=by
 have p:a*x≤N^2/16:=by nlinarith only[sq_nonneg (a-x),congrArg (fun z:ℝ=>z^2) ax]
 have z1:0≤(N^2/16-a*x)*x*y:=mul_nonneg (mul_nonneg (sub_nonneg.mpr p) xn) yn
 have z2:0≤(7*N^2/512-w)*x^2:=mul_nonneg (by linarith) (sq_nonneg x)
 have z3:0≤N^2*(y-9*x/16)^2/50:=by positivity
 apply (div_le_iff₀ (sq_pos_of_pos cn)).mpr
 rw[cy]
 nlinarith only[z1,z2,z3]
set_option maxHeartbeats 15000000 in
theorem zeroGap (N a x y c:ℝ)(_an:0≤a)(xn:0≤x)(yn:0≤y)(cn:0<c)
 (ax:a+x=N/2)(cy:c=x+y):
 x^2*(a*y+0)/c^2≤N^2/64:=by
 have p:a*x≤N^2/16:=by nlinarith only[sq_nonneg (a-x),congrArg (fun z:ℝ=>z^2) ax]
 have z1:0≤(N^2/16-a*x)*x*y:=mul_nonneg (mul_nonneg (sub_nonneg.mpr p) xn) yn
 have z2:0≤N^2*(x-y)^2/64:=by positivity
 apply (div_le_iff₀ (sq_pos_of_pos cn)).mpr
 rw[cy]
 nlinarith only[z1,z2]
set_option maxHeartbeats 15000000 in
theorem degreeSum {V:Type}[Fintype V](G:SimpleGraph V)(u:V):
 (∑v:V,if G.Adj u v then (1:ℝ) else 0)=((G.neighborSet u).ncard:ℝ):=by
 classical
 rw[←sum_filter]
 have eq:univ.filter (G.Adj u)=(G.neighborSet u).toFinset:=by ext v;simp
 rw[eq];simp only[sum_const,nsmul_eq_mul,mul_one,←Set.ncard_eq_toFinset_card']
set_option maxHeartbeats 15000000 in
theorem edgeCount {V:Type}[Fintype V](G:SimpleGraph V)(B:Set V):
 (∑u:B,∑v:B,if G.Adj u.val v.val then (1:ℝ) else 0)=2*((G.induce B).edgeSet.ncard:ℝ):=by
 classical
 let H:=G.induce B
 have he:∀u:B,(∑v:B,if G.Adj u.val v.val then (1:ℝ) else 0)=(H.degree u:ℝ):=by
  intro u
  change (∑v:B,if H.Adj u v then (1:ℝ) else 0)=_
  have q:=degreeSum H u
  have t:(H.neighborSet u).ncard=H.degree u:=by rw[←SimpleGraph.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card];rfl
  rw[t]at q;exact q
 rw[sum_congr rfl (fun u _=>he u),←Nat.cast_sum,SimpleGraph.sum_degrees_eq_twice_card_edges]
 simp only[Nat.cast_mul,Nat.cast_ofNat,SimpleGraph.edgeFinset,←Set.ncard_eq_toFinset_card',H]
set_option maxHeartbeats 15000000 in
theorem actual {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (v:V)(max:∀u,(G.neighborSet u).ncard≤(G.neighborSet v).ncard)
 (L:ℝ)(Ln:0≤L)
 (B:Set V)(be:B={b|∃u,G.Adj v u∧G.Adj u b})
 (w:ℝ)(wn:0≤w)(we:w=((G.induce B).edgeSet.ncard:ℝ))(wL:w≤L)
 (scalar:∀ a b c:ℝ,0≤a→0≤b→0<c→a+b+c=(Fintype.card V:ℝ)→a<(Fintype.card V:ℝ)/2→b<(Fintype.card V:ℝ)/2→
  ((Fintype.card V:ℝ)/2-a)^2*(a*((Fintype.card V:ℝ)/2-b)+w)/c^2≤L):
 ∃S:Finset V,S.card=Fintype.card V/2∧((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤L:=by
 classical
 let N:ℝ:=Fintype.card V
 let f(u:V):Fin 3:=if G.Adj v u then 0 else if u∈B then 1 else 2
 let Fib(i:Fin 3):Type:={u:V//f u=i}
 let m(i:Fin 3):ℝ:=Fintype.card (Fib i)
 let E(i j:Fin 3):ℝ:=∑u:Fib i,∑r:Fib j,if G.Adj u.val r.val then 1 else 0
 let a:=m 0;let b:=m 1;let c:=m 2
 have no3(p q r:V)(pq:G.Adj p q)(qr:G.Adj q r)(rp:G.Adj r p):False:=
  tri {p,q,r} (is3Clique_triple_iff.mpr ⟨pq,rp.symm,qr⟩)
 have bdisj(u:V)(hu:u∈B):¬G.Adj v u:=by
  rw[be]at hu
  obtain ⟨r,vr,ru⟩:=hu
  intro vu;exact no3 v r u vr ru vu.symm
 have f0(u:V):f u=0↔G.Adj v u:=by
  by_cases h:G.Adj v u
  · simp[f,h]
  · simp[f,h]
    split <;> decide
 have f1(u:V):f u=1↔u∈B:=by
  by_cases hu:u∈B
  · simp[f,hu,bdisj u hu]
  · by_cases hv:G.Adj v u <;> simp[f,hu,hv]
 have e0:E 0 0=0:=by
  apply sum_eq_zero;intro u _
  apply sum_eq_zero;intro r _
  have no:¬G.Adj u.val r.val:=fun h=>no3 v u.val r.val ((f0 _).mp u.2) h ((f0 _).mp r.2).symm
  simp[no]
 have e2:E 0 2=0:=by
  apply sum_eq_zero;intro u _
  apply sum_eq_zero;intro r _
  have no:¬G.Adj u.val r.val:=by
   intro ed
   have h:r.val∈B:=by rw[be];exact ⟨u.val,(f0 _).mp u.2,ed⟩
   have q: (1:Fin 3)=2:=((f1 _).mpr h).symm.trans r.2
   exact (by decide : (1:Fin 3)≠2) q
  simp[no]
 have es(i j:Fin 3):E i j=E j i:=by
  dsimp only[E];rw[sum_comm]
  apply sum_congr rfl;intro r _;apply sum_congr rfl;intro u _
  by_cases he:G.Adj u.val r.val
  · simp[he,he.symm]
  · have hn:¬G.Adj r.val u.val:=fun q=>he q.symm
    simp[he,hn]
 have e20:E 2 0=0:=(es 2 0).trans e2
 have ea:a=(G.neighborSet v).ncard:=by
  dsimp only[a,m,Fib]
  have eq:({u:V|f u=0}:Set V)=G.neighborSet v:=by ext u;exact f0 u
  have h:Fintype.card {u:V//f u=0}=(G.neighborSet v).ncard:=by
   rw[←eq,←Nat.card_eq_fintype_card]
   exact Nat.card_coe_set_eq _
  exact_mod_cast h
 have ew:E 1 1=2*w:=by
  let e:Fib 1 ≃ B:=
   ⟨fun u=>⟨u.val,(f1 _).mp u.2⟩,fun u=>⟨u.val,(f1 _).mpr u.2⟩,fun _=>rfl,fun _=>rfl⟩
  rw[we,←edgeCount G B]
  dsimp only[E]
  rw[←Equiv.sum_comp e (fun u:B=>∑r:B,if G.Adj u.val r.val then (1:ℝ) else 0)]
  apply sum_congr rfl;intro u _
  rw[←Equiv.sum_comp e (fun r:B=>if G.Adj (e u).val r.val then (1:ℝ) else 0)]
  rfl
 have edeg:E 2 1+E 2 2≤a*c:=by
  have eq:E 2 0+E 2 1+E 2 2=(∑u:Fib 2,∑r:V,if G.Adj u.val r then (1:ℝ) else 0):=by
   simp_rw [fiberSum f,Fin.sum_univ_three]
   dsimp only[E];rw[sum_add_distrib,sum_add_distrib]
  have bd:(∑u:Fib 2,∑r:V,if G.Adj u.val r then (1:ℝ) else 0)≤∑_u:Fib 2,a:=by
   apply sum_le_sum;intro u _
   rw[degreeSum,ea];exact_mod_cast max u.val
  rw[←eq,e20,zero_add]at bd
  simpa only[sum_const,card_univ,nsmul_eq_mul,c,m,mul_comm]using bd
 have part:a+b+c=N:=by
  have h:=weightSum f
  simpa only[Fin.sum_univ_three]using h
 have an:0≤a:=by dsimp[a,m];positivity
 have bn:0≤b:=by dsimp[b,m];positivity
 have cn:0≤c:=by dsimp[c,m];positivity
 have En(i j:Fin 3):0≤E i j:=by dsimp only[E];apply sum_nonneg;intro u _;apply sum_nonneg;intro r _;split_ifs <;>norm_num
 have run(z:Fin 3→ℝ)(zb:∀i,0≤z i∧z i≤1)(zm:a*z 0+b*z 1+c*z 2≥N/2)
  (zc:∑i,∑j,E i j*z i*z j≤2*L):
  ∃S:Finset V,S.card=Fintype.card V/2∧((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤L:=by
  apply ErdosRealRounding.round_to G (fun u=>z (f u)) L Ln (fun u=>zb (f u))
  · rw[massLift f,Fin.sum_univ_three];linarith only[zm]
  · exact (liftCost G f z).trans_le zc
 by_cases bigA:N/2≤a
 · apply run ![1,0,0]
   · intro i;fin_cases i <;> norm_num
   · simpa using bigA
   · simp [Fin.sum_univ_three,e0,Ln]
 by_cases bigB:N/2≤b
 · apply run ![0,1,0]
   · intro i;fin_cases i <;> norm_num
   · simpa using bigB
   · simpa[Fin.sum_univ_three,ew]using (show 2*w≤2*L by linarith)
 have ac:a<N/2:=lt_of_not_ge bigA
 have bc:b<N/2:=lt_of_not_ge bigB
 have cp:0<c:=by linarith
 let x:=N/2-a
 let y:=N/2-b
 have x0:0≤x:=by dsimp[x];linarith
 have y0:0≤y:=by dsimp[y];linarith
 have x1:x≤c:=by dsimp[x];linarith
 have y1:y≤c:=by dsimp[y];linarith
 let z:=E 2 2/2
 have zn:0≤z:=div_nonneg (En 2 2) (by norm_num)
 have ze:2*z=E 2 2:=by dsimp[z];ring
 have hE:E 2 1+2*z≤a*c:=by rwa[ze]
 have h:=cheap N a b c (E 2 1) z w (by positivity) an bn cp part ac bc zn wn hE
 have sc:=scalar a b c an bn cp part ac bc
 rcases h with h|h
 · have pay:z*(x/c)^2≤L:=h.trans sc
   apply run ![1,0,x/c]
   · intro i;fin_cases i <;> norm_num
     exact ⟨div_nonneg x0 cp.le,(div_le_one₀ cp).mpr x1⟩
   · simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,mul_one,mul_zero,add_zero]
     have h:c*(x/c)=x:=by field_simp
     change a+c*(x/c)≥N/2
     rw[h];dsimp[x];linarith
   · simp only[Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,e0,e2,e20,mul_zero,zero_mul,mul_one,zero_add,add_zero]
     change E 2 2*(x/c)*(x/c)≤2*L
     rw[←ze];nlinarith only[pay]
 · have pay:w+E 2 1*(y/c)+z*(y/c)^2≤L:=h.trans sc
   apply run ![0,1,y/c]
   · intro i;fin_cases i <;> norm_num
     exact ⟨div_nonneg y0 cp.le,(div_le_one₀ cp).mpr y1⟩
   · simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,mul_one,mul_zero,zero_add]
     have h:c*(y/c)=y:=by field_simp
     change b+c*(y/c)≥N/2
     rw[h];dsimp[y];linarith
   · simp only[Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,mul_zero,zero_mul,mul_one,zero_add,add_zero,ew,es 1 2]
     change 2*w+E 2 1*(y/c)+(E 2 1*(y/c)+E 2 2*(y/c)*(y/c))≤2*L
     rw[←ze];nlinarith only[pay]
set_option maxHeartbeats 15000000 in
theorem localGap {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (v:V)(max:∀u,(G.neighborSet u).ncard≤(G.neighborSet v).ncard)
 (small:512*(G.induce {b|∃u,G.Adj v u∧G.Adj u b}).edgeSet.ncard≤7*Fintype.card V^2):
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
 let B:Set V:={b|∃u,G.Adj v u∧G.Adj u b}
 let N:ℝ:=Fintype.card V
 let w:ℝ:=(G.induce B).edgeSet.ncard
 have hw:512*w≤7*N^2:=by dsimp[N,w,B];exact_mod_cast small
 obtain ⟨S,sz,pay⟩:=actual G tri v max (N^2/50) (by positivity) B rfl w (by positivity) rfl (by nlinarith only[hw,sq_nonneg N])
  (fun a b c an bn cp part ac bc=>gap N a (N/2-a) (N/2-b) c w (by positivity) an (by linarith) (by linarith) cp (by ring) (by linarith) hw)
 refine ⟨S,sz,?_⟩
 have z:50*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤N^2:=by linarith
 dsimp[N]at z;exact_mod_cast z
set_option maxHeartbeats 15000000 in
theorem localZero {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (v:V)(max:∀u,(G.neighborSet u).ncard≤(G.neighborSet v).ncard)
 (zero:(G.induce {b|∃u,G.Adj v u∧G.Adj u b}).edgeSet.ncard=0):
 ∃S:Finset V,S.card=Fintype.card V/2∧64*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
 let B:Set V:={b|∃u,G.Adj v u∧G.Adj u b}
 let N:ℝ:=Fintype.card V
 have we:0=((G.induce B).edgeSet.ncard:ℝ):=by rw[show (G.induce B).edgeSet.ncard=0 from zero];norm_num
 obtain ⟨S,sz,pay⟩:=actual G tri v max (N^2/64) (by positivity) B rfl 0 (by norm_num) we (by positivity)
  (fun a b c an bn cp part ac bc=>zeroGap N a (N/2-a) (N/2-b) c an (by linarith) (by linarith) cp (by ring) (by linarith))
 refine ⟨S,sz,?_⟩
 have z:64*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤N^2:=by linarith
 dsimp[N]at z;exact_mod_cast z
set_option maxHeartbeats 15000000 in
theorem localNoPentagon {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (v:V)(max:∀u,(G.neighborSet u).ncard≤(G.neighborSet v).ncard)
 (no5:∀u a b w:V,[v,u,a,b,w].Nodup→¬(G.Adj v u∧G.Adj u a∧G.Adj a b∧G.Adj b w∧G.Adj w v)):
 ∃S:Finset V,S.card=Fintype.card V/2∧64*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
 apply localZero G tri v max
 let B:Set V:={b|∃u,G.Adj v u∧G.Adj u b}
 have hind:=no5root G tri v no5
 have h:(G.induce B)=⊥:=SimpleGraph.eq_bot_iff_forall_not_adj.mpr (by
  intro u r ed
  change G.Adj u.val r.val at ed
  exact hind u.property r.property ed.ne ed)
 change (G.induce B).edgeSet.ncard=0
 rw[h,SimpleGraph.edgeSet_bot,Set.ncard_empty]
set_option maxHeartbeats 15000000 in
theorem pentagonFree {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (no5:∀v u a b w:V,[v,u,a,b,w].Nodup→¬(G.Adj v u∧G.Adj u a∧G.Adj a b∧G.Adj b w∧G.Adj w v)):
 ∃S:Finset V,S.card=Fintype.card V/2∧64*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
 classical
 by_cases h:(univ:Finset V).Nonempty
 · obtain ⟨v,_,max⟩:=exists_max_image (univ:Finset V) (fun u=>(G.neighborSet u).ncard) h
   exact localNoPentagon G tri v (fun u=>max u (mem_univ _)) (no5 v)
 · have n:Fintype.card V=0:=by
    rw[Finset.not_nonempty_iff_eq_empty]at h
    rw[←card_univ,h,card_empty]
   refine ⟨∅,by simp[n],?_⟩
   have q:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G (∅:Finset V)
   simp at q
   simp[q]
end LocalRootSparse29
namespace RootedPentagon60Opt29
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 15000000 in
theorem gap60 (N a x y c w:ℝ)(_n:0≤N)(_an:0≤a)(xn:0≤x)(yn:0≤y)(cn:0<c)
 (ax:a+x=N/2)(cy:c=x+y)(ww:256*w≤N^2):
 x^2*(a*y+w)/c^2≤N^2/60:=by
 have p:a*x≤N^2/16:=by nlinarith only[sq_nonneg (a-x),congrArg (fun z:ℝ=>z^2) ax]
 have z1:0≤(N^2/16-a*x)*x*y:=mul_nonneg (mul_nonneg (sub_nonneg.mpr p) xn) yn
 have z2:0≤(N^2/256-w)*x^2:=mul_nonneg (by linarith) (sq_nonneg x)
 have z3:0≤N^2*(y-7*x/8)^2/60:=by positivity
 apply (div_le_iff₀ (sq_pos_of_pos cn)).mpr
 rw[cy]
 nlinarith only[z1,z2,z3]
set_option maxHeartbeats 15000000 in
theorem local60 {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (v:V)(max:∀u,(G.neighborSet u).ncard≤(G.neighborSet v).ncard)
 (small:256*(G.induce {b|∃u,G.Adj v u∧G.Adj u b}).edgeSet.ncard≤Fintype.card V^2):
 ∃S:Finset V,S.card=Fintype.card V/2∧60*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
 let B:Set V:={b|∃u,G.Adj v u∧G.Adj u b}
 let N:ℝ:=Fintype.card V
 let w:ℝ:=(G.induce B).edgeSet.ncard
 have hw:256*w≤N^2:=by dsimp[N,w,B];exact_mod_cast small
 obtain ⟨S,sz,pay⟩:=LocalRootSparse29.actual G tri v max (N^2/60) (by positivity) B rfl w (by positivity) rfl (by nlinarith only[hw,sq_nonneg N])
  (fun a b c an bn cp part ac bc=>gap60 N a (N/2-a) (N/2-b) c w (by positivity) an (by linarith) (by linarith) cp (by ring) (by linarith) hw)
 refine ⟨S,sz,?_⟩
 have z:60*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤N^2:=by linarith
 dsimp[N]at z;exact_mod_cast z
set_option maxHeartbeats 15000000 in
theorem tinyDegree {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)
 (hd:∀u,450*(G.neighborSet u).ncard≤Fintype.card V):
 ∃S:Finset V,S.card=Fintype.card V/2∧60*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
 classical
 let N:ℝ:=Fintype.card V
 let x:V→ℝ:=fun _=>1/2
 have bd:∀u:V,(∑v:V,if G.Adj u v then x u*x v else 0)≤N/1800:=by
  intro u
  have eq:(∑v:V,if G.Adj u v then x u*x v else 0)=((∑v:V,if G.Adj u v then (1:ℝ) else 0))/4:=by
   rw[Finset.sum_div];apply sum_congr rfl;intro v _;by_cases h:G.Adj u v <;>norm_num[x,h]
  rw[eq,LocalRootSparse29.degreeSum]
  have z:450*((G.neighborSet u).ncard:ℝ)≤N:=by dsimp[N];exact_mod_cast hd u
  linarith
 have he:(∑u:V,∑v:V,if G.Adj u v then x u*x v else 0)≤N^2/1800:=by
  calc
   _≤∑_u:V,N/1800:=sum_le_sum (fun u _=>bd u)
   _=_:=by simp[N,nsmul_eq_mul];ring
 obtain ⟨S,sz,pay⟩:=ErdosRealRounding.round_to G x (N^2/60) (by positivity)
  (fun u=>by norm_num[x]) (by simp[x,nsmul_eq_mul,div_eq_mul_inv]) (by nlinarith only[he,sq_nonneg N])
 refine ⟨S,sz,?_⟩
 have z:60*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤N^2:=by linarith
 dsimp[N]at z;exact_mod_cast z
end RootedPentagon60Opt29
namespace RootedPentagonPruneOpt29
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 15000000 in
theorem rangeCard {X Y:Type*}[Fintype X](f:X→Y):(Set.range f).ncard≤Fintype.card X:=by
 classical
 rw[←Set.image_univ]
 exact (Set.ncard_image_le (f:=f) (s:=Set.univ)).trans (by simp[Nat.card_eq_fintype_card])
set_option maxHeartbeats 15000000 in
theorem removeCount {V:Type}[Fintype V](G H:SimpleGraph V)(U:Set V)
 (hit:∀x y,G.Adj x y→¬H.Adj x y→x∈U∨y∈U):
 (G.edgeSet\H.edgeSet).ncard≤U.ncard*Fintype.card V:=by
 classical
 let f:U×V→Sym2 V:=fun q=>s(q.1.val,q.2)
 have sub:G.edgeSet\H.edgeSet⊆Set.range f:=by
  intro e
  refine Sym2.inductionOn e ?_
  intro x y he
  have ed:G.Adj x y:=by simpa using he.1
  have no:¬H.Adj x y:=by simpa using he.2
  rcases hit x y ed no with h|h
  · exact ⟨(⟨x,h⟩,y),rfl⟩
  · exact ⟨(⟨y,h⟩,x),Sym2.eq_swap⟩
 have h:=(Set.ncard_le_ncard sub (Set.toFinite _)).trans (rangeCard f)
 rw[Fintype.card_prod,←Nat.card_eq_fintype_card (α:=U),Nat.card_coe_set_eq]at h
 exact h
set_option maxHeartbeats 15000000 in
theorem pruneHigh {V:Type}[Fintype V](G:SimpleGraph V)(v:V)(tri:G.CliqueFree 3):
 ∃H:SimpleGraph V,H≤G∧H.CliqueFree 3∧H.neighborSet v=G.neighborSet v∧
  (∀u,(H.neighborSet u).ncard≤(H.neighborSet v).ncard)∧
  (G.edgeSet\H.edgeSet).ncard≤({u|(G.neighborSet v).ncard<(G.neighborSet u).ncard}:Set V).ncard*Fintype.card V:=by
 classical
 let U:Set V:={u|(G.neighborSet v).ncard<(G.neighborSet u).ncard}
 let H : SimpleGraph V :=
  { Adj := fun x y => G.Adj x y ∧ (x = v ∨ y = v ∨ (x ∉ U ∧ y ∉ U))
    symm := ⟨by
      intro x y h
      rcases h with ⟨ed,p|p|⟨q,r⟩⟩
      · exact ⟨ed.symm,Or.inr (Or.inl p)⟩
      · exact ⟨ed.symm,Or.inl p⟩
      · exact ⟨ed.symm,Or.inr (Or.inr ⟨r,q⟩)⟩⟩
    loopless := ⟨fun x h => G.irrefl h.1⟩ }
 have le:H≤G:=fun _ _ h=>h.1
 have tr:H.CliqueFree 3:=fun s hs=>tri s (hs.mono le)
 have nv:H.neighborSet v=G.neighborSet v:=by
  ext u;exact ⟨fun h=>h.1,fun h=>⟨h,Or.inl rfl⟩⟩
 have mx(u:V):(H.neighborSet u).ncard≤(H.neighborSet v).ncard:=by
  rw[nv]
  by_cases hu:u∈U
  · have ne:u≠v:=by intro h;subst u;change (G.neighborSet v).ncard<(G.neighborSet v).ncard at hu;omega
    have sub:H.neighborSet u⊆({v}:Set V):=by
     intro w hw
     rcases hw.2 with z|z|z
     · exact False.elim (ne z)
     · exact z
     · exact False.elim (z.1 hu)
    have one:(H.neighborSet u).ncard≤1:=by simpa using Set.ncard_le_ncard sub (Set.toFinite _)
    by_cases h0:(H.neighborSet u).ncard=0
    · simp[h0]
    · have hpos:0<(H.neighborSet u).ncard:=Nat.pos_of_ne_zero h0
      obtain ⟨w,hw⟩:=(Set.ncard_pos (s:=H.neighborSet u) (Set.toFinite _)).mp hpos
      have eq:w=v:=sub hw
      subst w
      have h: u∈G.neighborSet v:=hw.1.symm
      have pos:0<(G.neighborSet v).ncard:=(Set.ncard_pos (s:=G.neighborSet v) (Set.toFinite _)).mpr ⟨u,h⟩
      omega
  · exact (Set.ncard_le_ncard (H.neighborSet_mono le u) (Set.toFinite _)).trans (Nat.le_of_not_gt hu)
 have rem:=removeCount G H U (by
  intro x y ed no
  by_contra! h
  exact no ⟨ed,Or.inr (Or.inr h)⟩)
 exact ⟨H,le,tr,nv,mx,rem⟩
set_option maxHeartbeats 15000000 in
theorem contactCard {V:Type}[Fintype V](G:SimpleGraph V)(v x:V):
 Fintype.card {u:V//G.Adj v u∧G.Adj u x}
 =({u|G.Adj v u∧G.Adj u x}:Set V).ncard:=by
 rw[←Nat.card_eq_fintype_card]
 exact Nat.card_coe_set_eq _
set_option maxHeartbeats 15000000 in
theorem lightCard {V:Type}[Fintype V](G:SimpleGraph V)(v:V):
 let P(x:V):=({u|G.Adj v u∧G.Adj u x}:Set V).ncard
 let L:Set V:={x|450*P x<Fintype.card V}
 450*Fintype.card {p:V×V//p.1∈L∧G.Adj v p.2∧G.Adj p.2 p.1}≤Fintype.card V^2:=by
 classical
 intro P L
 let F(x:L):Type:={u:V//G.Adj v u∧G.Adj u x.val}
 let e:{p:V×V//p.1∈L∧G.Adj v p.2∧G.Adj p.2 p.1}≃(Σx:L,F x):=
  ⟨fun p=>⟨⟨p.val.1,p.2.1⟩,⟨p.val.2,p.2.2⟩⟩,fun p=>⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩,
    fun _=>rfl,fun _=>rfl⟩
 rw[Fintype.card_congr e,Fintype.card_sigma,Finset.mul_sum]
 have h:∀x:L,450*Fintype.card (F x)≤Fintype.card V:=by
  intro x;rw[contactCard];exact Nat.le_of_lt x.property
 calc
  _≤∑_x:L,Fintype.card V:=sum_le_sum (fun x _=>h x)
  _=Fintype.card L*Fintype.card V:=by simp
  _≤Fintype.card V^2:=by
   rw[pow_two]
   exact Nat.mul_le_mul_right _ (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
set_option maxHeartbeats 15000000 in
theorem pruneLight {V:Type}[Fintype V](G:SimpleGraph V)(v:V)(tri:G.CliqueFree 3)
 (mx:∀u,(G.neighborSet u).ncard≤(G.neighborSet v).ncard)
 (heavy:Fintype.card V≤450*(G.neighborSet v).ncard):
 ∃J:SimpleGraph V,J≤G∧J.CliqueFree 3∧J.neighborSet v=G.neighborSet v∧
  (∀u,(J.neighborSet u).ncard≤(J.neighborSet v).ncard)∧
  450*(G.edgeSet\J.edgeSet).ncard≤Fintype.card V^2∧
  (∀x,(∃u,J.Adj v u∧J.Adj u x)→Fintype.card V≤450*({u|G.Adj v u∧G.Adj u x}:Set V).ncard):=by
 classical
 let A:=G.neighborSet v
 let P(x:V):=({u|G.Adj v u∧G.Adj u x}:Set V).ncard
 let L:Set V:={x|450*P x<Fintype.card V}
 let J : SimpleGraph V :=
  { Adj := fun x y => G.Adj x y ∧ ¬(x ∈ L ∧ y ∈ A) ∧ ¬(y ∈ L ∧ x ∈ A)
    symm := ⟨by intro x y h; exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun x h => G.irrefl h.1⟩ }
 have le:J≤G:=fun _ _ h=>h.1
 have tr:J.CliqueFree 3:=fun s hs=>tri s (hs.mono le)
 have eq:P v=(G.neighborSet v).ncard:=by
  dsimp only[P]
  have z:({u|G.Adj v u∧G.Adj u v}:Set V)=G.neighborSet v:=by ext u;exact ⟨fun h=>h.1,fun h=>⟨h,h.symm⟩⟩
  rw[z]
 have nv:v∉L:=by intro h;change 450*P v<Fintype.card V at h;omega
 have va:v∉A:=fun h=>G.irrefl h
 have root:J.neighborSet v=G.neighborSet v:=by
  ext u
  refine ⟨fun h=>h.1,fun h=>⟨h,fun q=>nv q.1,fun q=>va q.2⟩⟩
 have m(u:V):(J.neighborSet u).ncard≤(J.neighborSet v).ncard:=by
  rw[root];exact (Set.ncard_le_ncard (J.neighborSet_mono le u) (Set.toFinite _)).trans (mx u)
 let F:Type:={p:V×V//p.1∈L∧G.Adj v p.2∧G.Adj p.2 p.1}
 let f:F→Sym2 V:=fun q=>s(q.val.1,q.val.2)
 have sub:G.edgeSet\J.edgeSet⊆Set.range f:=by
  intro e;refine Sym2.inductionOn e ?_
  intro x y he
  have ed:G.Adj x y:=by simpa using he.1
  have no:¬J.Adj x y:=by simpa using he.2
  by_cases h:x∈L∧y∈A
  · exact ⟨⟨(x,y),h.1,h.2,ed.symm⟩,rfl⟩
  · by_cases q:y∈L∧x∈A
    · exact ⟨⟨(y,x),q.1,q.2,ed⟩,Sym2.eq_swap⟩
    · exact False.elim (no ⟨ed,h,q⟩)
 have rb:450*(G.edgeSet\J.edgeSet).ncard≤Fintype.card V^2:=
  (Nat.mul_le_mul_left 450 ((Set.ncard_le_ncard sub (Set.toFinite _)).trans (rangeCard f))).trans (lightCard G v)
 have heavyB(x:V)(hx:∃u,J.Adj v u∧J.Adj u x):Fintype.card V≤450*P x:=by
  obtain ⟨u,vu,ux⟩:=hx
  exact Nat.le_of_not_gt (fun h=>ux.2.2 ⟨h,vu.1⟩)
 exact ⟨J,le,tr,root,m,rb,heavyB⟩
end RootedPentagonPruneOpt29
namespace RootedPentagonCountOpt29
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 15000000 in
theorem pairCount {V:Type}[Fintype V](J:SimpleGraph V)(B:Set V):
 Fintype.card {p:B×B//J.Adj p.1.val p.2.val}=2*(J.induce B).edgeSet.ncard:=by
 classical
 have h:=LocalRootSparse29.edgeCount J B
 have eq:(∑u:B,∑v:B,if J.Adj u.val v.val then (1:ℝ) else 0)=
  (Fintype.card {p:B×B//J.Adj p.1.val p.2.val}:ℝ):=by
  rw[←Fintype.sum_prod_type (fun p:B×B=>if J.Adj p.1.val p.2.val then (1:ℝ) else 0)]
  have z:(∑p:B×B,if J.Adj p.1.val p.2.val then (1:ℕ) else 0)=
    Fintype.card {p:B×B//J.Adj p.1.val p.2.val}:=by
   rw[Fintype.card_subtype,Finset.card_filter]
  exact_mod_cast z
 rw[eq]at h;exact_mod_cast h
set_option maxHeartbeats 15000000 in
theorem rootedCount {V:Type}[Fintype V](G J:SimpleGraph V)(v:V)(le:J≤G)
 (B:Set V)
 (heavy:∀x∈B,Fintype.card V≤450*({u|G.Adj v u∧G.Adj u x}:Set V).ncard):
 let R:Type:={p:V×V×V×V//G.Adj v p.1∧G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧
  G.Adj p.2.2.1 p.2.2.2∧G.Adj p.2.2.2 v}
 450^2*Fintype.card R≥2*(J.induce B).edgeSet.ncard*Fintype.card V^2:=by
 classical
 intro R
 let E:Type:={p:B×B//J.Adj p.1.val p.2.val}
 let C (p:E):Type:={u:V//G.Adj v u∧G.Adj u p.val.1.val}×{w:V//G.Adj v w∧G.Adj w p.val.2.val}
 let f(q:Σp:E,C p):R:=
  ⟨(q.2.1.val,q.1.val.1.val,q.1.val.2.val,q.2.2.val),q.2.1.property.1,q.2.1.property.2,
    le q.1.property,q.2.2.property.2.symm,q.2.2.property.1.symm⟩
 have inj:Function.Injective f:=by
  intro p q eq
  have hx:p.1.val.1.val=q.1.val.1.val:=congrArg (fun r:R=>r.val.2.1) eq
  have hy:p.1.val.2.val=q.1.val.2.val:=congrArg (fun r:R=>r.val.2.2.1) eq
  have hu:p.2.1.val=q.2.1.val:=congrArg (fun r:R=>r.val.1) eq
  have hw:p.2.2.val=q.2.2.val:=congrArg (fun r:R=>r.val.2.2.2) eq
  obtain ⟨p,pc⟩:=p;obtain ⟨q,qc⟩:=q
  have ep:p=q:=Subtype.ext (Prod.ext (Subtype.ext hx) (Subtype.ext hy))
  subst q
  exact congrArg (Sigma.mk p) (Prod.ext (Subtype.ext hu) (Subtype.ext hw))
 have c(p:E):Fintype.card V^2≤450^2*Fintype.card (C p):=by
  have h1:Fintype.card V≤450*Fintype.card {u:V//G.Adj v u∧G.Adj u p.val.1.val}:=by
   rw[RootedPentagonPruneOpt29.contactCard];exact heavy _ p.val.1.property
  have h2:Fintype.card V≤450*Fintype.card {w:V//G.Adj v w∧G.Adj w p.val.2.val}:=by
   rw[RootedPentagonPruneOpt29.contactCard];exact heavy _ p.val.2.property
  have h:=Nat.mul_le_mul h1 h2
  rw[show Fintype.card (C p)=Fintype.card {u:V//G.Adj v u∧G.Adj u p.val.1.val}*
   Fintype.card {w:V//G.Adj v w∧G.Adj w p.val.2.val} from Fintype.card_prod _ _]
  calc
   Fintype.card V^2=Fintype.card V*Fintype.card V:=by ring
   _≤_ := h
   _=_:=by ring
 have n0:Fintype.card (Σp:E,C p)≤Fintype.card R:=Fintype.card_le_of_injective f inj
 have eq:Fintype.card E=2*(J.induce B).edgeSet.ncard:=pairCount J B
 calc
  2*(J.induce B).edgeSet.ncard*Fintype.card V^2=∑_p:E,Fintype.card V^2:=by simp[eq]
  _≤∑p:E,450^2*Fintype.card (C p):=sum_le_sum (fun p _=>c p)
  _=450^2*Fintype.card (Σp:E,C p):=by rw[Fintype.card_sigma,Finset.mul_sum]
  _≤_:=Nat.mul_le_mul_left _ n0
set_option maxHeartbeats 15000000 in
theorem totalCount {V:Type}[Fintype V](G:SimpleGraph V):
 let R(v:V):Type:={p:V×V×V×V//G.Adj v p.1∧G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧
  G.Adj p.2.2.1 p.2.2.2∧G.Adj p.2.2.2 v}
 let T:Type:={p:V×V×V×V×V//G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧
  G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}
 Fintype.card T=∑v:V,Fintype.card (R v):=by
 classical
 intro R T
 let e:T≃(Σv:V,R v):=
  ⟨fun p=>⟨p.val.1,⟨p.val.2,p.property⟩⟩,fun p=>⟨(p.1,p.2.val),p.2.property⟩,fun _=>rfl,fun _=>rfl⟩
 rw[Fintype.card_congr e,Fintype.card_sigma]
end RootedPentagonCountOpt29
namespace LocalRootEdit29
open Finset SimpleGraph
variable {V:Type}[Fintype V][DecidableEq V]
set_option maxHeartbeats 15000000 in
theorem induceLE(G:SimpleGraph V)(S:Finset V):
 (G.induce (S:Set V)).edgeSet.ncard≤ G.edgeSet.ncard:=by
 classical
 let _ : Fintype (↑(S:Set V)):=Subtype.fintype (·∈(S:Set V))
 have h:=congrArg Finset.card (SimpleGraph.map_edgeFinset_induce (s:=(S:Set V)) (G:=G))
 rw[card_map]at h
 have le:((G.induce (S:Set V)).edgeFinset).card≤ G.edgeFinset.card:=h.le.trans (card_le_card inter_subset_left)
 simpa only[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card'] using le

set_option maxHeartbeats 15000000 in
theorem edgeDifference(G H:SimpleGraph V)(S:Finset V):
 (G.induce (S:Set V)).edgeSet.ncard≤(H.induce (S:Set V)).edgeSet.ncard+(G.edgeSet\H.edgeSet).ncard:=by
 classical
 let J:=G\H
 have le:G.induce (S:Set V)≤ H.induce (S:Set V)⊔J.induce (S:Set V):=by
  intro u v h
  change H.Adj u.val v.val∨J.Adj u.val v.val
  by_cases a:H.Adj u.val v.val
  · exact Or.inl a
  · exact Or.inr ⟨h,a⟩
 have sub:=SimpleGraph.edgeSet_mono le
 rw[edgeSet_sup]at sub
 have hb:=Set.ncard_le_ncard sub (Set.toFinite _)
 have h2:((H.induce (S:Set V)).edgeSet∪(J.induce (S:Set V)).edgeSet).ncard≤
   (H.induce (S:Set V)).edgeSet.ncard+(J.induce (S:Set V)).edgeSet.ncard:=Set.ncard_union_le _ _
 have z:=induceLE J S
 rw[show J.edgeSet=G.edgeSet\H.edgeSet from edgeSet_sdiff G H]at z
 omega

end LocalRootEdit29
namespace RootedPentagonGlobalOpt29
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 15000000 in
theorem topSet {V:Type}[Fintype V][DecidableEq V](d:V→ℕ)(k:ℕ)(hk:k≤Fintype.card V):
 ∃T:Finset V,T.card=k∧∀v∈T,({u|d v<d u}:Set V).ncard≤k-1:=by
 classical
 let cand:Finset (Finset V):=(univ:Finset V).powersetCard k
 have ne:cand.Nonempty:=by
  obtain ⟨S,sub,sz⟩:=Finset.exists_subset_card_eq (s:=(univ:Finset V)) (by simpa using hk)
  exact ⟨S,mem_powersetCard.mpr ⟨sub,sz⟩⟩
 obtain ⟨T,ht,mx⟩:=exists_max_image cand (fun T=>∑u∈T,d u) ne
 have sz:T.card=k:=(mem_powersetCard.mp ht).2
 refine ⟨T,sz,?_⟩
 intro v hv
 have sub:({u|d v<d u}:Set V)⊆(T.erase v:Set V):=by
  intro u hu
  have uv:u≠v:=fun h=>by subst u;change d v<d v at hu;omega
  by_contra hn
  have ut:u∉T:=fun h=>hn (mem_erase.mpr ⟨uv,h⟩)
  let S:=insert u (T.erase v)
  have ss:S.card=k:=by rw[card_insert_of_notMem (fun h=>ut (mem_of_mem_erase h)),card_erase_of_mem hv,sz];have z:=card_pos.mpr ⟨v,hv⟩;omega
  have sc:S∈cand:=mem_powersetCard.mpr ⟨subset_univ _,ss⟩
  have h:=mx S sc
  dsimp only[S]at h
  rw[sum_insert (fun h=>ut (mem_of_mem_erase h))]at h
  have e:=T.sum_erase_add d hv
  change d v<d u at hu
  omega
 have h:=Set.ncard_le_ncard sub (Set.toFinite _)
 rw[Set.ncard_coe_finset,card_erase_of_mem hv,sz]at h
 exact h
set_option maxHeartbeats 15000000 in
theorem rootedAtTop {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (v:V)(nh:0<Fintype.card V)
 (higher:900*({u|(G.neighborSet v).ncard<(G.neighborSet u).ncard}:Set V).ncard≤Fintype.card V)
 (bad:¬∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2):
 let R:Type:={p:V×V×V×V//G.Adj v p.1∧G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧
  G.Adj p.2.2.1 p.2.2.2∧G.Adj p.2.2.2 v}
 Fintype.card V^4<128*450^2*Fintype.card R:=by
 classical
 intro R
 let n:=Fintype.card V
 obtain ⟨H,le,tr,root,mx,ed⟩:=RootedPentagonPruneOpt29.pruneHigh G v tri
 have ed1:900*(G.edgeSet\H.edgeSet).ncard≤n^2:=by
  have h:=Nat.mul_le_mul_left 900 ed
  have k:=Nat.mul_le_mul_right n higher
  dsimp only[n]at h k ⊢
  rw[←Nat.mul_assoc]at h
  exact h.trans (by simpa only[pow_two]using k)
 by_cases tiny:450*(H.neighborSet v).ncard<n
 · have hd(u:V):450*(H.neighborSet u).ncard≤n:=(Nat.mul_le_mul_left 450 (mx u)).trans tiny.le
   obtain ⟨S,sz,pay⟩:=RootedPentagon60Opt29.tinyDegree H hd
   have p:=LocalRootEdit29.edgeDifference G H S
   exact False.elim (bad ⟨S,sz,by dsimp only[n]at ed1;omega⟩)
 obtain ⟨J,jle,jtr,jroot,jmx,ed2,hvy⟩:=RootedPentagonPruneOpt29.pruneLight H v tr mx (Nat.le_of_not_gt tiny)
 let B:Set V:={x|∃u,J.Adj v u∧J.Adj u x}
 have large:n^2<256*(J.induce B).edgeSet.ncard:=by
  by_contra! h
  obtain ⟨S,sz,pay⟩:=RootedPentagon60Opt29.local60 J jtr v jmx h
  have p:=LocalRootEdit29.edgeDifference G H S
  have q:=LocalRootEdit29.edgeDifference H J S
  exact bad ⟨S,sz,by dsimp only[n]at ed1 ed2;omega⟩
 have contact(x:V)(hx:x∈B):n≤450*({u|G.Adj v u∧G.Adj u x}:Set V).ncard:=by
  have sub:({u|H.Adj v u∧H.Adj u x}:Set V)⊆{u|G.Adj v u∧G.Adj u x}:=
   fun u h=>⟨le h.1,le h.2⟩
  exact (hvy x hx).trans (Nat.mul_le_mul_left 450 (Set.ncard_le_ncard sub (Set.toFinite _)))
 have cnt:=RootedPentagonCountOpt29.rootedCount G J v (jle.trans le) B contact
 have m:=Nat.mul_le_mul_left 128 cnt
 have pos:0<n^2:=pow_pos nh _
 have s:=Nat.mul_lt_mul_of_pos_right large pos
 calc
  n^4=n^2*n^2:=by ring
  _< (256*(J.induce B).edgeSet.ncard)*n^2:=s
  _=128*(2*(J.induce B).edgeSet.ncard*n^2):=by ring
  _≤128*(450^2*Fintype.card R):=by exact m
  _=_:=by ring
set_option maxHeartbeats 15000000 in
theorem pentagonDensity {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (few:23328000000*({p:V×V×V×V×V|G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧
  G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}:Set (V×V×V×V×V)).ncard≤Fintype.card V^5):
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2:=by
 classical
 by_contra bad
 let n:=Fintype.card V
 have nh:0<n:=by
  by_contra! hz
  have e:n=0:=by omega
  have q:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G (∅:Finset V)
  simp at q
  exact bad ⟨∅,by simp[n,e],by simp[q]⟩
 let k:=n/900+1
 have kn:k≤n:=by dsimp[k];omega
 have knp:0<k:=by dsimp[k];omega
 have knb:n<900*k:=by dsimp[k];omega
 obtain ⟨T,sz,higher⟩:=topSet (fun v=>(G.neighborSet v).ncard) k kn
 let R(v:V):Type:={p:V×V×V×V//G.Adj v p.1∧G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧
  G.Adj p.2.2.1 p.2.2.2∧G.Adj p.2.2.2 v}
 have cnt(v:V)(hv:v∈T):n^4<128*450^2*Fintype.card (R v):=by
  apply rootedAtTop G tri v nh _ bad
  have h:=Nat.mul_le_mul_left 900 (higher v hv)
  dsimp[k]at h
  exact h.trans (by omega)
 have tn:T.Nonempty:=card_pos.mp (by rw[sz];exact knp)
 have sum:k*n^4<128*450^2*∑v∈T,Fintype.card (R v):=by
  have h:=sum_lt_sum_of_nonempty tn cnt
  rw[sum_const,nsmul_eq_mul,sz,←Finset.mul_sum]at h
  exact h
 have su:∑v∈T,Fintype.card (R v)≤∑v:V,Fintype.card (R v):=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
 have tot:=RootedPentagonCountOpt29.totalCount G
 have eq:Fintype.card {p:V×V×V×V×V//G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧
   G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}=∑v:V,Fintype.card (R v):=tot
 have z:=Nat.mul_lt_mul_of_pos_left sum (by omega:0<900)
 have q:=Nat.mul_le_mul_left (900*128*450^2) su
 have h:n^5<23328000000*∑v:V,Fintype.card (R v):=by
  calc
   n^5=n*n^4:=by ring
   _<(900*k)*n^4:=Nat.mul_lt_mul_of_pos_right knb (pow_pos nh _)
   _=900*(k*n^4):=by ring
   _<900*(128*450^2*∑v∈T,Fintype.card (R v)):=z
   _≤_:=by
    convert q using 1 <;> ring
 rw[←eq,←Nat.card_eq_fintype_card]at h
 change n^5<23328000000*({p:V×V×V×V×V|G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧
  G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}:Set (V×V×V×V×V)).ncard at h
 exact (not_lt_of_ge few) h
end RootedPentagonGlobalOpt29

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R4.H2 := by
 intro small large V _ G hn hd hu halpha hc4 hc5 h2k2 hmin hI oldexpand bad tri
 classical
 have finish (sol:∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2):False:=by
  obtain ⟨S,sz,pay⟩:=sol
  exact (not_lt_of_ge pay) (bad (S:Set V) (by rw[Set.ncard_coe_finset,sz];omega))
 have many:Fintype.card V^5<23328000000*({p:V×V×V×V×V|G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}:Set (V×V×V×V×V)).ncard:=by
  by_contra! h
  exact finish (RootedPentagonGlobalOpt29.pentagonDensity G tri h)
 by_cases h:∀ I:Set V,G.IsIndepSet I→10*I.ncard<3*Fintype.card V
 · exact finish (small V G tri hn hd hu halpha hc4 hc5 h2k2 hmin hI oldexpand many h)
 · push_neg at h
   exact finish (large V G tri hn hd hu halpha hc4 hc5 h2k2 hmin hI oldexpand many h)
end OMA.R_Erdos128_erdos_128_R2_H3_R4_H2_R8
