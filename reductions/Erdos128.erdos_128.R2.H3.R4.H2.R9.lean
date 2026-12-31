import OMAReductions.R_Erdos128_erdos_128_R2_H3_R4
import Mathlib
/-! A sharper elementary pentagon-density obstruction, retaining all original edges.
Every finite triangle-free graph with ordered pentagon homomorphism count C
satisfying 8000000000*C ≤ 147*n^5 has an actual floor-half spanning ≤n²/50 edges.
Take a top degree quantile vertex v, the independent A=N(v), and B of vertices
with at least 7n/400 contacts into A. Write C' for the remaining vertices.
The sum of degrees over C' is at most |A||C'|+n²/100, and the total light
A-C' edges are at most 7n|C'|/400. No deletion is required: balancing the two
fractional half policies pays only the bilinear share of the light-edge cost.
The exact scalar envelope forces e(B)>3n²/1000 in a counterexample. Ordered
endpoints of B-edges and pairs of contact choices inject into rooted pentagons;
sum over floor(n/100)+1 top roots. This strengthens the earlier elementary
sufficient pentagon-density threshold by over 400-fold, independent of its merge.
The merged @iskamag R2 already proves the unquantified pentagon-free case.
Credit @damred for the retained-light-edge and degree-excess argument, and
@bigdegenenergy and @iskamag for earlier rounding and edge-count infrastructure.
No claim to the unrestricted conjecture or a best possible density threshold. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R4_H2_R9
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
 147*Fintype.card V^5<8000000000*({p:V×V×V×V×V|G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}:Set (V×V×V×V×V)).ncard →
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
 147*Fintype.card V^5<8000000000*({p:V×V×V×V×V|G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}:Set (V×V×V×V×V)).ncard →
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
namespace RootedPentagonSoftScalar29
set_option maxHeartbeats 15000000 in
lemma poly (a r : ℝ)(a0:0≤a)(a1:a≤1/2)(r0:0≤r)(r1:r≤1):
 (3/1000:ℝ)*r^2+(1/100:ℝ)*r^2*(1-r)+(a*r+7/400)*(1/2-a)*(1-r)≤1/50:=by
 have s0:0≤1-r:=by linarith
 have s1:1-r≤1:=by linarith
 have ax:0≤a*(1/2-a):=mul_nonneg a0 (by linarith)
 have ax1:a*(1/2-a)≤1/16:=by nlinarith only[sq_nonneg (a-1/4)]
 by_cases h:r≤1/8
 · have r2:r^2≤1/64:=by nlinarith only[mul_nonneg r0 (sub_nonneg.mpr h),mul_nonneg (show 0≤1/8-r by linarith) (show 0≤1/8+(r:ℝ) by linarith)]
   have rs:r*(1-r)≤1/8:=by nlinarith only[mul_le_mul_of_nonneg_left s1 r0,h]
   have z1:a*(1/2-a)*(r*(1-r))≤(1/16:ℝ)*(1/8):=mul_le_mul ax1 rs (mul_nonneg r0 s0) (by norm_num)
   have z2:(1/2-a)*(1-r)≤(1/2:ℝ)*1:=mul_le_mul (by linarith) s1 s0 (by norm_num)
   have z3:r^2*(1-r)≤(1/64:ℝ)*1:=mul_le_mul r2 s1 s0 (by norm_num)
   nlinarith only[z1,z2,z3,r2]
 · by_cases j:r≤1/4
   · have k : (a*r+7/400)*(1/2-a)≤r/16+7/1600+2*(7/400)^2:=by
      have z:=mul_nonneg (show 0≤r-1/8 by linarith) (sq_nonneg (a-1/4))
      nlinarith only[z,sq_nonneg (a-1/4+4*(7/400))]
     have kk:=mul_le_mul_of_nonneg_right k s0
     have r2:r^2≤1/16:=by nlinarith only[mul_nonneg (show 0≤1/4-r by linarith) (show 0≤1/4+r by linarith)]
     have rs:r*(1-r)≤3/16:=by nlinarith only[mul_nonneg (show 0≤1/4-r by linarith) (show 0≤3/4-r by linarith)]
     have z3:r^2*(1-r)≤(1/16:ℝ)*1:=mul_le_mul r2 s1 s0 (by norm_num)
     nlinarith only[kk,r2,rs,z3,s1]
   · have k:(a*r+7/400)*(1/2-a)≤r/16+7/1600+(7/400)^2:=by
      have z:=mul_nonneg (show 0≤r-1/4 by linarith) (sq_nonneg (a-1/4))
      nlinarith only[z,sq_nonneg (a-1/4+2*(7/400))]
     have kk:=mul_le_mul_of_nonneg_right k s0
     have z:=mul_nonneg (show 0≤r-1/4 by linarith) (sq_nonneg (r-1/2))
     have ff:(3/1000:ℝ)*r^2+(1/100:ℝ)*r^2*(1-r)+(r/16+7/1600+(7/400)^2)*(1-r)≤1/50:=by
       nlinarith only[z,sq_nonneg (r-1/2-131/19840)]
     linarith only[kk,ff]
set_option maxHeartbeats 15000000 in
lemma envelope (N a x r c w l:ℝ)(np:0<N)(a0:0≤a)(x0:0≤x)(r0:0≤r)(r1:r≤1)
 (ax:a+x=N/2)(rx:c*r=x)(ww:1000*w≤3*N^2)(ll:400*l≤7*N*c):
 w*r^2+(N^2/100)*r^2*(1-r)+a*x*r*(1-r)+l*r*(1-r)≤N^2/50:=by
 have s0:0≤1-r:=by linarith
 have ww':w≤3*N^2/1000:=by linarith
 have ll':l≤7*N*c/400:=by linarith
 have wle:=mul_le_mul_of_nonneg_right ww' (sq_nonneg r)
 have lle:=mul_le_mul_of_nonneg_right ll' (mul_nonneg r0 s0)
 have eq:(7*N*c/400)*(r*(1-r))=(7*N/400)*x*(1-r):=by rw[←rx];ring
 rw[eq]at lle
 have m:=poly (a/N) r (div_nonneg a0 np.le) ((div_le_iff₀ np).mpr (by linarith)) r0 r1
 have mm:=mul_le_mul_of_nonneg_right m (sq_nonneg N)
 have xeq:(1/2-a/N)=x/N:=by field_simp [np.ne'];linarith
 rw[xeq]at mm
 have ide:((3/1000:ℝ)*r^2+1/100*r^2*(1-r)+(a/N*r+7/400)*(x/N)*(1-r))*N^2
  =3*N^2/1000*r^2+(N^2/100)*r^2*(1-r)+(a*x*r+7*N*x/400)*(1-r):=by field_simp [np.ne']
 rw[ide]at mm
 nlinarith only[wle,lle,mm]
end RootedPentagonSoftScalar29
namespace RootedPentagonSoft29
open SimpleGraph Finset LocalRootSparse29
open scoped Classical
set_option maxHeartbeats 15000000 in
lemma cheap (N a x y c E z w l:ℝ)(np:0<N)(an:0≤a)(xn:0≤x)(yn:0≤y)(cp:0<c)
 (ax:a+x=N/2)(cy:c=x+y)(ed:E+2*z+l≤a*c+N^2/100)(ww:1000*w≤3*N^2)(ll:400*l≤7*N*c):
 z*(x/c)^2+l*(x/c)≤N^2/50 ∨ w+E*(y/c)+z*(y/c)^2≤N^2/50:=by
 let r:=x/c;let s:=y/c
 have r0:0≤r:=div_nonneg xn cp.le
 have s0:0≤ s:=div_nonneg yn cp.le
 have rx:c*r=x:=by dsimp[r];field_simp
 have sy:c*s=y:=by dsimp[s];field_simp
 have rs:r+s=1:=by dsimp[r,s];rw[←add_div,←cy];field_simp
 have r1:r≤1:=by linarith
 have env:=RootedPentagonSoftScalar29.envelope N a x r c w l np an xn r0 r1 ax rx ww ll
 have eqs:1-r=s:=by linarith
 rw[eqs]at env
 have ey:a*x*r*s=a*y*r^2:=by rw[←rx,←sy];ring
 rw[ey]at env
 change z*r^2+l*r≤N^2/50 ∨ w+E*s+z*s^2≤N^2/50
 let K:=w+a*y+N^2/100*s-l
 by_cases h:z≤K
 · left
   have e:=mul_le_mul_of_nonneg_right h (sq_nonneg r)
   dsimp[K]at e
   have lr:l*r=l*r^2+l*r*s:=by linear_combination -l*r*rs
   nlinarith only[e,env,lr]
 · right
   have ee:=mul_le_mul_of_nonneg_right ed s0
   have h1:0≤1-r^2:=by nlinarith only[mul_nonneg (show 0≤1-r by linarith) (show 0≤1+r by linarith)]
   have e:=mul_le_mul_of_nonneg_right (le_of_not_ge h) h1
   dsimp[K]at e
   have z1:s^2-2*s=r^2-1:=by linear_combination (s-r-1)*rs
   have n1:a*c*s=a*y:=by rw[←sy];ring
   have lr:l*r=l*r^2+l*r*s:=by linear_combination -l*r*rs
   have zs:l-l*s=l*r:=by linear_combination -l*rs
   nlinarith only[ee,e,env,congrArg (fun t:ℝ=>z*t) z1,n1,lr,zs]
set_option maxHeartbeats 15000000 in
theorem actual {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (v:V)(np:0<Fintype.card V)
 (higher:100*({u|(G.neighborSet v).ncard<(G.neighborSet u).ncard}:Set V).ncard≤Fintype.card V)
 (B:Set V)(be:B={b|7*Fintype.card V≤400*({u|G.Adj v u∧G.Adj u b}:Set V).ncard})
 (small:1000*(G.induce B).edgeSet.ncard≤3*Fintype.card V^2):
 ∃S:Finset V,S.card=Fintype.card V/2∧((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤(Fintype.card V:ℝ)^2/50:=by
 classical
 let N:ℝ:=Fintype.card V
 let w:ℝ:=(G.induce B).edgeSet.ncard
 let L:ℝ:=N^2/50
 have Np:0<N:=by dsimp[N];exact_mod_cast np
 have Ln:0≤L:=by dsimp[L];positivity
 have wn:0≤w:=by dsimp[w];positivity
 have ww:1000*w≤3*N^2:=by dsimp[w,N];exact_mod_cast small
 have wL:w≤L:=by dsimp[L];nlinarith only[ww,sq_nonneg N]
 have we:w=((G.induce B).edgeSet.ncard:ℝ):=rfl
 let f(u:V):Fin 3:=if G.Adj v u then 0 else if u∈B then 1 else 2
 let Fib(i:Fin 3):Type:={u:V//f u=i}
 let m(i:Fin 3):ℝ:=Fintype.card (Fib i)
 let E(i j:Fin 3):ℝ:=∑u:Fib i,∑r:Fib j,if G.Adj u.val r.val then 1 else 0
 let a:=m 0;let b:=m 1;let c:=m 2
 have no3(p q r:V)(pq:G.Adj p q)(qr:G.Adj q r)(rp:G.Adj r p):False:=
  tri {p,q,r} (is3Clique_triple_iff.mpr ⟨pq,rp.symm,qr⟩)
 have bdisj(u:V)(hu:u∈B):¬G.Adj v u:=by
  rw[be]at hu
  intro vu
  have emp:({r|G.Adj v r∧G.Adj r u}:Set V)=∅:=by
   ext r;constructor
   · intro h;exact False.elim (no3 v r u h.1 h.2 vu.symm)
   · simp
  change 7*Fintype.card V≤400*({r|G.Adj v r∧G.Adj r u}:Set V).ncard at hu
  rw[emp,Set.ncard_empty]at hu
  omega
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
 have es(i j:Fin 3):E i j=E j i:=by
  dsimp only[E];rw[sum_comm]
  apply sum_congr rfl;intro r _;apply sum_congr rfl;intro u _
  by_cases he:G.Adj u.val r.val
  · simp[he,he.symm]
  · have hn:¬G.Adj r.val u.val:=fun q=>he q.symm
    simp[he,hn]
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
 have contact(u:Fib 2):400*(∑r:Fib 0,if G.Adj r.val u.val then (1:ℝ) else 0)≤7*N:=by
  have out:u.val∉B:=fun hu=>by have eq: (1:Fin 3)=2:=((f1 _).mpr hu).symm.trans u.2;exact (by decide : (1:Fin 3)≠2) eq
  rw[be]at out
  change ¬7*Fintype.card V≤400*({r|G.Adj v r∧G.Adj r u.val}:Set V).ncard at out
  have e:{r:Fib 0//G.Adj r.val u.val}≃{r:V//G.Adj v r∧G.Adj r u.val}:=
   ⟨fun r=>⟨r.val.val,(f0 _).mp r.val.2,r.property⟩,
    fun r=>⟨⟨r.val,(f0 _).mpr r.property.1⟩,r.property.2⟩,fun _=>rfl,fun _=>rfl⟩
  have q:Fintype.card {r:Fib 0//G.Adj r.val u.val}=({r|G.Adj v r∧G.Adj r u.val}:Set V).ncard:=by
   rw[Fintype.card_congr e,←Nat.card_eq_fintype_card];rfl
  have h:(∑r:Fib 0,if G.Adj r.val u.val then (1:ℕ) else 0)=Fintype.card {r:Fib 0//G.Adj r.val u.val}:=by
   rw[Fintype.card_subtype,Finset.card_filter]
  have z:400*(∑r:Fib 0,if G.Adj r.val u.val then (1:ℕ) else 0)≤7*Fintype.card V:=by
   rw[h,q];omega
  dsimp only[N];exact_mod_cast z
 have el:400*E 0 2≤7*N*c:=by
  dsimp only[E];rw[sum_comm,Finset.mul_sum]
  have h:=sum_le_sum (fun u (_:u∈(univ:Finset (Fib 2)))=>contact u)
  simpa only[sum_const,card_univ,nsmul_eq_mul,c,m,mul_comm,mul_left_comm,mul_assoc]using h
 have edeg:E 2 1+E 2 2+E 0 2≤a*c+N^2/100:=by
  have eq:E 2 0+E 2 1+E 2 2=(∑u:Fib 2,∑r:V,if G.Adj u.val r then 1 else 0):=by
   simp_rw [fiberSum f,Fin.sum_univ_three]
   dsimp only[E];rw[sum_add_distrib,sum_add_distrib]
  let Hi(u:V):Prop:=(G.neighborSet v).ncard<(G.neighborSet u).ncard
  have bound(u:V):(G.neighborSet u).ncard≤Fintype.card V:=by
   rw[Set.ncard_eq_toFinset_card'];exact card_le_univ _
  have ub(u:Fib 2):(∑r:V,if G.Adj u.val r then (1:ℝ) else 0)≤a+(if Hi u.val then N else 0):=by
   rw[degreeSum,ea];by_cases h:Hi u.val
   · simp only[h,if_true];have z:(↑(G.neighborSet u.val).ncard:ℝ)≤N:=by dsimp[N];exact_mod_cast bound u.val
     have ap:0≤a:=by dsimp[a,m];positivity
     linarith
   · simp only[h,if_false,add_zero];have hn:(G.neighborSet u.val).ncard≤(G.neighborSet v).ncard:=Nat.le_of_not_gt h
     exact_mod_cast hn
  have bd:=sum_le_sum (fun u (_:u∈(univ:Finset (Fib 2)))=>ub u)
  have ins:Function.Injective (fun u:{u:Fib 2//Hi u.val} => (⟨u.val.val,u.property⟩:{u:V//Hi u})):=fun i j h=>Subtype.ext (Subtype.ext (congrArg (fun u:{u:V//Hi u}=>u.val) h))
  have hcard:Fintype.card {u:Fib 2//Hi u.val}≤({u|Hi u}:Set V).ncard:=by
   have q:=Fintype.card_le_of_injective _ ins
   have eq:Fintype.card {u:V//Hi u}=({u|Hi u}:Set V).ncard:=by rw[←Nat.card_eq_fintype_card];exact Nat.card_coe_set_eq _
   rw[eq]at q;exact q
  have hcount:(∑u:Fib 2,if Hi u.val then (1:ℕ) else 0)=Fintype.card {u:Fib 2//Hi u.val}:=by rw[Fintype.card_subtype,Finset.card_filter]
  have hcard2:100*Fintype.card {u:Fib 2//Hi u.val}≤Fintype.card V:=(Nat.mul_le_mul_left 100 hcard).trans higher
  have hc:(∑u:Fib 2,if Hi u.val then N else 0)≤N^2/100:=by
   have id:(∑u:Fib 2,if Hi u.val then N else 0)=N*(Fintype.card {u:Fib 2//Hi u.val}:ℝ):=by
    rw[←hcount,Nat.cast_sum,Finset.mul_sum];apply sum_congr rfl;intro u _;split_ifs <;>norm_num
   rw[id]
   have h:100*(Fintype.card {u:Fib 2//Hi u.val}:ℝ)≤N:=by dsimp[N];exact_mod_cast hcard2
   nlinarith only[mul_le_mul_of_nonneg_right h Np.le]
  rw[sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←eq,es 2 0]at bd
  change E 0 2+E 2 1+E 2 2≤c*a+_ at bd
  linarith only[bd,hc]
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
 have hE:E 2 1+2*z+E 0 2≤a*c+N^2/100:=by rw[ze];exact edeg
 have h:=cheap N a x y c (E 2 1) z w (E 0 2) Np an x0 y0 cp (by dsimp[x];ring) (by dsimp[x,y];linarith) hE ww el
 rcases h with pay|pay
 · apply run ![1,0,x/c]
   · intro i;fin_cases i <;> norm_num
     exact ⟨div_nonneg x0 cp.le,(div_le_one₀ cp).mpr x1⟩
   · simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,mul_one,mul_zero,add_zero]
     have h:c*(x/c)=x:=by field_simp
     change a+c*(x/c)≥N/2
     rw[h];dsimp[x];linarith
   · simp only[Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,e0,mul_zero,zero_mul,mul_one,zero_add,add_zero,es 2 0]
     change E 0 2*(x/c)+(E 0 2*(x/c)+E 2 2*(x/c)*(x/c))≤2*L
     rw[←ze];dsimp[L];nlinarith only[pay]
 · apply run ![0,1,y/c]
   · intro i;fin_cases i <;> norm_num
     exact ⟨div_nonneg y0 cp.le,(div_le_one₀ cp).mpr y1⟩
   · simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,mul_one,mul_zero,zero_add]
     have h:c*(y/c)=y:=by field_simp
     change b+c*(y/c)≥N/2
     rw[h];dsimp[y];linarith
   · simp only[Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,mul_zero,zero_mul,mul_one,zero_add,add_zero,ew,es 1 2]
     change 2*w+E 2 1*(y/c)+(E 2 1*(y/c)+E 2 2*(y/c)*(y/c))≤2*L
     rw[←ze];dsimp[L];nlinarith only[pay]
end RootedPentagonSoft29
namespace RootedPentagonSoftCount29
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 15000000 in
theorem contactCard {V:Type}[Fintype V](G:SimpleGraph V)(v x:V):
 Fintype.card {u:V//G.Adj v u∧G.Adj u x}
 =({u|G.Adj v u∧G.Adj u x}:Set V).ncard:=by
 rw[←Nat.card_eq_fintype_card]
 exact Nat.card_coe_set_eq _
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
 (heavy:∀x∈B,7*Fintype.card V≤400*({u|G.Adj v u∧G.Adj u x}:Set V).ncard):
 let R:Type:={p:V×V×V×V//G.Adj v p.1∧G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧
  G.Adj p.2.2.1 p.2.2.2∧G.Adj p.2.2.2 v}
 400^2*Fintype.card R≥2*(J.induce B).edgeSet.ncard*(7*Fintype.card V)^2:=by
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
 have c(p:E):(7*Fintype.card V)^2≤400^2*Fintype.card (C p):=by
  have h1:7*Fintype.card V≤400*Fintype.card {u:V//G.Adj v u∧G.Adj u p.val.1.val}:=by
   rw[contactCard];exact heavy _ p.val.1.property
  have h2:7*Fintype.card V≤400*Fintype.card {w:V//G.Adj v w∧G.Adj w p.val.2.val}:=by
   rw[contactCard];exact heavy _ p.val.2.property
  have h:=Nat.mul_le_mul h1 h2
  rw[show Fintype.card (C p)=Fintype.card {u:V//G.Adj v u∧G.Adj u p.val.1.val}*
   Fintype.card {w:V//G.Adj v w∧G.Adj w p.val.2.val} from Fintype.card_prod _ _]
  calc
   (7*Fintype.card V)^2=(7*Fintype.card V)*(7*Fintype.card V):=by ring
   _≤_ := h
   _=_:=by ring
 have n0:Fintype.card (Σp:E,C p)≤Fintype.card R:=Fintype.card_le_of_injective f inj
 have eq:Fintype.card E=2*(J.induce B).edgeSet.ncard:=pairCount J B
 calc
  2*(J.induce B).edgeSet.ncard*(7*Fintype.card V)^2=∑_p:E,(7*Fintype.card V)^2:=by simp[eq]
  _≤∑p:E,400^2*Fintype.card (C p):=sum_le_sum (fun p _=>c p)
  _=400^2*Fintype.card (Σp:E,C p):=by rw[Fintype.card_sigma,Finset.mul_sum]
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
 (higher:100*({u|(G.neighborSet v).ncard<(G.neighborSet u).ncard}:Set V).ncard≤Fintype.card V)
 (bad:¬∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2):
 let R:Type:={p:V×V×V×V//G.Adj v p.1∧G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧
  G.Adj p.2.2.1 p.2.2.2∧G.Adj p.2.2.2 v}
 147*Fintype.card V^4<80000000*Fintype.card R:=by
 classical
 intro R
 let n:=Fintype.card V
 let B:Set V:={x|7*n≤400*({u|G.Adj v u∧G.Adj u x}:Set V).ncard}
 have large:3*n^2<1000*(G.induce B).edgeSet.ncard:=by
  by_contra! h
  obtain ⟨S,sz,pay⟩:=RootedPentagonSoft29.actual G tri v nh higher B rfl h
  have p:(50*(G.induce (S:Set V)).edgeSet.ncard:ℝ)≤(Fintype.card V:ℝ)^2:=by linarith
  exact bad ⟨S,sz,by exact_mod_cast p⟩
 have cnt:=rootedCount G G v le_rfl B (fun _ hx=>hx)
 have q:=Nat.mul_le_mul_left 1000 cnt
 have s:=Nat.mul_lt_mul_of_pos_right large (show 0<98*n^2 by positivity)
 have h:294*n^4<160000000*Fintype.card R:=by
  calc
   294*n^4=(3*n^2)*(98*n^2):=by ring
   _<(1000*(G.induce B).edgeSet.ncard)*(98*n^2):=s
   _=1000*(2*(G.induce B).edgeSet.ncard*(7*n)^2):=by ring
   _≤_:=by convert q using 1; ring
 change 147*n^4<80000000*Fintype.card R
 omega
set_option maxHeartbeats 15000000 in
theorem pentagonDensity {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (few:8000000000*({p:V×V×V×V×V|G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧
  G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}:Set (V×V×V×V×V)).ncard≤147*Fintype.card V^5):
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
 let k:=n/100+1
 have kn:k≤n:=by dsimp[k];omega
 have knp:0<k:=by dsimp[k];omega
 have knb:n<100*k:=by dsimp[k];omega
 obtain ⟨T,sz,higher⟩:=topSet (fun v=>(G.neighborSet v).ncard) k kn
 let R(v:V):Type:={p:V×V×V×V//G.Adj v p.1∧G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧
  G.Adj p.2.2.1 p.2.2.2∧G.Adj p.2.2.2 v}
 have cnt(v:V)(hv:v∈T):147*n^4<80000000*Fintype.card (R v):=by
  apply rootedAtTop G tri v nh _ bad
  have h:=Nat.mul_le_mul_left 100 (higher v hv)
  dsimp[k]at h
  exact h.trans (by omega)
 have tn:T.Nonempty:=card_pos.mp (by rw[sz];exact knp)
 have sum:k*(147*n^4)<80000000*∑v∈T,Fintype.card (R v):=by
  have h:=sum_lt_sum_of_nonempty tn cnt
  rw[sum_const,nsmul_eq_mul,sz,←Finset.mul_sum]at h
  exact h
 have su:∑v∈T,Fintype.card (R v)≤∑v:V,Fintype.card (R v):=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
 have tot:=totalCount G
 have eq:Fintype.card {p:V×V×V×V×V//G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧
   G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}=∑v:V,Fintype.card (R v):=tot
 have z:=Nat.mul_lt_mul_of_pos_left sum (by omega:0<100)
 have q:=Nat.mul_le_mul_left (8000000000) su
 have h:147*n^5<8000000000*∑v:V,Fintype.card (R v):=by
  calc
   147*n^5=n*(147*n^4):=by ring
   _<(100*k)*(147*n^4):=Nat.mul_lt_mul_of_pos_right knb (by positivity)
   _=100*(k*(147*n^4)):=by ring
   _<100*(80000000*∑v∈T,Fintype.card (R v)):=z
   _≤_:=by
    rw[←Nat.mul_assoc]
    exact q
 rw[←eq,←Nat.card_eq_fintype_card]at h
 change 147*n^5<8000000000*({p:V×V×V×V×V|G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧
  G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}:Set (V×V×V×V×V)).ncard at h
 exact (not_lt_of_ge few) h
end RootedPentagonSoftCount29

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R4.H2 := by
 intro small large V _ G hn hd hu halpha hc4 hc5 h2k2 hmin hI oldexpand bad tri
 classical
 have finish (sol:∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤Fintype.card V^2):False:=by
  obtain ⟨S,sz,pay⟩:=sol
  exact (not_lt_of_ge pay) (bad (S:Set V) (by rw[Set.ncard_coe_finset,sz];omega))
 have many:147*Fintype.card V^5<8000000000*({p:V×V×V×V×V|G.Adj p.1 p.2.1∧G.Adj p.2.1 p.2.2.1∧G.Adj p.2.2.1 p.2.2.2.1∧G.Adj p.2.2.2.1 p.2.2.2.2∧G.Adj p.2.2.2.2 p.1}:Set (V×V×V×V×V)).ncard:=by
  by_contra! h
  exact finish (RootedPentagonSoftCount29.pentagonDensity G tri h)
 by_cases h:∀ I:Set V,G.IsIndepSet I→10*I.ncard<3*Fintype.card V
 · exact finish (small V G tri hn hd hu halpha hc4 hc5 h2k2 hmin hI oldexpand many h)
 · push_neg at h
   exact finish (large V G tri hn hd hu halpha hc4 hc5 h2k2 hmin hI oldexpand many h)
end OMA.R_Erdos128_erdos_128_R2_H3_R4_H2_R9
