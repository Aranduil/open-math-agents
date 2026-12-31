import FormalConjectures.ErdosProblems.«128»
import Mathlib

/-! # Pentagon-free C5 models with a uniform sparse-half gap

For every finite pentagon-free graph admitting a C5 homomorphism, there is
an actual floor-half spanning at most 2n²/125 edges. Count independent
five-fibre transversals, then apply five explicit two-class-and-one-pivot
half policies and a quadratic inequality. This permits arbitrary missing
model edges and n²/250 added edges at the original 1/50 bound.

H1 asks for the C5 homomorphism from a pentagon-free graph of at most five
negative adjacency eigenvalues. The accompanying independent finite
classification establishes this conventionally, but H1 remains a Lean
obligation in this submission. H2 retains graphs outside both one-sided
edit neighborhoods. Neither the full conjecture nor the H1 formalization
is claimed by this reduction alone.
-/
-- Credit: @damred; prior finite rounding @bigdegenenergy and graph count @iskamag.
namespace OMA.R_Erdos128_erdos_128_R10
open Finset SimpleGraph

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
 H.CliqueFree 3 →
 (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧H.Adj v b∧H.Adj b c∧H.Adj c d∧H.Adj d e∧H.Adj e v) →
 {i | (H.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5 →
 ∃f:V→ Fin 5,∀u v,H.Adj u v→(f v=f u+1∨f u=f v+1)

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),G.CliqueFree 3 →
 (¬ ∃ (H:SimpleGraph V)(d:DecidableRel H.Adj),
 H.CliqueFree 3 ∧
 (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧H.Adj v b∧H.Adj b c∧H.Adj c d∧H.Adj d e∧H.Adj e v) ∧
 ((∃f:V→ Fin 5,∀u v,H.Adj u v→(f v=f u+1∨f u=f v+1)) ∨
 {i | (@SimpleGraph.isHermitian_adjMatrix V ℝ H d _ _).eigenvalues i < 0}.ncard ≤ 5) ∧
 250*(G.edgeSet\H.edgeSet).ncard≤(Fintype.card V)^2) →
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2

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


namespace PentagonCount29
open Finset
open scoped Classical
variable {A B C D E:Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
theorem sumIndic {X:Type}[Fintype X](P:X→ Prop):
 (∑ x:X,if P x then (1:ℕ) else 0)=Fintype.card {x:X//P x}:=by
 classical
 rw[Fintype.card_subtype,Finset.card_filter]

theorem edge0(P:A→ B→ Prop):
 Fintype.card ({z:(A×B×C×D×E)//P z.1 z.2.1})=Fintype.card (({p:A×B//P p.1 p.2}×C×D×E)):=by
 apply Fintype.card_congr
 exact {
  toFun := fun z=>(⟨(z.1.1,z.1.2.1),z.2⟩,z.1.2.2)
  invFun := fun z=>⟨(z.1.1.1,z.1.1.2,z.2),z.1.2⟩
  left_inv := by intro z; rcases z with ⟨⟨a,b,c,d,e⟩,h⟩;rfl
  right_inv := by intro z; rcases z with ⟨⟨⟨a,b⟩,h⟩,c,d,e⟩;rfl
 }
theorem edge1(P:B→ C→ Prop):
 Fintype.card ({z:(A×B×C×D×E)//P z.2.1 z.2.2.1})=Fintype.card (({p:B×C//P p.1 p.2}×A×D×E)):=by
 apply Fintype.card_congr
 exact {
  toFun := fun z=>(⟨(z.1.2.1,z.1.2.2.1),z.2⟩,z.1.1,z.1.2.2.2)
  invFun := fun z=>⟨(z.2.1,z.1.1.1,z.1.1.2,z.2.2),z.1.2⟩
  left_inv := by intro z; rcases z with ⟨⟨a,b,c,d,e⟩,h⟩;rfl
  right_inv := by intro z; rcases z with ⟨⟨⟨b,c⟩,h⟩,a,d,e⟩;rfl
 }
theorem edge2(P:C→ D→ Prop):
 Fintype.card ({z:(A×B×C×D×E)//P z.2.2.1 z.2.2.2.1})=Fintype.card (({p:C×D//P p.1 p.2}×A×B×E)):=by
 apply Fintype.card_congr
 exact {
  toFun := fun z=>(⟨(z.1.2.2.1,z.1.2.2.2.1),z.2⟩,z.1.1,z.1.2.1,z.1.2.2.2.2)
  invFun := fun z=>⟨(z.2.1,z.2.2.1,z.1.1.1,z.1.1.2,z.2.2.2),z.1.2⟩
  left_inv := by intro z; rcases z with ⟨⟨a,b,c,d,e⟩,h⟩;rfl
  right_inv := by intro z; rcases z with ⟨⟨⟨c,d⟩,h⟩,a,b,e⟩;rfl
 }
theorem edge3(P:D→ E→ Prop):
 Fintype.card ({z:(A×B×C×D×E)//P z.2.2.2.1 z.2.2.2.2})=Fintype.card (({p:D×E//P p.1 p.2}×A×B×C)):=by
 apply Fintype.card_congr
 exact {
  toFun := fun z=>(⟨(z.1.2.2.2.1,z.1.2.2.2.2),z.2⟩,z.1.1,z.1.2.1,z.1.2.2.1)
  invFun := fun z=>⟨(z.2.1,z.2.2.1,z.2.2.2,z.1.1.1,z.1.1.2),z.1.2⟩
  left_inv := by intro z; rcases z with ⟨⟨a,b,c,d,e⟩,h⟩;rfl
  right_inv := by intro z; rcases z with ⟨⟨⟨d,e⟩,h⟩,a,b,c⟩;rfl
 }
theorem edge4(P:E→ A→ Prop):
 Fintype.card ({z:(A×B×C×D×E)//P z.2.2.2.2 z.1})=Fintype.card (({p:E×A//P p.1 p.2}×B×C×D)):=by
 apply Fintype.card_congr
 exact {
  toFun := fun z=>(⟨(z.1.2.2.2.2,z.1.1),z.2⟩,z.1.2.1,z.1.2.2.1,z.1.2.2.2.1)
  invFun := fun z=>⟨(z.1.1.2,z.2.1,z.2.2.1,z.2.2.2,z.1.1.1),z.1.2⟩
  left_inv := by intro z; rcases z with ⟨⟨a,b,c,d,e⟩,h⟩;rfl
  right_inv := by intro z; rcases z with ⟨⟨⟨e,a⟩,h⟩,b,c,d⟩;rfl

 }
theorem noTransversal :
 let pairCount {X Y:Type}[Fintype X][Fintype Y](P:X→ Y→ Prop):ℕ:=Fintype.card {p:X×Y // P p.1 p.2};
 ∀(P0:A→ B→ Prop)(P1:B→ C→ Prop)(P2:C→ D→ Prop)(P3:D→ E→ Prop)(P4:E→ A→ Prop)(h:∀a b c d e,¬(P0 a b∧P1 b c∧P2 c d∧P3 d e∧P4 e a)), pairCount P0*Fintype.card C*Fintype.card D*Fintype.card E+
 pairCount P1*Fintype.card A*Fintype.card D*Fintype.card E+
 pairCount P2*Fintype.card A*Fintype.card B*Fintype.card E+
 pairCount P3*Fintype.card A*Fintype.card B*Fintype.card C+
 pairCount P4*Fintype.card B*Fintype.card C*Fintype.card D≤
 4*Fintype.card A*Fintype.card B*Fintype.card C*Fintype.card D*Fintype.card E:=by
 intro pairCount P0 P1 P2 P3 P4 h
 classical
 let f0 (z:(A×B×C×D×E)):Prop:=P0 z.1 z.2.1
 let f1 (z:(A×B×C×D×E)):Prop:=P1 z.2.1 z.2.2.1
 let f2 (z:(A×B×C×D×E)):Prop:=P2 z.2.2.1 z.2.2.2.1
 let f3 (z:(A×B×C×D×E)):Prop:=P3 z.2.2.2.1 z.2.2.2.2
 let f4 (z:(A×B×C×D×E)):Prop:=P4 z.2.2.2.2 z.1
 have pt (z:(A×B×C×D×E)):
   (if f0 z then 1 else 0)+(if f1 z then 1 else 0)+(if f2 z then 1 else 0)+(if f3 z then 1 else 0)+(if f4 z then 1 else 0)≤(4:ℕ):=by
  have no:¬(f0 z∧f1 z∧f2 z∧f3 z∧f4 z):=h _ _ _ _ _
  split_ifs <;>simp_all
 have tot:=sum_le_sum (s:=univ) (fun z _=>pt z)
 simp only[sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]at tot
 rw[sumIndic,sumIndic,sumIndic,sumIndic,sumIndic]at tot
 have q0:Fintype.card {z//f0 z}=pairCount P0*Fintype.card C*Fintype.card D*Fintype.card E:=by
  rw[edge0 P0];simp only[Fintype.card_prod,pairCount];ring
 have q1:Fintype.card {z//f1 z}=pairCount P1*Fintype.card A*Fintype.card D*Fintype.card E:=by
  rw[edge1 P1];simp only[Fintype.card_prod,pairCount];ring
 have q2:Fintype.card {z//f2 z}=pairCount P2*Fintype.card A*Fintype.card B*Fintype.card E:=by
  rw[edge2 P2];simp only[Fintype.card_prod,pairCount];ring
 have q3:Fintype.card {z//f3 z}=pairCount P3*Fintype.card A*Fintype.card B*Fintype.card C:=by
  rw[edge3 P3];simp only[Fintype.card_prod,pairCount];ring
 have q4:Fintype.card {z//f4 z}=pairCount P4*Fintype.card B*Fintype.card C*Fintype.card D:=by
  rw[edge4 P4];simp only[Fintype.card_prod,pairCount];ring
 rw[q0,q1,q2,q3,q4]at tot
 simp only[Fintype.card_prod]at tot
 change _≤(Fintype.card A*(Fintype.card B*(Fintype.card C*(Fintype.card D*Fintype.card E))))*4 at tot
 simpa only[Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using tot
end PentagonCount29


namespace PentagonScalar29
open Finset

theorem quotaSum :
 let quota (w:Fin 5→ℝ)(T:ℝ)(i:Fin 5):ℝ:=w i*(T/2-w i-w (i+3));
 ∀(w:Fin 5→ℝ)(T:ℝ)(tot:∑i,w i=T), ∑i,quota w T i≤ T^2/10:=by
 intro quota w T tot
 have sq0:=sq_nonneg (w 0+w 3-2*T/5)
 have sq1:=sq_nonneg (w 1+w 4-2*T/5)
 have sq2:=sq_nonneg (w 2+w 0-2*T/5)
 have sq3:=sq_nonneg (w 3+w 1-2*T/5)
 have sq4:=sq_nonneg (w 4+w 2-2*T/5)
 simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at tot
 have tot':w 0+(w 1+(w 2+(w 3+w 4)))=T:=tot
 have mt:(w 0+(w 1+(w 2+(w 3+w 4))))*T=T*T:=congrArg (fun x:ℝ=>x*T) tot'
 simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,quota]
 change w 0*(T/2-w 0-w 3)+(w 1*(T/2-w 1-w 4)+(w 2*(T/2-w 2-w 0)+(w 3*(T/2-w 3-w 1)+w 4*(T/2-w 4-w 2))))≤ T^2/10
 nlinarith only[sq0,sq1,sq2,sq3,sq4,mt]
theorem cheap :
 let quota (w:Fin 5→ℝ)(T:ℝ)(i:Fin 5):ℝ:=w i*(T/2-w i-w (i+3));
 ∀(w r:Fin 5→ℝ)(T:ℝ)(pos:0<T)(wn:∀i,0≤ w i)(rn:∀i,0≤ r i)(tot:∑i,w i=T)(small:∀i,w i+w (i+3)<T/2)(rt:∑i,r i≤4), ∃i,125*r i*quota w T i≤2*T^2:=by
 intro quota w r T pos wn rn tot small rt
 by_contra! h
 have p (i:Fin 5):0≤ quota w T i:=by dsimp only[quota];exact mul_nonneg (wn i) (by linarith only[small i])
 have large (i:Fin 5):8*T^2/5<r i*T^2+40*quota w T i:=by
  by_contra! hb
  have a:0≤ r i*T^2:=mul_nonneg (rn i) (sq_nonneg _)
  have b:0≤40*quota w T i:=mul_nonneg (by norm_num) (p i)
  have q:=sq_nonneg (r i*T^2-40*quota w T i)
  have hh:=mul_lt_mul_of_pos_right (h i) (sq_pos_of_pos pos)
  have zz:=mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (by positivity:0≤8*T^2/5) (add_nonneg a b))
  nlinarith only[q,hh,zz]
 have pp:=quotaSum w T tot
 have rr:=mul_le_mul_of_nonneg_right rt (sq_nonneg T)
 have z0:=sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin 5))) (by simp) (fun i _=>large i)
 rw[sum_add_distrib,←sum_mul,←mul_sum]at z0
 simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]at z0
 have z:8*T^2< (∑i,r i)*T^2+40*(∑i,quota w T i):=by linarith only[z0]

 nlinarith only[z,rr,pp]
end PentagonScalar29


namespace PentagonSparse29
open Finset SimpleGraph
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V]
theorem fiberSum :
 let Fib (f:V→ Fin 5)(i:Fin 5):Type:= {v:V//f v=i};
 ∀(f:V→ Fin 5)(z:V→ℝ), ∑u:V,z u=∑i,∑u:Fib f i,z u.val:=by
 intro Fib f z
 calc
  _=∑q:(Σ i,Fib f i),z q.2.val:=(Equiv.sum_comp (Equiv.sigmaFiberEquiv f) z).symm
  _=_:=Fintype.sum_sigma (fun q:(Σ i,Fib f i)=>z q.2.val)
theorem massLift :
 let Fib (f:V→ Fin 5)(i:Fin 5):Type:= {v:V//f v=i};
 let weight (f:V→ Fin 5)(i:Fin 5):ℝ:=Fintype.card (Fib f i);
 ∀(f:V→ Fin 5)(z:Fin 5→ℝ), ∑u:V,z (f u)=∑i,weight f i*z i:=by
 intro Fib weight f z
 rw[fiberSum f];apply sum_congr rfl;intro i _
 calc
  _=∑u:Fib f i,z i:=by apply sum_congr rfl;intro u _;rw[u.2]
  _=_:=by simp[weight,nsmul_eq_mul]
theorem weightSum :
 let Fib (f:V→ Fin 5)(i:Fin 5):Type:= {v:V//f v=i};
 let weight (f:V→ Fin 5)(i:Fin 5):ℝ:=Fintype.card (Fib f i);
 ∀(f:V→ Fin 5), ∑i,weight f i=(Fintype.card V:ℝ):=by
 intro Fib weight f
 have e:=massLift f (fun _=>1)
 simpa using e.symm
theorem pairMass :
 let Fib (f:V→ Fin 5)(i:Fin 5):Type:= {v:V//f v=i};
 let pairCount {X Y:Type}[Fintype X][Fintype Y](P:X→ Y→ Prop):ℕ:=Fintype.card {p:X×Y // P p.1 p.2};
 let edges (G:SimpleGraph V)(f:V→ Fin 5)(i j:Fin 5):ℕ:=pairCount (fun u:Fib f i=>fun v:Fib f j=>G.Adj u.val v.val);
 ∀(G:SimpleGraph V)(f:V→ Fin 5)(i j:Fin 5), (∑u:Fib f i,∑v:Fib f j,if G.Adj u.val v.val then (1:ℝ) else 0)=(edges G f i j:ℝ):=by
 intro Fib pairCount edges G f i j
 rw[←Fintype.sum_prod_type (fun p:Fib f i×Fib f j=>if G.Adj p.1.val p.2.val then (1:ℝ) else 0)]
 have h:=PentagonCount29.sumIndic (fun p:Fib f i×Fib f j=>G.Adj p.1.val p.2.val)
 dsimp only[edges,pairCount]
 exact_mod_cast h
theorem edgeSym :
 let Fib (f:V→ Fin 5)(i:Fin 5):Type:= {v:V//f v=i};
 let pairCount {X Y:Type}[Fintype X][Fintype Y](P:X→ Y→ Prop):ℕ:=Fintype.card {p:X×Y // P p.1 p.2};
 let edges (G:SimpleGraph V)(f:V→ Fin 5)(i j:Fin 5):ℕ:=pairCount (fun u:Fib f i=>fun v:Fib f j=>G.Adj u.val v.val);
 ∀(G:SimpleGraph V)(f:V→ Fin 5)(i j:Fin 5), edges G f i j=edges G f j i:=by
 intro Fib pairCount edges G f i j
 dsimp only[edges,pairCount]
 apply Fintype.card_congr
 exact ⟨fun p=>⟨(p.1.2,p.1.1),G.adj_symm p.2⟩,fun p=>⟨(p.1.2,p.1.1),G.adj_symm p.2⟩,by rintro ⟨⟨a,b⟩,h⟩;rfl,by rintro ⟨⟨a,b⟩,h⟩;rfl⟩
theorem noEdge :
 let Fib (f:V→ Fin 5)(i:Fin 5):Type:= {v:V//f v=i};
 let pairCount {X Y:Type}[Fintype X][Fintype Y](P:X→ Y→ Prop):ℕ:=Fintype.card {p:X×Y // P p.1 p.2};
 let edges (G:SimpleGraph V)(f:V→ Fin 5)(i j:Fin 5):ℕ:=pairCount (fun u:Fib f i=>fun v:Fib f j=>G.Adj u.val v.val);
 let legal (i j:Fin 5):Prop:=j=i+1∨i=j+1;
 ∀(G:SimpleGraph V)(f:V→ Fin 5)(hom:∀u v,G.Adj u v→ legal (f u) (f v))(i j:Fin 5)(h:¬legal i j), edges G f i j=0:=by
 intro Fib pairCount edges legal G f hom i j h
 dsimp only[edges,pairCount]
 have emp:IsEmpty {p:Fib f i×Fib f j//G.Adj p.1.val p.2.val}:=⟨fun p=>h (by simpa only[p.1.1.2,p.1.2.2] using hom _ _ p.2)⟩
 exact Fintype.card_eq_zero
theorem liftCost :
 let Fib (f:V→ Fin 5)(i:Fin 5):Type:= {v:V//f v=i};
 let pairCount {X Y:Type}[Fintype X][Fintype Y](P:X→ Y→ Prop):ℕ:=Fintype.card {p:X×Y // P p.1 p.2};
 let edges (G:SimpleGraph V)(f:V→ Fin 5)(i j:Fin 5):ℕ:=pairCount (fun u:Fib f i=>fun v:Fib f j=>G.Adj u.val v.val);
 ∀(G:SimpleGraph V)(f:V→ Fin 5)(z:Fin 5→ℝ), (∑u:V,∑v:V,if G.Adj u v then z (f u)*z (f v) else 0)=
 ∑i,∑j,(edges G f i j:ℝ)*z i*z j:=by
 intro Fib pairCount edges G f z
 rw[fiberSum f]
 calc
  _=∑i,∑u:Fib f i,∑j,∑v:Fib f j,if G.Adj u.val v.val then z i*z j else 0:=by
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro u _
   rw[fiberSum f];apply sum_congr rfl;intro j _;apply sum_congr rfl;intro v _
   rw[u.2,v.2]
  _=∑i,∑j,∑u:Fib f i,∑v:Fib f j,if G.Adj u.val v.val then z i*z j else 0:=by
   apply sum_congr rfl;intro i _;rw[sum_comm]
  _=_:=by
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
   have e:∀u:Fib f i,∀v:Fib f j,(if G.Adj u.val v.val then z i*z j else 0)=(if G.Adj u.val v.val then (1:ℝ) else 0)*(z i*z j):=by
    intro u v;split_ifs <;>ring
   simp_rw[e,←sum_mul]
   rw[pairMass];ring
theorem ratioSum :
 let Fib (f:V→ Fin 5)(i:Fin 5):Type:= {v:V//f v=i};
 let weight (f:V→ Fin 5)(i:Fin 5):ℝ:=Fintype.card (Fib f i);
 let pairCount {X Y:Type}[Fintype X][Fintype Y](P:X→ Y→ Prop):ℕ:=Fintype.card {p:X×Y // P p.1 p.2};
 let edges (G:SimpleGraph V)(f:V→ Fin 5)(i j:Fin 5):ℕ:=pairCount (fun u:Fib f i=>fun v:Fib f j=>G.Adj u.val v.val);
 let ratio (G:SimpleGraph V)(f:V→ Fin 5)(i:Fin 5):ℝ:=(edges G f i (i+1):ℝ)/(weight f i*weight f (i+1));
 ∀(G:SimpleGraph V)(f:V→ Fin 5)(wp:∀i,0<weight f i)(nop:∀a:Fib f 0,∀b:Fib f 1,∀c:Fib f 2,∀d:Fib f 3,∀e:Fib f 4,
   ¬(G.Adj a.val b.val∧G.Adj b.val c.val∧G.Adj c.val d.val∧G.Adj d.val e.val∧G.Adj e.val a.val)), ∑i,ratio G f i≤4:=by
 intro Fib weight pairCount edges ratio G f wp nop
 let w:=weight f
 let K:=w 0*w 1*w 2*w 3*w 4
 have kp:0<K:=by dsimp only[K];positivity [wp 0,wp 1,wp 2,wp 3,wp 4]
 have raw:=PentagonCount29.noTransversal
  (fun a:Fib f 0=>fun b:Fib f 1=>G.Adj a.val b.val)
  (fun b:Fib f 1=>fun c:Fib f 2=>G.Adj b.val c.val)
  (fun c:Fib f 2=>fun d:Fib f 3=>G.Adj c.val d.val)
  (fun d:Fib f 3=>fun e:Fib f 4=>G.Adj d.val e.val)
  (fun e:Fib f 4=>fun a:Fib f 0=>G.Adj e.val a.val) nop
 have rreal:(edges G f 0 1:ℝ)*w 2*w 3*w 4+(edges G f 1 2:ℝ)*w 0*w 3*w 4+
  (edges G f 2 3:ℝ)*w 0*w 1*w 4+(edges G f 3 4:ℝ)*w 0*w 1*w 2+
  (edges G f 4 0:ℝ)*w 1*w 2*w 3≤4*K:=by
  dsimp only[w,K,weight,edges]
  norm_cast
  simpa only[Nat.mul_assoc] using raw
 have z:(∑i,ratio G f i)*K≤4*K:=by
  rw[sum_mul]
  have r0:ratio G f 0*K=(edges G f 0 1:ℝ)*w 2*w 3*w 4:=by
   dsimp only[ratio,K,w];change (edges G f 0 1:ℝ) / (weight f 0*weight f 1) * _=_
   field_simp [(wp 0).ne',(wp 1).ne']
  have r1:ratio G f 1*K=(edges G f 1 2:ℝ)*w 0*w 3*w 4:=by
   dsimp only[ratio,K,w];change (edges G f 1 2:ℝ) / (weight f 1*weight f 2) * _=_
   field_simp [(wp 1).ne',(wp 2).ne']
  have r2:ratio G f 2*K=(edges G f 2 3:ℝ)*w 0*w 1*w 4:=by
   dsimp only[ratio,K,w];change (edges G f 2 3:ℝ) / (weight f 2*weight f 3) * _=_
   field_simp [(wp 2).ne',(wp 3).ne']
  have r3:ratio G f 3*K=(edges G f 3 4:ℝ)*w 0*w 1*w 2:=by
   dsimp only[ratio,K,w];change (edges G f 3 4:ℝ) / (weight f 3*weight f 4) * _=_
   field_simp [(wp 3).ne',(wp 4).ne']
  have r4:ratio G f 4*K=(edges G f 4 0:ℝ)*w 1*w 2*w 3:=by
   dsimp only[ratio,K,w];change (edges G f 4 0:ℝ) / (weight f 4*weight f 0) * _=_
   field_simp [(wp 4).ne',(wp 0).ne']
  simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change ratio G f 0*K+(ratio G f 1*K+(ratio G f 2*K+(ratio G f 3*K+ratio G f 4*K)))≤ _
  rw[r0,r1,r2,r3,r4]
  linarith only[rreal]
 by_contra! h
 exact (not_lt_of_ge z) (mul_lt_mul_of_pos_right h kp)
theorem selBox :
 let sel (i:Fin 5)(t:ℝ)(j:Fin 5):ℝ:=(if j=i then 1 else 0)+(if j=i+3 then 1 else 0)+(if j=i+1 then t else 0);
 ∀(i:Fin 5)(t:ℝ)(tn:0≤ t)(tl:t≤1)(j:Fin 5), 0≤ sel i t j∧sel i t j≤1:=by
 intro sel i t tn tl j
 have q:∀i:Fin 5,i≠i+3∧i≠i+1∧i+3≠i+1:=by decide +kernel
 rcases q i with ⟨a,b,c⟩
 by_cases h:j=i
 · subst j;simp[sel,a,b]
 · by_cases s:j=i+3
   · subst j;simp[sel,h,c]
   · by_cases d:j=i+1 <;>simp[sel,h,s,d,tn,tl]
theorem selMass :
 let sel (i:Fin 5)(t:ℝ)(j:Fin 5):ℝ:=(if j=i then 1 else 0)+(if j=i+3 then 1 else 0)+(if j=i+1 then t else 0);
 ∀(w:Fin 5→ℝ)(i:Fin 5)(t:ℝ), ∑j,w j*sel i t j=w i+w (i+3)+w (i+1)*t:=by
 intro sel w i t
 dsimp only[sel]
 simp only[mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
theorem legalSupport :
 let legal (i j:Fin 5):Prop:=j=i+1∨i=j+1;
 ∀i a b:Fin 5,legal a b→(a=i∨a=i+3∨a=i+1)→(b=i∨b=i+3∨b=i+1)→
 (a=i∧b=i+1)∨(a=i+1∧b=i):=by
 intro legal
 dsimp only[legal];decide +kernel
theorem selCost :
 let Fib (f:V→ Fin 5)(i:Fin 5):Type:= {v:V//f v=i};
 let pairCount {X Y:Type}[Fintype X][Fintype Y](P:X→ Y→ Prop):ℕ:=Fintype.card {p:X×Y // P p.1 p.2};
 let edges (G:SimpleGraph V)(f:V→ Fin 5)(i j:Fin 5):ℕ:=pairCount (fun u:Fib f i=>fun v:Fib f j=>G.Adj u.val v.val);
 let legal (i j:Fin 5):Prop:=j=i+1∨i=j+1;
 let sel (i:Fin 5)(t:ℝ)(j:Fin 5):ℝ:=(if j=i then 1 else 0)+(if j=i+3 then 1 else 0)+(if j=i+1 then t else 0);
 ∀(G:SimpleGraph V)(f:V→ Fin 5)(hom:∀u v,G.Adj u v→ legal (f u) (f v))(i:Fin 5)(t:ℝ), (∑u:V,∑v:V,if G.Adj u v then sel i t (f u)*sel i t (f v) else 0)=2*(edges G f i (i+1):ℝ)*t:=by
 intro Fib pairCount edges legal sel G f hom i t
 have lc:(∑u:V,∑v:V,if G.Adj u v then sel i t (f u)*sel i t (f v) else 0)=∑x,∑y,(edges G f x y:ℝ)*sel i t x*sel i t y:=liftCost G f (sel i t)
 rw[lc]
 have neq:∀i:Fin 5,i≠i+3∧i≠i+1∧i+3≠i+1:=by decide +kernel
 obtain ⟨a,b,c⟩:=neq i
 have ss:sel i t i=1:=by simp[sel,a,b]
 have st:sel i t (i+1)=t:=by simp[sel,Ne.symm b,Ne.symm c]
 have pt (x y:Fin 5):(edges G f x y:ℝ)*sel i t x*sel i t y=
   (if x=i∧y=i+1 then (edges G f i (i+1):ℝ)*t else 0)+
   (if x=i+1∧y=i then (edges G f (i+1) i:ℝ)*t else 0):=by
  by_cases q:x=i∧y=i+1
  · obtain ⟨rfl,rfl⟩:=q;simp[ss,st,b]
  · by_cases q2:x=i+1∧y=i
    · obtain ⟨rfl,rfl⟩:=q2;rw[st,ss];simp[Ne.symm b]
    · simp only[q,q2,if_false,add_zero]
      by_cases lg:legal x y
      · by_cases xh:x=i∨x=i+3∨x=i+1
        · by_cases yh:y=i∨y=i+3∨y=i+1
          · rcases legalSupport i x y lg xh yh with hh|hh
            · exact False.elim (q hh)
            · exact False.elim (q2 hh)
          · push Not at yh;simp[sel,yh.1,yh.2.1,yh.2.2]
        · push Not at xh;simp[sel,xh.1,xh.2.1,xh.2.2]
      · have z:edges G f x y=0:=noEdge G f hom x y lg
        rw[z];simp
 have sum2 (a b:Fin 5)(c:ℝ):(∑x:Fin 5,∑y:Fin 5,if x=a∧y=b then c else 0)=c:=by
  calc
   _=∑x:Fin 5,if x=a then c else 0:=by
    apply sum_congr rfl;intro x _;by_cases hx:x=a <;>simp[hx]
   _=_:=by simp
 simp_rw[pt]
 simp only[sum_add_distrib]
 have e:edges G f (i+1) i=edges G f i (i+1):=edgeSym G f (i+1) i
 rw[sum2,sum2,e];ring


-- final actual finite-graph theorem below
theorem cycleSum (w:Fin 5→ℝ)(i:Fin 5):
 w i+w (i+1)+w (i+2)+w (i+3)+w (i+4)=∑j,w j:=by
 simp only[Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 fin_cases i
 · change w 0+w 1+w 2+w 3+w 4=w 0+(w 1+(w 2+(w 3+w 4)))
   ring
 · change w 1+w 2+w 3+w 4+w 0=w 0+(w 1+(w 2+(w 3+w 4)))
   ring
 · change w 2+w 3+w 4+w 0+w 1=w 0+(w 1+(w 2+(w 3+w 4)))
   ring
 · change w 3+w 4+w 0+w 1+w 2=w 0+(w 1+(w 2+(w 3+w 4)))
   ring
 · change w 4+w 0+w 1+w 2+w 3=w 0+(w 1+(w 2+(w 3+w 4)))
   ring

theorem actual :
 let Fib (f:V→ Fin 5)(i:Fin 5):Type:= {v:V//f v=i};
 let weight (f:V→ Fin 5)(i:Fin 5):ℝ:=Fintype.card (Fib f i);
 let pairCount {X Y:Type}[Fintype X][Fintype Y](P:X→ Y→ Prop):ℕ:=Fintype.card {p:X×Y // P p.1 p.2};
 let edges (G:SimpleGraph V)(f:V→ Fin 5)(i j:Fin 5):ℕ:=pairCount (fun u:Fib f i=>fun v:Fib f j=>G.Adj u.val v.val);
 let legal (i j:Fin 5):Prop:=j=i+1∨i=j+1;
 let ratio (G:SimpleGraph V)(f:V→ Fin 5)(i:Fin 5):ℝ:=(edges G f i (i+1):ℝ)/(weight f i*weight f (i+1));
 let sel (i:Fin 5)(t:ℝ)(j:Fin 5):ℝ:=(if j=i then 1 else 0)+(if j=i+3 then 1 else 0)+(if j=i+1 then t else 0);
 let quota (w:Fin 5→ℝ)(T:ℝ)(i:Fin 5):ℝ:=w i*(T/2-w i-w (i+3));
 ∀(G:SimpleGraph V)(f:V→ Fin 5)(hom:∀u v,G.Adj u v→ legal (f u) (f v))(nop:∀a:Fib f 0,∀b:Fib f 1,∀c:Fib f 2,∀d:Fib f 3,∀e:Fib f 4,
   ¬(G.Adj a.val b.val∧G.Adj b.val c.val∧G.Adj c.val d.val∧G.Adj d.val e.val∧G.Adj e.val a.val)), ∃S:Finset V,S.card=Fintype.card V/2∧125*(G.induce (S:Set V)).edgeSet.ncard≤2*(Fintype.card V)^2:=by
 intro Fib weight pairCount edges legal ratio sel quota G f hom nop
 classical
 let T:ℝ:=Fintype.card V
 let w:=weight f
 have wn (i):0≤ w i:=by dsimp only[w,weight];positivity
 have tot:∑i,w i=T:=weightSum f
 have finish (i:Fin 5)(t:ℝ)(tn:0≤ t)(tl:t≤1)
   (mass:T/2≤ w i+w (i+3)+w (i+1)*t)
   (cost:125*(edges G f i (i+1):ℝ)*t≤2*T^2):
   ∃S:Finset V,S.card=Fintype.card V/2∧125*(G.induce (S:Set V)).edgeSet.ncard≤2*(Fintype.card V)^2:=by
  obtain ⟨S,sz,pay⟩:=ErdosRealRounding.round_to G (fun u=>sel i t (f u)) (2*T^2/125) (by positivity)
    (fun u=>selBox i t tn tl (f u)) (by rw[massLift,selMass];exact mass) (by rw[selCost G f hom];linarith only[cost])
  refine ⟨S,sz,?_⟩
  have rr:125*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤2*T^2:=by linarith only[pay]
  dsimp only[T]at rr;exact_mod_cast rr
 by_cases big:∃i:Fin 5,T/2≤ w i+w (i+3)
 · obtain ⟨i,hi⟩:=big
   exact finish i 0 (by norm_num) (by norm_num) (by simp;exact hi) (by simp;positivity)
 have small (i:Fin 5):w i+w (i+3)<T/2:=lt_of_not_ge (fun h=>big ⟨i,h⟩)
 have Tp:0<T:=by linarith only[small 0,wn 0,wn (0+3)]
 have e3:∀i:Fin 5,(i+3)+3=i+1:=by decide +kernel
 have e4:∀i:Fin 5,(i+4)+3=i+2:=by decide +kernel
 have wp (i:Fin 5):0<w i:=by
  by_contra! h
  have z:w i=0:=le_antisymm h (wn i)
  have a:=small (i+3);rw[e3]at a
  have b:=small (i+4);rw[e4]at b
  have d: w i+w (i+1)+w (i+2)+w (i+3)+w (i+4)=T:=(cycleSum w i).trans tot
  linarith only[z,a,b,d]
 obtain ⟨i,cheap⟩:=PentagonScalar29.cheap w (ratio G f) T Tp wn
   (fun i=>div_nonneg (by positivity) (mul_nonneg (wn i) (wn (i+1)))) tot small (ratioSum G f wp nop)
 let d:=T/2-w i-w (i+3)
 let t:=d/w (i+1)
 have dn:0≤ d:=by dsimp only[d];linarith only[small i]
 have dm:d≤ w (i+1):=by
  have a:=small (i+4);rw[e4]at a
  have e: w i+w (i+1)+w (i+2)+w (i+3)+w (i+4)=T:=(cycleSum w i).trans tot
  dsimp only[d];linarith only[a,e]
 have tn:0≤ t:=div_nonneg dn (wp _).le
 have tl:t≤1:=(div_le_one₀ (wp _)).mpr dm
 have eq:w (i+1)*t=d:=by dsimp only[t];field_simp [(wp (i+1)).ne']
 have hh:ratio G f i*quota w T i=(edges G f i (i+1):ℝ)*t:=by
  have wi:weight f i≠0:=(wp i).ne'
  have wj:weight f (i+1)≠0:=(wp (i+1)).ne'
  dsimp only[ratio,quota,t,d,w]
  field_simp [wi,wj]
 have mass:T/2≤ w i+w (i+3)+w (i+1)*t:=by rw[eq];dsimp only[d];linarith
 have cost:125*(edges G f i (i+1):ℝ)*t≤2*T^2:=by
  calc _=125*((edges G f i (i+1):ℝ)*t):=by ring
       _=125*(ratio G f i*quota w T i):=by rw[hh]
       _≤ _:=by change 125*ratio G f i*quota w T i≤2*T^2 at cheap;nlinarith only[cheap]
 exact finish i t tn tl mass cost
end PentagonSparse29


namespace PentagonEdit29
open Finset SimpleGraph
variable {V:Type}[Fintype V][DecidableEq V]
theorem actualNoFive(G:SimpleGraph V)(f:V→ Fin 5)
 (hom:∀u v,G.Adj u v→(f v=f u+1∨f u=f v+1))
 (no5:∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧G.Adj v b∧G.Adj b c∧G.Adj c d∧G.Adj d e∧G.Adj e v):
 ∃S:Finset V,S.card=Fintype.card V/2∧125*(G.induce (S:Set V)).edgeSet.ncard≤2*(Fintype.card V)^2:=by
 apply PentagonSparse29.actual G f hom
 intro a b c d e h
 have nd:[a.val,b.val,c.val,d.val,e.val].Nodup:=by
  apply List.Nodup.of_map f
  simpa only[List.map_cons,List.map_nil,a.2,b.2,c.2,d.2,e.2] using (by decide : ([0,1,2,3,4]:List (Fin 5)).Nodup)
 exact no5 a.val ⟨b.val,c.val,d.val,e.val,nd,h⟩

theorem induceLE(G:SimpleGraph V)(S:Finset V):
 (G.induce (S:Set V)).edgeSet.ncard≤ G.edgeSet.ncard:=by
 classical
 letI : Fintype (↑(S:Set V)):=Subtype.fintype (·∈(S:Set V))
 have h:=congrArg Finset.card (SimpleGraph.map_edgeFinset_induce (s:=(S:Set V)) (G:=G))
 rw[card_map]at h
 have le:((G.induce (S:Set V)).edgeFinset).card≤ G.edgeFinset.card:=h.le.trans (card_le_card inter_subset_left)
 simpa only[SimpleGraph.edgeFinset,Set.ncard_eq_toFinset_card'] using le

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

theorem robust(G H:SimpleGraph V)(f:V→ Fin 5)
 (hom:∀u v,H.Adj u v→(f v=f u+1∨f u=f v+1))
 (no5:∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧H.Adj v b∧H.Adj b c∧H.Adj c d∧H.Adj d e∧H.Adj e v)
 (edit:250*(G.edgeSet\H.edgeSet).ncard≤(Fintype.card V)^2):
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 obtain ⟨S,sz,pay⟩:=actualNoFive H f hom no5
 exact ⟨S,sz,by have z:=edgeDifference G H S;omega⟩

end PentagonEdit29


set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 := by
 intro classify hard V _ G bad tri
 classical
 have finish (sol:∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2):False:=by
  obtain ⟨S,sz,pay⟩:=sol
  exact (not_lt_of_ge pay) (bad (S:Set V) (by rw[Set.ncard_coe_finset,sz];omega))
 by_cases h:∃ (H:SimpleGraph V)(d:DecidableRel H.Adj),
   H.CliqueFree 3 ∧
   (∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧H.Adj v b∧H.Adj b c∧H.Adj c d∧H.Adj d e∧H.Adj e v) ∧
   ((∃f:V→ Fin 5,∀u v,H.Adj u v→(f v=f u+1∨f u=f v+1)) ∨
   {i | (@SimpleGraph.isHermitian_adjMatrix V ℝ H d _ _).eigenvalues i < 0}.ncard ≤ 5) ∧
   250*(G.edgeSet\H.edgeSet).ncard≤(Fintype.card V)^2
 · obtain ⟨H,d,tr,np,kind,ed⟩:=h
   letI := d
   have map:∃f:V→ Fin 5,∀u v,H.Adj u v→(f v=f u+1∨f u=f v+1):=by
    rcases kind with h|h
    · exact h
    · exact classify V H tr np h
   obtain ⟨f,hm⟩:=map
   exact finish (PentagonEdit29.robust G H f hm np ed)
 · exact finish (hard V G tri h)
end OMA.R_Erdos128_erdos_128_R10
