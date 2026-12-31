import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
# Proof of Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R1.H4.R1.H3

Weighted sparse-half proof for the 12-vertex terminal host
`A = #[3584, 3392, 2720, 2496, 2464, 1108, 554, 1052, 538, 325, 163, 31]`.

1. Every maximal induced `C_5`-blowup `B` (26 total, sizes 6..8) satisfies `40 * w(B) ≤ 39`
   on any counterexample weight `w`, obtained by finite blowup transfer of the merged R6.H1
   arbitrary-deletion pentagon theorem `SparseCore40.sparseAfterDeletion` (inlined below
   with original source and credit headers preserved because sibling proof imports are forbidden).
2. Involution symmetry `(1 2)(3 4)(5 6)(7 8)(9 10)` restricts to `orient · w ≥ 0`, and the
   non-trivial independent-set expansion hypothesis `5 w(I) ≥ 1 → 1 + w(I) < 3 w(N(I))`
   adds linear inequalities along tree branches.
3. A finite decision tree closes the remaining polytope using exact integer RLT + SOS
   quadratic certificates over proportional-filling `(T, P, t)`, exact scaled `Scaled01(T)`,
   and exact extreme-point `ExtremePoint(P, k)` tests, encoded compactly as bit-packed hex
   `Nat` leaves and verified via 12-vertex Sidon (Golomb ruler) packing and single-pass
   bitmask checks in `decide +kernel`.

-- Credit: Proportional-filling quadratic test `(T, P, t)` and Sidon-packed bitmask
-- certificate architecture adapted from Left to Solve Erdős #128 host proofs (PR #261787 / H1Mix);
-- arbitrary-deletion pentagon theorem `SparseCore40` and R6 helpers from
-- `@damred`, `@ashnewmanjones`, `@bigdegenenergy` (R6 / R6.H1).
-/

/- Exact merged R6 helpers; proof credit retained above. -/
namespace Erdos128H3.R6Helpers
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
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
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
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

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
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
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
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
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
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
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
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
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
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
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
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

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) (L:ℚ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℚ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℚ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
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
    have eq: (2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
    (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_mark :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := by
  intro mark
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @Erdos128H3.R6Helpers.sum_guard
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  exact @sum_mark

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem symmetric :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := by
  intro energy
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  exact @symmetric

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem linR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := by
  intro energy
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  exact @linR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem quadratic :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
    energy G f f+2*s*energy G f g+s^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @Erdos128H3.R6Helpers.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @Erdos128H3.R6Helpers.linR
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  exact @quadratic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem count :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := by
  intro mark energy
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @Erdos128H3.R6Helpers.sum_guard
  have count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
    have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
      calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
            apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
           _ = _ := by rw[sum_guard,←sum_filter];simp
    unfold energy
    calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
            apply sum_congr rfl;intro x _
            by_cases h:x∈S
            · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
            · simp [mark,h]
         _ = _ :=by rw[sum_guard,Nat.cast_sum]
  exact @count

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem no_edges :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @Erdos128H3.R6Helpers.count
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  exact @no_edges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem scaleR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := by
  intro energy
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  exact @scaleR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mixCost :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
    s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @Erdos128H3.R6Helpers.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @Erdos128H3.R6Helpers.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @Erdos128H3.R6Helpers.scaleR
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring
  exact @mixCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mono_plan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := by
  intro energy halfPlan
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  exact @mono_plan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @Erdos128H3.R6Helpers.count
  have partCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
   energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   rw[count,←two_mul_induce];push_cast;rfl
  exact @partCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem highIndependent {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (B:Finset V){u v:V}(hu:B.card<2*(B.filter (G.Adj u)).card)(hv:B.card<2*(B.filter (G.Adj v)).card):¬G.Adj u v:=by
 intro uv
 have dis:Disjoint (B.filter (G.Adj u)) (B.filter (G.Adj v)):=by
   apply Finset.disjoint_left.mpr
   intro w hwu hwv
   exact tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,(mem_filter.mp hwu).2,(mem_filter.mp hwv).2⟩)
 have size:=card_le_card (union_subset (filter_subset (G.Adj u) B) (filter_subset (G.Adj v) B))
 rw[card_union_of_disjoint dis]at size;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem twoShoreExact :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := by
  intro mark energy halfPlan
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @Erdos128H3.R6Helpers.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @Erdos128H3.R6Helpers.mixCost
  have twoShoreExact {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B:Finset V)(disj:Disjoint A B)(u v:ℚ)(u0:0≤ u)(u1:u≤1)(v0:0≤ v)(v1:v≤1)
   (mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)):=by
   let f:=fun x:V=>u*mark A x+v*mark B x
   have box (x:V):0≤ f x ∧ f x≤1:=by
     by_cases xa:x∈A
     · have xb:x∉B:=fun h=>Finset.disjoint_left.mp disj xa h
       simpa[f,mark,xa,xb] using And.intro u0 u1
     · by_cases xb:x∈B
       · simpa[f,mark,xa,xb] using And.intro v0 v1
       · simp[f,mark,xa,xb]
   refine ⟨f,box,?_,?_⟩
   · dsimp[f];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark];exact mass
   · dsimp[f];rw[mixCost];apply le_of_eq;ring
  exact @twoShoreExact

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lowTraffic :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @Erdos128H3.R6Helpers.count
  have lowTraffic {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](L B:Finset V)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card):
   2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card:=by
   rw[count];exact_mod_cast (show 2*(∑x∈L,(B.filter (G.Adj x)).card)≤ L.card*B.card by
     rw[mul_sum]
     calc _ ≤ ∑_x∈L,B.card:=Finset.sum_le_sum low
          _ = _:=by simp)
  exact @lowTraffic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markPairCap :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @Erdos128H3.R6Helpers.count
  have markPairCap {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
   energy G (mark S) (mark T)≤(S.card:ℚ)*T.card:=by
   rw[count]
   have h:(∑x∈S,(T.filter (G.Adj x)).card)≤ S.card*T.card:=by
     calc _ ≤ ∑_x∈S,T.card:=by apply sum_le_sum;intro x _;exact card_le_card (filter_subset _ _)
          _ = _:=by simp
   exact_mod_cast h
  exact @markPairCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markJoin :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := by
  intro mark
  have markJoin {V:Type}[DecidableEq V](E B:Finset V)(d:Disjoint E B):
   mark (E∪B) = fun v=>mark E v+1*mark B v:=by
   funext v
   by_cases e:v∈E
   · have b:v∉B:=fun b=>Finset.disjoint_left.mp d e b
     simp[mark,e,b]
   · by_cases b:v∈B <;> simp[mark,e,b]
  exact @markJoin

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpNeighborFill :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := by
  intro mark energy halfPlan
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @Erdos128H3.R6Helpers.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @Erdos128H3.R6Helpers.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @Erdos128H3.R6Helpers.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @Erdos128H3.R6Helpers.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @Erdos128H3.R6Helpers.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @Erdos128H3.R6Helpers.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @Erdos128H3.R6Helpers.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @Erdos128H3.R6Helpers.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @Erdos128H3.R6Helpers.markJoin
  have sharpNeighborFill {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B E:Finset V)(dj:Disjoint L B)(sub:E⊆L)(ind:∀u∈E,∀v∈E,¬G.Adj u v)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card)(g:ℚ)(g0:0≤ g)(lg:g<L.card)
   (save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B))(mass:g+B.card=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)):=by
   let e:ℚ:=E.card;let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard
   have z:=no_edges G E E ind
   have EB:Disjoint E B:=Disjoint.mono_left sub dj
   have cl:2*energy G (mark E) (mark B)≤ e*b:=lowTraffic G E B (fun w h=>low w (sub h))
   by_cases enough:g≤ e
   · by_cases ez:e=0
     · have gz:g=0:=by linarith only[enough,ez,g0]
       have p:=twoShoreExact G E B EB 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only[gz,mass])
       rw[partCount G B]at p
       apply mono_plan p;rw[gz];ring_nf;rfl
     have ep:0<e:=lt_of_le_of_ne (by dsimp[e];positivity) (Ne.symm ez)
     let u:=g/e
     have u0:0≤ u:=div_nonneg g0 ep.le
     have ue:u*e=g:=div_mul_cancel₀ _ ez
     have p:=twoShoreExact G E B EB u 1 u0 ((div_le_one ep).2 enough) (by norm_num) (by norm_num) (by change u*e+1*b=_;linarith only[ue,mass])
     rw[z,partCount G B]at p
     apply mono_plan p
     change _ ≤ y+g*(b/2)
     change _ ≤ e*b at cl
     have bound:=mul_le_mul_of_nonneg_left cl u0
     rw[←ue];dsimp[y];nlinarith only[bound]
   · let F:=L\E;let f:ℚ:=F.card
     have length:F.card+E.card=L.card:=by dsimp[F];exact card_sdiff_add_card_eq_card sub
     have len:f+e=(L.card:ℚ):=by dsimp[f,e];exact_mod_cast length
     have ep:e<g:=lt_of_not_ge enough
     have fp:0<f:=by linarith only[len,ep,lg]
     let u:=(g-e)/f
     have u0:0≤ u:=div_nonneg (sub_nonneg.mpr ep.le) fp.le
     have u1:u≤1:=(div_le_one fp).2 (by linarith only[lg,len])
     have uf:u*f=g-e:=div_mul_cancel₀ _ fp.ne'
     have Fs:F⊆L:=sdiff_subset
     have fE:Disjoint F E:=Finset.disjoint_left.mpr (fun _ hx he=>(mem_sdiff.mp hx).2 he)
     have fB:Disjoint F B:=Disjoint.mono_left Fs dj
     have fU:Disjoint F (E∪B):=Finset.disjoint_union_right.mpr ⟨fE,fB⟩
     have qu:(↑((E∪B).card):ℚ)=e+b:=by rw[card_union_of_disjoint EB];dsimp[e,b];push_cast;rfl
     have p:=twoShoreExact G F (E∪B) fU u 1 u0 u1 (by norm_num) (by norm_num) (by change u*f+1*_=_;rw[qu];linarith only[mass,uf])
     rw[markJoin E B EB,quadratic,linR,z,partCount G B]at p
     have FF:energy G (mark F) (mark F)≤ f*f:=markPairCap G F F
     have FE:energy G (mark F) (mark E)≤ f*e:=markPairCap G F E
     have FB:2*energy G (mark F) (mark B)≤ f*b:=lowTraffic G F B (fun w h=>low w (Fs h))
     have ff:=mul_le_mul_of_nonneg_left FF (sq_nonneg u);have fe:=mul_le_mul_of_nonneg_left FE u0;have fb:=mul_le_mul_of_nonneg_left FB u0
     have ge:g=u*f+e:=by linarith only[uf]
     change g*(g-e)≤ e*(b/2)-energy G (mark E) (mark B) at save
     apply mono_plan p
     change _≤ y+g*(b/2)
     rw[ge]at save ⊢
     dsimp[y];nlinarith only[ff,fe,fb,save,sq_nonneg (u*f)]
  exact @sharpNeighborFill

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem insertInduced :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (B:Finset V) (v:V) (_out:v∉B), ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card := by
  intro mark energy
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @Erdos128H3.R6Helpers.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @Erdos128H3.R6Helpers.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @Erdos128H3.R6Helpers.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @Erdos128H3.R6Helpers.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @Erdos128H3.R6Helpers.markJoin
  have insertInduced {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (B:Finset V)(v:V)(out:v∉B):
   ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card:=by
   have form:insert v B=({v}:Finset V)∪B:=by simp
   have dj:Disjoint ({v}:Finset V) B:=by simpa using out
   have z:energy G (mark {v}) (mark {v})=0:=no_edges G _ _ (by intro x hx y hy;simp_all)
   have c:energy G (mark {v}) (mark B)=((B.filter (G.Adj v)).card:ℚ):=by simp[count]
   have h:=partCount G (insert v B)
   have u:mark (insert v B)=fun x=>mark {v} x+1*mark B x:=by rw[form,markJoin _ _ dj]
   rw[u,quadratic,z,c,partCount G B]at h
   change ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=_
   linarith only[h]
  exact @insertInduced

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem growSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (S:Finset V)(k:ℕ)(start:S.card≤ k)(g:ℚ):
 ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
 (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)):=by
 classical
 let P(T:Finset V):Prop:=S⊆T ∧ T.card≤ k ∧
   ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((T.card:ℚ)-S.card)
 let F:Finset (Finset V):=univ.filter P
 have non:F.Nonempty:=by refine ⟨S,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simpa [P] using start
 obtain ⟨B,hB,best⟩:=exists_max_image F (fun T=>T.card) non
 obtain ⟨ss,sz,cost⟩:= (show P B from (mem_filter.mp hB).2)
 refine ⟨B,ss,sz,cost,?_⟩
 by_cases full:B.card=k
 · exact Or.inl full
 · right;intro w out;by_contra! h
   have newSize:(insert w B).card=B.card+1:=card_insert_of_notMem out
   have nq:((insert w B).card:ℚ)=(B.card:ℚ)+1:=by exact_mod_cast newSize
   have inc:=insertInduced G B w out
   have ins:P (insert w B):=by
     refine ⟨ss.trans (subset_insert _ _),by omega,?_⟩
     rw[nq];linarith only[cost,h,inc]
   have large:=best (insert w B) (mem_filter.mpr ⟨mem_univ _,ins⟩)
   change (insert w B).card≤ B.card at large;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem swapNeighborWeights {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (L B:Finset V)(f:V→ℚ):
 (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w:=by
 simp_rw[sum_filter];rw[sum_comm];apply sum_congr rfl;intro w _
 calc (∑ v∈B, if G.Adj v w then f w else 0)=∑v∈B, if G.Adj w v then f w else 0:=by
        apply sum_congr rfl;intro v _;by_cases e:G.Adj v w
        · simp[e,e.symm]
        · have e2:¬ G.Adj w v:=fun h=>e h.symm
          simp[e,e2]
      _= _:=by rw[←sum_filter];simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gainWitness :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @Erdos128H3.R6Helpers.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @Erdos128H3.R6Helpers.swapNeighborWeights
  have gainWitness {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B:Finset V)(g:ℚ)(g0:0≤ g)(many:2*g≤ L.card)(bp:B.Nonempty)
   (upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card)(lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)):
   ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B):=by
   let d(w:V):ℚ:=(B.filter (G.Adj w)).card
   let E(v:V):=L.filter (G.Adj v)
   let b:ℚ:=B.card;let l:ℚ:=L.card
   have b0:0≤ b:=by dsimp[b];positivity
   have recover(v:V):∑w∈E v,(b/2-d w)=(E v).card*(b/2)-energy G (mark (E v)) (mark B):=by
     rw[sum_sub_distrib,count,Nat.cast_sum];simp[d]
   have sumE:(∑v∈B,((E v).card:ℚ))=∑w∈L,d w:=by
     simpa [E,d] using swapNeighborWeights G L B (fun _=>1)
   have total:(∑v∈B,∑w∈E v,(b/2-d w))=∑w∈L,d w*(b/2-d w):=swapNeighborWeights G L B _
   have lo:g*(l*(b/2)-∑w∈L,d w)≤∑w∈L,d w*(b/2-d w):=by
     have h:=sum_le_sum (s:=L) (fun w hw=>mul_le_mul_of_nonneg_right (lower w hw) (show 0≤ b/2-d w by
       have hh:2*d w≤ b:=by dsimp[b,d];exact_mod_cast upper w hw
       linarith only[hh]))
     rw[←mul_sum,sum_sub_distrib]at h;simpa [l]using h
   have left:(∑v∈B,g*(g-(E v).card))=b*g^2-g*(∑w∈L,d w):=by
     rw[←mul_sum,sum_sub_distrib,sumE];simp only[sum_const,nsmul_eq_mul];dsimp[b];ring
   by_contra! h
   have ht:=sum_lt_sum_of_nonempty bp (fun v hv=>show (∑w∈E v,(b/2-d w))<g*(g-(E v).card) by
     rw[recover];exact lt_of_not_ge (h v hv))
   rw[total,left]at ht
   have mn:=mul_le_mul_of_nonneg_right many (mul_nonneg g0 b0)
   change 2*g*(g*b)≤ l*(g*b) at mn
   linarith only[lo,ht,mn]
  exact @gainWitness

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedExtend :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
    (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := by
  intro mark energy halfPlan
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @Erdos128H3.R6Helpers.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @Erdos128H3.R6Helpers.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @Erdos128H3.R6Helpers.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @Erdos128H3.R6Helpers.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @Erdos128H3.R6Helpers.gainWitness
  have seedExtend {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(low:3*Fintype.card V≤8*S.card)(small:S.card≤ Fintype.card V/2)
   (maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
      (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2:=by
   classical
   let n:ℚ:=Fintype.card V;let s:ℚ:=S.card;let r:=n/2-s
   let y0:ℚ:=(G.induce (S:Set V)).edgeSet.ncard
   have sn0:0≤ s:=by dsimp[s];positivity
   have smallN:2*S.card≤ Fintype.card V:=by omega
   have sn:2*s≤ n:=by dsimp only[s,n];exact_mod_cast smallN
   have lower:3*n≤8*s:=by dsimp only[s,n];exact_mod_cast low
   have r0:0≤ r:=by dsimp[r];linarith only[sn]
   obtain ⟨B,sub,sz,cost,stop⟩:=growSeed G S (Fintype.card V/2) small r
   let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard;let g:=n/2-b
   have bs:s≤ b:=by dsimp[s,b];exact_mod_cast card_le_card sub
   have szN:2*B.card≤ Fintype.card V:=by omega
   have bn:2*b≤ n:=by dsimp[b,n];exact_mod_cast szN
   have g0:0≤ g:=by dsimp[g];linarith only[bn]
   have gr:g≤ r:=by dsimp[g,r];linarith only[bs]
   change y≤ y0+r*(b-s) at cost
   by_cases full:B.card=Fintype.card V/2
   · refine ⟨B,full,?_⟩
     have m:=mul_nonneg r0 (show 0≤ s/2-(b-s) by linarith only[bn,lower,sn0])
     change y≤ y0+s*r/2;linarith only[cost,m]
   have stable:=stop.resolve_left full
   have gpN:2*B.card<Fintype.card V:=by omega
   have gp:0<g:=by
     have h:2*b<n:=by dsimp only[b,n];exact_mod_cast gpN
     dsimp[g];linarith only[h]
   let A:=Bᶜ
   let L:=A.filter (fun w=>2*(B.filter (G.Adj w)).card≤ B.card)
   let J:=A\L
   have cardA:A.card+B.card=Fintype.card V:=card_compl_add_card B
   have cardJ:J.card+L.card=A.card:=card_sdiff_add_card_eq_card (filter_subset _ A)
   have indJ:∀u∈J,∀v∈J,¬G.Adj u v:=by
     intro u hu v hv
     have huA: u∈A :=(mem_sdiff.mp hu).1;have hvA:v∈A:=(mem_sdiff.mp hv).1
     have huL:u∉L:=(mem_sdiff.mp hu).2;have hvL:v∉L:=(mem_sdiff.mp hv).2
     apply highIndependent G tri B
     · exact lt_of_not_ge (fun h=>huL (mem_filter.mpr ⟨huA,h⟩))
     · exact lt_of_not_ge (fun h=>hvL (mem_filter.mpr ⟨hvA,h⟩))
   have cap:=maximum J indJ
   have manyN:Fintype.card V≤2*B.card+L.card:=by have h:=card_le_card sub;omega
   have many:2*g≤ L.card:=by
     have h:n≤2*b+L.card:=by dsimp only[n,b];exact_mod_cast manyN
     dsimp[g];linarith only[h]
   have lowL(w:V)(hw:w∈L):2*(B.filter (G.Adj w)).card≤ B.card:=(mem_filter.mp hw).2
   have lowerL(w:V)(hw:w∈L):g≤((B.filter (G.Adj w)).card:ℚ):=by
     have ha:w∈A:=(mem_filter.mp hw).1
     have hn:w∉B:=mem_compl.mp ha
     exact gr.trans (stable w hn).le
   have nonB:B.Nonempty:=card_pos.mp (by have h:=card_le_card sub;omega)
   obtain ⟨v,hv,save⟩:=gainWitness G L B g g0 many nonB lowL lowerL
   let E:=L.filter (G.Adj v)
   have ed:Disjoint L B:=Finset.disjoint_left.mpr (fun x hx hb=>mem_compl.mp (show x∈A from (mem_filter.mp hx).1) hb)
   have indE:∀x∈E,∀w∈E,¬G.Adj x w:=by
     intro x hx w hw he
     exact tri {v,x,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hw).2,he⟩)
   have pl:=sharpNeighborFill G L B E ed (filter_subset _ _) indE lowL g g0 (by linarith only[gp,many]) save
        (by change g+b=n/2;dsimp[g];ring)
   have m:=mul_nonneg (sub_nonneg.mpr bs) (show 0≤ b-3*r by dsimp[r];linarith only[bs,lower])
   have endp:y+g*(b/2)≤ y0+s*r/2:=by dsimp[r,g]at *;linarith only[cost,m]
   have ans:=mono_plan pl endp
   obtain ⟨w,box,mass,bound⟩:=ans
   have elem:0≤ y0+s*r/2:=by dsimp[y0];positivity
   obtain ⟨T,eq,le⟩:=round_to G w (y0+s*r/2)
      elem box mass.ge (show energy G w w≤2*(y0+s*r/2) by linarith)
   exact ⟨T,eq,le⟩
  exact @seedExtend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentFloor :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @Erdos128H3.R6Helpers.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @Erdos128H3.R6Helpers.partCount
  have independentFloor {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (J:Finset V)(ind:∀u∈J,∀v∈J,¬G.Adj u v)(big:Fintype.card V/2≤ J.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big
   have h:=no_edges G T T (fun x hx y hy=>ind x (sub hx) y (sub hy))
   rw[partCount G T]at h
   have hz:(G.induce (T:Set V)).edgeSet.ncard=0:=by exact_mod_cast (show ((G.induce (T:Set V)).edgeSet.ncard:ℚ)=0 by linarith)
   exact ⟨T,sz,by rw[hz,Nat.mul_zero];exact Nat.zero_le _⟩
  exact @independentFloor

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem robustSparseSeed :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @Erdos128H3.R6Helpers.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @Erdos128H3.R6Helpers.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @Erdos128H3.R6Helpers.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @Erdos128H3.R6Helpers.independentFloor
  have robustSparseSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(lo:2*Fintype.card V≤5*S.card)(small:S.card≤ Fintype.card V/2)
   (seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let P(T:Finset V):Prop:=∀u∈T,∀v∈T,¬G.Adj u v
   let F:Finset (Finset V):=univ.filter P
   have non:F.Nonempty:=by refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simp[P]
   obtain ⟨J,hJ,best⟩:=exists_max_image F (fun T=>T.card) non
   have independent:P J:=(mem_filter.mp hJ).2
   have universal:∀T:Finset V,P T→T.card≤ J.card:=fun T h=>best T (mem_filter.mpr ⟨mem_univ _,h⟩)
   have out (T:Finset V)(size:T.card=Fintype.card V/2)(cost:((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2/50):
       ∃A:Finset V,A.card=Fintype.card V/2 ∧ 50*(G.induce (A:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
     exact ⟨T,size,by exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith)⟩
   by_cases bigger:J.card≤ S.card
   · obtain ⟨T,sz,le⟩:=seedExtend G tri S (by omega) small (fun A h=>(universal A h).trans bigger)
     exact out T sz (le.trans seed)
   by_cases big:Fintype.card V/2≤ J.card
   · exact independentFloor G J independent big
   have smallJ:J.card≤ Fintype.card V/2:=le_of_not_ge big
   obtain ⟨T,sz,le⟩:=seedExtend G tri J (by omega) smallJ universal
   have hz:=no_edges G J J independent
   rw[partCount G J]at hz
   have l:2*(Fintype.card V:ℚ)≤5*(J.card:ℚ):=by exact_mod_cast (show 2*Fintype.card V≤5*J.card by omega)
   have n0:0≤(Fintype.card V:ℚ):=by positivity
   have z:=mul_nonneg (show 0≤(J.card:ℚ)-(2/5)*(Fintype.card V:ℚ) by linarith only[l])
          (show 0≤(J.card:ℚ)-(1/10)*(Fintype.card V:ℚ) by linarith only[l,n0])
   exact out T sz (by linarith only[hz,z,le])
  exact @robustSparseSeed

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem legalCount :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5→Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5→Bool)):ℕ:=pentSlots m-2;
  ∀m:(Fin 5→Bool),pentLegal m=true→pentSlots m=2+pentCharge m := by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have legalCount:∀m:(Fin 5→Bool),pentLegal m=true→pentSlots m=2+pentCharge m:=by decide +kernel
  exact @legalCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem commonCount :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5→Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5→Bool)):ℕ:=pentSlots m-2;
  ∀a b:(Fin 5→Bool),pentLegal a=true→pentLegal b=true→pentDisjoint a b=true→
 (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b := by
  intro pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have commonCount:∀a b:(Fin 5→Bool),pentLegal a=true→pentLegal b=true→pentDisjoint a b=true→
   (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b:=by decide +kernel
  exact @commonCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ownCore :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀j i:Fin 5,pentKeep (pentCycle j) i=true→pentCycle i j=true := by
  intro pentCycle pentDisjoint pentKeep
  have ownCore:∀j i:Fin 5,pentKeep (pentCycle j) i=true→pentCycle i j=true:=by decide +kernel
  exact @ownCore

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem selectedNoHit :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀m:(Fin 5→Bool),∀i j:Fin 5,pentKeep m i=true→pentCycle i j=true→m j=false := by
  intro pentCycle pentDisjoint pentKeep
  have selectedNoHit:∀m:(Fin 5→Bool),∀i j:Fin 5,pentKeep m i=true→pentCycle i j=true→m j=false:=by decide +kernel
  exact @selectedNoHit

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chargeCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Fin 5→Finset V) (O:Finset V) (c:V→ℚ) (_c0:∀v,0≤ c v) (_sites:∀v,∑i:Fin 5,mark (S i) v=2+c v) (_pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v), (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
 (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v) := by
  intro mark energy
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @Erdos128H3.R6Helpers.sum_mark
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @Erdos128H3.R6Helpers.partCount
  have chargeCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (S:Fin 5→Finset V)(O:Finset V)(c:V→ℚ)(c0:∀v,0≤ c v)
   (sites:∀v,∑i:Fin 5,mark (S i) v=2+c v)
   (pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v):
   (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
   (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v):=by
   constructor
   · calc (∑i:Fin 5,((S i).card:ℚ))=∑i:Fin 5,∑v:V,mark (S i) v:=by simp_rw [sum_mark]
          _=∑v:V,∑i:Fin 5,mark (S i) v:=sum_comm
          _=2*(Fintype.card V:ℚ)+∑v:V,c v:=by simp_rw[sites];rw[sum_add_distrib];simp;ring
   · let E(i:Fin 5)(u v:V):ℚ:=if G.Adj u v then mark (S i) u*mark (S i) v else 0
     have h(u v:V):∑i:Fin 5,E i u v≤ c u*mark O v+mark O u*c v:=by
       by_cases e:G.Adj u v
       · simpa only[E,if_pos e]using pairs u v e
       · simp only[E,if_neg e,sum_const_zero]
         exact add_nonneg (mul_nonneg (c0 u) (by simp[mark];positivity)) (mul_nonneg (by simp[mark];positivity) (c0 v))
     have each(i:Fin 5):∑u:V,∑v:V,E i u v=2*((G.induce (S i:Set V)).edgeSet.ncard:ℚ):=partCount G (S i)
     have large:∑i:Fin 5,∑u:V,∑v:V,E i u v≤2*((O.card:ℚ)*(∑v:V,c v)):=by
       calc ∑i:Fin 5,∑u:V,∑v:V,E i u v=∑u:V,∑i:Fin 5,∑v:V,E i u v:=sum_comm
            _=∑u:V,∑v:V,∑i:Fin 5,E i u v:=sum_congr rfl fun u _=>sum_comm
            _≤∑u:V,∑v:V,(c u*mark O v+mark O u*c v):=sum_le_sum fun u _=>sum_le_sum fun v _=>h u v
            _=2*((O.card:ℚ)*(∑v:V,c v)):=by simp only[sum_add_distrib,←mul_sum,←sum_mul,sum_mark];ring
     simp_rw [each]at large
     rw[←mul_sum]at large
     linarith only[large]
  exact @chargeCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slope15 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(A:Finset V)
 (small:A.card≤ Fintype.card V/2)
 (good:100*((G.induce (A:Set V)).edgeSet.ncard:ℚ)+6*(Fintype.card V:ℚ)^2≤
 15*(Fintype.card V:ℚ)*A.card):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let n:ℚ:=Fintype.card V;let a:ℚ:=A.card;let x:ℚ:=(G.induce (A:Set V)).edgeSet.ncard
 change 100*x+6*n^2≤15*n*a at good
 have n0:0≤ n:=by dsimp[n];positivity
 have x0:0≤ x:=by dsimp[x];positivity
 by_cases zero:n=0
 · have card:Fintype.card V=0:=by dsimp only[n]at zero;exact_mod_cast zero
   exact independentFloor G ∅ (by simp) (by simp[card])
 have np:0<n:=lt_of_le_of_ne n0 (Ne.symm zero)
 have mass:2*n≤5*a:=by by_contra! h;nlinarith only[mul_pos np (sub_pos.mpr h),good,x0]
 apply robustSparseSeed G tri A (by dsimp only[n,a]at mass;exact_mod_cast mass) small
 change x+a*(n/2-a)/2≤ n^2/50
 nlinarith only[good,sq_nonneg (5*a-2*n)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem chooseOfTrial {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(S:Fin 5→Finset V)
 (large:∀i,Fintype.card V/2<(S i).card → 50*(G.induce (S i:Set V)).edgeSet.ncard≤(Fintype.card V)^2)
 (avg:100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*(Fintype.card V:ℚ)^2≤
 15*(Fintype.card V:ℚ)*(∑i:Fin 5,((S i).card:ℚ))):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 by_contra no
 have worse(i:Fin 5):15*(Fintype.card V:ℚ)*(S i).card<
      100*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)+6*(Fintype.card V:ℚ)^2:=by
   by_contra! h
   by_cases small:(S i).card≤ Fintype.card V/2
   · exact no (slope15 G tri _ small h)
   have big:=lt_of_not_ge small
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big.le
   have edges:=two_mul_induce G T
   have mono:(G.induce (T:Set V)).edgeSet.ncard≤(G.induce (S i:Set V)).edgeSet.ncard:=by
     have hp:=two_mul_induce G (S i)
     have term:∑v∈T,(T.filter (G.Adj v)).card≤∑v∈T,((S i).filter (G.Adj v)).card:=
       sum_le_sum fun v _=>card_le_card (filter_subset_filter _ sub)
     have zz:=sum_le_sum_of_subset_of_nonneg sub (f:=fun v=>((S i).filter (G.Adj v)).card) (by simp)
     omega
   exact no ⟨T,sz,(Nat.mul_le_mul_left 50 mono).trans (large i big)⟩
 have ss:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun i _=>worse i)
 simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]at ss
 norm_num at ss
 linarith only[ss,avg]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem confined :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S O:Finset V) (_onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2 := by
  intro mark energy
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @Erdos128H3.R6Helpers.sum_mark
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @Erdos128H3.R6Helpers.partCount
  have confined {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (S O:Finset V)(onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O):
   2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2:=by
   have point(u v:V):(if G.Adj u v then mark S u*mark S v else 0)≤ mark O u*mark O v:=by
     by_cases e:G.Adj u v
     · by_cases us:u∈S
       · by_cases vs:v∈S
         · obtain ⟨uo,vo⟩:=onlyO u us v vs e;simp[e,mark,us,vs,uo,vo]
         · simp [e,mark,vs];positivity
       · simp [e,mark,us];positivity
     · simp [e,mark];positivity
   calc 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=energy G (mark S) (mark S):=(partCount G S).symm
        _≤ ∑u:V,∑v:V,mark O u*mark O v:=sum_le_sum fun u _=>sum_le_sum fun v _=>point u v
        _=(O.card:ℚ)^2:=by simp only[←mul_sum,←sum_mul,sum_mark];ring
  exact @confined

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maskTransfer :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  let pentSlots(m:(Fin 5→Bool)):ℕ:=∑i:Fin 5,if pentKeep m i then 1 else 0;
  let pentCharge(m:(Fin 5→Bool)):ℕ:=pentSlots m-2;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (m:V→(Fin 5→Bool)) (O:Finset V) (_bound:20*O.card≤3*Fintype.card V) (_ok:∀v,pentLegal (m v)=true) (_compat:∀u v,G.Adj u v→pentDisjoint (m u) (m v)=true) (_forbidCore:∀u v,G.Adj u v→u∉O→∀i,pentKeep (m u) i=true→pentKeep (m v) i=false), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark pentCycle pentLegal pentDisjoint pentKeep pentSlots pentCharge
  have legalCount : ∀m:(Fin 5→Bool),pentLegal m=true→pentSlots m=2+pentCharge m := @Erdos128H3.R6Helpers.legalCount
  have commonCount : ∀a b:(Fin 5→Bool),pentLegal a=true→pentLegal b=true→pentDisjoint a b=true→
     (∑i:Fin 5,if pentKeep a i && pentKeep b i then 1 else 0)≤ pentCharge a+pentCharge b := @Erdos128H3.R6Helpers.commonCount
  have chargeCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Fin 5→Finset V) (O:Finset V) (c:V→ℚ) (_c0:∀v,0≤ c v) (_sites:∀v,∑i:Fin 5,mark (S i) v=2+c v) (_pairs:∀u v,G.Adj u v → ∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v), (∑i:Fin 5,((S i).card:ℚ))=2*(Fintype.card V:ℚ)+∑v:V,c v ∧
     (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ O.card*(∑v:V,c v) := @Erdos128H3.R6Helpers.chargeCount
  have chooseOfTrial : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (S:Fin 5→Finset V) (_large:∀i,Fintype.card V/2<(S i).card → 50*(G.induce (S i:Set V)).edgeSet.ncard≤(Fintype.card V)^2) (_avg:100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*(Fintype.card V:ℚ)^2≤
     15*(Fintype.card V:ℚ)*(∑i:Fin 5,((S i).card:ℚ))), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @Erdos128H3.R6Helpers.chooseOfTrial
  have confined : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S O:Finset V) (_onlyO:∀u∈S,∀v∈S,G.Adj u v → u∈O ∧ v∈O), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(O.card:ℚ)^2 := @Erdos128H3.R6Helpers.confined
  have maskTransfer {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (m:V→(Fin 5→Bool))(O:Finset V)(bound:20*O.card≤3*Fintype.card V)
   (ok:∀v,pentLegal (m v)=true)(compat:∀u v,G.Adj u v→pentDisjoint (m u) (m v)=true)
   (forbidCore:∀u v,G.Adj u v→u∉O→∀i,pentKeep (m u) i=true→pentKeep (m v) i=false):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let S(i:Fin 5):Finset V:=univ.filter fun v=>pentKeep (m v) i=true
   let c(v:V):ℚ:=pentCharge (m v)
   let n:ℚ:=Fintype.card V;let a:ℚ:=O.card
   have ratio:20*a≤3*n:=by dsimp[a,n];exact_mod_cast bound
   have a0:0≤ a:=by dsimp[a];positivity
   have n0:0≤ n:=by dsimp[n];positivity
   have cn(v:V):0≤ c v:=by dsimp[c];positivity
   have mk(i:Fin 5)(v:V):mark (S i) v=(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ):=by
     by_cases h:pentKeep (m v) i=true <;>simp[mark,S,h]
   have card(v:V):∑i:Fin 5,mark (S i) v=2+c v:=by
     simp_rw[mk]
     change (∑i:Fin 5,(((if pentKeep (m v) i then 1 else 0):ℕ):ℚ))=2+(pentCharge (m v):ℚ)
     exact_mod_cast legalCount (m v) (ok v)
   have none(u v:V)(ed:G.Adj u v)(uo:u∉O)(i:Fin 5):mark (S i) u*mark (S i) v=0:=by
     by_cases ku:pentKeep (m u) i=true
     · simp [mk,forbidCore u v ed uo i ku]
     · simp [mk,ku]
   have point(u v:V)(ed:G.Adj u v):∑i:Fin 5,mark (S i) u*mark (S i) v ≤ c u*mark O v+mark O u*c v:=by
     by_cases uo:u∈O
     · by_cases vo:v∈O
       · simp only[mark,if_pos uo,if_pos vo,mul_one,one_mul]
         have hr:=commonCount (m u) (m v) (ok u) (ok v) (compat u v ed)
         have eq(i:Fin 5):mark (S i) u*mark (S i) v=
             (((if pentKeep (m u) i && pentKeep (m v) i then 1 else 0):ℕ):ℚ):=by
           by_cases h:pentKeep (m u) i=true <;>by_cases h':pentKeep (m v) i=true <;>simp[mk,h,h']
         change (∑i:Fin 5,mark (S i) u*mark (S i) v)≤ c u+c v
         simp_rw[eq];dsimp only[c];exact_mod_cast hr
       · have nz(i:Fin 5):mark (S i) u*mark (S i) v=0:=by rw[mul_comm];exact none v u ed.symm vo i
         simp_rw[nz];simp only[sum_const_zero,mark,if_pos uo,if_neg vo,mul_zero,one_mul,zero_add];exact cn v
     · simp_rw[none u v ed uo];simp only[sum_const_zero]
       exact add_nonneg (mul_nonneg (cn u) (by unfold mark;split <;>norm_num)) (mul_nonneg (by unfold mark;split <;>norm_num) (cn v))
   have ⟨mass,cost⟩:=chargeCount G S O c cn card point
   refine chooseOfTrial G tri S ?_ ?_
   · intro i _
     have conf:2*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)≤ a^2:=by
       apply confined G (S i) O
       intro u hu v hv ed
       have ku:pentKeep (m u) i=true:=(mem_filter.mp hu).2
       have kv:pentKeep (m v) i=true:=(mem_filter.mp hv).2
       constructor
       · by_contra uno;have zz:=forbidCore u v ed uno i ku;rw[kv]at zz;contradiction
       · by_contra vno;have zz:=forbidCore v u ed.symm vno i kv;rw[ku]at zz;contradiction
     have sq:0≤(3*n-20*a)*(3*n+20*a):=mul_nonneg (sub_nonneg.mpr ratio) (by positivity)
     have h:50*((G.induce (S i:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by nlinarith only[sq,conf,sq_nonneg n]
     dsimp only[n]at h;exact_mod_cast h
   · change 100*(∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))+30*n^2≤15*n*(∑i:Fin 5,((S i).card:ℚ))
     change (∑i:Fin 5,((S i).card:ℚ))=2*n+∑v:V,c v at mass
     change (∑i:Fin 5,((G.induce (S i:Set V)).edgeSet.ncard:ℚ))≤ a*(∑v:V,c v) at cost
     have cs:0≤∑v:V,c v:=sum_nonneg fun v _=>cn v
     rw[mass];nlinarith only[cost,mul_nonneg (sub_nonneg.mpr ratio) cs]
  exact @maskTransfer

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hostPentagonFifteen :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pentLegal(m:(Fin 5→Bool)):Bool:=decide (∀i j:Fin 5,m i=true → m j=true → pentCycle i j=false);
  let pentDisjoint(a b:(Fin 5→Bool)):Bool:=decide (∀i:Fin 5,a i=true → b i=false);
  let pentKeep(m:(Fin 5→Bool))(i:Fin 5):Bool:=pentDisjoint m (pentCycle i);
  ∀ {V W:Type} [Fintype V] (G:SimpleGraph V) (H:SimpleGraph W) (_tri:G.CliqueFree 3) (_th:H.CliqueFree 3) (f:G →g H) (core:Fin 5→W) (_cy:∀i j,H.Adj (core i) (core j) ↔ pentCycle i j=true) (O:Finset V) (_small:20*O.card≤3*Fintype.card V) (_inside:∀v,v∉O→∃j,f v=core j), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro pentCycle pentLegal pentDisjoint pentKeep
  have ownCore : ∀j i:Fin 5,pentKeep (pentCycle j) i=true→pentCycle i j=true := @Erdos128H3.R6Helpers.ownCore
  have selectedNoHit : ∀m:(Fin 5→Bool),∀i j:Fin 5,pentKeep m i=true→pentCycle i j=true→m j=false := @Erdos128H3.R6Helpers.selectedNoHit
  have maskTransfer : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (m:V→(Fin 5→Bool)) (O:Finset V) (_bound:20*O.card≤3*Fintype.card V) (_ok:∀v,pentLegal (m v)=true) (_compat:∀u v,G.Adj u v→pentDisjoint (m u) (m v)=true) (_forbidCore:∀u v,G.Adj u v→u∉O→∀i,pentKeep (m u) i=true→pentKeep (m v) i=false), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @Erdos128H3.R6Helpers.maskTransfer
  have hostPentagonFifteen {V W:Type}[Fintype V](G:SimpleGraph V)(H:SimpleGraph W)
   (tri:G.CliqueFree 3)(th:H.CliqueFree 3)(f:G →g H)(core:Fin 5→W)
   (cy:∀i j,H.Adj (core i) (core j) ↔ pentCycle i j=true)(O:Finset V)
   (small:20*O.card≤3*Fintype.card V)(inside:∀v,v∉O→∃j,f v=core j):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let m(v:V)(i:Fin 5):Bool:=decide (H.Adj (f v) (core i))
   apply maskTransfer G tri m O small
   · intro v;apply decide_eq_true;intro i j hi hj
     have h1:H.Adj (f v) (core i):=of_decide_eq_true hi
     have h2:H.Adj (f v) (core j):=of_decide_eq_true hj
     by_cases ed:pentCycle i j=true
     · exact False.elim (th {f v,core i,core j} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1,h2,(cy i j).mpr ed⟩))
     · simpa using ed
   · intro u v ed;apply decide_eq_true;intro i hi
     have h1:H.Adj (f u) (core i):=of_decide_eq_true hi
     have h2:¬H.Adj (f v) (core i):=fun h=>th {f u,f v,core i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨f.map_rel ed,h1,h⟩)
     simp[m,h2]
   · intro u v ed out i good
     obtain ⟨j,hj⟩:=inside u out
     have he:m u=pentCycle j:=by
       funext k;by_cases e:H.Adj (core j) (core k)
       · simp[m,hj,e,(cy j k).mp e]
       · have z:pentCycle j k=false:=by simpa using (fun t=>(e ((cy j k).mpr t)):¬pentCycle j k=true)
         simp[m,hj,e,z]
     have sel:=ownCore j i (he ▸ good)
     have h1:H.Adj (f v) (core j):=hj ▸ (f.map_rel ed).symm
     have hit:m v j=true:=decide_eq_true h1
     by_cases kv:pentKeep (m v) i=true
     · have no:=selectedNoHit (m v) i j kv sel;rw[hit]at no;contradiction
     · simpa using kv
  exact @hostPentagonFifteen


end Erdos128H3.R6Helpers

/- Exact merged R6.H1 helper proof and credits above. -/
namespace Erdos128H3.SparseCore40
open Finset
open scoped Classical
open Erdos128H3.R6Helpers

def near (i j : Fin 5) : Prop :=
  (((i.val+1)%5 == j.val || (j.val+1)%5 == i.val) = true)

variable {V : Type} [Fintype V]

noncomputable def cls (f : V → Fin 5) (O : Finset V) (i : Fin 5) : Finset V :=
  univ.filter fun v => v ∉ O ∧ f v = i

def goal (G : SimpleGraph V) : Prop :=
  ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
    50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L951-L970 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L1104-L1123 (via LTS Wiki)
-- Uses the merged Erdos128.erdos_128.R6 lemmas independentFloor, slope15,
-- and two_mul_induce (the induced-edge count credited there to @ashnewmanjones).
theorem clsBound (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (O : Finset V) (f : V → Fin 5) (small : 40 * O.card ≤ Fintype.card V)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (bad : ¬ goal G) (i : Fin 5) :
    40 * (cls f O i).card ≤ 9 * Fintype.card V := by
  classical
  -- The three nonadjacent pairs below cover all five classes, counting i twice.
  let J (x y : Fin 5) := univ.filter fun v : V => v ∉ O ∧ (f v = x ∨ f v = y)
  have pair (x y : Fin 5)
      (sep : ∀ a b : Fin 5, (a = x ∨ a = y) → (b = x ∨ b = y) → ¬ near a b) :
      5 * (J x y).card ≤ 2 * Fintype.card V := by
    have ind : ∀ u ∈ J x y, ∀ v ∈ J x y, ¬ G.Adj u v := by
      intro u hu v hv huv
      obtain ⟨ho, hx⟩ := (mem_filter.mp hu).2
      exact sep (f u) (f v) hx (mem_filter.mp hv).2.2 (ok u v ho huv)
    by_contra! h
    apply bad
    by_cases hb : Fintype.card V / 2 ≤ (J x y).card
    · exact independentFloor G _ ind hb
    have hz : (G.induce (J x y : Set V)).edgeSet.ncard = 0 := by
      have hc := two_mul_induce G (J x y)
      have he : (∑ u ∈ J x y, ((J x y).filter (G.Adj u)).card) = 0 := by
        refine sum_eq_zero fun u hu => card_eq_zero.mpr ?_
        exact filter_eq_empty_iff.mpr fun _ hv => ind u hu _ hv
      omega
    apply slope15 G tri (J x y) (by omega)
    rw [hz, Nat.cast_zero]
    have rat : 2 * (Fintype.card V : ℚ) < 5 * ((J x y).card : ℚ) := by
      exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_left rat.le (show (0 : ℚ) ≤ Fintype.card V by positivity)]
  have sep1 : ∀ i a b : Fin 5, (a = i ∨ a = i + 2) → (b = i ∨ b = i + 2) → ¬ near a b := by
    unfold near
    decide +kernel
  have sep2 : ∀ i a b : Fin 5, (a = i ∨ a = i + 3) → (b = i ∨ b = i + 3) → ¬ near a b := by
    unfold near
    decide +kernel
  have sep3 : ∀ i a b : Fin 5, (a = i + 1 ∨ a = i + 4) → (b = i + 1 ∨ b = i + 4) → ¬ near a b := by
    unfold near
    decide +kernel
  have h1 := pair _ _ (sep1 i)
  have h2 := pair _ _ (sep2 i)
  have h3 := pair _ _ (sep3 i)
  have cv : ∀ i j : Fin 5,
      1 + (if j = i then 1 else 0 : ℕ) =
        (if j = i ∨ j = i + 2 then 1 else 0) +
        (if j = i ∨ j = i + 3 then 1 else 0) +
        (if j = i + 1 ∨ j = i + 4 then 1 else 0) := by
    decide +kernel
  have point (v : V) :
      1 + (if v ∈ cls f O i then 1 else 0 : ℕ) =
        (if v ∈ O then 1 else 0) +
        (if v ∈ J i (i + 2) then 1 else 0) +
        (if v ∈ J i (i + 3) then 1 else 0) +
        (if v ∈ J (i + 1) (i + 4) then 1 else 0) := by
    by_cases hv : v ∈ O
    · simp [J, cls, hv]
    · simpa [J, cls, hv] using cv i (f v)
  have card (S : Finset V) : (∑ v : V, if v ∈ S then 1 else 0 : ℕ) = S.card := by simp
  have hsum := Finset.sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => point v)
  simp only [sum_add_distrib, card, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] at hsum
  omega

namespace TrialCount

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L28-L48 (via LTS Wiki)
-- The imported two_mul_induce is from @damred's PR #379378, crediting @ashnewmanjones.
/-- If the two directions together pay at least n on each edge, the total
payment on ordered pairs is at least n times the number of edges. -/
private lemma edgeCharge (G : SimpleGraph V) (S : Finset V) (n : ℕ) (F : V → V → ℕ)
    (pay : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → n ≤ F u v + F v u) :
    (G.induce (S : Set V)).edgeSet.ncard * n ≤ ∑ u ∈ S, ∑ v ∈ S, F u v := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ = (∑ u ∈ S, (S.filter (G.Adj u)).card) * n := by
      rw [← mul_assoc, two_mul_induce]
    _ = ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then n else 0 := by
      rw [sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, (F u v + F v u) := by
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      split
      · exact pay u hu v hv ‹_›
      · exact Nat.zero_le _
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun u v => F v u), two_mul]

omit [Fintype V] in
/-- A constant payment from each selected row can touch at most its
prescribed number of columns, even if the column set extends beyond S. -/
private lemma rowCharge (S A : Finset V) (T : V → Finset V) (P : V → ℕ) (ha : A ⊆ S) :
    (∑ u ∈ S, ∑ v ∈ S, if u ∈ A ∧ v ∈ T u then P u else 0) ≤
      ∑ u ∈ A, (T u).card * P u := by
  calc
    _ ≤ ∑ u ∈ S, if u ∈ A then (T u).card * P u else 0 := by
      refine sum_le_sum fun u _ => ?_
      by_cases hu : u ∈ A
      · simp only [hu, true_and, if_true, ← sum_filter, filter_mem_eq_inter, sum_const,
          smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
      · simp [hu]
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ha]

end TrialCount

/-- Each end of a base edge pays its deficit. An extra vertex pays in
full for edges to outsiders and to its eligible core neighbors. -/
theorem trialBound (G : SimpleGraph V) (B E O : Finset V) (P D : V → ℕ)
    (small : 40 * O.card ≤ Fintype.card V) (sub : E ⊆ O)
    (base : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v →
      u ∈ O ∧ v ∈ O ∧ Fintype.card V ≤ P u + P v)
    (extra : ∀ u ∈ E, ((B \ O).filter fun v => G.Adj u v).card ≤ D u) :
    40 * (G.induce ((B ∪ E : Finset V) : Set V)).edgeSet.ncard ≤
      (∑ u ∈ B ∩ O, P u) + ∑ u ∈ E, (40 * D u + Fintype.card V) := by
  rcases isEmpty_or_nonempty V with hv | hv
  · have h0 : B ∪ E = ∅ := by ext v; exact (hv.false v).elim
    have hz := two_mul_induce G (B ∪ E)
    rw [h0, sum_empty] at hz
    rw [h0]
    omega
  let n := Fintype.card V
  let S := B ∪ E
  let N (u : V) := ((B \ O).filter fun v => G.Adj u v) ∪ O
  let F (u v : V) := if u ∈ B ∩ O ∧ v ∈ O then P u else 0
  let R (u v : V) := if u ∈ E ∧ v ∈ N u then n else 0
  have cover (u v : V) (hu : u ∈ E) (hv : v ∈ S) (e : G.Adj u v) : R u v = n := by
    have hin : v ∈ N u := by
      by_cases h : v ∈ O
      · exact mem_union_right _ h
      · have hb := (mem_union.mp hv).resolve_right (fun he => h (sub he))
        exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb, h⟩, e⟩)
    exact if_pos ⟨hu, hin⟩
  have charged := TrialCount.edgeCharge G S n (fun u v => F u v + R u v) (by
    intro u hu v hv e
    rcases mem_union.mp hu with ub | ue
    · rcases mem_union.mp hv with vb | ve
      · obtain ⟨uo, vo, h⟩ := base u ub v vb e
        have h₁ : F u v = P u := if_pos ⟨mem_inter.mpr ⟨ub, uo⟩, vo⟩
        have h₂ : F v u = P v := if_pos ⟨mem_inter.mpr ⟨vb, vo⟩, uo⟩
        change n ≤ P u + P v at h
        omega
      · rw [cover v u ve hu e.symm]
        omega
    · rw [cover u v ue hv e]
      omega)
  simp only [sum_add_distrib] at charged
  have first : (∑ u ∈ S, ∑ v ∈ S, F u v) ≤ ∑ u ∈ B ∩ O, O.card * P u :=
    TrialCount.rowCharge S (B ∩ O) (fun _ => O) P
      (fun _ h => mem_union_left _ (mem_inter.mp h).1)
  have second : (∑ u ∈ S, ∑ v ∈ S, R u v) ≤ ∑ u ∈ E, (N u).card * n :=
    TrialCount.rowCharge S E N (fun _ => n) (fun _ h => mem_union_right _ h)
  have hb : 40 * (∑ u ∈ B ∩ O, O.card * P u) ≤ (∑ u ∈ B ∩ O, P u) * n := by
    rw [← mul_sum, ← mul_assoc, mul_comm _ n]
    exact Nat.mul_le_mul_right _ small
  have he : 40 * (∑ u ∈ E, (N u).card * n) ≤ (∑ u ∈ E, (40 * D u + n)) * n := by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun u hu => ?_
    have hc : (N u).card ≤ D u + O.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (extra u hu) _)
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    change 40 * O.card ≤ n at small
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n from Fintype.card_pos_iff.mpr hv)
  rw [mul_assoc, add_mul]
  exact (Nat.mul_le_mul_left 40 (charged.trans (Nat.add_le_add first second))).trans
    (by rw [mul_add]; exact Nat.add_le_add hb he)

/-- Every independent set of labels in the pentagon has a common neighbour. -/
private theorem mask_has_neighbour :
    ∀ m : Fin 5 → Bool, (∀ i j, m i = true → m j = true → ¬ near i j) →
      ∃ k, ∀ i, m i = true → near i k := by
  unfold near
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L1258-L1301 (via LTS Wiki)
/-- Extend the labels so that each edge with an endpoint in the core respects the pentagon.
The mask records which classes contain a neighbour, adapting the triangle test in
`hostPentagonFifteen` from reduction R6. There can be empty classes. -/
theorem extendCore (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (C : V → Option (Fin 5)) (O : Finset V)
    (out : ∀ v, v ∈ O ↔ C v = none)
    (edge : ∀ u v i j, C u = some i → C v = some j → (G.Adj u v ↔ near i j)) :
    ∃ f : V → Fin 5, (∀ u i, C u = some i → f u = i) ∧
      ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v) := by
  have labels : ∀ v : V, ∃ k : Fin 5, (∀ i, C v = some i → k = i) ∧
      ∀ u i, C u = some i → G.Adj u v → near i k := by
    intro v
    by_cases core : ∃ j, C v = some j
    · obtain ⟨j, hj⟩ := core
      exact ⟨j, fun i hi ↦ Option.some.inj (hj.symm.trans hi),
        fun u i hi huv ↦ (edge u v i j hi hj).mp huv⟩
    let m : Fin 5 → Bool := fun i ↦ decide (∃ u, C u = some i ∧ G.Adj u v)
    have independent : ∀ i j, m i = true → m j = true → ¬ near i j := by
      intro i j hi hj hij
      obtain ⟨u, hu, huv⟩ := of_decide_eq_true hi
      obtain ⟨w, hw, hwv⟩ := of_decide_eq_true hj
      exact tri {u, w, v} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(edge u w i j hu hw).mpr hij, huv, hwv⟩)
    obtain ⟨k, hk⟩ := mask_has_neighbour m independent
    refine ⟨k, fun i hi ↦ (core ⟨i, hi⟩).elim, ?_⟩
    intro u i hi huv
    exact hk i (decide_eq_true ⟨u, hi, huv⟩)
  choose f hf using labels
  refine ⟨f, fun u i hi ↦ (hf u).1 i hi, ?_⟩
  intro u v hu huv
  cases he : C u with
  | none => exact (hu ((out u).mpr he)).elim
  | some i =>
    rw [(hf u).1 i he]
    exact (hf v).2 u i he huv

namespace Trials

/-- Common neighbour of nonadjacent distinct pentagon vertices. -/
def middle (i x : Fin 5) : Fin 5 := ⟨(3 * (i.val + x.val)) % 5, by omega⟩

def spare (i x : Fin 5) : Prop := i ≠ x ∧ ¬ near i x

local instance (i j : Fin 5) : Decidable (near i j) := by unfold near; infer_instance
local instance (i j : Fin 5) : Decidable (spare i j) := by unfold spare; infer_instance

lemma triangle : ∀ i j k : Fin 5, near i j → near i k → ¬near j k := by decide +kernel

lemma uniqueMiddle : ∀ i x j : Fin 5, spare i x → near i j → near j x →
    j = middle i x := by decide +kernel

lemma twice : ∀ x : Fin 5, (univ.filter (fun i : Fin 5 => near i x)).card = 2 := by
  decide +kernel

/-- Index the extra trials by the base slots whose degree deficits fund them. -/
lemma remap (x : Fin 5) (g : Fin 5 → ℕ) :
    (∑ i : Fin 5, if spare i x then g (middle i x) else 0) =
      ∑ j : Fin 5, if near j x then g j else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun i _ => middle i x)
  · have h : ∀ i x, spare i x → near (middle i x) x := by decide +kernel
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, h i x (mem_filter.mp hi).2⟩
  · have h : ∀ i j x, spare i x → spare j x → middle i x = middle j x → i = j := by
      decide +kernel
    exact fun i hi j hj => h i j x (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · have h : ∀ j x, near j x → ∃ i, spare i x ∧ middle i x = j := by decide +kernel
    intro j hj
    obtain ⟨i, hi, hij⟩ := h j x (mem_filter.mp hj).2
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, hij⟩
  · exact fun _ _ => rfl

noncomputable def start (f : V → Fin 5) (i : Fin 5) : Finset V :=
  univ.filter fun v => near i (f v)

noncomputable def deg (G : SimpleGraph V) (O : Finset V) (f : V → Fin 5)
    (i : Fin 5) (v : V) : ℕ :=
  ((cls f O i).filter (G.Adj v)).card

/-- Forty times the positive part of n/8 minus the degree into the specified class. -/
def charge (n : ℕ) (d : Fin 5 → V → ℕ) (i : Fin 5) (v : V) : ℕ :=
  5*n - 40*d i v

noncomputable def bonuses (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : Finset V :=
  O.filter fun v => spare i (f v) ∧ 40*d (middle i (f v)) v ≤ 5*Fintype.card V

lemma addSub (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) (i : Fin 5) :
    bonuses O f d i ⊆ O := filter_subset _ _

lemma noOverlap (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) (i : Fin 5) :
    Disjoint (start f i) (bonuses O f d i) := by
  exact disjoint_left.mpr fun _ h k => (mem_filter.mp k).2.1.2 (mem_filter.mp h).2

lemma countBase (f : V → Fin 5) :
    ∑ i : Fin 5, (start f i).card = 2 * Fintype.card V := by
  calc
    _ = ∑ i : Fin 5, ∑ v : V, if near i (f v) then 1 else (0:ℕ) := by
      simp [start]
    _ = ∑ v : V, (univ.filter fun i => near i (f v)).card := by
      rw [sum_comm]
      simp
    _ = _ := by simp [twice, mul_comm]

lemma chargeAggregate (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) :
    (∑ i : Fin 5, ∑ v ∈ start f i ∩ O, charge (Fintype.card V) d i v) =
      ∑ i : Fin 5, ∑ v ∈ bonuses O f d i,
        charge (Fintype.card V) d (middle i (f v)) v := by
  have split (i : Fin 5) : start f i ∩ O = O.filter fun v => near i (f v) := by
    ext v
    simp [start, and_comm]
  simp only [split, bonuses, sum_filter]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← remap (f v) (fun j => charge (Fintype.card V) d j v)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hs : spare i (f v)
  · by_cases he : 40*d (middle i (f v)) v ≤ 5*Fintype.card V
    · simp [hs, he]
    · simp [hs, he, charge, Nat.sub_eq_zero_of_le (le_of_not_ge he)]
  · simp [hs]

lemma payExtras (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) (i : Fin 5) :
    (∑ v ∈ bonuses O f d i, charge (Fintype.card V) d (middle i (f v)) v) +
      (∑ v ∈ bonuses O f d i, (40 * d (middle i (f v)) v + Fintype.card V)) =
        6 * Fintype.card V * (bonuses O f d i).card := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _v ∈ bonuses O f d i, 6 * Fintype.card V := by
      refine sum_congr rfl fun v hv => ?_
      have h : 40*d (middle i (f v)) v ≤ 5*Fintype.card V := (mem_filter.mp hv).2.2
      unfold charge
      omega
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Any edge in the base trial must be wholly outside the core. Neighbourhoods
of adjacent vertices are disjoint, so that their joint degree into class i is
at most 9n/40, leaving a total deficit of at least n/40. -/
lemma basePair (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (O : Finset V) (f : V → Fin 5)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (i : Fin 5) (bound : 40*(cls f O i).card ≤ 9*Fintype.card V)
    (u : V) (hu : u ∈ start f i) (v : V) (hv : v ∈ start f i) (adj : G.Adj u v) :
    u ∈ O ∧ v ∈ O ∧ Fintype.card V ≤ charge (Fintype.card V) (deg G O f) i u +
      charge (Fintype.card V) (deg G O f) i v := by
  have hn := (mem_filter.mp hu).2
  have hm := (mem_filter.mp hv).2
  refine ⟨by_contra fun h => triangle i _ _ hn hm (ok u v h adj),
    by_contra fun h => triangle i _ _ hm hn (ok v u h adj.symm), ?_⟩
  have dis : Disjoint ((cls f O i).filter (G.Adj u)) ((cls f O i).filter (G.Adj v)) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact tri {u,v,z} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨adj, (mem_filter.mp hz).2, (mem_filter.mp hz').2⟩)
  have h : deg G O f i u + deg G O f i v ≤ (cls f O i).card := by
    unfold deg
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  unfold charge
  omega

/-- A bonus vertex has at most one potential neighbouring core class. -/
lemma bonusDegree (G : SimpleGraph V) (O : Finset V) (f : V → Fin 5)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (i : Fin 5) (u : V) (hu : u ∈ bonuses O f (deg G O f) i) :
    ((start f i \ O).filter (G.Adj u)).card ≤ deg G O f (middle i (f u)) u := by
  apply card_le_card
  intro v hv
  obtain ⟨hvb, huv⟩ := mem_filter.mp hv
  obtain ⟨hs, hvo⟩ := mem_sdiff.mp hvb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvo, uniqueMiddle i _ _
    (mem_filter.mp hu).2.1 (mem_filter.mp hs).2 (ok v u hvo huv.symm)⟩, huv⟩

noncomputable def trial (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : Finset V :=
  start f i ∪ bonuses O f d i

noncomputable def fee (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : ℕ :=
  (∑ v ∈ start f i ∩ O, charge (Fintype.card V) d i v) +
    ∑ v ∈ bonuses O f d i, (40 * d (middle i (f v)) v + Fintype.card V)

lemma feeBound (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : fee O f d i ≤ O.card * (11 * Fintype.card V) := by
  rw [show 11 * Fintype.card V = 5 * Fintype.card V + 6 * Fintype.card V by omega, mul_add]
  refine Nat.add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _v ∈ start f i ∩ O, 5 * Fintype.card V :=
        sum_le_sum fun _ _ => Nat.sub_le _ _
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
  · calc
      _ ≤ ∑ _v ∈ bonuses O f d i, 6 * Fintype.card V := by
        refine sum_le_sum fun v hv => ?_
        have h : 40*d (middle i (f v)) v ≤ 5*Fintype.card V := (mem_filter.mp hv).2.2
        omega
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (addSub O f d i))

lemma feeTotal (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) :
    (∑ i : Fin 5, fee O f d i) =
      6 * Fintype.card V * ∑ i : Fin 5, (bonuses O f d i).card := by
  unfold fee
  rw [sum_add_distrib, chargeAggregate, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => payExtras O f d i

lemma trialTotal (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) :
    ∑ i : Fin 5, (trial O f d i).card =
      2 * Fintype.card V + ∑ i : Fin 5, (bonuses O f d i).card := by
  simp only [trial, card_union_of_disjoint (noOverlap O f d _), sum_add_distrib, countBase]

lemma cost (G : SimpleGraph V) (tri : G.CliqueFree 3) (O : Finset V) (f : V → Fin 5)
    (small : 40 * O.card ≤ Fintype.card V)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (bad : ¬ goal G) (i : Fin 5) :
    40 * (G.induce (trial O f (deg G O f) i : Set V)).edgeSet.ncard ≤
      fee O f (deg G O f) i := by
  exact trialBound G (start f i) (bonuses O f (deg G O f) i) O
    (charge (Fintype.card V) (deg G O f) i) (fun v => deg G O f (middle i (f v)) v)
    small (addSub _ _ _ _) (basePair G tri O f ok i (clsBound G tri O f small ok bad i))
    (bonusDegree G O f ok i)

end Trials

open Trials

-- We use @damred's chooseOfTrial (LTS Wiki, R6, lines 1125–1152).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L1125-L1152 (via LTS Wiki)
/-- Five weighted trials give a sparse half whenever all edges touching a
core vertex respect pentagon labels and each core class has size ≤ 9n/40,
or the independent set estimate already supplies the sparse half. -/
theorem sparseFromLabels (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (O : Finset V) (f : V → Fin 5) (small : 40 * O.card ≤ Fintype.card V)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v)) : goal G := by
  by_contra bad
  let d := deg G O f
  let n := Fintype.card V
  let S := trial O f d
  let e (i : Fin 5) := (G.induce (S i : Set V)).edgeSet.ncard
  have point (i : Fin 5) : 40 * e i ≤ fee O f d i := cost G tri O f small ok bad i
  apply bad
  refine chooseOfTrial G tri S ?_ ?_
  · intro i _
    change 50 * e i ≤ n^2
    have he : 40 * e i ≤ O.card * (11*n) := (point i).trans (feeBound O f d i)
    have hs : 40 * O.card ≤ n := small
    nlinarith [Nat.mul_le_mul_right (11*n) hs]
  · let b (i : Fin 5) := (bonuses O f d i).card
    have total : 40 * (∑ i : Fin 5, e i) ≤ 6 * n * (∑ i : Fin 5, b i) := by
      rw [mul_sum]
      exact (sum_le_sum (fun i _ => point i)).trans_eq (feeTotal O f d)
    have size : ∑ i : Fin 5, (S i).card = 2 * n + ∑ i : Fin 5, b i :=
      trialTotal O f d
    have totalQ : (40:ℚ) * (∑ i : Fin 5, (e i : ℚ)) ≤
        6 * (n:ℚ) * (∑ i : Fin 5, (b i : ℚ)) := by exact_mod_cast total
    have sizeQ : (∑ i : Fin 5, ((S i).card : ℚ)) =
        2 * (n:ℚ) + ∑ i : Fin 5, (b i : ℚ) := by exact_mod_cast size
    change 100 * (∑ i : Fin 5, (e i : ℚ)) + 30 * (n:ℚ)^2 ≤
      15 * (n:ℚ) * (∑ i : Fin 5, ((S i).card : ℚ))
    rw [sizeQ]
    linarith

/-- Deleting at most n/40 vertices to leave any blow-up of a pentagon suffices. -/
theorem sparseAfterDeletion (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (C : V → Option (Fin 5)) (O : Finset V) (small : 40 * O.card ≤ Fintype.card V)
    (out : ∀ v, v ∈ O ↔ C v = none)
    (edge : ∀ u v i j, C u = some i → C v = some j → (G.Adj u v ↔ near i j)) :
    goal G := by
  obtain ⟨f, _, ok⟩ := extendCore G tri C O out edge
  exact sparseFromLabels G tri O f small ok

end Erdos128H3.SparseCore40

namespace Erdos128H3

open Finset SimpleGraph

/-! ## Section 1: 12-vertex host graph and involution symmetry -/

def A12 : Array ℕ := #[3584, 3392, 2720, 2496, 2464, 1108, 554, 1052, 538, 325, 163, 31]

def R12 (i j : Fin 12) : Prop :=
  ((A12[i.val]?).getD 0).testBit j.val = true

instance : DecidableRel R12 := fun i j =>
  inferInstanceAs (Decidable (((A12[i.val]?).getD 0).testBit j.val = true))

lemma R12_sym : ∀ i j : Fin 12, R12 i j → R12 j i := by decide +kernel
lemma R12_irrefl : ∀ i : Fin 12, ¬ R12 i i := by decide +kernel
lemma R12_tri : ∀ i j k : Fin 12, R12 i j → R12 i k → ¬ R12 j k := by decide +kernel

def E12 (x : Fin 12 → ℝ) : ℝ :=
  ∑ i : Fin 12, ∑ j : Fin 12, if R12 i j then x i * x j else 0

def Goal12 (w : Fin 12 → ℝ) : Prop :=
  ∃ s : Fin 12 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1 / 2 ∧ 25 * E12 s ≤ 1

def σ : Fin 12 → Fin 12 := ![0, 2, 1, 4, 3, 6, 5, 8, 7, 10, 9, 11]

lemma σ_invol : ∀ i : Fin 12, σ (σ i) = i := by decide +kernel
lemma σ_adj : ∀ i j : Fin 12, R12 (σ i) (σ j) ↔ R12 i j := by decide +kernel

def σEquiv : Fin 12 ≃ Fin 12 := ⟨σ, σ, σ_invol, σ_invol⟩

lemma goal12_of_comp_σ {w : Fin 12 → ℝ} (h : Goal12 (w ∘ σ)) : Goal12 w := by
  rcases h with ⟨s, hs, hsum, hE⟩
  refine ⟨s ∘ σ, ?_, ?_, ?_⟩
  · intro i
    simpa [Function.comp, σ_invol i] using hs (σ i)
  · change (∑ i : Fin 12, s (σEquiv i)) = 1 / 2
    exact (Equiv.sum_comp σEquiv s).trans hsum
  · have hEq : E12 (s ∘ σ) = E12 s := by
      dsimp only [E12]
      calc
        ∑ i : Fin 12, ∑ j : Fin 12, (if R12 i j then s (σ i) * s (σ j) else 0)
            = ∑ i : Fin 12, ∑ j : Fin 12, (if R12 (σ i) (σ j) then s (σ i) * s (σ j) else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [σ_adj]
        _ = ∑ i : Fin 12, ∑ j : Fin 12, (if R12 i j then s i * s j else 0) := by
              change (∑ i : Fin 12, ∑ j : Fin 12, if R12 (σEquiv i) (σEquiv j) then s (σEquiv i) * s (σEquiv j) else 0) = _
              rw [Equiv.sum_comp σEquiv (fun a => ∑ j : Fin 12, if R12 a (σEquiv j) then s a * s (σEquiv j) else 0)]
              refine Finset.sum_congr rfl fun a _ =>
                Equiv.sum_comp σEquiv (fun b => if R12 a b then s a * s b else 0)
    linarith

/-! ## Section 2: Finite blowup transfer for C_5-blowup caps -/

noncomputable abbrev blowupV (w : Fin 12 → ℝ) (M : ℕ) : Type :=
  Σ i : Fin 12, Fin (Nat.floor ((M : ℝ) * w i))

noncomputable def blowupG (w : Fin 12 → ℝ) (M : ℕ) : SimpleGraph (blowupV w M) where
  Adj x y := R12 x.1 y.1
  symm := ⟨fun _ _ h => R12_sym _ _ h⟩
  loopless := ⟨fun (x : blowupV w M) h => R12_irrefl x.1 h⟩

noncomputable instance (w : Fin 12 → ℝ) (M : ℕ) : DecidableRel (blowupG w M).Adj := fun x y =>
  inferInstanceAs (Decidable (R12 x.1 y.1))

lemma blowupG_cliqueFree (w : Fin 12 → ℝ) (M : ℕ) : (blowupG w M).CliqueFree 3 := by
  intro S hS
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS.2
  exact R12_tri x.1 y.1 z.1
    (hS.1 (by simp) (by simp) hxy)
    (hS.1 (by simp) (by simp) hxz)
    (hS.1 (by simp) (by simp) hyz)

set_option maxHeartbeats 800000 in
lemma blowup_exists_threshold (w : Fin 12 → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin 12, w i) = 1) (hno : ¬ Goal12 w) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      ∀ V' : Set (blowupV w M), 2 * V'.ncard + 1 ≥ Fintype.card (blowupV w M) →
        50 * ((blowupG w M).induce V').edgeSet.ncard > Fintype.card (blowupV w M) ^ 2 := by
  classical
  let K : Set (Fin 12 → ℝ) :=
    Set.pi Set.univ (fun i => Set.Icc 0 (w i)) ∩ { s : Fin 12 → ℝ | (∑ i : Fin 12, s i) = 1 / 2 }
  have hK_comp : IsCompact K := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    exact isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  have hK_ne : K.Nonempty := by
    refine ⟨fun i => w i / 2, ?_, ?_⟩
    · intro i _; exact ⟨by linarith [hw0 i], by linarith [hw0 i]⟩
    · simp only [Set.mem_setOf_eq, ← Finset.sum_div, hsum]
  have hQ_cont : Continuous (fun s : Fin 12 → ℝ => 25 * E12 s) := by
    refine continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_)
    by_cases h : R12 i j
    · simp only [if_pos h]; exact (continuous_apply i).mul (continuous_apply j)
    · simp only [if_neg h]; exact continuous_const
  obtain ⟨s₀, hs₀K, hs₀min⟩ := hK_comp.exists_isMinOn hK_ne hQ_cont.continuousOn
  have hQ0_gt : 1 < 25 * E12 s₀ := by
    by_contra hle
    push_neg at hle
    exact hno ⟨s₀, fun i => hs₀K.1 i (Set.mem_univ i), hs₀K.2, hle⟩
  set δ : ℝ := 25 * E12 s₀ - 1
  have hδ : 0 < δ := by linarith
  have hQ_lb : ∀ s ∈ K, 1 + δ ≤ 25 * E12 s := fun s hs => by
    have := hs₀min hs
    dsimp [δ] at *; linarith
  refine ⟨max 20 (Nat.ceil (650 / δ) + 1), fun M hM V' hV' => ?_⟩
  have hM20 : 20 ≤ M := (le_max_left _ _).trans hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMδ : (650 : ℝ) < δ * (M : ℝ) := by
    have h1 : 650 / δ < (M : ℝ) := by
      have hle : Nat.ceil (650 / δ) + 1 ≤ M := (le_max_right _ _).trans hM
      have hleR : (Nat.ceil (650 / δ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hle
      linarith [Nat.le_ceil (650 / δ)]
    linarith [(div_lt_iff₀ hδ).mp h1]
  let c : Fin 12 → ℕ := fun i => Nat.floor ((M : ℝ) * w i)
  let V := blowupV w M
  let G := blowupG w M
  have hcardV : Fintype.card V = ∑ i : Fin 12, c i := by
    simp [V, blowupV, c, Fintype.card_sigma, Fintype.card_fin]
  have hc_le : ∀ i, (c i : ℝ) ≤ (M : ℝ) * w i := fun i =>
    Nat.floor_le (mul_nonneg hMpos.le (hw0 i))
  have hc_gt : ∀ i, (M : ℝ) * w i - 1 < (c i : ℝ) := fun i => by
    have := Nat.lt_floor_add_one ((M : ℝ) * w i)
    linarith
  have hN_le : (Fintype.card V : ℝ) ≤ (M : ℝ) := by
    rw [hcardV, Nat.cast_sum]
    calc ∑ i : Fin 12, (c i : ℝ) ≤ ∑ i : Fin 12, (M : ℝ) * w i := Finset.sum_le_sum fun i _ => hc_le i
      _ = (M : ℝ) * ∑ i : Fin 12, w i := (Finset.mul_sum ..).symm
      _ = (M : ℝ) := by rw [hsum, mul_one]
  have hN_ge : (M : ℝ) - 12 ≤ (Fintype.card V : ℝ) := by
    rw [hcardV, Nat.cast_sum]
    have hsum_gt : ∑ i : Fin 12, ((M : ℝ) * w i - 1) ≤ ∑ i : Fin 12, (c i : ℝ) :=
      Finset.sum_le_sum fun i _ => (hc_gt i).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_gt
    norm_num at hsum_gt
    linarith
  let S : Finset V := V'.toFinset
  have hScard : S.card = V'.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  let a : Fin 12 → ℕ := fun i => (Finset.univ.filter (fun x : Fin (c i) => (⟨i, x⟩ : V) ∈ S)).card
  have ha_le : ∀ i, a i ≤ c i := fun i =>
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin (c i))
  have ha_sum : ∑ i : Fin 12, a i = S.card := by
    have h1 : S.card = (Finset.univ.filter (fun v : V => v ∈ S)).card := by
      congr 1; ext v; simp
    rw [h1, Finset.card_filter]
    symm
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [a]
    rw [Finset.card_filter]
  have h2e : 2 * (G.induce V').edgeSet.ncard =
      ∑ i : Fin 12, ∑ j : Fin 12, if R12 i j then a i * a j else 0 := by
    have hSset : (S : Set V) = V' := Set.coe_toFinset V'
    rw [← hSset, R6Helpers.two_mul_induce G S]
    have hrew : ∀ u : V, (S.filter (G.Adj u)).card =
        ∑ j : Fin 12, if R12 u.1 j then a j else 0 := by
      intro u
      have hc1 : (S.filter (G.Adj u)).card =
          ∑ v : V, if v ∈ S ∧ R12 u.1 v.1 then (1 : ℕ) else 0 := by
        rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun v hv => by
            dsimp only [G, blowupG]
            by_cases hR : R12 u.1 v.1 <;> simp [hv, hR]
        · intro v _ hv; simp [hv]
      rw [hc1, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hR : R12 u.1 j
      · rw [if_pos hR]
        dsimp only [a]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => by simp [hR]
      · rw [if_neg hR]
        exact Finset.sum_eq_zero fun x _ => by simp [hR]
    have hsumS : ∑ u ∈ S, (S.filter (G.Adj u)).card =
        ∑ u : V, if u ∈ S then (S.filter (G.Adj u)).card else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun u hu => by simp [hu]
      · intro u _ hu; simp [hu]
    rw [hsumS]
    have hsub : (∑ u : V, if u ∈ S then (S.filter (G.Adj u)).card else 0) =
        ∑ u : V, if u ∈ S then ∑ j : Fin 12, if R12 u.1 j then a j else 0 else 0 :=
      Finset.sum_congr rfl fun u _ => by rw [hrew u]
    rw [hsub, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpull : ∑ x : Fin (c i), (if (⟨i, x⟩ : V) ∈ S then ∑ j : Fin 12, if R12 i j then a j else 0 else 0) =
        a i * (∑ j : Fin 12, if R12 i j then a j else 0) := by
      have hc : (∑ x : Fin (c i), if (⟨i, x⟩ : V) ∈ S then ∑ j : Fin 12, if R12 i j then a j else 0 else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (c i) => (⟨i, x⟩ : V) ∈ S), ∑ j : Fin 12, if R12 i j then a j else 0 := by
        rw [Finset.sum_filter]
      rw [hc, Finset.sum_const, smul_eq_mul]
    rw [hpull, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  let s_raw : Fin 12 → ℝ := fun i => (a i : ℝ) / (M : ℝ)
  have hsr0 : ∀ i, 0 ≤ s_raw i := fun i => div_nonneg (Nat.cast_nonneg _) hMpos.le
  have hsr_le : ∀ i, s_raw i ≤ w i := fun i => by
    rw [div_le_iff₀ hMpos]
    have h1 : (a i : ℝ) ≤ (c i : ℝ) := by exact_mod_cast ha_le i
    linarith [hc_le i]
  have hsr_sum_ge : 1 / 2 - 13 / (2 * (M : ℝ)) ≤ ∑ i : Fin 12, s_raw i := by
    have h1 : ∑ i : Fin 12, s_raw i = (S.card : ℝ) / (M : ℝ) := by
      simp only [s_raw, ← Finset.sum_div, ← Nat.cast_sum, ha_sum]
    rw [h1]
    have h2 : (Fintype.card V : ℝ) ≤ 2 * (S.card : ℝ) + 1 := by
      rw [hScard]; exact_mod_cast hV'
    rw [le_div_iff₀ hMpos]
    have : (1 / 2 - 13 / (2 * (M : ℝ))) * (M : ℝ) = ((M : ℝ) - 13) / 2 := by field_simp
    rw [this]
    linarith [hN_ge]
  have hQraw_gt : 1 < 25 * E12 s_raw := by
    rcases le_or_gt (1 / 2 : ℝ) (∑ i : Fin 12, s_raw i) with hge | hlt
    · set tot := ∑ i : Fin 12, s_raw i
      have htot : 0 < tot := by linarith
      let r : ℝ := (1 / 2) / tot
      have hr0 : 0 ≤ r := by dsimp only [r]; exact div_nonneg (by norm_num) htot.le
      have hr1 : r ≤ 1 := by
        dsimp only [r]
        have hhalf : (1 / 2 : ℝ) ≤ tot := by linarith
        exact div_le_one_of_le₀ hhalf htot.le
      let t : Fin 12 → ℝ := fun i => r * s_raw i
      have htK : t ∈ K := by
        refine ⟨fun i _ => ⟨mul_nonneg hr0 (hsr0 i), (mul_le_of_le_one_left (hsr0 i) hr1).trans (hsr_le i)⟩, ?_⟩
        simp only [Set.mem_setOf_eq, t, ← Finset.mul_sum]
        change r * tot = 1 / 2
        dsimp only [r]
        exact div_mul_cancel₀ (1 / 2 : ℝ) htot.ne'
      have hEt : E12 t = r ^ 2 * E12 s_raw := by
        dsimp [E12, t]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      have hEraw_nn : 0 ≤ E12 s_raw :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          split_ifs; exact mul_nonneg (hsr0 i) (hsr0 j); exact le_rfl
      have hr2 : r ^ 2 ≤ 1 := by
        calc r ^ 2 = r * r := sq r
          _ ≤ 1 * 1 := mul_le_mul hr1 hr1 hr0 zero_le_one
          _ = 1 := one_mul 1
      have hlb := hQ_lb t htK
      rw [hEt] at hlb
      have hle : r ^ 2 * E12 s_raw ≤ 1 * E12 s_raw := mul_le_mul_of_nonneg_right hr2 hEraw_nn
      linarith
    · set tot := ∑ i : Fin 12, s_raw i
      set gap := 1 / 2 - tot
      have hgap0 : 0 < gap := by dsimp only [gap]; linarith
      have hgap_le : gap ≤ 13 / (2 * (M : ℝ)) := by dsimp only [gap]; linarith
      have hrem_gt : 1 / 2 < 1 - tot := by linarith
      let α : ℝ := gap / (1 - tot)
      have hα0 : 0 ≤ α := div_nonneg hgap0.le (by linarith)
      have hα_le_13M : α ≤ 13 / (M : ℝ) := by
        dsimp [α]
        rw [div_le_iff₀ (by linarith : 0 < 1 - tot)]
        have h1 : 13 / (2 * (M : ℝ)) ≤ 13 / (M : ℝ) * (1 - tot) := by
          have hM_nn : (0 : ℝ) ≤ 13 / (M : ℝ) := div_nonneg (by norm_num) hMpos.le
          have : 13 / (2 * (M : ℝ)) = 13 / (M : ℝ) * (1 / 2) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hrem_gt.le hM_nn
        linarith
      have hα1 : α ≤ 1 := by
        have h13 : 13 / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast (by omega : 13 ≤ M))
        linarith
      let s : Fin 12 → ℝ := fun i => s_raw i + α * (w i - s_raw i)
      have hsK : s ∈ K := by
        refine ⟨fun i _ => ⟨?_, ?_⟩, ?_⟩
        · exact add_nonneg (hsr0 i) (mul_nonneg hα0 (sub_nonneg.mpr (hsr_le i)))
        · have : α * (w i - s_raw i) ≤ 1 * (w i - s_raw i) :=
            mul_le_mul_of_nonneg_right hα1 (sub_nonneg.mpr (hsr_le i))
          linarith
        · simp only [Set.mem_setOf_eq, s, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
          change tot + α * (1 - tot) = 1 / 2
          dsimp [α]; field_simp [show (1 : ℝ) - tot ≠ 0 by linarith]; ring
      have hEdiff : E12 s - E12 s_raw ≤ 2 * α := by
        dsimp [E12]
        rw [← Finset.sum_sub_distrib]
        have hstep : ∀ i : Fin 12,
            (∑ j : Fin 12, if R12 i j then s i * s j else 0) -
            (∑ j : Fin 12, if R12 i j then s_raw i * s_raw j else 0) ≤
            2 * α * w i * (∑ j : Fin 12, w j) := by
          intro i
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hR : R12 i j
          · simp only [if_pos hR]
            have hsi : s i ≤ w i := (hsK.1 i (Set.mem_univ i)).2
            have hsj : s j ≤ w j := (hsK.1 j (Set.mem_univ j)).2
            have hdi : s i - s_raw i ≤ α * w i := by
              dsimp only [s]; have h0 : 0 ≤ α * s_raw i := mul_nonneg hα0 (hsr0 i); linarith
            have hdj : s j - s_raw j ≤ α * w j := by
              dsimp only [s]; have h0 : 0 ≤ α * s_raw j := mul_nonneg hα0 (hsr0 j); linarith
            have heq : s i * s j - s_raw i * s_raw j = (s i - s_raw i) * s j + s_raw i * (s j - s_raw j) := by ring
            rw [heq]
            have h1 : (s i - s_raw i) * s j ≤ (α * w i) * w j :=
              mul_le_mul hdi hsj (hsK.1 j (Set.mem_univ j)).1 (mul_nonneg hα0 (hw0 i))
            have h2 : s_raw i * (s j - s_raw j) ≤ w i * (α * w j) :=
              mul_le_mul (hsr_le i) hdj (sub_nonneg.mpr (by dsimp only [s]; have h0 : 0 ≤ α * (w j - s_raw j) := mul_nonneg hα0 (sub_nonneg.mpr (hsr_le j)); linarith)) (hw0 i)
            linarith
          · simp only [if_neg hR, sub_self]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα0) (hw0 i)) (hw0 j)
        calc
          _ ≤ ∑ i : Fin 12, 2 * α * w i * (∑ j : Fin 12, w j) := Finset.sum_le_sum fun i _ => hstep i
          _ = 2 * α * (∑ i : Fin 12, w i) * (∑ j : Fin 12, w j) := by
              simp only [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
          _ = 2 * α := by rw [hsum]; ring
      have hlb := hQ_lb s hsK
      have h650 : 50 * α ≤ 650 / (M : ℝ) := by
        have hrew : 50 * (13 / (M : ℝ)) = 650 / (M : ℝ) := by ring
        linarith
      have hδM : 650 / (M : ℝ) < δ := (div_lt_iff₀ hMpos).mpr hMδ
      linarith
  have hEraw_eq : E12 s_raw = ((2 * (G.induce V').edgeSet.ncard : ℕ) : ℝ) / (M : ℝ) ^ 2 := by
    rw [h2e, Nat.cast_sum]
    dsimp [E12, s_raw]
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hR : R12 i j
    · simp only [if_pos hR]; push_cast; ring
    · simp only [if_neg hR, Nat.cast_zero, zero_div]
  rw [hEraw_eq] at hQraw_gt
  have hM2pos : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hMpos
  have h50gt : (M : ℝ) ^ 2 < 25 * ((2 * (G.induce V').edgeSet.ncard : ℕ) : ℝ) := by
    have := (lt_div_iff₀ hM2pos).mp (by linarith : 1 / 25 < ((2 * (G.induce V').edgeSet.ncard : ℕ) : ℝ) / (M : ℝ) ^ 2)
    linarith
  have hN2le : ((Fintype.card V ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le 2
  have h50r : ((Fintype.card V ^ 2 : ℕ) : ℝ) < ((50 * (G.induce V').edgeSet.ncard : ℕ) : ℝ) := by
    push_cast at h50gt hN2le ⊢; linarith
  exact_mod_cast h50r

lemma blowup_c5_cap (w : Fin 12 → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin 12, w i) = 1) (hno : ¬ Goal12 w)
    (C : Fin 12 → Option (Fin 5))
    (hEdge : ∀ i j : Fin 12, ∀ a b : Fin 5, C i = some a → C j = some b → (R12 i j ↔ SparseCore40.near a b)) :
    40 * (∑ i : Fin 12, if (C i).isSome then w i else 0) ≤ 39 := by
  classical
  by_contra hgt
  push_neg at hgt
  obtain ⟨M0, hM0⟩ := blowup_exists_threshold w hw0 hsum hno
  have hsplit : (∑ i : Fin 12, if (C i).isSome then w i else 0) +
      (∑ i : Fin 12, if C i = none then w i else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl fun i _ => by cases C i <;> simp
  set outW := ∑ i : Fin 12, if C i = none then w i else 0
  set gap : ℝ := 1 - 40 * outW
  have hgap : 0 < gap := by dsimp [gap]; linarith
  set M : ℕ := max M0 (Nat.ceil (12 / gap) + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have h1 : 1 ≤ M := le_trans (by omega) (le_max_right _ _)
    exact_mod_cast h1
  have hgapM : (12 : ℝ) < gap * (M : ℝ) := by
    have h1 : 12 / gap < (M : ℝ) := by
      have hle : Nat.ceil (12 / gap) + 1 ≤ M := le_max_right _ _
      have hleR : (Nat.ceil (12 / gap) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hle
      linarith [Nat.le_ceil (12 / gap)]
    linarith [(div_lt_iff₀ hgap).mp h1]
  have hH := hM0 M (le_max_left _ _)
  let V := blowupV w M
  let G := blowupG w M
  let c : Fin 12 → ℕ := fun i => Nat.floor ((M : ℝ) * w i)
  let CM : V → Option (Fin 5) := fun x => C x.1
  let O : Finset V := Finset.univ.filter (fun x : V => CM x = none)
  have hOcard : (O.card : ℝ) ≤ (M : ℝ) * outW := by
    have h1 : O.card = ∑ i : Fin 12, if C i = none then c i else 0 := by
      have : O.card = ∑ x : V, if CM x = none then 1 else 0 := by
        dsimp only [O]; rw [Finset.card_filter]
      rw [this]
      change (∑ x : Σ i : Fin 12, Fin (c i), if C x.1 = none then 1 else 0) = _
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h1, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact Nat.floor_le (mul_nonneg hMpos.le (hw0 i))
    · simp
  have hN_ge : (M : ℝ) - 12 ≤ (Fintype.card V : ℝ) := by
    have hcardV : Fintype.card V = ∑ i : Fin 12, c i := by
      simp [V, blowupV, c, Fintype.card_sigma, Fintype.card_fin]
    rw [hcardV, Nat.cast_sum]
    have hsum_gt : ∑ i : Fin 12, ((M : ℝ) * w i - 1) ≤ ∑ i : Fin 12, (c i : ℝ) :=
      Finset.sum_le_sum fun i _ => by linarith [Nat.lt_floor_add_one ((M : ℝ) * w i)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_gt
    norm_num at hsum_gt; linarith
  have hsmallR : (40 * O.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    have h1 : 40 * (O.card : ℝ) ≤ 40 * ((M : ℝ) * outW) := by linarith
    have h2 : 40 * ((M : ℝ) * outW) = (M : ℝ) - gap * (M : ℝ) := by dsimp [gap]; ring
    linarith
  have hsmall : 40 * O.card ≤ Fintype.card V := by exact_mod_cast hsmallR
  have hgoal := SparseCore40.sparseAfterDeletion G (blowupG_cliqueFree w M) CM O hsmall
    (fun x => by simp [O])
    (fun u v a b hu hv => hEdge u.1 v.1 a b hu hv)
  rcases hgoal with ⟨T, hTcard, hTe⟩
  have hTncard : (T : Set V).ncard = Fintype.card V / 2 := by rw [Set.ncard_coe_finset, hTcard]
  dsimp only [V, G] at hTncard hTe
  have hbig := hH (T : Set (blowupV w M)) (by omega)
  omega

/-! ## Section 3: Fast `Vec12` linear arithmetic and quadratic test soundness -/

def maskIn (m : ℕ) (i : Fin 12) : Bool := m.testBit i.val

def isIndepMask (m : ℕ) : Bool :=
  (List.finRange 12).all fun i =>
    !(maskIn m i) || (List.finRange 12).all fun j =>
      !(maskIn m j) || !(((A12[i.val]?).getD 0).testBit j.val)

lemma isIndepMask_spec {m : ℕ} (h : isIndepMask m = true) {i j : Fin 12}
    (hi : maskIn m i = true) (hj : maskIn m j = true) : ¬ R12 i j := by
  intro hR
  simp only [isIndepMask, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have h1 := h i (List.mem_finRange i)
  rw [hi] at h1
  rcases h1 with hfalse | h2
  · cases hfalse
  · have h3 := h2 j (List.mem_finRange j)
    rw [hj] at h3
    rcases h3 with hfalse | h4
    · cases hfalse
    · dsimp [R12] at hR; rw [hR] at h4; cases h4

def inNbr (mI : ℕ) (j : Fin 12) : Bool :=
  (List.finRange 12).any fun i => maskIn mI i && ((A12[i.val]?).getD 0).testBit j.val

lemma inNbr_iff (mI : ℕ) (j : Fin 12) :
    inNbr mI j = true ↔ ∃ i : Fin 12, maskIn mI i = true ∧ R12 i j := by
  simp [inNbr, List.any_eq_true, R12]

def E12Sub (mT : ℕ) (w : Fin 12 → ℝ) : ℝ :=
  ∑ i : Fin 12, ∑ j : Fin 12,
    if R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then w i * w j else 0

lemma E12Sub_full (w : Fin 12 → ℝ) : E12Sub 4095 w = E12 w := by
  have hall : ∀ i : Fin 12, maskIn 4095 i = true := by decide +kernel
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [hall i, hall j]

def surpAt (mT : ℕ) (i : Fin 12) : ℤ :=
  if maskIn mT i then 1 else -1

def priceAt (mT mP t : ℕ) (i : Fin 12) : ℤ :=
  let ti : ℤ := (t : ℤ)
  let inTP : ℤ := if maskIn mT i && maskIn mP i then 1 else 0
  4 * ti - ti * ti * (1 - 2 * inTP)

structure Vec12 where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ
  v8 : ℤ
  v9 : ℤ
  v10 : ℤ
  v11 : ℤ
  deriving DecidableEq

def Vec12.get (v : Vec12) : Fin 12 → ℤ
  | ⟨0, _⟩ => v.v0
  | ⟨1, _⟩ => v.v1
  | ⟨2, _⟩ => v.v2
  | ⟨3, _⟩ => v.v3
  | ⟨4, _⟩ => v.v4
  | ⟨5, _⟩ => v.v5
  | ⟨6, _⟩ => v.v6
  | ⟨7, _⟩ => v.v7
  | ⟨8, _⟩ => v.v8
  | ⟨9, _⟩ => v.v9
  | ⟨10, _⟩ => v.v10
  | ⟨11, _⟩ => v.v11

def Vec12.zero : Vec12 := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩

def Vec12.neg (v : Vec12) : Vec12 :=
  ⟨-v.v0,-v.v1,-v.v2,-v.v3,-v.v4,-v.v5,-v.v6,-v.v7,-v.v8,-v.v9,-v.v10,-v.v11⟩

def Vec12.addScaled (c : ℕ) (v acc : Vec12) : Vec12 :=
  let ci : ℤ := (c : ℤ)
  ⟨acc.v0 + ci * v.v0, acc.v1 + ci * v.v1, acc.v2 + ci * v.v2, acc.v3 + ci * v.v3,
   acc.v4 + ci * v.v4, acc.v5 + ci * v.v5, acc.v6 + ci * v.v6, acc.v7 + ci * v.v7,
   acc.v8 + ci * v.v8, acc.v9 + ci * v.v9, acc.v10 + ci * v.v10, acc.v11 + ci * v.v11⟩

def Vec12.leScaled (a : Vec12) (den : ℕ) (b : Vec12) : Bool :=
  let d : ℤ := (den : ℤ)
  decide (a.v0 ≤ d * b.v0) && decide (a.v1 ≤ d * b.v1) && decide (a.v2 ≤ d * b.v2) &&
  decide (a.v3 ≤ d * b.v3) && decide (a.v4 ≤ d * b.v4) && decide (a.v5 ≤ d * b.v5) &&
  decide (a.v6 ≤ d * b.v6) && decide (a.v7 ≤ d * b.v7) && decide (a.v8 ≤ d * b.v8) &&
  decide (a.v9 ≤ d * b.v9) && decide (a.v10 ≤ d * b.v10) && decide (a.v11 ≤ d * b.v11)

def Vec12.leNegOne (a : Vec12) : Bool :=
  decide (a.v0 ≤ -1) && decide (a.v1 ≤ -1) && decide (a.v2 ≤ -1) && decide (a.v3 ≤ -1) &&
  decide (a.v4 ≤ -1) && decide (a.v5 ≤ -1) && decide (a.v6 ≤ -1) && decide (a.v7 ≤ -1) &&
  decide (a.v8 ≤ -1) && decide (a.v9 ≤ -1) && decide (a.v10 ≤ -1) && decide (a.v11 ≤ -1)

def Vec12.maxAbs (v : Vec12) : ℕ :=
  Nat.max v.v0.natAbs (Nat.max v.v1.natAbs (Nat.max v.v2.natAbs (Nat.max v.v3.natAbs
    (Nat.max v.v4.natAbs (Nat.max v.v5.natAbs (Nat.max v.v6.natAbs (Nat.max v.v7.natAbs
      (Nat.max v.v8.natAbs (Nat.max v.v9.natAbs (Nat.max v.v10.natAbs v.v11.natAbs))))))))))

private lemma le_natMax_left {x a b : ℕ} (h : x ≤ a) : x ≤ Nat.max a b :=
  le_max_of_le_left h

private lemma le_natMax_right {x a b : ℕ} (h : x ≤ b) : x ≤ Nat.max a b :=
  le_max_of_le_right h

lemma Vec12.natAbs_le_maxAbs (v : Vec12) (i : Fin 12) : (v.get i).natAbs ≤ v.maxAbs := by
  fin_cases i <;> dsimp only [Vec12.get, Vec12.maxAbs]
  · exact le_natMax_left le_rfl
  · exact le_natMax_right (le_natMax_left le_rfl)
  · exact le_natMax_right (le_natMax_right (le_natMax_left le_rfl))
  · exact le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_left le_rfl)))
  · exact le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_left le_rfl))))
  · exact le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_left le_rfl)))))
  · exact le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_left le_rfl))))))
  · exact le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_left le_rfl)))))))
  · exact le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_left le_rfl))))))))
  · exact le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_left le_rfl)))))))))
  · exact le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_left le_rfl))))))))))
  · exact le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right (le_natMax_right le_rfl))))))))))

def lin12 (v : Vec12) (w : Fin 12 → ℝ) : ℝ :=
  ∑ i : Fin 12, (v.get i : ℝ) * w i

lemma lin12_zero (w : Fin 12 → ℝ) : lin12 Vec12.zero w = 0 := by
  simp [lin12, Vec12.zero, Vec12.get, Fin.sum_univ_succ]

lemma lin12_neg (v : Vec12) (w : Fin 12 → ℝ) : lin12 v.neg w = - lin12 v w := by
  dsimp [lin12]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i <;> simp [Vec12.neg, Vec12.get]

lemma lin12_addScaled (c : ℕ) (v acc : Vec12) (w : Fin 12 → ℝ) :
    lin12 (Vec12.addScaled c v acc) w = lin12 acc w + (c : ℝ) * lin12 v w := by
  dsimp [lin12]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i <;> simp [Vec12.addScaled, Vec12.get] <;> ring

lemma Vec12.leScaled_spec {a b : Vec12} {den : ℕ} (h : a.leScaled den b = true) (i : Fin 12) :
    a.get i ≤ (den : ℤ) * b.get i := by
  simp only [Vec12.leScaled, Bool.and_eq_true, decide_eq_true_eq] at h
  fin_cases i <;> dsimp [Vec12.get] <;> tauto

lemma Vec12.leNegOne_spec {a : Vec12} (h : a.leNegOne = true) (i : Fin 12) :
    a.get i ≤ -1 := by
  simp only [Vec12.leNegOne, Bool.and_eq_true, decide_eq_true_eq] at h
  fin_cases i <;> dsimp [Vec12.get] <;> tauto

def surpVec (mT : ℕ) : Vec12 :=
  ⟨surpAt mT 0, surpAt mT 1, surpAt mT 2, surpAt mT 3, surpAt mT 4, surpAt mT 5,
   surpAt mT 6, surpAt mT 7, surpAt mT 8, surpAt mT 9, surpAt mT 10, surpAt mT 11⟩

def priceVec (mT mP t : ℕ) : Vec12 :=
  ⟨priceAt mT mP t 0, priceAt mT mP t 1, priceAt mT mP t 2, priceAt mT mP t 3,
   priceAt mT mP t 4, priceAt mT mP t 5, priceAt mT mP t 6, priceAt mT mP t 7,
   priceAt mT mP t 8, priceAt mT mP t 9, priceAt mT mP t 10, priceAt mT mP t 11⟩

def indVec (m : ℕ) : Vec12 :=
  ⟨if maskIn m 0 then 1 else 0, if maskIn m 1 then 1 else 0, if maskIn m 2 then 1 else 0,
   if maskIn m 3 then 1 else 0, if maskIn m 4 then 1 else 0, if maskIn m 5 then 1 else 0,
   if maskIn m 6 then 1 else 0, if maskIn m 7 then 1 else 0, if maskIn m 8 then 1 else 0,
   if maskIn m 9 then 1 else 0, if maskIn m 10 then 1 else 0, if maskIn m 11 then 1 else 0⟩

def pnVec (mP k : ℕ) : Vec12 :=
  ⟨if maskIn mP 0 && ((A12[k]?).getD 0).testBit 0 then 1 else 0,
   if maskIn mP 1 && ((A12[k]?).getD 0).testBit 1 then 1 else 0,
   if maskIn mP 2 && ((A12[k]?).getD 0).testBit 2 then 1 else 0,
   if maskIn mP 3 && ((A12[k]?).getD 0).testBit 3 then 1 else 0,
   if maskIn mP 4 && ((A12[k]?).getD 0).testBit 4 then 1 else 0,
   if maskIn mP 5 && ((A12[k]?).getD 0).testBit 5 then 1 else 0,
   if maskIn mP 6 && ((A12[k]?).getD 0).testBit 6 then 1 else 0,
   if maskIn mP 7 && ((A12[k]?).getD 0).testBit 7 then 1 else 0,
   if maskIn mP 8 && ((A12[k]?).getD 0).testBit 8 then 1 else 0,
   if maskIn mP 9 && ((A12[k]?).getD 0).testBit 9 then 1 else 0,
   if maskIn mP 10 && ((A12[k]?).getD 0).testBit 10 then 1 else 0,
   if maskIn mP 11 && ((A12[k]?).getD 0).testBit 11 then 1 else 0⟩

def trigVec (mI : ℕ) : Vec12 :=
  ⟨if maskIn mI 0 then 4 else -1, if maskIn mI 1 then 4 else -1, if maskIn mI 2 then 4 else -1,
   if maskIn mI 3 then 4 else -1, if maskIn mI 4 then 4 else -1, if maskIn mI 5 then 4 else -1,
   if maskIn mI 6 then 4 else -1, if maskIn mI 7 then 4 else -1, if maskIn mI 8 then 4 else -1,
   if maskIn mI 9 then 4 else -1, if maskIn mI 10 then 4 else -1, if maskIn mI 11 then 4 else -1⟩

def expVec (mI : ℕ) : Vec12 :=
  ⟨if maskIn mI 0 then -2 else if inNbr mI 0 then 2 else -1,
   if maskIn mI 1 then -2 else if inNbr mI 1 then 2 else -1,
   if maskIn mI 2 then -2 else if inNbr mI 2 then 2 else -1,
   if maskIn mI 3 then -2 else if inNbr mI 3 then 2 else -1,
   if maskIn mI 4 then -2 else if inNbr mI 4 then 2 else -1,
   if maskIn mI 5 then -2 else if inNbr mI 5 then 2 else -1,
   if maskIn mI 6 then -2 else if inNbr mI 6 then 2 else -1,
   if maskIn mI 7 then -2 else if inNbr mI 7 then 2 else -1,
   if maskIn mI 8 then -2 else if inNbr mI 8 then 2 else -1,
   if maskIn mI 9 then -2 else if inNbr mI 9 then 2 else -1,
   if maskIn mI 10 then -2 else if inNbr mI 10 then 2 else -1,
   if maskIn mI 11 then -2 else if inNbr mI 11 then 2 else -1⟩

lemma surpVec_get (mT : ℕ) (i : Fin 12) : (surpVec mT).get i = surpAt mT i := by
  fin_cases i <;> rfl

lemma priceVec_get (mT mP t : ℕ) (i : Fin 12) : (priceVec mT mP t).get i = priceAt mT mP t i := by
  fin_cases i <;> rfl

lemma indVec_get (m : ℕ) (i : Fin 12) : (indVec m).get i = if maskIn m i then 1 else 0 := by
  fin_cases i <;> rfl

lemma pnVec_get (mP : ℕ) (k i : Fin 12) :
    (pnVec mP k.val).get i = if maskIn mP i && ((A12[k.val]?).getD 0).testBit i.val then 1 else 0 := by
  fin_cases i <;> rfl

lemma lin12_indVec (m : ℕ) (w : Fin 12 → ℝ) :
    lin12 (indVec m) w = ∑ i : Fin 12, if maskIn m i then w i else 0 := by
  dsimp [lin12]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [indVec_get]; cases maskIn m i <;> simp

lemma lin12_pnVec (mP : ℕ) (k : Fin 12) (w : Fin 12 → ℝ) :
    lin12 (pnVec mP k.val) w = ∑ i : Fin 12, if maskIn mP i = true ∧ R12 k i then w i else 0 := by
  dsimp [lin12]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pnVec_get]; dsimp [R12]
  by_cases h1 : maskIn mP i = true <;> by_cases h2 : ((A12[k.val]?).getD 0).testBit i.val = true <;> simp [h1, h2]

def onesVec : Vec12 := ⟨1,1,1,1,1,1,1,1,1,1,1,1⟩

lemma lin12_ones (w : Fin 12 → ℝ) : lin12 onesVec w = ∑ i : Fin 12, w i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i <;> simp [onesVec, Vec12.get]

lemma expVec_nonneg_of_trig {w : Fin 12 → ℝ} (hsum : (∑ i : Fin 12, w i) = 1)
    (hind_exp : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) →
      1 ≤ 5 * (∑ i ∈ I, w i) →
      1 + (∑ i ∈ I, w i) < 3 * (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R12 i j), w j))
    (mI : ℕ) (hInd : isIndepMask mI = true) (htrig : 0 ≤ lin12 (trigVec mI) w) :
    0 ≤ lin12 (expVec mI) w := by
  let I : Finset (Fin 12) := Finset.univ.filter (fun i => maskIn mI i = true)
  let N : Finset (Fin 12) := Finset.univ.filter (fun j => ∃ i ∈ I, R12 i j)
  have hI : ∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j := fun i hi j hj =>
    isIndepMask_spec hInd (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have htrig_eq : lin12 (trigVec mI) w = 5 * (∑ i ∈ I, w i) - 1 := by
    have h1 : ∀ i : Fin 12, ((trigVec mI).get i : ℝ) * w i =
        5 * (if maskIn mI i = true then w i else 0) - w i := by
      intro i
      have hget : (trigVec mI).get i = if maskIn mI i = true then 4 else -1 := by
        fin_cases i <;> rfl
      rw [hget]
      by_cases hm : maskIn mI i = true <;> simp [hm] <;> ring
    dsimp [lin12]; simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    congr 2; dsimp [I]; rw [Finset.sum_filter]
  have h1le : 1 ≤ 5 * (∑ i ∈ I, w i) := by linarith
  have hexp := hind_exp I hI h1le
  have hN_iff : ∀ j : Fin 12, j ∈ N ↔ inNbr mI j = true := fun j => by
    simp only [N, I, Finset.mem_filter, Finset.mem_univ, true_and, inNbr_iff]
  have hdisj : ∀ i : Fin 12, maskIn mI i = true → inNbr mI i = false := by
    intro i hi
    cases hn : inNbr mI i
    · rfl
    · obtain ⟨a, ha, hR⟩ := (inNbr_iff mI i).mp hn
      exact (isIndepMask_spec hInd ha hi hR).elim
  have hexp_eq : lin12 (expVec mI) w = 3 * (∑ j ∈ N, w j) - (∑ i ∈ I, w i) - 1 := by
    have h1 : ∀ i : Fin 12, ((expVec mI).get i : ℝ) * w i =
        3 * (if inNbr mI i = true then w i else 0) - (if maskIn mI i = true then w i else 0) - w i := by
      intro i
      have hget : (expVec mI).get i =
          if maskIn mI i = true then -2 else if inNbr mI i = true then 2 else -1 := by
        fin_cases i <;> rfl
      rw [hget]
      by_cases hm : maskIn mI i = true
      · have hn : inNbr mI i = false := hdisj i hm
        simp [hm, hn]; ring
      · by_cases hn : inNbr mI i = true <;> simp [hm, hn] <;> ring
    dsimp [lin12]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    have hsumN : (∑ i : Fin 12, if inNbr mI i = true then w i else 0) = ∑ j ∈ N, w j := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp [hN_iff]
    have hsumI : (∑ i : Fin 12, if maskIn mI i = true then w i else 0) = ∑ i ∈ I, w i := by
      dsimp [I]; rw [Finset.sum_filter]
    rw [hsumN, hsumI]
  rw [hexp_eq]; linarith

def testValidBasic (mT mP t : ℕ) : Bool :=
  if t = 31 then mP == 0
  else if 16 ≤ t ∧ t ≤ 27 then
    let k := t - 16
    !(mP.testBit k) && (mT == (mP ||| (1 <<< k)))
  else
    decide (t ≤ 12) && isIndepMask mP

def Delta12 (mT mP t : ℕ) (w : Fin 12 → ℝ) : ℝ :=
  if t = 31 then
    16 * (lin12 (indVec mT) w) ^ 2 - 100 * E12Sub mT w
  else if 16 ≤ t ∧ t ≤ 27 then
    4 * (∑ i : Fin 12, w i) ^ 2 - 100 * E12Sub mP w - 100 * (lin12 (surpVec mP).neg w * lin12 (pnVec mP (t - 16)) w)
  else
    let S := ∑ i : Fin 12, w i
    let linSurp := ∑ i : Fin 12, (surpAt mT i : ℝ) * w i
    let linPrice := ∑ i : Fin 12, (priceAt mT mP t i : ℝ) * w i
    4 * S * S + linSurp * linPrice - 100 * E12Sub mT w

lemma testBit_one_shiftLeft (k i : Fin 12) :
    (1 <<< k.val).testBit i.val = decide (i = k) := by
  fin_cases k <;> fin_cases i <;> decide

lemma testBit_4095_xor (m : ℕ) (i : Fin 12) :
    maskIn (4095 ^^^ m) i = !maskIn m i := by
  dsimp [maskIn]
  rw [Nat.testBit_xor]
  have h1 : (4095 : ℕ).testBit i.val = true := by fin_cases i <;> decide
  rw [h1]; cases m.testBit i.val <;> rfl

lemma goal12_of_delta_nonneg {w : Fin 12 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin 12, w i) = 1)
    (mT mP t : ℕ) (hvalid : testValidBasic mT mP t = true)
    (hwP_le : 16 ≤ t ∧ t ≤ 27 → 2 * (∑ i : Fin 12, if maskIn mP i then w i else 0) ≤ 1)
    (hsurp : 0 ≤ ∑ i : Fin 12, (surpAt mT i : ℝ) * w i)
    (hdelta : 0 ≤ Delta12 mT mP t w) : Goal12 w := by
  let m : ℝ := ∑ i : Fin 12, if maskIn mT i then w i else 0
  have hlinSurp : (∑ i : Fin 12, (surpAt mT i : ℝ) * w i) = 2 * m - 1 := by
    have h1 : ∀ i : Fin 12, (surpAt mT i : ℝ) * w i = 2 * (if maskIn mT i then w i else 0) - w i := by
      intro i; dsimp [surpAt]; cases maskIn mT i <;> simp <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    dsimp [m]
  have hm_ge : 1 / 2 ≤ m := by linarith
  by_cases ht31 : t = 31
  · subst ht31
    dsimp [Delta12] at hdelta
    rw [lin12_indVec] at hdelta
    have hm_pos : 0 < m := by linarith
    let r : ℝ := 1 / (2 * m)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    let s : Fin 12 → ℝ := fun i => if maskIn mT i then r * w i else 0
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i; dsimp [s]
      split_ifs
      · exact ⟨mul_nonneg hr0 (hw0 i), mul_le_of_le_one_left (hw0 i) hr1⟩
      · exact ⟨le_rfl, hw0 i⟩
    · have h1 : ∑ i : Fin 12, s i = r * m := by
        dsimp [s, m]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [h1]; dsimp [r]; field_simp
    · have hEs : E12 s = r ^ 2 * E12Sub mT w := by
        dsimp [E12, E12Sub, s]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hR : R12 i j <;> cases hTi : maskIn mT i <;> cases hTj : maskIn mT j <;> simp [hR] <;> ring
      rw [hEs]; dsimp [r]
      have hrew : 25 * ((1 / (2 * m)) ^ 2 * E12Sub mT w) = (25 * E12Sub mT w) / (4 * m ^ 2) := by ring
      rw [hrew, div_le_one (by positivity : 0 < 4 * m ^ 2)]
      change 25 * E12Sub mT w ≤ 4 * m ^ 2
      dsimp [m] at hdelta ⊢; linarith
  · by_cases htext : 16 ≤ t ∧ t ≤ 27
    · dsimp [testValidBasic] at hvalid
      rw [if_neg ht31, if_pos htext] at hvalid
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hvalid
      rcases hvalid with ⟨hkNotIn, hmTeq⟩
      let k : Fin 12 := ⟨t - 16, by omega⟩
      have hkNotIn' : maskIn mP k = false := hkNotIn
      dsimp [Delta12] at hdelta
      rw [if_neg ht31, if_pos htext, hsum] at hdelta
      let wP : ℝ := ∑ i : Fin 12, if maskIn mP i then w i else 0
      have hwP_le_half : wP ≤ 1 / 2 := by have := hwP_le htext; dsimp [wP]; linarith
      have hm_eq : m = wP + w k := by
        have hbit : ∀ i : Fin 12, maskIn mT i = (maskIn mP i || decide (i = k)) := fun i => by
          rw [hmTeq]; dsimp [maskIn]; rw [Nat.testBit_or]; exact congrArg (mP.testBit i.val || ·) (testBit_one_shiftLeft k i)
        have h1 : ∀ i : Fin 12, (if maskIn mT i then w i else 0) =
            (if maskIn mP i then w i else 0) + (if i = k then w i else 0) := by
          intro i; rw [hbit i]
          by_cases hik : i = k
          · subst hik; simp [hkNotIn']
          · cases maskIn mP i <;> simp [hik]
        dsimp [m, wP]
        simp_rw [h1]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      set rem : ℝ := 1 / 2 - wP
      have hrem0 : 0 ≤ rem := by dsimp [rem]; linarith
      have hrem_le : rem ≤ w k := by dsimp [rem]; linarith
      let s : Fin 12 → ℝ := fun i => if maskIn mP i then w i else if i = k then rem else 0
      refine ⟨s, ?_, ?_, ?_⟩
      · intro i; dsimp [s]
        split_ifs with hi hik
        · exact ⟨hw0 i, le_rfl⟩
        · subst hik; exact ⟨hrem0, hrem_le⟩
        · exact ⟨le_rfl, hw0 i⟩
      · have h1 : ∀ i : Fin 12, s i = (if maskIn mP i then w i else 0) + (if i = k then rem else 0) := by
          intro i; dsimp [s]
          by_cases hik : i = k
          · subst hik; simp [hkNotIn']
          · cases maskIn mP i <;> simp [hik]
        simp_rw [h1]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp [rem, wP]; ring
      · have hEs : E12 s = E12Sub mP w + 2 * rem * lin12 (pnVec mP k.val) w := by
          rw [lin12_pnVec]
          dsimp [E12, E12Sub]
          have hpair : ∀ i j : Fin 12, (if R12 i j then s i * s j else 0) =
              (if R12 i j ∧ maskIn mP i = true ∧ maskIn mP j = true then w i * w j else 0) +
              ((if i = k ∧ maskIn mP j = true ∧ R12 k j then rem * w j else 0) +
               (if j = k ∧ maskIn mP i = true ∧ R12 k i then rem * w i else 0)) := by
            intro i j; dsimp [s]
            by_cases hiP : maskIn mP i = true <;> by_cases hjP : maskIn mP j = true
            · have hik : i ≠ k := fun h => by subst h; simp [hkNotIn'] at hiP
              have hjk : j ≠ k := fun h => by subst h; simp [hkNotIn'] at hjP
              by_cases hR : R12 i j <;> simp [hiP, hjP, hik, hjk, hR]
            · have hik : i ≠ k := fun h => by subst h; simp [hkNotIn'] at hiP
              by_cases hjk : j = k
              · subst hjk
                by_cases hR : R12 k i
                · have hR' := R12_sym k i hR; simp [hiP, hjP, hik, hR, hR']; ring
                · have hR' : ¬ R12 i k := fun h => hR (R12_sym i k h); simp [hiP, hjP, hik, hR, hR']
              · simp [hiP, hjP, hik, hjk]
            · have hjk : j ≠ k := fun h => by subst h; simp [hkNotIn'] at hjP
              by_cases hik : i = k
              · subst hik
                by_cases hR : R12 k j <;> simp [hiP, hjP, hjk, hR]
              · simp [hiP, hjP, hik, hjk]
            · by_cases hik : i = k <;> by_cases hjk : j = k
              · subst hik; subst hjk; simp [hiP, R12_irrefl]
              · simp [hiP, hjP, hik, hjk]
              · simp [hiP, hjP, hik, hjk]
              · simp [hiP, hjP, hik, hjk]
          simp_rw [hpair, Finset.sum_add_distrib]
          have hA : ∑ i : Fin 12, ∑ j : Fin 12, (if i = k ∧ maskIn mP j = true ∧ R12 k j then rem * w j else 0) =
              rem * ∑ j : Fin 12, if maskIn mP j = true ∧ R12 k j then w j else 0 := by
            have h1 : ∀ i : Fin 12, (∑ j : Fin 12, if i = k ∧ maskIn mP j = true ∧ R12 k j then rem * w j else 0) =
                if i = k then rem * ∑ j : Fin 12, if maskIn mP j = true ∧ R12 k j then w j else 0 else 0 := by
              intro i; by_cases hik : i = k
              · subst hik; rw [if_pos rfl, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by by_cases hP : maskIn mP j = true ∧ R12 k j <;> simp [hP]
              · simp [hik]
            simp_rw [h1]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hB : ∑ i : Fin 12, ∑ j : Fin 12, (if j = k ∧ maskIn mP i = true ∧ R12 k i then rem * w i else 0) =
              rem * ∑ i : Fin 12, if maskIn mP i = true ∧ R12 k i then w i else 0 := by
            rw [Finset.sum_comm]
            have h1 : ∀ j : Fin 12, (∑ i : Fin 12, if j = k ∧ maskIn mP i = true ∧ R12 k i then rem * w i else 0) =
                if j = k then rem * ∑ i : Fin 12, if maskIn mP i = true ∧ R12 k i then w i else 0 else 0 := by
              intro j; by_cases hjk : j = k
              · subst hjk; rw [if_pos rfl, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by by_cases hP : maskIn mP i = true ∧ R12 k i <;> simp [hP]
              · simp [hjk]
            simp_rw [h1]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hA, hB]; ring
        have hneg : lin12 (surpVec mP).neg w = 2 * rem := by
          rw [lin12_neg]
          have h1 : lin12 (surpVec mP) w = 2 * wP - 1 := by
            have h2 : ∀ i : Fin 12, ((surpVec mP).get i : ℝ) * w i = 2 * (if maskIn mP i then w i else 0) - w i := by
              intro i; rw [surpVec_get]; dsimp [surpAt]; cases maskIn mP i <;> simp <;> ring
            dsimp [lin12]; simp_rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
            dsimp [wP]
          rw [h1]; dsimp [rem]; ring
        rw [hEs]
        change 0 ≤ 4 * 1 ^ 2 - 100 * E12Sub mP w - 100 * (lin12 (surpVec mP).neg w * lin12 (pnVec mP k.val) w) at hdelta
        rw [hneg] at hdelta
        linarith
    · -- Standard Delta12 (t ≤ 12)
      dsimp [testValidBasic] at hvalid
      rw [if_neg ht31, if_neg htext] at hvalid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
      have hPind : isIndepMask mP = true := hvalid.2
      dsimp [Delta12] at hdelta
      rw [if_neg ht31, if_neg htext] at hdelta
      let a : ℝ := ∑ i : Fin 12, if maskIn mT i && maskIn mP i then w i else 0
      have hlinPrice : (∑ i : Fin 12, (priceAt mT mP t i : ℝ) * w i) =
          4 * (t : ℝ) - (t : ℝ) ^ 2 * (1 - 2 * a) := by
        have h1 : ∀ i : Fin 12, (priceAt mT mP t i : ℝ) * w i =
            (4 * (t : ℝ) - (t : ℝ) ^ 2) * w i + 2 * (t : ℝ) ^ 2 * (if maskIn mT i && maskIn mP i then w i else 0) := by
          intro i; dsimp [priceAt]
          by_cases h : (maskIn mT i && maskIn mP i) = true
          · simp only [h, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]; ring
          · simp only [h, Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one, Int.cast_zero]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
        dsimp [a]; ring
      have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => by split_ifs; exact hw0 i; exact le_rfl
      have ha_le_m : a ≤ m := Finset.sum_le_sum fun i _ => by
        cases hTi : maskIn mT i <;> cases hPi : maskIn mP i <;> simp [hw0 i]
      rcases le_or_gt (1 / 2 : ℝ) a with ha_big | ha_lt
      · have ha_pos : 0 < a := by linarith
        let s : Fin 12 → ℝ := fun i => if maskIn mT i && maskIn mP i then (1 / (2 * a)) * w i else 0
        refine ⟨s, ?_, ?_, ?_⟩
        · intro i; dsimp [s]
          split_ifs
          · exact ⟨mul_nonneg (by positivity) (hw0 i),
              mul_le_of_le_one_left (hw0 i) ((div_le_one (by positivity)).mpr (by linarith))⟩
          · exact ⟨le_rfl, hw0 i⟩
        · dsimp [s]
          have h1 : ∑ i : Fin 12, (if maskIn mT i && maskIn mP i then (1 / (2 * a)) * w i else 0) =
              (1 / (2 * a)) * a := by
            calc ∑ i : Fin 12, (if maskIn mT i && maskIn mP i then (1 / (2 * a)) * w i else 0)
                = ∑ i : Fin 12, (1 / (2 * a)) * (if maskIn mT i && maskIn mP i then w i else 0) :=
                    Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
              _ = (1 / (2 * a)) * a := by rw [← Finset.mul_sum]
          rw [h1]; field_simp
        · have hE0 : E12 s = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            by_cases hR : R12 i j
            · simp only [if_pos hR, s]
              cases hTi : maskIn mT i <;> cases hPi : maskIn mP i <;>
              cases hTj : maskIn mT j <;> cases hPj : maskIn mP j <;> simp
              exact (isIndepMask_spec hPind hPi hPj hR).elim
            · simp [hR]
          rw [hE0]; norm_num
      · have hma_pos : 0 < m - a := by linarith
        let r : ℝ := (1 / 2 - a) / (m - a)
        have hr0 : 0 ≤ r := div_nonneg (by linarith) hma_pos.le
        have hr1 : r ≤ 1 := (div_le_one hma_pos).mpr (by linarith)
        let s : Fin 12 → ℝ := fun i =>
          if maskIn mT i then (if maskIn mP i then w i else r * w i) else 0
        refine ⟨s, ?_, ?_, ?_⟩
        · intro i; dsimp [s]
          cases maskIn mT i
          · simp [hw0 i]
          · cases maskIn mP i
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨mul_nonneg hr0 (hw0 i), mul_le_of_le_one_left (hw0 i) hr1⟩
            · simp [hw0 i]
        · have hdecomp : ∑ i : Fin 12, s i = a + r * (m - a) := by
            have h1 : ∀ i : Fin 12, s i =
                (if maskIn mT i && maskIn mP i then w i else 0) +
                r * ((if maskIn mT i then w i else 0) - (if maskIn mT i && maskIn mP i then w i else 0)) := by
              intro i; dsimp [s]; cases maskIn mT i <;> cases maskIn mP i <;> simp <;> ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
            dsimp [a, m]
          rw [hdecomp]; dsimp [r]; field_simp [hma_pos.ne']; ring
        · have hEs_le : E12 s ≤ r * E12Sub mT w := by
            dsimp [E12, E12Sub]
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hR : R12 i j
            · dsimp [s]
              cases hTi : maskIn mT i <;> cases hTj : maskIn mT j
              · simp [hR]
              · simp [hR]
              · simp [hR]
              · simp only [hR, true_and, ↓reduceIte]
                cases hPi : maskIn mP i <;> cases hPj : maskIn mP j
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have hr2 : r * r ≤ r := by nlinarith
                  have hww : 0 ≤ w i * w j := mul_nonneg (hw0 i) (hw0 j)
                  nlinarith
                · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
                · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
                · exact (isIndepMask_spec hPind hPi hPj hR).elim
            · simp [hR]
          have hdelta' : 100 * E12Sub mT w ≤ 4 + (2 * m - 1) * (4 * (t : ℝ) - (t : ℝ) ^ 2 * (1 - 2 * a)) := by
            rw [hsum, hlinSurp, hlinPrice] at hdelta
            linarith
          have hc_pos : 0 < 1 - 2 * a := by linarith
          have hsq : 0 ≤ (2 - (t : ℝ) * (1 - 2 * a)) ^ 2 := sq_nonneg _
          have h2m1 : 0 ≤ 2 * m - 1 := by linarith
          have hquad_ineq : (4 * (t : ℝ) - (t : ℝ) ^ 2 * (1 - 2 * a)) * (1 - 2 * a) ≤ 4 := by nlinarith
          have hmul_ineq : 100 * E12Sub mT w * (1 - 2 * a) ≤ 4 * (1 - 2 * a) + 4 * (2 * m - 1) := by
            have h1 := mul_le_mul_of_nonneg_right hdelta' hc_pos.le
            have h2 := mul_le_mul_of_nonneg_left hquad_ineq h2m1
            nlinarith
          have h25r : 25 * (r * E12Sub mT w) ≤ 1 := by
            dsimp [r]
            have h3 : 25 * ((1 / 2 - a) * E12Sub mT w) ≤ m - a := by linarith
            have h4 : 25 * ((1 / 2 - a) / (m - a) * E12Sub mT w) =
                25 * ((1 / 2 - a) * E12Sub mT w) / (m - a) := by ring
            rw [h4, div_le_one hma_pos]
            exact h3
          linarith

/-! ## Section 4: 12-vertex Sidon packing and single-pass bitmask checker -/

def mark : Fin 12 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 24
  | ⟨4, _⟩ => 29
  | ⟨5, _⟩ => 40
  | ⟨6, _⟩ => 43
  | ⟨7, _⟩ => 55
  | ⟨8, _⟩ => 68
  | ⟨9, _⟩ => 75
  | ⟨10, _⟩ => 76
  | ⟨11, _⟩ => 85
def numSlots : ℕ := 171

lemma mark_add_lt : ∀ i j : Fin 12, mark i + mark j < numSlots := by decide +kernel

lemma mark_sidon : ∀ i j i' j' : Fin 12,
    mark i + mark j = mark i' + mark j' → (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  decide +kernel

def posPart (z : ℤ) : ℕ := z.toNat
def negPart (z : ℤ) : ℕ := (-z).toNat

lemma posPart_sub_negPart (z : ℤ) : (posPart z : ℤ) - (negPart z : ℤ) = z := by
  dsimp [posPart, negPart]; omega

lemma posPart_le_natAbs (z : ℤ) : posPart z ≤ z.natAbs := by
  dsimp [posPart]; omega

lemma negPart_le_natAbs (z : ℤ) : negPart z ≤ z.natAbs := by
  dsimp [negPart]; omega

private lemma negPart_ite01 (b : Bool) : negPart (if b then (1 : ℤ) else 0) = 0 := by
  cases b <;> rfl

def Vec12.packPos (B : ℕ) (v : Vec12) : ℕ :=
  (posPart v.v0 <<< (B * 0)) + (posPart v.v1 <<< (B * 2)) + (posPart v.v2 <<< (B * 6)) +
  (posPart v.v3 <<< (B * 24)) + (posPart v.v4 <<< (B * 29)) + (posPart v.v5 <<< (B * 40)) +
  (posPart v.v6 <<< (B * 43)) + (posPart v.v7 <<< (B * 55)) + (posPart v.v8 <<< (B * 68)) +
  (posPart v.v9 <<< (B * 75)) + (posPart v.v10 <<< (B * 76)) + (posPart v.v11 <<< (B * 85))

def Vec12.packNeg (B : ℕ) (v : Vec12) : ℕ :=
  (negPart v.v0 <<< (B * 0)) + (negPart v.v1 <<< (B * 2)) + (negPart v.v2 <<< (B * 6)) +
  (negPart v.v3 <<< (B * 24)) + (negPart v.v4 <<< (B * 29)) + (negPart v.v5 <<< (B * 40)) +
  (negPart v.v6 <<< (B * 43)) + (negPart v.v7 <<< (B * 55)) + (negPart v.v8 <<< (B * 68)) +
  (negPart v.v9 <<< (B * 75)) + (negPart v.v10 <<< (B * 76)) + (negPart v.v11 <<< (B * 85))

private lemma fin12_sum_eq {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    ∑ i : Fin 12, f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ := by
  have h : (Finset.univ : Finset (Fin 12)).val =
      Multiset.ofList [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
        ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
        ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩] := by decide
  rw [Finset.sum, h]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ac_rfl

lemma Vec12.packPos_eq_sum (B : ℕ) (v : Vec12) :
    v.packPos B = ∑ i : Fin 12, posPart (v.get i) * 2 ^ (B * mark i) := by
  rw [fin12_sum_eq]
  simp only [Vec12.packPos, Vec12.get, mark, Nat.shiftLeft_eq]

lemma Vec12.packNeg_eq_sum (B : ℕ) (v : Vec12) :
    v.packNeg B = ∑ i : Fin 12, negPart (v.get i) * 2 ^ (B * mark i) := by
  rw [fin12_sum_eq]
  simp only [Vec12.packNeg, Vec12.get, mark, Nat.shiftLeft_eq]

lemma onesVec_packNeg (B : ℕ) : onesVec.packNeg B = 0 := by
  simp [onesVec, Vec12.packNeg, negPart]

lemma onesVec_maxAbs : onesVec.maxAbs = 1 := by decide

lemma indVec_packNeg (B m : ℕ) : (indVec m).packNeg B = 0 := by
  simp only [indVec, Vec12.packNeg, negPart_ite01, Nat.zero_shiftLeft, add_zero]

lemma pnVec_packNeg (B mP k : ℕ) : (pnVec mP k).packNeg B = 0 := by
  simp only [pnVec, Vec12.packNeg, negPart_ite01, Nat.zero_shiftLeft, add_zero]

def edges24 : List (Fin 12 × Fin 12) := [(0, 9), (0, 10), (0, 11), (1, 6), (1, 8), (1, 10), (1, 11), (2, 5), (2, 7), (2, 9), (2, 11), (3, 6), (3, 7), (3, 8), (3, 11), (4, 5), (4, 7), (4, 8), (4, 11), (5, 6), (5, 10), (6, 9), (7, 10), (8, 9)]

lemma edges24_nodup : edges24.Nodup := by decide +kernel
lemma mem_edges24 : ∀ i j : Fin 12, (i, j) ∈ edges24 ↔ i.val < j.val ∧ R12 i j := by decide +kernel

def edgePack (B mT : ℕ) : ℕ :=
  edges24.foldl (fun acc e =>
    if maskIn mT e.1 && maskIn mT e.2 then acc + (2 <<< (B * (mark e.1 + mark e.2))) else acc) 0

def radSum (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => radSum B f k + f k * 2 ^ (B * k)

lemma radSum_eq_finset_sum (B : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    radSum B f k = ∑ s ∈ Finset.range k, f s * 2 ^ (B * s) := by
  induction k with
  | zero => simp [radSum]
  | succ k ih => rw [radSum, Finset.sum_range_succ, ih]

lemma radSum_add (B : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    radSum B f k + radSum B g k = radSum B (fun s => f s + g s) k := by
  induction k with
  | zero => simp [radSum]
  | succ k ih =>
    simp only [radSum]
    linarith [Nat.add_mul (f k) (g k) (2 ^ (B * k))]

lemma radSum_lt (B : ℕ) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ j < k, f j < 2 ^ B) :
    radSum B f k < 2 ^ (B * k) := by
  induction k with
  | zero => simp [radSum]
  | succ k ih =>
    rw [radSum]
    have h1 : radSum B f k < 2 ^ (B * k) := ih fun j hj => hf j (Nat.lt_succ_of_lt hj)
    have h2 : f k + 1 ≤ 2 ^ B := hf k (Nat.lt_succ_self k)
    have h3 : (f k + 1) * 2 ^ (B * k) ≤ 2 ^ B * 2 ^ (B * k) := Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ B * 2 ^ (B * k) = 2 ^ (B * (k + 1)) := by
      rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
    have h5 : radSum B f k + f k * 2 ^ (B * k) < (f k + 1) * 2 ^ (B * k) := by
      rw [Nat.add_mul, one_mul]; omega
    omega

lemma radSum_div_mod (B : ℕ) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ j < k, f j < 2 ^ B) :
    ∀ j < k, (radSum B f k / 2 ^ (B * j)) % 2 ^ B = f j := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [radSum]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · have hpow : 2 ^ (B * k) = 2 ^ (B * j) * 2 ^ B * 2 ^ (B * (k - j - 1)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        have : j + 1 ≤ k := hlt
        calc B * k = B * (j + 1 + (k - j - 1)) := by congr 1; omega
          _ = B * j + B + B * (k - j - 1) := by ring
      have hdiv : (radSum B f k + f k * 2 ^ (B * k)) / 2 ^ (B * j) =
          radSum B f k / 2 ^ (B * j) + (f k * 2 ^ (B * (k - j - 1))) * 2 ^ B := by
        have hrew : f k * 2 ^ (B * k) = (f k * 2 ^ (B * (k - j - 1)) * 2 ^ B) * 2 ^ (B * j) := by
          rw [hpow]; ring
        rw [hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
      rw [hdiv, Nat.add_mul_mod_self_right]
      exact ih (fun m hm => hf m (Nat.lt_succ_of_lt hm)) j hlt
    · have hlt' : radSum B f j < 2 ^ (B * j) := radSum_lt B f j fun m hm => hf m (Nat.lt_succ_of_lt hm)
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt', zero_add]
      exact Nat.mod_eq_of_lt (hf j (Nat.lt_succ_self j))

lemma radSum_testBit_top (B : ℕ) (hB : 1 ≤ B) (f : ℕ → ℕ) (k : ℕ)
    (hf : ∀ j < k, f j < 2 ^ B) {j : ℕ} (hj : j < k) :
    (radSum B f k).testBit (B * j + (B - 1)) = true ↔ 2 ^ (B - 1) ≤ f j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  set q := radSum B f k / 2 ^ (B * j)
  have hmod : q % 2 ^ B = f j := radSum_div_mod B f k hf j hj
  have h2B : 2 ^ B = 2 ^ (B - 1) * 2 := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, Nat.pow_succ]
  have hq : q = (2 * (q / 2 ^ B)) * 2 ^ (B - 1) + f j := by
    have hdm := Nat.div_add_mod q (2 ^ B)
    rw [hmod] at hdm
    have hmul : 2 ^ B * (q / 2 ^ B) = (2 * (q / 2 ^ B)) * 2 ^ (B - 1) := by rw [h2B]; ring
    linarith
  have hqdiv : q / 2 ^ (B - 1) = 2 * (q / 2 ^ B) + f j / 2 ^ (B - 1) := by
    conv_lhs => rw [hq]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.add_comm]
  rw [hqdiv, Nat.mul_add_mod]
  have hfj : f j < 2 ^ (B - 1) * 2 := by rw [← h2B]; exact hf j hj
  set x := f j / 2 ^ (B - 1)
  have hq01 : x < 2 := by
    dsimp only [x]
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
    linarith
  constructor
  · intro h1
    rcases Nat.eq_zero_or_pos x with hx0 | hxpos
    · rw [hx0] at h1; norm_num at h1
    · have hge1 : 1 ≤ f j / 2 ^ (B - 1) := hxpos
      have := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mp hge1
      linarith
  · intro hle
    have hge1 : 1 ≤ x :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr (by linarith)
    have hx1 : x = 1 := by omega
    rw [hx1]

def mkGuardMask (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mkGuardMask B k + (1 <<< (B * k + (B - 1)))

def guardMask (B : ℕ) : ℕ := mkGuardMask B numSlots

lemma mkGuardMask_eq_radSum (B : ℕ) (k : ℕ) :
    mkGuardMask B k = radSum B (fun _ => 2 ^ (B - 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mkGuardMask, radSum, ih, Nat.shiftLeft_eq, one_mul, Nat.pow_add, mul_comm]

def monomVal (w : Fin 12 → ℝ) (s : ℕ) : ℝ :=
  match (List.finRange 12).findSome? (fun i =>
    (List.finRange 12).findSome? (fun j =>
      if mark i + mark j == s then some (i, j) else none)) with
  | some (i, j) => w i * w j
  | none => 0

lemma monomVal_nonneg {w : Fin 12 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (s : ℕ) : 0 ≤ monomVal w s := by
  dsimp [monomVal]
  cases h : (List.finRange 12).findSome? _ with
  | none => exact le_rfl
  | some p => exact mul_nonneg (hw0 p.1) (hw0 p.2)

lemma monomVal_mark_add (w : Fin 12 → ℝ) (i j : Fin 12) :
    monomVal w (mark i + mark j) = w i * w j := by
  dsimp [monomVal]
  cases h : (List.finRange 12).findSome? (fun a =>
      (List.finRange 12).findSome? (fun b => if mark a + mark b == mark i + mark j then some (a, b) else none)) with
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp h i (List.mem_finRange i)
    have hnone2 := List.findSome?_eq_none_iff.mp hnone j (List.mem_finRange j)
    simp at hnone2
  | some p =>
    obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨b, _, hb⟩ := List.exists_of_findSome?_eq_some ha
    split at hb
    · rename_i heq
      simp only [Option.some.injEq] at hb
      subst hb
      have heq' : mark a + mark b = mark i + mark j := by simpa using heq
      rcases mark_sidon a b i j heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ring
    · cases hb

def Represents (B : ℕ) (w : Fin 12 → ℝ) (M p n : ℕ) (Q : ℝ) : Prop :=
  ∃ cp cn : ℕ → ℕ,
    (∀ s < numSlots, cp s ≤ M ∧ cn s ≤ M) ∧
    p = radSum B cp numSlots ∧
    n = radSum B cn numSlots ∧
    Q = ∑ s ∈ Finset.range numSlots, ((cp s : ℝ) - (cn s : ℝ)) * monomVal w s

lemma Represents.zero (B : ℕ) (w : Fin 12 → ℝ) : Represents B w 0 0 0 0 := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ _ => ⟨le_rfl, le_rfl⟩, ?_, ?_, ?_⟩
  · rw [radSum_eq_finset_sum]; simp
  · rw [radSum_eq_finset_sum]; simp
  · simp

lemma Represents.add {B : ℕ} {w : Fin 12 → ℝ} {M1 p1 n1 M2 p2 n2 : ℕ} {Q1 Q2 : ℝ}
    (h1 : Represents B w M1 p1 n1 Q1) (h2 : Represents B w M2 p2 n2 Q2) :
    Represents B w (M1 + M2) (p1 + p2) (n1 + n2) (Q1 + Q2) := by
  rcases h1 with ⟨cp1, cn1, hb1, hp1, hn1, hQ1⟩
  rcases h2 with ⟨cp2, cn2, hb2, hp2, hn2, hQ2⟩
  refine ⟨fun s => cp1 s + cp2 s, fun s => cn1 s + cn2 s,
    fun s hs => ⟨Nat.add_le_add (hb1 s hs).1 (hb2 s hs).1, Nat.add_le_add (hb1 s hs).2 (hb2 s hs).2⟩,
    by rw [hp1, hp2, radSum_add], by rw [hn1, hn2, radSum_add], ?_⟩
  rw [hQ1, hQ2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by push_cast; ring

lemma Represents.smul {B : ℕ} {w : Fin 12 → ℝ} (c : ℕ) {M p n : ℕ} {Q : ℝ}
    (h : Represents B w M p n Q) :
    Represents B w (c * M) (c * p) (c * n) ((c : ℝ) * Q) := by
  rcases h with ⟨cp, cn, hb, hp, hn, hQ⟩
  refine ⟨fun s => c * cp s, fun s => c * cn s,
    fun s hs => ⟨Nat.mul_le_mul_left c (hb s hs).1, Nat.mul_le_mul_left c (hb s hs).2⟩,
    ?_, ?_, ?_⟩
  · rw [hp, radSum_eq_finset_sum, radSum_eq_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  · rw [hn, radSum_eq_finset_sum, radSum_eq_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  · rw [hQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by push_cast; ring

lemma Represents.neg {B : ℕ} {w : Fin 12 → ℝ} {M p n : ℕ} {Q : ℝ}
    (h : Represents B w M p n Q) :
    Represents B w M n p (-Q) := by
  rcases h with ⟨cp, cn, hb, hp, hn, hQ⟩
  refine ⟨cn, cp, fun s hs => ⟨(hb s hs).2, (hb s hs).1⟩, hn, hp, ?_⟩
  rw [hQ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma sidon_slot_sum_le (f : Fin 12 → Fin 12 → ℕ) (K : ℕ) (hf : ∀ i j, f i j ≤ K) (s : ℕ) :
    (∑ i : Fin 12, ∑ j : Fin 12, if mark i + mark j = s then f i j else 0) ≤ 2 * K := by
  let P : Finset (Fin 12 × Fin 12) := Finset.univ.filter (fun p => mark p.1 + mark p.2 = s)
  have hrew : (∑ i : Fin 12, ∑ j : Fin 12, if mark i + mark j = s then f i j else 0) =
      ∑ p ∈ P, f p.1 p.2 := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  rw [hrew]
  have hcard : P.card ≤ 2 := by
    by_cases hemp : P = ∅
    · simp [hemp]
    · obtain ⟨⟨i0, j0⟩, h0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have h0eq : mark i0 + mark j0 = s := (Finset.mem_filter.mp h0).2
      have hsub : P ⊆ {(i0, j0), (j0, i0)} := by
        intro ⟨a, b⟩ hab
        have heq : mark a + mark b = mark i0 + mark j0 := (Finset.mem_filter.mp hab).2.trans h0eq.symm
        rcases mark_sidon a b i0 j0 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  calc
    ∑ p ∈ P, f p.1 p.2 ≤ ∑ _p ∈ P, K := Finset.sum_le_sum fun p _ => hf p.1 p.2
    _ = P.card * K := by simp
    _ ≤ 2 * K := Nat.mul_le_mul_right K hcard

set_option maxHeartbeats 800000 in
lemma Represents.prod (B : ℕ) (w : Fin 12 → ℝ) (u v : Vec12) :
    Represents B w (2 * u.maxAbs * v.maxAbs)
      (u.packPos B * v.packPos B + u.packNeg B * v.packNeg B)
      (u.packPos B * v.packNeg B + u.packNeg B * v.packPos B)
      (lin12 u w * lin12 v w) := by
  let cp : ℕ → ℕ := fun s =>
    ∑ i : Fin 12, ∑ j : Fin 12,
      if mark i + mark j = s then posPart (u.get i) * posPart (v.get j) + negPart (u.get i) * negPart (v.get j) else 0
  let cn : ℕ → ℕ := fun s =>
    ∑ i : Fin 12, ∑ j : Fin 12,
      if mark i + mark j = s then posPart (u.get i) * negPart (v.get j) + negPart (u.get i) * posPart (v.get j) else 0
  have hterm_le : ∀ i j : Fin 12,
      posPart (u.get i) * posPart (v.get j) + negPart (u.get i) * negPart (v.get j) ≤ u.maxAbs * v.maxAbs := by
    intro i j
    have hu := u.natAbs_le_maxAbs i
    have hv := v.natAbs_le_maxAbs j
    have h1 : posPart (u.get i) = 0 ∨ negPart (u.get i) = 0 := by dsimp [posPart, negPart]; omega
    rcases h1 with h0 | h0
    · rw [h0, zero_mul, zero_add]
      exact Nat.mul_le_mul ((negPart_le_natAbs _).trans hu) ((negPart_le_natAbs _).trans hv)
    · rw [h0, zero_mul, add_zero]
      exact Nat.mul_le_mul ((posPart_le_natAbs _).trans hu) ((posPart_le_natAbs _).trans hv)
  have hterm_le2 : ∀ i j : Fin 12,
      posPart (u.get i) * negPart (v.get j) + negPart (u.get i) * posPart (v.get j) ≤ u.maxAbs * v.maxAbs := by
    intro i j
    have hu := u.natAbs_le_maxAbs i
    have hv := v.natAbs_le_maxAbs j
    have h1 : posPart (u.get i) = 0 ∨ negPart (u.get i) = 0 := by dsimp [posPart, negPart]; omega
    rcases h1 with h0 | h0
    · rw [h0, zero_mul, zero_add]
      exact Nat.mul_le_mul ((negPart_le_natAbs _).trans hu) ((posPart_le_natAbs _).trans hv)
    · rw [h0, zero_mul, add_zero]
      exact Nat.mul_le_mul ((posPart_le_natAbs _).trans hu) ((negPart_le_natAbs _).trans hv)
  have hsum_pack : ∀ (a b : Fin 12 → ℕ),
      (∑ i : Fin 12, a i * 2 ^ (B * mark i)) * (∑ j : Fin 12, b j * 2 ^ (B * mark j)) =
      ∑ s ∈ Finset.range numSlots, (∑ i : Fin 12, ∑ j : Fin 12, if mark i + mark j = s then a i * b j else 0) * 2 ^ (B * s) := by
    intro a b
    rw [Finset.sum_mul]
    calc
      ∑ i : Fin 12, a i * 2 ^ (B * mark i) * ∑ j : Fin 12, b j * 2 ^ (B * mark j)
          = ∑ i : Fin 12, ∑ j : Fin 12, (a i * b j) * 2 ^ (B * (mark i + mark j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Nat.mul_add, Nat.pow_add]; ring
      _ = ∑ i : Fin 12, ∑ j : Fin 12, ∑ s ∈ Finset.range numSlots,
            (if mark i + mark j = s then a i * b j else 0) * 2 ^ (B * s) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            symm
            rw [Finset.sum_eq_single (mark i + mark j)]
            · simp
            · intro s _ hs; simp [Ne.symm hs]
            · intro hnot; exact (hnot (Finset.mem_range.mpr (mark_add_lt i j))).elim
      _ = ∑ s ∈ Finset.range numSlots,
            (∑ i : Fin 12, ∑ j : Fin 12, if mark i + mark j = s then a i * b j else 0) * 2 ^ (B * s) := by
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
  refine ⟨cp, cn, fun s _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · calc cp s ≤ 2 * (u.maxAbs * v.maxAbs) := sidon_slot_sum_le _ _ hterm_le s
      _ = 2 * u.maxAbs * v.maxAbs := by ring
  · calc cn s ≤ 2 * (u.maxAbs * v.maxAbs) := sidon_slot_sum_le _ _ hterm_le2 s
      _ = 2 * u.maxAbs * v.maxAbs := by ring
  · rw [u.packPos_eq_sum, v.packPos_eq_sum, u.packNeg_eq_sum, v.packNeg_eq_sum,
      hsum_pack, hsum_pack, radSum_eq_finset_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [cp]
    rw [← Nat.add_mul]
    refine congrArg (· * 2 ^ (B * s)) ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  · rw [u.packPos_eq_sum, v.packNeg_eq_sum, u.packNeg_eq_sum, v.packPos_eq_sum,
      hsum_pack, hsum_pack, radSum_eq_finset_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [cn]
    rw [← Nat.add_mul]
    refine congrArg (· * 2 ^ (B * s)) ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  · dsimp [lin12]
    rw [Finset.sum_mul]
    calc
      ∑ i : Fin 12, (u.get i : ℝ) * w i * ∑ j : Fin 12, (v.get j : ℝ) * w j
          = ∑ i : Fin 12, ∑ j : Fin 12, ((u.get i : ℝ) * (v.get j : ℝ)) * (w i * w j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 12, ∑ j : Fin 12, ∑ s ∈ Finset.range numSlots,
            (if mark i + mark j = s then ((u.get i : ℝ) * (v.get j : ℝ)) else 0) * monomVal w s := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            symm
            rw [Finset.sum_eq_single (mark i + mark j)]
            · simp [monomVal_mark_add]
            · intro s _ hs; simp [Ne.symm hs]
            · intro hnot; exact (hnot (Finset.mem_range.mpr (mark_add_lt i j))).elim
      _ = ∑ s ∈ Finset.range numSlots, ((cp s : ℝ) - (cn s : ℝ)) * monomVal w s := by
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hpull : ∀ i : Fin 12,
                (∑ j : Fin 12, (if mark i + mark j = s then ((u.get i : ℝ) * (v.get j : ℝ)) else 0) * monomVal w s) =
                (∑ j : Fin 12, if mark i + mark j = s then ((u.get i : ℝ) * (v.get j : ℝ)) else 0) * monomVal w s :=
              fun i => (Finset.sum_mul ..).symm
            simp_rw [hpull]
            rw [← Finset.sum_mul]
            refine congrArg (· * monomVal w s) ?_
            dsimp [cp, cn]
            push_cast
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · have hu := congrArg (Int.cast (R := ℝ)) (posPart_sub_negPart (u.get i))
              have hv := congrArg (Int.cast (R := ℝ)) (posPart_sub_negPart (v.get j))
              push_cast at hu hv
              rw [← hu, ← hv]; ring
            · simp

lemma list_sum_eq_toFinset_sum {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    simp [List.toFinset_cons, Finset.sum_insert, List.mem_toFinset, hnd.1, ih hnd.2]

lemma edgePack_eq_sum (B mT : ℕ) :
    edgePack B mT =
      ∑ s ∈ Finset.range numSlots,
        (∑ i : Fin 12, ∑ j : Fin 12,
          if mark i + mark j = s ∧ R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then 1 else 0) * 2 ^ (B * s) := by
  have hfold : ∀ (l : List (Fin 12 × Fin 12)) (acc : ℕ),
      l.foldl (fun a e => if maskIn mT e.1 && maskIn mT e.2 then a + (2 <<< (B * (mark e.1 + mark e.2))) else a) acc =
      acc + (l.map (fun e => if maskIn mT e.1 && maskIn mT e.2 then 2 * 2 ^ (B * (mark e.1 + mark e.2)) else 0)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs
      · rw [ih]; simp only [Nat.shiftLeft_eq]; omega
      · rw [ih]; omega
  rw [edgePack, hfold, zero_add]
  have hlist_finset :
      (edges24.map (fun e => if maskIn mT e.1 && maskIn mT e.2 then 2 * 2 ^ (B * (mark e.1 + mark e.2)) else 0)).sum =
      ∑ e ∈ edges24.toFinset, if maskIn mT e.1 && maskIn mT e.2 then 2 * 2 ^ (B * (mark e.1 + mark e.2)) else 0 :=
    list_sum_eq_toFinset_sum edges24 edges24_nodup _
  rw [hlist_finset]
  have htoFinset : edges24.toFinset =
      (Finset.univ : Finset (Fin 12 × Fin 12)).filter (fun e => e.1.val < e.2.val ∧ R12 e.1 e.2) := by
    ext ⟨i, j⟩; simp [mem_edges24]
  rw [htoFinset, Finset.sum_filter, Fintype.sum_prod_type]
  dsimp only
  have hdouble :
      ∑ i : Fin 12, ∑ j : Fin 12,
        (if i.val < j.val ∧ R12 i j then
          if maskIn mT i && maskIn mT j then 2 * 2 ^ (B * (mark i + mark j)) else 0
        else 0) =
      ∑ i : Fin 12, ∑ j : Fin 12,
        if R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then 2 ^ (B * (mark i + mark j)) else 0 := by
    let g : Fin 12 → Fin 12 → ℕ := fun i j =>
      if R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then 2 ^ (B * (mark i + mark j)) else 0
    have hsym : ∀ i j, g i j = g j i := fun i j => by
      dsimp only [g]
      by_cases h1 : R12 i j
      · have h2 := R12_sym i j h1
        by_cases hTi : maskIn mT i = true
        · by_cases hTj : maskIn mT j = true
          · rw [if_pos ⟨h1, hTi, hTj⟩, if_pos ⟨h2, hTj, hTi⟩, Nat.add_comm (mark i) (mark j)]
          · rw [if_neg (fun h => hTj h.2.2), if_neg (fun h => hTj h.2.1)]
        · rw [if_neg (fun h => hTi h.2.1), if_neg (fun h => hTi h.2.2)]
      · have h2 : ¬ R12 j i := fun h => h1 (R12_sym j i h)
        rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1)]
    have hdiag : ∀ i, g i i = 0 := fun i => by simp [g, R12_irrefl i]
    have hlhs :
        (∑ i : Fin 12, ∑ j : Fin 12,
          if i.val < j.val ∧ R12 i j then
            if maskIn mT i && maskIn mT j then 2 * 2 ^ (B * (mark i + mark j)) else 0
          else 0) =
        ∑ i : Fin 12, ∑ j : Fin 12, if i.val < j.val then 2 * g i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [g]; by_cases hlt : i.val < j.val <;> by_cases hR : R12 i j <;>
        cases hTi : maskIn mT i <;> cases hTj : maskIn mT j <;> simp [hlt, hR]
    rw [hlhs]
    symm
    have htri : ∑ i : Fin 12, ∑ j : Fin 12, g i j =
        (∑ i : Fin 12, ∑ j : Fin 12, if i.val < j.val then g i j else 0) +
        (∑ i : Fin 12, ∑ j : Fin 12, if j.val < i.val then g i j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · simp [hlt, Nat.not_lt_of_gt hlt]
      · have hij : i = j := Fin.ext heq; subst hij; simp [hdiag]
      · simp [hgt, Nat.not_lt_of_gt hgt]
    rw [htri]
    have hswap : (∑ i : Fin 12, ∑ j : Fin 12, if j.val < i.val then g i j else 0) =
        ∑ i : Fin 12, ∑ j : Fin 12, if i.val < j.val then g i j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [hdouble]
  symm
  calc
    _ = ∑ s ∈ Finset.range numSlots, ∑ i : Fin 12, ∑ j : Fin 12,
          (if mark i + mark j = s ∧ R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then 1 else 0) * 2 ^ (B * s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
    _ = ∑ i : Fin 12, ∑ j : Fin 12, ∑ s ∈ Finset.range numSlots,
          (if mark i + mark j = s ∧ R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then 1 else 0) * 2 ^ (B * s) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single (mark i + mark j)]
        · split_ifs <;> simp_all
        · intro s _ hs; simp [Ne.symm hs]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (mark_add_lt i j))).elim

lemma Represents.edge (B mT : ℕ) (w : Fin 12 → ℝ) :
    Represents B w 2 (edgePack B mT) 0 (E12Sub mT w) := by
  let cp : ℕ → ℕ := fun s =>
    ∑ i : Fin 12, ∑ j : Fin 12,
      if mark i + mark j = s ∧ R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then 1 else 0
  refine ⟨cp, fun _ => 0, fun s _ => ⟨?_, Nat.zero_le 2⟩, ?_, ?_, ?_⟩
  · have hrew : cp s = ∑ i : Fin 12, ∑ j : Fin 12,
        if mark i + mark j = s then (if R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then 1 else 0) else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all
    rw [hrew]
    exact sidon_slot_sum_le _ 1 (fun i j => by split_ifs <;> omega) s
  · rw [radSum_eq_finset_sum]; exact edgePack_eq_sum B mT
  · rw [radSum_eq_finset_sum]; simp
  · dsimp [E12Sub]
    calc
      ∑ i : Fin 12, ∑ j : Fin 12, (if R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then w i * w j else 0)
          = ∑ i : Fin 12, ∑ j : Fin 12, ∑ s ∈ Finset.range numSlots,
              (if mark i + mark j = s ∧ R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then (1 : ℝ) else 0) * monomVal w s := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            symm
            rw [Finset.sum_eq_single (mark i + mark j)]
            · split_ifs <;> simp_all [monomVal_mark_add]
            · intro s _ hs; simp [Ne.symm hs]
            · intro hnot; exact (hnot (Finset.mem_range.mpr (mark_add_lt i j))).elim
      _ = ∑ s ∈ Finset.range numSlots, ((cp s : ℝ) - ((0 : ℕ) : ℝ)) * monomVal w s := by
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hpull : ∀ i : Fin 12,
                (∑ j : Fin 12, (if mark i + mark j = s ∧ R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then (1 : ℝ) else 0) * monomVal w s) =
                (∑ j : Fin 12, if mark i + mark j = s ∧ R12 i j ∧ maskIn mT i = true ∧ maskIn mT j = true then (1 : ℝ) else 0) * monomVal w s :=
              fun i => (Finset.sum_mul ..).symm
            simp_rw [hpull]
            rw [← Finset.sum_mul]
            congr 1
            dsimp [cp]
            push_cast
            simp only [sub_zero]

lemma Represents.nonneg_of_mask {B M p n : ℕ} {w : Fin 12 → ℝ} {Q : ℝ}
    (hB : 1 ≤ B) (hw0 : ∀ i, 0 ≤ w i) (hrep : Represents B w M p n Q)
    (hM : M < 2 ^ (B - 1))
    (hmask : ((p + guardMask B - n) &&& guardMask B) == guardMask B) :
    0 ≤ Q := by
  rcases hrep with ⟨cp, cn, hbound, rfl, rfl, rfl⟩
  have h2B : 2 ^ B = 2 ^ (B - 1) * 2 := by
    conv_lhs => rw [show B = (B - 1) + 1 by omega, Nat.pow_succ]
  let d : ℕ → ℕ := fun s => cp s + 2 ^ (B - 1) - cn s
  have hd_lt : ∀ s < numSlots, d s < 2 ^ B := fun s hs => by
    have ⟨hp, hn⟩ := hbound s hs
    dsimp [d]; omega
  have hg_lt : ∀ s < numSlots, (2 ^ (B - 1) : ℕ) < 2 ^ B := fun _ _ => by
    have hpos : 0 < 2 ^ (B - 1) := Nat.pow_pos (by decide : 0 < 2)
    omega
  have hsub_eq : radSum B cp numSlots + guardMask B - radSum B cn numSlots = radSum B d numSlots := by
    rw [guardMask, mkGuardMask_eq_radSum, radSum_add]
    symm
    apply Nat.eq_sub_of_add_eq
    rw [radSum_add]
    have heq : ∀ k ≤ numSlots, radSum B (fun s => d s + cn s) k = radSum B (fun s => cp s + 2 ^ (B - 1)) k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [radSum, ih (Nat.le_of_succ_le hk)]
        have ⟨_, hn⟩ := hbound k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
        dsimp [d]
        congr 2; omega
    exact heq numSlots le_rfl
  have hmask_eq : ((radSum B cp numSlots + guardMask B - radSum B cn numSlots) &&& guardMask B) = guardMask B :=
    beq_iff_eq.mp hmask
  rw [hsub_eq] at hmask_eq
  refine Finset.sum_nonneg fun s hs => ?_
  have hs_lt : s < numSlots := Finset.mem_range.mp hs
  have hgt : (guardMask B).testBit (B * s + (B - 1)) = true := by
    rw [guardMask, mkGuardMask_eq_radSum, radSum_testBit_top B hB _ numSlots hg_lt hs_lt]
  have hdt : (radSum B d numSlots).testBit (B * s + (B - 1)) = true := by
    have h1 := congrArg (fun x => x.testBit (B * s + (B - 1))) hmask_eq
    rw [Nat.testBit_and, hgt, Bool.and_true] at h1
    exact h1
  have hd_ge : 2 ^ (B - 1) ≤ d s := (radSum_testBit_top B hB d numSlots hd_lt hs_lt).mp hdt
  have hcn_le_cp : cn s ≤ cp s := by
    have ⟨_, hn⟩ := hbound s hs_lt
    dsimp [d] at hd_ge; omega
  have hdiff_nn : (0 : ℝ) ≤ (cp s : ℝ) - (cn s : ℝ) := by
    have : (cn s : ℝ) ≤ (cp s : ℝ) := by exact_mod_cast hcn_le_cp
    linarith
  exact mul_nonneg hdiff_nn (monomVal_nonneg hw0 s)

/-! ## Section 5: Compact 3-bit-tagged bit-packed certificate decoder, checker, and soundness -/

structure FormEntry where
  vec : Vec12
  pPack : ℕ
  nPack : ℕ
  mAbs : ℕ

def mkForm (B : ℕ) (v : Vec12) : FormEntry :=
  ⟨v, v.packPos B, v.packNeg B, v.maxAbs⟩

def FormsOk (B : ℕ) (w : Fin 12 → ℝ) (forms : List FormEntry) : Prop :=
  ∀ f ∈ forms, f = mkForm B f.vec ∧ 0 ≤ lin12 f.vec w

lemma formsOk_append_snoc (B : ℕ) {w : Fin 12 → ℝ} {forms : List FormEntry}
    (hf : FormsOk B w forms) (v : Vec12) (hv : 0 ≤ lin12 v w) :
    FormsOk B w (forms ++ [mkForm B v]) := by
  intro f hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact hf f h1
  · simp only [List.mem_singleton] at h2
    subst h2; exact ⟨rfl, hv⟩

def appendForms (B : ℕ) (forms : List FormEntry) : List Vec12 → List FormEntry
  | [] => forms
  | v :: vs => appendForms B (forms ++ [mkForm B v]) vs

lemma formsOk_get {B : ℕ} {w : Fin 12 → ℝ} {forms : List FormEntry}
    (hf : FormsOk B w forms) {idx : ℕ} {f : FormEntry} (hget : forms[idx]? = some f) :
    f = mkForm B f.vec ∧ 0 ≤ lin12 f.vec w :=
  hf f (List.mem_of_getElem? hget)

def accumTerms (forms : List FormEntry) : List (ℕ × ℕ) → Vec12 → Option Vec12
  | [], acc => some acc
  | (c, idx) :: rest, acc =>
    match forms[idx]? with
    | some f => accumTerms forms rest (Vec12.addScaled c f.vec acc)
    | none => none

lemma accumTerms_nonneg {B : ℕ} {w : Fin 12 → ℝ} {forms : List FormEntry}
    (hf : FormsOk B w forms) (terms : List (ℕ × ℕ)) (acc out : Vec12)
    (hacc : 0 ≤ lin12 acc w) (heq : accumTerms forms terms acc = some out) :
    0 ≤ lin12 out w := by
  induction terms generalizing acc with
  | nil =>
    simp only [accumTerms, Option.some.injEq] at heq
    subst heq; exact hacc
  | cons hd tl ih =>
    rcases hd with ⟨c, idx⟩
    dsimp [accumTerms] at heq
    cases hget : forms[idx]? with
    | none => rw [hget] at heq; cases heq
    | some f =>
      rw [hget] at heq
      have hfn := (formsOk_get hf hget).2
      apply ih (Vec12.addScaled c f.vec acc) _ heq
      rw [lin12_addScaled]
      exact add_nonneg hacc (mul_nonneg (Nat.cast_nonneg c) hfn)

def checkImp (forms : List FormEntry) (terms : List (ℕ × ℕ)) (den : ℕ) (goal : Vec12) : Bool :=
  if den == 0 then false
  else
    match accumTerms forms terms Vec12.zero with
    | some acc => acc.leScaled den goal
    | none => false

lemma checkImp_sound {B : ℕ} {w : Fin 12 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    {forms : List FormEntry} (hf : FormsOk B w forms)
    (terms : List (ℕ × ℕ)) (den : ℕ) (goal : Vec12)
    (h : checkImp forms terms den goal = true) :
    0 ≤ lin12 goal w := by
  dsimp [checkImp] at h
  by_cases h0 : den = 0
  · simp [h0] at h
  · have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    simp only [beq_iff_eq, h0, ↓reduceIte] at h
    cases hacc : accumTerms forms terms Vec12.zero with
    | none => rw [hacc] at h; cases h
    | some acc =>
      rw [hacc] at h
      have hnn := accumTerms_nonneg hf terms Vec12.zero acc (by rw [lin12_zero]) hacc
      have hle : lin12 acc w ≤ (den : ℝ) * lin12 goal w := by
        dsimp [lin12]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : (acc.get i : ℝ) ≤ (den : ℝ) * (goal.get i : ℝ) := by
          have := acc.leScaled_spec h i
          exact_mod_cast this
        calc (acc.get i : ℝ) * w i ≤ ((den : ℝ) * (goal.get i : ℝ)) * w i :=
              mul_le_mul_of_nonneg_right hi (hw0 i)
          _ = (den : ℝ) * ((goal.get i : ℝ) * w i) := by ring
      nlinarith

lemma formsOk_expAdd (B : ℕ) {w : Fin 12 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin 12, w i) = 1)
    (hind_exp : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) →
      1 ≤ 5 * (∑ i ∈ I, w i) →
      1 + (∑ i ∈ I, w i) < 3 * (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R12 i j), w j))
    {forms : List FormEntry} (hf : FormsOk B w forms)
    (mI den : ℕ) (terms : List (ℕ × ℕ))
    (hInd : isIndepMask mI = true) (himp : checkImp forms terms den (trigVec mI) = true) :
    FormsOk B w (forms ++ [mkForm B (expVec mI)]) := by
  have htrig := checkImp_sound hw0 hf terms den (trigVec mI) himp
  exact formsOk_append_snoc B hf (expVec mI) (expVec_nonneg_of_trig hsum hind_exp mI hInd htrig)

lemma formsOk_expCut_pos (B : ℕ) {w : Fin 12 → ℝ} (hsum : (∑ i : Fin 12, w i) = 1)
    (hind_exp : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) →
      1 ≤ 5 * (∑ i ∈ I, w i) →
      1 + (∑ i ∈ I, w i) < 3 * (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R12 i j), w j))
    {forms : List FormEntry} (hf : FormsOk B w forms)
    (mI : ℕ) (hInd : isIndepMask mI = true) (htrig : 0 ≤ lin12 (trigVec mI) w) :
    FormsOk B w (forms ++ [mkForm B (trigVec mI)] ++ [mkForm B (expVec mI)]) :=
  formsOk_append_snoc B (formsOk_append_snoc B hf (trigVec mI) htrig) (expVec mI)
    (expVec_nonneg_of_trig hsum hind_exp mI hInd htrig)

def checkEmpty (forms : List FormEntry) (witness : List (ℕ × ℕ)) : Bool :=
  match accumTerms forms witness Vec12.zero with
  | some acc => acc.leNegOne
  | none => false

lemma checkEmpty_sound {B : ℕ} {w : Fin 12 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin 12, w i) = 1)
    {forms : List FormEntry} (hf : FormsOk B w forms)
    (witness : List (ℕ × ℕ)) (h : checkEmpty forms witness = true) : False := by
  dsimp [checkEmpty] at h
  cases hacc : accumTerms forms witness Vec12.zero with
  | none => rw [hacc] at h; cases h
  | some acc =>
    rw [hacc] at h
    have hnn := accumTerms_nonneg hf witness Vec12.zero acc (by rw [lin12_zero]) hacc
    have hle : lin12 acc w ≤ -1 := by
      calc lin12 acc w = ∑ i : Fin 12, (acc.get i : ℝ) * w i := rfl
        _ ≤ ∑ i : Fin 12, (-1 : ℝ) * w i := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hw0 i)
            have := acc.leNegOne_spec h i
            exact_mod_cast this
        _ = -(∑ i : Fin 12, w i) := by simp [← Finset.mul_sum]
        _ = -1 := by rw [hsum]
    linarith

structure TestItem where
  wt : ℕ
  mP : ℕ
  tParam : ℕ
  loDen : ℕ
  loTerms : List (ℕ × ℕ)

structure TestGroup where
  mT : ℕ
  impDen : ℕ
  impTerms : List (ℕ × ℕ)
  items : List TestItem

def onesPackSq (B : ℕ) : ℕ :=
  let o := onesVec.packPos B
  o * o

def deltaItemPack (B mT onesSq sP sN sAbs ePack mP tParam : ℕ) : ℕ × ℕ × ℕ :=
  if tParam = 31 then
    let iv := indVec mT
    let iP := iv.packPos B
    (32 * iv.maxAbs * iv.maxAbs + 200, 16 * (iP * iP), 100 * ePack)
  else if 16 ≤ tParam ∧ tParam ≤ 27 then
    let uV := (surpVec mP).neg
    let pn := pnVec mP (tParam - 16)
    let pP := pn.packPos B
    (208 + 200 * uV.maxAbs * pn.maxAbs,
     4 * onesSq + 100 * (uV.packNeg B * pP),
     100 * edgePack B mP + 100 * (uV.packPos B * pP))
  else
    let pv := priceVec mT mP tParam
    let pP := pv.packPos B
    let pN := pv.packNeg B
    (208 + 2 * sAbs * pv.maxAbs, 4 * onesSq + (sP * pP + sN * pN), (sP * pN + sN * pP) + 100 * ePack)

lemma Represents.delta (B mT mP tParam : ℕ) (w : Fin 12 → ℝ) :
    let sv := surpVec mT
    let res := deltaItemPack B mT (onesPackSq B) (sv.packPos B) (sv.packNeg B) sv.maxAbs (edgePack B mT) mP tParam
    Represents B w res.1 res.2.1 res.2.2 (Delta12 mT mP tParam w) := by
  intro sv res
  dsimp only [res, deltaItemPack, Delta12]
  by_cases ht31 : tParam = 31
  · subst ht31
    simp only [↓reduceIte]
    have h1 := (Represents.prod B w (indVec mT) (indVec mT)).smul 16
    simp only [indVec_packNeg, mul_zero, zero_mul, add_zero, zero_add] at h1
    have h2 := ((Represents.edge B mT w).smul 100).neg
    rw [mul_zero] at h2
    have h12 := h1.add h2
    have hM : 16 * (2 * (indVec mT).maxAbs * (indVec mT).maxAbs) + 100 * 2 =
        32 * (indVec mT).maxAbs * (indVec mT).maxAbs + 200 := by ring
    have hQ : ((16 : ℕ) : ℝ) * (lin12 (indVec mT) w * lin12 (indVec mT) w) + -(((100 : ℕ) : ℝ) * E12Sub mT w) =
        16 * (lin12 (indVec mT) w) ^ 2 - 100 * E12Sub mT w := by push_cast; ring
    rw [hM, add_zero, zero_add, hQ] at h12
    exact h12
  · rw [if_neg ht31, if_neg ht31]
    by_cases htext : 16 ≤ tParam ∧ tParam ≤ 27
    · rw [if_pos htext, if_pos htext]
      have h1 := (Represents.prod B w onesVec onesVec).smul 4
      simp only [onesVec_packNeg, onesVec_maxAbs, mul_zero, zero_mul, add_zero, zero_add] at h1
      have hE := ((Represents.edge B mP w).smul 100).neg
      rw [mul_zero] at hE
      have h2 := ((Represents.prod B w (surpVec mP).neg (pnVec mP (tParam - 16))).neg).smul 100
      simp only [pnVec_packNeg, mul_zero, zero_mul, add_zero, zero_add] at h2
      have h12 := (h1.add hE).add h2
      have hM : 4 * (2 * 1 * 1) + 100 * 2 + 100 * (2 * (surpVec mP).neg.maxAbs * (pnVec mP (tParam - 16)).maxAbs) =
          208 + 200 * (surpVec mP).neg.maxAbs * (pnVec mP (tParam - 16)).maxAbs := by ring
      have hP : 4 * (onesVec.packPos B * onesVec.packPos B) + 0 +
          100 * ((surpVec mP).neg.packNeg B * (pnVec mP (tParam - 16)).packPos B) =
          4 * onesPackSq B + 100 * ((surpVec mP).neg.packNeg B * (pnVec mP (tParam - 16)).packPos B) := by
        simp [onesPackSq]
      have hN : 0 + 100 * edgePack B mP +
          100 * ((surpVec mP).neg.packPos B * (pnVec mP (tParam - 16)).packPos B) =
          100 * edgePack B mP + 100 * ((surpVec mP).neg.packPos B * (pnVec mP (tParam - 16)).packPos B) := by
        simp
      have hQ : ((4 : ℕ) : ℝ) * (lin12 onesVec w * lin12 onesVec w) + -(((100 : ℕ) : ℝ) * E12Sub mP w) +
          ((100 : ℕ) : ℝ) * -(lin12 (surpVec mP).neg w * lin12 (pnVec mP (tParam - 16)) w) =
          4 * (∑ i : Fin 12, w i) ^ 2 - 100 * E12Sub mP w - 100 * (lin12 (surpVec mP).neg w * lin12 (pnVec mP (tParam - 16)) w) := by
        rw [lin12_ones]; push_cast; ring
      rw [hM, hP, hN, hQ] at h12
      exact h12
    · rw [if_neg htext, if_neg htext]
      let pv := priceVec mT mP tParam
      have h1 := (Represents.prod B w onesVec onesVec).smul 4
      simp only [onesVec_packNeg, onesVec_maxAbs, mul_zero, zero_mul, add_zero, zero_add] at h1
      have h2 := Represents.prod B w sv pv
      have h3 := ((Represents.edge B mT w).smul 100).neg
      rw [mul_zero] at h3
      have h123 := (h1.add h2).add h3
      have hM : 4 * (2 * 1 * 1) + 2 * sv.maxAbs * pv.maxAbs + 100 * 2 = 208 + 2 * sv.maxAbs * pv.maxAbs := by ring
      have hP : 4 * (onesVec.packPos B * onesVec.packPos B) + (sv.packPos B * pv.packPos B + sv.packNeg B * pv.packNeg B) + 0 =
          4 * onesPackSq B + (sv.packPos B * pv.packPos B + sv.packNeg B * pv.packNeg B) := by
        simp [onesPackSq]
      have hN : 0 + (sv.packPos B * pv.packNeg B + sv.packNeg B * pv.packPos B) + 100 * edgePack B mT =
          (sv.packPos B * pv.packNeg B + sv.packNeg B * pv.packPos B) + 100 * edgePack B mT := by
        simp
      have hQ : ((4 : ℕ) : ℝ) * (lin12 onesVec w * lin12 onesVec w) + lin12 sv w * lin12 pv w + -(((100 : ℕ) : ℝ) * E12Sub mT w) =
          4 * (∑ i : Fin 12, w i) * (∑ i : Fin 12, w i) +
          (∑ i : Fin 12, (surpAt mT i : ℝ) * w i) * (∑ i : Fin 12, (priceAt mT mP tParam i : ℝ) * w i) -
          100 * E12Sub mT w := by
        have hs : lin12 sv w = ∑ i : Fin 12, (surpAt mT i : ℝ) * w i := by
          refine Finset.sum_congr rfl fun i _ => by rw [surpVec_get]
        have hp : lin12 pv w = ∑ i : Fin 12, (priceAt mT mP tParam i : ℝ) * w i := by
          refine Finset.sum_congr rfl fun i _ => by rw [priceVec_get]
        rw [lin12_ones, hs, hp]; push_cast; ring
      rw [hM, hP, hN, hQ] at h123
      exact h123

def testItemLoOk (forms : List FormEntry) (it : TestItem) : Bool :=
  if 16 ≤ it.tParam ∧ it.tParam ≤ 27 then
    isIndepMask it.mP || checkImp forms it.loTerms it.loDen (surpVec (4095 ^^^ it.mP))
  else true

def addGroupItems (B : ℕ) (forms : List FormEntry) (mT onesSq sP sN sAbs ePack : ℕ) :
    List TestItem → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | [], M, p, n => some (M, p, n)
  | it :: rest, M, p, n =>
    if it.wt == 0 || !testValidBasic mT it.mP it.tParam || !testItemLoOk forms it then none
    else
      let (dM, dP, dN) := deltaItemPack B mT onesSq sP sN sAbs ePack it.mP it.tParam
      addGroupItems B forms mT onesSq sP sN sAbs ePack rest (M + it.wt * dM) (p + it.wt * dP) (n + it.wt * dN)

def addTestGroups (B : ℕ) (forms : List FormEntry) (onesSq : ℕ) :
    List TestGroup → ℕ → ℕ → ℕ → Bool → Option (ℕ × ℕ × ℕ × Bool)
  | [], M, p, n, hasAny => some (M, p, n, hasAny)
  | g :: rest, M, p, n, hasAny =>
    if !checkImp forms g.impTerms g.impDen (surpVec g.mT) then none
    else
      let sv := surpVec g.mT
      match addGroupItems B forms g.mT onesSq (sv.packPos B) (sv.packNeg B) sv.maxAbs (edgePack B g.mT) g.items M p n with
      | none => none
      | some (M1, p1, n1) => addTestGroups B forms onesSq rest M1 p1 n1 (hasAny || !g.items.isEmpty)

def subProds (forms : List FormEntry) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | [], M, p, n => some (M, p, n)
  | (w, a, b) :: rest, M, p, n =>
    match forms[a]?, forms[b]? with
    | some fa, some fb =>
      let qP := fa.pPack * fb.pPack + fa.nPack * fb.nPack
      let qN := fa.pPack * fb.nPack + fa.nPack * fb.pPack
      let qM := 2 * fa.mAbs * fb.mAbs
      subProds forms rest (M + w * qM) (p + w * qN) (n + w * qP)
    | _, _ => none

def subSqs (B : ℕ) : List (ℕ × Vec12) → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ)
  | [], M, p, n => (M, p, n)
  | (w, v) :: rest, M, p, n =>
    let vP := v.packPos B
    let vN := v.packNeg B
    let qP := vP * vP + vN * vN
    let qN := vP * vN + vN * vP
    let qM := 2 * v.maxAbs * v.maxAbs
    subSqs B rest (M + w * qM) (p + w * qN) (n + w * qP)


def checkWinGroups (B : ℕ) (forms : List FormEntry) (dT : ℕ)
    (groups : List TestGroup) (prods : List (ℕ × ℕ × ℕ)) (sqs : List (ℕ × Vec12)) : Bool :=
  if dT != 0 then false
  else
  let onesSq := onesPackSq B
  match addTestGroups B forms onesSq groups 0 0 0 false with
  | none => false
  | some (M1, p1, n1, hasAny) =>
    if !hasAny then false
    else
      match subProds forms prods M1 p1 n1 with
      | none => false
      | some (M2, p2, n2) =>
        let (M3, p3, n3) := subSqs B sqs M2 p2 n2
        let gm := guardMask B
        decide (M3 < 2 ^ (B - 1)) && (((p3 + gm - n3) &&& gm) == gm)

/-! ### 3-bit-tagged hex decoder (zero proof burden: soundness only uses decoded AST) -/

def takeBits (k n : ℕ) : ℕ × ℕ := (n &&& ((1 <<< k) - 1), n >>> k)

def takeVar (n : ℕ) : ℕ × ℕ :=
  let tag := n &&& 7
  let n1 := n >>> 3
  if tag == 0 then takeBits 6 n1
  else if tag == 1 then takeBits 12 n1
  else if tag == 2 then takeBits 18 n1
  else if tag == 3 then takeBits 24 n1
  else if tag == 4 then takeBits 30 n1
  else if tag == 5 then takeBits 36 n1
  else if tag == 6 then takeBits 42 n1
  else takeBits 52 n1

def decCutCoeff (c : ℕ) : ℤ :=
  if c == 0 then 0 else if c == 1 then 1 else -1

def decCutVec (n : ℕ) : Vec12 :=
  let (c0, n) := takeBits 2 n; let (c1, n) := takeBits 2 n
  let (c2, n) := takeBits 2 n; let (c3, n) := takeBits 2 n
  let (c4, n) := takeBits 2 n; let (c5, n) := takeBits 2 n
  let (c6, n) := takeBits 2 n; let (c7, n) := takeBits 2 n
  let (c8, n) := takeBits 2 n; let (c9, n) := takeBits 2 n
  let (c10, n) := takeBits 2 n; let (c11, _) := takeBits 2 n
  ⟨decCutCoeff c0, decCutCoeff c1, decCutCoeff c2, decCutCoeff c3,
   decCutCoeff c4, decCutCoeff c5, decCutCoeff c6, decCutCoeff c7,
   decCutCoeff c8, decCutCoeff c9, decCutCoeff c10, decCutCoeff c11⟩

def decZig8 (z : ℕ) : ℤ :=
  if z &&& 1 == 0 then ((z >>> 1 : ℕ) : ℤ) else -(((z >>> 1) + 1 : ℕ) : ℤ)

def decSqVec (n : ℕ) : Vec12 × ℕ :=
  let (c0, n) := takeBits 8 n; let (c1, n) := takeBits 8 n
  let (c2, n) := takeBits 8 n; let (c3, n) := takeBits 8 n
  let (c4, n) := takeBits 8 n; let (c5, n) := takeBits 8 n
  let (c6, n) := takeBits 8 n; let (c7, n) := takeBits 8 n
  let (c8, n) := takeBits 8 n; let (c9, n) := takeBits 8 n
  let (c10, n) := takeBits 8 n; let (c11, n) := takeBits 8 n
  (⟨decZig8 c0, decZig8 c1, decZig8 c2, decZig8 c3,
    decZig8 c4, decZig8 c5, decZig8 c6, decZig8 c7,
    decZig8 c8, decZig8 c9, decZig8 c10, decZig8 c11⟩, n)

def decPairs : ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | 0, n => ([], n)
  | k + 1, n =>
    let (c, n) := takeVar n
    let (idx, n) := takeBits 8 n
    let (rest, n) := decPairs k n
    ((c, idx) :: rest, n)

def decItems : ℕ → ℕ → List TestItem × ℕ
  | 0, n => ([], n)
  | k + 1, n =>
    let (w, n) := takeVar n
    let (mP, n) := takeBits 12 n
    let (tP, n) := takeBits 5 n
    if 16 ≤ tP ∧ tP ≤ 27 ∧ !isIndepMask mP then
      let (loDen, n) := takeVar n
      let (nLo, n) := takeBits 6 n
      let (loTerms, n) := decPairs nLo n
      let (rest, n) := decItems k n
      (⟨w, mP, tP, loDen, loTerms⟩ :: rest, n)
    else
      let (rest, n) := decItems k n
      (⟨w, mP, tP, 1, []⟩ :: rest, n)

def decGroups : ℕ → ℕ → List TestGroup × ℕ
  | 0, n => ([], n)
  | k + 1, n =>
    let (mT, n) := takeBits 12 n
    let (den, n) := takeVar n
    let (nImp, n) := takeBits 6 n
    let (impTerms, n) := decPairs nImp n
    let (nIt, n) := takeBits 6 n
    let (items, n) := decItems nIt n
    let (rest, n) := decGroups k n
    (⟨mT, den, impTerms, items⟩ :: rest, n)

def decProds : ℕ → ℕ → List (ℕ × ℕ × ℕ) × ℕ
  | 0, n => ([], n)
  | k + 1, n =>
    let (w, n) := takeVar n
    let (a, n) := takeBits 8 n
    let (b, n) := takeBits 8 n
    let (rest, n) := decProds k n
    ((w, a, b) :: rest, n)

def decSqs : ℕ → ℕ → List (ℕ × Vec12) × ℕ
  | 0, n => ([], n)
  | k + 1, n =>
    let (w, n) := takeVar n
    let (v, n) := decSqVec n
    let (rest, n) := decSqs k n
    ((w, v) :: rest, n)

def decEmpty (bits : ℕ) : List (ℕ × ℕ) :=
  let (k, n) := takeBits 6 bits
  (decPairs k n).1

def decImp (bits : ℕ) : ℕ × List (ℕ × ℕ) :=
  let (den, n) := takeVar bits
  let (k, n) := takeBits 6 n
  (den, (decPairs k n).1)

def decWin (bits : ℕ) : ℕ × List TestGroup × List (ℕ × ℕ × ℕ) × List (ℕ × Vec12) :=
  let (dT, n) := takeVar bits
  let (nG, n) := takeBits 6 n
  let (groups, n) := decGroups nG n
  let (nP, n) := takeBits 7 n
  let (prods, n) := decProds nP n
  let (nS, n) := takeBits 7 n
  let (sqs, _) := decSqs nS n
  (dT, groups, prods, sqs)

inductive PN where
  | e (bits : ℕ)
  | w (bits : ℕ)
  | c (vecBits : ℕ) (pos neg : PN)
  | ec (mI : ℕ) (pos neg : PN)
  | ea (mI : ℕ) (impBits : ℕ) (child : PN)

def checkPN (B : ℕ) (forms : List FormEntry) : PN → Bool
  | PN.e bits => checkEmpty forms (decEmpty bits)
  | PN.w bits =>
    let (dT, groups, prods, sqs) := decWin bits
    checkWinGroups B forms dT groups prods sqs
  | PN.c vb pos neg =>
    let v := decCutVec vb
    checkPN B (forms ++ [mkForm B v]) pos && checkPN B (forms ++ [mkForm B v.neg]) neg
  | PN.ec mI pos neg =>
    isIndepMask mI &&
    checkPN B (forms ++ [mkForm B (trigVec mI)] ++ [mkForm B (expVec mI)]) pos &&
    checkPN B (forms ++ [mkForm B (trigVec mI).neg]) neg
  | PN.ea mI impBits child =>
    let dec := decImp impBits
    isIndepMask mI && checkImp forms dec.2 dec.1 (trigVec mI) &&
    checkPN B (forms ++ [mkForm B (expVec mI)]) child

lemma addGroupItems_sound {B mT : ℕ} {w : Fin 12 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin 12, w i) = 1)
    (hno : ¬ Goal12 w)
    (hind_cap : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) → 5 * (∑ i ∈ I, w i) < 2)
    {forms : List FormEntry} (hf : FormsOk B w forms)
    (hsurp : 0 ≤ ∑ i : Fin 12, (surpAt mT i : ℝ) * w i)
    (items : List TestItem) (M p n M' p' n' : ℕ) (Q : ℝ)
    (hrep : Represents B w M p n Q)
    (heq : addGroupItems B forms mT (onesPackSq B) ((surpVec mT).packPos B) ((surpVec mT).packNeg B) (surpVec mT).maxAbs (edgePack B mT) items M p n = some (M', p', n')) :
    ∃ Q' : ℝ, Represents B w M' p' n' Q' ∧ Q' ≤ Q ∧ (items ≠ [] → Q' < Q) := by
  induction items generalizing M p n Q with
  | nil =>
    simp only [addGroupItems, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨Q, hrep, le_rfl, fun h => (h rfl).elim⟩
  | cons it tl ih =>
    dsimp [addGroupItems] at heq
    split at heq
    · cases heq
    · rename_i hcond
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or, Bool.not_eq_false] at hcond
      rcases hcond with ⟨⟨hw_ne, hValid⟩, hLoOk⟩
      have hwP_le : 16 ≤ it.tParam ∧ it.tParam ≤ 27 → 2 * (∑ i : Fin 12, if maskIn it.mP i then w i else 0) ≤ 1 := by
        intro htext
        dsimp [testItemLoOk] at hLoOk
        rw [if_pos htext] at hLoOk
        rcases Bool.or_eq_true_iff.mp hLoOk with hPind | hImpLo
        · let I : Finset (Fin 12) := Finset.univ.filter (fun i => maskIn it.mP i = true)
          have hI : ∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j := fun i hi j hj =>
            isIndepMask_spec hPind (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
          have hcap := hind_cap I hI
          have hEq : (∑ i : Fin 12, if maskIn it.mP i then w i else 0) = ∑ i ∈ I, w i := by
            dsimp [I]; rw [Finset.sum_filter]
          linarith
        · have hnn := checkImp_sound hw0 hf it.loTerms it.loDen (surpVec (4095 ^^^ it.mP)) hImpLo
          have hEq : lin12 (surpVec (4095 ^^^ it.mP)) w = 1 - 2 * (∑ i : Fin 12, if maskIn it.mP i then w i else 0) := by
            have h1 : ∀ i : Fin 12, ((surpVec (4095 ^^^ it.mP)).get i : ℝ) * w i =
                w i - 2 * (if maskIn it.mP i then w i else 0) := by
              intro i; rw [surpVec_get]; dsimp [surpAt]; rw [testBit_4095_xor]; cases maskIn it.mP i <;> simp <;> ring
            dsimp [lin12]; simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
          linarith
      have hdelta_neg : Delta12 mT it.mP it.tParam w < 0 := by
        by_contra hge; push_neg at hge
        exact hno (goal12_of_delta_nonneg hw0 hsum mT it.mP it.tParam hValid hwP_le hsurp hge)
      have hw_pos : (0 : ℝ) < (it.wt : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hw_ne)
      have hstep := hrep.add ((Represents.delta B mT it.mP it.tParam w).smul it.wt)
      obtain ⟨Q', hQ'rep, hQ'le, _⟩ := ih _ _ _ _ hstep heq
      have hstrict : Q + (it.wt : ℝ) * Delta12 mT it.mP it.tParam w < Q := by nlinarith
      exact ⟨Q', hQ'rep, by linarith, fun _ => by linarith⟩

lemma addTestGroups_sound {B : ℕ} {w : Fin 12 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin 12, w i) = 1)
    (hno : ¬ Goal12 w)
    (hind_cap : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) → 5 * (∑ i ∈ I, w i) < 2)
    {forms : List FormEntry} (hf : FormsOk B w forms)
    (groups : List TestGroup) (M p n M' p' n' : ℕ) (hasAny hasAny' : Bool) (Q : ℝ)
    (hrep : Represents B w M p n Q)
    (heq : addTestGroups B forms (onesPackSq B) groups M p n hasAny = some (M', p', n', hasAny')) :
    ∃ Q' : ℝ, Represents B w M' p' n' Q' ∧ Q' ≤ Q ∧ (hasAny = false → hasAny' = true → Q' < Q) := by
  induction groups generalizing M p n hasAny Q with
  | nil =>
    simp only [addTestGroups, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Q, hrep, le_rfl, fun h1 h2 => by rw [h1] at h2; cases h2⟩
  | cons g rest ih =>
    dsimp [addTestGroups] at heq
    split at heq
    · cases heq
    · rename_i himp_not
      have himp : checkImp forms g.impTerms g.impDen (surpVec g.mT) = true := by
        cases hc : checkImp forms g.impTerms g.impDen (surpVec g.mT) <;> simp_all
      have hsurp : 0 ≤ ∑ i : Fin 12, (surpAt g.mT i : ℝ) * w i := by
        simpa [lin12, surpVec_get] using checkImp_sound hw0 hf g.impTerms g.impDen (surpVec g.mT) himp
      cases hgi : addGroupItems B forms g.mT (onesPackSq B) ((surpVec g.mT).packPos B) ((surpVec g.mT).packNeg B) (surpVec g.mT).maxAbs (edgePack B g.mT) g.items M p n with
      | none => rw [hgi] at heq; cases heq
      | some t1 =>
        rw [hgi] at heq
        rcases t1 with ⟨M1, p1, n1⟩
        obtain ⟨Q1, hQ1rep, hQ1le, hQ1lt⟩ := addGroupItems_sound hw0 hsum hno hind_cap hf hsurp g.items M p n M1 p1 n1 Q hrep hgi
        obtain ⟨Q', hQ'rep, hQ'le, hQ'lt⟩ := ih M1 p1 n1 (hasAny || !g.items.isEmpty) Q1 hQ1rep heq
        refine ⟨Q', hQ'rep, hQ'le.trans hQ1le, fun hf0 ht1 => ?_⟩
        cases hne : g.items.isEmpty
        · have hne' : g.items ≠ [] := by intro h; rw [h] at hne; cases hne
          exact lt_of_le_of_lt hQ'le (hQ1lt hne')
        · have hhas' : (hasAny || !g.items.isEmpty) = false := by simp [hf0, hne]
          exact lt_of_lt_of_le (hQ'lt hhas' ht1) hQ1le

lemma subProds_sound {B : ℕ} {w : Fin 12 → ℝ} {forms : List FormEntry} (hf : FormsOk B w forms)
    (prods : List (ℕ × ℕ × ℕ)) (M p n M' p' n' : ℕ) (Q : ℝ)
    (hrep : Represents B w M p n Q)
    (heq : subProds forms prods M p n = some (M', p', n')) :
    ∃ Q' : ℝ, Represents B w M' p' n' Q' ∧ Q' ≤ Q := by
  induction prods generalizing M p n Q with
  | nil =>
    simp only [subProds, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨Q, hrep, le_rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b⟩
    dsimp [subProds] at heq
    cases ha : forms[a]? with
    | none => rw [ha] at heq; cases heq
    | some fa =>
      rw [ha] at heq
      cases hb : forms[b]? with
      | none => rw [hb] at heq; cases heq
      | some fb =>
        rw [hb] at heq
        have ⟨hfa_eq, hfa_nn⟩ := formsOk_get hf ha
        have ⟨hfb_eq, hfb_nn⟩ := formsOk_get hf hb
        have hpr := ((Represents.prod B w fa.vec fb.vec).neg).smul c
        have hfa_p : fa.pPack = fa.vec.packPos B := by rw [hfa_eq]; rfl
        have hfa_n : fa.nPack = fa.vec.packNeg B := by rw [hfa_eq]; rfl
        have hfa_m : fa.mAbs = fa.vec.maxAbs := by rw [hfa_eq]; rfl
        have hfb_p : fb.pPack = fb.vec.packPos B := by rw [hfb_eq]; rfl
        have hfb_n : fb.nPack = fb.vec.packNeg B := by rw [hfb_eq]; rfl
        have hfb_m : fb.mAbs = fb.vec.maxAbs := by rw [hfb_eq]; rfl
        rw [← hfa_p, ← hfa_n, ← hfa_m, ← hfb_p, ← hfb_n, ← hfb_m] at hpr
        have hstep := hrep.add hpr
        obtain ⟨Q', hQ'rep, hQ'le⟩ := ih _ _ _ _ hstep heq
        have hnonpos : (c : ℝ) * -(lin12 fa.vec w * lin12 fb.vec w) ≤ 0 := by
          have : 0 ≤ (c : ℝ) * (lin12 fa.vec w * lin12 fb.vec w) :=
            mul_nonneg (Nat.cast_nonneg c) (mul_nonneg hfa_nn hfb_nn)
          linarith
        exact ⟨Q', hQ'rep, by linarith⟩

lemma subSqs_sound {B : ℕ} {w : Fin 12 → ℝ}
    (sqs : List (ℕ × Vec12)) (M p n : ℕ) (Q : ℝ)
    (hrep : Represents B w M p n Q) :
    let res := subSqs B sqs M p n
    ∃ Q' : ℝ, Represents B w res.1 res.2.1 res.2.2 Q' ∧ Q' ≤ Q := by
  induction sqs generalizing M p n Q with
  | nil => exact ⟨Q, hrep, le_rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    dsimp [subSqs]
    have hsq := ((Represents.prod B w v v).neg).smul c
    have hstep := hrep.add hsq
    obtain ⟨Q', hQ'rep, hQ'le⟩ := ih _ _ _ _ hstep
    have hnonpos : (c : ℝ) * -(lin12 v w * lin12 v w) ≤ 0 := by
      have : 0 ≤ (c : ℝ) * (lin12 v w * lin12 v w) :=
        mul_nonneg (Nat.cast_nonneg c) (mul_self_nonneg _)
      linarith
    exact ⟨Q', hQ'rep, by linarith⟩

lemma checkWinGroups_sound (B : ℕ) (hB : 1 ≤ B) {w : Fin 12 → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin 12, w i) = 1) (hno : ¬ Goal12 w)
    (hind_cap : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) → 5 * (∑ i ∈ I, w i) < 2)
    (forms : List FormEntry) (hf : FormsOk B w forms)
    (dT : ℕ) (groups : List TestGroup) (prods : List (ℕ × ℕ × ℕ)) (sqs : List (ℕ × Vec12))
    (h : checkWinGroups B forms dT groups prods sqs = true) : False := by
  dsimp [checkWinGroups] at h
  by_cases hdT : dT = 0
  · subst hdT
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    have h0 := Represents.zero B w
    have hQ0_le : (0 : ℝ) ≤ 0 := le_rfl
    cases h1 : addTestGroups B forms (onesPackSq B) groups 0 0 0 false with
    | none => rw [h1] at h; cases h
    | some t1 =>
      rw [h1] at h
      rcases t1 with ⟨M1, p1, n1, hasAny⟩
      cases hasAny with
      | false => simp at h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨Q1, hQ1rep, _, hQ1lt⟩ := addTestGroups_sound hw0 hsum hno hind_cap hf groups _ _ _ _ _ _ _ _ _ h0 h1
        have hQ1_neg : Q1 < 0 := lt_of_lt_of_le (hQ1lt rfl rfl) hQ0_le
        cases h2 : subProds forms prods M1 p1 n1 with
        | none => rw [h2] at h; cases h
        | some t2 =>
          rw [h2] at h
          rcases t2 with ⟨M2, p2, n2⟩
          obtain ⟨Q2, hQ2rep, hQ2le⟩ := subProds_sound hf prods M1 p1 n1 M2 p2 n2 Q1 hQ1rep h2
          obtain ⟨Q3, hQ3rep, hQ3le⟩ := subSqs_sound sqs M2 p2 n2 Q2 hQ2rep
          dsimp only at hQ3rep h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          have hQ3_nn := Represents.nonneg_of_mask hB hw0 hQ3rep h.1 h.2
          linarith
  · have hne : (dT != 0) = true := bne_iff_ne.mpr hdT
    rw [hne] at h; simp at h

lemma checkPN_sound (B : ℕ) (hB : 1 ≤ B) {w : Fin 12 → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin 12, w i) = 1) (hno : ¬ Goal12 w)
    (hind_cap : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) → 5 * (∑ i ∈ I, w i) < 2)
    (hind_exp : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) →
      1 ≤ 5 * (∑ i ∈ I, w i) →
      1 + (∑ i ∈ I, w i) < 3 * (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R12 i j), w j))
    (forms : List FormEntry) (hf : FormsOk B w forms) (node : PN)
    (h : checkPN B forms node = true) : False := by
  induction node generalizing forms with
  | e bits => exact checkEmpty_sound hw0 hsum hf (decEmpty bits) h
  | w bits =>
    dsimp [checkPN] at h
    exact checkWinGroups_sound B hB hw0 hsum hno hind_cap forms hf _ _ _ _ h
  | c vb pos neg ihp ihn =>
    simp only [checkPN, Bool.and_eq_true] at h
    rcases le_total 0 (lin12 (decCutVec vb) w) with hv | hv
    · exact ihp _ (formsOk_append_snoc B hf _ hv) h.1
    · exact ihn _ (formsOk_append_snoc B hf _ (by rw [lin12_neg]; linarith)) h.2
  | ec mI pos neg ihp ihn =>
    simp only [checkPN, Bool.and_eq_true] at h
    rcases le_total 0 (lin12 (trigVec mI) w) with hv | hv
    · exact ihp _ (formsOk_expCut_pos B hsum hind_exp hf mI h.1.1 hv) h.1.2
    · exact ihn _ (formsOk_append_snoc B hf _ (by rw [lin12_neg]; linarith)) h.2
  | ea mI impBits child ih =>
    dsimp [checkPN] at h
    simp only [Bool.and_eq_true] at h
    exact ih _ (formsOk_expAdd B hw0 hsum hind_exp hf mI (decImp impBits).1 (decImp impBits).2 h.1.1 h.1.2) h.2

/-! ## Section 6: Base 70 linear forms (including 26 maximal C_5-blowup caps) and certificate chunks -/

def unitVec (k : Fin 12) : Vec12 :=
  ⟨if k.val = 0 then 1 else 0, if k.val = 1 then 1 else 0, if k.val = 2 then 1 else 0,
   if k.val = 3 then 1 else 0, if k.val = 4 then 1 else 0, if k.val = 5 then 1 else 0,
   if k.val = 6 then 1 else 0, if k.val = 7 then 1 else 0, if k.val = 8 then 1 else 0,
   if k.val = 9 then 1 else 0, if k.val = 10 then 1 else 0, if k.val = 11 then 1 else 0⟩

def capVec (k : Fin 12) : Vec12 :=
  ⟨if k.val = 0 then -4 else 1, if k.val = 1 then -4 else 1, if k.val = 2 then -4 else 1,
   if k.val = 3 then -4 else 1, if k.val = 4 then -4 else 1, if k.val = 5 then -4 else 1,
   if k.val = 6 then -4 else 1, if k.val = 7 then -4 else 1, if k.val = 8 then -4 else 1,
   if k.val = 9 then -4 else 1, if k.val = 10 then -4 else 1, if k.val = 11 then -4 else 1⟩

def indepCapVec (mI : ℕ) : Vec12 :=
  ⟨if maskIn mI 0 then -3 else 2, if maskIn mI 1 then -3 else 2, if maskIn mI 2 then -3 else 2,
   if maskIn mI 3 then -3 else 2, if maskIn mI 4 then -3 else 2, if maskIn mI 5 then -3 else 2,
   if maskIn mI 6 then -3 else 2, if maskIn mI 7 then -3 else 2, if maskIn mI 8 then -3 else 2,
   if maskIn mI 9 then -3 else 2, if maskIn mI 10 then -3 else 2, if maskIn mI 11 then -3 else 2⟩

def orientVec : Vec12 := ⟨0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 0⟩

def c5CapVec (C : Fin 12 → Option (Fin 5)) : Vec12 :=
  ⟨if (C 0).isSome then -1 else 39, if (C 1).isSome then -1 else 39, if (C 2).isSome then -1 else 39,
   if (C 3).isSome then -1 else 39, if (C 4).isSome then -1 else 39, if (C 5).isSome then -1 else 39,
   if (C 6).isSome then -1 else 39, if (C 7).isSome then -1 else 39, if (C 8).isSome then -1 else 39,
   if (C 9).isSome then -1 else 39, if (C 10).isSome then -1 else 39, if (C 11).isSome then -1 else 39⟩

def maxIndepMasks19 : List ℕ := [31, 43, 85, 163, 325, 417, 449, 538, 554, 674, 1052, 1108, 1348, 1560, 2464, 2496, 2720, 3392, 3584]

lemma maxIndepMasks19_indep : ∀ m ∈ maxIndepMasks19, isIndepMask m = true := by decide +kernel

def maxC5BlowupMaps26 : List (Fin 12 → Option (Fin 5)) := [
  ![none, none, some 0, none, some 2, some 1, some 0, none, some 3, some 4, none, none],
  ![none, some 0, none, some 0, some 3, some 2, some 1, none, some 4, some 0, none, none],
  ![none, some 0, none, some 2, none, some 0, some 1, some 3, none, none, some 4, none],
  ![none, none, some 0, some 3, some 0, some 1, some 2, some 4, none, none, some 0, none],
  ![some 0, some 3, none, none, none, some 3, some 2, none, none, some 1, some 4, none],
  ![some 0, none, some 2, none, none, some 3, some 2, none, none, some 1, some 4, none],
  ![none, some 0, some 3, some 0, some 3, some 2, some 1, none, none, none, none, some 4],
  ![none, none, some 0, some 3, some 0, some 1, some 2, some 4, none, none, none, some 4],
  ![none, some 0, none, some 0, some 3, some 2, some 1, none, some 4, none, none, some 4],
  ![none, none, none, some 0, some 3, some 2, some 1, some 4, some 4, none, none, some 4],
  ![none, some 0, some 3, some 0, none, some 2, some 1, none, none, some 2, none, some 4],
  ![none, none, some 0, some 3, none, some 1, some 2, some 4, none, some 1, none, some 4],
  ![some 0, some 3, some 0, some 3, some 3, none, none, none, some 2, some 1, none, some 4],
  ![some 0, some 3, some 0, some 3, none, none, some 2, none, some 2, some 1, none, some 4],
  ![none, none, some 0, some 2, some 2, none, none, some 1, some 3, some 4, none, some 1],
  ![none, none, some 0, none, some 2, some 1, none, some 1, some 3, some 4, none, some 1],
  ![none, none, some 0, some 2, none, none, some 3, some 1, some 3, some 4, none, some 1],
  ![none, some 0, some 3, none, some 3, some 2, some 1, none, none, none, some 1, some 4],
  ![some 0, some 0, some 3, some 3, some 3, none, none, some 2, none, none, some 1, some 4],
  ![some 0, some 0, some 3, none, some 3, some 2, none, some 2, none, none, some 1, some 4],
  ![none, some 0, none, none, some 3, some 2, some 1, none, some 4, none, some 1, some 4],
  ![none, some 0, none, some 2, some 2, none, none, some 3, some 1, none, some 4, some 1],
  ![none, some 0, none, none, some 2, some 3, none, some 3, some 1, none, some 4, some 1],
  ![none, some 0, none, some 2, none, none, some 1, some 3, some 1, none, some 4, some 1],
  ![some 0, none, some 2, none, none, some 3, none, some 3, none, some 1, some 4, some 1],
  ![some 0, some 3, none, none, none, none, some 2, none, some 2, some 1, some 4, some 4]
]

def checkC5Map (C : Fin 12 → Option (Fin 5)) : Bool :=
  (List.finRange 12).all fun i =>
    (List.finRange 12).all fun j =>
      match C i, C j with
      | some a, some b =>
        (((A12[i.val]?).getD 0).testBit j.val) == ((a.val + 1) % 5 == b.val || (b.val + 1) % 5 == a.val)
      | _, _ => true

lemma maxC5BlowupMaps26_valid : maxC5BlowupMaps26.all checkC5Map = true := by decide +kernel

lemma checkC5Map_spec {C : Fin 12 → Option (Fin 5)} (h : checkC5Map C = true)
    (i j : Fin 12) (a b : Fin 5) (hi : C i = some a) (hj : C j = some b) :
    R12 i j ↔ SparseCore40.near a b := by
  simp only [checkC5Map, List.all_eq_true] at h
  have h1 := h i (List.mem_finRange i) j (List.mem_finRange j)
  rw [hi, hj] at h1
  dsimp [R12, SparseCore40.near]
  rw [beq_iff_eq] at h1
  rw [h1]

def baseVecs : List Vec12 :=
  (List.finRange 12).map unitVec ++
  (List.finRange 12).map capVec ++
  maxIndepMasks19.map indepCapVec ++
  [orientVec] ++
  maxC5BlowupMaps26.map c5CapVec

def baseForms (B : ℕ) : List FormEntry := baseVecs.map (mkForm B)

set_option maxHeartbeats 800000 in
lemma baseForms_ok (B : ℕ) {w : Fin 12 → ℝ}
    (hw : ∀ i : Fin 12, 0 ≤ w i ∧ 5 * w i < 1)
    (hsum : (∑ i : Fin 12, w i) = 1) (hno : ¬ Goal12 w)
    (hind_cap : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) → 5 * (∑ i ∈ I, w i) < 2)
    (horient : 0 ≤ lin12 orientVec w) :
    FormsOk B w (baseForms B) := by
  intro f hf
  simp only [baseForms, List.mem_map] at hf
  rcases hf with ⟨v, hv, rfl⟩
  refine ⟨rfl, ?_⟩
  dsimp only [mkForm]
  simp only [baseVecs, List.mem_append, List.mem_map, List.mem_singleton] at hv
  rcases hv with ((((⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | ⟨mI, hmI, rfl⟩) | rfl) | ⟨C, hC, rfl⟩)
  · have hlin : lin12 (unitVec k) w = w k := by
      dsimp [lin12]; fin_cases k <;> simp [unitVec, Vec12.get, Fin.sum_univ_succ]
    rw [hlin]; exact (hw k).1
  · have hlin : lin12 (capVec k) w = (∑ i : Fin 12, w i) - 5 * w k := by
      dsimp [lin12]; fin_cases k <;> simp [capVec, Vec12.get, Fin.sum_univ_succ] <;> ring
    rw [hlin, hsum]; linarith [(hw k).2]
  · let I : Finset (Fin 12) := Finset.univ.filter (fun i => maskIn mI i = true)
    have hI : ∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j := fun i hi j hj =>
      isIndepMask_spec (maxIndepMasks19_indep mI hmI) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hcap := hind_cap I hI
    have hlin : lin12 (indepCapVec mI) w = 2 * (∑ i : Fin 12, w i) - 5 * (∑ i ∈ I, w i) := by
      have h1 : ∀ i : Fin 12, ((indepCapVec mI).get i : ℝ) * w i =
          2 * w i - 5 * (if maskIn mI i = true then w i else 0) := by
        intro i
        have hget : (indepCapVec mI).get i = if maskIn mI i = true then -3 else 2 := by
          fin_cases i <;> rfl
        rw [hget]
        by_cases hmi : maskIn mI i = true <;> simp [hmi] <;> ring
      dsimp [lin12]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2; dsimp [I]; rw [Finset.sum_filter]
    rw [hlin, hsum]; linarith
  · exact horient
  · have hvalid : checkC5Map C = true := (List.all_eq_true.mp maxC5BlowupMaps26_valid) C hC
    have hcap := blowup_c5_cap w (fun i => (hw i).1) hsum hno C (checkC5Map_spec hvalid)
    have hlin : lin12 (c5CapVec C) w = 39 * (∑ i : Fin 12, w i) - 40 * (∑ i : Fin 12, if (C i).isSome then w i else 0) := by
      have h1 : ∀ i : Fin 12, ((c5CapVec C).get i : ℝ) * w i =
          39 * w i - 40 * (if (C i).isSome then w i else 0) := by
        intro i
        have hget : (c5CapVec C).get i = if (C i).isSome then -1 else 39 := by
          fin_cases i <;> rfl
        rw [hget]
        by_cases hci : (C i).isSome = true <;> simp [hci] <;> ring
      dsimp [lin12]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlin, hsum]; linarith

def certChunk_0 : PN :=
(PN.c 0x96aa55 (PN.c 0xa6a566 (PN.w 0x160a3e30143412083224122dcba40c784c80445064205c706414c18828b8b8703840400880183105c810b0b0b0d1309111420081a140487d028b0405868f8a880a090904a2510d0e0507010d1f18011e100047e20e3a16121c120004200e40380af4211051f180718090407180918e01204121a30342418163e1616180c61a011404051b1f17101c14120512721a0e3e340a3406000e1c16319e845908f03a368941c14c6299282655049249421b04524a4a93a2b196225525148f68c91c95dc5e49248148422a1f18db5248f354289245851b048e3921b4a490426344f68e52cbcaa2503d3165148d27db291c0c606b019583885c18329189bf55158c04a1a8b472a348e9118f1fcbe928ac23115d95919266e8ac6894e3494080a79cacac204c57b1958de5f26928a81b805d900f0a4ac924ac452a2da494ffb7e9207993e14890a881a1b240a283ec8824804020855550e0c1c90520100821754e03e5e241490402080df49150531051c1008208ecc0562df823851df693815b8810d1c100820aed00ab0ac6c03e3ac02092410082017d285092282508100806820301018a11238082852086a21422a4a128000774222582010411d258620848296080411c7c9618579208d8201087ae1200) (PN.c 0x99999a (PN.w 0x28f84868801820189038e0c0aa11d1f09050a09060606121a202c06081009818984800906830e895104001f1a111409070014010e148206141c1a203632401a001c060a644048080c2c4c7c1060104026502810120a1a103e082c06140a0c040c80283074643400308004442dc83078384100405008d86808711c91d1f001106110e01160a1e1a17722e1e2a121a122e343030403c2f44488004284c205c1804083c543a88c241c0421512818973c92cacd4a34943c0c68a472a0ce0912838a00c8946a124a495d355691ca67f8a381278508ac0c7a9443e2cc9c528ac37014946608649069e3ca48f040288e47cc0883e09247861928a5150eb0a8ac683e6b45235c9e4ac1c86d3492481ed1249291ed212314f3212b029c359148c0827288c71030928c2f314904975f1158c22b4690298602b48238080421d74a6180b820a60201047ae31110400a60a1285092282908120407c2030201c50dda8e0804110dc46df20a58201046e2a506124504a0824080c06051459451848a00001fc8498080410aa8961840023c080421c7cc40c3c0294080410c1ea1c108820a40201042ea9c154694d807e39884920804100be80a348a20a382010415d9c07c4d882920804101bec920200298784a14238a09420482023080c040714599a15105f4a05149008490080410aaa96080411023a2362902b14a212382010411d9c00) (PN.c 0xaaa555 (PN.w 0x321816102604143222402003000c000d1401001a1f0d010d0e1152261a2e042c40280a262e1a38d007090811090714080c1f040430080106878086859003050c02049101030b0f0720070c090509000b723e101a180a220e0028243c03180e7a4613052830526949a581ea510815062460fe5251452ca69a92e91b1a1fb262480a84bc698076424030207c119125f94d402f2230301e72a3e230832904a31a5207de08948e34114d4422423e3495249090e70a11596c14a450882926060a4e0805548f0ca9391e1a5dd292867d04706d8708e0e05d14a16047451511a8014937435248343b04a494d34a2949809484de4918f9a293218103294882d0488611a0a4a20b41201905505118c41115a900804110aaa0b320a6020104555a3820104437103b08296080411b8ac0a338029a08041017ec1c1280290080410baac282083020d50125020104347a682010457f01a008c0201087f05407eb60b00ac2012682010401fb04841a4828e080410676c22a24029a284a1412840782036101a080c0407287975807ead082920804100bec00ff40294080410c1e9808041105540eb3f0001ac2505554b21a40201042aab0034100a58201046e69406cf78a5820104408ea71f00030421a382010411d9c00) (PN.ec 129 (PN.ec 3072 (PN.c 0xa66665 (PN.w 0x1d38143dfc3c1da8016034a410e2498898222eadb2970d400e141b8eaa68ecb0e47d8c9c5200855020b24b654da8a6cd20ee68081004860a11ea519c969656d4c2160000821fc976c4141ebb0010f82a9e0c28260c0ec60acf5bd5d39d938149cbc74160060c98402719bb9697a31c1013baed35c9387d3404bc4e0011fd5190581ba840efe0e1ae81e9c9e028e94980e8894d3cb99429d404220055a814f2414e4b224f60efe36e458b4d0bc4408200cc142d760011e86544785854185ef1400e46a3cfe3c86fc8ac48a26082f86d7466000df049dc78b4c944746c7e43c706017f4d808928a0f9df0d24c021709d8c0244227cfb0ac6b0616868892561a614840554022577209a7060a04db73138a62b8f25a392851c01031406c17e9fef88e2a1eb997dc3018058b17694565f825dec2a1806c13c02270b08f0fd3911c781808b0a88e54e8ed24e4914c8d1e2251509a4a80111c0c15c3c2e6aa806697551b490406c43106fa5252badf32d4058604233183c3017d8bc24491b2641b72a128d37e197b49297ed5d6922695828418603d45080f0b4069c57a00c671c2b2b63b99e9a12840d958b5d0ac0aa2fd80189c0833d7e22450040e9c718e158c73ffc087140accf8c75a8922a21a6223c4e083abca2d2248f03cdbb9b12494b2e31ca892386c5f6eec1a020db29972280f42dcb6b5ca6181c280d60a808124a08e782b280f0807040342018100b04096471d287042336f582920804103fea40804110d545580a460958201046aaa6020104415501db749280a40201042aaa382010467701638165ab501ea8391849a080411f80a1c16beba060a48201040efa382010467710d2517d829a080411f888e0804110dc419a31960a58201046e2a007d220e40a482010406fa9860ed50ed829c1049140f0406c2030101451cb896080411023a11eacf60a382010411da6820104580fc17b905380a482010403fa828c44cb959582010440aa8c6e78984a408041055690a305737a60a482010407f9c00) (PN.w 0x1c2191fc0dec31681c5c281a2a89488948b9d94bc1bc01135038a91077f070d740f4e4f01474a4c07a890285aec0023d0ca88f0b0a8328f11130445d5b652e1a801c28374a22b22cf212fe3ed08058d8a058a0c56449ec1dfc6dc8b169a1788972880391a8f3f8f21bf22b12289c1b13b2c391f632714802154082c70127adeae9cec9c0a4e5e3a0b00ae253cb99429d404220055a814f184c8507aec0043e0aa7830a09832e894f237f1a2706600318464c4c053234a8601655c58c021c2e07b491b13290563c300f8628d1c9417b9f9a70da7c5689062164d44a1031aa68cac625e3c39a80b07ae7631c180553326a0180a5d54d40a4447d4a03758fea49150c953a68e0788b384d38102225e1a38a872fac3492518544165634d1ecbcd40ac9547c995959556d2b4e2b676b6f6923c13413cd28a82cd411a80402c99b34e0c0a25b1692560f498d6449450545d270b055d1a347028d2352695e52f6c32b025623a568e3c08c122d392431ef5da494a583b534a2b35f31a692600c6ea4904042a248227041259703491c1f8d316a52c30666f205382092281e080d840602028a397134100822c07fdadc205241008201fd1c1008233b8842ba20534100823f114810082345560cbd2053820922827080d040602028a1aad23824ec8a50e08ed4e82490402081df42a2031e491c1008229a884b651a812dc4352040208d54530c092aa8152142804124508e501e080e0406820301020f1c74980804110554051c7d69c1049140f040682030101451a155080a50490080410aaaa0a3173f12902010450aadd2c848e0804105768e0804110dc4381b90296080411b8aad40489a92382010467700faaf41268201047e01600)) (PN.w 0x3d8cacc0129c193cb921009303e348b94c85495a00fd9594b00c4019f645e3ee600522300380e74b88015daa027501246c220a7f123b18402d9c51c830aa117908084400c8ea01329157a7f05340722271209321908a553f8d05870f868f17b910028282f5a981657809fcec085c64f92d9a678b1a5b487130040188205243013e9002e090e7f091c18663c16359b7210cef684224900822848dc902f0fa1a097d782f80000f171c1b1e722220325018a48c0c0cae0c84ff7c646a7158800aa631412bf36e3995818a2522a11385991013da5158a3374ab124c01594f9a6a28c9f2924acf7217c989237980fbcd245774fce9a8129a4415b2b024693a28e2706147cae325230b05a168e07f38a82d1d1635d64a0463c89ded1c09c27559a38a97e460b3018043ed96a0423ec2f0d41309666cda38f02301a7b140628076298d010ab468530acac991584f8563036742df4492590783763c36befaaad24114e6a0c189c0827108a644e08068be3b60e0c0f12a9b494505942d652302e0dd8c8c84aa1a4da7249b1dce34a2adaa0416363615eb52c9420122f1e58a0344ccaeec7874253eb19795cc4f48a8616f68bd8f0c11fcf6b50103516586300822d0cb34501d0c8cf969c4ab5df5cd24a42bb68d5856341cbbd0b4504e962710632336aa52451a1bc513647040208cee2068678b0534100823f11382092281e080d040602028a342aa25380ed301008220aa8713f5ec2480402085554d040208b01f8dd0f5b05241008201fd2c10082204741a85eec14704020823b530c03a03eb05382092281e080d840602028a3971438212420ac1490402081df5051e087e81470402082bb50e082019b30540209c10461415940a820521025100e04083c0fb9000)) (PN.c 0x566666 (PN.c 0x599a99 (PN.w 0x1fc395c69e404e024e1e88888503f4fe1c00764aa602a85c880085d345fc40544dccc4b8591948586340c89bfa234b035bc10a626b81b031608b191a8ed1ce44cb1394c45fe0049da0a73695bab9054012b10310f888c0c9e449fc2c785c987478c1e48a1be8523a229c01e9f06b92906c34801fc28cd68d5a925291591187abd4143efeac08a4087a0c30029c1f022141b7f5e015c0345061a05461de3d23a9b0379f3fb6089208af08078c88a9fd8061640cc46cd03ce5609788799808c938fa711c013a208052689fcf0dc39b44430880de0345294c8b95830d9692aa11c010a2020849209c344424fcd3860dc7221a79589450459134943a65a9a28d0ff16924a425989c9894561941cbac491974960d64632124e66d251583dd48e040f778384492ab969ad69c9a22d870d148c5a5844605990816ca48cc756b59512976a38b502a7ff91664a0e08eeffd4251a1e87523908f0252b1a199ebb52724827d8ebb09460295e44a0778781ad24c1afc4492563eb5f4541a0206b868ee251502754c571387d39a2b1a703f0358eb4b2bbc9b5169c0644d13ed241026c27c2892480ae2da5c4d04052f596a150c34908bb181540559158c2ab45a34f4e04685ca2120c0631cfb4e4ac943bd68e060b1e18942b1fd668436923982b906cc060ee4b4b94c30ae7ba0540509c1047140e08042871d287067b1b40a48201040efa3820104437103137558296080411b8a8e0804119dc40a6b0860a68201047e22b5002b9505829a080411f80a008041102ba0e844b6a0a3584a1048e08041057696080411023a11031960a382010411da85159c9e40a48201040bfa782010468554425dbda6020104415508d32fd8490080410aaa9a080411603f19c40e60a482010403fa40201046aaaaf2ea40a78201047551600) (PN.w 0x1fcac34bc8d2d7014990900f878c803f8519ad1ab524a522b22310290a1f7f560452043d0618014e60822efe74c6dcc6e85e8492dc75bdc5fcb8941dfcaca090f9602841601e6602324e3e9c47004e88212de4506dfd7805700d141868151b318bf872b8d3c809c049c3d11111fd1137f4469606b78214c4d70365d12fe2ed234b232c8529c9868ac14e4045dfd60094804fc10900d2861cbf9e1b873688861101bc068a3d09437d0a474453803d3e0d72521ca276829cda56eae415004ac40d852471512835a6834f2b9a9f6f69c300bb6baca8602661b5a703873c9bb2503122f7169252791498d24c033c9456062c180ad28a86e862d92840b4b2868083cbb05a5159aa8383491c121a62696567217aac6055e18a7a712e6c434903264b9270f83845a3492bc6e0356563020fb40d380e99bc446046db680d1c08ff8e5d928388532cb4e4a17422f692542062ccc9063e53c452340a37e8d246412ac29a4920d837cb2b1f07689069208dd7c82d392455e265a79535ebe91a48201045be8019ea40a68201047f026820104580feb1e540a482010403fa3820104437111d5a40a58201046e2ab50114e54ae00a8a21268201047e0201541fc82920804101be91c11759502920804103be822acda3f000f8d282a24752821afbf25608041142aadff22a802010415d29860151c40a782010475d2b8003929490080411aaaa0f869049e080411d5496080411023a8e5d5028e0804104769e080411a155580812602010441553dfe541240201042aaa382010467710fc4040a68201047e224a889b1040a382010415d9a00)) (PN.w 0x67f28314421683b665d58221122fe505c92deba5c6c4884341e5fe4d55decf13051396c2498d200a148d1093831183b218c00fb0088ac1042352711f534626803b6431b8064020a72fa233941eaa2c938274287c7dfd2010b8a91c10e889313a488c01c9e339b369825b5298fa551310b6e63067f58161411402b05c298207ee467008272080c8e0e1b25e9510d60c601c4280000e51d634ae910880bf8584070e2d03843e891f3900251f2d601d800f5a0ee162a64a5cae08fed4147006a03c3de4a525fd2068b8b95c50985201a80a0ac9c328334ba01c018b0150629610a2a4d537f7410740a3a023dc22042feb40694289a74100c9873a4924a289a0c8ac739c2c49c3812fbb0cac68d978f1a70c03a78734e4a2495cc69456a9b85ccac7cb303cda4958292206b12470304b61950c06a487b4e490dbebb6544a0aa7f2c8c08b87ba9958c19452a34925ffd2d23811f5cd7b25031575df69c3e15b294d24a83a8039a4920b6cd8b1a02159e3f694544875cacac1f3057e5a494a06308b4904a71dfe64a3446f4247031349f5652340c4d9acea3820104437117a8c40a58201046e2a47047c5c40a48201040efa4a88899440a382010415da3820104677108c7840a68201047e22b5010a5e40a68201047e0248201045be8024b040a68201047f020154291640a482010406fa45142af040a40201042aea45147f2649808041105540442b061240201042aaa6820104580fea42140a482010403fa6820104640eccd10496080411023a792d5048e0804104768055f3f380550a1592000015bb41a78201040aaa58604d2c408e02010875d1a00)))))) (PN.c 0x59569a (PN.c 0x656666 (PN.c 0xa95696 (PN.c 0xa6a566 (PN.w 0x8cb444a46c8c5e0074cc5cb9b174999a40058819999f27a41003078829287cdc146c74dcae00087c08b81df6e998ba8404b2b27cbf0006580687997c3cd21dc512129f5910451fc4903f9432194968616939893c0031a840f03bb17a50247cd43434843e00fca50568379716581c842b029ec62892400bdc2680549881d6abb35aa930d8a945e9ac5403572fa513908f640f4309c0ffd8c2ef8440e524d98a3d4d41c160b04a84c177156c2ec1f02f8ac8eb61a128958dbb261a13fc68c9fa4030dc08e10c23021a8663e69a6a524e9400c8c51ca9687d8463e22a9865ab4a4883ef3d008803598b820c8008fcbe67384c382f2745c31524005fdc87636cc32006fef0424b4a495277b20e8683a425714cb46024efeb283a00e0457e18153498c8e2b19ae918c051c6bd22d4b00ded1c301ca3e361e6c90ac231e2a507eaa0d8005675f127d4d00eb74440a5a9c0175dd434414602ca9a3acaaa919183f7ad1d7d4c262ede2440ca4c04be45bfd19524d15b2c998e83c5116931d110a7b7b920f8d0ca81c6b12898da338e3ba930c8457d28155230b047dde9bba4621e186d144481f0d8a4f6aca563e0c21af603520b5cf2279a4810c29732f15251816438969c4c09cc9720f9e342b112bf66804ee871d4c7c6412bd125b28f8c5f7b04d51d2382010457711416e30280a58201046f2291501b170a280a482010422fa60201046115445027fe9a8290080410aaa920804116fa00da9a1608c0201087f0258201045486c37bb13f62828e080410477521ac958319e508abb06d19849c080410475601f999d0360a482010402fa915036cbe0c80a482010432fa402010462aa93f7148080a60201045d51200) (PN.w 0x12b010180aa07a080a700bfc661430910433f073b8006090c2a4596d188a1a91a0871ac0128618a53d713c300022384a127b1136037f1602465e065e465a3b00026606d4264e231110f2b39074b80060a08580b691299400a9a99126c001150006298ec88414cc5c6c10ee00b470b5a019f949eaedc8286b66eb8f877007dc304789cd0a0b8ad39fcc82ce8dc16b246414a038500254fe582254fa08972290d032b2b1f2d8001270b500dbd91e8a011d9e8d2ec0010702130857a86a68f8713ceb491f9554d249319d508a48a998a44c356ca70ecc46035ca490040e2eb26030b012263c309a00a1c0005026e460c8031f4393201805727f69200d5857794230235111d69a4c0f08ed4c29257670d268004246caf07c08557f85a42020491a10070d416403f43f0a4518fef290529ab822900ca63526983f131680c98083b3e7d884e42c47424934183890f004f4fe9b180b087ac8656002b1c6cfc4c2697c9826423014648c1c4fd1bd938188f2fcb261cc15d8f6944c0f4132b44a0017927a9e130ddf8447b2503041998692041652d4d4d807c2cd340a482010402fb07058e0829a0804103ce8e0804115dc4076990296080411bc8900804118aaa25bbd02980804117549c080411023a0a92d288a85fb7496080411521b48dd4361a382010411db3500204829228270811840842030201451ed2a4542accd02920804108becd401e420a48a09c2046101f080d840602030a3db54a8957253010082308aa99a600c248040208555f8000c8248aa8909e51c1008221b880b91a28a287100844e040208dc560e0823905205052101808080404143f29600)) (PN.c 0xa66665 (PN.w 0x1dfce40080e4d900c4646df170621220dad6b64f00b84238b00d840c6a005c4914c01489441cfc26889928422858024922b074003027145320d5541527d800320200304a264209ed42c686cfe6a7872060b043ca200ac10c44095885d215c260a14022a715b517be81aa0aa6fa051fce470c11540442400299837495bb09a1bfa13da8131b008485c12323345b2555011a8002781423825600348e36087b00164e0e284d44104c3094042c7c757882004c17c8510a99a182806903f82229004691c923e0940a4d4c951f90f8c88c7c89808358e8d928d1562e8686013c245652cb61a4a25556e124800a2f1634a00089f3f6524a0dd8a180206803b6924b05e0a29220702924a407c1f43291d0b49926a573d4a86826d5d244a362a382250780c9523948e2368ac7da3e249a5608936ed3524101335a494e200493468766044c33ee252898181bc18d010593a87c6dd448e839fb76930a537234564d2a0ca480212a25764a334e2524d1934930d0bbac92a48201045be8241c8230080421fc08e0804115dc4099a10296080411bc8900804118aaa05c9102980804117549454d9f20a482010422f9582010440aa8f54a00ace84a028c624a08a8140889c0804105569c0804110d5404520958201046aad807c21d1490550428904920804100be9808041184550dacd1c154409f4714583121a40201042aaa48aac10a58201045486c6be0412382010411d9200) (PN.w 0x8a641aaa82a4fb000640400617d2a5b113a7f5f632180780d50400ec110a8e981b8ba6870ac0093c030dede8ac00691c6c10f6002c9c1c508e5d485008a9c56d45efa06a82a9a1460a2b001249151c5b800327140a0c1650e3fa787190b820d09878d33067c88104c3094042c7c757882004c18095bb09a1bfa13da8131b00848812c8c42441b5ad6c9e01708471601ee14200f005248821c3ab49ea89a309d2077f39002039364031191b7c05e95010b871080098b93b3104007846b28c8413da858d0d9fcd4f0e40d31c818d400b892298029128839f8897c851fce470c1154044240029981c244464668b64aaa02350004f028251ea41220a65650267803c1026220a0e9121802096d0bda2492bc2f8931a09a08fb56563ee625c8c680815148258923e0b4312d3800129788f89a940abb63dc4d2b04abc20e26a663336034a26093320e215933ce48134e29422b9a64a363a0480c941c136d276892902778c654261a2f313a634301d2f7ad38d13af748c0e77e03cc741d068485a4010ee32c1d0806058517d928d1689943260217a992be268d0e0e86b4a000ceb245e2512be55f3b261e06312268e521019cacaca4942ce5a4800ea64a1d07c6c32a27da49482258c630a494568779a49a02d78ab4d49ea62cd6300efaa924e2606b9cb63e3228b796d30a559cab1930c84ac5db54945405cf3960a482010422fa48201045be820290408c0201087f0258201045486ca518a1a48aa2def412382010411da382010457710417749ab500c7d241258201046f25807c3456bda4154172af184920804100be8e0804114dc4c8321029c080411ba898080411845516c20c6705514d88667145c8b010690080410aaa900804118aaa0c509d60a60201045d52702010450aaf1bd940a382010415d9200))) (PN.w 0x3e14102a32042a302418281416c40020603c040c4c800c04003570400e122014161022102a10121ee41c147c100c181814084800583bc8980808b88800990080108060ff90a170411041302200211020407022608403a321a0e302804300a14844c04005c4c0434802800283012085830589090a809008000a04c806c50342c645034201080103069880900185018a0980848604849219031a12050c1d1f0f1200150e0c020f800383098703060785051000c14282c3c340c0880007804f1c90018b839001098983800d011e04438004c44204c800010041861c9032197c24806fbd892408f4aa49488084478450a48c01184c0894942e09f8c8e0841d704a49485c3e90c7b406e5209c4a0085d5a47237a0492309bbd1491823aa88c708048d010c4b689808d371458320a24e465809240284fa494414251703b12b2609dfd251312ae08d878f0903a1949a301b78250034ae88ac7c3a5a44c35494501d151c048290080410aaac0c1400298504a14248a0a4404a101a080c04072807ba3820104577108f48296080411bc8c1a10802940804113fac1c1240290080410bbac0a32c028e080410576ad40f00256080411aaac0c14402920804101bec2a20402922829080c040302020a0bf920aa1ba6c03ebd6424904020805f422a02c1052410082117d2c100822a4372f650454382424704020823b60519001470402082bf49140d04060202c10105164150ae3045423b250554233a0553ee222602010422a9c00)) (PN.w 0x88a0c8b038c008f801000854819040b1f080d0e1603080614021742401c3a16062a0c2c2400020068190407100b140a160f0d1f0c08e22208382a2622000c40023c06177720301020911050701200020005a221c3e040e0c26040c30123009b8240c546c504c2c78246c0078806004143e180a282204000c1608fc047c38204c34303c7014381418104140e02401a0e221002240a280a926454082c4c44286c803058383033a040204301c3e02100a2a001c32162468e0da5a12b260517c169475b04b420665d0c010460fd3231e14185149383324928981e4c65a40382073032c2925c29224c20e24a4346f29442256424a2dd442924609fbd4c68002dda49940166a6e9240836dae58f8c9084c92400afb719a1148af12a1f06ba51292ab411e126d925a3471452ce42d4938c89ce49249e55304903b70d021e11263e91491a010c924a5038743839d5a5248417014563e0a8b2ccd468be8a52112f934293f52966a0907a49442ab2544bd20464609bb043c3d6d655b08681e0829608041053f901b0e1710296080410436ad4099520958201046aab1860d00a48a0782030100d080828e7c602ab8014b140f8406c2028101051cba821a12041208aa270848e080410477601f1772502920804100be801f04989028e08041047e7454196411c15413d041240201042aaaf5002b0823e080421bca960804119de00ad2920804116fa087c210c0201087f01600)))

set_option maxHeartbeats 2000000 in
private def check_chunk_0 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,-1,-1⟩]) certChunk_0 = true) :=
  ⟨by decide +kernel⟩

def certChunk_1 : PN :=
(PN.c 0x9a9955 (PN.w 0x3f970d103b863a9814070e125379555f327f511641725c24704a43221afe70ee10240458342c6c698c65fcb828a1e459e4b8906858c22948495b53f828f83a21b139e0ddda10d7f233504400410044a266652c20242c4fe064602947c527c461551a7965062d5f365b3c2a5040805522065ec8fe0656008c7c4e7c360e841cb581fc00641d20e084e84d3048a1f180fda2569607b494ecc907c2f8e09918fc81228847c33aaf18a81d1c3e8a01e89de44c2a322ac6c947c592931a381d83121b1a06065cef64c49ccce24b0a07ed9cda1c119371180a4dff8b68e3aa4d82210a42ae6062a2009d5a8d1c1d3aff43e0c914598c68601e6bf1930c0e0c2ab4b1f5f55ba6544da9fc21d07985591283023dc43250304e7d968e59d82620199c10e01913aabb1f034fd44f69638139d22c941cfd75e1a59317e23831d155d7f9259d84aae91c948382d59310848e6cb1f0e18262869d2c503e1018080a8404145486cb86640a382010411da586151ff4a618c7e212502010430f258201044b780123640a58a07c20301015080828de44b040208ced0710e0955402eb920924100823e812c1008233b420df4a0524100823e852010082315540d4a2052c50461018080a8404145d5248201046417cf9a540a582010412fa58a09020301015080828a2a28327f2b0520100821555201008229554c7dea052c50481018080a84041455d248201046817c13cfc0001d70480555c421a602010422f9400) (PN.w 0xaabe64fea22c82e4b848e0959403a0929667f0527054834273e1b1e36d06bf8e9d811c030b072214312be309fcb86881dc31d4c0a03870909e2241256d4fe0a3e0e886c4e783615d8c4c1cb581fc00641d20e084e84ca7144fe5c1450f22cf25c48342c600cb768c048589fc0c8c0528f8a4f88c33ebc9bcb28316af9b2d9e15282040433a2835fce1dc204808b06858d8d388d34291cb0497243c2a3b4042c7c0dfa8cefb83a0f97e232d1c4021d550184a0edbdfa2fc27150effd0e8c0fda95b250607674b06108f8aa760bd0540d0f69d18e0a82478fa30ec60101061951303ee34630b063668844a3e4a27201c18070486307e258a883d061911c94bcedbec89006f67734c988438845a7896060907d0b6746862379cc1a60f828a85cb0986073c825b830159887882422074ecfb06942b0e7b66ca01c535a75a381ff2f42c512c2833b91a3eea383c10d23b4b3b154ff663e30144d0c14241f1931124a25932007382507c1abc38bfc83806710d0b24210a6cc88486160323b79cb2b2627489f6963822ad57642a283be7bd63e1c482023ac382309d9536963f08080e8c471f50c15e64c41ea8294c98549035e4888e3af2f01ad9258a07c20301015080828a90d8fc81ab051c1008208ed3010082328be753354c14a04020865f49040208c82faa55ab3052c10082097f33400bef52c14c040208ba05550156babb4b040208ced00298ed8f0249040208fa048040208c55504afce30530100822ea92c1008233b42139a3cc149040208fa14b04020896f00934a73052c503e1018080a8404146f2258a09020301015080828a2a284cff0bf0148040208555530c2ff20ab510d0f5e40b0928100821879201008229555655c6cc14b141204060202a101051574a1450ae8d1608f8201086f29800))

set_option maxHeartbeats 2000000 in
private def check_chunk_1 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,-1,-1⟩]) certChunk_1 = true) :=
  ⟨by decide +kernel⟩

def certChunk_2 : PN :=
(PN.c 0x9a9959 (PN.w 0x1fc003c280149c58000993090a88903f9f8600102a1d800d9f3b45991f700739005f7f5e007a0f1b0c030004208a00ca4c4200183a0e6e65953594300008148000e97a0138ca8a20293800abfb7002c0d03a33153662666000e1a190027637f7c3a071e3f80033da50014130106c9152e263d00107f640030201505d3d3ec006900030979c00261ca795a114900783a7eed34a4646e89a7a582bffa31f072694906920e82d368cd81ca19d44606549326d240e9cbd158c039bde243512919dbf96a21c2e7544ca468256565a8a86f6c05324031d27ab6944237291ec8c18364db9a601b3600734d16172fd16a2222cb8b6d34843166b1948c05b71f34f28141dbb69e38414542d445c49ec01a88c0dfadd3290707bfe562a06617c36d449815b4fda8038293cbc513c6078821992918643353201d0ebe12899049ea8a49434d11590838dfb07b4d1b0f784869e4018d0dad3c54443501a78d226ec9452ae7b1cda6038495b0325200e753d6940705022ec840c7ef435ac49040208d02f95a28814d04020845f39153b3d4814704020823b52040208d5d1073bc8149040208fa22a0e03c448a03a1298a282a82b9a835204020845d4a040208d4f0ab8e2814b040208de14d040208d5d0350aa8149040208fa0422a12366814a04020865e3b0c55a8c92c100823443c5903a0928100821878e5446605a39152ad3682470402082bb382a8b8d68e8a84b36251040208a2a2c1ad2834804020855552040208b5d17cb90544504a101808088404145f11600) (PN.w 0x191d5c0000105400007f00674c1401958b003cc02b80001d81561adbd1c9801c044780001da023040fe7e180040a87600367cec2c054d98999800386864009d8dff302a5c4c7a0020fec80060402a4b4450e444580c7201a424ac008ad0e81c78fe000cf69400504c0410465b3706002f805b0017084e04130004208a00ca4c4200183a0fb8143e0e1393aac601ea8554a2a02c804ad44ca7b4a510cf8c493d2c316d44c307ae52c0c1be959a694c81a49209531aa4a0312118a4d1b993e9120182243d3490308d7cd64e06f6faa4d166bb15278ae7ad88a468e5d249e390d7ea4f1d250012893476e494439233d44a4690cba4e2411cb5288bc445a9300c1ee0b9a40185fdf7b1503a7a491181826af7b5118c9d1d129016c9694444ca3344207d08d24f18b2531278d14fb48801a0b424524a5fa8a50071b23b96a252ec71a201d0ea8524838227d43514a0f765c65230585424d213dced2501889a36b502550aed1083baf15e8454051e90294080410cbc761810b6925820104688792d08494080410c3ca4080411845d04c510290080410aba722a0f249028e080410476a4080411145d11e292080411a05f4b4212682010422fd08a836c82a20804104749a080411aba00c93d0292080411f4094080411a9e10a37d0296080411bc2721a801c8a81a68472a205509068e080410576a40804118455089c928820104515141abd4a0080411055436f270558b022240201042aa9400))

set_option maxHeartbeats 2000000 in
private def check_chunk_2 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩, ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩, ⟨-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩]) certChunk_2 = true) :=
  ⟨by decide +kernel⟩

def certChunk_3 : PN :=
(PN.c 0xa66665 (PN.ec 162 (PN.w 0x70a094b94c6599fdf8e84c1625092403d9c188d9d2fb13d2b960877e800759c109008482c7d28060166094be6a4a200422b046fe843470162ca22550a0d7612220d0c7f4a0011919112f8107c00b1005853fab05063008384dcc04c8181008a5401200c3bf5006aec161414082a8cf660d20811210a64abe13f6d28ac7df21b584a2ae6f53ac947124ada5aa92378178b1c0754a00b6a69414502bbc491d48317e69438be566ad48e84e944948a1ae18ec9461b6a5a9aa158807282f1553c28863ac83a078d5f2ac8475148031aa90173ef1b211f1a5bc36a8a41bbd265c21020409cc64a424bb2f2d55501e425db8923f6e23bad30a59a5f89aa8a05ef16b301851f4d158e83ad6a2f0a008a71771a50dc8f28331803b9c13d63a2a4723252250527644e0f01e8c63b3521234429e68e04331ead9c5232a4441290fddbc29b545314162ae6238382b6b73506054a2cba9a92577ca7d35248075ad7fe26018eea4f5b14c749d6c75aa14854948631341c2257da389a525de620d4884184660a89a05eee8c4c8460726fd1a914f03c353524fc8d1e86a48a0e6308daa98603b0bd98294080410c3c9e08041190ab305f902a8080410556a145045bb060a70201040f3a50201046a7842b20518296080411bc2a1450583d360a40201042aeaa020104435501c16818256080411aaaa80804119d5407461160a78201047aa28820104408e8589e09a7820104640ec2f3339848e080410476a2a212e7f569e08041190bb071a2c612382010415da8514d2e34a0080411055408219161240201042aaa8704155ac5a8516acf148e0804110dc419303d61a88201046e29600) (PN.c 0xa69955 (PN.w 0x691a9820702870398aa05c0047067360804108220d28432e34044334e5d12a4b3a40a240784a4970bc002b582b36803518230f1e3f1e622133dada51729908fc00020088927b510219b287dfc4054d85004a0056cf8f0ea3642e3e82080a1600027ab83f0019622027f0e2b4e1a274e2d6340480b6f914302a960b8094298cc01182dbb1e808259420580c102ca5885e0030c5e1888dae860c058f0e8eae06c00274e730317610a18071a1b1d5a0d808f9a51f239293c0031903032abb094d76a855fc40ad68503d601dcd50d90090438745431d0e5d850041efd3bec54293843d7aa251582100b7b85555215dfca862a010e93b03f149248ab2c938a807959d787455530719eac22a950979786d0945468d23098a452670f27845248c39a2f822a8e0d9464a3134951978bda925343e2917060541e78c188a857789c0dcc4b031271c1c22a2952dca9c7130a46de337789807718855644a459828b268e041505bb2915553a7cf515a50e028fab6f09470ab1744d82a0f2666e3942b1d4696141e2a9599830d831553459ea2f489a04770b08cc522560a6ebfe29109b773945120a412c053a8aa940e93bf44551511f110f2180c67812b194515096a6349e70f6c94604d06eaf8943c09d6f62c291cd0c76f69a5241c1393c5453ca2dd902290f9109224b1200ce1a70f28a40abffbd20c534a3a65b82a180f83b38bb64a1459adf3f60a40201042aea38201044371017523608a1c10b266b61288201046e2a87048b177d8290080410baaa2080411023a05cb2a3e028e0804104769e08041190bb7e47b96a2a20d1c82612382010415da50201046a784cc812d8296080411bc2a1455bfa3660a40201042aaa986031fcb58238080421d74a1c11f27786a145102f3f61270201040f3ab020104676809ae6a18292080411f409618c8194160a502010430f1600) (PN.w 0xa18154b05c04a14c66008c141a48abf8815ad0a07ac03b9aa1b04912d3c1d105517290e27806b4805424a92ce9028901e12925c2f0014e4b94c847e00010044493da8802bc8fbf880a9b0a009400ad9f1e067960804108220d28432e3404430f420412ca102c06081652c42f00a4c511046ca6001888082d2db03b902e3e82080a1600027ab83f0042c4514010ebe89247410324a8a61988ead500c2a2051a910e889c91c08bf594daa95c85e89487e8cc44a6959664a52050461216943c54452181519ea5128e3be748745465d54a85618e336d49281abe69aaa946f869491c814b4a8a4140324d492034e619aa8aa186a9200c10e59daaa6ad56a95528ad524948a1408a52497a40126018610fdb552a4ccd5128c2fb5c9489416c979aa14820ea9b150707370e64a2b092fa4a1c10439158e82a93a35229f1aed2681020bf134c296bb792515877abb34d29a32712a8e50b4694a382010443710691e40a88201046e2a8514214440a40201042aaa8706ec88290080410baa94080411a9e1b9b20a58201046f0a8515dc0a8705a40849c0804103cea2080411023a16ca9028e080410476a145062bd0290080410aba96180d12d0294080410c3cac10550429081342098104a0c148409410480824518ca05423401d6ca00003fca38201045760033488ac080411b409e08041190bb078d928a89348848e080410576a61828a208e02010875d1600))) (PN.w 0x647c78001c1800384074584c4408285878301038c08810902900ca11e1e1f05140105071b1a0f1422e23e0e0e022e0c262c0234022c1824302c6408700038343420088010c801001830a818281808b08849a3110120707020a1f120602040b0952402412022404060a000e0416980b1f000410031c0d0707021a0852303416101416303e0a14260417a44c382410740834281c803c33b00a2a201e26101a2400162a4020072008011b001710020e051b1cf23530a428794a4982ff5221182c32a02a0e122291ae0c2a49a0809a501c3fc2a48c0c0a24d2109c450e8d2261472910d8d2910854d895134a4974948e196924f15068e924819368c91c0cfa424a8a05db92281ddf629450eda48c71680a5158766c948402b5f48e0f086b21c031a021290903998934a4721d4380e08eb22802079410d010bbc88901c45734a4520fa22534c0b47d128aa1e94f1c1c5c129a543a9521f12b75268d84e889247415d049604342122018050112a0383d1523913c2943497e5494464e949490187ca5c94080411a9e14da20a58201046f0a382010467710c00a78201047e218868ea8a0868830848e080410576a008041105545842714524921240201042aaa3820104437127a8a85141c084a2080411b8a8618476296080411a21e3ba212502010430f28820104408e8854988689012382010411d8e00))

set_option maxHeartbeats 2000000 in
private def check_chunk_3 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩, ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, (trigVec 320), (expVec 320)]) certChunk_3 = true) :=
  ⟨by decide +kernel⟩

def certChunk_4 : PN :=
(PN.ec 3 (PN.c 0x566666 (PN.c 0xa96955 (PN.c 0xaaa555 (PN.w 0x9a98523c290036580086125184c4c1fc9c6c68d914d80d4861a21c48392a6c02c099e36800112960543e901fcc878c16cb16c90d0685542480098a800083018005870310052dc035c7f041b5e470600124e1c090af85059c8927403095238905161a8238e8306c3c1c342c3024683008802e2346a12cb003c3ae8be2e3c7a1c0f2120c802030010d2b39012d0d5705461401b8c0e832b8a30971a0e1183813c4d126b7f26002a143a054096f2c500dc56de528ca24cbaceffb164242804244c1464803048180c5fb7ed94b4939d8f861c12000418400c0648f88d6db181fc59f4a1803884176f42cfe70fe1c6a0eb84c18a868d7e4105c7c582838307444400080f54441e36307e5a9e305d0034441662c2a060a02111f011f1e0a140201266010d8c80aa0c13b83f81168987033248aaca3f6f2c88418104a2618300e0bd726ac5916cd9e12c91930b7731d03068eb46a238193b8d461161541c8d50a8aa32d97178c6060755b31aca9cfccef35903191f706e2caa88a044e70940cabd1b5a99460a797b53473098c56400d5b1bbad351cb7be5da99549058a32b03267613da2c018ed0b08512018ee6095aa8392d3c7f911c1c502e4188b00e118691045318f59a6a6aa8ff9a23ed54a8309bcdaa922c3d673595808d67b062c8dd774c6316032515b46aa520ad150d64601033d7b88c061a6e37fc5518a52a066b00c52169064585305f1ff6629a205629ab2406fd3a296a12010082355540ea8c8c157040208eaa5004020882aa09790c357040208d0aa82a122b09201008215553c100823217652641cc1470402082bb420e3df6290c301c0a16c24a04020861e3ea079a588159142a8406c2030201051ec081455fa512028c943241270201040f7a407c7ab92d82b00804103be70a35123d206841abaa99c5142f7beda028c1585c1889c0804103ce8aa03138523801603241248201047d01200) (PN.c 0x56a966 (PN.ec 162 (PN.c 0xa66665 (PN.w 0x11c1dfcc0e5094598020039205a3e298305b9960c230483bf808eb70a108db697f2a0d1e033a0426363a280e9c366000c00962e566b002836780833403aca421fcf11c88748069805d70e5d3b9a4b18f1985249d024014300f0cc8d832d0c1b5623603f1233802b1d208f5062204204a629244250016241c1eb1a637f1a0d32012c080a3c5220051aea62a0c0656520a8b0018284c06493c66c1c0440949d3c981a004c5040231f9d8783040f96a4950640058b0406fb1735b7f1807400a2c050a3c52180b0b036aafe7e404c308456028850f4084624d45fd3404e820a8000cf171c8826835a0b68b1923092e3f9221090c06e4d731f7f3245742f6a2b1f535a362b63d168188858f8f29c002a31508827afdb13087f5a114e290f196623422d14c8662242e748e788a642d003e2a15cbe2ca40484c06d095cb82e00004770b6436340046be3a7b009c4814009795aed9a00645cdc3d14e04544cc65265744208204696963461000418200e7b7ac1454ec4079009c91fc1804e8647431a7b3a9850f02190003961a401793d9b349207f3c2816c4f032e0878e60e83829eacbb1d5d180c8d82bbfa8e0e328f0c11d574a82cdc1634ea98183196ab0755a295a8532be2da3827e4f996d551864348d762c298577e307c525030a3a8393bab00612eb1a5bd54d1c1d598912695819cff3c0cfd4a03178c85f5eab6aa231ab0345545046d191e2a8184686c855d552906a311766aa655370e325c5a0328848bc1caba5634a3928b35601823cb5f40eadad0722e02a255a5310c0040e9aa610f51394c42b062614242a2d8d8708df2f1607418b0e508a64728e3d054531ba00749fe2dac03cb22c75d4703778d68b7eaa6305045870c5b232a3e0dce2447040208cea245623c3053c100823d116c20b42853080c04041468574438187c80a40201042aea807c2400ef280ac0201040efa70201044786078638d080ad02010470d2407c8493a0380ac0201040dfa80201044155046d48a980a40201042aaad0201044479499b5e0b890a304f44d32049c0804103ce90080411aaaa176b90ce02ae080411d549e00058fef7202b2080411f809e08041190bb0701139624a890c6d01848e080410576b2080411903f04dffcb6028e08041047e9e08041190ab0e42b0961582010440aa8777c5c2812e8201041559800) (PN.w 0x362f15022a3d331f2880426113b21a261a04001008041a1000405b68a131d5f024114151a00800e4c0af22a382a243e283a2808403209b464280c38644c144c80200c181035c74082a101a341a1006180a400a4ee4045c384c60343820143c800c305840a342c16360a16401c0e162e5fe22041f1a111c13200904191c03157510200000784810f8f0086050006e368081c30541c084c8004002808992841e020602001a0c0840101c02fde41810dc1c3600092821dc40f8420bf9606291b8a8c04848f888909510711130600080003050e0020656950581018586828c90080b080193dd4880e83860c40b5d5539ee8c6b6aa0c8a46d4d2819be4b230c3eea5b58167ae66a65011a7e2d4d1cb965b9a98c025f6a34828853b12c0c38b4c94c0c5a38899281ab290db5a53233c0f6ba07ed5696d54a81c0d79aa8187fe8ab584d08806669a8e2abd02cac0dd971e1a99505bc4c35d5d0e85b76aa5225d89cd1c1d27ab01ada3928b173551805a35a6ba3a0c1140d54afae4e4b40e117b08d60192d4dd1a38183f08a1d1600ddb3f89a501d0bdd635b591cbd515030259a1b531b0817cd6b637c9e5a5d531f27f96560cc79eecd614c81b8b9a84e0402088f0c090ae815a040208e1a5a040208d0f285908815b0829841205030101050bcab2080411903f4d141028e08041047eb6105a1429840602020a342ba59b920520100821575741008228556b8c024f040208c85d8bf6697450aa1053080c04041440ae8d42b41a382010415da7503f08e0804119dc018eb927801081c41ac8201047e0198617c82496080411a21e703212502010430f2807d0a1340ac0201040efab8201046855528854a00804110554650890490080410aaa90080411aaaa29cbd02ae080411d547e00050fd0292080411f40b408041111e5814891828cc96b41270201040f39800)) (PN.w 0x18d88828602850184810a10081348e438a82155fd19dc91f0444cec0830583890907070f8981038535c188444c54240c385c800c68388041124020402061232080240081802220e2463e64410d472e00047f0f49073790504800309068c0f858584000452c800243c300020384c7c04347853444363a16041204141804240c40556da0004061307030d200205080112e311c933cb609b5bb1815bcafc05802018186c3c6c3c80800c601c44e940406041a042e000c4004340e43e721d0905010d090a0c20080414065590c8e8d87090901028a0e051005b2c82c0c0404002408108028380c766e426060a180c401618082412081bc6222b4a6d7853ad6c7822b9e5ad03a1afdcb4703d690be6aa5217dfe4d1ca82c9165aa8c02ea09b4d16ef579268c838b8bb5b2a0ba49a6520c3e0f18d4d18355aa595018c289d355453715d2d8c12451935b4ac06e9299285101fb53181139386b6560e920ed280c355d3d9281e3cc08ac601b9d2da38ae694e928ac193fa9ad835e9fa9614d07c6a594943cf4a954a82543b5a383dc23183532a11cd936b60a0c2f94d6d346289fdac0a82e24cb4d0420e2106b00ce55b78d54ac5f142da9a392344eb0c03085f136a610130e0ed4cac7edf11ada996113631818094fc36320c0d8b22d600cf5a20195818283a1c70941c58bc4b64a0a051cd7a407d74c240ac0201040dfa3800eb7f40a48201047d02c820104640fcbb2440a382010411fa5860ad86496080411a21eef0212502010430f2382010467510c1a840a78201047a22702010447861d7cc40ad02010470d2807db43240ac0201040efa382010467700209340ac8201047e0240201046aaa88eb240ab8201047552b82010468556d2aa4a00804110554f3021240201042aaad020104447978b9f40a70201040f39600)) (PN.w 0x1b99539193dfc70ec25b830ed6032c2a8d20c942eecfe6cf04ac006110d0b15100d12011003205ac20500601e9e268e34320e2ab628090a0109130519200c12060305aad0284828a8384879007060b0664390516000d1f06151e1c12040dd43200221a00081408003206024049440000104c340444800008101a4808f8b0001038b0104018f8307232100010607041508052004140d09955010c02030d8a0f89018a0a87daf900000c0516081f0e050012073bc235614d33ce4b434525925a2540c612d2204b228940c14873da99429650961541358c5ad0c02bdc2b5847094192995821f694c2104b44480c0f47ecd643020a04563aa8d0a4724744752a82046a9a3550707131c6a65540d9a1d1b09a2d12921f7c296478277143a0c28dea5a5807655d656065b02e2d695413138dac8e957b291c7041774b456c62125806084bcb68c067ebaa4707071c6763a3a0dd5255241faf92c8e3330291c0cca43b9aa948b10a91c74406445448082825a2153e45298c168d4954aba70aa0c1449695470d21d4b0061ada2ed4d1d402e49430b9aba5344a042948e097af2d28870f4ac0ec2404992502010466787fa882b4285508120406c20301014517c29408041121e1057c502b40804103ca91a160e20a70201040f7a40201046aaa82bb440ab82010475525513600a40201042aea4514d38a007c5729412c0201040efa80201044155037434ae080411a15580821240201042aaa7820104642ec57d740a382010415dad0201044986810094941c6e929618e6421a502010430f2068410404814579d21270201040f39400))) (PN.c 0xa96555 (PN.c 0x56a56a (PN.c 0x99995a (PN.w 0x30a05070d121f20150c0b0c056220061014080a103e201c243214847864383c0c3c20742020800fc0041e0e0e060e08001616044030a4181c34786828587c1c142400420838f04030c810a890c0a038f8689080101000c20110a191407030bd200260e120c000c002616084022e4245c287c184c30303834685027c83800201828f88048c0788010a41090c01091302112007000b0a0dd2163000163e162a400006160c0ee41c6c1c2c4044602c0844688160061a1e34401c2c320000020839e428484c682460641c7c683c0f3008061a302408243e060604000aa481581e28948a80c455a4b67e2004a81c430a51524011807124e12a83980ba94cfca094380c49a47071ef952381ceb129695428574aa5df85541242a8e1da15308328392303996f68580c31ab4a6080a8122a1805df92a958b028954a425554a65978532a109bd0b0383394960f0110a99470e9552a11da92c042b2d495497adcad9808293e9c0804115e1828820ad02010471c2028c1d8829c0804103de92080411a05f0a320a682010422fa3820104675108cc829e080411e88a008041135540602a6104a1412840902030101451255817c212d8201042ae27820104642ee454828e08041057690080411aaaa04120ab82010475530684400ad9414c2092282508120805144dea18608a08294080410c3cae080411a1557cb2a0080411055426c21240201042aab0684300ad941542092282508120805144ddad0201045471cc44a0684e080a334a21a70201040f3a402010442aa82a482a00804115569a080411aba010020a48201047d02407c568b0685f012c8201040dfb3101700ac0201047342000) (PN.ec 257 (PN.c 0xa66665 (PN.c 0x9a9959 (PN.w 0x60cc40a8f03d29fc40150075131a46cce3c9a38600c06fe2470542907a017f1d325c1440711b06324e1019d01ad909d981001063f891f2f35c9077f17363e0e386d00142e4c0914d16b49fa42e0eb23f8011a0340c0b09d05198c4b5493c319d4835fe5c49aa79e840903060404000540151648d0a4c200a01879b45c00948c61694867a7e1030262c18142e15004096214944918e408ca80e625c89af1557b64735f0c7a32416b4aa21cc8cd716207a969a5018d51effd14c04135f4bb8540fc3eefad7858444051ae29ba4761b5824326dc06bc1850fe54d54303da9a5a2128f0e697c689b71a5988c58f3897d7268f801a203a05748a00ca91fb5ae03b78dc731804e8d78b6563b23bbdcd601150fe4aa54fac9d0d4d10a4c94be2d58e94ec60301c7e89a9955ac160b18160c7be06a6181107a0d54a4ef89b9aa8b079f66b5507c1156a6300ec3daf4d286df3abe1920c5e1649680c123f3188560660db7a544a1c5d697f6aa4a2722acd78107ce776d83a325d6b2582a4d2fc96b00623a8f96c46075e52876b84a257cc4d1c0c8e5eccb8560e4b21ccca860f29019af8d91d1893531afd4550c01c58b8436aa1a1046caf60ac8201040dfa7820104642ec47bfbd828e080410576900804110aaac137102a00804115569c0804115e18225a1e60ad02010471c2d8201044157033b6f58290080410aba9e08041190ab12dbf96a0a33dd4104bc08041055692080411a05f340d9029a0804108bea0a30e6ab06a145629b1049c0804103cea6181bdc10294080410c3cbc0804119d54e66c9029e080411ea8ae080411a155274b6d60a40201042aa9600) (PN.w 0x3ee25e342854061226400700151aa2b32232d310037800b0b2d3411f6900bf8e992e0a20388d83192705a368581c190c88000839fc14d0004a6842c6a2050742290fe240a7c326314a12030049280104127f0d380607c79131a860eb508a735bf88bc0c82fda9d05198c4b5493c319d4835fe64483bf8b9b1f071c36800a172633f10b18020c5077403b087f460881c20e8a3a425c380e18fe1c40a80c1da433d3f081813160c0a170a8004ea510b4978e08150380098e08c0087ac8b5a4fd21707591fc008d01a085254f486e42066f4aa566b005ab25844d53cf4204818302020002a00bfb944154a4924e1d95819bb158e11608d6702d9a980845ad1091554c4320bdac1564bfdc32b2639eed2c12231d6fb5c07bf4d44694063cef0994180309a59256251244807735804e04f5065407b8fbaed4caa17bc45af1566bc24b44183632b4b027dee2d1c0c8eba208894369fac18d7162b1346daf020d99aea516059846b1daa956318ec3460704a480ee1d8c024d88ac1c11f782a8440e0a614b7c4a1c2f51206a62c2fa00ad714d629a6d8c03a6b155b53231cbbfe6b45054d906c581e0e8b59ac0f65c3897ce146a04bc2a103316ca81c19b2d4b84a48b5072509c0804115e18206bca60ad02010471c2f02010443550a1c8256080411aaa9e08041190bb1206f760a382010415dab82010468554a6659d8290080410aaa96181359d0294080410c3c9e08041190ab15c94660af020104155a8684e94b40ac8201040dfb3100f2482b0080411cd0b6080411055c09f99660a40201042aea78015d5a49aa024ef10492080411f40b408041151c7308e52828efc8d490a311580761a70201040f3a48201046817c45e740a682010422fac82010457900538940ac0201047302402010442aabe92640a80201045559c00)) (PN.w 0xc6c0c1c300018101c1c108025a64062a1e204014282e2e021420148920e00000a0c1405071f060b0509ea50f8608808680058f0b04020705e0481c5c1c2418141018000c308124ca4181c2a28001c3e021a2c0a041e202467f16333e4218162926020e1bb2341a343e0612060e02102c1a22ea2030d0e1109200f0e02091f1e9d7214040204141c0e023e040a000c17a030a040f130615200106090458629039001010a82098e09030a888218a8285868644c0844581018047c408e5007ad658eada746e0c981c3e0924240dc9cc69fd10346835215c26c8286008803070300100086868b01a80880201c64106468002034553655444a81ce16fa5af01822573751714c39c431ac23954d49716081d2b1a381eb93ceb532359b2d1581c37222b1807d07c92f1290336954649f554a6542ba9dad4d1099b44bcaa2c2942d28a598a34bca62c8158d54a8708d39a501e4ab2eb58160b3ba0652062ddf92d700c8e6435ac118c2aa954ac3d3511ae0393e06b34a1c0a349e6ac0e29e182d7137bf774b40675defcd54a4334301ac15094b1db5e181c3890b0387dbf1347072258636a69419c51ad4c6b6e0f4941a3254a5c2876e24030f4c12584a6f54d23038945ab35844144fd2f2c0710ae3549e001102d0292080411f5094080411a9e10fc010296080411bc2b6080411055c91ca50290080410aba9c0804115e185bce902b4080411c70bc08041142ab1072127820104642eea014412382010415da80201046d550234140af0201046aa268201046ae80843c49aa00fa450492080411f40a01f18b3502b208041037eae080411a155a4a392802010441550b4e441240201042aaa028d74544b408041151c71e5352428ce0ec41a70201040f3a1860c6a54801e177212502010430f1600)) (PN.c 0x569a5a (PN.w 0xc1cca099b06601fc7874c04d81e0410ae164d000cecda02225c0be87f2035d087f081303460b11346c3e6f9288aa0941a0ca810c0009b0a343fa90054b00458c05c0dfc406c5ce9f7402da14fe0c2a068812227cf50b9ba2144191f57165b800d18371a92119073c828a3603b63f8188b0116d6828a1fc80d5784d70d42474b08337154621a3e38286a8c5f003654180cf0a0f47031f34275805801d0a162eb99023f83309a0894050588a8321166e8e4f45de474742601501479b94d4a424be02390004f8fe08227816787ba087f0a69300b2254001d016e2ca050597860b181fb128c00f960792a7e811fc21f450343900244cc1f1c2564209e0858d808d8fe24007842a371224944811b9adec31181938eb694880c97c2d71202d3b8ad8aa08a760f4a4530cceec906b87e180680d7468192b40c8540e27a4ee944a1c0aca040e2e0d8e9acf190ac1ed1e039a98d82c81155174a814ec5668a6103ad7e0b447070fc222c22a8cef7cbbb59030c99abaa2caa8d1f054506011c1421198a654348720244a048e1bcfe62a8b05b63d9911c9015a7a1089406491e22645c1977bfa36aa562c33bd8c47030a72b6ed2aba1177697f5c5d0c200953462aa507fb79df1608e334ccda98d42edda35c4a16f605e62515040cfd97171541f79e1d8543025636334552a1f22760a128d84e792b2b030ba37d0caaa647d6debad4d1018d7a98c8c41838a3569e08041190bb06465f86028e080410576a0a32415ef60ac8201040dfa3820104675108b3d59829e080411e8890080411aaaa33bee860ab8201047552702010457863b4bf8982b4080411c70900804110aaa101fd860a8020104555a48201046817c3bbcdd829a0804108be961805826260a502010430f268201046ae81a03569ab8002695c98492080411f40a0551f3312802010441550110888e8ae080411a155679bbf61a40201042aaad820104415724d283d8290080410abab408041151c70d2c9c6a0a34d190f61270201040f39800) (PN.w 0x1cbe12510000f0f60e2e7808189226c234e0901342f117f1c092305ab902b4823f8489879d02802b3c051e0901fce07d608d58fc14bc88805dbf41c060e062c84320cfe50101a75a438143c0059287419fcb02014258f4268e24aa36c22c45006e6ccc16e0a0c55051a800a76610311260d33f3901ae843f840981a305889a360f81c949b57060d165b1fdc904602c30d648ece5ec2406e942cb84eb10164e4099431fc004c1d082c2ce1b83665500d6cc14a42a94ea3256143a11a6a1a38360b8e20d552a7210f18c0203f0b47114c8c565e09ac81864818e51711d2c5c319281cbd556b5a0308bb4aae2e27b65fa63530c72b5fe69e3445dd44d28a863c581ae9f970989706e510ac58b03a3037d3531a27c3636b87ebff725c550f89a76aa3619d1f0d7058518251aa959f4ef6b4707f1ba626b04667eb5cd5458c8e8318c03eb46a4347032e16ba9a1581a130e80d14c23128d7d928dca34c928904b67f9a50e0ca871b5c19150dba6940812e3dc4c1c06947c496a688221e2552a048aa86a2e04041003351712b4fe0ddaa8c8e15e7b4a03176789be299573223632a18bf68ef6b2ab01a1b6d5a7820104642ec9bdd8d828e0804105769c0804115e180ee29860ad02010471c2402010442aa829e34982a0080411556a008041105541450ba60a40201042aaad8201044157067b1d98290080410aba9a080411aba011c24f60a48201047d02e8201046391043d248e0804119d4440fed049e080411e88b408041151c70421be6a0a30872bc61270201040f3ae8a17020a6100c515f4073a20ac0201047b03107094ff49618374e90494080410c3c92080411a05f06ce2360a682010422fa0685ee504c0a30698927820104602cc17a541ae8201040d99800)))) (PN.w 0x40c0d1f070b1a201002071b8c90000070f8783868f010281031d9a286410243410483080044c1c401b1743486228e5a1224505e3601004a441c7820186408544860501c7c8c4348efe32701e34c0dae8807065b006110d03080a00041b050320102810a07028d8b05898f0f820f07855229fce8a4c07040f05021bd94d074c8303040988840b900682058210f1a8341cf18d81fd20a1618d888c6308b582b05974f654067aa6ead1ca82d24e5a9842bb3e7b5a2a37c61298d037e4fb590306241a6a6565143aeca89377be4aa56095d7ad54a87c1da1ac0d9a0229b59582876e468e0fc33136d6915cb634b0542878b6d6124605d09a9a3963d5c32b201e1de86aa0e1e89ecd287038a7ed9490820919b5a191d912b6b44a0f4dcac94601267a18e0d948b88580d1d92198c0c04de42b581c09751d6b40ec6cd36d4c9416946da99507a933b55290675a36b008b1b828d240c86aba1ad2989772ab4d2bdd735241589e85231b1b354111581827dc3890ac1ccd262d8e0e5a05494d10690e4a608117568cac98345009ad15ad68d2347450cf690f018664afb6090080411aaaa1990902ae080411d5491451debd02b40804103ae901f289cd246842546490a3367e506b208041037e901f31a7902b40804103be8e0804119d443fb81029e080411e88a6180c66d0294080410c3cb40804116e383c37d02b0080411cf090a323b6524514f1d841270201040f3a7800107c40a48201047d427820104642ee7f304a2a20e3f1048e080410576a00804110554790b12b82010468557704b41240201042aaac0201045861c3cd440ad0201040e39800)) (PN.w 0x21707032002100d0d0510126ac24a040452663e0081002e0c34374468789474f4ec543c3600d0193002160e2c38082c3e0804180a38c4381c7064187c6024685c583c6ac860b860490068e098309890121610c5248805ea47249ca152998dae12b27896a9298403107cb4a452fe23836fc44fcac275c492346bcd21d1cfe62aa545da5a49237aabd128ac841591b4a0511292944cc96492a3ff4926211451c0c10290d9c1583ea696471622f4b2332a93a532508815298b1958a8705822224aa56ca71a4a1e4e391250c8f6f493cacb8a1438300e42a24230a4a50601fc6d68a89492064aa0eb3ea22a2a0c9ad108c04efe9646be988e0c8452e928a52cd24542a6122a4707b0841250e1b7ce964c03afe48a1028872532b1ccad1894a991342b05331299519f36868318b604aa53e82494689a4b4c93c014b44149040208fa857001e410564100823b416450aa104914148409420481018a1055c9e220a40201042aea70201045b8402c9048e00259212c82010472828514510829c0804103de9e08041190bb0d081028e080410576a145065592c8201045869c1a0741270201040f3ab801778e71032c884b2080411c808e0804110d44aba20ac8a15410a6202b1414020942042181a080c04093c6a2a382010467513634829e080411e88a008041105540e3792b82010468554396d41240201042aaa40201046aaa8168840ab820104755270201045b860234740ac82010472c1a00))) (PN.w 0x3e182234122802080c2822080ee47c38044018501c280c48341c47c8482809005880481800303858e4907030c190d070f2014060e002a021e261602040c1008040600402b4400347c702070183444301c5892c8100038d0b030a0f888082828841021d011318010c011f13102011823a1440160a24180c002a3a1c7012540635b024a1c10d952a9508c0291c1f5e48e83cfa9532808f7514940589532a0ec09268c987125254a5246301107a29030eec9268d8810c8780c66be4ae680ba51ce8b04639fe251c0d5f6d47e30402b06685f9299b160948e9c8aa9c03c92a18061e50f0d7c14c20cd104943021d62573f17326430b0553f0472aa386b851cccf0563a0f1da180e0445d298d67d955290c549251585cf68940c124b4999a8030055c50aa101f080f040602028a35959a8140052c1008237a4e28abf2414804020855d66a00219055c50aa101e080c0804147b41d8616a8a5820104688782d48494080410c3c80a332f2814549d21270201040f3a3820104675103d0829e080411e88c0173002ae285508148407420301014505aec0131c02ae28550814840702030101450567805518b280001923414524221ab8201040aaa38004848292080411f40cd00180292080411f509e08041190bb87820a382010415da8820104408e8118828e080410476a0080411055418620a40201042aab115022ca48201046817df012682010422fa000)) (PN.c 0x56a56a (PN.c 0x9a9956 (PN.w 0x20626400c140c2e0c28000b7a24ac34640d46017805659c5ceb104a122a164222c46e98a0fe0a0a45895c248c0c64660111056d71a0200a1a402408283e0a0c261726a4207c0c0458183834442440701e0040c12082e180600400600362424843a415832b02349111b06125149cf6094c6050344302c6000a574410d2927e0d3e25717432b90d8c8296494cac7ebb49406138cf2c9059463e4ac2c3b45a2322c452ae36dc70a5304e9cad29952eb2e8a861318d4560c26d138d5c78f31749450761ca3f1c37628e52995ca5320cc228e47266da53282fc212b95674ca9240cb7fb4464610a52551a3c19515818d3828b531542a452393148be95484310349c0608c2d4d1c0c8f792595888b74e8948d57ce4aa99f38c2551886a151288e2913f25cf929446567aa5748c01e92b970566c91c1de14d4aaa2628725ea4540e920a78201047aa23820104675101bc14ce002e021278201047a2268201046ae80112140a48201047d02915061882ae285308120406c2030101451cb8741c079611d8601919412502010430f31150a1882ae0804108bc900804110aaa06a1502a0080411556a008041105540cd990290080410aaa9c0804115e1825920ab02010471c23820104677103f4829e080411f888544b332a45404b150490080410aba92080411a05f0cec5029a0804108be8e0804110dc4d5420a88201046e2b08a8138a7820104642ec40ea470a31ed21a382010415da40201046aaa8169140ab8a14820a0281a080c0405287552b8a15420922825080f8405285486de60b000190c22a1f92702b6d8222382010411da000) (PN.c 0x9a9a55 (PN.c 0x5666a6 (PN.c 0x56a95a (PN.c 0x955a9a (PN.w 0x4eb6446072f2340b009c76081e25048d1d22001de828550d1cb838c8a3f860ab708ac23908bac18169c48296430c1914601fc50dd00382c10442562e9e36005700062625003dfaa5b1b01802135203b44043b18055a12d9b388e0f401086a4aa2a02afe9152f13410f0823800f1105741172d149582908cb0883b1e298dc0053ca829280474b601bcd175780d0f1a0bfa03d9b0a110601020b170c078ee85a303afb731b18049691286a6462cbf24d647447a64aa44337186d54aca50e2d958c517e3d3471c5242a16aa9951cb72cac18bb2ab9ad22365d894d10bb14494087a6d3ec944763ff4563b062428d6ca871a9298e8c8435f0b591b93502c6b05543b600d1c9078f581abaafcb928ac1e3779bdac0406e5a47b0a06029f42995818d3d045715460f0a3fdad8402cdcc31807d5483169454621400c6461db554aaa61863c2d601041e1f368b6026f06ecd551c4991d9a3821496e2b1d1c7a4412398decc48948c74e8d1a995437b8b35b0406539d2e2512272c0db554f21645a662311f4324a1db229cd6b638249506d28719c2f89a39509bac6347032d088f92150c3152c3b5303076c5e362c2ab53bff3251b26601299448f67b36a9a080411aba0f4ee90292080411f4092080411a05f7adf5029a0804108beae080411945e06f20160a502010432f25863f008294080410c3c900804110aaa07516f60a8020104555a702010457860408f6582ac080411c709e08041190bb1e8e0d60a382010415dad0201044878c2ef7e9829c0804103ceb2080411a15d1b08d660a40201042aea70201044b8602359a982b4080411c38a008041105541a4ea860a40201042aaa40201046aaa8102a5982b2080411d548e0804119d4407dbbb60a78201047a21a00) (PN.w 0x3338b43c888e91c00e989bad421fc90642c20bc0c90c18978ac460bfa03ba0090f0704008b140a18e91180010871105b50241a57357cb228fe182adc22b08e422eb060f6656cd9c4707a00843525515014340852c86183228c03f8a1ba0073a59212b174f1b002b8003131280048f10525008e96c0379a2eaf01a1a8096f303a0d1b002c3c1b7f08480ad2540e104619008616dab0604e1fa4a4ac1484658441d8f14c6e0052c8c55111f9550c8cad8549181d4acf4b69e13c4e6c9444bcc34b637b9c125b533d79d25210460091c901791098e8ca0a74960a83f31b5a981980a1eb47072b991a6aa440d8c6acac60770d41ada50328263591b0b23f76a6501bf560d4d1030e54b010aa58a6d289c6d114aa362a2021804092481656360cb5cac601c87ce45a381fb9cbfb554c0955fd69488233da553d04821250e88afdf35819befb1250e02fc65b532a0c57f464a326b602471c880dd2c0228888fb58550cbdd365607d0ca4cd2810374a15950c048344b2818426d12a8c0598a135b3f16df52aa508718335553dd3e92c8b7a8bc97268201046ae80d48140a48201047d0240201046aa8875482b2080411d44a00804110554a5b6d0290080410aaab2080411a15d983d90290080410abaae080411945e4a3450294080410cbc602b1335927820104642eec95d412382010415dad0201044878d3aa740a70201040f3a402010442aa8520b40a8020104555a40201046aaa85fff40ac8201047552f803304a382010467510b1d041278201047a227820104640ec183640a382010411da70201044b860b94540ad02010470e248201046817c618b40a682010422fa70201045786156cd40ab02010471c1c00)) (PN.w 0x103f910ba813a71584129c1b175a081c610550ba003595f530e897620828292868440198434a81d0003b72854900cb4dc48fe000828a45076ac42e0c029e5a147300100e0078395b21e7f0617680444451b1354429e020ada127664122c702a4a65001269a0e7717354a340e224711368006de902050f8002401a8035a9100986900830105c247a009409cd2048741b48c2b82162604a73f8b80a8040a5ae82894811401240600a184fda0175d44a9c8a3c5700ba48d6ac1c1a0b54201370065090c2580000b006423923928a82d3769950c36478bb2d2b9561d2388867647358040561056623819579f5e711cc51bc24805614cfa5816344fcb6a6553f92c0d3cc65ec344a36b0e1d0cc46100734a65140f5cecac60108dbcf8a60663a366cac0cc56a6f88b0102387ab7c5a3dc2bb5238e7934091c1d9a94f5aaa78289910914cc431ab430081af2fed28712af4f1aa8c11916834a376ae090c03d4257734a1de0a29f6b0abb1d5d0d60ab62d325ac8da7d2e234f2a16922b69466ba3ba5955770856632301d5b4cd548ceee705aaa54f0b47b4cb4085604250203046a7149d1d40a88201046e2ac820104685744dc0298290080410abaae080411945e07735d60a502010432f248201046817c3b8840a682010422fa3820104675102ac665829e080411e88900804110aaa0682e660a8020104555a7820104642ec830365828e080410576b40804110e1c2f2e902a6104a1412040842030101451c3a9a080411aba0059ce860a48201047d02d02010447871b12340a502010470f2802010441550707ed9ac820104685541aeae58490080410aaa90080411aaaa793fd02b2080411d549618634a52b8201046507a67e2412502010430f270201045786032c00182ac080411c7050a3133a52028e5e0c481a11172106b40804103c6ac08041151c70a852160a70201040f3a000)) (PN.w 0x10098908870e038489880506e0f1021f060b0a0f1203060f16181cf71018f82038b088c02830a8a0d07fa2810240458283c587c3014000c3ffe4142612243818203e22060c181bdea081b09101a04141f09030e100f799020c81850d01090f81810a04123408502420282000207c0020103c4e8d4203e2c2a081618121c02340423282051f030714031001010d1820316350181050b8480859001018103176f68241c2014247c400c782c38104efb40e160a280c2a283e2402240954a46a994040866b532a0b2f7267e300d7424703044565b615818240682b1548c2c43cd958c060810358086139146947beb055ca82a5bb1aaa60267b634a1c0aa4c168e0e67bd1eca8601613e9aaa50c4980b4a030a1a3e6b054385632d3c70240915928d8240ff34a2c8932a673bb446418128885a392028447358550d8f0a63832f974a472867ed12a8c06d513b37189d52943a1b89bed6010eda5a1abaa82a84331c1b5ff3927950546a1318070611176a6021743cad28a0263b79a4630c1cf105581008238e92010082215542acf20540100822aad401008220aa9c28fa48a2874828248040208555608289c9056410ae084a04060831d40a28f6fe814804020855d4f040208c85deac5481470402082bb47040208cea20ce66814f040208f445208250a094203010105121591d7b52051635884b20804102ba8618228a92b820104650788f2b412502010430f2702010457862133940ab02010471c2b0201045471c5e2e490a32aa9d049c0804103ce92080411a05f3b8d1029a0804108be9a080411aba0272dd0292080411f409a0804110ba009c0d25020104666848978412b8201045d09c00)) (PN.c 0xa99959 (PN.w 0x1f0e041903160d160a0114101892001a32200c4004262e140240a14434703c085c80743034600c00131b41e140432063c362c000440103444144844680c80144c24202c0b29c860f81040f0c8f08830684031c19151c0a131f0017201c0614135472083a0a0c40202c361622243840e43c8028083c000c303004544cfe8828504810090098082030c010731030f10170e0f060c080f2002536206241a181240260a061c04010d047c8008141c683428400008081548590050589808a8e0703018b820bc8805c140c2000240854301808be88f83040d8081818d06028c0549490411161f0a0b02100a111c02a1820028382a1a2a1238240a0a3e0afaa0709001f01080d1c0708041a44b24d55363e284b26a3c2554681aff4b09a118620d4ca2edcc48e0f0f5da280348afd0c088b27c954a0af6c4b2647c65280c3b3c19aaa8a8d189286103a546c3021c5614e798d464305c055530c51b4a6860fc5552d844d48e0610ff04d6060121b1da9834b5589285429354b2721ea5200c404c31a50e2275294ca85ddb46e31d838c22a04420a382010411da702010457860240940ab02010471c2b8201044117a140829a0804108bec21a49927618105d12b820104650799f88694080410c3c8e0804119d44042fd029e080411e8860a3f72262a25af212382010415d995102b124a0080411055405071185160c88690080410aaab20804118ea226920a48201047d1268201046ae836a88292080411f40ac08041151c705e291828c161141270201040f3a50201046a784ad88296080411bc2801d957292080411805d64b212c8201040aea402010442aaa76082a0080411556614507fed0290080410aba9a0804110ba0bf429408041199a10682504ae080411742c14506120a70201040f7a000) (PN.c 0x695699 (PN.c 0x56a95a (PN.w 0x55c8e4c15601941080d08c143a904930020164e247e8c3048229e7ea2a2180040b615867420230233dad12d16c0149c13bf2496820c0609881de869fc3c9ca0f4882018010132eac84028c58baea78fecc7028342b98b5a26466267080f5b12007f31721c5238ce481e94fed40a004a1a09097ca01004a793f31378036061219e282d25973a3d8ca8869b3e1ac017b23c8859fc909df155809c5d0d58b810d995813c0e8e23c03495229b2e92b8ff08e9fc542ca8ccb020ec181cf8ef544fe442a446208d420006e96840c8ba0e177f58027a1d4b4736085e04aac261cfe7e5cac56d0de5a902ab828b7a1f156e4b227f3e017a51723309fbd1291353f808f91a81013ac19b046499448011e01c8c178098cf5a85b84410a23c5a9436546a126f005d542e228ae30b05812c601c31f9ab58aaa21fe932ac595824093efa0c01a65980eb11c1cb85ba408a62a3cac88d54841fbfc528b09b533411d4530608256e16118c2186bc355209f21976a60f8fd3faca00d538c6cf854311a82f2d655477045b38a655e1115ad4c7019330ed8b0a60f63a07c593f0e00086b206157cfa0c53180a169b9e2a8d08067a211281c1fc6c55850301dd343e455280c333152252505ba564d1200c3544fd18a63b280a25818474d9a5a2aa98896e9331552f534e41a7019cfa57b911c0ed32e87a8a6505758af942b0374c28746238c544e5734a9408041199a138690d60ab8201045d099511d768b98290080410aba90080411aaaa24e44360ac8201047551828d78a41998a881bf211848e08041057690080411aaa22cd59c60ac820104751268201046ae81d433218292080411f409408041199e13ece1960ab8201045f0a382010467511125a65829e080411e889408041129e10a10cd60ad0201044f2a3820104677118df340a78201047e21951267e28999150aaad59a8020104415517a6f8d8690080410aaa9c0804115e188c984860ab02010471c2d0201044986bfa0f71998613079958494080410c3c61a11e10646b608041121e374235961270201040f39c00) (PN.w 0x2cfe484ef8aac04e2e86ac5c331c248697f500d3a052b3d34277e066dd0d3f8793941e91040300202625210e177f58027a1d4b4736085e1e221aac3e049300d61c0638340412c7208511e2d4a1b2a350937802e4a4246d056089700ee34026820084924743c087c6838247c585e009016ac43e9100e21e3e2ab8446e18ae376f22180040b615867420230233d257310504a33b919099c00900850a860b68b600a4e09df924b41060304c1548474fe2a1654665810760c0e7c0c37215723930558065042034230505a351a3f9397941d0a89ab87bb3f0289294995fd980130096cf49835ca8cc8a06a53b989299c01202850c8f5918596e7f046f1e38403d680f0b7a10080253c9f989bc01b03090c89f7692cb9d1ec654434d9f0d600be4b08f8ab725913f9f00bd28b91985e328aa383c4d95cb585349d8d46aaa6d25b1eca86078f33da521071369552cb6034d940189c6b93595807f4da0e298e180696b55215e96a66aa34cd67f8d60601760f258a6308632c0d61342f26b128947c0aada18037a7372694301cd2b2d4ca85e9ba1ac8189d5b4b316555f9e905a501859dfb4b11c0c4b2c006856062755a6cc552023cbd06948216e4255286b6fc46a651fd0a92cda40201046aaa811972182b2080411d549c0804115e1807775d60ab02010471c240201046aa881be89182b2080411d446454c20a1195104997058490080410abac6181ea20ab02010471d2d820104638703b1940ac0a14c20942821080d84068203143c70c056102d231150f304824704020823b4a04020890f08de3a815b142a8414c2018a0795401008220aa81187d0cc8a80888facca88081d4ac3480402085554a040208ccd083bbadb4d04020885d002a8eeb095c100822e85341008235740152184c149040208fa047040208cea20489c0b053c100823d10cc301cd9b6d681008224c34293ec4c24a04020861e5308250a09020421018080a2880f1138808a34211c0a581429841285042101b080d0406286038c1ac141ad8201040f19828d59b1462a205f9de69e08041190bb7e065068e080410576ac08041151c704436b661a10c10fa61270201040f3a000)) (PN.w 0x27060353433347804a44260208520272784270fea00088769c5a1e2491fc446c3904c800045015603d8923f8c968f078c06118a023a04313f280a412d474774762880454c009607858cc0248415828811024108217e5f4055401e227f40290e3264f28abce02ad8fe7e0c2a9417a4446cf0dcb1fcc0b0f88cc8bc17481952ca115c025908b9c06120569367f23266c2c48694931405a13923cfe80c6b896843c268e806890212c3069390d4b802410141519921cfe4e66800408241604ecc968118011146b50633000485d3311323d1c0c2ead75aa900d08a8600c10511dac26837498347079409d2aa58f13e94c618f924aa5089b12480367df92a909d5869548c5480450305fd424a031236e869c060c1416d4c5458c14b030099e3cd655798d54aaa264dfa2b03090a306b2b15d1da2a181976d2c29c2bf494ca2a3864a654420323090080411aaaa05a0102b2080411d5480004f520ad02010430d27020104578601ad740ab02010471c2502010466684121840ab8201045d0a382010467710574829e080411f888e0804119d44055dd029e080411e888e0804110dc410f20a88201046e2a40201046aa88106d40ac82010475119150163046544054590490080410aba62a20407d028e080410576a008041105540887d19152fdc9951011fd41a40201042aaa50201046a78411c840a58201046f0986857b0ab0201045471fd449c28d22c9c6878ac889c0804103ceae080411941e87027618106dd0494080410c3c602b3fe20a382010411da68201046ae80129140a48201047d02000))))) (PN.w 0x308064243834480c242c5824e38979b80818c828880c00b181d04110b150d060e0c08090b051220d032003a120e140a180206062841476489bc69294c3e00ec14c9e4601f08f870986068c078401860406021c684824185478387c101800600ad0143e120e24021c0616061c38c504301434802010306410184401e58bf841a12088796048c8618268419120b030009170111082008052b1204040c3e16121240020c10035c846150c0492a934ac341ae9a3931f62c93512c1caaa682e918b5325921fd2a9182b7e94c60b98f4943a5bf0a531b2b0b5158c6338e91c0c6bf26daa90cc92894ca3921343a0e0abd256500493d16a68e0ac17ad2c619a4a44a06f0d422b060815fb6ac300965fed511c17d3a5a9a202f268ac0c4348d9908c1aa8c92018189ef1a98e8d33291c1b7da04ac9af5b8a551805e1af6ac346c90a56111777d268402e7deb55532eab52995e8df0954a016414ac97b535a554c5145d240c351fa9211ce91a4460c2270224060c247e68e309701a5547e3b112a8d1c6949585c2ca84aca60d004cd1c1c394511b05004020882aa0c20e814804020855540a2833f0814804020855d48040208855536d90540100822aad581008221c70114415208238a0842030101051c729145206281a1a0b21270201040f3a48201046817c1e194a055532212682010422fa7820104642ec157a492a2e4e212382010415da46850d0829c0804103de7007049511c515dcc9801c78ba41ab0201040e3a18601a6240a502010430f1400)))

set_option maxHeartbeats 2000000 in
private def check_chunk_4 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩, ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, (trigVec 320).neg, (trigVec 5), (expVec 5)]) certChunk_4 = true) :=
  ⟨by decide +kernel⟩

def certChunk_5 : PN :=
(PN.ec 3 (PN.c 0xa69955 (PN.c 0xa96555 (PN.c 0x56a9a6 (PN.c 0xaaa555 (PN.ec 1088 (PN.w 0x2e26061a142208140020402083b220400010a0b1f0200001c0f0e16b2de62fe181e00841e009840f06ac420147c4804582c0c00281c7011654162a1c22183620040004400208a6a09090002200520130015010c20fd9060385048d000684000f89060947684424485c00540040001480002ada410201e1c1a303e1800241e048779a201101011206170400191414066b9302b902516b0998680401404152904031a0f010d0802001f0e095d1853fb20d34b4ad98ba0027352b92a10612050e0014010500021f05127ed0903080403800f83800a0d099ac90015030202072017001908140f9090f13069a8015b2a10001b2c0043922b4365440247073864996b20f461b02d65281618d5ac148480af35956225f356a8a61656a6d688e84dd4a60e4b7eccd640c181b8388b432e95f25a57060e616a64608ebbaca81c317901aca79937c035a290820e363c063da8ced286c550511a7819d77cb356531d3af66a6943499acd280cdfcc91a5158316903490305681d0e2c01a12189b542a070e9f6a652155ad2d65205ce92d8c038ec6ca32a0334d51f6b0ac972325a21d81252caa0bcc52b5a496d639148189259f35a480e4b4f6a83622ad5cd4d3d01ce5daa148bc09334e9c0804111e1012c20ac020104709250201046a784140c40a58201046f0ac8201044bf00675140a78201047e218a88ed09c28eead2412382010415da8820104408ea804940a382010411dac020104447941dce470a310b59049c0804103ce8e0804119d44109f52c8201044bd0129e941278201047a227020104478603b8540ac02010470d2015435e9485443a8910490080410aba8055124512151013c54a0080411055423939185160488890080410aaa661839d05258201046887beb55412502010430f5407c687c40ac82010401f9800) (PN.w 0x800a4d64143c0f4100055704077c91888908e800c2dac0040180e0514e870881c7475d9fcc8005401095888f102405a3069a15803f8e938790292059d8fc9cf4f510008ca1fc248b434b0b44ab6722e38002e32ff078408892904ed34cd68012879fc29af40a7edaac6ccc98c2001e4f0155453c840811402e01540154015a32c84811008820886030007850bc9d6a9fd11e9fd1dbc1dc0004939c41b2f41e2e4024a832dc7600fe0c00b244f4b5d4d8f07098b401585e01e6c88ab0c8898993fa300200b8809ba08100c683c04342008007c38241523c98c85bc3f85228eae001ab014829c09ad50410cbdd9fd3000a015501183408280400221c3e2c001c121a09725cc3c52016575449058019498fc16f0444942602fef4fa3c00388a5418bc209090002200520130015010c8e841038503810f830685000f04808402b330d051d08090a0b080020061666a3d2397a5801681848f00401224070c28c2d0e9d604db59071150cd8e0d81863576710ac0ffe75e5ad26ad6b8335a53246dac6b2ac09a8069c5453a4e6d16a60e0b71f24459034456df4e2a03823a67370601f2d04f9ac01891d678916528cf7f1daca782355ad71594c183f28d8a6953e272cd280c82f4cac84a0ec55360d240caaa1d1e8a85484c5b4d4ca555bc3dad2a1b95dab2a03078412b20c018710bfd716550144c2f68aca9703bccd506e6594b5a9a7847c1bf71581c312c3698a853635f22cfa50201046a7841483018296080411bc2b008041111e504dc2b670a35f77d049c0804103ce62a20960ac69e08041190bb065c89660a312291061a382010415dac8201044bf01d38240a78201047e22c82010457f001ba440a48201047f02c8201044bd0027fb5d829e080411e88a2080411023a0d291f6622a49d89048e080410476a0080411055404f2ad661450e8af561240201042aa99860463239a5820104688787279d18494080410c3d501f0a91b060ac82010401f9ea801085f59f8009b2141248201047d01600)) (PN.c 0xa96955 (PN.c 0x55a9aa (PN.c 0x559a6a (PN.c 0xa66665 (PN.w 0x803c4d441238137f12333d0a4882d2dbf8e168e0f9a01b01326222f99284c341c50141030442880100bfe4828a04900487080a82090c85c9634800146c684080141c6c283451831681a7849e15118536129406bf981ca0e81c18fcf10cbdd9fd10e884f90a8f4403036280200143e22002e141b8680cac349cfcf5dc6548b98a0020b09949afe641eac783e886e467424210ea2d1d6780026c00390768132005f96e65c34260c5a2af0ba8caefefc6554a140b0c3b4b316d6c0462804d5aba11a1a0b93bf93a6823f3a0102574369446dd5a89db09ca85e007d2a9d3845e4c2e1c82ff004616ac0c061283a041a4932397f5635155e2c1fea32241c0a1212023e2412060c0a0809a8c3c74240418000c20044880281ef50980838a8a0c0f03810f81868a0364de30008061f0f19052012010a069106d155803d23472262383c5feb6b1174156a5b94c8b62a0eb14a4c2b214c4b856b80a445aa5045c2a19e45a962515a146876f0ac7416d7c338ba8b3c8e6cd70ac55442c28b63e161c3a7c542a171a436b053fc72b4cacacad6e83a88e52082a81fc47031fab979a2c958893edaf170a4acc8a9689a480eebe6945348158a125e2a22f3dd094d29ddb939a51502a136db1707fa3ff69a695a6f29f1d174a8d044ec18a60410c01c045b0531e0c88a2d1583a5df230600c8ec9ab58baa6b78a58545a064609251a2d02d50d26ff14d481e530428a69ea7a4965c4d2105d190261581827d6a43ed4a290726dd822522a36989281413bb46284a060bb98b3454292b362bbe2b4704020886e20e4a1eb0544100823715381008231c309f95f8c15b040208f185004020882aa3dcd63348a29d313fb092010082155570100823216e2107f0c158142a040aca0525025080c08063c15bac02010444794148880d80a70201040f3a382010467700a49b8d82b2080411f809e001beea860a48201047d027820104642efa9d7e9a4a8a04300d848e080410576a2080411023a6b411360a382010411da58201046887bd5ed498294080410c3c9c0804111e1869249060ac02010470d1600) (PN.w 0xd0f1419011301120a0020072a529078e84808300018400891005057be80c64103430041c300c0c8008170b4fc020cd20034c3002a22924034c43c7c203c202430104008702bc408f878080868203890d100b0083b9e878686c40141814441c087c49b2085828a83088203830510060605e2884838142424047c48240c181429a9416300e103e0c16141c381e0a3611a7f182e2e3d1c0a25022f1d38982c0b1086103f840e8712000e9ba1090713160a2005000b0c0d10249212e818822a0a39bb2254032099ba108071f1a0c140617130c0514301fd030a08820b830f86008d0002969ec89c60918521f9fdb8ec6c049856c900a008d8a8f8e8901008b04e4410b1f0a0d0c00010e030720020574d11252c9f28b1258f824022818de100051b1a102005071b0a0d14bfb2556d377be34a8523debc6d3c0c4a3281ae0a8bd3f635c531469586a8540e2444d1c0ee03039ad81e8b9a96818f44521928199beef35c4d15c89d6ba9a2bc69ad50614b564a69e4f4f36d70a4111ec9aca989735f35453087d746b80a1049f0d1c1ced878dad26873f3fb53291b674d630061e7db4d755067d621ae839fce6b358034445d29a80290d832b03630eb163e06a1e225a0531b7876b894082934d75283dfb29ad0c720b2968750afb4baa53f7625a256c355250192287134a4711e92b6bab9777fa29032f941e69d381008231c30438aa056c100823c60fc006528a0524100823e812810082353c2277c2052c100823784c28a3e9725004020882aa25506824804020855551040208811d198ae814704020823b5804020888f2c7c66814e0402081e758142a040aca0525025080c08063c67520603b4ae0004e4904b8080411e909e08041190bb3c8cd1c86879d4462a286741068e0804105768e0804110dc44884502a2080411b8a96080411a21ec50691d860918d412502010430f2382010467700254749e00903212c8201047e01600)) (PN.w 0xa0a2e280a0802120040001c63e4246c005c20206c6800288032b00a042a14220c1e080840021c7544281444044c147c1048805818a108f86028d00840a01800882039819071f11010c080502060e161c091212003a3002400e062638222cfea44c7464704008805c186000810ec838404840b84818000100201a6d90d0f1419011301120a00200706481008806810c850f88070f000183ff88002c746038800c241c303c79dcc8005818880850f8c02820a0408e91f1902010a091604180c120c87721c20061c3e3e0e04000e00063d24747c0008283c780c503858389d484808707868a818710040c07ce5120190a0501120d0202020c0122920a240c0e26402e3c00121e0a5be4041064504420241420800c285ac900d0482800b85880402078a84892ab84614d225c4f2cfc52523c5d2e950a58b644a8a67ff6254161b3f1238188f96ab5c59e854d2ca389f988940f3e964b20c387825a2526c112ca9c629891c1c1ad299ad0302d4dab5c565aae92a1515eea94c0daf264b430607fa5a4d3ea4d2d0e951c497152b8e94a88e91a52534f05f5be6b63a135fa532993d412b299f80c96d35deca9918678a9587411594a8302d7925b4ac1d2560614411cc600c146d95aa0da5f7a919d862a04a5820104688785bd3412502010430f28820104408e8215940a382010411da382010443711b0c82a2080411b8a8e000537d02b2080411f8094080411a9e1d9f20a58201046f0ac0201044479433c140a70201040f3a7820104482ccc68ac8201045c0dc1e884b808041016eb80804114f400419902b6080411ea062a20eb0927820104642ec1996412382010415d9ea806b88292080411f5062a2a9420ae02164108e080c10566a00804110554072f918514109c41240201042aa9800)) (PN.w 0x1007810300820d8600858004041160153d0775421e1c56654b802e022c0212300e22283e24060a180cd323e7f380e58651203475b1e5426d21c3012280628021a32023e062f03223172233022d32038007320be6c20ea80c16c66c908b00b45e861864005054406418341424802c102120412021c1e1a2a061c4010301e4971a322b59722048017f435e133a4c420c042e042a103e140a3c14103723a05011f14071e1102191e0d181e9c51cb88f27b600c031a703b10e3b39372a454c172180080877495422c20a042a14220c1e080840021cc0a221b0909160c0e200b000a1112093f10b04023f85072fb2078592032c1122b43dd38125a474618f76943d0e6fa5b2b2c45c26aca662b3a5247065dbd6b2a72a851c1ea54b4b68e9b507cd60a4310f19a994876a193542a2be9d290d82b8e6b4f2b1ce3f3656060ab6d254471c053d566b25627a97ec780c5958718c018dc2fbb5b576466d2d0c093eb3b2503333cdf6a8a626aa30d68942a5f4dad8b04f42c3534f4159516b6b47eba50d6c841290c5a514cf9ac9511473ed4b64a0c70e6d6c36154e4a8562ec224d6c6051269da48c5aa6096414a26f494563dafd8d50a46e7691ad2782778d34a1b386012c928220fab5352930312da4846c7e35692080411905f061c502ac0804104be90080411aaaa0ff9102b6285814290406820301014a1d54b608580424820304685749af740a40201042aea8820104408e86f3640a382010411da4a88596d490a31492d20a89a4dc49e08041190bb656ad088e0804105768e0804119dc010aed2b80109d5412c8201047e0258603ef2496080411a21eb0c110494080410c3c8e0804119d4434169029e080411e88b008041111e596619029c0804103ce8e0804110dc404a2102a2080411b8ab6285814290406820301014a1a155366f128020104415516ef141240201042aaa407c25e540a382010415f9800)) (PN.c 0x200001 (PN.ec 162 (PN.c 0xa66665 (PN.w 0x1ca1203fb6a899b3000f138c056248a8c8797dfceddd6000e06c8021684de48049a9a0c970000dc6e7c1feea0464481d347f2a7912557b1a644206d8daca9850a6e012fe0478c5a4c9fc58a98871093c01fc10f01bfc4d8ec0872b6fe82140040548778e6003cbd0804c0f4b400044c52c0cbb2235b00598209d80033fad04ba88d15e01e45d5c005001d4808840cd406023e0e521c96800100a4620c0120f294f662a80111100322f322461112870926be883fc0003b139602f0a928502c957c0dfce8010884b861ae414fe805218341a2c00760488408320a7f2c034e08361f0057321c203241701c11b8ac388e0640cba60459531633ec6b4ae08721f0c5b07089ef4a62d2982edadf5129143b093d8f0183b8b8cf1794f098ef5a50185c28eb9178ac247d99ae2503034d211200c5a3c5b78a6a20a9fd10c580709a104062a01838c42b5453582f7b65607a75e3ad78a5c6dc55adad353e7035325085f1064a060bb9c0744d2b0593a97a2c94a5e60cb592b05de8ae22e2d90951ebf14c1c21fc6f78a852080f25245c5942db7c6a8561064d8d4534a08cd41d2128c83210a35a0709b23a462ca2c50b29795ed58049af15275289b5b0347e7c8de2d24f050d135a5865855969e061ab4b1ec2b070dc7ea3e2f229ffea96929358771a515a13f46b58bc0804119d54243dd029e080411ea88e0804119dc41c7f1029e080411f88b008041111e5144bc460a70201040f3ae0216c50a808530412820841030081c51161c0c7149696080411a21e08c5fe612502010430f2802010441550740b198290080410aaa5608041102aae39e902bc0804105568e0804119dc0098e52b5001c9c0584b2080411f807e0008b35060a48201047d02407c31f340ab8201040dfa70201044786029920982b0080411c34a2080411023a09b24260a382010411da0a88366705a7820104642ec5d06b9848e080410576bc0804110d54045a9260958201046aa9a00) (PN.w 0x1b1d810e56dfd04280080a90d20081808f83948725a0004029188429677f2915231e256c007e803c27b300520004260e762a0042044c2e05bc90093534192e0001b8dcf8144b489110a85400314801e8ca66e05c50e458f5398d1002008c6129c970d96aa1c0e0f1d801340398d094a140b255f037f3a0042212e45d2ec88d6c016608276000cfeb40d64988d8d8802013c040130fd429589a2bc03c8bab800a003a901146913c7f6c63073d0d14005f32322b124a1c249afa20ff0000ec4e5965241044dde1a0d1817c0001b9fcbc490368d159aa33faa001219bc0279327f162a621c424f007f043c6d8245701c3afb1dad248a4c24b25032b9506694064c000cd64ac3a24f5a983b36b1cb534e45d9d0f019c12a6b5d033c1fd2ca9828d7bb542b337f456a8a60f7ef0d50a4644005a9a8894b81b4a4517e092a15308bc968a6d8764a830b699a5e5409c1a769e06535c9ed694cc6fe7da992e73389500c270831a381822cc92f1716f5424a1a401cfb107b5c59eb0d929a526ea7bb592a0776656b6a684b54ad4c7434624b40e5928f8d796490d15dad2b8dfa8235c4a2daf586943c0c6b64d6c0c1569280894dc001a2920524100823ea11c1008233b882a7f2053c100823f117010b6285404298209410420818040e288b0e23eee92c100823443ce733a09281008218795a804906a0564100823f016010082223caea0d2053810082079d401008236aa82bd3a0578100823550c28a3c4225004020882aa43f78824804020855551040208811d1fd0a814704020823b47040208a6e257190578100823750fc0075e720524100823e80c28bfc841480402085dd4e0402088f0c0db2a8158040208e1a422a2179470051f9097810b6105a042502040472a1c8a8a5ae4bc08041142ab3d1fd20a887b6949e08041190bb772b9088e080410576ad401a520ac8201047e41e00)) (PN.w 0x80291e7c1c23006f0f5561381e729afe261638600c60002044c515a5fcd8356028ec4180098d1c4829898379090401a098180021f0e08291a181c716f137f780020031c2e9214ce7f00a030c8da0010c82294e55dfcdd50f90960a40038b101178bfa58ea128262f0e800390a313013c67585d30673411007f5c165db206fe0a245c0a7842004aa8500b24cc8954f04de95cf002010c704248290bf9c0d06138a09a30b381651227f040f2c0b0a01001966205a9200bca6b0968c7a080100426fc4e456000465a4391cd800b19c14e1c961b06248e3f988b0b8805961ae1557f5b484e7802160034037c76f2456c54921955a481894f5631e03620d92522922328ac0cd980a59583d539f834a290ebe116b854dc4725403177d4d6a852385108d71341ad805ad83dd8210b4a2b4fe9e86aea98e6571681e7cd9ad0c8768f53570325b0136a69d7a9ea5a4a064b416a88a0b4324d2904e8bf6a6a245138ad6d4c844575ad24867711b4703ebb25d6b419ce41a5c391cdc12d2b93466e3542b4105336b6b4862e36d706015cfe5ae0a85105db592905b7db6a6946b9732d694ca94b65ae228206e94c1d958695aa29850fb0b4ca2080411023a2ebfd028e0804104769e08041190bbc40c9028e080410576b008041111e56a581029c0804103ce8e0804119dc4140d5029e080411f887e0066b950292080411f408e0804110dc42299902a2080411b8aae0804115e40b1720ad0201047302702010447861784140ac02010470d2451433274a00804110554a9021205143cd041a40201042aab007c16dd40ab8201040dfa582010468878e16e4b6505408298812c504a2014f1161c709310494080410c3cae0064220ac8201047e01800)) (PN.c 0xa66665 (PN.w 0x2000cc9a4487144300118b49870261652767c744b007e42601138803225391e61151d190a44011c03008e8c080e00068f81088b2c590904181f05170610040d0807061e107060e90068b0983878d0682306119051e1f061308180007120d8b320812301e240000103e2608126a446004042c1c307c50000c1c3964c8f858301830181080d0a0a0382948800284c503018687c1c1c44310b0858f82008f028b0281038a0603d64814443024685c803400544019c1486888287058d900a8f050e0109390b1a0d011f041514001c0901060610f5a53b556923818fb7b332b071c2d256b2a6fb03a5a57cc2992d9248318924941a684a69ea304781c53204b6524f11a591e04c0d26958af8296c6c19fb65a78184faf2b5b30c9729207b28625c450c5552d8fa0b1c9714e25294b62d46c825b23debb52c01abc1096880814b4a852f1be22b2a6717d29929695e8941e176d48e0f504c22503468352515aa3e296924ad7a4b432502ba5a21300cd2e121381c9715cf3554a6a379e3a5b52c3bad2dac4a11894d28124455a5229e91534e0449115818a2cc4b5494080411a9e14f420a58201046f0a5820104688781fc449618047450494080410c3cb80804110d54089110256080411aaa90080411aaaa0865d02b61050040408eaa5b082802020468557bcca802010441551fe88490080410aaaa2080411023a04ed9028e0804104768e0804119dc47b220a78201047e227820104642ec126e492a205a7d048e0804105769c0804111e1807b7d02b0080411c34b008041111e506da52428f7d0849c0804103ceb80804119d54070c5029e080411ea8ad40046152b8009d4a382010467700a5486b2080411f805608041102aa0781927820104642ac17d7412e0201041559a00) (PN.w 0x41444688030607454042c387c08a01030386830f890002010296490e0c1d200d1613070f1a0d04043a9080e84800985868408061009098119051e1f061308180007120d38b2300202160e183e2800060e1caa842c7c100478145814081c503301c8f8b8606890989050d040f0017e10b1a0d011f041514001c0901066b520139295871801c0001885828a0645c301c384430283830801481884820c0f828b830802068403b7a97f273b38425e192c005224220562143e1e2c38101c2a00021c249485a94cea000805c40000a9b1bc700a221812342e401a002a200c17a418047460407000347c08445afc08005098a06030d0f8383888650a90d11050e0b1b20151e0a1c02108214300c0010063432143e320a0d64a2a299a19e96960be0f456063975d0d6c6c1b9141ae2c827867b56530aef92a14aa94e9654e5f654a64a12002542a1adb52d948209213534f63f992d1183eb8971535161492071dcb2530385e252d2426e628940c1df945a9948cbf28ac1c1291adaa23a9a569694e134c4b647f52125a577e1992c01839f691c1c221d55ad90c0f6c96d1f04994b440255d25a494fe291503b7564950605cb84a856e598a534ac08d529a8b6de691c0c6ccd05a781840d1ab4a8e0804110dc433720a88201046e2a58201046887815e046618087250494080410c3c90080411aaaa0cd20ad84140101023aa96010082223ca095fa053810082079d401008220aa8108e25b082802020468554171b41240201042aaa382010453510131940ae0201046aa250201046a78418ff40a58201046f0a8820104408e8250740a382010411da382010467513cf4829e080411e889c0804111e1806ab902b0080411c34b808041142ab07c8918a882f0b412382010415dab803aeca382010467700280b412c8201047e01800))))) (PN.w 0xf0d0c0d050600200a0f000c043711b820280bf869e932c2f110e253110151708181a01001b110520067a902322d9625ae3fa427b6298774f10b0906111f00010680500b0b9072142e1a10040e0c122e2e30402141a7f08501f0a0d1c4a66290f2d9af23034763072084e38fe002a9ce8067f2d4d0f402d64000b687815f244f2589300741a2c1e36b814304424644400604020102c08088045088a20a110a1a1187232e23bfb1f11e325f660508415b7f483c0511f20a0c121422000e0a2c40040213e621b7f1215060a04300545605467323e0e0018060200101e2a182d8f25fc142804207834608ca5086180451c1c1e53d5ac0d3cc1e95095538949494171690c600fd44944a0625ea44d6150fd9b81a983fcf16960ae17bc09ac2502db81b211e110812515ab0980b58492a556f65643f660254531169996a6a01c6652d594c514021aa159dbbbd354479204d238182506c3908477be88f0182a2ad34a1b0d3dfa6483b1887a5416533192c2c10b3023534f44109469a361532ecd4d482354a5ac2107e26960943013b1a78a820c9cb58185f2bd0f0d859788ac0ddf4d05a523a2d6ff358570c7f476a8524cbf80d6015d33695a99313edc9611b201a4a63131552542a4b00129a52d250962382010467510731b40a78201047a2250201046a7847a3d40a58201046f0a38201044371167de40a88201046e29c51597864a008041105542e7950490080410aaa72a20db9127820104642eef209470a306a99068e080410576900804110aaa55c1502a008041155680a3173a9029c0804103cea01f1d601286845f08412b8201040dfa08a8838940a382010411d9586309ce496080411a21e1bda919860d2d441a502010430f1400)) (PN.w 0x32101404121e140e00401c268e84d819fc9c80c1044885c598885002201a202a181e0202400a0e81e4001c706430542030007c482c6fc84818f86038e0b89000f038d4e510a948a14aa2451a61123c34303fa571608ef11581829deb3252557a5d159430270950ad77a649236183f24a032c41d148b0a4e69240c4256a9a98382e7e531e03806252a2993654950a8d3b54ae490c75a490c0c25920158535692460ec4348e062366b2d5c8448534ae361c85a57196149d149249d048a87d0a364ae3c3ec5a5753b8e69289582c12eb2b20b76252403fd3a57300fc61299489d4a948442a464a6340ab82531f182e91593baf508948c235f492341ec5a2a150e56d2506351f695ca44cac4a84a3202a2b18d4dc12a1497d8a92496fb0a49246a864a2a2a0d4e51283cbcac928788aa84c95c50a8104914148409420481018a1055c089490290080410abaa1c12f220a40201042eaa70201045b84394482ae080411ca09c0804116e180fc7102ae080411cb19d4007c7102ae080411e80a14505a812b8201045869c152041270201040f3b38007a88292080411f50a2080411023a7ec20a382010411da38201044371343482a2080411b8aa00804110554080b92b8a0a420341015080828d0aa8576694a88bf6434804020855548040208d555035748157141484068202a101051d548e0804119dc47be20a78201047e2288a98c4a4a88cf4a7820104642ec346f41a382010415d9a00)) (PN.w 0x1200b000f0c150a000507013df15088109850f8181010706068e029808004c6864385c302000648024291041a0c0c2202240430123e002017c821c1f0310050105140207030210b5503020f06870b8b04800f8008876528381c7054305c2804007c402d0e084402a04182a060e10003a0a2d7364102080541c640828007428553d8838287808d080382000000900310c880242450246054540c544050660a42d511c776aa9aa0c2925e929283b51a9a9a8069fadb2818bfb6d2a0302d148b54480835016a8526e6e16cac0d69f601a50e834b68356480a7e5a6a69e4db0feca81f5ef44a649c57324f1d0b91246ac7fb5b0248060af6d06940c0c171eca00c302541a523b707a8a4a434f84daa0b134a49380c3d3449aa15078cf1b1d1b4fbc5299302df6e35420055e7c68e8e0f7122d592817a6cda6a41fe9691c90134285ab11995216353290c05406903a2ba8aed581c2abc8d8e8c3f1a0958a4a8e875958c264e08a41c602b858e818fe066b4a0324cfe86944c18fa92d1c0c215fbe589e068fbce8c780c153685a68c0982af3545305efcc68e0e4d3a76d82402010442aa9142c40a8020104555ab0a150202c100c51165ccdb950294080410cbc8e000f0b52382010467511e16a41278201047a21c28fa120452a215a8d048e08041057696080411a21e2a1b50294080410c3c9408041119e14321102ac2854080b0403144f1a502010446684f7482ac2854080b0403144d1ab0a1502052101d080c04051468554d3bd47145a612a00804110554e1c21a40201042aaa028cc0ee40a70201040f3a35013b8540a48201047f0180ac405a40a382010411d9600)) (PN.c 0x9a9959 (PN.w 0x850524438785e349b0046ceeca41c18807c54741448801c38250453418161c0e18061000083e2006406e20d0c0718090112090514071f0975d060a850088018a04800f870206a988a0ec99fc69806d11559c6980b48898900000f8386820c0f008082f114070c11140419081f0c0a00d962ae5a80aa2afef44c904636581b84ac74b4847c248c3c05b80a00a1881088a8f0084050f8206060a096c0818347c781058105c3c480050365b431512e6a74494503dc63ec94581336cd950c2c29c95550e17d0daa2614235eb4e210dae9299486dafd3531907321b694901b7ef6d411c14bb09aa95ab51dc355470569566a67e0cd62251b20a611f928750a955291aaa11a38198c58eb4a4782f2d1412aa3b89546c1b1a05a41286f080b5548497e056342c829da534e233691583e739e8ac0dbda2a1a984099f4db541a14a2036a6442fc624803069db56aa2c0e53f8d50ac4774cda90b144828a07471584382cf462a54150635da6aa101bf000d1c1d95dea5a9150271b632b1808881f6a8a60d197ad4d3caca1d9a52557bb294d1c168175a61523f349723820104437106ce240a88201046e2aa8201046ae892f8c40a48201047d1250201046a784b1bf40a58201046f0a3820104677107d5740a78201047e21c28c1c0f471a107a451c51672c869c0804103ce900804110aaa529ed02a008041155664545537d1d0709a2b412a82010422ea3820104675118cad40a78201047a2148aa26ca7820104642ecc4c9412382010415da8820104408e88d6b40a382010411d9907129df466181c43115862becd41a502010430f28020104415512dc4471450626d1c154713841a40201042aa9800) (PN.c 0x666566 (PN.c 0x5aa6a6 (PN.w 0x38ad8e91872faf1abd0f403b02a848ac29390cbd8c603a004cc07c5339444fe0042b816886e36b6d0cc349123138587f1f272b6c502d363907c150a92333f8c9190b11d24961782b089493cf980006986000c4500502cc8786bc3f8b2691171f33a311835fa86c7919fc082cbd9050ece03c602b47eb8149e7244d7001a6c06375924e5bd34a07855a99ca0a92a0132c9ab5912e9623af02a726c02d78c9431a5c7f1f5b0b5478294e1bdc198d1a3f878299bb0d0f9d000327082839fdc005c8a4853560d4c84db245610cca64af2503d004a4c66b8457d44d4bc606cb03c40c9ca004fda482fb00360044dc4aa2788c646204404cf60000ac609dac40ec9a3d49089bd3f813697133532ab0a8794a9dd9044c5c46555b9ca002c448aa54511c1c17e3a568a6060bcd6df436160625d1f8eb529545255dfe06ae0e426ab8d4c1e8ac1259581870119fd150a08b7dedaa0d2b432bb573fb431d26818203ac210fc9024404aa30a64c88d5d2015183daa2682b23b5f151318ac2eda9a783a9598b13459cb9355a694995763b570333c640654302964eed512c1102e178a47f88651c0c17b348c898060cd4be54574e3222d86ae8e45a978cfc8024254a6533c4896cf18a88232cb5828e080410576622a04389260a382010411da382010467712585240a78201047e22b0201045151441bac5ab820104685554e3241240201042aaa38201044371023c20982a2080411b8aaa080411845d0c60fb60a40201042aea402010452aa99cdc40ab02010455d23820104675103e5961829e080411e8861a10516ef60a70201040f3a50201046a78410af8d8296080411bc2900804118aaa0697a360aa8201045d52402010462a88186179a682010446e8037b9cd84aa080411744661821d89d6641c0b3ef8612502010430f1a00) (PN.w 0x1054c851cd81870103c2df2002a99426fe245e8092c486284af4b412302396f4d281e156a67282a4a800783905073fb800b91490a6ac1a99073bc96d40cc1964310cd0c2006c18232a48634b8fe3eb616a8f0529c363fae221137a7f026d2e266a6556155652800cfe6050443426068c761de6e5a514cd04600c68406881fa00130746ad644ba588ebc0a9c9b00b58c64c42110dca594802a001c885c16f642a48ccfe324642c47492585e42efa2b0866532579281e8025263305509113f8010ae05a21b8dadb4330872a8f0dc5dfd81d075797c29c029cd0b0aa188631831f9a24400a8386a4a96db03465fc0d5d4979c86c6419654eec82262e232aadce5001622188c246443c1e22141b1459315b7f04ac929b90f91ab933fb70c400b8f83322a00352d3c406800805508648082895291804304568e060d838c541d074be8796a63ac2fca534f077e9ab62a8c2a5a9f31e0357891c69406b8bf42d5071fa524aa06afc406c600cc26f15a983d1edf23544b048974962601843846e714c941f8a9daa293595dcb544d051e42562ba6b57c95b2a188cfc92994c75c56b55532735d2a141b517f32b030b64a7da2a0d2ada04b575310f9446948f16744ad5860497ab9920309905f34d165f9ad068e0e11385f545718b17212b8e0423503530305ffa07a2a2621f0a33448e0804119d440cae9c60a78201047a22402010442aa8b9b140a8020104555aa82010445174809540a682010422fa402010452aaabbdd40ab02010455d2402010462aa819d89582aa08041175462a208d3bf60a382010415da50201046a7841616818296080411bc28e0804119dc4ac769029e080411f88aa080411845d0b7d3160a40201042aea682010446e802f7051a402010462a8817e53d84aa0804117448e0804110dc40a3e3960a88201046e2ab020104515143e487199512276d41240201042aaa7820104640edf249c06c2c614a2080411023a9addd068e0804104769a080411aba024b750292080411f406618285aa76641c0694c2612502010430f1c5151532461455b63118686816641a70201040f3a000)) (PN.w 0x1084bc3f802e891b292cac0c878808dc117124b5d4805a005cc88c2daa486724e62341c181c0802b50023de22d61291538043c1b06135a801441117a70c288e8f2cc00d8c058d8549c8d154152898d581fc5064702af58880abe378f218a180c3fa6178280c83c2dc14c2dbc904a016d28b41e954e4ae3850880a88b23afe5006139d221167e7f0b55005458553a3b1165125a39d80870798128d142540060e28fce941fcb474ede1086cb874240c4220ad8a63ee2381d008e80460805dd50610de4dccd520188143467144fec8262ee22a728cd0f44e080adca4a630a384829667f0f451e180e7550d0bbc358b2384161a3fac1589ca08bc4dc9e44dcc90c2015d582c2bb84b09e6816942278524afe58121a17226603a106ea5329a7e5e063837e653a4a3177d2ac8432baa4d16b42e486a85072c6b2d4c301d24c5a981848c934f1207642502da38183c28ac10780d2c2f9d950c5885094cc051ee4a8a4ada604d300c262fd758a89608e344cc553e1d8692681d4126e3544c5154f163a0e5bad8cd1c1c2bf164c84a06123136d5514a69a4a60f3911e6cac0c50c3fd48a89a08c04cfc553936e4d2b1b112649280c38338868a69e116bfb7c564345fa52a0d3134ccb42900804118aaa06b14460aa8201045d518a882b9169828e0804105768e0804119dc404687060a78201047e218515fe73461a1836d5049c0804103ce9408041199e1438bd02ac2824080c040582020a2f85341008223740186c92c155040208ba2310d16ef0944100822047541092091c1008208ed1c1008233a881b0d54c14f040208f4456142a04090203a10105191a356c20ab1415450a6102908120405141d1a38201044371028f60982a2080411b8aa8104a1412840902020a24a838c2ca2aa21b2f0825604020854555040208c22e86908830520100821574c839f1c1a330c1620e130928100821878c28a1096a0ce28bc99ea092010082155520100822155409f622c150040208aab4a040208d4f0820a8cb052c10082378523420ee92055850a6102508120404144f5a200))))

set_option maxHeartbeats 2000000 in
private def check_chunk_5 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩, ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, (trigVec 320).neg, (trigVec 5).neg]) certChunk_5 = true) :=
  ⟨by decide +kernel⟩

def certChunk_6 : PN :=
(PN.w 0x2078e840282060b888f071002e849dcf4558cec24b6005cb1a1b8168b78a218f3a1f1c158d01a7c00a5900010e15051b000a200110050664906213f89a011201594142dbd1d49006d2c45324b2c1b80196c6aca32006e163e14a8160afe248495fbe4c1554d0038d490cdfd4890786c48f898d8302060404050a070e115948183c1c50801c807c201c04106c5d42238101a3e043e380424021e4a8620601172004120413010a0d083a16509038409820f83010e04890020f91b091f060b180d14021c081c09a9516b9bcc00ba4a52db8a517340c491e380677bf62d41336dbdcda82522aaaab50261b7685630041db7b0c840cfcf0f9a80c0f2e5cb180dea4d1268d89bcad34f4d44b67969a8e8dfd22520eebe12812976188380ca12909a38382fd4eb231d05fc366a03badff2251f302a5278e2633693458139b4da694933b85b501f9a1fd278d12dc44b180306c4cf69e300a2032d401ce1286da501d30aa7b50425607d281e06e629400c332945f8302d12eba4d240b3b2f652341291b2d1c0f16adad908c033bb532306151adb648304d052241d04ffa66400c4dc24cd4143092799a5121a209e32521116559632302a10a4c03058c683213018e1ce6329180793ca69e0f78f1a5e84542125d0294080410cbc92080411a05f5abd9029a0804108be8e0804119d444767d029e080411e8875449108d0290080410aaa75442b2a50290080410aba721a56b2d2802010450aad3b05412382010415da382010453510bb6040a80201046aa250201046a786251840a58201046f0a5820104688781089d86339be412502010430f28020104508ac21e340a382010411da3400549847d00063c50492080411f4070a349420a70201040f39800)

set_option maxHeartbeats 2000000 in
private def check_chunk_6 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩, ⟨-1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩]) certChunk_6 = true) :=
  ⟨by decide +kernel⟩

def certChunk_7 : PN :=
(PN.c 0xa66665 (PN.w 0x51203001d0a1f1806140305183222260c2e041a001c0002401c94e47c6c602808604c080800082820400c0a060e3e24120234020e5004050200071504032004060007d216280a202216080c060a3e1870000f1f0a02040400020a041a4da20e220c1a0e3a0c084000341464a4003c5c185058280c7c04005858084898304860f8e058c078906055105060c0f0b0e061f0c080314080e8b01828f83080f8d000206260004c7c383800582c040c048032082038101038983019001030002991c3a36112b223180f9312784aea6493d0c12ca7a708e8a8a460418049e1e0bd0a25070e695128188c3e93c8c22ac44230a8451c0fd3a249e723865286c2de54a03a0b05a201e1a925235c105306c2b0d43c362d24600d850a7a6172549288d7cc949403cda88c7412d5430261de4ac0fba9f43a0447054140307c4524a0b4aa4a2474824a460c04a4f2918a15260119bdc914acd03c302dc5300c30b7498540c252491e50a28e0e1b6d24e92080411a05f0d520a682010422fa18601bc8236080421eb8c01f30028e08041047e802bd0208a8244848e080410476561813f2841c04728618316296080411a21e4bb222502010430f268201046ae80c389b8004ac8492080411f4070a309920a382010415da50201046a78456c8296080411bc294540cc20a502010432f2802010441550250941543c0985141888690080410aaa605515d20a40201042aea028cc58829c0804103ce401b07b2a0a334b2c02b24069e0804101765608041102aa593250a34ef21280201041559c00) (PN.c 0x6966a5 (PN.w 0x2410080c1238260c3e040e1a12a3a4652600f65387b384b36297f6f62c24086661100167002801e5d19a4040408100c2c100c80080800da254221300d2a8568466ee4e785b583f0d2a318047703b0831121428d20a062202101c020c3e0c001c16552131d0d150613080c0e0a2020281f51cbb8f97b020a412800b403336990d737f220c21082003243e7af4322210320e261436380e400820184027f6017470a7c141a19072b2e641274dcec62aa90c6504e1a66fe6b0468b03b43ec9400dd2ebf99492ee24a9280d30e829a78482ac1e2d06060f00743230c707248021e9f2763e067b882cd44a4e0e6f1a4818be133b482513635260dedcb69200d6d9d05a5149520a3b50261db81269806ad09b6d408c89e5899283ba71c929083bb24440e160ca420717b29e463243acd286c50dabd918105cbadb4707130d3c6903f6c9324f261442c764630258f50d34a42cacada38182f7b8811388365e444a466d18a4f42347352794934ecbb4a2306976865230360160c601c30c251a7261022d734d1b0bb53a6a2066cef26d312836191da78c3bb4a930fc32784903bc917a4a261d95ee69e982ee8b6d4120a109a1a710d002298a802010450aac10c7b9828e08041057692080411a05f50b4d029a0804108be9408041119a12bd212828cb26241288201044d1a58201046887838004a2080411161c38f750494080410c3c94080411a9e13314d0296080411bc29e0804114f4446bed02a0080411ea8554427020a40201042aaa807cd5d040a382010415fa68201046ae81236d40a48201047d02882010445973294d40a502010432f29150330940a80201046aa2406c10a640a382010411d9800) (PN.w 0x5031101080e01061f06000e0d123828123c3e303a0c140c2e222c04244c34148014802c0c3c106867881810f86060807018383898b0d6902030106010b060520000202255222343e18020c0010080c3e19f0131d0d150613080c0e0a202021b20a0a3e000c38021836080a2dc812080406091c13061f02070d0bf204000202360c3e2806341c0657841008801c282c302c00440844770878101028c8b8888100c080110f91852505704a4681f674523026e0a4e07148950d8c03a18934a4f6c8c0183db8860452b0a78d8790093880534a50d888ca93c9830bb4524a0ffb24f480b8b927058586086c695a4918c097ba93c2717b74980705e1a4c18069b91181548125032a6cd2383856b493930311a4a0464d35a48250d065260d820129200d27c249e523c0425026173e5279190f7e91c0fad9b4945211ae2231d5ed24a46197324f4c12f291303ab694a9e0804114f442af20a80201047aa2802010450aafcfc828e0804105769a080411aba032420a48201047d02382010453713c00a80201046ea21070bf8a582010468878e1c8494080410c3c861804c28454947c00063486a2080410cb8a008041140ab64029e08041017694080411a9e14cf20a58201046f0a48201046817ccf4829a0804108be91a190029c0804103ce94540f720a502010432f1600)))

set_option maxHeartbeats 2000000 in
private def check_chunk_7 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,-1⟩]) certChunk_7 = true) :=
  ⟨by decide +kernel⟩

def certChunk_8 : PN :=
(PN.c 0x9aa5a6 (PN.c 0x6966a5 (PN.w 0x1a2e06062c162c0e16162440133420016050807200b021710110d66b21e0a022a2e083e381034382979c404440008307c5024603c283814074322e023e0a041238043040409744040400001464100080000804244898305838883088c031001050624e81c30104c64287c782860101c790839001038f840d8d0a0909898f0112903e09dea4c3f0bb284511464a47c3b9b49c471097a4d1be4b2524a24c0a211b27415268c13b14930a81017498463d3b24f1b4e33d25018ce0a4b1f1808299270c6021c8a09851b149e074449a4e1619c592793299548a898236f48e060a415ed2098569f4440f74fea4e4831ccd0d8394a80938fc11ab49c4c0af35ad3ca455a749c3780012251b2c9950f8b03a3a8a40c1aaf89a614946d291c1d2a0a43e36594323f1f68129a9080bb247236d7d9240887e5288460c0a14840e39a52074466349e465585200c7664558c03b4ff6898886aee49c52087302ca41c702f49c06181deec8c8c7d7349e123ebb86c989bcec949492bd29aa70201046c69de5082a008041134e841c81f20a40201042aea502010446685bd082a0080411346a0a30ab75028e080410576a0080411165c13d5d0294080410cbca0080411b65c18979029c080411cb8ad40de020a48201047f02502010446785a4082a00804113c692080411a05f11420a682010422fa68201046ae80598240a48201047d0250201046a78729c8296080411bc2901f40a20a382010411fa807c13b040a382010415f9a00) (PN.w 0x61208120a3e02103c0618145ea4345c0c0c582c581c2c2c4880126941e0a022a2e083e38103438290e24383c14081c042c0c7080682c2608e8b038688890b90088e03855ce1070c0701150819140820000142922612203e0e261638140e2c2511644c182c1c44184460188008281712404020004123a0000400e080408b32011100020c1f1409180f0a0ed0720e18082632143e3c1430080fce043880245074385c082838645d16c8c8b808f8281048e010c101023590016050807200b021710110d06da1039001038f840d8d0a090989f5b1011f000316071409070b161a048ed104e48b90f5270183a56732907041a5f68e0f4c62a29030cfce069407061fa22070dbd52601860396b4f1b87d9926948cdf29207c2be849c36b4a7a4c482917514946f194e1807341b6982d2fa8a4e297243d2412d419a8ac98b13b49c4c0c8a40d3c245a4eeda78183761a34f294c2cd268dc46fe93c8cb40d4904c17b02180707ff0b69e4d0a36225183474d240194d1bd32616060050d8382f11434090a30ada5028e0804105769d4092020a48201047f0268201046ae8059ce40a48201047d025150257240a702010472e2186017c740a702010472c2186018a340a502010430f151501aaf48618310284541b424a204e1424141245044304c14279408cc0322029101518ca2e0b09114010082197108a8107aa05281008219792810082353c20990a052c100823785203e105ea051c1008208fd40100823334666c412510270a120a092282218260a13ca04660191014880a8c5d19d070299040a40201042ae9800)) (PN.c 0x9969a5 (PN.w 0x7c6018505400140c4860685df01e2a1c2e18020040102e00242544080c003c04181c207c00380827c8d89080301900b8a03818107bc06c10303c0c506c800c10300a40120e0c0a0204040a06184002124480340c44040c1418004c3438280898885098382818a080090060599150c1e000a05020310080e1f0742400e221202220c1a04380800c8201b0015000f0807040d0c0e500002808583870a80038a10006602844101c40748000506c4c3844c8d4d483185926153e1147035751925118326093928143d21a81496792a23da1294545aed250190bf29e38183fa504f36f28e3c0863a281b11b25250150a24d4722629c2e844538a0306549c9a2fafa4d2907e3d27270753e9406c25eb49e9c1790a481a60b2905414a12502a25a28e480bda24903cc029c8e402da4806338f9239517e94f15049c925250d7da8ac603e4f48e3866046860c1ca5238da109241afc8a72010294a281ef28e3ae1053920e55e490300a1ea482807af927a6863749200d2fe44300c173225047107bd270c2c7e88606011204a00c80e521808052552701a72d69a1d8619f4829c080411cb094080411a9e154420a58201046f0a48201046817d94c829a0804108be8d401ad20a48201047f02780080c8292080411f4086188022841c7c0494080410c3c901f2e42a01f6c048e08041057e402b13c2c22a38048e0804104767e0017b3b618367212702010470c1200) (PN.w 0x200d03110103050600130d0e05c0505060d88058e0f82068807850299061c0d1a0620130b1f10190b040cd0b8687810b81838e1000860f4a390907060501020205030c2001ea12260240221c3e341028160c1b02044029a8dc7191fc450d3cb0804002180e043e1e1e1c3c0c0401d0a44c44284c1c140c5040048033d24870f8486800587020509811009f91508000c1e09072001061306133226363036100408280c264010bc240c0c000c3c383c00042880067748d89080301900b8a0381810786593f0d4e093d3c803d3703183b640f292869e592824ad14693520215099a70d199748ac8c87f44a0981696a47070c0eb5694505408a281b071c90d8c03c5e9409c11994460d4119250254c72a0383259a4c2a63961270e246de94118f18a30c0a2d48a461371849c9456f1a8d3c720fa849410d89724e34e8c29a53b21e24e180a26896900c2d2108d200c133a8da52506f2c86865ec8a825ccb2493458fa37492302e8da4e4805825368e380eae2291c25755270282289db5022505294571ea52113f9ca523048828ac60ea4649454082644d38a3781849c8f4bf6a58645461820a40201042ae980acbac828e080410476c454354292080411a05f15221049a0804108bec21a3702c00029528618154b9258201046887a1488894080410c3c9e0005a1133801fd48492080411f4094080411a9e1067250296080411bc2c6180a328e00d7c3b6181263d069c080411c3070a309231300ac484848e0804105766145beb2c1450b521240201042aa9200)))

set_option maxHeartbeats 2000000 in
private def check_chunk_8 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨-1,-1,-1,1,1,-1,-1,-1,-1,1,1,1⟩]) certChunk_8 = true) :=
  ⟨by decide +kernel⟩

def certChunk_9 : PN :=
(PN.ec 5 (PN.ec 3072 (PN.w 0x16406010c58042c7010fd3d4958ca8c01f07ab80348a0016268287260814307c703c38340c04502432348e402083e40062c0e121e1c12180d23d8c1c7c04204828401c040c045021bda9b34029990d8994a2800e298b829988cd6ccd98215510e40005260031eb44020222a1002021438061402a060a0603161f001d00101001181304bd47600b01822fe0e6e1004202a220c64a61497542210009222c661080050a118888dc00600011e800718840f5bc9256128bdfc2074800065d538240a51c36268180040100298c3f937aa8201c7c2018581818081818383b398d8f250304d24fd627151bfb4fb4e1539fba063a3844a9dcd3872642ecd95018348b89f1341c2ee66d182a0c1200465c381dd2d6d1401e1baefb2a1d65ff7969c0c0bf42c5c2b2608956264230c070e2c700e708e95a80330fa7bb1d1896f26e6a0062c72f7444d287409fd68e0fc00914d1c0c5bd11de8a094fe46bad201929ca1af83a0e12067ed352c19a620c8960cbffe18d38a0c9916d9c1087a2e8a0183b8e0498a054916d18d280c7c07aa4870061cfe8ed3461490729a401a1b6b934e480638fab2282685b14c871381c446415a715856cbfd11351c1055a4f856500ad1211447061fb2b202280c4c2e6db281853e1a76a056094dd5544d060e18f2d215144bd968a4a3a8c049a706a8eb0d820514b870e98290080410aaa8e001bdccd68aa0070d90492080411f408e0804119d440ab5d029c104d1414040742030101451e889408041199e10ca81960a68201045f0a502010466686d95d40a68201045d0a0a88e5144a0104e08268a0a02020a205741363b8c2470402082bb48040208c555024b1db0534100822ea91c1008221a88cb86a0540209c104d14140404146a2a704134502a100c51261a234f3460a502010430f250201044a784269bbd829c104d140a8403144f2a3820104677111a9c40a7041345050101d080c0405147e21600) (PN.c 0x800001 (PN.w 0x101fcd4e5c045c840003d30d894489bf8b0d1a309c108d08a30388092d7f40331c3d201a400b6603d522121a868a12080e802c7c1f009384148dfd082800184c01085db816104da880200feccfe7000a85a80c1e43cc524cc089018d800f012016a08fa7ba3f89000722100fad0dc601174d5f050c150e1a0044148088a2fe485458ee00f21c00782610ae4424bdfd2828d0284400f80179c548ea39b9c8322031c001c08401c89276b7c7f1a79163a001b6415b9d290aa081c1d00402c00aa74461504860020e97c1d6c3c14694c6cd40bf800911b687b5a4002c0227211120a09dc43e24e2820d5a569c56bc7392d1c1c7a8e4560c3d57f8d28498cf04a08e0918a2806707375642300cdec6c845508d249a0da26edec700cc79629a7018ea2cbb4e4a0450126a09842b638c8418939849a82595bc5bb514d3bd0e3656503220c0d280eb5eda98e0c269808a0742cbc7da69419118ab1d0710255268a6ae68940a079b731a724041eec34f4d20ac6568e076e037cd440cbdc7b9a72699b4cf31d1c0a0aaa6a256084f98d44741f3931a723d0c309387835324900cacee48d4540a7c4419c01b1a14e1c0cf1196400c97b204d409af15549c408725a56c282f00294080410d3c900804118aa21e405029a0804117449c104d140a8403144986812fdd98294080410c3c9408041199e12cb79029a0804117c2901f4548924684151c41268a0a4205010150808281bf48040208c5551c4d8814d040208baa40a2829b57b05201008215551c000af9a0470100843ae904342d5ca051c100820aed2810082253c2d134a0538209a28150806289e547000201051c503a1018080a84041473d1600) (PN.w 0x174d5f050c150e1a004414800ca5d13bf95158f1d900d1601b4021048a858449c10cc10da00455554f0314ad94afab1d801b8480320dc01ff1407f353970117210000f4c3606f713f9215163b803c87001e0984057208148dfd082800184c01085db8db024b21c7e68ca74fe882498505809222276b7c7f1a79163a001b64150482514bf9a978b000b1a131c253903952824bdfd2828d0284400f80178297f4a4606e749e740efe0252523c4224751cdce4191018e000e04200282d4fe085858d200d218006c0c0831bda2180083a5f075b0f051a531b0dcad0486a1a2848203a00b1f07c0029e689d9e01bc618460a8987d4854837042602f0fe160c1a88303e4c4e2ec4a24a09cc20bfad38a3ea8d1da7158740ba9d0701bd74341a894291e8834b2b048de1f6289c082288b2806146fb4c22421882e688461218851a301c69a2a34d060ba9e98e27238786c831c0310a0df1a2701865960d51452d216029a8263b34443210604d0008e28258501b65d0e00c1d12e5959402f7d48b1280c2e909628a22a227890d201bcc7e65940eafeec7b4d2804140d8e160c15506938d067d94a05008cc94244e488d5b4e68e0619663a344e4d0463d2160e8e29925c34b03049714b2251c82cc2534d381fd7e468e3bc7e62280308ca6c3e270e4223c3b20060f59b00a2813545a34351471da78b6a915400f50b6c149040208fa048040208c55103672f30534100822e8944208e08081145c51938d0290080410baaa2505008270412c5020a24c345d8d1cc14a04020861e4a040208ccf0824dd430534100822f852010082315551b15a0534100822ea90435c0022051c100820aed403e0c5e2ec14d1414840a0202a10105037e9408041129e112f1c160a894140209c104b1408289e55114280209010380810514545119ec46914525a2af61240201042aaa402010452aa8233640a88a1401048081c040828aba6510039fa8151082382020451d1800))) (PN.ec 320 (PN.w 0x4214008a58d42aa8327a43010f84dd5120ddfc81ed80e004c174a22249e36641efe564670543478575048380318801632594f27731e42d2a6be363420364c2016301b00252f20d2007061d0c1b0c04100900c2f0d059001820c860d85040804819e7748a9c1a440788414d4c6018d7835e5492602e4afa0cfec05cf08c1e2918a0101201d031502100e11100f04309d65a56364e0c64168c000e090027c1a1902120919021f1804081611896fd03889009850b840400088905c329088858a9f491fca0708040906016084fec28c1a74600e4016424ae8730400046c18005008000c381c80283be98c40258c97979584013d119a077529bd5c0c2c8c884cf814602a003b6b4823f007e4634baac545ad0fa11ce2674b1a191a0e17382b0a138064a3003e4a28f03b00ce7a3a360b3f8400047c580040001c1c40245037aa31964f291099e969a0e5d5b18ca00c13d30aa89e469054f6d3c8497f13da79459f57d31c14663f9251082707c010847d332a05908a820a77b4e030eb5b9e6268a3b034834f0018330fa212839dc367b4d2806630afa261575ba4cb1f073fd0c869a70441d0aca4a013bea3783806123dc85c4803051c068a27264aaea4329247011526500c23a4970c2b26c66d3269e401245a251c795d3e6985251e92ec74721ca94a0983a6cdad3c7c10d0eac89a2a1a2444d3d324c0acda5018c459e0d09051224df594918bae9432b2836711568c061549ecc74555d3e31a383ebdd0c347031b3ce30e1c10dea70880182798e0689e9037794ed624868f93a4821a126430612382010415da6820104611741510198290080410aba94080411a9e12967c469d4008f80361258201046f09c8682b4ab99986047672998868233cf58694080410c3c9a0804118455056b4d6814522ae4661240201042aa8a00) (PN.ec 3072 (PN.c 0xa6a566 (PN.w 0x20081b080607060f000405042bb23c303e261e1e1a140030200048c480286418083c082c0020001495c8080100e808b800600058807dcb10f1f0404120c12010001041208e05021001818b83098305020382859bc820287c800c300c2c10283c1149081018f8a010c02038186048c02bb480c244444142c1458407080218e8809001820c800b8400030286be00880040c5c205c20001814243224410003e200018040e021c0a2408afa0d140b151b041d20141e14060454d08810f88078d0685000e008d2ad91f070a150f040d2018121a0688523ca00cff9949a9409d5c6d280c4d96c1a917a5412406045a5068e060aa8d8d34a3a39849c0609ecd4d413430c5b1908fa985a93899104649a589a85400e1b324564c9ecc2490305844d6543a652aa523fad62a4624665200fd54a510b181e84419137644a4413e8a4e4c924d514030257a4b23067cb452814d96f693936b36f4a00c1d9408c8018108d39a394a12d69387515e049a76e0053808c63c49a701bae229280d7812682da91892268201046117529c8290080410aba94080411a9e10ffb90296080411bc28d40d5020a48201047f023401c5ca380022b441248201047d054869f0482a408041047472a20b0d1028e080410576900804118aa2fa620a68201045d118514406d49a0804118455040f10490080410aaa661817af1258201046887817f0412502010430f1200) (PN.c 0x800004 (PN.c 0x5596aa (PN.w 0x26fe1a0ab00a5c00000cc425f764a805fca8081d11340089785597896ba9224a20ea6050012c00d08c08801bc9cbcf8450808000200a05a5845440eb0032c016620068de602235280047b3a19080b19004c1f040cd4512190c9700c0041e948db0937f31492f23451a2c002e001a803e1afe909400c8ebb86ac980020118585666961fc68ac880ccdb800f904f3103c10feac0cc84e1e009c4a644dbba1380224d71396f5400340e3329b31140c13aa3fb89d82004038818338a83445ad300600004c00e07d48535243c2cd4db004caee40072de7c47c5799185414c78ac6c00e9fc306be54413460591e7190838240091d0740c153c29f8400c12fbc3742b2646ea2f6543a10b922d40a46d18a58e838f6702b4a031b56899e14940666d8b4d4b0658beba27266e8fb4b50030e57df4a268a828cfbeb14060c8132d9581877335050a4844bf479a8150e2df4b532a24c68569c4d6bdcf2d38950f5143c060ec0d83450072407596a09a10607f244e291da21b69c3b588118d341c36552578a49c60cf46ca40e39a2dda6830dbffe310a018326bc2289c06137fb4144d2213531f69a48170eaad1c1c1c451a98a00c1e4ff974502b079d62062681859356331392836c8bda9a68dc9fc310ac74100412089c9a15935adc47030c2d54f6120320bf3a353036faea922299595f1882f17240201046aa8bc96640a994140209a2814080828ea24704020886e204881bb05481008237151c1008233b88141eccc152042682128101823f111c00129c6cc149040208fa032a2045c15b532828041345028101051a15511a31d61240201042aaa5820104688781f39059886b515e46618253dc161a502010430f29020104408e886c540a382010411da3800f83e48d4007eea9612a0201047b020a8853e39d828e08041057694080411a9e10f400c60a58201046f09400) (PN.w 0xa881d60065802cc400d1bcc370bcc8c2a0a63c56360074fe1845647821fd5819909c3c013894c85cc89bf8682ac0297000003310905d1492f23451a2c002e001a803e0da24700024a7e38d26c004012122d847d4cd5514200c0b4001455203d489c01126b89cb7aa001a071982797f163437252e121c05210e407c003793979f08a1010000401409515c801f005f254b0a00304331e80688b5a600c00009801c0fa90d99189a960e1e56d3932517549c4a11ca2502a2a22d2692160389340c25f87da501848f7032903add99239a17594d15815dd29958d6a61b24061aca9280305c3feb4e267fad90e81837edbb47350a728e0c163c7ed41341321f59b0c7a0780c112b89a683881a9134e4d0621fb6a652539a24e1d58ac9238382f16335007d92292381832fe7b3c18208256060d5b5ad4d3449958191833ed2091d0b50400d0ed1229281c3f51083ebe98940adb9d84563a09561ad380c1d0bb1a81491e3c8a01b0c6e4a606922982d400c117029a39499b2493418246e49ac4b040208d10f035388cc303156a0928100821879501008221ec00b2415008268a120508e502608128408420302010081250f61540402088fb02b9905406098281d2826b2061805090253023c607840a6a02ad1ec48e0804110dc40594502a4080411b8a82a20d835028e08041057799a04b920a68201045d0235012f88292080411fc08e00074d50292080411f408e0804119dc40563902a8285214268a128504c1025080d84060404143f112010082355456a841541429a8140409e204d14238a094203a1018181278ea240000669b80fa831095010082027d5190a6a05020268a11cf04a101e100e84060e020202991a155088e518515118995101a4c41a40201042aaa50201046a784290240a58201046f09a00)) (PN.w 0x8c512c7cecf8eca0de00018a1dc8410038207850a8004860486a0f3a8180c7c78100418341010243867d34ae84a83212024e682a76f70017245dd96c1dfc49fd9859a8a83da188d8789800287078d0b100e0703a94948a5fd490060c97c39004834e9c8410098c8f868e8d080f0b02839a2824680434541c7c603848301c3655428260e044002140e021218060dc9a01141d001d02130e1020020c24c511f178fbaa9150930038dc00292a104201a110b051106000d07132788d000f84010a068d03808683020eeda8005c5450608030242c080c59426641e324020303830262e3a2605bb243c3c143c0c10246018588018151e44538984f7465948e8332f534e250ae7036500d05f558d20a069864a67010584ad4135f57831a814d2008884625ff14500e0bae20d200cd8cbc5a3818f065db1d070d6bf869c3a1247f0d39348605ada9a80d1274b4e29041e5468e536b2b25007d7ed1252416a14bb47065d61816a00d255caed4d1d933149c944e5f94ca00d72bd48e0e6ff29eca8a11b1749c06563cc8d384080054a6942a23ded341cdb2fe1a994177e96b2818baff9108384b9e3b500334297d6503e0c0854c940c118d49a70382053fb4a0304545c36269c4aee2939301a4f05a6833083033482605735b6900c243d6ed6238201046771067f440a9021341094080c11f888e0804110dc422c2102a4080411b8a8aa0340d92380207ad41248201047d026820104611745d0e40a40201042aea9020104408e812a640a382010411d9ca88c73740a382010415da682010461154d5a5461452a4011c5154aed41a40201042aaa50201046a786489540a58201046f0998635ea549a080411941e27ee5188692ff241a502010430f1200))) (PN.c 0x800001 (PN.c 0x90000 (PN.w 0x292d667f154b1760000d72297f528a8a623a0260004c0058610180a412000809cc05c4a80108ad04dc09c351fbfac823403803898340a11d48f409fd51fd2801b854e9c709b83318aa19f259f00400c3e0ea14a38021201800d270002332b0f628cc41282da9ad27001006cae48c52436017c749c755968d5390c2276401001812f61af66c0090428e089b21b6d3d3a6a586843003309802f92c2b8b244fb00fe7400e876cc4065fc14307855c05468007c4cd0adc9107bb3980bf829e000ead36a8611f43471f041c041c0042328006831158fba3f92a78eb2210bb41a9a9920500c67ce8cd48088e3065900343378eb515022db1d6a4980bd31cd280e95ae7194019406e734e1d0c615d6560704e35ad300c33f349a7268d1f0334d45f0629c0683b080d488d36f248e070fdcbed489cb6ca3839b554930ac320dc9a713051ce43510374ed096a05021f5dcc700c441add95928a412f34e29096ca969a0d3408e2d41382a9e39a9148908e8948549cf4a44c20a1aec940cb8be6da71283cebb31d1504bfda694425037f2d351cc0534a20c553de4d45378a63cda8088b615210f54c1268a98b3bfb52184a5112895ca8ceb3504c3459c56a07e0c1e24e4c1ad66c68a302805349424b121ae4a040208d4f0f3e42814b040208de148d0825b6815250289413c509a504c08250a084103e382141b5a8e0017cf90292080411f40821a76fcd20a88b2f3412382010415d9851411d0e18290080410aaa721a6dd191d86276a1412502010430f0c00) (PN.w 0x1159066164348043340b7a3e0a62fe1c94ae52e6469ca0125018dee50c7e01bc3ce43d6000c560dc197a42e0ede1a62546650010034f808c7247523d027f547f4a006e153a104f1158fba3f92a78eb2210bb41a828ca985716489f601fce801d0ed9861274629a823224581c38006471012c452436017c749c755968d5390d4d3543aaa862a383c4018005469001b70a00800c097b0d7b360048214718d69110cbf940d140a1480270abd3ff91b6d3d3a6a58684300330980116f11107bb3980bf829e000ead368ac5e8dd64d49c28a0289870c11a00ca8a43e868e3e08380838008465002c7ea4b0d507f3d293f7800166c1104e7d01c00a06bd87bb9c002010a5837d4891403031f18e7135304945e5a9151134ba3200613bf5c5228a802cb8b7b138684c2bb1a5018c735e87134ec20a549c3ab0258acac0c3a3f5a88980612f2a2fc4e4dae743c6a0381d94acd380c3f31f528a42a23f590d1c0c303bc1289857594846d3899c80cada383cd6f0940a302d0d9908c0601eb32b25da2d1f69c525f8092d34188b315d68a09cfb8622c94842bae51958d09e5c632503c4028e69c4ab08648ca00c1b0183583a2aafcdb2c8415d512494420c932794510616f0ed6628a692dc3a231386418c74a438623a3ad34541d9913d8a49c08fbe84c2b281213e76a2561d42a1ec504c070b9e46281227f5e93933db1e9da6929e936135a94080411a9e121aab560a58201046f0a380019be798292080411f40821a10cb85682a208651d612382010415da402010462aa9368540a68201045d51c51456625598514563df98490080410aaa721a0fa487676181b486c612502010430f0c00)) (PN.w 0x2a801fa40e353f842bad12b5160fa00512d8d7874e8498dd4f9c0020a2802141a00040012103e0e0404146414042804182058208017c5400023640103c08221a082e31712404801410641864182040143feec8384890f8085828b0a010f028297c87c44705c242c24704014581019e140e2c00263e123a302c3028179da4707c0c541c18501c1008400828081850a8f0e8f8f07820d060ada03c34587c244c14706804800f894809001830b820c8200060486dc69021e1f0e17061500031e0b08a6020c083e28081c081a1620223537a47a7108c4329452aa7014a00e3192a5115390911c0185d6a91c1d1ce34564d3a2124d280edb1140c1852293018114259a8265f63689018d8fe4a08e414aa181508fbd280d04b7493d3893fc49c4d43912510652151268a88e529180d0c8849a95a9ba24c154677d1401e89088600c4fcf4a228946624e4d8a10d238188c6fc326032e2ad269c07b3e8aca2099c49c9874f32280611851270f882e8940a331114a096080084d44e071bd49e303756a512828b012800ba5289387469ca4240eb529280c4630fdaa4d040208ca2f49d90528100821979201008231554cec414d040208baa48040208c55165610534100822e89028b406544509c08290412020414515146cdd41240201042aa9d860122a49a080411941e1372721a0561918868303f422502010430f26a83acc8292080411f40900804114aaaa3420a88a13810520824040828aba4a040208d4f088810814b040208de1490d06d0081470402082bb510823820204517148108290080410baa9408041199e14c920a68201045f09600)))))

set_option maxHeartbeats 2000000 in
private def check_chunk_9 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩]) certChunk_9 = true) :=
  ⟨by decide +kernel⟩

def certChunk_10 : PN :=
(PN.c 0x656666 (PN.c 0xa66665 (PN.w 0x980060c84870b900301070260e10d120c0f1d0c1f180a0c080979024004101a0610003212081c03600709200b07190c071e171609a272163a20160c22240e181e402c0f89a000515040a1001061b0a07204f0214043a0c0840221432380e1876c44c2010445c00648028301822fd8868c8602840b8c02830b88103cb9150e1e1b1b051d201c021011049b90b8188088f8b85890e020c051d8105150901010d0a01000a102061b20e04380a2e3a0c12400e24220bbea010c02030d1f0e030512010005421826e83a68fca626fe72300a6803051b060108030813140320a252411cb02ec949474e11b1a06c411083954f09310c2c4940c8777e8ac9b37d54463e7ecea4c3240e29836224c225038289910035b1b8894034b6448e8031c530008531e5a50dccc7a89894a7ad4948e22e9a4b020cc8d96443e1a7c21807054a4b67c31e0252322d1d13120aeb28a48dd788d808241c1325100f10d261338d888a06f184a622341307d3b3449c8c1174a411a06b29c8e8a5ea4e2fdf2294743b04b0946f49283d994e88c182d532594908fd4c8fc75098a94a040208d4f08e846814b040208de164d009a90534100822ea980aa0b0414c142514120508e782b2812900602039e05dd80aa1a2414704020827f630c4801471414040602022101050eb6941c1a120a502010432f2028c77cfc000141345608041102aa83221a7020104155b0144800a382010413da086824f94822a09a89048e080410476845432f295440a921240201042aea68201046115475ab4c055125285440f82945444322240201042aaa586024b140a502010430f1800) (PN.c 0x96995a (PN.w 0xccb600b4194c88b558f5d875530809da8022434c038b42b9d10acc1454b1347641f4442193d018076023e2e703eae8e1224f40900223ac5102c6521289dc9fc34549437ea0992f0592029b8c02848cbfa19d911b2e302369307f4e2824263f2d324a48623af228f6f84d00040631c47514c45dc0a5b0109cb45600108740882c85440a28cdb00f64c3a1e0444c5c0441954b14e005de945370b786199527b2882310178fc03608d0e00ccd11d00cd9995a094a4c9ca099989f0e96200c8180402d713d060243570c738032502e0318e23d2c087594c5a523884fbcb281106a55251083d636b20061b5b92613032b01b2c18082e114103f8f8930b0115a4944d0cb5a25230ac3ba650321404a4a1d04550369e504aa8a2c251c028e591e24947161c744a200bb92cd20742f2c446394d3fa4f207b0f5118f879ec934f01114e9864a0eefe002c9891c79344a481b06247230c9f89638040cf016c600c131b65a6118361b23231476951110fa7a048944784c044c401dfb88c9486973944a00d84c86ca4a06654496325f18a1d18464d127a551e088988c1e8631918c4187a8601e4d26cd928f832b06b29265044d2594c757c91c4074ca69a60802fa0334d260f4d75622035d7624c0006ba7bce0e83853d6234e2cb6f29e583c56a6c9a080411845504f1ec60a40201042aaa7020104508ac64bb4a21a2c64d048e0804104769c08041142abd8dc1028e08041057694080411a9e104edef60a58201046f09d860992e40a502010430f2402010462aa84f7940a68201045d50c00) (PN.w 0x394133313e1d2c4019030080dd4690d971811b4983fa71412131f8ae568ccb600b4194c88b558f5d874cce34560c8052a008749052aebefe45652333b7c3f0c3d16197631802fd718116322a9929c03da5369a34859190c86c24dcc550210024d200245cea3344a48623af228f6f84d0004062f9a2494b114b5231423c0d211080cff41379f9137900982bb059e9a4018ce2880e5d4909d9c580dc2004008895442242c42a229a246f0012d4a2f1a1a1f191837302a04067f0e2a4e0691d009da8022434c038b42b9d10b6f8088c785895b489fd58b930c0ac281c79a10a869e2d0cb93f868e8b8a94d7e95d24014ce8d4a95000b46a01df9144494402540c9785250485106c94613ba93da610bd806db4f290bdec48a1493288fd932623062def46270183b871490941ef2ccd46884381899a4c260439c62e278105d82b710948c1fc0a1383a079fd0dcd2c0a1c68a5a84c402c058c844b29069f0142110f8ecdea340250511cc6520e095d7fcc470332bd63aa23a012e8e6b2607125db01e240005f5e7c3094864a5d79a6080200a7bb0947dcbe23d94119643a1b47230a8c139e120c059f00b2500b161902a0883022e84bf08c7c7d29d2289846e01a46d3102139c494847bfea6d3d09fc47430066cdec7cc2600079931e624133447ab31807d0095d6e278c085a223201f5b9a616523eba3372d081c828b75a784944e9ad511c40d7bea3b898001861f9d5358278201044597068393d8294080410cbc94080411a9e10739c8060296080411bc2a01f0a29ab60a502010432fa828c261e85a502010446685215b25849e080411346a21a2ca9de69c080411422b09c166612382010411da702010450aac17cdeb380a382010415da6820104611541c64fe18a5443c7510490080410aaa96080411a21e36ccee60a502010430f1000))) (PN.w 0x161e06120200000808082440127d20d0810111f0d15181c0c0e0f8ef20a1c042226083a401c2c082ae9a434746864206c1848704c800015d64020e2c060a3e180a341a181758040815040c200d0c170e0f000a32d04859003808b86028b0f890002f4083044402830207c1800142450610868906078e860f8c0506040485c2c81464702c4814300c107c68190708a4b190e8212610092028a48417d647e3212a4ac991e8b494426028a18111ecb5260014cf9eb1b015b4ad2594b64ae88c1b735048e0f51eaa4d4258d2704a6704601fd18444a01d2f5a4c105a3950f0e2099262506bb51a12bd49231465785118c0b3648f894920a60e8af72930b0bd4a69bb619252014d391711af892f2521324a472d8e21c1b27f95188c16414d340d3590c81acc8a930d43b4a50db3b968ac40f1d14400c089c78ca4a06a304824b70508454d5820a40201042aeb08a2700a68a08c20301016080828be94851a719051c100820aed68a80aa414d28260a128a04a1023100d840602038a1d712810082353c2381a2052c100823784e8a81425205201008215553410082357507124149040208fa863080591053410920847040608633410d04f4090057054504540b1c20d1c1008208ed9a80124412b040208d55589083f1051c100820ced0147a08414d28260a128a04a1023180c0406141d5a5071f94a586016304c000080694080410c3cc6183ff20a69e13050942823180e840602030a1964a8a82125a822a72f909341008211552810082293c3b38414d14260a0aca04a10241011840602039427c52810082333c2112414d141184060202c1010517c291a107d2c02b1b821118201085d5a400))

set_option maxHeartbeats 2000000 in
private def check_chunk_10 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨-1,-1,-1,1,1,1,1,1,1,-1,-1,-1⟩]) certChunk_10 = true) :=
  ⟨by decide +kernel⟩

def certChunk_11 : PN :=
(PN.ec 1088 (PN.ec 11 (PN.c 0xa956a9 (PN.w 0x340cbc195d29fe0074688010407a247642ee4cfee84c6408dcdfe4ec981cb45c0050c014d5fcb821c840a8c01c01b9c2698039b083ca12207180c403b447f3000261c3a92a6169a5ea66c7b000a025ee0bb247010d050b01d883d64017dfe5e0948a158bbf9529a60a16009f35c1117d450e1623804501152e7aff32425e8e0a76086416080a4b016ec4849d241508385c0850bcf20154495890d929c8d8814a1000ac01a312731310d0a1d803501294b7016a220624e44122f00d242d24e8147e47280c84800d32b02e08edc632047365f6d406c254589a7948d82f23504830ec446a40494c50ed3d351a955da78d85369d34d2804cd676a0520cc16cc680c6fd045a78216e432b52290513866520e5e57d8c6c5448884a04611aad6d345450abe1a481c61391b4b027d96b463c0705d024f1719600c6900f1ede80d24084b17f5a927ae2a2cb2b03c36475646044f6b62d3c8c49adb5a7a71fd35a34d076be100690057a8c98ca4543617d1a412c4ad893d3ce13bf1a91fa89fe93c7c716029a7a596d1dd32307191f9d69928100822cc3d0c4920540209e281108062865e4815d7b6a814704020823b48518d15e81470402082bb302ab6cb28c8a94aa8a0920100821555201008235554716920538100823aa928100822ac3c980f2053c1008218fac3421688240d0c7594000025d683540402081e15008278a0442018a2d34326a2a0528100822785301008235740712d20524100823e814c3008852046c100843d714c300d8fa053c5042101808088404147ac1600) (PN.w 0x45f51438588e01140454b9eb6d4547a247642ee4cfee84c6408dc4185229142b177f2a534c142c013e09a2a064e62621a143b006a025296e103cd21c0434142c07620f59005f7ffaea92985a697a99b1ec0028097b83bd96840c49c88245e01a485a49d0016fb059097a3829d821905820292c002309ab1a323e0b131a23360704377f755a50929074a65c24e27a7b0e6f7af149201066bb28a03631f6efcc5202b58401b610010e6d632914137535b39a5812fa9864d1341fe4123ca8a44637f92ed500d1c7160289e96caf3aacc3f150d516e656040978d07e54a454670cd348a0461fa63e5c50485995f7f227a71bf6d7b91240ac24f4958a49ee045874c5252abef0d69e52625a26fc504aaa653e6940e6311a29c4b035ea336c227a6bd4f287d12096f05a75a91fb62447b4f01367128b60d81276fcc3d1492bd915f59181108fc4df1201c10f75313ea78f94fe536d0680cee7204d8362a0fdcecb45019059e2d4a1291b1b094b490304c870a28a56073a25d7c4190213d54f8a118383ba1ee1134544bf3e8389e2e4364288c4d1a9355d969e463d091ba45029090faf762401021690da9d52291017e07e278d884aaadd19250201045987b5abda982a0104f140884031432f298634bbd40a78a08420301011080828f584a040208db0f297c3a305501008238792010082295542f8f54c14f040208aba4815840a29214641c1f6c2470402082bb4a040208ab0f24d55fb053c1008218f92010082355541ebfd4c14e040208eaa322a023d377313810082342ab73572302ac0beddb0d20100821555205608b344a4051c1008208ed40209e2811080628b4d0f27280b05281008227855a80197d7ec14f1c268a0aca04a0823040d8206810321820c1ea898080411aba08c0d5060a48201047d01800)) (PN.w 0x10984803f848b05bb00008a4bd91d633b0a0021782d071d0d80bc02750044285c5072169a60cee6302b3c2e11072b3725008050401e02c0aec04074daf0feba708c92138478f044584c819d1c600600989389eb89c85800cb802053f89333f21243d061c243780531d19290ea322aa60863e9a9cfeec0c7c2c8c0b61a071d147f074a13160f2505561932328ada34b644981e6cf267002504a1fc644888f5201c4d205d383b481340b8207a11a9430a93f9484120948cdad1a00f0b9751cbcad40dec8e290705097069e0ef1e6d6d4940203561a683aafdaab524e0fa22563406535436d34a025152da8240f48e63521a35e391183a8b81bb4f2d2334d1f90046b09200e6acdcda7a6a8946eb50230ce6d369e8a24082524c134f596985232c3f8d48708f2c450048f2878d3480462f79a60d8742fe352200937456a0420a0a8ac800c56ab21a90a83b1dfb4e29cef09148a827b61b23025c49de640048b19a2d2c0df39a1da804067bd9349033d995069e9c2ddf02d38fc822b4a44aa17a24f23102a8769e96adaa26d400c3c8ea1a8088550c7348025ce7ee64606087e50d386c9c1e4ad28100822ac3c78fca053c1008218f92147a385205614a3a091c100820aed68a8268920548209e284d141004074202943b5168a8096820548209e284d14100407420294395128100822ac341b172053c1008218e95a801c58a053c5040101808088404147e8260201046ae815a8b40a48201047d0240201046aaa9505440a70201047551c15422b4474540408cb61240201042aaa58601ebf40a90413c509a2820080e84052872e240ad62e140a382010411db070445ca80413c5022100c5169a1ca3b504940804113c294080411661e7248102a0104f140884031432f1a00)) (PN.c 0xa956a9 (PN.w 0x6737511b1f240336400c4a80068c50b2c929b0014c023802b8692028ec8a4d06ca40139fcd8014100d3c1491968a138e9e9f26a301c01d23d17f46146d060e6b56105a5c3e4372b6c860b26626a658510050384925fc4444cd0cbcc0a070a07162704922081070010b03f9623b0091de13f13750100724f32001a4c804da26e3ca4be004e56200003003238a45170e83f2493408624e09a783af58c23500320902369e400d37f8d300a23990d90012a88713504c39cfe46a09e8bd686d306064a655a7a743efd4b5025154fa9634064831c6c800c4453ed928187f1ccb512f0c09d250382e12865144a236504a0942ff1fcd306c6438cd8e0e2346089460fe3149206dfb132d381c4f53cd8d039848a3b4f23057e3c69a2a0fd74ad401d6b8739a7a5aa8314350183e0b12483e7cdf6b504d0d2571696076da49cc7879470a8a08ed6293c444f9fe99181854b6331a02524e3869a98398174d240a3aee218f0d035ca934a3378a4a03e108c0cd3d34c02125a683a38c3134803212b296b920100822955484112053c100822ae98342800415114280413c509a2849141184080203942e8d301008235740ff7720524100823e8180aa2f8414c0402084df4015b369c814704020823b4a040208830f4ee34814b04020861f6090a8a9054450a0104f14268a0842034101851652c02b06a2d02a250501827141345098281d080c50aaf4000026f0903421de820944100820785214745c5205613222091c100820aecc0aad351a322a261ae824804020855534d0275348c342f077a09281008227856c3061841510427841342096082b080a1065d60d0aaa9054410a0084d04248204085d2a48201046817d889040a602010422f9e00) (PN.c 0x900000 (PN.ec 2304 (PN.w 0x1fd9d8498007d3908013ce9d070154c27470ee2e2cfef824a8d02a187ba433975012d5621322c054a802aefd0e1f8f0a0e22be23943f85888e286834ac08400134483c38204600130f433001c000a4c2c8e16365272587f22087500346374003278180ad79108b9992000ab0c0332189a745013c140c2b00664f213e4f8049a7b208860e0e00105e80a8fe98103daea6f24547d071d3d805a15442d2846d39b10c2fb08f3ac000bc090104d118a42a0939b1344a030cfc2b52298e0742b4324035fc25a69e9c30fcf5c429200962d86a452091eedac200305e047ce27900fae12b531df6c04e69837216ebad353084fdade8a654ad9940d3d3078e56cc8a65208b3f69c4f4d15157d462910aab6d8352032adbd45a280f87df25b53380410cf6a4982fe2c4e44c02203358da28a783556e8f1341d05eaf408a0940840f0fc53141866896a448ab6a62d4c7c10182ed8a494f7c958d4c94e79671a61f84ce9031a07a94f656a098162ac0d44f21396273650060ac28a3c4e02161f3ae625039e36a64b14895a23639a7838a569aad1413c347b3e685252d5635ad3d2d65d6d5a51483b7232b1386c1a8be1948a8204bcb4f243d207a6a206135b6c34533bcef1d29901be9c9b6271450aa8e960a40201042eaa406c3f12a1828e08041047694080411b61e4baa102a2080411c3c901b05e48a60a382010415da50201044187860964d8296080410c3e61a1203b6c669a00cec9f61250201044f0a60201046ae808b6c1d8292080411f409e0804114545076778670554c37d298413c5020100c5184550654c261a40201042aa9000) (PN.ec 11 (PN.c 0x5659aa (PN.c 0x69a655 (PN.w 0x6267147f002c1c03000051362db260ca8664305e4ce63408fd0020b9a55415501021a742400457f7ee50208825a38384f00fe08be10dc2dd522c444c27051e773a062e207f60922a001c161e1b00764a00c6180b5e27215543a5e59727f2113157d27951042b9b9d0496c030830988270b2128ec9554480c21008cf8ec12004b9e494664058b086f4fe16021c56904504ed6c24006894b000419200493342c941c40fbd888a80fd151aed48309b08e1a78f02935da31480c651875b89e0e3a925bd4544f10d200d627a704098373150084ff293783a0f7b36e4c7408137e55089c0e26d9e8744f4dd5469f6ae7e6278a180748819f6a8464f43bed5150b0ce55ab0383909eef0ac08890aaa38987eac49a2003062f256a2801cf703434f1fbdceda63407dbf03cd48d1153b49e9e0f1075d42b031404ab2e1401085a2ab4a0710df7a622a0c1ac4e2b3f15521f1268a82b0dddd1484184023da4818aa778d71500c1f06a6989e78b4522522806162f6a43a0a655bfc53520835e82629262a46ecb543fab69d26a60378cb9114094b4e325a91a87634951485e19f9ab27925624b1a0204d6e3c629a8024a242713ce8282c75b157040208db6809881b30558100823b41281008236c3c176abcc151040208e1e4c040208d5d0036545b0524100823e8120562a6a22c14704020823b49040208d02f8510fa3053010082117d281008220c3c147770c14b04020861f322a03dd953302a8a6f4a3092010082155558100822825e35bc20540209e2828080f84041409fa40201046aaa83fe4e5829c080411d5490a3b83c5028e080410576745420b090290080410aba61a10a9adb669a00e76a761250201044f09800) (PN.w 0xe42aa874bcb2e4fe42262afba164c1950cc860bc99cc6811fa01c58b31e9612049b801384402726a1e10857373a092d80610613104e6fc28276b61200344a580020c90113a4ec9554480c21008cf8ec1200b2c8a8007058786c01d92803186136155415501021a742400457f7e05a25cfcf07a4210f23c00582afeb3c4b111309c1479dce818b881fc85c8220968e0e13c03f822f843722494a33202c58437a7f0b010e2b79f228fe9a7400427c660024bcb98cc46958102fd334713d389ffd818d018a491fb4a021f6c5b65004379e253070e97a06a80e3311ead4894ab9085a703b2f9be3544f65b16663a0e2adaf6c941cd96571a8128334f0b4f0d0582cd6a40608a3a4f4521d2e03436a806ba8750d281c19a6c5aa2977b8493530f823d9a481e201f8315020b65136300e3d666ed345469f009a78f114875b4f4f3e89e36400618785ad4d409187bd9581edb8813535246a2f46a804eceee4d3c1e4c7d3da68391dd4f3524f4b37df6a006643b20d49305fed7d8e810b4937b1a020f42a87e20ac251032c403e6987e5821a4f4d47a9a664a040b234cd3c5465d6f9a78f842cc535a94080411061e2cac90296080410c3e92080411a05f400f902980804108be98080411aba0340ad0292080411f4090a31ff89028e08041057669a0b033502940804113c290080411aaaa427ed029c080411d54ac080411412f85320a80413c5050101f08082813f4b0c1f4368156040208ed84a040208db0f2290e8151040208e1e322a0d47a8c0ab942f20920100821555205700c2a051c1008208ed2c203ce4a0558100823b415020a0184f28158a09420421020040f8407810340828a146c0060f9211402a9f480c07a42861051d222b8201043681a00)) (PN.w 0x121fc6db000dc7908f49094a5908a1c7a62ce7cfe800018f0dc0b64f51814f4fd31fd7800a8a8187dc8d33a2870001a3328027a9407c02d852520b13598c401743e001a491171d02800d1c9f001a10bf95f114383e13001e4f580054217f7c1482909a801d3aa1000d401e07017f4021570034412600104c641c3225480893e845a781888535b20031156186a804163fbad44083ce2d9a581821f2d3480793ba9250384023cb1807064ec56a4420a120cd500c2f7a05a79f44b15418236ad10014c1c28740830cf4a6a527d9a544f0994f06a87f0b85341c1b815da7a57916c94130275da1a68ac8d4a9240c197ed18d0382baa7b1a0286e9d280a89c4a94944118051a90190cd44b4f4d06c1026a49978aea4f4e0d3a2a64a0e09ebc2d413c23b8d9a7a7823a4d350256553d0d81094be9241c33c975a9278c6293350070bbe346a89a2c90a4f4507895268185745ab5494080411061e059ad0296080410c3e90a330e20a382010415dab02010443b4069882a8104f28268a0804030101451da298080411aba0079d10292080411f4069a016e9d02940804113c2902b0eed1028e08041047692080411a05f0d2a502980804108be645450320a40201042aea50201046d878349240a882010470f2b02010457b4073482a6084f2c26861283040181f040e820701030102481de0900804110aaa05320aa04140209e284e14268a128503142aad581008231da0108414f1410040602022101051fa0605561f264540667d0490080410aaaa8104f28268a0804030101451012e439281050442802b06721ab020104097a40201046aaa8202f40a70201047551e00)) (PN.w 0x179fd50e4113125600104ddb010774a080680e0074fe48005820ee21b720b536503066e11111239806cb972209d00ba26062e4e00602c9ef3e5fc70896d049c85a080e0887900ce46072443a00284a06243b004b5444e5fccc3c005d8084513db9e030cf40c6e2056762c1442587b00086ae4cc29fc3965d134b0116051e0389c47e780e47008c8aa460b62c3e0914a1c3f1e141c457c47287f0b11206a53f91043a801a31ba00193c0c0dbfa8c5144cd400a03048d1d60088f54b48300a7bf840b9d1e0e251a05026871583821647354207d338b6a03a2f8412d413492a66da8254f85c53544b1551a16a8933bc2a6d30444d1521900106f01adf13475bdbc25a5038db5bfab13d382574f658a8384f88ccd5084bb64f1a827594579353508862f16400611086fb4230708744d6e2a239c7b1eb4f2164a37d6a83e628f86d240f095025a9940ace22b4c1b04d2bf4e268387bc57431509c309669a812f9822a352020f898f922a1207c92134f1ac56daf696062b7ee0c44e024bacad6a49ed0286cd453c16be4d589e9a1596dd1c4e3fdd53d27838950d7fb1413c23a139b8340418d8d574524c052bf6d6280394fde335318444faf6920e2fa6f87c521d0453d63e2901983a995314896d50139a80185eb9251134a1e26fbda82602b9d7b318a502010441878309eed8296080410c3e92080411a05f0a090660a602010422f9915081f21d8290080410aaa90080411aaaa0a27e860a7020104755260201046ae8058d46d8292080411f40902b08eed060a382010411da428c61a840a382010415d9d1525ce240a40201042aea50201046d87834d06d82a2080411c3c69a0260a1a60a50201044f0a5842a0a740aa0413c509a2820080e84052872a1600))) (PN.c 0xaa6555 (PN.w 0x750e034f00103342720a802a376710fb68520948b881a222ac0063279267f0317001520080461500e06b5d19a9a48200048f0a1c009240107d098ca899ac009196009011384440ef478100c84a84ea8fe100a02522b24a1a4f370b00161b1d184480540b4411cbfa283800c990f3413a73d15d1a885fce43800cd704c00ed219180fed00e720068cacc5c8c0c4c5eb62637f2733001b22781667266655322d2c0e873d49a903bb02398308c1c549309a908e05ce53211b041bbd6a46009bbccd4d430ddc15a69d99996944fdc37b4a2074888c4d413c2666cd68a03e88252ed34544aaeb1a92102adbcb1a020a9743f22481968800990941c30830e089c040847fb641a03bacbfe69e3432d402d3d2c119cb388920eb06a50f44c1b8c815869e4609cd5b9c48030f66a892299f9582e9488cae4e7d900102955e011341c1f2b34084007235d8ad4094d3545da7a6836e7c2b130fc10c3b9a9169ff568601fb530c9a790327b3eb4f4e1893cf0226a12e59e949203be96fa8a69bd1ab18d4c62c10841a69435e57035219af35606a29bac223ad486012dd0d38340e9f493ed35301644ea38a09819c4633c6098080411aba0192d9960a48201047d01a6806047f198685be3141250201044f0a40201046aaa83f9115829c080411d54901b0aa5916902b0af0d3612382010411da5020104418785134998296080410c3e94080411b61eb590902a2080411c3c9c080411a155bbb45181544ab2858490080410aaa92080411a05f135f3860a602010422f9000) (PN.w 0x750e034f00103342720a802a0422931951335801232c012022708c1614d39500b0329528013284175066272fe8a0e0032643cd04e9cf52e25ac9d240c0044982d58b1a202180b4a0109d801f38aa00401d272fa95d56033f003e7f7a135a0b263562fed00e720068cacc5c8c0c4c08ce2637f2733001b2278166726661e52fef658c404a4861a020e3c7019647db42904a45c40d1115600324c898af85818015a5300dbfa9931791189c05045ef2c680c714625a992251f28681c469319a58199a0a4b1b07eedd5268eb48c49413d9de2b59001236fdab4d4c27667469a0e643d14d306016d8b9a503a9ed24b4d15ef1e127a596b51834f2005502c69e34255f3ed241c273725989a500a4890d240efb3c91a98f0624da34f075025bb69006a78db2d306c5c4ad1900186bd5fb501f0b6e8469a1e7038a230724e5276a42256c726d3c0c48ec85a60c85695ab4f4e8535b36a004529286c941cccb1518d0115efa1b504c4d65e36a491068380d409417aedda7a6ab8bc2352230e31a06a4301decc6d481c365edfa8a09a11a254d5a50201045586ac68829e080410c7469a0be0cd02940804113c2c00017320a98201047a0315130f082a6080411e98900804118aaaf0820a98a140209e2825080d0405285d532700115240a98201047e425020104418794f3a40a582010430fa5820104665816c882a6084f04250203045b030000127e40a782010411d3151144882a6080411e88c00015720a782010411f250201046d878f42940a882010470f240acd75f4721a396e92406c5c0a41a382010411da40201046aaa92b4940a7020104755191508ee2460557da250490080410aaa92080411a05f5e70d02980804108be98080411aba08d14d1aa80370041248201047d02200)))))

set_option maxHeartbeats 2000000 in
private def check_chunk_11 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩, ⟨-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩]) certChunk_11 = true) :=
  ⟨by decide +kernel⟩

def certChunk_12 : PN :=
(PN.c 0x56999a (PN.c 0x80400 (PN.c 0x9a5a59 (PN.w 0x138016150db9852ebb09c00729bea8284c71fc200c49280858688de54047e96a6b45c0a641e42321f00447fa46305810247d5c7f3649077f70885139318823f952a9625070aa502693bb7d27273c306926171a11806663821028c123f8f8d17b80624181d831ad534d45396a26353651202b0a807f3990887868c03038309850284105aa749859c6c0600342c5844d181e827624a23418febe2a7ef8cc9c180536b720d13130620080406150a0a180f192b60aa64e1500206014d2120a80294e24d3f3f2a0e181908001a248007ad3163a825300e81e28be52360ed08d88a050205170f18172003180c0427326c6ba968a0e28323c3c30008d0158aba229403396e14c940cb1822cd8a438199cd5144703d06b6f162a8b036f14e5134a8836121d846020ea9919c5204fcf3200e292893c98321148908d3eba38a6503df1008c54165247cc622303a3e9a3a3150642b19a2b8a4622d2fa2d1c1c7e60c5188c49a66bf2c9420530644384a480dc03994251a7dcdbb69432c165f8c941037bb0e38aa3a11ff73342a25046cd292158182915d4425512a1652d43e28a22230143512828ae0fbe141283026d07090896ea951aa11830824c7154227d28ddc8944698e90ec906152b305a523850bbbdf1440d2ea55198a2341debbcc42b1dfd2419656545f39273c55011caa473a25158abe9f411511c1d22575836021ab9b0c45694080411061e3f084d60a582010430fa9020104675526784e182a6080411ea890080411aaaa304e5c60a702010475529820104642aca3cde1a828c9607d984a4080410556a20804115fc00b313060a48201047f02aa818db8cda60201046ae808810a98492080411f41501f36cec660a882010401fa9820104646ac160461680a90201041d5ab800be8eb582a6080411ca892080411505fc3bec060a882010403fa428c3f123182940804113c6a40804110554175a3869c080411a155048596920490080410aaa92080411a05f3a947360a602010422f9a00) (PN.w 0x28c123f8f8d17b80624181d831d287c782055fc610cc14858004a3e8bf8f1998171388810596052110d11d412980740f145f291b07684a12102a1a2c400e38262e1e16213020051f373980457249202d184bd24e403c3e86ecfe02c0420ea02fc4d0b029d884cc85fcc028102476882a9938540081805348482a007014d45396a26353651202b0a803d222216221c00181608000c0840a44f21f2e0a027f0331045c04080812e23e282456fe5a0430d81e0810bbe4b4fd3d2010484834445c560247497011b138d3dc01a932388a8a0c91e4a0e459e46d488c767899a5140293f3353033a92816a40e08873cd5528139125aa2887d1a2352046a607569a0e0cb40cd5058eed9f994129f9d69541d5483858c038e28d2b512a16edfb69a065b01acd48902a3a31a88c620de9446be02149a54159262d506c89d301a7945a7f88940c49734a4383a8fdad51246769d1a7950460e2b251c50a452303838f95b5554158ab96a846203158d451e8e0a8a51bbdba355030e27046a454232d3ed201e7ad341a50604d1c5b2b03d875246a4a295c2dad44a0ddbbb5a525073e55b555204c549638040f6998d34a01279bdaaa78aa4d435230060912a0c848cfcb5a92080411a05f15b4902980804108be92080411505f683d902a20804100fea40804119d543901d02a6080411ea890080411aaaa26fa9029c080411d54802b0d5d1028e080410476a608041191abf4b8d02a408041075681a10a35d02940804113c28aa047fd5260201046ae80c48c41248201047d027800d9d34a40804119c54a24212982010472a3028c48dc4a608041190ab18a11300ac3c2e41a9020104155a702010468557042e40a40201042aaa502010441878e52640a582010430f9800)) (PN.c 0x80001 (PN.w 0x11458b4f5fc10add0e9605860db1142c3628fe163c14d0167c4c6636caa000b1006181f161f0a1314004522110879d1d853fa20baf0aab0e9e0e483c2c447e009cd891ac28502e99c9d98000e229b3f95029b000c087529a10d0184f6015d60805914421ecb2bfb0371a0bab8985970cb61a592f1b695e1b2c15130f081980155b10791833f8d8801be02af1f0d8666084c301514adc17600a5581837f489383053b1232c03aad119f268355c862aa302d9cab912926d6b1c5a88191f5d887150ab3fc699a50102735fa5148108117b7183830796388d501c54927958a8300cee0664551b062f70ce250197a918b2a078bd5c065004dbba94d51304ef572a88c060cab4bfc2503418bd86a200332c9cd54a8206697d8a89408498c3c52510f15d0ea2888299ee73554a0a38c5d22504022ae0a307009ff546da8840664e9cb15148458874f8a2302ddbb6d4928124f7ff856063af535a42a2531d7ee6a8064a7d43141d1d17e25a630061b975d4c544812e2153e12820db4eab2b07a49ea26aa8eefcb52d2868bf2919a8a5071f626b144a025fd5f083a072aa9a2d441c5251fd6894947d4b82d482015336b68a8514defecd5144242c5b68a4620b6978d7a70201046855461ec1d8290080410aaa92080411a05f064e4e60a602010422fa58201044278035a7c582940804113c292080411505f154dcb60a882010403fa9820104646ac516a2182a4080410756a40804119d54c4a4902a6080411ea890080411aaaa10476660a7020104755260201046ae80319c95a6a83f74641248201047d05407f92844402b089ef96c000265d506a208041007eae0004c3f669e00ee26d290201046715011c90986a6080411ca880a330e9d02a208041017e94080411061e04851760a582010430f9800) (PN.w 0x45162d3d7f042b743a58161807dd10b0d8a3f858f0534059f1319824808dc905dc8fc1049a6002c586ca1895a093a80b080725832081c0215124747704564b80072f14225f4b42224a0cfe2e1806f00ed09c3e13a4ecc0007114d9fca814d8006021d8466581e0aa6fe5c00ec04140272a4b995fda96df1785decc94cc07c090879d1d853fa20baf0aab0ec55914a206d0c404d441cad05d98e0c49f56928d433f84aaa4a73510d48a811b77da902276b03b540705b5533e290e0b31bf354186416216aa9d9af98cd55285cf405aaa78e21fd32507191d626560fcf6ed6d29282deea1a928ad4857b46071ee2526a220318f6cd1c0cd9a141aa80820e5f1f0700848acfd958e881f3ab54523fa7fc6a254336462d4c0cfd6d91a98e0262e6b511a1815de65607f4592ed546861c975aaa61285a4b180358bb7a6a462ea0022a2533d69268193e343b55210aca796a4502d312ed4528d019c5aa8e8d6afbb51282262f76483e1fbe2512e2a62a23013e94ed34a82abbf1a50099db53354510438870e2e4e040208d0aae6870814804020855549040208d02f833a8814c04020845f4aa20d790520100821755201008221554f4f820548100822aad24100822a0bebc8ba05441008201fd4c1008232356bfdf20548100820ead4810082338a8775d2054c1008239512010082355551367a0538100823aa92c10082213c05368264e0034828a3422f58a0d28100822785154035f9a4c040208d5d00a2d68249040208fa04f040208811d0d022814704020823b60158aaa8815104020803f4a040208830f15b3c814b04020861f4a040208ab0f164268155082882020431f1c00))) (PN.w 0xe0030163e00022610142c1217c434546c18080030180c200080ae488898781090301010381041004fb081c605448207c14542c70280c3a490128b8a362483c032a10088940182c3824803c4824081c40242c880048b90020304078783898c0333c921fcd04455896d20a03d6011501600083a0e1c224000100c10faa4242834207c1034282038042019394121e2e401c0614260a0808341a64244c5478200c406404140c81ce082858408810f8c018d030e0289e90815050e180f201b030b0408069450b808a82838d0d90058a040e06511ea4a3f761a4a362732a48e0aea60d44d6890a99f02cea88c618c7d458564424e860398a89630614d464af7d262107a94c162b18d140114b0a944a23fd14a4359c132251c1e5192383adbf0934aa59c448e0611e6f6d49101b7c4560637415ed286540744843a744548a843494a20614856ed451edee244a08aca54ce2a1c95128ba6a948706578472301985448e423849a36549da511672d091a15bdd146900804110aaa56120a9020104555a2a80159640a48201047d02028c201640a9020104155b028c80c82940804113c692080411505f08bd102a20804100fe9e080411023a081e1240af238848e080410476502b08409280201044c68c203341298201040d5b051466c82940804113caa40804110d5449a20958201046aad407c101640a882010401fa0074dc88290080410aba76187a12a60804113e542e3212802010472e240201046aaa8142e40a7020104755310704e882a0080411db8c01f1e22c6180e9294080411061ea1e21a582010430fa4486ff482a208041027ea4080411055404d7927020104685542b9841240201042aa9c68423ae4c9a01db2c9c015121a50201044f0a400))

set_option maxHeartbeats 2000000 in
private def check_chunk_12 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨-1,-1,1,1,1,-1,1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩, ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,-1⟩]) certChunk_12 = true) :=
  ⟨by decide +kernel⟩

def certChunk_13 : PN :=
(PN.c 0x801 (PN.c 0x200001 (PN.c 0x56a956 (PN.c 0x840000 (PN.c 0xa965a5 (PN.w 0xa80058389870f8b030b030e16e7e820000418246844086c147c40311b40e140602082e0c083c24402a195f207100f04170c1f12081808044b6b905378b920e98c028af9491ab2949195339113603581c128074272892209a5e501e2ec076ce3efee5f87f46101201041615181b1b1214c20e081426001602282824402e1e56a0b09110913141d2003200e14d13218061e40001404321e12121c1579a80216f220c0b0d151044660f0e12320afe84142038662088d83c3cc44c10507c34342c5860286014c25e4395d283a1b35aa270866e2b57072e7d886ac9c0abeb4d5d3b496644a0f9b2a228031d1df56a40635b3b4d240c10cb3d58300f8654a4d03230ee46ae9eebcf2535116366b6a6307907c2d4547bab84ac94a970aed581e2e4771a90e82fbe3351250e1d5e6ae3a0b6d84d5133622061aa250313243534a5e49846aea28ee662d200c40b2a5a881822d0abd159459f7ed5aa278684f0b520707b1da6a25017acf4d5c942746bda925063f3835306e3c7ee6a80e0a01f1c40c07224ccc6a8a2c5694cc741c364121aa12db0b495c0cb118c1aba682de70356535f89c06a65474106ed59301aade191038715c9b5890a35ab20a882010405fa882010457f002cd740a48201047f02382010453511120c40a90201046aa1c0acc9e35501f7298904a208041007e94080411b61e0fa2902aa080411c3c92080411505f3c37502a20804100feaa080411b1e1ec11102940804113c2a20804115f80178511ea8167c6498080411aba00bba10692080411f4092080411a05f8d75d02980804108be90080411aaaa41e95029c080411d54761819f551f8004d6e412802010472e270201046855484cb40a40201042aaa80201045068c1d7840ab8201040d99a00) (PN.w 0x3040a900686048b8383848a045b494011cc547c1c3a0011e9e9cc42c838807820b860f89040c04022338687428c4748cd4920040e200f43489a93a23f81bf0a26098286010f910c030f20000a02190f09090e10505030103028a8b0f860a808d8b195f083c040c4c300804802878583c6ffd4061c2c1e023e100a400e2c2a362520b09110913141d2003200e1426d350a564c4baff16aca674d842d5874459de5928d027534b524e355b5a6a80fcd5ea8d5d53b2d149433a14e24d031b47816440e527488d281d6fa7e5a401a54428b180719cf8069836ce502571ac75e52b841e2fc5b18030e69146a25421e6f8d4c0dd6b9d1a9252b6707b57563e0fa26a23626c5256250d69e36a6941d93d2c741ce3a469ab03d86c95b56512c4c0e63a3ad2aba544cecc4d16a8a3e1e162d4ca91a6a39aba20c8e88940c2c1a6da881acd4253514442b110e8e7460c9489422e69da98c0cbd9db57470f13936a830a17c84d5d493c44eda9140ff79db54252e99976ac501e5a46d5928ffa91da894028ecbb49032646cc6a43ac1aaa1b1828371314e040208d0aabf8d6814804020855557000b8c49301008235740a6d524d500e0ea8349040208fa048040208d5552b60c814e040208eaa49040208d02fa6512814c04020845f55040208d8f0c4060814a0402089e1a80f93512940561dbb209441008200fd281008220c3c15ad2052c10082187d44100822bf80513520524100823f814810082285561d45a051c100820aed281008236c3c39ec2055410082387941462174a05441008202fd24100822a0bf1dbda05441008201fd50209c080811b55416481238201045351153e941290201046aa1a00)) (PN.w 0x5e3170772260050b7f1b4d13b082080a0a28061c0e2a361e364077a72443636252f533f0080122041dde25c6c4008fe2aea666c620e9128a42c3c3072018db05c586c40f41f9a4d04f00ea38be2c0a78160ca2183720d7f13185223543f213f157a23c890a0402ae8d8990a7172f40248554e89438ac681a000804f410fc52544b43fa13c9507011c29ac0b16a88107100f04170c1f120818080434da915209710842f0914a499bf9a043ae83c24187c0814147038486010264e416101e022a183e3014381c14ad1228034442c062411754f51613504cf1021e932887c0009223850d8e0279688d94749601616908c5383c741ae3445100bfbca4018369a1090a40d8d437da98c02c766e1074641be339a99fa7486944201b70c6c8ac7f8887a46070a43115010758dbb181880d0ed6a8a245a5c4fc512a165f976a80e975927e4460311f8566320c45a02531df873b4654521ebdead595020395518a43b1da125328d9431565235f734a510c5eb3476885246bf222070a8682ba29832e922bcb09464108e59a9142705a6b544863bd126a654080487ac471d1b24b46a40c4c6af26c5608471e6d7e2b0d9521943544c22016392248196325b331448c114af338a68c9217e6d5860b8fab5a8808ebab67311c08b94515aa269d1e1ab53010ca30f5a2b49040208d02f90ba77b053010082117d48a827472054010082397144100822bf8038e2f2c149040208fe04a040208db0f243428155040208e1e52040208a15582566bb051c100820aed24100822a0be25dbc6c15104020807f5051848729b05441008202fea03f025e25015abb909441008200fd50209c080811b55480fb102a4080411aa8a4080411b2ab95bbd02a8104e040408aab55040208d8f08d7c04b0528100822785301008221740a3d520550209208081174298080411aba0102e106a20804115f8005c40c61248201047d01a00)) (PN.w 0x283870f8508820509051001f1610d01010118200d0c1d020f0e23020a1c0e082a303e1c0e1c1211b3e4381c24583870041c7c1c5c10eb883840b8c0d8f0f820585088d1a41130808191b031f16141416108c52080e263c402c00122a08120cf344440c007420201c801868600d3ec82058e0f8d02090308878185ae890904020f041308081c0a200bf9021a2c04023e0436141c1012101ca44c283c247c206c8050805022ef48c8300098309870710060d048f1101041308032017140f180302f00e48030c97a56a63b4bee25452055a006a43afcd7a53250957923929145489421b62d452076e75a513550e28c0e096d16d509449a04a45a3024881c175509aa03914f5c351088d8dd2995027996b51239b80d289859f152390b12320612332533c046512a2726a118073eea928968619544c0c5a7e6a255425ca49031ee59764a0f352ea5137da02a8a21ca54ed4c189c34459f48040208d55504bb4814e040208eaa455026610524100823e81481008228556105e2051c100820aed24100822a0be1038205441008201fd828a408414804020855d4f040208811d0389051c1008208ed44100822bf8011ad20524100823f8150209c080811b55419128e0804114d44f1421290201046aa24685b0c82a208041037f501f0782d02a208041007ff0000709558684960d47060a4a582010440780134f422a8201040f0a48201046817c585e40a602010422fa38009b882a0080411cb881a1cee29608041109e0ec2271a1f1d21a50201044f09c00)) (PN.c 0x56a95a (PN.c 0x5666aa (PN.c 0x99995a (PN.w 0xbc1971fc6c6c68a8889c340c1bc8a9a858992820ebd2440008982111708687f1f450a1e301d140d1a421a88fee47280c21e663c386c13c445fc510540c4d84c3c6d89b05ec8bbf898cb00eaf048882301d02e12769271f1623100c0112807211d202523218320e46c07d001c3ab8041f00092b2923626280183109826a9e563e10000c10360ec5001484ad1cb18c947c26013968581028883a50a843b8bbf9e1a2711028c91287d18067c1580110e0e0d2506e2351c951b424943608a1aed282217164a63a30b8a5328750612b14590109506c204969ab1e8a69511b136dd29831b95b5353220857d56a210439500d588e9c8c4ac37abf7a260777f412b1b12e91807fe5650c81aad1471d2ce352b1a94c11d08627e12891e3e7094d1d0d374a6469af72534695fa9299502ae52b541853e652514200288881de0004a8441a91ecd28fc2d4a511021281b540925c89a6ae5c4264948c211b4a40c2be2b0d4c6c1f10499a148c13260201046ae83b348292080411f408e0804115dc423620ab84158204a080c21bc894080411b61c6dc20aa82010470e30a8820a408041142ab0a315048e080410576a20804115fc01d7410292080411fc0ac080411a15d49020a40201042aea48201045417f3bc82a20804100fec0008002ae0856042382030431c2b0201046855d9988290080410aae94080411061e065450296080410c3e92080411a05f0cc5902980804108beaa080411b1e3109b902940804113c68e0804114d440609d25150c8c84a4080411aa884541b12841c3102ac080411a15c94321ab8201042ae1c00) (PN.c 0x9a9959 (PN.w 0x1ea2389e04ca1404541700a85d4220906707f2939002a5a21150f4d7010ac0010234b1ad813e03150ba7052815fc3c64f81cd804940919481074158395b7c01b1a069caa8310360a9d880835c9fc087c586838a43c4e153347670363efe10def458d024017f6a23e5d60477236205015487f57195051e8d08a58c400c04b8958d11581cea003c69c96dccf4f4c8004408728c41cfe98ca8042b41c0a2650215b4d22d13430b3d36557816801022e6ce10eb33fc01d80ac8c81951b0c044bc8a8a44c703d48ed782200cc9c467845efe3cba54a270404c1accc5aa8321c4f0e06665b587f026d5a529edbd0e3f8081a601a10588850e1410c6688aa1505b5f76b1481818ebf6e46a88de375b5b551b4cebbc64a4676124cd50ff3946e1ab140d0644e514c88cb95a7f8a6541fececd453061363ae5f4aa68c16d8cd9c523fe5f592a04828d32966d4a182763362a2214835e3734a3f81152f64c0e200d446c190313cc9b9e2a130649cd671506cec134fa8a8446c7b62645347112a80a629940a4da8bb0941f327595ab0b0897a86b14422ffc21288520635a086d454291a314f3a298c05e1cfdd1602015c5ce6ca9284320626091586d7537d268300e1582766c48034933c13a1103899e881b11c0ce9803d888e3aaf0e02d506178a783a88e4a0ec2026c531b2472151e291405967e3d1448c32084278544a0cdeb71c5694080411061e2fb59060a582010430fa8684157ea182940804113c298080411aba045b7bd60a48201047d02b8201046d551fc539982a4080411aa8a20804115fc005e96c720292080411fc0a408041142ab3b8ece60a382010415da382010457710272ae582a8104a040408de45704020882ae67712ab052010082157560100822174475826cc157040208ba35408250202045486c30fdad828e080410476a0a314de1960a882010405fa48201045417d56a8a582a20804100feaa080411b1e3e3386160a50201044f1ab80095c241a50201046d87029b27d84aa080411c3892080411a05fa8c9b960a602010422f9e00) (PN.w 0xece06c7dfc21bde8b1a0480022168582bf878c9f039b009281232903ae6b3027f3e61361d501a020b24200d5c90e3f8081a601a10588850e1464944808c8b8750544b422001c042d9e8f432441212c27292ad00bc202fbc95a1c4f0e06665b587f026d5a521eb490216a29d118216a31740060154c44854d45c4c9c704de0820014661a6141cfe98ca8042b41c0a2650200f2f2ac2419c1fca4e400a96884543c92354244b00f60092442cbc420e36e0d2a18a6206f322cc942186b95e9894444671476c22072afbf93e2a1168e1354f1607483311da51411928e7514c94506ba1ab0b0239a9111442012fa5b48e9303934cccb712821913a807894365f5aa0445347199614462c12c29a93b583104c3b86b09c3cb154d2860457fd4a8a810b0c11104581014aacc6a83154b67ad4c1825e5b1806a991648e10d714ca940d613b8a836869dfd4451236130cce22c061d8324b512907bef4ba29a379ed973190355fb18d2251f8e49763543f7628c56a636a2788a8c53180d82515e2b152cdb3eb560379e837922a0483b492912d561b42cea8ae2b040271b92b4d52060557fff76a8e4a10840a24531d06b9f86a2a4a040208830f17e4313052c10082187d24100822a0bea912e2c15104020807f5090e4c9056010a208480406081374c0402088dd00acb9530560100822e895410082363c6089a291c052810082278d48100822855707032cc1470402082bb4c040208d5d03cc0efb0524100823e812410082340be7fab16c14c04020845f47040208aee2060102305502094080811bc894080411b61e0e318360aa82010470f23820104535106e8745ab8201046d553f8a341290201046aa2407c89151d82a208041017ea20804115fc006b5595e0292080411fc0ae080411055cdcdb2d60a40201042aeab0201045455c5611b182b0085104240203040bba780015fc95ac0215020a6105104250205046d9701d7fd5a515324fc41a802010472e2000))) (PN.w 0x240c707c141c047840381c2c1cd040e043c6643001e8004ce2e1e10843c401c080c54383c28387c401b33404064036122204101c0e0206367f20f464418800647190521404b2ad2003e06021800200408001020396fa051f10111e071e04060500061d7fd0a1001900301038e838588898c2aa8440c24240c341c60408078041239500961c901a0c0286309a400454c42c08687c145c0818301c38083abd43e060c060e40181c1c06160a156ba189e940e514cd44685720e1a9951a7304b490385aa6769494278ed8d595434734da5147341691c0c4ab949ab128489203532508da316aca28967c8d4c605660bda881c8d8193520620e9356483bc7252860af0a5dab291c0e0b34a253c9792a83132c17b534d17d7b96a830662beac94102f6389928e07ce4950a41e6e01ab0e8867853542225e8176320635b97ad44238dacddaa8d23d9494c6cc18d69910389d72fb541b877b206a2a2294194c8c0c1967d9a504244a5f3564a162793694362416dad4d1dfa8f059183e3cb894cfcef034ac0f0473b4d553032adada98303e1492514c8431262d8e8205cfb4b54090677f266290e85e355b5348311dbe6c11c1008229a88b8c3a054810082355108a82d7da054010082397144100822bf812347a0524100823f815410082363c31e60228d0876e6824a0402089e149040208c02f99fbc815604020815f49040208d02fad020814c04020845fa80f9155a8a03e8a66a500f86ce0835104020803f4c040208d5d02be0c8149040208fa047040208aee20c41c815408250202046f22902010450aacd8cf40a382010415da50201044187961c540a582010430fa48201045417cad7c40a882010403f9800)) (PN.w 0x103a0010402c300a1e162e14da64241c506c04001c8020581415f308f82020f8000808d010707021469121f1d201a1e0c0f150005124e52f4f26c1cc482dce660fe24340ee44c740034606468044800805019d3416a61a8c87002c00c800c64c20061705051106171c0a200e0e66821c040a2e001c0210003e1410c484140050746c084c80184004060b48a551d3b885290ec86a89509d15e54a87e2dce2532a04ca126a630ac10a220328ca12a1311f2e9545066684a651a60da512960d8928918b7989286cee02494460eefa5225b58b9250c2642e94c18b04069a9a37944e9447c54404a8440af0e4d44a259d94a640690a2511ba03c92a0e8b948954810bf644c0fb082a531f8eddd288406de3635540e452a40624f164c741ec22f4a64a74f1254180561bc6aa36a5cd24903109da168e4a323ba55253f7912a0d855799b5429482a12a91903f29547cd6e3494100c5830d44406a564a6360e88bacf80c2b284a24e63b9254447de2440f28bf2510307aa476aa2014afa64a408041142ab0eedd028e080410576a20804115fc00fcad0292080411fc08e0804114dc490120a90201046ea248201045417e46c82a20804100fe9c080411a155058350290080410aaa8e0804114d44bff20a90201046aa1468414fc49608041109e00d9e904940804113c28145a9820aa8201040f3a7820104408ea49c828e08041047694080411061e0fb20a582010430fd407c2cbc40a882010401fa11501ac740a802010472e248201046817c2fe540a602010422f9a00))) (PN.c 0x200001 (PN.ec 1088 (PN.c 0x80010 (PN.w 0x440060c2a081e0c18140433eb66200030906001a1f0a0d100918e799901080003838a0f8a048b0003860521b4d5f6d1c6b7f46085e145862e5227c3e681c5cf276d0350058b60db8a07050a1f000e171c0512060ce31d10010060b898107890404080fd276882c041c2400607c5024480c6867cb4062c160c22203e140c1c06081b2130c3410287c7404347050383802db8a4fe5c569ebc3a7498b606541b5e045a99e02d00034d2849fb536aa914cd1c0d4d344d03c4f8a65213ede71c5552968bbc6a87e2620ecc9c7442bfb5a48186df45cf144a018c28258a8a25993daa44703ac02976440f0eab64d511021f165a401b43c1eb523fb82b92b91909e323571105ac76321f8e376208a09427ed29aba3fb839cb281d1b363f6947fb822a572804f281662b841e1c29a715c61fb1f39aa8caccb4d344295d62d2aa2038e89501c7888ad78ae3423187ed54203959795846448001b4c746c784691aa1003cd03231555026d5ecc8ae44fd115ed1c76a31ab1ab8dc939f235547bf8aa16a148a9aac4150040208ede51040208afe002c17330524100823f8148100822845629e922c14704020823b555061314815408248202045d1a46841a3c7982940804113c2a1a10517902ae105408230203040fba502010441879345840a582010430faa041381010236aa81e046cc152040208d544f000ce008150040208e5c522a4ac16814804020855f49040208a82f85faceb05441008201fd4810082285561e7d2ec1470402082bb5015ccc8a815104020803f5700749a4930100823574034a2bec249040208fa05408270202044155036f72da7020104685542572f98490080410aaa92080411a05f0a4bb560a602010422fa86844b3240aa0414c2090080c103eaa454042efa60a90201047aa2400) (PN.c 0x56996a (PN.w 0x1bad2c3fa48121ac230c011b8a934842003c498d09cc78188064e4ffec4b25a1086b0b8780afe9acea00d9ca082a102a411d2b1580593918064992d819c3f870584aa1112050b0442882929615cf40cc59040d82dffbf88102068289343f8b218617b23fe11f0f587f060519580e1a1c11134cd1bb49d973819c027839286bb093328d118c06584149ca88040a9fc36f25005e946c9a9e6a4cd800167689a59c6041fd8438d5a160587098413849c4a7ed824d0e666d2126f00213922a382d34295e7f042b141d1c11269039a323f928928b70b120d258d09008007066b1e3d0a280a054b607238bc568062b8fe0436046e0c1bf7222aa938159b4d200c517721d89e50b6842ac74209bfe48e060a1b8c64490319a125fa298d03891867144a016cb09c8520e08fe6fac4d284a81be6a652cca27ad4d3446fd5108ae04b379faca075270c998e8d04ddbe354010979b2622ba885e15bd506808453544a32130eaad541c22f7f148504a7c1d14d5550357732e8aa10083ba2fc54521acf44b62aa891d214b4607dd537b6a69f2d9e62d507180003daaa9020aeed115c0c11e452b8a27e16127cca474520089aaa38342ddf1144a4d7e245aa8c9232c13571da70a28650040c8fcbbc54512084db8a29918ab128881c2cd4bf38320444de90d4a9020104508ac318d40a382010411da882010457f0010b8d98292080411fc080550e9750290080410aba92080411a05f0a1db760a602010422fa60201046ae804d3d618292080411f409608041109e00e05124684233fd984940804113c292080411505f096f8760a882010403fa5150112a1582a0080411cb88e0804114dc40992d560a90201046ea2902010450aac8ea565828e0804105768c400ca69218601994f184b0080411cb08e0804114d440ffb1160a90201046aa250201044187828c1998296080410c3e9c080411a15511cdc060a40201042aa9c00) (PN.w 0x3887193f900881221709021006392d593538661d6657132d29800c329c4a7ed824d0e666d2126f000c04dd6961fd24090d61186008dfb021001e24c684e63c0c4032725d64a8e0b4d0a579fc10ac5074701f0ad819c3f870584aa1112050b02f1031b646b06594e4c3018487f0603003e2c4c1ac4f604ce222e300a240810341449a1fc590c30bd903288f87ac3f83028cac070d0e088cc916503a562b228250f5dd27940e0168a0081cbe35aa844a19695c74734a4a6357003224227122aaa5ecc8a280704c5106a80e13ffc0d55502154c9a894027404358388ab2a60e18f21ad200c1f0dad91038276a9b29031163129a6878026b55190c3ad2694268c4874701bca492061022c4d51483e81418c039fd64950f97ccaa288ec849b54431892aa0e0d10dcd5d44330f65a9a883a387355493caa52aa382fbf7b55510756d2a1e3449201982d291281008220c3c0b02a052c10082187d60100822bcb014e415508288a09020361018080a28e7851040208a7e018e9055c20a4080811fa098080411aba00b8650292080411f40a408041142ab0b6fd028e08041057692080411505f06e5902a20804100feb54407220a90201046ae2382010443710900a78201046e2a3803108454e932b00804112e5806d21a802010472e23820104535103ceb4c5440d221290201046aa248201046817c144e40a602010422fa5841bd4ac020104639412e484ae1052040408f5047040208a6e24471054810082375148100822845612b92051c1008208ed4010082243467ce5034286255c20a408081180a70e821ac0201040d3a0684173d49608041109e073f21250201044f0a702010468554328940a40201042aaa200))) (PN.c 0x900000 (PN.c 0x80010 (PN.w 0x5408840d799ce05c385600341ee4406385a98fe32208ed86a2c381b98a6b1e7f180b091d560156011c7662128e221a660f002422343683bb446d200cf004b94c04bc7dfcf0170240a003e400004081e060200202296a4338530e132c410a300680460cfc9074c1926e7f26aa3afbfbead1c7483cbe9aa838553bcad1286016997888a69249682b8c4d0649bfb86a85c5fc121c192ebbc96ae36a50028c906129bfe5aaa77ee231b57181b29c1862683f2e512357541cd806962b940d606d63144a169a839ab0e8268d4cb150d45158adab8ca3d4c131d1d46bc376a8381137921c56030a301bd22aa50409fa2d14d3421149988ac88082ef2d30a27caa1daa1f0a3058b4a2805db054a0c0c5ef820b5429063423a61f8e0c3968a070e123a5aa288650bb331512892837be89a072add5ed4d1c228e5258464614235cd5d1c699b51a68ca8545cb5329083f0dfe2a202367295d5455d8d028a69c343afca41c1ba8e3d2a2986524a6707464934595a4818cd48cb70700df7f115a39f848f28601c28bc5308aa07633878d5950863c2798a86367812490714542c1e374e040208d0aa8a6b47b05201008215554810082285560fc434c1470402082bb4c04020885d00a4ef230550209208081174298080411aba027c35360a48201047d0290201046caac4b9940aa04138101022aad50209c080811b5540aeedc60a90201046aa2502010441878aacf40a582010430fa807c7c4e40a88201040dfa868419e5a182940804113c2a4080411422b10964060a382010411da9070dc5240a802010472e248201046817c5b97cd82980804108bea01f04491f60a882010409f9a00) (PN.c 0x800100 (PN.c 0x6966a5 (PN.w 0x29400a1735ae1c91ad0231b883dd889dfcdc207dd5607d5039a9b813eb40820763404f0fe402e4c029c3894a282d270e37767f2205180c640786940090a9400189499b6180d1796c92b061c5d00352940563e80040b8bd040abfb61f261894ad8d07b905e3c8c035ce01a82c717d1c4810a82ebb43c88422432d0fe38465c000423c7a4420490e00102f7f0b3a564a28121c820834e0d70076524a101a40c5a35471c5f0049013c4a20803a0ca592fc0070502a4b933859e951598d11a7f4348361d403b2d190868129150b12b39500263d860023284068296754407f00133566343444250dabd0c8b0d1080048b1b853f3f9109b97f3c4d0f001123106a3862560b581124e2855d45b6a8941e03e58453496632446aa0612183ccc575379b15364006b71592d55397b5e31ab81d7a88bb54532e71506a2500c3811e418070da5b20a29a7b590e1b5118a5bfb36aa980c35d7e45603235cb4b62884026abe1d1480c462e6878a89d1be3b8d4d3420da08089a060aa3feac545121a844ea2b839b85852f161342f4e23b8aa958855ccc700c88c491a89f8467823534e0ed4d6c62c2b03535f1b1446650c719aaa682db4135407096198862a8387d6bff91554c22601468aa3a4c84c6d240c61d1a9e8a8380abcf59c544c0a1ae7da29920316ae9f1654ed5c665ab28831745ef142502010441878360cd98296080410c3ea4080411422b0b60dd60a382010411da468673c549608041109e013bba361250201044f0a48201046817c3abd2182980804108be92080411505f0a0cb360a882010403fa6a8102b9498080411aba01ed5da61248201047d027020104685544d55298290080410aaaa408041142ab0f678560a382010415da382010453710798b40a90201046ea280201046c68c23747582b2080411346b2080411b65c6f1a1258631e98412802010472e1600) (PN.w 0x3c88422432d0fe38465c00040b81a35471c5f0049013c4a20803a827267004a468a20e66c9cdcc82638e439041069c1ae00eca494203452483160a0fbf992594140c0508e80104103b1a02787f201726014e4692601ae700d41638be8e2408544084c09d86009c18b1741c349cd33008d9f8c8eb69f81084014392215c145002527134709186e488032778234fe86906c3a80765a3210d115445a88dc117495145a9e3c9a90fe34529201c1d258dac9002f7483591907ba7e69606dea85cd38642119b58c03860dd9b5507292c166aca2a1c3f2d5c1cf9fa21ac1d07afa9554cc24c09ac288858b43532413133c6a8382af1d4d501d656de5a99183297c35603a787ae6a895566a3ed4d3c638739ac26a6f67534e1b06cb176a250227a86d240d68804dac9d86dba95474257d959103a79f11b534ef19a4363a35b4de2552c0d84d2c998db9e944bc6a4c4aa9821ad04d241eb7d8a5aa27181970b200309befa6aa94327842d48c4d88a926895cc935119227ab16884a3445514d6e74e9aa2651fa70b5203335f5b64a3250bb25e94080411061e301fd0296080410c3ea408041142ab7d6e5028e0804105769608041109e061ff524684b97841250201044f0a48201045417c620940a882010403fa9020104508ac6de540a382010411da40201046aaa8b4a540a70201047551c1544ab440a40201042eaa7020104685567afa40a40201042aaa1071998a5020104598707bad4a81049040408ca2e09f04835904020865c49040208d02fafc90814c04020845f4a040208ab0f197e48156c82a9014de0a2284d14238a078203a3021e0c7c96180474902a0080411cb898080411aba0add810292080411f4094080411661e0451d02b2080410cbc8e0804114d44a0a20a90201046aa1e00)) (PN.w 0x34382c2c00107c585878582160087858302800c9001810481005cc11f020017001303141c141a0ae802041c0a0a001c3e20102c1c02e5848018202000804c0c2c14542e6088183100d8000800600028087c0e103041f0e000e1f060e16121a71f21c063e380038261206080a31a2e4000000007c000000400000010e885050707808c0f8802850082f49914b0ae0f34f8d552abea34a648e062254522c7d5260d8a5e492c0c6bfc44c3a16b42571dadbd12aa9836fb03580315fc206b0a5029e2513f09f412a0388acbd34d280eff12c100c6b89446c6e0ab8390a180b533d45c2ae061d82d0d6154110915aaa73f5709480c2e045daa29bcb129446505844aa991519a54511949dc6b0acb91f2560313cf506503a31afa551d158ed29a70937b4b57250a67128944456895d441783bdac0d0837a9586cb7e84b0a62d361ed6020306691aa0e486e295128262149a4818299a33544c05e4656440f7c81218070f61ba6b0541f1ea581954f4929a7b9d989541c4155c9b052040208a11582e94814704020823b49040208d02ffea1053010082117d2c10082213c01a39a50d08fb1092810082278548100822855613afa5051ad81091c100820aed24100822a0be0abe205441008201fd403e2ba415104020813f4c040208d5d00b384955412ee4249040208fa04e040208d0aa890c481480402085555015d7d105441008200fd281008220c3c0f52a052c10082187d441008229f81fee415708290202047e81600))) (PN.w 0x6c44c300ba245272e85a261da4059c9854dc511490e8a88a005c113f46c76642a7ea7004a109a1887fda424187c680868440c1418246accff41414060c004032041e0816089d25a1a2b27533528775e3238803852a202dcbc62a2003000641a52febd44ec4d81fc2c310830347c203039654264012040024361000140c101a719ec40342018400480246c4c3c4dd31d4a83038a8bc600c82e262fe662b6fa0b1a0c1f00021d201e1a141168f910b889180a93fa70cac033e0a8316c87050005c4d69fd4034d07c30488b43944fc23e155aa260680fb03158601cc90dc8523035d58ad4d2c4da97dc8523a1e6caad541c490d707896070b916ed44a3560dadaa2905b9a33d1341e91f535ab26c420f435451422aab162b1405acc265134fded424a2311c7704d1c1c11624e68aa980f38756c55250d61696460e082a08245601040a65522b10037189091340c369a29a9a705542ddf15140b8e74da4838a2893d31588aacf959ab088293d3cb130a01c331198a80e489e3eac544a05af0da22b2502d149d9151382ed45648ac38166358c700d237da5a9a68307c8f51181cd4ed65930e89d2673541c0bc4e46920667b763ec19038e9692aa9855ece3d1514c2827b968ac340e63920c180707f578ae288d0244a77714c8c1bd021a80c0f9a16b4c194e5e129a4909314a10881c11d8d748cd281008220c3c08464cc14b04020861f52040208a155862f12b051c100820aed2010082355540907a0538100823aa9301008235740370064d35401654a2c249040208fa049040208d02f90e30b3053010082117d2c10082213c034aab0c14a0402089e15308278202045486e00694a4080411422b1b2150612382010411da4154199cb5a702010468555b44e41240201042aa9000))) (PN.ec 2560 (PN.c 0x80010 (PN.c 0x6666a5 (PN.w 0x22723283a1d407f14597052090fd028d00008f840c8602050202d89a8831f830415ca90d0038e9cdfca01e400101a082a303e180e1c041c437921f0e4409343d80020429217105a51050f0890bf91b4a61d2e070584978830b454f820d601ce0164003810d44026806585aaab8feecfa901e0cdba2705171f7f10393e14283838132c901918316070c108a1210bfb21b11071d072f3f4867427f38325408aa10b44262bb812c0c6bfbdeb290708eb6bd22a1f919cd8b18070d99db92140eb23bf034c286857136aaa60bab8a4c551858f4ef6ae10f48e94745307133aee6e2a0dbc513eb49184a980469006332b89fc47070eae6d6aa9d2b4806d286011835cb8ae2c90e206c986432fda1a514677cd8b2918262c8a6a8500e23db8c480618ab8d022aa50ce8ca353180c6d3bde260d86131634a0813af531e11839f783435507e076a46ae0c98743ccfc72142e48e060a20d084571b040768ae1181834659f515470a8e7b9ab9403705bb555006bac06aa980c9cd17c2903641dcf68e521cd746d440c57c216d8aa8ecff22231845e6996a81034d33b2455060b5484ee260406e80c690881c6a3a51aba3ab32eab581b3ec75364c0f8758ced4ca432103548aa0611565fec68a20804115fc00a6edf60a48201047f02c0201046d57050325d82a4080411ab894080411061e3fc290296080410c3e8e0804114dc40dde902a4080411ba8a20804115f80a16b9260201046ae80c4a3258492080411f4094080411b61ebcb4502ae28550c2a0a0a41050101c040c28e1e58040208daaa0a00d3347040208a6a212ee28252040208d5457142a8615050520828080e0206146c784a2bc40a50201044f0ac02010441551d5da40a40201042aaa902010450aac6d406d828e08041057692080411a05f0f9c8060a602010422fa40ac44f640a382010411d9800) (PN.w 0x28d8284828584850b0610100461091b01110d0b0d1416101e20114214000e083e083e0c18180c205ce434542c341c2c1c48485880586a4820805850f818a810a0404008a21040c090c1f1817040301070c18b2102406083e183610001406060da40020341054607c301c3808389c4818b0c0b8e820f8c000a02068879101903021504150406041020e00a5708083d756b06a1e4554a42a514aa0e398f2241805405270dda11c0c8b054900645a4a240834305118e98314d030eb751f94f61440c334f4a60e243ca571826e252aa99031691c1c19f048e4c0997a541b0df312aa6ce594a180b5a12114d2155290c50498104ae4247292e424c0e15982290707f252b8d8407495020226119aa8e02896934c110a850612d2583a502aa65ab11807073391103db8955260f1ad2aa80288e954dc21ca40323bb2928239f634a6521a3f2554e055652aaa403189240d146e4b544100822bf804704149040208fe04e040208d0aa8219052010082155548a898054010082397144100822bf004905301008235741ede4249040208fa047040208aee202e1055c4030080821bc892080411a05f4e120a602010422fa48201045417c39882a20804100fea408041142ab36e20a382010415da382010453511658a51503b884a4080411aa894080411b61e23420ac0a15ca0aa204b140e04052870f2107050854407d212c0201042ae1600)) (PN.c 0x800100 (PN.c 0xa5a655 (PN.w 0x38a19ba182178fae27403c3a0859076110077e4b80310e391020047fd10003fb40385061b8a16018c0b710b6d0d2b1d20372c0e24648079c24808fecc060c147e2c6004349565d49969fc31544958b888507d6a0bf9a158f862894172d29100488991a3c7f5e453a4509155411040672b6965282121e4e9484c8f500606508fd0938005c91dc856dfd08830bf8b9b98811286a920312d2753516118707f033f0e503c00121f04dad3f982e3c851b882b23030c10858107660f067f4c7b400d38152506c7100828889b1ad3fa1039a1b1f4c07aaa60993e960742221a9aa0c15de4b35554b12ce86a230655ec6d200e7f3765a9a43a90095d4cf4ca698c03dab40cb5402044e8a362c2512fd6e3541025eb776b098329a78d541964ee91a8842ef3f83231dfe38d2c839293503534f08bec36900e5808fed446c27f1bdaa04027910a11286c4ae4e9aca88a1fa93532317e3eb64a0e4cffded547437704a2064ee556d60945f545594038c823eb59542234066a80609cdaa64585405a91cfe2a1f9beb496528185d9da581b0b848b584d31204e694102dacded5528458c91ac038246a5651341c1802f5918302978c34903048a876aa0e7d615ad5a382010453512526440a90201046aa2502010441879ed3640a582010430fa5150f3af40a802010472e2382010453710105f40a90201046ea248201046817ce73040a602010422fa3820104577133ac82a6104f040408de44a040208db0f0cb1055420a85051140884041470f27020104685547ea640a40201042aaa60201046ae83be3a46aa06c321248201047d01ea80124c40a48201047d42902010450aaef17a40a382010415daa84150a0a22811080828d8f086e8092c10082213c0b0d8a54082882020456704288c41a50201044f09800) (PN.w 0xea4cb4fe18aa24ac5c44283f4305fc5cdcc40894354901896938918bf982e3c851b882b23030c10e8594730806b012f163620290b3f3da2460500ca020e127c3656063abac415a83c11ed31fcf844f854965b085b686958e901b96071232401f995b4b2941090f274a42647a800414904b40a853fa93e9e049b088f843b4825a86439f561fd103ce06c954029500db26285aaa6f916e8981c107595a88c120114b54180ce5966463a0b6bf8d44fd5e2f4a8100989e3ac49032ec5f86a236102bd0d345819fd5d9480cf57294420e943c5aa1fc6e9895551ce0335ac9404f865b4f259a8b12a839ab74eb554a07e57f694361d40c2d6018de8699a581a8d20c35807d2f3ee6500e4e556cd500810b48128b2b06b0d1ed6150b08fcdac269292b231807ae65f06b0944fbaa595511af0c6440fbe77254291590776aa0cd8584ed1c0c62b25dac129846fab593f1b3052c93405b896130190d49a694561409200eddd6a5aba99c57463534f084d436b24bb3cba4a259a72d2881848b43b250721b2f26a64624c8eed50401e81d1b14c040208d5d07a27c8149040208fa047040208a6e230f105481008237512c10082213c0bdb8a05281008227853810082342aa3326a052010082155524100822a0be2ce6a05441008201fd281008220c3ce0012052c10082187d2410082340beab7ca053010082117d441008229e8036b8a056450b0a05520291411c50503023080c0c08507a82902010450aaeced640a382010415da9150a5e849454fd5212802010472e2382010453512265b40a90201046aa1600)) (PN.w 0xf8984858e0b900408090904029148384814285c507c101418140f5d88e0287900104060d858986803be9071300011e11200701070206d7e2182c2a2c2a3c3e081e181e0225043430241c7c085c4868604810ee081078f8a00870882008b070d6ac10a1b0100010613040002102015620e2e120a100c26240e2c2040462414748074706c68002034381810844062c0a023e203a200c20040ab4e45aaa80c6ee9614a473f4a231558025418c8c2d2aa68d0f8954743a90444069d53a5320177b9250408915b3480309a39f6b0aa33f32540843599d6300e1e403ad4d3d74934a8042dc810d615c52b94aea8123bf2cfc905c49403a28069614c6367819303fc1d89440c6ad648e0717d425751053c9e6b0102b17e2d44fc40ea4440e0e0fead5c7643f24aea0f67e24a18342292ba98bb349b4a162212d2a8384ab7e358230480c96503a50ef2543f10bfd2c0dde0749552879584aaa96dd324a2351c952403942d49288844d3498104e79255060455646a852091830c94184f0c4aaa6093b80d554431b14460d4f48a584704ecec6ae0e08b35cd9a50201044187814c740a582010430fa382010453710fd482a4080411ba8b0104704040882aa045f0814804020855551040208afe034590524100823f814810082285562ddb2051c100820aed24100822a0be188415104020807f49040208d02fbf41053010082117d441008229e8015692055c20a4080811ea0b01047040408daaa506947040208a6a203f568252040208d544a2a30b10520100821575301008235740332220524100823e812c10082213c00cf5255082a141445022101051b1e153121250201044f09800))) (PN.c 0x666665 (PN.c 0x9aa955 (PN.c 0x6966a5 (PN.c 0x5666aa (PN.c 0xa66659 (PN.w 0x280b93f878682900517808202828834a5f5a814bc7ca410b20189018951691112e3abd3fa62f950883f268c82600f52945b15481e45cf45742466262e225624570074d43a00143c244801f4c6d487f23231a232f0454d1899928b920e8d139c98c03a050788a5049c74003c5420b401f2008904446164200b230b300a0fc161c2eeb2155b0a0a526d720180010c0746b21838cf001e001e4a244c040b0504d940a8408d0864380c49fddca4e1430881c2fcb5e98943104deccd54882a535d930e0782edb570808b1b55e240186628fab160fc169ffdaaa907fbf1344291d68d291f829d8fb4a080e06813a2a0c039620211552013dec328a64c081f831c58060d0769ae2383b20a803572258702564a11dd650ed1ca432daf1a90c29ed37b55474165756aa4a0f4036c981f0ed6d5ac840d9cd0ed161567261c1ad0ce61509688c3f20d5ac8b025e65ff154602f7fc9aa91a6a023b57161418ce6a84c7378a4d685835e49dad0d846247b180705fe560614838730a6d9155369bc7e99481a2e99f353290c16ba522d2c44c3e94d22b47881a5116902b734a166bcbf068e06cdf842d448c1e13e748b488142c25cb0080411b65c0884f760a802010472e260201046ae803e748d8292080411f40ac080411b5540523bf60a90201046aa290201046caae73d240ab020104555a5020104418796fb240a582010430fa48201046817c56e44582980804108bea9a018a8d280201046c68c8d012d84b0080411346ac08041105540a65d360a40201042aaa882010457f005805a58292080411fc0a408041142ab1b83bd60a382010415da382010457712262a40ad0415080a4104a08128205106f21600) (PN.w 0xaad85052936b900c0008603a9f12941271d000f15082d007c800c06d1b8e0e8da49f2bc001b50b80021b48c52ca474404c1420d405ea02904a30e13172113a73f822f8da0856a28c82600f52945b15481e45cf446f2489003e98da90fe464634465f22a42035e9fc2c2c248800a40c0816bd40a02e4fe1e1a0a40145e02080961a0831745510612612801f080d04ce514a098878009898112813d400f8608d940a8408d0864380c49fddcac69446164200b230b300a0fc161c4b3da1a948ea97722508bd9f0b64c0f629a36d6898f9644b4440d15a0d6458147ca3f8ae2c1c9872d1c1d93194da91ff2e8c94861bcfde1948387c697bd164207371dca8aa90097c523c5a0649e012aa50a3f0eb5326ecf1aa68e523a4072c987046f429aa9109c29f35722449c836aa9b45ce14d28202e9790c8ae100c1f284453290ccb846a25115c453bb29037ddebf6b430360f92d54962bb34a690fe9a98d200c312bf8f8300e0c2393045a4a0b634a68e062343aad601825f8cf38440e1a1e14a457183221fb6aaa4394504d2861a15cfda68dec6529548d16466da50b45ade8b58559607d06a830093d8f8c54267b63e26aa8ea08a4ad60fc1e72fda891842bea1f154602d6151b051040208afe00b61adb0524100823f813010082357401eb586c149040208fa047040208aee24bffa815308278202046f22b0201046d552f97640a90201046aa290201046caaf37f040ab020104555a50201044187a0d1b40a582010430fab020104415502af9f98290080410aaab0080411b65c093cf760a802010472e248201046817c52aa6582980804108bea9a03e681280201046c68c88782d84b0080411346a408041142ab1c1c2b60a382010415d9600)) (PN.w 0x1f4bc1c70482020e420d2022588a31908f8996249637971a401e59070a020f0779152d2a0080200dc28022a2ee62ac90900efe52780b24ec5064d54ca9860051e0182a61480a58104933f971ea710bd2619795712367f17532432161a28029f02fa6836660a9e1c005843007054248d2d00fcd1bd481600bce8a0c7c99a3801f88308a009303c0333ad9035d7a770f71122e800340264ae2ec2ca084444e5c9ea846befe5944f4ad3c345074043c9c2de2024708f8e871280b308920abf981409811ca2466a62f4d548010eafdaca62e0268640c61fe39abaa0a07f6b5920dd57d29a41e217eb4d1c33f05252505f751355480a78166aa52177122d509824549d9103b832c1b57161983176a49af339258062e19ed69007191382d1c1c7d1069ac26844452b595735758d6300e65d6ead288c304eedab947dac09240d324c59ac8fdedd69548c1a95099483ab94b7b594d67ab12c01a786f2357551491cf6b0aa1e3d38d61284f291192921a63a928a02c8725a9919432e73470321578d694448dc6a554d1935756a652758a52c981c21c961aa21820d095cfc778b4aa8e17382ad5ab02010441550619d40a40201042aaac07c1e5440a882010401fa50201044187851d440a582010430fa80201046c68e1dd84a9a008d7d30684131e41ac0201044d1a9020104508aec98a98413c101022a43615882091c1008208ed2410082340bf8f7ca053010082117d581008236aa83bf0a47040208a6a2070b08252040208d5447040208aee203094815308278202046f2260201046ae802d2f40a48201047d02582010442781d2cb4b1a105eb904940804113c2a20804115fc07d0fd0292080411fc084540bf6d2c0201046d9705906412802010472e2902010450aaf69ac40a382010415d9a00)) (PN.w 0xc80008381000904018710088b311620100017161b020b06171daaa204220e0a061816080206184023241c1c58541c7c2000781c601910c86040f81800b0081088489061ab10d0f0f0e0e1d2011160d120ee68202260a06120a0e001c0238400820a08040a031f0f07091a0b14064db2163e020a382640120c1a24304d6428341c083c384c04080c3880b90830683040b08900b830b800003abc810605c707c185c142030180f104808c07078f820d8a030800078a011ab061ada5506fa48aa188418a95521d7e449444e41aa584608c2d26a220e92207078cdf6aa920953a554dc5f612b8b57286948842667490061791ecc9422fb9b4aaa44ec5543c348543a10cf9425831970248308c848c0cd4254a44ac146a4718074fd130389f62960e4af8a8a20204e94819612549a8e490ba5519257811203271bc954a495834a652cc2024a3ba4f28c300cd9a49030f44a16ae880a64a534804f5c76a8123c5fced4c8c11d179a90fa027c91c0c8cde44a466210a575585cc52c092b4c895a882010457f001bd540a48201047f0260201046ae80164f40a48201047d02c0201045a68ce00a50201044f1a902010450aac4a3a40a382010415da9151d4c82b00857042502030422ea48201046817c34df40a602010422fb048483c828e080410676ac080411055405c0d0290080410aaa8e0804115dc423b20a98413c1010237911c1008221b88ada414f040208dc556040208daaa07cca8152040208d54522a362905401008239714810082284574e0414704020823b58040208b4d0829ba92c10082213c00dbda40d09c710d2810082278528100822ac3cb084153082582020431f2502010459870159a45454c3a2845426e21ac02010432e2000)) (PN.w 0x502454800030044c14240c3815b1b99101108eb0313f992e8d94270271a9299150ddc431fcb070a8016450894064500e60252164c6c1a4c8e52e4d01400184981fc60742470a01d5b40c3814041e08160402140e3f2a3520b0b1f16010a00030202041cbb62d06810a0f8201818b00830201851408085804006c387c380850082417b9a593aca410bd178a0e9e0f400a62892c162e20222d2347344280452e9204260c04242e402a1c2e0c141365f2cc1c0a814cc504c20c43d1dfc3bc04481c4a4aad00eed086ea8eb48b849851760020404154146484339c0828a848384840587010407103c31c8202864800c401c2424102c0421dbc991570715e19e662926c4d42d322070aa41022118eae47a53282504de506aa52b35adad44a094a855a4818daffd3113464f64565a403b1e732b481d2374426aa9ba65accd55467119d9a8a3840f34b5126cbd27a6ae40a14154d55260b3879aa01188ea0b554b04276d52140ea2c8033541948d2c16a89ad4f42cd55202ab2c5a991b485b0b25230ad3186a89382a6ead548d2c8e69a581834e0e8515d46b880ada381e8ff60b480317f48f862a0d8236a7ad15481da410da8918245d7a11512c14dc1398ae96de0a7ec9423536b1daa0404214ca3150a419362b28ae920fcb6aec554f13c6016a847adb540d52382010457710190bb982a6104f040408de4422a045d7fb054010082397130100823574014f03ac149040208fa051040208afe073e668149040208fe047040208a6e203712a305481008237512410082340be2c777ac14c04020845f52040208a11582f07ab051c1008208ed3810082342aaf4fa25604020882aa0224f9309201008215554810082365579ba220558100822aad1c1008229a880d5720d581008236aa80aecd4c252040208d5434d00495d7b30d0876ec4353082582020456705ee5541a50201044f0a902010450aac7eac49828e08041057694080411061e09527d60a582010430f9a00)) (PN.w 0x1028020026383e181a181e0b55c40c18707c44142c40401018170c48a048a900006008982848187027968202864800c401c2424102c041e2b4000a042636383e38162000248ca4085804006c387c38085008241a594102a0e0422101604140614417da4244c241c1c281c38081028829c4838a02828a870f8b020e0403c7910707161f050503120a020806ce120038060026343e201e1c1e12095a2060507031d161f1200160a0e8412121424363a1a222840202c0b1bc46a9889be14958fa86c918eb5c7e9346818f84504a0ddda4b03d3c2300e31e8a4e3c20129a3230a550981422f1a88182a2e7b1d08c7a292b166a991f1f1892920617c676d38b8490aaa6cdfae89060b4044440e0eb8e4d44a3456c4523a0dd1226070435a66a83612f030d446109eb4aa4017cea4a4020423a1c0efc24d1b2af45240186c2363470772f9d188efc14c8f324749a6e8fa498903add4a69b6c4aa5529867c5289608b15641057412a8c922109548cd31c4a11c1008229a88265b2054810082355128a9a7241480402085554a040208ab0f1ea1055880a618510c2706134308e1829080e820682049018f988380ae41560402085dc51040208afe004510524100823f8128a80814205401008239719a01a805585046101c08088404147cd30a8a200a70201047556115050482ac080410aa890a30c320a50201044f1b1860220a5020104418783651412582010430fa382010457710135540a98413c10102379148100822855621052051c100820aed834208e4156142a84090204610105037698080411aba00b0d10292080411f4092080411a05f0948502980804108bec9c006020ab021381094080c11bc0ac40530c2886138309a18470c1484074103410248159c15aa281a107cdd04940804113c2ac084e04250203045487c126340a382010411fa600)))))

set_option maxHeartbeats 2000000 in
private def check_chunk_13 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨-1,-1,1,1,1,-1,1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩, ⟨-1,-1,1,-1,1,-1,1,-1,1,-1,1,1⟩]) certChunk_13 = true) :=
  ⟨by decide +kernel⟩

def certChunk_14 : PN :=
(PN.c 0x99995a (PN.c 0xa66665 (PN.w 0x1c200e1018200e0a3e003a0a6ce430103c08204004047c3000184c4800b8d85080c01810a810190082100030b0805151609200204030582400e2a242c001c2a0012000e700c00200d040d01030413140b27c20e3a1e0c0c180008000a18403644205c7c6028701c000414204014884898f86030701030083048f0cc909131d0a0603180b001007200b0200061e1c0a222c1640080c0e38170f000b03070c04070e06201c3232321a040e18021c0c10204020c468d0c7c130642cba4a28e17ab21c1828f2924b9da528c414495830913a948b8270a92009a11918c432483888254868775844a3733454924649548e522b4fa291d4b425251530528dc21c8e8e41595247321292715900c689468273e4744ba029180870d1290028be88c60248b4563a29e3a52482aa8527a38f8ae8a404a1eb4904a0fdba4d2b221352614849f0934055a7742c0213de22523041790f0c14f1522b435f1290e038da92474214a9979607058d78a900a670a874043e6d4a46a1c85493554fe4360e1df8a5ec1c13002a6085204278203042e69c0ac824828e08041057661a155b20a50201044f0b0517000a50201044f2a382010443711b20829e080411b8aa60804113d5406020a90201046ae188a8244828e080410476c1c164300a570129821481094080c103d2802b1a52a408041132a336f280a38c06a6080410556a4540d5292080411a05f2e5212602010422fa5020104418798f88296080410c3e9c080411a15568b274541ce21240201042aa9800) (PN.w 0x7080384060803828f800e828c090410090c1911041f07181000bc000c818401098c0590048f03046102150e03080003020411200811821e2e32140820040c061004403c447c48682c0044201c0808643025484898f86030701030083048f16d1170f000b03070c04070e062023e2221e16104016382034100e220cc4000c3c381444582c8010181c438800b8d85080c01810a810190180801c5448580038540024001c15084898e8503018c058008039002511a98523d3b2534c2aa7528a382dca8a4601aca4a25cc853252a724a35eea48c60148e49a901cdea20186ea2a490b6e124a071961d2900af77893405520a4a69408d3248250e60528a323c9511507645239487f3088c74ffc92928711534e1f489248c4809521a0aa7512918206494477aa4948d38c14d1c0ae3d29249ed4c9386415744a4380fc724a480aa25158e820a29351f58ca926a22ee8948010274522eee05285491ca711dcd11b079852903a25102291ccf525202606922006cfe2a48e2b21a524b22c310b0082f9e91c1d2a434503a08c8262c00004120a90201042ae186853bc82940804113c2701d240290080410aba9d0007620a48201047d02702010468554b449d150e8c8490080410aaaa4540ca292080411a05f4bb212602010422fa3820104535107f882a6080411aa88e0804110dc45dd20a78201046e2b35001a482a2080411f80601b701c0ac250a982010450aad228868e08041057694080411061e7e920a582010430f9600)) (PN.c 0x9a9956 (PN.c 0xa69a55 (PN.w 0x4bf862daa0f079604a6b31802796819fc3c295814c801542409e987cbf9187213919aa9c15883d1c2fa9236525622c2118083114428013d510c919685279a401ab50e2f8b2ba1151a425e657f0a137a060e18078fd0823400414b28d82a10500a9847088f80cf9a4253028491511fd1c9fcb401140288063d8f193f9407e149222d2233541a0931227180490eb3133991b84b48a89ab1a400a100a1e0805f42c29100c60692c2c12009f9b4da165eb8b61ed4fedc8036519dc41429cc281a00e460a490401421354b6247a349a42147435002c80259fa23276e131e7f2a13482d7a130b005104a200ecfa96a8090bd850d1c09bd87c5958107f69ae71486c19313fd8a6620aeb58c940cbd1e01aa15a70fd23292554b24968e5214425ee4511eb065946a8931f98ced4d29c66e65a5129e827e352294388036a85292ccb6d4d1c41a87988561a598a30d3c20156b8a28a6a412876d6c534906569b72298ddbbfaab250777dca86a057f152b4d4cace525b5c8a6043c58932c491b048275ee159003ac9534d2b2322e86945621a4c93453290994ad022492a7fc63b544a042a35062990a7b1c93491e083da5652461911c2d44ac55713098a4544c8fead514c346b1c48563718d356cac0c852ca24840100de206d50c280b14928e7863c0d4c8d5b17b5a925039a4381172b50026f32982a2080411f80900804110aaa148f8260a9020104555a5020104418782fd3518296080410c3ea4080411055c0a013b60a40201042aea515017491182a0080411cb892080411a05f0efada60a602010422fa90201044155115b540a40201042aaa428c2fa4bd828e08041057692080411505f100ece60a982128108e080c100fe8e0804119dc40838d960a88201047e2288ab483f40a382010411da50201045987984b240a982010432f238201044371065a725a982124108e080c11a9c504218a61278201046e2a98201045a6845eaf40a50201044f0a5020104558781e262582a60849042382030431f1e00) (PN.w 0x1193b7098f3f9509a416bd09f8a9236525622c211808311442800cc2c6341efeda2e22f0a4c00c3c92e405f42c29100c60692c2c120290c93978e3f8e07109d1a0cb80eb999050e73100580452225240c0354d266ba1426a0001e54144f0038366468e5fdc8e160209d94583139f5884bf862daa0f079604a6b31831b967063d09451b0c4c18801448050e50b0e288911ae139427a53f940ce94c060d1f3406207f283248431b1231246c43893da995842ea13532f587552394038e883201b1bd8127a5633c894d21dfdd99a5a3e46329486c46ce7d929182ba0950fc9ce84a47e2c7fa4f160c3fb16a8525d192531b2d78f06a292277c28d4d1053394a89a2dc80ad346f603a4a6942659dad1ca46b6b21a9a696ce483511b0d03a76a836107146d447836d2ada58d874b82b4a48b1dc129960405c94858afb844631cb02a4d08274a6169a920b5b52d4928542305aa0b03412132b03c1ea2d6a652402118d346012b2799491ea2a0944ae681bd5a9812580c4b522910a42b6a6925fe09ad4d1c783d11ab4a040208b30f0ea96815304020865e4a040208830f3cbc0814b04020861f49040208a82f8f496815304250211c1018201fd3a802eaea055050a650513c250a11cf0461021080d8c08507ac2982124108e080c1159c12d6bd02940804113c2a0a31c0f502a40804115468e0804119dc40c48d02a2080411f88a6084a04248203045486ced864702b27d39248a83c5641a382010411da382010443711f04040a78201046e2a428c92a640a382010415da48201046817d0b6840a602010422fa95101eec4a40804110554047550490080410aaa94541d40502a0080411cb8900804110aaa46a7502a4080411556a6084a04248203045487c33a940a382010411fa902010441570b6354845433a290490080410aba7d405f7fd23820104677006a2041288201047e02200)) (PN.ec 3072 (PN.c 0x240000 (PN.c 0x9a9659 (PN.c 0xa96565 (PN.c 0xa66665 (PN.w 0x47f1c0750556e1b092b1634bc63d238d0196bf8f23a20426099c2d15e83588643dfc604c947180742c6dea44e0088fe728a26c4840a082dbbe4a3171635e205607044d1a008072b791db4968a00020a0e0e8403c0032e10b1b7f0f0438001c20250524564e28506830f1b8c9b3dc005898602117ce83481fdf09588cc4cf40935214229458965c1f0012282c2286784e0812bcc1405a9fc1cfc1d28e80ca0b41381798b8fb03f8ebe9e13240486061477482475760029d8ec2d9c3d05404e4742e36acee36fe8048980e141821732097f5b645c3a16075f21026e585451f930121bda53fb608381a04650fa84c2048c44cc9c600084c480a236249e4c5226ea94fee418504e9868eca11800d13712065421c02450fac9ad13560708243d558a8c06375575dc59031cbb086a0c0102daf90115c75dc27d19594b2cfedb541837b53cde2b0c419c732d164ad4d842cf8ae52b0a1ced50301e124978563b067080d61502e2445188e0e2ec7c77c542b4247f48625148975e9cd15d5ae43995f89a56216ee85c57190982f5ea0c039cebc8f11615de9f2f9f84a3361b41ccac802c53e9b8ae569cd004ec5446a1ca696564a0ddf8f6c562b1b53076a2b2a26224d651609461825798560e0c551766755870c6f95128b0040e69365c58030fb69c622b8d19a6a2b585618a6a0722b12d56f5434a2b0ce0c1da0f038a5e59151281c76f5e5589ce05643836ac1470402082bb3b0c3c5007b054010082397144100823207e103a42c14704020823f401596a0793051c1008208ed281008220c3c608210c14b04020861f38d09e0bd3b05601008206fd201008221554c09e4ec152040208aab5204020882aa2585e634e040208d0aa82ae7fc1024804020855546a019b4b73470022af3eb47040208cee0063fafb0d44100823f01641008233aa830e614c1561028840ac403c081041ea898080411aba087e0e567e00addad461248201047d01c68695d0461a1aaf74d69608041109e0362a8061a50201044f09800) (PN.w 0x608e3c0500041c242e8a804ecb0414f19cf1fd15a9cd286460002008280b53f839f83a51d0194168217891c680cb5fc791d1021304ce1f50848eaec0053b1d85b387a0a81f49171f607f1d7d3c2648090c0c34d208fe380ea0aadc3612562c694d84ddc494400808606094281e02ae4858f052415993f8e8081400082793f2602437b4a7f6c1070340869a26e805e14f644223a3100022430846dfc3c10e000708094149159d1488840819899938c0010989022ff9396f27120004141c2108078030b29e4c5226ea94fee418504e984764094008c4f8e4904c7e01417c20c98b8b1af102b0382268d00402d0111800d13712065421c02450f5be24e0088fe728a26c4840a082cd8e49ab8d371609581c187650e8a8517c7c2512bf6d912a0be7b9581db33512b009b8a47b5729a0f89128d958b295d1bc3284aeaceeb920cac1c10a47d58ae320da5ccc601c896745ac92024252b595221992b68c06aabd25618543df06b0ae913002d50312a404940e605bb6d600c3038c18f038b9e533542a612d12a0c126421b5446f77d12ca70685fdb572b43251d6ac3840acd8d60943e6571a51487391d3542b289ea16aca86fad1ed0a402010442aa8ccf14b2080411b2ab0772129020104555a382010453511f3482b2080411aa8a2080411903f07b31028e08041047e802b1aa012c820104508afc38848e0804104768e00375d5238201046770036db48d4025d5906a2080411f8094080411061e18edd0296080410c3e90080411aaaa2c820a702010475518685a87549608041109e02557d04940804113c2845405c8d29020104415515aa449c080411a155c76790690080410aaa76184fb3102a0080411cb87e0065f65260201046ae817c7541248201047d0246844e0a0684608c412c0201040df9c0ac3d8c4b208041142ab2e9212382010415d9a00)) (PN.c 0xa66665 (PN.c 0xa95695 (PN.w 0x608054a7f23295d5c2345500533c6686a6365200061af0160a0700595866c0190ec04f41c500a000050d4243ccd8192821bbe033306840940278371783204a03400506037f1c0e0b47aa3952889bf8783009f1e2a00202c17dd0f31d1b7f70075c070455580f4c11c0b5628084ef8720816fe0e0c4a60298fcec2c6075fc60ec0d50011c05217c4e442662682604485001460c44a2ca308c859c442020241804443406038fea47ade8224043c28841e342500e7e302c545c4c08041d30ae0011486d0ca84282a1c14641290fe8c009c7246d34cc088cce00506049dd5c7818c04624b58f8284029b810711400509098aea4e34b312f2539011e7c80082644086051644a420371ae628b44b9bd097ec582b27e1f3c52a504a0871b10447070fb95b5c0a50181960fa5c592b2dc1056a0aaeac26a708a815281c4e8d1f06ea38190ca5837ad580706847018baaca8295f3285d53cac1d27a5146ac040e6393c7ed29286f32712e2c060c8bd7230aca025d66aeeeaa0c03aa120855251812e52dee1894999e3ab2b08183cc7f17a56063ce28cf75528c689bb4dab95b93a6efd1581c8d0fec33e951293a7419312820209a30a46ac0188bc801cc52b210c8b1c04fab24bc5f9e6b44a287e1e276b05471b0e98c561c32eccb7e2c0234ad67c5251e08ca20d76225181847c034a2b09296011bab2ac4f1808e1f4c0a15fcaa5948d0af96dd50ac8d95a39168ac301d0a6ae9f4741de2cf32a89446527ecdfc58560c5553797a543a0d9e94945629062b8f2eaaac940d1f021035181cf48143c8a8563cc8e9fc64ae0015224d1e0292080411f40a61897813660a802010472e2b800453cb3980a88201047e027020104685555ceaad980a40201042aaac82010467550775292080ac0201047aa240201046aaa8669073e80a70201047552b803ed9e7182a81047140604031471d2c020104642ec51d40b680a382010415da828c3cd3e2380ad0201040f3a9020104415703d4289c80a40201042ae9400) (PN.w 0xdd646c18083c200c7044020094490b3888404048300888680c002511d7d3d221c1e1a0535262280094246da1292481835004208609c1204d81c80e808180dfcb438246439cafbfaf81270e3400b60f382d0ae929177f5405420a011146064c28b28e3aa6468806c4090002d4241864640c1cac1c58260004401004afca1a98d94800186bc058281c006e92d591923060e01801f01016c07b2aafe8e42bc04e014c406e8b0a835097f76374021050b423170340d51253c6752b038a942ab572b343012b0c02c230b580c35a4125039136a95063107f4ac4a0a9282d5922e8ea494117177a581b64e0515941a7928ac9410e22d928c329948252bf65238186ef073565406e0fc6b2ac3ed0ecca4a26e0ac95959a22b581a4459523128278e95926f01f4543a4a532582b0745e96945627672482b0cc78d68e0ebfafa1d07f782aeac17c756d6070dadc4945419eca2b2107ce7e6b008547e4ed12b800305f40a48201047d02b80221c82b4080411c74b008041190bbb7d20a382010415dab800152a40ac02010472a2c82010467550163f40ac0201047aa2702010468554c40940a40201042aaa402010442aa8122240a9020104555a98615f082a0080411cb8ae0005c8d02a2080411f80b008041191ab0483102b208041075690080411aaaa06a20a70201047556d86124497802308e0032c21ad02010470c29020104415720e88290080410aba71c1062281a111a21250201044f09c00)) (PN.w 0xb51cd55cb82c8a00386cf999aa890ab8994ae0cbd10b508c00517fe689dfc646848384060741c2a0016aa47a7afe087c28b4006430d0a12a651941912458c40c3418c429fc40bc444fc7ac05a4006fe646c32b622bc227772b16121610161f020c800db4d279bbd930394071e10110140117ae84600ec108408101da0703934125144c1402a8142814fe3a280e461eee20c002174042a0a7f1726050f17eb50caa9d8d050f0393278605c005abc86d644c957855e0853046002836a24329e2a62bc2adc22801f001418d2a35290f51261f4c468017600a1eb99070587b60011063f8490058783e1e8fdfc5c3d503dd0255845f8c8cb4a6a7b29903910a0c0e1108401b4d2892b290a5cd6491600c109656788e4a7f37c2d60a82319a98e83bd415b3522b1bee29f22383834ecc3515944214cdfa8ac0e78fc212c2b23672d046ae561fe780945756227befbe2892838350b561af38afc6ac95261b14c600ce5e1a1ac0d56f761b2a1d1465476b258241425647069d47ca0d0c2a17486061e39a4b008729dc10c581c3502956b00f276002d506011a41118560e243a038c2b0326fb7fbe128c08a3e73542a3ef1eb698562f1fcf3c4a23265420656529018aad281c1884c648aca8083530644703104fe2d6128383482b1912a428e934e40a50201044f1a40201046aaa8239591829c080411d549c080411a1554224516a408041105540ceb9361240201042aaac8201046caac909440a9020104555a5861c73640a802010472e278004573658292080411f409e000bb07660ac02010472a281546248290080410aae9e000e387060a88201047e02c82010450aac54774b008041190bb0c2936612382010415da9820104411781e8240a602010422fa11505d0c48d404e72a4080411b5544359906b2080411aa881c12a98920685b8ed41250201044f09a00))) (PN.c 0x210000 (PN.c 0x80001 (PN.w 0x1ebf92052d23b004820a071a0e39465b7f702e2008112e384e23617200f6b7008c088462403014502ce4fa00389d44615c50900c99a410f541a0c0a52a2c20a95000868081ca5707ccc080c6464b998c201ac24c8104a59c8d0a009a23bf88b207e101117f2e085a39362112023c36120e2afe6022b46a683224048010046c4961fc08b40500841400285249388bfbe04390a8e97879fb13979037f1b0c40334412161c2626077790989bc9081362cc020960d2818011a1b7580043c052b0c0e05106ca23950a83706e1aca40ba999b56071afc64638060c0eb8c741c3fb2cda814888d0d35958def75965652160470d180c4228a5a61587be9734a071acb146a8520f5184d511e9d064b00f30bcdad44601207f18d010a1420b561c350189692072e77258541886cf68e041171c2d44086347bdac95b1c41bb2b070818bf6ae040f3196d651c706869aa06029e0935418281d0b6b0316a69d8cac7437ed898c038dbf1bb2b032e37b56b29453ad04d5861360e9dacac89433335929048b536b254261bdcd51404b2e9dab151a2054b584c9c473d69a566040e2d607c5aa519ac1488bd633280312ecdd68e0e3eb2e0d628820104640fc37b940a382010411f9c684e3dd49608041109e04bec118685ad7a41a50201044f0a0868177640a382010411dac041301010231d4008bd3cd5820980808119da05a721248201047d0248201046417c482640ab0413010102097d2010082355540cec20538100823aa91c0020d023b0c03e448250040208e5c400d8b1ca81470402082bb4e040208d0aad2f80960209c080811845521fa90490080410aaa94080411061e470650296080410c3e8e0804119dc03f0992b50059ec41288201047e02007c204b40a382010415f9800) (PN.w 0x3e800e27511857142403266906981028e059604849e3f89121c9f6921177f1b103a334a100c121240540e10d892c3f811680a010828005379927117f7c0872151d2f0f3f6209e21038abf9808ad1a9a0c8901201743486dfd2c40e00ca8b83490616817c743436eb0008780a56181c0a202f6525c1f33020319192e6630806b09ab10b3a363f8f879890158b849fecb10509252f03180724447f39740692b2061e3430740c16ba56cb001a2ea157f190e442f480e0a1e183a0f6f508babfbe1515140c8518042708a2e9fc49d03401303c1c741ca402cc48f542abe6bb668c06b74b72c700e4bb0b9a814a9dc7eb590710f617be2a251f55dcb2b2904f94ef226158427460b0741ee10da98d01022abf34d072611026a456489ee6d656565c9fdac03849dbcc713c615e06d1ab0e04dbf56d150ac128d2b88b2992db47ed3808265421783c0e7b185ad181d4f4b85aca73ea683b4a070d8ff7d62c94bdd91835418061976162c0c0cd3a5ab1655017463ed8a80459becad28a56641c1ab0c0593bd150ac1c851219a401841cdaa10401c587429a48191fb4eb5450a07ae76ac54101094ec584c198166022695841232971607c292cbcc850075874e6d540c6a60719283a45e50354b0104c040408c75016921cb0524100823e815a80b51320524100823f816450b028540c14840a0103a081851b1e1abf79258201044278027496d986846ee8f986940804113c29e080411023a1d8b5208683249c868bc3e41a382010411da48201046417d246840ab0413010102097d20100823555460bfa0538100823aa91c013a7ba054010082397144100823207e94042051c1008208fd3810082342aa348564d60209c08081184550632d261240201042aaa50201044187835711d8296080410c3e8e0804119dc0674052b5001abf1584a2080411f80821a04f70060a382010415d9800)) (PN.c 0x204 (PN.w 0x8274448182e277b0531805f5612b09a5e828868407c5300a462f045fcb4cc2835c92518bcf065d8190341e0a3a200a2c0e080a1412400b7e02e008c9d18195da8fc902cd4441084406181c3e1e260624241024120eba1ec804c6c60404c8054083438086d5841900066ebe4e3a1470301232472f24f675d20104007361b300e8020645388b383088ba33a63f83ad9623a921500b254f367f501c1e2015191dd030d89900a050606800283046024e83c48487c4c2c0c3820280c081d14dd8c828b8405900e8c0185010d1afba81864181c504c801c041c1022d6db4880a3e001cfeac3af838ec8b3de4d119fc155c48ac5cb025608b00088a2a22b1c0a0a820a91243f96f943261d051b2816132f2a7f6e043d913571d41f2d56560ff6ed60c600f6b317dab038270268d150ac2bac24089a5608519e642b031a0a139a2c9585af3bef16471569659aba80825bd34a29d15f056ae9409053694590ca702116ae0ce3b42cd28ae3245e9948f234c8961587fe011289e56f48458d58ac338f2998ac381743a57c56180bbefbfa248199b074b591e1143426300e0c8216cc1d07f5d11c6ac927a3466d6084388a19aa150c01a932918cba812a23a044743585717f42caa2c0186d6ad6f165297fd9f5ab8141bab2b1e0705d239de250136370fb541807696dc62cabd9cc29640c668798b852181b11d6d281c1674cba8a8078aea28d51f8003728b982a0080411cb890080411aaaa6c949029c080411d549e080411023a2f9851c8aa6361412382010411da402010442aa85e9c40a9020104555a350017e2a982a2080411f807e0020de71698080411aba00cc07561248201047d01c28c10b4619ca8818fa759c868eba241a382010415da470478ed49608041109e00b837e661a1107f8a61a50201044f0a8820104640fc902f40a382010411fa70201046855486594d8290080410aaa94080411061e08084460a582010430f9600) (PN.w 0x569c3cfea67a0470485402288338a80525319135f34393c1e5435237610140082ba197808a17091489b8a02829fc40e95810f064cc9c08382b98419213b58c8d2bc00d838e092d06aa48c094004499ce00a46824280b92cb93398ba3719c034840c8f13a92ba88a0054951c74242c50688c4c629041a3e1a0820002404020c08382d7e9ed3154d50180dda145107200d487604427c4cfe8662327468386001159ba05157f682230262b1112475e28f491c9815891abc3f941191069651f3c8681dfd382dc18c04b410d8b8193241900066ebe4e3a1470301232e87ea1e55163c76258045072b2f090c2e9170bc00fa12fab0f96178638b18ba8cc28ecd915c15c71fc45edf83b4e42f000eaeba14d65cc074cc5680eaa041917070c021f0e2a28801b389a92f03a2970e0c15908e01401edae920803e3b3b1b33124a070067442e93f96998506b924a3179e0cbb030ca9151d5410104860802cd81a001978cda927069d84bfb614960692889f6868507c0450781468443c3c100c2920858890bfb000270c83919808ac5511486d6081fd34c47cf080b88815955d470ac1d26261f68300648c23a24542b32bd951e1581aa633d5915c743efba0e8ac51b03d16d65342e868d68ae944e4c0464595877730bc20e0105e051ef1615824dc52f5e8c01130d2d0b1180c1f55d5ac014104333572507522aae2b0e36e9f3c50680c15b3d838ac305fcbefec490305eb9c8e2ca8833ed467164a4277fadb8300e35abce541d0722d0b1022ca925ea4ecf158ad52454f889006befdfa942802be11956a8541438fac45446066be9922c2b820a0f36c51e0707ab62ca2a0c1e57fab71653c1845daa8ae066813adf458293b8d15652300cfc22d44870a34b8f3a60a382010415d9f8016408659d860e90b2984a0080411cb88d403304e960a88201047e01b800123feae898080411aba0bbcdf261248201047d02582010442781bf22659868662366984940804113c2900804110aaa2e856160a9020104555a8820104640fc299651828e08041047ea408041105541a0f3569c080411a155047fdaa60490080410aaa94080411061e88f45460a582010430f9200)))) (PN.c 0xa95695 (PN.c 0xaa5655 (PN.c 0xa66665 (PN.c 0xa95959 (PN.c 0xaa6665 (PN.w 0x2c506780374e4f21274e530baf6268a4ae4456c4fe543e8092175c85a5bcd424c055188460417200d30a6850e3fa69191c036282c03a929390e64516361184a8007422577f252240a0afe761830d8f0b42280a48d65840dc110105d3c1c4a03e10919d99248c1a9d0109114000fb99715501752f4b36486a1880686e728a86c6120a1420020d00e4b884e5250564c0000cd8c420106a0012ee42d6862afa74b456d06b6ed608c2959f9ad23c448aa35a252f608065634ba3aa580845abcb69a023f740ad50aa0fab4a88e10462aca495c5b94ac366fff9cc8c6279dd48e5208d316d4c303961f9ab12f02e2948301eceadac9589a6b93582b3963fb6ac8f2be426d58ac3cc619aa0e95eaa950ac326be1aa25359549687424c669a314f88ec8946b6c3a4a88c2c4f18d5097fb97475203e30aca056810082077d641008221aa80901204ac1008235552410082340be7458a053010082117d0c3050d02056c50a81047281594078203a101c080d04060202c1028f1c7490080411aaaa1ce61029c080411d549c080411a1557b68d0290080410aaa5608041102aa8401d1c28dd8c9412c820104155fc0024fca000032784802b077d55c0aef8888b608041015671c15b4d902940804113c27e0068e891f50175e741288201047e0247042c2d40ad0201040ee9c515056040ab8201040f3a502010441878b49040a582010430fa902010441570281e40a40201042ae9c00) (PN.w 0x1ab08e2a9518a3000d02401a5419233b324918353a02122280010b52d2de6a12602a8c423020b9001345342871fd348c8e01b141601cd5ca2a1b184828508008340392e2349293d7356181c28551b04078037629692b6e80e3ac8ce24060500364534cd6c201060180040000201650962833c01ba7279093a72985ea890845751e7a6e23377f00017615529282b26000066c621008350137c4e43991458d84612a001d0896ba4909709853f93818e2b31180aa6114f416f061e2604040f3020806c1242a298c25c828c083c070004144489616c70a589fcd06d013c2541891acb081b822020ba78389404029715501752f4b36486a188068488262b6a84638cafc5e40010004b204a4481415fcec3061b1e1684437c944d0120a3b06b01092f35cd693546774a83a23ac2544abf3dd25a50e12c9591e96ed65a509099288a8a4452f48a560ceba58230d20646b4300958ced34a8f23448c52e886a530c930d12b0d9c1ea8b4729c35852d23c2a224b59470cb6256524a55e4a231804afef6a4181040acd68ad34a65da9a3351f08946a7b204b25637e970d50a8f3b4452184a52a5447ed4c12a230b5e0635a1d085a9a6ac4a0df348d6894ac9ab5a50d5ebde960ad029f85a38d101c8922702010468556192340a40201042aaa47042b3b40ad0201040eea407c55d740ad0201040efac8201046755046c040ad8201047aa21860b85740aa0411c5018100c51c7490080411aaaa2336d029c080411d5471c15047d1870419d841250201044f09c5147040481452cf5104ae0804103ce7e007e9b123820104677001a1e47d404570d06a2080411f8092080411a05f2abad02980804108bea4080411055c0f7150290080410aba94080411061e283910296080410c3e70a35c4b91582010440aa9c7a24b608041190ab2af5d06b2080410556a2080411903f48420a382010411f9c00)) (PN.c 0xaa9555 (PN.c 0xaa5695 (PN.w 0x1400158a120ba73f8706a706bf28089481fd08ad0064045d1854e028bf5d984004b3099217a6af911db3d77ce8581c3d01280ca9fd2c20b8479d2e44e14fe107a9432741e94228c0b802051f511c501f767f111b701cb1d8d069e8e971612993f8f09962609d1489441fd589d38e4a4c548e5684a8744648fec8467c3a5e1e943a70a59d2170b4712531303098013156e96dcd17b6878e9911920a9b149040055ab9341436d0a0e1e14020e1e1880faee91017c02b8429971937299413b61d4834ac8c5db090f055fc89203e99de439511843834ce88e0ea9e06f0c5c255363ad6a24a1b1e812c5a2a5881666b41812c3d6ac1d040983c2ae1894c34b0928c41b13e9928c041b72c91511c36fcfef8ac3b65b6e4d514410cda1a8b04a1dfc7b2c512b2f687cc62b23820ede6acd4a231b24336504a09545a8c5c04081f1a176a523409e8dfbc2819299c75694400910ce2c1d070f57593a2d0182f35654c5301d07bfe36a2608b01a4a0845992902158e95950c331586c5986cc0852501a066c945c3105c8111818af1511915858a89a2a283c06727f5f5459250b8f0eae120c042cecc9128acd03119b8543c0c93923c4a1908e595a22a15393fa03582b1eb51bba2a25041184cf0ac0c1d04043068e8e397d92b4a3004a0426a2331f4a4ad70905820df4850041d8248c45303cc68076a83091becad92b800b15a8982a0080411cb8b60804116f800413800202a2080411f80b4282b28148408820362019080c78c85582c805bf01590402082ab570002c35e30524100823ea13810082342ab5c0668c14804020855548040208d555419bbe30538100823aa9481008220ab852e0f4d6810082342bb2d9fc6c24804020855d59040208ceaa6b28f4b05685056502908110406c40321018f1ea8a0a30ce13660a382010415da828cea29d982ae0804103ce92080411505f4550326a2080411603f0697f0612d82010403f9600) (PN.w 0x3240fe8c52701a3e2a8c0e651f0474e17601643885c569007cb83709480870ca08f919540078f9a29e90c104d580c0c2a7f1f2026046ce272ca2e1e6c2e341e50422500afa460083508303471fc2028701dc4c9db48b8a960d9003990e8e400254a89449fcd0852844408d302cd0e50869e8e971612993f8f09962611990514081453111d0780042310c2824648fec8467c3a5e1e943a70da84581c3d01280ca9fd2c20b844e70a0a1b685070f0a01070f0c400312c8c4e43438548c0c6e006c3dc06f4870d8588af0b1506bf811909884125207f422b4019011746153865d25eda1e3a6446482a6c5241013a848a5041a3366351250b19196a83a380721a022a5b12d12bbd0c8741c13e759928c0290c832825c9c852d922dce2960583a1e75920c56a9a9681cc941c9948f086f88a0082624c9ad0a923f896ca05cdb4a294e5dca5a0304b77f2a2b0e8389b3356160c91396a256679e96cc4ac33694525008e436d28103b637dac1187d1a23582b3450c96ac36279e60d592857a305a503832542b54460493cb6b4380abf6ad6013528ef195011232b9b5b5406f5b76a88e19f8d4d591e63ce11a88cce03c8ac0e2c0139a51b1eb95a2a0c76396a89552ad252b60804115f80235110292080411f4090080411aaaa2b159029c080411d54b60804116f8093e8d02a2080411f80c9a014720a50201044f0ac0201044fc4014544ae0804118e181223d04b8080411e30a14523e0d2068765884ae0804103cea4080411055c0804d2d02010468575ad0141240201042aeaf8005afc4ae000a4fd04a0080411cb8b20804119d5459ed902b4282b28148408820362019080c78f545204020882aa2b594e040208d0aac6cc0824804020855551040208c81f85a3c814704020823f5a1415940a42044101b100c84063c642ac126d1182b208041055694080411061e08e20a582010430f9a00)) (PN.w 0x5a521a1a66520215003a1ec8aaa4e57ccc2ca04ca82c905c9a03ff4830db93f8f178a2d0c12941df1c9356921153a1b2a132c212880a18256045092ca3226fd0030060e0cc4bdb4dc35a8209834946caa01d789e0bc027942d9c0f80249d239809222235700e1e147f5528121fc2725a206cfe2cb89a007a102c28b01e17021766261c057f0c302740526a0cfe741ec8523c32b03281d9a5453d8c403860581898a08a008ccaaaaa9841111040d15100640022f68bc543024cccc181e000428b811184396ce426e64b466085da582312c1336500416d0b2ca47573ff4b24a21f006d5145667f4945632d0f8d60206e4389a51e8b694a459672b08825fb2561d10f529648301088d0d68a87529a5ab23b014ac358048776ed6503031802512b2a4ac76ac2c0ae08cd2820f4f8d1ada289980950624e0b44a30ee5e25a075882eb6b6315545a5b31120f92c132441891ca429fc2d9514833e6432a021c78f56b40608a9985c582b23fed7652500f482ad511c50c8cdab25115c48ac0ed5b8a9959503d5c134a390eb592c0b0972113562f0e559158e85661db5491a1052e102940804113c2b20804119d544f51902b6285a502b94134508e782b780d98064c02c3027c1ea8c21a41d20a382010411da40201046aaa936c340a70201047552428c6202491453515d04ae0804103ce9c080411a155723390290080410aaaa2080411903f0cacd028e08041047eb00804117f101574d02b6080411f209e00210c923820104677001a9541288201047e0250201044187a9948296080410c3eae001db95238003951412802010472e2d8a16940ae504d14239e0ade0366019300b0c09f0642ac1230dd82b2080410556b4080411a15d6ad5d290201044157060a841240201042aea7800672740a48201047d02382010467600483e4ce003622b00804117f000fe7d1f80049b5422d8201047c01e00))) (PN.w 0x28684849008018c068e01078d71110a010b190615200c1206042a221222360c0418080412040c41c424007c3c007018503c3c0c3869b048383098282900e8a078c030515e10f1d09000609160404070420047cd0e8405818f82818e0c06008721410d0a1f18110c03000010070ec1721a2a203e0c26201824003811dc044c087c205c3824300870305a6e88a0007890487098c8b08900707c105051a0f031f140218090c0968421a0024321e0e1a401c1014000bff20b0700050f15140920081a04cee23e0c0a2e182002102c1e362c78100f051309160c12001f0f0a0af21602203e16061e3c1c08240478048ac040627b6b291d04ad92c2586626964a4d5b44504a2f6ea180728a612b128443c95d5b7bf6438303349a595105e5616343414152582946b192a23127629586c11a1b1a6940b03496551fad14b2a42f0aa5428214192a1571a147070daaec6a83657d9a58281e0592a23cecbc9608c65594b08e6e31a582bf88152c1234894894686544430308f855060403b4aea82d3024d2a40861238182b0ebb250704e7946ac8e175db0d4494738a459040208a15583ba281470402082bb58040208af883b91056410920847040608f3040a2cdf1055c10082079d44100823207f6f0414704020823f4c040208d5d002c0e8149040208fa051040208d01f89110558208e08081087ea4080411b55c62d20ac8201046ae2c8201046caac2a8d40a90201045559d86207c82a0080411cb89c080411a1550d59929020104415539548490080410aaa8e0804114d44c0228d408842c54412e21ac8201046aa1b80032c548e0804119dc008b7504a2080411f8094080411061e60e20a582010430fa48201046817f16882980804108bea4080411055ceaa2745413b21240201042ae98684186b40a50201044f0a48201045417d6aca8820104580ff2c084b20858042382030403fa200)) (PN.ec 1088 (PN.w 0x11052c7709264d800b1d140e0482d078b810089099001840200871237e83c2c706c087c40386030280ea27e44208f6480b004e00624802883324a2e6a66293721391c2c05157f1057516400ca92ea53e90932605addae9412a117f2f58334c0e290a3230c2704900b6142e5e78083618e21c682142000080f161b010702051b67c7d090c848c1005070a8b87830202fd383347b18038035783f1331340c0a56508878f8a07090601878306900a2b69291db84cd9fcf818958c205fb5cbebb9691a60eb210121a07400936e80201213d5c7d24e088d881c41a164160c34fe40702288321a1c0ab8e4540041fc286024c01425301014c241c1e33001a2e64ea6c000e0c08f421907061f0f19081c140812107d85d279121bab1c039a920122d22060b485c28287c141044804070040ba4a5455609436f425a88da0e88835854e74b8264a0e2e6952d65601f01ca283a0e4bdf20d591c58c2d9c8ae06889986c601c1221b568a88e25ba82d5d58a1196b58b29e2fe9c0d34a8d42fadac94950d0c31b07839f3b6a23bc86478d6551ab06a9abaa1d9f27b5418a2396a6ac9a141170d50a99aea45ac900ec1c2b58030f9d4f4a2c253e0d003511e35f4096b2045d94a2d281e8b7839ab1286b7d8b5903f844f66b09a0e4bd034514a09d920062b0e85756db512b065e195e2b0d89b207fb164842e81adab0c191db8348a2080411903f40d09028e08041047e702b05bdbb60a382010411da58201044278034013198684395c0d84940804113c27d400c807a67e000fdb9761288201047e0260201046ae803229158292080411f408d400967a169d40047251612c0201047a8248201046817d4d9040a602010422fa9020104415503d8df1a7020104685542edc718490080410aaaa4080411055cf51050290080410abaae0804118e1846c0102b0080411e3094080411061e04068160a582010430f9c28c175b0d828e08041057671a19794102ae0804103ce7e005b7351d8603328f99d153f2e241a802010472e1c00) (PN.w 0x4f52727151467f682c290f09ee92dafe2e52046a6c6c7c9088ec21ba2031f0500180516010b050c102b59d0e0e8c9005050000880e07810951c8349c3944dc95159129a2003c1df850092c63c02581214388aec2e986495c06c950e01fc70943490067d0a3bb0d2abe8b3f9b04b7280cb3590919100d021f0e10120a0e0884599323f8906a319009d089380088210e90a012cb89d18bd0c5cb414bc26f140e1e402e101608241414040f0ceba061b000a20080c05130102023843d07858e0d810f88070c060501a66b8810740c2880302814540c082845b748afe460a1ad27c54e4d49cb01828a3b347f4c1d5001390420314c11b28c2edf00347ab0922c0c3a0b1d84147c0c10681840003c0c004b513b497002e2c6ed4c20612a8720e0d0a2467d57444880150008540c100463d05031006808c83008802820b834c29b804b6126322e4b0c134a7817058692211a10c273fb91d8a9782a288a50818445c807010606c34240c2816fdc1890c848c1005070a8b8783026894a8d2cab55e3e3b2b0366f4cc6a2a09ad408d6529247081a3838666a89d164a4d7b5e1ac8c607fdcb56471c0b17360d8382eeb9690601e9479e98e8386cb5c3575621553e422b28838a63d50940d858315ac2a40f3e03511d075ca1ae2c8e83fa3eb5625b797386a8300800962c542a90d5e46b00615657ff459060bb58a6e2b0c072945b511e1077ce64a0e943a00d281c1e6bc8f8a2319784cad613411d43e38a29412a51004512b59776a6ac36292461c4592a21848d6b2ae29d2b6d0a8820104640fc15f501828e08041047eae0804118e18f34a502b0080411e309608041109e019c29b661a10d14d161250201044f0a60201046ae8040da818292080411f407d40147fe767e000f1dfc68e000862d161a88201047e029020104415701b55cd8290080410aba92080411a05f7458102980804108be702b45ab5028e08041047694080411061e05760f60a582010430f9c28c1649a1828e0804105767e002a2951d15194c54761807137e61a802010472e2902010441550113825a7020104685541f7d219c155f92841a40201042aa9800))) (PN.w 0xfc5dfc7818c81c0c2498c1a82263412388ca26a2856227e0f0048e62408286c480480540854201c18a0cbf88b1a19a9d17b200261e3d027d091c5511542dfcf899b98ca853f34a02a1a120a0c0497998dbfb18c8be8f926009c919c6808e0cc60942c3649a1e2c5276ee2cb100b04c201354a33743e7f4331424b2d40260c064a1178832c00800020f222999815c9109131f10100c0e030b0a04180579d06241e123840141c321e0e00020db384d0e00bcd4744da904ac592415748928e2f3f8c819c9b04b8060004fde896005410c40c69543440b00c20bb472b006fe7e70685eda7a0c44efc571fc405058a9353010e0985418044080a402e0c0e0a18080e001294bb27f570d6503432c5c56185a6a2a729038d8205860e900188050a0804a5ea328524d46ab25747f9544564a0f54d27ed451a93ce05a381549dee31d08050080962b9f8bd491b4825507736652065b446ed44741fe8d1ab931191bfb48030ed449362b8c107e9c3575113f747ce2b84951632f70a408616a518d8c8682ebb230cb5bf926808523ab349263fa83464c020cfbab3c23016976fb68e52cbb510d44aeaebe6da88f52fda832b2638aa4b65604a858bcd2895792201a892823d827d158a17f1eada694849e543491b2b59fe64a4a1f4b60d4c7631c6ed9581cdda3ab282522bf9d6a21821782acaca2fd004ac36391d821456471ceac9ee148dd845463291d27bd186a405e56ef8d5a48201046817c4df4a982980804108be94080411b61c1d75102ae080411c38980804110ba00e09ce60a98201045d0a902010441570c7b240a40201042ae9f800621c3d9f5007e494d84a2080411f80ae080411b1e33312d02940804113c694080411061e1b2db160a582010430fa8820104640fc2074d1828e08041047fb6180f34c460ab82010470c29860127abd82ae080411cb0802b0448c56a2080411903b5332d1c0ac386d41a382010411d9600))) (PN.c 0x9a9659 (PN.c 0xa66665 (PN.c 0x96a566 (PN.c 0xa96565 (PN.w 0x60713110802071215010220048090f8000800b80028b0b04000333d90505161f100d0c16080d0c0d4e52121c1e1c16283e402e183e1c0935a060701060c1a0d121f1a070308121a1810362e120240300c1417164424282c386c507c480058242b52885070e06860084870183800fedd17f6a0c2e1719081307082531200081898c088d07800590048656c1040b1714000600110b010520d282180a342a140214080c10283ecbe41c1818745c0434805830400fe4881018982830002850983859048711e251b0d097f6e3027804d131008850706038a0c90028a0789dbe120563b8203a511a0de312a27af0de95870591d4ae060d19a6cac1c1f464da681856c1fb55541783d2a252984c95c1c3e34c1aaa28f09511d1dfd92b2a04c376b552b0bb58a6a8a40d1660c601e17f64a83a2156a55236da492a199681251966dd9128d85e2e8948c3d2243a3bf245288cd20aa129cf6e961555cb54ac562d959cc600e6cb943a36b88494944cad4b04a0ec225128128c129038212633541a1dc391281820a87b544cb10112a10c8ea287470f5484aa489e66a512308f3d2848040208d5557fe10538100823aa90056142414704020823b4a040208ab0d074fa815704020863a57040208ace292f1052810082279544100823207e466414704020823f4e040208d0aa95b4e814804020855548040208855558a10548100822aad2010082215449c44152040208aa3481591a9055450a820280812880682029e07bd0342b3a41580402081bf57040208ace0ec7940d083c1499340800d281008227855020a62851141594078203a1018a190ab0b1211582010440aa81555412b020104155a00af30a1a140b212c0201040dd9a00) (PN.w 0x181c4c4420081c48540408834e08281020f838c87030d0a88030422a8080c4c14180014284c1c2c80e70e41a1810362e120240300c141608f9a00011702050103010703032051151090daa311f0f07bf8003a2988ba980184f473019320d041938204b020a0a2c3e201a182c101a181af5ec210b04a3d682ac9077e984456523485eed60a81365c5aa2609c4dc358160f84c46ae0e4d9b44c949433864b0461c323cd58ad8bff1daa240eb4f7355230ca887634340ba3c4cac984bbe35a492c4cec95951730671a50de8c568ac74852765a50e03d1b7b5703a37ebe6ac3628371ed512ebef34b0383f4b42d510cc70aa291c9f55b581913ce0b6ac42ce092281931b15128c708b296082ae1f4565040fb4ad54ade70771ac18fa994a30126e11490b3ada9513c755fd59583d767323180716dfe56aa4a168025421256bd66a40626acb4d50947ec695aa19b7b955212e56518140625292854392b79aa924bf4c8c4a432e445640308de2d286461c315a5188693e955502dd25d928d035f373582125037669442131bc4d282e3281558e8e4d00a9ca9860188d40ab82010471d285145cab40aa8a15040501025100d04053c0f7a7020104685541de9f1a9020104415501e8641240201042aaab82010456715c66940a50201044f2a986014d540a802010472e2b02010467550f53340ac0201047aa2c020104646ac59fa40ab0201041d5a402010442aaa7f4640a9020104555a40201046aaa895bf40a70201047552502010455868f49840ab82010431d1400)) (PN.w 0x32351d775a14182a022b7f4050088703078c8109900b0402819a090f0e01001f040f1014140503046191e11869e8b0c3f919613301956010087c3024403c3064284c802c5940602003e040a0c201c0c2c03ade44c3c6c002c4014601c680c8339881018f83048500840989058e43b90002001f0200071e00010804a0421e0c0e0e222e3c0a2c40060a42a41c400c087c0024086030040f04482008a90028602888882068a040e88000c647c1c08047814301870714810090088e0585010309850d8b691caa3451a625452d400d23018948a954ac3427f1949288dc28ac96f2b04a8435e10a28281ce29e560b0e12d5454598044a0e08d738d548f4bf943a2a1cdca251a56051238384222fb52030584756ae706264ac0c3b384560e208312d40ac1186a18c01a99d68c094e80a88e0604495d13e6caa2452604959502be8e9980e94d1402b8fd2aa4893a621d1c1cda512918cc2c950f06a8a303ea9ae8601faa1f4563a08d69ed513124464a8404465256381ab2a85e10455095b1074a89b75fca562b15600e6a9201008235555ade414e040208eaa48d0bdd9055c50ac2855142a040a820501025080d040302049e07bd3810082342aa60aa20520100821555403a166414804020855d470067410524100823e8144100823207f846414704020823f58d0ee014a0402089e760a2832940a2b569095c100822715228b41a414a0402089e52b04020881550830481560402082ab57040208831d3b01051c1008218ed014717a414a0402089e3382a8981053010082117d4c306f84150040208e5c38d0834ee9938008a52c10082213c08584e383b58444a0402089e1600f9179055c50a81028080e0404140efa000)) (PN.w 0xf8a8683038104050505028e18014346c8020381844542814609548b8605850f8b0f8c050e018208d907151102040408040902072036120c1a2600140c00082e0216402e247c20342c4c383c80586038085988a8204900781040988070380887903031f080318110e1710031ee00184870f860787070603850083e10406181f0411080a10070e1519921216200e1c2e4016281e080e42e4506c20700c14586c287c240720307471b5caa19a4158089fb54aca44378a250707acd289127e1540341efd2a91876ac94929320aa890334a94454125b494536dc4948feccab03823f2934a016704aa56ddfba251a0a2152b26872de9552026fe4a89819c025203120ed2a1e8911512108c6128958ac1695468107d4ac3be624ac1df3d04a84aea654444be4aa2918d5c91c1c1c58498520d38a564b08d712a2685bd48601cac464a45645ce21d070cba10d01ee51552407ac1258e96d9564e0b9510e01032cc8a495a2caaaa4891252117c2aaa6a505513c557d4a234136726090080411aaaa0fb20a70201047552382010453513c00ab0201046aa3350030ae003004a2080411f80a408041105546d129c080411a155cc821240201042aaa60201046ae808048292080411f40702b0bc2ac080411422b152212382010411da8820104640fc35c828e08041047e94080411061e0ea20a582010430fa05148f082940804113ca86181b220a802010472e1c68564082940804113c2900804110aaa1622ac080411b2ab18121290201045559800)) (PN.ec 26 (PN.ec 2304 (PN.w 0x10147c4818201824442044783f4b40e04260404403220360a1e300ef721a1a0c07060b03050003061f25b25090189830207800686100d0382c8a860041c44307c2028083828026b080878e820602010407860190176688641034203468341034504c80554643212082e1a0212401c14182036c5a211c051a1825547b0180374826d2020604360c0a1640040424021ebda0308141f051103161204120d1b25506848a89018901038686089003e8c8fc05fd803500a4089004b0d81f08585060f8681888f0506060089f1682c7c54182014481018201080ad9848e32043e4c262c4ca2c6830041c42c5c0044280c1480301078041a464ab0074a202c0aa180c641e2562e4441c0410341818142c0c5480566944d607c2f3c4193818ccee832b2907c11169c0449a126ca47626e34a896225212c600c255f11a3018b6cedb54522895ce6a894121f98d281f36132dac0c0c80c7b584c2919486a89e68e97ed5950360e55a88c68f2a8601c22a7c9a695b74f3db4c0249fdd06523c0d5f98d6159af464524bb1e4941c15f6e18e83e73d2959346bb19daa11841d61b4c2b1dc62b6a8500ad362d3065d32543c0e5965b8d580cc1fcbda68c6116e930a623e74aa980d1b02d580855f13d948c0ac84fb48039f5feb6560f1685a544c068ac86a842fe85a50a2080411903b17731028e080410476801f08d01028e08041057e90080411aaaa45b5d029c080411d5492080411905f3a88902ac105408268a031412f9d860395440a802010472e2c041502098280c518ea042b410292080411f4094080411061e7e7210296080410c3e8e0804119dc407ed502a2080411f8861a104206f69608041109e00b89504940804113c2721a23825028e080410576614536d992c04150209c280c5184551034d2702010468557529841a40201042aaa382010443710172d40a78201046e29800) (PN.w 0x21e3a08180804101e1806400bb821a1a0c07060b03050003061f30a20e04260404403220360a1e31988438245c78483818547c1c4c4b2d88585060f8681888f05060600ef190503161f051b08162004160d5af218b290003254525406fe6a0c307f462e63151623481910090cb80c84820b86808490070506080236687c0c18083c603c2804101c414a88d8601808b900d860583098e31a110150e0d1e1f16060c0b18132f72163e2a0c100a24080c1008400b40a0d091512031202070d0c1120c2422c3424081a020a16401c123a1ce47aa929715095529486a456524ea62544c7c6c92301b5214961563abd4560737f721a030dead2b260c7c295474f23b4a8965d39a18038cd192a297d76888408832e4a89ff08e256542c0f11281911cc8601c19a481ac14a2d3895944853049a5614b3b4d28a453ba49804280328ca00e545243c0422eda56550afdd2b0e867369581c812243a0f86e42564d890f92a14156708941e5a944a846ab8721d1aaaf23c0fd923a56190597124010f3b49593c866f49e304c22a582126c99128d04af493cad47f845230f761a49250ea752401887ab2b4a0768c8d2b2b29215e61a11620902940804113c290080411aaaa0537d029c080411d5492080411905f056c502ac105408268a031412fa60201046ae824bc8292080411f4072a206c29028e080410576900804110aaa8ee20a9020104555a502010441878346240a582010430fa8820104640ef8d89c8a816c848e08041047692080411a05f11f20a602010422f981541f2749c080411a15518c810490080410aaaa45418198601008412802010472e1600)) (PN.w 0x207a3a505280d8dbf83b5af61775cb421b151d207f7c1b0a34011a85a090c8a88010a9088074000331b88a1fd3464d1115647180072a17401320a40464e2628026a7244050040a83208e796c744c28085c8c4832001978a4f1911d9b9fa28b06049901049d14c03c997d34f12245f17084380220e2a0252a111e8d998a138508018b9e21c0162ead35c5f2b6e7419727f1c49302d3d2b8266d008462863e2e42104c269b46ec0adfc582491cd69644880b075217daa25ad0ca3c03a230c3bab9b9189e8cf64b33212d2a095c2d027b047380049b10220b029fbc0d9a0c3eb7893faf02b43f230e9bc6401d99e001c886d505c3c3f6db38a041830bf3f91060683870b819830c432b802a1a28574833442b0c963e672a67a400404500c2a404f01b26e88d10f45c75b9e600153821689570fe798905870c8bbdab05c0172811e6dd49a41cf9c5248c8e00e078988812def928babe865410243828183c1f000cd9d8a4351e0a73313b17805252400a04e60a322818828ec02fb708890b9912f5e485b40572909805f76042619480ff99b940010a1ab438b10c82089f2fa1f54cb0337478001183a6f00062d483bb36a61a6ea23868442810de18af000c14851c421c0031147f641f3c481c1719b2d465af293002c5848623c4224811f8eb2d4c70087dfc51052059006d0abc9844e48a86a862a4a51002abcb35f433ac744428004494502a002970a426d1c618ea489668fed4d24c0ac486f8c5c96ad1aa0d042f0a13e5522b7b15696aaaa89ef989c82d34601caa2925aaaa603f4f3ccfab54c0304c737b3bfb2b141160a98dcd291821da920dfa3c0eb6f44fecd534af73361baae8e83c960b748bd561c26befab9faaa309bfcb8c8555868a259d47deaa2958445a69a5542310b6e1dd5a900618b0115ee7e54039c9d51cb7a30078b3c308a9555330e424a2aea50383bc15abaab958acb7a55a1be9581a96797677d554a2339d682baac0629e9dd34544c2b648eafca565244f303789530adba8ab9742aaaa06856283e5460357c2fde20a923b3c63140c544b2d9ddf43caa80e276ae909750a40201046aaa8159bf599a829c080411d54a2080411903f3a3d746e028e08041047e61a1070c9d70da61c1e82c877604940804113c29c080411a1550e0fe2f53a0a40201042aa9f800237748180a48201047d025020104418781406e997e8296080410c3e66182c6ba9d6191505cb82ee812802010472e0e00))))))

set_option maxHeartbeats 2000000 in
private def check_chunk_14 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨-1,-1,1,1,1,-1,1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩]) certChunk_14 = true) :=
  ⟨by decide +kernel⟩

def certChunk_15 : PN :=
(PN.w 0x1414140c100406170c1b111f11b8d0c8283848f8581060f06070c0263083c64440c200818280800308102fa4263a58caf5000ecc46f6842232045404286c442c14507828801030f143c3e1c2a0a380c38000e081e149fa0b05101f040505120a031a0231ddd04890f0f848c808307050706fd81090e05051f0a17140614060209d51401e9693891d0b288311110224f90d070e1f040503140e0620003415d0b211898ef123838bb5bab1e070b70e968e0623657ecac8059124a0060e7028c7470103c199583a5798731b1808679f694941cd2b4cac6c2c59e1a60d9113e631d07151a4f6a094d538ccd340cfec6fd948d8519d8b1c02acb8112818ac4f7b292110a7496940ef1d4b2d40a5b53109a8030c7262b1d1811b340654422a1b50c780c1e2ef9a695d7e8bc324185c1c52801333f3d34a035f8df5694336854a291d0b2d1f63e371d5fa5018390372656561374a2b21ae145149304516bb5048420ea96a0a0286ffaca4474b4648c06d4bdceca881bdd4438320f2d24d2a121ff365252080e4cd3074383ee9a3948a125cb502a303e006a03e63dee8c8c0c265c69b1470007e888149040208fa050040208c72a10e1a815028268a11c5056501e080e8406c40322018080b040a507aa24517c0082a00804103ce94080411061e985a10296080410c3e8e0804110dc435a15029e080411b8a801b51045028e08041057671a1e53a102a008041034e9d40e4720a48201047f427500921840a48201047f02702010468556ae304914517eb90490080410aaa9e080411023a18e1d028e080410476901f34b05028e08041057e91a10b171206854b2841250201044f09a00)

set_option maxHeartbeats 2000000 in
private def check_chunk_15 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1⟩]) certChunk_15 = true) :=
  ⟨by decide +kernel⟩

def certChunk_16 : PN :=
(PN.ec 320 (PN.w 0x50e8c890e03900c8280050c75e91c171f06160418090f000e089072180e040a40223c1a242a10000c77a000f0908060800040c1f03080b820614182a40061224001a080a2ac4008038245c2064041870203671487900e0689818984000a0485b5b9120c11180106041f00120100da420016103a10080e2c003e34010dc4208040344c083c085c60205d518888c0c068c830f8109050601ac81169a5251352270308d49271fce994c0209451665250f661a291106109261198416884602b11446301beea4e22494e1268f1b92c93897884b49c3e13c934c8061091443a0e587e21d1d08a51128382034e31f039b9d50e0105b67cb4c07044bff69e46e620a4e292ca7525948c0b493c803b8b4a047ab04a074c196490061d37c8d2c62ec9549e9211e52504d87e4527260c8d2ab4e114c6cd149233a0487468a6f843a38a61fa292305b090f8d0efe8934a1cbaa4983b30a6a29211b67d268385f1ca34c191a31d260182f675b4e4e06105c69a383781a5a9c0804118ea8066250292080411f51414505705029c0804102aa81a1f42451568084940804113ca714510d111c1541e3941240201042aab0074ad8829c0804102ba81a111eb902940804113c294080411061e1c5850296080410c3e701b3a020a382010415db015658082980804108be7d00058b12702010463a80110c41248201047d01400) (PN.w 0x28746448701c8064140028605888f870701088b020b81008c041a00048283c3c306c0c3c38800c158830482890f8c8c0484070402860705c7c18581060243c003822c02c2a3e20200428360a303421a811120609051f0200000b172004621e40381a26062610002812165044483044600418107c004804005e08005840e8402038b000f8d00080208040344c083c085c60205c2dc888c0c068c830f8109050601aa060d01b26b0934a5d4ca7818f99293d3027bd498040d6c229280568d2794aa794c231193525148757e8846024c0446301c13a4d2a04fad278e21d94b1887c29c4a536f24e1f2bb51271608214e442f924a0e1e2c21f031bffd0e01149129301c5ce249e304765300e86674522231047474e70900c12991d0cbab29c07fa07a1811b4429c98ed4da292405c051491821be93c3020aa49c781224746810ac43a3808e8a251a07cb9271886a94f2a4fd29a500bec24c1d1a0cd268e0335e93c7e248a683dbe929216d329c9c526a24d177d32c180aa0ac414c04020845f48a282014e0402081d54e040208c7540c910524100823ea100aa2e06828a9f0424e04020815548a28b210528100822794e28a2c44e0aa6cc42480402085554f08270a0742034101051b1e1213281a15ee21250201044f0a50201044187a4348296080410c3e7d0021d29c0804118ea056821248201047d01200))

set_option maxHeartbeats 2000000 in
private def check_chunk_16 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,-1,-1⟩]) certChunk_16 = true) :=
  ⟨by decide +kernel⟩

def certChunk_17 : PN :=
(PN.c 0x59999a (PN.ec 2304 (PN.c 0xa6a955 (PN.w 0x11d88a105fcb164c128a0884032794166ea26662e4ce684480910016d32645d7f6a561a5a6b3b3d314621ea109c0068d338e0a948e0b1087fdc91125751e130612150c460480066c518c00580b4a33ca10ca80e8788ba09fd888915840d0550e92038702c0147e2e74fe725ccec49458d860112fa7f283c7b2f2a536222424a34181290593b88d0a8c0208861b05400dd989b550299dfd69748959514170559040ec41216eaa0fe501c801026b39827f05467307230248501c423a15031040f041da8c03c91130b1a0966497f402e453b230d3c3632182422b20ad00c56fafcfe145054480a18b5a20300e0ac8ed1c4c290b9ff6aa2501a05946b25036eee8869a9629b001ec4f061b0e3b2e240fdbffacb4902097071be138186f1130b0941c1163b5d89e980c899e244d111630b66483036eb82d2c61d33e15918137934d34d4a1a61f5122381ed2cf3b4a02ffd61f6463a08ed92d349817f339189e9a0c75eab44f1d6c158c6460c9d50ead240c6f01fc4852383b9024d235b006e6523456f330d20808a7e8d948087b564af1388f399705a5038351a2d11201fa85bb59201b288fb34f0204bb86b2279282feb0b46901b334a5028e0804104768544e60dd2115167a741240201042aaa50201044187864d0718296080410c3e98080411aba0ca9bd266818c6c41248201047d0238201045371011b7e5829c080411ba8901b05407269c08041142ab1f391a612382010415da48201046817c4e4301a807de430412602010422fa007ef3644800020de104a208041043ea20804110de01a9a90294080411bc289a031ef5460a50201044f0a882010467780b17340a48201047f01600) (PN.w 0x2626601a94fedc16481412af9831800b016946794219501d0f0902224aea3c260c242a188c09010345cc6109fcbc44bd29c8f98889b2483b10485baa83f9407200409852469fca0f1ecbca94d88890928d30548da41d900a048f3687400c1a0c990b27711a151804110c360a80c2b27e2e74fe725ccec49458d860f3e5b550299dfd69748959514172eb4b22ebfb52b0d2d359d9e98a32b0116940f0beb30d348c2416e9a78353f639b4f1d08858e69e4a0c879aca404f908a99f8f844ae929283d59419281820bde34d4b7fb3a463c0613a982d2d201ed38d8c018b9ab7b4b023062196523a2b7624d0906da1f69e941bce80c90613e0e44a0e3599eed3ca421ef69a59f8610c92081dee24920753a398c700e5cbf49c461d9c16cfc908c8a78f3615489c0c7913a9a5018436cdb4723495b1240f85d125347290ef94e69a950f1b1ad349882f941a7a693f9c6b4d29091b1f69e9c0a4314c900e33d2498525d5724d0097ee8a6a0113328fc80338a494340bad74d3d1c1907ada7a615d281b47031c45846a2520c5ec6c8c74131621a60106cdca362a2080411521b1802d028e080410476a2080411521f4c85d028e08041047e98080411aba030c6d0292080411f4092080411a05f76f4502980804108be9c08041142ab88569028e08041057694080411061e411e5288201046887d2f5e412582010430fa1510496b48454c5221240201042aaa382010457700f84ab50281884a2080411bc081a1ad3289a004ec4861250201044f0a382010453710578a40a70201046ea238201045771109b740a88201046f21600)) (PN.c 0x5a6999 (PN.w 0x40263e380e18021e080e0a2c0df0a20190716100d1a1b061b010013d990a803faf25b0850a210e109c1511055e80132b073b1e0e2f027b6502fe5854e6022204703c4830401465418de4c881c8cc21fc0031414dc9592bf8f0107860f098905b36ae97f06017d181c196a397c242291b2d638fea4369a742448128ef8084460703c51fc89a43158b8d88a1e082060180098a0f880004010292d3c804002c1c3c587c68004810109d8800982000d0a90068007820259fe08082420c8dda478be00610848a0c8e4d48109fc664a0e581b40ca4060c444a07e7fee24d26232b8569e463ce4dcd2074dbaa49e9026115ec8c081014c5928197ddd5b472307669d698048ed22231b49ec90d8d6c4f2940a41523698c8c66ef289465817c43404178c54ca4966a3b49e96478b14d406c33854985229dcb8ca46a94f344631cf232291d08e57068e04929a82c6c4015c20d918e8452c53220361fd1278c8e12c8948c510541940115939a349039e5bb668e20533ea4f0977e2d0c038e2bf6b4d4a1482916300412dc08d3461acab4523014840ad1c0f37899da5039968ca3482512d8256a09a39c3a0d280818f731a6919392d6b4a25040ca769a440f5b78ca478704849a8e24b212d3425a8da01a401bb20a8b689c08041142ab04502560a382010415da60201046ae813afe40a48201047d029150b6ee40a70201046aa19150902a46055279750490080410aaa92080411a05f5d22102980804108be79a0b69cd2582010442780bfd941250201044f0a7020104508acccd240a382010411da502010441879de8140a582010430f9d150178140a40201042ae9200) (PN.w 0x40320e2c201a34360c360200091092c580a0010396500f4a13479945c0d41e528a0ac66ab02b005e12bc1ee42001304001a15200d000f04041ee1756080236041640361c1228022053c721019171408112019100b051c1a7350e84020e80050890028903013e13e81c4c74044828400434100c82bf00476304e3a168b001e04147a81afc45c0cb425fd15804d78b86d58191a440263e380e18021e080e0a2c86eca167b7f0e3c163a0e2f091f72055090790bf819c2919a236a40cb303560971fccd287850e174792448e0351b4aef8625a06c8fee896cc6e248f0478d0128b70fb4d23c4e5196a0800cbd21b1a2a63b7650040f265c044d4b142a435e2825b71683349020871c3ae2791d6f56fb4a250735096300fa54f02c880c1b54c1989e96105faac450230e1195696062dbd885c252006814069404159695744025d372440e347c80d38461a72798d0cc476e8981df243c9a69377801032925286e7864a2221626aca47582541d948f049ae5b481fccf6c263a223e7f04d35285ba71e18940e4ec7a7642523a624b0652347fffbad3ca48ed891918ebe7e1cb490314b2f47e26888483a5b1d07347b7d63022300824d40ed7992601050a8661130648cd759a7a468aaaab4f49c8cf5240e8b4eac350203b2abe6400442e5a4c8c60e43bbd948f878a35347023c650069852672a5cd9a702010450aac7db049828e0804105769c080411422b15924360a382010411da5020104418784cb5958296080410c3ea4549dded029c080411aa892080411a05f09e86d60a602010422fa115162c94945414830861240201042aa9e6808499999a6803261c198684663741a50201044f08e00))) (PN.w 0x2224402622220a182406181a10162030d1f060014050205100020088fd018889058988840290048f056d890f060615040c1b2003080c03c87240808a6e44fe743c04b42a596811030b030f0104000a0e042028023618142e3e022a34342c241d5c24288008301458441854005c554508384050984870f8d020409038318284cf06871241439fd7800e549e03e20282e3e22061834101c18b2042c0c7c400800042844003481bb08b07818b02058e0f830781801aa11a9a94212fead1c741cf64923a2b25a4d477b87d268484c6d3b27034b6d523940525c930a54cb8452349686a4c1ba73dd26a491c289312c366844a322a36a4d1d8163914928cb549240c1f22a5a720852c88700818b379928d858b28786836b649a47796824d3a17823630ad4528a08aca49404942622b2b879b5100f90cf493894329e490041a8fc0c847844bc43a3665ef2252305b3d118e98fe29352c2a1b4d958386d180b1e1b05e49148ee351470705a57169a444d6324e24555c1268a07f6889c8724c95818e9ad231e1d0d9810c08b06b089486ce0a58306de3f3230608b21a69a1e0837a2002346110f08e359668d003da20a48201047d025020104418785a7a40a582010430f9e6802275471a11090504940804113c2c00013b25608041102aa07ebd10a8839e241a7020104155945149e49815425aa41240201042aa9c8a828344721af0b2702b96821a382010411d8c00))

set_option maxHeartbeats 2000000 in
private def check_chunk_17 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨-1,1,-1,1,1,1,-1,1,1,-1,-1,-1⟩]) certChunk_17 = true) :=
  ⟨by decide +kernel⟩

def certChunk_18 : PN :=
(PN.c 0x99959a (PN.ec 320 (PN.c 0x666566 (PN.c 0xa69566 (PN.w 0xb00440a86187e3480042aaa99854c684850b589fc7048380c6927893acafc010ae079ba28016b602566804691c2c20f08c481200c0605f4aa910e859bb53f96093f181c0d39407f45085215702d150c1e400683006a223a4048785e3e2c5026d42434c5fd38dca870840d406599acc861016a21a9c258f91c002048c892267050b5e63801b252f0f3648922086bc1266ecfe501cbaa4d2308499c53e00f821617d1d0d150015a4442c49e20a6909648450008110a44347571fcd88c3ce090216015402afe221438341c1e201a34bc36c4792839d2cc434c1f63206b69a3411c7a211904079140186f728680850f7dd948022bc42b4c1a10b5c96400c15893cd348c31a4bd940f8cfaa234a035a9fb065250e0de226073776496a2461c59d2ca429a2174940e086c3e444e281ebdd1614906ea928a4237ebd900c029043b4e200ae59369c35bae225128058dc66960631763cc901c426361a72591838bb4e230a18d46a29618b82510b42e012890824948841c2e196da61605eb287c1c2097b5a60e0d5a57b2521af5692690063a4c328182299128900ec5093a6a8081c540a48201047d0260201046117c4b1240a40201042afe668150fa4a9a02b7352ea806b8869808041174094080411061e9f4350296080410c3e900804114aaa5e0ed28869f5884a0080411574a1452e0cd02940804113cac1c112a271a1f288504940804113c2a00804114545e614526020104611542c4241240201042aaa48682fc640a382010411d9200) (PN.w 0x34c5fd38dca870840d40659a0248710bd38923fa1121f2a8f0f9d8127595f80215c0f3745002d6cf6621d002c606e62a24e5038e4c21844fc6d0c1415913c788a00e1815c090b1278829a42592114002041f012267050b5e63801b252f0f369d7202388e1e3a683e288d0060345fa499c53e00f821617d1d0d150011004a63424285ac4fe38241c06345e04407549fcb07c04b9103198663ac87bf8b89220e0a0b8f858a2e020068626918637ec325213f499140f8a7247b4d3a127ad25038286644f139086c984381858baa4c10119c296524e0e1bbad44e0977544c0e925ea2ca0506c0649a40143148d38b05fba4a29a628836c74401e5f49c6417849494e18945214a39a8cc7468757f44a40ab4ba4a036918386a23e0f4286d392cc230d9a71e0a67e8e0844cd0450207169231250540d1494c6568934de280900333e56938bc2797450300ee2b6d30e1cdf444a3ac283a29280a89086a2201554e0c78708ddc4983e6c1f04c74572def49e7417bca4b034f38eb652008cf680d38801bb2edac4a040208830f3ca04814b04020861f4d500d6408149040208fa04d50061748149040208fa850a29f7c6814a0402089e550a284cb09401008228a8a085b64c2480402085554a040208db0f094e681513c2794138203a3010f1c3ccd000889902a2080411b0a900804118aaa069b5029808041175498080411945f07fb10296080410cbe71a1d60a52582010442781bd6441250201044f0a8820104408e822b54821a19c41048e080410476c21a0513102a008041157599a04181d2a68010df41260201045d01a00)) (PN.w 0x121108041c1720130015010327b208362e14181640120e020e400e6434200c5c0c08345804804031800606283e403218181000140c0dc470044854387c582c4028786422084088d9002050709868084871a5906200c151511000c180a02150a620436261c340424123e0206342f443024043410748004280810202b08787898c0088010004888d900651000b160e0c120f0b111f040f05a21824403e0c2a000c2400283a3ea42c7c3854386470202c540481a00402343e102208141c02280e36c4204c34404024802c24645c484248f4a0319489271aa613113709814e9d2a4d2104df9148d66412928071392581916ec934e8a094522141228140e0c114802f91688c1ebb092838754c930b8434908a05c14c150466d0e838575c928a01f4b4940f4e8524e4b176a1148f8a1926071cd75140e843a48841c81de4503e2150a4c1c0b921269b82414c1424f7d27118b27a88018fdbc43e060c6121f0706d4926a5885c29307ca1a949a401a662488aa021320a48201047d01c68775082940804113c294080411061e6ff20a582010430fb3800f00a81413820982824080e840702030a3d01228a33e414a0402089e561152c01470402082bb48040208c55506910530100822ea95a804005281008237860a8812a5305052101d080a84041449504bd4fc00026886a0080410a8a98080411845dc80290080410aba9808041184555bf2814537621240201042aa9600)) (PN.w 0x7f0b3b440d1e171c005000560c42042830161a143e00341034329d452cb5515c49fcf888604838c0300810e8f8e040607078583000d02c3487c183044140854584838184a294868e808b00048c06848e8d903869031d0d2014060e130b0f111a88621e181c261a183e20142c38036ee4540c3c60084024040c1c74805a08680900c890d8607058a828215992d07504b0c80313831712f500402143c282208021e0c0400143e85c461203d79d28801bc13849c382d51a2118152512625039c883251c0f94d158183ad64b4e4df2c311480a2b148901ac9264524c1083a4d288513d0e8c02b649380c18b0f5940308304e34d11702690e8e027928441d41d549a4304ef24e2a6a0492612826d92b4c18047eb063a0e082538ca470339c4504a62b822018357294508feda1a0305d467698703b952241809b6527265555e8841c1211d1a71497914d25178ed26019ce7884418fcb043804082d0cc981c26951994942456a9348164404500e23e62230712a790881ecaf093073ae39450067014a4a0723d17369a982e4aa4e180927d0f838c8cc930521e49283fc79a9307d93774d13010082308bbe6c414804020855d4d502ad90524100823ea0e3421e55234d00853492c10082213c015bea0d28100822785281008220c3c0c79a052c10082187d281008236c3c157b2053820982828080e84041470f26a8029f848d00b6b21248201047d02051415db49808041184550c4c1245149708690080410aaa9d4049c20a48201047f01000)) (PN.c 0xa6a955 (PN.c 0x56a956 (PN.c 0xa99955 (PN.w 0x2a00b855fc1c64304c303cd4103941e4002103a143a08042c0605dbe7a237b0633801e16051717177e0aab52bbf8406ac0585090f19052c04c8685cddfc4011106c881d0089c01ebd4306a6a42e500062a469646f8f2251051f02cd14d20d46dcc95fc9af442a13007a00a64c0c063a0c6a977da1f7f3906521b3a20201e283e22541000a8f84070b01000009010d492f4819fc8441d02530b404dca56bf8c91ab402a87913280158f94830257a88e01e1553c39144014bc8c1418d14de66420c0a489658010014d596e43d75fd8090508000093060a1d68bf81068b9f8e3ba71a401829029a887c7a011c005c7c084c745c441edd41c363e08280a3c0000020828353b20e1f15001801180406090c0836b0913501f7ca07469c304cd00cd30e0ad57c9a60e0264ee6b0ac9b967169a6828437ced90e0ae3f0d4a039ae0b78d3470651743a14090c533c4c050b75e47a250e607d3934c1f069e7906270e0366a0eb130570ebb79958f8353af8b138544bd73d938190f409b4d2a17c3c769852321864cac943a50b5a401affb5432b2730463d638076bf45ac745609915d959423cec2b2a21562c50e83860499070940caf1d899401c1136534d063e903563e3a3f8836d281c116f30383e06ffd06ecac60271a8d2852066f9d62ce074141a25a68c04d8e8f5074725cce45958b82385db470706f47b520e8c11732e34806ea71c16523a219d7ac701812c6ee988e385027b4d7278201046c7841547f5a5820104427801def6584940804113c29c0804110de017758860a50201046f0a4514c08c40a50201044f2a5020104418784eab518296080410c3e81451373ad6980804118455346550490080410aaaa00804118ea03aa07d60a48201047d02702010467783652840a48201047f02886814d281828e08041047694080411b61e08683960a782010470f1200) (PN.w 0x28087c500418200c042000198f0870d8f820a028f000000820a192905081c1104161f0c0c07101517e21e4002103a143a08042c060495e47c0010245424344830602853a3c810f8585890305030500050a026b48308030183418241c2c1c14643dc870f8a800c008c0203048604449102081f1803140505000a090e7c72002a3e101c2c04000024043409502070120150119020402050205050cd048b868384020103010400101739190b0f09091213161020121e979226321a0214280e1000240441cb4418081c24044834485020803c788888c868184030106050302104d01030019000320170e1a18140a6fd22a06060606302e08041816405c649270adf1ec8ac7f2c8a43807528121f0343749270c43d349306251e5470560c8724d18087ade63a30454222b060e508463a2a78cea281565d2d0e83835fb93281f4ed7d15941c1f68940c404a60f834924328031d0c1158c034485b4715165d126953860893054216b55a3838468e231d1c47fdd1582900ee934142cc048e383e1c248032db9d260285852e32b2613605260e695dc8fa502010441878332e40a582010430fa451412c840a50201044f2a702010467680358549e00101a90492080411f409e080411b1e10b0e1258201044278046d541250201044f0a7020104677833f88292080411fc09c0804110de04e920a50201046f0a0001318a2a817c8eaa81aa086a0080411d4098080411845d3e020a40201042aea602010461154b44a05142db641240201042aa9200)) (PN.w 0x387c54006004601018243023a48800f83800b028a01020681060ca104200d08190a0f040810060713722e2e1a0210301618102004403da42c68686c7c007460483060453f4898c8680850a03840009011004468880200c1404243818384c587cce4880e0d8b0590068182050084a4b91707150809020308071e0020af220e0a3e18083c1e08003004300c6d21720080a1902170009120d041632143a1e123840020c1c0614188c845c2480641c64044040002013028860c8f850d040900820382086b311c563f994824c1cd2625159422a5091c1c2f11f5958c048c3034d180a680f6503ecebd24c150622cb6980a13e194c700f09954983132c224d2a844e9260f841f52b2815593d50f81ec1da938577b5a43a386138a4a0706dad369007bfbc226031d7e50e8a901588ac948df144a064bdd22b2609075158307de2634a2a1c89d1582f3f788a00f0d3643a0e181b70cea0514369340a40201042aaa502010441878259c40a582010430fa4514154640a50201044f2d47068bcd8685e58a0001644869e0804103c29c0804119de00b120a48201047f02702010467680344449e0011a590492080411f409c0804110de0045a50294080411bc29608041109e0148f920704158e481a191521a50201044f09000)) (PN.w 0x4838b82828c0b8e0a0a1004098902030b0d0110171620041c01b7622a36321814042434200c08401c242c7c140c400018180c040060110e41e201c322e002e3c341c401328a410647c403840180c241804516948e838684858c0e8b0710090f02012810281c30343c2464001c2082202a1a320c0e241a1c08341040b3443c64141c300404102808048262c8b0e830210038d09878d8483d5e90c1b1f080e0808060c001206048310883810b838384900e04100332b911051f12051c0f02031e03200c9910e4d1f074752617a0494a3107d2422a28d6a4e3fd512563ed3a92281e10fbd1815ad094d180ab1736980c0aeaa0c981d026a44a4215fba4729401f114930ad12803576151583082737b1c03716b5260a8262433482917c250e8c0925687c0c278443a381d0a24a2c0b32563012a09cc741c1e2199940a0b9b291c1c2a0171a69557494934edd4c92919ed9281f36ea514108a1709200fb5124560b0e7522a24a3c294555281a2a25142791402824895b4c1f05630369829e8ed24c050d87096504e09502260347851159290592938b8c08a61848b95c900804118aaa3b220a60201045d524869790828e08041057681450bd010290080410aaa914509ef502940804113ca94080411061e08ced0296080410c3e8e0804115dc0848296080411a9e00577d049c080411bc09608041109e015acd20705848a068421cf41a50201044f0a380061ba4aaa045d21248201047d01000)))

set_option maxHeartbeats 2000000 in
private def check_chunk_18 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩]) certChunk_18 = true) :=
  ⟨by decide +kernel⟩

def certChunk_19 : PN :=
(PN.c 0x656666 (PN.c 0x900 (PN.w 0x17189914220da03f95099e17876908ecc414dcb42cddf8000442008a1043490022c8070027e4e2c22fe249c206530f181b2f0e0e10000e800d555072ea6021a2fc0359f36a30b8a1688c0c4c8a8c8ad39fcd09cc8c4bdaa42cfe682840cef0ba7c828858212aa600817800324177d0e42040344528a501e8672186f00122032442abe240560a3612462f53083e017ff5926a7c00964290f300166c0a000f44a1652001ae49c9c4b005259388e16148548692c7fd2e061960105d869349030f58a663a060b555cc941dd4a6f1a6930534dfb509884197485910383987d870a09a848e41a00ebbf14b1104176646130ee49f7b34d2523c07464606bb4abad341c71bd81a6939ea2bbb49076cd0ca64a460cb9c8ca47438e0dda496445988a49a8cf4f5940fab90b7b2b074b52be63e324cbfbec980bb861e5a61305bd920512cb4146df1958fb45ce434c1f8d8b3b69a48f0edc2ca0001f6b38089a94144088f42d29136cd248e824a79911201c11b8c50880140c4fd2ca08c291b21930f275a2831f020875efba100132d754b4b102df4f66b12010082315541f79c8c14c040208baa51157b3d6944340b5262d2c100822a436327f3cc34704020823b54d024ae6814b040208de047040208aee2058bf1b052c100823791201008229554251c20534a096504708148608c203c081d080e06083c55d2382010456710f47e40a58201044f2258201045987c134865824c080420cbea9a088220a48201047d026020104611550c48258290080410aaa91a1088cf86a9a008213961250201044f09400) (PN.w 0xb8c4c8a1106d01fca84cf0bc6801476620a6e5a166efc000221006bcfa1a4801164038013f2716117f0dc310b3f9a0a1033bc2e9f20a21604c4e8a1d470c831d60184e144a0d04246500ce62fcd01e6636ae7c18f01b4439753010d17e01acf9b5185c2702440766034749300fe5096506a1b2ca45280f43390c37800910192225069038da30ead003fad1a00261e6c6111340d135f3c7f601454072c08b45282c86ad038faa829f3e21400d391852001c5bb96c4b00512b4e9a258fdbaeb8b2c020571cd6422212a3ead34ac4d9e7b689a3655de28c800820126bd8464620e15cc881c1bdb6678504d5cce0ad2c47b077a9948089e99fb261dc67cd26920625360ec8c0d0c3665a593451fbfb1d1b5e279148e8c3a4331b0a0a18bc692587e842261bb66611493532564349074f8cbe6503e740186c7064951f4964027daacc7c6707924984c16d6883c282012ed516222216e168d2cb7c45549a98310c8ae42b1f926c7564c0646f4f0c94441a1c7d9400035a05a507444130344a0e6d80b8d34a41d5cecd896153a92a2d247415f2aaf8900e0a0c081419077518336803a09982401a1efa924101d218fb261e77724163e049c5f0ed24a0280d9d8c8a06b6d332b075b9a11640324dd846daa402010462aa84eca398298080411754a1a108053e6a9a0056ccb61250201044f0a88a82c59f9a58201045486c60950d848e0804104768e0804115dc40db81560a58201046f2258201045987f336a409302010832fa951011a5498080411845543390561240201042aa8c00)) (PN.w 0x1105161b1907151c1e04200c8af21a00283e1e0a2240240024100ddea04200708091817040d0c0f110427d058f8381880488030005820d64910d18070d13161f2007180900087690783010988840b90030502057f710f0201130f040f200200020ea0b2040a401a0e1e000a34003c128d84425801861ea319077216114932417e92c99a180452001afa58c9808144a71978888f14b1105b2e3662328ca5247440894961541cc222221072463a2daf24b2046fc5130c95da887c648bab4503e8f4d24b3399e2524a1849226114ab1916148379481d36a3d0a088608089868a5ce4963ea7b3a25232714515937c6b688c0c137b59958f82682c31d1a27eb110808497e8b0a06b09c8d0bb14925090c1141006d9e8a0002306ad94133add4894444f9d4460ed744a1d12128ad148fa210e94b31003bc8298504b14148408c203a101b080d04071472e300ad000a61e12ca0521023100e840682030a23ad24540878a4b040208a90d893bc824704020823b822a04e54900aa084baf80002508834c04020845560159439048c100842ead3341a0059c01e00924100823e818056694414c28258a0a42046201d080d040614555a75029788256080411aaacd400e620a60a12c508e281a080c840442030a3f611c100822bb80a4c414b040208de038d08592a8f340143aa09281008227859881200530a096282908118407420341018080e28ee0382a9dc13a2a0c852824804020855560148c014c28258a0a42046201b080d0406145d49c00))

set_option maxHeartbeats 2000000 in
private def check_chunk_19 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨-1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩]) certChunk_19 = true) :=
  ⟨by decide +kernel⟩

def certChunk_20 : PN :=
(PN.c 0x656a99 (PN.c 0xaaa555 (PN.w 0x2329bcad180e04828fb4af403a0042024502018407c2c10241133488850d0b8c8a8290070306038245e8200008804c4c1824402424309488105008008820f8c06030180b9a100050a13050b17200a02100386c200144022021e080c0816042a2e041c605c803c68040c5c406420698868082068781879008028504023c0864041c006c0c3028802470415ac8b8501008f8386050c018802020fc87c15b0953099fd10d4ad00081088c058f82038104038905878923191e0d1f030212070005170a1a3ca2392898d66e4940018077ed241c4225f18e034592c8986049c444c0eb475a482705c26169431b0bf2472a1f689240f316028a02a260b45002591fa220707630e6948f306aa4947471090f8c041fc924ac55aa8595130afd49200c137455959302f7ceb221a192c5248d1682a8a80609093046ab5c91c1c15bd9da51402f79a34a491194f664e307bd52491c2496d250826c349202430cdd9958c04fbd131a0637189239459756920a6a304492901c3f60ca82836ff492300e4296c946bb0ca494347be8ac1eafc8430309b5aa2b0a0fa9a4644315a848870326a430280ad6248180fe8806908e22ea0cd28954f7448c4c2045924020104555541df940a50a11c5056501f080c0405c2031415d5201008232aaa092620524508e282b281304060202e1018a0eaa9aa00747522a8031a7410c0201087f024020ac201022855609d0a051c100820aeca0561354a390d020868a434374e2311565c1111c1008208ed201056100811b2ab05d0d02900804115564aa0046f522a8018b641240201045550e00) (PN.c 0xa99955 (PN.c 0x596a99 (PN.c 0xa6a955 (PN.c 0xaa9955 (PN.w 0x4838e0f838e83000e018f02a4290d0b04110b1f0c0110101012076cd01850d90008e038284830384034548140c7c501c08101404400c710208401088f0805080f8780878262f10d050c1109170e0b20011a0641f22a0c101e361e000440183c052bc4145c54140824042808681081dc480050a8f00800b0f8381038524c90011021300050f200408020880922e2004023e0a0202340c2c0880441c346c002408345008680881db08c29250a4f1271c2d712a25191238305cbfa4c2b382f92381b68b291c743cf345630e0d6a48270b79123838585d3b2b07be5f92603040713b250306abd268aaac3693472f37b4544c5ee322b0a2a37ed6563e14a57ad20736e8e48e6a27652c7c725c48e286fc222b26c744126171879482926e25262109214a0505183a68e0c0b39bcc941c2151c19581c77a289470114349030119ecad207c24a3ad9795a48118180bdb92618022148c61809520a382010431da6a803d9540a402010455530a88600a40201045d5240201046d55436a040958201046aab1862000a382010431fa382010443710193d40a60201046e2a6020104408e81f864c000bc28868176441a382010411dd807c2917480003f42980848042302030444174990869c0804100bec000c06407c2a4f412682010410fa8515b2882960804102be9c0804111fa037820a602120108c080c11f448aa00fa29a0804119de007535270201045be804048694080411fc0c9c005220a48201045f2a382010467700378649e0060b21250201047e01c00) (PN.c 0x695a99 (PN.c 0x999995 (PN.c 0x5956a9 (PN.w 0x24fe0e0f000000003e06400013446082018414ec0c78412c110d5bc88c004033c81000190030e808e7147416520393d2215287824805f028a9a8e7e8a9a4e80ccf0a9000d442871fd6849f9ed30180c784c40883843fbd011a0984868c03072ea9000f7f1a131e593420481248a632421a2a4e2640cf00a40ad81fe8037f171f501501020b38183ad7925ee4a66cfe348a88c0147c1222260080dcccf4986cac415435581688d093fae062a238b098c088658c9596c24267f152a02401544310aa2141eecfe129234082412121048514345413f175d807060786070325e27001e2208065434b04af7004e77253180123d1e231415202ab2c8824813002a80c6c62ece12b88499301a21649207d145709a42387f440b4838800252682b328e431f188776d128c41f8a8ac1d3de13da60306c716b4b1f2690216962808627ad34a4149e99a782eac1ef328060a8d066967009dd22a26e2c31258e05bd9eb4f1c0f7e5769a38642010ce0ae23bc45639b674a2b143aae616905218ebbecac6023ff359c144ef148271df89968e70e5e3225030716a468e3981efa2b0a08fa8a862895855a2a34707159bea6905625dfaad1c551e2b4302a0c8214d1c184362b9a38a0921763281f2c549239528d66920714180cd8e0c06482d3281e1d929269c112ba8847c80a949e280df46cd6a382010467700e52240a50201047e0268201044378115ab40a88201046f0a4020104455570a8440a80201042abe407d21a040a682010410fa78201046d8e8aefa40a40411c1056100c11c7498080411023aabfa1028e08041047694080411903f0fb85028e08041047e960804118ea00402c169aa011a25049c080411f40a00804111aa82b2a10290080411554a145d3b20a78201044e2a70201046417c7a6040a682010412f9600) (PN.w 0x40227f4a1c606922190a2d021006d28a1a2a09f8baec038303c3007fb0965b09099fc54a809005510c6e5ca3a0b2901c9e910a943c12400de12f7253367f1a4544600a3e093f7230043e6a065cfef4640e4c022f041c21fde808d04c243460183823484141eecfe129234082412121014f5a13197f42170807110e50035a1777901bf8b8fa80a8081059c0c1d09f2e8003dfc684c7964d08120492046a849cee4a6300247a3c46282a400ce821a127f5c0c5447161318110c09da1050e3fad093f3da603018f0984df29910490260055018d8c5d9c2424f64b6b83c06fe061674ac0e9c321ce4a209628c7c35cd20702ddbc5f8908edf1a9cd44f0dd9749a3815130ac45130821090f8c0b93cb32b0a4d4c554a128c4b49e8ac9b0b5af9a40f835784d111c1f2b6901a395a6e23b3473f2705d278293defc81120af57f31da38309d0018d07062b14c49a39c06469d34b1f08574cd628a28984091c736baab5a78e77430432b18ab1edc68e692712a4729552b2c6562809cd0b9c482704a38ee6158e7904b3b382b1ea66d68e7654c324838175f7268e6a20c1a4290104704158403046d716ceac40a60201046e2a88201044b684166540a60201046d2a88201044a786046040a78201044f2e407c1b8d3d829a08041043e9e080411b63ac0f2502901047041584030471d26020104408e8780609828e0804104768e0804119dc0ff9150294080411f80a00804111aa80668b660a40201045552582010463a80ac2091a6a824fa541270201047d0488682190b1e4078800f412882010410f2402010445554776ccd82a0080410aaea1454f595029e08041138a9a0804119de006e66060a50201047f0270201046417f300b40a682010412fa782010449869f27240a882010430f1e00)) (PN.w 0x1f030218050c110b0c030e092650784900f858e87040c018c019ac8c8240400340c2c3c60700c801441fc414083e30243432100a00020629aca0004201105110a0a010b001314d3113808c9b070383a480973f9a05d9071407031703090e200518030f8a90588828085848c0c820c0090025a2834382c047c0c04086038304053a24122806063e120a242c081c063ead200041f12021c1708000a010c0ccf90507080002018303020e830f91e6e83444740c00007c604868586857644121a320c0a040a060040003c2faea1c4e3a6958a48290ef7576705676c321f1aa8cdd1512eb99e934e0c50c4300a5027f6d40e1a30958a16b6f834f1c158e4868e5611ccf8d40e577e5456140fea68cc47381eecd0e0c04a85fb47180c817968e0f33e418cd4accc0a393022295b481c49924f69e0b54a4bad20e1d048490309023a2ca0185699b1a38a08988cb481f3a6f8568c881116a2b181e46d56947053ba2503a12369238e05db72b29255eecd158e02d26832b077c36646904e339adcd347131084da312495228a01567d5d5a81abd11472989c2d2850042782118101823283e656ba053410082187d3c1008236c747e7ba0520208e082b080608e3a50a28d686814f0402089c54c040208811d675c8814704020823b4b040208c7505eca2935404bb020938100823e81803af18415028238a0aca0501025080b8406140bea40411c1056100c11b5c52e9e50298080411b8a8e0804119dc05e4790294080411f809a08041199e00e16902a0084f04230203045f0278201046d8e02c882a008480423820ac2020238e14010082262ae509924e040208c02f83a0c824b04020815f4e040208c82f839e0814d04020825f480402089aaa99a24815078278a130508e782b78141c098203e1018080b880a782aea8868775d40a682010410fa40201046d554479f40958201046aaa6820104677803ab340a50201047f0258201044fa808b3b40a80201047542aa80a54740a40201045552400)) (PN.w 0x71e1f0317040a0601040307e09018f820d830a8006020b020d0ba9130b1502070103010c1c0e20ab322e2004023e0a0202340c2c082ca43dece000e90c64a9fdf14c80f00a0e2c26063e2c2620001c020d13209031f12050e05000116011cd6e20c2c3a3c1a40222826082e0453046c101c007c14200c583848689cc8686888185828183030f021042f106150105200003030101040616a21e1a1e0a1a06061810380c4009752051600041f00000808000005043f50785878384838001880e071015a11c524a226824d1c075e6c6928e4a39a481cb0f8d1593025901b2b0a161c8764a062d95a2e2ba5128e3a24ada48437b8238312c651cd424ca79331f2091c1883b14907969e5207c216dd5a41a821c893c636a5048e681ec51c1c16c979a58a1d95087c60828648e28ab2724f4a8b39d250a847be9311e171a49e960f03ead34a91e914623060e4ac0c3aa74563e0ffbe4d1d095f0a603640e28a894c34a40c04a4b534c2b07a05f630281b65a4a0505b49865230111522a261cdb5128383021334845061c924151d0749345473164560e1f05e8d2c7d05d74b9201008236aaa1b28a04ac10082355520105610081142ab31c20a382010415da1861234a6020104688e9438849e080410c7498080411023a1273928868121b412382010411da38201046770028054bd4058421250201047e026a8037ec40a40201045551ea83300a582010463a80444241270201047d06407c313840a682010410f9000))) (PN.w 0x4142a0a020e10062c163e2422a43410182c3c207c8020083008ce883010f8e019003838101008202642834304c503414607c48383018cb085858f8703800102010b0010774900050209010a1f20010002009c02200c3e040a020e0e202610245ca4003004206444804428204c0cd3081810a850a10088b890284050829152006041b000106040a0303dfc2223c101c1e0a383e0008040e4f645a41382dab9b2925428791715ada12b180a18a569253249aa250781e0d2624034b8bb292639d8d15130eb8493489b9274923c51a42422b133290060a6f88d2c71965a490301c2f9ad34848de049a4b1e532470304bff0696020bac20d3018119079a493b9514d06c64e90e0c122b893524280341959029b489206c32c1498562d7e62d208e1cde4904c0d1070ca0989b0d49896e0f5a480ac332d26a55e926920679f4644a39c325251833ba46c560980248136a7b12623828f683472930cb9159306e6dfb25036455d2612a28de91d1c109551a68c2a42a8ac6e055048e4d9a04a484878f2526a585cba98a2a81214829a084904238203045d0a4020ac2010236556c4e4148040208aab2b040208d9550a013d50050908248040208aaa48040208daaa87dda812b040208d5554e0107166a07c2947040208cee0039ce834a040208fc048041584020450aac12fd40a382010415daa680df08298084804230203047d12a6829e0829a080411bc08aa00c8d10294080411fc0c01b7a02c22a6b22802bc49298080411023a17cc1248686bca68201045486c1666432382010411d9400)) (PN.w 0x5f41154571391d8074286062f3c21a0a060a16041e40000000240995ded38e89068d038c9fc04d425e420944023e54ba36004b00146e1c1a2720a053d615e3c2e384d435c53800bec91fbd34053499861c98121c3ff3b9070900090d0b060020031c02a68ed1812aa8706130e0dc03b96038e494341054f515b1960800a7a5004029a363866a2aa2031001cfc2c18bca46717d1060661b467d035d8059f20c100a1c0c041c3e0010000fd774a23177f66031e0e2f203e0a6c0710130a6802aaea38cc02c1c2d321055a82a0008c95c9c0d3d1070b16c6b8b8a804ad358921a01fc01d9824e1081f7f6a281e2267013c1650139591bb41213269981908cc00e89846948c9a45115585d6145d1fde0943e2a4b6c42a54da32926c03000c380ef7a0c051b180c0e0e1f010801048d561154c1f6b34126050fad589b11c0ab5e615a482abd56f32b0a0bf7492a248fc2307e34c487f2bb163e31daf6a1802d3f5b06300e155d8ad28a56c51fd95838474fadd0ac625882492395216c4c9870e84af1a50293503232a26ab8837698005f4464d1c1d1667fda42387662479128ac3fef3048563e24a589842a187ec09249486a474b25070b57660a2394030b527b0a06050d15d9491031a753251804240764a062d4b9ad209c11b27ab8564c1cc04f54251f42291250e079dc0b481fe1140968e520b4b3aca4989e27d59580055969e3120605cf3e7f8922a7493fad311ef198e9a624832515cf11c74bac41d8f844289aeb4626435e124130246d6eb0aca012ad52784c343f0252d82407f5a5a40a382010411fa3820104677102796998294080411f888aa01228a360a50201047f0238201046770354904ad407e4890494080411f809aa013335560a40201045551c8a81052319c868b24af1848e08041047690080411b55530058e60958201046aa8e00)) (PN.w 0x206403a003208140c0c041247644c48805464441c78483c4037200008221c020a343e06340a141a4430401c2464004054203c1c81b00c02022e24000e083e0e0825e81907080c2000020c0d05040306c2020a40360c360414040c0c16256414605c782c784c2874407c283a08500838405010a0f8300820197391414080e0c1007051f071d172b922900ac4e0a39482606928ad446f490062927a48471e6712399780940efe095136b094b2207cb1248282d028ac7c5ac2456300e48a461b43f28e381e5e22b0a86579248e0360886818217f48c427c05209c43f349627b4252cfc9a8a40c281328a4959fc920c50014b18229cd2593082da8a896bb8a49502c868948d188a5a499a7691ca0864248e582d84ac4042cd45c5630c4786c4949413070409205d380a48a8887e920c9a98a4179a5147074d4c123a3fbe92b2608909240e0564692c5b8e4a38682e4e91ca826054904c2eeca25074fdc131455011990528100823f8128100823207e3aa414704020823f65500311052c100823b810434ef6414704020823b500f8539052ca09228471414840a0603a1018a0c3e90080411b55525120958201046aaeaa80400a5820104750158201046caa89e8a2a80a388490080411554901f09a20940201082afa4020ac20102365568064148040208aab4cd00c13540a84424b040208fa05ea005a94f00171147040208cee018890d28100823f0120105610081142ab29b20a382010415d9a00))) (PN.c 0xa6a955 (PN.w 0x5030220090505130e1e1e0d0ba2140e36340e04343e04080a3894e4082c54100c18040000040883bd8830180070182900f830381007031010d1704030404030204082014522c2c08301428001e3612363ff1e42c34281c1c44804460245810166a4020c081e12083a4000100e0786242444307c143c1828603c601bb6c8986870d898b850610000c040c611456300ba3f6d28305ff24564c0d0732c9820125d85948c3bec8924fd6909493065d892070267c490526e2c21f086517124130246ceb4a490696a865601c19324926842bd158f824470b481809f8a7692343d0324a151174114928207086860bdc7490345422a4a4543f2943408891aca4044872494520c1fcac94696248c03953bc8a82886b6494562a5494d24882e744340cafc521184c324903a0c02a4a1e0d7291283834687348090dbfb7636346c0528a8787a4440eb5cf22b031645d158d552e692438d420452505434a4827769e10e0c1575a9208fae874523a238421818151e51514085689248d4b88450343dfe26690080411b5550b3dd0256080411aaa901f98120a382010411fa40201046d5502e5a40a4020ac2010235515c003ea4148040208eaa2b040208d955042488d5400fc920920100822aa9043438a7203face424a04020821f3015b1c1390d06fdc8a455b305201056100811422b12ea9088e0804104768d409822a80302e4940804119de083a218c0201087f01000) (PN.c 0x96a955 (PN.c 0xaa9955 (PN.w 0x2950601b9b78405c0019701842b480a01c809a5957c41800d097c1a2b452b4a24afe7ec6cc7cbc38c0e88404086c4dfc1d9024903d24011fcb84017bf0e9028872c903f9596611d3b47060e018011330a357006bc1400bbba104371b9b812a9699447900485c061b021f2825222b7f07d95000c8903820f900a8c0d8b067b8ee85448c47c5509fdd8a5b81c48913e44c748e1c6a70fe7400582a1816e1a001f130602160a1712151214b312362e8a22be560607000c88ac0cd6a3333202d267f4612261e34421436d0f1d96ad3d0227a28582401902d22800687dfc743158d02cb5d4b8cf88402260e258d9a8fc0012937da016c257f485a526b166f1e2560cb7249200013b7aa6890300bd449d44c1c0ee82469213e36626d00ac14d5bd9492891684b483d041c716968eb89810d312c10f1ec68300e0cee5f9c220785fa286563ed2bcd8d2cac3a37bba846460bd5b0d309c1a28cda6248c9c86b28028bbed66560055dfddc42b200865806960f8f406cc948c5d76d9a58407891ab7130a41102e5988e5227f7b8d288ee4af8da610961ca1b220368d5af64a070718c4ca4885174bd958c0445095713131190dd5a5a407fab0d9128242216e4a8988eb1b12ed208c931a319590b212df31f080feba6646303af6bad1d0219234403040f2e4d3083ef3c99a3805d5461319181b57b86ad20105610081142ab05358c60a382010415da40201046d55431941d8256080411aaaa454c211102980804108be94080411a21f06e75460a582010430f9c15439c09dd807c261ff584980804100be90082b080408a1158cdbcd351150aa2a824704020823b4c040208b7d0030044b0528100823f80ac100823655423923cc148040208aaa47040208a6a20456d8b48040208daaa0630c1b09201056100811aa896080411a9e00e5f0568e0804115dc00f474b61250201046f02382010457710885740a50201046f21600) (PN.c 0x9a9955 (PN.c 0x9aa955 (PN.c 0x56a699 (PN.c 0x99995a (PN.w 0xd11090f0505090e0a081c20042bd020813058e2b269e96a24008be030101c0c3c7c38244838240559c80818c80088186838d000d1038790216050a13161f0e0512090b0426137149b8dc00794a1318689884c0644c10641074381070088070bac848d8187890d8f0789088d106f691d1b0c1f14190c100a0a1e1a041e90d85838986818b8f070e100e2bd902040b0d1f060d04120b0c0e682200001612320e1206400e2424db640840104c1834006824747c803bc8a8a870f8105840c0202090726b1321412187f4e2b0a59631546480f503e08ac10c01a228c93108f18a407825188ac888dec49280a085211c19681da504839b17322070469a769246c2862452922929e6c81653cc45b0a713510a8894941f9a4844a3644948da94349064ee852024addaf19290bbc92b26a5b19148c28db892099448648e84106ba503c30b29e54c606a503506181282190f9292869c3923211613cf4944a40c28de292116bb8a70db52b6918984f6a44a321b8aa2511108a90c0b072f892509424a711f630c9424020ac20102365562020a0520100822aad201008236aaacf6412b040208d55480fb6014704020823fd00f87438814e04020841f56a006510528100823f8120105610081142ab0b385028e0804105769a080411aba00e3b10298080411f408e0804114d440b5a10290082b080408d5447040208aee22d3105281008237911c100822bb800b87205281008237810838096ba42a204b1422a54910d401008215716c301bc528100823443e0c9f2092c10082187d8c30a80540100821d7528a8532568381d4424d04020845f530c1791052c10082197d201056100811422b058ed308698012382010411da000) (PN.c 0x9a9959 (PN.w 0x38087078407068b0f860000862e281400346464207c28000c80801a134329a1e4e34fe8c42fc76d871bb24202064087c386c00180430503c464141c0e063e1c36140c000202223a2150d011b0309030a0c02201e33e210c89820c820e87020e01100e0a6d6911f44c0c404489100881fd281e48888828b8285808506000f1006e5687c0c1034082c144838685830300d40a040c021424221c3e2402000d7421c525a234b7b0b228036697122420e18120a3e083e242428180847cba06100d061d101f0a060a00001f020608100a10281a1c3e1006021ff221e90120e662d6c48231100806a23c5b86a493f0daf924918551e5325080e632664a461a8e18d44203c37b1a51fa961484606544668e5409f892d386c334bc19494a94fc930fca7724520e2a54d6c946ca9af490565e9b2ed20a42107d1a484c8615232a2205111469c7eeb2e22a184198d1511c55368fcaeb227490302c9cc4d288f34734564c09d390ca8a720d04a24a1eb0bcd1c0d0e3ac9a8a39910f8b47253f9a9140b97aa69209c3142e1a78186fe1434f2a0c054067e4a09a520a012a55594011484f5b292804c9966a0902e0de0c881c843851aa56a00ed8893810082357c03e1720928100823f8120105610081142ab73c91028e0804105769d400f1ad0290082b080408f544a040208d10f9b220814b04020861f50040208daae12b6681510424040ac201823570e8a85367a2a0e1551492010082268aa415ea50040208822e050e2845104020845d480f89728928100822a43e0bc1a091c1008208fd1c1008229a88a221a48040208daaa04dac824804158402046aa260201046817d130540a682010422fa4020ac2010236557261b20520100822aad28100822a4361b672480415840204508ac9f67412382010411da882010442e8834094a2084808158403046ce8c2dec41280201045d1a68201046ae8272e140a60201047d01a00) (PN.c 0x5999aa (PN.w 0x24b383a39632930716063e4007c0c832e7f282e707f721b0011030104a7fd6501a2e5cd204fe5ca66864580a1684dacbd41c430645e014dc8b8b088e040ef21a16b4fec88e3096d0d01ee9ecd9810ee00584481b5092c7c9e784345b005a5ed700de30002010045b555ae017ca5c801641459e840bcdc3815fd87260f0622b134a03f9c1a9c82aae8d8dd24f0a11521fdb9d4f8e08b1247e467e661e620a130000e8dc093af2c5a504820786dc3d4f260f17bbf6270d83079fe9e54f3f0f60d469c520ba3393874948e216c02c89e3623e9f04c3f2175181f64c301929b68c47401894cc65004b6023a4c1f1ba71b8d6924d985350d48261e3b16a86948b87233951120a47d049f88903017b8beb44721fc2af8644402fb37cdc4e23059bb1052a9c124d86d4e774a4981786b83da9494833b5cb3b5491b05223bc6148867826a7d1486014b9a47528d8c101b5a8b1286da8344e88805233c0d0c5c0d8d9555a404da190ef5f5422866561211ec836093ca05780d18d8102d8316d0881c422cfc284c4ce64b5e3c18180479ae235aa44c0b1dc2a2b4946dac611708924681bef73c4f030da565361f90057dafb4703170c5e627a30062385055614a46370ea7eb89446174e8ac23498184a1f57b8524b1e656c9c19180660b9a61e92854fe9081ca56a459511ca5f78b6a94080411a21f23548aee0296080410c3ea454a32c3e60a90201046aa2b5007b36e1c80a90201047a82902010450aac2d9740b80a382010415da50201045487cdb7a15980a382010411fa58201046a780105e28f80a50201046f0268201046ae8077effe780a60201047d0240201046d55458e67d8256080411aaa9a0804111ba035ddad9202a2080411744a2080411145d0502242e029a0804108bea4080411b2ab080c98260290080411556a9a00712e96a0a380ae1161280201045d19800) (PN.w 0x496707472c65260e2c0c7c80df425c06289ebc14b274fe4e444c5724fc8cfccc3cc414260001d1b944496c01697b5c0378c0008040138d93637493c2845487f6e753e383a023e341a2ab244fecc0ae4301854e58494c5742cbc201a0009f9f09d8aa9f8aa8821c800f13123a4039c97566107f37543a0a016104043d1276701e76d69cfed40ecc2c295124a8dd28206dfc08f910704ced70fd0056e8b6e87e7e0a7aeef25ea569bc74f4d600f0442c619db81ec922415903f9f3f961417098fa3111ca4983d5d80ca00816f815a9018cd96eb222052dcd251191e806b522a07118f64a061e2838c948c10e07da7819a6337b2a184994513038c3a8bb524a0db591640300843d4d1c9302534300e3c6ba4d246c2110d9a70d8e1d8e348090767ecca2894add249248c24dbad9412ac0568ac1cef3d5da40c12e451b4e470950d065630570518d1c0e261f65a484b9d12434947070cbc69c1022f754c881da5294907a27992290706d2cf690220d6d06d49242d8bc5a5048f0b843510313614267a4a1088a4e3f1d49124239378f5b4f28058e796a45615c414d1c1c49b639a88c826a1c329280521e669010559350d3cfcda0a9240d686c34e2362c24a308ab1a3f2bb2785324a040208d10fb47a4814b04020861f4804158402046caacd63b40a4020104555ab5012b4540a50201047f0280201046d570b19a40a4020ac20102357120105610081142abcd891028e08041057690082b080408a11598550904342a882091c1008208ed4410082228ba8e65a053410082117d201008236aa86f902522a0f1ae824804158402046aa268201046ae822c2140a60201047d02682010446e81fc9640a88201045d11400)))) (PN.w 0x40038e2505108528b32b8eb6cec1270e067f1e5219401d5311149ed290a27f00404a0e2a563c0c40bfc4dcdce88cc914c10c68be01701d0e43642da32501a3482582eb9003018a1d1f04171a110c10031a1a1ca3f251e360c9c14ae068b9b843f9f842e09782849b80da4a1fca0541479b08a21303010fa7a835c0080987826e88644c106410743810700880708f9a48a1ebe5cf42c746adeb8210028646411fc64c80128f588a4219035cf434069a68306e6863003c3626188922f333a21204859587f3f2e1c57d238946c4b3a959494aa075334e420991c269e000b6bb75448296298bf65636c45648d1ca4124bd1484a4672ca70c94847cc344e47a7e1a491b42933369e9091bb9ad3c40fe9f95928883146834f02a3453b69e3e42d8b6d3ca5668cf5a79321e169b4e1b83715a65231e71106d1c9b53d14593128a3e22b2802fa45c969c4c0b3215a42b2604899bba0c014cb85e31818c2979a6904dfef836d1c0c6a2327e88e800faf82c940c1f64aad8804ba276a4e290860126a240c238a5ab480940482fda2711ed44d731b18fc7af069e1258d9b77c482350176d6440e94b340d1c6045bad1a704901e72b511c8c11a896285604239d6ffc4c23307dd569212285e659c29257be6bd68e36295880c8c08100289189e847b2f221024278d66cd28100823443e5b2192c14b04020861f54d002fd24b0520100822ead5a800973f8c14804158402047aa29070555340a702010420fa68201046ae83688a40a60201047d0250201045487c5aae89828e08041047e90082b080408d95591f6f4b0520100822aad3810082357c0b58f20528100823f811c100822bb801723b6c14a040208de0522a0bebc95a8016de02d1c1008229a880acc48c34804158402046aa260201046817fc88e40a682010422f9600)) (PN.c 0x9a9959 (PN.w 0xaaa9a868b0887829903b0402f912e7c3b3c333e5d4e594a7f2b1f120236c22810187a14141c6d002c44a4cc24a50d35408e00ad193a5388981039188243f91091028010f112102020f530a3f1380017201238218e8201e56f0fec88e88beea32e434b83c0dfc7c0811a01c1808e9887938f0985abc00b8f12888a11a1131e331f550c7f227a1262344a023cc05e444a94fe78567866437e6459509c307549fd20ace0bc6dd4c8589a983ab9090843d06a1402469011759140e327f0a1a12666e4572389064530e4504ab2b4235289b42564c5fac5ac940c27fd5d948c463cc92d211e453995819a476f34923ab549241186ce83b49095a9f3c650206a0d24a233e98b363e100e05e8cac7c2de31992120a1ba91cd1428a40c110dae34e259c4bd241e033c092cab18a945244094eb8cac62b7c14805674053928e3ce6195110bfe48948f3d854901208d4e9044c0218d4116904c21fa3acf30485e00a382010419d958201046caa84f5740a4020104555278201044ee881e1340a40201045d532a80394829e084c042402030475424020ac2010236556462fa0520100822aad3010082340be1596a482ab9994a2a2d710d3410082117d2c10082353c0582b205281008237813c100822d7446b0414e040208be248041584020450aad12c340a382010415da40201046d552996840a4020ac2010235512010082268aa2f50a420e0ab9e988a84fa434f04020845d4a040208d10f9a4b2814b04020861f48040208daaa8fdec812b040208d5558158511051c1008228ed8056238524540e10a480415840204508aefe90494080411521b04f05088e0804104768aa02d45d268201046ae81b19441260201047d0258201046678090b649a0804116ba055c1522683280869c0804117c08e0804115dc4057190294080411bc8caa065420a40201047552600) (PN.w 0x59509c307549fd20ace0bc6c780441e4e3c2616af002e3c4a22284b8220d2e0f037f1f0204680706021022d0aaa9a868b0887829903b0400dd40851009c483d39fcc87cc834441356418e8201e56f0fec88e88beea0a4a20253412e182f3049242b50800dc550981039188243f91091028013099121d6b42020d0d0d07081680dad258102a7cb0603606fe3c6a1e8a046c2808752c14bc26001d680864f441626a60eae424210f41a850187a4a4cc24a50d35408e00ad193a5048d25230f3c3869c53107670d248da7b74da6011f4a9d32a290651c5690528540c6ca4929a0744a07fc5b72d3925564e3d94010bec12b483d9164d2590890a59b4823a4701c68e80c5c2a2b261d7a53692525ca1d8d1ca42aaf19a484a78a3734818960c7865230274f68c946d2c2349c9418da24942b0008d85362149187d62e34c4809b37ee62511842617bb0a488b5b179a78d8a51983402b07b7cf6404016ce96d00a12db849856110f589c4e25f3ca11301a158d6b292515411a68e060a63f94449265f91b367a3e9cc52d23eb85ada595829bb17512024e4d56e589c561177d30c3d2512f492794ae8e70b5890082b080408a1558414943051c100820aed201008236aaa0b9680c12b040208d5547040208aee205254814a040208de42b040208d9550353de30520100822aa9341008223741d946a053c100822e8928100823443e0ec818c14b04020861f4804158402046caac2d5e05829008041155690082b080408a1158f4266b51150fdc6824704020823b4b040208d4f007c625305281008237812c10082333c1ac4324d040208b5d0058f9bb0938100822f813c10082228ba101daac14d04020845f48040208daaa089158305201056100811aa87aa004cf8c68aa0cc4a9268201046ae80311835a3802e31a42260201047d01a00))) (PN.w 0x2818d8301840180000004100af105090007070f200b200d080105b200162208080e0a060800204048050b0b1109070304160f16200ab2180212401402243a0a0c060613843c641c3c303c30004800788011c808c82018a0a82058502100b0349100c0b20000409090f0c1103ec028d85038c0c8e0b8b01900402790b091b050f022005160f0416057222061c3e0a0a22400c0c18103764184c2814387c042c480470383008005038a040c03830f8c08848201010300070b11140b201308040d421a36202a203618002404401c0fc4144c54280044807c802468801b88a838a888584008b0303051007992252504e24945d048a48dfb0128260b5ed151315194909546ad24930334e9306cb7ca49184ef48881c5b8a4524ba2a5202516d145430a8a52888f9c9581876de9208b86ca4118465e8940c3da2490304877228225382925219dca2b2611c6514010827e9209885724908e228d23290080411b5551d820958201046aaa40201046d551590a3820104535104508490082b080408d5448041584020450aac5a0828e08041057694080411a21f4b920a582010430fa58201046a780bd48294080411bc094080411521b417290082b080408a115a289091c1008208ed201056100811b2ab33a20a4020104555a2a80674a34003848498080411f408aa0190256080411b2aa146212402010455566680a58a0001d089a006e28aa00dc3f0000b722a68201045d01400))) (PN.c 0x2100 (PN.w 0x331a0331351c5f800780072e0b39376824c36867a4cc30003000274410e237073a3735071d2180218006047039604a23a0804a26c3004300501357f2016507030067421414141480134b106aa8f8683aba3060a060a40549dc85c30605c743104c600c60050192f46ee6040a58b836a6fe7cc80817e4396dfc30a97cf8a05ca054e8529a406fa1e0400feb8480450050154cca11133511110d3970156e138006293962ca404836dc1c8984c330e15d44c002f1dfe821e8ff913a8981c1d457ce89622149a750428237db7b86343009c4d2044c4806b45c64e37c591d6ccc653d4245604494ba6244c2906d57f0a1283bda40634001473e91400021da2a1054b230e82bb8a14015a2a6ec3098702594f728502015ac217c4b345435d1103b85c89f111c994171b6d89030c4e1fa5c3421229491310103b2acd12c63d40b2195802389c32f0dc44aaa846a52152f86ca49e4aa131938189c6f483100ac662d498121876081c281806d75c561a01eb49c9009c984d496001a55048bb4980f6c303da60de6038a334280bd151181034ec42109c8c1f78455880340cf324c40340511e816b9089208c73b821d896200df79acac61c80c18f8900e3a2ed4ca402a263b5b348040208daaa83aa35f3012b040208d5547040208aee05886583052810082378148a98854a05201056100811aa894080411521f04f64a86028e08041047e90082b080408d955db1e8cb0520100822aad5340996240c148040208baab4d02d4dbeb54d016d978b092c10082278155400d08a0520100822aa9201056100811422b5de8d76a02ba08f1048e08041047696080411661f3b0f796a4540844c9611302010832f9400) (PN.w 0x198d01989a8e2fc003c0039704c65eb37073a3735071d2180218006049c2a602ca0e0600ce842828282901be17a0d551f0d0757460c140c148007b4d180da4a00a8080283daa3fa204afa87c64b49c847ca5e825c036002db04204ada28380228b4fee8fed1fc64fc541dd60035202c4834580b3d88b860c0b8e862098c018c00a031bc855380c6c3d59fce020c0283c185244a960e4e5aa24cb40eac1300c1aea35000f3729043f7e0b800b4a054453606fa1e0400feb84804500500b8322213d151f1f3d055a0e5a0c80f4e9508899a8888869cb80ab709c00280be31e5202339fa3644823063baea624148e86a8b3d27f5db113039983dfad12c47a295c1a615a610829711c46ddfb29a491ff572eb1801057cc764e360b0948444c280c7b473a26040bc727010ac4427ac0bf8504edf91b4d20c9d79545000090ce824d52c8c331e0408500408d70dc87498704a8e5ef8564c628cb11c22075ebc6c9e23933880af511206171c403e84c22242a9ec98805dedda58524068f892cac80470e42c85600a605ac8c3d0113fe91a94878c61b2b2b3bfb3364e06080139944c200d4342a2140c02fb144b09c204c57e3a898650da6a4b000dd32bc2fa4604346c11fc342b17d20d67a243079a4b32318c50c0104ac93490a07c136b9c08980e53da894447341fcad130193035834c22204e125930da694bb0986413c941958c30d2797f0948c11e5759411875e5fb6a90080411b55508d1493e0256080411aaa8e0804115dc0ab380d60a50201046f0258201045987cdbd4b9824c080420cbe94080411521f06e1ff62028e08041047ea22a18bfb4690082b080408a1158e41d53091c1008208ed201056100811b2ab78bc8a60a4020104555aa6815e1c518290080411754a9a0215aa260a58201044f01000)))))

set_option maxHeartbeats 2000000 in
private def check_chunk_20 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩]) certChunk_20 = true) :=
  ⟨by decide +kernel⟩

def certChunk_21 : PN :=
(PN.c 0xa95695 (PN.c 0x5666a6 (PN.ec 3 (PN.c 0x559a9a (PN.c 0x6666a5 (PN.c 0xa96955 (PN.ec 2560 (PN.c 0x80001 (PN.c 0x56a95a (PN.w 0x241e4c749c1d00e222b2363f91e4e12449945c5d04c91064c60020954b48c30a0224c24aa4616fea22e47a0913030a18092011040914066aead1bb499219738b306341dc01703cd882c6c8194f43d1600c82050c8165848a4eca2c8040501e7e4a59004d7920338325773156580421400131e2610f9116c00485a91f8d06098d8450680d70e031941ced28d1005dfc271640e163e243418182a2a0a00406a12a4f217f22141c13242332306e109f503aa928b8010870c25038340098649511ca1b4b435fd4040f094d0206f4c218aea4162a1a105d00b847ea241c087c680c100c24087000193d6240a083e3406100e1200400204318ea31104b801d09201356420d000559510ab928303209c01c008182a1378285429dd483480e4084e00244876154d69e4e466c5e6430446eed0009b6a3e7f2d061d13131c524a457e4862592c63260b5d958c26af3eb4e182e3ff669c090fbc9ed58a010b4f3a8928cad9500d48954a4e29a3a342459cb524b9251ea6aa2c8237e8d2c20282b067896540bbb7a8c524e1d888669c54e56b50d2cac180e5f689c8e08f8c3ac1805042430862b23020a4ead154a178daf5949442e39fb4b048cf8d56aaa40df186d4552a397bc265606594202a455061427deb2290308ba3eb9155186b6753c8aa5609738bac4b466e51dd6560c15e4f554560604b6c0822aa703a3d9e71481429223f588e5608d57cf44b440463e46ac9c0c83a13c2b2814b4ad69c52e17338d38ada14d49c38500f54d428020104642ec7c3ba18290080410576a2080411055c06390860a50201042aea407c36f87182a40804103be900804119d440b918a60a80201047a22780145d8408c0201087f02807d0c8040a90201040dfa50201046aaa847e740a6820104755250705b08496183bf690492080410c3c9a080411a1550d8ea56a2080411055414e63f61250201042aaa60201044b8604d660982ac080411c3880a3ea9292051420649dab0201044878c4d4469a428d36d942260201040f39600) (PN.w 0x20b85848e0601828f81840d2f39050a000b1f09111a200c0104d83202321600200e3412101a10400f35a507f264605164b08320b635a180b850f8a01030182800803044c711f1a040807111e03131c0f0c0c02121400261a083e3804140804ea440c64342c500804082c0440836889aa489aa06180808bf819e0e3a01034785c246410488014401fa7480058b900e04070d8a890201b9110f09201d0e0f0e140c171c0bbaf2a0760cfeac7cbe5e2212c432481a1a1b1f011d100d1e141a09a8088480808108880410010a011179141b14525e265e7f4e161167e80184828704878200900f06048f99130b0b0a0e05050106201c0b0b2212260614301240220812280c12a72268e3b29454ca95715496943553a561990bf52b0f954808a46b8b0a38997eca91caf16b14aa9c09bd8ed48182b3c71a5a34357a94c1b1eac4565246aa2553cb792a40a130568d551831a545a398ecd14e05ba2c52a98cbc94e2b20635258c64ecc86014156a45a49514e10948948116456063a0320d1d1a137b49c8f3e38a4e29814b925840cff48ac74794645250a454a550608b5466960870442412ba5c2ac72e2a554b88a8a48f2321a9492c109ec1a5957ac12954a8268f21a715167c894a48201046a78756c82aa2018040410de14a040208d55510890534100823aa92410082223c209992055810082078d3410082342aa129ea5104020882aa041e2824a040208555490402088cf082c9055810082278d5420a008081102bafff2a008041190bb12e690490080410576900804119d440b29d02a0080411e8896180435d0292080410c3c71c1651281458c5280a31010906980804103ce7e000c6208c0201087f028820104415701cd640a50201042aea407c12064801f56b21290201040ef9800)) (PN.c 0xaaa555 (PN.w 0x2808807c0c3c0040204c102c184f4063c22001a203e18220c1e080adda000b071820021a1f070004070401d008a8981010400020004031028390f040607190b09122004040606a8d050b8b0490048d07848d850002a6c8286c440460380c045c0010811c48009070b8d828e9007070108d7711d0f001a040920132008100312628a642e6266a078088cd012ff70161c211c5d15147f140632242c080d898002080482048800104bd918aa5ee04554a49c0747c3093447863f98a398c14149447fe29c72ec45552c164fc5aa9b1f394e181b2812714b797a92caf1f6f49a886904b46195895818a3ce2b5306c03d914940954891d0d1f8a58c4c4ce910a5438a71540748958b33aca595544509551c4b9969a5a20334e95914101048e8dd26624732ff92a65478fd2523d1ec2aa590d45492c12a065a722abc9472be513129032dbd49547afae14a44a88b8256320519d26600b8bd1055850aa284e04158a0a810440818040e281776003b21234304e4256782a9414c20a4a04e18258a11ca0307020f034eb14504d20ab1e154a0a4285014271012c508e5028180c1009502a3a0514177c480a3eb821260201040f3a40201046751010c740a80201047a23005c47082ac5055142982148509c102b140c08071409ba88201044155041ff40a50201042aaac07e5a48294080410abea2080411055c0b6690294080410abaa41c25729618847212482010430f20000754a3820104480ede7884ac08041007e90170c320a50201042aba50201046aa88109540a6820104751250201046aaa82bfb40a6820104755305142a0829c1047140b0403144e3a8020104642ec666240a402010415db0515bd0b007c73084a40804103beac0804115fc0a52208c0201087f02400) (PN.c 0x56a95a (PN.c 0xa66665 (PN.w 0x178ebfa2081d0003999502376f4889fd8165185c7818382408e0083c56404fee83e80567c8eac4e480eef4520109101253030808801c210a532a924160a1caa0f8f85bf9e8211cdb167022f503727080180604a17a337d33a5a78f12100d010a011a402f94a8314d40642cb44846001010091a674ccf4fcfef6725edc987a7ac718ba2103b7f560b20151507781f56aafc1013eb39703071281014001bb042ac9481121fc8418dd78450d04987a1244e12cb0030687cc22c1242a85eb0a03767f265d145b58376615032f42d0a2325bd0e1ea23f8115062c91382871fd69acb8543068888c70b8d86243866366c447650fe284040181839a0c65803f1e1f281d6647041011a29253f848999119b1c88060d231c21e9350d9da0c0e13914783412021c0b45e3860fe22064ef012a25448663827a48801105090e53054d5d7d0ad8d12810e2ba89a9fc02a0e170802cc08b2e96886cd666d6118246bce58b054fb0bb4d1d1826761e38a68e13c6fc4c574e26d5527a2395c297811512cae4dc4eb58960852cc99645205442c142a2c2207bc6fb4b03092a343e14028a5139fb11c601b816f88aa060c15f6a635614c18b1e3b89c8e4b64bdfc2b030708b6c23aaa9647896bac5547058c9559eab03009994a644d183bd6c16563a0cc7597c1d042ff3aa69c541db5970c585534a9a31a2584263c7e5f15d1866019a78aeab16dfb25c4e1805e390f225951d1bf27b138a46a348148a40d4222a8544b180bd6f05a2c158226e0331541412a93f6568f0c0340d8e9129f800a3464182ac080411f80901f0e3de060a90201040efa50201046aaa9b62201829a080411d54a2080411055c16c34660a50201042aeac0201046755083cef582a0080411ea8b0a35866902b008041055694080411aaa212f6cd60a682010475128020104642ec13fbd81892a21e1dd9612402010415da4514c67b01a0516d7cd6dab8201044878c4d5e8986980804103ce980804112e18e6d3e160ab82010470e288201044155013aa18789a080411a1558aff2861250201042aa9600) (PN.w 0x27d672e060e250202800376e0333d3f3fbd9c97b7261e9eb1a6f167022f503727080180604a1722e2a40890fe420c6ebc2286824c87e4ee01b4e064c044694c002808f88858207052295808a40100004b54103767f265d145b583766150343825e3860fe22064ef012a254488de4352ce41830801c2828204602838978ebfa2081d00039995023769a92709658018343e611609215434d2c26a347802570022dc24180234c440edfd582c8054541de07d58b1492810e2ba89a9fc02a0e170868114d43676830384e451e0d048041423d609d32f64ae8c18cf3ad2d18146e49aa8e07379534b032387f86b03facc3a52052c51ad6520c0d57a6d615c1278f1ac1eb241472b1ace5d6b08e424248ca01425a84d8f0c40ce0960edac4a98302ab6234e18ebecd25a2058ba938a83a13e9a3a303b8b3b4e470ec8416961050031ad3460168ff18e8c4135e92c6026b191aaa3d89b69b581a9cf2a4961d4fead540c17551ec89654446bdad552cca095d95818272d54915d38682515abaa92454f34a06170c3f6960839eeead54163243f5a595b11d6db25185a8252703022ea0b4e290d5ac46a40c99210ad5258602f6140a482010430f240201045f510123640a38201046e21c7042017481457ffbd04980804103ce900804119d441325502a0080411e8894080411aaaa1a735029a080411d548e00104e1235001345412b0201047e0288201044155239e549a080411a155955450494080410aaa94080411aaa22e0a1029a080411d44901fa4920a90201040cfa60201044b86256a540ab82010470e28820104415705d5047145091b90494080410abaa008041190bbd46551ca885a24412402010415d9800)) (PN.w 0x2122a080c1c0e001a0002400d7921b0709041300090e2012081299620808143a220636400c04040dd8c42c60404c7c445c786820104693081b982074013809aad98210682a10a06101f0f03171a000d030a0b121a123e300e14000010340428097ba533409352a15178043030c015c08888c9009080a0c8281000d3e21051b1708060e0700001408200c8208403a182a1c1e1c1a24220181842808807c0c3c0040204c102c14384314ca8e32548e205c2c2554b05b6a16ae964970a4b1a0645d2981914349540c54e5e5a714be93a91c5c372b492526c8e24b1da6225606254046cac742a1c49610088ab0d391f035749c30228b24b2a0415c06ae1a9f651cac2222b9a98ef6911a05558ed2b920ea009247010f84460b4ceba55471293bd6ae727ec55ca7d9c14a40c08f0e6d5d5a7fe049c5480662211d072fd248f18bac92c785fda49c0a36e3a520504de06696560fdbc0d1c60973b4ae402ed5a4b184f83d292582e26942b82010447870139f40a482010470f250201046aa88ec4829a080411d449a080411a15d1082a2080411055c8aa2754454721a50201042aea48201044678462082ae0804113c694080411aaaa059c1029a080411d5472a206ef928020104642ec4d15412402010415da40201046751012ba40a80201047a2207045e482980804103dea54423b29a080411a15509a8128820104415502dc441a50201042aaa40201045f512a48828e080411b888e006fa29d40148212b0201047e030604b8c82a408041033e9208041111e111d2c0009c04ae0804103c680a3055812051434ec41260201040f3a486851c98868122a412482010430f1e00)))) (PN.c 0xa66665 (PN.w 0xa400b02c65251022007cc0666ec94078fa926220d37bf841086827668c43909fc84d4760169145860c3cb412c017808a868a8a968a918411284964bc54984048045c5c4a035349099b5810a0c070b01840d402f511737064f80142b6a5b2a1e2114b270e282c48c3890fe423020a57785a89e00ac283424749ccc648cb01200689e8a7226b9002630201bc52c4090fc9d244132005cd01c66c8c3f959c33013d3c8891982f56f1290f2e27114b3c16802b3400a442352463aa9049638db3aa4e042227366965428b6e8c9078734c44a4859c6a522507690a68e3b3fbb2521d0519d76883da5e4ac0f976c4daa020da20135321052e7f6544a21f72524b25819f69618609ea18050e1aa769c0a3a7440d4c8c406a098f0d83cd663520629df92a0c040fd134a180a6deb69c481f622ad18a417de31a71575c1c938581f42b5aa12675ee9187d8f3b43c065de288d2d185317c9a30c0913e938a44963dd91828a6adc353513aa75968e8c789204d4ca419b38da995a0e683b4e185193d12031045c935318693c1158d0231dab534b2172b7696300df514d2d10808c4563a42104cd4c9694e349c8e1737e0d824020104675104b8140a80201047a22a020104435503f0b40958201046aaa5861774740a482010430f28020104642ad213f40aa020104155a882010441551d29549a080411a1550eee10494080410aaa801f0a95d02a40804103be90a35b081245152c3441260201040f3a50201046aaaa260829a080411d5491818892901f0aa8d04a408041033ea008041190bb04963160a402010415daa02010467550b83e40a80201047aa2882010441571c40340a50201042ae9800) (PN.w 0xb9949c4c2004080c180872002b9b4d44f0056141a123a4e6632460e2e212592f152610120117171280127691099b5810a0c070b01840d40033b685c71fd5841403c8535007c782ca94ce4cfe580a20083c507434409d562187f2b3866027a791123305e340212588121f93a48826400b9a038642e85c7081ac7c08ee0018b44c781f7a470e282c48c3890fe423020a40afaa290f2e27114b3c16802b34000422501e3ea4988834defe10421bb384c99ca44c30200c001c18620020c945e2080c2867a28ed009a2c3421f0a310e427f21351d805a4516185d121200689e8a7226b9002630203598a0220065545086f80101e111207e351685920683a5a60140149b03964aa89270b3fea543532b07802d8a25a377bfabb4e210d176269655ca581ed38a71f7685958eacc7013524b0504c8da1182d03de4b532376da9c6a40d023e3ec786db28ccda990976303b4b1c1f31c868e2ca75e92d1d18216e1828a6960b8024dc4b0c07287f69c300ae9cad3810333364b8480d08eda4c7858c6a349c0bb36e14c780c15c6fcf856065b06facc4e478ecc3b6a43a2c4146ca46026d1a9a9a8864ea58913892174335a58c468bedb2b060c6663696344ad2fcd2d12c28748c3e354f5ad1a68201046855412c145a8820104415504782ad8494080410aaa900804119d440965f260a80201047a228020104642ecd72509aa02010450aad07b9412402010415daa0201046caadcbee40a8820104555a18601d9391a58602258f98492080410c3ca2080411055c11e16360a50201042aea46050b724901fe062504a408041033e91450a13a3690a30d713a61260201040f3a115079764a2080411b5544723524020104535107e4841aa0201046aa1200))) (PN.c 0xaa9955 (PN.w 0x9830d90008000058a0d06008cf3881c4c20081444600080543050137f40816241a0e2a0c104004200f26641c3c2c1818083004143c0880557f4381a402e0222161010100c22142420206050f031015141f010b0e091410b048c0f8202808400028184e969071b0319060914061a1110201b22d000e02098f850c90010807899038e81c28100c7c083478180c24281b8641a0228241806080e38203e0a4c44483c706c08541808800430343e474264000080a1218001a1008121319a031f0b0c1a0b1811140112142c3410b0b85011001860a8a85810208a5a85000407c3c086c780c282c17408828184020387840010010602a3a8e844407c606440644004681c382a0d40c042a400c281e123a281a089f6fa26562a3d7ea4b084a174a696345ebe24e2a073cc76765732048c6a02ad452502512c0d1d1917c239a21587d668ac0c26299878943ca9a0a2b2106a5de68e54706124e2906201f678562545a291806239969c087b1f44c706c13d148c535f0d24e1831c8d158302a91f349470923f765239dd21a392ba8159407dda135247087e7263e317c632491cbbdc9108f0b14e924601c3a65a991e2b908786085184a41190f3e4d44a8d4c6ada5950cf384b4c4717f7076543ed14924acd402ad20a38201046ea207042b28480a35d30520514887141a60201040f3a682010444574319940a98201040afa882010441552abe340a50201042aaa682010444174410648000056195807c6caa41a982010402fa40201045f510255940a38201046e2240201046751190b640a80201047a2250201046aaa935d840a68201047551c28c575d4a008041190bbba695049008041057686180eef92107025fa4561824d110692080410c3cc1c1a6520a98201040efa3500c5c82a4080411fc09a080411a15d4a58d28820104415711dc341250201042ae9a00) (PN.c 0x56a95a (PN.c 0xaa6555 (PN.w 0x7f197d14314c215c0e402e7c34c2f294c210feb4e7002a980c9866257498cc48106550ca00a02916006216fec808685a023a98209c1f64581549fcb4644d2870540c26fdc95b7929a232bb521c004bb1f2d511b730e19660380010b7308687422c25e7634463634410024b8b11c24b420a87cd51ca022008d1816c008d01333f9c9388a71119868289113f444506714c7f6c1f600d1e0450509bd8c8b8528880d3a012d4018412009598048342d3f7138371e7982f654fea882943e583484447473e450c1a1fd747c9548d0945c9ee708f49180472e7652100c69e4d386c2b6715a38410cbde34b2a1069266928e1ecd56d388643b2492570aa821c1b8d47929018edab031c1884a1d270241c42a32b03076c69c2221483aa28a4a0184e4a8112b0fbec908a7bed446460fa5381c1549f1a70883bae91c582b3b41a58e79c2a91d19131425a7018714a234e2a05128d6382dd6ec24e2383801291213934954a81a9749a922042348ac6080afd5a923833691b4b1a06303168e360f4454d24a01f60b9a48203c41f31e036e4c9248a820b57b52280458a769234279d24e470a09166a4360a2a58d506c5a43d1a9047c1db334629a49e525a2081ac97250201046aaa8686c40a6820104755260201044b8616e3240aa02010470e2a82010457d0083f040a90201047b02402010467510ded640a80201047a228020104642ee82f440a402010415da882010441551d4fd49a080411a155116f10494080410aaa9a080411a15d07bb928820104415729e2941250201042aeab80077a14aaa049d4904a6080411f40a008041120bb567b102aa08041017ea808041121e3646cd24514238641260201040f39400) (PN.w 0x1a53cf4440c185930c8292a014e08d01333f9c9388a711198682d719310b7f6404342d011d4c104e0f22a026d4fe065e1a3c103a1e4a8fc4fd111419c531fdb07d80347bc14bf8cbe8a18a610ae0720173e19e9137b19170a51101a74025a801aa226d64a1678043440222e2100ab045590c8d5fc2cf500f0681124f948b852283a09336a301400a0a24112b6f253446576a438009763e4102c25e7634463634410024b8b1bca46dcc3865980e00042dcc21a11a88201221794ac9305c0119e11a041794a61087f5a7380154c064c37f25e02080e5a6e400300089c0a31448025660120d0b4fdc4e0dc7b31480052c3f988083b0011d8b8216c91430687f5d1f25523425172762527628eec83e305e2a4d00880031a51d111c39e4d9fd901d081d0832c9549310402127155f7869506c341521a923843e7ab4716102d596a810a2c87cd2418100048c52092100d48a819c76da4818523d331c16ce4ad149442af6924101c005da498203945293062928e3e9d9cd1d193ea14da924867076b2b0307268f6a2214eaf15444041a527238307dfb5208044e5b4a2a18e9b947080491936963425d5a4b1c08ce3565630293ffed380cc13ecda5950fe7edb412b95029c093b8d76d50601e2d719e8f06591c1b07dec9652104c7570d2250201046aaa81f4240a68201047552428c39ed4a808041121e34642d24514767241a60201040f3a88201044157268ce40a50201042aea402010467510d0fb40a80201047a2260201044b861cd9c40aa02010470e28820104415513bbb49a080411a1555780d0494080410aaaaaa04f8052b800663a41298201047d033501154828e080411ba8b1c137520a60201040f7a8020104642efe33840a402010415de7500293440aa8201047a01600)) (PN.w 0x87c0c20780c582c0c2420527a0818f8381860004060180850f3a090d0c000d1f0215200206020af0f20a0c080e3e0a363c14301c0214a42c3c202014744810607c388160140a381218263026003e100a1304104834200c605c207c385c0c231141c1e343e000e0228000a00007dc4187c1c108000582c001c08491349d92403b19bfab0ebdb603919404c2c887a00f5c4104c183d60700a0004060e0e001c400c00060821a0a171417060d08102006080724d2142e402a002e1414003a1c25580509112014001215010b011280520c3e1c361802201800220828c2042c48406c7c1424807804142691083010a90030a07848e8a06820249482c206c8014182c0428680008141c43826401e342a282e04161c26a4241c101868347c10444014780bb0063e1618341630222802242935a4087c405c281c4840147c1080f28974b1c045790f0d8683e90cad694a38b560d294c6c49a545a563b64706c56604a455913622b03390d6268e52391323a2b2722a48e611c2472a5990125a30f690938ab356a49c080da55cd2c6872784521068d422a294d0b10f0c086fa8aca08a0f452343468a4910190f1239a965152081b96516a86a6d655100b20a0958de94b0c0646523149566a92ca914b448e3072962474607eb3b6926a2fa5251e96b54525065d6248aaa0ea92ae00c7b21298201047d024020104675102e8d40a80201047a220514fd0a028c293641260201040f3a50201046aaa81b1440a6820104755248201044478737082a80804103c6841c0ea27618c92212482010430f28820104415502e2e49a080411a155043d90494080410aaaa2080411055c118f10294080410aba900804117d4415120a38201046e22028ca38a8020104642ec4e6c412402010415daa0201044787056c8292080411c3cc61815420a98201047dc1800)))) (PN.w 0x61a202e06361c24401e300c0c88a0b0a05200d020a130c000f0449020e14041e360432400c140611228460641c803834603c8018404420c8c0f8f00088c0f8585020c058329070d0e0f0e131e050c1f120e361206142e400a24221a1a401e0360c42c2c74681420181c082004813488388848181020305038482100201c8444834687c1034043858341911c8f87010101048a068285098911a105131504020600080104062006535018f8d890f010c0b8281871003d4e864384840641c407c1028202d24080020c05828c870010068608c0f11e9c848ae484781f924a28a0984a2306041cb36560c1a27dcd38a6ccce49c82bda47059e1495818c915fb23181091523a3036fd232a230a56525950291e4b4e2a39529611cf39a4b1855e39128467e208a4606f5d4a292ce0c24b47595dd289702cfa944d6dc8a70202585e34d231729d2582073b27b472576a11150f14dd08bc94af0a70c0cb5c938aeeba543c07a94fa511e0d0cd2383425e891891328f496761a051ad510c34828e080411ba8cd4074240201045f512418848e080411b88cd4016320a38201046e62407cb70829008041057ec21a0ea20a482010431f2d86153482a2284e0812040782030101451c74cd4004b20a88a1382048101f080c0405146f4b186032c82a2284e08120406c2030101451eb074540842c14505e29a080411a155139050694080410aaacd4007620a894138208e2824100c0405146ec335005e082a2080411ab8c1c105f20a88a138202c100c503bea2284e08120407c2030101451a21e1a82761809a55308686ac8692080410c3c900804119d4409ec102a0080411e88754406ff50294080410abbf0000490d2115010484a2080410ab880a306dad1c5141d6c41260201040f3a8020104642ec60eb470a339d212402010415da400)) (PN.w 0x1a040a143e020a1c1828001dd0090d130601060606000002201c62281e1628120e080e40340e0208090a14110b19060e20090e0f3982040a0c3e081216100818140421c408347c00081044486420508046c828b00810f840b860002058217e105110601200d2011041112000de230260e1002140a3e0220243038010000080c00061f0b08070e2d12021e1c1a0240122c1432000c0b44147c5460503c806c782850402788705898302010382021000808da9131311060a01160006070c20143224040a40160a0a020818040e27847a4a29a1186c590a81f23794b250bb2460c644da4b470e0212586077c8940942fb748c520ad6a4e2a060952715d3711e030d37511828ef9c8942038cb48e8c638c21b13062e9248f1ee94e3d8c248e05688938a4554548c480a32a50422c3296567419a50290cb99238b046a293889750a58ef6913c2b28148c045709311c20a2492480815a4b1eaf9252500bc1a4b2ee81581f75308a4181f8b49c0817e3a3d180b6292600f4540b8690a70c02c3492ca849b94961054ac2191894b2b13410082342aad76414a04020855550040208bfa20b29051c100823f112410082353c2880540309c0821040f820602028a3785281008235554204414d040208eaa610d1e014904020871e60e082015028258a06c20301016080a283f94d040208d0ae84d9052810082157440564ae51c100822e0763225014609443500402080bb490402088cf088190540509c1025080d840602028a278ce38244c5028a398501464ac434c0402081e73851c2410520100820aed4c3031c415014270406c4030101051eb0c21a0bb2a0284e08128406c2030101451161c723212482010430f1a00)) (PN.c 0x56a95a (PN.c 0x6666a5 (PN.c 0xa96955 (PN.c 0x80001 (PN.c 0xaa9955 (PN.w 0xa4ec4081c816008c2cf4903f2f0ac81148d06ad8b12401e23088f492a4017037f08710c1e383f1a8322f01c8c32fe3e863e3030721689449174bc541414185424381a005e0801cbfbc06009336859311be0f9937267f800a1400370b341b2027f27c0c7cfe961ecaa404243408cc64e0e86d207558a51d1405fc1011ef45e42fec8403e346a0a985c7025842dfc344d4805905c14d489a810c94260658fe121c4eec143a502412c4998cd45c002c004c54686200a3ca295161393ba86af401d373882513f232469135702788012640189e2181c470002006ce224089a0edbe4a45c143095bc703200c9102d8c4948a848611b58d06401b1f068d890f4157030e0c05040d18128067e2d69efe309c226424062cccfd1bc494bd8c2030680820004002001189454a4a036d9a9a5959ffda9441417104da50330b57d3492a14ef7669c028b65ead48a94aed9da8a5a0e26434b04496cac6a4935d1ed2d40a845955da3a3035a75b510665f5f56a48d4b3852d392c7e5ab5a925a66fee32a18150f4b65607597d92d186017ff9da8928550a0b4b286ebc526a302b95234e280911ac6928c260d46d44781ab7a1a915bab5b2b49281a3bcc69e8c362e08d4944ef732da5a20ae6a9485836cae5a695839eddb4b46361c7c68e56228c5ed392473194da35208248202046af80288a408c0201087f02407c49c340a88201040dfa982010447e81ea4829a080411f44a60804113fa057220a91413820922823080c0405147d42028e059240a402010415da802010441571d83840a50201042aea58604c634941c39bc50492080410c3ca0080411055454b912682010468556fec241250201042aad807f22ca0001690a007c190841a982010402fa807e2d482a20804103be980804112e1895255029e080411c389e08041121e3ab6b52451429e541260201040f39800) (PN.w 0x17c28e8d4c2012c58ececa051674948b828612b78e064019220584c68894bd8c203068082000400200fd594260658fe121c4eec143a5024096123e063e7f4b0f655202121a040893535a7bf8c27089909018b333f0c99c800e5fde0300499b42c988df28609f91923489ab813c4009320087ce48d9008c09fc09f4283940dc4821bc4588884c0808c84d2b296caffb9642dfc344d4805905c14d489a86fe7452762040e40b0046167a481e63322452a2c2727750d5e803a6e710ca391c1d0da40eab14a3a280bf820ab6e96408a468356c589200f11844121d46e4cff001428006e166836402074a0c0e23800100367112044d07137d53c07230cbf8fa18f8c0c1c8586df089230e0f7d41b2a184d4c0f6940c152f952c472bb7409e6a24ac74ef2d2ca1198125a6a3443950b511e39ff4069e8cd65e08d452c21f704389c5159aad0d24a0102151f8a20c255b77bc4b440587966a4a21993e5344e181fe9e068e8c52f434d485810b068889254d8edeacac61fff4f1a925850cce850ac75314415a925512914351058145e96a4540b6c08b45249174e8f2e259515451f34b460807bcfa29834521d5b4b2b9f7a9c6960811f4052c49469c1fd86900d043202c6058e0ea69a88c0b4808ac0c61061698a48c3c7a5f04514d5d1a0869c9acecb06d38041a08a2f89c9608933464522b0b73040e27231e464c329283fc88d6a05529e12ad3927cf1cf5ae5004020882ae09a591b052810082157528381571c4c14904020861e5004020882aa06fca734d040208d0aa8e5b7730928100821555228b4f55a4f04020890f18d88463093010082079d403e8b742054410082077d0146171526d21460ff020c2480402082bb4c040208970c0c36a5b053c1008238712810082355548e8414d040208eaa5208248202046ae826c534aaa0531512f8016f1641a98201047d01200)) (PN.c 0x9aa956 (PN.w 0x553c9c1e004dc04cdc9d78890ec812d91ac350a383f96848d0c23292f80795c4b2e47182b5217111df21c3c0aba02320d00002a1c0b2fc404740988004019fc04602c08528bc9330939b0c9f400802be020c117367060d7c0b4a15122b802c2fa2de048a183c5e6460542d00088d65fc256ca0d814c0382049d0826dc822424979b8c80c000880d0616690129387f0d550e746a173c0c31030026ac465e286236121af20016a418500d7c182c1600104c0810e1c81b18718c0031e09a09f9b1b20110418096303150b800113160c6ee200fe3c3ac866f42658468c313f048d6da0b4154c3076004d383847cbf83168b090d8b0917053b051ba91755803d033d1525681f340c7d9204c20c5b000c9026827a6c64d0e4a27018e1552b4746747712595b4e48fb521f10001869688379b248062599fa6463a1a18a524dc29b92501d1992ab504e0cd94769c5020f810d480c124e94389c0b77b1a4b04a104616a29633bc2ecac0ee933b5a7268899b8b4b461c7e36696500da482d447810fa81a725821bdbb481d2f00d26959d9c8fb511db16c125950634893472b2a030f6483c982ea51062eea2564a30ea90a524b5eb2736483a09027ad4872adb009a70c02669234282a252c990290080410576980804112e18c5ad5029e080411c38a0080411055404300969a080411a1559266d0494080410aaa94080411aaa2768f5029a080411d448000fc62a0104e082586128204a0823040b0207144906821f8412982010420f280201044157079ed40a50201042aea78201044878c88704914526fbd04980804103ce841c12abd2186071cc412482010430f1000) (PN.w 0x8e81310008033f808c0581028888098418b60019204d04f4d8c85d814083012c6062a170002262c18466d20b7f5641581524272039322a58c22eab007a067a2a4ad03e681818262007f1e1d64337a132c2346180e289328b18a7841584c00f02bf1003c92f80795c4b2e47182b521711094b9400dab0d268118b7818432813e0104452711602180041725521e0baed3f84ad941b02980704093a100db5c804a4e1fc355439d1a85cf0302a1a4de048a183c5e6460542d00082088a7367060d7c0b4a15122b802c0a5b5070f02ae808c8340000a8702856008015430d9008821fc9c2c00c826b3446b6d05a0aa6183b00269c1c19a22154f27078013701337275e22059b9012d91ac350a383f96848d0c047c489a90e0c3d4efb0ac708395d1a59539c8d53461c0cb0e0630063ec7a4e0637479869c9b191460c6018141c65a926fda44eb2b031b66c47e288e89f21d352473f1cda694063510d9344b2b1096da1228a5f6ae37351060754fd3227018253ae9311d187e2651a88f118f26b2a180713576a09d421d14d2c106386c0184a49d6d824b4404fb1569c2a0ff0c8d2d18119bb3e8943b6735a4e182ea42a6a49e39b996c9074e22ff1a7258b55fc34b285d425e64a300b14f0d3814b0ccc5a925882e2f71134a83a8b95920f181b8928a01a7ca5a40302f276471487dac5f15920290e5d2b472b05bbd14627144f828a34d2b0868287a290196c3135b16a60201044b860774395829e080411c38a0080411055c05bc1460a50201042aea50201046aa884c174d829a080411d4492a210c8920a882d996d8490080410576961804fc246a6080411941e040881612482010430f24514189999a78201044878c1a6e4184980804103ce9208041199e11537502a60804117c2a18125b8902a208041033e9a080411a155151d0f6a008041105542a8acc61250201042aa9200))) (PN.c 0x559a9a (PN.c 0x5566aa (PN.w 0x130f9d3f8491849902819103f3e1057f08195e256a370041565617439153f9d12a61dac238da9b0230b622800954154bdc4309a0021585d578a08e85050b1ab407c00d990683a188183489fc2c08119810145c1c26b74404e564af81c44460b000ee32d84419cfd820098d9c5bc8c71b0413d4967a78ce0a730050a8fab8841feb25827243e1039331a2e1b7f3095624a1438202a6e5c050002285a2d38a25670b0b5e0880190d5d265e05ba514bf868bb106bf0d80a9a43848612d5f2209344d80256e3f58260b2d5382fb80f86bf8e9c8d0eac1202be28c430503864e4b00e0004a08c2e5e40cfe2420b842d89a2ed290dcc1c4c8b9c059fc84ec502dec4cc8bd09021af39968e81ab10bf863f02b5c83c15b000d53d284d71fce0304cc94be218c1aae29ac02373faeea00c3479fc3410219810042c1c29de45202db006c40048e24a00a08166620f21616670021e7f00663421070690e1f8f869a1905803f8b83b1089188b805a1fceca42c705d24d818546046945399731218e0b057bb132b033ce35ff214946f58b4b4b4607f7af696100f8d0d944d2a868bc8692543101f6c701a744a7da8945eec93347460e5a3f122827043a6c31145184103b9a4a21def4944a87501fda48e020ef60d14c584e8ec1a68b104025b44292f63d249406a9a632a29082842696181ad1d0d44207d3574c8a05520d43cd39369953bda98d8dc0cbb4b445d2892595145188b221c0eee7c656504a0412d392f3cbf79a481855ee78b1251cb0ce81a8a215a94a2805f2f8a2258206870ae111cacbc2649c8e30d9ded329020104642ec5d1f3d8290080410576a0080411055c20260560a50201042aeab800f12b4aaa07c45904a6080411f40841c07750f6941cb464d25860343b41a482010430f260201044b8603e8039829e080411c389a080411a1550e13726a008041105540dc97c61250201042aaa4020104675102631cd82a4080411e889e08041121e30dcff669145660d504980804103ce94080411aaaa0f59f460a68201047551200) (PN.w 0x85ec2435a816003c014c89912e48e1f8f869a1905803f8b83b11a913f067319723a3e150680085f0de21e42c2cce0043cfe00cc684261a419fc48417085b1345da521b825c9021af39968e81ab10bf863f06b9705f701f0d7f1d391a1d58240d72004aa0aa5ee2184d0010ac2e1aa415fc20657895a8dc010559598788782b6001aa7a509ae3f9c060b49587f6c2d38593c5517635e3e571220ce7ec1004c6ce2de4638d8b8e4987ce9fc248c24c8140c881e1b8a59e9e33829cc0142a3eae21342129016d803620024712500504aba23c723e1e6868160afe3212bd6244183489fc2c08119810145c1ca7496af91049a26c012b71fac133069250a1c1015372e028001142d7e524ace1616bc1100321aba4cbc16c42cec7dc9804d59fc5024b028af49700b43f9d94858e0ba49b034e0b0e0305e3963494707be576a25020f1f2d34a83c6f7d94940c65c134746596a106342c89f522b0306077f76281509daceb4b46955d92723821ae4b4e4d0fd387696540c353cd4468ae4b49c962fa6e0d240cd4d081a82714aed7b2a180737d288451150334b083234396923839ab46ca8a68a5b49e555a742512a076ad469450594114d453811e9f9a70ff8f94b04577ed16a2887725451811edb1a8a3820b52b3e9a080411a1557121d28020104415515eba41250201042aaa9020104642ee89d540a402010415da802010441572d16940a50201042aea402010467510e24040a90201047a2250201046aaa95d2740a6820104755268201044417438c94805505b391407d12ca007d7f088a60804100be9618e8d2941c41eb90492080410c3c914513b05278201044878d3dfe41260201040f3a60201044b861878240a782010470e1200)) (PN.w 0x3020d0f83828309010982048ebac8086c407c40346838085c483885844023e12023c02300000060c24318b20e01200d040d080b00150a0d056fd0788810210048d0982078f0306b7884434143878088054103c30182a3240e12203e240e34341c1a0c177c441068304c7c08446830204454505540e2e14123c12400e082a2810086220701000203090802200c05092086d0c8781800b0490000f0187010c9da8047c2404781c5004100830408dc24100e0a14280c06263e0a181817d520207100503150605200406092006500038a00000a8807900384048c1e485c3c14046808800408445030898e432402614321c1e2c1c2c1a125d3ea07190903200016010d0b141678020006043606040440000002042ae62110a1920020c050d000e030609e19144f2a06bdf26382c099fc0d1d18b00d71a89de4994b4604730a69c9630cdd0d34a8843051a81503e2b535245d232a2494e77a51033f5328656060d4a3a6c29281d067769454082d84d1c2046338da894033368b52430672a21171ed5ed2c127a0b71a726950666b4a47e2d4525840cf358b512d0767525140c1e51b4940044352303d8e2e949043bba4928e2c6ae6d2cc03e474a47c0ec025141a828270e9e8134e4710e89969206b4712ed2470c88c759514a49ae8a063c21648e563c9f9cd33030430c82a4084b0423820304262a78201044878d1cb740a60201040f3a50201046aaa8daff40a682010475532a80e4c82a4505114278a1386096284a28238a08c6034302541f50a2080411509b1787102a4080410176980804112e1891211029e080411c38a0080411055cbeed5268201046857439e741250201042aea186064134841c4fcfd0492080410c3c94080411aaa2164a1029a080411d44c6185d320a91413ca09c104b2825141245046201cf0c3a80a38518d0290080410576a008041105545cbdd2682010468555e45241250201042aa9800))) (PN.w 0x7020c8d0210098b8c8c0f8159d1050104090f0f041820020002075200301a243e2c3e0c02303a038c44343400540014188018144053fa8820684028409880b100682858db11707191a0e20040b1f0401183e622406042c3e12041a1016060c3784046c4c042820101808281c8113483060f0382870b82018e900d8da113151b1c0806120f04040420c322122636182428080e36080c4127e40c3c440438580c087c100071c508f89020a01030c0186010c8c9a210d021720020a0415000e030405b290183830f8809860a03028d01ec010047c0c201c1040387000146ec86840a90098c0681858707895b490b04000f0905012004000c04aa324940e0113b49c50634725034dba2302c0a42229286834928139df0a8a40e5d1d44848501c225231a0211182be10a8a41a903749686e02b28966e112928214887058138d49a8808b1a4e4da6401280c1f0688ac0c5c2425a725c1722924604f5c49a5cce4534c217ca3a30244163503605ca9248a9028892c203db41592802cdb492c8024bd49c488737a281e0f33d281ccae129210f64125820ac15d3460348c6d259711b925202072944b1c6724b284eb6923928cf1c928752d5e44a4231ada4903127c526940c15b582d626820104685544df840a50201042aab0a8897c829a080411d447618082e9308682c48492080410c3c55440e5151d51303084a0080410ab89e08041121e32242614507ff5205166d486980804103cec60812320a6820104755260201044b86035f340a782010470e1d51029f34854460a21250201042aea38201045c8ec3213460a3a90212402010415d9200)) (PN.w 0xf85028088020086830c0c0ac00242418407c081024301c1048400a3e12022c063002060e2c3427c4241004780800107c000810144a48480008a048503059000088104091f09011d0403061602040a1834008a0d860e8c900c8d07038c02690d08152013180d030b0e0f120f020204403e0c2e10141c2a2c1e9f24443c3814245808500c7c082ac00c241a0426303e202a241e0469045958e824ca9251ca7a644a0e1a23a492913fc9258411a1892ca857d5492391b251d183a3449c3c0b4624f2912ce9238f0316c8780c65764563e49852d1c555d49608561ea2a1e1732382dff24948419b949c9a141c24e4994629c163cb8a4e470e0d11292030ae88c7b398a5a482c9e9392c427a492422d4b22b06277bd279204c269249c500649656160324a256aa24a47f7a49483344a70d1bc14f1504d6127118411e93d305b5949c500a59a4f400d129e8e2b4922b03fba8d140f311947180be11158c040f293cb84c0a7a0ee13c8c5dcc49e68560589c28d9509ca8916c84900804105769208041119e13c520a78201044f19c514acc82980804103cec6180bf2521a0a12761815c21a482010430f251507e8829c204b141204084203a2014f1cb894080411aaaa1a620a68201047552151075c9d510c288494080410aba900804117d4432a20a38201046e226820104685559889d512201250201042aab0000118b0684204a0707901a78201040f19400))) (PN.w 0x18148064485c480c40744834218878e8289050190068084840e20410203021d04000b2000011002f9e2042220060820061c163e0e24560404446478687048647c042c6148c828b8d8703090301078401102eb90605121f1803040a011710057e520c26203e30262810202e300410e9a0520090f13080d1c0b1a09096b623a181040360612220c041800382450d0d04aa68945453f3498521aa924b47060e7664a4a5c9524a18a623d260c32fea928941de3898e0c45e908a064a2e843030122fa4d28060d18692394f5924d2098685269e078cc91c55a2bf4968c103494d1c7903c0496329fa4a2b0312bb4e6460c0beb88d2094fdd249030c690a474652d5d24120a7b2934dde30a594ad34a860381edb49a961ae24cd34d908ca38c5a7da87470686e4322ab3e52874d7ed43c38b0d4a4a1e74225030d0c924b08efab523121f8a48948c622d48e020b459cd2c9410da44a483ac024747490ad248a982d892c70c02049251ab2fa29288aeed259582c5bdb28255206d140f162348901b25034560c23f4d4d285854ef48c460e5f26e60a306655238201045c8ed6948490080410576900804117d440a671028e080411b88901f38020a68201040afa58604288238080421d7470a3cce271450889504980804103ce814506ecd029a0804102ba7145209d50294080410aaa76180bb51269012c5056282904128409040461022040c0c093c650781e6d4721a0450d0692080410c3c8145da120a50201042ae9200)) (PN.w 0x240c307424340480581440104efb40a143e341a08020a0c3c0a0cb704743c04305c285848404c40804227418001e2c1800203e0210060221e40c3454800810405c04300049dbc8e820004010902001009848306ad09f468501c005a007948dd04689ec828f868005040304018186100bcd084c99d6009c20c438c8d9043810314341824082402183e1a1e1a328ad9a6d04142d8012185618155f0d57a22c9c602e6551a62410afb1b1c16f75e52625b55634b4b2a0f7f8369894c91524903b635fa6942c0e0286cac6813593da4941063963251a1f00d25150980d734805285e5a6963c0b4852ca4a03ea15da582036b81b482a089bed68c30a422a462a057b606923a1b63a4b47239187636355a5424a1d26333168e8c77b894c7062e2c7494361088fed2cad95e295a482a19307318011f8a9c6905211917cd18a4181e35a59285c791349240ea5c26924e0c3202d24a83c50a991829b10e92cb02f64496112ddf26d312502e64da6230a49a1b28180a7dcc6960a207ca0d3074134a75a48e0ec61eb4c4c9eb9036524e34b121a160e27d5692277cb62460323723a6962c57ba08d3070212be9948e4bcfc92818b21785a61404b41234c182a714d696521dddc4dc2807c6f6840a50201042afa407c5c8a40950201080ffa670305c828e080411b8880004a528e00e1ca16d86012e1ad8698080411c3070a356c51029008041057666182b209308681288492080410c3c5145c9d5d15150f6c841250201042aa8e00))

set_option maxHeartbeats 2000000 in
private def check_chunk_21 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,-1⟩]) certChunk_21 = true) :=
  ⟨by decide +kernel⟩

def certChunk_22 : PN :=
(PN.c 0xa6a956 (PN.w 0x1d127580211a152b1d3e1d3c0c828c64e8e64fe36184a908448787c4aa822c7f09573005360e0e24142ed4e810e129f3f8e3da020280e910f866ac8ac51160084080514bca8ace90cdf49a022ea86a1e1e8a8e80ab005ca320d67494d114d0a2630802c7e735b13f93221bbe83bfab2a0e2511287289f8acac01e17e0104f42cd4641085c98918011200cb5623928c9de87b130984b9717383a38c6a58aca8a1603014f74c0784483b04840668e3e4c4708ca060a5646048500c469f91d42118454501694770aba23a03a19712605085f0703e54706067a5cc0da460c9ae7d7441c1c053d15fa1310c960fbb382407af8e6480c7c13a6a4382573ef5110f9060d4930ec14d9cd258e0188e263c708c603c86a5a593195577a90a0a0220d4f888e7425c4e2d289853325ab8904a6b276b344c1c0bb46e460c0703bc128311c60713e941830004eccdf544a2520280068e4c0ad903cc25060441ee16108f89b85995094541167a888963e5a9ffa8427033aee6b1e261d9b96c86814ad49fd888e5024e0544c1f181cbad176261402282cd3098902fbc85a8945026a1762428030c702966141297a449b2b1f085d5c220c0c08ff44d30842a24d44a88d52810082295554e43c2c14c14258a09020301014080a50aba50a292c5c8147040208dc5515114d9691c100822e476764e0ac2480402082bb4c14258a09020301014080a50a2a2851b4dd7014a040208555500fd2332814904020861f54d00663eeb051c100823795301008233bc00b938bbc55500da6e5b0860100843f8144353e9e92d4c308a0b2ec24904020861e4a040208c55568d3c814c1425840941046101a040c0406285d51200) (PN.c 0xaa9955 (PN.w 0x64580430242c707c3870146a16c81900705018401020a838f87820c2824541074141c3c808024680847b845a502e18080660f60b001838ffa43034f03ca4b40106007d98eca2482848f8702810100800900100e35e93891dc5d24460021d89d8ce09e8898d03000f8386850b070480094e88082c140828182020043c5c8099794252860ba0f65a5849d3741b4d2432dcc46323009a94ec8c601f57fda69721076930a6893a4940454925acac99000ec99191dce408a48c1514d1950f0524e9287cc37e1d8d8082476fb250010961a6964e1669b6d348c37699193840c41d1b231e05ac4c69a523e5534d2c781124b5948c5d63e91d1810191da39107429ab47180ecceb68e4a3f7a28d34c8376c48e56eaa8e4d2c8a8a67492103dd5e2c9c59a7df44830159f06c88602e73ada48d8cb96eb4d250d9b33696000a0a2cd418009e1bf269a241db7a8ca40201f89da48c56da693498924021a495a3431eb25230ada4b68e4e13e946c600996d195a6901ac249252415f3d1a3828ae9ed3471e3d679268043b7b4b4d4ab85b7d694562d8cdcca49d375544e3609b35ed2c9335ee4943de771a70900804117d445dc69028e080411b8876180b7ad0292080410c3c92080411a9e1af1250298080411bc2941c318cd21150a6ca41250201042aed807d6871480551d555049a0804100be7544389ad1d1524a3541250201042aaa38201045c8ec10a12da828c4144412402010415d8e00) (PN.c 0x9a9955 (PN.c 0x56aa95 (PN.c 0x6556a9 (PN.c 0x80004 (PN.ec 3 (PN.ec 2560 (PN.ec 2304 (PN.w 0x9851125b68f3fbc1940120dde65e9141cbccdb499bdf93a00a14b3d87482fe80deb82cc01052aab501ba61a53277f2e4e7958250f16246e2692d1aad92849c0ba00a0e810740343dc96cf47ced982168cd250d720190874321f00da0c56203c5426947a110fa3906787f05320022282544056ecf5149cb43f8a0a0f110d1db0090426a84cc48c44a9fc580470d1484415c0482fe44beec5aac04820ee08198dfa233d2d0b2a143211021f10800b534167212663e8a6a92b4d10054548c552412b082928443803133d10802a1250da5a38300bf809b0e2e171810ff4800303c087c146c485878000751e640000ee88b25ea2885d002e587a8fa0d1d1617181f1e0416091a0442c6ac61e3e0616400a34060a0e3030195d5ec3d0c08a461fc90412859581faffe41e3a2e160416001c28283440dd8526c211de9fc54243509400d101d204e4588463b4d34ac0a8261e444521c2b14db9a2a25953cc48515850333c7c3830300cc03be44a03b328d09a2925a97fb60f1452493fe4968ac9c2a160ee456471acf74c62b0c12ae125b0801831d74618a83020918d14471807d768f62b158856e97d1240c84eec5b8a8a23c2231344906bcf075c2288c38af53f91491d3d1649aa01cd967ae709c0cabdcb5a5028205091d11d18260daab8a856501bd63c4706e46c093a158c6d9a10b51299afabe06248296cc3f47148ac31535d28a8540ac889ac52291ca0d24e2a0302978d8f1452be6988958ac395cc6ccd44fc3fb13ec8480c18c34f645447acecae69d3a816dde7ec14d040208fe0320e36acdcb2a0e1b4fc830928100821575403f09e2fac1480402082bf49040208d4f090f1683053010082378520100822fa8899c688c147040208dc45108280202044587045c961a60201046887b357cad9c8682f3a41a482010430f2428f2eefd5a028c159c8a188e080411723b090f2c61a402010415da7402061821a7800138261849a080411f4055440bcd436545407788561250201042aa9200) (PN.w 0x2c4c3c240014002020104080232fed85010f8b020a018688830685227ea83474585c607c7810582468101752218489b691119e8c8b4024051c0b09a94531e14d6dfc34d1598db835668a4911f0a98918c13042f9bc04231187f0f2a7410761933250420045200180e023a103e28202c020008112cc28200c085c687c3814581c1416046993b2841a9e0da2040b8d8c4013ea08b4fc70701c956938815cde0076885070f8b088d0a818186088531eca8705058907d609439fc64c43010fa45e0694fe36b63a388028c8143bdb20f1f030b20051a03050718180753cd600181e043e0a36242c3c00020a1b62c10487c504c184c0418383420ffa044e4e0c6e34463012322601003fb6267292517802972170605342410e5102848104818f85031000860405d209c579a165fccd35e90838b8161cca89d1d8cbf8f3fb70c3008230816a8b259f8223e0356496c6e996ac95ce3ab2c6020ab459da48d953f4434b182cc2246a896095c9294565204ebc3de292402767b711280c5a1cfd08a49620e1e11c230515b2b86ac8e6fef08d51493ab239aa0c40a143b562343f0ee6a293420f22d5121f12341a5a4ad3ebeb54283bc99869231532252d241ba41d65a482b9589133f2b7ef492a018531dacd1511cd07c6da3a3338105352241cd8cb6ac96bd4a16d48a725f84a2522898b92419187d3e52a250dbbdbb540604aacc822a15a6a9253514a1bfaeaa6289fa6ebdb35648048617fa2a2883802b8913a7500103341ab500134011849a080411fc0a01fcbf51029008041057e9d40041f0160aa041242056282a040c0205147aa270201046ae838dc849e0004808061268201047d0240201045f513da3840a38201046e2268201046817c18b615829c0804108be641c0d70eb60a50201042aeab0415020a2504d140828d0aac2abc8e8a8be59209281008215550146417f84d214638a0dad1c100822e477941e20d20100820aed30100823443c291706d4420a0080811161c108dea612482010430f1400)) (PN.c 0xa66665 (PN.w 0xf808589800981060706070e1f2848c4ec52004c19705848689c041fc830301808f810e8a0c0a02018edce87029501458c41561fc48ec2c4fc8a058f8d05870685080e088030210e13000e1c01201301130700218c9070180800c860f8805090401886ac8187c040c501048241c644860e5bc42216103a0616040c102a40404b802191804151b1b1718201c0c0521a95008204800d830f8c0710010005c188787c082800180000280c18003a2341e22143a0a220018281a40380c3aa031f1c1d180b1805031d1a1612795098b870a90058e0284868b0b2384880c0c805c00340808103c580cb29141824240a3e083a181c0008261c14a2e704f276d5f800a0c19493c04d2100402063a1c3e20100c1805436434442434101800181c044882ee88d89858aa9a01fc0140b04a703512aa84ec6e022b032e2af86a4061989dad5140485dcda38ea9d2495458447539a58c0efb8bb544f137ee06965238a8f6d448420e07da50327c37b3460316db846a4480dac68d4528348d05aa92bf1aa92c981264a5a592825d20354290db3646920b6c09247297266d238c03762fb230516a5896a25a15f4247460524e36a252d36a34c641842b3ada494aeda09491c2dfc25a91489f974b511b674cfe6a82c7101a4a1d463d52903156fff3524b4a1eeb6a8a42bc29cd291c221d45a90c04e214b4706468b736923078d8f0d3a48201046a785044340a60201046f09f5001e1140a68201047f02428c134e0d8290080410576a01f215b5029008041057e60a32f49902aa080410556aa0804110d542a12d0256080411aaab01f06e6502a8104b14250a0a420461014a037e900804117d4455161028e080411b889208041119e13366d02a210500404089e360a293d162a2042f6824a04020855551082802020445870106fc18292080410c3c9d00d9d20a68201047d019070d67d40a50201042ae9a00) (PN.c 0x6966a5 (PN.w 0x728c3062ce7ecedcc90050a60f0ba16107f4a5f1c653638601916094ad1cc00283b28bb4ab143c03b7881e488091fd987444349c8828f470754b195963f9b1e9c04060eb22a1fac688600acd50dc8c4a4c95458590248c0d3fb1078f83928b0b188c0779692d44bd0478c480606821520119b646e543a6efe3ceee4dcb0443071fea313770595c7f520b140b5a190e1ad1a999590af112a1baea58f40086129ae0064bd444ce4f928b80444218f4fec45652502c60062c08360826ada1a460a0d4c2794541847b5b76a894f5d08ac9061ab6419a82585b174b555208d73a5e2503050a61331180d50ce99a92382e5e9a912c99d5b661a891b11faa35150daa70463a3077cbdad2418100aa2a8a08e1f43ecd44fc685501940c2275ac3190604aff8c22594d7937832b1807da1368e7e71f0a4a471c67096a496081f78e45206e158c36a8a00b7b79044903c3445469253beaeccd513c11b09c08a8040fb61a8447167b99f86923194360cd1c61560ec5a88da4739d3521d1102b76a892c7ec2480608b2415a290187d9ce67150a72602e1930c11765db21185fab10c8c0767103514a092f76f22914beddd1b47460f00b86a43c925184d508c2e4955a501ed6d69b5452251a86652300b3fe4d1c6c111ee9aa139d7ee99a807c299351829008041057e900804117d4404a27960a38201046e224020104535107832a582aa080411aa8ac080411165c0f644b60a482010432f2b02010445870299ab58292080410c3c9208041119a19a61902ac0804113469208041119e1099ffd60ab0201044f1a48201046a784276cb98298080411bc29c080411aba010e71029a080411f4090a304514f6aa08041142ab34088c612402010415da68201046817f356a40a702010422f9600) (PN.w 0x313770595c7f520b140b5a190a422c20fe94be38ca6c70c0322c10458cacb1fcd8f4e02030759150b10aec0079089878102830a888483a9454b312f4c7f4a1d06055a6805524048fecc3a221a4e44147a3980372a1d377f1e77726e5822180dc2728c3062ce7ecedcc90050a62ac4e600141d945da558a1e01dbd2096a25e823c6240303410a9002e855e01cc985c74084c1800a440168b690a13fa324a7050012aa20261fd30dd143c08203024643971f0d700325ea226727c945c0222096429fcc835792cd81104c9405c306a665642bc44a86eba963d0013c480c8c430952030b7ffe690303edc24718529a12594b00b295143aece4aaa40db02cd48a5c83f4a48f3893a4a039ea9d2403226d2944fdce4a39485d0a945282f469daa010309c4b521e17c752a27c42bc91c589283492311a99254298cfe924834fe0e92c9997474a497015ea4a473b8d90c835aec49509821274a8945f41a520607b1986a2460be4dec8c1738fa49630c89fa47460c6ed204d040208d02f837ba814e04020845f4ea009910534100823f815410082285563c0724851f4d90920100820aed48209a2816080628ca2e2c695208288a134503e081051a25c5f5212b02010432e2807c1b1b40a402010415fa8841401010222c381b58a0524100821879201008229a882485a055410082355120100822fa8950e4147040208dc456040208ccd1a9890548209a2816080628ba349040208d4f0832c8814c040208de1490402088cf0826e6815108280202044f19600)))) (PN.c 0x59999a (PN.c 0xa96965 (PN.w 0xa4560e082f00ba526c5658502ee48e00dca8357cd954d028d470eac8b888485840283090509001019de28a1680825fc29dc14b80d5935750802587188c3f92003003b8058a99111b070916071403070016203fda911b9149f1fbdc0219a1d228b0e03c4810346c14548078582c04523b41e221a160e0e0a282c20184019a3a20130405000a130306040a13aaf20a160000381e401a020e02043b3820213160512121f08060909081b921618383e1a160e1c280210076b0414248054482450040834180d3d9040a00402a00000010040e100a25c5a160b09180c1408171f11040220039060f80010e000e06818980891eea880c2c7c30181c20240018404016f64a882fe7c125c0a76344c506836e4417d7cf035c8c8d00551760040143a0a0606100600001a3040e4e59c49e0cd206c8871057dbe0089c9651499666b36a49e135d9ad446c248d15a50faf322944986640d5a48c02b8ea31818057f78698940d2ee2d488c2d4ba9a91307fadd33f241adf52894a8eb9fb1b1804c7e568e0c47e826d3c18ece86da80c0ddfff351026e07d279507e600b52271be6d2a1286fd03b471807278e68e8c179a70d2414143ddda983064610b4a050b3cd76a27e1465a50065115ae6a4440d98fcd50a41fd441a50327665ab230528a21e6a8a00bd556d50602acaa59482888576b29181763c16a49425a2ccca40c69b39da8a80276a3b115018fd326daa130615cc34a036b26126a5403e40052410082187d2410082353c2eaa7a05301008237850a899dc4c8a8c70424a0402085555108280202044587367c34a0080411941e1d3bd0492080410c3c741c655810294080410aba9d40393f9029a080411fc09a080411a05f0bc91029c0804108bea608041142ab05271960a402010415da48201046678466f940a80201045f0a402010453510e05540a98201046aa270201046ae80652a40a68201047d01600) (PN.w 0xfe7c423238260c607ea81c42b0643c4810346c14548078582c04539f4fe606a103c6626007a64bc344ac4142c0000703c8034041c04092365422360e122c0e28060e002c404559233022d80036b7a0d480057220be23e24b8b680d66012480278fe53c4307c0008700070340c4c0448d7a14206cfed4aa589e6c20c4b626ad6501fd5d68e15c98950080e02900c8284900a89048a0081068301884ee850cdfd6850889c953c78e9318009f29b602c009be249daf801ba5b11f1e1f620e7f200914063b182ee2fe54182250443470b65c2e28208454680c2c7c047c7850701c18281c41e82743f002ed07296625c00da24142c7c30041c181848300c503f8f44950a0595b09a911853ad234f2a5e879248328d39934b261eb0ce690523701f6c606399e94302c0ac374d251c10a4d5a891c121cab54480d253b68c0670d592d1c6d1c4a446301c0624d1c884359b9a925025309b514a1c866665206adb58ad508c3f0f61a9130b7ec950fc6cef49030139cced340c992b85a89f997fe9512894c944806dd66a54039329496a2a0a09fe2c8c0e61054545285d4a4918af06d2503021cdd350fc905b6348e8c1e324ed240c32e84da88da15393b29180445756a49e3634d0d50a8cd73436300bc042ca4a011e611aa0403dd71b51290a77dc6a4301c6d1ad494058314948e649bded280d2d6035af48040208a6a23a30a8153040208d5449040208ccf084ea48150040208be149040208d4f08b980814c040208de14ea0052ce95a80330620934100823f80e8a8b40ba422a1e450824a04020855d4e040208d5d046bf6814d040208fa053040208a1558270e2b0520100820aed4420a0080811161c4a8f926020104688784280466184c6a928020104650784cd0422482010430f1000)) (PN.w 0x78902068d828a900f0b0580845ca80c0c80641408243808243800cd8810e8a0681080187038585103e610b070200201320150f0b0e0104a2122c0e0e32143e240c34040b9624407c0c2840104844245c38601a434222604160c221820280004413ac434441c2404000c2004086880d78860a0d870f850d82050a0106eb911f0905031c041004190e021210420e2a1c260002020c021a403573a44454041c5024480c2c0c4083adc8f81058580088009080c000a4939050120190109010a0a0b0e03064f10f8104848000028b000f018a10791a1a1f0b111920010004080106e216103832162606304002020e67246c280420142c207c401044801f090098304010f02888c8c880225b1269482a525291e43f34a6800fc7a4a060c94a26a4360b3525218159fd128e047a488c155e974a25220248ed290b200a3a3250d29492ad13643c07edaea521d234a5238302a689b491806acd86963c18f1a24182a33128a805410a34b2679c5529a10dd93b2b05149290e0386a8fcadd4c91834a86087870e20940f088f08a40d609c494060b95bcc6058254d4523053f7a4f2890ba1288d8568f5b512d67d2a49f8046a4b27095b1292803ce983522e79424a400f4ca4e92080411a9e1065d10298080411bc2a608041105540d720a50201042aaa70201046ae8013d540a68201047d0298201045f551900a38201046ea240201045f510228e40a38201046e223500674829a080411fc0a60804113d54047c502a4085114108206c1020a35712410082233c299e415108280202044f1a482010466786a1c82a00804117c2741c0e0ed0294080410abaa210500404088b0e0cd288cc3130a424904020861e5204288a084103608105132a305e7d1428c20a4480a3b7e21a9820104155a028c230c48e080411723b3d3212402010415d9a00))) (PN.ec 3 (PN.c 0x200001 (PN.w 0x48540428801c805c4c541c20bf7d4c454702864e2b47262b216fe37a4742201b440942c500115d975cd0c021aea02c0a090c89878786a1a917130b0d010500121a0a2016071bd05878f86010186010607030f027a0929fc3441a89d9044010440337e887090a00838c89020407808f85598814107c601420040c085834407422486d0d862fe5e3e3c300012362f4400187c7004681c1434604c2841cc4caba326a26140a706854a1000d6ca2709806d29004d321c29622958d20436041e241416143e0e3804dd641480180c7c107440284814449306478b07018088a5842586a36fe84a4020190612d35109400e59504ad891471811f4aa6300610219ed5138185ee0989c360af04ad50176c1b31a9158b6d4c351069cdd87696062bf8b4c780c4f1519a70c02447734a06425ca268e424d11a4b1e101cb06a8566b4266d48a4370845aa150fb5b53490639a07869c540b17c0cac0c8f7d5daa1485ca41b4e4b5ee3da6964a210d76c940c42bd7da882854579b5205833312923efe8c9511d3d30eda90c08a512b24181a029c6a4a20c6330d48a81b6b91a58e83227234a1d0d7ff669206997e86d2895f42e4a40654deaed1c14c28515a3837e726a3541c435e1969629e2932524b5486925a3883b5b32118097f436a8976f3f14d1cacb8f0918e030d018131e185ba612f3f005de76814d040208fa048040208bea20bcec95020920808112dc00b1f5048e080411b88614540f3d0294080410aaaa81049040408cef0034b6814d040208fe030a29c3e2814a04020855d5408238202044986b515940a482010430f248201044a787449140aa0411c101022795203e7582204a81008407fd50208e080811263a07f110292080410c7c70a3741b51ca8856d7412402010415d9400) (PN.c 0x559a9a (PN.ec 26 (PN.w 0x86590046120a3832d8aa8e3c26c40ce094286d5454854200cc1c1108489890e85088504030a9007254a4800447c3828087824046818381e1241202282a043e1410181e28069dfe211150b090a1114000c032018380490d02848a028f88078d0c0c839fd1171a1b06170217120e200c05206753a132da63f88a72f092eb0aa04f1201e1101130b0109201b1514a6d20804201e020e2a40123a0c120a16209131f08100212070306121c058510083848090008b0587858c038bbf08542864005c507450288030305f2c42a4004221a1618041a140009aca4794028c65a95954e53345a91482c32334e2b7d9f52928c02d703561d0650736aa30306752c604dee6d4ac35f2f6a51050b3c7e69a0c253c8cd2418171465a90318c9c634725d00352aaa218a313522b05e9306ac4424da8cd446080c7a9a382951fa835106483cdc6300a174374d491c82a95dab0e1aa948a4182465518f018ec35db490520e01a6ac480f7364d440c16ed798c0c057633b56193333d250e845d7f3524b1c3c4764243750e254521b12f16aca24c74c8d58a449b04ac92a79700d514423ebcdc8960c74057ccac0d1faa0d8c0184ec8bb1e181e5c129150318a732a1d6bd4d238f62ac496a48201046a784a22440a60201046f09d5110b4340a50201042ae9f5007e1e40ab0414820a25047140c0405147e01828cefc5462a2bd2152a820104642ec68c86900804105767e001c155029a080411f40901fac520a402010415f9c8683837498080411a21ecc409198621bdf47618cce222482010430f1f50026c740a68201047f02402010467511947f40aa8201047a22407d3ad340ab0414820a25047141484051414f9c516b7c9d51022d641250201042aa9600) (PN.c 0x240000 (PN.c 0xa96655 (PN.c 0x99999a (PN.w 0x6060a4e56cb92d6a007908283f89a26c024ac249f0c9baf8a0eabe93a1180610e0004141047183dfa12088edcfe743c44740286d84a09249cf94c458599ce00c958d011c4c823cb0881501140102051f40470914263b376308557880285207121248fe46408c1e886a6a360ae88b25508200d4019c90c4e9647d6ca48c026b7348a1c97031f3593069009237f2b1f5019400e0b096e565672fe96c218508c404c5e98acd9f01b7f3338722b643f6f05066a0e8297001a36ba74cad434a0309650a4380c59e4bc18f6017815e86d85c8999bfa70094070f821b04bd72092f7f413a78234a3f730114723e42fe0c521c30e41a508280601434e40dfd20be0099a88d5514d078c3c93560629240f6ae0cae9272d58ac78c641a5033d81291cace92899a90318bec234b1e09d7a16ac5bc9a4d46140ac3017affed38acd3f649a50293c7e43542b39f79a6a48e0cc4e6d1c143b95c5abaa408e283574b3ce107656063586fed480c674529a592f2eb294944b38899958e85d1e7b4a1d0897ab6a8a45296c6d48a45aea01aba5185bccb5205333492702a4692f3570530819f6ac9647a452d5d3a569885a9258cbbf9357035041ef6a20a6c2b34d24ac204ea1a58e887c18b488000c9720ac8201042aa248201046a784308540a60201046f0995136cc540a50201042aaa402010467510569640aa8201047a21c685b9af40ac0201040d7a407c641040ac0201040dfb0000400ac8a15820a4100c50a8a72a23d5f92a820104642ee3211412402010415d98869f4ea4ac105208258a031445870ed13498080411a21e511590692080410c3cc05135620ac9e15820a42024100c0405142a89f801d2ce40a68201047d01600) (PN.w 0x11ce5fc94cdb8b5f8e97a01c81d1c406fe905f004cd446aa8a683c0d040d9dfcc0803c70040c70ba00440d41c547096d21c290018e612780ea4e846018438001050411c60f497ad436fe6670e456c87ede0a0cd4096d2344d804958493e19375f141d0c3d520369a0583931a99a58623c02849007f2d1f3c022420090d605afea22666fe9c02501c3e086c12f43cd12617f3f246a244c25551a3a720c5a9342bbb3f9701140f1137a60de14904476e7f3a1e223a01436c2506a0d25c0068dae9d32b50d280c258915688dfcac7d406500382c25b9583a3c4284c766ec610aaf10050a40e1ecca7f3e3b112f442b60165c4e111dd21c062cf25e0c7b00bc0af43609af2247f2320460f4435351b05740872d134e06056fa9f2258ee7bb7035229c872096a48e858f2ec901778ed4acac278826d51481c6e3668963c7d0d68d48152fb3b9ab948ad7b7b2b2118f8c86ae0c15a7abe4524bbb51626964a5bb4a2d38ac30079868a20a156110c4574e1aa7e9922b8c27c146b2b1d9dafab68e560cb65e9457540f79345a2901ed9c0635705f888ec6ae061a5f0d64210605303a6ac560d2b745c52060599136a2ba584d1a3bd150ac2a331028943a5628bcd38141862d5a8ac960b6c5d2c571c16dee26ac8e0a06c8d49441d8a4ea8a4541a955ed5861cc48f1a9158371853560606a03eda158184784aeb14240201045f510be9040a38201046e2248201046a7864b5040a60201046f09f8004d6b75829a080411f4072a20c50bf6aa08041190bb124707612402010415d9c6843796c1a0686739b412c0201040d7a402010467512c6b540aa8201047a22407c116aad82b008041037e98080411a21e0dccc56ac105208258a0314458702304a9988684818ad8692080410c3c75440f3f2d671450602f76b208041105540e491661a50201042aa9200)) (PN.w 0x39960164a80078c0b965488c2789821c01ea804a0189ab6850a8271060b805904260a1206391a2f06720e0f00c21c001430086e547210e4417a0104bc08cc60607c6ddc700873f35129480978182899abfce0150e01b4f9d5106099b5b0c44fcb18f148fb0832eba403026020bc9574215376b0073807256501f06f23e56fe6c14a00c222e7c18e41c454d0084758d41fe01b96928b418cab9d86ab93ad12b328174021600adfce474900098c0c011d99061090bf908d9d011b080305b03007011ca4a20cfdd8d58b827890830eae691cb4184a90303d9903542bb251d118d29a15706ad5a5249ba7615839566256060ff92583b4d92967e94452c94ccf34a4526330a2b1d6383128832f87494414e4bb4a8a5c239258412512a23a0f4a2574e0df11a6a49791532584234a2963a0917a8d58182a27f9abaa0a2f1db562d1e32a894ce7c24a060664976ac97c40e25421ce6992383062ed1b523918e2943a816f247051b18d0f0182c310b493e6a32b0701d655d2fd22c4a0ca892bc414a04020855548040208cea2025288155040208f44480f82f78815608258a0a4205010105037e65440e1f50294080410aba7e000d74d029a080411f4072a20baf52a820104642ec1cc0412402010415db2a8013882ae5056082a141482096281451744ac104b1414840a02020a29c8068a7e00137a4258040208e50330c0452495820a4104b1406288b0e5109310d07374834904020861e670060015210289412c50922847140c0406147c1248201046a784253740a60201046f09600)) (PN.w 0x3404003464045470803838303ca249ea500da92248e0412902e1a48de2081f07021a10160d130d061a77cd50b81048586008100018110010a0e488c10b8dcd0046459fc2c40585a492210b0e24bb2880a784bf8f5081360b80251002160e014d094d0d9910a8884878188810609040d10385f68c91cfc8601605c09ac95585b4f08d3b9014c03307861aa3ad001a214a534816644d6e1b0e7f1f170a4810489890e85088504030a900704ba8db0c10020e081f100d050715150bc01031140198917831185908ba387bca814055dc0a014d1f5fc29b59925085870d87098c0b850110008204b517b0808151e0712050907121f0691d91179b4011843e92288c0b2691a6890d1e23261d8041192148290a06575068987818401050180830710092bc7b0000000100200904090202003b9151e95859c8c3f9a0f2506350d0b59a8a0ec5464342409ea004578a78dc80329723c00c8e0121909c1125a11e2880475130375e1a25153b0540d078e80898902080080028f101547682554746db1504449a4aa00a60c89b5229271cb86aeaa0ba12a1c575128375282288c1201903564b06d3113a258325dc0e34905418a7768e0a0bc27d344b1e252b256a4a220c3cb145206095ec0822a28978598290ac184f6590b8ae9264ff54fc522a101f08696481cf79ed5c6dbd6581a50e8dd30a31d183a627268e3013b494d2c741505e968aea40bc4e7d4561869ecfa6964a5efd94ca8745057858f01de46e1b545208c78ea6291583f933b2b0308d9ceba120c041409b511d04269466230eae8d891c18295d80c8ae96ab2840d1d18322725a92583d7009915d18105781a55608290412c5018a22c383ee020c14904020861e3ea00f0be814d040208fe0490402088cf0877658b055820a4104b1406289e33f000a98e8b0534100823e815820a4104b1406288b2e0576dbb05241008219792410082353c2ba45a0530100823785201008233a8814d52ec155040208f44480f827403305582096282908140404140df9d511d3b840a50201042aa9d51049642d8294080410abaaa08041190bb04bfe5660a31684fc670a309690b61a402010415d9600))) (PN.w 0x9081f14010202030016050896c2060c0c123e143e30202000086ba454100c24007c281848006801da8828783038d0b9006818889022019031f1615101318000a1b181472321c0e0a1c3424242e3e161604d4646404143c1c103c482828802b378868b860b860103030086900951515a11154a7f0e30151c082e231008838007898b848a1005090a66b1011a180b0b1507080e07021f0854d058b82068e0b8f03838c90085a1900011f1a0a14080f15100f1004b39010f82810a018e058284810f023ca970ccc0c8c869fcf9240488fc60261c00163e003e38342c18017444207c14105004602c0424006adc4869009860e820c87060f0483cde9248c5958545204c84e6503db704940d3da34a4a21447d2d1c18107391aaa0822d892c761b2a44a0cf5dea54166a3b1291685d1522a3fb1d2382f00fa92874af0d4a84a0c5a40d54e4de0aa993f311b130892d291496dac92c9598774a296ffd32524bea5c52a28a86c0a33e181282560c1058bad44186f50a1a5a483cfa635139075f924830dc1ffb16064f029128f0213c92c1810eded958182913335206088d8c6a4563cea24692080411a9e107af10298080411bc2c01f09a20a50201042afa3820104688ec24882aa285208138406c2030101450c76901f47220aa8201040ffb007c1508292080410e3eaa0804117f44f1920a38201047e232701000a38201046e63007e600a482010439f9c28c3f77460a3080b50490080410576802b0ed28e080411703b0582d3006c3e886aa080410176c1a1b002aa080410376c0a312e20aa8a148204a101b080c0405144f599512e488294080410aaa98080411a21e04249198604a3d4621a09fad0692080410c3cc6180a920aa8a148203a101b080c04051472d23800157e49c080411aba0aba21268201047d01951027364641c35021250201042aea200))) (PN.c 0x240000 (PN.w 0x716061719041f180a100c0723fbb5644ccbcb2be34fe60b47a94ba1590216037f261a460a13112a013e43b012e852fa2a9a93fb2243b3d302511c81d79515d9411fd48e004813c89fb4b2ac6844fe08c6501e84a6160ebaa195277310d2b096248800b150d561078c0c840c860b860610028217a07ab08012015011f0a0c1c150e170c47eb642fea42e5c6a780e0a62745c08fc9ac30a139fc45743d59f075297d1fdc4163020223e1e1e30400410169209a14465b142d1110028010060809923eb8b09e96a672ad001c06c721c1a1d474d4e0e741b3b531e06801892d0a29270d87008d90288129bf837f083cd9fc207444489979400c691f5943e63003e2e342a3624ba8c2932841c1601c42d64151100bd112415414989bf3399a69635af10400681977e08991040e0604804756c11fd54185c42eccd67cfed4d20638842e85be83a4254340a1a1b14111d295f7f92075001a392283b3881f1d1386bf86e04924f1d0a5e46dfd28686000d4a61a4a48e705300308846f29e244a4326a3373332d1822041a0e1c807c34af5259cb08f9286889b212f2e403fd44921c4a0a9900561a47dfc784b4fca45856c416263000720cfe942008d02284a6c4b0a2513281727297f12dc90b279183b11dc0058506890916c4ca00e0fc345c5050a51135101c162e4853d2d015f26a8a4340ec6a6f424050bf5ff5e250e98a449392c7bf370484231808430d1c1496012b388c06df8ff6f452280aef915e258e836baaf11492537f7f1a3830a6310b312818126ff813aa9279378f52912c0ddf5b39b88e56179cd4fc4921239d286380c610a38ec532832b3946480c58ff7f84534bcaaf9b8227830edf9a3f14c620148fae8a43809ca7c0c4c062c721d7225928c525d4912c7834a78da58a0428fbf509491379301a51286633e6314d3826a723c8e9f49040208ccf09abbd630540100822f84c28a7789b6c14a04020855d49040208d4f0bb819930530100823784f540e344d4cfc007e0426d4c209c0808119da030987e61a68201047d01986012c94378a0080411941ebb7b98612482010430f18516fc53d999511abe8318494080410aaa62a2d852bd68e080411723b41f2bd612402010415d8e00) (PN.c 0x80001 (PN.w 0x99b0718bf903eae1b221b08a0990f7f190b280834030c1968702ef272a41096c220fed45ce04056d6e405cd8144800450382d3600f0bd4888601018abf9c00ba0682801b191a17803b123514060e51182b06785000f82018d018c04828687090b608875fc9c41d82dd0bc6c84a1ab464a685892c98b482a240122e1463c10417804132573801184b022f043050399c03b86078ea30313b10b8cd90f1002011d7f3405760b050215125eca449a1c1402683401009566244446016c61e4b05908f4a0ac3389ea71a87b5a6989a402b08060971531d52652b0a3520000c8048357240a07433a64a62c27d670d491c1c9a11aa238643f0b5423b4aa9238c3aa6e950a8195565a5829114413230616bf3e68c06239dacd2c18df09583409139b4f4b0a04d56940c2c48ded5148366415a3828b83dab1816fae4d288302de410d14460418d958b030cb802b524a6119d258e86995a3544938cd816a4a20f2d0ad2c601a5421a9a8837a2de90940c4d2f958f0189f240354161b91456504a41f62514b1e6d326560696c54ad4924c65ed5a882a16a91b542505e5996a4473097a481669501258a04dbc2b5146a4cfd23a3030b4f3470623e6d16a49e38874ed2520116685a5928b35fab281e13cc12d4904020894f0828028154142902144504a1010513ca6544142190294080410aaa8d4004219029a080411fc092080411a9e107bd50298080411bc29208041199e15f2ed02a00804117c29c080411aba058f7d23800fa5241268201047d019070983a46544813e90494080410aba900804117d441f9c9028e080411b888e00b0c20aa0a14810a2281d080828e5c4c040208d10f0383495050a4085114128404144986927a74a0080411941e302e1158631fd9422482010430f1c28e884e40a402010415d9600) (PN.w 0x266c1c62fe40fab86c886c230f04a0d7f110d261034030a19626c1660af6064d009a00ce14347c6e1ce21e87c0ca53e01141df0c4a1142cd8802456c5c00119a89280a59b1503a10b02f1280559fcb01c44244c4d00cc38408aa1ba07919ebf8797b523080f20304be8d860edfc5c7525c084599802e32e47e3800baba34feec68c0c814f1afa4d0b12593169054480245c2845db4064afe2e3e342840282406fcec2021d0c20f0685431fc9018908475141f3bb1a984269e03c00f889dbc1ba53687c86c101809a444246a00301529f35744e34fe701a7832022eac1a5ca99250c4446016c61e4b05908f4a0ac594811820bc020992b9c008c258117acdd081cce01dc303c7518189d885c59ca3d8193c035870a8c9a0015a70e82ce20b8024147145346f3c0c57540444201000f82018d018c04828687090bd698350cd60290d9439fda0896080a4bf939d91a2a710ae0c13033f8308119dd529257c3134606458a120220143d7ae4680670568cfea412229a10960b8bcad78442845f1fd78d4898c5974f3c24f42810fe8e308ee45a1e44063dc0a36944ad019f074534718ce5e1629a486183d489d53160b2a9a27da943ab263c76c47180840c1762483059a4054fd545270f24ace2582824e2bfa1d230609f6e0620aa4940aff256c460395bf61062a298efb2a490d2b0624bf17fc2a9e960f86d054954417be191f288e0a133999b3755144aa1c14062a58c58cc9935106353261ff5a2c0c0d3ae13135491d4b3d4990828e7b64f312c76490eaf88960c0cc26f5b554894490d3938a6a2dc4a5da894940fcea62b183c06104fe39695509014a0650ae95818ddd0fd025524908d7a5b39aa6535fbabed488ca3c80308a28d68112dc4514b678fdca623830308fd2c1d524f058fdae8aa964bfd1ddf644e9208041199e1169d029202a00804117c29c080411aba0125be7961f8004c489a681268201047d019070118c341865442232be420494080410aba900804117d4409cac212028e080411b88654407d4a8a60294080410aaa6618390d5c02280201046507849d682e812482010430f18a89b0b1899828cb3dccc3812402010415d8e00))))) (PN.c 0xa66665 (PN.w 0x71a04091f081d1a140c0d01c432003e140e280a280a021e2c281221a081b14031c05180f131f140646c23e041e26262e1e3c383c2029b58420282c6428282080743c08085ac870b07850f890f84040404848380c808146010141024782810007d40081008f8701818181830a00037a810a1f100b1603120b0715200007a2141040160206040208320027df844c442c2c1444045070404083434888b810c8287838c0b02100e03b4e861d12ee13cc448ca593368c69287e14ff4a04c5bc9a4f2a2da01289e83992422182a90c0b14f8c8641ab89f494075f62a47051d99d2801083defb4f18a90811f8d8b4950092c053c69452be6aa4a060fc91b64c4839f7a3e16c4224c2d9f852894b06f4a04e680da29187f1c1218c48794f0306836f68e4409ec34ca41b79304a036adcba2305098ef469e2cfd1a24b277962423c395424706a6cc12523b86f491a40201045f512c60828e080411b88b1c107820a88a14050942822080c040582030a0f8ce8380928a4c040208d10f6bd93b0c034ce834904020861e47040208d11d85310544a0a0282b2812040602026101850c76841c06df10294080410abaa20804110d540fe20958201046aaa151031882a2285014250a06c20301016080c2875c60a28c3105281008215552410082353c2080ba0530100823785401008235742232414d040208fa162a202a905281008215d5403f5fc41480402082bf50040208d5f007898814d040208fe060e082f90544208e082b0806085c547040208b91d8558e921460bf420920100820aeca455ce254050421018080b0404144ca8c159f450a3078517c001ccc88a208041055681a155220a88a14050942825080c040582030a079d5a801624147040208fc44a0e021149441008227aa812d6a094050421018080b0404146ae2600) (PN.c 0xa6a955 (PN.w 0xe1c13077f3e7f5e26420403119218beec17007ef84e4642102e8e65fc28213498fca8d110d804d9494bf9115a18605060e018d0b2a02898035084c270d290d11030c350562fe3804ae3c86345c8880044c89259d28e53ddc2dde0191e028a0a8c9caf989a8d000e060101b74050517f221a611a1418300620022c518226fe2046dc2ed44e3256a8980999a30518019047801304b0616233826183fa638953888978587030c01231b1e0b7e2d8049073b0110473216aaa022fc1b0052664e1c141151a7d45196d181a1c402a2c5e800fc230b3003ac02eb8263652202692a6003c49705c6464740834855c8649129060ac3d96943bcb702511804a9306460b6f0e2ac9060160fd1928c0304dd34a1405f8d25930520b4351260424c669e5531732471825f71280166be90350221c7a3f64a06941756d3c601a903d91908e9b88602c2893b1a50f8271ffb230611cfa369e2c162470d40241dc89bc8a04c158d28c98582188d1a7818d530d34a2535410269406083a60c9088457a35a50337f71ab291819a79c6303022b92ad291dbd4c48e4f7c04948c15fecda3912daaeeb26240d7e1168d4c3037a7a0524100821879403e6fe52052410082197d48382019a05441008235714010082357c008519cd481008233bc01f4424d040208fe048040208a6a250d1c948a80d55a094410082355120100822fa89c0a4147040208dc4420e05fa8814a04020855df8002c79c80f8a215030260a12c204a08220c0c06062844874192f41a902010410fa882010450aac1875518290080410576a0a3a4b20910201085f1a48201046a784627940a60201046f09600) (PN.w 0x401586ae09878a96828d81168322082d554045f83600a4cc9c38291aee472be626a340038180406dd008ae44dfc408db85da89c64ad5130db3c4fa8a32da303438805458bd000b1427f222b430c0a0c1c031a165409af1401386b00d86908f86868397ba7980072d585b0e550704000437047c53f850426931f951a221b009b0a28e8317dd82e00fdf09c8c84205c38c9400bea89e429052605847007089a6003c49705c6464740834855ea8c880c0e80bf973ead182504029cf11aa04524d362c985addbe43630678d4cc600b599f759281851c041508c18ebca95a5933f54253260709162464a466efd58c8c841472099312322b4334a0364d880630068a186cc602c12dce248301a0b00bad3c629a784944a10a06f345002225002b615011c2f9cb4f2a0651f0694366d2cd0d402540f6a038a0853a4ca4709133cf16944208b3b6d1c9cc55544236338c46d3cfdfcb144813e670aad1c6024a3f9a90d8b19d4329292368e168e4abd1f21818f0b8ab6484538ec38d412897164da4131147b034a47119e866520cad9096d3d29439bb9a5030598b35f08c146902b06852300ab3f9e44f230ec45868e4419c560e44f166426da6a04c1e5e26d7a40201045f51061ca40a38201046e2268201046817ea8ef40a702010422fa90727ef940a482010432f248201046a785e0b640a60201046f0a828ddec840910201085f1a80201046af80957181ab500ec0d41268201047f029071c8cc4a618a8eb10492080410c3c841ceb8290294080410abaa4080411a21f0ed86160a482010430fa4020104535106bfa1182a2080411aa8a208041142ab37137c60a402010415d9600)))) (PN.c 0x6966a5 (PN.w 0x1203bf98081d04a1ae9d0a3206e02841fcc80cd075201891d4f80473d245838fe6c126c3276829c0e1c18fa26c3059663f80630e1b1c59430795d07401b910eb8a01f942f2eb514693524232f7f1d73585e70306e1244901b81c86168e888d84401c8b0bb0080125c05cb145011141fc54ac76cbf8715388811818c002d230fa3c9016b250254235c3333394a801a8611ba3229089921b9fb3c01f3d5fc180092d78205c0a4145534939de82c684a4d2b20ebec8acdc3cff07853c9601443c6454904885a00c579145a7f00625832386028da3c3e085f21b718031020d054c407b54000feb91b96a099959a92991e292d40096f28254c3c1ce00cb8ece4bd8200ba3947ece9492501a1420266f006986c574b0155d4c853d714a009020a3ab428883a283a2e145a04183700af460044ede9109111450d1d6d441595406006e241f00c61ad28050000964b8c0135703e34a00e8216d68e440c360f2c4f09f1f3fa6460a11acab9c4741040aff6943e94be2ec7c63269344e466becf2d048e87814484463b3b2d08781543452500f84ecc8c7c563ef9908c2891f4b4725040ad6684488f8a2422b05e3d36943056302cd3c2c6849e1a7801de49af912899782d59a80d89a15cb4718150fd069453699f2504221ec5118c061c523291884c5b86a0521401512c2518041c12692361a0bccd3c6014575da71483dfbc6d1386c16c82e38a0426db298d3ca48569c192035e558c34a2125af2c68e0c0d0142f41c1b08f30369e0432a797645292080411a9e113aa4960a60201046f0a807c1ca75d8292080410c3e954410b710294080410aaaa2a2346a502a0080411746900804117d44138c5b60a38201046e226020104688782fc025a80201044587063a48d8492080410c3c9208041119e10cfa9a60a80201044f1a50702b24758294080410abaa0a30bd59b69208041119a105ccac61280201044d1a38201045c8ec3d83dda828f73f04a2a2080d6f61a402010415d9400) (PN.w 0x205898005040400848101101ab10a190b0818051e1509090a2011421a0c0c080a12400016143210780a0d0f0e18061a171509012029d20410321812382a02264002096006021b040b1506061620050668000b078c018f8a0f890a078202290c0f030c1c1012131f0d01021772003e2422101214141c2a38246cc43c18184464207c78403030044b48b09810307038b00870f82808200414640028600004542000801388189900680088300090b8f010e2100191a0706000203001120020a32081e38121c1a1c0c103e081e188400546824047c380c783478186d0902b2615c512793c7b94706d5829e52e2e53c08a90a61482214940d8188940f0861231e1d32a08d704e290c52128258ae91b011aa4914945b612918d212943a0f17a4b1d82228e445701a4f200e9252430705188cf00a38f2ba9501c0dd5527800202c6b4f192c228e260ac0a232266d2a050b9051c95bf4a5031355e8909127ca70d84ec2894007f4c4944c235422721b8423a396d253cd426c918ec6e12318a7e292420c9d2494438258f14714d06129911182a129c96208a8800a482010431f248201046a786da88298080411bc2941c18429618397212482010430f215107bca1150bf8a01544548694080410aaa900804117d445c028e080411b88c41c58291503f8849c0804108be82a212a28e080411723bab0292a23c0690080410576841c2e529544c80494080410aba841cc8211525012802010432e1200))) (PN.c 0x666566 (PN.c 0xa6a955 (PN.c 0x695699 (PN.c 0x599a99 (PN.w 0xfe660e04663c669890287cb8dc85ecfe00947c00aca06875301ec1cbf9d152037822b89160d01088464083e0044119c215498b0d8548c13ba423002208d60ca64c5474224a2eb6221116b19193c275a44361e80085593f808a09219a3396021a0d1504cb48b0045c4c44040e01644c0410e00a3a74fe162a0aa8a02e9420298120a04806b001f111c1c2934530fa7d0600c03c859d83141d189f23f531118011045b306f220e401f1d0dbc107c002042a903789019e0d9e8a8ba98d18a415fc918da9a8d080f0347f45aab00d630020e6c607ab41a218a2233d4545032c176a502042800881d05968a3f858583373e0cae1b021989990511fd50f5880c2104885422cc4489463ce884380c1343053c291d2c15e16564c211924d387d5ebdd1a9152e5711b2a269c3812902844f26dd07461e97e89a392900098b23051abfe46500c217730e4472128245b6480c11d553dc270380cc216500695dbfed401422d908689c380d893d6452189e7f2c6544a8518e0d1c18930cd098340d680308d1cac633b4980c54cf577c50476685416a03008ceab942a1d09246d69c70452a16d300c211d320898560a00de7c2a220667c26545025019ad2c7f5e2ba1908e1115fd347131013fd63a385be386d39305379a8a8a48e08db2ccc4c940804118aa2061bfe60a70201045d1248201044a7844fd3e582a20804113ca86180450696a2080411261a15d053612482010430f2502010452aa826764d829e0804115749208041199e1b2d95029c0804117c29e0804114545229a0b60a50201042aaa902010440ae811d129a0a881c2f412402010415da80201044b7010f454900804117d440d517d61238201046e22502010462aa9199540a70201045d528020104677803cae7d829a080411fc08e00c41452802010467680eb9148aa00e2f7961a68201047d01600) (PN.w 0x7f0114124334672c04341a2a3be25aab00d630020e6c607ab41a43041474e9fc2c541551405d284016954265aca36064c0098784c4900e3e4360010215479b44045008ce48249088b58c8c9e13ad221b0f403c1ecfe00947c00aca06875301cdd887c0088233842a93161b0a91cff90a04806b001f111c1c2934532282180300f216760c5074627c8e67a58d18a415fc918da9a8d080f1b288a3fb730b6069a008caaa005968143801e367d135b04143221411ec2cc8288fea87ac4061082442a0fc5fccc1c08cc78cd312050f97124c88c008822d98379107200f8ef1517f3a2a406f0457122c1a02110f52454060a246b99512836e4c34e270427046340c235d88d387c3eac818e8e569f09300c8a78099492903aa8a0192ccabd908285a8edb23050e6a2868e420e8c16d1c4fd45c4980c0998e3344c2b1756e86380c5f901cd1c1bd5e521940182c1f13472b04586d6480c6a1920c9c0c2927718e8c0719d334b1f0eb76d69c38653d28c8472b6a44a00a327a86d38e2420a4523a0e8a02d1c95b7444964c0891a6d1c8813a505a7264e3d6d340940804118aa233059029c0804117449208041199e10981d029c0804117c2a40804117d4526820a38201046e2a80201046778136e940a68201047f024a8a8208290080410576a00804119da020af922a819c7f48e0004719069a080411f40900804117d445b55d028e080411b88a2080411261a7e86521860baf5412482010430f238201045c8eae0c9582010450aa8749e412902010415d248201044a785dbb040a88201044f2a502010462aa818bf40a70201045d5278201045151738c040a50201042aaa502010452aa90c1440a782010455d1a00)) (PN.w 0x29001830b8188840606038582790220050011041308060c070b2b02083e100234002412121e100c3704000c487c0c1414504014480c944808a0f818b8305880a0e018c02811606021f0403010a0806080504820e0e283e0e22042c380a30004be47c1c384824040c08102c100847881878882800401040205031016191e04001f061716041006060705e2103e0406300a30120e160c183f2404405c80141800341c304c105848c474612b2380c2f572280635e8d1512f8814725a025a48bd3291cbc704e062ca924e1f18cad27138205e8c0ad307a56584b264fb2a030357aa4e1406e0d258a41b91a06170351492bfc9472182929c7015e5301ae0a643a301b20a240622c852383425248d886809c6f384713f6a2460a0d249463444959305ad6938707d2749c8820a530ac13464523a0f3ca4b1f07a45272633978921d8617008292080410c3c940804118aaa05f20a70201045d520a881b48290080410576940804118aa226020a70201045d11f4002d482a20850042702130108e081411f00940804114aaa50420a782010455d248201046a784bf08298080411bc2a00804119de047620a68201047f022a804b0a802010467682908e000b121a68201047d030000809e080411454587621250201042aaa40201045f510fe4828e080411b89a21a16c2800008e2821a08021a882010430d1800)) (PN.w 0x7844043c68008014145c002b700016402610160c04042614165dc45874341080087844341c0038494828e888e09080809898284900e610d0c051117101d201a0c10080bb22832321e2c1c2814081214400da44864607c503c78101074400c4dc860f84028f028a04878883020661021f12041c000e1111150200251225409417204460c0958a25230c129c4e30292211c2022544635e540bac0523a0918229283c32544a08f4a4721ce028e3011812501f04719238f0243492c9825af4a03619852ca4454a48311ce49411c15da4900c5cb4228061e26d272390a7a890186bca49c98c7f1229248b423a392be51c977f0a38ef9c1292329124231866538bc1d8a8210d811e0305469238327c9892c51a00a58f8b414e25048d9270e0c834874602ddd4460a0fa9a472b0a2f91086845954900804117d4458620a38201046e22502010462aaa600a70201045d52782010451516130a1511f01250201042aaa48201046678034c829c0804117c0940804118aa80c029c0804117507e001c927aa027c21268201047d03350020ca48201046a783501280201046f02502010462a88b48829c08041174492080411a9e14e820a60201046f0a0a88598829008041057676186c620a482010430f30a8830940804114aaa2a9212782010455d66681f0caa007521270201045d01a00)) (PN.w 0x346a7f204c40237316590a2540038c900a84038503018b8a004839031f050108070a040c051a0c0642902890c8206900986048b078c0fe9351d1e1878153b4a0e7f315c2804828384800f0187078102902821041d181112000c00031f12049942023e02101c0e2812060e1c14dbc414007c68046814243c602c48155b40c3e0a082c04240e1616101c117e2020b1b0a08120c010504052004bc10483100c8380018702068201f1d918900c209fbad38b2dbc8e8e32e1088462890990e89b94b4484a2863aa12484151d4348e3a948aa4906fe9ed239b8fb94f2d50c25e541f05389c7b0749c981899bcc700d6a7b48e0c16faa6d1cad5e1f49c50482ba4b3156c29629254ba4c033ce1d25932ea5c8746199444965c4f452c9c63ed49c660c49a431e0492967682652ce4146b4967a5ce49460f3894503a99a32391d41d28e0b2772a4e366e229c380b4dfed2a40201045f510456940a38201046e22502010462a881af840a70201045d1248201046a784292b40a60201046f09f8002ed840a68201047d01d860431640a482010430f3068420c829e104b08148203080df9c51794c8294080410aaa9c504b20238a0a4704a0821040f0207450281025412541077816851415e448145049ed200001b7a42278201042a29c516a50b15104208494080410aba82a2efb20a402010415d9400)))))

set_option maxHeartbeats 2000000 in
private def check_chunk_22 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,1,-1,1,1,1,-1,1,1,-1,-1,1⟩]) certChunk_22 = true) :=
  ⟨by decide +kernel⟩

def certChunk_23 : PN :=
(PN.c 0x9aa955 (PN.c 0xa5a695 (PN.c 0xaaa555 (PN.w 0x3531694c7f0b1d54584e2c4e1de26aa66e350062e43a76043075846410c16d70dc8041fdb994b190af082878b8602820302020202100804c94808e4390931141459642a012b4808a8c820304010204010510027088003c34082c081808801c285836e2422200a2216023e380438140616ab20e151720041b0b0d1902201020921eae241838f300f6eca6b8707fe44454540c201c043804485080156d42d348cb41f619083048bae33f2b84355240303d3fbb4c186537d26a4115efdb23181262a76967ec7a02280013fabd6980693e4bcc6c605af7e1a58d95303cb18001e5a476964797ac24719e9aa514833355a91cac72e6a1a48d94d32934984113b19410820647b28229a759261502d2f4348290a48c869a521b68a18091ec7d3656361758cad3120204181a38c24142931293ae748e445f1be2cac581d73c5a59307a394b4a180f6ae56944c113324847182b82690443f8948d288c5f2845a52403bd7332b0655c8926144e2c2920983c6e51a5048216aff10a8987ac448e3627afc8d28f5a5f549896630716d311c85520d93038e75f731818127b4669a36399562d1ca02512a9b34a040208daaa864b4812b040208d554a04158402046caae50ea40a5020104555a40201045f51050fb40a38201046e225020ac201022855700aea0520100820aef403e12242052c10082107d354050bf20528100822aa934100822bf819cc924b040208d5f026e3c8218040210fe0a80f99176814d04020803f4d04020897e0113248147040208fc448040208a6a220f8a9281008236aa8735d209281056100811aa8a01f5cd9d2915081fa412582010422f9600) (PN.c 0x240000 (PN.w 0x416221c182416103e1c0e145178a18091f1a00140517040a0102218e5100c8c8c0a0c048788820182059688b9fd5c41416040f490d9808433c8302868b0507070f82810382065f0834144c280420480008180480f362460be88d2c464b7005a0a8e381464203c3c28404824407c1814301842400322e182c2408143e140a3c3f55a021f07031c0c0d0c1b060e0a49a228ac61ba565d9183692388ac402ceb81958683c94734c4a0bd00f68c420af8decac99deede5a5828955a134e1c09978069c97d56514d300d0591a1a5a314f230318180c22636540c31e6dad28301828ada60c0410d3b4e184b06f268e8c3a9714ce8ac2dbe49c0e97a0dcd20181188d948500c104ab4cac1e19c831a50c3bc6ebb4b2b1d308469652161680cac8509734da7241d07b034c2a12b115650300f2fd4c60184fc911951293c76929219d79a1928183733034c4b0b73525251bcb291cac333695958008d9ae34b03cea06f6944c4759a8c6020760615a5033bcd7434b2a14546d69a9479fb4acccac73234963c1643c0d726820104680fc1ae840a582010421fa807c63fb40a582010422fa70412c1010233bc0274423d500afd4824d040208fe04a040208daaad1c8a812b040208d554a04158402046caac650640a5020104555a502010465554badf40a71412c50562818080b8205143aaaaa808ff24a2a22a80904940804115549a080411903f3c121029c104b04040823f330c2f5568ec3034c0a09241008218793820960808112dc02a595240201045f510aa9941238201046e21ca8aeb0a38201045c8ec1348494082b080408a155be26083480402082bb4e082582020467700eafc46e0073a251ea0042b041a68201047e01800) (PN.w 0x1f060c130b13021a060a0a0a060510c048f8d000a028b82050081151906050d160a0e0e1f0502070438b2043e0e0638181a18360c1c141ec46c041444446c28804828308226c880c0c04898584849007808fc7591b05030d050d0320010e0a1a34620416221c182416103e1c0e148ca41c344c08040c380448082880189e400322e182c2408143e140a3db7a42c344c28180858182c2004807c8820105800d00068b020f80050ad9185630c33424e061687ef6985690ed22b1ba8e0d158689bb29188486a14504828aba2b26075a4969a56263802d281965184980615c5f2d3886b84d48c3e4fada181823a91270187b363b4e4c0c361a6988ea9b5a4c181bbf12514237ca91d188a4149c445121a460d2912900c237b7cca89872094960c0836a8d2860127d49a58daadf28a86037c2456433070a4c2909849261532f708a818900f4962d415324e161c9c115128511092920352899a6a3081e693124b98d48c061b712491808ac523130360e9286eb01a494450b7aa28180477926254a1da9289bdcce49898290d24b463e4f126a503f34e32a240505115110a1aa99a6820104680fc1c8540a582010421fa58201046af83a44829a080411fc1a01f9f920a582010420f998602bff40a482010430f250201046d5543c5f40958201046aaaaa81168829408041155494082b080408d95584bc2814a040208aab48040208bea2035f28147040208dc44a041584020450aac4c0940a402010415d9b802f9c9b5004c0f41268201047e01400))) (PN.c 0x9a9959 (PN.c 0x201 (PN.c 0xa96965 (PN.w 0x3529370807090e020a220a80051a12dc00304a7871ba10194278924192179410c13471009503a808052b22470e04a12963016885200ff0d24fc9d14f8ac3c0c6021105a02d5cb1a081b48fac84233c19402a0ed90e123352537f5e1b073e360614c2723828fe260046c04c103412ab6544f111ec84947e010068490d0d89583243088b5950340079302834aa811fd0450505c300848a99159e709a840134858c18c0060f100a824fa86251599863934d4bbbb892509824c66b4f2772625260b0b0149347180536dd63630919324c461a18fb68c463fc5feca88b883848c52125ab0d3c6c108471a58d9e4c43b4a1b115f9868c361ac4b6d3ca436a5e9a6116b5848ac6cd157f1a58b10105d34e4a155ff26942c6d5ea0d3cac22ce0d8c0b02b2cc34a0804277aa224a3075e84b4d4a92566c69c993f9e06ca015256749a8c187622c9460576549413e1d97ad34bc63b349c543bc72cc8c603337b1951484e92134a18069fc867e560bfbf2d288cc95281a78987fa288862ed7348c561aeda6d3c9861a849e3a0c47ecd1d1834dce1a68299559334f46080ceb69a92697ad2d34ae25a471b0500f8ee42814d28260a128508c282a0814880944039e03fd281008236aa8f5d0266a0035bc824a04158402046aa268201044ee883f1e40a50201045d5258201046af81a9c649d40629f10430080421fc06618a5c3d19070e343412482010430f238201045c8eca908494082b080408a155e0ba482480402082bb3a0e3b894a0402089a2a87894908a8d658a0d341008211752410082353c21bd4a053c509ca04c14258a0aca04a1024080c0c083c6f09000) (PN.w 0xd23052624bf8ba2b30f338d4589513c447b21251f80401a12431ef891f93a29f1587818c04220b400cfb0811fd0450505c300848a991581d844723828fe260046c04c1034122557a2a0f074d258039023f49600258178e0782a38628c002231511863b48d42009a42c60c6003078805445fb4e6169c56dc8ee0307e3cfec0ba456e0018253c38dd080ca13c4846d74560c90c222d6540d001e4c0a50b42210e4602317f280d7806160b11581091c381284a58c05a214803ff8992179410c13471009503a80800abf131a081b48fac84233c19402a0490687a6a50bae8dab135258698a1a3a37846c534d4b074f7f7e27260948b4510a88c529045a70c0230310d1311a76d77da6148f6373b4f488a37f269e100f55fa244a18dbf8f0636312a35d0d282056ac82b894360f7983e44a291987fb6941243d71644494657b1d5648307a6252c64604028059514b840f734a2b0a0894b2248c30e56f34c1847a5796963618a31bc446290b33696962d6eba0cc6060431179a41487d6e3b461b47a99a6942ce260d6d305be5f225a311822ccc6d13124126c40c89844d48f70d38ab7c91fd9f82ac152939281280082890540cfdd0d24a8615735a6a30f807eb23180e8f0c69a56384e32444a23093cdb2e158d85617a450fcacc90555a583405a1635e9a0804113ba277d5d0294080411754a01f23585029a504c14250a11850541029101288073c07f9d070a5b340a68201042aea78001b572da58201046af803c6a91a7500334b718630080421fc06618151e996641c08fd6a612482010430f25020ac201022855645021cd1c100822e476350520920100820aed201008229a88bfc0a4a040208daaa0abc63b09281056100811aa8741c04109b6745415ad7b6940804113455302512115042be422682010422e9000)) (PN.w 0x1fcd11894e8dd3808bc5c8cd8464b500826ebc9a70ca1e04188800f6a5ec38396e000098cdad4890d19e091b58788a11b1607a684a440106aa8e03115c05a0018858429bc08317b4baaa2e52c45c540efe34dccc091a21507111d0a0606040a080020068e7761cac1826f0e898987c0c58a4d4669fbaa69c921f00d65c4c290a35f56302c0f8fb2d3417531cd18c8c07efebb29254e53d869a92170caae44d1ef4e6a56945698b4a4d1d18e7cef1a711036f835f08c60aca811a414e8c5a134c16230bdb64e061187951449186094116544a191344d24ac1c3272289a26ba2aa4b1b0a95b8ea269586d7df0f128247f01b5589410085aa94c4a466f988169493a78832d349c902cf5948c02bf7ca10fc1417c6899203246365323050e4cbf96261139792b34d1b3dc836696521bfde7dc4722dd7cf469c4a1f9a78ca89cb49035a513d3b258b25231851f56462c301e72d28a4186529f83031609484d38a54b34e59514afcc053241810417b67e560b33feca06c63721d9284251379b4e096fb510f625017aedc534d1805713a12210c31f0c88c89815c59a50c7ace92371a01f04438d60a582010420fa68201044ee8816d99982940804117547454099bfa6741c0d47c26a41c2348d069a0804108ba96080411abe00fcc216ad400427bf610c0201087f025020ac201022855668feb6c1480402082bb5051a4dbc8122040210be3320e0cdca5b390d0217b83330c039e173300f0232eeb1124100821879201008229a88080d9ec14a04158402046aa1000)) (PN.c 0x9a9596 (PN.c 0xa6a555 (PN.c 0x5966aa (PN.w 0x15c84493e006df0b4849ca0b8c40c91bb8001bf8f010e2e302a00020509ee31d710a178061761d071530363a1d4b6d4fe20d4d0fedcc202ca182459ca38c357c4c0c093c34145419e2002c1999b28115b4998295a74023242302f7e73550f5c4b031309743b8007131650ce6fe821afa188e4074ac60e0e9f5042190180255d035f78336a0a0d0cc6ce6088c040cee6cfe4c425c1c0a1cb0f4c527a3873930bd0a4610d1523b8947e461a74d30601a0344889430b2b36bc4503f181a2f6a0361793f9a974f4899eebd1a80c05b86193154a29702ea8ba281182f1827d051600d46082be238311473b090605a2d8a672898123556704cb5308822bf115bea78184f26bf87d49263f56854a12918b4ea21513460e581a9a87e3e0e82e4c94203ff5c0bae9081843da2e605473f1aa787684504ffa4ad28256add55ee6a613082b33e9138a50de780e85430238654544818151ca1c211101b465fdd11c881ef31ad72a4148b0ad99112800b1a380c88e2c56f3ca0c18181863e9be23149f1d81730ac6d413857d89c1235b8eaa134ac9863f127c89084271eeac8c6178124e7852447e2b96cc5022066765421f80025ffbc10ac8cc5cb56d89e4618e53ebcd4908c347e07a89e5013650ee4491b9958be2626148f4fe4471409afcbae3f89c460ddf5b8dd5211c256f39788e566157e0dba5020ac20102285568ca855e40520100820aed2c10082357415eaf7cc150040208fa04d0402088a2e897fc401014b04020845f50040208a90fbea1913053c1008208fd41469ec140c14d040208ba34b040208d5f017dcc25f15a8020d58ffc0940100823f8140100823443e2421387c052410082187d281008236aa80e2040ac56a0112892348040208a6a209b037af034a04158402046aa2582010446e8087e327780a68201045d11200) (PN.w 0x7f50197f57164f661c6e26022b6292d65e7eac426c082224c90062641004341d940dfde811d010559acbfa086be8623901d2b18383a2eb95b3f456339313b60745678805fd294708472e60ccf005c5e66ce0ca49dfc7165a10d7038805d09587082f0387086fe488a5c8858a61aa5ac1065fc48902d684538486979cae9f003fa180079d3f0910011ad14a7f4826683540044f0f1707063300b680c03cca7c8aa4ce06064c451818acac2434a4b0adfc48f043cb4b788b8a31d981b081933404759015955425a004818061e33800e3216784c4a6e68b300aad89eef0b6460f0446d3c35586d393d26003bc914c2610bafe6941385c124d1c207c1999958f490289407c6ae14503e0ae07cd28f4619c494560cada4c8c1476d4ada82702269ab502af9c25250c0616a4b471815e8cf644300c0d22523512052600083a8f3472b22470669c1232f530d38983e1f89a6049064303504b22171669844200766c6058c5594944619d256d30605ad325a71189bdc934c2b1cbed258d9196a532b0633602b69410284858cac20a05a21a781c3934734728c5065281590448bb25080f6d1169c9216e4d4cac60bcd74540013ef6ed1c884fc4c9a7841158da3504d0c7b8368e4aac29a504c0b1ab369e96445e2472a2e665150c2cef6934a45d6581a71e8eed09825020ac2010228557ce1ba47040208b91d8e30a82480402082bb47040208911d863129403e71cca093c1008208fcc83821caa052410082187b403e776f2052c10082107d2c10082357c0b44ba4ea0317628218040210fe02b040208d9550af20814a040208aaa4a040208daaa50302814a04158402046aa2582010446e81bf3b40a68201045d12682010445175605b40a582010422f9200)) (PN.c 0x569959 (PN.w 0x7d01437d807680000000000015a5a965006045a4e04444b00be6c7661bf2038001030101010b0b0b6d6d43390b606fe5e06001000101010f8f80a8d4e6c011552010c7f0c161616090975f9b76aa822eaa421e427474750100369736c900810749c08a8660164504d30b9408784208fe2cfe7474700c0c141ae9e47e1d01807b017d2a242c0d0b04bde5e23fae11bfbd89bdbc3c3c14143bca9e3147e3e332f12ca4a468773ca76a70d884657622d4e291c7e91204a9a521208972654a4890de5bd5ae9182830e72c1079928896fed160aaa09f82250832b10aa95a669e301adda4779528f8d0d449e45b6b402e9d51cac10de44089c4c3444af0ef4ac89d1da4b7daa11f4339889420d296c980e920c05707f68155028f1c1e668c844b992ad3c989ae6338aa920d82438fb30d2522070e387f8a8451b05d24a18574bdb2fea98443a6649deb4a49377bb0a289e3689dafdb95528adda29a9a81ff4d9c8ac6c2fb070b92a4148eb2a9137521186aeb66c215128548afc2452b267d64f85e2583032ef3aa4d26240a58b6f9aa2c00284a343ab4ac8c3d89439894360a2c4217148419acffd3faa95830200a9cd0f792824470724be50c5430190c4f6294ac61d640d209695848433e624d7993824148284982ac9a362f1b761b54fc94a44a89920b033b73251d6694082b080408a15586033820c50520100820aed41470f569ec14d040208ba3520e0413f6fd014904020861ed4e008601abbea050e19ac7024f040208dc04b0402088dd012ac44f1014d040208ba256a04223a5df014f040208fc04d0402088a2ef992afed014b04020845f4b0402088df002bf3964350534100822f893c100823443f7d7b70ec052410082187d2c10082357c009b69f08b414f040208fe048040208a6a255b46599014a04158402046aa278201045c8fc13a987380a402010415f9800) (PN.w 0x1bf97818004000404043e3e0e7d69fd708dfdec4dede1e1e0a0a05feb408784208fe2cfe7474700c0c1c1222402041d27022a1980591413f222fc3a0300f602fa5448581a161c0ea7d01437d80768000000000009cd218a4a632dcb1918289b49be312862e435c9a102848fafb4f02294aff684265526a241820354b69e37baea10d2888826be19291186aab34e421a8bd1512910f12b24098423286563009e9be8c2b1b067e372e251362a5bfb4f220a665bde108c23a4c940082c9d3ce8947c4f3fa4a4a6dac9969845c63ff6ca490646ce1a39285ef5c3482960ce2f652305f958cc8419f7cbc995917e928032508192088694125bc634ec50231d7d7e6a094e3867cd38a5ca3ac5a091a5d909400023fffed84c48262a9aca48b4d8521a0818a970534e0916f62d4e159302f3a62713c993823f1a820ad56a93c617b7cd9a50d826525a70580071aa5da11584becab502709a84c6844e4aa9a2a18147ec769e83d189a6494082b080408a15597072f30520100820aed5340c59b2054010082268f01460efaf4c1500402081a3520e0285bfb05241008218792c10082357c0231022c14f040208fe0bea00588c9b053c1008237013c100822e47e735fa0520100820afd3c100823443e1bced8c14904020861f4b0402088df0073fd230534100822f8920100822fa8873d0a051c1008237112410082233c36c71a054010082278d5a8011326ac14f040208fc048040208a6a20619a2305281056100811aa89a080411145d09ff8360a582010422f9c00))) (PN.c 0x6956a5 (PN.c 0xa6a955 (PN.w 0x14548596dfd7401a16118c80c15cb417b5c001af00198e8f118c07f9771b407f08710048240262340b82fe0e12fe2a6200b0605ca4b417241dcd8c29b52c01e12a0201a8184820194893f9d97ae172c1b0b26002006c19cc70007890b0d47c4308280208009243f8d8206089a0461028007087b083f2a20242d2f21121e7aa2064604fe50448080b41cc4146d818430b006008c94fc08202d2414dfa54a0343bc12504c8d9d1158305b9cbb4b1b088dab6564d0bc3a4a1d0e7ed2715dd05e939332b4a61321aae9409066a649852b3d124d1bf13b115899e8c88a414127309a60dfb37686c60da574944f8af5a462b131c523128f3f2928881250ada50c0332a932b2204529d6983077b624c22c78d9268284030c32a050447b669c8c425ca500f041c9230d0235a9301814bf1da514a0b4c9180878cb452305886a2a2a1712960c1464a0d307042764a08c2fa524a46517f915128f03e918a4117f49c0a30a5c0cd0aca04a62185194e4aeb89d158c85f16934944e9c456300f1caad18343d4c4c59540400534100822e895a80aa85201008229a880ea8a09281056100811aa89a080411145d0a8892807c43484960804108be94082b080408a1558905091c100822e477aaa42480402082bb4a040208caaa91110540f090282b28140407c20303018a0eaa9d4007c27d400cb0d258201046af804c3247e001e6220c0201087f02000016482a008041043ea01fe002540804203fe94080411b5553b020958201046aaa18630eca7820104458704ed14941c08221a482010430f1400) (PN.w 0x682f6b80035e00331d1e2318168e1389e31aba6c0349e3d0e093906d921203a310a5a7f0f3339301de9c27436ba94167c2a6edc827b00086ba0773630a6d4b00784a80806a050a522118ca40c8bbf8a01a80b86ff4146102f28732f800d722b0a24eea2a8b85654fece6c9e30903c3a9f843cf5440c8c09fca0890101683388403000e04f200525c5460626249dea5152165b7f5d0068584632030943102bc0084bf89aa9818170d949974c9a82c6528fc51fc640438386c4d874cc9aa86c562efe1c205a606a0ed7a1c9430104e70fc4b18777627694121c180b14461f08b69e6560d68b40ad38953981b994920fee6f3241b19e4523128ba3d3b4e051e912712238c16e77534a220575ce7a1593527a2db28253dfa5d65636ba8a54d289e8798f9a60dfc9db434b06115de1821502f53ff43291808eca36947c12c924d18a43e8101951390bd0db3f2b0a88a4698122b9a38d308813d946085650dd5524e2b5e4c4169a04c0b0e0d309a3e77c5a811464a3eb5006d178d2723593d11b4e186ba76b694536da324d406c11302d88563011f9338c4128049cd26828f7a27d90f890110b4960b342600d346e3c94a1a320adf808a894770ec9a58d839a7b131392b4cb0bd9591041c672714063ecb681a80b6a500a346027f3c2b68c56560458d9a5020ac20102285564bfec8c1480402082bb4d0402088a2e863d76b052c10082117d2c1008223740b89920534100822e894839cfa5a4f0402088b0e0d495ab09241008218795a8018bb8ed2c10082357c0422b14c250040208fe0490402088cf08248ed3053c10082278d2410082353c1cb9da56a010e6c8250040208de048040208a6a206c076b56a018ae4824a04158402046aa240201045f5120f0140a38201046e21200)) (PN.w 0x14744c084820000c1c1040804b4828f84830d0800000a80060b05e1081c01041f0718041406090d08622e0c003e1222141c30101c242b64147c3410602828043418306012c848a838290060e068783840e0969141f191e020a160707060c0e0842340e26400830042e1a060a0456e46c14207c083404603830402033085068088090a0f848b83808002c905030f031b0f2018161e0e08ac07018a8c0510000b8881848609411882300965180820bb4540a214e22b1b1a951258d8b6b493018338e49479c04d1b06af9261109f5693815dae14942c904a2905251268b0510e88861cc09583116ba931042f4a58b03ef29386017a344a0a217fa4e460643527158f1c29306c465f49a0ac62da4a06268852504d45ce928ac2b3e48c4ac585288877974948c0dd8a4c437c2683022ac9392894d14943041ae22b1836ee515947f612b261456925831dfd6931157030300b42a4c26072792712829d08ac88b6f645a55802b25046592c670004014fd8272e1341b0a63e12ee091f02b07b248601f240c380a0643f60900804114d443be20a5020ac201023551083948430c1bd1092410082187928105610081142ab7e728e080411723b187212402010415de807c1b4829608041083e841c1192800005832618127286187c089e080410c38960804111be051820a68201045f12807c4aca68201044517504084960804108be8d40557296080411abe0372210c0201087f01200))))) (PN.c 0xaa9595 (PN.c 0x9a9995 (PN.w 0xfc6c00ec3ccca401e0a200101d87afe854d6884a60bf006288ba086549cf68c784145602d5024c9fc69bcd8c483fd842fbf8e0d230884808290395c8fe032d800f2a6b172f063e5a0333e09bcb63c505242fe24e284dc3a5802cda508dbc50458094a981fd60f0507c2c146d8735b4bf1d142f3088818dc014184cb0f33060c3e3d20095f8013012b4b7561cf2a852ac8f00f2bce29c185d1616c1ccdfdf0788861a478c849587206ad808929c00b181313b0a32b9723f63e3272f597848083a7f0a4a16440515e6ee14b70d923f8a98832e27040f833d4dfb0b4f1140cc429fcc891c8e02c68832d8f4c2897778ffe26239a5677f4152b267fd3d3cc5a523141fed4bc4b00929164a37a544c0a870926d4a4201d67a5f92a681be7ae97b0a48c31dedb1856317944c278d520acb0f335b6ea5a44f86aa23354d475585430f3a9a90f3829580d530f474f3839892925749f87bf51c00505f7a726918c0b932cbab54b2008f431534a9430ff2d13ee95302277b2748baa58c19581a1d0547281e3baf811a8e30a62513053524a85c0fbcb66958fcfa4187b4548261e2ce8b62a92303d027a1094600975d08f672a5857bc8b742bd2b284207df885a44067a3eb821f529251ccb4168540072687f3bb4ac0013d43381e8c98925f16516a547c2063bf3b09ea395cf2dc95cbd4b1f23d3b5d30a9890b6f46c18d52ca11b9ce15daa4a3c6d6aa7675492b1838e3552a5642570b82af5534ac99c97a57aa5002b16668abd47222ea436f3ca46060d472a31f5825020104455541ba4e5722829a080410aae56080411b2aa0584ab8b5a0a5020104555258201046507c7de05c080a482010430fa5020ac2010228557929310cc0520100820aed2410082333c144e80a244d040208b5d035b61655024b040208be04d5041bc714313a8055c9ed1c092c100823f81281008236aab671878d404ac100823555201008229a88aa2ee42405281056100811aa899c013dbd7422b5005744afd8900804117d4406cf265c3a1a38201046e22502010445154f83cc9580a682010422ba4869ae34c3680a482010430f1600) (PN.w 0xdcf92d108460c4505e00443025c8f0828ac05aa04993f8d379b1061296e1b247f1531065c4e081f942252a41a2efe369ab49078240ed2c57d0408ad00fc107d095200593a09393808117c00da88707a915821135802130771f33025664061f85d21cd6d2fc7450bcc222063700cc041d65cd0a01403c65e5280138348873caa14ab23c03caf38a7062de92d3c4503310a7f322472380b2a420224a7002c604c4ec28cae5cd8041ccdfdf0788861a478c849589062d426482e0e62082f00226ac7849cbd65e12020e9fc29285910b589f8d801d879994803c1440027df120982fb8a1a4c1f29569261989992918063268684300ac51cad90ed7d9593209151b49180f237864c341ecfa2b281beff569690384e5cd1ca02163fda58c07014234c4918f0cb654003cb388d1c886c7e45a60186590634b0ab89c496544cf49624d27043573698904003e6d34601c7411a604231ff83180228db21696504c5ca4d209861d53da3133a816928624f69a1a38c11654532b1f34a24269056705efccac023bab6da4a39217c7b23180a61e46929041a6ceca0999b874440632c5fad240c19d1f1958c19ec1634c3d105a926238850ccb529208041129e104ea5029a084c04238203044f2a58201046507c56f040a482010430fa482010466781606040a58201045f026a8196ce48aa0203790494080411554900804117d449379126821301092080c112dc01cc1d2270010af4cd4064022238201046e22402010453510aa5740a5020ac201023551281008236aaa080ba2c12b040208d55500f895104a010084157d1c100822e47652fda4a041584020450aacd39f412402010415da682130108e080c11261a093d52486895b44a21a12d550692080410c3c8aa0048a9029a080411f508aa02eb3d26a80496641258201047f022680407740a68201045d41a00)) (PN.c 0xa6a955 (PN.c 0x9a9955 (PN.c 0xaa9955 (PN.w 0x35264125453c7f74144e2e1e80e2285680fe740e32700a767c2e768544a8e0758c54020000281439b44afa00699bf9d9eac3c2c2d016ba95a2d2f702c18706121437f622a424a125caa3e083300122e2054a2042c2cc9ac541c4e00009c6870ef09e84a78984253f8409302e04269906453d123280273a6f012f681b923892523250581c201c661700814435644c58f9b048b9fc7cf5d8e3887a10638af9ca5c02f0c240dd501189c988b1ed0d180c83cbcda71502f81b34d181936746563eb1c6b4cac61880ac9a58502bd16c113470202eeda71424d4293520afacc195931bfca634d2a1035d1101ae9f492d20d870f195900e56ee34c180ad50568c5221c1a4a18a3c11d690566ebe96d14ac1b1c456501eb932cacace05ed1a615898c16b4b1c07f7156500a1379e8d292078c079a49fb0512e2b7ac27c304ac4ac2892a96992818367c432a2506050269a2a165986d1d184c6e29a79c8819492018b6fc1194928c3808ac1d482aeda6c80f82f30814d04020821f282a875f6ac03e191424c040208982b82c6c834f04020805f4a041584020450aacf2ca38201045c8ec2b2e412402010415d9d1503d1040a702010422fb1070fbc9c869e0e6412482010430f270201045ae80c2a140a58201045f023820104488ecb39e40a682010411fa2a81238349e0804116fa00f19d26820104677814c5441a58201047f0240201045f512488749a0804112dc01b7ed048e080411b8894080411b555e28bd0256080411aaa9aa054a71248a8a0a841250201045551600) (PN.w 0xd5913163e6c122e7f1f3d760773d0a15a03f9d038c9c029d9f0b85a3a944a8e0758c5402000028143835614be801a66fe767ab0f0b0b40434fd23b074d1308427f0810645e01090590e24948c94160708071985c005864968b4bdc0b061c184850dfd881efe4161664d62a0e2700004e3438a0849424b9547c106600245c40a8572141e8418e2be729700bc309036369920c1011171f3b0c1f80072a10ba023cbe1a2294b42864c28673012e8438bcc1fc983c2cf878fcf84813364352c70ca4301a58c0f35a132b2882d23e69c9609f0406c4b0a33d7ec92250c0cff33e508860c68849c500887220c4d0319065b6500c66872ac6060106099a6a4026a5cab0a89522d529958f867cc3e30880ce3e2eda30c03769fb4c2b5c42c56564c120888dc2b2b0b9bbd1225a40499ed6d0ac1c336bf0989c9811ea012c4746b1bad569491595da8cac8011df974890561213f55c4d18c9b19f656141bdff22c4e2a4cbf37698309d0bfed2d18ab724da68ab0e1c1b4a0a0705d9aa268e238885b2b180dccd032272683ac1ef9120181255e9e89a545a6aaeca060ccd4059402c5afeeb460306e484ca294f040208c82fed230814d04020825f4a041584020450aac707e48e080411723bcf1fd04900804105768e080411223be6bd1029a08041047e7aa006520969a0804119de00b46cd61258201047f01d1501c2249e080411a05f0ff3d049c0804108be9c0804116ba005e22a6aaa01eb3504960804117c09a0804112dc00459866900804117d4415c41361238201046e26407f90c140a682010410fa48a812f9c5a6a8039024d84940804115549c080411aba08e88122a8021fe3d849e080411f4094080411b55525950160958201046aaa58201046507a65584721a123252612482010430f1800)) (PN.c 0x999995 (PN.c 0xa9595a (PN.w 0x685b0f0b803e7721392b39010451d03893fb002b71a8c97a415ac326c28283dae00a03d30fd64611d181df3468e216da90fe90784808785409bc2054913801c4077497519360c042cd0a82c02488822c8b0215951787a3a8fd0c0df47da54dc200e95168490f500ce1afefc682040723c083520c589dc0926015d9004a46c1038559342494544c7e19a415b268cdb4a2b6c90576563160d80ed287c2c4984a856280a9ed2ac503ad2d7115852c2509630e09090564420abaeaf4ca014193488e89a39497a1ecaca1fd1461a412b7293cb50275dabd76563fc15fe8d38615a09a1a513eeb7f532605049e46e6250c252e6534626341b3269638c3cf2cc80183f5da808900c16d63f3c504fcf594964a3e0a6a6ec7019532755a3a3322c4134b1f1571586504ead75aed409846fedda800826276070946062b1bda703030052970ac545fea0da68a82b64fb4a4611ce3269e0c55af22d402821f90e58480d4db792d40618d5d11a30fb99bc432525207aec6a08c1a7592c6060247ca98f828407d3b4e1f0640165e250e628e113502828ffd569e9678a530d9268201046778035d12d8296080411fc09c080411945ff7c710292080410cbea9c0a8af5028e080411b8a9a0804112dc061f31028e080411b889e0804111aa809031668aa00613686125020104555268201044b7803d5021828e080411bc8921a087d3f6961805b019612482010430f25020104455549a87a9829e080410aae96080411941f05d64d60a482010430fa70201046117c1141e1829e080410abec2a25412921a25f51238201045c8ec3687e586900804105778aa01778f560a70201045d01800) (PN.w 0xd8bc5809090e0114cccc843091e24c4ee049300aec8025236081c21f9a14037d80266a20335f265756e9ad94036079eae8f03120b24aa9d0c2cc87835fd107188407ccd107d3815d6a1840c2bc00c1f0625a489239265232930e601c531952010599c6987861c40e24fec00adc6a325e9056b0b726262610427802170232b2f000fd5ab926359426b93faa059194900ca1eb8838118d988a0014cd74a104e8c9e34006808740f00824a760a5e3a748220a0f6b80280f4c3f5918474649cc921400f86aa8a130ea9309b9d133b69fc10a540a5ad005d28c870f08f9d40a0afe900e005402027c2abc5192203607f5e270a352336481e23432e111471505cb1e656061d55b4145018161f8b86158a2db22543128e0d69f79a70faa32825d128603e04d268a0067a7557d447460eeea5e21494039a081311c6037515788500d7872368428031a18bfd2140fbfb5c3b2b2837c2af2e270e0dcc59351180c122d86289a2a3aedf9944d052b32e5322412aaec2034c0512d439ee158505c6901db547280d15d4fe270a06db84b502a10c357ae108287f11ab113815d912b990032d9ff55b0a496a642fd940290d2ead111c9470fe8da41583713dd71287e2a955f28900dcf2833544b18246e731e108c02d840f3128154b51f5b89438503125442b1f479814fa158a90f5337b128ac68be3248a00c0bcebf3c25182e85d869a387545beac4e380460c4ce15142997cb350470ab6b076158c31c8b0651826820104677833281598296080411fc0721acfb86160a482010430f25020104455541c346af80a78201042aba782010446aa1492dc982940804115549a0804112de094878360a38201046f2238201045c8ed37dc41a0869c9999d84900804105769208041199e121085a60a58201045f0a6a82f4c221829c080411f40900804117d4410d84b60a38201046e21200)) (PN.w 0x1e080214263e3012082006082065a80052f41000c004a6b3e502910920e1c3c2e262a1a0c3000243e26b1a0a001f1a08050a10121501069db2041a203e083602301c06280e446e201031617031f0c10120b0e071e24107800503868f86018e008b008425e85cbdfd50a420c0a048905910e98849001840e850a8188060003a779611c5409594b4a460501801720622924e8e5f04943e8e1938d3c710e9a45a7237088a8a0a028f64900cdaed82d18dc4b2c4704445c5387ccc70e592903786e91ce9239849e1c092646d3c60d8a0099c121ba58918a42be644c380c21f6d2460204bc99413867d86b461ad13b91202825b7b34a1880c21230e33948894601a0f39958a1b7ab732b1f2eb94364a2a1c6796c545418713d95941a0545b4f1f29ded669c3024bffcd3ca06720cd958a9352fc3483a2b7cd110c2e4e093870b304a1910e038b1b328150c7ac663a38f2912251f04ba7c6904a2b3238cac6110431992928b4d287872960749e4e582e7ccac28148137088e8c1971bcce8ac2e584bd3ca09a28481415940a0603e1018080e509d5105650814a040208aaa4d04020896e00ed388147040208dc447040208911d84cf2814d04020823f4a041584020450aac2a754a21a1af1904900804105769208041129e1577fd029e504d1415940a8204a1022080f88073c4f2a68201044b78172a140a38201046f226a80f1ea40a7820104754250201044d5560df340a7941345090282b28140c07c2030101ca0aba96080411941f4c32d0292080410c3ec2280dbc5029e0804115509aa01df410294080411d54aaa0202b52682010467680edcf41270201047d028868513049e504d1415940a8204a1022080f88073c498693ef8412482010430f270201046117d11da40940201082afe2a82234240a70201045d01e00))) (PN.w 0x6200704030b07150a0a05192219908870f8d088506858410010504dfe898bc9e0145553028c86c64d8504898300048989800110060b020ef1e84c681c4054407c042050183c24064323812283a283e240230020e11d62130d160114181f0f0320201b3f22fe52a202120c361e7ce0e4b4b104547c308c0200c530052d88349a0860684870e05050f8781838314c0e82c0c081424507c800410201045ff500023a007e1a1a3490b64e7c0f8410242c303814707c180c145b9a0888703068f8e850b0e0406010261c935a088880dd5219c5e009db437889010e09880784008288810f8b9d0864e1105594550cea006450cc924b387b195a5a186954031393e4e0915958ce99d32a250568526920c24de9cd312c4a30fda6a482e8fbb4b23115bc8698560bbf36c940c15a5b59513390768a89cd9874982720f2a4b204cbc5261387e306b4a009598d23a305a232346290d110b69430c4a0a0d349756774980cb6035cd348c6d116da395b8f74534d2606e5e56944d514424d026f48a56564c364e7ad289c11a2b5a4a48740a7b4a4937ee4f6984c0f11bed1c601773c5a310a29f88ac9caa4ca5959419a65334d0026e6eb6984b1fd5a4b01671e4065614874396d2ca07e14d1958f91516034d4b6a803f69a8e0e09a460331a8576983ca393a2925a45a12695980eedb4b002dfc99656307477b0d7a50201046d556481640958201046aa9ea806d5948d40177e50496080411fc094082b080408a15598b3681480402082bb48040208a6a20ae4a814a04158402046aa26a82483b456080411b2aac5b2125020104555240201045f5132db740a38201046e21d86127784621a4bce926820104688785baf41a482010430f2482010466782642c40a58201045f0248201046a784794040a68201046f09200))))

set_option maxHeartbeats 2000000 in
private def check_chunk_23 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩]) certChunk_23 = true) :=
  ⟨by decide +kernel⟩

def certChunk_24 : PN :=
(PN.c 0x9a9959 (PN.w 0xb9e0f035fcbc0cc0509cc5256f8848a02800782800985100083848048c815a861a176018ca58c249c4bc83808490040b8204870d04020741c81c3c0c4c003414008008783134124003c0c102a3e0e043c0c141e0da7a04150805041712092019140e0549d078081848f80898c0d070a0415c868180c7c3800040c0818100058233443e0014160c201c2604243a0012d8a13080305110207010a2008010552d098401808181008281900101842ce82808805c6000287c0034087c470c478320c401a5c86507efea41855c48819558085fca069000121101e0838404818301000e821001038b7a880064344048107040543c3c8011ab4451ca0f49b4562e10dcced2c2146385d940f043806347083ef79d69690da0d32d18a45093d9a62585bd2e34c1e0ad7786945615bae8d1caf601b999593964e04325080834936504a9c69a47460463b868c4634bbaed309443e6bda595824ea56712820858f45958d8be71fb46240eb49149404583eb4b2914d61a65634604daad2860220c9d9291bc8de92d1c953b9da494114728a42129afd5a09583e2688c79da10492312b1f249485bc4a76725659c22231c052e876563136535cd28301e6e8da6158ee860b47181eb24a69210ddfdf8d2ca033fbc99594106b4e34a4716a75c6945423ddb4d291bdb96452301e3f0ed252448618da39189af753491a0cff396964025b598d91d150923e484541c1310498080410aba900804117d440465ed6a9c019471048e080411b8884542105d02980804108ba70552b4215807c1240bd84960804100be59c0e17249a067ef104920804113c2702b287c91c28d6399412402010415d8c00) (PN.w 0xe6cc64c5e6400fe24780a640881200227f12292e7917086c221a0a1350f83b5b808068b3faa3b0b1979894a261409201c304d117f2d1705d9539a9303f9aa000b01b970a94f3a1635a2c5d7f2c32275c642313044ed24b9992f8931921a2509c027092628a9ad5600115cac38a03950e01f9246eae0cba1ca202010030fc74540da52400555053851272e7f1c43b772d6205cfe0a00320a48d09c1e3a4723d1f4315090f3f220c80403a0535d100194028b8c88c001ba82058b8d084964960130dcf00d641035203227456988e0e6e7818feb0c826180b77a1e96943ad850cac40206a2528563665fe22d1c03e82071a595871ab8450aca0dc9b41a501849333d30a4a1b7f2058f0c022c1f32b1743efb16564e0f6587144b2004cbb8ca2514053c75349323b229261efc0f292400c77e9da3918fb7ffb4a2bb3f55a6483034ec0ed1cac704a9b587a3c09a124b321c13525a40ada423908461260ac1918e1d4437b211a3162a3652100cd8c2242a0026e5af64030834904d2460165d9cf89490b25560d24a03580d595818a2284b90ac601c6a20688e300bab2adc49481323af0624958319d0590a084aa84518e00027e5df512ca2f1ec3da50b8a9ae2b4c4807450a65246806ed2d2c005682d768503ca71d40c9c6c361641a491d8e853b291804cc491e250c7a72d4b47286488a7698017b02f0d9a60201044517445509d82960804108be99a006ae3260a48201044f0a6702f92048d4048041240201045f510db7845a27013ab742238201046e22428f04ed480a3088613612402010415da582010446e804217098298080411745601f28516d60a582010402f8c00))

set_option maxHeartbeats 2000000 in
private def check_chunk_24 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,-1,-1⟩]) certChunk_24 = true) :=
  ⟨by decide +kernel⟩

def certChunk_25 : PN :=
(PN.c 0xa95655 (PN.c 0xa95695 (PN.c 0x999999 (PN.c 0x559a9a (PN.c 0x56a95a (PN.c 0x9a9659 (PN.c 0x99999a (PN.w 0x1c0e0e2a203e280c280200402474645c1000042848403068805a483848a0d820e82070a01900089a906041c1f0405090c070f0c0506920c04203e061c26200e1608100b247c041c20304014086c300042e03e32120c380e341a0208342409c47c543404100420401020707350023e060e280430020e32184042e4547c74604008782c08082082d0361a0a02102800102a06004023c40080600c0c044c0054183c77803e0e3e1c023c221c1a34004012a40000241c3c805c582c0024601088607058d030b03868e820f8387311f12000713081d18001c0a000652240a2c2e083e1400341630220aa42c0c2c140c804c303c1814681ec8300018a0a04070f89818a8282f10d021f140d1e1308011c0d1206f2020a0a0e161e001c40143401c82a9a0c572ca490338dc5268603abe934a9088a9a6850c4928a84c5f44438ed44a07418a949a3be5a53472924a49406cca8a8a3bf4949448e153083a795299b3012460322048e2c22812531b80828e8c247a2514714e512923112068ac0c3ee449a923058a2e92080411b61e28520a902010470f33400500aa14128504810230807040514789a3800d70a60201046ae807088496080411f40900804119d4438d20a88201047a2258201046817d59082980804108bea4080411b1e313020a48201044f1a90201044878cb88a0514394849e0804103ce754405320a80201042aeb3400500aa2814c5094284714120c08c4030a345580004834d00a4152040208d8f0a4b90d241008227854ca0a4384a1423940a4904a28240c119007440301029e125502433f0000df384549806a8080410aa870551d5274541d821280201042aab005c100aa1e14c5094282508120808c2038101c5186e70a32a52a208041190bb1a5212402010415d9c00) (PN.ec 3 (PN.c 0x6666a5 (PN.w 0x4fe3e00843e7032340a50b810e3245552f210c1e0a1e08063a8033671169e13a12228020bbf8c1c95884a09fc389c50247c782c0869d05b76ca1bf978ea607050a06201c380580e9fdacb42cf804f810002969f02650412fe2e229c28a01a0c3e18c017202801b212a456d51553118442a61b2305a042004fe4a2ae8e8904a0a4ca031b4003523f80272765081b0b7e115acaec03425b83488892f1303a9c89d100504cd79fd7065388c0433aa4fe24e6b0008c46003ae8504012b727f193552701b72434112520505b610008011cac823fa62c3208050460a8381d61d59cf49d6a003ca0281fb247e3e78ae182c42d8fe3ae6a427a5fc7d24d13919181dac0c791bd84924d1c6a38fc6928f65b528d2511faf149a3086c5fcd3475b78eb9a48b0b4332b47161453b06aa8e69f2a4d1d1818abab488c380b7314d55247b0879a90d92bf6434d04858d32630080b6ecf044d441a09529226c3d4958723d024443846914ad1c955edb7192818d26e33552a31644f656062ca5b974514705daaef614940b09763472b5adbbf6aa07a53a0ed24223c1e81a48c68903db4d1b1ec1a76923428019ec706cb4aba9a92304f656e91351d83b639a9940f0271b532a24887a6a6103aa0113c4d4904f5a0fe248c824df13550ca0b712a94089bf1b471b87eea16aa38ab9530ca42345fa49a9a1ff0bccaca013b554f8aa082092e9b45cae000b3a11698080411aba00d54f961258201047d02a020104415506286c182a0080410aaa900804119d440e5c3260a88201047a22851543014a408041121e31853b661278201040f3a802010442aa87a5940aa020104555a58201046817c31f6b182980804108be92080411b61e77c4d02a4080411c3c90a3c206128820104642ec4dfd218490080410576a4080411b1e1047b2460a48201044f0ab820104415701fa21582a0080410aba9e0804112e180db0bb60a902010470e1600) (PN.w 0x4c3c5cc2fe4cb6b89016263045e4004008e56411fd3161904029ce0a2aa9790860f050f04031d4003c3097d35fd2028383864896191817b88b3fa6a12c038b199128031d0761210c1b125052140d7f0f2f0c374212fe2e229c28a01a0c3e18c01d8449dc7c2c1410f024f8f46a002f0a1bf978ea607050a06201c3809f97f127358004623001d7428201282fe3e92689c8c8c0ed6063c8c3064381d61d59cf49d6a003ca028158969e13a12228020bbf8c1c95a22914560c027f064d2c3e1211292cf24e88028266bcfeb8329c46026c45fc64d549c06dc90d04494814a60bfb596859f009f0200052d3e216102274e2f187f3401460b422520a20a522ea41cfea89ea814b832286449fcf448281c8055684899986dcbf8d0689848302110b8a260c2b397f3245223532111415204228098258740c3e1c4aa540b6d4cd34742dd741a92326320cb47160f5a506aa5613fb06c940c225019aa821d9be9316037d7212881b458c9351e94364a689e04554703b4419a68e05a6beb51473ab82e656070c2190c705811a9f995940fcdcdb47461a85c06a6559f6aa180424f68d64439c6352490816174268e5652a364d3524902ae1a9844c3dc8b550305127e6aa920e955cd24605b3711a301831c7833c96080411a05f69cad02980804108be98080411aba03b89927801728b41258201047d0240201046751198fe40a88201047a22802010442aa837d140aa020104555aa0201044d550f34aa841245052101d080c0405145947015834845441c21ab8201042ae278201044b8615afb40a902010470e290201044878e1f8440a78201040f3ab8201044aa8d94082aa1052141484094203010145154ea80804110554a730502a0080410aaa92080411b61e0974d02a4080411c3c90a31034528820104642ed73aa480a3229d50690080410576a4080411b1e13229102920804113c2ae0804116aa313120aa841245052101d080c0405145719a00)) (PN.c 0x6666a5 (PN.c 0x56a56a (PN.w 0x406c88feaa88c68c2e2e28143b182291557803a1d3237033c060d7bad90f86bfb824331016bd83159e50436844f14c30d581fc508d705869922b42e6c8a0842bcfe3c56d4141d69e7a3f6513093c002c0a1d1b2880040d8d6fe5e322e5a3e1ca05c10e4d522092801f640946394c53276d2d33e43d917a3918890160e0916958b40338b283dfc2005608da86c3d5c11c8785e4009648762e7628083c6700b0a13427f0e5b34131a234424700818116e50f8eabc0261c921f84310c108a0c685450e9fd9c7da53150aa0059810d48276263232461448480900b5c4f1a0d630d2b141103031105807aea33d171d0f2eab9d3f9305110e048a6ec9fc206c206c104950e8684c7954c05005a4828806a84e62a8e0e3e4d64a1b7d4d80743778631709124e41dd50e0a393fa78c82a0202889039c7ea96861489cc5fc4c9d905189ad3c454594ca02f75cdf856302d7b2afc49180b8fac5e26a38c2988990aca06da2e908382c70edd0c9060d43691a68e0a3161fb1554cac5ca1a9a2053e0031c1b0c942b630084edcb8ca08428a0e9a3a3289625190ac6835131bd89a060bcf625c5655224b499a292315f694591347427bce3888e2c294b95ac562a1661494229845b2589d507019c9beed8d0b7303694ca8220faa88a69a0ff02444221c04212b0e230e06f54a71128a9d18fdda4a386af175d1451c530a23689a5468f62ecac0dea1057089a0d3cad5524471be2c7b369a922fa095dc554a1c84bc52239f920da93278201044b862410f3582a4080411c38ac080411055c6cc4cf60a80201042aeaa02010441552b499c982a0080410aaaa00804110aaa687fb860aa020104555a402010467511f65b1982a2080411e889e0804115e180ad60f60ab82010471c290201046c784cb3c21986866d9bfd9a6801db7bd86920804113c292080411b61e0c1b6f60a902010470f2428c394bc99c28c572b6da8820104642ed1318b58690080410576ae08041151c70785a56a408041121e36bd09d61278201040f3ab801364ed1a60201046ae82009af18496080411f4096080411a05fcf115360a602010422f9800) (PN.w 0x5450e9fd9c7da53150aa005815cd4522aaf00743a646e06780c1a230221f0d7f704866202d7b062b3c13191029a1c801a9e3f8b03b3110202e0c8012c90ec5cec501078ce01601a5649c0ca45a3efe2a46b43cc4ba08c2a2f472311202c1c122d2b16800df1924a38c8f84121017099394403cf11b7d4d80743778631709124eccd2fe5e322e5a3e1ca05c10e4d410f721c14727f4f1905404051120705ce1089e29861ab03f8a11ae0b0d03cc482564447c28541c1c341e01d92f4901b223faaa231a30b8b8a056f71413b131919230a242404805a23bdd1fb289849e0016050e8d94400c5d483dfc2005608da86c3d5c11c8190f45c743cbaae74fe4c144438120939a802d2414403542731547071f0ae0106b186958a0881818882c03d08cc69fc396cd04c688d1091c020613a8bf840d840d82092a1d0d098f03fbe85cd914108579fc78ada828383c5f5003ec8128c7298a64eda5a6629ffa5a185227317f13276414626b3ed2654ca8ca5c4da68307e33317148a855b7b1a5150973b6b53285582fb68e3615c454d1cac1a3b4dab2afcc7903461c58cb54644382c8958d251dd64019959451a93cb534d31d5176aa954a1818d351ec9b489a9230224b2e914470afe28da3a30419e9d30ac0c3106cd7856349c75e6c70582778e9a68e3c087032b18a030046ac5512db96d352625efbda68e9bc99932b2a08284f6a6102658d3e45553175dc868e2d0f9d8ad2460fc5639a8a3b59d95340ae0007f313698080411aba00d60e461258201047d0248201046d8798bde40a902010470f2a0201044155045b65982a0080410aaaac080411055c0b70dc60a80201042aea0516140fc00059f54800707f9906ae08041038e9e0804112e180e9f4c60a902010470e290201044878c29ea21829e0804103cea00804110aaa0a0f0a60aa020104555a58201046817c4fe96582980804108be900804119d440c3f3160a88201047a21a681d9f04a4080411b1e106b190661a10d197f61a48201044f09c28eb63d4a208041190bb08986a612402010415d9800)) (PN.w 0x622d36305a7f78572623176d49e2da0ab612ae70de7828d900e0f645dd80041c3cfe01442c991d0b8016921c00b4fe803e185cc83fa87f330f23060f144604145056140256b01616a25cfe5428c40a3b2be4fc2d8dc950d94845fc052460208e720c1658f6441c649d001a6064647c104c7d5c0c3958ba00105749813870a4010a91aab9090928fc17f3d5128100626240d2a3e622bb20c5c0e0a6e446c1ad267001224444059d1fd3964dc50bcf9199c3a092843ec01c260514be9b1d8a25c9245b0e0a806178312127260930f2928e323e1048405c264e5100db242440400d45046c3200a1086d18cad9f10919cae3fa217a90816621cc01ae003c28a82010e83c7182099a8909194110f0e17919b400b6956010306682c023b7f11431d19128644feec00d41e0aa6749a45094595008494ed69fd30bd5040b8340a2bb8a93900e970e0e03b5407851309234fb20a530862dcb26382c802a2472b16ef6668e2c2e2004cb49476cab193b1149181575ce67656966558b2508a68337ef4932b035d02406ac6608e7a534d0b7bef6503c2d03a53280b139158d04b61bb47461f0fd668c3817c0c4d351c1c3dc594128265c835246342c1f6aa9429b2d6d58e69c4a3989f0951471a9e55692840e45247382ef2a654bd092221c40a3926a48a98c734d1c123b8a65650c16ea42900804119d446ea7502a2080411e8892080411b61e25d6902a4080411c3cc61821220a902010471e2a0201044d55035c640ab0201042ae2402010443510119c40ab021281092080c11a8aa4080411b1e1381e514685863d41248201044f0a58201046817e620a40a602010422fa60201046ae8137d449e0047e1d0496080411f40900804117d44cb520a38201046e2338009f4a78201044b86110b4412902010470e2a02010441551ae5540a80201042aaab0201044ea8c318a802010442aa93c48412a020104555a90201044878d031e40a78201040f3a028c785240a402010415d9c00)))) (PN.ec 3 (PN.c 0x99999a (PN.w 0x5acae8b9e9200b0400d113c0309613e230c2f0641002f803a096c3698309a0dba2b8b8040022203a9390755065745052800807a0cb4049da6801595061c400700b34404459fda0bd5858a40cf8e5183a8a41abc22b13f94059ab09e2dac11d95fc2090c88c1c7d61d1f01fcb7c00a8539ba3099002d1e9005497f3d43330640572e175a747e0c1226de6a3a68a83648001621001b849475f1fcd8dd5d20000d50bda0aa685a008b00b670008c5a900b84a4adfcb08c20400c015909405388e4d0607797966c521d4550a45cd548e4644a4a4d050a2b9b6a80b26b925352bdc25207b8fd2270319a4523a308a9c92463cd3a49a9251b72524609b6586500dc0a3253050409ec6a6930cce2544126a29a98320aa292813491238d835200352030fd3906a8060d03d4d252155bf4a6980c90a6d401811fd59a9210b194949ae5c52a151b2548a01584b04a86c0a65251e205d49a301552256414e82a8309da1a542226c2a87c4ae5451d3595480381ae5333400100ab1415020a4284914238a0a42048101a081028d946680320156282a08148a0925029080d04061468aa0000a2ca115119884ac080410aa8cd4009820ab0a15040a4284914240a11c5030101c51b9270a3044e5029008041057696080411a05f0d24d02980804108be92080411b61e058c902a4080411c3c900804119d440b0e102a2080411e88c00011f2a4080411b1e107ba928685cd4ab0615020a41829040c02050c427802d6242248201044f09828c1e234614506491049e0804103ce92080411061ed5320ab0615020a41829040c02050c30fa38003ceb40a58201047d01951285082a0080410abacd4005320a38201046e219150163c40a80201042aa9e00) (PN.w 0xda60c26836e8ae2e010008881aa62465f153066137f2b23605a612b420470403a04e8fe1e00366a052ec44d951c2c99583470000c320021b94dee41028668260c6040067000e6554d0b40116016ce00118b522598b68712a1099aa42b8140022016717f3d43330640572e175a747e1359136c01e9737b22a87033f128a094b89f05d1dd8e8f991e5fd55dc605c1045256fe584610200600ac84a026c52724c3204095a5f1c002f7f630533d1ebe0289bfa60183023097bc035cc920d5e11589fca02cd584f16eef88e92bf9619890505292a18280b8cc91d95fc2090c88c1c7d61d1f1d9089b79a8e9a2a0d92000588400a43c889481f1854e3501861f14c652501e78d6ca01a1a00f5a4a47a1ca534d4c042640e60f01bba7a6b4c1b0c40976360728e794d1c8c3bc06da8018230caf51241832b341a604043441b4d185c027c6a83102bfb4d24acbcdad1aa154e36db34d050ce075ca238d83d8246d1246304b389a90c0460f935318144d776a45078bda0d251b7476b5a9828430f16514d1d1a4c7da92306eb6c9511d1ae0940daa15916c8134903144a7382290185eb1cb11451c1530b5689a0c0a9e5f8c540562b1bd69850b626cad4d241b6705a6a4f382ab32805052002ee29a6048cb3c31251c228138d8a85216cd8ed4a48201046d8782b906982a4080411c3c900804119d4411f23260a88201047a22b020104415503eda5198514495341280201042aaa58201046817c4c621982980804108be70a307044c6a208041190bb3dcc10490080410576a4080411b1e1078c076a8205228268a120508e2828081388098403410259109e016dacd6a1a1f9c1d06920804113c261450844fe6a408041121e326b611828c2fe299869e0804103ce8e00132a1967e00065bdc61258201047d01000)) (PN.w 0x43208221c2a404028161e0c13334ecf5c4d4dcc070816008003202fcbe40006b6ac00809c36281afea841ab26f1859381b280612398033443cd050588bfa5019a0b828030049202987db120f050b0e19011a80040b1156ae50402a1910e283880bfb9048f8e9ec841fc14dd289468a8ec257078a65a4163e1a0e2c18000c1c021440df2ea170b727f0e2509762035032574ae505000f8e028407078985018303b02c37f0f091731697a50133824442c1b5102f918aa30027819a10400105ea48a8154d907900f0bc9c2dfc701089cd91159990130da59081344021880de8687c5c5420082c92001c0c302a39450321a1830060637002e14087d972221d467900444130387f1c3a1758d1b90943981819bc0000e100606d1a979fc5c62007450cc1c6d1064f8dd49e806e0e8ec0fe3c84d4025cfbf025a4b26266a5b804311570b31064cc96eeb2a61070a2e0e00f00626d21a4c4b4bc287804884a008085283125432082e101a1c0e080640042838d692cc95c84d9503600f4094cbcf830fb4181e301e1c3e1c00381e1c1633f592c55545c10c94600580000808190d041e0e3e1c0434160004300230456740cea48c3342d70314d250540ad48983759c87ad3d34cd13a9940f0a8968a70700c177ba938a006802d882c511c0ef3eefa290c04d2c3c1124a050a3c5d8a40624ef7d2c545007ea9b7e28a38e58e2f11246818364d78a838146fc23452466b652882238b0a4c58e314c1532f6b38852500a8d537c534c6c95ecb2140ec7a9fbb5006908b8b6226a48acd83431511c7a8c64b89a0c2f7827b4504f145c8369a302fd9ce345452135515f623a31d28f46d14c624af365aa14034833730a094f2bb19a38d9096c71f1353107bfb808500c7e70bdec544a2b46a21e271451eec9b4a900804119d44f3e94060a88201047a2290201046c784e1511d9a68012e214881248201044f0a91505b2139a58201046817dbd6abd84980804108bea408041121e3700d4060a78201040f3a2a81b573498080411aba060061768e00b2835061a58201047d0248201046d87aed9d4582a4080411c3c645497dedf660553dcceb61280201042aa8e00))) (PN.ec 3 (PN.w 0x8a086640624612323100205995e45518bc6115cd304c0a0048348b8800a03078f82898d0b09020489b3a8281c684c407c700c683c403d037241c0c282e0c3e08080a2c283a098fa804442091f375c0f00771d6d58b252569ed023004862b8da7af048c420f01454891d00bdfd95082d6ec92a708a9ae81bf9d25af380285c100200f061d0f1011080b12029272a4900858fe5ea0266c126e775a24245474500c802c387830448019eb41a163e38002c120400342234cd446c6c44203028001000282880338a439487c653515a98c03c19e352292f429c6981081b7e2d1c681b6621a68f61f04935257d7d51a3a3064aec3511c235b5248e0f41ffb531c0ebde163431cb6ca51473a589e6925637bda0c786e762348e534db9a5305182a6569a8e0fdbe0ca48e962145606cea250d4d1c2f6ff18e818953d83524a3c67896a4a01187cacac743bc2799481879d7db49284730929018277b99f1341901e1b5a924f38380b532b71b2a442080e7ed3417e0bcd9918e236dc86c0c62060da9135a3fc94ca8646ce9a88183fc22b494763c50968e4e1da1beca46bcfe143c3487a5247180bbe6263c06a25f1cd240c168ba8c89a99d6e0253290ab94168e367286aec8c60130691a923faa42992028cf328481455a8d5049e0804103ce80a3d5611029008041057696080411a05f1325502980804108bec0006592900804117d445e06d048e080411b887e00822a90296080411f407055051211d511c1898154264c464545258108a0080410aaa61c1ef37d1868473d341248201044f08e00) (PN.w 0x51608001f141d0e050e0f039f62180a0e34041818160a123e0d4e64344c043c780000040c1c80294f0878c00020f838483000e000188d10f00000a021813011f080d0a6d621c00140602142a02003e240c44c46c6c4420302800100028288102880820081000f8a0484080603c9010d0b1f1c00160902001a111aa3f2383010003e000e1c2c003226cd840050183c7c144c6858481024404542a382a20023e3c18041a1a15f00809121f16090308020f1607f4c2161a3e3c080c1c120c200e2c24243c24081c00806c48340c0c509b48f534956e31140f71b12b1fab429a920af410cac0c13659594940b666924723a624a28e0c589cd24ac18c6159412913d8948b371ca823844390b251c1be2d298e0a33493478162c4a48f75852534b1817529256dc14948d8c408f0d0d4f094c68b73549a0c1c9600d251c115509a9108309d2b524909a96869a4e7c6484749b5e49a0a1af01aca07447cf4a499f11b2534a7eb9d2990859d091c998cca38f27db094c8072ff49454ee88a471d484191413059d28a0501b79492063393acd2432d14a6140ccfe91c6f8ce049a9936a5a281f106190e8da4e15c51c10662d02a40804103c6900804119d440c7f102a2080411e8870a35b6272a209181049008041057696080411a05f0e61102980804108be900804117d4479d20a38201046e21c6843912461c11127d04920804113c26544dc02a0080410aba98080411aba010e27e0006bb50496080411f4091a134720a48201044f199510248346454e3421280201042aa9400))) (PN.c 0xa966a5 (PN.w 0x341c407410140c0c0810803033882870385808a0f8e0789000586a102030512200216150f131b040c72261a3610001804080c0c144080841c0c387c10283c002c1868201148d810789898c0f8f0204071009010203152000040c030200130622f20420020a36243e28081c040a52a40c1824004c1424803040202c44885070906858187870389050f940511811369e944b0180918e828ac8946c143949c94472524a0239348c041693251511e11927a50e0a89449c22d749e9a386d2514c06c4d251509efc91d1839aa4a24636c224a16137294368c254524c55e4a29a2267a471805fa528a79c0e2924210ec44562dc0a53460192544a0767e53414343949a8e0857a5129070e525030de0293524a0044923056e0223060c02d26832c2da918a4199f4a24439b124f4938bc111828a6f68ac0dca7548e2c1cbea4e84549c210701b884a0080410abaa20804114f4415520a68a0aca044101e080e8406c2030101cf1ea881a1b01c686a0c84920804113c298080411aba044d29e0013821258201047d02028da78829008041057696080411a05f89620a602010422fc4684940a028c25ca000015ce028c1a088a408041034671a1140270a30d821278201040f39000) (PN.c 0x96a955 (PN.w 0x28ced6f50018c8e6763242b421cb231011e79371937602c248006210f50c8340338ca49386100f270788650840dc006969b60074c93c24343b824464854c66e94fe7c526854242bc4ecd4148d0c6c545d08d9da001aa8406160c2e9e52220c8c8d0002092c22f38527f591e716601161a0230c2060c1608fe22421c9cb8ec0009972394b49070e00010b122052800b89d2396bf84021506140906883f03eee901b42495f1310cd1fc41705d4d080a09105b53bc015972e830610a96850ec4c78f9be006d20d498448a6141c722a3c5ce3002aa85658221291a453539055d1111124c42748015735209fb882120c060604018f401b16888940ed2b7e93d242dedbc6892442075e8d445a1f94558c0c02ec7e34928046fcd6940c161216144a1b6a10c26942d9cc024d160c5a0469e46a5d3c0ca4a07d8c29a8a4dd32fd32b0606325732148c23d8f934d290d90f669a0c38a98e2c514f0dd44806280ddef17fb52462f75bf6502c1096a4d3928459f558c014b7ecbb4f4a0add53322891030765df1444c13ad02083e30a343a474693daab652342505b4d3414325db538a2468d1db8d449810788818928c0cf869742b1bc1ab076a29a12e75e7446210d20bf68c3c0acf52d34945acb2da6a4f69d51b460208da470228942ed28c34a2aa0ad4568e2deebb12cac0c84e6ed889e9a0950afb44918063f8d5a289e0712097a51503b8edd82a4080411cb861a105f412028c3df6b1849e0804103ce84541518102a0080410aba98080411aba0174e2369e0005061061258201047d0248201044187a42cd40a982010430fa06841e9d81a98201044278010271d9c6845b8ebd86920804113c280a3767011c28c41c8fd849008041057694545485102a0080410aaa96080411a05f24ff0360a602010422f9200) (PN.w 0xa055fe00190850ec74c0344068080a09105b53bc015972e8306434931011e79371937602c24800698e28a6a720aba2222249884e900826504fdc41090603030200c7a0290c8205c0248ba38d948e122b0291810d0e00117f074328406a78034a722e6efee8127834721a4816f85444519dadea003191ccec648569020881b800d2d36c00e99278486d6493320167f0c042976042d0e1130b28e5afe1008541850241a20fdacc438e45478b9c6005550acb04723c9f978e8aa68895841d2b403815a1272e2b475b5a7f440350501a4e22766a0a4686362a2e846ced008684827a51ac7bdb5116140f1369a52c29ba2b0626468568c3ca4c922b1b1c4c326a49b4098a4a2a1750246a29a6d37f6d45246648419581dfb03b329232653527a691ccd234602325c1969a0a81b102ca4a3b1c1430043ca272d341b152eeda7a4ac1bcc351280d7a7969250118da2d1c585e7719a8a7b746dfb5246052f3069e8e0e7a76d2460d4f501a3a3080e33b4a1bdc60128898dd85ab51230f1e5c6928c41fb2ad449845de51a692fccc493524789c55a50b514e49448886d949a5032016c2b4f2309277865230092f0cd406c3c28e9a84a2a06dba81500402085553851bc5f881480402082bb4051aeb84814f0402081e74c040208d5d0476c893c003fa32092c100823e8108a92e4415004020855d40000559513c269412c50942847341482098803c081c040d040a505e5803020569a00539906a60804113c079a0050311c68761d441248201044f0a5151771040a902010472e258201046817fbbe940a602010422f9200)))) (PN.c 0x200001 (PN.w 0x3cf40c0c6560398891fc5cc050060c1a0c06243e04062802081142a03081f1209201d030212050e8df21a0e120e02203e142c20181c7e444424684c30506c80101c1c194888281838286800303100009023c59042004011d0302060804041706671060f8a8a0f0805068985888e36d908121205130d20080a13011526f224380430160c040c3a123e22aa243c0c141c2c140810802058281a7b402022e0422040c0240102c0c0a38a111302050c181f1c0406071620e23a0e0206080c3e2002300830696420805c507c3000240828141c3988f4d1f07ba9268c206e091ca035784a034a26ea2b24ace7d2392a88fc8706c1c7e49430c2ca24b1881271238d2069c92460114a559581836d0234a2a7b4d51493036b2924a8176e0da82609ef69291c8b9346c560a1aa46030497e168c381581250050d269238de79f49251841274a23970d4a501cecffd251485cb6935301595a5a80c032cd8b4d05255d496a0539cdb247460593606a2306f40a492806c41d68c523dcfa514710a9e965650e6b8a4f4d61b0928828d6ed832928a28252623046baeb5129e924d26a4a48b294124243b6d959093d46940e423174a254e12da2118383d91695f7b92b1c5d1e928168ab16459c0158f518684199941248201044f0b2700f50828e080411b88714507415305146b0849e0804103cea0082b080408a155854288c147ca842480402082bb50040208daaa87836812b040208d555004158402046caaca8082a00804115567e00101451ea80233b41258201047d0258201046817c199540a602010422f9000) (PN.w 0xc203e08202602121e180a35043810081818802c081c445414688860f8a8a0f0805068985888e1379070a1d1009101f09011e020c0a5202022e0422040c0240102c0d1724188010006c0804182000045eec483900b84828a8c0f8202838a109911091a130c141b2004070706090210402e283e18001204140a0e083d20f0305070b0502042008160a0865d0e8e06008702020f85010b870f8103060d0603121f02031401040b7a9000500058980808210020a06b851170b021505071802120820147f0208400c023a0002180c08022e6644108008007c8054802804444d84c8e83808182030f88008c020c2a91229e42574aa502b1ed85269515b7c9407437f14a28de8ada50238dc29430c935a493de823912e29692460194549a8a54c134928aa61d44a0800d862492a05d9ae69e464455a504a10035230182b8f935122357f50e0c06e5c9449f4c0848e36c65aa493ad742a29a0b1620d407130d14a00a2a14aed3530169039920c0769494060145d3da6829409e53493b89228e8de353a4928068d8668c524a7ca1a18a0f2a2468a0724f4d6ac7d28183c41292876b9d262303906432a230be19282484e114b2b217e4b92889822145b4d189e12d14037a9cc9347c34c84b940100822eaaa089920544209a084c04248204042eaa8020ac20102365570504150040208aab2ce00e360be000d5a42490402089e150041584020450aac4f5240a402010415da48201045d879bd482a21050042682130102021a79401008236aa80a42a4a2a2f6109401056100811aa8a0080411b555e1a20958201046aa9c517530b0515488849e0804103ce98080411aba004ac11f8001def47aa0090190696080411f4096080411a05ff0220a602010422f9400))) (PN.c 0x9a9959 (PN.w 0x18dc4acbc707844f068c9f201a949023ae248c100994b99f400e85497f40070d4f00534850640a2c3b025612322e0100ca3036301298dae5fc2100e47030a4805118b091a049b15a839981f3b9e8c91c01008297f383a2d251e614e076c1a043e420e1e1e0a13004e506e52383844a4554cfc8c7a0154781c244a01378ad09401d923c9e01822c8bbefdd9675315111c13421824268054ce52202286342b007a287a020450a345fc30344d4c080991802951101064412a88c7edeb64ee5007a2e5620844428645846007448bc7c0070e03d2d18414fd9a31460c1492306bdb96962c1b2dbcd1c5b019e4a09a22bffec8c1e098349a0ce70d10d24695d8a80ddea0093ca43d7445a725943014b231c2e339268c0c21203472324c952827cdde2934a4133e75a50c0bb50b3201828e4d28118697f634d2a1131876a00686b7a46071131386945411bd5aca48fdab649a380a22d4d35301f2bc1959183882b34e2854da10e0ddbf6093d1c4bb0bda7a6f9c9693927581f49e8c4648eed1c6c57a1a9a80c08ba1934822c09e9279589f8043292806ce4d69230315788d34158bf7ed95140760a870629a924a010194086d1d18957dd19581889d98b4f1819cec369c9a08dfb6d829150132f40a802010422ea78201046c78ca6da40a48201044f1a48201044187814b440a78a12c509428291014080982031e187f6c304345a4e0402089f0854a4a824f040208e1848518cd0081480402082bb49040208db0f07df6814f040208e1e4b040208d02fe18ba814c04020845f4f14258a12850522028101304063c4278373c749e080411b1e1614f504920804113c29d000a7cd2780172dc498080411aba01ff810696080411f40814519f0124514188741270201040f79400) (PN.w 0xfe800e1a9e00a690a0c814596e25fc2100e47030a4805118b0929588aa99f918f402a8f03848940218115800e1b6d3f6e4d057a594ebc31b895978e0f089e0d193e400a012b091917008065181b18094c66326a4ec0b204ea94a06c3700365d6594c474c449c9fce0254069f1d90a09f998a802312971705934011f17f0c0d1353020264600a5444ca720e1e1e0a13004e506e5238383fc4255118fdbd6c9dca00f45cad91084090a0ac00c38bc9d0b07969a1957c1c4cb84d5850902a0158be48619aa2c963bc01d8b003d1a83e955800b1e2329506f4e0b2b640f3240a460a36849235be87a49033424c869e522c672ad3d1c4adce5a78c1eac6134d49968a1159185f79c347462af6b069c8e14bd0ed3d34498f35a62305df6db4e4c0d8bbf698366dada50471971b469006091c66d389c2396d9a48afa84a860631a65438360eab10ca88ab3854a03809fe02d35306e5531a484064a5d3504c23a42068e36422dfed34605c2145a80c060f5eb50051f096968e47e8812502910183a6545081efa4f1cf54e92683222e4834a1822aeaf69a0b493190d3d18689d19a7248374e0b4947089fa56300fb58024f1ecd869269508c661b49050ca5d2652460ac814d28a815b445a490833443b4923e5721248c0e496ab2a231c8e131db0c1fedc9381008227c20d42f2093c1008238612c10082340bf51e6a053010082117d301008223740137420540100822e89228a1681a40a289cf2824e0402081ef49040208db0f06954814f040208e1e4e800fc5293c00ed6024c040208d5d00ced2834b040208fa04f14258a12850522028101304063c4278010bf4da78201046c785d0e941248201044f0a428c5e8a40a402010415d9000))) (PN.c 0x9aa955 (PN.w 0x7f561c20331d0b4e4c301a0f58b2320ef0fe185e4e54820624033b45fc44fccd4cc95d98f0f1da010b4bfb81ca5050f8903ae0b969410897f192301093d1246666a6e3c536268568e402ea828ae84fee89c22446c4171fd64218560116c48a06ecbf91862098b082ba351e402318410a0c7580012c2c2d341e03023cc20412a2300d006a2a8630166d55c5fc3caca49cb10d48f93971a3d9c86aa95069f2908ab1b2cbf907809c0cf43c3e015428c4885943c848d473f34b510d828c15fd3291aebaed0d8c0a78e832a18050ce464e0614e818d3471781c49a0aa01342c9832140f4302a31ba218032573d24956ce7686014117039a60d825d64b291df4d61270c147e29b460307329568e3635ef06c946218914525008ce4ecfc72a68a39f03fb08986bce0a70d8f26f5b47181634b068c5209a6a29080a3992681b6292231c1ba00f5271fd49a09251853eb61948de59cc91060194c49831d6cc24d2a1606236500b0b1b24f461645ad650301031dcd1d1a04cc49e36473c4cd2461514f49a0d0d44dec948af1e649a920a8b8cc8c18bc23299f81f2a28924fc510b492360b08a8d853802c5b340a70201047082b500213a40a70201047a82782010442f8148fc40a48201045f0a782010442780e3e149c080411b1e11989d04920804113c2ae0009f01029c080411ca1b618322b5029c080411c309d0036ca50296080411f409c080411b1e3686bd02920804113c696080411a05fd012d02980804108be92080411061e73de9029e080410c3e9d4041e0d278201046af8043c241258201047f01600) (PN.w 0x4e067a1e1f00aa1462442ca024a5fd587080cc742d3930c0683de148104a88c03401a8aa18c059b1ce9180e6780092e2c2952051d033bc2fe227e66a664aecc7878ed0045c46c4171fd64218560116c48a360fe2a1e5e32145eb45c90a0b1d2044c24f4040201140cc4500510199c4fe46188262c20ae8d479008caa65fc78189d1c08e578e8a160f03d885063ac0009616169a0f01812ed97f192301093d1246666a6e3c1262feb46c1e6e6496a86810122050c5bc84349c98541c987a0180f07488c83bc3f8617939520818900a1c17f0f2b29272c43523e4e5c68d8225e3e2a34c8325c2e5f00340650a48918187d62634c1b2405ca69847fa451c6057039da38b088fe2b4d055d5a9e69236f78924d18105550654460e5676ca840e86f43006c8528ac60090c90398d0336a77d3290314681e69c8c5205a29080e8e2565030180bb4c9c0c534ad1a6833569e83230608a91f68e7e598f24e1844ed3e652500ace64d386c48662da38d8a223ab4d036b7b0768e8c1b65aed38fdaf1648c4e8c8024d2a10637769c2c0de02ad251846891da4835ae6e431b1821c7d22500f827ce812a0402101ff4ea022958814b040208fe0a70048ebc93c000dd2a093810082384138505210280808040414667803c44489c0a6e21278201045f02780083ce498080411aba013a6d0496080411f409c080411b1e32361502920804113c7b6182e64d029c080411c30a0a3152d1029008041057692080411061e29ac1278201046507c389141270a0a42050101008082861f470018c48814e040208e504e1414840a0202010105109e0e0581270201046c784985b41248201044f0a58201046817f33b149e080411641fef0212602010422f9800)))

set_option maxHeartbeats 2000000 in
private def check_chunk_25 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,1,-1,-1,1,1,1,-1,-1⟩]) certChunk_25 = true) :=
  ⟨by decide +kernel⟩

def certChunk_26 : PN :=
(PN.c 0x96a955 (PN.c 0x999959 (PN.c 0x56999a (PN.c 0xa66566 (PN.w 0x30b1201121f160914000c07078c1078e858189030304008007100f4c084c5c2c141810083808005080c14440c2e3e0c00263814280a32400b8da14050109150e0902201102040b9a500040f80808b8e028e0a0a810312484c803018083c683c042024181d6844a683e602ceacc6201003a4082e44239304d948b4916a6bad28868f4354b510937126869e4e082db8ca462413f49e5024177cd449c2df2198d8dcfeae94498e3913da7a68267a0351235b58ee6563613dc7ec8c62741e4a296337348cfcad5d3145650103d7cd24a4204f15a895a0b64d3281804a2206928e3537ded1d186ce775a691848ed734d1b07227b68e44354f3ed188c351a359291848229347251075e469246594f0ed34206c84d9a5810d9e7eb4b25065f8468e30350718c706cf4714525017ced0d25245bc40da8a8bf943db2826040824646042be998d4540ec8711a51fc087c8ac1a740a5d940bc37528a47d4c3649a1268ca66d24803f0a1d918293554a3471b14433369a5214a018d280845d3eda8a4aeddf1b514a30995c68e576a35a5122077f6364c1022fe0edba60201046ae8130d540a58201047d02b500644a4900804117d44225e1048e080411b88945414b20a802010472a248201044187991e840a702010430fa8821281092080c11055c3f12645485aed049e080410aba9e0804110aa24c2452828c5f5c4128821281092080c115468e080411723ba91e92828d0aa0412402010415d966817f4549c08041109e052949147052ee141a48201044f0a75003e4b40a38201047e21200) (PN.c 0xa96555 (PN.c 0xa6a555 (PN.c 0x9a9959 (PN.c 0x55696a (PN.c 0xa66665 (PN.c 0x200001 (PN.w 0x1901cb491c029b01b8c19042f19194a3d2f7f483d6208020220300e888086838780050f010e1017f2e8288c3200a92499747078441d408a880850f8201a8c004bf15022199372804536f29232480055c1a3dd26a826a18280218020c3629000b6e235320751592c51801648360d4db29eb64a6e68023a023c0ce9006fc51db4741d003c60104034ea039a8988810141c070c191025353f84e92f20133b5f1749047a2c80129322865626829a8a14550018b0a885046958d8cdbedb57520659216563140e025747a6fbb468e440df7c6d5ca8609ec9a68f3799c8a87812b121aa23054fd1b54082b0ccb6ae56ec8ba4d18901a6919a5a38f50e93542b044a686503c0bfedcd28a82b3b1daaa684aeec3291b14dc52a8104234e35604b4c49669a3274a9a472b56541b68c5218c28ec706127604544a107ef2d1878b354496365333a571c05ce4069a46594d12ca4201039f1aba30ac8dc34d46b0e012a9590661ab4d4b0ea1f06565452ac94d4ca8194ed5abab6f388935046139f2a692560828e2d1d189c7871a38409c035355250a5be56ae9a6995d0d34add1e1f194128351d432b282607f16948e208f26d551d84f348e028acedcd58ad1c204daaa54116499a58201046817e984740a602010422fa40201045f51016da40a38201046e22b02010467551b5b240a80201047aa2007cb7a040a90201040df9868562a6461c108ccd27020104427806b7741a48201044f0a8020104642af81bc40ab020104155ab1e15420a0104d1c2584128208e481e080e0606820530342aa11aaa05581056100810aaa8e004fb59260201046ae813a3241258201047d02b02010443552166540958201046aa9200) (PN.w 0x7cdddc0054f0d84030843200d349a8a092f90880ec00085040708f9572e102569534734804450183fe23a22021a0e1e00143c0438403a2b203203969238053603718320837e25e402676be2e9208f459002421a56c010904402989c86455fc2cb06e5008a6de524649000ab8354d04dd04cc28500030101064420011de41a7a061300140e00ba804010a044d4c81d4564b146005920d837f3ca3b68e83a0078c0208069d40027ac90d28b490d1fc094c041934e860c8a96169792b021c028910e8827b91c8c082c0db8d5c782126dd920c5c6a695d4d33da99aba495e53932a1e5b5dd2aa6c14ae95118104511a5249c0d28a0797a254945417464ed5c90615489aa95dde88934581676b9a6840fe411346241fd992b0239a23db472b40f22d68c5217011cd5d41fdaa5dab915f2008a897b3134560609ed300c551e94901269193cebab562412d1886924a0fd326c601049fcd1aaa302f442b461c0cdfd2b9185022cb2b2a1c16ea6a6543d1968d1c20ffce05a823026d6e3461b9eb5923a314fe09355250c2f636ae576aa8aad34acc58c41ab2487fea2b55536be35249590c1893282507fda065650152dc2d1c058881cdab158d4511b47236f6953050040208c8d58dbe481560402083ab49040208830f06bde814e04020861f5700175905401008239512c10082340bed5d1a053010082117d08a80b2ca053c10082157550100823574411522052c100823e8924100822ac3c404a2055c20a6080810c7cac0804119d546d90902a0080411ea861a16d59502920804113c2a008041190ab0418df60ab020104155a407c3b3a40a90201040dfa3801113d48aa016f55260201046ae8093b341a58201047d02b0201044355238d140958201046aaa51503cea40aa02010422e9c00)) (PN.c 0x99999a (PN.w 0x14301c0c08407c104c5810181d485831005870f88028801000788b11101110d170e1920081810120a820608361c1e402a2016140a1c1144147c0420603c801c282c1848678888d88038f0f8f018a038a0715c90b140a061319130c14200a0fcc01058a010b0f89058500000388510f0a0f06071a1f1019180e0c04f20604343e040a10080c1a100a682400541468802450341c040c20304828c900d8e038c0003878b0307c9150a090b1f04131c101414081b921c0a302610002c12003e000e0fc4247c1c1858043810040028607988f4a3048249932128bd0072301064a460194d4544621451d185e884946209451c8822f849a72f82928085952403115948e0a434caaa99a0131182023849145894c0c43d249454239124723098b520918e118942f8a50c0b412b03bdf6d23148473e9586059fd49a46323b2552504bf9269702c9532804e29258c021b8934213c6b4960c4a33a493b07c28550100823574444c414b040208fa249040208830f0a09053810082187d345094284914238a0a46046101b080e5092a805b1c22a03c940000759422a52045704020855460d08801573c268a12850922847141488090204620205134e81a10cf29c08041109e044121248201044f0ab02010450aadb4c8290080410576c1a11002ae504a14248a0a420462022080e0407285d1a58201046817d33c82980804108bea01f10020a90201040dfa515079ca40201045351198484ac080411aa89e0005820a802010472a2b8017098080411aba059021258201047d025150550a5820104681753012a02010422e9a00) (PN.ec 160 (PN.c 0x6566a5 (PN.w 0x192a0c081f47010f800f1a02ece2f29876460a1c5eec0f003e4e40843201292895a44475c824d5afb0e61afeaea828a020042050490544ecfa011411a0488d94d4d8143f48106098c34a43f9f0aa3111852213c433980080004490c27284c051f104899a3f8284050a030689060371330c2d17204223507f66231568a20ecaee0288b01004fe4440b42284b545bc082868200c60197a016c08b59270b36016aa4a312c253280e3c7364c3b2da6a1d1804cbc96b092125a02d58a0e6c84b2943e9b86d608c910e49a30b0403fcb47082234e9652342f33a4e1baa7591412abe40960bf4e8aa23045aebb461be270d2c8d44e6e960aca608e5aaa982adcdb563f41b352ca40f93fd358517437d2394094a8960a43dbed9a5239cdac964adbc8e91aca98e619bb46290cbd3b6b0130186cad60d419ba4945417cacad54982c2905a99191c38c34a16f4e491f9246c1594b208b7d67e380b8122418205e9158b7963694c7511454b07c417fa5831cc32aa440d3c46d1c9c79414947e193da584b10447164e2c0a7724746075cdb6484409abe6d92b02010450aafa99340a402010415da60201046ae82586040a58201047d0258201046817c9e6e40a602010422faa02010442e88725940ad0201045d1a4687614a702010442780f61b41248201044f0ab8201046d552168d40ab0201046aa2b0201046caac16f040ab820104555a515045654a4542884d04a0080411ca8a45404a5d2d02010441172cbe04941c3ac21aa02010422ea51502ceb40a78201042aea48201044187907e540a702010430f9600) (PN.w 0x17220c07213f000b80111a0612c20a58781a5aa62a1b0016380e0e24244cd1fc1420285018344830558868b8a873a1dc01f821b888de41d518dc7c0418d5b01e004c742fc9e219cc004000224861394260b612d4f6b000a1806051606648011920ecaee0288b01004fe4440b4080554dce5fca87880b83c68d9181c4991f85001a8f8925c032b33203d10c804a4a2569111d7209356bc40b55227db852c28b021a8a4a0f6984562cbe2ea4d080498d76b246096a21d0906fd5251f824ac960a5a0514b0a665c0a58542eba923a31a4468a468673f48c52fcbea5953c7265299415df4958a096914a88c11dea53236cb190e8c0fef69549941c449450eb74a470804cc996b25615ea66d608ef03e494541b6124a162d0952ca45fd609554d0a1d4aa3034fb2594b90aa12c04852ba8b24180fd3d2c258207123594a1a9612c24d058e922b02010450aac525540a402010415da48201044187824a440a702010430fa60201046ae80362f40a58201047d0258201046817c2d1e40a602010422fa515010dc40a802010472a25070dcca515154484a80804108ba9c08041109e00965d2468474884920804113c2aaa067220a48201045f0cd152458a0001244a1150bf4a107134888b40804108b8945410220a78201042aeab8201046d5504e6940ab0201046aa1600)) (PN.c 0x6966a5 (PN.c 0xaa9555 (PN.c 0x56a99a (PN.w 0x822b300621e1e245c4802341fdf2292431062f404b5c00801f1b1d121070387060f3fa431b32e910e3451077533410d663f345b3270800c9211a1991123d2ac03f863580028483c81c3074504c307c481c800010e6dc42a308622baa6fe8cccf468407b6434e9fd714c6d842cb0a070e0206a452c00e26c69a7e050008341d5544ad700c457d4cc40e002478403fd94588e3838f4b700fe1cea383072022453b163b1b4232800438070938220696fe9804222616063488d4a5847061b80d91d60184c13ca576274880ab206a507b708118531bfd9b11ea82cae1e04c906079ed11ad9fb51108a431542849a48c38e37d35807092c0b69a366c5d32ca474c5f548e104ae7c02c220721a7eb6b41010c935ac5303045cf78e158185586a6b14caaa35a5daa1fad28896c6cc9e81da49550085ab593f08972769a101e71a60c5b030f73c9362c24432f15b2a2915ac336300ee43f9ad501b796f75ad83083410bd1211c87ced1ac151df38f329030783d0fe2a93101be3b4d188700da6aaa6950896d1c881b33a9a314cee832b470906e2ecda249411bdb3b29280cabe66928e192e72d44a830ef0dad8c053bc83591b26db996a8366726dcd65601f4f51aa142d2090b584d0419d11e2a040222208d12060deb6b9a4835f6007354222095fa68e8c7781ded8a40201045351093934ae080411b5541ccd4d612b0201046aa25150262240a78201042aeac8201044117045d77982a80804108bab2080411b65c081ba960a802010472e2807dd4e440a90201040dfa80201046c68c11510d82b208041134698080411aba02553b96b40804115f80ea6c10496080411f40ac08041142ab106a5a60a402010415daa02010442e8813d73582b20804117469c08041109e005db7c6b6080411b1e13041104920804113c296080411505f165abf60ad02010403f9600) (PN.w 0x2c471c1c7a5b807f0e751c181d8c10e0c3701b23ac030982794ae875fe8a600145d6d0da42d68388843eb083a7988d85830b818611b240031c28ad700c457d4cc40e0024784043fa4180adf00122a0a26064c0e180c592120b806f3e3b3c412a6f22040c1cd0f0c139196101b9508bf851614210e070e0c1e7f4863665d221c0bfe10731948f98201585ad8aae40038929fd006510202464004c1900c0acc9116bb30a207ad1c893f870102d3a80871d1fc58585c245cd45804102e40e183a2826183e240e400008bc9e2324914206243807112790e1622ced0b823fac20819a880e1a0d1e09be480d2dfd3008444c2c0c6911a9a38914b478f01bb69a101cbfad6c2b0615f00eb22c8c0254e4db14c0c22c018a88e4420c1e4c70605818e1a9953042d4b4a034d4724656063702e364542b4809d865250642e22d24a97b2d79ada007244950610acb65959087b4703241808bc736b2060b4da15c4d2372a752314f019f4353290a8ed96b43724baa581c0d26eb6b694454aa0d1c20512ea158b64812f0facaca05652a1a68c119223b5b1f15b8bc68e121ee25e8c584dff421d6b6b26ecbbed211eb1a035a684a0458835526207ced6b2365900ecd589411c6e5ad2ada60693554d0d021e654528d5df2d28aa47638194860a5549329030477f25e2a232837fdb291812a80469250251db4d728020104586adfcc240ad8201040f5a402010453512364d4ae080411b554200f2b612b0201046aa2c820104411704757d182a80804108bab2080411b65c04c1e260a802010472e280201046c68c2e2d40ac8201044d1ab02010450aac56796d829008041057698080411aba01d61ab69aa0cb4090496080411f40a80804110ba2e423d02b208041174696080411505f154bb360ad02010403f986862a7c49c08041109e00c5a7d61248201044f09400)) (PN.w 0x3818f88008184828085080b1fe106091f10050705090c030a18d612040e401a382a341e001e0c1360444054280c801c80641c7c1008fa48a20ac02942c3fa70faf94029201c38141c6c187c581058180819a340e100800003e1c1a380004037ac42418102c2c40748024800c0cd2481878d860302838481008a10356906111f160c0e0f051d0a0c16edf2103e1e02241400101a04281083c45a4a3ae9c0920891d344a63875f2a561b187c52c1506d4c9613415b5b9a6912545496858205948e8d2728a58542f9351481e4430968747dfe45230463ea2b1b6428d238403273fb532ae62592a0db183a96462fa6849a2c52d125a25078092994a8198960706b7b48c4c1bbca2a1b1182b20c0bbbbeca458e1aa4b437235624d3fe4925446263022a1847ca12684027d8035a22dc8092a232af5a934a5a52c48e310e16256183eb9526a49e14e9502337494b47c0f9722a25186052c9287e0e87063a84a3149370a89060e1dc4b27e0e8ca471b71c15268c748d6958fc3c654927e23c4ac0d968a4a87fd5259a48201044187b350829c080410c3ea41c98c2b2080411045c04b1104a80804108baa0080411b1a30484902b20804113469c08041109e0fc220a48201044f0a807c17082a408041037e96080411a05fa2520a602010422fa60201046ae80527a40a58201047d0280201046c6acb3c82b20804113568d400e31d1f800c3884b4080411f80b2080411b65c0700d02a0080411cb8ac08041142ab115050290080410576ae080411b5540baa92402010453510101a412b0201046aa1800)) (PN.w 0x285098d0581898502100380ee2900091807101f1a1112110e01efd2020c0606003c3e2036280604bc24047c4c385000302c081c408215482018c0d83010c02810f8202b8190f1d050d0602040c06001c2068e2182e3b00ea5a90883e00d01a400d00031308200a1803190b0e3c0102900989028c04828b8404afc9070e05071b061f1604160602088750204828c0b0f8d0c88018180329107051f0815121112040c0618fa820a1c0e0e3e0422202010040408d6a1a9636225522a2927dc12312031089185835fd4b24eed8e2250858ef129a39c75892c589a6548e10116e26ca058185143230144224746b4ac914945c61534d35689258303b4491878be4a824b4915449aefdd25a38b62095862fead452303f4ea58474e5552c26ec07c934202aa615a5152ae38918742f4848c52f737a4d4be21092c94b096e91c89020c4b2aacb64a2b03083b346a65450062563728629a442bc3253286642122159901554a76a9d158db78cc965285f7e49450177424d23424752c8e0d76688871eec95952280c96ab02010450aac3c5e40a402010415db1510134828e080411b8896080411a05f0749d02980804108be941c20020a78201042aea48201045987915882b2080410cbc98080411aba013c452b80302c8496080411f409c08041109e0d6b281c161021248201044f0a407da4c82a408041037eae080411b55410dd524020104535102d624754418f21ab0201046aa2582010468174158649454c4f2941c49d21aa02010422ea3820104488eda8882a608041047e92080411661c73720ac82010432e2a0201046ae887748296080411f4492080411061e8c220a702010430f9c00))))) (PN.c 0x801 (PN.c 0xa95a95 (PN.w 0x21c160c3e283e280030260436a4541018741c141080580c48001a881078300050d900f8e02860089610b1105020c190c01200916180af21a261e080800061c100808403d04445c3400280c1830200040809d0bc2e94854038338ca704a58e02020443804607c606450346801600210160c3e1022061c3c0a0216a424283c0064506c5000801c085a88381880b86099000080d8a02a603c7c0c64680c58200c2c80702e88303048a060804838f8088821bc9091f070c1211180b0e0d0e202e521a3a0e122804300c16261041e00e0001180c040e1f170f1101101241540d50084ae409e44a89174c949402e22934a4177a4aa36b3052c6c16714383640c524fc2fcab9a03012b28169192b9483be4958a8fb51452022cd4a554f05f652aa3854ea88c702c2049a3cbc2518a71d4ab020e5fc95954a0ba4aa0e46f1a564725fc52391844c0934ac174148e8c24b724d4777d28e110e3d255041c66d2690a8b12b03e9c89140e0480495421b2364aaa4150ca241cb372aa5447e3a2a290f72ac181b1e24c84544e820a78201042aeb003f000ab8201040e7a7803200a58201047d42b800f4caa82010457e005dc8496080411f40900804117d441ba20a38201046e2258201046817c31c82980804108bec0a32402920804113c690a32ed2901f16121290201040dfa5150450a78001a484a0080411ca8814504f20ab8201040eb9c0ac4c09c28deec849008041057696080411a05d2da2b05505c212a02010422e9c684c6ca7020104427803f084920804113c2714518c250070422514517b281c1058222b8201040e39c00) (PN.ec 160 (PN.w 0x7f052523132b3e425e1b6838e8a2c84e18b87a5678fec01a1c5e157da081c08010b0a0b0401080d1f15275018a8a900a0482068200028f030d1d30b0a0d0b171c1f1c0d18070a68759208299ba0390990b8490c01a033548f4b4fc6030f06c61c4087e006570440b604843404563a7a167f0039462000a0f04051c1f061b1409082fd35222908a21a1a178faba33fbf9eb828240c387c2c34104858006802100e4060253001a561c829032725013ed2031d050a1a11140d06130e2075b010dbf813f1926a309829cab3e0947c872c2482111ac91613c108bf688b0520ca0dee45843952ed2a808d7dd52d161583e1c3368525193c0f2d34a483b619ac10390b07b584608f0dcca2c0c93332d35547c101646aa8814df5ad187012bf9d9480f43169b4a285317746560c3a64ee7c564d074c830a2a840303ad9b1615429828098aa06143f88545955d4de3269a11368512d5ca182ba3da691821552a7158104a018d38962c3a97aad585820b3e2d8b25623fe10842b280b35885e2c0c25c588b231c0c38106aa540bd79cd458230a93adae2595278e1ab562a07f7a9222302041ac2a711d182e312fa87e3808ade2ca4754817218d0b0a53a95805b5fc70d85630dcfab0d65410d1a71958189283a251285a6820e58c0228e86bb551b06756f8e30522a031b723054010082395155400e7bcac158182b8a15940aa2823100d8806285d4a58201046817c39b35d82980804108bea01f49d4102a408041037e80a306ea1d670a31bc350612402010415da915291ab40ac0415940aa28461415a80a42050101a0810a0557522a06654630540100823d515541e3092056030ae18562c2a8608c303a101881556aaa00425c96aa0804115f800b4f8061258201047d0251504e118d829e080410aba91a111452060a40201041ddab8201045471c288cfd82aa0804103ce91a10706af60a48201044f0a428c552240a48201044f19c00) (PN.c 0xaa6555 (PN.c 0x5666aa (PN.c 0xaaa555 (PN.w 0x20b2a2881401080d018c20400bf00934311e001008a01008143c781ebe45c7a442d00eafcce60528462190121d0f361710797407804d461b61b24eda5e2a741010203e1c7d003c6c2463f4021687f5c4f4c273c2f192b90eb390963114c0288faca62f0cbac88dc50469181838149c58da00a79b4745a2428e872ccfe429e1c1a2fe12357f092b366946187a01766218fb9010caa358eb3ae00c026ad0c875168e845ddd898687d242a00d494342244ada426e4414043c2218890017cc21f1d321d14736e088039561920d35038a0691b2923faf1d370687086de8b864d84d4095e1acddfc904c4ba7440706c9c9a55a3948df8f1b564404a2ba638301fd062d1c6d765675ad1502137fbf1346016f7e5ad0d8a6379b2b033e339a7626911341b5b3f2448d052a8e0c4cee355470c88f26b636290a4ac887155ae81948083ba0eb113521f42031920c0ae4b1b5847045345162a955531393581c7607a0650321b580cd540c111daac88e300a58476449181a059b68c38607492d60aea9d6d1aa9427843d3551b046524f62c2b6c2bbb34746088e0f4e2a840fe6d95d1685bb6319d940204b6c5c315510284839ab0b22df0bb5804051f2b222aa6964ddb35b1643bc8c68e1027c4b7fc564d0ae8e33a249f82cec13560c0b7a738a2a860825b7b5b587c836d6b568100822a23e0ea786c15b04020813f5a040208d0ab82b00e3056c10ac104704230204042abad0201045455c1511ad82aa0804102ee98080411aba016c4d160a58201047d02828c119cb582920804113c696080411505f07bcc760aa82010403fad0201046857426a18da515162fa4a45411543761a78201042aeab800144b40a80201047aa2828c120c7182a408041037eaa0804115e1805917b60ab82010471c2d82010457f00527e758296080411fc0a454762a92b80016799184a0080411ca8702b0c2426680a314f22b612402010415d9a00) (PN.w 0x8dc50469181838149c58da0032c9a808c89bf80a10983af0f08e80b864d84d4095e1acddfc904c24c8eb390963114c0288faca62f0791411e29143b26678026601b1c0902745a2428e872ccfe429e1c1bc0463f4021687f5c4f4c273c2f23820432a8d63aceb803009ab43215a505951440a00840680c6102003308f8e990e8a39b704401cab0c8829357f092b366946187a01766219a27ee2522a74164c3c1202a5003ee4b8f4885a01d5f99cc0a508c6004ede5a2e6c1418203e18790034041c50348d9491fd78e9b834383988f47081ed2916ae9a85e8a29282af5926a40b31a91cfc5e4948083b3096c70c7054aa375c98a5b47a65dd23a3022446b5a2a04818e6b2aa2c1ca49043fced2aa38293bbb480105f5956aa9a4d84a550c237a52411b6811c1841b2ac9a0f38c2d206858db4aa102fb026d601011a535ab0604df68b55010856ca650080e9554d1870f3ab456066b36f6d540c384a81a3950a0729252484974b08e9837a5a1604574c6aa50d1502552ae1161158d8c2e29656224fa495354008e82052c100823ea154100822bc3008ac2055c1008238e0e14626c720520100820aed6810082342ba0d26a4a2a07fda94a885fe4e8a834e444f04020855d485182c5281490402089e359040208afa0069348158082b8a15450302010a1ec0b4080411515705620aa8201040bba06844a8829008041077696080411a05ff5a20a602010422fa58201045417d51c82aa0804100feae08041151c70634102aa0804103ce945468f20a80201047aa2407d774a428c1a1d41290201040dfa60201046ae821888296080411f408d403252a60804119dc05f72aa0804116f8055021ad8201047e01e00)) (PN.w 0x1c04282c144c20488000401c111e422000a1a16081e401818001cd1044c20084c4c181c80201820081f094221012023a182a40142000140a1a21217000a120f0c1f000010081e420c060a08060022020c400c074ea43c04307c0044384878106026d10868c848187028302000008100567c8207020042c282c100420347ce7c818184058488870210050a07b949021306030e1f140b20011602043153f8e078815b73c1d0e3e962e8802c5c1c1c401c08000400508200c858203820a830c90080c00830208a80c6c140c501c000c0400408331c87948d23a2968f8b4010ad2204010c01080c180b201d0719050d4b22061c22181a2c3e14163816041a3f224ae50a395255010521e06ac9bac87a553c14b28c381c7c255030815a068e36c782a4d4868f112c15994ee954f4105047656085da291df152aa101c9368d00a45309f94a4b1560c0a1acb68e8c100f52d54a810cc05ac0e37fee88c71105c4ac60694568f0a94ab154f8d08a4078e4e4aa621e2534a4e3b34967f8544a01050984ac2c47cb2551ba13592b23926828a0906e914b0aa6c0022b032de2dc6aa8620651a40201045751051c82ae085504238203046b22b8201045471c213440aa8201040f3a58201045417fc00aa82010403fac82010457d001a5e40ad0a16020ae285514258a060403143d8128a96ba4150040208e5455040208af0c025168157040208e3862a203b104ac10082355503420855205241008227856850b01057142a8a12c50302018a1509f06d7502b208041017e9454109dd029e080410abac9c019b20a38201046e22b801444aa82010457e0016eb4aaa0f8c2cd0022a22258201047d01c0ac2033470a30d8950490080410576901f1bc290a3a4721290201040dfb1512f0745407121238201046ea20515dd8a58201046017c22f0412d0201040afa000)) (PN.w 0x31d050a1a11140d06130e200480101870d07858c8a0a100c840acfc9060b0e05180b200d071f04012c5222260022102214102804402810b0a030e110c0d161f0a0b1c0b020a09d010c85850e03860c8586871029410d130f0002030b060a1210200e2216221a08080800080e060c4022240408240c0c284c00108008066cc890988038d058f0f848b85008a79130802131306072008060802052a1078981868200820700848a1002b2e8283434586014187c0420001810844301e3e06082c0e24103e2a1c1a0400143034006410008010600c136a41004280a1c36401a24321c2b56e480f097c315544ec2b2a935c695ca39e094b2620b82a461c22ec92a91ba6408a8a4b23145651ca9da560c07de546aa02ddba2553804a2ac556d34a4d2946b8d2a9f83caa91c8cccd94b08e48bda29282ed412c0e1a1d488c716f5f48e6c1e25581029d7bdaa9577d708ac0cab6069a3a304eb843473b043292a8406238fb58551d89929168d095503ab92aa36e35ca291d185d123a22649282477624e3cf3851a40201044351258882a2080411a8a81a104c0d02920804113c2b22855142a0a11c50523023080d040728675428b082b2080411ea0c4440fe20ab8215820aa0847040808c45480f8232e921472e842520402081bf58a29c414a2a07e14824f04020855d630c6a154100822bc300eb1a095c1008238e128a8f764150040208e544b040208a82fed2905541008201fd501008235744a86414b040208fa257040208a8e38479281550402081e755040208afc005f28930100823574077a55540512434b040208fa0f8005441cea03c390964100823d0148a809641573c2b3c15540a8285014239e0ad40483020080e040a7862a9c0ac1b02470a30becd0490080410576900804119d440415502b2080411e8896080411a05f23020a602010422fa200)))) (PN.c 0x800001 (PN.c 0x6566a9 (PN.w 0x22c91021334c018b7239d080cfd29b521fcf9ddb175880d80dcb0c2674082afea448e0863ecebcb67855449d546c00340c0438701492010ea9410482c0838a700be7cca709b1d0595552409543898d1202102004f42456666a70f89ee8fe2cde7cc570c4b5402009d964196415fda8f2e549799928613078087810f934018e0e9815d28dc60cd99fc059cf8101ccb696928216948a19330da24006dac941e4505a011589ec38e46080691d43ec23c665cb2c42e88ab00ac470ea447f300f1c3f5a492e3718240fe8d28a188810a1c8e0d2612a04003a968d4eded0955a055301a014ca97fc9d892b1a86b88d27401ca7010a8ca88ab2553f95432b06b2be1965606270a86ac47468512e46ae8e24bdf19c47084c37c7762bab3253ed391611c1c3534a87e48091bb2c70227a3081aa951ca7bdb480104474c5a0c00b09cf0b561d4eb15d64810095717f45647043afa5e1514829878b4a0609bfee6ac076c0eecd1ca4e6b9f9ab0d83961daf1540c3abe79e8aa3068bbdac7060912ab5910e091238354084618fd6aa0e3b97b17456231240788e2a8ce8b1bcb2928640c7a69a10288f8da4554808c5637e2b2a8babd2b31208c14d814483836af39f6d5c0419b37ce8b03ad014a5654052c004a238c8751aa33f1c2cb9d25152a3295b554406d678690357596a28242378816b1501008221744168baec158040208ba34a2a08e47cb055c1056080810aaa70a307b0176602b10e4546702b1a991061a402010415da602010442e80344eed82b0080411742a4543832d028e080411ba8ae0004c0b16a454b867d04a0080411ca894540d742260a78201042aea40201045f51060ca40a38201046e22828c65414a01f529d104a408041037eaa0804115f801aecd9698080411aba006e37f61258201047d0246856e6740a48201044f09600) (PN.w 0x86464a062e205a54240c7101a104082d1c49fcd86c693178ac34c848e3b951f8fa9b113c01bb715406907710d1680373e370d3d147a047890fb08f19972cb10ba22ac02b02cb08bd00dc49fd216d489180ec254a492b130a815bd148f3cb23fa687d1592e69166f80615c2d6a3334a2f28e745208fe604ac46494323fd844c50d147004582c2010303202e7ca58c9080018b16980481984038d9117f3f0e140042270a0f207479c272069486329a5068ac87002cce85bc9cbc045c1810f0602cda00171241005009a6cd21c0060c300188ba5fc80546dbc592e0120691978594b2aaa4812a87131a2404204008491e4f281d6247804f0b5d300805ecd1257474af78267e481b06a221c0f7952a8c979952b29280682d269a107ad150d541d15801da4a2850fa8706c58cf098e0b05e9a955104f5d48e100ce51cac53470979376968e0feb257560bcc229e2b2ab7ade9b551d524a124118a8831355041c5d4e6b06e24a3a2b03dd9cb76aa5412a5bec60041b3bbdaa9f881949280d8aad4aa07b873b4cac194b37c1a49c9b4955482c9e506ac4709faaaca090296cada5150893c234709475e4168e8c3ace16d54a01a0d0d948198cde9348900804117d440f63d028e080411b889454532c102ae082b04040855540d0cf01055410082079d60100822d7420f4520524100822f858382a84415708238202042e2b070480882b02857281184060202c1014507d69454af9a5029e080410aba81a11bf010290080410776a01f05c2902a408041037e70a3abf1d200ae9df3412402010415db07049dca4684ad3141248201044f0af100108749e001e06125150228841a802010472a2a82010457e028753498080411aba00b5592aa80e5ec41a58201047d01a00)) (PN.c 0xa99a55 (PN.w 0xb9b3e1486b28b05c0159313e12115213d10246027407f160c3c1ab1d0c8b1e8dbf9a0c80912701818975089829fcc9c511542400b83880afc5442fe86660810ac1e061a80d0087e2561126445663247f00491c0b140210e060604088e893f878b0f08f7a16a1d7b801b0a3351153f3e3e25723cba2022cc6f00de524e0618a2e6a32044c2c58453a7f2d5126150debd35400e350987a9aa868323bcb61963500e35672c47804458071314bc531bc4032b1808e112a1b10b68bc145240e3b5b0d1b568032000511c4d008dad189f1cc027829b81928d2ae814d00930440dac282c8600fbaa4b18f211c9a280640308d148b82a7088a40b8b410b3483f0581e36ac460fc3a08c4b06078f18f625154b097b3552a4c1bdc69c0c09bf2aec47082bc552be2b13024a1fd512cfc45963d9183d90df935503173997822b0482f0c91f1208c307aca88900646e66a6c47091cd5f2be2a84119e16ef15c9817a69578aa5217c6f8d548d367749918e29e707348480ab20a1624153a140f3572318aec28e2b84a825409f1541c28e4ff88940709f8acd553cf585eda42386a409591505b8e77b59581a3ac01bd15446d79615948c10e7d1b482905f6c50a15830329056f0706d2605a9aa9405a8ad3571804e220de270183e0ed4715d50210effd890300bc9ed44553f16b89265250ad4830d552035d7d518b15c105608081142ab3e72a760a402010415daa82010457e003cb3b1a60201046ae802d2931aaa8035ab018696080411f409454235a1160a78201042aea0003e80aa8a15050a0284914240a07040321018101078b0878261096010082053d55400800a8c149040208be148040208a6a204c2813522a2a51c825704158202046aa0c00) (PN.w 0xc81e3c84e07a30fe8a561a3e0a80a1e5d10116637806f2927030c53789029a01260881b5850590c01f4201361d0f073351082d800908020516d10bfa19982042b078186a03442d123462b4655307f6420155a3ab3a2c6a01c6ace588f0088b00e263828a32044c2c58453a7f2d5126150b771129c1f0f93998ba2400206908a3aa9149038ed6c346d5a00c80014db88c8b1e8dbf9a0c80912701818b0d08405d1514647950e01095fcb6204c14fe64e288aa12005c1c4052aa217367c290d65160b802b2627a722c6f100cac6023844a86c42dad8045484f44091809d01fc5830f06e6c4d50038d4261ea6aa1a0c8ef229292011b5a313e39804f053703250f7c9124e2a86d9ec694060d4944e4231c127c646aa52d7ea5ad2cfdd8ac4aa0e0fb96e6c231a6a8aee6aa900f5ea95c48230da87a6a2b04f8003835816792792a818f1080b71205c1ed0a9ac0d931718b4b060cbfa4da1183f1c5eeb5623082d18362b13024c8995068241b6e55ab0c16d6ad347092080e8de2a9f8a5658b55082baae1be2a940697e2355320b0a114942e829eb48470a5d203a2384166ec61f1206016c26238ae30be2bacd60fc2952399581a45b062f11860d20a79a41f831c443572604e68322148c29c4c4357540810ba1a24018fd8bd8d08868a24c4905212a9d3ac5511d40dde6aa9e0d44a0d5c8c5e6beaf8ae12ad7230144a2a4c84b86a82dc121b2c88708e664383649638cd548cab9219aa15026ccdb64ae082b040408a1559ee54530520100820aed28a846dd9ec14f04020855d4a2a1b3c88150040208e5455500297c5b0524100822f8554100822bf00229bccd5540177ddcd30100823574015f19ec34b040208fa04a2a3edf09201008229a880eae3ac25704158202046aa0c00))))) (PN.c 0xa66665 (PN.w 0x1a121c3e1400121c1002340c35847c10100c041c34401470800c168888a868183038604090004101f4907020a1f0500020a1a03090a12a218342a022600023e2412381f781305101f0100091406051c0810223e16403a143e380c3808180c2b842c387c482c305420147004201008602850a800a0b00840f848184a9090809200b150b1514121006880a870187028482820390050482c91652064647254292eaf52412828cc94c0c8acc4504a0b851d1837af4a08ff02551249c514a8068fe8a54481a189148c490154180edd5148b86214d1833f2aa9a0ad02281e17726656904d23191712a2683466914ac920aa2584fe291c24ec0849258e8511c39a2a63827a540abc1caa1c9409501c0702528a38a5849241056d04923e944490620f4a38c05cfe92d244d8948e361082a512a0b9f51581e298a935182b1b43c317a25501db20e4920f18e5a4d4a04a41251502f9e93420e78f452360a33a4d1b12821280c5a695e98080411aba094120a58201047d0195107ec829e080410aba8d401d820a58201047f02a820ac20102355540f441553c268c12c30941847240f020705036081a0412c0eaa4f040208c55112310550100822e89541008233aa81aa4150040208f544e04020884f0143964e02a02490402089e1480f88894051a002520402081bf60e09201550823820ac201821714ac10082205545804a14686254010082321564f043550402082ab40518b210520100820aed20100822fa885d254c1008225b803d24247040208dc4553c268c12c30941847240f020705036081a0412c0d0aa8c495504020882aa064109541056100810aaaaa0804110d540b120958201046aa9c00) (PN.c 0x801 (PN.w 0x406898fc60e1fc200c6c0461aa886858f830582088b020f040d0523e8dc1c68ecacf40c68f872001f2ac9785b02cc01aa7049901298122491f011c15021d041012101a030f3ad2a84c037a02bbe038f009d18a1a11d055f802153702f44133c1439526830d212be800caa58feac6849e4715c1452000c686c546ce521e01c1e40aa54acfe04e60678282904700dfd30e4e8b4445464e8c81f0838b03818f840e8b010b0304aa4e6880a579448151fce0ec304020ae48bad9e8f210e8a8802890c4004411c9a7e22cfa49481027cc69a301d671ad1d1817ddddaa14a20088b47180eff1f6a03008439ac706f976f4a8929e14c8d2c6012c569a48e0cec6e355490a83dc6a2540bff8ad511e77e66daa0e10558832b03ac34976ac9aa1f3acd348c545d25aa26935b3db553f420891481aa77fab2418cc2992a1596999a3524914fb136acaa9732a2d546030b0e5a384193cca32b1b0582066a051983e2471b1410626a89e351a24d1cfef0a65430c254d1ca01e20c1a5818dba65b4d0822c0a06ac8e807fa4d5120d63721aa1505f029b3f1c904292305964a562a4aafe369255636a254181c55a964e062b9dfcc7861785849206300494ca46053719da68d8ec783b534808e2146928ea967e6d9a98201044b701be7940a38201046e2260201046ae80133f4da7800220f41258201047d027020104427824a5740a48201044f0a807c10c440a90201040dfa7500204f40a58201047f02782010462a8825ec40aa0201045d12a82010450aaf883f40a402010415d9d5107c014a8080411845d15d91049e080410aba900804114d441fdad2915051de412a8201046aa258201046817cc3a340a602010422f9400) (PN.w 0x51e294f0b4a030a48057f56046611580920c9c39c004b000a58ab3a92b4d614a5a51801f3016415a0aa6908041db3041a0781bf980d91838689fc6c08513804b848f4a1e840106d492dc3202fe1ceec45ce808522a392131c4c7f18380300190d0d070b2a90481880f8403018500818702041e08813481b4be00f509b461406adcc87040f8e048a08818883048103428b3801b33425b013b004a3531260cb593f9a038522179c1ca2099a1c0671081b590e07463b070e0104800ea993eaa1827b029119abf892f0b3b018032336a671e75011d063f35110f93f951493301ca5068f1d0681c8d11e2e5d802d3312074a03492b570245286d8d2249a319f5c48d2522289575a3848f8925d50a4a0f4dc95a38c4c399fb49238f79ea6a89220ca74343f1c91fe9251f85f88920a4122a7948a88e0c56e89c49071026dbd21581878d8885158604040a9a68d82d6ccb4a185359526a89613caab444a2a77509b656369737e2d1c990dd6999381f9decf348477879386aa30081b9544562964e0026383027bb5ecfcac12c761a4031c2524b544d596a5c6ac123bf4973c4d080e14564e27a4851e9b4112465d58565aa25031724471588c377cad78904da3788ed280c3ab989a84830ee4db8d50a6910c51948c24d6d1b4903562ce568e464e62b0d200c1d14d8788e102f3156fc564f0f85f9322d500f92c48815304020823f4c040208d5d0094b7c357000ccb4824b040208fa04ea02a58c95a8126672092c100823f813810082213c0190864d58209c08081159c1c69ed04920804113c2aa08041142ab20976760a402010415daa02010445174efa640a602010422fa782010462a8ac79b4980804111ba01a4761612a0201045d11d1537ebc4a8080411845d10c35761278201042aea40201045f510eef04a60804112dc0cf28d048e080411b88900804114d441ac11a60aa8201046aa1400)))) (PN.c 0xa66665 (PN.w 0x801020505034306c2c147c64df4850f81818b028701820500854571051f05011c0d1c0703070c1609379000e02838e8e0f8702800184c7710d011e1f071508080e031802b8023a1e04260806141c040e40342084287c0404704448243838041910c800f8308880389000302880802416838800420443054000c185c641cfa41e22183e060a1018240a3829b824181064203c806c3810402c0926c860a02058f8c0e8501008085a8e90708200d031708040601080bb66220303a3c16403a021a182e1f51e47118c20ae2934a52a714560dbaf4a24182beed251539f2294c88262525a691b42c8934203514e5a98d8220d1b530609c7d7656300beb2cd18a7795b44a463c612514669a311f8f0e595318a78252992858bc878619d054443c2beb22b2abbc9114840209bdb53351892948cda50a4d0904ccd468c46932724a1b2a619121104fca94cd14dc9f95833588a4a0aef74a68c087ab4d4d2542774624a6ca4786c9c454565119f7a469d4010d6902a6080411f80c1c13c02920804113ca90a307201029008041057698080411aba009b610296080411f4050a308479238201045c8ae82884a8080410556945405f09029e080410aba945410820a802010472a258201046817e59482980804108bec0c19802a80804105d6a80804119d54e2f29d400627d04a0080411ea89c08041109e00f689307049cc9c6860d086920804113c2c618700296080411f70c61814a292080411061e08479049c080410c3e90a30613102920804113c6a80804110d5487c20958201046aa9e00) (PN.w 0x2010ca0a11ce8443095146026638800f830888038900030288080980703001c05071d1c1f0e05000309052bce61c40021022182a00060c2e331b44b1fcc024398d380d9030e0c949c87813fa1032e26851e990592089788147c14047034701c0c1c3058316549a93fad950cab2c8924a92228020d08c9adfca00970ec70082029202fac4e28238ee2e5e149cfc5d00d0176c2654b767b213b06765c528034d47300d6bc1808ae80622c2e3c020b65a5b537437466d800600017e320ed3d0d281618d7aa64a46bc06e6ca488fb6f398f0c2934a03492804ae15652524ff5d0d442276e419a49187d7cf35028298df767e520ed6aecfc7a151c4a29a2a7660ca0943e2e11a99109f1ea611488ae9664a6318121acca48d73c2d58f0d845fa4b23051faa006a636146f31ac51464193f76443c8463b0ca06c500249a101515a6ec461b1c4a006a2551d4e80d182415fcb388a6a335e824d2094c849c1a311e8af4bb4d091158251223134abc7534d491e96d66a64a20d660d28a8296681918c2309c0328181130416a8459864d2d348f4bd4759403248f0c353460473296e27a6d66c7cb27162f9e3e6a4301814f6c906143974d920da66d803271b0e241d6462c4b10a6d286e86de05aa1f89765332b1b48e96368c520839da542b283349f3656551179ccdb25150315899829e080410aba98080411aba00fb5aa60a58201047d02402010453510193dc982a8080411aa89d401f712e60a98201047e02a02010450aac97883982900804105769c08041109e0183fde60a48201044f0a4820104418784aa939829c080410c3e9e0073e992515032cb412802010472a27501da6240a80201047aa2828e210340a48201044f19400))) (PN.w 0xa9403915fc1c0510b0dc88dda208b00828384043faa1627a613043948001c600c487c6034400418341bc9e58b17bd9c88c03899b220913b40e10f190f040804020c0400122009da5165a385650c62cf4fe78405a0b6085244004cc305cac291a00b8546044464b070a812fe28740422008e219ca001b15120820080f05151f2056b51058c85830001840607058a1061d0685118e17273531e1c22d69763c3463bfa521b5bc45b69254569d34cf4ad387a48e5150c930caca81fd88888a44961f2b8ca07abf5d55a3a302345b2112d1c248f576856205e8f40d28a814926fd852340b7bdccac083df8662892506d12ded1c604b9905a315a2af77b4b1b84e2d1592821d97a31348f004b8da6a3dc8498b520110fb90c6140b11e8fd34d1b706c2b6962dd0751cd4928598b79958466b3c632b2807aa74e21586ca66d1349085caaa86a4a0758328d49470aadad928d43cef735234669fd2923844f09c71251c200e2d18a49609afae945225dae67f6544abc1f0ac940f9dddf1a39585458a810a090331941a90e030bbe65134846f1461a392f442f63522b1dcb3fae158191c588e312c791eea11a3840a24b5b919a58201046817c385c4d82980804108be900804119d4419ea3260a90201047a2240201044351033baf982a2080411a8b9d4009fbc560a90201047a0260201046ae801690d9a380019eda58496080411f406c400d49de60a90201047282882010440ae85bce8da9020104642ec1993398490080410576900804117d4406e5d2b503251941238201046e21870438db41a702010442781013d41248201044f0a1510ff8547454fd7c5201542781d59c1559a2242278201042ae9400))) (PN.w 0x101c207440806c1c1804481dc84900684808b010485018a850292a902110f1c1c14040519011f1648d21a3a1e101c0c1414060a18400a21213010119150a191e060620168d9214042a3e1c180a1a12201c068802151d201402160f020211104a320e3e0000280e2c0404221830099ba0211181704090c0c061f1208054410f870302080408888282070122e105030502010c0c05101f08085742161822023e182e281c18181849e4611025f2429286209094523640e32471820949258c1a1d2940382ad849a95a37c246200c87d28248d1ac9b50270538c964a0f48fc22925edc2948ede9c2472262eb1110c2229a935204a9649a37d3cc24a2b52821248ccbc1504d041320684572204887013c84a053922fa4746061f6769c9a37fd229222468124a383c4f234624696e1128e0c04e94130d7ae44a3008d6a4d241dd592795825b0db2b1804b60e69a967f2fa500f1de012395c9122928aa934c49436133b22b2624f91120c1221492524ac7a4565235d92231831f812310f0b92b1bb1681201582c9e928a523b94920814e42cd40984ff24a08ce0ee266900804117d4410805028e080411b88741c064b9029e080410aba9d4004cc90296080411fc092080411061e056b5029c080410c3e9d40d40236080421eb8a01f9802a008041037e7e00868298080411aba0c7a21258201047d0238201045c8edbb8a028c32a6412402010415d947064f498684567849c08041109e0c9921a48201044f09468438b24802bec221280201040d59400)) (PN.c 0xa6a955 (PN.w 0x9afe0a86806a5c78206488dc08e44d5c5048f1fd383188a84060c0242a18204e8e0c4500341e0a50090d5e7f0907072e13171c131992ba8ee4fe88ce8464402cb0282844e1fc7020d11e00019104e4e0324a59d8e0c4031bd1781049e1008010c02806b2149022c34191243151232ca967620743270626835000ba44a78c2a6928a40fd8c045646c07da4d090d5fb569a470797a49280a805240c20ade8a48ca4ca4564de09f221181084d158182256e34f4b0943b069a303df0a4b4905676c68e122beccad24684d90492313c2aa4908049cc069e5904a49c0c1ae96da58c3556a93c8db0354920e1e8674d3861ee0849a10d01c24b1b057b7a68656b2e4600d0d7e48e4c32a0a493529d2544c8693249495d441238da8c789209b4f4f48e8ce884a4f3db2127e5622b5a4f293a945150034d2e8f0ad1f8a78cacd8893d24255829a49582d42e34f488b385239b8399290806c320692900907b8cb8ad340b04f040208daae03b44814f04158402046ae280201044b783120828e080411bc8900804114d44d2c20a7820ac2010235513c1008222aba0e03a053010082157d2c10082340be13252053010082117d5a80102e2052c100823f813c1008236abb642412b040208d5d4c0402088dd00456a814f040208ba28d50062a0814f040208aa248040208bea27f01051c100823711803eb805401008208fd3c105610081142ab175210290080410576a01f16920950201080ffa60201046ae81010aaa8018f84be0021321a58201047d01c00) (PN.w 0xe4b52ccc9c195d685200f9405fc8485b33f86888398078b900cff4912150c1027470622801a0f05b562867a3c2900c2e45a0e02703035a4300a01ac852408b0d064490feb0a59d8e0c4031bd1781049e1025c9135714123c7f4e0c622a10184882ba8ee4fe88ce8464402cb0296324e1fc7020d11e00019104e4e0d5c892603a7e6d151303b8eb318036eaa2f69e5219a6eed3c8c5ab35993819bd9bc34b1806587c69e900b9cb4d386c556c21a393033d53b4d0919f44769292171f58d3c264668b1a7a49d5a73b492b08f21f69a1027baaecfcafaa2949052b99025009dce6a3652373e83a47097e41c468c221031a47081258fa68e3619ee2ed1d1842d0e9908c0bd2092060aad5452501475c4c846ef60647e4e43a534608ddc43c31ea9b249483ea246654520a9e64d241e309d41a691849743b5049f841123018cc48fb2a237e1511481945540b23051cca5469e321e5d16d201843f595a4845d48a8ac98e5a74904c2f8b18d3d2cb66765a59f9cb8e93c6037f375a49443c4e8ac6079910da79ea5d0e8a0982d78c1a5a4906baab6c9e080411155d4c4490298080410abf1aa05ec31029e080411544980804111ba06ce99029e0804117449e080411145d0cafd258201046817c7d3c412602010422fa70201046a780c28140a80201046f02b501372f40a58201047f0240201045f510a40840a38201046e2278201046d571e85b40a7820ac201023571554064dea4c040208d5d00c324824b040208fa04f041584020450aaffc3f40a402010415da80201046887c84e040a702010430f9600))) (PN.w 0xf8d0b05810f0a8d0200070e8629204e3309392d3e2f163d3b8005321a0e2e1c36182640180a2840083ba5e1b66785f024c1a0b63777f0772101e003e1c2802023a0e04111ea4644c1c24040400502800708024bb4940e0caa4078a7001afa165412243a72484f27bb4b3e197252465184a474682bf51593562a889c64729745240094424728ea7012725036c41b4b16d707d148404dee734b221b139270ca4d58928982c2149c9797422472695b45251e865e08aca827d447a34c8a5352c723644c321ce7a231c4bd850e04aee968ac68fb4944c380a1324b4a0f7e52494fb86c8ac6cf239490466a4c2473a10f294322b2c24e3d25fdd1e8e1b794a4862c011c958e3148292623d27111ecae8a4889d2a44c365f1422821756412395879e71b4a0343fe914934566492d2510804525027e12211b0fcc925880c01a8ac0c205df9a695d12228ac615a3f4948edae526670a30e475238201045c8ef698a80ad4f08690080410576980804116ba015759029c0804117c0a0a30ab20918201085d5aea80dd4829c084a04240203045559a702878ab5012f8b27006fca40201045f510510042238201046e22828ec44a6a8011354127021281090080c1154769a06af359c061f2c0009c226818e8889c0804113c096080411a05f06cd52515026c049c080411641fda521a602010422f9000))

set_option maxHeartbeats 2000000 in
private def check_chunk_26 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨-1,1,-1,1,-1,1,1,-1,-1,-1,1,1⟩]) certChunk_26 = true) :=
  ⟨by decide +kernel⟩

def certChunk_27 : PN :=
(PN.w 0x3d4dd434885809f1f09e0148637aadb201b3be1d3b0a3ebf8abf920a30ec3417f020048661340262f2a34175b38662fe2618cc4838244c1a4c6c2445d4dd201a43d4cbc9840705440101d2f359601241f86a1a70a063f870193ceeeb050b7f1a131f161a285e2c402d9ca361e1f00266c041a7632763e6ece5f2346668060001316557045f7f13f34a66244867862788e0a13001208238106c5238c042d56ac6d1d1c052c59322a503b5ecf3d2c4c472d3416e50a500c0ff53515f4906014000695ea395dffb9587120772053b75892381b043086d524a03c2dc5c8295944c85cccb07460911bc1188e3a1bdfe8b0d531253bc1ffe6aa39403b04c45cd4a2ae207c266108c02abd598952b03498fd97a158a176961470a4a01d0ff3a854429c4334fc4c0576811b883a503cbba1075c2b250ea700f624a38838fb3ab54c3815f926ee24a49ae047b312871095d2e38502bac4dfbb42a263d26825e250c06e283f6a5211c19bef44e100283ae25490841414eca775aa403275dfd450a00f956071e8983831f22666d530a410d91f38e8e019441fd1b0e00d30a965a401dfbce05d11c1442048086ea4958ac88dd91240c280c495faa4839751b2d6cd49460414814bea8e070f80272c281479fb5e86249505683668152b06055bc6efca8e8eb90b8e8c2a2513ddfd36230183f38f9f1281417a04054695148a64ba9f11874ca08452301d14328c7259a04bc73bda1e6805425e64871a104135af206920804113c29145d1165c60950201080ffa6a80a12a03389e001885505a0496080411f40a1455c4cca698080411845f0470da7a0450080420abe900804117d4435ddb4e21e70026ccaa581238201046e20a00)

set_option maxHeartbeats 2000000 in
private def check_chunk_27 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩]) certChunk_27 = true) :=
  ⟨by decide +kernel⟩

def certChunk_28 : PN :=
(PN.c 0x9a9955 (PN.c 0x969956 (PN.c 0x9a9959 (PN.c 0x999999 (PN.w 0x3424304c2c0c1480401c402816724082a102014364006102a021086040c8010044c1c140818501c4efe082800f8b848084020204040a05990b060f090c060a1f0918000a1d122a080c32220012401c101411a2847c081044347460305050104014c82020a82831006828a81028402c9050512170b0909201c0f10037a2218200404023c3e0c16040e2fa824187c28305034601c086418312688e87020f8e8486900d0d0804543914050f1a1406101f17070d0051f20630120212403e081e340a17c1a408187c18184008644c401c41a5081800103038f8e008600818376d1208c46d8dfa472b04670d694241aafa2b284960d14919d0f08ac981863dd94932f788934ac113015958ec936e87468bf854503a3004a4a0a7344501366cd2481d568b5128906e6a91d198e8249400312e80ca460626b494410f33a25230d87d249582e19ab461a07425110d3151231d6c628c40cd44a44c129a48e45d59d223010a168e636346f4d24e1e065350c0093c1a8a09caa5643a220e86a2b010476b369a020c2f74d288cc7f549c4a0f1e22520294191412874b4908a01488d897721527454b8120a582010422fa67003b082920804113c65055a293f000d8c2545476b21a70201042aaa4707b09808041169a1123211e70031b641a48201044f0a670012134900804117d4404de922700116341a38201046e21c1560b0a115028b9412682010422ea38201045c8ec5bf8490a3420212402010415da48201045987814f14c45437d212602010432f1000) (PN.w 0xc2034701c7c805408482c33868899c2289aca73fa300a602074c2114050f1a1406101f17070d0004db10a82030c88800490070405044dc4e81c24740c2030382c3c100c803eab410a00ee07efe0226dc6c7cb6432440403400341c447c7800600f2c084818307098c90008289038703d8e80c801c006c44101028481c1c6cd5406400802260e0a040c280e26dac5058a00f47c38d0789488ad0d7308e87020f8e8486900d0d08040e3028805404144c4404781c641c041571434a088134395958ed5d08938684bbebd8c8c036048ac60586ea9940005e5b5b282387741230c82eb56b4a322ff24c020c80a47261264c269440e105a1b1a7137519128b27286860144648e8c2f9c32d29202985858c00ab0ee928acc988bd958d82a52d32726b124d2719219528940052e4a59412dd4228a4a021b975a5138388b6b46298c345148c16b4291c61671e498569149dec88811a2d49a8c09e894cac9416be75a6102cfda92095b19c49401ad9f5cca48af099456567622a46200c816868c462ea13ad1c886369bda395c83817b2b2608e33e64e121d35aeca49c109e25a6959f8d9bb4e482cc42969c302d977cd3404702155941386affdb649a0804113ba256701029c0804117549c080411b554ae9bd029c082b080408d544e0402089aaa90f4c814d04020855d4ce00732493a808764a091c10082371138105610081142ab4177d238201045c8ee4906412402010415da807ccbd440a582010422faaa8048482920804117c299c052991260201045a685f14041248201044f0a70201044d154816b490550789925151670041a682010422e9200)) (PN.w 0x2700024e5a7486040ecc46864c72a278045137152570e02420250a72206d43634ce4e6e205100185eaa4408307c4800203854542844514c694ce7438feaa40da88b488dcb8138c2770b307f252e29704a2750542051106838c0f828a85060d028a04031f78b3d0d4b012a055453134801801064d0385ad2d819b3fb10106980ec56910804b34353237192176413907c8d119519868a81a21f83980bc00817e91cd8a50449587d5438d0ba0021744ae6aee4c8860e46e020c4f000e1ca1a8e4a2e8f58cac0d521b858d8d03f3df327230ffe89652444f016cc846869d39d9580da8fabb4d4a54d00f64a46368e36ca09c201d95a6100c2f9fb282128880f69a40129decd245dfd4644e0685ec0cd284a775dbd9912bd1da89480c0b465918e13baca34d470b5375a6118f458ace34d00109b12da14120789cdb24182245bd6563410dd2aca4988fcc45a500149053ff11c60114cee085246a5ec2251812003964e42837816d2cacecf0e5a58c243b7fb4d2904bc06ea240ec042b334d230468033a0e8c0ac563329282d3d8b68e4c109135344746a93f1238e83d0bfb47130404cc6563bd283dad288de682fda48c525b57b21181bf3d463c30979ab4d209974d241a39582332c710aca02cba0da5100a2c08b26201e70fc6943065fdd2cac8de8784993931283d7b6e9a080411145d1b581360a582010422fa582010446e8060f64da8a8bb00849a08041174499c044565260201045a68495eb0d84920804113c280a3da3e120a881ec5a9a38201045c8ec61d47d869008041057699c00465136900804117d4416716b61238201046e20a00)) (PN.w 0x1f181603030a03070c041306c80a83000b868d0f8c020906040599002002130f0e190c060c05170cf20a064032120a0e302c121c1263c404443018307c804c280c282875c808f8806880a8c00080c88080a690a1f0e0812020602031b040822521c2e040c1c0c080c0a3e020c238430541010304c6000107c08186c48949472fd990f0f0389472219999128c8251687868b10a30e9ba9464280149149114a2b1de552314ad01282404a91250928c14a009e981240ed649291a8f228c43702528841f48f0d8e61291d45928e56229521b1a0879d158e89c1c8948de5c95940aaf6930bd0709593146cc8ac60158e494480dd521b1825428e4da9c4a44c230928905994a2308fa5248d5e01463f0a12340478c4a4a01d0b436320e652cac168b4560619fc24a39402311861c48a440714a5175411c603cfe4524c110721d1adf12504f748528801b1544a23b08592ea80e00a48201045f0b3503a00a60a128508e2828081084078203a101b081078d5c48040208bea22c214ce00961091c1008237119880080530a0942826100f040742030101851cf8aaa00c02920804117c6caa0ac02982829081304094203a1018080c28ae744e002a1051c100823f1921460fc51c100822e47716042480402082bb400fa6108a8e62424b04020845f662010014c28250a098403c101d080c04061473c6c6846d0fc000f94849808041134279c0545279a043821248201044f0b00a4500a60201044d49a00)) (PN.w 0xc3e1c0a140800180836141430242000384400505c10347c085af0023e0c0e18020c18102a142841442834182c0c181c68287c181838c86800f8607040302080781893603030601424081c301834047c4cc8d84830f8808068c0a0c0302c2020007c583808306464202c503c8859005800a8b0e8500900285a2c112564a13e7a4744940e8887194b3a0fc25048183e22318051b51312126927250b12946c0aa484695fc9291830d8884709e48e8e5b01251a19228c460ab82231c58824a23db452827428a38c07cac8a4631b0a5126829491a0a2a9239d07611e1aa3f29400ebb8a462138d2903a11c92493116d250290c84a057958939183b0c9248cdeca51024a949110479d141396991d1a1ab2945301c4ac6023c74704813a528ac7e03450001372a4624a452967c10c498041a644382c74251c8894004928e4f43a2828059a114941ae9231ec58294462eeea2b011428d249d03d92926c472d9803a40052c504c1021080a04041472eac684f00a58201045d1e6680f3ce2a80e88849608041174096080411845f2ad20940201082afa38201045c8ee57c8290080410576a055a40256080411aaa900804117d446ee20a38201046e21a6817489a7018dc84920804113c291c105c20a38201046e29200))

set_option maxHeartbeats 2000000 in
private def check_chunk_28 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨-1,-1,-1,1,1,1,1,1,1,-1,-1,-1⟩]) certChunk_28 = true) :=
  ⟨by decide +kernel⟩

def certChunk_29 : PN :=
(PN.c 0xa6a555 (PN.c 0xa5a956 (PN.c 0x666566 (PN.c 0xaa9955 (PN.w 0x1e00060e3616080610380240123da090d0617040d0b201a052000e532820700daac2c2a845270ea40e81b021b001f001b1c1c1e1a184ad4507810a0a0c82100b02068280f2e105111f0a1804090502160600c382d01cdaaf0002f27e08300220448404d02c69fc45312c480448587ec800600828f83838408020300023368015c105948408e00791cf92cbecb0bf99bb2b15071e92af02221ba17f2716143014264d156811023c6206001e12160432402c002c10502ea10040b1a150b021f0e01020404fb100838290078387038906880007491e3030178e46c9c90e6554944e202ec4ca08e9d1249814f57712ca07e0c014560176b1dcd28704ea2b59487588ce8a0903fcb19920c07b6ccb2220b7e81159302fa99347204e985139383822b33923e31290505658fec90285a0991958190dd54329003c9f646460a097378cd890249849014bb2cf8d309ccdc644835431b22b1a0831d5630241cfaa2c9c0c1eb995a3148419133281299add118a84272132417366c92301854604b29172fc7915851e599731200d1b5d261067c388aca031b9d9a395a054423280585d4d24100956eab4a393a871149407b796320206cf61261b278d888c7efa604463181b324a0a1eb34a64e3028edc8c8c3910104504aa251221000449f565630a7dd74daa40201046cae8d3c440a582010455d240201046caec593f40a582010455da60201045be829b2b408c0201087f05807f939040a602010402fa58201046d51605a940a40201046a2cb501e89740a40201046a223820104488edc06d40a482010411fa807cac1740a602010422fa48201044b7018bbd40a38201046e21200) (PN.c 0xa69959 (PN.c 0xa6a956 (PN.c 0x9a9955 (PN.w 0xb86a4900012039f9cbd1bc07c692d030b1a21261f5b5d7859800e7d91994a8970a99060b862a01404af10d043d160d0c0049437e4580062e91691879592928fbb4009bd02860668c8417034c01cc80001fc0ded226a45e00b6207e0c5e06090002f023a12531d432f512f55808048804641679188ba88417881c8002be0040206a28e40504190c38ec0009e016002c7248a107200b62c9e0c090012f00d2aa3525511633181b07017403807362461a5e122a4200cd0026ec2a4fe46940283dcfab28254ad79868c060cd1f6d2028c5286be898064b254aca8041e6aec489a500de904cc4d0a9379506480e140d28c7060c17a599513576ec8ac8092624502becc500ca89c40494724a1c9824d46f5ced1381a6d9e2b4c1508a079ca148c4655803281f0cf46065029039602d1c60afda8d958560648db483920cb9150520d9043231f1354706302b6155a6d206015661a8854380a3eead347cda06099403058ea2ad0e0aca469448312df37ec8c7012a141a60f9b8198b2305079d7f65628196a50c7c61e35531a7a6902f2034e1f1e634869c14a7fc6f543906358e12695820f41356741c26719260201046817c6678412782010422fc88687c9940a702010410f240201046caec414040a582010455da7020104677804d9040a60201047f0258201046d5151a99518290080411a8aa01f0e4a9c60a702010430fa40201046cae83190b18296080411574a21a21625029c080410c3ca01f31721029e080410abf901f14a3ec60a702010410fa78201046ae804b7048e0013d4d2aa8076184da682010467680f64b42260201047d023820104488ec2f6240a482010411f9800) (PN.w 0xa63a865ea25eab010091008c402e20d043d160d0c0049437e45801e49917838b89958596c04011be11859508500c0011d01dfc28a46c58992f899082e0698039900003f81bd8f352829c8c02982e31f1817809e6502a0a573a1c1c0d057a956903e71601acac542e5d29920c1f479132b2686a7066544a423d32d3c70267e0e48563e18cfbcc600f33a4518a8aabe70c32703b925906400c120a2c844818f374cd67048774723a07081a7a69c50dc1c2ac9c6aded34460b2c0ca4e0a31f0ee721402bd138433b2a07845269d4a694d0a2d51cc721d8286b799b4c1f046a94661c1183a368a0905e94c9948c0de50f31815294aeb68c4c8b2ea3a29081592413845169b201f0674ce6423e110e7ad34a1cef6b58e0e516e5f32814aeba1f674720ce53c7c29a8e4488e38531786c9c70b1a305a78c18a87a321151d1e52690706b28a2b2809ef5c6540249fb44c7c543bf26da3018442f4b1c188fe58668c302821eed20704cb515a4051d9ee5b50e41827d45da40a8261b7372aaa01e202860a60201047d0278a1345090282a081284090203e201cf1261a123f8060a702010430f240201046caec1dd740a582010455da58201046d514d3b1c18290080411a8a90080411b2ba08603a60a582010455d278201046117c5c9ae18250080420abe9c08041129e1b0005029e284d14240a0a8204a1024080f88073c4f2a7020104677802bf2918298080411fc0a01f05e8fb60a702010410f9200)) (PN.w 0x5010d030b0d0b202005200707a8e367a2600a202d25eecf031003451bb25f2b10010d5e000a08101580a932444eac5a80b2e03020fe6873dea444244c1c644c246880487848ae7541e16260e260a1a3c40183c240c54c2c28087c6818581c243c2834301291c98281878403870107868e089002584eb6280130d515903264a7d28490f3390882848187820480000f001020a5c97020dc7c1d38950049fc5078316e42c6060f54175a72503e44c150a4a2623c3da6a39709dc31c1805a142762683b45d9332b265516cc698901b2c287c2b1afeb5d2513b0db8ab47051c99bb68c0e0e8a993c28284b191b690146b8adbc4482b7c4fa765231d4d2f0d180d133349a6850b1dc86d138aadc54d5a7269b45a4b29171852d769c446d9612d2088645205940f827a6bb4a0a04f923ea242382857b5d0906017821c984e44e851a472320f98e69050091a4c1c291a1f10c06443811c5a2c94624b714943e3e978ac6050a08209a711f9cb5d3231f14675569091a2559ed38ac20850e48903016ad6a144d28055a00d6140a82a5e7b28206d72d251c04c7bab4e2408ac32656063e2822c8c70152a61940a5644b1b4d3841a551413883e5fb4a48f8e03a6504b22d10acac04ebe10d958305a63c891b240201046cae883f940a582010455d175001d91dd829c080411bc296080411b5452c867e60a40201046a2a682010467683cb9249e0007f41f69aa0190fe761a60201047d023820104488ed378c40a482010411fb00003cf752d40186e347b54410c59c61a40201046a2240201046caec1695158296080411576a01f9312901f0f013061140201082af9000)) (PN.c 0x9aa955 (PN.w 0xf808505030a05038e080f808309150b201318070806050208055a123e2604220e1a023034243435b56448542c681c448044300800281c08f8988088409860809030d05052168504034087c005c384024103688888838580828080018010009069d900091f1402040102030a001c8e2204023e28022016222a40263c5146002cbce43c588c2c15e558a8b002123a0c220626403402381539e41c1c64380410041404580c80127842a32040e20161030240a4014eaa46939094992b282d6d5120707298920ce4e8a71316c2693528283a452300d4f8ac8c543f6b45251904da4d21203c1250e22216918642d494121a6c088854287146c560be4603422c4454553f84a06c2d3749a90bfc621818042f6e6500c1e0bc8d206046da65a725453d492028165819a524099048f8ad1bc938182309b32422a962942a0f73a26210b6fd250fcaed4920a3808848c07e484a4e1614c51251c6409241806a2776906c92a5291cafc8c02af76e9241d001f4904f8245387454c9088024468ac9a9b8645430844424b230f78d2e4904020896e01f71051c1008237118a081f2414e04020851f4e040208d5d014b14d50090ac824c040208fa0500f83d46814e04020855f622a0769053810082117d1c1008224477f805241008208fd2c1008236a8a1894205201008235158a88180538a08c282b2814840a0204a1022080c04083c2bba6a809608298080411fc0baa032e290080411b2ba059650496080411575a01f0474d31070b24849c08041083ec000944b500a25d41240201046a2240201046caec12d540a582010455d9a00) (PN.c 0x840000 (PN.c 0xa99955 (PN.w 0xbc7cc4444c5c443c0df0160025114a66d000a203e44969e407ae63c654c548c10ec28b41405f83600c26445c08fe3c4e3c420a02780a7c215d21911292737212b76800f7c0d0a13d1c04bf8a0d8b14a41d08a404885ee9520179cded748c4820d455585f8888690959a9190bb400cbd0c8297c8e43cec20dc48f4142e004de81e1e4e012fe282408140a000e1408091b2150b2d1f3511358080197c192be112687938297831c8201c003bf128aa90c551438dc58f40002001e00ada3434e499816a49e4c38e464d40a275d01d9403046dcaed09c91129849c3e0beb8b6c4f20079bc265006139b9ed38630a7d51a694fdf9dbb272357a151c122df468e0ac727149e49995150ca8a022a845920c02af359f1407c20da6798483e4c2f98d30e25aca50c4c4488b4d0517b9456481415004124241c34f5c867046213aa2928a87275652300b0415fc2a2410bcab6443022116acac99019d29a40c06050d911202a71713a78504a4376e0cac0c47c9499201fcf7c93c7030f83b389a7031d92460704be006925016b8a2703bc773d69e7028174ed3c28c8079bb89c140e515b842620e8f152692230228e48d1d0a78a028f25211340c80ac81a6956c01221f2d12ef6943e94e0eed34e4c54749c500e88a2da23820104488ec754640a482010411fa802010463a80973549aaa803d61458498080411f412d4005142b7b5441959d0490080411a889008041122bb07669860a482010415fa807f99aa40a80201042afa58201046d5152b19058290080411a8a90080411b2ba049d5d60a582010455d2aa817cef40a70201045f0260201046017da13640a80201040af9200) (PN.w 0x221a42566a4642ed0032f43233a5a819fca010903408243c08250d4b804bf8a0902050280038502035951171b092f003503007e09806972a20e52147230720012fc2301c964b811fc789c78841404f014fae08978f9888898b888781be02c00c018012551c1e100c08014b0c4d50218aa2871b8b1e80004003c003592904351c80f4c0d43435f0560012a14a62a460876145a0a02fc1b0108150b2d1f3511358080197c19058a10c4d3804edd268c06c85e34d033d275269503d22b34a1f0d1d4d670476ba53c5086e9e9a70f952cab34f1c31560e6500d400db8d3ce018ae49948c17ee8c3480a0b11f42e23018253c434818a519056504ac17924607cf83d138183a21232b260460b169c30627d1ed34e437d144a302626a481f0bfd25690727904906109e7c1a6948e7efeb4d1509c78f670484ca53828b92c599581909fc8a4a04466b1a7140e362932b187e381118f942488907e93c64443e0a67f0d20a035b431941202596134ca01f096a90250080420abe8e080411223b6c029208041047e90080411b2bb3bb20a582010455da6a8355374aaa021d190498080411f4096080411b545070e6660a40201046a2a502010467281ac4eaa80189f5f000a3321a8020104750240201046cae9e76840a582010455d4b5021cf240a40201046a21000)) (PN.c 0xa6a955 (PN.w 0xf6369e7c8e482a0c250024fc0b2824254394d7f1f7952480832080a8212998bf961b8f2098163b1b3d1c3de9fc8c111d150c9d79b1818990472a4fedaac265862c854900ea00226c4224567f2e7538590f054a1f360a4050e073f8e1692318d021d06160910094dfcc82dc89508787814f8003e4a8103f85318c289510040c021baca8bc24a9dc8574c601c80e002438ed4b2baac87007e1c7c3c0098000c632169e5017a306a427030737ebde15819529c3b4f18086897ae241c95170940a2f715cda60f8cf030b4e0a176b5db6149193e00bb29000585319a250507697aeb0a09024e289a303cd6762b38246cbe914030e30061114070b16de9a68305d87fb2803aec0f169e981084ab74480a19beca462694b531bc34f230a2e204e261c7044e8e0ac18a3119c91909fa9346202fda98f0c08e22bb231c6ca6d279114708c32a2420b6156323039173cd340d4558499c107779240698adb26564d464176d3062128e7d9514dfdfa9386012fc6f3848301032c9544f000eadbf4e27a5086c5b21134aca000a19413201dcab4c03068c746480a22ce9ace499400f452516f343cd3cac2bf136f830060d10eefc2918b08a56690301e41f5c4500a18d64d06261397d745b6a9008041122bb0f8ee160a482010415fa807c3389918250080420abea00804119de0de2110298080411fc096080411b545112b5760a40201046a2e407c16113982a008041043e9c080411941f04fcad60a802010430fa3820104488ecde6b40a482010411fcb500df2a95ed510376b41240201046a22aa808ce775ab800e60d41260201047d01200) (PN.w 0x84a8729afe3ef2a4901064101704649c6e006521c93c4c4cb43424ca9bf9905b912a10f0f029f003d4101237f481d301b0f134e0f483212f6369e7c8e482a0c250024fc0a25fc8c111d150c9d79b1818993fecbfb6ab099618b2152403a800ab515b0f3718050c31001380027242d2186814fe829ad6d4b8209c184944d4520144491478506034586df40ae899a8e0288178087c001bc0ac960037f2a0b3a4b160511020940d2a662fe586e3c826058ec6cf5c884bc24a9dc8574c601c80e0025b7097bf908600029629370fb30287b924567f2e7538590f054a1f3646a2a040fe14c630a2544010300808afa1c0e7f1c2d24631a043a0c2c69224930e05d5045230442dfcd3d2a9e58bd930e376e49340c250871a70c05cfe534f2329202569414ee9860c9880aeec49e984055b2d3060370d15a7054def7134d2b07ca96652002b79d6c600c56b975920c2352e532703197eef6560619ed0ad202a4c7449a30389e05cb280313e16d6903139700ccac1c21673da683715429307ebae044e460b12baca8005985d9941309815934f00048e2dba1203064f6bb231892ef5279423956fb220711cf3d6524608c692d286107d14525024f994cac98581985940322dbf1b4caaa0364bd029c0804117c09008041122bb670a1029208041057e96080411b54589ca10290080411a8aa0080411821f067b9029408041063ea01f5021d0250080420abe920804115dc0f2f289a029c21280201046f023820104488ec6c9c40a482010411fab8003cca49aa0d27590498080411f412d400537507b544ef321240201046a21200)))))) (PN.w 0x114171a091c11131720170726723e1a1618000c0c060238004118030301150b070f201a05180e0b0208122a380818202e1e0c224018c414543c1c000c245840085880a508f8c838002028102020f080b065907090f0f150d1920200c2010480f83810385848186090b090711c104200b0e13140d090b0c1b050c4240221200080e0004082a1c0414a40c04341800300c20100c0480364810d0d8f0b8d068b8b900f82f0010344c18743c08005018388011482090f890d8b0e80818c05820439151f03011a00080802080e200b122202021226060a34380a244010e4280c7c382c403c18100800703348d810d800f800d8e0e0f0d0c15192490506b4e2460708b7915851d3008a09053f1452502a2a218000477d25052633c9287c33a149403b0e47c6015ad4564c0b0e2270308dc9241b0799483ce024160a41481835d690d0302d7688c557309580914308806097c920c10d14880188ea34541426702291810ba5219502e930152c1a48a28b010520100823515403ea66414b04020855f630c12011c040210eba630c14014b14250a1205048101c080684061478e248201044b700490828e080411b888e080411223b04c20a482010411fa6a815388230080421fc1b544b7232d4078f21240201046a2415107c8e85147f4955114080000d322258201042a2a40201046caec73c8248080421576c6181c0296284a0c238a0a41048101d040e04071474f1600)) (PN.c 0x99999a (PN.w 0x100a0883878c0c8005838783895118060e120a00121f130f171920f224162a183212160a3c2a38400a044054342040142044407c4083402e140e1c3e0a1e1c1c401c0214846c086c007c006c7070786860a848c84828f0a01870c82900080f8058607c505c606c2c3c403c342fc880a0d82088f0f830a8808838d011306070605060b0a032003032c72261a1402400224060a0c020c2064101c5c801008045c0808184050c8c271b347244346b047060c98920c0837686c285748490115b5fa48183c601140e04911b1aa7925650102522a235d62400c220ba4a085ffed1500023c88a4604b76452502bc124a1b0471115131bc9481aa97240061cd9a2b0638105118e134918040a671158183428920a0591044c34d384881c41a145048149ea2703076b9230388bd28981033d844c0e0d6ea221c3e924c101b6c244a01f42820a58201042afaaa82800918201085d5a40201046caeca4882480804215772d40dd23b54436621240201046a226a815788230080421fc184545851510cc8a00001d0a115069095150d848a96080410aa88e080411223b0d820a482010411f8e00) (PN.c 0xaa9955 (PN.c 0x999959 (PN.w 0x64ec4c00a50c3c4e0035f0e852e899a3899480880391c005be028f060c21b203d0e00802d1000030000010697ac6fe2a0a1ade32106cbc6cbcc0a57fc0c7534848c51249c49f84200b0515df5bf8e9707858c9f3405b5058807b7e537d432e05523942720780050610f90268e165a9c420e3aec1f001e6816e3dac8d0444ac4d0c4c0e000e00e23a3f5dae0a35870e0d3f810500850482a821b63256c35212b800c0212001a71459162d84402d2890028006001d05b0dcb18905020d05d4734987282067028985613bc428c74d899a594458d850703ad5f0c81081c35d9185031a584c152307c856511a149126a2c9450ac4412d1b5e12918d33c8bb690a08f506ec8f88a317ea3a4c0a0d135d3e1915026063b4d3215279169456312e48dd94aca03de09a012a3149fa5bc130ac6030d3f10d6a31e92a9c92020c47a9eecea610085a74258d271b4bbe592a230007564c21060002f4f2e90e9581bc30f02b0a46013beb2942a51184693a2a2d482b1b0bd4128a564df1b924bc2b1a0bd1fdb1ca4013e0b17acc8a457307da51902aa1db4a09460e1c7a23135f4c6f32b1c0b32460dea4010144c7e3cd4a4a02865b7dbaa61404cb3d26ed272121b7116a241b0eac9032824ef0c5026118c0333a20c255aa01f0e73e47e02980804108be90080411b2ab08caed60a5820104555cb500729195580a40201046a2260201045be806ef792f8aaa0ede2e4610c0201087f0258201046d550e02307980a40201046aa23820104488ec1fdb1bf8a01f26ba6d612482010411fa0514a0e44801d34b452c154242ee5869a080410aba920804112dc0192f0016028e080411b889008041122bb0de7ed62029208041057f601f369309022807c152f6dd812602010402f9400) (PN.w 0x1fc541435bc6420d978d979809d844fa865c0aa47284e40f000a0c0cbca401c2e7f00101671147b102f07415162d84402d2890028006001d26064ec4c00a50c3c4e0035f0e852b84fe3a5c1e16327cd016d41620272c2192e7380732c6f66096a0b361b3d10c9e0681bf9707800001808202fb488d0444ac4d0c4c0e000e00e0d6364407a1c01005a2000060000020a8721494120a7402ca4a01511cc0894646d33a3d277f7511f0c2cf38928ac45205c48460fb1fe5cd28f55349f8c0301a860002b0f7c887030ae7ca482b0b9421d61c94a5a4a920602fb3fd948c351f86b2b1c04e2ca3e139088db1d328233077786564d6c58eec98713f6ae1a3149f34c8ac6031559a4898500b89f1b4271b1f147068c7a9e65202055291e48984012c38a442b2820760d6560656e978cc884518a511826eb31f0ac6822d63cb898642aeba2b11ccf4246463182f53ad20d82aa447a3010892200805e7f11219020420488c6948afd5a41471583ab4c2b0794d7aa1b133000e934f528c94911f2fc235b2d40145c0f60a40201046a22807c271540a602010406fd807c92c2f5a807ec955412602010402fa60201045be80330291ab50010d9158430080421fc09a080411145db93352807c15148984980804108beaaa008515029a0804117451aa0104b7e6aaa00712d049a08041154496080411b5541a7b4960a40201046aa2402010448aec20e6b1829208041057e920804112dc00cbcc560a38201046e223820104488ef7daa40a482010411f9600)) (PN.c 0x9aa955 (PN.c 0xaa6555 (PN.c 0x6666a5 (PN.c 0x999959 (PN.w 0xda600049ea822c022bb2bb484baa9a419d485ac71fda051b9c9e874b24d25afe4820a2382cf450acc01d7c259163d083a3804207f4e031504c2c648e6109e54a7001d00243c10702227f0a1b1e30001d7905666c0dd6d3f8fb68a04028c2200202723725969146d24071211780380171117d21381fb60892af80a3c01d9307025f49f50dfcb1396d603da00de1d0587d4ea4ec628782e5c322a2300fc11d9216480c0b4a2f244d1827202b6903008d939ac483f3f5f1230182fb5c530ac60899081940e03903c34f1bcccbb769c501d1d24ca0916ad7e1a6a30696d2b481bbba58a64e360a74d4c8c1bd7dced8d8c274107b221ca5689269402320d0b11d1b75564904692a052ca464119f48c50f313a4d1b0f85642e260326a24ab49030cd8d5920c8c0f9016b4f2a4d2daa6925023e948d411823f80da314fb7e68a4a1286f41a41110250b3482a7e1f25648303e39a6d282043c6e0b8560c7e3abdd4462610b11a67e387c4524f03267acd630082a55d8d20a016d3d21898301ee966ca46056bd51a40426e3d6e7134a874912da2149a7aa8ac0c506503588c0e23e7c0d3ca3dfded19484053d6e6f18a3820104488ec8b9f40a482010411fa807ffc3840a68201042afa40201046caec572940a582010455da68201046af801142ad8298080411fc096080411b55411ab1060a40201046aa2b802f92449a080411aba019a03461260201047d02402010448aecabfb40a482010415fab801796940a40201047aa240201046caad9cda40a5820104555a4020104482ec2997c9829c08041017e9e080411b55c09d3d060a40201046ae2807c1bb50d829c08041037e9e080411055c195d1f6a0557e821280201042aea60201046817c3f48f5829a0804108be9c0804112f401901e560a40201047a21e00) (PN.w 0xa21cae20721e4b00dcf41616f3a4cc213490745c10ea00f0241786cb48a3692038908bc01c00b888f5ea8b4ac74bc5444940c241601f8294d4c648e6109e54a7001d00243cb344ecc50468792d0066005531204c8bea1bf96272dac07b401bc3a0c63a8d8b070c5fce9f4a020982c0c31864d20cea42d638fed028dce4f442c022d17490113051321031b748015261008282840b9385034001020087d9e9442534a5bc3d7d11e90201e82181430f4a8aabf4905075854aca4a09e5c5d980c2d4469240c379a50089a361ba3c184463d1d515241199dc5d3201881c351183604823b4c034e10f9690368d0c96d180c1a805f187a0c141426cf49616c948c33143933f211b261269f822bafb4626398d686560622aca06c47182d59596560c9794f084481804a2e2e62401f856cfb441831cc9148404b06aa712820541220084830debe12d28a05e4a59918c0d9f7132e189e6f51e89869fa92021472a44f87e40a4f2a4d280691bc67a443ceca489a080411abe0065ad460a60201047f0260201046817c2fe40d829a0804108be9e080411b55c16479e60a40201046ae258201046d5503ab7d18290080411aa89008041122bb7dfed029208041057e9008041120bb1154b860a702010405fc6a801b997d82a00804115448e080411223b221d12807cba75412482010411fa70201044bd004ab50d8290080411e88a5440525d4b500bc5941240201046a22802010445574474865829a080410abeaaa00b188569a080411aba0156e4b61260201047d01800)) (PN.w 0x220e02143c1e400e0802020a1f847c2c0c0c285c401070048050360808a01058f860f90028c0484b207c300414102014705c580817c0360436003e003638383c3431100a090e080c151a1f1a1704010f923e163a0800120c103c0c3c402f244000507474207c201004403b6022103e2006100610042402081e84500c802c0834282c40540c245448b8702828a800890010e0201884101091107110417000c061e201472242434163e0c2e080c000a1e1aa420147c104c284400382020581908d820f850082028b000f00026801c340c24142c0c0c601c80784d4904d1b253c5240c0ba7a88c186c8a49a502526a4808fbb391494073da8ac0d5ef8492362365240c7290456553464906027ea45231da04ac1b71e843006673a248282bccd271402a86918990f0a40d830129286c9289103f7d9462989e29a1028ad24621d5429a2df2a528207c914302cd984a090402946d203e57a414d04020855fdaa205e196a0112909201008235113c100822754620052c100822aad20100822417664a414e0402080bf4e04020897a036f90520100823d113010082340be6a05403fb8093410082117d2c1008236aa8e104148040208d5447040208911d853905241008208fd3c10082355460ac414d28240a0a420481022080c080614751a402010448aec410829208041057fa01f2042a41c058212682010420fa151030841c112296080411355411c21a78201042ae268201046ae813148298080411f409a080411abe018820a60201047f01c00)) (PN.w 0x1c043c581c44203480181008c6483090e890f830982840300012ce91f0b0d0d07050f2010201a180431d0100100c8100800800048102993111010d080309050c0020020128c202242a18262432201e401e167544306034046c807c303c18240f7708184858681828482000490103901081603031f0c170808010003052890309100a8486068d0d87098f9e390d110d05080b04010c051e20055d5078601818a820990050f01838ea91b021b001f001b1c1c1e1a18d5621e322802402a40023c0004051be43c2c2c340c141c303000808095080078d860701850b80888b101b3107090305050b020220071414066cd00820f8109830a800002090c47e124544c1c04a800647e44230508520a335a4438361320a230604e96565048a34122b03bedcd118c148948880c188185a483dbf14934202066a1a310884bc9282021848d948c286c49346c181779a40c68af88ac1871e8399494716a68702252ba44830a8fe22a0989219159502527e346297e909250db252086c185510490105dd78ecda40201046caec127240a582010455da68201046af831488298080411fc098080411a05f05751029a0804108be96080411b554166cd0290080411aa89008041122bbd7920a482010415fcb5004c8c40a40201046a223820104488ec5f0829208041047e9e005bb29aa0f7f29a080411aba00d5f90698080411f40901f0c065029a080410abe8e00e8939d40f5e2800029e3f00017b22270201047a01400)) (PN.c 0xaa9555 (PN.w 0x11782409fc9cf419c810783ef6054aefe444e9ca2a8209c1cb0bce7602385548005665807d3a771e0a04736c656ee6436ec7f00021e0c02552cbaa2d2a1b0b612b3b268022482a12665041e39a23f992688a006911e5d6128d478341d54bcc49a00913899a7497292a9f1fc02c83a6829889851c46b2a8019133f4059303f325d67404a51280bf9f269c2a80240230391beb293459fcc164c18cc930d171b81e0a29ac870218888c0ec00fbe0d83febe2921b104e8f6018c25ac15350dfae347a5ac65c4e382e029c04b901596621c3836b103aacac0c1010943c6948c11fd9901120f49ac9fd918c08b52d2313530d19db6f898900d7218741c112635026903040e75e4c48284840ed3a26a525ac51a70ac1d49a5608852512638fbec4a1b1935d3ca14004c14cab28241c629a0e14108406de3b0ac704eb8a7089c22087becb448195f473964c0e0b6189b4490704bc5a820d80859011ff0f47013a65da40d83b640591186f082681a51590d2264b12820b972917894462b9f9a844e2b487548562404057517f54d260406b1e066158c108f1e1b1188414e08ab890062bbecf542b2a2357525e118e1b331832826faf2726544c278aecc980cd93b41a8460e71888b244d293cd0beae118d037216b482b40bf469e250c9a5560324180f15b15a118186537369118f4572ad1a601a380413d18a48201044b7001f9231828e080411b88aaa06cf4d240201046caae11b68d849608041155698080411505f4ba8e160a702010403fa2a83abc0f1a2683757741260201047d02a702415c49aa05d0d7761268201045f06d510c3f352d40079e95320490080411a888e080411223b126d2f60a482010411fa407ec41619a807cb0e51d8450080420abe96080411b554f6685d60a40201046aa1200) (PN.w 0x268b3f982c983199261a2e373139046007027f27470a720626116292b21c086222303b003ef8360ed5e4e1552001599601f4e9dc782aa5ca54020992eb239859b839a9f8253c8b4a86c2d84acec9a008920aa8009e96b197138e0b80a7012e402af12e52553e3f8059074d053113edf24a02fe7c9a70aa009008c0e5d0853d8800b5f4354e0111d0084c818841e39a23f992688a006911e35413b3b774a134817021a0846800ca23120608a8d35a41e8c6a2918459b5e4460e48f056d20201e387708920e359c86d28ac913645948c0beba43290828224d69a9897c98cc981c3301019412068d2432318069ce1690503cda6ed20acd06165a6a515885f32b280fcdbf652076a46228261c461118e32b1e934a477c251a31e8341c8704478ff456300adde8c980c8934bda6240335a734c03364c526504208399ad206c2c0971a30d82a935b4803fdbb1158e09bff0323030fe61f65250b3c9d4d288c27ed4d95950f914934a1b13c9d964830201c74cf470fec9581c54a4e31c1b5fe212504253eccb4819176c92310f09e0962407e8cfd40940201082afcb50014c68d8290080411a8890080411b2bb39f20a582010455da2a03674a48201046760173ca34001dde41a70201047c02aa81008040a68201045f0258201046d5522d4040a40201046aa2402010448aed6e0829208041057e920804112dc037620a38201046e2240201046caad72cb40a58201045559ea81947848aa03ea992380015e041a60201047d01400)))))) (PN.c 0x9aa955 (PN.c 0x99995a (PN.w 0x160a7f385532650e122a203a2232fe824a0e1c6250647050f0d8154574846d0da4857df0e98a01a82189b210788bf82ba8b1a0800838e997f290e39175d0a4a6a2c7e60a43aa58d2e810582c000b724227418c04384c65b47842003dc922102a1d009e00823030201e0c4e598474788cb5e421fda91988707049897a6bf9900b811a530b4142630051f9483b0e9246215764907faa65246c161fdda4147b4de8a86105ba4460a0c251eca46c3e444920c0856a6d1898e4cc4525084f32480805722e690300fcddccac0c1a4a7da40dca8749252095a5456540c2221c1b1888d1491443ea924adb90745048b47c22418cd7e115130bb0c86c1411f60192113dbc88906ce48c4908ce19fa492207216a68c0008ad64d249ab0f84943609f97ad20881243cda4a31ff3e888709c7548948a80c64148040208d54520e2c0148040208d5c4b040208d551c6390528a09028290812040882030201851d46901f93e20a50201042afcb500722140a40201046a229073754829408041083e94080411abe01c0890292080411fc0a45454820a502010422fa402010448aec38e2409482010815f9507010cc4854442921258201042ae2807c100b40a502010428fa7800112449d40fbd21248201047e01800) (PN.w 0xb06805906411218180903271720d1b210788bf82ba8b1a0800838ff809451c04f414a88e011de0b0b9d1c8b053f9c2a9932870915101d04ea09f494685461bd403158560158226441276003e14783280fe8018240eb422f4d7f320170234a6168284ce1326c680a36fe0ef6401c2818001afb2000a804f064b1808162504230d6d10a87402780208c0c080783139124e874788cb5e421fda919887070aee74e65624622ebe207cd03d00bc0e94a4b010c15135d180c8009523aa252ba423686d242bef874c500d415cc216247f34633069162e320628276753fa09283871894191c143c360a93c882495d62661b2922745b626360a13d4ddb429287da19469244150068ec4818090d9ef2230003521b49120fc4859c1a40d96176933f1e1ab9d248d8438aafb1106c15b94908d5c35fccac0c50538f3844385203a6ca46c4cb4a99182844f971f0a860498a85a41f2e13292519b02659a49302288587118990df70da40408c79f4512088158f60589290d5485cc908aaa5f35a411addd18b3f29113e0867e480f7690ca898a7e691a31fbd26e8aca88c6259941241e87934918b3ae28638366bc044d20a01688d238920d3506daca4619829b5920c7c6c5bb4a1b0879dfe21f9517ddc94aaa807b8240a58201045d1a407c1f3a9d8294080410abf2d4025a39260a40201046a22807f319b40a502010428fa402010448aec67fe61825208042057ea41c07d01360a502010420fa91508da540a502010422fa50201046af80b49efd8292080411fc090080411b2bb09aa5029608041157696080411b55c0c28c860a40201046ae240201046caac350540a5820104555a750162f749e000a0aae61248201047e01800)) (PN.w 0x70902800f840d8200040005b8a115170a051e0f200006010a10a3a23e02041e0e120a3824182c200d5ca1b091f0c0103050c10181020e8821c0c3e2432143a040c0c0c180972a151257296a0a1d4e26027f3c0c0789830010028f04828300832c3903031f14020a03020002021674220e003e0432103e3024202434082c208081f10130e15060804000e90d23e060412161a062020343018bd447c04082c1c1c146028604029664900781018202810b8305800121310f0f06021c072009010000067de28cfe1a0824b04e6032243812481e9036b56522b06173b8b690560a7fb0ca4a2377449256d1fba48440460113120e0c688470305c45048fae5a220552b28c01930e22b033695d130e0eb268a489b9a9444382791a2a007b219161421112a264af691f94d6f123050854fe6504e39eba2422508a9118e82998920a01c4875a4118ea82918a5130c492440c897ec906d13d64460ccce5249182fea52411483b889062cb16492906c1d2491b05977664e36db022270388109240c02f19e3462d63b29980001c64149040208dc04d501b09048c100842ead95000964149040208fc148040208915d87ccc81290402102bf611403a10528100822fa18382144414a040208be160004e25a804d0a2092010082351148a8a504148040208d544ea003d1e99c004764249040208fc04a2a13a1480f85e5a822804021055f2d5046f144d005b944e00ee945500285c844a040208be04d50039428149040208fe048040208d95dca510490100842aed28100823683f67a41491424140a420501027081208061460f9c00)))

set_option maxHeartbeats 2000000 in
private def check_chunk_29 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,-1,1,1⟩]) certChunk_29 = true) :=
  ⟨by decide +kernel⟩

def certChunk_30 : PN :=
(PN.c 0x999959 (PN.c 0x6666a5 (PN.c 0x9a9959 (PN.c 0xaa9955 (PN.w 0x163f9511ad18ac189b97921706b112172e7f156f02327c220b2311f250fe480ca466ac866672887c11243dfc3ca4f08cf80c841d7170888b19f3295ba9c3cbf1c4010130e7109080c05077d080580011207176252be32fe3ece16b8d8a4889068c48420099ca5646d3200f8283c804a6c53000e080e5a083a2c2c0bc44a4a31f290898682d7748c309ad6a2b1626ba90e840283ffb1b1a081cd0d8082e6193461b52225258d82d84b31d1906bd5238b3f75086012712a4923708302230c32375230306b5d7b463fc4c24c02b674a290110e8d0e0d8ea548aca17c5148e060a1f6ed2410f5c84380d6fca2291cee02560625db3ed1c6d5a1d49654386ea291d391e923040d1cd4328191ff810e0b025ee91858d13848830af64aca9d4d545637f0ec2490830f52e68c5420242472a25ee5140c3941086c624ec744418364aa5296080411045c054c102980804108ba980804110ba20c9890296080411746901f1a420a482010409fa482010457f00645c408c0201087f05407c458e40a482010401fa01541246480003393601f08fd1069a0804100be96080411055c14c69281558d88494080410aba90550bd20a48201040bf9000) (PN.c 0x56999a (PN.w 0xcfe0c76942a98062a0a5c6d4d7822b71297f18081e420a3e3644a611101ad842c833f891839161111026e323117f0d79100b0e380a36484e061151636fe2eb618121c74186cbcb0fd00210091602117f0d0162021208be1e909158f3d8fbc8a9c401b04028226c4b1a0b2400197f15015c011a082c64514af8cbf8fb385ae36292224041568342010848dfca47a00905018499a420b634765cfe60167c12604808b990d75c16c05fcd1fdc0e9c0100417e5c19c921698a1aaa0a340240c07371e2808aca0c82c116dfd0d9160302a48e1b0145545a661106040c066d0ac0e4a05b318563650f476b4241805167fc6230404b56b0dc51d19f1121158b1f52b42106c60c8d6baa83a08cd505ed2c58a1b063f896365bedf93c4606044312da7a9210187427b69524a22790cda3223c4648a0946e49ada30b02a7b335060234cad2c783a1287d02ab4462a04e345ea0c0202a99a690fc701c79f58e0d889dfe3309091b2b14523a138d64442818d79ad7656506121ff344618177f15b224820e440cb491b33a2f39a24a30cf70e3471b0d252c860c831d9af49b0ac1bb8bef2788e0726ad469c4903876638da231f83dd7ab281908ce046224953c4849340c6f8f54788852176672c74203b7427b8922c191062c444181b534968e2c45dee4f43f0121c07568c365771979c1803409b4b64c18969432d92482010457f00188e22f80a68201047f0280aca22040a482010401fa68201046817d793a4982980804108be980804110ba20417d012029608041174698080411aba2e15ed029a080411f4498080411aba03bcf0760a68201047d02807c2386b5829208041027e96080411055c066570120294080410abaae000af3f06a454048848612702010472a268201045417c1170bb080a482010403f9400) (PN.w 0x9158f3d8fbc8a9c401b040289d91b7f175b0c090e3a0c365e582802bae0b602fe68fee074e008023324e490b4c50d55051a0120603aa052be32fe3ece16b8d8a4889024e4682c900065fc540570046820770abb32aa43e8f3fa514251d1302b90e922c570d2281879dc5140c828468ac6f7f9143631b86ea44292012483058f724b2a5edb92381844aa7b46081e9a2c64602319ba44263d328c3075c1a4716a3955158309d698349082bc6ac6928c14c0a490430c15148e82f0e8641b43b248c7e38447410b65548c88bae4aca36acd48c2c1e3ba4606121e0963836793a24b1b9ac592394292969246f1c454301014e61ed186e880447e02088c21b0104f42269206236396cac5bdbbb4560610db74d1c6cb1b943a120f6288c883023954962cd756252920804115fc019375029a080411fc09c0804110e5436b20a61412d4056782908130207410362018081078e554d040208d02f8533c814c04020845f4b04020882ae0ba78814a04020855d50158e014904020803f4c04020885d1077aa814b040208ba34d040208a82f8839c814904020807f4c2825a80acf0521026040e8206c40301020f101aa556280a3f72281a150d21a70201040d59000))) (PN.w 0x12141a340440020a3a0208080fd22011f001f04050612030a10128cb21040101c0a140e120c0e2a320c59a0b080f200000010b00010a0af8028903828f870f8d0a0d04818581c8004c185c107c281050083020397e43a24360c3e083e38403c141c0f51a0315081f021f0a0a1404100ae0122a28260836042e28402c020c91a464340c245c5c1080484070405fc8887078408878686100803022cd11b021f080f0213121018101a813231246c11e8819f8e06b149083d6b436920831d9a4c444912565448d3249464f82d158b4083292cab0678456062a9af8ca4a1fa4a38182b62eb1d180c9392311083be91c58fc074463126a4a4b1b04d02566c504cc4602035ff5da30d8e240930ff07c940c7969a8dca0b348e030410613231d0a8911f8ed5291b01fa08922140b611b18f59e5230b35b56918209c10f58e0d84eb4924fd8f0a38d820de1b1d0805436868c0c14eb2ec987202ca31f824828a40424d415a39507fe088830c308d0c0f97091cfd134a3120468c96315102808298284914230a0a0204c101b080c0807147a6305145e4a41548cca58201044157080fb41a50201042aea482010457f00611e408c0201087f02502010442a899dc829608041154698080411545d1a920a49411850501026080c0c051423ea428d454b268380aaa0047d50696080411746901f1d620a482010409fd407c502540a482010401fa502010462a8828096a80a70a2a802ba141a60201045d11200)) (PN.w 0x262218401e0a082e3024080026c4301424140c24501038040c7ff0062a103e043e141428082014195da11090513111b05142014161004f8d0005820f8280008e050702804eb91d121f011b0c1f1e16200a0e13521e36221a14061014020c3040fc244c181c1c546414408040281247c888201808a8f82840f070b030e790f1911040e070e0307011a2005965048f87828702860103810b1057410b100d0f190e1b20121c050109529038f8007890b8b0100828c0b51490017061d001f0a0c120a0808fa7238dc9833c8e031823089018d3d4484565a04742331af48c7aae4518203f16a9a491bfdc09185cdd5f46230fe052420d4f0eda30c03906898706ee945005621fa461b5e19d230b5c9c689868502e4523a10fc22b1bbcc24631294b24644040611f15832a086c62cada48c44a1f82221c16195158b58c869246c1419599106159068a064d39b490321e6724904d9759140c1e692b2888875158185174a34a1d08fb124a3559f891c6c119cd1a39fcc714716bbd050e8497130918d9d8c910c842c4890781fc149674b305624684181340918201085d5a58201044ea8d01ca828dcd0849228461413040902044101a080c040728555a482010457f00869d408c0201087f021070106548454089ed1c1559348694080410abac0001bb3501f11871240ac764869208041007ea9a053820910201085f1a407c206a40a50201042afa1070122d49228461413040902044101a080c0407284d550220941258201042ae1000)) (PN.w 0x3468344074487c5028580004be0828a890d840b900304068b0152c9071f000f1217160201051816067390b898982830082070285100e0216482028304c3c40743c243c80404ac818a01028f8289890f0a03869da1201f030f1d040e1a1103090c2c058e818c808f87060a060c0b022828041c287c246c0048683020042dd541e3c262c3e3c3a3004280a020e37a147e4ff4051830529148c448b532352309227e2a2264901a181243a0809ab249460406bb68c2e9cbf2221a04238b3aafc888601f904665068e508a23689f8f8c5929287e04115818a35b53461b0e2011a94065149040513a4660309c85181015c23da31fd1b91c1b05e9d130e07e268fc964809d116611c6d5c334924619382473f06d1523141b0628ac597eb247e300af52220c09b25248d9a9088a4903d897915408c619a914523a27e92460806a112692105d02e2caca8424e48c2d8f88a56920804115fc019c550230080421fc094504914230a0aca050201b080c08072848aad21c8294284914230a0a020301017080c282af4a28248a11850565026100d8406040394243560f1a2052850922846141404060202e10185035eaaa014420a50201045d1b26806688294080411754a0a304fd1029408041154694284914230a0a0404c1018100c288dd07b090528100822e8988a9280528a092284614159409840361018100e50e548d50054c0814a040208aa24a040208daae03c7c814a14248a1185050201b080c0806146ae5407c34f340a482010401fb007c51082920804102fea01f19020a48201040dfa50201046d57624c8256080411abaa01f074b52502010445574305641140201082af9e00))

set_option maxHeartbeats 2000000 in
private def check_chunk_30 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩, ⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩]) certChunk_30 = true) :=
  ⟨by decide +kernel⟩

def certChunk_31 : PN :=
(PN.c 0xa95695 (PN.c 0x99995a (PN.w 0x1f011f060510070a0c161212a792300a00103e060c0a161c081467e47c105c145c34085068687838149941e162a40201c381a120200240832a03030111131506181604200c05fad038586080f81030881860486159907080d0c0811201502080109890226261a1202021814241440394bc44238304abacb4a2b0a4db868c682d649018229725a525059100b4a1a4aa89239207ff09191411c448c1014872ed309600d8450501283a2825839d1261d065208a89c4c4d48c189b7a24628e8809230da48848ac60131fb99594051bd5b2b0c699f123129356691910b989591872a091c58150405a40b196b893099b86a4302c5eb32481e152a92623a518e92922956144a489a99a2b0613a59469010111af8d1819ac0c48c26902c24a215afc5158285aabfb28062bc81140b08a4691ca83dc9494501be4ecca4609d784564b3171a3b2b62129438092624d18acc92a4563655e82262445cfd158e87bd487870a0c8f5001abd20524100823f012810082243c62503a052c10082079d83821364146141404060201c101051b929544058692407c250741260201042afa2a80113b40a48201047f07c0023b89507236c8498080410ab8841c0e895258a118a0565022080c040582031e24c3410ff2092810082187928380cd0a3aa204a50824c04020855d4d5019990488100842f8d8c31b80531109438470c23140ac704e18242c0e0a060b04bc3ae12810082253c3416414b1423140aca0441018080b04063c4f29600) (PN.c 0x999959 (PN.c 0x9a9659 (PN.w 0xde60fe00865c4ea0ccb434592304182c3064107c300058245818dcda418461cfe38b82a5806263e38e464742074300c8034780c580820334e408280c0a3e0c3e3006281e16393621b051f0804080c0e0e0e101254dad048481888081808c050010081c61486400641034342038805040383bd94400e0c081e0a3a18161e023c49440994d0a0dc39fc11a5a8b8b1700012084002121c0002000404098fa0201061d171b0d10200c16061dcd535060e12afa5b294c01a87a90a495c6a261f7f1569200006213545d2391ca0403748e541cd88cd1d10b47549c555a80246280661896300820511ac90743b8749c11a7fcc6d306c2c79619284186714b471b1384ba6440891aa04c8821bc7848c4418852ed2461983e494360a369ed10ad7ddf4560cc34f0ad1876315a49c34110da4a1a08a7b8656502f3df0d1c18b25439950c5d1a291818fa62f98c067d3048ac0e24c8a5a5952ddf08886a0fd4430102171bcd185bd3a349851dc3324a283fdf5f69610358700d2894132721a501a137d934a1d0b3b5868c8859c22231a0c5e925223f9169381112e4b5950284c3d8b2b1d05d70e69446c4142461b04ef4d648023f3cdccac6c238ead9412865e9d34a1e273212615194bd6349220cd3b76cd301008220ab9c0da248a28241a824d04020855d55500f324814e14250a1185046101c100c08063c7542407d50c040a68201042afa682010442a89953a40a6020104551a380116fc48a801c1090492080411f809408041121e3047b1160a58201040f3a60201046557186a740a50201043ae260201046517063dd40a502010432e250702ac340a502010430f258201044b860375e40a502010470e1400) (PN.w 0x6c147c201020303838384048e2487898483840101010800100c0284280c2800245c7c00405040080ed088b808f8800830202080903080253e8402c6844507c704c105c1824e308e840e860190068f018b010406211c100110091411001f041f0b256204020c3a2e361a2040182c0de504341c145c24340860682080381704408280c0a3e0c3e3006281e174008131015071b0105100920144ae220004022140a0806122a061e13dda18941c1ed3a4703ed6c123119165c8ac7607b14943ad7b824b180c96112920cf22860304b954460b6694a250e0808524027f69270529a15230988548860117a0848c371bfe24a1b3fb5d272648ae2918a24ef1494303c5b2302b4c150c15dd6928f1608c0c148924cac181424b19594029192b4a2808b5ca696540c9124a1c7751d0c0b0b72c91913e0c9412bb31472a92aed23060bab69291041ca60ddc7d69188911bb4500c09035ad30ab0a0c45606086f9ed28f85b48c06885a6939223ce04943455b42461848619238b5747c91c6c20394b934100822154419d220530100822a8d154013fba0524100823f81203e106ca053410082157cf500091ca0524100823f01301008220ab81b9823a0e2d6140a2a03942a202976844d04020855d3a0e034d692c508c502b281104060202c1018f1261a056890494080410c3c81450642c0071c429408041121e318eb906960804103ce98080411945cc7020a502010432e1000)) (PN.w 0xb8c8d83840601070c07101013e91f021d100b0e00120a180a1026b21a0e0a2e121a04303410401c2d44102018543c187c602018200417c8206040c8d8d8c87100604018b2917101d2017040006061a03080ae21e0a160a16361c0840183020378464007c4834202850285048484ec88282562524a1cc6c5191045c958e85892b1b12ff5250e87ab68aca814bd48c0673451821ad7648c0cd76f2460c4cb2560d39e6a4a0c2da28c440b9aa4a4429a2443963e51c1939495940e19492895adc95819ce4493010cf50490083e4ca4a08153ed0c0b0394a928a07041498540f87a4a030ebb1230d85dae9185bcd8a5009d5b68a05af40a38b0a598918a28c8a50b020669126020104651709b88294080410cb89408041198e311420a6020104571fc000298a00002a8a0a88158c6a80a8c889a0804115449aa02fe20a6020104551a0516c08007c0250201044878e09086960804103ce9a080411955d4c0294080410eba7e0045727a8046321248201047e02682010445574464a007d9c48450080420abe9aa0900292080411fc098080411955c34d20a50201043ae1400))) (PN.w 0x383c0a341a0c0c3e0e003e22ede408287c106408282060486822794898287800585028e0304100804598858282c44641c2c04240c68810888d840f8b0b830000060c0b08020fe83c7c585c68346868144460185b88f838e8504820088020d0b0b0259c87c245c302c3034283040786a3e48986890401000088030d81900ac912905e7505291cd0ee48e2c6c30a2b03050c7168e36093cbac605a8f094943c08baa4d2c7416b748c540a56c2d1d1bdcca316c05146163c4052314569c28a05a46c649448086f24a46095d396940a2060a0ca89d44e74560c251382cac965ce1456300894e8d1894114e456541a52a37223a52565009bf64d18ac11fdc18e033700e918190b9a44c480d0b2251a12be923116ce92888701e75496840915a4a28088535694957504a461e596492597c0c94b3f0e54124045d6ba8ac304882482503dc51cf5174a51582ef5734a1a26c61230615fee96a5151900a502010432e331008688296080411cf0c228bc0296080411c71f00006aad6d8602521412582010470c2407c308a4a41c2d3295440712d0650080420abe9408041129e1051c5029428462815940a8204a1022100c04073c4f2a2a801ac540a48201047f03005e300a382010426bb08a1100a502010431e2d0717888250080420afe7a8008a791f800208a41248201047e0250a118a056502a0812840884030101cf1b61a72e20a582010470d6507073784c0001b0212502010430e1a00))

set_option maxHeartbeats 2000000 in
private def check_chunk_31 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩, ⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩, ⟨-1,-1,1,1,1,-1,-1,-1,-1,1,1,-1⟩]) certChunk_31 = true) :=
  ⟨by decide +kernel⟩

def certChunk_32 : PN :=
(PN.c 0x9a9955 (PN.c 0x96a956 (PN.c 0x6666a5 (PN.c 0x56a95a (PN.c 0xaa9955 (PN.w 0x17130903080e010200011a201ae22e183e281e1020100424102089042c5c44040804000800206880255d4321826062a121840303808046184087c0c780c701c7c34486000254a13fa5a61629239008a0ae07860301c1018103c80003c281c1b303a3c3e242a0c021020301406d9246414045c2c2c14708040403013424260c121a1e16022c402c0c04080ca614980454a506e1e593d2802480481850e818a870c100602808241484c543c24082400005020807817164022c14382e3e0a2a240c08028d05fc69d4d1d8988005c1fdfdb0203d1818284445920362eee8acaa1cb84948d91f9a462a4d6252304088930b4d460c52d118c1843a918f0998929212a688787b254a38b42ce0918ec2b0a31b0e493f188462483645f6a231c09869148f925d68ac6df12a448303019a2d2b04b75159402ca84b2b061afcb264430b3daa2915bc828e374f4f22b0307e09b68257128538fa174a81b15f95031f0c28c30ef55a461be1fa92715635e88ac60344875958617a6c923115078882a0504f14270a0aca052101e080c0c072873a30685f00a70201045d1b028c5a4829c080411547601f1735d201574ec84a00804100bec45440029c284d14159406c20301016080c50f543ea007af68f500083aa3f006e590d24100823f019a80362412b040208d7560158b5949040208b01fcc1109401008201fd381008220ab81b25a602a9091522a03113a0e048ae844b04020855d66a00511051c508c502b501510094203c301c080c1808646fa2682010446784184b49e080411b1e30cb3104940804113c6641c6a72a01e149212682010430f1800) (PN.c 0xa66565 (PN.ec 28 (PN.ec 2560 (PN.c 0x5656aa (PN.c 0x5666aa (PN.c 0x5a995a (PN.w 0x2b000a10ce1ad202000014123a2ca207f122d2a0228040b04303a246411498958f899a88be403e0685886e6839fc40b53815300c240cb09908cf42c3404008600b83300960c28902a7f265f0b03110803005a640b5710644293a321230404cf3fe3134936c4a49a855e2535041bd64a48f1a5654d60fcdd384a88fb5be52d61556ed8c5a683086512d50f88da07e4ae301f51cbbc5126469a3368e31230662d34ac1ad61d92840c26707f0a4181a09a878b0521866e8cfcac8bb54560ca47f90c42b2ab0a31f68c2c54c68cd48ac167ccb887e0a0ab5a26042c99b76a450be4918d5ca815730118a4481ae11ed49361edcf1a18c201ce95132012039a883041dd6ef0fc104c0848c544a3d18d6152cf77959f0e17312b1b2b2a9a69a519ccd8acaca019d675888c50ec1baed5d5116df4daba90ab27a150ac625f1ebda6908221fb3584b3b732b6b09a2d4d70d489c7ffc459512882d83352239bc3ea6927c0996a461b5c005c69a68095824706070287e2290f21f4b3b56540bc2a39e128c0ac3da357083069a9a62c0404b36fff1d2702010441570dca2658296080410abaa0080411a05f0b089e60a602010422faaa82b67840ab8201047502502010445870168b89829a080410c3ca01f0ac8d02540804203fe98080411aba03143716ae00ff65904a0080411f40a01b2702a0a365d9104a20804105769a08041119e18792d278201046c78c3844a984940804113c6ae0006d67b60a48201047e01200) (PN.w 0x1498958f899a88be403e0685a32d0881fc48b4a808a0102c10c0e81d8661953f932f8581888401802d3214a10839fc40b53815300c240cb09811937985328a943d024003820211888bf86939fd297c2464340c2c1d011877c6408be2a50f805000604044e2a5896215800508670d690100000a09073cdf620aca871db7228a43c0d63ad942b060d1a2d8f3a8c2de6532cc981041630dab84035462aaad493e18699230d8eb0131b1341b527a96088c10969e39a453460a265ce212846afbe44513484883835ab2a43b0e09d151308102bc288e0c723289ec462a0c8dd10a28835e5d65831491c17b3bbb8520c73d71c544d2b74ae1965630424a652c522b58981f022893046f976d0ac0c104714b8ac108f9cf4fc522705ed4bb2238c0682c65109460b51a49a69204eb54b524d3d8857ca250c13cf0132a2506af806a2a238e7ead39148a04002d0b8a44815ff3eec4d2809b8f6c62ba9634a91d713414e4c69da2149ad9495c626999b3b8563624dc33242b2837ff0d4e23140889e399151284517ea28aea8231d3514572a18391d4a29118fb6eb8d1826820104467847b08b9a78201046c78e70f00984940804113c69c080411055c07f0edc60296080410aba960804110aa2762d1029c080411546b00804119c5cb2c20a782010472e2428ccd3c40a882010415daaa8373434ae006158c5612b820104750258201046aa8a68bc40ab8201047512502010445870784309829a080410c3ca01f230d3760a58201042afa60201046ae801e4471080a80201047d02b8012c9a75aaa008f48492080411f809e08041191a32870102b0080410746a0080411a05f6391da60a602010422f9a00)) (PN.w 0xb584ac9c000414585841e2002cdd4566ee2942a242a0a2e4500e0d8c5a1e480920139e1d5edb42483d108525bfb601810382002619193941082f77801004160a0c54020d7d72ecfe4050f478ecf6eece0a38d004c14c0d9d90c80969b4559e01901d441b3ad4d1a31676a946082b5f2369a8cd74d25127153b91494034974b4846ad4b12923099e1db541c040f0664a2a754aa252116b75128c03ce81b2b2a19c0e96a88e144d8ed44a6540c48c36303ac6d51288c9b55a31409a583356087be6046ae900e1702d491c54f511a8a6860e423560441cf206560c11b57c54472726f4113939a8f495d1c584b61ab2a05a1cbb52057a391163c300b93f6d492bfa344523a5540a2b030b83776a438178326ca0147a79fda68c2d1a091c19879609a70c1632c1b542a2e4fd26a583cecf3462a10226f6563635b18ad19101c5f49c0c198426d24141a68ad9182880c133524e65b8b8656303e07b6caca08409eda30c0bcfb9b64901b112bd02a208041057691450da25280201046017c4416412b8201040afab8a118a05650290812840882030201cf1261a11575250201044587192b2412682010430f280201046817f237f40a602010422fa702010441573fd3c48544fb721258201042aea6a814c1a48e002989527401ef4ab80380c88a0080411f409e080411b1e307b452682010446786703241250201044f1ab8037a4b3100183d4ae0804116ea00d81106ac080411dc09d400974927800617041248201047e01200)) (PN.w 0x8058702080a040b8f8c820305c9e82c4c241c04081c1808087080b3e142a301212361e2e404038020e51e7a0a1f150a020604050506141a11f750c088c90040807088a8101012539150919010f090d0e1414201e10bf1010d8f890203030181860c0b079528345434140004001820107081633541a220e0e02080a0800004040587ea1f0a070f13130f1c2016100a2d9d9100e8a8f09080f0f8b838203076fa85a69589aca88c144142459591087497b461806189b6500ac958facaca0c408d9a318ed4951460af6596a4980d7eccd1c186fb345a89382ed4432a1ec7b95158c11b74cb512b53bc52927208ddcb2b060b3443722902c4abe0354470a466d6a48e4c419cd5070264e65a9250bb8353460642540e68e500b4278d18a85725b995950901ff34e0604e6ea2e28a6846d883510605536ae6150291dcc9186c9e3385a90e03eb6bb2b1b1662f969a50414b40d18a057de899581868ff4346083d684269a31ee45218051e601c69a9609b594c7862e827484563a254a4820104600fc1cf940ab02010409fa6a80301248d00a2b29e001d5e906a0080411f40a0080411a05f0491f16c01f1023504980804108be801f0e4b56007c342448105151cd06ac08041023e9c080411055cc8e210296080410aba9e080411b1e34fa29a08041119e197f5504940804113c6701b0cb1102a2080410576ac28462815940a4204a1022080c08073c4986827a3494080411161c5b285049a080410c3c8e005980d2b02010463b002bec41248201047e01200)) (PN.w 0xd600b1451c350c58d8603125cac0424fe2234b448883e8e326888a8dd22d254316190f110b04096e805eb99068d868481028004050410103c7621b19190b100d1107372b37806e2f92d0a2513090a948a9d1d193ebf82a3d430f110d030004010200022020110728654fe4220c018cc16040e3e40b308a103c104fab90f4512616e04fe226a48adb08f80e7f8048c10f85973dc181810175dae2a1486635edb060144d904ad8a00c82be55b4540836b986fa23098274aab2b0610f5c2058a8c547034fa5c52180c99cfa21594177132f1144181b10a9abea90e08f60a9d1186ceca0b128927dde30a524e652c5e322a0d85c994311181114d849c0c09dcbc9e1550ac294fd7787e3c34e32542735461e64a46f587244291171776a49a0d7a0f744d4626bdad6a85018a351bc5018d0ce9469c2c788383e42422890bb964e067ceb70d352c3e8d73885636742769a447065e8875262a297f6525b2b2a48674dbe1413838c115f1181a6c0a57f8a44e1afc117c4d2b06b2ddce2a163e69c9446027241ed88c5028810fbc521e09c22cea2a1185a5020715134336aa4b8a82c15c138e43e2378491158c1103a1890fc1025034460a102322143f2b10559b68c3022b341d47294080411161c5c55ac60a682010430f27020104415701134f8880a58201042aeaa04148209c280c517f4004a03a720292080411f80a01f30bd2e60a58201042afa582010442a884ee831aaa82f02e4127020104551a828c5265f9a806c4222412882010415da68201044678597b475a78201046c78c1078d9d81250201044f1a807c32d1e9a80201046817c187baf4812602010422f9000)) (PN.ec 2560 (PN.ec 2304 (PN.c 0xa6a955 (PN.w 0x7e9a564a5006281e140cc10044658600c414fc5d0c200878387b2eca6bf97978613892c2e283d2d04e549647cc9fca9f5008c805d89b16048002b127913fa90d94158710d7b120216d661580431a19280716a672fed4463abea262c8ccac7432b0c4787d6d684e00f4686c90043acf48d9584878f878040352e0817e1711e7f141f3c1a2a070407302c5972de780078ea0414fede307cdc1f4458f0c0a2aa43463f2477d150f06a46918a926c8d1aa8e05517db4c29282491502d45f8d3534717320d6aaa45bc644d3491f0754585623c7a2924641c52914870c9d3463107899288299e6b8357471b09296aa6083453414110a6958a40cd4d1aed186c9ac8edab8e5ad089186055f915a98c1350253524b226bab6a68c11abc8d1818aa5e0da3834176fe33f2b87c512a92a6bb68ac608e78d1a31f327d48aca901cdfda91514b9a2b520236d3af66c5708e55518ae7b75a90c10888334d461a528a6a20c086105c418050886c26563636f1cad5414115e4a88aa8e1395e2ca4152664c5920c02c9f034b05ee3fcc6a24b633aa5506134a7c69a562368ccd1871d25649830307c8cd9a682010446787bb2249e080411b1e36914504940804113c6c22a1fc20a682010431f3070506482ae78473c230a15480542019181284129403a1026313ae801f48920ab82010410fa807d45ce40950201080ffa7020104415736d7f40a58201042aea75006fcc47e004b10527800f32441a48201047e0260201046ae80757e49e00826c504a0080411f409a08041129e105a0502ae28462815940a8204a1022080c08073c4f29200) (PN.w 0x57806f2e534473160934053416ea10002b127913fa90d9415871084ff280d7d14e1d8fa0028f840294f53ca6bf97978613892c2e283d2d24660864c42c3c848c0e01d18860c416db4146e520c52fe26f0c0d086212204fd34ac94a00c503c281982005e9f4b23e64fe54fa8046402ec4d8453ca202159540f803b1615240912392392fc01982a18da48402100711054c8880b88c2ca474313600dc3846f14bfb5118eafa898b2332b1d0c8aa968629129505feb3e242bba12aa3d49833357290415ac3e26a3033a69eb0ac60102b8da88c36088417d44d2b07223aca2a8e1ad9f233f2b195f876a20c4d55b3fc5218062162622aa303cb43f915c6ef9722d8f0c4b8bb5329241bab6d68c7c181a0ecaca81bbe4b788c5221dbd4d44f8c7774ae7f052524b1e0fe4226aa50373248d1c181a57d29898300ab51ebc4b4687bb526aaa40b3cce642a050d3794b2268290fe58e5118fd40c14aeaba9f6f8d1822b1b835a9150365e61514c63268eb9aa8294173f330a8a472dc79aba98c5b6ab524bd034536a68f462d0ec60141bbde248ae31b675a6d541b7730c9a3150445ba4f144947269eda30c02766a170a414440f9e88ae9721ac60d2cae8a0fd1920c0952b3b4b0520476b161583035e486915c5a45e189a88295163fb5206087295f2365051823e9cb0544100820aed403e128448c157142a840a4405010105037e94080411b61c08ae9860a782010470e2750032e9e58292080411f809a08041119e121eea269e080411b1e30ed5be61250201044f19c514206549c080411055c1f2d7a61258201042aea7800a1bc4ae00120eac698080411aba012ab6b61a80201047d00e00)) (PN.c 0xa96955 (PN.c 0xaa6555 (PN.c 0x5666aa (PN.w 0x6cfe5c6aa85eb816081e02101fc8a247f405360175403050f12030915d13bf9f852312a9040906292f0dc1691d455c48805030006411f200188249a9ac2286034580e2a12e1001c97a0c361104272b30378033350e0fe244d00c14da64fe1a461a220c1faaa316d391728101c0611006e8037f7d084d2a1ac9b96b0360ab978643f1e06555158d8319cf9515d4c1d21a8888c104135ff1c535228b69c6aa885bc3a524b31272664e300c7216d554c3ff7c5aaa88ebfe2b2b22a1244e68c546af04acfc1629e448852d3de2512b0de6526a48af52233f046988529a567bfe33513e24a212682067664b2a1e9a249120c0b753733f2bea62a430086c190c532aff4e1290302c728710aca816d27ae87c0608a900d58a90840e9a9152259503460622a051a2128b02cd6c354468b036b6a44c21fd4ec786013dcc1a6958e98d1b461b56eb3168c31781778cac0d5859e595128ba189353472dce1569a9590a3a512569af52c0c0a8584b2a2404ab6e6ac0c0cfb85544d064e77d1656300ed00b745106078c86da158308df29270aca37cf489ab1f25b1894888ca6c71a68c3380d6b52288863276a492447f0add258201046aa88880940ac0201047512c0201045c47c1914e182ac08041033ea0a3b34c102a2080410576ae0804117f4025283260a48201047e0270201044157064e51d8296080410abaa0080411a05f0ce1ae60a602010422fab0201045f88064d40182b0080411d409a08041119e18ba19278201046c78c8f7f0184940804113c694080411161c0475a160a682010430f1200) (PN.w 0xc5b4e45ca04070184401ba002c0a6a5a9870d0a080407833a401311367f2e35542f5c0b040f01080d2266322a4e1e5e02c900c00022162574580d3504754601f9d0b044308ea2ae24402818003208f9004265f1fd002de01589b5d564040812c96888c8d8896812f402e028c84d92b0505371f231768805a091b09225cfe142eb85ad8261016001c2f845230d992488ac8a187f4aaa62c5c22b283b519158308a1363524b5d2bd2ba9e4ee08ac63d1a748c104bfd08ca8785a7343c3039b725346188dd2a9406804918a8d4924a41135eb24d4b18cc1290c5ec6a958158d9c49a063094a2b03d3c4d150e0a2449486efcfe4a20c0dd22ed48a9cfc04aaa2babda55081f551158d83ad60b571bcc6ed2b8b2978a9181888a6a1959502710fb531c3d4912318980153523b631225ea0109157040208bfa00b80a8249040208fc040519e010544100820aed403e21241560402081bf4d04020894f08aa90560508c502b28148409420441018100e789e560158259055c1008202fd3410082353c20c041571429040842030101051bc29e080411b1e31105d2682010446784197541250201044f1a80201046817f41482980804108be9c080411055c10e090296080410aba9aa004f8d2780109cac02010463a824bc86a0080411f4094080411161c05335029a080410c3c801f05228145e632a0080411805f04e312015448088b00804102bead405d420a48201047f02407c144c40ab0201040efa582010442a8a600a70201045519e00)) (PN.w 0x60e08000382810183018d8f8540681c0c083c143400608058042515c84840f8f010108018101008332a917565f070807637f5032121218098183848387800d100c05000430486c0c64182c1c3c38204080704988a808c8300858908100802051f797f1b5e0a3707084d1b16356050058c89830502040002800c106571001e0707043f3c1755801e2f04048283828007860910090002a509061f010310031206080602080ad3d0c572c0dd2564460cb24d2ba355529258f1708ac60155cd9a98214a5e9186ce418454381c2222a1e26e35120c43d146061555e86aa461fe6a520809bb8a6a29af3e51859e4ad4a430d1ee22b289e95923041106f53555164b550f0c1697e8ac1841a8c59581826469b510609232268c8270a55cd09c0a38da0d1094c62c16d48c305a53a2b2a05cd056a638c17ea342b4662a45571c9a5605db5a5158d827fbd31e084946126a30b3e09486d61904a68e8c282552807b892751040208cea20e39055c100823d11281008222c380a12a053410082187963824805185056a02a08148409420482018100b04083c4fa9c5148ec82ae285208268a118505420145039e918122120ab0201040cfab820104642eede482a2080410576901f173291a1088212b0201040dfa68201044a78526c82ae28462815940a8205210250811040602041e27953410082333c2ad641573c2894118a056502a08148408840301020f17c2a0080411a05f83820a602010422fa3800398447d405c221248201047e02407c146640ab0201040efa070562482ae285208268a11850542014503de6544d6c29c080411055c12b390496080410aba9a08041119e1067ad278201046c78c3e9241250201044f1e7500137140ab8201047a0260201046ae836b8a780017c047aa09d121a80201047d02200)) (PN.w 0x107c040430001808140838493e4c4061a203a0e260a3840300c0e56b3a0e532c7f3e38133a5f100e14477232306a0466389e2a4a5a8d005a64247c24142000002004207070717141632260c140810000a003040d518a171f0d11060d0c161e101a1c1b409072b220e0e1f6540a3253d8d48a8204775a9a90376f2b471b16c77f646300a42ceca48d0a5b49a48d8a4246064598066543c0fffa564d111da06a4102961fcd1823047c99ab044479e832b28204988656367a1cd6d58f861db4a436175fc0d18603bf3d1ab2308dc90b565112f14e68c363e90cacaca8608189a928824a0d32b183dfdff69a8c0a28d0d58fd1eca6820aa350b5008315d5a6ac573a7821c1b04c6bb6aa48afa5581071920d8f042defb4b53182bd75b6a4500d474ed4d1c255345a214875ea95544e1e643c318054a4644109a1230b0d68e732b034fdd7565451f7ba25249228f34654480b19fed586592ac4544a083060d594c100deda98e07664434d180672086560c7c4c42d2491c0e047e380e3da53460cc5586a2483dd5a7080a33391d2b1e148409a28463c15a80a420502025081184095040aebd0884a20804105768d401f3e123802f73441248201047e02502010445870ae4440a682010430f278201046c78ef6a449a08041119e11fac104940804113c69c080411055cea15d2815412e04814543121a58201042aea80201046817d14bc40a602010422fa60201046ae824c0ab801ef9f41280201047d00e00))) (PN.c 0xaa6555 (PN.w 0xfc501cbcbcb4b5fa01f01cec27334203010080608040a08023e3e6609a07171f0c0c10080109000e20cfa3901bf8c15a20e9b0110842d170b0da80dfc2c5878fc68201c298178441b45e42265e2a5a1ef100f0063e7a0e2066b103100180f0b3519807c18ae505bf8e05af37b1201d220215c96110a695c57dd0d4cdc528945651357314cac60158f2e18a00c09762e8c1e08b3acd36a2526ca5c2d1818817864889a30fa31a8c6c60c85551aa0b5c283bb534b134cfd67e08c3d6253269cc20b65606ad5990ca81363ce41940c09cf59b46167e22c269a0c0bb851fc46132d84d29150260e6ab14534aa2c15958d84d06c010fc7818cf49a48395e08d18a8169e62e8a644761a90d4820d67a5591828630daa3118610cdf35a78c60f04231d18979e91f01d88329186c1168b5c8a6526e9bb6d10a6a3e94560c0af7326c4d461b99be652063f7524d050e819163c36435e48d4d10696949a973c474cd182071908108a436d8d604c905946e3fda92483a5af3514861b8474a42ce36622d24f8cf1a456540f6f5734524be844816a610196dd61c3e240a0451591102db333f2b79bad2989a6b5e1b7292080411703f0f6c3760aa02010405fa6820104467841c3291a78201046c78cac20ad84940804113c6a0080411a05f052db360a602010422fa828c1a7a45a806c12a5412882010415da7020104415706daca9a551127aa41258201042aea5020104458701f8dd9829a080410c3ca80804117f4026c04660a48201047e00e00) (PN.w 0x26222606100a14040c02304180031b0411081314142012060026521a123e1004080202020824382ac42c1c104424440c808078181c6ac8b818680810304818583900f0a0107171f0c0c10080109000e202372203010080608040a08023e3e1de4286c08085824801c20140410110848f81008900070202810c090ee9061f100d101116020e010a062002294ca4298948c2c0ef1a46130515529a16814c4cefca6a582e9a9181a281c4a6581944a475a58958b43e12924f5f2a29ba945486c1ce94a454188521b1808139280303a7c8ac6085584a671c852160fe8126a30403691821e5904a48208c518a8449c49a302e2da51060ca5d2993863f088c1433944a4302341a525117ded26958616e944146c4a4a24a79c4ac0ca49e4a61023b0a461818e11158d90a4e9186c232f44a10b4e4aca871cf43c30f42548b0c08e2c19b722b06203e5148e28e958c0000c02a8505308230a0a44020a0a35403e17a412a0402101ff4a0402088b0e19310534100821879828a08055140a6204614148c0942028a0f151a8011a51c007104249040208fc060a284015428298411850521025080a289c548a2ba1381008220ab9038424b04020855d4d0402088cf095414f040208d8f1d5b1092810082278d4010082340be322414c04020845f60000a0154142984134508c2829080c04061434630514900aa0a148209a284614150805140e7a428cf5082a20804105768e0029d28d400af28e080411ab400bd21aa0201047a01a00)))) (PN.c 0x5666aa (PN.w 0x19100909171111201e1e0a0331441133fad2e9022020eb18b3f053af1134b7f4e1a342001060a1070104ed01900903898587850705048d918ea844307c202c040c6860805c0cedf040cfe8056b076d832300e780c8de44d6d68351044d05cc446002876f94122a0e12000c0e0c0008403869b4a5b801d5817693a73364d4804118224f88c904b48852f088a52080e48e7060c040349a4b231819ed6367c0672e9a28281a87c16a2082dd0b8ca09c6b2181948c25ada9b4d231a910c6560643b2dec98203edccd91111a03ad3512a545db065452fe1b1ecfc12955b4560c834568041c1b5963b869c31c345ecd4420c246c4583608db32b4d44601135b118440c082cbdac46168b040568c361413e0d486019d7cbd8544eee734cc9c60869e7da6a5847d0e170aca0c25d75a59428b79eb4d242e436b656304f2b72d24f90c8349a7e0fbfe2ca814223a0948a27f44a2a511b057453ca1482241a38b2b2a0c8b2e68e368b8ba8d486c38f420b88c114cb072d34a4afc04d9381a50c3134d27394d8169a30b2ab6ad44a013c03448a24427dc18d3426e13b35a69339c67b368a0080411a05f0c64b960a602010422fa70201046d5701214dd82a2080411ab8a208041122bb055456609482010815fab8003e4be98292080411f80a2080411b2a316d1416960804110aa241239049c08041154696080411aaa23fe0102a4080411d44ae008d77102a2080411e892d40153bf760a88201046a22aa80226b6da60201046ae829e084ae0005c0f161a80201047d02702010441570c0f4ada5511471f41258201042ae9400) (PN.w 0x322012122e2222403c3c1407956450388004200c283c2c4444741ac84162236020a020a181c182041f784045478544804180c344c80389588a828f87000000050510000237017f12560a02030c551b5e4f500c0883848a8a838a8e0c0610103b8109150709000607060004201ce7f20e3e06062c0c2008120a2c3153c41c7c0408600838343c0070390a48b808f88008300860410008142a90f151f10100a0c03050a081898421a2a040e1c0a100002024021d5846a8a18bd94d4be1d652894025f013461636605110c0e1aa8a419023348e36080d5cd344c48c448c116f62a4d434662360a0c326ad346d47904a470f7a4ac0d07d54481c2e85a512007f2114940b2768706c425645230faa022b065132d969811041fa463e1a429c0c0a053ed4420927f65938d8c19a93518aaa649a48e06f22b184ed71288c2eff889c601ba14a23e15a622a2775d0d2715247f086058bbd44480c0b2e06d18c44e0a30dc9cd28705837e245452831ba522f0e329a0c093736ca09cbc0349a4c8ca8a56a2080411b2b307b20a7020104559a70201046d5703bac40a88201046ae280201046817c422740a602010422fb1820a00a882138109a080c11c9c94080411161c4fe20a682010430f270201046d55065882a2080411aa89aa006d8d2a68107884a0080411f41b544077314b500fd484a2080411a88a9c017520a48201047f0270201044157037dc4854406c650496080410aba9a801bb299c00c828e000d1210692080411f80a208041122bb09d5d025208042057e805519a2c1452c42a0080411805f98721a90201040af9a00)))) (PN.w 0x1916121b130d1912200e030309022a223208060806140820304010a454382004042c403c7c805c29703812342e1e143e0e321c20062000101720051a000b02000d0112d21c1c3432063e18082802123a30e47c1c344c3c54187078686851210898c0405868387819003058004910b08081f0d1f04181c1206051d523a0a3208120a100040202c351018090704020520100d02000d3c0f870c0c8a8c828d000706047e0140c6c080404000c8038003060c8d4f3906329c543424a2b2a135e1238d85f1e935085a495830b1f88ac0dabfa48c361678a24155b828c0cf8442460416841279e933147050c2310e8c29d94605285390c0985b6a918603b8948c68b84d2b27629e8a7fe5184f7e4a20c05692b2812d91261502c9231805849269ace118c45e4929220811e18048b926a3076d88d0ac1808e0e0a711c1b063d1159282fd08c862709c2c1fa0246161e429269784f9460855cf5158c0cd2a92863784958d8ee248705813a94ad3410082233c30b6414a0402089e3605184014e040208af33a0e06b14e04020882ae3d31092c100821575403e27e414c04020845f608282014f04268211810182067d814615652c1008221544414424e040208aa349040208b81f8ef1053c109a08460406080bf600f8231053c409a1046080d8204080ef9428d3aca0684400849e0804103c69e0804111e1ccc029a080411c3c7a8022c27e003a027d4043421a48201047e01600)) (PN.w 0x6c0c6414542c0068788048582208f81050b868c82870f09070407f9041f1003031419180c1d12080c000b8304890d0d808d89901003390c06030f020002200b020b02083200201e021e003e100840320280010804030215200a110e15101c06808b0f808d81850b0203010b811300121f051703141008080431f2143e1a28381c342632222425b815030c1f071d0c101a0a18021322023e0a0a28021006060a203028447c0844085c042c78207830507a88d8185100381848e8003820a02091c8e562024a1b1804e5d270f07e98918790c8a3a307bd2938985f2b49a5637e0a46080d6a1118c024d293078fb8a38da7391c18ab823c3d60271c4812480c46cfa4e380ef28e26085aa461b0a7c524148410e89485128a69382032890741e3448c888a253920355b4904abbe518a82b6f45248c7e514604d4a50b0be0291c587b6a49c401cb82471e29b29c3ed064ac6099844560c09c4a2d18158b3748e52d1c53918291a43839482b28167912614897ba8f860158a72394cfc9188424ef48c082de5305942c9581b0c38979886a400a682010431f2407d39882980804108be701eb4270a118a05650290812840884030101cf1261a51f212682010430f1d070c5c9d510c448496080410aba545458e20a70201042ae1b501d1c8292080411f809a08041119e1902290a305f2c9a005d21a50201044f18e00)) (PN.c 0xaa6555 (PN.c 0x56a95a (PN.c 0xaa9955 (PN.w 0x1434207c78401850544054044a88f0b8b83900a0f8e0002840884991f1a010e1013100f0506170a1a522208060a0a081e140010400d1be408087c607404045858680010a908c8403878a828c90100f030411c90f1f070d0e091206000212201c721a2a261014080c0e06023040083520d02050b150b071e201c0102bae22a1a1a161e2a103440341c2c09312090e0f081f01131c1e1e00030636508888681840000800100100e14a10d0f1306040c010003020620068b1050c90038985040c090c86856800c0c2c181c2410181820800bdac8c800f87078a0f8605080e0f0a0920463122fea4736d00f0b0a08a91c6f4c3944e346ee4ac6029c015a684055a5c32b2a91ecd23152fa9c918203b3f41a818da4146060e9cee6383613a4246432c4254482fe8a431e126298110ed021c160bc19230da85ec8ac80617348e7c1f251859b88048e2d3810239291b62560c2f22b4c8c78b509594615b2890588ef34480cc718a2b2233a95278c55a729388ac27548056d12494901efe45646449ea473413629124100822c07ec50415004020807f60e08c014928230a0ad4052302408110806c202c1020f17aacc4010620a81e11c508c28270812040782030701cf1dc085449b92741c0975d0496080410abac45404e20a382010426ba48201045c0fe750829c08041017e9e080411b1e30a63102940804113c6c1455802a00804102bea00804116f8063729c0804117f40186411ea001bfa41a48201047e0275004608292080411fa0cd40240292080411fc8901f04f5102980804108be9e080411b1e10e96d32700b5c9e682790869a0804113c2cd4090029c404d0823040acc04a081e040e0206040181024c1be9601f0ae151415410a2412802010402f9e00) (PN.c 0x200001 (PN.c 0x9aa959 (PN.w 0x885048c8ebf80b33d3119229db648843c843815fc698a018848c517b046232661c66d4920c2a0c1d00728320f2113071f6b0366806a011b0f9192c8eac89999b92b74035391e4263c8ad0cbcdc096c1951495a0063dc5447a867a463c081c0c0a0d00c4ceb0a722d7f16011a1f1f05040a1f0ef2920a9a225a1a6294949d006408cb56c987c700cc904f0f9392885ff8254428ac30ab4bda78a20c0aa0c592f51ca81afe65584a103658ce94514e0b2f97aada945062251b141e1a07856dce221489f13ab522816fce106151214830534618312ab266158c13a52b371382096c6eb78504a57a7d6d18582089b2087c34367fa6d1094cfdb4463a147a7e9c472804b870f62895945d7911145326d92b0989a45e9d82cc94683f6155a68403f5edb8dd18041f36bfc228a54f66e4ad0fc103ed3219500b17b71f11186c1fc0de78565416d497dc2801ea728b6560c0d3138ba9468302287caa838302487ccfc522a15afd5a21f95826417b1d042db0c4d6291f84a69eb1e1b055732fe23037b4f4ae911c19273095c8a436786b2b64471d1f19e676288e082ea8d90fc783d4b43a3226eb66ca87015b18928563614210a84520805b293b31aa28e2e8a0bf4462a05a584662300982eb5ed14830175bf4a89e1809ffe3ac6ca0080411a05d218cb660a902010422ea48201045c0fd6e7805829c08041017e9a080411b61e29fdb560a782010470f2807d56d3118296080410abe9e080411b1e15dee2c60a68201044f0ab800d94a3d82a0080411f4092080411a03f04b91e60a902010421fa80201046817c121ddfd80a602010422fa78201046c78c151fc3d80a50201044f1ab80059d07da70201045fd001d5bb9d81248201047e01400) (PN.w 0x885048c8ebf80b33d311922856428843c843815fc698a018848c42c3f484a6989f00befc36323a2ca20809249054d112d0d314a4a4e80322a49d2c8eac89999b92b74035391e04120930093c44c930b601ccb4b0101f4969696978b1688171417400d0a54e8c4f4a4f4584014302c2201584fce49028907e50765c0a0e060cfe09b8a3119330e336a490615060e80229e12a8bb386139b1c8d07113040056388ad0cbcdc096c1951495a006044aa4507e6c0e0a840e524a62fe902f6508fd59fd310d40501c3c411cd2c8e463e0cc9915830375be0511c745615c5a3150ddce231c180c24636a20c43f86b942b03770d3d69a104990b0941c160604be65448135f04d1ca8140d9d958c0343011507030258311a30c022ec28d0acab25b001a3064135ec31e033e5f73662560806a2b1b79554965610a7c4a8c7023abbed9a8a68c00690111c1884b432588c0212a083d4271b0eb745698102f47632c2b0c7d2ccf654385a212ad34a0140da498340a0bad57d424187e0c856a48e33a880d186da01b19a30b162bdab4e080a6865da290e09f8f23514e51d92ba20f0d8300b4b1d04067c3a4a230bd7cd4878227dd101938183f58fb49475d2cd28a6074a95ad11865f7d748c0c17891e345c9e080411b1e313ff8660a50201044f1ab800150731a780017b6f9aaa825e4841a80201047d0248201045c0fc2d3b35a828e3b6a412702010405fa70201045fd0087b0bdb3500580a6a00c21741a48201047e02815432b640a58201042aea78201046c7847cf8d5a46842bdd41268201044f0a80201046817c9ba999ac154481c412602010422f8e00)) (PN.c 0x9aa955 (PN.c 0x99995a (PN.w 0x30405050601000b0909200253820e40261c12342226221a080c2b646044803c4034481c142c003e8ac808283828203830280829003265914152013081b0c0c120a071394c20e3e0a0a1c02180002022c39b624306038101c0414000808647c116940a3e0e0a200220020e02383188e4501820200c14081828207c6eba881848183838c810b100b0201a8a909010b000d0d051a201c0b017be2023e1202180a18020202303412e4a0b1f050d0615081418101214c492353822205549a375361246080ed0d665636515d22b2a8237d290dcb45a9186124cd4a210397506cac1861d2b1a3830248033523d37a25631585d24d22602b128912bf0a8b492509c36d85fa471b61fb5120fabb1241823aa92904029d86347164d1e52997d0e11e085add926970281240604da7169a10205998d1858466b4a42cbadd22b284595d15918758c8a49025634a48410e47463e3c9182ae87a9446eda1d48c5463332460614e95b6a00c088c1cd3278201046c78c515240a50201044f1a68201046d879b70829e080411c3c9a080411041e0938902a408041083e92080411a03f2a120a902010421fa48201045c0fe728829c08041017e55442002841cff12854433f21a98201042ae27503109c0804117f4022b910492080411f80a0080411a05f0c24502980804108bea408041109e08d529e080411b1e1bac21268201044f0a107016ea4c5440e421258201042ae9400) (PN.c 0xa95695 (PN.c 0x5666aa (PN.w 0x12535145c4024305010220201418a8c02aae07a311939e8f8604066e090d34ec4c702468301425ba01260811b820140183e26aba985050bda2819fc5444f04500280c28c8e8101b41afe1e42745e8002200498a0842c23c7f543f38413c1e20100b090c1bd173f9108ab14aa0f948e8e0f16b8495cf5542458244818041a01e926487400e272f9b33b2b8baa12310e914a24456af4ad1c88c2f615a89fc98c29501647e949a513adc4ac94601ce3e99591abcba9346305acf1a30311c7fc3b0ac187c0afc785645c69268cfcad8fb744a11818d18d182095dc42087c46676ca4628d1a15288417f9913711858a5757da3830756f7cb0fc7b58c959502649bb91446c9efabda90b0211d85b0fc10135245630fb2d9ed486c108c3ad87c3410d42493e0ea4126950376d032406fc45df69a7c0938a49066c719f6a6541b6880c6060dccf1da684058b7d61110a5288149a448e4db4ca08c43d1e995946de4bdb461b202c1468c543aeb62c706c219049a68d9283e53551b0ab6c5d22a14046f60324160c94ca6563609b23a6444262cf512a020609ee3629c0804117f403496d460a48201047e029820104415707eeba58296080410abaa0080411a05f0c70946a41c04c1ad612602010422fa78201044878c3db14d82a80804103cea80804112e1891129029e080411c39a01f05256360a902010420fa78201046c78c53c55982940804113c69a080411b61eafb20a782010470f24820104680fc12c940a902010421faaa81d55240a80201047d0248201045c0fd7e6f40a702010405fa902010442f81ab5f40a68201045f0aaa81298340a98201045d1a582010442a8904c540a98201045519c00) (PN.w 0x5d395305260016080f0380760fe151e3faa1f9c209e0f10080584858429453d1c3ca81c98301c0201d03ffd4a300aab81e8c464e7a3e18101938a434d3b131c091a0c05096e80112552ba0a68391020b080a83bf40020aa861fc6c112001504c7c64b911490873f8711a412a50581859f1b1dec28b5dc0d3c492c58f0c8c2014814b847cfe84be14ce3c68b4582804fac4495d81fc5dec4541b120b0041c0b47ad2de309c10902a3e1f00e413942494d451710090c1404088080066fd263f8f02ac08af0b8c858088833ae8729950a472fb2b286a0bac6a2104319cd74471b8a6d986923173929ad3489c96671a99429dd38354042ac96a6a237c3ca0ecac634a0829a38b43357ab46160b91a369a54dcaa62d1ca130d3f1a311283f7632b1b7e841168c5077c1eecacab17ec2da90d85616a0f11818836dee089a1011e47aec4d1b042f6d161583096fcd430901ad11a15a68c1f675d35216291b9168e0c103c4d3c462a4fb2c4630081a60b2cac8c3e00e5918283be35346081f8a525628910d9e32b1b182c38b66564575b00cd34a14bdeeda45304020882ae0c793db052c10082157524100822e07e3add205381008202fd341008220c3c7ef52054810082187d34100822083c20481ac15204020841f50040208d02f827b3e3500f83599c3093010082117d3c10082363c62dbe1ac14a0402089e34f040208d8f0a108e94810082213c08c4a209341008227854c10a2100811115d1b909205141d454801f2b00106aa0804102be92080411a03f0fb0502a408041087e9e08041121e3106c7060aa0201040f3a70201045fd00ddbdd5a7500108b41248201047e01600)) (PN.w 0xaaf8fe9cc63caa18202c3c600f84a7f0d0c1c4264676e4b195566080286aaae0a34163010081900ec0c94a4c80284a085e035761577d7122a852d07c01f8711870a130537b3845f682e001451a4110514250470b018fe45ed6762a401e40020a07010031712187f070f500d501709132c3216e491ca98f908f068a048687c03e1392491cf9754029b8554dfd45199038a44294c6d538eb594948323eab4d220684a6261f9205a3891c896e8b71a88d83e2ff430aca139c111930604042f329261f755967e579eb3a4d1b072456722a13161f77b4d2a5558006a4361751d92c221dbd3d52314083e6d34d285f35c067e0a3042aed1860ea7fcda393049fbc3261a0577ed6a80c1ce532fc1d1853f45238b0a2b34b2b2ac6bd5668c54acc628cac61b76419aa0b8877e7b4d08c8ec6368c1029d93d8451082bdf303a238dd601b9b54090be3a62a15830ee53ffb11818475e52f856441ca37ad44881b903a388e0c25d43fdc543ee08a1158d8a25e13463ea7f1924931a27a832924122efc6a830ac6630ca4743e3945aa0d84f1f7b5ca408041109e0c7991029a0804113c29c0804117f4038508660a48201047e0278201046c78c63fcc182940804113c6a6080411055c10d00160a58201042aea807f219340a902010420fa50201046d8702742d5829e080411c389a080411b61e243e1029e080411c3c9a080411061ea4b4d02a4080410c3ea41c0454486a0080411a05f0fff91612602010422fa90201046af80183ebd8292080411fc0ae004737d6d8601ef4412a02010470c2828cf031492080411703f06b2c6612702010405f9800))) (PN.w 0x3c44440810180c080408608010f541a260e0a1a1e063840380228ef04307c0c102010302c3c0c0850ce0820400010e888690100f0687a451070902090d13071e201c07045052302a3c2a3432401a021a0226d184183c040c245c10588060240cfd0808a87048800070100808f8926f103090d0e12100c151f151e123ec22e403e3c36403e0808181a24f404145424105008503c5434805283c898006060206870104048f8648074307c58347054200c2818786034060e16103e10081c140e0a2c8438143c0048487c1480742c2015c808f84808602860080808c0d1c410b1b15040001020a020a1e2004df5048f80858902870082818b0e02d8889120b04ef28aca06f5f48c2cc18f2352b13328c0c20bc0ec9c2154184a2360cfbeeca49c19054a244089680cac187884c5a31f36991e0854091238306839134d1b92b512704049439b4c08f8b9d230c34d48918203aa6158f0f20b9250419d69158c6ee7e934205a5e7da31531ee0948f010e849a304694a291e07315238b181a88ac0f527445608340e22b2aa67ad120c0ba188ac6c20224a2104b6adcd44bd59ca691178f28f8add589512113108901821a321a38ddf00693a80201046817c3b5a40a602010422fa268083ca78201046c784288f459a0046b9069a0804113c2b54408f2841c0c5c90496080410aba9e080411b1e31095d02940804113c6c9c00c120a90201045f8270201045fd0089b347e00241aa01c548692080411f80c1c11c02a4084e04258203040feb2700454a60201045ae811d084a40804117c098080411aba013a29e0024621280201047d01200)))) (PN.w 0x3018340608121c1a021a1a3e4da43c64241c382440080804008011482070d0f84868484050301088421200d130417061214040b1e0f20098a848286038400000005100e8107030a1f0b1505121816180128721e261e120e2e2434402c08280924086830401c58243418147c6fa00200283e0e2a0418241004063404082c04000c7c78188020140023c80048100030b03840f0f86852205a7989669470609d89138d82b8889c30e78a68caa314c0816741238ecfa12b06398590e0dbc99281b044e11493e6c11a1830228c5412322463e27d2443924047472b50a71122494f290d911248c05e2c8ac605ff945654229d2463604129a520f5fa4f3605829836098924f39a4149126e9241667f28c886ae51c94153f48c7e1ba51c59cb0a38d8c85c91c8a0809f95b559281e5a228c361516a4608135990f04194ea93c67e54918c044a491863584a79185d6e8846d768a3190259292406255120f4889240cf0028c2c27b2a4d081d351118e08216681450e82641c32f254542e821a58201042ae986853f494704510849a0804113c292080411703f2f420a702010405fa007cac482980804108be7d40c01a7005b0a70201045fd02d888692080411f81f0005d5231c115921278201040f18c00)) (PN.w 0x2028481810a0a8001031002ad010b0c06110a110c0e1f031d1c0a32020836400614100a0400020808482170609071b0b09201c1e020e05cd109900083068c8b0f8586038c0ce90e08041b14031f001509090838521e041c10260e023e04100a1498641c084c1034687c482850002188c8c850d820e82078e0a10090776f1128e534477a4c0806d34963c1010a8f4c78664dca6928ee5492c945b054560c2cd972d38ec1e7d48c113901246460fb01230d8ba50878616a4448c2ddf132462a410f91592d87c2918bab80928d06f928a4709e9248e30755da2a1e1530d230c9a88891cf8163048e2da84fa46359df2923d1f58a2825234292382be4008a49c29cc43c189e4f24e1ce4a2d2303045f4d34d2968165272488659cb2a0106330a69c3ac195a4e4e040e4f68c313ef2224186d22923161cf91d1c52c19238da58fa8aca341ed4523c36a42461f06c6d128e2a3b093431319c49a10329adec8c61f25a49a540c77c8d391c161aa1a38d030ca9387ff43245646417822b1809ccf163a1047bda241c1e2a10e0c043b89ca4704b90a73c11c908c482928141209c5048101e080e040978427802539451a112061069a0804113c269c0c1027e00286790492080411f808e0057139d400ab05049c080411e8084541ec2c454055212602010422fa05142b6a4741cadf21258201042ae8a00))) (PN.w 0xd08cd0fe1e340064f06e9ef285c42438007c3c480c6870604006c28ab2d3bb40d82803fa13f901192d916101d080a000904011f0c02045690d878583091001068380860f094a48142824482c24107c1020201c2c24418a89cc9e548c7a451d2472ab97fd128c0293cd3461707419c64e3c17b9d6d2d18b81645a390c4b8a9311e80b431a3120673ccb471312592469890c0b3a1d1823339d68c564f0c6acac8c1460219202a255a8b2b1ed1b4523920bca44b2605317af86500c34b5fec7470378219a595a065f232b18373c876988d2c8dbcd30acf21b05a6121024b534c2727d2c86300d041668caca0fb1765a6071558fe32825049ab368c39bdeea4c18bf728c698950a1c32ca016c836b19203474d55b47060564a0da15830381ab370987817d148c0dda9244cac3044acc9a30443e20bb4a18125ec96565422dea2ca895039848c7ca6c4a2b2504ffe068c3e93a02241c0c9392315050ce832a180d8a926028760c33b0ac9c2f9d15a5151014ceb6c98080411945f40301024c080420cbe81c1438450298a04714231e0aca0502026081284088204282714fa80798c23d5002a380b0924100823f8103424ea220532809450471423320ad40541028101390094403e102a8134a7aa00ff491e68018ed41260201047d01d51125124814547ee52602010461176083e41a58201042ae9c68527b440a50201044f1a60201046117c8e9740a58201042af9000))

set_option maxHeartbeats 2000000 in
private def check_chunk_32 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩, ⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩, ⟨1,1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,-1,1,1,1,-1,1,-1,1,-1,1,-1⟩]) certChunk_32 = true) :=
  ⟨by decide +kernel⟩

def certChunk_33 : PN :=
(PN.c 0x9aa955 (PN.c 0xa66565 (PN.w 0x1f2449177f0418741c1800658b104a61cc00da8118b92828c868ae46c333202c6d472f314a803e120505d8a8676ce22fe189a10443830fcf4c1e7a49802728557a5b2e062e1105e643905159c3f8321840a0b020b05066a2935a09425e529fdb109982c03f6c942cac38c0fe86663440002892159fa55083f0c127e110c7f034254a65250f19840002bc9001400b010382c9e85108c1564f44f0c8602172199514d1c287b3f2b0535d3ba231f311b08a8883e2264a854302f9dcd842b2a26b1cd69836d03c7ce44b2b0482bd6225a304326419104603a2a45958c1c3eb7df0f81057d431a30403380e17c54b189421e012258b205b21ff1184fce700da30d86985f930a898131ce66896120f2225889518fc785c5d958d9d7ff0391305946eb91887c060f9bf2cc2b16431761a6149407e0a3c5058114dbe7fa830302764713c46040577ff161f151af062318061f40c65a25842a35017f06c60c1df63183006eac6a52c4b290ccc00ca128214ecceb2a09330ca3c6230b1c3539ab1181813a040aba9f158c4458b462a128bce4e1482e6d7b6b5118a1297ded9f14182e03b3e1c0436296967e247280d0c60723811a58d927ffa4912419dc5223f8c94146165228c14a0402089e35051896ccb3052c100822e8d5a8158963ac149040208fc0500f9b59f430534100820afd2c1056100811b2a38dde0f60a5820104551af5006ed0558296082b080408d544c040208d5f00296e4910149040208fe04c0402088dd053340b3052c100822e893010082237c04567fac14b040208be25051897adb34b041584020450aad478d3da58a118505628290414060603018081c51723b06cfba61a682010415da5820104455741cb161580a60201042af9600) (PN.w 0x145670fe0c8610282c082c1490e9a4d682509794a7f6c42660b00cb320e4a64fe18260a5c1a281c0c1218a33202c6d472f314a803e1205e302ba56a224241c241a1a06f900159d23b67117f0c4d08221c187e7a1393924c013942abd2d97031708829cce880d088e001cd808fc0c9c34344a074e24a6e5e14280c241618f9002cc721d0b26611f5f0530802e1204375ed0a4b3f04d12c68c08799adcd2c20283bb8e84231eeba0ed2ca4125bf5088c2c0ac45d342a2251b5e867e1c0a9c22a18a51ca568c103bf8f7142b16d3e4db6544c3c3886cac62b877699c8c15ff88a89c34d0c9a31406ac063290307d9a5160c0c2de58cb3e04086ee468c7d2772a1806a5e91c68c0c3c4dffdc2b1bc959846987f217524b2b35204b63028490b8cd306c30dfcfe82c08114370041b18fffd416920c1b7946cc2905116aac9e0c0183469ee512d1819625da58b0270944b124601119299f958d527731b044e47ad68c55499d32cacabf60c35a58dc1c748b2a090495d716258493df08170f8a818d7959f0193cb8d3290405da2ae6230d95db3e34c1606d20836258c0568a5290a4a2015c11a39f8981299268201046ca8c615bed829608041154696080411155d2a591b60a60201042afcb500e2bb40a68201046a2260201046af808951718292080411fc0be005da49029a080411e88980804111be0dda4502960804117c4a01f079d3d69a08041122bb060a37611482010815fa68201046cacc2c082960804115669a080411b2bb0b2d50296080411576ad400e6dcc60a48201047e02602010446e802c9659829608041174496080411145d0659f760a602010422f9800)) (PN.w 0x54000c4410204c8018183812701a0c3e2c0600020602200c2818c46c1824801448545c1430181370040422021c401e00061a02080ce4247c0800202c201c00002880180838f8101060482840501080607010c4c389f84706eaf0980c0919392b1962524623e508ac4d092122fd12a28be724e39b224a4a7840a5a0d211904360949325a94b390b2298580aa530e89e89c93ea11d0ac0967a3d24a0a025ec4502e25fe22d2b16e2524a5ee518fe02095150419291e4b9296642d44846d7fca39f96314630700f0c08d9312604025239b30518d8240a31785392721374278520fa530e5864978c12d1471610d090e8c3a81362b1e028c8641c49c9c240148c882a852cc4588ae4b040208daae0969052c1056100811ab8c60810028c2827080c0405c2020a1ab5803e13a414c14258a124508c282a0814840a060394077cac100823655415a414b040208aaa6007f4014c14258a11850503027080c0406142a7b1820700a48201047e4258201046d5342e8828c2828080c0404c2020a35352c105610081122abf80298284b14230a0a0204e1017080c282af4b0402088aaa8d79052ca08e282b50141009c20442017080ec85574b0402088aae8e71600f821908a010084157d305096284614140409c202e1018512d5021420a5820ac201023552354147c51850501018080b8404145e888990849608041154459a00de3f00074421260201045f026a0029c96701c7c8492080411f807aa00ff20a48201047f01e00))

set_option maxHeartbeats 2000000 in
private def check_chunk_33 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩, ⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩, ⟨1,1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨-1,1,-1,-1,-1,1,-1,1,-1,1,-1,1⟩]) certChunk_33 = true) :=
  ⟨by decide +kernel⟩

def certChunk_34 : PN :=
(PN.c 0x96a956 (PN.w 0x1449872000000fd65b4402015bf45a2ad39c02e8205a3863e1883197228b9a45531882130bdfcfc348283e7426042a1c3e00000c103c1c4048e8d4ca064d8d9500001fcf5643c870c1943a1212161a0000282824403547eb22ca8d921fc140000d1604c2d341054b58b3fa906b20000199fb3ad0d2d01e80194c07e0034006965c4788053d84a8baac2ef8000022fee6223f21d023c181f501a3c001d5d097f191d9d50306890890000001018c8107a46b8b30c0f081a1400001f1d1b010c587c10b8101848b828b8c090710090503beb60565e372e000033164d717f182b90c03020d0500000d8d858f87d5b74fb20560c21744ea4f49060563041c8420a182fc9ac4622208a04d224128c28a39f08c1683ee16888c3a289558ec462d6dc5496440d233ebac42b030c45bd31da300a0bcb9631352015281e83881c0c95f9ee6c471397bc0af61402ba753bb911c181ecf0977aa41418fd19c511860f03323284a481916d674180604674de48a8c06e89a05d448464db2f14e13920737b50f07414ce2e2be88c020926ec9dd4a09884fe3c0890740f4690bc25032ceea6aa120284d659fd120add9e83a484e43867aa460e562035f62423d62cec1f0944c42a81db88c2e3647150c46462853b1021102823b69a30d4827106f7816231406eb405d0ac4c2a555698903c57deb0c54149d9f45d84e0731994414462a5d8323a60f0189b41dc308c197cdabeb8903087c3d3045e82a23b19d168aa067fbed61110201085f1a48201044a704c960258290284628158a0a0104c082504110606020260824c138a741c8c664060a482010430f215105e5af5a55126cbaf5a407c206e04c81940201082afa48201044a786efe24d8290284628158a0a0104c082504110606020260824c13ca8aa00cf1b8689c0c7889d689a049f44a618c0201087f00c00) (PN.w 0x607840d0a00000f8e8d80860c49011b021012000007151b122006523a1212161a0000282824403472045c080c245c145c6048388049800818f840d0c00000c8c8f880e08991500011f0500001e1e161009200306890890000001018c810785e10b01081f020000141804120531f226042a1c3e00000c103c1c40430448e8287b1c918a814974903023e82462825075158182c5a5b271d0565d14029ec1288c15cc3e48c4443b52461720f1523070c60a91c4ce6044903e2477a48300432908e9f7e248270cec51103301aa89491024908286ee28cc15950a415987a891804380f4480c8b61a462d2ed2908c5b70a2521ad128c461afba23062e07d1281859c88604c22fe4440a74582482218db91381967bc91c1b6ab643c31062460193a004504c1a2b22b131bd31230e8fd8291c90206b48c06da47248280e205241d45092b0608e46064e48085ea0e06127b12e2cd02ad905241008227850a885505003e0818a420e06810ca010084157d038256a513403a2515400904349040208be349040208bb0f06690520508c18260c0e020681030081850d3c89c04dc289a0394210c0201087f00a00))

set_option maxHeartbeats 2000000 in
private def check_chunk_34 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩, ⟨-1,-1,1,-1,1,-1,-1,1,1,-1,-1,-1⟩]) certChunk_34 = true) :=
  ⟨by decide +kernel⟩

def certChunk_35 : PN :=
(PN.c 0x9a9959 (PN.c 0xa66665 (PN.c 0xaaa555 (PN.w 0x485090890050b820882058406491b0d0f090b09071010160e203e320e3e0a12160e100a380600382ee4703020800c38186c2c3c1c6c59c8e820208888a8389100b08040b710f0c060919130312200e02050a72261e1a2208040a2800141c41880205081f19121c1817170512b40586848f8201068d02060a0d08091254461644ac3a5fca10e849946017e9b12393826088a007da0958223c76918f45348c8c7bf1391dc4249d07c14618097850e8e0233491caebd3a48c601f64a078194a4543c0ac51894dd48c02050a08ac64724a48c542f64741043dc48c56d9f42463507c28e8c7620a47181c38924a3a650a8640493e74947e204528f451ca08eba120642f344540229ae24804063f1130e28214a4429d2301cb664aca0e00e4523b0b24ac6035284921842aca2b06e2dcd238e04daa8941030a24563a1f8aa2a22742380c5f28918a41df444a1187e58b086a500a482010415db051411c829408490423820ac2020205f5005631841490402082ab4904158402046aaa90b48292284614140407820381018100c50eaa4914230a0a0203c101c080c080628685544fc8292082b080408555490402089eaa37b1051c508c282b28140407020181018a1ab8701f53b20a402010422f9d151028b0155a012402010422ea502010457f0146cb2a803e08430080421fc0c01f5c0290080410abe502b2673501f5df2802b0e621a502010401f9600) (PN.c 0x96a956 (PN.w 0xc4454806c182024707014106048f85828c8985818d0b0b000f0271c87c240c245414305030480058afc8d878703030b0f82890a84081101111f0f10010e1c07160b00141862402a2c0c321c08181222040826c4502018002818046468447c5c35c868100030f8283020e03000082a18810340834684008387c240038c448f80818a8586800e008e000d44c11a0d0910201c000b1717000026921c2a262840401c16361a0015094478740c5c78503c107c0400607408d464509329002c3472480424150b6504a0d0c21b016a3e524a35dd4c91c0491b525a314af14a8942011fe95a3a3084dea3471c0512ef68c4b3b812490c5f25d140f04fb2904ac1a7a43a3409792463805e851400821f0fb2b180e17ee68c562750b6c947d034920c0238e8605469ef44a09f25b22b2bf523d23958f0d47b2b06092d9163018161d24646107b12523045582b494710f34365650191892ca894d1534966b5d64747088b04564409f904ce0ac12f548e30112474d2cdcaa0958e820368b452bcfa28c51d6caa4847f78052414c3faa8706575274823809c4a405765c4bd805617841490402082ab36a008a488d3801c1920928100823f01003e1048a052010082157cc8a84b64c8393684c0aa0be720d2010082117524508e10461415940a4104a1818080e50930d04cd8814b04020861e4b0c50890524a08e28461415a80a420383018080e50eb8490402089eaa05ce2814714230a0aca050101c08060406286ae25820104667846748292504714230a0ad405210240811080604041e2f851c00b6a414914230a0a0203c101c080c080628755248a1185050101e080e0406040314342aa21f3a05241056100810aaa9608041129e1067e50292284708230a0aca05208250c0c0407284f29600) (PN.c 0x240000 (PN.w 0x3e160e041e0220281418002814ee2271f1f16044c5f0b090080502800879009860909840c8300870c890f1d110c140a1a040f0505205de216081c3e0a16062c0224000808c2a20040f060a031917000a1901ac92162e220a200c04140e0c0041e8e50c40155914a459fc60980422202a02183e1e16043c1428000cdbc4245c442850582008641c288013134292cac1fcda9a31482bc5532b1c64f2523808c639b3494715f16a638323cd02250808882d690022bca66d307019e91da395947db13471806c43d696190cc0a2b28dfbad2594944da918ac78efc5a3141ba5c8a4747ebe4905420e82474611390f6562f19ef24b181d7511203823aa918a97dff46a56091c246060c24eb6564c11d2ced18101de9dd958cfe1c4931243bc8c1a40209a5b3b1e190fe29238e6e9dc874702c184984a5fafa49460da0be64a089723a4c480758716963338062492514c6925234342a894645852438187a0a248480ad61060083c3c2b2b1807e68b64a0e749c21e0c0ab1d1492a6091901e69650e0c16d0c9309cca424523c78a5a282809f0d354f0027490524508c2828080f0407020302018a1d54861812e20a49411c508c282b5014840706030101ca1d708145042c50290080410aba92284614140407820381018100c50d0aa88c2a9241008220aa8aee424904158402042aa9407425034705505f091d15101c86900804108ba61a10bb2d02960804113c27d40041911f8009cc9b50091c241a50201047e02407f5ac8290080410abe8aa02b020a50201047f01200) (PN.w 0x7c2c1c083c04405028300050235340a3e223e2022060440201c3d88840c08287c0c3414481048000015e54140202243e222c1a1c0c0e0244243c744430502868103c1414826708a80860f8785810f050a00030280482c5c4414401808281c180080314848b88850a0b04010c83851002cb087c340c4c2c2430704850005014a64252cadb0d848c5208cffed30216d1b48e022fa5fcd251c61da2d8e0c89bc6894201c7b75a4008e0b40b4a24063790e00a0bb891cac9affbda38c03761734b0c1d39d159404cf6531d011fcdd23140507c91cc4358a31594537eb220c1b8351595cdbdc9185855c444a3435b322b0610cd9d68e8c24c7a4d30641443c992060397c8ac5f474743a326b39a462a80fd514928631c918181806b595930284de346045d8b1158cd7560878646b0048e380a0112d1ca068fd4928c1e8a0ac9411586649633e3ada23186f42948c0831f6d30949d4544a0ecc08246381972988e0c680ec300411b1c5958c05f60032419226cd26148a1329300b738d4320259b422b1c3e859148f193e08a407199a4dd241008227aa87c4414714230a0aca050101c08060406286ae260a124508c181e040e8207010340818081050d0aa83014814904158402042aa9c07c170140a402010422fa05142a7740a40201042ae9868435a040a58201044f09c1576809d15010bf4741c054b106900804108ba7d40274491b500194c41250201047e0306844548292080410776702b89e20a482010415d9200)))) (PN.c 0xa99956 (PN.c 0x9aa955 (PN.w 0x4091c0a1a001e1f071d010976b23002143e3c1e101e04162a071a246c7c0c2424000058284860803fc878f8083800200860106080f1ec1031f07000a0c050a0908062006f59028280100188008381858b02fdc90c181f010d041d1a051c1f02cca2160a40040c164026143234174584107c640030285c20083020801762436360e1a0a14163018203841814420381880103820643c3c2454313f432081a163e121a38382c400c0e8721f0600051d00011c0c121806b2220c3e02383434001e321200287b847c10040c7c1400584850482021f0430120234340c023e003e201b66448118f821029209c1420399593076ec8aca0123e999580a5fa6332018b7ed123a103214a2005da2d68c388f42a271861619158c0b6efc3463c2f428c6479a5280046f99d95917e446920ac8c523d94800484423482063399141215b9091c83332e4561d12c8229289f05114910acb69186015b3d1a513827660b462b08a649690520a0df4d24a01b5d21a3140639c8329185008d250517ba48b261f5ae248141bb7b4d1cac3da6489203e3cc42052010082117d830288051810082263500005dc7403e0840a420e23710d2c10082107d2c10082357c05824118040210fe04ea0034708149040208d544b04020895f00a290528508c282b14148409c1044101e040c0808145f221510bd0a35001a97489c014b650696404a0c230a0ac50520822080c0807146e2b0680700a59e128f08c502b28148c09c404620184010507ac491506d1052c1008218fd803e42041290402102bf610d6a014b14250a0a4204e101e080c08062831f258201044ef82564828e0804117d0841c0babd201542b58412402010422e9a00) (PN.c 0x999999 (PN.w 0x31f0d160500070a06022008040d8183088687830310030f041151051f0908060a0902030a06100ec20e3e02141018000816080824b0846c7c0438340810182038584b10263e00020008000806280828e80b00110711031512180e20041ae220401c120c0e140a0e12361a21442c2800805c042834381c403dc0020436041a1c3e3c04200c1c24847c10040c7c14005848504820f2c848202808b87828c0c0210000329021f15020000150c0e0420101d023460281b2d4484022f2a381c502313860d489c11c80e49056140ba4620106d924138227491870115e492563a5ca231f0417525101bc98918e4378a5140706887c20419043e3228247c60bf4a31802294a003b35912050b2bc8a0141c6f45630a76b2462b3f7c525138afe48acac42a848c505eb5a4a0a06e1ef68c0045242282494a29071682b221221524100819a8ac0621c244030515d22718111d9140e02df48aca0da9f48c144ff722900300c9231902a12b250a2e5230a9b91391c0612ad20100822d7407e6414b040208be04ea016c9052410082355128a08c7829101384088203c2018200e7892a88af905301008215553380bba53a802aa424c082304060101843715245458049c1008418fd35401444146141384060201c101051d52980804112aaa07020a514118f05220270811040784030401cf155c96080411641f049f502900804108be96080411641d38328055096212402010422e9200) (PN.c 0x96a956 (PN.w 0x55fc040468200020004019c01a4244a04f43a104b0046362a3a0265a4dd8c04e474e4004600260122054af91018a3f87011a07230511023e298440fc51fc50fdb869c880d82c8ac931084bf8491ab162e1515448923005c6700467f020b2519020852fe20026ed26e0270f880e8200b1fa147f611c18266318101a1c668ba2b6029616ce2e925d0080fc18e3a4ed4cb1640964b055f84e00b0171242c60602ff745a51c8515492ce6380a41592dae23361fe58238300fd3cac9870a10449050084f0ec9060894b4564a273c78cac889e29e1900c7251e8d814638443838a2872482408c13e690030a8ba181219d69118fe5af29204828e94403819a8a282542f4d158b89621032b271a8c12656522ab266d18ad062c69a3139c02393362713409138c132c1c34a0a07603366241b08b829186047c7e994938471583480714970569052128d5aca404c60f21920782c901346397c229a7228e6a2704a6af8a6564c2f5d84ca4882bebe1a51011b074b3c2b4a67d2305704bcd33918144e125003591bc336250a13910020e6a103481c0afc4068c501dcafad2080871d598f8427694232b281092066d52c100823283c0dfca05341008218795540869f20530100822aa920100822d7416df62052c100822f812c100822c83e090fb2c14804020845f56a011b86953804772a09185050101808078404146e2a60201046d557ce6b40958201046aaa48201046caac567a40a6020104555a58201046507d73b740a682010430f9000) (PN.w 0x7f100137693701387c407410188a912813d0e8412c0118d8a8e808706a820e2001dc145c9097cf1d5e4784ad80a585b38ba49740203f0615f2c8dd8c04e474e400460026012031e3416fe0204201000040e180cec1103a3b532c5902592c157e13802c5b1691f801ebf0191c0399796031d0859157f01011a08000800100670116510a3fb08e0c13318c080d0e33031cc98440fc51fc50fdb869c880d831344be440628fe1c04681c8c1444f2b7a077f000f220500160714067236fb90d460a09025af62694886467327192c11dd6904012e04d941f0806c2646a269182ab89b26241978a1656441cec2eb4181817d65e64e31059160c9c10760e33388c51f50eecd28a2311de592100eb52832901067d5c0e268c05d8543261c1299e364e3812af08d18ac490e9a68564c0a7916cac91d60b09949133e888b271a3fed0164e0e152a62244d3338228c6e7a6722b0a2abb0926230e033efcb321c92db52513dbb6d532b072a39257226840501e1b5128001f53a8886c020dc21eca090195fe5a69916b34918d98fff4564b9198d0d2828d6b63ac84a466168e6ca460d475f5a51005d7e3c711869dc448d918fb29cff346270b3d256e230c0206fadb120ae2a05f58d0c2a7e56b2b270896a786314c0402089aaaee9fa814804020855d500f8dd3881290402102bf54e014bfc814d0402089e148040208b5d0111ab83052c100822f813010082268aa491fa05201008211752c100822c83e5b6d90c14804020845f5550047969b5115153f4824c040208aaa56a0045179305185050101808078404146e2ab5022f4740a68201046f0a60201046d55495c0898256080411aaa92080411b2ab56e810298080411556a01f0853aa609382010831f9800)))) (PN.c 0x240000 (PN.w 0x24105c1c1c507c300c7010604c8d4a42e365290126aa20c00fe340c46a122b0917127f0a176c3842010986535a68d9e8a9405ac0817004017d0c9d56431843c4424f938c8820010f043e0e0812160a14302014141c106aeec443c38540c7c3038801800182f7b7da69e07389b8a9fc0162e1d070d6628dd0dd4d894585c900600c5988b4888722c01f8b128b88a60f0511d1e810302c100480440874207c10146d61b4bf9bb3189aa2042421063033f95d2e091d2f561580311e421e093310223b43f9e34bf022e3daa018701885840f9fce0101040417c880c336f436040022120c0a40081c08202659c8c7cf450783dcd402db81a0025bf490b5a1b80f40071cb58416b8067488a43869fc1c6c7520c85000703db144d2004c1e5d9d85403711246c781d3762d18e009679d5b4a491763de4e24940284806f1185d998525a31484863c9112831b25d55a3155433e0b2928b4803d656300c86528c4604058c5446158e8529f349128ab3407d9a48d6f3d5ab2b2a085978fa23141941c934b011fecbd4a23032b3a64b28257ca6ff6948e147ac7ac2b06087c0f462313e0c27b34746f2af0463a38681f44ca4041e662af88c1dde922490104751cda258e02bb7fc3094104b3657f88c440d0f1c84471c140bbd696903bce1594482b40517242258c24c9e91ca735a5e5a39590d02b7311c90394c75a59283320b6112ca0166b79185650abd526d211865af7438544963ef24a1d5149ff61803996e6ad2d286f947938920e4920fd8447010fbf4f7e0c008c1e7c3648d402af45468aa0dd3b90430080421fc0701f0cc24c60a402010422fab5001b74f1a7501c2a341248201046aa1c154ae95859d15039803984900804108ba814517e2ed60a40201042aea007ee2b640a40201042af8c00) (PN.c 0xa565a5 (PN.w 0x38870d97ba810dc0391802201c791c422e53730f4d008020382b2fc21e6c88a2442c124c364efe065fe52050c548b1300ce5fce40c5776485878e8682058987070e019041aa89bcb596007c7d108ce8e8c0e168892adb3952ac010a40c0407b725e11f0200070900051a060c1012734ad0d068f000c048c0d828f81099f004828493505f529fdc120e128b07b49833228b39859f8f9b024013bbe904011f1a0b040209060014061273113a71d15a1bd8d014004129c9bd90b051e04020320060315100d3b821a0e0414063e2412400c14061bfa21e8c8a3bfe24c0c194452614c496c91c6055f531a625cba8bdb4c2516890d68c56b68696d18b0a4df48c4e0f3e3cd251cbb42d994942857087864191889a58c8fb65cb4c1d1c583c68e4a12a910d1804145033589890983f5ad2c74110bcda30c304bdf32b1d120e396988e4aab16d3019052095940f1ead891874358e7d8c8c04705534b47bdd4e76908cf6a954ca0968e3348e8ccc1f1ad18a068d1a5920e8b9da87460144951a395af9300b47477005926230bddfe34a1d45845260c187597b261ce45d9240e915c69b471e04f6686503a0bffd2d2462411bb5a480a71276b4a473e407d68c3921a1a49283ea5116920cbc21b2d2d2415270218924c7a536cc9464255169a380989310b66a1a1ba520a60201041dd975009e7e47544197391f503b08941a48201046aa2007c2f4240a40201042afa868411bf40a606128109018471023080ac405208220c0c0409285f09c07e315340a402010422f9c1547a4b4701d9eac104900804108ba8d406d41522a83433f410c0201087f024684223340950201080ff9000) (PN.c 0xaa9955 (PN.w 0x4b021a7f0a150d72224405141bd2aa0048fa0c2a03003c80022550c43c30187c1c2c04684038001467e04c6366ed6360a6f0070dc10cc0c1126f000b451f081d801e54183ad3b22e78de3cfe48ea38809044598904b42071fc40b41548b8e06404c24bf91988c168c199e18321a360d894d004e29147f403180142429b84226241e023e002a203028200d648569f1b409fc81d410783034b4da8848a0b8d8e818f8e0e0d00040afea88a00e40dec252c111830490d4408907bf8298bb37b7259a0bb80e995d7f4e1270756c69560a363670e28cfcb210fe3cc6103c10066e3b8482302263e97349261140a0696928c6b68d30ae31b621949413e03fb2219049cff68c0afa38a2b071b391a656504312cad18a06327dd8c0221d4ddb4928924f276943231462cd18ae194248e8c11aec8c98102e2ecda612062362b2707061fbe6963234e82cd30647b4199948c091057b2b2a14408569810556fbaca00572da25a30c0c85b9b4c2319d6ed69a67722460046280c1a523a2acc9b470115c8c268c02abdeced2d1da6a451a48c628fa43382b10fc92395a083c9b2619d55c117942611462a0d4665632300ef30ed3b0155a78829a0804102be92080411b2abbbb20a68a118504e10240811040682030101ca1556cd4052e20a48201047aa1c07c91d94801f6425504900804108beaaa036420910201085f19f5005fad48d4005a7ab6745418e510692080411aa89aa081ed1268201045be80367349d403f4790630080421fc080550ad20a40201042ae9c15472564701d2ccc91d15201b141a402010422ed807c36d040a682010402f9400) (PN.w 0x2a1e3f8d10b887000917848002b12d081c7f102d05522e38190104a350786030f8385808d08070002f3a95d7f4e1270756c69560a363682421832789e2b0066206216023c6104483dfc14c5d9bdb92cd05dc142cad3e36813f903a820f060696aea90f5e4c7f1f3913184c020b376172b654be38fe74d2a880c060958105bc002d147c207600795060e81fc74fe4662305a30667860c868d822e5bc81158d44652d99da005d0a51091401c81bd84a5822306092199410914171b1d031f1c1c1a000806c41233f2c843f8f31840f04019b9bf14d004e29147f40318014242919824124633bc8cd92820447c7b460824ad856925108712ec9c1c111a75a61402419b3281e0f03d260479cff0b4d47306c0369632515558c74634b6544c3208d396d3098253bc9a395acab64b19010c0aa7692441d5424b493c9d986968e78e984caca02faba1928cc209a8a004dc3f09948c08da03b494635fcfb68c540cf51ed3067b286498569c5550c9c12a4c94940ed3ad3271c0f04d250c8d4ce434a490c2352380a137bd3474607dbf76560295cdf4d1832ca194948e7a9ed0d186026fe1da61208f8abb191806224f68e520ba45ac9061fc4e456542f4b9ad18a0465a69a4930f0cd6b589aa0594292b80014de41268201047d026a8125a249d4037a45049a080411fc0701f39bd1268201046817c325c412402010422f9c074312c49a080411a05d23dd51d1520e0d4741c4f6d908900804108ba7d40f043923502578041248201046aa2007c5a2d40a40201042afa40201046ae882bb740a68201047d10e00)))))) (PN.c 0xa6a955 (PN.c 0xa6a565 (PN.c 0x96a956 (PN.w 0x6040216021022180c144005b8a43d408c7070d1fc48c5b0149c2f48b8703828d8887810c1003050397481c30003c34084c30500080197fc878c00848b88858010030c0108f10a4a386beea382b1d9f12402885dee3461711a91158a83402fb470a102133654505f9a24b1b1dcfd150f9a5b8918960e394544a98eb2481f04facb68e3ed933a481c4172d231c121b48ac61cd154564c0a644ad28e08ab2456500d1718ca0a0d76e43030415d24b27343651494242e492918181d418e8e05d2a920e02fe7494520a483ed28a01e7ecd958ff0c74918a4eaec43e30124f2491c6a925110a8499892894a5e645600824d2461f529c5259315e5092ce2a80948e1238087060900343c383b7ea27183183d1412cb788928794280496343ad5a2b0afb7692313b33c492ce6710a30c263a28907026284545248c8a381808f9515808251e434615ba0612315825e90328261e5653848a282204814b0c250a1185056282a0414040603038a1575281008221b880ae4205185050101808078404146e2a58201044a78423e940a584128508c282b1415020942030181c513ca8aa0119990296284a14230a060402a101451d50940804119dc4e0f20a588124409010461015880a0104a0818101030fc449040208cef00997a8118040210fe04b08250a1185056282a0412840603038a24c341851a610d0c11092c1008218792c10082333c3b22414a0c24841183056182a0411020603038a2f8584345e4518505010180807840414408e81878412502010411da807c140640a5a0129c08ea0461015b00a8d0504025280a8409f00bfa807c2b9740940201082af9600) (PN.c 0xaa9955 (PN.w 0x16061f18031f0a0f1202120839a21a0a082a021e061c2c004010080120b0f041319200208132004053fa2403c0a2606003e24142a083a0c4458404c801834005000185444ba88f050b8907848f83810b0403967907162016101312050b050a1d145226060006021432401028141f0ca4083c043448682450147c0c1a7ec80071005820d84040c0a830b8214486c1044181064302480580050c008b481a5f5c10e0e4281483915f0d2522883148eca4238746057cca518a8c82b466388084e0ac915b478500d15a391c3ed2907e0e42a452744824e182447a40292372544009842463a056c5251f0523a910ac300d46c50340518e026ad4986c18d92271a08b5125a0c0e9381804e5921158a8fa8f861bc8a322053c6928edd2ca32011b14c430bb71188e15a1464505639241e824fa8e460193d43424689ca48940804113dc451f20a30a0a02030100c080828dcc4a040208cee2094105305090284614140409c20321018100e28fc4601582a105301008201fd281008221a88194530f09450483c238a118a056502a081484070a03210181016c8daa285452824c14250a120508c502b28140409c2030302051a8a96080411021e086d56407f050849208041043e980804116fa0c6a208c0201087f032a83000a40201047d1230a0a02030100f080828811d66e1280d8208c824a04020823b600d9af10528100820aeca03e2fd2a48040208882e8d19ebe0016e2434c04020805f49040208ccf035110530f09428483c238a118a0565029101404060e04a82f818c30400528a08e28463c15a80a4204e401c080c0c05c404a818f58052a80518505410280813840604028a17b5241008233ac123e414c14250a120508c282b14140409c103c0818181228f60630c03e905281008218ed2410082213c1ae452450902846141594098203c101d080e040682049e363c2c54583820ba434b0402089e1600a8fa9052810900846041584040448aa200) (PN.w 0xf88aa1a803fbf0c0f05928a852c29fc1ccc35e4ac5d49a9496970f725442c43e1efe3e464894604a204ab025e80313821725b312d2f3733a2023e32ecbe14fedc54541a3e36219927514151f7f172f62526224461b4d110bf873b9626909a292020280a45087dfca504b88d14f891a87989a00888ab023893fbd02150c8b8e8f59277f3f1d223521321c6e1666334ad1da90a8dbf938c873615099247c90c1b223d168033161823001234b2621a46c27e46da6900b058ac35cb21a964809f3aeca01817120c489438f0f366d20708c9a19a40ad522433462a4dbe9a68c301113f8441d182867ec68c3809ef545c2b1f06c5feee240ff0a5253251c6bf52969656296318d291864442da302a5350e4112863a7dc05a40c27ccce32b2806b7a1d225a4066bfeb49181ff77b68c701ace54c7061c4d045a5030963d031128a85b6a49a315826bbf270741f791ab9a383862d98ed11894167545488e3e0a92921c4606c57a56670561f22dad28ad9b18a5a314545e60b2b1c07244e6215130730b9b471812b71963030228f1ecac9705e051958c02f4f03712d1810759308504a09121f5c2805090b3daa158317db501d120e03db28da51c066f11b1d1c3df4e46900ac7319c2c491c055ea4c2238e46d02234a05208585ce250ad7b5dcb66a01f11013660a50a11c5056282a0c14820a0304a101e04107817f4d500a4e50b0528508c282b140e04060202e080c040e28eb846141404060201e101051023a0efc6460a502010411da482010467680b25149e008bb6122a80115141a60201047d02807c21fd498250080420abe920804110de00efffa60a58201046f0a582010441878135cfd8292080410c3e920804119de02e30c260a60201047f0248a120508c282b281304078203a101c080d04093c6c7849b5549208041109e015e72a61258201044f09200))) (PN.c 0x999959 (PN.c 0x999999 (PN.c 0x96a956 (PN.w 0x100521a57001202ae344a024f580b220f3c0f26052b431c7f0e04d6d099abfa6098d369c8eb9033b5c412f3b0d0e8012365a052904487816b0ac05b4220d1606b298c07014c393429541c8e003580117815f341890a4801ce0f030aefe0ef60fcd23f05363f4171690c103e80343c32a632062aaafe4c50b858005d7b0528520185296464bc1d25d95c5a09c2924259924aaa23f8985878d390e2080570c3f191b13190129055d50c481408a49240e07757f34c49716bd668e3050feaad1ce01d0d4564d504ea25049961e96900a123b35c449280b39f265602818962d3074649c55a6128ecc6db4c292bef2c6500c7bd316d18101332ce988e0c1780accaca1f7e9fda30c371ef1b4c0646f65468e14aa1374d1c07f44a0d959396804eb4606c2531e6563866a748d18041b0b63688e4e45eea4d20a03b15a194128488383481846835968c56c8a8fad1d19d84ba9a6a676f0291c7099b0d1a30282791c47134e84aa949a383d4bc0c7010943595a680aa7c84b4c2b36712c69002902be4d201a15cf05958c4db07a348250f8e7963008e1a932d1915aad74908df61fa14046681e369238af0a56ce09013eb4988f332952d349c3a8c0592034065c93463a58348e3e08f7a6ce8a8215d49a8c0cb51cdc28514d78f40a58201042ae9c51692fa40a60201042aaa60a11c208c28290412860602031424c3578362530c09e0e824d04020861e4d04020894f08a656814c142384118505208250c0c0406284f2a807d3a3740a58201042afa482010467780135441aaa8235d2410c0201087f00c00) (PN.w 0x100521a57001202ae344a024e0b56a3a0b1b00514c131f4e7f0536602219bfaf32091801998f970012f113357f4c131a6d391d720676075ed298c818aaabf93142e16001713510c4852400e707818577f077bd76230849a9cf6fe9ca6a46028a24405e024e9fde0388caca8bc04ce3c48f0f070d04903fa7958d2713a0b90e2080570c3f191b131901295da2145a106608e60e1ec40b000209ac24a1480614a59192f07497657381230ac063dd3bda423290493b460508e5fde2238f889c19b471c16a6ba69030f9e702d34641b0135a4a31741d2b4a4920574464a095b8f56d346031643d9c15da378930a425d4fd8e8e0295963472707fb0064a30196c1ad1c29d3a19d9593074b3032b1c4ebe9d68e02ba6d9ed20192ac7c1a402857f4a690a4a4182041a315c37becb4c4853b43663a30130e48c60184803e9a303020d1fc70a890560448c095268e8d28acaf4189a38c0c292634c0606dbce0e26231f8f73b4d280560d765650541a64d18a0723ad9a40a0f5c7034a481e64d36503a1c0aa6d1ce131f148e8c44c776d311dbfb71da6a386322ab2b1875dfd1698571ee522d20941e7cdda6950263adb282512fbd1690705c2a22b2749d34b68c30e4c584d1914aa6e4d4e28b4b95a0530100821555228a775da052c100821575241008221bc0b4b5a053410082378535408862a49040208cef05307891540d7ef20c60100843f812450902846141594098203c101d080e040682049e363c2349324904020884f006e1e824d0402089e1480faf3ba814b04020855f4b0c091ec814c28238a1185052101c180c04062875c248201044b782970840a50201046f21000)) (PN.c 0xaa9955 (PN.w 0xf8a818908850e0d8507018d02b8887c340c147c14382068482870660543e02280a3e02200c0c1802143dd02147f1113091b00240c06168022b20208040a0c1e0a0a180640121d892080215803d27781138132f0c1082042a3e3820280e2e0e1c12241ef62110314130f1f14051c031e002ab22e1416003e0c263014301020392ea1814190302011f1604040103130f90a2b075bb74c69241672ca48460cc01465614121e74c603819505d8c0c024883b4d2022e99768c553cf022b283e0adb640369b882470ab3e10968c3017b3f8ca43811b04d9b1502254934a41b76c98c02561dba33c2b4ff5523028a889a32815e4d490f822605c1b282509125e68c4025be44c9c8d79d74563e1564dcd34d94acd48c562b2e54d207c5ad3c1a40c050b58b4d241c41f164c380e16fccac98792f69a49cb227c8ac60a8507194948adc689c6818acad938208282934d071cdd5b63e3020d45ad20e656ee450500f0ed6d3471759b44e3c094a38d20d8b6d446c302175a461510d0e668c0218067cc9c151f524962a0d3c6cd345c6a4de9b14c04158402046caaf93c829808041155698080411b5550caf10256080411aab901f51c95029208041043e920804112dc0d229d0294080411b889a0804116fa0a59b10230080421fc0a01f07afd0292080410c3e980804113555c71750296080410abb601f70b19029a0804100be94080411223b68e55029208041047eaaa021031158201046caa8b57a41260201045551400) (PN.c 0x96a956 (PN.c 0xa99955 (PN.w 0x7d564e0c7f0c2b101610160c058f11e23bf911a13191b13039200b01980306707720c6506010b0d210dc8d400e8607bc08a9189aa29ba2872f09fd3d4c11cc6410f999b999e8a008527bf9f041a11070616031c19c9a8001dfc4c041dad391140f8f017a841656fe4c0a44465854745c785873a6f80380f6f096d2e30182e060a4c529b59b0aaf95c00909110d1a78f1137f490e0b046424282628325ba2042afe94009c72080670026977a462300777c68a888e09744c09930970c9014213c3e688c02140e70ca890237f219c1593baa8801a76eac9a41c067588aca2aaacfda4139687c0b29221a59ff6480cafcf3cd207eb484c9a405150ee2b2b0e398fd1593396e60b481c412af168e3e67effcd18297e31b5a48537cfaeb461c8862aa69c14157e40d42b0a322fa8161c122ff32860611730428081305b7ec4d1805acd06980e0fd83ac88708cfffd94941b3dc91c9c973e19958c0229ce050e81fc092492381b7d2f1426072137b66745616aa2390607aa4c672024520a46276b48f56745209e9a4c27a04ff568c3ecd3bc2cac7314f795a78fe0703a34618417e89698140fa7dbb424183aa2d768e14592a0d941c18b9209d69872189d2481829a91569839ad2ac0daa68201046017f746740a78201040afa60201044d5547eec558296080410aba960804113aa20489fb60a6020104555248201044b7801356358294080411bc8a21a37791280782ed848e28463c15a80a82052202510110807c20302025e1261a1f88ca61a702010430f2782010463a80cf0715a48201046768037ba41268201047d0270201044a7841b2111828e28463c15a80a82052202510110807c20302025e13ca94080411223b10b03460a482010411f9000) (PN.w 0x24533f361825804f0f0a0b1805b26472feac6884024e5648566859049d8dfca8b4948854a998a1b81389a934035a0a982271b0b9c1382111a10160218051613131b111f04e3d2b13bf91240792938d9a0d933608cc8a4348419fcc880f08870374bf958d91b78218bc3323382f08710954457c0b804531451841030c824456ead03c1690fe46604a440a85fd0d6d01cc688839196121c81108b2b26252cd0f8c0df7289410ea274561446112ec906180b64903ee8c9246450af29c5e0bc51c7c6ea148c5676a3a2b2804345663e088ba3a29184c021238510e6ca3461887722a0808164cd30e5fd4a3050400f3b291c084790e0c2599892470111655a30f9d2bc8ac71b7bf48c39afe4a47351b8256300b769ad30284360159403042d5132a24f8228c6c76453828164b4994940dd2a85010226a019f930349492c7422561c329ea481cd34d524979ad94cc45408029e084c0424820ac202023951241008233bc0db4414d040208fe04b0402089d510201e814c040208aaa510d23b90530100822ae9241008225b801218a0528100823711301008226aaa31402052c100821575281008224477a18414904020823f66a004a905301056100811aa8c61805720a702010434f2482010467680106249aa01223d049a080411f40a01e0ea28e5027100c081194056f02518279e0a880521022181518930d0c3e694435378434e04020861e47001e2940002b19d5503e990d3c100823a81800078053c10980849041584040470a1a00)) (PN.w 0x3e0626243e1e14122034282d7d8404101c3c04287c6830183020200b42a1a1a06160e020240104034201f21610030d00081f00010a01110ce35028f858405020d07018083080bdec87c1814207c28241038403849297543e122a101e0c1a0228342c413a047c18281c54706c28283020506aa341000101602400a00043600202871219121e1715101920080314030a2290c820c808f848b8a0c100d0c5b6904021f060206170c0a0c080c311350c2b14238fa065630b3c8aad28a040ca3da40e0713efb462b2ba2b564a0e456e10d1860b427059282039d1c34e310e995230084307cb39184bf490f8c020792b2b0133a718656140a3e5c4c4c0a0899e58e24829f95c9b28261ca3d241c30e9471c0d27ef630319bd1a180f284b527238538adb29295914125042b2c2b32b071920676500c288f56d301c9558bda314881f02b2b1f19aeb06900a5cc5fcd3938451051a49c44652924601e0cf1a7181c0208aca1518281a30f825217b4e2a068b5668e3e405c00d18a8213635a48e0919eab481825f111698302037b4d307011e1b1a40f99736234b4a0f21676502a0acda0ca094127a5da30a83c320b2b261644b468e14ef5a74d1c9db0334705715382689208041109e059f41029c0804113c2a01f05f290296080410abe9c080411b61e044f50292284814230a0aca04c101e080e8407020341024f1c3c920804112dc067d7129510980841250201046e227020104418784dc640a482010430fa48201044b781798340a50201046f2260201044d55410bb058296080410aba94080411223b1d841029208041047e9aa0bf6952482010467682104541268201047d01200)))) (PN.w 0x103e040a180a0c282a1c1a18c7843c1c24403c1c105c0c801c0178480838a8881868e808c10038d3f590308178039374a236800271a5c088a01858c808d9008060a0506fb6828e0e192b091839a73248e1420d6eed2cf43fbf472105dd9248183c7152394365848c0621709414029c9634727d10b52300b24d691c396b6246c0a35b82491c484c5238b982388a890667f44e4e0f4ca461cc9c65232207068918fc482b44e248220227172272524c625d22928d0bbd149206a248c0ac3c1749272367e23606131c1141186084918ea418990c03dea8aca012b47da5a20782c89412587548c680df7a2b1809a55368c877a04f863b28920c1ee0e8d8aa7c88e0c5d13891cd8b14908b9d892b1cd3625138f08afa92c74a68048c5610bc12ce06252c959347c0092ce8171848e4021a621d187ba5d2493b86ec8a470a7ab45228fbc4e0ac12e84e12c1008232abac32414920238611850562828081382060402e100e04124075d4b040208baae8268e8146141404060202e101050bba96080411155d10d690250080420abe920804112dc00add10294080411b8896504714230a0ade050101c08060407506caac146240a5820104555a0001b88c6a8043104125820104551258a124508c2828100c0c0514640fc23664b01f08d212482010411fb0515800a59e124508e28463c142409c404a1018280b8409502a7aaa8075bb4ad40659210c0201087f01200))) (PN.c 0xaa9595 (PN.c 0xa6a555 (PN.w 0x199a818b394013838c94841d0e410b090a1b1c12150e1f0c180c083e1058d81850104809001880b081acf480044105c784064807c1870382ddf4222e041c263a182800401c1453e520d0b090602010b0e020a200a44bb91da606b995a10186c009a69932890e8e6c88ff22f2b4b31124a34010a1b4a481287c969009e90170ca4a0600fcd93822bc157b1c190a133268c526dc3a6d1d18c2308da422a3bc291c702598b5a3110c4bd8b472705a65d6625648ea2472915086d6563a2b8a246232491686564c1fb73cd209cf61e198c02358f3ab48467d665c6940ec73296c70103e3ac5a423aea1263261cb2c91230b91919fb49190978a765208a5a268cac3876d2719413f25cc8606076927194920459f034818697b5c68c586b15a492832807668e3017506ac881c1ee245a41b09c8492422fe5fe9a51487da89348233b5c0969290680910d1c90354bcda302300cf4b4a18420f316544947992462b71c9ed6564a0e0538ca4769c5d456500f926ed1864a4bee59f959c3948a498240e299583bef4c9b2b2b3fc5f468c4e33370ed1c80a793f58c8c06bc47b4a0859c89d69209d21e98dea807c14a240a50a124508c28281013080702031e117d3a804305a5550049268249040208fe04b040208aee002f69bb0524100823781285092284614140809840381018f11ba005bb7860a40201045d12807eda5240940201082af8a00) (PN.w 0x1612143638242a1c3e1830181424407018645078242c147c2434550878c85038407818d0b900c06074109091205091f080e0b1e0c0306d21a220e28122a0024142040103cc42c6c0c28082404800c405840eb4864a085ca25240244bec9189c185948c463208246190bd352311038528ac1cf94648e4034cb2462b8a54d138209dcc92519469b4908ba0471821559120cbb412b1d103a915854fce891cd8628930e1d612926179b524822c8168ac61807248e480a2c22b0e1a3c10e0486fb29209c4e404564a0b76a48231ced1231492dd2924235f73452480bafa481c0a501230b88820920616b1045449d01c1be5d25650136ca462c32f248300c3722b2b07c0d242332b389211cc4014944706251ca4381c48e4e213e24948473b123a31800691810cc50494301b7526096080411823f28029028471415940a440501027081184072819fa75004d08292080411fc090080411145d1f220a594128808e18461414820a0404e10260c0e04093c22fa66802f8a75020ec8492080411bc096504a2023861185052082810138409830381024f11ba0e762c00007021240201045d17c000654df500c8ca000024ca35003888896080411b80a01f5d420940201082af8e00)) (PN.c 0x999959 (PN.w 0x340c7c182c04340028801458f54c414080a181424003e0e1a0a0a81442000a121f0b001518080a02041d5e10980080d8c848b8d080d10070401a81c245480045c68100c201400652a42612000a16021a400238302066562171f0d14101602020f101e140fa5905888a0f850a0d8d01890c0a0569c8c430bc988200357c004d8060c54838f81028900818f048908090ea5086c1020243c0c281c5004801058db5004c08c23c50a6ac628eb8401864342810147c44348010683010ccab43494115d12d19595f137087810452c09a315eabe8a318042b0895656503d08f0cc0acad764904a0f3ec8d185cfa3bdd940e95efa9211a77ce69a40c21920a324188d211158b94cf57b2b00a6b06163a00192c10d289446bf79a41109d1ac3480507a30cf223138ba5d03483f04b052495835099bb11c6025e7b5958c18b122b4946beae7f6927a276b247203571ea652481324f4d209c3efdfd95932f53fab252408cbd2323145c42b490406e53ee224a3bdfe2cb46220f186f68e521a2caacac9c71097da4159e595c34624102bef64a444206a49281962e56906c1052a462a05f1e368e4e610464d1d1908bc45a30a11d1c0349480427241612904a35e928745af5458e0e086f28a07993464504ad80326885446f9e52402010461174765848145161d10696080410aba79a0041b2b64d40305a51f50187a541a48201046f02007d246540a58201042af9ea816dc547d4048f490492080411fc0960804118aa23770522681b2f74c000a0e21a40201045d10a00) (PN.w 0xe122a40022e340806100a0015a41c7c081448040c782448404823c8984800285808690008e0c0810190a04050c0a12001f070d05054482362a120210240a02042040301e644c00406c64245c684068803816c8005090f85800a8c0405010211d11f01050b1d1901081e1c1a121c822e3e1a28202c04041e203c2817a47c1434142c0c0c004060705270291918a56d49290df542302b1392900a08fd26d189c4b3048e520c9ca47180440d128219f7e9287437e248c2e47bca2b007c45924a33611091850557248e40455e2241804051158b9443c924a1c64a4a3a881492060b82849056d41b2281e6bc2504b032518a834b24564e37152492b0479a169209ed4221e0461b28c441f71a292407e090e80034ee9189019a54565670ed2482504d6d2315d225091c9c7ade4564c8614a47462282d1594036b29289429d24908ca9d9a482709ad929400fa7d142a20e2908a010084157d2c1008232aba4be414a14238a0aca0521026080b8406283ae9ea80d949f5013248492080411fc07d4044d279a09d521248201046f0226807f88290080411745b2a20463f00048031aa00df21a58201045510c00)))))

set_option maxHeartbeats 2000000 in
private def check_chunk_35 :
    PLift (checkPN 64 (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨-1,-1,-1,1,-1,1,1,-1,1,1,-1,1⟩]) certChunk_35 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma solve12_oriented (w : Fin 12 → ℝ)
    (hw : ∀ i : Fin 12, 0 ≤ w i ∧ 5 * w i < 1)
    (hsum : (∑ i : Fin 12, w i) = 1)
    (hind_cap : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) → 5 * (∑ i ∈ I, w i) < 2)
    (hind_exp : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) →
      1 ≤ 5 * (∑ i ∈ I, w i) →
      1 + (∑ i ∈ I, w i) < 3 * (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R12 i j), w j))
    (horient : 0 ≤ lin12 orientVec w) :
    Goal12 w := by
  by_contra hno
  have hB64 : 1 ≤ 64 := by decide
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).1
  have hbase : FormsOk 64 w (baseForms 64) := baseForms_ok 64 hw hsum hno hind_cap horient
  rcases le_total 0 (lin12 ⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩ w) with hc_0 | hc_0
  · have hf_0 := formsOk_append_snoc 64 hbase ⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩ hc_0
    rcases le_total 0 (lin12 ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩ w) with hc_1 | hc_1
    · have hf_1 := formsOk_append_snoc 64 hf_0 ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩ hc_1
      rcases le_total 0 (lin12 ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩ w) with hc_2 | hc_2
      · have hf_2 := formsOk_append_snoc 64 hf_1 ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩ hc_2
        rcases le_total 0 (lin12 ⟨1,1,1,1,1,-1,1,-1,-1,-1,-1,-1⟩ w) with hc_3 | hc_3
        · have hf_3 := formsOk_append_snoc 64 hf_2 ⟨1,1,1,1,1,-1,1,-1,-1,-1,-1,-1⟩ hc_3
          exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,-1,-1⟩]) hf_3 certChunk_0 check_chunk_0.down
        · have hf_3 := formsOk_append_snoc 64 hf_2 ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩ (by rw [show (⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩ : Vec12) = (⟨1,1,1,1,1,-1,1,-1,-1,-1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_3)
          rcases le_total 0 (lin12 ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ w) with hc_4 | hc_4
          · have hf_4 := formsOk_append_snoc 64 hf_3 ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ hc_4
            rcases le_total 0 (lin12 ⟨-1,1,1,1,1,-1,-1,-1,-1,1,-1,-1⟩ w) with hc_5 | hc_5
            · have hf_5 := formsOk_append_snoc 64 hf_4 ⟨-1,1,1,1,1,-1,-1,-1,-1,1,-1,-1⟩ hc_5
              exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,-1,-1⟩]) hf_5 certChunk_1 check_chunk_1.down
            · have hf_5 := formsOk_append_snoc 64 hf_4 ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩ (by rw [show (⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩ : Vec12) = (⟨-1,1,1,1,1,-1,-1,-1,-1,1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_5)
              rcases le_total 0 (lin12 ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩ w) with hc_6 | hc_6
              · have hf_6 := formsOk_append_snoc 64 hf_5 ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩ hc_6
                rcases le_total 0 (lin12 ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ w) with hc_7 | hc_7
                · have hf_7 := formsOk_append_snoc 64 hf_6 ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ hc_7
                  rcases le_total 0 (lin12 ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩ w) with hc_8 | hc_8
                  · have hf_8 := formsOk_append_snoc 64 hf_7 ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩ hc_8
                    rcases le_total 0 (lin12 ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩ w) with hc_9 | hc_9
                    · have hf_9 := formsOk_append_snoc 64 hf_8 ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩ hc_9
                      rcases le_total 0 (lin12 ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩ w) with hc_10 | hc_10
                      · have hf_10 := formsOk_append_snoc 64 hf_9 ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩ hc_10
                        rcases le_total 0 (lin12 ⟨-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩ w) with hc_11 | hc_11
                        · have hf_11 := formsOk_append_snoc 64 hf_10 ⟨-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩ hc_11
                          exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩, ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩, ⟨-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩]) hf_11 certChunk_2 check_chunk_2.down
                        · have hf_11 := formsOk_append_snoc 64 hf_10 ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩ (by rw [show (⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩ : Vec12) = (⟨-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_11)
                          rcases le_total 0 (lin12 (trigVec 320) w) with hc_12 | hc_12
                          · have hf_12 := formsOk_expCut_pos 64 hsum hind_exp hf_11 320 (by decide +kernel) hc_12
                            exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩, ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, (trigVec 320), (expVec 320)]) hf_12 certChunk_3 check_chunk_3.down
                          · have hf_12 := formsOk_append_snoc 64 hf_11 (trigVec 320).neg (by rw [lin12_neg]; exact neg_nonneg.mpr hc_12)
                            rcases le_total 0 (lin12 (trigVec 5) w) with hc_13 | hc_13
                            · have hf_13 := formsOk_expCut_pos 64 hsum hind_exp hf_12 5 (by decide +kernel) hc_13
                              exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩, ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, (trigVec 320).neg, (trigVec 5), (expVec 5)]) hf_13 certChunk_4 check_chunk_4.down
                            · have hf_13 := formsOk_append_snoc 64 hf_12 (trigVec 5).neg (by rw [lin12_neg]; exact neg_nonneg.mpr hc_13)
                              exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩, ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, (trigVec 320).neg, (trigVec 5).neg]) hf_13 certChunk_5 check_chunk_5.down
                      · have hf_10 := formsOk_append_snoc 64 hf_9 ⟨-1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩ (by rw [show (⟨-1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩ : Vec12) = (⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_10)
                        exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩, ⟨-1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩]) hf_10 certChunk_6 check_chunk_6.down
                    · have hf_9 := formsOk_append_snoc 64 hf_8 ⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,-1⟩ (by rw [show (⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,-1⟩ : Vec12) = (⟨-1,-1,1,-1,-1,-1,1,-1,1,1,1,1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_9)
                      exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,-1,-1,-1⟩]) hf_9 certChunk_7 check_chunk_7.down
                  · have hf_8 := formsOk_append_snoc 64 hf_7 ⟨-1,-1,-1,1,1,-1,-1,-1,-1,1,1,1⟩ (by rw [show (⟨-1,-1,-1,1,1,-1,-1,-1,-1,1,1,1⟩ : Vec12) = (⟨1,1,1,-1,-1,1,1,1,1,-1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_8)
                    exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨-1,-1,-1,1,1,-1,-1,-1,-1,1,1,1⟩]) hf_8 certChunk_8 check_chunk_8.down
                · have hf_7 := formsOk_append_snoc 64 hf_6 ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩ (by rw [show (⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩ : Vec12) = (⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_7)
                  exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩]) hf_7 certChunk_9 check_chunk_9.down
              · have hf_6 := formsOk_append_snoc 64 hf_5 ⟨-1,-1,-1,1,1,1,1,1,1,-1,-1,-1⟩ (by rw [show (⟨-1,-1,-1,1,1,1,1,1,1,-1,-1,-1⟩ : Vec12) = (⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_6)
                exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,1,1⟩, ⟨-1,-1,-1,1,1,1,1,1,1,-1,-1,-1⟩]) hf_6 certChunk_10 check_chunk_10.down
          · have hf_4 := formsOk_append_snoc 64 hf_3 ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩ (by rw [show (⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩ : Vec12) = (⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_4)
            rcases le_total 0 (lin12 ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ w) with hc_14 | hc_14
            · have hf_14 := formsOk_append_snoc 64 hf_4 ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ hc_14
              rcases le_total 0 (lin12 ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ w) with hc_15 | hc_15
              · have hf_15 := formsOk_append_snoc 64 hf_14 ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ hc_15
                rcases le_total 0 (lin12 ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩ w) with hc_16 | hc_16
                · have hf_16 := formsOk_append_snoc 64 hf_15 ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩ hc_16
                  rcases le_total 0 (lin12 ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩ w) with hc_17 | hc_17
                  · have hf_17 := formsOk_append_snoc 64 hf_16 ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩ hc_17
                    rcases le_total 0 (lin12 ⟨-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩ w) with hc_18 | hc_18
                    · have hf_18 := formsOk_append_snoc 64 hf_17 ⟨-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩ hc_18
                      exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩, ⟨-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩]) hf_18 certChunk_11 check_chunk_11.down
                    · have hf_18 := formsOk_append_snoc 64 hf_17 ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩ (by rw [show (⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩ : Vec12) = (⟨-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_18)
                      rcases le_total 0 (lin12 ⟨-1,-1,1,1,1,-1,1,-1,-1,1,1,1⟩ w) with hc_19 | hc_19
                      · have hf_19 := formsOk_append_snoc 64 hf_18 ⟨-1,-1,1,1,1,-1,1,-1,-1,1,1,1⟩ hc_19
                        rcases le_total 0 (lin12 ⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩ w) with hc_20 | hc_20
                        · have hf_20 := formsOk_append_snoc 64 hf_19 ⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩ hc_20
                          rcases le_total 0 (lin12 ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,-1⟩ w) with hc_21 | hc_21
                          · have hf_21 := formsOk_append_snoc 64 hf_20 ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,-1⟩ hc_21
                            exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨-1,-1,1,1,1,-1,1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩, ⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,-1⟩]) hf_21 certChunk_12 check_chunk_12.down
                          · have hf_21 := formsOk_append_snoc 64 hf_20 ⟨-1,-1,1,-1,1,-1,1,-1,1,-1,1,1⟩ (by rw [show (⟨-1,-1,1,-1,1,-1,1,-1,1,-1,1,1⟩ : Vec12) = (⟨1,1,-1,1,-1,1,-1,1,-1,1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_21)
                            exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨-1,-1,1,1,1,-1,1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩, ⟨-1,-1,1,-1,1,-1,1,-1,1,-1,1,1⟩]) hf_21 certChunk_13 check_chunk_13.down
                        · have hf_20 := formsOk_append_snoc 64 hf_19 ⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩ (by rw [show (⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩ : Vec12) = (⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_20)
                          exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨-1,-1,1,1,1,-1,1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩]) hf_20 certChunk_14 check_chunk_14.down
                      · have hf_19 := formsOk_append_snoc 64 hf_18 ⟨1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1⟩ (by rw [show (⟨1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1⟩ : Vec12) = (⟨-1,-1,1,1,1,-1,1,-1,-1,1,1,1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_19)
                        exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩, ⟨1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,-1,-1,1,-1,1,1,-1,-1,-1⟩]) hf_19 certChunk_15 check_chunk_15.down
                  · have hf_17 := formsOk_append_snoc 64 hf_16 ⟨1,-1,1,-1,1,-1,1,-1,1,-1,-1,-1⟩ (by rw [show (⟨1,-1,1,-1,1,-1,1,-1,1,-1,-1,-1⟩ : Vec12) = (⟨-1,1,-1,1,-1,1,-1,1,-1,1,1,1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_17)
                    exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,-1,-1⟩]) hf_17 certChunk_16 check_chunk_16.down
                · have hf_16 := formsOk_append_snoc 64 hf_15 ⟨-1,1,-1,1,1,1,-1,1,1,-1,-1,-1⟩ (by rw [show (⟨-1,1,-1,1,1,1,-1,1,1,-1,-1,-1⟩ : Vec12) = (⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_16)
                  exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨-1,1,-1,1,1,1,-1,1,1,-1,-1,-1⟩]) hf_16 certChunk_17 check_chunk_17.down
              · have hf_15 := formsOk_append_snoc 64 hf_14 ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩ (by rw [show (⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩ : Vec12) = (⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_15)
                exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩]) hf_15 certChunk_18 check_chunk_18.down
            · have hf_14 := formsOk_append_snoc 64 hf_4 ⟨-1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩ (by rw [show (⟨-1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩ : Vec12) = (⟨1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_14)
              exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨-1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩]) hf_14 certChunk_19 check_chunk_19.down
      · have hf_2 := formsOk_append_snoc 64 hf_1 ⟨-1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩ (by rw [show (⟨-1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩ : Vec12) = (⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_2)
        exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩]) hf_2 certChunk_20 check_chunk_20.down
    · have hf_1 := formsOk_append_snoc 64 hf_0 ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩ (by rw [show (⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩ : Vec12) = (⟨1,1,-1,1,1,1,-1,-1,-1,1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_1)
      rcases le_total 0 (lin12 ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩ w) with hc_22 | hc_22
      · have hf_22 := formsOk_append_snoc 64 hf_1 ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩ hc_22
        rcases le_total 0 (lin12 ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ w) with hc_23 | hc_23
        · have hf_23 := formsOk_append_snoc 64 hf_22 ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ hc_23
          rcases le_total 0 (lin12 ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩ w) with hc_24 | hc_24
          · have hf_24 := formsOk_append_snoc 64 hf_23 ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩ hc_24
            rcases le_total 0 (lin12 ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,-1⟩ w) with hc_25 | hc_25
            · have hf_25 := formsOk_append_snoc 64 hf_24 ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,-1⟩ hc_25
              exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,-1⟩]) hf_25 certChunk_21 check_chunk_21.down
            · have hf_25 := formsOk_append_snoc 64 hf_24 ⟨-1,1,-1,1,1,1,-1,1,1,-1,-1,1⟩ (by rw [show (⟨-1,1,-1,1,1,1,-1,1,1,-1,-1,1⟩ : Vec12) = (⟨1,-1,1,-1,-1,-1,1,-1,-1,1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_25)
              exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩, ⟨-1,1,-1,1,1,1,-1,1,1,-1,-1,1⟩]) hf_25 certChunk_22 check_chunk_22.down
          · have hf_24 := formsOk_append_snoc 64 hf_23 ⟨-1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩ (by rw [show (⟨-1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩ : Vec12) = (⟨1,-1,1,-1,1,-1,1,-1,1,-1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_24)
            exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩, ⟨-1,1,-1,1,-1,1,-1,1,-1,1,-1,1⟩]) hf_24 certChunk_23 check_chunk_23.down
        · have hf_23 := formsOk_append_snoc 64 hf_22 ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩ (by rw [show (⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩ : Vec12) = (⟨-1,1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_23)
          rcases le_total 0 (lin12 ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩ w) with hc_26 | hc_26
          · have hf_26 := formsOk_append_snoc 64 hf_23 ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩ hc_26
            rcases le_total 0 (lin12 ⟨1,1,1,1,1,-1,1,-1,-1,-1,-1,-1⟩ w) with hc_27 | hc_27
            · have hf_27 := formsOk_append_snoc 64 hf_26 ⟨1,1,1,1,1,-1,1,-1,-1,-1,-1,-1⟩ hc_27
              exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,-1,-1⟩]) hf_27 certChunk_24 check_chunk_24.down
            · have hf_27 := formsOk_append_snoc 64 hf_26 ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩ (by rw [show (⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩ : Vec12) = (⟨1,1,1,1,1,-1,1,-1,-1,-1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_27)
              rcases le_total 0 (lin12 ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ w) with hc_28 | hc_28
              · have hf_28 := formsOk_append_snoc 64 hf_27 ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ hc_28
                rcases le_total 0 (lin12 ⟨1,-1,1,-1,1,-1,-1,1,1,1,-1,-1⟩ w) with hc_29 | hc_29
                · have hf_29 := formsOk_append_snoc 64 hf_28 ⟨1,-1,1,-1,1,-1,-1,1,1,1,-1,-1⟩ hc_29
                  exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨1,-1,1,-1,1,-1,-1,1,1,1,-1,-1⟩]) hf_29 certChunk_25 check_chunk_25.down
                · have hf_29 := formsOk_append_snoc 64 hf_28 ⟨-1,1,-1,1,-1,1,1,-1,-1,-1,1,1⟩ (by rw [show (⟨-1,1,-1,1,-1,1,1,-1,-1,-1,1,1⟩ : Vec12) = (⟨1,-1,1,-1,1,-1,-1,1,1,1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_29)
                  exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩, ⟨-1,1,-1,1,-1,1,1,-1,-1,-1,1,1⟩]) hf_29 certChunk_26 check_chunk_26.down
              · have hf_28 := formsOk_append_snoc 64 hf_27 ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩ (by rw [show (⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩ : Vec12) = (⟨1,1,1,1,1,-1,1,-1,-1,-1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_28)
                exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,1,-1,1,1,1,-1,1⟩]) hf_28 certChunk_27 check_chunk_27.down
          · have hf_26 := formsOk_append_snoc 64 hf_23 ⟨-1,-1,-1,1,1,1,1,1,1,-1,-1,-1⟩ (by rw [show (⟨-1,-1,-1,1,1,1,1,1,1,-1,-1,-1⟩ : Vec12) = (⟨1,1,1,-1,-1,-1,-1,-1,-1,1,1,1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_26)
            exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩, ⟨1,-1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨-1,-1,-1,1,1,1,1,1,1,-1,-1,-1⟩]) hf_26 certChunk_28 check_chunk_28.down
      · have hf_22 := formsOk_append_snoc 64 hf_1 ⟨-1,-1,1,-1,-1,-1,1,-1,1,-1,1,1⟩ (by rw [show (⟨-1,-1,1,-1,-1,-1,1,-1,1,-1,1,1⟩ : Vec12) = (⟨1,1,-1,1,1,1,-1,1,-1,1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_22)
        exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩, ⟨-1,-1,1,-1,-1,-1,1,1,1,-1,1,1⟩, ⟨-1,-1,1,-1,-1,-1,1,-1,1,-1,1,1⟩]) hf_22 certChunk_29 check_chunk_29.down
  · have hf_0 := formsOk_append_snoc 64 hbase ⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩ (by rw [show (⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩ : Vec12) = (⟨-1,1,-1,-1,1,1,1,-1,1,1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_0)
    rcases le_total 0 (lin12 ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩ w) with hc_30 | hc_30
    · have hf_30 := formsOk_append_snoc 64 hf_0 ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩ hc_30
      rcases le_total 0 (lin12 ⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩ w) with hc_31 | hc_31
      · have hf_31 := formsOk_append_snoc 64 hf_30 ⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩ hc_31
        rcases le_total 0 (lin12 ⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩ w) with hc_32 | hc_32
        · have hf_32 := formsOk_append_snoc 64 hf_31 ⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩ hc_32
          exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩, ⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩, ⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩]) hf_32 certChunk_30 check_chunk_30.down
        · have hf_32 := formsOk_append_snoc 64 hf_31 ⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩ (by rw [show (⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩ : Vec12) = (⟨1,1,1,1,1,1,-1,-1,-1,-1,-1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_32)
          rcases le_total 0 (lin12 ⟨-1,-1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ w) with hc_33 | hc_33
          · have hf_33 := formsOk_append_snoc 64 hf_32 ⟨-1,-1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ hc_33
            exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩, ⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩, ⟨-1,-1,1,1,1,-1,-1,-1,-1,1,1,-1⟩]) hf_33 certChunk_31 check_chunk_31.down
          · have hf_33 := formsOk_append_snoc 64 hf_32 ⟨1,1,-1,-1,-1,1,1,1,1,-1,-1,1⟩ (by rw [show (⟨1,1,-1,-1,-1,1,1,1,1,-1,-1,1⟩ : Vec12) = (⟨-1,-1,1,1,1,-1,-1,-1,-1,1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_33)
            rcases le_total 0 (lin12 ⟨1,-1,1,1,1,-1,1,-1,1,-1,1,-1⟩ w) with hc_34 | hc_34
            · have hf_34 := formsOk_append_snoc 64 hf_33 ⟨1,-1,1,1,1,-1,1,-1,1,-1,1,-1⟩ hc_34
              exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩, ⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩, ⟨1,1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨1,-1,1,1,1,-1,1,-1,1,-1,1,-1⟩]) hf_34 certChunk_32 check_chunk_32.down
            · have hf_34 := formsOk_append_snoc 64 hf_33 ⟨-1,1,-1,-1,-1,1,-1,1,-1,1,-1,1⟩ (by rw [show (⟨-1,1,-1,-1,-1,1,-1,1,-1,1,-1,1⟩ : Vec12) = (⟨1,-1,1,1,1,-1,1,-1,1,-1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_34)
              exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩, ⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩, ⟨-1,-1,-1,-1,-1,-1,1,1,1,1,1,1⟩, ⟨1,1,-1,-1,-1,1,1,1,1,-1,-1,1⟩, ⟨-1,1,-1,-1,-1,1,-1,1,-1,1,-1,1⟩]) hf_34 certChunk_33 check_chunk_33.down
      · have hf_31 := formsOk_append_snoc 64 hf_30 ⟨-1,-1,1,-1,1,-1,-1,1,1,-1,-1,-1⟩ (by rw [show (⟨-1,-1,1,-1,1,-1,-1,1,1,-1,-1,-1⟩ : Vec12) = (⟨1,1,-1,1,-1,1,1,-1,-1,1,1,1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_31)
        exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩, ⟨-1,-1,1,-1,1,-1,-1,1,1,-1,-1,-1⟩]) hf_31 certChunk_34 check_chunk_34.down
    · have hf_30 := formsOk_append_snoc 64 hf_0 ⟨-1,-1,-1,1,-1,1,1,-1,1,1,-1,1⟩ (by rw [show (⟨-1,-1,-1,1,-1,1,1,-1,1,1,-1,1⟩ : Vec12) = (⟨1,1,1,-1,1,-1,-1,1,-1,-1,1,-1⟩ : Vec12).neg from rfl, lin12_neg]; exact neg_nonneg.mpr hc_30)
      exact checkPN_sound 64 hB64 hw0 hsum hno hind_cap hind_exp (appendForms 64 (baseForms 64) [⟨1,-1,1,1,-1,-1,-1,1,-1,-1,-1,1⟩, ⟨-1,-1,-1,1,-1,1,1,-1,1,1,-1,1⟩]) hf_30 certChunk_35 check_chunk_35.down

lemma orient_σ (w : Fin 12 → ℝ) : lin12 orientVec (w ∘ σ) = - lin12 orientVec w := by
  have hanti : ∀ i : Fin 12, orientVec.get (σ i) = - orientVec.get i := by decide +kernel
  dsimp [lin12]
  rw [← Finset.sum_neg_distrib]
  have hlhs : ∑ i : Fin 12, (orientVec.get i : ℝ) * w (σ i) =
      ∑ i : Fin 12, (orientVec.get (σ i) : ℝ) * w i := by
    rw [← Equiv.sum_comp σEquiv (fun i => (orientVec.get (σ i) : ℝ) * w i)]
    refine Finset.sum_congr rfl fun i _ => by simp [σEquiv, σ_invol i]
  rw [hlhs]
  refine Finset.sum_congr rfl fun i _ => by rw [hanti i]; push_cast; ring

lemma solve12 (w : Fin 12 → ℝ)
    (hw : ∀ i : Fin 12, 0 ≤ w i ∧ 5 * w i < 1)
    (hsum : (∑ i : Fin 12, w i) = 1)
    (hind_cap : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) → 5 * (∑ i ∈ I, w i) < 2)
    (hind_exp : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ R12 i j) →
      1 ≤ 5 * (∑ i ∈ I, w i) →
      1 + (∑ i ∈ I, w i) < 3 * (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R12 i j), w j)) :
    Goal12 w := by
  rcases le_total 0 (lin12 orientVec w) with hor | hor
  · exact solve12_oriented w hw hsum hind_cap hind_exp hor
  · apply goal12_of_comp_σ
    apply solve12_oriented (w ∘ σ)
    · intro i; exact hw (σ i)
    · exact (Equiv.sum_comp σEquiv w).trans hsum
    · intro I hI
      let I' : Finset (Fin 12) := I.map σEquiv.toEmbedding
      have hI' : ∀ i ∈ I', ∀ j ∈ I', ¬ R12 i j := by
        intro a ha b hb
        rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
        rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
        exact fun hR => hI i hi j hj ((σ_adj i j).mp hR)
      have hsumI : ∑ i ∈ I, (w ∘ σ) i = ∑ a ∈ I', w a := by
        dsimp [I']; rw [Finset.sum_map]; rfl
      rw [hsumI]; exact hind_cap I' hI'
    · intro I hI h1
      let I' : Finset (Fin 12) := I.map σEquiv.toEmbedding
      have hI' : ∀ i ∈ I', ∀ j ∈ I', ¬ R12 i j := by
        intro a ha b hb
        rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
        rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
        exact fun hR => hI i hi j hj ((σ_adj i j).mp hR)
      have hsumI : ∑ i ∈ I, (w ∘ σ) i = ∑ a ∈ I', w a := by
        dsimp [I']; rw [Finset.sum_map]; rfl
      have hsumN : ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R12 i j), (w ∘ σ) j =
          ∑ b ∈ Finset.univ.filter (fun b => ∃ a ∈ I', R12 a b), w b := by
        change ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, R12 i j), w (σEquiv.toEmbedding j) = _
        rw [← Finset.sum_map _ σEquiv.toEmbedding]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext b
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, I',
          Equiv.coe_toEmbedding, σEquiv, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨j, ⟨i, hi, hR⟩, rfl⟩
          exact ⟨σ i, ⟨i, hi, rfl⟩, (σ_adj i j).mpr hR⟩
        · rintro ⟨_, ⟨i, hi, rfl⟩, hR⟩
          refine ⟨σ b, ⟨i, hi, ?_⟩, σ_invol b⟩
          exact (σ_adj i (σ b)).mp (by rwa [σ_invol b])
      rw [hsumI] at h1 ⊢
      rw [hsumN]
      exact hind_exp I' hI' h1
    · rw [orient_σ]; linarith

end Erdos128H3

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  dsimp [OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1.H3]
  intro w16 hw16 hsum16 hpad16 hind16
  have hpad12 : ∀ j : Fin 16, 12 ≤ j.val → w16 j = 0 := fun j hj => hpad16 j hj
  let emb : Fin 12 ↪ Fin 16 := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
  let w12 : Fin 12 → ℝ := fun i => w16 (emb i)
  have hw12 : ∀ i : Fin 12, 0 ≤ w12 i ∧ 5 * w12 i < 1 := fun i => hw16 (emb i)
  have hsum12 : (∑ i : Fin 12, w12 i) = 1 := by
    rw [← hsum16]
    have hsub : ∑ i : Fin 12, w12 i = ∑ j ∈ (Finset.univ : Finset (Fin 12)).map emb, w16 j := by
      rw [Finset.sum_map]
    rw [hsub]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    by_cases hlt : j.val < 12
    · exfalso
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    · exact hpad12 j (by omega)
  have hI16_of : ∀ (I : Finset (Fin 12)), (∀ i ∈ I, ∀ j ∈ I, ¬ Erdos128H3.R12 i j) →
      ∀ a ∈ I.map emb, ∀ b ∈ I.map emb,
        ¬ (((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31] : Array ℕ)[a.val]?).getD 0).testBit b.val = true := by
    intro I hI a ha b hb
    rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
    exact hI i hi j hj
  have hind12_cap : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ Erdos128H3.R12 i j) → 5 * (∑ i ∈ I, w12 i) < 2 := by
    intro I hI
    have hcap := (hind16 (I.map emb) (hI16_of I hI)).1
    have hEq : ∑ j ∈ I.map emb, w16 j = ∑ i ∈ I, w12 i := by rw [Finset.sum_map]
    rwa [hEq] at hcap
  have hind12_exp : ∀ I : Finset (Fin 12), (∀ i ∈ I, ∀ j ∈ I, ¬ Erdos128H3.R12 i j) →
      1 ≤ 5 * (∑ i ∈ I, w12 i) →
      1 + (∑ i ∈ I, w12 i) < 3 * (∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, Erdos128H3.R12 i j), w12 j) := by
    intro I hI h1
    have hEq : ∑ j ∈ I.map emb, w16 j = ∑ i ∈ I, w12 i := by rw [Finset.sum_map]
    have hexp := (hind16 (I.map emb) (hI16_of I hI)).2 (by rwa [hEq])
    rw [hEq] at hexp
    have hNeq : ∑ j ∈ Finset.univ.filter (fun j : Fin 16 => ∃ a ∈ I.map emb,
        (((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31] : Array ℕ)[a.val]?).getD 0).testBit j.val = true), w16 j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin 12 => ∃ i ∈ I, Erdos128H3.R12 i j), w12 j := by
      have hsub : (Finset.univ.filter (fun j : Fin 12 => ∃ i ∈ I, Erdos128H3.R12 i j)).map emb ⊆
          Finset.univ.filter (fun j : Fin 16 => ∃ a ∈ I.map emb,
            (((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31] : Array ℕ)[a.val]?).getD 0).testBit j.val = true) := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi, hR⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨emb i, Finset.mem_map_of_mem emb hi, hR⟩⟩
      rw [← Finset.sum_map _ emb]
      symm
      refine Finset.sum_subset hsub fun x hx hnot => ?_
      by_cases hlt : x.val < 12
      · exfalso
        rcases (Finset.mem_filter.mp hx).2 with ⟨a, ha, hR⟩
        rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
        apply hnot
        refine Finset.mem_map.mpr ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi, hR⟩⟩
      · exact hpad12 x (by omega)
    rwa [hNeq] at hexp
  obtain ⟨s12, hs12, hs12sum, hs12E⟩ := Erdos128H3.solve12 w12 hw12 hsum12 hind12_cap hind12_exp
  let s16 : Fin 16 → ℝ := fun j => if h : j.val < 12 then s12 ⟨j.val, h⟩ else 0
  have hs16_emb : ∀ i : Fin 12, s16 (emb i) = s12 i := fun i => by
    dsimp only [s16, emb, Function.Embedding.coeFn_mk]
    exact dif_pos i.isLt
  refine ⟨s16, ?_, ?_, ?_⟩
  · intro j
    dsimp [s16]
    split_ifs with h
    · exact hs12 ⟨j.val, h⟩
    · exact ⟨le_rfl, (hw16 j).1⟩
  · have hsub : ∑ j : Fin 16, s16 j = ∑ j ∈ (Finset.univ : Finset (Fin 12)).map emb, s16 j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      dsimp [s16]
      split_ifs with h
      · exfalso; exact hj (Finset.mem_map.mpr ⟨⟨j.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      · rfl
    rw [hsub, Finset.sum_map]
    have hcongr : ∑ i : Fin 12, s16 (emb i) = ∑ i : Fin 12, s12 i :=
      Finset.sum_congr rfl fun i _ => hs16_emb i
    rw [hcongr, hs12sum]
  · have hEeq : (∑ i : Fin 16, ∑ j : Fin 16,
        if (((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31] : Array ℕ)[i.val]?).getD 0).testBit j.val = true
        then s16 i * s16 j else 0) = Erdos128H3.E12 s12 := by
      have h1 : ∀ f : Fin 16 → ℝ, (∀ j : Fin 16, ¬ j.val < 12 → f j = 0) →
          ∑ j : Fin 16, f j = ∑ i : Fin 12, f (emb i) := by
        intro f hf
        have hsub : ∑ j : Fin 16, f j = ∑ j ∈ (Finset.univ : Finset (Fin 12)).map emb, f j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j fun hlt =>
            hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [hsub, Finset.sum_map]
      rw [h1]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [h1]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hs16_emb i, hs16_emb j]
          have hR : (((#[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31] : Array ℕ)[(emb i).val]?).getD 0).testBit (emb j).val = true ↔ Erdos128H3.R12 i j := Iff.rfl
          by_cases h : Erdos128H3.R12 i j
          · rw [if_pos (hR.mpr h), if_pos h]
          · rw [if_neg (fun hc => h (hR.mp hc)), if_neg h]
        · intro j hj; simp [s16, hj]
      · intro i hi
        refine Finset.sum_eq_zero fun j _ => by simp [hi]
    rw [hEeq]; exact hs12E
