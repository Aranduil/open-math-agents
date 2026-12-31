import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3_H1_R1

-- Credit: @sashaMSU
-- Source: L. Ghidelli, arXiv:1708.08502v2, Proposition 3.4 (ix), Section 15.
-- Credit: @Herteby for the two Gauss-Bonnet lemmas adapted below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.lean

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open scoped Classical
private theorem sum_face_contributions {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (r : Equiv.Perm G.Dart) :
    ∑ d, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let fiber (a : Q) := Finset.univ.filter fun d => q d = a
  have size (d : G.Dart) : faceSize r d = (fiber (q d)).card := by
    unfold faceSize
    have eqv := Equiv.subtypeEquivRight (fun e : G.Dart =>
      show p.SameCycle d e ↔ q e = q d from
        ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩)
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [size]
  rw [← Finset.sum_fiberwise Finset.univ q]
  have one (a : Q) : ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹ = 1 := by
    have hn : (fiber a).Nonempty := by
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
      exact ⟨d, by simp [fiber, q]⟩
    calc
      _ = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = 1 := by
        have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
        simp [nsmul_eq_mul, ne_of_gt hpos]
  change ∑ a, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
  simp [one, Nat.card_eq_fintype_card]

private theorem gaussBonnet {n : ℕ} (G : SimpleGraph (Fin n)) (r : Equiv.Perm G.Dart)
    (h : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2) :
    ∑ v, curvature r v = 2 := by
  classical
  have hand : ∑ v, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
      ∑ v, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
  have euler : (n : ℚ) + Nat.card (Quot (faceSuccessor r).SameCycle) =
      Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast h
  simp only [curvature, Finset.sum_add_distrib, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_fiberwise, sum_face_contributions, hand]
  linarith

-- Both special face vectors have curvature 1/105. Thus their charge is exactly
-- -K/209. The other vertices carry zero charge and have positive curvature.
theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R3_H1_R1.H2 := by
  intro n G _ r _ he _ hp φ hφ _
  classical
  rw [finsum_eq_sum_of_fintype]
  calc
    (-2/209 : ℚ) = ∑ v, -(curvature r v)/209 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul,Finset.sum_neg_distrib,gaussBonnet G r he]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      let D := Finset.univ.filter fun d : G.Dart => d.fst = v
      let m := D.val.map (faceSize r)
      have deg : m.card = Nat.card (G.neighborSet v) := by
        simp only [m, Multiset.card_map, Finset.card_val, D, G.dart_fst_fiber_card_eq_degree,
          Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
      have form : curvature r v = 1 - (m.card : ℚ)/2 +
          (m.map fun a : ℕ => (a : ℚ)⁻¹).sum := by
        rw [deg]
        simp only [curvature,m,D,Multiset.map_map,Function.comp_def]
        rfl
      have hv := hφ v m rfl
      by_cases h : m = {5,6,7} ∨ m = {3,3,5,7}
      · rw [hv.1 h, form]
        rcases h with h | h <;> rw [h] <;> norm_num
      · rw [hv.2 (fun e => h (.inl e)) (fun e => h (.inr e)), mul_zero]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp v).le) (by norm_num)
