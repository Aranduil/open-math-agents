import OMAReductions.R_half_connected_spanning_subgraphs_R1

/-!
# Proof of half-connected-spanning-subgraphs.R1.H3

We exhibit the 5-vertex, 7-edge anchor graph `D` with edges
`01, 02, 03, 13, 14, 24, 34` on `Fin 5`. Indexing all `2^7 = 128` spanning
subgraphs of `D` bijectively by bitmasks `m : Fin 128` and characterizing
reachability via 4 steps of adjacency expansion reduces all three counts to
exact finite verification (`128`, `68`, and `16`).
-/

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/05c1a73a44473f86dde2168f192b6fb8f2ab4079/proofs/half-connected-spanning-subgraphs.R1.H3.lean

namespace OMA.P_half_connected_spanning_subgraphs_R1_H3

open SimpleGraph

private def edgeBit (u v : Fin 5) : Option (Fin 7) :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => some 0
  | 0, 2 | 2, 0 => some 1
  | 0, 3 | 3, 0 => some 2
  | 1, 3 | 3, 1 => some 3
  | 1, 4 | 4, 1 => some 4
  | 2, 4 | 4, 2 => some 5
  | 3, 4 | 4, 3 => some 6
  | _, _ => none

private def edgeEndpoints : Fin 7 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 3)
  | ⟨4, _⟩ => (1, 4)
  | ⟨5, _⟩ => (2, 4)
  | ⟨6, _⟩ => (3, 4)

private theorem edgeBit_symm (u v : Fin 5) : edgeBit u v = edgeBit v u := by
  revert u v; decide

private theorem edgeBit_self (u : Fin 5) : edgeBit u u = none := by
  revert u; decide

private theorem edgeBit_endpoints (k : Fin 7) :
    edgeBit (edgeEndpoints k).1 (edgeEndpoints k).2 = some k := by
  revert k; decide

private theorem edgeBit_eq_some_iff (u v : Fin 5) (k : Fin 7) :
    edgeBit u v = some k →
      (u = (edgeEndpoints k).1 ∧ v = (edgeEndpoints k).2) ∨
      (u = (edgeEndpoints k).2 ∧ v = (edgeEndpoints k).1) := by
  revert u v k; decide

private def anchorAdj (u v : Fin 5) : Bool :=
  (edgeBit u v).isSome

private def maskAdj (m : Fin 128) (u v : Fin 5) : Bool :=
  match edgeBit u v with
  | none => false
  | some k => Nat.testBit m.val k.val

private def anchorGraph : SimpleGraph (Fin 5) where
  Adj u v := anchorAdj u v = true
  symm := ⟨fun u v h => by rw [anchorAdj, edgeBit_symm]; exact h⟩
  loopless := ⟨fun u h => by simp [anchorAdj, edgeBit_self] at h⟩

private def maskGraph (m : Fin 128) : SimpleGraph (Fin 5) where
  Adj u v := maskAdj m u v = true
  symm := ⟨fun u v h => by unfold maskAdj at h ⊢; rw [edgeBit_symm]; exact h⟩
  loopless := ⟨fun u h => by simp [maskAdj, edgeBit_self] at h⟩

private theorem maskGraph_le (m : Fin 128) : maskGraph m ≤ anchorGraph := by
  intro u v h
  change maskAdj m u v = true at h
  change (edgeBit u v).isSome = true
  unfold maskAdj at h
  cases he : edgeBit u v with
  | none => simp [he] at h
  | some _ => rfl

private def readMask (m : Fin 128) (k : Fin 7) : Bool :=
  m.val.testBit k.val

private theorem readMask_bijective : Function.Bijective readMask := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by norm_num [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]⟩
  intro m₁ m₂ h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · exact congrFun h ⟨i, hi⟩
  · have h2 : 128 ≤ 2 ^ i := by
      have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le m₁.isLt h2),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le m₂.isLt h2)]

private theorem maskGraph_injective : Function.Injective maskGraph := by
  intro m₁ m₂ h
  apply readMask_bijective.1
  funext k
  have hadj : (maskGraph m₁).Adj (edgeEndpoints k).1 (edgeEndpoints k).2 ↔
      (maskGraph m₂).Adj (edgeEndpoints k).1 (edgeEndpoints k).2 := by rw [h]
  change maskAdj m₁ (edgeEndpoints k).1 (edgeEndpoints k).2 = true ↔
      maskAdj m₂ (edgeEndpoints k).1 (edgeEndpoints k).2 = true at hadj
  simp only [maskAdj, edgeBit_endpoints] at hadj
  exact Bool.eq_iff_iff.mpr hadj

private theorem maskGraph_surj {A : SimpleGraph (Fin 5)} (hA : A ≤ anchorGraph) :
    ∃ m : Fin 128, maskGraph m = A := by
  classical
  let p : Fin 7 → Bool := fun k => decide (A.Adj (edgeEndpoints k).1 (edgeEndpoints k).2)
  obtain ⟨m, hm⟩ := readMask_bijective.2 p
  refine ⟨m, ?_⟩
  ext u v
  change maskAdj m u v = true ↔ A.Adj u v
  unfold maskAdj
  cases he : edgeBit u v with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro huv
    have hanc : anchorAdj u v = true := hA huv
    simp [anchorAdj, he] at hanc
  | some k =>
    dsimp only
    change readMask m k = true ↔ A.Adj u v
    rw [hm]
    simp only [p, decide_eq_true_eq]
    rcases edgeBit_eq_some_iff u v k he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact A.adj_comm _ _

private def stepReach (m : Fin 128) (s : Fin 5 → Bool) : Fin 5 → Bool :=
  fun v => s v || (List.finRange 5).any (fun u => s u && maskAdj m u v)

private def maskReach (m : Fin 128) (u v : Fin 5) : Bool :=
  ((stepReach m)^[4] (fun x => decide (x = u))) v

private theorem stepReach_mono (m : Fin 128) (s : Fin 5 → Bool) {x : Fin 5}
    (hx : s x = true) : stepReach m s x = true := by
  simp [stepReach, hx]

private theorem stepReach_edge (m : Fin 128) (s : Fin 5 → Bool) {x y : Fin 5}
    (hx : s x = true) (hxy : maskAdj m x y = true) : stepReach m s y = true := by
  simp only [stepReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  exact Or.inr ⟨x, List.mem_finRange x, hx, hxy⟩

private theorem stepReach_iter_mono (m : Fin 128) (s : Fin 5 → Bool) {k l : ℕ}
    (hkl : k ≤ l) {x : Fin 5} (hx : ((stepReach m)^[k] s) x = true) :
    ((stepReach m)^[l] s) x = true := by
  induction l, hkl using Nat.le_induction with
  | base => exact hx
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    exact stepReach_mono m _ ih

private theorem stepReach_iter_sound (m : Fin 128) (u : Fin 5) (k : ℕ)
    (s : Fin 5 → Bool) (hs : ∀ x, s x = true → (maskGraph m).Reachable u x) :
    ∀ y, ((stepReach m)^[k] s) y = true → (maskGraph m).Reachable u y := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply] at hy
    refine ih (stepReach m s) ?_ y hy
    intro z hz
    simp only [stepReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hz
    rcases hz with hz | ⟨x, _, hx, hxz⟩
    · exact hs z hz
    · exact (hs x hx).trans (SimpleGraph.Adj.reachable hxz)

private theorem walk_stepReach (m : Fin 128) {a b : Fin 5}
    (w : (maskGraph m).Walk a b) (s : Fin 5 → Bool) (ha : s a = true) :
    ((stepReach m)^[w.length] s) b = true := by
  induction w generalizing s with
  | nil => exact ha
  | cons hadj w' ih =>
    rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply]
    exact ih (stepReach m s) (stepReach_edge m s ha hadj)

private theorem maskReach_iff (m : Fin 128) (u v : Fin 5) :
    maskReach m u v = true ↔ (maskGraph m).Reachable u v := by
  constructor
  · intro h
    refine stepReach_iter_sound m u 4 (fun x => decide (x = u)) ?_ v h
    intro x hx
    simp only [decide_eq_true_eq] at hx
    subst hx
    exact SimpleGraph.Reachable.refl _
  · rintro ⟨w⟩
    let p := w.toPath
    have hlen : p.val.length ≤ 4 := by
      have hlt : p.val.length < Fintype.card (Fin 5) := p.property.length_lt
      simp only [Fintype.card_fin] at hlt
      omega
    exact stepReach_iter_mono m (fun x => decide (x = u)) hlen
      (walk_stepReach m p.val (fun x => decide (x = u)) (by simp))

private def touchBool (m : Fin 128) : Bool :=
  (List.finRange 5).all (fun i => maskReach m 0 i || maskReach m 1 i)

private def badBool (m : Fin 128) : Bool :=
  touchBool m && !maskReach m 0 1

private theorem touchBool_iff (m : Fin 128) :
    touchBool m = true ↔
      ∀ i : Fin 5, (maskGraph m).Reachable 0 i ∨ (maskGraph m).Reachable 1 i := by
  simp only [touchBool, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, maskReach_iff]

private theorem badBool_iff (m : Fin 128) :
    badBool m = true ↔
      (∀ i : Fin 5, (maskGraph m).Reachable 0 i ∨ (maskGraph m).Reachable 1 i) ∧
        ¬ (maskGraph m).Reachable 0 1 := by
  simp only [badBool, Bool.and_eq_true, Bool.not_eq_true', touchBool_iff,
    ← Bool.not_eq_true, maskReach_iff]

private theorem count_touchBool :
    (Finset.univ.filter (fun m : Fin 128 => touchBool m = true)).card = 68 := by
  decide

private theorem count_badBool :
    (Finset.univ.filter (fun m : Fin 128 => badBool m = true)).card = 16 := by
  decide

private theorem ncard_sub_anchor (P : SimpleGraph (Fin 5) → Prop) (f : Fin 128 → Bool)
    (hf : ∀ m : Fin 128, f m = true ↔ P (maskGraph m)) :
    {A : SimpleGraph (Fin 5) | A ≤ anchorGraph ∧ P A}.ncard =
      (Finset.univ.filter (fun m : Fin 128 => f m = true)).card := by
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun m _ => maskGraph m) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm
    exact ⟨maskGraph_le m, (hf m).mp hm⟩
  · intro m₁ m₂ _ _ h
    exact maskGraph_injective h
  · rintro A ⟨hA, hP⟩
    obtain ⟨m, rfl⟩ := maskGraph_surj hA
    refine ⟨m, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact (hf m).mpr hP

end OMA.P_half_connected_spanning_subgraphs_R1_H3

open OMA.P_half_connected_spanning_subgraphs_R1_H3 in
theorem OMA.solution : OMA.R_half_connected_spanning_subgraphs_R1.H3 := by
  refine ⟨anchorGraph, ?_, ?_, ?_⟩
  · rw [← OMA.R_half_connected_spanning_subgraphs_R1.all_count anchorGraph]
    have h1 := ncard_sub_anchor (fun _ => True) (fun _ => true) (fun _ => by simp)
    simp only [and_true, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  · rw [ncard_sub_anchor _ touchBool touchBool_iff]
    exact count_touchBool
  · have heq :
        {A : SimpleGraph (Fin 5) |
          (A ≤ anchorGraph ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧
            ¬ A.Reachable 0 1} =
        {A : SimpleGraph (Fin 5) |
          A ≤ anchorGraph ∧
            ((∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧ ¬ A.Reachable 0 1)} := by
      ext A
      simp only [Set.mem_ofPred_eq]
      tauto
    rw [heq, ncard_sub_anchor _ badBool badBool_iff]
    exact count_badBool
