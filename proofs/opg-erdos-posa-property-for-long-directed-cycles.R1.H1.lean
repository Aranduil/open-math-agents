import OMAReductions.R_opg_erdos_posa_property_for_long_directed_cycles_R1

/-!
# Erdős–Pósa property for long directed cycles in semicomplete digraphs

Credit: @bigdegenenergy

We prove `OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1.H1`: for every `ℓ ≥ 2` and
`n : ℕ`, setting `t = n * (2 * ℓ)`, every finite semicomplete digraph either contains `n` pairwise
vertex-disjoint directed cycles of length at least `ℓ`, or has a hitting set of size at most `t`
meeting every directed cycle of length at least `ℓ`.

Induction on `n`, over all finite semicomplete digraphs at once. Take a shortest cycle of length
at least `ℓ`. If it had length `m > 2 * ℓ`, the arc between `c 0` and `c ℓ` would give a shorter
one, of length `ℓ + 1` or `m - ℓ + 1`. So it has at most `2 * ℓ` vertices; delete them and apply
the induction hypothesis to the remaining induced digraph.
-/

open OMA.S_opg_erdos_posa_property_for_long_directed_cycles Fin.NatCast in
theorem OMA.solution : OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1.H1 := by
  intro ℓ hℓ n
  refine ⟨n * (2 * ℓ), ?_⟩
  induction n with
  | zero => exact fun V _ D _ => .inl ⟨nofun, nofun, nofun, nofun⟩
  | succ n ih =>
    intro V _ D hsc
    classical
    by_cases hcy : ∃ m, ∃ c : Fin m → V, ℓ ≤ m ∧ IsDirectedCycle D c
    · obtain ⟨m, ⟨c, hm, hc⟩, hmin⟩ := Nat.findX hcy
      have hmL : m ≤ 2 * ℓ := by
        by_contra h
        have : NeZero m := ⟨by omega⟩
        have key : ∀ s k : ℕ, ℓ ≤ k + 1 → k + 1 < m → ¬D.Adj (c (s + k : ℕ)) (c s) := by
          intro s k h1 h2 hadj
          refine hmin _ h2 ⟨fun i => c (s + i.val : ℕ), h1, fun i j e => Fin.ext <|
            (Nat.ModEq.add_left_cancel' s (congrArg Fin.val (hc.1 e))).eq_of_lt_of_lt
              (i.isLt.trans h2) (j.isLt.trans h2), fun i => ?_⟩
          simp only [coe_finRotate]
          split_ifs with e
          · simpa [e] using hadj
          · simpa [finRotate_apply, add_assoc] using hc.2 (s + i.val : ℕ)
        rcases hsc (c 0) (c ℓ) (fun e => by
          have := Nat.le_of_dvd (by omega) (Fin.natCast_eq_zero.1 (hc.1 e).symm)
          omega) with e | e
        · exact key ℓ (m - ℓ) (by omega) (by omega)
            (by rwa [Nat.add_sub_cancel' (by omega), Fin.natCast_self])
        · exact key 0 ℓ (by omega) (by omega) (by simpa)
      let W := Finset.univ.image c
      have hW : W.card ≤ 2 * ℓ := Finset.card_image_le.trans (by simpa)
      rcases ih {v // v ∉ W} ⟨fun a b => D.Adj a b⟩ (fun u v h => hsc u v (h ∘ Subtype.ext)) with
        ⟨len, C, hC, hdisj⟩ | ⟨T, hT, hhit⟩
      · have hd : ∀ j, Disjoint (Set.range c) (Set.range fun i => (C j i).1) := fun j =>
          Set.disjoint_range_iff.2 fun a b h => (C j b).2 (by simp [W, ← h])
        refine .inl ⟨Fin.cons m len, Fin.cases c fun j => Subtype.val ∘ C j, ?_, ?_⟩
        · exact Fin.cases ⟨hm, hc⟩
            fun j => ⟨(hC j).1, Subtype.val_injective.comp (hC j).2.1, (hC j).2.2⟩
        · exact pairwise_fin_succ_iff.2 ⟨fun j => (hd j).symm, hd, fun i j e =>
            Set.disjoint_range_iff.2 fun a b h =>
              (hdisj i j e).ne_of_mem ⟨a, rfl⟩ ⟨b, rfl⟩ (Subtype.ext h)⟩
      · refine .inr ⟨W ∪ T.map (.subtype _),
          (Finset.card_union_le _ _).trans (by simp; linarith), fun k d hk hd => ?_⟩
        by_cases h : ∃ i, d i ∈ W
        · exact h.imp fun _ => Finset.mem_union_left _
        · push Not at h
          exact (hhit k (fun i => ⟨d i, h i⟩) hk ⟨fun a b e => hd.1 (Subtype.mk.inj e), hd.2⟩).imp
            fun _ hi => Finset.mem_union_right _ (Finset.mem_map_of_mem _ hi)
    · exact .inr ⟨∅, bot_le, fun m c hm hc => (hcy ⟨m, c, hm, hc⟩).elim⟩
