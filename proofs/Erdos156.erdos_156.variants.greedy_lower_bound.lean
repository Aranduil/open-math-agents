import FormalConjectures.ErdosProblems.«156»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60665484bc192436a91dd85aa4a9d32f23a261c2/proofs/Erdos156.erdos_156.variants.greedy_lower_bound.lean (via LTS Wiki)
-- Source: https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/Sidoninfinito.pdf#page=1

/-
Adapted from @Brian-Otten and earlier contributors, including @Genbox.
Use a single triple cover and obtain constant one. If x is missing from
A + A - A, no greedy prefix can cross x: when all earlier entries are
smaller than x, the other obstruction 2x = a+b is impossible.
-/

open Finset Filter

theorem OMA.solution : type_of% @Erdos156.erdos_156.variants.greedy_lower_bound := by
  refine Asymptotics.IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun N hN => ?_)
  let A := greedySidonBelow N
  have cov : Icc 1 N ⊆ (A ×ˢ A ×ˢ A).image (fun z => z.2.1 + z.2.2 - z.1) := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp hx
    by_contra miss
    simp only [mem_image, mem_product, not_exists, not_and] at miss
    have ho : x ∉ A := fun h => miss (x,x,x) ⟨h,h,h⟩ (by dsimp; omega)
    have inv (k : ℕ) :
        let S := (greedySidon.aux k).1.1
        (∀ y ∈ S, y ≤ x → y ∈ A) → (∃ t ∈ S, k < t) ∧ ∀ y ∈ S, y < x ∧ y ∈ A := by
      induction k with
      | zero =>
        simp [greedySidon.aux]
        exact fun h => ⟨lt_of_le_of_ne hx1 fun e => ho (e ▸ h hx1), h hx1⟩
      | succ k ih =>
        dsimp only [greedySidon.aux]
        intro sub
        obtain ⟨⟨t, ht, gt⟩, H⟩ := ih fun y hy => sub y (mem_union_left _ hy)
        let B := (greedySidon.aux k).1
        have hne : B.1.Nonempty := ⟨t, ht⟩
        rw [dif_pos hne] at sub ⊢
        let s := greedySidon.go B.1 B.2 (B.1.max' hne + 1)
        have mem := mem_union_right B.1 (mem_singleton_self s.1)
        refine ⟨⟨s, mem, (Nat.succ_le_succ (gt.trans_le (le_max' _ _ ht))).trans s.2.1⟩, ?_⟩
        simp
        refine ⟨?_, H⟩
        have hs : IsSidon (↑(B.1 ∪ {x}) : Set ℕ) := by
          rw [coe_union, coe_singleton]
          refine (Set.IsSidon.insert B.2).2 (Or.inr fun a ha b hb => ⟨?_, fun c hc => ?_⟩)
          · exact (Nat.add_lt_add (H a ha).1 (H b hb).1).ne'
          · intro e
            exact miss (a,b,c) ⟨(H a ha).2, (H b hb).2, (H c hc).2⟩
              (by change x+a=b+c at e; dsimp; omega)
        have le : s.1 ≤ x := by
          dsimp only [s, greedySidon.go]
          rw [dif_pos hne]
          exact Nat.find_min' _ ⟨(H _ (max'_mem _ _)).1, fun h => lt_irrefl x (H x h).1, hs⟩
        have ha := sub _ mem le
        exact ⟨lt_of_le_of_ne le fun e => ho (e ▸ ha), ha⟩
    obtain ⟨⟨t, ht, gt⟩, h⟩ := inv N fun y hy h => mem_filter.mpr ⟨hy, h.trans hxN⟩
    exact (gt.trans (h t ht).1).not_ge hxN
  have hc := (card_le_card cov).trans card_image_le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num),
    show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
  exact_mod_cast (show N ≤ A.card ^ 3 by simpa [Nat.card_Icc, pow_succ, mul_assoc] using hc)
