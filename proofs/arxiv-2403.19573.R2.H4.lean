import OMAReductions.R_arxiv_2403_19573_R2

-- Problem: arxiv-2403.19573.R2.H4 (order recovery for trees from principalCoeff)
-- Credit: @vidyakin

open Finset SimpleGraph OMA.S_arxiv_2403_19573 in
private lemma key {k l : ℕ} (G : SimpleGraph (Fin (k+1))) (H : SimpleGraph (Fin (l+1)))
    (h : ∀ d, principalCoeff G d = principalCoeff H d) : l ≤ k := by
  by_contra! hlt
  let S := ∑ i : Fin (l+1), i.val
  let B := ((l+1) * l + S + 2) ^ k
  let d := (l+1) * (l * B) + S + 1
  have : principalCoeff G d ≤ (d+1) ^ k := by
    refine le_of_le_of_eq (Nat.card_le_card_of_injective (β := Fin k → Fin (d+1))
      (fun c i => c.1 i.castSucc) fun x y e => ?_) (by simp)
    simp only [funext_iff] at e
    refine Subtype.ext (DFunLike.ext _ _ (Fin.lastCases ?_ e))
    simpa [Fin.sum_univ_castSucc, e, Fin.val_inj] using x.2.trans y.2.symm
  have : (B+1) ^ l ≤ principalCoeff H d := by
    let g (q : Fin l → Fin (B+1)) (i : Fin (l+1)) : ℕ :=
      (l+1) * Fin.snoc (α := fun _ => ℕ) (fun j => (q j).val) (∑ j, (B - (q j).val)) i + i.val
    have hg (q : Fin l → Fin (B+1)) : ∑ i, g q i + 1 = d := by
      have : ∑ j, (q j).val + ∑ j, (B - (q j).val) = l * B := by
        simp [← sum_add_distrib, Nat.add_sub_of_le (q _).is_le]
      simp only [g, sum_add_distrib, ← mul_sum, Fin.sum_snoc, this]
      rfl
    refine le_of_eq_of_le (by simp) (Nat.card_le_card_of_injective
      (fun q : Fin l → Fin (B+1) => ⟨Coloring.mk (fun i => ⟨g q i, by
          have := single_le_sum (f := g q) (by simp) (mem_univ i)
          have := hg q
          omega⟩) fun a e => a.ne (Fin.ext (by
          simpa [g, Nat.mod_eq_of_lt (Fin.is_lt _)] using congrArg (fun x : Fin (d+1) => x.val % (l+1)) e)), hg q⟩)
      fun q r e => funext fun j => Fin.ext (by
        simpa [g, Coloring.mk] using congrArg (fun x => (x.1 j.castSucc).val) e))
  have : (B+1) ^ (k+1) ≤ (B+1) ^ l := Nat.pow_le_pow_right B.succ_pos hlt
  have : (d+1)^k ≤ B * (B+1)^k :=
    (Nat.pow_le_pow_left (show d+1 ≤ ((l+1) * l + S + 2) * (B+1) by dsimp only [d]; nlinarith) k).trans
      (mul_pow _ _ _).le
  have : B * (B+1)^k < (B+1)^(k+1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right B.lt_succ_self (by positivity)
  have := h d
  omega

theorem OMA.solution : OMA.R_arxiv_2403_19573_R2.H4 := by
  intro m n G H hG hH heq
  cases m
  · exact hG.connected.nonempty.some.elim0
  cases n
  · exact hH.connected.nonempty.some.elim0
  have := key G H heq
  have := key H G fun d => (heq d).symm
  omega
