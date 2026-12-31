import OMAReductions.R_opg_diagonal_ramsey_numbers_R1_H2_R2_H2_R1

-- Step opg-diagonal-ramsey-numbers.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction opg-diagonal-ramsey-numbers.R1.H2.R2.H2.R1
-- Credit: @benfavre
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf037e5d61fa1ad946fc98f40a1bee190bb253f6/proofs/opg-diagonal-ramsey-numbers.R1.H2.R2.H2.R1.H1.lean
-- Proof via a biased two-term Erdos-Szekeres potential function. With 1/a + 1/b = 1 (so a * b = a + b) and
-- R = R(n,n) ≤ c * b^n, a set with no s-clique and no independent t-set has fewer than
-- c * (a^s * b^t + b^s * a^t) vertices, provided n ≤ s or n ≤ t.

private lemma key {V : Type*} (G : SimpleGraph V) {R n : ℕ} {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a * b = a + b) (hc : (R : ℝ) ≤ c * b ^ n) (hR0 : 0 < R)
    (hR : ∀ C : SimpleGraph (Fin R), C.CliqueFree n → ¬Cᶜ.CliqueFree n) :
    ∀ (s t : ℕ) (S : Finset V), n ≤ s ∨ n ≤ t → G.CliqueFreeOn S s → Gᶜ.CliqueFreeOn S t →
      (S.card : ℝ) + 1 ≤ c * (a ^ s * b ^ t + b ^ s * a ^ t)
  | 0, _, _, _, h1, _ => (h1 (t := ∅) (by simp) (by simp)).elim
  | _, 0, _, _, _, h2 => (h2 (t := ∅) (by simp) (by simp)).elim
  | s + 1, t + 1, S, h, h1, h2 => by
    classical
    have hphi : (R : ℝ) ≤ c * (a ^ (s + 1) * b ^ (t + 1) + b ^ (s + 1) * a ^ (t + 1)) := by
      refine hc.trans (mul_le_mul_of_nonneg_left ?_
        (nonneg_of_mul_nonneg_left (R.cast_nonneg.trans hc) (by positivity)))
      rcases h with h | h
      · exact (pow_le_pow_right₀ hb h).trans <| (le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ ha)).trans (le_add_of_nonneg_left (by positivity))
      · exact (pow_le_pow_right₀ hb h).trans <| (le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ ha)).trans (le_add_of_nonneg_right (by positivity))
    rcases lt_or_ge S.card R with hS | hS
    · exact le_trans (by exact_mod_cast hS) hphi
    by_cases hbase : s + 1 ≤ n ∧ t + 1 ≤ n
    · obtain ⟨f⟩ : Nonempty (Fin R ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa)
      have aux (H : SimpleGraph V) (h : H.CliqueFreeOn S n) : ((H.induce S).comap f).CliqueFree n :=
        ((SimpleGraph.cliqueFree_induce_iff _ _ _).2 h).comap (SimpleGraph.Embedding.comap f _).isContained
      exact (hR _ (aux G (h1.mono _ hbase.1)) ((aux _ (h2.mono _ hbase.2)).anti (by exact fun x y h =>
        ⟨(Subtype.val_injective.comp f.injective).ne h.1, h.2⟩))).elim
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (hR0.trans_le hS)
    have e1 := key G ha hb hab hc hR0 hR s (t + 1) ((S.erase v).filter (G.Adj v)) (by omega)
      ((h1.of_succ _ hv).subset _ fun w hw => by simp_all) (h2.subset _ fun w hw => by simp_all)
    have e2 := key G ha hb hab hc hR0 hR (s + 1) t ((S.erase v).filter fun w => ¬G.Adj v w) (by omega)
      (h1.subset _ fun w hw => by simp_all) ((h2.of_succ _ hv).subset _ fun w hw => by simp_all [eq_comm])
    rw [← Finset.card_erase_add_one hv, ← Finset.card_filter_add_card_filter_not (s := S.erase v) (G.Adj v)]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ] at e1 e2 ⊢
    linear_combination e1 + e2 - c * (a ^ s * b ^ t + b ^ s * a ^ t) * hab

open OMA.S_opg_diagonal_ramsey_numbers in
theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R2_H2_R1.H1 := by
  intro ε hε
  refine ⟨3 * ε ^ 2 / (ε ^ 2 + 36), by positivity, ⌈3 / ε⌉₊ + 1, fun n m hN hnm hm => ?_⟩
  have he (k) : diagonalRamsey k =
      sInf {N | ∀ C : SimpleGraph (Fin N), C.CliqueFree k → ¬Cᶜ.CliqueFree k} := by
    simp only [imp_iff_not_or, SimpleGraph.not_cliqueFree_iff_top_isContained]; rfl
  rcases (diagonalRamsey m).eq_zero_or_pos with h0 | hm0
  · simpa [h0] using add_nonneg (Real.log_natCast_nonneg (diagonalRamsey n)) (by positivity : 0 ≤ ε * n)
  obtain ⟨N, hN⟩ := Nat.nonempty_of_pos_sInf (hm0.trans_eq (he m))
  have hs : {N | ∀ C : SimpleGraph (Fin N), C.CliqueFree n → ¬Cᶜ.CliqueFree n}.Nonempty :=
    ⟨N, fun C h1 h2 => hN C (h1.mono hnm) (h2.mono hnm)⟩
  have hR : ∀ C : SimpleGraph (Fin (diagonalRamsey n)), C.CliqueFree n → ¬Cᶜ.CliqueFree n := by
    rw [he]; exact Nat.sInf_mem hs
  have hR0 : 0 < diagonalRamsey n := Nat.pos_of_ne_zero fun h =>
    hR ⊥ (SimpleGraph.cliqueFree_of_card_lt (by simp; omega))
      (SimpleGraph.cliqueFree_of_card_lt (by simp; omega))
  have hbound : (diagonalRamsey m : ℝ) ≤
      diagonalRamsey n / (1 + 6 / ε) ^ n * (2 * (1 + ε / 6) ^ m * (1 + 6 / ε) ^ m) := by
    rw [← Nat.le_floor_iff (by positivity), he m]
    refine Nat.sInf_le fun C h1 h2 => ?_
    have := key C (a := 1 + ε / 6) (b := 1 + 6 / ε) (c := diagonalRamsey n / (1 + 6 / ε) ^ n)
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
      (by field_simp; ring) (by rw [div_mul_cancel₀]; positivity) hR0 hR m m Finset.univ (.inl hnm)
      h1.cliqueFreeOn h2.cliqueFreeOn
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact (Nat.lt_floor_add_one _).not_ge (this.trans_eq (by ring))
  have hlog := Real.log_le_log (Nat.cast_pos.2 hm0) hbound
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow] at hlog
  have hn : 3 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (by omega)))
  have h1 : ((m : ℝ) - n) * (Real.log (1 + ε / 6) + Real.log (1 + 6 / ε)) ≤
      3 * ε ^ 2 / (ε ^ 2 + 36) * n * (ε / 6 + 6 / ε) :=
    mul_le_mul (by linarith)
      (add_le_add ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_left _ _))
        ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_left _ _)))
      (add_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
        (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))) (by positivity)
  have h2 : 3 * ε ^ 2 / (ε ^ 2 + 36) * n * (ε / 6 + 6 / ε) = ε * n / 2 := by field_simp; ring
  have h3 := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (show 0 < 1 + ε / 6 by positivity)).trans_eq (add_sub_cancel_left _ _))
    n.cast_nonneg
  linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
