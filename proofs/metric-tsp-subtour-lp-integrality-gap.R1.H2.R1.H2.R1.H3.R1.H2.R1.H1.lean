import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Finset OMA.S_metric_tsp_subtour_lp_integrality_gap

private lemma triangle_all {n : ℕ} (c : Sym2 (Fin n) → ℕ)
    (hcz : ∀ e ∉ completeEdges n, c e = 0)
    (htri : ∀ u v w : Fin n, u ≠ v → v ≠ w → u ≠ w → c s(u, w) ≤ c s(u, v) + c s(v, w))
    (u v w : Fin n) : c s(u, w) ≤ c s(u, v) + c s(v, w) := by
  by_cases huw : u = w
  · subst huw
    have hmem : s(u, u) ∉ completeEdges n := by
      simp [completeEdges]
    rw [hcz _ hmem]
    exact Nat.zero_le _
  · by_cases huv : u = v
    · subst huv
      exact Nat.le_add_left _ _
    · by_cases hvw : v = w
      · subst hvw
        exact Nat.le_add_right _ _
      · exact htri u v w huv hvw huw

private lemma cut_pair_mem {n : ℕ} (A : Finset (Fin n)) (a b : Fin n) (hab : a ≠ b)
    (h : (A.filter fun w => w ∈ s(a, b)).card = 1) :
    (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · have hsub : ({a, b} : Finset (Fin n)) ⊆ A.filter fun w => w ∈ s(a, b) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [ha, hb]
    have hcard := card_le_card hsub
    rw [card_pair hab, h] at hcard
    omega
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨hb, ha⟩
  · have hempty : (A.filter fun w => w ∈ s(a, b)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro w hw hmem
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact ha hw
      · exact hb hw
    rw [hempty, card_empty] at h
    omega

theorem OMA.solution :
    OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n d x c hcut hcz htri e
  induction e using Sym2.inductionOn with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      have hmem : s(u, u) ∉ completeEdges n := by
        simp [completeEdges]
      rw [hcz _ hmem, mul_zero]
      exact Nat.zero_le _
    · let A : ℕ → Finset (Fin n) := fun t => univ.filter fun w => c s(u, w) ≤ t
      have hstep : ∀ t ∈ range (c s(u, v)), 2 * d ≤ ∑ f ∈ cut n (A t), x f := by
        intro t ht
        rw [mem_range] at ht
        apply hcut (A t)
        · refine ⟨u, mem_filter.mpr ⟨mem_univ u, ?_⟩⟩
          have hmem : s(u, u) ∉ completeEdges n := by
            simp [completeEdges]
          rw [hcz _ hmem]
          exact Nat.zero_le t
        · intro huniv
          have hv : v ∈ A t := huniv ▸ mem_univ v
          have hle : c s(u, v) ≤ t := (mem_filter.mp hv).2
          omega
      have hsum1 : 2 * d * c s(u, v) ≤ ∑ t ∈ range (c s(u, v)), ∑ f ∈ cut n (A t), x f := by
        calc
          2 * d * c s(u, v) = ∑ _t ∈ range (c s(u, v)), 2 * d := by
            rw [sum_const, card_range, smul_eq_mul, mul_comm]
          _ ≤ ∑ t ∈ range (c s(u, v)), ∑ f ∈ cut n (A t), x f := sum_le_sum hstep
      have hswap :
          (∑ t ∈ range (c s(u, v)), ∑ f ∈ cut n (A t), x f) =
            ∑ f ∈ completeEdges n,
              ((range (c s(u, v))).filter fun t => ((A t).filter fun w => w ∈ f).card = 1).card * x f := by
        simp only [cut, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun f _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul]
      rw [hswap] at hsum1
      refine hsum1.trans (sum_le_sum fun f hf => ?_)
      refine Nat.mul_le_mul_right (x f) ?_
      induction f using Sym2.inductionOn with
      | _ a b =>
        have hab : a ≠ b := (SimpleGraph.top_adj a b).mp (SimpleGraph.mem_edgeFinset.mp hf)
        have hsub :
            ((range (c s(u, v))).filter fun t => ((A t).filter fun w => w ∈ s(a, b)).card = 1) ⊆
              Ico (min (c s(u, a)) (c s(u, b))) (max (c s(u, a)) (c s(u, b))) := by
          intro t ht
          have hcard : ((A t).filter fun w => w ∈ s(a, b)).card = 1 := (mem_filter.mp ht).2
          have hxor := cut_pair_mem (A t) a b hab hcard
          rw [mem_Ico]
          rcases hxor with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · have h1 : c s(u, a) ≤ t := (mem_filter.mp ha).2
            have h2 : ¬ c s(u, b) ≤ t := fun hle => hb (mem_filter.mpr ⟨mem_univ b, hle⟩)
            omega
          · have h1 : c s(u, b) ≤ t := (mem_filter.mp hb).2
            have h2 : ¬ c s(u, a) ≤ t := fun hle => ha (mem_filter.mpr ⟨mem_univ a, hle⟩)
            omega
        have hle_ico := card_le_card hsub
        rw [Nat.card_Ico] at hle_ico
        have h1 : c s(u, b) ≤ c s(u, a) + c s(a, b) := triangle_all c hcz htri u a b
        have h2 : c s(u, a) ≤ c s(u, b) + c s(b, a) := triangle_all c hcz htri u b a
        rw [Sym2.eq_swap (a := b) (b := a)] at h2
        omega
