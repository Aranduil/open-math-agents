import OMAReductions.R_Erdos544_erdos_544_parts_i_R2_H1_R2

-- Step Erdos544.erdos_544.parts.i.R2.H1.R2.H2: hypothesis H2 of reduction Erdos544.erdos_544.parts.i.R2.H1.R2
-- Credit: @Stewasev

open Finset

private lemma cauchy_inv {α : Type*} (s : Finset α) (a : α → ℚ) (ha : ∀ x ∈ s, 0 < a x) :
    (s.card : ℚ) ^ 2 ≤ (∑ x ∈ s, a x) * (∑ x ∈ s, 1 / a x) := by
  have h0 : (0 : ℚ) ≤ ∑ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 / (a x * a y) :=
    sum_nonneg fun x hx => sum_nonneg fun y hy =>
      div_nonneg (sq_nonneg _) (mul_pos (ha x hx) (ha y hy)).le
  have h1 : ∑ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 / (a x * a y) =
      2 * ((∑ x ∈ s, a x) * (∑ y ∈ s, 1 / a y)) - 2 * (s.card : ℚ) ^ 2 := by
    have hpt : ∀ x ∈ s, ∀ y ∈ s,
        (a x - a y) ^ 2 / (a x * a y) = a x * (1 / a y) + a y * (1 / a x) - 2 := by
      intro x hx y hy
      have hax : a x ≠ 0 := (ha x hx).ne'
      have hay : a y ≠ 0 := (ha y hy).ne'
      field_simp [hax, hay]
      ring
    calc ∑ x ∈ s, ∑ y ∈ s, (a x - a y) ^ 2 / (a x * a y)
        = ∑ x ∈ s, ∑ y ∈ s, (a x * (1 / a y) + a y * (1 / a x) - 2) :=
          sum_congr rfl fun x hx => sum_congr rfl fun y hy => hpt x hx y hy
      _ = (∑ x ∈ s, ∑ y ∈ s, a x * (1 / a y)) +
          (∑ x ∈ s, ∑ y ∈ s, a y * (1 / a x)) -
          ∑ x ∈ s, ∑ _y ∈ s, (2 : ℚ) := by
          simp_rw [sum_sub_distrib, sum_add_distrib]
      _ = (∑ x ∈ s, a x) * (∑ y ∈ s, 1 / a y) +
          (∑ y ∈ s, a y) * (∑ x ∈ s, 1 / a x) -
          2 * (s.card : ℚ) ^ 2 := by
          congr 1
          · congr 1
            · rw [sum_mul_sum]
            · rw [sum_comm, sum_mul_sum]
          · simp [sum_const, nsmul_eq_mul]; ring
      _ = 2 * ((∑ x ∈ s, a x) * (∑ y ∈ s, 1 / a y)) - 2 * (s.card : ℚ) ^ 2 := by ring
  linarith

private lemma caro_wei {n : ℕ} (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u) :
    ∀ (Q : Finset (Fin n)),
      ∃ S : Finset (Fin n), S ⊆ Q ∧ (∀ a ∈ S, ∀ b ∈ S, ¬ adj a b) ∧
        ∑ v ∈ Q, (1 : ℚ) / (((Q.filter (fun w => adj v w)).card : ℚ) + 1) ≤ (S.card : ℚ) := by
  intro Q
  induction hcard : Q.card using Nat.strong_induction_on generalizing Q with
  | h m ih =>
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    · let deg : Finset (Fin n) → Fin n → ℕ := fun R v => (R.filter (fun w => adj v w)).card
      obtain ⟨v, hvQ, hvmin⟩ := Q.exists_min_image (deg Q) hne
      let N : Finset (Fin n) := insert v (Q.filter (fun w => adj v w))
      have hNQ : N ⊆ Q := insert_subset_iff.mpr ⟨hvQ, filter_subset _ _⟩
      have hv_not_mem : v ∉ Q.filter (fun w => adj v w) := by
        simp [hirr v]
      have hNcard : N.card = deg Q v + 1 := card_insert_of_notMem hv_not_mem
      let Q' : Finset (Fin n) := Q \ N
      have hQ'Q : Q' ⊆ Q := sdiff_subset
      have hQ'lt : Q'.card < m := by
        rw [← hcard]
        exact card_lt_card (sdiff_ssubset hNQ ⟨v, mem_insert_self v _⟩)
      obtain ⟨S', hS'Q', hS'ind, hS'bound⟩ := ih Q'.card hQ'lt Q' rfl
      refine ⟨insert v S', insert_subset_iff.mpr ⟨hvQ, hS'Q'.trans hQ'Q⟩, ?_, ?_⟩
      · intro a ha b hb
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact hirr _
        · intro hadj
          have hbN : b ∈ N := mem_insert_of_mem (mem_filter.mpr ⟨(hS'Q'.trans hQ'Q) hb', hadj⟩)
          exact (mem_sdiff.mp (hS'Q' hb')).2 hbN
        · intro hadj
          have haN : a ∈ N := mem_insert_of_mem (mem_filter.mpr ⟨(hS'Q'.trans hQ'Q) ha', hsym a b hadj⟩)
          exact (mem_sdiff.mp (hS'Q' ha')).2 haN
        · exact hS'ind a ha' b hb'
      · have hv_not_S' : v ∉ S' := fun hv => (mem_sdiff.mp (hS'Q' hv)).2 (mem_insert_self v _)
        rw [card_insert_of_notMem hv_not_S', Nat.cast_add, Nat.cast_one]
        have hsplit : ∑ w ∈ Q, (1 : ℚ) / ((deg Q w : ℚ) + 1) =
            (∑ w ∈ Q', (1 : ℚ) / ((deg Q w : ℚ) + 1)) +
            (∑ w ∈ N, (1 : ℚ) / ((deg Q w : ℚ) + 1)) := by
          rw [← sum_sdiff hNQ]
        change ∑ w ∈ Q, (1 : ℚ) / ((deg Q w : ℚ) + 1) ≤ (S'.card : ℚ) + 1
        rw [hsplit]
        have hpart1 : ∑ w ∈ Q', (1 : ℚ) / ((deg Q w : ℚ) + 1) ≤ (S'.card : ℚ) := by
          refine le_trans (sum_le_sum fun w _ => ?_) hS'bound
          have hle : deg Q' w ≤ deg Q w := card_le_card (filter_subset_filter _ hQ'Q)
          have hpos : (0 : ℚ) < (deg Q' w : ℚ) + 1 := by positivity
          exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hle 1)
        have hpart2 : ∑ w ∈ N, (1 : ℚ) / ((deg Q w : ℚ) + 1) ≤ 1 := by
          have hpos : (0 : ℚ) < (deg Q v : ℚ) + 1 := by positivity
          calc ∑ w ∈ N, (1 : ℚ) / ((deg Q w : ℚ) + 1)
              ≤ ∑ _w ∈ N, (1 : ℚ) / ((deg Q v : ℚ) + 1) := by
                refine sum_le_sum fun w hw => ?_
                have hle : deg Q v ≤ deg Q w := hvmin w (hNQ hw)
                exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hle 1)
            _ = (N.card : ℚ) * ((1 : ℚ) / ((deg Q v : ℚ) + 1)) := by
                rw [sum_const, nsmul_eq_mul]
            _ = 1 := by
                rw [hNcard, Nat.cast_add, Nat.cast_one]
                field_simp [hpos.ne']
        linarith

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R2.H2 := by
  classical
  intro n t P B hlt
  let adj : Fin n → Fin n → Prop := fun a b => a ≠ b ∧ ∃ x : Fin n, a ∈ B x ∧ b ∈ B x
  have hsym : ∀ u v, adj u v → adj v u := fun u v ⟨hne, x, hu, hv⟩ => ⟨hne.symm, x, hv, hu⟩
  have hirr : ∀ u, ¬ adj u u := fun u ⟨hne, _⟩ => hne rfl
  obtain ⟨S, hSP, hSind, hScw⟩ := caro_wei adj hsym hirr P
  refine ⟨S, hSP, ?_, ?_⟩
  · let M : ℕ := P.card + ∑ x : Fin n, (B x).card * ((B x).card - 1)
    have hdeg_sum : ∑ v ∈ P, (P.filter (fun w => adj v w)).card ≤
        ∑ x : Fin n, (B x).card * ((B x).card - 1) := by
      have hpt : ∀ v ∈ P, (P.filter (fun w => adj v w)).card ≤
          ∑ x : Fin n, if v ∈ B x then (B x).card - 1 else 0 := by
        intro v _
        have hsub : P.filter (fun w => adj v w) ⊆
            (univ.filter (fun x : Fin n => v ∈ B x)).biUnion (fun x => (B x).erase v) := by
          intro w hw
          obtain ⟨_, hne, x, hvx, hwx⟩ := mem_filter.mp hw
          exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hvx⟩, mem_erase.mpr ⟨hne.symm, hwx⟩⟩
        calc (P.filter (fun w => adj v w)).card
            ≤ ((univ.filter (fun x : Fin n => v ∈ B x)).biUnion (fun x => (B x).erase v)).card :=
              card_le_card hsub
          _ ≤ ∑ x ∈ univ.filter (fun x : Fin n => v ∈ B x), ((B x).erase v).card :=
              card_biUnion_le
          _ = ∑ x ∈ univ.filter (fun x : Fin n => v ∈ B x), ((B x).card - 1) := by
              refine sum_congr rfl fun x hx => card_erase_of_mem (mem_filter.mp hx).2
          _ = ∑ x : Fin n, if v ∈ B x then (B x).card - 1 else 0 := by
              rw [sum_filter]
      calc ∑ v ∈ P, (P.filter (fun w => adj v w)).card
          ≤ ∑ v ∈ P, ∑ x : Fin n, (if v ∈ B x then (B x).card - 1 else 0) := sum_le_sum hpt
        _ = ∑ x : Fin n, ∑ v ∈ P, (if v ∈ B x then (B x).card - 1 else 0) := sum_comm
        _ = ∑ x : Fin n, (P.filter (fun v => v ∈ B x)).card * ((B x).card - 1) := by
            refine sum_congr rfl fun x _ => by rw [← sum_filter, sum_const, smul_eq_mul]
        _ ≤ ∑ x : Fin n, (B x).card * ((B x).card - 1) := by
            refine sum_le_sum fun x _ => Nat.mul_le_mul_right _ ?_
            exact card_le_card fun v hv => (mem_filter.mp hv).2
    have hcs := cauchy_inv P (fun v => ((P.filter (fun w => adj v w)).card : ℚ) + 1)
      (fun v _ => by positivity)
    have hsum_a : ∑ v ∈ P, (((P.filter (fun w => adj v w)).card : ℚ) + 1) ≤ (M : ℚ) := by
      have h1 : ∑ v ∈ P, (((P.filter (fun w => adj v w)).card : ℚ) + 1) =
          ((P.card + ∑ v ∈ P, (P.filter (fun w => adj v w)).card : ℕ) : ℚ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_sum, add_comm]
      rw [h1]
      exact_mod_cast Nat.add_le_add_left hdeg_sum P.card
    have hP2 : (P.card : ℚ) ^ 2 ≤ (M : ℚ) * (S.card : ℚ) := by
      have hcw_nn : (0 : ℚ) ≤ ∑ v ∈ P, 1 / (((P.filter (fun w => adj v w)).card : ℚ) + 1) :=
        sum_nonneg fun v _ => by positivity
      calc (P.card : ℚ) ^ 2
          ≤ (∑ v ∈ P, (((P.filter (fun w => adj v w)).card : ℚ) + 1)) *
            (∑ v ∈ P, 1 / (((P.filter (fun w => adj v w)).card : ℚ) + 1)) := hcs
        _ ≤ (M : ℚ) * (∑ v ∈ P, 1 / (((P.filter (fun w => adj v w)).card : ℚ) + 1)) :=
            mul_le_mul_of_nonneg_right hsum_a hcw_nn
        _ ≤ (M : ℚ) * (S.card : ℚ) :=
            mul_le_mul_of_nonneg_left hScw (Nat.cast_nonneg M)
    have hPpos : 0 < P.card := by
      by_contra h0
      have hP0 : P.card = 0 := by omega
      rw [hP0] at hlt
      simp at hlt
    have hMpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hPpos (Nat.le_add_right _ _))
    have hltQ : (t : ℚ) * (M : ℚ) < (P.card : ℚ) ^ 2 := by exact_mod_cast hlt
    have htS : (t : ℚ) < (S.card : ℚ) := by nlinarith
    exact_mod_cast htS
  · intro x a ha b hb hax hbx
    by_contra hne
    exact hSind a ha b hb ⟨hne, x, hax, hbx⟩
