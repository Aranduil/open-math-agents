import OMAStatements.S_mo_372678_c2

namespace Mo372678C2

open OMA.S_mo_372678_c2 (bw cw dw denQ words sumXY sum2)

/-! ### Common helpers for binary words, `denQ`, and shifted weights -/

private def wordsLen (L a : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter (fun α => (Finset.univ.filter (fun i => α i = false)).card = a)

private lemma card_false_cons_false {L : ℕ} (β : Fin L → Bool) :
    (Finset.univ.filter (fun i : Fin (L + 1) => (Fin.cons false β : Fin (L + 1) → Bool) i = false)).card =
      (Finset.univ.filter (fun j : Fin L => β j = false)).card + 1 := by
  simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceIte]
  omega

private lemma card_false_cons_true {L : ℕ} (β : Fin L → Bool) :
    (Finset.univ.filter (fun i : Fin (L + 1) => (Fin.cons true β : Fin (L + 1) → Bool) i = false)).card =
      (Finset.univ.filter (fun j : Fin L => β j = false)).card := by
  simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.true_eq_false, ↓reduceIte, zero_add]

private lemma sum_wordsLen_succ {L a : ℕ} (f : (Fin (L + 1) → Bool) → ℚ) :
    ∑ α ∈ wordsLen (L + 1) a, f α =
      (match a with
        | 0 => 0
        | a' + 1 => ∑ β ∈ wordsLen L a', f (Fin.cons false β)) +
      ∑ β ∈ wordsLen L a, f (Fin.cons true β) := by
  rw [← Finset.sum_filter_add_sum_filter_not (wordsLen (L + 1) a) (fun α => α 0 = false)]
  congr 1
  · cases a with
    | zero =>
      refine Finset.sum_eq_zero fun α hα => ?_
      simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hα
      have hpos : 0 < (Finset.univ.filter (fun i : Fin (L + 1) => α i = false)).card := by
        refine Finset.card_pos.mpr ⟨0, ?_⟩
        simp [hα.2]
      omega
    | succ a' =>
      refine (Finset.sum_bij (fun β _ => Fin.cons false β) ?_ ?_ ?_ ?_).symm
      · intro β hβ
        simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
        exact ⟨by rw [card_false_cons_false, hβ], rfl⟩
      · intro β₁ _ β₂ _ h
        funext j
        simpa using congrFun h j.succ
      · intro α hα
        simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have hcons : Fin.cons false (Fin.tail α) = α := by
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          simpa using hα.2.symm
        refine ⟨Fin.tail α, ?_, hcons⟩
        simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcard := card_false_cons_false (Fin.tail α)
        rw [hcons, hα.1] at hcard
        omega
      · intro _ _
        rfl
  · refine (Finset.sum_bij (fun β _ => Fin.cons true β) ?_ ?_ ?_ ?_).symm
    · intro β hβ
      simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
      exact ⟨by rw [card_false_cons_true, hβ], by simp⟩
    · intro β₁ _ β₂ _ h
      funext j
      simpa using congrFun h j.succ
    · intro α hα
      simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hα
      have h0 : α 0 = true := by
        cases h : α 0
        · exact absurd h hα.2
        · rfl
      have hcons : Fin.cons true (Fin.tail α) = α := by
        funext i
        refine Fin.cases ?_ (fun j => rfl) i
        simpa using h0.symm
      refine ⟨Fin.tail α, ?_, hcons⟩
      simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard := card_false_cons_true (Fin.tail α)
      rw [hcons, hα.1] at hcard
      exact hcard.symm
    · intro _ _
      rfl

private lemma wordsLen_eq_empty_of_lt {L a : ℕ} (h : L < a) : wordsLen L a = ∅ := by
  ext α
  simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hcard
  have hle : (Finset.univ.filter (fun i : Fin L => α i = false)).card ≤ L := by
    calc (Finset.univ.filter (fun i : Fin L => α i = false)).card
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
      _ = L := by simp
  omega

private lemma wordsLen_zero_zero : wordsLen 0 0 = {Fin.elim0} := by
  ext α
  simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun _ => Subsingleton.elim _ _, fun _ => by simp⟩

private lemma denQ_zero (v : Fin 0 → ℚ) : denQ v = 1 := by
  simp [denQ]

private lemma denQ_succ {L : ℕ} (v : Fin (L + 1) → ℚ) :
    denQ v = (∑ i : Fin (L + 1), v i) * denQ (fun j : Fin L => v j.succ) := by
  unfold denQ
  rw [Finset.prod_range_succ, mul_comm]
  congr 1
  · congr 1
    ext i
    simp
  · refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    refine (Finset.sum_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simp only [Fin.val_succ]
      omega
    · intro j₁ _ j₂ _ h
      exact Fin.succ_injective _ h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi0 : i ≠ 0 := by
        intro h0
        subst h0
        simp at hi
        omega
      refine ⟨i.pred hi0, ?_, Fin.succ_pred i hi0⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_pred]
      omega
    · intro _ _
      rfl

private lemma bw_cons_zero {L : ℕ} (b : Bool) (β : Fin L → Bool) :
    bw (Fin.cons b β) 0 = 1 := by
  simp [bw]

private lemma bw_cons_succ {L : ℕ} (b : Bool) (β : Fin L → Bool) (j : Fin L) :
    bw (Fin.cons b β) j.succ = bw β j + if b ≠ β j then 1 else 0 := by
  unfold bw
  simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h0 : (0 : Fin (L + 1)) < j.succ := Fin.succ_pos j
  simp only [h0, true_and, Fin.succ_lt_succ_iff]
  omega

private lemma cw_cons_zero {L : ℕ} (b : Bool) (β : Fin L → Bool) :
    cw (Fin.cons b β) 0 = 1 := by
  simp only [cw, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
  have h0 : ∀ j : Fin L, ¬ (j.succ ≤ (0 : Fin (L + 1))) := fun j => not_le.mpr (Fin.succ_pos j)
  simp [h0]

private lemma cw_cons_succ {L : ℕ} (b : Bool) (β : Fin L → Bool) (j : Fin L) :
    cw (Fin.cons b β) j.succ = cw β j + if b = β j then 1 else 0 := by
  unfold cw
  simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h0 : (0 : Fin (L + 1)) ≤ j.succ := Fin.zero_le _
  simp only [h0, true_and, Fin.succ_le_succ_iff]
  omega

private def bwShift (p q : ℕ) {L : ℕ} (α : Fin L → Bool) (i : Fin L) : ℕ :=
  bw α i + if α i = false then q else p

private def cwShift (p q : ℕ) {L : ℕ} (α : Fin L → Bool) (i : Fin L) : ℕ :=
  cw α i + if α i = false then p else q

private lemma bwShift_zero_zero {L : ℕ} (α : Fin L → Bool) (i : Fin L) :
    bwShift 0 0 α i = bw α i := by
  simp [bwShift]

private lemma cwShift_zero_zero {L : ℕ} (α : Fin L → Bool) (i : Fin L) :
    cwShift 0 0 α i = cw α i := by
  simp [cwShift]

private lemma bwShift_cons_false_zero {L : ℕ} (p q : ℕ) (β : Fin L → Bool) :
    bwShift p q (Fin.cons false β) 0 = q + 1 := by
  simp [bwShift, bw_cons_zero]
  omega

private lemma bwShift_cons_true_zero {L : ℕ} (p q : ℕ) (β : Fin L → Bool) :
    bwShift p q (Fin.cons true β) 0 = p + 1 := by
  simp [bwShift, bw_cons_zero]
  omega

private lemma bwShift_cons_false_succ {L : ℕ} (p q : ℕ) (β : Fin L → Bool) (j : Fin L) :
    bwShift p q (Fin.cons false β) j.succ = bwShift (p + 1) q β j := by
  cases h : β j with
  | false => simp [bwShift, bw_cons_succ, h]
  | true => simp [bwShift, bw_cons_succ, h]; omega

private lemma bwShift_cons_true_succ {L : ℕ} (p q : ℕ) (β : Fin L → Bool) (j : Fin L) :
    bwShift p q (Fin.cons true β) j.succ = bwShift p (q + 1) β j := by
  cases h : β j with
  | false => simp [bwShift, bw_cons_succ, h]; omega
  | true => simp [bwShift, bw_cons_succ, h]

private lemma cwShift_cons_false_zero {L : ℕ} (p q : ℕ) (β : Fin L → Bool) :
    cwShift p q (Fin.cons false β) 0 = p + 1 := by
  simp [cwShift, cw_cons_zero]
  omega

private lemma cwShift_cons_true_zero {L : ℕ} (p q : ℕ) (β : Fin L → Bool) :
    cwShift p q (Fin.cons true β) 0 = q + 1 := by
  simp [cwShift, cw_cons_zero]
  omega

private lemma cwShift_cons_false_succ {L : ℕ} (p q : ℕ) (β : Fin L → Bool) (j : Fin L) :
    cwShift p q (Fin.cons false β) j.succ = cwShift (p + 1) q β j := by
  cases h : β j with
  | false => simp [cwShift, cw_cons_succ, h]; omega
  | true => simp [cwShift, cw_cons_succ, h]

private lemma cwShift_cons_true_succ {L : ℕ} (p q : ℕ) (β : Fin L → Bool) (j : Fin L) :
    cwShift p q (Fin.cons true β) j.succ = cwShift p (q + 1) β j := by
  cases h : β j with
  | false => simp [cwShift, cw_cons_succ, h]
  | true => simp [cwShift, cw_cons_succ, h]; omega

/-! ### Part 1: `sumXY m n 1 0 = m * n / (m + n - 1)!` -/

private lemma sum_bwShift_nat :
    ∀ (L a b p q : ℕ), a + b = L → ∀ α ∈ wordsLen L a,
      (∑ i : Fin L, bwShift p q α i) + (p + 1) * (q + 1) = (a + p + 1) * (b + q + 1) := by
  intro L
  induction L with
  | zero =>
    intro a b p q hab α _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp
  | succ L ih =>
    intro a b p q hab α hα
    simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    cases h0 : α 0 with
    | false =>
      have hcons : Fin.cons false (Fin.tail α) = α := by
        funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa using h0.symm
      have hcard := card_false_cons_false (Fin.tail α)
      rw [hcons, hα] at hcard
      have ha_pos : 1 ≤ a := by omega
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha_pos
      have htail : Fin.tail α ∈ wordsLen L a' := by
        simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hih := ih a' b (p + 1) q (by omega) (Fin.tail α) htail
      rw [← hcons, Fin.sum_univ_succ, bwShift_cons_false_zero]
      simp only [bwShift_cons_false_succ]
      have hstep : (a' + (p + 1) + 1) * (b + q + 1) = (a' + 1 + p + 1) * (b + q + 1) := by ring
      linarith
    | true =>
      have hcons : Fin.cons true (Fin.tail α) = α := by
        funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa using h0.symm
      have hcard := card_false_cons_true (Fin.tail α)
      rw [hcons, hα] at hcard
      have htail : Fin.tail α ∈ wordsLen L a := by
        simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcard.symm
      have ha_le : a ≤ L := by
        rw [hcard]
        calc (Finset.univ.filter (fun j : Fin L => Fin.tail α j = false)).card
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
          _ = L := by simp
      have hb_pos : 1 ≤ b := by omega
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb_pos
      have hih := ih a b' p (q + 1) (by omega) (Fin.tail α) htail
      rw [← hcons, Fin.sum_univ_succ, bwShift_cons_true_zero]
      simp only [bwShift_cons_true_succ]
      have hstep : (a + p + 1) * (b' + (q + 1) + 1) = (a + p + 1) * (b' + 1 + q + 1) := by ring
      linarith

private lemma sum_bwShift_rat {L a b p q : ℕ} (hab : a + b = L) {α : Fin L → Bool}
    (hα : α ∈ wordsLen L a) :
    (∑ i : Fin L, (bwShift p q α i : ℚ)) =
      ((a : ℚ) * ((q : ℚ) + 1) + (b : ℚ) * ((p : ℚ) + 1) + (a : ℚ) * (b : ℚ)) := by
  have hnat := sum_bwShift_nat L a b p q hab α hα
  have hq : ((∑ i : Fin L, bwShift p q α i : ℕ) : ℚ) + (((p + 1) * (q + 1) : ℕ) : ℚ) =
      (((a + p + 1) * (b + q + 1) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq
  linarith

private def F1 (L a p q : ℕ) : ℚ :=
  ∑ α ∈ wordsLen L a,
    (∏ i, (bwShift p q α i : ℚ)) / denQ (fun i => (bwShift p q α i : ℚ))

private lemma F1_closed :
    ∀ (L a b p q : ℕ), a + b = L →
      F1 L a p q =
        (((b + p + q + 1).factorial * (a + p + q + 1).factorial : ℕ) : ℚ) /
          (((a.factorial * b.factorial * (a + b + p + q + 1).factorial *
              (p + q + 1).factorial : ℕ) : ℚ)) := by
  intro L
  induction L with
  | zero =>
    intro a b p q hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    unfold F1
    rw [wordsLen_zero_zero, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, denQ_zero, div_one, Nat.factorial_zero,
      one_mul, zero_add]
    have hpos : (0 : ℚ) < ((p + q + 1).factorial : ℚ) := by positivity
    field_simp
  | succ L ih =>
    intro a b p q hab
    let D : ℚ := (a : ℚ) * ((q : ℚ) + 1) + (b : ℚ) * ((p : ℚ) + 1) + (a : ℚ) * (b : ℚ)
    have hD_pos : 0 < D := by
      dsimp [D]
      have hne : a ≠ 0 ∨ b ≠ 0 := by omega
      rcases hne with ha | hb
      · have ha' : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
        positivity
      · have hb' : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
        positivity
    have hF1_eq :
        F1 (L + 1) a p q =
          (match a with
            | 0 => 0
            | a' + 1 => ((q : ℚ) + 1) / D * F1 L a' (p + 1) q) +
          (match b with
            | 0 => 0
            | _ + 1 => ((p : ℚ) + 1) / D * F1 L a p (q + 1)) := by
      unfold F1
      rw [sum_wordsLen_succ]
      congr 1
      · cases a with
        | zero => rfl
        | succ a' =>
          dsimp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β hβ => ?_
          have hcons_mem : Fin.cons false β ∈ wordsLen (L + 1) (a' + 1) := by
            simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
            rw [card_false_cons_false, hβ]
          have hsum := sum_bwShift_rat (p := p) (q := q) hab hcons_mem
          rw [Fin.prod_univ_succ, denQ_succ, hsum, bwShift_cons_false_zero]
          simp only [bwShift_cons_false_succ, Nat.cast_add, Nat.cast_one]
          dsimp [D]
          simp only [Nat.cast_add, Nat.cast_one]
          rw [mul_div_mul_comm]
      · cases b with
        | zero =>
          dsimp only
          have hlt : L < a := by omega
          rw [wordsLen_eq_empty_of_lt hlt, Finset.sum_empty]
        | succ b' =>
          dsimp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β hβ => ?_
          have hcons_mem : Fin.cons true β ∈ wordsLen (L + 1) a := by
            simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
            rw [card_false_cons_true, hβ]
          have hsum := sum_bwShift_rat (p := p) (q := q) hab hcons_mem
          rw [Fin.prod_univ_succ, denQ_succ, hsum, bwShift_cons_true_zero]
          simp only [bwShift_cons_true_succ, Nat.cast_add, Nat.cast_one]
          dsimp [D]
          simp only [Nat.cast_add, Nat.cast_one]
          rw [mul_div_mul_comm]
    rw [hF1_eq]
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        dsimp only
        rw [zero_add, ih 0 b' p (q + 1) (by omega)]
        dsimp [D]
        have hf1 : (b' + 1).factorial = (b' + 1) * b'.factorial := Nat.factorial_succ b'
        have heq1 : b' + p + (q + 1) + 1 = b' + 1 + p + q + 1 := by omega
        have heq2 : 0 + (b' + 1) + p + q + 1 = b' + 1 + p + q + 1 := by omega
        have heq3 : 0 + b' + p + (q + 1) + 1 = b' + 1 + p + q + 1 := by omega
        have heq4 : 0 + p + (q + 1) + 1 = p + (q + 1) + 1 := by omega
        have heq5 : 0 + p + q + 1 = p + q + 1 := by omega
        rw [heq1, heq2, heq3, heq4, heq5, hf1]
        push_cast
        have hpos1 : (0 : ℚ) < (b'.factorial : ℚ) := by positivity
        have hpos2 : (0 : ℚ) < ((b' + 1 + p + q + 1).factorial : ℚ) := by positivity
        have hpos3 : (0 : ℚ) < ((p + (q + 1) + 1).factorial : ℚ) := by positivity
        have hpos4 : (0 : ℚ) < ((p + q + 1).factorial : ℚ) := by positivity
        field_simp
        ring
    | succ a' =>
      cases b with
      | zero =>
        dsimp only
        rw [add_zero, ih a' 0 (p + 1) q (by omega)]
        dsimp [D]
        have hf1 : (a' + 1).factorial = (a' + 1) * a'.factorial := Nat.factorial_succ a'
        have heq1 : a' + (p + 1) + q + 1 = a' + 1 + p + q + 1 := by omega
        have heq2 : a' + 1 + 0 + p + q + 1 = a' + 1 + p + q + 1 := by omega
        have heq4 : 0 + (p + 1) + q + 1 = p + 1 + q + 1 := by omega
        have heq5 : 0 + p + q + 1 = p + q + 1 := by omega
        rw [heq1, heq2, heq4, heq5, hf1]
        push_cast
        have hpos1 : (0 : ℚ) < (a'.factorial : ℚ) := by positivity
        have hpos2 : (0 : ℚ) < ((a' + 1 + p + q + 1).factorial : ℚ) := by positivity
        have hpos3 : (0 : ℚ) < ((p + 1 + q + 1).factorial : ℚ) := by positivity
        have hpos4 : (0 : ℚ) < ((p + q + 1).factorial : ℚ) := by positivity
        field_simp
        ring
      | succ b' =>
        dsimp only
        rw [ih a' (b' + 1) (p + 1) q (by omega), ih (a' + 1) b' p (q + 1) (by omega)]
        dsimp [D]
        have heq_ab1 : a' + (b' + 1) + (p + 1) + q + 1 = a' + 1 + (b' + 1) + p + q + 1 := by omega
        have heq_ab2 : a' + 1 + b' + p + (q + 1) + 1 = a' + 1 + (b' + 1) + p + q + 1 := by omega
        have heq_s1 : (p + 1) + q + 1 = (p + q + 1) + 1 := by omega
        have heq_s2 : p + (q + 1) + 1 = (p + q + 1) + 1 := by omega
        have heq_b1 : (b' + 1) + (p + 1) + q + 1 = (b' + 1 + p + q + 1) + 1 := by omega
        have heq_a1 : a' + (p + 1) + q + 1 = a' + 1 + p + q + 1 := by omega
        have heq_b2 : b' + p + (q + 1) + 1 = b' + 1 + p + q + 1 := by omega
        have heq_a2 : (a' + 1) + p + (q + 1) + 1 = (a' + 1 + p + q + 1) + 1 := by omega
        rw [heq_ab1, heq_ab2, heq_s1, heq_s2, heq_b1, heq_a1, heq_b2, heq_a2]
        rw [Nat.factorial_succ (a'), Nat.factorial_succ (b'),
          Nat.factorial_succ (p + q + 1),
          Nat.factorial_succ (b' + 1 + p + q + 1),
          Nat.factorial_succ (a' + 1 + p + q + 1)]
        push_cast
        have hp1 : (0 : ℚ) < (a'.factorial : ℚ) := by positivity
        have hp2 : (0 : ℚ) < (b'.factorial : ℚ) := by positivity
        have hp3 : (0 : ℚ) < ((a' + 1 + (b' + 1) + p + q + 1).factorial : ℚ) := by positivity
        have hp4 : (0 : ℚ) < ((p + q + 1).factorial : ℚ) := by positivity
        have hp5 : (0 : ℚ) < (((a' : ℚ) + 1) * ((q : ℚ) + 1) +
            ((b' : ℚ) + 1) * ((p : ℚ) + 1) + ((a' : ℚ) + 1) * ((b' : ℚ) + 1)) := by positivity
        field_simp
        ring

private lemma part1 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sumXY m n 1 0 = ((m * n : ℕ) : ℚ) / ((m + n - 1).factorial : ℚ) := by
  have hsum : sumXY m n 1 0 = F1 (m + n - 2) (m - 1) 0 0 := by
    unfold sumXY F1 words wordsLen
    refine Finset.sum_congr rfl fun α _ => ?_
    have hdw : dw α 1 0 = fun i => (bwShift 0 0 α i : ℚ) := by
      funext i
      simp [dw, bwShift_zero_zero]
    rw [hdw]
  rw [hsum, F1_closed (m + n - 2) (m - 1) (n - 1) 0 0 (by omega)]
  have h1 : n - 1 + 0 + 0 + 1 = n := by omega
  have h2 : m - 1 + 0 + 0 + 1 = m := by omega
  have h3 : m - 1 + (n - 1) + 0 + 0 + 1 = m + n - 1 := by omega
  rw [h1, h2, h3]
  have hm_fac : m.factorial = m * (m - 1).factorial := Nat.mul_factorial_pred (by omega) |>.symm
  have hn_fac : n.factorial = n * (n - 1).factorial := Nat.mul_factorial_pred (by omega) |>.symm
  rw [hm_fac, hn_fac]
  push_cast
  have hp1 : (0 : ℚ) < ((m - 1).factorial : ℚ) := by positivity
  have hp2 : (0 : ℚ) < ((n - 1).factorial : ℚ) := by positivity
  have hp3 : (0 : ℚ) < ((m + n - 1).factorial : ℚ) := by positivity
  field_simp
  ring

/-! ### Part 2: `sum2 m n` and `sumXY m n 0 1` -/

private def triSum (a p : ℕ) : ℚ :=
  ∑ k ∈ Finset.range a, ((p + 1 + k : ℕ) : ℚ)

private lemma triSum_zero (p : ℕ) : triSum 0 p = 0 := by
  simp [triSum]

private lemma triSum_succ (a p : ℕ) :
    triSum (a + 1) p = ((p : ℚ) + 1) + triSum a (p + 1) := by
  unfold triSum
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · push_cast; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring

private lemma triSum_closed (a p : ℕ) :
    triSum a p = (a : ℚ) * (2 * (p : ℚ) + (a : ℚ) + 1) / 2 := by
  induction a with
  | zero => simp [triSum]
  | succ k ih =>
    unfold triSum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma triSum_pos {a : ℕ} (ha : 1 ≤ a) (p : ℕ) : 0 < triSum a p := by
  rw [triSum_closed]
  have ha' : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
  positivity

private lemma sum_cwShift_rat :
    ∀ (L a b p q : ℕ), a + b = L → ∀ α ∈ wordsLen L a,
      (∑ i : Fin L, (cwShift p q α i : ℚ)) = triSum a p + triSum b q := by
  intro L
  induction L with
  | zero =>
    intro a b p q hab α _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [triSum_zero]
  | succ L ih =>
    intro a b p q hab α hα
    simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    cases h0 : α 0 with
    | false =>
      have hcons : Fin.cons false (Fin.tail α) = α := by
        funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa using h0.symm
      have hcard := card_false_cons_false (Fin.tail α)
      rw [hcons, hα] at hcard
      have ha_pos : 1 ≤ a := by omega
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha_pos
      have htail : Fin.tail α ∈ wordsLen L a' := by
        simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hih := ih a' b (p + 1) q (by omega) (Fin.tail α) htail
      rw [← hcons, Fin.sum_univ_succ, cwShift_cons_false_zero]
      simp only [cwShift_cons_false_succ, Nat.cast_add, Nat.cast_one]
      rw [hih, triSum_succ]
      ring
    | true =>
      have hcons : Fin.cons true (Fin.tail α) = α := by
        funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa using h0.symm
      have hcard := card_false_cons_true (Fin.tail α)
      rw [hcons, hα] at hcard
      have htail : Fin.tail α ∈ wordsLen L a := by
        simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcard.symm
      have ha_le : a ≤ L := by
        rw [hcard]
        calc (Finset.univ.filter (fun j : Fin L => Fin.tail α j = false)).card
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
          _ = L := by simp
      have hb_pos : 1 ≤ b := by omega
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb_pos
      have hih := ih a b' p (q + 1) (by omega) (Fin.tail α) htail
      rw [← hcons, Fin.sum_univ_succ, cwShift_cons_true_zero]
      simp only [cwShift_cons_true_succ, Nat.cast_add, Nat.cast_one]
      rw [hih, triSum_succ]
      ring

private def G : ℕ → ℕ → ℚ
  | 0, _ => 1
  | a + 1, p => (1 / triSum (a + 1) p) * G a (p + 1)

private lemma G_closed :
    ∀ (a p : ℕ),
      G a p = ((2 ^ a * (2 * p + a).factorial : ℕ) : ℚ) /
        ((a.factorial * (2 * p + 2 * a).factorial : ℕ) : ℚ) := by
  intro a
  induction a with
  | zero =>
    intro p
    simp only [G, pow_zero, add_zero, one_mul, Nat.factorial_zero, mul_zero]
    have hp : (0 : ℚ) < ((2 * p).factorial : ℚ) := by positivity
    field_simp
  | succ a ih =>
    intro p
    simp only [G, ih (p + 1), triSum_closed]
    have h1 : 2 * (p + 1) + a = (2 * p + (a + 1)) + 1 := by omega
    have h2 : 2 * (p + 1) + 2 * a = 2 * p + 2 * (a + 1) := by omega
    rw [h1, h2, Nat.factorial_succ (2 * p + (a + 1)), Nat.factorial_succ a, pow_succ]
    push_cast
    have hp1 : (0 : ℚ) < (a.factorial : ℚ) := by positivity
    have hp2 : (0 : ℚ) < ((2 * p + 2 * (a + 1)).factorial : ℚ) := by positivity
    have hp3 : (0 : ℚ) < ((a : ℚ) + 1) := by positivity
    have hp4 : (0 : ℚ) < (2 * (p : ℚ) + ((a : ℚ) + 1) + 1) := by positivity
    field_simp

private def F2 (L a p q : ℕ) : ℚ :=
  ∑ α ∈ wordsLen L a, 1 / denQ (fun i => (cwShift p q α i : ℚ))

private lemma F2_factor :
    ∀ (L a b p q : ℕ), a + b = L → F2 L a p q = G a p * G b q := by
  intro L
  induction L with
  | zero =>
    intro a b p q hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    unfold F2
    rw [wordsLen_zero_zero, Finset.sum_singleton, denQ_zero]
    simp [G]
  | succ L ih =>
    intro a b p q hab
    let D : ℚ := triSum a p + triSum b q
    have hF2_eq :
        F2 (L + 1) a p q =
          (match a with
            | 0 => 0
            | a' + 1 => (1 / D) * F2 L a' (p + 1) q) +
          (match b with
            | 0 => 0
            | _ + 1 => (1 / D) * F2 L a p (q + 1)) := by
      unfold F2
      rw [sum_wordsLen_succ]
      congr 1
      · cases a with
        | zero => rfl
        | succ a' =>
          dsimp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β hβ => ?_
          have hcons_mem : Fin.cons false β ∈ wordsLen (L + 1) (a' + 1) := by
            simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
            rw [card_false_cons_false, hβ]
          have hsum := sum_cwShift_rat (L + 1) (a' + 1) b p q hab _ hcons_mem
          rw [denQ_succ, hsum]
          simp only [cwShift_cons_false_succ]
          change 1 / (D * denQ (fun j : Fin L => (cwShift (p + 1) q β j : ℚ))) =
            1 / D * (1 / denQ (fun j : Fin L => (cwShift (p + 1) q β j : ℚ)))
          rw [one_div_mul_one_div]
      · cases b with
        | zero =>
          dsimp only
          have hlt : L < a := by omega
          rw [wordsLen_eq_empty_of_lt hlt, Finset.sum_empty]
        | succ b' =>
          dsimp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β hβ => ?_
          have hcons_mem : Fin.cons true β ∈ wordsLen (L + 1) a := by
            simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
            rw [card_false_cons_true, hβ]
          have hsum := sum_cwShift_rat (L + 1) a (b' + 1) p q hab _ hcons_mem
          rw [denQ_succ, hsum]
          simp only [cwShift_cons_true_succ]
          change 1 / (D * denQ (fun j : Fin L => (cwShift p (q + 1) β j : ℚ))) =
            1 / D * (1 / denQ (fun j : Fin L => (cwShift p (q + 1) β j : ℚ)))
          rw [one_div_mul_one_div]
    rw [hF2_eq]
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        dsimp only
        rw [zero_add, ih 0 b' p (q + 1) (by omega)]
        dsimp [D]
        rw [triSum_zero, zero_add]
        simp only [G, one_mul]
    | succ a' =>
      cases b with
      | zero =>
        dsimp only
        rw [add_zero, ih a' 0 (p + 1) q (by omega)]
        dsimp [D]
        rw [triSum_zero, add_zero]
        simp only [G, mul_one]
      | succ b' =>
        dsimp only
        rw [ih a' (b' + 1) (p + 1) q (by omega), ih (a' + 1) b' p (q + 1) (by omega)]
        dsimp [D]
        have hta : 0 < triSum (a' + 1) p := triSum_pos (by omega) p
        have htb : 0 < triSum (b' + 1) q := triSum_pos (by omega) q
        have htab : 0 < triSum (a' + 1) p + triSum (b' + 1) q := add_pos hta htb
        simp only [G]
        field_simp

private lemma prod_cwShift_nat :
    ∀ (L a b p q : ℕ), a + b = L → ∀ α ∈ wordsLen L a,
      (∏ i : Fin L, cwShift p q α i) * p.factorial * q.factorial =
        (p + a).factorial * (q + b).factorial := by
  intro L
  induction L with
  | zero =>
    intro a b p q hab α _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp
  | succ L ih =>
    intro a b p q hab α hα
    simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    cases h0 : α 0 with
    | false =>
      have hcons : Fin.cons false (Fin.tail α) = α := by
        funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa using h0.symm
      have hcard := card_false_cons_false (Fin.tail α)
      rw [hcons, hα] at hcard
      have ha_pos : 1 ≤ a := by omega
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha_pos
      have htail : Fin.tail α ∈ wordsLen L a' := by
        simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hih := ih a' b (p + 1) q (by omega) (Fin.tail α) htail
      rw [← hcons, Fin.prod_univ_succ, cwShift_cons_false_zero]
      simp only [cwShift_cons_false_succ]
      have hfac : (p + 1) * p.factorial = (p + 1).factorial := (Nat.factorial_succ p).symm
      have hpa : p + 1 + a' = p + (a' + 1) := by omega
      calc ((p + 1) * ∏ j : Fin L, cwShift (p + 1) q (Fin.tail α) j) * p.factorial * q.factorial
        _ = (∏ j : Fin L, cwShift (p + 1) q (Fin.tail α) j) * ((p + 1) * p.factorial) *
              q.factorial := by ring
        _ = (∏ j : Fin L, cwShift (p + 1) q (Fin.tail α) j) * (p + 1).factorial *
              q.factorial := by rw [hfac]
        _ = (p + 1 + a').factorial * (q + b).factorial := hih
        _ = (p + (a' + 1)).factorial * (q + b).factorial := by rw [hpa]
    | true =>
      have hcons : Fin.cons true (Fin.tail α) = α := by
        funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa using h0.symm
      have hcard := card_false_cons_true (Fin.tail α)
      rw [hcons, hα] at hcard
      have htail : Fin.tail α ∈ wordsLen L a := by
        simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcard.symm
      have ha_le : a ≤ L := by
        rw [hcard]
        calc (Finset.univ.filter (fun j : Fin L => Fin.tail α j = false)).card
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
          _ = L := by simp
      have hb_pos : 1 ≤ b := by omega
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb_pos
      have hih := ih a b' p (q + 1) (by omega) (Fin.tail α) htail
      rw [← hcons, Fin.prod_univ_succ, cwShift_cons_true_zero]
      simp only [cwShift_cons_true_succ]
      have hfac : (q + 1) * q.factorial = (q + 1).factorial := (Nat.factorial_succ q).symm
      have hqb : q + 1 + b' = q + (b' + 1) := by omega
      calc ((q + 1) * ∏ j : Fin L, cwShift p (q + 1) (Fin.tail α) j) * p.factorial * q.factorial
        _ = (∏ j : Fin L, cwShift p (q + 1) (Fin.tail α) j) * p.factorial *
              ((q + 1) * q.factorial) := by ring
        _ = (∏ j : Fin L, cwShift p (q + 1) (Fin.tail α) j) * p.factorial *
              (q + 1).factorial := by rw [hfac]
        _ = (p + a).factorial * (q + 1 + b').factorial := hih
        _ = (p + a).factorial * (q + (b' + 1)).factorial := by rw [hqb]

private lemma part2_sum2 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sum2 m n = ((2 ^ (m - 1) * 2 ^ (n - 1) : ℕ) : ℚ) /
      (((2 * m - 2).factorial * (2 * n - 2).factorial : ℕ) : ℚ) := by
  have hsum : sum2 m n = F2 (m + n - 2) (m - 1) 0 0 := by
    unfold sum2 F2 words wordsLen
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [cwShift_zero_zero]
  rw [hsum, F2_factor (m + n - 2) (m - 1) (n - 1) 0 0 (by omega), G_closed, G_closed]
  have hm2 : 2 * 0 + 2 * (m - 1) = 2 * m - 2 := by omega
  have hn2 : 2 * 0 + 2 * (n - 1) = 2 * n - 2 := by omega
  rw [hm2, hn2]
  simp only [mul_zero, zero_add]
  push_cast
  have hp1 : (0 : ℚ) < ((m - 1).factorial : ℚ) := by positivity
  have hp2 : (0 : ℚ) < ((n - 1).factorial : ℚ) := by positivity
  have hp3 : (0 : ℚ) < ((2 * m - 2).factorial : ℚ) := by positivity
  have hp4 : (0 : ℚ) < ((2 * n - 2).factorial : ℚ) := by positivity
  field_simp

private lemma part2_sumXY (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sumXY m n 0 1 =
      ((2 ^ (m - 1) * (m - 1).factorial * 2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℚ) /
        (((2 * m - 2).factorial * (2 * n - 2).factorial : ℕ) : ℚ) := by
  have hrel : sumXY m n 0 1 =
      (((m - 1).factorial * (n - 1).factorial : ℕ) : ℚ) * sum2 m n := by
    unfold sumXY sum2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hdw : dw α 0 1 = fun i => (cw α i : ℚ) := by
      funext i; simp [dw]
    rw [hdw]
    have hprod_nat := prod_cwShift_nat (m + n - 2) (m - 1) (n - 1) 0 0 (by omega) α hα
    simp only [cwShift_zero_zero, Nat.factorial_zero, mul_one, zero_add] at hprod_nat
    have hprod_q : (∏ i : Fin (m + n - 2), (cw α i : ℚ)) =
        (((m - 1).factorial * (n - 1).factorial : ℕ) : ℚ) := by
      exact_mod_cast hprod_nat
    rw [hprod_q]
    ring
  rw [hrel, part2_sum2 m n hm hn]
  push_cast
  ring

/-! ### Part 3: `sumXY m n 1 1` -/

private lemma bw_add_cw {L : ℕ} (α : Fin L → Bool) (i : Fin L) :
    bw α i + cw α i = i.val + 2 := by
  unfold bw cw
  have hcw_eq :
      (Finset.univ.filter (fun j : Fin L => j ≤ i ∧ α j = α i)).card =
        (Finset.univ.filter (fun j : Fin L => j < i ∧ α j = α i)).card + 1 := by
    have hins :
        Finset.univ.filter (fun j : Fin L => j ≤ i ∧ α j = α i) =
          insert i (Finset.univ.filter (fun j : Fin L => j < i ∧ α j = α i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hle, heq⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, heq⟩
      · intro h
        rcases h with rfl | ⟨hlt, heq⟩
        · exact ⟨le_rfl, rfl⟩
        · exact ⟨le_of_lt hlt, heq⟩
    rw [hins, Finset.card_insert_of_notMem]
    simp
  rw [hcw_eq]
  have hpart :
      (Finset.univ.filter (fun j : Fin L => j < i ∧ α j ≠ α i)).card +
        (Finset.univ.filter (fun j : Fin L => j < i ∧ α j = α i)).card =
      (Finset.univ.filter (fun j : Fin L => j < i)).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : α j = α i <;> by_cases hlt : j < i <;> simp [h, hlt]
  have hlt_card : (Finset.univ.filter (fun j : Fin L => j < i)).card = i.val := by
    have hIio : Finset.univ.filter (fun j : Fin L => j < i) = Finset.Iio i := by
      ext j; simp
    rw [hIio, Fin.card_Iio]
  omega

private lemma card_wordsLen_rat :
    ∀ (L a : ℕ), ((wordsLen L a).card : ℚ) = (Nat.choose L a : ℚ) := by
  intro L
  induction L with
  | zero =>
    intro a
    cases a with
    | zero =>
      rw [wordsLen_zero_zero, Finset.card_singleton]
      simp
    | succ a' =>
      rw [wordsLen_eq_empty_of_lt (Nat.succ_pos a'), Finset.card_empty]
      simp
  | succ L ih =>
    intro a
    have hsum := sum_wordsLen_succ (L := L) (a := a) (fun _ => (1 : ℚ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    rw [hsum]
    cases a with
    | zero =>
      dsimp only
      rw [ih 0]
      simp
    | succ a' =>
      dsimp only
      rw [ih a', ih (a' + 1), Nat.choose_succ_succ]
      push_cast
      ring

private lemma prod_val_add_two (L : ℕ) :
    (∏ i : Fin L, ((i.val + 2 : ℕ) : ℚ)) = ((L + 1).factorial : ℚ) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ (k + 1)]
    push_cast
    ring

private lemma inv_denQ_val_add_two (L : ℕ) :
    1 / denQ (fun i : Fin L => ((i.val + 2 : ℕ) : ℚ)) = G L 1 := by
  have hsingle : wordsLen L L = {fun _ : Fin L => false} := by
    ext α
    simp only [wordsLen, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcard
      have hall : Finset.univ.filter (fun i : Fin L => α i = false) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        simpa using hcard
      funext i
      have hi : i ∈ Finset.univ.filter (fun j : Fin L => α j = false) := by
        rw [hall]; exact Finset.mem_univ i
      simpa using hi
    · intro h
      subst h
      simp
  have hcw_all : ∀ i : Fin L, cwShift 1 0 (fun _ : Fin L => false) i = i.val + 2 := by
    intro i
    simp only [cwShift, ↓reduceIte, cw]
    have hIic : Finset.univ.filter (fun j : Fin L => j ≤ i ∧ True) = Finset.Iic i := by
      ext j; simp
    rw [hIic, Fin.card_Iic]
  have hF2 := F2_factor L L 0 1 0 (by omega)
  unfold F2 at hF2
  rw [hsingle, Finset.sum_singleton] at hF2
  simp only [G, mul_one] at hF2
  convert hF2 using 3
  funext i
  exact congrArg (fun n : ℕ => (n : ℚ)) (hcw_all i).symm

private lemma part3 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sumXY m n 1 1 =
      ((Nat.choose (m + n - 2) (m - 1) * (m + n - 1) *
          2 ^ (m + n - 2) * (m + n).factorial : ℕ) : ℚ) /
        ((2 * (m + n - 1)).factorial : ℚ) := by
  let L := m + n - 2
  have hdw : ∀ α : Fin L → Bool, dw α 1 1 = fun i => ((i.val + 2 : ℕ) : ℚ) := by
    intro α
    funext i
    have hbc := bw_add_cw α i
    have hbc_q : (bw α i : ℚ) + (cw α i : ℚ) = ((i.val + 2 : ℕ) : ℚ) := by
      exact_mod_cast hbc
    simp only [dw, one_mul]
    exact hbc_q
  have hsum : sumXY m n 1 1 =
      ((wordsLen L (m - 1)).card : ℚ) *
        ((∏ i : Fin L, ((i.val + 2 : ℕ) : ℚ)) *
          (1 / denQ (fun i : Fin L => ((i.val + 2 : ℕ) : ℚ)))) := by
    unfold sumXY words
    change ∑ α ∈ wordsLen L (m - 1), (∏ i, dw α 1 1 i) / denQ (dw α 1 1) = _
    have hcongr :
        ∑ α ∈ wordsLen L (m - 1), (∏ i, dw α 1 1 i) / denQ (dw α 1 1) =
          ∑ _α ∈ wordsLen L (m - 1),
            (∏ i : Fin L, ((i.val + 2 : ℕ) : ℚ)) *
              (1 / denQ (fun i : Fin L => ((i.val + 2 : ℕ) : ℚ))) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hdw α]
      ring
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, card_wordsLen_rat, prod_val_add_two, inv_denQ_val_add_two, G_closed L 1]
  have hL1 : L + 1 = m + n - 1 := by omega
  have hL2 : 2 * 1 + L = m + n := by omega
  have hL3 : 2 * 1 + 2 * L = 2 * (m + n - 1) := by omega
  have hLfac : (L + 1).factorial = (L + 1) * L.factorial := Nat.factorial_succ L
  rw [hLfac, hL1, hL2, hL3]
  push_cast
  have hp1 : (0 : ℚ) < (L.factorial : ℚ) := by positivity
  have hp2 : (0 : ℚ) < ((2 * (m + n - 1)).factorial : ℚ) := by positivity
  field_simp
  ring

/-! ### Part 4a: Exact rational formula for `sumXY 3 3 x y` -/

private def w0 : Fin 4 → Bool := ![false, false, true, true]
private def w1 : Fin 4 → Bool := ![false, true, false, true]
private def w2 : Fin 4 → Bool := ![false, true, true, false]
private def w3 : Fin 4 → Bool := ![true, false, false, true]
private def w4 : Fin 4 → Bool := ![true, false, true, false]
private def w5 : Fin 4 → Bool := ![true, true, false, false]

private lemma words_3_3_eq : words 3 3 = {w0, w1, w2, w3, w4, w5} := by
  ext α
  have hα : α = ![α 0, α 1, α 2, α 3] := by
    funext i; fin_cases i <;> rfl
  rw [hα]
  cases α 0 <;> cases α 1 <;> cases α 2 <;> cases α 3 <;> decide

private lemma term4_eq (α : Fin 4 → Bool) (x y : ℚ) :
    (∏ i, dw α x y i) / denQ (dw α x y) =
      (dw α x y 0 * dw α x y 1 * dw α x y 2 * dw α x y 3) /
        (dw α x y 3 * (dw α x y 2 + dw α x y 3) *
          (dw α x y 1 + dw α x y 2 + dw α x y 3) *
          (dw α x y 0 + dw α x y 1 + dw α x y 2 + dw α x y 3)) := by
  have hprod : (∏ i : Fin 4, dw α x y i) =
      dw α x y 0 * dw α x y 1 * dw α x y 2 * dw α x y 3 := by
    rw [Fin.prod_univ_four]
  have hden : denQ (dw α x y) =
      dw α x y 3 * (dw α x y 2 + dw α x y 3) *
        (dw α x y 1 + dw α x y 2 + dw α x y 3) *
        (dw α x y 0 + dw α x y 1 + dw α x y 2 + dw α x y 3) := by
    have h23 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    rw [denQ_succ, denQ_succ, denQ_succ, denQ_succ, denQ_zero]
    rw [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h23]
    ring
  rw [hprod, hden]

private lemma term4_w0 (x y : ℚ) :
    (∏ i, dw w0 x y i) / denQ (dw w0 x y) =
      ((x + y) * (x + 2 * y) * (3 * x + y) * (3 * x + 2 * y)) /
        ((3 * x + 2 * y) * (6 * x + 3 * y) * (7 * x + 5 * y) * (8 * x + 6 * y)) := by
  rw [term4_eq]
  have hb0 : bw w0 0 = 1 := by decide
  have hb1 : bw w0 1 = 1 := by decide
  have hb2 : bw w0 2 = 3 := by decide
  have hb3 : bw w0 3 = 3 := by decide
  have hc0 : cw w0 0 = 1 := by decide
  have hc1 : cw w0 1 = 2 := by decide
  have hc2 : cw w0 2 = 1 := by decide
  have hc3 : cw w0 3 = 2 := by decide
  simp only [dw, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
  norm_num
  ring

private lemma term4_w5 (x y : ℚ) :
    (∏ i, dw w5 x y i) / denQ (dw w5 x y) =
      ((x + y) * (x + 2 * y) * (3 * x + y) * (3 * x + 2 * y)) /
        ((3 * x + 2 * y) * (6 * x + 3 * y) * (7 * x + 5 * y) * (8 * x + 6 * y)) := by
  rw [term4_eq]
  have hb0 : bw w5 0 = 1 := by decide
  have hb1 : bw w5 1 = 1 := by decide
  have hb2 : bw w5 2 = 3 := by decide
  have hb3 : bw w5 3 = 3 := by decide
  have hc0 : cw w5 0 = 1 := by decide
  have hc1 : cw w5 1 = 2 := by decide
  have hc2 : cw w5 2 = 1 := by decide
  have hc3 : cw w5 3 = 2 := by decide
  simp only [dw, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
  norm_num
  ring

private lemma term4_w1 (x y : ℚ) :
    (∏ i, dw w1 x y i) / denQ (dw w1 x y) =
      ((x + y) * (2 * x + y) * (2 * x + 2 * y) * (3 * x + 2 * y)) /
        ((3 * x + 2 * y) * (5 * x + 4 * y) * (7 * x + 5 * y) * (8 * x + 6 * y)) := by
  rw [term4_eq]
  have hb0 : bw w1 0 = 1 := by decide
  have hb1 : bw w1 1 = 2 := by decide
  have hb2 : bw w1 2 = 2 := by decide
  have hb3 : bw w1 3 = 3 := by decide
  have hc0 : cw w1 0 = 1 := by decide
  have hc1 : cw w1 1 = 1 := by decide
  have hc2 : cw w1 2 = 2 := by decide
  have hc3 : cw w1 3 = 2 := by decide
  simp only [dw, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
  norm_num
  ring

private lemma term4_w2 (x y : ℚ) :
    (∏ i, dw w2 x y i) / denQ (dw w2 x y) =
      ((x + y) * (2 * x + y) * (2 * x + 2 * y) * (3 * x + 2 * y)) /
        ((3 * x + 2 * y) * (5 * x + 4 * y) * (7 * x + 5 * y) * (8 * x + 6 * y)) := by
  rw [term4_eq]
  have hb0 : bw w2 0 = 1 := by decide
  have hb1 : bw w2 1 = 2 := by decide
  have hb2 : bw w2 2 = 2 := by decide
  have hb3 : bw w2 3 = 3 := by decide
  have hc0 : cw w2 0 = 1 := by decide
  have hc1 : cw w2 1 = 1 := by decide
  have hc2 : cw w2 2 = 2 := by decide
  have hc3 : cw w2 3 = 2 := by decide
  simp only [dw, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
  norm_num
  ring

private lemma term4_w3 (x y : ℚ) :
    (∏ i, dw w3 x y i) / denQ (dw w3 x y) =
      ((x + y) * (2 * x + y) * (2 * x + 2 * y) * (3 * x + 2 * y)) /
        ((3 * x + 2 * y) * (5 * x + 4 * y) * (7 * x + 5 * y) * (8 * x + 6 * y)) := by
  rw [term4_eq]
  have hb0 : bw w3 0 = 1 := by decide
  have hb1 : bw w3 1 = 2 := by decide
  have hb2 : bw w3 2 = 2 := by decide
  have hb3 : bw w3 3 = 3 := by decide
  have hc0 : cw w3 0 = 1 := by decide
  have hc1 : cw w3 1 = 1 := by decide
  have hc2 : cw w3 2 = 2 := by decide
  have hc3 : cw w3 3 = 2 := by decide
  simp only [dw, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
  norm_num
  ring

private lemma term4_w4 (x y : ℚ) :
    (∏ i, dw w4 x y i) / denQ (dw w4 x y) =
      ((x + y) * (2 * x + y) * (2 * x + 2 * y) * (3 * x + 2 * y)) /
        ((3 * x + 2 * y) * (5 * x + 4 * y) * (7 * x + 5 * y) * (8 * x + 6 * y)) := by
  rw [term4_eq]
  have hb0 : bw w4 0 = 1 := by decide
  have hb1 : bw w4 1 = 2 := by decide
  have hb2 : bw w4 2 = 2 := by decide
  have hb3 : bw w4 3 = 3 := by decide
  have hc0 : cw w4 0 = 1 := by decide
  have hc1 : cw w4 1 = 1 := by decide
  have hc2 : cw w4 2 = 2 := by decide
  have hc3 : cw w4 3 = 2 := by decide
  simp only [dw, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
  norm_num
  ring

private lemma part4_formula (x y : ℚ) (hx : 0 < x) (hy : 0 < y) :
    sumXY 3 3 x y =
      (x + y) * (9 * x ^ 2 + 14 * x * y + 4 * y ^ 2) /
        (3 * (4 * x + 3 * y) * (2 * x + y) * (5 * x + 4 * y)) := by
  unfold sumXY
  rw [words_3_3_eq]
  have h01 : w0 ∉ ({w1, w2, w3, w4, w5} : Finset (Fin 4 → Bool)) := by decide
  have h12 : w1 ∉ ({w2, w3, w4, w5} : Finset (Fin 4 → Bool)) := by decide
  have h23 : w2 ∉ ({w3, w4, w5} : Finset (Fin 4 → Bool)) := by decide
  have h34 : w3 ∉ ({w4, w5} : Finset (Fin 4 → Bool)) := by decide
  have h45 : w4 ∉ ({w5} : Finset (Fin 4 → Bool)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
    Finset.sum_insert h34, Finset.sum_insert h45, Finset.sum_singleton]
  rw [term4_w0, term4_w1, term4_w2, term4_w3, term4_w4, term4_w5]
  have hd1 : 0 < 3 * x + 2 * y := by positivity
  have hd2 : 0 < 6 * x + 3 * y := by positivity
  have hd3 : 0 < 7 * x + 5 * y := by positivity
  have hd4 : 0 < 8 * x + 6 * y := by positivity
  have hd5 : 0 < 5 * x + 4 * y := by positivity
  have hd6 : 0 < 4 * x + 3 * y := by positivity
  have hd7 : 0 < 2 * x + y := by positivity
  field_simp
  ring

/-! ### Part 4b: No rational linear-factor product formula for `sumXY 3 3 x y` -/

private noncomputable def linPoly (p : ℚ × ℚ) : Polynomial ℚ :=
  Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2

private lemma eval_prod_linPoly (l : List (ℚ × ℚ)) (x : ℚ) :
    ((l.map linPoly).prod).eval x = (l.map fun p => p.1 * x + p.2 * 1).prod := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp [linPoly, ih]

private lemma natDegree_linPoly_le (p : ℚ × ℚ) : (linPoly p).natDegree ≤ 1 := by
  unfold linPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_mul_le) ?_
    simp
  · simp

private noncomputable def qPoly : Polynomial ℚ :=
  Polynomial.C 9 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 4

private lemma qPoly_natDegree : qPoly.natDegree = 2 := by
  have h1 : (Polynomial.C (9 : ℚ) * Polynomial.X ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul (by norm_num : (9 : ℚ) ≠ 0), Polynomial.natDegree_X_pow]
  have h2 : (Polynomial.C (14 : ℚ) * Polynomial.X + Polynomial.C 4).natDegree ≤ 1 := by
    exact natDegree_linPoly_le (14, 4)
  have hadd : qPoly = Polynomial.C 9 * Polynomial.X ^ 2 +
      (Polynomial.C 14 * Polynomial.X + Polynomial.C 4) := by
    unfold qPoly; ring
  rw [hadd, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact h1
  · omega

private lemma rat_sq_ne_thirteen (u : ℚ) : u ^ 2 ≠ 13 := by
  intro hu
  have hnum : (u.num : ℚ) / (u.den : ℚ) = u := u.num_div_den
  have hden_ne : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hz : (u.num : ℚ) ^ 2 = 13 * (u.den : ℚ) ^ 2 := by
    rw [← hnum, div_pow] at hu
    have hden2 : ((u.den : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 hden_ne
    exact (div_eq_iff hden2).mp hu
  have hint : (u.num : ℤ) ^ 2 = 13 * (u.den : ℤ) ^ 2 := by
    exact_mod_cast hz
  have hnat : u.num.natAbs ^ 2 = 13 * u.den ^ 2 := by
    have h1 : ((u.num.natAbs ^ 2 : ℕ) : ℤ) = (u.num : ℤ) ^ 2 := by
      push_cast
      exact sq_abs u.num
    have h2 : ((13 * u.den ^ 2 : ℕ) : ℤ) = 13 * (u.den : ℤ) ^ 2 := by push_cast; rfl
    exact_mod_cast (h1.trans (hint.trans h2.symm))
  have hp13 : Nat.Prime 13 := by norm_num
  have hdvd_a : 13 ∣ u.num.natAbs :=
    hp13.dvd_of_dvd_pow ⟨u.den ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := hdvd_a
  have hnat2 : u.den ^ 2 = 13 * k ^ 2 := by
    rw [hk] at hnat
    linarith
  have hdvd_b : 13 ∣ u.den :=
    hp13.dvd_of_dvd_pow ⟨k ^ 2, hnat2⟩
  have hcop : Nat.Coprime u.num.natAbs u.den := u.reduced
  have hdvd1 : 13 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨k, hk⟩ hdvd_b
  have hle : 13 ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
  omega

private lemma qPoly_eval_ne_zero (r : ℚ) : qPoly.eval r ≠ 0 := by
  intro hr
  unfold qPoly at hr
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hr
  have hsq : (9 * r + 7) ^ 2 = 13 := by linarith
  exact rat_sq_ne_thirteen (9 * r + 7) hsq

private lemma qPoly_irreducible : Irreducible qPoly := by
  have hdeg : qPoly.natDegree = 2 := qPoly_natDegree
  have hq_ne : qPoly ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp at hdeg
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro f g hfg
    have hf_ne : f ≠ 0 := by
      intro hf0; rw [hf0, zero_mul] at hfg; exact hq_ne hfg
    have hg_ne : g ≠ 0 := by
      intro hg0; rw [hg0, mul_zero] at hfg; exact hq_ne hfg
    have hsum : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf_ne hg_ne, ← hfg, hdeg]
    by_cases hf0 : f.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hf0] at hf_ne ⊢
      have hc : f.coeff 0 ≠ 0 := by
        intro h0; exact hf_ne (by simp [h0])
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    · by_cases hg0 : g.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg0] at hg_ne ⊢
        have hc : g.coeff 0 ≠ 0 := by
          intro h0; exact hg_ne (by simp [h0])
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
      · have hf1 : f.natDegree = 1 := by omega
        have hflin : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
          ext k
          rcases k with _ | k
          · simp
          · rcases k with _ | k
            · simp
            · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                Polynomial.coeff_C]
              have hgt : f.natDegree < k + 2 := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
              simp
        have ha_ne : f.coeff 1 ≠ 0 := by
          intro h0
          rw [h0, map_zero, zero_mul, zero_add] at hflin
          have hdeg0 : f.natDegree = 0 := by rw [hflin]; simp
          omega
        let r : ℚ := -(f.coeff 0) / (f.coeff 1)
        have hfr : f.eval r = 0 := by
          rw [hflin]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          field_simp
          ring
        have hqr : qPoly.eval r = 0 := by
          rw [hfg, Polynomial.eval_mul, hfr, zero_mul]
        exact absurd hqr (qPoly_eval_ne_zero r)

private lemma poly_eq_zero_of_pos_eval_eq_zero (R : Polynomial ℚ)
    (hR : ∀ x : ℚ, 0 < x → R.eval x = 0) : R = 0 := by
  by_contra hne
  let S : Finset ℚ := (Finset.range (R.roots.card + 1)).image (fun k : ℕ => ((k + 1 : ℕ) : ℚ))
  have hinj : Function.Injective (fun k : ℕ => ((k + 1 : ℕ) : ℚ)) := by
    intro a b hab
    have : a + 1 = b + 1 := Nat.cast_injective hab
    omega
  have hScard : S.card = R.roots.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : S ⊆ R.roots.toFinset := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨k, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hR ((k + 1 : ℕ) : ℚ) (by positivity)
  have hle : S.card ≤ R.roots.card := by
    calc S.card
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ R.roots.card := Multiset.toFinset_card_le R.roots
  omega

private lemma not_qPoly_dvd_of_deg_le_one {f : Polynomial ℚ} (hf : f ≠ 0) (hdeg : f.natDegree ≤ 1) :
    ¬ (qPoly ∣ f) := by
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hf
  rw [qPoly_natDegree] at hle
  omega

private lemma not_qPoly_dvd_prod_linPoly (l : List (ℚ × ℚ))
    (hne : ∀ p ∈ l, linPoly p ≠ 0) :
    ¬ (qPoly ∣ (l.map linPoly).prod) := by
  have hprime : Prime qPoly := qPoly_irreducible.prime
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact not_qPoly_dvd_of_deg_le_one one_ne_zero (by simp)
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    intro hdvd
    rcases hprime.dvd_or_dvd hdvd with h1 | h2
    · exact not_qPoly_dvd_of_deg_le_one (hne p List.mem_cons_self) (natDegree_linPoly_le p) h1
    · exact ih (fun q hq => hne q (List.mem_cons_of_mem p hq)) h2

private lemma part4_no_product :
    ¬ ∃ (c : ℚ) (num den : List (ℚ × ℚ)),
      ∀ x y : ℚ, 0 < x → 0 < y →
        sumXY 3 3 x y =
          c * (num.map fun p => p.1 * x + p.2 * y).prod /
            (den.map fun p => p.1 * x + p.2 * y).prod := by
  rintro ⟨c, num, den, h⟩
  have hpos1 : (0 : ℚ) < sumXY 3 3 1 1 := by
    rw [part4_formula 1 1 zero_lt_one zero_lt_one]
    norm_num
  have h1 := h 1 1 zero_lt_one zero_lt_one
  have hrhs1_ne :
      c * (num.map fun p => p.1 * 1 + p.2 * 1).prod /
        (den.map fun p => p.1 * 1 + p.2 * 1).prod ≠ 0 := by
    rw [← h1]
    exact ne_of_gt hpos1
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_mul, zero_div] at hrhs1_ne
    exact hrhs1_ne rfl
  have hnum1_ne : (num.map fun p => p.1 * 1 + p.2 * 1).prod ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_div] at hrhs1_ne
    exact hrhs1_ne rfl
  have hlin_ne : ∀ p ∈ num, linPoly p ≠ 0 := by
    intro p hp hlin0
    have heval : (linPoly p).eval 1 = 0 := by rw [hlin0]; simp
    have hp0 : p.1 * 1 + p.2 * 1 = 0 := by
      simpa [linPoly] using heval
    have hmem : (0 : ℚ) ∈ num.map (fun q => q.1 * 1 + q.2 * 1) := by
      rw [← hp0]
      exact List.mem_map_of_mem hp
    exact hnum1_ne (List.prod_eq_zero hmem)
  let Pnum : Polynomial ℚ := (num.map linPoly).prod
  let Pden : Polynomial ℚ := (den.map linPoly).prod
  let Lnum : Polynomial ℚ := (Polynomial.X + 1) * qPoly
  let Lden : Polynomial ℚ :=
    Polynomial.C 3 * (Polynomial.C 4 * Polynomial.X + Polynomial.C 3) *
      (Polynomial.C 2 * Polynomial.X + 1) *
      (Polynomial.C 5 * Polynomial.X + Polynomial.C 4)
  have hpoly_eq : Lnum * Pden = Polynomial.C c * Pnum * Lden := by
    have hdiff : Lnum * Pden - Polynomial.C c * Pnum * Lden = 0 := by
      refine poly_eq_zero_of_pos_eval_eq_zero _ fun x hx => ?_
      have hxy := h x 1 hx zero_lt_one
      rw [part4_formula x 1 hx zero_lt_one] at hxy
      have hlhs_pos :
          0 < (x + 1) * (9 * x ^ 2 + 14 * x * 1 + 4 * 1 ^ 2) /
            (3 * (4 * x + 3 * 1) * (2 * x + 1) * (5 * x + 4 * 1)) := by
        positivity
      have hden_ne : (den.map fun p => p.1 * x + p.2 * 1).prod ≠ 0 := by
        intro h0
        rw [h0, div_zero] at hxy
        linarith
      have hLden_ne : 3 * (4 * x + 3 * 1) * (2 * x + 1) * (5 * x + 4 * 1) ≠ 0 := by
        positivity
      have hcross :
          (x + 1) * (9 * x ^ 2 + 14 * x * 1 + 4 * 1 ^ 2) *
            (den.map fun p => p.1 * x + p.2 * 1).prod =
          c * (num.map fun p => p.1 * x + p.2 * 1).prod *
            (3 * (4 * x + 3 * 1) * (2 * x + 1) * (5 * x + 4 * 1)) := by
        exact (div_eq_div_iff hLden_ne hden_ne).mp hxy
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
        Lnum, Lden, qPoly, Pnum, Pden, eval_prod_linPoly]
      linarith
    exact sub_eq_zero.mp hdiff
  have hdvd : qPoly ∣ Polynomial.C c * Pnum * Lden := by
    refine ⟨(Polynomial.X + 1) * Pden, ?_⟩
    rw [← hpoly_eq]
    dsimp [Lnum]
    ring
  have hprime : Prime qPoly := qPoly_irreducible.prime
  have hnot_c : ¬ (qPoly ∣ Polynomial.C c) :=
    not_qPoly_dvd_of_deg_le_one (Polynomial.C_ne_zero.mpr hc_ne) (by simp)
  have hnot_Pnum : ¬ (qPoly ∣ Pnum) := not_qPoly_dvd_prod_linPoly num hlin_ne
  have hnot_Lden : ¬ (qPoly ∣ Lden) := by
    have h1 : ¬ (qPoly ∣ Polynomial.C (3 : ℚ)) :=
      not_qPoly_dvd_of_deg_le_one (by norm_num) (by simp)
    have h2 : ¬ (qPoly ∣ (Polynomial.C (4 : ℚ) * Polynomial.X + Polynomial.C 3)) := by
      refine not_qPoly_dvd_of_deg_le_one ?_ (natDegree_linPoly_le (4, 3))
      intro h0
      have := congrArg (Polynomial.eval (1 : ℚ)) h0
      norm_num at this
    have h3 : ¬ (qPoly ∣ (Polynomial.C (2 : ℚ) * Polynomial.X + 1)) := by
      refine not_qPoly_dvd_of_deg_le_one ?_ ?_
      · intro h0
        have := congrArg (Polynomial.eval (1 : ℚ)) h0
        norm_num at this
      · simpa [linPoly] using natDegree_linPoly_le (2, 1)
    have h4 : ¬ (qPoly ∣ (Polynomial.C (5 : ℚ) * Polynomial.X + Polynomial.C 4)) := by
      refine not_qPoly_dvd_of_deg_le_one ?_ (natDegree_linPoly_le (5, 4))
      intro h0
      have := congrArg (Polynomial.eval (1 : ℚ)) h0
      norm_num at this
    dsimp [Lden]
    intro hL
    rcases hprime.dvd_or_dvd hL with h123 | h4'
    · rcases hprime.dvd_or_dvd h123 with h12 | h3'
      · rcases hprime.dvd_or_dvd h12 with h1' | h2'
        · exact h1 h1'
        · exact h2 h2'
      · exact h3 h3'
    · exact h4 h4'
  rcases hprime.dvd_or_dvd hdvd with hcP | hL
  · rcases hprime.dvd_or_dvd hcP with hc' | hP'
    · exact hnot_c hc'
    · exact hnot_Pnum hP'
  · exact hnot_Lden hL

end Mo372678C2

theorem OMA.solution : type_of% @OMA.S_mo_372678_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Mo372678C2.part1
  · intro m n hm hn
    exact ⟨Mo372678C2.part2_sum2 m n hm hn, Mo372678C2.part2_sumXY m n hm hn⟩
  · exact Mo372678C2.part3
  · exact Mo372678C2.part4_formula
  · exact Mo372678C2.part4_no_product
