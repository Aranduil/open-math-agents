import FormalConjectures.Paper.CatchUpConjecture

/-! # Catch-Up: lower-band reduction and a sparse-board exclusion

This file leaves two uniform lower-band obligations. It does not prove the conjecture.
The high-deficit chain uses a tail count above b+s, a quadratic weight on lost low counters
and a separate exceptional set H. The constants work without a parity restriction.

The rules and original conjecture are due to Isaksen, Ismail, Brams and Nealen.
The evaluator lemmas through exact_sum_gt come from merged R1.H2.R1 (itself crediting
@louis-co, PR 117541). The adaptive exchange and cardinal sum helper are adapted from
pending PR 385037, which also credits the exchange of PR 296510. The opening reversal
is credited to @robiuhos in the saved notes. The tail estimates refine @TheWaler's
Dec 29 15:00 UTC note (47/97). The argument below is self-contained from the original
evaluator import and derives a different cutoff, 100/207, with explicit additive slack. -/
namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5
open CatchUp

set_option maxHeartbeats 2400000 in
lemma valueAux_add_right (S : Finset ℕ) :
    ∀ (s_me s_opp k : ℕ) (isFirst : Bool),
      valueAux S (s_me + k) (s_opp + k) isFirst = valueAux S s_me s_opp isFirst := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro s_me s_opp k isFirst
    rw [valueAux, valueAux]
    by_cases hE : S = ∅
    · simp [hE]
    · simp only [hE, ↓reduceIte]
      have hsum : (s_me + k + S.sum (fun x => x) < s_opp + k) ↔
          (s_me + S.sum (fun x => x) < s_opp) := by omega
      by_cases hlt : s_me + S.sum (fun x => x) < s_opp
      · have hlt' : s_me + k + S.sum (fun x => x) < s_opp + k := hsum.mpr hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (s_me + k + S.sum (fun x => x) < s_opp + k) := by omega
        simp only [hlt, hlt', ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro x _
        have hlt_card : S.erase x.1 ⊂ S := Finset.erase_ssubset x.2
        cases isFirst with
        | true =>
          simp only [↓reduceIte]
          have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
          rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hge : (s_me + k + x.1 ≥ s_opp + k) ↔ (s_me + x.1 ≥ s_opp) := by omega
          by_cases hc : s_me + x.1 ≥ s_opp
          · have hc' : s_me + k + x.1 ≥ s_opp + k := hge.mpr hc
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
          · have hc' : ¬ (s_me + k + x.1 ≥ s_opp + k) := by omega
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card (s_me + x.1) s_opp k false]

set_option maxHeartbeats 2400000 in
lemma valueAux_shift_sub (S : Finset ℕ) (s_me s_opp : ℕ) (h : s_me ≤ s_opp)
    (isFirst : Bool) :
    valueAux S s_me s_opp isFirst = valueAux S 0 (s_opp - s_me) isFirst := by
  have h1 : s_me = 0 + s_me := by omega
  have h2 : s_opp = (s_opp - s_me) + s_me := by omega
  conv_lhs => rw [h1, h2]
  exact valueAux_add_right S 0 (s_opp - s_me) s_me isFirst

set_option maxHeartbeats 2400000 in
lemma foldl_eq_win_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .win ↔ a = .win ∨ b = .win) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .win ↔ (acc = .win ∨ .win ∈ os) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, ih, hf]
    tauto

set_option maxHeartbeats 2400000 in
lemma best_eq_win_iff (os : List Outcome) :
    Outcome.best os = .win ↔ .win ∈ os := by
  unfold Outcome.best
  rw [foldl_eq_win_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

set_option maxHeartbeats 2400000 in
lemma foldl_eq_loss_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .loss ↔ a = .loss ∧ b = .loss) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .loss ↔ (acc = .loss ∧ ∀ o ∈ os, o = .loss) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, hf]
    tauto

set_option maxHeartbeats 2400000 in
lemma best_eq_loss_iff (os : List Outcome) :
    Outcome.best os = .loss ↔ ∀ o ∈ os, o = .loss := by
  unfold Outcome.best
  rw [foldl_eq_loss_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

set_option maxHeartbeats 2400000 in
lemma neg_eq_loss_iff {o : Outcome} : o.neg = .loss ↔ o = .win := by
  cases o <;> simp [Outcome.neg]

set_option maxHeartbeats 2400000 in
lemma neg_eq_win_iff {o : Outcome} : o.neg = .win ↔ o = .loss := by
  cases o <;> simp [Outcome.neg]

/- ### Move primitives (state value `valueAux S 0 d false`) -/

set_option maxHeartbeats 2400000 in
lemma sum_id_eq (S : Finset ℕ) : S.sum (fun x => x) = S.sum id := rfl

set_option maxHeartbeats 2400000 in
lemma loss_underpick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hlt : x < d) :
    valueAux (S.erase x) 0 (d - x) false = .loss := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  simp only [hne, ↓reduceIte] at hL
  by_cases hsum : 0 + S.sum (fun y => y) < d
  · rw [valueAux]
    by_cases hE : S.erase x = ∅
    · simp only [hE, ↓reduceIte]
      have hgt : d - x > 0 := by omega
      simp [hgt]
    · simp only [hE, ↓reduceIte]
      have hsum' : 0 + (S.erase x).sum (fun y => y) < d - x := by
        have hadd := Finset.add_sum_erase S (fun y => y) hx
        omega
      simp only [hsum', ↓reduceIte]
  · simp only [hsum, ↓reduceIte] at hL
    rw [best_eq_loss_iff] at hL
    have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
    have hout := hL _ (List.mem_map_of_mem hmem)
    simp only [Bool.false_eq_true, ↓reduceIte] at hout
    have hnotge : ¬ (0 + x ≥ d) := by omega
    simp only [hnotge, ↓reduceIte] at hout
    rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
    simpa using hout

set_option maxHeartbeats 2400000 in
lemma loss_underpick_set {S U : Finset ℕ} {d : ℕ}
    (hL : valueAux S 0 d false = .loss) (hsub : U ⊆ S) (hlt : U.sum id < d) :
    valueAux (S \ U) 0 (d - U.sum id) false = .loss := by
  induction U using Finset.induction_on generalizing S d with
  | empty =>
    simpa using hL
  | @insert x U' hxU' ih =>
    have hxS : x ∈ S := hsub (Finset.mem_insert_self x U')
    have hsum_ins : (insert x U').sum id = x + U'.sum id := Finset.sum_insert hxU'
    have hxlt : x < d := by omega
    have hL1 : valueAux (S.erase x) 0 (d - x) false = .loss := loss_underpick hL hxS hxlt
    have hsub' : U' ⊆ S.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun h => hxU' (h ▸ hy), hsub (Finset.mem_insert_of_mem hy)⟩
    have hlt' : U'.sum id < d - x := by omega
    have hL2 := ih hL1 hsub' hlt'
    have hset : (S.erase x) \ U' = S \ insert x U' := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto
    have hdiff : d - x - U'.sum id = d - (insert x U').sum id := by omega
    rw [hset, hdiff] at hL2
    exact hL2

set_option maxHeartbeats 2400000 in
lemma loss_catch_pick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hge : d ≤ x) :
    valueAux (S.erase x) 0 (x - d) false = .win := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt] at hL
  rw [best_eq_loss_iff] at hL
  have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
  have hout := hL _ (List.mem_map_of_mem hmem)
  simp only [Bool.false_eq_true, ↓reduceIte] at hout
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_loss_iff] at hout
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
  simpa using hout

set_option maxHeartbeats 2400000 in
lemma win_of_catch_pick_loss {S : Finset ℕ} {d x : ℕ}
    (hx : x ∈ S) (hge : d ≤ x) (hL : valueAux (S.erase x) 0 (x - d) false = .loss) :
    valueAux S 0 d false = .win := by
  rw [valueAux]
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt]
  rw [best_eq_win_iff]
  apply List.mem_map.mpr
  refine ⟨⟨x, hx⟩, by simp, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_win_iff]
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false]
  simpa using hL

set_option maxHeartbeats 2400000 in
lemma loss_completed_turn {S A : Finset ℕ} {d z : ℕ}
    (hL : valueAux S 0 d false = .loss) (hsub : A ⊆ S) (hz : z ∈ A)
    (hge : d ≤ A.sum id) (hlt : (A.erase z).sum id < d) :
    valueAux (S \ A) 0 (A.sum id - d) false = .win := by
  have hPsub : A.erase z ⊆ S := Finset.Subset.trans (Finset.erase_subset z A) hsub
  have hL1 : valueAux (S \ A.erase z) 0 (d - (A.erase z).sum id) false = .loss :=
    loss_underpick_set hL hPsub hlt
  have hzmem : z ∈ S \ A.erase z :=
    Finset.mem_sdiff.mpr ⟨hsub hz, Finset.notMem_erase z A⟩
  have hsumA : z + (A.erase z).sum id = A.sum id := Finset.add_sum_erase A id hz
  have hzge : d - (A.erase z).sum id ≤ z := by omega
  have hW := loss_catch_pick hL1 hzmem hzge
  have hset : (S \ A.erase z).erase z = S \ A := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    by_cases hyz : y = z
    · subst hyz; simp [hz]
    · simp [hyz]
  have hdiff : z - (d - (A.erase z).sum id) = A.sum id - d := by omega
  rw [hset, hdiff] at hW
  exact hW

set_option maxHeartbeats 2400000 in
lemma exists_winning_turn_of_win (S : Finset ℕ) :
    ∀ {d : ℕ}, 0 < d → valueAux S 0 d false = .win →
      ∃ Y ⊆ S, ∃ z ∈ Y, d ≤ Y.sum id ∧ (Y.erase z).sum id < d ∧
        valueAux (S \ Y) 0 (Y.sum id - d) false = .loss := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro d hd hW
    rw [valueAux] at hW
    by_cases hE : S = ∅
    · simp only [hE, ↓reduceIte] at hW
      have hgt : d > 0 := hd
      simp [hgt] at hW
    · simp only [hE, ↓reduceIte] at hW
      by_cases hsum : 0 + S.sum (fun y => y) < d
      · simp only [hsum, ↓reduceIte] at hW
        exact Outcome.noConfusion hW
      · simp only [hsum, ↓reduceIte] at hW
        rw [best_eq_win_iff] at hW
        rcases List.mem_map.mp hW with ⟨⟨x, hx⟩, _, hout⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hout
        by_cases hge : 0 + x ≥ d
        · simp only [hge, ↓reduceIte, neg_eq_win_iff] at hout
          rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
          refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, x, Finset.mem_singleton_self x,
            by simpa using hge, by simp [hd], ?_⟩
          have hset : S \ {x} = S.erase x := Finset.sdiff_singleton_eq_erase x S
          rw [hset]
          simpa using hout
        · simp only [hge, ↓reduceIte] at hout
          rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
          have hlt : x < d := by omega
          have hW' : valueAux (S.erase x) 0 (d - x) false = .win := by simpa using hout
          rcases ih (S.erase x) (Finset.erase_ssubset hx) (by omega) hW' with
            ⟨Y', hY'sub, z, hzY', hY'ge, hY'lt, hY'L⟩
          have hxY' : x ∉ Y' := fun h => (Finset.mem_erase.mp (hY'sub h)).1 rfl
          have hxz : x ≠ z := fun h => hxY' (h ▸ hzY')
          refine ⟨insert x Y', Finset.insert_subset hx (Finset.Subset.trans hY'sub (Finset.erase_subset x S)),
            z, Finset.mem_insert_of_mem hzY', ?_, ?_, ?_⟩
          · have hsum_ins : (insert x Y').sum id = x + Y'.sum id := Finset.sum_insert hxY'
            omega
          · have herase : (insert x Y').erase z = insert x (Y'.erase z) :=
              Finset.erase_insert_of_ne hxz
            have hsum_er : ((insert x Y').erase z).sum id = x + (Y'.erase z).sum id := by
              rw [herase, Finset.sum_insert (fun h => hxY' (Finset.mem_of_mem_erase h))]; rfl
            omega
          · have hset : S \ insert x Y' = (S.erase x) \ Y' := by
              ext y
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              tauto
            have hsum_ins : (insert x Y').sum id = x + Y'.sum id := Finset.sum_insert hxY'
            have hdiff : (insert x Y').sum id - d = Y'.sum id - (d - x) := by omega
            rw [hset, hdiff]
            exact hY'L

set_option maxHeartbeats 2400000 in
lemma exists_winning_opening_of_zero_win {S : Finset ℕ} (hW : valueAux S 0 0 false = .win) :
    ∃ w ∈ S, valueAux (S.erase w) 0 w false = .loss := by
  rw [valueAux] at hW
  by_cases hE : S = ∅
  · simp [hE] at hW
  · simp only [hE, ↓reduceIte] at hW
    have hnotlt : ¬ (0 + S.sum (fun y => y) < 0) := by omega
    simp only [hnotlt, ↓reduceIte] at hW
    rw [best_eq_win_iff] at hW
    rcases List.mem_map.mp hW with ⟨⟨w, hw⟩, _, hout⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ge_iff_le, Nat.zero_le,
      neg_eq_win_iff] at hout
    exact ⟨w, hw, hout⟩

set_option maxHeartbeats 2400000 in
lemma exact_sum_gt {S : Finset ℕ} {b w : ℕ}
    (hb : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hw : w ∈ S.erase b) (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss) :
    b < w := by
  by_contra hle
  have hne : w ≠ b := (Finset.mem_erase.mp hw).1
  have hwlt : w < b := by omega
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hL1 : valueAux (S.erase w) 0 (b - w) false = .loss := loss_underpick hLb hwS hwlt
  have hb' : b ∈ S.erase w := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  have hW : valueAux ((S.erase w).erase b) 0 (b - (b - w)) false = .win :=
    loss_catch_pick hL1 hb' (by omega)
  have hcomm : (S.erase w).erase b = (S.erase b).erase w := Finset.erase_right_comm
  have hdiff : b - (b - w) = w := by omega
  rw [hcomm, hdiff] at hW
  rw [hLw] at hW
  exact Outcome.noConfusion hW

set_option maxHeartbeats 2400000 in
lemma card_mul_pred_le_two_sum_aux :
    ∀ n (B : Finset ℕ), B.card = n → B.card * (B.card - 1) ≤ 2 * B.sum id := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hn
    by_cases hne : B.Nonempty
    · set m : ℕ := B.max' hne
      have hm : m ∈ B := Finset.max'_mem B hne
      set B' : Finset ℕ := B.erase m
      have hcard' : B'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hm, hn]
      have hB'_sub : B' ⊆ Finset.range m := by
        intro x hx
        have hne_x : x ≠ m := (Finset.mem_erase.mp hx).1
        have hle_x : x ≤ m := Finset.le_max' B x (Finset.mem_of_mem_erase hx)
        exact Finset.mem_range.mpr (lt_of_le_of_ne hle_x hne_x)
      have hcard_le_m : B'.card ≤ m := by
        have h1 := Finset.card_le_card hB'_sub
        rw [Finset.card_range] at h1
        exact h1
      have hpos : 0 < n := by rw [← hn]; exact Finset.card_pos.mpr hne
      have hih := ih (n - 1) (by omega) B' hcard'
      have hsum : m + B'.sum id = B.sum id := Finset.add_sum_erase B id hm
      rw [hcard'] at hih hcard_le_m
      rw [hn]
      cases n with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel] at hih hcard_le_m ⊢
        cases k with
        | zero => simp
        | succ j =>
          simp only [Nat.add_sub_cancel] at hih ⊢
          nlinarith only [hih, hcard_le_m, hsum]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp

set_option maxHeartbeats 2400000 in
lemma adaptive_gap {S : Finset ℕ} {b w : ℕ}
    (hb : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hw : w ∈ S.erase b) (hbw : b < w)
    (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss)
    (hcb : w - b < b)
    (pairs : ∀ P : Finset ℕ, P.sum id < w - b →
      ∃ A ⊆ ((S.erase b).erase w) \ P, A.sum id = b ∧ ∃ a0 ∈ A, w - b < a0) :
    ∃ z ∈ (S.erase b).erase w, b < z ∧ z < w ∧
      ∃ U ⊆ ((S.erase b).erase w).erase z, U.sum id = w - z ∧ U.sum id < w - b := by
  set C : Finset ℕ := (S.erase b).erase w
  set c : ℕ := w - b
  have hc_pos : 0 < c := by omega
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hne_wb : w ≠ b := (Finset.mem_erase.mp hw).1
  have hbC : b ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hSw : S.erase w = insert b C := by
    ext x
    simp only [C, Finset.mem_erase, Finset.mem_insert]
    by_cases hxb : x = b
    · subst hxb; simp [hne_wb.symm, hb]
    · simp [hxb]
  have hWc : valueAux (insert b C) 0 c false = .win := by
    have h1 := loss_catch_pick hLb hwS (by omega)
    rw [hSw] at h1
    exact h1
  rcases exists_winning_turn_of_win (insert b C) hc_pos hWc with
    ⟨Y, hYsub, z, hzY, hYge, hYlt, hYL⟩
  by_cases hbY : b ∈ Y
  · have hbz : b = z := by
      by_contra hne
      have hb_er : b ∈ Y.erase z := Finset.mem_erase.mpr ⟨hne, hbY⟩
      have hble : b ≤ (Y.erase z).sum id :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hb_er
      omega
    subst hbz
    set P : Finset ℕ := Y.erase b
    have hPsub : P ⊆ C := by
      intro x hx
      exact (Finset.mem_insert.mp (hYsub (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.mem_erase.mp hx).1
    have hSdiff : insert b C \ Y = C \ P := by
      ext x
      simp only [P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hxb : x = b
      · subst hxb; simp [hbY, hbC]
      · simp [hxb]
    have hYsum : Y.sum id = b + P.sum id := (Finset.add_sum_erase Y id hbY).symm
    have hLe : valueAux (C \ P) 0 (b + P.sum id - c) false = .loss := by
      rw [hSdiff, hYsum] at hYL
      exact hYL
    have hL2 : valueAux (C \ P) 0 (w - P.sum id) false = .loss :=
      loss_underpick_set hLw hPsub (by omega)
    obtain ⟨A, hAsubCP, hAsum, a0, ha0, ha0_gt⟩ := pairs P hYlt
    have hA_er_lt : (A.erase a0).sum id < b + P.sum id - c := by
      have hadd : a0 + (A.erase a0).sum id = A.sum id := Finset.add_sum_erase A id ha0
      omega
    have hW_cross : valueAux ((C \ P) \ A) 0 (A.sum id - (b + P.sum id - c)) false = .win :=
      loss_completed_turn hLe hAsubCP ha0 (by omega) hA_er_lt
    have hL_cross : valueAux ((C \ P) \ A) 0 ((w - P.sum id) - A.sum id) false = .loss :=
      loss_underpick_set hL2 hAsubCP (by omega)
    have heq_def : A.sum id - (b + P.sum id - c) = (w - P.sum id) - A.sum id := by omega
    rw [heq_def, hL_cross] at hW_cross
    exact Outcome.noConfusion hW_cross
  · have hYsubC : Y ⊆ C := by
      intro x hx
      exact (Finset.mem_insert.mp (hYsub hx)).resolve_left (fun h => hbY (h ▸ hx))
    have hSdiff : insert b C \ Y = insert b (C \ Y) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxb : x = b
      · subst hxb; simp [hbY]
      · simp [hxb]
    rw [hSdiff] at hYL
    by_cases hltw : Y.sum id < w
    · have hL1 : valueAux (C \ Y) 0 (w - Y.sum id) false = .loss :=
        loss_underpick_set hLw hYsubC hltw
      have hb_not_CY : b ∉ C \ Y := fun h => hbC (Finset.mem_sdiff.mp h).1
      have hW1 : valueAux (insert b (C \ Y)) 0 (Y.sum id - c) false = .win := by
        apply win_of_catch_pick_loss
          (Finset.mem_insert_self b (C \ Y)) (by omega)
        rw [Finset.erase_insert hb_not_CY]
        have hdiff : b - (Y.sum id - c) = w - Y.sum id := by omega
        rw [hdiff]
        exact hL1
      rw [hYL] at hW1
      exact Outcome.noConfusion hW1
    · by_cases hgtw : w < Y.sum id
      · have hW1 : valueAux (C \ Y) 0 (Y.sum id - w) false = .win :=
          loss_completed_turn hLw hYsubC hzY (by omega) (by omega)
        have hb_not_CY : b ∉ C \ Y := fun h => hbC (Finset.mem_sdiff.mp h).1
        have hL1 : valueAux ((insert b (C \ Y)).erase b) 0 ((Y.sum id - c) - b) false = .loss :=
          loss_underpick hYL
            (Finset.mem_insert_self b (C \ Y)) (by omega)
        rw [Finset.erase_insert hb_not_CY] at hL1
        have hdiff : (Y.sum id - c) - b = Y.sum id - w := by omega
        rw [hdiff, hW1] at hL1
        exact Outcome.noConfusion hL1
      · have hYeqw : Y.sum id = w := by omega
        have hadd : z + (Y.erase z).sum id = Y.sum id := Finset.add_sum_erase Y id hzY
        have hzC : z ∈ C := hYsubC hzY
        have hUsub : Y.erase z ⊆ C.erase z := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hYsubC (Finset.mem_of_mem_erase hx)⟩
        have hUpos : 0 < (Y.erase z).sum id := by
          by_contra h0
          have hz_eq : z = w := by omega
          exact (Finset.mem_erase.mp hzC).1 hz_eq
        exact ⟨z, hzC, by omega, by omega, Y.erase z, hUsub, by omega, by omega⟩



end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5
open CatchUp Finset


set_option maxHeartbeats 1000000 in
lemma low_count (D : Finset ℕ) (t : ℕ) (hp : ∀ x ∈ D, 0 < x)
    (hm : 25 * D.sum id ≤ 27*t*(t+1)) :
    100 * D.card < 147*t + 25 := by
  have ht : D.card * (D.card + 1) ≤ 2 * D.sum id := by
    let B := D.image (fun x => x-1)
    have hinj : Set.InjOn (fun x : ℕ => x-1) (D : Set ℕ) := by
      intro i hi j hj he
      have h1 := hp i hi
      have h2 := hp j hj
      dsimp at he
      omega
    have hbc : B.card = D.card := card_image_of_injOn hinj
    have hsum : B.sum id + D.card = D.sum id := by
      unfold B
      rw [sum_image (fun _ hi _ hj he => hinj hi hj he),
          ← show (D.sum (fun _ => 1)) = D.card by simp, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      simp only [id]
      have := hp i hi
      omega
    have ht' := card_mul_pred_le_two_sum_aux B.card B rfl
    rw [hbc, Nat.mul_sub, Nat.mul_one] at ht'
    rw [Nat.mul_add, Nat.mul_one]
    omega
  by_contra! h
  have hbig := Nat.mul_le_mul h (show 147*t+125 ≤ 100*D.card+100 by omega)
  nlinarith only [hbig, ht, hm]

set_option maxHeartbeats 1000000 in
lemma tail_next {S U : Finset ℕ} {N b w z h t : ℕ}
    (hz : b < z) (hcost : 25*(w-z) ≤ 54*(t+1))
    (hU : ∀ x ∈ U, x < z)
    (htail : ∀ s : ℕ, ((Icc ((b+s)+1) N \ S)).card ≤ h + (54*(t+1)-25*s)/79) :
    ∀ s : ℕ, ((Icc ((z+s)+1) N \ (((S.erase b).erase w) \ U))).card ≤
      h + (54*(t+2)-25*s)/79 := by
  intro s
  by_cases hw : z+s < w
  · have sub : (Icc ((z+s)+1) N \ (((S.erase b).erase w) \ U)) ⊆
        insert w ((Icc ((b+(s+1))+1) N \ S)) := by
      intro i hi
      simp only [mem_sdiff, mem_Icc, mem_erase, mem_insert] at hi ⊢
      have hl : i ∉ U := fun hn => by have := hU i hn; omega
      by_cases he : i = w
      · exact .inl he
      exact .inr ⟨⟨by omega, hi.1.2⟩, fun h => hi.2 ⟨⟨he, by omega, h⟩,hl⟩⟩
    have hc := (card_le_card sub).trans (card_insert_le _ _)
    have := htail (s+1)
    omega
  · have sub : (Icc ((z+s)+1) N \ (((S.erase b).erase w) \ U)) ⊆ (Icc ((b+s)+1) N \ S) := by
      intro i hi
      simp only [mem_sdiff, mem_Icc, mem_erase] at hi ⊢
      have hl : i ∉ U := fun hn => by have := hU i hn; omega
      exact ⟨⟨by omega, hi.1.2⟩,fun h => hi.2 ⟨⟨by omega,by omega,h⟩, hl⟩⟩
    have := (card_le_card sub).trans (htail s)
    omega

set_option maxHeartbeats 1000000 in
lemma progress {S : Finset ℕ} {N a b A h t : ℕ}
    (hbase : A + h + 3 ≤ a) (hb : a ≤ b) (hN : b ≤ N)
    (hused : (S ∩ Icc a N).card + 2*t + h + 3 ≤ N - A + 1)
    (htail : ∀ s : ℕ, ((Icc ((b+s)+1) N \ S)).card ≤ h + (54*(t+1)-25*s)/79) :
    21*t ≤ 16*(b-A) := by
  have sub : Icc (b+1) N ⊆ (S ∩ Icc a N) ∪ (Icc ((b+0)+1) N \ S) := by
    intro i hi
    have hs := mem_Icc.mp hi
    by_cases he : i ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨he, mem_Icc.mpr ⟨by omega, hs.2⟩⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi, he⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at hc
  have := htail 0
  omega

set_option maxHeartbeats 1000000 in
lemma used_next {S U : Finset ℕ} {N a b w : ℕ}
    (ha : a ≤ b) (hb : b ∈ S) (hw : w ∈ S.erase b) (hbw : b < w) (hwN : w ≤ N) :
    ((((S.erase b).erase w) \ U) ∩ Icc a N).card + 2 ≤ (S ∩ Icc a N).card := by
  have hb1 : b ∈ S ∩ Icc a N := mem_inter.mpr ⟨hb,mem_Icc.mpr ⟨ha,by omega⟩⟩
  have hw1 : w ∈ (S ∩ Icc a N).erase b := mem_erase.mpr ⟨(mem_erase.mp hw).1,
    mem_inter.mpr ⟨mem_of_mem_erase hw, mem_Icc.mpr ⟨by omega,hwN⟩⟩⟩
  have sub : (((S.erase b).erase w) \ U) ∩ Icc a N ⊆ ((S ∩ Icc a N).erase b).erase w := by
    intro i hi
    simp only [mem_inter, mem_sdiff, mem_erase] at hi ⊢
    exact ⟨hi.1.1.1, hi.1.1.2.1, hi.1.1.2.2, hi.2⟩
  have := card_le_card sub
  rw [card_erase_of_mem hw1, card_erase_of_mem hb1] at this
  have hpos := card_pos.mpr (show ((S ∩ Icc a N).erase b).Nonempty from ⟨w,hw1⟩)
  rw [card_erase_of_mem hb1] at hpos
  omega
end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5
open CatchUp Finset

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
lemma avoid3 (H : Finset ℕ) (f g j : ℕ → ℕ)
    (hf : ∀ i ≤ 3*H.card, ∀ k ≤ 3*H.card, f i = f k → i = k)
    (hg : ∀ i ≤ 3*H.card, ∀ k ≤ 3*H.card, g i = g k → i = k)
    (hj : ∀ i ≤ 3*H.card, ∀ k ≤ 3*H.card, j i = j k → i = k) :
    ∃ i ≤ 3*H.card, f i ∉ H ∧ g i ∉ H ∧ j i ∉ H := by
  let I := range (3*H.card+1)
  have bd (F : ℕ → ℕ) (hF : ∀ i ≤ 3*H.card, ∀ k ≤ 3*H.card, F i = F k → i = k) :
      (I.filter (fun x => F x ∈ H)).card ≤ H.card := by
    apply card_le_card_of_injOn F
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i hi k hk he
      have h1 := mem_range.mp (mem_filter.mp hi).1
      have h2 := mem_range.mp (mem_filter.mp hk).1
      exact hF i (by omega) k (by omega) he
  by_contra! hn
  have sub : I ⊆ ((I.filter (fun x => f x ∈ H)) ∪ (I.filter (fun x => g x ∈ H))) ∪
      (I.filter (fun x => j x ∈ H)) := by
    intro i hi
    have h := hn i (by have := mem_range.mp hi; omega)
    simp only [mem_union, mem_filter, hi, true_and]
    by_cases h1 : f i ∈ H
    · exact .inl (.inl h1)
    by_cases h2 : g i ∈ H
    · exact .inl (.inr h2)
    exact .inr (h h1 h2)
  have hu := (card_le_card sub).trans (card_union_le _ _)
  have hv := card_union_le (I.filter (fun x => f x ∈ H)) (I.filter (fun x => g x ∈ H))
  have hi : I.card = 3*H.card+1 := card_range _
  have h1 := bd f hf
  have h2 := bd g hg
  have h3 := bd j hj
  omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
lemma alternate {A N b t a c : ℕ} {C H : Finset ℕ}
    (hbase : 100 * N + 10000*(H.card+1) ≤ 207 * A)
    (ha : A ≤ a) (hab : a ≤ b) (hN : b ≤ N)
    (ht : 21 * t ≤ 16 * (b - A))
    (hcap : 25*c ≤ 54*(t+1)) (hr : c + b ≤ N)
    (hC : ∀ x : ℕ, 0 < x → x < a → x ∉ H →
      (25*x > 54*(t+1) ∨ 1000*x > 666*A - 20000*(H.card+1)) → x ∈ C) :
    ∀ P : Finset ℕ, P.sum id < c →
      ∃ B ⊆ C \ P, B.sum id = b ∧ ∃ y ∈ B, c < y := by
  intro P hp
  have ht' : 21*t +16*A ≤16*b := by omega
  have hA : 1000*(H.card+1) ≤ 11*A := by linarith only [hbase,ha,hab,hN]
  have hM : 1000*c + 20000*(H.card+1) ≤ 666*A := by linarith only [hbase,ht',hcap,hr]
  have hm : 100*c + 1000*(H.card+1) ≤ 50*b := by linarith only [hbase,ht',hcap,hr]
  have hsize : 100*N ≤ 207*A := by omega
  clear hbase ht hr
  have mem (x : ℕ) (hx : x ∉ H) (hx1 : 0 < x) (hx2 : x < a)
      (hx3 : 25*x > 54*(t+1) ∨ 1000*x > 666*A - 20000*(H.card+1)) (hc : c < x) :
      x ∈ C \ P := by
    refine mem_sdiff.mpr ⟨hC x hx1 hx2 hx hx3, ?_⟩
    intro hn
    have : x ≤ P.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hn
    omega
  have htw : 100 * (54*(t+1)) + 8000*H.card+3800 ≤ 1250*b ∨ 1000*b ≥ 1400*A := by
    by_cases h : 1000*b ≥ 1400*A
    · exact Or.inr h
    exact Or.inl (by linarith only [h,ht',hA, Nat.zero_le H.card])
  by_cases hsmall : b + 10*(H.card+1) ≤ 2*A
  · let f := fun i : ℕ => b/2-1-i
    let g := fun i : ℕ => b-f i
    obtain ⟨i, hi, hf, hg, _⟩ := avoid3 H f g g
      (by unfold f; intros; omega) (by unfold g f; intros; omega) (by unfold g f; intros; omega)
    have hu := mem (f i) hf (by unfold f; omega) (by unfold f; omega)
      (by unfold f; omega) (by unfold f; omega)
    have hv := mem (g i) hg (by unfold g f; omega) (by unfold g f; omega)
      (by unfold g f; omega) (by unfold g f; omega)
    refine ⟨{f i,g i}, by simp only [insert_subset_iff, singleton_subset_iff, hu, hv, and_self], ?_, f i, by simp, by unfold f; omega⟩
    rw [sum_pair (by unfold g f; omega : f i ≠ g i)]
    simp only [id, g, f]
    omega
  · let f := fun i : ℕ => b/3 - 11*(H.card+1) + i
    let g := fun i : ℕ => b/3 + i
    let j := fun i : ℕ => b - f i - g i
    obtain ⟨i, hi, hf, hg, hj⟩ := avoid3 H f g j
      (by unfold f; intros; omega) (by unfold g; intros; omega) (by unfold j f g; intros; omega)
    have hu := mem (f i) hf (by unfold f; omega) (by unfold f; omega)
      (by unfold f; omega) (by unfold f; omega)
    have hv := mem (g i) hg (by unfold g; omega) (by unfold g; omega)
      (by unfold g; omega) (by unfold g; omega)
    have hw := mem (j i) hj (by unfold j f g; omega) (by unfold j f g; omega)
      (by unfold j f g; omega) (by unfold j f g; omega)
    refine ⟨{f i,g i,j i}, by simp only [insert_subset_iff, singleton_subset_iff, hu, hv, hw, and_self], ?_, f i, by simp, by unfold f; omega⟩
    have hne : f i ∉ ({g i,j i} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]
      unfold j g f
      omega
    rw [sum_insert hne, sum_pair (by unfold j g f; omega : g i ≠ j i)]
    simp only [id, j, g, f]
    omega
end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5
open CatchUp Finset

set_option maxHeartbeats 1200000 in
lemma single {A N a b w t : ℕ} {C S D H : Finset ℕ}
    (hbase : 100 * N + 10000*(H.card+1) ≤ 207 * A)
    (ha : A ≤ a) (hab : a ≤ b) (hN : w ≤ N)
    (ht : 21*t ≤ 16*(b-A)) (hh : 400*H.card ≤ t)
    (hlow : ∀ x, 0 < x → x < a → x ∉ D → x ∉ H → x ∈ C)
    (hD : 100*D.card < 147*t+25)
    (htail : ∀ s : ℕ, ((Icc ((b+s)+1) N \ S)).card ≤ H.card + (54*(t+1) - 25*s)/79)
    (hC : C = (S.erase b).erase w)
    (hc : 54*(t+1)/25 < w-b) :
    ∃ z ∈ C, b < z ∧ z < w ∧ ∃ U ⊆ C.erase z, U.sum id = w-z ∧
      25*U.sum id ≤ 54*(t+1) := by
  let L := 54*(t+1)/25
  let J := Icc 1 L \ (D ∪ H)
  have hl : L < a := by omega
  have hi : (Icc 1 L).card ≤ J.card + (D.card + H.card) := by
    have sub : Icc 1 L ⊆ J ∪ (D ∪ H) := by
      intro i hi
      by_cases hx : i ∈ D ∪ H
      · exact mem_union_right _ hx
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hx⟩)
    exact ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add (le_refl _) (card_union_le _ _))
  rw [Nat.card_Icc] at hi
  have hr : ∃ u ∈ J, w-u ∈ S := by
    by_contra! hn
    have hj : J.card ≤ ((Icc ((b+0)+1) N \ S)).card := by
      apply card_le_card_of_injOn (fun u => w-u)
      · intro i hij
        have hk := mem_Icc.mp (mem_sdiff.mp hij).1
        change w-i ∈ (Icc ((b+0)+1) N \ S)
        exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hn i hij⟩
      · intro i hi j hj he
        have hk := mem_Icc.mp (mem_sdiff.mp hi).1
        have hv := mem_Icc.mp (mem_sdiff.mp hj).1
        dsimp only at he
        omega
    have := htail 0
    omega
  obtain ⟨u,hu,hs⟩ := hr
  have hx := mem_Icc.mp (mem_sdiff.mp hu).1
  have hy := show u ∉ D ∧ u ∉ H by simpa only [mem_union,not_or] using (mem_sdiff.mp hu).2
  have huC := hlow u hx.1 (by omega) hy.1 hy.2
  have hz : w-u ∈ C := by rw [hC]; simp [hs, show w-u ≠ w by omega, show w-u ≠ b by omega]
  refine ⟨w-u,hz,by omega,by omega,{u},by simp [huC, show u ≠ w-u by omega],?_,?_⟩
  · simp only [sum_singleton,id]; omega
  · simp only [sum_singleton,id]; omega
end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5
open CatchUp Finset

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- The reserve interval is free of the dynamic omissions: the low cost of a
step is bounded both by its age and by the distance to the right endpoint. -/
lemma chain (A a N : ℕ) (H : Finset ℕ)
    (hbase : 100*N + 10000*(H.card+1) ≤ 207*A) (ha : A + H.card + 3 ≤ a) :
    ∀ k : ℕ, ∀ (S D : Finset ℕ) (b t : ℕ), N - b = k →
      a ≤ b → b ∈ S → S ⊆ Icc 1 N → 400*H.card ≤ t →
      (S ∩ Icc a N).card + 2*t + H.card + 3 ≤ N-A+1 →
      (∀ s : ℕ, ((Icc ((b+s)+1) N \ S)).card ≤ H.card + (54*(t+1)-25*s)/79) →
      (∀ x, 0 < x → x < a → x ∉ D → x ∉ H → x ∈ S) →
      (∀ x ∈ D, 0 < x ∧ 25*x ≤ 54*(t+1) ∧ 1000*x+20000*(H.card+1) ≤ 666*A) →
      25*D.sum id ≤ 27*t*(t+1) →
      valueAux S 0 b false ≠ .loss := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S D b t hk hb hbS hS hh hused htail hlow hD hsum hL
    have hbN := (mem_Icc.mp (hS hbS)).2
    have ht := progress ha hb hbN hused htail
    have hW := loss_catch_pick hL hbS (le_refl b)
    rw [Nat.sub_self] at hW
    obtain ⟨w,hw,hLw⟩ := exists_winning_opening_of_zero_win hW
    have hbw := exact_sum_gt hbS hL hw hLw
    have hwN := (mem_Icc.mp (hS (mem_of_mem_erase hw))).2
    let C := (S.erase b).erase w
    have low : ∀ x, 0 < x → x < a → x ∉ D → x ∉ H → x ∈ C := by
      intro x hx hxa hd he
      exact mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,hlow x hx hxa hd he⟩⟩
    have step : ∃ z ∈ C, b < z ∧ z < w ∧ ∃ U ⊆ C.erase z, U.sum id = w-z ∧
        25*U.sum id ≤ 54*(t+1) := by
      by_cases hbig : 54*(t+1)/25 < w-b
      · exact single hbase (by omega) hb hwN ht hh low
          (low_count D t (fun x h => (hD x h).1) hsum) htail rfl hbig
      · have hp : ∀ x : ℕ, 0 < x → x < a → x ∉ H →
            (25*x > 54*(t+1) ∨ 1000*x > 666*A - 20000*(H.card+1)) → x ∈ C := by
          intro x hx ha' hxH hx'
          exact low x hx ha' (fun h => by have := hD x h; omega) hxH
        have hc : w-b < b := by omega
        have hpair := alternate (N:=N) (c:=w-b) hbase (by omega) hb hbN ht (by omega)
          (by omega) hp
        obtain ⟨z,hz,hbz,hzw,U,hU,hs,hu⟩ := adaptive_gap hbS hL hw hbw hLw hc hpair
        exact ⟨z,hz,hbz,hzw,U,hU,hs,by omega⟩
    obtain ⟨z,hz,hbz,hzw,U,hU,hs,hu⟩ := step
    have hU' : U ⊆ C := hU.trans (erase_subset _ _)
    have hLz : valueAux (C \ U) 0 z false = .loss := by
      have hl := loss_underpick_set hLw hU' (by omega)
      rwa [show w-U.sum id = z by omega] at hl
    have hcost : 1000 * U.sum id + 20000*(H.card+1) ≤ 666*A := by
      have ht' : 21*t +16*A ≤ 16*b := by omega
      have hr : U.sum id + b ≤ N := by omega
      linarith only [hbase,ht',hu,hr]
    have hxU : ∀ x ∈ U, 0 < x ∧ x < a ∧ 25*x ≤ 54*(t+1) ∧
        1000*x+20000*(H.card+1) ≤ 666*A := by
      intro x hx
      have hx0 := (mem_Icc.mp (hS (mem_of_mem_erase (mem_of_mem_erase (hU' hx))))).1
      have hle : x ≤ U.sum id := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hx
      omega
    have hsub : C \ U ⊆ Icc 1 N :=
      fun _ hx => hS (mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp hx).1))
    have hzU : z ∈ C \ U := mem_sdiff.mpr ⟨hz, fun h => (mem_erase.mp (hU h)).1 rfl⟩
    apply ih (N-z) (by omega) (C \ U) (D ∪ U) z (t+1) rfl (by omega) hzU hsub
      (by omega) _ _ _ _ _ hLz
    · have hc := used_next (U:=U) hb hbS hw hbw hwN
      unfold C
      omega
    · exact tail_next hbz (by omega) (fun x hx => by have := hxU x hx; omega) htail
    · intro x hx hx' hDU hH
      have hv : x ∉ D ∧ x ∉ U := by simpa only [mem_union,not_or] using hDU
      exact mem_sdiff.mpr ⟨low x hx hx' hv.1 hH,hv.2⟩
    · intro x hx
      rcases mem_union.mp hx with hd|hu'
      · have := hD x hd; omega
      · have := hxU x hu'; omega
    · have hle : (D ∪ U).sum id ≤ D.sum id + U.sum id := by
        have hi : (D ∪ U).sum id + (D ∩ U).sum id = D.sum id + U.sum id := Finset.sum_union_inter
        omega
      nlinarith only [hsum,hu,hle]
end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5
open CatchUp Finset

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 24000 in
/-- Seed theorem allowing arbitrary missing low counters, together with a tail
of initial high holes and a bounded set H of unstructured extra holes. -/
theorem seed {S D H : Finset ℕ} {A N a t : ℕ}
    (hbase : 100*N + 10000*(H.card+1) ≤ 207*A)
    (ha : A+2*t+H.card+3 ≤ a) (hb : a ∈ S) (hS : S ⊆ Icc 1 N)
    (ht : 400*H.card ≤ t)
    (htail : ∀ s : ℕ, ((Icc ((a+s)+1) N \ S)).card ≤ H.card + (54*(t+1)-25*s)/79)
    (hlow : ∀ x, 0 < x → x < a → x ∉ D → x ∉ H → x ∈ S)
    (hD : ∀ x ∈ D, 0 < x ∧ 25*x ≤ 54*(t+1) ∧ 1000*x+20000*(H.card+1) ≤ 666*A)
    (hsum : 25*D.sum id ≤ 27*t*(t+1)) :
    valueAux S 0 a false ≠ .loss := by
  have hc := card_le_card (show S ∩ Icc a N ⊆ Icc a N from inter_subset_right)
  rw [Nat.card_Icc] at hc
  have := (mem_Icc.mp (hS hb)).2
  exact chain A a N H hbase (by omega) (N-a) S D a t rfl le_rfl hb hS ht
    (by omega) htail hlow hD hsum

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 24000 in
/-- Arbitrary holes in the interval may be anywhere, including above the deficit. -/
theorem sparse_mem (N a : ℕ) (S : Finset ℕ)
    (hbound : 100*N + 180000*((Icc 1 N \ S).card+1) ≤ 207*a)
    (hb : a ∈ S) (hS : S ⊆ Icc 1 N) : valueAux S 0 a false ≠ .loss := by
  set H := Icc 1 N \ S
  let t := 400*H.card
  let A := a - (2*t + H.card + 3)
  have haN := (mem_Icc.mp (hS hb)).2
  have hb0 : A + (2*t+H.card+3) = a := Nat.sub_add_cancel (by unfold t; linarith only [hbound,haN,Nat.zero_le H.card])
  have hb1 : 100*N + 10000*(H.card+1) ≤ 207*A := by unfold t at hb0; linarith only [hb0,hbound,Nat.zero_le H.card]
  apply seed (H:=H) (A:=A) (D:=∅) (t:=t) hb1 (by omega) hb hS le_rfl
  · intro s
    have sub : (Icc ((a+s)+1) N \ S) ⊆ H := by
      intro x hx
      simp only [H, mem_sdiff, mem_Icc] at hx ⊢
      exact ⟨⟨by omega,hx.1.2⟩,hx.2⟩
    exact (card_le_card sub).trans (Nat.le_add_right _ _)
  · intro x hx hx' _ h
    by_contra he
    exact h (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hx,by omega⟩,he⟩)
  · simp
  · simp

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 24000 in
/-- The moving player trailing by x−1, on either one-behind defense board. -/
theorem reply {N k x : ℕ} (hk : k = 2 ∨ k = 3) (hkx : k ≤ x) (hx : x ≤ N)
    (hbound : 100*N+11656 ≤ 207*x) :
    valueAux ((Icc k N).erase x) 0 (x-1) false ≠ .loss := by
  let S := (Icc k N).erase x
  let A := x-8
  have hbig : 100 ≤ x := by omega
  have hb : x-1 ∈ S := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hs : S ⊆ Icc 1 N := by
    intro y hy
    have := mem_Icc.mp (mem_of_mem_erase hy)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  apply seed (H:=∅) (A:=A) (D:={1,2}) (t:=2) (by simp; omega) (by simp; omega) hb hs (by simp)
  · intro s
    have sub : (Icc ((x-1+s)+1) N \ S) ⊆ {x} := by
      intro y hy
      simp only [S, mem_sdiff,mem_Icc,mem_erase,mem_singleton] at hy ⊢
      omega
    by_cases h0 : s = 0
    · have h := card_le_card sub
      rw [card_singleton] at h
      subst s
      exact h.trans (by decide)
    · have he : (Icc ((x-1+s)+1) N \ S) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have := mem_singleton.mp (sub hy)
        have := mem_Icc.mp (mem_sdiff.mp hy).1
        omega
      simp [he]
  · intro y hy hy' hd _
    simp only [mem_insert,mem_singleton] at hd
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · intro y hy
    simp only [mem_insert,mem_singleton] at hy
    simp only [card_empty]
    omega
  · decide
end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5
open CatchUp Finset

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 24000 in
/-- The deficit need not itself be a remaining token. -/
theorem sparse (N d : ℕ) (S : Finset ℕ)
    (hbound : 100*N + 370000*((Icc 1 N \ S).card+1) ≤ 207*d)
    (hd : d ≤ N) (hS : S ⊆ Icc 1 N) : valueAux S 0 d false ≠ .loss := by
  let H := Icc 1 N \ S
  have hsize : 2*H.card+2 < d := by unfold H; linarith only [hbound,hd,Nat.zero_le (Icc 1 N \ S).card]
  have hr : ∃ x ∈ Icc 1 (H.card+1), x ∈ S ∧ d-x ∈ S := by
    by_contra! hn
    let F := fun i : ℕ => if i ∈ S then d-i else i
    have he : (Icc 1 (H.card+1)).card ≤ H.card := by
      apply card_le_card_of_injOn F
      · intro i hi
        have hs := mem_Icc.mp hi
        apply mem_sdiff.mpr
        constructor
        · apply mem_Icc.mpr
          unfold F
          split <;> omega
        · unfold F
          split
          · exact hn i hi ‹i ∈ S›
          · assumption
      · intro i hi j hj he
        have hi' := mem_Icc.mp hi
        have hj' := mem_Icc.mp hj
        unfold F at he
        split at he <;> split at he <;> omega
    rw [Nat.card_Icc] at he
    omega
  obtain ⟨x,hx,hxS,hx'⟩ := hr
  have hv := mem_Icc.mp hx
  have hlt : x < d := by omega
  have hx2 : d-x ∈ S.erase x := mem_erase.mpr ⟨by omega, hx'⟩
  have hs : (Icc 1 N \ S.erase x).card ≤ H.card + 1 := by
    have sub : (Icc 1 N \ S.erase x) ⊆ insert x H := by
      intro y hy
      simp only [mem_sdiff, mem_erase, mem_insert,H] at hy ⊢
      tauto
    exact (card_le_card sub).trans (card_insert_le _ _)
  intro hL
  have hh : 100*N + 180000*((Icc 1 N \ S.erase x).card+1) ≤ 207*(d-x) := by
    have hdx : d-x+x = d := Nat.sub_add_cancel hlt.le
    unfold H at hs hv
    linarith only [hbound,hs,hv.2,hdx, Nat.zero_le (Icc 1 N \ S).card]
  exact sparse_mem N (d-x) (S.erase x) hh hx2
    ((erase_subset _ _).trans hS) (loss_underpick hL hxS hlt)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 24000 in
lemma one_behind {k : ℕ} (hk : k=2 ∨ k=3) (h : (∀ N : ℕ, 3 ≤ N → Even (N*(N+1)/2) →
    ∀ x ∈ Icc k N, 207*x < 100*N+11656 →
      valueAux ((Icc k N).erase x) 0 (x-1) false ≠ .loss)) {N : ℕ} (hn : 3 ≤ N)
    (he : Even (N*(N+1)/2)) : valueAux (Icc k N) 0 1 false ≠ .win := by
  intro hw
  obtain ⟨Y,hY,z,hz,_,hs,hL⟩ := exists_winning_turn_of_win _ (by decide : 0 < 1) hw
  have hy : Y = {z} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hz, ?_⟩
    intro x hx
    by_contra he'
    have hn' : x ≤ (Y.erase z).sum id :=
      single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨he',hx⟩)
    have := mem_Icc.mp (hY hx)
    omega
  rw [hy, sdiff_singleton_eq_erase, sum_singleton] at hL
  by_cases hv : 207*z < 100*N+11656
  · exact h N hn he z (hY hz) hv hL
  have hz' := mem_Icc.mp (hY hz)
  exact reply hk hz'.1 hz'.2 (by omega) hL

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 24000 in
/-- Remaining proof obligations consist of two strictly lower bands. -/
theorem reduce (h2 : (∀ N : ℕ, 3 ≤ N → Even (N*(N+1)/2) →
    ∀ x ∈ Icc 2 N, 207*x < 100*N+11656 →
      valueAux ((Icc 2 N).erase x) 0 (x-1) false ≠ .loss)) (h3 : (∀ N : ℕ, 3 ≤ N → Even (N*(N+1)/2) →
    ∀ x ∈ Icc 3 N, 207*x < 100*N+11656 →
      valueAux ((Icc 3 N).erase x) 0 (x-1) false ≠ .loss)) (N : ℕ) (he : Even (N*(N+1)/2)) :
    value (Icc 1 N) = .draw := by
  by_cases hn : N = 0
  · subst N
    unfold value
    rw [valueAux]
    simp
  have hN : 3 ≤ N := by
    by_contra! h
    interval_cases N <;> norm_num [Even] at *
  have h2' := one_behind (Or.inl rfl) h2 hN he
  have h3' := one_behind (Or.inr rfl) h3 hN he
  have h1 : (Icc 1 N).erase 1 = Icc 2 N := by ext; simp only [mem_erase,mem_Icc]; omega
  have h2e : (Icc 2 N).erase 2 = Icc 3 N := by ext; simp only [mem_erase,mem_Icc]; omega
  have htie : value (Icc 1 N) = valueAux (Icc 1 N) 0 0 false := by
    unfold value
    rw [valueAux, valueAux]
    simp
  rw [htie]
  have nw : valueAux (Icc 1 N) 0 0 false ≠ .win := by
    intro hw
    obtain ⟨x,hx,hl⟩ := exists_winning_opening_of_zero_win hw
    have hb := mem_Icc.mp hx
    by_cases hs : x=1
    · subst x
      rw [h1] at hl
      have h := loss_catch_pick hl (show 2 ∈ Icc 2 N from mem_Icc.mpr ⟨le_rfl,by omega⟩) (by omega)
      rw [h2e] at h
      exact h3' h
    · have h := loss_underpick hl (show 1 ∈ (Icc 1 N).erase x from
        mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩) (by omega)
      rw [erase_right_comm, h1] at h
      by_cases hv : 207*x < 100*N+11656
      · exact h2 N hN he x (mem_Icc.mpr ⟨by omega,hb.2⟩) hv h
      exact reply (Or.inl rfl) (by omega) hb.2 (by omega) h
  have nl : valueAux (Icc 1 N) 0 0 false ≠ .loss := by
    intro hl
    have h := loss_catch_pick hl (show 1 ∈ Icc 1 N from mem_Icc.mpr ⟨le_rfl,by omega⟩) (by omega)
    rw [h1] at h
    exact h2' h
  cases hv : valueAux (Icc 1 N) 0 0 false with
  | win => exact False.elim (nw hv)
  | loss => exact False.elim (nl hv)
  | draw => rfl

/-- Lower openings when the full one-behind board starts at 2. -/
def H1 : Prop :=
  ∀ N : ℕ, 3 ≤ N → Even (N*(N+1)/2) →
    ∀ x ∈ Finset.Icc 2 N, 207*x < 100*N+11656 →
      valueAux ((Finset.Icc 2 N).erase x) 0 (x-1) false ≠ .loss

/-- Lower openings after the 1,2 opening sequence. -/
def H2 : Prop :=
  ∀ N : ℕ, 3 ≤ N → Even (N*(N+1)/2) →
    ∀ x ∈ Finset.Icc 3 N, 207*x < 100*N+11656 →
      valueAux ((Finset.Icc 3 N).erase x) 0 (x-1) false ≠ .loss

theorem main : H1 → H2 → type_of% @CatchUp.value_of_even_mul_succ_self_div_two := reduce

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R5
