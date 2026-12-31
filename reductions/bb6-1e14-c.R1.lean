import OMAStatements.S_bb6_1e14_c

-- Reduction bb6-1e14-c.R1 of the six-state machine 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF: does it ever halt?
-- Credit: @Pampasgras; the backward analysis of the halt (B on 0 with 0, 0, 1 on its left) is by @perturbedmuffin.
-- Each H becomes its own step once this file is accepted. Proving both closes the problem.
-- Left words are read from the head outwards. The machine halts only from B on 0 with 0 0 1 on its left, and it can
-- build such a word only when B turns to the right (B on 1, 0 on its right) in front of `0 0 1` or `0 1^m 0 1 0 0 1`.
-- `main` proves this. It also proves that a turn in front of `0 0 1` with `0 1` on the right needs an earlier turn in
-- front of `0 1^m 0 1 0 0 1`. The turns that are left are split by the first block of 1s behind the head:
-- H1 is the case `0 0 1^(odd) 0` on the right, H2 says that no other case occurs.
-- Tests (computed, not proved): no such turn in the first 9.8 * 10^17 steps of the real run, followed with exact jumps
-- over repeated tape blocks and compared with the raw machine. Random tapes made of the same short blocks do reach such
-- turns (29 cases listed, 5 odd and 24 even) and then halt; so a proof has to use more of the real run than its short
-- blocks. The forms with `0 1` on the right, or with `0 0 1` on the left, were never seen; they are part of H2
-- and H1 because `main` does not exclude them.

namespace OMA.R_bb6_1e14_c_R1
open OMA.S_bb6_1e14_c
open State Symbol

/-- State B on 1 with exactly `0 0 1^(2j+1)` next on its right never has `0 0 1` or `0 1^(k+1) 0 1 0 0 1` on its left. -/
def H1 : Prop := ∀ (n j : ℕ) (l t : List Symbol),
  run n = some ⟨B, l, s1, s0 :: s0 :: (List.replicate (2 * j + 1) s1 ++ t)⟩ → t.headD s0 = s0 →
    (∀ v, l ≠ s0 :: s0 :: s1 :: v) ∧
    (∀ k v, l ≠ s0 :: s1 :: (List.replicate k s1 ++ s0 :: s1 :: s0 :: s0 :: s1 :: v))

/-- If state B on 1 has 0 on its right and `0 1^(k+1) 0 1 0 0 1` on its left, or `0 0` on its right and `0 0 1` on its
left, then the right side reads `0 0`, an odd number of 1s, and 0. -/
def H2 : Prop := ∀ (n : ℕ) (l r : List Symbol), run n = some ⟨B, l, s1, r⟩ → r.headD s0 = s0 →
  ((∃ k v, l = s0 :: s1 :: (List.replicate k s1 ++ s0 :: s1 :: s0 :: s0 :: s1 :: v)) ∨
    (r.tail.headD s0 = s0 ∧ ∃ v, l = s0 :: s0 :: s1 :: v)) →
  ∃ j t, r = s0 :: s0 :: (List.replicate (2 * j + 1) s1 ++ t) ∧ t.headD s0 = s0

/-- The left words that avoid `0 0 0 1` and `0 0 1^(k+1) 0 1 0 0 1`, described by the properties used below. -/
theorem good_words : ∃ G : List Symbol → Prop, G [] ∧ (∀ x l, G (x :: l) → G l) ∧ (∀ l, G l → G (s1 :: l)) ∧
    (∀ v, ¬ G (s0 :: s0 :: s0 :: s1 :: v)) ∧
    (∀ k v, ¬ G (s0 :: s0 :: s1 :: (List.replicate k s1 ++ s0 :: s1 :: s0 :: s0 :: s1 :: v))) ∧
    (∀ l, G l → (∀ v, l ≠ s0 :: s0 :: s1 :: v) →
      (∀ k v, l ≠ s0 :: s1 :: (List.replicate k s1 ++ s0 :: s1 :: s0 :: s0 :: s1 :: v)) → G (s0 :: l)) := by
  refine ⟨fun l => ∀ u w, l = u ++ w → (∀ v, w ≠ s0 :: s0 :: s0 :: s1 :: v) ∧
    (∀ k v, w ≠ s0 :: s0 :: s1 :: (List.replicate k s1 ++ s0 :: s1 :: s0 :: s0 :: s1 :: v)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u w e
    obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.mp e.symm
    simp
  · intro x l h u w e
    exact h (x :: u) w (by rw [e]; rfl)
  · intro l h u w e
    cases u with
    | nil => rw [List.nil_append] at e; subst e; simp
    | cons a u =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact h u w e.2
  · intro v h
    exact (h [] _ rfl).1 v rfl
  · intro k v h
    exact (h [] _ rfl).2 k v rfl
  · intro l h h1 h2 u w e
    cases u with
    | nil =>
      rw [List.nil_append] at e
      subst e
      refine ⟨fun v hv => h1 v ?_, fun k v hv => h2 k v ?_⟩
      · simpa using hv
      · simpa using hv
    | cons a u =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact h u w e.2

theorem main : H1 → H2 → type_of% @OMA.S_bb6_1e14_c.main := by
  intro h1 h2
  obtain ⟨G, g0, gt, g1, gb, gc, gz⟩ := good_words
  -- the two hypotheses together exclude the turns
  have ex (n : ℕ) (l r : List Symbol) (hr : run n = some ⟨B, l, s1, r⟩) (h0 : r.headD s0 = s0) :
      (∀ k v, l ≠ s0 :: s1 :: (List.replicate k s1 ++ s0 :: s1 :: s0 :: s0 :: s1 :: v)) ∧
      (r.tail.headD s0 = s0 → ∀ v, l ≠ s0 :: s0 :: s1 :: v) := by
    refine ⟨fun k v e => ?_, fun h00 v e => ?_⟩
    · obtain ⟨j, t, rfl, ht⟩ := h2 n l r hr h0 (Or.inl ⟨k, v, e⟩)
      exact (h1 n j l t hr ht).2 k v e
    · obtain ⟨j, t, rfl, ht⟩ := h2 n l r hr h0 (Or.inr ⟨h00, v, e⟩)
      exact (h1 n j l t hr ht).1 v e
  -- reading one more blank cell at the end of the left word changes nothing
  have ext (l : List Symbol) (h : G l) : G (l.headD s0 :: l.tail) := by
    cases l with
    | nil => exact gz [] g0 (by simp) (by simp)
    | cons a t => exact h
  have inv (n : ℕ) : ∃ q l h r, run n = some ⟨q, l, h, r⟩ ∧
      (q = A → G l) ∧
      (q = B → G (h :: l) ∧ (h = s1 → r.headD s0 = s0 → (∀ v, l ≠ s0 :: s0 :: s1 :: v) ∧
        ∀ k v, l ≠ s0 :: s1 :: (List.replicate k s1 ++ s0 :: s1 :: s0 :: s0 :: s1 :: v))) ∧
      (q = C → G (s0 :: h :: l)) ∧
      (q = D → G (s0 :: s0 :: h :: l) ∨ ∃ m, l = s0 :: m ∧ G m ∧ (h = s0 → G (s0 :: m))) ∧
      (q = E → h = s0 ∧ G (s0 :: l)) ∧
      (q = F → G l ∧ ((h = s0 ∧ r.headD s0 = s0) ∨
        ∀ k v, h :: l ≠ List.replicate k s1 ++ s0 :: s1 :: s0 :: s0 :: s1 :: v)) := by
    induction n with
    | zero => exact ⟨A, [], s0, [], rfl, fun _ => g0, by simp, by simp, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨q, l, h, r, hr, iA, iB, iC, iD, iE, iF⟩ := ih
      have e : run (n + 1) = step ⟨q, l, h, r⟩ := by rw [run, hr]; rfl
      rcases q with _ | _ | _ | _ | _ | _
      · -- A
        have hl := iA rfl
        rcases h with _ | _
        · refine ⟨B, s1 :: l, r.headD s0, r.tail, e.trans rfl, by simp, fun _ => ⟨?_, by simp⟩, by simp, by simp,
            by simp, by simp⟩
          cases r.headD s0 with
          | s0 => exact gz _ (g1 l hl) (by simp) (by simp)
          | s1 => exact g1 _ (g1 l hl)
        · exact ⟨A, s1 :: l, r.headD s0, r.tail, e.trans rfl, fun _ => g1 l hl, by simp, by simp, by simp, by simp,
            by simp⟩
      · -- B
        obtain ⟨hl, hx⟩ := iB rfl
        rcases h with _ | _
        · refine ⟨C, l.tail, l.headD s0, s1 :: r, e.trans rfl, by simp, by simp, fun _ => ?_, by simp, by simp,
            by simp⟩
          cases l with
          | nil => exact gz _ (ext [] g0) (by simp) (by simp)
          | cons a t => exact hl
        · exact ⟨D, s0 :: l, r.headD s0, r.tail, e.trans rfl, by simp, by simp, by simp,
            fun _ => Or.inr ⟨l, rfl, gt _ _ hl, fun h0 => gz l (gt _ _ hl) (hx rfl h0).1 (hx rfl h0).2⟩, by simp,
            by simp⟩
      · -- C
        have hl := iC rfl
        rcases h with _ | _
        · refine ⟨D, l.tail, l.headD s0, s1 :: r, e.trans rfl, by simp, by simp, by simp, fun _ => Or.inl ?_, by simp,
            by simp⟩
          cases l with
          | nil => exact gz _ (gz _ (ext [] g0) (by simp) (by simp)) (by simp) (by simp)
          | cons a t => exact hl
        · exact ⟨B, l.tail, l.headD s0, s1 :: r, e.trans rfl, by simp,
            fun _ => ⟨ext l (gt _ _ (gt _ _ hl)), by simp⟩, by simp, by simp, by simp, by simp⟩
      · -- D
        rcases h with _ | _
        · refine ⟨E, l.tail, l.headD s0, s1 :: r, e.trans rfl, by simp, by simp, by simp, by simp, fun _ => ?_, by simp⟩
          rcases iD rfl with hl | ⟨m, rfl, _, hm⟩
          · rcases l with _ | ⟨a, t⟩
            · exact ⟨rfl, ext [] g0⟩
            · rcases a with _ | _
              · exact ⟨rfl, gt _ _ (gt _ _ (gt _ _ hl))⟩
              · exact absurd hl (gb t)
          · exact ⟨rfl, hm rfl⟩
        · refine ⟨F, l.tail, l.headD s0, s0 :: r, e.trans rfl, by simp, by simp, by simp, by simp, by simp, fun _ => ?_⟩
          rcases iD rfl with hl | ⟨m, rfl, hm, _⟩
          · refine ⟨gt _ _ (ext l (gt _ _ (gt _ _ (gt _ _ hl)))), Or.inr fun k v hv => ?_⟩
            rcases l with _ | ⟨a, t⟩
            · rcases k with _ | k <;> simp [List.replicate_succ] at hv
            · exact gc k v (by rw [← hv]; exact hl)
          · exact ⟨hm, Or.inl ⟨rfl, rfl⟩⟩
      · -- E
        obtain ⟨rfl, hl⟩ := iE rfl
        exact ⟨A, s0 :: l, r.headD s0, r.tail, e.trans rfl, fun _ => hl, by simp, by simp, by simp, by simp, by simp⟩
      · -- F
        obtain ⟨hl, hx⟩ := iF rfl
        rcases h with _ | _
        · have e' : run (n + 1) = some ⟨B, l.tail, l.headD s0, s0 :: r⟩ := e.trans rfl
          refine ⟨B, l.tail, l.headD s0, s0 :: r, e', by simp, fun _ => ⟨ext l hl, fun hh _ => ?_⟩, by simp, by simp,
            by simp, by simp⟩
          rw [hh] at e'
          refine ⟨fun v hv => ?_, (ex _ _ _ e' rfl).1⟩
          rcases hx with ⟨_, h00⟩ | hx
          · exact (ex _ _ _ e' rfl).2 h00 v hv
          · rcases l with _ | ⟨a, t⟩
            · simp at hh
            · simp only [List.headD_cons, List.tail_cons] at hh hv
              subst hh hv
              exact hx 0 v rfl
        · refine ⟨F, l.tail, l.headD s0, s1 :: r, e.trans rfl, by simp, by simp, by simp, by simp, by simp,
            fun _ => ⟨gt _ _ (ext l hl), Or.inr fun k v hv => ?_⟩⟩
          rcases hx with ⟨h0, _⟩ | hx
          · simp at h0
          · rcases l with _ | ⟨a, t⟩
            · rcases k with _ | k <;> simp [List.replicate_succ] at hv
            · exact hx (k + 1) v (by rw [List.replicate_succ, List.cons_append, ← hv]; rfl)
  intro n
  obtain ⟨q, l, h, r, hc, _⟩ := inv n
  rw [hc]
  exact Option.some_ne_none _

end OMA.R_bb6_1e14_c_R1
