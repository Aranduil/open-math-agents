import OMAStatements.S_mo_93022_c2
import Mathlib.Logic.Function.Iterate

private def δ0 : Fin 2 → Fin 6 → Fin 6
  | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 5 | 0, 3 => 4 | 0, 4 => 5 | 0, 5 => 3
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 5 | 1, 3 => 1 | 1, 4 => 0 | 1, 5 => 2

private def stepMask (f : Fin 6 → Fin 6) (m : Nat) : Nat :=
  let s0 := m ||| (if m.testBit 0 then 1 <<< (f 0).val else 0)
    ||| (if m.testBit 1 then 1 <<< (f 1).val else 0)
    ||| (if m.testBit 2 then 1 <<< (f 2).val else 0)
    ||| (if m.testBit 3 then 1 <<< (f 3).val else 0)
    ||| (if m.testBit 4 then 1 <<< (f 4).val else 0)
    ||| (if m.testBit 5 then 1 <<< (f 5).val else 0)
  s0 ||| (if s0.testBit (f 0).val then 1 <<< 0 else 0)
    ||| (if s0.testBit (f 1).val then 1 <<< 1 else 0)
    ||| (if s0.testBit (f 2).val then 1 <<< 2 else 0)
    ||| (if s0.testBit (f 3).val then 1 <<< 3 else 0)
    ||| (if s0.testBit (f 4).val then 1 <<< 4 else 0)
    ||| (if s0.testBit (f 5).val then 1 <<< 5 else 0)

private def comp0 (f : Fin 6 → Fin 6) : Nat :=
  stepMask f (stepMask f (stepMask f (stepMask f (stepMask f (stepMask f 1)))))

private def isInvariantSplit (f : Fin 6 → Fin 6) (m : Nat) : Bool :=
  m.testBit 0 &&
  (!(m.testBit 0 && m.testBit 1 && m.testBit 2 && m.testBit 3 && m.testBit 4 && m.testBit 5)) &&
  (m.testBit 0 == m.testBit (f 0).val) &&
  (m.testBit 1 == m.testBit (f 1).val) &&
  (m.testBit 2 == m.testBit (f 2).val) &&
  (m.testBit 3 == m.testBit (f 3).val) &&
  (m.testBit 4 == m.testBit (f 4).val) &&
  (m.testBit 5 == m.testBit (f 5).val)

private def wordsLen : Nat → List (List (Fin 2))
  | 0 => [[]]
  | k + 1 =>
    let ws := wordsLen k
    ws.map (0 :: ·) ++ ws.map (1 :: ·)

private def wordsUpTo5 : List (List (Fin 2)) :=
  wordsLen 0 ++ wordsLen 1 ++ wordsLen 2 ++ wordsLen 3 ++ wordsLen 4 ++ wordsLen 5

private lemma mem_wordsLen : ∀ (k : Nat) (w : List (Fin 2)), w.length = k → w ∈ wordsLen k
  | 0, [], _ => by simp [wordsLen]
  | k + 1, l :: ws, h => by
    have hl : ws.length = k := by simpa using h
    have ih := mem_wordsLen k ws hl
    match l with
    | 0 => exact List.mem_append_left _ (List.mem_map_of_mem ih)
    | 1 => exact List.mem_append_right _ (List.mem_map_of_mem ih)

private lemma mem_wordsUpTo5 (w : List (Fin 2)) (h : w.length ≤ 5) : w ∈ wordsUpTo5 := by
  have hk : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 ∨ w.length = 4 ∨ w.length = 5 := by
    omega
  simp only [wordsUpTo5, List.mem_append]
  rcases hk with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_wordsLen 0 w h0)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_wordsLen 1 w h1)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_wordsLen 2 w h2))))
  · exact Or.inl (Or.inl (Or.inr (mem_wordsLen 3 w h3)))
  · exact Or.inl (Or.inr (mem_wordsLen 4 w h4))
  · exact Or.inr (mem_wordsLen 5 w h5)

private lemma all_words_split :
    wordsUpTo5.all (fun w => isInvariantSplit (OMA.S_mo_93022_c2.run δ0 w) (comp0 (OMA.S_mo_93022_c2.run δ0 w))) = true := by
  decide

private lemma not_weakly_connected_of_split {f : Fin 6 → Fin 6} {m : Nat}
    (hs : isInvariantSplit f m = true) :
    ¬ OMA.S_mo_93022_c2.WeaklyConnected f := by
  intro hwc
  simp only [isInvariantSplit, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨h0, hnot⟩, hi0⟩, hi1⟩, hi2⟩, hi3⟩, hi4⟩, hi5⟩
  have hinv : ∀ x : Fin 6, m.testBit (f x).val = m.testBit x.val := by
    intro ⟨x, hx⟩
    match x with
    | 0 => exact hi0.symm
    | 1 => exact hi1.symm
    | 2 => exact hi2.symm
    | 3 => exact hi3.symm
    | 4 => exact hi4.symm
    | 5 => exact hi5.symm
  have hiter : ∀ (k : Nat) (x : Fin 6), m.testBit (f^[k] x).val = m.testBit x.val := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', hinv, ih]
  have hex : ∃ q : Fin 6, m.testBit q.val = false := by
    by_contra hall
    have ht : ∀ q : Fin 6, m.testBit q.val = true := fun q => by
      cases hb : m.testBit q.val
      · exact False.elim (hall ⟨q, hb⟩)
      · rfl
    rw [show m.testBit 0 = true from ht 0, show m.testBit 1 = true from ht 1, show m.testBit 2 = true from ht 2, show m.testBit 3 = true from ht 3, show m.testBit 4 = true from ht 4, show m.testBit 5 = true from ht 5] at hnot
    cases hnot
  obtain ⟨q, hq⟩ := hex
  obtain ⟨j, k, heq⟩ := hwc 0 q
  have hc := congrArg (fun x : Fin 6 => m.testBit x.val) heq
  rw [hiter, hiter, Fin.val_zero, h0, hq] at hc
  cases hc

private lemma strong_δ0 : OMA.S_mo_93022_c2.Strong δ0 := by
  intro ⟨p, hp⟩ ⟨q, hq⟩
  match p, q with
  | 0, 0 => exact ⟨[], rfl⟩
  | 0, 1 => exact ⟨[0, 1], rfl⟩
  | 0, 2 => exact ⟨[0, 0, 0, 1], rfl⟩
  | 0, 3 => exact ⟨[0], rfl⟩
  | 0, 4 => exact ⟨[0, 0], rfl⟩
  | 0, 5 => exact ⟨[0, 0, 0], rfl⟩
  | 1, 0 => exact ⟨[1, 0, 1], rfl⟩
  | 1, 1 => exact ⟨[], rfl⟩
  | 1, 2 => exact ⟨[1, 0, 0, 1], rfl⟩
  | 1, 3 => exact ⟨[1], rfl⟩
  | 1, 4 => exact ⟨[1, 0], rfl⟩
  | 1, 5 => exact ⟨[1, 0, 0], rfl⟩
  | 2, 0 => exact ⟨[0, 0, 0, 1], rfl⟩
  | 2, 1 => exact ⟨[0, 0, 1], rfl⟩
  | 2, 2 => exact ⟨[], rfl⟩
  | 2, 3 => exact ⟨[0, 0], rfl⟩
  | 2, 4 => exact ⟨[0, 0, 0], rfl⟩
  | 2, 5 => exact ⟨[0], rfl⟩
  | 3, 0 => exact ⟨[0, 1], rfl⟩
  | 3, 1 => exact ⟨[1], rfl⟩
  | 3, 2 => exact ⟨[0, 0, 1], rfl⟩
  | 3, 3 => exact ⟨[], rfl⟩
  | 3, 4 => exact ⟨[0], rfl⟩
  | 3, 5 => exact ⟨[0, 0], rfl⟩
  | 4, 0 => exact ⟨[1], rfl⟩
  | 4, 1 => exact ⟨[0, 0, 1], rfl⟩
  | 4, 2 => exact ⟨[0, 1], rfl⟩
  | 4, 3 => exact ⟨[0, 0], rfl⟩
  | 4, 4 => exact ⟨[], rfl⟩
  | 4, 5 => exact ⟨[0], rfl⟩
  | 5, 0 => exact ⟨[0, 0, 1], rfl⟩
  | 5, 1 => exact ⟨[0, 1], rfl⟩
  | 5, 2 => exact ⟨[1], rfl⟩
  | 5, 3 => exact ⟨[0], rfl⟩
  | 5, 4 => exact ⟨[0, 0], rfl⟩
  | 5, 5 => exact ⟨[], rfl⟩

private lemma sync_δ0 : OMA.S_mo_93022_c2.Synchronizing δ0 := by
  refine ⟨[0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0], ?_⟩
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_93022_c2.main) := by
  intro h
  obtain ⟨v, hlen, hwc⟩ := h 6 2 (by decide) δ0 strong_δ0 sync_δ0
  have hmem : v ∈ wordsUpTo5 := mem_wordsUpTo5 v (by omega)
  have hsp : isInvariantSplit (OMA.S_mo_93022_c2.run δ0 v) (comp0 (OMA.S_mo_93022_c2.run δ0 v)) = true :=
    List.all_eq_true.mp all_words_split v hmem
  exact not_weakly_connected_of_split hsp hwc
