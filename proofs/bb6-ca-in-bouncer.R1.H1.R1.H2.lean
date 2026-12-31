import OMAReductions.R_bb6_ca_in_bouncer_R1_H1_R1

-- Credit: @GusEllerm
/-!
Proof of `bb6-ca-in-bouncer.R1.H1.R1.H2`.
Define the potential `score c s = s.length + s.count false + (if c then 0 else 2)`.
After scanning `k` leading `true` bits, the fold reaches `(decide (k % 2 = 1), s, 0)` with
`s.length = k` and `s.count false = (k + 1) / 2`, so `score + 1 = k + (k + 1) / 2 + (if k % 2 = 0 then 3 else 1)`.
Every `readBit` step with zero debit preserves `score`, and the first step with positive
debit occurs when `false ∉ s` and `c = true`, producing an all-`true` suffix of length
`s.length + 1 = score + 1` that every subsequent `readBit` preserves.
-/

namespace OMA.P_bb6_ca_in_bouncer_R1_H1_R1_H2

private def debit (s : List Bool) : ℕ :=
  if false ∈ s then 0 else 1

private def flipTop (s : List Bool) : List Bool :=
  if false ∈ s then s.replace false true else true :: s

private def readBit (z : Bool × List Bool × ℕ) (x : Bool) : Bool × List Bool × ℕ :=
  if z.1 then (!x, (!x) :: flipTop z.2.1, z.2.2 + debit z.2.1)
  else (x, false :: z.2.1, z.2.2)

private def score (c : Bool) (s : List Bool) : ℕ :=
  s.length + s.count false + if c then 0 else 2

private lemma replace_length (s : List Bool) : (s.replace false true).length = s.length := by
  induction s with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false => simp [List.replace]
    | true => simp [List.replace, ih]

private lemma replace_count_false (s : List Bool) (h : false ∈ s) :
    (s.replace false true).count false + 1 = s.count false := by
  induction s with
  | nil => simp at h
  | cons b t ih =>
    cases b with
    | false =>
      simp [List.replace]
    | true =>
      have ht : false ∈ t := by simpa using h
      simp [List.replace, ih ht]

private lemma replace_suffix_replicate (M : ℕ) (s : List Bool)
    (hsuf : List.replicate M true <:+ s) :
    List.replicate M true <:+ s.replace false true := by
  obtain ⟨u, rfl⟩ := hsuf
  induction u with
  | nil =>
    simp
  | cons b t ih =>
    cases b with
    | false =>
      refine ⟨true :: t, ?_⟩
      simp
    | true =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨true :: v, ?_⟩
      simpa [List.replace] using congrArg (List.cons true) hv

private lemma flipTop_suffix_replicate (M : ℕ) (s : List Bool)
    (hsuf : List.replicate M true <:+ s) :
    List.replicate M true <:+ flipTop s := by
  unfold flipTop
  split_ifs
  · exact replace_suffix_replicate M s hsuf
  · exact hsuf.trans (List.suffix_cons true s)

private lemma readBit_suffix_replicate (M : ℕ) (z : Bool × List Bool × ℕ) (x : Bool)
    (hsuf : List.replicate M true <:+ z.2.1) :
    List.replicate M true <:+ (readBit z x).2.1 := by
  unfold readBit
  split_ifs
  · exact (flipTop_suffix_replicate M z.2.1 hsuf).trans (List.suffix_cons (!x) _)
  · exact hsuf.trans (List.suffix_cons false _)

private lemma all_true_of_not_mem_false (s : List Bool) (h : false ∉ s) :
    s = List.replicate s.length true := by
  induction s with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false => simp at h
    | true =>
      have ht : false ∉ t := fun hm => h (List.mem_cons_of_mem true hm)
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons true) (ih ht)

private lemma suffix_replicate_of_le {M N : ℕ} (h : M ≤ N) :
    List.replicate M true <:+ List.replicate N true := by
  refine ⟨List.replicate (N - M) true, ?_⟩
  rw [← List.replicate_add, Nat.sub_add_cancel h]

private lemma foldl_invariant (M : ℕ) (rest : List Bool) :
    ∀ z : Bool × List Bool × ℕ,
      ((z.2.2 = 0 ∧ M ≤ score z.1 z.2.1 + 1) ∨
        (0 < z.2.2 ∧ List.replicate M true <:+ z.2.1)) →
      let z' := rest.foldl readBit z
      (z'.2.2 = 0 ∧ M ≤ score z'.1 z'.2.1 + 1) ∨
        (0 < z'.2.2 ∧ List.replicate M true <:+ z'.2.1) := by
  induction rest with
  | nil =>
    intro z hz
    exact hz
  | cons x xs ih =>
    intro z hz
    dsimp only [List.foldl]
    apply ih
    rcases hz with ⟨hz0, hM⟩ | ⟨hzpos, hsuf⟩
    · rcases z with ⟨c, s, d⟩
      dsimp only at hz0 hM
      subst hz0
      cases c with
      | false =>
        left
        refine ⟨rfl, ?_⟩
        simp only [readBit, score, Bool.false_eq_true, if_false] at hM ⊢
        cases x <;> simp <;> omega
      | true =>
        by_cases hmem : false ∈ s
        · left
          refine ⟨by simp [readBit, debit, hmem], ?_⟩
          have hlen := replace_length s
          have hcnt := replace_count_false s hmem
          simp only [readBit, flipTop, debit, hmem, if_true, score] at hM ⊢
          cases x <;> simp [hlen] <;> omega
        · right
          refine ⟨by simp [readBit, debit, hmem], ?_⟩
          have hcnt0 : s.count false = 0 := List.count_eq_zero.mpr hmem
          simp only [score, if_true, hcnt0, add_zero] at hM
          have hall : s = List.replicate s.length true := all_true_of_not_mem_false s hmem
          have hsuf1 : List.replicate M true <:+ true :: s := by
            rw [hall, ← List.replicate_succ]
            exact suffix_replicate_of_le hM
          simp only [readBit, flipTop, debit, hmem, if_true, if_false]
          exact hsuf1.trans (List.suffix_cons (!x) _)
    · right
      refine ⟨?_, readBit_suffix_replicate M z x hsuf⟩
      unfold readBit
      split_ifs <;> dsimp only <;> omega

private lemma foldl_replicate_true (k : ℕ) :
    let z := (List.replicate k true).foldl readBit (false, [], 0)
    z.1 = decide (k % 2 = 1) ∧ z.2.1.length = k ∧
      z.2.1.count false = (k + 1) / 2 ∧ z.2.2 = 0 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rcases ih with ⟨hc, hlen, hcnt, hd⟩
    rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
    set z := (List.replicate k true).foldl readBit (false, [], 0)
    rcases z with ⟨c, s, d⟩
    dsimp only at hc hlen hcnt hd ⊢
    subst hc
    subst hd
    by_cases hev : k % 2 = 0
    · have h1 : decide (k % 2 = 1) = false := by simp [hev]
      have h2 : decide ((k + 1) % 2 = 1) = true := by simp [Nat.add_mod, hev]
      simp only [h1, h2, readBit, Bool.false_eq_true, if_false]
      refine ⟨trivial, by simp [hlen], ?_, trivial⟩
      simp only [List.count_cons_self]
      omega
    · have hodd : k % 2 = 1 := by omega
      have h1 : decide (k % 2 = 1) = true := by simp [hodd]
      have h2 : decide ((k + 1) % 2 = 1) = false := by simp [Nat.add_mod, hodd]
      have hmem : false ∈ s := by
        rw [← List.count_pos_iff]
        omega
      have hrlen := replace_length s
      have hrcnt := replace_count_false s hmem
      simp only [h1, h2, readBit, flipTop, debit, hmem, if_true, Bool.not_true]
      refine ⟨trivial, by simp [hrlen, hlen], ?_, trivial⟩
      simp only [List.count_cons_self]
      omega

private theorem h2_proof :
    let debit := fun s : List Bool => if false ∈ s then 0 else 1
    let flipTop := fun s : List Bool => if false ∈ s then s.replace false true else true :: s
    let readBit := fun (z : Bool × List Bool × ℕ) (x : Bool) =>
      if z.1 then (!x, (!x) :: flipTop z.2.1, z.2.2 + debit z.2.1)
      else (x, false :: z.2.1, z.2.2)
    let turn := fun w : List Bool =>
      let z := w.foldl readBit (false, [], 0)
      (z.2.1.reverse ++ (if z.1 then [false,false] else [false]), z.2.2)
    ∀ (k : ℕ) (w : List Bool), List.replicate k true <+: w →
      0 < (turn w).2 →
      List.replicate (k+(k+1)/2+(if k%2=0 then 3 else 1)) true <+: (turn w).1 := by
  intro debit0 flipTop0 readBit0 turn0 k w hpref hpos
  obtain ⟨rest, rfl⟩ := hpref
  set M := k + (k + 1) / 2 + (if k % 2 = 0 then 3 else 1)
  have hrb : readBit0 = readBit := rfl
  have hfold : (List.replicate k true ++ rest).foldl readBit0 (false, [], 0) =
      rest.foldl readBit ((List.replicate k true).foldl readBit (false, [], 0)) := by
    rw [hrb, List.foldl_append]
  obtain ⟨hc, hlen, hcnt, hd⟩ := foldl_replicate_true k
  set z0 := (List.replicate k true).foldl readBit (false, [], 0)
  have hM_le : M ≤ score z0.1 z0.2.1 + 1 := by
    unfold M score
    rw [hc, hlen, hcnt]
    by_cases hev : k % 2 = 0
    · simp [hev]
    · have hodd : k % 2 = 1 := by omega
      simp [hodd]
  have hinv := foldl_invariant M rest z0 (Or.inl ⟨hd, hM_le⟩)
  set z' := rest.foldl readBit z0
  have hpos' : 0 < z'.2.2 := by
    simpa [turn0, hfold] using hpos
  have hsuf : List.replicate M true <:+ z'.2.1 := by
    rcases hinv with ⟨h0, _⟩ | ⟨_, hs⟩
    · omega
    · exact hs
  obtain ⟨u, hu⟩ := hsuf
  show List.replicate M true <+:
    ((List.replicate k true ++ rest).foldl readBit0 (false, [], 0)).2.1.reverse ++
      (if ((List.replicate k true ++ rest).foldl readBit0 (false, [], 0)).1
        then [false, false] else [false])
  rw [hfold]
  refine ⟨u.reverse ++ (if z'.1 then [false, false] else [false]), ?_⟩
  rw [← hu, List.reverse_append, List.reverse_replicate, List.append_assoc]

end OMA.P_bb6_ca_in_bouncer_R1_H1_R1_H2

theorem OMA.solution : OMA.R_bb6_ca_in_bouncer_R1_H1_R1.H2 :=
  OMA.P_bb6_ca_in_bouncer_R1_H1_R1_H2.h2_proof
