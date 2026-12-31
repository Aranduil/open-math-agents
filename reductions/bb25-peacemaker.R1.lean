import OMAStatements.S_bb25_peacemaker

-- Reduction bb25-peacemaker.R1 of BB(2,5): does the machine 1RB2LA0RB0LB3LB_2LA4RB3RA0RA--- ever halt?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_bb25_peacemaker_R1

open OMA.S_bb25_peacemaker
open OMA.S_bb25_peacemaker.State OMA.S_bb25_peacemaker.Symbol

-- A fixed number of transitions can be checked by definitional equality.
private theorem follow {n : ℕ} {c d : Cfg} (h : run n = some c) (m : ℕ)
    (e : Nat.repeat (fun x : Option Cfg => x.bind step) m (some c) = some d) :
    run (n + m) = some d := by
  rw [← e]
  clear e
  induction m with
  | zero => exact h
  | succ m ih => rw [Nat.add_succ, run, ih]; rfl

private theorem stays {n m : ℕ} (hle : n ≤ m) (h : run n = none) : run m = none := by
  induction hle with
  | refl => exact h
  | step _ ih => rw [run, ih]; rfl

-- Arbitrarily late visits exclude a halt even between visits.
private theorem returns (P : List Symbol → Prop) (hz : P [])
    (h : ∀ l, P l → ∀ n, run n = some ⟨A, l, s0, []⟩ →
      ∃ m, n < m ∧ ∃ u, P u ∧ run m = some ⟨A, u, s0, []⟩) :
    ∀ n, run n ≠ none := by
  have many (k : ℕ) : ∃ n, k ≤ n ∧ ∃ l, P l ∧ run n = some ⟨A, l, s0, []⟩ := by
    induction k with
    | zero => exact ⟨0, Nat.le_refl _, [], hz, rfl⟩
    | succ k ih =>
      obtain ⟨n, hn, l, hl, he⟩ := ih
      obtain ⟨m, hm, hu⟩ := h l hl n he
      exact ⟨m, Nat.lt_of_le_of_lt hn hm, hu⟩
  intro n hn
  obtain ⟨m, hle, _, _, hm⟩ := many n
  rw [stays hle hn] at hm
  contradiction

/-
For a right segment 2 :: r, u describes returning in state A on that 2.
The shifted output v describes returning one cell later with a 3 just
written on the left. It includes the fate of that 3. This matters when
r begins with 32. The next lemmas update both outputs as the left scan
adds a block to the right segment. Their names use physical tape order.
-/

private theorem pushOne (r u v : List Symbol)
    (hu : (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, l, s2, r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, u ++ l, s0, []⟩))
    (hv : (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, s3 :: l, r.headD s0, r.tail⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, v ++ l, s0, []⟩)) :
    (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, l, s2, s2 :: r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, (v ++ [s0]) ++ l, s0, []⟩) ∧
    (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, s3 :: l, s2, r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, (u ++ [s3]) ++ l, s0, []⟩) := by
  constructor
  · intro l n hn
    rw [List.append_assoc]
    obtain ⟨m, hm, he⟩ := hv (s0 :: l) (n + 2) (follow hn 2 rfl)
    exact ⟨m, Nat.le_trans (Nat.le_add_right n 2) hm, he⟩
  · intro l n hn
    rw [List.append_assoc]
    exact hu (s3 :: l) n hn

private theorem zeroThree (r u v : List Symbol)
    (hu : (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, l, s2, r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, u ++ l, s0, []⟩))
    (hv : (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, s3 :: l, r.headD s0, r.tail⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, v ++ l, s0, []⟩)) :
    (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, l, s2, s0 :: s2 :: r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, (u ++ [s3, s1]) ++ l, s0, []⟩) ∧
    (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, s3 :: l, s0, s2 :: r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, (v ++ [s1, s3]) ++ l, s0, []⟩) := by
  constructor
  · intro l n hn
    rw [List.append_assoc]
    obtain ⟨m, hm, he⟩ := hu (s3 :: s1 :: l) (n + 4) (follow hn 4 rfl)
    exact ⟨m, Nat.le_trans (Nat.le_add_right n 4) hm, he⟩
  · intro l n hn
    rw [List.append_assoc]
    obtain ⟨m, hm, he⟩ := hv (s1 :: s3 :: l) (n + 2) (follow hn 2 rfl)
    exact ⟨m, Nat.le_trans (Nat.le_add_right n 2) hm, he⟩

private theorem threeOneThree (r u v : List Symbol)
    (hu : (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, l, s2, r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, u ++ l, s0, []⟩))
    (hv : (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, s3 :: l, r.headD s0, r.tail⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, v ++ l, s0, []⟩)) :
    (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, l, s2, s0 :: s2 :: s2 :: r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, (v ++ [s0, s3, s1]) ++ l, s0, []⟩) ∧
    (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, s3 :: l, s0, s2 :: s2 :: r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, (u ++ [s3, s1, s3]) ++ l, s0, []⟩) := by
  constructor
  · intro l n hn
    rw [List.append_assoc]
    obtain ⟨m, hm, he⟩ := hv (s0 :: s3 :: s1 :: l) (n + 6) (follow hn 6 rfl)
    exact ⟨m, Nat.le_trans (Nat.le_add_right n 6) hm, he⟩
  · intro l n hn
    rw [List.append_assoc]
    obtain ⟨m, hm, he⟩ := hu (s3 :: s1 :: s3 :: l) (n + 2) (follow hn 2 rfl)
    exact ⟨m, Nat.le_trans (Nat.le_add_right n 2) hm, he⟩

private theorem zeroOneThree (r u v : List Symbol)
    (hu : (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, l, s2, r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, u ++ l, s0, []⟩))
    (hv : (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, s3 :: l, r.headD s0, r.tail⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, v ++ l, s0, []⟩)) :
    (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, l, s2, s3 :: s2 :: s2 :: r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, (v ++ [s0, s0, s0]) ++ l, s0, []⟩) ∧
    (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, s3 :: l, s3, s2 :: s2 :: r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, (u ++ [s3, s1, s0]) ++ l, s0, []⟩) := by
  constructor
  · intro l n hn
    rw [List.append_assoc]
    obtain ⟨m, hm, he⟩ := hv (s0 :: s0 :: s0 :: l) (n + 4) (follow hn 4 rfl)
    exact ⟨m, Nat.le_trans (Nat.le_add_right n 4) hm, he⟩
  · intro l n hn
    rw [List.append_assoc]
    obtain ⟨m, hm, he⟩ := hu (s3 :: s1 :: s0 :: l) (n + 4) (follow hn 4 rfl)
    exact ⟨m, Nat.le_trans (Nat.le_add_right n 4) hm, he⟩

private theorem zeroFour (r u v : List Symbol)
    (hu : (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, l, s2, r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, u ++ l, s0, []⟩))
    (hv : (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, s3 :: l, r.headD s0, r.tail⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, v ++ l, s0, []⟩)) :
    (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, l, s2, s3 :: s2 :: r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, (u ++ [s0, s0]) ++ l, s0, []⟩) ∧
    (∀ (l : List Symbol) (n : ℕ), run n = some ⟨A, s3 :: l, s3, s2 :: r⟩ →
        ∃ m, n ≤ m ∧ run m = some ⟨A, (v ++ [s1, s0]) ++ l, s0, []⟩) := by
  constructor
  · intro l n hn
    rw [List.append_assoc]
    obtain ⟨m, hm, he⟩ := hu (s0 :: s0 :: l) (n + 2) (follow hn 2 rfl)
    exact ⟨m, Nat.le_trans (Nat.le_add_right n 2) hm, he⟩
  · intro l n hn
    rw [List.append_assoc]
    obtain ⟨m, hm, he⟩ := hv (s1 :: s0 :: l) (n + 4) (follow hn 4 rfl)
    exact ⟨m, Nat.le_trans (Nat.le_add_right n 4) hm, he⟩

-- A separate local invariant eliminates the third danger, a prefix 34.
private theorem prependSafe (u t : List Symbol) (hu : s4 ∉ u)
    (ht : t.headD s0 ≠ s4)
    (h : ∀ a b, t ≠ a ++ s3 :: s4 :: b) :
    ∀ a b, u ++ t ≠ a ++ s3 :: s4 :: b := by
  induction u with
  | nil => exact h
  | cons x u ih =>
    simp only [List.mem_cons, not_or] at hu
    intro a b he
    cases a with
    | nil =>
      have e : u ++ t = s4 :: b := (List.cons.inj he).2
      cases u with
      | nil => exact ht (by rw [show t = s4 :: b from e]; rfl)
      | cons y u =>
        have ey : y = s4 := (List.cons.inj e).1
        exact hu.2 (by simp [ey])
    | cons y a => exact ih hu.2 a b (List.cons.inj he).2

private theorem consSafe {l : List Symbol} {x : Symbol} (hx : x ≠ s3)
    (h : ∀ a b, l ≠ a ++ s3 :: s4 :: b) :
    ∀ a b, x :: l ≠ a ++ s3 :: s4 :: b := by
  intro a b he
  cases a with
  | nil => exact hx (List.cons.inj he).1
  | cons y a => exact h a b (List.cons.inj he).2

private theorem tailSafe {x y : Symbol} {l : List Symbol}
    (h : ∀ a b, l ≠ a ++ x :: y :: b) :
    ∀ a b, l.tail ≠ a ++ x :: y :: b := by
  intro a b he
  cases l with
  | nil =>
    cases a <;> contradiction
  | cons z l =>
    exact h (z :: a) b (congrArg (List.cons z) he)

/-
At the right edge the head is in state A on a fresh blank. Read the word
to its left in nearest-first order. A sweep scans this word once, keeping
two possible outputs u and v for the return trip. Every rule either
shortens the input or starts another sweep with registers 30 and 313.
Missing input symbols are zeros. The wildcard imposes no successor.

The first question concerns only words at the start of a sweep. Can two
4s occur side by side? Neither register contains a 4 during the scan.
A new adjacent pair would have to form where a rule on 311 or 41 joins
its output to the unconsumed word.
-/

def H1 : Prop :=
  ∃ P : List Symbol → List Symbol → List Symbol → Prop,
    P [] [s3, s0] [s3, s1, s3] ∧
    (∀ w u v, P w u v →
      match w with
      | [] => P (v ++ [s1]) [s3, s0] [s3, s1, s3]
      | s0 :: l => P (v ++ s1 :: l) [s3, s0] [s3, s1, s3]
      | s1 :: l => P l (v ++ [s0]) (u ++ [s3])
      | [s3] => P [] (u ++ [s3, s1]) (v ++ [s1, s3])
      | s3 :: s0 :: l => P l (u ++ [s3, s1]) (v ++ [s1, s3])
      | [s3, s1] => P [] (v ++ [s0, s0, s0]) (u ++ [s3, s1, s0])
      | s3 :: s1 :: s0 :: l => P l (v ++ [s0, s0, s0]) (u ++ [s3, s1, s0])
      | s3 :: s1 :: s1 :: l => P (v ++ s0 :: s0 :: s4 :: l) [s3, s0] [s3, s1, s3]
      | s3 :: s1 :: s3 :: l => P l (v ++ [s0, s3, s1]) (u ++ [s3, s1, s3])
      | s3 :: s3 :: l => P (v ++ s1 :: s0 :: l) [s3, s0] [s3, s1, s3]
      | [s4] => P [] (u ++ [s0, s0]) (v ++ [s1, s0])
      | s4 :: s0 :: l => P l (u ++ [s0, s0]) (v ++ [s1, s0])
      | s4 :: s1 :: l => P (u ++ s0 :: s4 :: l) [s3, s0] [s3, s1, s3]
      | s4 :: s3 :: l => P l (u ++ [s3, s1]) (v ++ [s1, s3])
      | _ => True) ∧
    (∀ w, P w [s3, s0] [s3, s1, s3] → ∀ a b, w ≠ a ++ s4 :: s4 :: b)

/-
The second question concerns alignment during a sweep. Can the unconsumed
word start with 314? Equivalently the word at the start of the sweep would
have a prefix in (1 | 30 | 310 | 313 | 40 | 43)* 314. The two predicates
can be chosen independently.
-/

def H2 : Prop :=
  ∃ P : List Symbol → List Symbol → List Symbol → Prop,
    P [] [s3, s0] [s3, s1, s3] ∧
    (∀ w u v, P w u v →
      match w with
      | [] => P (v ++ [s1]) [s3, s0] [s3, s1, s3]
      | s0 :: l => P (v ++ s1 :: l) [s3, s0] [s3, s1, s3]
      | s1 :: l => P l (v ++ [s0]) (u ++ [s3])
      | [s3] => P [] (u ++ [s3, s1]) (v ++ [s1, s3])
      | s3 :: s0 :: l => P l (u ++ [s3, s1]) (v ++ [s1, s3])
      | [s3, s1] => P [] (v ++ [s0, s0, s0]) (u ++ [s3, s1, s0])
      | s3 :: s1 :: s0 :: l => P l (v ++ [s0, s0, s0]) (u ++ [s3, s1, s0])
      | s3 :: s1 :: s1 :: l => P (v ++ s0 :: s0 :: s4 :: l) [s3, s0] [s3, s1, s3]
      | s3 :: s1 :: s3 :: l => P l (v ++ [s0, s3, s1]) (u ++ [s3, s1, s3])
      | s3 :: s3 :: l => P (v ++ s1 :: s0 :: l) [s3, s0] [s3, s1, s3]
      | [s4] => P [] (u ++ [s0, s0]) (v ++ [s1, s0])
      | s4 :: s0 :: l => P l (u ++ [s0, s0]) (v ++ [s1, s0])
      | s4 :: s1 :: l => P (u ++ s0 :: s4 :: l) [s3, s0] [s3, s1, s3]
      | s4 :: s3 :: l => P l (u ++ [s3, s1]) (v ++ [s1, s3])
      | _ => True) ∧
    (∀ l u v, P (s3 :: s1 :: s4 :: l) u v → False)

theorem main : H1 → H2 → type_of% @OMA.S_bb25_peacemaker.main := by
  intro h1 h2
  obtain ⟨P, hp0, hp, adj⟩ := h1
  obtain ⟨Q, hq0, hq, alert⟩ := h2
  let E := fun w : List Symbol =>
    P w [s3, s0] [s3, s1, s3] ∧ Q w [s3, s0] [s3, s1, s3] ∧
    s2 ∉ w ∧ ∀ a b, w ≠ a ++ s3 :: s4 :: b
  apply returns E
  · refine ⟨hp0, hq0, by simp, ?_⟩
    intro a b
    cases a <;> simp
  intro w₀ h₀ n hn
  -- Simulate a left scan with fewer than k input letters. The induction
  -- carries a return proof for each alignment, for every possible left word.
  have scan (k : ℕ) : ∀ (w r u v : List Symbol) (t : ℕ),
      w.length < k → n < t → run t = some ⟨A, w.tail, w.headD s0, s2 :: r⟩ →
      P w u v → Q w u v → s2 ∉ w →
      (∀ a b, w ≠ a ++ s3 :: s4 :: b) → (∀ a b, w ≠ a ++ s4 :: s4 :: b) →
      (s2 ∉ u ∧ s4 ∉ u) → (s2 ∉ v ∧ s4 ∉ v) →
      (∀ l j, run j = some ⟨A, l, s2, r⟩ →
        ∃ m, j ≤ m ∧ run m = some ⟨A, u ++ l, s0, []⟩) →
      (∀ l j, run j = some ⟨A, s3 :: l, r.headD s0, r.tail⟩ →
        ∃ m, j ≤ m ∧ run m = some ⟨A, v ++ l, s0, []⟩) →
      ∃ m, n < m ∧ ∃ w', E w' ∧ run m = some ⟨A, w', s0, []⟩ := by
    induction k with
    | zero => intro _ _ _ _ _ h; exact False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      intro w r u v t hk ht he p q h2w h34 h44 su sv hu hv
      have p' := hp w u v p
      have q' := hq w u v q
      cases w with
      | nil =>
        obtain ⟨m, hm, em⟩ := hv (s1 :: []) (t + 2) (follow he 2 rfl)
        refine ⟨m, by omega, _, ⟨p', q', ?_, ?_⟩, em⟩
        · simp [sv.1]
        · apply prependSafe _ _ sv.2 (by simp [List.headD])
          apply consSafe (by simp)
          exact (by intro a b; cases a <;> simp)
      | cons a l =>
        cases a with
        | s0 =>
          obtain ⟨m, hm, em⟩ := hv (s1 :: l) (t + 2) (follow he 2 rfl)
          refine ⟨m, by omega, _, ⟨p', q', ?_, ?_⟩, em⟩
          · simp [sv.1] <;> simpa using h2w
          · apply prependSafe _ _ sv.2 (by simp [List.headD])
            apply consSafe (by simp)
            exact (tailSafe h34)
        | s1 =>
          obtain ⟨hu', hv'⟩ := pushOne r u v hu hv
          refine ih l (s2 :: r) (v ++ [s0]) (u ++ [s3]) (t + 1)
            (by simp at hk ⊢; omega) (by omega) (follow he 1 rfl) p' q'
            (by simpa using h2w)
            (tailSafe h34) (tailSafe h44) (by simp [sv.1, sv.2]) (by simp [su.1, su.2]) hu' hv'
        | s2 =>
          simp at h2w
        | s3 =>
          cases l with
          | nil =>
            obtain ⟨hu', hv'⟩ := zeroThree r u v hu hv
            refine ih [] (s0 :: s2 :: r) (u ++ [s3, s1]) (v ++ [s1, s3]) (t + 2)
              (by simp at hk ⊢; omega) (by omega) (follow he 2 rfl) p' q'
              (by simp)
              (by intro a b; cases a <;> simp) (by intro a b; cases a <;> simp)
              (by simp [su.1, su.2]) (by simp [sv.1, sv.2]) hu' hv'
          | cons a l =>
            cases a with
            | s0 =>
              obtain ⟨hu', hv'⟩ := zeroThree r u v hu hv
              refine ih l (s0 :: s2 :: r) (u ++ [s3, s1]) (v ++ [s1, s3]) (t + 2)
                (by simp at hk ⊢; omega) (by omega) (follow he 2 rfl) p' q'
                (by simpa using h2w)
                (tailSafe (tailSafe h34)) (tailSafe (tailSafe h44))
                (by simp [su.1, su.2]) (by simp [sv.1, sv.2]) hu' hv'
            | s1 =>
              cases l with
              | nil =>
                obtain ⟨hu', hv'⟩ := zeroOneThree r u v hu hv
                refine ih [] (s3 :: s2 :: s2 :: r) (v ++ [s0, s0, s0]) (u ++ [s3, s1, s0]) (t + 5)
                  (by simp at hk ⊢; omega) (by omega) (follow he 5 rfl) p' q'
                  (by simp)
                  (by intro a b; cases a <;> simp) (by intro a b; cases a <;> simp)
                  (by simp [sv.1, sv.2]) (by simp [su.1, su.2]) hu' hv'
              | cons a l =>
                cases a with
                | s0 =>
                  obtain ⟨hu', hv'⟩ := zeroOneThree r u v hu hv
                  refine ih l (s3 :: s2 :: s2 :: r) (v ++ [s0, s0, s0]) (u ++ [s3, s1, s0]) (t + 5)
                    (by simp at hk ⊢; omega) (by omega) (follow he 5 rfl) p' q'
                    (by simpa using h2w)
                    (tailSafe (tailSafe (tailSafe h34))) (tailSafe (tailSafe (tailSafe h44)))
                    (by simp [sv.1, sv.2]) (by simp [su.1, su.2]) hu' hv'
                | s1 =>
                  -- The first B1 returns via B0 and A4, as in @koganei's
                  -- board observation. The second B1 sees 3 on its right.
                  obtain ⟨m, hm, em⟩ := hv (s0 :: s0 :: s4 :: l) (t + 8) (follow he 8 rfl)
                  refine ⟨m, by omega, _, ⟨p', q', ?_, ?_⟩, em⟩
                  · simp [sv.1] <;> simpa using h2w
                  · apply prependSafe _ _ sv.2 (by simp [List.headD])
                    apply consSafe (by simp)
                    apply consSafe (by simp)
                    apply consSafe (by simp)
                    exact (tailSafe (tailSafe (tailSafe h34)))
                | s2 =>
                  simp at h2w
                | s3 =>
                  obtain ⟨hu', hv'⟩ := threeOneThree r u v hu hv
                  refine ih l (s0 :: s2 :: s2 :: r) (v ++ [s0, s3, s1]) (u ++ [s3, s1, s3]) (t + 7)
                    (by simp at hk ⊢; omega) (by omega) (follow he 7 rfl) p' q'
                    (by simpa using h2w)
                    (tailSafe (tailSafe (tailSafe h34))) (tailSafe (tailSafe (tailSafe h44)))
                    (by simp [sv.1, sv.2]) (by simp [su.1, su.2]) hu' hv'
                | s4 =>
                  exact False.elim (alert l u v q)
            | s2 =>
              simp at h2w
            | s3 =>
              obtain ⟨m, hm, em⟩ := hv (s1 :: s0 :: l) (t + 4) (follow he 4 rfl)
              refine ⟨m, by omega, _, ⟨p', q', ?_, ?_⟩, em⟩
              · simp [sv.1] <;> simpa using h2w
              · apply prependSafe _ _ sv.2 (by simp [List.headD])
                apply consSafe (by simp)
                apply consSafe (by simp)
                exact (tailSafe (tailSafe h34))
            | s4 =>
              exact False.elim (h34 [] l rfl)
        | s4 =>
          cases l with
          | nil =>
            obtain ⟨hu', hv'⟩ := zeroFour r u v hu hv
            refine ih [] (s3 :: s2 :: r) (u ++ [s0, s0]) (v ++ [s1, s0]) (t + 2)
              (by simp at hk ⊢; omega) (by omega) (follow he 2 rfl) p' q'
              (by simp)
              (by intro a b; cases a <;> simp) (by intro a b; cases a <;> simp)
              (by simp [su.1, su.2]) (by simp [sv.1, sv.2]) hu' hv'
          | cons a l =>
            cases a with
            | s0 =>
              obtain ⟨hu', hv'⟩ := zeroFour r u v hu hv
              refine ih l (s3 :: s2 :: r) (u ++ [s0, s0]) (v ++ [s1, s0]) (t + 2)
                (by simp at hk ⊢; omega) (by omega) (follow he 2 rfl) p' q'
                (by simpa using h2w)
                (tailSafe (tailSafe h34)) (tailSafe (tailSafe h44))
                (by simp [su.1, su.2]) (by simp [sv.1, sv.2]) hu' hv'
            | s1 =>
              obtain ⟨m, hm, em⟩ := hu (s0 :: s4 :: l) (t + 3) (follow he 3 rfl)
              refine ⟨m, by omega, _, ⟨p', q', ?_, ?_⟩, em⟩
              · simp [su.1] <;> simpa using h2w
              · apply prependSafe _ _ su.2 (by simp [List.headD])
                apply consSafe (by simp)
                apply consSafe (by simp)
                exact (tailSafe (tailSafe h34))
            | s2 =>
              simp at h2w
            | s3 =>
              obtain ⟨hu', hv'⟩ := zeroThree r u v hu hv
              refine ih l (s0 :: s2 :: r) (u ++ [s3, s1]) (v ++ [s1, s3]) (t + 4)
                (by simp at hk ⊢; omega) (by omega) (follow he 4 rfl) p' q'
                (by simpa using h2w)
                (tailSafe (tailSafe h34)) (tailSafe (tailSafe h44))
                (by simp [su.1, su.2]) (by simp [sv.1, sv.2]) hu' hv'
            | s4 =>
              exact False.elim (h44 [] l rfl)

  -- On the two fresh zeros, A0, B0 and A1 start the scan with 22.
  obtain ⟨p, q, no2, h34⟩ := h₀
  refine scan (w₀.length + 1) w₀ [s2] [s3, s0] [s3, s1, s3] (n + 3)
    (Nat.lt_succ_self _) (by omega) (follow hn 3 rfl) p q no2 h34 (adj w₀ p)
    (by simp) (by simp) ?_ ?_
  · intro l j h
    exact ⟨j + 2, Nat.le_add_right _ _, follow h 2 rfl⟩
  · intro l j h
    exact ⟨j + 4, Nat.le_add_right _ _, follow h 4 rfl⟩

end OMA.R_bb25_peacemaker_R1
