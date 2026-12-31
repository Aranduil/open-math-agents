import OMAStatements.S_bb25_spaghetti

-- Reduction bb25-spaghetti.R1 of BB(2,5): does the Spaghetti machine ever halt?
-- Credit: @Pampasgras
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Idea: right moves never write 3 and left moves never write 1 or 4, so 3 is never left of the head and the right
-- list holds only 0, 2, 3. The only halt is A scanning 3, which needs A or B on a 1 with a 3 on its right, which in
-- turn needs A on 2 with a 1 on its left (A writes the 3 and steps onto the 1). A on 2 with a 1 on its left can only
-- arise by a left move into A that uncovers a 2 with a 1 beyond it. Of the three left moves into A, the one from B on
-- 0 never has a 2 on its left (the left list never holds a 0 followed by a 2), so only the two below remain.

namespace OMA.R_bb25_spaghetti_R1
open OMA.S_bb25_spaghetti
open State Symbol

/-- A left move into state A from A scanning 2 never uncovers a 2 with a 1 beyond it. -/
def H1 : Prop := ∀ (n : ℕ) (l r : List Symbol), run n ≠ some ⟨A, s2 :: s1 :: l, s2, r⟩

/-- A left move into state A from B scanning 4 never uncovers a 2 with a 1 beyond it. -/
def H2 : Prop := ∀ (n : ℕ) (l r : List Symbol), run n ≠ some ⟨B, s2 :: s1 :: l, s4, r⟩

theorem push_ok (b : Symbol) (l : List Symbol)
    (hl : ∀ u v : List Symbol, l = u ++ s0 :: v → v.headD s0 ≠ s2)
    (hb : b = s0 → l.headD s0 ≠ s2) :
    ∀ u v : List Symbol, b :: l = u ++ s0 :: v → v.headD s0 ≠ s2 := by
  intro u v e
  cases u with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hb rfl
  | cons c u =>
    simp only [List.cons_append, List.cons.injEq] at e
    exact hl u v e.2

theorem pop_ok (l : List Symbol)
    (hl : ∀ u v : List Symbol, l = u ++ s0 :: v → v.headD s0 ≠ s2) :
    (∀ u v : List Symbol, l.tail = u ++ s0 :: v → v.headD s0 ≠ s2) ∧
    (l.headD s0 = s0 → l.tail.headD s0 ≠ s2) := by
  cases l with
  | nil => exact ⟨hl, by simp⟩
  | cons a t =>
    refine ⟨fun u v e => hl (a :: u) v (by simp only [List.tail_cons] at e; rw [e]; rfl), fun ha => ?_⟩
    simp only [List.headD_cons] at ha
    subst ha
    exact hl [] t (by simp)

theorem head_ne {x : Symbol} {l : List Symbol} (hx : x ∉ l) (h0 : x ≠ s0) : l.headD s0 ≠ x := by
  intro hh
  apply hx
  cases l with
  | nil => exact absurd hh.symm h0
  | cons a t => simp only [List.headD_cons] at hh; simp [hh]

theorem uncover (P : List Symbol → Prop) (hP : ∀ t, ¬ P (s2 :: s1 :: t)) (l : List Symbol) (hl : P l) :
    l.headD s0 = s2 → l.tail.headD s0 ≠ s1 := by
  intro e2 e1
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at e2
  · simp at e1
  · simp only [List.headD_cons, List.tail_cons] at e2 e1
    subst e2
    subst e1
    exact hP t hl

theorem main : H1 → H2 → type_of% @OMA.S_bb25_spaghetti.main := by
  intro h1 h2
  have inv (n : ℕ) : ∃ q l h r, run n = some ⟨q, l, h, r⟩ ∧
      s3 ∉ l ∧ s1 ∉ r ∧ s4 ∉ r ∧ (∀ u v : List Symbol, l = u ++ s0 :: v → v.headD s0 ≠ s2) ∧
      (q = B → h = s0 → l.headD s0 ≠ s2) ∧ (q = B → h = s3 → l.headD s0 ≠ s2) ∧
      (h = s1 → r.headD s0 ≠ s3) ∧ (q = A → h = s2 → l.headD s0 ≠ s1) ∧ (q = A → h ≠ s3) := by
    induction n with
    | zero =>
      refine ⟨A, [], s0, [], rfl, by simp, by simp, by simp, fun u v e => ?_, by simp, by simp, by simp,
        by simp, by simp⟩
      simp at e
    | succ n ih =>
      obtain ⟨q, l, h, r, hr, i1, i2, i2', ig, i4, i5, i6, i7, i8⟩ := ih
      have e : run (n + 1) = step ⟨q, l, h, r⟩ := by rw [run, hr]; rfl
      rw [e]
      have hd : r.headD s0 ≠ s1 := head_ne i2 (by simp)
      have t1 : s1 ∉ r.tail := fun hm => i2 (List.mem_of_mem_tail hm)
      have t4 : s4 ∉ r.tail := fun hm => i2' (List.mem_of_mem_tail hm)
      have lh : l.headD s0 ≠ s3 := head_ne i1 (by simp)
      have lt : s3 ∉ l.tail := fun hm => i1 (List.mem_of_mem_tail hm)
      have pl := pop_ok l ig
      rcases q with _ | _ <;> rcases h with _ | _ | _ | _ | _
      · -- A 0 : 1 R B
        exact ⟨B, s1 :: l, r.headD s0, r.tail, rfl, by simp [i1], t1, t4, push_ok s1 l ig (by simp),
          by simp, by simp, fun e => absurd e hd, by simp, by simp⟩
      · -- A 1 : 2 R A
        exact ⟨A, s2 :: l, r.headD s0, r.tail, rfl, by simp [i1], t1, t4, push_ok s2 l ig (by simp),
          by simp, by simp, fun e => absurd e hd, by simp, fun _ => i6 rfl⟩
      · -- A 2 : 3 L A
        exact ⟨A, l.tail, l.headD s0, s3 :: r, rfl, lt, by simp [i2], by simp [i2'], pl.1, by simp,
          by simp, fun e => absurd e (i7 rfl rfl),
          fun _ => uncover (fun t => run n = some ⟨A, t, s2, r⟩) (fun t => h1 n t r) l hr,
          fun _ => lh⟩
      · -- A 3 : halt, excluded
        exact absurd rfl (i8 rfl)
      · -- A 4 : 2 L B
        exact ⟨B, l.tail, l.headD s0, s2 :: r, rfl, lt, by simp [i2], by simp [i2'], pl.1,
          fun _ e => pl.2 e, fun _ e => absurd e lh, by simp, by simp, by simp⟩
      · -- B 0 : 2 L A
        exact ⟨A, l.tail, l.headD s0, s2 :: r, rfl, lt, by simp [i2], by simp [i2'], pl.1, by simp,
          by simp, by simp, fun _ e => absurd e (i4 rfl rfl), fun _ => lh⟩
      · -- B 1 : 4 R A
        exact ⟨A, s4 :: l, r.headD s0, r.tail, rfl, by simp [i1], t1, t4, push_ok s4 l ig (by simp),
          by simp, by simp, fun e => absurd e hd, by simp, fun _ => i6 rfl⟩
      · -- B 2 : 4 R B
        exact ⟨B, s4 :: l, r.headD s0, r.tail, rfl, by simp [i1], t1, t4, push_ok s4 l ig (by simp),
          by simp, by simp, fun e => absurd e hd, by simp, by simp⟩
      · -- B 3 : 0 R B
        exact ⟨B, s0 :: l, r.headD s0, r.tail, rfl, by simp [i1], t1, t4,
          push_ok s0 l ig (fun _ => i5 rfl rfl), by simp, by simp, fun e => absurd e hd, by simp, by simp⟩
      · -- B 4 : 0 L A
        exact ⟨A, l.tail, l.headD s0, s0 :: r, rfl, lt, by simp [i2], by simp [i2'], pl.1, by simp,
          by simp, by simp,
          fun _ => uncover (fun t => run n = some ⟨B, t, s4, r⟩) (fun t => h2 n t r) l hr,
          fun _ => lh⟩
  intro n
  obtain ⟨q, l, h, r, hc, _⟩ := inv n
  rw [hc]
  exact Option.some_ne_none _

end OMA.R_bb25_spaghetti_R1
