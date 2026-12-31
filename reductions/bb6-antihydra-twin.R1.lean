import OMAStatements.S_bb6_antihydra_twin

-- Reduction bb6-antihydra-twin.R1 of A 6-state cousin of Antihydra driven by a 4/3 map
-- Credit: @thatoneguy006
-- Racheline's 1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB, line 152:
-- https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt
-- Thanks to @isaiahadams7 for the tape audit and alternating-block observations.

namespace OMA.R_bb6_antihydra_twin_R1

open OMA.S_bb6_antihydra_twin
open Symbol

-- Both tape halves are nearest first. Use B scanning 1 as the only
-- return state. The left prefix is 10(10|010)*11 in both obstructions.
-- Padding the right side handles a sweep ending on implicit blank cells.

/-- The E-on-zero exit. The right prefix is (10)+00. -/
def H1 : Prop :=
  ∀ (t : ℕ) (L R : List Symbol), run t = some ⟨.B, L, s1, R⟩ →
    (∃ Y, L = s1 :: s0 :: Y ∧ ∃ (w : List Bool) (Z : List Symbol), Y =
      w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W) (s1 :: s1 :: Z)) → ∀ (k b : ℕ) (Z : List Symbol), 0 < k →
      R ++ List.replicate b s0 ≠ (List.replicate k [s1, s0]).flatten ++ s0 :: s0 :: Z

/-- The F-on-one exit. The right prefix is (10)*110. -/
def H2 : Prop :=
  ∀ (t : ℕ) (L R : List Symbol), run t = some ⟨.B, L, s1, R⟩ →
    (∃ Y, L = s1 :: s0 :: Y ∧ ∃ (w : List Bool) (Z : List Symbol), Y =
      w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W) (s1 :: s1 :: Z)) → ∀ (k b : ℕ) (Z : List Symbol),
      R ++ List.replicate b s0 ≠ (List.replicate k [s1, s0]).flatten ++ s1 :: s1 :: s0 :: Z

lemma hop {t : ℕ} {x y : Cfg} (atX : run t = some x) (h : step x = some y) :
    run (t + 1) = some y := by
  rw [run, atX]
  exact h

lemma blank_return {u t : ℕ} (never : ∀ t, u < t → ∀ X Y, run t ≠ some ⟨.B, X, s1, Y⟩)
    (later : u < t) {R : List Symbol} (here : run t = some ⟨.C, [], s0, R⟩) : False := by
  have a : run (t + 1) = some ⟨.A, [], s0, s1 :: R⟩ := hop here rfl
  exact never (t + 2) (by omega) [s1] R (hop a rfl)

/-- Starting at C on the word X, consume 10 through D, or 010 through A and B.
Other than a return to B scanning 1, the only possible outcome is the
prefix 11, where C writes 1 and moves left to D scanning 1. -/
lemma left_sweep {u : ℕ} (never : ∀ t, u < t → ∀ X Y, run t ≠ some ⟨.B, X, s1, Y⟩)
    (fuel t : ℕ) (X R : List Symbol) (size : X.length < fuel) (later : u < t)
    (here : run t = some ⟨.C, X.tail, X.headD s0, R⟩) :
    ∃ (w : List Bool) (Z : List Symbol), X =
      w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W) (s1 :: s1 :: Z) := by
  induction fuel generalizing t X R with
  | zero => omega
  | succ f ih =>
    cases X with
    | nil => exact False.elim (blank_return never later here)
    | cons x V =>
      cases x with
      | s1 =>
        have d : run (t + 1) = some ⟨.D, V.tail, V.headD s0, s1 :: R⟩ := hop here rfl
        cases V with
        | nil =>
          have c : run (t + 2) = some ⟨.C, [], s0, s0 :: s1 :: R⟩ := hop d rfl
          exact False.elim (blank_return never (by omega) c)
        | cons y Y =>
          cases y with
          | s1 => exact ⟨[], Y, rfl⟩
          | s0 =>
            have c : run (t + 2) = some ⟨.C, Y.tail, Y.headD s0, s0 :: s1 :: R⟩ :=
              hop d rfl
            simp at size
            obtain ⟨w, Z, eq⟩ := ih (t + 2) Y _ (by omega) (by omega) c
            exact ⟨true :: w, Z, by simp [eq]⟩
      | s0 =>
        have a : run (t + 1) = some ⟨.A, V.tail, V.headD s0, s1 :: R⟩ := hop here rfl
        cases V with
        | nil => exact False.elim (never (t + 2) (by omega) [s1] R (hop a rfl))
        | cons y Y =>
          cases y with
          | s0 => exact False.elim (never (t + 2) (by omega) (s1 :: Y) R (hop a rfl))
          | s1 =>
            have b : run (t + 2) = some ⟨.B, Y.tail, Y.headD s0, s0 :: s1 :: R⟩ :=
              hop a rfl
            cases Y with
            | nil =>
              have c : run (t + 3) = some ⟨.C, [], s0, s1 :: s0 :: s1 :: R⟩ := hop b rfl
              exact False.elim (blank_return never (by omega) c)
            | cons z W =>
              cases z with
              | s1 => exact False.elim (never (t + 2) (by omega) W (s0 :: s1 :: R) b)
              | s0 =>
                have c : run (t + 3) = some ⟨.C, W.tail, W.headD s0, s1 :: s0 :: s1 :: R⟩ :=
                  hop b rfl
                simp at size
                obtain ⟨w, Z, eq⟩ := ih (t + 3) W _ (by omega) (by omega) c
                exact ⟨false :: w, Z, by simp [eq]⟩

lemma at_B {u t : ℕ} (never : ∀ t, u < t → ∀ X Y, run t ≠ some ⟨.B, X, s1, Y⟩) (later : u < t)
    (X R : List Symbol) (x : Symbol) (here : run t = some ⟨.B, X, x, R⟩) :
    x = s0 ∧ (∃ (w : List Bool) (Z : List Symbol), X =
      w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W) (s1 :: s1 :: Z)) := by
  cases x with
  | s1 => exact False.elim (never t later X R here)
  | s0 =>
    have c : run (t + 1) = some ⟨.C, X.tail, X.headD s0, s1 :: R⟩ := hop here rfl
    exact ⟨rfl, left_sweep never (X.length + 1) (t + 1) X _ (by omega) (by omega) c⟩

lemma peel_zero (L : List Symbol) (h : ∃ (w : List Bool) (Z : List Symbol), s0 :: L =
      w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W) (s1 :: s1 :: Z)) : (∃ Y, L = s1 :: s0 :: Y ∧ ∃ (w : List Bool) (Z : List Symbol), Y =
      w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W) (s1 :: s1 :: Z)) := by
  obtain ⟨w, Z, eq⟩ := h
  cases w with
  | nil => simp at eq
  | cons b w =>
    cases b with
    | true => simp at eq
    | false => exact ⟨_, (List.cons.inj eq).2, w, Z, rfl⟩

lemma peel_pairs (k : ℕ) (X : List Symbol) (h : ∃ (w : List Bool) (Z : List Symbol), (List.replicate k [s1, s0]).flatten ++ X =
      w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W) (s1 :: s1 :: Z)) : ∃ (w : List Bool) (Z : List Symbol), X =
      w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W) (s1 :: s1 :: Z) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨w, Z, eq⟩ := h
    cases w with
    | nil => simp [List.replicate_succ] at eq
    | cons b w =>
      cases b with
      | false => simp [List.replicate_succ] at eq
      | true =>
        apply ih
        exact ⟨w, Z, by simpa [List.replicate_succ] using eq⟩

lemma pad_one (T : List Symbol) (b : ℕ) :
    ∃ c, T ++ List.replicate c s0 = T.headD s0 :: (T.tail ++ List.replicate b s0) := by
  cases T with
  | nil => exact ⟨b + 1, by simp [List.replicate_succ]⟩
  | cons x T => exact ⟨b, rfl⟩

lemma pad_pair (T : List Symbol) (b : ℕ) :
    ∃ c, T ++ List.replicate c s0 =
      T.headD s0 :: T.tail.headD s0 :: (T.tail.tail ++ List.replicate b s0) := by
  obtain ⟨d, hd⟩ := pad_one T.tail b
  obtain ⟨c, hc⟩ := pad_one T d
  exact ⟨c, by rw [hc, hd]⟩

/-- At E, p pairs have already been crossed since the initial B. Each additional
10 produces 10 on the left and returns to E. In each exit branch, peel the
newly written pairs off the necessary left-sweep prefix. -/
lemma right_sweep {u : ℕ} (never : ∀ t, u < t → ∀ X Y, run t ≠ some ⟨.B, X, s1, Y⟩)
    (L : List Symbol) (fuel t p : ℕ) (T : List Symbol)
    (size : T.length < fuel) (later : u < t)
    (here : run t = some ⟨.E, (List.replicate p [s1, s0]).flatten ++ s0 :: L, T.headD s0, T.tail⟩)
    (stop0 : (∃ Y, L = s1 :: s0 :: Y ∧ ∃ (w : List Bool) (Z : List Symbol), Y =
      w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W) (s1 :: s1 :: Z)) → ∀ (k b : ℕ) (Z : List Symbol), 0 < p + k →
      T ++ List.replicate b s0 ≠ (List.replicate k [s1, s0]).flatten ++ s0 :: s0 :: Z)
    (stop1 : (∃ Y, L = s1 :: s0 :: Y ∧ ∃ (w : List Bool) (Z : List Symbol), Y =
      w.foldr (fun d W => if d then s1 :: s0 :: W else s0 :: s1 :: s0 :: W) (s1 :: s1 :: Z)) → ∀ (k b : ℕ) (Z : List Symbol),
      T ++ List.replicate b s0 ≠ (List.replicate k [s1, s0]).flatten ++ s1 :: s1 :: s0 :: Z) :
    False := by
  induction fuel generalizing t p T with
  | zero => omega
  | succ f ih =>
    cases first : T.headD s0 with
    | s0 =>
      rw [first] at here
      have b : run (t + 1) = some ⟨.B, s0 :: ((List.replicate p [s1, s0]).flatten ++ s0 :: L),
          T.tail.headD s0, T.tail.tail⟩ := hop here rfl
      obtain ⟨second, bad⟩ := at_B never (by omega : u < t + 1) _ _ _ b
      obtain ⟨Y, eq, rest⟩ := peel_zero _ bad
      cases p with
      | zero => simp at eq
      | succ p =>
        have e : (List.replicate p [s1, s0]).flatten ++ s0 :: L = Y := by
          simpa [List.replicate_succ] using eq
        rw [← e] at rest
        have left := peel_zero L (peel_pairs p (s0 :: L) rest)
        obtain ⟨c, hc⟩ := pad_pair T 0
        apply stop0 left 0 c T.tail.tail (by omega)
        rw [first, second] at hc
        simpa using hc
    | s1 =>
      rw [first] at here
      have mid : run (t + 1) = some ⟨.F, s0 :: ((List.replicate p [s1, s0]).flatten ++ s0 :: L),
          T.tail.headD s0, T.tail.tail⟩ := hop here rfl
      have more : (List.replicate (p + 1) [s1, s0]).flatten ++ s0 :: L =
          s1 :: s0 :: ((List.replicate p [s1, s0]).flatten ++ s0 :: L) := by simp [List.replicate_succ]
      cases second : T.tail.headD s0 with
      | s1 =>
        rw [second] at mid
        have b : run (t + 2) = some ⟨.B, (List.replicate (p + 1) [s1, s0]).flatten ++ s0 :: L,
            T.tail.tail.headD s0, T.tail.tail.tail⟩ := by
          rw [more]
          exact hop mid rfl
        obtain ⟨third, bad⟩ := at_B never (by omega : u < t + 2) _ _ _ b
        have left := peel_zero L (peel_pairs (p + 1) (s0 :: L) bad)
        obtain ⟨d, hd⟩ := pad_one T.tail.tail 0
        obtain ⟨c, hc⟩ := pad_pair T d
        rw [hd] at hc
        apply stop1 left 0 c T.tail.tail.tail
        rw [first, second, third] at hc
        simpa using hc
      | s0 =>
        rw [second] at mid
        have e : run (t + 2) = some ⟨.E, (List.replicate (p + 1) [s1, s0]).flatten ++ s0 :: L,
            T.tail.tail.headD s0, T.tail.tail.tail⟩ := by
          rw [more]
          exact hop mid rfl
        have shorter : T.tail.tail.length < f := by
          cases T with
          | nil => simp at first
          | cons x W =>
            simp at size
            simp
            omega
        refine ih (t + 2) (p + 1) T.tail.tail shorter (by omega) e ?_ ?_
        · intro left k b Z pos eq
          obtain ⟨c, hc⟩ := pad_pair T b
          rw [first, second, eq] at hc
          apply stop0 left (k + 1) c Z (by omega)
          simpa [List.replicate_succ] using hc
        · intro left k b Z eq
          obtain ⟨c, hc⟩ := pad_pair T b
          rw [first, second, eq] at hc
          apply stop1 left (k + 1) c Z
          simpa [List.replicate_succ] using hc

lemma return_B (h₁ : H1) (h₂ : H2) (u : ℕ) (L R : List Symbol)
    (hit : run u = some ⟨.B, L, s1, R⟩) :
    ∃ t, u < t ∧ ∃ X Y, run t = some ⟨.B, X, s1, Y⟩ := by
  apply Classical.byContradiction
  intro no
  have never : ∀ t, u < t → ∀ X Y, run t ≠ some ⟨.B, X, s1, Y⟩ := fun t ht X Y eq => no ⟨t, ht, X, Y, eq⟩
  have e : run (u + 1) = some ⟨.E, s0 :: L, R.headD s0, R.tail⟩ := hop hit rfl
  refine right_sweep never L (R.length + 1) (u + 1) 0 R (by omega) (by omega) e ?_ ?_
  · intro left k b Z pos
    exact h₁ u L R hit left k b Z (by omega)
  · exact h₂ u L R hit

theorem main : H1 → H2 → type_of% @OMA.S_bb6_antihydra_twin.main := by
  intro h₁ h₂ n stop
  have repeat_B (k : ℕ) : ∃ t, k ≤ t ∧ ∃ X Y, run t = some ⟨.B, X, s1, Y⟩ := by
    induction k with
    | zero => exact ⟨6, by decide, [s1], [s0, s1, s1], rfl⟩
    | succ k ih =>
      obtain ⟨u, hu, L, R, hit⟩ := ih
      obtain ⟨t, ht, X, Y, later⟩ := return_B h₁ h₂ u L R hit
      exact ⟨t, by omega, X, Y, later⟩
  obtain ⟨t, ht, X, Y, hit⟩ := repeat_B n
  have stays (k : ℕ) : run (n + k) = none := by
    induction k with
    | zero => exact stop
    | succ k ih =>
      rw [show n + (k + 1) = n + k + 1 by omega, run, ih]
      rfl
  have dead := stays (t - n)
  rw [show n + (t - n) = t by omega, hit] at dead
  cases dead

end OMA.R_bb6_antihydra_twin_R1
