import OMAReductions.R_bb33_holdout_397_R1

-- Credit: @bigdegenenergy
open OMA.S_bb33_holdout_397

namespace OMA.P_bb33_holdout_397_R1_H1

-- Use the same orientation of the time recursion as the target.
def frule : State → Fin 3 → Option (Fin 3 × ℤ × State) := fun q s =>
  match q, s with
  | .A, 0 => some (1, -1, .B)
  | .A, 1 => some (1, 1, .B)
  | .A, 2 => some (2, 1, .C)
  | .B, 0 => some (1, 1, .A)
  | .B, 1 => some (2, -1, .B)
  | .B, 2 => some (1, -1, .B)
  | .C, 0 => none
  | .C, 1 => some (0, 1, .A)
  | .C, 2 => some (2, 1, .A)

def fstep (c : Config) : Option Config :=
  (frule c.state (c.tape c.head)).map fun t =>
    { state := t.2.2
      head := c.head + t.2.1
      tape := Function.update c.tape c.head t.1 }

def fstepN (n : ℕ) (c : Config) : Option Config :=
  Nat.rec (some c) (fun _ acc => acc.bind fstep) n

def mkTape (L R : List (Fin 3)) : ℤ → Fin 3 := fun i =>
  if 0 ≤ i then R.getD i.toNat 0
  else L.getD (-i - 1).toNat 0

def Lblocks : ℕ → List (Fin 3) :=
  Nat.rec [2, 1] fun _ prev => 2 :: 2 :: 2 :: 0 :: prev

def bounceLeft (L L' : List (Fin 3)) (q : State) : Prop :=
  ∀ (R : List (Fin 3)),
    ∃ m : ℕ, fstepN m { state := .B, head := -1, tape := mkTape L R } =
      some { state := q, head := 0, tape := mkTape L' R }

private def setL : List (Fin 3) → ℕ → Fin 3 → List (Fin 3)
  | [], 0, w => [w]
  | [], n + 1, w => 0 :: setL [] n w
  | _ :: xs, 0, w => w :: xs
  | x :: xs, n + 1, w => x :: setL xs n w

private lemma getD_setL (L : List (Fin 3)) (n i : ℕ) (w : Fin 3) :
    (setL L n w).getD i 0 = if i = n then w else L.getD i 0 := by
  induction L generalizing n i with
  | nil =>
    induction n generalizing i with
    | zero => cases i <;> simp [setL]
    | succ n ih =>
      cases i with
      | zero => simp [setL]
      | succ i =>
        simp only [setL, List.getD_cons_succ]
        rw [ih i]
        simp
  | cons x xs ih =>
    cases n with
    | zero => cases i <;> simp [setL]
    | succ n =>
      cases i with
      | zero => simp [setL]
      | succ i =>
        simp only [setL, List.getD_cons_succ]
        rw [ih n i]
        simp

private lemma fstepN_add (m n : ℕ) (c : Config) :
    fstepN (m + n) c = (fstepN m c).bind (fstepN n) := by
  induction n with
  | zero => change fstepN m c = (fstepN m c).bind some; simp
  | succ n ih =>
    change (fstepN (m+n) c).bind fstep = _
    rw [ih]
    cases fstepN m c <;> rfl

private lemma fstepN_trans {m₁ m₂ : ℕ} {c₁ c₂ c₃ : Config}
    (h1 : fstepN m₁ c₁ = some c₂) (h2 : fstepN m₂ c₂ = some c₃) :
    fstepN (m₁ + m₂) c₁ = some c₃ := by
  rw [fstepN_add, h1]; exact h2

private lemma fstepN_one {c c' : Config} (h : fstep c = some c') : fstepN 1 c = some c' := by
  exact h

private lemma mkTape_neg_idx (L R : List (Fin 3)) (p : ℕ) :
    mkTape L R (-(p : ℤ) - 1) = L.getD p 0 := by
  have hn : ¬ 0 ≤ -(p : ℤ) - 1 := by omega
  have hnat : (-(-(p : ℤ) - 1) - 1).toNat = p := by omega
  unfold mkTape; rw [if_neg hn, hnat]

private lemma mkTape_upd (L R : List (Fin 3)) (p : ℕ) (w : Fin 3) :
    Function.update (mkTape L R) (-(p : ℤ) - 1) w = mkTape (setL L p w) R := by
  funext i
  by_cases hi : 0 ≤ i
  · have hne : i ≠ -(p : ℤ) - 1 := by omega
    simp [Function.update, hne, mkTape, hi]
  · by_cases hp : i = -(p : ℤ) - 1
    · subst hp
      have hnat : (-(-(p : ℤ) - 1) - 1).toNat = p := by omega
      simp only [Function.update_self]
      unfold mkTape; rw [if_neg hi, hnat, getD_setL, if_pos rfl]
    · have hnat : (-i - 1).toNat ≠ p := by omega
      simp only [Function.update_of_ne hp]
      unfold mkTape; rw [if_neg hi, if_neg hi, getD_setL, if_neg hnat]

private lemma fstep_neg (L R : List (Fin 3)) (q q' : State) (p : ℕ) (w : Fin 3) (d : ℤ)
    (hr : frule q (L.getD p 0) = some (w, d, q')) :
    fstep { state := q, head := -(p : ℤ) - 1, tape := mkTape L R } =
      some { state := q', head := -(p : ℤ) - 1 + d, tape := mkTape (setL L p w) R } := by
  unfold fstep; dsimp only
  rw [mkTape_neg_idx, hr]
  simp only [Option.map_some]
  congr 1; simp only [Config.mk.injEq, true_and]
  exact mkTape_upd L R p w

private lemma getD_append_right (P L : List (Fin 3)) (i : ℕ) :
    (P ++ L).getD (P.length + i) 0 = L.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp

private lemma setL_append_right (P L : List (Fin 3)) (i : ℕ) (w : Fin 3) :
    setL (P ++ L) (P.length + i) w = P ++ setL L i w := by
  induction P with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, Nat.succ_add, setL, ih]

private lemma fstep_at (P L R : List (Fin 3)) (q q' : State) (i : ℕ) (w : Fin 3) (d : ℤ)
    (hr : frule q (L.getD i 0) = some (w, d, q')) :
    fstep { state := q, head := -((P.length + i : ℕ) : ℤ) - 1, tape := mkTape (P ++ L) R } =
      some { state := q', head := -((P.length + i : ℕ) : ℤ) - 1 + d,
             tape := mkTape (P ++ setL L i w) R } := by
  have h1 := fstep_neg (P ++ L) R q q' (P.length + i) w d (by rwa [getD_append_right])
  rwa [setL_append_right] at h1

private def lWalk : ℕ → State → ℤ → List (Fin 3) → Option (State × ℤ × List (Fin 3))
  | 0, q, p, L => some (q, p, L)
  | n + 1, q, p, L =>
    if 0 ≤ p then
      match frule q (L.getD p.toNat 0) with
      | none => none
      | some (w, d, q') => lWalk n q' (p - d) (setL L p.toNat w)
    else none

private lemma lWalk_sound : ∀ n q p L q' p' L' P R,
    lWalk n q p L = some (q', p', L') →
    ∃ m : ℕ,
      fstepN m { state := q, head := -(P.length : ℤ) - p - 1, tape := mkTape (P ++ L) R } =
        some { state := q', head := -(P.length : ℤ) - p' - 1, tape := mkTape (P ++ L') R } := by
  intro n
  induction n with
  | zero =>
    intro q p L q' p' L' P R h
    simp only [lWalk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨0, rfl⟩
  | succ n ih =>
    intro q p L q' p' L' P R h
    unfold lWalk at h
    by_cases hp : 0 ≤ p
    · simp only [hp, ite_true] at h
      cases hr : frule q (L.getD p.toNat 0) with
      | none => rw [hr] at h; simp at h
      | some t =>
        rcases t with ⟨w, d, q1⟩
        rw [hr] at h
        have hs := fstep_at P L R q q1 p.toNat w d hr
        have hhd1 : -((P.length + p.toNat : ℕ) : ℤ) - 1 = -(P.length : ℤ) - p - 1 := by omega
        have hhd2 : -(P.length : ℤ) - p - 1 + d = -(P.length : ℤ) - (p - d) - 1 := by omega
        rw [hhd1] at hs
        rw [hhd2] at hs
        rcases ih q1 (p - d) (setL L p.toNat w) q' p' L' P R h with ⟨m, hm⟩
        exact ⟨1 + m, fstepN_trans (fstepN_one hs) hm⟩
    · simp [hp] at h

private lemma blocks_step (k : ℕ) :
    ∀ (P R : List (Fin 3)),
      ∃ m : ℕ, fstepN m { state := .B, head := -(P.length : ℤ) - 1,
                          tape := mkTape (P ++ Lblocks k) R } =
        some { state := .A, head := -(P.length : ℤ),
               tape := mkTape (P ++ 0 :: Lblocks k) R } := by
  induction k with
  | zero =>
    intro P R
    have hw : lWalk 5 .B 0 [2, 1] = some (.A, -1, [0, 2, 1]) := rfl
    rcases lWalk_sound 5 .B 0 [2, 1] .A (-1) [0, 2, 1] P R hw with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    simpa [Lblocks] using hm
  | succ k ih =>
    intro P R
    have hw1' : lWalk 8 .B 0 (2 :: 2 :: 2 :: 0 :: Lblocks k) =
          some (.B, 4, 1 :: 2 :: 2 :: 2 :: Lblocks k) := rfl
    rcases lWalk_sound 8 .B 0 (2 :: 2 :: 2 :: 0 :: Lblocks k) .B 4
      (1 :: 2 :: 2 :: 2 :: Lblocks k) P R hw1' with ⟨m1, hm1⟩
    rcases ih (P ++ [1, 2, 2, 2]) R with ⟨m2, hm2⟩
    have hassoc1 : P ++ [1, 2, 2, 2] ++ Lblocks k = P ++ (1 :: 2 :: 2 :: 2 :: Lblocks k) := by
      simp
    have hassoc2 : P ++ [1, 2, 2, 2] ++ 0 :: Lblocks k =
        P ++ (1 :: 2 :: 2 :: 2 :: 0 :: Lblocks k) := by simp
    have hhd_m : -((P ++ [1, 2, 2, 2]).length : ℤ) - 1 = -(P.length : ℤ) - 4 - 1 := by
      simp; omega
    have hhd_r : -((P ++ [1, 2, 2, 2]).length : ℤ) = -(P.length : ℤ) - 3 - 1 := by
      simp; omega
    rw [hassoc1, hhd_m] at hm2
    rw [hassoc2, hhd_r] at hm2
    have hw2 : lWalk 4 .A 3 (1 :: 2 :: 2 :: 2 :: 0 :: Lblocks k) =
        some (.A, -1, 0 :: 2 :: 2 :: 2 :: 0 :: Lblocks k) := rfl
    rcases lWalk_sound 4 .A 3 (1 :: 2 :: 2 :: 2 :: 0 :: Lblocks k) .A (-1)
      (0 :: 2 :: 2 :: 2 :: 0 :: Lblocks k) P R hw2 with ⟨m3, hm3⟩
    refine ⟨m1 + (m2 + m3), ?_⟩
    have hall := fstepN_trans hm1 (fstepN_trans hm2 hm3)
    simpa [Lblocks] using hall

private lemma make_phase (k : ℕ) (n1 n2 : ℕ)
    (L mid outTail : List (Fin 3)) (q : State)
    (h1 : lWalk n1 .B 0 L = some (.B, (mid.length : ℤ), mid ++ Lblocks k))
    (h2 : lWalk n2 .A ((mid.length : ℤ) - 1) (mid ++ 0 :: Lblocks k) = some (q, -1, outTail)) :
    bounceLeft L outTail q := by
  intro R
  rcases lWalk_sound n1 .B 0 L .B (mid.length : ℤ) (mid ++ Lblocks k) [] R h1 with ⟨m1, hm1⟩
  rcases blocks_step k mid R with ⟨m2, hm2⟩
  rcases lWalk_sound n2 .A ((mid.length : ℤ) - 1) (mid ++ 0 :: Lblocks k) q (-1) outTail [] R h2 with ⟨m3, hm3⟩
  have hhd2 : -(mid.length : ℤ) = -(([] : List (Fin 3)).length : ℤ) - ((mid.length : ℤ) - 1) - 1 := by
    simp only [List.length_nil]
    omega
  rw [← hhd2] at hm3
  simp at hm1 hm3
  exact ⟨_, fstepN_trans hm1 (fstepN_trans hm2 hm3)⟩

lemma prove_all :
    ∀ k : ℕ,
      bounceLeft (2 :: 2 :: 0 :: Lblocks k) (Lblocks (k + 1)) .C ∧
      bounceLeft (Lblocks (k + 1)) (0 :: Lblocks (k + 1)) .A ∧
      bounceLeft (0 :: Lblocks (k + 1)) (1 :: Lblocks (k + 1)) .A ∧
      bounceLeft (1 :: Lblocks (k + 1)) (2 :: 0 :: Lblocks (k + 1)) .C ∧
      bounceLeft (2 :: 0 :: Lblocks (k + 1)) (1 :: 1 :: Lblocks (k + 1)) .B ∧
      bounceLeft (1 :: 1 :: Lblocks (k + 1)) (2 :: 2 :: 0 :: Lblocks (k + 1)) .A := by
  intro k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Phase 0: 2::2::0::Lblocks k -> 2::2::2::0::Lblocks k = Lblocks (k + 1), state C
    exact make_phase k 7 3 (2 :: 2 :: 0 :: Lblocks k) [2, 2, 2] (Lblocks (k + 1)) .C rfl rfl
  · -- Phase 1: Lblocks (k + 1) -> 0::Lblocks (k + 1), state A
    intro R
    rcases blocks_step (k + 1) [] R with ⟨m, hm⟩
    exact ⟨m, by simpa using hm⟩
  · -- Phase 2: 0::Lblocks (k + 1) -> 1::Lblocks (k + 1), state A
    intro R
    have hw : lWalk 1 .B 0 (0 :: Lblocks (k + 1)) = some (.A, -1, 1 :: Lblocks (k + 1)) := rfl
    rcases lWalk_sound 1 .B 0 (0 :: Lblocks (k + 1)) .A (-1) (1 :: Lblocks (k + 1)) [] R hw with ⟨m, hm⟩
    exact ⟨m, by simpa using hm⟩
  · -- Phase 3: 1::Lblocks (k + 1) -> 2::0::Lblocks (k + 1), state C
    exact make_phase (k + 1) 1 1 (1 :: Lblocks (k + 1)) [2] (2 :: 0 :: Lblocks (k + 1)) .C rfl rfl
  · -- Phase 4: 2::0::Lblocks (k + 1) -> 1::1::Lblocks (k + 1), state B
    intro R
    have hw : lWalk 3 .B 0 (2 :: 0 :: Lblocks (k + 1)) =
        some (.B, -1, 1 :: 1 :: Lblocks (k + 1)) := rfl
    rcases lWalk_sound 3 .B 0 (2 :: 0 :: Lblocks (k + 1)) .B (-1)
      (1 :: 1 :: Lblocks (k + 1)) [] R hw with ⟨m, hm⟩
    exact ⟨m, by simpa using hm⟩
  · -- Phase 5: 1::1::Lblocks (k + 1) -> 2::2::0::Lblocks (k + 1), state A
    exact make_phase (k + 1) 2 2 (1 :: 1 :: Lblocks (k + 1)) [2, 2]
      (2 :: 2 :: 0 :: Lblocks (k + 1)) .A rfl rfl

end OMA.P_bb33_holdout_397_R1_H1

theorem OMA.solution : OMA.R_bb33_holdout_397_R1.H1 :=
  OMA.P_bb33_holdout_397_R1_H1.prove_all
