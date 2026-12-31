import OMAStatements.S_oeis_a240814

-- Reduction oeis-a240814.R3 of A240814, the Hofstadter–Huber Q(2,4) sequence.
-- Credit: @thatoneguy006
-- Thanks to @sashaMSU for the centered recurrence, @Loungeless for the
-- fluctuation data, and PRs #256448 and #371924 for the total evaluator
-- and finite-prefix certificate approaches.

namespace OMA.R_oeis_a240814_R3

-- On an already safe prefix, bound the positive excursion of the two
-- centered parent values together. Neither inequality uses f k.
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (k : ℕ), 41 ≤ k →
    (∀ i, 1 ≤ i → i ≤ 4 → f i = 1) →
    (∀ i, 5 ≤ i → i < k → f i = f (i - f (i - 2)) + f (i - f (i - 4))) →
    (∀ i, 1 ≤ i → i < k → 0 < f i ∧ f i ≤ i + 1) →
    let D := fun i => 2 * (f i : ℤ) - (i : ℤ)
    8 * (D (k - f (k - 2)) + D (k - f (k - 4))) ≤ 3 * ((k : ℤ) + 8)

-- The negative excursion enters with different coefficients two and
-- four positions before the output being bounded.
def H2 : Prop :=
  ∀ (f : ℕ → ℕ) (k : ℕ), 41 ≤ k →
    (∀ i, 1 ≤ i → i ≤ 4 → f i = 1) →
    (∀ i, 5 ≤ i → i < k → f i = f (i - f (i - 2)) + f (i - f (i - 4))) →
    (∀ i, 1 ≤ i → i < k → 0 < f i ∧ f i ≤ i + 1) →
    let D := fun i => 2 * (f i : ℤ) - (i : ℤ)
    16 * (D (k - f (k - 2)) + D (k - f (k - 4))) ≥ -(5 * (k : ℤ))

-- Four applications of the centered recursion leave two old
-- deviations with negative coefficients, so positivity suffices.
lemma four_steps (a b c d e g p q r s : ℤ)
    (ha : 2 * a + b + c = 2 * (p + 3))
    (hb : 2 * b + c + d = 2 * (q + 3))
    (hc : 2 * c + d + e = 2 * (r + 3))
    (hd : 2 * d + e + g = 2 * (s + 3)) :
    16 * a = 16 * p - 8 * q - 4 * r + 6 * s + 30 - e - 3 * g := by
  omega

lemma estimate (D S : ℕ → ℤ) (k : ℕ) (hk : 47 ≤ k)
    (eqn : ∀ j, 41 ≤ j → j ≤ k → 2 * D j + D (j - 2) + D (j - 4) = 2 * (S j + 3))
    (up : ∀ j, 41 ≤ j → j ≤ k → 8 * S j ≤ 3 * ((j : ℤ) + 8))
    (lo : ∀ j, 41 ≤ j → j ≤ k → -(5 * (j : ℤ)) ≤ 16 * S j)
    (pos : ∀ j : ℕ, 2 - (j : ℤ) ≤ D j) : 32 * D k ≤ 32 * (k : ℤ) + 53 := by
  have h₁ := eqn (k - 2) (by omega) (by omega)
  have h₂ := eqn (k - 4) (by omega) (by omega)
  have h₃ := eqn (k - 6) (by omega) (by omega)
  rw [Nat.sub_sub, Nat.sub_sub] at h₁ h₂ h₃
  have formula := four_steps (D k) (D (k - 2)) (D (k - 4)) (D (k - 6))
    (D (k - 8)) (D (k - 10)) (S k) (S (k - 2)) (S (k - 4)) (S (k - 6))
    (eqn k (by omega) le_rfl) h₁ h₂ h₃
  have h₄ := up k (by omega) le_rfl
  have h₅ := lo (k - 2) (by omega) (by omega)
  have h₆ := lo (k - 4) (by omega) (by omega)
  have h₇ := up (k - 6) (by omega) (by omega)
  have h₈ := pos (k - 8)
  have h₉ := pos (k - 10)
  clear h₁ h₂ h₃
  omega

-- Use positive values in the codomain to make the recursive calls
-- strictly decrease even before proving that they avoid index zero.
lemma evaluator :
    ∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ (∀ i, i ≤ 4 → f i = 1) ∧
      ∀ i, 5 ≤ i → f i = f (i - f (i - 2)) + f (i - f (i - 4)) := by
  let g : ℕ → {v : ℕ // 0 < v} :=
    Nat.lt_wfRel.wf.fix (C := fun _ => {v : ℕ // 0 < v}) fun i prev =>
      if h : i ≤ 4 then ⟨1, by decide⟩ else
        let u := prev (i - 2) (by change i - 2 < i; omega)
        let v := prev (i - 4) (by change i - 4 < i; omega)
        let x := prev (i - u.val) (by change i - u.val < i; have := u.property; omega)
        let y := prev (i - v.val) (by change i - v.val < i; have := v.property; omega)
        ⟨x.val + y.val, Nat.add_pos_left x.property _⟩
  refine ⟨fun i => (g i).val, fun i => (g i).property, ?_, ?_⟩
  · intro i hi
    change (g i).val = 1
    unfold g
    rw [WellFounded.fix_eq, dif_pos hi]
  · intro i hi
    change (g i).val = (g (i - (g (i - 2)).val)).val + (g (i - (g (i - 4)).val)).val
    unfold g
    conv_lhs => rw [WellFounded.fix_eq]
    rw [dif_neg (by omega)]

-- Independently generated first 47 entries including the unused value
-- at zero. The certificate follows the finite-table idea of PR #371924.
set_option maxHeartbeats 800000 in
lemma initial (f : ℕ → ℕ) (pos : ∀ i, 0 < f i)
    (base : ∀ i, i ≤ 4 → f i = 1)
    (step : ∀ i, 5 ≤ i → f i = f (i - f (i - 2)) + f (i - f (i - 4))) :
    ∀ i, i < 47 → f i ≤ i + 1 := by
  let t : ℕ → ℕ := fun i =>
    [1, 1, 1, 1, 1, 2, 4, 6, 7, 7, 5, 3, 8, 9, 11, 12, 9, 9, 13, 11,
     9, 13, 16, 13, 19, 16, 11, 14, 16, 21, 22, 14, 14, 19, 17, 22, 27,
     25, 16, 20, 28, 22, 22, 26, 25, 24, 32] |>.getD i 0
  have cert : ∀ x : Fin 47,
      let i := x.val
      t i ≤ i + 1 ∧ t i = if i ≤ 4 then 1 else t (i - t (i - 2)) + t (i - t (i - 4)) := by
    unfold t
    decide
  have matchTable (i : ℕ) (hi : i < 47) : f i = t i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have h := (cert ⟨i, hi⟩).2
      change t i = if i ≤ 4 then 1 else t (i - t (i - 2)) + t (i - t (i - 4)) at h
      by_cases small : i ≤ 4
      · rw [if_pos small] at h
        exact (base i small).trans h.symm
      rw [if_neg small] at h
      have hp := pos (i - 2)
      have hq := pos (i - 4)
      rw [step i (by omega), ih (i - f (i - 2)) (by omega) (by omega),
        ih (i - f (i - 4)) (by omega) (by omega), ih (i - 2) (by omega) (by omega),
        ih (i - 4) (by omega) (by omega)]
      exact h.symm
  intro i hi
  rw [matchTable i hi]
  exact (cert ⟨i, hi⟩).1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240814.main := by
  intro up lo
  obtain ⟨f, pos, base, step⟩ := evaluator
  let D := fun i => 2 * (f i : ℤ) - (i : ℤ)
  let S := fun i => D (i - f (i - 2)) + D (i - f (i - 4))
  have safe (k : ℕ) : f k ≤ k + 1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases small : k < 47
      · exact initial f pos base step k small
      have prev (j : ℕ) (hj : j ≤ k) (i : ℕ) (_ : 1 ≤ i) (hi : i < j) :
          0 < f i ∧ f i ≤ i + 1 := ⟨pos i, ih i (hi.trans_le hj)⟩
      have eqn (j : ℕ) (h : 41 ≤ j) (hj : j ≤ k) :
          2 * D j + D (j - 2) + D (j - 4) = 2 * (S j + 3) := by
        have u := ih (j - 2) (by omega)
        have v := ih (j - 4) (by omega)
        have e := step j (by omega)
        dsimp only [S, D]
        omega
      have bound := estimate D S k (by omega) eqn
        (fun j h hj => up f j h (fun i _ => base i) (fun i hi _ => step i hi) (prev j hj))
        (fun j h hj => lo f j h (fun i _ => base i) (fun i hi _ => step i hi) (prev j hj))
        (fun (j : ℕ) => by unfold D; have := pos j; omega)
      unfold D at bound
      omega
  refine ⟨f, fun i _ => base i, ?_⟩
  intro k hk
  have u := safe (k - 2)
  have v := safe (k - 4)
  exact ⟨by omega, by omega, step k hk⟩

end OMA.R_oeis_a240814_R3
