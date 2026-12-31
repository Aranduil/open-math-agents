import OMAStatements.S_oeis_a359945
/- Adapted from Siddhartha Mahajan, suranyi-lean (4bed305b), Apache-2.0.
   https://github.com/Siddhartha-Mahajan/suranyi-lean
   Modified for Mathlib on Lean 4.33.1 and the A359945 statement. -/
namespace OMA.R_oeis_a359945_R3

open OMA.S_oeis_a359945

def H1 : Prop :=
  ∀ (B C : ℕ) (s : Bool), 1 + B = C → 0 < B →
    let T : ℕ → ℚ := fun v => match v with | 1 => 0.81718 | 2 => 0.63436 | 3 => 0.5308 | 4 => 0.3687 | 5 => 0.2836 | 6 => 0.2295 | 7 => 0.1915 | 8 => 0.1630 | 9 => 0.1407 | 10 => 0.1226 | 11 => 0.1076 | 12 => 0.0948 | 13 => 0.0836 | 14 => 0.0739 | 15 => 0.0651 | 16 => 0.0573 | 17 => 0.0501 | 18 => 0.0435 | 19 => 0.0375 | 20 => 0.0318 | 21 => 0.0265 | 22 => 0.0215 | 23 => 0.0168 | 24 => 0.0123 | 25 => 0.0080 | 26 => 0.0039 | _ => 0
    let F : ℕ → ℚ := fun v => match v with | 1 => 0.64899 | 2 => 0.29798 | 3 => 0.4033 | 4 => 0.2802 | 5 => 0.2155 | 6 => 0.1744 | 7 => 0.1455 | 8 => 0.1239 | 9 => 0.1070 | 10 => 0.0932 | 11 => 0.0818 | 12 => 0.0720 | 13 => 0.0636 | 14 => 0.0562 | 15 => 0.0495 | 16 => 0.0436 | 17 => 0.0381 | 18 => 0.0332 | 19 => 0.0285 | 20 => 0.0242 | 21 => 0.0202 | 22 => 0.0164 | 23 => 0.0128 | 24 => 0.0094 | 25 => 0.0062 | 26 => 0.0030 | _ => 0
    (if s then (0.14899 : ℝ) else 0.31718) * Real.log B +
      (if s then (0.31718 : ℝ) else 0.14899) * Real.log C -
      ∑ p ∈ (B * C).primeFactors,
        (if s then (F (B.factorization p) : ℝ) + T (C.factorization p)
         else (T (B.factorization p) : ℝ) + F (C.factorization p)) * Real.log p
      ≤ max (Real.log C / 3) 8.8 + 7

def H2 : Prop :=
  ∀ A B C : ℕ, 2 ≤ A → A ≤ B → B + 2 ≤ C → A.factorial * B.factorial = C.factorial →
    (C ≤ 2 ^ 5973 ∨ (∀ (B C : ℕ) (s : Bool), 1 + B = C → 0 < B →
    let T : ℕ → ℚ := fun v => match v with | 1 => 0.81718 | 2 => 0.63436 | 3 => 0.5308 | 4 => 0.3687 | 5 => 0.2836 | 6 => 0.2295 | 7 => 0.1915 | 8 => 0.1630 | 9 => 0.1407 | 10 => 0.1226 | 11 => 0.1076 | 12 => 0.0948 | 13 => 0.0836 | 14 => 0.0739 | 15 => 0.0651 | 16 => 0.0573 | 17 => 0.0501 | 18 => 0.0435 | 19 => 0.0375 | 20 => 0.0318 | 21 => 0.0265 | 22 => 0.0215 | 23 => 0.0168 | 24 => 0.0123 | 25 => 0.0080 | 26 => 0.0039 | _ => 0
    let F : ℕ → ℚ := fun v => match v with | 1 => 0.64899 | 2 => 0.29798 | 3 => 0.4033 | 4 => 0.2802 | 5 => 0.2155 | 6 => 0.1744 | 7 => 0.1455 | 8 => 0.1239 | 9 => 0.1070 | 10 => 0.0932 | 11 => 0.0818 | 12 => 0.0720 | 13 => 0.0636 | 14 => 0.0562 | 15 => 0.0495 | 16 => 0.0436 | 17 => 0.0381 | 18 => 0.0332 | 19 => 0.0285 | 20 => 0.0242 | 21 => 0.0202 | 22 => 0.0164 | 23 => 0.0128 | 24 => 0.0094 | 25 => 0.0062 | 26 => 0.0030 | _ => 0
    (if s then (0.14899 : ℝ) else 0.31718) * Real.log B +
      (if s then (0.31718 : ℝ) else 0.14899) * Real.log C -
      ∑ p ∈ (B * C).primeFactors,
        (if s then (F (B.factorization p) : ℝ) + T (C.factorization p)
         else (T (B.factorization p) : ℝ) + F (C.factorization p)) * Real.log p
      ≤ max (Real.log C / 3) 8.8 + 7)) →
    let k := C - B
    A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) ∧
    ((k = 2 ∧ A ≤ 45000) ∨ (k = 4 ∧ A ≤ 15000) ∨ (k ∈ [3,6,9,12,15] ∧ A ≤ 6000) ∨ (k ∈ [7,10,13] ∧ A ≤ 10000) ∨
      (k ∈ [5,8,11,14] ∧ A ≤ 11000))

def H3 : Prop :=
  ∀ A B k : ℕ, 2 ≤ A → A ≤ B → ((k = 2 ∧ A ≤ 45000) ∨ (k = 4 ∧ A ≤ 15000)) →
    A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) → False

def H4 : Prop :=
  ∀ A B k : ℕ, 2 ≤ A → A ≤ B → ((k ∈ [3,6,9,12,15] ∧ A ≤ 6000) ∨ (k ∈ [7,10,13] ∧ A ≤ 10000) ∨
      (k ∈ [5,8,11,14] ∧ A ≤ 11000)) →
    A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) → A = 6 ∧ B = 7 ∧ k = 3

lemma ordered (ha : H2) (hs : H3) (ht : H4)
    {A B C : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) (hBC : B + 2 ≤ C)
    (hb : C ≤ 2 ^ 5973 ∨ H1) (he : A.factorial * B.factorial = C.factorial) : C = 10 ∧ B = 7 := by
  obtain ⟨hp, hk⟩ := ha A B C hA hAB hBC he hb
  rcases hk with hk | hk | hk
  · exact (hs A B _ hA hAB (Or.inl hk) hp).elim
  · exact (hs A B _ hA hAB (Or.inr hk) hp).elim
  · obtain ⟨_, h, e⟩ := ht A B _ hA hAB hk hp
    omega

private lemma classify (ha : H2) (hs : H3) (ht : H4) {n k m : ℕ} (hb : n ≤ 2 ^ 5973 ∨ H1)
    (hn : 1 ≤ n) (hk : k < n) (hk' : 2 ≤ k) (he : n.factorial = k.factorial * m.factorial) :
    (∃ i, n = Nat.factorial i) ∨ (n = 10 ∧ k ≤ 7) := by
  have hm : 2 ≤ m := by
    by_contra! h
    have hm1 : m.factorial = 1 := by interval_cases m <;> decide
    rw [hm1, mul_one] at he
    exact (Nat.factorial_lt_of_lt (by omega) hk).ne he.symm
  have aux (A B : ℕ) (a2 : 2 ≤ A) (ab : A ≤ B) (kb : k ≤ B)
      (h : A.factorial * B.factorial = n.factorial) :
      (∃ i, n = Nat.factorial i) ∨ (n = 10 ∧ k ≤ 7) := by
    have bn : B < n := by
      by_contra! e
      have h1 : 1 < A.factorial := lt_of_lt_of_le (by decide : 1 < Nat.factorial 2)
        (Nat.factorial_le a2)
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.factorial_pos B)
      rw [h, one_mul] at h2
      exact (Nat.factorial_le e).not_gt h2
    by_cases e : B + 1 = n
    · subst n
      rw [Nat.factorial_succ] at h
      exact Or.inl ⟨A, (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos B) h).symm⟩
    · obtain ⟨r, s⟩ := ordered ha hs ht a2 ab (by omega) hb h
      exact Or.inr ⟨r, by omega⟩
  rcases le_total k m with e | e
  · exact aux k m hk' e e he.symm
  · exact aux m k hm e le_rfl (by rw [mul_comm, he])

private lemma lower {n k m : ℕ} (hk : k < n)
    (h : n.factorial = k.factorial * m.factorial) : k ≤ a n := by
  apply le_csSup
  · exact ⟨n, fun _ he => he.1.le⟩
  · exact ⟨hk, m, h⟩

private lemma upper {n b : ℕ} (hn : 1 ≤ n)
    (hu : ∀ k m : ℕ, k < n → n.factorial = k.factorial * m.factorial → k ≤ b) : a n ≤ b := by
  refine csSup_le ⟨0, hn, n, by simp⟩ ?_
  rintro k ⟨hk, m, he⟩
  exact hu k m hk he

lemma values (ha : H2) (hs : H3) (ht : H4) :
    a 10 = 7 ∧ ∀ n : ℕ, (n ≤ 2 ^ 5973 ∨ H1) → 1 ≤ n → n ≠ 10 →
      ((∃ m : ℕ, n = Nat.factorial m) → a n = n - 1) ∧
      ((¬ ∃ m : ℕ, n = Nat.factorial m) → a n = 1) := by
  constructor
  · apply le_antisymm _ (lower (m := 6) (by decide) (by decide))
    apply upper (by decide)
    intro k m hk he
    by_contra! h
    rcases classify ha hs ht (Or.inl (by decide +kernel : 10 ≤ 2 ^ 5973)) (by decide) hk (by omega) he with ⟨i, hi⟩ | hp
    · by_cases h4 : 4 ≤ i
      · have he' := Nat.factorial_le h4
        rw [← hi] at he'
        exact (by decide : ¬ Nat.factorial 4 ≤ 10) he'
      · interval_cases i <;> revert hi <;> decide
    · omega
  intro n hb hn hne
  constructor
  · rintro ⟨m, hm⟩
    apply le_antisymm (upper hn (by intros; omega))
    apply lower (m := m) (by omega)
    rw [← hm, mul_comm, ← Nat.succ_pred_eq_of_pos (show 0 < n from hn)] 
    exact Nat.factorial_succ _
  · intro hf
    have hn2 : 1 < n := by
      by_contra! h
      exact hf ⟨0, by simpa using (show n = 1 by omega)⟩
    apply le_antisymm _ (lower (m := n) hn2 (by simp))
    apply upper hn
    intro k m hk he
    by_contra! h
    exact hne ((classify ha hs ht hb hn hk h he).resolve_left hf).1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a359945.main := by
  intro hb ha hs ht
  exact ⟨(values ha hs ht).1, fun n => (values ha hs ht).2 n (Or.inr hb)⟩

end OMA.R_oeis_a359945_R3
