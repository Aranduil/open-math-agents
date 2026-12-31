import OMAStatements.S_oeis_a073923_c2

/-!
Proof. From n = 2 on, the sum of the first n terms of A073923 equals A059661(n), and the terms
are exactly the powers 2^k for the binary digits k of that number (`Inv`). Under this invariant
a power of 2 is unused exactly when complementing its bit increases the number, and then
complementing the bit adds the power (`xor_lt_iff`, `xor_eq_add`), so both rules pick the
same least k (`step`).
-/

open OMA.S_oeis_a073923_c2

namespace OMA.P_oeis_a073923_c2

lemma xor_lt_iff (x k : ℕ) : x < x ^^^ 2 ^ k ↔ x.testBit k = false := by
  constructor
  · intro h
    by_contra hc
    have hc' : x.testBit k = true := by simpa using hc
    have : x ^^^ 2 ^ k < x := by
      apply Nat.lt_of_testBit k
      · simp [Nat.testBit_xor, Nat.testBit_two_pow, hc']
      · exact hc'
      · intro j hj
        have : ¬ k = j := by omega
        simp [Nat.testBit_xor, Nat.testBit_two_pow, this]
    omega
  · intro h
    apply Nat.lt_of_testBit k h
    · simp [Nat.testBit_xor, Nat.testBit_two_pow, h]
    · intro j hj
      have : ¬ k = j := by omega
      simp [Nat.testBit_xor, Nat.testBit_two_pow, this]

lemma xor_eq_add (x k : ℕ) (h : x.testBit k = false) : x ^^^ 2 ^ k = x + 2 ^ k := by
  have hr : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hx : x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := (Nat.div_add_mod x (2 ^ k)).symm
  have hev : (x / 2 ^ k) % 2 = 0 := by
    have := h
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    have h2 := Nat.mod_two_eq_zero_or_one (x / 2 ^ k)
    rcases h2 with h2 | h2
    · exact h2
    · simp [h2] at this
  have hx2 : x + 2 ^ k = 2 ^ k * (x / 2 ^ k + 1) + x % 2 ^ k := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [hx2, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_xor, Nat.testBit_two_pow]
  conv_lhs => rw [hx]
  rw [Nat.testBit_two_pow_mul_add _ hr]
  by_cases hj : j < k
  · have : ¬ k = j := by omega
    simp [hj, this]
  · simp only [hj, if_false]
    obtain ⟨q, hq⟩ : ∃ q, x / 2 ^ k = 2 * q := ⟨x / 2 ^ k / 2, by omega⟩
    rw [hq]
    rcases Nat.eq_zero_or_pos (j - k) with h0 | h0
    · have : k = j := by omega
      simp [h0, this]
    · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
      have : ¬ k = j := by omega
      rw [hi]
      simp [Nat.testBit_succ, this]
      congr 1
      omega

lemma step (l : List ℕ) (x : ℕ) (hs : l.sum = x) (hm : ∀ k, 2 ^ k ∈ l ↔ x.testBit k = true) :
    (flipStep x = 0 ∧ next l = 0) ∨
    (∃ k, next l = 2 ^ k ∧ flipStep x = x + 2 ^ k ∧ x.testBit k = false ∧ (x + 2 ^ k).Prime) := by
  classical
  have hiff : ∀ k, (2 ^ k ∉ l ∧ (l.sum + 2 ^ k).Prime) ↔ (x < x ^^^ 2 ^ k ∧ (x ^^^ 2 ^ k).Prime) := by
    intro k
    rw [xor_lt_iff, hm, hs]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : x.testBit k = false := by simpa using h1
      exact ⟨h1', by rw [xor_eq_add x k h1']; exact h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simp [h1], by rw [← xor_eq_add x k h1]; exact h2⟩
  by_cases ha : ∃ k : ℕ, 2 ^ k ∉ l ∧ (l.sum + 2 ^ k).Prime
  · have hb : ∃ k : ℕ, x < x ^^^ 2 ^ k ∧ (x ^^^ 2 ^ k).Prime := by
      obtain ⟨k, hk⟩ := ha; exact ⟨k, (hiff k).1 hk⟩
    right
    have he : Nat.find hb = Nat.find ha := Nat.find_congr' (fun {k} => (hiff k).symm)
    have hsp := Nat.find_spec hb
    refine ⟨Nat.find ha, ?_, ?_, ?_, ?_⟩
    · unfold next; rw [dif_pos ha]
    · unfold flipStep; rw [dif_pos hb, he]
      rw [he] at hsp
      exact xor_eq_add _ _ ((xor_lt_iff _ _).1 hsp.1)
    · rw [he] at hsp; exact (xor_lt_iff _ _).1 hsp.1
    · rw [he] at hsp
      rw [← xor_eq_add _ _ ((xor_lt_iff _ _).1 hsp.1)]; exact hsp.2
  · have hb : ¬ ∃ k : ℕ, x < x ^^^ 2 ^ k ∧ (x ^^^ 2 ^ k).Prime := by
      rintro ⟨k, hk⟩; exact ha ⟨k, (hiff k).2 hk⟩
    left
    constructor
    · unfold flipStep; rw [dif_neg hb]
    · unfold next; rw [dif_neg ha]

lemma len : ∀ n, (terms n).length = n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [terms, List.length_append, len (n + 1)]; rfl

lemma a_succ (n : ℕ) : a (n + 2) = next (terms (n + 1)) := by
  unfold a
  rw [terms]
  have := len (n + 1)
  simp [List.getD_append_right, this]

/-- the invariant -/
def Inv (n : ℕ) : Prop := (terms n).sum = b n ∧ ∀ k, 2 ^ k ∈ terms n ↔ (b n).testBit k = true

lemma inv_step (n : ℕ) (h : Inv (n + 1)) (hb : b (n + 2) ≠ 0) : Inv (n + 2) := by
  rcases step _ _ h.1 h.2 with ⟨h1, _⟩ | ⟨k, h1, h2, h3, _⟩
  · exact absurd h1 hb
  · have hb2 : b (n + 2) = b (n + 1) + 2 ^ k := h2
    constructor
    · rw [terms, List.sum_append, h1, h.1, hb2]; simp
    · intro j
      rw [terms, List.mem_append, h1, hb2, ← xor_eq_add _ _ h3, Nat.testBit_xor, Nat.testBit_two_pow,
        h.2 j]
      by_cases hjk : k = j
      · subst hjk; simp [h3]
      · have : ¬ (2 ^ j = 2 ^ k) := fun e => hjk (Nat.pow_right_injective le_rfl e).symm
        simp [hjk, this]

lemma step_a (n : ℕ) (h : Inv (n + 1)) :
    (a (n + 2) = 0 ↔ b (n + 2) = 0) ∧ (b (n + 2) ≠ 0 → (a (n + 2) : ℤ) = b (n + 2) - b (n + 1)) := by
  rw [a_succ]
  have hb2 : b (n + 2) = flipStep (b (n + 1)) := rfl
  rcases step _ _ h.1 h.2 with ⟨h1, h2⟩ | ⟨k, h1, h2, h3, h4⟩
  · rw [hb2, h1, h2]; simp
  · rw [hb2, h1, h2]
    have : 0 < 2 ^ k := by positivity
    constructor
    · constructor <;> intro h0 <;> omega
    · intro _; push_cast; ring

lemma next_one : next [1] = 2 := by
  classical
  have ha : ∃ k : ℕ, 2 ^ k ∉ [1] ∧ (([1] : List ℕ).sum + 2 ^ k).Prime := ⟨1, by norm_num⟩
  unfold next
  rw [dif_pos ha]
  have : Nat.find ha = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨by norm_num, ?_⟩
    intro m hm
    have : m = 0 := by omega
    subst this
    simp
  rw [this]; rfl

lemma flip_two : flipStep 2 = 3 := by
  classical
  have hb : ∃ k : ℕ, 2 < 2 ^^^ 2 ^ k ∧ (2 ^^^ 2 ^ k).Prime := ⟨0, by decide, by decide⟩
  unfold flipStep
  rw [dif_pos hb]
  have : Nat.find hb = 0 := by
    rw [Nat.find_eq_zero]
    exact ⟨by decide, by decide⟩
  rw [this]; rfl

lemma inv2 : Inv 2 := by
  have ht : terms 2 = [1, 2] := by
    show terms 1 ++ [next (terms 1)] = [1, 2]
    show [1] ++ [next [1]] = [1, 2]
    rw [next_one]; rfl
  have hb : b 2 = 3 := flip_two
  constructor
  · rw [ht, hb]; rfl
  · intro k
    rw [ht, hb]
    rcases k with _ | _ | k
    · simp
    · simp; decide
    · have h1 : (3 : ℕ).testBit (k + 2) = false :=
        Nat.testBit_lt_two_pow (by
          have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega)
      have h2 : (2 : ℕ) ^ (k + 2) ≠ 1 ∧ (2 : ℕ) ^ (k + 2) ≠ 2 := by
        have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        constructor <;> omega
      simp [h1, h2.1, h2.2]

lemma inv_all (n : ℕ) : (∀ m, 3 ≤ m → m < n + 3 → b m ≠ 0) → Inv (n + 2) := by
  induction n with
  | zero => intro _; exact inv2
  | succ n ih =>
    intro h
    exact inv_step (n + 1) (ih (fun m h1 h2 => h m h1 (by omega))) (h (n + 3) (by omega) (by omega))

theorem main' : ∀ n : ℕ, 3 ≤ n → (∀ m : ℕ, 3 ≤ m → m < n → b m ≠ 0) →
    ((a n = 0 ↔ b n = 0) ∧ (b n ≠ 0 → (a n : ℤ) = b n - b (n - 1))) := by
  intro n hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact step_a (m + 1) (inv_all m h)

end OMA.P_oeis_a073923_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a073923_c2.main := OMA.P_oeis_a073923_c2.main'
