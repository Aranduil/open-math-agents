import OMAReductions.R_oeis_a282459_R1_H1_R1_H1_R1_H2_R1

namespace OeisA282459H1

def wits : List (ℕ × ℕ) := [(4, 79), (4, 23), (7, 17), (2, 61), (4, 83), (2, 23), (3, 53), (2, 31), (3, 43), (1, 43), (2, 83), (1, 83), (9, 23), (2, 17), (1, 17), (7, 61), (5, 17), (1, 31), (3, 31), (3, 23), (3, 59), (1, 23), (5, 31), (2, 43), (4, 17), (1, 47), (1, 41), (2, 71), (2, 23), (2, 97), (2, 17), (1, 17), (4, 41), (5, 17), (5, 23), (6, 41), (7, 17), (7, 79), (2, 31), (5, 67), (4, 31), (4, 17), (3, 23), (1, 53), (1, 23), (2, 47), (1, 59), (2, 17), (1, 17), (3, 31), (2, 73), (2, 23), (1, 43), (2, 67), (1, 67), (4, 71), (5, 73), (2, 59), (4, 17), (3, 53), (1, 73), (6, 79), (2, 41), (4, 73), (2, 17), (1, 17), (2, 43), (1, 23), (6, 17), (2, 31), (4, 23), (4, 31), (1, 47), (4, 41), (2, 23), (4, 17), (6, 41), (6, 23), (4, 89), (1, 31), (3, 31), (2, 17), (1, 17), (10, 53), (5, 17), (3, 47), (8, 59), (4, 83), (3, 23), (11, 59), (1, 23), (3, 83), (2, 47), (2, 83), (1, 83), (1, 43), (1, 53), (2, 23), (2, 17), (1, 17), (2, 31), (5, 17), (2, 89), (2, 41), (1, 79), (1, 59), (1, 89), (4, 43), (1, 41), (2, 43), (1, 31), (3, 23)]

lemma wits_len : wits.length = 112 := rfl

def chkOne (m k d : ℕ) : Bool :=
  Nat.blt 0 k && Nat.blt (2 ^ k + 1) m && Nat.blt 1 d && Nat.blt d (m - 2 ^ k) &&
    Nat.beq ((m - 2 ^ k) % d) 0

def chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | q, (k, d) :: rest => chkOne (306110805 * q) k d && chk (q + 2) rest

lemma wits_ok : chk 225 wits = true := rfl

lemma chk_aux : ∀ (l : List (ℕ × ℕ)) (q : ℕ), chk q l = true →
    ∀ (i : ℕ), i < l.length →
      ∃ k d : ℕ, 0 < k ∧ 2 ^ k + 1 < 306110805 * (q + 2 * i) ∧
        1 < d ∧ d < 306110805 * (q + 2 * i) - 2 ^ k ∧
        (306110805 * (q + 2 * i) - 2 ^ k) % d = 0 := by
  intro l
  induction l with
  | nil => intro q _ i hi; simp at hi
  | cons hd tl ih =>
    rcases hd with ⟨k, d⟩
    intro q h i hi
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      have h1 := h.1
      simp only [chkOne, Bool.and_eq_true] at h1
      exact ⟨k, d, Nat.blt_eq.mp h1.1.1.1.1, Nat.blt_eq.mp h1.1.1.1.2,
        Nat.blt_eq.mp h1.1.1.2, Nat.blt_eq.mp h1.1.2, Nat.eq_of_beq_eq_true h1.2⟩
    | succ i =>
      have hi' : i < tl.length := by simpa using hi
      have hrec := ih (q + 2) h.2 i hi'
      simpa only [show q + 2 + 2 * i = q + 2 * (i + 1) by omega] using hrec

lemma chk_spec (h : chk 225 wits = true) (i : ℕ) (hi : i < wits.length) :
    ∃ k d : ℕ, 0 < k ∧ 2 ^ k + 1 < 306110805 * (225 + 2 * i) ∧
      1 < d ∧ d < 306110805 * (225 + 2 * i) - 2 ^ k ∧
      (306110805 * (225 + 2 * i) - 2 ^ k) % d = 0 :=
  chk_aux wits 225 h i hi

end OeisA282459H1

theorem OMA.solution : OMA.R_oeis_a282459_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  set q := (2 * n + 1) / 306110805
  have hmq : 2 * n + 1 = 306110805 * q := by
    have h := Nat.div_add_mod (2 * n + 1) 306110805
    rw [hmod, add_zero] at h
    exact h.symm
  clear hmod
  clear_value q
  have hq_odd : q % 2 = 1 := by
    have h2 : (2 * n + 1) % 2 = (306110805 * q) % 2 := congrArg (· % 2) hmq
    rw [Nat.mul_add_mod, Nat.mul_mod] at h2
    have h1 : 1 % 2 = 1 := rfl
    have h3 : 306110805 % 2 = 1 := rfl
    simpa [h1, h3] using h2.symm
  have hq_lo : 225 ≤ q := by
    by_contra hlt
    have hle : q ≤ 223 := by clear hlo hhi hmq; omega
    have h1 : 306110805 * q ≤ 306110805 * 223 := Nat.mul_le_mul_left _ hle
    linarith
  have hq_hi : q ≤ 447 := by
    by_contra hlt
    have hge : 449 ≤ q := by clear hlo hhi hmq; omega
    have h1 : 306110805 * 449 ≤ 306110805 * q := Nat.mul_le_mul_left _ hge
    linarith
  clear hlo hhi
  have hi_lt : (q - 225) / 2 < OeisA282459H1.wits.length := by
    rw [OeisA282459H1.wits_len]; clear hmq; omega
  have hq_eq : 225 + 2 * ((q - 225) / 2) = q := by clear hmq; omega
  obtain ⟨k, d, hk0, hlt, hd1, hdlt, hdmod⟩ := OeisA282459H1.chk_spec OeisA282459H1.wits_ok ((q - 225) / 2) hi_lt
  rw [hq_eq, ← hmq] at hlt hdlt hdmod
  clear hmq hq_odd hq_lo hq_hi hi_lt hq_eq
  refine ⟨k, hk0, by omega, by omega, ?_⟩
  intro hpr
  have hdvd := Nat.dvd_of_mod_eq_zero hdmod
  rcases hpr.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega
