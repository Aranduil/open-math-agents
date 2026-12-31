import OMAReductions.R_oeis_a282459_R1_H2_R1_H1_R1_H2_R1

namespace OeisA282459H2

def wits : List (ℕ × ℕ) := [(4, 73), (5, 17), (1, 79), (2, 41), (3, 47), (1, 71), (2, 59), (6, 89), (1, 41), (4, 17), (16, 47), (2, 31), (3, 23), (3, 17), (1, 23), (2, 17), (1, 17), (4, 23), (5, 17), (3, 71), (2, 61), (1, 31), (3, 31), (10, 71), (6, 23), (8, 17), (3, 43), (1, 43), (3, 59), (5, 67), (3, 17), (4, 61), (2, 17), (1, 17), (3, 41), (1, 53), (6, 17), (1, 23), (1, 47), (4, 43), (3, 73), (2, 43), (1, 89), (2, 67), (1, 67), (8, 79), (17, 41), (3, 17), (7, 67), (1, 41), (1, 17), (3, 47), (1, 31), (3, 31), (1, 59), (3, 83), (4, 79), (2, 71), (1, 83), (3, 79), (1, 23), (9, 97), (5, 53), (4, 23), (3, 17), (2, 59), (2, 17), (1, 17), (8, 61), (1, 61), (1, 43), (5, 89), (4, 59), (2, 31), (6, 43), (3, 41), (1, 71), (4, 17), (7, 83), (9, 61), (3, 97), (1, 79), (4, 43), (1, 23), (1, 17), (1, 47), (1, 97), (3, 59), (1, 53), (7, 17), (1, 41), (11, 23), (4, 61), (6, 23), (4, 17), (10, 23), (4, 41), (5, 41), (3, 17), (6, 41), (2, 17), (1, 17), (16, 71), (4, 89), (2, 31), (2, 47), (1, 23), (9, 79), (3, 67), (4, 23), (2, 67), (1, 67)]

lemma wits_len : wits.length = 112 := rfl

def chkOne (m k d : ℕ) : Bool :=
  Nat.blt 0 k && Nat.blt (2 ^ k + 1) m && Nat.blt 1 d && Nat.blt d (m - 2 ^ k) &&
    Nat.beq ((m - 2 ^ k) % d) 0

def chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | q, (k, d) :: rest => chkOne (43730115 * q) k d && chk (q + 14) rest

lemma wits_ok : chk 1581 wits = true := rfl

lemma chk_aux : ∀ (l : List (ℕ × ℕ)) (q : ℕ), chk q l = true →
    ∀ (i : ℕ), i < l.length →
      ∃ k d : ℕ, 0 < k ∧ 2 ^ k + 1 < 43730115 * (q + 14 * i) ∧
        1 < d ∧ d < 43730115 * (q + 14 * i) - 2 ^ k ∧
        (43730115 * (q + 14 * i) - 2 ^ k) % d = 0 := by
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
      have hrec := ih (q + 14) h.2 i hi'
      simpa only [show q + 14 + 14 * i = q + 14 * (i + 1) by omega] using hrec

lemma chk_spec (h : chk 1581 wits = true) (i : ℕ) (hi : i < wits.length) :
    ∃ k d : ℕ, 0 < k ∧ 2 ^ k + 1 < 43730115 * (1581 + 14 * i) ∧
      1 < d ∧ d < 43730115 * (1581 + 14 * i) - 2 ^ k ∧
      (43730115 * (1581 + 14 * i) - 2 ^ k) % d = 0 :=
  chk_aux wits 1581 h i hi

end OeisA282459H2

theorem OMA.solution : OMA.R_oeis_a282459_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hmod7
  set q := (2 * n + 1) / 43730115
  have hmq : 2 * n + 1 = 43730115 * q := by
    have h := Nat.div_add_mod (2 * n + 1) 43730115
    rw [hmod, add_zero] at h
    exact h.symm
  clear hmod
  clear_value q
  have hq_odd : q % 2 = 1 := by
    have h2 : (2 * n + 1) % 2 = (43730115 * q) % 2 := congrArg (· % 2) hmq
    rw [Nat.mul_add_mod, Nat.mul_mod] at h2
    have h1 : 1 % 2 = 1 := rfl
    have h3 : 43730115 % 2 = 1 := rfl
    simpa [h1, h3] using h2.symm
  have hq_mod7 : q % 7 = 6 := by
    have h7 : (2 * n + 1) % 7 = (43730115 * q) % 7 := congrArg (· % 7) hmq
    rw [hmod7, Nat.mul_mod] at h7
    have hc : 43730115 % 7 = 2 := rfl
    rw [hc] at h7
    clear hlo hhi hmq hmod7
    omega
  have hq_rem : q % 14 = 13 := by clear hlo hhi hmq hmod7; omega
  have hq_lo : 1581 ≤ q := by
    by_contra hlt
    have hle : q ≤ 1567 := by clear hlo hhi hmq hmod7; omega
    have h1 : 43730115 * q ≤ 43730115 * 1567 := Nat.mul_le_mul_left _ hle
    linarith
  have hq_hi : q ≤ 3135 := by
    by_contra hlt
    have hge : 3149 ≤ q := by clear hlo hhi hmq hmod7; omega
    have h1 : 43730115 * 3149 ≤ 43730115 * q := Nat.mul_le_mul_left _ hge
    linarith
  clear hlo hhi hmod7
  have hi_lt : (q - 1581) / 14 < OeisA282459H2.wits.length := by
    rw [OeisA282459H2.wits_len]; clear hmq; omega
  have hq_eq : 1581 + 14 * ((q - 1581) / 14) = q := by clear hmq; omega
  obtain ⟨k, d, hk0, hlt, hd1, hdlt, hdmod⟩ := OeisA282459H2.chk_spec OeisA282459H2.wits_ok ((q - 1581) / 14) hi_lt
  rw [hq_eq, ← hmq] at hlt hdlt hdmod
  clear hmq hq_odd hq_mod7 hq_rem hq_lo hq_hi hi_lt hq_eq
  refine ⟨k, hk0, by omega, by omega, ?_⟩
  intro hpr
  have hdvd := Nat.dvd_of_mod_eq_zero hdmod
  rcases hpr.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega
