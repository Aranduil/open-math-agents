import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous in this range: iterating the Lucas pair modulo `p ^ 2`, the finite
-- kernel check shows `lucasNumber p ≢ 1 [ZMOD p ^ 2]` for `600 < p ≤ 1200`,
-- so there is no Wall–Sun–Sun prime in the range.

private def lucasPair (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2 % m, 1 % m)
  | n + 1 => let p := lucasPair m n; (p.2, (p.1 + p.2) % m)

private lemma lucasPair_cast (m : ℕ) :
    ∀ n : ℕ, ((lucasPair m n).1 : ZMod m) = (lucasNumber n : ZMod m) ∧
      ((lucasPair m n).2 : ZMod m) = (lucasNumber (n + 1) : ZMod m) := by
  intro n
  induction n with
  | zero =>
    constructor <;> simp [lucasPair, lucasNumber, LucasSequence.V]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · exact ih2
    · show ((((lucasPair m n).1 + (lucasPair m n).2) % m : ℕ) : ZMod m) =
        (lucasNumber (n + 1 + 1) : ZMod m)
      rw [ZMod.natCast_mod, Nat.cast_add, ih1, ih2]
      have h : lucasNumber (n + 1 + 1) = lucasNumber (n + 1) + lucasNumber n := by
        simp [lucasNumber, LucasSequence.V]
      rw [h]
      push_cast
      ring

private lemma lucasPair_lt (m : ℕ) (hm : 0 < m) :
    ∀ n : ℕ, (lucasPair m n).1 < m ∧ (lucasPair m n).2 < m := by
  intro n
  induction n with
  | zero => exact ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩
  | succ n ih => exact ⟨ih.2, Nat.mod_lt _ hm⟩

set_option maxRecDepth 100000 in
theorem OMA.solution :
    OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hwall _
  exfalso
  have hcheck : ∀ p : ℕ, p ≤ 1200 → 600 < p →
      (lucasPair (p ^ 2) p).1 ≠ 1 % (p ^ 2) := by
    decide +kernel
  apply hcheck p hhi hlo
  have hcast : ((lucasPair (p ^ 2) p).1 : ZMod (p ^ 2)) = 1 := by
    rw [(lucasPair_cast (p ^ 2) p).1]
    have h := hwall.lucasNumber_modeq
    rw [(ZMod.intCast_eq_intCast_iff (lucasNumber p) 1 (p ^ 2)).mpr h]
    norm_num
  have hmodeq : (lucasPair (p ^ 2) p).1 ≡ 1 [MOD p ^ 2] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    exact_mod_cast hcast
  have hlt : (lucasPair (p ^ 2) p).1 < p ^ 2 :=
    (lucasPair_lt (p ^ 2) (by positivity) p).1
  have h1lt : 1 < p ^ 2 := by nlinarith
  rw [Nat.mod_eq_of_lt h1lt]
  exact Nat.ModEq.eq_of_lt_of_lt hmodeq hlt h1lt
