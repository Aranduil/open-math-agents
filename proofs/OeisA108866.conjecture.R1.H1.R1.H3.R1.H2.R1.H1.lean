import OMAReductions.R_OeisA108866_conjecture_R1_H1_R1_H3_R1_H2_R1

private def numerator : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * numerator n + n.factorial

private def numFactMod (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1 % m)
  | n + 1 =>
    let p := numFactMod m n
    (((n + 1) * p.1 + p.2) % m, ((n + 1) * p.2) % m)

private theorem numFactMod_spec (m n : ℕ) :
    (numFactMod m n).1 = numerator n % m ∧ (numFactMod m n).2 = n.factorial % m := by
  induction n with
  | zero => simp [numFactMod, numerator]
  | succ n ih =>
    rcases ih with ⟨h1, h2⟩
    simp only [numFactMod, numerator, Nat.factorial_succ]
    constructor
    · rw [h1, h2]
      simp [Nat.add_mod, Nat.mul_mod]
    · rw [h2]
      simp [Nat.mul_mod]

private theorem scaled (n : ℕ) :
    harmonic n = (numerator n : ℚ) / (n.factorial : ℚ) := by
  induction n with
  | zero => simp [numerator]
  | succ n ih =>
    rw [harmonic_succ, ih, numerator, Nat.factorial_succ]
    push_cast
    have h : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp

private def noSmallDiv (p : ℕ) : Bool :=
  decide (p % 2 ≠ 0) && decide (p % 3 ≠ 0) && decide (p % 5 ≠ 0) &&
  decide (p % 7 ≠ 0) && decide (p % 11 ≠ 0) && decide (p % 13 ≠ 0) &&
  decide (p % 17 ≠ 0) && decide (p % 19 ≠ 0) && decide (p % 23 ≠ 0)

private theorem noSmallDiv_of_prime {p : ℕ} (hp : p.Prime) (h300 : 300 < p) :
    noSmallDiv p = true := by
  have nd : ∀ d : ℕ, 1 < d → d < p → p % d ≠ 0 := by
    intro d h1 hlt hmod
    have hd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega
  unfold noSmallDiv
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> exact nd _ (by omega) (by omega)

private def checkRange (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun i =>
    let p := lo + i
    !noSmallDiv p || decide ((numFactMod (p ^ 3) (p - 1)).1 ≠ 0)

private theorem checkRange_sound {lo hi p : ℕ} (hc : checkRange lo hi = true)
    (hlo : lo ≤ p) (hhi : p < hi) (hsd : noSmallDiv p = true) :
    (numFactMod (p ^ 3) (p - 1)).1 ≠ 0 := by
  unfold checkRange at hc
  rw [List.all_eq_true] at hc
  have hmem : p - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
  have hp := hc (p - lo) hmem
  have heq : lo + (p - lo) = p := by omega
  simp only [heq, hsd, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hp
  exact hp

private theorem cert1 : checkRange 301 401 = true := by decide +kernel
private theorem cert2 : checkRange 401 501 = true := by decide +kernel
private theorem cert3 : checkRange 501 601 = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA108866_conjecture_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro p e hlo hhi hp hl _ hv _
  simp only [one_div, padicValRat_def, padicValInt] at hv
  change 3 ≤ (padicValNat p (harmonic (p - 1)).num.natAbs : ℤ) - padicValNat p (harmonic (p - 1)).den at hv
  exfalso
  have hsd := noSmallDiv_of_prime hp hlo
  have hne : (numFactMod (p ^ 3) (p - 1)).1 ≠ 0 := by
    by_cases h1 : p < 401
    · exact checkRange_sound cert1 (by omega) h1 hsd
    · by_cases h2 : p < 501
      · exact checkRange_sound cert2 (by omega) h2 hsd
      · exact checkRange_sound cert3 (by omega) (by omega) hsd
  have hndvd : ¬ p ^ 3 ∣ numerator (p - 1) := by
    intro hdvd
    apply hne
    rw [(numFactMod_spec (p ^ 3) (p - 1)).1]
    exact Nat.mod_eq_zero_of_dvd hdvd
  apply hndvd
  have hd : p ^ 3 ∣ (harmonic (p - 1)).num.natAbs :=
    (padicValNat_dvd_iff_of_ne_one hp.ne_one 3 _).2 (.inr (by omega))
  have ha : (harmonic (p - 1)).num ∣ (numerator (p - 1) : ℤ) := by
    rw [scaled, ← Int.cast_natCast (numerator (p - 1)), ← Int.cast_natCast (p - 1).factorial, ← Rat.divInt_eq_div]
    exact Rat.num_dvd _ (by exact_mod_cast Nat.factorial_ne_zero (p - 1))
  exact hd.trans (by simpa using Int.natAbs_dvd_natAbs.mpr ha)
