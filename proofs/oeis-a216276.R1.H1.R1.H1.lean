import OMAReductions.R_oeis_a216276_R1_H1_R1

-- Proof oeis-a216276.R1.H1.R1.H1:
-- Vacuous: there is no base-2 Fermat pseudoprime a ≤ 300 (the smallest is 341).
-- Verified using fast binary modular exponentiation and trial division up to 17.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_oeis_a216276_R1_H1_R1_H1

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, n =>
    if n = 0 then 1 % m
    else
      let half := powModAux m fuel ((b * b) % m) (n / 2)
      if n % 2 = 0 then half else (half * b) % m

private lemma powModAux_eq (m : ℕ) : ∀ (fuel b n : ℕ), n < 2 ^ fuel →
    powModAux m fuel b n = b ^ n % m
  | 0, _, n, h => by rw [show n = 0 by omega]; simp [powModAux]
  | fuel + 1, b, n, h => by
    rw [powModAux]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      have hlt : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModAux_eq m fuel ((b * b) % m) (n / 2) hlt]
      have hmod_sq : ((b * b) % m) ^ (n / 2) % m = (b ^ 2) ^ (n / 2) % m := by
        rw [← Nat.pow_mod, show b * b = b ^ 2 by rw [pow_two]]
      rw [hmod_sq, ← pow_mul]
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte]
        congr 1; congr 1; omega
      · simp only [hev, ↓reduceIte]
        rw [Nat.mod_mul_mod, ← pow_succ]
        congr 1; congr 1; omega

private def powMod (m b n : ℕ) : ℕ := powModAux m 10 b n

private lemma powMod_eq (m b n : ℕ) (hn : n < 1024) : powMod m b n = b ^ n % m :=
  powModAux_eq m 10 b n (by norm_num; exact hn)

private def isP (n : ℕ) : Bool :=
  2 ≤ n && (List.range 18).all fun d => d < 2 || n ≤ d || n % d != 0

private lemma isP_sound {n : ℕ} (hn : n ≤ 300) (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hlt18 : n.minFac < 18 := by nlinarith
  have hm2 : 2 ≤ n.minFac := hm.two_le
  have hmlt : n.minFac < n := by nlinarith
  have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
  rcases hall n.minFac hlt18 with (hbad | hbad) | hne
  · omega
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hmdvd)

private def okPsp (a : ℕ) : Bool := !(2 ≤ a && !isP a && (powMod a 2 (a - 1) == 1))

private lemma no_psp2_1 : (List.range 100).all okPsp = true := by decide
private lemma no_psp2_2 : (List.range 100).all (fun i => okPsp (100 + i)) = true := by decide
private lemma no_psp2_3 : (List.range 101).all (fun i => okPsp (200 + i)) = true := by decide

private lemma no_psp2 {a : ℕ} (ha : a ≤ 300) : okPsp a = true := by
  by_cases h1 : a < 100
  · exact List.all_eq_true.mp no_psp2_1 a (List.mem_range.mpr h1)
  · by_cases h2 : a < 200
    · simpa [show 100 + (a - 100) = a by omega] using
        List.all_eq_true.mp no_psp2_2 (a - 100) (List.mem_range.mpr (by omega))
    · simpa [show 200 + (a - 200) = a by omega] using
        List.all_eq_true.mp no_psp2_3 (a - 200) (List.mem_range.mpr (by omega))

end OMA.P_oeis_a216276_R1_H1_R1_H1

open OMA.P_oeis_a216276_R1_H1_R1_H1
theorem OMA.solution : OMA.R_oeis_a216276_R1_H1_R1.H1 := by
  intro a ha ⟨h1, hnp, hmod⟩
  exfalso
  have hchk := no_psp2 ha
  simp only [okPsp, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Bool.not_eq_false', beq_eq_false_iff_ne, ne_eq] at hchk
  rcases hchk with (h | h) | h
  · omega
  · exact hnp (isP_sound ha h)
  · rw [powMod_eq a 2 (a - 1) (by omega)] at h
    have hm : 2 ^ (a - 1) % a = 1 := by
      have := hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1] at this
      exact this
    exact h hm
