import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

-- Credit: @bigdegenenergy
-- Finite verification of 31000 < n <= 62000 with Even n and n % 6 = 0 via a verified mod-6 wheel search.

namespace OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1_H1

def noDiv6 (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, d =>
    Nat.blt p (d * d) ||
      (!(Nat.beq (p % d) 0) && !(Nat.beq (p % (d + 2)) 0) && noDiv6 p f (d + 6))

theorem noDiv6_sound (p : Nat) : ∀ f d, d % 6 = 5 → noDiv6 p f d = true →
    ∀ m, d ≤ m → m % 2 ≠ 0 → m % 3 ≠ 0 → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero =>
    intro d _ h
    simp [noDiv6] at h
  | succ f ih =>
    intro d hd h m hdm hm2 hm3 hmm hdvd
    simp only [noDiv6, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    rcases h with hlt | ⟨⟨h1, h2⟩, hrest⟩
    · have hsq : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · have hcases : m = d ∨ m = d + 2 ∨ d + 6 ≤ m := by omega
      rcases hcases with rfl | rfl | hge
      · have hmod := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h1
      · have hmod := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h2
      · exact ih (d + 6) (by omega) hrest m hge hm2 hm3 hmm hdvd

theorem prime_of_noDiv6 {p : Nat} (h5 : 5 ≤ p) (hp2 : p % 2 ≠ 0) (hp3 : p % 3 ≠ 0)
    (hnd : noDiv6 p 42 5 = true) : p.Prime := by
  by_contra hnp
  have hne1 : p ≠ 1 := by omega
  have hmp : p.minFac.Prime := Nat.minFac_prime hne1
  have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq : p.minFac * p.minFac ≤ p := by
    have hsq' := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    simpa [sq] using hsq'
  have hm2 : p.minFac % 2 ≠ 0 := by
    intro e
    have hd2 : 2 ∣ p := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e) hdvd
    exact hp2 (Nat.mod_eq_zero_of_dvd hd2)
  have hm3 : p.minFac % 3 ≠ 0 := by
    intro e
    have hd3 : 3 ∣ p := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e) hdvd
    exact hp3 (Nat.mod_eq_zero_of_dvd hd3)
  have hm_ge2 : 2 ≤ p.minFac := hmp.two_le
  have hm5 : 5 ≤ p.minFac := by omega
  exact noDiv6_sound p 42 5 (by decide) hnd p.minFac hm5 hm2 hm3 hsq hdvd

def isPrime6 (p : Nat) : Bool :=
  Nat.ble 5 p && !(Nat.beq (p % 2) 0) && !(Nat.beq (p % 3) 0) && noDiv6 p 42 5

theorem isPrime6_sound {p : Nat} (h : isPrime6 p = true) : p.Prime := by
  simp only [isPrime6, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
  obtain ⟨⟨⟨h5, h2⟩, h3⟩, hnd⟩ := h
  have hp2 : p % 2 ≠ 0 := by intro e; simp [e] at h2
  have hp3 : p % 3 ≠ 0 := by intro e; simp [e] at h3
  exact prime_of_noDiv6 h5 hp2 hp3 hnd

def noDivPair6 (a b : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, d =>
    Nat.blt b (d * d) ||
      (!(Nat.beq (a % d) 0) && !(Nat.beq (b % d) 0) &&
       !(Nat.beq (a % (d + 2)) 0) && !(Nat.beq (b % (d + 2)) 0) &&
       noDivPair6 a b f (d + 6))

theorem noDivPair6_imp (a b : Nat) (hab : a ≤ b) :
    ∀ f d, noDivPair6 a b f d = true → noDiv6 a f d = true ∧ noDiv6 b f d = true := by
  intro f
  induction f with
  | zero =>
    intro d h
    simp [noDivPair6] at h
  | succ f ih =>
    intro d h
    simp only [noDivPair6, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rcases h with hlt | ⟨⟨⟨⟨ha1, hb1⟩, ha2⟩, hb2⟩, hrest⟩
    · have hal : a < d * d := by omega
      simp only [noDiv6, Bool.or_eq_true, Nat.blt_eq]
      exact ⟨Or.inl hal, Or.inl hlt⟩
    · obtain ⟨iha, ihb⟩ := ih (d + 6) hrest
      simp only [noDiv6, Bool.or_eq_true, Bool.and_eq_true]
      exact ⟨Or.inr ⟨⟨ha1, ha2⟩, iha⟩, Or.inr ⟨⟨hb1, hb2⟩, ihb⟩⟩

def isUpperTwinFast (q : Nat) : Bool :=
  decide (7 ≤ q) && decide (q % 6 = 1) && noDivPair6 (q - 2) q 42 5

theorem isUpperTwinFast_sound {q : Nat} (h : isUpperTwinFast q = true) :
    DubnerConjecture.IsTwinPrime q := by
  simp only [isUpperTwinFast, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h7, hq6⟩, hpair⟩ := h
  obtain ⟨ha, hb⟩ := noDivPair6_imp (q - 2) q (by omega) 42 5 hpair
  have hpa : (q - 2).Prime := prime_of_noDiv6 (by omega) (by omega) (by omega) ha
  have hpb : q.Prime := prime_of_noDiv6 (by omega) (by omega) (by omega) hb
  exact ⟨hpb, Or.inl hpa⟩

def isLowerTwin6 (p : Nat) : Bool :=
  isPrime6 p && isPrime6 (p + 2)

theorem isLowerTwin6_sound {p : Nat} (h : isLowerTwin6 p = true) :
    DubnerConjecture.IsTwinPrime p := by
  simp only [isLowerTwin6, Bool.and_eq_true] at h
  exact ⟨isPrime6_sound h.1, Or.inr (isPrime6_sound h.2)⟩

def allLowerTwins : List Nat → Bool
  | [] => true
  | p :: ps => isLowerTwin6 p && allLowerTwins ps

def GoalAt (n : Nat) : Prop :=
  ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

def hasPair (n : Nat) : List Nat → Bool
  | [] => false
  | p :: ps => (decide (p ≤ n) && isUpperTwinFast (n - p)) || hasPair n ps

theorem hasPair_sound (n : Nat) :
    ∀ ps, allLowerTwins ps = true → hasPair n ps = true → GoalAt n := by
  intro ps
  induction ps with
  | nil =>
    intro _ h
    simp [hasPair] at h
  | cons p ps ih =>
    intro hall h
    simp only [allLowerTwins, Bool.and_eq_true] at hall
    simp only [hasPair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, hq⟩ | hrest
    · exact ⟨p, n - p, isLowerTwin6_sound hall.1, isUpperTwinFast_sound hq, by omega⟩
    · exact ih hall.2 hrest

def OkRange (b c : Nat) : Prop :=
  ∀ i, i < c → GoalAt (b + 6 * i)

def checkRange (b : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | c + 1, ps => hasPair b ps && checkRange (b + 6) c ps

theorem checkRange_sound (ps : List Nat) (hps : allLowerTwins ps = true) :
    ∀ c b, checkRange b c ps = true → OkRange b c := by
  intro c
  induction c with
  | zero =>
    intro b _ i hi
    omega
  | succ c ih =>
    intro b h i hi
    simp only [checkRange, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact hasPair_sound b ps hps h.1
    · have hsub : GoalAt (b + 6 + 6 * i) := ih (b + 6) h.2 i (by omega)
      have heq : b + 6 + 6 * i = b + 6 * (i + 1) := by omega
      rwa [heq] at hsub

theorem okRange_join {b b2 c1 c2 c3 : Nat} (hb : b + 6 * c1 = b2) (hc : c1 + c2 = c3)
    (h1 : OkRange b c1) (h2 : OkRange b2 c2) : OkRange b c3 := by
  intro i hi
  by_cases hlt : i < c1
  · exact h1 i hlt
  · have hsub : i - c1 < c2 := by omega
    have heq : b + 6 * i = b2 + 6 * (i - c1) := by omega
    rw [heq]
    exact h2 (i - c1) hsub

def cands : List Nat :=
  [5, 11, 17, 29, 41, 59, 107, 71, 101, 137, 191, 149, 197, 179, 227, 347, 281, 431, 311, 269,
   239, 617, 461, 827, 419, 857, 521, 641, 569, 1277, 1031, 821, 1427, 599, 1607, 1487, 809,
   1061, 1667, 881, 1787, 1049, 1151, 1997, 1019, 659, 1877, 1301, 1871, 1091, 1451, 2081, 1697,
   2087, 2027, 2237, 2267, 1319, 1229, 1619, 2687, 3167, 1721, 2657, 3257, 1481, 3251, 3917,
   6197, 2141, 3461, 1289, 3467, 3527, 2111, 3821, 4157, 3767, 4637, 2591, 2711, 4127, 4337,
   2381, 4517, 3557, 2129, 3851, 2729, 2309, 3299, 7757, 4241, 3329, 1931, 3119, 5417, 2801,
   4547, 3539, 7457, 4787, 3389, 5021, 1949, 8837, 5231, 5657, 3371, 3581, 8087, 4217, 3929,
   5741, 2339, 4271, 7307, 4091, 4721]

set_option maxHeartbeats 2000000 in
theorem all_ok : OkRange 31002 5167 := by
  have hc : allLowerTwins cands = true := by decide +kernel
  have c0 : checkRange 31002 520 cands = true := by decide +kernel
  have c1 : checkRange 34122 520 cands = true := by decide +kernel
  have c2 : checkRange 37242 520 cands = true := by decide +kernel
  have c3 : checkRange 40362 520 cands = true := by decide +kernel
  have c4 : checkRange 43482 520 cands = true := by decide +kernel
  have c5 : checkRange 46602 520 cands = true := by decide +kernel
  have c6 : checkRange 49722 520 cands = true := by decide +kernel
  have c7 : checkRange 52842 520 cands = true := by decide +kernel
  have c8 : checkRange 55962 520 cands = true := by decide +kernel
  have c9 : checkRange 59082 487 cands = true := by decide +kernel
  have h0 := checkRange_sound cands hc 520 31002 c0
  have h1 := checkRange_sound cands hc 520 34122 c1
  have h2 := checkRange_sound cands hc 520 37242 c2
  have h3 := checkRange_sound cands hc 520 40362 c3
  have h4 := checkRange_sound cands hc 520 43482 c4
  have h5 := checkRange_sound cands hc 520 46602 c5
  have h6 := checkRange_sound cands hc 520 49722 c6
  have h7 := checkRange_sound cands hc 520 52842 c7
  have h8 := checkRange_sound cands hc 520 55962 c8
  have h9 := checkRange_sound cands hc 487 59082 c9
  have a1 := okRange_join rfl rfl h0 h1
  have a2 := okRange_join rfl rfl a1 h2
  have a3 := okRange_join rfl rfl a2 h3
  have a4 := okRange_join rfl rfl a3 h4
  have a5 := okRange_join rfl rfl a4 h5
  have a6 := okRange_join rfl rfl a5 h6
  have a7 := okRange_join rfl rfl a6 h7
  have a8 := okRange_join rfl rfl a7 h8
  exact okRange_join rfl rfl a8 h9

theorem solution_aux : OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ hmod
  have hi : (n - 31002) / 6 < 5167 := by omega
  have hn : n = 31002 + 6 * ((n - 31002) / 6) := by omega
  rw [hn]
  exact all_ok ((n - 31002) / 6) hi

end OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1.H1 :=
  OMA.P_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H2_R1_H1.solution_aux
