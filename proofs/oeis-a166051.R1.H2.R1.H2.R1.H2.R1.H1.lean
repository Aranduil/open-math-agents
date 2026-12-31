import OMAReductions.R_oeis_a166051_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a166051.R1.H2.R1.H2.R1.H2.R1.H1:
-- Only 19 values k = 24*t + 21 (t ∈ [19, 37]) lie in (465, 930].
-- Eight are divisible by 9 (not squarefree), eight fail the Jacobi-symbol hypotheses,
-- and the three survivors have explicit witnesses verified via Euler's criterion:
--   k = 597: u = 34 (sum = -1), k = 669: u = 70 (sum = -1), k = 861: u = 109 (sum = -1).
-- Agent: Antigravity
-- Model: Gemini

private def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, n =>
    if n = 0 then 1 % m
    else
      let h := powMod m fuel ((b * b) % m) (n / 2)
      if n % 2 = 0 then h else (b * h) % m

private lemma powMod_eq (m : ℕ) :
    ∀ (fuel b n : ℕ), n < 2 ^ fuel → powMod m fuel b n = b ^ n % m
  | 0, b, n, hn => by
    have : n = 0 := by omega
    subst this; simp [powMod]
  | fuel + 1, b, n, hn => by
    unfold powMod
    split_ifs with h0 h2
    · subst h0; simp
    · have ih := powMod_eq m fuel ((b * b) % m) (n / 2) (by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega)
      rw [ih]
      have hne : n = 2 * (n / 2) := by omega
      conv_rhs => rw [hne, pow_mul, sq]
      rw [Nat.pow_mod (b * b % m), Nat.mod_mod, ← Nat.pow_mod]
    · have ih := powMod_eq m fuel ((b * b) % m) (n / 2) (by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega)
      rw [ih]
      have hne : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [hne, pow_succ', pow_mul, sq]
      dsimp only; rw [Nat.mul_mod b ((b * b) ^ (n / 2)), Nat.pow_mod (b * b) (n / 2), Nat.pow_mod (b * b % m) (n / 2), Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, Nat.mul_mod b, Nat.mod_mod, ← Nat.mul_mod]

private def legB (p : ℕ) (i : ℕ) : ℤ :=
  if i % p = 0 then 0 else if powMod p 9 i (p / 2) = 1 then 1 else -1

private lemma legB_eq_jacobiSym {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hp_lt : p < 1024) (i : ℕ) :
    legB p i = jacobiSym (i : ℤ) p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym (p := p)]
  unfold legB
  have hpow_eq : powMod p 9 i (p / 2) = i ^ (p / 2) % p := powMod_eq p 9 i (p / 2) (by norm_num; omega)
  by_cases hdvd : i % p = 0
  · simp only [hdvd, ↓reduceIte]
    symm
    exact legendreSym.eq_zero_iff p i |>.mpr (by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast Nat.dvd_of_mod_eq_zero hdvd)
  · simp only [hdvd, ↓reduceIte, hpow_eq]
    have hndvd : ¬ p ∣ i := fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
    have hnz : (i : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hndvd
    have heuler : (legendreSym p (i : ℤ) : ZMod p) = (i : ZMod p) ^ (p / 2) := by
      simpa using legendreSym.eq_pow p (i : ℤ)
    have hcast : ((i ^ (p / 2) % p : ℕ) : ZMod p) = (i : ZMod p) ^ (p / 2) := by
      rw [ZMod.natCast_mod, Nat.cast_pow]
    have hval := legendreSym.eq_one_or_neg_one p (a := (i : ℤ)) (by rw [ne_eq, Int.cast_natCast]; exact hnz)
    rcases hval with h1 | hm1
    · have hmod1 : (i ^ (p / 2) % p : ℕ) = 1 := by
        have hzeq : ((i ^ (p / 2) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
          rw [hcast, ← heuler, h1]; simp
        have h1lt : 1 < p := hp.one_lt
        have hmlt : i ^ (p / 2) % p < p := Nat.mod_lt _ hp.pos
        have := (ZMod.natCast_eq_natCast_iff (i ^ (p / 2) % p) 1 p).mp (by simpa using hzeq)
        rw [Nat.ModEq, Nat.mod_eq_of_lt hmlt, Nat.mod_eq_of_lt h1lt] at this
        exact this
      simp [hmod1, h1]
    · have hmod_ne1 : (i ^ (p / 2) % p : ℕ) ≠ 1 := by
        intro heq1
        have hzeq : (-1 : ZMod p) = (1 : ZMod p) := by
          have : (legendreSym p (i : ℤ) : ZMod p) = ((i ^ (p / 2) % p : ℕ) : ZMod p) := by
            rw [heuler, hcast]
          rw [hm1, heq1] at this; simpa using this
        have h2dvd : (p : ℤ) ∣ 2 := by
          have : ((2 : ℤ) : ZMod p) = 0 := by
            have := sub_eq_zero.mpr hzeq.symm
            simpa [sub_neg_eq_add, one_add_one_eq_two] using this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp this
        have hple2 : p ≤ 2 := by exact_mod_cast Int.le_of_dvd (by norm_num) h2dvd
        have := hp.two_le; omega
      simp [hmod_ne1, hm1]

private lemma sum_Icc_eq_list_sum (f : ℕ → ℤ) (u : ℕ) :
    ∑ i ∈ Finset.Icc 1 u, f i = ((List.range' 1 u).map f).sum := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih,
        show List.range' 1 (u + 1) = List.range' 1 u ++ [u + 1] by simp [List.range'_concat, Nat.add_comm],
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private lemma sum_jacobi_597 : ∑ i ∈ Finset.Icc (1 : ℕ) 34, jacobiSym (i : ℤ) 597 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 597 = legB 3 i * legB 199 i := by
    intro i
    rw [show (597 : ℕ) = 3 * 199 by norm_num, jacobiSym.mul_right,
        legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num),
        legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have h : ((List.range' 1 34).map (fun i => legB 3 i * legB 199 i)).sum = -1 := by decide
  rw [h]; norm_num

private lemma sum_jacobi_669 : ∑ i ∈ Finset.Icc (1 : ℕ) 70, jacobiSym (i : ℤ) 669 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 669 = legB 3 i * legB 223 i := by
    intro i
    rw [show (669 : ℕ) = 3 * 223 by norm_num, jacobiSym.mul_right,
        legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num),
        legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have h0 : ((List.range' 1 35).map (fun i => legB 3 i * legB 223 i)).sum = 6 := by decide
  have h1 : ((List.range' 36 35).map (fun i => legB 3 i * legB 223 i)).sum = -7 := by decide
  have hsp : List.range' 1 70 = List.range' 1 35 ++ List.range' 36 35 := by decide
  rw [hsp, List.map_append, List.sum_append, h0, h1]; norm_num


private lemma sum_jacobi_861 : ∑ i ∈ Finset.Icc (1 : ℕ) 109, jacobiSym (i : ℤ) 861 < 0 := by
  have heq : ∀ i : ℕ, jacobiSym (i : ℤ) 861 = legB 3 i * legB 7 i * legB 41 i := by
    intro i
    rw [show (861 : ℕ) = (3 * 7) * 41 by norm_num, jacobiSym.mul_right, jacobiSym.mul_right,
        legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num),
        legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num),
        legB_eq_jacobiSym (by norm_num) (by norm_num) (by norm_num)]
  rw [sum_Icc_eq_list_sum, List.map_congr_left (fun i _ => heq i)]
  have h0 : ((List.range' 1 40).map (fun i => legB 3 i * legB 7 i * legB 41 i)).sum = 1 := by decide
  have h1 : ((List.range' 41 40).map (fun i => legB 3 i * legB 7 i * legB 41 i)).sum = 4 := by decide
  have h2 : ((List.range' 81 29).map (fun i => legB 3 i * legB 7 i * legB 41 i)).sum = -6 := by decide
  have hsp : List.range' 1 109 = (List.range' 1 40 ++ List.range' 41 40) ++ List.range' 81 29 := by decide
  rw [hsp, List.map_append, List.map_append, List.sum_append, List.sum_append, h0, h1, h2]; norm_num


theorem OMA.solution :
    OMA.R_oeis_a166051_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hmod hsqf hj7 hj57 hj711 hj1113
  have hk_cases : k = 477 ∨ k = 501 ∨ k = 525 ∨ k = 549 ∨ k = 573 ∨ k = 597 ∨
      k = 621 ∨ k = 645 ∨ k = 669 ∨ k = 693 ∨ k = 717 ∨ k = 741 ∨ k = 765 ∨
      k = 789 ∨ k = 813 ∨ k = 837 ∨ k = 861 ∨ k = 885 ∨ k = 909 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h11 : jacobiSym 11 501 = -1 := by norm_num
    have h13 : jacobiSym 13 501 = -1 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 5).not_isUnit (hsqf 5 (by norm_num))
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h7 : jacobiSym 7 573 = -1 := by norm_num
    omega
  · exact ⟨34, by norm_num, by norm_num, sum_jacobi_597⟩
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h11 : jacobiSym 11 645 = -1 := by norm_num
    have h13 : jacobiSym 13 645 = -1 := by norm_num
    omega
  · exact ⟨70, by norm_num, by norm_num, sum_jacobi_669⟩
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h7 : jacobiSym 7 717 = -1 := by norm_num
    omega
  · exfalso; have h7 : jacobiSym 7 741 = -1 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exfalso; have h7 : jacobiSym 7 789 = -1 := by norm_num
    omega
  · exfalso; have h11 : jacobiSym 11 813 = -1 := by norm_num
    have h13 : jacobiSym 13 813 = -1 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
  · exact ⟨109, by norm_num, by norm_num, sum_jacobi_861⟩
  · exfalso; have h7 : jacobiSym 7 885 = -1 := by norm_num
    omega
  · exfalso; exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by norm_num))
