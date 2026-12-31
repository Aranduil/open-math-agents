import OMAReductions.R_oeis_a093600_R1_H2_R1_H1_R1

namespace OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2

private def sumFracExact (n : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, k =>
    if 1 ≤ k && k ≤ n && (Nat.gcd k n == 1) then (1, k * k) else (0, 1)
  | d + 1, k =>
    if n < k then (0, 1)
    else
      let l := sumFracExact n d k
      let r := sumFracExact n d (k + 2 ^ d)
      (l.1 * r.2 + r.1 * l.2, l.2 * r.2)

private def sumFracMod (n mod : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, k =>
    if 1 ≤ k && k ≤ n && (Nat.gcd k n == 1) then (1 % mod, (k * k) % mod) else (0, 1 % mod)
  | d + 1, k =>
    if n < k then (0, 1 % mod)
    else
      let l := sumFracMod n mod d k
      let r := sumFracMod n mod d (k + 2 ^ d)
      ((l.1 * r.2 + r.1 * l.2) % mod, (l.2 * r.2) % mod)

private lemma sumFracMod_eq (n mod : ℕ) : ∀ d k,
    (sumFracMod n mod d k).1 = (sumFracExact n d k).1 % mod ∧
    (sumFracMod n mod d k).2 = (sumFracExact n d k).2 % mod := by
  intro d
  induction d with
  | zero =>
    intro k
    simp only [sumFracMod, sumFracExact]
    split_ifs <;> simp
  | succ d ih =>
    intro k
    simp only [sumFracMod, sumFracExact]
    split_ifs with hgt
    · simp
    · have hl := ih k
      have hr := ih (k + 2 ^ d)
      constructor
      · rw [hl.1, hl.2, hr.1, hr.2]
        simp [Nat.add_mod, Nat.mul_mod]
      · rw [hl.2, hr.2]
        simp [Nat.mul_mod]

private lemma sumFracExact_inv (n : ℕ) : ∀ d k,
    Nat.Coprime (sumFracExact n d k).2 n ∧
    (sumFracExact n d k).2 ≠ 0 ∧
    ((sumFracExact n d k).1 : ℚ) / ((sumFracExact n d k).2 : ℚ) =
      ∑ j ∈ (Finset.Ico k (k + 2 ^ d)).filter (fun j => 1 ≤ j ∧ j ≤ n ∧ Nat.Coprime j n),
        (1 : ℚ) / ((j : ℚ) ^ 2) := by
  intro d
  induction d with
  | zero =>
    intro k
    simp only [sumFracExact, Nat.pow_zero]
    have hIco : Finset.Ico k (k + 1) = {k} := by ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hIco]
    by_cases hc : 1 ≤ k ∧ k ≤ n ∧ Nat.Coprime k n
    · have hcond : (decide (1 ≤ k) && decide (k ≤ n) && (Nat.gcd k n == 1)) = true := by
        simp [hc.1, hc.2.1, Nat.Coprime.gcd_eq_one hc.2.2]
      rw [if_pos hcond, Finset.filter_singleton, if_pos hc]
      exact ⟨hc.2.2.mul_left hc.2.2, mul_ne_zero (by omega) (by omega), by simp [sq]⟩
    · have hcond : (decide (1 ≤ k) && decide (k ≤ n) && (Nat.gcd k n == 1)) = false := by
        by_contra h
        have ht : (decide (1 ≤ k) && decide (k ≤ n) && (Nat.gcd k n == 1)) = true := Bool.eq_true_of_not_eq_false h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
        exact hc ⟨ht.1.1, ht.1.2, ht.2⟩
      rw [if_neg (by simp [hcond]), Finset.filter_singleton, if_neg hc]
      exact ⟨Nat.coprime_one_left n, one_ne_zero, by simp⟩
  | succ d ih =>
    intro k
    simp only [sumFracExact]
    split_ifs with hgt
    · refine ⟨Nat.coprime_one_left n, one_ne_zero, ?_⟩
      simp only [Nat.cast_zero, Nat.cast_one, zero_div]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      omega
    · rcases ih k with ⟨hcl, hnl, hrl⟩
      rcases ih (k + 2 ^ d) with ⟨hcr, hnr, hrr⟩
      refine ⟨hcl.mul_left hcr, mul_ne_zero hnl hnr, ?_⟩
      have hunion : Finset.Ico k (k + 2 ^ (d + 1)) =
          Finset.Ico k (k + 2 ^ d) ∪ Finset.Ico (k + 2 ^ d) (k + 2 ^ d + 2 ^ d) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint ((Finset.Ico k (k + 2 ^ d)).filter (fun j => 1 ≤ j ∧ j ≤ n ∧ Nat.Coprime j n))
          ((Finset.Ico (k + 2 ^ d) (k + 2 ^ d + 2 ^ d)).filter (fun j => 1 ≤ j ∧ j ≤ n ∧ Nat.Coprime j n)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj1 hj2; omega
      rw [hunion, Finset.filter_union, Finset.sum_union hdisj, ← hrl, ← hrr]
      have hbl : ((sumFracExact n d k).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hnl
      have hbr : ((sumFracExact n d (k + 2 ^ d)).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hnr
      push_cast
      field_simp [hbl, hbr]

private lemma not_dvd_abstract {n e M A B : ℕ} (he : 4 ≤ e) (hM : M ∣ n)
    (hcopB : Nat.Coprime B n) (hBne : B ≠ 0)
    (hS : (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), (1 : ℚ) / ((k : ℚ) ^ 2)) = (A : ℚ) / (B : ℚ))
    (hmod : A % M ^ 3 ≠ 0) : ¬ (n : ℤ) ^ (e - 1) ∣ OMA.S_oeis_a093600.b n := by
  intro hdvd
  set S : ℚ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), (1 : ℚ) / ((k : ℚ) ^ 2)
  have hq : (S.num : ℚ) / (S.den : ℚ) = (A : ℚ) / (B : ℚ) := by rw [Rat.num_div_den, hS]
  have hcrossQ : (S.num : ℚ) * (B : ℚ) = (A : ℚ) * (S.den : ℚ) := by
    have hdne : (S.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.den_nz
    have hbne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hBne
    exact (div_eq_div_iff hdne hbne).mp hq
  have hcrossZ : S.num * (B : ℤ) = (A : ℤ) * (S.den : ℤ) := by exact_mod_cast hcrossQ
  have hden_dvd_B : S.den ∣ B := by
    have h1 : (S.den : ℤ) ∣ S.num * (B : ℤ) := ⟨A, by linarith⟩
    have h2 : S.den ∣ S.num.natAbs * B := by
      have := Int.natAbs_dvd_natAbs.mpr h1
      simpa [Int.natAbs_mul] using this
    exact S.reduced.symm.dvd_of_dvd_mul_left h2
  have hM3_dvd_num : (M : ℤ) ^ 3 ∣ S.num := by
    have h1 : (M : ℤ) ^ 3 ∣ (n : ℤ) ^ 3 := pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hM) 3
    have h2 : (n : ℤ) ^ 3 ∣ (n : ℤ) ^ (e - 1) := pow_dvd_pow (n : ℤ) (by omega)
    exact dvd_trans (dvd_trans h1 h2) hdvd
  have hM3_dvd_mul : M ^ 3 ∣ A * S.den := by
    have h1 : (M : ℤ) ^ 3 ∣ (A : ℤ) * (S.den : ℤ) := by
      rw [← hcrossZ]; exact dvd_mul_of_dvd_left hM3_dvd_num _
    exact_mod_cast h1
  have hcop_M3_den : Nat.Coprime (M ^ 3) S.den := by
    have hBM : Nat.Coprime B M := hcopB.coprime_dvd_right hM
    have hdenM : Nat.Coprime S.den M := hBM.coprime_dvd_left hden_dvd_B
    exact (hdenM.pow_right 3).symm
  have hM3_dvd_A : M ^ 3 ∣ A := hcop_M3_den.dvd_of_dvd_mul_right hM3_dvd_mul
  exact hmod (Nat.mod_eq_zero_of_dvd hM3_dvd_A)

private lemma not_dvd_of_mod_ne {n e M : ℕ} (hn : n ≤ 300) (he : 4 ≤ e) (hM : M ∣ n)
    (hmod : (sumFracMod n (M ^ 3) 9 1).1 ≠ 0) :
    ¬ (n : ℤ) ^ (e - 1) ∣ OMA.S_oeis_a093600.b n := by
  rw [(sumFracMod_eq n (M ^ 3) 9 1).1] at hmod
  rcases sumFracExact_inv n 9 1 with ⟨hcopB, hBne, hrat⟩
  have hfilt : (Finset.Ico 1 (1 + 2 ^ 9)).filter (fun j => 1 ≤ j ∧ j ≤ n ∧ Nat.Coprime j n) =
      (Finset.Icc 1 n).filter (fun j => Nat.Coprime j n) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hfilt] at hrat
  exact not_dvd_abstract he hM hcopB hBne hrat.symm hmod

private def stripP (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, m => if m % p == 0 then p * stripP p fuel (m / p) else 1

private lemma stripP_dvd (p : ℕ) : ∀ fuel m, stripP p fuel m ∣ m := by
  intro fuel
  induction fuel with
  | zero => intro m; exact one_dvd m
  | succ fuel ih =>
    intro m
    simp only [stripP]
    split_ifs with h
    · simp only [beq_iff_eq] at h
      rcases Nat.dvd_of_mod_eq_zero h with ⟨q, rfl⟩
      by_cases hp : p = 0
      · subst hp; simp
      · rw [Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hp)]
        exact Nat.mul_dvd_mul_left p (ih q)
    · exact one_dvd m

private def anyPow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => anyPow2 P d lo || anyPow2 P d (lo + 2 ^ d)

private lemma anyPow2_spec (P : ℕ → Bool) : ∀ d lo,
    anyPow2 P d lo = true → ∃ x, lo ≤ x ∧ x < lo + 2 ^ d ∧ P x = true := by
  intro d
  induction d with
  | zero => intro lo h; exact ⟨lo, le_rfl, by omega, h⟩
  | succ d ih =>
    intro lo h
    simp only [anyPow2, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rcases ih lo h1 with ⟨x, hx1, hx2, hx3⟩; exact ⟨x, hx1, by omega, hx3⟩
    · rcases ih (lo + 2 ^ d) h2 with ⟨x, hx1, hx2, hx3⟩; exact ⟨x, by omega, by omega, hx3⟩

private def allPow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allPow2 P d lo && allPow2 P d (lo + 2 ^ d)

private lemma allPow2_spec (P : ℕ → Bool) : ∀ d lo,
    allPow2 P d lo = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → P x = true := by
  intro d
  induction d with
  | zero =>
    intro lo h x h1 h2
    have hx : x = lo := by omega
    subst hx; exact h
  | succ d ih =>
    intro lo h x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hx : x < lo + 2 ^ d
    · exact ih lo h.1 x h1 hx
    · exact ih (lo + 2 ^ d) h.2 x (by omega) (by omega)

private def goodP (n p : ℕ) : Bool :=
  if p ≤ n && (n % p == 0) then
    let M := stripP p 9 n
    (sumFracMod n (M ^ 3) 9 1).1 != 0
  else false

private def checkPred (n : ℕ) : Bool :=
  if 150 < n && n ≤ 300 && (n % 2 == 1) then anyPow2 (goodP n) 9 2 else true

private lemma check_part1 : allPow2 checkPred 6 151 = true := by decide
private lemma check_part2 : allPow2 checkPred 6 215 = true := by decide
private lemma check_part3 : allPow2 checkPred 5 279 = true := by decide

end OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a093600_R1_H2_R1_H1_R1.H2 := by
  intro n e hlo hle _ hodd he hdvd
  exfalso
  have hmod2 : n % 2 = 1 := by rcases hodd with ⟨k, rfl⟩; omega
  have hchk : OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.checkPred n = true := by
    by_cases h1 : n < 215
    · exact OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.allPow2_spec _ 6 151
        OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.check_part1 n (by omega) (by omega)
    · by_cases h2 : n < 279
      · exact OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.allPow2_spec _ 6 215
          OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.check_part2 n (by omega) (by omega)
      · exact OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.allPow2_spec _ 5 279
          OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.check_part3 n (by omega) (by omega)
  simp only [OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.checkPred] at hchk
  have hcond : (decide (150 < n) && decide (n ≤ 300) && (n % 2 == 1)) = true := by
    simp [hlo, hle, hmod2]
  rw [if_pos hcond] at hchk
  rcases OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.anyPow2_spec _ 9 2 hchk with ⟨p, _, _, hp⟩
  simp only [OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.goodP] at hp
  split_ifs at hp with hdiv
  simp only [bne_iff_ne] at hp
  exact OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.not_dvd_of_mod_ne hle he
    (OMA.P_oeis_a093600_R1_H2_R1_H1_R1_H2.stripP_dvd p 9 n) hp hdvd
