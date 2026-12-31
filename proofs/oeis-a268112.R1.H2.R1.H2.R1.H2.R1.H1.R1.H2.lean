import OMAReductions.R_oeis_a268112_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

namespace OMA_A268112_H2

private def wExact : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let p := wExact k
    let s := (k + 1) * (k + 1)
    (p.1 * s + p.2, p.2 * s)

private def wMod (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1 % m)
  | k + 1 =>
    let p := wMod m k
    let s := (k + 1) * (k + 1)
    ((p.1 * s + p.2) % m, (p.2 * s) % m)

private lemma wMod_eq (m : ℕ) : ∀ k : ℕ, wMod m k = ((wExact k).1 % m, (wExact k).2 % m)
  | 0 => by simp [wMod, wExact]
  | k + 1 => by
    have ih := wMod_eq m k
    simp only [wMod, wExact, ih]
    refine Prod.ext ?_ ?_
    · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
    · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma wExact_snd : ∀ k : ℕ, (wExact k).2 = (Nat.factorial k) ^ 2
  | 0 => by simp [wExact]
  | k + 1 => by
    have ih := wExact_snd k
    simp only [wExact, ih, Nat.factorial_succ]
    ring

private lemma wExact_snd_pos (k : ℕ) : 0 < (wExact k).2 := by
  rw [wExact_snd]
  exact pow_pos (Nat.factorial_pos k) 2

private lemma sum_inv_sq_eq :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, ((i : ℚ) ^ 2)⁻¹ = ((wExact k).1 : ℚ) / ((wExact k).2 : ℚ)
  | 0 => by simp [wExact]
  | k + 1 => by
    have ih := sum_inv_sq_eq k
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have hpos : ((wExact k).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (wExact_snd_pos k))
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [wExact]
    field_simp [hpos, hk]
    push_cast
    ring

private lemma wMod_eq_zero_of_dvd {p : ℕ} (hp : p.Prime)
    (hdiv : (p : ℤ) ^ 3 ∣ (∑ i ∈ Finset.Icc 1 (p - 1), ((i : ℚ) ^ 2)⁻¹).num) :
    (wMod (p ^ 3) (p - 1)).1 = 0 := by
  set q : ℚ := ∑ i ∈ Finset.Icc 1 (p - 1), ((i : ℚ) ^ 2)⁻¹
  set A : ℕ := (wExact (p - 1)).1
  set B : ℕ := (wExact (p - 1)).2
  have hBpos : 0 < B := wExact_snd_pos (p - 1)
  have hBne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hBpos)
  have hqAB : q = (A : ℚ) / (B : ℚ) := sum_inv_sq_eq (p - 1)
  have hqnd : (q.num : ℚ) / (q.den : ℚ) = (A : ℚ) / (B : ℚ) := by
    rw [Rat.num_div_den, hqAB]
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcrossQ : (q.num : ℚ) * (B : ℚ) = (A : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hden_ne hBne).mp hqnd
  have hcrossZ : q.num * (B : ℤ) = (A : ℤ) * (q.den : ℤ) := by
    exact_mod_cast hcrossQ
  have hcrossN : q.num.natAbs * B = A * q.den := by
    have h := congrArg Int.natAbs hcrossZ
    simpa [Int.natAbs_mul] using h
  have hden_dvd_B : q.den ∣ B := by
    have h1 : q.den ∣ q.num.natAbs * B := ⟨A, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left h1
  have hp_not_dvd_fact : ¬ p ∣ Nat.factorial (p - 1) := by
    rw [hp.dvd_factorial]
    have := hp.two_le
    omega
  have hcop_fact : Nat.Coprime p (Nat.factorial (p - 1)) :=
    hp.coprime_iff_not_dvd.mpr hp_not_dvd_fact
  have hcop_B : Nat.Coprime (p ^ 3) B := by
    rw [show B = (Nat.factorial (p - 1)) ^ 2 from wExact_snd (p - 1)]
    exact (hcop_fact.pow_left 3).pow_right 2
  have hcop_den : Nat.Coprime (p ^ 3) q.den := hcop_B.coprime_dvd_right hden_dvd_B
  have hp3_dvd_num : p ^ 3 ∣ q.num.natAbs := by
    have hdiv' : ((p ^ 3 : ℕ) : ℤ) ∣ q.num := by simpa using hdiv
    exact Int.natCast_dvd.mp hdiv'
  have hp3_dvd_A : p ^ 3 ∣ A := by
    have h1 : p ^ 3 ∣ A * q.den := by
      rw [← hcrossN]
      exact dvd_mul_of_dvd_left hp3_dvd_num B
    exact hcop_den.dvd_of_dvd_mul_right h1
  have hmod : A % (p ^ 3) = 0 := Nat.mod_eq_zero_of_dvd hp3_dvd_A
  rw [wMod_eq]
  exact hmod

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n fuel (d + 1)

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false else noDivFrom n n 2

private lemma noDivFrom_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ fuel d : ℕ, 2 ≤ d → noDivFrom p fuel d = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
    unfold noDivFrom
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      have hsq : d * d ≤ p := Nat.le_of_not_lt h1
      have hlt : d < p := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    · exact noDivFrom_of_prime hp fuel (d + 1) (by omega)

private lemma isPrimeBool_of_prime {p : ℕ} (hp : p.Prime) : isPrimeBool p = true := by
  unfold isPrimeBool
  have h2 := hp.two_le
  rw [if_neg (by omega)]
  exact noDivFrom_of_prime hp p 2 (by omega)

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k + 1 =>
    (if isPrimeBool p then (wMod (p ^ 3) (p - 1)).1 != 0 else true) &&
    checkRange (p + 1) k

private lemma checkRange_spec :
    ∀ (k lo p : ℕ), checkRange lo k = true → lo ≤ p → p < lo + k →
      isPrimeBool p = true → (wMod (p ^ 3) (p - 1)).1 ≠ 0
  | 0, _, _, _, hlo, hhi, _ => by omega
  | k + 1, lo, p, hchk, hlo, hhi, hp => by
    simp only [checkRange, Bool.and_eq_true] at hchk
    by_cases heq : p = lo
    · subst heq
      have h1 := hchk.1
      rw [hp, if_pos rfl] at h1
      simpa using h1
    · exact checkRange_spec k (lo + 1) p hchk.2 (by omega) (by omega) hp

private lemma check_151_300 : checkRange 151 150 = true := by decide +kernel

end OMA_A268112_H2

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p hlo hhi hp _ _ _ hdiv
  have h0 := OMA_A268112_H2.wMod_eq_zero_of_dvd hp hdiv
  have hne := OMA_A268112_H2.checkRange_spec 150 151 p OMA_A268112_H2.check_151_300
    (by omega) (by omega) (OMA_A268112_H2.isPrimeBool_of_prime hp)
  exact hne h0
