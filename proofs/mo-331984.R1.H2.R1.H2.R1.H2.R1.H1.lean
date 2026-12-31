import OMAReductions.R_mo_331984_R1_H2_R1_H2_R1_H2_R1

namespace OMA.P_mo_331984_R1_H2_R1_H2_R1_H2_R1_H1

private def noDiv (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d = 0 then false
    else noDiv n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDiv n 2 50

private lemma noDiv_true : ∀ fuel n d, noDiv n d fuel = true →
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ k ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro n d _ k h1 h2; omega
  | succ fuel ih =>
    intro n d hnd k h1 h2 hsq hdvd
    simp only [noDiv] at hnd
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul h1 h1
      omega
    · rw [if_neg hgt] at hnd
      by_cases hmod : n % d = 0
      · rw [if_pos hmod] at hnd; cases hnd
      · rw [if_neg hmod] at hnd
        by_cases hkd : k = d
        · subst hkd; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih n (d + 1) hnd k (by omega) (by omega) hsq hdvd

private lemma noDiv_false : ∀ fuel n d, noDiv n d fuel = false →
    ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro n d h; simp [noDiv] at h
  | succ fuel ih =>
    intro n d hnd
    simp only [noDiv] at hnd
    by_cases hgt : d * d > n
    · rw [if_pos hgt] at hnd; cases hnd
    · rw [if_neg hgt] at hnd
      by_cases hmod : n % d = 0
      · exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero hmod⟩
      · rw [if_neg hmod] at hnd
        rcases ih n (d + 1) hnd with ⟨k, h1, h2, h3⟩
        exact ⟨k, by omega, h2, h3⟩

private lemma isPrimeB_true {n : ℕ} (hn : n ≤ 2400) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h2, hnd⟩
  by_contra hnp
  have hmf_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt : n.minFac < 2 + 50 := by nlinarith
  exact noDiv_true 50 n 2 hnd n.minFac hmf_ge hmf_lt hmf_sq (Nat.minFac_dvd n)

private lemma isPrimeB_of_prime {n : ℕ} (hp : n.Prime) : isPrimeB n = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, ?_⟩
  by_contra hfalse
  have hnd : noDiv n 2 50 = false := Bool.eq_false_iff.mpr hfalse
  rcases noDiv_false 50 n 2 hnd with ⟨k, h2, hsq, hdvd⟩
  rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl
  · omega
  · have : 2 * k ≤ k * k := Nat.mul_le_mul_right k h2
    omega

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
    · rcases ih lo h1 with ⟨x, hx1, hx2, hx3⟩
      exact ⟨x, hx1, by omega, hx3⟩
    · rcases ih (lo + 2 ^ d) h2 with ⟨x, hx1, hx2, hx3⟩
      exact ⟨x, by omega, by omega, hx3⟩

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

private def checkPred (p : ℕ) : Bool :=
  if 600 < p ∧ p ≤ 1200 ∧ isPrimeB p = true then
    anyPow2 (fun a => isPrimeB a && isPrimeB (2 * p - a)) 6 2
  else true

private lemma check_all : allPow2 checkPred 10 601 = true := by decide

end OMA.P_mo_331984_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_331984_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hle hp hnoab _
  exfalso
  have hpb := OMA.P_mo_331984_R1_H2_R1_H2_R1_H2_R1_H1.isPrimeB_of_prime hp
  have hchk := OMA.P_mo_331984_R1_H2_R1_H2_R1_H2_R1_H1.allPow2_spec
    OMA.P_mo_331984_R1_H2_R1_H2_R1_H2_R1_H1.checkPred 10 601
    OMA.P_mo_331984_R1_H2_R1_H2_R1_H2_R1_H1.check_all p (by omega) (by omega)
  simp only [OMA.P_mo_331984_R1_H2_R1_H2_R1_H2_R1_H1.checkPred] at hchk
  rw [if_pos ⟨hlo, hle, hpb⟩] at hchk
  rcases OMA.P_mo_331984_R1_H2_R1_H2_R1_H2_R1_H1.anyPow2_spec _ 6 2 hchk with ⟨a, ha1, ha2, hab⟩
  simp only [Bool.and_eq_true] at hab
  have ha_p := OMA.P_mo_331984_R1_H2_R1_H2_R1_H2_R1_H1.isPrimeB_true (by omega) hab.1
  have hb_p := OMA.P_mo_331984_R1_H2_R1_H2_R1_H2_R1_H1.isPrimeB_true (by omega) hab.2
  exact hnoab ⟨a, 2 * p - a, 0, 0, ha_p, hb_p, by omega, by simp; omega⟩
