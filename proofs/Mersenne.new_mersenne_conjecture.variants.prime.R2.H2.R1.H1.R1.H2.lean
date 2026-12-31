import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1_H1_R1

namespace OMA_Mersenne_H2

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

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powModAux a m fuel (e / 2)
      let h2 := (h * h) % m
      if e % 2 = 0 then h2 else (h2 * a) % m

private lemma powModAux_eq (a m : ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → powModAux a m fuel e = a ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | fuel + 1, e, he => by
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0
      simp
    · rw [if_neg he0]
      have hlt : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModAux_eq a m fuel (e / 2) hlt]
      by_cases hmod : e % 2 = 0
      · rw [if_pos hmod]
        have heq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [heq, pow_add]
        exact (Nat.mul_mod _ _ _).symm
      · rw [if_neg hmod]
        have heq : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private lemma not_prime_of_fermat3 {n fuel : ℕ} (h3 : 3 < n) (he : n - 1 < 2 ^ fuel)
    (hf : powModAux 3 n fuel (n - 1) ≠ 1) : ¬ n.Prime := by
  intro hn
  have : Fact n.Prime := ⟨hn⟩
  have h30 : ((3 : ℕ) : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hflt := ZMod.pow_card_sub_one_eq_one h30
  have h1 : ((3 ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    simpa [Nat.cast_pow] using hflt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < n)] at h1
  exact hf (by rw [powModAux_eq 3 n fuel (n - 1) he]; exact h1)

private def checkMersenneRange : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k + 1 =>
    (if isPrimeBool p then
      let m := 2 ^ p - 1
      powModAux 3 m 305 (m - 1) != 1
    else true) && checkMersenneRange (p + 1) k

private lemma checkMersenneRange_spec :
    ∀ (k lo p : ℕ), checkMersenneRange lo k = true → lo ≤ p → p < lo + k →
      isPrimeBool p = true → powModAux 3 (mersenne p) 305 (mersenne p - 1) ≠ 1
  | 0, _, _, _, hlo, hhi, _ => by omega
  | k + 1, lo, p, hchk, hlo, hhi, hp => by
    simp only [checkMersenneRange, Bool.and_eq_true] at hchk
    by_cases heq : p = lo
    · subst heq
      have h1 := hchk.1
      simp only [hp, ↓reduceIte, bne_iff_ne, ne_eq] at h1
      simpa [mersenne] using h1
    · exact checkMersenneRange_spec k (lo + 1) p hchk.2 (by omega) (by omega) hp

private lemma check_mersenne_151_300 : checkMersenneRange 151 150 = true := by decide +kernel

private lemma check_wagstaff_257 :
    powModAux 3 ((2 ^ 257 + 1) / 3) 260 ((2 ^ 257 + 1) / 3 - 1) ≠ 1 := by decide +kernel

private lemma not_special_151_300 {p : ℕ} (hp : p.Prime) (hlo : 150 < p) (hhi : p ≤ 300)
    (h257 : p ≠ 257) : ¬ Mersenne.Nat.IsSpecialForm p := by
  rintro ⟨k, hk⟩
  have hk9 : k < 9 := by
    by_contra h
    have hge : 9 ≤ k := Nat.le_of_not_lt h
    have h2 : (2 : ℕ) ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    have h4 : (4 : ℕ) ^ 9 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hge
    norm_num at h2 h4
    rcases hk with hEq | hEq | hEq | hEq <;> omega
  interval_cases k <;> norm_num at hk
  all_goals
    rcases hk with rfl | rfl | rfl | rfl <;> try omega
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

end OMA_Mersenne_H2

theorem OMA.solution :
    OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1_H1_R1.H2 := by
  intro p hlo hhi hp _ _ htwo
  have hM3 : 3 < mersenne p := by
    have h8 : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    unfold mersenne
    omega
  have hMlt : mersenne p - 1 < 2 ^ 305 := by
    have hle : 2 ^ p ≤ 2 ^ 305 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 2 ^ p := Nat.pos_of_ne_zero (by positivity)
    unfold mersenne
    omega
  have hMnp : ¬ (mersenne p).Prime :=
    OMA_Mersenne_H2.not_prime_of_fermat3 hM3 hMlt
      (OMA_Mersenne_H2.checkMersenneRange_spec 150 151 p
        OMA_Mersenne_H2.check_mersenne_151_300 (by omega) (by omega)
        (OMA_Mersenne_H2.isPrimeBool_of_prime hp))
  by_cases h257 : p = 257
  · subst h257
    have hW3 : 3 < (2 ^ 257 + 1) / 3 := by
      have h16 : 2 ^ 4 ≤ 2 ^ 257 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hWlt : (2 ^ 257 + 1) / 3 - 1 < 2 ^ 260 := by
      have hle : 2 ^ 257 ≤ 2 ^ 260 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hWnp : ¬ Mersenne.Nat.GivesWagstaffPrime 257 := by
      rintro ⟨_, hw⟩
      exact OMA_Mersenne_H2.not_prime_of_fermat3 hW3 hWlt
        OMA_Mersenne_H2.check_wagstaff_257 hw
    rcases htwo with ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hW, _⟩
    · exact absurd hM hMnp
    · exact absurd hM hMnp
    · exact absurd hW hWnp
  · have hns := OMA_Mersenne_H2.not_special_151_300 hp hlo hhi h257
    rcases htwo with ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨_, hS⟩
    · exact absurd hM hMnp
    · exact absurd hM hMnp
    · exact absurd hS hns
