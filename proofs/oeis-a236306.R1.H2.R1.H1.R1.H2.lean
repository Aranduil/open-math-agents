import OMAReductions.R_oeis_a236306_R1_H2_R1_H1_R1

namespace OMA_A236306_H2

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

private lemma noDivFrom_sound (n : ℕ) :
    ∀ fuel d : ℕ, 2 ≤ d → noDivFrom n fuel d = true → n ≤ d + fuel →
      ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, d, hd, _, hfuel, k, hdk, hksq => by
    intro _
    nlinarith
  | fuel + 1, d, hd, h, hfuel, k, hdk, hksq => by
    unfold noDivFrom at h
    by_cases h1 : d * d > n
    · rw [if_pos h1] at h
      intro _
      nlinarith
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h
        exact absurd h (by decide)
      · rw [if_neg h2] at h
        intro hdvd
        by_cases heq : k = d
        · subst heq
          exact h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact noDivFrom_sound n fuel (d + 1) (by omega) h (by omega) k (by omega) hksq hdvd

private lemma prime_of_isPrimeBool {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  by_cases hlt : n < 2
  · rw [if_pos hlt] at h
    exact absurd h (by decide)
  · rw [if_neg hlt] at h
    have hnd := noDivFrom_sound n n 2 (by omega) h (by omega)
    by_contra hnp
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_sq : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    exact hnd n.minFac hmf_p.two_le hmf_sq hmf_dvd

private def factMod (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | n + 1 => ((n + 1) * factMod q n) % q

private lemma factMod_eq (q : ℕ) : ∀ n : ℕ, factMod q n = Nat.factorial n % q
  | 0 => by simp [factMod]
  | n + 1 => by
    rw [factMod, factMod_eq q n, Nat.factorial_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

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

private def checkDivs (q g : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    (if 2 ≤ d + 1 && isPrimeBool (d + 1) && (q - 1) % (d + 1) == 0 then
      powModAux g q 10 ((q - 1) / (d + 1)) != 1
    else true) && checkDivs q g d

private lemma checkDivs_sound (q g : ℕ) :
    ∀ m : ℕ, checkDivs q g m = true →
      ∀ d : ℕ, d ≤ m → d.Prime → d ∣ q - 1 → powModAux g q 10 ((q - 1) / d) ≠ 1
  | 0, _, d, hdm, hd, _ => by
    have := hd.two_le
    omega
  | m + 1, hchk, d, hdm, hd, hdvd => by
    simp only [checkDivs, Bool.and_eq_true] at hchk
    by_cases heq : d = m + 1
    · rw [heq] at hd hdvd ⊢
      have h1 := hchk.1
      have hc1 : 2 ≤ m + 1 := hd.two_le
      have hc2 : isPrimeBool (m + 1) = true := isPrimeBool_of_prime hd
      have hc3 : ((q - 1) % (m + 1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
      simp [hc1, hc2, hc3] at h1
      exact h1
    · exact checkDivs_sound q g m hchk.2 d (by omega) hd hdvd

private def checkWitness (q p : ℕ) : Bool :=
  isPrimeBool p && decide (p < q) && (p % q != 0) &&
  checkDivs q p (q - 1) &&
  (factMod q p != 0) && checkDivs q (factMod q p) (q - 1)

private lemma zmod_ne_zero_of_mod_ne_zero {q a : ℕ} (h : a % q ≠ 0) :
    ((a : ℕ) : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

private lemma zmod_pow_ne_one_of_powMod {q a e : ℕ} (hq : 1 < q) (he : e < 2 ^ 10)
    (h : powModAux a q 10 e ≠ 1) : ((a : ℕ) : ZMod q) ^ e ≠ 1 := by
  intro h1
  have h1' : ((a ^ e : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    simpa [Nat.cast_pow] using h1
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq] at h1'
  exact h (by rw [powModAux_eq a q 10 e he]; exact h1')

private lemma checkWitness_sound (q p : ℕ) (hq : 1 < q) (hqle : q ≤ 300)
    (h : checkWitness q p = true) :
    p.Prime ∧ p < q ∧
      ((p : ℕ) : ZMod q) ≠ 0 ∧
      (∀ d : ℕ, d.Prime → d ∣ q - 1 → ((p : ℕ) : ZMod q) ^ ((q - 1) / d) ≠ 1) ∧
      ((Nat.factorial p : ℕ) : ZMod q) ≠ 0 ∧
      (∀ d : ℕ, d.Prime → d ∣ q - 1 → ((Nat.factorial p : ℕ) : ZMod q) ^ ((q - 1) / d) ≠ 1) := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hp_b, hlt⟩, hpmod⟩, hdivp⟩, hfmod⟩, hdivf⟩
  refine ⟨prime_of_isPrimeBool hp_b, hlt, zmod_ne_zero_of_mod_ne_zero hpmod, ?_, ?_, ?_⟩
  · intro d hd hdvd
    have hdle : d ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    have he : (q - 1) / d < 2 ^ 10 := by
      have := Nat.div_le_self (q - 1) d
      omega
    exact zmod_pow_ne_one_of_powMod hq he (checkDivs_sound q p (q - 1) hdivp d hdle hd hdvd)
  · rw [factMod_eq] at hfmod
    exact zmod_ne_zero_of_mod_ne_zero hfmod
  · intro d hd hdvd
    have hdle : d ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    have he : (q - 1) / d < 2 ^ 10 := by
      have := Nat.div_le_self (q - 1) d
      omega
    have hpow := checkDivs_sound q (factMod q p) (q - 1) hdivf d hdle hd hdvd
    have hcast : ((Nat.factorial p : ℕ) : ZMod q) = ((factMod q p : ℕ) : ZMod q) := by
      rw [factMod_eq, ZMod.natCast_mod]
    rw [hcast]
    exact zmod_pow_ne_one_of_powMod hq he hpow

private def witness : ℕ → ℕ
  | 151 => 13 | 157 => 53 | 163 => 2 | 173 => 2 | 181 => 2 | 191 => 47
  | 193 => 5 | 197 => 2 | 199 => 3 | 211 => 2 | 223 => 3 | 229 => 29
  | 233 => 3 | 239 => 7 | 241 => 137 | 251 => 11 | 269 => 2 | 271 => 59
  | 277 => 31 | 281 => 13 | 283 => 17 | 293 => 2
  | _ => 0

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | q, k + 1 =>
    (if isPrimeBool q && (q != 257) && !isPrimeBool ((q - 1) / 2) then
      checkWitness q (witness q)
    else true) && checkRange (q + 1) k

private lemma checkRange_spec :
    ∀ (k lo q : ℕ), checkRange lo k = true → lo ≤ q → q < lo + k →
      isPrimeBool q = true → q ≠ 257 → isPrimeBool ((q - 1) / 2) = false →
      checkWitness q (witness q) = true
  | 0, _, _, _, hlo, hhi, _, _, _ => by omega
  | k + 1, lo, q, hchk, hlo, hhi, hq, h257, hsg => by
    simp only [checkRange, Bool.and_eq_true] at hchk
    by_cases heq : q = lo
    · subst heq
      have h1 := hchk.1
      have hne257 : (q != 257) = true := bne_iff_ne.mpr h257
      simp [hq, hne257, hsg] at h1
      exact h1
    · exact checkRange_spec k (lo + 1) q hchk.2 (by omega) (by omega) hq h257 hsg

private lemma check_151_300 : checkRange 151 150 = true := by decide +kernel

end OMA_A236306_H2

theorem OMA.solution : OMA.R_oeis_a236306_R1_H2_R1_H1_R1.H2 := by
  intro q hlo hhi hq _ hfermat hnsg
  have h257 : q ≠ 257 := by
    intro h
    exact hfermat 8 (by omega)
  have hsg_false : OMA_A236306_H2.isPrimeBool ((q - 1) / 2) = false := by
    cases h : OMA_A236306_H2.isPrimeBool ((q - 1) / 2)
    · rfl
    · exact absurd (OMA_A236306_H2.prime_of_isPrimeBool h) hnsg
  have hcw := OMA_A236306_H2.checkRange_spec 150 151 q OMA_A236306_H2.check_151_300
    (by omega) (by omega) (OMA_A236306_H2.isPrimeBool_of_prime hq) h257 hsg_false
  exact ⟨OMA_A236306_H2.witness q,
    OMA_A236306_H2.checkWitness_sound q (OMA_A236306_H2.witness q) (by omega) hhi hcw⟩
