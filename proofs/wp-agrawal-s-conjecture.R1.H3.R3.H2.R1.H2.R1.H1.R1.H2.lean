import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H2_R1_H1_R1

open Polynomial

private def powMod (a e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e' + 1 => (a * powMod a e' m) % m

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih, pow_succ']
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def frobCoeffNat (q p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, r => if r = 0 then 1 % q else 0
  | d, m + 1, r =>
    if h : 2 ≤ q ∧ (m + 1) % q = 0 then
      frobCoeffNat q p (d * q) ((m + 1) / q) r
    else
      (frobCoeffNat q p d m ((r + p - d % p) % p) + q - frobCoeffNat q p d m r % q) % q
termination_by _ m _ => m
decreasing_by
  · exact Nat.div_lt_self (Nat.succ_pos m) h.1
  · exact Nat.lt_succ_self m
  · exact Nat.lt_succ_self m

private def diffCoeffNat (q p n r : ℕ) : ℕ :=
  (frobCoeffNat q p 1 n r + (if r = 0 then 1 else 0) + q - (if n % p = r then 1 else 0)) % q

private noncomputable def foldP (q p r : ℕ) (f : (ZMod q)[X]) : ZMod q :=
  f.sum (fun k c => if k % p = r then c else 0)

private lemma foldP_add (q p r : ℕ) (f g : (ZMod q)[X]) :
    foldP q p r (f + g) = foldP q p r f + foldP q p r g := by
  unfold foldP
  rw [Polynomial.sum_add_index]
  · intro k; split_ifs <;> rfl
  · intro k a b; split_ifs <;> simp

private lemma foldP_sub (q p r : ℕ) (f g : (ZMod q)[X]) :
    foldP q p r (f - g) = foldP q p r f - foldP q p r g := by
  have h := foldP_add q p r (f - g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma foldP_monomial (q p r k : ℕ) (a : ZMod q) :
    foldP q p r (Polynomial.monomial k a) = if k % p = r then a else 0 := by
  unfold foldP
  rw [Polynomial.sum_monomial_index]
  split_ifs <;> rfl

private lemma foldP_one (q p r : ℕ) :
    foldP q p r (1 : (ZMod q)[X]) = if r = 0 then 1 else 0 := by
  have h1 : (1 : (ZMod q)[X]) = Polynomial.monomial 0 1 := by simp
  rw [h1, foldP_monomial]
  simp [eq_comm]

private lemma foldP_X_pow (q p r k : ℕ) :
    foldP q p r ((X : (ZMod q)[X]) ^ k) = if k % p = r then 1 else 0 := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, foldP_monomial]

private lemma foldP_X_pow_mul (q p r d : ℕ) (hp : 0 < p) (hr : r < p) (f : (ZMod q)[X]) :
    foldP q p r ((X : (ZMod q)[X]) ^ d * f) = foldP q p ((r + p - d % p) % p) f := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [mul_add, foldP_add, foldP_add, ihg, ihh]
  | monomial k a =>
    rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.monomial_mul_monomial, one_mul,
        foldP_monomial, foldP_monomial]
    have hiff : (d + k) % p = r ↔ k % p = (r + p - d % p) % p := by
      have hd : d % p < p := Nat.mod_lt d hp
      have hk : k % p < p := Nat.mod_lt k hp
      have hdk : (d + k) % p = (d % p + k % p) % p := Nat.add_mod d k p
      rw [hdk]
      constructor
      · intro h
        by_cases hsum : d % p + k % p < p
        · rw [Nat.mod_eq_of_lt hsum] at h
          have : r + p - d % p = k % p + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have hsub : (d % p + k % p) % p = d % p + k % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h
          have : r + p - d % p = k % p := by omega
          rw [this, Nat.mod_eq_of_lt hk]
      · intro h
        by_cases hr2 : d % p ≤ r
        · have h1 : (r + p - d % p) % p = r - d % p := by
            have : r + p - d % p = (r - d % p) + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1] at h
          rw [h, Nat.add_sub_cancel' hr2, Nat.mod_eq_of_lt hr]
        · have h1 : (r + p - d % p) % p = r + p - d % p := Nat.mod_eq_of_lt (by omega)
          rw [h1] at h
          have : d % p + k % p = r + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    by_cases h : (d + k) % p = r
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]

private lemma foldP_X_pow_sub_one_mul (q p r d : ℕ) (hp : 0 < p) (hr : r < p) (f : (ZMod q)[X]) :
    foldP q p r (((X : (ZMod q)[X]) ^ d - 1) * f) =
      foldP q p ((r + p - d % p) % p) f - foldP q p r f := by
  rw [sub_mul, one_mul, foldP_sub, foldP_X_pow_mul q p r d hp hr f]

private lemma foldP_X_pow_p_sub_one_mul (q p r : ℕ) (hp : 0 < p) (hr : r < p) (g : (ZMod q)[X]) :
    foldP q p r (((X : (ZMod q)[X]) ^ p - 1) * g) = 0 := by
  rw [foldP_X_pow_sub_one_mul q p r p hp hr g, Nat.mod_self, Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr, sub_self]

private lemma frobCoeffNat_eq (q p : ℕ) [Fact q.Prime] (hqodd : Odd q) (hp : 0 < p) :
    ∀ m d r, r < p →
      (frobCoeffNat q p d m r : ZMod q) = foldP q p r (((X : (ZMod q)[X]) ^ d - 1) ^ m) := by
  have hqprime : q.Prime := Fact.out
  have hqpos : 0 < q := hqprime.pos
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro d r hr
    cases m with
    | zero =>
      simp only [frobCoeffNat, pow_zero, foldP_one]
      split_ifs <;> simp [ZMod.natCast_mod]
    | succ m =>
      rw [frobCoeffNat]
      split_ifs with h
      · have hlt : (m + 1) / q < m + 1 := Nat.div_lt_self (Nat.succ_pos m) h.1
        rw [ih _ hlt (d * q) r hr]
        have hmq : q * ((m + 1) / q) = m + 1 :=
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2)
        have hfrob : ((X : (ZMod q)[X]) ^ d - 1) ^ q = X ^ (d * q) - 1 := by
          rw [sub_eq_add_neg, add_pow_char, ← pow_mul, hqodd.neg_one_pow, ← sub_eq_add_neg]
        have hgoal : ((X : (ZMod q)[X]) ^ d - 1) ^ (m + 1) =
            (X ^ (d * q) - 1) ^ ((m + 1) / q) := by
          rw [← hfrob, ← pow_mul, hmq]
        rw [hgoal]
      · have h1 := ih m (Nat.lt_succ_self m) d ((r + p - d % p) % p) (Nat.mod_lt _ hp)
        have h2 := ih m (Nat.lt_succ_self m) d r hr
        rw [pow_succ', foldP_X_pow_sub_one_mul q p r d hp hr, ← h1, ← h2]
        rw [ZMod.natCast_mod,
            Nat.cast_sub (by have := Nat.mod_lt (frobCoeffNat q p d m r) hqpos; omega),
            Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]

private lemma diffCoeffNat_eq (q p n r : ℕ) [Fact q.Prime] (hqodd : Odd q) (hp : 0 < p) (hr : r < p) :
    (diffCoeffNat q p n r : ZMod q) =
      foldP q p r (((X : (ZMod q)[X]) - 1) ^ n - (X ^ n - 1)) := by
  have hqprime : q.Prime := Fact.out
  have hqpos : 0 < q := hqprime.pos
  have hf := frobCoeffNat_eq q p hqodd hp n 1 r hr
  rw [pow_one] at hf
  rw [foldP_sub, foldP_sub, ← hf, foldP_X_pow, foldP_one]
  unfold diffCoeffNat
  have hle : (if n % p = r then 1 else 0) ≤ frobCoeffNat q p 1 n r + (if r = 0 then 1 else 0) + q := by
    split_ifs <;> omega
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero]
  split_ifs <;> simp

private lemma agrawal_h2_decide :
    ∀ n ∈ Finset.Icc 151 300, n % 2 = 1 → ¬ n.Prime →
      ∀ p ∈ Finset.Icc 11 100, (p + 2) * n.minFac ≤ n → p.Prime →
        Nat.Coprime n p → powMod p (n - 1) n = 1 → ¬ (p ∣ n ^ 2 - 1) →
          ∃ r ∈ Finset.range p, diffCoeffNat n.minFac p n r ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro n p hlo hle h9 hnp hodd hp11 hp hcop _ hmf2 _ hfermat _ hpoly
  by_contra hndvd
  have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hqprime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hqdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hqodd : Odd n.minFac := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2 : 2 ∣ n.minFac := Nat.dvd_of_mod_eq_zero (by omega)
    have h2n : 2 ∣ n := dvd_trans h2 hqdvd
    omega
  have hq3 : 3 ≤ n.minFac := by
    have h2 := hqprime.two_le
    have hmodq : n.minFac % 2 = 1 := Nat.odd_iff.mp hqodd
    omega
  have hple : p ≤ 100 := by nlinarith
  have hpm : powMod p (n - 1) n = 1 := by
    rw [powMod_eq]
    have h1 : p ^ (n - 1) % n = 1 % n := hfermat
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r, hr, hne⟩ :=
    agrawal_h2_decide n (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hmod2 hnp
      p (Finset.mem_Icc.mpr ⟨hp11, hple⟩) hmf2 hp hcop hpm hndvd
  have hrlt : r < p := Finset.mem_range.mp hr
  have : Fact n.minFac.Prime := ⟨hqprime⟩
  have hdiv1 : ((X : (ZMod n)[X]) ^ p - 1) ∣ (X - 1) ^ n - (X ^ n - 1) :=
    dvd_trans (dvd_pow_self _ hqprime.ne_zero) hpoly
  let φ : (ZMod n)[X] →+* (ZMod n.minFac)[X] :=
    Polynomial.mapRingHom (ZMod.castHom hqdvd (ZMod n.minFac))
  have hdivq : ((X : (ZMod n.minFac)[X]) ^ p - 1) ∣ (X - 1) ^ n - (X ^ n - 1) := by
    have h := map_dvd φ hdiv1
    simpa [φ] using h
  rcases hdivq with ⟨g, hg⟩
  have hzero : foldP n.minFac p r (((X : (ZMod n.minFac)[X]) - 1) ^ n - (X ^ n - 1)) = 0 := by
    rw [hg]
    exact foldP_X_pow_p_sub_one_mul n.minFac p r (by omega) hrlt g
  rw [← diffCoeffNat_eq n.minFac p n r hqodd (by omega) hrlt] at hzero
  have hdvd0 : n.minFac ∣ diffCoeffNat n.minFac p n r := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hlt0 : diffCoeffNat n.minFac p n r < n.minFac := Nat.mod_lt _ hqprime.pos
  exact hne (Nat.eq_zero_of_dvd_of_lt hdvd0 hlt0)
