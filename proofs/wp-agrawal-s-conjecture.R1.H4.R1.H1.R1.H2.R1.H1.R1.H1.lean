import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H2_R1_H1_R1

namespace OMA.P_agrawal_H4_p150

open Polynomial

private def isPrimeAux (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeAux n 2 n

private theorem isPrimeAux_iff (n : ℕ) : ∀ fuel d, 2 ≤ d → n ≤ d + fuel →
    (isPrimeAux n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n)
  | 0, d, hd, hle => by
    simp only [isPrimeAux, true_iff]
    intro k hk hkk _
    have : d * d ≤ k * k := Nat.mul_le_mul hk hk
    nlinarith
  | fuel + 1, d, hd, hle => by
    simp only [isPrimeAux]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro k hk hkk _
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · simp only [hgt, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · simp only [hdvd, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero hdvd)
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [isPrimeAux_iff n fuel (d + 1) (by omega) (by omega)]
        constructor
        · intro h k hk hkk hkd
          rcases eq_or_lt_of_le hk with rfl | hlt
          · exact hdvd (Nat.mod_eq_zero_of_dvd hkd)
          · exact h k (by omega) hkk hkd
        · intro h k hk hkk hkd
          exact h k (by omega) hkk hkd

private theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega
  · simp only [h2, ↓reduceIte]
    rw [isPrimeAux_iff n n 2 (by omega) (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro h
      refine ⟨by omega, fun m hm hlt hdvd => ?_⟩
      rcases hdvd with ⟨r, hr⟩
      by_cases hmm : m * m ≤ n
      · exact h m hm hmm ⟨r, hr⟩
      · have hrm : r < m := by nlinarith
        have hr2 : 2 ≤ r := by nlinarith
        have hrr : r * r ≤ n := by nlinarith
        exact h r hr2 hrr ⟨m, by linarith⟩
    · rintro ⟨_, h⟩ k hk hkk hdvd
      have hlt : k < n := by nlinarith
      exact h k hk hlt hdvd

private def powMod (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let half := powMod b (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powMod_eq (b m : ℕ) : ∀ fuel e, e < 2 ^ fuel → powMod b e m fuel = b ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powMod]
  | fuel + 1, e, he => by
    simp only [powMod]
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [powMod_eq b m fuel (e / 2) hhalf_lt]
      have hsq : (b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [← Nat.mul_mod, ← pow_succ]
        have hexp : 2 * (e / 2) + 1 = e := by omega
        rw [hexp]
      · have hbeq1 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
        have hexp : 2 * (e / 2) = e := by omega
        rw [hexp]

private noncomputable def foldCoeff {R : Type*} [CommRing R] (m k : ℕ) (f : R[X]) : R :=
  ∑ i ∈ Finset.range (f.natDegree + 1), if i % m = k then f.coeff i else 0

private theorem foldCoeff_eq_range {R : Type*} [CommRing R] (m k N : ℕ) (f : R[X])
    (hN : f.natDegree < N) :
    foldCoeff m k f = ∑ i ∈ Finset.range N, if i % m = k then f.coeff i else 0 := by
  unfold foldCoeff
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  simp only [Finset.mem_range, not_lt] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

private theorem foldCoeff_X_pow_sub_one_mul {R : Type*} [CommRing R] (m k : ℕ) (hm : 0 < m)
    (g : R[X]) : foldCoeff m k ((X ^ m - 1) * g) = 0 := by
  set f := (X ^ m - 1) * g
  set N := max f.natDegree (g.natDegree + m) + 1
  have hfN : f.natDegree < N := by omega
  have hgN : g.natDegree < N := by omega
  have h1 : foldCoeff m k f =
      ∑ i ∈ Finset.range (m + N), if i % m = k then f.coeff i else 0 :=
    foldCoeff_eq_range m k (m + N) f (by omega)
  rw [h1]
  have hsub : ∀ i, f.coeff i = (X ^ m * g).coeff i - g.coeff i := by
    intro i
    simp [f, sub_mul]
  have hsplit : (∑ i ∈ Finset.range (m + N), if i % m = k then f.coeff i else 0) =
      (∑ i ∈ Finset.range (m + N), if i % m = k then (X ^ m * g).coeff i else 0) -
      (∑ i ∈ Finset.range (m + N), if i % m = k then g.coeff i else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [hsub]
  rw [hsplit]
  have hshift : (∑ i ∈ Finset.range (m + N), if i % m = k then (X ^ m * g).coeff i else 0) =
      ∑ j ∈ Finset.range N, if j % m = k then g.coeff j else 0 := by
    rw [Finset.sum_range_add]
    have hlow : (∑ i ∈ Finset.range m, if i % m = k then (X ^ m * g).coeff i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [Polynomial.coeff_X_pow_mul']
      have hnot : ¬ m ≤ i := by omega
      simp [hnot]
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_mod_left, Polynomial.coeff_X_pow_mul']
    have hle : m ≤ m + j := by omega
    simp [hle]
  have htail : (∑ i ∈ Finset.range (m + N), if i % m = k then g.coeff i else 0) =
      ∑ j ∈ Finset.range N, if j % m = k then g.coeff j else 0 := by
    rw [← foldCoeff_eq_range m k (m + N) g (by omega), foldCoeff_eq_range m k N g hgN]
  rw [hshift, htail, sub_self]

private theorem coeff_X_sub_one_pow {R : Type*} [CommRing R] (p i : ℕ) :
    ((X - 1 : R[X]) ^ p).coeff i =
      if i ≤ p then (-1 : R) ^ (p - i) * (p.choose i : R) else 0 := by
  have hsub : (X - 1 : R[X]) = X + C (-1 : R) := by simp [sub_eq_add_neg]
  rw [hsub, add_pow, Polynomial.finsetSum_coeff]
  by_cases hip : i ≤ p
  · simp only [hip, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ i),
        Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro j hj hji
      rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ j),
        Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hji)]
    · intro hi
      simp only [Finset.mem_range] at hi
      omega
  · simp only [hip, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ j),
      Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

private theorem choose_pred_mod (p : ℕ) (hp : p.Prime) :
    ∀ r, r < p → ((p - 1).choose r : ZMod p) = (-1 : ZMod p) ^ r
  | 0, _ => by simp
  | r + 1, hr => by
    have : Fact p.Prime := ⟨hp⟩
    have hrec : (p - 1).choose (r + 1) * (r + 1) = (p - 1).choose r * (p - 1 - r) :=
      Nat.choose_succ_right_eq (p - 1) r
    have hcast : (((p - 1).choose (r + 1) : ZMod p) * ((r + 1 : ℕ) : ZMod p)) =
        ((p - 1).choose r : ZMod p) * ((p - 1 - r : ℕ) : ZMod p) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hrec
    have hneg : ((p - 1 - r : ℕ) : ZMod p) = -((r + 1 : ℕ) : ZMod p) := by
      have hadd : (p - 1 - r) + (r + 1) = p := by omega
      have h0 : (((p - 1 - r : ℕ) : ZMod p) + ((r + 1 : ℕ) : ZMod p)) = 0 := by
        rw [← Nat.cast_add, hadd, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left h0
    rw [hneg, choose_pred_mod p hp r (by omega)] at hcast
    have hne : ((r + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0
      omega
    apply mul_right_cancel₀ hne
    rw [hcast]
    ring

private theorem coeff_eq_p_mul_pow (p i : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hi0 : 0 < i) (hip : i < p) (hp_lt : p < 256) :
    ((-1 : ZMod (p ^ 2)) ^ (p - i) * (p.choose i : ZMod (p ^ 2))) =
      (p : ZMod (p ^ 2)) * (powMod i (p - 2) p 8 : ZMod (p ^ 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  set a := powMod i (p - 2) p 8
  have ha : a = i ^ (p - 2) % p := powMod_eq i p 8 (p - 2) (by omega)
  have hi_ne : (i : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd hi0 h0
    omega
  have hia : (i : ZMod p) * (a : ZMod p) = 1 := by
    rw [ha, ZMod.natCast_mod, Nat.cast_pow, ← pow_succ']
    have hexp : p - 2 + 1 = p - 1 := by
      have := hp.two_le
      omega
    rw [hexp]
    exact ZMod.pow_card_sub_one_eq_one hi_ne
  have hch : ((-1 : ZMod p) ^ (p - i)) * ((p - 1).choose (i - 1) : ZMod p) = 1 := by
    rw [choose_pred_mod p hp (i - 1) (by omega), ← pow_add]
    have heven : Even (p - i + (i - 1)) := by
      refine ⟨(p - 1) / 2, ?_⟩
      omega
    exact heven.neg_one_pow
  have hdiff_mod_p : ((((-1 : ℤ) ^ (p - i) * ((p - 1).choose (i - 1) : ℤ) -
      (i : ℤ) * (a : ℤ)) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hch, hia, sub_self]
  have hdvd_p : (p : ℤ) ∣ ((-1 : ℤ) ^ (p - i) * ((p - 1).choose (i - 1) : ℤ) - (i : ℤ) * (a : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdiff_mod_p
  have hdvd_p2 : (p ^ 2 : ℤ) ∣ (p : ℤ) *
      ((-1 : ℤ) ^ (p - i) * ((p - 1).choose (i - 1) : ℤ) - (i : ℤ) * (a : ℤ)) := by
    rcases hdvd_p with ⟨t, ht⟩
    exact ⟨t, by rw [ht]; ring⟩
  have hchoose_id : p * (p - 1).choose (i - 1) = p.choose i * i := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show i ≤ p by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show i - 1 ≤ p - 1 by omega)
    have hsub : p - 1 - (i - 1) = p - i := by omega
    rw [hsub] at h2
    have hpfac : p * (p - 1).factorial = p.factorial := by
      have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
      conv_rhs => rw [← hp1, Nat.factorial_succ, hp1]
    have hifac : i * (i - 1).factorial = i.factorial := by
      have hi1 : i - 1 + 1 = i := by omega
      conv_rhs => rw [← hi1, Nat.factorial_succ, hi1]
    have hpos : 0 < i.factorial * (p - i).factorial :=
      Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (p - i))
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc p * (p - 1).choose (i - 1) * (i.factorial * (p - i).factorial)
        = p * i * ((p - 1).choose (i - 1) * (i - 1).factorial * (p - i).factorial) := by
          rw [← hifac]; ring
      _ = p * i * (p - 1).factorial := by rw [h2]
      _ = i * (p * (p - 1).factorial) := by ring
      _ = i * p.factorial := by rw [hpfac]
      _ = i * (p.choose i * i.factorial * (p - i).factorial) := by rw [← h1]
      _ = p.choose i * i * (i.factorial * (p - i).factorial) := by ring
  have hchoose_int : (p : ℤ) * ((p - 1).choose (i - 1) : ℤ) = (p.choose i : ℤ) * (i : ℤ) := by
    exact_mod_cast hchoose_id
  have hdvd_mul : (p ^ 2 : ℤ) ∣ (i : ℤ) *
      ((-1 : ℤ) ^ (p - i) * (p.choose i : ℤ) - (p : ℤ) * (a : ℤ)) := by
    have heq : (i : ℤ) * ((-1 : ℤ) ^ (p - i) * (p.choose i : ℤ) - (p : ℤ) * (a : ℤ)) =
        (p : ℤ) * ((-1 : ℤ) ^ (p - i) * ((p - 1).choose (i - 1) : ℤ) - (i : ℤ) * (a : ℤ)) := by
      have hmul : (i : ℤ) * ((-1 : ℤ) ^ (p - i) * (p.choose i : ℤ)) =
          (-1 : ℤ) ^ (p - i) * ((p.choose i : ℤ) * (i : ℤ)) := by ring
      rw [mul_sub, hmul, ← hchoose_int]
      ring
    rw [heq]
    exact hdvd_p2
  have hcop : IsCoprime (p ^ 2 : ℤ) (i : ℤ) := by
    have hc : Nat.Coprime (p ^ 2) i :=
      Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd hi0 hd; omega)
    exact Nat.isCoprime_iff_coprime.mpr hc
  have hdvd_final : (p ^ 2 : ℤ) ∣ ((-1 : ℤ) ^ (p - i) * (p.choose i : ℤ) - (p : ℤ) * (a : ℤ)) :=
    hcop.dvd_of_dvd_mul_left hdvd_mul
  have hdvd_nat : ((p ^ 2 : ℕ) : ℤ) ∣ ((-1 : ℤ) ^ (p - i) * (p.choose i : ℤ) - (p : ℤ) * (a : ℤ)) := by
    simpa [Nat.cast_pow] using hdvd_final
  have hz : ((((-1 : ℤ) ^ (p - i) * (p.choose i : ℤ) - (p : ℤ) * (a : ℤ)) : ℤ) : ZMod (p ^ 2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr hdvd_nat
  push_cast at hz
  exact sub_eq_zero.mp hz

private def foldInvSumTree (p m k lo : ℕ) : ℕ → ℕ
  | 0 => if decide (lo < p) && (lo % m == k) && decide (0 < lo) then powMod lo (p - 2) p 8 % p else 0
  | d + 1 =>
    if lo ≥ p then 0
    else (foldInvSumTree p m k lo d + foldInvSumTree p m k (lo + 2 ^ d) d) % p

private theorem foldInvSumTree_eq (p m k : ℕ) : ∀ d lo,
    foldInvSumTree p m k lo d =
      (∑ i ∈ Finset.Ico lo (lo + 2 ^ d),
        if i < p ∧ i % m = k ∧ 0 < i then powMod i (p - 2) p 8 else 0) % p
  | 0, lo => by
    simp only [foldInvSumTree, pow_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
    by_cases h : lo < p ∧ lo % m = k ∧ 0 < lo
    · simp [h]
    · have hb : (decide (lo < p) && (lo % m == k) && decide (0 < lo)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        tauto
      simp [hb, h]
  | d + 1, lo => by
    simp only [foldInvSumTree]
    by_cases hge : lo ≥ p
    · simp only [hge, ↓reduceIte]
      symm
      rw [Finset.sum_eq_zero]
      · simp
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        have hnot : ¬ (i < p ∧ i % m = k ∧ 0 < i) := by omega
        simp [hnot]
    · simp only [hge, ↓reduceIte]
      rw [foldInvSumTree_eq p m k d lo, foldInvSumTree_eq p m k d (lo + 2 ^ d)]
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
      have hsplit : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      have hconsec := Finset.sum_Ico_consecutive
        (f := fun i => if i < p ∧ i % m = k ∧ 0 < i then powMod i (p - 2) p 8 else 0)
        (Nat.le_add_right lo (2 ^ d)) (Nat.le_add_right (lo + 2 ^ d) (2 ^ d))
      rw [hsplit, ← hconsec]

private def foldInvSum (p m k : ℕ) : ℕ :=
  foldInvSumTree p m k 0 8

private def checkPM (p m : ℕ) : Bool :=
  foldInvSum p m 0 != 0 || foldInvSum p m 1 != 0 || foldInvSum p m 3 != 0

private def checkP (p : ℕ) : Bool :=
  if isPrimeB p then
    [9, 25, 27, 49, 81, 121, 125].all fun m =>
      if m ≤ p then checkPM p m else true
  else true

private def checkPTree (hi lo : ℕ) : ℕ → Bool
  | 0 => if lo > hi then true else checkP lo
  | d + 1 =>
    if lo > hi then true
    else checkPTree hi lo d && checkPTree hi (lo + 2 ^ d) d

private theorem checkPTree_sound (hi : ℕ) : ∀ d lo, checkPTree hi lo d = true →
    ∀ p, lo ≤ p → p < lo + 2 ^ d → p ≤ hi → checkP p = true
  | 0, lo, h, p, hlo, hhi, hphi => by
    have : p = lo := by omega
    subst this
    have hnotgt : ¬ p > hi := by omega
    simpa [checkPTree, hnotgt] using h
  | d + 1, lo, h, p, hlo, hhi, hphi => by
    simp only [checkPTree] at h
    have hnotgt : ¬ lo > hi := by omega
    simp only [hnotgt, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ d
    · exact checkPTree_sound hi d lo h.1 p hlo hlt hphi
    · exact checkPTree_sound hi d (lo + 2 ^ d) h.2 p (by omega)
        (by rw [pow_succ] at hhi; omega) hphi

private theorem h_check_150 : checkPTree 150 0 8 = true := by decide

private theorem deg_f_lt (p : ℕ) :
    (((X - 1 : (ZMod (p ^ 2))[X]) ^ p) - (X ^ p - 1)).natDegree < p + 1 := by
  have hXsub : (X - 1 : (ZMod (p ^ 2))[X]).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_X_sub_C_le (1 : ZMod (p ^ 2))
  have h1 : ((X - 1 : (ZMod (p ^ 2))[X]) ^ p).natDegree ≤ p := by
    calc ((X - 1 : (ZMod (p ^ 2))[X]) ^ p).natDegree
        ≤ p * (X - 1 : (ZMod (p ^ 2))[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ p * 1 := Nat.mul_le_mul_left p hXsub
      _ = p := mul_one p
  have h2 : ((X : (ZMod (p ^ 2))[X]) ^ p - 1).natDegree ≤ p := by
    calc ((X : (ZMod (p ^ 2))[X]) ^ p - 1).natDegree
        ≤ max ((X : (ZMod (p ^ 2))[X]) ^ p).natDegree (1 : (ZMod (p ^ 2))[X]).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max p 0 := max_le_max (Polynomial.natDegree_X_pow_le p) (by simp)
      _ = p := max_eq_left (Nat.zero_le p)
  have h3 : (((X - 1 : (ZMod (p ^ 2))[X]) ^ p) - (X ^ p - 1)).natDegree ≤ p :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
  omega

private theorem fold_false_of_sum_ne (p m k : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hp_lt : p < 256) (_hm : 0 < m)
    (hsum : foldInvSum p m k ≠ 0)
    (hfold : foldCoeff m k (((X - 1 : (ZMod (p ^ 2))[X]) ^ p) - (X ^ p - 1)) = 0) :
    False := by
  set f : (ZMod (p ^ 2))[X] := (X - 1) ^ p - (X ^ p - 1)
  rw [foldCoeff_eq_range m k (p + 1) f (deg_f_lt p), Finset.sum_range_succ] at hfold
  have hcp : f.coeff p = 0 := by
    simp only [f, Polynomial.coeff_sub, coeff_X_sub_one_pow, le_refl, ↓reduceIte,
      Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hp0 : p ≠ 0 := hp.ne_zero
    simp [hp0]
  rw [hcp, ite_self, add_zero] at hfold
  have hterm : ∀ i ∈ Finset.range p,
      (if i % m = k then f.coeff i else 0) =
      (p : ZMod (p ^ 2)) *
        ((if i % m = k ∧ 0 < i then powMod i (p - 2) p 8 else 0 : ℕ) : ZMod (p ^ 2)) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hc0 : f.coeff 0 = 0 := by
        simp only [f, Polynomial.coeff_sub, coeff_X_sub_one_pow, Nat.zero_le, ↓reduceIte,
          Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          Polynomial.coeff_X_pow, Polynomial.coeff_one]
        have hp0 : (0 : ℕ) ≠ p := hp.ne_zero.symm
        have hodd_pow : (-1 : ZMod (p ^ 2)) ^ p = -1 := (Nat.odd_iff.mpr hp_odd).neg_one_pow
        simp [hp0, hodd_pow]
      simp [hc0]
    · have hipos : 0 < i := by omega
      by_cases hmk : i % m = k
      · simp only [hmk, hipos, and_self, ↓reduceIte]
        have hci : f.coeff i = (-1 : ZMod (p ^ 2)) ^ (p - i) * (p.choose i : ZMod (p ^ 2)) := by
          simp only [f, Polynomial.coeff_sub, coeff_X_sub_one_pow, show i ≤ p by omega, ↓reduceIte,
            Polynomial.coeff_X_pow, Polynomial.coeff_one]
          have h1 : i ≠ p := by omega
          simp [h1, hi0]
        rw [hci]
        exact coeff_eq_p_mul_pow p i hp hp_odd hipos hi hp_lt
      · simp [hmk]
  have hsum_eq : (∑ i ∈ Finset.range p, if i % m = k then f.coeff i else 0) =
      ((p * ∑ i ∈ Finset.range p,
        if i % m = k ∧ 0 < i then powMod i (p - 2) p 8 else 0 : ℕ) : ZMod (p ^ 2)) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_sum]
  rw [hsum_eq, ZMod.natCast_eq_zero_iff] at hfold
  have hdvd : p ∣ ∑ i ∈ Finset.range p,
      if i % m = k ∧ 0 < i then powMod i (p - 2) p 8 else 0 := by
    rcases hfold with ⟨t, ht⟩
    exact ⟨t, by
      have hp0 : 0 < p := hp.pos
      have : p * (∑ i ∈ Finset.range p,
          if i % m = k ∧ 0 < i then powMod i (p - 2) p 8 else 0) = p * (p * t) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left hp0 this⟩
  apply hsum
  unfold foldInvSum
  rw [foldInvSumTree_eq]
  have hIco : ∑ i ∈ Finset.Ico 0 (0 + 2 ^ 8),
      (if i < p ∧ i % m = k ∧ 0 < i then powMod i (p - 2) p 8 else 0) =
      ∑ i ∈ Finset.range p, if i % m = k ∧ 0 < i then powMod i (p - 2) p 8 else 0 := by
    rw [zero_add, Nat.Ico_zero_eq_range]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
    · intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
      have hnot : ¬ (i < p ∧ i % m = k ∧ 0 < i) := by omega
      simp [hnot]
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp [hi]
  rw [hIco]
  exact Nat.mod_eq_zero_of_dvd hdvd

private theorem q_odd_prime_le_12 : (List.range 13).all (fun q =>
    if isPrimeB q && q != 2 then q ∈ [3, 5, 7, 11] else true) = true := by decide

private theorem q_pow_j_mem_150 (q j : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hj : 2 ≤ j)
    (hle : q ^ j ≤ 150) : q ^ j ∈ ([9, 25, 27, 49, 81, 121, 125] : List ℕ) := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hq2_le : q ^ 2 ≤ 150 := le_trans (Nat.pow_le_pow_right (by omega) hj) hle
  have hq_le : q ≤ 12 := by nlinarith
  have hq_mem : q ∈ ([3, 5, 7, 11] : List ℕ) := by
    have hall := List.all_eq_true.mp q_odd_prime_le_12 q (List.mem_range.mpr (by omega))
    have hqb : isPrimeB q = true := (isPrimeB_iff q).mpr hq
    have hq2b : (q != 2) = true := bne_iff_ne.mpr hq2
    simpa [hqb, hq2b] using hall
  have hj_lt : j < 5 := by
    by_contra h
    have hj5 : 5 ≤ j := by omega
    have h35 : 3 ^ 5 ≤ q ^ j := le_trans (Nat.pow_le_pow_right (by omega) hj5)
      (Nat.pow_le_pow_left hq3 j)
    norm_num at h35
    omega
  have hj_mem : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
  rcases hq_mem with rfl | rfl | rfl | rfl <;>
    rcases hj_mem with rfl | rfl | rfl <;>
    (norm_num at hle; try decide)

theorem solve : OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p q j hp150 hp hq hq2 hj hpq heq
  have hmem : (X - 1 : (ZMod (p ^ 2))[X]) ^ p - (X ^ p - 1) ∈
      Ideal.span ({(X : (ZMod (p ^ 2))[X]) ^ (q ^ j) - 1} : Set _) :=
    Ideal.Quotient.eq.mp heq
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨g, hg⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hm9 : 9 ≤ q ^ j := by
    have h1 : 3 ^ 2 ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hj
    have h2 : 3 ^ j ≤ q ^ j := Nat.pow_le_pow_left hq3 j
    omega
  have hfold_zero : ∀ k, foldCoeff (q ^ j) k
      (((X - 1 : (ZMod (p ^ 2))[X]) ^ p) - (X ^ p - 1)) = 0 := by
    intro k
    rw [hg]
    exact foldCoeff_X_pow_sub_one_mul (q ^ j) k (by omega) g
  by_cases hlt : p < q ^ j
  · have hf1 := hfold_zero 1
    set f : (ZMod (p ^ 2))[X] := (X - 1) ^ p - (X ^ p - 1)
    rw [foldCoeff_eq_range (q ^ j) 1 (p + 1) f (deg_f_lt p)] at hf1
    rw [Finset.sum_eq_single 1] at hf1
    · have hmod1 : 1 % q ^ j = 1 := Nat.mod_eq_of_lt (by omega)
      rw [if_pos hmod1] at hf1
      have hp2 : 2 ≤ p := hp.two_le
      have hc1 : f.coeff 1 = (-1 : ZMod (p ^ 2)) ^ (p - 1) * (p : ZMod (p ^ 2)) := by
        simp only [f, Polynomial.coeff_sub, coeff_X_sub_one_pow, show 1 ≤ p by omega, ↓reduceIte,
          Nat.choose_one_right, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        have h1p : (1 : ℕ) ≠ p := by omega
        simp [h1p]
      rw [hc1] at hf1
      have hp0 : (p : ZMod (p ^ 2)) = 0 := by
        have hmul := congrArg (fun x => (-1 : ZMod (p ^ 2)) ^ (p - 1) * x) hf1
        simp only [mul_zero, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow] at hmul
        exact hmul
      rw [ZMod.natCast_eq_zero_iff] at hp0
      have hle := Nat.le_of_dvd hp.pos hp0
      nlinarith
    · intro i hi hi1
      simp only [Finset.mem_range] at hi
      have hne : i % q ^ j ≠ 1 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        exact hi1
      simp [hne]
    · intro h1
      simp only [Finset.mem_range] at h1
      have := hp.two_le
      omega
  · have hle_m : q ^ j ≤ p := by omega
    have hp9 : 9 ≤ p := le_trans hm9 hle_m
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hmem_m : q ^ j ∈ ([9, 25, 27, 49, 81, 121, 125] : List ℕ) :=
      q_pow_j_mem_150 q j hq hq2 hj (le_trans hle_m hp150)
    have hcp : checkP p = true :=
      checkPTree_sound 150 8 0 h_check_150 p (Nat.zero_le _) (by omega) hp150
    unfold checkP at hcp
    have hpb : isPrimeB p = true := (isPrimeB_iff p).mpr hp
    simp only [hpb, ↓reduceIte, List.all_eq_true] at hcp
    have hcm := hcp (q ^ j) hmem_m
    simp only [hle_m, ↓reduceIte, checkPM, Bool.or_eq_true, bne_iff_ne] at hcm
    rcases hcm with (h0 | h1) | h3
    · exact fold_false_of_sum_ne p (q ^ j) 0 hp hp_odd (by omega) (by omega) h0 (hfold_zero 0)
    · exact fold_false_of_sum_ne p (q ^ j) 1 hp hp_odd (by omega) (by omega) h1 (hfold_zero 1)
    · exact fold_false_of_sum_ne p (q ^ j) 3 hp hp_odd (by omega) (by omega) h3 (hfold_zero 3)

end OMA.P_agrawal_H4_p150

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.P_agrawal_H4_p150.solve
