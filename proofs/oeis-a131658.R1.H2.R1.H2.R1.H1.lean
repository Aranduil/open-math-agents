import OMAReductions.R_oeis_a131658_R1_H2_R1_H2_R1
import Mathlib

/-! A131658 for 301 through 600 via a second coefficient obstruction. -/

-- Step oeis-a131658.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: Gemini Neon (candidate proof and checker), GPT-6 (exact arithmetic, Lean repairs and review)
-- Source: https://lefttosolve.com/r/156322
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413135
-- Source: https://lefttosolve.com/r/142426
-- Credit: @walterreade (parent reduction)
-- Credit: @bdharris26 (prime-extension reduction)
-- Credit: @shingokmg (statement)
-- Source: https://oeis.org/A131658
-- Reference: Krattenthaler and Rivoal, https://arxiv.org/abs/0709.1432, Theorem 4 and Remarks 3(c).

namespace OMA.S_oeis_a131658_H1_301_600

open PowerSeries OMA.S_oeis_a131658

/-! ### 1. Exact symbolic expansion of expCoeff n (u * p) 2 -/

private lemma factorialRatio_zero (n : ℕ) : factorialRatio n 0 = 1 := by
  simp [factorialRatio]

private lemma factorialRatio_one (n : ℕ) : factorialRatio n 1 = (n.factorial : ℚ) := by
  simp [factorialRatio]

private lemma factorialRatio_two (n : ℕ) :
    factorialRatio n 2 = ((2 * n).factorial : ℚ) / (2 : ℚ) ^ n := by
  simp [factorialRatio, Nat.mul_comm]

private lemma coeff_zero_A (n : ℕ) : PowerSeries.coeff 0 (A n) = 1 := by
  simp [A, factorialRatio_zero]

private lemma coeff_one_A (n : ℕ) : PowerSeries.coeff 1 (A n) = (n.factorial : ℚ) := by
  simp [A, factorialRatio_one]

private lemma coeff_zero_B (n : ℕ) : PowerSeries.coeff 0 (B n) = 0 := by
  simp [B]

private lemma coeff_one_B (n : ℕ) :
    PowerSeries.coeff 1 (B n) = (n.factorial : ℚ) * (harmonic n - 1) := by
  simp [B, factorialRatio_one, harmonic]

private lemma coeff_two_B (n : ℕ) :
    PowerSeries.coeff 2 (B n) =
      (((2 * n).factorial : ℚ) / (2 : ℚ) ^ n) * (harmonic (2 * n) - harmonic 2) := by
  simp [B, factorialRatio_two, Nat.mul_comm]

private lemma mul_invOfUnit_A (n : ℕ) :
    A n * PowerSeries.invOfUnit (A n) 1 = 1 := by
  apply PowerSeries.mul_invOfUnit
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_A]
  rfl

private lemma coeff_zero_invA (n : ℕ) :
    PowerSeries.coeff 0 (PowerSeries.invOfUnit (A n) 1) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit]
  rfl

private lemma coeff_one_invA (n : ℕ) :
    PowerSeries.coeff 1 (PowerSeries.invOfUnit (A n) 1) = -(n.factorial : ℚ) := by
  have h := congrArg (PowerSeries.coeff 1) (mul_invOfUnit_A n)
  rw [PowerSeries.coeff_mul] at h
  have hanti : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [hanti, Finset.sum_pair (by decide)] at h
  simp only [coeff_zero_A, coeff_one_A, coeff_zero_invA, PowerSeries.coeff_one,
    one_mul, mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
  linarith

private lemma coeff_zero_quotient (n v : ℕ) :
    PowerSeries.coeff 0 (quotient n v) = 0 := by
  rw [quotient, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp [coeff_zero_B]

private lemma coeff_one_quotient (n v : ℕ) :
    PowerSeries.coeff 1 (quotient n v) =
      (v : ℚ)⁻¹ * ((n.factorial : ℚ) * (harmonic n - 1)) := by
  rw [quotient, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
  have hanti : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [hanti, Finset.sum_pair (by decide)]
  simp [coeff_zero_B, coeff_one_B, coeff_zero_invA]

private lemma coeff_two_quotient (n v : ℕ) :
    PowerSeries.coeff 2 (quotient n v) =
      (v : ℚ)⁻¹ *
        ((((2 * n).factorial : ℚ) / (2 : ℚ) ^ n) * (harmonic (2 * n) - harmonic 2) -
          (n.factorial : ℚ) ^ 2 * (harmonic n - 1)) := by
  rw [quotient, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
  have hanti : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hanti, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [coeff_zero_B, coeff_one_B, coeff_two_B, coeff_zero_invA, coeff_one_invA]
  ring

private lemma coeff_two_quotient_sq (n v : ℕ) :
    PowerSeries.coeff 2 (quotient n v ^ 2) = (PowerSeries.coeff 1 (quotient n v)) ^ 2 := by
  rw [sq, PowerSeries.coeff_mul]
  have hanti : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hanti, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [coeff_zero_quotient, sq]

private lemma expCoeff_two_eq (n u p d : ℕ) (hu : 0 < u) (hp : p.Prime)
    (hd : (n.factorial : ℚ) * (harmonic n - 1) = ((u * p * d : ℕ) : ℚ)) :
    expCoeff n (u * p) 2 =
      ((((2 * n).factorial : ℚ) / (2 : ℚ) ^ n) * (harmonic (2 * n) - harmonic 2)) /
        ((u * p : ℕ) : ℚ) -
      (n.factorial : ℚ) * (d : ℚ) + (d : ℚ) ^ 2 / 2 := by
  have hup_ne : ((u * p : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero hu.ne' hp.ne_zero
  have hq1 : PowerSeries.coeff 1 (quotient n (u * p)) = (d : ℚ) := by
    rw [coeff_one_quotient, hd, Nat.cast_mul (u * p) d, inv_mul_cancel_left₀ hup_ne]
  unfold expCoeff
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, PowerSeries.coeff_one, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    zero_add, div_one, coeff_two_quotient_sq, hq1, coeff_two_quotient]
  have hterm :
      ((u * p : ℕ) : ℚ)⁻¹ * ((n.factorial : ℚ) ^ 2 * (harmonic n - 1)) =
        (n.factorial : ℚ) * (d : ℚ) := by
    have h1 : (n.factorial : ℚ) ^ 2 * (harmonic n - 1) =
        (n.factorial : ℚ) * ((n.factorial : ℚ) * (harmonic n - 1)) := by ring
    rw [h1, hd, Nat.cast_mul (u * p) d, mul_left_comm, inv_mul_cancel_left₀ hup_ne]
  rw [mul_sub, hterm, inv_mul_eq_div]

private lemma prime_dvd_two_V_num (n u p d : ℕ) (hu : 0 < u) (hp : p.Prime)
    (hd : (n.factorial : ℚ) * (harmonic n - 1) = ((u * p * d : ℕ) : ℚ))
    (z : ℤ) (hz : expCoeff n (u * p) 2 = (z : ℚ)) :
    p ∣ (2 * ((((2 * n).factorial : ℚ) / (2 : ℚ) ^ n) *
          (harmonic (2 * n) - harmonic 2))).num.natAbs := by
  set V : ℚ := (((2 * n).factorial : ℚ) / (2 : ℚ) ^ n) * (harmonic (2 * n) - harmonic 2)
  have hup_ne : ((u * p : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero hu.ne' hp.ne_zero
  have hexp := expCoeff_two_eq n u p d hu hp hd
  rw [hz] at hexp
  change (z : ℚ) = V / ((u * p : ℕ) : ℚ) - (n.factorial : ℚ) * d + (d : ℚ)^2 / 2 at hexp
  have h2V : 2 * V = ((u * p : ℕ) : ℚ) * ((2 * z + 2 * (n.factorial : ℤ) * (d : ℤ) - (d : ℤ) ^ 2 : ℤ) : ℚ) := by
    rw [Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_mul, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
    field_simp [hup_ne] at hexp
    linarith
  set q : ℚ := 2 * V
  set k : ℤ := 2 * z + 2 * (n.factorial : ℤ) * (d : ℤ) - (d : ℤ) ^ 2
  have hnum_q : (q.num : ℚ) = (q.den : ℚ) * ((u * p : ℕ) : ℚ) * (k : ℚ) := by
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    calc (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden_ne).mp (Rat.num_div_den q)
         _ = _ := by
           conv_lhs => lhs; rw [h2V]
           ring
  have hnum_z : q.num = (q.den : ℤ) * ((u * p : ℕ) : ℤ) * k := by
    exact_mod_cast hnum_q
  have hp_dvd_z : (p : ℤ) ∣ q.num := by
    refine ⟨(q.den : ℤ) * (u : ℤ) * k, ?_⟩
    rw [hnum_z]
    push_cast
    ring
  exact Int.natCast_dvd.mp hp_dvd_z

/-! ### 2. Denominator bound and prime-stripping for harmonic n - 1 -/

private lemma factorial_mul_harmonic_sub_one_is_nat (n : ℕ) (hn : n ≠ 0) :
    ∃ m : ℕ, (n.factorial : ℚ) * (harmonic n - 1) = (m : ℚ) := by
  have hsum : harmonic n - 1 = ∑ i ∈ Finset.Ico 1 n, ((i + 1 : ℕ) : ℚ)⁻¹ := by
    unfold harmonic
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.one_le_iff_ne_zero.mpr hn)]
    simp
  rw [hsum, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.Ico 1 n,
      (n.factorial : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹ = ((n.factorial / (i + 1) : ℕ) : ℚ) := by
    intro i hi
    have hle : i + 1 ≤ n := (Finset.mem_Ico.mp hi).2
    have hdvd : i + 1 ∣ n.factorial := Nat.dvd_factorial (Nat.succ_pos i) hle
    have hne : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_div hdvd hne, div_eq_mul_inv]
  refine ⟨∑ i ∈ Finset.Ico 1 n, n.factorial / (i + 1), ?_⟩
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl hterm

private lemma harmonic_sub_one_den_dvd_factorial (n : ℕ) (hn : n ≠ 0) :
    (harmonic n - 1).den ∣ n.factorial := by
  rcases factorial_mul_harmonic_sub_one_is_nat n hn with ⟨m, hm⟩
  set q : ℚ := harmonic n - 1
  have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have h1 : (n.factorial : ℚ) * (q.num : ℚ) = (m : ℚ) * (q.den : ℚ) := by
    have hnd := Rat.num_div_den q
    rw [← hnd] at hm
    field_simp [hden_ne] at hm
    linarith
  have h2 : (n.factorial : ℤ) * q.num = (m : ℤ) * (q.den : ℤ) := by
    exact_mod_cast h1
  have hdvd_z : (q.den : ℤ) ∣ (n.factorial : ℤ) * q.num := ⟨m, by linarith⟩
  have hdvd_n : q.den ∣ n.factorial * q.num.natAbs := by
    have := Int.natCast_dvd.mp hdvd_z
    simpa [Int.natAbs_mul] using this
  exact (q.reduced.symm).dvd_of_dvd_mul_right hdvd_n

private lemma harmonic_sub_one_pos {n : ℕ} (hn : 2 ≤ n) : 0 < harmonic n - 1 := by
  have hsum : harmonic n - 1 = ∑ i ∈ Finset.Ico 1 n, ((i + 1 : ℕ) : ℚ)⁻¹ := by
    unfold harmonic
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ n)]
    simp
  rw [hsum]
  exact Finset.sum_pos (fun i _ => by positivity) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩

/-- Strip up to 3 factors of p from a. -/
def stripPrime3 (p a : ℕ) : ℕ :=
  let a1 := if a % p = 0 then a / p else a
  let a2 := if a1 % p = 0 then a1 / p else a1
  if a2 % p = 0 then a2 / p else a2

private lemma stripPrime3_step {p a : ℕ} (_hp : p.Prime) (ha : a ≠ 0) :
    let a1 := if a % p = 0 then a / p else a
    a1 ≠ 0 ∧ a = p ^ (if a % p = 0 then 1 else 0) * a1 := by
  dsimp only
  split_ifs with h
  · have hdvd : p ∣ a := Nat.dvd_of_mod_eq_zero h
    have hmul : p * (a / p) = a := Nat.mul_div_cancel' hdvd
    refine ⟨?_, by simpa [pow_one] using hmul.symm⟩
    intro h0; rw [h0, mul_zero] at hmul; exact ha hmul.symm
  · exact ⟨ha, by simp⟩

private lemma stripPrime3_spec {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hcap : a % p ^ 4 ≠ 0) :
    stripPrime3 p a ≠ 0 ∧
    ¬ (p ∣ stripPrime3 p a) ∧
    a = p ^ (padicValNat p a) * stripPrime3 p a := by
  have h1 := stripPrime3_step hp ha
  set a1 := if a % p = 0 then a / p else a
  have h2 := stripPrime3_step hp h1.1
  set a2 := if a1 % p = 0 then a1 / p else a1
  have h3 := stripPrime3_step hp h2.1
  set a3 := if a2 % p = 0 then a2 / p else a2
  set e1 := if a % p = 0 then 1 else 0
  set e2 := if a1 % p = 0 then 1 else 0
  set e3 := if a2 % p = 0 then 1 else 0
  have ha_eq : a = p ^ (e1 + e2 + e3) * a3 := by
    rw [h1.2, h2.2, h3.2, pow_add, pow_add]
    ring
  have hndvd : ¬ (p ∣ a3) := by
    intro hdvd
    have he3 : e3 = 1 := by
      have : p ∣ a2 := by
        rw [h3.2]; exact dvd_mul_of_dvd_right hdvd _
      simp [e3, Nat.mod_eq_zero_of_dvd this]
    have he2 : e2 = 1 := by
      have : p ∣ a1 := by
        rw [h2.2, h3.2]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd _) _
      simp [e2, Nat.mod_eq_zero_of_dvd this]
    have he1 : e1 = 1 := by
      have : p ∣ a := by
        rw [ha_eq]; exact dvd_mul_of_dvd_right hdvd _
      simp [e1, Nat.mod_eq_zero_of_dvd this]
    have h4 : p ^ 4 ∣ a := by
      rw [ha_eq, he1, he2, he3]
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k, by rw [hk]; ring⟩
    exact hcap (Nat.mod_eq_zero_of_dvd h4)
  have : Fact p.Prime := ⟨hp⟩
  have hval : padicValNat p a = e1 + e2 + e3 := by
    rw [ha_eq, padicValNat.mul (pow_ne_zero _ hp.ne_zero) h3.1,
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hndvd, add_zero]
  exact ⟨h3.1, hndvd, by rwa [hval]⟩

/-- Cap 2 + 1 if n ≡ ±1 (mod p), else 2. Always ≤ 2 + omega p n. -/
def smallCap (p n : ℕ) : ℕ :=
  if n % p = 1 ∨ (n + 1) % p = 0 then 3 else 2

private lemma smallCap_le_two_add_omega (p n : ℕ) :
    (smallCap p n : ℤ) ≤ 2 + omega p n := by
  unfold smallCap omega
  split_ifs with h1 h2
  · norm_num
  · exfalso; exact h2 (Or.inr h1)
  · norm_num
  · norm_num

private lemma padicValNat_le_of_not_dvd_pow {p a k : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (h : a % p ^ (k + 1) ≠ 0) : padicValNat p a ≤ k := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hlt
  push Not at hlt
  have hdvd : p ^ (k + 1) ∣ a :=
    (padicValNat_dvd_iff_le ha).mpr hlt
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

/-! ### 3. Explicit prime list ≤ 600 and incremental kernel checker -/

def primesLe600 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
   313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

private lemma primesLe600_nodup : primesLe600.Nodup := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma mem_primesLe600_iff {p : ℕ} (hp_le : p ≤ 600) :
    p ∈ primesLe600 ↔ p.Prime := by
  have h : ∀ k ∈ Finset.range 601, (k ∈ primesLe600 ↔ k.Prime) := by
    decide +kernel
  exact h p (Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le))

def primesLe (n : ℕ) : List ℕ :=
  primesLe600.filter (· ≤ n)

private lemma mem_primesLe_iff {n p : ℕ} (hn : n ≤ 600) :
    p ∈ primesLe n ↔ p ∈ (Finset.range (n + 1)).filter Nat.Prime := by
  simp only [primesLe, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hp, hle⟩
    exact ⟨hle, (mem_primesLe600_iff (le_trans hle hn)).mp hp⟩
  · rintro ⟨hle, hp⟩
    exact ⟨(mem_primesLe600_iff (le_trans hle hn)).mpr hp, hle⟩

def checkCapsList (n a : ℕ) (ps : List ℕ) : Bool :=
  ps.all fun p => a % p ^ (smallCap p n + 1) != 0

def stripList (a : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun acc p => stripPrime3 p acc) a

def checkOne (n : ℕ) (hn h2n : ℚ) (f2n : ℕ) : Bool :=
  let hsub := hn - 1
  let a := hsub.num.natAbs
  let ps := primesLe n
  let r := stripList a ps
  let twoV : ℚ := 2 * ((f2n : ℚ) * (h2n - (3 : ℚ) / 2))
  checkCapsList n a ps && (Nat.gcd r twoV.num.natAbs == 1)

def checkGate (n : ℕ) (hn h2n : ℚ) (f2n : ℕ) : Bool :=
  if n ≤ 300 then true else checkOne n hn h2n f2n

def checkLoop (n steps : ℕ) (hn h2n : ℚ) (f2n : ℕ) : Bool :=
  match steps with
  | 0 => true
  | steps' + 1 =>
    if checkGate n hn h2n f2n then
      let n' := n + 1
      let hn' := hn + mkRat 1 n'
      let h2n' := h2n + mkRat 1 (2 * n + 1) + mkRat 1 (2 * n + 2)
      let f2n' := f2n * (2 * n + 1) * (n + 1)
      checkLoop n' steps' hn' h2n' f2n'
    else
      false

set_option maxHeartbeats 8000000 in
private lemma checkLoop_301_600 :
    checkLoop 2 599 (mkRat 3 2) (mkRat 25 12) 6 = true := by
  decide +kernel

/-! ### 4. Soundness of the incremental loop -/

private lemma mkRat_one_eq_inv (k : ℕ) : mkRat 1 k = ((k : ℕ) : ℚ)⁻¹ := by
  rw [Rat.mkRat_eq_div]
  simp [one_div]

private lemma harmonic_succ_eq (n : ℕ) :
    harmonic (n + 1) = harmonic n + ((n + 1 : ℕ) : ℚ)⁻¹ := by
  simp [harmonic, Finset.sum_range_succ]

private lemma harmonic_two_eq : harmonic 2 = (3 : ℚ) / 2 := by
  norm_num [harmonic, Finset.sum_range_succ]

private lemma harmonic_four_eq : harmonic 4 = mkRat 25 12 := by
  norm_num [harmonic, Finset.sum_range_succ, Rat.mkRat_eq_div]

private lemma f2_step (n : ℕ) :
    (((2 * (n + 1)).factorial : ℚ) / (2 : ℚ) ^ (n + 1)) =
      (((2 * n).factorial : ℚ) / (2 : ℚ) ^ n) * ((2 * n + 1 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) := by
  have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h1, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  push_cast
  ring

private lemma checkLoop_sound :
    ∀ (steps n : ℕ) (f2n : ℕ),
      (f2n : ℚ) = ((2 * n).factorial : ℚ) / (2 : ℚ) ^ n →
      checkLoop n steps (harmonic n) (harmonic (2 * n)) f2n = true →
      ∀ m, n ≤ m → m < n + steps →
        ∃ f2m : ℕ, (f2m : ℚ) = ((2 * m).factorial : ℚ) / (2 : ℚ) ^ m ∧
          checkGate m (harmonic m) (harmonic (2 * m)) f2m = true := by
  intro steps
  induction steps with
  | zero =>
    intro n f2n _ _ m hle hlt; omega
  | succ steps' ih =>
    intro n f2n hf2 hloop m hle hlt
    simp only [checkLoop, Bool.ite_eq_true_distrib] at hloop
    by_cases hmn : m = n
    · subst hmn
      have h1 : checkGate m (harmonic m) (harmonic (2 * m)) f2n = true := by
        cases hc : checkGate m (harmonic m) (harmonic (2 * m)) f2n
        · simp [hc] at hloop
        · rfl
      exact ⟨f2n, hf2, h1⟩
    · have h1 : checkGate n (harmonic n) (harmonic (2 * n)) f2n = true := by
        cases hc : checkGate n (harmonic n) (harmonic (2 * n)) f2n
        · simp [hc] at hloop
        · rfl
      simp only [h1, ↓reduceIte] at hloop
      have hhn' : harmonic n + mkRat 1 (n + 1) = harmonic (n + 1) := by
        rw [mkRat_one_eq_inv, harmonic_succ_eq]
      have hh2n' :
          harmonic (2 * n) + mkRat 1 (2 * n + 1) + mkRat 1 (2 * n + 2) =
            harmonic (2 * (n + 1)) := by
        have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h2, harmonic_succ_eq, harmonic_succ_eq, mkRat_one_eq_inv, mkRat_one_eq_inv]
      have hf2' : ((f2n * (2 * n + 1) * (n + 1) : ℕ) : ℚ) =
          ((2 * (n + 1)).factorial : ℚ) / (2 : ℚ) ^ (n + 1) := by
        rw [Nat.cast_mul, Nat.cast_mul, hf2, f2_step]
      rw [hhn', hh2n'] at hloop
      exact ih (n + 1) (f2n * (2 * n + 1) * (n + 1)) hf2' hloop m (by omega) (by omega)

private lemma checkOne_of_range {n : ℕ} (hlo : 300 < n) (h600 : n ≤ 600) :
    ∃ f2n : ℕ, (f2n : ℚ) = ((2 * n).factorial : ℚ) / (2 : ℚ) ^ n ∧
      checkOne n (harmonic n) (harmonic (2 * n)) f2n = true := by
  have hbase : checkLoop 2 599 (harmonic 2) (harmonic (2 * 2)) 6 = true := by
    have h2eq : harmonic 2 = mkRat 3 2 := by
      rw [harmonic_two_eq, Rat.mkRat_eq_div]; norm_num
    rw [h2eq, show 2 * 2 = 4 by rfl, harmonic_four_eq]
    exact checkLoop_301_600
  have hf2 : (6 : ℚ) = ((2 * 2).factorial : ℚ) / (2 : ℚ) ^ 2 := by norm_num
  simpa only [checkGate, if_neg (Nat.not_le.mpr hlo)] using
    checkLoop_sound 599 2 6 hf2 hbase n (by omega) (by omega)

/-! ### 5. Connecting stripList to omegaFactor -/

private lemma stripList_spec :
    ∀ (ps : List ℕ) (a : ℕ),
      ps.Nodup →
      (∀ p ∈ ps, p.Prime) →
      a ≠ 0 →
      (∀ p ∈ ps, a % p ^ 4 ≠ 0) →
      stripList a ps ≠ 0 ∧
      a = (∏ p ∈ ps.toFinset, p ^ padicValNat p a) * stripList a ps := by
  intro ps
  induction ps with
  | nil =>
    intro a _ _ ha _
    exact ⟨ha, by simp [stripList]⟩
  | cons p ps ih =>
    intro a hnd hpr ha hcap
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p (by simp)
    have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (by simp [hq])
    have hsp := stripPrime3_spec hp ha (hcap p (by simp))
    set a' := stripPrime3 p a
    have hcap' : ∀ q ∈ ps, a' % q ^ 4 ≠ 0 := by
      intro q hq hzero
      have hdvd : q ^ 4 ∣ a' := Nat.dvd_of_mod_eq_zero hzero
      have hdvd_a : q ^ 4 ∣ a := by
        rw [hsp.2.2]; exact dvd_mul_of_dvd_right hdvd _
      exact hcap q (by simp [hq]) (Nat.mod_eq_zero_of_dvd hdvd_a)
    have hih := ih a' hnd.2 hps_pr hsp.1 hcap'
    refine ⟨hih.1, ?_⟩
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hnd.1)]
    have hval_eq : ∀ q ∈ ps.toFinset, padicValNat q a = padicValNat q a' := by
      intro q hq
      have hq_mem : q ∈ ps := List.mem_toFinset.mp hq
      have hq_pr : q.Prime := hps_pr q hq_mem
      have hqp : q ≠ p := fun heq => hnd.1 (heq ▸ hq_mem)
      have : Fact q.Prime := ⟨hq_pr⟩
      rw [hsp.2.2, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hsp.1,
        padicValNat.eq_zero_of_not_dvd, zero_add]
      intro hdvd
      have := hq_pr.dvd_of_dvd_pow hdvd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq_pr hp).mp this)
    have hpows : (∏ q ∈ ps.toFinset, q ^ padicValNat q a) = ∏ q ∈ ps.toFinset, q ^ padicValNat q a' :=
      Finset.prod_congr rfl fun q hq => congrArg (fun e : ℕ => q ^ e) (hval_eq q hq)
    rw [hpows]
    calc a = p ^ padicValNat p a * a' := hsp.2.2
      _ = p ^ padicValNat p a * ((∏ q ∈ ps.toFinset, q ^ padicValNat q a') * stripList a' ps) := by
          rw [← hih.2]
      _ = (p ^ padicValNat p a * ∏ q ∈ ps.toFinset, q ^ padicValNat q a') * stripList a (p :: ps) := by
          simp [stripList, a', mul_assoc]

private lemma harmonic_sub_one_eq_omegaFactor_mul_strip {n : ℕ} (h2 : 2 ≤ n) (h600 : n ≤ 600)
    (hcaps : checkCapsList n (harmonic n - 1).num.natAbs (primesLe n) = true) :
    harmonic n - 1 =
      omegaFactor n * (stripList (harmonic n - 1).num.natAbs (primesLe n) : ℚ) := by
  set q : ℚ := harmonic n - 1
  have hq_pos : 0 < q := harmonic_sub_one_pos h2
  have hq_ne : q ≠ 0 := hq_pos.ne'
  set a : ℕ := q.num.natAbs
  set b : ℕ := q.den
  have ha_ne : a ≠ 0 := by
    intro h0
    have : q.num = 0 := Int.natAbs_eq_zero.mp h0
    exact hq_ne (Rat.num_eq_zero.mp this)
  have hb_ne : b ≠ 0 := q.den_nz
  have hq_eq : q = (a : ℚ) / (b : ℚ) := by
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_pos.le
    have hnum_eq : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nonneg
    rw [← Rat.num_div_den q, ← hnum_eq, Int.cast_natCast]
  have hps_nodup : (primesLe n).Nodup := primesLe600_nodup.filter _
  have hps_pr : ∀ p ∈ primesLe n, p.Prime := by
    intro p hp
    exact ((mem_primesLe_iff h600).mp hp |> Finset.mem_filter.mp).2
  have hcap_all : ∀ p ∈ primesLe n, a % p ^ (smallCap p n + 1) ≠ 0 := by
    intro p hp
    have := List.all_eq_true.mp hcaps p hp
    simpa using this
  have hcap4 : ∀ p ∈ primesLe n, a % p ^ 4 ≠ 0 := by
    intro p hp h0
    have hle : smallCap p n + 1 ≤ 4 := by unfold smallCap; split_ifs <;> omega
    have hdvd : p ^ (smallCap p n + 1) ∣ a :=
      dvd_trans (pow_dvd_pow p hle) (Nat.dvd_of_mod_eq_zero h0)
    exact hcap_all p hp (Nat.mod_eq_zero_of_dvd hdvd)
  have hstrip := stripList_spec (primesLe n) a hps_nodup hps_pr ha_ne hcap4
  have hfinset : (primesLe n).toFinset = (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp [mem_primesLe_iff h600]
  have hb_prod : (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ padicValNat p b) = b := by
    have hsub : b.primeFactors ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hdvd_fact : p ∣ n.factorial :=
        dvd_trans hp.2.1 (harmonic_sub_one_den_dvd_factorial n (by omega))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hp.1.dvd_factorial.mp hdvd_fact)), hp.1⟩
    rw [← Finset.prod_subset hsub]
    · refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hb_ne).symm
      exact Finset.prod_congr rfl fun p hp => by rw [Nat.factorization_def b (Nat.prime_of_mem_primeFactors hp)]
    · intro p hp hp_not
      have hprime := (Finset.mem_filter.mp hp).2
      have : ¬ p ∣ b := fun hdvd => hp_not (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, hb_ne⟩)
      simp [padicValNat.eq_zero_of_not_dvd this]
  have homega :
      omegaFactor n =
        ((∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ padicValNat p a : ℕ) : ℚ) /
        ((∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ padicValNat p b : ℕ) : ℚ) := by
    unfold omegaFactor
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_mem : p ∈ primesLe n := (mem_primesLe_iff h600).mpr hp
    have : Fact p.Prime := ⟨hp_pr⟩
    have hval_q : padicValRat p q = (padicValNat p a : ℤ) - (padicValNat p b : ℤ) := by
      rw [hq_eq, padicValRat.div (by exact_mod_cast ha_ne) (by exact_mod_cast hb_ne),
        padicValRat.of_nat, padicValRat.of_nat]
    have hval_le : padicValRat p q ≤ 2 + omega p n := by
      have ha_le : padicValNat p a ≤ smallCap p n :=
        padicValNat_le_of_not_dvd_pow hp_pr ha_ne (hcap_all p hp_mem)
      have hcap_le := smallCap_le_two_add_omega p n
      omega
    rw [min_eq_right hval_le, hval_q, zpow_sub₀ (by exact_mod_cast hp_pr.ne_zero),
      zpow_natCast, zpow_natCast, Nat.cast_pow, Nat.cast_pow]
  rw [homega, hb_prod, hq_eq]
  have ha_cast : (a : ℚ) =
      ((∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ padicValNat p a : ℕ) : ℚ) *
      (stripList a (primesLe n) : ℚ) := by
    rw [← hfinset]
    exact_mod_cast hstrip.2
  rw [ha_cast, div_mul_eq_mul_div]

end OMA.S_oeis_a131658_H1_301_600

/-! ### 6. Main theorem -/

theorem OMA.solution : OMA.R_oeis_a131658_R1_H2_R1_H2_R1.H1 := by
  intro n u hlo hn600 hn2 hu hu_eq p hp hd
  rcases hd with ⟨d, hd⟩
  rcases OMA.S_oeis_a131658_H1_301_600.checkOne_of_range hlo hn600 with ⟨f2n, hf2n, hcheck⟩
  unfold OMA.S_oeis_a131658_H1_301_600.checkOne at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨hcaps, hgcd⟩
  refine ⟨2, le_rfl, fun z hz => ?_⟩
  have hp_dvd_V : p ∣
      (2 * ((f2n : ℚ) * (harmonic (2 * n) - (3 : ℚ) / 2))).num.natAbs := by
    have hV := OMA.S_oeis_a131658_H1_301_600.prime_dvd_two_V_num n u p d hu hp hd z hz
    rw [hf2n, ← OMA.S_oeis_a131658_H1_301_600.harmonic_two_eq]
    exact hV
  have hstrip_eq :=
    OMA.S_oeis_a131658_H1_301_600.harmonic_sub_one_eq_omegaFactor_mul_strip hn2 hn600 hcaps
  set r : ℕ := OMA.S_oeis_a131658_H1_301_600.stripList (harmonic n - 1).num.natAbs
    (OMA.S_oeis_a131658_H1_301_600.primesLe n)
  have hr_eq : (r : ℚ) = ((p * d : ℕ) : ℚ) := by
    have h1 : (u : ℚ) * (r : ℚ) = (u : ℚ) * ((p * d : ℕ) : ℚ) := by
      calc (u : ℚ) * (r : ℚ)
          = (n.factorial : ℚ) * (OMA.S_oeis_a131658.omegaFactor n * (r : ℚ)) := by
              rw [hu_eq, mul_assoc]
        _ = (n.factorial : ℚ) * (harmonic n - 1) := by rw [← hstrip_eq]
        _ = ((u * p * d : ℕ) : ℚ) := hd
        _ = (u : ℚ) * ((p * d : ℕ) : ℚ) := by push_cast; ring
    have hu_ne : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
    exact mul_left_cancel₀ hu_ne h1
  have hr_nat : r = p * d := by exact_mod_cast hr_eq
  have hp_dvd_r : p ∣ r := ⟨d, hr_nat⟩
  have hp_dvd_one : p ∣ 1 := by
    rw [← hgcd]
    exact Nat.dvd_gcd hp_dvd_r hp_dvd_V
  exact hp.not_dvd_one hp_dvd_one
