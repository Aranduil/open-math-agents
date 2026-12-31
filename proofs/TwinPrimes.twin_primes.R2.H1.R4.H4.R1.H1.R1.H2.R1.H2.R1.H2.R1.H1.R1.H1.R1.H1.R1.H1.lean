import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Divisors
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank

-- Credit: @s618392
-- The statement of TwinPrimes.twin_primes.R2.H1.R4.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1 is word for word the statement of TwinPrimes.twin_primes.R2.H1.R4.H2.R1.H3.R1.H2.R1.H1;
-- the merged proof of that step (by its author) is reused here with only the names changed.

/-!
Proof of `TwinPrimes.twin_primes.R2.H1.R4.H2.R1.H3.R1.H2.R1.H1`.
Author: Xavier Butler (with AI research assistance).

Establishes the uniform incomplete Kloosterman / reciprocal-phase bound
`‖∑ i ∈ Ioc ⌊x⌋ ⌊y⌋, if IsUnit (i : ZMod q) then stdAddChar (d * i⁻¹) else 0‖ ≤ C * √(gcd(q, |d|)) * q^(1/2 + 1/1000)`
for all `q ≥ 1`, `d : ℤ`, and intervals `x ≤ y` with `y - x ≤ q`:
1. Proves the prime-power Weil–Salié bound `|K(a, d; p^k)| ≤ (k + 1) √(p^k)` for primitive
   parameters (`p ∤ a ∨ p ∤ d`) via Stepanov's method and Salié stationary-phase evaluation.
2. Lifts the prime-power bound to arbitrary `a, d : ZMod (p^k)` (`≤ (k + 1) √(gcd(p^k, d)) √(p^k)`)
   via `p`-fold fiber reduction when `p ∣ a` and `p ∣ d`.
3. Proves CRT twisted multiplicativity of complete Kloosterman sums over coprime moduli to obtain
   the full Weil–Estermann bound `|K(a, d; q)| ≤ τ(q) √(gcd(q, d)) √q` for every `q ≥ 1`.
4. Applies finite Fourier (Pólya–Vinogradov) completion on `ZMod q`, Jordan's sine inequality for
   geometric sums, and the elementary divisor-log bound `(2 + log q) τ(q) ≤ C q^(1/1000)`.
-/

open scoped BigOperators Classical Polynomial

namespace KloostermanSub2

/- Section 1: Elementary `ZMod` Kloosterman Reductions and Orthogonality -/

private noncomputable def kloosterman (N : ℕ) [NeZero N] (a d : ZMod N) : ℂ :=
  ∑ u : ZMod N, if IsUnit u then ZMod.stdAddChar (a * u + d * u⁻¹) else 0

private lemma isUnit_zmod_iff_coprime {N : ℕ} [NeZero N] (u : ZMod N) :
    IsUnit u ↔ Nat.Coprime u.val N := by
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  exact ZMod.isUnit_iff_coprime u.val N

private lemma zmod_mul_inv_of_isUnit {N : ℕ} [NeZero N] {u : ZMod N} (hu : IsUnit u) :
    u * u⁻¹ = 1 :=
  ZMod.mul_inv_of_unit u hu

private lemma zmod_inv_mul_of_isUnit {N : ℕ} [NeZero N] {u : ZMod N} (hu : IsUnit u) :
    u⁻¹ * u = 1 := by
  rw [mul_comm, zmod_mul_inv_of_isUnit hu]

private lemma zmod_inv_isUnit {N : ℕ} [NeZero N] {u : ZMod N} (hu : IsUnit u) :
    IsUnit u⁻¹ :=
  isUnit_iff_exists_inv.mpr ⟨u, zmod_inv_mul_of_isUnit hu⟩

private lemma zmod_inv_inv_of_isUnit {N : ℕ} [NeZero N] {u : ZMod N} (hu : IsUnit u) :
    (u⁻¹)⁻¹ = u := by
  have h1 := zmod_mul_inv_of_isUnit (zmod_inv_isUnit hu)
  have h2 := zmod_inv_mul_of_isUnit hu
  calc
    (u⁻¹)⁻¹ = 1 * (u⁻¹)⁻¹ := (one_mul _).symm
    _ = (u * u⁻¹) * (u⁻¹)⁻¹ := by rw [zmod_mul_inv_of_isUnit hu]
    _ = u * (u⁻¹ * (u⁻¹)⁻¹) := mul_assoc _ _ _
    _ = u * 1 := by rw [h1]
    _ = u := mul_one _

private lemma zmod_inv_unique {N : ℕ} [NeZero N] {u v : ZMod N} (h : u * v = 1) :
    u⁻¹ = v := by
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, h⟩
  calc
    u⁻¹ = u⁻¹ * 1 := (mul_one _).symm
    _ = u⁻¹ * (u * v) := by rw [h]
    _ = (u⁻¹ * u) * v := (mul_assoc _ _ _).symm
    _ = 1 * v := by rw [zmod_inv_mul_of_isUnit hu]
    _ = v := one_mul _

private lemma zmod_inv_mul_eq {N : ℕ} [NeZero N] {a u : ZMod N} (ha : IsUnit a) (hu : IsUnit u) :
    (a * u)⁻¹ = a⁻¹ * u⁻¹ := by
  apply zmod_inv_unique
  calc
    (a * u) * (a⁻¹ * u⁻¹) = (a * a⁻¹) * (u * u⁻¹) := by ring
    _ = 1 * 1 := by rw [zmod_mul_inv_of_isUnit ha, zmod_mul_inv_of_isUnit hu]
    _ = 1 := mul_one 1

private lemma kloosterman_comm {N : ℕ} [NeZero N] (a d : ZMod N) :
    kloosterman N a d = kloosterman N d a := by
  unfold kloosterman
  refine Finset.sum_equiv
    { toFun := fun u ↦ if IsUnit u then u⁻¹ else u
      invFun := fun u ↦ if IsUnit u then u⁻¹ else u
      left_inv := fun u ↦ by
        by_cases hu : IsUnit u
        · simp [hu, zmod_inv_isUnit hu, zmod_inv_inv_of_isUnit hu]
        · simp [hu]
      right_inv := fun u ↦ by
        by_cases hu : IsUnit u
        · simp [hu, zmod_inv_isUnit hu, zmod_inv_inv_of_isUnit hu]
        · simp [hu] }
    (fun _ ↦ by simp) (fun u _ ↦ ?_)
  by_cases hu : IsUnit u
  · simp [hu, zmod_inv_isUnit hu, zmod_inv_inv_of_isUnit hu, add_comm]
  · simp [hu]

private lemma kloosterman_mul_unit {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) (d : ZMod N) :
    kloosterman N a d = kloosterman N 1 (a * d) := by
  unfold kloosterman
  refine Finset.sum_equiv
    { toFun := fun u ↦ a * u
      invFun := fun u ↦ a⁻¹ * u
      left_inv := fun u ↦ by
        dsimp only
        rw [← mul_assoc, zmod_inv_mul_of_isUnit ha, one_mul]
      right_inv := fun u ↦ by
        dsimp only
        rw [← mul_assoc, zmod_mul_inv_of_isUnit ha, one_mul] }
    (fun _ ↦ by simp) (fun u _ ↦ ?_)
  have hiff : IsUnit (a * u) ↔ IsUnit u :=
    ⟨fun h ↦ by
      have := (zmod_inv_isUnit ha).mul h
      rwa [← mul_assoc, zmod_inv_mul_of_isUnit ha, one_mul] at this,
     fun h ↦ ha.mul h⟩
  by_cases hu : IsUnit u
  · have hau : IsUnit (a * u) := hiff.mpr hu
    simp only [Equiv.coe_fn_mk, hu, hau, ↓reduceIte, one_mul]
    congr 1
    rw [zmod_inv_mul_eq ha hu]
    have : a * d * (a⁻¹ * u⁻¹) = (a * a⁻¹) * (d * u⁻¹) := by ring
    rw [this, zmod_mul_inv_of_isUnit ha, one_mul]
  · have hnau : ¬ IsUnit (a * u) := fun h ↦ hu (hiff.mp h)
    simp [hu, hnau]

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma norm_kloosterman_le_card_units (N : ℕ) [NeZero N] (a d : ZMod N) :
    ‖kloosterman N a d‖ ≤ ((Finset.univ.filter (fun u : ZMod N ↦ IsUnit u)).card : ℝ) := by
  unfold kloosterman
  calc
    ‖∑ u : ZMod N, if IsUnit u then ZMod.stdAddChar (a * u + d * u⁻¹) else 0‖
      ≤ ∑ u : ZMod N, ‖if IsUnit u then ZMod.stdAddChar (a * u + d * u⁻¹) else 0‖ :=
        norm_sum_le _ _
    _ = ∑ u : ZMod N, if IsUnit u then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs
        · exact norm_stdAddChar _
        · simp
    _ = ((Finset.univ.filter (fun u : ZMod N ↦ IsUnit u)).card : ℝ) := by
        rw [Finset.sum_boole]

private lemma sum_stdAddChar_mul_eq_zero {N : ℕ} [NeZero N] {c : ZMod N} (hc : c ≠ 0) :
    ∑ x : ZMod N, ZMod.stdAddChar (c * x) = 0 := by
  set S : ℂ := ∑ x : ZMod N, ZMod.stdAddChar (c * x)
  have hne : ZMod.stdAddChar c ≠ 1 := by
    intro h
    have : ZMod.stdAddChar c = ZMod.stdAddChar (0 : ZMod N) := by
      simpa using h
    exact hc (ZMod.injective_stdAddChar this)
  have hshift : ZMod.stdAddChar c * S = S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_equiv (Equiv.addLeft (1 : ZMod N)) (fun _ ↦ by simp) (fun x _ ↦ ?_)
    have hadd : (Equiv.addLeft (1 : ZMod N)) x = 1 + x := rfl
    rw [hadd, mul_add, mul_one, AddChar.map_add_eq_mul]
  have hsub : (ZMod.stdAddChar c - 1) * S = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

private lemma isUnit_zmod_prime_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (u : ZMod (p ^ k)) :
    IsUnit u ↔ ¬ (p ∣ u.val) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [isUnit_zmod_iff_coprime]
  constructor
  · intro hcop hdvd
    have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
    have h1 : p ∣ Nat.gcd u.val (p ^ k) := Nat.dvd_gcd hdvd hpk
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  · intro hndvd
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k

private lemma isUnit_intCast_prime_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (a : ℤ) :
    IsUnit (a : ZMod (p ^ k)) ↔ ¬ ((p : ℤ) ∣ a) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [isUnit_zmod_prime_pow_iff hp hk]
  have hmod : ((a : ZMod (p ^ k)).val : ℤ) ≡ a [ZMOD (p ^ k : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  have hp_dvd_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
  have hmodp : ((a : ZMod (p ^ k)).val : ℤ) ≡ a [ZMOD (p : ℤ)] :=
    hmod.of_dvd hp_dvd_pk
  constructor <;> intro h hd
  · apply h
    have hd' : (p : ℤ) ∣ ((a : ZMod (p ^ k)).val : ℤ) := hmodp.dvd_iff.mpr hd
    exact_mod_cast hd'
  · apply h
    have hd' : (p : ℤ) ∣ ((a : ZMod (p ^ k)).val : ℤ) := by exact_mod_cast hd
    exact hmodp.dvd_iff.mp hd'

private lemma kloosterman_zero_exp {p : ℕ} (hp : p.Prime) (a d : ℤ) :
    letI : NeZero (p ^ 0) := ⟨pow_ne_zero 0 hp.ne_zero⟩
    ‖kloosterman (p ^ 0) a d‖ ≤ ((0 + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ 0 : ℕ) : ℝ) := by
  have : NeZero (p ^ 0) := ⟨pow_ne_zero 0 hp.ne_zero⟩
  have hle := norm_kloosterman_le_card_units (p ^ 0) (a : ZMod (p ^ 0)) (d : ZMod (p ^ 0))
  have hcard : (Finset.univ.filter (fun u : ZMod (p ^ 0) ↦ IsUnit u)).card ≤ 1 := by
    calc
      (Finset.univ.filter (fun u : ZMod (p ^ 0) ↦ IsUnit u)).card
        ≤ (Finset.univ : Finset (ZMod (p ^ 0))).card := Finset.card_filter_le _ _
      _ = 1 := by rw [Finset.card_univ, ZMod.card, pow_zero]
  have hcard' : ((Finset.univ.filter (fun u : ZMod (p ^ 0) ↦ IsUnit u)).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  calc
    ‖kloosterman (p ^ 0) a d‖ ≤ 1 := hle.trans hcard'
    _ = ((0 + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ 0 : ℕ) : ℝ) := by simp

private lemma kloosterman_ramanujan_prime {p : ℕ} (hp : p.Prime) {a d : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hd : (p : ℤ) ∣ d) :
    letI : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
    ‖kloosterman (p ^ 1) a d‖ ≤ ((1 + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ 1 : ℕ) : ℝ) := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hda : (d : ZMod (p ^ 1)) = 0 := by
    rw [pow_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  have ha0 : (a : ZMod (p ^ 1)) ≠ 0 := by
    rw [pow_one, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ha
  have hsum_all : ∑ u : ZMod (p ^ 1), ZMod.stdAddChar ((a : ZMod (p ^ 1)) * u) = 0 :=
    sum_stdAddChar_mul_eq_zero ha0
  have hk_eq : kloosterman (p ^ 1) a d = -1 := by
    unfold kloosterman
    let f : ZMod (p ^ 1) → ℂ := fun u ↦ ZMod.stdAddChar ((a : ZMod (p ^ 1)) * u)
    have h0 : ¬ IsUnit (0 : ZMod (p ^ 1)) := by
      rw [isUnit_zmod_prime_pow_iff hp le_rfl]
      simp
    have hnz : ∀ u : ZMod (p ^ 1), u ≠ 0 → IsUnit u := by
      intro u hu
      rw [isUnit_zmod_prime_pow_iff hp le_rfl]
      intro hdvd
      apply hu
      have hlt : u.val < p := by simpa [pow_one] using u.val_lt
      have hval0 : u.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero u).mp hval0
    have h1 : (∑ u : ZMod (p ^ 1),
        if IsUnit u then ZMod.stdAddChar ((a : ZMod (p ^ 1)) * u + (d : ZMod (p ^ 1)) * u⁻¹) else 0) =
        ∑ u ∈ Finset.univ.erase (0 : ZMod (p ^ 1)), f u := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod (p ^ 1))), if_neg h0, add_zero]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [if_pos (hnz u (Finset.ne_of_mem_erase hu)), hda, zero_mul, add_zero]
    have h2 : (∑ u ∈ Finset.univ.erase (0 : ZMod (p ^ 1)), f u) + f 0 = ∑ u : ZMod (p ^ 1), f u :=
      Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod (p ^ 1)))
    have hf0 : f 0 = 1 := by simp only [f, mul_zero, AddChar.map_zero_eq_one]
    rw [h1]
    rw [hf0, hsum_all] at h2
    exact eq_neg_of_add_eq_zero_left h2
  rw [hk_eq, norm_neg, norm_one]
  have hp1 : (1 : ℝ) ≤ Real.sqrt ((p ^ 1 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (1 : ℕ) ≤ p ^ 1 := by simpa using hp.one_le
    exact_mod_cast this
  have : (1 : ℝ) ≤ 2 * Real.sqrt ((p ^ 1 : ℕ) : ℝ) := by linarith
  simpa using this

private lemma kloosterman_ramanujan_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {a d : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hd : (p : ℤ) ∣ d) :
    letI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    kloosterman (p ^ k) a d = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let s : ZMod (p ^ k) := ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))
  have hs2 : s * s = 0 := by
    show ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = 0
    rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
    exact Nat.pow_dvd_pow p (by omega)
  have hds : (d : ZMod (p ^ k)) * s = 0 := by
    rcases hd with ⟨d0, rfl⟩
    show ((p * d0 : ℤ) : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = 0
    have : ((p * d0 : ℤ) : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) =
        (d0 : ZMod (p ^ k)) * (((p ^ k : ℕ) : ZMod (p ^ k))) := by
      have hk1 : p * p ^ (k - 1) = p ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      push_cast [← hk1]
      ring
    rw [this, ZMod.natCast_self, mul_zero]
  have hunit_shift : ∀ u : ZMod (p ^ k), IsUnit (u + s) ↔ IsUnit u := by
    intro u
    have hmul : ∀ v : ZMod (p ^ k), IsUnit v → IsUnit (v + s) := by
      intro v hv
      refine isUnit_iff_exists_inv.mpr ⟨v⁻¹ - v⁻¹ * v⁻¹ * s, ?_⟩
      calc
        (v + s) * (v⁻¹ - v⁻¹ * v⁻¹ * s)
          = v * v⁻¹ + (v * v⁻¹ - 1) * (-v⁻¹ * s) - v⁻¹ * v⁻¹ * (s * s) := by ring
        _ = 1 + (1 - 1) * (-v⁻¹ * s) - v⁻¹ * v⁻¹ * 0 := by
            rw [zmod_mul_inv_of_isUnit hv, hs2]
        _ = 1 := by ring
    refine ⟨fun h ↦ ?_, hmul u⟩
    have hinv_s : IsUnit ((u + s) - s) := by
      refine isUnit_iff_exists_inv.mpr ⟨(u + s)⁻¹ + (u + s)⁻¹ * (u + s)⁻¹ * s, ?_⟩
      calc
        ((u + s) - s) * ((u + s)⁻¹ + (u + s)⁻¹ * (u + s)⁻¹ * s)
          = (u + s) * (u + s)⁻¹ + ((u + s) * (u + s)⁻¹ - 1) * ((u + s)⁻¹ * s) -
              (u + s)⁻¹ * (u + s)⁻¹ * (s * s) := by ring
        _ = 1 + (1 - 1) * ((u + s)⁻¹ * s) - (u + s)⁻¹ * (u + s)⁻¹ * 0 := by
            rw [zmod_mul_inv_of_isUnit h, hs2]
        _ = 1 := by ring
    simpa using hinv_s
  have hinv_shift : ∀ u : ZMod (p ^ k), IsUnit u → (u + s)⁻¹ = u⁻¹ - u⁻¹ * u⁻¹ * s := by
    intro u hu
    apply zmod_inv_unique
    calc
      (u + s) * (u⁻¹ - u⁻¹ * u⁻¹ * s)
        = u * u⁻¹ + (u * u⁻¹ - 1) * (-u⁻¹ * s) - u⁻¹ * u⁻¹ * (s * s) := by ring
      _ = 1 + (1 - 1) * (-u⁻¹ * s) - u⁻¹ * u⁻¹ * 0 := by
          rw [zmod_mul_inv_of_isUnit hu, hs2]
      _ = 1 := by ring
  have hshift : ZMod.stdAddChar ((a : ZMod (p ^ k)) * s) * kloosterman (p ^ k) a d =
      kloosterman (p ^ k) a d := by
    unfold kloosterman
    rw [Finset.mul_sum]
    refine Finset.sum_equiv (Equiv.addRight s) (fun _ ↦ by simp) (fun u _ ↦ ?_)
    change ZMod.stdAddChar ((a : ZMod (p ^ k)) * s) *
      (if IsUnit u then ZMod.stdAddChar ((a : ZMod (p ^ k)) * u + (d : ZMod (p ^ k)) * u⁻¹) else 0) =
      if IsUnit (u + s) then ZMod.stdAddChar ((a : ZMod (p ^ k)) * (u + s) + (d : ZMod (p ^ k)) * (u + s)⁻¹) else 0
    by_cases hu : IsUnit u
    · have hus : IsUnit (u + s) := (hunit_shift u).mpr hu
      simp only [hu, hus, ↓reduceIte]
      rw [← AddChar.map_add_eq_mul, hinv_shift u hu]
      congr 1
      have : (d : ZMod (p ^ k)) * (u⁻¹ - u⁻¹ * u⁻¹ * s) =
          (d : ZMod (p ^ k)) * u⁻¹ - u⁻¹ * u⁻¹ * ((d : ZMod (p ^ k)) * s) := by ring
      rw [this, hds, mul_zero, sub_zero]
      ring
    · have hnus : ¬ IsUnit (u + s) := fun h ↦ hu ((hunit_shift u).mp h)
      simp [hu, hnus]
  have has_ne : (a : ZMod (p ^ k)) * s ≠ 0 := by
    intro h0
    have : ((a * (p ^ (k - 1) : ℕ) : ℤ) : ZMod (p ^ k)) = 0 := by
      simpa [s] using h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    have hk_eq : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by
      have : p ^ k = p * p ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      exact_mod_cast this
    rw [hk_eq] at this
    have hpos : ((p ^ (k - 1) : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hdvd : (p : ℤ) ∣ a := by
      rcases this with ⟨q, hq⟩
      exact ⟨q, mul_right_cancel₀ hpos (by linarith)⟩
    exact ha hdvd
  have hchar_ne : ZMod.stdAddChar ((a : ZMod (p ^ k)) * s) ≠ 1 := by
    intro h1
    exact has_ne (ZMod.injective_stdAddChar (by simpa using h1))
  have hsub : (ZMod.stdAddChar ((a : ZMod (p ^ k)) * s) - 1) * kloosterman (p ^ k) a d = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hchar_ne)

private lemma norm_quad_gauss_sum {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A B : ZMod p) (hA : A ≠ 0) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ‖∑ t : ZMod p, ZMod.stdAddChar (A * t ^ 2 + B * t)‖ = Real.sqrt (p : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let S : ℂ := ∑ t : ZMod p, ZMod.stdAddChar (A * t ^ 2 + B * t)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  have hsq : ((‖S‖ : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    have hmul_conj : ((‖S‖ : ℝ) : ℂ) ^ 2 = S * starRingEnd ℂ S := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hmul_conj]
    have hconj : starRingEnd ℂ S = ∑ s : ZMod p, ZMod.stdAddChar (-(A * s ^ 2 + B * s)) := by
      simp only [S, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
      rw [Circle.coe_inv_eq_conj]
    rw [hconj, Finset.sum_mul_sum]
    have hreidx : ∑ t : ZMod p, ∑ s : ZMod p,
        ZMod.stdAddChar (A * t ^ 2 + B * t) * ZMod.stdAddChar (-(A * s ^ 2 + B * s)) =
        ∑ h : ZMod p, ZMod.stdAddChar (A * h ^ 2 + B * h) *
          ∑ s : ZMod p, ZMod.stdAddChar ((2 * A * h) * s) := by
      rw [Finset.sum_comm]
      have h1 : ∀ s : ZMod p, ∑ t : ZMod p,
          ZMod.stdAddChar (A * t ^ 2 + B * t) * ZMod.stdAddChar (-(A * s ^ 2 + B * s)) =
          ∑ h : ZMod p, ZMod.stdAddChar (A * h ^ 2 + B * h) *
            ZMod.stdAddChar ((2 * A * h) * s) := by
        intro s
        refine Finset.sum_equiv (Equiv.addRight (-s)) (fun _ ↦ by simp) (fun t _ ↦ ?_)
        change ZMod.stdAddChar (A * t ^ 2 + B * t) * ZMod.stdAddChar (-(A * s ^ 2 + B * s)) =
          ZMod.stdAddChar (A * (t + -s) ^ 2 + B * (t + -s)) * ZMod.stdAddChar (2 * A * (t + -s) * s)
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hreidx]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp [ZMod.card]
    · intro h _ hh
      have h2Ah : 2 * A * h ≠ 0 := mul_ne_zero (mul_ne_zero h2ne hA) hh
      rw [sum_stdAddChar_mul_eq_zero h2Ah, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsq_real : ‖S‖ ^ 2 = (p : ℝ) := by
    exact_mod_cast hsq
  calc
    ‖S‖ = Real.sqrt (‖S‖ ^ 2) := (Real.sqrt_sq (norm_nonneg S)).symm
    _ = Real.sqrt (p : ℝ) := by rw [hsq_real]

/- Section 2: Salié's Stationary-Phase Bound for Prime Powers `k ≥ 2` -/

private lemma zmod_sq_roots_card_odd {p m : ℕ} [NeZero (p ^ m)] (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (c : ZMod (p ^ m)) :
    (Finset.univ.filter (fun x : ZMod (p ^ m) ↦ IsUnit x ∧ x ^ 2 = c)).card ≤ 2 := by
  set S := Finset.univ.filter (fun x : ZMod (p ^ m) ↦ IsUnit x ∧ x ^ 2 = c)
  by_cases hS : S.Nonempty
  · rcases hS with ⟨x0, hx0⟩
    have hx0_mem := (Finset.mem_filter.mp hx0).2
    have hsub : S ⊆ ({x0, -x0} : Finset (ZMod (p ^ m))) := by
      intro x hx
      have hx_mem := (Finset.mem_filter.mp hx).2
      have hprod : (x - x0) * (x + x0) = 0 := by
        have : (x - x0) * (x + x0) = x ^ 2 - x0 ^ 2 := by ring
        rw [this, hx_mem.2, hx0_mem.2, sub_self]
      have hdvd : p ^ m ∣ (x - x0).val * (x + x0).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        simpa using hprod
      have hnotboth : ¬ (p ∣ (x - x0).val ∧ p ∣ (x + x0).val) := by
        rintro ⟨h1, h2⟩
        have hsum : p ∣ ((x - x0).val + (x + x0).val) := dvd_add h1 h2
        have h2x_eq : (((x - x0).val + (x + x0).val : ℕ) : ZMod (p ^ m)) = 2 * x := by
          push_cast
          simp only [ZMod.natCast_zmod_val]
          ring
        have h2x_dvd : p ∣ (2 * x).val := by
          have hmod : (2 * x).val ≡ (x - x0).val + (x + x0).val [MOD p ^ m] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            simpa using h2x_eq.symm
          exact (Nat.ModEq.dvd_iff (hmod.of_dvd (dvd_pow_self p (by omega))) (dvd_refl _)).mpr hsum
        have h2x_unit : IsUnit ((2 : ZMod (p ^ m)) * x) := by
          have h2u : IsUnit (2 : ZMod (p ^ m)) := by
            have := isUnit_intCast_prime_pow_iff hp hm (2 : ℤ)
            rw [Int.cast_ofNat] at this
            rw [this]
            intro hd
            have hd' : p ∣ 2 := by exact_mod_cast hd
            have := Nat.le_of_dvd (by norm_num) hd'
            have := hp.two_le
            omega
          exact h2u.mul hx_mem.1
        exact ((isUnit_zmod_prime_pow_iff hp hm (2 * x)).mp h2x_unit) h2x_dvd
      by_cases h1 : p ∣ (x - x0).val
      · have h2 : ¬ p ∣ (x + x0).val := fun h2 ↦ hnotboth ⟨h1, h2⟩
        have hcop : Nat.Coprime (p ^ m) (x + x0).val :=
          (hp.coprime_iff_not_dvd.mpr h2).pow_left m
        have hpm_dvd : p ^ m ∣ (x - x0).val := hcop.dvd_of_dvd_mul_right hdvd
        have hzero : x - x0 = 0 := by
          rw [← ZMod.natCast_zmod_val (x - x0), ZMod.natCast_eq_zero_iff]
          exact hpm_dvd
        have hx_eq : x = x0 := sub_eq_zero.mp hzero
        simp [hx_eq]
      · have hcop : Nat.Coprime (p ^ m) (x - x0).val :=
          (hp.coprime_iff_not_dvd.mpr h1).pow_left m
        have hpm_dvd : p ^ m ∣ (x + x0).val := hcop.dvd_of_dvd_mul_left hdvd
        have hzero : x + x0 = 0 := by
          rw [← ZMod.natCast_zmod_val (x + x0), ZMod.natCast_eq_zero_iff]
          exact hpm_dvd
        have hx_eq : x = -x0 := eq_neg_of_add_eq_zero_left hzero
        simp [hx_eq]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

private lemma zmod_sq_roots_card_two {m : ℕ} [NeZero (2 ^ m)] (hm : 2 ≤ m)
    (c : ZMod (2 ^ m)) :
    (Finset.univ.filter (fun x : ZMod (2 ^ m) ↦ IsUnit x ∧ x ^ 2 = c)).card ≤ 4 := by
  set S := Finset.univ.filter (fun x : ZMod (2 ^ m) ↦ IsUnit x ∧ x ^ 2 = c)
  by_cases hS : S.Nonempty
  · rcases hS with ⟨x0, hx0⟩
    have hx0_mem := (Finset.mem_filter.mp hx0).2
    let h : ZMod (2 ^ m) := ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m))
    have hsub : S ⊆ ({x0, x0 + h, -x0, -x0 + h} : Finset (ZMod (2 ^ m))) := by
      intro x hx
      have hx_mem := (Finset.mem_filter.mp hx).2
      have hprod : (x - x0) * (x + x0) = 0 := by
        have : (x - x0) * (x + x0) = x ^ 2 - x0 ^ 2 := by ring
        rw [this, hx_mem.2, hx0_mem.2, sub_self]
      have hdvd : 2 ^ m ∣ (x - x0).val * (x + x0).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        simpa using hprod
      have hnot4 : ¬ (4 ∣ (x - x0).val ∧ 4 ∣ (x + x0).val) := by
        rintro ⟨h1, h2⟩
        have hsum : 4 ∣ ((x - x0).val + (x + x0).val) := dvd_add h1 h2
        have h2x_eq : (((x - x0).val + (x + x0).val : ℕ) : ZMod (2 ^ m)) = 2 * x := by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring
        have h4_dvd_2m : 4 ∣ 2 ^ m := by
          show 2 ^ 2 ∣ 2 ^ m
          exact Nat.pow_dvd_pow 2 hm
        have hmod : (2 * x).val ≡ (x - x0).val + (x + x0).val [MOD 2 ^ m] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simpa using h2x_eq.symm
        have h4_dvd_2x : 4 ∣ (2 * x).val :=
          (Nat.ModEq.dvd_iff (hmod.of_dvd h4_dvd_2m) (dvd_refl _)).mpr hsum
        have h2x_mod : (2 * x).val ≡ 2 * x.val [MOD 2 ^ m] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast; simp
        have h4_dvd_2xv : 4 ∣ 2 * x.val :=
          (Nat.ModEq.dvd_iff (h2x_mod.of_dvd h4_dvd_2m) (dvd_refl _)).mp h4_dvd_2x
        have h2_dvd_xv : 2 ∣ x.val := by
          rcases h4_dvd_2xv with ⟨q, hq⟩
          exact ⟨q, by omega⟩
        exact ((isUnit_zmod_prime_pow_iff Nat.prime_two (by omega) x).mp hx_mem.1) h2_dvd_xv
      have hdiv_case : ∀ d : ZMod (2 ^ m), 2 ^ (m - 1) ∣ d.val → d = 0 ∨ d = h := by
        intro d hd
        rcases hd with ⟨q, hq⟩
        have hlt : d.val < 2 ^ m := d.val_lt
        have h2m : 2 ^ m = 2 ^ (m - 1) * 2 := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        have hq_lt : q < 2 := by
          rw [hq, h2m] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        interval_cases q
        · left
          rw [← ZMod.natCast_zmod_val d, hq]; simp
        · right
          rw [← ZMod.natCast_zmod_val d, hq]; simp [h]
      have hodd_split : ∀ a b : ℕ, 2 ^ m ∣ a * b → ¬ (4 ∣ b) → 2 ^ (m - 1) ∣ a := by
        intro a b hab hb4
        have h2m : 2 ^ m = 2 ^ (m - 1) * 2 := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        by_cases hb2 : 2 ∣ b
        · rcases hb2 with ⟨b', rfl⟩
          have hb'_odd : Nat.Coprime (2 ^ (m - 1)) b' := by
            have : ¬ 2 ∣ b' := fun h ↦ hb4 (by rcases h with ⟨q, rfl⟩; exact ⟨q, by ring⟩)
            exact (Nat.prime_two.coprime_iff_not_dvd.mpr this).pow_left (m - 1)
          have h1 : 2 ^ (m - 1) * 2 ∣ (a * b') * 2 := by
            rw [← h2m]; convert hab using 1; ring
          have h2 : 2 ^ (m - 1) ∣ a * b' := (mul_dvd_mul_iff_right (by norm_num)).mp h1
          exact hb'_odd.dvd_of_dvd_mul_right h2
        · have hb_cop : Nat.Coprime (2 ^ m) b :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr hb2).pow_left m
          exact (Nat.pow_dvd_pow 2 (by omega : m - 1 ≤ m)).trans (hb_cop.dvd_of_dvd_mul_right hab)
      by_cases h1 : 4 ∣ (x - x0).val
      · have h2 : ¬ 4 ∣ (x + x0).val := fun h2 ↦ hnot4 ⟨h1, h2⟩
        have hdvd1 := hodd_split (x - x0).val (x + x0).val hdvd h2
        rcases hdiv_case (x - x0) hdvd1 with hz | hh
        · have hx_eq : x = x0 := sub_eq_zero.mp hz
          simp [hx_eq]
        · have hx_eq : x = x0 + h := eq_add_of_sub_eq' hh
          simp [hx_eq]
      · have hdvd2 := hodd_split (x + x0).val (x - x0).val (by rwa [mul_comm]) h1
        rcases hdiv_case (x + x0) hdvd2 with hz | hh
        · have hx_eq : x = -x0 := eq_neg_of_add_eq_zero_left hz
          simp [hx_eq]
        · have hx_eq : x = -x0 + h := by
            calc
              x = (x + x0) - x0 := (add_sub_cancel_right x x0).symm
              _ = h - x0 := by rw [hh]
              _ = -x0 + h := by ring
          simp [hx_eq]
    have h4 : ({x0, x0 + h, -x0, -x0 + h} : Finset (ZMod (2 ^ m))).card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      exact Nat.succ_le_succ Finset.card_le_two
    exact (Finset.card_le_card hsub).trans h4
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

private lemma stdAddChar_mul_pow_eq {p a b : ℕ} [NeZero (p ^ (a + b))] [NeZero (p ^ b)]
    (hp : p.Prime) (n : ℕ) :
    ZMod.stdAddChar ((p ^ a * n : ℕ) : ZMod (p ^ (a + b))) =
      ZMod.stdAddChar (n : ZMod (p ^ b)) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  congr 1
  have hpa : (p : ℂ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpb : (p : ℂ) ^ b ≠ 0 := pow_ne_zero b (Nat.cast_ne_zero.mpr hp.ne_zero)
  push_cast [pow_add]
  field_simp [hpa, hpb]

/-- Universal linear-shift stationary-phase collapse for `k = a + b` with `1 ≤ b ≤ a`:
writing `u = x + p^a y` (`x ∈ (ZMod (p^a))^\times`, `y ∈ ZMod (p^b)`) collapses the `y`-sum
unless `x^2 ≡ c (mod p^b)`. -/
private lemma salie_linear_collapse {p a b : ℕ} [NeZero (p ^ (a + b))] [NeZero (p ^ a)]
    [NeZero (p ^ b)] (hp : p.Prime) (hb : 1 ≤ b) (hba : b ≤ a)
    (c : ZMod (p ^ (a + b))) :
    kloosterman (p ^ (a + b)) 1 c =
      (p ^ b : ℂ) * ∑ x : ZMod (p ^ a),
        if IsUnit x ∧ ((x.val : ZMod (p ^ b)) ^ 2 = (c.val : ZMod (p ^ b))) then
          ZMod.stdAddChar (((x.val : ZMod (p ^ (a + b))) + c * (x.val : ZMod (p ^ (a + b)))⁻¹))
        else 0 := by
  have ha : 1 ≤ a := le_trans hb hba
  let e : ZMod (p ^ a) × ZMod (p ^ b) ≃ ZMod (p ^ (a + b)) :=
    { toFun := fun xy ↦ ((xy.1.val + p ^ a * xy.2.val : ℕ) : ZMod (p ^ (a + b)))
      invFun := fun u ↦ (((u.val % p ^ a : ℕ) : ZMod (p ^ a)),
        ((u.val / p ^ a : ℕ) : ZMod (p ^ b)))
      left_inv := fun ⟨x, y⟩ ↦ by
        have hlt : x.val + p ^ a * y.val < p ^ (a + b) := by
          have hx := x.val_lt
          have hy := y.val_lt
          rw [pow_add]
          calc
            x.val + p ^ a * y.val < p ^ a + p ^ a * y.val := Nat.add_lt_add_right hx _
            _ = p ^ a * (y.val + 1) := by ring
            _ ≤ p ^ a * p ^ b := Nat.mul_le_mul_left _ hy
        have hval : ((x.val + p ^ a * y.val : ℕ) : ZMod (p ^ (a + b))).val =
            x.val + p ^ a * y.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        ext
        · simp only [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.val_lt,
            ZMod.natCast_zmod_val]
        · simp only [hval, Nat.add_mul_div_left _ _ (pow_pos hp.pos a),
            Nat.div_eq_of_lt x.val_lt, zero_add, ZMod.natCast_zmod_val]
      right_inv := fun u ↦ by
        have hdiv_lt : u.val / p ^ a < p ^ b := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos a), mul_comm, ← pow_add]
          exact u.val_lt
        have hm1 : ((u.val % p ^ a : ℕ) : ZMod (p ^ a)).val = u.val % p ^ a := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hp.pos a))]
        have hm2 : ((u.val / p ^ a : ℕ) : ZMod (p ^ b)).val = u.val / p ^ a := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
        simp only [hm1, hm2]
        rw [Nat.mod_add_div, ZMod.natCast_zmod_val] }
  unfold kloosterman
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hunit_eq : ∀ y : ZMod (p ^ b), IsUnit (e (x, y)) ↔ IsUnit x := by
    intro y
    rw [isUnit_zmod_prime_pow_iff hp (by omega), isUnit_zmod_prime_pow_iff hp ha]
    have hlt : x.val + p ^ a * y.val < p ^ (a + b) := by
      rw [pow_add]
      calc
        x.val + p ^ a * y.val < p ^ a + p ^ a * y.val := Nat.add_lt_add_right x.val_lt _
        _ = p ^ a * (y.val + 1) := by ring
        _ ≤ p ^ a * p ^ b := Nat.mul_le_mul_left _ y.val_lt
    have hval : (e (x, y)).val = x.val + p ^ a * y.val := by
      show ((x.val + p ^ a * y.val : ℕ) : ZMod (p ^ (a + b))).val = _
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval]
    have hpa : p ∣ p ^ a * y.val := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    exact not_congr (Nat.dvd_add_left hpa)
  by_cases hx : IsUnit x
  · have hx_ab : IsUnit (x.val : ZMod (p ^ (a + b))) := by
      simpa [e] using (hunit_eq 0).mpr hx
    have hpa2 : ((p ^ a : ℕ) : ZMod (p ^ (a + b))) * ((p ^ a : ℕ) : ZMod (p ^ (a + b))) = 0 := by
      rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow p (by omega)
    let x' : ZMod (p ^ (a + b)) := (x.val : ZMod (p ^ (a + b)))
    let pa : ZMod (p ^ (a + b)) := ((p ^ a : ℕ) : ZMod (p ^ (a + b)))
    have he_eq : ∀ y : ZMod (p ^ b), e (x, y) = x' + pa * (y.val : ZMod (p ^ (a + b))) := by
      intro y
      show ((x.val + p ^ a * y.val : ℕ) : ZMod (p ^ (a + b))) = _
      simp only [Nat.cast_add, Nat.cast_mul, x', pa]
    have hinv_e : ∀ y : ZMod (p ^ b),
        (e (x, y))⁻¹ = x'⁻¹ - x'⁻¹ * x'⁻¹ * pa * (y.val : ZMod (p ^ (a + b))) := by
      intro y
      apply zmod_inv_unique
      rw [he_eq y]
      calc
        (x' + pa * (y.val : ZMod (p ^ (a + b)))) *
            (x'⁻¹ - x'⁻¹ * x'⁻¹ * pa * (y.val : ZMod (p ^ (a + b))))
          = x' * x'⁻¹ + (x' * x'⁻¹ - 1) * (-x'⁻¹ * pa * (y.val : ZMod (p ^ (a + b)))) -
              x'⁻¹ * x'⁻¹ * (y.val : ZMod (p ^ (a + b))) ^ 2 * (pa * pa) := by ring
        _ = 1 + (1 - 1) * (-x'⁻¹ * pa * (y.val : ZMod (p ^ (a + b)))) -
              x'⁻¹ * x'⁻¹ * (y.val : ZMod (p ^ (a + b))) ^ 2 * 0 := by
            rw [zmod_mul_inv_of_isUnit hx_ab, hpa2]
        _ = 1 := by ring
    have hterm : ∀ y : ZMod (p ^ b),
        (if IsUnit (e (x, y)) then
          ZMod.stdAddChar (1 * e (x, y) + c * (e (x, y))⁻¹) else 0) =
        ZMod.stdAddChar (x' + c * x'⁻¹) *
          ZMod.stdAddChar (pa * (1 - c * x'⁻¹ * x'⁻¹) * (y.val : ZMod (p ^ (a + b)))) := by
      intro y
      rw [if_pos ((hunit_eq y).mpr hx), one_mul, hinv_e y, ← AddChar.map_add_eq_mul]
      congr 1
      rw [he_eq y]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    -- Convert `ZMod.stdAddChar (pa * w * y.val)` in `ZMod (p^(a+b))` to `ZMod.stdAddChar (w_b * y)` in `ZMod (p^b)`
    let w : ZMod (p ^ (a + b)) := 1 - c * x'⁻¹ * x'⁻¹
    let wb : ZMod (p ^ b) := (w.val : ZMod (p ^ b))
    have hchar_drop : ∀ y : ZMod (p ^ b),
        ZMod.stdAddChar (pa * (1 - c * x'⁻¹ * x'⁻¹) * (y.val : ZMod (p ^ (a + b)))) =
          ZMod.stdAddChar (wb * y) := by
      intro y
      have h1 : pa * (1 - c * x'⁻¹ * x'⁻¹) * (y.val : ZMod (p ^ (a + b))) =
          ((p ^ a * (w.val * y.val) : ℕ) : ZMod (p ^ (a + b))) := by
        rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc]
      have h2 : wb * y = ((w.val * y.val : ℕ) : ZMod (p ^ b)) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [h1, h2]
      exact stdAddChar_mul_pow_eq hp (w.val * y.val)
    simp_rw [hchar_drop]
    have hwb_zero_iff : wb = 0 ↔ (x.val : ZMod (p ^ b)) ^ 2 = (c.val : ZMod (p ^ b)) := by
      have hxb_unit : IsUnit (x.val : ZMod (p ^ b)) := by
        rw [isUnit_zmod_prime_pow_iff hp hb]
        have hlt : x.val % p ^ b < p ^ b := Nat.mod_lt _ (pow_pos hp.pos b)
        rw [ZMod.val_natCast]
        have hpb : p ∣ p ^ b := dvd_pow_self p (by omega)
        intro hd
        have : p ∣ x.val := (Nat.ModEq.dvd_iff (Nat.mod_modEq x.val (p ^ b) |>.of_dvd hpb) (dvd_refl _)).mp hd
        exact ((isUnit_zmod_prime_pow_iff hp ha x).mp hx) this
      have hcast_hom : ∀ z : ZMod (p ^ (a + b)),
          (ZMod.castHom (Nat.pow_dvd_pow p (by omega : b ≤ a + b)) (ZMod (p ^ b)) z) =
            (z.val : ZMod (p ^ b)) := by
        intro z
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        simp
      have hw_cast : wb = 1 - (c.val : ZMod (p ^ b)) * (x.val : ZMod (p ^ b))⁻¹ *
          (x.val : ZMod (p ^ b))⁻¹ := by
        have hmap := hcast_hom w
        show (w.val : ZMod (p ^ b)) = _
        rw [← hmap]
        have hinv_map : ZMod.castHom (Nat.pow_dvd_pow p (by omega : b ≤ a + b)) (ZMod (p ^ b)) x'⁻¹ =
            (x.val : ZMod (p ^ b))⁻¹ := by
          apply Eq.symm
          apply zmod_inv_unique
          have h1 := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (by omega : b ≤ a + b)) (ZMod (p ^ b)))
            (zmod_mul_inv_of_isUnit hx_ab)
          rw [map_mul, map_one] at h1
          have hx'_map : ZMod.castHom (Nat.pow_dvd_pow p (by omega : b ≤ a + b)) (ZMod (p ^ b)) x' =
              (x.val : ZMod (p ^ b)) := by
            simp only [x', map_natCast]
          rwa [hx'_map] at h1
        simp only [w, map_sub, map_one, map_mul, hinv_map]
        rw [hcast_hom c]
      rw [hw_cast, sub_eq_zero]
      constructor
      · intro h
        have := congrArg (fun t ↦ t * (x.val : ZMod (p ^ b)) ^ 2) h
        have hsq : (x.val : ZMod (p ^ b))⁻¹ * (x.val : ZMod (p ^ b))⁻¹ *
            (x.val : ZMod (p ^ b)) ^ 2 = 1 := by
          calc
            _ = ((x.val : ZMod (p ^ b))⁻¹ * (x.val : ZMod (p ^ b))) *
                ((x.val : ZMod (p ^ b))⁻¹ * (x.val : ZMod (p ^ b))) := by ring
            _ = 1 * 1 := by rw [zmod_inv_mul_of_isUnit hxb_unit]
            _ = 1 := mul_one 1
        rw [one_mul, mul_assoc, mul_assoc, ← mul_assoc _ _ ((x.val : ZMod (p ^ b)) ^ 2),
          hsq, mul_one] at this
        exact this
      · intro h
        rw [← h]
        calc
          (1 : ZMod (p ^ b)) = ((x.val : ZMod (p ^ b)) * (x.val : ZMod (p ^ b))⁻¹) *
              ((x.val : ZMod (p ^ b)) * (x.val : ZMod (p ^ b))⁻¹) := by
            rw [zmod_mul_inv_of_isUnit hxb_unit, one_mul]
          _ = (x.val : ZMod (p ^ b)) ^ 2 * (x.val : ZMod (p ^ b))⁻¹ *
              (x.val : ZMod (p ^ b))⁻¹ := by ring
    by_cases hcond : (x.val : ZMod (p ^ b)) ^ 2 = (c.val : ZMod (p ^ b))
    · have hwb0 : wb = 0 := hwb_zero_iff.mpr hcond
      rw [if_pos ⟨hx, hcond⟩, hwb0]
      simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow]
      ring
    · have hwb_ne : wb ≠ 0 := fun h ↦ hcond (hwb_zero_iff.mp h)
      simp only [hx, hcond, and_false, ↓reduceIte, sum_stdAddChar_mul_eq_zero hwb_ne, mul_zero]
  · simp only [hx, false_and, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [if_neg (fun h ↦ hx ((hunit_eq y).mp h))]

private lemma salie_bound_prime_pow {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 2 ≤ k)
    (c : ZMod (p ^ k)) (hc : IsUnit c) :
    ‖kloosterman (p ^ k) 1 c‖ ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hk4 : k < 4
    · -- k = 2 or k = 3: trivial card bound (2 ≤ 3*2 and 4 ≤ 4*√8)
      have hle := norm_kloosterman_le_card_units (2 ^ k) 1 c
      have hcard' : (Finset.univ.filter (fun u : ZMod (2 ^ k) ↦ IsUnit u)).card ≤ 2 ^ (k - 1) := by
        have hsub : Finset.univ.filter (fun u : ZMod (2 ^ k) ↦ IsUnit u) ⊆
            (Finset.range (2 ^ (k - 1))).image (fun j ↦ ((2 * j + 1 : ℕ) : ZMod (2 ^ k))) := by
          intro u hu
          have hodd : ¬ 2 ∣ u.val := (isUnit_zmod_prime_pow_iff Nat.prime_two (by omega) u).mp
            (Finset.mem_filter.mp hu).2
          refine Finset.mem_image.mpr ⟨u.val / 2, Finset.mem_range.mpr ?_, ?_⟩
          · have hlt := u.val_lt
            have : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
            omega
          · have : 2 * (u.val / 2) + 1 = u.val := by omega
            rw [this, ZMod.natCast_zmod_val]
        exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp)
      refine hle.trans ?_
      have hsq : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
        have hle_sq : (((2 ^ (k - 1) : ℕ) : ℝ)) ^ 2 ≤
            (((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          norm_cast
          interval_cases k <;> norm_num
        exact le_of_sq_le_sq hle_sq (by positivity)
      exact (Nat.cast_le.mpr hcard').trans hsq
    · -- p = 2, k ≥ 4: linear collapse with a = (k + 1) / 2, b = k / 2
      have hdecomp : ∃ a b : ℕ, a + b = k ∧ 2 ≤ b ∧ b ≤ a ∧ a - b ≤ 1 :=
        ⟨k - k / 2, k / 2, by omega, by omega, by omega, by omega⟩
      rcases hdecomp with ⟨a, b, rfl, hb, hba, hab_diff'⟩
      have : NeZero (2 ^ a) := ⟨pow_ne_zero _ (by norm_num)⟩
      have : NeZero (2 ^ b) := ⟨pow_ne_zero _ (by norm_num)⟩
      rw [salie_linear_collapse Nat.prime_two (by omega) hba c, norm_mul, norm_pow,
        Complex.norm_natCast]
      have hsum_le : ‖∑ x : ZMod (2 ^ a),
          if IsUnit x ∧ ((x.val : ZMod (2 ^ b)) ^ 2 = (c.val : ZMod (2 ^ b))) then
            ZMod.stdAddChar ((x.val : ZMod (2 ^ (a + b))) + c * (x.val : ZMod (2 ^ (a + b)))⁻¹)
          else 0‖ ≤
          ((Finset.univ.filter (fun x : ZMod (2 ^ a) ↦
            IsUnit x ∧ (x.val : ZMod (2 ^ b)) ^ 2 = (c.val : ZMod (2 ^ b)))).card : ℝ) := by
        calc
          _ ≤ ∑ x : ZMod (2 ^ a), ‖if IsUnit x ∧ ((x.val : ZMod (2 ^ b)) ^ 2 = (c.val : ZMod (2 ^ b))) then
                ZMod.stdAddChar ((x.val : ZMod (2 ^ (a + b))) + c * (x.val : ZMod (2 ^ (a + b)))⁻¹)
              else 0‖ := norm_sum_le _ _
          _ = ∑ x : ZMod (2 ^ a),
              if IsUnit x ∧ ((x.val : ZMod (2 ^ b)) ^ 2 = (c.val : ZMod (2 ^ b))) then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              split_ifs
              · exact norm_stdAddChar _
              · simp
          _ = _ := by rw [Finset.sum_boole]
      -- Bound the filtered card in ZMod (2^a) by 2^(a-b) * 4
      have hcard_a : (Finset.univ.filter (fun x : ZMod (2 ^ a) ↦
          IsUnit x ∧ (x.val : ZMod (2 ^ b)) ^ 2 = (c.val : ZMod (2 ^ b)))).card ≤
          2 ^ (a - b) * 4 := by
        let f : ZMod (2 ^ a) → ZMod (2 ^ b) := fun x ↦ (x.val : ZMod (2 ^ b))
        let T := Finset.univ.filter (fun y : ZMod (2 ^ b) ↦ IsUnit y ∧ y ^ 2 = (c.val : ZMod (2 ^ b)))
        have hT : T.card ≤ 4 := zmod_sq_roots_card_two hb _
        have hmaps : ∀ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ a) ↦
            IsUnit x ∧ (x.val : ZMod (2 ^ b)) ^ 2 = (c.val : ZMod (2 ^ b))), f x ∈ T := by
          intro x hx
          have hxm := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hxm.2⟩
          rw [isUnit_zmod_prime_pow_iff Nat.prime_two (by omega)]
          rw [ZMod.val_natCast]
          intro hd
          have h2b : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
          have : 2 ∣ x.val :=
            (Nat.ModEq.dvd_iff ((Nat.mod_modEq x.val (2 ^ b)).of_dvd h2b) (dvd_refl _)).mp hd
          exact ((isUnit_zmod_prime_pow_iff Nat.prime_two (by omega) x).mp hxm.1) this
        have hfiber : ∀ y ∈ T, ((Finset.univ.filter (fun x : ZMod (2 ^ a) ↦
            IsUnit x ∧ (x.val : ZMod (2 ^ b)) ^ 2 = (c.val : ZMod (2 ^ b)))).filter
            (fun x ↦ f x = y)).card ≤ 2 ^ (a - b) := by
          intro y _
          have hsub : (Finset.univ.filter (fun x : ZMod (2 ^ a) ↦
              IsUnit x ∧ (x.val : ZMod (2 ^ b)) ^ 2 = (c.val : ZMod (2 ^ b)))).filter
              (fun x ↦ f x = y) ⊆
              (Finset.range (2 ^ (a - b))).image (fun q ↦ ((y.val + 2 ^ b * q : ℕ) : ZMod (2 ^ a))) := by
            intro x hx
            have hfx : f x = y := (Finset.mem_filter.mp hx).2
            have hmod : x.val % 2 ^ b = y.val := by
              have := congrArg ZMod.val hfx
              rw [show (f x).val = x.val % 2 ^ b from ZMod.val_natCast (n := 2 ^ b) x.val] at this
              exact this
            refine Finset.mem_image.mpr ⟨x.val / 2 ^ b, Finset.mem_range.mpr ?_, ?_⟩
            · rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) b), ← pow_add,
                Nat.sub_add_cancel hba]
              exact x.val_lt
            · rw [← hmod, Nat.mod_add_div, ZMod.natCast_zmod_val]
          exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp)
        calc
          _ = ∑ y ∈ T, ((Finset.univ.filter (fun x : ZMod (2 ^ a) ↦
              IsUnit x ∧ (x.val : ZMod (2 ^ b)) ^ 2 = (c.val : ZMod (2 ^ b)))).filter
              (fun x ↦ f x = y)).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
          _ ≤ ∑ _y ∈ T, 2 ^ (a - b) := Finset.sum_le_sum hfiber
          _ = T.card * 2 ^ (a - b) := by simp
          _ ≤ 4 * 2 ^ (a - b) := Nat.mul_le_mul_right _ hT
          _ = 2 ^ (a - b) * 4 := mul_comm _ _
      calc
        (2 : ℝ) ^ b * ‖_‖ ≤ (2 : ℝ) ^ b * ((2 ^ (a - b) * 4 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (Nat.cast_le.mpr hcard_a)) (by positivity)
        _ ≤ ((a + b + 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ (a + b) : ℕ) : ℝ) := by
          have hab_diff : a - b = 0 ∨ a - b = 1 := by omega
          rcases hab_diff with h0 | h1
          · have hab_eq : a = b := by omega
            have h2b : Real.sqrt ((2 ^ (a + b) : ℕ) : ℝ) = (2 : ℝ) ^ b := by
              rw [hab_eq, pow_add, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul_self (by positivity)]
              norm_num
            rw [h0, h2b]
            have h4le : (4 : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ a + b + 1)
            push_cast at h4le ⊢
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) b]
          · have hab_eq : a = b + 1 := by omega
            have hle_sq : ((2 : ℝ) ^ b * ((2 ^ (a - b) * 4 : ℕ) : ℝ)) ^ 2 ≤
                (((a + b + 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ (a + b) : ℕ) : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), h1]
              have h6 : (6 : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 6 ≤ a + b + 1)
              have hpow : ((2 ^ (a + b) : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ b) ^ 2 := by
                rw [hab_eq]; push_cast [pow_add, pow_one]; ring
              rw [hpow]
              have h36 : (36 : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
              push_cast at h36 ⊢
              nlinarith [sq_nonneg ((2 : ℝ) ^ b)]
            exact le_of_sq_le_sq hle_sq (by positivity)
  · -- Odd prime p ≥ 3, k ≥ 2
    by_cases heven : Even k
    · rcases heven with ⟨m, rfl⟩
      have hm : 1 ≤ m := by omega
      have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
      rw [salie_linear_collapse hp hm le_rfl c, norm_mul, norm_pow, Complex.norm_natCast]
      have hsum_le : ‖∑ x : ZMod (p ^ m),
          if IsUnit x ∧ ((x.val : ZMod (p ^ m)) ^ 2 = (c.val : ZMod (p ^ m))) then
            ZMod.stdAddChar ((x.val : ZMod (p ^ (m + m))) + c * (x.val : ZMod (p ^ (m + m)))⁻¹)
          else 0‖ ≤ 2 := by
        have h1 : ‖∑ x : ZMod (p ^ m),
            if IsUnit x ∧ ((x.val : ZMod (p ^ m)) ^ 2 = (c.val : ZMod (p ^ m))) then
              ZMod.stdAddChar ((x.val : ZMod (p ^ (m + m))) + c * (x.val : ZMod (p ^ (m + m)))⁻¹)
            else 0‖ ≤
            ((Finset.univ.filter (fun x : ZMod (p ^ m) ↦
              IsUnit x ∧ x ^ 2 = (c.val : ZMod (p ^ m)))).card : ℝ) := by
          calc
            _ ≤ ∑ x : ZMod (p ^ m), ‖if IsUnit x ∧ ((x.val : ZMod (p ^ m)) ^ 2 = (c.val : ZMod (p ^ m))) then
                  ZMod.stdAddChar ((x.val : ZMod (p ^ (m + m))) + c * (x.val : ZMod (p ^ (m + m)))⁻¹)
                else 0‖ := norm_sum_le _ _
            _ = ∑ x : ZMod (p ^ m),
                if IsUnit x ∧ x ^ 2 = (c.val : ZMod (p ^ m)) then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                simp only [ZMod.natCast_zmod_val]
                split_ifs
                · exact norm_stdAddChar _
                · simp
            _ = _ := by rw [Finset.sum_boole]
        exact h1.trans (Nat.cast_le.mpr (zmod_sq_roots_card_odd hp hp2 hm _))
      have hsqrt : Real.sqrt ((p ^ (m + m) : ℕ) : ℝ) = (p : ℝ) ^ m := by
        rw [pow_add, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul_self (by positivity)]
      rw [hsqrt]
      have h2le : (2 : ℝ) ≤ ((m + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + m + 1)
      calc
        (p : ℝ) ^ m * ‖_‖ ≤ (p : ℝ) ^ m * 2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ ((m + m + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by
          nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) m]
    · -- Odd prime p ≥ 3, k = (m + 1) + m odd (m ≥ 1)
      have hk_odd : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp heven)
      have hdecomp : ∃ m : ℕ, (m + 1) + m = k ∧ 1 ≤ m :=
        ⟨k / 2, by omega, by omega⟩
      rcases hdecomp with ⟨m, rfl, hm⟩
      have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [salie_linear_collapse hp hm (by omega) c, norm_mul, norm_pow, Complex.norm_natCast]
      -- Group x : ZMod (p^(m+1)) by x = x0 + p^m * t (x0 : ZMod (p^m), t : ZMod p)
      let e : ZMod (p ^ m) × ZMod p ≃ ZMod (p ^ (m + 1)) :=
        { toFun := fun xt ↦ ((xt.1.val + p ^ m * xt.2.val : ℕ) : ZMod (p ^ (m + 1)))
          invFun := fun x ↦ (((x.val % p ^ m : ℕ) : ZMod (p ^ m)),
            ((x.val / p ^ m : ℕ) : ZMod p))
          left_inv := fun ⟨x0, t⟩ ↦ by
            have hlt : x0.val + p ^ m * t.val < p ^ (m + 1) := by
              rw [pow_succ]
              calc
                x0.val + p ^ m * t.val < p ^ m + p ^ m * t.val := Nat.add_lt_add_right x0.val_lt _
                _ = p ^ m * (t.val + 1) := by ring
                _ ≤ p ^ m * p := Nat.mul_le_mul_left _ t.val_lt
            have hval : ((x0.val + p ^ m * t.val : ℕ) : ZMod (p ^ (m + 1))).val =
                x0.val + p ^ m * t.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            ext
            · simp only [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x0.val_lt,
                ZMod.natCast_zmod_val]
            · simp only [hval, Nat.add_mul_div_left _ _ (pow_pos hp.pos m),
                Nat.div_eq_of_lt x0.val_lt, zero_add, ZMod.natCast_zmod_val]
          right_inv := fun x ↦ by
            have hdiv_lt : x.val / p ^ m < p := by
              rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos m), mul_comm, ← pow_succ]
              exact x.val_lt
            have hm1 : ((x.val % p ^ m : ℕ) : ZMod (p ^ m)).val = x.val % p ^ m := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_pos hp.pos m))]
            have hm2 : ((x.val / p ^ m : ℕ) : ZMod p).val = x.val / p ^ m := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
            simp only [hm1, hm2, Nat.mod_add_div, ZMod.natCast_zmod_val] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      -- Bound each x0-fiber by √p (if x0 is a root of x0^2 = c mod p^m) or 0
      let R := Finset.univ.filter (fun x0 : ZMod (p ^ m) ↦ IsUnit x0 ∧ x0 ^ 2 = (c.val : ZMod (p ^ m)))
      have hR_card : R.card ≤ 2 := zmod_sq_roots_card_odd hp hp2 hm _
      have hfiber_norm : ∀ x0 : ZMod (p ^ m),
          ‖∑ t : ZMod p,
            if IsUnit (e (x0, t)) ∧ ((e (x0, t)).val : ZMod (p ^ m)) ^ 2 = (c.val : ZMod (p ^ m)) then
              ZMod.stdAddChar (((e (x0, t)).val : ZMod (p ^ (m + 1 + m))) +
                c * ((e (x0, t)).val : ZMod (p ^ (m + 1 + m)))⁻¹)
            else 0‖ ≤ if x0 ∈ R then Real.sqrt (p : ℝ) else 0 := by
        intro x0
        have he_val : ∀ t : ZMod p, (e (x0, t)).val = x0.val + p ^ m * t.val := by
          intro t
          have hlt : x0.val + p ^ m * t.val < p ^ (m + 1) := by
            rw [pow_succ]
            calc
              x0.val + p ^ m * t.val < p ^ m + p ^ m * t.val := Nat.add_lt_add_right x0.val_lt _
              _ = p ^ m * (t.val + 1) := by ring
              _ ≤ p ^ m * p := Nat.mul_le_mul_left _ t.val_lt
          show ((x0.val + p ^ m * t.val : ℕ) : ZMod (p ^ (m + 1))).val = _
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hcond_eq : ∀ t : ZMod p,
            (IsUnit (e (x0, t)) ∧ ((e (x0, t)).val : ZMod (p ^ m)) ^ 2 = (c.val : ZMod (p ^ m))) ↔
              x0 ∈ R := by
          intro t
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          have hu : IsUnit (e (x0, t)) ↔ IsUnit x0 := by
            rw [isUnit_zmod_prime_pow_iff hp (by omega), isUnit_zmod_prime_pow_iff hp hm, he_val t]
            have hpm : p ∣ p ^ m * t.val := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
            exact not_congr (Nat.dvd_add_left hpm)
          have hsq : ((e (x0, t)).val : ZMod (p ^ m)) = x0 := by
            rw [he_val t]
            simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
              ZMod.natCast_zmod_val]
          rw [hu, hsq]
        by_cases hx0 : x0 ∈ R
        · simp only [hx0, ↓reduceIte, hcond_eq]
          have hx0_unit : IsUnit x0 := (Finset.mem_filter.mp hx0).2.1
          have hx0_sq : x0 ^ 2 = (c.val : ZMod (p ^ m)) := (Finset.mem_filter.mp hx0).2.2
          let x' : ZMod (p ^ (m + 1 + m)) := (x0.val : ZMod (p ^ (m + 1 + m)))
          let pm : ZMod (p ^ (m + 1 + m)) := ((p ^ m : ℕ) : ZMod (p ^ (m + 1 + m)))
          have hx'_unit : IsUnit x' := by
            rw [isUnit_zmod_prime_pow_iff hp (by omega)]
            have hlt : x0.val < p ^ (m + 1 + m) :=
              x0.val_lt.trans (Nat.pow_lt_pow_right hp.one_lt (by omega))
            rw [show x'.val = x0.val by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]]
            exact (isUnit_zmod_prime_pow_iff hp hm x0).mp hx0_unit
          have hpm3 : pm ^ 3 = 0 := by
            show ((p ^ m : ℕ) : ZMod (p ^ (m + 1 + m))) ^ 3 = 0
            rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
            exact Nat.pow_dvd_pow p (by omega)
          have hinv_t : ∀ t : ZMod p,
              ((e (x0, t)).val : ZMod (p ^ (m + 1 + m)))⁻¹ =
                x'⁻¹ - x'⁻¹ ^ 2 * pm * (t.val : ZMod (p ^ (m + 1 + m))) +
                x'⁻¹ ^ 3 * pm ^ 2 * (t.val : ZMod (p ^ (m + 1 + m))) ^ 2 := by
            intro t
            apply zmod_inv_unique
            have h1 : ((e (x0, t)).val : ZMod (p ^ (m + 1 + m))) =
                x' + pm * (t.val : ZMod (p ^ (m + 1 + m))) := by
              rw [he_val t]; simp only [Nat.cast_add, Nat.cast_mul, x', pm]
            rw [h1]
            calc
              (x' + pm * (t.val : ZMod (p ^ (m + 1 + m)))) *
                  (x'⁻¹ - x'⁻¹ ^ 2 * pm * (t.val : ZMod (p ^ (m + 1 + m))) +
                   x'⁻¹ ^ 3 * pm ^ 2 * (t.val : ZMod (p ^ (m + 1 + m))) ^ 2)
                = x' * x'⁻¹ + (x' * x'⁻¹ - 1) * (-x'⁻¹ * pm * (t.val : ZMod (p ^ (m + 1 + m))) +
                    x'⁻¹ ^ 2 * pm ^ 2 * (t.val : ZMod (p ^ (m + 1 + m))) ^ 2) +
                    x'⁻¹ ^ 3 * (t.val : ZMod (p ^ (m + 1 + m))) ^ 3 * pm ^ 3 := by ring
              _ = 1 + (1 - 1) * _ + x'⁻¹ ^ 3 * (t.val : ZMod (p ^ (m + 1 + m))) ^ 3 * 0 := by
                  rw [zmod_mul_inv_of_isUnit hx'_unit, hpm3]
              _ = 1 := by ring
          -- Since x0^2 = c mod p^m, 1 - c * x'⁻¹^2 is a multiple of p^m in ZMod (p^(2m+1))
          have hdvd_lin : p ^ m ∣ (1 - c * x'⁻¹ ^ 2).val := by
            have hcast := congrArg
              (ZMod.castHom (Nat.pow_dvd_pow p (by omega : m ≤ m + 1 + m)) (ZMod (p ^ m)))
              (rfl : (1 - c * x'⁻¹ ^ 2) = (1 - c * x'⁻¹ ^ 2))
            have hcast_eq : ZMod.castHom (Nat.pow_dvd_pow p (by omega : m ≤ m + 1 + m)) (ZMod (p ^ m))
                (1 - c * x'⁻¹ ^ 2) = 0 := by
              have hinv_c : ZMod.castHom (Nat.pow_dvd_pow p (by omega : m ≤ m + 1 + m)) (ZMod (p ^ m)) x'⁻¹ =
                  x0⁻¹ := by
                apply Eq.symm; apply zmod_inv_unique
                have := congrArg (ZMod.castHom (Nat.pow_dvd_pow p (by omega : m ≤ m + 1 + m)) (ZMod (p ^ m)))
                  (zmod_mul_inv_of_isUnit hx'_unit)
                simpa [x', map_mul, map_one, ZMod.natCast_zmod_val] using this
              have hc_c : ZMod.castHom (Nat.pow_dvd_pow p (by omega : m ≤ m + 1 + m)) (ZMod (p ^ m)) c =
                  (c.val : ZMod (p ^ m)) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val c]
                simp
              simp only [map_sub, map_one, map_mul, map_pow, hc_c, hinv_c, ← hx0_sq]
              have : x0 ^ 2 * x0⁻¹ ^ 2 = (x0 * x0⁻¹) ^ 2 := by ring
              rw [this, zmod_mul_inv_of_isUnit hx0_unit, one_pow, sub_self]
            have hval_c : ((1 - c * x'⁻¹ ^ 2).val : ZMod (p ^ m)) = 0 := by
              rw [← hcast_eq]
              conv_rhs => rw [← ZMod.natCast_zmod_val (1 - c * x'⁻¹ ^ 2)]
              simp
            exact (ZMod.natCast_eq_zero_iff _ _).mp hval_c
          rcases hdvd_lin with ⟨b0, hb0⟩
          have hlin_eq : (1 - c * x'⁻¹ ^ 2) = pm * (b0 : ZMod (p ^ (m + 1 + m))) := by
            rw [← ZMod.natCast_zmod_val (1 - c * x'⁻¹ ^ 2), hb0, Nat.cast_mul]
          let A_nat : ℕ := (c * x'⁻¹ ^ 3).val
          let A_p : ZMod p := (A_nat : ZMod p)
          let B_p : ZMod p := (b0 : ZMod p)
          have hA_ne : A_p ≠ 0 := by
            have hu_cx3 : IsUnit (c * x'⁻¹ ^ 3) :=
              hc.mul ((zmod_inv_isUnit hx'_unit).pow 3)
            intro h0
            have hd : p ∣ A_nat := (ZMod.natCast_eq_zero_iff A_nat p).mp h0
            exact ((isUnit_zmod_prime_pow_iff hp (by omega) _).mp hu_cx3) hd
          have hterm_t : ∀ t : ZMod p,
              ZMod.stdAddChar (((e (x0, t)).val : ZMod (p ^ (m + 1 + m))) +
                c * ((e (x0, t)).val : ZMod (p ^ (m + 1 + m)))⁻¹) =
              ZMod.stdAddChar (x' + c * x'⁻¹) *
                ZMod.stdAddChar (A_p * t ^ 2 + B_p * t) := by
            intro t
            have h1 : ((e (x0, t)).val : ZMod (p ^ (m + 1 + m))) =
                x' + pm * (t.val : ZMod (p ^ (m + 1 + m))) := by
              rw [he_val t]; simp only [Nat.cast_add, Nat.cast_mul, x', pm]
            rw [hinv_t t, h1]
            have hsplit : (x' + pm * (t.val : ZMod (p ^ (m + 1 + m)))) +
                c * (x'⁻¹ - x'⁻¹ ^ 2 * pm * (t.val : ZMod (p ^ (m + 1 + m))) +
                  x'⁻¹ ^ 3 * pm ^ 2 * (t.val : ZMod (p ^ (m + 1 + m))) ^ 2) =
                (x' + c * x'⁻¹) +
                  ((p ^ (2 * m) * (A_nat * t.val ^ 2 + b0 * t.val) : ℕ) :
                    ZMod (p ^ (m + 1 + m))) := by
              have hpm2 : pm ^ 2 = ((p ^ (2 * m) : ℕ) : ZMod (p ^ (m + 1 + m))) := by
                show ((p ^ m : ℕ) : ZMod (p ^ (m + 1 + m))) ^ 2 = _
                rw [← Nat.cast_pow, ← pow_mul, mul_comm m 2]
              have hA_eq : (A_nat : ZMod (p ^ (m + 1 + m))) = c * x'⁻¹ ^ 3 :=
                ZMod.natCast_zmod_val _
              calc
                (x' + pm * (t.val : ZMod (p ^ (m + 1 + m)))) +
                    c * (x'⁻¹ - x'⁻¹ ^ 2 * pm * (t.val : ZMod (p ^ (m + 1 + m))) +
                      x'⁻¹ ^ 3 * pm ^ 2 * (t.val : ZMod (p ^ (m + 1 + m))) ^ 2)
                  = (x' + c * x'⁻¹) + (1 - c * x'⁻¹ ^ 2) * pm * (t.val : ZMod (p ^ (m + 1 + m))) +
                      (c * x'⁻¹ ^ 3) * pm ^ 2 * (t.val : ZMod (p ^ (m + 1 + m))) ^ 2 := by ring
                _ = (x' + c * x'⁻¹) + pm ^ 2 * ((A_nat : ZMod (p ^ (m + 1 + m))) *
                      (t.val : ZMod (p ^ (m + 1 + m))) ^ 2 +
                      (b0 : ZMod (p ^ (m + 1 + m))) * (t.val : ZMod (p ^ (m + 1 + m)))) := by
                    rw [hlin_eq, ← hA_eq]; ring
                _ = _ := by
                    rw [hpm2]
                    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
            rw [hsplit, AddChar.map_add_eq_mul]
            congr 1
            have h2 : A_p * t ^ 2 + B_p * t =
                ((A_nat * t.val ^ 2 + b0 * t.val : ℕ) : ZMod p) := by
              simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, A_p, B_p]
            rw [h2, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
              ZMod.toCircle_natCast]
            congr 1
            have hp2m_ne : (p : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
            have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hexp : m + 1 + m = 2 * m + 1 := by omega
            rw [hexp, pow_succ]
            push_cast
            field_simp [hp2m_ne, hp_ne]
            ring
          simp_rw [hterm_t, ← Finset.mul_sum]
          rw [norm_mul, norm_stdAddChar, one_mul, norm_quad_gauss_sum hp hp2 A_p B_p hA_ne]
        · simp only [hx0, ↓reduceIte, hcond_eq, Finset.sum_const_zero, norm_zero, le_refl]
      have htotal : ‖∑ x0 : ZMod (p ^ m), ∑ t : ZMod p,
          if IsUnit (e (x0, t)) ∧ ((e (x0, t)).val : ZMod (p ^ m)) ^ 2 = (c.val : ZMod (p ^ m)) then
            ZMod.stdAddChar (((e (x0, t)).val : ZMod (p ^ (m + 1 + m))) +
              c * ((e (x0, t)).val : ZMod (p ^ (m + 1 + m)))⁻¹)
          else 0‖ ≤ 2 * Real.sqrt (p : ℝ) := by
        calc
          _ ≤ ∑ x0 : ZMod (p ^ m), ‖∑ t : ZMod p,
              if IsUnit (e (x0, t)) ∧ ((e (x0, t)).val : ZMod (p ^ m)) ^ 2 = (c.val : ZMod (p ^ m)) then
                ZMod.stdAddChar (((e (x0, t)).val : ZMod (p ^ (m + 1 + m))) +
                  c * ((e (x0, t)).val : ZMod (p ^ (m + 1 + m)))⁻¹)
              else 0‖ := norm_sum_le _ _
          _ ≤ ∑ x0 : ZMod (p ^ m), (if x0 ∈ R then Real.sqrt (p : ℝ) else 0) :=
              Finset.sum_le_sum fun x0 _ ↦ hfiber_norm x0
          _ = (R.card : ℝ) * Real.sqrt (p : ℝ) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * Real.sqrt (p : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR_card) (Real.sqrt_nonneg _)
      have hsqrt_odd : (p : ℝ) ^ m * Real.sqrt (p : ℝ) =
          Real.sqrt ((p ^ (m + 1 + m) : ℕ) : ℝ) := by
        have hexp : m + 1 + m = m + m + 1 := by omega
        rw [hexp, pow_succ, pow_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
          Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
      have h2le : (2 : ℝ) ≤ ((m + 1 + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ m + 1 + m + 1)
      calc
        (p : ℝ) ^ m * ‖_‖ ≤ (p : ℝ) ^ m * (2 * Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_left htotal (by positivity)
        _ = 2 * ((p : ℝ) ^ m * Real.sqrt (p : ℝ)) := by ring
        _ = 2 * Real.sqrt ((p ^ (m + 1 + m) : ℕ) : ℝ) := by rw [hsqrt_odd]
        _ ≤ ((m + 1 + m + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ (m + 1 + m) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h2le (Real.sqrt_nonneg _)

/- Section 3: Monic Polynomial Kloosterman L-Function and `K_r = -(α^r + β^r)` -/

private noncomputable def K_ext (p r : ℕ) [Fact p.Prime] (c : ZMod p) : ℂ :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : Fintype (GaloisField p r) := Fintype.ofFinite _
  ∑ x : GaloisField p r,
    if x ≠ 0 then
      ZMod.stdAddChar (Algebra.trace (ZMod p) (GaloisField p r)
        (x + algebraMap (ZMod p) (GaloisField p r) c * x⁻¹))
    else 0

private lemma K_ext_one (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    K_ext p 1 c = kloosterman p 1 c := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let : Fintype (GaloisField p 1) := Fintype.ofFinite _
  let ι : ZMod p →+* GaloisField p 1 := algebraMap (ZMod p) (GaloisField p 1)
  have hinj : Function.Injective ι := ι.injective
  have hcard1 : Fintype.card (GaloisField p 1) = Fintype.card (ZMod p) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, GaloisField.card p 1 one_ne_zero,
      pow_one, Nat.card_zmod]
  have hbij : Function.Bijective ι := (Fintype.bijective_iff_injective_and_card ι).mpr ⟨hinj, hcard1.symm⟩
  let e : ZMod p ≃ GaloisField p 1 := Equiv.ofBijective ι hbij
  unfold K_ext kloosterman
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have he : e u = ι u := rfl
  have htr : ∀ z : ZMod p, Algebra.trace (ZMod p) (GaloisField p 1) (ι z) = z := by
    intro z
    apply hinj
    rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank p one_ne_zero]
    simp [ι]
  by_cases hu : u = 0
  · subst hu
    simp [he]
  · have hu_unit : IsUnit u := isUnit_iff_ne_zero.mpr hu
    have hιu_ne : ι u ≠ 0 := fun h ↦ hu (hinj (by simpa using h))
    rw [he, if_pos hιu_ne, if_pos hu_unit, one_mul]
    congr 1
    rw [← map_inv₀ ι u, ← map_mul, ← map_add, htr]

private lemma poly_coeff_mul_zero {R : Type*} [Semiring R] (f g : R[X]) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private lemma poly_coeff_mul_one {R : Type*} [Semiring R] (f g : R[X]) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

private lemma poly_normalize_monic {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f.Monic) :
    normalize f = f := by
  rw [normalize_apply, Polynomial.coe_normUnit, hf.leadingCoeff, normUnit_one, Units.val_one,
    map_one, mul_one]

private noncomputable def traceSum {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : ZMod p :=
  if f.natDegree = 0 then 0 else -f.coeff (f.natDegree - 1)

private noncomputable def invTraceSum {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : ZMod p :=
  -f.coeff 1 / f.coeff 0

private noncomputable def chiPoly {p : ℕ} [Fact p.Prime] (c : ZMod p) (f : (ZMod p)[X]) : ℂ :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ZMod.stdAddChar (traceSum f + c * invTraceSum f)

private lemma chiPoly_one {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    chiPoly c (1 : (ZMod p)[X]) = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp [chiPoly, traceSum, invTraceSum, Polynomial.coeff_one]

private lemma traceSum_mul_monic {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) :
    traceSum (f * g) = traceSum f + traceSum g := by
  by_cases hfd : f.natDegree = 0
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hfd
    simp [hf1, traceSum]
  · by_cases hgd : g.natDegree = 0
    · have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg hgd
      simp [hg1, traceSum]
    · have hfgd : (f * g).natDegree = f.natDegree + g.natDegree := hf.natDegree_mul hg
      have hfg0 : f.natDegree + g.natDegree ≠ 0 := by omega
      simp only [traceSum, hfgd, hfd, hgd, hfg0, ↓reduceIte]
      rw [Polynomial.coeff_mul]
      let p1 : ℕ × ℕ := (f.natDegree, g.natDegree - 1)
      let p2 : ℕ × ℕ := (f.natDegree - 1, g.natDegree)
      have hp12 : p1 ≠ p2 := by
        intro h
        have h1 : f.natDegree = f.natDegree - 1 := congrArg Prod.fst h
        omega
      have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (f.natDegree + g.natDegree - 1),
          f.coeff x.1 * g.coeff x.2 =
          f.coeff p1.1 * g.coeff p1.2 + f.coeff p2.1 * g.coeff p2.2 := by
        rw [← Finset.sum_subset (s₁ := {p1, p2})]
        · rw [Finset.sum_pair hp12]
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;>
            simp only [Finset.HasAntidiagonal.mem_antidiagonal, p1, p2] <;> omega
        · intro x hx hnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases h1 : f.natDegree < x.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
          · by_cases h2 : g.natDegree < x.2
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]
            · exfalso
              have hx1 : x.1 = f.natDegree ∨ x.1 = f.natDegree - 1 := by omega
              rcases hx1 with hx1 | hx1
              · exact hnot.1 (Prod.ext hx1 (show x.2 = g.natDegree - 1 by omega))
              · exact hnot.2 (Prod.ext hx1 (show x.2 = g.natDegree by omega))
      rw [hsum]
      simp only [p1, p2, hf.coeff_natDegree, hg.coeff_natDegree, one_mul, mul_one]
      ring

private lemma invTraceSum_mul {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    invTraceSum (f * g) = invTraceSum f + invTraceSum g := by
  simp only [invTraceSum, poly_coeff_mul_zero, poly_coeff_mul_one]
  field_simp [hf0, hg0]
  ring

private lemma chiPoly_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    chiPoly c (f * g) = chiPoly c f * chiPoly c g := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [chiPoly, traceSum_mul_monic hf hg, invTraceSum_mul hf0 hg0]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The finite set of monic polynomials of degree `n` over `ZMod p` with nonzero constant term. -/
private noncomputable def monicOfDeg (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  (Finset.univ.image (fun v : Fin n → ZMod p ↦
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ))).filter
    (fun f ↦ f.coeff 0 ≠ 0)

private lemma mem_monicOfDeg_iff {p n : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) :
    f ∈ monicOfDeg p n ↔ f.Monic ∧ f.natDegree = n ∧ f.coeff 0 ≠ 0 := by
  simp only [monicOfDeg, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨v, rfl⟩, hf0⟩
    have hlt : (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).degree <
        (Polynomial.X ^ n : (ZMod p)[X]).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    refine ⟨(Polynomial.monic_X_pow n).add_of_left hlt, ?_, hf0⟩
    have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hlt
    rw [Polynomial.degree_X_pow] at hdeg
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  · rintro ⟨hmon, hdeg, hf0⟩
    refine ⟨⟨fun i ↦ f.coeff i, ?_⟩, hf0⟩
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hkn : k < n
    · have hne : k ≠ n := ne_of_lt hkn
      rw [if_neg hne, zero_add]
      rw [Finset.sum_eq_single ⟨k, hkn⟩]
      · simp
      · intro i _ hi
        have hik : k ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
        simp [hik]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hkeq : k = n
      · subst hkeq
        rw [if_pos rfl, Finset.sum_eq_zero, add_zero]
        · rw [← hdeg]; exact hmon.coeff_natDegree.symm
        · intro i _
          have : k ≠ (i : ℕ) := ne_of_gt i.2
          simp [this]
      · have hgt : f.natDegree < k := by omega
        rw [if_neg hkeq, zero_add, Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        intro i _
        have : k ≠ (i : ℕ) := by omega
        simp [this]

private lemma sum_chiPoly_monicOfDeg {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (n : ℕ) :
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    ∑ f ∈ monicOfDeg p n, chiPoly c f =
      match n with
      | 0 => 1
      | 1 => kloosterman p 1 c
      | 2 => (p : ℂ)
      | _ + 3 => 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let build : ∀ m : ℕ, (Fin m → ZMod p) → (ZMod p)[X] :=
    fun m v ↦ Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
  have hbuild_coeff : ∀ (m : ℕ) (v : Fin m → ZMod p) (k : ℕ),
      (build m v).coeff k = if h : k < m then v ⟨k, h⟩ else if k = m then 1 else 0 := by
    intro m v k
    simp only [build, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : k < m
    · rw [dif_pos h, if_neg (ne_of_lt h), zero_add]
      rw [Finset.sum_eq_single ⟨k, h⟩]
      · simp
      · intro i _ hi
        have : k ≠ (i : ℕ) := fun eq ↦ hi (Fin.ext eq.symm)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dif_neg h, Finset.sum_eq_zero, add_zero]
      intro i _
      have : k ≠ (i : ℕ) := by omega
      simp [this]
  have hbuild_inj : ∀ m, Function.Injective (build m) := by
    intro m v w hvw
    ext i
    have := congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) hvw
    simpa [hbuild_coeff, i.2] using this
  have hbuild_deg : ∀ m (v : Fin m → ZMod p), (build m v).natDegree = m := by
    intro m v
    refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hbuild_coeff, dif_neg (by omega), if_neg (by omega)]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hbuild_coeff, dif_neg (lt_irrefl m), if_pos rfl]
      exact one_ne_zero
  have hsum_eq : ∑ f ∈ monicOfDeg p n, chiPoly c f =
      ∑ v : Fin n → ZMod p, if (build n v).coeff 0 ≠ 0 then chiPoly c (build n v) else 0 := by
    rw [monicOfDeg, Finset.sum_filter, Finset.sum_image (fun a _ b _ h ↦ hbuild_inj n h)]
  rw [hsum_eq]
  match n with
  | 0 =>
    have huniq : ∀ v : Fin 0 → ZMod p, build 0 v = 1 := by
      intro v; simp [build]
    rw [Finset.sum_eq_single (Fin.elim0)]
    · simp [huniq, chiPoly_one]
    · intro v _ hv; exact absurd (Subsingleton.elim v Fin.elim0) hv
    · intro h; exact absurd (Finset.mem_univ _) h
  | 1 =>
    let e : ZMod p ≃ (Fin 1 → ZMod p) :=
      { toFun := fun u _ ↦ -u
        invFun := fun v ↦ -v 0
        left_inv := fun u ↦ neg_neg u
        right_inv := fun v ↦ by ext i; fin_cases i; simp }
    rw [← Equiv.sum_comp e]
    unfold kloosterman
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcoeff0 : (build 1 (e u)).coeff 0 = -u := by
      rw [hbuild_coeff]; simp [e]
    have hcoeff1 : (build 1 (e u)).coeff 1 = 1 := by
      rw [hbuild_coeff]; simp
    have hdeg1 : (build 1 (e u)).natDegree = 1 := hbuild_deg 1 (e u)
    by_cases hu : u = 0
    · subst hu; simp [hcoeff0]
    · have hu_unit : IsUnit u := isUnit_iff_ne_zero.mpr hu
      have hne0 : (build 1 (e u)).coeff 0 ≠ 0 := by rw [hcoeff0]; exact neg_ne_zero.mpr hu
      rw [if_pos hne0, if_pos hu_unit, one_mul]
      simp only [chiPoly, traceSum, invTraceSum, hdeg1, one_ne_zero, ↓reduceIte,
        Nat.sub_self, hcoeff0, hcoeff1]
      congr 1
      field_simp [hu]
  | 2 =>
    let e : ZMod p × ZMod p ≃ (Fin 2 → ZMod p) :=
      { toFun := fun ab i ↦ if i = 0 then ab.1 else ab.2
        invFun := fun v ↦ (v 0, v 1)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun v ↦ by ext i; fin_cases i <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ a0 : ZMod p,
        ∑ a1 : ZMod p, (if (build 2 (e (a0, a1))).coeff 0 ≠ 0 then chiPoly c (build 2 (e (a0, a1))) else 0) =
          if a0 = -c then (p : ℂ) else 0 := by
      intro a0
      have hc0 : ∀ a1, (build 2 (e (a0, a1))).coeff 0 = a0 := fun a1 ↦ by
        rw [hbuild_coeff]; simp [e]
      have hc1 : ∀ a1, (build 2 (e (a0, a1))).coeff 1 = a1 := fun a1 ↦ by
        rw [hbuild_coeff]; simp [e]
      have hdeg2 : ∀ a1, (build 2 (e (a0, a1))).natDegree = 2 := fun a1 ↦ hbuild_deg 2 _
      by_cases ha0 : a0 = 0
      · subst ha0
        have hnc : (0 : ZMod p) ≠ -c := fun h ↦ hc (neg_eq_zero.mp h.symm)
        simp [hc0, hnc]
      · have hrew : ∀ a1 : ZMod p,
            (if (build 2 (e (a0, a1))).coeff 0 ≠ 0 then chiPoly c (build 2 (e (a0, a1))) else 0) =
              ZMod.stdAddChar (-(1 + c / a0) * a1) := by
          intro a1
          rw [if_pos (by rw [hc0]; exact ha0)]
          simp only [chiPoly, traceSum, invTraceSum, hdeg2, hc0, hc1]
          congr 1
          have : -a1 + c * (-a1 / a0) = -(1 + c / a0) * a1 := by
            field_simp [ha0]; ring
          exact this
        simp_rw [hrew]
        by_cases ha0c : a0 = -c
        · subst ha0c
          have hcoef0 : -(1 + c / -c) = 0 := by
            rw [div_neg, div_self hc]; ring
          rw [if_pos rfl, hcoef0]
          simp [ZMod.card]
        · rw [if_neg ha0c]
          have hcoef_ne : -(1 + c / a0) ≠ 0 := by
            intro h
            have h1 : 1 + c / a0 = 0 := neg_eq_zero.mp h
            have h2 : a0 + c = 0 := by
              have := congrArg (· * a0) h1
              simp only [add_mul, one_mul, div_mul_cancel₀ _ ha0, zero_mul] at this
              exact this
            exact ha0c (eq_neg_of_add_eq_zero_left h2)
          exact sum_stdAddChar_mul_eq_zero hcoef_ne
    simp_rw [hinner]
    simp
  | m + 3 =>
    let last : Fin (m + 3) := ⟨m + 2, by omega⟩
    let e : (Fin (m + 2) → ZMod p) × ZMod p ≃ (Fin (m + 3) → ZMod p) :=
      { toFun := fun ⟨w, t⟩ i ↦ if h : (i : ℕ) < m + 2 then w ⟨i, h⟩ else t
        invFun := fun v ↦ (fun j ↦ v ⟨j, by omega⟩, v last)
        left_inv := fun ⟨w, t⟩ ↦ by
          ext i
          · simp [i.2]
          · simp [last]
        right_inv := fun v ↦ by
          ext i
          dsimp only
          split_ifs with h
          · rfl
          · congr 1; apply Fin.ext; simp only [last]; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hc0 : ∀ t, (build (m + 3) (e (w, t))).coeff 0 = w ⟨0, by omega⟩ := fun t ↦ by
      rw [hbuild_coeff, dif_pos (by omega)]
      simp [e]
    have hc1 : ∀ t, (build (m + 3) (e (w, t))).coeff 1 = w ⟨1, by omega⟩ := fun t ↦ by
      rw [hbuild_coeff, dif_pos (by omega)]
      simp [e]
    have hclast : ∀ t, (build (m + 3) (e (w, t))).coeff (m + 2) = t := fun t ↦ by
      rw [hbuild_coeff, dif_pos (by omega)]
      simp [e]
    by_cases hw0 : w ⟨0, by omega⟩ = 0
    · refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [if_neg (by rw [hc0, hw0]; exact not_not.mpr rfl)]
    · have hterm : ∀ t : ZMod p,
          (if (build (m + 3) (e (w, t))).coeff 0 ≠ 0 then chiPoly c (build (m + 3) (e (w, t))) else 0) =
            ZMod.stdAddChar (c * (-w ⟨1, by omega⟩ / w ⟨0, by omega⟩)) *
              ZMod.stdAddChar ((-1 : ZMod p) * t) := by
        intro t
        rw [if_pos (by rw [hc0]; exact hw0)]
        simp only [chiPoly, traceSum, invTraceSum, hbuild_deg, Nat.add_eq_zero_iff,
          OfNat.ofNat_ne_zero, and_false, ↓reduceIte, show m + 3 - 1 = m + 2 by omega,
          hc0, hc1, hclast, ← AddChar.map_add_eq_mul]
        congr 1; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_stdAddChar_mul_eq_zero (neg_ne_zero.mpr one_ne_zero), mul_zero]

private noncomputable def monicIrredLe (p r : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  (Finset.Icc 1 r).biUnion (fun d ↦ (monicOfDeg p d).filter Irreducible)

private lemma mem_monicIrredLe_iff {p r : ℕ} [Fact p.Prime] (P : (ZMod p)[X]) :
    P ∈ monicIrredLe p r ↔
      P.Monic ∧ Irreducible P ∧ P.coeff 0 ≠ 0 ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ r := by
  simp only [monicIrredLe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
    mem_monicOfDeg_iff]
  constructor
  · rintro ⟨d, ⟨hd1, hdr⟩, ⟨hmon, hdeg, h0⟩, hirr⟩
    exact ⟨hmon, hirr, h0, by omega, by omega⟩
  · rintro ⟨hmon, hirr, h0, h1, hr⟩
    exact ⟨P.natDegree, ⟨h1, hr⟩, ⟨hmon, rfl, h0⟩, hirr⟩

private lemma prod_X_sub_C_coeffs {E : Type*} [Field E] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → E) (hf : ∀ i ∈ s, f i ≠ 0) :
    let P : E[X] := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
    P.Monic ∧ P.natDegree = s.card ∧
      (s.Nonempty → P.coeff (s.card - 1) = -∑ i ∈ s, f i) ∧
      P.coeff 0 = (-1 : E) ^ s.card * ∏ i ∈ s, f i ∧
      P.coeff 1 = (-1 : E) ^ (s.card - 1) *
        (if s.Nonempty then ∑ i ∈ s, (∏ j ∈ s.erase i, f j) else 0) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    have hf_a : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases ih hf_s with ⟨hmon_s, hdeg_s, htop_s, hc0_s, hc1_s⟩
    set Q : E[X] := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
    have hP_eq : ∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (f i)) =
        (Polynomial.X - Polynomial.C (f a)) * Q := Finset.prod_insert ha
    have hmon_a : (Polynomial.X - Polynomial.C (f a)).Monic := Polynomial.monic_X_sub_C (f a)
    have hmon_P : ((Polynomial.X - Polynomial.C (f a)) * Q).Monic := hmon_a.mul hmon_s
    have hdeg_P : ((Polynomial.X - Polynomial.C (f a)) * Q).natDegree = (insert a s).card := by
      rw [hmon_a.natDegree_mul hmon_s, Polynomial.natDegree_X_sub_C, hdeg_s,
        Finset.card_insert_of_notMem ha, add_comm]
    refine ⟨by rw [hP_eq]; exact hmon_P, by rw [hP_eq]; exact hdeg_P, ?_, ?_, ?_⟩
    · intro _
      rw [hP_eq, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel, Finset.sum_insert ha]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hs : s.Nonempty
      · have hcard_pos : 0 < s.card := Finset.Nonempty.card_pos hs
        have h1 : Q.coeff (s.card - 1) = -∑ i ∈ s, f i := htop_s hs
        have h2 : Q.coeff s.card = 1 := by rw [← hdeg_s]; exact hmon_s.coeff_natDegree
        have hmul : (Polynomial.X * Q).coeff s.card = Q.coeff (s.card - 1) := by
          conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega]
          rw [Polynomial.coeff_X_mul]
        rw [hmul, h1, h2]
        ring
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs0
        simp [Q]
    · rw [hP_eq, Finset.card_insert_of_notMem ha, Finset.prod_insert ha,
        poly_coeff_mul_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_sub, hc0_s, pow_succ']
      ring
    · rw [hP_eq, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel,
        if_pos (Finset.insert_nonempty a s)]
      rw [poly_coeff_mul_one, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_sub, Polynomial.coeff_sub, Polynomial.coeff_X_one,
        Polynomial.coeff_C_succ, sub_zero, one_mul, hc0_s, hc1_s]
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      by_cases hs : s.Nonempty
      · rw [if_pos hs]
        have hcard_pos : 1 ≤ s.card := Finset.Nonempty.card_pos hs
        have hpow : (-1 : E) ^ s.card = (-1 : E) * (-1 : E) ^ (s.card - 1) := by
          conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ']
        have hsum_er : ∑ i ∈ s, ∏ j ∈ (insert a s).erase i, f j =
            f a * ∑ i ∈ s, ∏ j ∈ s.erase i, f j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
          rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
        rw [hsum_er, hpow]
        ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        simp

private lemma K_ext_eq_sum_irred (p r : ℕ) [Fact p.Prime] (hr : 0 < r) (c : ZMod p) :
    K_ext p r c =
      ∑ P ∈ monicIrredLe p r,
        if P.natDegree ∣ r then (P.natDegree : ℂ) * chiPoly c P ^ (r / P.natDegree) else 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let E := GaloisField p r
  let : Fintype E := Fintype.ofFinite _
  let ι : ZMod p →+* E := algebraMap (ZMod p) E
  have hfinrank : Module.finrank (ZMod p) E = r := GaloisField.finrank p (by omega)
  have hcardE : Fintype.card E = p ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r (by omega)
  -- Every nonzero x : E has minpoly in monicIrredLe p r with degree dividing r
  have hmin_props : ∀ x : E, x ≠ 0 →
      let P := minpoly (ZMod p) x
      P ∈ monicIrredLe p r ∧ P.natDegree ∣ r ∧
      P.map ι = ∏ i ∈ Finset.range P.natDegree, (Polynomial.X - Polynomial.C (x ^ (p ^ i))) ∧
      x ^ (p ^ P.natDegree) = x := by
    intro x hx
    set P := minpoly (ZMod p) x
    have hint : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
    have hmon : P.Monic := minpoly.monic hint
    have hirr : Irreducible P := minpoly.irreducible hint
    have hdeg_pos : 1 ≤ P.natDegree := minpoly.natDegree_pos hint
    have hP0 : P.coeff 0 ≠ 0 := by
      intro h0
      have hX_dvd : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr h0
      have hX_irred : Irreducible (Polynomial.X : (ZMod p)[X]) := Polynomial.irreducible_X
      rcases hX_dvd with ⟨q, hq⟩
      have hq_unit : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left hX_irred.not_isUnit
      rcases Polynomial.isUnit_iff.mp hq_unit with ⟨u, hu, rfl⟩
      have hu1 : u = 1 := by
        have := congrArg Polynomial.leadingCoeff hq
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
          Polynomial.leadingCoeff_C, one_mul] at this
        exact this.symm
      subst hu1
      have hPX : P = Polynomial.X := by simpa using hq
      have hroot : Polynomial.aeval x P = 0 := minpoly.aeval (ZMod p) x
      rw [hPX, Polynomial.aeval_X] at hroot
      exact hx hroot
    let Kx := IntermediateField.adjoin (ZMod p) ({x} : Set E)
    have hfinKx : Module.finrank (ZMod p) Kx = P.natDegree :=
      IntermediateField.adjoin.finrank hint
    have hdvd_r : P.natDegree ∣ r := by
      rw [← hfinrank, ← hfinKx]
      exact ⟨Module.finrank Kx E, (Module.finrank_mul_finrank (ZMod p) Kx E).symm⟩
    have hdeg_le : P.natDegree ≤ r := Nat.le_of_dvd hr hdvd_r
    have hmem : P ∈ monicIrredLe p r :=
      (mem_monicIrredLe_iff P).mpr ⟨hmon, hirr, hP0, hdeg_pos, hdeg_le⟩
    -- Card of Kx is p ^ P.natDegree, so x ^ (p ^ P.natDegree) = x
    let : Fintype Kx := Fintype.ofFinite _
    have hcardKx : Fintype.card Kx = p ^ P.natDegree := by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := Kx), ZMod.card, hfinKx]
    have hx_mem : x ∈ Kx := IntermediateField.mem_adjoin_simple_self (ZMod p) x
    have hx_pow : x ^ (p ^ P.natDegree) = x := by
      have h1 : (⟨x, hx_mem⟩ : Kx) ^ Fintype.card Kx = ⟨x, hx_mem⟩ := FiniteField.pow_card _
      rw [hcardKx] at h1
      exact congrArg Subtype.val h1
    -- Show x^(p^i) for i < d are distinct roots of P.map ι
    have hroot_pow : ∀ i : ℕ, (P.map ι).eval (x ^ (p ^ i)) = 0 := by
      intro i
      induction i with
      | zero =>
        rw [pow_zero, pow_one, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact minpoly.aeval (ZMod p) x
      | succ i ih =>
        rw [pow_succ, pow_mul]
        have hmap_p : ∀ (Q : (ZMod p)[X]) (z : E), (Q.map ι).eval (z ^ p) = ((Q.map ι).eval z) ^ p := by
          intro Q z
          induction Q using Polynomial.induction_on' with
          | add f g hf hg =>
            simp only [Polynomial.map_add, Polynomial.eval_add, hf, hg, add_pow_char]
          | monomial n a =>
            simp only [Polynomial.map_monomial, Polynomial.eval_monomial, mul_pow]
            have ha_p : (ι a) ^ p = ι a := by
              rw [← map_pow, ZMod.pow_card]
            rw [ha_p, ← pow_mul, mul_comm p n, pow_mul]
        rw [hmap_p P (x ^ p ^ i), ih, zero_pow hp.ne_zero]
    have hdistinct : ∀ i j : ℕ, i < P.natDegree → j < P.natDegree →
        x ^ (p ^ i) = x ^ (p ^ j) → i = j := by
      intro i j hi hj heq
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
      have hpow_eq : (x ^ (p ^ (j - i))) ^ (p ^ i) = x ^ (p ^ i) := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
        exact heq.symm
      have hfrob_inj : Function.Injective (fun z : E ↦ z ^ (p ^ i)) := by
        intro a b hab
        dsimp only at hab
        have hsub : (a - b) ^ (p ^ i) = 0 := by
          rw [sub_pow_char_pow, hab, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      have hfix : x ^ (p ^ (j - i)) = x := hfrob_inj hpow_eq
      -- Every element of Kx is fixed by z ↦ z ^ (p ^ (j - i))
      let S : Subfield E :=
        { carrier := {z : E | z ^ (p ^ (j - i)) = z}
          mul_mem' := fun {a b} ha hb ↦ by
            change (a * b) ^ (p ^ (j - i)) = a * b
            rw [mul_pow, ha, hb]
          one_mem' := by change (1 : E) ^ (p ^ (j - i)) = 1; exact one_pow _
          add_mem' := fun {a b} ha hb ↦ by
            change (a + b) ^ (p ^ (j - i)) = a + b
            rw [add_pow_char_pow, ha, hb]
          zero_mem' := by change (0 : E) ^ (p ^ (j - i)) = 0; exact zero_pow (pow_ne_zero _ hp.ne_zero)
          neg_mem' := fun {a} ha ↦ by
            change (-a) ^ (p ^ (j - i)) = -a
            by_cases hp2 : p = 2
            · subst hp2
              have : (-a) = a := CharTwo.neg_eq a
              rw [this, ha]
            · have hodd : Odd (p ^ (j - i)) := Odd.pow (hp.odd_of_ne_two hp2)
              rw [hodd.neg_pow, ha]
          inv_mem' := fun {a} ha ↦ by
            change (a⁻¹) ^ (p ^ (j - i)) = a⁻¹
            rw [inv_pow, ha] }
      have hsub_Kx : (Kx : Set E) ⊆ (S : Set E) := by
        have hKx_le : Kx.toSubfield ≤ S := by
          rw [show Kx.toSubfield = Subfield.closure (Set.range ι ∪ {x}) from by
            exact IntermediateField.adjoin_toSubfield (ZMod p) {x}]
          rw [Subfield.closure_le]
          rintro z (⟨a, rfl⟩ | rfl)
          · change (ι a) ^ (p ^ (j - i)) = ι a
            rw [← map_pow]
            congr 1
            clear * - hp
            induction (j - i) with
            | zero => simp
            | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
          · exact hfix
        exact hKx_le
      -- S has cardinality ≤ p ^ (j - i) because every z ∈ S is a root of X^(p^(j-i)) - X
      let Qk : E[X] := Polynomial.X ^ (p ^ (j - i)) - Polynomial.X
      have hQk_ne : Qk ≠ 0 :=
        FiniteField.X_pow_card_sub_X_ne_zero E (Nat.one_lt_pow (by omega) hp.one_lt)
      have hQk_deg : Qk.natDegree = p ^ (j - i) :=
        FiniteField.X_pow_card_sub_X_natDegree_eq E (Nat.one_lt_pow (by omega) hp.one_lt)
      have hcard_le : Fintype.card Kx ≤ Qk.roots.toFinset.card := by
        have hmem_roots : ∀ z : Kx, z.1 ∈ Qk.roots.toFinset := by
          intro z
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQk_ne, Polynomial.IsRoot.def]
          have hzS : z.1 ^ (p ^ (j - i)) = z.1 := hsub_Kx z.2
          simp [Qk, hzS]
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective
          (fun z : Kx ↦ (⟨z.1, hmem_roots z⟩ : Qk.roots.toFinset))
          (fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : Qk.roots.toFinset → E) hab))
      have hroots_le : Qk.roots.toFinset.card ≤ p ^ (j - i) :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Qk).trans hQk_deg.le)
      have hlt_pow : p ^ (j - i) < p ^ P.natDegree := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    -- Therefore P.map ι = ∏ i ∈ range d, (X - C (x^(p^i)))
    have hprod_eq : P.map ι =
        ∏ i ∈ Finset.range P.natDegree, (Polynomial.X - Polynomial.C (x ^ (p ^ i))) := by
      let R : Finset E := (Finset.range P.natDegree).image (fun i ↦ x ^ (p ^ i))
      have hR_card : R.card = P.natDegree := by
        rw [Finset.card_image_of_injOn]
        · exact Finset.card_range _
        · intro i hi j hj heq
          exact hdistinct i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
      have hR_dvd : (∏ a ∈ R, (Polynomial.X - Polynomial.C a)) ∣ P.map ι := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro a _ b _ hab
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
        · intro a ha
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
          exact Polynomial.dvd_iff_isRoot.mpr (hroot_pow i)
      have hprod_R : ∏ a ∈ R, (Polynomial.X - Polynomial.C a) =
          ∏ i ∈ Finset.range P.natDegree, (Polynomial.X - Polynomial.C (x ^ (p ^ i))) := by
        rw [Finset.prod_image]
        intro i hi j hj heq
        exact hdistinct i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
      rw [hprod_R] at hR_dvd
      have hmon_L : (P.map ι).Monic := hmon.map ι
      have hmon_R : (∏ i ∈ Finset.range P.natDegree, (Polynomial.X - Polynomial.C (x ^ (p ^ i)))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C _)
      have hdeg_L : (P.map ι).natDegree = P.natDegree := hmon.natDegree_map ι
      have hdeg_R : (∏ i ∈ Finset.range P.natDegree, (Polynomial.X - Polynomial.C (x ^ (p ^ i)))).natDegree =
          P.natDegree := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C _)]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one]
      rcases hR_dvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 ↦ hmon_L.ne_zero (by rw [hq, h0, mul_zero])
      have hq_deg : q.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hq
        rw [hdeg_L, Polynomial.natDegree_mul hmon_R.ne_zero hq_ne, hdeg_R] at this
        omega
      have hq_lc : q.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hq
        rw [hmon_L.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_R.leadingCoeff, one_mul] at this
        exact this.symm
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_lc hq_deg
      simpa [hq1] using hq
    exact ⟨hmem, hdvd_r, hprod_eq, hx_pow⟩
  -- For any x ≠ 0, its trace contribution equals chiPoly c (minpoly (ZMod p) x) ^ (r / d)
  have hterm_eq : ∀ x : E, x ≠ 0 →
      let P := minpoly (ZMod p) x
      ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + ι c * x⁻¹)) =
        chiPoly c P ^ (r / P.natDegree) := by
    intro x hx
    set P := minpoly (ZMod p) x
    rcases hmin_props x hx with ⟨hmem, hdvd_r, hprod_eq, hx_pow⟩
    rcases (mem_monicIrredLe_iff P).mp hmem with ⟨hmon, hirr, hP0, hdeg_pos, _⟩
    set d := P.natDegree
    have hf_ne : ∀ i ∈ Finset.range d, x ^ (p ^ i) ≠ 0 := fun i _ ↦ pow_ne_zero _ hx
    have hcoeffs := prod_X_sub_C_coeffs (Finset.range d) (fun i ↦ x ^ (p ^ i)) hf_ne
    rw [← hprod_eq, Finset.card_range] at hcoeffs
    rcases hcoeffs with ⟨_, _, htop, hc0, hc1⟩
    have hsum_x : ∑ i ∈ Finset.range d, x ^ (p ^ i) = ι (traceSum P) := by
      have hd_ne : d ≠ 0 := by omega
      have h1 : (P.map ι).coeff (d - 1) = -∑ i ∈ Finset.range d, x ^ (p ^ i) :=
        htop (Finset.nonempty_range_iff.mpr hd_ne)
      rw [Polynomial.coeff_map] at h1
      have htrP : traceSum P = -P.coeff (d - 1) := by
        simp only [traceSum, d, hd_ne, ↓reduceIte]
      rw [htrP, map_neg, h1, neg_neg]
    have hsum_inv : ∑ i ∈ Finset.range d, (x⁻¹) ^ (p ^ i) = ι (invTraceSum P) := by
      have hd_ne : d ≠ 0 := by omega
      have hne : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr hd_ne
      rw [if_pos hne] at hc1
      have hprod_ne : ∏ i ∈ Finset.range d, x ^ (p ^ i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr hf_ne
      have hdiv : ∑ i ∈ Finset.range d, (x⁻¹) ^ (p ^ i) =
          (∑ i ∈ Finset.range d, ∏ j ∈ (Finset.range d).erase i, x ^ (p ^ j)) /
            (∏ i ∈ Finset.range d, x ^ (p ^ i)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpe_ne : ∏ j ∈ (Finset.range d).erase i, x ^ (p ^ j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf_ne j (Finset.mem_of_mem_erase hj)
        rw [← Finset.mul_prod_erase _ _ hi, div_mul_eq_div_div, div_right_comm, div_self hpe_ne,
          one_div, inv_pow]
      rw [hdiv]
      have h0_eq : ι (P.coeff 0) = (-1 : E) ^ d * ∏ i ∈ Finset.range d, x ^ (p ^ i) := by
        rw [← Polynomial.coeff_map]; exact hc0
      have h1_eq : ι (P.coeff 1) = (-1 : E) ^ (d - 1) *
          ∑ i ∈ Finset.range d, ∏ j ∈ (Finset.range d).erase i, x ^ (p ^ j) := by
        rw [← Polynomial.coeff_map]; exact hc1
      have hpow_neg : (-1 : E) ^ d = (-1 : E) * (-1 : E) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have hneg_ne : (-1 : E) ^ (d - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      simp only [invTraceSum, map_div₀, map_neg, h0_eq, h1_eq, hpow_neg]
      have hden : (-1 : E) * (-1 : E) ^ (d - 1) * ∏ i ∈ Finset.range d, x ^ (p ^ i) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hneg_ne) hprod_ne
      rw [div_eq_div_iff hprod_ne hden]
      ring
    -- Trace over E is (r / d) times the length-d cycle sum
    have hcycle : ∀ z : E, z ^ (p ^ d) = z →
        ∑ j ∈ Finset.range r, z ^ (p ^ j) = ((r / d : ℕ) : E) * ∑ i ∈ Finset.range d, z ^ (p ^ i) := by
      intro z hz
      have hper : ∀ q i : ℕ, z ^ (p ^ (d * q + i)) = z ^ (p ^ i) := by
        intro q
        induction q with
        | zero => intro i; simp
        | succ q ih =>
          intro i
          have hexp : d * (q + 1) + i = d * q + (i + d) := by ring
          rw [hexp, ih (i + d), pow_add, mul_comm (p ^ i), pow_mul, hz]
      have hr_eq : Finset.range r = Finset.range (d * (r / d)) := by
        rw [Nat.mul_div_cancel' hdvd_r]
      rw [hr_eq]
      clear hr_eq
      induction (r / d) with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih]
        have hblock : ∑ i ∈ Finset.range d, z ^ (p ^ (d * q + i)) =
            ∑ i ∈ Finset.range d, z ^ (p ^ i) :=
          Finset.sum_congr rfl fun i _ ↦ hper q i
        rw [hblock, Nat.cast_succ]
        ring
    have hx_inv_pow : (x⁻¹) ^ (p ^ d) = x⁻¹ := by rw [inv_pow, hx_pow]
    have htr_eq : Algebra.trace (ZMod p) E (x + ι c * x⁻¹) =
        (r / d : ℕ) • (traceSum P + c * invTraceSum P) := by
      apply ι.injective
      rw [FiniteField.algebraMap_trace_eq_sum_pow, hfinrank, Nat.card_zmod]
      have hlin : ∑ j ∈ Finset.range r, (x + ι c * x⁻¹) ^ (p ^ j) =
          (∑ j ∈ Finset.range r, x ^ (p ^ j)) + ι c * (∑ j ∈ Finset.range r, (x⁻¹) ^ (p ^ j)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [add_pow_char_pow, mul_pow]
        have hc_p : (ι c) ^ (p ^ j) = ι c := by
          rw [← map_pow]
          congr 1
          clear * - hp
          induction j with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
        rw [hc_p]
      rw [hlin, hcycle x hx_pow, hcycle x⁻¹ hx_inv_pow, hsum_x, hsum_inv, nsmul_eq_mul,
        map_mul, map_natCast, map_add, map_mul]
      ring
    rw [htr_eq, AddChar.map_nsmul_eq_pow]
    rfl
  -- Count roots of each P ∈ monicIrredLe p r in E
  have hfiber_card : ∀ P ∈ monicIrredLe p r,
      (Finset.univ.filter (fun x : E ↦ x ≠ 0 ∧ minpoly (ZMod p) x = P)).card =
        if P.natDegree ∣ r then P.natDegree else 0 := by
    intro P hP
    rcases (mem_monicIrredLe_iff P).mp hP with ⟨hmon, hirr, hP0, hdeg_pos, hdeg_le⟩
    by_cases hdvd : P.natDegree ∣ r
    · rw [if_pos hdvd]
      -- P divides X^(p^d) - X, which divides X^(p^r) - X
      have hP_dvd_d : P ∣ Polynomial.X ^ (p ^ P.natDegree) - Polynomial.X := by
        have : Fact (Irreducible P) := ⟨hirr⟩
        let K := AdjoinRoot P
        have : Module.Finite (ZMod p) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
        have : Finite K := Module.finite_of_finite (ZMod p)
        let : Fintype K := Fintype.ofFinite K
        have hfinK : Module.finrank (ZMod p) K = P.natDegree := by
          rw [← AdjoinRoot.powerBasis_dim hmon.ne_zero]
          exact PowerBasis.finrank (AdjoinRoot.powerBasis hmon.ne_zero)
        have hcardK : Fintype.card K = p ^ P.natDegree := by
          rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card, hfinK]
        have hrootK : Polynomial.aeval (AdjoinRoot.root P)
            (Polynomial.X ^ (p ^ P.natDegree) - Polynomial.X : (ZMod p)[X]) = 0 := by
          simp only [map_sub, map_pow, Polynomial.aeval_X]
          have hpow := FiniteField.pow_card (AdjoinRoot.root P)
          rw [hcardK] at hpow
          exact sub_eq_zero.mpr hpow
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hrootK
        exact hrootK
      have hd_dvd_r : (Polynomial.X ^ (p ^ P.natDegree) - Polynomial.X : (ZMod p)[X]) ∣
          (Polynomial.X ^ (p ^ r) - Polynomial.X : (ZMod p)[X]) := by
        rcases hdvd with ⟨q, hq⟩
        have hq_pos : 1 ≤ q := by
          by_contra h0; push Not at h0; interval_cases q; simp at hq; omega
        rw [hq, pow_mul]
        set a := p ^ P.natDegree
        have ha : 1 ≤ a := Nat.one_le_pow _ _ hp.pos
        clear hq
        induction q with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hih := ih (by omega)
            have hstep : (Polynomial.X ^ (a ^ (k + 1)) - Polynomial.X : (ZMod p)[X]) =
                ((Polynomial.X ^ (a ^ k)) ^ a - Polynomial.X ^ (a ^ k)) +
                (Polynomial.X ^ (a ^ k) - Polynomial.X) := by
              rw [pow_succ, pow_mul]; ring
            rw [hstep]
            refine dvd_add ?_ hih
            have hsub_dvd : (Polynomial.X ^ a - Polynomial.X : (ZMod p)[X]) ∣
                (Polynomial.X ^ (a ^ k)) ^ a - Polynomial.X ^ (a ^ k) := by
              have hX_pow_dvd : (Polynomial.X ^ a - Polynomial.X : (ZMod p)[X]) ∣
                  (Polynomial.X ^ (a ^ k)) ^ a - Polynomial.X ^ a := by
                have hchar : ((Polynomial.X ^ (a ^ k) - Polynomial.X : (ZMod p)[X]) ^ a) =
                    (Polynomial.X ^ (a ^ k)) ^ a - Polynomial.X ^ a :=
                  sub_pow_char_pow _ _ P.natDegree
                rw [← hchar]
                exact dvd_pow hih (by omega)
              have : ((Polynomial.X ^ (a ^ k)) ^ a - Polynomial.X ^ (a ^ k) : (ZMod p)[X]) =
                  ((Polynomial.X ^ (a ^ k)) ^ a - Polynomial.X ^ a) -
                  (Polynomial.X ^ (a ^ k) - Polynomial.X) +
                  (Polynomial.X ^ a - Polynomial.X) := by ring
              rw [this]
              exact dvd_add (dvd_sub hX_pow_dvd hih) (dvd_refl _)
            exact hsub_dvd
      have hP_dvd_E : (P.map ι) ∣ (Polynomial.X ^ (p ^ r) - Polynomial.X : E[X]) := by
        have hmap := Polynomial.map_dvd ι (hP_dvd_d.trans hd_dvd_r)
        simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using hmap
      have hroots_all : (Polynomial.X ^ (p ^ r) - Polynomial.X : E[X]).roots = Finset.univ.val := by
        rw [← hcardE]
        exact FiniteField.roots_X_pow_card_sub_X E
      have hXpr_ne : (Polynomial.X ^ (p ^ r) - Polynomial.X : E[X]) ≠ 0 :=
        FiniteField.X_pow_card_sub_X_ne_zero E (Nat.one_lt_pow (by omega) hp.one_lt)
      have hnodup_P : (P.map ι).roots.Nodup := by
        have hle := Polynomial.roots.le_of_dvd hXpr_ne hP_dvd_E
        rw [hroots_all] at hle
        exact Multiset.nodup_of_le hle Finset.univ.nodup
      have hsplits_P : (P.map ι).Splits := by
        have hsp : (Polynomial.X ^ (p ^ r) - Polynomial.X : E[X]).Splits := by
          rw [Polynomial.splits_iff_card_roots, hroots_all, Finset.card_val, Finset.card_univ,
            hcardE, FiniteField.X_pow_card_sub_X_natDegree_eq E (Nat.one_lt_pow (by omega) hp.one_lt)]
        exact Polynomial.Splits.of_dvd hsp hXpr_ne hP_dvd_E
      have hcard_roots : (P.map ι).roots.card = P.natDegree := by
        rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits_P, hmon.natDegree_map ι]
      have hset_eq : Finset.univ.filter (fun x : E ↦ x ≠ 0 ∧ minpoly (ZMod p) x = P) =
          (P.map ι).roots.toFinset := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
          Polynomial.mem_roots (hmon.map ι).ne_zero, Polynomial.IsRoot.def, Polynomial.eval_map]
        constructor
        · rintro ⟨_, rfl⟩
          rw [← Polynomial.aeval_def]
          exact minpoly.aeval (ZMod p) x
        · intro hroot
          have hx0 : x ≠ 0 := by
            intro hx0; subst hx0
            rw [Polynomial.eval₂_at_zero] at hroot
            exact hP0 (ι.injective (by simpa using hroot))
          refine ⟨hx0, (minpoly.eq_of_irreducible_of_monic hirr (by rwa [Polynomial.aeval_def]) hmon).symm⟩
      rw [hset_eq, Multiset.toFinset_card_of_nodup hnodup_P, hcard_roots]
    · rw [if_neg hdvd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ ⟨hx0, hmin⟩
      have hdiv := (hmin_props x hx0).2.1
      rw [hmin] at hdiv
      exact hdvd hdiv
  -- Assemble K_ext fiberwise over monicIrredLe p r
  change (∑ x : E, if x ≠ 0 then
    ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + ι c * x⁻¹)) else 0) = _
  rw [← Finset.sum_filter]
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : E ↦ x ≠ 0), minpoly (ZMod p) x ∈ monicIrredLe p r :=
    fun x hx ↦ (hmin_props x (Finset.mem_filter.mp hx).2).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hconst : ∀ x ∈ (Finset.univ.filter (fun x : E ↦ x ≠ 0)).filter (fun x ↦ minpoly (ZMod p) x = P),
      ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + ι c * x⁻¹)) =
        chiPoly c P ^ (r / P.natDegree) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx
    have h1 := hterm_eq x hx.1.2
    rw [hx.2] at h1
    exact h1
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hfilt_eq : (Finset.univ.filter (fun x : E ↦ x ≠ 0)).filter (fun x ↦ minpoly (ZMod p) x = P) =
      Finset.univ.filter (fun x : E ↦ x ≠ 0 ∧ minpoly (ZMod p) x = P) := by
    ext x; simp
  rw [hfilt_eq, hfiber_card P hP]
  split_ifs <;> simp

/- Formal Power Series Derivative and Truncated Euler Product -/

private noncomputable def psDeriv (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) f

private lemma coeff_psDeriv (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (psDeriv f) = ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) f :=
  PowerSeries.coeff_mk n _

private lemma psDeriv_add (f g : PowerSeries ℂ) :
    psDeriv (f + g) = psDeriv f + psDeriv g := by
  ext n; simp only [coeff_psDeriv, map_add, mul_add]

private lemma psDeriv_C (a : ℂ) : psDeriv (PowerSeries.C a) = 0 := by
  ext n; simp [coeff_psDeriv]

private lemma psDeriv_one : psDeriv 1 = 0 := by
  ext n; simp [coeff_psDeriv, PowerSeries.coeff_one]

private lemma psDeriv_mul (f g : PowerSeries ℂ) :
    psDeriv (f * g) = psDeriv f * g + f * psDeriv g := by
  ext n
  have h1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff x.1 (psDeriv f) * PowerSeries.coeff x.2 g =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        (x.1 : ℂ) * PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g := by
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun x : ℕ × ℕ ↦ (x.1 : ℂ) * PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g)]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [coeff_psDeriv, mul_assoc]
  have h2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 (psDeriv g) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        (x.2 : ℂ) * PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g := by
    rw [Finset.Nat.sum_antidiagonal_succ' (f := fun x : ℕ × ℕ ↦ (x.2 : ℂ) * PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g)]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [coeff_psDeriv]; ring
  rw [coeff_psDeriv, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hsum : (x.1 : ℂ) + (x.2 : ℂ) = ((n + 1 : ℕ) : ℂ) := by exact_mod_cast hx
  rw [← hsum]; ring

private lemma psDeriv_X_pow (d : ℕ) :
    psDeriv (PowerSeries.X ^ d) =
      match d with
      | 0 => 0
      | d' + 1 => PowerSeries.C ((d' + 1 : ℕ) : ℂ) * PowerSeries.X ^ d' := by
  cases d with
  | zero => simp [psDeriv_one]
  | succ d' =>
    ext n
    simp only [coeff_psDeriv, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2
    · have : n = d' := by omega
      subst this; ring
    · omega
    · omega
    · simp

private noncomputable def geomPS (lam : ℂ) (d : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if d ∣ n then lam ^ (n / d) else 0

private lemma one_sub_mul_geomPS (lam : ℂ) {d : ℕ} (hd : 0 < d) :
    (1 - PowerSeries.C lam * PowerSeries.X ^ d) * geomPS lam d = 1 := by
  ext n
  have hterm : PowerSeries.coeff n (PowerSeries.C lam * PowerSeries.X ^ d * geomPS lam d) =
      if d ≤ n then if d ∣ n - d then lam * lam ^ ((n - d) / d) else 0 else 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with h1 h2
    · simp [geomPS, h2]
    · simp [geomPS, h2]
    · simp
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, hterm, geomPS, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0
    have hnd : ¬ d ≤ 0 := by omega
    simp [hnd]
  · rw [if_neg hn0]
    by_cases hdn : d ∣ n
    · have hle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn
      have hdsub : d ∣ n - d := Nat.dvd_sub hdn (dvd_refl d)
      rw [if_pos hdn, if_pos hle, if_pos hdsub]
      have hdiv : n / d = (n - d) / d + 1 := by
        rcases hdn with ⟨q, rfl⟩
        have hq : 1 ≤ q := by
          by_contra h; push Not at h; interval_cases q; simp at hn0
        have h1 : d * q - d = d * (q - 1) := by
          have hq1 : d * q = d * (q - 1) + d := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.mul_succ]
          omega
        rw [h1, Nat.mul_div_right _ hd, Nat.mul_div_right _ hd]
        omega
      rw [hdiv, pow_succ', sub_self]
    · rw [if_neg hdn]
      split_ifs with hle hdsub
      · exfalso
        have : d ∣ (n - d) + d := dvd_add hdsub (dvd_refl d)
        rw [Nat.sub_add_cancel hle] at this
        exact hdn this
      · simp
      · simp

private lemma X_mul_psDeriv_geomPS_mul (lam : ℂ) {d : ℕ} (hd : 0 < d) :
    PowerSeries.X * psDeriv (geomPS lam d) * (1 - PowerSeries.C lam * PowerSeries.X ^ d) =
      PowerSeries.C (d : ℂ) * PowerSeries.C lam * PowerSeries.X ^ d * geomPS lam d := by
  have h1 := congrArg psDeriv (one_sub_mul_geomPS lam hd)
  rw [psDeriv_mul, psDeriv_one] at h1
  have hdu : psDeriv (1 - PowerSeries.C lam * PowerSeries.X ^ d) =
      -PowerSeries.C lam * psDeriv (PowerSeries.X ^ d) := by
    rw [sub_eq_add_neg, psDeriv_add, psDeriv_one, zero_add]
    have : -(PowerSeries.C lam * PowerSeries.X ^ d) = PowerSeries.C (-lam) * PowerSeries.X ^ d := by
      rw [map_neg, neg_mul]
    rw [this, psDeriv_mul, psDeriv_C, zero_mul, zero_add, map_neg, neg_mul]
  rw [hdu] at h1
  have h2 : psDeriv (geomPS lam d) * (1 - PowerSeries.C lam * PowerSeries.X ^ d) =
      PowerSeries.C lam * psDeriv (PowerSeries.X ^ d) * geomPS lam d := by
    linear_combination h1
  rw [mul_assoc, h2]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
  rw [psDeriv_X_pow]
  have hX : (PowerSeries.X : PowerSeries ℂ) * PowerSeries.X ^ d' = PowerSeries.X ^ (d' + 1) := by
    rw [pow_succ']
  calc
    PowerSeries.X * (PowerSeries.C lam * (PowerSeries.C ((d' + 1 : ℕ) : ℂ) * PowerSeries.X ^ d') *
        geomPS lam (d' + 1))
      = PowerSeries.C ((d' + 1 : ℕ) : ℂ) * PowerSeries.C lam *
          (PowerSeries.X * PowerSeries.X ^ d') * geomPS lam (d' + 1) := by ring
    _ = _ := by rw [hX]

private lemma coeff_X_mul_psDeriv_geomPS_mul (lam : ℂ) {d r : ℕ} (hd : 0 < d) (hr : 0 < r) :
    PowerSeries.coeff r
      (PowerSeries.X * psDeriv (geomPS lam d) * (1 - PowerSeries.C lam * PowerSeries.X ^ d)) =
      if d ∣ r then (d : ℂ) * lam ^ (r / d) else 0 := by
  rw [X_mul_psDeriv_geomPS_mul lam hd, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hle : d ≤ r
  · rw [if_pos hle]
    simp only [geomPS, PowerSeries.coeff_mk]
    by_cases hdr : d ∣ r
    · have hdsub : d ∣ r - d := Nat.dvd_sub hdr (dvd_refl d)
      rw [if_pos hdsub, if_pos hdr]
      have hdiv : r / d = (r - d) / d + 1 := by
        rcases hdr with ⟨q, rfl⟩
        have hq : 1 ≤ q := by
          by_contra h; push Not at h; interval_cases q; simp at hr
        have h1 : d * q - d = d * (q - 1) := by
          have hq1 : d * q = d * (q - 1) + d := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.mul_succ]
          omega
        rw [h1, Nat.mul_div_right _ hd, Nat.mul_div_right _ hd]
        omega
      rw [hdiv, pow_succ']
    · have hndsub : ¬ d ∣ r - d := fun h ↦ hdr (by
        have := dvd_add h (dvd_refl d); rwa [Nat.sub_add_cancel hle] at this)
      simp [hndsub, hdr]
  · have hndr : ¬ d ∣ r := fun h ↦ hle (Nat.le_of_dvd hr h)
    simp [hle, hndr]

private lemma psDeriv_finset_prod_inv {ι : Type*} (s : Finset ι)
    (u v : ι → PowerSeries ℂ) (huv : ∀ i ∈ s, u i * v i = 1) :
    psDeriv (∏ i ∈ s, v i) * (∏ i ∈ s, u i) = ∑ i ∈ s, psDeriv (v i) * u i := by
  induction s using Finset.induction_on with
  | empty =>
    simp [psDeriv_one]
  | @insert a s ha ih =>
    have huv_a : u a * v a = 1 := huv a (Finset.mem_insert_self a s)
    have huv_s : ∀ i ∈ s, u i * v i = 1 := fun i hi ↦ huv i (Finset.mem_insert_of_mem hi)
    have hprod_s : (∏ i ∈ s, u i) * (∏ i ∈ s, v i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one huv_s
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, psDeriv_mul]
    calc
      (psDeriv (v a) * ∏ i ∈ s, v i + v a * psDeriv (∏ i ∈ s, v i)) * (u a * ∏ i ∈ s, u i)
        = psDeriv (v a) * u a * ((∏ i ∈ s, u i) * (∏ i ∈ s, v i)) +
            (u a * v a) * (psDeriv (∏ i ∈ s, v i) * ∏ i ∈ s, u i) := by ring
      _ = psDeriv (v a) * u a * 1 + 1 * (∑ i ∈ s, psDeriv (v i) * u i) := by
          rw [hprod_s, huv_a, ih huv_s]
      _ = psDeriv (v a) * u a + ∑ i ∈ s, psDeriv (v i) * u i := by ring

private noncomputable def monicSupp (p m : ℕ) [Fact p.Prime] (S : Finset (ZMod p)[X]) :
    Finset (ZMod p)[X] :=
  (monicOfDeg p m).filter (fun f ↦ ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors f, q ∈ S)

private lemma mem_monicSupp_iff {p m : ℕ} [Fact p.Prime] {S : Finset (ZMod p)[X]} {f : (ZMod p)[X]} :
    f ∈ monicSupp p m S ↔
      f ∈ monicOfDeg p m ∧ ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors f, q ∈ S := by
  simp [monicSupp]

private lemma coeff_prod_geomPS_eq_sum_monic (p r : ℕ) [Fact p.Prime] (c : ZMod p)
    {n : ℕ} (hn : n ≤ r) :
    PowerSeries.coeff n (∏ P ∈ monicIrredLe p r, geomPS (chiPoly c P) P.natDegree) =
      ∑ f ∈ monicOfDeg p n, chiPoly c f := by
  have hgen : ∀ (S : Finset (ZMod p)[X]), S ⊆ monicIrredLe p r → ∀ m : ℕ,
      PowerSeries.coeff m (∏ P ∈ S, geomPS (chiPoly c P) P.natDegree) =
        ∑ f ∈ monicSupp p m S, chiPoly c f := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      intro m
      rw [Finset.prod_empty, PowerSeries.coeff_one]
      by_cases hm : m = 0
      · subst hm
        have hfilt : monicSupp p 0 ∅ = {1} := by
          ext f
          simp only [mem_monicSupp_iff, mem_monicOfDeg_iff, Finset.mem_singleton,
            Finset.notMem_empty, imp_false]
          constructor
          · rintro ⟨⟨hmon, hdeg, _⟩, _⟩
            exact Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
          · rintro rfl
            simp
        rw [hfilt, Finset.sum_singleton, chiPoly_one, if_pos rfl]
      · rw [if_neg hm]
        refine (Finset.sum_eq_zero fun f hf ↦ ?_).symm
        exfalso
        rw [mem_monicSupp_iff, mem_monicOfDeg_iff] at hf
        rcases hf with ⟨⟨hmon, hdeg, _⟩, hsupp⟩
        have hf_ne : f ≠ 0 := hmon.ne_zero
        have hf_not_unit : ¬ IsUnit f := by
          intro hu
          have := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        have hnf_ne : UniqueFactorizationMonoid.normalizedFactors f ≠ (0 : Multiset (ZMod p)[X]) := by
          intro h0
          have hass := UniqueFactorizationMonoid.prod_normalizedFactors hf_ne
          rw [h0, Multiset.prod_zero] at hass
          exact hf_not_unit (associated_one_iff_isUnit.mp hass.symm)
        obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hnf_ne
        exact Finset.notMem_empty q (hsupp q hq)
    | @insert P S hPS ih =>
      have hP_mem : P ∈ monicIrredLe p r := hS (Finset.mem_insert_self P S)
      have hS_sub : S ⊆ monicIrredLe p r := fun Q hQ ↦ hS (Finset.mem_insert_of_mem hQ)
      rcases (mem_monicIrredLe_iff P).mp hP_mem with ⟨hP_mon, hP_irr, hP0, hP_deg_pos, _⟩
      have hP_norm : normalize P = P := poly_normalize_monic hP_mon
      intro m
      rw [Finset.prod_insert hPS, PowerSeries.coeff_mul]
      simp_rw [ih hS_sub]
      have hgeom_mk : ∀ a : ℕ, PowerSeries.coeff a (geomPS (chiPoly c P) P.natDegree) =
          if P.natDegree ∣ a then chiPoly c P ^ (a / P.natDegree) else 0 := fun a ↦
        PowerSeries.coeff_mk a _
      simp_rw [hgeom_mk]
      have hpart : monicSupp p m (insert P S) =
          (Finset.HasAntidiagonal.antidiagonal m).biUnion (fun ab ↦
            if P.natDegree ∣ ab.1 then
              (monicSupp p ab.2 S).image (fun g ↦ P ^ (ab.1 / P.natDegree) * g)
            else ∅) := by
        ext f
        simp only [mem_monicSupp_iff, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal,
          mem_monicOfDeg_iff]
        constructor
        · rintro ⟨⟨hf_mon, hf_deg, hf0⟩, hf_supp⟩
          let k := (UniqueFactorizationMonoid.normalizedFactors f).count P
          have hPk_dvd : P ^ k ∣ f := by
            have hle : Multiset.replicate k P ≤ UniqueFactorizationMonoid.normalizedFactors f :=
              Multiset.le_count_iff_replicate_le.mp le_rfl
            have hprod := Multiset.prod_dvd_prod_of_le hle
            rw [Multiset.prod_replicate] at hprod
            exact hprod.trans (UniqueFactorizationMonoid.prod_normalizedFactors hf_mon.ne_zero).dvd
          rcases hPk_dvd with ⟨g, hg⟩
          have hg_ne : g ≠ 0 := fun h0 ↦ hf_mon.ne_zero (by rw [hg, h0, mul_zero])
          have hPk_mon : (P ^ k).Monic := hP_mon.pow k
          have hg_mon : g.Monic := by
            have := congrArg Polynomial.leadingCoeff hg
            rw [hf_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hPk_mon.leadingCoeff, one_mul] at this
            exact this.symm
          have hg0 : g.coeff 0 ≠ 0 := by
            intro h0; apply hf0; rw [hg, poly_coeff_mul_zero, h0, mul_zero]
          have hdeg_eq : k * P.natDegree + g.natDegree = m := by
            rw [← hf_deg, hg, hPk_mon.natDegree_mul hg_mon, Polynomial.natDegree_pow]
          have hnf_eq : UniqueFactorizationMonoid.normalizedFactors f =
              Multiset.replicate k P + UniqueFactorizationMonoid.normalizedFactors g := by
            rw [hg, UniqueFactorizationMonoid.normalizedFactors_mul hPk_mon.ne_zero hg_ne,
              UniqueFactorizationMonoid.normalizedFactors_pow,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irr, hP_norm,
              Multiset.nsmul_singleton]
          have hg_noP : P ∉ UniqueFactorizationMonoid.normalizedFactors g := by
            intro hmem_g
            have hcnt := congrArg (Multiset.count P) hnf_eq
            simp only [Multiset.count_add, Multiset.count_replicate_self] at hcnt
            have hpos : 0 < (UniqueFactorizationMonoid.normalizedFactors g).count P :=
              Multiset.count_pos.mpr hmem_g
            omega
          have hg_supp : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors g, q ∈ S := by
            intro q hq
            have hq_f : q ∈ UniqueFactorizationMonoid.normalizedFactors f := by
              rw [hnf_eq]; exact Multiset.mem_add.mpr (Or.inr hq)
            rcases Finset.mem_insert.mp (hf_supp q hq_f) with rfl | hqS
            · exact absurd hq hg_noP
            · exact hqS
          refine ⟨(k * P.natDegree, g.natDegree), hdeg_eq, ?_⟩
          rw [if_pos (dvd_mul_left P.natDegree k), Finset.mem_image]
          refine ⟨g, mem_monicSupp_iff.mpr ⟨(mem_monicOfDeg_iff g).mpr ⟨hg_mon, rfl, hg0⟩, hg_supp⟩, ?_⟩
          rw [Nat.mul_div_cancel k hP_deg_pos, hg]
        · rintro ⟨⟨a, b⟩, hab, hmem⟩
          split_ifs at hmem with hdvd
          · rcases Finset.mem_image.mp hmem with ⟨g, hg, rfl⟩
            rw [mem_monicSupp_iff, mem_monicOfDeg_iff] at hg
            rcases hg with ⟨⟨hg_mon, hg_deg, hg0⟩, hg_supp⟩
            have hPk_mon : (P ^ (a / P.natDegree)).Monic := hP_mon.pow _
            have hPk0 : (P ^ (a / P.natDegree)).coeff 0 ≠ 0 := by
              rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
                ← Polynomial.coeff_zero_eq_eval_zero]
              exact pow_ne_zero _ hP0
            refine ⟨⟨hPk_mon.mul hg_mon, ?_, ?_⟩, ?_⟩
            · rw [hPk_mon.natDegree_mul hg_mon, Polynomial.natDegree_pow,
                Nat.div_mul_cancel hdvd, hg_deg, hab]
            · rw [poly_coeff_mul_zero]; exact mul_ne_zero hPk0 hg0
            · intro q hq
              rw [UniqueFactorizationMonoid.normalizedFactors_mul hPk_mon.ne_zero hg_mon.ne_zero,
                UniqueFactorizationMonoid.normalizedFactors_pow,
                UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irr, hP_norm,
                Multiset.nsmul_singleton, Multiset.mem_add] at hq
              rcases hq with hqP | hqS
              · have hqeq : q = P := (Multiset.mem_replicate.mp hqP).2
                rw [hqeq]; exact Finset.mem_insert_self P S
              · exact Finset.mem_insert_of_mem (hg_supp q hqS)
          · simp at hmem
      have hdisj : Set.PairwiseDisjoint (Finset.HasAntidiagonal.antidiagonal m : Set (ℕ × ℕ)) (fun ab ↦
          if P.natDegree ∣ ab.1 then
            (monicSupp p ab.2 S).image (fun g ↦ P ^ (ab.1 / P.natDegree) * g)
          else ∅) := by
        intro ab1 hab1 ab2 hab2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        split_ifs at hf1 with h1
        · split_ifs at hf2 with h2
          · rcases Finset.mem_image.mp hf1 with ⟨g1, hg1, rfl⟩
            rcases Finset.mem_image.mp hf2 with ⟨g2, hg2, heq⟩
            rw [mem_monicSupp_iff, mem_monicOfDeg_iff] at hg1 hg2
            have hcnt : ∀ (k : ℕ) (g : (ZMod p)[X]), g.Monic →
                (∀ q ∈ UniqueFactorizationMonoid.normalizedFactors g, q ∈ S) →
                (UniqueFactorizationMonoid.normalizedFactors (P ^ k * g)).count P = k := by
              intro k g hg_m hg_s
              rw [UniqueFactorizationMonoid.normalizedFactors_mul (hP_mon.pow k).ne_zero hg_m.ne_zero,
                UniqueFactorizationMonoid.normalizedFactors_pow,
                UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irr, hP_norm,
                Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self,
                mul_one]
              have hnot : P ∉ UniqueFactorizationMonoid.normalizedFactors g :=
                fun hm ↦ hPS (hg_s P hm)
              rw [Multiset.count_eq_zero.mpr hnot, add_zero]
            have hk_eq : ab1.1 / P.natDegree = ab2.1 / P.natDegree := by
              have hc1 := hcnt (ab1.1 / P.natDegree) g1 hg1.1.1 hg1.2
              have hc2 := hcnt (ab2.1 / P.natDegree) g2 hg2.1.1 hg2.2
              rw [heq] at hc2
              exact hc1.symm.trans hc2
            have ha_eq : ab1.1 = ab2.1 := by
              rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hk_eq]
            have hm1 : ab1.1 + ab1.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab1
            have hm2 : ab2.1 + ab2.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab2
            exact hne (Prod.ext ha_eq (by omega))
          · simp at hf2
        · simp at hf1
      rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      split_ifs with hdvd
      · rw [Finset.sum_image (fun g1 _ g2 _ h ↦ mul_left_cancel₀ (hP_mon.pow _).ne_zero h),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        rw [mem_monicSupp_iff, mem_monicOfDeg_iff] at hg
        have hchi_pow : ∀ k : ℕ, chiPoly c (P ^ k) = chiPoly c P ^ k := by
          intro k
          induction k with
          | zero => simp [chiPoly_one]
          | succ k ih =>
            rw [pow_succ, pow_succ, chiPoly_mul c (hP_mon.pow k) hP_mon _ hP0, ih]
            rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
              ← Polynomial.coeff_zero_eq_eval_zero]
            exact pow_ne_zero _ hP0
        rw [chiPoly_mul c (hP_mon.pow _) hg.1.1 _ hg.1.2.2, hchi_pow]
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
          ← Polynomial.coeff_zero_eq_eval_zero]
        exact pow_ne_zero _ hP0
      · simp
  rw [hgen (monicIrredLe p r) (Finset.Subset.refl _) n]
  have hsupp_all : monicSupp p n (monicIrredLe p r) = monicOfDeg p n := by
    ext f
    simp only [mem_monicSupp_iff, and_iff_left_iff_imp]
    intro hf
    rw [mem_monicOfDeg_iff] at hf
    rcases hf with ⟨hf_mon, hf_deg, hf0⟩
    intro q hq
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
    have hq_norm : normalize q = q := UniqueFactorizationMonoid.normalize_normalized_factor q hq
    have hq_dvd : q ∣ f := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
    have hq_ne : q ≠ 0 := hq_irr.ne_zero
    have hq_mon : q.Monic := by
      show q.leadingCoeff = 1
      rw [← hq_norm, normalize_apply, Polynomial.coe_normUnit, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, ← normalize_apply,
        normalize_eq_one.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq_ne))]
    have hq0 : q.coeff 0 ≠ 0 := by
      intro h0
      rcases hq_dvd with ⟨g, rfl⟩
      apply hf0
      rw [poly_coeff_mul_zero, h0, zero_mul]
    have hq_deg_pos : 1 ≤ q.natDegree := by
      by_contra h0
      have hzd : q.natDegree = 0 := by omega
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hzd
      exact hq_irr.not_isUnit (hq1 ▸ isUnit_one)
    have hq_deg_le : q.natDegree ≤ r :=
      (Polynomial.natDegree_le_of_dvd hq_dvd hf_mon.ne_zero).trans (by omega)
    exact (mem_monicIrredLe_iff q).mpr ⟨hq_mon, hq_irr, hq0, hq_deg_pos, hq_deg_le⟩
  rw [hsupp_all]

private lemma K_ext_eq_neg_pow_sum (p : ℕ) [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) :
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    ∃ α β : ℂ, α + β = -kloosterman p 1 c ∧ α * β = (p : ℂ) ∧
      ∀ r : ℕ, 0 < r → K_ext p r c = -(α ^ r + β ^ r) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set K1 : ℂ := kloosterman p 1 c
  -- Factor 1 + K1 * T + p * T^2 = (1 - α T)(1 - β T) in ℂ
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self (K1 ^ 2 - 4 * (p : ℂ))
  let α : ℂ := (-K1 + δ) / 2
  let β : ℂ := (-K1 - δ) / 2
  have hsum_ab : α + β = -K1 := by simp only [α, β]; ring
  have hprod_ab : α * β = (p : ℂ) := by
    simp only [α, β]
    have hδ2 : δ ^ 2 = K1 ^ 2 - 4 * (p : ℂ) := by rw [sq, ← hδ]
    linear_combination -hδ2 / 4
  refine ⟨α, β, hsum_ab, hprod_ab, fun r hr ↦ ?_⟩
  let S := monicIrredLe p r
  let Lr : PowerSeries ℂ := ∏ P ∈ S, geomPS (chiPoly c P) P.natDegree
  let Lr_inv : PowerSeries ℂ := ∏ P ∈ S, (1 - PowerSeries.C (chiPoly c P) * PowerSeries.X ^ P.natDegree)
  have hLr_mul : Lr_inv * Lr = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun P hP ↦ ?_
    exact one_sub_mul_geomPS _ ((mem_monicIrredLe_iff P).mp hP).2.2.2.1
  let Q : PowerSeries ℂ := (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X)
  let Q_inv : PowerSeries ℂ := geomPS α 1 * geomPS β 1
  have hQ_mul : Q * Q_inv = 1 := by
    calc
      Q * Q_inv = ((1 - PowerSeries.C α * PowerSeries.X) * geomPS α 1) *
          ((1 - PowerSeries.C β * PowerSeries.X) * geomPS β 1) := by ring
      _ = 1 * 1 := by
          rw [show PowerSeries.X = PowerSeries.X ^ 1 from (pow_one _).symm,
            one_sub_mul_geomPS α one_pos, one_sub_mul_geomPS β one_pos]
      _ = 1 := mul_one 1
  have hQ_expand : Q = 1 + PowerSeries.C K1 * PowerSeries.X + PowerSeries.C (p : ℂ) * PowerSeries.X ^ 2 := by
    simp only [Q]
    calc
      (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X)
        = 1 + PowerSeries.C (-(α + β)) * PowerSeries.X + PowerSeries.C (α * β) * PowerSeries.X ^ 2 := by
          simp only [map_neg, map_add, map_mul]; ring
      _ = 1 + PowerSeries.C K1 * PowerSeries.X + PowerSeries.C (p : ℂ) * PowerSeries.X ^ 2 := by
          rw [hsum_ab, neg_neg, hprod_ab]
  -- Lr and Q agree on all coefficients ≤ r
  have hcoeff_eq : ∀ n ≤ r, PowerSeries.coeff n Lr = PowerSeries.coeff n Q := by
    intro n hn
    rw [coeff_prod_geomPS_eq_sum_monic p r c hn, sum_chiPoly_monicOfDeg hc n, hQ_expand]
    match n with
    | 0 =>
      simp only [map_add, PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, zero_ne_one, mul_zero, add_zero, PowerSeries.coeff_X_pow,
        OfNat.zero_ne_ofNat]
    | 1 =>
      simp only [map_add, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, mul_one, zero_add, PowerSeries.coeff_X_pow, OfNat.one_ne_ofNat,
        mul_zero, add_zero]
      rfl
    | 2 =>
      simp only [map_add, PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, OfNat.ofNat_ne_one, mul_zero, add_zero,
        zero_add, PowerSeries.coeff_X_pow, mul_one]
    | m + 3 =>
      simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      have h2 : m + 3 ≠ 1 := by omega
      have h3 : m + 3 ≠ 2 := by omega
      simp [h2, h3]
  -- Therefore Lr_inv and Q_inv agree on all coefficients ≤ r
  have hmul_agree : ∀ f1 f2 g : PowerSeries ℂ,
      (∀ n ≤ r, PowerSeries.coeff n f1 = PowerSeries.coeff n f2) →
      ∀ n ≤ r, PowerSeries.coeff n (f1 * g) = PowerSeries.coeff n (f2 * g) := by
    intro f1 f2 g hfg n hn
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hfg x.1 (by omega)]
  have hinv_eq : ∀ n ≤ r, PowerSeries.coeff n Lr_inv = PowerSeries.coeff n Q_inv := by
    intro n hn
    have h1 : PowerSeries.coeff n (Lr * Q_inv) = PowerSeries.coeff n (Q * Q_inv) :=
      hmul_agree Lr Q Q_inv hcoeff_eq n hn
    have h2 : ∀ k ≤ r, PowerSeries.coeff k (Lr * Q_inv) = PowerSeries.coeff k 1 := by
      intro k hk
      rw [hmul_agree Lr Q Q_inv hcoeff_eq k hk, hQ_mul]
    have h3 := hmul_agree (Lr * Q_inv) 1 Lr_inv h2 n hn
    rw [one_mul, mul_comm (Lr * Q_inv) Lr_inv, ← mul_assoc, hLr_mul, one_mul] at h3
    exact h3.symm
  -- Therefore X * psDeriv Lr * Lr_inv and X * psDeriv Q * Q_inv agree at coeff r
  have hderiv_eq : ∀ n < r, PowerSeries.coeff n (psDeriv Lr) = PowerSeries.coeff n (psDeriv Q) := by
    intro n hn
    rw [coeff_psDeriv, coeff_psDeriv, hcoeff_eq (n + 1) (by omega)]
  have hlog_eq : PowerSeries.coeff r (PowerSeries.X * psDeriv Lr * Lr_inv) =
      PowerSeries.coeff r (PowerSeries.X * psDeriv Q * Q_inv) := by
    have hX_eq : ∀ f g : PowerSeries ℂ,
        PowerSeries.coeff r (PowerSeries.X * f * g) =
          PowerSeries.coeff (r - 1) (f * g) := by
      intro f g
      rw [mul_assoc]
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      rw [PowerSeries.coeff_succ_X_mul]
    rw [hX_eq, hX_eq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hderiv_eq x.1 (by omega), hinv_eq x.2 (by omega)]
  -- Evaluate LHS = K_ext p r c
  have hLHS : PowerSeries.coeff r (PowerSeries.X * psDeriv Lr * Lr_inv) = K_ext p r c := by
    rw [mul_assoc, psDeriv_finset_prod_inv S
      (fun P ↦ 1 - PowerSeries.C (chiPoly c P) * PowerSeries.X ^ P.natDegree)
      (fun P ↦ geomPS (chiPoly c P) P.natDegree)
      (fun P hP ↦ one_sub_mul_geomPS _ ((mem_monicIrredLe_iff P).mp hP).2.2.2.1),
      Finset.mul_sum, map_sum, K_ext_eq_sum_irred p r hr c]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [← mul_assoc]
    exact coeff_X_mul_psDeriv_geomPS_mul _ ((mem_monicIrredLe_iff P).mp hP).2.2.2.1 hr
  -- Evaluate RHS = -(α^r + β^r)
  have hRHS : PowerSeries.coeff r (PowerSeries.X * psDeriv Q * Q_inv) = -(α ^ r + β ^ r) := by
    have hdQ : PowerSeries.X * psDeriv Q * Q_inv =
        -(PowerSeries.X * psDeriv (geomPS α 1) * (1 - PowerSeries.C α * PowerSeries.X) +
          PowerSeries.X * psDeriv (geomPS β 1) * (1 - PowerSeries.C β * PowerSeries.X)) := by
      have ha_inv : (1 - PowerSeries.C α * PowerSeries.X) * geomPS α 1 = 1 := by
        simpa [pow_one] using one_sub_mul_geomPS α one_pos
      have hb_inv : (1 - PowerSeries.C β * PowerSeries.X) * geomPS β 1 = 1 := by
        simpa [pow_one] using one_sub_mul_geomPS β one_pos
      have hda := congrArg psDeriv ha_inv
      have hdb := congrArg psDeriv hb_inv
      rw [psDeriv_mul, psDeriv_one] at hda hdb
      have hdu_a : psDeriv (1 - PowerSeries.C α * PowerSeries.X) * geomPS α 1 =
          -psDeriv (geomPS α 1) * (1 - PowerSeries.C α * PowerSeries.X) := by
        linear_combination hda
      have hdu_b : psDeriv (1 - PowerSeries.C β * PowerSeries.X) * geomPS β 1 =
          -psDeriv (geomPS β 1) * (1 - PowerSeries.C β * PowerSeries.X) := by
        linear_combination hdb
      simp only [Q, Q_inv, psDeriv_mul]
      calc
        PowerSeries.X *
            (psDeriv (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) +
              (1 - PowerSeries.C α * PowerSeries.X) * psDeriv (1 - PowerSeries.C β * PowerSeries.X)) *
            (geomPS α 1 * geomPS β 1)
          = PowerSeries.X * (psDeriv (1 - PowerSeries.C α * PowerSeries.X) * geomPS α 1) *
              ((1 - PowerSeries.C β * PowerSeries.X) * geomPS β 1) +
            PowerSeries.X * (psDeriv (1 - PowerSeries.C β * PowerSeries.X) * geomPS β 1) *
              ((1 - PowerSeries.C α * PowerSeries.X) * geomPS α 1) := by ring
        _ = PowerSeries.X * (-psDeriv (geomPS α 1) * (1 - PowerSeries.C α * PowerSeries.X)) * 1 +
            PowerSeries.X * (-psDeriv (geomPS β 1) * (1 - PowerSeries.C β * PowerSeries.X)) * 1 := by
            rw [hdu_a, hdu_b, ha_inv, hb_inv]
        _ = _ := by ring
    rw [hdQ, map_neg, map_add]
    have ha1 := coeff_X_mul_psDeriv_geomPS_mul α one_pos hr
    have hb1 := coeff_X_mul_psDeriv_geomPS_mul β one_pos hr
    simp only [pow_one, one_dvd, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one] at ha1 hb1
    rw [ha1, hb1]
  rw [← hLHS, hlog_eq, hRHS]

/- Section 4: Stepanov's Polynomial Method and Weil's Kloosterman Bound -/

private lemma coeff_pow_char_pow_zero {E : Type*} [Field E] {p : ℕ} [CharP E p]
    (g : E[X]) (m : ℕ) :
    (g ^ (p ^ m)).coeff 0 = (g.coeff 0) ^ (p ^ m) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.coeff_zero_eq_eval_zero]

private lemma finset_sum_pow_char_pow {R : Type*} [CommSemiring R] {p : ℕ} [Fact p.Prime]
    [CharP R p] {ι : Type*} (s : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ m) = ∑ i ∈ s, (f i) ^ (p ^ m) := by
  have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero m hp.ne_zero)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

private lemma coeff_pow_char_pow_eq_zero_of_lt {E : Type*} [Field E] {p : ℕ} [Fact p.Prime]
    [CharP E p] (g : E[X]) (m : ℕ) {s : ℕ} (hs0 : 0 < s) (hsQ : s < p ^ m) :
    (g ^ (p ^ m)).coeff s = 0 := by
  have hpow : g ^ (p ^ m) =
      ∑ i ∈ g.support, Polynomial.monomial (i * p ^ m) ((g.coeff i) ^ (p ^ m)) := by
    conv_lhs => rw [Polynomial.as_sum_support g]
    rw [finset_sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.monomial_pow]
  rw [hpow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Polynomial.coeff_monomial, if_neg]
  intro heq
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp at heq; omega
  · have hge : p ^ m ≤ i * p ^ m := Nat.le_mul_of_pos_left _ hi
    omega

private lemma coeff_taylor_mul_pow_char_pow {E : Type*} [Field E] {p : ℕ} [Fact p.Prime]
    [CharP E p] (A B : E[X]) (x : E) (m : ℕ) {r : ℕ} (hr : r < p ^ m) :
    (Polynomial.taylor x (A * B ^ (p ^ m))).coeff r =
      (Polynomial.hasseDeriv r A).eval x * (B.eval x) ^ (p ^ m) := by
  rw [Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (r, 0)]
  · rw [coeff_pow_char_pow_zero, Polynomial.taylor_coeff, Polynomial.taylor_coeff_zero]
  · intro ab hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hb0 : 0 < ab.2 := by
      by_contra h
      have hb : ab.2 = 0 := by omega
      exact hne (Prod.ext (by omega) hb)
    have hbQ : ab.2 < p ^ m := by omega
    rw [coeff_pow_char_pow_eq_zero_of_lt _ m hb0 hbQ, mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero r)) h

private lemma sum_rootMultiplicity_le_natDegree {E : Type*} [Field E] (S : Finset E)
    (Φ : E[X]) :
    ∑ x ∈ S, Φ.rootMultiplicity x ≤ Φ.natDegree := by
  have h1 : ∑ x ∈ S, Φ.roots.count x ≤ Φ.roots.card := by
    have hle : S.sum (fun x ↦ Multiset.replicate (Φ.roots.count x) x) ≤ Φ.roots := by
      rw [Multiset.le_iff_count]
      intro a
      rw [Multiset.count_sum']
      by_cases ha : a ∈ S
      · rw [Finset.sum_eq_single a]
        · rw [Multiset.count_replicate_self]
        · intro x _ hxa
          rw [Multiset.count_replicate, if_neg hxa]
        · intro h; exact absurd ha h
      · rw [Finset.sum_eq_zero]
        · exact Nat.zero_le _
        · intro x hx
          rw [Multiset.count_replicate, if_neg (fun h : x = a ↦ ha (h ▸ hx))]
    calc
      ∑ x ∈ S, Φ.roots.count x = (S.sum (fun x ↦ Multiset.replicate (Φ.roots.count x) x)).card := by
        rw [Multiset.card_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Multiset.card_replicate]
      _ ≤ Φ.roots.card := Multiset.card_le_card hle
  calc
    ∑ x ∈ S, Φ.rootMultiplicity x = ∑ x ∈ S, Φ.roots.count x := by
      refine Finset.sum_congr rfl fun x _ ↦ (Polynomial.count_roots Φ).symm
    _ ≤ Φ.roots.card := h1
    _ ≤ Φ.natDegree := Polynomial.card_roots' Φ

private lemma stepanov_finrank_ineq {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2 ≤ m) :
    (p ^ m - 3 * p) * (p ^ (2 * m - 1) + p ^ (m - 1) + 2 * p ^ m) <
      p * p ^ (m - 1) * p ^ (2 * m - 1) := by
  set Q := p ^ m
  set K := p ^ (m - 1)
  set I := p ^ (2 * m - 1)
  have hQ_eq : Q = p * K := by
    show p ^ m = p * p ^ (m - 1)
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hI_eq : I = Q * K := by
    show p ^ (2 * m - 1) = p ^ m * p ^ (m - 1)
    rw [← pow_add, show m + (m - 1) = 2 * m - 1 by omega]
  have hpI_eq : p * I = Q * Q := by rw [hI_eq, hQ_eq]; ring
  have hQ_ge_5p : 5 * p ≤ Q := by
    have h1 : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
    have h2 : 5 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p hp5
    exact h2.trans h1
  have hK_pos : 0 < K := pow_pos hp.pos (m - 1)
  have hK_lt_Q : K < Q := by rw [hQ_eq]; exact lt_mul_of_one_lt_left hK_pos hp.one_lt
  have hQK_lt : Q * K < Q * Q := Nat.mul_lt_mul_of_pos_left hK_lt_Q (by omega)
  have h1 : p * K * I = Q * I := by rw [← hQ_eq]
  have h3pI : 3 * p * I = 3 * (Q * Q) := by rw [mul_assoc, hpI_eq]
  have hlt_core : Q * (K + 2 * Q) < 3 * p * I := by rw [h3pI, mul_add]; nlinarith
  have hsub_mul : (Q - 3 * p) * (I + K + 2 * Q) + 3 * p * (I + K + 2 * Q) =
      Q * (I + K + 2 * Q) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  rw [h1]
  nlinarith

private lemma stepanov_arith_bound {p m sc : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2 ≤ m)
    (hMS : (p ^ m - 3 * p) * sc ≤ p ^ (2 * m - 1) * (p ^ m + p + 1)) :
    (sc : ℝ) ≤ ((p ^ (2 * m) : ℕ) : ℝ) / (p : ℝ) + 13 * ((p ^ m : ℕ) : ℝ) := by
  set Q := p ^ m
  set q := p ^ (2 * m)
  set K := p ^ (m - 1)
  set I := p ^ (2 * m - 1)
  set M := Q - 3 * p
  have hQ_eq : Q = p * K := by
    show p ^ m = p * p ^ (m - 1)
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hq_eq : q = Q * Q := by
    show p ^ (2 * m) = p ^ m * p ^ m
    rw [← pow_add, show m + m = 2 * m by omega]
  have hI_eq : I = Q * K := by
    show p ^ (2 * m - 1) = p ^ m * p ^ (m - 1)
    rw [← pow_add, show m + (m - 1) = 2 * m - 1 by omega]
  have hpI_eq : p * I = q := by rw [hI_eq, hq_eq, hQ_eq]; ring
  have hQ_ge_5p : 5 * p ≤ Q := by
    have h1 : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
    have h2 : 5 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p hp5
    exact h2.trans h1
  have hM_pos : 0 < M := by omega
  have hMS_real : (M : ℝ) * (sc : ℝ) ≤ (I : ℝ) * ((Q : ℝ) + (p : ℝ) + 1) := by
    exact_mod_cast hMS
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hI_real : (I : ℝ) = ((q : ℕ) : ℝ) / (p : ℝ) := by
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [eq_div_iff hp_ne, mul_comm]
    exact_mod_cast hpI_eq
  have hM_eq_sub : (M : ℝ) = (Q : ℝ) - 3 * (p : ℝ) := by
    have h3pQ : 3 * p ≤ Q := by omega
    simp only [M, Nat.cast_sub h3pQ, Nat.cast_mul, Nat.cast_ofNat]
  have hM_ge : (2 : ℝ) / 5 * (Q : ℝ) ≤ (M : ℝ) := by
    rw [hM_eq_sub]
    have : 5 * (p : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge_5p
    linarith
  have hdiff_bound : (M : ℝ) * (sc : ℝ) ≤
      (M : ℝ) * (((q : ℕ) : ℝ) / (p : ℝ) + 13 * (Q : ℝ)) := by
    rw [← hI_real]
    have hq_real : (I : ℝ) * (p : ℝ) = (Q : ℝ) * (Q : ℝ) := by
      have : I * p = Q * Q := by rw [mul_comm, hpI_eq, hq_eq]
      exact_mod_cast this
    have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hQ_nonneg : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
    have hI_nonneg : (0 : ℝ) ≤ (I : ℝ) := Nat.cast_nonneg I
    have h4p1 : (4 * (p : ℝ) + 1) * (I : ℝ) ≤ 5 * (p : ℝ) * (I : ℝ) := by nlinarith
    have h5pI : 5 * (p : ℝ) * (I : ℝ) = 5 * ((Q : ℝ) * (Q : ℝ)) := by
      calc
        5 * (p : ℝ) * (I : ℝ) = 5 * ((I : ℝ) * (p : ℝ)) := by ring
        _ = 5 * ((Q : ℝ) * (Q : ℝ)) := by rw [hq_real]
    have h13M : 5 * ((Q : ℝ) * (Q : ℝ)) ≤ (M : ℝ) * (13 * (Q : ℝ)) := by
      nlinarith [hM_ge, hQ_nonneg]
    calc
      (M : ℝ) * (sc : ℝ) ≤ (I : ℝ) * ((Q : ℝ) + (p : ℝ) + 1) := hMS_real
      _ = (M : ℝ) * (I : ℝ) + (4 * (p : ℝ) + 1) * (I : ℝ) := by rw [hM_eq_sub]; ring
      _ ≤ (M : ℝ) * (I : ℝ) + 5 * (p : ℝ) * (I : ℝ) := by linarith
      _ = (M : ℝ) * (I : ℝ) + 5 * ((Q : ℝ) * (Q : ℝ)) := by rw [h5pI]
      _ ≤ (M : ℝ) * (I : ℝ) + (M : ℝ) * (13 * (Q : ℝ)) := by linarith
      _ = (M : ℝ) * ((I : ℝ) + 13 * (Q : ℝ)) := by ring
  exact le_of_mul_le_mul_left hdiff_bound hM_real_pos

private noncomputable def stepanovH (p m : ℕ) [Fact p.Prime] (c b : ZMod p) :
    (GaloisField p (2 * m))[X] :=
  let ι : ZMod p →+* GaloisField p (2 * m) := algebraMap (ZMod p) (GaloisField p (2 * m))
  let K := p ^ (m - 1)
  ∑ l ∈ Finset.range m,
    (Polynomial.X ^ (K + p ^ l) + Polynomial.C (ι c) * Polynomial.X ^ (K - p ^ l) +
      Polynomial.C (ι b) * Polynomial.X ^ K)

private noncomputable def stepanovU (p m : ℕ) [Fact p.Prime] (c b : ZMod p) (j : ℕ) :
    (GaloisField p (2 * m))[X] :=
  Polynomial.X ^ ((p - 1 - j) * p ^ (m - 1)) * (stepanovH p m c b) ^ j

private noncomputable def stepanovPolyOfVec (E : Type*) [Field E] (I : ℕ) :
    (Fin I → E) →ₗ[E] E[X] where
  toFun v := ∑ i : Fin I, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
  map_add' v w := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' s v := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private lemma stepanovPolyOfVec_coeff {E : Type*} [Field E] {I : ℕ} (v : Fin I → E) (t : ℕ) :
    (stepanovPolyOfVec E I v).coeff t = if h : t < I then v ⟨t, h⟩ else 0 := by
  simp only [stepanovPolyOfVec, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  by_cases ht : t < I
  · rw [dif_pos ht, Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro i _ hi
      have : t ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [dif_neg ht, Finset.sum_eq_zero]
    intro i _
    have : t ≠ (i : ℕ) := by omega
    simp [this]

private lemma stepanovPolyOfVec_inj {E : Type*} [Field E] {I : ℕ} :
    Function.Injective (stepanovPolyOfVec E I) := by
  intro v w hvw
  ext i
  have := congrArg (fun f : E[X] ↦ f.coeff i) hvw
  simpa [stepanovPolyOfVec_coeff, i.2] using this

private lemma stepanovPolyOfVec_natDegree_lt {E : Type*} [Field E] {I : ℕ}
    (hI : 0 < I) (v : Fin I → E) :
    (stepanovPolyOfVec E I v).natDegree < I := by
  have hle : (stepanovPolyOfVec E I v).natDegree ≤ I - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro t ht
    rw [stepanovPolyOfVec_coeff, dif_neg (by omega)]
  omega

private lemma stepanovH_monic_deg {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) (c b : ZMod p) :
    (stepanovH p m c b).Monic ∧ (stepanovH p m c b).natDegree = 2 * p ^ (m - 1) := by
  have hp : p.Prime := Fact.out
  let E := GaloisField p (2 * m)
  let ι : ZMod p →+* E := algebraMap (ZMod p) E
  set K := p ^ (m - 1)
  have hK_pos : 0 < K := pow_pos hp.pos (m - 1)
  have hsplit : stepanovH p m c b = Polynomial.X ^ (2 * K) +
      ((Polynomial.C (ι c) * Polynomial.X ^ 0 + Polynomial.C (ι b) * Polynomial.X ^ K) +
        ∑ l ∈ Finset.range (m - 1),
          (Polynomial.X ^ (K + p ^ l) + Polynomial.C (ι c) * Polynomial.X ^ (K - p ^ l) +
            Polynomial.C (ι b) * Polynomial.X ^ K)) := by
    simp only [stepanovH]
    rw [show Finset.range m = Finset.range ((m - 1) + 1) from by congr 1; omega,
      Finset.sum_range_succ, show K + p ^ (m - 1) = 2 * K by omega,
      show K - p ^ (m - 1) = 0 by omega]
    ring
  have hlt : ((Polynomial.C (ι c) * Polynomial.X ^ 0 + Polynomial.C (ι b) * Polynomial.X ^ K) +
      ∑ l ∈ Finset.range (m - 1),
        (Polynomial.X ^ (K + p ^ l) + Polynomial.C (ι c) * Polynomial.X ^ (K - p ^ l) +
          Polynomial.C (ι b) * Polynomial.X ^ K)).degree <
      (Polynomial.X ^ (2 * K) : E[X]).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro d hd
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.finsetSum_coeff,
      if_neg (by omega), if_neg (by omega), add_zero, zero_add]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlm : l < m - 1 := Finset.mem_range.mp hl
    have hpl_lt : p ^ l < K := Nat.pow_lt_pow_right hp.one_lt hlm
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  rw [hsplit]
  refine ⟨(Polynomial.monic_X_pow (2 * K)).add_of_left hlt, ?_⟩
  have hd := Polynomial.degree_add_eq_left_of_degree_lt hlt
  rw [Polynomial.degree_X_pow] at hd
  exact Polynomial.natDegree_eq_of_degree_eq_some hd

private lemma stepanovU_monic_deg {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) (c b : ZMod p)
    {j : ℕ} (hj : j < p) :
    (stepanovU p m c b j).Monic ∧ (stepanovU p m c b j).natDegree = (p - 1 + j) * p ^ (m - 1) := by
  have hH := stepanovH_monic_deg hm c b
  have hm1 : (Polynomial.X ^ ((p - 1 - j) * p ^ (m - 1)) : (GaloisField p (2 * m))[X]).Monic :=
    Polynomial.monic_X_pow _
  have hm2 : ((stepanovH p m c b) ^ j).Monic := hH.1.pow j
  refine ⟨hm1.mul hm2, ?_⟩
  rw [stepanovU, hm1.natDegree_mul hm2, Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, hH.2]
  have hle : j ≤ p - 1 := by omega
  zify [hle]
  ring

private lemma stepanovU_eval_S {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) (c b : ZMod p)
    {x : GaloisField p (2 * m)} (hx0 : x ≠ 0)
    (htr0 : Algebra.trace (ZMod p) (GaloisField p (2 * m))
      (x + algebraMap (ZMod p) (GaloisField p (2 * m)) c * x⁻¹ +
        algebraMap (ZMod p) (GaloisField p (2 * m)) b) = 0)
    {j : ℕ} (hj : j < p) :
    ((stepanovU p m c b j).eval x) ^ (p ^ m) =
      x ^ ((p - 1) * (p ^ (2 * m - 1) - p ^ (m - 1))) * (-1 : GaloisField p (2 * m)) ^ j *
        (stepanovU p m c b j).eval x := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let E := GaloisField p (2 * m)
  let ι : ZMod p →+* E := algebraMap (ZMod p) E
  have hfinrank : Module.finrank (ZMod p) E = 2 * m := GaloisField.finrank p (by omega)
  let Q := p ^ m
  let K := p ^ (m - 1)
  let I := p ^ (2 * m - 1)
  have hI_eq : I = Q * K := by
    show p ^ (2 * m - 1) = p ^ m * p ^ (m - 1)
    rw [← pow_add, show m + (m - 1) = 2 * m - 1 by omega]
  let T1 : E := ∑ l ∈ Finset.range m, (x ^ (p ^ l) + ι c * (x⁻¹) ^ (p ^ l) + ι b)
  have hfix_z : ∀ (l : ℕ) (a : ZMod p), (ι a) ^ (p ^ l) = ι a := by
    intro l a
    rw [← map_pow]
    congr 1
    clear * - hp
    induction l with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  have hT1_Q : T1 ^ Q = -T1 := by
    have hfull : ∑ l ∈ Finset.range (2 * m), (x + ι c * x⁻¹ + ι b) ^ (p ^ l) = 0 := by
      have h1 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E (x + ι c * x⁻¹ + ι b)
      rw [htr0, map_zero, hfinrank, Nat.card_zmod] at h1
      exact h1.symm
    have hterm_l : ∀ l : ℕ, (x + ι c * x⁻¹ + ι b) ^ (p ^ l) =
        x ^ (p ^ l) + ι c * (x⁻¹) ^ (p ^ l) + ι b := fun l ↦ by
      rw [add_pow_char_pow, add_pow_char_pow, mul_pow, hfix_z l c, hfix_z l b]
    have hsplit_sum : ∑ l ∈ Finset.range (2 * m), (x + ι c * x⁻¹ + ι b) ^ (p ^ l) =
        T1 + T1 ^ Q := by
      rw [show Finset.range (2 * m) = Finset.range (m + m) from by congr 1; omega,
        Finset.sum_range_add]
      congr 1
      · exact Finset.sum_congr rfl fun l _ ↦ hterm_l l
      · simp only [T1]
        rw [finset_sum_pow_char_pow]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hterm_l (m + l), add_pow_char_pow, add_pow_char_pow, mul_pow,
          hfix_z m c, hfix_z m b, ← pow_mul, ← pow_mul, ← pow_add, add_comm m l]
    rw [hsplit_sum] at hfull
    exact eq_neg_of_add_eq_zero_right hfull
  have hH_eval : (stepanovH p m c b).eval x = x ^ K * T1 := by
    simp only [stepanovH, T1, Polynomial.eval_finsetSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l < m := Finset.mem_range.mp hl
    have hpl_le : p ^ l ≤ K := Nat.pow_le_pow_right hp.pos (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hneg_pow : x ^ (K - p ^ l) = x ^ K * (x⁻¹) ^ (p ^ l) := by
      rw [inv_pow]
      have hxpl : x ^ (p ^ l) ≠ 0 := pow_ne_zero _ hx0
      apply mul_right_cancel₀ hxpl
      rw [← pow_add, Nat.sub_add_cancel hpl_le, mul_assoc, inv_mul_cancel₀ hxpl, mul_one]
    rw [pow_add, hneg_pow]
    ring
  have hU_eval : (stepanovU p m c b j).eval x = x ^ ((p - 1) * K) * T1 ^ j := by
    simp only [stepanovU, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      hH_eval, mul_pow]
    rw [← pow_mul x K j, ← mul_assoc, ← pow_add]
    congr 2
    have hle : j ≤ p - 1 := by omega
    show (p - 1 - j) * K + K * j = (p - 1) * K
    zify [hle]
    ring
  rw [hU_eval, mul_pow, ← pow_mul x ((p - 1) * K) Q, ← pow_mul T1 j Q, mul_comm j Q,
    pow_mul T1 Q j, hT1_Q, neg_eq_neg_one_mul, mul_pow]
  have hexp : (p - 1) * K * Q = (p - 1) * (I - K) + (p - 1) * K := by
    have hKI : K ≤ I := Nat.pow_le_pow_right hp.pos (by omega)
    rw [mul_assoc, mul_comm K Q, ← hI_eq, ← Nat.mul_add, Nat.sub_add_cancel hKI]
  rw [hexp, pow_add]
  ring

private lemma stepanov_aux_exists {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hm : 2 ≤ m)
    (c b : ZMod p) :
    let E := GaloisField p (2 * m)
    let K := p ^ (m - 1)
    let I := p ^ (2 * m - 1)
    let M := p ^ m - 3 * p
    ∃ a : Fin p × Fin K → Fin I → E, a ≠ 0 ∧
      ∀ r : Fin M,
        (∑ j : Fin p, ∑ k : Fin K,
          Polynomial.C ((-1 : E) ^ (j : ℕ)) *
            Polynomial.hasseDeriv (r : ℕ) (stepanovPolyOfVec E I (a (j, k))) *
            stepanovU p m c b j * Polynomial.X ^ (k : ℕ)) = 0 := by
  have hp : p.Prime := Fact.out
  let E := GaloisField p (2 * m)
  let Q := p ^ m
  let K := p ^ (m - 1)
  let I := p ^ (2 * m - 1)
  let M := Q - 3 * p
  let N_eq := I + K + 2 * Q
  have hQ_eq : Q = p * K := by
    show p ^ m = p * p ^ (m - 1)
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hI_pos : 0 < I := pow_pos hp.pos (2 * m - 1)
  let Pr : (Fin p × Fin K → Fin I → E) → Fin M → E[X] := fun a r ↦
    ∑ j : Fin p, ∑ k : Fin K,
      Polynomial.C ((-1 : E) ^ (j : ℕ)) *
        Polynomial.hasseDeriv (r : ℕ) (stepanovPolyOfVec E I (a (j, k))) *
        stepanovU p m c b j * Polynomial.X ^ (k : ℕ)
  let Ψ : (Fin p × Fin K → Fin I → E) →ₗ[E] (Fin M → Fin N_eq → E) :=
    { toFun := fun a r t ↦ (Pr a r).coeff (t : ℕ)
      map_add' := fun a₁ a₂ ↦ by
        ext r t
        simp only [Pr, Pi.add_apply, map_add, mul_add, add_mul, Finset.sum_add_distrib,
          Polynomial.coeff_add]
      map_smul' := fun s a ↦ by
        ext r t
        simp only [Pr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul,
          Polynomial.smul_eq_C_mul]
        rw [← Polynomial.coeff_C_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hhd : Polynomial.hasseDeriv (r : ℕ) (Polynomial.C s * stepanovPolyOfVec E I (a (j, k))) =
            Polynomial.C s * Polynomial.hasseDeriv (r : ℕ) (stepanovPolyOfVec E I (a (j, k))) := by
          rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul]
        rw [hhd]
        ring }
  have hfin_lt : Module.finrank E (Fin M → Fin N_eq → E) <
      Module.finrank E (Fin p × Fin K → Fin I → E) := by
    simp only [Module.finrank_pi_fintype (R := E), Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_prod, smul_eq_mul, mul_one]
    exact stepanov_finrank_ineq hp hp5 hm
  have hker_ne : LinearMap.ker Ψ ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    omega
  obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at ha_ker
  refine ⟨a, ha_ne, fun r ↦ ?_⟩
  ext t
  rw [Polynomial.coeff_zero]
  by_cases ht : t < N_eq
  · exact congrFun (congrFun ha_ker r) ⟨t, ht⟩
  · simp only [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hd1 : (Polynomial.C ((-1 : E) ^ (j : ℕ)) *
        Polynomial.hasseDeriv (r : ℕ) (stepanovPolyOfVec E I (a (j, k)))).natDegree ≤ I := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_hasseDeriv_le _ _).trans ?_
      exact (Nat.sub_le _ _).trans (le_of_lt (stepanovPolyOfVec_natDegree_lt hI_pos _))
    have hd2 : (stepanovU p m c b j).natDegree ≤ 2 * Q - 2 * K := by
      rw [(stepanovU_monic_deg hm c b j.2).2]
      show (p - 1 + (j : ℕ)) * K ≤ 2 * Q - 2 * K
      have h1 : (p - 1 + (j : ℕ)) * K ≤ (2 * p - 2) * K :=
        Nat.mul_le_mul_right K (by omega)
      have h2 : (2 * p - 2) * K = 2 * Q - 2 * K := by
        rw [hQ_eq]
        zify [show 2 ≤ 2 * p by omega, show 2 * K ≤ 2 * (p * K) by nlinarith [hp.two_le]]
        ring
      omega
    calc
      (Polynomial.C ((-1 : E) ^ (j : ℕ)) *
          Polynomial.hasseDeriv (r : ℕ) (stepanovPolyOfVec E I (a (j, k))) *
          stepanovU p m c b j * Polynomial.X ^ (k : ℕ)).natDegree
        ≤ (Polynomial.C ((-1 : E) ^ (j : ℕ)) *
            Polynomial.hasseDeriv (r : ℕ) (stepanovPolyOfVec E I (a (j, k))) *
            stepanovU p m c b j).natDegree +
            (Polynomial.X ^ (k : ℕ) : E[X]).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (Polynomial.C ((-1 : E) ^ (j : ℕ)) *
            Polynomial.hasseDeriv (r : ℕ) (stepanovPolyOfVec E I (a (j, k)))).natDegree +
            (stepanovU p m c b j).natDegree + (k : ℕ) := by
          rw [Polynomial.natDegree_X_pow]
          exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ < t := by have hk_lt := k.2; omega

private lemma stepanov_phi_ne_zero_and_deg {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) (c b : ZMod p)
    {a : Fin p × Fin (p ^ (m - 1)) → Fin (p ^ (2 * m - 1)) → GaloisField p (2 * m)}
    (ha_ne : a ≠ 0) :
    let E := GaloisField p (2 * m)
    let Q := p ^ m
    let K := p ^ (m - 1)
    let I := p ^ (2 * m - 1)
    let Φ : E[X] := ∑ jk : Fin p × Fin K,
      stepanovPolyOfVec E I (a jk) * (stepanovU p m c b jk.1 * Polynomial.X ^ ((jk.2 : ℕ) * Q)) ^ Q
    Φ ≠ 0 ∧ Φ.natDegree ≤ I * (Q + p + 1) := by
  have hp : p.Prime := Fact.out
  let E := GaloisField p (2 * m)
  let Q := p ^ m
  let K := p ^ (m - 1)
  let I := p ^ (2 * m - 1)
  have hQ_eq : Q = p * K := by
    show p ^ m = p * p ^ (m - 1)
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hI_eq : I = Q * K := by
    show p ^ (2 * m - 1) = p ^ m * p ^ (m - 1)
    rw [← pow_add, show m + (m - 1) = 2 * m - 1 by omega]
  have hI_pos : 0 < I := pow_pos hp.pos (2 * m - 1)
  let term : Fin p × Fin K → E[X] := fun jk ↦
    stepanovPolyOfVec E I (a jk) * (stepanovU p m c b jk.1 * Polynomial.X ^ ((jk.2 : ℕ) * Q)) ^ Q
  let Φ : E[X] := ∑ jk : Fin p × Fin K, term jk
  have hterm_deg : ∀ jk : Fin p × Fin K, a jk ≠ 0 →
      (p - 1 + (jk.1 : ℕ) + p * (jk.2 : ℕ)) * I ≤ (term jk).natDegree ∧
      (term jk).natDegree < (p - 1 + (jk.1 : ℕ) + p * (jk.2 : ℕ) + 1) * I := by
    intro jk hjk
    have hpv_ne : stepanovPolyOfVec E I (a jk) ≠ 0 :=
      fun h0 ↦ hjk (stepanovPolyOfVec_inj (by simpa using h0))
    have hU_m := stepanovU_monic_deg hm c b jk.1.2
    have hB_mon : (stepanovU p m c b jk.1 * Polynomial.X ^ ((jk.2 : ℕ) * Q)).Monic :=
      hU_m.1.mul (Polynomial.monic_X_pow _)
    have hBQ_mon : ((stepanovU p m c b jk.1 * Polynomial.X ^ ((jk.2 : ℕ) * Q)) ^ Q).Monic :=
      hB_mon.pow Q
    have hBQ_deg : ((stepanovU p m c b jk.1 * Polynomial.X ^ ((jk.2 : ℕ) * Q)) ^ Q).natDegree =
        (p - 1 + (jk.1 : ℕ) + p * (jk.2 : ℕ)) * I := by
      rw [Polynomial.natDegree_pow, hU_m.1.natDegree_mul (Polynomial.monic_X_pow _),
        hU_m.2, Polynomial.natDegree_X_pow, hI_eq, hQ_eq]
      ring
    have hdeg_eq : (term jk).natDegree =
        (stepanovPolyOfVec E I (a jk)).natDegree + (p - 1 + (jk.1 : ℕ) + p * (jk.2 : ℕ)) * I := by
      simp only [term]
      rw [Polynomial.natDegree_mul hpv_ne hBQ_mon.ne_zero, hBQ_deg]
    have hlt : (stepanovPolyOfVec E I (a jk)).natDegree < I :=
      stepanovPolyOfVec_natDegree_lt hI_pos (a jk)
    have hadd1 : (p - 1 + (jk.1 : ℕ) + p * (jk.2 : ℕ) + 1) * I =
        (p - 1 + (jk.1 : ℕ) + p * (jk.2 : ℕ)) * I + I := by ring
    rw [hdeg_eq, hadd1]
    omega
  change Φ ≠ 0 ∧ Φ.natDegree ≤ I * (Q + p + 1)
  constructor
  · let NZ := Finset.univ.filter (fun jk : Fin p × Fin K ↦ a jk ≠ 0)
    have hNZ_ne : NZ.Nonempty := by
      rcases Function.ne_iff.mp ha_ne with ⟨jk, hjk⟩
      exact ⟨jk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩⟩
    obtain ⟨jk0, hjk0_mem, hjk0_max⟩ :=
      Finset.exists_max_image NZ (fun jk ↦ p * (jk.2 : ℕ) + (jk.1 : ℕ)) hNZ_ne
    have hjk0_ne : a jk0 ≠ 0 := (Finset.mem_filter.mp hjk0_mem).2
    have hdeg0 := hterm_deg jk0 hjk0_ne
    set D0 := (term jk0).natDegree
    have hlead0 : (term jk0).coeff D0 ≠ 0 := by
      have hterm0_ne : term jk0 ≠ 0 := by
        intro h0
        have hpv_ne : stepanovPolyOfVec E I (a jk0) ≠ 0 :=
          fun hv ↦ hjk0_ne (stepanovPolyOfVec_inj (by simpa using hv))
        have hBQ_mon : ((stepanovU p m c b jk0.1 * Polynomial.X ^ ((jk0.2 : ℕ) * Q)) ^ Q).Monic :=
          ((stepanovU_monic_deg hm c b jk0.1.2).1.mul (Polynomial.monic_X_pow _)).pow Q
        exact mul_ne_zero hpv_ne hBQ_mon.ne_zero h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hterm0_ne
    intro hΦ0
    have hc0 : Φ.coeff D0 = 0 := by rw [hΦ0, Polynomial.coeff_zero]
    rw [show Φ.coeff D0 = (term jk0).coeff D0 + ∑ jk ∈ Finset.univ.erase jk0, (term jk).coeff D0 from by
      simp only [Φ, Polynomial.finsetSum_coeff]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jk0)]] at hc0
    have hrest : ∑ jk ∈ Finset.univ.erase jk0, (term jk).coeff D0 = 0 := by
      refine Finset.sum_eq_zero fun jk hjk ↦ ?_
      have hne_jk : jk ≠ jk0 := Finset.ne_of_mem_erase hjk
      by_cases h0 : a jk = 0
      · simp [term, h0]
      · have hdeg := hterm_deg jk h0
        have hle_idx : p * (jk.2 : ℕ) + (jk.1 : ℕ) ≤ p * (jk0.2 : ℕ) + (jk0.1 : ℕ) :=
          hjk0_max jk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        have hne_idx : p * (jk.2 : ℕ) + (jk.1 : ℕ) ≠ p * (jk0.2 : ℕ) + (jk0.1 : ℕ) := by
          intro heq
          have hj_eq : (jk.1 : ℕ) = (jk0.1 : ℕ) := by
            have := congrArg (· % p) heq
            simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt jk.1.2, Nat.mod_eq_of_lt jk0.1.2] at this
            exact this
          have hk_eq : (jk.2 : ℕ) = (jk0.2 : ℕ) := by
            have : p * (jk.2 : ℕ) = p * (jk0.2 : ℕ) := by omega
            exact Nat.eq_of_mul_eq_mul_left hp.pos this
          exact hne_jk (Prod.ext (Fin.ext hj_eq) (Fin.ext hk_eq))
        have hlt_deg : (term jk).natDegree < D0 := by
          have h1 : (p - 1 + (jk.1 : ℕ) + p * (jk.2 : ℕ) + 1) * I ≤
              (p - 1 + (jk0.1 : ℕ) + p * (jk0.2 : ℕ)) * I :=
            Nat.mul_le_mul_right I (by omega)
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt_deg
    rw [hrest, add_zero] at hc0
    exact hlead0 hc0
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun jk _ ↦ ?_
    by_cases h0 : a jk = 0
    · simp [term, h0]
    · have hlt := (hterm_deg jk h0).2
      have hidx : p - 1 + (jk.1 : ℕ) + p * (jk.2 : ℕ) + 1 ≤ Q + p + 1 := by
        have h1 : (jk.1 : ℕ) ≤ p - 1 := Nat.le_sub_one_of_lt jk.1.2
        have h2 : (jk.2 : ℕ) ≤ K - 1 := Nat.le_sub_one_of_lt jk.2.2
        have h3 : p * (jk.2 : ℕ) ≤ Q - p := by
          have : p * (K - 1) = Q - p := by rw [hQ_eq, Nat.mul_sub_left_distrib, mul_one]
          exact (Nat.mul_le_mul_left p h2).trans_eq this
        have hpQ : p ≤ Q := by rw [hQ_eq]; exact Nat.le_mul_of_pos_right p (pow_pos hp.pos (m - 1))
        omega
      have hmul : (p - 1 + (jk.1 : ℕ) + p * (jk.2 : ℕ) + 1) * I ≤ (Q + p + 1) * I :=
        Nat.mul_le_mul_right I hidx
      rw [mul_comm I]
      omega

private lemma stepanov_set_card_le {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hm : 2 ≤ m)
    (c b : ZMod p) :
    let E := GaloisField p (2 * m)
    let : Fintype E := Fintype.ofFinite _
    let S := Finset.univ.filter (fun x : E ↦
      x ≠ 0 ∧ Algebra.trace (ZMod p) E (x + algebraMap (ZMod p) E c * x⁻¹ +
        algebraMap (ZMod p) E b) = 0)
    (S.card : ℝ) ≤ ((p ^ (2 * m) : ℕ) : ℝ) / (p : ℝ) + 13 * ((p ^ m : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  let E := GaloisField p (2 * m)
  let : Fintype E := Fintype.ofFinite _
  let ι : ZMod p →+* E := algebraMap (ZMod p) E
  have hcardE : Fintype.card E = p ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p (2 * m) (by omega)
  let S : Finset E := Finset.univ.filter (fun x : E ↦
    x ≠ 0 ∧ Algebra.trace (ZMod p) E (x + ι c * x⁻¹ + ι b) = 0)
  set Q := p ^ m
  set q := p ^ (2 * m)
  set K := p ^ (m - 1)
  set I := p ^ (2 * m - 1)
  set M := Q - 3 * p
  have hq_eq : q = Q * Q := by
    show p ^ (2 * m) = p ^ m * p ^ m
    rw [← pow_add, show m + m = 2 * m by omega]
  have hM_le_Q : M ≤ Q := Nat.sub_le Q (3 * p)
  obtain ⟨a, ha_ne, hPr_zero⟩ := stepanov_aux_exists hp5 hm c b
  let term : Fin p × Fin K → E[X] := fun jk ↦
    stepanovPolyOfVec E I (a jk) * (stepanovU p m c b jk.1 * Polynomial.X ^ ((jk.2 : ℕ) * Q)) ^ Q
  let Φ : E[X] := ∑ jk : Fin p × Fin K, term jk
  obtain ⟨hΦ_ne, hΦ_deg⟩ := stepanov_phi_ne_zero_and_deg hm c b ha_ne
  have hmult : ∀ x ∈ S, M ≤ Φ.rootMultiplicity x := by
    intro x hx
    have hx_mem := (Finset.mem_filter.mp hx).2
    have htaylor_zero : ∀ r < M, (Polynomial.taylor x Φ).coeff r = 0 := by
      intro r hr
      have hrQ : r < Q := lt_of_lt_of_le hr hM_le_Q
      have hx_q : x ^ q = x := by rw [← hcardE]; exact FiniteField.pow_card x
      simp only [Φ, map_sum, Polynomial.finsetSum_coeff, Fintype.sum_prod_type]
      have hterm_r : ∀ (j : Fin p) (k : Fin K),
          (Polynomial.taylor x (term (j, k))).coeff r =
            x ^ ((p - 1) * (I - K)) *
              (Polynomial.C ((-1 : E) ^ (j : ℕ)) *
                Polynomial.hasseDeriv r (stepanovPolyOfVec E I (a (j, k))) *
                stepanovU p m c b j * Polynomial.X ^ (k : ℕ)).eval x := by
        intro j k
        simp only [term]
        rw [coeff_taylor_mul_pow_char_pow _ _ x m hrQ, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, mul_pow, stepanovU_eval_S hm c b hx_mem.1 hx_mem.2 j.2,
          ← pow_mul, mul_assoc (k : ℕ) Q Q, ← hq_eq, pow_mul' x (k : ℕ) q, hx_q]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      simp_rw [hterm_r, ← Finset.mul_sum]
      have hPr0 := congrArg (Polynomial.eval x) (hPr_zero ⟨r, hr⟩)
      simp only [Polynomial.eval_zero, Polynomial.eval_finsetSum] at hPr0
      rw [hPr0, mul_zero]
    have hX_dvd : Polynomial.X ^ M ∣ Polynomial.taylor x Φ :=
      Polynomial.X_pow_dvd_iff.mpr htaylor_zero
    have hsub_dvd : (Polynomial.X - Polynomial.C x) ^ M ∣ Φ := by
      rcases hX_dvd with ⟨R, hR⟩
      have h1 := congrArg (Polynomial.taylor (-x)) hR
      rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero,
        Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X, map_neg,
        ← sub_eq_add_neg] at h1
      exact ⟨Polynomial.taylor (-x) R, h1⟩
    exact (Polynomial.le_rootMultiplicity_iff hΦ_ne).mpr hsub_dvd
  have hMS_le : M * S.card ≤ I * (Q + p + 1) := by
    calc
      M * S.card = ∑ _x ∈ S, M := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, Φ.rootMultiplicity x := Finset.sum_le_sum hmult
      _ ≤ Φ.natDegree := sum_rootMultiplicity_le_natDegree S Φ
      _ ≤ I * (Q + p + 1) := hΦ_deg
  exact stepanov_arith_bound hp hp5 hm hMS_le

private lemma K_ext_even_bound {p m : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hm : 2 ≤ m)
    (hndvd : ¬ p ∣ m) (c : ZMod p) :
    ‖K_ext p (2 * m) c‖ ≤ 28 * (p : ℝ) * ((p ^ m : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let E := GaloisField p (2 * m)
  let : Fintype E := Fintype.ofFinite _
  let ι : ZMod p →+* E := algebraMap (ZMod p) E
  have hfinrank : Module.finrank (ZMod p) E = 2 * m := GaloisField.finrank p (by omega)
  have hcardE : Fintype.card E = p ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p (2 * m) (by omega)
  have h2m_ne : ((2 * m : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 * m := (ZMod.natCast_eq_zero_iff (2 * m) p).mp h0
    rcases hp.dvd_mul.mp hd with h2 | hm'
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · exact hndvd hm'
  have htr_const : ∀ b : ZMod p, Algebra.trace (ZMod p) E (ι b) = ((2 * m : ℕ) : ZMod p) * b := by
    intro b
    apply ι.injective
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hfinrank, Nat.card_zmod]
    have hfix : ∀ i : ℕ, (ι b) ^ (p ^ i) = ι b := by
      intro i
      rw [← map_pow]
      congr 1
      clear * - hp
      induction i with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    simp_rw [hfix]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, map_natCast]
  let S : ZMod p → Finset E := fun b ↦
    Finset.univ.filter (fun x : E ↦
      x ≠ 0 ∧ Algebra.trace (ZMod p) E (x + ι c * x⁻¹ + ι b) = 0)
  let bOf : E → ZMod p := fun x ↦
    -(((2 * m : ℕ) : ZMod p)⁻¹ * Algebra.trace (ZMod p) E (x + ι c * x⁻¹))
  have hbOf_iff : ∀ (x : E) (b : ZMod p),
      Algebra.trace (ZMod p) E (x + ι c * x⁻¹ + ι b) = 0 ↔ b = bOf x := by
    intro x b
    rw [map_add, htr_const b]
    constructor
    · intro h
      have h1 : ((2 * m : ℕ) : ZMod p) * b = -Algebra.trace (ZMod p) E (x + ι c * x⁻¹) :=
        eq_neg_of_add_eq_zero_right h
      have h2 := congrArg (((2 * m : ℕ) : ZMod p)⁻¹ * ·) h1
      rw [← mul_assoc, inv_mul_cancel₀ h2m_ne, one_mul, mul_neg] at h2
      exact h2
    · intro h
      rw [h]
      simp only [bOf, mul_neg, ← mul_assoc, mul_inv_cancel₀ h2m_ne, one_mul, add_neg_cancel]
  -- Partition K_ext by b = bOf x
  have hK_eq : K_ext p (2 * m) c =
      ∑ b : ZMod p, ZMod.stdAddChar (-((2 * m : ℕ) : ZMod p) * b) * (S b).card := by
    change (∑ x : E, if x ≠ 0 then
      ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + ι c * x⁻¹)) else 0) = _
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := bOf) (t := (Finset.univ : Finset (ZMod p)))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfib : (Finset.univ.filter (fun x : E ↦ x ≠ 0)).filter (fun x ↦ bOf x = b) = S b := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hbOf_iff, eq_comm]
    rw [hfib]
    have hconst : ∀ x ∈ S b,
        ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + ι c * x⁻¹)) =
          ZMod.stdAddChar (-((2 * m : ℕ) : ZMod p) * b) := by
      intro x hx
      have h0 : Algebra.trace (ZMod p) E (x + ι c * x⁻¹ + ι b) = 0 :=
        (Finset.mem_filter.mp hx).2.2
      rw [map_add, htr_const b] at h0
      have htr_val : Algebra.trace (ZMod p) E (x + ι c * x⁻¹) = -((2 * m : ℕ) : ZMod p) * b := by
        rw [neg_mul]
        exact eq_neg_of_add_eq_zero_left h0
      rw [htr_val]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Sum of S(b).card over b : ZMod p equals q - 1
  have hsum_S : ∑ b : ZMod p, ((S b).card : ℝ) = ((p ^ (2 * m) : ℕ) : ℝ) - 1 := by
    have hnat : ∑ b : ZMod p, (S b).card = (Finset.univ.filter (fun x : E ↦ x ≠ 0)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := bOf) (t := (Finset.univ : Finset (ZMod p)))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hbOf_iff, eq_comm]
    have hnz_card : (Finset.univ.filter (fun x : E ↦ x ≠ 0)).card = p ^ (2 * m) - 1 := by
      have h1 : Finset.univ.filter (fun x : E ↦ x ≠ 0) = Finset.univ.erase (0 : E) := by
        ext x; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardE]
    have hq1 : 1 ≤ p ^ (2 * m) := Nat.one_le_pow _ _ hp.pos
    have : ∑ b : ZMod p, (S b).card = p ^ (2 * m) - 1 := hnat.trans hnz_card
    calc
      ∑ b : ZMod p, ((S b).card : ℝ) = ((∑ b : ZMod p, (S b).card : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
      _ = ((p ^ (2 * m) - 1 : ℕ) : ℝ) := by rw [this]
      _ = ((p ^ (2 * m) : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub hq1, Nat.cast_one]
  -- Subtract C_avg = (q - 1) / p using orthogonality of stdAddChar (-2m * b)
  let avg : ℝ := (((p ^ (2 * m) : ℕ) : ℝ) - 1) / (p : ℝ)
  have hshift_K : K_ext p (2 * m) c =
      ∑ b : ZMod p, ZMod.stdAddChar (-((2 * m : ℕ) : ZMod p) * b) * (((S b).card : ℝ) - avg : ℂ) := by
    rw [hK_eq]
    have hzero : ∑ b : ZMod p, ZMod.stdAddChar (-((2 * m : ℕ) : ZMod p) * b) * (avg : ℂ) = 0 := by
      rw [← Finset.sum_mul, sum_stdAddChar_mul_eq_zero (neg_ne_zero.mpr h2m_ne), zero_mul]
    calc
      ∑ b : ZMod p, ZMod.stdAddChar (-((2 * m : ℕ) : ZMod p) * b) * ((S b).card : ℂ)
        = (∑ b : ZMod p, ZMod.stdAddChar (-((2 * m : ℕ) : ZMod p) * b) * ((S b).card : ℂ)) -
            ∑ b : ZMod p, ZMod.stdAddChar (-((2 * m : ℕ) : ZMod p) * b) * (avg : ℂ) := by
            rw [hzero, sub_zero]
      _ = _ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← mul_sub]; push_cast; rfl
  -- Bound each deviation δ_b = S(b).card - avg ≤ 14 * Q, and ∑ δ_b = 0 ⇒ ∑ |δ_b| ≤ 28 * p * Q
  have hδ_le : ∀ b : ZMod p, ((S b).card : ℝ) - avg ≤ 14 * ((p ^ m : ℕ) : ℝ) := by
    intro b
    have hstep := stepanov_set_card_le hp5 hm c b
    have h1_le_Q : (1 : ℝ) / (p : ℝ) ≤ ((p ^ m : ℕ) : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
      have hQ1 : (1 : ℝ) ≤ ((p ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow m p hp.pos
      calc
        (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
        _ ≤ ((p ^ m : ℕ) : ℝ) := hQ1
    have havg_eq : avg = ((p ^ (2 * m) : ℕ) : ℝ) / (p : ℝ) - 1 / (p : ℝ) := by
      simp only [avg, sub_div]
    linarith
  have hsum_δ : ∑ b : ZMod p, (((S b).card : ℝ) - avg) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_S, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simp only [avg]
    field_simp [hp_ne]
    ring
  rw [hshift_K]
  calc
    ‖∑ b : ZMod p, ZMod.stdAddChar (-((2 * m : ℕ) : ZMod p) * b) *
        (((S b).card : ℝ) - avg : ℂ)‖
      ≤ ∑ b : ZMod p, ‖ZMod.stdAddChar (-((2 * m : ℕ) : ZMod p) * b) *
          (((S b).card : ℝ) - avg : ℂ)‖ := norm_sum_le _ _
    _ = ∑ b : ZMod p, |((S b).card : ℝ) - avg| := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [norm_mul, norm_stdAddChar, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
    _ ≤ ∑ b : ZMod p, (2 * (14 * ((p ^ m : ℕ) : ℝ)) - (((S b).card : ℝ) - avg)) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have hle := hδ_le b
        have hB : 0 ≤ 14 * ((p ^ m : ℕ) : ℝ) := by positivity
        rcases le_or_gt 0 (((S b).card : ℝ) - avg) with hpos | hneg
        · rw [abs_of_nonneg hpos]; linarith
        · rw [abs_of_neg hneg]; linarith
    _ = 28 * (p : ℝ) * ((p ^ m : ℕ) : ℝ) := by
        rw [Finset.sum_sub_distrib, hsum_δ, sub_zero, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul]
        ring

private lemma weil_kloosterman_prime {p : ℕ} [Fact p.Prime] [NeZero p] {c : ZMod p} (hc : c ≠ 0) :
    ‖kloosterman p 1 c‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hp : p.Prime := Fact.out
  by_cases hp5 : p < 5
  · -- p = 2 or p = 3: trivial unit-count bound p - 1 ≤ 2 √p
    have hle := norm_kloosterman_le_card_units p 1 c
    have hcard : (Finset.univ.filter (fun u : ZMod p ↦ IsUnit u)).card = p - 1 := by
      have h1 : Finset.univ.filter (fun u : ZMod p ↦ IsUnit u) = Finset.univ.erase (0 : ZMod p) := by
        ext u; simp [isUnit_iff_ne_zero]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hcard] at hle
    refine hle.trans ?_
    have hsq : (((p - 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      norm_cast
      have hp2 := hp.two_le
      interval_cases p <;> norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  · push Not at hp5
    obtain ⟨α, β, hsum_ab, hprod_ab, hKr⟩ := K_ext_eq_neg_pow_sum p hc
    have hbound_root : ∀ z w : ℂ, z * w = (p : ℂ) →
        (∀ t : ℕ, ‖z ^ (2 * (p * t + 2)) + w ^ (2 * (p * t + 2))‖ ≤
          28 * (p : ℝ) * ((p ^ (p * t + 2) : ℕ) : ℝ)) →
        ‖z‖ ≤ Real.sqrt (p : ℝ) := by
      intro z w hzw hpow
      by_contra hgt
      push Not at hgt
      have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
      have hz_pos : 0 < ‖z‖ := hsqrt_pos.trans hgt
      have hzw_norm : ‖z‖ * ‖w‖ = (p : ℝ) := by
        have := congrArg norm hzw
        simpa [norm_mul, Complex.norm_natCast] using this
      have hw_lt_z : ‖w‖ < ‖z‖ := by
        have hz2 : (p : ℝ) < ‖z‖ ^ 2 := by
          rw [← Real.sq_sqrt (Nat.cast_nonneg p)]
          exact sq_lt_sq' (by linarith) hgt
        nlinarith
      have hratio1 : ‖w‖ / ‖z‖ < 1 := (div_lt_one hz_pos).mpr hw_lt_z
      have hratio2 : (p : ℝ) / ‖z‖ ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos hz_pos), ← Real.sq_sqrt (Nat.cast_nonneg p)]
        exact sq_lt_sq' (by linarith) hgt
      obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hratio1
      have hpos2 : (0 : ℝ) < 1 / (56 * (p : ℝ)) := by positivity
      obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one hpos2 hratio2
      let t := N1 + N2 + 1
      let m := p * t + 2
      have htle : t ≤ p * t := Nat.le_mul_of_pos_left t hp.pos
      have hm1 : N1 ≤ 2 * m := by omega
      have hm2 : N2 ≤ m := by omega
      have hr1_le : (‖w‖ / ‖z‖) ^ (2 * m) < 1 / 2 :=
        (pow_le_pow_of_le_one (by positivity) hratio1.le hm1).trans_lt hN1
      have hr2_le : ((p : ℝ) / ‖z‖ ^ 2) ^ m < 1 / (56 * (p : ℝ)) :=
        (pow_le_pow_of_le_one (by positivity) hratio2.le hm2).trans_lt hN2
      have hlower : (1 / 2 : ℝ) * ‖z‖ ^ (2 * m) ≤ ‖z ^ (2 * m) + w ^ (2 * m)‖ := by
        have hrev : ‖z ^ (2 * m)‖ - ‖w ^ (2 * m)‖ ≤ ‖z ^ (2 * m) + w ^ (2 * m)‖ := by
          have := norm_sub_norm_le (z ^ (2 * m)) (-(w ^ (2 * m)))
          simpa [sub_neg_eq_add, norm_neg] using this
        rw [norm_pow, norm_pow] at hrev
        have hw_le : ‖w‖ ^ (2 * m) ≤ (1 / 2 : ℝ) * ‖z‖ ^ (2 * m) := by
          rw [div_pow, div_lt_iff₀ (pow_pos hz_pos (2 * m))] at hr1_le
          linarith
        linarith
      have hupper := hpow t
      have hpm_eq : ((p ^ m : ℕ) : ℝ) = (p : ℝ) ^ m := by push_cast; rfl
      rw [hpm_eq] at hupper
      have hz2m_eq : ‖z‖ ^ (2 * m) = (‖z‖ ^ 2) ^ m := by rw [pow_mul]
      have hcontra : 28 * (p : ℝ) * (p : ℝ) ^ m < (1 / 2 : ℝ) * ‖z‖ ^ (2 * m) := by
        rw [div_pow, div_lt_iff₀ (pow_pos (sq_pos_of_pos hz_pos) m), ← hz2m_eq] at hr2_le
        have h56p : (0 : ℝ) < 56 * (p : ℝ) := by positivity
        have h1 := mul_lt_mul_of_pos_left hr2_le h56p
        rw [← mul_assoc, mul_one_div_cancel h56p.ne', one_mul] at h1
        have : 28 * (p : ℝ) * (p : ℝ) ^ m = (1 / 2 : ℝ) * (56 * (p : ℝ) * (p : ℝ) ^ m) := by ring
        linarith
      linarith
    have hpow_both : ∀ t : ℕ,
        ‖α ^ (2 * (p * t + 2)) + β ^ (2 * (p * t + 2))‖ ≤
          28 * (p : ℝ) * ((p ^ (p * t + 2) : ℕ) : ℝ) := by
      intro t
      have hm2 : 2 ≤ p * t + 2 := by omega
      have hndvd : ¬ p ∣ (p * t + 2) := by
        intro hd
        have h2 : p ∣ 2 := (Nat.dvd_add_right (dvd_mul_right p t)).mp hd
        have := Nat.le_of_dvd (by norm_num) h2
        omega
      have h1 := K_ext_even_bound hp5 hm2 hndvd c
      rw [hKr (2 * (p * t + 2)) (by omega), norm_neg] at h1
      exact h1
    have hα : ‖α‖ ≤ Real.sqrt (p : ℝ) := hbound_root α β hprod_ab hpow_both
    have hβ : ‖β‖ ≤ Real.sqrt (p : ℝ) :=
      hbound_root β α (by rw [mul_comm, hprod_ab]) (fun t ↦ by rw [add_comm]; exact hpow_both t)
    have hK_eq : kloosterman p 1 c = -(α + β) := by
      rw [hsum_ab, neg_neg]
    rw [hK_eq, norm_neg]
    calc
      ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le α β
      _ ≤ Real.sqrt (p : ℝ) + Real.sqrt (p : ℝ) := add_le_add hα hβ
      _ = 2 * Real.sqrt (p : ℝ) := by ring


/- Section 5: General Prime-Power Weil–Estermann Bound for Arbitrary `a, d : ZMod (p^k)` -/

private lemma kloosterman_prime_pow_primitive {p k : ℕ} (hp : p.Prime)
    [NeZero (p ^ k)] (a d : ℤ) (hndvd : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖kloosterman (p ^ k) (a : ZMod (p ^ k)) (d : ZMod (p ^ k))‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  rcases k with _ | k'
  · exact kloosterman_zero_exp hp a d
  · wlog ha : ¬ (p : ℤ) ∣ a generalizing a d
    · have hd : ¬ (p : ℤ) ∣ d := hndvd.resolve_left ha
      rw [kloosterman_comm]
      exact this d a (Or.inl hd) hd
    by_cases hd : (p : ℤ) ∣ d
    · rcases k' with _ | k''
      · exact kloosterman_ramanujan_prime hp ha hd
      · rw [kloosterman_ramanujan_prime_pow hp (by omega) ha hd, norm_zero]
        positivity
    · have ha_u : IsUnit (a : ZMod (p ^ (k' + 1))) :=
        (isUnit_intCast_prime_pow_iff hp (by omega) a).mpr ha
      have hd_u : IsUnit (d : ZMod (p ^ (k' + 1))) :=
        (isUnit_intCast_prime_pow_iff hp (by omega) d).mpr hd
      rw [kloosterman_mul_unit ha_u]
      rcases k' with _ | k''
      · have : Fact p.Prime := ⟨hp⟩
        have : NeZero p := ⟨hp.ne_zero⟩
        have ha_ne : (a : ZMod p) ≠ 0 := fun h0 ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
        have hd_ne : (d : ZMod p) ≠ 0 := fun h0 ↦ hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0)
        have hweil := weil_kloosterman_prime (mul_ne_zero ha_ne hd_ne)
        have h1 : ‖kloosterman (p ^ 1) 1 ((a : ZMod (p ^ 1)) * (d : ZMod (p ^ 1)))‖ =
            ‖kloosterman p 1 ((a : ZMod p) * (d : ZMod p))‖ := by
          have hgen : ∀ (n : ℕ) [NeZero n], n = p →
              kloosterman n 1 ((a : ZMod n) * (d : ZMod n)) =
                kloosterman p 1 ((a : ZMod p) * (d : ZMod p)) := by
            rintro n _ rfl; rfl
          rw [hgen (p ^ 1) (pow_one p)]
        rw [h1]
        simpa [pow_one] using hweil
      · exact salie_bound_prime_pow hp (by omega) _ (ha_u.mul hd_u)

private lemma stdAddChar_mul_eq {m q : ℕ} [NeZero (m * q)] [NeZero q] (hm : m ≠ 0) (n : ℕ) :
    ZMod.stdAddChar ((m * n : ℕ) : ZMod (m * q)) = ZMod.stdAddChar (n : ZMod q) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  congr 1
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  push_cast
  field_simp [hmC, hqC]

private lemma kloosterman_prime_pow_mul {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    [NeZero (p ^ (k + 1))] [NeZero (p ^ k)] (a' d' : ℕ) :
    kloosterman (p ^ (k + 1)) ((p * a' : ℕ) : ZMod (p ^ (k + 1)))
      ((p * d' : ℕ) : ZMod (p ^ (k + 1))) =
    (p : ℂ) * kloosterman (p ^ k) (a' : ZMod (p ^ k)) (d' : ZMod (p ^ k)) := by
  have : NeZero (p * p ^ k) := ⟨mul_ne_zero hp.ne_zero (pow_ne_zero k hp.ne_zero)⟩
  let e : ZMod (p ^ k) × Fin p ≃ ZMod (p ^ (k + 1)) :=
    { toFun := fun vr ↦ ((vr.1.val + vr.2.val * p ^ k : ℕ) : ZMod (p ^ (k + 1)))
      invFun := fun u ↦ (((u.val % p ^ k : ℕ) : ZMod (p ^ k)),
        ⟨u.val / p ^ k, (Nat.div_lt_iff_lt_mul (pow_pos hp.pos k)).mpr (by
          rw [← pow_succ']; exact u.val_lt)⟩)
      left_inv := fun ⟨v, r⟩ ↦ by
        have hlt : v.val + r.val * p ^ k < p ^ (k + 1) := by
          have hv := v.val_lt
          have hr := r.isLt
          rw [pow_succ']
          calc
            v.val + r.val * p ^ k < p ^ k + r.val * p ^ k := Nat.add_lt_add_right hv _
            _ = (r.val + 1) * p ^ k := by ring
            _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hr
        have hval : ((v.val + r.val * p ^ k : ℕ) : ZMod (p ^ (k + 1))).val =
            v.val + r.val * p ^ k := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        apply Prod.ext
        · dsimp only
          rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.val_lt, ZMod.natCast_zmod_val]
        · apply Fin.ext
          dsimp only
          rw [hval, Nat.add_mul_div_right _ _ (pow_pos hp.pos k),
            Nat.div_eq_of_lt v.val_lt, zero_add]
      right_inv := fun u ↦ by
        dsimp only
        have hmod_val : ((u.val % p ^ k : ℕ) : ZMod (p ^ k)).val = u.val % p ^ k := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt u.val (pow_pos hp.pos k))]
        have h1 : u.val % p ^ k + u.val / p ^ k * p ^ k = u.val := by
          rw [mul_comm]; exact Nat.mod_add_div u.val (p ^ k)
        rw [hmod_val, h1, ZMod.natCast_zmod_val] }
  unfold kloosterman
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hterm : ∀ r : Fin p,
      (if IsUnit (e (v, r)) then
        ZMod.stdAddChar (((p * a' : ℕ) : ZMod (p ^ (k + 1))) * e (v, r) +
          ((p * d' : ℕ) : ZMod (p ^ (k + 1))) * (e (v, r))⁻¹)
       else 0) =
      if IsUnit v then
        ZMod.stdAddChar ((a' : ZMod (p ^ k)) * v + (d' : ZMod (p ^ k)) * v⁻¹)
      else 0 := by
    intro r
    have hlt : v.val + r.val * p ^ k < p ^ (k + 1) := by
      have hv := v.val_lt
      have hr := r.isLt
      rw [pow_succ']
      calc
        v.val + r.val * p ^ k < p ^ k + r.val * p ^ k := Nat.add_lt_add_right hv _
        _ = (r.val + 1) * p ^ k := by ring
        _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hr
    have he_val : (e (v, r)).val = v.val + r.val * p ^ k := by
      dsimp only [e, Equiv.coe_fn_mk]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hunit_iff : IsUnit (e (v, r)) ↔ IsUnit v := by
      rw [isUnit_zmod_prime_pow_iff hp (by omega), isUnit_zmod_prime_pow_iff hp hk, he_val]
      have hpd : p ∣ r.val * p ^ k := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
      exact not_congr (Nat.dvd_add_left hpd)
    by_cases hv : IsUnit v
    · have hu : IsUnit (e (v, r)) := hunit_iff.mpr hv
      rw [if_pos hu, if_pos hv]
      let castHom := ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
      have hcast_e : castHom (e (v, r)) = v := by
        dsimp only [castHom, e, Equiv.coe_fn_mk]
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          ZMod.natCast_zmod_val]
      have hcast_inv : castHom (e (v, r))⁻¹ = v⁻¹ := by
        symm
        apply zmod_inv_unique
        calc
          v * castHom (e (v, r))⁻¹ = castHom (e (v, r)) * castHom (e (v, r))⁻¹ := by rw [hcast_e]
          _ = castHom (e (v, r) * (e (v, r))⁻¹) := (map_mul castHom _ _).symm
          _ = castHom 1 := by rw [zmod_mul_inv_of_isUnit hu]
          _ = 1 := map_one castHom
      have hinv_mod : ((e (v, r))⁻¹).val ≡ v⁻¹.val [MOD p ^ k] := by
        have h1 : (((e (v, r))⁻¹).val : ZMod (p ^ k)) = (v⁻¹.val : ZMod (p ^ k)) := by
          rw [ZMod.natCast_zmod_val, ← hcast_inv]
          conv_rhs => rw [← ZMod.natCast_zmod_val ((e (v, r))⁻¹)]
          rw [map_natCast]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
      have he_mod : (e (v, r)).val ≡ v.val [MOD p ^ k] := by
        rw [he_val]
        exact Nat.ModEq.symm (by rw [Nat.ModEq, Nat.add_mul_mod_self_right])
      have hsum_mod :
          a' * (e (v, r)).val + d' * ((e (v, r))⁻¹).val ≡
            a' * v.val + d' * v⁻¹.val [MOD p ^ k] :=
        (he_mod.mul_left a').add (hinv_mod.mul_left d')
      have harg_eq :
          ((p * a' : ℕ) : ZMod (p ^ (k + 1))) * e (v, r) +
            ((p * d' : ℕ) : ZMod (p ^ (k + 1))) * (e (v, r))⁻¹ =
          ((p * (a' * v.val + d' * v⁻¹.val) : ℕ) : ZMod (p ^ (k + 1))) := by
        set ev := (e (v, r)).val
        set eiv := ((e (v, r))⁻¹).val
        have hlhs :
            ((p * a' : ℕ) : ZMod (p ^ (k + 1))) * e (v, r) +
              ((p * d' : ℕ) : ZMod (p ^ (k + 1))) * (e (v, r))⁻¹ =
            ((p * (a' * ev + d' * eiv) : ℕ) : ZMod (p ^ (k + 1))) := by
          have h1 : e (v, r) = (ev : ZMod (p ^ (k + 1))) := (ZMod.natCast_zmod_val _).symm
          have h2 : (e (v, r))⁻¹ = (eiv : ZMod (p ^ (k + 1))) := (ZMod.natCast_zmod_val _).symm
          rw [h2, h1]; push_cast; ring
        rw [hlhs, ZMod.natCast_eq_natCast_iff]
        have hmod : p * (a' * ev + d' * eiv) ≡
            p * (a' * v.val + d' * v⁻¹.val) [MOD p * p ^ k] := Nat.ModEq.mul_left' p hsum_mod
        rwa [← pow_succ'] at hmod
      rw [harg_eq]
      have hstd :
          ZMod.stdAddChar ((p * (a' * v.val + d' * v⁻¹.val) : ℕ) : ZMod (p ^ (k + 1))) =
          ZMod.stdAddChar ((a' * v.val + d' * v⁻¹.val : ℕ) : ZMod (p ^ k)) := by
        have hgen : ∀ (N : ℕ) [NeZero N], N = p * p ^ k →
            ZMod.stdAddChar ((p * (a' * v.val + d' * v⁻¹.val) : ℕ) : ZMod N) =
            ZMod.stdAddChar ((a' * v.val + d' * v⁻¹.val : ℕ) : ZMod (p ^ k)) := by
          rintro N _ rfl
          exact stdAddChar_mul_eq hp.ne_zero _
        exact hgen (p ^ (k + 1)) (pow_succ' p k)
      rw [hstd]
      congr 1
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · have hnu : ¬ IsUnit (e (v, r)) := fun h ↦ hv (hunit_iff.mp h)
      rw [if_neg hnu, if_neg hv]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma kloosterman_prime_pow_general {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) [NeZero (p ^ k)] (a d : ZMod (p ^ k)),
      ‖kloosterman (p ^ k) a d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (((p ^ k).gcd d.val : ℕ) : ℝ) *
          Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _ a d
    have h1 := norm_kloosterman_le_card_units (p ^ 0) a d
    have hcard : ((Finset.univ.filter (fun u : ZMod (p ^ 0) ↦ IsUnit u)).card : ℝ) ≤ 1 := by
      have : (Finset.univ.filter (fun u : ZMod (p ^ 0) ↦ IsUnit u)).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, ZMod.card, pow_zero])
      exact_mod_cast this
    have hg : ((p ^ 0).gcd d.val : ℕ) = 1 := by simp
    have hp0 : ((p ^ 0 : ℕ) : ℝ) = 1 := by simp
    rw [hg, hp0]
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, zero_add]
    exact h1.trans hcard
  | succ k ih =>
    intro _ a d
    by_cases hdiv : p ∣ a.val ∧ p ∣ d.val
    · rcases k with _ | k'
      · have hd0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv.2 (by simpa using d.val_lt)
        have hle := norm_kloosterman_le_card_units (p ^ 1) a d
        have hcard : ((Finset.univ.filter (fun u : ZMod (p ^ 1) ↦ IsUnit u)).card : ℝ) ≤ (p : ℝ) := by
          have : (Finset.univ.filter (fun u : ZMod (p ^ 1) ↦ IsUnit u)).card ≤ p :=
            (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, ZMod.card, pow_one])
          exact_mod_cast this
        have hg1 : ((p ^ 1).gcd d.val : ℕ) = p := by rw [hd0, pow_one, Nat.gcd_zero_right]
        have hp1 : ((p ^ 1 : ℕ) : ℝ) = (p : ℝ) := by simp
        rw [hg1, hp1]
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg p)
        calc
          ‖kloosterman (p ^ 1) a d‖ ≤ (p : ℝ) := hle.trans hcard
          _ = 1 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by rw [one_mul, hsq]
          _ ≤ ((1 + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) := by
                have : (0 : ℝ) ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) := by positivity
                push_cast
                nlinarith
      · obtain ⟨a', ha'⟩ := hdiv.1
        obtain ⟨d', hd'⟩ := hdiv.2
        have : NeZero (p ^ (k' + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have ha_eq : a = ((p * a' : ℕ) : ZMod (p ^ (k' + 2))) := by
          rw [← ha', ZMod.natCast_zmod_val]
        have hd_eq : d = ((p * d' : ℕ) : ZMod (p ^ (k' + 2))) := by
          rw [← hd', ZMod.natCast_zmod_val]
        conv_lhs => rw [ha_eq, hd_eq]
        rw [kloosterman_prime_pow_mul hp (by omega) a' d', norm_mul, Complex.norm_natCast]
        have hih := ih (a' : ZMod (p ^ (k' + 1))) (d' : ZMod (p ^ (k' + 1)))
        have hgcd_eq : (p ^ (k' + 1)).gcd ((d' : ZMod (p ^ (k' + 1))).val) = (p ^ (k' + 1)).gcd d' := by
          rw [ZMod.val_natCast, Nat.gcd_comm, ← Nat.gcd_rec]
        have hgcd_mul : (p ^ (k' + 2)).gcd d.val = p * ((p ^ (k' + 1)).gcd d') := by
          rw [hd', pow_succ', Nat.gcd_mul_left]
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        have hp_sq : (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) := (Real.mul_self_sqrt hp_nn).symm
        have hsqrt_g : Real.sqrt (((p ^ (k' + 2)).gcd d.val : ℕ) : ℝ) =
            Real.sqrt (p : ℝ) * Real.sqrt (((p ^ (k' + 1)).gcd d' : ℕ) : ℝ) := by
          rw [hgcd_mul, Nat.cast_mul, Real.sqrt_mul hp_nn]
        have hsqrt_p : Real.sqrt ((p ^ (k' + 2) : ℕ) : ℝ) =
            Real.sqrt (p : ℝ) * Real.sqrt ((p ^ (k' + 1) : ℕ) : ℝ) := by
          rw [pow_succ', Nat.cast_mul, Real.sqrt_mul hp_nn]
        rw [hgcd_eq] at hih
        have hk_le : ((k' + 1 + 1 : ℕ) : ℝ) ≤ ((k' + 1 + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        calc
          (p : ℝ) * ‖kloosterman (p ^ (k' + 1)) (a' : ZMod (p ^ (k' + 1))) (d' : ZMod (p ^ (k' + 1)))‖
              ≤ (p : ℝ) * (((k' + 1 + 1 : ℕ) : ℝ) * Real.sqrt (((p ^ (k' + 1)).gcd d' : ℕ) : ℝ) *
                  Real.sqrt ((p ^ (k' + 1) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hih hp_nn
          _ = ((k' + 1 + 1 : ℕ) : ℝ) *
                (Real.sqrt (p : ℝ) * Real.sqrt (((p ^ (k' + 1)).gcd d' : ℕ) : ℝ)) *
                (Real.sqrt (p : ℝ) * Real.sqrt ((p ^ (k' + 1) : ℕ) : ℝ)) := by
                conv_lhs => rw [hp_sq]
                ring
          _ = ((k' + 1 + 1 : ℕ) : ℝ) * Real.sqrt (((p ^ (k' + 2)).gcd d.val : ℕ) : ℝ) *
                Real.sqrt ((p ^ (k' + 2) : ℕ) : ℝ) := by rw [← hsqrt_g, ← hsqrt_p]
          _ ≤ ((k' + 1 + 1 + 1 : ℕ) : ℝ) * Real.sqrt (((p ^ (k' + 2)).gcd d.val : ℕ) : ℝ) *
                Real.sqrt ((p ^ (k' + 2) : ℕ) : ℝ) := by
                have hnn : 0 ≤ Real.sqrt (((p ^ (k' + 2)).gcd d.val : ℕ) : ℝ) *
                    Real.sqrt ((p ^ (k' + 2) : ℕ) : ℝ) := by positivity
                rw [mul_assoc, mul_assoc]
                exact mul_le_mul_of_nonneg_right hk_le hnn
    · have hndvd : ¬ (p : ℤ) ∣ (a.val : ℤ) ∨ ¬ (p : ℤ) ∣ (d.val : ℤ) := by
        by_cases ha : p ∣ a.val
        · right; intro h; exact hdiv ⟨ha, Int.ofNat_dvd.mp h⟩
        · left; intro h; exact ha (Int.ofNat_dvd.mp h)
      have hprim := kloosterman_prime_pow_primitive (k := k + 1) hp (a.val : ℤ) (d.val : ℤ) hndvd
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hprim
      have hg1 : (1 : ℝ) ≤ Real.sqrt (((p ^ (k + 1)).gcd d.val : ℕ) : ℝ) := by
        have hpos : 1 ≤ (p ^ (k + 1)).gcd d.val := Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _)
        have h1 : (1 : ℝ) ≤ (((p ^ (k + 1)).gcd d.val : ℕ) : ℝ) := by exact_mod_cast hpos
        simpa [Real.sqrt_one] using Real.sqrt_le_sqrt h1
      calc
        ‖kloosterman (p ^ (k + 1)) a d‖
            ≤ ((k + 1 + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) := hprim
        _ = ((k + 1 + 1 : ℕ) : ℝ) * 1 * Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) := by ring
        _ ≤ ((k + 1 + 1 : ℕ) : ℝ) * Real.sqrt (((p ^ (k + 1)).gcd d.val : ℕ) : ℝ) *
              Real.sqrt ((p ^ (k + 1) : ℕ) : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              exact mul_le_mul_of_nonneg_left hg1 (Nat.cast_nonneg _)

/- Section 6: CRT Twisted Multiplicativity & Full Weil–Estermann Bound -/

private lemma kloosterman_mul_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : q₁.Coprime q₂) (a d : ZMod (q₁ * q₂)) :
    let m₁ : ZMod q₁ := (q₂ : ZMod q₁)⁻¹
    let m₂ : ZMod q₂ := (q₁ : ZMod q₂)⁻¹
    let c₁ := ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)
    let c₂ := ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)
    kloosterman (q₁ * q₂) a d =
      kloosterman q₁ (m₁ * c₁ a) (m₁ * c₁ d) * kloosterman q₂ (m₂ * c₂ a) (m₂ * c₂ d) := by
  intro m₁ m₂ c₁ c₂
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have : NeZero (q₂ * q₁) := ⟨mul_ne_zero (NeZero.ne q₂) (NeZero.ne q₁)⟩
  let e : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  have hm1_u : IsUnit (q₂ : ZMod q₁) := (ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm
  have hm2_u : IsUnit (q₁ : ZMod q₂) := (ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop
  have hm1_mul : (q₂ : ZMod q₁) * m₁ = 1 := zmod_mul_inv_of_isUnit hm1_u
  have hm2_mul : (q₁ : ZMod q₂) * m₂ = 1 := zmod_mul_inv_of_isUnit hm2_u
  have he_fst : ∀ z : ZMod (q₁ * q₂), (e z).1 = c₁ z := fun z ↦ by
    simp [e, c₁, ZMod.chineseRemainder]
  have he_snd : ∀ z : ZMod (q₁ * q₂), (e z).2 = c₂ z := fun z ↦ by
    simp [e, c₂, ZMod.chineseRemainder]
  have hchar_crt : ∀ z : ZMod (q₁ * q₂),
      ZMod.stdAddChar z = ZMod.stdAddChar (m₁ * c₁ z) * ZMod.stdAddChar (m₂ * c₂ z) := by
    intro z
    let L : ℕ := (c₁ z).val * m₁.val * q₂ + (c₂ z).val * m₂.val * q₁
    have hL_eq : (L : ZMod (q₁ * q₂)) = z := by
      apply e.injective
      apply Prod.ext
      · rw [he_fst, he_fst]
        dsimp only [L]
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        calc
          c₁ z * m₁ * (q₂ : ZMod q₁) = c₁ z * ((q₂ : ZMod q₁) * m₁) := by ring
          _ = c₁ z * 1 := by rw [hm1_mul]
          _ = c₁ z := mul_one _
      · rw [he_snd, he_snd]
        dsimp only [L]
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        calc
          c₂ z * m₂ * (q₁ : ZMod q₂) = c₂ z * ((q₁ : ZMod q₂) * m₂) := by ring
          _ = c₂ z * 1 := by rw [hm2_mul]
          _ = c₂ z := mul_one _
    conv_lhs => rw [← hL_eq]
    dsimp only [L]
    rw [Nat.cast_add, AddChar.map_add_eq_mul]
    have h1 : ZMod.stdAddChar (((c₁ z).val * m₁.val * q₂ : ℕ) : ZMod (q₁ * q₂)) =
        ZMod.stdAddChar (m₁ * c₁ z) := by
      have hcomm : (c₁ z).val * m₁.val * q₂ = q₂ * ((c₁ z).val * m₁.val) := by ring
      rw [hcomm]
      have hgen : ∀ (N : ℕ) [NeZero N], N = q₂ * q₁ →
          ZMod.stdAddChar ((q₂ * ((c₁ z).val * m₁.val) : ℕ) : ZMod N) =
            ZMod.stdAddChar (((c₁ z).val * m₁.val : ℕ) : ZMod q₁) := by
        rintro N _ rfl
        exact stdAddChar_mul_eq (NeZero.ne q₂) _
      rw [hgen (q₁ * q₂) (mul_comm q₁ q₂)]
      congr 1
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
    have h2 : ZMod.stdAddChar (((c₂ z).val * m₂.val * q₁ : ℕ) : ZMod (q₁ * q₂)) =
        ZMod.stdAddChar (m₂ * c₂ z) := by
      have hcomm : (c₂ z).val * m₂.val * q₁ = q₁ * ((c₂ z).val * m₂.val) := by ring
      rw [hcomm, stdAddChar_mul_eq (NeZero.ne q₁) _]
      congr 1
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
    rw [h1, h2]
  unfold kloosterman
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.toEquiv]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hunit_iff : IsUnit u ↔ IsUnit (c₁ u) ∧ IsUnit (c₂ u) := by
    rw [← he_fst u, ← he_snd u, ← Prod.isUnit_iff]
    exact ⟨fun h ↦ h.map e.toMonoidHom, fun h ↦ by simpa [e.symm_apply_apply] using h.map e.symm.toMonoidHom⟩
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, he_fst, he_snd]
  by_cases hu : IsUnit u
  · obtain ⟨hu1, hu2⟩ := hunit_iff.mp hu
    rw [if_pos hu, if_pos hu1, if_pos hu2, hchar_crt]
    have hc1_inv : c₁ u⁻¹ = (c₁ u)⁻¹ := by
      symm
      apply zmod_inv_unique
      rw [← map_mul c₁, zmod_mul_inv_of_isUnit hu, map_one]
    have hc2_inv : c₂ u⁻¹ = (c₂ u)⁻¹ := by
      symm
      apply zmod_inv_unique
      rw [← map_mul c₂, zmod_mul_inv_of_isUnit hu, map_one]
    rw [map_add c₁, map_mul c₁, map_mul c₁, hc1_inv, map_add c₂, map_mul c₂, map_mul c₂, hc2_inv]
    congr 2 <;> ring
  · rw [if_neg hu]
    by_cases hu1 : IsUnit (c₁ u)
    · have hu2 : ¬ IsUnit (c₂ u) := fun h2 ↦ hu (hunit_iff.mpr ⟨hu1, h2⟩)
      rw [if_pos hu1, if_neg hu2, mul_zero]
    · rw [if_neg hu1, zero_mul]

private lemma zmod_gcd_mul_unit {q : ℕ} [NeZero q] {m : ZMod q} (hm : IsUnit m) (d : ZMod q) :
    q.gcd (m * d).val = q.gcd d.val := by
  have hm_cop : m.val.Coprime q :=
    (ZMod.isUnit_iff_coprime m.val q).mp (by simpa [ZMod.natCast_zmod_val] using hm)
  have hval : (m * d).val = (m.val * d.val) % q := by rw [ZMod.val_mul]
  rw [hval, Nat.gcd_comm q ((m.val * d.val) % q), ← Nat.gcd_rec]
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hm_cop.coprime_dvd_right (Nat.gcd_dvd_left _ _)).symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) m.val))

private lemma zmod_gcd_mul_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : q₁.Coprime q₂) (d : ZMod (q₁ * q₂)) :
    (q₁ * q₂).gcd d.val =
      q₁.gcd (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) d).val *
      q₂.gcd (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) d).val := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have h1 : (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) d).val = d.val % q₁ := by
    conv_lhs => rw [← ZMod.natCast_zmod_val d]
    rw [map_natCast, ZMod.val_natCast]
  have h2 : (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) d).val = d.val % q₂ := by
    conv_lhs => rw [← ZMod.natCast_zmod_val d]
    rw [map_natCast, ZMod.val_natCast]
  rw [h1, h2, Nat.gcd_comm q₁ (d.val % q₁), ← Nat.gcd_rec,
    Nat.gcd_comm q₂ (d.val % q₂), ← Nat.gcd_rec,
    Nat.gcd_comm (q₁ * q₂), hcop.gcd_mul d.val, Nat.gcd_comm d.val q₁, Nat.gcd_comm d.val q₂]

private lemma card_divisors_mul_coprime {q₁ q₂ : ℕ} (hcop : q₁.Coprime q₂) :
    (q₁ * q₂).divisors.card = q₁.divisors.card * q₂.divisors.card := by
  by_cases hq1 : q₁ = 0
  · subst hq1; simp
  by_cases hq2 : q₂ = 0
  · subst hq2; simp
  rw [← Finset.card_product]
  refine Finset.card_bij (fun d _ ↦ (d.gcd q₁, d.gcd q₂)) ?_ ?_ ?_
  · intro d hd
    have hd_dvd : d ∣ q₁ * q₂ := (Nat.mem_divisors.mp hd).1
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d q₁, hq1⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d q₂, hq2⟩⟩
  · intro d₁ h₁ d₂ h₂ hEq
    have h1_dvd : d₁ ∣ q₁ * q₂ := (Nat.mem_divisors.mp h₁).1
    have h2_dvd : d₂ ∣ q₁ * q₂ := (Nat.mem_divisors.mp h₂).1
    have hm1 : d₁.gcd q₁ * d₁.gcd q₂ = d₁ := by
      rw [← hcop.gcd_mul d₁, Nat.gcd_eq_left h1_dvd]
    have hm2 : d₂.gcd q₁ * d₂.gcd q₂ = d₂ := by
      rw [← hcop.gcd_mul d₂, Nat.gcd_eq_left h2_dvd]
    have hfst : d₁.gcd q₁ = d₂.gcd q₁ := congrArg Prod.fst hEq
    have hsnd : d₁.gcd q₂ = d₂.gcd q₂ := congrArg Prod.snd hEq
    rw [← hm1, ← hm2, hfst, hsnd]
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha_dvd : a ∣ q₁ := (Nat.mem_divisors.mp ha).1
    have hb_dvd : b ∣ q₂ := (Nat.mem_divisors.mp hb).1
    refine ⟨a * b, Nat.mem_divisors.mpr ⟨mul_dvd_mul ha_dvd hb_dvd, mul_ne_zero hq1 hq2⟩, ?_⟩
    have hbq1 : b.Coprime q₁ := hcop.symm.coprime_dvd_left hb_dvd
    have haq2 : a.Coprime q₂ := hcop.coprime_dvd_left ha_dvd
    apply Prod.ext
    · dsimp only
      rw [hbq1.gcd_mul_right_cancel a, Nat.gcd_eq_left ha_dvd]
    · dsimp only
      rw [haq2.gcd_mul_left_cancel b, Nat.gcd_eq_left hb_dvd]

private lemma kloosterman_weil_estermann :
    ∀ (q : ℕ) [NeZero q] (a d : ZMod q),
      ‖kloosterman q a d‖ ≤
        (q.divisors.card : ℝ) * Real.sqrt ((q.gcd d.val : ℕ) : ℝ) * Real.sqrt (q : ℝ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro _ a d
    have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    by_cases hq1 : q = 1
    · subst hq1
      have h1 := norm_kloosterman_le_card_units 1 a d
      have hcard : ((Finset.univ.filter (fun u : ZMod 1 ↦ IsUnit u)).card : ℝ) ≤ 1 := by
        have : (Finset.univ.filter (fun u : ZMod 1 ↦ IsUnit u)).card ≤ 1 :=
          (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, ZMod.card])
        exact_mod_cast this
      simpa using h1.trans hcard
    · set p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq1
      set k := q.factorization p
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (NeZero.ne q) hp_dvd
      set q₁ := p ^ k
      set q₂ := q / q₁
      have hq1_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
      have hq_eq : q₁ * q₂ = q := Nat.mul_div_cancel' hq1_dvd
      have hq1_gt1 : 1 < q₁ := one_lt_pow₀ hp.one_lt (by omega)
      have hq1_pos : 0 < q₁ := by omega
      have hq2_pos : 0 < q₂ := Nat.div_pos (Nat.le_of_dvd hq_pos hq1_dvd) hq1_pos
      have hq2_lt : q₂ < q := by nlinarith
      have hcop : q₁.Coprime q₂ := (Nat.coprime_ordCompl hp (NeZero.ne q)).pow_left k
      have : NeZero q₁ := ⟨hq1_pos.ne'⟩
      have : NeZero q₂ := ⟨hq2_pos.ne'⟩
      have : NeZero (q₁ * q₂) := ⟨mul_ne_zero hq1_pos.ne' hq2_pos.ne'⟩
      suffices hmul : ∀ (a' d' : ZMod (q₁ * q₂)),
          ‖kloosterman (q₁ * q₂) a' d'‖ ≤
            ((q₁ * q₂).divisors.card : ℝ) *
              Real.sqrt (((q₁ * q₂).gcd d'.val : ℕ) : ℝ) *
              Real.sqrt ((q₁ * q₂ : ℕ) : ℝ) by
        have hgen : ∀ (n : ℕ) [NeZero n], n = q₁ * q₂ →
            ∀ (a' d' : ZMod n),
              ‖kloosterman n a' d'‖ ≤
                (n.divisors.card : ℝ) * Real.sqrt ((n.gcd d'.val : ℕ) : ℝ) * Real.sqrt (n : ℝ) := by
          rintro n _ rfl
          exact hmul
        exact hgen q hq_eq.symm a d
      intro a' d'
      let m₁ : ZMod q₁ := (q₂ : ZMod q₁)⁻¹
      let m₂ : ZMod q₂ := (q₁ : ZMod q₂)⁻¹
      let c₁ := ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)
      let c₂ := ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)
      have hm1_u : IsUnit m₁ := zmod_inv_isUnit ((ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm)
      have hm2_u : IsUnit m₂ := zmod_inv_isUnit ((ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop)
      rw [kloosterman_mul_coprime hcop a' d', norm_mul]
      have hb1 := kloosterman_prime_pow_general hp k (m₁ * c₁ a') (m₁ * c₁ d')
      have hb2 := ih q₂ hq2_lt (m₂ * c₂ a') (m₂ * c₂ d')
      have hdiv1 : q₁.divisors.card = k + 1 := by
        dsimp only [q₁]
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      rw [← hdiv1, zmod_gcd_mul_unit hm1_u] at hb1
      rw [zmod_gcd_mul_unit hm2_u] at hb2
      have hdiv_mul : ((q₁ * q₂).divisors.card : ℝ) = (q₁.divisors.card : ℝ) * (q₂.divisors.card : ℝ) := by
        exact_mod_cast card_divisors_mul_coprime hcop
      have hgcd_sqrt : Real.sqrt (((q₁ * q₂).gcd d'.val : ℕ) : ℝ) =
          Real.sqrt ((q₁.gcd (c₁ d').val : ℕ) : ℝ) * Real.sqrt ((q₂.gcd (c₂ d').val : ℕ) : ℝ) := by
        rw [zmod_gcd_mul_coprime hcop d', Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      have hq_sqrt : Real.sqrt ((q₁ * q₂ : ℕ) : ℝ) = Real.sqrt (q₁ : ℝ) * Real.sqrt (q₂ : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      calc
        ‖kloosterman q₁ (m₁ * c₁ a') (m₁ * c₁ d')‖ * ‖kloosterman q₂ (m₂ * c₂ a') (m₂ * c₂ d')‖
            ≤ ((q₁.divisors.card : ℝ) * Real.sqrt ((q₁.gcd (c₁ d').val : ℕ) : ℝ) * Real.sqrt (q₁ : ℝ)) *
              ((q₂.divisors.card : ℝ) * Real.sqrt ((q₂.gcd (c₂ d').val : ℕ) : ℝ) * Real.sqrt (q₂ : ℝ)) :=
              mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
        _ = ((q₁.divisors.card : ℝ) * (q₂.divisors.card : ℝ)) *
              (Real.sqrt ((q₁.gcd (c₁ d').val : ℕ) : ℝ) * Real.sqrt ((q₂.gcd (c₂ d').val : ℕ) : ℝ)) *
              (Real.sqrt (q₁ : ℝ) * Real.sqrt (q₂ : ℝ)) := by ring
        _ = ((q₁ * q₂).divisors.card : ℝ) * Real.sqrt (((q₁ * q₂).gcd d'.val : ℕ) : ℝ) *
              Real.sqrt ((q₁ * q₂ : ℕ) : ℝ) := by rw [← hdiv_mul, ← hgcd_sqrt, ← hq_sqrt]

/- Section 7: Pólya–Vinogradov Completion & Geometric-Series Bound on `ZMod q` -/

private lemma norm_exp_two_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin θ| := by
  have hsq : ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin θ|) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsplit :
        ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) - 1 =
        ((Real.cos (2 * θ) - 1 : ℝ) : ℂ) + ((Real.sin (2 * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    have htrig : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [mul_pow, sq_abs]
    nlinarith
  have h1 : 0 ≤ ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin θ| := by positivity
  nlinarith [sq_nonneg (‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ - 2 * |Real.sin θ|)]

private lemma norm_stdAddChar_neg_sub_one_ge {q : ℕ} [NeZero q] (a : ZMod q) (ha : a ≠ 0) :
    4 * ((min a.val (q - a.val) : ℕ) : ℝ) / (q : ℝ) ≤ ‖ZMod.stdAddChar (-a) - 1‖ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have ha_pos : 0 < a.val := by
    by_contra h0
    have hv : a.val = 0 := by omega
    exact ha (by rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero])
  have ha_lt : a.val < q := a.val_lt
  have hneg_val : (-a).val = q - a.val := by
    rw [ZMod.neg_val, if_neg ha]
  have hstd : ZMod.stdAddChar (-a) =
      Complex.exp (((2 * (Real.pi * ((q - a.val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (-a)]
    rw [hneg_val, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    congr 1
    push_cast
    ring
  rw [hstd, norm_exp_two_mul_I_sub_one]
  set m : ℕ := min a.val (q - a.val)
  have hm_le : 2 * m ≤ q := by omega
  have hm_nn : (0 : ℝ) ≤ Real.pi * (m : ℝ) / (q : ℝ) := by positivity
  have hm_half : Real.pi * (m : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm_le
    nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin (Real.pi * ((q - a.val : ℕ) : ℝ) / (q : ℝ))| =
      Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) := by
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hm_nn (hm_half.trans (by linarith [Real.pi_pos]))
    rcases le_total a.val (q - a.val) with hle | hle
    · have hm_eq : m = a.val := min_eq_left hle
      have harg : Real.pi * ((q - a.val : ℕ) : ℝ) / (q : ℝ) =
          Real.pi - Real.pi * (m : ℝ) / (q : ℝ) := by
        rw [hm_eq, Nat.cast_sub ha_lt.le]
        field_simp [hq_pos.ne']
      rw [harg, Real.sin_pi_sub, abs_of_nonneg hsin_nn]
    · have hm_eq : m = q - a.val := min_eq_right hle
      rw [← hm_eq, abs_of_nonneg hsin_nn]
  rw [hsin_eq]
  have hjordan := Real.mul_le_sin hm_nn hm_half
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlhs : 2 / Real.pi * (Real.pi * (m : ℝ) / (q : ℝ)) = 2 * (m : ℝ) / (q : ℝ) := by
    field_simp [hpi, hq_pos.ne']
  have h4 : 4 * (m : ℝ) / (q : ℝ) = 2 * (2 * (m : ℝ) / (q : ℝ)) := by ring
  linarith

private lemma norm_geom_sum_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) (ha : a ≠ 0) (A B : ℤ) :
    ‖∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-(a * (i : ZMod q)))‖ ≤
      (q : ℝ) / (2 * ((min a.val (q - a.val) : ℕ) : ℝ)) := by
  have ha_pos : 0 < a.val := by
    by_contra h0
    exact ha (by rw [← ZMod.natCast_zmod_val a, show a.val = 0 by omega, Nat.cast_zero])
  have hm_pos : (0 : ℝ) < ((min a.val (q - a.val) : ℕ) : ℝ) := by
    have : 0 < min a.val (q - a.val) := lt_min ha_pos (Nat.sub_pos_of_lt a.val_lt)
    exact_mod_cast this
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  by_cases hAB : B ≤ A
  · have hemp : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hAB)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · push Not at hAB
    set L := (B - A).toNat
    let ω : ℂ := ZMod.stdAddChar (-a)
    let c₀ : ℂ := ZMod.stdAddChar (-(a * ((A + 1 : ℤ) : ZMod q)))
    have hsum_eq :
        (∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-(a * (i : ZMod q)))) =
        c₀ * ∑ j ∈ Finset.range L, ω ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ (i - (A + 1)).toNat) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ h₁ i₂ h₂ hEq
        obtain ⟨h1a, _⟩ := Finset.mem_Ioc.mp h₁
        obtain ⟨h2a, _⟩ := Finset.mem_Ioc.mp h₂
        omega
      · intro j hj
        have hjlt := Finset.mem_range.mp hj
        refine ⟨A + 1 + (j : ℤ), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        obtain ⟨h1, _⟩ := Finset.mem_Ioc.mp hi
        set j := (i - (A + 1)).toNat
        have hi_eq : i = A + 1 + (j : ℤ) := by omega
        have hpow : ω ^ j = ZMod.stdAddChar (-(a * (j : ZMod q))) := by
          dsimp only [ω]
          rw [← AddChar.map_nsmul_eq_pow]
          congr 1
          rw [nsmul_eq_mul]
          ring
        rw [hpow, hi_eq]
        dsimp only [c₀]
        rw [← AddChar.map_add_eq_mul]
        congr 1
        push_cast
        ring
    rw [hsum_eq, norm_mul]
    have hc0 : ‖c₀‖ = 1 := norm_stdAddChar _
    rw [hc0, one_mul]
    have hgeom : (∑ j ∈ Finset.range L, ω ^ j) * (ω - 1) = ω ^ L - 1 := geom_sum_mul ω L
    have hden_ge := norm_stdAddChar_neg_sub_one_ge a ha
    have hden_pos : 0 < ‖ω - 1‖ := lt_of_lt_of_le (by positivity) hden_ge
    have hnum_le : ‖ω ^ L - 1‖ ≤ 2 := by
      calc
        ‖ω ^ L - 1‖ ≤ ‖ω ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, norm_stdAddChar, one_pow, norm_one]
        _ = 2 := by norm_num
    have hmul_le : ‖∑ j ∈ Finset.range L, ω ^ j‖ * ‖ω - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hnum_le
    have hle1 : ‖∑ j ∈ Finset.range L, ω ^ j‖ ≤ 2 / ‖ω - 1‖ := (le_div_iff₀ hden_pos).mpr hmul_le
    have hle2 : 2 / ‖ω - 1‖ ≤ 2 / (4 * ((min a.val (q - a.val) : ℕ) : ℝ) / (q : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    have hsimp : 2 / (4 * ((min a.val (q - a.val) : ℕ) : ℝ) / (q : ℝ)) =
        (q : ℝ) / (2 * ((min a.val (q - a.val) : ℕ) : ℝ)) := by
      field_simp [hq_pos.ne', hm_pos.ne']
      ring
    linarith

private lemma harmonic_le_one_add_log :
    ∀ n : ℕ, 1 ≤ n → (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases k with _ | k'
    · simp
    · have hIcc : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k' + 2 ∉ Finset.Icc 1 (k' + 1) := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hih := ih (by omega)
      have hstep : (1 : ℝ) / ((k' + 2 : ℕ) : ℝ) ≤
          Real.log ((k' + 2 : ℕ) : ℝ) - Real.log ((k' + 1 : ℕ) : ℝ) := by
        have hk1 : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k' + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk2.ne' hk1.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk2 hk1)
        have heq : 1 - (((k' + 2 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ))⁻¹ =
            (1 : ℝ) / ((k' + 2 : ℕ) : ℝ) := by
          field_simp [hk1.ne', hk2.ne']
          push_cast
          ring
        linarith
      linarith

private lemma sum_geom_norm_le {q : ℕ} [NeZero q] (A B : ℤ) (hAB : B - A ≤ (q : ℤ)) :
    (∑ a : ZMod q, ‖∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-(a * (i : ZMod q)))‖) ≤
      (q : ℝ) * (2 + Real.log (q : ℝ)) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have hzero : ‖∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-((0 : ZMod q) * (i : ZMod q)))‖ ≤ (q : ℝ) := by
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul,
      mul_one, Complex.norm_natCast]
    have hcard : (Finset.Ioc A B).card ≤ q := by
      rw [Int.card_Ioc]
      omega
    exact_mod_cast hcard
  have hnonzero :
      (∑ a ∈ Finset.univ.erase (0 : ZMod q),
        ‖∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-(a * (i : ZMod q)))‖) ≤
      (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hle1 :
        (∑ a ∈ Finset.univ.erase (0 : ZMod q),
          ‖∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-(a * (i : ZMod q)))‖) ≤
        ∑ a ∈ Finset.univ.erase (0 : ZMod q),
          ((q : ℝ) / (2 * (a.val : ℝ)) + (q : ℝ) / (2 * ((q - a.val : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hne : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have h1 := norm_geom_sum_stdAddChar a hne A B
      have ha_pos : 0 < a.val := by
        by_contra h0
        exact hne (by rw [← ZMod.natCast_zmod_val a, show a.val = 0 by omega, Nat.cast_zero])
      have hqa_pos : 0 < q - a.val := Nat.sub_pos_of_lt a.val_lt
      have hsplit : (q : ℝ) / (2 * ((min a.val (q - a.val) : ℕ) : ℝ)) ≤
          (q : ℝ) / (2 * (a.val : ℝ)) + (q : ℝ) / (2 * ((q - a.val : ℕ) : ℝ)) := by
        rcases le_total a.val (q - a.val) with h | h
        · rw [min_eq_left h]
          exact le_add_of_nonneg_right (by positivity)
        · rw [min_eq_right h]
          exact le_add_of_nonneg_left (by positivity)
      exact h1.trans hsplit
    have hsum_pair :
        (∑ a ∈ Finset.univ.erase (0 : ZMod q),
          ((q : ℝ) / (2 * (a.val : ℝ)) + (q : ℝ) / (2 * ((q - a.val : ℕ) : ℝ)))) =
        (q : ℝ) * ∑ m ∈ Finset.Ico 1 q, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_add_distrib]
      have hfirst :
          (∑ a ∈ Finset.univ.erase (0 : ZMod q), (q : ℝ) / (2 * (a.val : ℝ))) =
          ∑ m ∈ Finset.Ico 1 q, (q : ℝ) / (2 * (m : ℝ)) := by
        refine Finset.sum_bij (fun a _ ↦ a.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro a ha
          have hne := (Finset.mem_erase.mp ha).1
          have ha_pos : 0 < a.val := by
            by_contra h0
            exact hne (by rw [← ZMod.natCast_zmod_val a, show a.val = 0 by omega, Nat.cast_zero])
          exact Finset.mem_Ico.mpr ⟨ha_pos, a.val_lt⟩
        · intro a₁ _ a₂ _ hEq
          rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, hEq]
        · intro m hm
          obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
          have hval : (m : ZMod q).val = m := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm2]
          refine ⟨(m : ZMod q), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hval⟩
          intro h0
          have : (m : ZMod q).val = 0 := by rw [h0, ZMod.val_zero]
          omega
      have hsecond :
          (∑ a ∈ Finset.univ.erase (0 : ZMod q), (q : ℝ) / (2 * ((q - a.val : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Ico 1 q, (q : ℝ) / (2 * (m : ℝ)) := by
        refine Finset.sum_bij (fun a _ ↦ q - a.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro a ha
          have hne := (Finset.mem_erase.mp ha).1
          have ha_pos : 0 < a.val := by
            by_contra h0
            exact hne (by rw [← ZMod.natCast_zmod_val a, show a.val = 0 by omega, Nat.cast_zero])
          exact Finset.mem_Ico.mpr ⟨Nat.sub_pos_of_lt a.val_lt, by omega⟩
        · intro a₁ h₁ a₂ h₂ hEq
          have hlt1 := a₁.val_lt
          have hlt2 := a₂.val_lt
          have hv : a₁.val = a₂.val := by omega
          rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, hv]
        · intro m hm
          obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
          have hlt : q - m < q := by omega
          have hval : ((q - m : ℕ) : ZMod q).val = q - m := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          refine ⟨((q - m : ℕ) : ZMod q), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by rw [hval]; omega⟩
          intro h0
          have : ((q - m : ℕ) : ZMod q).val = 0 := by rw [h0, ZMod.val_zero]
          omega
      rw [hfirst, hsecond, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hIco_sub : Finset.Ico 1 q ⊆ Finset.Icc 1 q := fun m hm ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩
    have hharm : (∑ m ∈ Finset.Ico 1 q, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (q : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦ by positivity).trans
        (harmonic_le_one_add_log q hq_pos)
    calc
      _ ≤ (q : ℝ) * ∑ m ∈ Finset.Ico 1 q, (1 : ℝ) / (m : ℝ) := hle1.trans_eq hsum_pair
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left hharm hq_nn
  linarith

private lemma zmod_gcd_intCast (q : ℕ) [NeZero q] (d : ℤ) :
    q.gcd (d : ZMod q).val = q.gcd d.natAbs := by
  have hdvd : (q : ℤ) ∣ (d - ((d : ZMod q).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
      sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hiff : ∀ g : ℕ, g ∣ q → (g ∣ (d : ZMod q).val ↔ g ∣ d.natAbs) := by
    intro g hg
    have hgZ : (g : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr hg
    have hd_eq : d = ((d : ZMod q).val : ℤ) + (q : ℤ) * k := by linarith
    constructor
    · intro hgd
      rw [← Int.ofNat_dvd_left, hd_eq]
      exact dvd_add (Int.ofNat_dvd.mpr hgd) (dvd_mul_of_dvd_left hgZ k)
    · intro hgd
      have hgdZ : (g : ℤ) ∣ d := Int.ofNat_dvd_left.mpr hgd
      have hvalZ : (g : ℤ) ∣ ((d : ZMod q).val : ℤ) := by
        have : ((d : ZMod q).val : ℤ) = d - (q : ℤ) * k := by linarith
        rw [this]
        exact dvd_sub hgdZ (dvd_mul_of_dvd_left hgZ k)
      exact Int.ofNat_dvd.mp hvalZ
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hiff _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hiff _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)))

private lemma incomplete_kloosterman_completion (q : ℕ) [NeZero q] (d : ℤ) (A B : ℤ)
    (hAB : B - A ≤ (q : ℤ)) :
    ‖∑ i ∈ Finset.Ioc A B,
        let u : ZMod q := i
        if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0‖ ≤
      (2 + Real.log (q : ℝ)) * (q.divisors.card : ℝ) *
        Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) * Real.sqrt (q : ℝ) := by
  let f : ZMod q → ℂ := fun u ↦ if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hpt : ∀ j : ZMod q,
      (q : ℂ) * f j = ∑ a : ZMod q, ZMod.stdAddChar (-(a * j)) * kloosterman q a (d : ZMod q) := by
    intro j
    have horth : ∀ u : ZMod q,
        (∑ a : ZMod q, ZMod.stdAddChar (a * (u - j))) = if u = j then (q : ℂ) else 0 := by
      intro u
      by_cases huj : u = j
      · subst huj
        simp [ZMod.card]
      · rw [if_neg huj]
        have hne : u - j ≠ 0 := sub_ne_zero.mpr huj
        have hcomm : (∑ a : ZMod q, ZMod.stdAddChar (a * (u - j))) =
            ∑ a : ZMod q, ZMod.stdAddChar ((u - j) * a) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm]
        rw [hcomm, sum_stdAddChar_mul_eq_zero hne]
    calc
      (q : ℂ) * f j = ∑ u : ZMod q, f u * (if u = j then (q : ℂ) else 0) := by
            simp [mul_comm]
      _ = ∑ u : ZMod q, f u * ∑ a : ZMod q, ZMod.stdAddChar (a * (u - j)) := by
            refine Finset.sum_congr rfl fun u _ ↦ by rw [horth u]
      _ = ∑ a : ZMod q, ∑ u : ZMod q, f u * ZMod.stdAddChar (a * (u - j)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ a : ZMod q, ZMod.stdAddChar (-(a * j)) * kloosterman q a (d : ZMod q) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            unfold kloosterman
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            dsimp only [f]
            by_cases hu : IsUnit u
            · rw [if_pos hu, if_pos hu, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
              congr 1; ring
            · rw [if_neg hu, if_neg hu, zero_mul, mul_zero]
  have hident :
      (q : ℂ) * (∑ i ∈ Finset.Ioc A B, f (i : ZMod q)) =
      ∑ a : ZMod q, (∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-(a * (i : ZMod q)))) *
        kloosterman q a (d : ZMod q) := by
    rw [Finset.mul_sum]
    calc
      (∑ i ∈ Finset.Ioc A B, (q : ℂ) * f (i : ZMod q))
          = ∑ i ∈ Finset.Ioc A B, ∑ a : ZMod q,
              ZMod.stdAddChar (-(a * (i : ZMod q))) * kloosterman q a (d : ZMod q) :=
            Finset.sum_congr rfl fun i _ ↦ hpt (i : ZMod q)
      _ = ∑ a : ZMod q, ∑ i ∈ Finset.Ioc A B,
            ZMod.stdAddChar (-(a * (i : ZMod q))) * kloosterman q a (d : ZMod q) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
  have hK : ∀ a : ZMod q,
      ‖kloosterman q a (d : ZMod q)‖ ≤
        (q.divisors.card : ℝ) * Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) * Real.sqrt (q : ℝ) := by
    intro a
    simpa [zmod_gcd_intCast q d] using kloosterman_weil_estermann q a (d : ZMod q)
  have hmul_bound :
      (q : ℝ) * ‖∑ i ∈ Finset.Ioc A B, f (i : ZMod q)‖ ≤
        (q : ℝ) * ((2 + Real.log (q : ℝ)) * (q.divisors.card : ℝ) *
          Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) * Real.sqrt (q : ℝ)) := by
    calc
      (q : ℝ) * ‖∑ i ∈ Finset.Ioc A B, f (i : ZMod q)‖
          = ‖(q : ℂ) * ∑ i ∈ Finset.Ioc A B, f (i : ZMod q)‖ := by rw [norm_mul, Complex.norm_natCast]
      _ = ‖∑ a : ZMod q, (∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-(a * (i : ZMod q)))) *
            kloosterman q a (d : ZMod q)‖ := by rw [hident]
      _ ≤ ∑ a : ZMod q, ‖(∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-(a * (i : ZMod q)))) *
            kloosterman q a (d : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ a : ZMod q, ‖∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-(a * (i : ZMod q)))‖ *
            ((q.divisors.card : ℝ) * Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) * Real.sqrt (q : ℝ)) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hK a) (norm_nonneg _)
      _ = (∑ a : ZMod q, ‖∑ i ∈ Finset.Ioc A B, ZMod.stdAddChar (-(a * (i : ZMod q)))‖) *
            ((q.divisors.card : ℝ) * Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) * Real.sqrt (q : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ ((q : ℝ) * (2 + Real.log (q : ℝ))) *
            ((q.divisors.card : ℝ) * Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) * Real.sqrt (q : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_geom_norm_le A B hAB) (by positivity)
      _ = (q : ℝ) * ((2 + Real.log (q : ℝ)) * (q.divisors.card : ℝ) *
            Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) * Real.sqrt (q : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul_bound hq_pos

/- Section 8: Elementary Divisor-Log Power Bound & `OMA.solution` -/

private lemma card_divisors_eq_prod_primeFactors :
    ∀ q : ℕ, 1 ≤ q → q.divisors.card = ∏ p ∈ q.primeFactors, (q.factorization p + 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq1
    by_cases h1 : q = 1
    · subst h1; simp
    · set p := q.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      set k := q.factorization p
      have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd q)
      set q₁ := p ^ k
      set q₂ := q / q₁
      have hq1_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
      have hq_eq : q₁ * q₂ = q := Nat.mul_div_cancel' hq1_dvd
      have hq1_gt1 : 1 < q₁ := one_lt_pow₀ hp.one_lt (by omega)
      have hq2_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd hq1 hq1_dvd) (by omega)
      have hq2_lt : q₂ < q := by nlinarith
      have hcop : q₁.Coprime q₂ := (Nat.coprime_ordCompl hp (by omega)).pow_left k
      have hdiv1 : q₁.divisors.card = k + 1 := by
        dsimp only [q₁]
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hp_not_q2 : p ∉ q₂.primeFactors := by
        intro hmem
        have hpd := Nat.dvd_of_mem_primeFactors hmem
        have h1d : p ∣ Nat.gcd q₁ q₂ := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpd
        rw [hcop.gcd_eq_one] at h1d
        exact hp.not_dvd_one h1d
      have hpf_eq : q.primeFactors = insert p q₂.primeFactors := by
        rw [← hq_eq, Nat.primeFactors_mul (by omega) (by omega),
          Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.singleton_union]
      have hfac_eq : ∀ r ∈ q₂.primeFactors, q.factorization r = q₂.factorization r := by
        intro r hr
        have hr_ne : r ≠ p := fun h ↦ hp_not_q2 (h ▸ hr)
        rw [← hq_eq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_of_ne hr_ne, zero_add]
      rw [← hq_eq, card_divisors_mul_coprime hcop, hdiv1, ih q₂ hq2_lt hq2_pos, hq_eq,
        hpf_eq, Finset.prod_insert hp_not_q2]
      congr 1
      refine Finset.prod_congr rfl fun r hr ↦ by rw [hfac_eq r hr]

private lemma prime_pow_divisors_ratio_le (N p k : ℕ) (hN : 1 ≤ N) (hp : p.Prime) :
    ((k + 1 : ℕ) : ℝ) / (((p ^ k : ℕ) : ℝ) ^ (1 / (N : ℝ))) ≤
      if p < 2 ^ N then (2 * (N : ℝ)) else 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ (1 / (N : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos k)) _
  rw [div_le_iff₀ hpk_pos]
  by_cases hlt : p < 2 ^ N
  · rw [if_pos hlt]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hpow_ge : (1 : ℝ) + (k : ℝ) / (2 * (N : ℝ)) ≤ ((p ^ k : ℕ) : ℝ) ^ (1 / (N : ℝ)) := by
      have h1 : (2 : ℝ) ^ ((k : ℝ) / (N : ℝ)) ≤ ((p ^ k : ℕ) : ℝ) ^ (1 / (N : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le,
          show (k : ℝ) * (1 / (N : ℝ)) = (k : ℝ) / (N : ℝ) by ring]
        exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have h2 : (2 : ℝ) ^ ((k : ℝ) / (N : ℝ)) = Real.exp ((k : ℝ) / (N : ℝ) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have h3 : (1 : ℝ) + (k : ℝ) / (2 * (N : ℝ)) ≤ Real.exp ((k : ℝ) / (N : ℝ) * Real.log 2) := by
        have ha : (1 : ℝ) + (k : ℝ) / (2 * (N : ℝ)) ≤ 1 + (k : ℝ) / (N : ℝ) * Real.log 2 := by
          have : (k : ℝ) / (2 * (N : ℝ)) = (k : ℝ) / (N : ℝ) * (1 / 2) := by ring
          rw [this]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hlog2 (by positivity)) 1
        exact ha.trans (by linarith [Real.add_one_le_exp ((k : ℝ) / (N : ℝ) * Real.log 2)])
      linarith
    have hmul : 2 * (N : ℝ) * (1 + (k : ℝ) / (2 * (N : ℝ))) = 2 * (N : ℝ) + (k : ℝ) := by
      field_simp [hN_pos.ne']
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hstep := mul_le_mul_of_nonneg_left hpow_ge (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
    rw [hmul] at hstep
    push_cast at hstep ⊢
    linarith
  · rw [if_neg hlt]
    push Not at hlt
    have h2_le_p : (2 : ℝ) ≤ (p : ℝ) ^ (1 / (N : ℝ)) := by
      have h1 : ((2 : ℝ) ^ N) ≤ (p : ℝ) := by exact_mod_cast hlt
      have h2 : ((2 : ℝ) ^ N) ^ (1 / (N : ℝ)) ≤ (p : ℝ) ^ (1 / (N : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
      rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_one_div_cancel hN_pos.ne', Real.rpow_one] at h2
      exact h2
    have hpow_k : (2 : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ) ^ (1 / (N : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le,
        mul_comm (k : ℝ) (1 / (N : ℝ)), Real.rpow_mul hp_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) h2_le_p k
    have hk_le_2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.lt_two_pow_self (n := k)
    linarith

private lemma divisors_card_mul_log_le_gen (N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      (2 + Real.log (q : ℝ)) * (q.divisors.card : ℝ) ≤ C * (q : ℝ) ^ (2 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set B : ℕ := 2 ^ N
  refine ⟨((N : ℝ) + 2) * (2 * (N : ℝ)) ^ B, by positivity, fun q hq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog : 2 + Real.log (q : ℝ) ≤ ((N : ℝ) + 2) * (q : ℝ) ^ (1 / (N : ℝ)) := by
    have h1 : Real.log ((q : ℝ) ^ (1 / (N : ℝ))) ≤ (q : ℝ) ^ (1 / (N : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow hq_pos] at h1
    have hmul : Real.log (q : ℝ) ≤ (N : ℝ) * ((q : ℝ) ^ (1 / (N : ℝ)) - 1) := by
      have h' := mul_le_mul_of_nonneg_left h1 hN_pos.le
      have hl : (N : ℝ) * (1 / (N : ℝ) * Real.log (q : ℝ)) = Real.log (q : ℝ) := by
        field_simp [hN_pos.ne']
      linarith
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / (N : ℝ)) := Real.one_le_rpow hq_ge1 (by positivity)
    nlinarith
  have hdiv : (q.divisors.card : ℝ) ≤ (2 * (N : ℝ)) ^ B * (q : ℝ) ^ (1 / (N : ℝ)) := by
    have hprod_q : (q : ℝ) = ∏ p ∈ q.primeFactors, ((p ^ (q.factorization p) : ℕ) : ℝ) := by
      have := Nat.prod_factorization_pow_eq_self (by omega : q ≠ 0)
      rw [← Nat.cast_prod]
      exact_mod_cast this.symm
    have hprod_rpow : (q : ℝ) ^ (1 / (N : ℝ)) =
        ∏ p ∈ q.primeFactors, ((p ^ (q.factorization p) : ℕ) : ℝ) ^ (1 / (N : ℝ)) := by
      conv_lhs => rw [hprod_q]
      exact (Real.finsetProd_rpow q.primeFactors _ (fun p _ ↦ Nat.cast_nonneg _) _).symm
    have hprod_div : (q.divisors.card : ℝ) =
        ∏ p ∈ q.primeFactors, ((q.factorization p + 1 : ℕ) : ℝ) := by
      rw [card_divisors_eq_prod_primeFactors q hq, Nat.cast_prod]
    rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ (1 / (N : ℝ))),
      hprod_div, hprod_rpow, ← Finset.prod_div_distrib]
    calc
      (∏ p ∈ q.primeFactors, ((q.factorization p + 1 : ℕ) : ℝ) /
          ((p ^ (q.factorization p) : ℕ) : ℝ) ^ (1 / (N : ℝ)))
          ≤ ∏ p ∈ q.primeFactors, (if p < B then (2 * (N : ℝ)) else 1) := by
            refine Finset.prod_le_prod (fun p _ ↦ by positivity) fun p hp ↦ ?_
            exact prime_pow_divisors_ratio_le N p (q.factorization p) hN
              (Nat.prime_of_mem_primeFactors hp)
      _ = ∏ _p ∈ q.primeFactors.filter (· < B), (2 * (N : ℝ)) := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      _ = (2 * (N : ℝ)) ^ (q.primeFactors.filter (· < B)).card := by rw [Finset.prod_const]
      _ ≤ (2 * (N : ℝ)) ^ B := by
            have hsub : q.primeFactors.filter (· < B) ⊆ Finset.range B := fun p hp ↦
              Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            have hcard : (q.primeFactors.filter (· < B)).card ≤ B :=
              (Finset.card_le_card hsub).trans (by simp)
            exact pow_le_pow_right₀ (by linarith) hcard
  have hrpow_mul : (q : ℝ) ^ (1 / (N : ℝ)) * (q : ℝ) ^ (1 / (N : ℝ)) = (q : ℝ) ^ (2 / (N : ℝ)) := by
    rw [← Real.rpow_add hq_pos]
    congr 1; ring
  calc
    (2 + Real.log (q : ℝ)) * (q.divisors.card : ℝ)
        ≤ (((N : ℝ) + 2) * (q : ℝ) ^ (1 / (N : ℝ))) * ((2 * (N : ℝ)) ^ B * (q : ℝ) ^ (1 / (N : ℝ))) :=
          mul_le_mul hlog hdiv (Nat.cast_nonneg _) (by positivity)
    _ = (((N : ℝ) + 2) * (2 * (N : ℝ)) ^ B) * ((q : ℝ) ^ (1 / (N : ℝ)) * (q : ℝ) ^ (1 / (N : ℝ))) := by ring
    _ = (((N : ℝ) + 2) * (2 * (N : ℝ)) ^ B) * (q : ℝ) ^ (2 / (N : ℝ)) := by rw [hrpow_mul]

private lemma divisors_card_mul_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      (2 + Real.log (q : ℝ)) * (q.divisors.card : ℝ) ≤ C * (q : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := divisors_card_mul_log_le_gen 2000 (by norm_num)
  refine ⟨C, hC_pos, fun q hq ↦ ?_⟩
  have hexp : (2 / ((2000 : ℕ) : ℝ) : ℝ) = (1 / 1000 : ℝ) := by norm_num
  rw [← hexp]
  exact hC q hq

end KloostermanSub2

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  obtain ⟨C, hC_pos, hC⟩ := KloostermanSub2.divisors_card_mul_log_le
  refine ⟨C, hC_pos, fun q _ d x y _ hxy ↦ ?_⟩
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hfl_diff : ⌊y⌋ - ⌊x⌋ ≤ (q : ℤ) := by
    have h1 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    have h2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have h3 : (⌊y⌋ : ℝ) < (⌊x⌋ : ℝ) + (q : ℝ) + 1 := by linarith
    have h4 : ⌊y⌋ < ⌊x⌋ + (q : ℤ) + 1 := by exact_mod_cast h3
    omega
  have hcomp := KloostermanSub2.incomplete_kloosterman_completion q d ⌊x⌋ ⌊y⌋ hfl_diff
  have hdiv := hC q hq_pos
  have hsqrt_rpow : Real.sqrt (q : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) = (q : ℝ) ^ (1 / 2 + 1 / 1000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_posR]
  calc
    ‖∑ i ∈ Finset.Ioc ⌊x⌋ ⌊y⌋,
        let u : ZMod q := i
        if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0‖
        ≤ (2 + Real.log (q : ℝ)) * (q.divisors.card : ℝ) *
            Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) * Real.sqrt (q : ℝ) := hcomp
    _ ≤ (C * (q : ℝ) ^ (1 / 1000 : ℝ)) *
          Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) * Real.sqrt (q : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
    _ = C * Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) *
          (Real.sqrt (q : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ)) := by ring
    _ = C * Real.sqrt ((q.gcd d.natAbs : ℕ) : ℝ) * (q : ℝ) ^ (1 / 2 + 1 / 1000 : ℝ) := by
          rw [hsqrt_rpow]
