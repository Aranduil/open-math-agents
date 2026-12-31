import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.QExpansion

/-
Shimura's quadratic twist theorem for weight-2 cusp forms on `Γ₀(N)` applied to
modularity of short Weierstrass elliptic curves `y² = x³ + A x + B` over `ℤ`:
given a normalized weight-2 Hecke eigenform `f ∈ S₂(Γ₀(N))` matching the point
counts of a model `W'` `ℚ`-isomorphic to `E_{A,B}`, twisting `f` by the
primitive quadratic Dirichlet character `χ_q` of conductor `D ∈ {8, q, 4q}`
yields a normalized weight-2 Hecke eigenform `g ∈ S₂(Γ₀(D² N))` matching the
point counts of an explicit scaled model of the quadratic twist `E_{q²A, q³B}`.
This resolves `WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H3.R1.H1.R1.H3`.

Author: Xavier Butler (with AI research assistance).
-/

namespace ShimuraQuadTwistSub2

open Complex Matrix Matrix.SpecialLinearGroup ModularForm
open UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups CongruenceSubgroup Real Topology Manifold

/- Section 1: Primitive quadratic character of conductor D ∈ {8, q, 4q} and Gauss sums -/

private structure QuadChar (q : ℕ) where
  D : ℕ
  hD : 0 < D
  χ : ℕ → ℂ
  τ : ℂ
  hτ : τ ≠ 0
  h_one : χ 1 = 1
  h_mul : ∀ m n : ℕ, χ (m * n) = χ m * χ n
  h_per : ∀ m n : ℕ, m % D = n % D → χ m = χ n
  h_coprime_sq : ∀ n : ℕ, n.Coprime D → χ n * χ n = 1
  h_not_coprime : ∀ n : ℕ, ¬ n.Coprime D → χ n = 0
  h_gauss : ∀ n : ℕ,
    (∑ u ∈ Finset.range D, χ u * Complex.exp (2 * π * I * ((n * u : ℕ) : ℂ) / (D : ℂ))) =
      χ n * τ
  h_prime : ∀ p : ℕ, [Fact p.Prime] → p ≠ 2 → p ≠ q → χ p = (legendreSym p (q : ℤ) : ℂ)

private noncomputable def rootOfUnity (D : ℕ) (m : ℕ) : ℂ :=
  Complex.exp (2 * π * I * (m : ℂ) / (D : ℂ))

private lemma rootOfUnity_add (D m n : ℕ) :
    rootOfUnity D (m + n) = rootOfUnity D m * rootOfUnity D n := by
  simp only [rootOfUnity, Nat.cast_add, ← Complex.exp_add]
  congr 1
  ring

private lemma rootOfUnity_mul_eq_pow (D m k : ℕ) :
    rootOfUnity D (m * k) = (rootOfUnity D m) ^ k := by
  simp only [rootOfUnity, Nat.cast_mul, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma rootOfUnity_mod (D : ℕ) (hD : D ≠ 0) (m : ℕ) :
    rootOfUnity D (m % D) = rootOfUnity D m := by
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hdiv : (m : ℂ) = (m % D : ℕ) + (D : ℂ) * (m / D : ℕ) := by
    exact_mod_cast (Nat.mod_add_div m D).symm
  simp only [rootOfUnity]
  rw [hdiv]
  have hsplit : 2 * π * I * (((m % D : ℕ) : ℂ) + (D : ℂ) * ((m / D : ℕ) : ℂ)) / (D : ℂ) =
      2 * π * I * ((m % D : ℕ) : ℂ) / (D : ℂ) + ((m / D : ℕ) : ℂ) * (2 * π * I) := by
    field_simp [hD']
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma rootOfUnity_zero (D : ℕ) : rootOfUnity D 0 = 1 := by
  simp [rootOfUnity]

private lemma rootOfUnity_eq_one_iff (D : ℕ) (hD : 0 < D) (m : ℕ) :
    rootOfUnity D m = 1 ↔ D ∣ m := by
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [rootOfUnity, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (m : ℂ) = (k : ℂ) * (D : ℂ) := by
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : 2 * π * I * (m : ℂ) = (k : ℂ) * (2 * π * I) * (D : ℂ) := by
        rw [← hk]; field_simp [hD']
      have h2 : 2 * π * I * (m : ℂ) = 2 * π * I * ((k : ℂ) * (D : ℂ)) := by
        rw [h1]; ring
      exact mul_left_cancel₀ h2pi h2
    have hkz : (m : ℤ) = k * (D : ℤ) := by exact_mod_cast hk'
    have hdvd : (D : ℤ) ∣ (m : ℤ) := ⟨k, by linarith⟩
    exact Int.natCast_dvd_natCast.mp hdvd
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℤ), ?_⟩
    push_cast
    field_simp [hD']

private lemma sum_rootOfUnity_eq_zero (D : ℕ) (hD : 0 < D) (m : ℕ) (hm : ¬ D ∣ m) :
    (∑ u ∈ Finset.range D, rootOfUnity D (m * u)) = 0 := by
  have hζ : rootOfUnity D m ≠ 1 := by
    rw [ne_eq, rootOfUnity_eq_one_iff D hD m]
    exact hm
  have hsum : (∑ u ∈ Finset.range D, rootOfUnity D (m * u)) =
      ∑ u ∈ Finset.range D, (rootOfUnity D m) ^ u := by
    refine Finset.sum_congr rfl fun u _ => rootOfUnity_mul_eq_pow D m u
  rw [hsum]
  have hgeom := geom_sum_mul (rootOfUnity D m) D
  have hpow : (rootOfUnity D m) ^ D = 1 := by
    rw [← rootOfUnity_mul_eq_pow, rootOfUnity_eq_one_iff D hD]
    exact dvd_mul_left D m
  rw [hpow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ)

/- Character χ₈ mod 8 (for q = 2) -/
private def chi8 (n : ℕ) : ℂ :=
  match n % 8 with
  | 1 => 1
  | 3 => -1
  | 5 => -1
  | 7 => 1
  | _ => 0

private lemma chi8_per (m n : ℕ) (h : m % 8 = n % 8) : chi8 m = chi8 n := by
  simp [chi8, h]

private lemma chi8_mul (m n : ℕ) : chi8 (m * n) = chi8 m * chi8 n := by
  have hm : (m * n) % 8 = ((m % 8) * (n % 8)) % 8 := Nat.mul_mod m n 8
  rw [chi8_per (m * n) ((m % 8) * (n % 8)) hm]
  have ha : m % 8 < 8 := Nat.mod_lt m (by decide)
  have hb : n % 8 < 8 := Nat.mod_lt n (by decide)
  set a := m % 8
  set b := n % 8
  have hcm : chi8 m = chi8 a := chi8_per m a (by simp [a])
  have hcn : chi8 n = chi8 b := chi8_per n b (by simp [b])
  rw [hcm, hcn]
  interval_cases a <;> interval_cases b <;> norm_num [chi8]

private lemma chi8_coprime_sq (n : ℕ) (hn : n.Coprime 8) : chi8 n * chi8 n = 1 := by
  have hodd : n % 2 = 1 := by
    by_contra h
    have hev : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 : 2 ∣ Nat.gcd n 8 := Nat.dvd_gcd hev (by decide)
    rw [hn.gcd_eq_one] at h2
    omega
  have ha : n % 8 < 8 := Nat.mod_lt n (by decide)
  have hmod : (n % 8) % 2 = 1 := by omega
  have hcn : chi8 n = chi8 (n % 8) := chi8_per n (n % 8) (by simp)
  rw [hcn]
  set a := n % 8
  interval_cases a <;> (try omega) <;> norm_num [chi8]

private lemma chi8_not_coprime (n : ℕ) (hn : ¬ n.Coprime 8) : chi8 n = 0 := by
  have hev : n % 2 = 0 := by
    by_contra h
    have hodd : n % 2 = 1 := by omega
    apply hn
    have hcop2 : n.Coprime 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun hd => by omega)
    simpa [show (8 : ℕ) = 2 ^ 3 by decide] using hcop2.pow_right 3
  have ha : n % 8 < 8 := Nat.mod_lt n (by decide)
  have hmod : (n % 8) % 2 = 0 := by omega
  have hcn : chi8 n = chi8 (n % 8) := chi8_per n (n % 8) (by simp)
  rw [hcn]
  set a := n % 8
  interval_cases a <;> (try omega) <;> norm_num [chi8]

private lemma rootOfUnity_8_pow_four : rootOfUnity 8 4 = -1 := by
  have h : 2 * π * I * ((4 : ℕ) : ℂ) / ((8 : ℕ) : ℂ) = π * I := by push_cast; ring
  rw [rootOfUnity, h, Complex.exp_pi_mul_I]

private lemma rootOfUnity_8_pow_two : rootOfUnity 8 2 = I := by
  have h : 2 * π * I * ((2 : ℕ) : ℂ) / ((8 : ℕ) : ℂ) = (π / 2) * I := by push_cast; ring
  rw [rootOfUnity, h, Complex.exp_pi_div_two_mul_I]

private lemma rootOfUnity_8_add_four (k : ℕ) :
    rootOfUnity 8 (k + 4) = -rootOfUnity 8 k := by
  rw [rootOfUnity_add, rootOfUnity_8_pow_four, mul_neg_one]

private noncomputable def tau8 : ℂ :=
  ∑ u ∈ Finset.range 8, chi8 u * rootOfUnity 8 u

private lemma tau8_eq :
    tau8 = 2 * (rootOfUnity 8 1 - rootOfUnity 8 3) := by
  have hsum : tau8 =
      chi8 0 * rootOfUnity 8 0 + chi8 1 * rootOfUnity 8 1 +
      chi8 2 * rootOfUnity 8 2 + chi8 3 * rootOfUnity 8 3 +
      chi8 4 * rootOfUnity 8 4 + chi8 5 * rootOfUnity 8 5 +
      chi8 6 * rootOfUnity 8 6 + chi8 7 * rootOfUnity 8 7 := by
    simp [tau8, Finset.sum_range_succ]
  rw [hsum]
  have h5 : rootOfUnity 8 5 = -rootOfUnity 8 1 := by
    simpa using rootOfUnity_8_add_four 1
  have h7 : rootOfUnity 8 7 = -rootOfUnity 8 3 := by
    simpa using rootOfUnity_8_add_four 3
  simp only [chi8, h5, h7]
  ring

private lemma tau8_ne_zero : tau8 ≠ 0 := by
  rw [tau8_eq]
  intro h0
  have h13 : rootOfUnity 8 1 = rootOfUnity 8 3 := by
    have : rootOfUnity 8 1 - rootOfUnity 8 3 = 0 := by
      exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
    exact sub_eq_zero.mp this
  have h3 : rootOfUnity 8 3 = rootOfUnity 8 1 * rootOfUnity 8 2 := by
    simpa using rootOfUnity_add 8 1 2
  rw [h3, rootOfUnity_8_pow_two] at h13
  have hne : rootOfUnity 8 1 ≠ 0 := Complex.exp_ne_zero _
  have hI : (1 : ℂ) = I := by
    have hmul : rootOfUnity 8 1 * 1 = rootOfUnity 8 1 * I := by simpa using h13
    exact mul_left_cancel₀ hne hmul
  have := congr_arg Complex.re hI
  norm_num at this

private lemma chi8_gauss (n : ℕ) :
    (∑ u ∈ Finset.range 8, chi8 u * Complex.exp (2 * π * I * ((n * u : ℕ) : ℂ) / (8 : ℂ))) =
      chi8 n * tau8 := by
  change (∑ u ∈ Finset.range 8, chi8 u * rootOfUnity 8 (n * u)) = chi8 n * tau8
  have hmod_sum : (∑ u ∈ Finset.range 8, chi8 u * rootOfUnity 8 (n * u)) =
      ∑ u ∈ Finset.range 8, chi8 u * rootOfUnity 8 (((n % 8) * u) % 8) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← rootOfUnity_mod 8 (by decide) (n * u)]
    congr 2
    rw [Nat.mul_mod, Nat.mul_mod (n % 8), Nat.mod_mod]
    simp [Nat.mul_mod]
  rw [hmod_sum, chi8_per n (n % 8) (by simp), tau8_eq]
  have h5 : rootOfUnity 8 5 = -rootOfUnity 8 1 := by simpa using rootOfUnity_8_add_four 1
  have h7 : rootOfUnity 8 7 = -rootOfUnity 8 3 := by simpa using rootOfUnity_8_add_four 3
  have h6 : rootOfUnity 8 6 = -rootOfUnity 8 2 := by simpa using rootOfUnity_8_add_four 2
  set a := n % 8
  have ha : a < 8 := Nat.mod_lt n (by decide)
  interval_cases a <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      chi8, h5, h6, h7, rootOfUnity_8_pow_two] <;>
    ring

private lemma chi8_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    chi8 p = (legendreSym p (2 : ℤ) : ℂ) := by
  rw [legendreSym.at_two hp2]
  have hodd : p % 2 = 1 := Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) |>.resolve_left hp2
  have ha : p % 8 < 8 := Nat.mod_lt p (by decide)
  have hmod : (p % 8) % 2 = 1 := by omega
  have hχ : ZMod.χ₈ (p : ZMod 8) = ZMod.χ₈ ((p % 8 : ℕ) : ZMod 8) := by
    congr 1
    exact (ZMod.natCast_mod p 8).symm
  rw [show (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) from (ZMod.natCast_mod p 8).symm]
  rw [chi8_per p (p % 8) (by simp)]
  set a := p % 8
  interval_cases a <;> (try omega) <;> norm_num [chi8, ZMod.χ₈]

private noncomputable def mkQuadCharTwo : QuadChar 2 where
  D := 8
  hD := by decide
  χ := chi8
  τ := tau8
  hτ := tau8_ne_zero
  h_one := by norm_num [chi8]
  h_mul := chi8_mul
  h_per := chi8_per
  h_coprime_sq := chi8_coprime_sq
  h_not_coprime := chi8_not_coprime
  h_gauss := chi8_gauss
  h_prime := fun p _ hp2 _ => chi8_prime p hp2

/- Character χ₄ mod 4 (for q ≡ 3 mod 4) -/
private def chi4 (n : ℕ) : ℂ :=
  match n % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

private lemma chi4_per (m n : ℕ) (h : m % 4 = n % 4) : chi4 m = chi4 n := by
  simp [chi4, h]

private lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  have hm : (m * n) % 4 = ((m % 4) * (n % 4)) % 4 := Nat.mul_mod m n 4
  rw [chi4_per (m * n) ((m % 4) * (n % 4)) hm]
  have ha : m % 4 < 4 := Nat.mod_lt m (by decide)
  have hb : n % 4 < 4 := Nat.mod_lt n (by decide)
  rw [chi4_per m (m % 4) (by simp), chi4_per n (n % 4) (by simp)]
  set a := m % 4; set b := n % 4
  interval_cases a <;> interval_cases b <;> norm_num [chi4]

private lemma chi4_coprime_sq (n : ℕ) (hn : n.Coprime 4) : chi4 n * chi4 n = 1 := by
  have hodd : n % 2 = 1 := by
    by_contra h
    have hev : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 : 2 ∣ Nat.gcd n 4 := Nat.dvd_gcd hev (by decide)
    rw [hn.gcd_eq_one] at h2
    omega
  have ha : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hmod : (n % 4) % 2 = 1 := by omega
  rw [chi4_per n (n % 4) (by simp)]
  set a := n % 4
  interval_cases a <;> (try omega) <;> norm_num [chi4]

private lemma chi4_not_coprime (n : ℕ) (hn : ¬ n.Coprime 4) : chi4 n = 0 := by
  have hev : n % 2 = 0 := by
    by_contra h
    have hodd : n % 2 = 1 := by omega
    apply hn
    have hcop2 : n.Coprime 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun hd => by omega)
    simpa [show (4 : ℕ) = 2 ^ 2 by decide] using hcop2.pow_right 2
  have ha : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hmod : (n % 4) % 2 = 0 := by omega
  rw [chi4_per n (n % 4) (by simp)]
  set a := n % 4
  interval_cases a <;> (try omega) <;> norm_num [chi4]

private lemma rootOfUnity_4_1 : rootOfUnity 4 1 = I := by
  have h : 2 * π * I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) = (π / 2) * I := by push_cast; ring
  rw [rootOfUnity, h, Complex.exp_pi_div_two_mul_I]

private lemma rootOfUnity_4_2 : rootOfUnity 4 2 = -1 := by
  have h : 2 * π * I * ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) = π * I := by push_cast; ring
  rw [rootOfUnity, h, Complex.exp_pi_mul_I]

private lemma rootOfUnity_4_3 : rootOfUnity 4 3 = -I := by
  rw [show (3 : ℕ) = 1 + 2 by decide, rootOfUnity_add, rootOfUnity_4_1, rootOfUnity_4_2]
  ring

private lemma chi4_gauss (n : ℕ) :
    (∑ u ∈ Finset.range 4, chi4 u * rootOfUnity 4 (n * u)) = chi4 n * (2 * I) := by
  have hmod_sum : (∑ u ∈ Finset.range 4, chi4 u * rootOfUnity 4 (n * u)) =
      ∑ u ∈ Finset.range 4, chi4 u * rootOfUnity 4 (((n % 4) * u) % 4) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← rootOfUnity_mod 4 (by decide) (n * u)]
    congr 2
    rw [Nat.mul_mod, Nat.mul_mod (n % 4), Nat.mod_mod]
    simp [Nat.mul_mod]
  rw [hmod_sum, chi4_per n (n % 4) (by simp)]
  set a := n % 4
  have ha : a < 4 := Nat.mod_lt n (by decide)
  interval_cases a <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      chi4, show 1 * 1 % 4 = 1 by decide, show 1 * 3 % 4 = 3 by decide,
      rootOfUnity_4_1, rootOfUnity_4_3] <;>
    ring

/- Odd prime Legendre character χ_q mod q -/
private def chiOddPrime (q : ℕ) [Fact q.Prime] (n : ℕ) : ℂ :=
  (legendreSym q (n : ℤ) : ℂ)

private lemma chiOddPrime_per (q : ℕ) [Fact q.Prime] (m n : ℕ) (h : m % q = n % q) :
    chiOddPrime q m = chiOddPrime q n := by
  simp only [chiOddPrime]
  congr 1
  have h1 : (m : ℤ) % (q : ℤ) = (n : ℤ) % (q : ℤ) := by exact_mod_cast h
  rw [legendreSym.mod q (m : ℤ), h1, ← legendreSym.mod q (n : ℤ)]

private lemma chiOddPrime_mul (q : ℕ) [Fact q.Prime] (m n : ℕ) :
    chiOddPrime q (m * n) = chiOddPrime q m * chiOddPrime q n := by
  simp only [chiOddPrime, Nat.cast_mul, legendreSym.mul, Int.cast_mul]

private lemma chiOddPrime_coprime_sq (q : ℕ) [Fact q.Prime] (n : ℕ) (hn : n.Coprime q) :
    chiOddPrime q n * chiOddPrime q n = 1 := by
  have hne : (n : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ n := (ZMod.natCast_eq_zero_iff n q).mp h0
    have hq : q ∣ Nat.gcd n q := Nat.dvd_gcd hd dvd_rfl
    rw [hn.gcd_eq_one] at hq
    exact (Fact.out : q.Prime).ne_one (Nat.eq_one_of_dvd_one hq)
  have hsq : legendreSym q (n : ℤ) * legendreSym q (n : ℤ) = 1 := by
    rw [← legendreSym.mul, ← sq]
    rw [legendreSym.eq_one_iff]
    · exact ⟨(n : ZMod q), by push_cast; ring⟩
    · push_cast; exact pow_ne_zero 2 hne
  simp only [chiOddPrime]
  exact_mod_cast hsq

private lemma chiOddPrime_not_coprime (q : ℕ) [Fact q.Prime] (n : ℕ) (hn : ¬ n.Coprime q) :
    chiOddPrime q n = 0 := by
  have hd : q ∣ n := by
    rw [Nat.coprime_comm, (Fact.out : q.Prime).coprime_iff_not_dvd, not_not] at hn
    exact hn
  have h0 : ((n : ℤ) : ZMod q) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff n q).mpr hd
  simp only [chiOddPrime, Int.cast_eq_zero]
  exact (legendreSym.eq_zero_iff q (n : ℤ)).mpr h0

private lemma sum_chiOddPrime_eq_zero (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    (∑ u ∈ Finset.range q, chiOddPrime q u) = 0 := by
  have hq : q.Prime := Fact.out
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by
    rw [ZMod.ringChar_zmod_n q]
    exact hq2)
  set a : ℕ := r.val
  have ha_ne : ((a : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    apply hr
    refine ⟨0, ?_⟩
    have : r = 0 := by simpa [a] using h0
    simp [this]
  have hchi_a : chiOddPrime q a = -1 := by
    have hnsq : ¬ IsSquare ((a : ℤ) : ZMod q) := by simpa [a] using hr
    have hleg : legendreSym q (a : ℤ) = -1 := (legendreSym.eq_neg_one_iff q).mpr hnsq
    simp [chiOddPrime, hleg]
  -- Reindex sum by u ↦ (a * u) % q
  have hbij : (∑ u ∈ Finset.range q, chiOddPrime q ((a * u) % q)) =
      ∑ u ∈ Finset.range q, chiOddPrime q u := by
    refine Finset.sum_bij (fun u _ => (a * u) % q)
      (fun u _ => Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)) ?_ ?_ (fun _ _ => rfl)
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : (a : ZMod q) * (u₁ : ZMod q) = (a : ZMod q) * (u₂ : ZMod q) := by
        have := congr_arg (fun k : ℕ => (k : ZMod q)) heq
        simpa [ZMod.natCast_mod] using this
      have ha' : (a : ZMod q) ≠ 0 := by simpa using ha_ne
      have hu : (u₁ : ZMod q) = (u₂ : ZMod q) := mul_left_cancel₀ ha' h1
      have hlt1 : u₁ < q := Finset.mem_range.mp hu₁
      have hlt2 : u₂ < q := Finset.mem_range.mp hu₂
      have := congr_arg ZMod.val hu
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at this
    · intro v hv
      have ha' : (a : ZMod q) ≠ 0 := by simpa using ha_ne
      let u0 : ZMod q := (a : ZMod q)⁻¹ * (v : ZMod q)
      refine ⟨u0.val, Finset.mem_range.mpr u0.val_lt, ?_⟩
      have hmod : (((a * u0.val) % q : ℕ) : ZMod q) = (v : ZMod q) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
        simpa [u0, a] using mul_inv_cancel_left₀ ha' (v : ZMod q)
      have := congr_arg ZMod.val hmod
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hv)] at this
      exact this
  have hmul_sum : (∑ u ∈ Finset.range q, chiOddPrime q ((a * u) % q)) =
      -(∑ u ∈ Finset.range q, chiOddPrime q u) := by
    calc (∑ u ∈ Finset.range q, chiOddPrime q ((a * u) % q))
        = ∑ u ∈ Finset.range q, chiOddPrime q (a * u) :=
          Finset.sum_congr rfl fun u _ => chiOddPrime_per q _ _ (Nat.mod_mod _ _)
      _ = ∑ u ∈ Finset.range q, chiOddPrime q a * chiOddPrime q u :=
          Finset.sum_congr rfl fun u _ => chiOddPrime_mul q a u
      _ = chiOddPrime q a * ∑ u ∈ Finset.range q, chiOddPrime q u := (Finset.mul_sum ..).symm
      _ = -(∑ u ∈ Finset.range q, chiOddPrime q u) := by rw [hchi_a]; ring
  rw [hbij] at hmul_sum
  have h2s : (2 : ℂ) * ∑ u ∈ Finset.range q, chiOddPrime q u = 0 := by
    have := sub_eq_zero.mpr hmul_sum
    linear_combination this
  exact (mul_eq_zero.mp h2s).resolve_left two_ne_zero

private noncomputable def tauOddPrime (q : ℕ) [Fact q.Prime] : ℂ :=
  ∑ u ∈ Finset.range q, chiOddPrime q u * rootOfUnity q u

private lemma chiOddPrime_gauss (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (n : ℕ) :
    (∑ u ∈ Finset.range q, chiOddPrime q u * rootOfUnity q (n * u)) =
      chiOddPrime q n * tauOddPrime q := by
  have hq : q.Prime := Fact.out
  by_cases hdiv : q ∣ n
  · have hnc : ¬ n.Coprime q := by
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd, not_not]; exact hdiv
    rw [chiOddPrime_not_coprime q n hnc, zero_mul]
    have h1 : ∀ u ∈ Finset.range q, rootOfUnity q (n * u) = 1 := fun u _ =>
      (rootOfUnity_eq_one_iff q hq.pos _).mpr (dvd_mul_of_dvd_left hdiv u)
    calc (∑ u ∈ Finset.range q, chiOddPrime q u * rootOfUnity q (n * u))
        = ∑ u ∈ Finset.range q, chiOddPrime q u := by
          refine Finset.sum_congr rfl fun u hu => by rw [h1 u hu, mul_one]
      _ = 0 := sum_chiOddPrime_eq_zero q hq2
  · have hcop : n.Coprime q := by
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]; exact hdiv
    have hn_ne : (n : ZMod q) ≠ 0 := by
      intro h0; exact hdiv ((ZMod.natCast_eq_zero_iff n q).mp h0)
    have hsq : chiOddPrime q n * chiOddPrime q n = 1 := chiOddPrime_coprime_sq q n hcop
    -- Multiply both sides by chiOddPrime q n
    suffices h : chiOddPrime q n *
        (∑ u ∈ Finset.range q, chiOddPrime q u * rootOfUnity q (n * u)) = tauOddPrime q by
      calc (∑ u ∈ Finset.range q, chiOddPrime q u * rootOfUnity q (n * u))
          = (chiOddPrime q n * chiOddPrime q n) *
              (∑ u ∈ Finset.range q, chiOddPrime q u * rootOfUnity q (n * u)) := by rw [hsq, one_mul]
        _ = chiOddPrime q n * (chiOddPrime q n *
              (∑ u ∈ Finset.range q, chiOddPrime q u * rootOfUnity q (n * u))) := by ring
        _ = chiOddPrime q n * tauOddPrime q := by rw [h]
    rw [Finset.mul_sum]
    have hrew : (∑ u ∈ Finset.range q, chiOddPrime q n * (chiOddPrime q u * rootOfUnity q (n * u))) =
        ∑ u ∈ Finset.range q, chiOddPrime q ((n * u) % q) * rootOfUnity q ((n * u) % q) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_assoc, ← chiOddPrime_mul, chiOddPrime_per q (n * u) ((n * u) % q) (by simp),
          rootOfUnity_mod q hq.ne_zero (n * u)]
    rw [hrew, tauOddPrime]
    refine Finset.sum_bij (fun u _ => (n * u) % q)
      (fun u _ => Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)) ?_ ?_ (fun _ _ => rfl)
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : (n : ZMod q) * (u₁ : ZMod q) = (n : ZMod q) * (u₂ : ZMod q) := by
        have := congr_arg (fun k : ℕ => (k : ZMod q)) heq
        simpa [ZMod.natCast_mod] using this
      have hu : (u₁ : ZMod q) = (u₂ : ZMod q) := mul_left_cancel₀ hn_ne h1
      have := congr_arg ZMod.val hu
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₁),
           ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₂)] at this
    · intro v hv
      let u0 : ZMod q := (n : ZMod q)⁻¹ * (v : ZMod q)
      refine ⟨u0.val, Finset.mem_range.mpr u0.val_lt, ?_⟩
      have hmod : (((n * u0.val) % q : ℕ) : ZMod q) = (v : ZMod q) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
        dsimp [u0]
        rw [mul_inv_cancel_left₀ hn_ne]
      have := congr_arg ZMod.val hmod
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hv)] at this
      exact this

private lemma tauOddPrime_ne_zero (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    tauOddPrime q ≠ 0 := by
  have hq : q.Prime := Fact.out
  intro h0
  -- Sum |G(n, χ_q)|² over n ∈ range q = q * (q - 1), but G(n, χ_q) = χ_q(n) * τ = 0!
  have hzero : ∀ n : ℕ, (∑ u ∈ Finset.range q, chiOddPrime q u * rootOfUnity q (n * u)) = 0 := by
    intro n
    rw [chiOddPrime_gauss q hq2 n, h0, mul_zero]
  -- Compute ∑_{n < q} (∑_{u < q} χ(u) e(n*u)) * (∑_{v < q} χ(v) e(n*(q - v))) = 0
  have hLHS : (∑ n ∈ Finset.range q,
      (∑ u ∈ Finset.range q, chiOddPrime q u * rootOfUnity q (n * u)) *
      (∑ v ∈ Finset.range q, chiOddPrime q v * rootOfUnity q (n * (q - v)))) = 0 := by
    refine Finset.sum_eq_zero fun n _ => by rw [hzero n, zero_mul]
  -- Swap sums: ∑_{u, v} χ(u) χ(v) ∑_n e(n * (u + q - v))
  have hswap : (∑ n ∈ Finset.range q,
      (∑ u ∈ Finset.range q, chiOddPrime q u * rootOfUnity q (n * u)) *
      (∑ v ∈ Finset.range q, chiOddPrime q v * rootOfUnity q (n * (q - v)))) =
      ∑ u ∈ Finset.range q, ∑ v ∈ Finset.range q,
        chiOddPrime q u * chiOddPrime q v *
          (∑ n ∈ Finset.range q, rootOfUnity q ((u + (q - v)) * n)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    have hmul_e : rootOfUnity q (n * u) * rootOfUnity q (n * (q - v)) =
        rootOfUnity q ((u + (q - v)) * n) := by
      rw [← rootOfUnity_add]; congr 1; ring
    calc chiOddPrime q u * rootOfUnity q (n * u) *
          (chiOddPrime q v * rootOfUnity q (n * (q - v)))
        = chiOddPrime q u * chiOddPrime q v *
          (rootOfUnity q (n * u) * rootOfUnity q (n * (q - v))) := by ring
      _ = _ := by rw [hmul_e]
  rw [hswap] at hLHS
  -- Inner sum is q if u = v, else 0 (since u, v < q)
  have hinner : ∀ u ∈ Finset.range q, ∀ v ∈ Finset.range q,
      (∑ n ∈ Finset.range q, rootOfUnity q ((u + (q - v)) * n)) =
        if u = v then (q : ℂ) else 0 := by
    intro u hu v hv
    have hu' : u < q := Finset.mem_range.mp hu
    have hv' : v < q := Finset.mem_range.mp hv
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl]
      have h1 : ∀ n ∈ Finset.range q, rootOfUnity q ((u + (q - u)) * n) = 1 := fun n _ => by
        rw [Nat.add_sub_of_le hu'.le, rootOfUnity_eq_one_iff q hq.pos]
        exact dvd_mul_right q n
      rw [Finset.sum_congr rfl h1]
      simp
    · rw [if_neg huv]
      refine sum_rootOfUnity_eq_zero q hq.pos (u + (q - v)) ?_
      intro hd
      have hpos : 0 < u + (q - v) := by omega
      have hlt : u + (q - v) < 2 * q := by omega
      rcases hd with ⟨k, hk⟩
      have hk_eq : k = 1 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · omega
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          by_contra hk1'
          have hk2 : 2 ≤ k := by omega
          have : 2 * q ≤ q * k := by nlinarith
          omega
      subst hk_eq; omega
  have heval : (∑ u ∈ Finset.range q, ∑ v ∈ Finset.range q,
      chiOddPrime q u * chiOddPrime q v *
        (∑ n ∈ Finset.range q, rootOfUnity q ((u + (q - v)) * n))) =
      ((q : ℂ) * ((q - 1 : ℕ) : ℂ)) := by
    have h1 : (∑ u ∈ Finset.range q, ∑ v ∈ Finset.range q,
        chiOddPrime q u * chiOddPrime q v *
          (∑ n ∈ Finset.range q, rootOfUnity q ((u + (q - v)) * n))) =
        ∑ u ∈ Finset.range q, chiOddPrime q u * chiOddPrime q u * (q : ℂ) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      calc (∑ v ∈ Finset.range q, chiOddPrime q u * chiOddPrime q v *
            (∑ n ∈ Finset.range q, rootOfUnity q ((u + (q - v)) * n)))
          = ∑ v ∈ Finset.range q, if u = v then chiOddPrime q u * chiOddPrime q v * (q : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun v hv => by rw [hinner u hu v hv]; split_ifs <;> ring
        _ = chiOddPrime q u * chiOddPrime q u * (q : ℂ) := by simp [hu]
    rw [h1, ← Finset.sum_mul, mul_comm]
    congr 1
    have hsplit : (∑ u ∈ Finset.range q, chiOddPrime q u * chiOddPrime q u) =
        chiOddPrime q 0 * chiOddPrime q 0 +
          ∑ u ∈ Finset.Ico 1 q, chiOddPrime q u * chiOddPrime q u := by
      have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
        have hqpos : 0 < q := hq.pos
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
    rw [hsplit]
    have h0' : chiOddPrime q 0 = 0 := by simp [chiOddPrime]
    have hones : ∀ u ∈ Finset.Ico 1 q, chiOddPrime q u * chiOddPrime q u = 1 := by
      intro u hu
      have hu1 : 1 ≤ u ∧ u < q := Finset.mem_Ico.mp hu
      refine chiOddPrime_coprime_sq q u ?_
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt hu1.1 hu1.2
    rw [h0', zero_mul, zero_add, Finset.sum_congr rfl hones]
    simp
  rw [heval] at hLHS
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq2' : 2 ≤ q := hq.two_le
  have hqm1 : ((q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hq0 hqm1 hLHS

private noncomputable def mkQuadCharOneMod4 (q : ℕ) [Fact q.Prime] (hq1 : q % 4 = 1) :
    QuadChar q where
  D := q
  hD := (Fact.out : q.Prime).pos
  χ := chiOddPrime q
  τ := tauOddPrime q
  hτ := tauOddPrime_ne_zero q (by omega)
  h_one := by simp [chiOddPrime, legendreSym.at_one]
  h_mul := chiOddPrime_mul q
  h_per := chiOddPrime_per q
  h_coprime_sq := chiOddPrime_coprime_sq q
  h_not_coprime := chiOddPrime_not_coprime q
  h_gauss := fun n => chiOddPrime_gauss q (by omega) n
  h_prime := fun p _ hp2 hpq => by
    simp only [chiOddPrime]
    congr 1
    exact (legendreSym.quadratic_reciprocity_one_mod_four hq1 hp2).symm

/- Product character χ₄ · χ_q mod (4 * q) for q ≡ 3 mod 4 -/
private def chi4q (q : ℕ) [Fact q.Prime] (n : ℕ) : ℂ :=
  chi4 n * chiOddPrime q n

private lemma chi4q_gauss (q : ℕ) [Fact q.Prime] (hq3 : q % 4 = 3) (n : ℕ) :
    (∑ u ∈ Finset.range (4 * q), chi4q q u * rootOfUnity (4 * q) (n * u)) =
      chi4q q n * (-(2 * I) * tauOddPrime q) := by
  have hq : q.Prime := Fact.out
  have hq_pos : 0 < q := hq.pos
  have hq2 : q ≠ 2 := by omega
  have hcop4q : Nat.Coprime 4 q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro hd
    have hle : q ≤ 4 := Nat.le_of_dvd (by decide) hd
    have h2le : 2 ≤ q := hq.two_le
    have hqeq3 : q = 3 := by omega
    subst hqeq3
    exact absurd hd (by decide)
  -- Bijection (Finset.range 4 ×ˢ Finset.range q) → Finset.range (4 * q): (a, b) ↦ (q * a + 4 * b) % (4 * q)
  have hsum_eq : (∑ u ∈ Finset.range (4 * q), chi4q q u * rootOfUnity (4 * q) (n * u)) =
      ∑ p ∈ Finset.range 4 ×ˢ Finset.range q,
        chi4q q ((q * p.1 + 4 * p.2) % (4 * q)) *
          rootOfUnity (4 * q) (n * ((q * p.1 + 4 * p.2) % (4 * q))) := by
    refine (Finset.sum_bij (fun (p : ℕ × ℕ) _ => (q * p.1 + 4 * p.2) % (4 * q))
      (fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))) ?_ ?_ (fun _ _ => rfl)).symm
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
      have hmod4 : (q * p₁.1) % 4 = (q * p₂.1) % 4 := by
        have h1 := congr_arg (· % 4) heq
        have hd4 : 4 ∣ 4 * q := dvd_mul_right 4 q
        rw [Nat.mod_mod_of_dvd _ hd4, Nat.mod_mod_of_dvd _ hd4] at h1
        simpa [Nat.add_mul_mod_self_left] using h1
      have hmodq : (4 * p₁.2) % q = (4 * p₂.2) % q := by
        have h1 := congr_arg (· % q) heq
        have hdq : q ∣ 4 * q := dvd_mul_left q 4
        rw [Nat.mod_mod_of_dvd _ hdq, Nat.mod_mod_of_dvd _ hdq] at h1
        simpa [Nat.mul_add_mod] using h1
      have h1 : p₁.1 = p₂.1 := by
        have ha1' : p₁.1 < 4 := Finset.mem_range.mp ha₁
        have ha2' : p₂.1 < 4 := Finset.mem_range.mp ha₂
        have : (q % 4 * p₁.1) % 4 = (q % 4 * p₂.1) % 4 := by
          simpa [Nat.mul_mod] using hmod4
        rw [hq3] at this; omega
      have h2 : p₁.2 = p₂.2 := by
        have h4z : (4 : ZMod q) ≠ 0 := by
          intro h0; exact (hq.coprime_iff_not_dvd.mp hcop4q.symm) ((ZMod.natCast_eq_zero_iff 4 q).mp h0)
        have heq_z : (4 : ZMod q) * (p₁.2 : ZMod q) = (4 : ZMod q) * (p₂.2 : ZMod q) := by
          have := congr_arg (fun k : ℕ => (k : ZMod q)) hmodq
          simpa [ZMod.natCast_mod] using this
        have hv := congr_arg ZMod.val (mul_left_cancel₀ h4z heq_z)
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hb₁),
             ZMod.val_natCast_of_lt (Finset.mem_range.mp hb₂)] at hv
      exact Prod.ext h1 h2
    · intro u hu
      have h4z : (4 : ZMod q) ≠ 0 := by
        intro h0; exact (hq.coprime_iff_not_dvd.mp hcop4q.symm) ((ZMod.natCast_eq_zero_iff 4 q).mp h0)
      let a : ℕ := (3 * u) % 4
      let b0 : ZMod q := (4 : ZMod q)⁻¹ * (u : ZMod q)
      let b : ℕ := b0.val
      refine ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
        Finset.mem_range.mpr b0.val_lt⟩, ?_⟩
      have h4 : (q * a + 4 * b) ≡ u [MOD 4] := by
        change (q * a + 4 * b) % 4 = u % 4
        have hstep : (q * a + 4 * b) % 4 = ((q % 4) * ((3 * u) % 4)) % 4 := by
          rw [Nat.add_mul_mod_self_left, Nat.mul_mod]
          dsimp [a]
          rw [Nat.mod_mod]
        rw [hstep, hq3]
        omega
      have hq_mod : (q * a + 4 * b) ≡ u [MOD q] := by
        change (q * a + 4 * b) % q = u % q
        have hqz : ((q * a + 4 * b : ℕ) : ZMod q) = (u : ZMod q) := by
          push_cast
          have hb' : (b : ZMod q) = b0 := ZMod.natCast_zmod_val b0
          rw [hb', ZMod.natCast_self, zero_mul, zero_add]
          dsimp [b0]
          rw [mul_inv_cancel_left₀ h4z]
        have hval := congr_arg ZMod.val hqz
        rw [ZMod.val_natCast, ZMod.val_natCast] at hval
        exact hval
      have h4q : (q * a + 4 * b) ≡ u [MOD 4 * q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop4q).mp ⟨h4, hq_mod⟩
      change (q * a + 4 * b) % (4 * q) = u % (4 * q) at h4q
      rw [h4q, Nat.mod_eq_of_lt (Finset.mem_range.mp hu)]
  rw [hsum_eq, Finset.sum_product]
  have hchi4q_split : ∀ a b : ℕ,
      chi4q q ((q * a + 4 * b) % (4 * q)) = -(chi4 a * chiOddPrime q b) := by
    intro a b
    have h4 : ((q * a + 4 * b) % (4 * q)) % 4 = (q * a) % 4 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 4 q), Nat.add_mul_mod_self_left]
    have hqm : ((q * a + 4 * b) % (4 * q)) % q = (4 * b) % q := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q 4), Nat.mul_add_mod]
    have hq4 : chi4 q = -1 := by simp [chi4, hq3]
    have h4q' : chiOddPrime q 4 = 1 := by
      simp only [chiOddPrime]
      have h4z : ((4 : ℤ) : ZMod q) ≠ 0 := by
        intro h0; exact (hq.coprime_iff_not_dvd.mp hcop4q.symm) ((ZMod.natCast_eq_zero_iff 4 q).mp (by simpa using h0))
      have hleg : legendreSym q (4 : ℤ) = 1 :=
        (legendreSym.eq_one_iff q h4z).mpr ⟨2, by norm_num⟩
      simp [hleg]
    simp only [chi4q]
    rw [chi4_per _ _ h4, chiOddPrime_per q _ _ hqm, chi4_mul, chiOddPrime_mul, hq4, h4q']
    ring
  have hroot_split : ∀ a b : ℕ,
      rootOfUnity (4 * q) (n * ((q * a + 4 * b) % (4 * q))) =
        rootOfUnity 4 (n * a) * rootOfUnity q (n * b) := by
    intro a b
    have h4q0 : 4 * q ≠ 0 := by positivity
    rw [← rootOfUnity_mod (4 * q) h4q0 (n * ((q * a + 4 * b) % (4 * q)))]
    have hmod_eq : (n * ((q * a + 4 * b) % (4 * q))) % (4 * q) = (n * (q * a + 4 * b)) % (4 * q) := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod_eq, rootOfUnity_mod (4 * q) h4q0]
    simp only [rootOfUnity, ← Complex.exp_add]
    congr 1
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    push_cast
    field_simp [hq0]
  calc (∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range q,
        chi4q q ((q * a + 4 * b) % (4 * q)) *
          rootOfUnity (4 * q) (n * ((q * a + 4 * b) % (4 * q))))
      = ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range q,
          (-(chi4 a * rootOfUnity 4 (n * a))) * (chiOddPrime q b * rootOfUnity q (n * b)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hchi4q_split a b, hroot_split a b]; ring
    _ = (∑ a ∈ Finset.range 4, -(chi4 a * rootOfUnity 4 (n * a))) *
          (∑ b ∈ Finset.range q, chiOddPrime q b * rootOfUnity q (n * b)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (-(∑ a ∈ Finset.range 4, chi4 a * rootOfUnity 4 (n * a))) *
          (∑ b ∈ Finset.range q, chiOddPrime q b * rootOfUnity q (n * b)) := by
        rw [Finset.sum_neg_distrib]
    _ = (-(chi4 n * (2 * I))) * (chiOddPrime q n * tauOddPrime q) := by
        rw [chi4_gauss n, chiOddPrime_gauss q hq2 n]
    _ = chi4q q n * (-(2 * I) * tauOddPrime q) := by simp only [chi4q]; ring

private noncomputable def mkQuadCharThreeMod4 (q : ℕ) [Fact q.Prime] (hq3 : q % 4 = 3) :
    QuadChar q where
  D := 4 * q
  hD := by have := (Fact.out : q.Prime).pos; positivity
  χ := chi4q q
  τ := -(2 * I) * tauOddPrime q
  hτ := mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    (tauOddPrime_ne_zero q (by omega))
  h_one := by simp [chi4q, chi4, chiOddPrime, legendreSym.at_one]
  h_mul := fun m n => by simp only [chi4q, chi4_mul, chiOddPrime_mul]; ring
  h_per := fun m n h => by
    simp only [chi4q]
    have h4 : m % 4 = n % 4 := by
      have := congr_arg (· % 4) h
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right 4 q),
           Nat.mod_mod_of_dvd _ (dvd_mul_right 4 q)] at this
    have hqm : m % q = n % q := by
      have := congr_arg (· % q) h
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left q 4),
           Nat.mod_mod_of_dvd _ (dvd_mul_left q 4)] at this
    rw [chi4_per m n h4, chiOddPrime_per q m n hqm]
  h_coprime_sq := fun n hn => by
    have h4 : n.Coprime 4 := hn.coprime_dvd_right (dvd_mul_right 4 q)
    have hqm : n.Coprime q := hn.coprime_dvd_right (dvd_mul_left q 4)
    simp only [chi4q]
    calc chi4 n * chiOddPrime q n * (chi4 n * chiOddPrime q n)
        = (chi4 n * chi4 n) * (chiOddPrime q n * chiOddPrime q n) := by ring
      _ = 1 * 1 := by rw [chi4_coprime_sq n h4, chiOddPrime_coprime_sq q n hqm]
      _ = 1 := one_mul 1
  h_not_coprime := fun n hn => by
    simp only [chi4q]
    by_cases h4 : n.Coprime 4
    · have hqm : ¬ n.Coprime q := fun hq' => hn (h4.mul_right hq')
      rw [chiOddPrime_not_coprime q n hqm, mul_zero]
    · rw [chi4_not_coprime n h4, zero_mul]
  h_gauss := fun n => chi4q_gauss q hq3 n
  h_prime := fun p _ hp2 hpq => by
    have hp : p.Prime := Fact.out
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    simp only [chi4q, chiOddPrime]
    rcases hmod4 with hp1 | hp3
    · have hc4 : chi4 p = 1 := by simp [chi4, hp1]
      rw [hc4, one_mul]
      exact_mod_cast (legendreSym.quadratic_reciprocity_one_mod_four hp1 (by omega : q ≠ 2))
    · have hc4 : chi4 p = -1 := by simp [chi4, hp3]
      rw [hc4]
      have hqr : legendreSym q (p : ℤ) = -legendreSym p (q : ℤ) :=
        legendreSym.quadratic_reciprocity_three_mod_four hp3 hq3
      rw [hqr]
      push_cast
      ring

private noncomputable def mkQuadChar (q : ℕ) (hq : q.Prime) : QuadChar q :=
  haveI : Fact q.Prime := ⟨hq⟩
  if h2 : q = 2 then h2 ▸ mkQuadCharTwo
  else if h1 : q % 4 = 1 then mkQuadCharOneMod4 q h1
  else mkQuadCharThreeMod4 q (by
    have hodd := hq.eq_two_or_odd.resolve_left h2
    omega)

/- Section 2: Shimura quadratic twist of a weight-2 cusp form on Γ₀(N) -/

private noncomputable def shiftGL (r : ℝ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.upperRightHom r

private lemma shiftGL_det (r : ℝ) : (shiftGL r).det = 1 := by
  ext
  simp [shiftGL, GeneralLinearGroup.upperRightHom, Matrix.det_fin_two]

private lemma shiftGL_det_pos (r : ℝ) : 0 < (shiftGL r).det.val := by
  rw [shiftGL_det]; norm_num

private lemma shiftGL_smul_eq (r : ℝ) (τ : ℍ) :
    ((shiftGL r • τ : ℍ) : ℂ) = (τ : ℂ) + (r : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (shiftGL_det_pos r)]
  simp [shiftGL, GeneralLinearGroup.upperRightHom, UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma slash_shiftGL_apply (f : ℍ → ℂ) (k : ℤ) (r : ℝ) (τ : ℍ) :
    (f ∣[k] shiftGL r) τ = f (shiftGL r • τ) := by
  have hpos : 0 < (shiftGL r).det.val := shiftGL_det_pos r
  have hdet : (shiftGL r).det.val = 1 := by simp [shiftGL_det]
  have hden : UpperHalfPlane.denom (shiftGL r) τ = 1 := by
    simp [UpperHalfPlane.denom, shiftGL, GeneralLinearGroup.upperRightHom]
  have hσ : ∀ z : ℂ, UpperHalfPlane.σ (shiftGL r) z = z := fun z => by
    have hpos' : 0 < ((shiftGL r : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := hpos
    simp [UpperHalfPlane.σ, hpos']
  simp [ModularForm.slash_def, hσ, hdet, hden]

private lemma smul_slash_of_det_pos (c : ℂ) (f : ℍ → ℂ) (k : ℤ) (g : GL (Fin 2) ℝ)
    (hg : 0 < g.det.val) : (c • f) ∣[k] g = c • (f ∣[k] g) := by
  have hg' : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := hg
  have hσ : ∀ z : ℂ, UpperHalfPlane.σ g z = z := fun z => by simp [UpperHalfPlane.σ, hg']
  ext τ
  simp only [ModularForm.slash_def, Pi.smul_apply, smul_eq_mul, hσ, mul_assoc]

private lemma isZeroAt_smul (c : OnePoint ℝ) (a : ℂ) (f : ℍ → ℂ) (k : ℤ)
    (hf : c.IsZeroAt f k) : c.IsZeroAt (a • f) k := by
  intro g hg
  have h1 := hf g hg
  rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter] at h1 ⊢
  have hfn : ((a • f) ∣[k] g) = fun τ => UpperHalfPlane.σ g a * (f ∣[k] g) τ := by
    ext τ
    simp only [ModularForm.slash_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  rw [hfn]
  simpa [mul_zero] using h1.const_mul (UpperHalfPlane.σ g a)

private lemma isZeroAt_sum {ι : Type*} (s : Finset ι) (c : OnePoint ℝ) (F : ι → ℍ → ℂ) (k : ℤ)
    (hF : ∀ i ∈ s, c.IsZeroAt (F i) k) : c.IsZeroAt (∑ i ∈ s, F i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g _
    rw [Finset.sum_empty, SlashAction.zero_slash]
    exact tendsto_const_nhds
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

private lemma shiftGL_smul_isCusp_SL2Z (q : ℚ) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    IsCusp (shiftGL (q : ℝ) • c) 𝒮ℒ := by
  rw [isCusp_SL2Z_iff] at hc ⊢
  rcases hc with ⟨c₀, rfl⟩
  refine ⟨GeneralLinearGroup.upperRightHom q • c₀, ?_⟩
  have hmap : GeneralLinearGroup.map (Rat.castHom ℝ) (GeneralLinearGroup.upperRightHom q) =
      shiftGL (q : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shiftGL, GeneralLinearGroup.upperRightHom]
  have hsmul := OnePoint.map_smul (Rat.castHom ℝ) (GeneralLinearGroup.upperRightHom q) c₀
  rw [hmap] at hsmul
  simpa [Rat.coe_castHom] using hsmul

private lemma mdifferentiable_const_smul (a : ℂ) {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (a • f) := by
  change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => a * f τ)
  exact mdifferentiable_const.mul hf

private lemma mdifferentiable_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F i)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ => (0 : ℂ))
    exact mdifferentiable_const
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

private lemma gamma0_conjugate_shift {D N : ℕ} (hD : 0 < D)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 (D ^ 2 * N))
    (u : ℕ) :
    ∃ v ∈ Finset.range D,
      ((v : ℤ) : ZMod D) = ((γ 1 1 : ℤ) : ZMod D) ^ 2 * ((u : ℤ) : ZMod D) ∧
      ∃ γ' ∈ CongruenceSubgroup.Gamma0 N,
        shiftGL ((u : ℝ) / (D : ℝ)) * mapGL ℝ γ =
          mapGL ℝ γ' * shiftGL ((v : ℝ) / (D : ℝ)) := by
  have : NeZero D := ⟨hD.ne'⟩
  have hc_dvd : ((D ^ 2 * N : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (D ^ 2 * N)).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
  have hD_dvd_c : (D : ℤ) ∣ γ 1 0 :=
    dvd_trans (by exact_mod_cast dvd_mul_of_dvd_left (dvd_pow_self D (by decide : 2 ≠ 0)) N) hc_dvd
  have hD2_dvd_c : ((D : ℤ) ^ 2) ∣ γ 1 0 :=
    dvd_trans (by exact_mod_cast dvd_mul_right (D ^ 2) N) hc_dvd
  have hN_dvd_c : (N : ℤ) ∣ γ 1 0 :=
    dvd_trans (by exact_mod_cast dvd_mul_left N (D ^ 2)) hc_dvd
  let vz : ZMod D := ((γ 1 1 : ℤ) : ZMod D) ^ 2 * ((u : ℤ) : ZMod D)
  let v : ℕ := vz.val
  have hv_lt : v < D := vz.val_lt
  have hv_zmod : ((v : ℤ) : ZMod D) = ((γ 1 1 : ℤ) : ZMod D) ^ 2 * ((u : ℤ) : ZMod D) := by
    simp [v, vz]
  -- Check ad ≡ 1 (mod D)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.property
    rwa [Matrix.det_fin_two] at h
  have had_mod : ((γ 0 0 : ℤ) : ZMod D) * ((γ 1 1 : ℤ) : ZMod D) = 1 := by
    have hc0 : ((γ 1 0 : ℤ) : ZMod D) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mpr hD_dvd_c
    have := congr_arg (Int.cast : ℤ → ZMod D) hdet
    simpa [hc0] using this
  -- Show D ∣ (γ 1 1 * u - γ 0 0 * v)
  have hD_dvd_num : (D : ℤ) ∣ (γ 1 1 * (u : ℤ) - γ 0 0 * (v : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hv_nat : (v : ZMod D) = ((γ 1 1 : ℤ) : ZMod D) ^ 2 * (u : ZMod D) := by
      simpa using hv_zmod
    push_cast
    rw [hv_nat]
    calc ((γ 1 1 : ℤ) : ZMod D) * (u : ZMod D) -
          ((γ 0 0 : ℤ) : ZMod D) * (((γ 1 1 : ℤ) : ZMod D) ^ 2 * (u : ZMod D))
        = ((γ 1 1 : ℤ) : ZMod D) * (u : ZMod D) -
          (((γ 0 0 : ℤ) : ZMod D) * ((γ 1 1 : ℤ) : ZMod D)) *
            ((γ 1 1 : ℤ) : ZMod D) * (u : ZMod D) := by ring
      _ = 0 := by rw [had_mod]; ring
  rcases hD_dvd_c with ⟨c1, hc1⟩
  rcases hD2_dvd_c with ⟨c2, hc2⟩
  rcases hD_dvd_num with ⟨k, hk⟩
  let m00 : ℤ := γ 0 0 + c1 * (u : ℤ)
  let m01 : ℤ := γ 0 1 + k - c2 * (u : ℤ) * (v : ℤ)
  let m10 : ℤ := γ 1 0
  let m11 : ℤ := γ 1 1 - c1 * (v : ℤ)
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hM_real : (!![m00, m01; m10, m11] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) =
      (shiftGL ((u : ℝ) / (D : ℝ)) * mapGL ℝ γ * (shiftGL ((v : ℝ) / (D : ℝ)))⁻¹).1 := by
    have hc1R : (γ 1 0 : ℝ) = (D : ℝ) * (c1 : ℝ) := by exact_mod_cast hc1
    have hc2R : (γ 1 0 : ℝ) = (D : ℝ) ^ 2 * (c2 : ℝ) := by exact_mod_cast hc2
    have hkR : (γ 1 1 : ℝ) * (u : ℝ) - (γ 0 0 : ℝ) * (v : ℝ) = (D : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    have hinv : ((shiftGL ((v : ℝ) / (D : ℝ)))⁻¹).1 =
        (!![1, -((v : ℝ) / (D : ℝ)); 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h1 : (shiftGL ((v : ℝ) / (D : ℝ)))⁻¹ = shiftGL (-((v : ℝ) / (D : ℝ))) := by
        apply inv_eq_of_mul_eq_one_right
        apply Units.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [shiftGL, GeneralLinearGroup.upperRightHom, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h1]; rfl
    have hsh : (shiftGL ((u : ℝ) / (D : ℝ))).1 =
        (!![1, (u : ℝ) / (D : ℝ); 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.map_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        hsh, hinv, mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, m00, m01, m10, m11]
    · rw [hc1R]; field_simp [hDR]
    · have h1 : (γ 0 1 : ℝ) + (k : ℝ) - (c2 : ℝ) * (u : ℝ) * (v : ℝ) =
          (γ 0 1 : ℝ) + ((γ 1 1 : ℝ) * (u : ℝ) - (γ 0 0 : ℝ) * (v : ℝ)) / (D : ℝ) -
            (γ 1 0 : ℝ) * (u : ℝ) * (v : ℝ) / (D : ℝ) ^ 2 := by
        rw [hkR, hc2R]; field_simp [hDR]
      rw [h1]; field_simp [hDR]; ring
    · rw [hc1R]; field_simp [hDR]; ring
  have hdet_M : (!![m00, m01; m10, m11] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    have hdetR : ((!![m00, m01; m10, m11] : Matrix (Fin 2) (Fin 2) ℤ).det : ℝ) = 1 := by
      have h1 := congr_arg Matrix.det hM_real
      have h2 : ((!![m00, m01; m10, m11] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).det =
          ((!![m00, m01; m10, m11] : Matrix (Fin 2) (Fin 2) ℤ).det : ℝ) := by
        simp [Matrix.det_fin_two]
      rw [h2] at h1
      have h3 : ((shiftGL ((u : ℝ) / (D : ℝ)) * mapGL ℝ γ * (shiftGL ((v : ℝ) / (D : ℝ)))⁻¹).1).det = 1 := by
        change (shiftGL ((u : ℝ) / (D : ℝ)) * mapGL ℝ γ * (shiftGL ((v : ℝ) / (D : ℝ)))⁻¹).det.val = 1
        simp [shiftGL_det]
      exact h1.trans h3
    exact_mod_cast hdetR
  let γ' : SL(2, ℤ) := ⟨!![m00, m01; m10, m11], hdet_M⟩
  have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hN_dvd_c
  refine ⟨v, Finset.mem_range.mpr hv_lt, hv_zmod, γ', hγ'_mem, ?_⟩
  have hprod : mapGL ℝ γ' =
      shiftGL ((u : ℝ) / (D : ℝ)) * mapGL ℝ γ * (shiftGL ((v : ℝ) / (D : ℝ)))⁻¹ := by
    apply Units.ext
    change (!![m00, m01; m10, m11] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) = _
    exact hM_real
  rw [hprod, mul_assoc, inv_mul_cancel, mul_one]

private noncomputable def shimuraTwistFun {q : ℕ} (Q : QuadChar q) {N : ℕ}
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) : ℍ → ℂ :=
  Q.τ⁻¹ • ∑ u ∈ Finset.range Q.D, Q.χ u • ((f : ℍ → ℂ) ∣[(2 : ℤ)] shiftGL ((u : ℝ) / (Q.D : ℝ)))

private noncomputable def shimuraTwist {q : ℕ} (Q : QuadChar q) {N : ℕ} (hN : 0 < N)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    CuspForm (CongruenceSubgroup.Gamma0 (Q.D ^ 2 * N)) 2 where
  toFun := shimuraTwistFun Q f
  slash_action_eq' := by
    intro g hg
    rcases hg with ⟨γ, hγ, rfl⟩
    have hdet_pos : 0 < (mapGL ℝ γ).det.val := by simp
    have hD : 0 < Q.D := Q.hD
    have : NeZero Q.D := ⟨hD.ne'⟩
    -- Check d = γ 1 1 is coprime to Q.D
    have hc_dvd : ((Q.D ^ 2 * N : ℕ) : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (Q.D ^ 2 * N)).mp
        (CongruenceSubgroup.Gamma0_mem.mp hγ)
    have hD_dvd_c : (Q.D : ℤ) ∣ γ 1 0 :=
      dvd_trans (by exact_mod_cast dvd_mul_of_dvd_left (dvd_pow_self Q.D (by decide : 2 ≠ 0)) N)
        hc_dvd
    have had_mod : ((γ 0 0 : ℤ) : ZMod Q.D) * ((γ 1 1 : ℤ) : ZMod Q.D) = 1 := by
      have hc0 : ((γ 1 0 : ℤ) : ZMod Q.D) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q.D).mpr hD_dvd_c
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have h := γ.property; rwa [Matrix.det_fin_two] at h
      have := congr_arg (Int.cast : ℤ → ZMod Q.D) hdet
      simpa [hc0] using this
    let dNat : ℕ := ((γ 1 1 : ℤ) : ZMod Q.D).val
    have hd_cop : dNat.Coprime Q.D := by
      rw [← ZMod.isUnit_iff_coprime, isUnit_iff_exists_inv]
      exact ⟨((γ 0 0 : ℤ) : ZMod Q.D), by simpa [dNat, mul_comm] using had_mod⟩
    have hd_sq : Q.χ dNat * Q.χ dNat = 1 := Q.h_coprime_sq dNat hd_cop
    -- Push slash inside scalar & sum
    simp only [shimuraTwistFun]
    rw [smul_slash_of_det_pos _ _ 2 _ hdet_pos, SlashAction.sum_slash]
    congr 1
    have hterm : ∀ u ∈ Finset.range Q.D,
        (Q.χ u • ((f : ℍ → ℂ) ∣[(2 : ℤ)] shiftGL ((u : ℝ) / (Q.D : ℝ)))) ∣[(2 : ℤ)] mapGL ℝ γ =
        Q.χ (((dNat * dNat * u) % Q.D)) •
          ((f : ℍ → ℂ) ∣[(2 : ℤ)] shiftGL ((((dNat * dNat * u) % Q.D : ℕ) : ℝ) / (Q.D : ℝ))) := by
      intro u _
      obtain ⟨v, hv_mem, hv_zmod, γ', hγ', hconj⟩ := gamma0_conjugate_shift hD hγ u
      have hv_eq : v = (dNat * dNat * u) % Q.D := by
        have h1 : (v : ZMod Q.D) = ((dNat * dNat * u : ℕ) : ZMod Q.D) := by
          have : ((v : ℤ) : ZMod Q.D) = ((γ 1 1 : ℤ) : ZMod Q.D) ^ 2 * ((u : ℤ) : ZMod Q.D) :=
            hv_zmod
          simpa [dNat, sq, Nat.cast_mul] using this
        have h2 := congr_arg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hv_mem), ZMod.val_natCast] at h2
      have hχv : Q.χ ((dNat * dNat * u) % Q.D) = Q.χ u := by
        rw [Q.h_per _ (dNat * dNat * u) (Nat.mod_mod _ _), Q.h_mul, Q.h_mul, hd_sq, one_mul]
      have hfγ' : (f : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ γ' = (f : ℍ → ℂ) :=
        SlashInvariantFormClass.slash_action_eq f _ ⟨γ', hγ', rfl⟩
      rw [smul_slash_of_det_pos _ _ 2 _ hdet_pos, ← SlashAction.slash_mul, hconj,
          SlashAction.slash_mul, hfγ', hv_eq, hχv]
    rw [Finset.sum_congr rfl hterm]
    -- Reindex bijection u ↦ (dNat * dNat * u) % Q.D on Finset.range Q.D
    refine Finset.sum_bij (fun u _ => (dNat * dNat * u) % Q.D)
      (fun u _ => Finset.mem_range.mpr (Nat.mod_lt _ hD)) ?_ ?_ (fun _ _ => rfl)
    · intro u₁ hu₁ u₂ hu₂ heq
      have hd_unit : IsUnit (dNat : ZMod Q.D) := (ZMod.isUnit_iff_coprime dNat Q.D).mpr hd_cop
      have h1 : ((dNat : ZMod Q.D) * (dNat : ZMod Q.D)) * (u₁ : ZMod Q.D) =
          ((dNat : ZMod Q.D) * (dNat : ZMod Q.D)) * (u₂ : ZMod Q.D) := by
        have := congr_arg (fun k : ℕ => (k : ZMod Q.D)) heq
        simpa [ZMod.natCast_mod, mul_assoc] using this
      have h2 := (hd_unit.mul hd_unit).mul_left_cancel h1
      have h3 := congr_arg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₁),
           ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₂)] at h3
    · intro v hv
      let aNat : ℕ := ((γ 0 0 : ℤ) : ZMod Q.D).val
      let u0 : ℕ := (aNat * aNat * v) % Q.D
      refine ⟨u0, Finset.mem_range.mpr (Nat.mod_lt _ hD), ?_⟩
      have hmod : ((dNat * dNat * u0) % Q.D : ZMod Q.D) = (v : ZMod Q.D) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
        simp only [u0, ZMod.natCast_mod, Nat.cast_mul, aNat, dNat, ZMod.natCast_zmod_val]
        have had' : ((γ 1 1 : ℤ) : ZMod Q.D) * ((γ 0 0 : ℤ) : ZMod Q.D) = 1 := by
          simpa [mul_comm] using had_mod
        calc ((γ 1 1 : ℤ) : ZMod Q.D) * ((γ 1 1 : ℤ) : ZMod Q.D) *
              (((γ 0 0 : ℤ) : ZMod Q.D) * ((γ 0 0 : ℤ) : ZMod Q.D) * (v : ZMod Q.D))
            = (((γ 1 1 : ℤ) : ZMod Q.D) * ((γ 0 0 : ℤ) : ZMod Q.D)) *
              (((γ 1 1 : ℤ) : ZMod Q.D) * ((γ 0 0 : ℤ) : ZMod Q.D)) * (v : ZMod Q.D) := by ring
          _ = (v : ZMod Q.D) := by rw [had']; ring
      have := congr_arg ZMod.val hmod
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hD),
           ZMod.val_natCast_of_lt (Finset.mem_range.mp hv)] at this
  holo' := by
    apply mdifferentiable_const_smul
    apply mdifferentiable_finset_sum
    intro u _
    apply mdifferentiable_const_smul
    exact (CuspFormClass.holo f).slash 2 _
  zero_at_cusps' := by
    intro c hc
    have : NeZero N := ⟨hN.ne'⟩
    have hD_pos : 0 < Q.D := Q.hD
    have : NeZero (Q.D ^ 2 * N) := ⟨by positivity⟩
    have hM_arith : (CongruenceSubgroup.Gamma0 (Q.D ^ 2 * N) : Subgroup (GL (Fin 2) ℝ)).IsArithmetic :=
      inferInstance
    have hN_arith : (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).IsArithmetic :=
      inferInstance
    have hc_sl : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    apply isZeroAt_smul
    apply isZeroAt_sum
    intro u _
    apply isZeroAt_smul
    rw [← OnePoint.IsZeroAt.smul_iff]
    have hshift_cusp : IsCusp (shiftGL ((u : ℝ) / (Q.D : ℝ)) • c)
        (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z]
      have hrat : ((u : ℝ) / (Q.D : ℝ)) = (((u : ℚ) / (Q.D : ℚ) : ℚ) : ℝ) := by push_cast; rfl
      rw [hrat]
      exact shiftGL_smul_isCusp_SL2Z ((u : ℚ) / (Q.D : ℚ)) hc_sl
    exact f.zero_at_cusps' hshift_cusp

private lemma one_mem_strictPeriods_gamma0 (M : ℕ) :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, CongruenceSubgroup.Gamma0_mem.mpr (by simp [ModularGroup.T]), ?_⟩
  apply Units.ext
  have hL : (mapGL ℝ ModularGroup.T : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := by
    rw [mapGL_coe_matrix, SpecialLinearGroup.map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]
  exact hL

private lemma shimuraTwist_qExpansion_coeff {q : ℕ} (Q : QuadChar q) {N : ℕ} (hN : 0 < N)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (shimuraTwist Q hN f)).coeff m =
      Q.χ m * (UpperHalfPlane.qExpansion 1 f).coeff m := by
  have : NeZero N := ⟨hN.ne'⟩
  have hD_pos : 0 < Q.D := Q.hD
  have : NeZero (Q.D ^ 2 * N) := ⟨by positivity⟩
  have h1N : (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    one_mem_strictPeriods_gamma0 N
  have h1M : (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 (Q.D ^ 2 * N) : Subgroup (GL (Fin 2) ℝ)).strictPeriods :=
    one_mem_strictPeriods_gamma0 (Q.D ^ 2 * N)
  have : Fact (IsCusp (OnePoint.infty : OnePoint ℝ)
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1N⟩
  symm
  refine ModularFormClass.qExpansion_coeff_unique
    (c := fun n => Q.χ n * (UpperHalfPlane.qExpansion 1 f).coeff n)
    one_pos h1M (f := shimuraTwist Q hN f) ?_ m
  intro τ
  have hsum_u : ∀ u ∈ Finset.range Q.D,
      HasSum (fun n : ℕ =>
        (Q.χ u * Complex.exp (2 * π * I * ((n * u : ℕ) : ℂ) / (Q.D : ℂ)) *
          (UpperHalfPlane.qExpansion 1 f).coeff n) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
        (Q.χ u * ((f : ℍ → ℂ) ∣[(2 : ℤ)] shiftGL ((u : ℝ) / (Q.D : ℝ))) τ) := by
    intro u _
    have hfτ := ModularForm.hasSum_qExpansion (f := f) one_pos h1N
      (shiftGL ((u : ℝ) / (Q.D : ℝ)) • τ)
    have hmul := hfτ.mul_left (Q.χ u)
    rw [slash_shiftGL_apply]
    refine hmul.congr_fun fun n => ?_
    have hqpow : Function.Periodic.qParam 1 ((shiftGL ((u : ℝ) / (Q.D : ℝ)) • τ : ℍ) : ℂ) ^ n =
        Complex.exp (2 * π * I * ((n * u : ℕ) : ℂ) / (Q.D : ℂ)) *
          Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
      rw [shiftGL_smul_eq]
      simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hqpow]
    ring
  have hsum_all := (hasSum_sum hsum_u).mul_left Q.τ⁻¹
  have hval_eq : Q.τ⁻¹ * ∑ u ∈ Finset.range Q.D,
        Q.χ u * ((f : ℍ → ℂ) ∣[(2 : ℤ)] shiftGL ((u : ℝ) / (Q.D : ℝ))) τ =
      (shimuraTwist Q hN f) τ := by
    change Q.τ⁻¹ * ∑ u ∈ Finset.range Q.D,
        Q.χ u * ((f : ℍ → ℂ) ∣[(2 : ℤ)] shiftGL ((u : ℝ) / (Q.D : ℝ))) τ =
      (shimuraTwistFun Q f) τ
    simp [shimuraTwistFun, Finset.sum_apply, smul_eq_mul]
  rw [← hval_eq]
  refine hsum_all.congr_fun fun n => ?_
  simp only [← Finset.sum_mul, ← mul_assoc]
  rw [mul_assoc Q.τ⁻¹, Q.h_gauss n]
  field_simp [Q.hτ]
  ring

/- Section 3: Hecke multiplicativity of twisted Fourier coefficients -/

private lemma hecke_mul_twist {q : ℕ} (Q : QuadChar q) {N : ℕ}
    {a : ℕ → ℂ}
    (ha_mul : ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0)
    (m n : ℕ) :
    (Q.χ m * a m) * (Q.χ n * a n) =
      ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime (Q.D ^ 2 * N) then (d : ℂ) * (Q.χ (m * n / d ^ 2) * a (m * n / d ^ 2)) else 0 := by
  have hLHS : (Q.χ m * a m) * (Q.χ n * a n) = Q.χ (m * n) * (a m * a n) := by
    rw [Q.h_mul]; ring
  rw [hLHS, ha_mul m n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd_gcd : d ∣ m.gcd n := Nat.dvd_of_mem_divisors hd
  have hd2_dvd : d ^ 2 ∣ m * n := by
    rw [sq]
    exact mul_dvd_mul (dvd_trans hd_dvd_gcd (Nat.gcd_dvd_left m n))
      (dvd_trans hd_dvd_gcd (Nat.gcd_dvd_right m n))
  by_cases hcop : (m * n).Coprime Q.D
  · have hd_cop_D : d.Coprime Q.D :=
      hcop.coprime_dvd_left (dvd_trans hd_dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left m n) n))
    have hcop_iff : d.Coprime (Q.D ^ 2 * N) ↔ d.Coprime N :=
      ⟨fun h => h.coprime_dvd_right (dvd_mul_left N (Q.D ^ 2)),
       fun h => (hd_cop_D.pow_right 2).mul_right h⟩
    have hχ_eq : Q.χ (m * n / d ^ 2) = Q.χ (m * n) := by
      have hmn : d ^ 2 * (m * n / d ^ 2) = m * n := Nat.mul_div_cancel' hd2_dvd
      have hsq : Q.χ (d ^ 2) = 1 := by rw [sq, Q.h_mul, Q.h_coprime_sq d hd_cop_D]
      have hmul' := Q.h_mul (d ^ 2) (m * n / d ^ 2)
      rw [hmn, hsq, one_mul] at hmul'
      exact hmul'.symm
    by_cases hN : d.Coprime N
    · have hM : d.Coprime (Q.D ^ 2 * N) := hcop_iff.mpr hN
      rw [if_pos hN, if_pos hM, hχ_eq]; ring
    · have hM : ¬ d.Coprime (Q.D ^ 2 * N) := fun h => hN (hcop_iff.mp h)
      rw [if_neg hN, if_neg hM, mul_zero]
  · rw [Q.h_not_coprime (m * n) hcop, zero_mul]
    split_ifs with hM
    · have hd_cop_D : d.Coprime Q.D :=
        hM.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self Q.D (by decide : 2 ≠ 0)) N)
      have hquot_not_cop : ¬ (m * n / d ^ 2).Coprime Q.D := by
        intro hqcop
        apply hcop
        rw [← Nat.mul_div_cancel' hd2_dvd]
        exact (hd_cop_D.pow_left 2).mul_left hqcop
      rw [Q.h_not_coprime _ hquot_not_cop, zero_mul, mul_zero]
    · rfl

/- Section 4: Scaled integral twist model and mod-p elliptic curve point counting -/

private lemma card_sq_eq_in_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = c)).card : ℤ) =
      1 + legendreSym p (c.val : ℤ) := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  by_cases hc : c = 0
  · subst hc
    have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hfilt, Finset.card_singleton]
    simp
  · by_cases hsq : IsSquare c
    · rcases hsq with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; exact hc hr
      have hr_neg : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
        exact hr0 ((mul_eq_zero.mp h2r).resolve_left h2ne)
      have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = c) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hr_neg]
      have hleg : legendreSym p (c.val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff p (by simpa using hc)]
        have hcast : ((c.val : ℤ) : ZMod p) = c := by simp
        rw [hcast]
        exact ⟨r, hr⟩
      rw [hleg]; norm_num
    · have hfilt : Finset.univ.filter (fun y : ZMod p => y ^ 2 = c) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hfilt, Finset.card_empty]
      have hleg : legendreSym p (c.val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff p]
        simpa using hsq
      rw [hleg]; norm_num

private lemma card_points_short_weierstrass (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (a b : ZMod p) (hΔ : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0) :
    ((Nat.card (ZMod p) : ℤ) + 1 -
      (Nat.card (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point : ℤ)) =
      -∑ x : ZMod p, legendreSym p ((x ^ 3 + a * x + b).val : ℤ) := by
  let W : WeierstrassCurve.Affine (ZMod p) := (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hns : ∀ x y : ZMod p, W.Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
    intro x y
    constructor
    · intro h
      have heq := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      simpa [W] using heq
    · intro heq
      have hEq : W.Equation x y := by
        rw [WeierstrassCurve.Affine.equation_iff]
        simpa [W] using heq
      exact W.equation_iff_nonsingular.mp hEq
  classical
  have hcard_pt : Nat.card W.Point =
      1 + Fintype.card { xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b } := by
    have heq1 : Nat.card W.Point = Nat.card (Option { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 }) :=
      Nat.card_congr W.nonsingularPointEquiv
    have heq2 : { xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2 } ≃
        { xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b } :=
      Equiv.subtypeEquivRight fun xy => hns xy.1 xy.2
    rw [heq1, Nat.card_eq_fintype_card, Fintype.card_option,
        Fintype.card_congr heq2, add_comm]
  have hcard_fiber : Fintype.card { xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b } =
      ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b)).card := by
    have heq : { xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b } ≃
        Σ x : ZMod p, { y : ZMod p // y ^ 2 = x ^ 3 + a * x + b } :=
      { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, h⟩⟩
        invFun := fun ⟨x, ⟨y, h⟩⟩ => ⟨⟨x, y⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ => Fintype.card_subtype _
  have hcard_zmod : (Nat.card (ZMod p) : ℤ) = (p : ℤ) := by
    rw [Nat.card_eq_fintype_card, ZMod.card p]
  rw [hcard_pt, hcard_fiber, hcard_zmod]
  push_cast
  have hsum : (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b)).card : ℤ)) =
      (p : ℤ) + ∑ x : ZMod p, legendreSym p ((x ^ 3 + a * x + b).val : ℤ) := by
    calc (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b)).card : ℤ))
        = ∑ x : ZMod p, (1 + legendreSym p ((x ^ 3 + a * x + b).val : ℤ)) :=
          Finset.sum_congr rfl fun x _ => card_sq_eq_in_zmod p hp2 _
      _ = (∑ _x : ZMod p, (1 : ℤ)) + ∑ x : ZMod p, legendreSym p ((x ^ 3 + a * x + b).val : ℤ) :=
          Finset.sum_add_distrib
      _ = (p : ℤ) + ∑ x : ZMod p, legendreSym p ((x ^ 3 + a * x + b).val : ℤ) := by
          simp [ZMod.card p]
  rw [hsum]
  ring

private lemma trace_short_twist_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (a b c : ZMod p) (hc : c ≠ 0)
    (hΔ : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0)
    (hΔt : (⟨0, 0, 0, c ^ 2 * a, c ^ 3 * b⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0) :
    ((Nat.card (ZMod p) : ℤ) + 1 -
      (Nat.card (⟨0, 0, 0, c ^ 2 * a, c ^ 3 * b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point : ℤ)) =
      legendreSym p (c.val : ℤ) *
        ((Nat.card (ZMod p) : ℤ) + 1 -
          (Nat.card (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point : ℤ)) := by
  rw [card_points_short_weierstrass p hp2 (c ^ 2 * a) (c ^ 3 * b) hΔt,
      card_points_short_weierstrass p hp2 a b hΔ, mul_neg, neg_inj, Finset.mul_sum]
  -- Substitute x = c * t (bijection on ZMod p since c ≠ 0)
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ c hc
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hpoly : (e t) ^ 3 + c ^ 2 * a * (e t) + c ^ 3 * b = c ^ 3 * (t ^ 3 + a * t + b) := by
    simp only [e, Equiv.mulLeft₀_apply]; ring
  rw [hpoly]
  have hcast : (((c ^ 3 * (t ^ 3 + a * t + b)).val : ℤ) : ZMod p) =
      (((c.val : ℤ) ^ 3 * ((t ^ 3 + a * t + b).val : ℤ) : ℤ) : ZMod p) := by
    simp
  have hleg_eq : legendreSym p ((c ^ 3 * (t ^ 3 + a * t + b)).val : ℤ) =
      legendreSym p ((c.val : ℤ) ^ 3 * ((t ^ 3 + a * t + b).val : ℤ)) := by
    have hm : ((c ^ 3 * (t ^ 3 + a * t + b)).val : ℤ) % (p : ℤ) =
        ((c.val : ℤ) ^ 3 * ((t ^ 3 + a * t + b).val : ℤ)) % (p : ℤ) :=
      (ZMod.intCast_eq_intCast_iff _ _ p).mp hcast
    rw [legendreSym.mod p ((c ^ 3 * (t ^ 3 + a * t + b)).val : ℤ), hm,
        ← legendreSym.mod p ((c.val : ℤ) ^ 3 * ((t ^ 3 + a * t + b).val : ℤ))]
  rw [hleg_eq, legendreSym.mul, show (c.val : ℤ) ^ 3 = (c.val : ℤ) * ((c.val : ℤ) ^ 2) by ring,
      legendreSym.mul]
  have hsq : legendreSym p ((c.val : ℤ) ^ 2) = 1 := by
    rw [legendreSym.eq_one_iff p]
    · exact ⟨c, by simp [sq]⟩
    · simp [sq, hc]
  rw [hsq, mul_one]

private lemma equation_variableChange_iff {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (C : WeierstrassCurve.VariableChange F) (x y : F) :
    (C • W).Equation x y ↔
      W.Equation ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hinv : (C.u⁻¹ : Fˣ).val = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
  simp only [WeierstrassCurve.Affine.equation_iff,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, hinv]
  constructor <;> intro h
  · have hmul : (C.u : F) ^ 6 * (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y) =
      (C.u : F) ^ 6 * (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
        (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t) * x +
        (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁)) := congr_arg ((C.u : F) ^ 6 * ·) h
    field_simp [hu] at hmul
    linear_combination hmul
  · field_simp [hu]
    linear_combination h

private lemma card_point_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (C : WeierstrassCurve.VariableChange F) :
    Nat.card (C • W).Point = Nat.card W.Point := by
  have : (C • W).IsElliptic := inferInstance
  let eSub : { xy : F × F // (C • W).Nonsingular xy.1 xy.2 } ≃
      { xy : F × F // W.Nonsingular xy.1 xy.2 } :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ =>
        ⟨⟨(C.u : F) ^ 2 * x + C.r, (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t⟩,
          W.equation_iff_nonsingular.mp ((equation_variableChange_iff W C x y).mp h.1)⟩
      invFun := fun ⟨⟨x', y'⟩, h'⟩ =>
        ⟨⟨(C.u : F)⁻¹ ^ 2 * (x' - C.r),
          (C.u : F)⁻¹ ^ 3 * (y' - C.s * (x' - C.r) - C.t)⟩, by
          apply (C • W).equation_iff_nonsingular.mp
          rw [equation_variableChange_iff W C]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          have h1 : (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x' - C.r)) + C.r = x' := by
            field_simp [hu]; ring
          have h2 : (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (y' - C.s * (x' - C.r) - C.t)) +
              (C.u : F) ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (x' - C.r)) + C.t = y' := by
            field_simp [hu]; ring
          rw [h1, h2]
          exact h'.1⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ => by
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        ext <;> dsimp <;> field_simp [hu] <;> ring
      right_inv := fun ⟨⟨x', y'⟩, _⟩ => by
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        ext <;> dsimp <;> field_simp [hu] <;> ring }
  have heq : (C • W).Point ≃ W.Point :=
    ((C • W).nonsingularPointEquiv.trans (Equiv.optionCongr eSub)).trans W.nonsingularPointEquiv.symm
  exact Nat.card_congr heq

private def redRat (p : ℕ) (x : ℚ) : ZMod p :=
  (x.num : ZMod p) * (x.den : ZMod p)⁻¹

private lemma redRat_intCast (p : ℕ) (z : ℤ) : redRat p (z : ℚ) = (z : ZMod p) := by
  simp [redRat]

private lemma rat_eq_reduce_zmod {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    redRat p (x + y) = redRat p x + redRat p y ∧
    redRat p (x * y) = redRat p x * redRat p y := by
  have hx0 : (x.den : ZMod p) ≠ 0 := fun h => hx ((ZMod.natCast_eq_zero_iff _ p).mp h)
  have hy0 : (y.den : ZMod p) ≠ 0 := fun h => hy ((ZMod.natCast_eq_zero_iff _ p).mp h)
  have hxy_den : ¬ p ∣ (x * y).den := by
    intro h
    have hd : (x * y).den ∣ x.den * y.den := Rat.mul_den_dvd x y
    rcases (Fact.out : p.Prime).dvd_mul.mp (dvd_trans h hd) with h1 | h2
    · exact hx h1
    · exact hy h2
  have hadd_den : ¬ p ∣ (x + y).den := by
    intro h
    have hd : (x + y).den ∣ x.den * y.den := Rat.add_den_dvd x y
    rcases (Fact.out : p.Prime).dvd_mul.mp (dvd_trans h hd) with h1 | h2
    · exact hx h1
    · exact hy h2
  have hmul_id : (x * y).num * (x.den * y.den : ℤ) = x.num * y.num * ((x * y).den : ℤ) := by
    have hq : ((x * y).num : ℚ) / ((x * y).den : ℚ) =
        ((x.num : ℚ) / (x.den : ℚ)) * ((y.num : ℚ) / (y.den : ℚ)) := by
      simp [Rat.num_div_den]
    have hq' : ((x * y).num : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) =
        (x.num : ℚ) * (y.num : ℚ) * ((x * y).den : ℚ) := by
      have hd1 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hd2 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
      have hd3 : ((x * y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x * y).den_nz
      field_simp [hd1, hd2, hd3] at hq
      linarith
    exact_mod_cast hq'
  have hadd_id : (x + y).num * (x.den * y.den : ℤ) =
      (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) := by
    have hq : ((x + y).num : ℚ) / ((x + y).den : ℚ) =
        ((x.num : ℚ) / (x.den : ℚ)) + ((y.num : ℚ) / (y.den : ℚ)) := by
      simp [Rat.num_div_den]
    have hq' : ((x + y).num : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) =
        ((x.num : ℚ) * (y.den : ℚ) + (y.num : ℚ) * (x.den : ℚ)) * ((x + y).den : ℚ) := by
      have hd1 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hd2 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
      have hd3 : ((x + y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x + y).den_nz
      field_simp [hd1, hd2, hd3] at hq
      linarith
    exact_mod_cast hq'
  have hxy0 : ((x * y).den : ZMod p) ≠ 0 := fun h => hxy_den ((ZMod.natCast_eq_zero_iff _ p).mp h)
  have hadd0 : ((x + y).den : ZMod p) ≠ 0 := fun h => hadd_den ((ZMod.natCast_eq_zero_iff _ p).mp h)
  constructor
  · have hz := congr_arg (Int.cast : ℤ → ZMod p) hadd_id
    push_cast at hz
    simp only [redRat]
    field_simp [hx0, hy0, hadd0]
    linear_combination hz
  · have hz := congr_arg (Int.cast : ℤ → ZMod p) hmul_id
    push_cast at hz
    simp only [redRat]
    field_simp [hx0, hy0, hxy0]
    linear_combination hz

private lemma reduce_variableChange_zmod {p : ℕ} [Fact p.Prime]
    (W₁ W₂ : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ)
    (hC : C • W₁.map (Int.castRingHom ℚ) = W₂.map (Int.castRingHom ℚ))
    (hu : ¬ p ∣ C.u.val.den) (huinv : ¬ p ∣ C.u.inv.den)
    (hr : ¬ p ∣ C.r.den) (hs : ¬ p ∣ C.s.den) (ht : ¬ p ∣ C.t.den) :
    ∃ Cp : WeierstrassCurve.VariableChange (ZMod p),
      Cp • W₁.map (Int.castRingHom (ZMod p)) = W₂.map (Int.castRingHom (ZMod p)) := by
  have hp : p.Prime := Fact.out
  -- Build the ring hom from the p-local subring of ℚ into ZMod p via Localization.AtPrime
  let S : Subring ℚ :=
    { carrier := {x : ℚ | ¬ p ∣ x.den}
      mul_mem' := fun {a b} ha hb h => by
        rcases hp.dvd_mul.mp (dvd_trans h (Rat.mul_den_dvd a b)) with h1 | h2
        · exact ha h1
        · exact hb h2
      one_mem' := by simp [hp.ne_one]
      add_mem' := fun {a b} ha hb h => by
        rcases hp.dvd_mul.mp (dvd_trans h (Rat.add_den_dvd a b)) with h1 | h2
        · exact ha h1
        · exact hb h2
      zero_mem' := by simp [hp.ne_one]
      neg_mem' := fun {a} ha => by simpa using ha }
  let φ : S →+* ZMod p :=
    { toFun := fun x => redRat p x.1
      map_one' := by simp [redRat]
      map_mul' := fun x y => (rat_eq_reduce_zmod x.2 y.2).2
      map_zero' := by simp [redRat]
      map_add' := fun x y => (rat_eq_reduce_zmod x.2 y.2).1 }
  have hφ_int : ∀ z : ℤ, φ ⟨(z : ℚ), by simp⟩ = (z : ZMod p) := fun z =>
    redRat_intCast p z
  let uS : Sˣ :=
    { val := ⟨C.u.val, hu⟩
      inv := ⟨C.u.inv, huinv⟩
      val_inv := Subtype.ext C.u.val_inv
      inv_val := Subtype.ext C.u.inv_val }
  let CS : WeierstrassCurve.VariableChange S := ⟨uS, ⟨C.r, hr⟩, ⟨C.s, hs⟩, ⟨C.t, ht⟩⟩
  let ι : S →+* ℚ := S.subtype
  have hCS_map : CS.map ι = C := by
    cases C; rfl
  have hW_S : CS • W₁.map (Int.castRingHom S) = W₂.map (Int.castRingHom S) := by
    have hcomp : ι.comp (Int.castRingHom S) = Int.castRingHom ℚ := by ext; simp [ι]
    have hmap : (CS • W₁.map (Int.castRingHom S)).map ι = (W₂.map (Int.castRingHom S)).map ι := by
      rw [← WeierstrassCurve.map_variableChange, hCS_map,
          WeierstrassCurve.map_map, WeierstrassCurve.map_map, hcomp]
      exact hC
    ext
    · exact congr_arg WeierstrassCurve.a₁ hmap
    · exact congr_arg WeierstrassCurve.a₂ hmap
    · exact congr_arg WeierstrassCurve.a₃ hmap
    · exact congr_arg WeierstrassCurve.a₄ hmap
    · exact congr_arg WeierstrassCurve.a₆ hmap
  refine ⟨CS.map φ, ?_⟩
  have hcomp2 : φ.comp (Int.castRingHom S) = Int.castRingHom (ZMod p) :=
    RingHom.ext_int _ _
  have hres := congr_arg (WeierstrassCurve.map · φ) hW_S
  rw [← WeierstrassCurve.map_variableChange, WeierstrassCurve.map_map,
      WeierstrassCurve.map_map, hcomp2] at hres
  exact hres

end ShimuraQuadTwistSub2

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1_H1_R1.H3 := by
  intro A B q hq hA hB hΔ ⟨W', ⟨C, hC⟩, N, hN, f, ⟨ha1, hamul⟩, hap⟩
  let Q := ShimuraQuadTwistSub2.mkQuadChar q hq
  -- Construct scaled integral model W'' of the quadratic twist E_{q²A, q³B}
  have hW'_Δ_ne : W'.Δ ≠ 0 := by
    intro h0
    have h1 := congr_arg WeierstrassCurve.Δ hC
    rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at h1
    simp only [Int.coe_castRingHom, h0, Int.cast_zero] at h1
    have hΔq : ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr hΔ
    have hu12 : ((C.u⁻¹ : ℚˣ).val ^ 12) ≠ 0 := pow_ne_zero 12 C.u⁻¹.ne_zero
    exact mul_ne_zero hu12 hΔq h1
  let k : ℕ := 2 * W'.Δ.natAbs * C.u.val.den * C.u.inv.den * C.r.den * C.s.den * C.t.den
  have hk_ne : k ≠ 0 := by
    dsimp [k]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by decide) (Int.natAbs_ne_zero.mpr hW'_Δ_ne)) C.u.val.den_nz) C.u.inv.den_nz)
      C.r.den_nz) C.s.den_nz) C.t.den_nz
  let W'' : WeierstrassCurve ℤ :=
    ⟨0, 0, 0, (q : ℤ) ^ 2 * (k : ℤ) ^ 4 * A, (q : ℤ) ^ 3 * (k : ℤ) ^ 6 * B⟩
  have hW''_iso : (⟨Units.mk0 (k : ℚ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hk_ne)),
      0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ) •
      (⟨0, 0, 0, (q : ℤ) ^ 2 * A, (q : ℤ) ^ 3 * B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
      W''.map (Int.castRingHom ℚ) := by
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
    ext
    · simp [WeierstrassCurve.variableChange_a₁, W'']
    · simp [WeierstrassCurve.variableChange_a₂, W'']
    · simp [WeierstrassCurve.variableChange_a₃, W'']
    · simp [WeierstrassCurve.variableChange_a₄, W'']; field_simp [hkQ]
    · simp [WeierstrassCurve.variableChange_a₆, W'']; field_simp [hkQ]
  have hW''_Δ : W''.Δ = (q : ℤ) ^ 6 * (k : ℤ) ^ 12 * (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ := by
    simp [W'', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  let g := ShimuraQuadTwistSub2.shimuraTwist Q hN f
  refine ⟨W'', ⟨_, hW''_iso⟩, Q.D ^ 2 * N, by have := Q.hD; positivity, g, ?_, ?_⟩
  · -- Normalized Hecke multiplicativity
    refine ⟨?_, ?_⟩
    · change (UpperHalfPlane.qExpansion 1 g).coeff 1 = 1
      have ha1' : (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 := ha1
      rw [ShimuraQuadTwistSub2.shimuraTwist_qExpansion_coeff Q hN f 1, Q.h_one, ha1', mul_one]
    · intro m n
      change (UpperHalfPlane.qExpansion 1 g).coeff m * (UpperHalfPlane.qExpansion 1 g).coeff n =
        ∑ d ∈ (m.gcd n).divisors,
          if d.Coprime (Q.D ^ 2 * N) then (d : ℂ) * (UpperHalfPlane.qExpansion 1 g).coeff (m * n / d ^ 2) else 0
      simp only [g, ShimuraQuadTwistSub2.shimuraTwist_qExpansion_coeff Q hN f]
      exact ShimuraQuadTwistSub2.hecke_mul_twist Q hamul m n
  · -- Point counts mod p for all primes p ∤ W''.Δ, p ∤ Q.D² * N
    intro p hp hpΔ hpM
    have : Fact p.Prime := ⟨hp⟩
    change (UpperHalfPlane.qExpansion 1 g).coeff p = _
    rw [ShimuraQuadTwistSub2.shimuraTwist_qExpansion_coeff Q hN f p]
    have hp_not_q : ¬ (p : ℤ) ∣ (q : ℤ) := fun hd =>
      hpΔ (hW''_Δ ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hd (by decide)) _) _)
    have hp_not_k : ¬ (p : ℤ) ∣ (k : ℤ) := fun hd =>
      hpΔ (hW''_Δ ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _) _)
    have hp_not_ΔAB : ¬ (p : ℤ) ∣ (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ := fun hd =>
      hpΔ (hW''_Δ ▸ dvd_mul_of_dvd_right hd _)
    have hp_not_k_nat : ¬ p ∣ k := fun hd => hp_not_k (Int.natCast_dvd_natCast.mpr hd)
    have hp2 : p ≠ 2 := fun h2 => hp_not_k_nat (h2 ▸ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) _) _) _) _)
    have hpq : p ≠ q := fun h => hp_not_q (h ▸ dvd_rfl)
    have hpW'Δ : ¬ (p : ℤ) ∣ W'.Δ := fun hd =>
      hp_not_k_nat (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hd) 2) _) _) _) _) _)
    have hpN : ¬ p ∣ N := fun hd => hpM (dvd_mul_of_dvd_right hd (Q.D ^ 2))
    have hpu : ¬ p ∣ C.u.val.den := fun hd =>
      hp_not_k_nat (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _)
    have hpuinv : ¬ p ∣ C.u.inv.den := fun hd =>
      hp_not_k_nat (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hd _) _) _) _)
    have hpr : ¬ p ∣ C.r.den := fun hd =>
      hp_not_k_nat (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
    have hps : ¬ p ∣ C.s.den := fun hd =>
      hp_not_k_nat (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    have hpt : ¬ p ∣ C.t.den := fun hd =>
      hp_not_k_nat (dvd_mul_of_dvd_right hd _)
    rw [Q.h_prime p hp2 hpq]
    have hap_p : (UpperHalfPlane.qExpansion 1 f).coeff p =
        (((Nat.card (ZMod p) : ℤ) + 1 -
          (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ) :=
      hap p hp hpW'Δ hpN
    rw [hap_p]
    -- Reduce C mod p: |W'(ZMod p)| = |E_{A,B}(ZMod p)|
    have hΔAB_p : (⟨0, 0, 0, (A : ZMod p), (B : ZMod p)⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0 := by
      intro h0
      apply hp_not_ΔAB
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmap : ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).Δ =
          (⟨0, 0, 0, (A : ZMod p), (B : ZMod p)⟩ : WeierstrassCurve (ZMod p)).Δ := by
        simp [WeierstrassCurve.map]
      rw [← hmap, WeierstrassCurve.map_Δ] at h0
      simpa using h0
    have hEAB_eq : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p)) =
        ⟨0, 0, 0, (A : ZMod p), (B : ZMod p)⟩ := by
      ext <;> simp [WeierstrassCurve.map]
    obtain ⟨Cp, hCp⟩ := ShimuraQuadTwistSub2.reduce_variableChange_zmod
      ⟨0, 0, 0, A, B⟩ W' C hC hpu hpuinv hpr hps hpt
    have hEAB_ell : (((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine).IsElliptic :=
      ⟨isUnit_iff_ne_zero.mpr (by rw [hEAB_eq]; exact hΔAB_p)⟩
    have hcard_W' : Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point =
        Nat.card ((⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine.Point := by
      rw [← hCp]
      exact ShimuraQuadTwistSub2.card_point_variableChange _ Cp
    -- Relate W'' mod p to twist by q * k²
    have hqk2_ne : (((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hd : (p : ℤ) ∣ (q : ℤ) * (k : ℤ) ^ 2 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hd with h1 | h2
      · exact hp_not_q h1
      · exact hp_not_k (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) |>.dvd_of_dvd_pow h2)
    have hW''_eq : W''.map (Int.castRingHom (ZMod p)) =
        ⟨0, 0, 0, (((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p) ^ 2 * (A : ZMod p),
          (((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p) ^ 3 * (B : ZMod p)⟩ := by
      ext
      · simp [W'', WeierstrassCurve.map]
      · simp [W'', WeierstrassCurve.map]
      · simp [W'', WeierstrassCurve.map]
      · simp only [W'', WeierstrassCurve.map_a₄, Int.coe_castRingHom]; push_cast; ring
      · simp only [W'', WeierstrassCurve.map_a₆, Int.coe_castRingHom]; push_cast; ring
    have hΔW''_p : (⟨0, 0, 0, (((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p) ^ 2 * (A : ZMod p),
        (((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p) ^ 3 * (B : ZMod p)⟩ :
        WeierstrassCurve (ZMod p)).Δ ≠ 0 := by
      intro h0
      apply hpΔ
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmap : (W''.map (Int.castRingHom (ZMod p))).Δ =
          (⟨0, 0, 0, (((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p) ^ 2 * (A : ZMod p),
            (((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p) ^ 3 * (B : ZMod p)⟩ :
            WeierstrassCurve (ZMod p)).Δ := by
        rw [hW''_eq]
      rw [← hmap, WeierstrassCurve.map_Δ] at h0
      simpa using h0
    have hleg_qk2 : legendreSym p ((((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p).val : ℤ) =
        legendreSym p (q : ℤ) := by
      have h1 : legendreSym p ((((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p).val : ℤ) =
          legendreSym p ((q : ℤ) * (k : ℤ) ^ 2) := by
        have hcast : (((((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p).val : ℤ) : ZMod p) =
            (((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p) := by simp
        have hm := (ZMod.intCast_eq_intCast_iff _ _ p).mp hcast
        rw [legendreSym.mod p, hm, ← legendreSym.mod p]
      rw [h1, legendreSym.mul]
      have hk2_leg : legendreSym p ((k : ℤ) ^ 2) = 1 := by
        rw [legendreSym.eq_one_iff p]
        · exact ⟨(k : ZMod p), by push_cast; ring⟩
        · intro h0
          have hk0 : ((k : ℤ) : ZMod p) = 0 := by
            have hpow : ((k : ℤ) : ZMod p) ^ 2 = 0 := by simpa using h0
            exact sq_eq_zero_iff.mp hpow
          exact hp_not_k ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hk0)
      rw [hk2_leg, mul_one]
    have htr := ShimuraQuadTwistSub2.trace_short_twist_zmod p hp2 (A : ZMod p) (B : ZMod p)
      (((q : ℤ) * (k : ℤ) ^ 2 : ℤ) : ZMod p) hqk2_ne hΔAB_p hΔW''_p
    rw [hleg_qk2, ← hW''_eq, ← hEAB_eq, ← hcard_W'] at htr
    exact_mod_cast htr.symm
