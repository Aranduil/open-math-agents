import OMAReductions.R_mo_92437_R1

namespace OMA.P_mo_92437_R1_H1

open OMA.S_mo_92437 OMA.R_mo_92437_R1
open Polynomial Finset Filter Topology NumberField Ideal UniqueFactorizationMonoid
open scoped Classical ComplexConjugate

-- ============================================================================
-- Section 0: Elementary arithmetic for d ≡ 7 (mod 8), d prime or 3 * p
-- ============================================================================

private lemma d_props {d : ℕ} (hd8 : d % 8 = 7)
    (hdf : Nat.Prime d ∨ ∃ p : ℕ, Nat.Prime p ∧ d = 3 * p) :
    7 ≤ d ∧ Odd d ∧ Squarefree d ∧ 2 ≤ (d + 1) / 4 ∧ 4 * ((d + 1) / 4) = d + 1 ∧
    2 ∣ ((d + 1) / 4) := by
  have hd7 : 7 ≤ d := by omega
  have hd_odd : Odd d := ⟨d / 2, by omega⟩
  have hm2 : 2 ≤ (d + 1) / 4 := by omega
  have h4m : 4 * ((d + 1) / 4) = d + 1 := by omega
  have h2m : 2 ∣ ((d + 1) / 4) := ⟨(d + 1) / 8, by omega⟩
  have hsf : Squarefree d := by
    rcases hdf with hp | ⟨p, hp, rfl⟩
    · exact hp.squarefree
    · have hp3 : p ≠ 3 := by rintro rfl; omega
      have hcop : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd).mpr fun h =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
      exact (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_three.squarefree, hp.squarefree⟩
  exact ⟨hd7, hd_odd, hsf, hm2, h4m, h2m⟩

-- ============================================================================
-- Section 1: Quadratic field K = ℚ[ω]/(ω^2 - ω + m), ring of integers, invariants
-- ============================================================================

private abbrev QuadField (m : ℕ) : Type := QuadraticAlgebra ℚ (-(m : ℚ)) 1

private lemma quadField_no_root {m : ℕ} (hm : 1 ≤ m) :
    Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r) := by
  refine ⟨fun r hr => ?_⟩
  have hmQ : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  nlinarith [sq_nonneg (2 * r - 1)]

private lemma quadField_finrank (m : ℕ) : Module.finrank ℚ (QuadField m) = 2 := by
  rw [(QuadraticAlgebra.linearEquivTuple (-(m : ℚ)) (1 : ℚ)).finrank_eq]
  simp

private lemma quadField_finite (m : ℕ) : Module.Finite ℚ (QuadField m) :=
  Module.Finite.equiv (QuadraticAlgebra.linearEquivTuple (-(m : ℚ)) (1 : ℚ)).symm

private lemma quadField_numberField {m : ℕ} (hm : 1 ≤ m) :
    let _ := quadField_no_root hm
    NumberField (QuadField m) := by
  let _ := quadField_no_root hm
  have : Module.Finite ℚ (QuadField m) := quadField_finite m
  exact NumberField.mk

private lemma rat_isIntegral_iff_int (q : ℚ) : IsIntegral ℤ q ↔ ∃ a : ℤ, (a : ℚ) = q := by
  constructor
  · intro hq
    obtain ⟨p, hpmon, hpq⟩ := hq
    let n := p.natDegree
    have hden_pos : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast q.pos
    have hcop : IsCoprime q.num (q.den : ℤ) := by
      have := q.reduced
      exact Int.isCoprime_iff_gcd_eq_one.mpr this
    have heval : (q.den : ℚ) ^ n * Polynomial.aeval q p = 0 := by
      rw [Polynomial.aeval_def, hpq, mul_zero]
    -- Show q.den ∣ q.num ^ n
    have hdvd : (q.den : ℤ) ∣ q.num ^ n := by
      have hsum : ∑ i ∈ Finset.range (n + 1),
          (p.coeff i : ℚ) * (q.num : ℚ) ^ i * (q.den : ℚ) ^ (n - i) = 0 := by
        rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at heval
        rw [← heval]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [zsmul_eq_mul]
        have hq_eq : q ^ i = (q.num : ℚ) ^ i / (q.den : ℚ) ^ i := by
          conv_lhs => rw [← Rat.num_div_den q, div_pow]
        have hdp : (q.den : ℚ) ^ n = (q.den : ℚ) ^ i * (q.den : ℚ) ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_of_le hi_le]
        rw [hq_eq, hdp]
        have hne : (q.den : ℚ) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast q.den_nz)
        field_simp [hne]
      have hsumZ : ∑ i ∈ Finset.range (n + 1),
          p.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) = 0 := by
        exact_mod_cast hsum
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hpmon.coeff_natDegree, one_mul] at hsumZ
      have hrest : (q.den : ℤ) ∣ ∑ i ∈ Finset.range n,
          p.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) := by
        refine Finset.dvd_sum fun i hi => ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      have heq : q.num ^ n = -(∑ i ∈ Finset.range n, p.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i)) := by
        linarith
      rw [heq]
      exact dvd_neg.mpr hrest
    have hcop_pow : IsCoprime (q.num ^ n) (q.den : ℤ) := hcop.pow_left
    have hunit : IsUnit (q.den : ℤ) := by
      obtain ⟨u, v, huv⟩ := hcop_pow
      obtain ⟨k, hk⟩ := hdvd
      refine isUnit_iff_dvd_one.mpr ⟨u * k + v, ?_⟩
      linear_combination -huv + u * hk
    have hden1 : q.den = 1 := by
      have := Int.isUnit_iff.mp hunit
      omega
    exact ⟨q.num, by rw [← Rat.num_div_den q, hden1]; simp⟩
  · rintro ⟨a, rfl⟩
    exact isIntegral_algebraMap

private lemma quadField_trace_eq (m : ℕ) (z : QuadField m) :
    Algebra.trace ℚ (QuadField m) z = z.trace := by
  let b : Module.Basis (Fin 2) ℚ (QuadField m) :=
    Module.Basis.ofEquivFun (QuadraticAlgebra.linearEquivTuple (-(m : ℚ)) (1 : ℚ))
  have hb0 : b 0 = 1 := by
    dsimp only [b]; rw [Module.Basis.coe_ofEquivFun]
    apply QuadraticAlgebra.ext
    · change (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 0 = 1; simp
    · change (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 = 0; simp
  have hb1 : b 1 = QuadraticAlgebra.omega := by
    dsimp only [b]; rw [Module.Basis.coe_ofEquivFun]
    apply QuadraticAlgebra.ext
    · change (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 0 = 0; simp
    · change (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 = 1; simp
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    hb0, hb1, mul_one, mul_comm z, QuadraticAlgebra.omega_mul_mk, QuadraticAlgebra.trace_def]
  change z.re + (z.re + 1 * z.im) = 2 * z.re + 1 * z.im
  ring

private lemma quadField_norm_eq (m : ℕ) (z : QuadField m) :
    Algebra.norm ℚ z = z.norm := by
  let b : Module.Basis (Fin 2) ℚ (QuadField m) :=
    Module.Basis.ofEquivFun (QuadraticAlgebra.linearEquivTuple (-(m : ℚ)) (1 : ℚ))
  have hb0 : b 0 = 1 := by
    dsimp only [b]; rw [Module.Basis.coe_ofEquivFun]
    apply QuadraticAlgebra.ext
    · change (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 0 = 1; simp
    · change (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 = 0; simp
  have hb1 : b 1 = QuadraticAlgebra.omega := by
    dsimp only [b]; rw [Module.Basis.coe_ofEquivFun]
    apply QuadraticAlgebra.ext
    · change (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 0 = 0; simp
    · change (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 = 1; simp
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    hb0, hb1, mul_one, mul_comm z, QuadraticAlgebra.omega_mul_mk, QuadraticAlgebra.norm_def]
  change z.re * (z.re + 1 * z.im) - (-(m : ℚ) * z.im) * z.im =
    z.re * z.re + 1 * z.re * z.im - -(m : ℚ) * z.im * z.im
  ring

private lemma omega_isIntegral (m : ℕ) :
    IsIntegral ℤ (QuadraticAlgebra.omega : QuadField m) := by
  refine ⟨X ^ 2 - X + C (m : ℤ), ?_, ?_⟩
  · have h1 : (X ^ 2 - X + C (m : ℤ) : ℤ[X]).Monic := by
      have hdeg : (X - C (m : ℤ) : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
        calc (X - C (m : ℤ) : ℤ[X]).degree ≤ max (X : ℤ[X]).degree (C (m : ℤ) : ℤ[X]).degree :=
              Polynomial.degree_sub_le _ _
          _ ≤ 1 := max_le (by simp) (Polynomial.degree_C_le.trans (by decide))
          _ < 2 := by decide
          _ = (X ^ 2 : ℤ[X]).degree := by simp
      have heq : (X ^ 2 - X + C (m : ℤ) : ℤ[X]) = X ^ 2 - (X - C (m : ℤ)) := by ring
      rw [heq]
      exact (Polynomial.monic_X_pow 2).sub_of_left hdeg
    exact h1
  · rw [← Polynomial.aeval_def]
    simp only [map_add, map_sub, map_pow, aeval_X, eq_intCast, Int.cast_natCast]
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp

private lemma mem_ringOfIntegers_iff {d : ℕ} (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    ∀ z : QuadField m, IsIntegral ℤ z ↔ (∃ a : ℤ, (a : ℚ) = z.re) ∧ (∃ b : ℤ, (b : ℚ) = z.im) := by
  intro m
  let _ := quadField_no_root (show 1 ≤ m by omega)
  have _ : NumberField (QuadField m) := quadField_numberField (by omega)
  have h4m : 4 * m = d + 1 := by omega
  intro z
  constructor
  · intro hz
    have htr_int : IsIntegral ℤ z.trace := by
      rw [← quadField_trace_eq]
      exact Algebra.isIntegral_trace hz
    have hnm_int : IsIntegral ℤ z.norm := by
      rw [← quadField_norm_eq]
      exact Algebra.isIntegral_norm ℚ hz
    obtain ⟨t, ht⟩ := (rat_isIntegral_iff_int _).mp htr_int
    obtain ⟨n, hn⟩ := (rat_isIntegral_iff_int _).mp hnm_int
    have hrelQ : (4 * n - t ^ 2 : ℚ) = (d : ℚ) * z.im ^ 2 := by
      have h4mQ : (4 * (m : ℚ)) = (d : ℚ) + 1 := by exact_mod_cast h4m
      rw [ht, hn, QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
      linear_combination z.im ^ 2 * h4mQ
    -- Show z.im.den = 1 using squarefreeness of d
    let u : ℤ := z.im.num
    let v : ℕ := z.im.den
    have hv_pos : 0 < v := z.im.pos
    have hrelZ : (v : ℤ) ^ 2 * (4 * n - t ^ 2) = (d : ℤ) * u ^ 2 := by
      have hQ : ((v : ℚ) ^ 2) * (4 * (n : ℚ) - (t : ℚ) ^ 2) = (d : ℚ) * (u : ℚ) ^ 2 := by
        rw [hrelQ, show z.im = (u : ℚ) / (v : ℚ) from (Rat.num_div_den z.im).symm, div_pow]
        have hv0 : (v : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hv_pos.ne')
        field_simp [hv0]
      exact_mod_cast hQ
    have hv2_dvd : v ^ 2 ∣ d := by
      have h1 : (v : ℤ) ^ 2 ∣ (d : ℤ) * u ^ 2 := ⟨4 * n - t ^ 2, hrelZ.symm⟩
      have hcop0 : IsCoprime u (v : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Nat.Coprime] using z.im.reduced)
      have hcop : IsCoprime ((v : ℤ) ^ 2) (u ^ 2) := hcop0.symm.pow_left.pow_right
      have h2 : (v : ℤ) ^ 2 ∣ (d : ℤ) := hcop.dvd_of_dvd_mul_right h1
      exact_mod_cast h2
    have hv_unit : IsUnit v := hsf v (by simpa [sq] using hv2_dvd)
    have hv1 : v = 1 := Nat.isUnit_iff.mp hv_unit
    have him : (u : ℚ) = z.im := by rw [← Rat.num_div_den z.im]; simp [u, v, hv1]
    -- Now 4 * n = t^2 + d * u^2, so t ≡ u (mod 2), hence z.re = (t - u) / 2 ∈ ℤ
    have hmod4 : 4 * n = t ^ 2 + (d : ℤ) * u ^ 2 := by
      have : (v : ℤ) = 1 := by exact_mod_cast hv1
      rw [this, one_pow, one_mul] at hrelZ
      linarith
    have heven : 2 ∣ (t - u) := by
      have hd_odd : (d : ℤ) % 2 = 1 := by omega
      have h0 : (t ^ 2 + (d : ℤ) * u ^ 2) % 2 = 0 := by omega
      have ht_mod : t % 2 = u % 2 := by
        have h1 : t % 2 = 0 ∨ t % 2 = 1 := by omega
        have h2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · omega
        · have : (t ^ 2 + (d : ℤ) * u ^ 2) % 2 = 1 := by
            simp [sq, Int.add_emod, Int.mul_emod, h1, h2, hd_odd]
          omega
        · have : (t ^ 2 + (d : ℤ) * u ^ 2) % 2 = 1 := by
            simp [sq, Int.add_emod, Int.mul_emod, h1, h2, hd_odd]
          omega
        · omega
      omega
    obtain ⟨a, ha⟩ := heven
    have hre : (a : ℚ) = z.re := by
      have ht' : (t : ℚ) = 2 * z.re + (u : ℚ) := by
        rw [ht, QuadraticAlgebra.trace_def, him]; ring
      have haQ : (t : ℚ) - (u : ℚ) = 2 * (a : ℚ) := by exact_mod_cast ha
      linarith
    exact ⟨⟨a, hre⟩, ⟨u, him⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hz_eq : z = (a : QuadField m) + (b : QuadField m) * QuadraticAlgebra.omega := by
      ext
      · simp [ha]
      · simp [hb]
    rw [hz_eq]
    exact IsIntegral.add (isIntegral_intCast a) (IsIntegral.mul (isIntegral_intCast b) (omega_isIntegral m))

private noncomputable def quadTheta {d : ℕ} (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    letI := quadField_no_root (show 1 ≤ m by omega)
    𝓞 (QuadField m) :=
  let m := (d + 1) / 4
  letI := quadField_no_root (show 1 ≤ m by omega)
  ⟨QuadraticAlgebra.omega, (mem_ringOfIntegers_iff hd8 hsf QuadraticAlgebra.omega).mpr
    ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩⟩

private noncomputable def quadIntBasis {d : ℕ} (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    letI := quadField_no_root (show 1 ≤ m by omega)
    Module.Basis (Fin 2) ℤ (𝓞 (QuadField m)) :=
  let m := (d + 1) / 4
  letI := quadField_no_root (show 1 ≤ m by omega)
  have hmem := mem_ringOfIntegers_iff hd8 hsf
  let toFun : 𝓞 (QuadField m) → (Fin 2 → ℤ) := fun z i =>
    match i with
    | 0 => ((hmem z.1).mp z.2).1.choose
    | 1 => ((hmem z.1).mp z.2).2.choose
  have hre : ∀ z : 𝓞 (QuadField m), (toFun z 0 : ℚ) = z.1.re := fun z =>
    ((hmem z.1).mp z.2).1.choose_spec
  have him : ∀ z : 𝓞 (QuadField m), (toFun z 1 : ℚ) = z.1.im := fun z =>
    ((hmem z.1).mp z.2).2.choose_spec
  let e : 𝓞 (QuadField m) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := toFun
      invFun := fun f =>
        ⟨⟨(f 0 : ℚ), (f 1 : ℚ)⟩, (hmem ⟨(f 0 : ℚ), (f 1 : ℚ)⟩).mpr ⟨⟨f 0, rfl⟩, ⟨f 1, rfl⟩⟩⟩
      map_add' := fun x y => by
        ext i; fin_cases i
        · exact_mod_cast (show ((toFun (x + y) 0 : ℤ) : ℚ) = (toFun x 0 : ℚ) + (toFun y 0 : ℚ) by
            rw [hre, hre, hre]; rfl)
        · exact_mod_cast (show ((toFun (x + y) 1 : ℤ) : ℚ) = (toFun x 1 : ℚ) + (toFun y 1 : ℚ) by
            rw [him, him, him]; rfl)
      map_smul' := fun c x => by
        ext i; fin_cases i
        · exact_mod_cast (show ((toFun (c • x) 0 : ℤ) : ℚ) = (c : ℚ) * (toFun x 0 : ℚ) by
            rw [hre, hre]; change (c • x.1).re = _; simp)
        · exact_mod_cast (show ((toFun (c • x) 1 : ℤ) : ℚ) = (c : ℚ) * (toFun x 1 : ℚ) by
            rw [him, him]; change (c • x.1).im = _; simp)
      left_inv := fun x => by
        apply Subtype.ext; ext
        · exact hre x
        · exact him x
      right_inv := fun f => by
        ext i; fin_cases i
        · exact Int.cast_injective (α := ℚ) (hre ⟨⟨(f 0 : ℚ), (f 1 : ℚ)⟩, (hmem ⟨(f 0 : ℚ), (f 1 : ℚ)⟩).mpr ⟨⟨f 0, rfl⟩, ⟨f 1, rfl⟩⟩⟩)
        · exact Int.cast_injective (α := ℚ) (him ⟨⟨(f 0 : ℚ), (f 1 : ℚ)⟩, (hmem ⟨(f 0 : ℚ), (f 1 : ℚ)⟩).mpr ⟨⟨f 0, rfl⟩, ⟨f 1, rfl⟩⟩⟩) }
  Module.Basis.ofEquivFun e

private lemma quadIntBasis_vals {d : ℕ} (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    quadIntBasis hd8 hsf 0 = 1 ∧ quadIntBasis hd8 hsf 1 = quadTheta hd8 hsf := by
  intro m _
  constructor
  · dsimp only [quadIntBasis]; rw [Module.Basis.coe_ofEquivFun]
    apply Subtype.ext; apply QuadraticAlgebra.ext
    · change (((Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) 0 : ℤ) : ℚ) = 1; simp
    · change (((Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) 1 : ℤ) : ℚ) = 0; simp
  · dsimp only [quadIntBasis]; rw [Module.Basis.coe_ofEquivFun]
    apply Subtype.ext; apply QuadraticAlgebra.ext
    · change (((Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) 0 : ℤ) : ℚ) = 0; simp
    · change (((Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) 1 : ℤ) : ℚ) = 1; simp

private lemma quadTheta_adjoin_eq_top {d : ℕ} (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    Algebra.adjoin ℤ ({quadTheta hd8 hsf} : Set (𝓞 (QuadField m))) = ⊤ := by
  intro m _
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_ringOfIntegers_iff hd8 hsf z.1).mp z.2
  have hz : z = algebraMap ℤ (𝓞 (QuadField m)) a +
      algebraMap ℤ (𝓞 (QuadField m)) b * quadTheta hd8 hsf := by
    let f : 𝓞 (QuadField m) →+* QuadField m := algebraMap (𝓞 (QuadField m)) (QuadField m)
    apply (show Function.Injective f from Subtype.val_injective)
    rw [map_add, map_mul, eq_intCast, eq_intCast, map_intCast, map_intCast]
    apply QuadraticAlgebra.ext
    · change z.1.re = ((a : QuadField m) + (b : QuadField m) * QuadraticAlgebra.omega).re
      simp [ha]
    · change z.1.im = ((a : QuadField m) + (b : QuadField m) * QuadraticAlgebra.omega).im
      simp [hb]
  rw [hz]
  exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ a)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b) (Algebra.subset_adjoin rfl))

private lemma quadTheta_exponent_eq_one {d : ℕ} (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    RingOfIntegers.exponent (quadTheta hd8 hsf) = 1 := by
  intro m _
  exact RingOfIntegers.exponent_eq_one_iff.mpr (quadTheta_adjoin_eq_top hd8 hsf)

private lemma quadTheta_minpoly {d : ℕ} (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    minpoly ℤ (quadTheta hd8 hsf) = X ^ 2 - X + C (m : ℤ) := by
  intro m _
  have hP_mon : (X ^ 2 - X + C (m : ℤ) : ℤ[X]).Monic := by
    have hdeg : (X - C (m : ℤ) : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
      calc (X - C (m : ℤ) : ℤ[X]).degree ≤ max (X : ℤ[X]).degree (C (m : ℤ) : ℤ[X]).degree :=
            Polynomial.degree_sub_le _ _
        _ ≤ 1 := max_le (by simp) (Polynomial.degree_C_le.trans (by decide))
        _ < 2 := by decide
        _ = (X ^ 2 : ℤ[X]).degree := by simp
    rw [show (X ^ 2 - X + C (m : ℤ) : ℤ[X]) = X ^ 2 - (X - C (m : ℤ)) by ring]
    exact (Polynomial.monic_X_pow 2).sub_of_left hdeg
  have hP_root : aeval (quadTheta hd8 hsf) (X ^ 2 - X + C (m : ℤ)) = 0 := by
    apply Subtype.ext
    simp only [map_add, map_sub, map_pow, aeval_X, map_natCast]
    change (QuadraticAlgebra.omega : QuadField m) ^ 2 - QuadraticAlgebra.omega + (m : QuadField m) = 0
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp
  have hdvd : minpoly ℤ (quadTheta hd8 hsf) ∣ X ^ 2 - X + C (m : ℤ) :=
    minpoly.isIntegrallyClosed_dvd (quadTheta hd8 hsf).isIntegral hP_root
  have hmon : (minpoly ℤ (quadTheta hd8 hsf)).Monic :=
    minpoly.monic (quadTheta hd8 hsf).isIntegral
  have hdegP : (X ^ 2 - X + C (m : ℤ) : ℤ[X]).natDegree = 2 := by
    rw [show (X ^ 2 - X + C (m : ℤ) : ℤ[X]) = X ^ 2 - (X - C (m : ℤ)) by ring]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · calc (X - C (m : ℤ) : ℤ[X]).natDegree ≤ max (X : ℤ[X]).natDegree (C (m : ℤ) : ℤ[X]).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ = 1 := by simp
        _ < (X ^ 2 : ℤ[X]).natDegree := by simp
  have hdeg_ge : 2 ≤ (minpoly ℤ (quadTheta hd8 hsf)).natDegree := by
    by_contra hlt
    have hpos : 0 < (minpoly ℤ (quadTheta hd8 hsf)).natDegree :=
      minpoly.natDegree_pos (quadTheta hd8 hsf).isIntegral
    have hdeg1 : (minpoly ℤ (quadTheta hd8 hsf)).natDegree = 1 := by omega
    have hlin := Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hdeg1.le)
    have hl1 : (minpoly ℤ (quadTheta hd8 hsf)).coeff 1 = 1 := by
      simpa [hdeg1] using hmon.coeff_natDegree
    rw [hl1, map_one, one_mul] at hlin
    have hroot0 := minpoly.aeval ℤ (quadTheta hd8 hsf)
    rw [hlin] at hroot0
    simp only [map_add, aeval_X, eq_intCast] at hroot0
    have hrootK := congrArg (algebraMap (𝓞 (QuadField m)) (QuadField m)) hroot0
    rw [map_add, map_intCast, map_zero] at hrootK
    have him := congrArg QuadraticAlgebra.im hrootK
    change (QuadraticAlgebra.omega + ((minpoly ℤ (quadTheta hd8 hsf)).coeff 0 : QuadField m)).im = 0 at him
    simp at him
  have hdeg_eq : (minpoly ℤ (quadTheta hd8 hsf)).natDegree = (X ^ 2 - X + C (m : ℤ) : ℤ[X]).natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP_mon.ne_zero
    omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon hP_mon hdvd hdeg_eq.ge).symm

private lemma quadField_discr {d : ℕ} (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    let _ : NumberField (QuadField m) := quadField_numberField (by omega)
    NumberField.discr (QuadField m) = -(d : ℤ) := by
  intro m _ _
  let b := quadIntBasis hd8 hsf
  rw [← NumberField.discr_eq_discr (QuadField m) b, Algebra.discr_def, Matrix.det_fin_two]
  have htr : ∀ z : 𝓞 (QuadField m),
      ((Algebra.trace ℤ (𝓞 (QuadField m)) z : ℤ) : ℚ) = z.1.trace := fun z =>
    (Algebra.coe_trace_int (K := QuadField m) (x := z)).trans (quadField_trace_eq m z.1)
  have h00 : Algebra.trace ℤ (𝓞 (QuadField m)) (b 0 * b 0) = 2 := by
    apply Int.cast_injective (α := ℚ)
    rw [htr, (quadIntBasis_vals hd8 hsf).1, mul_one]
    change (1 : QuadField m).trace = 2
    rw [QuadraticAlgebra.trace_def]
    change 2 * (1 : ℚ) + 1 * 0 = 2
    norm_num
  have h01 : Algebra.trace ℤ (𝓞 (QuadField m)) (b 0 * b 1) = 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [htr, (quadIntBasis_vals hd8 hsf).1, (quadIntBasis_vals hd8 hsf).2, one_mul]
    change QuadraticAlgebra.omega.trace = 1
    rw [QuadraticAlgebra.trace_def]; simp
  have h10 : Algebra.trace ℤ (𝓞 (QuadField m)) (b 1 * b 0) = 1 := by
    rw [mul_comm]; exact h01
  have h11 : Algebra.trace ℤ (𝓞 (QuadField m)) (b 1 * b 1) = 1 - 2 * (m : ℤ) := by
    have hQ : ((Algebra.trace ℤ (𝓞 (QuadField m)) (b 1 * b 1) : ℤ) : ℚ) = 1 - 2 * (m : ℚ) := by
      rw [htr]
      have hb1 : (b 1).1 = QuadraticAlgebra.omega := by
        rw [(quadIntBasis_vals hd8 hsf).2]; rfl
      change ((b 1).1 * (b 1).1).trace = _
      rw [hb1, QuadraticAlgebra.omega_mul_omega_eq_mk, QuadraticAlgebra.trace_def]
      ring
    exact_mod_cast hQ
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h00, h01, h10, h11]
  have h4m : 4 * m = d + 1 := by omega
  omega

private lemma quadField_places_and_regulator {d : ℕ} (hd8 : d % 8 = 7) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    let _ : NumberField (QuadField m) := quadField_numberField (by omega)
    NumberField.InfinitePlace.nrRealPlaces (QuadField m) = 0 ∧
    NumberField.InfinitePlace.nrComplexPlaces (QuadField m) = 1 ∧
    NumberField.Units.regulator (QuadField m) = 1 := by
  intro m _ _
  have hno_real : IsEmpty {φ : QuadField m →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} := by
    refine ⟨fun ⟨φ, hφ⟩ => ?_⟩
    let α : QuadField m := ⟨-1, 2⟩
    have hα2 : α ^ 2 = -(d : QuadField m) := by
      have h4m : (4 * (m : ℚ)) = (d : ℚ) + 1 := by exact_mod_cast (show 4 * m = d + 1 by omega)
      rw [sq]
      apply QuadraticAlgebra.ext
      · simp [α]; linarith
      · simp [α]; norm_num
    have hre : (φ α).im = 0 := by
      have hconj := NumberField.ComplexEmbedding.isReal_iff.mp hφ
      have h1 : starRingEnd ℂ (φ α) = φ α := by
        have := congrFun (congrArg DFunLike.coe hconj) α
        simpa using this
      exact Complex.conj_eq_iff_im.mp h1
    have hsq : ((φ α).re : ℂ) ^ 2 = -(d : ℂ) := by
      have h1 : φ α = ((φ α).re : ℂ) := Complex.ext rfl (by simp [hre])
      rw [← h1, ← map_pow, hα2, map_neg, map_natCast]
    have hsqR : (φ α).re ^ 2 = -(d : ℝ) := by exact_mod_cast hsq
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    nlinarith [sq_nonneg (φ α).re]
  have hnr0 : NumberField.InfinitePlace.nrRealPlaces (QuadField m) = 0 := by
    rw [← NumberField.InfinitePlace.card_real_embeddings, Fintype.card_eq_zero]
  have hnc1 : NumberField.InfinitePlace.nrComplexPlaces (QuadField m) = 1 := by
    have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (QuadField m)
    rw [hnr0, quadField_finrank] at h
    omega
  have hcard1 : Fintype.card (NumberField.InfinitePlace (QuadField m)) = 1 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hnr0, hnc1]
  have hrank0 : NumberField.Units.rank (QuadField m) = 0 := by
    rw [NumberField.Units.rank, hcard1]
  have hreg1 : NumberField.Units.regulator (QuadField m) = 1 := by
    obtain ⟨w'⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (NumberField.InfinitePlace (QuadField m)))
    have hempty : IsEmpty {w : NumberField.InfinitePlace (QuadField m) // w ≠ w'} := by
      refine ⟨fun ⟨w, hne⟩ => hne ?_⟩
      have : Subsingleton (NumberField.InfinitePlace (QuadField m)) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      exact Subsingleton.elim w w'
    have e : {w : NumberField.InfinitePlace (QuadField m) // w ≠ w'} ≃ Fin (NumberField.Units.rank (QuadField m)) := by
      rw [hrank0]
      exact Equiv.equivOfIsEmpty _ _
    rw [NumberField.Units.regulator_eq_det (QuadField m) w' e, Matrix.det_isEmpty, abs_one]
  exact ⟨hnr0, hnc1, hreg1⟩

private lemma quadField_torsionOrder {d : ℕ} (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    let _ : NumberField (QuadField m) := quadField_numberField (by omega)
    NumberField.Units.torsionOrder (QuadField m) = 2 := by
  intro m _ _
  have h4m : 4 * m = d + 1 := by omega
  have hd7 : 7 ≤ d := by omega
  -- Every unit of 𝓞 K is ±1
  have hunit_pm : ∀ u : (𝓞 (QuadField m))ˣ, u = 1 ∨ u = -1 := by
    intro u
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_ringOfIntegers_iff hd8 hsf u.1.1).mp u.1.2
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := (mem_ringOfIntegers_iff hd8 hsf u⁻¹.1.1).mp u⁻¹.1.2
    have hmul : (u.1.1 : QuadField m).norm * (u⁻¹.1.1 : QuadField m).norm = 1 := by
      rw [← map_mul]
      have : (u.1.1 : QuadField m) * u⁻¹.1.1 = 1 := by
        exact_mod_cast congrArg Subtype.val u.mul_inv
      rw [this, map_one]
    have hnu : (u.1.1 : QuadField m).norm = ((a ^ 2 + a * b + (m : ℤ) * b ^ 2 : ℤ) : ℚ) := by
      rw [QuadraticAlgebra.norm_def, ← ha, ← hb]; push_cast; ring
    have hnv : (u⁻¹.1.1 : QuadField m).norm = ((a' ^ 2 + a' * b' + (m : ℤ) * b' ^ 2 : ℤ) : ℚ) := by
      rw [QuadraticAlgebra.norm_def, ← ha', ← hb']; push_cast; ring
    have hmulQ : (((a ^ 2 + a * b + (m : ℤ) * b ^ 2) * (a' ^ 2 + a' * b' + (m : ℤ) * b' ^ 2) : ℤ) : ℚ) = 1 := by
      rw [Int.cast_mul, ← hnu, ← hnv]; exact hmul
    have hmulZ : (a ^ 2 + a * b + (m : ℤ) * b ^ 2) * (a' ^ 2 + a' * b' + (m : ℤ) * b' ^ 2) = 1 := by
      exact_mod_cast hmulQ
    have h4n : 4 * (a ^ 2 + a * b + (m : ℤ) * b ^ 2) = (2 * a + b) ^ 2 + (d : ℤ) * b ^ 2 := by
      have : (4 * (m : ℤ)) = (d : ℤ) + 1 := by exact_mod_cast h4m
      nlinarith
    have hpos : 0 ≤ a ^ 2 + a * b + (m : ℤ) * b ^ 2 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    have hnorm1 : a ^ 2 + a * b + (m : ℤ) * b ^ 2 = 1 := by
      have := Int.eq_one_or_neg_one_of_mul_eq_one hmulZ
      omega
    have hb0 : b = 0 := by
      by_contra hbn
      have hb2 : 1 ≤ b ^ 2 := by
        rcases (by omega : 1 ≤ b ∨ b ≤ -1) with h | h <;> nlinarith
      have : (d : ℤ) * b ^ 2 ≥ 7 := by nlinarith
      nlinarith [sq_nonneg (2 * a + b)]
    subst hb0
    have ha1 : a = 1 ∨ a = -1 := by
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hnorm1
      exact sq_eq_one_iff.mp hnorm1
    rcases ha1 with rfl | rfl
    · left; ext1; apply Subtype.ext; apply QuadraticAlgebra.ext
      · rw [← ha]; rfl
      · rw [← hb]; rfl
    · right; ext1; apply Subtype.ext; apply QuadraticAlgebra.ext
      · rw [← ha]; change (-1 : ℚ) = -(1 : QuadField m).re; simp; rfl
      · rw [← hb]; change (0 : ℚ) = -(1 : QuadField m).im; simp; rfl
  -- So torsion K has card 2
  have htor_eq : ∀ u : NumberField.Units.torsion (QuadField m), u.1 = 1 ∨ u.1 = -1 :=
    fun u => hunit_pm u.1
  have hneg_mem : (-1 : (𝓞 (QuadField m))ˣ) ∈ NumberField.Units.torsion (QuadField m) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h1_mem : (1 : (𝓞 (QuadField m))ˣ) ∈ NumberField.Units.torsion (QuadField m) :=
    Subgroup.one_mem _
  have hne : (⟨1, h1_mem⟩ : NumberField.Units.torsion (QuadField m)) ≠ ⟨-1, hneg_mem⟩ := by
    intro h
    have hval := congrArg (fun x : NumberField.Units.torsion (QuadField m) => x.1.1.1.re) h
    change (1 : ℚ) = -1 at hval
    norm_num at hval
  let _ := Fintype.ofFinite (NumberField.Units.torsion (QuadField m))
  have heq : (Finset.univ : Finset (NumberField.Units.torsion (QuadField m))) =
      {⟨1, h1_mem⟩, ⟨-1, hneg_mem⟩} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    exact htor_eq u
  unfold NumberField.Units.torsionOrder
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, heq, Finset.card_pair hne]

private lemma quadField_dedekindZeta_residue {d : ℕ} (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    let _ : NumberField (QuadField m) := quadField_numberField (by omega)
    NumberField.dedekindZeta_residue (QuadField m) =
      Real.pi * (NumberField.classNumber (QuadField m) : ℝ) / Real.sqrt (d : ℝ) := by
  intro m _ _
  obtain ⟨hnr, hnc, hreg⟩ := quadField_places_and_regulator hd8
  have htor : NumberField.Units.torsionOrder (QuadField m) = 2 := quadField_torsionOrder hd8 hsf
  have hdiscr : NumberField.discr (QuadField m) = -(d : ℤ) := quadField_discr hd8 hsf
  rw [NumberField.dedekindZeta_residue_def, hnr, hnc, hreg, htor, hdiscr]
  simp only [pow_zero, pow_one, one_mul, mul_one, Int.cast_neg, Int.cast_natCast, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), Nat.cast_ofNat]
  ring

-- ============================================================================
-- Section 2: Quadratic character χ mod d and Kummer-Dedekind ideal counting
-- ============================================================================

private noncomputable def quadChar (d : ℕ) [NeZero d] : DirichletCharacter ℂ d :=
  { toFun := fun a => (jacobiSym (a.val : ℤ) d : ℂ)
    map_one' := by
      have hd1 : (1 : ZMod d).val = 1 % d := by
        rw [show (1 : ZMod d) = ((1 : ℕ) : ZMod d) by simp, ZMod.val_natCast]
      rw [hd1]
      by_cases h1 : d = 1
      · subst h1; simp
      · have hlt : 1 < d := by have := NeZero.pos d; omega
        rw [Nat.mod_eq_of_lt hlt]; simp
    map_mul' := fun a b => by
      rw [ZMod.val_mul]
      have hmod : jacobiSym (((a.val * b.val) % d : ℕ) : ℤ) d =
          jacobiSym ((a.val : ℤ) * (b.val : ℤ)) d := by
        rw [Int.natCast_emod, ← jacobiSym.mod_left]; simp
      rw [hmod, jacobiSym.mul_left, Int.cast_mul]
    map_nonunit' := fun a ha => by
      have hnc : ¬ Nat.Coprime a.val d := by
        intro hc
        have hu : IsUnit (a.val : ZMod d) := (ZMod.isUnit_iff_coprime a.val d).mpr hc
        rw [ZMod.natCast_zmod_val] at hu
        exact ha hu
      have hgcd : (a.val : ℤ).gcd d ≠ 1 := by
        change a.val.gcd d ≠ 1; exact hnc
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr hgcd, Int.cast_zero] }

private lemma quadChar_apply_nat {d : ℕ} [NeZero d] (n : ℕ) :
    quadChar d (n : ZMod d) = (jacobiSym (n : ℤ) d : ℂ) := by
  change (jacobiSym (((n : ZMod d).val : ℕ) : ℤ) d : ℂ) = _
  rw [ZMod.val_natCast, Int.natCast_emod, ← jacobiSym.mod_left]

private lemma quadChar_apply_int {d : ℕ} [NeZero d] (n : ℤ) :
    quadChar d (n : ZMod d) = (jacobiSym n d : ℂ) := by
  change (jacobiSym (((n : ZMod d).val : ℕ) : ℤ) d : ℂ) = _
  have hmod : (((n : ZMod d).val : ℕ) : ℤ) % (d : ℤ) = n % (d : ℤ) := by
    have h0 : (((((n : ZMod d).val : ℕ) : ℤ) - n : ℤ) : ZMod d) = 0 := by simp
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd ((((n : ZMod d).val : ℕ) : ℤ) - n) d).mp h0
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left]

private lemma quadChar_odd {d : ℕ} [NeZero d] (hd8 : d % 8 = 7) :
    (quadChar d).Odd := by
  change quadChar d (-1 : ZMod d) = -1
  rw [show (-1 : ZMod d) = ((-1 : ℤ) : ZMod d) by simp, quadChar_apply_int,
    jacobiSym.at_neg_one ⟨d / 2, by omega⟩]
  have hd4Z : (d : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod, show d % 4 = 3 by omega]; rfl
  have hχ4 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rw [hd4Z, hχ4]; norm_num

private lemma quadChar_ne_one {d : ℕ} [NeZero d] (hd8 : d % 8 = 7) :
    quadChar d ≠ 1 := by
  intro h
  have h1 : quadChar d (-1 : ZMod d) = -1 := quadChar_odd hd8
  rw [h, MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1

private lemma quadChar_inv {d : ℕ} [NeZero d] : (quadChar d)⁻¹ = quadChar d := by
  refine DFunLike.ext _ _ fun a => ?_
  by_cases ha : IsUnit a
  · have hsq : quadChar d a * quadChar d a = 1 := by
      rw [← map_mul]
      change (jacobiSym (((a * a).val : ℕ) : ℤ) d : ℂ) = 1
      rw [ZMod.val_mul, Int.natCast_emod, ← jacobiSym.mod_left, Nat.cast_mul, jacobiSym.mul_left]
      have hcop : Nat.Coprime a.val d := (ZMod.isUnit_iff_coprime a.val d).mp (by simpa using ha)
      have hne : jacobiSym (a.val : ℤ) d ≠ 0 := fun h0 =>
        (jacobiSym.eq_zero_iff_not_coprime.mp h0) (by change a.val.gcd d = 1; exact hcop)
      rcases jacobiSym.trichotomy (a.val : ℤ) d with h0 | h1 | hm1
      · exact absurd h0 hne
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hinv : quadChar d a * (quadChar d)⁻¹ a = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply ha]
    have hne0 : quadChar d a ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
    exact mul_left_cancel₀ hne0 (hinv.trans hsq.symm)
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha]

private lemma quadChar_at_two {d : ℕ} [NeZero d] (hd8 : d % 8 = 7) :
    jacobiSym 2 d = 1 := by
  rw [jacobiSym.at_two ⟨d / 2, by omega⟩]
  have hd8Z : (d : ZMod 8) = 7 := by rw [← ZMod.natCast_mod, hd8]; rfl
  rw [hd8Z]; decide

private lemma quadChar_isPrimitive {d : ℕ} [NeZero d] (hd8 : d % 8 = 7)
    (hdf : Nat.Prime d ∨ ∃ p : ℕ, Nat.Prime p ∧ d = 3 * p) :
    (quadChar d).IsPrimitive := by
  change (quadChar d).conductor = d
  have hdvd : (quadChar d).conductor ∣ d := DirichletCharacter.conductor_dvd_level _
  have hne1 : (quadChar d).conductor ≠ 1 := by
    intro h1
    have hf : (quadChar d).FactorsThrough 1 := h1 ▸ DirichletCharacter.factorsThrough_conductor _
    exact quadChar_ne_one hd8 ((DirichletCharacter.factorsThrough_one_iff _).mp hf)
  rcases hdf with hp | ⟨p, hp, rfl⟩
  · exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  · have hp3 : p ≠ 3 := by rintro rfl; omega
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hcop3p : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd).mpr fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    -- Show conductor ≠ 3 and conductor ≠ p
    have hne3 : (quadChar (3 * p)).conductor ≠ 3 := by
      intro h3
      have hf := h3 ▸ DirichletCharacter.factorsThrough_conductor (quadChar (3 * p))
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (dvd_mul_right 3 p)] at hf
      have _ : Fact p.Prime := ⟨hp⟩
      -- Find a non-square mod p via FiniteField.exists_nonsquare
      have hex_nsq : ∃ b : ℕ, legendreSym p b = -1 := by
        obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod p)
          (by rw [ZMod.ringChar_zmod_n]; exact hp2)
        refine ⟨x.val, ?_⟩
        rw [legendreSym.eq_neg_one_iff]
        simpa using hx
      obtain ⟨b, hb⟩ := hex_nsq
      obtain ⟨a, ha3, hap⟩ := Nat.chineseRemainder hcop3p 1 b
      have ha_cop3 : Nat.Coprime a 3 := by
        have hmod3 : a % 3 = 1 := by simpa [Nat.ModEq] using ha3
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod3]; norm_num
      have ha_copp : Nat.Coprime a p := by
        have hnz : (b : ZMod p) ≠ 0 := fun h0 => by
          have h0' : ((b : ℤ) : ZMod p) = 0 := by simpa using h0
          rw [← legendreSym.eq_zero_iff] at h0'; rw [h0'] at hb; norm_num at hb
        have hndvd : ¬ p ∣ b := fun h => hnz ((ZMod.natCast_eq_zero_iff b p).mpr h)
        have hndvd_a : ¬ p ∣ a := fun h => hndvd ((hap.dvd_iff (dvd_refl p)).mp h)
        exact (hp.coprime_iff_not_dvd.mpr hndvd_a).symm
      have ha_unit : IsUnit (a : ZMod (3 * p)) :=
        (ZMod.isUnit_iff_coprime a (3 * p)).mpr (ha_cop3.mul_right ha_copp)
      let u := ha_unit.unit
      have hu3 : ZMod.unitsMap (dvd_mul_right 3 p) u = 1 := by
        ext1
        simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, Units.val_one]
        change ZMod.castHom (dvd_mul_right 3 p) (ZMod 3) (a : ZMod (3 * p)) = 1
        rw [map_natCast]
        simpa using (ZMod.natCast_eq_natCast_iff a 1 3).mpr ha3
      have hval1 : quadChar (3 * p) (u : ZMod (3 * p)) = 1 := by
        have hmem : u ∈ (MulChar.toUnitHom (quadChar (3 * p))).ker := hf hu3
        exact congrArg Units.val hmem
      have hvalm1 : quadChar (3 * p) (u : ZMod (3 * p)) = -1 := by
        change quadChar (3 * p) (a : ZMod (3 * p)) = -1
        rw [quadChar_apply_nat, jacobiSym.mul_right]
        have hj3 : jacobiSym (a : ℤ) 3 = 1 := by
          rw [jacobiSym.mod_left, show (a : ℤ) % ((3 : ℕ) : ℤ) = 1 by
            have : a % 3 = 1 := by simpa [Nat.ModEq] using ha3
            omega]
          simp
        have hjp : jacobiSym (a : ℤ) p = -1 := by
          rw [jacobiSym.mod_left, show (a : ℤ) % p = (b : ℤ) % p by
            have : a % p = b % p := hap
            omega, ← jacobiSym.mod_left, ← jacobiSym.legendreSym.to_jacobiSym]
          exact hb
        rw [hj3, hjp]; norm_num
      rw [hval1] at hvalm1; norm_num at hvalm1
    have hnep : (quadChar (3 * p)).conductor ≠ p := by
      intro hcp
      have _ : NeZero p := ⟨hp.ne_zero⟩
      have hf := hcp ▸ DirichletCharacter.factorsThrough_conductor (quadChar (3 * p))
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (dvd_mul_left p 3)] at hf
      obtain ⟨a, ha3, hap⟩ := Nat.chineseRemainder hcop3p 2 1
      have ha_cop3 : Nat.Coprime a 3 := by
        have hmod3 : a % 3 = 2 := by simpa [Nat.ModEq] using ha3
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod3]; norm_num
      have ha_copp : Nat.Coprime a p := by
        have hmodp : a % p = 1 := by
          have : a % p = 1 % p := hap
          rw [Nat.mod_eq_of_lt hp.one_lt] at this; exact this
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmodp]; norm_num
      have ha_unit : IsUnit (a : ZMod (3 * p)) :=
        (ZMod.isUnit_iff_coprime a (3 * p)).mpr (ha_cop3.mul_right ha_copp)
      let u := ha_unit.unit
      have hup : ZMod.unitsMap (dvd_mul_left p 3) u = 1 := by
        ext1
        simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, Units.val_one]
        change ZMod.castHom (dvd_mul_left p 3) (ZMod p) (a : ZMod (3 * p)) = 1
        rw [map_natCast]
        simpa using (ZMod.natCast_eq_natCast_iff a 1 p).mpr hap
      have hval1 : quadChar (3 * p) (u : ZMod (3 * p)) = 1 := by
        have hmem : u ∈ (MulChar.toUnitHom (quadChar (3 * p))).ker := hf hup
        exact congrArg Units.val hmem
      have hvalm1 : quadChar (3 * p) (u : ZMod (3 * p)) = -1 := by
        change quadChar (3 * p) (a : ZMod (3 * p)) = -1
        rw [quadChar_apply_nat, jacobiSym.mul_right]
        have hj3 : jacobiSym (a : ℤ) 3 = -1 := by
          rw [jacobiSym.mod_left, show (a : ℤ) % ((3 : ℕ) : ℤ) = 2 by
            have : a % 3 = 2 := by simpa [Nat.ModEq] using ha3
            omega, jacobiSym.at_two (by decide : Odd 3)]
          decide
        have hjp : jacobiSym (a : ℤ) p = 1 := by
          rw [jacobiSym.mod_left, show (a : ℤ) % p = 1 by
            have : a % p = 1 % p := hap
            rw [Nat.mod_eq_of_lt hp.one_lt] at this
            omega]
          simp
        rw [hj3, hjp]; norm_num
      rw [hval1] at hvalm1; norm_num at hvalm1
    -- Divisors of 3 * p are 1, 3, p, 3 * p
    have hcases : ∀ c, c ∣ 3 * p → c = 1 ∨ c = 3 ∨ c = p ∨ c = 3 * p := by
      intro c hc
      by_cases h3c : 3 ∣ c
      · obtain ⟨k, rfl⟩ := h3c
        have hkp : k ∣ p := (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp hc
        rcases hp.eq_one_or_self_of_dvd k hkp with rfl | rfl
        · right; left; simp
        · right; right; right; rfl
      · have hcop3c : Nat.Coprime 3 c := Nat.prime_three.coprime_iff_not_dvd.mpr h3c
        have hcp : c ∣ p := hcop3c.symm.dvd_of_dvd_mul_left hc
        rcases hp.eq_one_or_self_of_dvd c hcp with rfl | rfl
        · left; rfl
        · right; right; left; rfl
    rcases hcases _ hdvd with h | h | h | h
    · exact absurd h hne1
    · exact absurd h hne3
    · exact absurd h hnep
    · exact h

-- Splitting of X^2 - X + m mod q and prime-power ideal counting
private lemma prime_splitting_count {d : ℕ} [NeZero d] (hd8 : d % 8 = 7) (hsf : Squarefree d)
    (q : ℕ) (hq : Nat.Prime q) (e : ℕ) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    let _ : NumberField (QuadField m) := quadField_numberField (by omega)
    (Nat.card {I : Ideal (𝓞 (QuadField m)) // Ideal.absNorm I = q ^ e} : ℂ) =
      ∑ j ∈ Finset.range (e + 1), (quadChar d (q : ZMod d)) ^ j := by
  intro m _ _
  have _ : Fact q.Prime := ⟨hq⟩
  have h4m : 4 * m = d + 1 := by omega
  have h2m : 2 ∣ m := ⟨(d + 1) / 8, by omega⟩
  let θ := quadTheta hd8 hsf
  have hexp : ¬ q ∣ RingOfIntegers.exponent θ := by
    rw [quadTheta_exponent_eq_one hd8 hsf]; exact hq.not_dvd_one
  have hmin : minpoly ℤ θ = X ^ 2 - X + C (m : ℤ) := quadTheta_minpoly hd8 hsf
  let f : (ZMod q)[X] := (minpoly ℤ θ).map (Int.castRingHom (ZMod q))
  have hf_eq : f = X ^ 2 - X + C (m : ZMod q) := by
    dsimp [f]; rw [hmin]
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  have hf_mon : f.Monic := (minpoly.monic θ.isIntegral).map _
  have hf_deg : f.natDegree = 2 := by
    rw [hf_eq, show (X ^ 2 - X + C (m : ZMod q) : (ZMod q)[X]) = X ^ 2 - (X - C (m : ZMod q)) by ring]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · calc (X - C (m : ZMod q) : (ZMod q)[X]).natDegree ≤
            max (X : (ZMod q)[X]).natDegree (C (m : ZMod q) : (ZMod q)[X]).natDegree :=
              Polynomial.natDegree_sub_le _ _
        _ = 1 := by simp
        _ < (X ^ 2 : (ZMod q)[X]).natDegree := by simp
  -- Every ideal of norm q^e is a product of primes over q
  let PrimesQ := Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 (QuadField m))
  have hP_ne_bot : ∀ P : PrimesQ, P.1 ≠ ⊥ := fun P hbot => by
    have _ := P.2.2
    have hlo : Ideal.span {(q : ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 (QuadField m))) P.1 :=
      Ideal.over_def P.1 (Ideal.span {(q : ℤ)})
    rw [hbot] at hlo
    have hq_mem : (q : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 (QuadField m))) (⊥ : Ideal (𝓞 (QuadField m))) := by
      rw [← hlo]; exact Ideal.subset_span rfl
    rw [Ideal.mem_comap, Ideal.mem_bot, map_natCast, Nat.cast_eq_zero] at hq_mem
    exact hq.ne_zero hq_mem
  have hP_norm : ∀ P : PrimesQ, Ideal.absNorm P.1 = q ^ P.1.inertiaDeg ℤ := fun P => by
    have _ := P.2.1
    have _ := P.2.2
    exact (Ideal.pow_inertiaDeg q P.1).symm
  have hnf_prod_eq : ∀ I : Ideal (𝓞 (QuadField m)), I ≠ ⊥ → (normalizedFactors I).prod = I :=
    fun I hI0 => associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
  have hmem_over_aux : ∀ I : Ideal (𝓞 (QuadField m)), Ideal.absNorm I = q ^ e →
      ∀ P ∈ normalizedFactors I, P ∈ PrimesQ := by
    intro I hI P hP
    have hP_prime : Prime P := prime_of_normalized_factor P hP
    have hP_isPrime : P.IsPrime := (Ideal.prime_iff_isPrime hP_prime.ne_zero).mp hP_prime
    have hP_norm_dvd : Ideal.absNorm P ∣ q ^ e := hI ▸ map_dvd Ideal.absNorm (dvd_of_mem_normalizedFactors hP)
    have hq_dvd_norm : q ∣ Ideal.absNorm P := by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq).mp hP_norm_dvd
      have hk0 : k ≠ 0 := by
        rintro rfl; rw [pow_zero, Ideal.absNorm_eq_one_iff] at hk; exact hP_isPrime.ne_top hk
      rw [hk]; exact dvd_pow_self q hk0
    have _ : P.IsMaximal := hP_isPrime.isMaximal hP_prime.ne_zero
    obtain ⟨p', n', _, hp'P, hp'prime, hPeq⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hqp : q = p' :=
      (Nat.prime_dvd_prime_iff_eq hq hp'prime).mp (hq.dvd_of_dvd_pow (hPeq ▸ hq_dvd_norm))
    subst hqp
    refine ⟨hP_isPrime, ?_⟩
    rw [Ideal.liesOver_iff, Ideal.under_def]
    have hmax : (Ideal.span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
    have hle : Ideal.span {(q : ℤ)} ≤ Ideal.comap (algebraMap ℤ (𝓞 (QuadField m))) P := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; simpa using hp'P
    exact hmax.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)) hle
  -- Bijection between ideals of norm q^e and exponent tuples on PrimesQ
  have hbij : {I : Ideal (𝓞 (QuadField m)) // Ideal.absNorm I = q ^ e} ≃
      {v : PrimesQ → ℕ // ∑ P : PrimesQ, v P * P.1.inertiaDeg ℤ = e} := by
    let _ : Fintype PrimesQ := Fintype.ofFinite _
    refine
      { toFun := fun ⟨I, hI⟩ =>
          ⟨fun P => (normalizedFactors I).count P.1, ?_⟩
        invFun := fun ⟨v, hv⟩ =>
          ⟨∏ P : PrimesQ, P.1 ^ (v P), ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · have hI0 : I ≠ ⊥ := fun h => by
        rw [h, Ideal.absNorm_bot] at hI; exact (pow_pos hq.pos e).ne' hI.symm
      have hprod_eq : I = ∏ P : PrimesQ, P.1 ^ ((normalizedFactors I).count P.1) := by
        conv_lhs => rw [← hnf_prod_eq I hI0, Finset.prod_multiset_count (normalizedFactors I)]
        rw [Finset.prod_subset (s₁ := (normalizedFactors I).toFinset)
          (s₂ := (Finset.univ : Finset PrimesQ).image Subtype.val)
          (fun P hP => Finset.mem_image.mpr ⟨⟨P, hmem_over_aux I hI P (Multiset.mem_toFinset.mp hP)⟩, Finset.mem_univ _, rfl⟩)
          (fun P _ hP => by
            rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hP), pow_zero])]
        rw [Finset.prod_image fun _ _ _ _ h => Subtype.ext h]
      have hnorm_eq : Ideal.absNorm I = q ^ (∑ P : PrimesQ, (normalizedFactors I).count P.1 * P.1.inertiaDeg ℤ) := by
        conv_lhs => rw [hprod_eq]
        rw [map_prod]
        calc ∏ P : PrimesQ, Ideal.absNorm (P.1 ^ (normalizedFactors I).count P.1)
            = ∏ P : PrimesQ, q ^ ((normalizedFactors I).count P.1 * P.1.inertiaDeg ℤ) := by
              refine Finset.prod_congr rfl fun P _ => ?_
              rw [map_pow, hP_norm P, ← pow_mul, mul_comm]
          _ = q ^ ∑ P : PrimesQ, (normalizedFactors I).count P.1 * P.1.inertiaDeg ℤ := by
              rw [Finset.prod_pow_eq_pow_sum]
      rw [hI] at hnorm_eq
      exact Nat.pow_right_injective hq.two_le hnorm_eq.symm
    · rw [map_prod]
      calc ∏ P : PrimesQ, Ideal.absNorm (P.1 ^ v P)
          = ∏ P : PrimesQ, q ^ (v P * P.1.inertiaDeg ℤ) := by
            refine Finset.prod_congr rfl fun P _ => ?_
            rw [map_pow, hP_norm P, ← pow_mul, mul_comm]
        _ = q ^ ∑ P : PrimesQ, v P * P.1.inertiaDeg ℤ := by rw [Finset.prod_pow_eq_pow_sum]
        _ = q ^ e := by rw [hv]
    · rintro ⟨I, hI⟩
      apply Subtype.ext
      have hI0 : I ≠ ⊥ := fun h => by
        rw [h, Ideal.absNorm_bot] at hI; exact (pow_pos hq.pos e).ne' hI.symm
      dsimp only
      conv_rhs => rw [← hnf_prod_eq I hI0, Finset.prod_multiset_count (normalizedFactors I)]
      symm
      rw [Finset.prod_subset (s₁ := (normalizedFactors I).toFinset)
        (s₂ := (Finset.univ : Finset PrimesQ).image Subtype.val)
        (fun P hP => Finset.mem_image.mpr ⟨⟨P, hmem_over_aux I hI P (Multiset.mem_toFinset.mp hP)⟩, Finset.mem_univ _, rfl⟩)
        (fun P _ hP => by rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hP), pow_zero])]
      exact Finset.prod_image fun _ _ _ _ h => Subtype.ext h
    · rintro ⟨v, hv⟩
      apply Subtype.ext
      funext P
      dsimp only
      have hne0 : ∀ Q : PrimesQ, Q.1 ^ v Q ≠ ⊥ := fun Q => pow_ne_zero _ (hP_ne_bot Q)
      have hnf_prod : normalizedFactors (∏ Q : PrimesQ, Q.1 ^ v Q) =
          ∑ Q : PrimesQ, Multiset.replicate (v Q) Q.1 := by
        have h1 : ∀ s : Finset PrimesQ, normalizedFactors (∏ Q ∈ s, Q.1 ^ v Q) =
            ∑ Q ∈ s, normalizedFactors (Q.1 ^ v Q) := by
          intro s
          induction s using Finset.induction_on with
          | empty => rw [Finset.prod_empty, Finset.sum_empty, normalizedFactors_one]
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha,
              normalizedFactors_mul (hne0 a) (Finset.prod_ne_zero_iff.mpr fun Q _ => hne0 Q), ih]
        rw [h1 Finset.univ]
        refine Finset.sum_congr rfl fun Q _ => ?_
        have hQ_prime : Prime Q.1 := (Ideal.prime_iff_isPrime (hP_ne_bot Q)).mpr Q.2.1
        rw [normalizedFactors_pow, normalizedFactors_irreducible hQ_prime.irreducible, normalize_eq]
        simp [Multiset.nsmul_singleton]
      rw [hnf_prod, Multiset.count_sum', Finset.sum_eq_single P]
      · simp
      · intro Q _ hQP
        rw [Multiset.count_replicate, if_neg (fun h => hQP (Subtype.ext h))]
      · intro h; exact absurd (Finset.mem_univ P) h
  -- Transfer via primesOverSpanEquivMonicFactorsMod to monic irreducible factors of f
  let eFac := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (θ := θ) (p := q) hexp
  have hdeg_eq : ∀ Q : RingOfIntegers.monicFactorsMod θ q,
      (eFac.symm Q).1.inertiaDeg ℤ = Q.1.natDegree := fun Q =>
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hexp Q.2
  have hbij2 : {v : PrimesQ → ℕ // ∑ P : PrimesQ, v P * P.1.inertiaDeg ℤ = e} ≃
      {v : RingOfIntegers.monicFactorsMod θ q → ℕ // ∑ Q, v Q * Q.1.natDegree = e} :=
    { toFun := fun ⟨v, hv⟩ => ⟨fun Q => v (eFac.symm Q), by
        rw [← hv]
        refine Fintype.sum_equiv eFac.symm _ _ fun Q => by rw [hdeg_eq Q]⟩
      invFun := fun ⟨v, hv⟩ => ⟨fun P => v (eFac P), by
        rw [← hv]
        refine Fintype.sum_equiv eFac _ _ fun P => ?_
        have := hdeg_eq (eFac P)
        rw [Equiv.symm_apply_apply] at this
        rw [this]⟩
      left_inv := fun ⟨v, _⟩ => by ext P; simp
      right_inv := fun ⟨v, _⟩ => by ext Q; simp }
  rw [Nat.card_congr (hbij.trans hbij2)]
  -- Helper: count pairs (a, b) with a + b = e is e + 1
  have hcount2 : ∀ {F1 F2 : (ZMod q)[X]}, F1 ≠ F2 → F1.natDegree = 1 → F2.natDegree = 1 →
      RingOfIntegers.monicFactorsMod θ q = {F1, F2} →
      Nat.card {v : RingOfIntegers.monicFactorsMod θ q → ℕ // ∑ Q, v Q * Q.1.natDegree = e} = e + 1 := by
    intro F1 F2 hne hdeg1 hdeg2 hset
    have h1m : F1 ∈ RingOfIntegers.monicFactorsMod θ q := by rw [hset]; simp
    have h2m : F2 ∈ RingOfIntegers.monicFactorsMod θ q := by rw [hset]; simp
    let q1 : RingOfIntegers.monicFactorsMod θ q := ⟨F1, h1m⟩
    let q2 : RingOfIntegers.monicFactorsMod θ q := ⟨F2, h2m⟩
    have hqne : q1 ≠ q2 := fun h => hne (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset (RingOfIntegers.monicFactorsMod θ q)) = {q1, q2} := by
      ext Q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff]
      have hQ : Q.1 ∈ ({F1, F2} : Finset (ZMod q)[X]) := hset ▸ Q.2
      rwa [Finset.mem_insert, Finset.mem_singleton] at hQ
    have heq_fin : {v : RingOfIntegers.monicFactorsMod θ q → ℕ // ∑ Q, v Q * Q.1.natDegree = e} ≃ Fin (e + 1) :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨v q1, by
            rw [huniv, Finset.sum_pair hqne, hdeg1, hdeg2, mul_one, mul_one] at hv
            omega⟩
        invFun := fun k =>
          ⟨fun Q => if Q = q1 then k.1 else e - k.1, by
            rw [huniv, Finset.sum_pair hqne]; dsimp only
            rw [if_pos rfl, if_neg hqne.symm, hdeg1, hdeg2, mul_one, mul_one]
            omega⟩
        left_inv := fun ⟨v, hv⟩ => by
          ext Q
          rw [huniv, Finset.sum_pair hqne, hdeg1, hdeg2, mul_one, mul_one] at hv
          have hQ : Q = q1 ∨ Q = q2 := by
            have := Finset.mem_univ Q; rw [huniv, Finset.mem_insert, Finset.mem_singleton] at this; exact this
          rcases hQ with rfl | rfl
          · simp
          · simp [hqne.symm]; omega
        right_inv := fun k => by ext; simp }
    rw [Nat.card_congr heq_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcount1_deg1 : ∀ {F1 : (ZMod q)[X]}, F1.natDegree = 1 →
      RingOfIntegers.monicFactorsMod θ q = {F1} →
      Nat.card {v : RingOfIntegers.monicFactorsMod θ q → ℕ // ∑ Q, v Q * Q.1.natDegree = e} = 1 := by
    intro F1 hdeg1 hset
    have h1m : F1 ∈ RingOfIntegers.monicFactorsMod θ q := by rw [hset]; simp
    let q1 : RingOfIntegers.monicFactorsMod θ q := ⟨F1, h1m⟩
    have huniv : (Finset.univ : Finset (RingOfIntegers.monicFactorsMod θ q)) = {q1} := by
      ext Q; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.ext_iff]
      have hQ : Q.1 ∈ ({F1} : Finset (ZMod q)[X]) := hset ▸ Q.2
      rwa [Finset.mem_singleton] at hQ
    have heq_u : {v : RingOfIntegers.monicFactorsMod θ q → ℕ // ∑ Q, v Q * Q.1.natDegree = e} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => e, by rw [huniv, Finset.sum_singleton, hdeg1, mul_one]⟩
        left_inv := fun ⟨v, hv⟩ => by
          ext Q
          rw [huniv, Finset.sum_singleton, hdeg1, mul_one] at hv
          have hQ : Q = q1 := by have := Finset.mem_univ Q; rwa [huniv, Finset.mem_singleton] at this
          rw [hQ]; exact hv.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq_u, Nat.card_unique]
  have hcount1_deg2 : ∀ {F1 : (ZMod q)[X]}, F1.natDegree = 2 →
      RingOfIntegers.monicFactorsMod θ q = {F1} →
      Nat.card {v : RingOfIntegers.monicFactorsMod θ q → ℕ // ∑ Q, v Q * Q.1.natDegree = e} =
        if Even e then 1 else 0 := by
    intro F1 hdeg2 hset
    have h1m : F1 ∈ RingOfIntegers.monicFactorsMod θ q := by rw [hset]; simp
    let q1 : RingOfIntegers.monicFactorsMod θ q := ⟨F1, h1m⟩
    have huniv : (Finset.univ : Finset (RingOfIntegers.monicFactorsMod θ q)) = {q1} := by
      ext Q; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.ext_iff]
      have hQ : Q.1 ∈ ({F1} : Finset (ZMod q)[X]) := hset ▸ Q.2
      rwa [Finset.mem_singleton] at hQ
    split_ifs with hev
    · obtain ⟨k, rfl⟩ := hev
      have heq_u : {v : RingOfIntegers.monicFactorsMod θ q → ℕ // ∑ Q, v Q * Q.1.natDegree = k + k} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨fun _ => k, by rw [huniv, Finset.sum_singleton]; dsimp only [q1]; rw [hdeg2]; omega⟩
          left_inv := fun ⟨v, hv⟩ => by
            ext Q
            rw [huniv, Finset.sum_singleton] at hv; dsimp only [q1] at hv; rw [hdeg2] at hv
            have hQ : Q = q1 := by have := Finset.mem_univ Q; rwa [huniv, Finset.mem_singleton] at this
            rw [hQ]; dsimp only [q1]; omega
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq_u, Nat.card_unique]
    · have hempty : IsEmpty {v : RingOfIntegers.monicFactorsMod θ q → ℕ // ∑ Q, v Q * Q.1.natDegree = e} := by
        refine ⟨fun ⟨v, hv⟩ => hev ?_⟩
        rw [huniv, Finset.sum_singleton] at hv; dsimp only [q1] at hv; rw [hdeg2] at hv
        exact ⟨v q1, by dsimp only [q1]; omega⟩
      exact Nat.card_eq_zero.mpr (Or.inl hempty)
  -- Helper: monicFactorsMod for quadratic factorization
  have hfac_split : ∀ (r₁ r₂ : ZMod q), f = (X - C r₁) * (X - C r₂) →
      RingOfIntegers.monicFactorsMod θ q = {X - C r₁, X - C r₂} := by
    intro r₁ r₂ hfac
    have h1_irr : Irreducible (X - C r₁ : (ZMod q)[X]) := Polynomial.irreducible_X_sub_C r₁
    have h2_irr : Irreducible (X - C r₂ : (ZMod q)[X]) := Polynomial.irreducible_X_sub_C r₂
    have h1_mon : (X - C r₁ : (ZMod q)[X]).Monic := Polynomial.monic_X_sub_C r₁
    have h2_mon : (X - C r₂ : (ZMod q)[X]).Monic := Polynomial.monic_X_sub_C r₂
    have hnf : normalizedFactors f = {X - C r₁, X - C r₂} := by
      rw [hfac, normalizedFactors_mul h1_mon.ne_zero h2_mon.ne_zero,
        normalizedFactors_irreducible h1_irr, normalizedFactors_irreducible h2_irr,
        (Polynomial.normalize_eq_self_iff_monic h1_mon.ne_zero).mpr h1_mon,
        (Polynomial.normalize_eq_self_iff_monic h2_mon.ne_zero).mpr h2_mon]
      rfl
    change (normalizedFactors f).toFinset = _
    rw [hnf]
    ext g; simp
  -- Case split on q = 2, q ∣ d, and q odd with q ∤ d
  by_cases hq2 : q = 2
  · subst hq2
    have hm0 : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff m 2).mpr h2m
    have hfac : f = (X - C (0 : ZMod 2)) * (X - C (1 : ZMod 2)) := by
      rw [hf_eq, hm0]; simp; ring
    have hset := hfac_split 0 1 hfac
    have hne : (X - C (0 : ZMod 2)) ≠ (X - C (1 : ZMod 2)) := by
      intro h; have := congrArg (fun p => p.eval 0) h; simp at this
    rw [hcount2 hne (Polynomial.natDegree_X_sub_C _) (Polynomial.natDegree_X_sub_C _) hset,
      quadChar_apply_nat, show ((2 : ℕ) : ℤ) = 2 by rfl, quadChar_at_two hd8]
    simp
  · have hq_odd : Odd q := hq.odd_of_ne_two hq2
    have h2_ne : (2 : ZMod q) ≠ 0 := by
      intro h
      have h2dvd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
      have hle := Nat.le_of_dvd (by decide) h2dvd
      have hge := hq.two_le
      omega
    by_cases hqd : q ∣ d
    · -- Ramified: q ∣ d, χ(q) = 0, f = (X - 2⁻¹)^2
      have hd0 : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).mpr hqd
      have h4m_mod : (4 : ZMod q) * (m : ZMod q) = 1 := by
        have h := congrArg (Nat.cast (R := ZMod q)) h4m
        push_cast at h; rw [hd0, zero_add] at h; exact h
      have hfac : f = (X - C ((2 : ZMod q)⁻¹)) * (X - C ((2 : ZMod q)⁻¹)) := by
        rw [hf_eq]
        have hm_eq : (m : ZMod q) = ((2 : ZMod q)⁻¹) ^ 2 := by
          have : (4 : ZMod q) = 2 ^ 2 := by norm_num
          rw [this] at h4m_mod
          have h22 : (2 : ZMod q) ^ 2 ≠ 0 := pow_ne_zero 2 h2_ne
          rw [inv_pow]
          exact mul_left_cancel₀ h22 (by rw [h4m_mod, mul_inv_cancel₀ h22])
        rw [hm_eq]
        have h2i : (2 : ZMod q)⁻¹ + (2 : ZMod q)⁻¹ = 1 := by
          rw [← two_mul, mul_inv_cancel₀ h2_ne]
        have hexp2 : (X - C ((2 : ZMod q)⁻¹)) * (X - C ((2 : ZMod q)⁻¹)) =
            X ^ 2 - C ((2 : ZMod q)⁻¹ + (2 : ZMod q)⁻¹) * X + C (((2 : ZMod q)⁻¹) ^ 2) := by
          rw [map_add, map_pow]; ring
        rw [hexp2, h2i, map_one, one_mul]
      have hset : RingOfIntegers.monicFactorsMod θ q = {X - C ((2 : ZMod q)⁻¹)} := by
        rw [hfac_split _ _ hfac]; ext g; simp
      rw [hcount1_deg1 (Polynomial.natDegree_X_sub_C _) hset, quadChar_apply_nat]
      have hgcd : (q : ℤ).gcd d ≠ 1 := by
        simpa [Int.gcd, Nat.gcd_eq_left hqd] using hq.ne_one
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr hgcd, Int.cast_zero]
      simp [Finset.sum_range_succ']
    · -- Unramified odd prime q ∤ d: compare legendreSym q (-d) = jacobiSym q d
      have hrec : legendreSym q (-(d : ℤ)) = jacobiSym (q : ℤ) d := by
        rw [show -(d : ℤ) = -1 * (d : ℤ) by ring, legendreSym.mul, legendreSym.at_neg_one hq2,
          jacobiSym.legendreSym.to_jacobiSym]
        have hqr := jacobiSym.quadratic_reciprocity (show Odd d from ⟨d / 2, by omega⟩) hq_odd
        rw [show (d : ℤ) = ((d : ℕ) : ℤ) by rfl]
        have hχ4 : ZMod.χ₄ q = (-1 : ℤ) ^ (q / 2) := by
          have : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨k, hk⟩ := hq_odd; omega
          rcases this with h1 | h3
          · have hev : Even (q / 2) := ⟨q / 4, by omega⟩
            have hq4Z : (q : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
            rw [hev.neg_one_pow, hq4Z]; decide
          · have hodd : Odd (q / 2) := ⟨q / 4, by omega⟩
            have hq4Z : (q : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h3]; rfl
            rw [hodd.neg_one_pow, hq4Z]; decide
        have hpow : (-1 : ℤ) ^ (d / 2 * (q / 2)) = (-1 : ℤ) ^ (q / 2) := by
          have hd_half_odd : Odd (d / 2) := ⟨d / 4, by omega⟩
          rw [mul_comm, pow_mul]
          rcases Nat.even_or_odd (q / 2) with h | h
          · rw [h.neg_one_pow, one_pow]
          · rw [h.neg_one_pow, hd_half_odd.neg_one_pow]
        have hsq1 : ((-1 : ℤ) ^ (q / 2)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm (q / 2) 2, pow_mul, neg_one_sq, one_pow]
        rw [hχ4, hqr, hpow, ← mul_assoc, ← sq, hsq1, one_mul]
      have hd_nz : ((-(d : ℤ) : ℤ) : ZMod q) ≠ 0 := by
        intro h
        have : (d : ZMod q) = 0 := by simpa using h
        exact hqd ((ZMod.natCast_eq_zero_iff d q).mp this)
      rcases legendreSym.eq_one_or_neg_one q hd_nz with h1 | hm1
      · -- Splits: legendreSym q (-d) = 1 = χ(q)
        have hsq : IsSquare (-(d : ZMod q)) := by
          have := (legendreSym.eq_one_iff q hd_nz).mp h1
          simpa using this
        obtain ⟨r, hr⟩ := hsq
        have hr_ne : r ≠ 0 := by rintro rfl; simp at hr; exact hd_nz (by simpa using hr)
        let r₁ : ZMod q := (1 + r) * (2 : ZMod q)⁻¹
        let r₂ : ZMod q := (1 - r) * (2 : ZMod q)⁻¹
        have hr_ne12 : r₁ ≠ r₂ := by
          intro heq
          have : 1 + r = 1 - r := mul_right_cancel₀ (inv_ne_zero h2_ne) heq
          have : 2 * r = 0 := by linear_combination this
          exact mul_ne_zero h2_ne hr_ne this
        have h4m_mod : (4 : ZMod q) * (m : ZMod q) = (d : ZMod q) + 1 := by
          have h := congrArg (Nat.cast (R := ZMod q)) h4m
          push_cast at h; exact h
        have hfac : f = (X - C r₁) * (X - C r₂) := by
          rw [hf_eq]
          have hsum : r₁ + r₂ = 1 := by
            dsimp [r₁, r₂]; rw [← add_mul, show (1 + r) + (1 - r) = 2 by ring, mul_inv_cancel₀ h2_ne]
          have hprod : r₁ * r₂ = (m : ZMod q) := by
            have h4 : (4 : ZMod q) * (r₁ * r₂) = (4 : ZMod q) * (m : ZMod q) := by
              rw [h4m_mod]
              have h2i : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
              have : (4 : ZMod q) * (r₁ * r₂) = ((2 : ZMod q) * (2 : ZMod q)⁻¹) ^ 2 * (1 - r * r) := by
                dsimp [r₁, r₂]; ring
              rw [this, h2i, one_pow, one_mul, ← hr]; ring
            have h4ne : (4 : ZMod q) ≠ 0 := by
              rw [show (4 : ZMod q) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne h2_ne
            exact mul_left_cancel₀ h4ne h4
          rw [← hprod, show (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) by
            simp only [map_add, map_mul]; ring, hsum, map_one, one_mul]
        have hset := hfac_split r₁ r₂ hfac
        have hne : (X - C r₁) ≠ (X - C r₂) := by
          intro h; have := congrArg (fun p => p.eval 0) h; simp at this; exact hr_ne12 this
        rw [hcount2 hne (Polynomial.natDegree_X_sub_C _) (Polynomial.natDegree_X_sub_C _) hset,
          quadChar_apply_nat, ← hrec, h1]
        simp
      · -- Inert: legendreSym q (-d) = -1 = χ(q), f is irreducible of degree 2
        have hnsq : ¬ IsSquare (-(d : ZMod q)) := by
          intro hs
          have hleg1 := (legendreSym.eq_one_iff q hd_nz).mpr (by simpa using hs)
          rw [hleg1] at hm1; norm_num at hm1
        have hno_root : ∀ x : ZMod q, f.eval x ≠ 0 := by
          intro x hx
          rw [hf_eq] at hx
          simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C] at hx
          have h4m_mod : (4 : ZMod q) * (m : ZMod q) = (d : ZMod q) + 1 := by
            have h := congrArg (Nat.cast (R := ZMod q)) h4m; push_cast at h; exact h
          have hsq : (2 * x - 1) ^ 2 = -(d : ZMod q) := by
            linear_combination 4 * hx - h4m_mod
          exact hnsq ⟨2 * x - 1, by rw [← sq]; exact hsq.symm⟩
        have hf_irr : Irreducible f := by
          refine ⟨fun hu => by
            have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
            fun g h hgh => ?_⟩
          have hg0 : g ≠ 0 := fun h0 => hf_mon.ne_zero (by rw [hgh, h0, zero_mul])
          have hh0 : h ≠ 0 := fun h0 => hf_mon.ne_zero (by rw [hgh, h0, mul_zero])
          have hdeg_add : g.natDegree + h.natDegree = 2 := by
            rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hf_deg]
          by_cases hg1 : g.natDegree = 0
          · left
            exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hg0, hg1]; rfl)
          · by_cases hh1 : h.natDegree = 0
            · right
              exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hh0, hh1]; rfl)
            · exfalso
              have hgd1 : g.natDegree = 1 := by omega
              have hgd : g.degree = 1 := by rw [Polynomial.degree_eq_natDegree hg0, hgd1]; rfl
              obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one hgd
              have hfr : f.eval r = 0 := by rw [hgh, Polynomial.eval_mul, hr, zero_mul]
              exact hno_root r hfr
        have hset : RingOfIntegers.monicFactorsMod θ q = {f} := by
          change (normalizedFactors f).toFinset = {f}
          rw [normalizedFactors_irreducible hf_irr,
            (Polynomial.normalize_eq_self_iff_monic hf_mon.ne_zero).mpr hf_mon]
          ext g; simp
        rw [hcount1_deg2 hf_deg hset, quadChar_apply_nat, ← hrec, hm1]
        have hsum_alt : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) : ℂ) ^ j =
            if Even k then 1 else 0 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            rcases Nat.even_or_odd k with hk | hk
            · have hk1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk.add_one
              rw [if_pos hk, if_neg hk1, Int.cast_neg, Int.cast_one, (hk.add_one).neg_one_pow]; ring
            · have hk1 : Even (k + 1) := hk.add_one
              rw [if_neg (Nat.not_even_iff_odd.mpr hk), if_pos hk1, Int.cast_neg, Int.cast_one,
                hk1.neg_one_pow]; ring
        rw [hsum_alt e]
        split_ifs <;> simp

-- Multiplicativity of ideal norm counting and exact identity a_K(n) = (1 ⍟ χ)(n)
private lemma ideal_count_mul_coprime {K : Type} [Field K] [NumberField K]
    {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hcop : Nat.Coprime u v) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = u * v} =
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = u} *
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = v} := by
  have heq : {I : Ideal (𝓞 K) // Ideal.absNorm I = u * v} ≃
      {I : Ideal (𝓞 K) // Ideal.absNorm I = u} × {I : Ideal (𝓞 K) // Ideal.absNorm I = v} := by
    let splitU : Ideal (𝓞 K) → Ideal (𝓞 K) := fun I =>
      ((normalizedFactors I).filter fun P => Nat.Coprime (Ideal.absNorm P) v).prod
    let splitV : Ideal (𝓞 K) → Ideal (𝓞 K) := fun I =>
      ((normalizedFactors I).filter fun P => ¬ Nat.Coprime (Ideal.absNorm P) v).prod
    have hsplit : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = u * v →
        splitU I * splitV I = I ∧ Ideal.absNorm (splitU I) = u ∧ Ideal.absNorm (splitV I) = v := by
      intro I hI
      have hI0 : I ≠ ⊥ := fun h => by
        rw [h, Ideal.absNorm_bot] at hI; exact (mul_ne_zero hu hv) hI.symm
      have hmul : splitU I * splitV I = I := by
        dsimp [splitU, splitV]
        rw [← Multiset.prod_add, Multiset.filter_add_not,
          associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI0)]
      have hU_dvd : Ideal.absNorm (splitU I) ∣ u := by
        have hcop_v : Nat.Coprime (Ideal.absNorm (splitU I)) v := by
          dsimp [splitU]
          rw [map_multiset_prod]
          refine Multiset.prod_induction (fun n => Nat.Coprime n v) _
            (fun a b ha hb => ha.mul_left hb) (Nat.coprime_one_left v) ?_
          intro n hn
          obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hn
          exact (Multiset.mem_filter.mp hP).2
        have hdvd_uv : Ideal.absNorm (splitU I) ∣ u * v := by
          calc Ideal.absNorm (splitU I) ∣ Ideal.absNorm (splitU I) * Ideal.absNorm (splitV I) := dvd_mul_right _ _
            _ = u * v := by rw [← map_mul, hmul, hI]
        exact hcop_v.dvd_of_dvd_mul_right hdvd_uv
      have hV_dvd : Ideal.absNorm (splitV I) ∣ v := by
        have hcop_u : Nat.Coprime (Ideal.absNorm (splitV I)) u := by
          dsimp [splitV]
          rw [map_multiset_prod]
          refine Multiset.prod_induction (fun n => Nat.Coprime n u) _
            (fun a b ha hb => ha.mul_left hb) (Nat.coprime_one_left u) ?_
          intro n hn
          obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hn
          obtain ⟨hP_nf, hP_nc⟩ := Multiset.mem_filter.mp hP
          have hP_prime : Prime P := prime_of_normalized_factor P hP_nf
          have hP_isPrime : P.IsPrime := (Ideal.prime_iff_isPrime hP_prime.ne_zero).mp hP_prime
          have _ : P.IsMaximal := hP_isPrime.isMaximal hP_prime.ne_zero
          obtain ⟨p, k, hk, _, hp, hPnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
          rw [hPnorm] at hP_nc ⊢
          have hpv : p ∣ v := by
            by_contra hndvd
            exact hP_nc ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k)
          have hndvd_u : ¬ p ∣ u := fun hpu =>
            hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpu hpv)
          exact (hp.coprime_iff_not_dvd.mpr hndvd_u).pow_left k
        have hdvd_uv : Ideal.absNorm (splitV I) ∣ u * v := by
          calc Ideal.absNorm (splitV I) ∣ Ideal.absNorm (splitU I) * Ideal.absNorm (splitV I) := dvd_mul_left _ _
            _ = u * v := by rw [← map_mul, hmul, hI]
        exact hcop_u.dvd_of_dvd_mul_left hdvd_uv
      have hnorm_prod : Ideal.absNorm (splitU I) * Ideal.absNorm (splitV I) = u * v := by
        rw [← map_mul, hmul, hI]
      have hU_eq : Ideal.absNorm (splitU I) = u := by
        obtain ⟨a, ha⟩ := hU_dvd
        obtain ⟨b, hb⟩ := hV_dvd
        have h1 : Ideal.absNorm (splitU I) * Ideal.absNorm (splitV I) * (a * b) =
            Ideal.absNorm (splitU I) * Ideal.absNorm (splitV I) * 1 := by
          calc _ = (Ideal.absNorm (splitU I) * a) * (Ideal.absNorm (splitV I) * b) := by ring
            _ = u * v := by rw [← ha, ← hb]
            _ = _ := by rw [hnorm_prod, mul_one]
        have hab : a * b = 1 := mul_left_cancel₀ (hnorm_prod ▸ mul_ne_zero hu hv) h1
        have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
        rw [ha, ha1, mul_one]
      have hV_eq : Ideal.absNorm (splitV I) = v :=
        mul_left_cancel₀ hu (hU_eq ▸ hnorm_prod)
      exact ⟨hmul, hU_eq, hV_eq⟩
    refine
      { toFun := fun ⟨I, hI⟩ => ⟨⟨splitU I, (hsplit I hI).2.1⟩, ⟨splitV I, (hsplit I hI).2.2⟩⟩
        invFun := fun ⟨⟨Iu, huI⟩, ⟨Iv, hvI⟩⟩ => ⟨Iu * Iv, by rw [map_mul, huI, hvI]⟩
        left_inv := fun ⟨I, hI⟩ => Subtype.ext (hsplit I hI).1
        right_inv := fun ⟨⟨Iu, huI⟩, ⟨Iv, hvI⟩⟩ => ?_ }
    have hu0 : Iu ≠ ⊥ := fun h => by rw [h, Ideal.absNorm_bot] at huI; exact hu huI.symm
    have hv0 : Iv ≠ ⊥ := fun h => by rw [h, Ideal.absNorm_bot] at hvI; exact hv hvI.symm
    have hnf : normalizedFactors (Iu * Iv) = normalizedFactors Iu + normalizedFactors Iv :=
      normalizedFactors_mul hu0 hv0
    have hU_all : ∀ P ∈ normalizedFactors Iu, Nat.Coprime (Ideal.absNorm P) v := fun P hP => by
      have hdvd : Ideal.absNorm P ∣ u := huI ▸ map_dvd Ideal.absNorm (dvd_of_mem_normalizedFactors hP)
      exact Nat.Coprime.coprime_dvd_left hdvd hcop
    have hV_none : ∀ P ∈ normalizedFactors Iv, ¬ Nat.Coprime (Ideal.absNorm P) v := fun P hP hcv => by
      have hP_prime : Prime P := prime_of_normalized_factor P hP
      have hP_isPrime : P.IsPrime := (Ideal.prime_iff_isPrime hP_prime.ne_zero).mp hP_prime
      have hdvd : Ideal.absNorm P ∣ v := hvI ▸ map_dvd Ideal.absNorm (dvd_of_mem_normalizedFactors hP)
      have h1 : Ideal.absNorm P = 1 := by
        have := Nat.dvd_gcd dvd_rfl hdvd
        rw [hcv] at this
        exact Nat.dvd_one.mp this
      exact hP_isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    have hU_eq : splitU (Iu * Iv) = Iu := by
      dsimp [splitU]
      rw [hnf, Multiset.filter_add, Multiset.filter_eq_self.mpr hU_all,
        Multiset.filter_eq_nil.mpr hV_none, add_zero,
        associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hu0)]
    have hV_eq : splitV (Iu * Iv) = Iv := by
      dsimp [splitV]
      rw [hnf, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun P hP h => h (hU_all P hP)),
        Multiset.filter_eq_self.mpr hV_none, zero_add,
        associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hv0)]
    ext1 <;> exact Subtype.ext (by first | exact hU_eq | exact hV_eq)
  rw [Nat.card_congr heq, Nat.card_prod]

private lemma ideal_count_eq_conv {d : ℕ} [NeZero d] (hd8 : d % 8 = 7) (hsf : Squarefree d)
    (n : ℕ) (hn : n ≠ 0) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    let _ : NumberField (QuadField m) := quadField_numberField (by omega)
    (Nat.card {I : Ideal (𝓞 (QuadField m)) // Ideal.absNorm I = n} : ℂ) =
      LSeries.convolution (1 : ℕ → ℂ) (fun k : ℕ => quadChar d (k : ZMod d)) n := by
  intro m _ _
  have hconv_eq : ∀ k : ℕ, k ≠ 0 →
      LSeries.convolution (1 : ℕ → ℂ) (fun j : ℕ => quadChar d (j : ZMod d)) k =
        ∑ j ∈ k.divisors, quadChar d (j : ZMod d) := by
    intro k hk
    change (toArithmeticFunction (1 : ℕ → ℂ) *
      toArithmeticFunction (fun j : ℕ => quadChar d (j : ZMod d))) k = _
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun a b =>
      toArithmeticFunction (1 : ℕ → ℂ) a *
      toArithmeticFunction (fun j : ℕ => quadChar d (j : ZMod d)) b)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := (Nat.pos_of_mem_divisors hj).ne'
    have hkj0 : k / j ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk)
      (Nat.dvd_of_mem_divisors hj)) (Nat.pos_of_ne_zero hj0)).ne'
    simp [toArithmeticFunction, hj0, hkj0]
  rw [hconv_eq n hn]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hcard1 : Nat.card {I : Ideal (𝓞 (QuadField m)) // Ideal.absNorm I = 1} = 1 := by
        have heq : {I : Ideal (𝓞 (QuadField m)) // Ideal.absNorm I = 1} ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => ⟨⊤, Ideal.absNorm_top⟩
            left_inv := fun ⟨I, hI⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI).symm
            right_inv := fun _ => rfl }
        rw [Nat.card_congr heq, Nat.card_unique]
      rw [hcard1]; simp
    · let q := n.minFac
      have hq : q.Prime := Nat.minFac_prime hn1
      let e := n.factorization q
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hq hn (Nat.minFac_dvd n)
      have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
      let r := n / q ^ e
      have hn_eq : n = q ^ e * r := (Nat.mul_div_cancel' hqe_dvd).symm
      have hr0 : r ≠ 0 := fun h => hn (by rw [hn_eq, h, mul_zero])
      have hcop : Nat.Coprime (q ^ e) r :=
        Nat.Coprime.pow_left e (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq hn))
      have hprime : (Nat.card {I : Ideal (𝓞 (QuadField m)) // Ideal.absNorm I = q ^ e} : ℂ) =
          ∑ j ∈ Finset.range (e + 1), (quadChar d (q : ZMod d)) ^ j :=
        prime_splitting_count hd8 hsf q hq e
      rw [hn_eq, ideal_count_mul_coprime (pow_ne_zero e hq.ne_zero) hr0 hcop, Nat.cast_mul, hprime]
      have hdiv_qe : ∑ j ∈ (q ^ e).divisors, quadChar d (j : ZMod d) =
          ∑ j ∈ Finset.range (e + 1), quadChar d (q : ZMod d) ^ j := by
        rw [Nat.divisors_prime_pow hq, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Nat.cast_pow, map_pow]
      have hsum_mul : ∑ j ∈ (q ^ e * r).divisors, quadChar d (j : ZMod d) =
          (∑ j ∈ (q ^ e).divisors, quadChar d (j : ZMod d)) *
          (∑ j ∈ r.divisors, quadChar d (j : ZMod d)) := by
        rw [hcop.divisors_mul, Finset.sum_map]
        trans ∑ x ∈ ((q ^ e).divisors ×ˢ r.divisors).attach, quadChar d ((x.1.1 * x.1.2 : ℕ) : ZMod d)
        · refine Finset.sum_congr rfl fun x _ => rfl
        rw [Finset.sum_attach (s := (q ^ e).divisors ×ˢ r.divisors)
            (f := fun p : ℕ × ℕ => quadChar d ((p.1 * p.2 : ℕ) : ZMod d)),
          Finset.sum_product, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp [Nat.cast_mul, map_mul]
      rw [← hdiv_qe, hsum_mul]
      congr 1
      by_cases hr1 : r = 1
      · rw [hr1]
        have hcard1 : Nat.card {I : Ideal (𝓞 (QuadField m)) // Ideal.absNorm I = 1} = 1 := by
          have heq : {I : Ideal (𝓞 (QuadField m)) // Ideal.absNorm I = 1} ≃ Unit :=
            { toFun := fun _ => ()
              invFun := fun _ => ⟨⊤, Ideal.absNorm_top⟩
              left_inv := fun ⟨I, hI⟩ => Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI).symm
              right_inv := fun _ => rfl }
          rw [Nat.card_congr heq, Nat.card_unique]
        rw [hcard1]; simp
      · have hr_lt : r < n := by
          have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt he_pos.ne'
          have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
          nlinarith
        exact ih r hr_lt hr0

private lemma dedekindZeta_eq_mul_LFunction {d : ℕ} [NeZero d] (hd8 : d % 8 = 7) (hsf : Squarefree d)
    {s : ℂ} (hs : 1 < s.re) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    let _ : NumberField (QuadField m) := quadField_numberField (by omega)
    NumberField.dedekindZeta (QuadField m) s =
      riemannZeta s * DirichletCharacter.LFunction (quadChar d) s := by
  intro m _ _
  unfold NumberField.dedekindZeta
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs, ← LSeries_one_eq_riemannZeta hs]
  have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have h2 : LSeriesSummable (fun k : ℕ => quadChar d (k : ZMod d)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re (quadChar d) hs
  rw [← LSeries_convolution' h1 h2]
  exact LSeries_congr (fun {n} hn => ideal_count_eq_conv hd8 hsf n hn) s

private lemma LFunction_one_eq_classNumber {d : ℕ} [NeZero d] (hd8 : d % 8 = 7) (hsf : Squarefree d) :
    let m := (d + 1) / 4
    let _ := quadField_no_root (show 1 ≤ m by omega)
    let _ : NumberField (QuadField m) := quadField_numberField (by omega)
    DirichletCharacter.LFunction (quadChar d) 1 =
      ((Real.pi * (NumberField.classNumber (QuadField m) : ℝ) / Real.sqrt (d : ℝ) : ℝ) : ℂ) := by
  intro m _ _
  have hLHS : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * NumberField.dedekindZeta (QuadField m) s)
      (𝓝[>] (1 : ℝ)) (𝓝 ((NumberField.dedekindZeta_residue (QuadField m) : ℝ) : ℂ)) :=
    NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (QuadField m)
  have hofReal : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact Set.mem_compl_singleton_iff.mpr (by exact_mod_cast hs.ne')
  have hzeta : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    riemannZeta_residue_one.comp hofReal
  have hL : Tendsto (fun s : ℝ => DirichletCharacter.LFunction (quadChar d) (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction (quadChar d) 1)) := by
    have hcont := (DirichletCharacter.differentiable_LFunction (quadChar_ne_one hd8)).continuous.continuousAt (x := (1 : ℂ))
    exact hcont.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hRHS : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * NumberField.dedekindZeta (QuadField m) s)
      (𝓝[>] (1 : ℝ)) (𝓝 (1 * DirichletCharacter.LFunction (quadChar d) 1)) := by
    refine (hzeta.mul hL).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hdz : NumberField.dedekindZeta (QuadField m) (s : ℂ) =
        riemannZeta (s : ℂ) * DirichletCharacter.LFunction (quadChar d) (s : ℂ) :=
      dedekindZeta_eq_mul_LFunction hd8 hsf (by simpa using hs)
    rw [hdz, mul_assoc]
  have heq := tendsto_nhds_unique hRHS hLHS
  have hres : NumberField.dedekindZeta_residue (QuadField m) =
      Real.pi * (NumberField.classNumber (QuadField m) : ℝ) / Real.sqrt (d : ℝ) :=
    quadField_dedekindZeta_residue hd8 hsf
  rw [one_mul, hres] at heq
  exact heq

-- ============================================================================
-- Section 3: Gauss sum norm, Abel summation, and L(1, χ) exact formula
-- ============================================================================

-- Bounded partial sums of a non-trivial Dirichlet character mod d
private lemma dirichlet_partial_sum_bound {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, χ (n : ZMod d)‖ ≤ (d : ℝ) := by
  have hzero : ∑ x : ZMod d, χ x = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hblock : ∀ k : ℕ, ∑ n ∈ Finset.Ico (k * d) ((k + 1) * d), χ (n : ZMod d) = 0 := by
    intro k
    have hbij : ∑ n ∈ Finset.Ico (k * d) ((k + 1) * d), χ (n : ZMod d) =
        ∑ r ∈ Finset.range d, χ ((k * d + r : ℕ) : ZMod d) := by
      refine Finset.sum_bij (fun n _ => n - k * d) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn
        have : n < k * d + d := by linarith [hn.2]
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro r hr; refine ⟨k * d + r, Finset.mem_Ico.mpr ⟨by omega, ?_⟩, by omega⟩
        have := Finset.mem_range.mp hr; nlinarith
      · intro n hn; simp only [Finset.mem_Ico] at hn; congr 2; omega
    rw [hbij]
    have hper : ∀ r ∈ Finset.range d, χ ((k * d + r : ℕ) : ZMod d) = χ (r : ZMod d) := by
      intro r _; simp [Nat.cast_add, Nat.cast_mul]
    rw [Finset.sum_congr rfl hper]
    have heq : ∑ r ∈ Finset.range d, χ (r : ZMod d) = ∑ x : ZMod d, χ x := by
      refine Finset.sum_bij (fun r _ => (r : ZMod d)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a ha b hb hab
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        have := (ZMod.natCast_eq_natCast_iff' a b d).mp hab
        rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
      · intro x _; exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    rw [heq, hzero]
  have hmul : ∀ q : ℕ, ∑ n ∈ Finset.range (q * d), χ (n : ZMod d) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← Finset.sum_range_add_sum_Ico _ (by nlinarith : q * d ≤ (q + 1) * d), ih, hblock q, add_zero]
  let q := N / d
  let r := N % d
  have hN : N = q * d + r := by dsimp [q, r]; rw [mul_comm]; exact (Nat.div_add_mod N d).symm
  have hqd_le : q * d ≤ N := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hqd_le, hmul q, zero_add]
  calc ‖∑ n ∈ Finset.Ico (q * d) N, χ (n : ZMod d)‖
      ≤ ∑ n ∈ Finset.Ico (q * d) N, ‖χ (n : ZMod d)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico (q * d) N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hu : IsUnit (n : ZMod d)
        · exact (χ.norm_le_one _).trans le_rfl
        · rw [MulChar.map_nonunit _ hu, norm_zero]; exact zero_le_one
    _ = ((N - q * d : ℕ) : ℝ) := by simp
    _ ≤ (d : ℝ) := by
        have : N - q * d < d := by have := Nat.mod_lt N (NeZero.pos d); omega
        exact_mod_cast this.le

-- Summation by parts on Ico a b
private lemma sum_by_parts_Ico (c : ℕ → ℂ) (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    let S := fun k => ∑ n ∈ Finset.range k, c n
    ∑ n ∈ Finset.Ico a b, c n * (w n : ℂ) =
      S b * (w b : ℂ) - S a * (w a : ℂ) +
      ∑ n ∈ Finset.Ico a b, S (n + 1) * ((w n - w (n + 1) : ℝ) : ℂ) := by
  intro S
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp [S]
  | succ k ih =>
    by_cases hak : a ≤ k
    · rw [Finset.sum_Ico_succ_top hak, Finset.sum_Ico_succ_top hak, ih hak]
      have hS : S (k + 1) = S k + c k := Finset.sum_range_succ c k
      rw [hS]
      push_cast
      ring
    · have ha : a = k + 1 := by omega
      subst ha; simp [S]

-- Tail bound for decreasing nonnegative weights w with bounded partial sums S
private lemma abel_tail_bound {c : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ k, ‖∑ n ∈ Finset.range k, c n‖ ≤ B)
    {w : ℕ → ℝ} (hw_nn : ∀ n, 0 ≤ w n) (hw_anti : ∀ n ≥ 1, w (n + 1) ≤ w n)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Ico a b, c n * (w n : ℂ)‖ ≤ 3 * B * w a := by
  rw [sum_by_parts_Ico c w hab]
  set S := fun k => ∑ n ∈ Finset.range k, c n
  have h1 : ‖S b * (w b : ℂ)‖ ≤ B * w b := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn b)]
    exact mul_le_mul_of_nonneg_right (hS b) (hw_nn b)
  have h2 : ‖S a * (w a : ℂ)‖ ≤ B * w a := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn a)]
    exact mul_le_mul_of_nonneg_right (hS a) (hw_nn a)
  have hwb_le : w b ≤ w a := by
    clear h1 h2
    induction b with
    | zero => omega
    | succ k ih =>
      by_cases hak : a ≤ k
      · exact (hw_anti k (by omega)).trans (ih hak)
      · have : a = k + 1 := by omega
        rw [this]
  have h3 : ‖∑ n ∈ Finset.Ico a b, S (n + 1) * ((w n - w (n + 1) : ℝ) : ℂ)‖ ≤ B * (w a - w b) := by
    calc ‖∑ n ∈ Finset.Ico a b, S (n + 1) * ((w n - w (n + 1) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Ico a b, ‖S (n + 1) * ((w n - w (n + 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico a b, B * (w n - w (n + 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := ha.trans (Finset.mem_Ico.mp hn).1
          have hdiff : 0 ≤ w n - w (n + 1) := sub_nonneg.mpr (hw_anti n hn1)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_right (hS (n + 1)) hdiff
      _ = B * ∑ n ∈ Finset.Ico a b, (w n - w (n + 1)) := by rw [← Finset.mul_sum]
      _ = B * (w a - w b) := by
          congr 1
          clear h1 h2 hwb_le
          induction b with
          | zero => omega
          | succ k ih =>
            by_cases hak : a ≤ k
            · rw [Finset.sum_Ico_succ_top hak, ih hak]; ring
            · have : a = k + 1 := by omega
              subst this; simp
  calc ‖S b * (w b : ℂ) - S a * (w a : ℂ) +
        ∑ n ∈ Finset.Ico a b, S (n + 1) * ((w n - w (n + 1) : ℝ) : ℂ)‖
      ≤ ‖S b * (w b : ℂ) - S a * (w a : ℂ)‖ +
        ‖∑ n ∈ Finset.Ico a b, S (n + 1) * ((w n - w (n + 1) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖S b * (w b : ℂ)‖ + ‖S a * (w a : ℂ)‖) + B * (w a - w b) :=
        add_le_add (norm_sub_le _ _) h3
    _ ≤ (B * w b + B * w a) + B * (w a - w b) := add_le_add (add_le_add h1 h2) le_rfl
    _ = 2 * B * w a := by ring
    _ ≤ 3 * B * w a := by nlinarith [hw_nn a]

-- Limit L of ∑_{n=1}^N χ(n)/n equals both LFunction χ 1 and lim_{r → 1⁻} ∑' n, χ(n) * r^n / n
private lemma abel_limit_LFunction_eq_pow {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    Tendsto (fun r : ℝ => ∑' n : ℕ, χ (n : ZMod d) * (r : ℂ) ^ n / (n : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1)) := by
  let c : ℕ → ℂ := fun n => χ (n : ZMod d)
  have hS : ∀ k, ‖∑ n ∈ Finset.range k, c n‖ ≤ (d : ℝ) := dirichlet_partial_sum_bound χ hχ
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  -- First show partial sums F N := ∑_{n=1}^{N-1} c n / n converge to some limit L
  let F : ℕ → ℂ := fun N => ∑ n ∈ Finset.Ico 1 N, c n * ((1 / (n : ℝ) : ℝ) : ℂ)
  have hF_cauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (3 * (d : ℝ) / ε)
    refine ⟨max M 1, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm]
    have hdiff : F n - F m = ∑ k ∈ Finset.Ico m n, c k * ((1 / (k : ℝ) : ℝ) : ℂ) := by
      dsimp only [F]
      rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ m by omega) hmn, add_sub_cancel_left]
    rw [norm_sub_rev, hdiff]
    have hbd := abel_tail_bound hd0 hS (w := fun k => 1 / (k : ℝ))
      (fun k => by positivity)
      (fun k hk => one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < k))
        (by exact_mod_cast Nat.le_succ k))
      (show 1 ≤ m by omega) hmn
    have hm_gt : 3 * (d : ℝ) / ε < (m : ℝ) := hM.trans_le (by exact_mod_cast (le_max_left M 1).trans hm)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    calc ‖∑ k ∈ Finset.Ico m n, c k * ((1 / (k : ℝ) : ℝ) : ℂ)‖
        ≤ 3 * (d : ℝ) * (1 / (m : ℝ)) := hbd
      _ < ε := by
          rw [mul_one_div, div_lt_iff₀ hm_pos]
          have := (div_lt_iff₀ hε).mp hm_gt
          linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hF_cauchy
  -- Helper: tail of ∑_{n=M}^∞ c n * w n for summable c n * w n
  have htsum_tail : ∀ (w : ℕ → ℝ),
      (∀ n, 0 ≤ w n) → (∀ n ≥ 1, w (n + 1) ≤ w n) →
      Summable (fun n : ℕ => c n * (w n : ℂ)) →
      ∀ M ≥ 1, ‖(∑' n : ℕ, c n * (w n : ℂ)) - ∑ n ∈ Finset.range M, c n * (w n : ℂ)‖ ≤ 3 * (d : ℝ) * w M := by
    intro w hw_nn hw_anti hsum M hM
    have htend : Tendsto (fun N => (∑ n ∈ Finset.range N, c n * (w n : ℂ)) -
        ∑ n ∈ Finset.range M, c n * (w n : ℂ)) atTop
        (𝓝 ((∑' n : ℕ, c n * (w n : ℂ)) - ∑ n ∈ Finset.range M, c n * (w n : ℂ))) :=
      (hsum.hasSum.tendsto_sum_nat).sub_const _
    refine le_of_tendsto htend.norm ?_
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    rw [← Finset.sum_range_add_sum_Ico _ hMN, add_sub_cancel_left]
    exact abel_tail_bound hd0 hS hw_nn hw_anti hM hMN
  -- Step A: Show LSeries c s → L as s → 1⁺, hence L = LFunction χ 1
  have hDir : Tendsto (fun s : ℝ => LSeries c (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hL) (ε / 4) (by linarith)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (12 * (d : ℝ) / ε)
    let M := max (max M₁ M₂) 2
    have hM_ge1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hFM : ‖F M - L‖ < ε / 4 := by
      rw [← dist_eq_norm]; exact hM₁ M ((le_max_left M₁ M₂).trans (le_max_left _ _))
    have htail_bd : 3 * (d : ℝ) * (1 / (M : ℝ)) < ε / 4 := by
      have h1 : 12 * (d : ℝ) / ε < (M : ℝ) := hM₂.trans_le (by exact_mod_cast (le_max_right M₁ M₂).trans (le_max_left _ _))
      have h2 := (div_lt_iff₀ hε).mp h1
      rw [mul_one_div, div_lt_iff₀ hM_pos]; linarith
    -- Finite sum ∑_{n=1}^{M-1} c n / n^s is continuous at s = 1
    have hfin_cont : Tendsto (fun s : ℝ => ∑ n ∈ Finset.Ico 1 M, c n * (((n : ℝ) ^ (-s) : ℝ) : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (F M)) := by
      have hterm : ∀ n ∈ Finset.Ico 1 M,
          Tendsto (fun s : ℝ => c n * (((n : ℝ) ^ (-s) : ℝ) : ℂ))
            (𝓝[>] (1 : ℝ)) (𝓝 (c n * ((1 / (n : ℝ) : ℝ) : ℂ))) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Ico.mp hn).1; omega)
        have hrpow : Tendsto (fun s : ℝ => (n : ℝ) ^ (-s)) (𝓝[>] (1 : ℝ)) (𝓝 ((n : ℝ) ^ (-(1 : ℝ)))) :=
          ((Real.continuousAt_const_rpow hn_pos.ne').comp continuousAt_neg).tendsto.mono_left nhdsWithin_le_nhds
        rw [Real.rpow_neg_one, ← one_div] at hrpow
        exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hrpow)
      exact tendsto_finsetSum _ hterm
    have hev_fin : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
        ‖(∑ n ∈ Finset.Ico 1 M, c n * (((n : ℝ) ^ (-s) : ℝ) : ℂ)) - F M‖ < ε / 4 := by
      have := (Metric.tendsto_nhds.mp hfin_cont) (ε / 4) (by linarith)
      filter_upwards [this] with s hs; rwa [dist_eq_norm] at hs
    filter_upwards [self_mem_nhdsWithin, hev_fin] with s (hs : 1 < s) hfin
    rw [dist_eq_norm]
    let w : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (-s)
    have hL_eq : LSeries c (s : ℂ) = ∑' n : ℕ, c n * (w n : ℂ) := by
      unfold LSeries
      refine tsum_congr fun n => ?_
      unfold LSeries.term
      by_cases hn0 : n = 0
      · simp [hn0, w]
      · simp only [hn0, ↓reduceIte, w]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.ofReal_cpow hn_pos.le,
          Complex.ofReal_neg, Complex.ofReal_natCast]
    have hsum_w : Summable (fun n : ℕ => c n * (w n : ℂ)) := by
      have hLs := DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by simpa using hs : 1 < (s : ℂ).re)
      refine hLs.congr fun n => ?_
      unfold LSeries.term
      by_cases hn0 : n = 0
      · simp [hn0, w]
      · simp only [hn0, ↓reduceIte, w]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.ofReal_cpow hn_pos.le,
          Complex.ofReal_neg, Complex.ofReal_natCast]
    have hrange_eq : ∑ n ∈ Finset.range M, c n * (w n : ℂ) =
        ∑ n ∈ Finset.Ico 1 M, c n * (((n : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hM_ge1, Finset.sum_range_one]
      simp only [w, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
      simp [hn0]
    have hw_nn : ∀ n, 0 ≤ w n := fun n => by
      dsimp [w]; split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (Nat.cast_nonneg n) (-s)
    have hw_anti : ∀ n ≥ 1, w (n + 1) ≤ w n := fun n hn => by
      have hn0 : n ≠ 0 := by omega
      have hn1 : n + 1 ≠ 0 := by omega
      simp only [w, hn0, hn1, ↓reduceIte]
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) s)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ n) (by linarith))
    have htail := htsum_tail w hw_nn hw_anti hsum_w M hM_ge1
    have hwM_le : w M ≤ 1 / (M : ℝ) := by
      have hM0 : M ≠ 0 := by omega
      simp only [w, hM0, ↓reduceIte, Real.rpow_neg hM_pos.le, one_div]
      refine inv_anti₀ hM_pos ?_
      calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (M : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M)) hs.le
    have htail2 : ‖LSeries c (s : ℂ) - ∑ n ∈ Finset.Ico 1 M, c n * (((n : ℝ) ^ (-s) : ℝ) : ℂ)‖ < ε / 4 := by
      rw [hL_eq, ← hrange_eq]
      exact htail.trans_lt ((mul_le_mul_of_nonneg_left hwM_le (by positivity)).trans_lt htail_bd)
    calc ‖LSeries c (s : ℂ) - L‖
        = ‖(LSeries c (s : ℂ) - ∑ n ∈ Finset.Ico 1 M, c n * (((n : ℝ) ^ (-s) : ℝ) : ℂ)) +
           ((∑ n ∈ Finset.Ico 1 M, c n * (((n : ℝ) ^ (-s) : ℝ) : ℂ)) - F M) + (F M - L)‖ := by ring_nf
      _ ≤ ‖LSeries c (s : ℂ) - ∑ n ∈ Finset.Ico 1 M, c n * (((n : ℝ) ^ (-s) : ℝ) : ℂ)‖ +
          ‖(∑ n ∈ Finset.Ico 1 M, c n * (((n : ℝ) ^ (-s) : ℝ) : ℂ)) - F M‖ + ‖F M - L‖ := by
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 4 + ε / 4 + ε / 4 := add_lt_add (add_lt_add htail2 hfin) hFM
      _ < ε := by linarith
  have hL_eq_LF : L = DirichletCharacter.LFunction χ 1 := by
    have hLF : Tendsto (fun s : ℝ => LSeries c (s : ℂ)) (𝓝[>] (1 : ℝ))
        (𝓝 (DirichletCharacter.LFunction χ 1)) := by
      have hcont := (DirichletCharacter.differentiable_LFunction hχ).continuous.continuousAt (x := (1 : ℂ))
      refine (hcont.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      exact DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hs)
    exact tendsto_nhds_unique hDir hLF
  rw [← hL_eq_LF]
  -- Step B: Show ∑' n, χ(n) * r^n / n → L as r → 1⁻
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hL) (ε / 4) (by linarith)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (12 * (d : ℝ) / ε)
  let M := max (max M₁ M₂) 2
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hFM : ‖F M - L‖ < ε / 4 := by
    rw [← dist_eq_norm]; exact hM₁ M ((le_max_left M₁ M₂).trans (le_max_left _ _))
  have htail_bd : 3 * (d : ℝ) * (1 / (M : ℝ)) < ε / 4 := by
    have h1 : 12 * (d : ℝ) / ε < (M : ℝ) := hM₂.trans_le (by exact_mod_cast (le_max_right M₁ M₂).trans (le_max_left _ _))
    have h2 := (div_lt_iff₀ hε).mp h1
    rw [mul_one_div, div_lt_iff₀ hM_pos]; linarith
  have hfin_cont : Tendsto (fun r : ℝ => ∑ n ∈ Finset.Ico 1 M, c n * (((r ^ n / (n : ℝ)) : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (F M)) := by
    have hterm : ∀ n ∈ Finset.Ico 1 M,
        Tendsto (fun r : ℝ => c n * (((r ^ n / (n : ℝ)) : ℝ) : ℂ))
          (𝓝[<] (1 : ℝ)) (𝓝 (c n * ((1 / (n : ℝ) : ℝ) : ℂ))) := by
      intro n _
      have h1 : Tendsto (fun r : ℝ => r ^ n / (n : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ n / (n : ℝ))) :=
        ((continuous_pow n).div_const (n : ℝ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [one_pow] at h1
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
    exact tendsto_finsetSum _ hterm
  have hev_fin : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      ‖(∑ n ∈ Finset.Ico 1 M, c n * (((r ^ n / (n : ℝ)) : ℝ) : ℂ)) - F M‖ < ε / 4 := by
    have := (Metric.tendsto_nhds.mp hfin_cont) (ε / 4) (by linarith)
    filter_upwards [this] with r hr; rwa [dist_eq_norm] at hr
  have hev_pos : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin, hev_pos, hev_fin] with r (hr1 : r < 1) (hr0 : 0 < r) hfin
  rw [dist_eq_norm]
  let w : ℕ → ℝ := fun n => if n = 0 then 0 else r ^ n / (n : ℝ)
  have hts_eq : (∑' n : ℕ, c n * (r : ℂ) ^ n / (n : ℂ)) = ∑' n : ℕ, c n * (w n : ℂ) := by
    refine tsum_congr fun n => ?_
    by_cases hn0 : n = 0
    · simp [hn0, w]
    · simp only [hn0, ↓reduceIte, w, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
        mul_div_assoc]
  have hsum_w : Summable (fun n : ℕ => c n * (w n : ℂ)) := by
    refine Summable.of_norm_bounded (g := fun n => r ^ n) (summable_geometric_of_lt_one hr0.le hr1) fun n => ?_
    by_cases hn0 : n = 0
    · simp [hn0, w]
    · simp only [hn0, ↓reduceIte, w, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (pow_nonneg hr0.le n) (Nat.cast_nonneg n))]
      have hc1 : ‖c n‖ ≤ 1 := by
        by_cases hu : IsUnit (n : ZMod d)
        · exact χ.norm_le_one _
        · rw [show c n = 0 from MulChar.map_nonunit _ hu, norm_zero]; exact zero_le_one
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      calc ‖c n‖ * (r ^ n / (n : ℝ)) ≤ 1 * (r ^ n / 1) :=
            mul_le_mul hc1 (div_le_div_of_nonneg_left (pow_nonneg hr0.le n) zero_lt_one hn1) (by positivity) zero_le_one
        _ = r ^ n := by ring
  have hrange_eq : ∑ n ∈ Finset.range M, c n * (w n : ℂ) =
      ∑ n ∈ Finset.Ico 1 M, c n * (((r ^ n / (n : ℝ)) : ℝ) : ℂ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hM_ge1, Finset.sum_range_one]
    simp only [w, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
    simp [hn0]
  have hw_nn : ∀ n, 0 ≤ w n := fun n => by
    dsimp [w]; split_ifs
    · exact le_rfl
    · exact div_nonneg (pow_nonneg hr0.le n) (Nat.cast_nonneg n)
  have hw_anti : ∀ n ≥ 1, w (n + 1) ≤ w n := fun n hn => by
    have hn0 : n ≠ 0 := by omega
    have hn1 : n + 1 ≠ 0 := by omega
    simp only [w, hn0, hn1, ↓reduceIte]
    have hpow : r ^ (n + 1) ≤ r ^ n := by rw [pow_succ]; nlinarith [pow_nonneg hr0.le n]
    exact div_le_div₀ (pow_nonneg hr0.le n) hpow (by exact_mod_cast (by omega : 0 < n))
      (by exact_mod_cast Nat.le_succ n)
  have htail := htsum_tail w hw_nn hw_anti hsum_w M hM_ge1
  have hwM_le : w M ≤ 1 / (M : ℝ) := by
    have hM0 : M ≠ 0 := by omega
    simp only [w, hM0, ↓reduceIte]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hr0.le hr1.le) hM_pos.le
  have htail2 : ‖(∑' n : ℕ, c n * (r : ℂ) ^ n / (n : ℂ)) -
      ∑ n ∈ Finset.Ico 1 M, c n * (((r ^ n / (n : ℝ)) : ℝ) : ℂ)‖ < ε / 4 := by
    rw [hts_eq, ← hrange_eq]
    exact htail.trans_lt ((mul_le_mul_of_nonneg_left hwM_le (by positivity)).trans_lt htail_bd)
  calc ‖(∑' n : ℕ, c n * (r : ℂ) ^ n / (n : ℂ)) - L‖
      = ‖((∑' n : ℕ, c n * (r : ℂ) ^ n / (n : ℂ)) - ∑ n ∈ Finset.Ico 1 M, c n * (((r ^ n / (n : ℝ)) : ℝ) : ℂ)) +
         ((∑ n ∈ Finset.Ico 1 M, c n * (((r ^ n / (n : ℝ)) : ℝ) : ℂ)) - F M) + (F M - L)‖ := by congr 1; ring
    _ ≤ ‖(∑' n : ℕ, c n * (r : ℂ) ^ n / (n : ℂ)) - ∑ n ∈ Finset.Ico 1 M, c n * (((r ^ n / (n : ℝ)) : ℝ) : ℂ)‖ +
        ‖(∑ n ∈ Finset.Ico 1 M, c n * (((r ^ n / (n : ℝ)) : ℝ) : ℂ)) - F M‖ + ‖F M - L‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 4 + ε / 4 + ε / 4 := add_lt_add (add_lt_add htail2 hfin) hFM
    _ < ε := by linarith

-- Explicit logarithm of 1 - exp(2πi a / d) for 1 ≤ a ≤ d - 1
private lemma log_one_sub_stdAddChar {d a : ℕ} [NeZero d] (ha1 : 1 ≤ a) (had : a < d) :
    Complex.log (1 - ZMod.stdAddChar (a : ZMod d)) =
      (Real.log (2 * Real.sin (Real.pi * (a : ℝ) / (d : ℝ))) : ℂ) +
      ((Real.pi * (a : ℝ) / (d : ℝ) - Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
  let θ : ℝ := Real.pi * (a : ℝ) / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ hd_pos]
    have : (a : ℝ) < (d : ℝ) := by exact_mod_cast had
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < 2 * Real.sin θ := mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have harg_gt : -Real.pi < θ - Real.pi / 2 := by linarith [Real.pi_pos]
  have harg_le : θ - Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hexp_eq : 1 - ZMod.stdAddChar (a : ZMod d) =
      ((2 * Real.sin θ : ℝ) : ℂ) * Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [show (a : ZMod d) = ((a : ℤ) : ZMod d) by simp, ZMod.stdAddChar_coe]
    have h2θ : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℤ) : ℂ) / (d : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [h2θ, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul]
      rw [Real.cos_sub_pi_div_two, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq θ]
    · simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_sub]
      rw [Real.sin_sub_pi_div_two, Real.sin_two_mul]
      ring
  have hval : 1 - ZMod.stdAddChar (a : ZMod d) =
      Complex.exp ((Real.log (2 * Real.sin θ) : ℂ) + ((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hsin_pos]
  rw [hval, Complex.log_exp]
  · simp [harg_gt]
  · simp [harg_le]

-- Gauss sum norm for primitive odd real Dirichlet character
private lemma norm_gaussSum_eq_sqrt {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt (d : ℝ) := by
  have hdft : ∀ k : ZMod d, ‖ZMod.dft χ k‖ ^ 2 = ‖χ (-k)‖ ^ 2 * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 := by
    intro k
    have h1 : ZMod.dft χ k = χ (-k) * gaussSum χ ZMod.stdAddChar := by
      rw [ZMod.dft_apply]
      have h2 : ∑ x : ZMod d, ZMod.stdAddChar (-(x * k)) • χ x =
          gaussSum χ (ZMod.stdAddChar.mulShift (-k)) := by
        unfold gaussSum
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [smul_eq_mul, AddChar.mulShift_apply, mul_comm (χ x)]
        congr 2; ring
      rw [h2, gaussSum_mulShift_of_isPrimitive _ hprim (-k), hinv]
    rw [h1, norm_mul, mul_pow]
  have hpar := OMA.R_mo_92437_R1.energy_id (fun x : ZMod d => χ x)
  simp_rw [hdft] at hpar
  rw [← Finset.sum_mul] at hpar
  have hneg : ∑ k : ZMod d, ‖χ (-k)‖ ^ 2 = ∑ x : ZMod d, ‖χ x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun _ => rfl
  rw [hneg] at hpar
  have hsum_pos : 0 < ∑ x : ZMod d, ‖χ x‖ ^ 2 := by
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨1, Finset.mem_univ _, ?_⟩
    simp
  have hsq : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (d : ℝ) := by
    nlinarith
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

-- Main analytic formula: ‖LFunction χ 1‖ = (π / d^(3/2)) * |∑_{a=1}^{d-1} a * χ(a)|
private lemma gaussSum_mul_LFunction_one {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ)
    (hχ : χ ≠ 1) (hd2 : 2 ≤ d) :
    gaussSum χ ZMod.stdAddChar * DirichletCharacter.LFunction χ 1 =
      -((Real.pi / (d : ℝ) : ℝ) : ℂ) * (∑ a ∈ Finset.Icc 1 (d - 1), (a : ℂ) * χ (a : ZMod d)) * Complex.I := by
  let G := gaussSum χ ZMod.stdAddChar
  -- Step 1: For r ∈ (0, 1), G * ∑' n, χ(n) * r^n / n = - ∑_{a=1}^{d-1} χ(a) * log(1 - r * stdAddChar a)
  have hpow_id : ∀ r : ℝ, 0 < r → r < 1 →
      G * (∑' n : ℕ, χ (n : ZMod d) * (r : ℂ) ^ n / (n : ℂ)) =
        - ∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) * Complex.log (1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod d)) := by
    intro r hr0 hr1
    have hterm_log : ∀ a ∈ Finset.Icc 1 (d - 1),
        HasSum (fun n : ℕ => ((r : ℂ) * ZMod.stdAddChar (a : ZMod d)) ^ n / (n : ℂ))
          (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod d))) := by
      intro a _
      let z : ℂ := -((r : ℂ) * ZMod.stdAddChar (a : ZMod d))
      have hz : ‖z‖ < 1 := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          OMA.R_mo_92437_R1.char_norm, mul_one]
        exact hr1
      have hhs := (Complex.hasSum_taylorSeries_log hz).neg
      rw [show (1 : ℂ) + z = 1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod d) by dsimp [z]; ring] at hhs
      refine hhs.congr_fun fun n => ?_
      dsimp only [z]
      rw [neg_pow]
      have hsign : -((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n) = 1 := by
        rw [← pow_add, show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]; norm_num
      calc ((r : ℂ) * ZMod.stdAddChar (a : ZMod d)) ^ n / (n : ℂ)
          = (-((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n)) * (((r : ℂ) * ZMod.stdAddChar (a : ZMod d)) ^ n / (n : ℂ)) := by
              rw [hsign, one_mul]
        _ = -((-1 : ℂ) ^ (n + 1) * 1 ^ (n + 1) * (-(↑r * ZMod.stdAddChar (a : ZMod d))) ^ n / (n : ℂ)) := by
              rw [one_pow, mul_one, neg_pow]; ring
    have hsum_each : ∀ a ∈ Finset.Icc 1 (d - 1),
        HasSum (fun n : ℕ => χ (a : ZMod d) * (((r : ℂ) * ZMod.stdAddChar (a : ZMod d)) ^ n / (n : ℂ)))
          (χ (a : ZMod d) * (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod d)))) :=
      fun a ha => (hterm_log a ha).mul_left _
    have hsum_all := hasSum_sum hsum_each
    have hts := hsum_all.tsum_eq
    simp only [mul_neg, Finset.sum_neg_distrib] at hts
    rw [← hts, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hgs : G * χ (n : ZMod d) = ∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) * ZMod.stdAddChar (a : ZMod d) ^ n := by
      have h1 := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (n : ZMod d)
      rw [hinv, mul_comm] at h1
      rw [← h1]
      unfold gaussSum
      have h0 : χ (0 : ZMod d) = 0 := χ.map_zero' (by omega)
      have hbij : ∑ x : ZMod d, χ x * ZMod.stdAddChar.mulShift (n : ZMod d) x =
          ∑ a ∈ Finset.range d, χ (a : ZMod d) * ZMod.stdAddChar (a : ZMod d) ^ n := by
        refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr x.val_lt) ?_ ?_ ?_
        · intro x _ y _ hxy; exact ZMod.val_injective d hxy
        · intro a ha; exact ⟨(a : ZMod d), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩
        · intro x _
          rw [ZMod.natCast_zmod_val, AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      rw [hbij, ← Finset.sum_range_add_sum_Ico _ (show 1 ≤ d by omega), Finset.sum_range_one]
      simp only [Nat.cast_zero, h0, zero_mul, zero_add]
      rw [show Finset.Ico 1 d = Finset.Icc 1 (d - 1) by ext a; simp; omega]
    have hnum : ∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) * ((r : ℂ) * ZMod.stdAddChar (a : ZMod d)) ^ n =
        G * χ (n : ZMod d) * (r : ℂ) ^ n := by
      rw [hgs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_pow]; ring
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← mul_assoc, hnum]
  -- Step 2: Take r → 1⁻ on both sides
  have hLHS : Tendsto (fun r : ℝ => G * (∑' n : ℕ, χ (n : ZMod d) * (r : ℂ) ^ n / (n : ℂ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (G * DirichletCharacter.LFunction χ 1)) :=
    tendsto_const_nhds.mul (abel_limit_LFunction_eq_pow χ hχ)
  have hRHS_lim : Tendsto (fun r : ℝ =>
      - ∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) * Complex.log (1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod d)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (- ∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) * Complex.log (1 - ZMod.stdAddChar (a : ZMod d)))) := by
    refine Tendsto.neg (tendsto_finsetSum _ fun a ha => ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have had : a < d := by have := (Finset.mem_Icc.mp ha).2; omega
    have hslit : 1 - ZMod.stdAddChar (a : ZMod d) ∈ Complex.slitPlane := by
      left
      rw [show (a : ZMod d) = ((a : ℤ) : ZMod d) by simp, ZMod.stdAddChar_coe]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℤ) : ℂ) / (d : ℂ) =
          (((2 * Real.pi * (a : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.sub_re, Complex.one_re, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      simp only [mul_zero, sub_zero, zero_mul, add_zero]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast NeZero.pos d
      let θ : ℝ := Real.pi * (a : ℝ) / (d : ℝ)
      have hθ_pos : 0 < θ := by dsimp [θ]; positivity
      have hθ_lt : θ < Real.pi := by
        dsimp [θ]; rw [div_lt_iff₀ hd_pos]; have : (a : ℝ) < (d : ℝ) := by exact_mod_cast had
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have h2θ : 2 * Real.pi * (a : ℝ) / (d : ℝ) = 2 * θ := by dsimp [θ]; ring
      rw [h2θ, Real.cos_two_mul']
      have h1 : 1 - (Real.cos θ ^ 2 - Real.sin θ ^ 2) = 2 * Real.sin θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      linarith [sq_pos_of_pos hsin_pos]
    have hcont : ContinuousAt (fun r : ℝ => Complex.log (1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod d))) 1 := by
      have h1 : ContinuousAt (fun r : ℝ => 1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod d)) 1 :=
        continuousAt_const.sub ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)
      have h2 : ContinuousAt Complex.log (1 - ((1 : ℝ) : ℂ) * ZMod.stdAddChar (a : ZMod d)) :=
        (Complex.differentiableAt_log (by simpa using hslit)).continuousAt
      exact ContinuousAt.comp (g := Complex.log) h2 h1
    have hlim : Tendsto (fun r : ℝ => Complex.log (1 - (r : ℂ) * ZMod.stdAddChar (a : ZMod d)))
        (𝓝[<] (1 : ℝ)) (𝓝 (Complex.log (1 - ((1 : ℝ) : ℂ) * ZMod.stdAddChar (a : ZMod d)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simp only [Complex.ofReal_one, one_mul] at hlim
    exact tendsto_const_nhds.mul hlim
  have hRHS : Tendsto (fun r : ℝ => G * (∑' n : ℕ, χ (n : ZMod d) * (r : ℂ) ^ n / (n : ℂ)))
      (𝓝[<] (1 : ℝ))
      (𝓝 (- ∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) * Complex.log (1 - ZMod.stdAddChar (a : ZMod d)))) := by
    have hev_pos : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ)))
    refine hRHS_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_pos] with r (hr1 : r < 1) (hr0 : 0 < r)
    exact (hpow_id r hr0 hr1).symm
  have heq := tendsto_nhds_unique hLHS hRHS
  rw [heq]
  -- Step 3: Simplify - ∑_{a=1}^{d-1} χ(a) * log(1 - stdAddChar a)
  have hsub_log : ∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) * Complex.log (1 - ZMod.stdAddChar (a : ZMod d)) =
      (∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) * (Real.log (2 * Real.sin (Real.pi * (a : ℝ) / (d : ℝ))) : ℂ)) +
      (∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) * ((Real.pi * (a : ℝ) / (d : ℝ) - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have had : a < d := by have := (Finset.mem_Icc.mp ha).2; omega
    rw [log_one_sub_stdAddChar ha1 had]; ring
  rw [hsub_log]
  -- Real-log sum vanishes by a ↦ d - a symmetry
  have hreal_zero : ∑ a ∈ Finset.Icc 1 (d - 1),
      χ (a : ZMod d) * (Real.log (2 * Real.sin (Real.pi * (a : ℝ) / (d : ℝ))) : ℂ) = 0 := by
    let S := ∑ a ∈ Finset.Icc 1 (d - 1),
      χ (a : ZMod d) * (Real.log (2 * Real.sin (Real.pi * (a : ℝ) / (d : ℝ))) : ℂ)
    have hflip : S = -S := by
      dsimp only [S]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun a _ => d - a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro b hb; refine ⟨d - b, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hb).2; omega,
          by have := (Finset.mem_Icc.mp hb).1; omega⟩, by have := (Finset.mem_Icc.mp hb).2; omega⟩
      · intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have had : a ≤ d - 1 := (Finset.mem_Icc.mp ha).2
        have hχneg : χ ((d - a : ℕ) : ZMod d) = -χ (a : ZMod d) := by
          have : ((d - a : ℕ) : ZMod d) = -(a : ZMod d) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
          rw [this, show -(a : ZMod d) = (-1 : ZMod d) * (a : ZMod d) by ring, map_mul, hodd, neg_one_mul]
        have hsin : Real.sin (Real.pi * ((d - a : ℕ) : ℝ) / (d : ℝ)) = Real.sin (Real.pi * (a : ℝ) / (d : ℝ)) := by
          rw [Nat.cast_sub (by omega)]
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
          rw [show Real.pi * ((d : ℝ) - (a : ℝ)) / (d : ℝ) = Real.pi - Real.pi * (a : ℝ) / (d : ℝ) by field_simp [hd0]]
          exact Real.sin_pi_sub _
        rw [hχneg, hsin]; ring
    have : (2 : ℂ) * S = 0 := by linear_combination hflip
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  rw [hreal_zero, zero_add]
  -- Constant -π/2 term vanishes since ∑ χ(a) = 0
  have hsum_chi0 : ∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) = 0 := by
    have hz := χ.sum_eq_zero_of_ne_one hχ
    have h0 : χ (0 : ZMod d) = 0 := χ.map_zero' (by omega)
    have hbij : ∑ x : ZMod d, χ x = ∑ a ∈ Finset.range d, χ (a : ZMod d) := by
      refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr x.val_lt)
        (fun x _ y _ h => ZMod.val_injective d h)
        (fun a ha => ⟨(a : ZMod d), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩)
        (fun x _ => by rw [ZMod.natCast_zmod_val])
    rw [hbij, ← Finset.sum_range_add_sum_Ico _ (show 1 ≤ d by omega), Finset.sum_range_one] at hz
    simp only [Nat.cast_zero, h0, zero_add] at hz
    rwa [show Finset.Ico 1 d = Finset.Icc 1 (d - 1) by ext a; simp; omega] at hz
  rw [← Finset.sum_mul]
  have hsplit : ∑ a ∈ Finset.Icc 1 (d - 1), χ (a : ZMod d) * ((Real.pi * (a : ℝ) / (d : ℝ) - Real.pi / 2 : ℝ) : ℂ) =
      ((Real.pi / (d : ℝ) : ℝ) : ℂ) * ∑ a ∈ Finset.Icc 1 (d - 1), (a : ℂ) * χ (a : ZMod d) := by
    have h1 : ∀ a ∈ Finset.Icc 1 (d - 1),
        χ (a : ZMod d) * ((Real.pi * (a : ℝ) / (d : ℝ) - Real.pi / 2 : ℝ) : ℂ) =
        ((Real.pi / (d : ℝ) : ℝ) : ℂ) * ((a : ℂ) * χ (a : ZMod d)) - ((Real.pi / 2 : ℝ) : ℂ) * χ (a : ZMod d) := by
      intro a _; push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_chi0, mul_zero, sub_zero]
  rw [hsplit]; ring

-- ============================================================================
-- Section 4: Elementary half-interval Jacobi sum identity
-- ============================================================================

private lemma half_interval_jacobi_identity {d : ℕ} (hd8 : d % 8 = 7) :
    -(∑ a ∈ Finset.Icc 1 (d - 1), (a : ℤ) * jacobiSym (a : ℤ) d) =
      (d : ℤ) * ∑ a ∈ Finset.Icc 1 (d / 2), jacobiSym (a : ℤ) d := by
  have hd_odd : Odd d := ⟨d / 2, by omega⟩
  have h2d : jacobiSym 2 d = 1 := by
    rw [jacobiSym.at_two hd_odd]
    have hd8Z : (d : ZMod 8) = 7 := by rw [← ZMod.natCast_mod, hd8]; rfl
    rw [hd8Z]; decide
  have hneg : ∀ a : ℕ, 1 ≤ a → a ≤ d - 1 → jacobiSym ((d - a : ℕ) : ℤ) d = -jacobiSym (a : ℤ) d := by
    intro a ha1 had
    rw [Nat.cast_sub (by omega)]
    have hmod : ((d : ℤ) - (a : ℤ)) % (d : ℤ) = (-(a : ℤ)) % (d : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have : ((d : ℤ) - (a : ℤ)) - -(a : ℤ) = (d : ℤ) := by ring
      rw [this, Int.emod_self]
    rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, show -(a : ℤ) = -1 * (a : ℤ) by ring,
      jacobiSym.mul_left, jacobiSym.at_neg_one hd_odd]
    have hd4Z : (d : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod, show d % 4 = 3 by omega]; rfl
    have hχ4 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    rw [hd4Z, hχ4]; ring
  let S : ℤ := ∑ a ∈ Finset.Icc 1 (d - 1), (a : ℤ) * jacobiSym (a : ℤ) d
  let H : ℤ := ∑ k ∈ Finset.Icc 1 (d / 2), (k : ℤ) * jacobiSym (k : ℤ) d
  let A : ℤ := ∑ k ∈ Finset.Icc 1 (d / 2), jacobiSym (k : ℤ) d
  -- Identity 1: S = 2 * H - d * A (splitting [1, d-1] into [1, d/2] and [d/2+1, d-1])
  have hId1 : S = 2 * H - (d : ℤ) * A := by
    have hsplit : Finset.Icc 1 (d - 1) = Finset.Icc 1 (d / 2) ∪ Finset.Icc (d / 2 + 1) (d - 1) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (d / 2)) (Finset.Icc (d / 2 + 1) (d - 1)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have hhi : ∑ a ∈ Finset.Icc (d / 2 + 1) (d - 1), (a : ℤ) * jacobiSym (a : ℤ) d =
        H - (d : ℤ) * A := by
      have hbij : ∑ a ∈ Finset.Icc (d / 2 + 1) (d - 1), (a : ℤ) * jacobiSym (a : ℤ) d =
          ∑ k ∈ Finset.Icc 1 (d / 2), ((d - k : ℕ) : ℤ) * jacobiSym ((d - k : ℕ) : ℤ) d := by
        refine Finset.sum_bij (fun a _ => d - a) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; refine ⟨d - k, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).2; omega,
            by have := (Finset.mem_Icc.mp hk).1; omega⟩, by have := (Finset.mem_Icc.mp hk).2; omega⟩
        · intro a ha; simp only [Finset.mem_Icc] at ha; congr 2 <;> omega
      rw [hbij]
      have hterm : ∀ k ∈ Finset.Icc 1 (d / 2),
          ((d - k : ℕ) : ℤ) * jacobiSym ((d - k : ℕ) : ℤ) d =
          (k : ℤ) * jacobiSym (k : ℤ) d - (d : ℤ) * jacobiSym (k : ℤ) d := by
        intro k hk
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hkd := (Finset.mem_Icc.mp hk).2
        rw [hneg k hk1 (by omega), Nat.cast_sub (by omega)]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [S]
    rw [hsplit, Finset.sum_union hdisj, hhi]
    dsimp only [H]; ring
  -- Identity 2: S = 4 * H - d * A (splitting [1, d-1] into even 2k and odd d - 2k)
  have hId2 : S = 4 * H - (d : ℤ) * A := by
    let Ev := (Finset.Icc 1 (d - 1)).filter Even
    let Od := (Finset.Icc 1 (d - 1)).filter (fun a => ¬ Even a)
    have hpart : Finset.Icc 1 (d - 1) = Ev ∪ Od := by
      ext a; simp only [Ev, Od, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Ev Od := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have heven : ∑ a ∈ Ev, (a : ℤ) * jacobiSym (a : ℤ) d = 2 * H := by
      have hbij : ∑ a ∈ Ev, (a : ℤ) * jacobiSym (a : ℤ) d =
          ∑ k ∈ Finset.Icc 1 (d / 2), ((2 * k : ℕ) : ℤ) * jacobiSym ((2 * k : ℕ) : ℤ) d := by
        refine Finset.sum_bij (fun a _ => a / 2) ?_ ?_ ?_ ?_
        · intro a ha; obtain ⟨ha1, hev⟩ := Finset.mem_filter.mp ha
          simp only [Finset.mem_Icc] at ha1 ⊢; obtain ⟨k, rfl⟩ := hev; omega
        · intro a ha b hb hab
          obtain ⟨_, ⟨ka, rfl⟩⟩ := Finset.mem_filter.mp ha
          obtain ⟨_, ⟨kb, rfl⟩⟩ := Finset.mem_filter.mp hb; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨2 * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, by ring⟩⟩, by omega⟩
        · intro a ha; obtain ⟨_, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp ha
          congr 2 <;> omega
      rw [hbij]
      have hterm : ∀ k ∈ Finset.Icc 1 (d / 2),
          ((2 * k : ℕ) : ℤ) * jacobiSym ((2 * k : ℕ) : ℤ) d = 2 * ((k : ℤ) * jacobiSym (k : ℤ) d) := by
        intro k _
        rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, h2d]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hodd : ∑ a ∈ Od, (a : ℤ) * jacobiSym (a : ℤ) d = 2 * H - (d : ℤ) * A := by
      have hbij : ∑ a ∈ Od, (a : ℤ) * jacobiSym (a : ℤ) d =
          ∑ k ∈ Finset.Icc 1 (d / 2), ((d - 2 * k : ℕ) : ℤ) * jacobiSym ((d - 2 * k : ℕ) : ℤ) d := by
        refine Finset.sum_bij (fun a _ => (d - a) / 2) ?_ ?_ ?_ ?_
        · intro a ha; obtain ⟨ha1, hod⟩ := Finset.mem_filter.mp ha
          simp only [Finset.mem_Icc] at ha1 ⊢
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hod; omega
        · intro a ha b hb hab
          obtain ⟨ha1, hoda⟩ := Finset.mem_filter.mp ha
          obtain ⟨hb1, hodb⟩ := Finset.mem_filter.mp hb
          simp only [Finset.mem_Icc] at ha1 hb1
          obtain ⟨ka, hka⟩ := Nat.not_even_iff_odd.mp hoda
          obtain ⟨kb, hkb⟩ := Nat.not_even_iff_odd.mp hodb; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          refine ⟨d - 2 * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
          rw [Nat.not_even_iff_odd]; exact ⟨d / 2 - k, by omega⟩
        · intro a ha
          obtain ⟨ha1, hod⟩ := Finset.mem_filter.mp ha
          simp only [Finset.mem_Icc] at ha1
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hod
          congr 2 <;> omega
      rw [hbij]
      have hterm : ∀ k ∈ Finset.Icc 1 (d / 2),
          ((d - 2 * k : ℕ) : ℤ) * jacobiSym ((d - 2 * k : ℕ) : ℤ) d =
          2 * ((k : ℤ) * jacobiSym (k : ℤ) d) - (d : ℤ) * jacobiSym (k : ℤ) d := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [hneg (2 * k) (by omega) (by omega), Nat.cast_sub (by omega),
          Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, h2d]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [S]
    rw [hpart, Finset.sum_union hdisj, heven, hodd]; ring
  linarith

-- ============================================================================
-- Section 5: Final assembly of OMA.R_mo_92437_R1.H1
-- ============================================================================

private lemma H1_proof : OMA.R_mo_92437_R1.H1 := by
  intro d hd8 hdf _ _
  obtain ⟨hd7, _, hsf, hm2, _, _⟩ := d_props hd8 hdf
  have _ : NeZero d := ⟨by omega⟩
  let m := (d + 1) / 4
  have hm1 : 1 ≤ m := by omega
  let _ := quadField_no_root hm1
  let _ : NumberField (QuadField m) := quadField_numberField hm1
  have hL : DirichletCharacter.LFunction (quadChar d) 1 =
      ((Real.pi * (NumberField.classNumber (QuadField m) : ℝ) / Real.sqrt (d : ℝ) : ℝ) : ℂ) :=
    LFunction_one_eq_classNumber hd8 hsf
  have hprim : (quadChar d).IsPrimitive := quadChar_isPrimitive hd8 hdf
  have hodd : (quadChar d).Odd := quadChar_odd hd8
  have hinv : (quadChar d)⁻¹ = quadChar d := quadChar_inv
  have hne1 : quadChar d ≠ 1 := quadChar_ne_one hd8
  have hG : ‖gaussSum (quadChar d) ZMod.stdAddChar‖ = Real.sqrt (d : ℝ) :=
    norm_gaussSum_eq_sqrt (quadChar d) hprim hinv
  have hGL := gaussSum_mul_LFunction_one (quadChar d) hprim hodd hinv hne1 (by omega)
  have hsum_cast : ∑ a ∈ Finset.Icc 1 (d - 1), (a : ℂ) * quadChar d (a : ZMod d) =
      ((∑ a ∈ Finset.Icc 1 (d - 1), (a : ℤ) * jacobiSym (a : ℤ) d : ℤ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [quadChar_apply_nat]
  have hhalf := half_interval_jacobi_identity hd8
  have hnorm_eq := congrArg norm hGL
  rw [norm_mul, hG, hL, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), hsum_cast,
    norm_mul, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_intCast, Complex.norm_I, mul_one] at hnorm_eq
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := hsqrt_pos.ne'
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hLHS : Real.sqrt (d : ℝ) * (Real.pi * (NumberField.classNumber (QuadField m) : ℝ) / Real.sqrt (d : ℝ)) =
      Real.pi * (NumberField.classNumber (QuadField m) : ℝ) := by
    field_simp [hsqrt_ne]
  rw [hLHS] at hnorm_eq
  have habs_eq : |((∑ a ∈ Finset.Icc 1 (d - 1), (a : ℤ) * jacobiSym (a : ℤ) d : ℤ) : ℝ)| =
      (d : ℝ) * ((∑ a ∈ Finset.Icc 1 (d / 2), jacobiSym (a : ℤ) d).natAbs : ℝ) := by
    rw [← abs_neg, ← Int.cast_neg, hhalf, Int.cast_mul, Int.cast_natCast,
      abs_mul, abs_of_pos hd_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs_eq] at hnorm_eq
  have hRHS : Real.pi / (d : ℝ) * ((d : ℝ) * ((∑ a ∈ Finset.Icc 1 (d / 2), jacobiSym (a : ℤ) d).natAbs : ℝ)) =
      Real.pi * ((∑ a ∈ Finset.Icc 1 (d / 2), jacobiSym (a : ℤ) d).natAbs : ℝ) := by
    field_simp [hd_pos.ne']
  rw [hRHS] at hnorm_eq
  have hclassR : (NumberField.classNumber (QuadField m) : ℝ) =
      ((∑ a ∈ Finset.Icc 1 (d / 2), jacobiSym (a : ℤ) d).natAbs : ℝ) :=
    mul_left_cancel₀ hpi_pos.ne' hnorm_eq
  have hclass : NumberField.classNumber (QuadField m) =
      (∑ a ∈ Finset.Icc 1 (d / 2), jacobiSym (a : ℤ) d).natAbs := by
    exact_mod_cast hclassR
  exact ⟨QuadField m, inferInstance, inferInstance, quadField_finrank m, hclass⟩

end OMA.P_mo_92437_R1_H1

theorem OMA.solution : OMA.R_mo_92437_R1.H1 := OMA.P_mo_92437_R1_H1.H1_proof
