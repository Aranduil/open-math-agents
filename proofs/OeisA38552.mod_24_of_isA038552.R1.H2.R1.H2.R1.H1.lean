import OMAReductions.R_OeisA38552_mod_24_of_isA038552_R1_H2_R1_H2_R1
import Mathlib

/-!
The squarefree radicands in this interval congruent to 3 modulo 24 are
339, 411, 435, 483, 555, and 579. Their class numbers are 6, 6, 4, 4, 4, 8.
Larger witnesses are 771, 627, and 1299. The integral basis computations
and the ideal products used below extend the previous interval argument.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/417885
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418123
namespace OMA.P_OeisA38552_mod_24_of_isA038552_R1_H2_R1_H2_R1_H1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c6f63d4c02f75ee90340a1181dd76345bdf61d4/proofs/OeisA38552.mod_24_of_isA038552.R1.H3.R1.H1.R1.H1.lean (via LTS Wiki)
-- The source above supplies the quadratic field lemmas and the class group counting argument.
open NumberField Polynomial
open scoped nonZeroDivisors

section QuadField

variable (k c : ℕ)

private noncomputable def polyK : ℚ[X] := X ^ 2 + C (k : ℚ)

private lemma polyK_natDegree : (polyK k).natDegree = 2 := by
  dsimp [polyK]
  compute_degree!

private lemma polyK_monic : (polyK k).Monic := by
  dsimp [polyK]
  exact Polynomial.monic_X_pow_add_C (k : ℚ) (by norm_num)

private lemma polyK_ne_zero : polyK k ≠ 0 := (polyK_monic k).ne_zero

private lemma polyK_irreducible (hk : 0 < k) : Irreducible (polyK k) := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hno : ∀ r : ℚ, (polyK k).eval r ≠ 0 := by
    intro r
    simp only [polyK, eval_add, eval_pow, eval_X, eval_C]
    nlinarith [sq_nonneg r]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [polyK_natDegree] at hdeg
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := fun h => by rw [h, zero_mul] at hfg; exact polyK_ne_zero k hfg
    have hg0 : g ≠ 0 := fun h => by rw [h, mul_zero] at hfg; exact polyK_ne_zero k hfg
    have hdeg : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, polyK_natDegree]
    by_cases hf1 : f.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hf1]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 =>
        hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hf1, h0, map_zero])))
    · by_cases hg1 : g.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg1]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 =>
          hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg1, h0, map_zero])))
      · exfalso
        have hfdeg : f.natDegree = 1 := by omega
        have hc1 : f.coeff 1 ≠ 0 := by
          rw [← hfdeg, ← Polynomial.leadingCoeff]
          exact Polynomial.leadingCoeff_ne_zero.mpr hf0
        have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
          Polynomial.eq_X_add_C_of_degree_le_one
            (by rw [Polynomial.degree_eq_natDegree hf0, hfdeg]; exact le_rfl)
        let r : ℚ := -(f.coeff 0) / (f.coeff 1)
        have hfr : f.eval r = 0 := by
          rw [hf_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          field_simp [hc1]
          ring
        exact hno r (by rw [hfg, eval_mul, hfr, zero_mul])

private abbrev QK (k : ℕ) := AdjoinRoot (polyK k)

private noncomputable def αK (k : ℕ) : QK k := AdjoinRoot.root (polyK k)

private lemma αK_sq (k : ℕ) : (αK k) ^ 2 = -(k : QK k) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (polyK k)) (αK k) (X ^ 2 + C (k : ℚ)) = 0 :=
    AdjoinRoot.eval₂_root (polyK k)
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_natCast] at h
  linear_combination h

private noncomputable def ωK (k : ℕ) [Fact (Irreducible (polyK k))] : QK k :=
  (1 + αK k) / 2

private lemma ωK_sq {k c : ℕ} [Fact (Irreducible (polyK k))] (hc : k + 1 = 4 * c) :
    (ωK k) ^ 2 = ωK k - (c : QK k) := by
  have hkc : (k : QK k) + 1 = 4 * (c : QK k) := by exact_mod_cast hc
  dsimp only [ωK]
  linear_combination (1 / 4 : QK k) * αK_sq k - (1 / 4 : QK k) * hkc

private lemma ωK_isIntegral {k c : ℕ} [Fact (Irreducible (polyK k))] (hc : k + 1 = 4 * c) :
    IsIntegral ℤ (ωK k) := by
  refine ⟨X ^ 2 - X + C (c : ℤ), ?_, ?_⟩
  · have h1 : (X ^ 2 - X + C (c : ℤ)).natDegree = 2 := by compute_degree!
    rw [Polynomial.Monic, Polynomial.leadingCoeff, h1, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, eq_intCast, Int.cast_natCast]
    linear_combination ωK_sq hc

private noncomputable def ωO {k c : ℕ} [Fact (Irreducible (polyK k))] (hc : k + 1 = 4 * c) :
    𝓞 (QK k) :=
  ⟨ωK k, ωK_isIntegral hc⟩

private lemma ωO_sq {k c : ℕ} [Fact (Irreducible (polyK k))] (hc : k + 1 = 4 * c) :
    (ωO hc) ^ 2 = ωO hc - (c : 𝓞 (QK k)) := by
  apply Subtype.ext
  change (ωK k) ^ 2 = ωK k - (c : QK k)
  exact ωK_sq hc

private lemma exists_coords_K {k : ℕ} [Fact (Irreducible (polyK k))] (z : QK k) :
    ∃ p q : ℚ, z = (p : QK k) + (q : QK k) * αK k := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
  let r := f %ₘ polyK k
  have hmk : AdjoinRoot.mk (polyK k) f = AdjoinRoot.mk (polyK k) r := by
    have hdiv := Polynomial.modByMonic_add_div f (polyK k)
    have h1 : AdjoinRoot.mk (polyK k) (r + polyK k * (f /ₘ polyK k)) = AdjoinRoot.mk (polyK k) f :=
      congrArg (AdjoinRoot.mk (polyK k)) hdiv
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h1
    exact h1.symm
  have hr_deg : r.degree ≤ 1 := by
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.degree_zero]; exact bot_le
    · have hlt := Polynomial.degree_modByMonic_lt f (polyK_monic k)
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree (polyK_ne_zero k),
        polyK_natDegree] at hlt
      have hnat : r.natDegree < 2 := by exact_mod_cast hlt
      rw [Polynomial.degree_eq_natDegree hr0]
      exact_mod_cast (show r.natDegree ≤ 1 by omega)
  have hr_eq : r = C (r.coeff 1) * X + C (r.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hr_deg
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  rw [hmk]
  conv_lhs => rw [hr_eq]
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hof : ∀ q : ℚ, AdjoinRoot.of (polyK k) q = (q : QK k) :=
    fun q => map_ratCast (AdjoinRoot.of (polyK k)) q
  rw [hof, hof]
  change (r.coeff 1 : QK k) * αK k + (r.coeff 0 : QK k) =
    (r.coeff 0 : QK k) + (r.coeff 1 : QK k) * αK k
  ring

private lemma coords_unique_K {k : ℕ} [Fact (Irreducible (polyK k))] (hk : 0 < k)
    {p₁ q₁ p₂ q₂ : ℚ}
    (h : (p₁ : QK k) + (q₁ : QK k) * αK k = (p₂ : QK k) + (q₂ : QK k) * αK k) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hsub : ((p₁ - p₂ : ℚ) : QK k) + ((q₁ - q₂ : ℚ) : QK k) * αK k = 0 := by
    push_cast; linear_combination h
  by_cases hq : q₁ = q₂
  · refine ⟨?_, hq⟩
    rw [hq, sub_self, Rat.cast_zero, zero_mul, add_zero] at hsub
    have h0 : p₁ - p₂ = 0 := by exact_mod_cast hsub
    linarith
  · exfalso
    have hq' : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hq
    have hqK : ((q₁ - q₂ : ℚ) : QK k) ≠ 0 := by exact_mod_cast hq'
    have hα : αK k = (((-(p₁ - p₂) / (q₁ - q₂) : ℚ)) : QK k) := by
      rw [Rat.cast_div, Rat.cast_neg, eq_div_iff hqK]
      linear_combination hsub
    have hsq : ((-(p₁ - p₂) / (q₁ - q₂) : ℚ) ^ 2 + (k : ℚ) : ℚ) = 0 := by
      have hK : (((-(p₁ - p₂) / (q₁ - q₂) : ℚ) ^ 2 + (k : ℚ) : ℚ) : QK k) = 0 := by
        rw [Rat.cast_add, Rat.cast_pow, Rat.cast_natCast, ← hα, αK_sq]
        ring
      exact_mod_cast hK
    nlinarith [sq_nonneg (-(p₁ - p₂) / (q₁ - q₂))]

private lemma isInt_of_mul_sqf_sq_int {k : ℕ} (hsq : Squarefree k) {r : ℚ} {m : ℤ}
    (h : (k : ℚ) * r ^ 2 = (m : ℚ)) : ∃ v : ℤ, (v : ℚ) = r := by
  have hden : r.den = 1 := by
    have hnum : (k : ℤ) * r.num ^ 2 = m * (r.den : ℤ) ^ 2 := by
      have hrat : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
      have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
      have hq : (k : ℚ) * (r.num : ℚ) ^ 2 = (m : ℚ) * (r.den : ℚ) ^ 2 := by
        rw [← hrat] at h
        field_simp [hd0] at h
        linarith
      exact_mod_cast hq
    have hdvd : (r.den : ℤ) ^ 2 ∣ (k : ℤ) * r.num ^ 2 := ⟨m, by linarith⟩
    have hdvdN : r.den ^ 2 ∣ k * r.num.natAbs ^ 2 := by
      have : ((r.den ^ 2 : ℕ) : ℤ) ∣ ((k * r.num.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast
        simpa [sq_abs, Int.natCast_natAbs] using hdvd
      exact Int.ofNat_dvd.mp this
    have hcop : (r.den ^ 2).Coprime (r.num.natAbs ^ 2) :=
      (r.reduced.symm.pow_left 2).pow_right 2
    have hdk : r.den * r.den ∣ k := by
      simpa [sq] using hcop.dvd_of_dvd_mul_right hdvdN
    exact Nat.isUnit_iff.mp (hsq r.den hdk)
  refine ⟨r.num, ?_⟩
  rw [← Rat.num_div_den r, hden]
  simp

private lemma ringOfIntegers_basis_rep {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (x : 𝓞 (QK k)) :
    ∃ a b : ℤ, x = (a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc := by
  have hk : 0 < k := Nat.pos_of_ne_zero hsq.ne_zero
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  obtain ⟨p, q, hspec⟩ := exists_coords_K (x : QK k)
  have hx : IsIntegral ℤ (x : QK k) := x.2
  suffices hK : ∃ a b : ℤ, (x : QK k) = (a : QK k) + (b : QK k) * ωK k by
    obtain ⟨a, b, hab⟩ := hK
    refine ⟨a, b, Subtype.ext ?_⟩
    change (x : QK k) = (algebraMap (𝓞 (QK k)) (QK k)) ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc)
    rw [hab, map_add, map_mul, map_intCast, map_intCast]
    rfl
  by_cases hq : q = 0
  · have hp_int : IsIntegral ℤ p := by
      rw [hq, Rat.cast_zero, zero_mul, add_zero] at hspec
      obtain ⟨f, hf_monic, hf_eval⟩ := hx
      refine ⟨f, hf_monic, ?_⟩
      rw [hspec] at hf_eval
      have hcomp : (algebraMap ℚ (QK k)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (QK k) := by
        ext; simp
      have hmap : Polynomial.eval₂ (algebraMap ℤ (QK k)) ((p : ℚ) : QK k) f =
          ((Polynomial.eval₂ (algebraMap ℤ ℚ) p f : ℚ) : QK k) := by
        rw [← hcomp]
        exact (Polynomial.hom_eval₂ f (algebraMap ℤ ℚ) (algebraMap ℚ (QK k)) p).symm
      rw [hmap] at hf_eval
      exact_mod_cast hf_eval
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp_int
    refine ⟨a, 0, ?_⟩
    rw [hspec, hq, ← ha]
    simp
  · let M : ℚ[X] := X ^ 2 - C (2 * p) * X + C (p ^ 2 + (k : ℚ) * q ^ 2)
    have hM_deg : M.natDegree = 2 := by dsimp [M]; compute_degree!
    have hM_monic : M.Monic := by
      dsimp [M]
      have hdeg : (X ^ 2 - C (2 * p) * X + C (p ^ 2 + (k : ℚ) * q ^ 2) : ℚ[X]).natDegree = 2 := by
        compute_degree!
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
        Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hM_eval : Polynomial.aeval (x : QK k) M = 0 := by
      simp only [M, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
      rw [hspec]
      push_cast
      linear_combination (q : QK k) ^ 2 * αK_sq k
    have hM_no_root : ∀ r : ℚ, M.eval r ≠ 0 := by
      intro r hr
      simp only [M, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at hr
      have hsq0 : (r - p) ^ 2 + (k : ℚ) * q ^ 2 = 0 := by linarith
      have hpos : 0 < (k : ℚ) * q ^ 2 := mul_pos hkQ (sq_pos_of_ne_zero hq)
      nlinarith [sq_nonneg (r - p)]
    have hM_irred : Irreducible M := by
      refine ⟨?_, ?_⟩
      · intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [hM_deg] at h0; omega
      · intro f g hfg
        have hf0 : f ≠ 0 := fun h => by rw [h, zero_mul] at hfg; exact hM_monic.ne_zero hfg
        have hg0 : g ≠ 0 := fun h => by rw [h, mul_zero] at hfg; exact hM_monic.ne_zero hfg
        have hd : f.natDegree + g.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hM_deg]
        by_cases hf1 : f.natDegree = 0
        · left
          rw [Polynomial.eq_C_of_natDegree_eq_zero hf1]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 =>
            hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hf1, h0, map_zero])))
        · by_cases hg1 : g.natDegree = 0
          · right
            rw [Polynomial.eq_C_of_natDegree_eq_zero hg1]
            exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 =>
              hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg1, h0, map_zero])))
          · exfalso
            have hfdeg : f.natDegree = 1 := by omega
            have hc1 : f.coeff 1 ≠ 0 := by
              rw [← hfdeg, ← Polynomial.leadingCoeff]
              exact Polynomial.leadingCoeff_ne_zero.mpr hf0
            have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
              Polynomial.eq_X_add_C_of_degree_le_one
                (by rw [Polynomial.degree_eq_natDegree hf0, hfdeg]; exact le_rfl)
            let r : ℚ := -(f.coeff 0) / (f.coeff 1)
            have hfr : f.eval r = 0 := by
              rw [hf_eq]
              simp only [eval_add, eval_mul, eval_C, eval_X, r]
              field_simp [hc1]
              ring
            exact hM_no_root r (by rw [hfg, eval_mul, hfr, zero_mul])
    have hmin : minpoly ℚ (x : QK k) = M :=
      (minpoly.eq_of_irreducible_of_monic hM_irred hM_eval hM_monic).symm
    have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) (S := QK k) hx
    rw [hmin] at hmap
    let g := minpoly ℤ (x : QK k)
    have hc1 : (g.coeff 1 : ℚ) = -(2 * p) := by
      have h := congrArg (fun f : ℚ[X] => f.coeff 1) hmap
      simp only [Polynomial.coeff_map, eq_intCast, M, coeff_add, coeff_sub, coeff_X_pow,
        coeff_C_mul, coeff_X, coeff_C] at h
      simpa using h.symm
    have hc0 : (g.coeff 0 : ℚ) = p ^ 2 + (k : ℚ) * q ^ 2 := by
      have h := congrArg (fun f : ℚ[X] => f.coeff 0) hmap
      simp only [Polynomial.coeff_map, eq_intCast, M, coeff_add, coeff_sub, coeff_X_pow,
        coeff_C_mul, coeff_X, coeff_C] at h
      simpa using h.symm
    let u : ℤ := -(g.coeff 1)
    let w : ℤ := g.coeff 0
    have hu : (u : ℚ) = 2 * p := by dsimp [u]; linarith
    have hw : (w : ℚ) = p ^ 2 + (k : ℚ) * q ^ 2 := hc0
    have hksq : (k : ℚ) * (2 * q) ^ 2 = ((4 * w - u ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hu, hw]; ring
    obtain ⟨v, hv⟩ := isInt_of_mul_sqf_sq_int hsq hksq
    have hcong : u ^ 2 + (k : ℤ) * v ^ 2 = 4 * w := by
      have hq4 : ((u ^ 2 + (k : ℤ) * v ^ 2 : ℤ) : ℚ) = ((4 * w : ℤ) : ℚ) := by
        push_cast; rw [hu, hv, hw]; ring
      exact_mod_cast hq4
    have hk4 : (k : ℤ) % 4 = 3 := by omega
    have hpar : (u - v) % 2 = 0 := by
      have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
      have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hu2 with hu0 | hu1 <;> rcases hv2 with hv0 | hv1
      · omega
      · exfalso
        have hu_eq : u = 2 * (u / 2) := by omega
        have hv_eq : v = 2 * (v / 2) + 1 := by omega
        have hsq1 : u ^ 2 = 4 * (u / 2) ^ 2 := (congrArg (· ^ 2) hu_eq).trans (by ring)
        have hsq2 : v ^ 2 = 4 * ((v / 2) ^ 2 + v / 2) + 1 := (congrArg (· ^ 2) hv_eq).trans (by ring)
        have hk_eq : (k : ℤ) = 4 * (c : ℤ) - 1 := by omega
        have hmul : (k : ℤ) * v ^ 2 = 4 * ((c : ℤ) * v ^ 2 - ((v / 2) ^ 2 + v / 2)) - 1 := by
          rw [hk_eq]; linear_combination -hsq2
        omega
      · exfalso
        have hu_eq : u = 2 * (u / 2) + 1 := by omega
        have hv_eq : v = 2 * (v / 2) := by omega
        have hsq1 : u ^ 2 = 4 * ((u / 2) ^ 2 + u / 2) + 1 := (congrArg (· ^ 2) hu_eq).trans (by ring)
        have hsq2 : v ^ 2 = 4 * (v / 2) ^ 2 := (congrArg (· ^ 2) hv_eq).trans (by ring)
        have hmul : (k : ℤ) * v ^ 2 = 4 * ((k : ℤ) * (v / 2) ^ 2) := by
          linear_combination (k : ℤ) * hsq2
        omega
      · omega
    let a : ℤ := (u - v) / 2
    have ha_eq : 2 * a + v = u := by omega
    refine ⟨a, v, ?_⟩
    rw [hspec]
    have hp_eq : p = (a : ℚ) + (v : ℚ) / 2 := by
      have : (2 * a + v : ℚ) = (u : ℚ) := by exact_mod_cast ha_eq
      linarith
    have hq_eq : q = (v : ℚ) / 2 := by linarith
    rw [hp_eq, hq_eq]
    dsimp [ωK]
    push_cast
    ring

private lemma basis_unique {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hk : 0 < k) (hc : k + 1 = 4 * c) {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : 𝓞 (QK k)) + (b₁ : 𝓞 (QK k)) * ωO hc =
      (a₂ : 𝓞 (QK k)) + (b₂ : 𝓞 (QK k)) * ωO hc) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hK : ((a₁ : ℚ) + (b₁ : ℚ) / 2 : QK k) + ((b₁ : ℚ) / 2 : QK k) * αK k =
      ((a₂ : ℚ) + (b₂ : ℚ) / 2 : QK k) + ((b₂ : ℚ) / 2 : QK k) * αK k := by
    have hval := congrArg (algebraMap (𝓞 (QK k)) (QK k)) h
    rw [map_add, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast, map_intCast] at hval
    change (a₁ : QK k) + (b₁ : QK k) * ωK k = (a₂ : QK k) + (b₂ : QK k) * ωK k at hval
    dsimp [ωK] at hval
    push_cast
    linear_combination hval
  have hK' : (((a₁ : ℚ) + (b₁ : ℚ) / 2 : ℚ) : QK k) + (((b₁ : ℚ) / 2 : ℚ) : QK k) * αK k =
      (((a₂ : ℚ) + (b₂ : ℚ) / 2 : ℚ) : QK k) + (((b₂ : ℚ) / 2 : ℚ) : QK k) * αK k := by
    simpa [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using hK
  obtain ⟨h1, h2⟩ := coords_unique_K hk hK'
  have hb : (b₁ : ℚ) = (b₂ : ℚ) := by linarith
  have ha : (a₁ : ℚ) = (a₂ : ℚ) := by linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private noncomputable def intBasis {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) : Module.Basis (Fin 2) ℤ (𝓞 (QK k)) :=
  Module.Basis.mk (v := ![1, ωO hc])
    (by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zsmul_eq_mul, mul_one] at hf
      have h0 : (f 0 : 𝓞 (QK k)) + (f 1 : 𝓞 (QK k)) * ωO hc =
          ((0 : ℤ) : 𝓞 (QK k)) + ((0 : ℤ) : 𝓞 (QK k)) * ωO hc := by
        simpa using hf
      obtain ⟨h00, h10⟩ := basis_unique (Nat.pos_of_ne_zero hsq.ne_zero) hc h0
      intro i
      fin_cases i
      · exact h00
      · exact h10)
    (by
      intro x _
      obtain ⟨a, b, rfl⟩ := ringOfIntegers_basis_rep hsq hc x
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![a, b], ?_⟩
      simp [Fin.sum_univ_two, zsmul_eq_mul])

private lemma trace_and_norm_elem {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (a b : ℤ) :
    Algebra.trace ℤ (𝓞 (QK k)) ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc) = 2 * a + b ∧
    Algebra.norm ℤ ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc) = a ^ 2 + a * b + (c : ℤ) * b ^ 2 := by
  let B := intBasis hsq hc
  let x : 𝓞 (QK k) := (a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc
  have hB0 : B 0 = 1 := by simp [B, intBasis]
  have hB1 : B 1 = ωO hc := by simp [B, intBasis]
  have hmul0 : x * B 0 = a • B 0 + b • B 1 := by
    rw [hB0, hB1, zsmul_eq_mul, zsmul_eq_mul]; dsimp [x]; ring
  have hmul1 : x * B 1 = (-(c : ℤ) * b) • B 0 + (a + b) • B 1 := by
    rw [hB0, hB1, zsmul_eq_mul, zsmul_eq_mul]; dsimp [x]
    push_cast
    linear_combination (b : 𝓞 (QK k)) * ωO_sq hc
  have hmat : Algebra.leftMulMatrix B x = !![a, -(c : ℤ) * b; b, a + b] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j
    · change (B.repr (x * B 0)) i = _
      rw [hmul0, map_add, map_zsmul, map_zsmul, B.repr_self, B.repr_self]
      fin_cases i <;> simp
    · change (B.repr (x * B 1)) i = _
      rw [hmul1, map_add, map_zsmul, map_zsmul, B.repr_self, B.repr_self]
      fin_cases i <;> simp
  constructor
  · rw [Algebra.trace_eq_matrix_trace B]
    change (Algebra.leftMulMatrix B x).trace = 2 * a + b
    rw [hmat]
    simp [Matrix.trace, Fin.sum_univ_two]
    ring
  · rw [Algebra.norm_eq_matrix_det B]
    change (Algebra.leftMulMatrix B x).det = a ^ 2 + a * b + (c : ℤ) * b ^ 2
    rw [hmat]
    simp [Matrix.det_fin_two]
    ring

private lemma discr_QK {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) :
    NumberField.discr (QK k) = -(k : ℤ) := by
  let B := intBasis hsq hc
  rw [← NumberField.discr_eq_discr (K := QK k) B, Algebra.discr_def]
  have hB0 : B 0 = 1 := by simp [B, intBasis]
  have hB1 : B 1 = ωO hc := by simp [B, intBasis]
  have ht00 : Algebra.trace ℤ (𝓞 (QK k)) (B 0 * B 0) = 2 := by
    have h := (trace_and_norm_elem hsq hc 1 0).1
    simpa [hB0] using h
  have ht01 : Algebra.trace ℤ (𝓞 (QK k)) (B 0 * B 1) = 1 := by
    have h := (trace_and_norm_elem hsq hc 0 1).1
    simpa [hB0, hB1] using h
  have ht10 : Algebra.trace ℤ (𝓞 (QK k)) (B 1 * B 0) = 1 := by
    rw [mul_comm]; exact ht01
  have ht11 : Algebra.trace ℤ (𝓞 (QK k)) (B 1 * B 1) = 1 - 2 * (c : ℤ) := by
    have h := (trace_and_norm_elem hsq hc (-(c : ℤ)) 1).1
    simp only [Int.cast_neg, Int.cast_natCast] at h
    have hsq1 : B 1 * B 1 = -((c : ℕ) : 𝓞 (QK k)) + ((1 : ℤ) : 𝓞 (QK k)) * ωO hc := by
      rw [hB1, ← sq, ωO_sq hc]; push_cast; ring
    rw [hsq1, h]
    ring
  have hmat : Algebra.traceMatrix ℤ B = !![(2 : ℤ), 1; 1, 1 - 2 * (c : ℤ)] := by
    ext i j
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    fin_cases i <;> fin_cases j
    · exact ht00
    · exact ht01
    · exact ht10
    · exact ht11
  rw [hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  omega

private lemma finrank_QK {k : ℕ} [Fact (Irreducible (polyK k))] :
    Module.finrank ℚ (QK k) = 2 := by
  rw [(AdjoinRoot.powerBasis (polyK_ne_zero k)).finrank, AdjoinRoot.powerBasis_dim, polyK_natDegree]

private lemma nrComplexPlaces_QK {k : ℕ} [Fact (Irreducible (polyK k))] (hk : 0 < k) :
    NumberField.InfinitePlace.nrComplexPlaces (QK k) = 1 := by
  have hrank : NumberField.InfinitePlace.nrRealPlaces (QK k) +
      2 * NumberField.InfinitePlace.nrComplexPlaces (QK k) = 2 := by
    rw [NumberField.InfinitePlace.card_add_two_mul_card_eq_rank, finrank_QK]
  have hreal0 : NumberField.InfinitePlace.nrRealPlaces (QK k) = 0 := by
    have hempty : IsEmpty { w : NumberField.InfinitePlace (QK k) // w.IsReal } := by
      refine ⟨fun w => ?_⟩
      obtain ⟨φ, hφ_real, _⟩ := w.2
      let ψ : QK k →+* ℝ := hφ_real.embedding
      have h1 : (ψ (αK k)) ^ 2 = -(k : ℝ) := by
        rw [← map_pow, αK_sq k, map_neg, map_natCast]
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      nlinarith [sq_nonneg (ψ (αK k))]
    classical
    exact Fintype.card_eq_zero_iff.mpr hempty
  omega

private lemma exists_ideal_norm_le {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (B : ℕ)
    (hB : (k : ℝ) < ((B + 1 : ℕ) : ℝ) ^ 2 * (3.14 / 2) ^ 2)
    (C : ClassGroup (𝓞 (QK k))) :
    ∃ I : (Ideal (𝓞 (QK k)))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 (QK k))) ≤ B := by
  have hk : 0 < k := Nat.pos_of_ne_zero hsq.ne_zero
  obtain ⟨I, hIC, hInorm⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨I, hIC, ?_⟩
  rw [nrComplexPlaces_QK hk, finrank_QK, discr_QK hsq hc] at hInorm
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi0 : (0 : ℝ) < Real.pi := by linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hInorm' : (Ideal.absNorm (I : Ideal (𝓞 (QK k))) : ℝ) ≤ (2 / Real.pi) * √(k : ℝ) := by
    rw [pow_one, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hk0] at hInorm
    have hsimp : (4 / Real.pi) * (↑(Nat.factorial 2) / ((2 : ℕ) : ℝ) ^ 2 * √(k : ℝ)) =
        (2 / Real.pi) * √(k : ℝ) := by
      norm_num [Nat.factorial]
      ring
    linarith [hInorm, hsimp]
  have hsqrt : √(k : ℝ) < ((B + 1 : ℕ) : ℝ) * (3.14 / 2) := by
    have hrhs : 0 < ((B + 1 : ℕ) : ℝ) * (3.14 / 2) := by positivity
    rw [Real.sqrt_lt' hrhs]
    nlinarith
  have hlt : (2 / Real.pi) * √(k : ℝ) < ((B + 1 : ℕ) : ℝ) := by
    have h1 : 2 / Real.pi < 2 / (3.14 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
    have h2 : (2 / Real.pi) * √(k : ℝ) < (2 / (3.14 : ℝ)) * (((B + 1 : ℕ) : ℝ) * (3.14 / 2)) := by
      have hsqpos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
      nlinarith
    have h3 : (2 / (3.14 : ℝ)) * (((B + 1 : ℕ) : ℝ) * (3.14 / 2)) = ((B + 1 : ℕ) : ℝ) := by ring
    linarith
  have hnat_lt : (Ideal.absNorm (I : Ideal (𝓞 (QK k))) : ℝ) < ((B + 1 : ℕ) : ℝ) :=
    lt_of_le_of_lt hInorm' hlt
  have hnat : Ideal.absNorm (I : Ideal (𝓞 (QK k))) < B + 1 := by exact_mod_cast hnat_lt
  omega

private lemma classGroup_mem_of_prime_norm_le {k : ℕ} [Fact (Irreducible (polyK k))]
    (S : Subgroup (ClassGroup (𝓞 (QK k)))) (B : ℕ)
    (hP : ∀ (P : Ideal (𝓞 (QK k))), P.IsPrime → (hPne : P ≠ 0) → Ideal.absNorm P ≤ B →
      ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ ∈ S)
    (I : (Ideal (𝓞 (QK k)))⁰) (hI : Ideal.absNorm (I : Ideal (𝓞 (QK k))) ≤ B) :
    ClassGroup.mk0 I ∈ S := by
  suffices h : ∀ n : ℕ, n ≤ B → ∀ J : (Ideal (𝓞 (QK k)))⁰,
      Ideal.absNorm (J : Ideal (𝓞 (QK k))) = n → ClassGroup.mk0 J ∈ S by
    exact h (Ideal.absNorm (I : Ideal (𝓞 (QK k)))) hI I rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnB J hJn
    by_cases htop : (J : Ideal (𝓞 (QK k))) = ⊤
    · have hJ1 : J = 1 := Subtype.ext (htop.trans Ideal.one_eq_top.symm)
      rw [hJ1, map_one]
      exact S.one_mem
    · obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal (J : Ideal (𝓞 (QK k))) htop
      have hPprime : P.IsPrime := hPmax.isPrime
      have hPdvd : P ∣ (J : Ideal (𝓞 (QK k))) := Ideal.dvd_iff_le.mpr hJP
      obtain ⟨L, hJL⟩ := hPdvd
      have hJne : (J : Ideal (𝓞 (QK k))) ≠ 0 := nonZeroDivisors.ne_zero J.2
      have hPne : P ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hJL; exact hJne hJL
      have hLne : L ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hJL; exact hJne hJL
      have hnorm : n = Ideal.absNorm P * Ideal.absNorm L := by
        rw [← hJn, hJL, map_mul]
      have hPgt1 : 1 < Ideal.absNorm P := by
        have hPpos : 0 < Ideal.absNorm P :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPne)
        have hPne1 : Ideal.absNorm P ≠ 1 := fun h1 =>
          hPmax.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        omega
      have hLpos : 0 < Ideal.absNorm L :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hLne)
      have hPle : Ideal.absNorm P ≤ B := by nlinarith
      have hLlt : Ideal.absNorm L < n := by nlinarith
      let P0 : (Ideal (𝓞 (QK k)))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩
      let L0 : (Ideal (𝓞 (QK k)))⁰ := ⟨L, mem_nonZeroDivisors_of_ne_zero hLne⟩
      have hJeq : J = P0 * L0 := Subtype.ext hJL
      rw [hJeq, map_mul]
      exact S.mul_mem (hP P hPprime hPne hPle) (ih (Ideal.absNorm L) hLlt (by omega) L0 rfl)

private lemma exists_prime_dvd_in_primeIdeal {k : ℕ} [Fact (Irreducible (polyK k))]
    (P : Ideal (𝓞 (QK k))) (hP : P.IsPrime) (hPne : P ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p ≤ Ideal.absNorm P ∧ (p : 𝓞 (QK k)) ∈ P := by
  have hmem : ((Ideal.absNorm P : ℕ) : 𝓞 (QK k)) ∈ P := Ideal.absNorm_mem P
  have hpos : 0 < Ideal.absNorm P :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPne)
  have hne1 : Ideal.absNorm P ≠ 1 := fun h1 => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  suffices h : ∀ m : ℕ, 1 < m → (m : 𝓞 (QK k)) ∈ P → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p : 𝓞 (QK k)) ∈ P by
    obtain ⟨p, hp, hdvd, hpmem⟩ := h (Ideal.absNorm P) (by omega) hmem
    exact ⟨p, hp, Nat.le_of_dvd hpos hdvd, hpmem⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hmP
    by_cases hp : m.Prime
    · exact ⟨m, hp, dvd_rfl, hmP⟩
    · obtain ⟨a, ha_prime, ha_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      obtain ⟨b, rfl⟩ := ha_dvd
      have ha1 : 1 < a := ha_prime.one_lt
      have hb1 : 1 < b := by
        by_contra hle
        have hb : b = 0 ∨ b = 1 := by omega
        rcases hb with rfl | rfl
        · omega
        · simp at hp; exact hp ha_prime
      have hmul : (a : 𝓞 (QK k)) * (b : 𝓞 (QK k)) ∈ P := by
        simpa [Nat.cast_mul] using hmP
      rcases hP.mem_or_mem hmul with haP | hbP
      · exact ⟨a, ha_prime, dvd_mul_right a b, haP⟩
      · have hblt : b < a * b := by nlinarith
        obtain ⟨p, hpp, hpdvd, hpP⟩ := ih b hblt hb1 hbP
        exact ⟨p, hpp, dvd_mul_of_dvd_right hpdvd a, hpP⟩

private lemma int_dvd_of_mem_prime {k : ℕ} [Fact (Irreducible (polyK k))]
    (P : Ideal (𝓞 (QK k))) (hP : P.IsPrime) {p : ℕ} (hp : p.Prime)
    (hpP : (p : 𝓞 (QK k)) ∈ P) {z : ℤ} (hzP : (z : 𝓞 (QK k)) ∈ P) : (p : ℤ) ∣ z := by
  by_contra hnd
  have hcop : Nat.Coprime p z.natAbs := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    exact hnd (Int.natCast_dvd.mpr hd)
  have hbez : ∃ u v : ℤ, (p : ℤ) * u + z * v = 1 := by
    have h1 : (Nat.gcd p z.natAbs : ℤ) = 1 := by exact_mod_cast hcop
    refine ⟨Nat.gcdA p z.natAbs, if 0 ≤ z then Nat.gcdB p z.natAbs else -Nat.gcdB p z.natAbs, ?_⟩
    have hgcd := Nat.gcd_eq_gcd_ab p z.natAbs
    rw [h1] at hgcd
    by_cases hz0 : 0 ≤ z
    · simp only [hz0, ↓reduceIte]
      have hzabs : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz0
      rw [hzabs] at hgcd
      linarith
    · simp only [hz0, ↓reduceIte]
      have hzabs : (z.natAbs : ℤ) = -z := by omega
      rw [hzabs] at hgcd
      linarith
  obtain ⟨u, v, huv⟩ := hbez
  have h1P : (1 : 𝓞 (QK k)) ∈ P := by
    have hcast : ((1 : ℤ) : 𝓞 (QK k)) = (p : 𝓞 (QK k)) * (u : 𝓞 (QK k)) + (z : 𝓞 (QK k)) * (v : 𝓞 (QK k)) := by
      have : ((p : ℤ) * u + z * v : ℤ) = 1 := huv
      simp [← this]
    rw [show (1 : 𝓞 (QK k)) = ((1 : ℤ) : 𝓞 (QK k)) by simp, hcast]
    exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hzP)
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)

private lemma inert_prime_eq_span {k c p : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (hp : p.Prime)
    (hinert : ∀ u v : ZMod p, u ^ 2 + u * v + (c : ZMod p) * v ^ 2 = 0 → u = 0 ∧ v = 0)
    (P : Ideal (𝓞 (QK k))) (hP : P.IsPrime) (hpP : (p : 𝓞 (QK k)) ∈ P) :
    P = Ideal.span {(p : 𝓞 (QK k))} := by
  apply le_antisymm
  · intro x hxP
    obtain ⟨a, b, rfl⟩ := ringOfIntegers_basis_rep hsq hc x
    let conj : 𝓞 (QK k) := (a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * (1 - ωO hc)
    have hnorm_eq : ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc) * conj =
        ((a ^ 2 + a * b + (c : ℤ) * b ^ 2 : ℤ) : 𝓞 (QK k)) := by
      dsimp [conj]
      push_cast
      linear_combination -(b : 𝓞 (QK k)) ^ 2 * ωO_sq hc
    have hnormP : ((a ^ 2 + a * b + (c : ℤ) * b ^ 2 : ℤ) : 𝓞 (QK k)) ∈ P := by
      rw [← hnorm_eq]
      exact P.mul_mem_right conj hxP
    have hdvd : (p : ℤ) ∣ a ^ 2 + a * b + (c : ℤ) * b ^ 2 :=
      int_dvd_of_mem_prime P hP hp hpP hnormP
    have hmod : ((a : ZMod p)) ^ 2 + (a : ZMod p) * (b : ZMod p) +
        (c : ZMod p) * (b : ZMod p) ^ 2 = 0 := by
      have hz : ((a ^ 2 + a * b + (c : ℤ) * b ^ 2 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      simpa using hz
    obtain ⟨ha0, hb0⟩ := hinert (a : ZMod p) (b : ZMod p) hmod
    have ha_dvd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    have hb_dvd : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    obtain ⟨a', rfl⟩ := ha_dvd
    obtain ⟨b', rfl⟩ := hb_dvd
    rw [Ideal.mem_span_singleton]
    refine ⟨(a' : 𝓞 (QK k)) + (b' : 𝓞 (QK k)) * ωO hc, ?_⟩
    push_cast
    ring
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hpP

private lemma classGroup_mk0_ne_one_of_norm {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4 * c) (I : (Ideal (𝓞 (QK k)))⁰)
    (hno : ∀ a b : ℤ, (a ^ 2 + a * b + (c : ℤ) * b ^ 2).natAbs ≠ Ideal.absNorm (I : Ideal (𝓞 (QK k)))) :
    ClassGroup.mk0 I ≠ 1 := by
  intro h1
  rw [ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨x, hx⟩ := h1
  obtain ⟨a, b, rfl⟩ := ringOfIntegers_basis_rep hsq hc x
  have hx' : (I : Ideal (𝓞 (QK k))) = Ideal.span {(a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * ωO hc} :=
    hx
  have hnorm : Ideal.absNorm (I : Ideal (𝓞 (QK k))) =
      (a ^ 2 + a * b + (c : ℤ) * b ^ 2).natAbs := by
    rw [hx', Ideal.absNorm_span_singleton, (trace_and_norm_elem hsq hc a b).2]
  exact hno a b hnorm.symm

end QuadField

section Products

variable {A : Type} [CommRing A]

private def atRoot (p : ℕ) (w : A) : Ideal A := Ideal.span {(p : A), w}

private lemma prime_mem (p : ℕ) (w : A) : (p : A) ∈ atRoot p w :=
  Ideal.subset_span (by simp)

private lemma root_mem (p : ℕ) (w : A) : w ∈ atRoot p w :=
  Ideal.subset_span (by simp)

/-- Ramification follows directly from the quadratic equation when v_q(N) = 1. -/
private lemma ramification {q z t : ℕ} (w : A)
    (hw : w ^ 2 = (q : A) * t * w - (q : A) * z)
    (hu : ∃ a b : ℤ, a * (z : ℤ) + b * q = 1) :
    (atRoot q w)^2 = Ideal.span {(q : A)} := by
  let J := atRoot q w
  have hq := prime_mem q w
  have h1 := root_mem q w
  rw [pow_two]
  apply le_antisymm
  · unfold atRoot
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨u, hu, v, hv, rfl⟩
    change u * v ∈ Ideal.span {(q : A)}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rw [Ideal.mem_span_singleton]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact ⟨(t : A)*v - z, by linear_combination hw⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨a,b,hab⟩ := hu
    have h2 : (q : A) * z ∈ J * J := by
      rw [show (q : A) * z = (t : A)*(q*w)-w*w by linear_combination hw]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hq h1)) (Ideal.mul_mem_mul h1 h1)
    have hab' : (a : A) * z + (b : A) * q = 1 := by simpa using congrArg (Int.castRingHom A) hab
    convert Ideal.add_mem _ (Ideal.mul_mem_left _ (a : A) h2)
      (Ideal.mul_mem_left _ (b : A) (Ideal.mul_mem_mul hq hq)) using 1
    linear_combination -(q : A) * hab'

private lemma split_pair {p d t : ℕ} (w : A)
    (hw : w ^ 2 = (d : A) * w - (p : A) * t)
    (hu : ∃ a b : ℤ, a * (d : ℤ) + b * p = 1) :
    atRoot p w * atRoot p (w - d) = Ideal.span {(p : A)} := by
  apply le_antisymm
  · unfold atRoot
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨u, hu, v, hv, rfl⟩
    change u * v ∈ Ideal.span {(p : A)}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rw [Ideal.mem_span_singleton]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact ⟨-(t : A), by linear_combination hw⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨a,b,hab⟩ := hu
    have hh : (p : A) * d ∈ atRoot p w * atRoot p (w - d) := by
      rw [show (p : A) * d = w*p-p*(w-d) by ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_mul (root_mem p w) (prime_mem p _))
        (Ideal.mul_mem_mul (prime_mem p w) (root_mem p _))
    have hab' : (a : A) * d + (b : A) * p = 1 := by simpa using congrArg (Int.castRingHom A) hab
    convert Ideal.add_mem _ (Ideal.mul_mem_left _ (a : A) hh)
      (Ideal.mul_mem_left _ (b : A) (Ideal.mul_mem_mul (prime_mem p w) (prime_mem p (w - d)))) using 1
    linear_combination -(p : A) * hab'

/-- The factorisation of (w) covers both a split prime squared (s=p)
and three distinct factors. -/
private lemma triple {r s p d : ℕ} (w : A)
    (hw : w ^ 2 = (d : A) * w - (r : A) * s * p)
    (hu : ∃ a b e : ℤ, a*r*p + b*s*p + e*r*d = 1) :
    atRoot r w * atRoot s w * atRoot p w = Ideal.span {w} := by
  apply le_antisymm
  · unfold atRoot
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨_, ⟨u,hu,v,hv,rfl⟩, t,ht,rfl⟩
    change u * v * t ∈ Ideal.span {w}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ht
    rw [Ideal.mem_span_singleton]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases ht with rfl | rfl
    · exact ⟨(d : A)-w, by linear_combination hw⟩
    all_goals first | exact dvd_mul_left _ _ | exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _ |
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨a,b,e,hab⟩ := hu
    let T := atRoot r w * atRoot s w * atRoot p w
    have hm : ∀ u ∈ atRoot r w, ∀ v ∈ atRoot s w, ∀ y ∈ atRoot p w, u*v*y ∈ T :=
      fun _ hu _ hv _ hy => Ideal.mul_mem_mul (Ideal.mul_mem_mul hu hv) hy
    have hh : (r : A)*(d*w) ∈ T := by
      rw [show (r : A)*(d*w) = r*w*w+r*(r*s*p) by linear_combination -(r : A) * hw]
      exact Ideal.add_mem _ (hm _ (prime_mem r w) _ (root_mem s w) _ (root_mem p w))
        (Ideal.mul_mem_left _ _ (hm _ (prime_mem r w) _ (prime_mem s w) _ (prime_mem p w)))
    have hab' : (a : A)*r*p + (b : A)*s*p + (e : A)*r*d = 1 := by simpa using congrArg (Int.castRingHom A) hab
    convert Ideal.add_mem T (Ideal.add_mem T
      (Ideal.mul_mem_left T (a : A) (hm _ (prime_mem r w) _ (root_mem s w) _ (prime_mem p w)))
      (Ideal.mul_mem_left T (b : A) (hm _ (root_mem r w) _ (prime_mem s w) _ (prime_mem p w))))
      (Ideal.mul_mem_left T (e : A) hh) using 1
    linear_combination -w*hab'

end Products

private lemma four_group {G : Type} [CommGroup G] [Fintype G]
    (x y : G) (hx : x*x = 1) (hy : y*y = 1 ∨ y*y = x)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x*y ≠ 1)
    (hall : ∀ S : Subgroup G, x ∈ S → y ∈ S → ∀ g : G, g ∈ S) :
    Fintype.card G = 4 := by
  let U := fun z : G => z = 1 ∨ z = x ∨ z = y ∨ z = x*y
  have hm : ∀ z, U z → U (x*z) := by
    rintro z (rfl|rfl|rfl|rfl)
    · exact Or.inr (Or.inl (mul_one x))
    · exact Or.inl hx
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, hx, one_mul])))
  have hn : ∀ z, U z → U (y*z) := by
    rintro z (rfl|rfl|rfl|rfl)
    · exact Or.inr (Or.inr (Or.inl (mul_one y)))
    · exact Or.inr (Or.inr (Or.inr (mul_comm y _)))
    · exact hy.imp_right Or.inl
    · rw [mul_left_comm]
      exact hm _ (hy.imp_right Or.inl)
  let S : Subgroup G := {
    carrier := {z | U z}
    one_mem' := Or.inl rfl
    mul_mem' := by
      intro a b ha hb
      change U (a*b)
      change U a at ha
      rcases ha with rfl|rfl|rfl|rfl
      · rwa [one_mul]
      · exact hm b hb
      · exact hn b hb
      · rw [mul_assoc]
        exact hm _ (hn _ hb)
    inv_mem' := by
      have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
      have hyi : U y⁻¹ := by
        rcases hy with h|h
        · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_right h)))
        · exact Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_right (by rw [mul_left_comm,h,hx]))))
      intro z hz
      change U z at hz
      change U z⁻¹
      rcases hz with rfl|rfl|rfl|rfl
      · exact Or.inl inv_one
      · exact Or.inr (Or.inl hxi)
      · exact hyi
      · rw [mul_inv,hxi]
        exact hm _ hyi }
  classical
  have hh : ∀ z : G, U z := hall S (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
  have he : (Finset.univ : Finset G) = {1,x,y,x*y} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hh z
  have hne : x ≠ y := by rintro rfl; exact hxy hx
  have hn1 : (1:G) ∉ ({x,y,x*y} : Finset G) := by simp [hx1.symm, hy1.symm, hxy.symm]
  have hnx : x ∉ ({y,x*y} : Finset G) := by simp [hne, hy1]
  have hny : y ≠ x*y := by simp [hx1]
  rw [Fintype.card, he, Finset.card_insert_of_notMem hn1,
    Finset.card_insert_of_notMem hnx, Finset.card_pair hny]

section Classes

variable {k c : ℕ} [Fact (Irreducible (polyK k))]

private noncomputable def Jp (w : 𝓞 (QK k)) (p : ℕ) (hp : p.Prime) :
    (Ideal (𝓞 (QK k)))⁰ := by
  refine ⟨atRoot p w, mem_nonZeroDivisors_of_ne_zero ?_⟩
  intro h
  have hm := prime_mem p w
  rw [h] at hm
  have h0 := Ideal.mem_bot.mp hm
  have h0' : (p : QK k) = 0 := by
    simpa using congrArg (algebraMap (𝓞 (QK k)) (QK k)) h0
  exact hp.ne_zero (by exact_mod_cast h0')

private lemma norm_cast (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 (QK k))}) = p^2 := by
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, finrank_QK]

private lemma norm_ram {p : ℕ} {R : Ideal (𝓞 (QK k))}
    (hR : R ^ 2 = Ideal.span {(p : 𝓞 (QK k))}) : Ideal.absNorm R = p := by
  have hn := congrArg Ideal.absNorm hR
  rw [map_pow, norm_cast] at hn
  nlinarith

private lemma prime_pair {p : ℕ} (hp : p.Prime)
    (R T : (Ideal (𝓞 (QK k)))⁰)
    (hn : Ideal.absNorm (R : Ideal (𝓞 (QK k))) = p)
    (hRT : (R : Ideal (𝓞 (QK k))) * T.val = Ideal.span {(p : 𝓞 (QK k))})
    (S : Subgroup (ClassGroup (𝓞 (QK k)))) (hR : ClassGroup.mk0 R ∈ S)
    (P : Ideal (𝓞 (QK k))) (hP : P.IsPrime) (hPne : P ≠ 0) (hpP : (p : 𝓞 (QK k)) ∈ P) :
    ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ ∈ S := by
  have ht : Ideal.absNorm T.val = p := by
    have hh := congrArg Ideal.absNorm hRT
    rw [map_mul, hn, norm_cast, pow_two] at hh
    exact mul_left_cancel₀ hp.ne_zero hh
  have hprod : R.val * T.val ≤ P := by rw [hRT, Ideal.span_singleton_le_iff_mem]; exact hpP
  have hmem : ∀ I : (Ideal (𝓞 (QK k)))⁰, I.val ≤ P → Ideal.absNorm I.val = p →
      ClassGroup.mk0 I ∈ S → ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ ∈ S := by
    intro I hle hnorm hm
    have hpr : I.val.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
      rw [hnorm]
      exact (Nat.prime_iff.mp hp).irreducible)
    have hne : I.val ≠ 0 := by intro h; rw [h,map_zero] at hnorm; exact hp.ne_zero hnorm.symm
    have he := (hpr.isMaximal hne).eq_of_le hP.ne_top hle
    have hP0 : (⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ : (Ideal (𝓞 (QK k)))⁰) = I := Subtype.ext he.symm
    rw [hP0]
    exact hm
  rcases hP.mul_le.mp hprod with hl|hl
  · exact hmem R hl hn hR
  · apply hmem T hl ht
    have ht1 : ClassGroup.mk0 R * ClassGroup.mk0 T = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]
      exact ⟨p,hRT⟩
    rw [eq_inv_of_mul_eq_one_right ht1]
    exact S.inv_mem hR

private lemma nonprincipal (hsq : Squarefree k) (hc : k + 1 = 4*c) (hcmin : 85 ≤ c)
    (I : (Ideal (𝓞 (QK k)))⁰)
    (hn : Ideal.absNorm I.val ≤ 33)
    (hs : ∀ a : ℤ, -6 ≤ a → a ≤ 6 → a.natAbs^2 ≠ Ideal.absNorm I.val) :
    ClassGroup.mk0 I ≠ 1 := by
  apply classGroup_mk0_ne_one_of_norm hsq hc I
  intro a b hab
  have hh : 85 * b^2 ≤ (c:ℤ) * b^2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
  have heq : a ^ 2 + a * b + (c:ℤ) * b ^ 2 ≤ 33 := by omega
  have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  subst b
  simp at heq hab
  exact hs a (by nlinarith) (by nlinarith) hab

private lemma root_proper (hsq : Squarefree k) (hc : k + 1 = 4*c)
    {p : ℕ} (hp : p.Prime) (a : ℤ) (hv : (p : ℤ) ∣ a^2 + a + c) :
    atRoot p ((a : 𝓞 (QK k)) + ωO hc) ≠ ⊤ := by
  intro h
  have h1 : (1 : 𝓞 (QK k)) ∈ atRoot p ((a : 𝓞 (QK k)) + ωO hc) := by rw [h]; trivial
  obtain ⟨x,y,hxy⟩ := Ideal.mem_span_pair.mp h1
  obtain ⟨A,B,rfl⟩ := ringOfIntegers_basis_rep hsq hc x
  obtain ⟨C,D,rfl⟩ := ringOfIntegers_basis_rep hsq hc y
  have hc' := basis_unique (Nat.pos_of_ne_zero hsq.ne_zero) hc
    (a₁ := A*p+C*a-D*c) (b₁ := B*p+C+D*a+D) (a₂ := 1) (b₂ := 0) (by
      push_cast
      linear_combination hxy - (D : 𝓞 (QK k))*ωO_sq hc)
  obtain ⟨u,hu⟩ := hv
  have hv1 : (p:ℤ) ∣ 1 := by
    refine ⟨A-a*B-D*u,?_⟩
    linear_combination -hc'.1 + a*hc'.2 - D*hu
  have hp2 := hp.two_le
  have hp1 : p ∣ 1 := by exact_mod_cast hv1
  exact (by omega : p ≠ 1) (Nat.eq_one_of_dvd_one hp1)

private lemma norm_split {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 1) (hy : y ≠ 1)
    (hxy : x*y = p^2) : x = p := by
  obtain ⟨j,hj,hxj⟩ := (Nat.dvd_prime_pow hp).mp (show x ∣ p^2 from ⟨y,hxy.symm⟩)
  interval_cases j
  · simp [hx] at hxj
  · simpa using hxj
  · apply False.elim
    apply hy
    rw [hxj] at hxy
    exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) (hxy.trans (mul_one _).symm)

private def Covers (S : Subgroup (ClassGroup (𝓞 (QK k)))) (q : ℕ) : Prop :=
  ∀ (P : Ideal (𝓞 (QK k))), P.IsPrime → (hne : P ≠ 0) → (q : 𝓞 (QK k)) ∈ P →
    ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hne⟩ ∈ S

private noncomputable def posJ (hc : k + 1 = 4*c) (a p : ℕ) (hp : p.Prime) :=
  Jp ((a : 𝓞 (QK k)) + ωO hc) p hp

private noncomputable def negJ (hc : k + 1 = 4*c) (a p : ℕ) (hp : p.Prime) :=
  Jp (((a : 𝓞 (QK k)) + ωO hc) - ((2*a+1:ℕ) : 𝓞 (QK k))) p hp

private lemma pos_eq (hc : k + 1 = 4*c) {a b p : ℕ} (hp : p.Prime)
    (he : (p : ℤ) ∣ (a:ℤ) - b) : posJ hc a p hp = posJ hc b p hp := by
  obtain ⟨n,hn⟩ := he
  have hh : (a : 𝓞 (QK k)) - b = p*(n : 𝓞 (QK k)) := by exact_mod_cast hn
  apply Subtype.ext
  change atRoot p ((a : 𝓞 (QK k)) + ωO hc) = atRoot p ((b : 𝓞 (QK k)) + ωO hc)
  have hh' : (a : 𝓞 (QK k)) + ωO hc = (b : 𝓞 (QK k)) + ωO hc + (n : 𝓞 (QK k))*p :=
    by linear_combination hh
  rw [hh']
  unfold atRoot
  rw [Ideal.span_pair_add_mul_left]

private lemma neg_eq (hc : k + 1 = 4*c) {a b p : ℕ} (hp : p.Prime)
    (he : (p : ℤ) ∣ (a:ℤ) + b + 1) : posJ hc a p hp = negJ hc b p hp := by
  obtain ⟨n,hn⟩ := he
  have hh : (a : 𝓞 (QK k)) + b + 1 = p*(n : 𝓞 (QK k)) := by exact_mod_cast hn
  apply Subtype.ext
  change atRoot p ((a : 𝓞 (QK k)) + ωO hc) =
    atRoot p (((b : 𝓞 (QK k)) + ωO hc)-((2*b+1:ℕ) : 𝓞 (QK k)))
  have hh' : (a : 𝓞 (QK k)) + ωO hc =
      ((b : 𝓞 (QK k)) + ωO hc)-((2*b+1:ℕ) : 𝓞 (QK k)) + (n : 𝓞 (QK k))*p :=
    by push_cast; linear_combination hh
  rw [hh']
  unfold atRoot
  rw [Ideal.span_pair_add_mul_left]

private lemma ram_state (hc : k + 1 = 4*c) {a p z t : ℕ} (hp : p.Prime)
    (ht : 2*a + 1 = p*t) (hz : a^2 + a + c = p*z)
    (hu : ∃ u v : ℤ, u*(z:ℤ)+v*p = 1) :
    let R := posJ hc a p hp
    Ideal.absNorm R.val = p ∧ ClassGroup.mk0 R * ClassGroup.mk0 R = 1 ∧
    ∀ S : Subgroup (ClassGroup (𝓞 (QK k))), ClassGroup.mk0 R ∈ S → Covers S p := by
  intro R
  have hr : R.val^2 = Ideal.span {(p : 𝓞 (QK k))} := by
    refine ramification (q:=p) (z:=z) (t:=t) ((a : 𝓞 (QK k)) + ωO hc) ?_ hu
    have hz' : (a : 𝓞 (QK k))^2 + a + c = p*(z : 𝓞 (QK k)) := by exact_mod_cast hz
    have ht' : 2*(a : 𝓞 (QK k)) + 1 = p*(t : 𝓞 (QK k)) := by exact_mod_cast ht
    linear_combination ωO_sq hc - hz' + ((a : 𝓞 (QK k)) + ωO hc)*ht'
  have hn := norm_ram hr
  rw [pow_two] at hr
  refine ⟨hn, ?_, prime_pair hp R R hn hr⟩
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  exact ⟨p, hr⟩

private lemma split_state (hsq : Squarefree k) (hc : k + 1 = 4*c) {a p z : ℕ} (hp : p.Prime)
    (hz : a^2 + a + c = p*z) (hu : ∃ u v : ℤ, u*(↑(2*a+1):ℤ)+v*p = 1) :
    let P := posJ hc a p hp
    let P' := negJ hc a p hp
    Ideal.absNorm P.val = p ∧ ClassGroup.mk0 P' = (ClassGroup.mk0 P)⁻¹ ∧
    ∀ S : Subgroup (ClassGroup (𝓞 (QK k))), ClassGroup.mk0 P ∈ S → Covers S p := by
  intro P P'
  have hpp : P.val * P'.val = Ideal.span {(p : 𝓞 (QK k))} := by
    refine split_pair (p:=p) (d:=2*a+1) (t:=z) ((a : 𝓞 (QK k))+ωO hc) ?_ hu
    have hz' : (a : 𝓞 (QK k))^2 + a + c = p*(z : 𝓞 (QK k)) := by exact_mod_cast hz
    push_cast
    linear_combination ωO_sq hc - hz'
  have hn : Ideal.absNorm P.val = p := by
    have hz' : (a:ℤ)^2 + a + c = p*(z:ℤ) := by exact_mod_cast hz
    refine norm_split (y:=Ideal.absNorm P'.val) hp ?_ ?_ ?_
    · intro he
      apply root_proper hsq hc hp (a:ℤ) ⟨z,hz'⟩
      rw [Int.cast_natCast]
      exact Ideal.absNorm_eq_one_iff.mp he
    · intro he
      apply root_proper hsq hc hp (-(a:ℤ)-1) ⟨z,by linear_combination hz'⟩
      rw [show ((-(a:ℤ)-1:ℤ) : 𝓞 (QK k)) + ωO hc =
             ((a : 𝓞 (QK k)) + ωO hc) - ((2*a+1:ℕ) : 𝓞 (QK k)) by push_cast; ring]
      exact Ideal.absNorm_eq_one_iff.mp he
    · rw [← map_mul, hpp, norm_cast]
  refine ⟨hn, ?_, prime_pair hp P P' hn hpp⟩
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul,ClassGroup.mk0_eq_one_iff]
  exact ⟨p,hpp⟩

private lemma triple_state (hc : k + 1 = 4*c) {a r s p : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hp : p.Prime) (hz : a^2 + a + c = r*s*p)
    (hu : ∃ x y e : ℤ, x*r*p + y*s*p + e*r*(↑(2*a+1):ℤ) = 1) :
    ClassGroup.mk0 (posJ hc a r hr) * ClassGroup.mk0 (posJ hc a s hs) *
      ClassGroup.mk0 (posJ hc a p hp) = 1 := by
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  refine ⟨(a : 𝓞 (QK k))+ωO hc, triple (r:=r) (s:=s) (p:=p) (d:=2*a+1) _ ?_ hu⟩
  have hz' : (a : 𝓞 (QK k))^2 + a + c = r*s*(p : 𝓞 (QK k)) := by exact_mod_cast hz
  push_cast
  linear_combination ωO_sq hc - hz'

private lemma all_classes (hsq : Squarefree k) (hc : k + 1 = 4*c) (B : ℕ)
    (hlt : (k : ℝ) < ((B + 1 : ℕ) : ℝ) ^ 2 * (3.14 / 2) ^ 2)
    (S : Subgroup (ClassGroup (𝓞 (QK k))))
    (inert : ∀ q : ℕ, q.Prime → q ≤ B → ¬ Covers S q →
      ∀ u v : ZMod q, u^2 + u*v + (c : ZMod q)*v^2 = 0 → u = 0 ∧ v = 0) :
    ∀ C, C ∈ S := by
  intro C
  obtain ⟨I, rfl, hI⟩ := exists_ideal_norm_le hsq hc B hlt C
  refine classGroup_mem_of_prime_norm_le S B ?_ I hI
  intro L hL hLne hLle
  obtain ⟨q,hq,hqle,hqL⟩ := exists_prime_dvd_in_primeIdeal L hL hLne
  by_cases h : Covers S q
  · exact h L hL hLne hqL
  have hEq := inert_prime_eq_span hsq hc hq (inert q hq (hqle.trans hLle) h) L hL hqL
  have hprincipal : ClassGroup.mk0 (⟨L, mem_nonZeroDivisors_of_ne_zero hLne⟩ : (Ideal (𝓞 (QK k)))⁰) = 1 :=
    by rw [ClassGroup.mk0_eq_one_iff]; exact ⟨q, hEq⟩
  rw [hprincipal]
  exact S.one_mem
end Classes

private lemma no_root {p c : ℕ} (hp : p.Prime)
    (h : ∀ a : ZMod p, a^2 + a + (c : ZMod p) ≠ 0) :
    ∀ u v : ZMod p, u^2 + u*v + (c : ZMod p)*v^2 = 0 → u = 0 ∧ v = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro u v huv
  by_cases hv : v = 0
  · subst v
    simpa using huv
  · exfalso
    apply h (u/v)
    field_simp
    linear_combination huv

private lemma size_six {G : Type} [CommGroup G] [Fintype G]
    (x y z : G) (hx : x*x = 1) (hx1 : x ≠ 1) (hz1 : z ≠ 1)
    (hxyz : x*y*z = 1)
    (hyyz : y*y*z⁻¹ = 1 ∨ y⁻¹*y⁻¹*z = 1)
    (hall : ∀ S : Subgroup G, x ∈ S → y ∈ S → z ∈ S → ∀ g : G, g ∈ S) :
    Fintype.card G = 6 := by
  have hz : z = y*y := by
    rcases hyyz with h|h
    · exact (mul_inv_eq_one.mp h).symm
    · rw [← mul_inv] at h
      exact (inv_mul_eq_one.mp h).symm
  have hy : y^3 = x := by
    rw [hz, mul_assoc] at hxyz
    apply mul_left_cancel (a := x)
    rw [hx, show y^3 = y*(y*y) by rw [pow_succ,pow_two,mul_assoc]]
    exact hxyz
  have h6 : y^6 = 1 := by rw [show (6:ℕ) = 3+3 by decide,pow_add,hy,hx]
  have htop : Subgroup.zpowers y = ⊤ := by
    apply (Subgroup.zpowers y).eq_top_iff'.mpr
    have hm := Subgroup.mem_zpowers y
    apply hall _ _ hm
    · rw [hz]; exact Subgroup.mul_mem _ hm hm
    · rw [← hy]; exact Subgroup.pow_mem _ hm _
  rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top, ← htop, Nat.card_zpowers]
  have hdiv := orderOf_dvd_of_pow_eq_one h6
  have hclass : orderOf y ∣ 2 ∨ orderOf y ∣ 3 ∨ orderOf y = 6 := by
    revert hdiv
    generalize orderOf y = m
    intro hm
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hm
    interval_cases m <;> first | decide | norm_num at hm
  rcases hclass with h|h|h
  · have hh := orderOf_dvd_iff_pow_eq_one.mp h
    rw [pow_two, ← hz] at hh
    exact (hz1 hh).elim
  · have hh := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hy] at hh
    exact (hx1 hh).elim
  · exact h

private lemma size_eight {G : Type} [CommGroup G] [Fintype G]
    (x y z : G) (hx : x*x = 1) (hx1 : x ≠ 1) (hxzz : x*z*z = 1)
    (hyyz : y*y*z = 1 ∨ y*y*z⁻¹ = 1)
    (hall : ∀ S : Subgroup G, x ∈ S → y ∈ S → z ∈ S → ∀ g : G, g ∈ S) :
    Fintype.card G = 8 := by
  have hz : z*z = x := by
    rw [mul_assoc] at hxzz
    exact mul_left_cancel (hxzz.trans hx.symm)
  have he : z = (y*y)⁻¹ ∨ z = y*y := by
    rcases hyyz with h|h
    · exact Or.inl (eq_inv_of_mul_eq_one_right h)
    · exact Or.inr (mul_inv_eq_one.mp h).symm
  have hy : y^4 = x := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add,pow_two]
    rcases he with h|h
    · rw [h, ← mul_inv] at hz
      have hh := congrArg Inv.inv hz
      rwa [inv_inv,inv_eq_of_mul_eq_one_right hx] at hh
    · rwa [← h]
  have h8 : y^8 = 1 := by rw [show (8:ℕ) = 4+4 by decide,pow_add,hy,hx]
  have htop : Subgroup.zpowers y = ⊤ := by
    apply (Subgroup.zpowers y).eq_top_iff'.mpr
    have hm := Subgroup.mem_zpowers y
    apply hall _ _ hm
    · rcases he with h|h
      · rw [h]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _ hm hm)
      · rw [h]; exact Subgroup.mul_mem _ hm hm
    · rw [← hy]; exact Subgroup.pow_mem _ hm _
  rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top, ← htop, Nat.card_zpowers]
  have hn : y^4 ≠ 1 := by rwa [hy]
  exact orderOf_eq_prime_pow (p:=2) (n:=2) hn h8

private lemma nonprincipal_num {k c n : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4*c) (hcmin : 85 ≤ c)
    {I : (Ideal (𝓞 (QK k)))⁰} (hn : Ideal.absNorm I.val = n)
    (hs : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 21 ∨ n = 33) :
    ClassGroup.mk0 I ≠ 1 := by
  apply nonprincipal hsq hc hcmin I (by omega)
  intro a hlo hhi heq
  interval_cases a <;> norm_num at heq <;> omega

private lemma ex435 (hsq : Squarefree 435) : OeisA38552.HasClassNumber 435 4 := by
  have hc : 435 + 1 = 4*109 := rfl
  have hirr := polyK_irreducible 435 (by decide)
  refine ⟨hirr,?_⟩
  have : Fact (Irreducible (polyK 435)) := ⟨hirr⟩
  change NumberField.classNumber (QK 435) = 4
  obtain ⟨hnR,hR,covR⟩ := ram_state hc (a:=7) (p:=3) (z:=55) (t:=5)
    (by decide) rfl rfl ⟨1,-18,by norm_num⟩
  obtain ⟨hnT,hT,covT⟩ := ram_state hc (a:=7) (p:=5) (z:=33) (t:=3)
    (by decide) rfl rfl ⟨2,-13,by norm_num⟩
  obtain ⟨_,_,covP⟩ := split_state hsq hc (a:=7) (p:=11) (z:=15)
    (by decide) rfl ⟨3,-4,by norm_num⟩
  have hrt := triple_state hc (a:=7) (r:=3) (s:=5) (p:=11)
    (by decide) (by decide) (by decide) rfl ⟨-3,1,1,by norm_num⟩
  refine four_group _ _ hR (Or.inl hT)
    (nonprincipal_num hsq hc (by decide) hnR (by decide))
    (nonprincipal_num hsq hc (by decide) hnT (by decide)) ?_ ?_
  · rw [← map_mul]
    refine nonprincipal_num (n:=15) hsq hc (by decide) ?_ (by decide)
    change Ideal.absNorm ((posJ hc 7 3 (by decide)).val * (posJ hc 7 5 (by decide)).val) = 15
    rw [map_mul,hnR,hnT]
  intro S hr ht
  have hp := S.inv_mem (S.mul_mem hr ht)
  rw [← eq_inv_of_mul_eq_one_right hrt] at hp
  have h3 := covR S hr
  have h5 := covT S ht
  have h11 := covP S hp
  apply all_classes hsq hc 13 (by norm_num)
  intro q hq hle hn
  have hq2 := hq.two_le
  apply no_root hq
  interval_cases q <;> try norm_num at hq
  all_goals first | contradiction | decide

private lemma ex483 (hsq : Squarefree 483) : OeisA38552.HasClassNumber 483 4 := by
  have hc : 483 + 1 = 4*121 := rfl
  have hirr := polyK_irreducible 483 (by decide)
  refine ⟨hirr,?_⟩
  have : Fact (Irreducible (polyK 483)) := ⟨hirr⟩
  change NumberField.classNumber (QK 483) = 4
  obtain ⟨hnR,hR,covR⟩ := ram_state hc (a:=10) (p:=3) (z:=77) (t:=7)
    (by decide) rfl rfl ⟨-1,26,by norm_num⟩
  obtain ⟨hnT,hT,covT⟩ := ram_state hc (a:=10) (p:=7) (z:=33) (t:=3)
    (by decide) rfl rfl ⟨3,-14,by norm_num⟩
  obtain ⟨_,_,covP⟩ := split_state hsq hc (a:=10) (p:=11) (z:=21)
    (by decide) rfl ⟨-1,2,by norm_num⟩
  have hrt := triple_state hc (a:=10) (r:=3) (s:=7) (p:=11)
    (by decide) (by decide) (by decide) rfl ⟨3,2,-4,by norm_num⟩
  refine four_group _ _ hR (Or.inl hT)
    (nonprincipal_num hsq hc (by decide) hnR (by decide))
    (nonprincipal_num hsq hc (by decide) hnT (by decide)) ?_ ?_
  · rw [← map_mul]
    refine nonprincipal_num (n:=21) hsq hc (by decide) ?_ (by decide)
    change Ideal.absNorm ((posJ hc 10 3 (by decide)).val * (posJ hc 10 7 (by decide)).val) = 21
    rw [map_mul,hnR,hnT]
  intro S hr ht
  have hp := S.inv_mem (S.mul_mem hr ht)
  rw [← eq_inv_of_mul_eq_one_right hrt] at hp
  have h3 := covR S hr
  have h7 := covT S ht
  have h11 := covP S hp
  apply all_classes hsq hc 13 (by norm_num)
  intro q hq hle hn
  have hq2 := hq.two_le
  apply no_root hq
  interval_cases q <;> try norm_num at hq
  all_goals first | contradiction | decide

private lemma ex555 (hsq : Squarefree 555) : OeisA38552.HasClassNumber 555 4 := by
  have hc : 555 + 1 = 4*139 := rfl
  have hirr := polyK_irreducible 555 (by decide)
  refine ⟨hirr,?_⟩
  have : Fact (Irreducible (polyK 555)) := ⟨hirr⟩
  change NumberField.classNumber (QK 555) = 4
  obtain ⟨hnR,hR,covR⟩ := ram_state hc (a:=7) (p:=3) (z:=65) (t:=5)
    (by decide) rfl rfl ⟨-1,22,by norm_num⟩
  obtain ⟨hnT,hT,covT⟩ := ram_state hc (a:=7) (p:=5) (z:=39) (t:=3)
    (by decide) rfl rfl ⟨-1,8,by norm_num⟩
  obtain ⟨_,_,covP⟩ := split_state hsq hc (a:=7) (p:=13) (z:=15)
    (by decide) rfl ⟨-6,7,by norm_num⟩
  have hrt := triple_state hc (a:=7) (r:=3) (s:=5) (p:=13)
    (by decide) (by decide) (by decide) rfl ⟨-1,2,-2,by norm_num⟩
  refine four_group _ _ hR (Or.inl hT)
    (nonprincipal_num hsq hc (by decide) hnR (by decide))
    (nonprincipal_num hsq hc (by decide) hnT (by decide)) ?_ ?_
  · rw [← map_mul]
    refine nonprincipal_num (n:=15) hsq hc (by decide) ?_ (by decide)
    change Ideal.absNorm ((posJ hc 7 3 (by decide)).val * (posJ hc 7 5 (by decide)).val) = 15
    rw [map_mul,hnR,hnT]
  intro S hr ht
  have hp := S.inv_mem (S.mul_mem hr ht)
  rw [← eq_inv_of_mul_eq_one_right hrt] at hp
  have h3 := covR S hr
  have h5 := covT S ht
  have h13 := covP S hp
  apply all_classes hsq hc 15 (by norm_num)
  intro q hq hle hn
  have hq2 := hq.two_le
  apply no_root hq
  interval_cases q <;> try norm_num at hq
  all_goals first | contradiction | decide

private lemma ex627 (hsq : Squarefree 627) : OeisA38552.HasClassNumber 627 4 := by
  have hc : 627 + 1 = 4*157 := rfl
  have hirr := polyK_irreducible 627 (by decide)
  refine ⟨hirr,?_⟩
  have : Fact (Irreducible (polyK 627)) := ⟨hirr⟩
  change NumberField.classNumber (QK 627) = 4
  obtain ⟨hnR,hR,covR⟩ := ram_state hc (a:=16) (p:=3) (z:=143) (t:=11)
    (by decide) rfl rfl ⟨-1,48,by norm_num⟩
  obtain ⟨hnT,hT,covT⟩ := ram_state hc (a:=16) (p:=11) (z:=39) (t:=3)
    (by decide) rfl rfl ⟨2,-7,by norm_num⟩
  obtain ⟨_,_,covP⟩ := split_state hsq hc (a:=16) (p:=13) (z:=33)
    (by decide) rfl ⟨2,-5,by norm_num⟩
  have hrt := triple_state hc (a:=16) (r:=3) (s:=11) (p:=13)
    (by decide) (by decide) (by decide) rfl ⟨2,-4,5,by norm_num⟩
  refine four_group _ _ hR (Or.inl hT)
    (nonprincipal_num hsq hc (by decide) hnR (by decide))
    (nonprincipal_num hsq hc (by decide) hnT (by decide)) ?_ ?_
  · rw [← map_mul]
    refine nonprincipal_num (n:=33) hsq hc (by decide) ?_ (by decide)
    change Ideal.absNorm ((posJ hc 16 3 (by decide)).val * (posJ hc 16 11 (by decide)).val) = 33
    rw [map_mul,hnR,hnT]
  intro S hr ht
  have hp := S.inv_mem (S.mul_mem hr ht)
  rw [← eq_inv_of_mul_eq_one_right hrt] at hp
  have h3 := covR S hr
  have h11 := covT S ht
  have h13 := covP S hp
  apply all_classes hsq hc 15 (by norm_num)
  intro q hq hle hn
  have hq2 := hq.two_le
  apply no_root hq
  interval_cases q <;> try norm_num at hq
  all_goals first | contradiction | decide

private lemma ex339 (hsq : Squarefree 339) : OeisA38552.HasClassNumber 339 6 := by
  have hc : 339 + 1 = 4*85 := rfl
  have hirr := polyK_irreducible 339 (by decide)
  refine ⟨hirr,?_⟩
  have : Fact (Irreducible (polyK 339)) := ⟨hirr⟩
  change NumberField.classNumber (QK 339) = 6
  obtain ⟨hnR,hR,covR⟩ := ram_state hc (a:=4) (p:=3) (z:=35) (t:=3)
    (by decide) rfl rfl ⟨-1,12,by norm_num⟩
  obtain ⟨_,_,covT⟩ := split_state hsq hc (a:=4) (p:=5) (z:=21)
    (by decide) rfl ⟨-1,2,by norm_num⟩
  obtain ⟨hnP,hiP,covP⟩ := split_state hsq hc (a:=4) (p:=7) (z:=15)
    (by decide) rfl ⟨-3,4,by norm_num⟩
  have hrt := triple_state hc (a:=4) (r:=3) (s:=5) (p:=7)
    (by decide) (by decide) (by decide) rfl ⟨-2,2,-1,by norm_num⟩
  have htt := triple_state hc (a:=9) (r:=7) (s:=5) (p:=5)
    (by decide) (by decide) (by decide) rfl ⟨-4,-5,2,by norm_num⟩
  rw [mul_assoc, mul_comm, pos_eq hc (a:=9) (b:=4) (p:=5) (by decide) (by decide),
    neg_eq hc (a:=9) (b:=4) (p:=7) (by decide) (by decide), hiP] at htt
  refine size_six _ _ _ hR
    (nonprincipal_num hsq hc (by decide) hnR (by decide))
    (nonprincipal_num hsq hc (by decide) hnP (by decide)) hrt (Or.inl htt) ?_
  intro S hr ht hp
  have h3 := covR S hr
  have h5 := covT S ht
  have h7 := covP S hp
  apply all_classes hsq hc 11 (by norm_num)
  intro q hq hle hn
  have hq2 := hq.two_le
  apply no_root hq
  interval_cases q <;> try norm_num at hq
  all_goals first | contradiction | decide

private lemma ex411 (hsq : Squarefree 411) : OeisA38552.HasClassNumber 411 6 := by
  have hc : 411 + 1 = 4*103 := rfl
  have hirr := polyK_irreducible 411 (by decide)
  refine ⟨hirr,?_⟩
  have : Fact (Irreducible (polyK 411)) := ⟨hirr⟩
  change NumberField.classNumber (QK 411) = 6
  obtain ⟨hnR,hR,covR⟩ := ram_state hc (a:=1) (p:=3) (z:=35) (t:=1)
    (by decide) rfl rfl ⟨-1,12,by norm_num⟩
  obtain ⟨_,hiT,covT⟩ := split_state hsq hc (a:=1) (p:=5) (z:=21)
    (by decide) rfl ⟨2,-1,by norm_num⟩
  obtain ⟨hnP,_,covP⟩ := split_state hsq hc (a:=1) (p:=7) (z:=15)
    (by decide) rfl ⟨-2,1,by norm_num⟩
  have hrt := triple_state hc (a:=1) (r:=3) (s:=5) (p:=7)
    (by decide) (by decide) (by decide) rfl ⟨0,-1,4,by norm_num⟩
  have htt := triple_state hc (a:=8) (r:=7) (s:=5) (p:=5)
    (by decide) (by decide) (by decide) rfl ⟨2,2,-1,by norm_num⟩
  rw [mul_assoc, mul_comm, neg_eq hc (a:=8) (b:=1) (p:=5) (by decide) (by decide), hiT,
    pos_eq hc (a:=8) (b:=1) (p:=7) (by decide) (by decide)] at htt
  refine size_six _ _ _ hR
    (nonprincipal_num hsq hc (by decide) hnR (by decide))
    (nonprincipal_num hsq hc (by decide) hnP (by decide)) hrt (Or.inr htt) ?_
  intro S hr ht hp
  have h3 := covR S hr
  have h5 := covT S ht
  have h7 := covP S hp
  apply all_classes hsq hc 12 (by norm_num)
  intro q hq hle hn
  have hq2 := hq.two_le
  apply no_root hq
  interval_cases q <;> try norm_num at hq
  all_goals first | contradiction | decide

private lemma ex771 (hsq : Squarefree 771) : OeisA38552.HasClassNumber 771 6 := by
  have hc : 771 + 1 = 4*193 := rfl
  have hirr := polyK_irreducible 771 (by decide)
  refine ⟨hirr,?_⟩
  have : Fact (Irreducible (polyK 771)) := ⟨hirr⟩
  change NumberField.classNumber (QK 771) = 6
  obtain ⟨hnR,hR,covR⟩ := ram_state hc (a:=1) (p:=3) (z:=65) (t:=1)
    (by decide) rfl rfl ⟨-1,22,by norm_num⟩
  obtain ⟨_,_,covT⟩ := split_state hsq hc (a:=1) (p:=5) (z:=39)
    (by decide) rfl ⟨2,-1,by norm_num⟩
  obtain ⟨hnP,hiP,covP⟩ := split_state hsq hc (a:=1) (p:=13) (z:=15)
    (by decide) rfl ⟨-4,1,by norm_num⟩
  have hrt := triple_state hc (a:=1) (r:=3) (s:=5) (p:=13)
    (by decide) (by decide) (by decide) rfl ⟨1,-1,3,by norm_num⟩
  have htt := triple_state hc (a:=11) (r:=13) (s:=5) (p:=5)
    (by decide) (by decide) (by decide) rfl ⟨5,-1,-1,by norm_num⟩
  rw [mul_assoc, mul_comm, pos_eq hc (a:=11) (b:=1) (p:=5) (by decide) (by decide),
    neg_eq hc (a:=11) (b:=1) (p:=13) (by decide) (by decide), hiP] at htt
  refine size_six _ _ _ hR
    (nonprincipal_num hsq hc (by decide) hnR (by decide))
    (nonprincipal_num hsq hc (by decide) hnP (by decide)) hrt (Or.inl htt) ?_
  intro S hr ht hp
  have h3 := covR S hr
  have h5 := covT S ht
  have h13 := covP S hp
  apply all_classes hsq hc 17 (by norm_num)
  intro q hq hle hn
  have hq2 := hq.two_le
  apply no_root hq
  interval_cases q <;> try norm_num at hq
  all_goals first | contradiction | decide

private lemma ex579 (hsq : Squarefree 579) : OeisA38552.HasClassNumber 579 8 := by
  have hc : 579 + 1 = 4*145 := rfl
  have hirr := polyK_irreducible 579 (by decide)
  refine ⟨hirr,?_⟩
  have : Fact (Irreducible (polyK 579)) := ⟨hirr⟩
  change NumberField.classNumber (QK 579) = 8
  obtain ⟨hnR,hR,covR⟩ := ram_state hc (a:=1) (p:=3) (z:=49) (t:=1)
    (by decide) rfl rfl ⟨1,-16,by norm_num⟩
  obtain ⟨_,hiT,covT⟩ := split_state hsq hc (a:=5) (p:=5) (z:=35)
    (by decide) rfl ⟨1,-2,by norm_num⟩
  obtain ⟨_,hiP,covP⟩ := split_state hsq hc (a:=1) (p:=7) (z:=21)
    (by decide) rfl ⟨-2,1,by norm_num⟩
  have hrp := triple_state hc (a:=1) (r:=3) (s:=7) (p:=7)
    (by decide) (by decide) (by decide) rfl ⟨-1,1,-3,by norm_num⟩
  have htt := triple_state hc (a:=5) (r:=7) (s:=5) (p:=5)
    (by decide) (by decide) (by decide) rfl ⟨3,2,-2,by norm_num⟩
  rw [mul_assoc, mul_comm, neg_eq hc (a:=5) (b:=1) (p:=7) (by decide) (by decide), hiP] at htt
  refine size_eight _ _ _ hR
    (nonprincipal_num hsq hc (by decide) hnR (by decide)) hrp (Or.inr htt) ?_
  intro S hr ht hp
  obtain ⟨_,_,covU⟩ := split_state hsq hc (a:=4) (p:=11) (z:=15)
    (by decide) rfl ⟨5,-4,by norm_num⟩
  have hru := triple_state hc (a:=4) (r:=3) (s:=5) (p:=11)
    (by decide) (by decide) (by decide) rfl ⟨0,1,-2,by norm_num⟩
  rw [pos_eq hc (a:=4) (b:=1) (p:=3) (by decide) (by decide),
    neg_eq hc (a:=4) (b:=5) (p:=5) (by decide) (by decide), hiT] at hru
  have hu := S.inv_mem (S.mul_mem hr (S.inv_mem ht))
  rw [← eq_inv_of_mul_eq_one_right hru] at hu
  have h11 := covU S hu
  have h3 := covR S hr
  have h5 := covT S ht
  have h7 := covP S hp
  apply all_classes hsq hc 15 (by norm_num)
  intro q hq hle hn
  have hq2 := hq.two_le
  apply no_root hq
  interval_cases q <;> try norm_num at hq
  all_goals first | contradiction | decide

private lemma ex1299 (hsq : Squarefree 1299) : OeisA38552.HasClassNumber 1299 8 := by
  have hc : 1299 + 1 = 4*325 := rfl
  have hirr := polyK_irreducible 1299 (by decide)
  refine ⟨hirr,?_⟩
  have : Fact (Irreducible (polyK 1299)) := ⟨hirr⟩
  change NumberField.classNumber (QK 1299) = 8
  obtain ⟨hnR,hR,covR⟩ := ram_state hc (a:=13) (p:=3) (z:=169) (t:=9)
    (by decide) rfl rfl ⟨1,-56,by norm_num⟩
  obtain ⟨_,_,covT⟩ := split_state hsq hc (a:=0) (p:=5) (z:=65)
    (by decide) rfl ⟨1,0,by norm_num⟩
  obtain ⟨_,_,covP⟩ := split_state hsq hc (a:=13) (p:=13) (z:=39)
    (by decide) rfl ⟨1,-2,by norm_num⟩
  have hrp := triple_state hc (a:=13) (r:=3) (s:=13) (p:=13)
    (by decide) (by decide) (by decide) rfl ⟨4,1,-4,by norm_num⟩
  have htt := triple_state hc (a:=0) (r:=13) (s:=5) (p:=5)
    (by decide) (by decide) (by decide) rfl ⟨0,-1,2,by norm_num⟩
  rw [mul_assoc, mul_comm, pos_eq hc (a:=0) (b:=13) (p:=13) (by decide) (by decide)] at htt
  refine size_eight _ _ _ hR
    (nonprincipal_num hsq hc (by decide) hnR (by decide)) hrp (Or.inl htt) ?_
  intro S hr ht hp
  have h3 := covR S hr
  have h5 := covT S ht
  have h13 := covP S hp
  apply all_classes hsq hc 22 (by norm_num)
  intro q hq hle hn
  have hq2 := hq.two_le
  apply no_root hq
  interval_cases q <;> try norm_num at hq
  all_goals first | contradiction | decide

private lemma sq627 : Squarefree 627 := by
  rw [show (627 : ℕ) = 3 * 11 * 19 by decide]
  exact (Nat.squarefree_mul (by decide)).mpr ⟨(Nat.squarefree_mul (by decide)).mpr
    ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩,
    (by norm_num : Nat.Prime 19).squarefree⟩

private lemma sq771 : Squarefree 771 := by
  rw [show (771 : ℕ) = 3 * 257 by decide]
  exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree,
    (by norm_num : Nat.Prime 257).squarefree⟩

private lemma sq1299 : Squarefree 1299 := by
  rw [show (1299 : ℕ) = 3 * 433 by decide]
  exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree,
    (by norm_num : Nat.Prime 433).squarefree⟩

private lemma same_h {k n m : ℕ} (h : OeisA38552.HasClassNumber k n)
    (h' : OeisA38552.HasClassNumber k m) : n = m := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  exact hu.symm.trans hv

end OMA.P_OeisA38552_mod_24_of_isA038552_R1_H2_R1_H2_R1_H1

open OMA.P_OeisA38552_mod_24_of_isA038552_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA38552_mod_24_of_isA038552_R1_H2_R1_H2_R1.H1 := by
  intro k n hlo hk hsq hclass h8 h3 _
  have h9 := Nat.squarefree_iff_prime_squarefree.mp hsq 3 (by decide)
  have h121 := Nat.squarefree_iff_prime_squarefree.mp hsq 11 (by decide)
  have h169 := Nat.squarefree_iff_prime_squarefree.mp hsq 13 (by decide)
  have hv : k = 339 ∨ k = 411 ∨ k = 435 ∨ k = 483 ∨ k = 555 ∨ k = 579 := by
    have hu : 3 ∣ k / 8 := by omega
    obtain ⟨j,hj⟩ := hu
    have hl : 13 ≤ j := by omega
    have hm : j ≤ 24 := by omega
    interval_cases j <;> omega
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [same_h hclass (ex339 hsq)]
    exact ⟨771, by decide, sq771, ex771 sq771⟩
  · rw [same_h hclass (ex411 hsq)]
    exact ⟨771, by decide, sq771, ex771 sq771⟩
  · rw [same_h hclass (ex435 hsq)]
    exact ⟨627, by decide, sq627, ex627 sq627⟩
  · rw [same_h hclass (ex483 hsq)]
    exact ⟨627, by decide, sq627, ex627 sq627⟩
  · rw [same_h hclass (ex555 hsq)]
    exact ⟨627, by decide, sq627, ex627 sq627⟩
  · rw [same_h hclass (ex579 hsq)]
    exact ⟨1299, by decide, sq1299, ex1299 sq1299⟩
