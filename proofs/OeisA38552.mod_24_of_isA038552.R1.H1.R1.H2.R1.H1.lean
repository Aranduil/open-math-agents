import OMAReductions.R_OeisA38552_mod_24_of_isA038552_R1_H1_R1_H2_R1
import Mathlib

/-!
Among 300 < k ≤ 600 with k squarefree outside residue 3 modulo 4, every
class number lies between 6 and 32. For the upper bound we count reduced
ideal representatives. For the lower bound we count just the strictly
reduced ones, which give distinct classes. Every even class number in the
range is realized by a larger squarefree radicand with odd discriminant.
Both counts agree for each witness and certify its exact class number.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418385
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418261
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418123
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/418170
namespace OMA.P_OeisA38552_mod_24_of_isA038552_R1_H1_R1_H2_R1_H1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c6f63d4c02f75ee90340a1181dd76345bdf61d4/proofs/OeisA38552.mod_24_of_isA038552.R1.H3.R1.H1.R1.H1.lean (via LTS Wiki)
-- The integral basis lemmas are adapted from this source. The enumeration of reduced ideals follows below.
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


private lemma half_coords {k : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (x : 𝓞 (QK k)) :
    ∃ u v w : ℤ, (x : QK k) = ((u : QK k)+(v : QK k)*αK k)/2 ∧
      u^2 + (k : ℤ)*v^2 = 4*w := by
  have hk : 0 < k := Nat.pos_of_ne_zero hsq.ne_zero
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  obtain ⟨p, q, hspec⟩ := exists_coords_K (x : QK k)
  have hx : IsIntegral ℤ (x : QK k) := x.2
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
    refine ⟨2*a,0,a^2,?_,?_⟩
    · rw [hspec,hq,←ha]
      simp
    · ring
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
    refine ⟨u,v,w,?_,hcong⟩
    have hu' : (u : QK k) = 2 * (p : QK k) := by exact_mod_cast hu
    have hv' : (v : QK k) = 2 * (q : QK k) := by exact_mod_cast hv
    rw [hspec, hu', hv']
    ring

private noncomputable def αO (k : ℕ) [Fact (Irreducible (polyK k))] : 𝓞 (QK k) := by
  refine ⟨αK k, X^2 + C (k : ℤ), ?_, ?_⟩
  · have h1 : (X^2 + C (k : ℤ)).natDegree = 2 := by compute_degree!
    rw [Polynomial.Monic, Polynomial.leadingCoeff, h1, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      eq_intCast, Int.cast_natCast, αK_sq, neg_add_cancel]

private structure Frame {k : ℕ} [Fact (Irreducible (polyK k))] (w : 𝓞 (QK k)) (t c : ℕ) : Prop where
  quad : w^2 = (t : 𝓞 (QK k))*w - c
  rep : ∀ x : 𝓞 (QK k), ∃ a b : ℤ, x = (a : 𝓞 (QK k)) + (b : 𝓞 (QK k))*w
  unique : ∀ {a b d e : ℤ}, (a : 𝓞 (QK k)) + (b : 𝓞 (QK k))*w =
    (d : 𝓞 (QK k)) + (e : 𝓞 (QK k))*w → a = d ∧ b = e

private lemma even_frame {k : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hk : k % 4 ≠ 3) : Frame (αO k) 0 k := by
  constructor
  · rw [Nat.cast_zero,zero_mul,zero_sub]
    apply Subtype.ext
    exact αK_sq k
  · intro x
    obtain ⟨u,v,z,hx,hcong⟩ := half_coords hsq x
    have hk0 := Nat.squarefree_iff_prime_squarefree.mp hsq 2 (by decide)
    have hmod : u%2 = 0 ∧ v%2 = 0 := by
      have hh : ((u:ZMod 4)^2+(k:ZMod 4)*(v:ZMod 4)^2) = 0 := by
        simpa [show (4:ZMod 4) = 0 by decide] using congrArg (Int.castRingHom (ZMod 4)) hcong
      have hk' : (k : ZMod 4) = 1 ∨ (k : ZMod 4) = 2 := by
        have h : k%4 = 1 ∨ k%4 = 2 := by omega
        rcases h with h|h
        · left
          simpa [h] using (ZMod.natCast_mod k 4).symm
        · right
          simpa [h] using (ZMod.natCast_mod k 4).symm
      have all4 : ∀ a b n : ZMod 4, n = 1 ∨ n = 2 → a^2+n*b^2 = 0 →
          (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) := by decide
      have parity : ∀ y : ℤ, (y:ZMod 4) = 0 ∨ (y:ZMod 4) = 2 → y%2=0 := by
        intro y h
        rcases h with h|h
        · have := (ZMod.intCast_zmod_eq_zero_iff_dvd y 4).mp h
          omega
        · have hh : ((y-2:ℤ):ZMod 4) = 0 := by push_cast; rw [h,sub_self]
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd (y-2) 4).mp hh
          omega
      obtain ⟨hu,hv⟩ := all4 _ _ _ hk' hh
      exact ⟨parity _ hu,parity _ hv⟩
    have hu : u = 2*(u/2) := by omega
    have hv : v = 2*(v/2) := by omega
    refine ⟨u/2,v/2,Subtype.ext ?_⟩
    change (x : QK k) = (algebraMap (𝓞 (QK k)) (QK k)) (((u/2:ℤ):𝓞 (QK k)) + ((v/2:ℤ):𝓞 (QK k)) * αO k)
    rw [hx, map_add, map_mul, map_intCast, map_intCast]
    have hu' : (u : QK k) = 2*((u/2 : ℤ) : QK k) := by exact_mod_cast hu
    have hv' : (v : QK k) = 2*((v/2 : ℤ) : QK k) := by exact_mod_cast hv
    change _ = ((u/2:ℤ) : QK k) + ((v/2:ℤ) : QK k)*αK k
    rw [hu',hv']
    ring
  · intro a b d e h
    have hval := congrArg (algebraMap (𝓞 (QK k)) (QK k)) h
    rw [map_add, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast, map_intCast] at hval
    have hh : (((a:ℚ):QK k)) + ((b:ℚ):QK k)*αK k =
        ((d:ℚ):QK k) + ((e:ℚ):QK k)*αK k := by
      push_cast
      exact hval
    obtain ⟨h1,h2⟩ := coords_unique_K (Nat.pos_of_ne_zero hsq.ne_zero) hh
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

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


private lemma odd_frame {k c : ℕ} [Fact (Irreducible (polyK k))]
    (hsq : Squarefree k) (hc : k + 1 = 4*c) : Frame (ωO hc) 1 c := by
  refine ⟨by simpa using ωO_sq hc, ?_, basis_unique (Nat.pos_of_ne_zero hsq.ne_zero) hc⟩
  intro x
  obtain ⟨u,v,w,hx,hcong⟩ := half_coords hsq x
  suffices hh : (u-v) % 2 = 0 by
    let a : ℤ := (u-v)/2
    have ha : 2*a + v = u := by omega
    have ha' : 2*(a : QK k) + (v : QK k) = u := by exact_mod_cast ha
    refine ⟨a,v,Subtype.ext ?_⟩
    change (x : QK k) = (algebraMap (𝓞 (QK k)) (QK k)) ((a:𝓞 (QK k))+(v:𝓞 (QK k))*ωO hc)
    rw [hx,map_add,map_mul,map_intCast,map_intCast,←ha']
    change _ = (a:QK k) + (v:QK k)*ωK k
    unfold ωK
    ring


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

end QuadField

section IdealCalculation

variable {k t c : ℕ} [Fact (Irreducible (polyK k))] {w : 𝓞 (QK k)}

private noncomputable def intBasis (fr : Frame w t c) : Module.Basis (Fin 2) ℤ (𝓞 (QK k)) :=
  Module.Basis.mk (v := ![1, w])
    (by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zsmul_eq_mul, mul_one] at hf
      have h0 : (f 0 : 𝓞 (QK k)) + (f 1 : 𝓞 (QK k)) * w =
          ((0 : ℤ) : 𝓞 (QK k)) + ((0 : ℤ) : 𝓞 (QK k)) * w := by
        simpa using hf
      obtain ⟨h00, h10⟩ := fr.unique h0
      intro i
      fin_cases i
      · exact h00
      · exact h10)
    (by
      intro x _
      obtain ⟨a, b, rfl⟩ := fr.rep x
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![a, b], ?_⟩
      simp [Fin.sum_univ_two, zsmul_eq_mul])

private lemma norm_elem (f : Frame w t c) (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * w) =
      a ^ 2 + t * a * b + (c : ℤ) * b ^ 2 := by
  let B := intBasis f
  let x : 𝓞 (QK k) := (a : 𝓞 (QK k)) + (b : 𝓞 (QK k)) * w
  have hB0 : B 0 = 1 := by simp [B, intBasis]
  have hB1 : B 1 = w := by simp [B, intBasis]
  have hmul0 : x * B 0 = a • B 0 + b • B 1 := by
    rw [hB0, hB1, zsmul_eq_mul, zsmul_eq_mul]; dsimp [x]; ring
  have hmul1 : x * B 1 = (-(c : ℤ) * b) • B 0 + (a + t*b) • B 1 := by
    rw [hB0, hB1, zsmul_eq_mul, zsmul_eq_mul]; dsimp [x]
    push_cast
    linear_combination (b : 𝓞 (QK k)) * f.quad
  have hmat : Algebra.leftMulMatrix B x = !![a, -(c : ℤ) * b; b, a + t*b] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j
    · change (B.repr (x * B 0)) i = _
      rw [hmul0, map_add, map_zsmul, map_zsmul, B.repr_self, B.repr_self]
      fin_cases i <;> simp
    · change (B.repr (x * B 1)) i = _
      rw [hmul1, map_add, map_zsmul, map_zsmul, B.repr_self, B.repr_self]
      fin_cases i <;> simp
  rw [Algebra.norm_eq_matrix_det B]
  change (Algebra.leftMulMatrix B x).det = a^2 + t*a*b + (c : ℤ)*b^2
  rw [hmat]
  simp [Matrix.det_fin_two]
  ring

private noncomputable def J (w : 𝓞 (QK k)) (q : ℕ) (r : ℤ) : Ideal (𝓞 (QK k)) :=
  Ideal.span {(q : 𝓞 (QK k)), (r : 𝓞 (QK k)) + w}

private def form (t c : ℕ) (r : ℤ) : ℤ := r^2 + t*r + c

private lemma jmem (f : Frame w t c) {q : ℕ} {r : ℤ} (hr : (q:ℤ) ∣ form t c r)
    (a b : ℤ) : (a : 𝓞 (QK k)) + (b : 𝓞 (QK k))*w ∈ J w q r ↔ (q:ℤ) ∣ a-r*b := by
  constructor
  · intro hm
    obtain ⟨x,y,hxy⟩ := Ideal.mem_span_pair.mp hm
    obtain ⟨A,B,rfl⟩ := f.rep x
    obtain ⟨C,D,rfl⟩ := f.rep y
    have hc' := f.unique (a := A*q+C*r-D*c) (b := B*q+C+D*r+D*t) (d := a) (e := b) (by
      push_cast
      linear_combination hxy - (D : 𝓞 (QK k))*f.quad)
    obtain ⟨u,hu⟩ := hr
    unfold form at hu
    refine ⟨A-r*B-D*u,?_⟩
    linear_combination -hc'.1 + r*hc'.2 - D*hu
  · rintro ⟨u,hu⟩
    have hu' : (a : 𝓞 (QK k)) - r*b = q*(u : 𝓞 (QK k)) := by exact_mod_cast hu
    exact Ideal.mem_span_pair.mpr ⟨u,b,by linear_combination -hu'⟩

private lemma jmem_int (f : Frame w t c) {q : ℕ} {r : ℤ} (hr : (q:ℤ) ∣ form t c r)
    (a : ℤ) : (a : 𝓞 (QK k)) ∈ J w q r ↔ (q:ℤ) ∣ a := by
  simpa using jmem f hr a 0

private lemma norm_J (f : Frame w t c) {q : ℕ} {r : ℤ} (hq : 0 < q)
    (hr : (q:ℤ) ∣ form t c r) : Ideal.absNorm (J w q r) = q := by
  let : NeZero q := ⟨hq.ne'⟩
  let φ : ZMod q → (𝓞 (QK k)) ⧸ J w q r :=
    fun z => Ideal.Quotient.mk _ ((z.val:ℤ):𝓞 (QK k))
  have hi : Function.Injective φ := by
    intro x y he
    have hh : (((x.val:ℤ)-(y.val:ℤ):ℤ):𝓞 (QK k)) ∈ J w q r := by
      rw [Int.cast_sub]
      exact Ideal.Quotient.eq.mp he
    have hxy := (ZMod.intCast_eq_intCast_iff_dvd_sub y.val x.val q).mpr ((jmem_int f hr _).mp hh)
    simpa using hxy.symm
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,b,rfl⟩ := f.rep x
    let y : ZMod q := ((a-r*b:ℤ):ZMod q)
    refine ⟨y,?_⟩
    apply Eq.symm
    apply Ideal.Quotient.eq.mpr
    rw [show (a:𝓞 (QK k)) + b*w - ((y.val:ℤ):𝓞 (QK k)) =
        ((a-y.val:ℤ):𝓞 (QK k)) + b*w by push_cast; ring]
    rw [jmem f hr]
    rw [show a - (y.val:ℤ) - r*b = a - r*b - y.val by ring]
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [Ideal.absNorm_apply]
  change Nat.card ((𝓞 (QK k)) ⧸ J w q r) = q
  rw [Nat.card_congr (Equiv.ofBijective φ ⟨hi,hs⟩).symm, Nat.card_eq_fintype_card, ZMod.card]

private lemma norm_principal (f : Frame w t c) (a : ℤ) :
    Ideal.absNorm (Ideal.span {(a:𝓞 (QK k))}) = a.natAbs^2 := by
  rw [Ideal.absNorm_span_singleton]
  simpa using congrArg Int.natAbs (norm_elem f a 0)

private lemma norm_principal_nat (f : Frame w t c) (q : ℕ) :
    Ideal.absNorm (Ideal.span {(q:𝓞 (QK k))}) = q^2 := by
  simpa using norm_principal f (q:ℤ)

private lemma norm_eq_of_le {I L : Ideal (𝓞 (QK k))} (h : I ≤ L)
    (hn : Ideal.absNorm I = Ideal.absNorm L) (hp : 0 < Ideal.absNorm L) : I = L := by
  obtain ⟨R,rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at hn
  have h1 := mul_left_cancel₀ hp.ne' (hn.trans (mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff.mp h1, ← Ideal.one_eq_top, mul_one]

private def bar (t : ℕ) (r : ℤ) := -r-(t:ℤ)

private lemma bar_form (t c : ℕ) (r : ℤ) : form t c (bar t r) = form t c r := by
  unfold form bar
  ring

private lemma j_bar (f : Frame w t c) {q : ℕ} {r : ℤ} (hq : 0 < q)
    (hr : (q:ℤ) ∣ form t c r) :
    J w q r * J w q (bar t r) = Ideal.span {(q:𝓞 (QK k))} := by
  apply norm_eq_of_le
  · obtain ⟨z,hz⟩ := hr
    unfold form at hz
    have hz' : (r:𝓞 (QK k))^2 + t*r + c = q*(z:𝓞 (QK k)) := by exact_mod_cast hz
    unfold J
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨u,hu,v,hv,rfl⟩
    change u * v ∈ Ideal.span {(q : 𝓞 (QK k))}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rw [Ideal.mem_span_singleton]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · refine ⟨-(z:𝓞 (QK k)),?_⟩
      unfold bar
      push_cast
      linear_combination f.quad - hz'
  · have hb : (q:ℤ) ∣ form t c (bar t r) := by rwa [bar_form]
    rw [map_mul, norm_J f hq hr, norm_J f hq hb, norm_principal_nat f, pow_two]
  · rw [norm_principal_nat f]
    positivity

private noncomputable def nn {I : Ideal (𝓞 (QK k))} (hp : 0 < Ideal.absNorm I) :
    (Ideal (𝓞 (QK k)))⁰ :=
  ⟨I, mem_nonZeroDivisors_of_ne_zero (by intro h; rw [h,map_zero] at hp; omega)⟩

private lemma norm_pos (I : (Ideal (𝓞 (QK k)))⁰) : 0 < Ideal.absNorm I.val :=
  Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)

private def represents (C : ClassGroup (𝓞 (QK k))) (I : (Ideal (𝓞 (QK k)))⁰) : Prop :=
  ClassGroup.mk0 I = C ∨ ClassGroup.mk0 I = C⁻¹

private lemma least_exists (C : ClassGroup (𝓞 (QK k))) :
    ∃ I : (Ideal (𝓞 (QK k)))⁰, represents C I ∧
      ∀ L, represents C L → Ideal.absNorm I.val ≤ Ideal.absNorm L.val := by
  classical
  have hex : ∃ n : ℕ, ∃ I, represents C I ∧ Ideal.absNorm I.val = n := by
    obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective C
    exact ⟨_,I,Or.inl hI,rfl⟩
  obtain ⟨I,hI,hi⟩ := Nat.find_spec hex
  refine ⟨I,hI,fun L hL => ?_⟩
  rw [hi]
  exact Nat.find_min' hex ⟨L,hL,rfl⟩

set_option maxHeartbeats 650000 in
private lemma not_common_factor (f : Frame w t c) {C : ClassGroup (𝓞 (QK k))}
    (I : (Ideal (𝓞 (QK k)))⁰) (hi : represents C I)
    (hmin : ∀ L, represents C L → Ideal.absNorm I.val ≤ Ideal.absNorm L.val)
    (b : ℤ) (hle : I.val ≤ Ideal.span {(b:𝓞 (QK k))}) : b.natAbs = 1 := by
  let B := Ideal.span {(b:𝓞 (QK k))}
  obtain ⟨L,hL⟩ := Ideal.dvd_iff_le.mpr hle
  have hnorm := norm_pos I
  rw [hL,map_mul,norm_principal f] at hnorm
  have hb : 0 < b.natAbs := by
    by_contra! h
    have hz : b.natAbs = 0 := by omega
    rw [hz] at hnorm
    simp at hnorm
  have hl : 0 < Ideal.absNorm L := by
    by_contra! h
    have hz : Ideal.absNorm L = 0 := by omega
    rw [hz] at hnorm
    simp at hnorm
  have hbp : 0 < Ideal.absNorm B := by unfold B; rw [norm_principal f]; positivity
  have he : I = nn hbp * nn hl := Subtype.ext hL
  have hp : ClassGroup.mk0 (nn hbp) = 1 := by
    rw [ClassGroup.mk0_eq_one_iff]
    exact ⟨b,rfl⟩
  have hr : represents C (nn hl) := by
    unfold represents at hi ⊢
    rwa [he,map_mul,hp,one_mul] at hi
  have hle' : Ideal.absNorm I.val ≤ Ideal.absNorm L := hmin (nn hl) hr
  rw [hL,map_mul,norm_principal f] at hle'
  have hu : b.natAbs^2 ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using hle') hl
  nlinarith only [hu,hb]

private lemma primitive (f : Frame w t c) {C : ClassGroup (𝓞 (QK k))}
    (I : (Ideal (𝓞 (QK k)))⁰) (hi : represents C I)
    (hmin : ∀ L, represents C L → Ideal.absNorm I.val ≤ Ideal.absNorm L.val) :
    ∃ r : ℤ, (r:𝓞 (QK k)) + w ∈ I.val := by
  let B : Ideal ℤ := {
    carrier := {d | ∃ a : ℤ, (a : 𝓞 (QK k)) + (d : 𝓞 (QK k))*w ∈ I.val}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨a+b,?_⟩
      convert I.val.add_mem ha hb using 1
      push_cast
      ring
    smul_mem' := by
      rintro n x ⟨a,ha⟩
      refine ⟨n*a,?_⟩
      change ((n*a : ℤ):𝓞 (QK k)) + ((n*x : ℤ):𝓞 (QK k))*w ∈ I.val
      convert I.val.mul_mem_left (n : 𝓞 (QK k)) ha using 1
      push_cast
      ring }
  obtain ⟨b,hb⟩ := Submodule.IsPrincipal.principal B
  have hd : ∀ x : ℤ, x ∈ B → b ∣ x := by
    intro x h
    rw [hb] at h
    exact Ideal.mem_span_singleton.mp h
  have hle : I.val ≤ Ideal.span {(b:𝓞 (QK k))} := by
    intro x hx
    obtain ⟨u,v,rfl⟩ := f.rep x
    have hv := hd v ⟨u,hx⟩
    have hu : b ∣ u + v*t := by
      apply hd
      refine ⟨-v*c,?_⟩
      convert I.val.mul_mem_right w hx using 1
      push_cast
      linear_combination -(v:𝓞 (QK k))*f.quad
    obtain ⟨A,hA⟩ := (dvd_add_left (dvd_mul_of_dvd_left hv (t:ℤ))).mp hu
    obtain ⟨D,hD⟩ := hv
    rw [Ideal.mem_span_singleton,hA,hD]
    exact ⟨(A:𝓞 (QK k)) + (D:𝓞 (QK k))*w,by push_cast; ring⟩
  have h1 := not_common_factor f I hi hmin b hle
  have hone : (1:ℤ) ∈ B := by
    rw [hb,Ideal.mem_span_singleton]
    rcases (by omega : b = 1 ∨ b = -1) with rfl|rfl <;> simp
  obtain ⟨r,hr⟩ := hone
  exact ⟨r,by simpa using hr⟩

private lemma normal_ideal (f : Frame w t c) (I : (Ideal (𝓞 (QK k)))⁰)
    {r : ℤ} (hr : (r:𝓞 (QK k)) + w ∈ I.val) :
    ∃ q : ℕ, 0 < q ∧ (q:ℤ) ∣ form t c r ∧ I.val = J w q r := by
  let B := I.val.comap (Int.castRingHom (𝓞 (QK k)))
  obtain ⟨d,hd⟩ := Submodule.IsPrincipal.principal B
  let q := d.natAbs
  have hm : ∀ a : ℤ, (a:𝓞 (QK k)) ∈ I.val ↔ (q:ℤ) ∣ a := by
    intro a
    change a ∈ B ↔ _
    rw [hd,Ideal.mem_span_singleton]
    dsimp [q]
    rw [Int.natCast_natAbs,abs_dvd]
  have hq : 0 < q := by
    have hh := (hm (Ideal.absNorm I.val)).mp (by simpa using Ideal.absNorm_mem I.val)
    have hpos := norm_pos I
    by_contra! h
    have hz : q = 0 := by omega
    rw [hz] at hh
    simp at hh
    omega
  have hf : (q:ℤ) ∣ form t c r := by
    apply (hm _).mp
    convert I.val.mul_mem_right ((r:𝓞 (QK k)) + t - w) hr using 1
    unfold form
    push_cast
    linear_combination f.quad
  refine ⟨q,hq,hf,le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨a,b,rfl⟩ := f.rep x
    apply (jmem f hf a b).mpr
    apply (hm _).mp
    convert I.val.sub_mem hx (I.val.mul_mem_left (b : 𝓞 (QK k)) hr) using 1
    push_cast
    ring
  · rw [J, Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|h
    · simpa using (hm (q:ℤ)).mpr (dvd_refl _)
    · rw [Set.mem_singleton_iff.mp h]
      exact hr

private def centered (t q i : ℕ) : ℤ := (i:ℤ) - ↑((q+t-1)/2)

private def pairs (t c B : ℕ) : List (ℕ × ℤ) :=
  ((List.range B).flatMap fun j =>
    ((List.range (j+1)).map fun i => (j+1, centered t (j+1) i))).filter fun x =>
      decide ((x.1 : ℤ) ∣ form t c x.2 ∧ (x.1 : ℤ)^2 ≤ form t c x.2)

private def strict (t c : ℕ) (x : ℕ × ℤ) : Bool :=
  decide ((x.1 : ℤ)^2 < form t c x.2)

private lemma pairs_mem {q B : ℕ} {r : ℤ} :
    (q,r) ∈ pairs t c B ↔
      0 < q ∧ q ≤ B ∧ -(q:ℤ) < 2*r+t ∧ 2*r+t ≤ q ∧
      (q:ℤ) ∣ form t c r ∧ (q:ℤ)^2 ≤ form t c r := by
  simp only [pairs,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,
    Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,hj,i,hi,rfl,rfl⟩,hd,hq⟩
    unfold centered at *
    exact ⟨by omega,by omega,by omega,by omega,hd,hq⟩
  · rintro ⟨hq,hB,hl,hr,hd,hn⟩
    refine ⟨⟨q-1,by omega,(r + ↑((q+t-1)/2)).toNat,by omega,by omega,?_⟩,hd,hn⟩
    unfold centered
    omega

private lemma pairs_nodup (t c B : ℕ) : (pairs t c B).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  constructor
  · intro j _
    apply List.Nodup.map _ List.nodup_range
    intro i l h
    simp only [Prod.mk.injEq, centered] at h
    omega
  · apply List.nodup_range.imp
    intro a b hab x hx hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hy
    exact hab (by simpa using (congrArg Prod.fst hj).symm)

private noncomputable def cls (I : Ideal (𝓞 (QK k))) : ClassGroup (𝓞 (QK k)) :=
  if h : 0 < Ideal.absNorm I then ClassGroup.mk0 (nn h) else 1

private lemma cls_eq (I : (Ideal (𝓞 (QK k)))⁰) : cls I.val = ClassGroup.mk0 I := by
  rw [cls, dif_pos (norm_pos I)]
  exact congrArg ClassGroup.mk0 (Subtype.ext rfl)

private lemma cls_mul {I L : Ideal (𝓞 (QK k))}
    (hi : 0 < Ideal.absNorm I) (hl : 0 < Ideal.absNorm L) :
    cls I * cls L = 1 ↔ ∃ z, I * L = Ideal.span {z} := by
  rw [cls, cls, dif_pos hi, dif_pos hl, ← map_mul, ClassGroup.mk0_eq_one_iff]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,hz⟩

private lemma cls_bar (f : Frame w t c) {q : ℕ} {r : ℤ} (hq : 0 < q)
    (hr : (q:ℤ) ∣ form t c r) : cls (J w q (bar t r)) = (cls (J w q r))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have hb : (q:ℤ) ∣ form t c (bar t r) := by rwa [bar_form]
  apply (cls_mul (by rwa [norm_J f hq hr]) (by rwa [norm_J f hq hb])).mpr
  exact ⟨q,j_bar f hq hr⟩

private lemma centered_rep {q t : ℕ} (hq : 0 < q) (r : ℤ) :
    ∃ z : ℤ, (q : ℤ) ∣ z-r ∧ -(q:ℤ) < 2*z+t ∧ 2*z+t ≤ q := by
  let d := ((q+t-1)/2 : ℕ)
  let a := r+(d:ℤ)
  have hp : (0:ℤ) < q := by omega
  have lo := Int.emod_nonneg a hp.ne'
  have hi := Int.emod_lt_of_pos a hp
  refine ⟨a%q-d,?_,by unfold d at *; omega,by unfold d at *; omega⟩
  refine ⟨-(a/q),?_⟩
  have he := Int.emod_add_mul_ediv a q
  unfold a at *
  linear_combination he

private lemma translate_J {q : ℕ} {r z : ℤ} (h : (q:ℤ) ∣ z-r) : J w q z = J w q r := by
  obtain ⟨a,ha⟩ := h
  have he : (z : 𝓞 (QK k)) - r = q*(a : 𝓞 (QK k)) := by exact_mod_cast ha
  have hh : (z : 𝓞 (QK k)) + w = (r : 𝓞 (QK k)) + w + a*q := by linear_combination he
  rw [J,J,hh,Ideal.span_pair_add_mul_left]

private lemma shift_form {q t c : ℕ} {r z : ℤ} (h : (q:ℤ) ∣ z-r)
    (hd : (q:ℤ) ∣ form t c r) : (q:ℤ) ∣ form t c z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hd
  refine ⟨a*(z+r+t)+b,?_⟩
  unfold form at *
  linear_combination (z+r+t)*ha + hb

private lemma form_pos (hdisc : t^2 < 4*c) (r : ℤ) : 0 < form t c r := by
  have hd : (t:ℤ)^2 < 4*c := by exact_mod_cast hdisc
  unfold form
  nlinarith [sq_nonneg (2*r+t)]

private lemma norm_root (f : Frame w t c) (r : ℤ) :
    Ideal.absNorm (Ideal.span {(r:𝓞 (QK k)) + w}) = (form t c r).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  simpa [form] using congrArg Int.natAbs (norm_elem f r 1)

set_option maxHeartbeats 650000 in
/-- Minimality in the pair of inverse classes gives the reduced form inequality. -/
private lemma reduced (f : Frame w t c) (hdisc : t^2 < 4*c)
    {C : ClassGroup (𝓞 (QK k))}
    (I : (Ideal (𝓞 (QK k)))⁰) (hi : represents C I)
    (hmin : ∀ L, represents C L → Ideal.absNorm I.val ≤ Ideal.absNorm L.val)
    (r : ℤ) (hr : (r:𝓞 (QK k)) + w ∈ I.val) :
    (Ideal.absNorm I.val:ℤ)^2 ≤ form t c r := by
  have hdiv : I.val ∣ Ideal.span {(r:𝓞 (QK k)) + w} := by
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact hr
  obtain ⟨L,hL⟩ := hdiv
  have hn := congrArg Ideal.absNorm hL
  rw [norm_root f, map_mul] at hn
  have hpos := form_pos hdisc r
  have hl : 0 < Ideal.absNorm L := by
    by_contra! h
    have hz : Ideal.absNorm L = 0 := by omega
    rw [hz,mul_zero] at hn
    omega
  have hrep : represents C (nn hl) := by
    have he : ClassGroup.mk0 I * ClassGroup.mk0 (nn hl) = 1 := by
      rw [← map_mul,ClassGroup.mk0_eq_one_iff]
      exact ⟨_,hL.symm⟩
    unfold represents
    rw [eq_inv_of_mul_eq_one_right he]
    rcases hi with h|h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h,inv_inv])
  have hle : Ideal.absNorm I.val ≤ Ideal.absNorm L := hmin (nn hl) hrep
  have hn' : Ideal.absNorm I.val^2 ≤ (form t c r).natAbs := by
    rw [hn,pow_two]
    exact Nat.mul_le_mul_left _ hle
  have hz : ((Ideal.absNorm I.val:ℤ)^2) ≤ ((form t c r).natAbs:ℤ) := by exact_mod_cast hn'
  omega

private lemma form_bound {q B : ℕ} {r : ℤ}
    (hB : 4*c < 3*(B+1)^2) (hl : -(q:ℤ) < 2*r+t) (hr : 2*r+t ≤ q)
    (hn : (q:ℤ)^2 ≤ form t c r) : q ≤ B := by
  have hu : (2*r+t)^2 ≤ (q:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (q:ℤ)+(2*r+t) by omega)]
  have he : 4*(c:ℤ) < 3*((B:ℤ)+1)^2 := by exact_mod_cast hB
  unfold form at hn
  by_contra! hh
  have hq : (B:ℤ)+1 ≤ q := by omega
  nlinarith [sq_nonneg (t:ℤ)]

private lemma class_pair (f : Frame w t c) (hdisc : t^2 < 4*c)
    {B : ℕ} (hB : 4*c < 3*(B+1)^2) (C : ClassGroup (𝓞 (QK k))) :
    ∃ x ∈ pairs t c B, cls (J w x.1 x.2) = C := by
  obtain ⟨I,hi,hmin⟩ := least_exists C
  obtain ⟨r,hr⟩ := primitive f I hi hmin
  obtain ⟨q,hq,hd,he⟩ := normal_ideal f I hr
  obtain ⟨z,hz,hl,hu⟩ := centered_rep (t:=t) hq r
  have hz' := shift_form hz hd
  rw [← translate_J hz] at he
  have hm : (z:𝓞 (QK k)) + w ∈ I.val := by rw [he]; exact Ideal.subset_span (by simp)
  have hn := reduced f hdisc I hi hmin z hm
  rw [he,norm_J f hq hz'] at hn
  have hqb := form_bound hB hl hu hn
  have hmem : (q,z) ∈ pairs t c B := pairs_mem.mpr ⟨hq,hqb,hl,hu,hz',hn⟩
  have hcl : cls (J w q z) = ClassGroup.mk0 I := by rw [← he,cls_eq]
  rcases hi with h|h
  · exact ⟨(q,z),hmem,hcl.trans h⟩
  · have hb : cls (J w q (bar t z)) = C := by rw [cls_bar f hq hz',hcl,h,inv_inv]
    by_cases hbd : 2*z+t = q
    · have hshift : (q:ℤ) ∣ bar t z-z := by unfold bar; exact ⟨-1,by omega⟩
      rw [translate_J hshift] at hb
      exact ⟨(q,z),hmem,hb⟩
    · refine ⟨(q,bar t z),pairs_mem.mpr ?_,hb⟩
      rw [bar_form]
      unfold bar
      exact ⟨hq,hqb,by omega,by omega,hz',hn⟩

private lemma upper (f : Frame w t c) (hdisc : t^2 < 4*c)
    {B : ℕ} (hB : 4*c < 3*(B+1)^2) :
    NumberField.classNumber (QK k) ≤ (pairs t c B).length := by
  classical
  let g := fun x : ℕ × ℤ => cls (J w x.1 x.2)
  have he : Finset.univ = (pairs t c B).toFinset.image g := by
    ext C
    simp only [Finset.mem_univ,true_iff,Finset.mem_image]
    obtain ⟨x,hx,hg⟩ := class_pair f hdisc hB C
    exact ⟨x,List.mem_toFinset.mpr hx,hg⟩
  change Fintype.card (ClassGroup (𝓞 (QK k))) ≤ _
  rw [Fintype.card,he,← List.toFinset_card_of_nodup (pairs_nodup t c B)]
  exact Finset.card_image_le

/-- For a strictly reduced ideal, an element whose norm does not exceed
the square of the ideal norm must be rational. -/
private lemma strict_estimate {q u v d : ℤ} (hq : 0 < q)
    (hu : -q < u) (hu' : u ≤ q) (hv : q^2 < v)
    (b : ℤ) (hb : b ≠ 0) : q^2 < q^2*d^2 + u*q*d*b + v*b^2 := by
  have hb2 : 1 ≤ b^2 := by have := sq_pos_of_ne_zero hb; omega
  have hw : q^2*b^2 < v*b^2 := mul_lt_mul_of_pos_right hv (by omega)
  by_cases h : 0 ≤ d*b
  · have hh : 1 ≤ d^2 - d*b + b^2 := by nlinarith [sq_nonneg (2*d-b)]
    have he := mul_le_mul_of_nonneg_left hh (sq_nonneg q)
    have hbound := mul_le_mul_of_nonneg_right hu.le (mul_nonneg hq.le h)
    linarith
  · have hh : 1 ≤ d^2 + d*b + b^2 := by nlinarith [sq_nonneg (2*d+b)]
    have he := mul_le_mul_of_nonneg_left hh (sq_nonneg q)
    have hbound := mul_le_mul_of_nonneg_right hu' (mul_nonneg hq.le (neg_nonneg.mpr (le_of_not_ge h)))
    linarith

private lemma strict_integer {q : ℕ} {a b r : ℤ} (hq : 0 < q)
    (hl : -(q:ℤ) < 2*r+t) (hu : 2*r+t ≤ q) (hs : (q:ℤ)^2 < form t c r)
    (hd : (q:ℤ) ∣ a-r*b)
    (hn : (a^2 + t*a*b + (c:ℤ)*b^2).natAbs ≤ q^2) : b = 0 := by
  by_contra hb
  obtain ⟨d,hde⟩ := hd
  have hh := strict_estimate (d:=d) (show (0:ℤ)<q by omega) hl hu hs b hb
  have ha : a = (q:ℤ)*d+r*b := by linarith
  have he : a^2 + t*a*b + (c:ℤ)*b^2 =
      (q:ℤ)^2*d^2+(2*r+t)*q*d*b+form t c r*b^2 := by rw [ha]; unfold form; ring
  rw [← he] at hh
  have hm : ((a^2 + t*a*b + (c:ℤ)*b^2).natAbs:ℤ) ≤ (q:ℤ)^2 := by exact_mod_cast hn
  omega

private lemma j_unique (f : Frame w t c) {q : ℕ} {r s : ℤ} (_hq : 0 < q)
    (hl : -(q:ℤ) < 2*r+t) (hu : 2*r+t ≤ q)
    (hl' : -(q:ℤ) < 2*s+t) (hu' : 2*s+t ≤ q)
    (hd : (q:ℤ) ∣ form t c r) (he : J w q (bar t s) = J w q (bar t r)) :
    r = s := by
  have hm : ((bar t s):𝓞 (QK k)) + w ∈ J w q (bar t r) := by
    rw [← he]; exact Ideal.subset_span (by simp)
  have hc : (q:ℤ) ∣ form t c (bar t r) := by rwa [bar_form]
  have ha : (q:ℤ) ∣ bar t s - bar t r*1 := (jmem f hc _ _).mp (by simpa using hm)
  have hh : (q:ℤ) ∣ r-s := by convert ha using 1; unfold bar; ring
  have hb : |r-s| < (q:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hh hb)

set_option maxHeartbeats 750000 in
private lemma same_pair (f : Frame w t c) {q p : ℕ} {r s : ℤ}
    (hq : 0 < q) (hp : 0 < p) (hqp : p ≤ q)
    (hl : -(q:ℤ) < 2*r+t) (hu : 2*r+t ≤ q)
    (hl' : -(p:ℤ) < 2*s+t) (hu' : 2*s+t ≤ p)
    (hd : (q:ℤ) ∣ form t c r) (hd' : (p:ℤ) ∣ form t c s)
    (hs : (q:ℤ)^2 < form t c r) (he : cls (J w q r) = cls (J w p s)) :
    q = p ∧ r = s := by
  have hb : (p:ℤ) ∣ form t c (bar t s) := by rwa [bar_form]
  have hi : 0 < Ideal.absNorm (J w q r) := by rwa [norm_J f hq hd]
  have hj : 0 < Ideal.absNorm (J w p (bar t s)) := by rwa [norm_J f hp hb]
  have hprod : cls (J w q r) * cls (J w p (bar t s)) = 1 := by
    rw [he,cls_bar f hp hd',mul_inv_cancel]
  obtain ⟨z,hz⟩ := (cls_mul hi hj).mp hprod
  have hzmem : z ∈ J w q r := by
    rw [← Ideal.span_singleton_le_iff_mem, ← hz]
    exact Ideal.mul_le_left
  obtain ⟨a,b,rfl⟩ := f.rep z
  have hn := congrArg Ideal.absNorm hz
  rw [map_mul,norm_J f hq hd,norm_J f hp hb,Ideal.absNorm_span_singleton,norm_elem f] at hn
  have hab := (jmem f hd _ _).mp hzmem
  have hb0 := strict_integer hq hl hu hs hab (by rw [← hn,pow_two]; exact Nat.mul_le_mul_left _ hqp)
  subst b
  simp at hn hab hz
  have ha : q ∣ a.natAbs := by
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hab)
  have ha0 : 0 < a.natAbs := by
    have hpos : 0 < q*p := by positivity
    rw [hn] at hpos
    by_contra! h
    have hz : a.natAbs = 0 := by omega
    rw [hz] at hpos
    simp at hpos
  have hqa := Nat.le_of_dvd ha0 ha
  have heq : p = q := by nlinarith only [hn,hqp,hq,hqa]
  subst p
  have hpr : Ideal.span {(a:𝓞 (QK k))} = Ideal.span {(q:𝓞 (QK k))} := by
    apply norm_eq_of_le
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨m,hm⟩ := hab
      exact ⟨m,by exact_mod_cast hm⟩
    · rw [norm_principal f,norm_principal_nat f,←hn,pow_two]
    · rw [norm_principal_nat f]; positivity
  have hne : J w q r ≠ 0 := by intro h; rw [h,map_zero] at hi; omega
  have hcancel := mul_left_cancel₀ hne ((hz.trans hpr).trans (j_bar f hq hd).symm)
  exact ⟨rfl,j_unique f hq hl hu hl' hu' hd hcancel⟩

private lemma lower_some (f : Frame w t c) {B : ℕ} (l : List (ℕ × ℤ)) (hn : l.Nodup)
    (hs : ∀ x ∈ l, x ∈ pairs t c B) (h : l.all (strict t c) = true) :
    l.length ≤ NumberField.classNumber (QK k) := by
  classical
  let g := fun x : ℕ × ℤ => cls (J w x.1 x.2)
  have hi : Set.InjOn g ↑l.toFinset := by
    rintro ⟨q,r⟩ hqr ⟨p,s⟩ hps he
    have hqr' := List.mem_toFinset.mp hqr
    have hps' := List.mem_toFinset.mp hps
    obtain ⟨hq,_,hl,hu,hd,_⟩ := pairs_mem.mp (hs _ hqr')
    obtain ⟨hp,_,hl',hu',hd',_⟩ := pairs_mem.mp (hs _ hps')
    have h1 : (q:ℤ)^2 < form t c r := of_decide_eq_true (List.all_eq_true.mp h _ hqr')
    have h2 : (p:ℤ)^2 < form t c s := of_decide_eq_true (List.all_eq_true.mp h _ hps')
    rcases le_total p q with heq|heq
    · exact Prod.mk.injEq _ _ _ _ |>.mpr (same_pair f hq hp heq hl hu hl' hu' hd hd' h1 he)
    · exact ((Prod.mk.injEq _ _ _ _).mpr (same_pair f hp hq heq hl' hu' hl hu hd' hd h2 he.symm)).symm
  change _ ≤ Fintype.card (ClassGroup (𝓞 (QK k)))
  rw [← List.toFinset_card_of_nodup hn, ← Finset.card_image_iff.mpr hi]
  exact Finset.card_le_univ _

private lemma lower (f : Frame w t c) {B : ℕ} (h : (pairs t c B).all (strict t c) = true) :
    (pairs t c B).length ≤ NumberField.classNumber (QK k) := by
  exact lower_some f (pairs t c B) (pairs_nodup t c B) (fun _ hx => hx) h
end IdealCalculation

private lemma exact_odd {k c B n : ℕ} (hsq : Squarefree k) (hc : k+1 = 4*c)
    (hB : 4*c < 3*(B+1)^2) (count : (pairs 1 c B).length = n)
    (hs : (pairs 1 c B).all (strict 1 c) = true) : OeisA38552.HasClassNumber k n := by
  have hp := Nat.pos_of_ne_zero hsq.ne_zero
  have hirr := polyK_irreducible k hp
  refine ⟨hirr,?_⟩
  have : Fact (Irreducible (polyK k)) := ⟨hirr⟩
  change NumberField.classNumber (QK k) = n
  rw [← count]
  exact Nat.le_antisymm (upper (odd_frame hsq hc) (by omega) hB) (lower (odd_frame hsq hc) hs)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
private lemma bounds_table :
    ∀ i : Fin 300, let k := i.val+301
      k%4 = 1 ∨ k%4 = 2 →
        (pairs 0 k 28).length ≤ 32 ∧ 6 ≤ ((pairs 0 k 28).filter (strict 0 k)).length := by decide

private lemma number_bound {k n : ℕ} (hlo : 300 < k) (hk : k ≤ 600)
    (hsq : Squarefree k) (h4 : k%4 ≠ 3)
    (hclass : OeisA38552.HasClassNumber k n) : 6 ≤ n ∧ n ≤ 32 := by
  obtain ⟨hirr, he⟩ := hclass
  have : Fact (Irreducible (polyK k)) := ⟨hirr⟩
  change NumberField.classNumber (QK k) = n at he
  have h0 := Nat.squarefree_iff_prime_squarefree.mp hsq 2 (by decide)
  have f := even_frame hsq h4
  have hu : n ≤ (pairs 0 k 28).length := by
    rw [←he]
    exact upper f (by omega) (by norm_num;omega)
  have hl : ((pairs 0 k 28).filter (strict 0 k)).length ≤ n := by
    rw [←he]
    apply lower_some f (B:=28)
    · exact (pairs_nodup 0 k 28).filter _
    · intro x hx
      exact (List.mem_filter.mp hx).1
    · exact List.all_eq_true.mpr (fun x hx => (List.mem_filter.mp hx).2)
  have hr : k%4=1 ∨ k%4=2 := by omega
  have hut := bounds_table ⟨k-301,by omega⟩
  change (k-301+301)%4 = 1 ∨ (k-301+301)%4 = 2 →
    (pairs 0 (k-301+301) 28).length ≤ 32 ∧
    6 ≤ ((pairs 0 (k-301+301) 28).filter (strict 0 (k-301+301))).length at hut
  rw [Nat.sub_add_cancel (by omega : 301 ≤ k)] at hut
  exact ⟨(hut hr).2.trans hl, hu.trans (hut hr).1⟩

end OMA.P_OeisA38552_mod_24_of_isA038552_R1_H1_R1_H2_R1_H1

open OMA.P_OeisA38552_mod_24_of_isA038552_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA38552_mod_24_of_isA038552_R1_H1_R1_H2_R1.H1 := by
  intro k n hlo hk hsq hclass h4 hp
  obtain ⟨hn, hu⟩ := number_bound hlo hk hsq h4 hclass
  have hc : n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨
      n = 20 ∨ n = 22 ∨ n = 24 ∨ n = 26 ∨ n = 28 ∨ n = 30 ∨ n = 32 := by
    rcases hp with ⟨i,hi⟩|hl <;> omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hm : Squarefree 707 :=
      (Nat.squarefree_mul (m:=7) (n:=101) (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree,
      (by norm_num : Nat.Prime 101).squarefree⟩
    exact ⟨707, by omega, hm, exact_odd (c:=177) (B:=15) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 915 :=
      (Nat.squarefree_mul (m:=3) (n:=305) (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree,
      (Nat.squarefree_mul (m:=5) (n:=61) (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 61).squarefree⟩⟩
    exact ⟨915, by omega, hm, exact_odd (c:=229) (B:=17) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 611 :=
      (Nat.squarefree_mul (m:=13) (n:=47) (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree,
      (by norm_num : Nat.Prime 47).squarefree⟩
    exact ⟨611, by omega, hm, exact_odd (c:=153) (B:=14) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 655 :=
      (Nat.squarefree_mul (m:=5) (n:=131) (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 131).squarefree⟩
    exact ⟨655, by omega, hm, exact_odd (c:=164) (B:=14) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 807 :=
      (Nat.squarefree_mul (m:=3) (n:=269) (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 269).squarefree⟩
    exact ⟨807, by omega, hm, exact_odd (c:=202) (B:=16) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 895 :=
      (Nat.squarefree_mul (m:=5) (n:=179) (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 179).squarefree⟩
    exact ⟨895, by omega, hm, exact_odd (c:=224) (B:=17) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 679 :=
      (Nat.squarefree_mul (m:=7) (n:=97) (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree,
      (by norm_num : Nat.Prime 97).squarefree⟩
    exact ⟨679, by omega, hm, exact_odd (c:=170) (B:=15) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 1263 :=
      (Nat.squarefree_mul (m:=3) (n:=421) (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 421).squarefree⟩
    exact ⟨1263, by omega, hm, exact_odd (c:=316) (B:=20) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 623 :=
      (Nat.squarefree_mul (m:=7) (n:=89) (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree,
      (by norm_num : Nat.Prime 89).squarefree⟩
    exact ⟨623, by omega, hm, exact_odd (c:=156) (B:=14) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 695 :=
      (Nat.squarefree_mul (m:=5) (n:=139) (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 139).squarefree⟩
    exact ⟨695, by omega, hm, exact_odd (c:=174) (B:=15) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 951 :=
      (Nat.squarefree_mul (m:=3) (n:=317) (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 317).squarefree⟩
    exact ⟨951, by omega, hm, exact_odd (c:=238) (B:=17) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 831 :=
      (Nat.squarefree_mul (m:=3) (n:=277) (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 277).squarefree⟩
    exact ⟨831, by omega, hm, exact_odd (c:=208) (B:=16) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 671 :=
      (Nat.squarefree_mul (m:=11) (n:=61) (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree,
      (by norm_num : Nat.Prime 61).squarefree⟩
    exact ⟨671, by omega, hm, exact_odd (c:=168) (B:=14) hm rfl (by decide) (by decide) (by decide)⟩
  · have hm : Squarefree 791 :=
      (Nat.squarefree_mul (m:=7) (n:=113) (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree,
      (by norm_num : Nat.Prime 113).squarefree⟩
    exact ⟨791, by omega, hm, exact_odd (c:=198) (B:=16) hm rfl (by decide) (by decide) (by decide)⟩
