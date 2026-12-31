import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Kummer 5-Selmer exact sequence bound for rational elliptic curves

Proves `OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1.H1`:
for every `E : RatEllipticCurve`,

  `Nat.card (E(Q)/5E(Q)) * Nat.card (Sha(E)[5]) <= Nat.card (Sel_5(E))`.

In fact equality holds unconditionally (even without assuming finiteness), via the short exact
sequence `0 -> E(Q)/5E(Q) -> Sel_5(E) -> Sha(E)[5] -> 0` established directly at the level of
continuous 1-cocycles using surjectivity of `[5]` on `E(Qbar)` (from `OMA_B6_H1` via Ward elliptic
nets) and the inhomogeneous 1-cocycle bridge to `continuousCohomology 1`.
-/

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H1

namespace OMA_B6_H1

/-
# Surjectivity and finite torsion of multiplication by a prime `p` on `E(ℚ̄)`

Elementary self-contained proof that for any elliptic curve `E` over `ℚ` (in fact, over any
algebraically closed field `Ω` of characteristic `0`) and any prime `p`, the multiplication-by-`p`
map on `E(Ω)` is surjective and its kernel `E[p](Ω)` is finite.

The proof uses Mathlib's division polynomials `ψ n`, `ΨSq n`, `Φ n`, proves Ward's elliptic net
identity in `W.CoordinateRing` by strong induction from `ψ_odd` and `ψ_even`, specializes it at
every affine point `P`, establishes the explicit `nsmul_coords` formulas up to the first zero of
`ψ_n(P)`, proves the exact divisibility criterion `ψ_m(P) = 0 ↔ d ∣ m`, and deduces both
coprimality of `Φ_p` and `ΨSq_p` at every point (giving surjectivity of `[p]`) and the root
characterization `p • P = 0 ↔ ΨSq_p(x(P)) = 0` (giving finiteness of `E[p]`).
-/

open Polynomial WeierstrassCurve
open scoped Polynomial Polynomial.Bivariate

namespace B6R1H1

section WardIdentity

variable {Ω : Type*} [Field Ω]

private noncomputable def divU (W : WeierstrassCurve.Affine Ω) (n : ℤ) : W.CoordinateRing :=
  WeierstrassCurve.Affine.CoordinateRing.mk W (W.ψ n)

private lemma divU_zero (W : WeierstrassCurve.Affine Ω) : divU W 0 = 0 := by
  simp [divU]

private lemma divU_one (W : WeierstrassCurve.Affine Ω) : divU W 1 = 1 := by
  simp [divU]

private lemma divU_neg (W : WeierstrassCurve.Affine Ω) (n : ℤ) : divU W (-n) = -divU W n := by
  simp [divU]

private lemma divU_odd (W : WeierstrassCurve.Affine Ω) (m : ℤ) :
    divU W (2 * m + 1) =
      divU W (m + 2) * divU W m ^ 3 - divU W (m - 1) * divU W (m + 1) ^ 3 := by
  simp only [divU, W.ψ_odd, map_sub, map_mul, map_pow]

private lemma divU_even (W : WeierstrassCurve.Affine Ω) (m : ℤ) :
    divU W (2 * m) * divU W 2 =
      divU W (m - 1) ^ 2 * divU W m * divU W (m + 2) -
        divU W (m - 2) * divU W m * divU W (m + 1) ^ 2 := by
  have h := congr_arg (WeierstrassCurve.Affine.CoordinateRing.mk W) (W.ψ_even m)
  simpa only [divU, W.ψ_two, map_sub, map_mul, map_pow] using h

private lemma divU_two_ne_zero [CharZero Ω] (W : WeierstrassCurve.Affine Ω) : divU W 2 ≠ 0 := by
  intro h
  have hsq : divU W 2 ^ 2 =
      WeierstrassCurve.Affine.CoordinateRing.mk W (C (W.ΨSq 2)) := by
    rw [divU, WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  rw [h, zero_pow (by norm_num)] at hsq
  have h0 : W.ΨSq 2 • (1 : W.CoordinateRing) +
      (0 : Polynomial Ω) • WeierstrassCurve.Affine.CoordinateRing.mk W Y = 0 := by
    rw [WeierstrassCurve.Affine.CoordinateRing.smul, mul_one, zero_smul, add_zero]
    exact hsq.symm
  have hΨ : W.ΨSq 2 = 0 := (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero h0).1
  exact W.ΨSq_ne_zero (by norm_num : ((2 : ℤ) : Ω) ≠ 0) hΨ

private lemma divU_ward_nat [CharZero Ω] (W : WeierstrassCurve.Affine Ω) :
    ∀ s m n : ℕ, m + n = s → n ≤ m →
      divU W ((m : ℤ) + n) * divU W ((m : ℤ) - n) =
        divU W ((m : ℤ) + 1) * divU W ((m : ℤ) - 1) * divU W n ^ 2 -
          divU W ((n : ℤ) + 1) * divU W ((n : ℤ) - 1) * divU W m ^ 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m n hsum hnm
    have h0 := divU_zero W
    have h1 := divU_one W
    have hm1 : divU W (-1) = -1 := by rw [divU_neg, h1]
    by_cases hn0 : n = 0
    · subst hn0; simp [h0, h1, hm1]; ring
    by_cases hn1 : n = 1
    · subst hn1; simp [h0, h1]
    by_cases hmn : m = n
    · subst hmn; simp [h0]
    by_cases hdiff1 : m = n + 1
    · subst hdiff1
      have hodd := divU_odd W (n : ℤ)
      have ha1 : ((n + 1 : ℕ) : ℤ) + (n : ℤ) = 2 * (n : ℤ) + 1 := by push_cast; ring
      have ha2 : ((n + 1 : ℕ) : ℤ) - (n : ℤ) = 1 := by push_cast; ring
      have ha3 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
      have ha4 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      have ha5 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [ha1, ha2, ha3, ha4, ha5, h1, hodd]
      ring
    by_cases hdiff2 : m = n + 2
    · subst hdiff2
      have heven := divU_even W ((n : ℤ) + 1)
      have hc1 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      have hc2 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have hc3 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      have hc4 : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      rw [hc1, hc2, hc3, hc4] at heven
      have ha1 : ((n + 2 : ℕ) : ℤ) + (n : ℤ) = 2 * ((n : ℤ) + 1) := by push_cast; ring
      have ha2 : ((n + 2 : ℕ) : ℤ) - (n : ℤ) = 2 := by push_cast; ring
      have ha3 : ((n + 2 : ℕ) : ℤ) + 1 = (n : ℤ) + 3 := by push_cast; ring
      have ha4 : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by push_cast; ring
      have ha5 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      rw [ha1, ha2, ha3, ha4, ha5, heven]
      ring
    -- Now n ≥ 2 and m ≥ n + 3
    have hn2 : 2 ≤ n := by omega
    have hmdiff : n + 3 ≤ m := by omega
    -- Case 1: m + n is odd
    by_cases hpar : Odd (m + n)
    · obtain ⟨k, hk⟩ := hpar
      have hdiff_odd : Odd (m - n) := by
        obtain ⟨t, ht⟩ : ∃ t, m - n = 2 * t + 1 := ⟨(m - n) / 2, by omega⟩
        exact ⟨t, ht⟩
      obtain ⟨t, ht⟩ := hdiff_odd
      have ht1 : 1 ≤ t := by omega
      have hkt : t + 2 ≤ k := by omega
      have hE_pq : divU W ((k : ℤ) + 1 + k) * divU W ((k : ℤ) + 1 - k) =
          divU W ((k : ℤ) + 2) * divU W k * divU W k ^ 2 -
            divU W ((k : ℤ) + 1) * divU W ((k : ℤ) - 1) * divU W ((k : ℤ) + 1) ^ 2 := by
        have := divU_odd W (k : ℤ)
        have e1 : (k : ℤ) + 1 + k = 2 * k + 1 := by ring
        have e2 : (k : ℤ) + 1 - k = 1 := by ring
        rw [e1, e2, h1, this]; ring
      have hE_rs : divU W ((t : ℤ) + 1 + t) * divU W ((t : ℤ) + 1 - t) =
          divU W ((t : ℤ) + 2) * divU W t * divU W t ^ 2 -
            divU W ((t : ℤ) + 1) * divU W ((t : ℤ) - 1) * divU W ((t : ℤ) + 1) ^ 2 := by
        have := divU_odd W (t : ℤ)
        have e1 : (t : ℤ) + 1 + t = 2 * t + 1 := by ring
        have e2 : (t : ℤ) + 1 - t = 1 := by ring
        rw [e1, e2, h1, this]; ring
      have hE_pr := ih ((k + 1) + (t + 1)) (by omega) (k + 1) (t + 1) rfl (by omega)
      have hE_qs := ih (k + t) (by omega) k t rfl (by omega)
      have hE_ps := ih ((k + 1) + t) (by omega) (k + 1) t rfl (by omega)
      have hE_qr := ih (k + (t + 1)) (by omega) k (t + 1) rfl (by omega)
      push_cast at hE_pr hE_qs hE_ps hE_qr
      have e_add : (m : ℤ) + (n : ℤ) = (k : ℤ) + 1 + k := by omega
      have e_sub : (m : ℤ) - (n : ℤ) = (t : ℤ) + 1 + t := by omega
      have e_mp1 : (m : ℤ) + 1 = (k : ℤ) + 1 + ((t : ℤ) + 1) := by omega
      have e_mm1 : (m : ℤ) - 1 = (k : ℤ) + (t : ℤ) := by omega
      have e_np1 : (n : ℤ) + 1 = (k : ℤ) + 1 - (t : ℤ) := by omega
      have e_nm1 : (n : ℤ) - 1 = (k : ℤ) - ((t : ℤ) + 1) := by omega
      have e_n1 : (n : ℤ) = (k : ℤ) + 1 - ((t : ℤ) + 1) := by omega
      have e_n2 : (n : ℤ) = (k : ℤ) - (t : ℤ) := by omega
      have e_m1 : (m : ℤ) = (k : ℤ) + 1 + (t : ℤ) := by omega
      have e_m2 : (m : ℤ) = (k : ℤ) + ((t : ℤ) + 1) := by omega
      have e_k1 : (k : ℤ) + 1 - k = 1 := by ring
      have e_t1 : (t : ℤ) + 1 - t = 1 := by ring
      have e_k2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      have e_k0 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      have e_t2 : (t : ℤ) + 1 + 1 = (t : ℤ) + 2 := by ring
      have e_t0 : (t : ℤ) + 1 - 1 = (t : ℤ) := by ring
      rw [e_k1, h1, mul_one] at hE_pq
      rw [e_t1, h1, mul_one] at hE_rs
      rw [e_k2, e_k0, e_t2, e_t0] at hE_pr
      rw [e_k2, e_k0] at hE_ps
      rw [e_t2, e_t0] at hE_qr
      rw [e_add, e_sub, e_mp1, e_mm1, e_np1, e_nm1]
      have hLHS_pr : divU W ((k : ℤ) + 1 + ((t : ℤ) + 1)) * divU W ((k : ℤ) + (t : ℤ)) *
          divU W (n : ℤ) ^ 2 =
          (divU W ((k : ℤ) + 1 + ((t : ℤ) + 1)) * divU W ((k : ℤ) + 1 - ((t : ℤ) + 1))) *
          (divU W ((k : ℤ) + (t : ℤ)) * divU W ((k : ℤ) - (t : ℤ))) := by
        rw [← e_n1, ← e_n2]; ring
      have hLHS_ps : divU W ((k : ℤ) + 1 - (t : ℤ)) * divU W ((k : ℤ) - ((t : ℤ) + 1)) *
          divU W (m : ℤ) ^ 2 =
          (divU W ((k : ℤ) + 1 + (t : ℤ)) * divU W ((k : ℤ) + 1 - (t : ℤ))) *
          (divU W ((k : ℤ) + ((t : ℤ) + 1)) * divU W ((k : ℤ) - ((t : ℤ) + 1))) := by
        rw [← e_m1, ← e_m2]; ring
      rw [hLHS_pr, hLHS_ps, hE_pq, hE_rs, hE_pr, hE_qs, hE_ps, hE_qr]
      ring
    -- Case 2: m + n is even
    · have hmn_even : Even (m + n) := Nat.not_odd_iff_even.mp hpar
      obtain ⟨k, hk⟩ := hmn_even
      have hu2_sq : divU W 2 ^ 2 ≠ 0 := pow_ne_zero 2 (divU_two_ne_zero W)
      by_cases hn_eq2 : n = 2
      · -- Subcase 2a: n = 2, m = 2 * j with j ≥ 3
        subst hn_eq2
        obtain ⟨j, hj⟩ : ∃ j, m = 2 * j := ⟨k - 1, by omega⟩
        subst hj
        have hj3 : 3 ≤ j := by omega
        apply mul_right_cancel₀ hu2_sq
        have he_jp1 := divU_even W ((j : ℤ) + 1)
        have he_jm1 := divU_even W ((j : ℤ) - 1)
        have he_j := divU_even W (j : ℤ)
        have ho_j := divU_odd W (j : ℤ)
        have ho_jm1 := divU_odd W ((j : ℤ) - 1)
        have hE_jp1 := ih ((j + 1) + 2) (by omega) (j + 1) 2 rfl (by omega)
        have hE_j := ih (j + 2) (by omega) j 2 rfl (by omega)
        have hE_jm1 := ih ((j - 1) + 2) (by omega) (j - 1) 2 rfl (by omega)
        push_cast at hE_jp1 hE_j hE_jm1
        have hjm1_z : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [hjm1_z] at hE_jm1
        have ea1 : ((2 * j : ℕ) : ℤ) + 2 = 2 * ((j : ℤ) + 1) := by push_cast; ring
        have ea2 : ((2 * j : ℕ) : ℤ) - 2 = 2 * ((j : ℤ) - 1) := by push_cast; ring
        have ea3 : ((2 * j : ℕ) : ℤ) + 1 = 2 * (j : ℤ) + 1 := by push_cast; ring
        have ea4 : ((2 * j : ℕ) : ℤ) - 1 = 2 * ((j : ℤ) - 1) + 1 := by push_cast; ring
        have ea5 : ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) := by push_cast; ring
        have eb1 : ((2 : ℕ) : ℤ) = 2 := rfl
        have eb2 : (2 : ℤ) + 1 = 3 := rfl
        have eb3 : (2 : ℤ) - 1 = 1 := rfl
        have ec1 : (j : ℤ) + 1 + 2 = (j : ℤ) + 3 := by ring
        have ec2 : (j : ℤ) + 1 - 2 = (j : ℤ) - 1 := by ring
        have ec3 : (j : ℤ) + 1 + 1 = (j : ℤ) + 2 := by ring
        have ec4 : (j : ℤ) + 1 - 1 = (j : ℤ) := by ring
        have ec5 : (j : ℤ) - 1 + 2 = (j : ℤ) + 1 := by ring
        have ec6 : (j : ℤ) - 1 - 2 = (j : ℤ) - 3 := by ring
        have ec7 : (j : ℤ) - 1 + 1 = (j : ℤ) := by ring
        have ec8 : (j : ℤ) - 1 - 1 = (j : ℤ) - 2 := by ring
        rw [ec1, ec2, ec3, ec4, h1] at hE_jp1
        rw [h1] at hE_j
        rw [ec5, ec6, ec7, ec8, h1] at hE_jm1
        rw [ec1, ec2, ec4, ec3] at he_jp1
        rw [ec5, ec6, ec7, ec8] at he_jm1
        rw [ec5, ec7, ec8] at ho_jm1
        rw [eb1, ea1, ea2, ea3, ea4, ea5, eb2, eb3, h1]
        have hLHS_eq : divU W (2 * ((j : ℤ) + 1)) * divU W (2 * ((j : ℤ) - 1)) * divU W 2 ^ 2 =
            (divU W (2 * ((j : ℤ) + 1)) * divU W 2) * (divU W (2 * ((j : ℤ) - 1)) * divU W 2) := by
          ring
        have hRHS_eq : (divU W (2 * (j : ℤ) + 1) * divU W (2 * ((j : ℤ) - 1) + 1) * divU W 2 ^ 2 -
            divU W 3 * 1 * divU W (2 * (j : ℤ)) ^ 2) * divU W 2 ^ 2 =
            divU W (2 * (j : ℤ) + 1) * divU W (2 * ((j : ℤ) - 1) + 1) * divU W 2 ^ 4 -
              divU W 3 * (divU W (2 * (j : ℤ)) * divU W 2) ^ 2 := by
          ring
        rw [hLHS_eq, hRHS_eq, he_jp1, he_jm1, he_j, ho_j, ho_jm1]
        have hstep1 :
            (divU W (j : ℤ) ^ 2 * divU W ((j : ℤ) + 1) * divU W ((j : ℤ) + 3) -
              divU W ((j : ℤ) - 1) * divU W ((j : ℤ) + 1) * divU W ((j : ℤ) + 2) ^ 2) *
            (divU W ((j : ℤ) - 2) ^ 2 * divU W ((j : ℤ) - 1) * divU W ((j : ℤ) + 1) -
              divU W ((j : ℤ) - 3) * divU W ((j : ℤ) - 1) * divU W (j : ℤ) ^ 2) =
            (divU W (j : ℤ) ^ 2 * (divU W ((j : ℤ) + 3) * divU W ((j : ℤ) - 1)) -
              divU W ((j : ℤ) - 1) ^ 2 * divU W ((j : ℤ) + 2) ^ 2) *
            (divU W ((j : ℤ) - 2) ^ 2 * divU W ((j : ℤ) + 1) ^ 2 -
              divU W (j : ℤ) ^ 2 * (divU W ((j : ℤ) + 1) * divU W ((j : ℤ) - 3))) := by ring
        rw [hstep1, hE_jp1, hE_jm1]
        linear_combination
          (divU W (j : ℤ) ^ 3 * divU W 2 ^ 2 *
              (divU W ((j : ℤ) + 2) * divU W ((j : ℤ) - 1) ^ 2 +
                divU W ((j : ℤ) - 2) * divU W ((j : ℤ) + 1) ^ 2) -
            (divU W ((j : ℤ) + 1) * divU W ((j : ℤ) - 1)) ^ 2 *
              (divU W ((j : ℤ) + 2) * divU W ((j : ℤ) - 2) +
                divU W ((j : ℤ) + 1) * divU W ((j : ℤ) - 1) * divU W 2 ^ 2 +
                divU W 3 * divU W (j : ℤ) ^ 2)) * hE_j
      · -- Subcase 2b: n ≥ 3, m + n = 2 * k, m - n = 2 * t, t ≥ 2
        have hn3 : 3 ≤ n := by omega
        obtain ⟨t, ht⟩ : ∃ t, m - n = 2 * t := ⟨k - n, by omega⟩
        have ht2 : 2 ≤ t := by omega
        have hkt : t + 3 ≤ k := by omega
        apply mul_right_cancel₀ hu2_sq
        have he_k := divU_even W (k : ℤ)
        have he_t := divU_even W (t : ℤ)
        have hE_pr := ih ((k + 1) + (t + 1)) (by omega) (k + 1) (t + 1) rfl (by omega)
        have hE_qs := ih ((k - 1) + (t - 1)) (by omega) (k - 1) (t - 1) rfl (by omega)
        have hE_ps := ih ((k + 1) + (t - 1)) (by omega) (k + 1) (t - 1) rfl (by omega)
        have hE_qr := ih ((k - 1) + (t + 1)) (by omega) (k - 1) (t + 1) rfl (by omega)
        have hE_m2 := ih (m + 2) (by omega) m 2 rfl (by omega)
        have hE_n2 := ih (n + 2) (by omega) n 2 rfl (by omega)
        push_cast at hE_pr hE_qs hE_ps hE_qr hE_m2 hE_n2
        have hkm1_z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have htm1_z : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
        rw [hkm1_z, htm1_z] at hE_qs
        rw [htm1_z] at hE_ps
        rw [hkm1_z] at hE_qr
        have e_add : (m : ℤ) + (n : ℤ) = 2 * (k : ℤ) := by omega
        have e_sub : (m : ℤ) - (n : ℤ) = 2 * (t : ℤ) := by omega
        have e_pr_a : (k : ℤ) + 1 + ((t : ℤ) + 1) = (m : ℤ) + 2 := by omega
        have e_pr_s : (k : ℤ) + 1 - ((t : ℤ) + 1) = (n : ℤ) := by omega
        have e_qs_a : (k : ℤ) - 1 + ((t : ℤ) - 1) = (m : ℤ) - 2 := by omega
        have e_qs_s : (k : ℤ) - 1 - ((t : ℤ) - 1) = (n : ℤ) := by omega
        have e_ps_a : (k : ℤ) + 1 + ((t : ℤ) - 1) = (m : ℤ) := by omega
        have e_ps_s : (k : ℤ) + 1 - ((t : ℤ) - 1) = (n : ℤ) + 2 := by omega
        have e_qr_a : (k : ℤ) - 1 + ((t : ℤ) + 1) = (m : ℤ) := by omega
        have e_qr_s : (k : ℤ) - 1 - ((t : ℤ) + 1) = (n : ℤ) - 2 := by omega
        have e_k2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
        have e_k0 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
        have e_k0' : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
        have e_km2 : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
        have e_t2 : (t : ℤ) + 1 + 1 = (t : ℤ) + 2 := by ring
        have e_t0 : (t : ℤ) + 1 - 1 = (t : ℤ) := by ring
        have e_t0' : (t : ℤ) - 1 + 1 = (t : ℤ) := by ring
        have e_tm2 : (t : ℤ) - 1 - 1 = (t : ℤ) - 2 := by ring
        rw [e_pr_a, e_pr_s, e_k2, e_k0, e_t2, e_t0] at hE_pr
        rw [e_qs_a, e_qs_s, e_k0', e_km2, e_t0', e_tm2] at hE_qs
        rw [e_ps_a, e_ps_s, e_k2, e_k0, e_t0', e_tm2] at hE_ps
        rw [e_qr_a, e_qr_s, e_k0', e_km2, e_t2, e_t0] at hE_qr
        rw [h1] at hE_m2 hE_n2
        have hplucker :
            (divU W (2 * (k : ℤ)) * divU W 2) * (divU W (2 * (t : ℤ)) * divU W 2) =
              (divU W ((m : ℤ) + 2) * divU W (n : ℤ)) * (divU W ((m : ℤ) - 2) * divU W (n : ℤ)) -
              (divU W (m : ℤ) * divU W ((n : ℤ) + 2)) * (divU W (m : ℤ) * divU W ((n : ℤ) - 2)) := by
          rw [he_k, he_t, hE_pr, hE_qs, hE_ps, hE_qr]
          ring
        rw [e_add, e_sub]
        have hstep : divU W (2 * (k : ℤ)) * divU W (2 * (t : ℤ)) * divU W 2 ^ 2 =
            (divU W (2 * (k : ℤ)) * divU W 2) * (divU W (2 * (t : ℤ)) * divU W 2) := by ring
        rw [hstep, hplucker]
        linear_combination
          divU W (n : ℤ) ^ 2 * hE_m2 - divU W (m : ℤ) ^ 2 * hE_n2

private lemma divU_ward [CharZero Ω] (W : WeierstrassCurve.Affine Ω) (m n : ℤ) :
    divU W (m + n) * divU W (m - n) =
      divU W (m + 1) * divU W (m - 1) * divU W n ^ 2 -
        divU W (n + 1) * divU W (n - 1) * divU W m ^ 2 := by
  suffices hnonneg : ∀ a b : ℕ,
      divU W ((a : ℤ) + b) * divU W ((a : ℤ) - b) =
        divU W ((a : ℤ) + 1) * divU W ((a : ℤ) - 1) * divU W b ^ 2 -
          divU W ((b : ℤ) + 1) * divU W ((b : ℤ) - 1) * divU W a ^ 2 by
    have hsign : ∀ x y : ℤ,
        (divU W (x + y) * divU W (x - y) =
          divU W (x + 1) * divU W (x - 1) * divU W y ^ 2 -
            divU W (y + 1) * divU W (y - 1) * divU W x ^ 2) →
        (divU W (-x + y) * divU W (-x - y) =
          divU W (-x + 1) * divU W (-x - 1) * divU W y ^ 2 -
            divU W (y + 1) * divU W (y - 1) * divU W (-x) ^ 2) := by
      intro x y h
      have e1 : -x + y = -(x - y) := by ring
      have e2 : -x - y = -(x + y) := by ring
      have e3 : -x + 1 = -(x - 1) := by ring
      have e4 : -x - 1 = -(x + 1) := by ring
      rw [e1, e2, e3, e4, divU_neg, divU_neg, divU_neg, divU_neg, divU_neg]
      linear_combination h
    have hsignR : ∀ x y : ℤ,
        (divU W (x + y) * divU W (x - y) =
          divU W (x + 1) * divU W (x - 1) * divU W y ^ 2 -
            divU W (y + 1) * divU W (y - 1) * divU W x ^ 2) →
        (divU W (x + -y) * divU W (x - -y) =
          divU W (x + 1) * divU W (x - 1) * divU W (-y) ^ 2 -
            divU W (-y + 1) * divU W (-y - 1) * divU W x ^ 2) := by
      intro x y h
      have e1 : x + -y = x - y := by ring
      have e2 : x - -y = x + y := by ring
      have e3 : -y + 1 = -(y - 1) := by ring
      have e4 : -y - 1 = -(y + 1) := by ring
      rw [e1, e2, e3, e4, divU_neg, divU_neg, divU_neg]
      linear_combination h
    rcases Int.natAbs_eq m with hm | hm <;> rcases Int.natAbs_eq n with hn | hn
    · rw [hm, hn]; exact hnonneg m.natAbs n.natAbs
    · rw [hm, hn]; exact hsignR (m.natAbs : ℤ) (n.natAbs : ℤ) (hnonneg m.natAbs n.natAbs)
    · rw [hm, hn]; exact hsign (m.natAbs : ℤ) (n.natAbs : ℤ) (hnonneg m.natAbs n.natAbs)
    · rw [hm, hn]
      exact hsignR (-(m.natAbs : ℤ)) (n.natAbs : ℤ)
        (hsign (m.natAbs : ℤ) (n.natAbs : ℤ) (hnonneg m.natAbs n.natAbs))
  intro a b
  rcases le_total b a with hba | hab
  · exact divU_ward_nat W (a + b) a b rfl hba
  · have h := divU_ward_nat W (b + a) b a rfl hab
    have e1 : (a : ℤ) + (b : ℤ) = (b : ℤ) + (a : ℤ) := by ring
    have e2 : (a : ℤ) - (b : ℤ) = -((b : ℤ) - (a : ℤ)) := by ring
    rw [e1, e2, divU_neg]
    linear_combination -h

end WardIdentity

section EvalAtPoint

variable {Ω : Type*} [Field Ω]

private lemma eval₂_evalRingHom_eq_evalEval (x y : Ω) (f : Polynomial (Polynomial Ω)) :
    f.eval₂ (Polynomial.evalRingHom x) y = f.evalEval x y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval₂_add, Polynomial.evalEval_add, hp, hq]
  | monomial n p =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, Polynomial.eval_monomial,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]

private noncomputable def evalPoint (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) : W.CoordinateRing →+* Ω :=
  AdjoinRoot.lift (Polynomial.evalRingHom x) y (by
    rw [eval₂_evalRingHom_eq_evalEval]
    exact hEq)

private lemma evalPoint_mk (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (f : Polynomial (Polynomial Ω)) :
    evalPoint W hEq (WeierstrassCurve.Affine.CoordinateRing.mk W f) = f.evalEval x y := by
  rw [evalPoint, AdjoinRoot.lift_mk, eval₂_evalRingHom_eq_evalEval]

private lemma evalEval_ψ_ward [CharZero Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (m n : ℤ) :
    (W.ψ (m + n)).evalEval x y * (W.ψ (m - n)).evalEval x y =
      (W.ψ (m + 1)).evalEval x y * (W.ψ (m - 1)).evalEval x y * (W.ψ n).evalEval x y ^ 2 -
        (W.ψ (n + 1)).evalEval x y * (W.ψ (n - 1)).evalEval x y * (W.ψ m).evalEval x y ^ 2 := by
  have h := congr_arg (evalPoint W hEq) (divU_ward W m n)
  simpa only [divU, map_sub, map_mul, map_pow, evalPoint_mk] using h

private lemma evalEval_ψ_sq (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (n : ℤ) :
    (W.ψ n).evalEval x y ^ 2 = (W.ΨSq n).eval x := by
  have h : divU W n ^ 2 = WeierstrassCurve.Affine.CoordinateRing.mk W (C (W.ΨSq n)) := by
    rw [divU, WeierstrassCurve.Affine.CoordinateRing.mk_ψ,
      WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq]
  have h' := congr_arg (evalPoint W hEq) h
  simpa only [divU, map_pow, evalPoint_mk, Polynomial.evalEval_C] using h'

private lemma evalEval_Φ (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (n : ℤ) :
    x * (W.ψ n).evalEval x y ^ 2 -
        (W.ψ (n + 1)).evalEval x y * (W.ψ (n - 1)).evalEval x y =
      (W.Φ n).eval x := by
  have h := congr_arg (evalPoint W hEq) (WeierstrassCurve.Affine.CoordinateRing.mk_φ (W := W) n)
  simp only [evalPoint_mk, WeierstrassCurve.φ, Polynomial.evalEval_sub, Polynomial.evalEval_mul,
    Polynomial.evalEval_pow, Polynomial.evalEval_C, Polynomial.eval_X] at h
  exact h

private lemma evalEval_ψ_eq_Ψ (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (n : ℤ) :
    (W.ψ n).evalEval x y = (W.Ψ n).evalEval x y := by
  have h := congr_arg (evalPoint W hEq) (WeierstrassCurve.Affine.CoordinateRing.mk_ψ (W := W) n)
  simpa only [evalPoint_mk] using h

private lemma evalEval_ψ_two (W : WeierstrassCurve.Affine Ω) (x y : Ω) :
    (W.ψ 2).evalEval x y = 2 * y + W.a₁ * x + W.a₃ := by
  rw [W.ψ_two, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]

private lemma evalEval_ψ_three (W : WeierstrassCurve.Affine Ω) (x y : Ω) :
    (W.ψ 3).evalEval x y =
      3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  rw [W.ψ_three, Polynomial.evalEval_C, WeierstrassCurve.Ψ₃]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]

private lemma evalEval_ψ_four (W : WeierstrassCurve.Affine Ω) (x y : Ω) :
    (W.ψ 4).evalEval x y = (2 * y + W.a₁ * x + W.a₃) *
      (2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 +
        10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2)) := by
  rw [W.ψ_four, Polynomial.evalEval_mul, Polynomial.evalEval_C,
    WeierstrassCurve.preΨ₄, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]
  simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

private lemma evalEval_ψ_even_zero (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (hw2 : (W.ψ 2).evalEval x y = 0) {n : ℤ} (hn : Even n) :
    (W.ψ n).evalEval x y = 0 := by
  rw [evalEval_ψ_eq_Ψ W hEq n, WeierstrassCurve.Ψ, if_pos hn, Polynomial.evalEval_mul,
    ← W.ψ_two, hw2, mul_zero]

private lemma evalEval_ψ_three_of_two_eq_zero [CharZero Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hEq : W.Equation x y) (hw2 : (W.ψ 2).evalEval x y = 0) :
    (W.ψ 3).evalEval x y = -(W.polynomialX.evalEval x y) ^ 2 := by
  rw [evalEval_ψ_three, WeierstrassCurve.Affine.evalEval_polynomialX]
  rw [evalEval_ψ_two] at hw2
  have hEq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have h4 : 4 * (3 * x ^ 4 + (W.a₁ ^ 2 + 4 * W.a₂) * x ^ 3 +
      3 * (2 * W.a₄ + W.a₁ * W.a₃) * x ^ 2 + 3 * (W.a₃ ^ 2 + 4 * W.a₆) * x +
      (W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2)) =
      4 * -(W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 := by
    linear_combination
      -(48 * x + 4 * W.a₁ ^ 2 + 16 * W.a₂) * hEq' +
      ((12 * x + W.a₁ ^ 2 + 4 * W.a₂) * (2 * y + W.a₁ * x + W.a₃) +
        W.a₁ * (2 * W.a₁ * y - W.a₁ ^ 2 * x - W.a₁ * W.a₃ -
          4 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄))) * hw2
  exact mul_left_cancel₀ (by norm_num : (4 : Ω) ≠ 0) h4

private lemma nsmul_coords [CharZero Ω] [DecidableEq Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hns : W.Nonsingular x y) :
    let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
    ∀ n : ℕ, 1 ≤ n →
      (∀ i : ℕ, 1 ≤ i → i ≤ n → (W.ψ i).evalEval x y ≠ 0) →
      ∃ (xn yn : Ω) (hnsn : W.Nonsingular xn yn),
        n • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
        xn = x - ((W.ψ ((n : ℤ) + 1)).evalEval x y * (W.ψ ((n : ℤ) - 1)).evalEval x y) /
          (W.ψ (n : ℤ)).evalEval x y ^ 2 ∧
        2 * yn + W.a₁ * xn + W.a₃ =
          ((W.ψ ((n : ℤ) + 2)).evalEval x y * (W.ψ ((n : ℤ) - 1)).evalEval x y ^ 2 -
            (W.ψ ((n : ℤ) - 2)).evalEval x y * (W.ψ ((n : ℤ) + 1)).evalEval x y ^ 2) /
          ((W.ψ 2).evalEval x y * (W.ψ (n : ℤ)).evalEval x y ^ 3) := by
  intro P
  have hEq : W.Equation x y := hns.1
  have hEq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  let w : ℤ → Ω := fun n => (W.ψ n).evalEval x y
  have hw0 : w 0 = 0 := by simp [w]
  have hw1 : w 1 = 1 := by simp [w]
  have hw_neg : ∀ m : ℤ, w (-m) = -w m := fun m => by simp [w]
  have hw2 : w 2 = 2 * y + W.a₁ * x + W.a₃ := evalEval_ψ_two W x y
  have hw3 : w 3 = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ :=
    evalEval_ψ_three W x y
  have hw4 : w 4 = (2 * y + W.a₁ * x + W.a₃) *
      (2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 +
        10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2)) :=
    evalEval_ψ_four W x y
  have hward : ∀ m n : ℤ, w (m + n) * w (m - n) =
      w (m + 1) * w (m - 1) * w n ^ 2 - w (n + 1) * w (n - 1) * w m ^ 2 :=
    evalEval_ψ_ward W hEq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hwn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · -- n = 1
      refine ⟨x, y, hns, one_smul ℕ P, ?_, ?_⟩
      · change x = x - (w (1 + 1) * w (1 - 1)) / w 1 ^ 2
        have h1m1 : (1 : ℤ) - 1 = 0 := rfl
        rw [h1m1, hw0, hw1]; ring
      · change 2 * y + W.a₁ * x + W.a₃ =
          (w (1 + 2) * w (1 - 1) ^ 2 - w (1 - 2) * w (1 + 1) ^ 2) / (w 2 * w 1 ^ 3)
        have h1m1 : (1 : ℤ) - 1 = 0 := rfl
        have h1m2 : (1 : ℤ) - 2 = -1 := rfl
        have h1p1 : (1 : ℤ) + 1 = 2 := rfl
        rw [h1m1, h1m2, h1p1, hw0, hw_neg 1, hw1]
        by_cases h2z : w 2 = 0
        · rw [← hw2, h2z]; simp
        · field_simp [h2z]; rw [hw2]; ring
    have hw2_ne : w 2 ≠ 0 := hwn 2 (by omega) (by omega)
    have hy_ne_neg : y ≠ W.negY x y := by
      intro h
      rw [WeierstrassCurve.Affine.negY] at h
      apply hw2_ne
      rw [hw2]
      linear_combination h
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
    · -- n = 2
      have h2P : (2 : ℕ) • P = P + P := two_nsmul P
      rw [h2P, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]
      have hL : W.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / w 2 := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, WeierstrassCurve.Affine.negY, hw2]
        congr 1; ring
      have hx2_eq : W.addX x x (W.slope x x y y) = x - w 3 / w 2 ^ 2 := by
        simp only [WeierstrassCurve.Affine.addX, hL]
        field_simp [hw2_ne]
        rw [hw3, hw2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
          WeierstrassCurve.b₈]
        linear_combination -(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * hEq'
      refine ⟨_, _, _, rfl, ?_, ?_⟩
      · change W.addX x x (W.slope x x y y) = x - (w (2 + 1) * w (2 - 1)) / w 2 ^ 2
        have e1 : (2 : ℤ) + 1 = 3 := rfl
        have e2 : (2 : ℤ) - 1 = 1 := rfl
        rw [e1, e2, hw1, mul_one, hx2_eq]
      · change 2 * W.addY x x y (W.slope x x y y) + W.a₁ * W.addX x x (W.slope x x y y) + W.a₃ =
          (w (2 + 2) * w (2 - 1) ^ 2 - w (2 - 2) * w (2 + 1) ^ 2) / (w 2 * w 2 ^ 3)
        have hx2_sub : W.addX x x (W.slope x x y y) - x = -w 3 / w 2 ^ 2 := by
          rw [hx2_eq]; ring
        have hline2 :
            2 * W.addY x x y (W.slope x x y y) + W.a₁ * W.addX x x (W.slope x x y y) + W.a₃ =
            -(2 * W.slope x x y y + W.a₁) * (W.addX x x (W.slope x x y y) - x) - w 2 := by
          simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.negAddY, hw2]
          ring
        have e1 : (2 : ℤ) + 2 = 4 := rfl
        have e2 : (2 : ℤ) - 1 = 1 := rfl
        have e3 : (2 : ℤ) - 2 = 0 := rfl
        rw [hline2, hx2_sub, hL, e1, e2, e3, hw0, hw1]
        field_simp [hw2_ne]
        have h2A : 2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) + W.a₁ * w 2 =
            6 * x ^ 2 + W.b₂ * x + W.b₄ := by
          rw [hw2]
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
          ring
        have hw2sq : w 2 ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
          rw [hw2]
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          linear_combination 4 * hEq'
        have hb_rel : W.b₂ * W.b₆ - W.b₄ ^ 2 = 4 * W.b₈ := by
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
            WeierstrassCurve.b₈]
          ring
        have hpre4 : (6 * x ^ 2 + W.b₂ * x + W.b₄) * w 3 - w 2 ^ 4 =
            2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 +
              10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2) := by
          rw [hw3, show w 2 ^ 4 = (w 2 ^ 2) ^ 2 by ring, hw2sq]
          linear_combination x ^ 2 * hb_rel
        rw [hw4, ← hw2, ← hpre4]
        linear_combination w 2 * w 3 * h2A
    -- n ≥ 3, write n = k + 1 with k ≥ 2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk2 : 2 ≤ k := by omega
    obtain ⟨xk, yk, hnsk, hPk, hxk, hyk⟩ :=
      ih k (by omega) (by omega) (fun i hi1 hi2 => hwn i hi1 (by omega))
    obtain ⟨xkm1, ykm1, hnskm1, hPkm1, hxkm1, _⟩ :=
      ih (k - 1) (by omega) (by omega) (fun i hi1 hi2 => hwn i hi1 (by omega))
    have hwk_ne : w (k : ℤ) ≠ 0 := hwn k (by omega) (by omega)
    have hwkp1_ne : w ((k : ℤ) + 1) ≠ 0 := by
      have := hwn (k + 1) (by omega) (le_refl _)
      simpa [w] using this
    have hwkm1_ne : w ((k : ℤ) - 1) ≠ 0 := by
      have := hwn (k - 1) (by omega) (by omega)
      have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      simpa [w, hc] using this
    have hxk_w : xk = x - (w ((k : ℤ) + 1) * w ((k : ℤ) - 1)) / w (k : ℤ) ^ 2 := hxk
    have hyk_w : 2 * yk + W.a₁ * xk + W.a₃ =
        (w ((k : ℤ) + 2) * w ((k : ℤ) - 1) ^ 2 - w ((k : ℤ) - 2) * w ((k : ℤ) + 1) ^ 2) /
          (w 2 * w (k : ℤ) ^ 3) := hyk
    have hxk_ne : xk ≠ x := by
      rw [hxk_w]
      intro h
      have hzero : (w ((k : ℤ) + 1) * w ((k : ℤ) - 1)) / w (k : ℤ) ^ 2 = 0 := by
        linear_combination -h
      rcases div_eq_zero_iff.mp hzero with hnum | hden
      · rcases mul_eq_zero.mp hnum with h1' | h2'
        · exact hwkp1_ne h1'
        · exact hwkm1_ne h2'
      · exact pow_ne_zero 2 hwk_ne hden
    have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
    have hPkp1 : (k + 1) • P = k • P + P := add_nsmul P k 1
    rw [hPkp1, hPk, WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne]
    have hPkm1_eq : k • P + (-P) = (k - 1) • P := by
      have hksub : (k - 1) + 1 = k := by omega
      calc k • P + (-P) = ((k - 1) + 1) • P + (-P) := by rw [hksub]
        _ = (k - 1) • P + P + (-P) := by rw [add_nsmul, one_smul]
        _ = (k - 1) • P := by abel
    rw [hPk, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne, hPkm1] at hPkm1_eq
    have hxkm1_add : W.addX xk x (W.slope xk x yk (W.negY x y)) = xkm1 :=
      (WeierstrassCurve.Affine.Point.some.inj hPkm1_eq).1
    let Lp := W.slope xk x yk y
    have hLp : Lp = (yk - y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
    have hLm : W.slope xk x yk (W.negY x y) = (yk - W.negY x y) / (xk - x) :=
      WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
    have hcast_km1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hxkm1' : xkm1 = x - (w (k : ℤ) * w ((k : ℤ) - 2)) / w ((k : ℤ) - 1) ^ 2 := by
      have h' : xkm1 = x - (w (((k - 1 : ℕ) : ℤ) + 1) * w (((k - 1 : ℕ) : ℤ) - 1)) /
          w ((k - 1 : ℕ) : ℤ) ^ 2 := hxkm1
      rw [h', hcast_km1]
      have e1 : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
      have e2 : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
      rw [e1, e2]
    have hsubk : xk - x = -(w ((k : ℤ) + 1) * w ((k : ℤ) - 1)) / w (k : ℤ) ^ 2 := by
      rw [hxk_w]; ring
    have hxkp1 : W.addX xk x Lp = x - (w ((k : ℤ) + 2) * w (k : ℤ)) / w ((k : ℤ) + 1) ^ 2 := by
      have hdiff : W.addX xk x Lp - xkm1 = -w 2 * (2 * yk + W.a₁ * xk + W.a₃) / (xk - x) ^ 2 := by
        rw [← hxkm1_add, hLm, hLp]
        simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, hw2]
        field_simp [hsub_ne]
        ring
      have hgoal : W.addX xk x Lp = xkm1 - w 2 * (2 * yk + W.a₁ * xk + W.a₃) / (xk - x) ^ 2 := by
        linear_combination hdiff
      rw [hgoal, hxkm1', hyk_w, hsubk]
      field_simp [hwk_ne, hwkp1_ne, hwkm1_ne, hw2_ne]
      ring
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · change W.addX xk x Lp =
        x - (w (((k + 1 : ℕ) : ℤ) + 1) * w (((k + 1 : ℕ) : ℤ) - 1)) / w ((k + 1 : ℕ) : ℤ) ^ 2
      have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hc]
      have e1 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      have e2 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      rw [e1, e2]
      exact hxkp1
    · change 2 * W.addY xk x yk Lp + W.a₁ * W.addX xk x Lp + W.a₃ =
        (w (((k + 1 : ℕ) : ℤ) + 2) * w (((k + 1 : ℕ) : ℤ) - 1) ^ 2 -
          w (((k + 1 : ℕ) : ℤ) - 2) * w (((k + 1 : ℕ) : ℤ) + 1) ^ 2) /
        (w 2 * w ((k + 1 : ℕ) : ℤ) ^ 3)
      have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hc]
      have e3 : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
      have e4 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      have e5 : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
      have e6 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rw [e3, e4, e5, e6]
      have hline : 2 * W.addY xk x yk Lp + W.a₁ * W.addX xk x Lp + W.a₃ =
          -((2 * yk + W.a₁ * xk + W.a₃ - w 2) / (xk - x) * (W.addX xk x Lp - x) + w 2) := by
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, hLp, hw2]
        field_simp [hsub_ne]
        ring
      have hsubkp1 : W.addX xk x Lp - x = -(w ((k : ℤ) + 2) * w (k : ℤ)) / w ((k : ℤ) + 1) ^ 2 := by
        rw [hxkp1]; ring
      rw [hline, hyk_w, hsubk, hsubkp1]
      have hR1 : w ((k : ℤ) + 2) * w ((k : ℤ) - 2) =
          w ((k : ℤ) + 1) * w ((k : ℤ) - 1) * w 2 ^ 2 - w 3 * w (k : ℤ) ^ 2 := by
        have r := hward (k : ℤ) 2
        have ea : (2 : ℤ) + 1 = 3 := rfl
        have eb : (2 : ℤ) - 1 = 1 := rfl
        rw [ea, eb, hw1, mul_one] at r
        exact r
      have hR2 : w ((k : ℤ) + 3) * w ((k : ℤ) - 1) =
          w ((k : ℤ) + 2) * w (k : ℤ) * w 2 ^ 2 - w 3 * w ((k : ℤ) + 1) ^ 2 := by
        have r := hward ((k : ℤ) + 1) 2
        have ea : (2 : ℤ) + 1 = 3 := rfl
        have eb : (2 : ℤ) - 1 = 1 := rfl
        have ec1 : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
        have ec2 : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
        have ec3 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
        have ec4 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
        rw [ea, eb, ec1, ec2, ec3, ec4, hw1, mul_one] at r
        exact r
      field_simp [hwk_ne, hwkp1_ne, hwkm1_ne, hw2_ne]
      linear_combination w ((k : ℤ) + 1) ^ 2 * hR1 - w (k : ℤ) ^ 2 * hR2

end EvalAtPoint

section FirstZero

variable {Ω : Type*} [Field Ω]

private lemma eq_or_eq_neg_of_eq_x (W : WeierstrassCurve.Affine Ω) {x y₁ y₂ : Ω}
    {h₁ : W.Nonsingular x y₁} {h₂ : W.Nonsingular x y₂} :
    WeierstrassCurve.Affine.Point.some x y₁ h₁ = WeierstrassCurve.Affine.Point.some x y₂ h₂ ∨
    WeierstrassCurve.Affine.Point.some x y₁ h₁ = -(WeierstrassCurve.Affine.Point.some x y₂ h₂) :=
  WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (by
    simp [WeierstrassCurve.Affine.Point.xRep_some])

private lemma first_zero_props [CharZero Ω] [DecidableEq Ω] (W : WeierstrassCurve.Affine Ω) {x y : Ω}
    (hns : W.Nonsingular x y) {d : ℕ} (hd2 : 2 ≤ d)
    (hwd : (W.ψ d).evalEval x y = 0)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0) :
    let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
    d • P = 0 ∧
    (W.ψ ((d : ℤ) + 1)).evalEval x y ≠ 0 ∧
    (∀ m : ℕ, (W.ψ m).evalEval x y = 0 ↔ d ∣ m) := by
  intro P
  have hEq : W.Equation x y := hns.1
  let w : ℤ → Ω := fun n => (W.ψ n).evalEval x y
  have hw0 : w 0 = 0 := by simp [w]
  have hw2_def : w 2 = 2 * y + W.a₁ * x + W.a₃ := evalEval_ψ_two W x y
  have hward : ∀ m n : ℤ, w (m + n) * w (m - n) =
      w (m + 1) * w (m - 1) * w n ^ 2 - w (n + 1) * w (n - 1) * w m ^ 2 :=
    evalEval_ψ_ward W hEq
  rcases eq_or_lt_of_le hd2 with rfl | hd3
  · -- Case d = 2
    have hw2 : w 2 = 0 := hwd
    have h2P : (2 : ℕ) • P = 0 := by
      rw [two_nsmul]
      have hy : y = W.negY x y := by
        rw [WeierstrassCurve.Affine.negY]
        have : 2 * y + W.a₁ * x + W.a₃ = 0 := by rwa [← hw2_def]
        linear_combination this
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
    have hw3_ne : w 3 ≠ 0 := by
      have h3 := evalEval_ψ_three_of_two_eq_zero W hEq hw2
      have hpY : W.polynomialY.evalEval x y = 0 := by
        rw [WeierstrassCurve.Affine.evalEval_polynomialY, ← hw2_def]; exact hw2
      have hpX : W.polynomialX.evalEval x y ≠ 0 := by
        rcases hns.2 with hx | hy
        · exact hx
        · exact absurd hpY hy
      change (W.ψ 3).evalEval x y ≠ 0
      rw [h3]
      exact neg_ne_zero.mpr (pow_ne_zero 2 hpX)
    have hdiv : ∀ m : ℕ, w m = 0 ↔ 2 ∣ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hm_even : Even m
        · obtain ⟨j, rfl⟩ := hm_even
          constructor
          · intro _; exact ⟨j, by omega⟩
          · intro _
            have hje : Even ((j + j : ℕ) : ℤ) := by
              refine ⟨(j : ℤ), ?_⟩; push_cast; ring
            exact evalEval_ψ_even_zero W hEq hw2 hje
        · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_even
          have hndiv : ¬ 2 ∣ m := by rwa [← even_iff_two_dvd]
          refine ⟨fun h => absurd h ?_, fun h => absurd h hndiv⟩
          obtain ⟨k, rfl⟩ := hm_odd
          by_cases hk0 : k = 0
          · subst hk0; simp [w]
          by_cases hk1 : k = 1
          · subst hk1; simpa [w] using hw3_ne
          have hodd : w ((2 * k + 1 : ℕ) : ℤ) =
              w ((k : ℤ) + 2) * w (k : ℤ) ^ 3 - w ((k : ℤ) - 1) * w ((k : ℤ) + 1) ^ 3 := by
            have h := congr_arg (Polynomial.evalEval x y) (W.ψ_odd (k : ℤ))
            simpa [w] using h
          rw [hodd]
          by_cases hk_even : Even k
          · have hwk0 : w (k : ℤ) = 0 := by
              apply evalEval_ψ_even_zero W hEq hw2
              obtain ⟨j, rfl⟩ := hk_even
              exact ⟨(j : ℤ), by push_cast; ring⟩
            have hkm1_ne : w ((k : ℤ) - 1) ≠ 0 := by
              have h1 := ih (k - 1) (by omega)
              have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
              rw [← hc]
              intro hz
              have hd : 2 ∣ k - 1 := h1.mp hz
              obtain ⟨j, hj⟩ := hk_even
              omega
            have hkp1_ne : w ((k : ℤ) + 1) ≠ 0 := by
              have h1 := ih (k + 1) (by omega)
              have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
              rw [← hc]
              intro hz
              have hd : 2 ∣ k + 1 := h1.mp hz
              obtain ⟨j, hj⟩ := hk_even
              omega
            rw [hwk0]
            simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_sub, neg_ne_zero]
            exact mul_ne_zero hkm1_ne (pow_ne_zero 3 hkp1_ne)
          · have hkp1_even : Even (k + 1) := by
              obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hk_even
              exact ⟨j + 1, by omega⟩
            have hwkp10 : w ((k : ℤ) + 1) = 0 := by
              apply evalEval_ψ_even_zero W hEq hw2
              obtain ⟨j, hj⟩ := hkp1_even
              exact ⟨(j : ℤ), by omega⟩
            have hwk_ne : w (k : ℤ) ≠ 0 := by
              have h1 := ih k (by omega)
              intro hz
              exact hk_even (even_iff_two_dvd.mpr (h1.mp hz))
            have hkp2_ne : w ((k : ℤ) + 2) ≠ 0 := by
              have h1 := ih (k + 2) (by omega)
              have hc : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
              rw [← hc]
              intro hz
              have hd : 2 ∣ k + 2 := h1.mp hz
              obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hk_even
              omega
            rw [hwkp10]
            simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, sub_zero]
            exact mul_ne_zero hkp2_ne (pow_ne_zero 3 hwk_ne)
    exact ⟨h2P, by simpa [w] using hw3_ne, hdiv⟩
  · -- Case d ≥ 3
    have hd_ge3 : 3 ≤ d := by omega
    obtain ⟨xdm1, ydm1, hnsdm1, hPdm1, hxdm1, hydm1⟩ :=
      nsmul_coords W hns (d - 1) (by omega) (fun i hi1 hi2 => hmin i hi1 (by omega))
    have hc_dm1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have e_p1 : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by omega
    have e_m1 : ((d - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 2 := by omega
    have e_p2 : ((d - 1 : ℕ) : ℤ) + 2 = (d : ℤ) + 1 := by omega
    have e_m2 : ((d - 1 : ℕ) : ℤ) - 2 = (d : ℤ) - 3 := by omega
    have hxdm1_eq : xdm1 = x := by
      rw [e_p1, e_m1, hc_dm1] at hxdm1
      have h' : xdm1 = x - (w (d : ℤ) * w ((d : ℤ) - 2)) / w ((d : ℤ) - 1) ^ 2 := hxdm1
      rw [h', show w (d : ℤ) = 0 from hwd]
      ring
    have hPdm1_neg : (d - 1) • P = -P := by
      subst hxdm1_eq
      rcases eq_or_eq_neg_of_eq_x W (h₁ := hnsdm1) (h₂ := hns) with heq | hneg
      · exfalso
        have hdm2_zero : (d - 2) • P = 0 := by
          have hsub : (d - 2) + 1 = d - 1 := by omega
          have h1 : (d - 2) • P + P = P := by
            calc (d - 2) • P + P = (d - 2) • P + 1 • P := by rw [one_smul]
              _ = ((d - 2) + 1) • P := (add_nsmul P (d - 2) 1).symm
              _ = (d - 1) • P := by rw [hsub]
              _ = P := by rw [hPdm1, heq]
          exact add_eq_right.mp h1
        obtain ⟨_, _, hnsdm2, hPdm2, _, _⟩ :=
          nsmul_coords W hns (d - 2) (by omega) (fun i hi1 hi2 => hmin i hi1 (by omega))
        rw [hdm2_zero] at hPdm2
        exact WeierstrassCurve.Affine.Point.some_ne_zero hnsdm2 hPdm2.symm
      · rw [hPdm1, hneg]
    have hdP : d • P = 0 := by
      have hsub : (d - 1) + 1 = d := by omega
      calc d • P = ((d - 1) + 1) • P := by rw [hsub]
        _ = (d - 1) • P + P := by rw [add_nsmul, one_smul]
        _ = -P + P := by rw [hPdm1_neg]
        _ = 0 := neg_add_cancel P
    have hydm1_neg : ydm1 = W.negY x y := by
      rw [hPdm1, WeierstrassCurve.Affine.Point.neg_some] at hPdm1_neg
      exact (WeierstrassCurve.Affine.Point.some.inj hPdm1_neg).2
    have hwdp1_ne : w ((d : ℤ) + 1) ≠ 0 := by
      have hy_val : 2 * ydm1 + W.a₁ * xdm1 + W.a₃ = -w 2 := by
        rw [hydm1_neg, hxdm1_eq, WeierstrassCurve.Affine.negY, hw2_def]
        ring
      rw [e_p2, e_m1, e_m2, e_p1, hc_dm1] at hydm1
      have hy_f : 2 * ydm1 + W.a₁ * xdm1 + W.a₃ =
          (w ((d : ℤ) + 1) * w ((d : ℤ) - 2) ^ 2 - w ((d : ℤ) - 3) * w (d : ℤ) ^ 2) /
            (w 2 * w ((d : ℤ) - 1) ^ 3) := hydm1
      rw [hy_val, show w (d : ℤ) = 0 from hwd] at hy_f
      have hw2_ne : w 2 ≠ 0 := hmin 2 (by omega) (by omega)
      have hwdm1_ne : w ((d : ℤ) - 1) ≠ 0 := by
        have := hmin (d - 1) (by omega) (by omega)
        simpa [w, hc_dm1] using this
      have hden_ne : w 2 * w ((d : ℤ) - 1) ^ 3 ≠ 0 :=
        mul_ne_zero hw2_ne (pow_ne_zero 3 hwdm1_ne)
      have hprod : w ((d : ℤ) + 1) * w ((d : ℤ) - 2) ^ 2 = -w 2 ^ 2 * w ((d : ℤ) - 1) ^ 3 := by
        have h1 := (eq_div_iff hden_ne).mp hy_f
        linear_combination -h1
      intro hzero
      rw [hzero, zero_mul] at hprod
      have hrhs_ne : -w 2 ^ 2 * w ((d : ℤ) - 1) ^ 3 ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hw2_ne)) (pow_ne_zero 3 hwdm1_ne)
      exact hrhs_ne hprod.symm
    have hdiv : ∀ m : ℕ, w m = 0 ↔ d ∣ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hmlt : m < d
        · by_cases hm0 : m = 0
          · subst hm0; simp [hw0]
          · have hne : w m ≠ 0 := hmin m (by omega) hmlt
            have hndiv : ¬ d ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hmlt
            exact ⟨fun h => absurd h hne, fun h => absurd h hndiv⟩
        · by_cases hdvd : d ∣ m
          · refine ⟨fun _ => hdvd, fun _ => ?_⟩
            obtain ⟨q, rfl⟩ := hdvd
            have hq1 : 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with rfl | hqp
              · omega
              · exact hqp
            rcases eq_or_lt_of_le hq1 with rfl | hq2
            · simpa [w] using hwd
            -- q ≥ 2: apply hward to a = (q - 1) * d + 1, b = d - 1
            let a : ℕ := (q - 1) * d + 1
            let b : ℕ := d - 1
            have hr := hward (a : ℤ) (b : ℤ)
            have hadd : (a : ℤ) + (b : ℤ) = ((d * q : ℕ) : ℤ) := by
              dsimp only [a, b]
              have h1 : (q - 1) * d + d = d * q := by
                have : (q - 1) + 1 = q := by omega
                calc (q - 1) * d + d = ((q - 1) + 1) * d := by ring
                  _ = q * d := by rw [this]
                  _ = d * q := Nat.mul_comm q d
              omega
            have hsub : (a : ℤ) - (b : ℤ) = (((q - 2) * d + 2 : ℕ) : ℤ) := by
              dsimp only [a, b]
              have h1 : (q - 1) * d = (q - 2) * d + d := by
                have : (q - 2) + 1 = q - 1 := by omega
                calc (q - 1) * d = ((q - 2) + 1) * d := by rw [this]
                  _ = (q - 2) * d + d := by ring
              omega
            have ham1 : (a : ℤ) - 1 = (((q - 1) * d : ℕ) : ℤ) := by
              dsimp only [a]; push_cast; ring
            have hbp1 : (b : ℤ) + 1 = (d : ℤ) := by
              dsimp only [b]; omega
            have hwam1 : w ((a : ℤ) - 1) = 0 := by
              rw [ham1]
              have hlt : (q - 1) * d < d * q := by
                rw [Nat.mul_comm d q]
                exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              exact (ih ((q - 1) * d) hlt).mpr ⟨q - 1, by ring⟩
            have hwbp1 : w ((b : ℤ) + 1) = 0 := by rw [hbp1]; exact hwd
            have hwsub_ne : w ((a : ℤ) - (b : ℤ)) ≠ 0 := by
              rw [hsub]
              have hlt : (q - 2) * d + 2 < d * q := by
                have : (q - 2) * d + 2 * d = d * q := by
                  have hq : (q - 2) + 2 = q := by omega
                  calc (q - 2) * d + 2 * d = ((q - 2) + 2) * d := by ring
                    _ = q * d := by rw [hq]
                    _ = d * q := Nat.mul_comm q d
                omega
              intro hz
              have hd2' : d ∣ (q - 2) * d + 2 := (ih ((q - 2) * d + 2) hlt).mp hz
              have hd_two : d ∣ 2 := (Nat.dvd_add_right ⟨q - 2, by ring⟩).mp hd2'
              have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd_two
              omega
            rw [hadd, hwam1, hwbp1] at hr
            have hzero : w ((d * q : ℕ) : ℤ) * w ((a : ℤ) - (b : ℤ)) = 0 := by
              linear_combination hr
            exact (mul_eq_zero.mp hzero).resolve_right hwsub_ne
          · refine ⟨fun hz => absurd hz ?_, fun h => absurd h hdvd⟩
            -- m ≥ d, ¬ d ∣ m: write m = a + d with a = m - d ≥ 1, ¬ d ∣ a
            let a : ℕ := m - d
            have ha_lt : a < m := by omega
            have ha_ndiv : ¬ d ∣ a := by
              intro ⟨k, hk⟩
              exact hdvd ⟨k + 1, by rw [mul_add, mul_one, ← hk]; dsimp only [a]; omega⟩
            have hwa_ne : w (a : ℤ) ≠ 0 := fun hz => ha_ndiv ((ih a ha_lt).mp hz)
            have hwdm1_ne : w ((d : ℤ) - 1) ≠ 0 := by
              have := hmin (d - 1) (by omega) (by omega)
              simpa [w, hc_dm1] using this
            have hr := hward (a : ℤ) (d : ℤ)
            have hadd : (a : ℤ) + (d : ℤ) = (m : ℤ) := by dsimp only [a]; omega
            rw [hadd, show w (d : ℤ) = 0 from hwd] at hr
            have hprod_ne : w (m : ℤ) * w ((a : ℤ) - (d : ℤ)) ≠ 0 := by
              rw [hr]
              simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub, neg_ne_zero]
              exact mul_ne_zero (mul_ne_zero hwdp1_ne hwdm1_ne) (pow_ne_zero 2 hwa_ne)
            exact left_ne_zero_of_mul hprod_ne
    exact ⟨hdP, hwdp1_ne, hdiv⟩

end FirstZero

section MainProof

variable {Ω : Type*} [Field Ω]

private lemma exists_y_of_x [IsAlgClosed Ω] (W : WeierstrassCurve.Affine Ω) (x : Ω) :
    ∃ y : Ω, W.Equation x y := by
  let q : Polynomial Ω :=
    X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    have hq_monic : q.Monic := by
      have h1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial Ω).Monic := by
        refine (monic_X_pow 2).add_of_left ?_
        calc (C (W.a₁ * x + W.a₃) * X).degree ≤ (1 : WithBot ℕ) := by
              calc (C (W.a₁ * x + W.a₃) * X).degree ≤ (C (W.a₁ * x + W.a₃)).degree + X.degree :=
                    degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
                _ = 1 := by norm_num
          _ < (2 : WithBot ℕ) := by decide
          _ = (X ^ 2 : Polynomial Ω).degree := by rw [degree_X_pow]; rfl
      refine h1.sub_of_left ?_
      have hd1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial Ω).degree = 2 := by
        rw [degree_add_eq_left_of_degree_lt]
        · rw [degree_X_pow]; rfl
        · calc (C (W.a₁ * x + W.a₃) * X).degree ≤ 0 + 1 :=
                (degree_mul_le _ _).trans (add_le_add degree_C_le (by rw [degree_X]))
            _ < (X ^ 2 : Polynomial Ω).degree := by rw [degree_X_pow]; decide
      rw [hd1]
      exact degree_C_le.trans_lt (by decide)
    have hnd : q.natDegree = 2 := by
      have h1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial Ω).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow 2
        · calc (C (W.a₁ * x + W.a₃) * X).natDegree ≤ X.natDegree := natDegree_C_mul_le _ _
            _ = 1 := natDegree_X
            _ < (X ^ 2 : Polynomial Ω).natDegree := by rw [natDegree_X_pow]; omega
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact h1
      · rw [natDegree_C, h1]; omega
    rw [degree_eq_natDegree hq_monic.ne_zero, hnd]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [q, Polynomial.IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hy
  linear_combination hy

private lemma prime_torsion_iff_eval_ΨSq [CharZero Ω] [DecidableEq Ω]
    (W : WeierstrassCurve.Affine Ω) {x y : Ω} (hns : W.Nonsingular x y) {p : ℕ} (hp : p.Prime) :
    let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
    p • P = 0 ↔ (W.ΨSq p).eval x = 0 := by
  intro P
  have hEq : W.Equation x y := hns.1
  have hsq : (W.ψ p).evalEval x y ^ 2 = (W.ΨSq p).eval x := evalEval_ψ_sq W hEq p
  rw [← hsq, sq_eq_zero_iff]
  constructor
  · intro hpP
    by_contra hwp_ne
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ k < p ∧ (W.ψ k).evalEval x y = 0
    · classical
      let d := Nat.find hex
      have hd_spec : 1 ≤ d ∧ d < p ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        rw [hd1] at hd_spec
        simp at hd_spec
      have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
        intro k hk1 hkd hwk
        exact Nat.find_min hex hkd ⟨hk1, by omega, hwk⟩
      have hdP : d • P = 0 := (first_zero_props W hns hd2 hd_spec.2.2 hmin).1
      have hcop : Nat.Coprime d p :=
        ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hd_spec.2.1)).symm
      have hgcd : Nat.gcd d p = 1 := hcop
      have h1P : P = 0 := by
        have hbez : (Nat.gcd d p : ℤ) = (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p :=
          Nat.gcd_eq_gcd_ab d p
        have hP0 : ((Nat.gcd d p : ℕ) : ℤ) • P = 0 := by
          rw [hbez, add_zsmul, mul_comm (d : ℤ), mul_comm (p : ℤ), mul_zsmul, mul_zsmul]
          have hdZ : (d : ℤ) • P = 0 := by simpa using hdP
          have hpZ : (p : ℤ) • P = 0 := by simpa using hpP
          rw [hdZ, hpZ, smul_zero, smul_zero, add_zero]
        rw [hgcd] at hP0
        simp at hP0
      exact WeierstrassCurve.Affine.Point.some_ne_zero hns h1P
    · push Not at hex
      have hall : ∀ i : ℕ, 1 ≤ i → i ≤ p → (W.ψ i).evalEval x y ≠ 0 := by
        intro i hi1 hip
        rcases eq_or_lt_of_le hip with rfl | hilt
        · exact hwp_ne
        · exact hex i hi1 hilt
      obtain ⟨_, _, hnsp, hPp, _, _⟩ := nsmul_coords W hns p hp.one_le hall
      rw [hpP] at hPp
      exact WeierstrassCurve.Affine.Point.some_ne_zero hnsp hPp.symm
  · intro hwp0
    classical
    have hex : ∃ k : ℕ, 1 ≤ k ∧ (W.ψ k).evalEval x y = 0 := ⟨p, hp.one_le, hwp0⟩
    let d := Nat.find hex
    have hd_spec : 1 ≤ d ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      rw [hd1] at hd_spec
      simp at hd_spec
    have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
      intro k hk1 hkd hwk
      exact Nat.find_min hex hkd ⟨hk1, hwk⟩
    obtain ⟨hdP, _, hdiv⟩ := first_zero_props W hns hd2 hd_spec.2 hmin
    have hdvd : d ∣ p := (hdiv p).mp hwp0
    rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | rfl
    · omega
    · exact hdP

private lemma prime_Φ_ne_zero_of_ΨSq_eq_zero [CharZero Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (W : WeierstrassCurve.Affine Ω) [W.IsElliptic]
    {p : ℕ} (hp : p.Prime) {x : Ω} (hΨ : (W.ΨSq p).eval x = 0) :
    (W.Φ p).eval x ≠ 0 := by
  obtain ⟨y, hEq⟩ := exists_y_of_x W x
  have hns : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEq
  have hwp0 : (W.ψ p).evalEval x y = 0 := by
    have hsq := evalEval_ψ_sq W hEq p
    rw [hΨ] at hsq
    exact sq_eq_zero_iff.mp hsq
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (W.ψ k).evalEval x y = 0 := ⟨p, hp.one_le, hwp0⟩
  let d := Nat.find hex
  have hd_spec : 1 ≤ d ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at hd_spec
    simp at hd_spec
  have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
    intro k hk1 hkd hwk
    exact Nat.find_min hex hkd ⟨hk1, hwk⟩
  obtain ⟨_, hwdp1_ne, hdiv⟩ := first_zero_props W hns hd2 hd_spec.2 hmin
  have hdvd : d ∣ p := (hdiv p).mp hwp0
  have hdp : d = p := (hp.eq_one_or_self_of_dvd d hdvd).resolve_left (by omega)
  subst hdp
  have hwpm1_ne : (W.ψ ((d : ℤ) - 1)).evalEval x y ≠ 0 := by
    have := hmin (d - 1) (by omega) (by omega)
    have hc : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    simpa [hc] using this
  have hΦ := evalEval_Φ W hEq d
  rw [hwp0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub] at hΦ
  rw [← hΦ]
  exact neg_ne_zero.mpr (mul_ne_zero hwdp1_ne hwpm1_ne)

private lemma prime_surj_and_finite_torsion [CharZero Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (W : WeierstrassCurve.Affine Ω) [W.IsElliptic]
    (p : ℕ) (hp : p.Prime) :
    Function.Surjective (fun P : W.Point ↦ p • P) ∧
    Finite {P : W.Point // p • P = 0} := by
  constructor
  · -- Surjectivity of multiplication by p
    intro Q
    cases Q with
    | zero =>
      exact ⟨0, nsmul_zero p⟩
    | some x₀ y₀ h₀ =>
      let f : Polynomial Ω := W.Φ p - C x₀ * W.ΨSq p
      have hdeg_lt : (C x₀ * W.ΨSq p).natDegree < (W.Φ p).natDegree := by
        have hΦdeg : (W.Φ p).natDegree = p ^ 2 := by
          simp [W.natDegree_Φ]
        have hΨdeg : (W.ΨSq p).natDegree ≤ p ^ 2 - 1 := by
          simpa using W.natDegree_ΨSq_le (p : ℤ)
        have hp2 : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
        calc (C x₀ * W.ΨSq p).natDegree ≤ (W.ΨSq p).natDegree := natDegree_C_mul_le _ _
          _ ≤ p ^ 2 - 1 := hΨdeg
          _ < p ^ 2 := by omega
          _ = (W.Φ p).natDegree := hΦdeg.symm
      have hf_natDeg : f.natDegree = p ^ 2 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt hdeg_lt]
        simp [W.natDegree_Φ]
      have hf_deg_ne : f.degree ≠ 0 := by
        have hf_ne : f ≠ 0 := by
          intro h0
          rw [h0, natDegree_zero] at hf_natDeg
          nlinarith [hp.two_le]
        rw [degree_eq_natDegree hf_ne, hf_natDeg]
        have hp_pos : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
        exact_mod_cast hp_pos
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hf_deg_ne
      have hΦ_eq : (W.Φ p).eval x = x₀ * (W.ΨSq p).eval x := by
        simp only [f, Polynomial.IsRoot.def, eval_sub, eval_mul, eval_C] at hx
        linear_combination hx
      have hΨ_ne : (W.ΨSq p).eval x ≠ 0 := by
        intro hΨ0
        have hΦ0 : (W.Φ p).eval x = 0 := by rw [hΦ_eq, hΨ0, mul_zero]
        exact prime_Φ_ne_zero_of_ΨSq_eq_zero W hp hΨ0 hΦ0
      obtain ⟨y, hEq⟩ := exists_y_of_x W x
      have hns : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEq
      let P : W.Point := WeierstrassCurve.Affine.Point.some x y hns
      have hwp_ne : (W.ψ p).evalEval x y ≠ 0 := by
        intro h0
        apply hΨ_ne
        rw [← evalEval_ψ_sq W hEq p, h0]
        ring
      have hx0_formula : x - (W.ψ ((p : ℤ) + 1)).evalEval x y * (W.ψ ((p : ℤ) - 1)).evalEval x y /
          (W.ψ p).evalEval x y ^ 2 = x₀ := by
        have hΦ := evalEval_Φ W hEq p
        have hsq := evalEval_ψ_sq W hEq p
        have hwp2_ne : (W.ψ p).evalEval x y ^ 2 ≠ 0 := pow_ne_zero 2 hwp_ne
        rw [← hsq] at hΦ_eq
        field_simp [hwp2_ne]
        linear_combination hΦ + hΦ_eq
      have hpP_x : ∃ (yp : Ω) (hnsp : W.Nonsingular x₀ yp),
          p • P = WeierstrassCurve.Affine.Point.some x₀ yp hnsp := by
        by_cases hall : ∀ i : ℕ, 1 ≤ i → i ≤ p → (W.ψ i).evalEval x y ≠ 0
        · obtain ⟨xp, yp, hnsp, hPp, hxp, _⟩ := nsmul_coords W hns p hp.one_le hall
          have hxp0 : xp = x₀ := by rw [hxp]; exact hx0_formula
          subst hxp0
          exact ⟨yp, hnsp, hPp⟩
        · push Not at hall
          classical
          have hex : ∃ k : ℕ, 1 ≤ k ∧ (W.ψ k).evalEval x y = 0 := by
            obtain ⟨i, hi1, _, hwi⟩ := hall
            exact ⟨i, hi1, hwi⟩
          let d := Nat.find hex
          have hd_spec : 1 ≤ d ∧ (W.ψ d).evalEval x y = 0 := Nat.find_spec hex
          have hd2 : 2 ≤ d := by
            by_contra hlt
            have hd1 : d = 1 := by omega
            rw [hd1] at hd_spec
            simp at hd_spec
          have hmin : ∀ k : ℕ, 1 ≤ k → k < d → (W.ψ k).evalEval x y ≠ 0 := by
            intro k hk1 hkd hwk
            exact Nat.find_min hex hkd ⟨hk1, hwk⟩
          obtain ⟨hdP, _, hdiv⟩ := first_zero_props W hns hd2 hd_spec.2 hmin
          have hndvd : ¬ d ∣ p := fun hdvd => hwp_ne ((hdiv p).mpr hdvd)
          let r := p % d
          let q := p / d
          have hr_pos : 1 ≤ r := by
            have : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
            omega
          have hr_lt : r < d := Nat.mod_lt p (by omega)
          have hp_eq : p • P = r • P := by
            have hdiv_eq : d * q + r = p := Nat.div_add_mod p d
            calc p • P = (d * q + r) • P := by rw [hdiv_eq]
              _ = (d * q) • P + r • P := add_nsmul P (d * q) r
              _ = q • (d • P) + r • P := by rw [mul_nsmul]
              _ = q • (0 : W.Point) + r • P := by rw [hdP]
              _ = r • P := by rw [smul_zero, zero_add]
          obtain ⟨xr, yr, hnsr, hPr, hxr, _⟩ :=
            nsmul_coords W hns r hr_pos (fun i hi1 hi2 => hmin i hi1 (by omega))
          have hwr_ne : (W.ψ r).evalEval x y ≠ 0 := hmin r hr_pos hr_lt
          have hward_pr := evalEval_ψ_ward W hEq (p : ℤ) (r : ℤ)
          have hsub_eq : (p : ℤ) - (r : ℤ) = ((d * q : ℕ) : ℤ) := by
            have hdiv_eq : d * q + r = p := Nat.div_add_mod p d
            omega
          have hw_sub0 : (W.ψ ((p : ℤ) - (r : ℤ))).evalEval x y = 0 := by
            rw [hsub_eq]
            exact (hdiv (d * q)).mpr ⟨q, rfl⟩
          rw [hw_sub0, mul_zero] at hward_pr
          have hxr0 : xr = x₀ := by
            rw [hxr, ← hx0_formula]
            have hwp2_ne : (W.ψ p).evalEval x y ^ 2 ≠ 0 := pow_ne_zero 2 hwp_ne
            have hwr2_ne : (W.ψ r).evalEval x y ^ 2 ≠ 0 := pow_ne_zero 2 hwr_ne
            field_simp [hwp2_ne, hwr2_ne]
            linear_combination -hward_pr
          subst hxr0
          exact ⟨yr, hnsr, by rw [hp_eq, hPr]⟩
      obtain ⟨yp, hnsp, hPp⟩ := hpP_x
      rcases eq_or_eq_neg_of_eq_x W (h₁ := hnsp) (h₂ := h₀) with heq | hneg
      · refine ⟨P, ?_⟩
        dsimp only
        rw [hPp, heq]
      · refine ⟨-P, ?_⟩
        dsimp only
        rw [smul_neg, hPp, hneg, neg_neg]
  · -- Finiteness of p-torsion
    classical
    have hΨ_ne : W.ΨSq p ≠ 0 := W.ΨSq_ne_zero (by exact_mod_cast hp.ne_zero)
    let S : Finset Ω := (W.ΨSq p).roots.toFinset
    let f : {P : W.Point // p • P = 0} → Option {x : Ω // x ∈ S} := fun ⟨P, hP⟩ =>
      match P, hP with
      | WeierstrassCurve.Affine.Point.zero, _ => none
      | WeierstrassCurve.Affine.Point.some x y hns, hP =>
        some ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hΨ_ne).mpr (by
          simpa [Polynomial.IsRoot.def] using
            (prime_torsion_iff_eval_ΨSq W hns hp).mp hP))⟩
    have hfib : ∀ opt : Option {x : Ω // x ∈ S},
        Finite {q : {P : W.Point // p • P = 0} // f q = opt} := by
      intro opt
      cases opt with
      | none =>
        have : Subsingleton {q : {P : W.Point // p • P = 0} // f q = none} :=
          ⟨fun ⟨⟨P₁, hP₁⟩, hf₁⟩ ⟨⟨P₂, hP₂⟩, hf₂⟩ => by
            cases P₁ with
            | zero =>
              cases P₂ with
              | zero => rfl
              | some x₂ y₂ h₂ => simp [f] at hf₂
            | some x₁ y₁ h₁ => simp [f] at hf₁⟩
        exact Finite.of_subsingleton
      | some xS =>
        by_cases hne : Nonempty {q : {P : W.Point // p • P = 0} // f q = some xS}
        · obtain ⟨⟨⟨P₀, hP₀⟩, hf₀⟩⟩ := hne
          have hsub : ∀ q : {q : {P : W.Point // p • P = 0} // f q = some xS},
              q.1.1 = P₀ ∨ q.1.1 = -P₀ := by
            rintro ⟨⟨P, hP⟩, hfP⟩
            cases P₀ with
            | zero => simp [f] at hf₀
            | some x₀ y₀ h₀ =>
              cases P with
              | zero => simp [f] at hfP
              | some x y h =>
                simp only [f, Option.some.injEq] at hf₀ hfP
                have hx : x = x₀ := congr_arg Subtype.val (hfP.trans hf₀.symm)
                subst hx
                exact eq_or_eq_neg_of_eq_x W (h₁ := h) (h₂ := h₀)
          let g : {q : {P : W.Point // p • P = 0} // f q = some xS} → Bool :=
            fun q => decide (q.1.1 = P₀)
          refine Finite.of_injective g ?_
          intro q₁ q₂ hg
          apply Subtype.ext
          apply Subtype.ext
          rcases hsub q₁ with h1 | h1 <;> rcases hsub q₂ with h2 | h2
          · exact h1.trans h2.symm
          · simp only [g, h1, decide_true] at hg
            have : q₂.1.1 = P₀ := of_decide_eq_true hg.symm
            exact h1.trans this.symm
          · simp only [g, h2, decide_true] at hg
            have : q₁.1.1 = P₀ := of_decide_eq_true hg
            exact this.trans h2.symm
          · exact h1.trans h2.symm
        · rw [not_nonempty_iff] at hne
          infer_instance
    exact Finite.of_equiv (Σ opt : Option {x : Ω // x ∈ S},
      {q : {P : W.Point // p • P = 0} // f q = opt}) (Equiv.sigmaFiberEquiv f)

end MainProof

end B6R1H1

open scoped Classical in
theorem target_H1 :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
      Function.Surjective (fun P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) ↦ p • P) ∧
      Finite {P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) // p • P = 0} := by
  intro E _ p hp
  have : (E⁄(AlgebraicClosure ℚ)).IsElliptic :=
    ⟨by
      change IsUnit (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).Δ
      rw [WeierstrassCurve.map_Δ]
      exact E.isUnit_Δ.map (algebraMap ℚ (AlgebraicClosure ℚ))⟩
  exact B6R1H1.prime_surj_and_finite_torsion (E⁄(AlgebraicClosure ℚ)) p hp

end OMA_B6_H1


namespace ScratchKummer

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve
open CategoryTheory Limits TopRep ContRepresentation ContinuousCohomology
open scoped Classical Topology

section Complex

variable {k : Type*} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat k) ℕ) (i : ℕ)

private theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

private theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

private theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

private theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

private noncomputable def cyclesKerIso :
    K.cycles i ≅ TopModuleCat.ker (K.d i (i + 1)) :=
  IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))

private theorem iCycles_cyclesKerIso_inv (x : TopModuleCat.ker (K.d i (i + 1))) :
    K.iCycles i ((cyclesKerIso K i).inv x) = x.1 := by
  have he : CategoryStruct.comp (cyclesKerIso K i).inv (K.iCycles i) =
      TopModuleCat.kerι (K.d i (i + 1)) :=
    IsLimit.conePointUniqueUpToIso_inv_comp (K.cyclesIsKernel i (i + 1) (by simp))
      (TopModuleCat.isLimitKer (K.d i (i + 1))) WalkingParallelPair.zero
  calc K.iCycles i ((cyclesKerIso K i).inv x)
      = (CategoryStruct.comp (cyclesKerIso K i).inv (K.iCycles i)) x := rfl
    _ = TopModuleCat.kerι (K.d i (i + 1)) x := ConcreteCategory.congr_hom he x
    _ = x.1 := TopModuleCat.kerι_apply (K.d i (i + 1)) x

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

private theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

private theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

variable {k G : Type} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (X : TopRep k G)

private theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

private theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

private theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

private theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

private noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

private theorem continuous_inhom (z : cocycles X 1) : Continuous (inhom X z) :=
  (((homogeneousCochains X).iCycles 1 z).1 1).continuous

private theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

private theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

private theorem inhom_sub (z z' : cocycles X 1) (σ : G) :
    inhom X (z - z') σ = inhom X z σ - inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z - z')).1 1 σ = _
  rw [map_sub]
  rfl

private theorem inhom_add (z z' : cocycles X 1) (σ : G) :
    inhom X (z + z') σ = inhom X z σ + inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z + z')).1 1 σ = _
  rw [map_add]
  rfl

private theorem inhom_zero (σ : G) : inhom X (0 : cocycles X 1) σ = 0 := by
  show ((homogeneousCochains X).iCycles 1 0).1 1 σ = _
  rw [map_zero]
  rfl

private theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    inhom X (n • z) σ = n • inhom X z σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

private theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

private theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X)
    (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

private theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

private noncomputable def mkCocycle (X : TopRep k G) (c : G → X)
    (hc_cont : Continuous c)
    (hc_mul : ∀ σ τ : G, c (σ * τ) = c σ + X.ρ σ (c τ)) : cocycles X 1 := by
  let F : C(G, C(G, X)) := ContinuousMap.curry
    ⟨fun p : G × G => c p.2 - c p.1,
      (hc_cont.comp continuous_snd).sub (hc_cont.comp continuous_fst)⟩
  have hF_inv : F ∈ ((resolution' X).X 1).ρ.invariants := by
    intro g
    ext x y
    show X.ρ g (c (g⁻¹ * y) - c (g⁻¹ * x)) = c y - c x
    have hy := hc_mul g (g⁻¹ * y)
    have hx := hc_mul g (g⁻¹ * x)
    rw [mul_inv_cancel_left] at hy hx
    rw [map_sub]
    have hy' : X.ρ g (c (g⁻¹ * y)) = c y - c g := by
      rw [hy]; abel
    have hx' : X.ρ g (c (g⁻¹ * x)) = c x - c g := by
      rw [hx]; abel
    rw [hy', hx']
    abel
  let s : (homogeneousCochains X).X 1 := ⟨F, hF_inv⟩
  have hs_ker : s ∈ ((homogeneousCochains X).d 1 2).hom.ker := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    ext x y z
    change (((homogeneousCochains X).d 1 2).hom s).1 x y z = 0
    rw [d₁_apply]
    change (c z - c y) - ((c z - c x) - (c y - c x)) = 0
    abel
  exact (cyclesKerIso (homogeneousCochains X) 1).inv ⟨s, hs_ker⟩

private theorem inhom_mkCocycle (X : TopRep k G) (c : G → X)
    (hc_cont : Continuous c)
    (hc_mul : ∀ σ τ : G, c (σ * τ) = c σ + X.ρ σ (c τ)) (σ : G) :
    inhom X (mkCocycle X c hc_cont hc_mul) σ = c σ := by
  have hc1 : c 1 = 0 := by
    have h := hc_mul 1 1
    rw [mul_one, map_one] at h
    change c 1 = c 1 + c 1 at h
    have h0 : c 1 + c 1 - c 1 = c 1 - c 1 := congrArg (· - c 1) h.symm
    simpa using h0
  dsimp only [inhom, mkCocycle]
  rw [iCycles_cyclesKerIso_inv]
  change c σ - c 1 = c σ
  rw [hc1, sub_zero]

private theorem map_π_coeff {X Y : TopRep k G}
    (f : TopRep.res (ContinuousMonoidHom.id G : G →* G) X ⟶ Y) (z : cocycles X 1) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) f 1 (π X 1 z) =
      π Y 1 (cocyclesMap (ContinuousMonoidHom.id G) f 1 z) :=
  ConcreteCategory.congr_hom (π_map (ContinuousMonoidHom.id G) f 1) z

private theorem inhom_cocyclesMap_coeff {X Y : TopRep k G}
    (f : TopRep.res (ContinuousMonoidHom.id G : G →* G) X ⟶ Y) (z : cocycles X 1) (σ : G) :
    inhom Y (cocyclesMap (ContinuousMonoidHom.id G) f 1 z) σ = f.hom (inhom X z σ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap (ContinuousMonoidHom.id G) f) 1) z
  show ((homogeneousCochains Y).iCycles 1
    (cocyclesMap (ContinuousMonoidHom.id G) f 1 z)).1 1 σ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  rfl

end Rep

section ExactCard

private theorem natCard_mul_eq_of_exact {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b) :
    Nat.card A * Nat.card C = Nat.card B := by
  let sec : C → B := fun c => Classical.choose (hg c)
  have hsec : ∀ c : C, g (sec c) = c := fun c => Classical.choose_spec (hg c)
  have hker : ∀ b : B, ∃ a : A, f a = b - sec (g b) := fun b =>
    (hex (b - sec (g b))).mp (by rw [map_sub, hsec, sub_self])
  let e : B ≃ A × C :=
    { toFun := fun b => (Classical.choose (hker b), g b)
      invFun := fun p => f p.1 + sec p.2
      left_inv := fun b => by
        dsimp only
        rw [Classical.choose_spec (hker b)]
        abel
      right_inv := fun p => by
        rcases p with ⟨a, c⟩
        have hg_eq : g (f a + sec c) = c := by
          have hfa : g (f a) = 0 := (hex (f a)).mpr ⟨a, rfl⟩
          rw [map_add, hfa, zero_add, hsec]
        refine Prod.ext ?_ hg_eq
        apply hf
        rw [Classical.choose_spec (hker (f a + sec c)), hg_eq]
        abel }
  rw [← Nat.card_prod, ← Nat.card_congr e]

end ExactCard

section OrbitAndFixed

private theorem coordinate_locallyConstant (x : AlgebraicClosure ℚ) :
    IsLocallyConstant (fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ ↦ σ x) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.isIntegral
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := ℚ) x
  have hc : Continuous (fun τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ ↦ σ⁻¹ * τ) :=
    continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

private theorem orbit_continuous (W : WeierstrassCurve.Affine ℚ)
    (P : (W.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ))) :
    Continuous (fun σ : Field.absoluteGaloisGroup ℚ ↦ W.galoisRepresentation.ρ σ P) := by
  apply IsLocallyConstant.continuous
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    change IsLocallyConstant (fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ ↦
      W.galoisRepresentation.ρ σ (.some x y h))
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_locallyConstant x).eventually_eq σ,
      (coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    have hEq : ∀ {W' : WeierstrassCurve.Affine (AlgebraicClosure ℚ)}
        {x₁ y₁ x₂ y₂ : AlgebraicClosure ℚ}
        {h₁ : W'.Nonsingular x₁ y₁} {h₂ : W'.Nonsingular x₂ y₂},
        x₁ = x₂ → y₁ = y₂ → Affine.Point.some x₁ y₁ h₁ = Affine.Point.some x₂ y₂ h₂ := by
      rintro W' x y _ _ h₁ h₂ rfl rfl
      rfl
    exact hEq hx hy

private noncomputable def ratToGeom (W : WeierstrassCurve.Affine ℚ) :
    W.Point →+ (W.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)) :=
  Affine.Point.map (W' := W) (Algebra.ofId ℚ (AlgebraicClosure ℚ))

private theorem ratToGeom_injective (W : WeierstrassCurve.Affine ℚ) :
    Function.Injective (ratToGeom W) :=
  Affine.Point.map_injective (W' := W) (Algebra.ofId ℚ (AlgebraicClosure ℚ))

private theorem ratToGeom_fixed (W : WeierstrassCurve.Affine ℚ)
    (P : W.Point) (σ : Field.absoluteGaloisGroup ℚ) :
    W.galoisRepresentation.ρ σ (ratToGeom W P) = ratToGeom W P := by
  let σ' : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  have hEq : ∀ {W' : WeierstrassCurve.Affine (AlgebraicClosure ℚ)}
      {x₁ y₁ x₂ y₂ : AlgebraicClosure ℚ}
      {h₁ : W'.Nonsingular x₁ y₁} {h₂ : W'.Nonsingular x₂ y₂},
      x₁ = x₂ → y₁ = y₂ → Affine.Point.some x₁ y₁ h₁ = Affine.Point.some x₂ y₂ h₂ := by
    rintro W' x y _ _ h₁ h₂ rfl rfl
    rfl
  cases P with
  | zero => rfl
  | some x y h =>
    exact hEq (σ'.commutes x) (σ'.commutes y)

private theorem fixed_points_descend (W : WeierstrassCurve.Affine ℚ)
    (P : (W.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)))
    (hf : ∀ σ : Field.absoluteGaloisGroup ℚ, W.galoisRepresentation.ρ σ P = P) :
    ∃ P₀ : W.Point, ratToGeom W P₀ = P := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Normal ℚ (AlgebraicClosure ℚ) := ⟨fun _ => IsAlgClosed.splits _⟩
  have : Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsGalois.mk
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    have hxy : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ x = x ∧ σ y = y := fun σ =>
      Affine.Point.some.inj (hf σ)
    obtain ⟨u, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun σ => (hxy σ).1
    obtain ⟨v, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun σ => (hxy σ).2
    let j := Algebra.ofId ℚ (AlgebraicClosure ℚ)
    have hns : W.Nonsingular u v := (W.baseChange_nonsingular j.injective u v).mp h
    exact ⟨.some u v hns, rfl⟩

end OrbitAndFixed

section KummerExact

variable (E : RatEllipticCurve)
  (ρ_E5 : ContRepresentation ℤ (Field.absoluteGaloisGroup ℚ)
    (LinearMap.ker ((5 : ℤ) • (LinearMap.id :
      E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))))
  (ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _)
    (TopRep.of ρ_E5) ⟶ E.toWeierstrass.galoisRepresentation)

private noncomputable def phi :
    continuousCohomology 1 (TopRep.of ρ_E5) →+
      continuousCohomology 1 E.toWeierstrass.galoisRepresentation :=
  (ContinuousCohomology.map (X := TopRep.of ρ_E5)
    (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom

private noncomputable def Sel5 : AddSubgroup (continuousCohomology 1 (TopRep.of ρ_E5)) :=
  E.toWeierstrass.tateShafarevich.comap (phi E ρ_E5 ι)

private noncomputable def N5 : Submodule ℤ E.toWeierstrass.Point :=
  LinearMap.range ((5 : ℤ) • LinearMap.id : E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)

private noncomputable def Sha5 : AddSubgroup E.toWeierstrass.tateShafarevich where
  carrier := {x : E.toWeierstrass.tateShafarevich | (5 : ℕ) • x = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change (5 : ℕ) • a = 0 at ha
    change (5 : ℕ) • b = 0 at hb
    change (5 : ℕ) • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha => by
    change (5 : ℕ) • a = 0 at ha
    change (5 : ℕ) • (-a) = 0
    rw [smul_neg, ha, neg_zero]

private lemma five_smul_r_eq_zero (a : TopRep.of ρ_E5) : (5 : ℕ) • a = 0 := by
  apply Subtype.ext
  have hP : (5 : ℤ) • a.1 = 0 := a.2
  change (5 : ℕ) • a.1 = 0
  exact (natCast_zsmul a.1 5).symm.trans hP

private lemma five_smul_H1r_eq_zero (x : continuousCohomology 1 (TopRep.of ρ_E5)) :
    (5 : ℕ) • x = 0 := by
  obtain ⟨z, rfl⟩ := π_one_surjective (TopRep.of ρ_E5) x
  rw [← map_nsmul]
  apply π_eq_zero_of_inhom ((5 : ℕ) • z) 0
  intro σ
  rw [inhom_nsmul, five_smul_r_eq_zero E ρ_E5, map_zero, sub_self]

private noncomputable def sel5ToSha5 : Sel5 E ρ_E5 ι →+ Sha5 E where
  toFun x := ⟨⟨phi E ρ_E5 ι x.1, x.2⟩, by
    apply Subtype.ext
    change (5 : ℕ) • phi E ρ_E5 ι x.1 = 0
    rw [← map_nsmul, five_smul_H1r_eq_zero E ρ_E5 x.1, map_zero]⟩
  map_zero' := by
    apply Subtype.ext; apply Subtype.ext
    exact map_zero (phi E ρ_E5 ι)
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext
    exact map_add (phi E ρ_E5 ι) x.1 y.1

private theorem sel5ToSha5_surjective
    (hsurj5 : ∀ P : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)),
      ∃ Q, (5 : ℕ) • Q = P)
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (hι : ∀ P, ι.hom P = P.1) :
    Function.Surjective (sel5ToSha5 E ρ_E5 ι) := by
  let W := E.toWeierstrass
  let G : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := W.galoisRepresentation
  let r : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := TopRep.of ρ_E5
  rintro ⟨⟨y, hyS⟩, hy5⟩
  have hy5' : (5 : ℕ) • y = 0 := congrArg Subtype.val hy5
  obtain ⟨z, rfl⟩ := π_one_surjective G y
  have hz5 : π G 1 ((5 : ℕ) • z) = 0 := by
    rw [map_nsmul]
    exact hy5'
  obtain ⟨R, hR⟩ := inhom_of_π_eq_zero ((5 : ℕ) • z) hz5
  obtain ⟨Q₀, hQ₀⟩ := hsurj5 R
  have hQ₀' : (5 : ℕ) • (Q₀ : G) = R := hQ₀
  have hc_mem : ∀ σ : Field.absoluteGaloisGroup ℚ,
      inhom G z σ - (G.ρ σ Q₀ - Q₀) ∈ LinearMap.ker ((5 : ℤ) • (LinearMap.id : G →ₗ[ℤ] G)) := by
    intro σ
    change (5 : ℤ) • (inhom G z σ - (G.ρ σ Q₀ - Q₀)) = 0
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, natCast_zsmul, smul_sub, smul_sub, ← map_nsmul,
      hQ₀', ← inhom_nsmul, hR σ, sub_self]
  let c₅ : Field.absoluteGaloisGroup ℚ → r := fun σ =>
    ⟨inhom G z σ - (G.ρ σ Q₀ - Q₀), hc_mem σ⟩
  have hc₅_cont : Continuous c₅ :=
    ((continuous_inhom z).sub ((orbit_continuous W Q₀).sub continuous_const)).subtype_mk _
  have hc₅_mul : ∀ σ τ, c₅ (σ * τ) = c₅ σ + r.ρ σ (c₅ τ) := by
    intro σ τ
    apply Subtype.ext
    change inhom G z (σ * τ) - (G.ρ (σ * τ) Q₀ - Q₀) =
      (inhom G z σ - (G.ρ σ Q₀ - Q₀)) + (ρ_E5 σ (c₅ τ)).1
    rw [hρ]
    change inhom G z (σ * τ) - (G.ρ (σ * τ) Q₀ - Q₀) =
      (inhom G z σ - (G.ρ σ Q₀ - Q₀)) + G.ρ σ (inhom G z τ - (G.ρ τ Q₀ - Q₀))
    rw [inhom_mul, map_sub, map_sub, map_mul G.ρ σ τ]
    change _ - (G.ρ σ (G.ρ τ Q₀) - Q₀) = _
    abel
  let z₅ : cocycles r 1 := mkCocycle r c₅ hc₅_cont hc₅_mul
  let x : continuousCohomology 1 r := π r 1 z₅
  have hφx : phi E ρ_E5 ι x = π G 1 z := by
    apply sub_eq_zero.mp
    change ContinuousCohomology.map (ContinuousMonoidHom.id _) ι 1 (π r 1 z₅) - π G 1 z = 0
    rw [map_π_coeff ι z₅, ← map_sub]
    apply π_eq_zero_of_inhom _ (-Q₀)
    intro σ
    rw [inhom_sub, inhom_cocyclesMap_coeff ι z₅ σ, hι, inhom_mkCocycle]
    change (inhom G z σ - (G.ρ σ Q₀ - Q₀)) - inhom G z σ = G.ρ σ (-Q₀) - (-Q₀)
    rw [map_neg]
    abel
  refine ⟨⟨x, by change phi E ρ_E5 ι x ∈ E.toWeierstrass.tateShafarevich; rw [hφx]; exact hyS⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  exact hφx

private noncomputable def mkKummer
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (P : E.toWeierstrass.Point)
    (Q₀ : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)))
    (hQ₀ : (5 : ℕ) • Q₀ = ratToGeom E.toWeierstrass P) :
    cocycles (TopRep.of ρ_E5) 1 := by
  let W := E.toWeierstrass
  let G := W.galoisRepresentation
  let r := TopRep.of ρ_E5
  have hc_mem : ∀ σ : Field.absoluteGaloisGroup ℚ,
      G.ρ σ Q₀ - Q₀ ∈ LinearMap.ker ((5 : ℤ) • (LinearMap.id : G →ₗ[ℤ] G)) := by
    intro σ
    change (5 : ℤ) • (G.ρ σ Q₀ - Q₀) = 0
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, natCast_zsmul, smul_sub, ← map_nsmul,
      hQ₀, ratToGeom_fixed W P σ, sub_self]
  let c : Field.absoluteGaloisGroup ℚ → r := fun σ => ⟨G.ρ σ Q₀ - Q₀, hc_mem σ⟩
  have hc_cont : Continuous c :=
    ((orbit_continuous W Q₀).sub continuous_const).subtype_mk _
  have hc_mul : ∀ σ τ, c (σ * τ) = c σ + r.ρ σ (c τ) := by
    intro σ τ
    apply Subtype.ext
    change G.ρ (σ * τ) Q₀ - Q₀ = (G.ρ σ Q₀ - Q₀) + (ρ_E5 σ (c τ)).1
    rw [hρ]
    change G.ρ (σ * τ) Q₀ - Q₀ = (G.ρ σ Q₀ - Q₀) + G.ρ σ (G.ρ τ Q₀ - Q₀)
    rw [map_sub, map_mul G.ρ σ τ]
    change G.ρ σ (G.ρ τ Q₀) - Q₀ = _
    abel
  exact mkCocycle r c hc_cont hc_mul

private lemma inhom_mkKummer
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (P : E.toWeierstrass.Point)
    (Q₀ : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)))
    (hQ₀ : (5 : ℕ) • Q₀ = ratToGeom E.toWeierstrass P)
    (σ : Field.absoluteGaloisGroup ℚ) :
    (inhom (TopRep.of ρ_E5) (mkKummer E ρ_E5 hρ P Q₀ hQ₀) σ).1 =
      E.toWeierstrass.galoisRepresentation.ρ σ Q₀ - Q₀ := by
  dsimp only [mkKummer]
  rw [inhom_mkCocycle]

private theorem mkKummer_indep
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (P : E.toWeierstrass.Point)
    (Q₁ Q₂ : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)))
    (h₁ : (5 : ℕ) • Q₁ = ratToGeom E.toWeierstrass P)
    (h₂ : (5 : ℕ) • Q₂ = ratToGeom E.toWeierstrass P) :
    π (TopRep.of ρ_E5) 1 (mkKummer E ρ_E5 hρ P Q₁ h₁) =
      π (TopRep.of ρ_E5) 1 (mkKummer E ρ_E5 hρ P Q₂ h₂) := by
  let G := E.toWeierstrass.galoisRepresentation
  let r := TopRep.of ρ_E5
  apply sub_eq_zero.mp
  rw [← map_sub]
  have ha : Q₁ - Q₂ ∈ LinearMap.ker ((5 : ℤ) • (LinearMap.id : G →ₗ[ℤ] G)) := by
    change (5 : ℤ) • (Q₁ - Q₂) = 0
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, natCast_zsmul, smul_sub, h₁, h₂, sub_self]
  apply π_eq_zero_of_inhom (mkKummer E ρ_E5 hρ P Q₁ h₁ - mkKummer E ρ_E5 hρ P Q₂ h₂)
    (⟨Q₁ - Q₂, ha⟩ : r)
  intro σ
  apply Subtype.ext
  rw [inhom_sub]
  change (inhom r (mkKummer E ρ_E5 hρ P Q₁ h₁) σ).1 - (inhom r (mkKummer E ρ_E5 hρ P Q₂ h₂) σ).1 =
    (ρ_E5 σ ⟨Q₁ - Q₂, ha⟩).1 - (Q₁ - Q₂)
  rw [inhom_mkKummer, inhom_mkKummer, hρ]
  change (G.ρ σ Q₁ - Q₁) - (G.ρ σ Q₂ - Q₂) = G.ρ σ (Q₁ - Q₂) - (Q₁ - Q₂)
  rw [map_sub]
  abel

private theorem mkKummer_ker_phi
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (hι : ∀ P, ι.hom P = P.1)
    (P : E.toWeierstrass.Point)
    (Q₀ : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)))
    (hQ₀ : (5 : ℕ) • Q₀ = ratToGeom E.toWeierstrass P) :
    phi E ρ_E5 ι (π (TopRep.of ρ_E5) 1 (mkKummer E ρ_E5 hρ P Q₀ hQ₀)) = 0 := by
  change ContinuousCohomology.map (ContinuousMonoidHom.id _) ι 1
    (π (TopRep.of ρ_E5) 1 (mkKummer E ρ_E5 hρ P Q₀ hQ₀)) = 0
  rw [map_π_coeff ι]
  apply π_eq_zero_of_inhom _ Q₀
  intro σ
  rw [inhom_cocyclesMap_coeff ι, hι, inhom_mkKummer]

private noncomputable def kummerRaw
    (hsurj5 : ∀ P : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)),
      ∃ Q, (5 : ℕ) • Q = P)
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (P : E.toWeierstrass.Point) : continuousCohomology 1 (TopRep.of ρ_E5) :=
  π (TopRep.of ρ_E5) 1 (mkKummer E ρ_E5 hρ P
    (Classical.choose (hsurj5 (ratToGeom E.toWeierstrass P)))
    (Classical.choose_spec (hsurj5 (ratToGeom E.toWeierstrass P))))

private theorem kummerRaw_eq
    (hsurj5 : ∀ P : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)),
      ∃ Q, (5 : ℕ) • Q = P)
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (P : E.toWeierstrass.Point)
    (Q₀ : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)))
    (hQ₀ : (5 : ℕ) • Q₀ = ratToGeom E.toWeierstrass P) :
    kummerRaw E ρ_E5 hsurj5 hρ P = π (TopRep.of ρ_E5) 1 (mkKummer E ρ_E5 hρ P Q₀ hQ₀) :=
  mkKummer_indep E ρ_E5 hρ P _ Q₀ _ hQ₀

private noncomputable def kummerPointHom
    (hsurj5 : ∀ P : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)),
      ∃ Q, (5 : ℕ) • Q = P)
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (hι : ∀ P, ι.hom P = P.1) :
    E.toWeierstrass.Point →+ Sel5 E ρ_E5 ι where
  toFun P := ⟨kummerRaw E ρ_E5 hsurj5 hρ P, by
    change phi E ρ_E5 ι (kummerRaw E ρ_E5 hsurj5 hρ P) ∈ E.toWeierstrass.tateShafarevich
    rw [kummerRaw, mkKummer_ker_phi E ρ_E5 ι hρ hι]
    exact E.toWeierstrass.tateShafarevich.zero_mem⟩
  map_zero' := by
    let W := E.toWeierstrass
    let G := W.galoisRepresentation
    let r := TopRep.of ρ_E5
    apply Subtype.ext
    change kummerRaw E ρ_E5 hsurj5 hρ 0 = 0
    have h0 : (5 : ℕ) • (0 : G) = ratToGeom W 0 := by simp
    rw [kummerRaw_eq E ρ_E5 hsurj5 hρ 0 0 h0]
    apply π_eq_zero_of_inhom (mkKummer E ρ_E5 hρ 0 0 h0) (0 : r)
    intro σ
    rw [map_zero (r.ρ σ), sub_self]
    apply Subtype.ext
    change (inhom r (mkKummer E ρ_E5 hρ 0 0 h0) σ).1 = 0
    rw [inhom_mkKummer]
    change G.ρ σ 0 - 0 = 0
    rw [map_zero (G.ρ σ), sub_self]
  map_add' P₁ P₂ := by
    let W := E.toWeierstrass
    let G := W.galoisRepresentation
    let r := TopRep.of ρ_E5
    apply Subtype.ext
    change kummerRaw E ρ_E5 hsurj5 hρ (P₁ + P₂) =
      kummerRaw E ρ_E5 hsurj5 hρ P₁ + kummerRaw E ρ_E5 hsurj5 hρ P₂
    obtain ⟨Q₁, hQ₁⟩ := hsurj5 (ratToGeom W P₁)
    obtain ⟨Q₂, hQ₂⟩ := hsurj5 (ratToGeom W P₂)
    have hQ₁₂ : (5 : ℕ) • (Q₁ + Q₂ : G) = ratToGeom W (P₁ + P₂) := by
      rw [smul_add, map_add, hQ₁, hQ₂]
    rw [kummerRaw_eq E ρ_E5 hsurj5 hρ (P₁ + P₂) (Q₁ + Q₂) hQ₁₂,
      kummerRaw_eq E ρ_E5 hsurj5 hρ P₁ Q₁ hQ₁,
      kummerRaw_eq E ρ_E5 hsurj5 hρ P₂ Q₂ hQ₂]
    apply sub_eq_zero.mp
    rw [← map_add, ← map_sub]
    apply π_eq_zero_of_inhom _ (0 : r)
    intro σ
    rw [map_zero (r.ρ σ), sub_self]
    apply Subtype.ext
    rw [inhom_sub, inhom_add]
    change (inhom r (mkKummer E ρ_E5 hρ (P₁ + P₂) (Q₁ + Q₂) hQ₁₂) σ).1 -
      ((inhom r (mkKummer E ρ_E5 hρ P₁ Q₁ hQ₁) σ).1 +
        (inhom r (mkKummer E ρ_E5 hρ P₂ Q₂ hQ₂) σ).1) = 0
    rw [inhom_mkKummer, inhom_mkKummer, inhom_mkKummer]
    change (G.ρ σ (Q₁ + Q₂) - (Q₁ + Q₂)) - ((G.ρ σ Q₁ - Q₁) + (G.ρ σ Q₂ - Q₂)) = 0
    rw [map_add]
    abel

private theorem kummerPointHom_ker
    (hsurj5 : ∀ P : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)),
      ∃ Q, (5 : ℕ) • Q = P)
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (hι : ∀ P, ι.hom P = P.1)
    (P : E.toWeierstrass.Point) :
    kummerPointHom E ρ_E5 ι hsurj5 hρ hι P = 0 ↔ P ∈ N5 E := by
  let W := E.toWeierstrass
  let G := W.galoisRepresentation
  let r := TopRep.of ρ_E5
  constructor
  · intro hP
    have hP' : kummerRaw E ρ_E5 hsurj5 hρ P = 0 := congrArg Subtype.val hP
    obtain ⟨Q₀, hQ₀⟩ := hsurj5 (ratToGeom W P)
    rw [kummerRaw_eq E ρ_E5 hsurj5 hρ P Q₀ hQ₀] at hP'
    obtain ⟨a, ha⟩ := inhom_of_π_eq_zero (mkKummer E ρ_E5 hρ P Q₀ hQ₀) hP'
    have hfix : ∀ σ : Field.absoluteGaloisGroup ℚ, G.ρ σ (Q₀ - a.1) = Q₀ - a.1 := by
      intro σ
      have hσ := congrArg Subtype.val (ha σ)
      rw [inhom_mkKummer] at hσ
      change G.ρ σ Q₀ - Q₀ = (ρ_E5 σ a).1 - a.1 at hσ
      rw [hρ] at hσ
      rw [map_sub]
      have hsub : (G.ρ σ Q₀ - G.ρ σ a.1) - (Q₀ - a.1) = (G.ρ σ Q₀ - Q₀) - (G.ρ σ a.1 - a.1) := by
        abel
      exact sub_eq_zero.mp (hsub.trans (sub_eq_zero.mpr hσ))
    obtain ⟨P₁, hP₁⟩ := fixed_points_descend W (Q₀ - a.1) hfix
    refine ⟨P₁, ?_⟩
    apply ratToGeom_injective W
    change ratToGeom W ((5 : ℤ) • P₁) = ratToGeom W P
    rw [map_zsmul, hP₁, smul_sub]
    have ha5 : (5 : ℤ) • a.1 = 0 := a.2
    rw [ha5, sub_zero, show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, natCast_zsmul, hQ₀]
  · rintro ⟨P₁, rfl⟩
    apply Subtype.ext
    change kummerRaw E ρ_E5 hsurj5 hρ ((5 : ℤ) • P₁) = 0
    have hQ₁ : (5 : ℕ) • ratToGeom W P₁ = ratToGeom W ((5 : ℤ) • P₁) := by
      rw [map_zsmul, show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, natCast_zsmul]
    rw [kummerRaw_eq E ρ_E5 hsurj5 hρ _ (ratToGeom W P₁) hQ₁]
    apply π_eq_zero_of_inhom (mkKummer E ρ_E5 hρ _ (ratToGeom W P₁) hQ₁) (0 : r)
    intro σ
    rw [map_zero (r.ρ σ), sub_self]
    apply Subtype.ext
    change (inhom r (mkKummer E ρ_E5 hρ _ (ratToGeom W P₁) hQ₁) σ).1 = 0
    rw [inhom_mkKummer]
    change G.ρ σ (ratToGeom W P₁) - ratToGeom W P₁ = 0
    rw [ratToGeom_fixed W P₁ σ, sub_self]

private noncomputable def kummerQuotHom
    (hsurj5 : ∀ P : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)),
      ∃ Q, (5 : ℕ) • Q = P)
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (hι : ∀ P, ι.hom P = P.1) :
    (E.toWeierstrass.Point ⧸ N5 E) →+ Sel5 E ρ_E5 ι :=
  ((N5 E).liftQ (kummerPointHom E ρ_E5 ι hsurj5 hρ hι).toIntLinearMap (fun P hP => by
    rw [LinearMap.mem_ker]
    exact (kummerPointHom_ker E ρ_E5 ι hsurj5 hρ hι P).mpr hP)).toAddMonoidHom

private theorem kummerQuotHom_injective
    (hsurj5 : ∀ P : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)),
      ∃ Q, (5 : ℕ) • Q = P)
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (hι : ∀ P, ι.hom P = P.1) :
    Function.Injective (kummerQuotHom E ρ_E5 ι hsurj5 hρ hι) := by
  intro q₁ q₂ hq
  obtain ⟨P₁, rfl⟩ := (N5 E).mkQ_surjective q₁
  obtain ⟨P₂, rfl⟩ := (N5 E).mkQ_surjective q₂
  have hsub : kummerPointHom E ρ_E5 ι hsurj5 hρ hι (P₁ - P₂) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hq
  have hmem : P₁ - P₂ ∈ N5 E := (kummerPointHom_ker E ρ_E5 ι hsurj5 hρ hι (P₁ - P₂)).mp hsub
  have h0 : (N5 E).mkQ (P₁ - P₂) = 0 := (Submodule.Quotient.mk_eq_zero (N5 E)).mpr hmem
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

private theorem kummer_exact
    (hsurj5 : ∀ P : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)),
      ∃ Q, (5 : ℕ) • Q = P)
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (hι : ∀ P, ι.hom P = P.1)
    (x : Sel5 E ρ_E5 ι) :
    sel5ToSha5 E ρ_E5 ι x = 0 ↔
      ∃ q : E.toWeierstrass.Point ⧸ N5 E, kummerQuotHom E ρ_E5 ι hsurj5 hρ hι q = x := by
  let W := E.toWeierstrass
  let G := W.galoisRepresentation
  let r := TopRep.of ρ_E5
  constructor
  · intro hgx
    have hφx : phi E ρ_E5 ι x.1 = 0 := congrArg (fun t => t.1.1) hgx
    obtain ⟨z₅, hz₅⟩ := π_one_surjective r x.1
    have hzG : π G 1 (cocyclesMap (ContinuousMonoidHom.id _) ι 1 z₅) = 0 := by
      rw [← map_π_coeff ι z₅, hz₅]
      exact hφx
    obtain ⟨Q₀, hQ₀⟩ := inhom_of_π_eq_zero _ hzG
    have hfix : ∀ σ : Field.absoluteGaloisGroup ℚ, G.ρ σ ((5 : ℕ) • Q₀) = (5 : ℕ) • Q₀ := by
      intro σ
      have hσ := hQ₀ σ
      rw [inhom_cocyclesMap_coeff ι z₅ σ, hι] at hσ
      have h5 : (5 : ℕ) • (inhom r z₅ σ).1 = 0 :=
        congrArg Subtype.val (five_smul_r_eq_zero E ρ_E5 (inhom r z₅ σ))
      have h5' := congrArg (fun v => (5 : ℕ) • v) hσ
      rw [h5, smul_sub, ← map_nsmul] at h5'
      exact sub_eq_zero.mp h5'.symm
    obtain ⟨P, hP⟩ := fixed_points_descend W ((5 : ℕ) • Q₀) hfix
    refine ⟨(N5 E).mkQ P, ?_⟩
    apply Subtype.ext
    change kummerRaw E ρ_E5 hsurj5 hρ P = x.1
    rw [kummerRaw_eq E ρ_E5 hsurj5 hρ P Q₀ hP.symm, ← hz₅]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply π_eq_zero_of_inhom _ (0 : r)
    intro σ
    rw [map_zero (r.ρ σ), sub_self]
    apply Subtype.ext
    rw [inhom_sub]
    change (inhom r (mkKummer E ρ_E5 hρ P Q₀ hP.symm) σ).1 - (inhom r z₅ σ).1 = 0
    rw [inhom_mkKummer]
    have hσ := hQ₀ σ
    rw [inhom_cocyclesMap_coeff ι z₅ σ, hι] at hσ
    change (G.ρ σ Q₀ - Q₀) - (inhom r z₅ σ).1 = 0
    rw [hσ, sub_self]
  · rintro ⟨q, rfl⟩
    obtain ⟨P, rfl⟩ := (N5 E).mkQ_surjective q
    apply Subtype.ext; apply Subtype.ext
    change phi E ρ_E5 ι (kummerRaw E ρ_E5 hsurj5 hρ P) = 0
    rw [kummerRaw]
    exact mkKummer_ker_phi E ρ_E5 ι hρ hι P _ _

theorem kummer_bound
    (hsurj5 : ∀ P : (E.toWeierstrass.galoisRepresentation : TopRep ℤ (Field.absoluteGaloisGroup ℚ)),
      ∃ Q, (5 : ℕ) • Q = P)
    (hρ : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : LinearMap.ker ((5 : ℤ) • (LinearMap.id :
        E.toWeierstrass.galoisRepresentation →ₗ[ℤ] E.toWeierstrass.galoisRepresentation))),
      (ρ_E5 σ P).1 = E.toWeierstrass.galoisRepresentation.ρ σ P.1)
    (hι : ∀ P, ι.hom P = P.1) :
    Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
    Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0} ≤
      Nat.card (E.toWeierstrass.tateShafarevich.comap
        (ContinuousCohomology.map (X := TopRep.of ρ_E5)
          (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom) := by
  have hcard := natCard_mul_eq_of_exact
    (kummerQuotHom E ρ_E5 ι hsurj5 hρ hι)
    (sel5ToSha5 E ρ_E5 ι)
    (kummerQuotHom_injective E ρ_E5 ι hsurj5 hρ hι)
    (sel5ToSha5_surjective E ρ_E5 ι hsurj5 hρ hι)
    (kummer_exact E ρ_E5 ι hsurj5 hρ hι)
  have hSha5_card : Nat.card ↥(Sha5 E) =
      Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  rw [hSha5_card] at hcard
  exact le_of_eq hcard

end KummerExact

end ScratchKummer

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1.H1 := by
  intro E
  exact OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H1.ScratchKummer.kummer_bound E _ _
    (fun P => (OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H1.OMA_B6_H1.target_H1 E.toWeierstrass 5 (by decide)).1 P)
    (fun _ _ => rfl) (fun _ => rfl)
