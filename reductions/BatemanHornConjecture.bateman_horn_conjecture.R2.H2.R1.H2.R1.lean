import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R2_H2_R1
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Finite.Basic

/-
Structural family decomposition and algebraic admissibility reduction of
`BatemanHornConjecture.bateman_horn_conjecture.R2.H2.R1.H2`
(multi-polynomial `2 ≤ S.card` Bateman-Horn discrete log-weighted Cesàro mean).

Author: Xavier Butler (with AI research assistance).

Unconditionally proves:
1. Universal degree positivity (`∀ f ∈ S, 1 ≤ f.natDegree`), positivity of
   `DegreesProduct S`, and nonlinear constant-term non-vanishing
   (`∀ f ∈ S, 2 ≤ f.natDegree → f.coeff 0 ≠ 0`).
2. Exact local admissibility (`∀ p : ℕ, p.Prime → OmegaP S p < p`) from
   `SchinzelCondition S` via `ZMod p` cardinality.
3. Exact pairwise Bézout resultant identity: any two distinct Bunyakovsky
   polynomials `f, g ∈ S` possess `U, V : ℤ[X]` and `R : ℤ` with `R ≠ 0` and
   `U * f + V * g = C R` (via Gauss's lemma, irreducibility over `ℚ[X]`, and
   denominator clearing).
4. Simultaneous eventual positivity (`∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ f ∈ S, 0 < f.eval (n : ℤ)`).

Splits the multi-polynomial Bateman-Horn Cesàro mean cleanly into:
- `H1`: linear prime `k`-tuples (`∀ f ∈ S, f.natDegree = 1`, Hardy-Littlewood regime),
- `H2`: mixed linear-nonlinear families (`(∃ f ∈ S, f.natDegree = 1) ∧ (∃ g ∈ S, 2 ≤ g.natDegree)`),
- `H3`: purely nonlinear simultaneous-prime families (`∀ f ∈ S, 2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0`).
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2_H2_R1_H2_R1

open Polynomial Filter Topology BatemanHornConjecture

private lemma natDegree_pos_of_bunyakovsky {f : ℤ[X]} (hb : BunyakovskyCondition f) :
    1 ≤ f.natDegree := by
  have h1 : (1 : WithBot ℕ) ≤ f.degree := hb.1
  have hne : f ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at h1
    exact not_le_of_gt (WithBot.bot_lt_coe 1) h1
  rw [degree_eq_natDegree hne] at h1
  exact WithBot.coe_le_coe.mp h1

private lemma coeff_zero_ne_zero_of_deg_ge_two {f : ℤ[X]}
    (hb : BunyakovskyCondition f) (hd : 2 ≤ f.natDegree) : f.coeff 0 ≠ 0 := by
  intro h0
  have hdvd : (X : ℤ[X]) ∣ f := Polynomial.X_dvd_iff.mpr h0
  rcases hdvd with ⟨g, hg⟩
  rcases hb.2.1.isUnit_or_isUnit hg with hX | hgU
  · have hdegX : (X : ℤ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hX
    rw [Polynomial.natDegree_X] at hdegX
    omega
  · have hdegg : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgU
    have hg0 : g ≠ 0 := hgU.ne_zero
    have hdegf : f.natDegree = (X : ℤ[X]).natDegree + g.natDegree := by
      rw [hg, Polynomial.natDegree_mul Polynomial.X_ne_zero hg0]
    rw [Polynomial.natDegree_X, hdegg] at hdegf
    omega

private lemma omegaP_lt_prime_of_schinzel {S : Finset ℤ[X]}
    (hs : SchinzelCondition S) {p : ℕ} (hp : p.Prime) :
    OmegaP S p < p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hs p hp
  let Rset : Set (ZMod p) :=
    {r : ZMod p | ∃ f ∈ S, (f.map (Int.castRingHom (ZMod p))).eval r = 0}
  have hnotmem : ((n : ℤ) : ZMod p) ∉ Rset := by
    rintro ⟨f, hfS, hev⟩
    have h1 : ((f.eval (n : ℤ) : ℤ) : ZMod p) = 0 := by
      simpa [Polynomial.eval_map, Polynomial.eval₂_at_intCast] using hev
    have hdvd : (p : ℤ) ∣ f.eval (n : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    exact hn f hfS hdvd
  have hss : Rset ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun htop =>
    hnotmem (htop.symm ▸ Set.mem_univ _)
  have hlt : Rset.ncard < (Set.univ : Set (ZMod p)).ncard :=
    Set.ncard_lt_ncard hss Set.finite_univ
  simpa [OmegaP, Rset, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] using hlt

private lemma eventually_eval_pos_of_bunyakovsky {f : ℤ[X]} (hb : BunyakovskyCondition f) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 < f.eval (n : ℤ) := by
  have hd : 1 ≤ f.natDegree := natDegree_pos_of_bunyakovsky hb
  let d := f.natDegree
  let B : ℤ := ∑ i ∈ Finset.range d, |f.coeff i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨B.toNat + 1, fun n hn => ?_⟩
  have hn_pos : (1 : ℤ) ≤ (n : ℤ) := by omega
  have hBn : B < (n : ℤ) := by omega
  have heval : f.eval (n : ℤ) =
      f.leadingCoeff * (n : ℤ) ^ d + ∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have htail : |∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i| ≤ B * (n : ℤ) ^ (d - 1) := by
    calc
      |∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i|
          ≤ ∑ i ∈ Finset.range d, |f.coeff i * (n : ℤ) ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |f.coeff i| * (n : ℤ) ^ (d - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hilt : i < d := Finset.mem_range.mp hi
        rw [abs_mul, abs_of_nonneg (pow_nonneg (show (0 : ℤ) ≤ (n : ℤ) by omega) i)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn_pos (by omega)) (abs_nonneg _)
      _ = B * (n : ℤ) ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have hlead1 : (1 : ℤ) ≤ f.leadingCoeff := hb.2.2
  have hpow_pos : (0 : ℤ) < (n : ℤ) ^ (d - 1) := pow_pos (by omega) _
  have hdom : B * (n : ℤ) ^ (d - 1) < f.leadingCoeff * (n : ℤ) ^ d := by
    have hpow_eq : (n : ℤ) ^ d = (n : ℤ) * (n : ℤ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [hpow_eq]
    have h1 : B * (n : ℤ) ^ (d - 1) < (n : ℤ) * (n : ℤ) ^ (d - 1) :=
      mul_lt_mul_of_pos_right hBn hpow_pos
    have h2 : (n : ℤ) * (n : ℤ) ^ (d - 1) ≤ f.leadingCoeff * ((n : ℤ) * (n : ℤ) ^ (d - 1)) :=
      le_mul_of_one_le_left (mul_nonneg (by omega) hpow_pos.le) hlead1
    linarith
  have hlo := neg_abs_le (∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i)
  linarith

private lemma eventually_eval_pos_finset {S : Finset ℤ[X]}
    (hb : ∀ f ∈ S, BunyakovskyCondition f) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ f ∈ S, 0 < f.eval (n : ℤ) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, fun _ _ _ hf => False.elim (Finset.notMem_empty _ hf)⟩
  | @insert g S hg ih =>
    obtain ⟨N₁, hN₁⟩ := eventually_eval_pos_of_bunyakovsky (hb g (Finset.mem_insert_self g S))
    obtain ⟨N₂, hN₂⟩ := ih fun f hf => hb f (Finset.mem_insert_of_mem hf)
    refine ⟨max N₁ N₂, fun n hn f hf => ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hfS
    · exact hN₁ n ((le_max_left N₁ N₂).trans hn)
    · exact hN₂ n ((le_max_right N₁ N₂).trans hn) f hfS

private lemma pairwise_bezout_of_bunyakovsky {f g : ℤ[X]}
    (hf : BunyakovskyCondition f) (hg : BunyakovskyCondition g) (hne : f ≠ g) :
    ∃ U V : ℤ[X], ∃ R : ℤ, R ≠ 0 ∧ U * f + V * g = C R := by
  have hpf : f.IsPrimitive := hf.2.1.isPrimitive (by have := natDegree_pos_of_bunyakovsky hf; omega)
  have hpg : g.IsPrimitive := hg.2.1.isPrimitive (by have := natDegree_pos_of_bunyakovsky hg; omega)
  have hirrfQ : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hp := hpf)).mp hf.2.1
  have hirrgQ : Irreducible (g.map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hp := hpg)).mp hg.2.1
  have hcopQ : IsCoprime (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ)) := by
    by_contra hnc
    set dQ := EuclideanDomain.gcd (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ))
    have hdvd_f : dQ ∣ f.map (algebraMap ℤ ℚ) := EuclideanDomain.gcd_dvd_left _ _
    have hdvd_g : dQ ∣ g.map (algebraMap ℤ ℚ) := EuclideanDomain.gcd_dvd_right _ _
    have hdvd : f.map (algebraMap ℤ ℚ) ∣ g.map (algebraMap ℤ ℚ) := by
      rcases hdvd_f with ⟨w, hw⟩
      rcases hirrfQ.isUnit_or_isUnit hw with hdU | hwU
      · exfalso
        apply hnc
        obtain ⟨u, hu⟩ := hdU
        refine ⟨EuclideanDomain.gcdA (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ)) * (u⁻¹ : ℚ[X]ˣ),
          EuclideanDomain.gcdB (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ)) * (u⁻¹ : ℚ[X]ˣ), ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ))
        calc
          EuclideanDomain.gcdA _ _ * ↑u⁻¹ * f.map (algebraMap ℤ ℚ) +
              EuclideanDomain.gcdB _ _ * ↑u⁻¹ * g.map (algebraMap ℤ ℚ)
              = (f.map (algebraMap ℤ ℚ) * EuclideanDomain.gcdA _ _ +
                  g.map (algebraMap ℤ ℚ) * EuclideanDomain.gcdB _ _) * ↑u⁻¹ := by ring
          _ = dQ * ↑u⁻¹ := by rw [← hbez]
          _ = ↑u * ↑u⁻¹ := by rw [hu]
          _ = 1 := Units.mul_inv u
      · rcases hdvd_g with ⟨v, hv⟩
        obtain ⟨u, hu⟩ := hwU
        refine ⟨↑u⁻¹ * v, ?_⟩
        rw [hv, hw]
        calc
          dQ * v = dQ * (↑u * ↑u⁻¹) * v := by rw [Units.mul_inv, mul_one]
          _ = dQ * ↑u * (↑u⁻¹ * v) := by ring
          _ = dQ * w * (↑u⁻¹ * v) := by rw [hu]
    have hass : Associated (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ)) :=
      hirrfQ.associated_of_dvd hirrgQ hdvd
    rcases hass with ⟨u, hu⟩
    have hu_deg : (u : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have huC : (u : ℚ[X]) = Polynomial.C ((u : ℚ[X]).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hu_deg
    set q : ℚ := (u : ℚ[X]).coeff 0
    have hfgQ : f.map (algebraMap ℤ ℚ) * Polynomial.C q = g.map (algebraMap ℤ ℚ) := by
      rw [← huC]
      exact hu
    have hcast_eq : (Polynomial.C q.num * f).map (algebraMap ℤ ℚ) =
        (Polynomial.C (q.den : ℤ) * g).map (algebraMap ℤ ℚ) := by
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, ← hfgQ]
      have hq_mul : (q.den : ℚ) * q = (q.num : ℚ) := by
        rw [mul_comm, Rat.mul_den_eq_num]
      change Polynomial.C (q.num : ℚ) * f.map (algebraMap ℤ ℚ) =
        Polynomial.C (q.den : ℚ) * (f.map (algebraMap ℤ ℚ) * Polynomial.C q)
      rw [← hq_mul, map_mul]
      ring
    have hfgZ : Polynomial.C q.num * f = Polynomial.C (q.den : ℤ) * g := by
      ext k
      have hk := congrArg (fun p : ℚ[X] => p.coeff k) hcast_eq
      simp only [Polynomial.coeff_map, eq_intCast, Int.cast_inj] at hk
      exact hk
    have hden_pos : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
    have hlead_eq := congrArg Polynomial.leadingCoeff hfgZ
    simp only [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlead_eq
    have hnum_pos : 0 < q.num := by
      have hprod_pos : 0 < (q.den : ℤ) * g.leadingCoeff := mul_pos hden_pos hg.2.2
      rw [← hlead_eq] at hprod_pos
      nlinarith [hf.2.2]
    have hcont_eq := congrArg Polynomial.content hfgZ
    rw [Polynomial.content_C_mul, Polynomial.content_C_mul, hpf.content_eq_one, hpg.content_eq_one,
      mul_one, mul_one] at hcont_eq
    have hnum_eq_den : q.num = (q.den : ℤ) := by
      rw [Int.normalize_of_nonneg hnum_pos.le, Int.normalize_of_nonneg hden_pos.le] at hcont_eq
      exact hcont_eq
    rw [hnum_eq_den] at hfgZ
    have hCne : Polynomial.C (q.den : ℤ) ≠ 0 := Polynomial.C_ne_zero.mpr hden_pos.ne'
    exact hne (mul_left_cancel₀ hCne hfgZ)
  obtain ⟨A, B, hAB⟩ := hcopQ
  let dA : ℕ := ∏ i ∈ A.support, (A.coeff i).den
  let dB : ℕ := ∏ i ∈ B.support, (B.coeff i).den
  let D : ℕ := dA * dB
  have hDpos : 0 < D := mul_pos (Finset.prod_pos fun i _ => (A.coeff i).den_pos)
    (Finset.prod_pos fun i _ => (B.coeff i).den_pos)
  have hclear : ∀ (P : ℚ[X]) (M : ℕ), (∀ i ∈ P.support, (P.coeff i).den ∣ M) →
      ∃ Q : ℤ[X], Q.map (algebraMap ℤ ℚ) = C (M : ℚ) * P := by
    intro P M hM
    refine ⟨∑ i ∈ P.support, Polynomial.monomial i ((P.coeff i).num * ((M / (P.coeff i).den : ℕ) : ℤ)), ?_⟩
    ext k
    simp only [Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.coeff_C_mul]
    by_cases hk : k ∈ P.support
    · rw [if_pos hk]
      have hdvd := hM k hk
      have hden_ne : ((P.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff k).den_pos.ne'
      have hdiv : ((M / (P.coeff k).den : ℕ) : ℚ) * ((P.coeff k).den : ℚ) = (M : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hrat : (P.coeff k) * ((P.coeff k).den : ℚ) = ((P.coeff k).num : ℚ) :=
        Rat.mul_den_eq_num (P.coeff k)
      calc
        ((P.coeff k).num : ℚ) * ((M / (P.coeff k).den : ℕ) : ℚ)
            = ((P.coeff k) * ((P.coeff k).den : ℚ)) * ((M / (P.coeff k).den : ℕ) : ℚ) := by rw [hrat]
        _ = (P.coeff k) * (((M / (P.coeff k).den : ℕ) : ℚ) * ((P.coeff k).den : ℚ)) := by ring
        _ = (M : ℚ) * P.coeff k := by rw [hdiv, mul_comm]
    · rw [if_neg hk]
      rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
  obtain ⟨U, hU⟩ := hclear A D fun i hi =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun j => (A.coeff j).den) hi) dB
  obtain ⟨V, hV⟩ := hclear B D fun i hi =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (B.coeff j).den) hi) dA
  refine ⟨U, V, (D : ℤ), Int.natCast_ne_zero.mpr hDpos.ne', ?_⟩
  ext k
  have hmap_eq : (U * f + V * g).map (algebraMap ℤ ℚ) = (C (D : ℤ)).map (algebraMap ℤ ℚ) := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hU, hV, Polynomial.map_C]
    calc
      C (D : ℚ) * A * f.map (algebraMap ℤ ℚ) + C (D : ℚ) * B * g.map (algebraMap ℤ ℚ)
          = C (D : ℚ) * (A * f.map (algebraMap ℤ ℚ) + B * g.map (algebraMap ℤ ℚ)) := by ring
      _ = C (D : ℚ) * 1 := by rw [hAB]
      _ = C ((D : ℤ) : ℚ) := by simp
  have hk := congrArg (fun p : ℚ[X] => p.coeff k) hmap_eq
  simp only [Polynomial.coeff_map, eq_intCast, Int.cast_inj] at hk
  exact hk

/-- Linear prime `k`-tuples (`2 ≤ S.card`, `∀ f ∈ S, f.natDegree = 1`, Hardy-Littlewood
`k`-tuple regime) carrying local admissibility, pairwise Bézout resultant identity,
and simultaneous eventual positivity. -/
def H1 : Prop :=
  ∀ S : Finset ℤ[X], 2 ≤ S.card → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S →
    (∀ f ∈ S, f.natDegree = 1) →
    (∀ p : ℕ, p.Prime → OmegaP S p < p) →
    (∀ f ∈ S, ∀ g ∈ S, f ≠ g → ∃ U V : ℤ[X], ∃ R : ℤ, R ≠ 0 ∧ U * f + V * g = C R) →
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ f ∈ S, 0 < f.eval (n : ℤ)) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      Tendsto (fun N : ℕ =>
        (∑ m ∈ Finset.Ico 1 N,
          (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log (m : ℝ)) ^ S.card) / (N : ℝ) ^ 2)
        atTop (𝓝 ((C / (DegreesProduct S : ℝ)) / 2))

/-- Mixed linear-nonlinear simultaneous-prime families (`2 ≤ S.card`, containing both
a degree-1 polynomial and a polynomial of degree `≥ 2`) carrying local admissibility,
pairwise Bézout resultant identity, and simultaneous eventual positivity. -/
def H2 : Prop :=
  ∀ S : Finset ℤ[X], 2 ≤ S.card → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S →
    (∃ f ∈ S, f.natDegree = 1) → (∃ g ∈ S, 2 ≤ g.natDegree) →
    (∀ f ∈ S, 2 ≤ f.natDegree → f.coeff 0 ≠ 0) →
    (∀ p : ℕ, p.Prime → OmegaP S p < p) →
    (∀ f ∈ S, ∀ g ∈ S, f ≠ g → ∃ U V : ℤ[X], ∃ R : ℤ, R ≠ 0 ∧ U * f + V * g = C R) →
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ f ∈ S, 0 < f.eval (n : ℤ)) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      Tendsto (fun N : ℕ =>
        (∑ m ∈ Finset.Ico 1 N,
          (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log (m : ℝ)) ^ S.card) / (N : ℝ) ^ 2)
        atTop (𝓝 ((C / (DegreesProduct S : ℝ)) / 2))

/-- Purely nonlinear simultaneous-prime families (`2 ≤ S.card`, `∀ f ∈ S, 2 ≤ f.natDegree`
and `f.coeff 0 ≠ 0`) carrying local admissibility, pairwise Bézout resultant identity,
and simultaneous eventual positivity. -/
def H3 : Prop :=
  ∀ S : Finset ℤ[X], 2 ≤ S.card → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S →
    (∀ f ∈ S, 2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0) →
    (∀ p : ℕ, p.Prime → OmegaP S p < p) →
    (∀ f ∈ S, ∀ g ∈ S, f ≠ g → ∃ U V : ℤ[X], ∃ R : ℤ, R ≠ 0 ∧ U * f + V * g = C R) →
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ f ∈ S, 0 < f.eval (n : ℤ)) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      Tendsto (fun N : ℕ =>
        (∑ m ∈ Finset.Ico 1 N,
          (CountSimultaneousPrimes S (m : ℝ) : ℝ) * (Real.log (m : ℝ)) ^ S.card) / (N : ℝ) ^ 2)
        atTop (𝓝 ((C / (DegreesProduct S : ℝ)) / 2))

theorem main : H1 → H2 → H3 →
    OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 h3 S hcard hb hs C hC hprod
  have hadm : ∀ p : ℕ, p.Prime → OmegaP S p < p := fun p hp =>
    omegaP_lt_prime_of_schinzel hs hp
  have hbez : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
      ∃ U V : ℤ[X], ∃ R : ℤ, R ≠ 0 ∧ U * f + V * g = Polynomial.C R :=
    fun f hf g hg hne => pairwise_bezout_of_bunyakovsky (hb f hf) (hb g hg) hne
  have hev : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ f ∈ S, 0 < f.eval (n : ℤ) :=
    eventually_eval_pos_finset hb
  have hc0 : ∀ f ∈ S, 2 ≤ f.natDegree → f.coeff 0 ≠ 0 :=
    fun f hf hd => coeff_zero_ne_zero_of_deg_ge_two (hb f hf) hd
  by_cases hall1 : ∀ f ∈ S, f.natDegree = 1
  · exact h1 S hcard hb hs hall1 hadm hbez hev C hC hprod
  · push Not at hall1
    obtain ⟨g, hgS, hgne1⟩ := hall1
    have hgd2 : 2 ≤ g.natDegree := by
      have hgd1 := natDegree_pos_of_bunyakovsky (hb g hgS)
      omega
    by_cases hex1 : ∃ f ∈ S, f.natDegree = 1
    · exact h2 S hcard hb hs hex1 ⟨g, hgS, hgd2⟩ hc0 hadm hbez hev C hC hprod
    · push Not at hex1
      have hall2 : ∀ f ∈ S, 2 ≤ f.natDegree ∧ f.coeff 0 ≠ 0 := by
        intro f hf
        have hfd1 := natDegree_pos_of_bunyakovsky (hb f hf)
        have hfd2 : 2 ≤ f.natDegree := by
          have hne := hex1 f hf
          omega
        exact ⟨hfd2, hc0 f hf hfd2⟩
      exact h3 S hcard hb hs hall2 hadm hbez hev C hC hprod

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2_H2_R1_H2_R1
