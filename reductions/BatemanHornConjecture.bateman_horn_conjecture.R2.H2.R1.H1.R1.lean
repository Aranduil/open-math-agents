import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R2_H2_R1
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Finite.Basic

/-
Structural degree and arithmetic-progression reduction of
`BatemanHornConjecture.bateman_horn_conjecture.R2.H2.R1.H1`
(single-polynomial Bunyakovsky / Bateman-Horn discrete log-weighted Cesàro mean).

Author: Xavier Butler (with AI research assistance).

Unconditionally proves:
1. Degree positivity (`1 ≤ f.natDegree`) and exact nonlinear constant-term
   non-vanishing: any Bunyakovsky polynomial `f : ℤ[X]` with `2 ≤ f.natDegree`
   satisfies `f.coeff 0 ≠ 0` (otherwise `X ∣ f`, contradicting irreducibility).
2. Exact linear characterization: when `f.natDegree = 1`, `f` has the primitive
   Dirichlet progression form `f = C (f.coeff 1) * X + C (f.coeff 0)` with
   `0 < f.coeff 1` and `IsCoprime (f.coeff 1) (f.coeff 0)`.
3. Exact local admissibility (`∀ p : ℕ, p.Prime → OmegaP {f} p < p`) deduced
   directly from `SchinzelCondition {f}` via `ZMod p` cardinality.
4. Eventual strict positivity (`∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < f.eval (n : ℤ)`).

Splits the single-polynomial Bateman-Horn Cesàro mean cleanly into:
- `H1`: linear Dirichlet progression regime (`f.natDegree = 1`, `0 < f.coeff 1`,
  `IsCoprime (f.coeff 1) (f.coeff 0)`),
- `H2`: quadratic Bunyakovsky / Landau regime (`f.natDegree = 2`, `f.coeff 0 ≠ 0`),
- `H3`: higher-degree Bunyakovsky regime (`3 ≤ f.natDegree`, `f.coeff 0 ≠ 0`).
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2_H2_R1_H1_R1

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

private lemma linear_coprime_of_bunyakovsky {f : ℤ[X]}
    (hb : BunyakovskyCondition f) (hd : f.natDegree = 1) :
    f = C (f.coeff 1) * X + C (f.coeff 0) ∧ 0 < f.coeff 1 ∧
      IsCoprime (f.coeff 1) (f.coeff 0) := by
  have hle : f.degree ≤ 1 := by
    have hne : f ≠ 0 := hb.2.1.ne_zero
    rw [degree_eq_natDegree hne, hd]
    rfl
  have hform : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hle
  have hlead : f.leadingCoeff = f.coeff 1 := by
    rw [Polynomial.leadingCoeff, hd]
  have hpos : 0 < f.coeff 1 := hlead ▸ hb.2.2
  have hprim : f.IsPrimitive := hb.2.1.isPrimitive (by rw [hd]; exact Nat.one_ne_zero)
  have hcop : IsCoprime (f.coeff 1) (f.coeff 0) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne1
    let d : ℕ := Int.gcd (f.coeff 1) (f.coeff 0)
    have hd1 : (d : ℤ) ∣ f.coeff 1 := Int.gcd_dvd_left (f.coeff 1) (f.coeff 0)
    have hd0 : (d : ℤ) ∣ f.coeff 0 := Int.gcd_dvd_right (f.coeff 1) (f.coeff 0)
    have hdvd_f : C (d : ℤ) ∣ f := by
      rw [hform]
      rcases hd1 with ⟨q1, hq1⟩
      rcases hd0 with ⟨q0, hq0⟩
      refine ⟨C q1 * X + C q0, ?_⟩
      rw [hq1, hq0, map_mul, map_mul]
      ring
    have hu : IsUnit (d : ℤ) := hprim (d : ℤ) hdvd_f
    rw [Int.isUnit_iff] at hu
    rcases hu with h1 | hneg1
    · exact hne1 (Int.ofNat.inj h1)
    · omega
  exact ⟨hform, hpos, hcop⟩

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

/-- Linear single-polynomial Dirichlet progression regime (`f.natDegree = 1`,
`f = C (f.coeff 1) * X + C (f.coeff 0)`, `0 < f.coeff 1`, `IsCoprime (f.coeff 1) (f.coeff 0)`). -/
def H1 : Prop :=
  ∀ f : ℤ[X], BunyakovskyCondition f → SchinzelCondition {f} →
    f.natDegree = 1 →
    f = C (f.coeff 1) * X + C (f.coeff 0) →
    0 < f.coeff 1 → IsCoprime (f.coeff 1) (f.coeff 0) →
    (∀ p : ℕ, p.Prime → OmegaP {f} p < p) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct {f}) atTop (𝓝 C) →
      Tendsto (fun N : ℕ =>
        (∑ m ∈ Finset.Ico 1 N,
          (CountSimultaneousPrimes {f} (m : ℝ) : ℝ) * Real.log (m : ℝ)) / (N : ℝ) ^ 2)
        atTop (𝓝 ((C / (f.natDegree : ℝ)) / 2))

/-- Quadratic single-polynomial Bunyakovsky / Landau regime (`f.natDegree = 2`,
`f.coeff 0 ≠ 0`, local admissibility `OmegaP {f} p < p`, eventual positivity). -/
def H2 : Prop :=
  ∀ f : ℤ[X], BunyakovskyCondition f → SchinzelCondition {f} →
    f.natDegree = 2 → f.coeff 0 ≠ 0 →
    (∀ p : ℕ, p.Prime → OmegaP {f} p < p) →
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 < f.eval (n : ℤ)) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct {f}) atTop (𝓝 C) →
      Tendsto (fun N : ℕ =>
        (∑ m ∈ Finset.Ico 1 N,
          (CountSimultaneousPrimes {f} (m : ℝ) : ℝ) * Real.log (m : ℝ)) / (N : ℝ) ^ 2)
        atTop (𝓝 ((C / (f.natDegree : ℝ)) / 2))

/-- Higher-degree single-polynomial Bunyakovsky regime (`3 ≤ f.natDegree`,
`f.coeff 0 ≠ 0`, local admissibility `OmegaP {f} p < p`, eventual positivity). -/
def H3 : Prop :=
  ∀ f : ℤ[X], BunyakovskyCondition f → SchinzelCondition {f} →
    3 ≤ f.natDegree → f.coeff 0 ≠ 0 →
    (∀ p : ℕ, p.Prime → OmegaP {f} p < p) →
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 < f.eval (n : ℤ)) →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct {f}) atTop (𝓝 C) →
      Tendsto (fun N : ℕ =>
        (∑ m ∈ Finset.Ico 1 N,
          (CountSimultaneousPrimes {f} (m : ℝ) : ℝ) * Real.log (m : ℝ)) / (N : ℝ) ^ 2)
        atTop (𝓝 ((C / (f.natDegree : ℝ)) / 2))

theorem main : H1 → H2 → H3 →
    OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 h3 f hb hs C hC hprod
  have hd1 : 1 ≤ f.natDegree := natDegree_pos_of_bunyakovsky hb
  have hadm : ∀ p : ℕ, p.Prime → OmegaP {f} p < p := fun p hp =>
    omegaP_lt_prime_of_schinzel hs hp
  by_cases hdeg1 : f.natDegree = 1
  · obtain ⟨hform, hpos, hcop⟩ := linear_coprime_of_bunyakovsky hb hdeg1
    exact h1 f hb hs hdeg1 hform hpos hcop hadm C hC hprod
  · have hd2 : 2 ≤ f.natDegree := by omega
    have hc0 : f.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_deg_ge_two hb hd2
    have hev : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 < f.eval (n : ℤ) :=
      eventually_eval_pos_of_bunyakovsky hb
    by_cases hdeg2 : f.natDegree = 2
    · exact h2 f hb hs hdeg2 hc0 hadm hev C hC hprod
    · exact h3 f hb hs (by omega) hc0 hadm hev C hC hprod

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2_H2_R1_H1_R1
