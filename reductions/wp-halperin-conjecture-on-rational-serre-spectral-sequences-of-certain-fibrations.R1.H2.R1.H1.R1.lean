/-
Reduction for
`wp-halperin-conjecture-on-rational-serre-spectral-sequences-of-certain-fibrations.R1.H2.R1.H1`.

Author: Xavier Butler (with AI research assistance).

Unconditionally proves for arbitrary rank `n` (specialized here to `n = 4`):
1. **Krull-Dimension Regular-Sequence Obstruction:** No weighted homogeneous regular sequence
   `(f₁, ..., fₙ)` of positive degrees in `ℚ[X₁, ..., Xₙ]` (with positive variable weights)
   admits a nonzero common zero `v ∈ ℚⁿ`, proved by evaluating along the weighted rational curve
   `Xⱼ ↦ vⱼ T^{wⱼ}` to produce a strict prime chain `ker φ < ker (eval 0)` above `I`,
   contradicting `ringKrullDim (R ⧸ I) + n ≤ ringKrullDim R = n`.
2. **Exact Polynomial Taylor Shift & Max-Drop / Equal-Weight Closure:** Whenever
   `∀ j, weights j ≤ drop` (in particular whenever `drop = max_j weights j`, covering every
   equal-weight complete intersection), every negative-degree `-drop` derivation `D` on
   `ℚ[X₁, ..., Xₙ] / I` lifts to a constant-coefficient derivation `δ = ∑ cⱼ ∂/∂Xⱼ` preserving `I`,
   whose exact polynomial exponential `shift c p = ∑ (1/k!) δ^k p` maps `I` into `I`, forcing
   `eval c fⱼ = 0` for all `j`, hence `c = 0` and `D = 0` unconditionally.
3. **Monotone Weight-Sorting Normalization:** Permutes the generators via
   `MvPolynomial.renameEquiv ℚ σ` so that `Monotone weights` (`weights 0 ≤ weights 1 ≤ weights 2 ≤ weights 3`)
   and `drop < weights 3`, splitting the remaining strictly-submaximal frontier into
   `weights 2 ≤ drop` (`H1`, single top variable above `drop`) vs `drop < weights 2` (`H2`).
-/

import OMAReductions.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H2_R1
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Data.Fin.Tuple.Sort

namespace OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H2_R1_H1_R1

open MvPolynomial
open scoped BigOperators nonZeroDivisors

/- ### Part 1: Krull-Dimension Obstruction for Weighted Homogeneous Regular Sequences -/

private lemma isRegular_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {rs : List R} (hreg : RingTheory.Sequence.IsRegular R rs) :
    RingTheory.Sequence.IsRegular S (rs.map e) := by
  refine (e.toAddEquiv.isRegular_congr ?_).mp hreg
  refine List.forall₂_map_right_iff.mpr ?_
  refine List.forall₂_same.mpr ?_
  intro r _ x
  exact e.map_mul r x

private lemma ideal_ofList_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (rs : List R) :
    Ideal.ofList (rs.map f) = Ideal.map f (Ideal.ofList rs) := by
  induction rs with
  | nil => simp [Ideal.ofList]
  | cons a l ih =>
    simp only [List.map_cons, Ideal.ofList_cons, Ideal.map_sup, ih]
    congr 1
    rw [Ideal.map_span, Set.image_singleton]

private lemma isWeaklyRegular_quotient_step {R : Type*} [CommRing R] (r : R) (rs : List R)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R (r :: rs)) :
    RingTheory.Sequence.IsWeaklyRegular (R ⧸ Ideal.span {r})
      (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro i hi
  have hlen : i < rs.length := by simpa using hi
  have hstep := hreg.regular_mod_prev (i + 1) (by simpa using Nat.succ_lt_succ hlen)
  have hget : (r :: rs)[i + 1]'(by simpa using Nat.succ_lt_succ hlen) = rs[i]'hlen := rfl
  rw [hget] at hstep
  have hget' : (rs.map (Ideal.Quotient.mk (Ideal.span {r})))[i]'hi =
      Ideal.Quotient.mk (Ideal.span {r}) (rs[i]'hlen) := by simp
  rw [hget']
  let I0 : Ideal R := Ideal.span {r}
  let J1 : Ideal R := Ideal.ofList ((r :: rs).take (i + 1))
  let J2 : Ideal (R ⧸ I0) :=
    Ideal.ofList ((rs.map (Ideal.Quotient.mk I0)).take i)
  have hJ1_eq : J1 = I0 ⊔ Ideal.ofList (rs.take i) := by
    dsimp only [J1, I0]
    rw [List.take_succ_cons, Ideal.ofList_cons]
  have hJ1_ge : I0 ≤ J1 := by rw [hJ1_eq]; exact le_sup_left
  have hJ2_eq : Ideal.map (Ideal.Quotient.mk I0) J1 = J2 := by
    dsimp only [J2]
    rw [← List.map_take, ideal_ofList_map, hJ1_eq, Ideal.map_sup,
      Ideal.map_quotient_self, bot_sup_eq]
  let e1 : (R ⧸ (J1 • (⊤ : Submodule R R))) ≃+ (R ⧸ J1) :=
    Submodule.quotEquivOfEq (J1 • (⊤ : Submodule R R)) J1 (by rw [smul_eq_mul, Ideal.mul_top])
  let e2 : (R ⧸ J1) ≃+* ((R ⧸ I0) ⧸ J2) :=
    (DoubleQuot.quotQuotEquivQuotOfLE hJ1_ge).symm.trans (Ideal.quotEquivOfEq hJ2_eq)
  let e3 : ((R ⧸ I0) ⧸ J2) ≃+ ((R ⧸ I0) ⧸ (J2 • (⊤ : Submodule (R ⧸ I0) (R ⧸ I0)))) :=
    Submodule.quotEquivOfEq J2 (J2 • (⊤ : Submodule (R ⧸ I0) (R ⧸ I0)))
      (by rw [smul_eq_mul, Ideal.mul_top])
  let e : (R ⧸ (J1 • (⊤ : Submodule R R))) ≃+
      ((R ⧸ I0) ⧸ (J2 • (⊤ : Submodule (R ⧸ I0) (R ⧸ I0)))) :=
    (e1.trans e2.toAddEquiv).trans e3
  refine (e.isSMulRegular_congr ?_).mp hstep
  intro x
  refine Quotient.inductionOn' x (fun a => ?_)
  rfl

private lemma ringKrullDim_quotient_add_length_le_aux (k : ℕ) :
    ∀ {R : Type*} [CommRing R] (rs : List R),
      rs.length = k →
      RingTheory.Sequence.IsWeaklyRegular R rs →
      ringKrullDim (R ⧸ Ideal.ofList rs) + (k : WithBot ℕ∞) ≤ ringKrullDim R := by
  induction k with
  | zero =>
    intro R _ rs hlen _
    cases rs with
    | nil =>
      have heq : Ideal.ofList ([] : List R) = ⊥ := by simp [Ideal.ofList]
      rw [heq, Nat.cast_zero, add_zero]
      exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).le
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro R _ rs hlen hreg
    cases rs with
    | nil => simp at hlen
    | cons r tl =>
      have htl_len : tl.length = k := by simpa using hlen
      have hr0 := hreg.regular_mod_prev 0 (by simp)
      have hr_nzd : r ∈ R⁰ := by
        rw [mem_nonZeroDivisors_iff_right]
        intro a ha
        have hbot : (Ideal.ofList ((r :: tl).take 0) • (⊤ : Submodule R R)) = ⊥ := by
          simp [Ideal.ofList]
        let e0 : (R ⧸ (Ideal.ofList ((r :: tl).take 0) • (⊤ : Submodule R R))) ≃+ R :=
          (Submodule.quotEquivOfEq _ _ hbot).toAddEquiv.trans (RingEquiv.quotientBot R).toAddEquiv
        have hr_reg : IsSMulRegular R r := (e0.isSMulRegular_congr (fun x => by
          refine Quotient.inductionOn' x (fun b => ?_)
          rfl)).mp hr0
        exact hr_reg (by simpa [smul_eq_mul, mul_comm] using ha)
      have hstep_dim : ringKrullDim (R ⧸ Ideal.span {r}) + 1 ≤ ringKrullDim R :=
        ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr_nzd
      have htl_reg := isWeaklyRegular_quotient_step r tl hreg
      have hih := ih (R := R ⧸ Ideal.span {r})
        (tl.map (Ideal.Quotient.mk (Ideal.span {r}))) (by simpa using htl_len) htl_reg
      let I0 : Ideal R := Ideal.span {r}
      let J : Ideal R := Ideal.ofList (r :: tl)
      have hJ_ge : I0 ≤ J := by
        dsimp only [I0, J]
        rw [Ideal.ofList_cons]
        exact le_sup_left
      have hJ_map : Ideal.map (Ideal.Quotient.mk I0) J =
          Ideal.ofList (tl.map (Ideal.Quotient.mk I0)) := by
        dsimp only [I0, J]
        rw [Ideal.ofList_cons, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
          ideal_ofList_map]
      let eqv : ((R ⧸ I0) ⧸ Ideal.ofList (tl.map (Ideal.Quotient.mk I0))) ≃+* (R ⧸ J) :=
        (Ideal.quotEquivOfEq hJ_map.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hJ_ge)
      have hdim_eq :
          ringKrullDim (R ⧸ J) =
            ringKrullDim ((R ⧸ I0) ⧸ Ideal.ofList (tl.map (Ideal.Quotient.mk I0))) :=
        (ringKrullDim_eq_of_ringEquiv eqv).symm
      rw [hdim_eq]
      have hcast : ((k + 1 : ℕ) : WithBot ℕ∞) = (k : WithBot ℕ∞) + 1 := by
        norm_cast
      rw [hcast, ← add_assoc]
      exact le_trans (by gcongr) hstep_dim

private lemma no_nonzero_common_zero_of_isRegular {n : ℕ}
    (weights : Fin n → ℕ) (hw : ∀ i, 0 < weights i)
    (relations : Fin n → MvPolynomial (Fin n) ℚ)
    (hrel : ∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn relations))
    (v : Fin n → ℚ) (hzero : ∀ j, MvPolynomial.eval v (relations j) = 0) :
    ∀ i, v i = 0 := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨i0, hi0⟩
  let R := MvPolynomial (Fin n) ℚ
  let I : Ideal R := Ideal.ofList (List.ofFn relations)
  let φ : R →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun j : Fin n => Polynomial.C (v j) * Polynomial.X ^ weights j)
  have hφ_hom : ∀ (d : ℕ) (p : R), p.IsWeightedHomogeneous weights d →
      φ p = Polynomial.C (MvPolynomial.eval v p) * Polynomial.X ^ d := by
    intro d p hp
    rw [MvPolynomial.as_sum p, map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hcoeff_ne : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hwt : Finsupp.weight weights m = d := hp hcoeff_ne
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.eval_C,
      Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one,
      map_finsuppProd, map_finsuppProd]
    have hprod_l :
        (m.prod fun a b => φ (MvPolynomial.X a ^ b)) =
          m.prod fun a b => Polynomial.C (v a ^ b) * Polynomial.X ^ (weights a * b) := by
      refine Finsupp.prod_congr (fun a _ => ?_)
      dsimp only [φ]
      rw [map_pow, MvPolynomial.aeval_X, mul_pow, ← Polynomial.C_pow, ← pow_mul]
    have hprod_r :
        (m.prod fun a b => MvPolynomial.eval v (MvPolynomial.X a ^ b)) =
          m.prod fun a b => v a ^ b := by
      refine Finsupp.prod_congr (fun a _ => ?_)
      rw [map_pow, MvPolynomial.eval_X]
    rw [hprod_l, hprod_r, Finsupp.prod_mul, map_mul, map_finsuppProd]
    have hprod_pow :
        (m.prod fun i k => (Polynomial.X : Polynomial ℚ) ^ (weights i * k)) =
          Polynomial.X ^ d := by
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [← hwt, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [mul_comm]
    rw [hprod_pow]
    ring
  have hI_le_ker : I ≤ RingHom.ker φ.toRingHom := by
    dsimp only [I]
    rw [Ideal.ofList, Ideal.span_le]
    intro p hp
    simp only [List.mem_ofFn] at hp
    rcases hp with ⟨j, rfl⟩
    rcases hrel j with ⟨dj, _, hhom⟩
    change φ (relations j) = 0
    rw [hφ_hom dj (relations j) hhom, hzero j, map_zero, zero_mul]
  let P : Ideal R := RingHom.ker φ.toRingHom
  let M : Ideal R := RingHom.ker (MvPolynomial.eval (0 : Fin n → ℚ))
  have hP_prime : P.IsPrime := RingHom.ker_isPrime φ.toRingHom
  have hM_prime : M.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval (0 : Fin n → ℚ))
  have hφ_eval0 : ∀ p : R, Polynomial.eval 0 (φ p) = MvPolynomial.eval (0 : Fin n → ℚ) p := by
    intro p
    let ψ : R →ₐ[ℚ] ℚ := (Polynomial.aeval (0 : ℚ)).comp φ
    have hψ : ψ = MvPolynomial.aeval (0 : Fin n → ℚ) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [ψ, φ, zero_pow (hw j).ne']
    exact congrArg (fun f : R →ₐ[ℚ] ℚ => f p) hψ
  have hP_le_M : P ≤ M := by
    intro p hp
    change MvPolynomial.eval (0 : Fin n → ℚ) p = 0
    rw [← hφ_eval0 p]
    change φ p = 0 at hp
    rw [hp, Polynomial.eval_zero]
  have hP_lt_M : P < M := by
    refine lt_of_le_of_ne hP_le_M (fun hPM => ?_)
    have hX_in_M : (MvPolynomial.X i0 : R) ∈ M := by
      change MvPolynomial.eval (0 : Fin n → ℚ) (MvPolynomial.X i0) = 0
      simp
    rw [← hPM] at hX_in_M
    change MvPolynomial.aeval (fun j : Fin n => Polynomial.C (v j) * Polynomial.X ^ weights j)
      (MvPolynomial.X i0) = 0 at hX_in_M
    rw [MvPolynomial.aeval_X] at hX_in_M
    have hne_poly : Polynomial.C (v i0) * Polynomial.X ^ weights i0 ≠ (0 : Polynomial ℚ) :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hi0) (pow_ne_zero _ Polynomial.X_ne_zero)
    exact hne_poly hX_in_M
  have hI_le_M : I ≤ M := le_trans hI_le_ker hP_le_M
  -- Construct a strict chain of length 1 in `PrimeSpectrum (R ⧸ I)`
  let p0 : PrimeSpectrum (R ⧸ I) :=
    ⟨Ideal.map (Ideal.Quotient.mk I) P, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])⟩
  let p1 : PrimeSpectrum (R ⧸ I) :=
    ⟨Ideal.map (Ideal.Quotient.mk I) M, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])⟩
  have hp01 : p0 < p1 := by
    show Ideal.map (Ideal.Quotient.mk I) P < Ideal.map (Ideal.Quotient.mk I) M
    refine lt_of_le_of_ne (Ideal.map_mono hP_le_M) (fun heq => hP_lt_M.ne ?_)
    have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk I)) heq
    have hbot_comap : Ideal.comap (Ideal.Quotient.mk I) ⊥ = I := by
      ext x
      simp [Ideal.Quotient.eq_zero_iff_mem]
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      hbot_comap, sup_eq_left.mpr hI_le_ker, sup_eq_left.mpr hI_le_M] at hcomap
    exact hcomap
  have hdim_ge1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
    let _ : Nonempty (PrimeSpectrum (R ⧸ I)) := ⟨p0⟩
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    let chain : LTSeries (PrimeSpectrum (R ⧸ I)) :=
      { length := 1
        toFun := ![p0, p1]
        step := fun i => by
          fin_cases i
          exact hp01 }
    have hle : (1 : ℕ∞) ≤ ⨆ l : LTSeries (PrimeSpectrum (R ⧸ I)), (l.length : ℕ∞) := by
      simpa [chain] using
        le_iSup (fun l : LTSeries (PrimeSpectrum (R ⧸ I)) => (l.length : ℕ∞)) chain
    exact WithBot.coe_le_coe.mpr hle
  have hdim_upper := ringKrullDim_quotient_add_length_le_aux n (List.ofFn relations)
    (by simp) hreg.toIsWeaklyRegular
  have hdim_Q : ringKrullDim ℚ = 0 := by
    rw [ringKrullDim]
    have hle0 : Order.krullDim (PrimeSpectrum ℚ) ≤ 0 := by
      rw [Order.krullDim_eq_iSup_length, ← WithBot.coe_zero, WithBot.coe_le_coe, iSup_le_iff]
      intro l
      by_cases hl : l.length = 0
      · simp [hl]
      · exfalso
        have hlt : l.toFun (⟨0, Nat.pos_of_ne_zero hl⟩ : Fin l.length).castSucc <
            l.toFun (⟨0, Nat.pos_of_ne_zero hl⟩ : Fin l.length).succ :=
          l.step ⟨0, Nat.pos_of_ne_zero hl⟩
        exact hlt.ne (Subsingleton.elim _ _)
    have hge0 : (0 : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum ℚ) := by
      rw [Order.krullDim_eq_iSup_length, ← WithBot.coe_zero, WithBot.coe_le_coe]
      let l0 : LTSeries (PrimeSpectrum ℚ) :=
        { length := 0
          toFun := fun _ => ⟨⊥, Ideal.isPrime_bot⟩
          step := fun i => Fin.elim0 i }
      exact le_iSup (fun l : LTSeries (PrimeSpectrum ℚ) => (l.length : ℕ∞)) l0
    exact le_antisymm hle0 hge0
  have hdim_R : ringKrullDim R = (n : WithBot ℕ∞) := by
    dsimp only [R]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, hdim_Q, zero_add]
    simp
  rw [hdim_R] at hdim_upper
  have hcontra : (1 : WithBot ℕ∞) + (n : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
    le_trans (by gcongr) hdim_upper
  have hcast_lhs : (1 : WithBot ℕ∞) + (n : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    norm_cast
    omega
  rw [hcast_lhs] at hcontra
  have hnat : n + 1 ≤ n := by exact_mod_cast hcontra
  omega

/- ### Part 2: Exact Polynomial Taylor Shift & Max-Drop Closure -/

private lemma derivation_eq_zero_of_X_eq_zero {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (hX : ∀ i : Fin n, D (Ideal.Quotient.mk I (MvPolynomial.X i)) = 0) :
    D = 0 := by
  ext a
  simp only [Derivation.zero_apply]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C q =>
    change D (algebraMap ℚ (MvPolynomial (Fin n) ℚ ⧸ I) q) = 0
    exact D.map_algebraMap q
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq, add_zero]
  | mul_X p i ihp =>
    rw [map_mul, D.leibniz, ihp, hX i, smul_zero, smul_zero, add_zero]

private lemma isWeightedHomogeneous_zero_eq_C {n : ℕ} (weights : Fin n → ℕ)
    (hw : ∀ i, 0 < weights i) {q : MvPolynomial (Fin n) ℚ}
    (hq : q.IsWeightedHomogeneous weights 0) :
    q = MvPolynomial.C (q.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    by_contra hne
    have hwt : Finsupp.weight weights m = 0 := hq hne
    have hex : ∃ i, m i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (Finsupp.ext hall)
    rcases hex with ⟨i, hi⟩
    have hpos : 0 < m i * weights i := Nat.mul_pos (Nat.pos_of_ne_zero hi) (hw i)
    have hle : m i * weights i ≤ Finsupp.weight weights m := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      exact Finset.single_le_sum (f := fun j => m j * weights j)
        (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
    omega

private lemma eval_zero_of_isWeightedHomogeneous_pos {n : ℕ} (weights : Fin n → ℕ)
    {d : ℕ} (hd : 0 < d) {p : MvPolynomial (Fin n) ℚ}
    (hp : p.IsWeightedHomogeneous weights d) :
    MvPolynomial.eval (0 : Fin n → ℚ) p = 0 := by
  rw [MvPolynomial.eval_zero]
  by_contra hne
  have hwt : Finsupp.weight weights 0 = d := hp hne
  simp at hwt
  omega

private lemma iterate_leibniz {R : Type*} [CommRing R] [Algebra ℚ R]
    (δ : Derivation ℚ R R) :
    ∀ (k : ℕ) (p q : R),
      (δ^[k]) (p * q) =
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℚ)) • ((δ^[j]) p * (δ^[k - j]) q) := by
  intro k
  induction k with
  | zero =>
    intro p q; simp
  | succ k ih =>
    intro p q
    rw [Function.iterate_succ_apply', ih p q, map_sum]
    have hstep :
        ∀ j ∈ Finset.range (k + 1),
          δ (((k.choose j : ℚ)) • ((δ^[j]) p * (δ^[k - j]) q)) =
            ((k.choose j : ℚ)) • ((δ^[j + 1]) p * (δ^[k - j]) q) +
            ((k.choose j : ℚ)) • ((δ^[j]) p * (δ^[k - j + 1]) q) := by
      intro j _
      rw [δ.map_smul, δ.leibniz, smul_add]
      simp only [smul_eq_mul, Function.iterate_succ_apply']
      rw [add_comm, mul_comm ((δ^[k - j]) q) (δ ((δ^[j]) p))]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have h1 :
        ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℚ)) • ((δ^[j + 1]) p * (δ^[k - j]) q) =
          ∑ j ∈ Finset.range (k + 2),
            if j = 0 then (0 : R)
            else ((k.choose (j - 1) : ℚ)) • ((δ^[j]) p * (δ^[k + 1 - j]) q) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub]
    have h2 :
        ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℚ)) • ((δ^[j]) p * (δ^[k - j + 1]) q) =
          ∑ j ∈ Finset.range (k + 2),
            if j = k + 1 then (0 : R)
            else ((k.choose j : ℚ)) • ((δ^[j]) p * (δ^[k + 1 - j]) q) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      have hne : j ≠ k + 1 := Nat.ne_of_lt hjk
      have hsub : k + 1 - j = k - j + 1 := by omega
      rw [if_neg hne, hsub]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj0 : j = 0
    · subst hj0
      simp
    · by_cases hjk1 : j = k + 1
      · subst hjk1
        simp
      · rw [if_neg hj0, if_neg hjk1, ← add_smul]
        congr 1
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        simp only [Nat.choose_succ_succ]
        push_cast
        ring

private lemma derivation_finset_sum_apply {ι R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Algebra ℚ R] [Module ℚ M] [IsScalarTower ℚ R M]
    (s : Finset ι) (f : ι → Derivation ℚ R M) (x : R) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private lemma shift_eq_taylor_sum {n : ℕ} (c : Fin n → ℚ) :
    let δ : Derivation ℚ (MvPolynomial (Fin n) ℚ) (MvPolynomial (Fin n) ℚ) :=
      ∑ j : Fin n, (MvPolynomial.C (c j) : MvPolynomial (Fin n) ℚ) • MvPolynomial.pderiv j
    ∀ p : MvPolynomial (Fin n) ℚ,
      ∃ N : ℕ, (∀ k > N, (δ^[k]) p = 0) ∧
        MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (c j)) p =
          ∑ k ∈ Finset.range (N + 1),
            ((k.factorial : ℚ)⁻¹) • (δ^[k]) p := by
  intro δ p
  have hδC : ∀ a : ℚ, δ (MvPolynomial.C a) = 0 := fun a => δ.map_algebraMap a
  have hδX : ∀ i : Fin n, δ (MvPolynomial.X i) = MvPolynomial.C (c i) := by
    intro i
    dsimp only [δ]
    rw [derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul, MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_extend : ∀ (q : MvPolynomial (Fin n) ℚ) {N M : ℕ},
      (∀ k > N, (δ^[k]) q = 0) → N ≤ M →
      ∑ k ∈ Finset.range (M + 1), ((k.factorial : ℚ)⁻¹) • (δ^[k]) q =
        ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℚ)⁻¹) • (δ^[k]) q := by
    intro q N M hzero hNM
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM)) (fun k hkM hkN => ?_)
    have hgt : k > N := by
      simp only [Finset.mem_range, not_lt] at hkN
      omega
    rw [hzero k hgt, smul_zero]
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · intro k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [Function.iterate_succ_apply, hδC]
      clear hk
      induction k' with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    · simp
  | add p q ihp ihq =>
    rcases ihp with ⟨Np, hp0, hp⟩
    rcases ihq with ⟨Nq, hq0, hq⟩
    refine ⟨max Np Nq, ?_, ?_⟩
    · intro k hk
      have hkp : k > Np := lt_of_le_of_lt (le_max_left _ _) hk
      have hkq : k > Nq := lt_of_le_of_lt (le_max_right _ _) hk
      have hlin : (δ^[k]) (p + q) = (δ^[k]) p + (δ^[k]) q := by
        clear hk hkp hkq hp0 hq0 hp hq
        induction k with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, map_add]
      rw [hlin, hp0 k hkp, hq0 k hkq, add_zero]
    · rw [map_add, hp, hq, ← hsum_extend p hp0 (le_max_left Np Nq),
        ← hsum_extend q hq0 (le_max_right Np Nq), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hlin : (δ^[k]) (p + q) = (δ^[k]) p + (δ^[k]) q := by
        clear hk hp0 hq0 hp hq
        induction k with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, map_add]
      rw [hlin, smul_add]
  | mul_X p i ihp =>
    rcases ihp with ⟨Np, hp0, hp⟩
    have hX0 : ∀ k > 1, (δ^[k]) (MvPolynomial.X i) = 0 := by
      intro k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨k'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
      rw [Function.iterate_succ_apply, hδX i, Function.iterate_succ_apply, hδC]
      clear hk
      induction k'' with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    refine ⟨Np + 1, ?_, ?_⟩
    · intro k hk
      rw [iterate_leibniz δ k p (MvPolynomial.X i)]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hgt : j > Np
      · rw [hp0 j hgt, zero_mul, smul_zero]
      · have hgt2 : k - j > 1 := by omega
        rw [hX0 (k - j) hgt2, mul_zero, smul_zero]
    · rw [map_mul, hp, MvPolynomial.aeval_X]
      have hexp_prod :
          (∑ j ∈ Finset.range (Np + 1), ((j.factorial : ℚ)⁻¹) • (δ^[j]) p) *
            (MvPolynomial.X i + MvPolynomial.C (c i)) =
          (∑ j ∈ Finset.range (Np + 1), ((j.factorial : ℚ)⁻¹) • ((δ^[j]) p * MvPolynomial.X i)) +
          (∑ j ∈ Finset.range (Np + 1), ((j.factorial : ℚ)⁻¹) • ((δ^[j]) p * MvPolynomial.C (c i))) := by
        rw [mul_add, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl (fun j _ => by rw [smul_mul_assoc])
      rw [hexp_prod]
      have hterm_eq :
          ∀ k ∈ Finset.range (Np + 2),
            ((k.factorial : ℚ)⁻¹) • (δ^[k]) (p * MvPolynomial.X i) =
              (if k ≤ Np then ((k.factorial : ℚ)⁻¹) • ((δ^[k]) p * MvPolynomial.X i) else 0) +
              (if 1 ≤ k then (((k - 1).factorial : ℚ)⁻¹) • ((δ^[k - 1]) p * MvPolynomial.C (c i))
                else 0) := by
        intro k hk
        rw [iterate_leibniz δ k p (MvPolynomial.X i), Finset.smul_sum]
        have honly :
            ∑ j ∈ Finset.range (k + 1),
              ((k.factorial : ℚ)⁻¹) •
                (((k.choose j : ℚ)) • ((δ^[j]) p * (δ^[k - j]) (MvPolynomial.X i))) =
            (if k ≤ Np then ((k.factorial : ℚ)⁻¹) • ((δ^[k]) p * MvPolynomial.X i) else 0) +
            (if 1 ≤ k then (((k - 1).factorial : ℚ)⁻¹) • ((δ^[k - 1]) p * MvPolynomial.C (c i))
              else 0) := by
          cases k with
          | zero =>
            simp
          | succ m =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            have hrest :
                ∑ j ∈ Finset.range m,
                  (((m + 1).factorial : ℚ)⁻¹) •
                    ((((m + 1).choose j : ℚ)) •
                      ((δ^[j]) p * (δ^[m + 1 - j]) (MvPolynomial.X i))) = 0 := by
              refine Finset.sum_eq_zero (fun j hj => ?_)
              have hjm : j < m := Finset.mem_range.mp hj
              rw [hX0 (m + 1 - j) (by omega), mul_zero, smul_zero, smul_zero]
            rw [hrest, zero_add]
            simp only [Nat.sub_self, Function.iterate_zero, id_eq, Nat.add_sub_cancel_left,
              Function.iterate_one, hδX i, Nat.choose_self, Nat.cast_one, one_smul,
              Nat.choose_succ_self_right, Nat.add_sub_cancel, Nat.succ_le_succ_iff, Nat.zero_le,
              ↓reduceIte]
            have hfac_cancel :
                (((m + 1).factorial : ℚ)⁻¹) * ((m + 1 : ℕ) : ℚ) = (m.factorial : ℚ)⁻¹ := by
              rw [Nat.factorial_succ]
              push_cast
              have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
              have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
              field_simp [hm1, hmf]
            rw [smul_smul, hfac_cancel]
            by_cases hmNp : m + 1 ≤ Np
            · rw [if_pos hmNp, add_comm]
            · rw [if_neg hmNp, hp0 (m + 1) (by omega), zero_mul, smul_zero, add_zero, zero_add]
        exact honly
      symm
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      · rw [Finset.sum_range_succ']
        have h10 : ¬ (1 : ℕ) ≤ 0 := by omega
        simp only [h10, ↓reduceIte, add_zero, Nat.succ_le_succ_iff, Nat.zero_le,
          Nat.add_sub_cancel]

private lemma halperin_max_drop_zero {n : ℕ}
    (weights : Fin n → ℕ)
    (relations : Fin n → MvPolynomial (Fin n) ℚ)
    (hw : ∀ i, 0 < weights i)
    (hrel : ∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn relations))
    (drop : ℕ)
    (hmax : ∀ i, weights i ≤ drop)
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn relations))
      (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn relations)))
    (hD : ∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
      p.IsWeightedHomogeneous weights degree →
      (degree < drop → D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
        q.IsWeightedHomogeneous weights (degree - drop) ∧
        D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) p) =
          Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) q)) :
    D = 0 := by
  let I : Ideal (MvPolynomial (Fin n) ℚ) := Ideal.ofList (List.ofFn relations)
  let proj := Ideal.Quotient.mk I
  have hex_c : ∀ i : Fin n, ∃ ci : ℚ, D (proj (MvPolynomial.X i)) = proj (MvPolynomial.C ci) := by
    intro i
    have hXi_hom : (MvPolynomial.X i : MvPolynomial (Fin n) ℚ).IsWeightedHomogeneous weights (weights i) :=
      MvPolynomial.isWeightedHomogeneous_X ℚ weights i
    by_cases hlt : weights i < drop
    · refine ⟨0, ?_⟩
      rw [map_zero, map_zero]
      exact (hD (weights i) (MvPolynomial.X i) hXi_hom).1 hlt
    · have hge : drop ≤ weights i := Nat.le_of_not_lt hlt
      have heq_w : weights i - drop = 0 := by have := hmax i; omega
      obtain ⟨q, hq_hom, hq_eq⟩ := (hD (weights i) (MvPolynomial.X i) hXi_hom).2 hge
      rw [heq_w] at hq_hom
      have hqC := isWeightedHomogeneous_zero_eq_C weights hw hq_hom
      refine ⟨q.coeff 0, ?_⟩
      rw [hq_eq]
      exact congrArg proj hqC
  choose c hc using hex_c
  let δ : Derivation ℚ (MvPolynomial (Fin n) ℚ) (MvPolynomial (Fin n) ℚ) :=
    ∑ j : Fin n, (MvPolynomial.C (c j) : MvPolynomial (Fin n) ℚ) • MvPolynomial.pderiv j
  have hδX : ∀ i : Fin n, δ (MvPolynomial.X i) = MvPolynomial.C (c i) := by
    intro i
    dsimp only [δ]
    rw [derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul, MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hlift : ∀ p : MvPolynomial (Fin n) ℚ, D (proj p) = proj (δ p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h1 : D (proj (MvPolynomial.C a)) = 0 := by
        change D (algebraMap ℚ (MvPolynomial (Fin n) ℚ ⧸ I) a) = 0
        exact D.map_algebraMap a
      have h2 : δ (MvPolynomial.C a) = 0 := δ.map_algebraMap a
      rw [h1, h2, map_zero]
    | add p q ihp ihq =>
      rw [map_add, map_add, map_add, map_add, ihp, ihq]
    | mul_X p i ihp =>
      rw [map_mul, D.leibniz, ihp, hc i, δ.leibniz, hδX i, map_add]
      simp only [smul_eq_mul, map_mul]
  have hδ_pres : ∀ p ∈ I, δ p ∈ I := by
    intro p hp
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hp ⊢
    change proj (δ p) = 0
    rw [← hlift p, hp, map_zero]
  have hδ_iter_pres : ∀ (k : ℕ) (p : MvPolynomial (Fin n) ℚ), p ∈ I → (δ^[k]) p ∈ I := by
    intro k
    induction k with
    | zero => intro p hp; exact hp
    | succ m ih =>
      intro p hp
      rw [Function.iterate_succ_apply']
      exact hδ_pres _ (ih p hp)
  have hI_eval0 : ∀ p ∈ I, MvPolynomial.eval (0 : Fin n → ℚ) p = 0 := by
    intro p hp
    have hle : I ≤ RingHom.ker (MvPolynomial.eval (0 : Fin n → ℚ)) := by
      dsimp only [I]
      rw [Ideal.ofList, Ideal.span_le]
      intro r hr
      simp only [List.mem_ofFn] at hr
      rcases hr with ⟨j, rfl⟩
      rcases hrel j with ⟨dj, hdj, hhom⟩
      exact eval_zero_of_isWeightedHomogeneous_pos weights hdj hhom
    exact hle hp
  have hc_zero_rel : ∀ j : Fin n, MvPolynomial.eval c (relations j) = 0 := by
    intro j
    have hr_mem : relations j ∈ I := by
      dsimp only [I]
      rw [Ideal.ofList]
      exact Ideal.subset_span (by simp)
    obtain ⟨N, _, hshift⟩ := shift_eq_taylor_sum c (relations j)
    have hshift_mem :
        MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (c i)) (relations j) ∈ I := by
      rw [hshift]
      refine Ideal.sum_mem I (fun k _ => ?_)
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left I _ (hδ_iter_pres k (relations j) hr_mem)
    have hev0 := hI_eval0 _ hshift_mem
    have hcomp :
        MvPolynomial.eval (0 : Fin n → ℚ)
          (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (c i)) (relations j)) =
          MvPolynomial.eval c (relations j) := by
      let ψ : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℚ :=
        (MvPolynomial.aeval (0 : Fin n → ℚ)).comp
          (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (c i)))
      have hψ : ψ = MvPolynomial.aeval c := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [ψ]
      exact congrArg (fun f : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℚ => f (relations j)) hψ
    rw [← hcomp]
    exact hev0
  have hc0 : ∀ i : Fin n, c i = 0 :=
    no_nonzero_common_zero_of_isRegular weights hw relations hrel hreg c hc_zero_rel
  refine derivation_eq_zero_of_X_eq_zero I D (fun i => ?_)
  change D (proj (MvPolynomial.X i)) = 0
  rw [hc i, hc0 i, map_zero, map_zero]

/- ### Part 3: Weight-Sorting Transport via Variable Permutation -/

private lemma isWeightedHomogeneous_rename_equiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (weights : Fin n → ℕ) {d : ℕ} {p : MvPolynomial (Fin n) ℚ}
    (hp : p.IsWeightedHomogeneous weights d) :
    (MvPolynomial.rename σ.symm p).IsWeightedHomogeneous (weights ∘ σ) d := by
  intro m hm
  have hm_eq : m = (m.mapDomain σ).mapDomain σ.symm := by
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  have hcoeff : (MvPolynomial.rename σ.symm p).coeff m = p.coeff (m.mapDomain σ) := by
    conv_lhs => rw [hm_eq]
    exact MvPolynomial.coeff_rename_mapDomain σ.symm σ.symm.injective p (m.mapDomain σ)
  have hp' : p.coeff (m.mapDomain σ) ≠ 0 := by rwa [← hcoeff]
  have hwt := hp hp'
  rw [← hwt, Finsupp.weight_apply, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  rfl

private lemma halperin_perm_transport {n : ℕ} (σ : Equiv.Perm (Fin n))
    (weights : Fin n → ℕ)
    (relations : Fin n → MvPolynomial (Fin n) ℚ)
    (hrel : ∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn relations))
    (drop : ℕ)
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn relations))
      (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn relations)))
    (hD : ∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
      p.IsWeightedHomogeneous weights degree →
      (degree < drop → D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
        q.IsWeightedHomogeneous weights (degree - drop) ∧
        D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) p) =
          Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations)) q)) :
    let weights' := weights ∘ σ
    let relations' := fun i => MvPolynomial.rename σ.symm (relations i)
    (∀ i, ∃ d : ℕ, 0 < d ∧ (relations' i).IsWeightedHomogeneous weights' d) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn relations') ∧
    ∃ D' : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn relations'))
        (MvPolynomial (Fin n) ℚ ⧸ Ideal.ofList (List.ofFn relations')),
      (∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
        p.IsWeightedHomogeneous weights' degree →
        (degree < drop → D' (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations')) p) = 0) ∧
        (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
          q.IsWeightedHomogeneous weights' (degree - drop) ∧
          D' (Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations')) p) =
            Ideal.Quotient.mk (Ideal.ofList (List.ofFn relations')) q)) ∧
      (D' = 0 → D = 0) := by
  dsimp only
  let e : MvPolynomial (Fin n) ℚ ≃ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
    MvPolynomial.renameEquiv ℚ σ.symm
  let I : Ideal (MvPolynomial (Fin n) ℚ) := Ideal.ofList (List.ofFn relations)
  let I' : Ideal (MvPolynomial (Fin n) ℚ) :=
    Ideal.ofList (List.ofFn fun i => MvPolynomial.rename σ.symm (relations i))
  have hrel' : ∀ i, ∃ d : ℕ, 0 < d ∧
      (MvPolynomial.rename σ.symm (relations i)).IsWeightedHomogeneous (weights ∘ σ) d := by
    intro i
    rcases hrel i with ⟨d, hd, hhom⟩
    exact ⟨d, hd, isWeightedHomogeneous_rename_equiv σ weights hhom⟩
  have hlist_eq :
      List.ofFn (fun i => MvPolynomial.rename σ.symm (relations i)) =
        (List.ofFn relations).map e.toRingEquiv := by
    rw [List.map_ofFn]
    rfl
  have hreg' : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ)
      (List.ofFn fun i => MvPolynomial.rename σ.symm (relations i)) := by
    rw [hlist_eq]
    exact isRegular_map_ringEquiv e.toRingEquiv hreg
  have hI_map : I' = Ideal.map e.toRingHom I := by
    dsimp only [I, I']
    rw [hlist_eq]
    exact ideal_ofList_map e.toRingHom (List.ofFn relations)
  let eqvA : (MvPolynomial (Fin n) ℚ ⧸ I) ≃ₐ[ℚ] (MvPolynomial (Fin n) ℚ ⧸ I') :=
    Ideal.quotientEquivAlg I I' e hI_map
  have heqvA_mk : ∀ p, eqvA (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I' (e p) := fun _ => rfl
  have heqvA_symm_mk : ∀ p, eqvA.symm (Ideal.Quotient.mk I' p) =
      Ideal.Quotient.mk I (e.symm p) := fun _ => rfl
  let D' : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I') (MvPolynomial (Fin n) ℚ ⧸ I') :=
    { toFun := fun a => eqvA (D (eqvA.symm a))
      map_add' := fun a b => by rw [map_add eqvA.symm, map_add D, map_add eqvA]
      map_smul' := fun r a => by
        rw [map_smul eqvA.symm, D.map_smul, map_smul eqvA, RingHom.id_apply]
      map_one_eq_zero' := by
        show eqvA (D (eqvA.symm 1)) = 0
        rw [map_one eqvA.symm, D.map_one_eq_zero, map_zero eqvA]
      leibniz' := fun a b => by
        show eqvA (D (eqvA.symm (a * b))) =
          a • eqvA (D (eqvA.symm b)) + b • eqvA (D (eqvA.symm a))
        rw [map_mul eqvA.symm, D.leibniz, map_add eqvA]
        simp only [smul_eq_mul, map_mul eqvA, AlgEquiv.apply_symm_apply] }
  refine ⟨hrel', hreg', D', ?_, ?_⟩
  · intro degree p hp
    have hp_back : (e.symm p).IsWeightedHomogeneous weights degree := by
      have h := isWeightedHomogeneous_rename_equiv σ.symm (weights ∘ σ) hp
      have hcomp : (weights ∘ σ) ∘ σ.symm = weights := by ext i; simp
      rw [hcomp] at h
      simpa [e] using h
    constructor
    · intro hlt
      change eqvA (D (eqvA.symm (Ideal.Quotient.mk I' p))) = 0
      rw [heqvA_symm_mk, (hD degree (e.symm p) hp_back).1 hlt, map_zero]
    · intro hge
      obtain ⟨q, hq_hom, hq_eq⟩ := (hD degree (e.symm p) hp_back).2 hge
      refine ⟨e q, isWeightedHomogeneous_rename_equiv σ weights hq_hom, ?_⟩
      change eqvA (D (eqvA.symm (Ideal.Quotient.mk I' p))) = Ideal.Quotient.mk I' (e q)
      rw [heqvA_symm_mk, hq_eq, heqvA_mk]
  · intro hD'0
    ext a
    have h := congrArg (fun f => eqvA.symm (f (eqvA a))) hD'0
    simpa [D'] using h

/-- Rank `n = 4` sorted strictly-submaximal frontier where only the top generator `X 3` has
weight strictly exceeding `drop` (`weights 2 ≤ drop < weights 3`). -/
def H1 : Prop :=
  ∀ (weights : Fin 4 → ℕ)
    (relations : Fin 4 → MvPolynomial (Fin 4) ℚ),
    Monotone weights →
    (∀ i, 0 < weights i ∧ Even (weights i)) →
    (∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d) →
    let relationList := List.ofFn relations
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) ℚ) relationList →
    let I := Ideal.ofList relationList
    let A := MvPolynomial (Fin 4) ℚ ⧸ I
    let project := Ideal.Quotient.mk I
    ∀ (drop : ℕ), 0 < drop → Even drop →
    weights 2 ≤ drop → drop < weights 3 →
    (∀ g : ℕ, (∀ j, g ∣ weights j) → g ∣ drop) →
    (∃ i, weights i = drop ∨ (drop < weights i ∧ ∃ j, weights j ≤ weights i - drop)) →
    ∀ D : Derivation ℚ A A,
      (∀ (degree : ℕ) (p : MvPolynomial (Fin 4) ℚ),
        p.IsWeightedHomogeneous weights degree →
        (degree < drop → D (project p) = 0) ∧
        (drop ≤ degree → ∃ q : MvPolynomial (Fin 4) ℚ,
          q.IsWeightedHomogeneous weights (degree - drop) ∧
          D (project p) = project q)) →
      D = 0

/-- Rank `n = 4` sorted strictly-submaximal frontier where at least two generators have weight
strictly exceeding `drop` (`drop < weights 2 ≤ weights 3`). -/
def H2 : Prop :=
  ∀ (weights : Fin 4 → ℕ)
    (relations : Fin 4 → MvPolynomial (Fin 4) ℚ),
    Monotone weights →
    (∀ i, 0 < weights i ∧ Even (weights i)) →
    (∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d) →
    let relationList := List.ofFn relations
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) ℚ) relationList →
    let I := Ideal.ofList relationList
    let A := MvPolynomial (Fin 4) ℚ ⧸ I
    let project := Ideal.Quotient.mk I
    ∀ (drop : ℕ), 0 < drop → Even drop →
    drop < weights 2 →
    (∀ g : ℕ, (∀ j, g ∣ weights j) → g ∣ drop) →
    (∃ i, weights i = drop ∨ (drop < weights i ∧ ∃ j, weights j ≤ weights i - drop)) →
    ∀ D : Derivation ℚ A A,
      (∀ (degree : ℕ) (p : MvPolynomial (Fin 4) ℚ),
        p.IsWeightedHomogeneous weights degree →
        (degree < drop → D (project p) = 0) ∧
        (drop ≤ degree → ∃ q : MvPolynomial (Fin 4) ℚ,
          q.IsWeightedHomogeneous weights (degree - drop) ∧
          D (project p) = project q)) →
      D = 0

theorem main :
    H1 → H2 →
      OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H2_R1.H1 := by
  intro h1 h2 weights relations hw hrel
  dsimp only
  intro hreg drop hdrop heven _ hdvd hgap D hD
  by_cases hmax : ∀ i : Fin 4, weights i ≤ drop
  · exact halperin_max_drop_zero weights relations (fun i => (hw i).1) hrel hreg drop hmax D hD
  · push Not at hmax
    let σ : Equiv.Perm (Fin 4) := Tuple.sort weights
    have hmono : Monotone (weights ∘ σ) := Tuple.monotone_sort weights
    have hw' : ∀ i : Fin 4, 0 < (weights ∘ σ) i ∧ Even ((weights ∘ σ) i) := fun i => hw (σ i)
    have hdvd' : ∀ g : ℕ, (∀ j : Fin 4, g ∣ (weights ∘ σ) j) → g ∣ drop := by
      intro g hg
      refine hdvd g (fun j => ?_)
      simpa using hg (σ.symm j)
    have hgap' : ∃ i : Fin 4, (weights ∘ σ) i = drop ∨
        (drop < (weights ∘ σ) i ∧ ∃ j : Fin 4, (weights ∘ σ) j ≤ (weights ∘ σ) i - drop) := by
      rcases hgap with ⟨i, hi | ⟨hlt, j, hj⟩⟩
      · exact ⟨σ.symm i, Or.inl (by simpa using hi)⟩
      · exact ⟨σ.symm i, Or.inr ⟨by simpa using hlt, σ.symm j, by simpa using hj⟩⟩
    have hlt3 : drop < (weights ∘ σ) 3 := by
      rcases hmax with ⟨i, hi⟩
      have hle : weights i ≤ (weights ∘ σ) 3 := by
        simpa using hmono (Fin.le_last (σ.symm i))
      exact lt_of_lt_of_le hi hle
    obtain ⟨hrel', hreg', D', hD', hback⟩ :=
      halperin_perm_transport σ weights relations hrel hreg drop D hD
    apply hback
    by_cases h2le : (weights ∘ σ) 2 ≤ drop
    · exact h1 (weights ∘ σ) (fun i => MvPolynomial.rename σ.symm (relations i))
        hmono hw' hrel' hreg' drop hdrop heven h2le hlt3 hdvd' hgap' D' hD'
    · exact h2 (weights ∘ σ) (fun i => MvPolynomial.rename σ.symm (relations i))
        hmono hw' hrel' hreg' drop hdrop heven (Nat.lt_of_not_ge h2le) hdvd' hgap' D' hD'

end OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H2_R1_H1_R1
