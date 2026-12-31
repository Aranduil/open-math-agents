import OMAReductions.R_unambiguous_cfg_equivalence_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_unambiguous_cfg_equivalence_R1_H1

open OMA.S_unambiguous_cfg_equivalence
open Polynomial PowerSeries MvPolynomial Matrix BigOperators
open scoped Classical

section Block1

abbrev Rt := Polynomial ℚ
abbrev Sε := Polynomial Rt
abbrev At := PowerSeries ℚ
abbrev Aε := PowerSeries At

noncomputable def rtToAt : Rt →+* At := Polynomial.coeToPowerSeries.ringHom

noncomputable def sToAε : Sε →+* Aε :=
  (Polynomial.coeToPowerSeries.ringHom (R := At)).comp (Polynomial.mapRingHom rtToAt)

lemma sToAε_X : sToAε (Polynomial.X : Sε) = (PowerSeries.X : Aε) := by
  simp [sToAε, Polynomial.coe_X]

lemma sToAε_C (r : Rt) : sToAε (Polynomial.C r) = PowerSeries.C (rtToAt r) := by
  simp [sToAε, Polynomial.coeToPowerSeries.ringHom]

lemma constantCoeff_sToAε (p : Sε) :
    PowerSeries.constantCoeff (sToAε p) = rtToAt (p.coeff 0) := by
  have h1 : PowerSeries.constantCoeff (sToAε p) = (p.map rtToAt).coeff 0 := by
    change PowerSeries.constantCoeff ((p.map rtToAt : Polynomial At) : PowerSeries At) = _
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  rw [h1, Polynomial.coeff_map]

lemma constantCoeff_rtToAt (r : Rt) :
    PowerSeries.constantCoeff (rtToAt r) = r.coeff 0 := by
  change PowerSeries.constantCoeff (r : PowerSeries ℚ) = r.coeff 0
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]

lemma coeff_rtToAt (r : Rt) (n : ℕ) :
    PowerSeries.coeff n (rtToAt r) = r.coeff n := by
  change PowerSeries.coeff n (r : PowerSeries ℚ) = r.coeff n
  exact Polynomial.coeff_coe r n

/-! Acyclic Jacobian determinant -/

lemma det_one_sub_eq_one_of_acyclic {N : ℕ} (J : Matrix (Fin N) (Fin N) ℚ)
    (hacyc : ∀ i : Fin N, ¬ Relation.TransGen (fun a b => J a b ≠ 0) i i) :
    (1 - J).det = 1 := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin N), σ ≠ 1 →
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin N, (1 - J) (σ i) i = 0 := by
    intro σ hσ
    suffices h0 : ∏ i : Fin N, (1 - J) (σ i) i = 0 by rw [h0, smul_zero]
    by_contra hne
    have hmem : ∀ i : Fin N, (1 - J) (σ i) i ≠ 0 := by
      intro i hi
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hex : ∃ i : Fin N, σ i ≠ i := by
      by_contra hall
      push_neg at hall
      exact hσ (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hmove : ∀ k : ℕ, σ ((σ ^ k) i₀) ≠ (σ ^ k) i₀ := by
      intro k heq
      have h1 : (σ ^ k) (σ i₀) = (σ ^ k) i₀ := by
        have hcomm : σ * σ ^ k = σ ^ k * σ := by rw [← pow_succ', pow_succ]
        have h2 : (σ * σ ^ k) i₀ = (σ ^ k * σ) i₀ := congrFun (congrArg DFunLike.coe hcomm) i₀
        simpa [Equiv.Perm.mul_apply] using h2.symm.trans heq
      exact hi₀ ((σ ^ k).injective h1)
    have hedge : ∀ k : ℕ, J ((σ ^ (k + 1)) i₀) ((σ ^ k) i₀) ≠ 0 := by
      intro k
      have hm := hmem ((σ ^ k) i₀)
      have hne' : σ ((σ ^ k) i₀) ≠ (σ ^ k) i₀ := hmove k
      simp only [Matrix.sub_apply, Matrix.one_apply, hne', ↓reduceIte, zero_sub, neg_ne_zero] at hm
      simpa [pow_succ', Equiv.Perm.mul_apply] using hm
    have hpath : ∀ k : ℕ, 1 ≤ k →
        Relation.TransGen (fun a b => J a b ≠ 0) ((σ ^ k) i₀) i₀ := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          have h0 : J ((σ ^ 1) i₀) i₀ ≠ 0 := by simpa using hedge 0
          exact Relation.TransGen.single h0
        | succ m' =>
          exact Relation.TransGen.head (hedge (m' + 1)) (ih (by omega))
    have hord_pos : 0 < orderOf σ := orderOf_pos σ
    have hcyc := hpath (orderOf σ) hord_pos
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hcyc
    exact hacyc i₀ hcyc
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Equiv.Perm.one_apply, one_smul]
    apply Finset.prod_eq_one
    intro i _
    have hdiag : J i i = 0 := by
      by_contra h
      exact hacyc i (Relation.TransGen.single h)
    simp [hdiag]
  · intro σ _ hσ
    exact hterm σ hσ
  · intro h
    exact absurd (Finset.mem_univ 1) h

/-! Taylor expansion for power series coefficients and Hensel lifting -/

lemma coeff_eval₂_add_X_pow {N : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (g : Fin N → Aε) (u : Fin N → At) (q : MvPolynomial (Fin N) At) :
    (∀ k < m, PowerSeries.coeff k (MvPolynomial.eval₂ PowerSeries.C
        (fun j => g j + PowerSeries.C (u j) * PowerSeries.X ^ m) q) =
      PowerSeries.coeff k (MvPolynomial.eval₂ PowerSeries.C g q)) ∧
    PowerSeries.coeff m (MvPolynomial.eval₂ PowerSeries.C
        (fun j => g j + PowerSeries.C (u j) * PowerSeries.X ^ m) q) =
      PowerSeries.coeff m (MvPolynomial.eval₂ PowerSeries.C g q) +
        ∑ j : Fin N, MvPolynomial.eval (fun l => PowerSeries.constantCoeff (g l))
          (MvPolynomial.pderiv j q) * u j := by
  let h : Fin N → Aε := fun j => g j + PowerSeries.C (u j) * PowerSeries.X ^ m
  change (∀ k < m, PowerSeries.coeff k (MvPolynomial.eval₂ PowerSeries.C h q) =
      PowerSeries.coeff k (MvPolynomial.eval₂ PowerSeries.C g q)) ∧
    PowerSeries.coeff m (MvPolynomial.eval₂ PowerSeries.C h q) =
      PowerSeries.coeff m (MvPolynomial.eval₂ PowerSeries.C g q) +
        ∑ j : Fin N, MvPolynomial.eval (fun l => PowerSeries.constantCoeff (g l))
          (MvPolynomial.pderiv j q) * u j
  induction q using MvPolynomial.induction_on with
  | C a =>
    constructor
    · intro k _
      simp
    · simp
  | add p₁ p₂ ih₁ ih₂ =>
    constructor
    · intro k hk
      simp only [MvPolynomial.eval₂_add, map_add, ih₁.1 k hk, ih₂.1 k hk]
    · simp only [MvPolynomial.eval₂_add, map_add, ih₁.2, ih₂.2, add_mul, Finset.sum_add_distrib]
      ring
  | mul_X p j ih =>
    have hcoeff_h : ∀ k < m, PowerSeries.coeff k (h j) = PowerSeries.coeff k (g j) := by
      intro k hk
      simp [h, PowerSeries.coeff_C_mul_X_pow, Nat.ne_of_lt hk]
    have hcoeff_hm : PowerSeries.coeff m (h j) = PowerSeries.coeff m (g j) + u j := by
      simp [h, PowerSeries.coeff_C_mul_X_pow]
    have h0_eval : ∀ (f' : Fin N → Aε) (r : MvPolynomial (Fin N) At),
        PowerSeries.coeff 0 (MvPolynomial.eval₂ PowerSeries.C f' r) =
          MvPolynomial.eval (fun l => PowerSeries.constantCoeff (f' l)) r := by
      intro f' r
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add a b iha ihb => simp [iha, ihb]
      | mul_X a l iha => simp [iha]
    constructor
    · intro k hk
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [ih.1 x.1 (by omega), hcoeff_h x.2 (by omega)]
    · simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, PowerSeries.coeff_mul]
      have hsplit : ∀ (A B : Aε),
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 B =
            PowerSeries.coeff m A * PowerSeries.coeff 0 B +
            PowerSeries.coeff 0 A * PowerSeries.coeff m B +
            ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun x => x.1 ≠ m ∧ x.1 ≠ 0),
              PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 B := by
        intro A B
        have hmem1 : (m, 0) ∈ Finset.HasAntidiagonal.antidiagonal m :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)
        have hmem2 : (0, m) ∈ Finset.HasAntidiagonal.antidiagonal m :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)
        have hne12 : (m, 0) ≠ (0, m) := by
          intro heq
          have : m = 0 := congrArg Prod.fst heq
          omega
        rw [← Finset.add_sum_erase _ _ hmem1]
        have hmem2' : (0, m) ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (m, 0) :=
          Finset.mem_erase.mpr ⟨hne12.symm, hmem2⟩
        rw [← Finset.add_sum_erase _ _ hmem2']
        have hfilt : ((Finset.HasAntidiagonal.antidiagonal m).erase (m, 0)).erase (0, m) =
            (Finset.HasAntidiagonal.antidiagonal m).filter (fun x => x.1 ≠ m ∧ x.1 ≠ 0) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter,
            Prod.mk.injEq, ne_eq]
          omega
        rw [hfilt]
        ring
      rw [hsplit, hsplit]
      have hmid :
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun x => x.1 ≠ m ∧ x.1 ≠ 0),
            PowerSeries.coeff x.1 (MvPolynomial.eval₂ PowerSeries.C h p) *
              PowerSeries.coeff x.2 (h j) =
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun x => x.1 ≠ m ∧ x.1 ≠ 0),
            PowerSeries.coeff x.1 (MvPolynomial.eval₂ PowerSeries.C g p) *
              PowerSeries.coeff x.2 (g j) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [ih.1 x.1 (by omega), hcoeff_h x.2 (by omega)]
      rw [hmid, ih.2, ih.1 0 (by omega), hcoeff_h 0 (by omega), hcoeff_hm]
      have h0p := h0_eval g p
      have h0g : PowerSeries.coeff 0 (g j) = PowerSeries.constantCoeff (g j) :=
        PowerSeries.coeff_zero_eq_constantCoeff_apply (g j)
      rw [h0p, h0g]
      have hpderiv : ∀ l : Fin N, MvPolynomial.pderiv l (p * MvPolynomial.X j) =
          MvPolynomial.pderiv l p * MvPolynomial.X j +
            if l = j then p else 0 := by
        intro l
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [hlj, Ne.symm hlj]
      have hsum : ∑ l : Fin N, MvPolynomial.eval (fun i => PowerSeries.constantCoeff (g i))
            (MvPolynomial.pderiv l (p * MvPolynomial.X j)) * u l =
          (∑ l : Fin N, MvPolynomial.eval (fun i => PowerSeries.constantCoeff (g i))
            (MvPolynomial.pderiv l p) * u l) * PowerSeries.constantCoeff (g j) +
          MvPolynomial.eval (fun i => PowerSeries.constantCoeff (g i)) p * u j := by
        simp_rw [hpderiv, map_add, map_mul, MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro l _
          ring
        · simp [apply_ite]
      rw [hsum]
      ring

lemma coeff_eval₂_congr {N : ℕ} {m : ℕ} (g₁ g₂ : Fin N → Aε)
    (hagree : ∀ j k, k ≤ m → PowerSeries.coeff k (g₁ j) = PowerSeries.coeff k (g₂ j))
    (q : MvPolynomial (Fin N) At) :
    ∀ k ≤ m, PowerSeries.coeff k (MvPolynomial.eval₂ PowerSeries.C g₁ q) =
      PowerSeries.coeff k (MvPolynomial.eval₂ PowerSeries.C g₂ q) := by
  induction q using MvPolynomial.induction_on with
  | C a => intro k _; simp
  | add p₁ p₂ ih₁ ih₂ =>
    intro k hk
    simp only [MvPolynomial.eval₂_add, map_add, ih₁ k hk, ih₂ k hk]
  | mul_X p j ih =>
    intro k hk
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [ih x.1 (by omega), hagree j x.2 (by omega)]

lemma coeff_X_mul_cube_congr {m : ℕ} (a b : Aε)
    (hagree : ∀ k < m, PowerSeries.coeff k a = PowerSeries.coeff k b) :
    PowerSeries.coeff m (PowerSeries.X * a ^ 3) = PowerSeries.coeff m (PowerSeries.X * b ^ 3) := by
  cases m with
  | zero => simp
  | succ m' =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    have hpow : ∀ (n : ℕ) (k : ℕ), k ≤ m' →
        PowerSeries.coeff k (a ^ n) = PowerSeries.coeff k (b ^ n) := by
      intro n
      induction n with
      | zero => intro k _; simp
      | succ n ih =>
        intro k hk
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [ih x.1 (by omega), hagree x.2 (by omega)]
    exact hpow 3 m' le_rfl

lemma hensel_lift {N : ℕ} (P : Fin N → MvPolynomial (Fin N) Rt)
    (f : Fin N → At)
    (hsol : ∀ i, MvPolynomial.eval₂ rtToAt f (P i) = 0)
    (hjac : (Matrix.of fun i j => PowerSeries.constantCoeff
      (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv j (P i)))).det ≠ 0) :
    ∃ ftilde : Fin N → Aε,
      (∀ i, PowerSeries.constantCoeff (ftilde i) = f i) ∧
      (∀ i, PowerSeries.X * (ftilde i) ^ 3 +
        MvPolynomial.eval₂ sToAε ftilde ((P i).map Polynomial.C) = 0) := by
  let Pt : Fin N → MvPolynomial (Fin N) At := fun i => (P i).map rtToAt
  let J : Matrix (Fin N) (Fin N) At :=
    Matrix.of fun i j => MvPolynomial.eval f (MvPolynomial.pderiv j (Pt i))
  have hJdet_const : PowerSeries.constantCoeff J.det ≠ 0 := by
    have hmap : J.map PowerSeries.constantCoeff =
        Matrix.of fun i j => PowerSeries.constantCoeff
          (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv j (P i))) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, J, Pt]
      rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map]
    have hdet_eq : PowerSeries.constantCoeff J.det = (J.map PowerSeries.constantCoeff).det :=
      RingHom.map_det PowerSeries.constantCoeff J
    rw [hdet_eq, hmap]
    exact hjac
  have hJdet_unit : IsUnit J.det :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hJdet_const)
  obtain ⟨uDet, huDet⟩ := hJdet_unit
  let Jinv : Matrix (Fin N) (Fin N) At := (↑uDet⁻¹ : At) • J.adjugate
  have hJJinv : J * Jinv = 1 := by
    simp only [Jinv, Matrix.mul_smul, Matrix.mul_adjugate, huDet.symm, smul_smul]
    simp
  -- Define coefficients c : ℕ → (Fin N → At) by strong recursion
  let evalTrunc : (Fin N → Aε) → Fin N → Aε := fun g i =>
    PowerSeries.X * (g i) ^ 3 + MvPolynomial.eval₂ PowerSeries.C g (Pt i)
  let c : ℕ → (Fin N → At) :=
    WellFounded.fix (C := fun _ => Fin N → At) Nat.lt_wfRel.wf (fun m rec =>
      if hm : m = 0 then f
      else
        let g : Fin N → Aε := fun j =>
          ∑ k ∈ (Finset.range m).attach,
            PowerSeries.C (rec k.1 (Finset.mem_range.mp k.2) j) * PowerSeries.X ^ k.1;
        - (Jinv *ᵥ fun i => PowerSeries.coeff m (evalTrunc g i)))
  have hc0 : c 0 = f := by
    dsimp only [c]
    rw [WellFounded.fix_eq]
    simp
  let trunc : ℕ → (Fin N → Aε) := fun m j =>
    ∑ k ∈ Finset.range m, PowerSeries.C (c k j) * PowerSeries.X ^ k
  have hc_succ : ∀ m, 1 ≤ m →
      c m = - (Jinv *ᵥ fun i => PowerSeries.coeff m (evalTrunc (trunc m) i)) := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    conv_lhs => dsimp only [c]
    rw [WellFounded.fix_eq]
    simp only [hm0, ↓reduceDIte]
    have hg_eq : (fun j => ∑ k ∈ (Finset.range m).attach,
        PowerSeries.C (c k.1 j) * PowerSeries.X ^ k.1) = trunc m := by
      funext j
      exact Finset.sum_attach (Finset.range m) (fun k => PowerSeries.C (c k j) * PowerSeries.X ^ k)
    exact congrArg (fun g => - (Jinv *ᵥ fun i => PowerSeries.coeff m (evalTrunc g i))) hg_eq
  have htrunc_coeff : ∀ m j k, PowerSeries.coeff k (trunc m j) = if k < m then c k j else 0 := by
    intro m j k
    simp only [trunc, map_sum, PowerSeries.coeff_C_mul_X_pow]
    by_cases hk : k < m
    · rw [if_pos hk, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro b hb
      have hbm := Finset.mem_range.mp hb
      simp [show k ≠ b by omega]
  have htrunc_const : ∀ m, 1 ≤ m → ∀ j, PowerSeries.constantCoeff (trunc m j) = f j := by
    intro m hm j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [htrunc_coeff, if_pos (by omega), hc0]
  have htrunc_step : ∀ m j, trunc (m + 1) j = trunc m j + PowerSeries.C (c m j) * PowerSeries.X ^ m := by
    intro m j
    simp [trunc, Finset.sum_range_succ]
  have hzero_trunc : ∀ m i, PowerSeries.coeff m (evalTrunc (trunc (m + 1)) i) = 0 := by
    intro m i
    cases m with
    | zero =>
      simp only [evalTrunc, map_add, PowerSeries.coeff_zero_X_mul, zero_add]
      have h0 : PowerSeries.coeff 0 (MvPolynomial.eval₂ PowerSeries.C (trunc 1) (Pt i)) =
          MvPolynomial.eval f (Pt i) := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        have hstep : ∀ q : MvPolynomial (Fin N) At,
            PowerSeries.constantCoeff (MvPolynomial.eval₂ PowerSeries.C (trunc 1) q) =
              MvPolynomial.eval f q := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C a => simp
          | add a b iha ihb => simp [iha, ihb]
          | mul_X a j iha => simp [iha, htrunc_const 1 le_rfl j]
        exact hstep (Pt i)
      rw [h0]
      simpa [Pt, MvPolynomial.eval_map] using hsol i
    | succ m' =>
      have hm : 1 ≤ m' + 1 := by omega
      have heq_fn : trunc (m' + 1 + 1) =
          fun j => trunc (m' + 1) j + PowerSeries.C (c (m' + 1) j) * PowerSeries.X ^ (m' + 1) := by
        funext j; exact htrunc_step (m' + 1) j
      rw [heq_fn]
      simp only [evalTrunc, map_add]
      have hcube : PowerSeries.coeff (m' + 1)
          (PowerSeries.X * (trunc (m' + 1) i + PowerSeries.C (c (m' + 1) i) * PowerSeries.X ^ (m' + 1)) ^ 3) =
          PowerSeries.coeff (m' + 1) (PowerSeries.X * (trunc (m' + 1) i) ^ 3) := by
        apply coeff_X_mul_cube_congr
        intro k hk
        simp [PowerSeries.coeff_C_mul_X_pow, Nat.ne_of_lt hk]
      rw [hcube]
      have htay := (coeff_eval₂_add_X_pow hm (trunc (m' + 1)) (c (m' + 1)) (Pt i)).2
      rw [htay]
      have hconst_eq : (fun l => PowerSeries.constantCoeff (trunc (m' + 1) l)) = f := by
        funext l; exact htrunc_const (m' + 1) hm l
      rw [hconst_eq]
      have hmul : ∑ j : Fin N, MvPolynomial.eval f (MvPolynomial.pderiv j (Pt i)) * c (m' + 1) j =
          (J *ᵥ c (m' + 1)) i := rfl
      rw [hmul, hc_succ (m' + 1) hm]
      have hlin : (J *ᵥ -(Jinv *ᵥ fun i => PowerSeries.coeff (m' + 1) (evalTrunc (trunc (m' + 1)) i))) i =
          - PowerSeries.coeff (m' + 1) (evalTrunc (trunc (m' + 1)) i) := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hJJinv, Matrix.one_mulVec, Pi.neg_apply]
      rw [hlin]
      simp only [evalTrunc, map_add]
      ring
  let ftilde : Fin N → Aε := fun j => PowerSeries.mk (fun k => c k j)
  refine ⟨ftilde, ?_, ?_⟩
  · intro i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [ftilde, hc0]
  · intro i
    have hmap_eq : MvPolynomial.eval₂ sToAε ftilde ((P i).map Polynomial.C) =
        MvPolynomial.eval₂ PowerSeries.C ftilde (Pt i) := by
      rw [MvPolynomial.eval₂_map]
      simp only [Pt, MvPolynomial.eval₂_map]
      congr 1
      exact RingHom.ext fun r => sToAε_C r
    rw [hmap_eq]
    apply PowerSeries.ext
    intro m
    rw [map_zero]
    have hagree : ∀ j k, k ≤ m →
        PowerSeries.coeff k (ftilde j) = PowerSeries.coeff k (trunc (m + 1) j) := by
      intro j k hk
      rw [htrunc_coeff, if_pos (by omega)]
      simp [ftilde]
    have h1 : PowerSeries.coeff m (PowerSeries.X * (ftilde i) ^ 3) =
        PowerSeries.coeff m (PowerSeries.X * (trunc (m + 1) i) ^ 3) := by
      apply coeff_X_mul_cube_congr
      intro k hk
      exact hagree i k (by omega)
    have h2 : PowerSeries.coeff m (MvPolynomial.eval₂ PowerSeries.C ftilde (Pt i)) =
        PowerSeries.coeff m (MvPolynomial.eval₂ PowerSeries.C (trunc (m + 1)) (Pt i)) :=
      coeff_eval₂_congr ftilde (trunc (m + 1)) hagree (Pt i) m le_rfl
    rw [map_add, h1, h2]
    exact hzero_trunc m i

/-! t-degree bookkeeping and reduction modulo perturbed ideal -/

noncomputable def tDeg (p : Sε) : ℕ :=
  p.support.sup fun k => (p.coeff k).natDegree

lemma tDeg_le_iff {p : Sε} {d : ℕ} : tDeg p ≤ d ↔ ∀ k, (p.coeff k).natDegree ≤ d := by
  constructor
  · intro h k
    by_cases hk : k ∈ p.support
    · exact le_trans (Finset.le_sup (f := fun k => (p.coeff k).natDegree) hk) h
    · rw [Polynomial.notMem_support_iff.mp hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · intro h
    exact Finset.sup_le fun k _ => h k

lemma tDeg_zero : tDeg 0 = 0 := by simp [tDeg]

lemma tDeg_one : tDeg 1 = 0 := by
  apply Nat.le_zero.mp
  rw [tDeg_le_iff]
  intro k
  by_cases hk : k = 0
  · subst hk; simp
  · simp [Polynomial.coeff_one, hk]

lemma tDeg_C (r : Rt) : tDeg (Polynomial.C r) = r.natDegree := by
  apply le_antisymm
  · rw [tDeg_le_iff]
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Polynomial.coeff_C, hk]
  · have h := tDeg_le_iff.mp (le_refl (tDeg (Polynomial.C r))) 0
    simpa using h

lemma tDeg_X_pow (n : ℕ) : tDeg ((Polynomial.X : Sε) ^ n) = 0 := by
  apply Nat.le_zero.mp
  rw [tDeg_le_iff]
  intro k
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp

lemma tDeg_add (p q : Sε) : tDeg (p + q) ≤ max (tDeg p) (tDeg q) := by
  rw [tDeg_le_iff]
  intro k
  rw [Polynomial.coeff_add]
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le_max (tDeg_le_iff.mp le_rfl k) (tDeg_le_iff.mp le_rfl k))

lemma tDeg_neg (p : Sε) : tDeg (-p) = tDeg p := by
  apply le_antisymm
  · rw [tDeg_le_iff]
    intro k
    rw [Polynomial.coeff_neg, Polynomial.natDegree_neg]
    exact tDeg_le_iff.mp le_rfl k
  · rw [tDeg_le_iff]
    intro k
    have h := tDeg_le_iff.mp (le_refl (tDeg (-p))) k
    simpa [Polynomial.coeff_neg] using h

lemma tDeg_sub (p q : Sε) : tDeg (p - q) ≤ max (tDeg p) (tDeg q) := by
  rw [sub_eq_add_neg]
  exact le_trans (tDeg_add _ _) (by rw [tDeg_neg])

lemma tDeg_mul (p q : Sε) : tDeg (p * q) ≤ tDeg p + tDeg q := by
  rw [tDeg_le_iff]
  intro k
  rw [Polynomial.coeff_mul]
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun x _ => ?_)
  exact le_trans (Polynomial.natDegree_mul_le)
    (Nat.add_le_add (tDeg_le_iff.mp le_rfl x.1) (tDeg_le_iff.mp le_rfl x.2))

lemma tDeg_sum {ι : Type*} (s : Finset ι) (f : ι → Sε) (d : ℕ)
    (hf : ∀ i ∈ s, tDeg (f i) ≤ d) : tDeg (∑ i ∈ s, f i) ≤ d := by
  induction s using Finset.cons_induction with
  | empty => simp [tDeg_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact le_trans (tDeg_add _ _) (max_le (hf a (Finset.mem_cons_self _ _))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi)))

noncomputable def polyTDeg (P : Polynomial Sε) : ℕ :=
  P.support.sup fun j => tDeg (P.coeff j)

lemma polyTDeg_le_iff {P : Polynomial Sε} {d : ℕ} :
    polyTDeg P ≤ d ↔ ∀ j, tDeg (P.coeff j) ≤ d := by
  constructor
  · intro h j
    by_cases hj : j ∈ P.support
    · exact le_trans (Finset.le_sup (f := fun j => tDeg (P.coeff j)) hj) h
    · rw [Polynomial.notMem_support_iff.mp hj, tDeg_zero]
      exact Nat.zero_le _
  · intro h
    exact Finset.sup_le fun j _ => h j

lemma polyTDeg_zero : polyTDeg 0 = 0 := by simp [polyTDeg]

lemma polyTDeg_one : polyTDeg 1 = 0 := by
  apply Nat.le_zero.mp
  rw [polyTDeg_le_iff]
  intro j
  by_cases hj : j = 0
  · subst hj; simpa using tDeg_one.le
  · simp [Polynomial.coeff_one, hj, tDeg_zero]

lemma polyTDeg_C (p : Sε) : polyTDeg (Polynomial.C p) = tDeg p := by
  apply le_antisymm
  · rw [polyTDeg_le_iff]
    intro j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Polynomial.coeff_C, hj, tDeg_zero]
  · have h := polyTDeg_le_iff.mp (le_refl (polyTDeg (Polynomial.C p))) 0
    simpa using h

lemma polyTDeg_X : polyTDeg (Polynomial.X : Polynomial Sε) = 0 := by
  apply Nat.le_zero.mp
  rw [polyTDeg_le_iff]
  intro j
  rw [Polynomial.coeff_X]
  split_ifs
  · exact tDeg_one.le
  · exact tDeg_zero.le

lemma polyTDeg_add (P Q : Polynomial Sε) : polyTDeg (P + Q) ≤ max (polyTDeg P) (polyTDeg Q) := by
  rw [polyTDeg_le_iff]
  intro j
  rw [Polynomial.coeff_add]
  exact le_trans (tDeg_add _ _) (max_le_max (polyTDeg_le_iff.mp le_rfl j) (polyTDeg_le_iff.mp le_rfl j))

lemma polyTDeg_neg (P : Polynomial Sε) : polyTDeg (-P) = polyTDeg P := by
  apply le_antisymm
  · rw [polyTDeg_le_iff]
    intro j
    rw [Polynomial.coeff_neg, tDeg_neg]
    exact polyTDeg_le_iff.mp le_rfl j
  · rw [polyTDeg_le_iff]
    intro j
    have h := polyTDeg_le_iff.mp (le_refl (polyTDeg (-P))) j
    simpa [Polynomial.coeff_neg, tDeg_neg] using h

lemma polyTDeg_sub (P Q : Polynomial Sε) : polyTDeg (P - Q) ≤ max (polyTDeg P) (polyTDeg Q) := by
  have h : P - Q = P + -Q := sub_eq_add_neg P Q
  rw [h]
  exact le_trans (polyTDeg_add _ _) (by rw [polyTDeg_neg])

lemma polyTDeg_mul (P Q : Polynomial Sε) : polyTDeg (P * Q) ≤ polyTDeg P + polyTDeg Q := by
  rw [polyTDeg_le_iff]
  intro j
  rw [Polynomial.coeff_mul]
  exact tDeg_sum _ _ _ fun x _ =>
    le_trans (tDeg_mul _ _) (Nat.add_le_add (polyTDeg_le_iff.mp le_rfl x.1) (polyTDeg_le_iff.mp le_rfl x.2))

lemma polyTDeg_zsmul (z : ℤ) (P : Polynomial Sε) : polyTDeg (z • P) ≤ polyTDeg P := by
  rw [polyTDeg_le_iff]
  intro j
  rw [Polynomial.coeff_smul, zsmul_eq_mul]
  have h1 : tDeg (z : Sε) = 0 := by
    apply Nat.le_zero.mp
    rw [tDeg_le_iff]
    intro k
    have : (z : Sε) = Polynomial.C (z : Rt) := by simp
    rw [this, Polynomial.coeff_C]
    split_ifs <;> simp
  exact le_trans (tDeg_mul _ _) (by rw [h1, zero_add]; exact polyTDeg_le_iff.mp le_rfl j)

lemma polyTDeg_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial Sε) (d : ℕ)
    (hf : ∀ i ∈ s, polyTDeg (f i) ≤ d) : polyTDeg (∑ i ∈ s, f i) ≤ d := by
  induction s using Finset.cons_induction with
  | empty => simp [polyTDeg_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact le_trans (polyTDeg_add _ _) (max_le (hf a (Finset.mem_cons_self _ _))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi)))

lemma polyTDeg_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial Sε) (d : ℕ)
    (hf : ∀ i ∈ s, polyTDeg (f i) ≤ d) : polyTDeg (∏ i ∈ s, f i) ≤ s.card * d := by
  induction s using Finset.cons_induction with
  | empty => simp [polyTDeg_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, Nat.succ_mul]
    have h1 := polyTDeg_mul (f a) (∏ i ∈ s, f i)
    have h2 := hf a (Finset.mem_cons_self _ _)
    have h3 := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    omega

/-! Reduction Lemma and Main Order Bound Theorem -/

abbrev BasisIdx (N : ℕ) := Fin N → Fin 3

noncomputable def basisExp {N : ℕ} (b : BasisIdx N) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (b i : ℕ))

lemma basisExp_apply {N : ℕ} (b : BasisIdx N) (i : Fin N) : basisExp b i = (b i : ℕ) := by
  simp [basisExp]

lemma sum_mul_sub {α R : Type*} [Ring R] (s : Finset α) (a b c : α → R) :
    ∑ x ∈ s, a x * (b x - c x) = (∑ x ∈ s, a x * b x) - ∑ x ∈ s, a x * c x := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _

private lemma neg_mul_quad {R : Type*} [CommRing R] (a b c d e f g h : R)
    (h1 : e = -(a * c)) (h2 : e = f * g) (h3 : b * d = h) :
    -(a * b * (c * d)) = f * (g * h) := by
  calc -(a * b * (c * d)) = (-(a * c)) * (b * d) := by ring
    _ = e * h := by rw [← h1, h3]
    _ = f * (g * h) := by rw [h2]; ring

private lemma add_neg_sub_eq {R : Type*} [AddCommGroup R] (a b c : R) :
    (a + b) + (-b - c) = a - c := by abel

lemma reduction_lemma {N : ℕ} (P : Fin N → MvPolynomial (Fin N) Rt)
    (hdegY : ∀ i, (P i).totalDegree ≤ 2)
    (hdegT : ∀ i m, ((P i).coeff m).natDegree ≤ 1)
    (Ptilde : Fin N → MvPolynomial (Fin N) Sε)
    (hPt : ∀ i, Ptilde i = MvPolynomial.C Polynomial.X * (MvPolynomial.X i) ^ 3 +
      (P i).map Polynomial.C) :
    let I : Ideal (MvPolynomial (Fin N) Sε) := Ideal.span (Set.range Ptilde)
    ∀ (e : Fin N →₀ ℕ),
      let s := e.sum fun _ k => k
      ∃ c : BasisIdx N → Sε,
        (∀ b, tDeg (c b) ≤ s) ∧
        MvPolynomial.C (Polynomial.X ^ s) * MvPolynomial.monomial e 1 -
          ∑ b : BasisIdx N, MvPolynomial.C (c b) * MvPolynomial.monomial (basisExp b) 1 ∈ I := by
  intro I e
  induction hs : (e.sum fun _ k => k) using Nat.strong_induction_on generalizing e with
  | h s ih =>
    by_cases hsmall : ∀ i : Fin N, e i ≤ 2
    · let b₀ : BasisIdx N := fun i => ⟨e i, by have := hsmall i; omega⟩
      have hb₀ : basisExp b₀ = e := by
        ext i; simp [basisExp_apply, b₀]
      refine ⟨fun b => if b = b₀ then Polynomial.X ^ s else 0, ?_, ?_⟩
      · intro b
        dsimp only
        split_ifs
        · rw [tDeg_X_pow]; exact Nat.zero_le _
        · rw [tDeg_zero]; exact Nat.zero_le _
      · rw [Finset.sum_eq_single b₀]
        · simp [hb₀]
        · intro b _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ b₀) h
    · push_neg at hsmall
      obtain ⟨i₀, hi₀⟩ := hsmall
      let e' : Fin N →₀ ℕ := e - Finsupp.single i₀ 3
      have he_split : e = e' + Finsupp.single i₀ 3 := by
        ext i
        simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hi : i = i₀
        · subst hi; simp; omega
        · rw [if_neg (Ne.symm hi)]; simp
      have hs_ge : 3 ≤ s := by
        rw [← hs]
        have hmem : i₀ ∈ e.support := Finsupp.mem_support_iff.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _) hmem
        exact le_trans hi₀ hle
      have hs' : (e'.sum fun _ k => k) + 3 = s := by
        rw [← hs, he_split]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        simp [Finsupp.sum_single_index]
      have hmon_split : (MvPolynomial.monomial e 1 : MvPolynomial (Fin N) Sε) =
          MvPolynomial.monomial e' 1 * (MvPolynomial.X i₀) ^ 3 := by
        rw [he_split, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
      -- For each m in (P i₀).support, reduce e' + m
      have hsub : ∀ m ∈ (P i₀).support,
          let em := e' + m
          let sm := em.sum fun _ k => k
          sm ≤ s - 1 ∧
          ∃ cm : BasisIdx N → Sε,
            (∀ b, tDeg (cm b) ≤ sm) ∧
            MvPolynomial.C (Polynomial.X ^ sm) * MvPolynomial.monomial em 1 -
              ∑ b : BasisIdx N, MvPolynomial.C (cm b) * MvPolynomial.monomial (basisExp b) 1 ∈ I := by
        intro m hm
        have hm_deg : (m.sum fun _ k => k) ≤ 2 := by
          have h1 := MvPolynomial.le_totalDegree hm
          exact le_trans h1 (hdegY i₀)
        have hsm : ((e' + m).sum fun _ k => k) = (e'.sum fun _ k => k) + (m.sum fun _ k => k) := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        have hlt : ((e' + m).sum fun _ k => k) ≤ s - 1 := by omega
        exact ⟨hlt, ih _ (by omega) (e' + m) rfl⟩
      classical
      choose hsm_le cm hcm_deg hcm_mem using fun (m : (P i₀).support) => hsub m.1 m.2
      let coeff_fn : BasisIdx N → Sε := fun b =>
        ∑ m ∈ (P i₀).support.attach,
          Polynomial.X ^ (s - 1 - ((e' + m.1).sum fun _ k => k)) *
            Polynomial.C (- (P i₀).coeff m.1) * cm m b
      refine ⟨coeff_fn, ?_, ?_⟩
      · intro b
        apply tDeg_sum
        intro m _
        have h1 := tDeg_mul (Polynomial.X ^ (s - 1 - ((e' + m.1).sum fun _ k => k)) *
            Polynomial.C (- (P i₀).coeff m.1)) (cm m b)
        have h2 := tDeg_mul (Polynomial.X ^ (s - 1 - ((e' + m.1).sum fun _ k => k)))
            (Polynomial.C (- (P i₀).coeff m.1))
        rw [tDeg_X_pow, tDeg_C, Polynomial.natDegree_neg] at h2
        have h3 := hdegT i₀ m.1
        have h4 := hcm_deg m b
        have h5 := hsm_le m
        omega
      · -- Show difference is in I
        have hmem_Pi : Ptilde i₀ ∈ I := Ideal.subset_span ⟨i₀, rfl⟩
        have hstep1 : MvPolynomial.C (Polynomial.X ^ s) * MvPolynomial.monomial e 1 +
            MvPolynomial.C (Polynomial.X ^ (s - 1)) * MvPolynomial.monomial e' 1 *
              (P i₀).map Polynomial.C ∈ I := by
          have hmul_eq : MvPolynomial.C (Polynomial.X ^ s) * MvPolynomial.monomial e 1 +
              MvPolynomial.C (Polynomial.X ^ (s - 1)) * MvPolynomial.monomial e' 1 *
                (P i₀).map Polynomial.C =
              (MvPolynomial.C (Polynomial.X ^ (s - 1)) * MvPolynomial.monomial e' 1) *
                Ptilde i₀ := by
            rw [hPt i₀, hmon_split]
            have hexp : Polynomial.X ^ s = Polynomial.X ^ (s - 1) * (Polynomial.X : Sε) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hexp, map_mul]
            ring
          rw [hmul_eq]
          exact I.mul_mem_left _ hmem_Pi
        -- Expand -(P i₀).map C as sum over support
        have hexpand : - (MvPolynomial.C (Polynomial.X ^ (s - 1)) * MvPolynomial.monomial e' 1 *
            (P i₀).map Polynomial.C) =
            ∑ m ∈ (P i₀).support.attach,
              MvPolynomial.C (Polynomial.X ^ (s - 1 - ((e' + m.1).sum fun _ k => k)) *
                Polynomial.C (- (P i₀).coeff m.1)) *
                (MvPolynomial.C (Polynomial.X ^ ((e' + m.1).sum fun _ k => k)) *
                  MvPolynomial.monomial (e' + m.1) 1) := by
          have hP_sum : (P i₀).map Polynomial.C =
              ∑ m ∈ (P i₀).support,
                MvPolynomial.C (Polynomial.C ((P i₀).coeff m)) * MvPolynomial.monomial m 1 := by
            conv_lhs => rw [(P i₀).as_sum]
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro m _
            rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, mul_one]
          rw [hP_sum, Finset.mul_sum]
          have hneg_sum : -(∑ m ∈ (P i₀).support,
              MvPolynomial.C (Polynomial.X ^ (s - 1)) * MvPolynomial.monomial e' 1 *
                (MvPolynomial.C (Polynomial.C ((P i₀).coeff m)) * MvPolynomial.monomial m 1)) =
              ∑ m ∈ (P i₀).support,
              -(MvPolynomial.C (Polynomial.X ^ (s - 1)) * MvPolynomial.monomial e' 1 *
                (MvPolynomial.C (Polynomial.C ((P i₀).coeff m)) * MvPolynomial.monomial m 1)) :=
            by rw [Finset.sum_neg_distrib]
          rw [hneg_sum, ← Finset.sum_attach (P i₀).support]
          apply Finset.sum_congr rfl
          intro m _
          have h5 := hsm_le m
          have hpow : (Polynomial.X : Sε) ^ (s - 1 - ((e' + m.1).sum fun _ k => k)) *
              Polynomial.X ^ ((e' + m.1).sum fun _ k => k) = Polynomial.X ^ (s - 1) := by
            rw [← pow_add, Nat.sub_add_cancel h5]
          have hmon : (MvPolynomial.monomial e' 1 : MvPolynomial (Fin N) Sε) *
              MvPolynomial.monomial m.1 1 =
              MvPolynomial.monomial (e' + m.1) 1 := by
            rw [MvPolynomial.monomial_mul, mul_one]
          have h1s : (Polynomial.X : Sε) ^ (s - 1) * Polynomial.C (- (P i₀).coeff m.1) =
              - ((Polynomial.X : Sε) ^ (s - 1) * Polynomial.C ((P i₀).coeff m.1)) := by
            rw [map_neg]; ring
          have hCneg : (MvPolynomial.C (Polynomial.X ^ (s - 1) * Polynomial.C (- (P i₀).coeff m.1)) :
              MvPolynomial (Fin N) Sε) =
              - (MvPolynomial.C (Polynomial.X ^ (s - 1)) *
                MvPolynomial.C (Polynomial.C ((P i₀).coeff m.1))) := by
            rw [h1s, map_neg, map_mul]
          have hCsplit : (MvPolynomial.C (Polynomial.X ^ (s - 1) * Polynomial.C (- (P i₀).coeff m.1)) :
              MvPolynomial (Fin N) Sε) =
              MvPolynomial.C (Polynomial.X ^ (s - 1 - ((e' + m.1).sum fun _ k => k)) *
                Polynomial.C (- (P i₀).coeff m.1)) *
              MvPolynomial.C (Polynomial.X ^ ((e' + m.1).sum fun _ k => k)) := by
            rw [← map_mul, mul_right_comm, hpow]
          exact neg_mul_quad (R := MvPolynomial (Fin N) Sε) _ _ _ _ _ _ _ _ hCneg hCsplit hmon
        have hstep2 : ∑ m ∈ (P i₀).support.attach,
              MvPolynomial.C (Polynomial.X ^ (s - 1 - ((e' + m.1).sum fun _ k => k)) *
                Polynomial.C (- (P i₀).coeff m.1)) *
                (MvPolynomial.C (Polynomial.X ^ ((e' + m.1).sum fun _ k => k)) *
                  MvPolynomial.monomial (e' + m.1) 1 -
                  ∑ b : BasisIdx N, MvPolynomial.C (cm m b) * MvPolynomial.monomial (basisExp b) 1)
              ∈ I := by
          apply I.sum_mem
          intro m _
          exact I.mul_mem_left _ (hcm_mem m)
        have hcomb := I.add_mem hstep1 hstep2
        have hsimp : (MvPolynomial.C (Polynomial.X ^ s) * MvPolynomial.monomial e 1 +
            MvPolynomial.C (Polynomial.X ^ (s - 1)) * MvPolynomial.monomial e' 1 *
              (P i₀).map Polynomial.C) +
            ∑ m ∈ (P i₀).support.attach,
              MvPolynomial.C (Polynomial.X ^ (s - 1 - ((e' + m.1).sum fun _ k => k)) *
                Polynomial.C (- (P i₀).coeff m.1)) *
                (MvPolynomial.C (Polynomial.X ^ ((e' + m.1).sum fun _ k => k)) *
                  MvPolynomial.monomial (e' + m.1) 1 -
                  ∑ b : BasisIdx N, MvPolynomial.C (cm m b) * MvPolynomial.monomial (basisExp b) 1) =
            MvPolynomial.C (Polynomial.X ^ s) * MvPolynomial.monomial e 1 -
              ∑ b : BasisIdx N, MvPolynomial.C (coeff_fn b) * MvPolynomial.monomial (basisExp b) 1 := by
          have hsub_sum : ∑ m ∈ (P i₀).support.attach,
              MvPolynomial.C (Polynomial.X ^ (s - 1 - ((e' + m.1).sum fun _ k => k)) *
                Polynomial.C (- (P i₀).coeff m.1)) *
                (MvPolynomial.C (Polynomial.X ^ ((e' + m.1).sum fun _ k => k)) *
                  MvPolynomial.monomial (e' + m.1) 1 -
                  ∑ b : BasisIdx N, MvPolynomial.C (cm m b) * MvPolynomial.monomial (basisExp b) 1) =
              - (MvPolynomial.C (Polynomial.X ^ (s - 1)) * MvPolynomial.monomial e' 1 *
                  (P i₀).map Polynomial.C) -
              ∑ m ∈ (P i₀).support.attach,
                MvPolynomial.C (Polynomial.X ^ (s - 1 - ((e' + m.1).sum fun _ k => k)) *
                  Polynomial.C (- (P i₀).coeff m.1)) *
                  (∑ b : BasisIdx N, MvPolynomial.C (cm m b) * MvPolynomial.monomial (basisExp b) 1) := by
            rw [hexpand]
            exact sum_mul_sub _ _ _ _
          rw [hsub_sum]
          have hswap : ∑ m ∈ (P i₀).support.attach,
              MvPolynomial.C (Polynomial.X ^ (s - 1 - ((e' + m.1).sum fun _ k => k)) *
                Polynomial.C (- (P i₀).coeff m.1)) *
                (∑ b : BasisIdx N, MvPolynomial.C (cm m b) * MvPolynomial.monomial (basisExp b) 1) =
              ∑ b : BasisIdx N, MvPolynomial.C (coeff_fn b) * MvPolynomial.monomial (basisExp b) 1 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro b _
            simp only [coeff_fn, map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro m _
            simp only [map_mul, mul_assoc]
          rw [hswap]
          exact add_neg_sub_eq (R := MvPolynomial (Fin N) Sε) _ _ _
        rw [← hsimp]
        exact hcomb

theorem poly_system_order_bound {N : ℕ}
    (P : Fin N → MvPolynomial (Fin N) Rt)
    (hdegY : ∀ i, (P i).totalDegree ≤ 2)
    (hdegT : ∀ i m, ((P i).coeff m).natDegree ≤ 1)
    (f : Fin N → At)
    (hsol : ∀ i, MvPolynomial.eval₂ rtToAt f (P i) = 0)
    (hjac : (Matrix.of fun i j => PowerSeries.constantCoeff
      (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv j (P i)))).det ≠ 0)
    (w : Fin N → ℚ)
    (hδ : (∑ i : Fin N, PowerSeries.C (w i) * f i) ≠ 0) :
    ∃ n ≤ (2 * N + 1) * 3 ^ N,
      PowerSeries.coeff n (∑ i : Fin N, PowerSeries.C (w i) * f i) ≠ 0 := by
  classical
  -- Step 1: Hensel lift to ftilde : Fin N → Aε
  obtain ⟨ftilde, hft_const, hft_sol⟩ := hensel_lift P f hsol hjac
  let Ptilde : Fin N → MvPolynomial (Fin N) Sε := fun i =>
    MvPolynomial.C Polynomial.X * (MvPolynomial.X i) ^ 3 + (P i).map Polynomial.C
  let I : Ideal (MvPolynomial (Fin N) Sε) := Ideal.span (Set.range Ptilde)
  -- Step 2: Build multiplication matrix M for delta_poly
  let K : ℕ := 2 * N + 1
  let δpoly : MvPolynomial (Fin N) Sε :=
    ∑ i : Fin N, MvPolynomial.C (Polynomial.C (Polynomial.C (w i))) * MvPolynomial.X i
  have hred := reduction_lemma P hdegY hdegT Ptilde (fun _ => rfl)
  have hrow : ∀ b : BasisIdx N, ∃ row : BasisIdx N → Sε,
      (∀ b', tDeg (row b') ≤ K) ∧
      MvPolynomial.C (Polynomial.X ^ K) * (δpoly * MvPolynomial.monomial (basisExp b) 1) -
        ∑ b' : BasisIdx N, MvPolynomial.C (row b') * MvPolynomial.monomial (basisExp b') 1 ∈ I := by
    intro b
    have hstep : ∀ i : Fin N,
        let e := basisExp b + Finsupp.single i 1
        let s := e.sum fun _ k => k
        s ≤ K ∧ ∃ c : BasisIdx N → Sε,
          (∀ b', tDeg (c b') ≤ s) ∧
          MvPolynomial.C (Polynomial.X ^ s) * MvPolynomial.monomial e 1 -
            ∑ b' : BasisIdx N, MvPolynomial.C (c b') * MvPolynomial.monomial (basisExp b') 1 ∈ I := by
      intro i
      have hs : ((basisExp b + Finsupp.single i 1).sum fun _ k => k) ≤ K := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        have h1 : (basisExp b).sum (fun _ k => k) ≤ 2 * N := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          calc ∑ j : Fin N, basisExp b j ≤ ∑ _j : Fin N, 2 := by
                apply Finset.sum_le_sum
                intro j _
                rw [basisExp_apply]
                omega
            _ = 2 * N := by simp [mul_comm]
        omega
      exact ⟨hs, hred _⟩
    choose hs_le c hc_deg hc_mem using hstep
    let row : BasisIdx N → Sε := fun b' =>
      ∑ i : Fin N, Polynomial.X ^ (K - ((basisExp b + Finsupp.single i 1).sum fun _ k => k)) *
        Polynomial.C (Polynomial.C (w i)) * c i b'
    refine ⟨row, ?_, ?_⟩
    · intro b'
      apply tDeg_sum
      intro i _
      have h1 := tDeg_mul (Polynomial.X ^ (K - ((basisExp b + Finsupp.single i 1).sum fun _ k => k)) *
          Polynomial.C (Polynomial.C (w i))) (c i b')
      have h2 := tDeg_mul (Polynomial.X ^ (K - ((basisExp b + Finsupp.single i 1).sum fun _ k => k)))
          (Polynomial.C (Polynomial.C (w i)))
      rw [tDeg_X_pow, tDeg_C, Polynomial.natDegree_C] at h2
      have h3 := hc_deg i b'
      have h4 := hs_le i
      omega
    · let fA : Fin N → MvPolynomial (Fin N) Sε := fun i =>
        MvPolynomial.C (Polynomial.X ^ (K - ((basisExp b + Finsupp.single i 1).sum fun _ k => k)) *
          Polynomial.C (Polynomial.C (w i)))
      let fB : Fin N → MvPolynomial (Fin N) Sε := fun i =>
        MvPolynomial.C (Polynomial.X ^ ((basisExp b + Finsupp.single i 1).sum fun _ k => k)) *
          MvPolynomial.monomial (basisExp b + Finsupp.single i 1) 1
      let fC : Fin N → MvPolynomial (Fin N) Sε := fun i =>
        ∑ b' : BasisIdx N, MvPolynomial.C (c i b') * MvPolynomial.monomial (basisExp b') 1
      have hsum_mem : ∑ i : Fin N, fA i * (fB i - fC i) ∈ I :=
        I.sum_mem fun i _ => I.mul_mem_left _ (hc_mem i)
      have heq : ∑ i : Fin N, fA i * (fB i - fC i) =
          MvPolynomial.C (Polynomial.X ^ K) * (δpoly * MvPolynomial.monomial (basisExp b) 1) -
            ∑ b' : BasisIdx N, MvPolynomial.C (row b') * MvPolynomial.monomial (basisExp b') 1 := by
        rw [sum_mul_sub]
        congr 1
        · simp only [δpoly, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hpow : (Polynomial.X : Sε) ^ (K - ((basisExp b + Finsupp.single i 1).sum fun _ k => k)) *
              Polynomial.X ^ ((basisExp b + Finsupp.single i 1).sum fun _ k => k) = Polynomial.X ^ K := by
            rw [← pow_add, Nat.sub_add_cancel (hs_le i)]
          have hmon : (MvPolynomial.X i : MvPolynomial (Fin N) Sε) * MvPolynomial.monomial (basisExp b) 1 =
              MvPolynomial.monomial (basisExp b + Finsupp.single i 1) 1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, add_comm]
          dsimp only [fA, fB]
          rw [← mul_assoc, ← map_mul, mul_right_comm, hpow]
          rw [mul_assoc, hmon, ← mul_assoc, ← map_mul]
        · dsimp only [fA, fC]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b' _
          simp only [row, map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_mul, mul_assoc]
      rw [← heq]
      exact hsum_mem
  choose M hM_deg hM_mem using hrow
  -- Step 3: Evaluate at ftilde and apply adjugate to get charpoly(lam) = 0
  let ev : MvPolynomial (Fin N) Sε →+* Aε := MvPolynomial.eval₂Hom sToAε ftilde
  have hev_I : ∀ q ∈ I, ev q = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨i, rfl⟩
      simp only [ev, MvPolynomial.coe_eval₂Hom, Ptilde, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_X, sToAε_X]
      exact hft_sol i
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]
  let δtilde : Aε := ∑ i : Fin N, PowerSeries.C (PowerSeries.C (w i)) * ftilde i
  have hev_δ : ev δpoly = δtilde := by
    simp only [ev, MvPolynomial.coe_eval₂Hom, δpoly, δtilde, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    apply Finset.sum_congr rfl
    intro i _
    rw [sToAε_C]
    simp [rtToAt, Polynomial.coeToPowerSeries.ringHom]
  let lam : Aε := (PowerSeries.X : Aε) ^ K * δtilde
  let v : BasisIdx N → Aε := fun b => ev (MvPolynomial.monomial (basisExp b) 1)
  have hMv : ((Matrix.scalar (BasisIdx N) lam - (Matrix.of M).map sToAε) *ᵥ v) = 0 := by
    funext b
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    have hdiag : ∑ b' : BasisIdx N, (if b = b' then lam else 0) * v b' = lam * v b := by
      simp
    rw [hdiag]
    have h0 := hev_I _ (hM_mem b)
    simp only [map_sub, map_mul, map_sum] at h0
    have hlhs : ev (MvPolynomial.C (Polynomial.X ^ K)) * (ev δpoly * v b) = lam * v b := by
      simp only [ev, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, map_pow, sToAε_X,
        hev_δ, lam]
      ring
    have hrhs : ∑ b' : BasisIdx N, ev (MvPolynomial.C (M b b')) * v b' =
        ∑ b' : BasisIdx N, sToAε (M b b') * v b' := by
      apply Finset.sum_congr rfl
      intro b' _
      simp [ev]
    rw [hlhs, hrhs] at h0
    simpa [Matrix.map_apply, Matrix.of_apply] using h0
  have hdet0 : (Matrix.scalar (BasisIdx N) lam - (Matrix.of M).map sToAε).det = 0 := by
    let A := Matrix.scalar (BasisIdx N) lam - (Matrix.of M).map sToAε
    have hadj := Matrix.adjugate_mul A
    have h1 : (A.det • (1 : Matrix (BasisIdx N) (BasisIdx N) Aε)) *ᵥ v = 0 := by
      rw [← hadj, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
    have h2 : A.det * v (fun _ => 0) = 0 := by
      have := congrFun h1 (fun _ => 0)
      simpa [Matrix.smul_mulVec] using this
    have hv0 : v (fun _ => 0) = 1 := by
      have hbe : basisExp (fun _ : Fin N => (0 : Fin 3)) = 0 := by
        ext i; simp [basisExp_apply]
      simp [v, hbe]
    rw [hv0, mul_one] at h2
    exact h2
  -- Step 4: Charpoly of M, degree bound, and Psi(eps, t, Z) = chi(eps, t, eps^K * Z)
  let χ : Polynomial Sε := (Matrix.of M).charpoly
  have hχ_monic : χ.Monic := Matrix.charpoly_monic _
  have hχ_deg : χ.natDegree = 3 ^ N := by
    rw [Matrix.charpoly_natDegree_eq_dim]
    simp [BasisIdx]
  have hχ_eval : χ.eval₂ sToAε lam = 0 := by
    have hmap : χ.map sToAε = ((Matrix.of M).map sToAε).charpoly := by
      have hdet : ((Matrix.of M).charmatrix.det).map sToAε =
          ((Matrix.of M).charmatrix.map (Polynomial.mapRingHom sToAε)).det :=
        RingHom.map_det (Polynomial.mapRingHom sToAε) (Matrix.of M).charmatrix
      change ((Matrix.of M).charmatrix.det).map sToAε = _
      rw [hdet]
      congr 1
      ext b₁ b₂
      by_cases h : b₁ = b₂ <;> simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, h]
    rw [← Polynomial.eval_map, hmap, Matrix.eval_charpoly]
    exact hdet0
  have hχ_tdeg : polyTDeg χ ≤ K * 3 ^ N := by
    simp only [χ, Matrix.charpoly, Matrix.det_apply]
    apply polyTDeg_sum
    intro σ _
    refine le_trans (polyTDeg_zsmul _ _) ?_
    have hprod := polyTDeg_prod (Finset.univ : Finset (BasisIdx N))
      (fun b => (Matrix.of M).charmatrix (σ b) b) K (fun b _ => by
        by_cases h : σ b = b
        · simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
            Matrix.diagonal_apply, h, ↓reduceIte, RingHom.mapMatrix_apply, Matrix.map_apply,
            Matrix.of_apply]
          exact le_trans (polyTDeg_sub _ _) (max_le (by rw [polyTDeg_X]; exact Nat.zero_le _)
            (by rw [polyTDeg_C]; exact hM_deg _ _))
        · simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
            Matrix.diagonal_apply, h, ↓reduceIte, zero_sub, RingHom.mapMatrix_apply,
            Matrix.map_apply, Matrix.of_apply]
          rw [polyTDeg_neg, polyTDeg_C]
          exact hM_deg _ _)
    have hcard : (Finset.univ : Finset (BasisIdx N)).card = 3 ^ N := by
      simp [BasisIdx]
    rw [hcard, mul_comm] at hprod
    exact hprod
  -- Define Psi with coeff j = χ.coeff j * X^(K*j)
  let D : ℕ := 3 ^ N
  let Ψ : Polynomial Sε :=
    ∑ j ∈ Finset.range (D + 1), Polynomial.C (χ.coeff j * Polynomial.X ^ (K * j)) * Polynomial.X ^ j
  have hΨ_coeff : ∀ j, Ψ.coeff j = χ.coeff j * Polynomial.X ^ (K * j) := by
    intro j
    simp only [Ψ, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j ≤ D
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero]
      · have hgt : χ.natDegree < j := by rw [hχ_deg]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      · intro b hb
        have := Finset.mem_range.mp hb
        simp [show j ≠ b by omega]
  have hΨ_eval : Ψ.eval₂ sToAε δtilde = 0 := by
    rw [Polynomial.eval₂_eq_sum_range' (n := D + 1)]
    · have hχ_sum : χ.eval₂ sToAε lam =
          ∑ j ∈ Finset.range (D + 1), sToAε (χ.coeff j) * lam ^ j := by
        rw [Polynomial.eval₂_eq_sum_range' (n := D + 1)]
        rw [hχ_deg]; omega
      rw [← hχ_eval, hχ_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hΨ_coeff j, map_mul, map_pow, sToAε_X]
      simp only [lam, mul_pow, ← pow_mul]
      ring
    · rw [Polynomial.natDegree_lt_iff_degree_lt]
      · exact lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
          (Finset.sup_lt_iff (WithBot.bot_lt_coe (D + 1)) |>.mpr fun j hj => by
            have hj' : j < D + 1 := Finset.mem_range.mp hj
            exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr hj'))
      · intro h0
        have hD := hΨ_coeff D
        rw [h0, Polynomial.coeff_zero] at hD
        have hlead : χ.coeff D = 1 := by
          have := hχ_monic.leadingCoeff
          rwa [Polynomial.leadingCoeff, hχ_deg] at this
        rw [hlead, one_mul] at hD
        exact pow_ne_zero (K * D) Polynomial.X_ne_zero hD.symm
  have hΨ_ne : ∃ k : ℕ, ∃ j ≤ D, (Ψ.coeff j).coeff k ≠ 0 := by
    refine ⟨K * D, D, le_rfl, ?_⟩
    rw [hΨ_coeff D]
    have hlead : χ.coeff D = 1 := by
      have := hχ_monic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hχ_deg] at this
    rw [hlead, one_mul, Polynomial.coeff_X_pow_self]
    exact one_ne_zero
  -- Step 5: Divide out minimal power of eps and evaluate at eps = 0
  let m₀ : ℕ := Nat.find hΨ_ne
  have hm₀_spec : ∃ j ≤ D, (Ψ.coeff j).coeff m₀ ≠ 0 := Nat.find_spec hΨ_ne
  have hm₀_min : ∀ k < m₀, ∀ j ≤ D, (Ψ.coeff j).coeff k = 0 := by
    intro k hk j hj
    by_contra hne
    exact Nat.find_min hΨ_ne hk ⟨j, hj, hne⟩
  let shift : Sε → Sε := fun p =>
    ∑ r ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff (r + m₀)) * Polynomial.X ^ r
  have hshift_mul : ∀ j ≤ D, Polynomial.X ^ m₀ * shift (Ψ.coeff j) = Ψ.coeff j := by
    intro j hj
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hk
    · simp only [shift, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hlt : k - m₀ < (Ψ.coeff j).natDegree + 1
      · rw [Finset.sum_eq_single (k - m₀)]
        · simp [Nat.sub_add_cancel hk]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hlt) h
      · rw [Finset.sum_eq_zero]
        · symm
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro b hb
          have := Finset.mem_range.mp hb
          simp [show k - m₀ ≠ b by omega]
    · exact (hm₀_min k (Nat.lt_of_not_ge hk) j hj).symm
  have hshift_coeff0 : ∀ j, (shift (Ψ.coeff j)).coeff 0 = (Ψ.coeff j).coeff m₀ := by
    intro j
    simp only [shift, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
  have hshift_eval : ∑ j ∈ Finset.range (D + 1), sToAε (shift (Ψ.coeff j)) * δtilde ^ j = 0 := by
    have hmul : (PowerSeries.X : Aε) ^ m₀ *
        (∑ j ∈ Finset.range (D + 1), sToAε (shift (Ψ.coeff j)) * δtilde ^ j) = 0 := by
      rw [Finset.mul_sum]
      have heq : ∑ j ∈ Finset.range (D + 1), (PowerSeries.X : Aε) ^ m₀ *
          (sToAε (shift (Ψ.coeff j)) * δtilde ^ j) = Ψ.eval₂ sToAε δtilde := by
        have hΨ_deg_le : Ψ.natDegree < D + 1 := by
          by_cases h0 : Ψ = 0
          · simp [h0]
          · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
            exact lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
              (Finset.sup_lt_iff (WithBot.bot_lt_coe (D + 1)) |>.mpr fun j hj => by
                have hj' : j < D + 1 := Finset.mem_range.mp hj
                exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr hj'))
        rw [Polynomial.eval₂_eq_sum_range' (n := D + 1)]
        swap
        · exact hΨ_deg_le
        apply Finset.sum_congr rfl
        intro j hj
        have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← mul_assoc, ← sToAε_X, ← map_pow, ← map_mul, hshift_mul j hjD]
      rw [heq, hΨ_eval]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m₀ PowerSeries.X_ne_zero)
  -- Apply constantCoeff (eps = 0)
  let δ : At := ∑ i : Fin N, PowerSeries.C (w i) * f i
  have hconst_δ : PowerSeries.constantCoeff δtilde = δ := by
    simp only [δtilde, δ, map_sum, map_mul, PowerSeries.constantCoeff_C, hft_const]
  let Qcoeff : ℕ → Rt := fun j => (Ψ.coeff j).coeff m₀
  have hQ_eval : ∑ j ∈ Finset.range (D + 1), rtToAt (Qcoeff j) * δ ^ j = 0 := by
    have h := congrArg PowerSeries.constantCoeff hshift_eval
    simp only [map_sum, map_mul, map_pow, map_zero, constantCoeff_sToAε, hshift_coeff0,
      hconst_δ] at h
    exact h
  have hQ_deg : ∀ j, (Qcoeff j).natDegree ≤ K * D := by
    intro j
    dsimp only [Qcoeff]
    have ht : tDeg (Ψ.coeff j) ≤ K * D := by
      rw [hΨ_coeff j]
      have hmul := tDeg_mul (χ.coeff j) (Polynomial.X ^ (K * j))
      rw [tDeg_X_pow, add_zero] at hmul
      exact le_trans hmul (polyTDeg_le_iff.mp hχ_tdeg j)
    exact tDeg_le_iff.mp ht m₀
  -- Step 6: Extract lowest j with Qcoeff j ≠ 0 and bound order of δ
  have hQ_ne : ∃ j, j ≤ D ∧ Qcoeff j ≠ 0 := hm₀_spec
  let s₀ : ℕ := Nat.find hQ_ne
  have hs₀_spec : s₀ ≤ D ∧ Qcoeff s₀ ≠ 0 := Nat.find_spec hQ_ne
  have hs₀_min : ∀ j < s₀, Qcoeff j = 0 := by
    intro j hj
    by_contra hne
    exact Nat.find_min hQ_ne hj ⟨by omega, hne⟩
  have hQ_fac : δ ^ s₀ * (rtToAt (Qcoeff s₀) +
      δ * ∑ j ∈ (Finset.range (D + 1)).filter (fun j => s₀ < j),
        rtToAt (Qcoeff j) * δ ^ (j - s₀ - 1)) = 0 := by
    rw [← hQ_eval]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range (D + 1), rtToAt (Qcoeff j) * δ ^ j =
        ∑ j ∈ (Finset.range (D + 1)).filter (fun j => s₀ ≤ j), rtToAt (Qcoeff j) * δ ^ j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with hj
      · rfl
      · rw [hs₀_min j (by omega), map_zero, zero_mul]
    rw [h1]
    have hmem : s₀ ∈ (Finset.range (D + 1)).filter (fun j => s₀ ≤ j) := by
      simp [Nat.lt_succ_iff, hs₀_spec.1]
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase : ((Finset.range (D + 1)).filter (fun j => s₀ ≤ j)).erase s₀ =
        (Finset.range (D + 1)).filter (fun j => s₀ < j) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      omega
    rw [herase]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j hj
      have hjgt : s₀ < j := (Finset.mem_filter.mp hj).2
      have hexp : s₀ + (1 + (j - s₀ - 1)) = j := by omega
      calc δ ^ s₀ * (δ * (rtToAt (Qcoeff j) * δ ^ (j - s₀ - 1)))
          = rtToAt (Qcoeff j) * (δ ^ s₀ * (δ ^ 1 * δ ^ (j - s₀ - 1))) := by ring
        _ = rtToAt (Qcoeff j) * δ ^ (s₀ + (1 + (j - s₀ - 1))) := by rw [pow_add, pow_add]
        _ = rtToAt (Qcoeff j) * δ ^ j := by rw [hexp]
  have hQ_red : rtToAt (Qcoeff s₀) = - (δ * ∑ j ∈ (Finset.range (D + 1)).filter (fun j => s₀ < j),
      rtToAt (Qcoeff j) * δ ^ (j - s₀ - 1)) := by
    have h0 := (mul_eq_zero.mp hQ_fac).resolve_left (pow_ne_zero s₀ hδ)
    exact eq_neg_of_add_eq_zero_left h0
  by_contra hnone
  push_neg at hnone
  let n₀ := (Qcoeff s₀).natDegree
  have hn₀_le : n₀ ≤ K * D := hQ_deg s₀
  have hcoeff_lhs : PowerSeries.coeff n₀ (rtToAt (Qcoeff s₀)) ≠ 0 := by
    rw [coeff_rtToAt]
    exact Polynomial.leadingCoeff_ne_zero.mpr hs₀_spec.2
  have hcoeff_rhs : PowerSeries.coeff n₀ (rtToAt (Qcoeff s₀)) = 0 := by
    rw [hQ_red, map_neg, PowerSeries.coeff_mul]
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx1 : x.1 ≤ (2 * N + 1) * 3 ^ N := le_trans (by omega : x.1 ≤ n₀) hn₀_le
    rw [hnone x.1 hx1, zero_mul]
  exact hcoeff_lhs hcoeff_rhs

end Block1

section Block2

inductive DerivesN {T : Type*} (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | zero (u : List (Symbol T g.NT)) : DerivesN g 0 u u
  | succ {n u m v} : g.Produces u m → DerivesN g n m v → DerivesN g (n + 1) u v

lemma DerivesN.trans {T : Type*} {g : ContextFreeGrammar T} {n k u m v}
    (h1 : DerivesN g n u m) (h2 : DerivesN g k m v) : DerivesN g (n + k) u v := by
  induction h1 with
  | zero => simpa using h2
  | succ hp _ ih =>
    rw [Nat.succ_add]
    exact DerivesN.succ hp (ih h2)

lemma DerivesN.to_derives {T : Type*} {g : ContextFreeGrammar T} {n u v}
    (h : DerivesN g n u v) : g.Derives u v := by
  induction h with
  | zero => exact Relation.ReflTransGen.refl
  | succ hp _ ih => exact Relation.ReflTransGen.head hp ih

lemma derives_iff_exists_derivesN {T : Type*} {g : ContextFreeGrammar T} {u v} :
    g.Derives u v ↔ ∃ n, DerivesN g n u v := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, DerivesN.zero _⟩
    | head hp _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, DerivesN.succ hp hn⟩
  · rintro ⟨_, h⟩
    exact h.to_derives

lemma DerivesN.append_left {T : Type*} {g : ContextFreeGrammar T} {n u v}
    (h : DerivesN g n u v) (p : List (Symbol T g.NT)) : DerivesN g n (p ++ u) (p ++ v) := by
  induction h with
  | zero => exact DerivesN.zero _
  | succ hp _ ih => exact DerivesN.succ (hp.append_left p) ih

lemma DerivesN.append_right {T : Type*} {g : ContextFreeGrammar T} {n u v}
    (h : DerivesN g n u v) (p : List (Symbol T g.NT)) : DerivesN g n (u ++ p) (v ++ p) := by
  induction h with
  | zero => exact DerivesN.zero _
  | succ hp _ ih => exact DerivesN.succ (hp.append_right p) ih

lemma LeftmostRewrites.to_rewrites {T N : Type*} {r : ContextFreeRule T N} {u v}
    (h : LeftmostRewrites r u v) : r.Rewrites u v := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  have h1 : p.map Symbol.terminal ++ Symbol.nonterminal r.input :: s =
      p.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ s := by simp
  rw [h1]
  exact ContextFreeRule.rewrites_of_exists_parts r (p.map Symbol.terminal) s

lemma IsLeftmostDerivation.to_derivesN {T : Type*} {g : ContextFreeGrammar T} {d u v}
    (h : IsLeftmostDerivation g d u v) : DerivesN g d.length u v := by
  induction d generalizing u with
  | nil =>
    cases h
    exact DerivesN.zero _
  | cons r d ih =>
    obtain ⟨hr, m, hlm, hrest⟩ := h
    exact DerivesN.succ ⟨r, hr, LeftmostRewrites.to_rewrites hlm⟩ (ih hrest)

lemma IsLeftmostDerivation.to_derives {T : Type*} {g : ContextFreeGrammar T} {d u v}
    (h : IsLeftmostDerivation g d u v) : g.Derives u v :=
  (IsLeftmostDerivation.to_derivesN h).to_derives

lemma not_rewrites_map_terminal {T N : Type*} {r : ContextFreeRule T N} {w : List T} {v} :
    ¬ r.Rewrites (w.map Symbol.terminal) v := by
  intro h
  have hmem := h.nonterminal_input_mem
  rw [List.mem_map] at hmem
  obtain ⟨a, _, ha⟩ := hmem
  cases ha

lemma derivesN_map_terminal {T : Type*} {g : ContextFreeGrammar T} {n} {w : List T} {v}
    (h : DerivesN g n (w.map Symbol.terminal) v) : n = 0 ∧ v = w.map Symbol.terminal := by
  cases h with
  | zero => exact ⟨rfl, rfl⟩
  | succ hp _ =>
    obtain ⟨r, _, hr⟩ := hp
    exact absurd hr not_rewrites_map_terminal

lemma derivesN_zero_iff {T : Type*} {g : ContextFreeGrammar T} {u v} :
    DerivesN g 0 u v ↔ u = v := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact DerivesN.zero _

lemma produces_append {T : Type*} {g : ContextFreeGrammar T} {u₁ u₂ m}
    (h : g.Produces (u₁ ++ u₂) m) :
    (∃ u₁', g.Produces u₁ u₁' ∧ m = u₁' ++ u₂) ∨
    (∃ u₂', g.Produces u₂ u₂' ∧ m = u₁ ++ u₂') := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨p, q, heq, rfl⟩ := hrw.exists_parts
  have heq' : u₁ ++ u₂ = p ++ (Symbol.nonterminal r.input :: q) := by simpa using heq
  rcases List.append_eq_append_iff.mp heq' with ⟨a, hp, hu₂⟩ | ⟨a, hu₁, hq⟩
  · right
    refine ⟨a ++ r.output ++ q, ⟨r, hr, ?_⟩, by simp [hp, List.append_assoc]⟩
    have h2 : a ++ [Symbol.nonterminal r.input] ++ q = u₂ := by
      simpa using hu₂.symm
    rw [← h2]
    exact ContextFreeRule.rewrites_of_exists_parts r a q
  · cases a with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hu₁ hq
      subst hu₁
      right
      refine ⟨r.output ++ q, ⟨r, hr, ?_⟩, by simp⟩
      have h2 : [] ++ [Symbol.nonterminal r.input] ++ q = u₂ := by
        simpa using hq
      rw [← h2]
      exact ContextFreeRule.rewrites_of_exists_parts r [] q
    | cons x a' =>
      simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      left
      refine ⟨p ++ r.output ++ a', ⟨r, hr, ?_⟩, by simp [List.append_assoc]⟩
      rw [hu₁]
      have h1 : p ++ [Symbol.nonterminal r.input] ++ a' = p ++ Symbol.nonterminal r.input :: a' := by simp
      rw [← h1]
      exact ContextFreeRule.rewrites_of_exists_parts r p a'

lemma derivesN_append {T : Type*} {g : ContextFreeGrammar T} {n u₁ u₂ v} :
    DerivesN g n (u₁ ++ u₂) v ↔
      ∃ n₁ n₂ v₁ v₂, n₁ + n₂ = n ∧ v = v₁ ++ v₂ ∧ DerivesN g n₁ u₁ v₁ ∧ DerivesN g n₂ u₂ v₂ := by
  constructor
  · intro h
    induction n generalizing u₁ u₂ with
    | zero =>
      cases h
      exact ⟨0, 0, u₁, u₂, rfl, rfl, DerivesN.zero _, DerivesN.zero _⟩
    | succ n ih =>
      cases h with
      | succ hp hrest =>
        rcases produces_append hp with ⟨u₁', hp1, rfl⟩ | ⟨u₂', hp2, rfl⟩
        · obtain ⟨n₁, n₂, v₁, v₂, hn, rfl, h1, h2⟩ := ih hrest
          exact ⟨n₁ + 1, n₂, v₁, v₂, by omega, rfl, DerivesN.succ hp1 h1, h2⟩
        · obtain ⟨n₁, n₂, v₁, v₂, hn, rfl, h1, h2⟩ := ih hrest
          exact ⟨n₁, n₂ + 1, v₁, v₂, by omega, rfl, h1, DerivesN.succ hp2 h2⟩
  · rintro ⟨n₁, n₂, v₁, v₂, rfl, rfl, h1, h2⟩
    exact (h1.append_right u₂).trans (h2.append_left v₁)

lemma derivesN_nonterminal_succ {T : Type*} {g : ContextFreeGrammar T} {n} {A : g.NT} {v} :
    DerivesN g (n + 1) [.nonterminal A] v ↔
      ∃ r ∈ g.rules, r.input = A ∧ DerivesN g n r.output v := by
  constructor
  · intro h
    cases h with
    | succ hp hrest =>
      obtain ⟨r, hr, hrw⟩ := hp
      obtain ⟨p, q, heq, rfl⟩ := hrw.exists_parts
      cases p with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at heq
        obtain ⟨hA, rfl⟩ := heq
        have hA' : r.input = A := Symbol.nonterminal.inj hA.symm
        exact ⟨r, hr, hA', by simpa using hrest⟩
      | cons x p' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        have hnil := heq.2
        simp at hnil
  · rintro ⟨r, hr, rfl, hrest⟩
    exact DerivesN.succ ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩ hrest

lemma split_first_nonterminal {T N : Type*} (u : List (Symbol T N)) :
    (∃ w : List T, u = w.map Symbol.terminal) ∨
    ∃ (p : List T) (A : N) (s : List (Symbol T N)),
      u = p.map Symbol.terminal ++ Symbol.nonterminal A :: s := by
  induction u with
  | nil => left; exact ⟨[], rfl⟩
  | cons x u ih =>
    cases x with
    | terminal a =>
      rcases ih with ⟨w, rfl⟩ | ⟨p, A, s, rfl⟩
      · left; exact ⟨a :: w, rfl⟩
      · right; exact ⟨a :: p, A, s, rfl⟩
    | nonterminal A =>
      right; exact ⟨[], A, u, rfl⟩

lemma map_terminal_eq_append {T N : Type*} {w : List T} {v₁ v₂ : List (Symbol T N)}
    (h : w.map Symbol.terminal = v₁ ++ v₂) :
    ∃ w₁ w₂ : List T, w = w₁ ++ w₂ ∧ v₁ = w₁.map Symbol.terminal ∧ v₂ = w₂.map Symbol.terminal := by
  refine ⟨w.take v₁.length, w.drop v₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · have := congrArg (List.take v₁.length) h
    rw [List.take_append_of_le_length le_rfl, List.take_length, ← List.map_take] at this
    exact this.symm
  · have := congrArg (List.drop v₁.length) h
    rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append, ← List.map_drop] at this
    exact this.symm

lemma exists_leftmost_of_derivesN {T : Type*} {g : ContextFreeGrammar T} {n u} {w : List T}
    (h : DerivesN g n u (w.map Symbol.terminal)) :
    ∃ d, d.length = n ∧ IsLeftmostDerivation g d u (w.map Symbol.terminal) := by
  induction n generalizing u w with
  | zero =>
    cases h
    exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    rcases split_first_nonterminal u with ⟨w', rfl⟩ | ⟨p, A, s, rfl⟩
    · have := (derivesN_map_terminal h).1
      omega
    · have h' : DerivesN g (n + 1) (p.map Symbol.terminal ++ ([Symbol.nonterminal A] ++ s))
          (w.map Symbol.terminal) := by simpa using h
      obtain ⟨n_p, n_rest, v_p, v_rest, hn1, hv1, hp, hrest⟩ := derivesN_append.mp h'
      obtain ⟨rfl, rfl⟩ := derivesN_map_terminal hp
      obtain ⟨n_A, n_s, v_A, v_s, hn2, hv2, hA, hs⟩ := derivesN_append.mp hrest
      obtain ⟨w₁, w₂, _, _, hv_rest⟩ := map_terminal_eq_append hv1
      obtain ⟨w_A, w_s, _, rfl, rfl⟩ := map_terminal_eq_append (hv_rest.symm.trans hv2)
      have hnA_ne : n_A ≠ 0 := by
        intro h0
        subst h0
        have heqA : [Symbol.nonterminal A] = w_A.map Symbol.terminal := derivesN_zero_iff.mp hA
        cases w_A <;> simp at heqA
      obtain ⟨n_A', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnA_ne
      obtain ⟨r, hr, rfl, hro⟩ := derivesN_nonterminal_succ.mp hA
      have hm : DerivesN g (n_A' + n_s) (p.map Symbol.terminal ++ r.output ++ s)
          (w.map Symbol.terminal) := by
        rw [hv1, hv2, List.append_assoc]
        exact ((hro.append_right s).trans (hs.append_left (w_A.map Symbol.terminal))).append_left
          (p.map Symbol.terminal)
      have hn_eq : n_A' + n_s = n := by omega
      rw [hn_eq] at hm
      obtain ⟨d', hd'_len, hd'⟩ := ih hm
      refine ⟨r :: d', by simp [hd'_len], hr, p.map Symbol.terminal ++ r.output ++ s, ?_, hd'⟩
      exact ⟨p, s, rfl, rfl⟩

lemma LeftmostRewrites.unique_rhs {T N : Type*} {r : ContextFreeRule T N} {u v₁ v₂}
    (h1 : LeftmostRewrites r u v₁) (h2 : LeftmostRewrites r u v₂) : v₁ = v₂ := by
  obtain ⟨p₁, s₁, hu1, rfl⟩ := h1
  obtain ⟨p₂, s₂, hu2, rfl⟩ := h2
  have heq : p₁.map Symbol.terminal ++ Symbol.nonterminal r.input :: s₁ =
      p₂.map Symbol.terminal ++ Symbol.nonterminal r.input :: s₂ := hu1.symm.trans hu2
  have hlen : p₁.length = p₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[p₁.length]?) heq
      rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self] at hget
      rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map] at hget
      have hlt' : p₁.length < p₂.length := hlt
      simp [List.getElem?_eq_getElem hlt'] at hget
    · have hget := congrArg (fun l => l[p₂.length]?) heq
      rw [List.getElem?_append_left (by simp [hgt]), List.getElem?_map] at hget
      rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self] at hget
      have hgt' : p₂.length < p₁.length := hgt
      simp [List.getElem?_eq_getElem hgt'] at hget
  obtain ⟨hp_map, hs_cons⟩ := List.append_inj heq (by simp [hlen])
  have hs_eq : s₁ = s₂ := (List.cons.inj hs_cons).2
  rw [hp_map, hs_eq]

lemma LeftmostRewrites.append_terminal_left {T N : Type*} {r : ContextFreeRule T N} {u v}
    (h : LeftmostRewrites r u v) (p : List T) :
    LeftmostRewrites r (p.map Symbol.terminal ++ u) (p.map Symbol.terminal ++ v) := by
  obtain ⟨p', s, rfl, rfl⟩ := h
  exact ⟨p ++ p', s, by simp [List.map_append, List.append_assoc],
    by simp [List.map_append, List.append_assoc]⟩

lemma LeftmostRewrites.append_right {T N : Type*} {r : ContextFreeRule T N} {u v}
    (h : LeftmostRewrites r u v) (s' : List (Symbol T N)) :
    LeftmostRewrites r (u ++ s') (v ++ s') := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  exact ⟨p, s ++ s', by simp [List.append_assoc], by simp [List.append_assoc]⟩

lemma IsLeftmostDerivation.append_terminal_left {T : Type*} {g : ContextFreeGrammar T} {d u v}
    (h : IsLeftmostDerivation g d u v) (p : List T) :
    IsLeftmostDerivation g d (p.map Symbol.terminal ++ u) (p.map Symbol.terminal ++ v) := by
  induction d generalizing u with
  | nil => cases h; rfl
  | cons r d ih =>
    obtain ⟨hr, m, hlm, hrest⟩ := h
    exact ⟨hr, p.map Symbol.terminal ++ m, LeftmostRewrites.append_terminal_left hlm p, ih hrest⟩

lemma IsLeftmostDerivation.append_right {T : Type*} {g : ContextFreeGrammar T} {d u v}
    (h : IsLeftmostDerivation g d u v) (s : List (Symbol T g.NT)) :
    IsLeftmostDerivation g d (u ++ s) (v ++ s) := by
  induction d generalizing u with
  | nil => cases h; rfl
  | cons r d ih =>
    obtain ⟨hr, m, hlm, hrest⟩ := h
    exact ⟨hr, m ++ s, LeftmostRewrites.append_right hlm s, ih hrest⟩

lemma IsLeftmostDerivation.trans {T : Type*} {g : ContextFreeGrammar T} {d₁ d₂ u m v}
    (h1 : IsLeftmostDerivation g d₁ u m) (h2 : IsLeftmostDerivation g d₂ m v) :
    IsLeftmostDerivation g (d₁ ++ d₂) u v := by
  induction d₁ generalizing u with
  | nil => cases h1; exact h2
  | cons r d₁ ih =>
    obtain ⟨hr, m', hlm, hrest⟩ := h1
    exact ⟨hr, m', hlm, ih hrest⟩

lemma IsLeftmostDerivation.append_words {T : Type*} {g : ContextFreeGrammar T}
    {d₁ d₂ u₁ u₂} {w₁ w₂ : List T}
    (h1 : IsLeftmostDerivation g d₁ u₁ (w₁.map Symbol.terminal))
    (h2 : IsLeftmostDerivation g d₂ u₂ (w₂.map Symbol.terminal)) :
    IsLeftmostDerivation g (d₁ ++ d₂) (u₁ ++ u₂) ((w₁ ++ w₂).map Symbol.terminal) := by
  rw [List.map_append]
  exact IsLeftmostDerivation.trans (IsLeftmostDerivation.append_right h1 u₂)
    (IsLeftmostDerivation.append_terminal_left h2 w₁)

lemma IsLeftmostDerivation.prefix_unique {T : Type*} {g : ContextFreeGrammar T}
    {d₁ d₂ d₁' d₂' u₁ u₂} {w₁ w₂ w₁' w₂' : List T}
    (h1 : IsLeftmostDerivation g d₁ u₁ (w₁.map Symbol.terminal))
    (h2 : IsLeftmostDerivation g d₂ u₂ (w₂.map Symbol.terminal))
    (h1' : IsLeftmostDerivation g d₁' u₁ (w₁'.map Symbol.terminal))
    (h2' : IsLeftmostDerivation g d₂' u₂ (w₂'.map Symbol.terminal))
    (heq : d₁ ++ d₂ = d₁' ++ d₂') :
    d₁ = d₁' ∧ w₁ = w₁' ∧ d₂ = d₂' ∧ w₂ = w₂' := by
  induction d₁ generalizing u₁ d₁' with
  | nil =>
    cases h1
    cases d₁' with
    | nil =>
      have hw1 : w₁ = w₁' := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) h1'
      subst hw1
      simp only [List.nil_append] at heq
      subst heq
      have hw2 : w₂ = w₂' := by
        have hdet : ∀ {d u v₁ v₂}, IsLeftmostDerivation g d u v₁ → IsLeftmostDerivation g d u v₂ → v₁ = v₂ := by
          intro d
          induction d with
          | nil => intro u v₁ v₂ ha hb; exact ha.symm.trans hb
          | cons r d ih =>
            intro u v₁ v₂ ⟨_, m₁, hm₁, hr₁⟩ ⟨_, m₂, hm₂, hr₂⟩
            rw [LeftmostRewrites.unique_rhs hm₁ hm₂] at hr₁
            exact ih hr₁ hr₂
        exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) (hdet h2 h2')
      exact ⟨rfl, rfl, rfl, hw2⟩
    | cons r' d₁'' =>
      obtain ⟨_, m', hlm', _⟩ := h1'
      exact absurd (LeftmostRewrites.to_rewrites hlm') not_rewrites_map_terminal
  | cons r d₁ ih =>
    cases d₁' with
    | nil =>
      cases h1'
      obtain ⟨_, m, hlm, _⟩ := h1
      exact absurd (LeftmostRewrites.to_rewrites hlm) not_rewrites_map_terminal
    | cons r' d₁'' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, heq'⟩ := heq
      obtain ⟨_, m, hlm, hrest⟩ := h1
      obtain ⟨_, m', hlm', hrest'⟩ := h1'
      rw [LeftmostRewrites.unique_rhs hlm hlm'] at hrest
      obtain ⟨hd1, hw1, hd2, hw2⟩ := ih hrest hrest' heq'
      exact ⟨congrArg (r :: ·) hd1, hw1, hd2, hw2⟩

def IsActiveForm (g : ContextFreeGrammar ℕ) (α : List (Symbol ℕ g.NT)) : Prop :=
  (∃ w : List ℕ, g.Derives α (w.map Symbol.terminal)) ∧
  ∃ (p : List ℕ) (s : List (Symbol ℕ g.NT)) (d₀ : List (ContextFreeRule ℕ g.NT))
    (w_s : List ℕ) (d_s : List (ContextFreeRule ℕ g.NT)),
    IsLeftmostDerivation g d₀ [.nonterminal g.initial] (p.map Symbol.terminal ++ α ++ s) ∧
    IsLeftmostDerivation g d_s s (w_s.map Symbol.terminal)

lemma IsActiveForm.unambiguous {g : ContextFreeGrammar ℕ} (hg : IsUnambiguous g)
    {α : List (Symbol ℕ g.NT)} (hact : IsActiveForm g α)
    {w : List ℕ} {d₁ d₂ : List (ContextFreeRule ℕ g.NT)}
    (h1 : IsLeftmostDerivation g d₁ α (w.map Symbol.terminal))
    (h2 : IsLeftmostDerivation g d₂ α (w.map Symbol.terminal)) : d₁ = d₂ := by
  obtain ⟨_, p, s, d₀, w_s, d_s, hd₀, hd_s⟩ := hact
  have hm1 : IsLeftmostDerivation g (d₀ ++ (d₁ ++ d_s)) [.nonterminal g.initial]
      ((p ++ (w ++ w_s)).map Symbol.terminal) := by
    rw [List.map_append]
    exact IsLeftmostDerivation.trans hd₀ (by
      rw [List.append_assoc]
      exact IsLeftmostDerivation.append_terminal_left (IsLeftmostDerivation.append_words h1 hd_s) p)
  have hm2 : IsLeftmostDerivation g (d₀ ++ (d₂ ++ d_s)) [.nonterminal g.initial]
      ((p ++ (w ++ w_s)).map Symbol.terminal) := by
    rw [List.map_append]
    exact IsLeftmostDerivation.trans hd₀ (by
      rw [List.append_assoc]
      exact IsLeftmostDerivation.append_terminal_left (IsLeftmostDerivation.append_words h2 hd_s) p)
  have heq := hg _ _ _ hm1 hm2
  rw [List.append_cancel_left_eq, List.append_cancel_right_eq] at heq
  exact heq

lemma IsActiveForm.split_left {g : ContextFreeGrammar ℕ} {α₁ α₂ : List (Symbol ℕ g.NT)}
    (hact : IsActiveForm g (α₁ ++ α₂)) : IsActiveForm g α₁ := by
  obtain ⟨⟨w, hw⟩, p, s, d₀, w_s, d_s, hd₀, hd_s⟩ := hact
  obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp hw
  obtain ⟨n₁, n₂, v₁, v₂, _, hv, h1, h2⟩ := derivesN_append.mp hn
  obtain ⟨w₁, w₂, _, rfl, rfl⟩ := map_terminal_eq_append hv
  obtain ⟨d₂, _, hd₂⟩ := exists_leftmost_of_derivesN h2
  refine ⟨⟨w₁, h1.to_derives⟩, p, α₂ ++ s, d₀, w₂ ++ w_s, d₂ ++ d_s, ?_,
    IsLeftmostDerivation.append_words hd₂ hd_s⟩
  simpa [List.append_assoc] using hd₀

lemma IsActiveForm.split_right {g : ContextFreeGrammar ℕ} {α₁ α₂ : List (Symbol ℕ g.NT)}
    (hact : IsActiveForm g (α₁ ++ α₂)) : IsActiveForm g α₂ := by
  obtain ⟨⟨w, hw⟩, p, s, d₀, w_s, d_s, hd₀, hd_s⟩ := hact
  obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp hw
  obtain ⟨n₁, n₂, v₁, v₂, _, hv, h1, h2⟩ := derivesN_append.mp hn
  obtain ⟨w₁, w₂, _, rfl, rfl⟩ := map_terminal_eq_append hv
  obtain ⟨d₁, _, hd₁⟩ := exists_leftmost_of_derivesN h1
  refine ⟨⟨w₂, h2.to_derives⟩, p ++ w₁, s, d₀ ++ d₁, w_s, d_s, ?_, hd_s⟩
  have hstep : IsLeftmostDerivation g d₁ (p.map Symbol.terminal ++ (α₁ ++ α₂) ++ s)
      ((p ++ w₁).map Symbol.terminal ++ α₂ ++ s) := by
    have h1' := IsLeftmostDerivation.append_terminal_left
      (IsLeftmostDerivation.append_right hd₁ (α₂ ++ s)) p
    simpa [List.map_append, List.append_assoc] using h1'
  exact IsLeftmostDerivation.trans hd₀ hstep

lemma IsActiveForm.cons_head {g : ContextFreeGrammar ℕ} {x : Symbol ℕ g.NT}
    {xs : List (Symbol ℕ g.NT)} (hact : IsActiveForm g (x :: xs)) : IsActiveForm g [x] :=
  (show IsActiveForm g ([x] ++ xs) from hact).split_left

lemma IsActiveForm.cons_tail {g : ContextFreeGrammar ℕ} {x : Symbol ℕ g.NT}
    {xs : List (Symbol ℕ g.NT)} (hact : IsActiveForm g (x :: xs)) : IsActiveForm g xs :=
  (show IsActiveForm g ([x] ++ xs) from hact).split_right

lemma IsActiveForm.rule_output {g : ContextFreeGrammar ℕ} {A : g.NT}
    (hact : IsActiveForm g [.nonterminal A])
    {r : ContextFreeRule ℕ g.NT} (hr : r ∈ g.rules) (hin : r.input = A)
    (hprod : ∃ w : List ℕ, g.Derives r.output (w.map Symbol.terminal)) :
    IsActiveForm g r.output := by
  obtain ⟨_, p, s, d₀, w_s, d_s, hd₀, hd_s⟩ := hact
  refine ⟨hprod, p, s, d₀ ++ [r], w_s, d_s, ?_, hd_s⟩
  have hstep : IsLeftmostDerivation g [r] (p.map Symbol.terminal ++ [.nonterminal A] ++ s)
      (p.map Symbol.terminal ++ r.output ++ s) := by
    refine ⟨hr, p.map Symbol.terminal ++ r.output ++ s, ?_, rfl⟩
    exact ⟨p, s, by simp [hin], rfl⟩
  exact IsLeftmostDerivation.trans hd₀ hstep

lemma IsActiveForm.no_cycle {g : ContextFreeGrammar ℕ} (hg : IsUnambiguous g)
    {α : List (Symbol ℕ g.NT)} (hact : IsActiveForm g α)
    {n : ℕ} (hn : 1 ≤ n) (hcyc : DerivesN g n α α) : False := by
  obtain ⟨w, hw⟩ := hact.1
  obtain ⟨k, hk⟩ := derives_iff_exists_derivesN.mp hw
  obtain ⟨d₁, hd₁_len, hd₁⟩ := exists_leftmost_of_derivesN hk
  obtain ⟨d₂, hd₂_len, hd₂⟩ := exists_leftmost_of_derivesN (hcyc.trans hk)
  have heq := hact.unambiguous hg hd₁ hd₂
  have hlen := congrArg List.length heq
  omega

lemma IsActiveForm.unique_append_split {g : ContextFreeGrammar ℕ} (hg : IsUnambiguous g)
    {α₁ α₂ : List (Symbol ℕ g.NT)} (hact : IsActiveForm g (α₁ ++ α₂))
    {w₁ w₂ w₁' w₂' : List ℕ}
    (h1 : g.Derives α₁ (w₁.map Symbol.terminal))
    (h2 : g.Derives α₂ (w₂.map Symbol.terminal))
    (h1' : g.Derives α₁ (w₁'.map Symbol.terminal))
    (h2' : g.Derives α₂ (w₂'.map Symbol.terminal))
    (heq : w₁ ++ w₂ = w₁' ++ w₂') : w₁ = w₁' ∧ w₂ = w₂' := by
  obtain ⟨_, hn1⟩ := derives_iff_exists_derivesN.mp h1
  obtain ⟨_, hn2⟩ := derives_iff_exists_derivesN.mp h2
  obtain ⟨_, hn1'⟩ := derives_iff_exists_derivesN.mp h1'
  obtain ⟨_, hn2'⟩ := derives_iff_exists_derivesN.mp h2'
  obtain ⟨d₁, _, hd1⟩ := exists_leftmost_of_derivesN hn1
  obtain ⟨d₂, _, hd2⟩ := exists_leftmost_of_derivesN hn2
  obtain ⟨d₁', _, hd1'⟩ := exists_leftmost_of_derivesN hn1'
  obtain ⟨d₂', _, hd2'⟩ := exists_leftmost_of_derivesN hn2'
  have hlm1 := IsLeftmostDerivation.append_words hd1 hd2
  have hlm2 := IsLeftmostDerivation.append_words hd1' hd2'
  rw [← heq] at hlm2
  have hdeq := hact.unambiguous hg hlm1 hlm2
  obtain ⟨_, hw1, _, hw2⟩ := IsLeftmostDerivation.prefix_unique hd1 hd2 hd1' hd2' hdeq
  exact ⟨hw1, hw2⟩

lemma IsActiveForm.unique_first_rule {g : ContextFreeGrammar ℕ} (hg : IsUnambiguous g)
    {A : g.NT} (hact : IsActiveForm g [.nonterminal A])
    {r₁ r₂ : ContextFreeRule ℕ g.NT} (hr₁ : r₁ ∈ g.rules) (hr₂ : r₂ ∈ g.rules)
    (hi₁ : r₁.input = A) (hi₂ : r₂.input = A) {w : List ℕ}
    (h1 : g.Derives r₁.output (w.map Symbol.terminal))
    (h2 : g.Derives r₂.output (w.map Symbol.terminal)) : r₁ = r₂ := by
  obtain ⟨_, hn1⟩ := derives_iff_exists_derivesN.mp h1
  obtain ⟨_, hn2⟩ := derives_iff_exists_derivesN.mp h2
  obtain ⟨d₁, _, hd1⟩ := exists_leftmost_of_derivesN hn1
  obtain ⟨d₂, _, hd2⟩ := exists_leftmost_of_derivesN hn2
  have hlm1 : IsLeftmostDerivation g (r₁ :: d₁) [.nonterminal A] (w.map Symbol.terminal) :=
    ⟨hr₁, r₁.output, ⟨[], [], by simp [hi₁], by simp⟩, hd1⟩
  have hlm2 : IsLeftmostDerivation g (r₂ :: d₂) [.nonterminal A] (w.map Symbol.terminal) :=
    ⟨hr₂, r₂.output, ⟨[], [], by simp [hi₂], by simp⟩, hd2⟩
  exact (List.cons.inj (hact.unambiguous hg hlm1 hlm2)).1

end Block2

section Block3A

inductive TagSym (r : ℕ) where
  | gap (a : ℕ) (j : Fin (r + 1))
  | mark (j : Fin r)
deriving DecidableEq

def eraseTag {r : ℕ} (c : Fin r → ℕ) : TagSym r → ℕ
  | .gap a _ => a
  | .mark j => c j

def eraseWord {r : ℕ} (c : Fin r → ℕ) (u : List (TagSym r)) : List ℕ :=
  u.map (eraseTag c)

def PhaseRun {r : ℕ} : Fin (r + 1) → Fin (r + 1) → List (TagSym r) → Prop
  | p, p', [] => p = p'
  | p, p', .gap _ j :: rest => j = p ∧ PhaseRun p p' rest
  | p, p', .mark j :: rest =>
      j.1 = p.1 ∧ ∃ (h : p.1 + 1 < r + 1), PhaseRun ⟨p.1 + 1, h⟩ p' rest

def gapCount {r : ℕ} : List (TagSym r) → ℕ
  | [] => 0
  | .gap _ _ :: rest => 1 + gapCount rest
  | .mark _ :: rest => gapCount rest

def markCount {r : ℕ} : List (TagSym r) → ℕ
  | [] => 0
  | .gap _ _ :: rest => markCount rest
  | .mark _ :: rest => 1 + markCount rest

def tagWeight {r : ℕ} (v : Fin (r + 1) → ℚ) : List (TagSym r) → ℚ
  | [] => 1
  | .gap _ j :: rest => v j * tagWeight v rest
  | .mark _ :: rest => tagWeight v rest

def gapVec {r : ℕ} (u : List (TagSym r)) (j : Fin (r + 1)) : ℕ :=
  u.countP fun s => match s with
    | .gap _ j' => decide (j' = j)
    | .mark _ => false

lemma gapCount_append {r : ℕ} (u v : List (TagSym r)) :
    gapCount (u ++ v) = gapCount u + gapCount v := by
  induction u with
  | nil => simp [gapCount]
  | cons s u ih =>
    cases s with
    | gap a j => simp [gapCount, ih, Nat.add_assoc]
    | mark j => simp [gapCount, ih]

lemma tagWeight_append {r : ℕ} (w : Fin (r + 1) → ℚ) (u v : List (TagSym r)) :
    tagWeight w (u ++ v) = tagWeight w u * tagWeight w v := by
  induction u with
  | nil => simp [tagWeight]
  | cons s u ih =>
    cases s with
    | gap a j => simp [tagWeight, ih, mul_assoc]
    | mark j => simp [tagWeight, ih]

lemma gapCount_add_markCount {r : ℕ} (u : List (TagSym r)) :
    gapCount u + markCount u = u.length := by
  induction u with
  | nil => simp [gapCount, markCount]
  | cons s u ih =>
    cases s <;> simp [gapCount, markCount] <;> omega

lemma PhaseRun.mark_count {r : ℕ} {p p' : Fin (r + 1)} {u : List (TagSym r)}
    (h : PhaseRun p p' u) : p.1 + markCount u = p'.1 := by
  induction u generalizing p with
  | nil =>
    cases h
    simp [markCount]
  | cons s u ih =>
    cases s with
    | gap a j =>
      obtain ⟨_, hrest⟩ := h
      simpa [markCount] using ih hrest
    | mark j =>
      obtain ⟨_, hlt, hrest⟩ := h
      have := ih hrest
      simp only [markCount] at this ⊢
      omega

lemma PhaseRun.le {r : ℕ} {p p' : Fin (r + 1)} {u : List (TagSym r)}
    (h : PhaseRun p p' u) : p.1 ≤ p'.1 := by
  have := h.mark_count; omega

lemma PhaseRun.unique_end {r : ℕ} {p p₁ p₂ : Fin (r + 1)} {u : List (TagSym r)}
    (h1 : PhaseRun p p₁ u) (h2 : PhaseRun p p₂ u) : p₁ = p₂ := by
  apply Fin.ext
  have := h1.mark_count
  have := h2.mark_count
  omega

lemma PhaseRun.length_eq {r : ℕ} {p p' : Fin (r + 1)} {u : List (TagSym r)}
    (h : PhaseRun p p' u) : u.length = gapCount u + (p'.1 - p.1) := by
  have := gapCount_add_markCount u
  have := h.mark_count
  omega

lemma PhaseRun.append_iff {r : ℕ} {p p' : Fin (r + 1)} {u v : List (TagSym r)} :
    PhaseRun p p' (u ++ v) ↔ ∃ p₁ : Fin (r + 1), PhaseRun p p₁ u ∧ PhaseRun p₁ p' v := by
  induction u generalizing p with
  | nil =>
    constructor
    · intro h; exact ⟨p, rfl, h⟩
    · rintro ⟨p₁, rfl, h⟩; exact h
  | cons s u ih =>
    cases s with
    | gap a j =>
      simp only [List.cons_append, PhaseRun, ih]
      constructor
      · rintro ⟨rfl, p₁, h1, h2⟩; exact ⟨p₁, ⟨rfl, h1⟩, h2⟩
      · rintro ⟨p₁, ⟨rfl, h1⟩, h2⟩; exact ⟨rfl, p₁, h1, h2⟩
    | mark j =>
      simp only [List.cons_append, PhaseRun]
      constructor
      · rintro ⟨hj, hlt, hrest⟩
        obtain ⟨p₁, h1, h2⟩ := ih.mp hrest
        exact ⟨p₁, ⟨hj, hlt, h1⟩, h2⟩
      · rintro ⟨p₁, ⟨hj, hlt, h1⟩, h2⟩
        exact ⟨hj, hlt, ih.mpr ⟨p₁, h1, h2⟩⟩

lemma gapVec_eq_zero_of_lt {r : ℕ} {p p' : Fin (r + 1)} {u : List (TagSym r)}
    (h : PhaseRun p p' u) {l : Fin (r + 1)} (hl : l.1 < p.1) : gapVec u l = 0 := by
  induction u generalizing p with
  | nil => simp [gapVec]
  | cons s u ih =>
    cases s with
    | gap a j =>
      obtain ⟨rfl, hrest⟩ := h
      have hne : j ≠ l := fun he => by subst he; omega
      have hrec : gapVec u l = 0 := ih hrest hl
      simp only [gapVec, List.countP_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hrec
    | mark j =>
      obtain ⟨_, hlt, hrest⟩ := h
      have hl' : l.1 < (⟨p.1 + 1, hlt⟩ : Fin (r + 1)).1 := by simp; omega
      simpa [gapVec] using ih hrest hl'

lemma sum_gapVec {r : ℕ} (u : List (TagSym r)) :
    ∑ j : Fin (r + 1), gapVec u j = gapCount u := by
  induction u with
  | nil => simp [gapVec, gapCount]
  | cons s u ih =>
    cases s with
    | gap a j₀ =>
      simp only [gapVec, List.countP_cons, gapCount]
      have hstep : ∑ j : Fin (r + 1), (u.countP (fun s => match s with
            | .gap _ j' => decide (j' = j) | .mark _ => false) +
            if decide (j₀ = j) then 1 else 0) =
          (∑ j : Fin (r + 1), gapVec u j) + 1 := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hstep, ih]
      omega
    | mark j₀ =>
      simpa [gapVec, gapCount] using ih

lemma tagWeight_eq_prod {r : ℕ} (v : Fin (r + 1) → ℚ) (u : List (TagSym r)) :
    tagWeight v u = ∏ j : Fin (r + 1), v j ^ gapVec u j := by
  induction u with
  | nil => simp [tagWeight, gapVec]
  | cons s u ih =>
    cases s with
    | gap a j₀ =>
      simp only [tagWeight, ih]
      have hprod : ∏ j : Fin (r + 1), v j ^ gapVec (.gap a j₀ :: u) j =
          v j₀ * ∏ j : Fin (r + 1), v j ^ gapVec u j := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        have hj0 : gapVec (.gap a j₀ :: u) j₀ = gapVec u j₀ + 1 := by
          simp [gapVec]
        rw [hj0, pow_succ', mul_assoc]
        congr 2
        apply Finset.prod_congr rfl
        intro j hj
        have hne : j₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [gapVec, hne]
      rw [hprod]
    | mark j₀ =>
      simpa [tagWeight, gapVec] using ih

def gapPrefixSum {r : ℕ} (d : Fin (r + 1) → ℕ) (j : Fin r) : ℕ :=
  (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 ≤ j.1), d l) + j.1

def GoodWord {r : ℕ} (c : Fin r → ℕ) (d : Fin (r + 1) → ℕ) (w : List ℕ) : Prop :=
  w.length = (∑ j : Fin (r + 1), d j) + r ∧
  ∀ j : Fin r, w[gapPrefixSum d j]? = some (c j)

lemma PhaseRun.getElem?_mark {r : ℕ} {p p' : Fin (r + 1)} {u : List (TagSym r)}
    (h : PhaseRun p p' u) (j : Fin r) (hpj : p.1 ≤ j.1) (hjp' : j.1 < p'.1) :
    u[(∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => p.1 ≤ l.1 ∧ l.1 ≤ j.1),
        gapVec u l) + (j.1 - p.1)]? = some (.mark j) := by
  induction u generalizing p with
  | nil =>
    cases h
    omega
  | cons s u ih =>
    cases s with
    | gap a p₀ =>
      obtain ⟨rfl, hrest⟩ := h
      have hsum : ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => p₀.1 ≤ l.1 ∧ l.1 ≤ j.1),
            gapVec (.gap a p₀ :: u) l =
          (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => p₀.1 ≤ l.1 ∧ l.1 ≤ j.1),
            gapVec u l) + 1 := by
        have hmem : p₀ ∈ Finset.univ.filter (fun l : Fin (r + 1) => p₀.1 ≤ l.1 ∧ l.1 ≤ j.1) := by
          simp [hpj]
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
        have h0 : gapVec (.gap a p₀ :: u) p₀ = gapVec u p₀ + 1 := by simp [gapVec]
        have hrest_sum : ∑ l ∈ (Finset.univ.filter (fun l : Fin (r + 1) => p₀.1 ≤ l.1 ∧ l.1 ≤ j.1)).erase p₀,
            gapVec (.gap a p₀ :: u) l =
            ∑ l ∈ (Finset.univ.filter (fun l : Fin (r + 1) => p₀.1 ≤ l.1 ∧ l.1 ≤ j.1)).erase p₀,
            gapVec u l := by
          apply Finset.sum_congr rfl
          intro l hl
          have hne : p₀ ≠ l := (Finset.mem_erase.mp hl).1.symm
          simp [gapVec, hne]
        rw [h0, hrest_sum]
        omega
      rw [hsum]
      have hidx : (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => p₀.1 ≤ l.1 ∧ l.1 ≤ j.1),
            gapVec u l) + 1 + (j.1 - p₀.1) =
          ((∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => p₀.1 ≤ l.1 ∧ l.1 ≤ j.1),
            gapVec u l) + (j.1 - p₀.1)) + 1 := by omega
      rw [hidx, List.getElem?_cons_succ]
      exact ih hrest hpj
    | mark j₀ =>
      obtain ⟨hj₀, hlt, hrest⟩ := h
      by_cases hjeq : j.1 = p.1
      · have hjj : j = j₀ := Fin.ext (by omega)
        subst hjj
        have hsum0 : ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => p.1 ≤ l.1 ∧ l.1 ≤ j.1),
            gapVec (.mark j :: u) l = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          have hl' := (Finset.mem_filter.mp hl).2
          have hgv : gapVec (.mark j :: u) l = gapVec u l := by simp [gapVec]
          rw [hgv]
          have hlt' : l.1 < (⟨p.1 + 1, hlt⟩ : Fin (r + 1)).1 := by simp; omega
          exact gapVec_eq_zero_of_lt hrest hlt'
        rw [hsum0, hjeq, Nat.sub_self]
        simp
      · have hp1j : (⟨p.1 + 1, hlt⟩ : Fin (r + 1)).1 ≤ j.1 := by simp; omega
        have hsum : ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => p.1 ≤ l.1 ∧ l.1 ≤ j.1),
              gapVec (.mark j₀ :: u) l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => p.1 + 1 ≤ l.1 ∧ l.1 ≤ j.1),
              gapVec u l := by
          have hgv : ∀ l, gapVec (.mark j₀ :: u) l = gapVec u l := fun l => by simp [gapVec]
          simp_rw [hgv]
          have hmem : p ∈ Finset.univ.filter (fun l : Fin (r + 1) => p.1 ≤ l.1 ∧ l.1 ≤ j.1) := by
            simp [hpj]
          rw [← Finset.add_sum_erase _ _ hmem, gapVec_eq_zero_of_lt hrest (by simp), zero_add]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext l
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.ext_iff]
          omega
        rw [hsum]
        have hidx : (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => p.1 + 1 ≤ l.1 ∧ l.1 ≤ j.1),
              gapVec u l) + (j.1 - p.1) =
            ((∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => p.1 + 1 ≤ l.1 ∧ l.1 ≤ j.1),
              gapVec u l) + (j.1 - (p.1 + 1))) + 1 := by omega
        rw [hidx, List.getElem?_cons_succ]
        exact ih hrest hp1j

lemma PhaseRun.goodWord {r : ℕ} {c : Fin r → ℕ} {u : List (TagSym r)}
    (h : PhaseRun ⟨0, Nat.zero_lt_succ r⟩ ⟨r, Nat.lt_succ_self r⟩ u) :
    GoodWord c (gapVec u) (eraseWord c u) := by
  constructor
  · simp [eraseWord, h.length_eq, sum_gapVec]
  · intro j
    simp only [eraseWord, List.getElem?_map, gapPrefixSum]
    have hfilt : Finset.univ.filter (fun l : Fin (r + 1) => l.1 ≤ j.1) =
        Finset.univ.filter (fun l : Fin (r + 1) => 0 ≤ l.1 ∧ l.1 ≤ j.1) := by
      ext l; simp
    rw [hfilt]
    have hm := h.getElem?_mark j (Nat.zero_le _) j.2
    simp only [Nat.sub_zero] at hm
    rw [hm]
    rfl

lemma PhaseRun.inj_of_gapVec_eraseWord {r : ℕ} {c : Fin r → ℕ} {p p' : Fin (r + 1)}
    {u₁ u₂ : List (TagSym r)}
    (h1 : PhaseRun p p' u₁) (h2 : PhaseRun p p' u₂)
    (hgv : gapVec u₁ = gapVec u₂) (her : eraseWord c u₁ = eraseWord c u₂) : u₁ = u₂ := by
  induction u₁ generalizing p u₂ with
  | nil =>
    cases h1
    cases u₂ with
    | nil => rfl
    | cons s u₂ => simp [eraseWord] at her
  | cons s₁ u₁ ih =>
    cases u₂ with
    | nil => simp [eraseWord] at her
    | cons s₂ u₂ =>
      simp only [eraseWord, List.map_cons, List.cons.injEq] at her
      obtain ⟨hs_eq, her_rest⟩ := her
      cases s₁ with
      | gap a₁ j₁ =>
        obtain ⟨rfl, hr1⟩ := h1
        have hpos : 0 < gapVec (.gap a₁ j₁ :: u₁) j₁ := by simp [gapVec]
        rw [hgv] at hpos
        cases s₂ with
        | gap a₂ j₂ =>
          obtain ⟨rfl, hr2⟩ := h2
          simp only [eraseTag] at hs_eq
          subst hs_eq
          have hgv' : gapVec u₁ = gapVec u₂ := by
            funext l
            have hcon := congrFun hgv l
            dsimp only [gapVec] at hcon ⊢
            simp only [List.countP_cons] at hcon
            by_cases h : j₂ = l <;> simp [h] at hcon <;> omega
          exact congrArg (.gap a₁ j₂ :: ·) (ih hr1 hr2 hgv' her_rest)
        | mark j₂ =>
          obtain ⟨_, _, hr2⟩ := h2
          have h0 : gapVec (.mark j₂ :: u₂) j₁ = 0 := by
            simpa [gapVec] using gapVec_eq_zero_of_lt hr2 (by simp)
          omega
      | mark j₁ =>
        obtain ⟨hj₁, hlt, hr1⟩ := h1
        have h0 : gapVec (.mark j₁ :: u₁) p = 0 := by
          simpa [gapVec] using gapVec_eq_zero_of_lt hr1 (by simp)
        rw [hgv] at h0
        cases s₂ with
        | gap a₂ j₂ =>
          obtain ⟨rfl, _⟩ := h2
          simp [gapVec] at h0
        | mark j₂ =>
          obtain ⟨hj₂, _, hr2⟩ := h2
          have hjeq : j₁ = j₂ := Fin.ext (by omega)
          subst hjeq
          have hgv' : gapVec u₁ = gapVec u₂ := by
            funext l
            have hcon := congrFun hgv l
            simpa [gapVec] using hcon
          exact congrArg (.mark j₁ :: ·) (ih hr1 hr2 hgv' her_rest)

-- Surjectivity: construct tagged word from GoodWord
def buildTag {r : ℕ} (d : Fin (r + 1) → ℕ) :
    ∀ (k : ℕ), k ≤ r → List ℕ → List (TagSym r)
  | 0, _, w => w.map (fun a => .gap a ⟨r, Nat.lt_succ_self r⟩)
  | k + 1, hk, w =>
    let p : Fin (r + 1) := ⟨r - (k + 1), by omega⟩
    let j : Fin r := ⟨r - (k + 1), by omega⟩
    (w.take (d p)).map (fun a => .gap a p) ++
      [.mark j] ++ buildTag d k (by omega) (w.drop (d p + 1))

lemma buildTag_spec {r : ℕ} (c : Fin r → ℕ) (d : Fin (r + 1) → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r) (w : List ℕ),
      w.length = (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - k ≤ l.1), d l) + k →
      (∀ j : Fin r, r - k ≤ j.1 →
        w[(∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - k ≤ l.1 ∧ l.1 ≤ j.1), d l) +
          (j.1 - (r - k))]? = some (c j)) →
      let u := buildTag d k hk w
      PhaseRun ⟨r - k, by omega⟩ ⟨r, Nat.lt_succ_self r⟩ u ∧
      eraseWord c u = w ∧
      (∀ l : Fin (r + 1), gapVec u l = if r - k ≤ l.1 then d l else 0) := by
  intro k
  induction k with
  | zero =>
    intro hk w hlen _
    simp only [Nat.sub_zero, buildTag]
    simp only [Nat.sub_zero] at hlen
    have hfilt : Finset.univ.filter (fun l : Fin (r + 1) => r ≤ l.1) = {⟨r, Nat.lt_succ_self r⟩} := by
      ext l; simp [Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_singleton, add_zero] at hlen
    refine ⟨?_, ?_, ?_⟩
    · have hpr : ∀ l : List ℕ, PhaseRun ⟨r, Nat.lt_succ_self r⟩ ⟨r, Nat.lt_succ_self r⟩
          (l.map fun a => TagSym.gap a ⟨r, Nat.lt_succ_self r⟩) := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => exact ⟨rfl, ih⟩
      exact hpr w
    · simp only [eraseWord, List.map_map]
      rw [show (eraseTag c ∘ fun a => TagSym.gap a ⟨r, Nat.lt_succ_self r⟩) = id by funext a; rfl, List.map_id]
    · intro l
      have hl_lt : l.1 < r + 1 := l.2
      have hcount : ∀ ws : List ℕ,
          gapVec (ws.map fun a => TagSym.gap a ⟨r, Nat.lt_succ_self r⟩) l =
          if r ≤ l.1 then ws.length else 0 := by
        intro ws
        induction ws with
        | nil => simp [gapVec]
        | cons a ws ih =>
          simp only [List.map_cons, gapVec, List.countP_cons, List.length_cons] at ih ⊢
          by_cases hl : r ≤ l.1
          · have heq : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = l := Fin.ext (by dsimp only; omega)
            simp only [hl, ↓reduceIte, heq, decide_true] at ih ⊢; omega
          · have hne : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ≠ l := fun he => hl (by rw [← he])
            simp only [hl, ↓reduceIte, decide_eq_false hne, Bool.false_eq_true, add_zero] at ih ⊢
            exact ih
      rw [hcount w]
      by_cases hl : r ≤ l.1
      · have heq : l = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
        simp [hl, heq, hlen]
      · simp [hl]
  | succ k ih =>
    intro hk w hlen hmarks
    let p : Fin (r + 1) := ⟨r - (k + 1), by omega⟩
    let j₀ : Fin r := ⟨r - (k + 1), by omega⟩
    have hp_val : p.1 = r - (k + 1) := rfl
    have hp_sum : ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - (k + 1) ≤ l.1), d l =
        d p + ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - k ≤ l.1), d l := by
      have hmem : p ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - (k + 1) ≤ l.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact le_rfl
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext l
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff, p]
      omega
    have hdp_lt : d p < w.length := by rw [hp_sum] at hlen; omega
    have hlen' : (w.drop (d p + 1)).length =
        (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - k ≤ l.1), d l) + k := by
      rw [List.length_drop, hlen, hp_sum]; omega
    have hmarks' : ∀ j : Fin r, r - k ≤ j.1 →
        (w.drop (d p + 1))[(∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - k ≤ l.1 ∧ l.1 ≤ j.1), d l) +
          (j.1 - (r - k))]? = some (c j) := by
      intro j hj
      rw [List.getElem?_drop]
      have hsplit : ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - (k + 1) ≤ l.1 ∧ l.1 ≤ j.1), d l =
          d p + ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - k ≤ l.1 ∧ l.1 ≤ j.1), d l := by
        have hmem : p ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - (k + 1) ≤ l.1 ∧ l.1 ≤ j.1) := by
          simp [p]; omega
        rw [← Finset.add_sum_erase _ _ hmem]
        congr 1
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext l
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Fin.ext_iff, p]
        omega
      have hidx : d p + 1 + ((∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - k ≤ l.1 ∧ l.1 ≤ j.1), d l) +
            (j.1 - (r - k))) =
          (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => r - (k + 1) ≤ l.1 ∧ l.1 ≤ j.1), d l) +
            (j.1 - (r - (k + 1))) := by
        rw [hsplit]; omega
      rw [hidx]
      exact hmarks j (by omega)
    obtain ⟨hpr_rest, her_rest, hgv_rest⟩ := ih (by omega) (w.drop (d p + 1)) hlen' hmarks'
    have hmark0 : w[d p]? = some (c j₀) := by
      have hm := hmarks j₀ (by simp [j₀])
      have hfilt0 : Finset.univ.filter (fun l : Fin (r + 1) => r - (k + 1) ≤ l.1 ∧ l.1 ≤ j₀.1) = {p} := by
        ext l; simp [Fin.ext_iff, p, j₀]; omega
      rw [hfilt0, Finset.sum_singleton] at hm
      simpa [j₀] using hm
    dsimp only [buildTag]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.append_assoc, PhaseRun.append_iff]
      refine ⟨p, ?_, ?_⟩
      · generalize (w.take (d p)) = pref
        induction pref with
        | nil => rfl
        | cons a pref ihp => exact ⟨rfl, ihp⟩
      · refine ⟨rfl, by omega, ?_⟩
        have hfin : (⟨p.1 + 1, by omega⟩ : Fin (r + 1)) = ⟨r - k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin]
        exact hpr_rest
    · simp only [eraseWord, List.map_append, List.map_map, List.map_cons, List.map_nil, eraseTag]
      rw [show (eraseTag c ∘ fun a => TagSym.gap a p) = id by funext a; rfl, List.map_id]
      change w.take (d p) ++ [c j₀] ++ eraseWord c (buildTag d k _ (w.drop (d p + 1))) = w
      rw [her_rest]
      have hget : w[d p] = c j₀ := by
        rw [List.getElem?_eq_getElem hdp_lt] at hmark0
        exact Option.some.inj hmark0
      rw [List.append_assoc, ← hget]
      have hdrop : w[d p] :: w.drop (d p + 1) = w.drop (d p) := (List.cons_getElem_drop_succ (h := hdp_lt))
      simpa using congrArg (w.take (d p) ++ ·) hdrop |>.trans (List.take_append_drop (d p) w)
    · intro l
      have hcount_app : ∀ (u₁ u₂ : List (TagSym r)), gapVec (u₁ ++ u₂) l = gapVec u₁ l + gapVec u₂ l := by
        intro u₁ u₂; simp [gapVec, List.countP_append]
      rw [hcount_app, hcount_app, hgv_rest l]
      have hmark_gv : gapVec [.mark j₀] l = 0 := by simp [gapVec]
      rw [hmark_gv, add_zero]
      have hpref_gv : gapVec ((w.take (d p)).map (fun a => TagSym.gap a p)) l =
          if l = p then d p else 0 := by
        have hlen_t : (w.take (d p)).length = d p := List.length_take_of_le (by omega)
        have haux : ∀ pref : List ℕ, gapVec (pref.map fun a => TagSym.gap a p) l =
            if l = p then pref.length else 0 := by
          intro pref
          induction pref with
          | nil => simp [gapVec]
          | cons a pref ihp =>
            by_cases hlp : l = p
            · subst hlp; simp [gapVec, ihp]
            · have hne : p ≠ l := Ne.symm hlp
              simp [gapVec, hlp, hne, ihp]
        simpa [hlen_t] using haux (w.take (d p))
      rw [hpref_gv]
      by_cases hlp : l = p
      · subst hlp
        have h1 : ¬ r - k ≤ p.1 := by simp [p]; omega
        have h2 : r - (k + 1) ≤ p.1 := by simp [p]
        simp [h1, h2]
      · have hne : l.1 ≠ r - (k + 1) := by intro h; exact hlp (Fin.ext h)
        by_cases hge : r - k ≤ l.1
        · have hge' : r - (k + 1) ≤ l.1 := by omega
          simp [hlp, hge, hge']
        · have hge' : ¬ r - (k + 1) ≤ l.1 := by omega
          simp [hlp, hge, hge']

lemma exists_tag_of_goodWord {r : ℕ} {c : Fin r → ℕ} {d : Fin (r + 1) → ℕ} {w : List ℕ}
    (hw : GoodWord c d w) :
    ∃ u : List (TagSym r),
      PhaseRun ⟨0, Nat.zero_lt_succ r⟩ ⟨r, Nat.lt_succ_self r⟩ u ∧
      eraseWord c u = w ∧ gapVec u = d := by
  have hspec := buildTag_spec c d r le_rfl w
    (by
      have h1 : Finset.univ.filter (fun l : Fin (r + 1) => r - r ≤ l.1) = Finset.univ := by
        ext l; simp
      rw [h1]; exact hw.1)
    (by
      intro j _
      have h1 : Finset.univ.filter (fun l : Fin (r + 1) => r - r ≤ l.1 ∧ l.1 ≤ j.1) =
          Finset.univ.filter (fun l : Fin (r + 1) => l.1 ≤ j.1) := by
        ext l; simp
      rw [h1, Nat.sub_self, Nat.sub_zero]
      exact hw.2 j)
  refine ⟨buildTag d r le_rfl w, ?_, hspec.2.1, ?_⟩
  · simpa using hspec.1
  · funext l
    simpa using hspec.2.2 l

end Block3A

section Block3B

/-! Block-diagonal merging of two polynomial systems -/

lemma pderiv_rename_of_not_mem {σ τ R : Type*} [CommSemiring R]
    (f : σ → τ) (y : τ) (hy : y ∉ Set.range f) (q : MvPolynomial σ R) :
    MvPolynomial.pderiv y (MvPolynomial.rename f q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p j ih =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ih, zero_mul, zero_add]
    have hne : f j ≠ y := fun h => hy ⟨j, h⟩
    rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, mul_zero]

lemma pderiv_rename_of_injective {σ τ R : Type*} [CommSemiring R]
    (f : σ → τ) (hf : Function.Injective f) (j : σ) (q : MvPolynomial σ R) :
    MvPolynomial.pderiv (f j) (MvPolynomial.rename f q) =
      MvPolynomial.rename f (MvPolynomial.pderiv j q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p i ih =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      map_add, map_mul, map_mul, MvPolynomial.rename_X, ih]
    congr 1
    rw [MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : f i ≠ f j := fun h => hij (hf h)
      simp [hij, hne, Ne.symm hij, Ne.symm hne]

lemma coeff_rename_natDegree_le {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (q : MvPolynomial σ Rt) (d : ℕ) (hq : ∀ m, (q.coeff m).natDegree ≤ d) :
    ∀ m, ((MvPolynomial.rename f q).coeff m).natDegree ≤ d := by
  intro m
  by_cases hmem : m ∈ Set.range (Finsupp.mapDomain f)
  · obtain ⟨m₀, rfl⟩ := hmem
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact hq m₀
  · have h0 : (MvPolynomial.rename f q).coeff m = 0 := by
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro u hu
      exact absurd ⟨u, hu⟩ hmem
    rw [h0, Polynomial.natDegree_zero]
    exact Nat.zero_le _

lemma block_diag_order_bound {N₁ N₂ : ℕ}
    (Φ₁ : Fin N₁ → MvPolynomial (Fin N₁) Rt)
    (hdegY₁ : ∀ i, (Φ₁ i).totalDegree ≤ 2)
    (hdegT₁ : ∀ i m, ((Φ₁ i).coeff m).natDegree ≤ 1)
    (f₁ : Fin N₁ → At)
    (hsol₁ : ∀ i, f₁ i = MvPolynomial.eval₂ rtToAt f₁ (Φ₁ i))
    (hacyc₁ : ∀ i, ¬ Relation.TransGen (fun a b =>
      PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f₁ (MvPolynomial.pderiv b (Φ₁ a))) ≠ 0) i i)
    (w₁ : Fin N₁ → ℚ)
    (Φ₂ : Fin N₂ → MvPolynomial (Fin N₂) Rt)
    (hdegY₂ : ∀ i, (Φ₂ i).totalDegree ≤ 2)
    (hdegT₂ : ∀ i m, ((Φ₂ i).coeff m).natDegree ≤ 1)
    (f₂ : Fin N₂ → At)
    (hsol₂ : ∀ i, f₂ i = MvPolynomial.eval₂ rtToAt f₂ (Φ₂ i))
    (hacyc₂ : ∀ i, ¬ Relation.TransGen (fun a b =>
      PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f₂ (MvPolynomial.pderiv b (Φ₂ a))) ≠ 0) i i)
    (w₂ : Fin N₂ → ℚ)
    (hdiff : (∑ i : Fin N₁, PowerSeries.C (w₁ i) * f₁ i) -
      (∑ j : Fin N₂, PowerSeries.C (w₂ j) * f₂ j) ≠ 0) :
    ∃ n ≤ (2 * (N₁ + N₂) + 1) * 3 ^ (N₁ + N₂),
      PowerSeries.coeff n ((∑ i : Fin N₁, PowerSeries.C (w₁ i) * f₁ i) -
        (∑ j : Fin N₂, PowerSeries.C (w₂ j) * f₂ j)) ≠ 0 := by
  let e : Fin N₁ ⊕ Fin N₂ ≃ Fin (N₁ + N₂) := finSumFinEquiv
  let inlF : Fin N₁ → Fin (N₁ + N₂) := fun i => e (Sum.inl i)
  let inrF : Fin N₂ → Fin (N₁ + N₂) := fun j => e (Sum.inr j)
  have hinl : Function.Injective inlF := e.injective.comp Sum.inl_injective
  have hinr : Function.Injective inrF := e.injective.comp Sum.inr_injective
  let Φ : Fin (N₁ + N₂) → MvPolynomial (Fin (N₁ + N₂)) Rt := fun x =>
    match e.symm x with
    | Sum.inl i => MvPolynomial.rename inlF (Φ₁ i)
    | Sum.inr j => MvPolynomial.rename inrF (Φ₂ j)
  let P : Fin (N₁ + N₂) → MvPolynomial (Fin (N₁ + N₂)) Rt := fun x =>
    MvPolynomial.X x - Φ x
  let f : Fin (N₁ + N₂) → At := fun x =>
    match e.symm x with
    | Sum.inl i => f₁ i
    | Sum.inr j => f₂ j
  let w : Fin (N₁ + N₂) → ℚ := fun x =>
    match e.symm x with
    | Sum.inl i => w₁ i
    | Sum.inr j => - w₂ j
  have hf_inl : f ∘ inlF = f₁ := by funext i; simp [f, inlF]
  have hf_inr : f ∘ inrF = f₂ := by funext j; simp [f, inrF]
  have hδ_eq : (∑ x : Fin (N₁ + N₂), PowerSeries.C (w x) * f x) =
      (∑ i : Fin N₁, PowerSeries.C (w₁ i) * f₁ i) -
      (∑ j : Fin N₂, PowerSeries.C (w₂ j) * f₂ j) := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [w, f, Equiv.symm_apply_apply, map_neg, neg_mul, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  have hdegY : ∀ x, (P x).totalDegree ≤ 2 := by
    intro x
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; omega
    · dsimp only [Φ]
      cases e.symm x with
      | inl i => exact le_trans (MvPolynomial.totalDegree_rename_le _ _) (hdegY₁ i)
      | inr j => exact le_trans (MvPolynomial.totalDegree_rename_le _ _) (hdegY₂ j)
  have hdegT : ∀ x m, ((P x).coeff m).natDegree ≤ 1 := by
    intro x m
    rw [show P x = MvPolynomial.X x - Φ x from rfl, MvPolynomial.coeff_sub]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.coeff_X']
      split_ifs <;> simp
    · dsimp only [Φ]
      cases e.symm x with
      | inl i => exact coeff_rename_natDegree_le inlF hinl (Φ₁ i) 1 (hdegT₁ i) m
      | inr j => exact coeff_rename_natDegree_le inrF hinr (Φ₂ j) 1 (hdegT₂ j) m
  have hsol : ∀ x, MvPolynomial.eval₂ rtToAt f (P x) = 0 := by
    intro x
    simp only [P, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]
    dsimp only [Φ, f]
    cases hx : e.symm x with
    | inl i =>
      rw [MvPolynomial.eval₂_rename, hf_inl, ← hsol₁ i, sub_self]
    | inr j =>
      rw [MvPolynomial.eval₂_rename, hf_inr, ← hsol₂ j, sub_self]
  let J : Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℚ :=
    Matrix.of fun a b =>
      PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv b (Φ a)))
  have hJ_eq : Matrix.of (fun a b => PowerSeries.constantCoeff
      (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv b (P a)))) = 1 - J := by
    ext a b
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, J, P,
      map_sub, MvPolynomial.pderiv_X, MvPolynomial.eval₂_sub]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  have hJ_step : ∀ a b, J a b ≠ 0 →
      (∃ i₁ i₂, e.symm a = Sum.inl i₁ ∧ e.symm b = Sum.inl i₂ ∧
        PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f₁ (MvPolynomial.pderiv i₂ (Φ₁ i₁))) ≠ 0) ∨
      (∃ j₁ j₂, e.symm a = Sum.inr j₁ ∧ e.symm b = Sum.inr j₂ ∧
        PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f₂ (MvPolynomial.pderiv j₂ (Φ₂ j₁))) ≠ 0) := by
    intro a b hab
    simp only [J, Matrix.of_apply, Φ] at hab
    cases ha : e.symm a with
    | inl i₁ =>
      rw [ha] at hab
      cases hb : e.symm b with
      | inl i₂ =>
        have hb' : b = inlF i₂ := by simpa [inlF] using congrArg e hb
        rw [hb', pderiv_rename_of_injective inlF hinl, MvPolynomial.eval₂_rename, hf_inl] at hab
        exact Or.inl ⟨i₁, i₂, rfl, rfl, hab⟩
      | inr j₂ =>
        have hnot : b ∉ Set.range inlF := by
          rintro ⟨i, hi⟩
          have : e.symm b = Sum.inl i := by rw [← hi]; simp [inlF]
          rw [hb] at this
          cases this
        rw [pderiv_rename_of_not_mem inlF b hnot, MvPolynomial.eval₂_zero, map_zero] at hab
        exact absurd rfl hab
    | inr j₁ =>
      rw [ha] at hab
      cases hb : e.symm b with
      | inl i₂ =>
        have hnot : b ∉ Set.range inrF := by
          rintro ⟨j, hj⟩
          have : e.symm b = Sum.inr j := by rw [← hj]; simp [inrF]
          rw [hb] at this
          cases this
        rw [pderiv_rename_of_not_mem inrF b hnot, MvPolynomial.eval₂_zero, map_zero] at hab
        exact absurd rfl hab
      | inr j₂ =>
        have hb' : b = inrF j₂ := by simpa [inrF] using congrArg e hb
        rw [hb', pderiv_rename_of_injective inrF hinr, MvPolynomial.eval₂_rename, hf_inr] at hab
        exact Or.inr ⟨j₁, j₂, rfl, rfl, hab⟩
  have hJ_acyc : ∀ a : Fin (N₁ + N₂), ¬ Relation.TransGen (fun x y => J x y ≠ 0) a a := by
    have hpath : ∀ a b, Relation.TransGen (fun x y => J x y ≠ 0) a b →
        (∃ i₁ i₂, e.symm a = Sum.inl i₁ ∧ e.symm b = Sum.inl i₂ ∧
          Relation.TransGen (fun u v => PowerSeries.constantCoeff
            (MvPolynomial.eval₂ rtToAt f₁ (MvPolynomial.pderiv v (Φ₁ u))) ≠ 0) i₁ i₂) ∨
        (∃ j₁ j₂, e.symm a = Sum.inr j₁ ∧ e.symm b = Sum.inr j₂ ∧
          Relation.TransGen (fun u v => PowerSeries.constantCoeff
            (MvPolynomial.eval₂ rtToAt f₂ (MvPolynomial.pderiv v (Φ₂ u))) ≠ 0) j₁ j₂) := by
      intro a b htr
      induction htr using Relation.TransGen.head_induction_on with
      | single h =>
        rcases hJ_step _ _ h with ⟨i₁, i₂, ha, hb, he⟩ | ⟨j₁, j₂, ha, hb, he⟩
        · exact Or.inl ⟨i₁, i₂, ha, hb, Relation.TransGen.single he⟩
        · exact Or.inr ⟨j₁, j₂, ha, hb, Relation.TransGen.single he⟩
      | head h _ ih =>
        rcases hJ_step _ _ h with ⟨i₁, i₂, ha, hm, he⟩ | ⟨j₁, j₂, ha, hm, he⟩
        · rcases ih with ⟨i₂', i₃, hm', hb, hr⟩ | ⟨j₂', j₃, hm', hb, hr⟩
          · rw [hm] at hm'; cases hm'
            exact Or.inl ⟨i₁, i₃, ha, hb, Relation.TransGen.head he hr⟩
          · rw [hm] at hm'; cases hm'
        · rcases ih with ⟨i₂', i₃, hm', hb, hr⟩ | ⟨j₂', j₃, hm', hb, hr⟩
          · rw [hm] at hm'; cases hm'
          · rw [hm] at hm'; cases hm'
            exact Or.inr ⟨j₁, j₃, ha, hb, Relation.TransGen.head he hr⟩
    intro a hcyc
    rcases hpath a a hcyc with ⟨i₁, i₂, h1, h2, hr⟩ | ⟨j₁, j₂, h1, h2, hr⟩
    · rw [h1] at h2; cases h2; exact hacyc₁ i₁ hr
    · rw [h1] at h2; cases h2; exact hacyc₂ j₁ hr
  have hjac : (Matrix.of fun a b => PowerSeries.constantCoeff
      (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv b (P a)))).det ≠ 0 := by
    rw [hJ_eq, det_one_sub_eq_one_of_acyclic J hJ_acyc]
    exact one_ne_zero
  have hres := poly_system_order_bound P hdegY hdegT f hsol hjac w (by rwa [hδ_eq])
  rwa [hδ_eq] at hres

/-! Single-grammar binarized polynomial system -/

def gramBound (G : EncCFG) : ℕ :=
  2 * G.2.length + (G.2.flatMap Prod.snd).length

noncomputable def activeRules (G : EncCFG) : Finset (ContextFreeRule ℕ ℕ) :=
  (toGrammar G).rules.filter fun rl =>
    IsActiveForm (toGrammar G) [.nonterminal rl.input] ∧
    ∃ w : List ℕ, (toGrammar G).Derives rl.output (w.map Symbol.terminal)

noncomputable def activeNTs (G : EncCFG) : Finset ℕ :=
  ((toGrammar G).rules.image ContextFreeRule.input).filter fun A =>
    IsActiveForm (toGrammar G) [.nonterminal A]

lemma mem_activeNTs_of_active {G : EncCFG} {A : ℕ}
    (hact : IsActiveForm (toGrammar G) [.nonterminal A]) : A ∈ activeNTs G := by
  simp only [activeNTs, Finset.mem_filter, Finset.mem_image]
  refine ⟨?_, hact⟩
  obtain ⟨w, hw⟩ := hact.1
  obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp hw
  cases n with
  | zero =>
    have heq := derivesN_zero_iff.mp hn
    cases w <;> simp at heq
  | succ n' =>
    obtain ⟨rl, hrl, hin, _⟩ := derivesN_nonterminal_succ.mp hn
    exact ⟨rl, hrl, hin⟩

lemma activeNTs_card_le (G : EncCFG) : (activeNTs G).card ≤ G.2.length := by
  calc (activeNTs G).card
      ≤ ((toGrammar G).rules.image ContextFreeRule.input).card := Finset.card_filter_le _ _
    _ ≤ (toGrammar G).rules.card := Finset.card_image_le
    _ ≤ (G.2.map toRule).length := List.toFinset_card_le _
    _ = G.2.length := List.length_map _

lemma activeRules_output_sum_le (G : EncCFG) :
    ∑ rl ∈ activeRules G, (rl.output.length + 1) ≤ G.2.length + (G.2.flatMap Prod.snd).length := by
  have hsub : activeRules G ⊆ (G.2.map toRule).toFinset := Finset.filter_subset _ _
  calc ∑ rl ∈ activeRules G, (rl.output.length + 1)
      ≤ ∑ rl ∈ (G.2.map toRule).toFinset, (rl.output.length + 1) :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ((G.2.map toRule).map fun rl => rl.output.length + 1).sum := by
        have hnodup : ∀ l : List (ContextFreeRule ℕ ℕ),
            ∑ rl ∈ l.toFinset, (rl.output.length + 1) ≤ (l.map fun rl => rl.output.length + 1).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
            by_cases ha : a ∈ l.toFinset
            · rw [Finset.insert_eq_of_mem ha]; omega
            · rw [Finset.sum_insert ha]; omega
        exact hnodup _
    _ = G.2.length + (G.2.flatMap Prod.snd).length := by
        induction G.2 with
        | nil => simp
        | cons r l ih =>
          simp only [List.map_cons, List.sum_cons, toRule, List.length_map, List.length_cons,
            List.flatMap_cons, List.length_append] at ih ⊢
          omega

abbrev GramItem (G : EncCFG) :=
  { A : ℕ // A ∈ activeNTs G } ⊕
  Σ rl : { rl // rl ∈ activeRules G }, Fin (rl.1.output.length + 1)

def itemForm {G : EncCFG} : GramItem G → List (Symbol ℕ ℕ)
  | Sum.inl A => [.nonterminal A.1]
  | Sum.inr ⟨rl, j⟩ => rl.1.output.drop j.1

lemma itemForm_active {G : EncCFG} (it : GramItem G) : IsActiveForm (toGrammar G) (itemForm it) := by
  cases it with
  | inl A =>
    exact (Finset.mem_filter.mp A.2).2
  | inr p =>
    rcases p with ⟨⟨rl, hrl⟩, j⟩
    simp only [activeRules, Finset.mem_filter] at hrl
    have hro : IsActiveForm (toGrammar G) rl.output :=
      hrl.2.1.rule_output hrl.1 rfl hrl.2.2
    have hsplit : rl.output = rl.output.take j.1 ++ rl.output.drop j.1 :=
      (List.take_append_drop j.1 rl.output).symm
    rw [hsplit] at hro
    exact hro.split_right

lemma gramItem_card_le (G : EncCFG) : Fintype.card (GramItem G) ≤ gramBound G := by
  simp only [GramItem, Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin]
  have h1 := activeNTs_card_le G
  have h2 := activeRules_output_sum_le G
  have hsum : ∑ rl : { rl // rl ∈ activeRules G }, (rl.1.output.length + 1) =
      ∑ rl ∈ activeRules G, (rl.output.length + 1) := by
    rw [← Finset.sum_attach (activeRules G)]
    rfl
  rw [hsum]
  dsimp only [gramBound]
  omega

-- Alphabet bound for any active form
lemma activeForm_alphabet_support {G : EncCFG} {α : List (Symbol ℕ ℕ)}
    (hact : IsActiveForm (toGrammar G) α) {w : List ℕ}
    (hw : (toGrammar G).Derives α (w.map Symbol.terminal)) (a : ℕ) (ha : a ∈ w) :
    a ∈ (G.2.flatMap Prod.snd).map fun x => (Sum.casesOn x id id : ℕ) := by
  obtain ⟨_, p, s, d₀, w_s, d_s, hd₀, hd_s⟩ := hact
  obtain ⟨_, hn⟩ := derives_iff_exists_derivesN.mp hw
  obtain ⟨d, _, hd⟩ := exists_leftmost_of_derivesN hn
  have hfull : (p ++ (w ++ w_s)) ∈ (toGrammar G).language := by
    rw [ContextFreeGrammar.mem_language_iff]
    have hlm : IsLeftmostDerivation (toGrammar G) (d₀ ++ (d ++ d_s))
        [.nonterminal G.1] ((p ++ (w ++ w_s)).map Symbol.terminal) := by
      rw [List.map_append]
      exact IsLeftmostDerivation.trans hd₀ (by
        rw [List.append_assoc]
        exact IsLeftmostDerivation.append_terminal_left (IsLeftmostDerivation.append_words hd hd_s) p)
    exact IsLeftmostDerivation.to_derives hlm
  exact OMA.R_unambiguous_cfg_equivalence_R1.alphabet_support G (p ++ (w ++ w_s)) hfull a
    (List.mem_append_right _ (List.mem_append_left _ ha))

def tagSet {k r : ℕ} (G : EncCFG) (M : DFA ℕ (Fin k)) (c : Fin r → ℕ)
    (α : List (Symbol ℕ ℕ)) (q q' : Fin k) (p p' : Fin (r + 1)) (m : ℕ) : Set (List (TagSym r)) :=
  { u | PhaseRun p p' u ∧ gapCount u = m ∧
        (toGrammar G).Derives α ((eraseWord c u).map Symbol.terminal) ∧
        M.evalFrom q (eraseWord c u) = q' }

lemma tagSet_finite {k r : ℕ} {G : EncCFG} (M : DFA ℕ (Fin k)) (c : Fin r → ℕ)
    {α : List (Symbol ℕ ℕ)} (hact : IsActiveForm (toGrammar G) α)
    (q q' : Fin k) (p p' : Fin (r + 1)) (m : ℕ) :
    (tagSet G M c α q q' p p' m).Finite := by
  let S_nat : Finset ℕ := ((G.2.flatMap Prod.snd).map fun x => (Sum.casesOn x id id : ℕ)).toFinset
  let tagAlph : Finset (TagSym r) :=
    (S_nat.biUnion fun a => Finset.univ.image fun j : Fin (r + 1) => TagSym.gap a j) ∪
    (Finset.univ.image fun j : Fin r => TagSym.mark j)
  let N_len := m + (p'.1 - p.1)
  have hsub : tagSet G M c α q q' p p' m ⊆
      { u : List (TagSym r) | u.length = N_len ∧ ∀ s ∈ u, s ∈ tagAlph } := by
    intro u ⟨hpr, hgc, hder, _⟩
    refine ⟨by rw [hpr.length_eq, hgc], ?_⟩
    intro s hs
    cases s with
    | gap a j =>
      apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      refine ⟨a, ?_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      rw [List.mem_toFinset]
      have ha : a ∈ eraseWord c u := List.mem_map.mpr ⟨.gap a j, hs, rfl⟩
      exact activeForm_alphabet_support hact hder a ha
    | mark j =>
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hfin : { u : List (TagSym r) | u.length = N_len ∧ ∀ s ∈ u, s ∈ tagAlph }.Finite := by
    have hbij : { u : List (TagSym r) | u.length = N_len ∧ ∀ s ∈ u, s ∈ tagAlph } ⊆
        Set.range (fun f : Fin N_len → tagAlph => List.ofFn fun i => (f i).1) := by
      intro u ⟨hlen, hmem⟩
      refine ⟨fun i => ⟨u[i.1]'(by omega), hmem _ (List.getElem_mem _)⟩, ?_⟩
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp
    exact (Set.finite_range _).subset hbij
  exact hfin.subset hsub

noncomputable def formSeries {k r : ℕ} (G : EncCFG) (M : DFA ℕ (Fin k))
    (c : Fin r → ℕ) (v : Fin (r + 1) → ℚ)
    (α : List (Symbol ℕ ℕ)) (hact : IsActiveForm (toGrammar G) α)
    (q q' : Fin k) (p p' : Fin (r + 1)) : At :=
  PowerSeries.mk fun m =>
    ∑ u ∈ (tagSet_finite M c hact q q' p p' m).toFinset, tagWeight v u

noncomputable def termPoly {k r : ℕ} (M : DFA ℕ (Fin k)) (c : Fin r → ℕ) (v : Fin (r + 1) → ℚ)
    (a : ℕ) (q q₁ : Fin k) (p p₁ : Fin (r + 1)) : Rt :=
  if M.step q a = q₁ ∧ p = p₁ then Polynomial.C (v p) * Polynomial.X
  else if M.step q a = q₁ ∧ p₁.1 = p.1 + 1 ∧ ∃ hp : p.1 < r, c ⟨p.1, hp⟩ = a then 1
  else 0

lemma termPoly_natDegree_le {k r : ℕ} (M : DFA ℕ (Fin k)) (c : Fin r → ℕ) (v : Fin (r + 1) → ℚ)
    (a : ℕ) (q q₁ : Fin k) (p p₁ : Fin (r + 1)) :
    (termPoly M c v a q q₁ p p₁).natDegree ≤ 1 := by
  dsimp only [termPoly]
  split_ifs
  · exact le_trans Polynomial.natDegree_mul_le (by simp)
  · simp
  · simp

lemma formSeries_nil {k r : ℕ} (G : EncCFG) (M : DFA ℕ (Fin k))
    (c : Fin r → ℕ) (v : Fin (r + 1) → ℚ)
    (hact : IsActiveForm (toGrammar G) [])
    (q q' : Fin k) (p p' : Fin (r + 1)) :
    formSeries G M c v [] hact q q' p p' = if q = q' ∧ p = p' then 1 else 0 := by
  apply PowerSeries.ext
  intro m
  simp only [formSeries, PowerSeries.coeff_mk]
  have hmem_iff : ∀ u, u ∈ (tagSet_finite M c hact q q' p p' m).toFinset ↔
      u = [] ∧ q = q' ∧ p = p' ∧ m = 0 := by
    intro u
    rw [Set.Finite.mem_toFinset]
    simp only [tagSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hpr, hgc, hder, heval⟩
      obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp hder
      have h0 : n = 0 ∧ (eraseWord c u).map (Symbol.terminal (N := ℕ)) = [] := by
        simpa using derivesN_map_terminal (w := []) hn
      have hu : u = [] := by
        cases u with
        | nil => rfl
        | cons s rest => simp [eraseWord] at h0
      subst hu
      simp only [PhaseRun, gapCount, eraseWord, List.map_nil, DFA.evalFrom_nil] at hpr hgc heval
      exact ⟨rfl, heval, hpr, hgc.symm⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, ContextFreeGrammar.Derives.refl _, rfl⟩
  by_cases hqp : q = q' ∧ p = p'
  · rw [if_pos hqp]
    cases m with
    | zero =>
      have hfin : (tagSet_finite M c hact q q' p p' 0).toFinset = {[]} := by
        ext u
        simp only [Finset.mem_singleton]
        rw [hmem_iff]
        simp [hqp]
      rw [hfin, Finset.sum_singleton]
      simp [tagWeight]
    | succ m' =>
      have hfin : (tagSet_finite M c hact q q' p p' (m' + 1)).toFinset = ∅ := by
        ext u
        simp only [Finset.notMem_empty, iff_false]
        rw [hmem_iff]
        intro h
        exact Nat.succ_ne_zero m' h.2.2.2
      rw [hfin, Finset.sum_empty]
      simp [PowerSeries.coeff_one]
  · rw [if_neg hqp, map_zero]
    have hfin : (tagSet_finite M c hact q q' p p' m).toFinset = ∅ := by
      ext u
      simp only [Finset.notMem_empty, iff_false]
      rw [hmem_iff]
      intro h
      exact hqp ⟨h.2.1, h.2.2.1⟩
    rw [hfin, Finset.sum_empty]

lemma formSeries_cons_terminal {k r : ℕ} (G : EncCFG) (M : DFA ℕ (Fin k))
    (c : Fin r → ℕ) (v : Fin (r + 1) → ℚ)
    {a : ℕ} {tail : List (Symbol ℕ ℕ)}
    (hact : IsActiveForm (toGrammar G) (Symbol.terminal a :: tail))
    (q q' : Fin k) (p p' : Fin (r + 1)) :
    formSeries G M c v (Symbol.terminal a :: tail) hact q q' p p' =
      ∑ q₁ : Fin k, ∑ p₁ : Fin (r + 1),
        rtToAt (termPoly M c v a q q₁ p p₁) *
        formSeries G M c v tail hact.cons_tail q₁ q' p₁ p' := by
  let htail : IsActiveForm (toGrammar G) tail := hact.cons_tail
  apply PowerSeries.ext
  intro m
  simp only [formSeries, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul]
  -- Simplify RHS: each term has at most one nonzero coefficient of termPoly!
  have hterm_eval : ∀ q₁ p₁,
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        PowerSeries.coeff x.1 (rtToAt (termPoly M c v a q q₁ p p₁)) *
        ∑ u ∈ (tagSet_finite M c htail q₁ q' p₁ p' x.2).toFinset, tagWeight v u =
      (if M.step q a = q₁ ∧ p = p₁ then
        match m with
        | 0 => 0
        | m' + 1 => ∑ u ∈ (tagSet_finite M c htail q₁ q' p₁ p' m').toFinset, v p * tagWeight v u
      else if M.step q a = q₁ ∧ p₁.1 = p.1 + 1 ∧ ∃ hp : p.1 < r, c ⟨p.1, hp⟩ = a then
        ∑ u ∈ (tagSet_finite M c htail q₁ q' p₁ p' m).toFinset, tagWeight v u
      else 0) := by
    intro q₁ p₁
    dsimp only [termPoly]
    split_ifs with h1 h2
    · cases m with
      | zero =>
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_rtToAt, Polynomial.coeff_C_mul_X, if_neg (by omega), zero_mul]
      | succ m' =>
        have hmem : (1, m') ∈ Finset.HasAntidiagonal.antidiagonal (m' + 1) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
        rw [Finset.sum_eq_single (1, m')]
        · rw [coeff_rtToAt, Polynomial.coeff_C_mul_X, if_pos rfl, Finset.mul_sum]
        · intro x hx hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          have hx1 : x.1 ≠ 1 := by
            intro he; apply hne; exact Prod.ext he (by omega)
          rw [coeff_rtToAt, Polynomial.coeff_C_mul_X, if_neg hx1, zero_mul]
        · intro h; exact absurd hmem h
    · have hmem : (0, m) ∈ Finset.HasAntidiagonal.antidiagonal m :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)
      rw [Finset.sum_eq_single (0, m)]
      · simp [coeff_rtToAt]
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx1 : x.1 ≠ 0 := by
          intro he; apply hne; exact Prod.ext he (by omega)
        simp [coeff_rtToAt, Polynomial.coeff_one, hx1]
      · intro h; exact absurd hmem h
    · simp [coeff_rtToAt]
  simp_rw [hterm_eval]
  -- Now partition LHS set into gap-head and mark-head
  let S := (tagSet_finite M c hact q q' p p' m).toFinset
  have hS_split : ∀ u ∈ S,
      (∃ u', u = TagSym.gap a p :: u' ∧ m ≥ 1 ∧
        u' ∈ (tagSet_finite M c htail (M.step q a) q' p p' (m - 1)).toFinset) ∨
      (∃ (hp : p.1 < r) (u' : List (TagSym r)), c ⟨p.1, hp⟩ = a ∧
        u = TagSym.mark ⟨p.1, hp⟩ :: u' ∧
        u' ∈ (tagSet_finite M c htail (M.step q a) q' ⟨p.1 + 1, by omega⟩ p' m).toFinset) := by
    intro u hu
    rw [Set.Finite.mem_toFinset] at hu
    obtain ⟨hpr, hgc, hder, heval⟩ := hu
    obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp hder
    have hn' : DerivesN (toGrammar G) n ([Symbol.terminal a] ++ tail) ((eraseWord c u).map Symbol.terminal) := hn
    obtain ⟨n₁, n₂, v₁, v₂, _, hv, h1, h2⟩ := derivesN_append.mp hn'
    obtain ⟨rfl, rfl⟩ := derivesN_map_terminal (w := [a]) h1
    cases u with
    | nil => simp [eraseWord] at hv
    | cons s u' =>
      simp only [eraseWord, List.map_cons, List.map_nil, List.singleton_append, List.cons.injEq] at hv
      obtain ⟨ha_eq, hv₂⟩ := hv
      have hha : eraseTag c s = a := Symbol.terminal.inj ha_eq
      have hder' : (toGrammar G).Derives tail ((eraseWord c u').map Symbol.terminal) := by
        dsimp only [eraseWord]; rw [hv₂]; exact h2.to_derives
      have heval' : M.evalFrom (M.step q a) (eraseWord c u') = q' := by
        simpa [eraseWord, hha, DFA.evalFrom] using heval
      cases s with
      | gap a' j =>
        obtain ⟨rfl, hpr'⟩ := hpr
        simp only [eraseTag] at hha
        subst hha
        left
        refine ⟨u', rfl, by simp [gapCount] at hgc; omega, ?_⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨hpr', by simp [gapCount] at hgc; omega, hder', heval'⟩
      | mark j =>
        obtain ⟨hj, hlt, hpr'⟩ := hpr
        have hp : p.1 < r := by omega
        have hjeq : j = ⟨p.1, hp⟩ := Fin.ext hj
        subst hjeq
        simp only [eraseTag] at hha
        right
        refine ⟨hp, u', hha, rfl, ?_⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨hpr', by simpa [gapCount] using hgc, hder', heval'⟩
  -- Collapse the double sum over q₁, p₁ on RHS
  have hRHS_simp : ∑ q₁ : Fin k, ∑ p₁ : Fin (r + 1),
      (if M.step q a = q₁ ∧ p = p₁ then
        match m with
        | 0 => 0
        | m' + 1 => ∑ u ∈ (tagSet_finite M c htail q₁ q' p₁ p' m').toFinset, v p * tagWeight v u
      else if M.step q a = q₁ ∧ p₁.1 = p.1 + 1 ∧ ∃ hp : p.1 < r, c ⟨p.1, hp⟩ = a then
        ∑ u ∈ (tagSet_finite M c htail q₁ q' p₁ p' m).toFinset, tagWeight v u
      else 0) =
      (match m with
        | 0 => 0
        | m' + 1 => ∑ u ∈ (tagSet_finite M c htail (M.step q a) q' p p' m').toFinset, v p * tagWeight v u) +
      (if h : ∃ hp : p.1 < r, c ⟨p.1, hp⟩ = a then
        ∑ u ∈ (tagSet_finite M c htail (M.step q a) q' ⟨p.1 + 1, by obtain ⟨hp, _⟩ := h; omega⟩ p' m).toFinset, tagWeight v u
      else 0) := by
    rw [Finset.sum_eq_single (M.step q a)]
    · by_cases hmark : ∃ hp : p.1 < r, c ⟨p.1, hp⟩ = a
      · obtain ⟨hp, hca⟩ := hmark
        let p_next : Fin (r + 1) := ⟨p.1 + 1, by omega⟩
        have hne_p : p ≠ p_next := by intro he; have := congrArg Fin.val he; simp [p_next] at this
        rw [dif_pos ⟨hp, hca⟩]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        rw [if_pos ⟨rfl, rfl⟩]
        congr 1
        rw [Finset.sum_eq_single p_next]
        · rw [if_neg (fun h => hne_p h.2), if_pos ⟨rfl, rfl, hp, hca⟩]
        · intro b hb hbp
          have hne1 : p ≠ b := (Finset.mem_erase.mp hb).1.symm
          have hne2 : b.1 ≠ p.1 + 1 := fun h => hbp (Fin.ext h)
          rw [if_neg (fun h => hne1 h.2), if_neg (fun h => hne2 h.2.1)]
        · intro h
          exact absurd (Finset.mem_erase.mpr ⟨hne_p.symm, Finset.mem_univ _⟩) h
      · rw [dif_neg hmark, add_zero]
        rw [Finset.sum_eq_single p]
        · rw [if_pos ⟨rfl, rfl⟩]
        · intro b _ hbp
          rw [if_neg (fun h => hbp h.2.symm), if_neg (fun h => hmark h.2.2)]
        · intro h; exact absurd (Finset.mem_univ p) h
    · intro q₁ _ hq₁
      apply Finset.sum_eq_zero
      intro p₁ _
      rw [if_neg (fun h => hq₁ h.1.symm), if_neg (fun h => hq₁ h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hRHS_simp]
  -- Match LHS = gap-part + mark-part via Finset.sum_union
  let S_gap : Finset (List (TagSym r)) :=
    match m with
    | 0 => ∅
    | m' + 1 => (tagSet_finite M c htail (M.step q a) q' p p' m').toFinset.image (TagSym.gap a p :: ·)
  let S_mark : Finset (List (TagSym r)) :=
    if h : ∃ hp : p.1 < r, c ⟨p.1, hp⟩ = a then
      (tagSet_finite M c htail (M.step q a) q' ⟨p.1 + 1, by obtain ⟨hp, _⟩ := h; omega⟩ p' m).toFinset.image
        (TagSym.mark ⟨p.1, h.choose⟩ :: ·)
    else ∅
  have hdisj : Disjoint S_gap S_mark := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    cases m with
    | zero => simp [S_gap] at h1
    | succ m' =>
      simp only [S_gap, Finset.mem_image] at h1
      obtain ⟨u₁, _, rfl⟩ := h1
      by_cases hm : ∃ hp : p.1 < r, c ⟨p.1, hp⟩ = a
      · simp only [S_mark, dif_pos hm, Finset.mem_image] at h2
        obtain ⟨u₂, _, heq⟩ := h2
        cases heq
      · simp [S_mark, dif_neg hm] at h2
  have hS_eq : S = S_gap ∪ S_mark := by
    ext u
    rw [Finset.mem_union]
    constructor
    · intro hu
      rcases hS_split u hu with ⟨u', rfl, hm1, hu'⟩ | ⟨hp, u', hca, rfl, hu'⟩
      · left
        cases m with
        | zero => omega
        | succ m' =>
          simp only [S_gap, Finset.mem_image]
          exact ⟨u', by simpa using hu', rfl⟩
      · right
        have hex : ∃ hp : p.1 < r, c ⟨p.1, hp⟩ = a := ⟨hp, hca⟩
        simp only [S_mark, dif_pos hex, Finset.mem_image]
        exact ⟨u', hu', rfl⟩
    · intro h
      rw [Set.Finite.mem_toFinset]
      rcases h with h1 | h2
      · cases m with
        | zero => simp [S_gap] at h1
        | succ m' =>
          simp only [S_gap, Finset.mem_image, Set.Finite.mem_toFinset] at h1
          obtain ⟨u', ⟨hpr', hgc', hder', heval'⟩, rfl⟩ := h1
          refine ⟨⟨rfl, hpr'⟩, by simp [gapCount, hgc']; omega, ?_, ?_⟩
          · simpa [eraseWord, eraseTag] using hder'.append_left [Symbol.terminal a]
          · simpa [eraseWord, eraseTag, DFA.evalFrom] using heval'
      · by_cases hm : ∃ hp : p.1 < r, c ⟨p.1, hp⟩ = a
        · simp only [S_mark, dif_pos hm, Finset.mem_image, Set.Finite.mem_toFinset] at h2
          obtain ⟨u', ⟨hpr', hgc', hder', heval'⟩, rfl⟩ := h2
          have hca : c ⟨p.1, hm.choose⟩ = a := hm.choose_spec
          refine ⟨⟨rfl, by have := hm.choose; omega, hpr'⟩, by simpa [gapCount] using hgc', ?_, ?_⟩
          · simpa [eraseWord, eraseTag, hca] using hder'.append_left [Symbol.terminal a]
          · simpa [eraseWord, eraseTag, hca, DFA.evalFrom] using heval'
        · simp [S_mark, dif_neg hm] at h2
  change ∑ u ∈ S, tagWeight v u = _
  rw [hS_eq, Finset.sum_union hdisj]
  congr 1
  · cases m with
    | zero => simp [S_gap]
    | succ m' =>
      simp only [S_gap]
      rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      rfl
  · by_cases hm : ∃ hp : p.1 < r, c ⟨p.1, hp⟩ = a
    · simp only [S_mark, dif_pos hm]
      rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      rfl
    · simp [S_mark, dif_neg hm]

lemma formSeries_cons_nonterminal {k r : ℕ} {G : EncCFG} (hG : IsUnambiguous (toGrammar G))
    (M : DFA ℕ (Fin k)) (c : Fin r → ℕ) (v : Fin (r + 1) → ℚ)
    {B : ℕ} {tail : List (Symbol ℕ ℕ)}
    (hact : IsActiveForm (toGrammar G) (Symbol.nonterminal B :: tail))
    (q q' : Fin k) (p p' : Fin (r + 1)) :
    formSeries G M c v (Symbol.nonterminal B :: tail) hact q q' p p' =
      ∑ q₁ : Fin k, ∑ p₁ ∈ Finset.univ.filter (fun p₁ : Fin (r + 1) => p.1 ≤ p₁.1 ∧ p₁.1 ≤ p'.1),
        formSeries G M c v [.nonterminal B] hact.cons_head q q₁ p p₁ *
        formSeries G M c v tail hact.cons_tail q₁ q' p₁ p' := by
  let hB : IsActiveForm (toGrammar G) [.nonterminal B] := hact.cons_head
  let htail : IsActiveForm (toGrammar G) tail := hact.cons_tail
  apply PowerSeries.ext
  intro m
  simp only [formSeries, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul]
  let S := (tagSet_finite M c hact q q' p p' m).toFinset
  let Pset := Finset.univ.filter (fun p₁ : Fin (r + 1) => p.1 ≤ p₁.1 ∧ p₁.1 ≤ p'.1)
  -- Express RHS as a single sigma sum over (q₁, p₁, (m₁, m₂), u₁, u₂)
  let Ix := (Finset.univ : Finset (Fin k)).sigma fun q₁ =>
    Pset.sigma fun p₁ =>
    (Finset.HasAntidiagonal.antidiagonal m).sigma fun x =>
    (tagSet_finite M c hB q q₁ p p₁ x.1).toFinset.sigma fun _ =>
    (tagSet_finite M c htail q₁ q' p₁ p' x.2).toFinset
  have hRHS_sigma : ∑ q₁ : Fin k, ∑ p₁ ∈ Pset,
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ u₁ ∈ (tagSet_finite M c hB q q₁ p p₁ x.1).toFinset, tagWeight v u₁) *
        (∑ u₂ ∈ (tagSet_finite M c htail q₁ q' p₁ p' x.2).toFinset, tagWeight v u₂) =
      ∑ idx ∈ Ix, tagWeight v (idx.2.2.2.1 ++ idx.2.2.2.2) := by
    simp only [Ix, Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro q₁ _
    apply Finset.sum_congr rfl; intro p₁ _
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u₂ _
    rw [tagWeight_append]
  rw [hRHS_sigma]
  symm
  refine Finset.sum_bij (fun idx _ => idx.2.2.2.1 ++ idx.2.2.2.2) ?_ ?_ ?_ ?_
  · intro idx hidx
    simp only [Ix, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.HasAntidiagonal.mem_antidiagonal,
      Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq] at hidx
    obtain ⟨_, hm_eq, ⟨hpr1, hgc1, hder1, hev1⟩, ⟨hpr2, hgc2, hder2, hev2⟩⟩ := hidx
    rw [Set.Finite.mem_toFinset]
    refine ⟨PhaseRun.append_iff.mpr ⟨idx.2.1, hpr1, hpr2⟩, ?_, ?_, ?_⟩
    · rw [gapCount_append, hgc1, hgc2, hm_eq]
    · simp only [eraseWord, List.map_append]
      exact (hder1.append_right tail).trans (hder2.append_left _)
    · rw [show eraseWord c (idx.2.2.2.1 ++ idx.2.2.2.2) =
          eraseWord c idx.2.2.2.1 ++ eraseWord c idx.2.2.2.2 by simp [eraseWord],
        DFA.evalFrom_of_append, hev1, hev2]
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Ix, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.HasAntidiagonal.mem_antidiagonal,
      Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq] at hi₁ hi₂
    obtain ⟨_, hm1, ⟨hpr1a, hgc1a, hder1a, hev1a⟩, ⟨hpr1b, hgc1b, hder1b, hev1b⟩⟩ := hi₁
    obtain ⟨_, hm2, ⟨hpr2a, hgc2a, hder2a, hev2a⟩, ⟨hpr2b, hgc2b, hder2b, hev2b⟩⟩ := hi₂
    have her_eq : eraseWord c i₁.2.2.2.1 ++ eraseWord c i₁.2.2.2.2 =
        eraseWord c i₂.2.2.2.1 ++ eraseWord c i₂.2.2.2.2 := by
      simpa [eraseWord, List.map_append] using congrArg (eraseWord c) heq
    have hws := (show IsActiveForm (toGrammar G) ([.nonterminal B] ++ tail) from hact).unique_append_split hG
      hder1a hder1b hder2a hder2b her_eq
    have hlen_eq : i₁.2.2.2.1.length = i₂.2.2.2.1.length := by
      have := congrArg List.length hws.1
      simpa [eraseWord] using this
    obtain ⟨hu1, hu2⟩ := List.append_inj heq hlen_eq
    have hq1 : i₁.1 = i₂.1 := by rw [← hev1a, ← hev2a, hu1]
    have hp1 : i₁.2.1 = i₂.2.1 := hpr1a.unique_end (hu1 ▸ hpr2a)
    have hx : i₁.2.2.1 = i₂.2.2.1 := Prod.ext (by rw [← hgc1a, ← hgc2a, hu1]) (by rw [← hgc1b, ← hgc2b, hu2])
    rcases i₁ with ⟨q1a, p1a, x1a, u1a, v1a⟩
    rcases i₂ with ⟨q1b, p1b, x1b, u1b, v1b⟩
    dsimp only at hq1 hp1 hx hu1 hu2
    subst hq1; subst hp1; subst hx; subst hu1; subst hu2
    rfl
  · intro u hu
    rw [Set.Finite.mem_toFinset] at hu
    obtain ⟨hpr, hgc, hder, heval⟩ := hu
    obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp hder
    have hn' : DerivesN (toGrammar G) n ([.nonterminal B] ++ tail) ((eraseWord c u).map Symbol.terminal) := hn
    obtain ⟨_, _, v₁, v₂, _, hv, h1, h2⟩ := derivesN_append.mp hn'
    obtain ⟨w₁, w₂, hw_eq, rfl, rfl⟩ := map_terminal_eq_append hv
    let u₁ := u.take w₁.length
    let u₂ := u.drop w₁.length
    have hu_app : u₁ ++ u₂ = u := List.take_append_drop w₁.length u
    have her1 : eraseWord c u₁ = w₁ := by
      have := congrArg (List.take w₁.length) hw_eq
      rw [List.take_append_of_le_length le_rfl, List.take_length] at this
      simpa [u₁, eraseWord, List.map_take] using this
    have her2 : eraseWord c u₂ = w₂ := by
      have := congrArg (List.drop w₁.length) hw_eq
      rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append] at this
      simpa [u₂, eraseWord, List.map_drop] using this
    rw [← hu_app] at hpr hgc
    obtain ⟨p₁, hpr1, hpr2⟩ := PhaseRun.append_iff.mp hpr
    let q₁ := M.evalFrom q w₁
    refine ⟨⟨q₁, p₁, (gapCount u₁, gapCount u₂), u₁, u₂⟩, ?_, hu_app⟩
    simp only [Ix, Finset.mem_sigma, Finset.mem_univ, true_and, Pset, Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal, Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq]
    refine ⟨⟨hpr1.le, hpr2.le⟩, by rw [← gapCount_append, hgc],
      ⟨hpr1, by rw [her1]; exact h1.to_derives, by rw [her1]⟩,
      ⟨hpr2, by rw [her2]; exact h2.to_derives, ?_⟩⟩
    rw [her2]
    have hev_full : M.evalFrom q (w₁ ++ w₂) = q' := by rw [← hw_eq]; exact heval
    rwa [DFA.evalFrom_of_append] at hev_full
  · intro _ _; rfl

lemma formSeries_nonterminal {k r : ℕ} {G : EncCFG} (hG : IsUnambiguous (toGrammar G))
    (M : DFA ℕ (Fin k)) (c : Fin r → ℕ) (v : Fin (r + 1) → ℚ)
    {A : ℕ} (hact : IsActiveForm (toGrammar G) [.nonterminal A])
    (q q' : Fin k) (p p' : Fin (r + 1)) :
    formSeries G M c v [.nonterminal A] hact q q' p p' =
      ∑ rl ∈ (activeRules G).attach.filter (fun rl => rl.1.input = A),
        formSeries G M c v rl.1.output
          (by
            have hrl := Finset.mem_filter.mp rl.2
            exact hrl.2.1.rule_output hrl.1 rfl hrl.2.2)
          q q' p p' := by
  apply PowerSeries.ext
  intro m
  simp only [formSeries, PowerSeries.coeff_mk, map_sum]
  let Rset := (activeRules G).attach.filter (fun rl => rl.1.input = A)
  let Ix := Rset.sigma fun rl =>
    (tagSet_finite M c (by
      have hrl := Finset.mem_filter.mp rl.2
      exact hrl.2.1.rule_output hrl.1 rfl hrl.2.2) q q' p p' m).toFinset
  have hRHS_sigma : ∑ rl ∈ Rset,
      ∑ u ∈ (tagSet_finite M c (by
        have hrl := Finset.mem_filter.mp rl.2
        exact hrl.2.1.rule_output hrl.1 rfl hrl.2.2) q q' p p' m).toFinset, tagWeight v u =
      ∑ idx ∈ Ix, tagWeight v idx.2 := by
    simp only [Ix, Finset.sum_sigma]
  change _ = ∑ rl ∈ Rset,
      ∑ u ∈ (tagSet_finite M c (by
        have hrl := Finset.mem_filter.mp rl.2
        exact hrl.2.1.rule_output hrl.1 rfl hrl.2.2) q q' p p' m).toFinset, tagWeight v u
  rw [hRHS_sigma]
  symm
  refine Finset.sum_bij (fun idx _ => idx.2) ?_ ?_ ?_ ?_
  · intro idx hidx
    simp only [Ix, Rset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_attach, true_and,
      Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq] at hidx
    obtain ⟨hin, hpr, hgc, hder, heval⟩ := hidx
    have hrl_mem : idx.1.1 ∈ (toGrammar G).rules := (Finset.mem_filter.mp idx.1.2).1
    rw [Set.Finite.mem_toFinset]
    refine ⟨hpr, hgc, ?_, heval⟩
    have hprod : (toGrammar G).Produces [.nonterminal A] idx.1.1.output :=
      ⟨idx.1.1, hrl_mem, by rw [← hin]; exact ContextFreeRule.Rewrites.input_output⟩
    exact hprod.trans_derives hder
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Ix, Rset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_attach, true_and,
      Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq] at hi₁ hi₂
    have hrl1 : i₁.1.1 ∈ (toGrammar G).rules := (Finset.mem_filter.mp i₁.1.2).1
    have hrl2 : i₂.1.1 ∈ (toGrammar G).rules := (Finset.mem_filter.mp i₂.1.2).1
    have hr_eq : i₁.1.1 = i₂.1.1 :=
      hact.unique_first_rule hG hrl1 hrl2 hi₁.1 hi₂.1 hi₁.2.2.2.1 (heq ▸ hi₂.2.2.2.1)
    have hsub : i₁.1 = i₂.1 := Subtype.ext hr_eq
    rcases i₁ with ⟨r₁, u₁⟩
    rcases i₂ with ⟨r₂, u₂⟩
    dsimp only at hsub heq
    subst hsub; subst heq; rfl
  · intro u hu
    rw [Set.Finite.mem_toFinset] at hu
    obtain ⟨hpr, hgc, hder, heval⟩ := hu
    obtain ⟨n, hn⟩ := derives_iff_exists_derivesN.mp hder
    cases n with
    | zero =>
      have h0 := derivesN_zero_iff.mp hn
      generalize eraseWord c u = w_tmp at h0
      cases w_tmp <;> simp at h0
    | succ n' =>
      obtain ⟨rl, hrl, hin, hro⟩ := derivesN_nonterminal_succ.mp hn
      have hrl_act : rl ∈ activeRules G := by
        simp only [activeRules, Finset.mem_filter]
        exact ⟨hrl, hin ▸ hact, eraseWord c u, hro.to_derives⟩
      refine ⟨⟨⟨rl, hrl_act⟩, u⟩, ?_, rfl⟩
      simp only [Ix, Rset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_attach, true_and,
        Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq]
      exact ⟨hin, hpr, hgc, hro.to_derives, heval⟩
  · intro _ _; rfl

-- Helper: goodCount for a single grammar
noncomputable def goodCount {k r : ℕ} (G : EncCFG) (M : DFA ℕ (Fin k))
    (c : Fin r → ℕ) (d : Fin (r + 1) → ℕ) : ℕ :=
  let n := (∑ j : Fin (r + 1), d j) + r
  let S := (G.2.flatMap Prod.snd).map fun x => (Sum.casesOn x id id : ℕ)
  let L := OMA.R_unambiguous_cfg_equivalence_R1.enumerator.choose
  ((L S n).toFinset.filter fun w =>
    w ∈ (toGrammar G).language ∧ w ∈ M.accepts ∧ GoodWord c d w).card

lemma goodCount_eq_filter_card {k r : ℕ} (G : EncCFG) (M : DFA ℕ (Fin k))
    (c : Fin r → ℕ) (d : Fin (r + 1) → ℕ) (U : Finset (List ℕ))
    (hU : ∀ w, w ∈ U ↔ w.length = (∑ j : Fin (r + 1), d j) + r ∧ w ∈ (toGrammar G).language) :
    goodCount G M c d =
      (U.filter fun w => w ∈ M.accepts ∧ ∀ j : Fin r, w[gapPrefixSum d j]? = some (c j)).card := by
  dsimp only [goodCount]
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter, List.mem_toFinset, hU]
  simp only [GoodWord]
  have hL := OMA.R_unambiguous_cfg_equivalence_R1.enumerator.choose_spec.2
    ((G.2.flatMap Prod.snd).map fun x => (Sum.casesOn x id id : ℕ))
    ((∑ j : Fin (r + 1), d j) + r) w
  rw [hL]
  constructor
  · rintro ⟨_, hlang, hacc, hlen, hmarks⟩
    exact ⟨⟨hlen, hlang⟩, hacc, hmarks⟩
  · rintro ⟨⟨hlen, hlang⟩, hacc, hmarks⟩
    exact ⟨⟨hlen.le, OMA.R_unambiguous_cfg_equivalence_R1.alphabet_support G w hlang⟩,
      hlang, hacc, hlen, hmarks⟩

-- Single-grammar polynomial system theorem
lemma formSeries_congr {k r : ℕ} (G : EncCFG) (M : DFA ℕ (Fin k))
    (c : Fin r → ℕ) (v : Fin (r + 1) → ℚ)
    {α β : List (Symbol ℕ ℕ)} (heq : α = β)
    (hα : IsActiveForm (toGrammar G) α) (hβ : IsActiveForm (toGrammar G) β)
    (q q' : Fin k) (p p' : Fin (r + 1)) :
    formSeries G M c v α hα q q' p p' = formSeries G M c v β hβ q q' p p' := by
  subst heq
  rfl

lemma rhs_nonterminal_mem_activeNTs {G : EncCFG} {rl : { rl // rl ∈ activeRules G }}
    {j : Fin (rl.1.output.length + 1)} (hj : j.1 < rl.1.output.length) {B : ℕ}
    (hsym : rl.1.output[j.1]'hj = Symbol.nonterminal B) : B ∈ activeNTs G := by
  have hdrop : rl.1.output.drop j.1 = Symbol.nonterminal B :: rl.1.output.drop (j.1 + 1) := by
    rw [← hsym]; exact List.drop_eq_getElem_cons hj
  have hact := itemForm_active (G := G) (Sum.inr ⟨rl, j⟩)
  simp only [itemForm, hdrop] at hact
  exact mem_activeNTs_of_active hact.cons_head

set_option maxHeartbeats 1600000 in
lemma grammar_system_aux {k r N : ℕ} (G : EncCFG) (hG : IsUnambiguous (toGrammar G))
    (M : DFA ℕ (Fin k)) (c : Fin r → ℕ) (v : Fin (r + 1) → ℚ)
    (e : (GramItem G × Fin k × Fin k × Fin (r + 1) × Fin (r + 1)) ≃ Fin N) :
    ∃ (Φ : Fin N → MvPolynomial (Fin N) Rt) (f : Fin N → At) (w : Fin N → ℚ),
      (∀ i, (Φ i).totalDegree ≤ 2) ∧
      (∀ i m, ((Φ i).coeff m).natDegree ≤ 1) ∧
      (∀ i, f i = MvPolynomial.eval₂ rtToAt f (Φ i)) ∧
      (∀ i, ¬ Relation.TransGen (fun a b =>
        PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv b (Φ a))) ≠ 0) i i) ∧
      (∀ m : ℕ, PowerSeries.coeff m (∑ i : Fin N, PowerSeries.C (w i) * f i) =
        ∑ d ∈ Finset.univ.filter (fun d : Fin (r + 1) → Fin (m + 1) => ∑ j, (d j).1 = m),
          (goodCount G M c (fun j => (d j).1) : ℚ) * ∏ j : Fin (r + 1), v j ^ (d j).1) := by
  let V := GramItem G × Fin k × Fin k × Fin (r + 1) × Fin (r + 1)
  let f : Fin N → At := fun i =>
    let x := e.symm i
    formSeries G M c v (itemForm x.1) (itemForm_active x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  have hf_e : ∀ x : V, f (e x) =
      formSeries G M c v (itemForm x.1) (itemForm_active x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    intro x
    change formSeries G M c v (itemForm (e.symm (e x)).1) (itemForm_active (e.symm (e x)).1)
      (e.symm (e x)).2.1 (e.symm (e x)).2.2.1 (e.symm (e x)).2.2.2.1 (e.symm (e x)).2.2.2.2 = _
    generalize h : e.symm (e x) = y
    rw [Equiv.symm_apply_apply] at h
    subst h
    rfl
  let Φ_of : V → MvPolynomial (Fin N) Rt := fun ⟨it, q, q', p, p'⟩ =>
    match it with
    | Sum.inl A =>
      ∑ rl ∈ (activeRules G).attach.filter (fun rl => rl.1.input = A.1),
        MvPolynomial.X (e (Sum.inr ⟨rl, ⟨0, Nat.zero_lt_succ _⟩⟩, q, q', p, p'))
    | Sum.inr ⟨rl, j⟩ =>
      if hj : j.1 < rl.1.output.length then
        let j_next : Fin (rl.1.output.length + 1) := ⟨j.1 + 1, by omega⟩
        match hsym : rl.1.output[j.1]'hj with
        | Symbol.terminal a =>
          ∑ q₁ : Fin k, ∑ p₁ : Fin (r + 1),
            MvPolynomial.C (termPoly M c v a q q₁ p p₁) *
            MvPolynomial.X (e (Sum.inr ⟨rl, j_next⟩, q₁, q', p₁, p'))
        | Symbol.nonterminal B =>
          ∑ q₁ : Fin k, ∑ p₁ ∈ Finset.univ.filter (fun p₁ : Fin (r + 1) => p.1 ≤ p₁.1 ∧ p₁.1 ≤ p'.1),
            MvPolynomial.X (e (Sum.inl ⟨B, rhs_nonterminal_mem_activeNTs hj hsym⟩, q, q₁, p, p₁)) *
            MvPolynomial.X (e (Sum.inr ⟨rl, j_next⟩, q₁, q', p₁, p'))
      else
        if q = q' ∧ p = p' then 1 else 0
  let Φ : Fin N → MvPolynomial (Fin N) Rt := fun i => Φ_of (e.symm i)
  -- Helper lemma for totalDegree of sums
  have htd_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → MvPolynomial (Fin N) Rt) (d : ℕ),
      (∀ x ∈ s, (g x).totalDegree ≤ d) → (∑ x ∈ s, g x).totalDegree ≤ d := by
    intro ι s g d hg
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (hg a (Finset.mem_cons_self _ _)) (ih fun x hx => hg x (Finset.mem_cons_of_mem hx)))
  -- Check hdegY
  have hdegY : ∀ i, (Φ i).totalDegree ≤ 2 := by
    intro i
    dsimp only [Φ, Φ_of]
    rcases e.symm i with ⟨it, q, q', p, p'⟩
    cases it with
    | inl A =>
      exact htd_sum _ _ 2 fun _ _ => by rw [MvPolynomial.totalDegree_X]; omega
    | inr rlj =>
      rcases rlj with ⟨rl, j⟩
      dsimp only
      split_ifs with hj
      · split
        · refine htd_sum _ _ 2 fun _ _ => htd_sum _ _ 2 fun _ _ => ?_
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
        · refine htd_sum _ _ 2 fun _ _ => htd_sum _ _ 2 fun _ _ => ?_
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])
      · rw [MvPolynomial.totalDegree_one]; omega
      · rw [MvPolynomial.totalDegree_zero]; omega
  -- Check hdegT
  have hdegT : ∀ i m, ((Φ i).coeff m).natDegree ≤ 1 := by
    intro i m
    dsimp only [Φ, Φ_of]
    rcases e.symm i with ⟨it, q, q', p, p'⟩
    cases it with
    | inl A =>
      rw [MvPolynomial.coeff_sum]
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun _ _ => ?_)
      dsimp only [Function.comp_apply]
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    | inr rlj =>
      rcases rlj with ⟨rl, j⟩
      dsimp only
      split_ifs with hj
      · split
        · rw [MvPolynomial.coeff_sum]
          refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun q₁ _ => ?_)
          dsimp only [Function.comp_apply]
          rw [MvPolynomial.coeff_sum]
          refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun p₁ _ => ?_)
          dsimp only [Function.comp_apply]
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
          split_ifs
          · rw [mul_one]; exact termPoly_natDegree_le M c v _ q q₁ p p₁
          · simp
        · rw [MvPolynomial.coeff_sum]
          refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun q₁ _ => ?_)
          dsimp only [Function.comp_apply]
          rw [MvPolynomial.coeff_sum]
          refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun p₁ _ => ?_)
          dsimp only [Function.comp_apply]
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
            MvPolynomial.coeff_monomial]
          split_ifs <;> simp
      · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
      · simp
  -- Check hsol
  have hsol : ∀ i, f i = MvPolynomial.eval₂ rtToAt f (Φ i) := by
    intro i
    dsimp only [Φ, Φ_of]
    conv_lhs => dsimp only [f]
    rcases e.symm i with ⟨it, q, q', p, p'⟩
    cases it with
    | inl A =>
      simp only [itemForm, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X, hf_e]
      exact formSeries_nonterminal hG M c v (itemForm_active (Sum.inl A)) q q' p p'
    | inr rlj =>
      rcases rlj with ⟨rl, j⟩
      dsimp only [itemForm]
      split_ifs with hj hqp
      · split
        · rename_i a hsym
          have hdrop : rl.1.output.drop j.1 = Symbol.terminal a :: rl.1.output.drop (j.1 + 1) := by
            rw [← hsym]; exact List.drop_eq_getElem_cons hj
          have hact' : IsActiveForm (toGrammar G) (Symbol.terminal a :: rl.1.output.drop (j.1 + 1)) :=
            hdrop ▸ itemForm_active (Sum.inr ⟨rl, j⟩)
          have heq := formSeries_cons_terminal G M c v hact' q q' p p'
          refine (formSeries_congr G M c v hdrop _ hact' q q' p p').trans ?_
          rw [heq]
          simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
            MvPolynomial.eval₂_X, hf_e, itemForm]
        · rename_i B hsym
          have hdrop : rl.1.output.drop j.1 = Symbol.nonterminal B :: rl.1.output.drop (j.1 + 1) := by
            rw [← hsym]; exact List.drop_eq_getElem_cons hj
          have hact' : IsActiveForm (toGrammar G) (Symbol.nonterminal B :: rl.1.output.drop (j.1 + 1)) :=
            hdrop ▸ itemForm_active (Sum.inr ⟨rl, j⟩)
          have heq := formSeries_cons_nonterminal hG M c v hact' q q' p p'
          refine (formSeries_congr G M c v hdrop _ hact' q q' p p').trans ?_
          rw [heq]
          simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
            MvPolynomial.eval₂_X, hf_e, itemForm]
      · have hnil : rl.1.output.drop j.1 = [] := List.drop_eq_nil_iff.mpr (by omega)
        have hact' : IsActiveForm (toGrammar G) [] := hnil ▸ itemForm_active (Sum.inr ⟨rl, j⟩)
        have heq := formSeries_nil G M c v hact' q q' p p'
        refine (formSeries_congr G M c v hnil _ hact' q q' p p').trans ?_
        rw [heq, if_pos hqp, MvPolynomial.eval₂_one]
      · have hnil : rl.1.output.drop j.1 = [] := List.drop_eq_nil_iff.mpr (by omega)
        have hact' : IsActiveForm (toGrammar G) [] := hnil ▸ itemForm_active (Sum.inr ⟨rl, j⟩)
        have heq := formSeries_nil G M c v hact' q q' p p'
        refine (formSeries_congr G M c v hnil _ hact' q q' p p').trans ?_
        rw [heq, if_neg hqp, MvPolynomial.eval₂_zero]
  -- Check Jacobian acyclicity
  let span : V → ℕ := fun x => (r + 1 - x.2.2.2.1.1) + x.2.2.2.2.1
  let Rrel : V → V → Prop := fun x y =>
    span y < span x ∨
    (span y = span x ∧ ∃ n : ℕ, 1 ≤ n ∧ DerivesN (toGrammar G) n (itemForm x.1) (itemForm y.1)) ∨
    (span y = span x ∧ x.1.isRight ∧ y.1.isLeft ∧ (toGrammar G).Derives (itemForm x.1) (itemForm y.1))
  have hR_trans : ∀ x y z, Rrel x y → Rrel y z → Rrel x z := by
    intro x y z hxy hyz
    have hsp1 : span y ≤ span x := by rcases hxy with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hsp2 : span z ≤ span y := by rcases hyz with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    by_cases hlt : span z < span x
    · exact Or.inl hlt
    · have heq1 : span y = span x := by omega
      have heq2 : span z = span y := by omega
      have hxy' : (∃ n, 1 ≤ n ∧ DerivesN (toGrammar G) n (itemForm x.1) (itemForm y.1)) ∨
          (x.1.isRight ∧ y.1.isLeft ∧ (toGrammar G).Derives (itemForm x.1) (itemForm y.1)) := by
        rcases hxy with h | ⟨_, h⟩ | ⟨_, h⟩
        · omega
        · exact Or.inl h
        · exact Or.inr h
      have hyz' : (∃ n, 1 ≤ n ∧ DerivesN (toGrammar G) n (itemForm y.1) (itemForm z.1)) ∨
          (y.1.isRight ∧ z.1.isLeft ∧ (toGrammar G).Derives (itemForm y.1) (itemForm z.1)) := by
        rcases hyz with h | ⟨_, h⟩ | ⟨_, h⟩
        · omega
        · exact Or.inl h
        · exact Or.inr h
      rcases hxy' with ⟨n₁, hn₁, hd₁⟩ | ⟨hxr, hyl, hd₁⟩
      · rcases hyz' with ⟨n₂, hn₂, hd₂⟩ | ⟨_, _, hd₂⟩
        · exact Or.inr (Or.inl ⟨by omega, n₁ + n₂, by omega, hd₁.trans hd₂⟩)
        · obtain ⟨n₂, hd₂⟩ := derives_iff_exists_derivesN.mp hd₂
          exact Or.inr (Or.inl ⟨by omega, n₁ + n₂, by omega, hd₁.trans hd₂⟩)
      · rcases hyz' with ⟨n₂, hn₂, hd₂⟩ | ⟨hyr, _, _⟩
        · obtain ⟨n₁, hd₁⟩ := derives_iff_exists_derivesN.mp hd₁
          exact Or.inr (Or.inl ⟨by omega, n₁ + n₂, by omega, hd₁.trans hd₂⟩)
        · rcases y with ⟨it_y, _⟩; cases it_y <;> simp at hyl hyr
  have hR_irrefl : ∀ x, ¬ Rrel x x := by
    intro x hx
    rcases hx with hlt | ⟨_, n, hn, hcyc⟩ | ⟨_, hr, hl, _⟩
    · omega
    · exact (itemForm_active x.1).no_cycle hG hn hcyc
    · rcases x with ⟨it_x, _⟩; cases it_x <;> simp at hr hl
  -- Constant term of formSeries is nonzero implies derives empty word when p = p'
  have hconst_empty : ∀ (α : List (Symbol ℕ ℕ)) (hact : IsActiveForm (toGrammar G) α)
      (q₁ q₂ : Fin k) (p₀ : Fin (r + 1)),
      PowerSeries.constantCoeff (formSeries G M c v α hact q₁ q₂ p₀ p₀) ≠ 0 →
      (toGrammar G).Derives α [] := by
    intro α hact q₁ q₂ p₀ hne
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hne
    simp only [formSeries, PowerSeries.coeff_mk] at hne
    have hnonempty : (tagSet_finite M c hact q₁ q₂ p₀ p₀ 0).toFinset.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hne
      exact hne rfl
    obtain ⟨u, hu⟩ := hnonempty
    rw [Set.Finite.mem_toFinset] at hu
    obtain ⟨hpr, hgc, hder, _⟩ := hu
    have hlen : u.length = 0 := by rw [hpr.length_eq, hgc]; simp
    have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hlen
    subst hu_nil
    simpa [eraseWord] using hder
  have hJ_Rrel : ∀ i j,
      PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv j (Φ i))) ≠ 0 →
      Rrel (e.symm i) (e.symm j) := by
    intro i j hne
    let x := e.symm i
    let y := e.symm j
    change Rrel x y
    have hy_eq : j = e y := (e.apply_symm_apply j).symm
    dsimp only [Φ, Φ_of] at hne
    change PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv j (Φ_of x))) ≠ 0 at hne
    rcases hx_def : x with ⟨it, q, q', p, p'⟩
    rw [hx_def] at hne
    dsimp only [Φ_of] at hne
    cases it with
    | inl A =>
      simp only [map_sum, MvPolynomial.eval₂_sum] at hne
      obtain ⟨rl, hrl_mem, hrl_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hrl_mem
      rw [MvPolynomial.pderiv_X] at hrl_ne
      by_cases hjeq : j = e (Sum.inr ⟨rl, ⟨0, Nat.zero_lt_succ _⟩⟩, q, q', p, p')
      · have hy_val : y = (Sum.inr ⟨rl, ⟨0, Nat.zero_lt_succ _⟩⟩, q, q', p, p') := by
          dsimp only [y]; rw [hjeq, Equiv.symm_apply_apply]
        right; left
        refine ⟨by simp [span, hy_val], 1, le_rfl, ?_⟩
        simp only [hy_val, itemForm, List.drop_zero]
        have hrl_rules : rl.1 ∈ (toGrammar G).rules := (Finset.mem_filter.mp rl.2).1
        exact DerivesN.succ ⟨rl.1, hrl_rules, by rw [← hrl_mem]; exact ContextFreeRule.Rewrites.input_output⟩
          (DerivesN.zero _)
      · rw [Pi.single_eq_of_ne (Ne.symm hjeq), MvPolynomial.eval₂_zero, map_zero] at hrl_ne
        exact absurd rfl hrl_ne
    | inr rlj =>
      rcases rlj with ⟨rl, idx⟩
      dsimp only at hne
      split_ifs at hne with hj
      · split at hne
        · rename_i a hsym
          simp only [map_sum, MvPolynomial.eval₂_sum] at hne
          obtain ⟨q₁, _, hq₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          obtain ⟨p₁, _, hp₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq₁_ne
          rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X] at hp₁_ne
          by_cases hjeq : j = e (Sum.inr ⟨rl, ⟨idx.1 + 1, by omega⟩⟩, q₁, q', p₁, p')
          · have hy_val : y = (Sum.inr ⟨rl, ⟨idx.1 + 1, by omega⟩⟩, q₁, q', p₁, p') := by
              dsimp only [y]; rw [hjeq, Equiv.symm_apply_apply]
            rw [hjeq] at hp₁_ne
            simp only [Pi.single_eq_same, mul_one, MvPolynomial.eval₂_C, constantCoeff_rtToAt] at hp₁_ne
            dsimp only [termPoly] at hp₁_ne
            split_ifs at hp₁_ne with h1 h2
            · simp at hp₁_ne
            · left
              have hp1_gt : p₁.1 = p.1 + 1 := h2.2.1
              have hp_lt : p.1 < r := h2.2.2.choose
              simp only [span, hy_val]
              omega
            · simp at hp₁_ne
          · rw [Pi.single_eq_of_ne (Ne.symm hjeq), mul_zero, MvPolynomial.eval₂_zero, map_zero] at hp₁_ne
            exact absurd rfl hp₁_ne
        · rename_i B hsym
          simp only [map_sum, MvPolynomial.eval₂_sum] at hne
          obtain ⟨q₁, _, hq₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          obtain ⟨p₁, hp₁_mem, hp₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq₁_ne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁_mem
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
            MvPolynomial.eval₂_add, map_add] at hp₁_ne
          have hdrop : rl.1.output.drop idx.1 = Symbol.nonterminal B :: rl.1.output.drop (idx.1 + 1) := by
            rw [← hsym]; exact List.drop_eq_getElem_cons hj
          have hB_act : IsActiveForm (toGrammar G) [.nonterminal B] := by
            have hact : IsActiveForm (toGrammar G) ([.nonterminal B] ++ rl.1.output.drop (idx.1 + 1)) := by
              have h0 := itemForm_active (G := G) (Sum.inr ⟨rl, idx⟩)
              simpa only [itemForm, hdrop, List.singleton_append] using h0
            exact hact.split_left
          have hB_mem : B ∈ activeNTs G := mem_activeNTs_of_active hB_act
          have hor : ∀ a b : ℚ, a + b ≠ 0 → a ≠ 0 ∨ b ≠ 0 := fun a b h => by
            by_contra hc
            simp only [not_or, not_ne_iff] at hc
            exact h (by rw [hc.1, hc.2, add_zero])
          rcases hor _ _ hp₁_ne with hleft | hright
          · by_cases hjeq : j = e (Sum.inl ⟨B, hB_mem⟩, q, q₁, p, p₁)
            · have hy_val : y = (Sum.inl ⟨B, hB_mem⟩, q, q₁, p, p₁) := by
                dsimp only [y]; rw [hjeq, Equiv.symm_apply_apply]
              by_cases hplt : p₁.1 < p'.1
              · left; simp only [span, hy_val]; omega
              · have hpeq : p₁ = p' := Fin.ext (by omega)
                subst hpeq
                rw [hjeq] at hleft
                simp only [Pi.single_eq_same, one_mul, MvPolynomial.eval₂_X] at hleft
                have htail_nil : (toGrammar G).Derives (rl.1.output.drop (idx.1 + 1)) [] := by
                  apply hconst_empty _ (itemForm_active (Sum.inr ⟨rl, ⟨idx.1 + 1, by omega⟩⟩)) q₁ q' p₁
                  rw [hf_e] at hleft
                  exact hleft
                right; right
                refine ⟨by simp [span, hy_val], by simp, by simp [hy_val], ?_⟩
                simp only [hy_val, itemForm, hdrop]
                simpa using htail_nil.append_left [.nonterminal B]
            · rw [Pi.single_eq_of_ne (Ne.symm hjeq), zero_mul, MvPolynomial.eval₂_zero, map_zero] at hleft
              exact absurd rfl hleft
          · by_cases hjeq : j = e (Sum.inr ⟨rl, ⟨idx.1 + 1, by omega⟩⟩, q₁, q', p₁, p')
            · have hy_val : y = (Sum.inr ⟨rl, ⟨idx.1 + 1, by omega⟩⟩, q₁, q', p₁, p') := by
                dsimp only [y]; rw [hjeq, Equiv.symm_apply_apply]
              by_cases hplt : p.1 < p₁.1
              · left; simp only [span, hy_val]; omega
              · have hpeq : p₁ = p := Fin.ext (by omega)
                subst hpeq
                rw [hjeq] at hright
                simp only [Pi.single_eq_same, mul_one, MvPolynomial.eval₂_X] at hright
                have hB_nil : (toGrammar G).Derives [.nonterminal B] [] := by
                  apply hconst_empty _ (itemForm_active (Sum.inl ⟨B, hB_mem⟩)) q q₁ p₁
                  rw [hf_e] at hright
                  exact hright
                obtain ⟨nB, hnB⟩ := derives_iff_exists_derivesN.mp hB_nil
                have hnB_pos : 1 ≤ nB := by
                  cases nB with
                  | zero => have h0 := derivesN_zero_iff.mp hnB; simp at h0
                  | succ _ => omega
                right; left
                refine ⟨by simp [span, hy_val], nB, hnB_pos, ?_⟩
                simp only [hy_val, itemForm, hdrop]
                simpa using hnB.append_right (rl.1.output.drop (idx.1 + 1))
            · rw [Pi.single_eq_of_ne (Ne.symm hjeq), mul_zero, MvPolynomial.eval₂_zero, map_zero] at hright
              exact absurd rfl hright
      · have hp1 : MvPolynomial.pderiv j (1 : MvPolynomial (Fin N) Rt) = 0 := by
          rw [← MvPolynomial.C_1, MvPolynomial.pderiv_C]
        rw [hp1, MvPolynomial.eval₂_zero, map_zero] at hne
        exact absurd rfl hne
      · rw [map_zero, MvPolynomial.eval₂_zero, map_zero] at hne
        exact absurd rfl hne
  have hacyc : ∀ i, ¬ Relation.TransGen (fun a b =>
      PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv b (Φ a))) ≠ 0) i i := by
    have hR : ∀ a b, Relation.TransGen (fun u v =>
        PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv v (Φ u))) ≠ 0) a b →
        Rrel (e.symm a) (e.symm b) := by
      intro a b htr
      induction htr using Relation.TransGen.head_induction_on with
      | single h => exact hJ_Rrel _ _ h
      | head h _ ih => exact hR_trans _ _ _ (hJ_Rrel _ _ h) ih
    intro i htr
    exact hR_irrefl _ (hR i i htr)
  -- Define weight vector w : Fin N → ℚ selecting the accepting start variables
  let p0 : Fin (r + 1) := ⟨0, Nat.zero_lt_succ r⟩
  let pr : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  let w : Fin N → ℚ := fun i =>
    if hS : G.1 ∈ activeNTs G then
      match e.symm i with
      | (Sum.inl A, q, q', p, p') =>
        if A = ⟨G.1, hS⟩ ∧ q = M.start ∧ q' ∈ M.accept ∧ p = p0 ∧ p' = pr then 1 else 0
      | _ => 0
    else 0
  refine ⟨Φ, f, w, hdegY, hdegT, hsol, hacyc, ?_⟩
  intro m
  by_cases hS : G.1 ∈ activeNTs G
  · have hsum_acc : PowerSeries.coeff m (∑ i : Fin N, PowerSeries.C (w i) * f i) =
        ∑ q' ∈ Finset.univ.filter (fun q' : Fin k => q' ∈ M.accept),
          ∑ u ∈ (tagSet_finite M c (itemForm_active (Sum.inl ⟨G.1, hS⟩)) M.start q' p0 pr m).toFinset,
            tagWeight v u := by
      rw [map_sum, ← Equiv.sum_comp e]
      have hsimp : ∀ x : V, PowerSeries.coeff m (PowerSeries.C (w (e x)) * f (e x)) =
          match x with
          | (Sum.inl A, q, q', p, p') =>
            if A = ⟨G.1, hS⟩ ∧ q = M.start ∧ q' ∈ M.accept ∧ p = p0 ∧ p' = pr then
              ∑ u ∈ (tagSet_finite M c (itemForm_active (Sum.inl A)) q q' p p' m).toFinset, tagWeight v u
            else 0
          | _ => 0 := by
        intro ⟨it, q, q', p, p'⟩
        cases it with
        | inl A =>
          simp only [w, f, dif_pos hS, Equiv.symm_apply_apply, PowerSeries.coeff_C_mul, formSeries,
            PowerSeries.coeff_mk]
          split_ifs <;> simp
        | inr rlj =>
          simp [w, dif_pos hS]
      simp_rw [hsimp]
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      simp only [Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single (⟨G.1, hS⟩ : { A // A ∈ activeNTs G })]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single M.start]
        · rw [Fintype.sum_prod_type, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro q' _
          rw [Fintype.sum_prod_type, Finset.sum_eq_single p0]
          · rw [Finset.sum_eq_single pr]
            · by_cases hacc : q' ∈ M.accept
              · simp [hacc]
              · simp [hacc]
            · intro p' _ hp'; simp [hp']
            · intro h; exact absurd (Finset.mem_univ pr) h
          · intro p _ hp; apply Finset.sum_eq_zero; intro p' _; simp [hp]
          · intro h; exact absurd (Finset.mem_univ p0) h
        · intro q _ hq
          rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro q' _
          rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro p _
          apply Finset.sum_eq_zero; intro p' _; simp [hq]
        · intro h; exact absurd (Finset.mem_univ M.start) h
      · intro A _ hA
        rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro q _
        rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro q' _
        rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro p _
        apply Finset.sum_eq_zero; intro p' _; simp [hA]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_acc]
    -- Reindex the tagged words by their gapVec d
    let Dset := Finset.univ.filter (fun d : Fin (r + 1) → Fin (m + 1) => ∑ j, (d j).1 = m)
    let S_all : Finset (List (TagSym r)) :=
      (Finset.univ.filter (fun q' : Fin k => q' ∈ M.accept)).biUnion fun q' =>
        (tagSet_finite M c (itemForm_active (Sum.inl ⟨G.1, hS⟩)) M.start q' p0 pr m).toFinset
    have hdisj_q : Set.PairwiseDisjoint (Finset.univ.filter (fun q' : Fin k => q' ∈ M.accept) : Set (Fin k))
        (fun q' => (tagSet_finite M c (itemForm_active (Sum.inl ⟨G.1, hS⟩)) M.start q' p0 pr m).toFinset) := by
      intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      rw [Set.Finite.mem_toFinset] at h1 h2
      exact hne (h1.2.2.2.symm.trans h2.2.2.2)
    rw [← Finset.sum_biUnion hdisj_q]
    -- Partition S_all by d = fun j => ⟨gapVec u j, ...⟩
    let toD : List (TagSym r) → (Fin (r + 1) → Fin (m + 1)) := fun u j =>
      if h : gapVec u j ≤ m then ⟨gapVec u j, by omega⟩ else ⟨0, Nat.zero_lt_succ m⟩
    have hmap_in : ∀ u ∈ S_all, toD u ∈ Dset := by
      intro u hu
      simp only [S_all, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq] at hu
      obtain ⟨q', _, hpr, hgc, _, _⟩ := hu
      simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : ∀ j : Fin (r + 1), gapVec u j ≤ m := by
        intro j
        rw [← hgc, ← sum_gapVec u]
        exact Finset.single_le_sum (f := fun l => gapVec u l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have heq : ∑ j : Fin (r + 1), (toD u j).1 = ∑ j : Fin (r + 1), gapVec u j := by
        apply Finset.sum_congr rfl
        intro j _
        simp [toD, hle j]
      rw [heq, sum_gapVec, hgc]
    rw [← Finset.sum_fiberwise_of_maps_to hmap_in]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hwt : ∀ u ∈ S_all.filter (fun u => toD u = d),
        tagWeight v u = ∏ j : Fin (r + 1), v j ^ (d j).1 := by
      intro u hu
      obtain ⟨hu_mem, hu_d⟩ := Finset.mem_filter.mp hu
      simp only [S_all, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq] at hu_mem
      obtain ⟨_, _, _, hgc, _, _⟩ := hu_mem
      rw [tagWeight_eq_prod]
      apply Finset.prod_congr rfl
      intro j _
      have hle : gapVec u j ≤ m := by
        rw [← hgc, ← sum_gapVec u]
        exact Finset.single_le_sum (f := fun l => gapVec u l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hj : (toD u j).1 = (d j).1 := congrArg (fun f => (f j).1) hu_d
      simp only [toD, dif_pos hle] at hj
      rw [hj]
    rw [Finset.sum_congr rfl hwt, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Show card of fiber = goodCount G M c (fun j => (d j).1)
    let dfun : Fin (r + 1) → ℕ := fun j => (d j).1
    let n_len := (∑ j : Fin (r + 1), dfun j) + r
    let S_alph := (G.2.flatMap Prod.snd).map fun x => (Sum.casesOn x id id : ℕ)
    let L := OMA.R_unambiguous_cfg_equivalence_R1.enumerator.choose
    let Wset := (L S_alph n_len).toFinset.filter fun word =>
      word ∈ (toGrammar G).language ∧ word ∈ M.accepts ∧ GoodWord c dfun word
    change ((S_all.filter fun u => toD u = d).card : ℚ) = (Wset.card : ℚ)
    congr 1
    refine Finset.card_bij (fun u _ => eraseWord c u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu_mem, hu_d⟩ := Finset.mem_filter.mp hu
      simp only [S_all, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq, itemForm] at hu_mem
      obtain ⟨q', hq'acc, hpr, hgc, hder, heval⟩ := hu_mem
      have hgv : gapVec u = dfun := by
        funext j
        have hle : gapVec u j ≤ m := by
          rw [← hgc, ← sum_gapVec u]
          exact Finset.single_le_sum (f := fun l => gapVec u l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have hj : (toD u j).1 = (d j).1 := congrArg (fun f => (f j).1) hu_d
        simp only [toD, dif_pos hle] at hj
        exact hj
      have hgood : GoodWord c dfun (eraseWord c u) := hgv ▸ hpr.goodWord
      have hlang : eraseWord c u ∈ (toGrammar G).language :=
        (ContextFreeGrammar.mem_language_iff _ _).mpr hder
      have hacc : eraseWord c u ∈ M.accepts := by
        change eraseWord c u ∈ M.acceptsFrom M.start
        rw [DFA.mem_acceptsFrom, heval]
        exact hq'acc
      simp only [Wset, Finset.mem_filter, List.mem_toFinset]
      have hL := OMA.R_unambiguous_cfg_equivalence_R1.enumerator.choose_spec.2 S_alph n_len (eraseWord c u)
      rw [hL]
      exact ⟨⟨hgood.1.le, OMA.R_unambiguous_cfg_equivalence_R1.alphabet_support G _ hlang⟩,
        hlang, hacc, hgood⟩
    · intro u₁ hu₁ u₂ hu₂ her
      obtain ⟨h1, hd1⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨h2, hd2⟩ := Finset.mem_filter.mp hu₂
      simp only [S_all, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq] at h1 h2
      obtain ⟨_, _, hpr1, hgc1, _, _⟩ := h1
      obtain ⟨_, _, hpr2, hgc2, _, _⟩ := h2
      have hgv1 : gapVec u₁ = dfun := by
        funext j
        have hle : gapVec u₁ j ≤ m := by
          rw [← hgc1, ← sum_gapVec u₁]
          exact Finset.single_le_sum (f := fun l => gapVec u₁ l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have hj : (toD u₁ j).1 = (d j).1 := congrArg (fun f => (f j).1) hd1
        simp only [toD, dif_pos hle] at hj; exact hj
      have hgv2 : gapVec u₂ = dfun := by
        funext j
        have hle : gapVec u₂ j ≤ m := by
          rw [← hgc2, ← sum_gapVec u₂]
          exact Finset.single_le_sum (f := fun l => gapVec u₂ l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have hj : (toD u₂ j).1 = (d j).1 := congrArg (fun f => (f j).1) hd2
        simp only [toD, dif_pos hle] at hj; exact hj
      exact hpr1.inj_of_gapVec_eraseWord hpr2 (hgv1.trans hgv2.symm) her
    · intro word hword
      simp only [Wset, Finset.mem_filter] at hword
      obtain ⟨_, hlang, hacc, hgood⟩ := hword
      obtain ⟨u, hpr, her, hgv⟩ := exists_tag_of_goodWord hgood
      refine ⟨u, ?_, her⟩
      rw [Finset.mem_filter]
      have hgc : gapCount u = m := by rw [← sum_gapVec, hgv]; exact hd
      constructor
      · simp only [S_all, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.Finite.mem_toFinset, tagSet, Set.mem_setOf_eq, itemForm]
        refine ⟨M.evalFrom M.start word, ?_, hpr, hgc, ?_, by rw [her]⟩
        · change word ∈ M.acceptsFrom M.start at hacc
          exact (DFA.mem_acceptsFrom (M := M)).mp hacc
        · rw [her]; exact (ContextFreeGrammar.mem_language_iff _ _).mp hlang
      · funext j
        apply Fin.ext
        have hle : gapVec u j ≤ m := by rw [hgv]; exact Nat.le_of_lt_succ (d j).2
        simp [toD, dif_pos hle, hgv, dfun]
  · -- G.1 not in activeNTs G: L(G) = empty, both sides are 0
    have hw0 : ∀ i, w i = 0 := fun i => by simp [w, dif_neg hS]
    have hL_empty : ∀ word : List ℕ, word ∉ (toGrammar G).language := by
      intro word hword
      apply hS
      apply mem_activeNTs_of_active
      refine ⟨⟨word, (ContextFreeGrammar.mem_language_iff _ _).mp hword⟩, [], [], [], [], [], rfl, rfl⟩
    have hlhs : PowerSeries.coeff m (∑ i : Fin N, PowerSeries.C (w i) * f i) = 0 := by
      simp [hw0]
    rw [hlhs]
    symm
    apply Finset.sum_eq_zero
    intro d _
    have hgc0 : goodCount G M c (fun j => (d j).1) = 0 := by
      dsimp only [goodCount]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro word _ h
      exact hL_empty word h.1
    simp [hgc0]

lemma grammar_system {k r : ℕ} (G : EncCFG) (hG : IsUnambiguous (toGrammar G))
    (M : DFA ℕ (Fin k)) (c : Fin r → ℕ) (v : Fin (r + 1) → ℚ) :
    ∃ (N : ℕ) (Φ : Fin N → MvPolynomial (Fin N) Rt) (f : Fin N → At) (w : Fin N → ℚ),
      N ≤ gramBound G * (k * k) * ((r + 1) * (r + 1)) ∧
      (∀ i, (Φ i).totalDegree ≤ 2) ∧
      (∀ i m, ((Φ i).coeff m).natDegree ≤ 1) ∧
      (∀ i, f i = MvPolynomial.eval₂ rtToAt f (Φ i)) ∧
      (∀ i, ¬ Relation.TransGen (fun a b =>
        PowerSeries.constantCoeff (MvPolynomial.eval₂ rtToAt f (MvPolynomial.pderiv b (Φ a))) ≠ 0) i i) ∧
      (∀ m : ℕ, PowerSeries.coeff m (∑ i : Fin N, PowerSeries.C (w i) * f i) =
        ∑ d ∈ Finset.univ.filter (fun d : Fin (r + 1) → Fin (m + 1) => ∑ j, (d j).1 = m),
          (goodCount G M c (fun j => (d j).1) : ℚ) * ∏ j : Fin (r + 1), v j ^ (d j).1) := by
  let V := GramItem G × Fin k × Fin k × Fin (r + 1) × Fin (r + 1)
  have hN_le : Fintype.card V ≤ gramBound G * (k * k) * ((r + 1) * (r + 1)) := by
    simp only [V, Fintype.card_prod, Fintype.card_fin]
    have h1 := gramItem_card_le G
    have h2 : Fintype.card (GramItem G) * (k * (k * ((r + 1) * (r + 1)))) =
        Fintype.card (GramItem G) * (k * k) * ((r + 1) * (r + 1)) := by ring
    rw [h2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  obtain ⟨Φ, f, w, h1, h2, h3, h4, h5⟩ := grammar_system_aux G hG M c v (Fintype.equivFin V)
  exact ⟨Fintype.card V, Φ, f, w, hN_le, h1, h2, h3, h4, h5⟩

end Block3B

section Block4And5

/-! Cutoff bound computability and final assembly for H1 -/

def cutoffBound (p : (EncCFG × EncCFG) × ℕ) : ℕ :=
  let N := (gramBound p.1.1 + gramBound p.1.2) * (p.2 * p.2) * ((2 * p.2 + 1) * (2 * p.2 + 1))
  (2 * N + 1) * 3 ^ N + (p.2 + p.2)

lemma primrec_cutoffBound : Primrec cutoffBound := by
  have pow3 : Primrec (fun n : ℕ => (3 : ℕ) ^ n) := by
    have h : Primrec₂ (fun (_ : ℕ) (n : ℕ) =>
        Nat.rec (motive := fun _ => ℕ) 1 (fun _ x => x * 3) n) :=
      Primrec.nat_rec (g := fun _ p => p.2 * 3) (Primrec.const 1)
        (Primrec₂.mk (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 3)))
    refine (h.comp Primrec.id Primrec.id).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ]; exact congrArg (· * 3) ih
  have fl : Primrec (fun G : EncCFG => (G.2.flatMap Prod.snd).length) :=
    Primrec.list_length.comp (Primrec.list_flatMap (g := fun _ (r : EncRule) => r.2)
      Primrec.snd (Primrec₂.mk (Primrec.snd.comp Primrec.snd)))
  have hgb : Primrec gramBound :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.snd)) fl
  have hN : Primrec (fun p : (EncCFG × EncCFG) × ℕ =>
      (gramBound p.1.1 + gramBound p.1.2) * (p.2 * p.2) * ((2 * p.2 + 1) * (2 * p.2 + 1))) := by
    have h1 : Primrec (fun p : (EncCFG × EncCFG) × ℕ => gramBound p.1.1 + gramBound p.1.2) :=
      Primrec.nat_add.comp (hgb.comp (Primrec.fst.comp Primrec.fst))
        (hgb.comp (Primrec.snd.comp Primrec.fst))
    have h2 : Primrec (fun p : (EncCFG × EncCFG) × ℕ => p.2 * p.2) :=
      Primrec.nat_mul.comp Primrec.snd Primrec.snd
    have h3 : Primrec (fun p : (EncCFG × EncCFG) × ℕ => 2 * p.2 + 1) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1)
    exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) (Primrec.nat_mul.comp h3 h3)
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) (Primrec.const 1))
      (pow3.comp hN))
    (Primrec.nat_add.comp Primrec.snd Primrec.snd)

lemma exists_finite_slice (G : EncCFG) (n : ℕ) :
    ∃ U : Finset (List ℕ), ∀ w, w ∈ U ↔ w.length = n ∧ w ∈ (toGrammar G).language := by
  let S := (G.2.flatMap Prod.snd).map fun x => (Sum.casesOn x id id : ℕ)
  let L := OMA.R_unambiguous_cfg_equivalence_R1.enumerator.choose
  have hL := OMA.R_unambiguous_cfg_equivalence_R1.enumerator.choose_spec.2
  refine ⟨(L S n).toFinset.filter (fun w => w.length = n ∧ w ∈ (toGrammar G).language), ?_⟩
  intro w
  rw [Finset.mem_filter, List.mem_toFinset, hL]
  exact ⟨And.right, fun h => ⟨⟨h.1.le, OMA.R_unambiguous_cfg_equivalence_R1.alphabet_support G w h.2⟩, h⟩⟩

set_option maxHeartbeats 2400000 in
lemma H1_proof : OMA.R_unambiguous_cfg_equivalence_R1.H1 := by
  refine ⟨cutoffBound, primrec_cutoffBound.to_comp, ?_⟩
  intro G H k hG hH P hsmall n U V hU hV M t ht hlen
  by_contra hne
  -- Step 1: Obtain a witness w₀ satisfying M and all tests in t
  have hex_w0 : ∃ w₀ : List ℕ, w₀.length = n ∧ w₀ ∈ M.accepts ∧ ∀ p ∈ t, p w₀ := by
    by_cases hUpos : (U.filter fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w).Nonempty
    · obtain ⟨w₀, hw₀⟩ := hUpos
      obtain ⟨hwU, hacc, htp⟩ := Finset.mem_filter.mp hw₀
      exact ⟨w₀, ((hU w₀).mp hwU).1, hacc, htp⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hUpos
      have hVpos : (V.filter fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w).Nonempty := by
        by_contra hVempty
        rw [Finset.not_nonempty_iff_eq_empty] at hVempty
        rw [hUpos, hVempty] at hne
        exact hne rfl
      obtain ⟨w₀, hw₀⟩ := hVpos
      obtain ⟨hwV, hacc, htp⟩ := Finset.mem_filter.mp hw₀
      exact ⟨w₀, ((hV w₀).mp hwV).1, hacc, htp⟩
  obtain ⟨w₀, hw₀_len, _, hw₀_t⟩ := hex_w0
  -- Step 2: Normalize position tests using w₀
  let idxOf : (List ℕ → Prop) → ℕ := fun p =>
    if h : ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a then h.choose else 0
  let valOf : (List ℕ → Prop) → Option ℕ := fun p =>
    if h : ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a then h.choose_spec.choose else none
  have hspec_p : ∀ p ∈ t, p = fun w => w[idxOf p]? = valOf p := by
    intro p hp
    have hex := ht p hp
    simp only [idxOf, valOf, dif_pos hex]
    exact hex.choose_spec.choose_spec
  let I : Finset ℕ := (t.toFinset.image idxOf).filter (· < n)
  let r : ℕ := I.card
  have hr_le : r ≤ k + k := by
    calc I.card
        ≤ (t.toFinset.image idxOf).card := Finset.card_filter_le _ _
      _ ≤ t.toFinset.card := Finset.card_image_le
      _ ≤ t.length := List.toFinset_card_le t
      _ ≤ k + k := hlen
  let emb : Fin r ↪o ℕ := I.orderEmbOfFin rfl
  have hemb_mem : ∀ j : Fin r, emb j ∈ I := fun j => I.orderEmbOfFin_mem rfl j
  have hemb_lt : ∀ j : Fin r, emb j < n := fun j => (Finset.mem_filter.mp (hemb_mem j)).2
  let c : Fin r → ℕ := fun j => w₀[emb j]'(by rw [hw₀_len]; exact hemb_lt j)
  have htests_iff : ∀ w : List ℕ, w.length = n →
      ((∀ p ∈ t, p w) ↔ ∀ j : Fin r, w[emb j]? = some (c j)) := by
    intro w hw_len
    constructor
    · intro hpw j
      have hmemI := Finset.mem_filter.mp (hemb_mem j)
      obtain ⟨p, hp_mem, hp_idx⟩ := Finset.mem_image.mp hmemI.1
      rw [List.mem_toFinset] at hp_mem
      have hpeq := hspec_p p hp_mem
      have h0 : w₀[idxOf p]? = valOf p := Eq.mp (congrFun hpeq w₀) (hw₀_t p hp_mem)
      have h1 : w[idxOf p]? = valOf p := Eq.mp (congrFun hpeq w) (hpw p hp_mem)
      rw [← hp_idx, h1, ← h0, hp_idx]
      exact List.getElem?_eq_getElem (by rw [hw₀_len]; exact hemb_lt j)
    · intro hjw p hp
      have hpeq := hspec_p p hp
      have h0 : w₀[idxOf p]? = valOf p := Eq.mp (congrFun hpeq w₀) (hw₀_t p hp)
      refine Eq.mpr (congrFun hpeq w) ?_
      rw [← h0]
      by_cases hlt : idxOf p < n
      · have hmem : idxOf p ∈ I := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩, hlt⟩
        have hrange : idxOf p ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        obtain ⟨j, hj⟩ := hrange
        rw [← hj, hjw j]
        exact (List.getElem?_eq_getElem (by rw [hw₀_len]; exact hemb_lt j)).symm
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  -- Step 3: Build gap vector d₀ : Fin (r + 1) → ℕ
  let pos : Fin (r + 2) → ℕ := fun l =>
    if h0 : l.1 = 0 then 0
    else if hlt : l.1 - 1 < r then emb ⟨l.1 - 1, hlt⟩ + 1
    else n + 1
  have hpos_step : ∀ l : Fin (r + 1), pos l.castSucc + 1 ≤ pos l.succ := by
    intro l
    dsimp only [pos]
    by_cases h0 : l.1 = 0
    · simp only [Fin.val_castSucc, Fin.val_succ, h0, ↓reduceDIte, Nat.add_eq_zero, one_ne_zero,
        and_false, Nat.add_sub_cancel]
      split_ifs with hlt
      · omega
      · omega
    · simp only [Fin.val_castSucc, Fin.val_succ, h0, ↓reduceDIte,
        show l.1 + 1 ≠ 0 by omega, Nat.add_sub_cancel]
      have hlt1 : l.1 - 1 < r := by omega
      rw [dif_pos hlt1]
      split_ifs with hlt2
      · have hstr : emb ⟨l.1 - 1, hlt1⟩ < emb ⟨l.1, hlt2⟩ := emb.strictMono (by show l.1 - 1 < l.1; omega)
        omega
      · have := hemb_lt ⟨l.1 - 1, hlt1⟩
        omega
  let d₀ : Fin (r + 1) → ℕ := fun l => pos l.succ - pos l.castSucc - 1
  have hd₀_tele : ∀ (k' : ℕ) (hk' : k' ≤ r + 1),
      ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < k'), (d₀ l + 1) =
        pos ⟨k', by omega⟩ := by
    intro k'
    induction k' with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun l : Fin (r + 1) => l.1 < 0) = ∅ := by ext l; simp
      rw [hempty, Finset.sum_empty]
      simp [pos]
    | succ k' ih =>
      intro hk'
      let lk : Fin (r + 1) := ⟨k', by omega⟩
      have hfilt : Finset.univ.filter (fun l : Fin (r + 1) => l.1 < k' + 1) =
          insert lk (Finset.univ.filter (fun l : Fin (r + 1) => l.1 < k')) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, lk]; omega
      have hnotmem : lk ∉ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < k') := by simp [lk]
      rw [hfilt, Finset.sum_insert hnotmem, ih (by omega)]
      have hstep := hpos_step lk
      have hcast : lk.castSucc = ⟨k', by omega⟩ := Fin.ext rfl
      have hsucc : lk.succ = ⟨k' + 1, by omega⟩ := Fin.ext rfl
      dsimp only [d₀]
      rw [hcast, hsucc] at hstep ⊢
      omega
  have hd₀_sum : (∑ j : Fin (r + 1), d₀ j) + r = n := by
    have ht := hd₀_tele (r + 1) le_rfl
    have hall : Finset.univ.filter (fun l : Fin (r + 1) => l.1 < r + 1) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact l.2
    rw [hall, Finset.sum_add_distrib] at ht
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at ht
    have hpos_end : pos ⟨r + 1, by omega⟩ = n + 1 := by
      simp [pos]
    rw [hpos_end] at ht
    omega
  have hd₀_pref : ∀ j : Fin r, gapPrefixSum d₀ j = emb j := by
    intro j
    have ht := hd₀_tele (j.1 + 1) (by omega)
    have hfilt : Finset.univ.filter (fun l : Fin (r + 1) => l.1 < j.1 + 1) =
        Finset.univ.filter (fun l : Fin (r + 1) => l.1 ≤ j.1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, Finset.sum_add_distrib] at ht
    have hcard : (Finset.univ.filter (fun l : Fin (r + 1) => l.1 ≤ j.1)).card = j.1 + 1 := by
      have hbij : Finset.univ.filter (fun l : Fin (r + 1) => l.1 ≤ j.1) =
          (Finset.range (j.1 + 1)).attach.image fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Fin.ext_iff]
        constructor
        · intro hl; exact ⟨⟨l.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩
        · rintro ⟨⟨x, hx⟩, rfl⟩; have := Finset.mem_range.mp hx; omega
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h))]
      simp
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at ht
    have hpos_j : pos ⟨j.1 + 1, by omega⟩ = emb j + 1 := by
      simp [pos, j.2]
    rw [hpos_j] at ht
    dsimp only [gapPrefixSum]
    omega
  -- Show goodCount G M c d₀ ≠ goodCount H M c d₀
  have hgc_ne : goodCount G M c d₀ ≠ goodCount H M c d₀ := by
    have hG_eq := goodCount_eq_filter_card G M c d₀ U (by simpa [hd₀_sum] using hU)
    have hH_eq := goodCount_eq_filter_card H M c d₀ V (by simpa [hd₀_sum] using hV)
    rw [hG_eq, hH_eq]
    have hUf : U.filter (fun w => w ∈ M.accepts ∧ ∀ j : Fin r, w[gapPrefixSum d₀ j]? = some (c j)) =
        U.filter (fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w) := by
      ext w
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hwU, hacc, hm⟩
        refine ⟨hwU, hacc, (htests_iff w ((hU w).mp hwU).1).mpr fun j => ?_⟩
        rw [← hd₀_pref j]; exact hm j
      · rintro ⟨hwU, hacc, hp⟩
        refine ⟨hwU, hacc, fun j => by rw [hd₀_pref j]; exact (htests_iff w ((hU w).mp hwU).1).mp hp j⟩
    have hVf : V.filter (fun w => w ∈ M.accepts ∧ ∀ j : Fin r, w[gapPrefixSum d₀ j]? = some (c j)) =
        V.filter (fun w => w ∈ M.accepts ∧ ∀ p ∈ t, p w) := by
      ext w
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hwV, hacc, hm⟩
        refine ⟨hwV, hacc, (htests_iff w ((hV w).mp hwV).1).mpr fun j => ?_⟩
        rw [← hd₀_pref j]; exact hm j
      · rintro ⟨hwV, hacc, hp⟩
        refine ⟨hwV, hacc, fun j => by rw [hd₀_pref j]; exact (htests_iff w ((hV w).mp hwV).1).mp hp j⟩
    rw [hUf, hVf]
    exact hne
  -- Step 4: Build homogeneous polynomial Δ_poly of degree m₀ and pick v : Fin (r + 1) → ℚ
  let m₀ : ℕ := ∑ j : Fin (r + 1), d₀ j
  let Dset₀ := Finset.univ.filter (fun d : Fin (r + 1) → Fin (m₀ + 1) => ∑ j, (d j).1 = m₀)
  let Δ_poly : MvPolynomial (Fin (r + 1)) ℚ :=
    ∑ d ∈ Dset₀, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (d j).1)
      ((goodCount G M c (fun j => (d j).1) : ℚ) - (goodCount H M c (fun j => (d j).1) : ℚ))
  have hΔ_ne : Δ_poly ≠ 0 := by
    let d₀_fin : Fin (r + 1) → Fin (m₀ + 1) := fun j =>
      ⟨d₀ j, by
        have hle : d₀ j ≤ m₀ := Finset.single_le_sum (f := d₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega⟩
    have hd₀_mem : d₀_fin ∈ Dset₀ := by
      simp [Dset₀, d₀_fin, m₀]
    intro h0
    have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun j => (d₀_fin j).1)) h0
    simp only [Δ_poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single d₀_fin] at hcoeff
    · rw [if_pos rfl] at hcoeff
      have : (goodCount G M c d₀ : ℚ) = (goodCount H M c d₀ : ℚ) := sub_eq_zero.mp hcoeff
      exact hgc_ne (Nat.cast_injective this)
    · intro d _ hne_d
      rw [if_neg]
      intro heq
      apply hne_d
      funext j
      apply Fin.ext
      have := DFunLike.congr_fun heq j
      simpa using this
    · intro h; exact absurd hd₀_mem h
  have hex_v : ∃ v : Fin (r + 1) → ℚ, MvPolynomial.eval v Δ_poly ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hΔ_ne (MvPolynomial.funext fun v => by rw [hall v, map_zero])
  obtain ⟨v, hv⟩ := hex_v
  -- Step 5: Apply grammar_system to G and H and merge with block_diag_order_bound
  obtain ⟨N₁, Φ₁, f₁, w₁, hN₁, hdegY₁, hdegT₁, hsol₁, hacyc₁, hcoeff₁⟩ := grammar_system G hG M c v
  obtain ⟨N₂, Φ₂, f₂, w₂, hN₂, hdegY₂, hdegT₂, hsol₂, hacyc₂, hcoeff₂⟩ := grammar_system H hH M c v
  let FG : At := ∑ i : Fin N₁, PowerSeries.C (w₁ i) * f₁ i
  let FH : At := ∑ j : Fin N₂, PowerSeries.C (w₂ j) * f₂ j
  have hdiff_coeff : ∀ m : ℕ, PowerSeries.coeff m (FG - FH) =
      ∑ d ∈ Finset.univ.filter (fun d : Fin (r + 1) → Fin (m + 1) => ∑ j, (d j).1 = m),
        ((goodCount G M c (fun j => (d j).1) : ℚ) - (goodCount H M c (fun j => (d j).1) : ℚ)) *
        ∏ j : Fin (r + 1), v j ^ (d j).1 := by
    intro m
    rw [map_sub, hcoeff₁ m, hcoeff₂ m, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hdiff_m₀ : PowerSeries.coeff m₀ (FG - FH) ≠ 0 := by
    rw [hdiff_coeff m₀]
    have hev_eq : MvPolynomial.eval v Δ_poly =
        ∑ d ∈ Dset₀, ((goodCount G M c (fun j => (d j).1) : ℚ) - (goodCount H M c (fun j => (d j).1) : ℚ)) *
          ∏ j : Fin (r + 1), v j ^ (d j).1 := by
      simp only [Δ_poly, map_sum, MvPolynomial.eval_monomial]
      apply Finset.sum_congr rfl
      intro d _
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      apply Finset.prod_congr rfl
      intro j _
      simp
    rwa [← hev_eq]
  have hdiff_ne : FG - FH ≠ 0 := fun h0 => hdiff_m₀ (by rw [h0, map_zero])
  obtain ⟨m_small, hm_le, hm_ne⟩ :=
    block_diag_order_bound Φ₁ hdegY₁ hdegT₁ f₁ hsol₁ hacyc₁ w₁
      Φ₂ hdegY₂ hdegT₂ f₂ hsol₂ hacyc₂ w₂ hdiff_ne
  -- Step 6: Extract d' with ∑ d' = m_small and goodCount G ≠ goodCount H, contradicting hsmall
  rw [hdiff_coeff m_small] at hm_ne
  obtain ⟨d', hd'_mem, hd'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_ne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'_mem
  have hgc_ne' : goodCount G M c (fun j => (d' j).1) ≠ goodCount H M c (fun j => (d' j).1) := by
    intro heq
    apply hd'_ne
    simp [heq]
  let n' : ℕ := m_small + r
  have hN_bound : N₁ + N₂ ≤ (gramBound G + gramBound H) * (k * k) * ((2 * k + 1) * (2 * k + 1)) := by
    have hr1 : r + 1 ≤ 2 * k + 1 := by omega
    have hsq : (r + 1) * (r + 1) ≤ (2 * k + 1) * (2 * k + 1) := Nat.mul_le_mul hr1 hr1
    calc N₁ + N₂
        ≤ gramBound G * (k * k) * ((r + 1) * (r + 1)) +
          gramBound H * (k * k) * ((r + 1) * (r + 1)) := Nat.add_le_add hN₁ hN₂
      _ = (gramBound G + gramBound H) * (k * k) * ((r + 1) * (r + 1)) := by ring
      _ ≤ (gramBound G + gramBound H) * (k * k) * ((2 * k + 1) * (2 * k + 1)) :=
          Nat.mul_le_mul_left _ hsq
  have hn'_le : n' ≤ cutoffBound ((G, H), k) := by
    dsimp only [cutoffBound, n']
    have hpow : 3 ^ (N₁ + N₂) ≤
        3 ^ ((gramBound G + gramBound H) * (k * k) * ((2 * k + 1) * (2 * k + 1))) :=
      Nat.pow_le_pow_right (by omega) hN_bound
    have hmul : (2 * (N₁ + N₂) + 1) * 3 ^ (N₁ + N₂) ≤
        (2 * ((gramBound G + gramBound H) * (k * k) * ((2 * k + 1) * (2 * k + 1))) + 1) *
        3 ^ ((gramBound G + gramBound H) * (k * k) * ((2 * k + 1) * (2 * k + 1))) :=
      Nat.mul_le_mul (by omega) hpow
    omega
  obtain ⟨U', hU'⟩ := exists_finite_slice G n'
  obtain ⟨V', hV'⟩ := exists_finite_slice H n'
  let t' : List (List ℕ → Prop) :=
    (List.finRange r).map fun j => fun w => w[gapPrefixSum (fun l => (d' l).1) j]? = some (c j)
  have ht' : ∀ p ∈ t', ∃ (i : ℕ) (a : Option ℕ), p = fun w => w[i]? = a := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨gapPrefixSum (fun l => (d' l).1) j, some (c j), rfl⟩
  have ht'_len : t'.length ≤ k + k := by simp [t', hr_le]
  have heq_small := hsmall n' hn'_le U' V' hU' hV' M t' ht' ht'_len
  have hG' := goodCount_eq_filter_card G M c (fun l => (d' l).1) U' (by simpa [n', hd'_mem] using hU')
  have hH' := goodCount_eq_filter_card H M c (fun l => (d' l).1) V' (by simpa [n', hd'_mem] using hV')
  have hfilt_eq : ∀ W : Finset (List ℕ),
      W.filter (fun w => w ∈ M.accepts ∧ ∀ p ∈ t', p w) =
      W.filter (fun w => w ∈ M.accepts ∧ ∀ j : Fin r, w[gapPrefixSum (fun l => (d' l).1) j]? = some (c j)) := by
    intro W
    ext w
    simp [t', List.mem_finRange]
  rw [hfilt_eq U', hfilt_eq V', ← hG', ← hH'] at heq_small
  exact hgc_ne' heq_small

end Block4And5


end OMA.P_unambiguous_cfg_equivalence_R1_H1

theorem OMA.solution : OMA.R_unambiguous_cfg_equivalence_R1.H1 :=
  OMA.P_unambiguous_cfg_equivalence_R1_H1.H1_proof
