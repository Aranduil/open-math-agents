import OMAStatements.S_mo_224014_c2

/-!
Proof following the score-2 answer on MathOverflow #224014. We factor `1 - X^k` into linear
factors `(1 - ζ X)` over the `k`-th roots of unity, prove the pairwise composed-product identity
`∏_{ζ^i = 1} ∏_{ξ^j = 1} (1 - ζ ξ X) = (1 - X^{lcm(i, j)})^{gcd(i, j)}` via a surjective map
`ZMod i × ZMod j → ZMod (lcm i j)`, expand `F n` as a `ℂ`-linear combination of `(1 - ζ X)^{-(p+1)}`
by elementary partial fractions, and take the Hadamard product term-by-term using the binomial
basis `d ↦ C(d + j, j)`.
-/

open OMA.S_mo_224014_c2
open scoped BigOperators

namespace OMA.P_mo_224014_c2

/-- Geometric building block `(1 - a X)⁻¹ ^ (r + 1)` in `PowerSeries ℂ`. -/
private noncomputable def geo (a : ℂ) (r : ℕ) : PowerSeries ℂ :=
  ((1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ (r + 1)

private lemma exp_root_inj {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun t : Fin k => Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (k : ℂ))) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  intro a b hab
  rw [Complex.exp_eq_exp_iff_exists_int] at hab
  obtain ⟨m, hm⟩ := hab
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hlin : ((a.val : ℂ) - (b.val : ℂ)) / (k : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ hpi
    have h1 : 2 * Real.pi * Complex.I * (((a.val : ℂ) - (b.val : ℂ)) / (k : ℂ)) =
        2 * Real.pi * Complex.I * (a.val : ℂ) / (k : ℂ) - 2 * Real.pi * Complex.I * (b.val : ℂ) / (k : ℂ) := by ring
    rw [h1, hm]; ring
  have hmul : (a.val : ℂ) - (b.val : ℂ) = (m : ℂ) * (k : ℂ) := (div_eq_iff hkC).mp hlin
  have hZ : (a.val : ℤ) - (b.val : ℤ) = m * (k : ℤ) := by exact_mod_cast hmul
  have ha := a.isLt; have hb := b.isLt
  have hm0 : m = 0 := by nlinarith
  rw [hm0, zero_mul] at hZ
  exact Fin.ext (by omega)

private lemma ps_inv_mul_eq (f g : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f ≠ 0)
    (hg : PowerSeries.constantCoeff g ≠ 0) : (f * g)⁻¹ = f⁻¹ * g⁻¹ := by
  have hfg : PowerSeries.constantCoeff (f * g) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hf hg
  calc (f * g)⁻¹ = (f * g)⁻¹ * ((f * g) * (f⁻¹ * g⁻¹)) := by
          rw [show (f * g) * (f⁻¹ * g⁻¹) = (f * f⁻¹) * (g * g⁻¹) by ring,
              PowerSeries.mul_inv_cancel _ hf, PowerSeries.mul_inv_cancel _ hg, mul_one, mul_one]
    _ = ((f * g)⁻¹ * (f * g)) * (f⁻¹ * g⁻¹) := by ring
    _ = f⁻¹ * g⁻¹ := by rw [PowerSeries.inv_mul_cancel _ hfg, one_mul]

private lemma coeff_inv_one_sub_C_X (a : ℂ) (d : ℕ) :
    PowerSeries.coeff d (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹ = a ^ d := by
  let g : PowerSeries ℂ := PowerSeries.mk fun k => a ^ k
  have hmul : (1 - PowerSeries.C a * PowerSeries.X) * g = 1 := by
    ext k
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    cases k with
    | zero => simp [g]
    | succ k => simp [g, PowerSeries.coeff_succ_X_mul, pow_succ']
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ) ≠ 0 := by simp
  have hinv : (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹ = g := by
    calc (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹
        = (1 - PowerSeries.C a * PowerSeries.X)⁻¹ * ((1 - PowerSeries.C a * PowerSeries.X) * g) := by rw [hmul, mul_one]
      _ = ((1 - PowerSeries.C a * PowerSeries.X)⁻¹ * (1 - PowerSeries.C a * PowerSeries.X)) * g := by ring
      _ = g := by rw [PowerSeries.inv_mul_cancel _ hc, one_mul]
  rw [hinv, PowerSeries.coeff_mk]

private lemma coeff_geo (a : ℂ) (r d : ℕ) :
    PowerSeries.coeff d (geo a r) = (Nat.choose (d + r) r : ℂ) * a ^ d := by
  induction r generalizing d with
  | zero => simp [geo, coeff_inv_one_sub_C_X]
  | succ r ih =>
    have hpow : geo a (r + 1) = (1 - PowerSeries.C a * PowerSeries.X)⁻¹ * geo a r := by
      simp [geo, pow_succ']
    rw [hpow, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
      PowerSeries.coeff x (1 - PowerSeries.C a * PowerSeries.X)⁻¹ * PowerSeries.coeff y (geo a r))]
    have hsum : ∑ k ∈ Finset.range (d + 1),
        PowerSeries.coeff k (1 - PowerSeries.C a * PowerSeries.X)⁻¹ * PowerSeries.coeff (d - k) (geo a r) =
        a ^ d * ∑ k ∈ Finset.range (d + 1), (Nat.choose (k + r) r : ℂ) := by
      have hrev := Finset.sum_range_reflect (fun k => (Nat.choose (k + r) r : ℂ)) (d + 1)
      rw [show (∑ k ∈ Finset.range (d + 1), (Nat.choose (k + r) r : ℂ)) =
          ∑ k ∈ Finset.range (d + 1), (Nat.choose (d + 1 - 1 - k + r) r : ℂ) from hrev.symm,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [coeff_inv_one_sub_C_X, ih]
      have hsub : d + 1 - 1 - k = d - k := by omega
      rw [hsub, show a ^ k * ((Nat.choose (d - k + r) r : ℂ) * a ^ (d - k)) =
          (a ^ k * a ^ (d - k)) * (Nat.choose (d - k + r) r : ℂ) by ring, ← pow_add,
          Nat.add_sub_of_le hk']
    rw [hsum]
    have hhc : ∑ k ∈ Finset.range (d + 1), Nat.choose (k + r) r = Nat.choose (d + (r + 1)) (r + 1) := by
      clear hsum
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_range_succ, ihd]
        rw [show d + 1 + r = d + (r + 1) by omega,
            show d + 1 + (r + 1) = (d + (r + 1)) + 1 by omega,
            Nat.choose_succ_succ, add_comm]
    have hhcC : ∑ k ∈ Finset.range (d + 1), (Nat.choose (k + r) r : ℂ) =
        (Nat.choose (d + (r + 1)) (r + 1) : ℂ) := by exact_mod_cast hhc
    rw [hhcC]; ring

/-- Elementary partial-fraction step for `(1 - a X)⁻¹ * (1 - b X)⁻¹`. -/
private lemma inv_mul_inv_split (a b : ℂ) (hab : a ≠ b) :
    (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹ *
      (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℂ)⁻¹ =
    PowerSeries.C (a / (a - b)) * (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹ +
      PowerSeries.C (b / (b - a)) * (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℂ)⁻¹ := by
  have haC : PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ) ≠ 0 := by simp
  have hbC : PowerSeries.constantCoeff (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℂ) ≠ 0 := by simp
  have ha : IsUnit (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr haC)
  have hb : IsUnit (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℂ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hbC)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  apply ha.mul_left_cancel
  apply hb.mul_left_cancel
  rw [show (1 - PowerSeries.C b * PowerSeries.X) *
        ((1 - PowerSeries.C a * PowerSeries.X) *
          ((1 - PowerSeries.C a * PowerSeries.X)⁻¹ * (1 - PowerSeries.C b * PowerSeries.X)⁻¹)) = 1 by
      rw [← mul_assoc (1 - PowerSeries.C a * PowerSeries.X),
          PowerSeries.mul_inv_cancel _ haC, one_mul, PowerSeries.mul_inv_cancel _ hbC]]
  rw [mul_add, mul_add]
  have t1 : (1 - PowerSeries.C b * PowerSeries.X) *
      ((1 - PowerSeries.C a * PowerSeries.X) *
        (PowerSeries.C (a / (a - b)) * (1 - PowerSeries.C a * PowerSeries.X)⁻¹)) =
      PowerSeries.C (a / (a - b)) * (1 - PowerSeries.C b * PowerSeries.X) := by
    calc _ = (1 - PowerSeries.C b * PowerSeries.X) * PowerSeries.C (a / (a - b)) *
            ((1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C a * PowerSeries.X)⁻¹) := by ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel _ haC]; ring
  have t2 : (1 - PowerSeries.C b * PowerSeries.X) *
      ((1 - PowerSeries.C a * PowerSeries.X) *
        (PowerSeries.C (b / (b - a)) * (1 - PowerSeries.C b * PowerSeries.X)⁻¹)) =
      PowerSeries.C (b / (b - a)) * (1 - PowerSeries.C a * PowerSeries.X) := by
    calc _ = (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.C (b / (b - a)) *
            ((1 - PowerSeries.C b * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)⁻¹) := by ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel _ hbC]; ring
  rw [t1, t2]
  have h1 : a / (a - b) + b / (b - a) = 1 := by field_simp; ring
  have h2 : a / (a - b) * b + b / (b - a) * a = 0 := by field_simp; ring
  ext k
  rw [map_add, mul_sub, mul_sub, mul_one, mul_one, map_sub, map_sub]
  cases k with
  | zero => simp [h1]
  | succ k =>
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_one,
      Nat.succ_ne_zero, if_false]
    rw [show (0 : ℂ) - a / (a - b) * (b * (if k + 1 = 1 then 1 else 0)) +
          (0 - b / (b - a) * (a * (if k + 1 = 1 then 1 else 0))) =
        -(a / (a - b) * b + b / (b - a) * a) * (if k + 1 = 1 then 1 else 0) by ring]
    rw [h2]; simp

/-- Linear span of `{geo a r | a ∈ S.toFinset, r < S.count a}`. -/
private def inSpan (S : Multiset ℂ) (f : PowerSeries ℂ) : Prop :=
  f ∈ Submodule.span ℂ {g : PowerSeries ℂ | ∃ a ∈ S, ∃ r < S.count a, g = geo a r}

private lemma inSpan_mono {S T : Multiset ℂ} (h : S ≤ T) {f : PowerSeries ℂ} (hf : inSpan S f) :
    inSpan T f := by
  refine Submodule.span_mono ?_ hf
  rintro g ⟨a, ha, r, hr, rfl⟩
  exact ⟨a, Multiset.mem_of_le h ha, r, hr.trans_le (Multiset.count_le_of_le a h), rfl⟩

private lemma mul_inv_mem_inSpan (S : Multiset ℂ) (a b : ℂ) (r : ℕ)
    (ha : a ∈ a ::ₘ S) (hb : b ∈ a ::ₘ S) (hr : r < S.count b) :
    inSpan (a ::ₘ S) ((1 - PowerSeries.C a * PowerSeries.X)⁻¹ * geo b r) := by
  by_cases hab : a = b
  · subst hab
    refine Submodule.subset_span ⟨a, ha, r + 1, ?_, ?_⟩
    · simp [Multiset.count_cons_self]; omega
    · simp [geo, pow_succ']
  · induction r with
    | zero =>
      simp only [geo, zero_add, pow_one]
      rw [inv_mul_inv_split a b hab]
      rw [show PowerSeries.C (a / (a - b)) * (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹ =
              (a / (a - b)) • (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹ from (PowerSeries.smul_eq_C_mul _ _).symm,
          show PowerSeries.C (b / (b - a)) * (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℂ)⁻¹ =
              (b / (b - a)) • (1 - PowerSeries.C b * PowerSeries.X : PowerSeries ℂ)⁻¹ from (PowerSeries.smul_eq_C_mul _ _).symm]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · refine Submodule.subset_span ⟨a, ha, 0, ?_, by simp [geo]⟩
        simp [Multiset.count_cons_self]
      · refine Submodule.subset_span ⟨b, hb, 0, ?_, by simp [geo]⟩
        rw [Multiset.count_cons_of_ne (Ne.symm hab)]; omega
    | succ r ih =>
      have hsplit : (1 - PowerSeries.C a * PowerSeries.X)⁻¹ * geo b (r + 1) =
          PowerSeries.C (a / (a - b)) * ((1 - PowerSeries.C a * PowerSeries.X)⁻¹ * geo b r) +
          PowerSeries.C (b / (b - a)) * geo b (r + 1) := by
        calc (1 - PowerSeries.C a * PowerSeries.X)⁻¹ * geo b (r + 1)
            = ((1 - PowerSeries.C a * PowerSeries.X)⁻¹ * (1 - PowerSeries.C b * PowerSeries.X)⁻¹) *
                geo b r := by simp [geo, pow_succ']; ring
          _ = _ := by
              rw [inv_mul_inv_split a b hab, add_mul]
              congr 1 <;> simp [geo, pow_succ'] <;> ring
      rw [hsplit]
      rw [show PowerSeries.C (a / (a - b)) * ((1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹ * geo b r) =
              (a / (a - b)) • ((1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹ * geo b r) from (PowerSeries.smul_eq_C_mul _ _).symm,
          show PowerSeries.C (b / (b - a)) * geo b (r + 1) =
              (b / (b - a)) • geo b (r + 1) from (PowerSeries.smul_eq_C_mul _ _).symm]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (ih (by omega)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, r + 1, ?_, rfl⟩))
      rw [Multiset.count_cons_of_ne (Ne.symm hab)]; exact hr

private lemma prod_inv_mem_inSpan (S : Multiset ℂ) (hS : S ≠ 0) :
    inSpan S ((S.map fun a => (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹).prod) := by
  induction S using Multiset.induction_on with
  | empty => exact (hS rfl).elim
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    by_cases h0 : S = 0
    · subst h0
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
      exact Submodule.subset_span ⟨a, Multiset.mem_cons_self a 0, 0,
        by simp, by simp [geo]⟩
    · have hih := ih h0
      let M : Submodule ℂ (PowerSeries ℂ) :=
        Submodule.span ℂ {g : PowerSeries ℂ | ∃ x ∈ a ::ₘ S, ∃ r < (a ::ₘ S).count x, g = geo x r}
      have hsub : ∀ f ∈ Submodule.span ℂ
          {g : PowerSeries ℂ | ∃ b ∈ S, ∃ r < S.count b, g = geo b r},
          (1 - PowerSeries.C a * PowerSeries.X)⁻¹ * f ∈ M := by
        intro f hf
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
        · rintro g ⟨b, hb, r, hr, rfl⟩
          exact mul_inv_mem_inSpan S a b r (Multiset.mem_cons_self a S) (Multiset.mem_cons_of_mem hb) hr
        · simp
        · intro x y _ _ hx hy; rw [mul_add]; exact M.add_mem hx hy
        · intro c x _ hx
          rw [PowerSeries.smul_eq_C_mul, show (1 - PowerSeries.C a * PowerSeries.X)⁻¹ * (PowerSeries.C c * x) = PowerSeries.C c * ((1 - PowerSeries.C a * PowerSeries.X)⁻¹ * x) by ring, ← PowerSeries.smul_eq_C_mul]
          exact M.smul_mem c hx
      exact hsub _ hih

/-- Any polynomial over `ℂ` of degree `≤ M` lies in the span of `d ↦ C(d + j, j)` (`j ≤ M`). -/
private lemma poly_in_choose_span (M : ℕ) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ M) :
    ∃ α : Fin (M + 1) → ℂ, ∀ d : ℕ,
      P.eval (d : ℂ) = ∑ j : Fin (M + 1), α j * (Nat.choose (d + j.val) j.val : ℂ) := by
  have hpoly_choose : ∀ j : ℕ, ∃ R : Polynomial ℂ, R.natDegree = j ∧
      R.leadingCoeff = (j.factorial : ℂ)⁻¹ ∧
      ∀ d : ℕ, R.eval (d : ℂ) = (Nat.choose (d + j) j : ℂ) := by
    intro j
    let R : Polynomial ℂ := Polynomial.C ((j.factorial : ℂ)⁻¹) *
      ∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ))
    have hprod_monic : (∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
    have hprod_deg : (∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ))).natDegree = j := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _]
      rw [Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_add_C ((i + 1 : ℕ) : ℂ)]; simp
    have hcf : ((j.factorial : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    refine ⟨R, ?_, ?_, ?_⟩
    · rw [Polynomial.natDegree_C_mul hcf, hprod_deg]
    · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hprod_monic.leadingCoeff, mul_one]
    · intro d
      simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_X]
      have hasc_prod : ∀ m : ℕ, ∏ i ∈ Finset.range m, (d + (i + 1)) = (d + 1).ascFactorial m := by
        intro m; induction m with
        | zero => simp
        | succ k ihk => rw [Finset.prod_range_succ, ihk, Nat.ascFactorial_succ]; ring
      have hfact : ∏ i ∈ Finset.range j, (d + (i + 1)) = Nat.choose (d + j) j * j.factorial := by
        rw [hasc_prod j, Nat.ascFactorial_eq_factorial_mul_choose, mul_comm]
      have hcast : ∏ i ∈ Finset.range j, ((d : ℂ) + ((i + 1 : ℕ) : ℂ)) =
          (Nat.choose (d + j) j : ℂ) * (j.factorial : ℂ) := by
        rw [← Nat.cast_mul, ← hfact]; push_cast; rfl
      rw [hcast]
      have hf0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp
  induction M generalizing P with
  | zero =>
    refine ⟨fun _ => P.coeff 0, fun d => ?_⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg]; simp
  | succ M ih =>
    by_cases hle : P.natDegree ≤ M
    · obtain ⟨α, hα⟩ := ih P hle
      refine ⟨Fin.snoc α 0, fun d => ?_⟩
      rw [hα d]; conv_rhs => rw [Fin.sum_univ_castSucc]
      simp
    · have heq_deg : P.natDegree = M + 1 := by omega
      obtain ⟨R, hRd, hRl, hRe⟩ := hpoly_choose (M + 1)
      let c : ℂ := P.leadingCoeff * ((M + 1).factorial : ℂ)
      let P' : Polynomial ℂ := P - Polynomial.C c * R
      have hP'_deg : P'.natDegree ≤ M := by
        by_contra hgt; push Not at hgt
        have hP'_d : P'.natDegree = M + 1 := by
          have : P'.natDegree ≤ M + 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega)
              ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
          omega
        have hc0 : P'.coeff (M + 1) = 0 := by
          simp only [P', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have h1 : P.coeff (M + 1) = P.leadingCoeff := by rw [← heq_deg]; rfl
          have h2 : R.coeff (M + 1) = R.leadingCoeff := by rw [← hRd]; rfl
          rw [h1, h2, hRl]; dsimp [c]
          have hf0 : ((M + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp; ring
        have hne : P'.coeff P'.natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr (by intro hz; simp [hz] at hP'_d)
        rw [hP'_d] at hne; exact hne hc0
      obtain ⟨α, hα⟩ := ih P' hP'_deg
      refine ⟨Fin.snoc α c, fun d => ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      rw [← hα d, ← hRe d]
      simp [P']

/-- Hadamard product of two geometric basis elements times `(1 - ab X)^k` is a polynomial of degree `< k`. -/
private lemma hadamard_geo_mul_poly (a b : ℂ) (p q k : ℕ) (hk : p + q + 1 ≤ k) :
    ∃ R : Polynomial ℂ,
      hadamard (geo a p) (geo b q) * (1 - PowerSeries.C (a * b) * PowerSeries.X : PowerSeries ℂ) ^ k =
        (R : PowerSeries ℂ) ∧ R.natDegree < k := by
  have h1 := poly_in_choose_span (p + q)
    ((∏ i ∈ Finset.range p, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ))) *
     (∏ i ∈ Finset.range q, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ))) *
     Polynomial.C (((p.factorial : ℂ) * (q.factorial : ℂ))⁻¹))
    (by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hd1 : (∏ i ∈ Finset.range p, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ))).natDegree = p := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _]
        rw [Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_add_C ((i + 1 : ℕ) : ℂ)]; simp
      have hd2 : (∏ i ∈ Finset.range q, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ))).natDegree = q := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _]
        rw [Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_add_C ((i + 1 : ℕ) : ℂ)]; simp
      have hmul_le := Polynomial.natDegree_mul_le
        (p := ∏ i ∈ Finset.range p, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ)))
        (q := ∏ i ∈ Finset.range q, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℂ)))
      have hC0 : (Polynomial.C (((p.factorial : ℂ) * (q.factorial : ℂ))⁻¹)).natDegree = 0 :=
        Polynomial.natDegree_C _
      omega)
  obtain ⟨α, hα⟩ := h1
  have hlin : hadamard (geo a p) (geo b q) =
      ∑ j : Fin (p + q + 1), PowerSeries.C (α j) * geo (a * b) j.val := by
    ext d
    rw [hadamard, PowerSeries.coeff_mk, coeff_geo, coeff_geo, map_sum]
    have hprod_eval : ∀ (m d : ℕ),
        (∏ i ∈ Finset.range m, ((d : ℂ) + ((i + 1 : ℕ) : ℂ))) =
        (Nat.choose (d + m) m : ℂ) * (m.factorial : ℂ) := by
      intro m d
      have hrev : ∏ i ∈ Finset.range m, (d + (i + 1)) = Nat.ascFactorial (d + 1) m := by
        induction m with
        | zero => simp
        | succ r ihr => rw [Finset.prod_range_succ, ihr, Nat.ascFactorial_succ]; ring
      have heq : Nat.ascFactorial (d + 1) m = Nat.choose (d + m) m * m.factorial := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose, mul_comm]
      have : ∏ i ∈ Finset.range m, (d + (i + 1)) = Nat.choose (d + m) m * m.factorial :=
        hrev.trans heq
      exact_mod_cast this
    have hev := hα d
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, hprod_eval] at hev
    have hfp : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hfq : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hch : (Nat.choose (d + p) p : ℂ) * (Nat.choose (d + q) q : ℂ) =
        ∑ j : Fin (p + q + 1), α j * (Nat.choose (d + j.val) j.val : ℂ) := by
      rw [← hev]; field_simp
    calc (Nat.choose (d + p) p : ℂ) * a ^ d * ((Nat.choose (d + q) q : ℂ) * b ^ d)
        = ((Nat.choose (d + p) p : ℂ) * (Nat.choose (d + q) q : ℂ)) * (a * b) ^ d := by
            rw [mul_pow]; ring
      _ = ∑ j : Fin (p + q + 1), α j * ((Nat.choose (d + j.val) j.val : ℂ) * (a * b) ^ d) := by
            rw [hch, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin (p + q + 1), PowerSeries.coeff d (PowerSeries.C (α j) * geo (a * b) j.val) := by
            refine Finset.sum_congr rfl fun j _ => by rw [PowerSeries.coeff_C_mul, coeff_geo]
  let R : Polynomial ℂ :=
    ∑ j : Fin (p + q + 1), Polynomial.C (α j) *
      (1 - Polynomial.C (a * b) * Polynomial.X) ^ (k - (j.val + 1))
  refine ⟨R, ?_, ?_⟩
  · rw [hlin, Finset.sum_mul]
    have hRcoe : (R : PowerSeries ℂ) = ∑ j : Fin (p + q + 1),
        PowerSeries.C (α j) * (1 - PowerSeries.C (a * b) * PowerSeries.X : PowerSeries ℂ) ^ (k - (j.val + 1)) := by
      change Polynomial.coeToPowerSeries.ringHom R = _
      dsimp only [R]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [map_mul, map_pow, map_sub, map_one]
    rw [hRcoe]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val + 1 ≤ k := by omega
    have hc : PowerSeries.constantCoeff (1 - PowerSeries.C (a * b) * PowerSeries.X : PowerSeries ℂ) ≠ 0 := by simp
    rw [mul_assoc, show (1 - PowerSeries.C (a * b) * PowerSeries.X : PowerSeries ℂ) ^ k =
        (1 - PowerSeries.C (a * b) * PowerSeries.X) ^ (j.val + 1) *
        (1 - PowerSeries.C (a * b) * PowerSeries.X) ^ (k - (j.val + 1)) by
        rw [← pow_add, Nat.add_sub_of_le hj]]
    rw [← mul_assoc (geo (a * b) j.val)]
    have hcan : geo (a * b) j.val * (1 - PowerSeries.C (a * b) * PowerSeries.X) ^ (j.val + 1) = 1 := by
      dsimp only [geo]
      rw [← mul_pow, PowerSeries.inv_mul_cancel _ hc, one_pow]
    rw [hcan, one_mul]
  · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun j _ => ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
    have h1 : (1 - Polynomial.C (a * b) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hpw := Polynomial.natDegree_pow_le (p := 1 - Polynomial.C (a * b) * Polynomial.X) (n := k - (j.val + 1))
    have hml := Nat.mul_le_mul_left (k - (j.val + 1)) h1
    omega

/-- Multiset of all `k`-th roots of unity over `ℂ`, for `k ≥ 1`. -/
private noncomputable def rootsMultiset (k : ℕ) : Finset ℂ :=
  Finset.univ.image (fun t : Fin k => Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (k : ℂ)))

private lemma rootsMultiset_card (k : ℕ) (hk : 0 < k) : (rootsMultiset k).card = k := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [rootsMultiset, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    rw [Complex.exp_eq_exp_iff_exists_int] at hab
    obtain ⟨m, hm⟩ := hab
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hlin : ((a.val : ℂ) - (b.val : ℂ)) / (k : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hm
    have hmul : (a.val : ℂ) - (b.val : ℂ) = (m : ℂ) * (k : ℂ) := (div_eq_iff hkC).mp hlin
    have hZ : (a.val : ℤ) - (b.val : ℤ) = m * (k : ℤ) := by exact_mod_cast hmul
    have ha := a.isLt; have hb := b.isLt
    have hm0 : m = 0 := by nlinarith
    rw [hm0, zero_mul] at hZ
    exact Fin.ext (by omega)

private lemma mem_rootsMultiset_pow {k : ℕ} {ζ : ℂ} (hζ : ζ ∈ rootsMultiset k) : ζ ^ k = 1 := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hζ
  by_cases hk : k = 0
  · subst hk; exact Fin.elim0 t
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [← Complex.exp_nat_mul]
  have heq : (k : ℂ) * (2 * Real.pi * Complex.I * (t.val : ℂ) / (k : ℂ)) = (t.val : ℤ) * (2 * Real.pi * Complex.I) := by
    field_simp; push_cast; ring
  rw [heq, Complex.exp_int_mul_two_pi_mul_I]

/-- Factorization `1 - X^k = ∏_{ζ ∈ μ_k} (1 - ζ X)` over `ℂ`. -/
private lemma one_sub_X_pow_eq_prod (k : ℕ) (hk : 0 < k) :
    (1 - Polynomial.X ^ k : Polynomial ℂ) =
      ∏ ζ ∈ rootsMultiset k, (1 - Polynomial.C ζ * Polynomial.X) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let A : Polynomial ℂ := 1 - Polynomial.X ^ k
  let B : Polynomial ℂ := ∏ ζ ∈ rootsMultiset k, (1 - Polynomial.C ζ * Polynomial.X)
  have hζ_ne0 : ∀ ζ ∈ rootsMultiset k, ζ ≠ 0 := by
    intro ζ hζ hz; have := mem_rootsMultiset_pow hζ; rw [hz, zero_pow hk.ne'] at this; norm_num at this
  have hA_deg : A.natDegree = k := by
    have : Polynomial.degree A = k := by
      dsimp [A]; rw [sub_eq_add_neg, add_comm]
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · simp
      · simp [Polynomial.degree_one, hk]
    exact Polynomial.natDegree_eq_of_degree_eq_some this
  have hB_deg : B.natDegree ≤ k := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have : ∑ ζ ∈ rootsMultiset k, (1 - Polynomial.C ζ * Polynomial.X).natDegree ≤ (rootsMultiset k).card := by
      calc _ ≤ ∑ _ζ ∈ rootsMultiset k, 1 := Finset.sum_le_sum fun ζ _ => by
                refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
                exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        _ = _ := by simp
    rw [rootsMultiset_card k hk] at this; exact this
  -- Compare roots: A - B has degree ≤ k and vanishes at 0 and all k elements of rootsMultiset k!
  have hdiff_deg : (A - B).natDegree ≤ k := (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) hB_deg)
  have h0 : (A - B).eval 0 = 0 := by
    simp [A, B, zero_pow hk.ne', Polynomial.eval_prod]
  have hroots : ∀ ζ ∈ rootsMultiset k, (A - B).eval ζ = 0 := by
    intro ζ hζ
    have hpow : ζ ^ k = 1 := mem_rootsMultiset_pow hζ
    have hA0 : A.eval ζ = 0 := by simp [A, hpow]
    have hinv_mem : ζ⁻¹ ∈ rootsMultiset k := by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hζ
      refine Finset.mem_image.mpr ⟨⟨(k - t.val) % k, Nat.mod_lt _ hk⟩, Finset.mem_univ _, ?_⟩
      rw [← Complex.exp_neg]
      rw [Complex.exp_eq_exp_iff_exists_int]
      by_cases ht0 : t.val = 0
      · refine ⟨0, ?_⟩; simp [ht0]
      · refine ⟨1, ?_⟩
        have hmod : (k - t.val) % k = k - t.val := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]; push_cast [Nat.cast_sub t.isLt.le]; field_simp; ring
    have hB0 : B.eval ζ = 0 := by
      simp only [B, Polynomial.eval_prod]
      refine Finset.prod_eq_zero hinv_mem ?_
      simp [inv_mul_cancel₀ (hζ_ne0 ζ hζ)]
    simp [hA0, hB0]
  have hall : (insert (0 : ℂ) (rootsMultiset k)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem (fun h => hζ_ne0 0 h rfl), rootsMultiset_card k hk]
  have hAB : A - B = 0 := by
    by_contra hne
    have hsub : insert (0 : ℂ) (rootsMultiset k) ⊆ (A - B).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact h0
      · exact hroots x h
    have h1 := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have h2 := Polynomial.card_roots' (A - B)
    rw [hall] at h1; omega
  exact sub_eq_zero.mp hAB

/-- Pairwise composed product: `∏_{ζ ∈ μ_i} ∏_{ξ ∈ μ_j} (1 - ζ ξ X) = (1 - X^{lcm i j})^{gcd i j}`. -/
private lemma composed_roots_prod (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    ∏ ζ ∈ rootsMultiset i, ∏ ξ ∈ rootsMultiset j, (1 - Polynomial.C (ζ * ξ) * Polynomial.X) =
      (1 - Polynomial.X ^ Nat.lcm i j : Polynomial ℂ) ^ Nat.gcd i j := by
  let L := Nat.lcm i j
  let g := Nat.gcd i j
  have hL : 0 < L := Nat.lcm_pos hi hj
  have hg : 0 < g := Nat.gcd_pos_of_pos_left j hi
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hiC : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  have hjC : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hgl : g * L = i * j := Nat.gcd_mul_lcm i j
  let eL : ℕ → ℂ := fun c => Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) / (L : ℂ))
  have hmul_mem : ∀ ζ ∈ rootsMultiset i, ∀ ξ ∈ rootsMultiset j, ζ * ξ ∈ rootsMultiset L := by
    intro ζ hζ ξ hξ
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hζ
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hξ
    have hdi : i ∣ L := Nat.dvd_lcm_left i j
    have hdj : j ∣ L := Nat.dvd_lcm_right i j
    obtain ⟨mi, hmi⟩ := hdi
    obtain ⟨mj, hmj⟩ := hdj
    let c : ℕ := (a.val * mi + b.val * mj) % L
    refine Finset.mem_image.mpr ⟨⟨c, Nat.mod_lt _ hL⟩, Finset.mem_univ _, ?_⟩
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(((a.val * mi + b.val * mj) / L : ℕ) : ℤ), ?_⟩
    have hdiv := Nat.div_add_mod (a.val * mi + b.val * mj) L
    have hsum : (a.val : ℂ) / (i : ℂ) + (b.val : ℂ) / (j : ℂ) =
        ((a.val * mi + b.val * mj : ℕ) : ℂ) / (L : ℂ) := by
      have hmiC : (L : ℂ) = (i : ℂ) * (mi : ℂ) := by exact_mod_cast hmi
      have hmjC : (L : ℂ) = (j : ℂ) * (mj : ℂ) := by exact_mod_cast hmj
      have hmi0 : (mi : ℂ) ≠ 0 := by intro h; rw [h, mul_zero] at hmiC; exact hLC hmiC
      have hmj0 : (mj : ℂ) ≠ 0 := by intro h; rw [h, mul_zero] at hmjC; exact hLC hmjC
      have hij_eq : (i : ℂ) * (mi : ℂ) = (j : ℂ) * (mj : ℂ) := hmiC.symm.trans hmjC
      field_simp [hiC, hjC, hLC]; rw [hmiC]; push_cast
      linear_combination (b.val : ℂ) * (i : ℂ) * hij_eq
    have hq : ((a.val * mi + b.val * mj : ℕ) : ℂ) = (L : ℂ) * (((a.val * mi + b.val * mj) / L : ℕ) : ℂ) + (c : ℂ) := by
      exact_mod_cast hdiv.symm
    have : 2 * Real.pi * Complex.I * (a.val : ℂ) / (i : ℂ) +
        2 * Real.pi * Complex.I * (b.val : ℂ) / (j : ℂ) =
        2 * Real.pi * Complex.I * ((a.val : ℂ) / (i : ℂ) + (b.val : ℂ) / (j : ℂ)) := by ring
    rw [this, hsum, hq]; field_simp [hLC]; rw [Int.cast_neg, Int.cast_natCast]; ring
  rw [← Finset.prod_product', one_sub_X_pow_eq_prod L hL, ← Finset.prod_pow]
  rw [← Finset.prod_fiberwise_of_maps_to (s := rootsMultiset i ×ˢ rootsMultiset j)
    (t := rootsMultiset L) (g := fun p => p.1 * p.2)
    (fun p hp => hmul_mem p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)]
  refine Finset.prod_congr rfl fun ω hω => ?_
  trans (∏ _p ∈ (rootsMultiset i ×ˢ rootsMultiset j).filter (fun p => p.1 * p.2 = ω),
      (1 - Polynomial.C ω * Polynomial.X))
  · exact Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.prod_const]
  congr 1
  -- Show every fiber has cardinality g using the homomorphism ZMod i × ZMod j → ZMod L
  have hdi : i ∣ L := Nat.dvd_lcm_left i j
  have hdj : j ∣ L := Nat.dvd_lcm_right i j
  obtain ⟨mi, hmi⟩ := hdi
  obtain ⟨mj, hmj⟩ := hdj
  have : NeZero i := ⟨hi.ne'⟩
  have : NeZero j := ⟨hj.ne'⟩
  have : NeZero L := ⟨hL.ne'⟩
  let ei : ℕ → ℂ := fun a => Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (i : ℂ))
  let ej : ℕ → ℂ := fun b => Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (j : ℂ))
  let φ : Fin i × Fin j → Fin L := fun p =>
    ⟨(p.1.val * mi + p.2.val * mj) % L, Nat.mod_lt _ hL⟩
  have he_mul : ∀ p : Fin i × Fin j, ei p.1.val * ej p.2.val = eL (φ p).val := by
    intro p
    dsimp only [ei, ej, eL, φ]
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨((p.1.val * mi + p.2.val * mj) / L : ℕ), ?_⟩
    have hdiv := Nat.div_add_mod (p.1.val * mi + p.2.val * mj) L
    have hmiC : (L : ℂ) = (i : ℂ) * (mi : ℂ) := by exact_mod_cast hmi
    have hmjC : (L : ℂ) = (j : ℂ) * (mj : ℂ) := by exact_mod_cast hmj
    have hmi0 : (mi : ℂ) ≠ 0 := by intro h; rw [h, mul_zero] at hmiC; exact hLC hmiC
    have hmj0 : (mj : ℂ) ≠ 0 := by intro h; rw [h, mul_zero] at hmjC; exact hLC hmjC
    have hq : ((p.1.val * mi + p.2.val * mj : ℕ) : ℂ) =
        (L : ℂ) * (((p.1.val * mi + p.2.val * mj) / L : ℕ) : ℂ) +
        (((p.1.val * mi + p.2.val * mj) % L : ℕ) : ℂ) := by exact_mod_cast hdiv.symm
    have hsum : (p.1.val : ℂ) / (i : ℂ) + (p.2.val : ℂ) / (j : ℂ) =
        ((p.1.val * mi + p.2.val * mj : ℕ) : ℂ) / (L : ℂ) := by
      have hij_eq : (i : ℂ) * (mi : ℂ) = (j : ℂ) * (mj : ℂ) := hmiC.symm.trans hmjC
      field_simp [hiC, hjC, hLC]; rw [hmiC]; push_cast
      linear_combination (p.2.val : ℂ) * (i : ℂ) * hij_eq
    have : 2 * Real.pi * Complex.I * (p.1.val : ℂ) / (i : ℂ) +
        2 * Real.pi * Complex.I * (p.2.val : ℂ) / (j : ℂ) =
        2 * Real.pi * Complex.I * ((p.1.val : ℂ) / (i : ℂ) + (p.2.val : ℂ) / (j : ℂ)) := by ring
    rw [this, hsum, hq]; field_simp [hLC]; rw [Int.cast_natCast]; ring
  have hmi_eq : mi = j / g := by
    have : g * (i * mi) = i * j := by rw [← hmi, hgl]
    have : i * (g * mi) = i * j := by linarith
    have h1 : g * mi = j := Nat.eq_of_mul_eq_mul_left hi this
    exact (Nat.div_eq_of_eq_mul_right hg (by linarith)).symm
  have hmj_eq : mj = i / g := by
    have : g * (j * mj) = i * j := by rw [← hmj, hgl]
    have : j * (g * mj) = j * i := by linarith
    have h1 : g * mj = i := Nat.eq_of_mul_eq_mul_left hj this
    exact (Nat.div_eq_of_eq_mul_right hg (by linarith)).symm
  have hcop : Nat.Coprime mi mj := by
    rw [hmi_eq, hmj_eq]; exact (Nat.coprime_div_gcd_div_gcd hg).symm
  -- Fiber size equals card of {(a,b) ∈ Fin i × Fin j | (a*mi + b*mj) % L = c}
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hω
  have hbij : ((rootsMultiset i ×ˢ rootsMultiset j).filter (fun p => p.1 * p.2 = eL c.val)).card =
      (Finset.univ.filter (fun p : Fin i × Fin j => φ p = c)).card := by
    symm
    refine Finset.card_bij (fun p _ => (ei p.1.val, ej p.2.val)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p.1),
         Finset.mem_image_of_mem _ (Finset.mem_univ p.2)⟩, ?_⟩
      rw [he_mul p, hp]
    · intro a _ b _ hab
      exact Prod.ext (exp_root_inj hi (congrArg Prod.fst hab)) (exp_root_inj hj (congrArg Prod.snd hab))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, rootsMultiset, Finset.mem_image,
        Finset.mem_univ, true_and] at hq
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hmulq⟩ := hq
      refine ⟨(a, b), ?_, Prod.ext ha hb⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : eL (φ (a, b)).val = eL c.val := by rw [← he_mul (a, b), show ei a.val = q.1 from ha, show ej b.val = q.2 from hb, hmulq]
      exact exp_root_inj hL this
  rw [hbij]
  -- Count fiber of φ via Bézout: kernel has size g, and φ is surjective!
  let ψ : ZMod i × ZMod j →+ ZMod L :=
    { toFun := fun p => ((p.1.val * mi + p.2.val * mj : ℕ) : ZMod L)
      map_zero' := by simp
      map_add' := fun p q => by
        have h1 : (p.1 + q.1).val ≡ p.1.val + q.1.val [MOD i] := by
          rw [ZMod.val_add]; exact Nat.mod_modEq _ _
        have h2 : (p.2 + q.2).val ≡ p.2.val + q.2.val [MOD j] := by
          rw [ZMod.val_add]; exact Nat.mod_modEq _ _
        have hd1 : (L : ℤ) ∣ ((p.1 + q.1).val : ℤ) * mi - ((p.1.val : ℤ) + q.1.val) * mi := by
          obtain ⟨k, hk⟩ : (i : ℤ) ∣ ((p.1 + q.1).val : ℤ) - ((p.1.val : ℤ) + q.1.val) := by
            exact Int.modEq_iff_dvd.mp (by exact_mod_cast h1.symm)
          refine ⟨k, ?_⟩
          have hLi : (L : ℤ) = (i : ℤ) * (mi : ℤ) := by exact_mod_cast hmi
          rw [hLi, show ((p.1 + q.1).val : ℤ) * mi - ((p.1.val : ℤ) + q.1.val) * mi = (((p.1 + q.1).val : ℤ) - ((p.1.val : ℤ) + q.1.val)) * mi by ring, hk]; ring
        have hd2 : (L : ℤ) ∣ ((p.2 + q.2).val : ℤ) * mj - ((p.2.val : ℤ) + q.2.val) * mj := by
          obtain ⟨k, hk⟩ : (j : ℤ) ∣ ((p.2 + q.2).val : ℤ) - ((p.2.val : ℤ) + q.2.val) := by
            exact Int.modEq_iff_dvd.mp (by exact_mod_cast h2.symm)
          refine ⟨k, ?_⟩
          have hLj : (L : ℤ) = (j : ℤ) * (mj : ℤ) := by exact_mod_cast hmj
          rw [hLj, show ((p.2 + q.2).val : ℤ) * mj - ((p.2.val : ℤ) + q.2.val) * mj = (((p.2 + q.2).val : ℤ) - ((p.2.val : ℤ) + q.2.val)) * mj by ring, hk]; ring
        have hdiff : (L : ℤ) ∣ (((p.1 + q.1).val * mi + (p.2 + q.2).val * mj : ℕ) : ℤ) -
            (((p.1.val * mi + p.2.val * mj) + (q.1.val * mi + q.2.val * mj) : ℕ) : ℤ) := by
          have hd := dvd_add hd1 hd2
          have heq : (((p.1 + q.1).val : ℤ) * mi - ((p.1.val : ℤ) + q.1.val) * mi) +
              (((p.2 + q.2).val : ℤ) * mj - ((p.2.val : ℤ) + q.2.val) * mj) =
              (((p.1 + q.1).val * mi + (p.2 + q.2).val * mj : ℕ) : ℤ) -
              (((p.1.val * mi + p.2.val * mj) + (q.1.val * mi + q.2.val * mj) : ℕ) : ℤ) := by push_cast; ring
          rwa [heq] at hd
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mpr hdiff
        simpa [Nat.cast_add] using this.symm }
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨u, v, huv⟩ := (Int.isCoprime_iff_nat_coprime.mpr hcop : IsCoprime (mi : ℤ) (mj : ℤ))
    let a : ZMod i := (u * (y.val : ℤ) : ℤ)
    let b : ZMod j := (v * (y.val : ℤ) : ℤ)
    refine ⟨(a, b), ?_⟩
    have ha : (L : ℤ) ∣ (a.val : ℤ) * mi - (u * (y.val : ℤ)) * mi := by
      have : (i : ℤ) ∣ (a.val : ℤ) - u * (y.val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp [a]
      obtain ⟨k, hk⟩ := this
      refine ⟨k, ?_⟩
      have hLi : (L : ℤ) = (i : ℤ) * (mi : ℤ) := by exact_mod_cast hmi
      rw [hLi, show (a.val : ℤ) * mi - u * (y.val : ℤ) * mi = ((a.val : ℤ) - u * (y.val : ℤ)) * mi by ring, hk]; ring
    have hb : (L : ℤ) ∣ (b.val : ℤ) * mj - (v * (y.val : ℤ)) * mj := by
      have : (j : ℤ) ∣ (b.val : ℤ) - v * (y.val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp [b]
      obtain ⟨k, hk⟩ := this
      refine ⟨k, ?_⟩
      have hLj : (L : ℤ) = (j : ℤ) * (mj : ℤ) := by exact_mod_cast hmj
      rw [hLj, show (b.val : ℤ) * mj - v * (y.val : ℤ) * mj = ((b.val : ℤ) - v * (y.val : ℤ)) * mj by ring, hk]; ring
    have hsum : (L : ℤ) ∣ ((a.val * mi + b.val * mj : ℕ) : ℤ) - (y.val : ℤ) := by
      have h1 : (u * (y.val : ℤ)) * mi + (v * (y.val : ℤ)) * mj = (y.val : ℤ) := by
        have := congrArg (· * (y.val : ℤ)) huv; linarith only [this]
      have hd := dvd_add ha hb
      have heq : ((a.val : ℤ) * mi - u * (y.val : ℤ) * mi) + ((b.val : ℤ) * mj - v * (y.val : ℤ) * mj) =
          ((a.val * mi + b.val * mj : ℕ) : ℤ) - (y.val : ℤ) := by push_cast; linarith only [h1]
      rwa [heq] at hd
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mpr hsum
    simpa [ψ, ZMod.natCast_zmod_val] using this.symm
  have hcard_ker : Fintype.card ψ.ker = g := by
    have h2 : Fintype.card (ZMod i × ZMod j) = i * j := by simp [ZMod.card]
    have h3 : Nat.card ((ZMod i × ZMod j) ⧸ ψ.ker) = L := by
      have e := QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj
      rw [Nat.card_congr e.toEquiv]; simp [Nat.card_eq_fintype_card, ZMod.card]
    have h4 : Nat.card ψ.ker = Fintype.card ψ.ker := Nat.card_eq_fintype_card
    have h5 : Nat.card (ZMod i × ZMod j) = L * Fintype.card ψ.ker := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker, h3, h4]
    rw [Nat.card_eq_fintype_card, h2] at h5
    have : L * Fintype.card ψ.ker = L * g := by linarith [hgl]
    exact Nat.eq_of_mul_eq_mul_left hL this
  have hfib_eq : (Finset.univ.filter (fun p : Fin i × Fin j => φ p = c)).card =
      (Finset.univ.filter (fun p : ZMod i × ZMod j => ψ p = (c.val : ZMod L))).card := by
    refine Finset.card_bij (fun p _ => ((p.1.val : ZMod i), (p.2.val : ZMod j))) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hv1 : (p.1.val : ZMod i).val = p.1.val := ZMod.val_natCast_of_lt p.1.isLt
      have hv2 : (p.2.val : ZMod j).val = p.2.val := ZMod.val_natCast_of_lt p.2.isLt
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hv1, hv2]
      have : (p.1.val * mi + p.2.val * mj) % L = c.val := congrArg Fin.val hp
      rw [← this, ZMod.natCast_mod]
    · intro a _ b _ heq
      have h1 : (a.1.val : ZMod i) = (b.1.val : ZMod i) := congrArg Prod.fst heq
      have h2 : (a.2.val : ZMod j) = (b.2.val : ZMod j) := congrArg Prod.snd heq
      have e1 : a.1.val = b.1.val := by
        simpa [ZMod.val_natCast_of_lt a.1.isLt, ZMod.val_natCast_of_lt b.1.isLt] using congrArg ZMod.val h1
      have e2 : a.2.val = b.2.val := by
        simpa [ZMod.val_natCast_of_lt a.2.isLt, ZMod.val_natCast_of_lt b.2.isLt] using congrArg ZMod.val h2
      exact Prod.ext (Fin.ext e1) (Fin.ext e2)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(⟨p.1.val, ZMod.val_lt p.1⟩, ⟨p.2.val, ZMod.val_lt p.2⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
        ext; dsimp
        have hval := congrArg ZMod.val hp
        simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.val_natCast] at hval
        exact hval.trans (Nat.mod_eq_of_lt c.isLt)
      · ext <;> simp
  rw [hfib_eq]
  obtain ⟨p₀, hp₀⟩ := hψ_surj (c.val : ZMod L)
  have hshift : (Finset.univ.filter (fun p : ZMod i × ZMod j => ψ p = (c.val : ZMod L))).card =
      Fintype.card ψ.ker := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun p => ⟨p.1 - p₀, by rw [AddMonoidHom.mem_ker, map_sub, p.2, hp₀, sub_self]⟩
        invFun := fun k => ⟨k.1 + p₀, by rw [map_add, AddMonoidHom.mem_ker.mp k.2, zero_add, hp₀]⟩
        left_inv := fun p => Subtype.ext (by simp)
        right_inv := fun k => Subtype.ext (by simp) }
  rw [hshift, hcard_ker]

private lemma partitions_zero (k : ℕ) : partitions k 0 = 1 := by
  induction k with
  | zero => simp [partitions]
  | succ k ih => simp [partitions, ih]

/-- `PowerSeries.coeff d (F n) = partitions n d`. -/
private lemma coeff_F (n d : ℕ) : PowerSeries.coeff d (F n) = (partitions n d : ℂ) := by
  induction n generalizing d with
  | zero =>
    simp only [F, Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    cases d with | zero => simp [partitions_zero] | succ d => simp [partitions]
  | succ n ih =>
    have hsplit : F (n + 1) = F n * (1 - PowerSeries.X ^ (n + 1))⁻¹ := by
      simp [F, Finset.prod_range_succ]
    have hc : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℂ) ≠ 0 := by
      simp [zero_pow (Nat.succ_ne_zero n)]
    have hrec : F (n + 1) * (1 - PowerSeries.X ^ (n + 1)) = F n := by
      rw [hsplit, mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one]
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      have hc := congrArg (PowerSeries.coeff d) hrec
      rw [mul_sub, mul_one, map_sub, ih d] at hc
      have hterm : PowerSeries.coeff d (F (n + 1) * PowerSeries.X ^ (n + 1)) =
          if n + 1 ≤ d then PowerSeries.coeff (d - (n + 1)) (F (n + 1)) else 0 := by
        rw [mul_comm, PowerSeries.coeff_X_pow_mul']
      rw [hterm] at hc
      rw [partitions]
      by_cases hle : n + 1 ≤ d
      · simp only [hle, if_true] at hc ⊢
        rw [ihd (d - (n + 1)) (by omega)] at hc
        push_cast at hc ⊢; linear_combination hc
      · simp only [hle, if_false, sub_zero] at hc ⊢
        exact hc

/-- Rationality and denominator formula for `hadamard (F n) (F m)`. -/
private lemma rationality_and_den (n m : ℕ) :
    ∃ P : Polynomial ℂ,
      hadamard (F n) (F m) * (Q n m : PowerSeries ℂ) = (P : PowerSeries ℂ) ∧
      (0 < n → 0 < m → P.natDegree < (Q n m).natDegree) := by
  by_cases hn : n = 0
  · subst hn
    have hQ : Q 0 m = 1 := by simp [Q]
    refine ⟨1, ?_, fun h _ => (Nat.lt_irrefl 0 h).elim⟩
    ext d
    rw [hQ]; simp only [Polynomial.coe_one, mul_one, hadamard, PowerSeries.coeff_mk, coeff_F]
    cases d with | zero => simp [partitions_zero] | succ d => simp [partitions]
  by_cases hm : m = 0
  · subst hm
    have hQ : Q n 0 = 1 := by simp [Q]
    refine ⟨1, ?_, fun _ h => (Nat.lt_irrefl 0 h).elim⟩
    ext d
    rw [hQ]; simp only [Polynomial.coe_one, mul_one, hadamard, PowerSeries.coeff_mk, coeff_F]
    cases d with | zero => simp [partitions_zero] | succ d => simp [partitions]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  let S₁ : Multiset ℂ := (Finset.range n).val.bind (fun i => (rootsMultiset (i + 1)).val)
  let S₂ : Multiset ℂ := (Finset.range m).val.bind (fun j => (rootsMultiset (j + 1)).val)
  have hS₁_ne : S₁ ≠ 0 := by
    intro hz
    have hmem : (1 : ℂ) ∈ S₁ := by
      rw [Multiset.mem_bind]
      exact ⟨0, Finset.mem_val.mpr (Finset.mem_range.mpr hn_pos), Finset.mem_val.mpr (Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos 0⟩, Finset.mem_univ _, by simp⟩)⟩
    simp [hz] at hmem
  have hS₂_ne : S₂ ≠ 0 := by
    intro hz
    have hmem : (1 : ℂ) ∈ S₂ := by
      rw [Multiset.mem_bind]
      exact ⟨0, Finset.mem_val.mpr (Finset.mem_range.mpr hm_pos), Finset.mem_val.mpr (Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos 0⟩, Finset.mem_univ _, by simp⟩)⟩
    simp [hz] at hmem
  have hF_eq : ∀ k : ℕ, F k =
      (((Finset.range k).val.bind (fun i => (rootsMultiset (i + 1)).val)).map
        fun a => (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹).prod := by
    intro k
    rw [Multiset.map_bind, Multiset.prod_bind]
    dsimp only [F]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hfac : (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℂ) =
        ∏ a ∈ rootsMultiset (i + 1), (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ) := by
      have h := congrArg Polynomial.coeToPowerSeries.ringHom (one_sub_X_pow_eq_prod (i + 1) (Nat.succ_pos i))
      rw [map_sub, map_one, map_pow, map_prod] at h
      simpa [map_sub, map_one, map_mul] using h
    rw [hfac]
    have hprod_inv : ∀ s : Finset ℂ,
        (∏ a ∈ s, (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ))⁻¹ =
        ∏ a ∈ s, (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)⁻¹ := by
      intro s
      have hc : ∀ a : ℂ, PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ) ≠ 0 :=
        fun a => by simp
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ← ih]
        exact ps_inv_mul_eq _ _ (hc a) (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun x _ => hc x)
    exact hprod_inv _
  have hQ_eq : Q n m =
      ((S₁.bind fun a => S₂.map fun b => (1 - Polynomial.C (a * b) * Polynomial.X))).prod := by
    rw [Multiset.prod_bind]
    simp only [S₁, S₂, Multiset.map_bind, Multiset.prod_bind]
    dsimp only [Q]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsw : ∏ j ∈ Finset.range m,
        ∏ x ∈ rootsMultiset (i + 1), ∏ y ∈ rootsMultiset (j + 1), (1 - Polynomial.C (x * y) * Polynomial.X) =
        ∏ x ∈ rootsMultiset (i + 1), ∏ j ∈ Finset.range m,
        ∏ y ∈ rootsMultiset (j + 1), (1 - Polynomial.C (x * y) * Polynomial.X) := Finset.prod_comm
    calc ∏ j ∈ Finset.range m, (1 - Polynomial.X ^ Nat.lcm (i + 1) (j + 1)) ^ Nat.gcd (i + 1) (j + 1)
        = ∏ j ∈ Finset.range m, ∏ x ∈ rootsMultiset (i + 1), ∏ y ∈ rootsMultiset (j + 1),
            (1 - Polynomial.C (x * y) * Polynomial.X) :=
            Finset.prod_congr rfl fun j _ => (composed_roots_prod (i + 1) (j + 1) (Nat.succ_pos i) (Nat.succ_pos j)).symm
      _ = _ := hsw
  have hmem_Q : ∀ a ∈ S₁, ∀ b ∈ S₂, ∀ p < S₁.count a, ∀ q < S₂.count b,
      ∃ R : Polynomial ℂ, Q n m = (1 - Polynomial.C (a * b) * Polynomial.X) ^ (p + q + 1) * R := by
    intro a ha b hb p hp q hq
    let T : Multiset ℂ := S₁.bind fun x => S₂.map fun y => x * y
    have hQT : Q n m = (T.map fun c => 1 - Polynomial.C c * Polynomial.X).prod := by
      rw [hQ_eq]; simp [T, Multiset.map_bind, Multiset.prod_bind]
    have hcnt : p + q + 1 ≤ T.count (a * b) := by
      have h1 : S₁.count a * S₂.count b ≤ T.count (a * b) := by
        dsimp only [T]
        have hrep : Multiset.replicate (S₁.count a) a ≤ S₁ := Multiset.le_count_iff_replicate_le.mp le_rfl
        have hle1 : (Multiset.replicate (S₁.count a) a).map (fun x => (S₂.map fun y => x * y).count (a * b)) ≤
            S₁.map (fun x => (S₂.map fun y => x * y).count (a * b)) := Multiset.map_le_map hrep
        obtain ⟨R1, hR1⟩ := Multiset.le_iff_exists_add.mp hle1
        have hsum_le : ((Multiset.replicate (S₁.count a) a).map (fun x => (S₂.map fun y => x * y).count (a * b))).sum ≤
            (S₁.map (fun x => (S₂.map fun y => x * y).count (a * b))).sum := by
          rw [hR1, Multiset.sum_add]; exact Nat.le_add_right _ _
        have hinner : S₂.count b ≤ (S₂.map fun y => a * y).count (a * b) := by
          have hrep2 : Multiset.replicate (S₂.count b) b ≤ S₂ := Multiset.le_count_iff_replicate_le.mp le_rfl
          have hle2 := Multiset.count_le_of_le (a * b) (Multiset.map_le_map (f := fun y => a * y) hrep2)
          simpa using hle2
        calc S₁.count a * S₂.count b
            ≤ S₁.count a * (S₂.map fun y => a * y).count (a * b) := Nat.mul_le_mul_left _ hinner
          _ = ((Multiset.replicate (S₁.count a) a).map (fun x => (S₂.map fun y => x * y).count (a * b))).sum := by
                simp [Multiset.map_replicate]
          _ ≤ (S₁.map (fun x => (S₂.map fun y => x * y).count (a * b))).sum := hsum_le
          _ = (S₁.bind fun x => S₂.map fun y => x * y).count (a * b) := Multiset.count_bind.symm
      have h2 : p + q + 1 ≤ (p + 1) * (q + 1) := by nlinarith
      exact h2.trans ((Nat.mul_le_mul hp hq).trans h1)
    let U : Multiset ℂ := T - Multiset.replicate (p + q + 1) (a * b)
    have hTU : T = Multiset.replicate (p + q + 1) (a * b) + U := by
      have : Multiset.replicate (p + q + 1) (a * b) ≤ T :=
        Multiset.le_count_iff_replicate_le.mp hcnt
      exact (add_tsub_cancel_of_le this).symm
    refine ⟨(U.map fun c => 1 - Polynomial.C c * Polynomial.X).prod, ?_⟩
    rw [hQT, hTU, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
  -- Prove for any f ∈ inSpan S₁ and g ∈ inSpan S₂!
  have hgen : ∀ f, inSpan S₁ f → ∀ g, inSpan S₂ g →
      ∃ P : Polynomial ℂ, hadamard f g * (Q n m : PowerSeries ℂ) = (P : PowerSeries ℂ) ∧
        P.natDegree < (Q n m).natDegree := by
    have hQ_ne0 : Q n m ≠ 0 := by
      intro hz
      have h0 : (Q n m).eval 0 = 1 := by
        simp [Q, Polynomial.eval_prod, zero_pow (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _)).ne']
      rw [hz] at h0; simp at h0
    have hadd_hd_l : ∀ x y g, hadamard (x + y) g = hadamard x g + hadamard y g := fun x y g => by
      ext d; simp [hadamard, add_mul]
    have hsmul_hd_l : ∀ (c : ℂ) x g, hadamard (c • x) g = c • hadamard x g := fun c x g => by
      ext d; simp [hadamard, PowerSeries.smul_eq_C_mul, mul_assoc]
    have hadd_hd_r : ∀ x y z, hadamard x (y + z) = hadamard x y + hadamard x z := fun x y z => by
      ext d; simp [hadamard, mul_add]
    have hsmul_hd_r : ∀ (c : ℂ) x y, hadamard x (c • y) = c • hadamard x y := fun c x y => by
      ext d; simp [hadamard, PowerSeries.smul_eq_C_mul]; ring
    have hQ_pos : 0 < (Q n m).natDegree := by
      have hsum : (Q n m).natDegree =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, Nat.gcd (i + 1) (j + 1) * Nat.lcm (i + 1) (j + 1) := by
        dsimp only [Q]
        rw [Polynomial.natDegree_prod]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.natDegree_prod]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hLpos := Nat.lcm_pos (Nat.succ_pos i) (Nat.succ_pos j)
            rw [Polynomial.natDegree_pow]
            have : (1 - Polynomial.X ^ Nat.lcm (i + 1) (j + 1) : Polynomial ℂ).natDegree =
                Nat.lcm (i + 1) (j + 1) := by
              refine Polynomial.natDegree_eq_of_degree_eq_some ?_
              rw [sub_eq_add_neg, add_comm, Polynomial.degree_add_eq_left_of_degree_lt]
              · simp
              · simp [hLpos]
            rw [this]
          · intro j _; exact pow_ne_zero _ (fun hz => by
              have := congrArg (Polynomial.eval 0) hz
              simp [zero_pow (Nat.lcm_pos (Nat.succ_pos i) (Nat.succ_pos j)).ne'] at this)
        · intro i _; exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (fun hz => by
            have := congrArg (Polynomial.eval 0) hz
            simp [zero_pow (Nat.lcm_pos (Nat.succ_pos i) (Nat.succ_pos j)).ne'] at this)
      rw [hsum]
      calc 0 < Nat.gcd 1 1 * Nat.lcm 1 1 := by decide
        _ ≤ ∑ j ∈ Finset.range m, Nat.gcd 1 (j + 1) * Nat.lcm 1 (j + 1) :=
            Finset.single_le_sum (f := fun j => Nat.gcd 1 (j + 1) * Nat.lcm 1 (j + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hm_pos)
        _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range m, Nat.gcd (i + 1) (j + 1) * Nat.lcm (i + 1) (j + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn_pos)
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨a, ha, p, hp, rfl⟩ g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨b, hb, q, hq, rfl⟩
        obtain ⟨R, hQR⟩ := hmem_Q a ha b hb p hp q hq
        obtain ⟨P₀, hP₀, hP₀_deg⟩ := hadamard_geo_mul_poly a b p q (p + q + 1) le_rfl
        have hR_ne0 : R ≠ 0 := fun hz => by rw [hz, mul_zero] at hQR; exact hQ_ne0 hQR
        have hdeg_sum : (Q n m).natDegree = (p + q + 1) + R.natDegree := by
          rw [hQR, Polynomial.natDegree_mul (pow_ne_zero _ (fun hz => by
            have := congrArg (Polynomial.eval 0) hz; simp at this)) hR_ne0,
            Polynomial.natDegree_pow]
          have hlin_d : (1 - Polynomial.C (a * b) * Polynomial.X : Polynomial ℂ).natDegree = 1 := by
            have hab0 : a * b ≠ 0 := by
              have ha0 : a ≠ 0 := by
                simp only [S₁, Multiset.mem_bind, Finset.mem_val, Finset.mem_range] at ha
                obtain ⟨i, _, hi⟩ := ha
                intro hz; have := mem_rootsMultiset_pow hi; rw [hz, zero_pow (Nat.succ_ne_zero i)] at this; norm_num at this
              have hb0 : b ≠ 0 := by
                simp only [S₂, Multiset.mem_bind, Finset.mem_val, Finset.mem_range] at hb
                obtain ⟨j, _, hj⟩ := hb
                intro hz; have := mem_rootsMultiset_pow hj; rw [hz, zero_pow (Nat.succ_ne_zero j)] at this; norm_num at this
              exact mul_ne_zero ha0 hb0
            refine Polynomial.natDegree_eq_of_degree_eq_some ?_
            rw [sub_eq_add_neg, add_comm, Polynomial.degree_add_eq_left_of_degree_lt]
            · rw [Polynomial.degree_neg, Polynomial.degree_C_mul_X hab0]; rfl
            · rw [Polynomial.degree_neg, Polynomial.degree_C_mul_X hab0]; exact Polynomial.degree_one_le.trans_lt (by decide)
          rw [hlin_d, mul_one]
        refine ⟨P₀ * R, ?_, ?_⟩
        · have hP₀' : hadamard (geo a p) (geo b q) *
              (((1 - Polynomial.C (a * b) * Polynomial.X) ^ (p + q + 1) : Polynomial ℂ) : PowerSeries ℂ) =
              (P₀ : PowerSeries ℂ) := by
            simpa [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
              Polynomial.coe_X, Polynomial.coe_one] using hP₀
          rw [hQR, Polynomial.coe_mul, ← mul_assoc, hP₀', Polynomial.coe_mul]
        · rw [hdeg_sum]
          refine (Polynomial.natDegree_mul_le).trans_lt ?_
          omega
      · exact ⟨0, by
          have hz : hadamard (geo a p) 0 = 0 := by ext d; simp [hadamard]
          simp [hz], by simpa using hQ_pos⟩
      · intro x y _ _ hx hy
        obtain ⟨Px, hPx, hdx⟩ := hx; obtain ⟨Py, hPy, hdy⟩ := hy
        refine ⟨Px + Py, ?_, (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hdx hdy)⟩
        rw [hadd_hd_r, add_mul, hPx, hPy, Polynomial.coe_add]
      · intro c x _ hx
        obtain ⟨Px, hPx, hdx⟩ := hx
        refine ⟨Polynomial.C c * Px, ?_, (Polynomial.natDegree_C_mul_le _ _).trans_lt hdx⟩
        rw [hsmul_hd_r, PowerSeries.smul_eq_C_mul, mul_assoc, hPx, Polynomial.coe_mul, Polynomial.coe_C]
    · intro g _; exact ⟨0, by
        have hz : hadamard 0 g = 0 := by ext d; simp [hadamard]
        simp [hz], by simpa using hQ_pos⟩
    · intro x y _ _ hx hy g hg
      obtain ⟨Px, hPx, hdx⟩ := hx g hg; obtain ⟨Py, hPy, hdy⟩ := hy g hg
      refine ⟨Px + Py, ?_, (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hdx hdy)⟩
      rw [hadd_hd_l, add_mul, hPx, hPy, Polynomial.coe_add]
    · intro c x _ hx g hg
      obtain ⟨Px, hPx, hdx⟩ := hx g hg
      refine ⟨Polynomial.C c * Px, ?_, (Polynomial.natDegree_C_mul_le _ _).trans_lt hdx⟩
      rw [hsmul_hd_l, PowerSeries.smul_eq_C_mul, mul_assoc, hPx, Polynomial.coe_mul, Polynomial.coe_C]
  obtain ⟨P, hP, hdeg⟩ := hgen (F n) (by rw [hF_eq n]; exact prod_inv_mem_inSpan S₁ hS₁_ne)
    (F m) (by rw [hF_eq m]; exact prod_inv_mem_inSpan S₂ hS₂_ne)
  exact ⟨P, hP, fun _ _ => hdeg⟩

end OMA.P_mo_224014_c2

open OMA.P_mo_224014_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_224014_c2.main := by
  intro n m
  refine ⟨fun d => by simp [hadamard, coeff_F], rationality_and_den n m, ?_⟩
  intro hm r hr0 hr1
  have hrC0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hprod_eq : (∏ j ∈ Finset.range m, (z ^ (j + 1) - (r : ℂ) ^ (j + 1))) =
        z ^ D m * den m ((r : ℂ) / z) := by
      dsimp only [D, den]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hz)]
    have hzD : z ^ D m = z * z ^ (D m - 1) := by
      have hpos : 1 ≤ D m := by
        dsimp only [D]
        calc 1 ≤ 0 + 1 := le_rfl
          _ ≤ ∑ j ∈ Finset.range m, (j + 1) :=
              Finset.single_le_sum (f := fun j => j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hm)
      conv_lhs => rw [show D m = (D m - 1) + 1 by omega, pow_succ']
    dsimp only [cleared]
    rw [hprod_eq]
    have hden_ne_left : z * den n ((r : ℂ) * z) * den m ((r : ℂ) / z) ≠ 0 ∨
        z * den n ((r : ℂ) * z) * den m ((r : ℂ) / z) = 0 := ne_or_eq _ 0
    rcases hden_ne_left with hne | heq0
    · have hd1 : den n ((r : ℂ) * z) ≠ 0 := fun h => hne (by simp [h])
      have hd2 : den m ((r : ℂ) / z) ≠ 0 := fun h => hne (by simp [h])
      rw [hzD]; field_simp
    · rcases mul_eq_zero.mp heq0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h | h
        · exact (hz h).elim
        · simp [h]
      · simp [h2]
  · dsimp only [cleared, den]
    simp only [mul_zero, zero_pow (Nat.succ_ne_zero _), sub_zero, Finset.prod_const_one, one_mul,
      zero_sub]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (pow_ne_zero _ hrC0)
  · intro z
    dsimp only [cleared, den]
    rw [mul_eq_zero, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
    constructor
    · rintro (⟨i, hi, hzi⟩ | ⟨j, hj, hzj⟩)
      · right
        have hi' : i < n := Finset.mem_range.mp hi
        have hpow : ((r : ℂ) * z) ^ (i + 1) = 1 := (sub_eq_zero.mp hzi).symm
        refine ⟨i, hi', (r : ℂ) * z, hpow, by field_simp, ?_⟩
        have hnorm : ‖(r : ℂ) * z‖ = 1 := by
          have : ‖(r : ℂ) * z‖ ^ (i + 1) = 1 := by rw [← norm_pow, hpow, norm_one]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hp := pow_lt_one₀ (norm_nonneg _) hlt (Nat.succ_ne_zero i); rw [Nat.succ_eq_add_one] at hp; linarith
          · have hp := one_lt_pow₀ hgt (Nat.succ_ne_zero i); rw [Nat.succ_eq_add_one] at hp; linarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hnorm
        rw [eq_div_iff hr0.ne']; linarith
      · left
        have hj' : j < m := Finset.mem_range.mp hj
        have hpow : z ^ (j + 1) = (r : ℂ) ^ (j + 1) := sub_eq_zero.mp hzj
        refine ⟨j, hj', z / (r : ℂ), by rw [div_pow, hpow, div_self (pow_ne_zero _ hrC0)],
          by field_simp, ?_⟩
        have hnorm : ‖z / (r : ℂ)‖ = 1 := by
          have : ‖z / (r : ℂ)‖ ^ (j + 1) = 1 := by
            rw [← norm_pow, div_pow, hpow, div_self (pow_ne_zero _ hrC0), norm_one]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hp := pow_lt_one₀ (norm_nonneg _) hlt (Nat.succ_ne_zero j); rw [Nat.succ_eq_add_one] at hp; linarith
          · have hp := one_lt_pow₀ hgt (Nat.succ_ne_zero j); rw [Nat.succ_eq_add_one] at hp; linarith
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_eq_one_iff_eq hr0.ne'] at hnorm
        exact hnorm
    · rintro (⟨j, hj, ζ, hζ, rfl, _⟩ | ⟨i, hi, ζ, hζ, rfl, _⟩)
      · right
        exact ⟨j, Finset.mem_range.mpr hj, by rw [mul_pow, hζ, mul_one, sub_self]⟩
      · left
        exact ⟨i, Finset.mem_range.mpr hi, by rw [mul_div_cancel₀ _ hrC0, hζ, sub_self]⟩
