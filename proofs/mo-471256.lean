import OMAStatements.S_mo_471256
import Mathlib

namespace OMA_Helpers
open MvPolynomial MeasureTheory ProbabilityTheory OMA.S_mo_471256
variable {ι : Type} [Fintype ι]

noncomputable def D : (ι → ℝ) →ₗ[ℝ] Derivation ℝ (MvPolynomial ι ℝ) (MvPolynomial ι ℝ) :=
  Fintype.linearCombination ℝ pderiv

lemma D_apply (v : ι → ℝ) (p : MvPolynomial ι ℝ) : D v p = ∑ j, v j • pderiv j p := by
  rw [D, Fintype.linearCombination_apply, ← Derivation.coeFnAddMonoidHom_apply, map_sum,
    Finset.sum_apply]
  rfl

lemma lap_apply (G : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) :
    laplace G p = ∑ i, ∑ j, G i j • pderiv i (pderiv j p) := by
  simp [laplace, LinearMap.sum_apply]

lemma pd_comm (i j : ι) (p : MvPolynomial ι ℝ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [Pi.single_apply, apply_ite (pderiv _), hp]; ring

lemma D_lap (G : Matrix ι ι ℝ) (v : ι → ℝ) (p : MvPolynomial ι ℝ) :
    D v (laplace G p) = laplace G (D v p) := by
  have h : ∀ k, pderiv k (laplace G p) = laplace G (pderiv k p) := fun k => by
    simp only [lap_apply, map_sum, Derivation.map_smul, pd_comm k]
  simp only [D_apply, map_sum, map_smul, h]

lemma lap_X (G : Matrix ι ι ℝ) (hG : G.IsSymm) (k : ι) (p : MvPolynomial ι ℝ) :
    laplace G (X k * p) = X k * laplace G p + (2 : ℝ) • D (G k) p := by
  classical
  have e : D (G k) p = ∑ i, G i k • pderiv i p := by simp only [D_apply, hG.apply]
  rw [two_smul]
  nth_rw 2 [e]
  rw [D_apply]
  simp [lap_apply, Pi.single_apply, apply_ite (pderiv _), Finset.sum_ite_irrel,
    Finset.sum_add_distrib, Finset.mul_sum]
  abel

lemma pow_X (G : Matrix ι ι ℝ) (hG : G.IsSymm) (k : ι) (p : MvPolynomial ι ℝ) (n : ℕ) :
    (laplace G ^ (n+1)) (X k * p) =
      X k * (laplace G ^ (n+1)) p + (2 * (n+1) : ℝ) • D (G k) ((laplace G ^ n) p) := by
  induction n with
  | zero => simp [lap_X G hG]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_add, lap_X G hG, map_smul, ← D_lap]
    simp only [pow_succ', Module.End.mul_apply]
    push_cast
    module

lemma pow_C (G : Matrix ι ι ℝ) (a : ℝ) {n : ℕ} (hn : n ≠ 0) : (laplace G ^ n) (C a) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [pow_succ, lap_apply]

lemma nil (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p : MvPolynomial ι ℝ) :
    ∀ᶠ n in Filter.atTop, (laplace G ^ n) p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact (Filter.eventually_ne_atTop 0).mono fun n => pow_C G a
  | add p q hp hq => filter_upwards [hp, hq] with n h h' using by simp [h, h']
  | mul_X p k hp =>
    rw [← Filter.map_add_atTop_eq_nat 1, Filter.eventually_map]
    filter_upwards [hp, (Filter.tendsto_add_atTop_nat 1).eventually hp] with n h h'
    rw [mul_comm, pow_X G hG, h, h']
    simp

lemma heat_eq (s : ℝ) (G : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) (N : ℕ)
    (hN : ∀ n ≥ N, (laplace G ^ n) p = 0) :
    heat s G p = ∑ n ∈ Finset.range N, (s ^ n / n.factorial) • (laplace G ^ n) p :=
  finsum_eq_sum_of_support_subset _ fun n hn =>
    Finset.mem_range.2 <| lt_of_not_ge fun h => hn <| by simp [hN n h]

lemma fin (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p : MvPolynomial ι ℝ) :
    Function.HasFiniteSupport fun n => (s ^ n / n.factorial) • (laplace G ^ n) p := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (nil G hG p)
  exact (Set.finite_Iio N).subset fun n hn => Set.mem_Iio.2 <| lt_of_not_ge fun h => hn (by simp [hN n h])

lemma heat_add (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p q : MvPolynomial ι ℝ) :
    heat s G (p + q) = heat s G p + heat s G q := by
  simp only [heat, map_add, smul_add, finsum_add_distrib (fin s G hG p) (fin s G hG q)]

lemma heat_smul (s : ℝ) (G : Matrix ι ι ℝ) (c : ℝ) (p : MvPolynomial ι ℝ) :
    heat s G (c • p) = c • heat s G p := by
  simp only [heat, map_smul, smul_finsum, smul_comm c]

noncomputable def heatL (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) :
    MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  { toFun := heat s G, map_add' := heat_add s G hG, map_smul' := heat_smul s G }

lemma heatL_apply (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p : MvPolynomial ι ℝ) :
    heatL s G hG p = heat s G p := rfl

lemma heat_zero (G : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) : heat 0 G p = p :=
  (finsum_eq_single _ 0 fun n hn => by simp [zero_pow hn]).trans (by simp)

lemma heat_C (s : ℝ) (G : Matrix ι ι ℝ) (a : ℝ) : heat s G (C a) = C a :=
  (finsum_eq_single _ 0 fun n hn => by rw [pow_C G a hn, smul_zero]).trans (by simp)

lemma D_heat (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (v : ι → ℝ) (p : MvPolynomial ι ℝ) :
    D v (heat s G p) = heat s G (D v p) := by
  have h : ∀ n, D v ((laplace G ^ n) p) = (laplace G ^ n) (D v p) := fun n => by
    simpa only [Module.End.coe_pow] using Function.Commute.iterate_right (D_lap G v) n p
  simp only [heat, map_finsum (D v) (fin s G hG p), Derivation.map_smul, h]

lemma heat_X (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (k : ι) (p : MvPolynomial ι ℝ) :
    heat s G (X k * p) = X k * heat s G p + (2 * s) • D (G k) (heat s G p) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((nil G hG p).and (nil G hG (X k * p)))
  have e : ∀ n : ℕ, (s ^ (n+1) / (n+1).factorial) • (laplace G ^ (n+1)) (X k * p) =
      X k * ((s ^ (n+1) / (n+1).factorial) • (laplace G ^ (n+1)) p)
        + (2 * s) • D (G k) ((s ^ n / n.factorial) • (laplace G ^ n) p) := fun n => by
    rw [pow_X G hG, smul_add, mul_smul_comm, Derivation.map_smul, smul_smul, smul_smul,
      Nat.factorial_succ]
    congr 2
    push_cast
    field_simp
    ring
  conv_rhs => arg 2; rw [heat_eq s G p N fun n hn => (hN n hn).1]
  rw [heat_eq s G p (N+1) fun n hn => (hN n (by omega)).1,
    heat_eq s G (X k * p) (N+1) fun n hn => (hN n (by omega)).2]
  simp only [Finset.sum_range_succ', e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.smul_sum,
    ← map_sum]
  simp [mul_add, add_right_comm]

lemma heat_heat (s t u : ℝ) (G G' H : Matrix ι ι ℝ) (hG : G.IsSymm) (hG' : G'.IsSymm)
    (hH : H.IsSymm) (h : s • G + t • G' = u • H) (p : MvPolynomial ι ℝ) :
    heat s G (heat t G' p) = heat u H p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [heat_C]
  | add p q hp hq => rw [heat_add _ _ hG', heat_add _ _ hG, hp, hq, heat_add _ _ hH]
  | mul_X p k hp =>
    rw [mul_comm, heat_X _ _ hG', heat_add _ _ hG, heat_X _ _ hG, heat_smul, ← D_heat _ _ hG, hp,
      heat_X _ _ hH, add_assoc]
    have e : s • G k + t • G' k = u • H k := congrFun h k
    simp only [mul_smul, ← smul_add, ← Derivation.smul_apply, ← Derivation.add_apply,
      ← map_smul D, ← map_add D, e]

lemma heat_inv {s t : ℝ} {G : Matrix ι ι ℝ} {p : MvPolynomial ι ℝ} (hG : G.IsSymm) (h : s + t = 0) :
    heat s G (heat t G p) = p := by
  rw [heat_heat s t 0 G G G hG hG hG (by rw [← add_smul, h]), heat_zero]

lemma exists_vec (q : MvPolynomial ι ℝ) :
    ∃ U : ι → MvPolynomial ι ℝ, q = C (constantCoeff q) + ∑ i, X i * U i := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨⟨U, hU⟩, V, hV⟩ := And.intro hp hq
    exact ⟨U + V, by simp [mul_add, Finset.sum_add_distrib]; linear_combination hU + hV⟩
  | mul_X p k hp => exact ⟨Pi.single k p, by simp [Pi.single_apply, mul_comm]⟩

lemma wick_bv (G : Matrix ι ι ℝ) (hG : G.IsSymm) (V : ι → MvPolynomial ι ℝ) :
    wick G (∑ i, X i * V i) = bv G fun i => wick G (V i) := by
  unfold wick bv
  rw [← heatL_apply _ G hG, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heatL_apply, heat_X _ _ hG, D_apply]
  norm_num [sub_eq_add_neg]

lemma class_iff (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p : MvPolynomial ι ℝ) (c : ℝ) :
    (∃ V, p = C c + bv G V) ↔ c = classOf G p := by
  constructor
  · rintro ⟨V, rfl⟩
    have h1 : bv G V = wick G (∑ i, X i * heat (1/2) G (V i)) := by
      rw [wick_bv G hG]; congr 1; funext i; exact (heat_inv hG (by norm_num)).symm
    have h2 : heat (1/2) G (bv G V) = ∑ i, X i * heat (1/2) G (V i) := by
      rw [h1]; exact heat_inv hG (by norm_num)
    rw [classOf, heat_add _ _ hG, heat_C, h2]
    simp
  · rintro rfl
    obtain ⟨U, hU⟩ := exists_vec (heat (1/2) G p)
    refine ⟨fun i => wick G (U i), ?_⟩
    rw [← wick_bv G hG, classOf, wick, ← heat_C (-1/2) G, ← heat_add _ _ hG, ← hU]
    exact (heat_inv hG (by norm_num)).symm

lemma moment_rec (n : ℕ) : ∫ x, x ^ (n+1) ∂(gaussianReal 0 1) =
    n * ∫ x, x ^ (n-1) ∂(gaussianReal 0 1) := by
  have h : ∀ n, ∫ x, x ^ n ∂(gaussianReal 0 1) =
      iteratedDeriv n (fun t => Real.exp (t ^ 2 / 2)) 0 := fun n => by
    simpa [mgf_id_gaussianReal] using
      (iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 1) (by simp) n).symm
  have d : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) :=
    funext fun t => ((hasDerivAt_pow 2 t).div_const 2).exp.deriv.trans (by norm_num [mul_comm])
  rw [h, h, iteratedDeriv_succ', d, iteratedDeriv_fun_mul]
  · cases n <;> simp [Finset.sum_range_succ', iteratedDeriv_fun_id]
  all_goals fun_prop

variable {κ : Type} [Fintype κ]

lemma poly_int (q : MvPolynomial κ ℝ) :
    Integrable (fun ξ : κ → ℝ => eval ξ q) (Measure.pi fun _ => gaussianReal 0 1) := by
  simp only [eval_eq']
  exact integrable_finsetSum _ fun m _ => (Integrable.fintype_prod (f := fun k x => x ^ m k)
    fun k => integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) _).const_mul _

noncomputable def E : MvPolynomial κ ℝ →ₗ[ℝ] ℝ where
  toFun q := ∫ ξ : κ → ℝ, eval ξ q ∂(Measure.pi fun _ => gaussianReal 0 1)
  map_add' p q := by simp only [map_add]; exact integral_add (poly_int p) (poly_int q)
  map_smul' c p := by simp [smul_eval, integral_const_mul]

lemma E_apply (q : MvPolynomial κ ℝ) :
    E q = ∫ ξ : κ → ℝ, eval ξ q ∂(Measure.pi fun _ => gaussianReal 0 1) := rfl

lemma E_mono (m : κ →₀ ℕ) (a : ℝ) :
    E (monomial m a) = a * ∏ k, ∫ x, x ^ m k ∂(gaussianReal 0 1) := by
  rw [← integral_fintype_prod_eq_prod (fun k x => x ^ m k), ← integral_const_mul]
  simp [E_apply, eval_monomial, Finsupp.prod_fintype]

lemma stein (k : κ) (q : MvPolynomial κ ℝ) : E (X k * q) = E (pderiv k q) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [pderiv_monomial, X, monomial_mul, E_mono, E_mono, one_mul, mul_assoc,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← mul_assoc (m k : ℝ)]
    congr 2
    · simp [add_comm 1, moment_rec]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]

noncomputable def T (A : Matrix ι κ ℝ) : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial κ ℝ :=
  aeval fun i => ∑ k, A i k • X k

lemma eval_T (A : Matrix ι κ ℝ) (ξ : κ → ℝ) (p : MvPolynomial ι ℝ) :
    eval ξ (T A p) = eval (A.mulVec ξ) p := by
  induction p using MvPolynomial.induction_on <;> simp_all [T, Matrix.mulVec, dotProduct]

lemma pd_T (A : Matrix ι κ ℝ) (k : κ) (p : MvPolynomial ι ℝ) :
    pderiv k (T A p) = ∑ j, A j k • T A (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [T]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h : pderiv k (T A (X i)) = C (A i k) := by simp [T, Pi.single_apply, smul_eq_C_mul]
    simp [hp, h, Pi.single_apply, apply_ite, Finset.sum_add_distrib, Finset.mul_sum, smul_add,
      smul_eq_C_mul, mul_comm, mul_left_comm]

lemma part3 (A : Matrix ι κ ℝ) (hG : (A * A.transpose).IsSymm) (p : MvPolynomial ι ℝ) :
    ∫ ξ : κ → ℝ, eval (A.mulVec ξ) p ∂(Measure.pi fun _ => gaussianReal 0 1)
      = classOf (A * A.transpose) p := by
  obtain ⟨V, hV⟩ := (class_iff _ hG p _).2 rfl
  have hX : ∀ i, T A (X i) = ∑ k, A i k • X k := fun _ => aeval_X _ _
  have h : E (T A (bv (A * A.transpose) V)) = 0 := by
    simp only [bv, map_sum, map_sub, map_mul, map_smul, hX, Finset.sum_mul, smul_mul_assoc, stein,
      pd_T]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sub_eq_zero]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  simp only [← eval_T, ← E_apply]
  conv_lhs => rw [hV]
  rw [map_add, map_add, h, add_zero]
  simp [E_apply, T]

lemma q4 (t : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (a : ι → ℝ) (q : MvPolynomial ι ℝ) (s : ℝ)
    (hq : q = ∑ i, a i • X i) (hs : s = ∑ i, ∑ j, a i * G i j * a j) :
    heat t G (q ^ 4) = q ^ 4 + (12 * t * s) • q ^ 2 + C (12 * t ^ 2 * s ^ 2) := by
  classical
  let F := D (∑ i, a i • G i)
  have hFq : F q = C s := by
    refine (D_apply _ _).trans ?_
    rw [hq, hs, Finset.sum_comm]
    simp [Pi.single_apply, Finset.sum_mul, smul_eq_C_mul]
  have hm : ∀ p, heat t G (q * p) = q * heat t G p + C (2 * t) * F (heat t G p) := fun p => by
    have e : F (heat t G p) = ∑ i, a i • D (G i) (heat t G p) := by
      simp only [F, D_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
        Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    show heatL t G hG _ = _
    rw [e, hq, Finset.sum_mul, map_sum]
    simp only [heatL_apply, smul_mul_assoc, heat_smul, heat_X _ _ hG, smul_add,
      Finset.sum_add_distrib, Finset.sum_mul, ← smul_eq_C_mul, Finset.smul_sum, smul_comm (a _)]
  have h1 : heat t G 1 = 1 := heat_C t G 1
  rw [show q ^ 4 = q * (q * (q * (q * 1))) by ring, hm, hm, hm, hm, h1]
  simp only [map_add, Derivation.leibniz, hFq, derivation_C, F.map_one_eq_zero, map_zero, smul_eq_mul,
    smul_eq_C_mul, C_mul, C_pow]
  simp only [map_ofNat]
  ring

end OMA_Helpers

open MvPolynomial OMA.S_mo_471256 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_471256.main := by
  intro ι _ G hG
  have h : ∀ p, classOf G (wick G p) = constantCoeff p := fun p =>
    congr_arg constantCoeff (heat_inv hG (by norm_num))
  refine ⟨⟨LinearEquiv.ofLinear (heatL (-1/2) G hG) (heatL (1/2) G hG) ?_ ?_, fun p => rfl,
    fun p => rfl, wick_bv G hG⟩, class_iff G hG, ?_, ⟨h, ?_⟩, ?_⟩
  iterate 2 exact LinearMap.ext fun p => heat_inv hG (by norm_num)
  · rintro κ _ A rfl p
    exact part3 A hG p
  · intro a q s hq hs
    have h0 : constantCoeff q = 0 := by simp [hq]
    refine ⟨?_, by simp [h, h0], ?_⟩
    · rw [wick, q4 _ G hG a q s hq hs, sub_eq_add_neg, ← neg_smul]
      congr 3 <;> ring
    · rw [classOf, q4 _ G hG a q s hq hs]
      norm_num [h0, smul_eq_C_mul]
  · intro G' hG' p
    exact (heat_heat _ _ _ G G' (G + G') hG hG' (hG.add hG') (smul_add _ _ _).symm p).symm
