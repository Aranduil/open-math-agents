import OMAStatements.S_mo_308885

-- Source: Tim S, https://mathoverflow.net/questions/308885 and Christian Remling's comment
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5b1d896a30cecf1d18069e1193e22b99ebb1202a/proofs/mo-308885.lean

/-!
# Counterexample to `φ ∈ D(S)` for an eigenvector `φ` of `T`

We prove `OMA.S_mo_308885.main` on the complex Hilbert space `H := lp (fun _ : ℕ => ℂ) 2`:
1. For any real sequence `lam : ℕ → ℝ`, we define the maximal diagonal multiplication operator
   `diagOp lam` on `H` and prove once and for all that it is self-adjoint (`IsSelfAdjointOp`),
   has pure point spectrum (`HasPurePointSpectrum`), and admits a bounded resolvent
   `diagResolvent lam = (diagOp lam - i I)⁻¹` (`IsResolventAtI`), so any two real diagonal
   operators strongly commute and agree in either order wherever both products are defined.
2. We instantiate `T = diagOp lamT` with `lamT (2n) = 1`, `lamT (2n + 1) = n + 2` and
   `S = diagOp lamS` with `lamS k = k + 1`. Both are genuinely unbounded (`IsUnboundedOp`).
3. Put φ(k) = 1/(k+1) on the even indices and zero elsewhere. Then Tφ = φ,
   while multiplying by the S diagonal gives one on every even index.
   Both diagonals dominate one, so square summability of their product times x
   forces x into both individual domains. For these operators D(TS) = D(ST).
-/

namespace OMA.Mo308885

open scoped ENNReal ComplexInnerProductSpace
open OMA.S_mo_308885

private abbrev H : Type := lp (fun _ : ℕ => ℂ) 2

private lemma two_toReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num

private lemma memℓp_two_iff (f : ℕ → ℂ) :
    Memℓp f 2 ↔ Summable (fun k : ℕ => ‖f k‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), two_toReal]
  simp only [Real.rpow_two]

private lemma norm_sq_eq_tsum (x : H) : ‖x‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa only [two_toReal, Real.rpow_two] using h

private lemma sq_summable (x : H) : Summable (fun k : ℕ => ‖x k‖ ^ 2) :=
  (memℓp_two_iff (fun k => x k)).mp x.2

private lemma contract_sq {a : ℂ} (ha : ‖a‖ ≤ 1) (z : ℂ) : ‖a * z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg z)).trans (one_mul _).le

private noncomputable def eVec (k : ℕ) : H := lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)

private lemma eVec_apply_self (k : ℕ) : eVec k k = 1 :=
  lp.single_apply_self (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)

private lemma eVec_apply_ne (k j : ℕ) (h : j ≠ k) : eVec k j = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) h

private lemma norm_eVec (k : ℕ) : ‖eVec k‖ = 1 := by
  rw [eVec, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

private lemma inner_eVec_left (k : ℕ) (f : H) : inner ℂ (eVec k) f = f k := by
  rw [eVec, lp.inner_single_left]
  simp [RCLike.inner_apply]

private lemma dense_of_mem_single {M : Submodule ℂ H}
    (hsingle : ∀ k : ℕ, eVec k ∈ M) :
    Dense (M : Set H) := by
  intro x
  have hsum : HasSum (fun k : ℕ => lp.single 2 k (x k)) x :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
  refine M.sum_mem fun k _ => ?_
  have heq : lp.single (E := fun _ : ℕ => ℂ) 2 k (x k) = x k • eVec k := by
    rw [eVec, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [heq]
  exact M.smul_mem (x k) (hsingle k)

private lemma topologicalClosure_eq_top_of_mem_single {M : Submodule ℂ H}
    (hsingle : ∀ k : ℕ, eVec k ∈ M) :
    M.topologicalClosure = ⊤ := by
  ext x
  simp only [Submodule.mem_top, iff_true]
  exact dense_of_mem_single hsingle x

/-! ### Section 1: Real diagonal self-adjoint operators on `ℓ²(ℕ, ℂ)` -/

private noncomputable def diagDom (lam : ℕ → ℝ) : Submodule ℂ H where
  carrier := {x : H | Summable (fun k : ℕ => ‖(lam k : ℂ) * x k‖ ^ 2)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) ((hx.add hy).mul_left 2)
    have h1 : ‖(lam k : ℂ) * (x + y) k‖ ≤ ‖(lam k : ℂ) * x k‖ + ‖(lam k : ℂ) * y k‖ := by
      simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      exact norm_add_le _ _
    have h2 : (‖(lam k : ℂ) * x k‖ + ‖(lam k : ℂ) * y k‖) ^ 2 ≤
        2 * (‖(lam k : ℂ) * x k‖ ^ 2 + ‖(lam k : ℂ) * y k‖ ^ 2) := by
      nlinarith [sq_nonneg (‖(lam k : ℂ) * x k‖ - ‖(lam k : ℂ) * y k‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  smul_mem' c {x} hx := by
    change Summable (fun k : ℕ => ‖(lam k : ℂ) * (c • x) k‖ ^ 2)
    have heq : (fun k : ℕ => ‖(lam k : ℂ) * (c • x) k‖ ^ 2) =
        fun k : ℕ => ‖c‖ ^ 2 * ‖(lam k : ℂ) * x k‖ ^ 2 := by
      funext k
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (lam k : ℂ) c (x k),
        norm_mul, mul_pow]
    rw [heq]
    exact hx.mul_left _

private noncomputable def diagFun (lam : ℕ → ℝ) : diagDom lam →ₗ[ℂ] H where
  toFun x := ⟨fun k => (lam k : ℂ) * x.1 k, (memℓp_two_iff _).mpr x.2⟩
  map_add' x y := by
    ext k
    change (lam k : ℂ) * (x.1 k + y.1 k) = (lam k : ℂ) * x.1 k + (lam k : ℂ) * y.1 k
    ring
  map_smul' c x := by
    ext k
    simp [mul_left_comm]

private noncomputable def diagOp (lam : ℕ → ℝ) : LinearOp H where
  dom := diagDom lam
  toFun := diagFun lam

private lemma diagOp_apply (lam : ℕ → ℝ) (x : (diagOp lam).dom) (k : ℕ) :
    (diagOp lam).toFun x k = (lam k : ℂ) * x.1 k := rfl

private lemma single_mem_diagDom (lam : ℕ → ℝ) (k : ℕ) :
    eVec k ∈ (diagOp lam).dom := by
  refine summable_of_ne_finset_zero (s := {k}) fun j hj => ?_
  have hjk : j ≠ k := by simpa using hj
  simp [eVec_apply_ne k j hjk]

private lemma diagOp_single (lam : ℕ → ℝ) (k : ℕ) :
    (diagOp lam).toFun ⟨eVec k, single_mem_diagDom lam k⟩ =
      (lam k : ℂ) • eVec k := by
  ext j
  change (lam j : ℂ) * eVec k j = (lam k : ℂ) * eVec k j
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp [eVec_apply_ne k j hjk]

private lemma diagOp_isSelfAdjoint (lam : ℕ → ℝ) : IsSelfAdjointOp (diagOp lam) := by
  refine ⟨dense_of_mem_single (single_mem_diagDom lam), ?_, ?_⟩
  · intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    funext k
    simp only [diagOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  · intro y z h
    have hcoord : ∀ k : ℕ, (lam k : ℂ) * y k = z k := by
      intro k
      have hk := h ⟨eVec k, single_mem_diagDom lam k⟩
      rw [diagOp_single, inner_smul_left, inner_eVec_left, inner_eVec_left] at hk
      simpa using hk
    have hy : y ∈ (diagOp lam).dom := by
      change Summable (fun k : ℕ => ‖(lam k : ℂ) * y k‖ ^ 2)
      simp_rw [hcoord]
      exact sq_summable z
    refine ⟨hy, ?_⟩
    ext k
    exact hcoord k

private lemma diagOp_hasPurePointSpectrum (lam : ℕ → ℝ) :
    HasPurePointSpectrum (diagOp lam) := by
  refine topologicalClosure_eq_top_of_mem_single fun k => ?_
  exact Submodule.subset_span ⟨single_mem_diagDom lam k, (lam k : ℂ), diagOp_single lam k⟩

/-! ### Section 2: Bounded resolvent at `i` and strong commutativity -/

private lemma norm_sub_I_sq (r : ℝ) : ‖(r : ℂ) - Complex.I‖ ^ 2 = r ^ 2 + 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma sub_I_ne_zero (r : ℝ) : (r : ℂ) - Complex.I ≠ 0 := by
  intro h
  have hsq := norm_sub_I_sq r
  rw [h, norm_zero] at hsq
  nlinarith [sq_nonneg r]

private lemma norm_inv_sub_I_le_one (r : ℝ) : ‖((r : ℂ) - Complex.I)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have hge : (1 : ℝ) ≤ ‖(r : ℂ) - Complex.I‖ := by
    have hsq : (1 : ℝ) ^ 2 ≤ ‖(r : ℂ) - Complex.I‖ ^ 2 := by
      rw [norm_sub_I_sq]; nlinarith [sq_nonneg r]
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hsq
  exact inv_le_one_of_one_le₀ hge

private lemma norm_mul_inv_sub_I_le_one (r : ℝ) :
    ‖(r : ℂ) * ((r : ℂ) - Complex.I)⁻¹‖ ≤ 1 := by
  rw [norm_mul, norm_inv]
  have hpos : 0 < ‖(r : ℂ) - Complex.I‖ := norm_pos_iff.mpr (sub_I_ne_zero r)
  have hle : ‖(r : ℂ)‖ ≤ ‖(r : ℂ) - Complex.I‖ := by
    have hsq : ‖(r : ℂ)‖ ^ 2 ≤ ‖(r : ℂ) - Complex.I‖ ^ 2 := by
      rw [norm_sub_I_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [← div_eq_mul_inv, div_le_one hpos]
  exact hle

private noncomputable def diagResolventLin (lam : ℕ → ℝ) : H →ₗ[ℂ] H where
  toFun x :=
    ⟨fun k => ((lam k : ℂ) - Complex.I)⁻¹ * x k,
      (memℓp_two_iff _).mpr <| by
        refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (sq_summable x)
        exact contract_sq (norm_inv_sub_I_le_one (lam k)) (x k)⟩
  map_add' x y := by
    ext k
    change ((lam k : ℂ) - Complex.I)⁻¹ * (x k + y k) =
      ((lam k : ℂ) - Complex.I)⁻¹ * x k + ((lam k : ℂ) - Complex.I)⁻¹ * y k
    ring
  map_smul' c x := by
    ext k
    simp [mul_left_comm]

private noncomputable def diagResolvent (lam : ℕ → ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous (diagResolventLin lam) 1 fun x => by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg (diagResolventLin lam x)) (norm_nonneg x)).mp ?_
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun k => ?_)
      (sq_summable (diagResolventLin lam x)) (sq_summable x)
    exact contract_sq (norm_inv_sub_I_le_one (lam k)) (x k)

private lemma diagResolvent_apply (lam : ℕ → ℝ) (x : H) (k : ℕ) :
    diagResolvent lam x k = ((lam k : ℂ) - Complex.I)⁻¹ * x k := rfl

private lemma diagOp_isResolventAtI (lam : ℕ → ℝ) :
    IsResolventAtI (diagOp lam) (diagResolvent lam) := by
  constructor
  · intro x
    have hx : diagResolvent lam x ∈ (diagOp lam).dom := by
      change Summable (fun k : ℕ => ‖(lam k : ℂ) * (((lam k : ℂ) - Complex.I)⁻¹ * x k)‖ ^ 2)
      refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (sq_summable x)
      rw [← mul_assoc]
      exact contract_sq (norm_mul_inv_sub_I_le_one (lam k)) (x k)
    refine ⟨hx, ?_⟩
    ext k
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      diagOp_apply, diagResolvent_apply]
    rw [← sub_mul, ← mul_assoc, mul_inv_cancel₀ (sub_I_ne_zero _), one_mul]
  · intro x
    ext k
    simp only [diagResolvent_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, diagOp_apply]
    rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀ (sub_I_ne_zero _), one_mul]

private lemma diagOp_stronglyCommute (lam₁ lam₂ : ℕ → ℝ) :
    StronglyCommute (diagOp lam₁) (diagOp lam₂) := by
  refine ⟨diagResolvent lam₁, diagResolvent lam₂,
    diagOp_isResolventAtI lam₁, diagOp_isResolventAtI lam₂, ?_⟩
  ext x k
  simp [diagResolvent_apply, mul_left_comm]

private lemma diagOp_commute_on_domain (lam₁ lam₂ : ℕ → ℝ)
    (x : H) (hx₁ : x ∈ (diagOp lam₁).dom) (hx₂ : x ∈ (diagOp lam₂).dom) :
    ((diagOp lam₁).toFun ⟨x, hx₁⟩ ∈ (diagOp lam₂).dom ↔
      (diagOp lam₂).toFun ⟨x, hx₂⟩ ∈ (diagOp lam₁).dom) ∧
    ∀ (h₁₂ : (diagOp lam₁).toFun ⟨x, hx₁⟩ ∈ (diagOp lam₂).dom)
      (h₂₁ : (diagOp lam₂).toFun ⟨x, hx₂⟩ ∈ (diagOp lam₁).dom),
      (diagOp lam₂).toFun ⟨(diagOp lam₁).toFun ⟨x, hx₁⟩, h₁₂⟩ =
        (diagOp lam₁).toFun ⟨(diagOp lam₂).toFun ⟨x, hx₂⟩, h₂₁⟩ := by
  constructor
  · change Summable (fun k => ‖(lam₂ k : ℂ) * ((lam₁ k : ℂ) * x k)‖ ^ 2) ↔
      Summable (fun k => ‖(lam₁ k : ℂ) * ((lam₂ k : ℂ) * x k)‖ ^ 2)
    have heq : (fun k : ℕ => ‖(lam₂ k : ℂ) * ((lam₁ k : ℂ) * x k)‖ ^ 2) =
        fun k : ℕ => ‖(lam₁ k : ℂ) * ((lam₂ k : ℂ) * x k)‖ ^ 2 := by
      funext k; rw [mul_left_comm]
    rw [heq]
  · intro h₁₂ h₂₁
    ext k
    simp only [diagOp_apply]
    ring

/-! ### Section 3: Explicit operators `T`, `S` and eigenvector `φ ∈ D(T) \ D(S)` -/

private def lamT (k : ℕ) : ℝ :=
  if k % 2 = 0 then 1 else ((k / 2 + 2 : ℕ) : ℝ)

private def lamS (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ)

private lemma diagOp_unbounded {lam : ℕ → ℝ}
    (h : ∀ n : ℕ, ∃ k, (n : ℝ) ≤ lam k) : IsUnboundedOp (diagOp lam) := by
  intro C
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨k, hk⟩ := h n
  refine ⟨⟨eVec k, single_mem_diagDom lam k⟩, ?_⟩
  rw [diagOp_single, norm_smul, norm_eVec, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (hn.trans_le hk).trans_le (le_abs_self _)

private lemma diagOp_lamT_unbounded : IsUnboundedOp (diagOp lamT) := by
  apply diagOp_unbounded
  intro n
  refine ⟨2 * n + 1, ?_⟩
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [lamT, hmod, hdiv] <;> linarith

private lemma diagOp_lamS_unbounded : IsUnboundedOp (diagOp lamS) := by
  apply diagOp_unbounded
  intro n
  exact ⟨n, by simp [lamS]⟩

private noncomputable def phiFun (k : ℕ) : ℂ :=
  if k % 2 = 0 then (1 : ℂ) / ((k + 1 : ℕ) : ℂ) else 0

private lemma phiFun_memℓp : Memℓp phiFun 2 := by
  rw [memℓp_two_iff]
  have h1 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr h1
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) hshift
  by_cases hk : k % 2 = 0
  · simp only [phiFun, hk, ↓reduceIte, one_div, norm_inv, Complex.norm_natCast, inv_pow, le_refl]
  · simp only [phiFun, hk, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    positivity

private noncomputable def phi : H := ⟨phiFun, phiFun_memℓp⟩

private lemma phi_ne_zero : phi ≠ 0 := by
  intro h
  have h0 : phi 0 = 0 := by rw [h]; rfl
  simp [phi, phiFun] at h0

private lemma lamT_mul_phi (k : ℕ) : (lamT k : ℂ) * phi k = phi k := by
  by_cases hk : k % 2 = 0 <;> simp [phi, phiFun, lamT, hk]

private lemma phi_mem_T_dom : phi ∈ (diagOp lamT).dom := by
  change Summable (fun k : ℕ => ‖(lamT k : ℂ) * phi k‖ ^ 2)
  simp_rw [lamT_mul_phi]
  exact sq_summable phi

private lemma T_apply_phi :
    (diagOp lamT).toFun ⟨phi, phi_mem_T_dom⟩ = (1 : ℂ) • phi := by
  ext k
  simp [diagOp_apply, lamT_mul_phi]

private lemma phi_not_mem_S_dom : phi ∉ (diagOp lamS).dom := by
  intro hsum
  change Summable (fun k : ℕ => ‖(lamS k : ℂ) * phi k‖ ^ 2) at hsum
  have hev : ∀ᶠ k in Filter.atTop, ‖(lamS k : ℂ) * phi k‖ ^ 2 < 1 :=
    hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have hlt := hN (2 * N) (by omega)
  have hmod : (2 * N) % 2 = 0 := by omega
  have hcast : (lamS (2 * N) : ℂ) = ((2 * N + 1 : ℕ) : ℂ) := by simp [lamS]
  have hn : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * N)
  change ‖(lamS (2 * N) : ℂ) * phiFun (2 * N)‖ ^ 2 < 1 at hlt
  rw [hcast, phiFun, if_pos hmod, one_div, mul_inv_cancel₀ hn, norm_one, one_pow] at hlt
  exact (lt_irrefl _ hlt)

end OMA.Mo308885

theorem OMA.solution : type_of% @OMA.S_mo_308885.main :=
  ⟨OMA.Mo308885.H, inferInstance, inferInstance, inferInstance,
    OMA.Mo308885.diagOp OMA.Mo308885.lamT,
    OMA.Mo308885.diagOp OMA.Mo308885.lamS,
    OMA.Mo308885.diagOp_lamT_unbounded,
    OMA.Mo308885.diagOp_lamS_unbounded,
    OMA.Mo308885.diagOp_isSelfAdjoint OMA.Mo308885.lamT,
    OMA.Mo308885.diagOp_isSelfAdjoint OMA.Mo308885.lamS,
    OMA.Mo308885.diagOp_hasPurePointSpectrum OMA.Mo308885.lamT,
    OMA.Mo308885.diagOp_hasPurePointSpectrum OMA.Mo308885.lamS,
    OMA.Mo308885.diagOp_stronglyCommute OMA.Mo308885.lamT OMA.Mo308885.lamS,
    OMA.Mo308885.diagOp_commute_on_domain OMA.Mo308885.lamT OMA.Mo308885.lamS,
    OMA.Mo308885.phi, OMA.Mo308885.phi_mem_T_dom, 1,
    OMA.Mo308885.phi_ne_zero, OMA.Mo308885.T_apply_phi, OMA.Mo308885.phi_not_mem_S_dom⟩
