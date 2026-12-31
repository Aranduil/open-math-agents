import OMAStatements.S_mo_428780_c2
import Mathlib

namespace OMA.P_mo_428780_c2

open OMA.S_mo_428780_c2
open MvPolynomial hiding pderiv

/-- The basic function. -/
noncomputable def G (t : ℝ) : ℝ := Real.cos (t ^ 2)

lemma G_analytic : AnalyticOnNhd ℝ G Set.univ := by
  intro t _
  unfold G
  fun_prop

/-- The family of functions. -/
noncomputable def F {k : ℕ} (a : ℝ) : (Fin (k + 1) → ℝ) → ℝ := fun x => G (x 0 + a)

lemma F_analytic {k : ℕ} (a : ℝ) (s : Set (Fin (k + 1) → ℝ)) : AnalyticOnNhd ℝ (F a) s :=
  fun x _ => (G_analytic _ trivial).comp
    (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin (k + 1))).analyticAt x).add analyticAt_const)

/-- The values of the derivatives. -/
noncomputable def val {k : ℕ} (θ : Fin (k + 1) →₀ ℕ) : ℝ → ℝ :=
  if ∀ j : Fin k, θ j.succ = 0 then iteratedDeriv (θ 0) G else 0

lemma val_analytic {k : ℕ} (θ : Fin (k + 1) →₀ ℕ) : AnalyticOnNhd ℝ (val θ) Set.univ := by
  unfold val
  split_ifs
  · rw [iteratedDeriv_eq_iterate]
    exact G_analytic.iterated_deriv _
  · exact analyticOnNhd_const

lemma step {k : ℕ} (a : ℝ) (θ : Fin (k + 1) →₀ ℕ) (i : Fin (k + 1)) :
    pderiv i (fun x => val θ (x 0 + a)) = fun x => val (θ + Finsupp.single i 1) (x 0 + a) := by
  funext x
  have h := (val_analytic θ (x 0 + a) trivial).differentiableAt.hasDerivAt.comp_hasFDerivAt x
    ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).add_const a)
  refine (DFunLike.congr_fun h.fderiv _).trans ?_
  cases i using Fin.cases with
  | zero =>
    simp [val]
    split_ifs <;> simp [iteratedDeriv_succ]
  | succ j =>
    rw [show val (θ + Finsupp.single j.succ 1) = 0 from if_neg fun h => by simpa using h j]
    simp [(Fin.succ_ne_zero j).symm]

lemma iterPderiv_F {k : ℕ} (a : ℝ) (θ : Fin (k + 1) →₀ ℕ) (x : Fin (k + 1) → ℝ) :
    iterPderiv θ (F a) x = val θ (x 0 + a) := by
  have hi : ∀ (i : Fin (k + 1)) (r : ℕ) φ, (pderiv i)^[r] (fun x => val φ (x 0 + a)) =
      fun x => val (Finsupp.single i r + φ) (x 0 + a) := by
    intro i r φ
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih, step, add_right_comm, ← Finsupp.single_add]
  have hl : ∀ l : List (Fin (k + 1)), l.foldr (fun i g => (pderiv i)^[θ i] g) (F a) =
      fun x => val (l.map fun i => Finsupp.single i (θ i)).sum (x 0 + a) := by
    intro l
    induction l with
    | nil => simp [val]; rfl
    | cons j l ih => rw [List.foldr_cons, ih, hi, List.map_cons, List.sum_cons]
  rw [iterPderiv, hl, ← Fin.sum_univ_def, Finsupp.univ_sum_single]

/-- The common vanishing set. -/
def J (k : ℕ) : Set (DiffPoly (k + 1)) := {P | ∀ t : ℝ, aeval (fun θ => val θ t) P = 0}

lemma vanishing_F {k : ℕ} (a : ℝ) : vanishing (F (k := k) a) = J k := by
  ext P
  simp only [vanishing, J, iterPderiv_F]
  refine ⟨fun h t => ?_, fun h x _ => h _⟩
  have hA : AnalyticOnNhd ℝ (fun t => aeval (fun θ => val θ t) P) Set.univ :=
    fun t _ => .aeval_mvPolynomial (fun θ => val_analytic θ t trivial) P
  refine hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (z₀ := a + 1 / 2) trivial ?_ trivial
  filter_upwards [Ioo_mem_nhds (a := a) (b := a + 1) (by linarith) (by linarith)] with t ht
  simpa using h (fun _ => t - a)
    ⟨fun _ => sub_nonneg.2 ht.1.le, fun _ => sub_le_iff_le_add'.2 ht.2.le⟩

/-- The variable for the `r`-th derivative along the first coordinate. -/
noncomputable abbrev ax {k : ℕ} (r : ℕ) : Fin (k + 1) →₀ ℕ := Finsupp.single 0 r

lemma val_ax {k : ℕ} (r : ℕ) : val (k := k) (ax r) = iteratedDeriv r G := by
  simp [val]

lemma eq_ax {k r : ℕ} {v : Fin (k + 1) →₀ ℕ} (h : v ≤ ax r) : v = ax (v 0) :=
  Finsupp.support_subset_singleton.1
    ((Finsupp.support_mono h).trans Finsupp.support_single_subset)

/-- An explicit equation in three variables. -/
noncomputable def p3 : MvPolynomial (Fin 3) ℝ :=
  (X 2 * (1 - X 0 ^ 2) + X 0 * X 1 ^ 2) ^ 2 - 4 * (1 - X 0 ^ 2) ^ 3

lemma exists_mem_J (k : ℕ) : ∃ P ∈ J k, P ≠ 0 ∧ ∀ v ∈ P.vars, v ≤ ax 2 := by
  refine ⟨rename (fun i : Fin 3 => ax (i : ℕ)) p3, fun t => ?_, fun h => ?_, fun v hv => ?_⟩
  · have h : ∀ t : ℝ, HasDerivAt (fun t => t ^ 2) (2 * t) t := fun t => by
      simpa using hasDerivAt_pow 2 t
    have d : deriv G = fun t => -Real.sin (t ^ 2) * (2 * t) := funext fun t => (h t).cos.deriv
    have d2 : deriv (deriv G) t =
        -(Real.cos (t ^ 2) * (2 * t)) * (2 * t) + -Real.sin (t ^ 2) * (2 * 1) := by
      rw [d]; exact ((h t).sin.neg.mul ((hasDerivAt_id t).const_mul 2)).deriv
    simp only [p3, aeval_rename, map_sub, map_mul, map_pow, map_add, aeval_X, map_one,
      Function.comp, val_ax, map_ofNat, Fin.val_zero, Fin.val_one, Fin.val_two,
      iteratedDeriv_succ, iteratedDeriv_zero]
    rw [d2, d, G]
    simp only [Real.cos_sq', sub_sub_cancel]
    ring
  · have := congrArg (aeval fun _ => (1 : ℝ)) h
    simp [p3] at this
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (vars_rename _ p3 hv)
    exact Finsupp.single_mono (by omega)

/-- There is no equation of order zero. -/
lemma order_pos {k : ℕ} (P : DiffPoly (k + 1)) (hP : P ∈ J k) (hv : ∀ v ∈ P.vars, v ≤ ax 0) :
    P = 0 := by
  have h1 : P ∈ supported ℝ {ax 0} := mem_supported.2 fun v h => by simpa using hv v h
  rw [supported_eq_adjoin_X, Set.image_singleton, Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨p, rfl⟩ := h1
  have h2 : p = 0 := by
    refine p.eq_zero_of_infinite_isRoot
      ((Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono fun y hy => ?_)
    have := hP (Real.sqrt (Real.arccos y))
    change aeval _ (Polynomial.aeval (X (ax 0)) p) = 0 at this
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, val_ax, iteratedDeriv_zero, G,
      Real.sq_sqrt (Real.arccos_nonneg y), Real.cos_arccos hy.1 hy.2] at this
  rw [h2, map_zero]

lemma exists_min (k : ℕ) : ∃ (r : ℕ) (A : DiffPoly (k + 1)), 1 ≤ r ∧ A ∈ J k ∧
    (∀ v ∈ A.vars, v ≤ ax r) ∧ ax r ∈ A.vars ∧
    ∀ Q ∈ J k, (∀ v ∈ Q.vars, v ≤ ax r) → Q.degreeOf (ax r) < A.degreeOf (ax r) → Q = 0 := by
  obtain ⟨P, hP⟩ := exists_mem_J k
  obtain ⟨⟨r, A⟩, ⟨hA, hA0, hAv⟩, hmin⟩ := (InvImage.wf
    (fun p : ℕ × DiffPoly (k + 1) => toLex (p.1, p.2.degreeOf (ax p.1))) wellFounded_lt).has_min
    {p | p.2 ∈ J k ∧ p.2 ≠ 0 ∧ ∀ v ∈ p.2.vars, v ≤ ax p.1} ⟨(2, P), hP⟩
  have hr : r ≠ 0 := fun h => hA0 (order_pos A hA (h ▸ hAv))
  refine ⟨r, A, by omega, hA, hAv, by_contra fun hn => ?_, fun Q hQ hQv hQd =>
    by_contra fun hQ0 => hmin (r, Q) ⟨hQ, hQ0, hQv⟩ (Prod.Lex.right _ hQd)⟩
  refine hmin (r - 1, A) ⟨hA, hA0, fun v hv => ?_⟩ (Prod.Lex.left _ _ (by omega))
  have h1 := eq_ax (hAv v hv)
  have h2 : v 0 ≤ r := by simpa using hAv v hv 0
  have h3 : v 0 ≠ r := fun h => hn (by rwa [h1, h] at hv)
  rw [h1]
  exact Finsupp.single_mono (by omega)

/-- A characteristic set shared by the whole family. -/
lemma exists_charSet (k : ℕ) (m : MonomialOrder (Fin (k + 1))) :
    ∃ C : Finset (DiffPoly (k + 1)), ∀ a : ℝ, IsCharacteristicSet m (F a) C := by
  classical
  obtain ⟨r, A, hr, hA, hAv, hAr, hmin⟩ := exists_min k
  let n : Fin (k + 1) → ℕ := Fin.cases r 1
  let P : Fin (k + 1) → DiffPoly (k + 1) := Fin.cases A fun j => X (Finsupp.single j.succ 1)
  have hn : ∀ j, n j ≠ 0 := Fin.cases (Nat.one_le_iff_ne_zero.1 hr) fun _ => one_ne_zero
  have hP : ∀ j, P j ∈ J k ∧ Finsupp.single j (n j) ∈ (P j).vars ∧
      ∀ v ∈ (P j).vars, v ≤ Finsupp.single j (n j) := by
    refine Fin.cases ⟨hA, hAr, hAv⟩ fun j => ⟨fun t => ?_, by simp [P, n], by simp [P, n]⟩
    have : val (Finsupp.single j.succ 1) = 0 := if_neg fun h => by simpa using h j
    simp [P, this]
  have hlead : ∀ j, IsLeader m (P j) (Finsupp.single j (n j)) := fun j =>
    ⟨(hP j).2.1, fun v hv => m.toSyn_monotone ((hP j).2.2 v hv)⟩
  refine ⟨Finset.univ.image P, fun a => ?_⟩
  rw [IsCharacteristicSet, vanishing_F]
  simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
  refine ⟨fun j => ⟨(hP j).1, _, (hP j).2.1⟩, fun i j hij u hu => ?_, fun Q hQ hred => ?_⟩
  · obtain rfl : u = Finsupp.single j (n j) :=
      m.toSyn.injective (le_antisymm ((hlead j).2 u hu.1) (hu.2 _ (hlead j).1))
    have key : ∀ v ∈ (P i).vars, ¬Finsupp.single j (n j) ≤ v := fun v hv h => by
      have := Finsupp.single_le_iff.1 (h.trans ((hP i).2.2 v hv))
      simp [ne_of_apply_ne P hij, hn j] at this
    refine ⟨fun v hv h => key v hv h.le, ?_⟩
    have h0 : (P i).degreeOf (Finsupp.single j (n j)) = 0 :=
      by_contra fun h => key _ (mem_vars_iff_degreeOf_ne_zero.2 h) le_rfl
    have := mem_vars_iff_degreeOf_ne_zero.1 (hlead j).1
    omega
  · have hz : ∀ v ∈ Q.vars, ∀ j : Fin k, v j.succ = 0 := by
      intro v hv j
      obtain ⟨h1, h2⟩ := @hred j.succ _ (hlead j.succ)
      by_contra h
      have hle : Finsupp.single j.succ 1 ≤ v := by
        rwa [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]
      rcases hle.lt_or_eq with h3 | rfl
      · exact h1 v hv h3
      · simp [P, n] at h2
        exact mem_vars_iff_degreeOf_ne_zero.1 hv h2
    have hA' := @hred 0 _ (hlead 0)
    refine hmin Q hQ (fun v hv => ?_) hA'.2
    have hv0 : v = ax (v 0) := by
      ext i
      cases i using Fin.cases <;> simp [hz v hv]
    have h := hA'.1 v hv
    rw [hv0] at h ⊢
    exact Finsupp.single_mono (le_of_not_gt fun h' =>
      h ((Finsupp.single_mono h'.le).lt_of_ne ((Finsupp.single_injective 0).ne h'.ne)))

/-- Many components, for any set of points where the function is not `-1` that contains a level. -/
lemma many (k N : ℕ) : ∃ a : ℝ, ∀ (S : Set (Fin (k + 1) → ℝ)) (c : ℝ), 0 ≤ c → c ≤ 2 →
    (∀ x ∈ S, F a x ≠ -1) → (∀ x ∈ Set.Icc 0 1, F a x = Real.cos c → x ∈ S) →
    (N : ℕ∞) ≤ numComponents S := by
  have hpi := Real.pi_pos
  set K : ℕ := 4 * (N + 1) ^ 2 with hK
  set a := Real.sqrt (2 * Real.pi * K)
  have ha2 : a ^ 2 = 2 * Real.pi * K := Real.sq_sqrt (by positivity)
  have ha4 : 4 * ((N : ℝ) + 1) ≤ a := Real.le_sqrt_of_sq_le <| by
    push_cast [hK]; nlinarith [Real.two_le_pi, sq_nonneg ((N : ℝ) + 1)]
  refine ⟨a, fun S c hc0 hc hS hmem => ?_⟩
  have hF : ∀ (i : ℕ) (d : ℝ), 0 ≤ d → ∀ x : Fin (k + 1) → ℝ,
      x 0 + a = Real.sqrt (2 * Real.pi * (K + i) + d) → F a x = Real.cos d :=
    fun i d hd x hx => by
      rw [F, G, hx, Real.sq_sqrt (add_nonneg (by positivity) hd),
        ← Real.cos_add_nat_mul_two_pi d (K + i)]
      congr 1; push_cast; ring
  have hp : ∀ i : Fin N, (fun _ => Real.sqrt (2 * Real.pi * (K + i) + c) - a) ∈ S := fun i => by
    have h1 : a ≤ Real.sqrt (2 * Real.pi * (K + i) + c) :=
      Real.sqrt_le_sqrt (by nlinarith [i.val.cast_nonneg (α := ℝ)])
    have h2 : Real.sqrt (2 * Real.pi * (K + i) + c) ≤ a + 1 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (i.val.cast_nonneg (α := ℝ))]
    exact hmem _ ⟨fun _ => sub_nonneg.2 h1, fun _ => sub_le_iff_le_add'.2 h2⟩
      (hF i c hc0 _ (sub_add_cancel _ _))
  have : Function.Injective fun i : Fin N => ConnectedComponents.mk (⟨_, hp i⟩ : S) := by
    refine .of_lt_imp_ne fun i j hij h => ?_
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    obtain ⟨x, _, hx⟩ := isPreconnected_connectedComponent.intermediate_value
      (ConnectedComponents.coe_eq_coe'.1 h) mem_connectedComponent
      (f := fun x : S => x.1 0) ((continuous_apply 0).comp continuous_subtype_val).continuousOn
      (show Real.sqrt (2 * Real.pi * (K + i) + Real.pi) - a ∈ Set.Icc _ _ from
        ⟨sub_le_sub_right (Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])) _,
          sub_le_sub_right (Real.sqrt_le_sqrt
            (by nlinarith [mul_le_mul_of_nonneg_left this hpi.le])) _⟩)
    exact hS _ x.2 ((hF i _ hpi.le _ (eq_sub_iff_add_eq.1 hx)).trans Real.cos_pi)
  simpa [numComponents] using ENat.card_le_card_of_injective this

lemma diffTrdeg_F {k : ℕ} (a : ℝ) : diffTrdeg (F (k := k) a) = 0 :=
  let ⟨P, h1, h2, _⟩ := exists_mem_J k
  if_pos ⟨P, (vanishing_F a).symm ▸ h1, h2⟩

end OMA.P_mo_428780_c2

open OMA.S_mo_428780_c2 OMA.P_mo_428780_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_428780_c2.main := by
  intro n hn m
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨C, hC⟩ := exists_charSet k m
  constructor <;> rintro ⟨B, hB⟩ <;> obtain ⟨a, h⟩ := many k (B 0 C + 1) <;>
    have h3 := hB (F a) C (F_analytic a _) (hC a) <;> rw [diffTrdeg_F] at h3 <;>
    refine Nat.not_succ_le_self (B 0 C) (Nat.cast_le.1 (le_trans ?_ h3))
  · exact h _ (Real.pi / 2) (by positivity) (by linarith [Real.pi_le_four])
      (fun x hx => by rw [hx.2]; norm_num) fun x hx e => ⟨hx, e.trans Real.cos_pi_div_two⟩
  · exact h _ 0 le_rfl zero_le_two (fun x hx => (neg_one_lt_zero.trans hx.2).ne')
      fun x hx e => ⟨hx, by rw [e, Real.cos_zero]; norm_num⟩
