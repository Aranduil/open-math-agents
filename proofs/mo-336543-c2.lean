import OMAStatements.S_mo_336543_c2

/-!
Plan of the proof.

Independence for a continuous non-polynomial activation: restrict the weight to a plane spanned
by two vectors chosen on the moment curve so that the points become pairwise non-proportional
directions in the plane (lemma `avoid`). A vanishing sum of ridge functions in the plane is hit
with difference operators along the other directions, which kills all terms but one
(lemma `ridge`), so the activation has vanishing iterated differences. A continuous function
with vanishing iterated differences is a polynomial (lemma `frechet`: Gregory-Newton
interpolation on lattices, then density of the rationals).

A polynomial activation of degree m fails on the points (1, j), j = 0..m+1, by the vanishing of
the (m+1)-th difference.

Antipodal points: if `φ z - φ (-z) = z` (softplus, ReLU) or `φ z + φ (-z) = 1` (sigmoid) the six
points `(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)` give a relation.
-/

namespace OMA.P_mo_336543_c2
open OMA.S_mo_336543_c2
open Polynomial Finset fwdDiff

/-- The Newton interpolation polynomial of `φ` on the lattice `y + ℕ h`. -/
noncomputable def newtonPoly (m : ℕ) (φ : ℝ → ℝ) (h y : ℝ) : ℝ[X] :=
  ∑ k ∈ range m, C (((Δ_[h])^[k] φ y) / (k.factorial : ℝ)) * descPochhammer ℝ k

lemma newton_eval (m : ℕ) (φ : ℝ → ℝ) (h y : ℝ) (hφ : (Δ_[h])^[m] φ = 0) (n : ℕ) :
    φ (y + n * h) = (newtonPoly m φ h y).eval (n : ℝ) := by
  have e : ∀ k, eval (n : ℝ) (C (((Δ_[h])^[k] φ y) / (k.factorial : ℝ)) * descPochhammer ℝ k)
      = n.choose k • (Δ_[h])^[k] φ y := fun k => by
    rw [eval_mul, eval_C, nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div]; ring
  rw [← nsmul_eq_mul, shift_eq_sum_fwdDiff_iter h φ n y, newtonPoly, eval_finsetSum]
  simp only [e]
  refine (eventually_constant_sum (n := n + 1 + m) (fun k hk => ?_) (by omega)).symm.trans
    (eventually_constant_sum (fun k hk => ?_) (by omega))
  · rw [Nat.choose_eq_zero_of_lt hk, zero_smul]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_add_apply, hφ, ← fwdDiff_aux.coe_fwdDiffₗ_pow, map_zero, Pi.zero_apply, smul_zero]

/-- Frechet: a continuous function all of whose `m`-th differences vanish is a polynomial. -/
theorem frechet (m : ℕ) (φ : ℝ → ℝ) (hc : Continuous φ) (hφ : ∀ h, (Δ_[h])^[m] φ = 0) :
    ∃ p : ℝ[X], ∀ x, φ x = p.eval x := by
  have hL : ∀ (p : ℝ[X]) (y h : ℝ) (k : ℕ → ℕ), k.Injective →
      (∀ i, p.eval (k i : ℝ) = φ (y + k i * h)) → p = newtonPoly m φ h y := by
    intro p y h k hk H
    refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (Nat.cast_injective.comp hk : (fun i => (k i : ℝ)).Injective)).mono ?_)
    rintro _ ⟨i, rfl⟩
    exact (H i).trans (newton_eval m φ h y (hφ h) _)
  set P := newtonPoly m φ 1 0 with hP
  have hN : ∀ n : ℕ, φ n = P.eval (n : ℝ) := fun n => by
    rw [hP, ← newton_eval m φ 1 0 (hφ 1), zero_add, mul_one]
  have hZ : ∀ z : ℤ, φ z = P.eval (z : ℝ) := by
    intro z
    obtain ⟨M, rfl | rfl⟩ := z.eq_nat_or_neg
    · exact_mod_cast hN M
    have h1 := hL (P.comp (X - C (M : ℝ))) (-M) 1 (· + M) (add_left_injective M) fun i => by
      simp [← hN]
    have h2 := newton_eval m φ 1 (-M) (hφ 1) 0
    rw [← h1] at h2
    simpa using h2
  refine ⟨P, congrFun (Continuous.ext_on Rat.denseRange_cast hc P.continuous ?_)⟩
  rintro _ ⟨q, rfl⟩
  rcases eq_or_ne q 0 with rfl | hq
  · exact_mod_cast hZ 0
  have hd : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  have h1 := hL (P.comp (C (q : ℝ) * X)) 0 q (· * q.den) (mul_left_injective₀ q.den_nz) fun i => by
    have e : ((i * q.den : ℕ) : ℝ) * q = ((i * q.num : ℤ) : ℝ) := by
      push_cast; rw [← hd]; ring
    simp only [eval_comp, eval_mul, eval_C, eval_X, zero_add]
    rw [mul_comm (q : ℝ), e, hZ]
  have h2 := newton_eval m φ q 0 (hφ q) 1
  rw [← h1] at h2
  simpa using h2

/-- If a sum of ridge functions in the plane vanishes, and the direction of the term `k` is not
proportional to the direction of any other term, then the profile of `k` has vanishing
differences of order the number of other terms. -/
lemma ridge {ι : Type} [DecidableEq ι] (a b : ι → ℝ) (h : ℝ) (k : ι) (hk0 : a k ≠ 0 ∨ b k ≠ 0)
    (s : Finset ι) (hk : k ∉ s) (hne : ∀ i ∈ s, a k * b i - b k * a i ≠ 0) (G : ι → ℝ → ℝ)
    (hsum : ∀ t u : ℝ, ∑ i ∈ insert k s, G i (a i * t + b i * u) = 0) :
    (Δ_[h])^[s.card] (G k) = 0 := by
  induction s using Finset.induction_on generalizing G with
  | empty =>
    funext x
    rcases hk0 with hk0 | hk0
    · simpa [mul_div_cancel₀ x hk0] using hsum (x / a k) 0
    · simpa [mul_div_cancel₀ x hk0] using hsum 0 (x / b k)
  | insert j s hj ih =>
    rw [card_insert_of_notMem hj, Function.iterate_succ_apply]
    simp only [mem_insert, not_or, forall_eq_or_imp] at hk hne
    set β := a k * b j - b k * a j with hβ
    have H := ih hk.2 hne.2 (fun i x => G i (x + h * (a i * b j - b i * a j) / β) - G i x)
      fun t u => by
        have h1 := hsum (t + h / β * b j) (u - h / β * a j)
        have h2 := hsum t u
        rw [insert_comm, sum_insert (by simp [hj, Ne.symm hk.1])] at h1 h2
        have e1 : ∀ i, a i * (t + h / β * b j) + b i * (u - h / β * a j)
            = a i * t + b i * u + h * (a i * b j - b i * a j) / β := fun i => by ring
        have e0 : ∀ x : ℝ, x + h * (a j * b j - b j * a j) / β = x := fun x => by ring
        simp only [e1, e0] at h1
        simp only [sum_sub_distrib]
        linarith
    simp only [← hβ, mul_div_cancel_right₀ h hne.1] at H
    exact H

/-- Finitely many nonzero vectors: some vector has nonzero product with all of them. -/
lemma avoid {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : ∀ i, v i ≠ 0) :
    ∃ u : Fin d → ℝ, ∀ i, u ⬝ᵥ v i ≠ 0 := by
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot (prod_ne_zero_iff.2 fun i (_ : i ∈ univ) =>
    (map_ne_zero_iff _ (injective_ofFn d)).2 (hv i))).exists_notMem
  exact ⟨fun k => s ^ (k : ℕ), fun i h => hs <| (eval_prod _ _ _).trans <|
    prod_eq_zero (mem_univ i) <| by
      simpa [ofFn_eq_sum_monomial, eval_finsetSum, dotProduct, mul_comm] using h⟩

theorem indep_of_not_poly (φ : ℝ → ℝ) (hc : Continuous φ) (hnp : ¬ IsPolynomialFunction φ) :
    IndependentFor φ := by
  intro n d x ⟨hx0, hxp⟩
  obtain ⟨u, hu⟩ := avoid x hx0
  obtain ⟨v, hv⟩ := avoid (ι := {p : Fin n × Fin n // p.1 ≠ p.2})
    (fun p => (u ⬝ᵥ x p.1.1) • x p.1.2 - (u ⬝ᵥ x p.1.2) • x p.1.1)
    fun p h0 => hxp _ _ p.2.symm _
      (((eq_inv_smul_iff₀ (hu _)).2 (sub_eq_zero.1 h0)).trans (smul_smul _ _ _))
  refine Fintype.linearIndependent_iff.2 fun g hg k => by_contra fun hgk => hnp
    (frechet (univ.erase k).card φ hc fun h => ?_)
  have H := ridge (fun i => u ⬝ᵥ x i) (fun i => v ⬝ᵥ x i) h k (Or.inl (hu k)) (univ.erase k)
    (notMem_erase _ _) (fun i hi => by simpa [mul_comm] using hv ⟨(k, i), (ne_of_mem_erase hi).symm⟩)
    (fun i z => g i * φ z) fun t s => by
      rw [insert_erase (mem_univ k)]
      have h1 := congrFun hg (t • u + s • v)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h1
      rw [← h1]
      refine sum_congr rfl fun i _ => ?_
      show _ = g i * φ ((t • u + s • v) ⬝ᵥ x i)
      simp [mul_comm]
  change (Δ_[h])^[_] (g k • φ) = 0 at H
  rw [fwdDiff_iter_const_smul] at H
  exact (smul_eq_zero.1 H).resolve_left hgk

theorem not_indep_of_poly (φ : ℝ → ℝ) (hp : IsPolynomialFunction φ) : ¬ IndependentFor φ := by
  obtain ⟨p, hp⟩ := hp
  intro hind
  have hx : NonProportional fun j : Fin (p.natDegree + 2) => ![1, (j : ℝ)] := by
    refine ⟨fun i h => by simpa using congrFun h 0, fun i j hij α h => hij (Fin.ext ?_)⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    simpa [← h0] using h1
  have hli := Fintype.linearIndependent_iff.1 (hind _ _ _ hx)
    (fun j => (-1) ^ (p.natDegree + 1 - j) * (p.natDegree + 1).choose j) ?_ (Fin.last _)
  · simp at hli
  funext w
  have h0 := congrFun (fwdDiff_iter_eq_zero_of_degree_lt
    (P := p.comp (C (w 1) * X + C (w 0))) (n := p.natDegree + 1)
    (Nat.lt_succ_of_le (natDegree_comp_le.trans (mul_le_of_le_one_right' natDegree_linear_le)))) 0
  rw [fwdDiff_iter_eq_sum_shift, ← Fin.sum_univ_eq_sum_range] at h0
  simpa [hp, Fin.sum_univ_two, add_comm (w 0)] using h0

lemma not_poly_of_tendsto (φ : ℝ → ℝ) (h0 : Filter.Tendsto φ Filter.atBot (nhds 0)) (z : ℝ)
    (hz : φ z ≠ 0) : ¬ IsPolynomialFunction φ := by
  rintro ⟨p, hp⟩
  have h := leadingCoeff_eq_zero.1 ((p.comp (-X)).tendsto_nhds_iff.1
    ((h0.comp Filter.tendsto_neg_atTop_atBot).congr fun x => by simp [hp])).1
  exact hz (by simpa [hp] using congrArg (eval (-z)) h)

/-- The six points `±(1,0), ±(0,1), ±(1,1)`. -/
def pts6 : Fin 6 → Fin 2 → ℝ :=
  ![![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![-1, -1]]

/-- A linear relation on the six points. -/
lemma fails (φ : ℝ → ℝ) (c : Fin 6 → ℝ) (hc : c 0 ≠ 0)
    (h : ∀ w : Fin 2 → ℝ, ∑ i, c i * φ (∑ k, w k * pts6 i k) = 0) : FailsFor φ := by
  refine ⟨6, 2, pts6, fun i => by fin_cases i <;> simp [pts6], fun i j hij α hα h' => ?_,
    fun hli => hc (Fintype.linearIndependent_iff.1 hli c (funext fun w => by simpa using h w) 0)⟩
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  fin_cases i <;> fin_cases j <;> simp [pts6] at hij h0 h1 <;> linarith

/-- A function with `φ z - φ (-z) = z` fails on the six points. -/
lemma fails_of_odd_part (φ : ℝ → ℝ) (hφ : ∀ z, φ z - φ (-z) = z) : FailsFor φ :=
  fails φ ![1, -1, 1, -1, -1, 1] one_ne_zero fun w => by
    have e := hφ (w 0 + w 1)
    rw [neg_add] at e
    simp [Fin.sum_univ_succ, pts6]
    linarith [hφ (w 0), hφ (w 1)]

/-- A function with `φ z + φ (-z) = 1` fails on the six points. -/
lemma fails_of_even_part (φ : ℝ → ℝ) (hφ : ∀ z, φ z + φ (-z) = 1) : FailsFor φ :=
  fails φ ![1, 1, -1, -1, 0, 0] one_ne_zero fun w => by
    simp [Fin.sum_univ_succ, pts6]
    linarith [hφ (w 0), hφ (w 1)]

theorem main : type_of% @OMA.S_mo_336543_c2.main :=
  ⟨fun φ hc => ⟨fun h hp => not_indep_of_poly φ hp h, indep_of_not_poly φ hc⟩,
    indep_of_not_poly _ ((by fun_prop : Continuous fun z => 1 + Real.exp z).log fun z => by positivity)
      (not_poly_of_tendsto _ (by simpa using (Real.tendsto_exp_atBot.const_add 1).log (by norm_num))
        0 (by norm_num)),
    indep_of_not_poly _ (continuous_const.max continuous_id)
      (not_poly_of_tendsto _ (tendsto_const_nhds.congr' ((Filter.eventually_le_atBot 0).mono
        fun z hz => (max_eq_left hz).symm)) 1 (by norm_num)),
    indep_of_not_poly _ (continuous_const.div (by fun_prop) fun z => by positivity)
      (not_poly_of_tendsto _ (Real.tendsto_sigmoid_atBot.congr fun z => (one_div _).symm)
        0 (by norm_num)),
    fails_of_odd_part _ fun z => by
      rw [show 1 + Real.exp z = Real.exp z * (1 + Real.exp (-z)) by
          rw [mul_add, ← Real.exp_add]; simp [add_comm],
        Real.log_mul (by positivity) (by positivity), Real.log_exp, add_sub_cancel_right],
    fails_of_odd_part _ fun z => by rw [max_comm, max_comm 0]; exact max_zero_sub_eq_self z,
    fails_of_even_part _ fun z => by
      simp only [one_div, ← Real.sigmoid_def, Real.sigmoid_neg, add_sub_cancel]⟩

end OMA.P_mo_336543_c2

theorem OMA.solution : type_of% @OMA.S_mo_336543_c2.main := OMA.P_mo_336543_c2.main
