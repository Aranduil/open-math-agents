import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1

namespace OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2

private def dual (x u : ℂ) : TrivSqZeroExt ℂ ℂ := ⟨x, u⟩

private lemma aeval_dual_eq (P : Polynomial ℂ) (x u : ℂ) :
    Polynomial.aeval (dual x u) P = dual (P.eval x) (P.derivative.eval x * u) := by
  have mul_X_step : ∀ p : Polynomial ℂ,
      Polynomial.aeval (dual x u) p = dual (p.eval x) (p.derivative.eval x * u) →
      Polynomial.aeval (dual x u) (p * Polynomial.X) =
        dual ((p * Polynomial.X).eval x) ((p * Polynomial.X).derivative.eval x * u) := by
    intro p hp
    rw [map_mul]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, hp, Polynomial.aeval_X]
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
      rfl
    · rw [TrivSqZeroExt.snd_mul, hp, Polynomial.aeval_X]
      have opp (a b : ℂ) : MulOpposite.op a • b = b * a := rfl
      change p.eval x • u + MulOpposite.op x • (p.derivative.eval x * u) =
        (p * Polynomial.X).derivative.eval x * u
      simp only [smul_eq_mul, opp, Polynomial.derivative_mul, Polynomial.derivative_X,
        mul_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      ring
  induction P using Polynomial.induction_on with
  | C a =>
    apply TrivSqZeroExt.ext
    · simp only [Polynomial.aeval_C, Polynomial.eval_C]
      rfl
    · simp only [Polynomial.aeval_C, Polynomial.derivative_C, Polynomial.eval_zero, zero_mul]
      rfl
  | add p q hp hq =>
    rw [map_add]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_add, hp, hq]
      simp only [Polynomial.eval_add]
      rfl
    · rw [TrivSqZeroExt.snd_add, hp, hq]
      change p.derivative.eval x * u + q.derivative.eval x * u =
        (p + q).derivative.eval x * u
      simp only [Polynomial.derivative_add, Polynomial.eval_add, add_mul]
  | monomial n a ih =>
    simpa [pow_succ, mul_assoc] using mul_X_step (Polynomial.C a * Polynomial.X ^ n) ih

private lemma iterate_derivative_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : Polynomial R) (k : ℕ) :
    (Polynomial.derivative^[k] p).map φ = Polynomial.derivative^[k] (p.map φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← Polynomial.derivative_map, ih]

private lemma iterate_derivative_add {R : Type*} [CommSemiring R] (k : ℕ)
    (p q : Polynomial R) :
    Polynomial.derivative^[k] (p + q) =
      Polynomial.derivative^[k] p + Polynomial.derivative^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, Polynomial.derivative_add]

private lemma iterate_derivative_sub {R : Type*} [CommRing R] (k : ℕ)
    (p q : Polynomial R) :
    Polynomial.derivative^[k] (p - q) =
      Polynomial.derivative^[k] p - Polynomial.derivative^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, Polynomial.derivative_sub]

private lemma iterate_derivative_sum {R ι : Type*} [CommSemiring R] (k : ℕ)
    (s : Finset ι) (f : ι → Polynomial R) :
    Polynomial.derivative^[k] (∑ j ∈ s, f j) =
      ∑ j ∈ s, Polynomial.derivative^[k] (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, iterate_derivative_add, ih]

private lemma iterate_derivative_C_mul {R : Type*} [CommSemiring R] (k : ℕ)
    (a : R) (p : Polynomial R) :
    Polynomial.derivative^[k] (Polynomial.C a * p) =
      Polynomial.C a * Polynomial.derivative^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Polynomial.derivative_C_mul]

private lemma iterate_derivative_X_pow_self (n : ℕ) :
    Polynomial.derivative^[n] (Polynomial.X ^ n : Polynomial ℂ) =
      Polynomial.C (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow,
      Nat.add_sub_cancel, iterate_derivative_C_mul, ih, ← map_mul, Nat.factorial_succ]
    push_cast
    ring_nf

private lemma iterate_derivative_X_pow_of_lt {k n : ℕ} (h : n < k) :
    Polynomial.derivative^[k] (Polynomial.X ^ n : Polynomial ℂ) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero => simp
    | succ m =>
      rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel,
        iterate_derivative_C_mul, ih (by omega), mul_zero]

end OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  intro σ i r e b f
  let g : Polynomial (MvPolynomial (Fin r) ℂ) :=
    Polynomial.X ^ e - ∑ j : Fin e, Polynomial.C (f j) * Polynomial.X ^ j.val
  let lift : Polynomial (MvPolynomial (Fin r) ℂ) →+* MvPolynomial σ ℂ :=
    Polynomial.eval₂RingHom (MvPolynomial.rename b).toRingHom (MvPolynomial.X i)
  refine ⟨(Finset.range e).image (fun k => lift (Polynomial.derivative^[k] g)), ?_⟩
  intro z v hz hv hQ
  let h : Polynomial ℂ := g.map (MvPolynomial.eval (z ∘ b))
  have h_eq : h =
      Polynomial.X ^ e -
        ∑ j : Fin e, Polynomial.C (MvPolynomial.eval (z ∘ b) (f j)) * Polynomial.X ^ j.val := by
    simp [h, g, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  have h_eval : h.eval (z i) = 0 := by
    rw [h_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact sub_eq_zero.mpr hz
  have h_deriv_e : Polynomial.derivative^[e] h = Polynomial.C (e.factorial : ℂ) := by
    rw [h_eq,
      OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2.iterate_derivative_sub,
      OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2.iterate_derivative_X_pow_self,
      OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2.iterate_derivative_sum]
    have hsum :
        (∑ j : Fin e,
          Polynomial.derivative^[e]
            (Polynomial.C (MvPolynomial.eval (z ∘ b) (f j)) * Polynomial.X ^ j.val)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2.iterate_derivative_C_mul,
        OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2.iterate_derivative_X_pow_of_lt j.isLt,
        mul_zero]
    rw [hsum, sub_zero]
  have h_ne : (Polynomial.derivative^[e] h).eval (z i) ≠ 0 := by
    rw [h_deriv_e, Polynomial.eval_C]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)
  have ⟨k, hke, hk0, hk1⟩ :
      ∃ k < e, (Polynomial.derivative^[k] h).eval (z i) = 0 ∧
        (Polynomial.derivative^[k + 1] h).eval (z i) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ n ≤ e, (Polynomial.derivative^[n] h).eval (z i) = 0 := by
      intro n
      induction n with
      | zero =>
        intro _
        simpa using h_eval
      | succ m ih =>
        intro hm
        exact hnone m (by omega) (ih (by omega))
    exact h_ne (hall e le_rfl)
  let q : Polynomial (MvPolynomial (Fin r) ℂ) := Polynomial.derivative^[k] g
  let p : MvPolynomial σ ℂ := lift q
  have hpQ : p ∈ (Finset.range e).image (fun m => lift (Polynomial.derivative^[m] g)) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hke, rfl⟩
  have hq_map : q.map (MvPolynomial.eval (z ∘ b)) = Polynomial.derivative^[k] h :=
    OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2.iterate_derivative_map
      (MvPolynomial.eval (z ∘ b)) g k
  have heval_lift : ∀ Qp : Polynomial (MvPolynomial (Fin r) ℂ),
      MvPolynomial.eval z (lift Qp) = (Qp.map (MvPolynomial.eval (z ∘ b))).eval (z i) := by
    intro Qp
    change MvPolynomial.eval z
        (Polynomial.eval₂ (MvPolynomial.rename b).toRingHom (MvPolynomial.X i) Qp) = _
    rw [Polynomial.hom_eval₂, MvPolynomial.eval_X, Polynomial.eval_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro a
      simp
  have hpz : MvPolynomial.eval z p = 0 := by
    rw [heval_lift q, hq_map]
    exact hk0
  let w : σ → TrivSqZeroExt ℂ ℂ :=
    fun l => OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2.dual (z l) (v l)
  have haeval0 : MvPolynomial.aeval w p = 0 := hQ p hpQ hpz
  have haeval_lift : ∀ Qp : Polynomial (MvPolynomial (Fin r) ℂ),
      MvPolynomial.aeval w (lift Qp) =
        Polynomial.aeval (w i) (Qp.map (MvPolynomial.eval (z ∘ b))) := by
    intro Qp
    change (MvPolynomial.aeval w).toRingHom
        (Polynomial.eval₂ (MvPolynomial.rename b).toRingHom (MvPolynomial.X i) Qp) = _
    rw [Polynomial.hom_eval₂]
    have hX : (MvPolynomial.aeval (R := ℂ) w).toRingHom (MvPolynomial.X i : MvPolynomial σ ℂ) = w i :=
      MvPolynomial.aeval_X w i
    rw [hX, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro a
      change MvPolynomial.aeval w (MvPolynomial.rename b (MvPolynomial.X a)) =
        algebraMap ℂ (TrivSqZeroExt ℂ ℂ) (MvPolynomial.eval (z ∘ b) (MvPolynomial.X a))
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      apply TrivSqZeroExt.ext
      · rfl
      · change v (b a) = 0
        exact hv a
  rw [haeval_lift q, hq_map] at haeval0
  change Polynomial.aeval
      (OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2.dual (z i) (v i))
      (Polynomial.derivative^[k] h) = 0 at haeval0
  rw [OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2.aeval_dual_eq] at haeval0
  have hsnd : ((Polynomial.derivative^[k] h).derivative).eval (z i) * v i = 0 := by
    simpa [OMA.P_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H2.dual] using
      congrArg TrivSqZeroExt.snd haeval0
  rw [← Function.iterate_succ_apply' (Polynomial.derivative (R := ℂ)) k h] at hsnd
  exact (mul_eq_zero.mp hsnd).resolve_left hk1
