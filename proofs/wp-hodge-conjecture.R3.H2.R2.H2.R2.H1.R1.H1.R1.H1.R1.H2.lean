import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1

-- Credit: @sashaMSU

open MvPolynomial in
set_option maxHeartbeats 800000 in
private theorem realZeros {ι : Type} (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    IsMeagre {a : ι → ℝ | eval (fun i => (a i : ℂ)) p = 0} := by
  have hc : Continuous (fun a : ι → ℝ => eval (fun i => (a i : ℂ)) p) :=
    p.continuous_eval.comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  apply IsNowhereDense.isMeagre
  unfold IsNowhereDense
  rw [(isClosed_eq hc continuous_const).closure_eq, Set.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_interior_iff_mem_nhds, nhds_pi, Filter.mem_pi] at ha
  obtain ⟨I, -, t, ht, h⟩ := ha
  apply hp
  apply MvPolynomial.funext_set (fun i => Complex.ofReal '' t i)
    (fun i => (infinite_of_mem_nhds _ (ht i)).image Complex.ofReal_injective.injOn)
  intro x hx
  choose r hr he using fun i => hx i (Set.mem_univ i)
  rw [← funext he, map_zero]
  exact h (show r ∈ I.pi t from fun i _ => hr i)

open MvPolynomial in
private lemma projected_eval {n m : ℕ} (z : Fin n → ℂ) (A : Fin m × Fin n → ℂ)
    (p : MvPolynomial (Fin m) ℂ) :
    eval A (eval₂ C (fun j : Fin m => ∑ l, X (j,l) * C (z l)) p) =
      eval (fun j => ∑ l, A (j,l) * z l) p := by
  rw [← MvPolynomial.eval_assoc]
  apply congrArg (fun f : Fin m → ℂ => eval f p)
  funext j
  simp only [Function.comp_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]

open MvPolynomial in
private theorem polynomial_test {I S V : Type} [Fintype S] [DecidableEq S]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (E : (I → ℂ) → V →ₗ[ℂ] (S → ℂ))
    (P : S → V → MvPolynomial I ℂ)
    (ev : ∀ a q A, eval A (P a q) = E A q a)
    (u : I → ℂ) (hu : (E u).ker = ⊥) :
    ∃ D : MvPolynomial I ℂ, D ≠ 0 ∧ ∀ A : I → ℂ, eval A D ≠ 0 →
      ∀ q : V, E A q = 0 → q = 0 := by
  classical
  obtain ⟨g, hg⟩ := (E u).exists_leftInverse_of_injective hu
  let b := Module.finBasis ℂ V
  let c := Pi.basisFun ℂ S
  let B := LinearMap.toMatrix c b g
  let M : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) (MvPolynomial I ℂ) :=
    Matrix.of fun i j => ∑ a : S, C (B i a) * P a (b j)
  have det (A : I → ℂ) :
      eval A M.det = (LinearMap.toMatrix b b (g.comp (E A))).det := by
    rw [RingHom.map_det, LinearMap.toMatrix_comp b c b]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    change eval A (∑ a : S, C (B i a) * P a (b j)) =
      (B * LinearMap.toMatrix b c (E A)) i j
    rw [map_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, MvPolynomial.eval_C, LinearMap.toMatrix_apply b c]
    exact congrArg (B i a * ·) (ev a (b j) A)
  have hn : M.det ≠ 0 := by
    intro he
    have e := det u
    rw [he, map_zero, hg, LinearMap.toMatrix_id, Matrix.det_one] at e
    exact zero_ne_one e
  refine ⟨M.det, hn, ?_⟩
  intro A h q hq
  rw [det] at h
  have hk := isUnit_iff_ne_zero.mpr h
  rw [← Matrix.isUnit_iff_isUnit_det, LinearMap.isUnit_toMatrix_iff,
    LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot'] at hk
  exact hk q (by rw [LinearMap.comp_apply, hq, map_zero])

open MvPolynomial in
-- Package evaluation once so proofs of linearity need no expansion of a projected sum.
private noncomputable def sample {m : ℕ} {S : Type} (V : Submodule ℂ (MvPolynomial (Fin m) ℂ))
    (x : S → Fin m → ℂ) : V →ₗ[ℂ] (S → ℂ) where
  toFun p a := eval (x a) p.val
  map_add' p q := by
    funext a
    change eval (x a) (p.val + q.val) = eval (x a) p.val + eval (x a) q.val
    rw [map_add]
  map_smul' c p := by
    funext a
    change eval (x a) (c • p.val) = c * eval (x a) p.val
    rw [smul_eval]

open MvPolynomial in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro n m d z S L h
  let V := homogeneousSubmodule (Fin m) ℂ d
  have : Module.Finite ℂ V := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin m) ℂ d)
  let I := Fin m × Fin n
  let E (A : I → ℂ) : V →ₗ[ℂ] (S → ℂ) :=
    sample V (fun a j => ∑ l, A (j,l) * z a l)
  -- Rewrite at the level of evaluations before reducing polynomial expressions.
  have app (A : I → ℂ) (q : V) (a : S) :
      E A q a = eval (fun j => ∑ l, A (j,l) * z a l) q.val := rfl
  let u : I → ℂ := Function.uncurry L
  have hu : (E u).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun p hp => Subtype.ext ?_
    apply h p.val p.property
    intro a ha
    have hh := app u p ⟨a,ha⟩
    rw [hp, Pi.zero_apply] at hh
    exact hh.symm
  let P (a : S) (q : V) : MvPolynomial I ℂ :=
    eval₂ C (fun j => ∑ l, X (j,l) * C (z a l)) q.val
  obtain ⟨D,hD,test⟩ := polynomial_test E P
    (fun a q A => (projected_eval (z a) A q.val).trans (app A q a).symm) u hu
  refine IsMeagre.mono ?_ (realZeros D hD)
  rintro A ⟨p,hp,hd,hz⟩
  let r : I → ℂ := fun i => A i
  change eval r D = 0
  by_contra he
  let q : V := ⟨p,hd⟩
  have hq : E r q = 0 := by
    funext a
    rw [app, Pi.zero_apply]
    exact hz a a.property
  exact hp (congrArg Subtype.val (test r he q hq))

