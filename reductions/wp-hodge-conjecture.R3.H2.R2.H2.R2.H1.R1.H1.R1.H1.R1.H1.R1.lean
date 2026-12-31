import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Root formalization by @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/410345
/-!
# Countable parameter tests for primitive detection

Test each candidate only on a fixed countable dense subset of the
parameter simplex. The set may be chosen before the projection or
the test sequences. This concerns the parameters, not the matrices.

If arbitrary tests defeat the menu, one real projection avoids all
polynomial hits on all the test sequences at once. H2 passes finite
avoidance to a prescribed dense set near each limit point. H3 selects
a single sequence avoiding each nonzero form eventually, although the
field of coefficients is uncountable. The finite specialization argument
then makes the new sequences defeat the menu off a meagre set.
-/
noncomputable section
open OMA.S_wp_hodge_conjecture
open Set Filter Module
open scoped Classical Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let I := fun (l : ℕ) (c : Chain (2*l) E) => ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ η, OffDiagonalTest X d l η → period η c = 0
  ∀ k : ℕ, d = 2*k+2 →
  ∀ α : Chain 2 E →ₗ[ℚ] ℚ, Z α → (∃ z : Chain 2 E, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) →
  ∀ a, I (k+1) a → (∃ b, ChainIn X b ∧ boundary (2*k) b = cap k α a) →
  ∀ F : Chain (2*(k+1)) E →ₗ[ℚ] ℚ,
    (∀ e, ChainIn X e → F (boundary (2*(k+1)) e) = 0) →
    F a ≠ 0 →
    ∀ ψ : Chain (2*(k+1)) E →ₗ[ℚ] ℚ, (∀ c, IsCycle c → ψ c = F c) →
      ∃ D : Set (BarySimplex (2*(k+1))), D.Countable ∧ Dense D ∧
      ∃ s : ℕ → Simplex (2*(k+1)) E,
        (∀ i, (∀ t, s i t ∈ X) ∧ ψ (Finsupp.single (s i) 1) ≠ 0) ∧
        ∀ (t : ℕ → ℕ → BarySimplex (2*(k+1))) (x : ℕ → BarySimplex (2*(k+1))),
          (∀ i a, t i a ∈ D) →
          (∀ i, Tendsto (t i) atTop (𝓝 (x i))) →
          ∀ z : ℕ → ℕ → Fin (n+1) → ℂ,
            (∀ i a, z i a ≠ 0 ∧ projPt (z i a) = s i (t i a)) →
            ¬ IsMeagre {A : Fin ((k+1)+2) × Fin (n+1) → ℝ |
              ∃ (i d : ℕ) (P : MvPolynomial (Fin ((k+1)+2)) ℂ),
                P ≠ 0 ∧ P.IsHomogeneous d ∧ Set.Infinite {a |
                  MvPolynomial.eval (fun j => ∑ l, (A (j,l) : ℂ) * z i a l) P = 0}}

def H2 : Prop :=
  ∀ (r n m : ℕ) (s : Simplex r (HSpace n)) (x : BarySimplex r)
    (D : Set (BarySimplex r)), Dense D →
    (∀ y, ∃ z, z ≠ 0 ∧ projPt z = s y) →
    ∀ (L : Fin m → Fin (n+1) → ℂ) (t : ℕ → BarySimplex r),
      Tendsto t atTop (𝓝 x) →
    ∀ z : ℕ → Fin (n+1) → ℂ, (∀ a, z a ≠ 0 ∧ projPt (z a) = s (t a)) →
    (∀ d (P : MvPolynomial (Fin m) ℂ), P ≠ 0 → P.IsHomogeneous d →
      ¬ Set.Infinite {a | MvPolynomial.eval (fun j => ∑ l, L j l * z a l) P = 0}) →
    ∀ ε : ℝ, 0 < ε → ∀ F : Finset (MvPolynomial (Fin m) ℂ),
      (∀ P ∈ F, P ≠ 0 ∧ ∃ d, P.IsHomogeneous d) →
      ∃ y ∈ D, dist y x < ε ∧ ∃ v, v ≠ 0 ∧ projPt v = s y ∧
        ∀ P ∈ F, MvPolynomial.eval (fun j => ∑ l, L j l * v l) P ≠ 0

def H3 : Prop :=
  ∀ (m : ℕ) (U : ℕ → Set (Fin m → ℂ)),
    (∀ a, ∀ F : Finset (MvPolynomial (Fin m) ℂ),
      (∀ P ∈ F, P ≠ 0 ∧ ∃ d, P.IsHomogeneous d) →
      ∃ v ∈ U a, ∀ P ∈ F, MvPolynomial.eval v P ≠ 0) →
    ∃ v : ℕ → Fin m → ℂ, (∀ a, v a ∈ U a) ∧
      ∀ d (P : MvPolynomial (Fin m) ℂ), P ≠ 0 → P.IsHomogeneous d →
      ¬ Set.Infinite {a | MvPolynomial.eval (v a) P = 0}

section
open MvPolynomial
private theorem real_zero_meagre {σ : Type} [Fintype σ]
    (P : MvPolynomial σ ℂ) (hP : P ≠ 0) :
    IsMeagre {A : σ → ℝ | eval (fun i => (A i : ℂ)) P = 0} := by
  have cl : IsClosed {A : σ → ℝ | eval (fun i => (A i : ℂ)) P = 0} :=
    isClosed_eq ((continuous_eval P).comp (continuous_pi fun i =>
      Complex.continuous_ofReal.comp (continuous_apply i))) continuous_const
  apply IsNowhereDense.isMeagre
  apply cl.isNowhereDense_iff.mpr
  apply Set.eq_empty_of_forall_notMem
  intro A hA
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA)
  apply hP
  apply MvPolynomial.funext_set (fun i => Complex.ofReal '' Metric.ball (A i) r)
  · intro i
    apply Set.Infinite.image Complex.ofReal_injective.injOn
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  intro x hx
  choose y hy he using fun i => hx i (Set.mem_univ i)
  rw [map_zero, ← show (fun i => (y i : ℂ)) = x from funext he]
  apply sub
  exact Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr fun i => hy i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b0a2b97c1c18e3f7392090983fe751d69109846f/reductions/wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.lean#L66-L82 (via LTS Wiki)
private lemma separating_minor {M N : Type} [Fintype M] [Fintype N] [DecidableEq M]
    (f : M → N → ℂ) (h : LinearIndependent ℂ f) :
    ∃ a : M → N, (Matrix.of (fun i j => f j (a i))).det ≠ 0 := by
  classical
  let A : Matrix N M ℂ := Matrix.of (fun i j => f j i)
  obtain ⟨I, a, inj, span, indep⟩ := exists_linearIndependent' ℂ A.row
  let _ := Fintype.ofInjective a inj
  have card : Fintype.card M = Fintype.card I := by
    have hm : LinearIndependent ℂ A.col := h
    rw [linearIndependent_iff_card_eq_finrank_span.mp hm,
      linearIndependent_iff_card_eq_finrank_span.mp indep, Set.finrank, Set.finrank, span,
      ← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_row]
  let e := Fintype.equivOfCardEq card
  refine ⟨a ∘ e, ?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  exact Matrix.linearIndependent_rows_iff_isUnit.mp (indep.comp e e.injective)

private lemma polynomial_family {σ M N : Type} [Fintype σ] [Fintype M] [Fintype N]
    [DecidableEq M] (P : M → N → MvPolynomial σ ℂ) (x : σ → ℂ)
    (h : LinearIndependent ℂ (fun j i => eval x (P j i))) :
    IsMeagre {A : σ → ℝ | ¬ LinearIndependent ℂ
      (fun j i => eval (fun l => (A l : ℂ)) (P j i))} := by
  obtain ⟨a, ne⟩ := separating_minor _ h
  let Q := (Matrix.of (fun i j => P j (a i))).det
  have val (b : σ → ℂ) : eval b Q =
      (Matrix.of (fun i j => eval b (P j (a i)))).det := by
    unfold Q
    rw [RingHom.map_det]
    rfl
  have hQ : Q ≠ 0 := by
    intro z
    apply ne
    rw [← val, z, map_zero]
  refine (real_zero_meagre Q hQ).mono ?_
  intro A bad
  change eval (fun i => (A i : ℂ)) Q = 0
  rw [val]
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro hi
  exact bad (hi.of_comp (LinearMap.funLeft ℂ ℂ a))

private lemma projection_eval {m n : ℕ} (v : Fin n → ℂ)
    (P : MvPolynomial (Fin m) ℂ) (A : Fin m × Fin n → ℂ) :
    eval A (aeval (fun j => ∑ l, X (j,l) * C (v l) : Fin m →
      MvPolynomial (Fin m × Fin n) ℂ) P) =
    eval (fun j => ∑ l, A (j,l) * v l) P := by
  rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
  simp only [aeval_eq_eval, map_sum, map_mul, eval_X, eval_C]

lemma specialization : OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro n m d z S L sep
  let V := homogeneousSubmodule (Fin m) ℂ d
  have : Module.Finite ℂ V := Module.Finite.of_fg
    (homogeneousSubmodule_fg (Fin m) ℂ d)
  let b := finBasis ℂ V
  let E (A : Fin m × Fin n → ℂ) : V →ₗ[ℂ] (S → ℂ) :=
    LinearMap.pi fun a : S =>
      (aeval (fun j => ∑ l, A (j,l) * z a l) :
        MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ).toLinearMap.comp V.subtype
  let x := fun p : Fin m × Fin n => L p.1 p.2
  have hker : LinearMap.ker (E x) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro P hp
    apply Subtype.ext
    exact sep P.val P.property (fun a ha => congrFun hp ⟨a,ha⟩)
  let Q (j : Fin (finrank ℂ V)) (a : S) : MvPolynomial (Fin m × Fin n) ℂ :=
    aeval (fun i => ∑ l, X (i,l) * C (z a l)) (b j).val
  have heq (A : Fin m × Fin n → ℂ) :
      (fun j a => eval A (Q j a)) = E A ∘ b := by
    funext j a
    exact projection_eval (z a) (b j).val A
  have hi : LinearIndependent ℂ (fun j a => eval x (Q j a)) := by
    rw [heq]
    exact b.linearIndependent.map' _ hker
  refine (polynomial_family Q x hi).mono ?_
  rintro A ⟨P,np,hp,hv⟩
  let y := fun i => (A i : ℂ)
  change ¬ LinearIndependent ℂ (fun j a => eval y (Q j a))
  rw [heq]
  intro h
  have inj : Function.Injective (E y) := by
    have aux := b.injective_constr_of_linearIndependent (R₂ := ℂ) h
    rw [Function.comp_def, b.constr_self] at aux
    exact aux
  have eq : E y (⟨P,hp⟩ : V) = E y 0 := by
    rw [map_zero]
    funext a
    exact hv a a.property
  exact np (congrArg Subtype.val (inj eq))

end

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro menu approx thin n d X hX E Z cap I k hk α hz hα a ha hc F hb hn ψ hψ
  obtain ⟨D,_,dense,s,hs,rich⟩ := menu n d X hX k hk α hz hα a ha hc F hb hn ψ hψ
  refine ⟨s,hs,?_⟩
  intro t x ht z lz small
  obtain ⟨A,bad⟩ := (dense_of_mem_residual small).nonempty
  let L := fun j l => (A (j,l) : ℂ)
  let W := BarySimplex (2*(k+1))
  let ρ := fun a : ℕ => (1:ℝ) / (↑a + 1)
  have pos (a : ℕ) : 0 < ρ a := by unfold ρ; positivity
  have close : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U (i a : ℕ) := {w : Fin ((k+1)+2) → ℂ | ∃ y ∈ D, dist y (x i) < ρ a ∧
    ∃ v, v ≠ 0 ∧ projPt v = s i y ∧ (fun j => ∑ l, L j l * v l) = w}
  have possible (i : ℕ) := thin ((k+1)+2) (U i) (by
    intro a T hT
    have lift (y : W) : ∃ v, v ≠ 0 ∧ projPt v = s i y := by
      obtain ⟨_,_,he⟩ := hX.1
      obtain ⟨v,nv,eq,_⟩ := (he _).mp ((hs i).1 y)
      exact ⟨v,nv,eq⟩
    obtain ⟨y,hy,dy,v,nv,eq,avoid⟩ := approx _ _ _ (s i) (x i) D dense lift L
      (t i) (ht i) (z i) (lz i) (fun e P np hp hits => bad ⟨i,e,P,np,hp,hits⟩)
      _ (pos a) T hT
    exact ⟨_,⟨y,hy,dy,v,nv,eq,rfl⟩,avoid⟩)
  choose w hw avoid using possible
  choose y hy dy v nv eq row using hw
  have conv (i : ℕ) : Tendsto (y i) atTop (𝓝 (x i)) := by
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun a => (dy i a).le) close)
  apply rich y x hy conv v (fun i a => ⟨nv i a,eq i a⟩)
  have exc (i : ℕ) := OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1.exceptional specialization (v i) L (by
    intro e P np hp hits
    apply avoid i e P np hp
    exact hits.mono (fun a ha => by
      change MvPolynomial.eval (w i a) P = 0
      rw [← row i a]
      exact ha))
  exact (isMeagre_iUnion exc).mono (fun _ h => mem_iUnion.mpr h)

end OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
