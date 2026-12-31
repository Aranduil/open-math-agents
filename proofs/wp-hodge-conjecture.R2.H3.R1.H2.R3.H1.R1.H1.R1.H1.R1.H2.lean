import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @drdedge. Structural incidence criterion by @William7743.
-- Root statement by @Hennyrick.
/-!
# Effective homogeneous decomposition from prescribed pure powers

Fix r equations of degree e in n+1 variables whose restrictions to
an injectively parametrized r-plane are the r pure coordinate powers.
Choose quotient rows of full rank annihilating that plane. At every
degree above r(e−1), pullback to the plane reduces the decomposition
to the pigeonhole principle on monomials. Lift those multiples back,
then divide the vanishing remainder by the independent rows. Both
sets of multipliers are homogeneous in the appropriate degrees.
No Nullstellensatz or choice of a degree depending on coefficients
is needed here.
-/
namespace ReverseAlg
open MvPolynomial Module
theorem quotientRows {n j : ℕ} (hn : j+1 ≤ n)
    (K : (Fin (n-j) → ℂ) →ₗ[ℂ] Fin (n+1) → ℂ) (hk : Function.Injective K) :
    ∃ L : Fin (j+1) × Fin (n+1) → ℂ,
      Function.Surjective (fun (x : Fin (n+1) → ℂ) (r : Fin (j+1)) => ∑ i, L (r,i) * x i) ∧
      ∀ x : Fin (n+1) → ℂ, (∀ r, ∑ i, L (r,i) * x i = 0) ↔ x ∈ K.range := by
  let V := Fin (n+1) → ℂ
  have hd : finrank ℂ (V ⧸ K.range) = finrank ℂ (Fin (j+1) → ℂ) := by
    have h := K.range.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hk,finrank_pi,finrank_pi,Fintype.card_fin,
      Fintype.card_fin] at h
    unfold V
    rw [finrank_pi,Fintype.card_fin]
    omega
  let E := LinearEquiv.ofFinrankEq _ _ hd
  let A := E.toLinearMap.comp K.range.mkQ
  let L (p : Fin (j+1) × Fin (n+1)) := LinearMap.toMatrix' A p.1 p.2
  have eq (x : Fin (n+1) → ℂ) : (fun r => ∑ i, L (r,i) * x i) = E (K.range.mkQ x) :=
    LinearMap.toMatrix'_mulVec A x
  refine ⟨L,?_,?_⟩
  · exact (show (fun (x : Fin (n+1) → ℂ) r => ∑ i, L (r,i) * x i) = E ∘ K.range.mkQ
      from funext eq).symm ▸ E.surjective.comp K.range.mkQ_surjective
  · intro x
    rw [← Submodule.Quotient.mk_eq_zero K.range,← Submodule.mkQ_apply,
      ← E.map_eq_zero_iff,← eq]
    exact ⟨fun h => funext h,fun h r => congrFun h r⟩

theorem component_mul {σ : Type} {g : MvPolynomial σ ℂ} {e : ℕ}
    (hg : g.IsHomogeneous e) (d : ℕ) (a : MvPolynomial σ ℂ) :
    homogeneousComponent (d+e) (a*g) = g * homogeneousComponent d a := by
  induction a using MvPolynomial.induction_on' with
  | monomial y c =>
    have h : (monomial y c).IsHomogeneous y.degree := isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem (h.mul hg), homogeneousComponent_of_mem h]
    simp [mul_ite,mul_comm]
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, mul_add]

theorem purePowers {J : Type} [Fintype J] {e d : ℕ}
    (hd : Fintype.card J * (e-1) < d)
    (p : MvPolynomial J ℂ) (hp : p.IsHomogeneous d) :
    ∃ a : J → MvPolynomial J ℂ, ∑ i, a i * (X i)^e = p := by
  classical
  apply Ideal.mem_span_range_iff_exists_fun.mp
  rw [← p.support_sum_monomial_coeff]
  apply Ideal.sum_mem
  intro y hy
  have h : ∃ i, e ≤ y i := by
    by_contra! hall
    have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show y i ≤ e-1 by specialize hall i; omega)
    have hd' : y.degree = d := by
      by_contra hne
      exact mem_support_iff.mp hy (hp.coeff_eq_zero hne)
    simp only [← Finsupp.degree_eq_sum,hd',Finset.sum_const,Finset.card_univ,smul_eq_mul] at hl
    omega
  obtain ⟨i,hi⟩ := h
  have hs : Finsupp.single i e ≤ y := Finsupp.single_le_iff.mpr hi
  have hw := tsub_add_cancel_of_le hs
  have hm : monomial y (coeff y p) = monomial (y - Finsupp.single i e) (coeff y p) * X i ^ e := by
    rw [← monomial_add_single,hw]
  rw [hm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)

theorem eval_substitute {J N : Type} (g : N → MvPolynomial J ℂ)
    (z : J → ℂ) (p : MvPolynomial N ℂ) :
    eval z (aeval g p) = eval (fun i => eval z (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact (eval_C c).trans (eval_C c).symm
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,aeval_X,eval_X,hp]

theorem linearSubstitution {J N : Type} [Fintype J]
    (A : (J → ℂ) →ₗ[ℂ] N → ℂ) :
    ∃ g : N → MvPolynomial J ℂ, (∀ i, (g i).IsHomogeneous 1) ∧
      ∀ z : J → ℂ, (fun i => eval z (g i)) = A z := by
  classical
  refine ⟨fun i => ∑ j, C (LinearMap.toMatrix' A i j) * X j,
    fun _ => IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _),?_⟩
  intro z
  simp only [map_sum, map_mul, eval_C, eval_X]
  exact LinearMap.toMatrix'_mulVec A z

theorem diff_mem_rows {N : Type} (I : Ideal (MvPolynomial N ℂ))
    (g : N → MvPolynomial N ℂ) (hg : ∀ i, X i - g i ∈ I)
    (p : MvPolynomial N ℂ) : p - aeval g p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    change C c - C c ∈ I
    simp
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,aeval_X]
    have he : p * X i - aeval g p * g i =
        (p - aeval g p) * X i + aeval g p * (X i - g i) := by ring
    rw [he]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hg i))

/-- A polynomial vanishing on the common kernel of independent rows
is a polynomial linear combination of the rows. -/
theorem rowDivision {R N : Type} [Fintype R] [Fintype N]
    (L : R × N → ℂ)
    (hs : Function.Surjective (fun (x : N → ℂ) (r : R) => ∑ i, L (r,i) * x i))
    (p : MvPolynomial N ℂ)
    (hp : ∀ x : N → ℂ, (∀ r, ∑ i, L (r,i) * x i = 0) → eval x p = 0) :
    ∃ a : R → MvPolynomial N ℂ,
      ∑ r, a r * (∑ i, C (L (r,i)) * X i) = p := by
  classical
  let A := Matrix.toLin' (Matrix.of fun r i => L (r,i))
  obtain ⟨S,hS⟩ := LinearMap.exists_rightInverse_of_surjective A
    (LinearMap.range_eq_top.mpr hs)
  let row (r) : MvPolynomial N ℂ := ∑ i, C (L (r,i)) * X i
  let g (i : N) := X i - ∑ r, C (LinearMap.toMatrix' S i r) * row r
  have hg (i : N) : X i - g i ∈ Ideal.span (Set.range row) := by
    rw [show X i - g i = _ from sub_sub_cancel (X i) _]
    exact Ideal.mem_span_range_iff_exists_fun.mpr
      ⟨fun r => C (LinearMap.toMatrix' S i r),rfl⟩
  have he (x : N → ℂ) : (fun i => eval x (g i)) = x - S (A x) := by
    simp only [g,row,map_sub,map_sum,map_mul,eval_C,eval_X]
    have h : (fun i => ∑ r, LinearMap.toMatrix' S i r * ∑ k, L (r,k) * x k) = S (A x) :=
      LinearMap.toMatrix'_mulVec S (A x)
    rw [← h]
    rfl
  have hz : aeval g p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_substitute,he,map_zero]
    apply hp
    have heq : A (x - S (A x)) = 0 := by
      rw [map_sub,show A (S (A x)) = A x from DFunLike.congr_fun hS _,sub_self]
    exact fun r => congrFun heq r
  have h := diff_mem_rows _ g hg p
  rw [hz,sub_zero] at h
  exact Ideal.mem_span_range_iff_exists_fun.mp h
/-- In degree strictly above the highest surviving degree of the pure-power
quotient, split every form into row multiples and equation multiples. -/
theorem critical {N J R : Type} [Fintype N] [Fintype J] [Fintype R]
    {e d : ℕ} (he : e ≤ d+1) (hd : Fintype.card J * (e-1) ≤ d)
    (K : (J → ℂ) →ₗ[ℂ] N → ℂ) (F : J → MvPolynomial N ℂ)
    (hk : Function.Injective K) (hf : ∀ i, (F i).IsHomogeneous e)
    (hm : ∀ t i, eval (K t) (F i) = t i ^ e)
    (L : R × N → ℂ)
    (hs : Function.Surjective (fun (x : N → ℂ) (r : R) => ∑ i, L (r,i) * x i))
    (hl : ∀ x : N → ℂ, (∀ r, ∑ i, L (r,i) * x i = 0) → x ∈ K.range)
    (p : MvPolynomial N ℂ) (hp : p.IsHomogeneous (d+1)) :
    ∃ (a : R → MvPolynomial N ℂ) (b : J → MvPolynomial N ℂ),
      (∀ r, (a r).IsHomogeneous d) ∧ (∀ i, (b i).IsHomogeneous (d+1-e)) ∧
      p = (∑ r, (∑ i, C (L (r,i)) * X i) * a r) + ∑ i, F i * b i := by
  obtain ⟨g,hg,eg⟩ := linearSubstitution K
  have hpk : (aeval g p).IsHomogeneous (d+1) := by
    simpa only [one_mul] using hp.aeval g hg
  obtain ⟨b,hb⟩ := purePowers (Nat.lt_succ_of_le hd) _ hpk
  obtain ⟨T,hT⟩ := LinearMap.exists_leftInverse_of_injective K (LinearMap.ker_eq_bot.mpr hk)
  obtain ⟨w,_,ew⟩ := linearSubstitution T
  let q := p - ∑ i, aeval w (b i) * F i
  have hq (x : N → ℂ) (hx : ∀ r, ∑ i, L (r,i) * x i = 0) : eval x q = 0 := by
    obtain ⟨t,rfl⟩ := hl x hx
    have heq : T (K t) = t := DFunLike.congr_fun hT t
    have h := congrArg (eval t) hb
    rw [eval_substitute,eg] at h
    simp only [map_sum,map_mul,map_pow,eval_X] at h
    simp only [q,map_sub,map_sum,map_mul,eval_substitute,ew,heq,hm,h,sub_self]
  obtain ⟨a,ha⟩ := rowDivision L hs q hq
  have hrepr : p = (∑ r, a r * (∑ i, C (L (r,i)) * X i)) + ∑ i, aeval w (b i) * F i :=
    (eq_add_of_sub_eq ha.symm)
  refine ⟨fun r => homogeneousComponent d (a r), fun i => homogeneousComponent (d+1-e) (aeval w (b i)),
    fun _ => homogeneousComponent_mem _ _,fun _ => homogeneousComponent_mem _ _,?_⟩
  have h := congrArg (homogeneousComponent (d+1)) hrepr
  rw [homogeneousComponent_eq_self hp,map_add,map_sum,map_sum] at h
  refine h.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_))
  · intro r _
    exact component_mul (IsHomogeneous.sum _ _ 1 (fun _ _ => isHomogeneous_C_mul_X _ _)) d (a r)
  · intro i _
    have h' := component_mul (hf i) (d+1-e) (aeval w (b i))
    rw [Nat.sub_add_cancel he] at h'
    exact h'

theorem effective {n j e : ℕ} (hn : j+1 ≤ n) (he : 0 < e)
    (K : (Fin (n-j) → ℂ) →ₗ[ℂ] Fin (n+1) → ℂ)
    (F : Fin (n-j) → MvPolynomial (Fin (n+1)) ℂ)
    (hk : Function.Injective K) (hf : ∀ i, (F i).IsHomogeneous e)
    (hm : ∀ t i, eval (K t) (F i) = t i ^ e) :
    ∃ L : Fin (j+1) × Fin (n+1) → ℂ,
      Function.Surjective (fun (x : Fin (n+1) → ℂ) (r : Fin (j+1)) => ∑ i, L (r,i) * x i) ∧
      ∀ d : ℕ, (n-j)*(e-1) ≤ d →
      ∀ p : MvPolynomial (Fin (n+1)) ℂ, p.IsHomogeneous (d+1) →
        ∃ (a : Fin (j+1) → MvPolynomial (Fin (n+1)) ℂ)
          (b : Fin (n-j) → MvPolynomial (Fin (n+1)) ℂ),
          (∀ r, (a r).IsHomogeneous d) ∧ (∀ i, (b i).IsHomogeneous (d+1-e)) ∧
          p = (∑ r, (∑ i, C (L (r,i)) * X i) * a r) + ∑ i, F i * b i := by
  obtain ⟨L,hs,hl⟩ := quotientRows hn K hk
  refine ⟨L,hs,?_⟩
  intro d hd
  have h1 : e-1 ≤ d := (Nat.le_mul_of_pos_left _ (show 0 < n-j by omega)).trans hd
  exact critical (by omega) (by rwa [Fintype.card_fin]) K F hk hf hm L hs (fun x => (hl x).mp)


end ReverseAlg
section
open MvPolynomial Module
namespace Interpolate
variable {N Q R J : Type} [Fintype N] [Fintype Q] [Fintype R] [Fintype J]

theorem generatorsSized (N : Type) [Fintype N] [Nonempty N] (d : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (p : Q → MvPolynomial N ℂ),
      Fintype.card Q = (Fintype.card N+d-1).choose d ∧
      (∀ q, (p q).IsHomogeneous d) ∧
      (∀ a : MvPolynomial N ℂ, a.IsHomogeneous d → ∃ c : Q → ℂ, ∑ q, c q • p q = a) ∧
      ∀ z : N → ℂ, ‖z‖ = 1 → 1 ≤ ‖fun q => eval z (p q)‖ := by
  classical
  let Q := {y : N →₀ ℕ // y.degree = d}
  let E : Sym N d ≃ Q := Sym.equivNatSum N d
  let : Fintype Q := Fintype.ofEquiv (Sym N d) E
  let pure (i : N) : Q := ⟨Finsupp.single i d,Finsupp.degree_single _ _⟩
  let p : Q → MvPolynomial N ℂ := fun y => monomial y.val 1
  refine ⟨Q,inferInstance,⟨pure (Classical.arbitrary N)⟩,p,?_,?_,?_,?_⟩
  · exact (Fintype.card_congr E.symm).trans (Sym.card_sym_eq_choose d)
  · exact fun q => isHomogeneous_monomial _ q.property
  · intro a ha
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    rw [← a.support_sum_monomial_coeff]
    apply Submodule.sum_mem
    intro y hy
    have h : y.degree = d := by
      by_contra hne
      exact mem_support_iff.mp hy (ha.coeff_eq_zero hne)
    have hp : p ⟨y,h⟩ ∈ Submodule.span ℂ (Set.range p) :=
      Submodule.subset_span ⟨⟨y,h⟩,rfl⟩
    simpa only [p,smul_monomial,smul_eq_mul,mul_one] using
      Submodule.smul_mem (Submodule.span ℂ (Set.range p)) (coeff y a) hp
  · intro z hz
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => ‖z i‖₊)
    have hn : ‖z i‖ = 1 := by rw [Pi.norm_def,hi] at hz; exact hz
    have hpow : p (pure i) = X i ^ d := X_pow_eq_monomial.symm
    simpa only [hpow,map_pow,eval_X,norm_pow,hn,one_pow] using
      norm_le_pi_norm (fun q => eval z (p q)) (pure i)

def rows (L : R × N → ℂ) : (N → Q → ℂ) →ₗ[ℂ] R → Q → ℂ where
  toFun x r := ∑ i, L (r,i) • x i
  map_add' := by intros; ext; simp [Finset.sum_apply,Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.sum_apply,Finset.mul_sum,mul_left_comm]

omit [Fintype Q] [Fintype R] in
theorem onto (L : R × N → ℂ)
    (h : Function.Surjective (fun (x : N → ℂ) (r : R) => ∑ i, L (r,i) * x i)) :
    Function.Surjective (rows (Q := Q) L) := by
  intro y
  choose x hx using fun q => h (fun r => y r q)
  refine ⟨fun i q => x q i,?_⟩
  ext r q
  simpa [rows,Finset.sum_apply] using congrFun (hx q) r

end Interpolate
end

section
open MvPolynomial Module
namespace Interpolate
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Repair an approximate linear lifting to be a section, with a fixed loss. -/
theorem correctSection (T : E →ₗ[ℂ] H) (h : Function.Surjective T)
    (A : H →ₗ[ℂ] E) :
    ∃ (G : H →ₗ[ℂ] E) (b : ℝ), 0 < b ∧ (∀ y, T (G y) = y) ∧
      ∀ x, ‖x - G (T x)‖ ≤ b * ‖x - A (T x)‖ := by
  obtain ⟨S,hs⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let G := A + S.comp (LinearMap.id - T.comp A)
  let E' := (LinearMap.id - S.comp T).toContinuousLinearMap
  refine ⟨G,1+‖E'‖,by positivity,fun y => ?_,fun x => ?_⟩
  · change T (A y + S (y - T (A y))) = _
    rw [map_add, ← LinearMap.comp_apply T S,hs,LinearMap.id_apply,add_sub_cancel]
  have eq : x - G (T x) = E' (x - A (T x)) := by
    change x - (A (T x) + S (T x - T (A (T x)))) = x - A (T x) - S (T (x - A (T x)))
    rw [map_sub T]
    abel
  rw [eq]
  exact (E'.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

omit [FiniteDimensional ℂ E] in
theorem normalize (T : E →ₗ[ℂ] H) (G : H →ₗ[ℂ] E) (f : E)
    {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ‖c • f - G (T (c • f))‖ ≤ ‖f - G (T f)‖ := by
  rw [map_smul,map_smul,← smul_sub,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

end Interpolate
end

section
open MvPolynomial Module
namespace Interpolate

theorem residual {N Q J : Type} [Fintype N] [Fintype Q] [Fintype J]
    (b : N → Q → J → MvPolynomial N ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : N → ℂ, ‖z‖ ≤ 1 → ∀ f : J → ℂ,
      ‖fun i q => ∑ j, f j * eval z (b i q j)‖ ≤ C * ‖f‖ := by
  let a := fun z : N → ℂ => fun i q j => eval z (b i q j)
  have ha : Continuous a := continuous_pi fun i => continuous_pi fun q =>
    continuous_pi fun j => (b i q j).continuous_eval
  obtain ⟨m,hm⟩ := (isCompact_closedBall (0 : N → ℂ) 1).exists_bound_of_continuousOn ha.continuousOn
  let c := max 1 m
  have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨1 + Fintype.card J * c,by positivity,fun z hz f => ?_⟩
  have hb : ‖a z‖ ≤ c := (hm z (by simpa using hz)).trans (le_max_right _ _)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro q
  calc
    _ ≤ ∑ j, ‖f j * eval z (b i q j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : J, ‖f‖ * c := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      apply mul_le_mul (norm_le_pi_norm f j) _ (norm_nonneg _) (norm_nonneg _)
      exact (norm_le_pi_norm (a z i q) j).trans ((norm_le_pi_norm (a z i) q).trans
        ((norm_le_pi_norm (a z) i).trans hb))
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      nlinarith [norm_nonneg f]

end Interpolate
end

section
open MvPolynomial Module
namespace Interpolate
variable {N Q R J : Type} [Fintype N] [Fintype Q] [Fintype R] [Fintype J]

def interpolate (a : N → Q → R → Q → ℂ) :
    (R → Q → ℂ) →ₗ[ℂ] N → Q → ℂ where
  toFun y i q := ∑ r, ∑ t, a i q r t * y r t
  map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum,mul_left_comm]

theorem formula (p : Q → MvPolynomial N ℂ) (L : R × N → ℂ) (F : J → MvPolynomial N ℂ)
    (a : N → Q → R → Q → ℂ) (b : N → Q → J → MvPolynomial N ℂ)
    (expr : ∀ i q, X i * p q =
      (∑ r, (∑ t, C (L (r,t)) * X t) * (∑ s, a i q r s • p s)) +
      ∑ j, F j * b i q j)
    (z : N → ℂ) :
    let x := fun i => z i • (fun q => eval z (p q))
    x - interpolate a (rows L x) =
      fun i q => ∑ j, eval z (F j) * eval z (b i q j) := by
  intro x
  ext i q
  have e := congrArg (eval z) (expr i q)
  simp only [map_mul,map_sum,map_add,eval_X,eval_C,smul_eq_C_mul] at e
  apply sub_eq_iff_eq_add.mpr
  simp only [x, Pi.smul_apply,smul_eq_mul,interpolate,rows,
    LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply]
  rw [e,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

end Interpolate
end

section
open MvPolynomial Module
namespace Interpolate

theorem liftSized {N R J : Type} [Fintype N] [Nonempty N] [Fintype R] [Fintype J]
    (L : R × N → ℂ) (d : ℕ) (F : J → MvPolynomial N ℂ)
    (hs : Function.Surjective (fun (x : N → ℂ) (r : R) => ∑ i, L (r,i) * x i))
    (hd : ∀ p : MvPolynomial N ℂ, p.IsHomogeneous (d+1) →
        ∃ (a : R → MvPolynomial N ℂ) (b : J → MvPolynomial N ℂ),
          (∀ r, (a r).IsHomogeneous d) ∧
          p = (∑ r, (∑ i, C (L (r,i)) * X i) * a r) + ∑ i, F i * b i) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q)
      (G : (R → Q → ℂ) →ₗ[ℂ] N → Q → ℂ) (M : ℝ),
      Fintype.card Q = (Fintype.card N+d-1).choose d ∧
      (∀ u r, ∑ i, L (r,i) • G u i = u r) ∧ 0 < M ∧
      ∀ z : N → ℂ, ‖z‖ = 1 → ∃ w : Q → ℂ, ‖w‖ = 1 ∧
        ‖(fun i => z i • w) - G (fun r => ∑ i, L (r,i) • z i • w)‖ ≤ M * ‖fun i => eval z (F i)‖ := by
  classical
  obtain ⟨Q,fi,ne,p,hcard,hp,gen,lower⟩ := generatorsSized N d
  have hq (i : N) (q : Q) : (X i * p q).IsHomogeneous (d+1) := by
    rw [Nat.add_comm]
    exact (isHomogeneous_X ℂ i).mul (hp q)
  choose a b ha he using fun i q => hd _ (hq i q)
  choose c hc using fun i q r => gen _ (ha i q r)
  have h := formula p L F c b (by intro i q; simp_rw [hc]; exact he i q)
  obtain ⟨m,hm,bnd⟩ := residual b
  obtain ⟨G,l,hl,hG,err⟩ := correctSection (rows L) (onto L hs) (interpolate c)
  refine ⟨Q,fi,ne,G,l*m,hcard,fun u r => congrFun (hG u) r,mul_pos hl hm,fun z hz => ?_⟩
  let w : Q → ℂ := fun q => eval z (p q)
  let x := fun i => z i • w
  have hw : 1 ≤ ‖w‖ := lower z hz
  let t : ℂ := (‖w‖:ℂ)⁻¹
  have ht : ‖t‖ ≤ 1 := by
    simp only [t,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact inv_le_one_of_one_le₀ hw
  refine ⟨t • w, by simp [t,norm_smul,show w ≠ 0 from norm_pos_iff.mp (by linarith)],?_⟩
  have eq : (fun i => z i • t • w) = t • x := by ext; simp [x,mul_left_comm]
  change ‖(fun i => z i • t • w) - G (rows L (fun i => z i • t • w))‖ ≤ _
  rw [eq,mul_assoc]
  apply (normalize (rows L) G x ht).trans
  apply (err x).trans
  apply mul_le_mul_of_nonneg_left _ hl.le
  have e := h z
  dsimp only at e
  change x - interpolate c (rows L x) = _ at e
  rw [e]
  exact bnd z hz.le _
end Interpolate
end

section
namespace Incidence

/-- Quantitative recovery from a graph over the visible coordinates. -/
theorem graphWitness {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : H →L[ℂ] E) (P : E →L[ℂ] E)
    (x : E) (hx : ‖x‖ = 1) (hPx : P x = 0)
    (unit : H) (hu : ‖unit‖ = 1)
    (v : H) :
    ∃ u : H, ‖u‖ = 1 ∧ ‖P (D u)‖ ≤ (2 * ‖P‖ * ‖D‖) * ‖x - D v‖ := by
  have hD := D.le_opNorm v
  by_cases big : 1 ≤ 2 * ‖x - D v‖
  · refine ⟨unit,hu,?_⟩
    calc
      _ ≤ ‖P‖ * ‖D unit‖ := P.le_opNorm _
      _ ≤ ‖P‖ * ‖D‖ := mul_le_mul_of_nonneg_left (by simpa [hu] using D.le_opNorm unit) (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left big (mul_nonneg (norm_nonneg P) (norm_nonneg D))]
  have hl : 1 < 2 * ‖D‖ * ‖v‖ := by nlinarith [norm_sub_norm_le x (D v)]
  have hv : v ≠ 0 := by intro eq; norm_num [eq] at hl
  have h : ‖P (D v)‖ ≤ ‖P‖ * ‖x - D v‖ := by
    simpa only [map_sub,hPx,zero_sub,norm_neg] using P.le_opNorm (x-D v)
  refine ⟨(‖v‖:ℂ)⁻¹ • v, by simp [norm_smul,hv],?_⟩
  rw [map_smul,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  apply (inv_mul_le_iff₀ (norm_pos_iff.mpr hv)).mpr
  have t := mul_le_mul_of_nonneg_right hl.le (mul_nonneg (norm_nonneg P) (norm_nonneg (x - D v)))
  exact h.trans (by nlinarith)
end Incidence
end

section
namespace Incidence
open OMA.S_wp_hodge_conjecture MvPolynomial
open scoped Classical

variable {n j : ℕ} {Q : Type} [Fintype Q]

/-- The projective error is a linear map in the candidate panel.
Every entry of the normalized projection has norm at most one. -/
lemma projectionError (z : Fin (n+1) → ℂ) (hz : ‖z‖ = 1) :
    ∃ P : (Fin (n+1) → Q → ℂ) →L[ℂ] Fin (n+1) → Q → ℂ,
      (∀ a, P a = fun i => a i - ∑ t, projPt z (i,t) • a t) ∧
      (∀ w : Q → ℂ, P (fun i => z i • w) = 0) ∧
      ‖P‖ ≤ 1 + ((n+1 : ℕ) : ℝ) := by
  classical
  have nz : z ≠ 0 := by intro eq; simp [eq] at hz
  have den := OMA.R_wp_hodge_conjecture_R2.normSum_ne_zero' nz
  let s := ∑ t, z t * star (z t)
  have size : ∀ i, ‖z i‖^2 ≤ ‖s‖ := by
    have eq : s = ((∑ t, ‖z t‖^2 : ℝ) : ℂ) := by
      unfold s
      simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.ofReal_sum]
    intro i
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact Finset.single_le_sum (f := fun i => ‖z i‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have entry (i t : Fin (n+1)) : ‖projPt z (i,t)‖ ≤ 1 := by
    change ‖z i * star (z t) / s‖ ≤ 1
    rw [norm_div,norm_mul,norm_star,div_le_iff₀ (norm_pos_iff.mpr den)]
    nlinarith [size i,size t,sq_nonneg (‖z i‖ - ‖z t‖)]
  let T : (Fin (n+1) → Q → ℂ) →ₗ[ℂ] Fin (n+1) → Q → ℂ :=
    { toFun := fun a i => a i - ∑ t, projPt z (i,t) • a t
      map_add' := by
        intro a b
        funext i
        simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro c a
        funext i
        simp only [Pi.smul_apply,RingHom.id_apply,smul_sub,Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun t _ => smul_comm _ _ _) }
  let P := T.toContinuousLinearMap
  refine ⟨P, fun a => rfl, ?_, ?_⟩
  · intro w
    funext i
    change z i • w - ∑ t, projPt z (i,t) • z t • w = 0
    simp only [smul_smul,← Finset.sum_smul]
    have eq : ∑ t, projPt z (i,t) * z t = z i := by
      simp only [projPt,div_mul_eq_mul_div,← Finset.sum_div]
      rw [show (∑ t, z i * star (z t) * z t) = z i * s from by
        unfold s
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun t _ => by ring)]
      exact mul_div_cancel_right₀ _ den
    rw [eq,sub_self]
  · apply P.opNorm_le_bound (by positivity)
    intro a
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖a i - ∑ t, projPt z (i,t) • a t‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul,one_mul]
    apply add_le_add (norm_le_pi_norm a i)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t : Fin (n+1), ‖a‖ := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (entry i t)).trans (norm_le_pi_norm a t)
      _ = _ := by simp

lemma unitTensor (z : Fin (n+1) → ℂ) (w : Q → ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖fun i => z i • w‖ = 1 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
    rw [norm_smul,hw,mul_one,← hz]
    exact norm_le_pi_norm _ _
  · rw [← hz]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [norm_smul,hw,mul_one] using norm_le_pi_norm (fun i => z i • w) i

end Incidence

namespace Incidence
open OMA.S_wp_hodge_conjecture MvPolynomial
open scoped Classical

variable {n j : ℕ} {Q : Type} [Fintype Q] [Nonempty Q]

/-- Reindex both finite sets only after constructing the graph. The
inverse of the row map is needed just for injectivity. The comparison
vector itself may be arbitrary, even zero. -/
theorem transfer_of_comparisonSized
    (F : Fin (n-j) → MvPolynomial (Fin (n+1)) ℂ)
    (L : Fin (j+1) × Fin (n+1) → ℂ)
    (G : (Fin (j+1) → Q → ℂ) →ₗ[ℂ] Fin (n+1) → Q → ℂ)
    (right : ∀ u r, ∑ i, L (r,i) • G u i = u r)
    (C : ℝ) (_hC : 0 < C)
    (approx : ∀ z : Fin (n+1) → ℂ, ‖z‖ = 1 →
      ∃ (w : Q → ℂ) (u : Fin (j+1) → Q → ℂ),
        ‖w‖ = 1 ∧ ‖(fun i => z i • w) - G u‖ ≤ C * ‖fun i => eval z (F i)‖) :
    ∃ (m q : ℕ) (D : (Fin (m+1) → ℂ) →ₗ[ℂ] Fin (n+1) → Fin (q+1) → ℂ)
      (B : ℝ), 0 < B ∧ m+1 = (j+1) * Fintype.card Q ∧ q+1 = Fintype.card Q ∧
      Function.Injective (fun u => fun r : Fin (j+1) => ∑ i, L (r,i) • D u i) ∧
      ∀ z : Fin (n+1) → ℂ, ‖z‖ = 1 →
      ∃ v : Fin (m+1) → ℂ, ‖v‖ = 1 ∧
        ‖fun i => D v i - ∑ t, projPt z (i,t) • D v t‖^2 ≤ B * ‖fun i => eval z (F i)‖^2 := by
  classical
  let m := Fintype.card (Fin (j+1) × Q) - 1
  let q := Fintype.card Q - 1
  let e : Fin (j+1) × Q ≃ Fin (m+1) :=
    Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm
  let a : Fin (q+1) ≃ Q :=
    (Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm).symm
  let U : (Fin (m+1) → ℂ) →ₗ[ℂ] Fin (j+1) → Q → ℂ :=
    { toFun := fun v r t => v (e (r,t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let V : (Fin (n+1) → Q → ℂ) →ₗ[ℂ] Fin (n+1) → Fin (q+1) → ℂ :=
    { toFun := fun v i t => v i (a t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let D := V.comp (G.comp U)
  let d := D.toContinuousLinearMap
  let T := 1 + ((n+1 : ℕ) : ℝ)
  have ht : 0 < T := by unfold T; positivity
  let b := 2 * T * ‖d‖ * C
  refine ⟨m,q,D,b^2+1,by positivity,?_,Nat.sub_add_cancel Fintype.card_pos,?_,?_⟩
  · unfold m
    rw [Nat.sub_add_cancel Fintype.card_pos,Fintype.card_prod,Fintype.card_fin]
  · have recov (v : Fin (m+1) → ℂ) (r : Fin (j+1)) (t : Fin (q+1)) :
        (∑ i, L (r,i) • D v i) t = v (e (r,a t)) := by
      have eq := congrFun (right (U v) r) (a t)
      simp only [Finset.sum_apply,Pi.smul_apply] at eq ⊢
      exact eq
    intro u v h
    funext i
    obtain ⟨⟨r,t⟩,rfl⟩ := e.surjective i
    obtain ⟨t,rfl⟩ := a.surjective t
    rw [← recov u r t,← recov v r t]
    exact congrFun (congrFun h r) t
  intro z hz
  obtain ⟨w,u,hw,small⟩ := approx z hz
  let w' := w ∘ a
  have hw' : ‖w'‖ = 1 := (a.surjective.pi_norm_comp w).trans hw
  let x := fun i => z i • w'
  let v : Fin (m+1) → ℂ := fun t => u (e.symm t).1 (e.symm t).2
  have back : U v = u := by
    funext r t
    change u (e.symm (e (r,t))).1 (e.symm (e (r,t))).2 = u r t
    rw [e.symm_apply_apply]
  have approx' : ‖x - d v‖ ≤ C * ‖fun i => eval z (F i)‖ := by
    change ‖x - V (G (U v))‖ ≤ _
    rw [back]
    refine le_trans ?_ small
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (pi_norm_comp_le (z i • w - G u i) a).trans
      (norm_le_pi_norm ((fun i => z i • w) - G u) i)
  obtain ⟨P,applyP,vanish,nP⟩ := projectionError (Q := Fin (q+1)) z hz
  obtain ⟨v',hv',err⟩ := graphWitness d P x (unitTensor z w' hz hw') (vanish w')
    1 (by simp) v
  refine ⟨v',hv',?_⟩
  let A := ‖fun i => eval z (F i)‖
  have bound : ‖P (d v')‖ ≤ b * A := calc
    _ ≤ (2 * ‖P‖ * ‖d‖) * ‖x - d v‖ := err
    _ ≤ (2 * T * ‖d‖) * (C * A) := by
      have le : ‖P‖ ≤ T := nP
      gcongr
    _ = b * A := by unfold b; ring
  have squared := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [applyP,mul_pow] at squared
  exact squared.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sq_nonneg A))

theorem graph_transferSized
    (F : Fin (n-j) → MvPolynomial (Fin (n+1)) ℂ)
    (L : Fin (j+1) × Fin (n+1) → ℂ)
    (G : (Fin (j+1) → Q → ℂ) →ₗ[ℂ] Fin (n+1) → Q → ℂ)
    (right : ∀ u r, ∑ i, L (r,i) • G u i = u r)
    (C : ℝ) (hC : 0 < C)
    (approx : ∀ z : Fin (n+1) → ℂ, ‖z‖ = 1 →
      ∃ w : Q → ℂ, ‖w‖ = 1 ∧
        ‖(fun i => z i • w) - G (fun r => ∑ i, L (r,i) • z i • w)‖ ≤
          C * ‖fun i => eval z (F i)‖) :
    ∃ (m q : ℕ) (D : (Fin (m+1) → ℂ) →ₗ[ℂ] Fin (n+1) → Fin (q+1) → ℂ)
      (L : Fin (j+1) × Fin (n+1) → ℂ) (B : ℝ), 0 < B ∧ m+1 = (j+1) * Fintype.card Q ∧ q+1 = Fintype.card Q ∧
      Function.Injective (fun u => fun r : Fin (j+1) => ∑ i, L (r,i) • D u i) ∧
      ∀ z : Fin (n+1) → ℂ, ‖z‖ = 1 →
      ∃ v : Fin (m+1) → ℂ, ‖v‖ = 1 ∧
        ‖fun i => D v i - ∑ t, projPt z (i,t) • D v t‖^2 ≤ B * ‖fun i => eval z (F i)‖^2 := by
  obtain ⟨m,q,D,B,hB,hm,hq,hL,good⟩ := transfer_of_comparisonSized F L G right C hC (by
    intro z hz
    obtain ⟨w,hw,e⟩ := approx z hz
    exact ⟨w,_,hw,e⟩)
  exact ⟨m,q,D,L,B,hB,hm,hq,hL,good⟩

end Incidence
end


namespace Incidence
open OMA.S_wp_hodge_conjecture MvPolynomial

/-- Monic power equations give a graph of prescribed dimensions.
The number of auxiliary columns is exactly the degree-d monomial count.
This is a construction size, not a lower bound on arbitrary graphs. -/
theorem fixedDimensions {n j e : ℕ} (hn : j+1 ≤ n) (he : 0 < e)
    (K : (Fin (n-j) → ℂ) →ₗ[ℂ] Fin (n+1) → ℂ)
    (F : Fin (n-j) → MvPolynomial (Fin (n+1)) ℂ)
    (hk : Function.Injective K) (hf : ∀ i, (F i).IsHomogeneous e)
    (hm : ∀ t i, eval (K t) (F i) = t i ^ e) :
    let d := (n-j)*(e-1)
    ∃ (m q : ℕ) (D : (Fin (m+1) → ℂ) →ₗ[ℂ] Fin (n+1) → Fin (q+1) → ℂ)
      (L : Fin (j+1) × Fin (n+1) → ℂ) (B : ℝ), 0 < B ∧
      m+1 = (j+1)*(q+1) ∧ q+1 = (n+d).choose d ∧
      Function.Injective (fun u => fun r : Fin (j+1) => ∑ i, L (r,i) • D u i) ∧
      ∀ z : Fin (n+1) → ℂ, ‖z‖ = 1 →
      ∃ v : Fin (m+1) → ℂ, ‖v‖ = 1 ∧
        ‖fun i => D v i - ∑ t, projPt z (i,t) • D v t‖^2 ≤ B * ‖fun i => eval z (F i)‖^2 := by
  intro d
  obtain ⟨L,hs,hd⟩ := ReverseAlg.effective hn he K F hk hf hm
  obtain ⟨Q,fi,ne,G,M,hQ,right,hM,bound⟩ := Interpolate.liftSized L d F hs (by
    intro p hp
    obtain ⟨a,b,ha,_,h⟩ := hd d le_rfl p hp
    exact ⟨a,b,ha,h⟩)
  obtain ⟨m,q,D,L',B,hB,hsize,hq,inj,good⟩ := graph_transferSized F L G right M hM bound
  refine ⟨m,q,D,L',B,hB,by rw [hq,hsize],?_,inj,good⟩
  rw [hq,hQ,Fintype.card_fin,show n+1+d-1=n+d by omega]

end Incidence


/-- The constructive dimension bounds are retained in Incidence.fixedDimensions. -/
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro n j e hn he K F hk hf hm
  obtain ⟨m,q,D,L,B,hB,_,_,hi,good⟩ := Incidence.fixedDimensions hn he K F hk hf hm
  exact ⟨m,q,D,L,B,hB,hi,good⟩
