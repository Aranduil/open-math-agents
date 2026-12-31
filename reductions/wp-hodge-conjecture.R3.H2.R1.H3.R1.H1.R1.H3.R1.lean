import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3
-- Credit: @William7743

/-!
# Finite integer projection tests and a missing vector of dual values

This reduction addresses H3 of #399891 by @William7743, descending
from the statement by @Hennyrick and reductions by @zxcipo753 and
@Falcury. It leaves the following two propositions open.

* H1 asks for a carrier in X that defeats one interpolation problem
  for rational cocycles vanishing on its cycles. Given any finite list
  of integer matrices and any positive tolerance, only a fixed positive
  fraction of the list must have uniformly small evaluation determinants.
  One polynomial family and a density bound are required for the input
  tuple. The carrier, the successful indices and the unattainable rational
  vector may all change at every test. This is the geometric difficulty.
  No claim of independence from the Hodge conjecture is made.
* H2 concerns only evaluation matrices of finitely many polynomials.
  It asks for a finite list of integer matrices on which a sufficiently
  large sublist detects exact singularity. For motivation, a determinant
  has bounded total degree in the entries of the projection, independently
  of the choice of points. Substitution by distinct radix powers of a
  single parameter preserves these monomials for a large enough radix.
  A nonzero polynomial of bounded univariate degree has few zeros.
  Once all minors vanish the evaluation rows span a proper subspace.

A common ultrafilter fixes the good sublist and passes the determinant
bounds to exact zeros on a set of limiting lifts. The second hypothesis
then provides normalized annihilators for every projection. Compactness
in the matrix and coefficient variables gives simultaneous estimates on
a nested sequence of regions in X. Homogeneity handles unbounded matrices.

The spaces of attainable rational values for the restrictions to these
regions increase and are all proper. They stabilize in finite dimension.
A single separating functional then supplies the same rational relation
at every accuracy. A second algebraic separation recovers the actual
cycles and fillings in X. This step requires no bounds on denominators
and does not pass a rational dependence vector to a real limit.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture Set Function Filter Submodule Module
open scoped Classical Topology BigOperators
namespace Route04.Grid

/-- Recover a supported representative from the full algebraic dual. -/
lemma represent {n j : ℕ} (X U : Set (HSpace n)) (c : Chain j (HSpace n))
    (h : ∀ f : Chain j (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → f (boundary j b) = 0) →
      (∀ a, ChainIn U a → IsCycle a → f a = 0) → f c = 0) :
    ∃ a, ChainIn U a ∧ IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary j b = c - a := by
  have zeroIn {m : ℕ} {V : Set (HSpace n)} : ChainIn V (0 : Chain m (HSpace n)) :=
    fun s hs => (hs rfl).elim
  have addIn {m : ℕ} {V : Set (HSpace n)} {a b : Chain m (HSpace n)}
      (ha : ChainIn V a) (hb : ChainIn V b) : ChainIn V (a+b) := by
    intro s hs
    by_cases e : a s = 0
    · apply hb
      simpa only [Finsupp.add_apply,e,zero_add] using hs
    exact ha s e
  have mulIn {m : ℕ} {V : Set (HSpace n)} {a : Chain m (HSpace n)}
      (q : ℚ) (ha : ChainIn V a) : ChainIn V (q • a) := by
    intro s hs
    apply ha
    intro e
    exact hs (by rw [Finsupp.smul_apply,e,smul_zero])
  have c0 (m : ℕ) : IsCycle (0 : Chain m (HSpace n)) := by
    cases m with
    | zero => trivial
    | succ i => exact map_zero (boundary i)
  have ca {m : ℕ} {a b : Chain m (HSpace n)} (ha : IsCycle a) (hb : IsCycle b) :
      IsCycle (a+b) := by
    cases m with
    | zero => trivial
    | succ i =>
      change boundary i a = 0 at ha
      change boundary i b = 0 at hb
      change boundary i (a+b) = 0
      rw [map_add,ha,hb,add_zero]
  have cm {m : ℕ} {a : Chain m (HSpace n)} (q : ℚ) (ha : IsCycle a) :
      IsCycle (q • a) := by
    cases m with
    | zero => trivial
    | succ i =>
      change boundary i a = 0 at ha
      change boundary i (q • a) = 0
      rw [map_smul,ha,smul_zero]
  let S : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {x | ∃ a, ChainIn U a ∧ IsCycle a ∧
          ∃ b, ChainIn X b ∧ boundary j b + a = x}
      zero_mem' := ⟨0,zeroIn,c0 j,0,zeroIn,by rw [map_zero,add_zero]⟩
      add_mem' := by
        rintro _ _ ⟨a,u,v,b,t,rfl⟩ ⟨a',u',v',b',t',rfl⟩
        exact ⟨a+a',addIn u u',ca v v',b+b',addIn t t',by rw [map_add]; abel⟩
      smul_mem' := by
        rintro q _ ⟨a,u,v,b,t,rfl⟩
        exact ⟨q • a,mulIn q u,cm q v,q • b,mulIn q t,by rw [map_smul,smul_add]⟩ }
  have hc : c ∈ S := by
    by_contra bad
    obtain ⟨f,hf,kill⟩ := Submodule.exists_le_ker_of_notMem bad
    apply hf
    apply h f
    · intro b hb
      exact kill (show boundary j b ∈ S from ⟨0,zeroIn,c0 j,b,hb,add_zero _⟩)
    · intro a ha ia
      exact kill (show a ∈ S from ⟨a,ha,ia,0,zeroIn,by rw [map_zero,zero_add]⟩)
  obtain ⟨a,u,v,b,t,e⟩ := hc
  exact ⟨a,u,v,b,t,eq_sub_iff_add_eq.mpr e⟩

/-- Stabilization of attainable vectors of dual values provides a single
rational coefficient vector, with no bound on the heights of witnesses. -/
lemma stabilize {n j d : ℕ} (X : Set (HSpace n)) (U : ℕ → Set (HSpace n))
    (hU : Antitone U) (c : Fin (d+1) → Chain j (HSpace n))
    (h : ∀ r, ∃ t : Fin (d+1) → ℚ, ∀ f : Chain j (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → f (boundary j b) = 0) →
      (∀ a, ChainIn (U r) a → IsCycle a → f a = 0) →
      ∃ i, f (c i) ≠ t i) :
    ∃ q : Fin (d+1) → ℚ, q ≠ 0 ∧ ∀ r, ∃ a, ChainIn (U r) a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary j b = (∑ i, q i • c i) - a := by
  let D (r : ℕ) : Submodule ℚ (Fin (d+1) → ℚ) :=
    { carrier := {t | ∃ f : Chain j (HSpace n) →ₗ[ℚ] ℚ,
         (∀ b, ChainIn X b → f (boundary j b) = 0) ∧
         (∀ a, ChainIn (U r) a → IsCycle a → f a = 0) ∧ ∀ i, f (c i) = t i}
      zero_mem' := ⟨0,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl⟩
      add_mem' := by
        rintro _ _ ⟨f,hf,kf,ef⟩ ⟨g,hg,kg,eg⟩
        exact ⟨f+g,fun b hb => by rw [LinearMap.add_apply,hf b hb,hg b hb,add_zero],
          fun a ha ia => by rw [LinearMap.add_apply,kf a ha ia,kg a ha ia,add_zero],
          fun i => by rw [LinearMap.add_apply,ef,eg,Pi.add_apply]⟩
      smul_mem' := by
        rintro q _ ⟨f,hf,kf,ef⟩
        exact ⟨q • f,fun b hb => by rw [LinearMap.smul_apply,hf b hb,smul_zero],
          fun a ha ia => by rw [LinearMap.smul_apply,kf a ha ia,smul_zero],
          fun i => by rw [LinearMap.smul_apply,ef,Pi.smul_apply]⟩ }
  have mono : Monotone D := by
    rintro r s rs t ⟨f,hf,kf,ef⟩
    exact ⟨f,hf,fun a ha => kf a (fun w hw u => hU rs (ha w hw u)),ef⟩
  let dim (r : ℕ) := finrank ℚ (D r)
  have bdd : BddAbove (range dim) := by
    refine ⟨finrank ℚ (Fin (d+1) → ℚ),?_⟩
    rintro _ ⟨r,rfl⟩
    exact (D r).finrank_le
  obtain ⟨l,el⟩ := Nat.sSup_mem (range_nonempty dim) bdd
  have maximum (r) : D r ≤ D l := by
    have hr : dim (max r l) ≤ dim l := el.symm ▸
      (le_csSup bdd (mem_range_self (f:=dim) (max r l)))
    have he : D l = D (max r l) :=
      Submodule.eq_of_le_of_finrank_le (mono (le_max_right r l)) hr
    exact (mono (le_max_left r l)).trans he.ge
  obtain ⟨t,ht⟩ := h l
  have miss : t ∉ D l := by
    rintro ⟨f,hf,kf,ef⟩
    obtain ⟨i,e⟩ := ht f hf kf
    exact e (ef i)
  obtain ⟨g,hg,kill⟩ := Submodule.exists_le_ker_of_notMem miss
  let q (i : Fin (d+1)) := g (fun j => if i = j then 1 else 0)
  have formula (u : Fin (d+1) → ℚ) : g u = ∑ i, q i * u i := by
    calc
      g u = g (∑ i, u i • fun j => if i = j then 1 else 0) := congrArg g (pi_eq_sum_univ u)
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have nq : q ≠ 0 := by
    intro e
    apply hg
    simp [formula t,e]
  refine ⟨q,nq,fun r => represent X (U r) _ ?_⟩
  intro f hf kf
  have e : g (fun i => f (c i)) = 0 :=
    kill (maximum r (show (fun i => f (c i)) ∈ D r from ⟨f,hf,kf,fun _ => rfl⟩))
  rw [formula] at e
  simpa only [map_sum,map_smul,smul_eq_mul] using e

/-- Simultaneous near-vanishing over a compact parameter space. -/
lemma uniform {E Z : Type} [TopologicalSpace E] [TopologicalSpace Z] [Nonempty E] [Nonempty Z]
    (F : Ultrafilter ℕ) {S : Set E} {K : Set Z} (cs : IsCompact S) (ck : IsCompact K)
    (A : ℕ → Set Z) (hA : ∀ i, A i ⊆ K) (p : E × Z → ℂ) (hp : Continuous p)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (F : Filter ℕ), ∀ e ∈ S, (∀ z, (∃ f : ℕ → Z,
      Tendsto f (F : Filter ℕ) (𝓝 z) ∧ ∀ᶠ r in (F : Filter ℕ), f r ∈ A r) →
        p (e,z) = 0) → ∀ z ∈ A i, ‖p (e,z)‖ ≤ ε := by
  let W : Set E := {e | ∀ z, (∃ f : ℕ → Z,
      Tendsto f (F : Filter ℕ) (𝓝 z) ∧ ∀ᶠ r in (F : Filter ℕ), f r ∈ A r) →
        p (e,z) = 0}
  have closed : IsClosed W := by
    unfold W
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_eq (hp.comp (continuous_id.prodMk continuous_const)) continuous_const
  let bad (i : ℕ) (x : E × Z) := x.1 ∈ S ∩ W ∧ x.2 ∈ A i ∧ ε < ‖p x‖
  by_contra wrong
  have ev : ∀ᶠ i in (F : Filter ℕ), ∃ x, bad i x := by
    apply (Ultrafilter.eventually_not.mpr wrong).mono
    intro i hi
    push Not at hi
    obtain ⟨e,u,v,z,hz,lt⟩ := hi
    exact ⟨(e,z),⟨u,v⟩,hz,lt⟩
  have ex (i : ℕ) : ∃ x, (∃ y, bad i y) → bad i x := by
    by_cases h : ∃ y, bad i y
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun g => (h g).elim⟩
  choose x hx using ex
  have good : ∀ᶠ i in (F : Filter ℕ), bad i (x i) := ev.mono hx
  have sub : (↑(F.map x) : Filter (E × Z)) ≤ 𝓟 ((S ∩ W) ×ˢ K) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact good.mono fun i h => ⟨h.1,hA i h.2.1⟩
  obtain ⟨y,hy,lim⟩ := ((cs.inter_right closed).prod ck).ultrafilter_le_nhds _ sub
  rw [Ultrafilter.coe_map] at lim
  have lim' : Tendsto x (F : Filter ℕ) (𝓝 y) := lim
  have z0 : p y = 0 :=
    hy.1.2 y.2 ⟨fun i => (x i).2,(continuous_snd.tendsto y).comp lim',good.mono fun _ h => h.2.1⟩
  have t : ε ≤ ‖p y‖ := ge_of_tendsto ((hp.tendsto y).comp lim').norm
    (good.mono fun i h => h.2.2.le)
  rw [z0,norm_zero] at t
  exact he.not_ge t

/-- A common ultrafilter selects a fixed testing set. Tuples in the
limit set are approximated simultaneously, including repeated entries. -/
lemma singular {n k m T B : ℕ} (P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ)
    (L : Fin T → Fin (k+2) → Fin (n+1) → ℕ) (A : ℕ → Set (Fin (n+1) → ℂ))
    (G : ℕ → Finset (Fin T)) (size : ∀ r, T ≤ B * (G r).card)
    (det : ∀ r : ℕ, ∀ s ∈ G r, ∀ z : Fin (m+1) → Fin (n+1) → ℂ, (∀ i, z i ∈ A r) →
      ‖(Matrix.of (fun i j => MvPolynomial.eval
        (fun h => ∑ l, (L s h l : ℂ) * z i l) (P j))).det‖ ≤ 1/((r:ℝ)+1))
    (F : Ultrafilter ℕ) (hf : (F : Filter ℕ) ≤ atTop) :
    ∃ g : Finset (Fin T), T ≤ B * g.card ∧
     ∀ s ∈ g, ∀ z : Fin (m+1) → Fin (n+1) → ℂ,
      (∀ i, ∃ v, Tendsto v (F : Filter ℕ) (𝓝 (z i)) ∧ ∀ᶠ r in (F : Filter ℕ), v r ∈ A r) →
       (Matrix.of (fun i j => MvPolynomial.eval
         (fun h => ∑ l, (L s h l : ℂ) * z i l) (P j))).det = 0 := by
  have ex : ∃ᶠ r in (F : Filter ℕ), ∃ g, G r = g :=
    (Eventually.of_forall fun r => ⟨G r,rfl⟩).frequently
  obtain ⟨g,hg⟩ := frequently_exists.mp ex
  have eg := Ultrafilter.frequently_iff_eventually.mp hg
  obtain ⟨r0,e0⟩ := eg.exists
  refine ⟨g,e0 ▸ size r0,?_⟩
  intro s hs z hz
  choose v hv ok using hz
  let D (u : Fin (m+1) → Fin (n+1) → ℂ) := (Matrix.of (fun i j =>
    MvPolynomial.eval (fun h => ∑ l, (L s h l : ℂ) * u i l) (P j))).det
  have cont : Continuous D := by
    unfold D
    simp only [Matrix.det_apply',Matrix.of_apply]
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
    refine continuous_finsetProd _ fun i _ => ?_
    exact (P i).continuous_eval.comp (by fun_prop)
  have lim : Tendsto (fun r i => v i r) (F : Filter ℕ) (𝓝 z) :=
    tendsto_pi_nhds.mpr hv
  have ne : Tendsto (fun r => ‖D (fun i => v i r)‖) (F : Filter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hf)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    exact (eg.and (eventually_all.mpr ok)).mono fun r e =>
      det r s (e.1.symm ▸ hs) _ e.2
  exact norm_eq_zero.mp (tendsto_nhds_unique ((cont.tendsto _).comp lim).norm ne)

/-- Renormalizing the matrix only changes a common scalar on the
homogeneous polynomial family. -/
lemma rescale {n k b m : ℕ} (P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ)
    (hp : ∀ i, (P i).IsHomogeneous b)
    (ind : ∀ v : Fin (m+1) → ℂ, ‖v‖=1 → ∃ u, u≠0 ∧
      ∑ i, v i * MvPolynomial.eval u (P i) ≠ 0)
    (A : ℕ → Set (Fin (n+1) → ℂ))
    (h : ∀ M : Fin (k+2) → Fin (n+1) → ℂ, ‖M‖ ≤ 1 →
      ∃ v : Fin (m+1) → ℂ, ‖v‖=1 ∧ ∀ r : ℕ, ∀ z ∈ A r,
        ‖∑ i, v i * MvPolynomial.eval (fun j => ∑ l, M j l * z l) (P i)‖ ≤ 1/((r:ℝ)+1))
    (L : Fin (k+2) → Fin (n+1) → ℂ) :
    ∃ (Q : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ),
     (∀ i, (Q i).IsHomogeneous b) ∧
     (∀ v : Fin (m+1) → ℂ, ‖v‖=1 → ∃ u, u≠0 ∧ ∑ i, v i * MvPolynomial.eval u (Q i) ≠ 0) ∧
     ∀ r : ℕ, ∃ v : Fin (m+1) → ℂ, ‖v‖=1 ∧ ∀ z ∈ A r,
       ‖∑ i, v i * MvPolynomial.eval (fun j => ∑ l, L j l * z l) (Q i)‖ ≤ 1/((r:ℝ)+1) := by
  let a : ℂ := (↑(‖L‖+1) : ℂ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  have sm : ‖a • L‖ ≤ 1 := by
    rw [norm_smul,show ‖a‖=(‖L‖+1)⁻¹ by
      rw [show a=(↑(‖L‖+1) : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (by positivity)]]
    exact (inv_mul_le_iff₀ (by positivity : (0:ℝ)<‖L‖+1)).mpr (by linarith)
  obtain ⟨v,nv,hv⟩ := h (a • L) sm
  let Q := fun i => MvPolynomial.C (a^b) * P i
  refine ⟨Q,fun i => (hp i).C_mul _,?_,?_⟩
  · intro w nw
    obtain ⟨u,nu,du⟩ := ind w nw
    refine ⟨u,nu,?_⟩
    convert mul_ne_zero (pow_ne_zero b ha) du using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show Q i=MvPolynomial.C (a^b) * P i from rfl,map_mul,MvPolynomial.eval_C]; ring
  intro r
  refine ⟨v,nv,fun z hz => ?_⟩
  have scale : (fun j => ∑ l, (a • L) j l * z l) = a • (fun j => ∑ l, L j l * z l) := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have small := hv r z hz
  rw [scale] at small
  simpa only [Q,map_mul,MvPolynomial.eval_C,Route04.Cap.eval_smul (hp _)] using small

end Route04.Grid

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1

/-- Test on a large fraction of any finite integer list, at
arbitrarily fine precision. The carrier and the omitted vector
of dual values may depend on both choices. -/
def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let V := HSpace n
  let W := Submodule.span ℚ {c : Chain (2*k) V |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
    ⨅ ω : {ω // OffDiagonalTest X d k ω},
      LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
  ∀ c : Fin (d+1) → Chain (2*k) V, (∀ i, c i ∈ W) →
  ∃ (B b m : ℕ) (P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ), 0 < B ∧
   (∀ i, (P i).IsHomogeneous b) ∧
   (∀ v : Fin (m+1) → ℂ, ‖v‖=1 → ∃ u, u≠0 ∧ ∑ i, v i * MvPolynomial.eval u (P i) ≠ 0) ∧
   ∀ T : ℕ, 0 < T → ∀ L : Fin T → Fin (k+2) → Fin (n+1) → ℕ,
    ∀ ε : ℝ, 0 < ε → ∃ U ⊆ X, ∃ G : Finset (Fin T), T ≤ B * G.card ∧
     (∃ t : Fin (d+1) → ℚ, ∀ f : Chain (2*k) V →ₗ[ℚ] ℚ,
       (∀ b, ChainIn X b → f (boundary (2*k) b) = 0) →
       (∀ a, ChainIn U a → IsCycle a → f a = 0) → ∃ i, f (c i) ≠ t i) ∧
     ∀ s ∈ G, ∀ z : Fin (m+1) → Fin (n+1) → ℂ,
       (∀ i, ‖z i‖=1 ∧ projPt (z i) ∈ U) →
       ‖(Matrix.of (fun i j => MvPolynomial.eval
          (fun h => ∑ l, (L s h l : ℂ) * z i l) (P j))).det‖ ≤ ε

/-- A universal finite sampling assertion for polynomial evaluation
matrices. No variety, cycle, rational structure or approximation occurs. -/
def H2 : Prop :=
  ∀ (n k m B : ℕ) (P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ), 0 < B →
   ∃ T : ℕ, 0 < T ∧ ∃ L : Fin T → Fin (k+2) → Fin (n+1) → ℕ,
    ∀ G : Finset (Fin T), T ≤ B * G.card →
    ∀ A : Set (Fin (n+1) → ℂ),
    (∀ s ∈ G, ∀ z : Fin (m+1) → Fin (n+1) → ℂ, (∀ i, z i ∈ A) →
      (Matrix.of (fun i j => MvPolynomial.eval
          (fun h => ∑ l, (L s h l : ℂ) * z i l) (P j))).det = 0) →
    ∀ M : Fin (k+2) → Fin (n+1) → ℂ, ∃ v : Fin (m+1) → ℂ, ‖v‖=1 ∧
      ∀ z ∈ A, ∑ i, v i * MvPolynomial.eval (fun h => ∑ l, M h l * z l) (P i) = 0

open Route04.Grid

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1.H3 := by
  intro geo samples n d X hx k hk V W c hc
  obtain ⟨B,b,m,P,hB,hp,ind,test⟩ := geo n d X hx k hk c hc
  obtain ⟨T,ht,L,interpolate⟩ := samples n k m B P hB
  choose U ux G size gap small using fun r : ℕ =>
    test T ht L (1/((r:ℝ)+1)) (by positivity)
  let F := Ultrafilter.of (atTop : Filter ℕ)
  let A (r : ℕ) : Set (Fin (n+1) → ℂ) := {z | ‖z‖=1 ∧ projPt z ∈ U r}
  let Z : Set (Fin (n+1) → ℂ) := {z | ∃ f, Tendsto f (F : Filter ℕ) (𝓝 z) ∧
    ∀ᶠ r in (F : Filter ℕ), f r ∈ A r}
  obtain ⟨g,sg,dg⟩ := singular P L A G size small F (Ultrafilter.of_le _)
  have vanish := interpolate g sg Z dg
  let S : Set ((Fin (k+2) → Fin (n+1) → ℂ) × (Fin (m+1) → ℂ)) := Metric.closedBall 0 1 ×ˢ Metric.sphere 0 1
  let p : ((Fin (k+2) → Fin (n+1) → ℂ) × (Fin (m+1) → ℂ)) × (Fin (n+1) → ℂ) → ℂ := fun x =>
    ∑ i, x.1.2 i * MvPolynomial.eval (fun h => ∑ l, x.1.1 h l * x.2 l) (P i)
  have cont : Continuous p := by
    unfold p
    refine continuous_finsetSum _ fun i _ => Continuous.mul (by fun_prop) ?_
    exact (P i).continuous_eval.comp (by fun_prop)
  have cmp : IsCompact S :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  let W0 : Set ((Fin (k+2) → Fin (n+1) → ℂ) × (Fin (m+1) → ℂ)) := {e | e ∈ S ∧ ∀ z ∈ Z, p (e,z) = 0}
  let R (r : ℕ) : Set V := {x | x∈X ∧ ∀ z, ‖z‖=1 → projPt z=x →
      ∀ e ∈ W0, ‖p (e,z)‖ ≤ 1/((r:ℝ)+1)}
  have sub (r) : R r ⊆ X := fun _ u => u.1
  have rev : Antitone R := by
    rintro r s rs x ⟨h,t⟩
    refine ⟨h,fun z nz ex e he => (t z nz ex e he).trans ?_⟩
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast rs : (r:ℝ) ≤ s) _)
  have reach (r : ℕ) : ∃ l, U l ⊆ R r := by
    have sphere (l) : A l ⊆ Metric.sphere 0 1 := fun z hz =>
      Metric.mem_sphere.mpr ((dist_zero_right z).trans hz.1)
    obtain ⟨l,hl⟩ := (uniform F cmp (isCompact_sphere 0 1) A sphere p cont
      (by positivity : (0:ℝ) < 1/((r:ℝ)+1))).exists
    refine ⟨l,fun x hx' => ⟨ux l hx',fun z nz ex e he => ?_⟩⟩
    exact hl e he.1 he.2 z ⟨nz,ex.symm ▸ hx'⟩
  have obstruct (r : ℕ) : ∃ t : Fin (d+1) → ℚ, ∀ f : Chain (2*k) V →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → f (boundary (2*k) b) = 0) →
      (∀ a, ChainIn (R r) a → IsCycle a → f a = 0) →
      ∃ i, f (c i) ≠ t i := by
    obtain ⟨l,hl⟩ := reach r
    obtain ⟨t,ht⟩ := gap l
    exact ⟨t,fun f hf kf => ht f hf (fun a ha => kf a (fun w hw u => hl (ha w hw u)))⟩
  obtain ⟨q,nq,all⟩ := stabilize X R rev c obstruct
  choose a ha ca ba using all
  refine ⟨q,nq,a,fun r => ⟨fun s hs t => sub r (ha r s hs t),ca r,ba r⟩,?_⟩
  let Y (r : ℕ) : Set (Fin (n+1) → ℂ) := {z | ‖z‖=1 ∧ ∃ s, a r s≠0 ∧ ∃ t, projPt z=s t}
  intro M
  refine ⟨b,m,?_⟩
  apply rescale P hp ind Y _ M
  intro N hN
  obtain ⟨v,nv,v0⟩ := vanish N
  have w : (N,v) ∈ W0 := by
    refine ⟨⟨?_,?_⟩,v0⟩
    · exact Metric.mem_closedBall.mpr ((dist_zero_right N).le.trans hN)
    · exact Metric.mem_sphere.mpr ((dist_zero_right v).trans nv)
  refine ⟨v,nv,?_⟩
  rintro r z ⟨nz,s,hs,t,ex⟩
  exact (ha r s hs t).2 z nz ex _ w

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1
