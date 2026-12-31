import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1. Credit: @drdedge.
/-!
Choose a transcendence basis through the parameter and freeze all
other basis elements. Lift complex numbers to analytic germs using
maximality of an injective evaluation subring and the implicit function
theorem for a minimal relation. Noetherianity gives simultaneous
relations on a neighborhood for each finite list. At frozen shifts the
kernels coincide by algebraicity. An isomorphism of the two evaluation
rings extends to an automorphism of their common algebraic closure.
-/

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
abbrev G (t : ℂ) := Germ (𝓝 t) ℂ
variable {t : ℂ}
abbrev valAt (t : ℂ) : G t →+* ℂ := Germ.valueRingHom
abbrev germ (t : ℂ) : (ℂ → ℂ) →+* G t := Germ.coeRingHom _
def Reg (u : G t) : Prop := ∃ f : ℂ → ℂ, germ t f = u ∧ ContDiffAt ℂ 1 f t

lemma reg_const (c : ℂ) : Reg (germ t (fun _ => c)) :=
  ⟨_,rfl,contDiffAt_const⟩

lemma reg_unit {u : G t} (h : Reg u) (ne : valAt t u ≠ 0) : IsUnit u := by
  obtain ⟨f,rfl,hf⟩ := h
  change f t ≠ 0 at ne
  refine .of_mul_eq_one (germ t (fun x => (f x)⁻¹)) ?_
  rw [← map_mul, ← map_one (germ t)]
  apply Germ.coe_eq.mpr
  filter_upwards [hf.continuousAt.eventually_ne ne] with x hx
  exact mul_inv_cancel₀ hx

variable {R : Type} [CommRing R] (a : R →+* G t)
def atPt : R →+* ℂ := (valAt t).comp a

lemma implicit_root (h : ∀ r, Reg (a r)) (p : R[X]) (c : ℂ)
    (hc : (p.map (atPt a)).eval c = 0)
    (hd : ((p.map (atPt a)).derivative).eval c ≠ 0) :
    ∃ u : G t, Reg u ∧ valAt t u = c ∧ p.eval₂ a u = 0 := by
  choose f hf df using h
  let F := fun z : ℂ × ℂ =>
    ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) z.1 * z.2 ^ i
  have ft (r : R) : f r t = atPt a r := congrArg (valAt t) (hf r)
  have eq (y : ℂ) : F (t,y) = (p.map (atPt a)).eval y := by
    rw [← eval₂_eq_eval_map, eval₂_eq_sum_range]
    simp only [F,ft]
  have dc : ContDiffAt ℂ 1 F (t,c) := by
    apply ContDiffAt.sum
    intro i _
    exact ((df _).comp (t,c) contDiffAt_fst).mul (contDiffAt_snd.pow _)
  let u := ((p.map (atPt a)).derivative).eval c
  have ds : fderiv ℂ F (t,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ u := by
    have e : HasFDerivAt (fun w => F (t,w))
        (ContinuousLinearMap.toSpanSingleton ℂ u) c := by
      simp_rw [eq]
      exact ((p.map (atPt a)).hasDerivAt c).hasFDerivAt
    exact (((dc.differentiableAt one_ne_zero).hasFDerivAt).comp c
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) t c)).unique e
  have inv : (fderiv ℂ F (t,c) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [ds]
    refine ⟨ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.toSpanSingleton ℂ u) (LinearMap.ker_eq_bot.mpr ?_)
      (LinearMap.range_eq_top.mpr ?_), rfl⟩
    · exact fun x y hxy => mul_right_cancel₀ hd hxy
    · exact fun y => ⟨y / u, div_mul_cancel₀ y hd⟩
  let g := dc.implicitFunction one_ne_zero inv
  refine ⟨germ t g, ⟨g,rfl,dc.contDiffAt_implicitFunction one_ne_zero inv⟩,
    dc.implicitFunction_apply_self one_ne_zero inv, ?_⟩
  have vanish : germ t (fun x => F (x,g x)) = 0 := by
    rw [← map_zero (germ t)]
    apply Germ.coe_eq.mpr
    filter_upwards [dc.eventually_apply_implicitFunction one_ne_zero inv] with x hx
    exact hx.trans ((eq c).trans hc)
  rw [eval₂_eq_sum_range]
  have aux : (fun x => F (x,g x)) = ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g ^ i := by
    funext x
    simp only [F,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  rw [aux] at vanish
  simpa only [map_sum,map_mul,map_pow,hf] using vanish
end PencilArc
end

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
variable {R : Type} [CommRing R] [IsDomain R]
lemma pseudo_step {p q : R[X]} (hp : p ≠ 0) (hq : q ≠ 0) (le : p.natDegree ≤ q.natDegree) :
    (C p.leadingCoeff * q - C q.leadingCoeff * p * X ^ (q.natDegree-p.natDegree)).degree <
      q.degree := by
  have pc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have qc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have f : (C p.leadingCoeff * q).degree = q.degree := by
    rw [degree_mul,degree_C pc,zero_add]
  conv_rhs => rw [← f]
  refine degree_sub_lt_left ?_ (mul_ne_zero (C_ne_zero.mpr pc) hq) ?_
  · rw [f,degree_mul_X_pow,degree_mul,degree_C qc,zero_add,
      degree_eq_natDegree hq,degree_eq_natDegree hp,← Nat.cast_add,Nat.add_sub_of_le le]
  · rw [leadingCoeff_mul_X_pow,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,mul_comm]

variable {t : ℂ} (a : R →+* G t)

lemma lift_all (ha : Function.Injective (atPt a)) (reg : ∀ x, Reg (a x))
    (c : ℂ) (p : R[X]) (hp : p ≠ 0) (root : p.eval₂ (atPt a) c = 0)
    (low : ∀ q : R[X], q ≠ 0 → q.eval₂ (atPt a) c = 0 → p.natDegree ≤ q.natDegree)
    (u : G t) (hu : p.eval₂ a u = 0) (q : R[X]) (hq : q.eval₂ (atPt a) c = 0) :
    q.eval₂ a u = 0 := by
  by_cases z : q = 0
  · simp [z]
  let r := C p.leadingCoeff * q - C q.leadingCoeff * p * X ^ (q.natDegree-p.natDegree)
  have small : r.degree < q.degree := pseudo_step hp z (low q z hq)
  have hr : r.eval₂ (atPt a) c = 0 := by simp [r,eval₂_mul,root,hq]
  have van : r.eval₂ a u = 0 := by
    by_cases hz : r = 0
    · simp [hz]
    have size : r.natDegree < q.natDegree := (natDegree_lt_natDegree_iff hz).mpr small
    exact lift_all ha reg c p hp root low u hu r hr
  have unit : IsUnit (a p.leadingCoeff) :=
    reg_unit (reg _) (fun h => leadingCoeff_ne_zero.mpr hp (ha (h.trans (map_zero (atPt a)).symm)))
  apply unit.mul_right_inj.mp
  simpa [r,eval₂_mul,hu] using van
termination_by q.natDegree

omit [IsDomain R] in
lemma extension (ha : Function.Injective (atPt a)) (reg : ∀ x, Reg (a x)) (c : ℂ) :
    ∃ u : G t, Reg u ∧ valAt t u = c ∧
      ∀ p : R[X], p.eval₂ (atPt a) c = 0 → p.eval₂ a u = 0 := by
  classical
  let := ha.isDomain (atPt a)
  let P := fun n : ℕ => ∃ p : R[X], p ≠ 0 ∧ p.eval₂ (atPt a) c = 0 ∧ p.natDegree = n
  by_cases h : ∃ n, P n
  · obtain ⟨p,hp,hc,deg⟩ := Nat.find_spec h
    have low (q : R[X]) (hq : q ≠ 0) (qz : q.eval₂ (atPt a) c = 0) : p.natDegree ≤ q.natDegree :=
      deg.trans_le (Nat.find_min' h ⟨q,hq,qz,rfl⟩)
    have pos : p.natDegree ≠ 0 := by
      intro h0
      have eq := eq_C_of_natDegree_eq_zero h0
      rw [eq,eval₂_C] at hc
      exact hp (eq.trans (by rw [ha (hc.trans (map_zero (atPt a)).symm),map_zero]))
    have hd : ((p.map (atPt a)).derivative).eval c ≠ 0 := by
      have nz : p.derivative ≠ 0 := by
        intro bad
        have ne : (p.map (atPt a)).derivative ≠ 0 :=
          derivative_ne_zero.mpr (by rwa [natDegree_map_eq_of_injective ha])
        exact ne (by rw [derivative_map,bad,Polynomial.map_zero])
      rw [derivative_map,← eval₂_eq_eval_map]
      exact fun hz => (natDegree_derivative_lt pos).not_ge (low _ nz hz)
    obtain ⟨u,hu,uc,up⟩ := implicit_root a reg p c (by rwa [← eval₂_eq_eval_map]) hd
    exact ⟨u,hu,uc,lift_all a ha reg c p hp hc low u up⟩
  · refine ⟨_,reg_const c,rfl,?_⟩
    intro p hp
    have z : p = 0 := by
      by_contra hn
      exact h ⟨_,p,hn,hp,rfl⟩
    simp [z]
end PencilArc
end

noncomputable section
open Filter Polynomial Topology
namespace PencilArc
variable {t : ℂ}

def Good (S : Subring (G t)) : Prop := ∀ u ∈ S, Reg u ∧ (valAt t u = 0 → u = 0)

lemma good_extend {R : Type} [CommRing R] (a : R →+* G t) (reg : ∀ r, Reg (a r))
    (u : G t) (hu : Reg u)
    (all : ∀ p : R[X], p.eval₂ (atPt a) (valAt t u) = 0 → p.eval₂ a u = 0) :
    Good (eval₂RingHom a u).range := by
  rintro _ ⟨p,rfl⟩
  change Reg (p.eval₂ a u) ∧ (valAt t (p.eval₂ a u) = 0 → p.eval₂ a u = 0)
  rw [hom_eval₂]
  refine ⟨?_,all p⟩
  obtain ⟨g,rfl,dg⟩ := hu
  choose f hf df using reg
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g^i, ?_, ?_⟩
  · simp only [map_sum,map_mul,map_pow,hf,eval₂_eq_sum_range]
  · simp only [show (∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * g^i) =
        fun z => ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) z * g z ^ i from by
          funext z; simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]]
    exact ContDiffAt.sum (fun i _ => (df _).mul (dg.pow i))

lemma good_inj {S : Subring (G t)} (h : Good S) : Function.Injective (atPt S.subtype) := by
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact (h _ (S.sub_mem x.2 y.2)).2 (by rw [map_sub]; exact sub_eq_zero.mpr he)

lemma good_max (S : Subring (G t)) (h : Good S) :
    ∃ T : Subring (G t), S ≤ T ∧ Maximal Good T := by
  refine zorn_le_nonempty₀ {A : Subring (G t) | Good A} ?_ S h
  intro c hc ch y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  refine ⟨⨆ i : c, i.val,?_,fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := (Subring.mem_iSup_of_directed
    (directedOn_iff_directed.mp ch.directedOn)).mp hx
  exact (show Good i.val from hc i.property) x hi

lemma good_surj {S : Subring (G t)} (maxi : Maximal Good S) :
    Function.Surjective (atPt S.subtype) := by
  intro c
  have reg : ∀ r : S, Reg (S.subtype r) := fun r => (maxi.1 _ r.property).1
  obtain ⟨u,hu,uc,up⟩ := extension S.subtype (good_inj maxi.1) reg c
  rw [← uc] at up
  have inc : S ≤ (eval₂RingHom S.subtype u).range := by
    intro r hr
    exact ⟨C (⟨r,hr⟩ : S), eval₂_C _ _⟩
  have back := maxi.2 (good_extend S.subtype reg u hu up) inc
  exact ⟨⟨u,back ⟨X,eval₂_X _ _⟩⟩, uc⟩

abbrev kConst (t : ℂ) : ℂ →+* G t := (germ t).comp (Pi.constRingHom ℂ ℂ)

theorem section_at {K : Type} [CommRing K] [Algebra K ℂ] (ht : Transcendental K t) :
    ∃ σ : ℂ →+* G t, σ t = germ t id ∧
      (∀ x : K, σ (algebraMap K ℂ x) = kConst t (algebraMap K ℂ x)) ∧
      ∀ c : ℂ, Reg (σ c) ∧ valAt t (σ c) = c := by
  let a := (kConst t).comp (algebraMap K ℂ)
  let u := germ t id
  let S := (eval₂RingHom a u).range
  have hs : Good S := by
    apply good_extend a (fun r => reg_const _) u ⟨id,rfl,contDiffAt_id⟩
    intro p hp
    have z : p = 0 := by
      by_contra hn
      exact ht ⟨p,hn,hp⟩
    simp [z]
  obtain ⟨T,le,mx⟩ := good_max S hs
  let e := RingEquiv.ofBijective (atPt T.subtype) ⟨good_inj mx.1,good_surj mx⟩
  let σ := T.subtype.comp e.symm.toRingHom
  have keep (x : G t) (hx : x ∈ S) : σ (valAt t x) = x :=
    congrArg T.subtype (e.symm_apply_apply ⟨x,le hx⟩)
  refine ⟨σ,keep u ⟨X,eval₂_X _ _⟩,fun x => keep (a x) ⟨C x,eval₂_C _ _⟩,?_⟩
  intro c
  exact ⟨(mx.1 _ (e.symm c).property).1,e.apply_symm_apply c⟩
end PencilArc
end

noncomputable section
open Filter Topology Set Algebra
namespace PencilArc
variable {K : Type} [Field K] [Algebra K ℂ] {t : ℂ}

theorem frozen (ht : Transcendental K t) :
    ∃ L : Subalgebra K ℂ, Transcendental L t ∧
      Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ := by
  have ht' : AlgebraicIndepOn K id {t} :=
    (algebraicIndependent_singleton_iff (⟨t,rfl⟩ : ({t} : Set ℂ))).mpr ht
  obtain ⟨S,sub,b⟩ := exists_isTranscendenceBasis_superset ht'
  let i : S := ⟨t,sub rfl⟩
  let W : Set ℂ := ((↑) : S → ℂ) '' {i}ᶜ
  have e : Set.range ((↑) : S → ℂ) = W ∪ {t} := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      by_cases h : j = i
      · exact Or.inr (congrArg Subtype.val h)
      · exact Or.inl ⟨j,h,rfl⟩
    · rintro (⟨j,_,rfl⟩ | h)
      · exact ⟨j,rfl⟩
      · exact ⟨i,Eq.symm h⟩
  refine ⟨Algebra.adjoin K W,b.1.transcendental_adjoin (s := {i}ᶜ) (i := i) (by simp),?_⟩
  have ha := b.isAlgebraic
  rw [e,Algebra.adjoin_union_eq_adjoin_adjoin] at ha
  exact ha

theorem spread (K : Type) [Field K] [Algebra K ℂ] [Countable K] (E : Set ℂ)
    (he : E.Countable) :
    ∃ t ∉ E, ∃ L : Subalgebra K ℂ, Transcendental L t ∧
      Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ ∧
      ∃ σ : ℂ →+* G t, σ t = germ t id ∧
        (∀ x : L, σ x = kConst t x) ∧
        ∀ c : ℂ, Reg (σ c) ∧ valAt t (σ c) = c := by
  have sm := he.union (Algebraic.countable K ℂ)
  obtain ⟨t,ht⟩ : ∃ t, t ∉ E ∪ {x : ℂ | IsAlgebraic K x} := by
    by_contra! hh
    have h := sm.mono (show (Set.univ : Set ℂ) ⊆ _ from fun x _ => hh x)
    have := Set.countable_univ_iff.mp h
    exact not_countable (Complex.ofReal_injective.countable)
  obtain ⟨L,htL,ha⟩ := frozen (show Transcendental K t from fun h => ht (.inr h))
  exact ⟨t,fun h => ht (.inl h),L,htL,ha,section_at htL⟩
end PencilArc
end

noncomputable section
open Filter Topology Set MvPolynomial
namespace PencilArc
variable {R ι : Type} [CommRing R] {t : ℂ}
lemma uniform_zero [Finite ι] (P : Set (MvPolynomial ι ℂ)) (v : ℂ → ι → ℂ)
    (ev : ∀ p ∈ P, ∀ᶠ u in 𝓝 t, eval (v u) p = 0) :
    ∀ᶠ u in 𝓝 t, ∀ p ∈ P, eval (v u) p = 0 := by
  obtain ⟨s,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial ι ℂ) P).mp (Ideal.fg_of_isNoetherianRing (Ideal.span P))
  have ev' : ∀ᶠ u in 𝓝 t, ∀ p ∈ s, eval (v u) p = 0 :=
    (eventually_all_finset s).mpr fun p hp => ev p (sub hp)
  filter_upwards [ev'] with u hu
  have le : Ideal.span P ≤ RingHom.ker (eval (v u)) := by
    change Ideal.span P = Ideal.span (s : Set (MvPolynomial ι ℂ)) at eq
    rw [eq,Ideal.span_le]
    exact fun p hp => hu p hp
  exact fun p hp => le (Ideal.subset_span hp)

lemma uniform_relations [Finite ι] (a : R →+* ℂ) (σ : ℂ →+* G t)
    (fix : ∀ r : R, σ (a r) = kConst t (a r))
    (x : ι → ℂ) (v : ℂ → ι → ℂ)
    (eq : ∀ i, germ t (fun u => v u i) = σ (x i)) :
    ∀ᶠ u in 𝓝 t, ∀ p : MvPolynomial ι R, eval₂ a x p = 0 → eval₂ a (v u) p = 0 := by
  let P := MvPolynomial.map a '' {p : MvPolynomial ι R | eval₂ a x p = 0}
  have ev (p : MvPolynomial ι ℂ) (hp : p ∈ P) : ∀ᶠ u in 𝓝 t, eval (v u) p = 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    change eval₂ a x q = 0 at hq
    let b : R →+* (ℂ → ℂ) := (Pi.constRingHom ℂ ℂ).comp a
    let y := fun i u => v u i
    have val (u : ℂ) : eval₂ b y q u = eval (v u) (MvPolynomial.map a q) := by
      rw [eval_map]
      exact hom_eval₂ q b (Pi.evalRingHom _ u) y
    have gz : germ t (eval₂ b y q) = germ t 0 := by
      have coef : (germ t).comp b = σ.comp a := RingHom.ext fun r => (fix r).symm
      rw [hom_eval₂,coef,show (fun i => germ t (y i)) = (fun i => σ (x i)) from funext eq,
        ← hom_eval₂,hq,map_zero,map_zero]
    filter_upwards [Germ.coe_eq.mp gz] with u hu
    exact (val u).symm.trans hu
  filter_upwards [uniform_zero P v ev] with u hu p hp
  rw [← eval_map]
  exact hu _ ⟨p,hp,rfl⟩
end PencilArc
end

noncomputable section
open Filter Topology Set Polynomial
namespace PencilArc
variable {R L : Type} [CommRing R] [CommRing L] [Algebra L ℂ]

lemma reverse_zero {t u : ℂ} (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (hu : Transcendental L u) (e f : R →+* ℂ) (a : L →+* R)
    (ea : e.comp a = algebraMap L ℂ) (fa : f.comp a = algebraMap L ℂ)
    (T : R) (et : e T = t) (ft : f T = u)
    (he : ∀ p : R, e p = 0 → f p = 0) {p : R} (hz : f p = 0) : e p = 0 := by
  by_contra hp
  let S := Algebra.adjoin L ({t} : Set ℂ)
  have base (r : S) : ∃ b : R, e b = r.val ∧ (f b = 0 → r = 0) := by
    obtain ⟨q,hq⟩ := Algebra.adjoin_mem_exists_aeval L t r.property
    refine ⟨q.eval₂ a T,?_,?_⟩
    · rw [hom_eval₂,ea,et]
      exact hq
    · rw [hom_eval₂,fa,ft]
      intro hv
      have z : q = 0 := by
        by_contra hn
        exact hu ⟨q,hn,hv⟩
      apply Subtype.ext
      rw [← hq,z,map_zero]
      rfl
  have alg : IsAlgebraic S (e p) := ha.1 _
  obtain ⟨z,zmem,r,rne,eq⟩ :=
    alg.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_iff_ne_zero.mpr hp)
  have zin : z ∈ e.range := by
    clear eq
    induction zmem using Algebra.adjoin_induction with
    | mem x hx => exact ⟨p,Eq.symm hx⟩
    | algebraMap x =>
      obtain ⟨b,hb,_⟩ := base x
      exact ⟨b,hb⟩
    | add _ _ _ _ hx hy => exact e.range.add_mem hx hy
    | mul _ _ _ _ hx hy => exact e.range.mul_mem hx hy
  obtain ⟨w,rfl⟩ := zin
  obtain ⟨b,hb,nz⟩ := base r
  have zero := he (p*w-b) (by rw [map_sub,map_mul,hb]; exact sub_eq_zero.mpr eq)
  apply rne
  apply nz
  simpa only [map_sub,map_mul,hz,zero_mul,zero_sub,neg_eq_zero] using zero
end PencilArc
end

noncomputable section
open Filter Topology Set
namespace PencilArc
variable {R L : Type} [CommRing R] [CommRing L] [Algebra L ℂ]

lemma alg_range {t : ℂ} (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (e : R →+* ℂ) (he : t ∈ e.range) (hc : ∀ r : L, algebraMap L ℂ r ∈ e.range) :
    IsAlgClosure e.range ℂ := by
  let S := Algebra.adjoin L ({t} : Set ℂ)
  have le : S.toSubring ≤ e.range := by
    intro z hz
    change z ∈ Algebra.adjoin L ({t} : Set ℂ) at hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact (show x = t from hx).symm ▸ he
    | algebraMap x => exact hc x
    | add _ _ _ _ hx hy => exact e.range.add_mem hx hy
    | mul _ _ _ _ hx hy => exact e.range.mul_mem hx hy
  let i : S →+* e.range := Subring.inclusion le
  let : Algebra S e.range := i.toAlgebra
  let : IsScalarTower S e.range ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have inj : Function.Injective (algebraMap S e.range) :=
    fun _ _ h => Subtype.ext (congrArg (fun x : e.range => x.val) h)
  exact ⟨inferInstance,Algebra.IsAlgebraic.extendScalars inj⟩

lemma lift_to_auto (e f : R →+* ℂ) (he : IsAlgClosure e.range ℂ)
    (hf : IsAlgClosure f.range ℂ) (same : RingHom.ker e = RingHom.ker f) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : R, σ (e x) = f x := by
  let g := e.quotientKerEquivRange.symm.trans
    ((Ideal.quotEquivOfEq same).trans f.quotientKerEquivRange)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ g,fun x => ?_⟩
  let z := Ideal.Quotient.mk (RingHom.ker e) x
  change IsAlgClosure.equivOfEquiv ℂ ℂ g
    (algebraMap e.range ℂ (e.quotientKerEquivRange z)) = f x
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  simp only [g,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,z,Ideal.quotEquivOfEq_mk]
  rfl

lemma conjugate {t : ℂ} [NoZeroDivisors L] [Nontrivial L]
    (ht : Transcendental L t) (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (e f : R →+* ℂ) (a : L →+* R) (ea : e.comp a = algebraMap L ℂ)
    (fa : f.comp a = algebraMap L ℂ) (T : R) (et : e T = t)
    (q : L) (ft : f T = t + algebraMap L ℂ q)
    (he : ∀ p : R, e p = 0 → f p = 0) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : R, σ (e x) = f x := by
  have hu : Transcendental L (t + algebraMap L ℂ q) := by
    intro h
    exact ht (by simpa only [add_sub_cancel_right] using h.sub (isAlgebraic_algebraMap q))
  have hca (r : L) : e (a r) = algebraMap L ℂ r := DFunLike.congr_fun ea r
  have hcb (r : L) : f (a r) = algebraMap L ℂ r := DFunLike.congr_fun fa r
  have hft : t ∈ f.range := ⟨T - a q,by rw [map_sub,ft,hcb,add_sub_cancel_right]⟩
  refine lift_to_auto e f (alg_range ha e ⟨T,et⟩ (fun r => ⟨_,hca r⟩))
    (alg_range ha f hft (fun r => ⟨_,hcb r⟩)) ?_
  exact SetLike.ext fun p =>
    ⟨he p,reverse_zero ha hu e f a ea fa T et ft he⟩
end PencilArc
end

noncomputable section
open Filter Topology Set
namespace PencilArc
open MvPolynomial
variable {L : Type} [CommRing L] [IsDomain L] [Algebra L ℂ] {t : ℂ}

lemma conjugate_tuple (ht : Transcendental L t)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (σ : ℂ →+* G t) (σt : σ t = germ t id)
    (fix : ∀ r : L, σ (algebraMap L ℂ r) = kConst t (algebraMap L ℂ r))
    (v : ℂ → ℂ → ℂ) (eq : ∀ c, germ t (fun u => v u c) = σ c)
    (ι : Type) [Finite ι] (x : ι → ℂ) :
    ∀ᶠ u in 𝓝 t, (∀ p : MvPolynomial ι L, eval₂ (algebraMap L ℂ) x p = 0 →
       eval₂ (algebraMap L ℂ) (v u ∘ x) p = 0) ∧
      ∀ q : L, u = t + algebraMap L ℂ q →
        ∃ τ : ℂ ≃+* ℂ, τ t = u ∧
          (∀ z : L, τ (algebraMap L ℂ z) = algebraMap L ℂ z) ∧ ∀ i, τ (x i) = v u (x i) := by
  let a := algebraMap L ℂ
  let Xs : Option ι → ℂ := fun i => i.elim t x
  have one := uniform_relations a σ fix x (fun u => v u ∘ x) (fun i => eq (x i))
  have two := uniform_relations a σ fix Xs (fun u => v u ∘ Xs) (fun i => eq (Xs i))
  have coord : ∀ᶠ u in 𝓝 t, v u t = u := Germ.coe_eq.mp ((eq t).trans σt)
  filter_upwards [one,two,coord] with u hu hv hcoord
  refine ⟨hu,?_⟩
  intro q hq
  let e := eval₂Hom a Xs
  let f := eval₂Hom a (v u ∘ Xs)
  have et : e (X none) = t := eval₂Hom_X' _ _ _
  have ft : f (X none) = u := (eval₂Hom_X' _ _ _).trans hcoord
  have ea : e.comp C = a := RingHom.ext (eval₂Hom_C _ _)
  have fa : f.comp C = a := RingHom.ext (eval₂Hom_C _ _)
  obtain ⟨τ,hτ⟩ := conjugate ht ha e f C ea fa (X none) et q (ft.trans hq) hv
  refine ⟨τ,by rw [← et,hτ,ft],?_,?_⟩
  · intro z
    simpa only [e,f,a,eval₂Hom_C] using hτ (C z)
  · intro i
    simpa only [e,f,eval₂Hom_X',Xs,Function.comp_apply,Option.elim] using hτ (X (some i))

/-- Analytic motions of all coefficients, with a common neighborhood for
each finite list of coefficients. Every polynomial identity in the list
persists on this neighborhood, and every small shift by a frozen scalar
is induced on the list by a field automorphism fixing the frozen scalars.
The automorphism may depend on the list and on the shift. -/
theorem simultaneous (K : Type) [Field K] [Algebra K ℂ] [Countable K]
    (E : Set ℂ) (he : E.Countable) :
    ∃ t ∉ E, ∃ L : Subalgebra K ℂ, Transcendental L t ∧
      Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ ∧
      ∃ v : ℂ → ℂ → ℂ, (∀ c, AnalyticAt ℂ (fun u => v u c) t ∧ v t c = c) ∧
        (∀ᶠ u in 𝓝 t, v u t = u) ∧
        ∀ (ι : Type) [Finite ι] (x : ι → ℂ), ∀ᶠ u in 𝓝 t,
          (∀ p : MvPolynomial ι L, eval₂ (algebraMap L ℂ) x p = 0 →
             eval₂ (algebraMap L ℂ) (v u ∘ x) p = 0) ∧
          ∀ q : L, u = t + q.val →
            ∃ τ : ℂ ≃+* ℂ, τ t = u ∧
              (∀ z : L, τ z = z.val) ∧ ∀ i, τ (x i) = v u (x i) := by
  obtain ⟨t,te,L,ht,ha,σ,σt,fix,sec⟩ := spread K E he
  choose f hf df using fun c => (sec c).1
  let v := fun u c => f c u
  refine ⟨t,te,L,ht,ha,v,?_,Germ.coe_eq.mp ((hf t).trans σt),
      fun ι _ x => conjugate_tuple ht ha σ σt fix v hf ι x⟩
  intro c
  refine ⟨?_,(congrArg (valAt t) (hf c)).trans (sec c).2⟩
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(df c).eventually (by simp)] with z hz
  exact hz.differentiableAt one_ne_zero
end PencilArc
end

noncomputable section
open Filter Topology Set MvPolynomial
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
namespace PencilArc
variable {n : ℕ}
lemma countable_gen (S : Set ℂ) (hs : S.Countable) :
    Countable (IntermediateField.adjoin ℚ S) := by
  let := hs.to_subtype
  let I := MvPolynomial S ℚ
  have inj : Function.Injective (fun p : I => AddMonoidAlgebra.coeff p) := by
    rintro ⟨a⟩ ⟨b⟩ h
    change a = b at h
    cases h
    rfl
  have : Countable I := inj.countable
  have co : Set.Countable ((IntermediateField.adjoin ℚ S : Set ℂ)) := by
    refine (Set.countable_range (fun e : I × I =>
      MvPolynomial.aeval (Subtype.val : S → ℂ) e.1 /
      MvPolynomial.aeval (Subtype.val : S → ℂ) e.2)).mono ?_
    intro z hz
    obtain ⟨r,s,e⟩ := (IntermediateField.mem_adjoin_iff ℚ z).mp hz
    exact ⟨(r,s),e.symm⟩
  exact co.to_subtype

lemma moving_ne (τ : ℂ ≃+* ℂ) {z : Fin (n+1) → ℂ} (hz : z ≠ 0) : τ ∘ z ≠ 0 :=
  fun e => hz (funext fun i => τ.injective ((congrFun e i).trans (map_zero τ).symm))

lemma moving_equal (τ : ℂ ≃+* ℂ) {z w : Fin (n+1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (e : projPt z = projPt w) :
    projPt (τ ∘ z) = projPt (τ ∘ w) := by
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp hz
  have rel (i : Fin (n+1)) : z j * w i - z i * w j = 0 := by
    let b := fun l => (if l = i then z j else 0) - (if l = j then z i else 0)
    have calcB (a : Fin (n+1) → ℂ) : ∑ l, b l * a l = z j * a i - z i * a j := by
      simp [b,sub_mul,Finset.sum_sub_distrib,ite_mul]
    rw [← calcB]
    exact dot_eq_zero_of_projPt_eq hw e b (by rw [calcB,mul_comm,sub_self])
  have eq : τ ∘ w = τ (w j / z j) • (τ ∘ z) := by
    funext i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,← map_mul]
    apply congrArg τ
    rw [div_mul_eq_mul_div,eq_div_iff hj,mul_comm,sub_eq_zero.mp (rel i),mul_comm]
  have ne : τ (w j / z j) ≠ 0 := by
    intro bad
    exact moving_ne τ hw (by rw [eq,bad,zero_smul])
  rw [eq,projPt_smul _ ne]
end PencilArc
end

noncomputable section
open Filter Topology Set MvPolynomial
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
namespace PencilArc
variable {n : ℕ} {X : Set (HSpace n)}

lemma frozen_model (hx : ProjAlg n X) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ τ : ℂ ≃+* ℂ, (∀ r ∈ S, τ r = r) →
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ X → projPt (τ ∘ z) ∈ X := by
  classical
  obtain ⟨P,_,eq⟩ := hx
  obtain ⟨s,sub,span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial (Fin (n+1)) ℂ) P).mp (Ideal.fg_of_isNoetherianRing (Ideal.span P))
  let S := s.biUnion (fun p => p.support.image (fun m => coeff m p))
  refine ⟨(S : Set ℂ),S.finite_toSet,?_⟩
  intro τ fix z hz h
  obtain ⟨w,hw,e,all⟩ := (eq _).mp h
  refine (eq _).mpr ⟨τ ∘ w,moving_ne τ hw,moving_equal τ hw hz e,?_⟩
  have idp (p : MvPolynomial (Fin (n+1)) ℂ) (hp : p ∈ s) :
      MvPolynomial.map τ.toRingHom p = p := by
    ext m
    rw [coeff_map]
    by_cases hm : m ∈ p.support
    · exact fix _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨m,hm,rfl⟩⟩)
    · rw [not_iff_not.mpr mem_support_iff] at hm
      rw [not_ne_iff.mp hm,map_zero]
  have le : Ideal.span P ≤ RingHom.ker (eval (τ ∘ w)) := by
    change Ideal.span P = Ideal.span (s : Set (MvPolynomial (Fin (n+1)) ℂ)) at span
    rw [span,Ideal.span_le]
    intro p hp
    have e' := map_eval τ.toRingHom w p
    rw [all p (sub hp),map_zero,idp p hp] at e'
    exact e'.symm
  exact fun p hp => le (Ideal.subset_span hp)
end PencilArc
end

open PencilArc Filter Topology Set OMA.S_wp_hodge_conjecture
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro n X hx A B E he
  obtain ⟨S,hs,model⟩ := frozen_model hx
  obtain ⟨D,hd,dense⟩ := TopologicalSpace.exists_countable_dense ℂ
  let W := (S ∪ Set.range A) ∪ (D ∪ Set.range B)
  have cw : W.Countable :=
    (hs.countable.union (Set.countable_range A)).union (hd.union (Set.countable_range B))
  let K := IntermediateField.adjoin ℚ W
  have : Countable K := countable_gen W cw
  have inc : W ⊆ K := IntermediateField.subset_adjoin ℚ _
  obtain ⟨t,te,L,ht,ha,V,dV,coord,move⟩ := simultaneous K E he
  refine ⟨t,te,K,L,inferInstance,dense.mono (fun _ h => inc (.inr (.inl h))),ht,ha,?_,?_,?_⟩
  · intro i
    exact ⟨inc (.inl (.inr ⟨i,rfl⟩)),inc (.inr (.inr ⟨i,rfl⟩))⟩
  · intro τ fix
    apply model τ
    intro c hc
    exact fix (algebraMap K L ⟨c,inc (.inl (.inl hc))⟩)
  · intro r x x0
    refine ⟨fun u => V u ∘ x,fun i => dV (x i),?_⟩
    filter_upwards [move (Fin (r+1)) x,coord] with u hu cu
    refine ⟨by change V u (x 0) = u; rw [x0,cu],hu.1,fun h => hu.2 (algebraMap K L ⟨u-t,h⟩) ?_⟩
    exact (add_sub_cancel _ _).symm
