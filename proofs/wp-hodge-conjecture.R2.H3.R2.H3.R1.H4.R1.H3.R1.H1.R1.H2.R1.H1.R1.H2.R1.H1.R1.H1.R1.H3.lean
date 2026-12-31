import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
/-!
# Lifting a marked tuple along a transcendental coordinate

Expand all complex coordinates into analytic germs along the parameter.
The evaluation kernel for finitely many coordinates is finitely generated,
so a single neighbourhood works for all equations. The construction of
the germ section and simultaneous specialization is adapted from
@drdedge's proof of wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.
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
section
open Set MvPolynomial
namespace Orbit
noncomputable def pt (L : Type) [CommRing L] [Algebra L ℂ] (t a : ℂ) :
    MvPolynomial Bool L →+* ℂ := eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then t else a)
end Orbit
end
open Set MvPolynomial
namespace Orbit
abbrev Cube (s n : ℕ) := Fin 3 × Fin (s+1) × Fin (n+1)
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ]
noncomputable def segre (u b : ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ)
    (i : Cube s n) : ℂ := ![1,u,b] i.1 * z i.2.1 * w i.2.2
end Orbit
open Filter Topology Set MvPolynomial
open scoped ContDiff
namespace Orbit
open PencilArc
variable {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ}

variable {s n : ℕ}
theorem lift_segre (ht : Transcendental L t)
    (a : ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ)
    (Q : MvPolynomial Bool L) (T : Set (MvPolynomial (Cube s n) L))
    (hq : pt L t a Q = 0)
    (van : ∀ P ∈ T, eval₂Hom (algebraMap L ℂ) (segre t a z w) P = 0) :
    ∃ l : ℂ → ℂ × ℂ × (Fin (s+1) → ℂ) × (Fin (n+1) → ℂ),
      l t = (t,a,z,w) ∧ DifferentiableAt ℝ l t ∧
      ∀ᶠ u in 𝓝 t, (l u).1 = u ∧ pt L u (l u).2.1 Q = 0 ∧
        ∀ P ∈ T, eval₂Hom (algebraMap L ℂ) (segre u (l u).2.1 (l u).2.2.1 (l u).2.2.2) P = 0 := by
  obtain ⟨σ,st,fix,sec⟩ := section_at ht
  choose f hf df using fun c => (sec c).1
  have ft (c) : f c t = c := (congrArg (valAt t) (hf c)).trans (sec _).2
  let Z := fun u i => f (z i) u
  let W := fun u i => f (w i) u
  let l := fun u => (u,f a u,Z u,W u)
  have dl : DifferentiableAt ℂ l t :=
    differentiableAt_id.prodMk (((df a).differentiableAt one_ne_zero).prodMk
      ((differentiableAt_pi.mpr fun i => (df (z i)).differentiableAt one_ne_zero).prodMk
       (differentiableAt_pi.mpr fun i => (df (w i)).differentiableAt one_ne_zero)))
  let X := fun (u b : ℂ) (i : Bool) => if i then u else b
  have e (i : Bool) : germ t (fun u => X u (f a u) i) = σ (X t a i) := by
    cases i
    · exact hf a
    exact st.symm
  have eq (i : Cube s n) :
      germ t (fun u => segre u (f a u) (Z u) (W u) i) = σ (segre t a z w i) := by
    have er (k : Fin 3) : germ t (fun u => ![1,u,f a u] k) = σ (![1,t,a] k) := by
      fin_cases k
      · change germ t 1 = σ 1
        rw [map_one,map_one]
      · exact st.symm
      exact hf a
    change germ t (((fun u => ![1,u,f a u] i.1) * f (z i.2.1)) * f (w i.2.2)) = _
    rw [map_mul,map_mul,er,hf,hf]
    simp only [segre,map_mul]
  refine ⟨l,?_,dl.restrictScalars ℝ,?_⟩
  · change (t,f a t,Z t,W t) = _
    rw [ft,show Z t = z from funext fun i => ft _,show W t = w from funext fun i => ft _]
  have curve := uniform_relations (algebraMap L ℂ) σ fix (X t a) (fun u => X u (f a u)) e
  have graph := uniform_relations (algebraMap L ℂ) σ fix (segre t a z w)
    (fun u => segre u (f a u) (Z u) (W u)) eq
  filter_upwards [curve,graph] with u hu hv
  exact ⟨rfl,hu Q hq,fun P hP => hv P (van P hP)⟩
end Orbit
open OMA.S_wp_hodge_conjecture
namespace Orbit
variable {n : ℕ}
-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339
lemma projector_diff {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (normSum_ne_zero' nz))
end Orbit
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro s n t a K L ht D B Q T q C hq x hx
  obtain ⟨z,w,nz,nw,rfl,van⟩ := hx
  obtain ⟨v,vt,dv,hv⟩ := Orbit.lift_segre ht a z w Q T hq van
  let Z := fun u => (v u).2.2.1
  let W := fun u => (v u).2.2.2
  have nZ : Z t ≠ 0 := by simpa [Z,vt] using nz
  have nW : W t ≠ 0 := by simpa [W,vt] using nw
  have dz : DifferentiableAt ℝ Z t := dv.snd.snd.fst
  have dw : DifferentiableAt ℝ W t := dv.snd.snd.snd
  let l := fun u => ((v u).2.1,projPt (Z u),projPt (W u))
  refine ⟨l,by simp [l,Z,W,vt],dv.snd.fst.prodMk
    (((Orbit.projector_diff nZ).comp t dz).prodMk ((Orbit.projector_diff nW).comp t dw)),?_⟩
  filter_upwards [hv,dz.continuousAt.eventually_ne nZ,dw.continuousAt.eventually_ne nW]
    with u hu zu wu
  exact ⟨hu.2.1,Z u,W u,zu,wu,rfl,hu.2.2⟩
