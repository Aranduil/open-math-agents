import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

-- Conditional reduction of wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R1.H3.
-- Credit: @William7743, Apache 2.0.
-- Original statement by @Hennyrick. Uses the conventions and chart
-- lemmas of #401028, and the splitting method of #400019 and #402838.
-- The face formulas also use my two-deletion argument from #405369.

/-!
# One transpose for all supported tests

This reduces H3 of #401028 to four open inputs. They concern smooth
diagonal representation (H1), top and middle homology (H2), moving a
support relative to a correspondence (H3), and a relative cup product
on a two-set cover (H4). The moving step is the main geometric input.

The expected geometric argument for H3 uses simultaneous proper
intersection with the finitely many closed loci of fiber dimension at
least e. If the correspondence has dimension at most q+r, each such
locus has dimension at most q+r-e. A cycle of codimension q in the
source can be moved to intersect it in dimension at most r-e. Its
inverse image then has dimension at most r, as does the projection to
the target. Compare the moving lemma, Stacks Project, Tag 0B0D. This
requires the cycle class comparison and support duality. These facts
are motivation for H3 and are not invoked as proved facts.

The transpose has to act on the entire chain space and preserve a
distinguished subspace. We split the range after quotienting by that
subspace and correct the residual in its inverse image. Taking the cap
on the back face gives the exact transpose identity on individual
simplices, with no assumption of a symmetric chain diagonal.

A point about the kernel of the back cap is useful. Vanishing is only
needed when the cap is zero as a chain. Take a finite list of simplices
from a spanning family and add boundaries to the top cycle. For each
listed simplex s, attach a simplex one dimension higher than the top
cycle. Its first vertex is the initial point of s, its second vertex is
a new point on a short arc, and its last face block restricts to s.
Of all its faces only the zeroth begins at the new point. The
coefficient at the corresponding front simplex therefore reads the
value on s, with sign +1. The new points avoid all original initial
points and all previous labels. This constructs the required kernel
test without asking for a Poincare duality isomorphism. The proof only
uses the registered continuous chains, including for the added terms.
-/

noncomputable section
namespace Route03.UniformTranspose
open OMA.S_wp_hodge_conjecture Function Module Submodule Set
open scoped BigOperators Classical

section
variable {A U V : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V]

lemma section_on_image (D : A →ₗ[ℚ] U) :
    ∃ J : U →ₗ[ℚ] A, ∀ a, D (J (D a)) = D a := by
  obtain ⟨r,hr⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨J,hJ⟩ := r.exists_extend
  refine ⟨J,?_⟩
  intro a
  let t := D.rangeRestrict a
  have h : J (D a) = r t := LinearMap.congr_fun hJ t
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hr t)

/-- Split the range of D compatibly with the distinguished subspace S.
Neither finite dimensionality nor surjectivity of D is required. -/
lemma section_with_support (D : A →ₗ[ℚ] U) (S : Submodule ℚ U) :
    ∃ J : U →ₗ[ℚ] A, (∀ a, D (J (D a)) = D a) ∧
      ∀ x∈S, D (J x)∈S := by
  let d := S.mkQ.comp D
  let T := S.comap D
  obtain ⟨r,hr⟩ := section_on_image d
  let P := r.comp S.mkQ
  obtain ⟨j,hj⟩ := section_on_image (D.comp T.subtype)
  let R := LinearMap.id - D.comp P
  let J := P + T.subtype.comp (j.comp R)
  refine ⟨J,?_,?_⟩
  · intro a
    have hd : d (a-P (D a))=0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (hr a).symm
    have mem : a-P (D a)∈T := (Submodule.Quotient.mk_eq_zero S).mp hd
    let t : T := ⟨a-P (D a),mem⟩
    have e : R (D a) = D t.val := by
      change D a - D (P (D a))=D (a-P (D a))
      rw [map_sub]
    have inv : D (j (D t.val)).val = D t.val := hj t
    change D (P (D a) + (j (R (D a))).val) = D a
    rw [map_add,e,inv]
    change D (P (D a)) + D (a-P (D a)) = D a
    rw [map_sub]
    abel
  · intro x hx
    have m : S.mkQ x=0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
    have z : P x=0 := by rw [show P x=r (S.mkQ x) from rfl,m,map_zero]
    change D (P x+(j (R x)).val) ∈ S
    rw [z,zero_add]
    exact (j (R x)).property

/-- A single lift works on all covectors in F. Only tests killed by D are
needed in the nondegeneracy condition. -/
lemma simultaneous (S B : Submodule ℚ U) (T : Submodule ℚ V)
    (F : Set (Dual ℚ V)) (P : Dual ℚ V →ₗ[ℚ] U) (Q : Dual ℚ U →ₗ[ℚ] U)
    (D : Dual ℚ U →ₗ[ℚ] U) (A' : Dual ℚ U →ₗ[ℚ] V)
    (pair : ∀ (v : Dual ℚ V) (g : Dual ℚ U), v (A' g) = g (P v))
    (cap : ∀ (f g : Dual ℚ U), f (D g) = g (Q f))
    (detect : ∀ g∈B.dualAnnihilator, D g=0 → ∀ y∈S, g y=0)
    (forward : ∀ v∈F, P v∈S)
    (reverse : ∀ g∈B.dualAnnihilator, D g∈S → A' g∈T) :
    ∃ L : U →ₗ[ℚ] V, (∀ x∈S, L x∈T) ∧ ∀ v∈F, Q (v.comp L) - P v ∈ B := by
  let W := B.dualAnnihilator
  obtain ⟨J,hJ,hS⟩ := section_with_support (D.comp W.subtype) S
  let j := W.subtype.comp J
  let L := A'.comp j
  refine ⟨L,fun x hx => reverse _ (J x).property (hS _ hx),?_⟩
  intro v hv
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro g hg
  have eq : D (j (D g)) = D g := hJ ⟨g,hg⟩
  have t := detect _ (W.sub_mem (J (D g)).property hg)
    (by rw [map_sub]; exact sub_eq_zero.mpr eq) _ (forward v hv)
  rw [LinearMap.sub_apply,sub_eq_zero] at t
  rw [map_sub,sub_eq_zero,← cap,LinearMap.comp_apply]
  change v (A' (j (D g))) = g (P v)
  exact (pair _ _).trans t


lemma pair_of_rows {I : Type} {s : I → U} {t : I → V} (w : I →₀ ℚ)
    (v : Dual ℚ V) (g : Dual ℚ U) :
    v ((Finsupp.linearCombination ℚ
      (fun i => (Dual.eval ℚ U (s i)).smulRight (t i)) w) g) =
    g ((Finsupp.linearCombination ℚ
      (fun i => (Dual.eval ℚ V (t i)).smulRight (s i)) w) v) := by
  have dec : (∑ i ∈ w.support, w i • Finsupp.single i (1:ℚ)) = w := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact Finsupp.sum_single w
  rw [← dec]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Finsupp.linearCombination_single,one_smul,LinearMap.smulRight_apply,Dual.eval_apply,
    smul_eq_mul,one_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma pair_test {I : Type} {s : I → U} {t : I → V} (w : I →₀ ℚ)
    (v : Dual ℚ V) (g : Dual ℚ U) :
    g ((Finsupp.linearCombination ℚ
      (fun i => (Dual.eval ℚ V (t i)).smulRight (s i)) w) v) =
    Finsupp.linearCombination ℚ (fun i => v (t i)*g (s i)) w := by
  have dec : (∑ i ∈ w.support, w i • Finsupp.single i (1:ℚ)) = w := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact Finsupp.sum_single w
  rw [← dec]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Finsupp.linearCombination_single,one_smul,LinearMap.smulRight_apply,Dual.eval_apply,
    smul_eq_mul,one_mul]

lemma evaluate_row {I : Type} {s : I → U} {t : I → V} (w : I →₀ ℚ)
    (v : Dual ℚ V) :
    (Finsupp.linearCombination ℚ
      (fun i => (Dual.eval ℚ V (t i)).smulRight (s i)) w) v =
    Finsupp.linearCombination ℚ (fun i => v (t i) • s i) w := by
  have dec : (∑ i ∈ w.support, w i • Finsupp.single i (1:ℚ)) = w := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact Finsupp.sum_single w
  rw [← dec]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Finsupp.linearCombination_single,one_smul,LinearMap.smulRight_apply,Dual.eval_apply]
end

section

open Metric Route04.SectionZero
variable {n p q : ℕ} {E : Type} [TopologicalSpace E]

set_option maxHeartbeats 1500000 in
lemma arc_avoiding {Y : Set (HSpace n)} (sm : SmoothProj n (p+1) Y)
    {x : HSpace n} (hx : x∈Y) (bad : Finset (HSpace n)) :
    ∃ f : ℝ → HSpace n, Continuous f ∧ f 0=x ∧ f 1∉bad ∧ ∀ t, f t∈Y := by
  obtain ⟨U,V,g,h,hol,_,xv,img,_,inv,_⟩ := sm.2.2 x hx
  obtain ⟨a,ha,e⟩ := (show x ∈ (fun u => projPt (g u)) '' U by rw [img]; exact ⟨hx,xv⟩)
  change projPt (g a)=x at e
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hol.1 a ha
  have inf : (ball a r).Infinite := infinite_of_mem_nhds a (ball_mem_nhds a hr)
  obtain ⟨b,hb,nb⟩ := inf.exists_notMem_finset (bad.image h)
  let c := fun t : ℝ => max 0 (min 1 t)
  let P := fun t : ℝ => (1-c t) • a + c t • b
  have cp : Continuous P := by unfold P c; fun_prop
  have mp (t) : P t∈U := by
    have c0 : 0 ≤ c t := le_max_left _ _
    have c1 : c t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact hrU ((convex_ball _ _) (mem_ball_self hr) hb (sub_nonneg.mpr c1) c0 (sub_add_cancel _ _))
  refine ⟨(fun y => projPt (g y)) ∘ P,(chart_cont hol).comp_continuous cp mp,?_,?_,?_⟩
  · simpa [P,c] using e
  · have d : projPt (g b)∉bad := fun hmem => nb (Finset.mem_image.mpr ⟨_,hmem,inv _ (hrU hb)⟩)
    simpa [P,c] using d
  · exact fun t => (hol.2.2 _ (mp t)).2

set_option maxHeartbeats 2100000 in
lemma attach (s : Simplex q E) (hq : 0 < q)
    {Y : Set E} (hs : ∀ u, s u∈Y)
    (f : ℝ → E) (cf : Continuous f)
    (f0 : f 0=s (_root_.stdSimplex.vertex 0)) (mf : ∀ t, f t∈Y) :
    let b : Fin (q+1) → Fin (q+q+1) := fun i => ⟨q+i.val,by omega⟩
    ∃ T : Simplex (q+q+1) E, (∀ u, T u∈Y) ∧
      T (_root_.stdSimplex.vertex 0) = s (_root_.stdSimplex.vertex 0) ∧
      T (_root_.stdSimplex.vertex 1) = f 1 ∧
      (simplexFace T 0).comp
        ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩ = s := by
  intro b
  let R : Fin (q+q+2) → Fin (q+1) := fun i => ⟨i.val-(q+1),by omega⟩
  let z : BarySimplex q := _root_.stdSimplex.vertex 0
  let a := fun u : BarySimplex (q+q+1) => 2 * (u.val 1)
  let c := fun u => min 1 (a u)
  have ca : Continuous a := continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)
  have cc : Continuous c := continuous_const.min ca
  let S := fun u : BarySimplex (q+q+1) => _root_.stdSimplex.map R u
  have cs : Continuous S := _root_.stdSimplex.continuous_map R
  let G : BarySimplex (q+q+1) → BarySimplex q := fun u =>
    ⟨(1-c u) • (S u).val + c u • z.val,
       (convex_stdSimplex ℝ _) (S u).property z.property
        (sub_nonneg.mpr (min_le_left _ _))
        (le_min zero_le_one (mul_nonneg (by norm_num) (u.property.1 _)))
        (sub_add_cancel _ _)⟩
  have cg : Continuous G :=
    ((continuous_const.sub cc).smul (continuous_subtype_val.comp cs) |>.add
      (cc.smul continuous_const)).subtype_mk _
  have last (u) (hu : a u = 1) : s (G u) = f (a u-1) := by
    have ez : G u=z := by apply Subtype.ext; simp [G,c,hu]
    rw [ez,hu,sub_self,f0]
  let T : Simplex (q+q+1) E :=
    ⟨fun u => if a u ≤ 1 then s (G u) else f (a u-1),
      Continuous.if_le (s.continuous.comp cg) (cf.comp (ca.sub continuous_const))
        ca continuous_const last⟩
  have at_zero (u) (hu : a u=0) : T u=s (S u) := by
    have e : G u=S u := by apply Subtype.ext; simp [G,c,hu]
    change (if a u ≤ 1 then s (G u) else f (a u-1))=_
    rw [if_pos (by rw [hu]; norm_num),e]
  refine ⟨T,?_,?_,?_,?_⟩
  · intro u
    change (if a u ≤ 1 then s (G u) else f (a u-1))∈Y
    split
    · exact hs _
    · exact mf _
  · rw [at_zero _ (by simp [a])]
    simp only [S,_root_.stdSimplex.map_vertex]
    rw [show R 0 = 0 by apply Fin.ext; simp [R]]
  · norm_num [T,a]
  · apply ContinuousMap.ext
    intro t
    let J := (0 : Fin (q+q+2)).succAbove ∘ b
    have idr : R ∘ J = id := by
      funext i
      apply Fin.ext
      simp only [R,J,comp_apply,b,Fin.succAbove_zero,Fin.val_succ,id_eq]
      omega
    have vanish : a (_root_.stdSimplex.map J t)=0 := by
      have d : ∀ i, J i ≠ 1 := by
        intro i e
        have v := congrArg Fin.val e
        simp only [J,comp_apply,Fin.succAbove_zero,b,Fin.val_succ,Fin.val_one] at v
        omega
      change 2 * (FunOnFinite.linearMap ℝ ℝ J t.val) 1 = 0
      rw [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
      simp [d]
    change T (_root_.stdSimplex.map (0 : Fin (q+q+2)).succAbove
      (_root_.stdSimplex.map b t))=s t
    rw [_root_.stdSimplex.map_comp_apply,at_zero _ vanish]
    change s (_root_.stdSimplex.map R (_root_.stdSimplex.map J t))=s t
    rw [_root_.stdSimplex.map_comp_apply,idr,_root_.stdSimplex.map_id_apply]
lemma triangles {G : Type} [AddCommGroup G] (f : Fin (n+1) → Fin n → G) :
    (∑ i, ∑ j, f i j) = ∑ i : Fin n, ∑ j : Fin n,
      if i ≤ j then f i.castSucc j + f j.succ i else 0 := by
  let a (i : Fin (n+1)) (j : Fin n) := if i.val ≤ j.val then f i j else 0
  let b (i : Fin (n+1)) (j : Fin n) := if j.val < i.val then f i j else 0
  have h (i : Fin (n+1)) (j : Fin n) : f i j = a i j + b i j := by
    simp only [a,b]
    split_ifs <;> first | omega | simp
  have first : (∑ j, b 0 j) = 0 := by simp [b]
  have last : (∑ j, a (Fin.last n) j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [a,not_le.mpr j.isLt]
  calc
    _ = (∑ i, ∑ j, a i j) + ∑ i, ∑ j, b i j := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h i j))
    _ = (∑ i : Fin n, ∑ j, a i.castSucc j) + ∑ i : Fin n, ∑ j, b i.succ j := by
      rw [Fin.sum_univ_castSucc (fun i => ∑ j, a i j),last,add_zero,
        Fin.sum_univ_succ (fun i => ∑ j, b i j),first,zero_add]
    _ = _ := by
      rw [Finset.sum_comm (f := fun i j => b (Fin.succ i) j),← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [a,b,Fin.val_castSucc,Fin.val_succ, Nat.lt_succ_iff,Fin.le_def]
      split <;> simp

lemma skip_val (a : Fin (n+1)) (x : Fin n) :
    (a.succAbove x).val = if x.val < a.val then x.val else x.val+1 := by
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split <;> rfl

lemma double_face (s : Simplex (n+2) E) (i j : Fin (n+2)) (ij : i ≤ j) :
    simplexFace (simplexFace s i.castSucc) j =
      simplexFace (simplexFace s j.succ) i := by
  have e : i.castSucc.succAbove ∘ j.succAbove = j.succ.succAbove ∘ i.succAbove := by
    funext t
    apply Fin.ext
    simp only [comp_apply,skip_val, Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> omega
  apply ContinuousMap.ext
  intro t
  exact (congrArg s (_root_.stdSimplex.map_comp_apply _ _ _)).trans
    ((congrArg (fun z => s (_root_.stdSimplex.map z t)) e).trans
    (congrArg s (_root_.stdSimplex.map_comp_apply _ _ _)).symm)

lemma boundary_one (s : Simplex (n+1) E) :
    boundary n (Finsupp.single s 1) =
      ∑ i, (-1:ℚ)^i.val • Finsupp.single (simplexFace s i) 1 := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]


lemma dd (s : Simplex (n+2) E) :
    boundary n (boundary (n+1) (Finsupp.single s 1)) = 0 := by
  let f (i : Fin (n+3)) (j : Fin (n+2)) :=
    (-1:ℚ)^i.val • ((-1:ℚ)^j.val •
      Finsupp.single (simplexFace (simplexFace s i) j) (1:ℚ))
  simp only [boundary_one,map_sum,map_smul,Finset.smul_sum]
  rw [triangles f]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split
  · rename_i ij
    simp only [f,double_face s i j ij,Fin.val_castSucc,Fin.val_succ,pow_succ,smul_smul]
    rw [← add_smul]
    have e : (-1:ℚ)^i.val * (-1)^j.val + (-1)^j.val * (-1) * (-1)^i.val=0 := by ring
    rw [e,zero_smul]
  · rfl

lemma add_chain {Y : Set E} {x y : Chain n E} (hx : ChainIn Y x) (hy : ChainIn Y y) :
    ChainIn Y (x+y) := by
  intro s hs
  by_cases e : x s=0
  · exact hy s (by simpa [e] using hs)
  · exact hx s e

lemma alter_top {Y : Set E} (hn : 0 < n) (s : Simplex (n+1) E) (hs : ∀ u, s u∈Y)
    {w : Chain n E} (hw : ChainIn Y w ∧ IsCycle w ∧ ¬∃ z, ChainIn Y z ∧ boundary n z=w) :
    let t := w + boundary n (Finsupp.single s 1)
    ChainIn Y t ∧ IsCycle t ∧ ¬∃ z, ChainIn Y z ∧ boundary n z=t := by
  intro t
  refine ⟨add_chain hw.1 ?_,?_,?_⟩
  · intro a ha u
    by_contra h
    apply ha
    rw [boundary_one,Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have ne : a ≠ simplexFace s j := by
      intro e
      apply h
      rw [e]
      exact hs (_root_.stdSimplex.map j.succAbove u)
    rw [Finsupp.smul_apply,Finsupp.single_eq_of_ne ne,smul_zero]
  · cases n with
    | zero => omega
    | succ n =>
      change boundary n (w + boundary (n+1) (Finsupp.single s 1))=0
      rw [map_add,dd,add_zero]
      exact hw.2.1
  · rintro ⟨z,iz,d⟩
    apply hw.2.2
    refine ⟨z - Finsupp.single s 1,?_,?_⟩
    · intro a ha
      by_cases e : a=s
      · rwa [e]
      · exact iz a (by simpa [Finsupp.single_eq_of_ne e] using ha)
    · rw [map_sub,d]
      exact add_sub_cancel_right _ _

lemma at_marker (u : Simplex (q+q+1) E) :
  let a : Fin (q+1) → Fin (q+q+1) := fun i => ⟨i.val,by omega⟩
  let b : Fin (q+1) → Fin (q+q+1) := fun i => ⟨q+i.val,by omega⟩
  let F := fun s : Simplex (q+q) E =>
    s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩
  let G := fun s : Simplex (q+q) E =>
    s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩
  let D := fun g : Dual ℚ (Chain q E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (q+q) E =>
      g (Finsupp.single (G s) 1) • Finsupp.single (F s) (1:ℚ))
  (F (simplexFace u 0)) (_root_.stdSimplex.vertex 0) =
    u (_root_.stdSimplex.vertex 1) ∧
  ∀ z : Simplex q E, z (_root_.stdSimplex.vertex 0) ≠ u (_root_.stdSimplex.vertex 0) →
    ∀ g, (D g (boundary (q+q) (Finsupp.single u 1))) z =
      if z=F (simplexFace u 0) then g (Finsupp.single (G (simplexFace u 0)) 1) else 0 := by
  intro a b F G D
  have ev (j : Fin (q+q+2)) :
      (F (simplexFace u j)) (_root_.stdSimplex.vertex 0) =
        u (_root_.stdSimplex.vertex (j.succAbove 0)) := by
    simp only [F,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_vertex,show a 0=0 from rfl]
  constructor
  · rw [ev,Fin.succAbove_zero]
    rfl
  intro z nz g
  rw [boundary_one,map_sum,Finsupp.finset_sum_apply,Finset.sum_eq_single 0]
  · simp only [Fin.val_zero,pow_zero,one_smul,D,Finsupp.linearCombination_single]
    split
    · rename_i e
      rw [e,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
    · rename_i e
      rw [Finsupp.smul_apply,Finsupp.single_eq_of_ne e,smul_zero]
  · intro j _ ne
    have a0 : j.succAbove 0=0 := by
      apply Fin.ext
      rw [skip_val]
      have p : j.val ≠ 0 := fun e => ne (Fin.ext e)
      rw [if_pos (show (0 : Fin (q+q+1)).val < j.val by rw [Fin.val_zero]; omega)]
      rfl
    have neq : z≠F (simplexFace u j) := by
      intro h
      apply nz
      rw [h,ev,a0]
    simp only [map_smul,D,Finsupp.linearCombination_single,one_smul,Finsupp.smul_apply,
      Finsupp.single_eq_of_ne neq,smul_zero]
  · simp

lemma unmarked (F G : Simplex p E → Simplex q E) (w : Chain p E) (z : Simplex q E)
    (nz : z (_root_.stdSimplex.vertex 0) ∉ w.support.image
      (fun r => F r (_root_.stdSimplex.vertex 0))) (g : Dual ℚ (Chain q E)) :
    (Finsupp.linearCombination ℚ (fun s => g (Finsupp.single (G s) 1) •
      Finsupp.single (F s) (1:ℚ)) w) z=0 := by
  have eq : w = ∑ i∈w.support, Finsupp.single i (w i) := (Finsupp.sum_single w).symm
  rw [eq,map_sum,Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  have ne : z≠F s := by
    intro e
    exact nz (Finset.mem_image.mpr ⟨s,hs,by rw [e]⟩)
  rw [Finsupp.linearCombination_single,Finsupp.smul_apply,Finsupp.smul_apply,
      Finsupp.single_eq_of_ne ne,smul_zero,smul_zero]

/- Read a finite list of specified back simplices on distinct front
simplices of a single representative of the same top class. -/
set_option maxHeartbeats 3600000 in
lemma write_rows (hq : 0 < q) {Y : Set E}
    (arcs : ∀ x∈Y, ∀ N : Finset E, ∃ f : ℝ → E,
      Continuous f ∧ f 0=x ∧ f 1∉N ∧ ∀ t, f t∈Y)
    (w : Chain (q+q) E)
    (hw : ChainIn Y w ∧ IsCycle w ∧ ¬∃ z, ChainIn Y z ∧ boundary (q+q) z=w)
    (P : Finset (Simplex q E)) (hP : ∀ s∈P, ∀ x, s x∈Y) :
  let a : Fin (q+1) → Fin (q+q+1) := fun i => ⟨i.val,by omega⟩
  let b : Fin (q+1) → Fin (q+q+1) := fun i => ⟨q+i.val,by omega⟩
  let F := fun s : Simplex (q+q) E =>
    s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩
  let G := fun s : Simplex (q+q) E =>
    s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩
  let D := fun g : Dual ℚ (Chain q E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (q+q) E =>
      g (Finsupp.single (G s) 1) • Finsupp.single (F s) (1:ℚ))
  ∃ t : Chain (q+q) E, (ChainIn Y t ∧ IsCycle t ∧ ¬∃ z, ChainIn Y z ∧ boundary (q+q) z=t) ∧
    ∀ s∈P, ∃ y : Simplex q E, ∀ g, (D g t) y = g (Finsupp.single s 1) := by
  intro a b F G D
  let at0 := fun z : Simplex q E => z (_root_.stdSimplex.vertex 0)
  let bad := P.image at0
  have build (U : Finset (Simplex q E)) (su : U ⊆ P) :
      ∃ t : Chain (q+q) E,
        (ChainIn Y t ∧ IsCycle t ∧ ¬∃ z, ChainIn Y z ∧ boundary (q+q) z=t) ∧
        ∃ H : Finset E, ∀ r∈U, ∃ y, at0 y∈H ∧ at0 y∉bad ∧
          ∀ g, (D g t) y = g (Finsupp.single r 1) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨w,hw,∅,by simp⟩
    | @insert s U _ ih =>
      obtain ⟨t,ht,H,old⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) su)
      have m : s∈P := su (Finset.mem_insert_self _ _)
      have im := hP s m
      have bd : at0 s∈bad := Finset.mem_image_of_mem at0 m
      let ghost := t.support.image (fun z => at0 (F z))
      obtain ⟨f,cf,f0,ne,mf⟩ := arcs (at0 s) (im _) (bad ∪ H ∪ ghost)
      simp only [Finset.mem_union,not_or] at ne
      obtain ⟨u,iu,first,one,tail⟩ := attach s hq im f cf f0 mf
      let y := F (simplexFace u 0)
      have eq : at0 y = f 1 := (at_marker u).1.trans one
      have ty : G (simplexFace u 0) = s := tail
      have ef : u (_root_.stdSimplex.vertex 0) = at0 s := first
      refine ⟨t+boundary (q+q) (Finsupp.single u 1),alter_top (by omega) u iu ht,insert (f 1) H,?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with e | e
      · subst r
        refine ⟨y,by rw [eq]; exact Finset.mem_insert_self _ _,by rw [eq]; exact ne.1.1,?_⟩
        intro g
        have sep : at0 y ≠ u (_root_.stdSimplex.vertex 0) := by
          rw [eq,ef]
          exact fun e => ne.1.1 (e.symm ▸ bd)
        have untouched : (D g t) y=0 :=
          unmarked F G t y (by change at0 y ∉ ghost; rw [eq]; exact ne.2) g
        have new : (D g (boundary (q+q) (Finsupp.single u 1))) y =
            if y=F (simplexFace u 0) then g (Finsupp.single (G (simplexFace u 0)) 1) else 0 :=
          (at_marker u).2 y sep g
        rw [map_add,Finsupp.add_apply,untouched,zero_add,new,if_pos rfl,ty]
      · obtain ⟨z,hz,nb,read⟩ := old r e
        refine ⟨z,Finset.mem_insert_of_mem hz,nb,?_⟩
        intro g
        have sep : at0 z ≠ u (_root_.stdSimplex.vertex 0) := by
          rw [ef]
          exact fun e => nb (e.symm ▸ bd)
        have neq : z≠F (simplexFace u 0) := by
          intro e
          have ez : at0 z=f 1 := (congrArg at0 e).trans eq
          exact ne.1.2 (ez ▸ hz)
        have new : (D g (boundary (q+q) (Finsupp.single u 1))) z =
            if z=F (simplexFace u 0) then g (Finsupp.single (G (simplexFace u 0)) 1) else 0 :=
          (at_marker u).2 z sep g
        rw [map_add,Finsupp.add_apply,new,if_neg neq,add_zero,read]
  obtain ⟨t,ht,H,hH⟩ := build P (Finset.Subset.refl P)
  refine ⟨t,ht,?_⟩
  intro s hs
  obtain ⟨y,_,_,h⟩ := hH s hs
  exact ⟨y,h⟩

end
end Route03.UniformTranspose

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1_H3_R1
open OMA.S_wp_hodge_conjecture Module Submodule Function Route03.UniformTranspose Set
open scoped Classical BigOperators

/-- Smooth diagonal realization of a single generator in the two gaps. -/
def H1 : Prop :=
  ∀ i j : ℕ, 0 < i → (j=i+1 ∨ j=i+2) → ∀ n X, SmoothProj n (i+j) X →
  ∀ A ⊆ X, SmallSupport n i A →
  ∀ x : Chain (2*i) (HSpace n), ChainIn A x → IsCycle x →
  ∃ y, ChainIn X y ∧ IsSmoothChain y ∧ IsCycle y ∧
    (∀ ω, OffDiagonalTest X (i+j) i ω → period ω y=0) ∧
    ∃ z, ChainIn X z ∧ boundary (2*i) z=x-y

/-- A nonzero top class and a finite spanning family for middle homology.
There is no duality or intersection pairing condition. -/
def H2 : Prop :=
  ∀ i : ℕ, 0 < i → ∀ n Y, SmoothProj n (2*i) Y →
  (∃ t : Chain (2*i+2*i) (HSpace n), ChainIn Y t ∧ IsCycle t ∧
    ¬∃ z, ChainIn Y z ∧ boundary (2*i+2*i) z=t) ∧
  let C := Chain (2*i) (HSpace n)
  let B := span ℚ {x : C | ∃ z, ChainIn Y z ∧ boundary (2*i) z=x}
  ∃ P : Finset C, (∀ y∈P, ChainIn Y y ∧ IsCycle y) ∧
    ∀ y : C, ChainIn Y y → IsCycle y → y∈B ⊔ span ℚ (P : Set C)

/-- Move the locus supporting a dual class in relation to a single
correspondence. Only an upper bound on its image is needed. -/
def H3 : Prop :=
  let C := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let S := fun n i (X : Set (HSpace n)) => B n i X ⊔ span ℚ {x : C n i |
    ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  ∀ n m p q r d, 0 < p → 0 < q → 0 < r →
  ∀ X Y, SmoothProj n (p+q) X → SmoothProj m d Y →
  ∀ R ⊆ X ×ˢ Y, (∃ (N : ℕ) (e : Fin (N+1) ≃ Fin (n+1) × Fin (m+1)),
    SmallSupport N (q+r) ((fun z : HSpace n × HSpace m => fun a =>
      z.1 ((e a.1).1,(e a.2).1)*z.2 ((e a.1).2,(e a.2).2)) '' R)) →
  ∀ u : Chain (2*p+2*q) (HSpace n), ChainIn X u → IsCycle u →
    (¬∃ z, ChainIn X z ∧ boundary (2*p+2*q) z=u) →
  ∀ v∈(B n q X).dualAnnihilator, ∀ b : Bool,
    let I : Fin (2*q+1) → Fin (2*p+2*q+1) :=
      fun t => ⟨if b then t.val else 2*p+t.val, by split <;> omega⟩
    let J : Fin (2*p+1) → Fin (2*p+2*q+1) :=
      fun t => ⟨if b then 2*q+t.val else t.val, by split <;> omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*p+2*q) (HSpace n) =>
      v (Finsupp.single (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩) 1) •
        Finsupp.single (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩) (1:ℚ))
      u ∈ S n p X →
    ∃ A ⊆ X, SmallSupport n p A ∧ (∀ c, ChainIn (X ∩ Aᶜ) c → IsCycle c → v c=0) ∧
      ∃ D ⊆ Y, SmallSupport m r D ∧ ∀ z∈R, z.1∈A → z.2∈D

/-- Relative Alexander–Whitney pairing on a cover by two cylinders.
One subset is open and the other is a projective algebraic subset of its factor. -/
def H4 : Prop :=
  ∀ n m i j (X A : Set (HSpace n)) (Y D : Set (HSpace m)), ProjAlg n X → ProjAlg m Y →
    ((IsOpen A ∧ D ⊆ Y ∧ ProjAlg m D) ∨ (IsOpen D ∧ A ⊆ X ∧ ProjAlg n A)) →
  ∀ (v : Dual ℚ (Chain (2*j) (HSpace n))) (g : Dual ℚ (Chain (2*i) (HSpace m))),
    (∀ z, ChainIn X z → v (boundary (2*j) z)=0) →
    (∀ z, ChainIn Y z → g (boundary (2*i) z)=0) →
    (∀ x, ChainIn (X ∩ A) x → IsCycle x → v x=0) →
    (∀ y, ChainIn (Y ∩ D) y → IsCycle y → g y=0) →
    let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
    let f := Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*j) (HSpace n × HSpace m) =>
      v (Finsupp.single (ContinuousMap.fst.comp
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)) 1) *
      g (Finsupp.single (ContinuousMap.snd.comp
        (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)) 1))
    ∀ w, ChainIn {z | z.1∈X ∧ z.2∈Y ∧ (z.1∈A ∨ z.2∈D)} w → IsCycle w → f w=0

set_option maxHeartbeats 3100000 in
lemma middle_test (fin : H2) :
  let C := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let S := fun n i (X : Set (HSpace n)) => B n i X ⊔ span ℚ {x : C n i |
    ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  ∀ i : ℕ, 0 < i → ∀ n Y, SmoothProj n (2*i) Y →
  ∃ t : Chain (2*i+2*i) (HSpace n), (ChainIn Y t ∧ IsCycle t ∧
    ¬∃ z, ChainIn Y z ∧ boundary (2*i+2*i) z=t) ∧
  ∀ g∈(B n i Y).dualAnnihilator,
    let a : Fin (2*i+1) → Fin (2*i+2*i+1) := fun u => ⟨u.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*i+1) := fun u => ⟨2*i+u.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*i) (HSpace n) =>
      g (Finsupp.single (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩) 1) •
        Finsupp.single (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩) (1:ℚ))
      t = 0 → ∀ y∈S n i Y, g y=0 := by
  intro C B S i hi n Y sm
  obtain ⟨⟨u,hu⟩,P,base,cover⟩ := fin i hi n Y sm
  let M : Finset (Simplex (2*i) (HSpace n)) := P.biUnion (fun y => y.support)
  have inside (s) (hs : s∈M) : ∀ x, s x∈Y := by
    obtain ⟨y,hy,sp⟩ := Finset.mem_biUnion.mp hs
    exact (base y hy).1 s (Finsupp.mem_support_iff.mp sp)
  have arcs (x) (hx : x∈Y) (bad : Finset (HSpace n)) :
      ∃ f : ℝ → HSpace n, Continuous f ∧ f 0=x ∧ f 1∉bad ∧ ∀ t, f t∈Y := by
    have sm' : SmoothProj n ((2*i-1)+1) Y := by rwa [show 2*i-1+1=2*i by omega]
    exact arc_avoiding sm' hx bad
  obtain ⟨t,ht,read⟩ := write_rows (q:=2*i) (by omega) arcs u hu M inside
  refine ⟨t,ht,?_⟩
  intro g hg a b dz
  have zero (s) (hs : s∈M) : g (Finsupp.single s 1)=0 := by
    obtain ⟨y,hy⟩ := read s hs
    exact (hy g).symm.trans (congrArg (fun v : C n i => v y) dz)
  have kill : B n i Y ≤ LinearMap.ker g := fun z hz => (mem_dualAnnihilator _).mp hg z hz
  have test : B n i Y ⊔ span ℚ (P : Set (C n i)) ≤ LinearMap.ker g := by
    apply sup_le kill
    apply span_le.mpr
    intro y hy
    change g y=0
    have dec : y = ∑ s∈y.support, y s • Finsupp.single s 1 := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single y).symm
    rw [dec,map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    rw [map_smul,zero _ (Finset.mem_biUnion.mpr ⟨y,hy,hs⟩),smul_zero]
  suffices S n i Y ≤ LinearMap.ker g from fun y hy => this hy
  apply sup_le kill
  apply span_le.mpr
  rintro y ⟨Z,zy,_,iy,cy⟩
  exact test (cover y (fun s hs t => zy (iy s hs t)) cy)

lemma segre_swap {i n m : ℕ} {R : Set (HSpace n × HSpace m)}
    (h : ∃ (N : ℕ) (e : Fin (N+1) ≃ Fin (n+1) × Fin (m+1)),
      SmallSupport N i ((fun z : HSpace n × HSpace m => fun a =>
        z.1 ((e a.1).1,(e a.2).1)*z.2 ((e a.1).2,(e a.2).2)) '' R)) :
    ∃ (N : ℕ) (e : Fin (N+1) ≃ Fin (m+1) × Fin (n+1)),
      SmallSupport N i ((fun z : HSpace m × HSpace n => fun a =>
        z.1 ((e a.1).1,(e a.2).1)*z.2 ((e a.1).2,(e a.2).2)) '' (Prod.swap '' R)) := by
  obtain ⟨N,e,sm⟩ := h
  let d := e.trans (Equiv.prodComm _ _)
  refine ⟨N,d,?_⟩
  rw [Set.image_image]
  have eq : (fun z : HSpace n × HSpace m => fun a : Fin (N+1) × Fin (N+1) =>
      z.swap.1 ((d a.1).1,(d a.2).1)*z.swap.2 ((d a.1).2,(d a.2).2)) =
      fun z a => z.1 ((e a.1).1,(e a.2).1)*z.2 ((e a.1).2,(e a.2).2) := by
    funext z a
    exact mul_comm _ _
  rw [eq]
  exact sm

lemma closed {i : ℕ} {E : Type} [TopologicalSpace E] {X : Set E}
    {v : Dual ℚ (Chain i E)}
    (h : v∈(span ℚ {x : Chain i E | ∃ z, ChainIn X z ∧ boundary i z=x}).dualAnnihilator) :
    ∀ z, ChainIn X z → v (boundary i z)=0 := by
  intro z hz
  exact (mem_dualAnnihilator _).mp h _ (subset_span ⟨z,hz,rfl⟩)

lemma diagonal (realize : H1) :
  let C := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let S := fun n i (X : Set (HSpace n)) => B n i X ⊔ span ℚ {x : C n i |
    ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  ∀ i j : ℕ, 0 < i → (j=i+1 ∨ j=i+2) → ∀ n X, SmoothProj n (i+j) X →
    S n i X ≤ B n i X ⊔ span ℚ {x : C n i | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ ω, OffDiagonalTest X (i+j) i ω → period ω x=0} := by
  intro C B S i j hi gap n X sm
  apply sup_le le_sup_left
  apply span_le.mpr
  rintro x ⟨A,sub,hA,hx,cy⟩
  obtain ⟨y,iy,sy,zy,hy,b⟩ := realize i j hi gap n X sm A sub hA x hx cy
  exact mem_sup.mpr ⟨x-y,subset_span b,y,subset_span ⟨iy,sy,zy,hy⟩,sub_add_cancel x y⟩

set_option maxHeartbeats 6700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1.H3 := by
  intro realize fin move pair
  let C := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let S := fun n i (X : Set (HSpace n)) => B n i X ⊔ span ℚ {x : C n i |
    ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x}
  let cut := fun n m i j (E : Type) [TopologicalSpace E]
      (F : C(E,HSpace n)) (G : C(E,HSpace m)) =>
    let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*j) E =>
      (Dual.eval ℚ (C n j) (Finsupp.single (F.comp
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)) 1)).smulRight
        (Finsupp.single (G.comp
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)) (1:ℚ)))
  let cap := fun n => fun i j => cut n n i j (HSpace n) (ContinuousMap.id _) (ContinuousMap.id _)
  let top := fun n i j (X : Set (HSpace n)) (u : Chain (2*i+2*j) (HSpace n)) =>
    ChainIn X u ∧ IsCycle u ∧ ¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u
  let rev := fun n m i j (E : Type) [TopologicalSpace E]
      (F : C(E,HSpace n)) (G : C(E,HSpace m)) =>
    let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*j) E =>
      (Dual.eval ℚ (C m i) (Finsupp.single (G.comp
        (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)) 1)).smulRight
        (Finsupp.single (F.comp
          (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)) (1:ℚ)))
  intro i j hi gap n X sx u hu
  intro Q
  have hj : 0 < j := by omega
  refine ⟨diagonal realize i j hi gap n X sx,?_⟩
  intro m Y sy R rxy alg w iw cw
  obtain ⟨t,ht,detect⟩ := middle_test fin i hi m Y sy
  let F : C(HSpace n × HSpace m,HSpace n) := ⟨Prod.fst,continuous_fst⟩
  let G : C(HSpace n × HSpace m,HSpace m) := ⟨Prod.snd,continuous_snd⟩
  let P := cut n m i j _ F G w
  let T := rev n m i j _ F G w
  let M := cap m i i t
  let D := rev m m i i _ (ContinuousMap.id _) (ContinuousMap.id _) t
  let A := {v : Dual ℚ (C n j) | v∈(B n j X).dualAnnihilator ∧ cap n i j u v∈S n i X}
  have swap (v : Dual ℚ (C n j)) (g : Dual ℚ (C m i)) : v (T g) = g (P v) := by
    unfold T rev P cut
    exact pair_of_rows w v g
  have endpair (v g : Dual ℚ (C m i)) : v (D g) = g (M v) := by
    unfold D rev M cap cut
    exact pair_of_rows t v g
  have kernel (g) (hg : g∈(B m i Y).dualAnnihilator) (dz : D g=0) :
      ∀ y∈S m i Y, g y=0 := by
    apply detect g hg
    simp only [D,rev,ContinuousMap.id_comp,evaluate_row] at dz
    exact dz
  have ann {r l} {Z : Set (HSpace r)} {f : Dual ℚ (C r l)}
      (hf : f∈(S r l Z).dualAnnihilator) : f∈(B r l Z).dualAnnihilator :=
    (mem_dualAnnihilator _).mpr fun x hx =>
      (mem_dualAnnihilator _).mp hf x ((le_sup_left : B r l Z ≤ S r l Z) hx)
  have kill {r l} {Z : Set (HSpace r)} {f : Dual ℚ (C r l)}
      (hf : f∈(S r l Z).dualAnnihilator) {V} (vz : V ⊆ Z) (sm : SmallSupport r l V) :
      ∀ y, ChainIn (Z ∩ V) y → IsCycle y → f y=0 := by
    intro y iy cy
    apply (mem_dualAnnihilator _).mp hf
    apply (le_sup_right : span ℚ {x : C r l |
      ∃ B ⊆ Z, SmallSupport r l B ∧ ChainIn B x ∧ IsCycle x} ≤ S r l Z)
    exact subset_span ⟨V,vz,sm,fun s hs u => (iy s hs u).2,cy⟩
  have forward (v) (hv : v∈A) : P v ∈ S m i Y := by
    have suppCap : cap n i j u v∈S n i X := hv.2
    simp only [cap,cut,ContinuousMap.id_comp,evaluate_row] at suppCap
    obtain ⟨B,_,sm,zv,V,vy,small,projects⟩ :=
      move n m i j i (2*i) hi hj hi X Y sx sy R rxy (by rwa [Nat.add_comm j i])
        u hu.1 hu.2.1 hu.2.2 v hv.1 true suppCap
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro g hg
    have hcover : ChainIn {z : HSpace n × HSpace m |
        z.1∈X ∧ z.2∈Y ∧ (z.1∈Bᶜ ∨ z.2∈V)} w := by
      intro s hs r
      have e := iw s hs r
      have a := rxy e
      refine ⟨a.1,a.2,?_⟩
      exact or_iff_not_imp_left.mpr fun h =>
        projects _ e (by simpa only [mem_compl_iff,not_not] using h)
    have val := pair n m i j X Bᶜ Y V sx.1 sy.1
      (.inl ⟨(Route04.SectionZero.projective_compact sm.1).isClosed.isOpen_compl,vy,small.1⟩)
      v g (closed hv.1) (closed (ann hg)) zv (kill hg vy small) w hcover cw
    simp only [P,cut,pair_test]
    exact val
  have reverse (g) (hg : g∈(B m i Y).dualAnnihilator) (suppCap : D g∈S m i Y) :
      T g ∈ S n j X := by
    simp only [D,rev,ContinuousMap.id_comp,evaluate_row] at suppCap
    have flip : Prod.swap '' R ⊆ Y ×ˢ X := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨(rxy hz).2,(rxy hz).1⟩
    obtain ⟨B,_,sm,zg,V,vx,small,projects⟩ :=
      move m n i i j (i+j) hi hi hj Y X (by rwa [← two_mul]) sx
        (Prod.swap '' R) flip (segre_swap alg) t ht.1 ht.2.1 ht.2.2 g hg false suppCap
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro v hv
    have hcover : ChainIn {z : HSpace n × HSpace m |
        z.1∈X ∧ z.2∈Y ∧ (z.1∈V ∨ z.2∈Bᶜ)} w := by
      intro s hs r
      have e := iw s hs r
      have a := rxy e
      refine ⟨a.1,a.2,?_⟩
      by_cases h : (s r).2∈B
      · exact .inl (projects _ ⟨s r,e,rfl⟩ h)
      · exact .inr h
    have val := pair n m i j X V Y Bᶜ sx.1 sy.1
      (.inr ⟨(Route04.SectionZero.projective_compact sm.1).isClosed.isOpen_compl,vx,small.1⟩)
      v g (closed (ann hv)) (closed hg) (kill hv vx small) zg w hcover cw
    rw [swap]
    simp only [P,cut,pair_test]
    exact val
  obtain ⟨L,sl,eq⟩ := simultaneous (S m i Y) (B m i Y) (S n j X)
    A P M D T swap endpair kernel forward reverse
  refine ⟨t,ht,L,sl,?_⟩
  intro v hv suppCap
  exact ⟨forward v ⟨hv,suppCap⟩,eq v ⟨hv,suppCap⟩⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1_H3_R1
end
