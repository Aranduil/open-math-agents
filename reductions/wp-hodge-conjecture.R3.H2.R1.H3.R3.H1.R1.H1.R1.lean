import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1
import Mathlib

/-!
# A chain transpose and the geometry of the third Segre power
Credit: @Zihanbubu. This continues @William7743's duality step in
the singular-chain formulation by @Hennyrick.

The sole remaining input is the existence of a smooth rational
top cycle not bounding in positive dimension. The zero-dimensional case uses the mass
lemma from the parent reduction.
No duality, comparison theorem or Hodge condition is needed as
an input to the argument below.

We construct the transpose of the specified cap map explicitly.
The sign calculation is the Alexander-Whitney formula (compare
Hatcher, Algebraic Topology, Section 3.2). The two missing terms
at the common vertex cancel. We check support and smoothness
on the actual front faces. The pairing works for all test
cochains, without assuming the tests closed.

For the Segre cube, homogenized slice equations and cubic equations
at every base index characterize decomposability. Partial traces
split the tensor embedding on projectors. This also recovers
injectivity of the chart differential, without a choice of phase.
The proof includes dimension zero.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Module
open scoped Classical BigOperators


section
variable {E : Type} [TopologicalSpace E]

private def awF (p q : ℕ) (s : Simplex (q+p) E) : Simplex p E :=
  s.comp ⟨_root_.stdSimplex.map (fun t : Fin (p+1) =>
    (⟨t.val, by omega⟩ : Fin (q+p+1))), _root_.stdSimplex.continuous_map _⟩

private def awB (p q : ℕ) (s : Simplex (q+p) E) : Simplex q E :=
  s.comp ⟨_root_.stdSimplex.map (fun t : Fin (q+1) =>
    (⟨p+t.val, by omega⟩ : Fin (q+p+1))), _root_.stdSimplex.continuous_map _⟩

private def awG (p q : ℕ) (s : Simplex (q+p+1) E) : Simplex p E :=
  s.comp ⟨_root_.stdSimplex.map (fun t : Fin (p+1) =>
    (⟨t.val, by omega⟩ : Fin (q+p+2))), _root_.stdSimplex.continuous_map _⟩

private def awC (p q : ℕ) (s : Simplex (q+p+1) E) : Simplex (q+1) E :=
  s.comp ⟨_root_.stdSimplex.map (fun t : Fin (q+2) =>
    (⟨p+t.val, by omega⟩ : Fin (q+p+2))), _root_.stdSimplex.continuous_map _⟩

private theorem aw_map_eq {m r : ℕ} (s : Simplex r E) (x : BarySimplex m)
    (f g : Fin (m+1) → Fin (r+1)) (h : ∀ i, f i = g i) :
    s (_root_.stdSimplex.map f x) = s (_root_.stdSimplex.map g x) := by
  rw [funext h]

private theorem aw_skip {r : ℕ} (i : Fin (r+1)) (t : Fin r) :
    (i.succAbove t).val = if t.val < i.val then t.val else t.val+1 := by
  change (if t.val < i.val then t.castSucc else t.succ).val = _
  split_ifs <;> rfl

private theorem aw_left (p q : ℕ) (s : Simplex (q+p+1) E) (i : Fin (p+1)) :
    awF p q (simplexFace s ⟨i.val, by omega⟩) = simplexFace (awF (p+1) q s) i.castSucc ∧
    awB p q (simplexFace s ⟨i.val, by omega⟩) = awB (p+1) q s := by
  constructor <;> apply ContinuousMap.ext <;> intro x <;>
    simp only [awF, awB, simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply] <;>
    apply aw_map_eq <;> intro t <;> apply Fin.ext <;>
    simp only [Function.comp_apply, aw_skip, Fin.val_castSucc]
  split_ifs <;> omega

private theorem aw_right (p q : ℕ) (s : Simplex (q+p+1) E) (j : Fin (q+1)) :
    awF p q (simplexFace s ⟨p+1+j.val, by omega⟩) = awG p q s ∧
    awB p q (simplexFace s ⟨p+1+j.val, by omega⟩) = simplexFace (awC p q s) j.succ := by
  constructor <;> apply ContinuousMap.ext <;> intro x <;>
    simp only [awF, awB, awG, awC, simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply] <;>
    apply aw_map_eq <;> intro t <;> apply Fin.ext <;>
    simp only [Function.comp_apply, aw_skip, Fin.val_succ] <;>
    split_ifs <;> omega

private theorem aw_shared (p q : ℕ) (s : Simplex (q+p+1) E) :
    simplexFace (awF (p+1) q s) (Fin.last (p+1)) = awG p q s ∧
    awB (p+1) q s = simplexFace (awC p q s) 0 := by
  constructor <;> apply ContinuousMap.ext <;> intro x <;>
    simp only [awF, awB, awG, awC, simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply] <;>
    apply aw_map_eq <;> intro t <;> apply Fin.ext <;>
    simp only [Function.comp_apply, Fin.succAbove_last, Fin.succAbove_zero,
      Fin.val_castSucc, Fin.val_succ]
  omega

end

private theorem aw_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} (s : Simplex k E) (f : Fin (l+1) → Fin (k+1)) (h : IsSmoothSimplex s) :
    IsSmoothSimplex (s.comp ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩) := by
  obtain ⟨g,hg,hs⟩ := h
  let b : Param l → Fin (l+1) → ℝ := fun u =>
    Fin.cons (α := fun _ => ℝ) (1 - ∑ i, u i) u
  let L : (Fin (l+1) → ℝ) →L[ℝ] (Fin (k+1) → ℝ) :=
    ⟨FunOnFinite.linearMap ℝ ℝ f, FunOnFinite.continuous_linearMap ℝ ℝ f⟩
  refine ⟨fun u => g (fun i => L (b u) i.succ), ?_, ?_⟩
  · intro r
    have hb : ContDiff ℝ r b := by
      apply contDiff_pi.2
      intro j
      cases j using Fin.cases with
      | zero =>
        simp only [b, Fin.cons_zero]
        exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
      | succ j =>
        simp only [b, Fin.cons_succ]
        exact contDiff_apply ℝ ℝ j
    exact (hg r).comp (contDiff_pi.2 fun i =>
      (contDiff_apply ℝ ℝ i.succ).comp (L.contDiff.comp hb))
  · intro t
    have hb : b (fun i => t.val i.succ) = t.val := by
      funext j
      cases j using Fin.cases with
      | zero =>
        simp only [b, Fin.cons_zero]
        exact sub_eq_of_eq_add (by rw [← Fin.sum_univ_succ]; exact t.property.2.symm)
      | succ j => simp only [b, Fin.cons_succ]
    simp only [hb]
    exact hs (_root_.stdSimplex.map f t)


private lemma aw_split {M : Type} [AddCommGroup M] [Module ℚ M]
    (p q : ℕ) (a : Fin (q+p+2) → M) (b : Fin (p+2) → M) (c : Fin (q+2) → M)
    (hb : ∀ i : Fin (p+1), a ⟨i.val, by omega⟩ = b i.castSucc)
    (hc : ∀ j : Fin (q+1), a ⟨p+1+j.val, by omega⟩ = c j.succ)
    (hcancel : b (Fin.last (p+1)) = c 0) :
    (∑ k, ((-1:ℚ)^k.val) • a k) =
      (∑ k, ((-1:ℚ)^k.val) • b k) + ((-1:ℚ)^p) • (∑ k, ((-1:ℚ)^k.val) • c k) := by
  let e := finCongr (show p+1+(q+1) = q+p+2 by omega)
  rw [← Equiv.sum_comp e (fun k => ((-1:ℚ)^k.val) • a k), Fin.sum_univ_add]
  conv_rhs => lhs; rw [Fin.sum_univ_castSucc]
  conv_rhs => rhs; rhs; rw [Fin.sum_univ_succ]
  have l (i : Fin (p+1)) : a (e (i.castAdd (q+1))) = b i.castSucc := hb i
  have r (j : Fin (q+1)) : a (e (j.natAdd (p+1))) = c j.succ := hc j
  simp only [l, r, hcancel, Fin.val_last, Fin.val_zero, Fin.val_castSucc, Fin.val_succ,
    pow_zero, one_smul, smul_add, Finset.smul_sum, smul_smul, ← pow_add]
  change (∑ i : Fin (p+1), ((-1:ℚ)^i.val) • b i.castSucc) +
    (∑ j : Fin (q+1), ((-1:ℚ)^(p+1+j.val)) • c j.succ) = _
  simp only [Nat.add_right_comm p 1, Nat.add_assoc, pow_succ (-1:ℚ) p, mul_neg_one, neg_smul]
  abel


section
variable {E : Type} [TopologicalSpace E]

private def cut (p q : ℕ) (w : Dual ℚ (Chain q E)) :
    Chain (q+p) E →ₗ[ℚ] Chain p E :=
  Finsupp.linearCombination ℚ fun s =>
    Finsupp.single (awF p q s) (w (Finsupp.single (awB p q s) 1))

private def cap (p q : ℕ) (v : Dual ℚ (Chain p E)) :
    Chain (q+p) E →ₗ[ℚ] Chain q E :=
  Finsupp.linearCombination ℚ fun s =>
    Finsupp.single (awB p q s) (v (Finsupp.single (awF p q s) 1))

private lemma one_coeff {k : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    (f : Chain k E →ₗ[ℚ] M) (s : Simplex k E) (x : ℚ) :
    f (Finsupp.single s x) = x • f (Finsupp.single s 1) := by
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma transpose (p q : ℕ) (w : Dual ℚ (Chain q E))
    (v : Dual ℚ (Chain p E)) (u : Chain (q+p) E) :
    w (cap p q v u) = v (cut p q w u) := by
  simp only [cap, cut, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [one_coeff w, one_coeff v (awF p q s) (w (Finsupp.single (awB p q s) 1))]
  simp only [smul_eq_mul]
  ring

private lemma source (p q : ℕ) (w : Dual ℚ (Chain q E)) (u : Chain (q+p) E)
    (t : Simplex p E) (ht : cut p q w u t ≠ 0) :
    ∃ s : Simplex (q+p) E, u s ≠ 0 ∧ awF p q s = t := by
  by_contra! bad
  apply ht
  simp only [cut, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne
    (Ne.symm (bad s (Finsupp.mem_support_iff.mp hs))), smul_zero]

private lemma in_cut (p q : ℕ) (w : Dual ℚ (Chain q E)) {u : Chain (q+p) E}
    {X : Set E} (hu : ChainIn X u) : ChainIn X (cut p q w u) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := source p q w u t ht
  exact fun _ => hu s hs _

private lemma at_one {k : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    (f g : Chain k E →ₗ[ℚ] M) (u : Chain k E)
    (h : ∀ s, u s ≠ 0 → f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f u = g u := by
  have he : u = ∑ s ∈ u.support, Finsupp.single s (u s) := by
    exact (Finsupp.sum_single u).symm
  conv_lhs => rw [he, map_sum]
  conv_rhs => rw [he, map_sum]
  exact Finset.sum_congr rfl fun s hs => by
    rw [one_coeff f, one_coeff g, h s (Finsupp.mem_support_iff.mp hs)]

end

section
variable {E : Type} [TopologicalSpace E]

private lemma face_term (p q : ℕ) (w : Dual ℚ (Chain q E))
    (s : Simplex (q+p+1) E)
    (hw : w (boundary q (Finsupp.single (awC p q s) 1)) = 0) :
    cut p q w (boundary (q+p) (Finsupp.single s 1)) =
      boundary p (cut (p+1) q w (Finsupp.single s 1)) := by
  let atom := fun (x : Simplex p E) (y : Simplex q E) =>
    Finsupp.single x (w (Finsupp.single y 1))
  let a := fun k : Fin (q+p+2) =>
    atom (awF p q (simplexFace s k)) (awB p q (simplexFace s k))
  let b := fun k : Fin (p+2) =>
    atom (simplexFace (awF (p+1) q s) k) (awB (p+1) q s)
  let c := fun k : Fin (q+2) =>
    atom (awG p q s) (simplexFace (awC p q s) k)
  have h := aw_split p q a b c (by
    intro i
    dsimp only [a,b]
    rw [(aw_left p q s i).1, (aw_left p q s i).2]) (by
    intro j
    dsimp only [a,c]
    rw [(aw_right p q s j).1, (aw_right p q s j).2]) (by
    dsimp only [b,c]
    rw [(aw_shared p q s).1, (aw_shared p q s).2])
  have hc : (∑ k, ((-1:ℚ)^k.val) • c k) = 0 := by
    let g : ℚ →ₗ[ℚ] Chain p E := Finsupp.lsingle (awG p q s)
    rw [← g.map_zero, ← hw, boundary, Finsupp.linearCombination_single, one_smul,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_coeff w, map_smul]
    rfl
  rw [hc, smul_zero, add_zero] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · simp only [boundary, cut, Finsupp.linearCombination_single, one_smul, map_sum, a, atom]
  · simp only [cut, boundary, Finsupp.linearCombination_single, one_smul, Finset.smul_sum,
      b, atom, Finsupp.smul_single, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]

private lemma cut_cycle (p q : ℕ) (w : Dual ℚ (Chain q E))
    {X : Set E} (hw : ∀ z : Chain (q+1) E, ChainIn X z → w (boundary q z) = 0)
    {u : Chain (q+p) E} (hu : ChainIn X u) (hz : IsCycle u) :
    IsCycle (cut p q w u) := by
  cases p with
  | zero => trivial
  | succ p =>
    change boundary (q+p) u = 0 at hz
    change boundary p (cut (p+1) q w u) = 0
    have eq := at_one ((cut p q w).comp (boundary (q+p)))
      ((boundary p).comp (cut (p+1) q w)) u (fun s hs =>
        face_term p q w s (hw _ (by
          intro t ht
          by_cases e : t = awC p q s
          · subst t
            exact fun _ => hu s hs _
          · exact (ht (Finsupp.single_eq_of_ne e)).elim)))
    simpa only [LinearMap.comp_apply, hz, map_zero] using eq.symm

end


section
open Filter Topology
variable {n N : ℕ}

private def tensor3 (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (z : Fin 3 → Fin (n+1) → ℂ) : Fin (N+1) → ℂ :=
  fun a => ∏ t, z t (e a t)

private def embed3 (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (x : Fin 3 → HSpace n) : HSpace N :=
  fun ab => ∏ t, x t (e ab.1 t, e ab.2 t)

private def image3 (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (Z : Set (HSpace n)) : Set (HSpace N) :=
  {y | ∃ x : Fin 3 → HSpace n, (∀ t, x t ∈ Z) ∧
    ∀ a b, y (a,b) = ∏ t, x t (e a t, e b t)}

private theorem tensor_ne (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (z : Fin 3 → Fin (n+1) → ℂ) (hz : ∀ t, z t ≠ 0) : tensor3 e z ≠ 0 := by
  have h : ∀ t, ∃ i, z t i ≠ 0 := by
    intro t
    by_contra! ht
    exact hz t (funext ht)
  choose i hi using h
  intro h0
  have he := congrFun h0 (e.symm i)
  simp only [tensor3, Equiv.apply_symm_apply, Pi.zero_apply] at he
  exact (Finset.prod_ne_zero_iff.mpr fun t _ => hi t) he

private theorem tensor_proj (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (z : Fin 3 → Fin (n+1) → ℂ) :
    projPt (tensor3 e z) = embed3 e (fun t => projPt (z t)) := by
  have hd : (∑ a, tensor3 e z a * star (tensor3 e z a)) =
      ∏ t, ∑ i, z t i * star (z t i) := by
    let g (t : Fin 3) (i : Fin (n+1)) := z t i * star (z t i)
    refine Eq.trans ?_ (Fintype.prod_sum g).symm
    refine Eq.trans ?_ (e.sum_comp fun i => ∏ t, g t (i t))
    simp only [tensor3, g, star_prod, Finset.prod_mul_distrib]
  funext p
  simp only [projPt, embed3, hd, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  simp only [tensor3, star_prod]

private theorem tensor_trace (z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    ∑ i, projPt z (i,i) = 1 := by
  have hi : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i,hi⟩ := hi
  have hp : 0 < ∑ j, Complex.normSq (z j) :=
    Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  simp only [projPt, ← Finset.sum_div]
  apply div_self
  simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum]
  exact_mod_cast hp.ne'

-- Take the partial trace in the other two tensor factors.
private def partial3 (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1))) :
    HSpace N →ₗ[ℝ] (Fin 3 → HSpace n) where
  toFun y t p := ∑ v : Fin 3 → Fin (n+1), if v t = p.1 then
    y (e.symm v, e.symm (Function.update v t p.2)) else 0
  map_add' y z := by
    funext t p
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    split <;> simp
  map_smul' a y := by
    funext t p
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro v _
    split <;> simp

private theorem partial3_embed (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (x : Fin 3 → HSpace n) (hx : ∀ i, ∑ j, x i (j,j) = 1) :
    partial3 e (embed3 e x) = x := by
  funext t p
  let g (i : Fin 3) (j : Fin (n+1)) : ℂ :=
    if i = t then (if j = p.1 then x t p else 0) else x i (j,j)
  trans ∑ v : Fin 3 → Fin (n+1), ∏ i, g i (v i)
  · change (∑ v : Fin 3 → Fin (n+1), if v t = p.1 then
        embed3 e x (e.symm v, e.symm (Function.update v t p.2)) else 0) = _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v t = p.1
    · simp only [if_pos h, embed3, Equiv.apply_symm_apply]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = t
      · subst i
        simp [g, h]
      · simp [g, hi]
    · rw [if_neg h]
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [g,h])).symm
  · rw [← Fintype.prod_sum g, Finset.prod_eq_single t]
    · simp [g]
    · intro i _ hi
      simp [g, hi, hx]
    · simp

private theorem retr3 (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1))) :
    ∃ R : HSpace N →L[ℝ] (Fin 3 → HSpace n), ∀ z : Fin 3 → Fin (n+1) → ℂ,
      (∀ t, z t ≠ 0) → R (projPt (tensor3 e z)) = fun t => projPt (z t) := by
  refine ⟨(partial3 e).toContinuousLinearMap, ?_⟩
  intro z hz
  rw [tensor_proj]
  exact partial3_embed e (fun t => projPt (z t)) (fun t => tensor_trace _ (hz t))


section
open MvPolynomial

private def algIndex (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (r : Fin (N+1)) (t : Fin 3) (a : Fin (n+1)) : Fin (N+1) :=
  e.symm (Function.update (e r) t a)

private def algCubic (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (r a : Fin (N+1)) : MvPolynomial (Fin (N+1)) ℂ :=
  X a * X r ^ 2 - ∏ t, X (algIndex e r t (e a t))

private theorem alg_cubic_hom (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (r a : Fin (N+1)) : (algCubic e r a).IsHomogeneous 3 := by
  unfold algCubic
  rw [Fin.prod_univ_three]
  exact ((isHomogeneous_X ℂ _).mul (isHomogeneous_X_pow _ 2)).sub
    (((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).mul (isHomogeneous_X ℂ _))

private theorem alg_cubic_zero (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (z : Fin 3 → Fin (n+1) → ℂ) (r a : Fin (N+1)) :
    eval (tensor3 e z) (algCubic e r a) = 0 := by
  simp [algCubic, tensor3, algIndex, Fin.prod_univ_three, Function.update_apply]
  ring

private theorem alg_slice (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (z : Fin 3 → Fin (n+1) → ℂ) (r : Fin (N+1)) (t : Fin 3) :
    ∃ c : ℂ, tensor3 e z ∘ algIndex e r t = c • z t := by
  refine ⟨∏ u ∈ Finset.univ.erase t, z u (e r u), ?_⟩
  funext i
  simp only [Function.comp_apply, tensor3, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro u hu
    simp [algIndex, (Finset.mem_erase.mp hu).1]
  · simp [algIndex]

-- This also covers the zero slice and constant equations.
private theorem alg_eval_scale {d : ℕ} {f : MvPolynomial (Fin (n+1)) ℂ}
    (hf : f.IsHomogeneous d) (z : Fin (n+1) → ℂ) (c : ℂ) :
    eval (c • z) f = c ^ d * eval z f := by
  rw [← f.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hf.degree_eq_sum_deg_support hm]
  ring

private theorem alg_projective (w : Fin (N+1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    projPt (c • w) = projPt w := by
  have push (i j : Fin (N+1)) :
      c * w i * star (c * w j) = c * star c * (w i * star (w j)) := by
    rw [star_mul]
    ring
  funext a
  simp only [projPt, Pi.smul_apply, smul_eq_mul, push]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (mul_ne_zero hc (star_ne_zero.mpr hc))]

private theorem alg3 (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1))) {Z : Set (HSpace n)}
    (hZ : ProjAlg n Z) : ProjAlg N (image3 e Z) := by
  obtain ⟨F, hF, hZ⟩ := hZ
  let equations : Set (MvPolynomial (Fin (N+1)) ℂ) :=
    {g | (∃ r a, g = algCubic e r a) ∨
         ∃ r t, ∃ f ∈ F, g = rename (algIndex e r t) f}
  refine ⟨equations, ?_, ?_⟩
  · intro g hg
    rcases hg with (⟨r,a,rfl⟩ | ⟨r,t,f,hf,rfl⟩)
    · exact ⟨3, alg_cubic_hom e r a⟩
    · obtain ⟨d, hd⟩ := hF f hf
      exact ⟨d, hd.rename_isHomogeneous⟩
  intro y
  constructor
  · rintro ⟨x,hx,hy⟩
    choose z hnz hpz hz using fun t => (hZ (x t)).mp (hx t)
    refine ⟨tensor3 e z, tensor_ne e z hnz, ?_, ?_⟩
    · rw [tensor_proj e z]
      funext ab
      obtain ⟨a,b⟩ := ab
      rw [hy a b]
      simp only [embed3, hpz]
    · intro g hg
      rcases hg with (⟨r,a,rfl⟩ | ⟨r,t,f,hf,rfl⟩)
      · exact alg_cubic_zero e z r a
      · obtain ⟨d,hd⟩ := hF f hf
        obtain ⟨c,hc⟩ := alg_slice e z r t
        rw [eval_rename, hc, alg_eval_scale hd, hz t f hf, mul_zero]
  · rintro ⟨w,hw,rfl,h⟩
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hw
    change w r ≠ 0 at hr
    let z := fun t => w ∘ algIndex e r t
    have hnz (t : Fin 3) : z t ≠ 0 := by
      intro he
      apply hr
      simpa [z, algIndex] using congrFun he (e r t)
    have ha : tensor3 e z = (w r ^ 2) • w := by
      funext a
      have he := h (algCubic e r a) (Or.inl ⟨r,a,rfl⟩)
      simp only [algCubic, map_sub, map_mul, map_pow, eval_X, map_prod, sub_eq_zero] at he
      exact he.symm.trans (mul_comm _ _)
    refine ⟨fun t => projPt (z t), ?_, ?_⟩
    · intro t
      refine (hZ _).mpr ⟨z t, hnz t, rfl, ?_⟩
      intro f hf
      have he := h (rename (algIndex e r t) f) (Or.inr ⟨r,t,f,hf,rfl⟩)
      rw [eval_rename] at he
      exact he
    · have hy : projPt w = embed3 e (fun t => projPt (z t)) := by
        rw [← tensor_proj e z, ha, alg_projective w (pow_ne_zero 2 hr)]
      exact fun a b => congrFun hy (a,b)

end

private lemma connected3 (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    {Z : Set (HSpace n)} (hc : IsConnected Z) : IsConnected (image3 e Z) := by
  have h : IsConnected (Set.univ.pi (fun _ : Fin 3 => Z)) :=
    isConnected_univ_pi.mpr fun _ => hc
  have eq : image3 e Z = (embed3 e) '' (Set.univ.pi (fun _ : Fin 3 => Z)) := by
    ext y
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x, fun t _ => hx t, funext fun ⟨a,b⟩ => (he a b).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x, fun t => hx t trivial,fun _ _ => rfl⟩
  rw [eq]
  exact h.image _ (show Continuous (embed3 e) by unfold embed3; fun_prop).continuousOn

private theorem imm3 {d : ℕ} (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)))
    (R : HSpace N →L[ℝ] (Fin 3 → HSpace n))
    (rR : ∀ z : Fin 3 → Fin (n+1) → ℂ, (∀ t, z t ≠ 0) →
      R (projPt (tensor3 e z)) = fun t => projPt (z t))
    (L : HChartSpace (3*d) ≃L[ℂ] (Fin 3 → HChartSpace d))
    (g : Fin 3 → HChartSpace d → (Fin (n+1) → ℂ)) (u : HChartSpace (3*d))
    (hg : ∀ t, DifferentiableAt ℂ (g t) (L u t))
    (hn : ∀ t, g t (L u t) ≠ 0)
    (hi : ∀ t, Function.Injective (fderiv ℝ (fun x => projPt (g t x)) (L u t))) :
    Function.Injective (fderiv ℝ (fun x => projPt (tensor3 e (fun t => g t (L x t)))) u) := by
  let E : Fin 3 → HChartSpace (3*d) →L[ℝ] HChartSpace d :=
    fun t => (ContinuousLinearMap.proj t : (Fin 3 → HChartSpace d) →L[ℝ] HChartSpace d).comp
      (L.toContinuousLinearMap.restrictScalars ℝ)
  let S : Fin 3 → HSpace N →L[ℝ] HSpace n :=
    fun t => (ContinuousLinearMap.proj t : (Fin 3 → HSpace n) →L[ℝ] HSpace n).comp R
  let a := fun t x => projPt (g t x)
  have da (t : Fin 3) : DifferentiableAt ℝ (a t) (L u t) := by
    by_contra bad
    have he := hi t
    change Function.Injective (fderiv ℝ (a t) (L u t)) at he
    rw [fderiv_zero_of_not_differentiableAt bad] at he
    have h : Subsingleton (HChartSpace d) := ⟨fun x y => he (by simp)⟩
    have e0 : a t = fun _ => a t (L u t) := funext fun x =>
      congrArg (a t) (Subsingleton.elim _ _)
    apply bad
    rw [e0]
    exact differentiableAt_const _
  let F := fun x => projPt (tensor3 e (fun t => g t (L x t)))
  have dF : DifferentiableAt ℝ F u := by
    have ef : F = fun x => embed3 e (fun t => a t (E t x)) := funext fun _ => tensor_proj e _
    rw [ef]
    apply differentiableAt_pi.mpr
    intro i
    change DifferentiableAt ℝ (fun x => ∏ t, a t (E t x) (e i.1 t,e i.2 t)) u
    have piece (t : Fin 3) : DifferentiableAt ℝ
        (fun x => a t (E t x) (e i.1 t,e i.2 t)) u :=
      (differentiableAt_pi.mp ((da t).comp u (E t).differentiableAt)) (e i.1 t,e i.2 t)
    simp only [Fin.prod_univ_three]
    exact ((piece 0).mul (piece 1)).mul (piece 2)
  have stay : ∀ᶠ x in 𝓝 u, ∀ t, g t (L x t) ≠ 0 := by
    rw [Filter.eventually_all]
    intro t
    have h₁ : ContinuousAt (g t) ((E t) u) := (hg t).continuousAt
    have h₂ : ContinuousAt (g t ∘ E t) u := h₁.comp (E t).continuous.continuousAt
    exact h₂.eventually_ne (hn t)
  intro x y h
  apply L.injective
  funext t
  have he : S t ∘ F =ᶠ[𝓝 u] a t ∘ E t := by
    filter_upwards [stay] with v hv
    exact congrFun (rR (fun i => g i (L v i)) hv) t
  have key := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u (S t).differentiableAt dF, fderiv_comp u (da t) (E t).differentiableAt,
    (S t).fderiv, (E t).fderiv] at key
  apply hi t
  change ((fderiv ℝ (a t) (E t u)).comp (E t)) x =
    ((fderiv ℝ (a t) (E t u)).comp (E t)) y
  rw [← key]
  exact congrArg (S t) h

private theorem charts3 (e : Fin (N+1) ≃ (Fin 3 → Fin (n+1))) {Z : Set (HSpace n)}
    {d : ℕ} (hZ : SmoothProj n d Z) (ha : ProjAlg N (image3 e Z))
    (hc : IsConnected (image3 e Z)) : SmoothProj N (3*d) (image3 e Z) := by
  obtain ⟨R, rR⟩ := retr3 e
  have rembed (x : Fin 3 → HSpace n) (hx : ∀ t, x t ∈ Z) : R (embed3 e x) = x := by
    obtain ⟨eqs, _, hz⟩ := hZ.1
    choose z hne he _hzero using fun t => (hz _).mp (hx t)
    have h := rR z hne
    rw [tensor_proj, show (fun t => projPt (z t)) = x from funext he] at h
    exact h
  have retract (w : HSpace N) (hw : w ∈ image3 e Z) :
      (∀ t, R w t ∈ Z) ∧ embed3 e (R w) = w := by
    obtain ⟨x, hx, h⟩ := hw
    have he : w = embed3 e x := funext fun ⟨a,b⟩ => h a b
    rw [he, rembed x hx]
    exact ⟨hx, rfl⟩
  refine ⟨ha, hc, ?_⟩
  intro y hy
  choose U V g h hol opV hyV images cont inverse inj using
    fun t => hZ.2.2 _ ((retract y hy).1 t)
  let L : HChartSpace (3*d) ≃L[ℂ] (Fin 3 → HChartSpace d) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_pi, Module.finrank_pi_fintype]
      simp [HChartSpace])
  let A := L ⁻¹' (Set.univ.pi U)
  let B := R ⁻¹' (Set.univ.pi V)
  let lift := fun u : HChartSpace (3*d) => tensor3 e (fun t => g t (L u t))
  let inv := fun w : HSpace N => L.symm (fun t => h t (R w t))
  have hu' (u) (hu : u ∈ A) (t) : L u t ∈ U t := hu t (Set.mem_univ t)
  have dh (u) (hu : u ∈ A) (t) : DifferentiableAt ℂ (g t) (L u t) :=
    (hol t).2.1.differentiableAt ((hol t).1.mem_nhds (hu' u hu t))
  have nz (u) (hu : u ∈ A) (t) : g t (L u t) ≠ 0 :=
    ((hol t).2.2 _ (hu' u hu t)).1
  have inZV (u) (hu : u ∈ A) (t) : projPt (g t (L u t)) ∈ Z ∩ V t := by
    rw [← images t]
    exact ⟨_, hu' u hu t, rfl⟩
  have mem (u) (hu : u ∈ A) : projPt (lift u) ∈ image3 e Z := by
    unfold lift
    rw [tensor_proj]
    exact ⟨_, fun t => (inZV u hu t).1, fun _ _ => rfl⟩
  have coord (w) (hw : w ∈ image3 e Z ∩ B) (t) : R w t ∈ Z ∩ V t :=
    ⟨(retract w hw.1).1 t, hw.2 t (Set.mem_univ t)⟩
  refine ⟨A, B, lift, inv, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_set_pi Set.finite_univ (fun t _ => (hol t).1)).preimage L.continuous
  · intro u hu
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro a
    have df (t : Fin 3) :
        DifferentiableAt ℂ (fun v => g t (L v t) (e a t)) u :=
      DifferentiableAt.comp (f := fun v => L v t) (g := fun x => g t x (e a t)) u
        (differentiableAt_pi.mp (dh u hu t) (e a t))
        (differentiableAt_pi.mp L.differentiableAt t)
    simp only [lift, tensor3, Fin.prod_univ_three]
    exact ((df 0).mul (df 1)).mul (df 2)
  · exact fun u hu => ⟨tensor_ne e _ (nz u hu), mem u hu⟩
  · exact (isOpen_set_pi Set.finite_univ (fun t _ => opV t)).preimage R.continuous
  · exact fun t _ => hyV t
  · apply Set.ext
    intro w
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨mem u hu, ?_⟩
      intro t _
      change R (projPt (lift u)) t ∈ V t
      unfold lift
      rw [rR _ (nz u hu)]
      exact (inZV u hu t).2
    · intro hw
      choose v hv he using fun t => (images t).symm ▸ coord w hw t
      refine ⟨L.symm v, ?_, ?_⟩
      · change L (L.symm v) ∈ Set.univ.pi U
        rw [L.apply_symm_apply]
        exact fun t _ => hv t
      · change projPt (lift (L.symm v)) = w
        unfold lift
        rw [L.apply_symm_apply, tensor_proj,
          show (fun t => projPt (g t (v t))) = R w from funext he]
        exact (retract w hw.1).2
  · apply L.symm.continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro t
    exact (cont t).comp ((continuous_apply t).comp R.continuous).continuousOn
      (fun w hw => coord w hw t)
  · intro u hu
    unfold inv lift
    rw [rR _ (nz u hu), show (fun t => h t (projPt (g t (L u t)))) = L u from
      funext (fun t => inverse t _ (hu' u hu t))]
    exact L.symm_apply_apply u
  · exact fun u hu => imm3 e R rR L g u (dh u hu) (nz u hu)
      (fun t => inj t _ (hu' u hu t))
end

private theorem smooth_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : ℕ) (w : Dual ℚ (Chain q E)) {u : Chain (q+p) E} (hu : IsSmoothChain u) :
    IsSmoothChain (cut p q w u) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := source p q w u t ht
  exact aw_smooth s (fun t : Fin (p+1) => (⟨t.val, by omega⟩ : Fin (q+p+1))) (hu s hs)

private def cube (n : ℕ) (Z : Set (HSpace n)) : Set (HSpace ((n+1)^3-1)) :=
  let N := (n+1)^3-1
  let e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow 3 (n+1) (by omega))])
  {y | ∃ x : Fin 3 → HSpace n, (∀ t, x t ∈ Z) ∧
    ∀ a b, y (a,b) = ∏ t, x t (e a t,e b t)}

def H1 : Prop := ∀ n d (Z : Set (HSpace n)), SmoothProj n d Z →
  SmoothProj ((n+1)^3-1) (3*d) (cube n Z)

def H2 : Prop := ∀ m D (Y : Set (HSpace m)), 0 < D → SmoothProj m D Y →
  ∃ u : Chain (2*D) (HSpace m), ChainIn Y u ∧ IsSmoothChain u ∧ IsCycle u ∧
    ¬∃ z, ChainIn Y z ∧ boundary (2*D) z = u

theorem tally : H1 := by
  intro n d Z hZ
  let N := (n+1)^3-1
  let e : Fin (N+1) ≃ (Fin 3 → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow 3 (n+1) (by omega))])
  exact charts3 e hZ (alg3 e hZ.1) (connected3 e hZ.2.1)

private lemma fundamental {m D : ℕ} {Y : Set (HSpace m)} (top : H2)
    (h : SmoothProj m D Y) :
    ∃ u : Chain (2*D) (HSpace m), ChainIn Y u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ¬∃ z, ChainIn Y z ∧ boundary (2*D) z = u := by
  by_cases hp : 0 < D
  · exact top m D Y hp h
  have hz : D = 0 := by omega
  subst D
  obtain ⟨x,hx⟩ := h.2.1.nonempty
  let s : Simplex 0 (HSpace m) := ContinuousMap.const _ x
  refine ⟨Finsupp.single s 1, ?_, ?_, trivial, ?_⟩
  · intro t ht
    by_cases e : t = s
    · subst t; exact fun _ => hx
    exact (ht (Finsupp.single_eq_of_ne e)).elim
  · intro t ht
    by_cases e : t = s
    · subst t
      exact ⟨fun _ => x, fun _ => contDiff_const, fun _ => rfl⟩
    exact (ht (Finsupp.single_eq_of_ne e)).elim
  · rintro ⟨z,_,he⟩
    change boundary 0 z = Finsupp.single s 1 at he
    have bad := Route04.Specialization.mass_zero z
    dsimp only at bad
    rw [he, Finsupp.linearCombination_single, one_smul] at bad
    exact one_ne_zero bad

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1.H1 := by
  intro geom top n d Z hZ _ k hk
  let i := d+k
  let j := d+(d-k)
  let N := (n+1)^3-1
  let X := cube n Z
  have hX : SmoothProj N (i+j) X := by
    rw [show i+j = 3*d by dsimp [i,j]; omega]
    exact geom n d Z hZ
  refine ⟨hX, ?_⟩
  have ht := fundamental top hX
  rw [Nat.mul_add] at ht
  obtain ⟨u, hu, hs, hz, hn⟩ := ht
  refine ⟨u, hu, hz, hn, ?_⟩
  intro _ _ _ w hw
  have ann (z : Chain (2*i+1) (HSpace N)) (h : ChainIn X z) :
      w (boundary (2*i) z) = 0 :=
    hw (show boundary (2*i) z ∈ Submodule.span ℚ
      {x : Chain (2*i) (HSpace N) | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
      from Submodule.subset_span ⟨z,h,rfl⟩)
  exact ⟨cut (2*j) (2*i) w u, in_cut _ _ w hu, smooth_cut _ _ w hs,
    cut_cycle (2*j) (2*i) w ann hu hz, fun v _ => transpose (2*j) (2*i) w v u⟩


end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H1_R1
end
