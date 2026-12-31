import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2
import Mathlib

/-!
# Localizing the first Chern cap using a frame on a dense open set

Credit: @William7743. Original statement by @Hennyrick. Uses R2 by
@matthewalbert-tech and R2.H1.R2 by @William7743. The Alexander-Whitney
lemmas are from my earlier R1.H3.R1.H1.R1 (#326411). The mapped boundary
calculation generalizes that of R2.H1.R2.

This is a conditional reduction. H1 follows classically from Serre,
Geometrie algebrique et geometrie analytique (1956), Proposition 18
in rank one, by taking a frame on a nonempty Zariski open set.
H2 is ordinary dimension drop in the formulation with linear equations.
H3 is a topological subdivision statement for compact projective pairs.
One takes the inverse images of two open sets. The first is a
neighborhood allowing cycles to be moved to T and the second is the
complement of T. Subdivision and its correction preserve
the old simplex images. No part of GAGA is inferred from this topology.

A vertex label function need not be continuous. It cannot just be
reapplied to new vertices after subdivision. Instead augment the target
by tags with the topology induced by projection. Tag every parameter
point by the first active old vertex. This operation preserves faces.
On the complement of T, lift a local frame along each edge and use its
logarithmic change to correct the transition log. On a triangle, one
log of the first frame on the entire triangle proves the formula even
for repeated tags. Project from complex to rational coefficients.
The corrected cap is supported over the pieces meeting T and differs
from the requested cap by boundaries. The proof works also for k = 0.
-/

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1

/-- The analytic input, a weak consequence of algebraization. Only a
continuous frame off some proper algebraic set is asked for. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (g : Fin r → Fin r → HSpace n → ℂ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ i j, ContinuousOn (g i j) (X ∩ U i ∩ U j)) →
    (∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0) →
    (∀ i j (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y) →
    (∀ i j a, ∀ x ∈ X ∩ U i ∩ U j ∩ U a, g i j x * g j a x = g i a x) →
    ∃ T, T ⊆ X ∧ (X \ T).Nonempty ∧ ProjAlg n T ∧
      ∃ h : Fin r → HSpace n → ℂ,
      (∀ i, ContinuousOn (h i) ((X \ T) ∩ U i)) ∧
      (∀ i, ∀ x ∈ (X \ T) ∩ U i, h i x ≠ 0) ∧
      (∀ i j, ∀ x ∈ (X \ T) ∩ U i ∩ U j, h i x = g i j x * h j x)

/-- Dimension drop on a connected smooth projective variety. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ T, T ⊆ X → (X \ T).Nonempty → ProjAlg n T → SmallSupport n k T

/-- Subdivide so that every cycle carried by projected pieces meeting T
can be moved to T. Both the new cycle and the connecting chain must stay
simplex by simplex in old images. No line bundle data or cochains. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T, T ⊆ X → ProjAlg n T →
    ∀ (M : Type) (_ : TopologicalSpace M) (P : C(M,HSpace n))
      (j : ℕ) (a : Chain j M), ChainIn (P ⁻¹' X) a → IsCycle a →
    ∃ (u : Chain j M) (b : Chain (j+1) M), IsCycle u ∧ boundary j b = a-u ∧
      (∀ s, u s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r) ∧
      (∀ s, b s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r) ∧
      ∀ (m : ℕ) (w : Chain m (HSpace n)),
      ChainIn {x | ∃ s, u s ≠ 0 ∧ (∃ v, P (s v) ∈ T) ∧ ∃ y, P (s y) = x} w →
      IsCycle w → ∃ z, ChainIn T z ∧ IsCycle z ∧
        ∃ e, ChainIn X e ∧ boundary m e = w-z

section

variable {j k : ℕ}

lemma active_vertex (x : BarySimplex j) :
    ∃ i : Fin (j+1), x.val i ≠ 0 ∧ ∀ r, x.val r ≠ 0 → i ≤ r := by
  let R := Finset.univ.filter (fun i => x.val i ≠ 0)
  have hR : R.Nonempty := by
    by_contra e
    have h (i) : x.val i = 0 := by
      by_contra ne
      exact e ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
    have g : ∑ i, x.val i = 1 := x.property.2
    simp [h] at g
  refine ⟨R.min' hR, (Finset.mem_filter.mp (R.min'_mem hR)).2, ?_⟩
  exact fun i hi => Finset.min'_le R i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

lemma transfer_active {u : Fin (j+1) → Fin (k+1)} (hu : StrictMono u)
    {x : BarySimplex j} {i : Fin (j+1)} (hi : x.val i ≠ 0)
    (lo : ∀ r, x.val r ≠ 0 → i ≤ r) {a : Fin (k+1)}
    (ha : (_root_.stdSimplex.map u x).val a ≠ 0)
    (low : ∀ b, (_root_.stdSimplex.map u x).val b ≠ 0 → a ≤ b) : a = u i := by
  have at_im (p) : (_root_.stdSimplex.map u x).val (u p) = x.val p := by
    change FunOnFinite.linearMap ℝ ℝ u x.val (u p) = _
    rw [FunOnFinite.linearMap_apply_apply]
    simp [Finset.sum_filter,hu.injective.eq_iff]
  refine le_antisymm (low _ (by rwa [at_im])) ?_
  by_contra! h
  apply ha
  change FunOnFinite.linearMap ℝ ℝ u x.val a = _
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun b hb => ?_
  by_contra ne
  exact (not_le.mpr h) ((hu.monotone (lo b ne)).trans_eq (Finset.mem_filter.mp hb).2)

/-- Label the whole simplex by the first vertex with nonzero barycentric
coordinate. Projection is continuous. The tag itself need not be. -/
lemma tags {E I : Type} [TopologicalSpace E] (l : E → I) :
    ∃ (M : Type) (_ : TopologicalSpace M) (p : C(M,E)) (lab : M → I)
      (lift : ∀ j, Simplex j E → Simplex j M),
    (∀ j s, p.comp (lift j s) = s) ∧
    (∀ j (s : Simplex j E) i,
      lab (lift j s (_root_.stdSimplex.vertex i)) = l (s (_root_.stdSimplex.vertex i))) ∧
    (∀ j (s : Simplex j E) x, ∃ i,
      lab (lift j s x) = l (s (_root_.stdSimplex.vertex i))) ∧
    (∀ j (s : Simplex (j+1) E) i,
      simplexFace (lift (j+1) s) i = lift j (simplexFace s i)) := by
  classical
  choose a nz lo using fun (j : ℕ) (x : BarySimplex j) => active_vertex x
  let _ : TopologicalSpace (E × I) := TopologicalSpace.induced Prod.fst inferInstance
  let p : C(E × I,E) := ⟨Prod.fst,continuous_induced_dom⟩
  let lift : ∀ j, Simplex j E → Simplex j (E × I) := fun j s =>
    ⟨fun x => (s x,l (s (_root_.stdSimplex.vertex (a j x)))),
      continuous_induced_rng.mpr s.continuous⟩
  refine ⟨E × I,inferInstance,p,Prod.snd,lift,fun _ _ => rfl,?_,?_,?_⟩
  · intro j s i
    have e : a j (_root_.stdSimplex.vertex i) = i := by
      by_contra hn
      have nn := nz j (_root_.stdSimplex.vertex i)
      simp only [_root_.stdSimplex.vertex,Pi.single_eq_of_ne hn,ne_eq,not_true_eq_false] at nn
    change l (s (_root_.stdSimplex.vertex (a _ (_root_.stdSimplex.vertex i)))) = _
    rw [e]
  · intro j s x
    exact ⟨a j x,rfl⟩
  · intro j s i
    apply ContinuousMap.ext
    intro x
    refine Prod.ext rfl ?_
    change l (s (_root_.stdSimplex.vertex (a _ (_root_.stdSimplex.map i.succAbove x)))) =
      l (s (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex (a j x))))
    rw [transfer_active (Fin.strictMono_succAbove i) (nz j x) (lo j x)
      (nz _ _) (lo _ _),_root_.stdSimplex.map_vertex]

lemma mapped_boundary {E M : Type} [TopologicalSpace E] [TopologicalSpace M]
    (f : ∀ i, Simplex i E → Simplex i M)
    (ff : ∀ i (s : Simplex (i+1) E) a, simplexFace (f (i+1) s) a = f i (simplexFace s a))
    (b : Chain (j+1) E) :
    boundary j (Finsupp.mapDomain (f (j+1)) b) = Finsupp.mapDomain (f j) (boundary j b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single,ff]

lemma mapped_cycle {E M : Type} [TopologicalSpace E] [TopologicalSpace M]
    (f : ∀ i, Simplex i E → Simplex i M)
    (ff : ∀ i (s : Simplex (i+1) E) a, simplexFace (f (i+1) s) a = f i (simplexFace s a))
    {c : Chain j E} (z : IsCycle c) : IsCycle (Finsupp.mapDomain (f j) c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at z
    change boundary j _ = 0
    rw [mapped_boundary f ff, z, Finsupp.mapDomain_zero]

end

section

variable {j : ℕ}

/-- A logarithm on one parameter simplex. The argument need not be
smooth and there is no global choice of a logarithm on a chart. -/
lemma lift_exp (g : BarySimplex j → ℂ) (hg : Continuous g) (ng : ∀ x, g x ≠ 0) :
    ∃ f : BarySimplex j → ℂ, Continuous f ∧ ∀ x, Complex.exp (f x) = g x := by
  let cv := convex_stdSimplex ℝ (Fin (j+1))
  let _ : ContractibleSpace (BarySimplex j) :=
    cv.contractibleSpace ⟨_,(_root_.stdSimplex.vertex 0).property⟩
  let _ : LocallyPathConnectedSpace (BarySimplex j) := cv.locallyPathConnectedSpace _
  let a : BarySimplex j := _root_.stdSimplex.vertex 0
  obtain ⟨F,⟨_,e⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g,hg⟩ : C(BarySimplex j,ℂ)) (a₀ := a) (Complex.exp_log (ng a)) (fun x => ng x)
  exact ⟨F,F.continuous,fun x => congrFun e x⟩

lemma same_increment {f g : BarySimplex j → ℂ} (hf : Continuous f) (hg : Continuous g)
    (eq : ∀ x, Complex.exp (f x) = Complex.exp (g x)) (a b : BarySimplex j) :
    f b - f a = g b - g a := by
  let _ : ContractibleSpace (BarySimplex j) :=
    (convex_stdSimplex ℝ (Fin (j+1))).contractibleSpace
      ⟨_,(_root_.stdSimplex.vertex 0).property⟩
  have h : (fun x => f x - f a) = (fun x => g x - g a) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (hf.sub continuous_const)
      (hg.sub continuous_const) _ a (by simp)
    funext x
    apply Subtype.ext
    change Complex.exp (f x - f a) = Complex.exp (g x - g a)
    rw [Complex.exp_sub,Complex.exp_sub,eq,eq]
  exact congrFun h b

/-- Any continuous branch along an edge gives the same difference. -/
lemma change_along {E I : Type} [TopologicalSpace E] (h : I → E → ℂ) :
    ∃ a : Simplex 1 E → I → ℂ, ∀ s i (f : BarySimplex 1 → ℂ), Continuous f →
      (∀ x, Complex.exp (f x) = h i (s x)) →
      a s i = f (_root_.stdSimplex.vertex 1) - f (_root_.stdSimplex.vertex 0) := by
  classical
  suffices go : ∀ s : Simplex 1 E, ∀ i, ∃ c : ℂ, ∀ f : BarySimplex 1 → ℂ, Continuous f →
      (∀ x, Complex.exp (f x) = h i (s x)) →
      c = f (_root_.stdSimplex.vertex 1) - f (_root_.stdSimplex.vertex 0) by
    choose a e using go
    exact ⟨a,e⟩
  intro s i
  by_cases ex : ∃ g : BarySimplex 1 → ℂ, Continuous g ∧ ∀ x, Complex.exp (g x) = h i (s x)
  · obtain ⟨g,hg,eg⟩ := ex
    refine ⟨g (_root_.stdSimplex.vertex 1) - g (_root_.stdSimplex.vertex 0),?_⟩
    intro f hf ef
    exact same_increment hg hf (fun x => (eg x).trans (ef x).symm) _ _
  · exact ⟨0,fun f hf ef => (ex ⟨f,hf,ef⟩).elim⟩

end

section

variable {M I : Type} [TopologicalSpace M]

lemma vertex_on_face {j : ℕ} (s : Simplex (j+1) M) (i : Fin (j+2)) (b : Fin (j+1)) :
    simplexFace s i (_root_.stdSimplex.vertex b) = s (_root_.stdSimplex.vertex (i.succAbove b)) := by
  change s (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex b)) = _
  rw [_root_.stdSimplex.map_vertex]

/-- The only logarithms of the frame are on entire parameter simplices.
Subtract the change of the first chart's log along an edge, evaluating
the transition log at the final vertex. -/
lemma edge_primitive (V : I → Set M) (l : M → I) (h : I → M → ℂ)
    (f : I → I → M → ℂ) (d : I → I → I → ℤ)
    (ch : ∀ i, ContinuousOn (h i) (V i)) (nz : ∀ i, ∀ x ∈ V i, h i x ≠ 0)
    (cf : ∀ i j, ContinuousOn (f i j) (V i ∩ V j))
    (eh : ∀ i j, ∀ x ∈ V i ∩ V j, h i x =
      Complex.exp (f i j x * (2*Real.pi*Complex.I)) * h j x)
    (dd : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k,
      f j k x - f i k x + f i j x = (d i j k : ℂ)) :
    ∃ B : Simplex 1 M → ℂ, ∀ s : Simplex 2 M,
      (∀ x a, s x ∈ V (l (s (_root_.stdSimplex.vertex a)))) →
      B (simplexFace s 0) - B (simplexFace s 1) + B (simplexFace s 2) =
        (d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
          (l (s (_root_.stdSimplex.vertex 2))) : ℂ) := by
  obtain ⟨a,ea⟩ := change_along h
  let τ : ℂ := 2*Real.pi*Complex.I
  have nτ : τ ≠ 0 := by
    unfold τ
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let B := fun r : Simplex 1 M =>
    f (l (r (_root_.stdSimplex.vertex 0))) (l (r (_root_.stdSimplex.vertex 1)))
      (r (_root_.stdSimplex.vertex 1)) - a r (l (r (_root_.stdSimplex.vertex 0))) / τ
  refine ⟨B,?_⟩
  intro s mem
  let v := fun b : Fin 3 => _root_.stdSimplex.vertex (S := ℝ) b
  let i := l (s (v 0))
  let j := l (s (v 1))
  let k := l (s (v 2))
  obtain ⟨P,cP,hP⟩ := lift_exp (h i ∘ s)
    ((ch i).comp_continuous s.continuous (fun x => mem x 0)) (fun x => nz i _ (mem x 0))
  let Q := fun x => P x - f i j (s x) * τ
  have cQ : Continuous Q :=
    cP.sub (((cf i j).comp_continuous s.continuous
      (fun x => ⟨mem x 0,mem x 1⟩)).mul continuous_const)
  have hQ (x) : Complex.exp (Q x) = h j (s x) := by
    unfold Q
    rw [Complex.exp_sub,hP,Function.comp_apply,
      eh i j _ ⟨mem x 0,mem x 1⟩,mul_comm]
    exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)
  have edge (m : Fin 3) (u : I) (A : BarySimplex 2 → ℂ)
      (cA : Continuous A) (eq : ∀ x, Complex.exp (A x) = h u (s x)) :
      a (simplexFace s m) u = A (v (m.succAbove 1)) - A (v (m.succAbove 0)) := by
    have e := ea (simplexFace s m) u (A ∘ _root_.stdSimplex.map m.succAbove)
      (cA.comp (_root_.stdSimplex.continuous_map _)) (fun x => eq _)
    simpa only [Function.comp_apply,_root_.stdSimplex.map_vertex] using e
  dsimp only [B]
  simp only [vertex_on_face]
  change (f j k (s (v 2)) - a (simplexFace s 0) j / τ) -
    (f i k (s (v 2)) - a (simplexFace s 1) i / τ) +
    (f i j (s (v 1)) - a (simplexFace s 2) i / τ) = (d i j k : ℂ)
  rw [edge 0 j Q cQ hQ,edge 1 i P cP hP,edge 2 i P cP hP,
    ← dd i j k _ ⟨⟨mem (v 2) 0,mem (v 2) 1⟩,mem (v 2) 2⟩]
  change (f j k (s (v 2)) - (Q (v 2)-Q (v 1)) / τ) -
    (f i k (s (v 2)) - (P (v 2)-P (v 0)) / τ) +
    (f i j (s (v 1)) - (P (v 1)-P (v 0)) / τ) = _
  dsimp only [Q]
  field_simp
  ring

end

section

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem face_pair (σ : Simplex (j+2) E) (i : Fin (j+3)) (k : Fin (j+2)) :
    simplexFace (simplexFace σ (i.succAbove k)) (k.predAbove i) =
    simplexFace (simplexFace σ i) k := by
  apply ContinuousMap.ext
  intro x
  change σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x)) =
    σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succAbove_succAbove_succAbove_predAbove i k)

theorem sign_pair (i : Fin (j+3)) (k : Fin (j+2)) :
    (-1:ℚ) ^ (i.succAbove k).val * (-1:ℚ) ^ (k.predAbove i).val =
      - ((-1:ℚ) ^ i.val * (-1:ℚ) ^ k.val) := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have he : k.castSucc.val + (i.pred (by intro e; rw [e] at h; exact (Fin.not_lt_zero _) h)).val + 1 = i.val + k.val := by
      simp only [Fin.val_castSucc,Fin.val_pred]; omega
    rw [← he,pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have he : k.succ.val + (i.castPred (by intro e; rw [e] at h; exact (not_lt.mpr h) (Fin.castSucc_lt_last k))).val = i.val + k.val + 1 := by
      simp only [Fin.val_succ,Fin.coe_castPred]; omega
    rw [he,pow_succ]; ring

theorem boundary_boundary (c : Chain (j+2) E) :
    boundary j (boundary (j+1) c) = 0 := by
  suffices h : (boundary (E:=E) j).comp (boundary (j+1)) = 0 from
    DFunLike.congr_fun h c
  apply map_ext
  intro σ
  simp only [LinearMap.comp_apply, boundary_atom, map_sum, map_smul, Finset.smul_sum,
    smul_smul, LinearMap.zero_apply]
  let f := fun p : Fin (j+3) × Fin (j+2) =>
    ((-1:ℚ)^p.1.val * (-1:ℚ)^p.2.val) • (Finsupp.single (simplexFace (simplexFace σ p.1) p.2) (1 : ℚ))
  suffices h : ∑ p, f p = 0 by rw [Fintype.sum_prod_type] at h; exact h
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
  · rintro ⟨i,k⟩ _
    simp only [f,face_pair,sign_pair,neg_smul, add_neg_cancel]
  · rintro ⟨i,k⟩ _ _ he
    exact Fin.succAbove_ne i k (congrArg Prod.fst he)
  · rintro ⟨i,k⟩ _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  · intro p _; exact Finset.mem_univ _


lemma split_faces {M : Type} [AddCommMonoid M] (d : t + p = j)
    (f : Fin (j+2) → M) :
    ∑ i, f i =
      (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (t+1), f ⟨p+i.val+1, by omega⟩) := by
  let e : Fin (p+1) ⊕ Fin (t+1) → Fin (j+2) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p+i.val+1, by omega⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (i|i) (a|a) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
        (try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]) <;> omega
    · intro i
      by_cases h : i.val ≤ p
      · exact ⟨.inl ⟨i.val, by omega⟩, rfl⟩
      · refine ⟨.inr ⟨i.val-p-1, by omega⟩, Fin.ext ?_⟩
        simp only [e,Sum.elim_inr]
        omega
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) f, Fintype.sum_sum_type]
  rfl

section Cap

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

/-- The two blocks of faces and the common face at the cut. -/
lemma cut_faces
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr (p+1) t (by omega) s) i.castSucc ∧
      bk p t d (simplexFace s ⟨i.val, by omega⟩) = bk (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr p (t+1) (by omega) s ∧
      bk p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr (p+1) t (by omega) s) (Fin.last (p+1)) = fr p (t+1) (by omega) s ∧
    simplexFace (bk p (t+1) (by omega) s) 0 = bk (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [hf,hb,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 2
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

/-- Alexander–Whitney on the exact singular chains of the statement. -/
lemma cap_boundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ) (c : Chain (j+1) E) :
    C₀ p t d α (boundary j c) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) c +
        (-1:ℚ)^p • boundary t (C₀ p (t+1) (by omega) α c) := by
  suffices he : (C₀ p t d α).comp (boundary j) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) +
        (-1:ℚ)^p • (boundary t).comp (C₀ p (t+1) (by omega) α) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces hf hb d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,hc,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ, mul_neg_one, neg_smul, smul_eq_mul,← smul_smul]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [(hl i).1,(hl i).2]
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2, pow_add, mul_smul,smul_neg,smul_neg]
    congr 2
    exact smul_comm _ _ _

lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]

lemma cap_in
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c) :
    ChainIn A (C₀ p t d α c) := by
  apply linear_in
  intro s h r hr
  rw [hc,Finsupp.smul_apply] at hr
  apply single_in (bk p t d s) _ r (right_ne_zero_of_smul hr)
  rw [hb]
  exact fun x => hs s h _


lemma cap_coboundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (β : Chain 1 E →ₗ[ℚ] ℚ) {c : Chain (t+2) E} (z : IsCycle c) :
    boundary t (C₀ 1 (t+1) rfl β c) =
      C₀ 2 t rfl (β.comp (boundary 1)) c := by
  have e := cap_boundary hf hb hc (show t+1=t+1 from rfl) β c
  change boundary (t+1) c = 0 at z
  rw [z,map_zero,pow_one,neg_one_smul,← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e.symm).symm

end Cap

end

section

variable {M I : Type} [TopologicalSpace M]

omit [TopologicalSpace M] in
lemma on_four (V : I → Set M) (f : I → I → M → ℂ) (d : I → I → I → ℤ)
    (df : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k,
      f j k x - f i k x + f i j x = (d i j k : ℂ))
    (i j k m : I) (x : M) (a : x ∈ V i) (b : x ∈ V j) (c : x ∈ V k) (e : x ∈ V m) :
    (d j k m : ℚ) - d i k m + d i j m - d i j k = 0 := by
  have v : (d j k m : ℂ) - d i k m + d i j m - d i j k = 0 := by
    rw [← df j k m x ⟨⟨b,c⟩,e⟩,← df i k m x ⟨⟨a,c⟩,e⟩,
      ← df i j m x ⟨⟨a,b⟩,e⟩,← df i j k x ⟨⟨a,b⟩,c⟩]
    ring
  exact_mod_cast (show d j k m - d i k m + d i j m - d i j k = 0 by exact_mod_cast v)

lemma three_faces (s : Simplex 2 M) (β : Chain 1 M →ₗ[ℚ] ℚ) :
    β (boundary 1 (Finsupp.single s 1)) =
      β (Finsupp.single (simplexFace s 0) 1) - β (Finsupp.single (simplexFace s 1) 1) +
      β (Finsupp.single (simplexFace s 2) 1) := by
  rw [boundary_atom,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  simp [sub_eq_add_neg,add_assoc]

lemma four_faces (s : Simplex 3 M) (α : Chain 2 M →ₗ[ℚ] ℚ) :
    α (boundary 2 (Finsupp.single s 1)) =
      α (Finsupp.single (simplexFace s 0) 1) - α (Finsupp.single (simplexFace s 1) 1) +
      α (Finsupp.single (simplexFace s 2) 1) - α (Finsupp.single (simplexFace s 3) 1) := by
  rw [boundary_atom,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  simp [sub_eq_add_neg,add_assoc]
  rw [show (-1:ℚ)^3 = -1 by norm_num,Finsupp.single_neg,map_neg]

lemma make_cochains (V W : I → Set M) (l : M → I) (f : I → I → M → ℂ)
    (d : I → I → I → ℤ)
    (df : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k,
      f j k x - f i k x + f i j x = (d i j k : ℂ))
    (B : Simplex 1 M → ℂ) (eB : ∀ s : Simplex 2 M,
      (∀ x a, s x ∈ W (l (s (_root_.stdSimplex.vertex a)))) →
      B (simplexFace s 0) - B (simplexFace s 1) + B (simplexFace s 2) =
        (d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
          (l (s (_root_.stdSimplex.vertex 2))) : ℂ)) :
    ∃ (α : Chain 2 M →ₗ[ℚ] ℚ) (β : Chain 1 M →ₗ[ℚ] ℚ),
    (∀ s, α (Finsupp.single s 1) = (d (l (s (_root_.stdSimplex.vertex 0)))
      (l (s (_root_.stdSimplex.vertex 1))) (l (s (_root_.stdSimplex.vertex 2))) : ℚ)) ∧
    (∀ s : Simplex 3 M, (∀ x a, s x ∈ V (l (s (_root_.stdSimplex.vertex a)))) →
       α (boundary 2 (Finsupp.single s 1)) = 0) ∧
    ∀ s : Simplex 2 M, (∀ x a, s x ∈ W (l (s (_root_.stdSimplex.vertex a)))) →
      α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1)) := by
  obtain ⟨p,hp⟩ := OMA.R_wp_hodge_conjecture_R2_H1_R2.rational_retraction
  have pi (z : ℤ) : p (z : ℂ) = (z : ℚ) := by
    simpa [hp] using OMA.R_wp_hodge_conjecture_R2_H1_R2.retract_mul p (z : ℚ) 1
  let α : Chain 2 M →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ fun s =>
    (d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
      (l (s (_root_.stdSimplex.vertex 2))) : ℚ)
  let β : Chain 1 M →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (p ∘ B)
  have ha (s : Simplex 2 M) : α (Finsupp.single s 1) =
      (d (l (s (_root_.stdSimplex.vertex 0))) (l (s (_root_.stdSimplex.vertex 1)))
        (l (s (_root_.stdSimplex.vertex 2))) : ℚ) := by
    simp only [α,Finsupp.linearCombination_single,one_smul]
  refine ⟨α,β,ha,?_,?_⟩
  · intro s hm
    rw [four_faces,ha,ha,ha,ha]
    simp only [vertex_on_face]
    let x := _root_.stdSimplex.vertex (0 : Fin 4) (S := ℝ)
    exact on_four V f d df _ _ _ _ (s x) (hm x 0) (hm x 1) (hm x 2) (hm x 3)
  · intro s hm
    have e := congrArg p (eB s hm)
    rw [map_add,map_sub,pi] at e
    rw [ha,three_faces]
    simpa only [β,Finsupp.linearCombination_single,one_smul,Function.comp_apply] using e.symm

end

section

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}


lemma cap_closed_carried
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {a : Chain j E} {b : Chain (t+3) E} (α : Chain 2 E →ₗ[ℚ] ℚ)
    (car : ∀ s, b s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r)
    (closed : ∀ s : Simplex 3 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      α (boundary 2 (Finsupp.single s 1)) = 0) :
    boundary t (C₀ 2 (t+1) rfl α b) = C₀ 2 t rfl α (boundary (t+2) b) := by
  have zero : C₀ 3 t rfl (α.comp (boundary 2)) b = 0 := by
    rw [← atom_decomp b,map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    rw [map_smul,hc,LinearMap.comp_apply,closed _ ?_,zero_smul,smul_zero]
    obtain ⟨r,hr,sub⟩ := car s (Finsupp.mem_support_iff.mp hs)
    refine ⟨r,hr,Subset.trans ?_ sub⟩
    rw [hf]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  have e := cap_boundary hf hb hc (show t+2=t+2 from rfl) α b
  rw [zero,zero_add] at e
  simpa using e.symm

lemma cap_cycle_carried
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {a : Chain j E} {u : Chain (t+2) E} (α : Chain 2 E →ₗ[ℚ] ℚ)
    (car : ∀ s, u s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r)
    (closed : ∀ s : Simplex 3 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      α (boundary 2 (Finsupp.single s 1)) = 0)
    (z : IsCycle u) :
    IsCycle (C₀ 2 t rfl α u) := by
  cases t with
  | zero => trivial
  | succ t =>
    change boundary (t+2) u = 0 at z
    change boundary t _ = 0
    rw [cap_closed_carried hf hb hc α car closed,z,map_zero]

lemma cap_adjust
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {u : Chain (t+2) E} (z : IsCycle u)
    (α : Chain 2 E →ₗ[ℚ] ℚ) (β : Chain 1 E →ₗ[ℚ] ℚ) :
    C₀ 2 t rfl (α-β.comp (boundary 1)) u =
      C₀ 2 t rfl α u - boundary t (C₀ 1 (t+1) rfl β u) := by
  rw [cap_coboundary hf hb hc β z]
  change _ = (C₀ 2 t rfl α - C₀ 2 t rfl (β.comp (boundary 1))) u
  apply on_eq
  intro s _
  rw [LinearMap.sub_apply,hc,hc,hc,LinearMap.sub_apply,sub_smul]

lemma cap_residue
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (P : C(E,G)) (T : Set G)
    {a u : Chain (t+2) E} (car : ∀ s, u s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r)
    (γ : Chain 2 E →ₗ[ℚ] ℚ)
    (off : ∀ s : Simplex 2 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      (∀ x, P (s x) ∉ T) → γ (Finsupp.single s 1) = 0) :
    ChainIn (P ⁻¹' {x | ∃ s, u s ≠ 0 ∧ (∃ v, P (s v) ∈ T) ∧ ∃ y, P (s y) = x})
      (C₀ 2 t rfl γ u) := by
  apply linear_in
  intro s hs r hr
  rw [hc,Finsupp.smul_apply] at hr
  have meet : ∃ y, P (s y) ∈ T := by
    by_contra! none
    apply hr
    rw [off _ ?_ ?_,zero_smul]
    · obtain ⟨v,hv,sub⟩ := car s hs
      refine ⟨v,hv,Subset.trans ?_ sub⟩
      rw [hf]
      rintro _ ⟨x,rfl⟩
      exact ⟨_,rfl⟩
    · rw [hf]
      exact fun x => none _
  apply single_in (bk 2 t rfl s) _ r (right_ne_zero_of_smul hr)
  intro y
  refine ⟨s,hs,meet,?_⟩
  rw [hb]
  exact ⟨_,rfl⟩

end

section

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}


lemma push_location (P : C(E,G)) {X : Set G} {w : Chain j E}
    (hw : ChainIn (P ⁻¹' X) w) :
    ChainIn X (Finsupp.mapDomain (fun s : Simplex j E => P.comp s) w) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact hw u (Finsupp.mem_support_iff.mp hu) t

lemma carry_from_old {X : Set E} {a : Chain j E} {u : Chain k E}
    (ha : ChainIn X a) (car : ∀ s, u s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r) :
    ChainIn X u := by
  intro s hs x
  obtain ⟨r,hr,sub⟩ := car s hs
  obtain ⟨y,e⟩ := sub ⟨x,rfl⟩
  exact e ▸ ha r hr y

lemma wide_push (L : Chain j G →ₗ[ℚ] ℚ) (X : Set G)
    (closed : ∀ e, ChainIn X e → L (boundary j e) = 0)
    (P : C(E,G)) {b : Chain (j+1) E} (hb : ChainIn (P ⁻¹' X) b) :
    L (Finsupp.mapDomain (fun s : Simplex j E => P.comp s) (boundary j b)) = 0 := by
  have e := closed _ (push_location P hb)
  rw [mapped_boundary (fun _ s => P.comp s) (fun _ _ _ => rfl) b] at e
  exact e

lemma supported_cap (small : H3)
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {X T : Set (HSpace n)} (hX : SmoothProj n d X) (sub : T ⊆ X) (alg : ProjAlg n T)
    (P : C(E,HSpace n)) {a : Chain (t+2) E} (ha : ChainIn (P ⁻¹' X) a) (za : IsCycle a)
    (α : Chain 2 E →ₗ[ℚ] ℚ) (β : Chain 1 E →ₗ[ℚ] ℚ)
    (closed : ∀ s : Simplex 3 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      α (boundary 2 (Finsupp.single s 1)) = 0)
    (off : ∀ s : Simplex 2 E, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      (∀ x, P (s x) ∉ T) → α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1))) :
    ∃ w : Chain t (HSpace n), ChainIn T w ∧ IsCycle w ∧
      ∀ L : Chain t (HSpace n) →ₗ[ℚ] ℚ, (∀ e, ChainIn X e → L (boundary t e) = 0) →
        L (Finsupp.mapDomain (fun s : Simplex t E => P.comp s) (C₀ 2 t rfl α a)) = L w := by
  obtain ⟨u,b,zu,eb,cu,cb,move⟩ := small n d X hX T sub alg E _ P _ a ha za
  let γ := α - β.comp (boundary 1)
  have cg (s : Simplex 3 E) (hs : ∃ r, a r ≠ 0 ∧ range s ⊆ range r) :
      γ (boundary 2 (Finsupp.single s 1)) = 0 := by
    rw [show γ = α - β.comp (boundary 1) from rfl,LinearMap.sub_apply,
      LinearMap.comp_apply,boundary_boundary,map_zero,sub_zero,closed s hs]
  have vg := cap_cycle_carried hf hb hc γ cu cg zu
  have loc := cap_residue hf hb hc P T cu γ (fun s hs ne =>
    sub_eq_zero.mpr (off s hs ne))
  obtain ⟨w,hw,zw,e,he,be⟩ := move t _ (push_location P loc)
    (mapped_cycle (fun _ s => P.comp s) (fun _ _ _ => rfl) vg)
  refine ⟨w,hw,zw,?_⟩
  intro L hL
  have one := wide_push L X hL P (cap_in hb hc (show t+1+2=t+3 from rfl) α
    (carry_from_old ha cb))
  have two := wide_push L X hL P (cap_in hb hc (show t+1+1=t+2 from rfl) β
    (carry_from_old ha cu))
  have three := hL e he
  rw [cap_closed_carried hf hb hc α cb closed,eb,map_sub,Finsupp.mapDomain_sub,map_sub] at one
  rw [be,map_sub,cap_adjust hf hb hc zu α β,Finsupp.mapDomain_sub,map_sub,two,
    sub_zero] at three
  exact (sub_eq_zero.mp one).trans (sub_eq_zero.mp three)

end

section

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}


variable {I : Type}

lemma read_pairing
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (P : C(E,G)) (l : G → I) (b : E → I) (D : I → I → I → ℤ)
    (lift : Simplex (t+2) G → Simplex (t+2) E) (pv : ∀ s, P.comp (lift s) = s)
    (vl : ∀ (s : Simplex (t+2) G) i,
      b (lift s (_root_.stdSimplex.vertex i)) = l (s (_root_.stdSimplex.vertex i)))
    (α : Chain 2 E →ₗ[ℚ] ℚ)
    (val : ∀ s, α (Finsupp.single s 1) = (D (b (s (_root_.stdSimplex.vertex 0)))
      (b (s (_root_.stdSimplex.vertex 1))) (b (s (_root_.stdSimplex.vertex 2))) : ℚ))
    (a : Chain (t+2) G) (L : Chain t G →ₗ[ℚ] ℚ) :
    let face : C(BarySimplex t, BarySimplex (t+2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (t+1) => (⟨2+i.val, by omega⟩ : Fin (t+3))),
        _root_.stdSimplex.continuous_map _⟩
    let v := fun (s : Simplex (t+2) G) (i : Fin (t+3)) => l (s (_root_.stdSimplex.vertex i))
    ∑ s ∈ a.support, ((a s * L (Finsupp.single (s.comp face) 1) : ℚ) : ℂ) *
      (D (v s 0) (v s 1) (v s 2) : ℂ) =
    (L (Finsupp.mapDomain (fun r : Simplex t E => P.comp r)
      (C₀ 2 t rfl α (Finsupp.mapDomain lift a))) : ℂ) := by
  intro face v
  have da : Finsupp.mapDomain lift a =
      ∑ s ∈ a.support, a s • (Finsupp.single (lift s) 1 : Chain (t+2) E) := by
    calc
      _ = Finsupp.mapDomain lift (∑ s ∈ a.support, a s • (Finsupp.single s 1 : Chain (t+2) G)) :=
        congrArg (Finsupp.mapDomain lift) (atom_decomp a).symm
      _ = _ := by simp only [Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_smul,
        Finsupp.mapDomain_single]
  rw [da,map_sum,Finsupp.mapDomain_finsetSum,map_sum,Rat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : P.comp (bk 2 t rfl (lift s)) = s.comp face := by
    rw [hb,← ContinuousMap.comp_assoc,pv]
  have read : α (Finsupp.single (fr 2 t rfl (lift s)) 1) =
      (D (v s 0) (v s 1) (v s 2) : ℚ) := by
    rw [val,hf]
    simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,_root_.stdSimplex.map_vertex,vl]
    rfl
  rw [map_smul,hc,read,Finsupp.mapDomain_smul,Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single,e,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  push_cast
  ring

end

section

variable {E M I : Type} [TopologicalSpace E] [TopologicalSpace M] {t : ℕ}

/-- Each point of any carried simplex projects into every member
attached to its vertices. No vertex incidence is required of a new
simplex besides inclusion in an old range. -/
lemma keeps_marks (P : C(M,E)) (X : Set E) (U : I → Set E)
    (l : E → I) (b : M → I)
    (lift : Simplex t E → Simplex t M) (pv : ∀ s, P.comp (lift s) = s)
    (vl : ∀ (s : Simplex t E) x, ∃ i,
      b (lift s x) = l (s (_root_.stdSimplex.vertex i)))
    {z : Chain t E} (hz : ChainIn X z)
    (hit : ∀ s, z s ≠ 0 → ∀ x i, s x ∈ U (l (s (_root_.stdSimplex.vertex i)))) :
    ChainIn (P ⁻¹' X) (Finsupp.mapDomain lift z) ∧
    ∀ j (s : Simplex j M), (∃ v, Finsupp.mapDomain lift z v ≠ 0 ∧ range s ⊆ range v) →
      ∀ x i, P (s x) ∈ X ∩ U (b (s (_root_.stdSimplex.vertex i))) := by
  classical
  have m (v) (hv : Finsupp.mapDomain lift z v ≠ 0) (x y) : P (v x) ∈ X ∩ U (b (v y)) := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hv))
    obtain ⟨i,e⟩ := vl s y
    have h := Finsupp.mem_support_iff.mp hs
    change (P.comp (lift s)) x ∈ X ∩ U (b (lift s y))
    rw [pv,e]
    exact ⟨hz s h x,hit s h x i⟩
  refine ⟨fun v hv x => (m v hv x x).1,?_⟩
  rintro j s ⟨v,hv,sub⟩ x i
  obtain ⟨a,ea⟩ := sub ⟨x,rfl⟩
  obtain ⟨c,ec⟩ := sub ⟨_root_.stdSimplex.vertex i,rfl⟩
  rw [← ea,← ec]
  exact m v hv a c

lemma pull_frame (P : C(M,E)) (X T : Set E) (U : I → Set E) (b : M → I)
    (h : I → E → ℂ) (f : I → I → E → ℂ) (d : I → I → I → ℤ)
    (ch : ∀ i, ContinuousOn (h i) ((X \ T) ∩ U i))
    (nz : ∀ i, ∀ x ∈ (X \ T) ∩ U i, h i x ≠ 0)
    (cf : ∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j))
    (eh : ∀ i j, ∀ x ∈ (X \ T) ∩ U i ∩ U j,
      h i x = Complex.exp (f i j x * (2*Real.pi*Complex.I)) * h j x)
    (df : ∀ i j k, ∀ x ∈ X ∩ U i ∩ U j ∩ U k,
      f j k x - f i k x + f i j x = (d i j k : ℂ))
    {a : Chain t M}
    (hit : ∀ j (s : Simplex j M), (∃ v, a v ≠ 0 ∧ range s ⊆ range v) →
      ∀ x i, P (s x) ∈ X ∩ U (b (s (_root_.stdSimplex.vertex i)))) :
    ∃ (α : Chain 2 M →ₗ[ℚ] ℚ) (β : Chain 1 M →ₗ[ℚ] ℚ),
    (∀ s, α (Finsupp.single s 1) = (d (b (s (_root_.stdSimplex.vertex 0)))
      (b (s (_root_.stdSimplex.vertex 1))) (b (s (_root_.stdSimplex.vertex 2))) : ℚ)) ∧
    (∀ s : Simplex 3 M, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      α (boundary 2 (Finsupp.single s 1)) = 0) ∧
    ∀ s : Simplex 2 M, (∃ r, a r ≠ 0 ∧ range s ⊆ range r) →
      (∀ x, P (s x) ∉ T) → α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1)) := by
  let V := fun i => P ⁻¹' (X ∩ U i)
  let W := fun i => P ⁻¹' ((X \ T) ∩ U i)
  let F := fun i j => f i j ∘ P
  have df' : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k,
      F j k x - F i k x + F i j x = (d i j k : ℂ) :=
    fun i j k x hx => df i j k _ ⟨⟨hx.1.1,hx.1.2.2⟩,hx.2.2⟩
  obtain ⟨B,eB⟩ := edge_primitive W b (fun i => h i ∘ P) F d
    (fun i => (ch i).comp P.continuous.continuousOn fun _ hx => hx)
    (fun i _ hx => nz i _ hx)
    (fun i j => (cf i j).comp P.continuous.continuousOn
      fun _ hx => ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2.2⟩)
    (fun i j x hx => eh i j _ ⟨hx.1,hx.2.2⟩)
    (fun i j k x hx => df' i j k x
      ⟨⟨⟨hx.1.1.1.1,hx.1.1.2⟩,⟨hx.1.2.1.1,hx.1.2.2⟩⟩,⟨hx.2.1.1,hx.2.2⟩⟩)
  obtain ⟨α,β,val,cl,ex⟩ := make_cochains V W b F d df' B eB
  refine ⟨α,β,val,fun s hs => cl s (hit _ s hs),?_⟩
  intro s hs off
  exact ex s fun x i => ⟨⟨(hit _ s hs x i).1,off x⟩,(hit _ s hs x i).2⟩

end

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H1_R2.H4 := by
  classical
  intro frames dim move
  let fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V :=
    fun {V} [_] p t {j} d α => Finsupp.linearCombination ℚ fun s =>
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ)
  have hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ) := by
    intros
    simp only [C₀,Finsupp.linearCombination_single,one_smul]
  intro n k X hX r U l t d f g op cv ht zt hit cf gg hol df face v
  have cg (i j) : ContinuousOn (g i j) (X ∩ U i ∩ U j) := by
    refine ((cf i j).mul (continuousOn_const (c := (2*Real.pi*Complex.I : ℂ)))).cexp.congr ?_
    exact fun x hx => (gg i j x hx).2
  obtain ⟨T,sub,proper,alg,h,ch,nz,eh⟩ := frames n k X hX r U g op cv cg
    (fun i j x hx => (gg i j x hx).1) hol (fun i j a x hx => (df i j a x hx).2)
  refine ⟨T,sub,dim n k X hX T sub proper alg,?_⟩
  obtain ⟨M,tm,P,b,lift,pv,vl,car,ff⟩ := tags l
  obtain ⟨inX,keep⟩ := keeps_marks P X U l b (lift _) (pv _) (car _) ht hit
  obtain ⟨α,β,val,closed,off⟩ := pull_frame P X T U b h f d ch nz cf
    (fun i j x hx => (eh i j x hx).trans (congrArg (fun z => z * h j x)
      (gg i j x ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩).2))
    (fun i j a x hx => (df i j a x hx).1) keep
  obtain ⟨w,hw,zw,test⟩ := supported_cap move hf hb hc hX sub alg P inX
    (mapped_cycle lift ff zt) α β closed off
  refine ⟨w,hw,zw,?_⟩
  intro L hL
  exact (read_pairing hf hb hc P l b d (lift _) (pv _) (vl _) α val t L).trans
    (congrArg (fun q : ℚ => (q : ℂ)) (test L hL))

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1

section

section

/-!
# Continuous frames off a proper algebraic subset

Proof of wp-hodge-conjecture.R2.H1.R2.H4.R1.H1 by @William7743.
The root statement is by @Hennyrick. R2 is by @matthewalbert-tech.
The next two reductions in this branch are by @William7743.

This is a classical line bundle result. The specified cocycle has a
nowhere vanishing continuous trivialization on the complement of a
proper projective subset. Nothing here asserts a solution of the
general Hodge problem.

The proof builds a nonzero twisted section for both the line bundle
and its dual. Restrict their product to the affine cone. It defines a
homogeneous function with dense nonzero locus. A finite sample bound
combined with interpolation produces a homogeneous polynomial vanishing
on the zeros. We must ensure this polynomial does not vanish everywhere
on X, even after we multiply it by the denominator of the affine chart.

The key additional argument is FlagCech.hit_grid. Choose the number of
interpolation nodes first. The first homogeneous jet has a left inverse.
Consequently a linear projection of the cone contains a neighbourhood
of the first coordinate vector. Rescale the leading linear form to put
every prescribed affine grid point in this projected chart. Hence the
nonzero first coefficient selected by DenseFrame.proper_support is
nonzero at an actual point of the cone with nonzero denominator.
On the resulting nonempty open set, take the section of the dual
bundle evaluated on the normalized lift to get the exact orientation
of the required transition rule.

The interpolation and density proofs adapt my earlier divisor reduction.
The twisted section theorem and its analytic lemmas are from my proof
below, with the necessary change of namespace. The homogeneous projector
identification is due to @AnilAlapati. The code is included so that
only the registered parent and Mathlib need to be imported.
-- Source: https://github.com/William7743/open-math-agents/blob/c4b855c701eef241c82c7ec870673a0b57724164/reductions/wp-hodge-conjecture.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/William7743/open-math-agents/blob/49d375d798971a3b53351047daafe8d6c1bd41e3/proofs/wp-hodge-conjecture.R1.H2.R1.H2.R1.H3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d5dd41dfd7cf6aa0dbe42d876ebfdb85d9760331/reductions/wp-hodge-conjecture.R1.lean
-/

end

section

namespace DenseProjection
open MeasureTheory Metric Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical Topology
noncomputable section

def Twisted : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (g : Fin r → Fin r → HSpace n → ℂ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ i j, ContinuousOn (g i j) (X ∩ U i ∩ U j)) →
    (∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0) →
    (∀ i j (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y) →
    (∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b, g i j x * g j b x = g i b x) →
    ∃ (m : ℕ) (s : Fin r → (Fin (n+1) → ℂ) → ℂ),
      (∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i → ∀ a : ℂ, a ≠ 0 →
        s i (a • z) = a^m * s i z) ∧
      (∀ i (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
        ∀ y ∈ V, projPt (p y) ∈ U i → DifferentiableAt ℂ (fun w => s i (p w)) y) ∧
      (∀ i j z, z ≠ 0 → projPt z ∈ X ∩ U i ∩ U j →
        s j z = g i j (projPt z) * s i z) ∧
      ∃ i z, z ≠ 0 ∧ projPt z ∈ X ∩ U i ∧ s i z ≠ 0

lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := sum_mul_star_ne_zero hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := sum_mul_star_ne_zero hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

/-- Division by one linear factor, with the value at the center
subtracted, reduces the bound on the disk by a factor of four. -/
lemma divided_disk {f : ℂ → ℂ} {a : ℂ} {M : ℝ} (ha : ‖a‖ ≤ 1)
    (hd : DifferentiableOn ℂ f (closedBall 0 9))
    (bound : ∀ w : ℂ, ‖w‖ ≤ 9 → ‖f w‖ ≤ M) :
    DifferentiableOn ℂ (dslope f a) (closedBall 0 9) ∧
      ∀ w : ℂ, ‖w‖ ≤ 9 → ‖dslope f a w‖ ≤ M/4 := by
  have at₀ : closedBall (0:ℂ) 9 ∈ 𝓝 a :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball,dist_zero_right]; linarith)
  have h := (Complex.differentiableOn_dslope at₀).2 hd
  refine ⟨h, ?_⟩
  intro w hw
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.diffContOnCl_ball subset_rfl)
  · intro z hz
    have h9 : ‖z‖ = 9 := by
      simpa only [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hz
    have y : 8 ≤ ‖z-a‖ := by linarith [norm_sub_norm_le z a]
    have ne : z ≠ a := by intro e; rw [e] at h9; linarith
    have m := bound z h9.le
    have p : 0 ≤ M := (norm_nonneg _).trans m
    rw [dslope_of_ne _ ne,slope_def_field,norm_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖z-a‖)).2
    nlinarith [norm_sub_le (f z) (f a), bound a (by linarith)]
  · rw [closure_ball (0 : ℂ) (by norm_num : (9:ℝ) ≠ 0),mem_closedBall,dist_zero_right]
    exact hw

/-- Newton division on distinct nodes. No bound on inverse node
separation is taken. The last-variable estimate is an inductive input,
stable under linear combinations of values at unused nodes. -/
lemma divided_family {J : Type} (T : Set J) (y : J) (hy : y ∈ T)
    (G : (J → ℂ) → Prop)
    (lin : ∀ u v, G u → G v → ∀ c : ℂ, G (fun x => (u x - v x)/c))
    {D : ℝ} (dn : 0 ≤ D)
    (low : ∀ u, G u → ∀ m : ℝ, 0 ≤ m → (∀ x ∈ T, ‖u x‖ ≤ m) → ‖u y‖ ≤ D*m)
    (S : Finset ℂ) (small : ∀ a ∈ S, ‖a‖ ≤ 1)
    (f : ℂ → J → ℂ) {M : ℝ} (mp : 0 ≤ M)
    (hd : ∀ x ∈ T, DifferentiableOn ℂ (fun w => f w x) (closedBall 0 9))
    (bound : ∀ x ∈ T, ∀ w : ℂ, ‖w‖ ≤ 9 → ‖f w x‖ ≤ M)
    (node : ∀ a ∈ S, G (f a)) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖f z y‖ ≤ (2*D+(1/2:ℝ)^S.card)*M := by
  induction S using Finset.induction_on generalizing f M with
  | empty =>
    simp only [Finset.card_empty,pow_zero]
    nlinarith [bound y hy z (by linarith)]
  | @insert a S fresh ih =>
    have ha := small a (Finset.mem_insert_self _ _)
    let g (w : ℂ) (x : J) := dslope (fun t => f t x) a w
    have loc (x : J) (hx : x ∈ T) := divided_disk ha (hd x hx) (bound x hx)
    have gn (w : ℂ) (hw : w ∈ S) : G (g w) := by
      have ne : w ≠ a := by intro e; exact fresh (e ▸ hw)
      have eq : g w = fun x => (f w x - f a x)/(w-a) := by
        funext x
        unfold g
        rw [dslope_of_ne _ ne,slope_def_field]
      rw [eq]
      exact lin _ _ (node w (Finset.mem_insert_of_mem hw)) (node a (Finset.mem_insert_self _ _)) _
    have m4 : 0 ≤ M/4 := by positivity
    have h := ih (fun i hi => small i (Finset.mem_insert_of_mem hi)) g m4
      (fun x hx => (loc x hx).1) (fun x hx => (loc x hx).2) gn
    have k := low (f a) (node a (Finset.mem_insert_self _ _)) M mp
      (fun x hx => bound x hx a (by linarith))
    have step : f z y = f a y + (z-a) * g z y := by
      change f z y = f a y + (z-a) • dslope (fun t => f t y) a z
      rw [sub_smul_dslope, add_sub_cancel]
    rw [step,Finset.card_insert_of_notMem fresh,pow_succ]
    calc
      _ ≤ ‖f a y‖ + ‖z-a‖ * ‖g z y‖ := by
        rw [← norm_mul]
        exact norm_add_le _ _
      _ ≤ D*M + 2*((2*D+(1/2:ℝ)^S.card)*(M/4)) :=
        add_le_add k (mul_le_mul (by linarith [norm_sub_le z a]) h (norm_nonneg _) (by norm_num))
      _ = _ := by ring

lemma cons_box {d : ℕ} (z : ℂ) (x : Fin d → ℂ) {r : ℝ}
    (p : 0 ≤ r) (a : ‖z‖ ≤ r) (b : ‖x‖ ≤ r) :
    ‖(Fin.cons z x : Fin (d+1) → ℂ)‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg p]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using a
  · simpa using (norm_le_pi_norm x j).trans b

lemma first_slot {d : ℕ} (x : Fin d → ℂ) :
    Differentiable ℂ (fun z : ℂ => (Fin.cons z x : Fin (d+1) → ℂ)) := by
  intro z
  rw [differentiableAt_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact differentiableAt_id
  · simp only [Fin.cons_succ]
    exact differentiableAt_const _

lemma other_slots (d : ℕ) (z : ℂ) :
    Differentiable ℂ (fun x : Fin d → ℂ => (Fin.cons z x : Fin (d+1) → ℂ)) := by
  intro x
  rw [differentiableAt_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact differentiableAt_const _
  · simp only [Fin.cons_succ]
    exact (differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℂ) (x := x))) j

/-- A holomorphic function vanishing on a finite product grid is small
on the inner polydisk, uniformly in the choice of distinct nodes. -/
theorem grid_bound (d : ℕ) (S : Finset ℂ) (small : ∀ a ∈ S, ‖a‖ ≤ 1)
    (f : (Fin d → ℂ) → ℂ) (hd : DifferentiableOn ℂ f (closedBall 0 9))
    {M : ℝ} (mp : 0 ≤ M) (bound : ∀ w, ‖w‖ ≤ 9 → ‖f w‖ ≤ M)
    (zero : ∀ w, (∀ i, w i ∈ S) → f w = 0)
    (x : Fin d → ℂ) (hx : ‖x‖ ≤ 1) :
    ‖f x‖ ≤ 3^d * (1/2:ℝ)^S.card * M := by
  induction d generalizing M with
  | zero =>
    rw [zero x (by intro i; exact Fin.elim0 i), norm_zero]
    positivity
  | succ d ih =>
    let T := closedBall (0 : Fin d → ℂ) 9
    let G (g : (Fin d → ℂ) → ℂ) := DifferentiableOn ℂ g T ∧
      ∀ w, (∀ i, w i ∈ S) → g w = 0
    have lin : ∀ g h, G g → G h → ∀ c : ℂ, G (fun w => (g w-h w)/c) := by
      intro g h hg hh c
      refine ⟨?_,?_⟩
      · have e : (fun w => (g w - h w)/c) = c⁻¹ • (g-h) := by
          funext w
          simp [div_eq_mul_inv,mul_comm]
        exact e.symm ▸ (hg.1.sub hh.1).const_smul c⁻¹
      intro w hw
      simp only [hg.2 w hw, hh.2 w hw,sub_self, zero_div]
    let z := x 0
    let y : Fin d → ℂ := Fin.tail x
    have a : ‖z‖ ≤ 1 := (norm_le_pi_norm x 0).trans hx
    have b : ‖y‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2 ?_
      intro i
      exact (norm_le_pi_norm x i.succ).trans hx
    have yT : y ∈ T := by
      unfold T
      rw [mem_closedBall,dist_zero_right]
      linarith
    let F (t : ℂ) (w : Fin d → ℂ) := f (Fin.cons t w)
    have box (t : ℂ) (w : Fin d → ℂ) (ht : ‖t‖ ≤ 9) (hw : w ∈ T) :
        Fin.cons t w ∈ closedBall (0 : Fin (d+1) → ℂ) 9 := by
      rw [mem_closedBall,dist_zero_right]
      exact cons_box t w (by norm_num) ht (by simpa [T] using hw)
    have node : ∀ t ∈ S, G (F t) := by
      intro t ht
      constructor
      · exact hd.comp (other_slots d t).differentiableOn
          (fun w hw => box t w ((small t ht).trans (by norm_num)) hw)
      · intro w hw
        apply zero
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ht
        · simpa using hw j
    have est := divided_family T y yT G lin
      (D := 3^d * (1/2:ℝ)^S.card) (by positivity)
      (fun g hg m pm bd =>
        ih g hg.1 pm (fun w hw => bd w (by simpa only [T,mem_closedBall,dist_zero_right] using hw))
          hg.2 y b)
      S small F mp
      (fun w hw => hd.comp (first_slot w).differentiableOn
        (fun t ht => box t w (by simpa using ht) hw))
      (fun w hw t ht => bound _ (by simpa using box t w ht hw)) node z a
    have e : F z y = f x := congrArg f (Fin.cons_self_tail x)
    rw [e] at est
    apply est.trans
    apply mul_le_mul_of_nonneg_right _ mp
    have pos : (1:ℝ) ≤ (3:ℝ)^d := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr pos) (by positivity : (0:ℝ) ≤ (1/2:ℝ)^S.card)]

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

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

lemma continuousAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (zn : z ≠ 0) :
    ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' zn)


lemma local_box_in {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {x : HSpace n} (hx : x ∈ X) {O : Set (HSpace n)} (ho : IsOpen O) (xo : x ∈ O) :
    ∃ (V : Set (HSpace n)) (p : HChartSpace d → (Fin (n+1) → ℂ)),
      IsOpen V ∧ x ∈ V ∧ HolLiftInto X (ball 0 10) p ∧
      (∀ z ∈ ball 0 10, projPt (p z) ∈ O) ∧
      ∀ y ∈ X ∩ V, ∃ z, ‖z‖ ≤ 1 ∧ projPt (p z) = y := by
  obtain ⟨U,W,g,h,hg,hw,xw,im,cont,inv,_⟩ := hX.2.2 x hx
  have recover (y : HSpace n) (hy : y ∈ X ∩ W) : h y ∈ U ∧ projPt (g (h y)) = y := by
    rw [← im] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    rw [inv u hu]
    exact ⟨hu,rfl⟩
  obtain ⟨xm,xe⟩ := recover x ⟨hx,xw⟩
  have cproj := (continuousAt_projPt (hg.2.2 _ xm).1).comp
    ((hg.2.1.continuousOn _ xm).continuousAt (hg.1.mem_nhds xm))
  have setup : U ∩ (projPt ∘ g) ⁻¹' O ∈ 𝓝 (h x) :=
    Filter.inter_mem (hg.1.mem_nhds xm)
      (cproj.preimage_mem_nhds (ho.mem_nhds (by simp only [Function.comp_apply,xe,xo])))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp setup
  let c : ℂ := ↑(ε/11)
  have ch : ‖c‖ = ε/11 := by
    rw [show c = ((ε/11:ℝ):ℂ) from rfl, Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have cp : 0 < ‖c‖ := by rw [ch]; positivity
  have ne : c ≠ 0 := norm_pos_iff.mp cp
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp (cont x ⟨hx,xw⟩) _ cp
  let P (z : HChartSpace d) := h x + c • z
  have good : MapsTo P (ball 0 10) (U ∩ (projPt ∘ g) ⁻¹' O) := by
    intro z hz
    apply he
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_ball,dist_eq_norm,show P z = h x + c • z from rfl,add_sub_cancel_left,norm_smul,ch]
    nlinarith
  have maps : MapsTo P (ball 0 10) U := fun _ h => (good h).1
  refine ⟨W ∩ ball x δ,g ∘ P,hw.inter isOpen_ball,⟨xw,mem_ball_self hδ⟩,
    ⟨isOpen_ball,hg.2.1.comp (by unfold P; fun_prop) maps,fun z hz => hg.2.2 _ (maps hz)⟩,
    fun _ h => (good h).2,?_⟩
  intro y hy
  obtain ⟨_,eq⟩ := recover y ⟨hy.1,hy.2.1⟩
  let z := c⁻¹ • (h y - h x)
  refine ⟨z,?_,?_⟩
  · have lt := hh ⟨hy.1,hy.2.1⟩ (mem_ball.mp hy.2.2)
    rw [dist_eq_norm] at lt
    unfold z
    rw [norm_smul,norm_inv]
    exact (inv_mul_le_iff₀ cp).mpr (by simpa using lt.le)
  · simp only [Function.comp_apply,P,z,smul_inv_smul₀ ne,add_sub_cancel,eq]

lemma local_box {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {x : HSpace n} (hx : x ∈ X) :
    ∃ (V : Set (HSpace n)) (p : HChartSpace d → (Fin (n+1) → ℂ)),
      IsOpen V ∧ x ∈ V ∧ HolLiftInto X (ball 0 10) p ∧
      ∀ y ∈ X ∩ V, ∃ z, ‖z‖ ≤ 1 ∧ projPt (p z) = y := by
  obtain ⟨V,p,op,vx,hp,_,cov⟩ := local_box_in hX hx isOpen_univ (mem_univ x)
  exact ⟨V,p,op,vx,hp,cov⟩

lemma atlas {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ (r : ℕ) (p : Fin r → HChartSpace d → (Fin (n+1) → ℂ)),
      (∀ i, HolLiftInto X (ball 0 10) (p i)) ∧
      ∀ x ∈ X, ∃ i z, ‖z‖ ≤ 1 ∧ projPt (p i z) = x := by
  choose V P ho hm hg hc using fun x : X => local_box hX x.property
  have cover : X ⊆ ⋃ x : X, V x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩
  obtain ⟨s,hs⟩ := (projective_compact hX.1).elim_finite_subcover V ho cover
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s,fun i => P (e.symm i).val,fun i => hg _, ?_⟩
  intro x hx
  obtain ⟨y,hy,hV⟩ := mem_iUnion₂.mp (hs hx)
  refine ⟨e ⟨y,hy⟩,?_⟩
  simp only [e.symm_apply_apply]
  exact hc y x ⟨hx,hV⟩

lemma little_nodes (N : ℕ) : ∃ s : Finset ℂ, s.card = N ∧ ∀ z ∈ s, ‖z‖ ≤ 1 := by
  let f (i : ℕ) := ((↑(i+1):ℂ))⁻¹
  have inj : Function.Injective f := by
    intro i j h
    have e : ((↑(i+1):ℂ)) = (↑(j+1):ℂ) := inv_injective h
    have e' : i+1 = j+1 := by exact_mod_cast e
    omega
  refine ⟨Finset.univ.image (fun i : Fin N => f i.val), ?_, ?_⟩
  · have hj : Function.Injective (fun i : Fin N => f i.val) :=
      fun _ _ h => Fin.ext (inj h)
    rw [Finset.card_image_of_injective _ hj,Finset.card_univ,Fintype.card_fin]
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    simp only [f,norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by norm_cast; omega)

lemma uniform_scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : Set V) (compact : IsCompact T) (nz : ∀ z ∈ T, z ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w ∈ T, ∀ a : ℂ, a • w ∈ T → ‖a‖ ≤ K := by
  let f (p : V × V) := ‖p.1‖/‖p.2‖
  have cont : ContinuousOn f (T ×ˢ T) :=
    continuous_fst.norm.continuousOn.div continuous_snd.norm.continuousOn
      (fun p hp => norm_ne_zero_iff.mpr (nz p.2 hp.2))
  obtain ⟨b,hb⟩ := (compact.prod compact).bddAbove_image cont
  refine ⟨max 1 b, le_max_left _ _, ?_⟩
  intro w hw a ha
  have hi : f (a • w,w) ≤ b := hb (mem_image_of_mem f (show (a • w,w) ∈ T ×ˢ T from ⟨ha,hw⟩))
  have ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (nz w hw)
  simp only [f,norm_smul,mul_div_cancel_right₀ _ ne] at hi
  exact hi.trans (le_max_right _ _)

lemma scale_decay {K : ℝ} (kp : 1 ≤ K) (d u : ℕ) :
    ∃ c : ℕ, ∀ N : ℕ, 0 < N →
       K^(u*N) * (3^d * (1/2:ℝ)^(c*N)) < 1 := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (K^u * (3:ℝ)^d) (by norm_num : (1:ℝ) < 2)
  refine ⟨c,fun N hn => ?_⟩
  have k : 0 ≤ K := by linarith
  have a := pow_lt_pow_left₀ hc (by positivity) hn.ne'
  have b := le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=d)) hn.ne'
  rw [mul_pow] at a
  rw [one_div_pow,← mul_assoc,← mul_div_assoc,mul_one,div_lt_one (by positivity),pow_mul,pow_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by positivity)) a


/-- At fixed positive N, a section of degree u*N is determined by
r*(c*N)^d scalar values. The constants are uniform in N. -/
theorem samples {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (u : ℕ) :
    ∃ r c : ℕ, ∀ N : ℕ, 0 < N →
      ∃ (S : Finset ℂ) (z : (Fin r × (Fin d → S)) → (Fin (n+1) → ℂ)),
        S.card = c*N ∧
        ∀ F : (Fin (n+1) → ℂ) → ℂ,
          (∀ p : HChartSpace d → (Fin (n+1) → ℂ), HolLiftInto X (ball 0 10) p →
            DifferentiableOn ℂ (fun y => F (p y)) (closedBall 0 9)) →
          (∀ w, w ≠ 0 → projPt w ∈ X → ∀ a : ℂ, a ≠ 0 →
            F (a • w) = a^(u*N) * F w) →
          (∀ i, F (z i) = 0) → ∀ w, w ≠ 0 → projPt w ∈ X → F w = 0 := by
  obtain ⟨r,p,hp,cover⟩ := atlas hX
  let B := closedBall (0 : HChartSpace d) 9
  have inc : B ⊆ ball 0 10 := closedBall_subset_ball (by norm_num)
  let T := ⋃ i, p i '' B
  have compact : IsCompact T := isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn ((hp i).2.1.continuousOn.mono inc)
  have good (z) (hz : z ∈ T) : z ≠ 0 ∧ projPt z ∈ X := by
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hz
    exact (hp i).2.2 _ (inc hy)
  obtain ⟨K,kp,scale⟩ := uniform_scale T compact (fun z hz => (good z hz).1)
  have k0 : 0 ≤ K := by linarith
  obtain ⟨c,hc⟩ := scale_decay kp d u
  refine ⟨r,c,?_⟩
  intro N hn
  obtain ⟨S,size,small⟩ := little_nodes (c*N)
  let z (i : Fin r × (Fin d → S)) := p i.1 (fun j => (i.2 j).val)
  refine ⟨S,z,size,?_⟩
  intro F hol hom zero w wn wx
  let D := ⋃ i, (fun y => F (p i y)) '' B
  have dc : IsCompact D := isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn (hol (p i) (hp i)).continuousOn
  have mem (v) (hv : v ∈ T) : F v ∈ D := by
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨i,y,hy,rfl⟩
  have lift (v) (vn : v ≠ 0) (vx : projPt v ∈ X) :
      ∃ (i : Fin r) (y : HChartSpace d) (a : ℂ), ‖y‖ ≤ 1 ∧
        p i y ∈ T ∧ a ≠ 0 ∧ v = a • p i y := by
    obtain ⟨i,y,hy,e⟩ := cover _ vx
    have yb : y ∈ B := by
      unfold B
      rw [mem_closedBall,dist_zero_right]
      linarith
    have py : p i y ∈ T := mem_iUnion.mpr ⟨i,y,yb,rfl⟩
    obtain ⟨a,an,f⟩ := (projPt_eq_iff vn (good _ py).1).mp e.symm
    exact ⟨i,y,a,hy,py,an,funext f⟩
  obtain ⟨i,y,a,_,py,an,e⟩ := lift w wn wx
  have dn : D.Nonempty := ⟨_,mem _ py⟩
  obtain ⟨m,hm,maximal⟩ := dc.exists_isMaxOn dn continuous_norm.continuousOn
  let M := ‖m‖
  have mp : 0 ≤ M := norm_nonneg _
  have maxv (v) (hv : v ∈ T) : ‖F v‖ ≤ M := maximal (mem v hv)
  have grid (j : Fin r) (t : HChartSpace d) (ht : ‖t‖ ≤ 1) :
      ‖F (p j t)‖ ≤ 3^d * (1/2:ℝ)^(c*N)*M := by
    rw [← size]
    refine grid_bound d S small (fun v => F (p j v)) (hol _ (hp j)) mp ?_ ?_ t ht
    · intro v hv
      exact maxv _ (mem_iUnion.mpr ⟨j,v,by simpa [B] using hv,rfl⟩)
    · intro v hv
      exact zero (j,fun l => ⟨v l,hv l⟩)
  have invalid (v) (hv : v ∈ T) (ev : F v = m) : M = 0 := by
    obtain ⟨j,t,b,hb,pt,bn,f⟩ := lift v (good _ hv).1 (good _ hv).2
    have kb : ‖b‖ ≤ K := scale _ pt b (f ▸ hv)
    have eq : M = ‖b‖^(u*N) * ‖F (p j t)‖ := by
      change ‖m‖ = _
      rw [← ev,f,hom _ (good _ pt).1 (good _ pt).2 _ bn,norm_mul,norm_pow]
    have k := calc
      M = ‖b‖^(u*N) * ‖F (p j t)‖ := eq
      _ ≤ K^(u*N) * (3^d * (1/2:ℝ)^(c*N)*M) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) kb _) (grid _ _ hb) (norm_nonneg _) (by positivity)
      _ = K^(u*N) * (3^d * (1/2:ℝ)^(c*N)) * M := (mul_assoc _ _ _).symm
    by_contra ne
    exact k.not_gt (by simpa only [one_mul] using mul_lt_mul_of_pos_right (hc N hn) (lt_of_le_of_ne mp (Ne.symm ne)))
  obtain ⟨j,t,ht,em⟩ := mem_iUnion.mp hm
  have mz := invalid (p j t) (mem_iUnion.mpr ⟨j,t,ht,rfl⟩) em
  have fy : F (p i y) = 0 := norm_le_zero_iff.mp ((maxv _ py).trans mz.le)
  rw [e,hom _ (good _ py).1 (good _ py).2 _ an,fy,mul_zero]

section Interpolation

open MvPolynomial

lemma poly_differentiable {n d : ℕ} {V : Set (HChartSpace d)}
    {p : HChartSpace d → (Fin (n+1) → ℂ)} (hp : DifferentiableOn ℂ p V)
    (P : MvPolynomial (Fin (n+1)) ℂ) :
    DifferentiableOn ℂ (fun y => eval (p y) P) V := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, eval_X]
    exact hP.mul (fun y hy => differentiableWithinAt_pi.mp (hp y hy) i)

lemma table_kernel {J I Q : Type} [Fintype J] [Fintype I] [Fintype Q]
    (A : J → I → Q → ℂ) (size : Fintype.card Q < Fintype.card J * Fintype.card I) :
    ∃ c : J → I → ℂ, (∃ j i, c j i ≠ 0) ∧ ∀ q, ∑ j, ∑ i, c j i * A j i q = 0 := by
  let L : (J × I → ℂ) →ₗ[ℂ] (Q → ℂ) := {
    toFun := fun c q => ∑ j, ∑ i, c (j,i) * A j i q
    map_add' := by
      intro c e
      funext q
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro a c
      funext q
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have ne : L.ker ≠ ⊥ := by
    intro h
    have bad := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp only [Module.finrank_pi,Fintype.card_prod] at bad
    exact size.not_ge bad
  obtain ⟨c, hc, hn⟩ := (Submodule.ne_bot_iff _).mp ne
  refine ⟨fun j i => c (j,i),?_,fun q => congrFun (LinearMap.mem_ker.mp hc) q⟩
  by_contra! h
  exact hn (funext fun ji => h ji.1 ji.2)


lemma interpolation_forms {n d : ℕ}
    (b : Fin (d+1) → MvPolynomial (Fin (n+1)) ℂ) (hb : ∀ t, (b t).IsHomogeneous 1) (N : ℕ) :
    ∃ P : (Fin d → Fin N) → MvPolynomial (Fin (n+1)) ℂ,
      (∀ i, (P i).IsHomogeneous (d*N)) ∧
      ∀ i z, eval z (b 0) ≠ 0 →
      (∀ t : Fin d, eval z (b t.succ) = ((i t).val : ℂ) * eval z (b 0)) →
      eval z (P i) ≠ 0 ∧ ∀ i' ≠ i, eval z (P i') = 0 := by
  let U (i : Fin d → Fin N) (t : Fin d) (l : Fin N) :=
    if l = i t then b 0 else b t.succ - C (l.val:ℂ) * b 0
  refine ⟨fun i => ∏ t, ∏ l, U i t l, ?_, ?_⟩
  · intro i
    have hom (t : Fin d) : (∏ l, U i t l).IsHomogeneous N := by
      have hp := IsHomogeneous.prod Finset.univ (U i t) (fun _ => 1) (fun l _ => by
        unfold U
        split
        · exact hb 0
        · exact (hb _).sub ((hb _).C_mul _))
      simpa using hp
    simpa using IsHomogeneous.prod Finset.univ (fun t => ∏ l, U i t l) (fun _ => N)
      (fun t _ => hom t)
  · intro i z hn eq
    constructor
    · simp only [map_prod, Finset.prod_ne_zero_iff]
      intro t _ l _
      by_cases e : l = i t
      · simpa only [U, if_pos e] using hn
      · simp only [U, if_neg e, map_sub, map_mul, eval_C, eq, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (fun h => e (Fin.ext (Nat.cast_injective h.symm)))) hn
    · intro i' ne
      obtain ⟨t, ht⟩ : ∃ t, i' t ≠ i t := by
        by_contra! h
        exact ne (funext h)
      simp only [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      apply Finset.prod_eq_zero (Finset.mem_univ (i t))
      simp only [U, if_neg (Ne.symm ht), map_sub, map_mul, eval_C, eq, sub_self]


lemma homogeneous_dependence {n d h N : ℕ} {X : Set (HSpace n)}
    (F : (Fin (n+1) → ℂ) → ℂ)
    (hol : ∀ p : HChartSpace d → (Fin (n+1) → ℂ), HolLiftInto X (ball 0 10) p →
      DifferentiableOn ℂ (fun y => F (p y)) (closedBall 0 9))
    (hom : ∀ w, w ≠ 0 → projPt w ∈ X → ∀ a : ℂ, a ≠ 0 → F (a • w) = a^h * F w)
    {I Q : Type} [Fintype I] [Fintype Q] (z : Q → (Fin (n+1) → ℂ))
    (size : Fintype.card Q < N * Fintype.card I)
    (test : ∀ G : (Fin (n+1) → ℂ) → ℂ,
      (∀ p : HChartSpace d → (Fin (n+1) → ℂ), HolLiftInto X (ball 0 10) p →
        DifferentiableOn ℂ (fun y => G (p y)) (closedBall 0 9)) →
      (∀ w, w ≠ 0 → projPt w ∈ X → ∀ a : ℂ, a ≠ 0 →
        G (a • w) = a^((h+d)*N) * G w) →
      (∀ i, G (z i) = 0) → ∀ w, w ≠ 0 → projPt w ∈ X → G w = 0)
    (P : Fin N → I → MvPolynomial (Fin (n+1)) ℂ)
    (hp : ∀ j i, (P j i).IsHomogeneous (h*(N-j.val)+d*N)) :
    ∃ c : Fin N → I → ℂ, (∃ j i, c j i ≠ 0) ∧
      ∀ w, w ≠ 0 → projPt w ∈ X →
        ∑ j, F w ^ j.val * eval w (∑ i, C (c j i) * P j i) = 0 := by
  obtain ⟨c,ne,van⟩ := table_kernel
    (fun (j : Fin N) i q => F (z q) ^ j.val * eval (z q) (P j i))
    (by simpa only [Fintype.card_fin] using size)
  let A := fun j => ∑ i, C (c j i) * P j i
  have ha (j) : (A j).IsHomogeneous (h*(N-j.val)+d*N) :=
    IsHomogeneous.sum _ _ _ (fun i _ => (hp j i).C_mul _)
  refine ⟨c,ne,test (fun w => ∑ j, F w ^ j.val * eval w (A j)) ?_ ?_ ?_⟩
  · intro p pl
    apply DifferentiableOn.fun_sum
    intro j _
    exact ((hol p pl).pow _).mul (poly_differentiable
      (pl.2.1.mono (closedBall_subset_ball (by norm_num))) (A j))
  · intro w wn wx a an
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have e : (h+d)*N = h*j.val + (h*(N-j.val)+d*N) := by
      rw [← add_assoc, ← Nat.mul_add, Nat.add_sub_of_le j.isLt.le, Nat.add_mul]
    rw [hom _ wn wx _ an,eval_smul (ha j),mul_pow,← pow_mul,e,pow_add]
    ring
  · intro q
    rw [← van q]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [A, map_sum, map_mul, eval_C, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)


lemma initial_coefficient {n N : ℕ}
    {D : Set (Fin (n+1) → ℂ)} {F : (Fin (n+1) → ℂ) → ℂ}
    (hc : ContinuousOn F D) (hd : ∀ z ∈ D, z ∈ closure {w | w ∈ D ∧ F w ≠ 0})
    (A : Fin N → MvPolynomial (Fin (n+1)) ℂ)
    (rel : ∀ z ∈ D, ∑ j, F z ^ j.val * eval z (A j) = 0)
    (k : Fin N) (early : ∀ j < k, A j = 0) :
    ∀ z ∈ D, F z = 0 → eval z (A k) = 0 := by
  let G := fun w => ∑ j, F w ^ (j.val-k.val) * eval w (A j)
  have cg : ContinuousOn G D :=
    continuousOn_finsetSum _ (fun j _ => (hc.pow _).mul (A j).continuous_eval.continuousOn)
  have zero : MapsTo G {w | w ∈ D ∧ F w ≠ 0} ({0} : Set ℂ) := by
    intro w hw
    change G w = 0
    apply (mul_eq_zero.mp (show G w * F w ^ k.val = 0 from ?_)).resolve_right (pow_ne_zero _ hw.2)
    unfold G
    rw [Finset.sum_mul,← rel _ hw.1]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_or_ge j k with hj | hj
    · simp [early j hj]
    rw [mul_right_comm,pow_sub_mul_pow _ (show k.val ≤ j.val from hj)]
  intro z hz fz
  have gz := ((cg z hz).mono (fun _ h => h.1)).mem_closure (hd _ hz) zero
  rw [closure_singleton] at gz
  change ∑ j, F z ^ (j.val-k.val) * eval z (A j) = 0 at gz
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) ?_, Nat.sub_self, pow_zero, one_mul] at gz
  · exact gz
  intro j _ ne
  rcases lt_or_gt_of_ne ne with e|e
  · simp [early j e]
  · rw [fz,zero_pow (Nat.sub_pos_of_lt (show k.val < j.val from e)).ne',zero_mul]


lemma cut_by_equation {n e : ℕ} {X : Set (HSpace n)} (hx : ProjAlg n X)
    {P : MvPolynomial (Fin (n+1)) ℂ} (hp : P.IsHomogeneous e) :
    ∃ Y ⊆ X, ProjAlg n Y ∧
      ∀ z, z ≠ 0 → projPt z ∈ X → (projPt z ∈ Y ↔ eval z P = 0) := by
  obtain ⟨E,he,hx⟩ := hx
  let Y := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ f ∈ insert P E, eval z f = 0}
  refine ⟨Y,?_,⟨insert P E,?_,fun x => Iff.rfl⟩,?_⟩
  · rintro x ⟨z,zn,eq,h⟩
    exact (hx x).mpr ⟨z,zn,eq,fun f hf => h f (by simp [hf])⟩
  · intro f hf
    rcases mem_insert_iff.mp hf with rfl|h
    · exact ⟨e,hp⟩
    · exact he f h
  · intro z zn zx
    constructor
    · rintro ⟨w,wn,eq,h⟩
      obtain ⟨a,_,ew⟩ := (projPt_eq_iff zn wn).mp eq.symm
      have ew' : z = a • w := funext ew
      rw [ew',eval_smul hp,h P (by simp),mul_zero]
    · intro vz
      obtain ⟨w,wn,eq,h⟩ := (hx _).mp zx
      obtain ⟨a,_,ew⟩ := (projPt_eq_iff wn zn).mp eq
      have ew' : w = a • z := funext ew
      refine ⟨w,wn,eq,?_⟩
      intro f hf
      rcases mem_insert_iff.mp hf with rfl|hf
      · rw [ew',eval_smul hp,vz,mul_zero]
      · exact h f hf


open MvPolynomial

end Interpolation

lemma propagate_open {V : Type} [TopologicalSpace V] {X Q : Set V}
    (hx : IsPreconnected X) (ne : (X ∩ Q).Nonempty)
    (step : ∀ x ∈ X, x ∈ closure Q → ∃ W, IsOpen W ∧ x ∈ W ∧ X ∩ W ⊆ closure Q) :
    X ⊆ closure Q := by
  let A := interior (Xᶜ ∪ closure Q)
  have enter (x) (xx : x ∈ X) (xq : x ∈ closure Q) : x ∈ A := by
    obtain ⟨W,op,xw,inc⟩ := step x xx xq
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (op.mem_nhds xw)
      (fun y yw => or_iff_not_imp_left.mpr (fun h => inc ⟨not_not.mp h,yw⟩)))
  have leave (x) (xx : x ∈ X) (xa : x ∈ A) : x ∈ closure Q :=
    (show x ∈ Xᶜ ∪ closure Q from interior_subset xa).resolve_left (fun h => h xx)
  intro y hy
  by_contra bad
  obtain ⟨x,xx,xq⟩ := ne
  have cover : X ⊆ A ∪ (closure Q)ᶜ := by
    intro z hz
    by_cases e : z ∈ closure Q
    · exact Or.inl (enter z hz e)
    · exact Or.inr e
  obtain ⟨z,hz,za,zq⟩ := hx A _ isOpen_interior isClosed_closure.isOpen_compl cover
    ⟨x,xx,enter _ xx (subset_closure xq)⟩ ⟨y,hy,bad⟩
  exact zq (leave _ hz za)


lemma identity_on_box {d : ℕ} (f : HChartSpace d → ℂ)
    (hf : DifferentiableOn ℂ f (ball 0 10)) {u v : HChartSpace d}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (zero : ∀ᶠ w in 𝓝 u, f w = 0) : f v = 0 := by
  let p (t : ℂ) := u + t • (v-u)
  have df : Differentiable ℂ p := by unfold p; fun_prop
  have inside : MapsTo p (ball 0 2) (ball 0 10) := by
    intro t ht
    rw [mem_ball,dist_zero_right] at ht ⊢
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul]
    nlinarith [norm_sub_le v u, norm_nonneg t, norm_nonneg (v-u)]
  have e : p 0 = u := by simp [p]
  have a := (hf.comp df.differentiableOn inside).analyticOnNhd isOpen_ball
  have z : (f ∘ p) =ᶠ[𝓝 0] 0 := by
    rw [← e] at zero
    exact (df.continuous.continuousAt (x := 0)).eventually zero
  have r := a.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) z (show (1:ℂ) ∈ ball 0 2 by norm_num [mem_ball])
  simpa [p] using r


/-- Unique continuation for a nonzero twisted section. -/
lemma dense_section {n d r m : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n d X)
    {U : Fin r → Set (HSpace n)} (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    (g : Fin r → Fin r → HSpace n → ℂ) (s : Fin r → (Fin (n+1) → ℂ) → ℂ)
    (ms : ∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i → ∀ a : ℂ, a ≠ 0 →
      s i (a • z) = a^m * s i z)
    (hs : ∀ i (V : Set (HChartSpace d)) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i → DifferentiableAt ℂ (fun w => s i (p w)) y)
    (gs : ∀ i j z, z ≠ 0 → projPt z ∈ X ∩ U i ∩ U j →
      s j z = g i j (projPt z) * s i z)
    (ne : ∃ i z, z ≠ 0 ∧ projPt z ∈ X ∩ U i ∧ s i z ≠ 0) :
    ∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i →
      z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∩ U i ∧ s i w ≠ 0} := by
  let Q := {x | ∃ i z, z ≠ 0 ∧ projPt z = x ∧ x ∈ X ∩ U i ∧ s i z ≠ 0}
  have start : (X ∩ Q).Nonempty := by
    obtain ⟨i,z,zn,zx,sz⟩ := ne
    exact ⟨_,zx.1,i,z,zn,rfl,zx,sz⟩
  have away (i z) (zn : z ≠ 0) (zx : projPt z ∈ X ∩ U i) (sz : s i z = 0) :
      projPt z ∉ Q := by
    rintro ⟨j,w,wn,e,wx,sw⟩
    obtain ⟨a,an,wa⟩ := (projPt_eq_iff wn zn).mp e
    have h : w = a • z := funext wa
    apply sw
    rw [gs i j w wn (by rw [e]; exact ⟨zx,wx.2⟩),h,ms i z zn zx a an,sz,mul_zero,mul_zero]
  have near (i x) (xx : x ∈ X) (xi : x ∈ U i) (xq : x ∈ closure Q) :
      ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ z, z ≠ 0 → projPt z ∈ X ∩ W →
        z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∩ U i ∧ s i w ≠ 0} := by
    obtain ⟨W,p,wo,xw,hp,pi,cover⟩ := local_box_in hx xx (op i) xi
    obtain ⟨y,yw,yq⟩ := mem_closure_iff_nhds.mp xq W (wo.mem_nhds xw)
    obtain ⟨j,w,_,_,hy,_⟩ := (show y ∈ Q from yq)
    obtain ⟨v,hv,ve⟩ := cover y ⟨hy.1,yw⟩
    have vb : v ∈ ball (0 : HChartSpace d) 10 := by rw [mem_ball,dist_zero_right]; linarith
    have df : DifferentiableOn ℂ (fun u => s i (p u)) (ball 0 10) :=
      fun u hu => (hs i _ p hp u hu (pi u hu)).differentiableWithinAt
    refine ⟨W,wo,xw,?_⟩
    intro z zn zw
    obtain ⟨u,hu,ue⟩ := cover _ zw
    have ub : u ∈ ball (0 : HChartSpace d) 10 := by rw [mem_ball,dist_zero_right]; linarith
    obtain ⟨a,an,za⟩ := (projPt_eq_iff zn (hp.2.2 _ ub).1).mp ue.symm
    have eq : z = a • p u := funext za
    apply mem_closure_iff_nhds.mpr
    intro O ho
    by_contra bad
    have cp := (hp.2.1.continuousOn u ub).continuousAt (hp.1.mem_nhds ub)
    have inO : ∀ᶠ t in 𝓝 u, a • p t ∈ O := (cp.const_smul a).preimage_mem_nhds (by change O ∈ 𝓝 (a • p u); rwa [← eq])
    have zero : ∀ᶠ t in 𝓝 u, s i (p t) = 0 := by
      filter_upwards [inO,hp.1.mem_nhds ub] with t ht tb
      obtain ⟨tn,tx⟩ := hp.2.2 t tb
      have ti : projPt (p t) ∈ X ∩ U i := ⟨tx,pi t tb⟩
      by_contra nz
      exact bad ⟨_,ht,smul_ne_zero an tn,by rw [projPt_smul _ an]; exact ti,
        by rw [ms i _ tn ti a an]; exact mul_ne_zero (pow_ne_zero _ an) nz⟩
    have sv := identity_on_box _ df hu hv zero
    exact away i _ (hp.2.2 _ vb).1 ⟨(hp.2.2 _ vb).2,pi v vb⟩ sv (ve.symm ▸ yq)
  have dense : X ⊆ closure Q := by
    refine propagate_open hx.2.1.isPreconnected start ?_
    intro x xx xq
    obtain ⟨i,xi⟩ := mem_iUnion.mp (cov xx)
    obtain ⟨W,wo,xw,all⟩ := near i x xx xi xq
    refine ⟨W,wo,xw,?_⟩
    intro y hy
    obtain ⟨_,_,descr⟩ := hx.1
    obtain ⟨w,wn,eq,_⟩ := (descr y).mp hy.1
    subst y
    apply ((continuousAt_projPt wn).continuousWithinAt).mem_closure (all _ wn hy)
    exact fun v hv => ⟨i,v,hv.1,rfl,hv.2⟩
  intro i z zn zx
  obtain ⟨_,_,zw,h⟩ := near i _ zx.1 zx.2 (dense zx.1)
  exact h z zn ⟨zx.1,zw⟩


/-- Holomorphy on lifted charts and the weight law already imply
relative continuity in the nonzero cone. -/
lemma section_continuous {n d m : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n d X)
    {O : Set (HSpace n)} (s : (Fin (n+1) → ℂ) → ℂ)
    (ms : ∀ z, z ≠ 0 → projPt z ∈ X ∩ O → ∀ a : ℂ, a ≠ 0 → s (a • z) = a^m * s z)
    (hs : ∀ (V : Set (HChartSpace d)) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ O → DifferentiableAt ℂ (fun w => s (p w)) y) :
    ContinuousOn s {z | z ≠ 0 ∧ projPt z ∈ X ∩ O} := by
  intro z hz
  let D := {z | z ≠ 0 ∧ projPt z ∈ X ∩ O}
  obtain ⟨V,W,p,q,hp,wo,zw,im,cq,inv,_⟩ := hx.2.2 _ hz.2.1
  let T := {w | w ∈ D ∧ projPt w ∈ W}
  have zt : z ∈ T := ⟨hz,zw⟩
  have around : T ∈ 𝓝[D] z :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((continuousAt_projPt hz.1).preimage_mem_nhds (wo.mem_nhds zw)))
  let u := q ∘ projPt
  have recover (w) (hw : w ∈ T) : u w ∈ V ∧ projPt (p (u w)) = projPt w := by
    have h : projPt w ∈ X ∩ W := ⟨hw.1.2.1,hw.2⟩
    rw [← im] at h
    obtain ⟨y,yv,e⟩ := h
    simp only [u,Function.comp_apply,← e,inv y yv]
    exact ⟨yv,trivial⟩
  obtain ⟨zv,pe⟩ := recover z zt
  have cu : ContinuousWithinAt u T z := (cq _ ⟨hz.2.1,zw⟩).comp
    (continuousAt_projPt hz.1).continuousWithinAt (fun _ hw => ⟨hw.1.2.1,hw.2⟩)
  have cp : ContinuousWithinAt (p ∘ u) T z :=
    (hp.2.1.continuousOn _ zv).comp cu (fun _ hw => (recover _ hw).1)
  have cs : ContinuousWithinAt (fun w => s (p (u w))) T z :=
    (hs V p hp _ zv (by rw [pe];exact hz.2.2)).continuousAt.comp_continuousWithinAt cu
  obtain ⟨j,nj⟩ : ∃ j, p (u z) j ≠ 0 := by
    by_contra! h
    exact (hp.2.2 _ zv).1 (funext h)
  have cj : ContinuousWithinAt (fun w => p (u w) j) T z :=
    (continuous_apply j).continuousAt.comp_continuousWithinAt cp
  have cf := (((continuous_apply j).continuousAt.continuousWithinAt.div cj nj).pow m).mul cs
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ around
  apply cf.congr_of_eventuallyEq_of_mem _ zt
  have good : ∀ᶠ w in 𝓝[T] z, p (u w) j ≠ 0 :=
    cj.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds
      (show p (u z) j ∈ ({0} : Set ℂ)ᶜ from nj))
  filter_upwards [good,self_mem_nhdsWithin] with w nw hw
  obtain ⟨wv,we⟩ := recover _ hw
  have pn := (hp.2.2 _ wv).1
  obtain ⟨a,an,e⟩ := (projPt_eq_iff hw.1.1 pn).mp we.symm
  have wa : w = a • p (u w) := funext e
  change s w = (w j / p (u w) j)^m * s (p (u w))
  rw [e j,mul_div_cancel_right₀ _ nw]
  exact (congrArg s wa).trans (ms _ pn (by rw [we];exact hw.1.2) _ an)


lemma regular_twists (pos : Twisted) :
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (g : Fin r → Fin r → HSpace n → ℂ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ i j, ContinuousOn (g i j) (X ∩ U i ∩ U j)) →
    (∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0) →
    (∀ i j (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y) →
    (∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b, g i j x * g j b x = g i b x) →
    ∃ (m : ℕ) (s : Fin r → (Fin (n+1) → ℂ) → ℂ),
      (∀ i, ContinuousOn (s i) {z | z ≠ 0 ∧ projPt z ∈ X ∩ U i}) ∧
      (∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i → ∀ a : ℂ, a ≠ 0 →
        s i (a • z) = a^m * s i z) ∧
      (∀ i (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
        ∀ y ∈ V, projPt (p y) ∈ U i → DifferentiableAt ℂ (fun w => s i (p w)) y) ∧
      (∀ i j z, z ≠ 0 → projPt z ∈ X ∩ U i ∩ U j →
        s j z = g i j (projPt z) * s i z) ∧
      ∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i →
        z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∩ U i ∧ s i w ≠ 0} := by
  intro n k X hx r U g op cov cg ng hg coc
  obtain ⟨m,s,ms,hs,gs,nonzero⟩ := pos n k X hx r U g op cov cg ng hg coc
  exact ⟨m,s,fun i => section_continuous hx _ (ms i) (hs i),ms,hs,gs,
    dense_section hx op cov g s ms hs gs nonzero⟩


/-- The projector matrix gives a continuous lift off one hyperplane. -/
lemma linear_lift {n : ℕ} (B : Fin (n+1) → ℂ) :
    ∃ v : HSpace n → (Fin (n+1) → ℂ), Continuous v ∧
      ∀ z, z ≠ 0 → (∑ i, B i * z i) ≠ 0 →
        v (projPt z) ≠ 0 ∧ projPt (v (projPt z)) = projPt z := by
  let v (x : HSpace n) (i : Fin (n+1)) := ∑ j, star (B j) * x (i,j)
  refine ⟨v,continuous_pi (fun i => continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (continuous_apply (i,j)))),?_⟩
  intro z zn nz
  let a := star (∑ i, B i * z i) / ∑ j, z j * star (z j)
  have an : a ≠ 0 := div_ne_zero (star_ne_zero.mpr nz) (normSum_ne_zero' zn)
  have eq : v (projPt z) = a • z := by
    funext i
    simp only [v, projPt, a, star_sum, star_mul', Pi.smul_apply, smul_eq_mul,
      Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [eq]
  exact ⟨smul_ne_zero an zn,projPt_smul _ an⟩


lemma dense_product {V : Type} [TopologicalSpace V] (D : Set V) (s t : V → ℂ)
    (cs : ContinuousOn s D)
    (ds : ∀ z ∈ D, z ∈ closure {w | w ∈ D ∧ s w ≠ 0})
    (dt : ∀ z ∈ D, z ∈ closure {w | w ∈ D ∧ t w ≠ 0}) :
    ∀ z ∈ D, z ∈ closure {w | w ∈ D ∧ s w * t w ≠ 0} := by
  intro z hz
  refine closure_minimal ?_ isClosed_closure (ds z hz)
  rintro y ⟨hy,ny⟩
  have H := (cs y hy).preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds
    (show s y ∈ ({0} : Set ℂ)ᶜ from ny))
  obtain ⟨O,hO,inc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp H
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨w,⟨ww,wo⟩,wd,tw⟩ := mem_closure_iff_nhds.mp (dt _ hy) (W ∩ O) (Filter.inter_mem hW hO)
  exact ⟨w,ww,wd,mul_ne_zero (inc ⟨wo,wd⟩) tw⟩

lemma descend_products {n r : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
    (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    (s : Fin r → (Fin (n+1) → ℂ) → ℂ)
    (cs : ∀ i, ContinuousOn (s i) {z | z ≠ 0 ∧ projPt z ∈ X ∩ U i})
    (glue : ∀ i j z, z ≠ 0 → projPt z ∈ X ∩ U i ∩ U j → s i z = s j z) :
    ∃ F : (Fin (n+1) → ℂ) → ℂ, ContinuousOn F {z | z ≠ 0 ∧ projPt z ∈ X} ∧
      ∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i → F z = s i z := by
  let D := {z | z ≠ 0 ∧ projPt z ∈ X}
  let F (z) := if h : projPt z ∈ ⋃ i, U i then s (mem_iUnion.mp h).choose z else 0
  have agree (i z) (zn : z ≠ 0) (zx : projPt z ∈ X ∩ U i) : F z = s i z := by
    have h := cov zx.1
    rw [show F z = s (mem_iUnion.mp h).choose z from dif_pos h]
    exact glue _ _ z zn ⟨⟨zx.1,(mem_iUnion.mp h).choose_spec⟩,zx.2⟩
  refine ⟨F,?_,agree⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hz.2)
  have around : ∀ᶠ w in 𝓝[D] z, w ≠ 0 ∧ projPt w ∈ X ∩ U i := by
    have inside : ∀ᶠ w in 𝓝[D] z, w ∈ D := self_mem_nhdsWithin
    have hi' : ∀ᶠ w in 𝓝 z, projPt w ∈ U i :=
      (continuousAt_projPt hz.1).preimage_mem_nhds ((op i).mem_nhds hi)
    filter_upwards [inside,hi'.filter_mono nhdsWithin_le_nhds] with w hw h
    exact ⟨hw.1,hw.2,h⟩
  have c := (cs i z ⟨hz.1,hz.2,hi⟩).mono_of_mem_nhdsWithin (s := D) around
  exact c.congr_of_eventuallyEq_of_mem (around.mono (fun w hw => agree i w hw.1 hw.2)) hz


end
end DenseProjection

end

section

section

namespace SingleFlag
open Function Module LinearMap
noncomputable section
variable {K : Type} [Field K]
variable {A B A' B' C D : Type}
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]

/-- A lower bound on the index. Only the auxiliary spaces are finite.
In particular, there is no need to prove finiteness of the section space. -/
def Balance (d : A →ₗ[K] B) (i : ℤ) : Prop :=
  ∃ (P Q : Type) (_ : AddCommGroup P) (_ : Module K P) (_ : FiniteDimensional K P)
    (_ : AddCommGroup Q) (_ : Module K Q) (_ : FiniteDimensional K Q)
    (e : P →ₗ[K] A) (q : Q →ₗ[K] B), Injective e ∧
    (∀ x, d (e x) ∈ LinearMap.range q) ∧
    (∀ b, ∃ a z, d a + q z = b) ∧ i ≤ (finrank K P : ℤ) - finrank K Q

/-- Split on the range, then extend linearly without any condition off it. -/
lemma pseudo (d : A →ₗ[K] B) :
    ∃ f : B →ₗ[K] A, ∀ y ∈ LinearMap.range d, d (f y) = y := by
  obtain ⟨g,hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨f,hf⟩ := g.exists_extend
  refine ⟨f,fun y hy => ?_⟩
  let w : LinearMap.range d := ⟨y,hy⟩
  have a : f y = g w := LinearMap.congr_fun hf w
  rw [a]
  exact congrArg Subtype.val (LinearMap.congr_fun hg w)

lemma Balance.weaken {d : A →ₗ[K] B} {i j : ℤ} (h : Balance d i) (le : j ≤ i) :
    Balance d j := by
  obtain ⟨P,Q,hp,mp,fp,hq,mq,fq,e,q,ie,fit,span,hi⟩ := h
  exact ⟨P,Q,hp,mp,fp,hq,mq,fq,e,q,ie,fit,span,le.trans hi⟩

lemma Balance.nonzero {d : A →ₗ[K] B} {i : ℤ} (h : Balance d i) (pos : 0 < i) :
    ∃ x, x ≠ 0 ∧ d x = 0 := by
  obtain ⟨P,Q,hp,mp,fp,hq,mq,fq,e,q,ie,fit,span,hi⟩ := h
  obtain ⟨f,hf⟩ := pseudo q
  let T := f.comp (d.comp e)
  have bad : ¬Injective T := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    omega
  obtain ⟨v,w,same,diff⟩ := Function.not_injective_iff.mp bad
  refine ⟨e v - e w,sub_ne_zero.mpr (fun h => diff (ie h)),?_⟩
  rw [map_sub,sub_eq_zero,← hf _ (fit v),← hf _ (fit w)]
  exact congrArg q same

lemma finite_start (d : A →ₗ[K] B)
    (fin : FiniteDimensional K (B ⧸ LinearMap.range d)) :
    Balance d (-(finrank K (B ⧸ LinearMap.range d) : ℤ)) := by
  let π := (LinearMap.range d).mkQ
  have onto : Surjective π := Submodule.mkQ_surjective _
  obtain ⟨f,hf⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  refine ⟨↥(⊥ : Submodule K A),B ⧸ LinearMap.range d,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,fin,(⊥ : Submodule K A).subtype,f,
    Subtype.val_injective,?_,?_,?_⟩
  · intro v
    change d v.val ∈ _
    rw [show v.val = (0:A) from v.property,map_zero]
    exact Submodule.zero_mem _
  · intro b
    have h : b - f (π b) ∈ LinearMap.range d := by
      have ker : LinearMap.ker π = LinearMap.range d := Submodule.ker_mkQ _
      apply (le_of_eq ker)
      apply LinearMap.mem_ker.mpr
      rw [map_sub,show π (f (π b)) = π b from LinearMap.congr_fun hf (π b),sub_self]
    obtain ⟨a,ha⟩ := h
    exact ⟨a,π b,by rw [ha,sub_add_cancel]⟩
  · omega

lemma point_start (d : A →ₗ[K] B) (onto : Surjective d) (sec : ∃ x, x ≠ 0 ∧ d x = 0) :
    Balance d 1 := by
  obtain ⟨x,hx,ex⟩ := sec
  let e : K →ₗ[K] A := LinearMap.toSpanSingleton K A x
  refine ⟨K, Fin 0 → K,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,e,0,?_,?_,?_,?_⟩
  · intro a b h
    change a • x = b • x at h
    exact smul_left_injective K hx h
  · intro v
    change d (v • x) ∈ _
    rw [map_smul,ex,smul_zero]
    exact Submodule.zero_mem _
  · intro b
    obtain ⟨a,rfl⟩ := onto b
    exact ⟨a,0,by simp⟩
  · simp

/-- One restriction suffices. No surjectivity on one-cocycles is used.
Only divisible cocycles with zero restriction need an antecedent. -/
theorem one_cut {i j : ℤ} {d : A →ₗ[K] B} {δ : C →ₗ[K] D}
    (d' : A' →ₗ[K] B') (t : A →ₗ[K] A') (u : B →ₗ[K] B')
    (r : A' →ₗ[K] C) (s : B' →ₗ[K] D)
    (tin : Injective t) (mul : ∀ a, d' (t a) = u (d a)) (zero : ∀ a, r (t a) = 0)
    (res : ∀ x, s (d' x) = δ (r x))
    (lift : Surjective r) (divide : ∀ b, s b = 0 → ∃ z, u z = b)
    (h : Balance d i) (g : Balance δ j) : Balance d' (i+j) := by
  obtain ⟨P,Q,hp,mp,fp,hq,mq,fq,e,q,ie,fit,span,hi⟩ := h
  obtain ⟨V,W,hv,mv,fv,hw,mw,fw,f,w,jf,live,all,hj⟩ := g
  obtain ⟨l,hl⟩ := pseudo s
  let q' : Q × W →ₗ[K] B' := (u.comp q).coprod (l.comp w)
  have ev (y z) : q' (y,z) = u (q y) + l (w z) := rfl
  have correct (b : B') (z : W) (hz : s b = w z) :
      ∃ a y, b = d' (t a) + q' (y,z) := by
    have ok : s (b - l (w z)) = 0 := by
      rw [map_sub,hl _ ⟨b,hz⟩,hz,sub_self]
    obtain ⟨v,eq⟩ := divide _ ok
    obtain ⟨a,y,rfl⟩ := span v
    refine ⟨a,y,?_⟩
    rw [mul,ev,← add_assoc,← map_add,eq,sub_add_cancel]
  let S := (LinearMap.range q').comap d'
  let R := r.comp S.subtype
  have hit (v) : f v ∈ LinearMap.range R := by
    obtain ⟨x,hx⟩ := lift (f v)
    obtain ⟨z,hz⟩ := live v
    obtain ⟨a,y,eq⟩ := correct (d' x) z (by rw [res,hx,hz])
    have m : x - t a ∈ S := by
      change d' (x - t a) ∈ LinearMap.range q'
      exact ⟨(y,z),by rw [map_sub,eq]; abel⟩
    exact ⟨⟨x - t a,m⟩,show r (x - t a) = f v by rw [map_sub,zero,sub_zero,hx]⟩
  obtain ⟨k,hk⟩ := pseudo R
  let g' := S.subtype.comp (k.comp f)
  have hg (v) : r (g' v) = f v := hk _ (hit v)
  let e' : P × V →ₗ[K] A' := (t.comp e).coprod g'
  refine ⟨P × V,Q × W,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,e',q',?_,?_,?_,?_⟩
  · rintro ⟨x,v⟩ ⟨y,w'⟩ heq
    change t (e x) + g' v = t (e y) + g' w' at heq
    have a := congrArg r heq
    rw [map_add,map_add,zero,zero,zero_add,zero_add,hg,hg] at a
    have b := jf a
    subst w'
    exact Prod.ext (ie (tin (add_right_cancel heq))) rfl
  · rintro ⟨x,v⟩
    change d' (t (e x) + g' v) ∈ LinearMap.range q'
    rw [map_add,mul]
    apply Submodule.add_mem
    · obtain ⟨y,hy⟩ := fit x
      exact ⟨(y,0),by rw [ev,hy,map_zero,map_zero,add_zero]⟩
    · exact (k (f v)).property
  · intro b
    obtain ⟨c,z,hz⟩ := all (s b)
    obtain ⟨x,hx⟩ := lift c
    obtain ⟨a,y,eq⟩ := correct (b - d' x) z (by rw [map_sub,res,hx,← hz];abel)
    exact ⟨x+t a,(y,z),by rw [map_add,add_assoc,← eq];abel⟩
  · rw [Module.finrank_prod,Module.finrank_prod]
    omega

/-- One success at each sufficiently late child degree overcomes
any fixed finite initial deficit on the parent. -/
theorem growth (I : ℕ → ℕ → ℤ → Prop) (d : ℕ)
    (base : ∀ m, I 0 m 1)
    (init : ∀ h < d, ∃ i, I (h+1) 0 i)
    (step : ∀ h < d, ∀ m i j, I (h+1) m i → I h (m+1) j → I (h+1) (m+1) (i+j)) :
    ∃ M, ∀ m ≥ M, ∃ i > (0:ℤ), I d m i := by
  induction d with
  | zero => exact ⟨0,fun m _ => ⟨1,by decide,base m⟩⟩
  | succ d ih =>
    have early (h : ℕ) (hd : h ≤ d+1) : ∀ m, ∃ i, I h m i := by
      induction h with
      | zero => exact fun m => ⟨1,base m⟩
      | succ h ih' =>
        have hh : h < d+1 := hd
        intro m
        induction m with
        | zero => exact init h hh
        | succ m hm =>
          obtain ⟨i,hi⟩ := hm
          obtain ⟨j,hj⟩ := ih' (by omega) (m+1)
          exact ⟨i+j,step h hh m i j hi hj⟩
    obtain ⟨M,good⟩ := ih (fun h l => init h (by omega)) (fun h l => step h (by omega))
    obtain ⟨a,ha⟩ := early (d+1) le_rfl M
    have tail (s : ℕ) : ∃ z : ℤ, a + s ≤ z ∧ I (d+1) (M+s) z := by
      induction s with
      | zero => exact ⟨a,by simp,ha⟩
      | succ s hs =>
        obtain ⟨i,hi,ii⟩ := hs
        obtain ⟨j,hj,jj⟩ := good (M+s+1) (by omega)
        exact ⟨i+j,by omega,step d (Nat.lt_succ_self _) _ _ _ ii jj⟩
    refine ⟨M+(-a).toNat+1,?_⟩
    intro m hm
    obtain ⟨z,hz,mem⟩ := tail (m-M)
    rw [show M+(m-M) = m by omega] at mem
    exact ⟨z,by omega,mem⟩

/-- A short list of algebraic relations checked in a chosen trivialization.
No simultaneous choice over a linear system is required. -/
structure Cut (d : A →ₗ[K] B) (d' : A' →ₗ[K] B') (δ : C →ₗ[K] D) where
  t : A →ₗ[K] A'
  u : B →ₗ[K] B'
  r : A' →ₗ[K] C
  s : B' →ₗ[K] D
  tin : Injective t
  mul : ∀ a, d' (t a) = u (d a)
  zero : ∀ a, r (t a) = 0
  res : ∀ x, s (d' x) = δ (r x)
  lift : Surjective r
  divide : ∀ b, s b = 0 → ∃ z, u z = b

/-- Finiteness only at the initial twist, one flag, and exact local lifting
and division imply sections at every sufficiently large twist. -/
theorem sections (a b : ℕ → ℕ → Type)
    [∀ h m, AddCommGroup (a h m)] [∀ h m, Module K (a h m)]
    [∀ h m, AddCommGroup (b h m)] [∀ h m, Module K (b h m)]
    (D : ∀ h m, a h m →ₗ[K] b h m) (d : ℕ)
    (point : ∀ m, Surjective (D 0 m) ∧ ∃ x, x ≠ 0 ∧ D 0 m x = 0)
    (fin : ∀ h < d, FiniteDimensional K (b (h+1) 0 ⧸ LinearMap.range (D (h+1) 0)))
    (flag : ∀ h < d, ∀ m, Nonempty
      (Cut (D (h+1) m) (D (h+1) (m+1)) (D h (m+1)))) :
    ∃ M, ∀ m ≥ M, ∃ x, x ≠ 0 ∧ D d m x = 0 := by
  have base (m : ℕ) := point_start _ (point m).1 (point m).2
  have start (h : ℕ) (hh : h < d) : ∃ i, Balance (D (h+1) 0) i :=
    ⟨_,finite_start _ (fin h hh)⟩
  have add (h : ℕ) (hh : h < d) (m : ℕ) (i j : ℤ)
      (x : Balance (D (h+1) m) i) (y : Balance (D h (m+1)) j) :
      Balance (D (h+1) (m+1)) (i+j) := by
    obtain ⟨c⟩ := flag h hh m
    exact one_cut _ c.t c.u c.r c.s c.tin c.mul c.zero c.res c.lift c.divide x y
  obtain ⟨M,good⟩ := growth (fun h m => Balance (D h m)) d base start add
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨i,pos,g⟩ := good m hm
  exact g.nonzero pos

end
end SingleFlag

end

section

/-! One fixed cover and the Cech complex of local sections.
One fiber coordinate at each point is used to take differences.
The holomorphy test is expressed in local trivializations later. -/
namespace FlagCech
noncomputable section
open Set Function SingleFlag
variable {P I : Type}

abbrev LocalSpace (P : Type) := Set P → Submodule ℂ (P → ℂ)

def Restricts (O : LocalSpace P) : Prop :=
  ∀ ⦃s t : Set P⦄, s ⊆ t → ∀ ⦃f g : P → ℂ⦄, f ∈ O t → EqOn g f s → g ∈ O s

variable {O O' H : LocalSpace P} {U : I → Set P} {Z : Set P}

lemma Restricts.on {s t : Set P} (ho : Restricts O) (st : s ⊆ t)
    {f : P → ℂ} (hf : f ∈ O t) : f ∈ O s := ho st hf (fun _ _ => rfl)

def A (O : LocalSpace P) (U : I → Set P) : Submodule ℂ (I → P → ℂ) where
  carrier := {a | (∀ i, a i ∈ O (U i)) ∧ ∀ i x, x ∉ U i → a i x = 0}
  zero_mem' := ⟨fun i => (O _).zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha,sa⟩ ⟨hb,sb⟩
    exact ⟨fun i => (O _).add_mem (ha i) (hb i),
      fun i x hx => by simp only [Pi.add_apply,sa i x hx,sb i x hx,add_zero]⟩
  smul_mem' := by
    rintro c a ⟨ha,sa⟩
    exact ⟨fun i => (O _).smul_mem c (ha i),
      fun i x hx => by simp only [Pi.smul_apply,sa i x hx,smul_zero]⟩

def B (O : LocalSpace P) (U : I → Set P) : Submodule ℂ (I → I → P → ℂ) where
  carrier := {b | (∀ i j, b i j ∈ O (U i ∩ U j)) ∧
    (∀ i j x, x ∉ U i ∩ U j → b i j x = 0) ∧
    ∀ i j k x, x ∈ U i ∩ U j ∩ U k → b i j x + b j k x = b i k x}
  zero_mem' := ⟨fun _ _ => (O _).zero_mem,fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => zero_add _⟩
  add_mem' := by
    rintro a b ⟨ha,sa,ca⟩ ⟨hb,sb,cb⟩
    refine ⟨fun i j => (O _).add_mem (ha i j) (hb i j),
      fun i j x hx => by simp only [Pi.add_apply,sa i j x hx,sb i j x hx,add_zero],?_⟩
    intro i j k x hx
    simp only [Pi.add_apply]
    rw [add_add_add_comm,ca i j k x hx,cb i j k x hx]
  smul_mem' := by
    rintro c a ⟨ha,sa,ca⟩
    refine ⟨fun i j => (O _).smul_mem c (ha i j),
      fun i j x hx => by simp only [Pi.smul_apply,sa i j x hx,smul_zero],?_⟩
    intro i j k x hx
    simp only [Pi.smul_apply,← smul_add,ca i j k x hx]

def diff (ho : Restricts O) (U : I → Set P) :
    ↥(A O U) →ₗ[ℂ] ↥(B O U) where
  toFun a := ⟨fun i j => (U i ∩ U j).indicator (a.val j - a.val i), by
    refine ⟨?_,fun _ _ _ hx => indicator_of_notMem hx _,?_⟩
    · intro i j
      apply ho (Subset.refl _) ((O _).sub_mem
        (ho.on inter_subset_right (a.property.1 j))
        (ho.on inter_subset_left (a.property.1 i)))
      exact fun _ hx => indicator_of_mem hx _
    · intro i j k x hx
      dsimp only
      rw [indicator_of_mem hx.1,indicator_of_mem (show x ∈ U j ∩ U k from ⟨hx.1.2,hx.2⟩),
        indicator_of_mem (show x ∈ U i ∩ U k from ⟨hx.1.1,hx.2⟩)]
      simp only [Pi.sub_apply]
      abel⟩
  map_add' a b := by
    apply Subtype.ext
    funext i j x
    change (U i ∩ U j).indicator ((a.val j + b.val j) - (a.val i + b.val i)) x =
      (U i ∩ U j).indicator (a.val j - a.val i) x +
        (U i ∩ U j).indicator (b.val j - b.val i) x
    rw [add_sub_add_comm]
    by_cases hx : x ∈ U i ∩ U j
    · simp only [indicator_of_mem hx,Pi.add_apply]
    · simp only [indicator_of_notMem hx,add_zero]
  map_smul' c a := by
    apply Subtype.ext
    funext i j x
    change (U i ∩ U j).indicator (c • a.val j - c • a.val i) x =
      c • (U i ∩ U j).indicator (a.val j - a.val i) x
    rw [← smul_sub]
    by_cases hx : x ∈ U i ∩ U j
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,smul_zero]

lemma diff_apply (ho : Restricts O) (a : A O U) {i j : I} {x : P}
    (hx : x ∈ U i ∩ U j) :
    (diff ho U a).val i j x = a.val j x - a.val i x :=
  indicator_of_mem hx _

lemma extA {a b : A O U} (eq : ∀ i x, x ∈ U i → a.val i x = b.val i x) : a = b := by
  apply Subtype.ext
  funext i x
  by_cases h : x ∈ U i
  · exact eq i x h
  · rw [a.property.2 i x h,b.property.2 i x h]

lemma extB {a b : B O U} (eq : ∀ i j x, x ∈ U i ∩ U j → a.val i j x = b.val i j x) :
    a = b := by
  apply Subtype.ext
  funext i j x
  by_cases h : x ∈ U i ∩ U j
  · exact eq i j x h
  · rw [a.property.2.1 i j x h,b.property.2.1 i j x h]

lemma solution (ho : Restricts O) {b : B O U} (a : I → P → ℂ)
    (ha : ∀ i, a i ∈ O (U i))
    (eq : ∀ i j x, x ∈ U i ∩ U j → a j x - a i x = b.val i j x) :
    ∃ v, diff ho U v = b := by
  let v : A O U := ⟨fun i => (U i).indicator (a i),
    fun i => ho (Subset.refl _) (ha i) (fun _ h => indicator_of_mem h _),
    fun _ _ h => indicator_of_notMem h _⟩
  refine ⟨v,extB ?_⟩
  intro i j x hx
  rw [diff_apply ho _ hx]
  change (U j).indicator (a j) x - (U i).indicator (a i) x = _
  rw [indicator_of_mem hx.1,indicator_of_mem hx.2,eq _ _ _ hx]

lemma glue (ho : Restricts O) (a : A O U) (nz : a ≠ 0) (cl : diff ho U a = 0) :
    ∃ f : P → ℂ, (∀ i, f ∈ O (U i)) ∧ ∃ i x, x ∈ U i ∧ f x ≠ 0 := by
  classical
  have witness : ∃ i x, x ∈ U i ∧ a.val i x ≠ 0 := by
    by_contra! zero
    exact nz (extA zero)
  obtain ⟨i,x,hx,ne⟩ := witness
  have lab (y : P) : ∃ j, (∃ k, y ∈ U k) → y ∈ U j := by
    by_cases h : ∃ k, y ∈ U k
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨i,fun w => False.elim (h w)⟩
  choose l hl using lab
  let f (t : P) := a.val (l t) t
  have same (j : I) : EqOn f (a.val j) (U j) := by
    intro t ht
    apply sub_eq_zero.mp
    change a.val (l t) t - a.val j t = 0
    rw [← diff_apply ho a (show t ∈ U j ∩ U (l t) from ⟨ht,hl t ⟨j,ht⟩⟩),cl]
    rfl
  exact ⟨f,fun j => ho (Subset.refl _) (a.property.1 j) (same j),
    i,x,hx,fun e => ne ((same i hx).symm.trans e)⟩

lemma point (ho : Restricts O) (nl : ∃ i, (U i).Nonempty)
    (all : ∀ i f, f ∈ O (U i)) :
    Surjective (diff ho U) ∧ ∃ x, x ≠ 0 ∧ diff ho U x = 0 := by
  classical
  obtain ⟨i,x,hx⟩ := nl
  constructor
  · intro b
    have lab (y : P) : ∃ j, (∃ k, y ∈ U k) → y ∈ U j := by
      by_cases h : ∃ k, y ∈ U k
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      · exact ⟨i,fun w => False.elim (h w)⟩
    choose l hl using lab
    refine solution ho (fun j t => b.val (l t) j t) (fun j => all j _) ?_
    intro j k t ht
    have eq := b.property.2.2 (l t) j k t ⟨⟨hl t ⟨j,ht.1⟩,ht.1⟩,ht.2⟩
    rw [← eq,add_sub_cancel_left]
  · let a : A O U := ⟨fun j => (U j).indicator (fun _ => 1),
      fun j => all j _,fun _ _ h => indicator_of_notMem h _⟩
    have ev (j t) (h : t ∈ U j) : a.val j t = 1 := indicator_of_mem h (fun _ => (1:ℂ))
    refine ⟨a,?_,extB ?_⟩
    · intro eq
      have h := ev i x hx
      rw [eq] at h
      exact zero_ne_one h
    · intro j k t h
      rw [diff_apply ho _ h,ev j t h.1,ev k t h.2,sub_self]
      rfl

/-- A restriction together with a change of fiber coordinates. -/
structure Along (O H : LocalSpace P) (U V : I → Set P) (w : P → ℂ) : Prop where
  into : ∀ i, V i ⊆ U i
  a : ∀ i f, f ∈ O (U i) → (fun x => w x * f x) ∈ H (V i)
  b : ∀ i j f, f ∈ O (U i ∩ U j) → (fun x => w x * f x) ∈ H (V i ∩ V j)

namespace Along
variable {V : I → Set P} {w : P → ℂ}
    (g : Along O H U V w) (hh : Restricts H)

def mapA : ↥(A O U) →ₗ[ℂ] ↥(A H V) where
  toFun a := ⟨fun i => (V i).indicator (fun x => w x * a.val i x),
    fun i => hh (Subset.refl _) (g.a i _ (a.property.1 i)) (fun _ h => indicator_of_mem h _),
    fun _ _ h => indicator_of_notMem h _⟩
  map_add' a b := by
    apply extA
    intro i x h
    change (V i).indicator (fun y => w y * (a.val i y + b.val i y)) x =
      (V i).indicator (fun y => w y * a.val i y) x + (V i).indicator (fun y => w y * b.val i y) x
    simp only [indicator_of_mem h,mul_add]
  map_smul' c a := by
    apply extA
    intro i x h
    change (V i).indicator (fun y => w y * (c * a.val i y)) x =
      c * (V i).indicator (fun y => w y * a.val i y) x
    simp only [indicator_of_mem h,mul_left_comm (w x) c]

def mapB : ↥(B O U) →ₗ[ℂ] ↥(B H V) where
  toFun b := ⟨fun i j => (V i ∩ V j).indicator (fun x => w x * b.val i j x),
    fun i j => hh (Subset.refl _) (g.b i j _ (b.property.1 i j)) (fun _ h => indicator_of_mem h _),
    fun _ _ _ h => indicator_of_notMem h _,by
      intro i j k x h
      dsimp only
      rw [indicator_of_mem h.1,indicator_of_mem (show x ∈ V j ∩ V k from ⟨h.1.2,h.2⟩),
        indicator_of_mem (show x ∈ V i ∩ V k from ⟨h.1.1,h.2⟩),← mul_add,
        b.property.2.2 i j k x ⟨⟨g.into i h.1.1,g.into j h.1.2⟩,g.into k h.2⟩]⟩
  map_add' a b := by
    apply extB
    intro i j x h
    change (V i ∩ V j).indicator (fun y => w y * (a.val i j y + b.val i j y)) x =
      (V i ∩ V j).indicator (fun y => w y * a.val i j y) x +
        (V i ∩ V j).indicator (fun y => w y * b.val i j y) x
    simp only [indicator_of_mem h,mul_add]
  map_smul' c a := by
    apply extB
    intro i j x h
    change (V i ∩ V j).indicator (fun y => w y * (c * a.val i j y)) x =
      c * (V i ∩ V j).indicator (fun y => w y * a.val i j y) x
    simp only [indicator_of_mem h,mul_left_comm (w x) c]

lemma a_apply (a : A O U) {i : I} {x : P} (h : x ∈ V i) :
    (g.mapA hh a).val i x = w x * a.val i x := indicator_of_mem h (fun y => w y * a.val i y)

lemma b_apply (b : B O U) {i j : I} {x : P} (h : x ∈ V i ∩ V j) :
    (g.mapB hh b).val i j x = w x * b.val i j x := indicator_of_mem h (fun y => w y * b.val i j y)

lemma commute (ho : Restricts O) (a : A O U) :
    diff hh V (g.mapA hh a) = g.mapB hh (diff ho U a) := by
  apply extB
  intro i j x h
  rw [diff_apply hh _ h,g.a_apply hh _ h.2,g.a_apply hh _ h.1,g.b_apply hh _ h,
    diff_apply ho _ (show x ∈ U i ∩ U j from ⟨g.into i h.1,g.into j h.2⟩),mul_sub]
end Along

/-- The local hypotheses on one inclusion of slices. Cancellation is
only required on the triple overlaps of the coarser level. -/
structure Slice (O O' H : LocalSpace P) (U V : I → Set P) (w : P → ℂ) : Prop where
  mult : Along O O' U U w
  rest : Along O' H U V (fun _ => 1)
  van : ∀ i x, x ∈ V i → w x = 0
  extend : ∀ i f, f ∈ H (V i) → ∃ g ∈ O' (U i), EqOn g f (V i)
  divide : ∀ i j f, f ∈ O' (U i ∩ U j) → (∀ x ∈ V i ∩ V j, f x = 0) →
    ∃ g ∈ O (U i ∩ U j), ∀ x ∈ U i ∩ U j, w x * g x = f x
  cancel : ∀ i j k f, f ∈ O (U i ∩ U j ∩ U k) →
    (∀ x ∈ U i ∩ U j ∩ U k, w x * f x = 0) → ∀ x ∈ U i ∩ U j ∩ U k, f x = 0

namespace Slice
variable {V : I → Set P} {w : P → ℂ}
    (g : Slice O O' H U V w) (ho : Restricts O) (ho' : Restricts O') (hh : Restricts H)

lemma inject (g : Slice O O' H U V w) (ho : Restricts O) (ho' : Restricts O') :
    Injective (g.mult.mapA ho') := by
  intro a b e
  apply extA
  intro i x hx
  have eq (t) (ht : t ∈ U i) : w t * (a.val i - b.val i) t = 0 := by
    have q := congrArg (fun v : A O' U => v.val i t) e
    rw [g.mult.a_apply ho' _ ht,g.mult.a_apply ho' _ ht] at q
    rw [Pi.sub_apply,mul_sub,q,sub_self]
  exact sub_eq_zero.mp (g.cancel i i i (a.val i - b.val i)
    (ho.on (fun _ h => h.2) ((O _).sub_mem (a.property.1 i) (b.property.1 i)))
    (fun t ht => eq t ht.2) x ⟨⟨hx,hx⟩,hx⟩)

include ho' in
lemma lift : Surjective (g.rest.mapA hh) := by
  intro a
  choose v hv ev using fun i => g.extend i _ (a.property.1 i)
  let y : A O' U := ⟨fun i => (U i).indicator (v i),
    fun i => ho' (Subset.refl _) (hv i) (fun _ h => indicator_of_mem h _),
    fun _ _ h => indicator_of_notMem h _⟩
  refine ⟨y,extA ?_⟩
  intro i x hx
  rw [g.rest.a_apply hh _ hx,one_mul]
  exact (indicator_of_mem (g.rest.into i hx) (v i)).trans (ev i hx)

include ho in
lemma divide_cocycle {b : B O' U} (eq : g.rest.mapB hh b = 0) :
    ∃ a, g.mult.mapB ho' a = b := by
  have hz (i j) (x : P) (hx : x ∈ V i ∩ V j) : b.val i j x = 0 := by
    have e := g.rest.b_apply hh b hx
    rw [eq,one_mul] at e
    exact e.symm
  choose a ha ea using fun i j => g.divide i j _ (b.property.1 i j) (hz i j)
  have coc (i j k x) (h : x ∈ U i ∩ U j ∩ U k) : a i j x + a j k x = a i k x := by
    let s := U i ∩ U j ∩ U k
    let f := a i j + a j k - a i k
    have mem : f ∈ O s := (O s).sub_mem ((O s).add_mem
      (ho.on inter_subset_left (ha i j))
      (ho.on (t:=U j ∩ U k) (fun _ r => ⟨r.1.2,r.2⟩) (ha j k)))
      (ho.on (t:=U i ∩ U k) (fun _ r => ⟨r.1.1,r.2⟩) (ha i k))
    have z (t : P) (r : t ∈ s) : w t * f t = 0 := by
      simp only [f,Pi.sub_apply,Pi.add_apply,mul_sub,mul_add,
        ea i j t r.1,ea j k t ⟨r.1.2,r.2⟩,ea i k t ⟨r.1.1,r.2⟩,b.property.2.2 i j k t r,sub_self]
    exact sub_eq_zero.mp (g.cancel i j k f mem z x h)
  let y : B O U := ⟨fun i j => (U i ∩ U j).indicator (a i j),
    fun i j => ho (Subset.refl _) (ha i j) (fun _ h => indicator_of_mem h _),
    fun _ _ _ h => indicator_of_notMem h _,by
      intro i j k x h
      dsimp only
      rw [indicator_of_mem h.1,indicator_of_mem (show x ∈ U j ∩ U k from ⟨h.1.2,h.2⟩),
        indicator_of_mem (show x ∈ U i ∩ U k from ⟨h.1.1,h.2⟩),coc i j k x h]⟩
  refine ⟨y,extB ?_⟩
  intro i j x hx
  rw [g.mult.b_apply ho' _ hx]
  change w x * (U i ∩ U j).indicator (a i j) x = _
  rw [indicator_of_mem hx,ea i j x hx]

include g in
theorem cut : Nonempty (Cut (diff ho U) (diff ho' U) (diff hh V)) := by
  refine ⟨g.mult.mapA ho',g.mult.mapB ho',g.rest.mapA hh,g.rest.mapB hh,
    g.inject ho ho',g.mult.commute ho' ho,?_,fun a => (g.rest.commute hh ho' a).symm,
    g.lift ho' hh,fun _ e => g.divide_cocycle ho ho' hh e⟩
  intro a
  apply extA
  intro i x hx
  rw [g.rest.a_apply hh _ hx,g.mult.a_apply ho' _ (g.rest.into i hx),g.van i x hx,
    zero_mul,one_mul]
  rfl

end Slice

/-- A single flag with finitely many initial Cech obstructions. -/
theorem by_flag (d : ℕ) (O : ℕ → ℕ → LocalSpace P) (U : ℕ → I → Set P)
    (ho : ∀ h m, Restricts (O h m)) (nl : ∃ i, (U 0 i).Nonempty)
    (pt : ∀ m i f, f ∈ O 0 m (U 0 i))
    (start : ∀ h < d, FiniteDimensional ℂ
      (↥(B (O (h+1) 0) (U (h+1))) ⧸ LinearMap.range (diff (ho (h+1) 0) (U (h+1)))))
    (slices : ∀ h < d, ∀ m, ∃ w, Slice (O (h+1) m) (O (h+1) (m+1)) (O h (m+1))
      (U (h+1)) (U h) w) :
    ∃ M, ∀ m ≥ M, ∃ f : P → ℂ, (∀ i, f ∈ O d m (U d i)) ∧ ∃ i x, x ∈ U d i ∧ f x ≠ 0 := by
  have flag (h) (hh : h < d) (m) := (slices h hh m).choose_spec.cut
    (ho (h+1) m) (ho (h+1) (m+1)) (ho h (m+1))
  obtain ⟨M,hit⟩ := sections
    (fun h m => ↥(A (O h m) (U h))) (fun h m => ↥(B (O h m) (U h)))
    (fun h m => diff (ho h m) (U h)) d
    (fun m => point (ho 0 m) nl (pt m)) start flag
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨a,nz,cl⟩ := hit m hm
  exact glue (ho d m) a nz cl

end
end FlagCech

end

section

/-!
# Sections in discontinuously chosen fiber coordinates

All derivatives are tested after returning to an actual holomorphic
trivialization. The choice of two labels need not itself be continuous.
-/
namespace FlagCech
open OMA.S_wp_hodge_conjecture DenseProjection
open Set Function Filter
open scoped Topology
noncomputable section
variable {n d r : ℕ} {I : Type}
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ

structure Bundle (n d r : ℕ) where
  X : Set (HSpace n)
  U : Fin r → Set (HSpace n)
  g : Fin r → Fin r → HSpace n → ℂ
  smooth : SmoothProj n d X
  op : ∀ i, IsOpen (U i)
  cov : X ⊆ ⋃ i, U i
  cont : ∀ i j, ContinuousOn (g i j) (X ∩ U i ∩ U j)
  nz : ∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0
  hol : ∀ i j (V : Set (HChartSpace d)) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y
  coc : ∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b, g i j x * g j b x = g i b x

structure Frame (D : Bundle n d r) where
  i : HSpace n → Fin r
  b : HSpace n → Fin (n+1)
  mem : ∀ x ∈ D.X, x ∈ D.U (i x)
  coord : ∀ z, z ≠ 0 → projPt z ∈ D.X → z (b (projPt z)) ≠ 0

namespace Bundle
variable (D : Bundle n d r)

lemma representative (x) (hx : x ∈ D.X) :
    ∃ z : Vec n, z ≠ 0 ∧ projPt z = x := by
  obtain ⟨A,_,e⟩ := D.smooth.1
  obtain ⟨z,zn,rep,_⟩ := (e x).mp hx
  exact ⟨z,zn,rep⟩

lemma exists_frame : Nonempty (Frame D) := by
  classical
  obtain ⟨x0,h0⟩ := D.smooth.2.1.nonempty
  have pick (x) : ∃ i, x ∈ D.X → x ∈ D.U i := by
    by_cases h : x ∈ D.X
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cov h)
      exact ⟨i,fun _ => hi⟩
    · obtain ⟨i,_⟩ := mem_iUnion.mp (D.cov h0)
      exact ⟨i,fun a => False.elim (h a)⟩
  choose i hi using pick
  have col (x : HSpace n) : ∃ b : Fin (n+1), x ∈ D.X → x (b,b) ≠ 0 := by
    by_cases h : x ∈ D.X
    · obtain ⟨z,zn,rfl⟩ := D.representative x h
      obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
        by_contra! q
        exact zn (funext q)
      exact ⟨j,fun _ => div_ne_zero (mul_ne_zero hj (star_ne_zero.mpr hj)) (normSum_ne_zero' zn)⟩
    · exact ⟨0,fun a => False.elim (h a)⟩
  choose b hb using col
  refine ⟨i,b,hi,fun z zn hx hz => hb (projPt z) hx ?_⟩
  simp only [projPt,hz,zero_mul,zero_div]

end Bundle

namespace Frame
variable {D : Bundle n d r} (F : Frame D)

def value (m : ℕ) (f : HSpace n → ℂ) (i : Fin r) (z : Vec n) : ℂ :=
  z (F.b (projPt z)) ^ m * D.g (F.i (projPt z)) i (projPt z) * f (projPt z)

lemma homogeneous (m : ℕ) (f : HSpace n → ℂ) (i : Fin r) (z : Vec n) (a : ℂ) (ha : a ≠ 0) :
    F.value m f i (a • z) = a^m * F.value m f i z := by
  simp only [value,projPt_smul _ ha,Pi.smul_apply,smul_eq_mul,mul_pow,mul_assoc]

lemma transition (m : ℕ) (f : HSpace n → ℂ) (i j : Fin r) (z : Vec n)
    (h : projPt z ∈ D.X ∩ D.U i ∩ D.U j) :
    F.value m f j z = D.g i j (projPt z) * F.value m f i z := by
  have e := D.coc (F.i (projPt z)) i j (projPt z) ⟨⟨⟨h.1.1,F.mem _ h.1.1⟩,h.1.2⟩,h.2⟩
  unfold value
  rw [← e]
  ring

lemma value_ne (m : ℕ) (f : HSpace n → ℂ) (i : Fin r) (z : Vec n)
    (zn : z ≠ 0) (h : projPt z ∈ D.X ∩ D.U i) (nz : f (projPt z) ≠ 0) :
    F.value m f i z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (F.coord z zn h.1))
    (D.nz _ i _ ⟨⟨h.1,F.mem _ h.1⟩,h.2⟩)) nz

def space (m : ℕ) : LocalSpace (HSpace n) := fun S =>
  { carrier := {f | ∀ (i : Fin r) (V : Set (HChartSpace d)) (p : HChartSpace d → Vec n),
      HolLiftInto S V p → ∀ y ∈ V, projPt (p y) ∈ D.U i →
        DifferentiableAt ℂ (fun t => F.value m f i (p t)) y}
    zero_mem' := by
      intro i V p hp y hy hit
      simp only [value,Pi.zero_apply,mul_zero]
      exact differentiableAt_const _
    add_mem' := by
      intro f g hf hg i V p hp y hy hit
      have e : (fun t => F.value m (f+g) i (p t)) =
          (fun t => F.value m f i (p t)) + (fun t => F.value m g i (p t)) := by
        funext t
        simp only [value,Pi.add_apply,mul_add]
      rw [e]
      exact (hf i V p hp y hy hit).add (hg i V p hp y hy hit)
    smul_mem' := by
      intro a f hf i V p hp y hy hit
      have e : (fun t => F.value m (a • f) i (p t)) =
          (fun t => a * F.value m f i (p t)) := by
        funext t
        simp only [value,Pi.smul_apply,smul_eq_mul]
        ring
      rw [e]
      exact (hf i V p hp y hy hit).const_mul a }

theorem restricts (m : ℕ) : Restricts (F.space m) := by
  intro S T st f g hf e i V p hp y hy hit
  have into : HolLiftInto T V p :=
    ⟨hp.1,hp.2.1,fun t ht => ⟨(hp.2.2 t ht).1,st (hp.2.2 t ht).2⟩⟩
  apply (hf i V p into y hy hit).congr_of_eventuallyEq
  filter_upwards [hp.1.mem_nhds hy] with t ht
  simp only [value,e (hp.2.2 t ht).2]

lemma point {S : Set (HSpace n)} (m : ℕ) (hs : S.Subsingleton) (f : HSpace n → ℂ) :
    f ∈ F.space m S := by
  intro i V p hp y hy hit
  let x := projPt (p y)
  have hd := (differentiableAt_pi.mp (hp.2.1.differentiableAt (hp.1.mem_nhds hy))) (F.b x)
  apply (((hd.pow m).mul_const (D.g (F.i x) i x)).mul_const (f x)).congr_of_eventuallyEq
  filter_upwards [hp.1.mem_nhds hy] with t ht
  have z : projPt (p t) = x := hs (hp.2.2 t ht).2 (hp.2.2 y hy).2
  simp only [value,z,Pi.pow_apply]

/-- Multiplication by a linear form expressed in the chosen coordinate. -/
def factor (L : Vec n) (x : HSpace n) : ℂ :=
  (∑ i, L i * x (i,F.b x)) / x (F.b x,F.b x)

lemma factor_eval (L z : Vec n) (zn : z ≠ 0) (h : projPt z ∈ D.X) :
    F.factor L (projPt z) * z (F.b (projPt z)) = ∑ i, L i * z i := by
  have co := F.coord z zn h
  let b := F.b (projPt z)
  have cb : z b ≠ 0 := co
  have eq : F.factor L (projPt z) =
      (((∑ i, L i * z i) * star (z b)) / (∑ j, z j * star (z j))) /
      ((z b * star (z b)) / (∑ j, z j * star (z j))) := by
    rw [factor,dot_projPt_col]
    rfl
  rw [eq]
  change _ * z b = _
  have dn := normSum_ne_zero' zn
  have sb := star_ne_zero.mpr cb
  field_simp

lemma raises (L : Vec n) (m : ℕ) {S : Set (HSpace n)} (sx : S ⊆ D.X)
    {f : HSpace n → ℂ} (hf : f ∈ F.space m S) :
    (fun x => F.factor L x * f x) ∈ F.space (m+1) S := by
  intro i V p hp y hy hit
  have dh := differentiableAt_pi.mp (hp.2.1.differentiableAt (hp.1.mem_nhds hy))
  have lin : DifferentiableAt ℂ (fun t => ∑ j, L j * p t j) y := by
    exact DifferentiableAt.fun_sum (fun j _ => (dh j).const_mul _)
  apply (lin.mul (hf i V p hp y hy hit)).congr_of_eventuallyEq
  filter_upwards [hp.1.mem_nhds hy] with t ht
  have eq := F.factor_eval L (p t) (hp.2.2 t ht).1 (sx (hp.2.2 t ht).2)
  simp only [value,Pi.mul_apply,pow_succ]
  rw [← eq]
  ring

lemma along (L : Vec n) (m : ℕ) {U : I → Set (HSpace n)} (sub : ∀ i, U i ⊆ D.X) :
    Along (F.space m) (F.space (m+1)) U U (F.factor L) :=
  ⟨fun _ => Subset.refl _,fun i _ hf => F.raises L m (sub i) hf,
    fun i _ _ hf => F.raises L m (inter_subset_left.trans (sub i)) hf⟩

lemma down (m : ℕ) {U V : I → Set (HSpace n)} (sub : ∀ i, V i ⊆ U i) :
    Along (F.space m) (F.space m) U V (fun _ => 1) := by
  refine ⟨sub,?_,?_⟩
  · intro i f hf
    simpa only [one_mul] using (F.restricts m).on (sub i) hf
  · intro i j f hf
    simpa only [one_mul] using
      (F.restricts m).on (inter_subset_inter (sub i) (sub j)) hf

lemma from_cover (m : ℕ) {W : I → Set (HSpace n)}
    (cov : ∀ x ∈ D.X, ∃ i, ∃ O, IsOpen O ∧ x ∈ O ∧ D.X ∩ O ⊆ W i)
    {f : HSpace n → ℂ} (sec : ∀ i, f ∈ F.space m (W i)) :
    f ∈ F.space m D.X := by
  intro i V p hp y hy hit
  obtain ⟨j,O,op,yo,sub⟩ := cov _ (hp.2.2 y hy).2
  have c : ContinuousAt (fun t => projPt (p t)) y :=
    (continuousAt_projPt (hp.2.2 y hy).1).comp
      (hp.2.1.differentiableAt (hp.1.mem_nhds hy)).continuousAt
  obtain ⟨B,bv,bo,yb⟩ := mem_nhds_iff.mp
    (inter_mem (hp.1.mem_nhds hy) (c.preimage_mem_nhds (op.mem_nhds yo)))
  have good : HolLiftInto (W j) B p :=
    ⟨bo,hp.2.1.mono (fun _ h => (bv h).1),fun t ht =>
      ⟨(hp.2.2 t (bv ht).1).1,sub ⟨(hp.2.2 t (bv ht).1).2,(bv ht).2⟩⟩⟩
  exact sec j i B p good y yb hit

/-- All remaining local facts on one cover. The weak formulation
allows empty sets at any level. -/
structure LocalFlag (F : Frame D) (I : Type) where
  W : ℕ → I → Set (HSpace n)
  L : ℕ → Vec n
  sub : ∀ h ≤ d, ∀ i, W h i ⊆ D.X
  top : ∀ x ∈ D.X, ∃ i, ∃ O, IsOpen O ∧ x ∈ O ∧ D.X ∩ O ⊆ W d i
  point : ∀ i, (W 0 i).Subsingleton
  nl : ∃ i, (W 0 i).Nonempty
  down : ∀ h < d, ∀ i, W h i ⊆ W (h+1) i
  van : ∀ h < d, ∀ i x, x ∈ W h i → F.factor (L h) x = 0
  extend : ∀ h < d, ∀ m i f, f ∈ F.space (m+1) (W h i) →
    ∃ g ∈ F.space (m+1) (W (h+1) i), EqOn g f (W h i)
  divide : ∀ h < d, ∀ m i j f, f ∈ F.space (m+1) (W (h+1) i ∩ W (h+1) j) →
    (∀ x ∈ W h i ∩ W h j, f x = 0) →
    ∃ g ∈ F.space m (W (h+1) i ∩ W (h+1) j),
      ∀ x ∈ W (h+1) i ∩ W (h+1) j, F.factor (L h) x * g x = f x
  cancel : ∀ h < d, ∀ m i j k f, f ∈ F.space m (W (h+1) i ∩ W (h+1) j ∩ W (h+1) k) →
    (∀ x ∈ W (h+1) i ∩ W (h+1) j ∩ W (h+1) k, F.factor (L h) x * f x = 0) →
    ∀ x ∈ W (h+1) i ∩ W (h+1) j ∩ W (h+1) k, f x = 0

def FiniteStart (F : Frame D) (G : LocalFlag F I) : Prop :=
  ∀ h < d, FiniteDimensional ℂ
    (↥(B (F.space 0) (G.W (h+1))) ⧸ LinearMap.range (diff (F.restricts 0) (G.W (h+1))))

theorem eventually_has_section (G : LocalFlag F I) (fin : F.FiniteStart G) :
    ∃ M, ∀ m ≥ M, ∃ f ∈ F.space m D.X, ∃ x ∈ D.X, f x ≠ 0 := by
  have local_cut (h) (hh : h < d) (m) :
      Slice (F.space m) (F.space (m+1)) (F.space (m+1))
        (G.W (h+1)) (G.W h) (F.factor (G.L h)) :=
    ⟨F.along _ _ (G.sub (h+1) hh),F.down _ (G.down h hh),
      G.van h hh,G.extend h hh m,G.divide h hh m,G.cancel h hh m⟩
  obtain ⟨M,sec⟩ := by_flag d (fun _ => F.space) G.W (fun _ => F.restricts)
    G.nl (fun m i => F.point m (G.point i)) fin (fun h hh m => ⟨_,local_cut h hh m⟩)
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨f,hf,i,x,hx,ne⟩ := sec m hm
  exact ⟨f,F.from_cover m G.top hf,x,G.sub d le_rfl i hx,ne⟩

/-- Exact type of the registered H3, conditional only on a local
one-flag construction and its initial Cech finiteness. -/
theorem to_target
    (data : ∀ (n k r : ℕ) (D : Bundle n (k+1) r),
      ∃ (F : Frame D) (N : ℕ) (G : LocalFlag F (Fin N)), F.FiniteStart G) :
    DenseProjection.Twisted := by
  intro n k X hx r U g op cov cont nz hol coc
  let T : Bundle n (k+1) r := ⟨X,U,g,hx,op,cov,cont,nz,hol,coc⟩
  obtain ⟨F,N,G,fin⟩ := data n k r T
  obtain ⟨M,sec⟩ := F.eventually_has_section G fin
  obtain ⟨f,hf,x,xX,ne⟩ := sec M le_rfl
  obtain ⟨z,zn,zx⟩ := T.representative x xX
  obtain ⟨i,hi⟩ := mem_iUnion.mp (T.cov xX)
  refine ⟨M,F.value M f,fun j w _ _ => F.homogeneous M f j w,hf,
    fun j l w _ h => F.transition M f j l w h,i,z,zn,?_,?_⟩
  · rw [zx]
    exact ⟨xX,hi⟩
  · exact F.value_ne M f i z zn (zx.symm ▸ (show x ∈ T.X ∩ T.U i from ⟨xX,hi⟩))
      (by rw [zx];exact ne)

end Frame
end
end FlagCech

end

section

/-
The following complex regularity theorem is taken from my proof of
wp-hodge-conjecture.R2.H1.R2.H2.R1.H2 in the same batch.
-/

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}
lemma line_shift (v : E) (hv : ‖v‖ ≤ 1) {t : ℂ}
    (ht : t ∈ closedBall (0:ℂ) r) : x + t • v ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
  rw [mem_closedBall,dist_zero_right] at ht
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans ht

lemma line_deriv (v : E) (t : ℂ)
    (h : DifferentiableAt ℂ f (x + t • v)) :
    HasDerivAt (fun z : ℂ => f (x + z • v)) (fderiv ℂ f (x + t • v) v) t := by
  have a : HasDerivAt (fun z : ℂ => x + z • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt t a

lemma cauchy_apply (pr : 0 < r)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    (v : E) (hv : ‖v‖ ≤ 1) : ‖fderiv ℂ f x v‖ ≤ M/r := by
  let g := fun t : ℂ => f (x + t • v)
  have dg (t : ℂ) (ht : t ∈ closedBall (0:ℂ) r) : DifferentiableAt ℂ g t :=
    (line_deriv v t (df _ (line_shift v hv ht))).differentiableAt
  have de : deriv g 0 = fderiv ℂ f x v := by
    have e := (line_deriv v 0 (df _ (line_shift v hv (mem_closedBall_self pr.le)))).deriv
    exact e.trans (by rw [zero_smul,add_zero])
  rw [← de]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr ⟨?_,?_⟩ ?_
  · exact fun t ht => (dg t (ball_subset_closedBall ht)).differentiableWithinAt
  · exact fun t ht => (dg t (closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt
  · exact fun t ht => bound _ (line_shift v hv (sphere_subset_closedBall ht))

lemma cauchy_operator (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M/r :=
  ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg pm pr.le)
    (fun v hv => cauchy_apply pr df bound v hv.le)

omit [NormedSpace ℂ E] in
lemma inner_ball {y : E} (hy : y ∈ ball x r) :
    closedBall y r ⊆ ball x (2*r) := by
  intro w hw
  rw [mem_closedBall] at hw
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle w y x]

lemma cauchy_difference (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    (dg : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ g y)
    (bound : ∀ y ∈ ball x (2*r), dist (f y) (g y) ≤ M)
    {y : E} (hy : y ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ g y) ≤ M/r := by
  have sub := inner_ball hy
  have hm := sub (mem_closedBall_self pr.le)
  rw [dist_eq_norm,← fderiv_fun_sub (df y hm) (dg y hm)]
  apply cauchy_operator pr pm
  · exact fun z hz => (df z (sub hz)).sub (dg z (sub hz))
  · intro z hz
    rw [← dist_eq_norm]
    exact bound z (sub hz)

lemma uniform_holomorphic [CompleteSpace F] {a : ℕ → E → F}
    (pr : 0 < r) (da : ∀ n, ∀ y ∈ ball x (2*r), DifferentiableAt ℂ (a n) y)
    (lim : TendstoUniformlyOn a f atTop (ball x (2*r))) :
    DifferentiableAt ℂ f x := by
  let d := fun n => fderiv ℂ (a n)
  have cu : UniformCauchySeqOn d atTop (ball x r) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have e : 0 < (ε/2)*r := mul_pos (half_pos hε) pr
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp lim.uniformCauchySeqOn _ e
    refine ⟨N,fun i hi j hj y hy => ?_⟩
    have h := cauchy_difference pr e.le (da i) (da j)
      (fun z hz => (hN i hi j hj z hz).le) hy
    rw [mul_div_cancel_right₀ _ pr.ne'] at h
    exact h.trans_lt (half_lt_self hε)
  choose! D hD using fun y (hy : y ∈ ball x r) =>
    cauchy_map_iff_exists_tendsto.mp (cu.cauchy_map hy)
  have dd := cu.tendstoUniformlyOn_of_tendsto hD
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball dd
    (fun n z hz => (da n z (sub hz)).hasFDerivAt)
    (fun z hz => lim.tendsto_at (sub hz)) (mem_ball_self pr)).differentiableAt

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma shift_deriv (df : DifferentiableAt ℂ f x) :
    HasFDerivAt (fun t => f (t+x)) (fderiv ℂ f x) (0:E) := by
  have d : HasFDerivAt f (fderiv ℂ f x) ((0:E)+x) := by rw [zero_add]; exact df.hasFDerivAt
  simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using d.comp 0 ((hasFDerivAt_id _).add_const x)

lemma shift_difference (pr : 0 < r)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K f (ball x (2*r))) {y z : E}
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ f z) ≤ ((K:ℝ)/r) * dist y z := by
  have plus {a : E} (ha : a ∈ ball x r) {v : E} (hv : v ∈ closedBall (0:E) r) :
      v+a ∈ ball x (2*r) := by
    apply inner_ball ha
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hv
  have ny := plus hy (mem_closedBall_self pr.le)
  have nz := plus hz (mem_closedBall_self pr.le)
  rw [zero_add] at ny nz
  let h := fun v => f (v+y) - f (v+z)
  have e : fderiv ℂ h 0 = fderiv ℂ f y - fderiv ℂ f z :=
    ((shift_deriv (df y ny)).sub (shift_deriv (df z nz))).fderiv
  rw [dist_eq_norm (fderiv ℂ f y),← e,div_mul_eq_mul_div]
  refine cauchy_operator pr (by positivity) ?_ ?_
  · intro v hv
    exact ((df _ (plus hy hv)).comp v (differentiableAt_id.add_const y)).sub
      ((df _ (plus hz hv)).comp v (differentiableAt_id.add_const z))
  · intro v hv
    have p := lip.dist_le_mul _ (plus hy hv) _ (plus hz hv)
    rw [dist_eq_norm (v+y),add_sub_add_left_eq_sub,← dist_eq_norm,dist_eq_norm (f _)] at p
    exact p

lemma on_small_ball (hs : s ∈ 𝓝 x) (df : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    ∃ r > (0:ℝ), ball x r ⊆ s ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ f) (ball x r) := by
  have cx := (df x (mem_of_mem_nhds hs)).continuousAt
  let M := ‖f x‖ + 1
  have pm : 0 < M := by unfold M; positivity
  have near : ∀ᶠ y in 𝓝 x, ‖f y‖ < M := cx.norm.eventually
    (gt_mem_nhds (show ‖f x‖ < M by unfold M; linarith))
  obtain ⟨a,pa,g⟩ := Metric.mem_nhds_iff.mp (inter_mem hs near)
  let r := a/4
  have pr : 0 < r := by unfold r; positivity
  have big : ball x (2*(2*r)) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have med : ball x (2*r) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have d : ∀ z ∈ ball x (2*r), DifferentiableAt ℂ f z := fun z hz => df z (g (med hz)).1
  let K : ℝ≥0 := ⟨M/(2*r),by positivity⟩
  have lip : LipschitzOnWith K f (ball x (2*r)) := by
    refine (convex_ball x _).lipschitzOnWith_of_nnnorm_fderiv_le d ?_
    intro y hy
    have b := (inner_ball hy).trans big
    change ‖fderiv ℂ f y‖ ≤ M/(2*r)
    exact cauchy_operator (by positivity) pm.le (fun z hz => df z (g (b hz)).1)
      (fun z hz => (g (b hz)).2.le)
  refine ⟨r,pr,fun _ h => (g (ball_subset_ball (show r ≤ a by unfold r; linarith) h)).1,
    ⟨(K:ℝ)/r,by positivity⟩,?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun _ h _ i => shift_difference pr d lip h i

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma step_error (df : ∀ y ∈ ball x r, DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x r))
    (y : E) (hy : y ∈ ball x r) (v : E) (t : ℂ)
    (ht : t ≠ 0) (hz : y + t • v ∈ ball x r) :
    dist (fderiv ℂ f y v) (t⁻¹ • (f (y + t • v)-f y)) ≤ (K:ℝ)*‖v‖^2*‖t‖ := by
  let z := y+t • v
  have sub : segment ℝ y z ⊆ ball x r := (convex_ball _ _).segment_subset hy hz
  have rem : ‖f z-f y-fderiv ℂ f y (z-y)‖ ≤ (K:ℝ)*‖z-y‖*‖z-y‖ := by
    refine (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le'
      (fun u h => df u (sub h)) ?_ (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    intro u h
    have b := lip.dist_le_mul u (sub h) y hy
    rw [dist_eq_norm,dist_eq_norm] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    have hs : segment ℝ y z ⊆ closedBall y ‖z-y‖ :=
      (convex_closedBall y _).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall,dist_eq_norm])
    simpa only [mem_closedBall,dist_eq_norm] using hs h
  have ne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have e : z - y = t • v := add_sub_cancel_left _ _
  rw [dist_comm,dist_eq_norm]
  change ‖t⁻¹ • (f z-f y)-fderiv ℂ f y v‖ ≤ _
  rw [show t⁻¹ • (f z-f y)-fderiv ℂ f y v =
      t⁻¹ • (f z-f y-fderiv ℂ f y (z-y)) by rw [e,map_smul,smul_sub _ (f z-f y),inv_smul_smul₀ ht],
      norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left rem (by positivity : 0 ≤ ‖t‖⁻¹)).trans ?_
  rw [e,norm_smul]
  exact le_of_eq (by field_simp)

lemma partial_uniform (pr : 0 < r) (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x (2*r))) (v : E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → F, (∀ y ∈ ball x r, DifferentiableAt ℂ g y) ∧
      ∀ y ∈ ball x r, dist (fderiv ℂ f y v) (g y) < ε := by
  obtain ⟨a,pa,ha⟩ := exists_pos_mul_lt (lt_min hε pr) ((K:ℝ)*‖v‖^2+‖v‖)
  rw [add_mul,lt_min_iff] at ha
  let t := (a:ℂ)
  have ne : t ≠ 0 := by unfold t; exact_mod_cast pa.ne'
  have st (y : E) (hy : y ∈ ball x r) : y+t • v ∈ ball x (2*r) := by
    apply inner_ball hy
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ (K:ℝ)*‖v‖^2*a by positivity]
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  refine ⟨fun y => t⁻¹ • (f (y+t • v)-f y),?_,?_⟩
  · intro y hy
    exact (((df _ (st _ hy)).comp y (differentiableAt_id.add_const _)).sub
      (df y (sub hy))).const_smul _
  · intro y hy
    apply (step_error df lip y (sub hy) v t ne (st y hy)).trans_lt
    rw [show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ ‖v‖*a by positivity]

lemma partial_holomorphic [CompleteSpace F] (hs : s ∈ 𝓝 x)
    (df : ∀ y ∈ s, DifferentiableAt ℂ f y) (v : E) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  obtain ⟨b,pb,bsub,K,lip⟩ := on_small_ball hs df
  let r := b/4
  have pr : 0 < r := by unfold r; positivity
  have e : 2*(2*r)=b := by unfold r; ring
  rw [← e] at bsub lip
  obtain ⟨ε,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a da ba using fun n => partial_uniform (by positivity : 0 < 2*r)
    (fun y hy => df y (bsub hy)) lip v (ε n) (pos n)
  refine uniform_holomorphic pr da (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro δ hδ
  exact (lim.eventually (gt_mem_nhds hδ)).mono fun n hn y hy => (ba n y hy).trans hn

end ComplexLocal
end

end

section

open scoped ContDiff
open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

variable [FiniteDimensional ℂ E] [CompleteSpace F]

lemma fderiv_holomorphic (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (fderiv ℂ f) s := by
  let b := Module.finBasis ℂ E
  let mk := fun i => ContinuousLinearMap.smulRightL ℂ E F (b.coord i).toContinuousLinearMap
  have eq : fderiv ℂ f = fun y => ∑ i, mk i (fderiv ℂ f y (b i)) := by
    funext y
    ext v
    rw [sum_apply]
    change fderiv ℂ f y v = ∑ i, b.repr v i • fderiv ℂ f y (b i)
    simpa only [map_sum, map_smul] using congrArg (fderiv ℂ f y) (b.sum_repr v).symm
  rw [eq]
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro i _
  exact (mk i).differentiableAt.comp x (partial_holomorphic (hs.mem_nhds hx)
    (fun y hy => (df y hy).differentiableAt (hs.mem_nhds hy)) (b i))

theorem smooth (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero => rw [Nat.cast_zero]; exact contDiffOn_zero.mpr df.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨df, by simp, ih (fderiv_holomorphic hs df)⟩

end ComplexLocal
end

end

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ A] in
lemma retract_of_inj (g : A →L[ℂ] E) (hg : Injective g) :
    ∃ r : E →L[ℂ] A, ∀ a, r (g a) = a := by
  obtain ⟨r,e⟩ := g.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  exact ⟨r.toContinuousLinearMap,fun a => LinearMap.congr_fun e a⟩

lemma dual_dim (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
    Module.finrank ℂ (V →L[ℂ] ℂ) = Module.finrank ℂ V := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V) (F' := ℂ)).finrank_eq,
    Module.finrank_linearMap,Module.finrank_self,mul_one]

lemma real_twice (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
  rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]

lemma prod_dim (V W : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] :
    Module.finrank ℂ (V × W) = Module.finrank ℂ V + Module.finrank ℂ W :=
  Module.finrank_prod

lemma inverse_codim (g : (ℂ × A) →L[ℂ] E) (R : E →L[ℂ] (ℂ × A))
    (left : ∀ a, R (g a) = a) :
    ∃ K : Submodule ℂ (E →L[ℂ] ℂ), (∀ L, L ∈ K ↔ L.comp g = 0) ∧
      Module.finrank ℝ (A × ↥K) + 2 = Module.finrank ℝ (E →L[ℂ] ℂ) := by
  let pre : (E →L[ℂ] ℂ) →ₗ[ℂ] ((ℂ × A) →L[ℂ] ℂ) :=
    { toFun := fun L => L.comp g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have surj : Surjective pre := by
    intro M
    refine ⟨M.comp R,?_⟩
    apply ContinuousLinearMap.ext
    intro a
    change M (R (g a)) = M a
    rw [left]
  refine ⟨LinearMap.ker pre,fun _ => Iff.rfl,?_⟩
  have rk := pre.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,dual_dim,Module.finrank_prod,
    Module.finrank_self] at rk
  have h : Module.finrank ℂ (A × ↥pre.ker) + 1 = Module.finrank ℂ (E →L[ℂ] ℂ) := by
    rw [prod_dim A ↥pre.ker]
    omega
  rw [real_twice (A × ↥pre.ker),real_twice (E →L[ℂ] ℂ),← h]
  omega

omit [FiniteDimensional ℂ A] in
/-- Trivialize the family of first jets by ambient changes of basis. -/
lemma move_matrix {S : Set A} (op : IsOpen S) {p : A} (hp : p ∈ S)
    (J : A → ((ℂ × A) →L[ℂ] E)) (hj : ContDiffOn ℂ 1 J S)
    (R : E →L[ℂ] (ℂ × A)) (left : ∀ a, R (J p a) = a) :
    ∃ (r : ℝ) (T : A → (E →L[ℂ] E)), 0 < r ∧ Metric.ball p r ⊆ S ∧
      ∀ x ∈ Metric.ball p r, (T x).IsInvertible ∧
        ContDiffAt ℂ 1 T x ∧ ∀ a, T x (J p a) = J x a := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let T (u : A) := ContinuousLinearMap.id ℂ E + (J u - J p).comp R
  have diff (x : A) (hx : x ∈ S) : ContDiffAt ℂ 1 T x :=
    contDiffAt_const.add (((hj.contDiffAt (op.mem_nhds hx)).sub contDiffAt_const).clm_comp
      contDiffAt_const)
  have ev : ∀ᶠ x in 𝓝 p, (T x).IsInvertible := by
    have tp : T p = ContinuousLinearMap.id ℂ E := by simp [T]
    exact (diff _ hp).continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨ContinuousLinearEquiv.refl ℂ E,tp.symm⟩)
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hp) ev)
  refine ⟨r,T,rp,fun _ hx => (sub hx).1,fun x hx => ⟨(sub hx).2,diff x (sub hx).1,?_⟩⟩
  intro a
  simp [T,left]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ A] in
lemma second_val (K : Submodule ℂ E) (z : A × ↥K) :
    ContDiffAt ℂ 1 (fun w : A × ↥K => w.2.val) z :=
  ((K.subtypeL.comp (ContinuousLinearMap.snd ℂ A ↥K)).contDiff (n := 1)).contDiffAt

/-- The bad hyperplanes on a sufficiently small patch have real
Hausdorff dimension at most the ambient dimension minus two. -/
lemma jet_null {S : Set A} (op : IsOpen S) {p : A} (hp : p ∈ S)
    (J : A → ((ℂ × A) →L[ℂ] E)) (hj : ContDiffOn ℂ 1 J S)
    (inj : Injective (J p)) :
    ∃ B : Set A, IsOpen B ∧ p ∈ B ∧ B ⊆ S ∧
      dimH {L : E →L[ℂ] ℂ | ∃ x ∈ B, L.comp (J x) = 0} ≤
        ↑(Module.finrank ℝ (E →L[ℂ] ℂ) - 2) := by
  obtain ⟨R,hr⟩ := retract_of_inj (J p) inj
  obtain ⟨K,hK,rank⟩ := inverse_codim (J p) R hr
  obtain ⟨r,T,rp,sub,hT⟩ := move_matrix op hp J hj R hr
  let B := Metric.ball p r
  refine ⟨B,Metric.isOpen_ball,Metric.mem_ball_self rp,sub,?_⟩
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let s : Set (A × ↥K) := B ×ˢ univ
  let P (z : A × ↥K) := z.2.val.comp (T z.1).inverse
  have dP : ContDiffOn ℝ 1 P s := by
    intro z hz
    obtain ⟨iv,dt,_⟩ := hT z.1 hz.1
    have inv : ContDiffAt ℂ 1 (fun z : A × ↥K => (T z.1).inverse) z :=
      ContDiffAt.comp (f := T ∘ Prod.fst) (g := ContinuousLinearMap.inverse) z
        iv.contDiffAt_map_inverse (dt.comp z contDiffAt_fst)
    have sec : ContDiffAt ℂ 1 (fun w : A × ↥K => w.2.val) z :=
      second_val K z
    exact ((sec.clm_comp inv).restrict_scalars ℝ).contDiffWithinAt
  have subP : {L : E →L[ℂ] ℂ | ∃ x ∈ B, L.comp (J x) = 0} ⊆ P '' s := by
    rintro L ⟨x,hx,z⟩
    obtain ⟨iv,_,tr⟩ := hT x hx
    have mem : L.comp (T x) ∈ K := by
      rw [hK]
      apply ContinuousLinearMap.ext
      intro a
      change L (T x (J p a)) = 0
      rw [tr]
      exact congrArg (fun m : (ℂ × A) →L[ℂ] ℂ => m a) z
    refine ⟨(x,⟨L.comp (T x),mem⟩),⟨hx,mem_univ _⟩,?_⟩
    apply ContinuousLinearMap.ext
    intro y
    exact congrArg L (iv.self_apply_inverse y)
  refine (dimH_mono subP).trans ((dP.dimH_image_le
    ((convex_ball p r).prod convex_univ) Subset.rfl).trans ?_)
  refine (dimH_mono (subset_univ s)).trans ?_
  refine (Real.dimH_univ_eq_finrank (A × ↥K)).le.trans ?_
  rw [← rank,Nat.add_sub_cancel]

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

def jet (p : A → E) (x : A) : (ℂ × A) →L[ℂ] E :=
  ((ContinuousLinearMap.fst ℂ ℂ A).smulRight (p x)) +
   (fderiv ℂ p x).comp (ContinuousLinearMap.snd ℂ ℂ A)

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ E] in
lemma jet_apply (p : A → E) (x : A) (a : ℂ) (v : A) :
    jet p x (a,v) = a • p x + fderiv ℂ p x v := rfl

lemma smooth_jet {S : Set A} (op : IsOpen S) {p : A → E}
    (dp : DifferentiableOn ℂ p S) : ContDiffOn ℂ 1 (jet p) S := by
  let m := ContinuousLinearMap.smulRightL ℂ (ℂ × A) E (ContinuousLinearMap.fst ℂ ℂ A)
  suffices df : DifferentiableOn ℂ (jet p) S from (ComplexLocal.smooth op df).of_le (by simp)
  intro x hx
  have dx := (dp x hx).differentiableAt (op.mem_nhds hx)
  have dj := (ComplexLocal.fderiv_holomorphic op dp x hx).differentiableAt (op.mem_nhds hx)
  exact ((m.differentiableAt.comp x dx).add (dj.clm_comp
    (differentiableAt_const _))).differentiableWithinAt

def cone (p : A → E) (w : ℂ × A) := w.1 • p w.2

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ E] in
lemma cone_deriv {p : A → E} {x : A} (d : DifferentiableAt ℂ p x) :
    HasFDerivAt (cone p) (jet p x) (1,x) := by
  have t := (hasFDerivAt_fst (𝕜 := ℂ) (p := ((1:ℂ),x))).smul
    (d.hasFDerivAt.comp (f := Prod.snd) ((1:ℂ),x) hasFDerivAt_snd)
  change HasFDerivAt (cone p) ((1:ℂ) • (fderiv ℂ p x).comp (ContinuousLinearMap.snd ℂ ℂ A) +
    (ContinuousLinearMap.fst ℂ ℂ A).smulRight (p x)) (1,x) at t
  rw [one_smul,add_comm] at t
  exact t

lemma diff_proj {z : Vec n} (h : z ≠ 0) : DifferentiableAt ℝ projPt z := by
  suffices hh : ContDiffAt ℝ 1 projPt z from hh.differentiableAt one_ne_zero
  have coord := contDiffAt_pi.mp (show ContDiffAt ℝ 1 id z from contDiffAt_id)
  have bar (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun v : Vec n => star (v i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((ContDiffAt.sum (𝕜:=ℝ) (s:=Finset.univ)
    (f:=fun i (u : Vec n) => u i * star (u i)) (fun i _ => (coord i).mul (bar i))).inv
    (normSum_ne_zero' h))

omit [FiniteDimensional ℂ A] in
lemma jet_inj {p : A → Vec n} {x : A} (d : DifferentiableAt ℂ p x)
    (nz : p x ≠ 0) (reg : Injective (fderiv ℝ (fun v => projPt (p v)) x)) :
    Injective (jet p x) := by
  have dz : DifferentiableAt ℝ projPt (cone p (1,x)) := by
    simpa [cone] using diff_proj nz
  have dp : DifferentiableAt ℝ (fun v => projPt (p v)) x :=
    (diff_proj nz).comp x (d.restrictScalars ℝ)
  have t := dz.hasFDerivAt.comp ((1:ℂ),x) ((cone_deriv d).restrictScalars ℝ)
  have u := dp.hasFDerivAt.comp (f := Prod.snd) ((1:ℂ),x) hasFDerivAt_snd
  have same : (projPt ∘ cone p) =ᶠ[𝓝 ((1:ℂ),x)]
      ((fun v => projPt (p v)) ∘ Prod.snd) := by
    filter_upwards [continuousAt_fst.eventually_ne (show ((1:ℂ),x).1 ≠ 0 from one_ne_zero)]
      with w hw
    exact projPt_smul (p w.2) hw
  have e := t.unique (u.congr_of_eventuallyEq same)
  apply (LinearMap.ker_eq_bot (f := (jet p x).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨a,v⟩ ha
  change jet p x (a,v) = 0 at ha
  have ev := congrArg (fun T : (ℂ × A) →L[ℝ] HSpace n => T (a,v)) e
  change fderiv ℝ projPt (cone p (1,x)) (jet p x (a,v)) =
    fderiv ℝ (fun t => projPt (p t)) x v at ev
  rw [ha,map_zero] at ev
  have hv : v = 0 := reg (ev.symm.trans (map_zero _).symm)
  subst v
  rw [jet_apply,map_zero,add_zero] at ha
  have az := (smul_eq_zero.mp ha).resolve_right nz
  subst a
  rfl

lemma diff_of_immersion {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {g : A → E} {c : B → A} {x : B} {j : A →L[ℂ] E}
    (sm : ContDiffAt ℂ 1 g (c x)) (dt : HasFDerivAt g j (c x))
    (inj : Injective j) (ct : ContinuousAt c x)
    (comp : DifferentiableAt ℂ (g ∘ c) x) : DifferentiableAt ℂ c x := by
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  obtain ⟨R,hR⟩ := retract_of_inj j inj
  have d : HasFDerivAt (R ∘ g) (↑(ContinuousLinearEquiv.refl ℂ A) : A →L[ℂ] A) (c x) := by
    have e : R.comp j = (ContinuousLinearEquiv.refl ℂ A).toContinuousLinearMap :=
      ContinuousLinearMap.ext hR
    rw [← e]
    exact R.hasFDerivAt.comp _ dt
  have strict := (R.contDiff.contDiffAt.comp _ sm).hasStrictFDerivAt' d one_ne_zero
  have h := strict.to_localInverse.hasFDerivAt.differentiableAt.comp x
    (R.differentiableAt.comp x comp)
  apply h.congr_of_eventuallyEq
  exact (ct.eventually strict.eventually_left_inverse).mono fun _ h => h.symm

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {n d h : ℕ}

lemma scalar_of_proj {z w : Vec n} (zn : z ≠ 0) (wn : w ≠ 0)
    (hh : projPt z = projPt w) {b : Fin (n+1)} (bn : w b ≠ 0) :
    z b / w b ≠ 0 ∧ (z b / w b) • w = z := by
  obtain ⟨a,an,e⟩ := (DenseProjection.projPt_eq_iff zn wn).mp hh
  rw [e b,mul_div_cancel_right₀ _ bn]
  exact ⟨an,(funext e).symm⟩

lemma exists_coord {z : Vec n} (zn : z ≠ 0) : ∃ b, z b ≠ 0 := by
  by_contra! h
  exact zn (funext h)

/-- The continuous inverse chart is holomorphic along every holomorphic
lift. The proof takes a local left inverse on the affine cone. -/
lemma diff_chart_inverse [FiniteDimensional ℂ A] {p : A → Vec n} {c : B → A} {x : B}
    (dp : ContDiffAt ℂ 1 p (c x)) (inj : Injective (jet p (c x))) (ct : ContinuousAt c x)
    {z : B → Vec n} (dz : DifferentiableAt ℂ z x)
    (he : ∀ᶠ y in 𝓝 x, z y ≠ 0 ∧ p (c y) ≠ 0 ∧ projPt (z y) = projPt (p (c y))) :
    DifferentiableAt ℂ c x := by
  obtain ⟨b,bn⟩ := exists_coord he.self_of_nhds.2.1
  let a (y : B) := z y b / p (c y) b
  have pc := continuousAt_pi.mp (dp.continuousAt.comp ct) b
  have ca : ContinuousAt a x := (continuousAt_pi.mp dz.continuousAt b).div pc bn
  have ev : ∀ᶠ y in 𝓝 x, a y ≠ 0 ∧ a y • p (c y) = z y := by
    filter_upwards [he,pc.eventually_ne bn] with y ⟨h,w,r⟩ h'
    exact scalar_of_proj h w r h'
  let C (y : B) := ((a x)⁻¹ * a y, c y)
  have ex : C x = (1,c x) := by simp [C,ev.self_of_nhds.1]
  have comp : DifferentiableAt ℂ (cone p ∘ C) x := by
    have da : DifferentiableAt ℂ (fun y => (a x)⁻¹ • z y) x := dz.const_smul ((a x)⁻¹)
    apply da.congr_of_eventuallyEq
    filter_upwards [ev] with y hy
    change ((a x)⁻¹ * a y) • p (c y) = (a x)⁻¹ • z y
    rw [mul_smul,hy.2]
  have dC : DifferentiableAt ℂ C x := by
    apply diff_of_immersion (c := C) (j := jet p (c x)) _ _ inj
      ((continuousAt_const.mul ca).prodMk ct) comp
    · rw [ex]
      exact contDiffAt_fst.smul (dp.comp (f := Prod.snd) ((1:ℂ),c x) contDiffAt_snd)
    · rw [ex]
      exact cone_deriv (dp.differentiableAt one_ne_zero)
  exact dC.snd

/-- A projective coordinate patch, without connectedness of the whole
space or a fixed choice of local frame. -/
structure Patch (Y : Set (HSpace n)) (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] where
  U : Set A
  p : A → Vec n
  q : HSpace n → A
  op : IsOpen U
  hol : DifferentiableOn ℂ p U
  nz : ∀ u ∈ U, p u ≠ 0
  sub : ∀ u ∈ U, projPt (p u) ∈ Y
  left : ∀ u ∈ U, q (projPt (p u)) = u
  ct : ∀ u ∈ U, ContinuousWithinAt q Y (projPt (p u))
  right : ∀ u ∈ U, ∀ᶠ y in 𝓝[Y] (projPt (p u)), projPt (p (q y)) = y
  inj : ∀ u ∈ U, Injective (jet p u)

namespace Patch
variable {Y : Set (HSpace n)} (P : Patch Y A)

def map (u : A) := projPt (P.p u)
def range (P : Patch Y A) := P.map '' P.U
lemma mem {u} (hu : u ∈ P.U) : P.map u ∈ P.range := ⟨u,hu,rfl⟩

lemma subset : P.range ⊆ Y := by
  rintro _ ⟨u,h,rfl⟩
  exact P.sub u h

lemma inv {x} (h : x ∈ P.range) : P.q x ∈ P.U ∧ P.map (P.q x) = x := by
  obtain ⟨u,hu,rfl⟩ := h
  rw [show P.q (P.map u) = u from P.left u hu]
  exact ⟨hu,rfl⟩

lemma cont_inv {x} (h : x ∈ P.range) : ContinuousWithinAt P.q Y x := by
  obtain ⟨u,hu,rfl⟩ := h
  exact P.ct u hu

lemma holAt {u} (hu : u ∈ P.U) : DifferentiableAt ℂ P.p u :=
  (P.hol u hu).differentiableAt (P.op.mem_nhds hu)

lemma cont {u} (hu : u ∈ P.U) : ContinuousAt P.map u :=
  (continuousAt_projPt (P.nz u hu)).comp (P.holAt hu).continuousAt

lemma open_image {S : Set A} (op : IsOpen S) (sub : S ⊆ P.U)
    {x} (h : x ∈ P.map '' S) : P.map '' S ∈ 𝓝[Y] x := by
  obtain ⟨u,hu,rfl⟩ := h
  have qu := P.left u (sub hu)
  have ev := P.ct u (sub hu) (op.mem_nhds (qu.symm ▸ hu : P.q (P.map u) ∈ S))
  filter_upwards [ev,P.right u (sub hu)] with y hy r
  exact ⟨P.q y,hy,r⟩

lemma nbhd {x} (h : x ∈ P.range) : P.range ∈ 𝓝[Y] x :=
  P.open_image P.op Subset.rfl h

lemma lift [FiniteDimensional ℂ A] {z : B → Vec n} {x : B} (dz : DifferentiableAt ℂ z x) (nz : z x ≠ 0)
    (memY : ∀ᶠ y in 𝓝 x, projPt (z y) ∈ Y) (hit : projPt (z x) ∈ P.range) :
    DifferentiableAt ℂ (fun y => P.q (projPt (z y))) x := by
  have ct : Tendsto (projPt ∘ z) (𝓝 x) (𝓝[Y] (projPt (z x))) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_projPt nz).comp dz.continuousAt,memY⟩
  have ctq := (P.cont_inv hit).tendsto.comp ct
  have hu := (P.inv hit).1
  refine diff_chart_inverse (((ComplexLocal.smooth P.op P.hol).contDiffAt
    (P.op.mem_nhds hu)).of_le (by simp)) (P.inj _ hu) ctq dz ?_
  filter_upwards [ct (P.nbhd hit),dz.continuousAt.eventually_ne nz] with y h w
  exact ⟨w,P.nz _ (P.inv h).1,(P.inv h).2.symm⟩

end Patch

structure Layer (Y : Set (HSpace n)) (h : ℕ) : Prop where
  cpt : IsCompact Y
  ne : Y.Nonempty
  chart : ∀ x ∈ Y, ∃ P : Patch Y (HChartSpace h), x ∈ P.range

lemma layer_of_smooth {X : Set (HSpace n)} (hX : SmoothProj n d X) : Layer X d := by
  refine ⟨projective_compact hX.1,hX.2.1.nonempty,?_⟩
  intro x hx
  obtain ⟨U,V,p,q,hp,op,xv,im,hq,l,di⟩ := hX.2.2 x hx
  have mem (u) (hu : u ∈ U) : projPt (p u) ∈ X ∩ V :=
    im ▸ (show projPt (p u) ∈ (fun t => projPt (p t)) '' U from ⟨u,hu,rfl⟩)
  have rhs (y) (hy : y ∈ X ∩ V) : projPt (p (q y)) = y := by
    rw [← im] at hy
    obtain ⟨v,hv,rfl⟩ := hy
    rw [l v hv]
  have event (u) (hu : u ∈ U) : X ∩ V ∈ 𝓝[X] (projPt (p u)) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (op.mem_nhds (mem u hu).2))
  have ct (u) (hu : u ∈ U) : ContinuousWithinAt q X (projPt (p u)) :=
    (hq _ (mem u hu)).mono_of_mem_nhdsWithin (event u hu)
  have inj (u) (hu : u ∈ U) : Injective (jet p u) :=
    jet_inj ((hp.2.1 u hu).differentiableAt (hp.1.mem_nhds hu)) (hp.2.2 u hu).1 (di u hu)
  let P : Patch X (HChartSpace d) := ⟨U,p,q,hp.1,hp.2.1,fun u hu => (hp.2.2 u hu).1,
    fun u hu => (hp.2.2 u hu).2,l,ct,fun u hu => Filter.mem_of_superset (event u hu) (fun y hy => rhs y hy),inj⟩
  refine ⟨P,?_⟩
  change x ∈ (fun t => projPt (p t)) '' U
  rw [im]
  exact ⟨hx,xv⟩

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {Y : Set (HSpace n)}

abbrev Form (n : ℕ) := Vec n →L[ℂ] ℂ

def coeff (L : Form n) : Vec n := fun i => L (Pi.single i 1)

lemma coeff_sum (L : Form n) (z : Vec n) : ∑ i, coeff L i * z i = L z := by
  have e : ∑ i, (z i) • (Pi.single i (1:ℂ) : Vec n) = z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = L (∑ i, (z i) • (Pi.single i (1:ℂ) : Vec n)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp [coeff,mul_comm])
    _ = _ := congrArg L e

def hyper (L : Form n) := {x : HSpace n | ∀ b : Fin (n+1), ∑ i, coeff L i * x (i,b) = 0}

lemma hyper_closed (L : Form n) : IsClosed (hyper L) := by
  unfold hyper
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun b => isClosed_eq (by fun_prop) continuous_const)

lemma mem_hyper (L : Form n) {z : Vec n} (zn : z ≠ 0) : projPt z ∈ hyper L ↔ L z = 0 := by
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := exists_coord zn
    have m := hz i
    rw [dot_projPt_col,coeff_sum,div_eq_zero_iff] at m
    exact (mul_eq_zero.mp (m.resolve_right (normSum_ne_zero' zn))).resolve_right
      (star_ne_zero.mpr hi)
  · intro h i
    rw [dot_projPt_col,coeff_sum,h,zero_mul,zero_div]

lemma incident_open {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] (P : Patch Y A) {u : A} (hu : u ∈ P.U)
    {L : Form n} (eq : L (P.p u) = 0) {v : A} (reg : L (fderiv ℂ P.p u v) = 1) :
    ∀ᶠ M : Form n in 𝓝 L, (Y ∩ hyper M).Nonempty := by
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  let f (w : Form n × A) := (w.1,w.1 (P.p w.2))
  have df := (hasFDerivAt_fst (𝕜:=ℂ) (p:=(L,u))).prodMk
    ((hasFDerivAt_fst (𝕜:=ℂ) (p:=(L,u))).clm_apply
      ((P.holAt hu).hasFDerivAt.comp (f := Prod.snd) (L,u) hasFDerivAt_snd))
  have sm : ContDiffAt ℂ 1 f (L,u) :=
    contDiffAt_fst.prodMk (contDiffAt_fst.clm_apply
      ((((ComplexLocal.smooth P.op P.hol).contDiffAt (P.op.mem_nhds hu)).of_le
        (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).comp (f := Prod.snd) (L,u) contDiffAt_snd))
  have oe : Filter.map f (𝓝 (L,u)) = 𝓝 (f (L,u)) := by
    apply (sm.hasStrictFDerivAt' df one_ne_zero).map_nhds_eq_of_surj
    apply LinearMap.range_eq_top.mpr
    rintro ⟨M,t⟩
    refine ⟨(M,(t-M (P.p u)) • v),?_⟩
    change (M,L (fderiv ℂ P.p u ((t - M (P.p u)) • v)) + M (P.p u)) = (M,t)
    rw [map_smul,map_smul,reg,smul_eq_mul,mul_one,sub_add_cancel]
  have im : f '' (univ ×ˢ P.U) ∈ 𝓝 (f (L,u)) := by
    rw [← oe]
    apply Filter.image_mem_map
    exact (isOpen_univ.prod P.op).mem_nhds ⟨mem_univ _,hu⟩
  have ci : Tendsto (fun M : Form n => (M,(0:ℂ))) (𝓝 L) (𝓝 (f (L,u))) := by
    simp only [f,eq]
    exact continuousAt_id.prodMk continuousAt_const
  filter_upwards [ci im] with M ht
  obtain ⟨⟨G,x⟩,hx,e⟩ := ht
  change (G,G (P.p x)) = (M,(0:ℂ)) at e
  obtain ⟨rfl,hz⟩ := Prod.mk.inj e
  exact ⟨P.map x,P.sub x hx.2,(mem_hyper G (P.nz x hx.2)).mpr hz⟩

def RegularCut (Y : Set (HSpace n)) (h : ℕ) (L : Form n) : Prop :=
  ∀ x ∈ Y ∩ hyper L, ∃ (P : Patch Y (HChartSpace h)) (u : HChartSpace h),
    u ∈ P.U ∧ P.map u = x ∧ ∃ v, L (fderiv ℂ P.p u v) = 1

lemma jet_witness {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (P : Patch Y A) {u} {L : Form n} (eq : L (P.p u) = 0)
    (hn : L.comp (jet P.p u) ≠ 0) : ∃ v, L (fderiv ℂ P.p u v) = 1 := by
  obtain ⟨v,h⟩ : ∃ v, L (fderiv ℂ P.p u v) ≠ 0 := by
    by_contra! fail
    apply hn
    apply ContinuousLinearMap.ext
    rintro ⟨a,v⟩
    change L (jet P.p u (a,v)) = 0
    rw [jet_apply,map_add,map_smul,eq,smul_zero,fail,add_zero]
  exact ⟨(L (fderiv ℂ P.p u v))⁻¹ • v,by
    rw [map_smul,map_smul,smul_eq_mul,inv_mul_cancel₀ h]⟩

lemma compact_patches {X : Type} [TopologicalSpace X] {S : Set X}
    (hc : IsCompact S) (W : ↥S → Set X) (hw : ∀ x : ↥S, W x ∈ 𝓝[S] x.val) :
    ∃ t : Finset ↥S, ∀ x ∈ S, ∃ i : ↥S, i ∈ t ∧ x ∈ W i := by
  have openers (x : ↥S) : ∃ O, IsOpen O ∧ x.val ∈ O ∧ O ∩ S ⊆ W x :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hw x) |>.elim fun T h => by
      obtain ⟨U,us,op,xu⟩ := mem_nhds_iff.mp h.1
      exact ⟨U,op,xu,fun y hy => h.2 ⟨us hy.1,hy.2⟩⟩
  choose O op hit sub using openers
  obtain ⟨t,cover⟩ := hc.elim_finite_subcover O op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hit ⟨x,hx⟩⟩)
  refine ⟨t,?_⟩
  intro x hx
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (cover hx)
  exact ⟨i,hi,sub i ⟨h,hx⟩⟩

lemma dense_regular (H : Layer Y h) : Dense {L : Form n | RegularCut Y h L} := by
  have pc (x : ↥Y) : ∃ (W : Set (HSpace n)) (B : Set (Form n)), W ∈ 𝓝[Y] x.val ∧
      dimH B ≤ ↑(Module.finrank ℝ (Form n) - 2) ∧
      ∀ L ∉ B, ∀ y ∈ W ∩ hyper L, ∃ (P : Patch Y (HChartSpace h)) (u : HChartSpace h),
        u ∈ P.U ∧ P.map u = y ∧ ∃ v, L (fderiv ℂ P.p u v) = 1 := by
    obtain ⟨P,u,hu,e⟩ := H.chart x.val x.property
    obtain ⟨S,op,mem,sub,dim⟩ := jet_null P.op hu (jet P.p) (smooth_jet P.op P.hol)
      (P.inj u hu)
    refine ⟨P.map '' S,_,P.open_image op sub ⟨u,mem,e⟩,dim,?_⟩
    rintro L hn y ⟨⟨a,ha,rfl⟩,hy⟩
    exact ⟨P,a,sub ha,rfl,jet_witness P ((mem_hyper L (P.nz a (sub ha))).mp hy)
      (fun t => hn ⟨a,ha,t⟩)⟩
  choose W B op dim reg using pc
  obtain ⟨t,cover⟩ := compact_patches H.cpt W op
  have small : dimH (⋃ i : ↥t, B i.val) < ↑(Module.finrank ℝ (Form n)) := by
    rw [dimH_iUnion]
    refine (iSup_le fun i : ↥t => dim i.val).trans_lt ?_
    apply Nat.cast_lt.mpr
    have e : Module.finrank ℝ (Form n) = 2 * (n+1) := by
      unfold Form Vec
      rw [real_twice,dual_dim]
      simp
    omega
  apply (dense_compl_of_dimH_lt_finrank small).mono
  intro L hi x hx
  obtain ⟨i,mem,hit⟩ := cover x hx.1
  exact reg i L (fun h => hi (mem_iUnion.mpr ⟨⟨i,mem⟩,h⟩)) x ⟨hit,hx.2⟩

theorem pick_cut (H : Layer Y (h+1)) :
    ∃ L : Form n, RegularCut Y (h+1) L ∧ (Y ∩ hyper L).Nonempty := by
  obtain ⟨x,hx⟩ := H.ne
  obtain ⟨P,u,hu,_⟩ := H.chart x hx
  obtain ⟨R,e⟩ := retract_of_inj (jet P.p u) (P.inj u hu)
  let L : Form n := (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (h+1) => ℂ) 0).comp
    ((ContinuousLinearMap.snd ℂ ℂ (HChartSpace (h+1))).comp R)
  have eq : L (P.p u) = 0 := by
    have t := e (1,0)
    rw [jet_apply,map_zero,add_zero,one_smul] at t
    change (R (P.p u)).2 0 = 0
    rw [t]
    rfl
  have reg : L (fderiv ℂ P.p u (fun _ => 1)) = 1 := by
    have t := e (0,fun _ => 1)
    rw [jet_apply,zero_smul,zero_add] at t
    change (R (fderiv ℂ P.p u (fun _ => 1))).2 0 = 1
    rw [t]
  have ht := incident_open P hu eq reg
  obtain ⟨M,ne,good⟩ := mem_closure_iff_nhds.mp (dense_regular H L) _ ht
  exact ⟨M,good,ne⟩


end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {Y : Set (HSpace n)}
  {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

lemma augment (a : HChartSpace (h+1) →L[ℂ] ℂ) {v} (av : a v = 1) :
    ∃ b : HChartSpace (h+1) →L[ℂ] HChartSpace h, (a.prod b).IsInvertible := by
  have surj : Surjective a.toLinearMap := by
    intro c
    refine ⟨c • v,?_⟩
    change a (c • v) = c
    rw [map_smul,av,smul_eq_mul,mul_one]
  let K := LinearMap.ker a.toLinearMap
  have dim : Module.finrank ℂ ↥K = Module.finrank ℂ (HChartSpace h) := by
    have t := a.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_self] at t
    change 1 + Module.finrank ℂ ↥K = Module.finrank ℂ (Fin (h+1) → ℂ) at t
    simp [HChartSpace] at t ⊢
    omega
  let c : ↥K ≃L[ℂ] HChartSpace h := ContinuousLinearEquiv.ofFinrankEq dim
  let f := ContinuousLinearMap.id ℂ (HChartSpace (h+1)) - a.smulRight v
  have mem (x) : f x ∈ K := by
    change a (x - a x • v) = 0
    rw [map_sub,map_smul,av,smul_eq_mul,mul_one,sub_self]
  let g := f.codRestrict K mem
  let b := c.toContinuousLinearMap.comp g
  refine ⟨b,?_⟩
  let T := (a.prod b).toLinearMap
  have inj : Injective T := by
    intro x y he
    have e : (a x,c (g x)) = (a y,c (g y)) := he
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have hi := congrArg Subtype.val (c.injective e2)
    change x - a x • v = y - a y • v at hi
    rw [e1] at hi
    exact sub_left_inj.mp hi
  have rk : Module.finrank ℂ (HChartSpace (h+1)) =
      Module.finrank ℂ (ℂ × HChartSpace h) := by
    rw [Module.finrank_prod]
    simp [HChartSpace,Nat.add_comm]
  have sub := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rk).mp inj
  exact ⟨(LinearEquiv.ofBijective T ⟨inj,sub⟩).toContinuousLinearEquiv,rfl⟩

lemma jet_comp_inj {p : A → Vec n} {g : B → A} {y : B}
    (dp : DifferentiableAt ℂ p (g y)) (dg : DifferentiableAt ℂ g y)
    (inj : Injective (jet p (g y))) (ig : Injective (fderiv ℂ g y)) :
    Injective (jet (p ∘ g) y) := by
  rintro ⟨a,v⟩ ⟨b,w⟩ e
  rw [jet_apply,jet_apply,fderiv_comp _ dp dg] at e
  have t : jet p (g y) (a,fderiv ℂ g y v) = jet p (g y) (b,fderiv ℂ g y w) := e
  obtain ⟨rfl,ev⟩ := Prod.mk.inj (inj t)
  rw [ig ev]

lemma deriv_inj {f : A → B} {g : B → A} {y}
    (df : DifferentiableAt ℂ f (g y)) (dg : DifferentiableAt ℂ g y)
    (iv : ∀ᶠ z in 𝓝 y, f (g z) = z) : Injective (fderiv ℂ g y) := by
  have eq : f ∘ g =ᶠ[𝓝 y] id := iv
  have e := eq.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp _ df dg,fderiv_id] at e
  have h (v) : fderiv ℂ f (g y) (fderiv ℂ g y v) = v :=
    congrArg (fun T : B →L[ℂ] B => T v) e
  exact LeftInverse.injective (show LeftInverse _ _ from h)

lemma change_chart [FiniteDimensional ℂ A] (P : Patch Y A) {u} (hu : u ∈ P.U) (f : A → B)
    (sm : ContDiffAt ℂ 1 f u) (iv : (fderiv ℂ f u).IsInvertible) :
    ∃ (Q : Patch Y B), f u ∈ Q.U ∧ Q.p (f u) = P.p u ∧
      ∀ y ∈ Q.U, ∃ v ∈ P.U, f v = y ∧ Q.p y = P.p v := by
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  obtain ⟨e,he⟩ := iv
  have d : HasFDerivAt f (↑e : A →L[ℂ] B) u := by
    rw [he]
    exact (sm.differentiableAt one_ne_zero).hasFDerivAt
  have hs := sm.hasStrictFDerivAt' d one_ne_zero
  let g := hs.localInverse f e u
  have hit : g (f u) = u := hs.localInverse_apply_image
  have dd : ContDiffAt ℂ 1 g (f u) := sm.to_localInverse d one_ne_zero
  have ev : ∀ᶠ y in 𝓝 (f u), g y ∈ P.U ∧ DifferentiableAt ℂ g y ∧
      DifferentiableAt ℂ f (g y) ∧ (∀ᶠ a in 𝓝 (g y), g (f a) = a) ∧
      ∀ᶠ b in 𝓝 y, f (g b) = b := by
    have eg : Tendsto g (𝓝 (f u)) (𝓝 u) := hs.localInverse_tendsto
    filter_upwards [eg (P.op.mem_nhds hu),dd.eventually (by simp),
      eg.eventually (sm.eventually (by simp)),
      eg.eventually hs.eventually_left_inverse.eventually_nhds,
      hs.eventually_right_inverse.eventually_nhds] with y hy dy fy la rb
    exact ⟨hy,dy.differentiableAt one_ne_zero,fy.differentiableAt one_ne_zero,la,rb⟩
  obtain ⟨U,her,op,mem⟩ := eventually_nhds_iff.mp ev
  have into (y) (hy : y ∈ U) := (her y hy).1
  have dh (y) (hy : y ∈ U) := (her y hy).2.1
  have ig (y) (hy : y ∈ U) := (her y hy).2.2.2.2.self_of_nhds
  let Q : Patch Y B :=
    { U := U, p := P.p ∘ g, q := f ∘ P.q, op := op
      hol := fun y hy => ((P.holAt (into y hy)).comp y (dh y hy)).differentiableWithinAt
      nz := fun y hy => P.nz _ (into y hy)
      sub := fun y hy => P.sub _ (into y hy)
      left := fun y hy => by
        simp only [comp_apply,P.left _ (into y hy),ig y hy]
      ct := fun y hy => (her y hy).2.2.1.continuousAt.comp_continuousWithinAt_of_eq
        (P.ct _ (into y hy)) (P.left _ (into y hy))
      right := fun y hy => by
        have hq : Tendsto P.q (𝓝[Y] (projPt (P.p (g y)))) (𝓝 (g y)) := by
          simpa only [P.left _ (into y hy)] using (P.ct _ (into y hy)).tendsto
        filter_upwards [hq.eventually (her y hy).2.2.2.1,P.right _ (into y hy)] with x hx rx
        simp only [comp_apply,hx,rx]
      inj := fun y hy => jet_comp_inj (P.holAt (into y hy)) (dh y hy) (P.inj _ (into y hy))
        (deriv_inj (her y hy).2.2.1 (dh y hy) (her y hy).2.2.2.2) }
  exact ⟨Q,mem,congrArg P.p hit,fun y hy => ⟨g y,into y hy,ig y hy,rfl⟩⟩

def Straight (Y : Set (HSpace n)) (h : ℕ) (L : Form n) : Prop :=
  ∀ x ∈ Y ∩ hyper L, ∃ P : Patch Y (ℂ × HChartSpace h),
    x ∈ P.range ∧ ∀ w ∈ P.U, L (P.p w) = w.1

lemma straighten {L : Form n} (reg : RegularCut Y (h+1) L) : Straight Y h L := by
  intro x hx
  obtain ⟨P,u,hu,e,v,hv⟩ := reg x hx
  let a := L.comp (fderiv ℂ P.p u)
  obtain ⟨b,ib⟩ := augment a (v:=v) hv
  let f (t) := (L (P.p t), b t)
  have sm : ContDiffAt ℂ 1 f u := by
    have dh := ((ComplexLocal.smooth P.op P.hol).contDiffAt (P.op.mem_nhds hu)).of_le
      (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    exact (L.contDiff.contDiffAt.comp u dh).prodMk b.contDiff.contDiffAt
  have df : HasFDerivAt f (a.prod b) u :=
    (L.hasFDerivAt.comp u (P.holAt hu).hasFDerivAt).prodMk b.hasFDerivAt
  obtain ⟨Q,hq,m,coord⟩ := change_chart P hu f sm (df.fderiv.symm ▸ ib)
  refine ⟨Q,⟨f u,hq,?_⟩,?_⟩
  · exact (congrArg projPt m).trans e
  · intro w hw
    obtain ⟨t,_,rfl,h⟩ := coord w hw
    rw [h]

namespace Patch
variable (P : Patch Y (ℂ × A)) {L : Form n} (axis : ∀ w ∈ P.U, L (P.p w) = w.1)

include axis in
lemma fst_zero {x} (hx : x ∈ P.range) (hl : x ∈ hyper L) : (P.q x).1 = 0 := by
  obtain ⟨a,b⟩ := P.inv hx
  rw [← b] at hl
  rw [← axis _ a]
  exact (mem_hyper L (P.nz _ a)).mp hl

def cut (axis : ∀ w ∈ P.U, L (P.p w) = w.1) : Patch (Y ∩ hyper L) A :=
  let j := ContinuousLinearMap.inr ℂ ℂ A
  { U := j ⁻¹' P.U, p := P.p ∘ j, q := fun x => (P.q x).2
    op := P.op.preimage j.continuous
    hol := fun u hu => ((P.holAt hu).comp u j.differentiableAt).differentiableWithinAt
    nz := fun u hu => P.nz _ hu
    sub := fun u hu => ⟨P.sub _ hu,(mem_hyper L (P.nz _ hu)).mpr (axis _ hu)⟩
    left := fun u hu => congrArg Prod.snd (P.left _ hu)
    ct := fun u hu => ((P.ct _ hu).mono inter_subset_left).snd
    right := fun u hu => by
      have ss : 𝓝[Y ∩ hyper L] (projPt (P.p (j u))) ≤ 𝓝[Y] (projPt (P.p (j u))) :=
        nhdsWithin_mono _ inter_subset_left
      filter_upwards [ss (P.nbhd (P.mem hu)),self_mem_nhdsWithin] with x hx hy
      have e : j (P.q x).2 = P.q x := Prod.ext (P.fst_zero axis hx hy.2).symm rfl
      change P.map (j (P.q x).2) = x
      rw [e,(P.inv hx).2]
    inj := fun u hu => by
      apply jet_comp_inj (P.holAt hu) j.differentiableAt (P.inj _ hu)
      rw [j.hasFDerivAt.fderiv]
      exact fun _ _ e => congrArg Prod.snd e }

lemma cut_range : (P.cut axis).range = P.range ∩ hyper L := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨(0,w),hw,rfl⟩,((P.cut axis).sub w hw).2⟩
  · rintro ⟨hx,hl⟩
    have he : ((0:ℂ),(P.q x).2) = P.q x := Prod.ext (P.fst_zero axis hx hl).symm rfl
    refine ⟨(P.q x).2,?_,?_⟩
    · change ((0:ℂ),(P.q x).2) ∈ P.U
      rw [he]
      exact (P.inv hx).1
    · change P.map ((0:ℂ),(P.q x).2) = x
      rw [he,(P.inv hx).2]

end Patch

lemma next_layer (H : Layer Y (h+1)) :
    ∃ L : Form n, Straight Y h L ∧ Layer (Y ∩ hyper L) h := by
  obtain ⟨L,reg,ne⟩ := pick_cut H
  have axis := straighten reg
  refine ⟨L,axis,H.cpt.inter_right (hyper_closed L),ne,?_⟩
  intro x hx
  obtain ⟨P,mem,hp⟩ := axis x hx
  exact ⟨P.cut hp,by rw [P.cut_range hp]; exact ⟨mem,hx.2⟩⟩

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {X : Set (HSpace n)}

structure Flag (X : Set (HSpace n)) (d : ℕ) where
  Y : ℕ → Set (HSpace n)
  L : ℕ → Form n
  top : Y d = X
  layer : ∀ h ≤ d, Layer (Y h) h
  down : ∀ h < d, Y h = Y (h+1) ∩ hyper (L h)
  axis : ∀ h < d, Straight (Y (h+1)) h (L h)

namespace Flag
theorem exists_flag (H : Layer X d) : Nonempty (Flag X d) := by
  classical
  induction d generalizing X with
  | zero =>
    refine ⟨fun _ => X,fun _ => 0,rfl,?_,?_,?_⟩
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact H
    · intro i hi
      omega
    · intro i hi
      omega
  | succ d ih =>
    obtain ⟨L,axis,child⟩ := next_layer H
    obtain ⟨F⟩ := ih child
    let Y' i := if i = d+1 then X else F.Y i
    let L' i := if i = d then L else F.L i
    have old (i) (hi : i ≤ d) : Y' i = F.Y i := if_neg (by omega)
    have tp : Y' (d+1) = X := if_pos rfl
    refine ⟨Y',L',tp,?_,?_,?_⟩
    · intro i hi
      by_cases e : i = d+1
      · subst i
        rw [tp]
        exact H
      · rw [old i (by omega)]
        exact F.layer i (by omega)
    · intro i hi
      by_cases e : i = d
      · subst i
        rw [old d le_rfl,tp,show L' d = L from if_pos rfl]
        exact F.top
      · rw [old i (by omega),old (i+1) (by omega),show L' i = F.L i from if_neg e]
        exact F.down i (by omega)
    · intro i hi
      by_cases e : i = d
      · subst i
        rw [tp,show L' d = L from if_pos rfl]
        exact axis
      · rw [old (i+1) (by omega),show L' i = F.L i from if_neg e]
        exact F.axis i (by omega)

variable (G : Flag X d)
lemma sub {i j} (e : i ≤ j) (hj : j ≤ d) : G.Y i ⊆ G.Y j := by
  induction j, e using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j h ih =>
    have a : G.Y j ⊆ G.Y (j+1) := by
      rw [G.down j hj]
      exact inter_subset_left
    exact (ih (by omega)).trans a

lemma ambient {i} (hi : i ≤ d) : G.Y i ⊆ X := by
  have t := G.sub hi le_rfl
  rw [G.top] at t
  exact t

end Flag

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  {D : Bundle n d r} {S Y : Set (HSpace n)} {m : ℕ} {f : HSpace n → ℂ} {i : Fin r}

lemma insert_vars (hn : Module.finrank ℂ A ≤ d) :
    ∃ (j : A →L[ℂ] HChartSpace d) (l : HChartSpace d →L[ℂ] A), ∀ u, l (j u) = u := by
  let B := HChartSpace (d - Module.finrank ℂ A)
  have dim : Module.finrank ℂ (A × B) = Module.finrank ℂ (HChartSpace d) := by
    rw [Module.finrank_prod]
    simp [B,HChartSpace]
    omega
  let e : (A × B) ≃L[ℂ] HChartSpace d := ContinuousLinearEquiv.ofFinrankEq dim
  refine ⟨e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ A B),
    (ContinuousLinearMap.fst ℂ A B).comp e.symm.toContinuousLinearMap,?_⟩
  intro u
  exact congrArg Prod.fst (e.symm_apply_apply (u,0))

lemma lifting_test (hn : Module.finrank ℂ A ≤ d) {U : Set A} {p : A → Vec n}
    (op : IsOpen U) (dp : DifferentiableOn ℂ p U)
    (mem : ∀ u ∈ U, p u ≠ 0 ∧ projPt (p u) ∈ S)
    {w : Vec n → ℂ} {Z : Set (HSpace n)}
    (test : ∀ (V : Set (HChartSpace d)) z, HolLiftInto S V z →
      ∀ y ∈ V, projPt (z y) ∈ Z → DifferentiableAt ℂ (w ∘ z) y)
    {x : A} (hx : x ∈ U) (hi : projPt (p x) ∈ Z) :
    DifferentiableAt ℂ (w ∘ p) x := by
  obtain ⟨j,l,e⟩ := insert_vars hn
  have hl : HolLiftInto S (l ⁻¹' U) (p ∘ l) :=
    ⟨op.preimage l.continuous,fun y hy =>
       ((dp _ hy).differentiableAt (op.mem_nhds hy) |>.comp y l.differentiableAt).differentiableWithinAt,
       fun y hy => mem _ hy⟩
  have h := test _ _ hl (j x) (show l (j x) ∈ U by rw [e];exact hx)
    (by simp only [comp_apply,e];exact hi)
  apply (h.comp x j.differentiableAt).congr_of_eventuallyEq
  exact Eventually.of_forall (fun t => by simp only [comp_apply,e])

namespace Frame
variable (F : Frame D)

lemma test_component (hf : f ∈ F.space m S) (P : Patch Y A)
    (hn : Module.finrank ℂ A ≤ d) {u} (hu : u ∈ P.U)
    (hs : S ∈ 𝓝[Y] (P.map u)) (hi : P.map u ∈ D.U i) :
    DifferentiableAt ℂ (F.value m f i ∘ P.p) u := by
  have t : Tendsto P.map (𝓝 u) (𝓝[Y] (P.map u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.cont hu,Filter.mem_of_superset (P.op.mem_nhds hu) P.sub⟩
  obtain ⟨V,hv,op,xv⟩ := mem_nhds_iff.mp (inter_mem (P.op.mem_nhds hu) (t hs))
  exact lifting_test (S:=S) (Z:=D.U i) (w:=F.value m f i) hn op
    (P.hol.mono (fun _ h => (hv h).1)) (fun y hy => ⟨P.nz y (hv hy).1,(hv hy).2⟩)
    (hf i) xv hi

/-- It suffices to test a section in one chart and one frame. -/
lemma of_component (P : Patch Y A) (sub : S ⊆ P.range) (sx : S ⊆ D.X) (cont : S ⊆ D.U i)
    (dh : ∀ u ∈ P.U, P.map u ∈ S → DifferentiableAt ℂ (F.value m f i ∘ P.p) u) :
    f ∈ F.space m S := by
  intro j V z hz y hy hit
  let c (t) := P.q (projPt (z t))
  have hp := hz.2.2 y hy
  have dz := (hz.2.1 y hy).differentiableAt (hz.1.mem_nhds hy)
  have dc : DifferentiableAt ℂ c y := by
    apply P.lift dz hp.1 _ (sub hp.2)
    filter_upwards [hz.1.mem_nhds hy] with t ht
    exact P.subset (sub (hz.2.2 t ht).2)
  have h := P.inv (sub hp.2)
  have dy : P.map (c y) ∈ S := h.2.symm ▸ hp.2
  have pulled := (dh (c y) h.1 dy).comp y dc
  obtain ⟨b,bn⟩ := exists_coord (P.nz _ h.1)
  let a (t) := z t b / P.p (c t) b
  have da : DifferentiableAt ℂ a y := by
    simp only [a,div_eq_mul_inv]
    exact (differentiableAt_pi.mp dz b).mul
      ((differentiableAt_pi.mp ((P.holAt h.1).comp y dc) b).inv bn)
  have hl : HolLiftInto D.X V z := ⟨hz.1,hz.2.1,
    fun t ht => ⟨(hz.2.2 t ht).1,sx (hz.2.2 t ht).2⟩⟩
  have tr := D.hol i j V z hl y hy ⟨cont hp.2,hit⟩
  apply (tr.mul ((da.pow m).mul pulled)).congr_of_eventuallyEq
  have e : ContinuousAt (fun t => projPt (z t)) y :=
    (continuousAt_projPt hp.1).comp dz.continuousAt
  filter_upwards [hz.1.mem_nhds hy,e.preimage_mem_nhds ((D.op j).mem_nhds hit),
    ((differentiableAt_pi.mp ((P.holAt h.1).comp y dc) b).continuousAt.eventually_ne bn)]
      with t ht hj hn
  obtain ⟨nz,mem⟩ := hz.2.2 t ht
  have inv := P.inv (sub mem)
  obtain ⟨an,eq⟩ := scalar_of_proj nz (P.nz _ inv.1) inv.2.symm hn
  change F.value m f j (z t) =
    D.g i j (projPt (z t)) * (a t ^ m * F.value m f i (P.p (c t)))
  rw [F.transition m f i j _ ⟨⟨sx mem,cont mem⟩,hj⟩]
  congr 1
  exact (congrArg (F.value m f i) eq.symm).trans (F.homogeneous m f i _ _ an)

omit [FiniteDimensional ℂ A] in
lemma weighted (m : ℕ) (f : HSpace n → ℂ) (i : Fin r) (P : Patch Y A) (u : A) :
    F.value m f i (P.p u) =
      F.value m (fun _ => 1) i (P.p u) * f (P.map u) := by
  simp only [value,Patch.map,mul_one]

lemma value_inj (m : ℕ) {f g : HSpace n → ℂ} {z : Vec n}
    (zn : z ≠ 0) (h : projPt z ∈ D.X ∩ D.U i)
    (e : F.value m f i z = F.value m g i z) : f (projPt z) = g (projPt z) :=
  mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (F.coord z zn h.1))
    (D.nz _ i _ ⟨⟨h.1,F.mem _ h.1⟩,h.2⟩)) e

lemma realize (P : Patch Y A) (m : ℕ) (sub : S ⊆ P.range) (sx : S ⊆ D.X)
    (cont : S ⊆ D.U i) (op : ∀ x ∈ S, S ∈ 𝓝[Y] x)
    (θ : A → ℂ) (dθ : ∀ u ∈ P.U, P.map u ∈ S → DifferentiableAt ℂ θ u) :
    ∃ f ∈ F.space m S, ∀ u ∈ P.U, P.map u ∈ S → F.value m f i (P.p u) = θ u := by
  let g (x) := θ (P.q x) / F.value m (fun _ => 1) i (P.p (P.q x))
  have e (u) (hu : u ∈ P.U) (hx : P.map u ∈ S) : F.value m g i (P.p u) = θ u := by
    have nz := F.value_ne m (fun _ => 1) i (P.p u) (P.nz _ hu) ⟨sx hx,cont hx⟩ one_ne_zero
    rw [F.weighted m g i P u]
    simp only [g,show P.q (P.map u) = u from P.left u hu,mul_div_cancel₀ _ nz]
  refine ⟨g,F.of_component P sub sx cont ?_,e⟩
  intro u hu hx
  have t : Tendsto P.map (𝓝 u) (𝓝[Y] (P.map u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.cont hu,Filter.mem_of_superset (P.op.mem_nhds hu) P.sub⟩
  apply (dθ u hu hx).congr_of_eventuallyEq
  filter_upwards [P.op.mem_nhds hu,t (op _ hx)] with w hw h
  exact e w hw h

lemma value_raise (m : ℕ) (L : Form n) (f : HSpace n → ℂ) (i : Fin r) (z : Vec n)
    (zn : z ≠ 0) (hx : projPt z ∈ D.X) :
    F.value (m+1) (fun x => F.factor (coeff L) x * f x) i z =
      L z * F.value m f i z := by
  have e := F.factor_eval (coeff L) z zn hx
  rw [coeff_sum] at e
  simp only [value,pow_succ]
  rw [← e]
  ring

lemma zero_iff {x} (hx : x ∈ D.X) (L : Form n) :
    F.factor (coeff L) x = 0 ↔ x ∈ hyper L := by
  obtain ⟨z,zn,rfl⟩ := D.representative x hx
  have e := F.factor_eval (coeff L) z zn hx
  rw [coeff_sum] at e
  rw [mem_hyper _ zn,← e,mul_eq_zero]
  simp only [F.coord z zn hx,or_false]


end Frame
end
end FlagCech

end

section

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Interval
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]

omit [NormedSpace ℂ A] [FiniteDimensional ℂ A] in
lemma tube {x : A} {V : Set (A × ℂ)} (op : IsOpen V)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, (x,(t:ℂ)) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ closedBall x ε, ∀ t ∈ Icc (0:ℝ) 1, (y,(t:ℂ)) ∈ V := by
  let G (w : A × ℝ) := (w.1,(w.2:ℂ))
  have s : ({x} : Set A) ×ˢ Icc (0:ℝ) 1 ⊆ G ⁻¹' V := by
    rintro ⟨y,t⟩ ⟨(rfl : y = x),ht⟩
    exact hv t ht
  obtain ⟨a,b,oa,_,xa,ib,sub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (op.preimage (show Continuous G by unfold G;fun_prop)) s
  obtain ⟨ε,ep,hε⟩ := nhds_basis_closedBall.mem_iff.mp (oa.mem_nhds (xa (mem_singleton x)))
  exact ⟨ε,ep,fun y hy t ht => sub (show (y,t) ∈ a ×ˢ b from ⟨hε hy,ib ht⟩)⟩

/-- Holomorphic dependence of an integral over a real segment.
Only a neighbourhood of the particular segment is used. -/
lemma param_integral (F : A × ℂ → ℂ) (x : A)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ w in 𝓝 (x,(t:ℂ)), DifferentiableAt ℂ F w) :
    DifferentiableAt ℂ (fun y => ∫ t : ℝ in (0:ℝ)..1, F (y,(t:ℂ))) x := by
  let : ProperSpace A := FiniteDimensional.proper ℂ A
  let U := interior {z | DifferentiableAt ℂ F z}
  have d (z) (hz : z ∈ U) : DifferentiableAt ℂ F z := interior_subset (s:={z | DifferentiableAt ℂ F z}) hz
  have dp := ComplexLocal.fderiv_holomorphic (f := F) (show IsOpen U from isOpen_interior)
    (fun z hz => (d z hz).differentiableWithinAt)
  obtain ⟨ε,ep,sub⟩ := tube (V:=U) isOpen_interior
    (x:=x) (fun t ht => mem_interior_iff_mem_nhds.mpr (h t ht))
  let S := closedBall x ε
  let I := Icc (0:ℝ) 1
  let G (y : A) (t : ℝ) := F (y,(t:ℂ))
  let J (y : A) (t : ℝ) := (fderiv ℂ F (y,(t:ℂ))).comp (ContinuousLinearMap.inl ℂ A ℂ)
  have cg (y) (hy : y ∈ S) : IntervalIntegrable (G y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact ((d _ (sub y hy t ht)).continuousAt.comp (f:=fun s : ℝ => (y,(s:ℂ)))
      (continuousAt_const.prodMk Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have cj : ContinuousOn (fun w : A × ℝ => J w.1 w.2) (S ×ˢ I) := by
    intro w hw
    have k : ContinuousAt (fun t : A × ℝ => (t.1,(t.2:ℂ))) w := by fun_prop
    have dw := (dp _ (sub w.1 hw.1 w.2 hw.2)).differentiableAt
      (isOpen_interior.mem_nhds (sub w.1 hw.1 w.2 hw.2))
    exact ((dw.continuousAt.comp (f:=fun u : A × ℝ => (u.1,(u.2:ℂ))) k).clm_comp continuousAt_const).continuousWithinAt
  have ji : IntervalIntegrable (J x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact cj.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_closedBall_self ep.le,ht⟩)
  obtain ⟨C,c⟩ := ((isCompact_closedBall x ε).prod isCompact_Icc).exists_bound_of_continuousOn cj
  have sm : S ∈ 𝓝 x := closedBall_mem_nhds x ep
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜:=ℂ) (F:=G) (F':=J) (a:=0) (b:=1) (μ:=volume) (bound:=fun _ => C)
    sm ?_ (cg x (mem_of_mem_nhds sm)) ?_ ?_ intervalIntegrable_const ?_).differentiableAt
  · filter_upwards [sm] with y hy
    rw [uIoc_of_le zero_le_one]
    exact (cg y hy).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact ji.aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall (fun t ht y hy => c (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩)
  · rw [uIoc_of_le zero_le_one]
    refine Eventually.of_forall fun t ht y hy => ?_
    have der : HasFDerivAt (fun z : A => (z,(t:ℂ))) (ContinuousLinearMap.inl ℂ A ℂ) y :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact (d _ (sub y hy t (Ioc_subset_Icc_self ht))).hasFDerivAt.comp y der


def normal (f : ℂ × A → ℂ) (w : (ℂ × A) × ℂ) : ℂ :=
  fderiv ℂ f (w.2 * w.1.1, w.1.2) ((1:ℂ),0)

lemma normal_diff {f : ℂ × A → ℂ} {S : Set (ℂ × A)} (op : IsOpen S)
    (df : DifferentiableOn ℂ f S) {w : (ℂ × A) × ℂ} (hw : (w.2 * w.1.1, w.1.2) ∈ S) :
    DifferentiableAt ℂ (normal f) w := by
  let Φ (a : (ℂ × A) × ℂ) := (a.2 * a.1.1, a.1.2)
  have dΦ : DifferentiableAt ℂ Φ w := by unfold Φ;fun_prop
  have dg := ((ComplexLocal.fderiv_holomorphic op df _ hw).differentiableAt
    (op.mem_nhds hw)).comp (f:=Φ) w dΦ
  exact dg.clm_apply (differentiableAt_const _)

lemma normal_formula {f : ℂ × A → ℂ} {S : Set (ℂ × A)} (op : IsOpen S)
    (df : DifferentiableOn ℂ f S) {y : ℂ × A}
    (hy : ∀ t ∈ Icc (0:ℝ) 1, ((t:ℂ) * y.1,y.2) ∈ S) :
    y.1 * (∫ t : ℝ in (0:ℝ)..1, normal f (y,t)) = f y - f (0,y.2) := by
  let g (z : ℂ) := (z * y.1,y.2)
  let F (t : ℝ) := f (g t)
  let D (t : ℝ) := y.1 * normal f (y,t)
  have dr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have e : HasDerivAt g (y.1,0) (t:ℂ) := by
      simpa only [one_mul] using (((hasDerivAt_id' (t:ℂ)).mul_const y.1).prodMk
        (hasDerivAt_const (t:ℂ) y.2))
    have v := ((df _ (hy _ ht)).differentiableAt (op.mem_nhds (hy _ ht))).hasFDerivAt
    have val : (y.1,(0:A)) = y.1 • ((1:ℂ),(0:A)) := by simp
    have a := v.comp_hasDerivAt (f:=g) (t:ℂ) e
    rw [val,map_smul,smul_eq_mul] at a
    exact a.comp_ofReal
  have ct : ContinuousOn D (Icc (0:ℝ) 1) := by
    intro t ht
    have d := normal_diff op df (w:=(y,(t:ℂ))) (hy t ht)
    have cc := d.continuousAt.comp (f:=fun t : ℝ => (y,(t:ℂ)))
      (continuousAt_const.prodMk Complex.continuous_ofReal.continuousAt)
    exact (continuousAt_const.mul cc).continuousWithinAt
  have iv : IntervalIntegrable D volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one];exact ct)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=F)
    (by rw [uIcc_of_le zero_le_one];exact dr) iv
  unfold D F g at e
  rw [intervalIntegral.integral_const_mul,Complex.ofReal_one,one_mul,
    Complex.ofReal_zero,zero_mul,Prod.mk.eta] at e
  exact e

/-- A holomorphic function vanishing on the first coordinate plane
can be divided on the whole open set, even if the fibres are disconnected. -/
theorem divide_axis {f : ℂ × A → ℂ} {S : Set (ℂ × A)} (op : IsOpen S)
    (df : DifferentiableOn ℂ f S) (van : ∀ x ∈ S, x.1 = 0 → f x = 0) :
    ∃ g : ℂ × A → ℂ, (∀ x ∈ S, DifferentiableAt ℂ g x) ∧
      ∀ x ∈ S, x.1 * g x = f x := by
  classical
  let G (x : ℂ × A) := ∫ t : ℝ in (0:ℝ)..1, normal f (x,t)
  let g (x : ℂ × A) := if x.1 = 0 then G x else f x / x.1
  refine ⟨g,?_,?_⟩
  · intro x hx
    by_cases xz : x.1 = 0
    · let Φ (w : (ℂ × A) × ℂ) := (w.2*w.1.1,w.1.2)
      have cont : Continuous Φ := by unfold Φ;fun_prop
      have all (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : (x,(t:ℂ)) ∈ Φ ⁻¹' S := by
        change ((t:ℂ) * x.1,x.2) ∈ S
        rw [xz,mul_zero,← xz]
        exact hx
      have dG : DifferentiableAt ℂ G x := by
        apply param_integral
        intro t ht
        filter_upwards [(op.preimage cont).mem_nhds (all t ht)] with y hy
        exact normal_diff op df hy
      obtain ⟨δ,ne,sub⟩ := tube (op.preimage cont) all
      apply dG.congr_of_eventuallyEq
      filter_upwards [closedBall_mem_nhds x ne] with y hy
      unfold g
      split
      · rfl
      · rename_i hn
        have sf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ((t:ℂ)*y.1,y.2) ∈ S :=
          sub y hy t ht
        have fs : (0,y.2) ∈ S := by simpa using sf 0 (left_mem_Icc.mpr zero_le_one)
        have e := normal_formula op df sf
        rw [van _ fs rfl,sub_zero] at e
        exact (div_eq_iff hn).mpr (e.symm.trans (mul_comm _ _))
    · have dg := ((df x hx).differentiableAt (op.mem_nhds hx)).mul
        ((differentiableAt_fst (𝕜:=ℂ)).inv xz)
      apply dg.congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually_ne xz] with w hw
      simp only [g,if_neg hw,div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply]
  · intro x hx
    by_cases xz : x.1 = 0
    · rw [xz,zero_mul,van x hx xz]
    · simp only [g,if_neg xz,mul_div_cancel₀ _ xz]

omit [FiniteDimensional ℂ A] in
lemma cancel_axis {f : ℂ × A → ℂ} {S : Set (ℂ × A)} (op : IsOpen S)
    (df : DifferentiableOn ℂ f S) (van : ∀ x ∈ S, x.1 * f x = 0) :
    ∀ x ∈ S, f x = 0 := by
  intro x hx
  by_cases ne : x.1 = 0
  · have h := (hasFDerivAt_fst (𝕜:=ℂ) (p:=x)).mul
      ((df x hx).differentiableAt (op.mem_nhds hx)).hasFDerivAt
    have e := h.unique ((hasFDerivAt_const (𝕜:=ℂ) (0:ℂ) x).congr_of_eventuallyEq
      (show Prod.fst * f =ᶠ[𝓝 x] (fun _ => 0) from
        Filter.mem_of_superset (op.mem_nhds hx) (fun y hy => van y hy)))
    have t := congrArg (fun T : (ℂ × A) →L[ℂ] ℂ => T (1,0)) e
    simpa [ne] using t
  · exact (mul_eq_zero.mp (van x hx)).resolve_left ne

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section

variable {n h d r : ℕ} {Y S T : Set (HSpace n)} {L : Form n}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {D : Bundle n d r} {i : Fin r}

def LocalOpen (Y S : Set (HSpace n)) := ∀ x ∈ S, S ∈ 𝓝[Y] x

namespace LocalOpen
lemma inter (hs : LocalOpen Y S) (ht : LocalOpen Y T) : LocalOpen Y (S ∩ T) :=
  fun x hx => inter_mem (hs x hx.1) (ht x hx.2)
lemma slice (hs : LocalOpen Y S) (T) : LocalOpen (Y ∩ T) (S ∩ T) :=
  fun x hx => inter_mem (nhdsWithin_mono _ inter_subset_left (hs x hx.1))
    (mem_of_superset self_mem_nhdsWithin inter_subset_right)
end LocalOpen

namespace Patch
variable (P : Patch Y A)

def domain (S : Set (HSpace n)) := P.U ∩ P.map ⁻¹' S

lemma open_domain (op : LocalOpen Y S) : IsOpen (P.domain S) := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have t : Tendsto P.map (𝓝 u) (𝓝[Y] (P.map u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.cont hu.1,Filter.mem_of_superset (P.op.mem_nhds hu.1) P.sub⟩
  exact inter_mem (P.op.mem_nhds hu.1) (t (op _ hu.2))
end Patch

namespace Frame
variable (F : Frame D)

/-- Exactness on one set. The last two statements apply on all
relatively open subsets for use on arbitrary overlaps. -/
structure Good (Y S : Set (HSpace n)) (L : Form n) : Prop where
  extend : ∀ m f, f ∈ F.space m (S ∩ hyper L) →
    ∃ g ∈ F.space m S, EqOn g f (S ∩ hyper L)
  divide : ∀ T ⊆ S, LocalOpen Y T → ∀ m f, f ∈ F.space (m+1) T →
    (∀ x ∈ T ∩ hyper L, f x = 0) →
    ∃ g ∈ F.space m T, ∀ x ∈ T, F.factor (coeff L) x * g x = f x
  cancel : ∀ T ⊆ S, LocalOpen Y T → ∀ m f, f ∈ F.space m T →
    (∀ x ∈ T, F.factor (coeff L) x * f x = 0) → ∀ x ∈ T, f x = 0

lemma good_away (sx : S ⊆ D.X) (sep : ∀ x ∈ S, x ∉ hyper L) : F.Good Y S L := by
  have ne (x) (hx : x ∈ S) : F.factor (coeff L) x ≠ 0 :=
    fun h => sep x hx ((F.zero_iff (sx hx) L).mp h)
  constructor
  · exact fun m f _ => ⟨0,Submodule.zero_mem _,fun _ h => (sep _ h.1 h.2).elim⟩
  · intro T ts _ m f hf _
    let g x := f x / F.factor (coeff L) x
    have mul (x) (hx : x ∈ T) : F.factor (coeff L) x * g x = f x :=
      mul_div_cancel₀ _ (ne _ (ts hx))
    refine ⟨g,?_,mul⟩
    intro i V p hp y hy hi
    have nz := (hp.2.2 y hy).1
    have yy := (hp.2.2 y hy).2
    have dn : L (p y) ≠ 0 := fun e => sep _ (ts yy) ((mem_hyper _ nz).mpr e)
    have d := L.differentiableAt.comp y ((hp.2.1 y hy).differentiableAt (hp.1.mem_nhds hy))
    apply ((hf i V p hp y hy hi).mul (d.inv dn)).congr_of_eventuallyEq
    filter_upwards [hp.1.mem_nhds hy] with w hw
    obtain ⟨pn,ww⟩ := hp.2.2 w hw
    have nn : L (p w) ≠ 0 := fun e => sep _ (ts ww) ((mem_hyper _ pn).mpr e)
    have lhs := F.value_raise m L g i (p w) pn (sx (ts ww))
    have e : F.value (m+1) f i (p w) = L (p w) * F.value m g i (p w) := by
      rw [← lhs]
      simp only [value,mul _ ww]
    change F.value m g i (p w) = F.value (m+1) f i (p w) * (L (p w))⁻¹
    rw [e,mul_comm (L (p w)),mul_assoc,mul_inv_cancel₀ nn,mul_one]
  · exact fun T ts _ _ _ _ van x hx => (mul_eq_zero.mp (van x hx)).resolve_left (ne x (ts hx))


lemma good_axis (P : Patch Y (ℂ × HChartSpace h)) (hd : h < d)
    (axis : ∀ w ∈ P.U, L (P.p w) = w.1)
    (sub : S ⊆ P.range) (sx : S ⊆ D.X) (si : S ⊆ D.U i)
    (op : LocalOpen Y S)
    (ret : ∀ w ∈ P.domain S, ((0:ℂ),w.2) ∈ P.domain S) : F.Good Y S L := by
  have hd' : Module.finrank ℂ (ℂ × HChartSpace h) ≤ d := by
    rw [Module.finrank_prod]
    simp [HChartSpace]
    omega
  have dh {T} (ts : T ⊆ S) (ot : LocalOpen Y T)
      {m f} (hf : f ∈ F.space m T) : DifferentiableOn ℂ (F.value m f i ∘ P.p) (P.domain T) :=
    fun w hw => (F.test_component hf P hd' hw.1 (ot _ hw.2) (si (ts hw.2))).differentiableWithinAt
  constructor
  · intro m f hf
    let Q := P.cut axis
    let θ := (F.value m f i ∘ Q.p) ∘ Prod.snd (α:=ℂ)
    have dθ (w) (hw : w ∈ P.U) (hy : P.map w ∈ S) : DifferentiableAt ℂ θ w := by
      obtain ⟨mem,sm⟩ := ret w ⟨hw,hy⟩
      have ty : Q.map w.2 ∈ S ∩ hyper L := ⟨sm,(Q.sub _ mem).2⟩
      have dr : Module.finrank ℂ (HChartSpace h) ≤ d := by
        simp [HChartSpace]
        omega
      exact (F.test_component hf Q dr mem ((op.slice _ ) _ ty) (si sm)).comp w
        differentiableAt_snd
    obtain ⟨g,hg,e⟩ := F.realize P m sub sx si op θ dθ
    refine ⟨g,hg,?_⟩
    rintro x hx
    obtain ⟨w,hw,rfl⟩ := sub hx.1
    have hz : w.1 = 0 := (axis w hw).symm.trans ((mem_hyper L (P.nz _ hw)).mp hx.2)
    apply F.value_inj m (P.nz _ hw) (i:=i) ⟨sx hx.1,si hx.1⟩
    rw [e w hw hx.1]
    change F.value m f i (P.p (0,w.2)) = F.value m f i (P.p w)
    rw [← hz]
  · intro T ts ot m f hf van
    obtain ⟨g,dg,eg⟩ := divide_axis (P.open_domain ot) (dh ts ot hf)
      (fun w hw z => by
        have h : P.map w ∈ hyper L :=
          (mem_hyper _ (P.nz _ hw.1)).mpr ((axis w hw.1).trans z)
        simp only [comp_apply,value,van (projPt (P.p w)) ⟨hw.2,h⟩,mul_zero])
    obtain ⟨u,hu,e⟩ := F.realize P m (ts.trans sub) (ts.trans sx) (ts.trans si) ot g
      (fun w hw h => dg w ⟨hw,h⟩)
    refine ⟨u,hu,?_⟩
    intro x hx
    obtain ⟨w,hw,rfl⟩ := sub (ts hx)
    apply F.value_inj (m+1) (f:=fun x => F.factor (coeff L) x * u x) (g:=f)
      (P.nz _ hw) (i:=i) ⟨sx (ts hx),si (ts hx)⟩
    rw [F.value_raise _ _ _ _ _ (P.nz _ hw) (sx (ts hx)),e w hw hx,axis w hw]
    exact eg w ⟨hw,hx⟩
  · intro T ts ot m f hf van
    have s := cancel_axis (P.open_domain ot) (dh ts ot hf) (fun w hw => by
      change w.1 * F.value m f i (P.p w) = 0
      rw [← axis w hw.1,← F.value_raise _ _ _ _ _ (P.nz _ hw.1) (sx (ts hw.2))]
      simp only [value,van (projPt (P.p w)) hw.2,mul_zero])
    intro x hx
    obtain ⟨w,hw,rfl⟩ := sub (ts hx)
    by_contra hn
    exact F.value_ne m f i (P.p w) (P.nz w hw) ⟨sx (ts hx),si (ts hx)⟩ hn (s w ⟨hw,hx⟩)

end Frame
end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {Y S T : Set (HSpace n)} {L : Form n}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {D : Bundle n d r} {i : Fin r}

/-- A patch can be enlarged by a fixed factor while staying in one
trivialization. There is no requirement that the small set be a ball. -/
def Room (D : Bundle n d r) (Y : Set (HSpace n)) (h : ℕ) (S : Set (HSpace n)) :=
  S = ∅ ∨ ∃ (P : Patch Y (HChartSpace h)) (i : Fin r) (u : HChartSpace h)
    (ρ : ℝ), 0 < ρ ∧ closedBall u (8*ρ) ⊆ P.domain (D.U i) ∧ S ⊆ P.map '' ball u ρ

lemma Room.mono (hs : Room D Y h S) (sub : T ⊆ S) : Room D Y h T := by
  rcases hs with e | ⟨P,i,u,ρ,p,v,t⟩
  · exact Or.inl (eq_empty_of_subset_empty (sub.trans (le_of_eq e)))
  · exact Or.inr ⟨P,i,u,ρ,p,v,sub.trans t⟩

lemma room_near (F : Frame D) (H : Layer Y h) (sy : Y ⊆ D.X)
    {x} (hx : x ∈ Y) : ∃ U, U ∈ 𝓝[Y] x ∧ Room D Y h U := by
  obtain ⟨P,u,hu,rfl⟩ := H.chart x hx
  let i := F.i (P.map u)
  have hi : P.map u ∈ D.U i := F.mem _ (sy (P.sub _ hu))
  have nb : P.domain (D.U i) ∈ 𝓝 u :=
    inter_mem (P.op.mem_nhds hu) ((P.cont hu).preimage_mem_nhds ((D.op i).mem_nhds hi))
  obtain ⟨ε,ep,s⟩ := nhds_basis_closedBall.mem_iff.mp nb
  have pos : 0 < ε/8 := by positivity
  have bu : ball u (ε/8) ⊆ P.U :=
    fun v hv => (s (ball_subset_closedBall (ball_subset_ball (by linarith) hv))).1
  refine ⟨P.map '' ball u (ε/8),P.open_image isOpen_ball bu ⟨u,mem_ball_self pos,rfl⟩,
    Or.inr ⟨P,i,u,ε/8,pos,?_,Subset.rfl⟩⟩
  rwa [show 8*(ε/8) = ε by ring]

lemma relative_inside {x : HSpace n} (hx : x ∈ Y) (s : S ∈ 𝓝[Y] x) :
    ∃ U, x ∈ U ∧ U ⊆ Y ∧ LocalOpen Y U ∧ U ⊆ S := by
  obtain ⟨V,nv,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp s
  obtain ⟨O,ov,op,xo⟩ := _root_.mem_nhds_iff.mp nv
  exact ⟨O ∩ Y,⟨xo,hx⟩,inter_subset_right,fun _ h =>
    inter_mem (mem_nhdsWithin_of_mem_nhds (op.mem_nhds h.1)) self_mem_nhdsWithin,
    fun _ h => sub ⟨ov h.1,h.2⟩⟩

/-- Thicken an arbitrary relatively open subset of the child. This
allows the choices on lower layers to be made first. -/
lemma thicken (P : Patch Y (ℂ × A)) (axis : ∀ w ∈ P.U, L (P.p w) = w.1)
    (sp : S ⊆ P.range) (op : LocalOpen Y S) (ts : T ⊆ S ∩ hyper L)
    (ot : LocalOpen (Y ∩ hyper L) T) :
    ∃ W, W ⊆ S ∧ LocalOpen Y W ∧ T = W ∩ hyper L ∧
      ∀ w ∈ P.domain W, ((0:ℂ),w.2) ∈ P.domain W := by
  let Q := P.cut axis
  let B := P.domain S ∩ Prod.snd ⁻¹' Q.domain T
  let W := P.map '' B
  have ob : IsOpen B :=
    (P.open_domain op).inter ((Q.open_domain ot).preimage continuous_snd)
  have bu : B ⊆ P.U := fun _ h => h.1.1
  have mem {w} (hw : w ∈ P.domain W) : w ∈ B := by
    obtain ⟨a,ha,e⟩ := hw.2
    have t := congrArg P.q e
    rw [show P.q (P.map a) = a from P.left _ (bu ha),
      show P.q (P.map w) = w from P.left _ hw.1] at t
    exact t ▸ ha
  have eq : T = W ∩ hyper L := by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hu,rfl⟩ := sp (ts hx).1
      have z : w.1 = 0 := (axis w hu).symm.trans ((mem_hyper L (P.nz _ hu)).mp (ts hx).2)
      have e : ((0:ℂ),w.2) = w := Prod.ext z.symm rfl
      refine ⟨⟨w,⟨⟨hu,(ts hx).1⟩,?_⟩,rfl⟩,(ts hx).2⟩
      change ((0:ℂ),w.2) ∈ P.U ∧ P.map (0,w.2) ∈ T
      rw [e]
      exact ⟨hu,hx⟩
    · rintro ⟨⟨w,hw,rfl⟩,hl⟩
      have z : w.1 = 0 := (axis w (bu hw)).symm.trans ((mem_hyper L (P.nz _ (bu hw))).mp hl)
      have e : ((0:ℂ),w.2) = w := Prod.ext z.symm rfl
      have ty : P.map (0,w.2) ∈ T := hw.2.2
      rwa [e] at ty
  refine ⟨W,?_,fun _ h => P.open_image ob bu h,eq,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact hw.1.2
  · intro w hw
    have ht : Q.map w.2 ∈ T := (mem hw).2.2
    rw [eq] at ht
    exact ⟨(mem hw).2.1,ht.1⟩

namespace Flag
variable (G : Flag D.X d) (F : Frame D)

structure Tower (t : ℕ) (W : ℕ → Set (HSpace n)) : Prop where
  sub : ∀ i ≤ t, W i ⊆ G.Y i
  op : ∀ i ≤ t, LocalOpen (G.Y i) (W i)
  room : ∀ i ≤ t, Room D (G.Y i) i (W i)
  point : (W 0).Subsingleton
  down : ∀ i < t, W i = W (i+1) ∩ hyper (G.L i)
  seq : ∀ i < t, F.Good (G.Y (i+1)) (W (i+1)) (G.L i)

lemma empty (t) : G.Tower F t (fun _ => ∅) :=
  ⟨fun _ _ => empty_subset _,fun _ _ _ h => h.elim,fun _ _ => Or.inl rfl,
    subsingleton_empty,fun _ _ => by simp,fun _ _ =>
      F.good_away (empty_subset _) (fun _ h => h.elim)⟩

lemma push {t} {W : ℕ → Set (HSpace n)} (H : G.Tower F t W)
    (sub : S ⊆ G.Y (t+1)) (op : LocalOpen (G.Y (t+1)) S)
    (rm : Room D (G.Y (t+1)) (t+1) S)
    (eq : W t = S ∩ hyper (G.L t)) (good : F.Good (G.Y (t+1)) S (G.L t)) :
    ∃ W', G.Tower F (t+1) W' ∧ W' (t+1) = S := by
  let W' i := if i = t+1 then S else W i
  have old (i) (hi : i ≤ t) : W' i = W i := if_neg (by omega)
  have top : W' (t+1) = S := if_pos rfl
  refine ⟨W',⟨?_,?_,?_,?_,?_,?_⟩,top⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl|e
    · rw [top]
      exact sub
    · rw [old _ (by omega)]
      exact H.sub i (by omega)
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl|e
    · rw [top]
      exact op
    · rw [old _ (by omega)]
      exact H.op i (by omega)
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl|e
    · rw [top]
      exact rm
    · rw [old _ (by omega)]
      exact H.room i (by omega)
  · rw [old _ (Nat.zero_le _)]
    exact H.point
  · intro i hi
    rw [old i (by omega)]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · rw [top,eq]
    · rw [old _ e]
      exact H.down i e
  · intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · rw [top]
      exact good
    · rw [old _ e]
      exact H.seq i e

lemma around (t) (ht : t ≤ d) (x) (hx : x ∈ G.Y t)
    (U : Set (HSpace n)) (hu : U ∈ 𝓝[G.Y t] x) :
    ∃ W, G.Tower F t W ∧ x ∈ W t ∧ W t ⊆ U := by
  induction t generalizing x U with
  | zero =>
    obtain ⟨P,hp⟩ := (G.layer _ ht).chart x hx
    obtain ⟨V,hv,rm⟩ := room_near F (G.layer _ ht) (G.ambient ht) hx
    have hp' : P.range.Subsingleton := by
      rintro _ ⟨u,_,rfl⟩ _ ⟨v,_,rfl⟩
      rw [Subsingleton.elim u v]
    have op : LocalOpen (G.Y 0) {x} := by
      rintro _ rfl
      exact mem_of_superset (P.nbhd hp) (fun _ h => hp' h hp)
    refine ⟨fun _ => {x},⟨?_,?_,?_,subsingleton_singleton,?_,?_⟩,rfl,
      singleton_subset_iff.mpr (mem_of_mem_nhdsWithin hx hu)⟩
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact singleton_subset_iff.mpr hx
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact op
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact rm.mono (singleton_subset_iff.mpr (mem_of_mem_nhdsWithin hx hv))
    · intro i hi
      omega
    · intro i hi
      omega
  | succ t ih =>
    obtain ⟨V,hv,rm⟩ := room_near F (G.layer _ ht) (G.ambient ht) hx
    have ix : x ∈ D.U (F.i x) := F.mem x (G.ambient ht hx)
    by_cases hit : x ∈ hyper (G.L t)
    · obtain ⟨P,px,axis⟩ := G.axis t ht x ⟨hx,hit⟩
      obtain ⟨S,xs,sy,os,ss⟩ := relative_inside hx (inter_mem (inter_mem hu hv)
        (inter_mem (P.nbhd px) (mem_nhdsWithin_of_mem_nhds ((D.op _).mem_nhds ix))))
      have sp : S ⊆ P.range := fun _ h => (ss h).2.1
      have si : S ⊆ D.U (F.i x) := fun _ h => (ss h).2.2
      have mem : x ∈ G.Y t := by rw [G.down t ht];exact ⟨hx,hit⟩
      have nb : S ∩ hyper (G.L t) ∈ 𝓝[G.Y t] x := by
        rw [G.down t ht]
        exact os.slice _ x ⟨xs,hit⟩
      obtain ⟨W,tw,xw,ws⟩ := ih (by omega) x mem _ nb
      have ow := tw.op t le_rfl
      rw [G.down t ht] at ow
      obtain ⟨T,ts,ot,eq,ret⟩ := thicken P axis sp os ws ow
      obtain ⟨W',tw',top⟩ := G.push F tw (ts.trans sy) ot
        (rm.mono (fun _ h => (ss (ts h)).1.2)) eq
        (F.good_axis P ht axis (ts.trans sp) (ts.trans (sy.trans (G.ambient ht)))
          (ts.trans si) ot ret)
      rw [eq] at xw
      exact ⟨W',tw',by rw [top];exact xw.1,by rw [top];exact fun _ h => (ss (ts h)).1.1⟩
    · obtain ⟨S,xs,sy,os,ss⟩ := relative_inside hx (inter_mem (inter_mem hu hv)
        (mem_nhdsWithin_of_mem_nhds ((hyper_closed (G.L t)).isOpen_compl.mem_nhds hit)))
      have sep : ∀ y ∈ S, y ∉ hyper (G.L t) := fun _ h => (ss h).2
      have eq : ∅ = S ∩ hyper (G.L t) :=
        (eq_empty_of_forall_notMem (fun y h => sep y h.1 h.2)).symm
      obtain ⟨W,tw,top⟩ := G.push F (G.empty F t) sy os (rm.mono (fun _ h => (ss h).1.2))
        eq (F.good_away (sy.trans (G.ambient ht)) sep)
      exact ⟨W,tw,by rw [top];exact xs,by rw [top];exact fun _ h => (ss h).1.1⟩

end Flag

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {D : Bundle n d r} {F : Frame D} {G : Flag D.X d}

namespace Flag
lemma descend {W} (T : G.Tower F d W) {i j} (e : i ≤ j) (hj : j ≤ d)
    {x} (hx : x ∈ G.Y i) (w : x ∈ W j) : x ∈ W i := by
  induction j, e using Nat.le_induction with
  | base => exact w
  | succ j h ih =>
    apply ih (by omega)
    rw [T.down j hj]
    have y := G.sub h (show j ≤ d by omega) hx
    rw [G.down j hj] at y
    exact ⟨w,y.2⟩

structure Atlas (G : Flag D.X d) (F : Frame D) (N : ℕ) where
  W : ℕ → Fin N → Set (HSpace n)
  tower : ∀ i, G.Tower F d (fun h => W h i)
  cov : ∀ h ≤ d, ∀ x ∈ G.Y h, ∃ i, x ∈ W h i

lemma finite_atlas (G : Flag D.X d) (F : Frame D) : ∃ N, Nonempty (G.Atlas F N) := by
  classical
  have all (x : ↥(G.Y d)) : ∃ W, G.Tower F d W ∧ x.val ∈ W d := by
    obtain ⟨W,tw,xt,_⟩ := G.around F d le_rfl x.val x.property univ univ_mem
    exact ⟨W,tw,xt⟩
  choose V tw hit using all
  obtain ⟨t,cover⟩ := compact_patches (G.layer d le_rfl).cpt (fun x => V x d)
    (fun x => (tw x).op d le_rfl _ (hit x))
  let e := (Fintype.equivFin ↥t).symm
  refine ⟨_,⟨fun h i => V (e i).val h,fun i => tw (e i).val,?_⟩⟩
  intro h hh x hx
  obtain ⟨y,hy,mem⟩ := cover x (G.sub hh le_rfl hx)
  refine ⟨e.symm ⟨y,hy⟩,?_⟩
  rw [e.apply_symm_apply]
  exact descend (tw y) hh le_rfl hx mem

namespace Atlas
variable {N : ℕ} (E : G.Atlas F N)

lemma subset {h} (hh : h ≤ d) (i) : E.W h i ⊆ D.X :=
  ((E.tower i).sub h hh).trans (G.ambient hh)

lemma lower {h} (hh : h < d) (i) : E.W h i = E.W (h+1) i ∩ hyper (G.L h) :=
  (E.tower i).down h hh

def localFlag : F.LocalFlag (Fin N) where
  W := E.W
  L := fun h => coeff (G.L h)
  sub := fun _ hh i => E.subset hh i
  top := by
    intro x hx
    have xd : x ∈ G.Y d := by rw [G.top];exact hx
    obtain ⟨i,hi⟩ := E.cov d le_rfl x xd
    have op : E.W d i ∈ 𝓝[D.X] x := by
      have t : E.W d i ∈ 𝓝[G.Y d] x := (E.tower i).op _ le_rfl _ hi
      rw [G.top] at t
      exact t
    obtain ⟨V,nv,v⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp op
    obtain ⟨O,sub,o,xo⟩ := mem_nhds_iff.mp nv
    exact ⟨i,O,o,xo,fun y h => v ⟨sub h.2,h.1⟩⟩
  point := fun i => (E.tower i).point
  nl := by
    obtain ⟨x,h⟩ := (G.layer 0 (Nat.zero_le d)).ne
    obtain ⟨i,hi⟩ := E.cov 0 (Nat.zero_le d) x h
    exact ⟨i,x,hi⟩
  down := fun h hh i => by rw [E.lower hh i];exact inter_subset_left
  van := by
    intro h hh i x hx
    have sub := E.subset (le_of_lt hh) i hx
    rw [E.lower hh i] at hx
    exact (F.zero_iff sub _).mpr hx.2
  extend := by
    intro h hh m i
    rw [E.lower hh i]
    exact ((E.tower i).seq h hh).extend (m+1)
  divide := by
    intro h hh m i j f hf van
    apply ((E.tower i).seq h hh).divide _ inter_subset_left
      (((E.tower i).op (h+1) hh).inter ((E.tower j).op (h+1) hh)) m f hf
    intro x hx
    apply van
    rw [E.lower hh i,E.lower hh j]
    exact ⟨⟨hx.1.1,hx.2⟩,hx.1.2,hx.2⟩
  cancel := by
    intro h hh m i j k f hf van
    exact ((E.tower i).seq h hh).cancel _ (fun _ hx => hx.1.1)
      ((((E.tower i).op (h+1) hh).inter ((E.tower j).op (h+1) hh)).inter
        ((E.tower k).op (h+1) hh)) m f hf van
end Atlas
end Flag

/-- Only the finite-dimensionality of one fixed degree of Cech
cohomology remains. There is no uniform bound in the twist parameter. -/
def InitialFinite (F : Frame D) : Prop :=
  ∀ (j : ℕ) (Y : Set (HSpace n)), j ≤ d → Y ⊆ D.X → Layer Y j →
    ∀ (N : ℕ) (W : Fin N → Set (HSpace n)), (∀ i, W i ⊆ Y) →
      (∀ i, LocalOpen Y (W i)) → (∀ y ∈ Y, ∃ i, y ∈ W i) →
      (∀ i, Room D Y j (W i)) →
      FiniteDimensional ℂ (↥(B (F.space 0) W) ⧸ LinearMap.range (diff (F.restricts 0) W))

theorem reduce_H3
    (fin : ∀ (n d r : ℕ) (D : Bundle n d r), ∃ F : Frame D, InitialFinite F) :
    DenseProjection.Twisted := by
  apply Frame.to_target
  intro n k r D
  obtain ⟨F,hF⟩ := fin n (k+1) r D
  obtain ⟨G⟩ := Flag.exists_flag (layer_of_smooth D.smooth)
  obtain ⟨N,⟨E⟩⟩ := G.finite_atlas F
  refine ⟨F,N,E.localFlag,?_⟩
  intro h hh
  exact hF (h+1) _ hh (G.ambient hh) (G.layer _ hh) N (E.W (h+1))
    (fun i => (E.tower i).sub _ hh) (fun i => (E.tower i).op _ hh)
    (E.cov _ hh) (fun i => (E.tower i).room _ hh)

end
end FlagCech

end

section

open Set Filter Function MeasureTheory Metric Complex
open scoped Topology ContDiff Interval Real
noncomputable section
namespace RectSplit

def xy (x y : ℝ) : ℂ := (x:ℂ) + (y:ℂ)*I

@[simp] lemma xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] lemma xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]

def box (a b c d : ℝ) : Set ℂ := Icc a b ×ℂ Icc c d
def innerBox (a b c d : ℝ) : Set ℂ := Ioo a b ×ℂ Ioo c d

def border (a b c d : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in a..b, f (xy x c)) - (∫ x : ℝ in a..b, f (xy x d)) +
    I * (∫ y : ℝ in c..d, f (xy b y)) - I * (∫ y : ℝ in c..d, f (xy a y))

variable {a b c d : ℝ} {z : ℂ}
lemma corner (w : ℂ) (hw : w.im < 0) : log (I*w) = log I + log w := by
  have wn : w ≠ 0 := by intro h;rw [h] at hw;exact lt_irrefl _ hw
  apply (log_mul_eq_add_log_iff I_ne_zero wn).mpr
  rw [arg_I]
  have t := arg_neg_iff.mpr hw
  have h := neg_pi_lt_arg w
  constructor <;> linarith [Real.pi_pos]

lemma log_edge {f : ℂ → ℂ} {v σ : ℂ}
    (hf : ∀ w, HasDerivAt f v w)
    (hs : ∀ t ∈ uIcc a b, 0 < (σ * f t).re) :
    v * (∫ t : ℝ in a..b, (f t)⁻¹) = log (σ * f b) - log (σ * f a) := by
  have sl (t : ℝ) (ht : t ∈ uIcc a b) : σ * f t ∈ slitPlane := Or.inl (hs t ht)
  have iv : IntervalIntegrable (fun t : ℝ => v * (f t)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have nz := right_ne_zero_of_mul (slitPlane_ne_zero (sl t ht))
    have ct := (hf (t:ℂ)).continuousAt.comp Complex.continuous_ofReal.continuousAt
    exact (continuousAt_const.mul (ct.inv₀ nz)).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => log (σ * f s)) _ iv
  intro t ht
  have nz := left_ne_zero_of_mul (slitPlane_ne_zero (sl t ht))
  have h := (((hf (t:ℂ)).const_mul σ).clog (sl t ht)).comp_ofReal
  rw [mul_div_mul_left _ _ nz,div_eq_mul_inv] at h
  exact h

lemma horizontal (y : ℝ) (σ : ℂ)
    (hs : ∀ t ∈ uIcc a b, 0 < (σ * (xy t y - z)).re) :
    (∫ t : ℝ in a..b, (xy t y - z)⁻¹) =
      log (σ * (xy b y - z)) - log (σ * (xy a y - z)) := by
  have e := log_edge (a:=a) (b:=b) (σ:=σ) (f:=fun u => u + y*I - z) (v:=1)
    (fun w => ((hasDerivAt_id' w).add_const _).sub_const _) hs
  rw [one_mul] at e
  exact e

lemma vertical (x : ℝ) (σ : ℂ)
    (hs : ∀ t ∈ uIcc c d, 0 < (σ * (xy x t - z)).re) :
    I * (∫ t : ℝ in c..d, (xy x t - z)⁻¹) =
      log (σ * (xy x d - z)) - log (σ * (xy x c - z)) := by
  apply log_edge (a:=c) (b:=d) (σ:=σ) (f:=fun u => (x:ℂ) + u*I - z) (v:=I) _ hs
  intro w
  simpa only [one_mul] using ((((hasDerivAt_id' w).mul_const I).const_add (x:ℂ)).sub_const z)

lemma winding (hz : z ∈ innerBox a b c d) :
    border a b c d (fun w => (w-z)⁻¹) = 4 * log I := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hz
  have bot := horizontal (a:=a) (b:=b) (z:=z) c I (by
    intro t _
    simp; linarith)
  have top := horizontal (a:=a) (b:=b) (z:=z) d (-I) (by
    intro t _
    simp; linarith)
  have lft := vertical (c:=c) (d:=d) (z:=z) a (-1) (by
    intro t _
    simp; linarith)
  have rgt := vertical (c:=c) (d:=d) (z:=z) b 1 (by
    intro t _
    simp; linarith)
  have h0 := corner (I * (xy a c-z)) (by simp; linarith)
  have h1 := corner (xy b c-z) (by simp; linarith)
  have h2 := corner (-I * (xy b d-z)) (by simp; linarith)
  have h3 := corner (-(xy a d-z)) (by simp; linarith)
  simp only [← mul_assoc,I_mul_I,one_mul,mul_neg,neg_mul,neg_neg] at h0 h2 h3 lft rgt top
  unfold border
  rw [bot,top,rgt,lft]
  linear_combination h0 + h1 + h2 + h3

lemma wind_ne : (4:ℂ) * log I ≠ 0 := by
  rw [log_I]
  exact mul_ne_zero (by norm_num) (mul_ne_zero
    (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') (by norm_num)) I_ne_zero)

def kernel (f : ℂ → ℂ) (z w : ℂ) := f w * (w-z)⁻¹

lemma edge_difference {s t : ℝ} (p : ℝ → ℂ) (cp : Continuous p)
    (step : ∀ x ∈ uIcc s t, p x ∈ box a b c d ∧ p x ≠ z)
    {f : ℂ → ℂ} (cf : ContinuousOn f (box a b c d)) :
    (∫ x : ℝ in s..t, dslope f z (p x)) =
      (∫ x : ℝ in s..t, kernel f z (p x)) - f z * (∫ x : ℝ in s..t, (p x-z)⁻¹) := by
  have ci : ContinuousOn (fun x => (p x-z)⁻¹) (uIcc s t) :=
    (cp.continuousOn.sub continuousOn_const).inv₀
      (fun x hx => sub_ne_zero.mpr (step x hx).2)
  have i1 : IntervalIntegrable (fun x => kernel f z (p x)) volume s t :=
    ((cf.comp cp.continuousOn (fun x hx => (step x hx).1)).mul ci).intervalIntegrable
  have i2 : IntervalIntegrable (fun x => f z * (p x-z)⁻¹) volume s t :=
    (continuousOn_const.mul ci).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub i1 i2]
  apply intervalIntegral.integral_congr
  intro x hx
  change dslope f z (p x) = kernel f z (p x) - f z * (p x - z)⁻¹
  rw [dslope_of_ne _ (step x hx).2,slope_def_field,kernel,div_eq_mul_inv,sub_mul]

lemma border_zero (ab : a ≤ b) (cd : c ≤ d)
    {f : ℂ → ℂ} (df : DifferentiableOn ℂ f (box a b c d)) :
    border a b c d f = 0 := by
  have e := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (xy a c) (xy b d)
    (by rwa [xy_re,xy_re,xy_im,xy_im,uIcc_of_le ab,uIcc_of_le cd])
  simp only [xy_re,xy_im,smul_eq_mul] at e
  exact e

lemma box_nhds (hz : z ∈ innerBox a b c d) : box a b c d ∈ 𝓝 z := by
  apply mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz)
  exact fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩

lemma edge_h (hz : z ∈ innerBox a b c d) {y} (hy : y = c ∨ y = d) :
    ∀ x ∈ uIcc a b, xy x y ∈ box a b c d ∧ xy x y ≠ z := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hz
  rw [uIcc_of_le (ha.trans hb).le]
  intro x hx
  constructor
  · rw [box,mem_reProdIm,xy_re,xy_im]
    exact ⟨hx,by rcases hy with rfl|rfl <;> constructor <;> linarith⟩
  · intro e
    have t := congrArg im e
    rw [xy_im] at t
    rcases hy with h|h <;> linarith

lemma edge_v (hz : z ∈ innerBox a b c d) {x} (hx : x = a ∨ x = b) :
    ∀ y ∈ uIcc c d, xy x y ∈ box a b c d ∧ xy x y ≠ z := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hz
  rw [uIcc_of_le (hc.trans hd).le]
  intro y hy
  constructor
  · rw [box,mem_reProdIm,xy_re,xy_im]
    exact ⟨by rcases hx with rfl|rfl <;> constructor <;> linarith,hy⟩
  · intro e
    have t := congrArg re e
    rw [xy_re] at t
    rcases hx with h|h <;> linarith

/-- Cauchy's formula on a rectangle, with normalization by four
quarter turns. The only complex integral theorem needed is Goursat. -/
lemma cauchy (hz : z ∈ innerBox a b c d) {f : ℂ → ℂ} (df : DifferentiableOn ℂ f (box a b c d)) :
    border a b c d (kernel f z) = (4*log I) * f z := by
  have t := border_zero (hz.1.1.trans hz.1.2).le (hz.2.1.trans hz.2.2).le
    ((Complex.differentiableOn_dslope (box_nhds hz)).mpr df)
  have w := winding hz
  unfold border at t w ⊢
  rw [edge_difference (fun x => xy x c) (by unfold xy;fun_prop) (edge_h hz (Or.inl rfl)) df.continuousOn,
    edge_difference (fun x => xy x d) (by unfold xy;fun_prop) (edge_h hz (Or.inr rfl)) df.continuousOn,
    edge_difference (xy b) (by unfold xy;fun_prop) (edge_v hz (Or.inr rfl)) df.continuousOn,
    edge_difference (xy a) (by unfold xy;fun_prop) (edge_v hz (Or.inl rfl)) df.continuousOn] at t
  linear_combination t + f z * w

end RectSplit
end

end

section

open Set Filter Function MeasureTheory Metric Complex
open scoped Topology ContDiff Interval Real
noncomputable section
namespace RectSplit
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    {a b c d s m M : ℝ}

lemma segment_param {F : A × ℂ → ℂ} {x : A} (ab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∀ᶠ w in 𝓝 (x,(t:ℂ)), DifferentiableAt ℂ F w) :
    DifferentiableAt ℂ (fun y => ∫ t : ℝ in a..b, F (y,t)) x := by
  let G (w : A × ℂ) := (w.1,(↑(b-a):ℂ) * w.2 + ↑a)
  have d : DifferentiableAt ℂ (fun y => ∫ t : ℝ in (0:ℝ)..1, (F ∘ G) (y,t)) x := by
    apply FlagCech.param_integral
    intro t ht
    have u : (b-a)*t + a ∈ Icc a b := by
      constructor <;> nlinarith [ht.1,ht.2]
    have cg : ContinuousAt G (x,(t:ℂ)) := by unfold G;fun_prop
    have e := h _ u
    rw [Complex.ofReal_add,Complex.ofReal_mul] at e
    filter_upwards [cg.eventually e] with w hw
    exact hw.comp w (show DifferentiableAt ℂ G w by unfold G;fun_prop)
  apply (d.const_smul (↑(b-a):ℂ)).congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  have p := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1)
    (fun t => F (y,(t:ℂ))) (b-a) a
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.real_smul] at p
  exact p.symm

def move (L : A →L[ℂ] ℂ) (e y : A) (z : ℂ) : A := y + (z - L y) • e
def C (L : A →L[ℂ] ℂ) (e : A) (g : A → ℂ) (p : ℂ → ℂ) (a b : ℝ) (y : A) :=
  ∫ t : ℝ in a..b, kernel (g ∘ move L e y) (L y) (p t)

variable {L : A →L[ℂ] ℂ} {e : A} {S : Set A} {g : A → ℂ} {y : A}

lemma piece (op : IsOpen S) (dg : DifferentiableOn ℂ g S)
    {p : ℂ → ℂ} (dp : Differentiable ℂ p) (ab : a ≤ b)
    (ok : ∀ t ∈ Icc a b, move L e y (p t) ∈ S ∧ p t ≠ L y) :
    DifferentiableAt ℂ (C L e g p a b) y := by
  let k (w : A × ℂ) := p w.2 - L w.1
  let f (w : A × ℂ) := move L e w.1 (p w.2)
  let F (w : A × ℂ) := g (f w) * (k w)⁻¹
  have dk : Differentiable ℂ k := by unfold k;fun_prop
  have df : Differentiable ℂ f := by unfold f move;fun_prop
  apply segment_param (F:=F) ab
  intro t ht
  have m : f (y,(t:ℂ)) ∈ S := (ok t ht).1
  have n : k (y,(t:ℂ)) ≠ 0 := sub_ne_zero.mpr (ok t ht).2
  filter_upwards [(df _).continuousAt.preimage_mem_nhds (op.mem_nhds m),
    (dk _).continuousAt.eventually_ne n] with w hw ne
  exact (((dg _ hw).differentiableAt (op.mem_nhds hw)).comp w (df w)).mul ((dk w).inv ne)

def minusPart (L : A →L[ℂ] ℂ) (e : A) (g : A → ℂ) (a b c d : ℝ) (y : A) :=
  (C L e g (fun w => w + c*I) a b y - C L e g (fun w => w + d*I) a b y +
    I * C L e g (fun w => ↑b + w*I) c d y) / (4*log I)
def plusPart (L : A →L[ℂ] ℂ) (e : A) (g : A → ℂ) (a c d : ℝ) (y : A) :=
  (I * C L e g (fun w => ↑a + w*I) c d y) / (4*log I)

lemma minus_diff (op : IsOpen S) (dg : DifferentiableOn ℂ g S) (ab : a ≤ b)
    (cd : c ≤ d) (ok : ∀ z ∈ box a b c d, move L e y z ∈ S)
    (le : (L y).re < b) (lo : c < (L y).im) (hi : (L y).im < d) :
    DifferentiableAt ℂ (minusPart L e g a b c d) y := by
  have bot := piece (L:=L) (e:=e) (y:=y) op dg
    (p:=fun w => w + c*I) (by fun_prop) ab (by
      intro t ht
      change move L e y (xy t c) ∈ S ∧ xy t c ≠ L y
      refine ⟨ok _ ?_,fun eq => lo.ne ?_⟩
      · rw [box,mem_reProdIm,xy_re,xy_im]
        exact ⟨ht,left_mem_Icc.mpr cd⟩
      · exact (xy_im t c).symm.trans (congrArg im eq))
  have top := piece (L:=L) (e:=e) (y:=y) op dg
    (p:=fun w => w + d*I) (by fun_prop) ab (by
      intro t ht
      change move L e y (xy t d) ∈ S ∧ xy t d ≠ L y
      refine ⟨ok _ ?_,fun eq => hi.ne' ?_⟩
      · rw [box,mem_reProdIm,xy_re,xy_im]
        exact ⟨ht,right_mem_Icc.mpr cd⟩
      · exact (xy_im t d).symm.trans (congrArg im eq))
  have rgt := piece (L:=L) (e:=e) (y:=y) op dg
    (p:=fun w => ↑b + w*I) (by fun_prop) cd (by
      intro t ht
      change move L e y (xy b t) ∈ S ∧ xy b t ≠ L y
      refine ⟨ok _ ?_,fun eq => le.ne' ?_⟩
      · rw [box,mem_reProdIm,xy_re,xy_im]
        exact ⟨right_mem_Icc.mpr ab,ht⟩
      · exact (xy_re b t).symm.trans (congrArg re eq))
  unfold minusPart
  simp only [div_eq_mul_inv]
  exact ((bot.sub top).add (rgt.const_mul I)).mul_const (4*log I)⁻¹

lemma plus_diff (op : IsOpen S) (dg : DifferentiableOn ℂ g S) (ab : a ≤ b)
    (cd : c ≤ d) (ok : ∀ z ∈ box a b c d, move L e y z ∈ S)
    (ge : a < (L y).re) :
    DifferentiableAt ℂ (plusPart L e g a c d) y := by
  have lft := piece (L:=L) (e:=e) (y:=y) op dg
    (p:=fun w => ↑a + w*I) (by fun_prop) cd (by
      intro t ht
      change move L e y (xy a t) ∈ S ∧ xy a t ≠ L y
      refine ⟨ok _ ?_,fun eq => ge.ne ?_⟩
      · rw [box,mem_reProdIm,xy_re,xy_im]
        exact ⟨left_mem_Icc.mpr ab,ht⟩
      · exact (xy_re a t).symm.trans (congrArg re eq))
  unfold plusPart
  simp only [div_eq_mul_inv]
  exact (lft.const_mul I).mul_const (4*log I)⁻¹

omit [FiniteDimensional ℂ A] in
lemma decompose (dg : DifferentiableOn ℂ g S)
    (ok : ∀ z ∈ box a b c d, move L e y z ∈ S)
    (hz : L y ∈ innerBox a b c d) :
    minusPart L e g a b c d y - plusPart L e g a c d y = g y := by
  have d : DifferentiableOn ℂ (g ∘ move L e y) (box a b c d) :=
    dg.comp (show Differentiable ℂ (move L e y) by unfold move;fun_prop).differentiableOn ok
  have cauch := cauchy hz d
  have my : move L e y (L y) = y := by simp [move]
  rw [comp_apply,my] at cauch
  unfold minusPart plusPart
  rw [← sub_div]
  exact (div_eq_iff wind_ne).mpr (cauch.trans (mul_comm _ _))

lemma thicken_segment (mM : m ≤ M) {V : Set ℂ} (op : IsOpen V)
    (seg : ∀ t ∈ Icc m M, xy s t ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ box (s-δ) (s+δ) (m-δ) (M+δ) ⊆ V := by
  let f (w : ℝ × ℝ × ℝ) := xy (s+w.2.1) (w.1+w.2.2)
  have cf : Continuous f := by unfold f xy;fun_prop
  have sub : Icc m M ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ f ⁻¹' V := by
    rintro ⟨t,w⟩ ⟨ht,(rfl : w = 0)⟩
    simpa [f] using seg t ht
  obtain ⟨A,B,_,opB,ia,zb,inV⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton (op.preimage cf) sub
  obtain ⟨δ,pos,bd⟩ := nhds_basis_closedBall.mem_iff.mp (opB.mem_nhds (zb (mem_singleton _)))
  refine ⟨δ,pos,?_⟩
  intro z hz
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hz
  let t := max m (min M z.im)
  have ht : t ∈ Icc m M := ⟨le_max_left _ _,max_le mM (min_le_left _ _)⟩
  have ty : |z.im-t| ≤ δ := by
    have ha : t ≤ z.im+δ := max_le (by linarith) ((min_le_right M z.im).trans (by linarith))
    have hb : z.im-δ ≤ t := (le_min (show z.im-δ ≤ M by linarith) (by linarith)).trans
      (le_max_right m (min M z.im))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have w : (z.re-s,z.im-t) ∈ B := by
    apply bd
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,ty⟩
  have y : f (t,z.re-s,z.im-t) ∈ V := inV
    (show (t,z.re-s,z.im-t) ∈ A ×ˢ B from ⟨ia ht,w⟩)
  simpa [f,xy] using y

/-- Split one additive jump across a real cut of a rectangular box.
The form L may also be a rotated coordinate. -/
theorem jump {K : Set A} (ck : IsCompact K) (mM : m ≤ M)
    (bounds : ∀ x ∈ K, (L x).im ∈ Icc m M)
    (op : IsOpen S) (dg : DifferentiableOn ℂ g S)
    (slice : ∀ x ∈ K, ∀ t ∈ Icc m M, move L e x (xy s t) ∈ S) :
    ∃ (U V : Set A) (f h : A → ℂ), IsOpen U ∧ IsOpen V ∧
      K ∩ {x | (L x).re ≤ s} ⊆ U ∧ K ∩ {x | s ≤ (L x).re} ⊆ V ∧
      U ∩ V ⊆ S ∧ DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ h V ∧
      ∀ x ∈ U ∩ V, f x - h x = g x := by
  let q (w : A × ℂ) := move L e w.1 w.2
  have cq : Continuous q := by unfold q move;fun_prop
  have ci : Continuous (xy s) := by unfold xy;fun_prop
  have all : K ×ˢ ((xy s) '' Icc m M) ⊆ q ⁻¹' S := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    obtain ⟨t,ht,rfl⟩ := hz
    exact slice x hx t ht
  obtain ⟨W,T,ow,ot,kw,it,qq⟩ := generalized_tube_lemma ck
    (isCompact_Icc.image ci) (op.preimage cq) all
  obtain ⟨δ,pos,rect⟩ := thicken_segment (s:=s) mM ot (fun t ht => it ⟨t,ht,rfl⟩)
  let a := s-δ
  let b := s+δ
  let c := m-δ
  let d := M+δ
  let Z := W ∩ {x | (L x).im ∈ Ioo c d}
  let U := Z ∩ {x | (L x).re < b}
  let V := Z ∩ {x | a < (L x).re}
  have ab : a < s := sub_lt_self _ pos
  have sb : s < b := lt_add_of_pos_right _ pos
  have cd : c ≤ d := by unfold c d; linarith
  have OZ : IsOpen Z := ow.inter (isOpen_Ioo.preimage (continuous_im.comp L.continuous))
  have reL := continuous_re.comp L.continuous
  have kz : K ⊆ Z := fun x hx =>
    ⟨kw hx,(sub_lt_self _ pos).trans_le (bounds x hx).1,
      (bounds x hx).2.trans_lt (lt_add_of_pos_right _ pos)⟩
  have ok (x) (hx : x ∈ Z) (z) (hz : z ∈ box a b c d) : move L e x z ∈ S :=
    qq (show (x,z) ∈ W ×ˢ T from ⟨hx.1,rect hz⟩)
  have both (x) (hx : x ∈ U ∩ V) : L x ∈ innerBox a b c d :=
    ⟨⟨hx.2.2,hx.1.2⟩,hx.1.1.2⟩
  refine ⟨U,V,minusPart L e g a b c d,plusPart L e g a c d,
    OZ.inter (isOpen_lt reL continuous_const),OZ.inter (isOpen_lt continuous_const reL),
    fun x h => ⟨kz h.1,lt_of_le_of_lt h.2 sb⟩,fun x h => ⟨kz h.1,lt_of_lt_of_le ab h.2⟩,
    ?_,?_,?_,fun x hx => decompose dg (ok x hx.1.1) (both x hx)⟩
  · intro x hx
    have t := ok x hx.1.1 (L x) (mem_of_mem_nhds (box_nhds (both x hx)))
    simpa [move] using t
  · intro x hx
    exact (minus_diff op dg (ab.trans sb).le cd (ok x hx.1) hx.2 hx.1.2.1
      hx.1.2.2).differentiableWithinAt
  · intro x hx
    exact (plus_diff op dg (ab.trans sb).le cd (ok x hx.1) hx.2).differentiableWithinAt

end RectSplit
end

end

section

open Set Filter Function Complex
open scoped Topology
open OMA.S_wp_hodge_conjecture
noncomputable section
namespace RectSplit

/-- Stability on some neighbourhood of the compact set. -/
def Stable {X : Type} [TopologicalSpace X] (P : Set X → Prop) :=
  ∀ K, P K → ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ S ⊆ V, P S

lemma coordinate {X : Type} [TopologicalSpace X] {P : Set X → Prop}
    (stable : Stable P) {K : Set X} (ck : IsCompact K)
    {R : X → ℝ} (cr : Continuous R) {a b : ℝ} (ab : a ≤ b)
    (bounds : ∀ x ∈ K, R x ∈ Icc a b)
    (base : ∀ t ∈ Icc a b, P (K ∩ {x | R x = t}))
    (step : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      P (K ∩ {x | R x ≤ u}) → P (K ∩ {x | R x ∈ Icc u v}) →
      P (K ∩ {x | R x ≤ v})) : P K := by
  have neighborhoods (t : Icc a b) : ∃ U : Set ℝ, IsOpen U ∧ t.val ∈ U ∧
      ∀ u v, Icc u v ⊆ U → P (K ∩ {x | R x ∈ Icc u v}) := by
    obtain ⟨V,op,sub,thick⟩ := stable _ (base _ t.property)
    let U := (R '' (K ∩ Vᶜ))ᶜ
    have o : IsOpen U := ((ck.inter_right op.isClosed_compl).image cr).isClosed.isOpen_compl
    refine ⟨U,o,?_,?_⟩
    · rintro ⟨x,hx,e⟩
      exact hx.2 (sub ⟨hx.1,e⟩)
    · intro u v h
      apply thick
      intro x hx
      by_contra n
      exact h hx.2 ⟨x,⟨hx.1,n⟩,rfl⟩
  choose V op mem good using neighborhoods
  obtain ⟨t,z,mono,⟨n,hn⟩,small⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (c:=fun t => Subtype.val ⁻¹' V t) ab (fun t => (op t).preimage continuous_subtype_val)
    (fun t _ => mem_iUnion.mpr ⟨t,mem t⟩)
  have all (m : ℕ) : P (K ∩ {x | R x ≤ (t m).val}) := by
    induction m with
    | zero =>
      rw [z]
      obtain ⟨U,_,sub,th⟩ := stable _ (base a (left_mem_Icc.mpr ab))
      exact th _ (fun x hx => sub ⟨hx.1,le_antisymm hx.2 (bounds _ hx.1).1⟩)
    | succ m ih =>
      obtain ⟨i,hi⟩ := small m
      apply step (t m) _ (t m).property.1 (mono (Nat.le_succ m)) (t (m+1)).property.2 ih
      apply good i
      intro t' h
      exact hi (show (⟨t',⟨(t m).property.1.trans h.1,h.2.trans (t (m+1)).property.2⟩⟩ :
        Icc a b) ∈ Icc (t m) (t (m+1)) from ⟨h.1,h.2⟩)
  have p := all n
  rw [hn n le_rfl,inter_eq_left.mpr (show K ⊆ {x | R x ≤ b} from fun x hx =>
    (bounds x hx).2)] at p
  exact p

abbrev Axis (h : ℕ) := Fin h × Bool
abbrev Corners (h : ℕ) := Axis h → ℝ
variable {h : ℕ}

def form (j : Axis h) : HChartSpace h →L[ℂ] ℂ :=
  let p : HChartSpace h →L[ℂ] ℂ := ContinuousLinearMap.proj j.1
  if j.2 then (-I : ℂ) • p else p

def dir (j : Axis h) : HChartSpace h := Pi.single j.1 (if j.2 then I else 1)

def realPart (x : HChartSpace h) (j : Axis h) := (form j x).re
def assemble (u : Corners h) (i : Fin h) := xy (u (i,false)) (u (i,true))

@[simp] lemma form_false (i : Fin h) (x : HChartSpace h) : form (i,false) x = x i := rfl
@[simp] lemma form_true (i : Fin h) (x : HChartSpace h) : form (i,true) x = -I * x i := rfl
@[simp] lemma real_false (i : Fin h) (x : HChartSpace h) : realPart x (i,false) = (x i).re := rfl
@[simp] lemma real_true (i : Fin h) (x : HChartSpace h) : realPart x (i,true) = (x i).im := by
  simp [realPart]

lemma assemble_real (x : HChartSpace h) : assemble (realPart x) = x := by
  funext i
  simp [assemble,xy]

lemma real_assemble (u : Corners h) : realPart (assemble u) = u := by
  funext j
  rcases j with ⟨i,_|_⟩ <;> simp [assemble]

def block (l u : Corners h) := {x : HChartSpace h | realPart x ∈ Icc l u}

lemma block_eq (l u : Corners h) : block l u = assemble '' Icc l u := by
  ext x
  constructor
  · exact fun hx => ⟨_,hx,assemble_real x⟩
  · rintro ⟨w,hw,rfl⟩
    unfold block
    simpa only [mem_ofPred,real_assemble] using hw

lemma compact_block (l u : Corners h) : IsCompact (block l u) := by
  rw [block_eq]
  apply isCompact_Icc.image
  exact continuous_pi (fun i => by unfold assemble xy;fun_prop)

def varied (u : Corners h) (j : Axis h) (t : ℝ) (k : Axis h) : ℝ :=
  if j = k then t else u k

lemma fix_one (l u : Corners h) (j : Axis h) {t : ℝ} (ht : t ∈ Icc (l j) (u j)) :
    block l u ∩ {x | realPart x j = t} = block (varied l j t) (varied u j t) := by
  ext x
  constructor
  · rintro ⟨hx,e⟩
    change realPart x j = t at e
    constructor
    · intro k
      by_cases w : j = k
      · subst k
        simp [varied,e]
      · simpa [varied,w] using hx.1 k
    · intro k
      by_cases w : j = k
      · subst k
        simp [varied,e]
      · simpa [varied,w] using hx.2 k
  · intro hx
    have e : realPart x j = t := by
      exact le_antisymm (by simpa [varied] using hx.2 j) (by simpa [varied] using hx.1 j)
    refine ⟨⟨?_,?_⟩,e⟩
    · intro k
      by_cases w : j = k
      · subst k
        rw [e]
        exact ht.1
      · simpa [varied,w] using hx.1 k
    · intro k
      by_cases w : j = k
      · subst k
        rw [e]
        exact ht.2
      · simpa [varied,w] using hx.2 k

def twin (j : Axis h) : Axis h := (j.1,!j.2)
lemma im_twin (x : HChartSpace h) (j : Axis h) :
    (form j x).im = if j.2 then -realPart x (twin j) else realPart x (twin j) := by
  rcases j with ⟨i,_|_⟩ <;> simp [twin]

lemma evaluate_dir (j : Axis h) : form j (dir j) = 1 := by
  rcases j with ⟨i,_|_⟩ <;> simp [dir]

lemma move_eq (j : Axis h) (x : HChartSpace h) (z : ℂ) :
    form j (move (form j) (dir j) x z) = z := by
  rw [move,map_add,map_smul,evaluate_dir,smul_eq_mul,mul_one]
  ring

lemma move_other {j k : Axis h} (jk : k ≠ j) (jt : k ≠ twin j)
    (x : HChartSpace h) (z : ℂ) :
    realPart (move (form j) (dir j) x z) k = realPart x k := by
  have n : k.1 ≠ j.1 := by
    intro e
    rcases j with ⟨i,b⟩
    rcases k with ⟨a,c⟩
    change a = i at e
    subst a
    cases b <;> cases c <;> simp [twin] at jk jt
  have ez : form k (dir j) = 0 := by
    rcases k with ⟨i,_|_⟩ <;> change i ≠ j.1 at n <;> simp [dir,Pi.single_eq_of_ne n]
  rw [realPart,move,map_add,map_smul,ez,smul_zero,add_zero]
  rfl

lemma face {l u : Corners h} (lu : l ≤ u) (j : Axis h) :
    ∃ m M, m ≤ M ∧ (∀ x ∈ block l u, (form j x).im ∈ Icc m M) ∧
      ∀ x ∈ block l u, ∀ s ∈ Icc (l j) (u j), ∀ t ∈ Icc m M,
        move (form j) (dir j) x (xy s t) ∈ block l u ∩ {y | realPart y j = s} := by
  let m := if j.2 then -u (twin j) else l (twin j)
  let M := if j.2 then -l (twin j) else u (twin j)
  have unit (x : HChartSpace h) :
      (form j x).im ∈ Icc m M ↔ realPart x (twin j) ∈ Icc (l (twin j)) (u (twin j)) := by
    rw [im_twin]
    unfold m M
    split <;> simp [and_comm]
  refine ⟨m,M,?_,fun x h => (unit x).mpr ⟨h.1 _,h.2 _⟩,?_⟩
  · unfold m M
    split
    · exact neg_le_neg (lu _)
    · exact lu _
  · intro x hx s hs t ht
    let y := move (form j) (dir j) x (xy s t)
    have own : realPart y j = s := by rw [realPart,show form j y = _ from move_eq _ _ _,xy_re]
    have all (k : Axis h) : realPart y k ∈ Icc (l k) (u k) := by
      by_cases h1 : k = j
      · rw [h1,own];exact hs
      by_cases h2 : k = twin j
      · rw [h2,← unit,show form j y = xy s t from move_eq _ _ _,xy_im];exact ht
      rw [show realPart y k = _ from move_other h1 h2 x (xy s t)]
      exact ⟨hx.1 _,hx.2 _⟩
    exact ⟨⟨fun k => (all k).1,fun k => (all k).2⟩,own⟩


def CanJoin (P : Set (HChartSpace h) → Prop) :=
  ∀ (K : Set (HChartSpace h)), IsCompact K → ∀ (L : HChartSpace h →L[ℂ] ℂ)
    (e : HChartSpace h) (s m M : ℝ), m ≤ M → (∀ x ∈ K, (L x).im ∈ Icc m M) →
    (∀ x ∈ K, ∀ t ∈ Icc m M, move L e x (xy s t) ∈ K ∩ {y | (L y).re = s}) →
    P (K ∩ {x | (L x).re ≤ s}) → P (K ∩ {x | s ≤ (L x).re}) → P K

lemma stable_mono {P : Set (HChartSpace h) → Prop} (st : Stable P)
    {K T : Set (HChartSpace h)} (pk : P K) (s : T ⊆ K) : P T := by
  obtain ⟨_,_,u,v⟩ := st K pk
  exact v _ (s.trans u)

theorem by_boxes {P : Set (HChartSpace h) → Prop} (st : Stable P) (join : CanJoin P)
    {l u : Corners h} (lu : l ≤ u) (pt : ∀ x ∈ block l u, P {x}) : P (block l u) := by
  suffices ∀ (J : Finset (Axis h)) (a b : Corners h), a ≤ b →
      (∀ j ∉ J, a j = b j) → (∀ x ∈ block a b, P {x}) → P (block a b) from
    this Finset.univ l u lu (fun j hj => (hj (Finset.mem_univ j)).elim) pt
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro a b h eq point
    have e : a = b := funext (fun j => eq j (Finset.notMem_empty _))
    subst b
    rw [block_eq,Icc_self,image_singleton] at point ⊢
    exact point _ rfl
  | @insert j J _ ih =>
    intro l u lu fixed point
    have c : Continuous (fun x : HChartSpace h => realPart x j) :=
      continuous_re.comp (form j).continuous
    apply coordinate st (compact_block _ _) c (lu j) (fun x hx => ⟨hx.1 _,hx.2 _⟩)
    · intro t ht
      rw [fix_one l u j ht]
      apply ih
      · intro k
        unfold varied
        split
        · exact le_rfl
        · exact lu k
      · intro k hk
        by_cases h : j = k
        · simp [varied,h]
        · simpa [varied,h] using fixed k (by simp [hk,Ne.symm h])
      · intro x hx
        rw [← fix_one l u j ht] at hx
        exact point x hx.1
    · intro a b la ab bu p q
      let K := block l u ∩ {x | realPart x j ≤ b}
      have ck : IsCompact K := (compact_block l u).inter_right (isClosed_le c continuous_const)
      obtain ⟨m,M,mM,bounds,faceOK⟩ := face lu j
      apply join K ck (form j) (dir j) a m M mM (fun x hx => bounds x hx.1)
      · intro x hx t ht
        obtain ⟨ok,e⟩ := faceOK x hx.1 a ⟨la,ab.trans bu⟩ t ht
        exact ⟨⟨ok,le_trans (le_of_eq e) ab⟩,e⟩
      · exact stable_mono st p (fun _ h => ⟨h.1.1,h.2⟩)
      · exact stable_mono st q (fun _ h => ⟨h.1.1,h.2,h.1.2⟩)

end RectSplit
end

end

section

open Set Filter Function
open scoped Topology
open OMA.S_wp_hodge_conjecture
noncomputable section
namespace RectSplit

variable {h : ℕ} {ι : Type} {V : ι → Set (HChartSpace h)}
  {c : ι → ι → HChartSpace h → ℂ}

structure JumpData (V : ι → Set (HChartSpace h)) (c : ι → ι → HChartSpace h → ℂ) : Prop where
  op : ∀ i, IsOpen (V i)
  diff : ∀ i j x, x ∈ V i ∩ V j → DifferentiableAt ℂ (c i j) x
  coc : ∀ i j k x, x ∈ V i ∩ V j ∩ V k → c i j x + c j k x = c i k x

structure Solves (V : ι → Set (HChartSpace h)) (c : ι → ι → HChartSpace h → ℂ)
    (U : Set (HChartSpace h)) (p : ι → HChartSpace h → ℂ) : Prop where
  op : IsOpen U
  cov : ∀ x ∈ U, ∃ i, x ∈ V i
  diff : ∀ i x, x ∈ U ∩ V i → DifferentiableAt ℂ (p i) x
  eq : ∀ i j x, x ∈ U ∩ V i ∩ V j → p j x - p i x = c i j x

def Solvable (V : ι → Set (HChartSpace h)) (c : ι → ι → HChartSpace h → ℂ)
    (K : Set (HChartSpace h)) :=
  ∃ U p, K ⊆ U ∧ Solves V c U p

lemma solvable_stable : Stable (Solvable V c) := by
  rintro K ⟨U,p,s,g⟩
  exact ⟨U,g.op,s,fun T t => ⟨U,p,t,g⟩⟩

lemma on_one (D : JumpData V c) {x} {i} (hx : x ∈ V i) : Solvable V c {x} := by
  refine ⟨V i,c i,singleton_subset_iff.mpr hx,D.op _,fun _ t => ⟨i,t⟩,D.diff i,?_⟩
  intro j k y hy
  exact sub_eq_of_eq_add' (D.coc i j k y hy).symm

variable {U W : Set (HChartSpace h)} {p q : ι → HChartSpace h → ℂ}

lemma difference (D : JumpData V c) (su : Solves V c U p) (sw : Solves V c W q) :
    ∃ g, DifferentiableOn ℂ g (U ∩ W) ∧
      ∀ x ∈ U ∩ W, ∀ i, x ∈ V i → g x = p i x - q i x := by
  classical
  let g (x) := if t : x ∈ U ∩ W then
    p (su.cov x t.1).choose x - q (su.cov x t.1).choose x else 0
  have e (x) (hx : x ∈ U ∩ W) (i) (hi : x ∈ V i) : g x = p i x - q i x := by
    rw [show g x = _ from dif_pos hx]
    let j := (su.cov x hx.1).choose
    have hj : x ∈ V j := (su.cov x hx.1).choose_spec
    have a := su.eq i j x ⟨⟨hx.1,hi⟩,hj⟩
    have b := sw.eq i j x ⟨⟨hx.2,hi⟩,hj⟩
    change p j x - q j x = p i x - q i x
    linear_combination a - b
  refine ⟨g,?_,e⟩
  intro x hx
  obtain ⟨i,hi⟩ := su.cov x hx.1
  apply DifferentiableAt.differentiableWithinAt
  apply ((su.diff i x ⟨hx.1,hi⟩).sub (sw.diff i x ⟨hx.2,hi⟩)).congr_of_eventuallyEq
  filter_upwards [(su.op.inter sw.op).mem_nhds hx,(D.op i).mem_nhds hi] with y hy h
  exact e y hy i h

lemma shift {A : Set (HChartSpace h)} (su : Solves V c U p)
    {f} (a : IsOpen A) (df : DifferentiableOn ℂ f A) :
    Solves V c (U ∩ A) (fun i x => p i x - f x) := by
  refine ⟨su.op.inter a,fun x h => su.cov x h.1,?_,?_⟩
  · intro i x hx
    exact (su.diff i x ⟨hx.1.1,hx.2⟩).sub ((df x hx.1.2).differentiableAt (a.mem_nhds hx.1.2))
  · intro i j x hx
    rw [sub_sub_sub_cancel_right]
    exact su.eq i j x ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩

lemma combine (D : JumpData V c) (su : Solves V c U p) (sw : Solves V c W q)
    (agree : ∀ x ∈ U ∩ W, ∀ i, x ∈ V i → p i x = q i x) :
    ∃ r, Solves V c (U ∪ W) r := by
  classical
  let r i x := if x ∈ U then p i x else q i x
  have eu (i) (x) (hx : x ∈ U) : r i x = p i x := if_pos hx
  have ew (i) (x) (hx : x ∈ W) (hi : x ∈ V i) : r i x = q i x := by
    by_cases h : x ∈ U
    · exact (eu i x h).trans (agree x ⟨h,hx⟩ i hi)
    · exact if_neg h
  refine ⟨r,su.op.union sw.op,fun x h => h.elim (su.cov x) (sw.cov x),?_,?_⟩
  · rintro i x ⟨hu|hw,hi⟩
    · apply (su.diff i x ⟨hu,hi⟩).congr_of_eventuallyEq
      filter_upwards [su.op.mem_nhds hu] with y hy
      exact eu i y hy
    · apply (sw.diff i x ⟨hw,hi⟩).congr_of_eventuallyEq
      filter_upwards [sw.op.mem_nhds hw,(D.op i).mem_nhds hi] with y hy hh
      exact ew i y hy hh
  · rintro i j x ⟨⟨hu|hw,hi⟩,hj⟩
    · rw [eu _ _ hu,eu _ _ hu]
      exact su.eq i j x ⟨⟨hu,hi⟩,hj⟩
    · rw [ew _ _ hw hj,ew _ _ hw hi]
      exact sw.eq i j x ⟨⟨hw,hi⟩,hj⟩

lemma can_join (D : JumpData V c) : CanJoin (Solvable V c) := by
  rintro K ck L e s m M mM bound good ⟨U,p,ku,su⟩ ⟨W,q,kw,sw⟩
  obtain ⟨g,dg,same⟩ := difference D su sw
  have step (x) (hx : x ∈ K) (t) (ht : t ∈ Icc m M) : move L e x (xy s t) ∈ U ∩ W := by
    obtain ⟨k,h⟩ := good x hx t ht
    exact ⟨ku ⟨k,le_of_eq h⟩,kw ⟨k,ge_of_eq h⟩⟩
  obtain ⟨A,B,f,v,oa,ob,ka,kb,_,df,dv,jump⟩ :=
    RectSplit.jump ck mM bound (su.op.inter sw.op) dg step
  have eq (x) (hx : x ∈ (U ∩ A) ∩ (W ∩ B)) (i) (hi : x ∈ V i) :
      p i x - f x = q i x - v x := by
    have s := same x ⟨hx.1.1,hx.2.1⟩ i hi
    have j := jump x ⟨hx.1.2,hx.2.2⟩
    linear_combination -s - j
  obtain ⟨r,hr⟩ := combine D (shift su oa df) (shift sw ob dv) eq
  refine ⟨_,r,?_,hr⟩
  intro x hx
  rcases le_total (L x).re s with h|h
  · exact Or.inl ⟨ku ⟨hx,h⟩,ka ⟨hx,h⟩⟩
  · exact Or.inr ⟨kw ⟨hx,h⟩,kb ⟨hx,h⟩⟩

theorem additive (D : JumpData V c) {l u : Corners h} (lu : l ≤ u)
    (cover : ∀ x ∈ block l u, ∃ i, x ∈ V i) : Solvable V c (block l u) := by
  apply by_boxes solvable_stable (can_join D) lu
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  exact on_one D hi

open Metric Complex in
theorem additive_ball (D : JumpData V c) {x : HChartSpace h} {ρ : ℝ} (hp : 0 < ρ)
    (cover : ∀ y ∈ closedBall x (2*ρ), ∃ i, y ∈ V i) :
    Solvable V c (closedBall x ρ) := by
  let l j := realPart x j - ρ
  let u j := realPart x j + ρ
  have m : l ≤ u := fun j => by unfold l u;linarith
  have big : block l u ⊆ closedBall x (2*ρ) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have v (j : Axis h) : |realPart y j - realPart x j| ≤ ρ := by
      have a := hy.1 j
      have b := hy.2 j
      unfold l at a
      unfold u at b
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have vr := v (i,false)
    have vi := v (i,true)
    simp only [real_false,real_true] at vr vi
    rw [Pi.sub_apply]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re,sub_im]
    linarith
  apply stable_mono solvable_stable (additive D m (fun y hy => cover y (big hy)))
  intro y hy
  rw [mem_closedBall,dist_eq_norm] at hy
  have v (j : Axis h) : |realPart y j - realPart x j| ≤ ρ := by
    rcases j with ⟨i,_|_⟩
    · exact (abs_re_le_norm ((y-x) i)).trans ((norm_le_pi_norm (y-x) i).trans hy)
    · rw [real_true,real_true]
      exact (abs_im_le_norm ((y-x) i)).trans ((norm_le_pi_norm (y-x) i).trans hy)
  exact ⟨fun j => by unfold l;linarith [(abs_le.mp (v j)).1],
    fun j => by unfold u;linarith [(abs_le.mp (v j)).2]⟩

end RectSplit
end

end

section

open Set Filter Function Metric
open scoped Topology
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {D : Bundle n d r} {Y : Set (HSpace n)} {ι : Type}
  {U : ι → Set (HSpace n)} {i : Fin r}

structure Cover (Y : Set (HSpace n)) (U : ι → Set (HSpace n)) : Prop where
  sub : ∀ j, U j ⊆ Y
  op : ∀ j, LocalOpen Y (U j)
  cov : ∀ y ∈ Y, ∃ j, y ∈ U j

def Trivializes (O : LocalSpace (HSpace n)) (U : ι → Set (HSpace n))
    (T : Set (HSpace n)) :=
  ∀ c : B O U, ∃ p : ι → HSpace n → ℂ, (∀ i, p i ∈ O (T ∩ U i)) ∧
    ∀ i j x, x ∈ T ∩ U i ∩ U j → p j x - p i x = c.val i j x

structure Easy (O : LocalSpace (HSpace n)) (Y S : Set (HSpace n))
    (U : ι → Set (HSpace n)) (V T : Set (HSpace n)) : Prop where
  small : closure S ⊆ V
  large : closure V ⊆ T
  sub : T ⊆ Y
  op : LocalOpen Y V
  op' : LocalOpen Y T
  solve : Trivializes O U T

namespace Frame
variable (F : Frame D)

lemma datum (P : Patch Y (HChartSpace h)) (hd : h ≤ d)
    (cov : Cover Y U) (i : Fin r) (c : B (F.space 0) U) :
    RectSplit.JumpData (fun j => P.domain (U j ∩ D.U i))
      (fun j k => F.value 0 (c.val j k) i ∘ P.p) := by
  constructor
  · exact fun j => P.open_domain ((cov.op j).inter (fun _ hx =>
      mem_nhdsWithin_of_mem_nhds ((D.op i).mem_nhds hx)))
  · intro j k y hy
    exact F.test_component (c.property.1 j k) P (by simpa [HChartSpace] using hd)
      hy.1.1 (((cov.op j).inter (cov.op k)) _ ⟨hy.1.2.1,hy.2.2.1⟩) hy.1.2.2
  · intro j k l y hy
    have e := c.property.2.2 j k l (projPt (P.p y))
      ⟨⟨hy.1.1.2.1,hy.1.2.2.1⟩,hy.2.2.1⟩
    simp only [comp_apply,value,← mul_add,e]

lemma ball_split (P : Patch Y (HChartSpace h)) (hd : h ≤ d) (sy : Y ⊆ D.X)
    (cov : Cover Y U) {u : HChartSpace h} {ρ : ℝ} (pos : 0 < ρ)
    (sub : closedBall u (2*ρ) ⊆ P.domain (D.U i)) :
    Trivializes (F.space 0) U (P.map '' ball u ρ) := by
  intro c
  let V (j) := P.domain (U j ∩ D.U i)
  have cover (y) (hy : y ∈ closedBall u (2*ρ)) : ∃ j, y ∈ V j := by
    obtain ⟨j,hj⟩ := cov.cov _ (P.sub y (sub hy).1)
    exact ⟨j,(sub hy).1,hj,(sub hy).2⟩
  obtain ⟨W,p,s,sol⟩ := RectSplit.additive_ball (F.datum P hd cov i c) pos cover
  let T := P.map '' ball u ρ
  have b : ball u ρ ⊆ P.domain (D.U i) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans sub
  have bu : ball u ρ ⊆ P.U := fun _ h => (b h).1
  have op : LocalOpen Y T := fun _ hy => P.open_image isOpen_ball bu hy
  have ti : T ⊆ D.U i := by
    rintro _ ⟨y,hy,rfl⟩
    exact (b hy).2
  have tp : T ⊆ P.range := image_mono bu
  have pre (w) (hw : w ∈ P.U) (ht : P.map w ∈ T) : w ∈ W := by
    obtain ⟨y,hy,eq⟩ := ht
    have yv : y = w := (P.left _ (bu hy)).symm.trans ((congrArg P.q eq).trans (P.left _ hw))
    exact s (ball_subset_closedBall (yv ▸ hy))
  have real (j) : ∃ g ∈ F.space 0 (T ∩ U j), ∀ y ∈ P.U, P.map y ∈ T ∩ U j →
      F.value 0 g i (P.p y) = p j y := by
    apply F.realize P 0 (fun _ h => tp h.1) (fun _ h => sy (cov.sub _ h.2))
      (fun _ h => ti h.1) (op.inter (cov.op j))
    intro y hy h
    exact sol.diff j y ⟨pre y hy h.1,hy,h.2,ti h.1⟩
  choose g hg e using real
  refine ⟨g,hg,?_⟩
  intro j k x hx
  obtain ⟨w,hw,rfl⟩ := tp hx.1.1
  apply F.value_inj 0 (f:=g k - g j) (g:=c.val j k) (P.nz _ hw) (i:=i)
    ⟨sy (P.sub _ hw),ti hx.1.1⟩
  have subval : F.value 0 (g k - g j) i (P.p w) =
      F.value 0 (g k) i (P.p w) - F.value 0 (g j) i (P.p w) := by
    simp only [value,Pi.sub_apply,mul_sub]
  rw [subval,e k w hw ⟨hx.1.1,hx.2⟩,e j w hw hx.1]
  exact sol.eq j k w ⟨⟨pre w hw hx.1.1,hw,hx.1.2,ti hx.1.1⟩,hw,hx.2,ti hx.1.1⟩

lemma room_split (hd : h ≤ d) (sy : Y ⊆ D.X) (cov : Cover Y U)
    {S} (room : Room D Y h S) :
    ∃ V T, Easy (F.space 0) Y S U V T := by
  rcases room with rfl|⟨P,i,u,ρ,pos,sub,small⟩
  · refine ⟨∅,∅,by simp,by simp,empty_subset _,fun _ h => h.elim,fun _ h => h.elim,?_⟩
    intro c
    exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,fun _ _ _ h => h.1.1.elim⟩
  have p (a : ℝ) (h : a ≤ 8*ρ) : closedBall u a ⊆ P.U :=
    fun _ k => (sub (closedBall_subset_closedBall h k)).1
  have cl (a b) (ab : a < b) (bh : b ≤ 8*ρ) :
      closure (P.map '' ball u a) ⊆ P.map '' ball u b := by
    let : ProperSpace (HChartSpace h) := FiniteDimensional.proper ℂ _
    have ct : ContinuousOn P.map (closedBall u a) :=
      fun x hx => (P.cont (p a (ab.le.trans bh) hx)).continuousWithinAt
    have first : closure (P.map '' ball u a) ⊆ P.map '' closedBall u a :=
      closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall u a).image_of_continuousOn ct).isClosed
    exact first.trans (image_mono (closedBall_subset_ball ab))
  have op (a) (ha : a ≤ 8*ρ) : LocalOpen Y (P.map '' ball u a) :=
    fun _ h => P.open_image isOpen_ball (ball_subset_closedBall.trans (p a ha)) h
  refine ⟨P.map '' ball u (2*ρ),P.map '' ball u (4*ρ),
    (closure_mono small).trans (cl _ _ (by linarith) (by linarith)),cl _ _ (by linarith)
      (by linarith),?_,op _ (by linarith),op _ (by linarith),
    F.ball_split P hd sy cov (by positivity) (i:=i) ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact P.sub _ (p _ (by linarith) (ball_subset_closedBall hx))
  · exact (closedBall_subset_closedBall (by linarith)).trans sub

theorem covers_split (hd : h ≤ d) (sy : Y ⊆ D.X) (cov : Cover Y U)
    (rm : ∀ i, Room D Y h (U i)) :
    ∃ V T : ι → Set (HSpace n), ∀ i, Easy (F.space 0) Y (U i) U (V i) (T i) := by
  choose V T e using fun i => F.room_split hd sy cov (rm i)
  exact ⟨V,T,e⟩

end Frame
end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section
variable {n d r h : ℕ} {D : Bundle n d r} {Y S K : Set (HSpace n)}
  {ι : Type}

lemma finite_bound [Finite ι] (P : ι → ℝ → Prop) (up : ∀ i a b, a ≤ b → P i a → P i b)
    (each : ∀ i, ∃ a, P i a) : ∃ C > 0, ∀ i, P i C := by
  choose a e using each
  obtain ⟨C,b⟩ := (finite_range a).bddAbove
  exact ⟨max 1 C,lt_max_of_lt_left one_pos,
    fun i => up i (a i) _ ((b (mem_range_self i)).trans (le_max_right _ _)) (e i)⟩

namespace Frame
variable (F : Frame D)

def scalar (i : Fin r) (x : HSpace n) (s : ℂ) := D.g (F.i x) i x * s
lemma simplify (f : HSpace n → ℂ) (i : Fin r) (v : Vec n) :
    F.value 0 f i v = F.scalar i (projPt v) (f (projPt v)) := by
  simp [value,scalar]

def Tame (F : Frame D) :=
  ∀ i K, IsCompact K → K ⊆ D.X ∩ D.U i →
    ∃ C > 0, ∀ x ∈ K, ∀ s, ‖F.scalar i x s‖ ≤ C*‖s‖ ∧ ‖s‖ ≤ C*‖F.scalar i x s‖

lemma reverse (i : Fin r) (x : HSpace n) (hx : x ∈ D.X ∩ D.U i) (s : ℂ) :
    D.g i (F.i x) x * F.scalar i x s = s := by
  have coh := D.coc i (F.i x) i x ⟨⟨hx,F.mem _ hx.1⟩,hx.2⟩
  have u : D.g i i x = 1 := mul_left_cancel₀ (D.nz i i x ⟨hx,hx.2⟩)
    ((D.coc i i i x ⟨⟨hx,hx.2⟩,hx.2⟩).trans (mul_one _).symm)
  rw [scalar,← mul_assoc,coh,u,one_mul]

lemma tame_exists (D : Bundle n d r) : ∃ F : Frame D, F.Tame := by
  classical
  obtain ⟨F⟩ := D.exists_frame
  obtain ⟨V,cov,cl,sub⟩ := exists_subset_iUnion_closed_subset
    (projective_compact D.smooth.1).isClosed D.op (fun _ _ => toFinite _) D.cov
  have lab (x) : ∃ i, x ∈ D.X → x ∈ V i := by
    by_cases t : x ∈ D.X
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (cov t)
      exact ⟨i,fun _ => hi⟩
    · exact ⟨F.i x,fun h => (t h).elim⟩
  choose b hb using lab
  let G : Frame D := ⟨b,F.b,fun x hx => sub _ (hb x hx),F.coord⟩
  refine ⟨G,?_⟩
  intro i K ck q
  let P (j : Fin r) (C : ℝ) := ∀ x ∈ K ∩ V j, ‖D.g j i x‖ ≤ C ∧ ‖D.g i j x‖ ≤ C
  have each (j) : ∃ C, P j C := by
    have c := ck.inter_right (cl j)
    obtain ⟨a,ha⟩ := c.exists_bound_of_continuousOn ((D.cont j i).mono
      (fun x hx => ⟨⟨(q hx.1).1,sub _ hx.2⟩,(q hx.1).2⟩))
    obtain ⟨b,hb⟩ := c.exists_bound_of_continuousOn ((D.cont i j).mono
      (fun x hx => ⟨q hx.1,sub _ hx.2⟩))
    exact ⟨max a b,fun x hx => ⟨(ha x hx).trans (le_max_left _ _),(hb x hx).trans (le_max_right _ _)⟩⟩
  obtain ⟨C,pos,bd⟩ := finite_bound P (fun j a b le h x hx =>
    ⟨(h x hx).1.trans le,(h x hx).2.trans le⟩) each
  refine ⟨C,pos,?_⟩
  intro x hx s
  have t := bd (G.i x) x ⟨hx,hb x (q hx).1⟩
  constructor
  · rw [scalar,norm_mul]
    exact mul_le_mul_of_nonneg_right t.1 (norm_nonneg _)
  · calc
      ‖s‖ = ‖D.g i (G.i x) x * G.scalar i x s‖ := congrArg norm (G.reverse i x (q hx) s).symm
      _ ≤ _ := by rw [norm_mul];exact mul_le_mul_of_nonneg_right t.2 (norm_nonneg _)

variable {F : Frame D}

lemma scalar_sub (i : Fin r) (x) (s t : ℂ) :
    F.scalar i x (s-t) = F.scalar i x s - F.scalar i x t := mul_sub _ _ _

lemma uniform_closed (tame : F.Tame) (sx : S ⊆ D.X)
    {f : ℕ → HSpace n → ℂ} {g} (hf : ∀ n, f n ∈ F.space 0 S)
    (lim : TendstoUniformlyOn f g atTop S) : g ∈ F.space 0 S := by
  intro i V p hp y hy hi
  let q (w) := projPt (p w)
  have dp (w) (hw : w ∈ V) : ContinuousAt q w :=
    (continuousAt_projPt (hp.2.2 w hw).1).comp
      ((hp.2.1 w hw).differentiableAt (hp.1.mem_nhds hw)).continuousAt
  have ns : V ∩ q ⁻¹' D.U i ∈ 𝓝 y :=
    inter_mem (hp.1.mem_nhds hy) ((dp y hy).preimage_mem_nhds ((D.op i).mem_nhds hi))
  obtain ⟨ρ,pos,sm⟩ := nhds_basis_closedBall.mem_iff.mp ns
  have ct : ContinuousOn q (closedBall y ρ) := fun w hw => (dp w (sm hw).1).continuousWithinAt
  have cc := (isCompact_closedBall y ρ).image_of_continuousOn ct
  have sub : q '' closedBall y ρ ⊆ D.X ∩ D.U i := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨sx (hp.2.2 w (sm hw).1).2,(sm hw).2⟩
  obtain ⟨C,cp,bound⟩ := tame i _ cc sub
  let a (k : ℕ) := F.value 0 (f k) i ∘ p
  have da (k) (w) (hw : w ∈ ball y (2*(ρ/2))) : DifferentiableAt ℂ (a k) w := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hw
    have t := sm (ball_subset_closedBall hw)
    exact hf k i V p hp w t.1 t.2
  apply ComplexLocal.uniform_holomorphic (half_pos pos) da
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim (ε/C) (div_pos ep cp)] with k hk
  intro w hw
  have ww := ball_subset_closedBall hw
  have e := hk (q w) (hp.2.2 w (sm ww).1).2
  simp only [a,comp_apply,simplify,dist_eq_norm,← scalar_sub]
  rw [dist_eq_norm] at e
  exact (bound _ ⟨w,ww,rfl⟩ _).1.trans_lt ((mul_lt_mul_of_pos_left e cp).trans_eq
    (mul_div_cancel₀ _ cp.ne'))

lemma patch_bounds (tame : F.Tame) (H : Layer Y h) (sy : Y ⊆ D.X)
    (op : LocalOpen Y S) {x} (hx : x ∈ S) (xy : x ∈ Y) :
    ∃ (P : Patch Y (HChartSpace h)) (i : Fin r) (u : HChartSpace h) (ρ C : ℝ),
      P.map u = x ∧ 0 < ρ ∧ 0 < C ∧
      ∀ w ∈ closedBall u ρ, w ∈ P.U ∧ P.map w ∈ S ∧ P.map w ∈ D.U i ∧
        ∀ s, ‖F.scalar i (P.map w) s‖ ≤ C*‖s‖ ∧ ‖s‖ ≤ C*‖F.scalar i (P.map w) s‖ := by
  obtain ⟨P,u,hu,rfl⟩ := H.chart x xy
  let i := F.i (P.map u)
  have hi : P.map u ∈ D.U i := F.mem _ (sy xy)
  have px : LocalOpen Y (D.U i) :=
    fun _ h => mem_nhdsWithin_of_mem_nhds ((D.op _).mem_nhds h)
  have hit : u ∈ P.domain (S ∩ D.U i) := ⟨hu,hx,hi⟩
  obtain ⟨ρ,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((P.open_domain (op.inter px)).mem_nhds hit)
  have ct : ContinuousOn P.map (closedBall u ρ) :=
    fun w hw => (P.cont (sub hw).1).continuousWithinAt
  have ck := (isCompact_closedBall u ρ).image_of_continuousOn ct
  have j : P.map '' closedBall u ρ ⊆ D.X ∩ D.U i := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨sy (P.sub _ (sub hw).1),(sub hw).2.2⟩
  obtain ⟨C,p,c⟩ := tame i _ ck j
  exact ⟨P,i,u,ρ,C,rfl,pos,p,fun w hw =>
    ⟨(sub hw).1,(sub hw).2.1,(sub hw).2.2,c _ ⟨w,hw,rfl⟩⟩⟩

lemma local_bound (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d)
    (sy : Y ⊆ D.X) (op : LocalOpen Y S) {f} (hf : f ∈ F.space 0 S)
    {x} (hx : x ∈ S) (xy : x ∈ Y) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝[Y] x, ‖f y‖ ≤ M := by
  obtain ⟨P,i,u,ρ,C,rfl,pos,cp,sub⟩ := patch_bounds tame H sy op hx xy
  have h0 := sub u (mem_closedBall_self pos.le)
  let g := F.value 0 f i ∘ P.p
  have ct : ContinuousAt g u := (F.test_component hf P (by simpa [HChartSpace] using hd)
    h0.1 (op _ hx) h0.2.2.1).continuousAt
  let B := ball u ρ ∩ interior (g ⁻¹' {v | ‖v‖ < ‖g u‖ + 1})
  have be : u ∈ B := ⟨mem_ball_self pos,mem_interior_iff_mem_nhds.mpr
    (ct.norm.preimage_mem_nhds (gt_mem_nhds (lt_add_of_pos_right _ one_pos)))⟩
  have opb : IsOpen B := isOpen_ball.inter isOpen_interior
  have bu : B ⊆ P.U := fun _ h => (sub _ (ball_subset_closedBall h.1)).1
  refine ⟨C*(‖g u‖ + 1),?_⟩
  filter_upwards [P.open_image opb bu ⟨u,be,rfl⟩] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  have eq : ‖g w‖ < ‖g u‖ + 1 := (show w ∈ g ⁻¹' {v | ‖v‖ < ‖g u‖ + 1} from
    interior_subset hw.2)
  refine ((sub _ (ball_subset_closedBall hw.1)).2.2.2 (f (P.map w))).2.trans ?_
  have same : F.scalar i (P.map w) (f (P.map w)) = g w := (F.simplify f i _).symm
  rw [same]
  exact mul_le_mul_of_nonneg_left eq.le cp.le

/-- Control a bounded family on a neighbourhood by one sampled value.
The chosen trivializing indices need not be locally constant. -/
lemma one_sample (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d) (sy : Y ⊆ D.X)
    (op : LocalOpen Y S) {x} (hx : x ∈ S) (xy : x ∈ Y) {ε : ℝ} (ep : 0 < ε) :
    ∃ (δ : ℝ) (W : Set (HSpace n)), 0 < δ ∧ W ∈ 𝓝[Y] x ∧
      ∀ f ∈ F.space 0 S, (∀ y ∈ S, ‖f y‖ ≤ 2) → ‖f x‖ < δ → ∀ y ∈ W, ‖f y‖ < ε := by
  obtain ⟨P,i,u,ρ,C,rfl,pos,cp,sub⟩ := patch_bounds tame H sy op hx xy
  let r := ρ/2
  let M := C*2/r
  let η := ε / C / 2
  have rp : 0 < r := half_pos pos
  have mp : 0 < M := by unfold M;positivity
  have et : 0 < η := by unfold η;positivity
  let W := ball u (min r (η/M))
  have own : u ∈ W := mem_ball_self (lt_min rp (div_pos et mp))
  have incl : ball u r ⊆ closedBall u ρ := (ball_subset_ball (show r ≤ ρ from
    half_le_self pos.le)).trans ball_subset_closedBall
  have sm : W ⊆ ball u r := ball_subset_ball (min_le_left _ _)
  have wu : W ⊆ P.U := fun _ v => (sub _ (incl (sm v))).1
  refine ⟨η/C,P.map '' W,div_pos et cp,P.open_image isOpen_ball wu ⟨u,own,rfl⟩,?_⟩
  intro f hf normf nf
  let g := F.value 0 f i ∘ P.p
  have dg (w) (hw : w ∈ closedBall u ρ) : DifferentiableAt ℂ g w := by
    obtain ⟨mem,hx,hi,_⟩ := sub w hw
    exact F.test_component hf P (by simpa [HChartSpace] using hd) mem (op _ hx) hi
  have sc (w) (hw : w ∈ closedBall u ρ) :
      ‖g w‖ ≤ C * ‖f (P.map w)‖ ∧ ‖f (P.map w)‖ ≤ C * ‖g w‖ := by
    simp only [g,comp_apply,F.simplify]
    exact (sub w hw).2.2.2 _
  have der (w) (hw : w ∈ ball u r) : ‖fderiv ℂ g w‖ ≤ M := by
    have b := ComplexLocal.inner_ball (x:=u) (r:=r) hw
    rw [show 2*r = ρ by unfold r;ring] at b
    have cc := b.trans ball_subset_closedBall
    exact ComplexLocal.cauchy_operator rp (by positivity) (fun z hz => dg _ (cc hz))
      (fun z hz => (sc _ (cc hz)).1.trans
        (mul_le_mul_of_nonneg_left (normf _ (sub _ (cc hz)).2.1) cp.le))
  have base : ‖g u‖ < η := (sc _ (incl (sm own))).1.trans_lt
    ((mul_lt_mul_of_pos_left nf cp).trans_eq (mul_div_cancel₀ _ cp.ne'))
  rintro _ ⟨w,hw,rfl⟩
  have dv : ‖g w - g u‖ ≤ M * ‖w-u‖ :=
    (convex_ball u r).norm_image_sub_le_of_norm_fderiv_le (fun z hz => dg _ (incl hz))
      der (sm own) (sm hw)
  have near : ‖w-u‖ < η/M := by
    rw [← dist_eq_norm]
    exact lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _)
  have err : ‖g w - g u‖ < η :=
    dv.trans_lt ((mul_lt_mul_of_pos_left near mp).trans_eq (mul_div_cancel₀ _ mp.ne'))
  have small : ‖g w‖ < ε / C := by
    have tr := norm_add_le (g w - g u) (g u)
    rw [sub_add_cancel] at tr
    unfold η at base err
    linarith
  exact (sc _ (incl (sm hw))).2.trans_lt
    ((mul_lt_mul_of_pos_left small cp).trans_eq (mul_div_cancel₀ _ cp.ne'))

end Frame
end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n d r h : ℕ} {D : Bundle n d r} {F : Frame D} {Y S K : Set (HSpace n)}
  {ι : Type}

lemma min_pos_uniform [Finite ι] (f : ι → ℝ) (p : ∀ i, 0 < f i) :
    ∃ δ > 0, ∀ i, δ ≤ f i := by
  classical
  let := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with e|e
  · exact ⟨1,one_pos,isEmptyElim⟩
  · obtain ⟨x,_,a⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
    exact ⟨f x,p x,fun y => a y (Finset.mem_univ y)⟩

lemma local_to_global_bound {X : Type} [TopologicalSpace X] {K Y : Set X}
    (ck : IsCompact K) (ky : K ⊆ Y) (f : X → ℝ)
    (loc : ∀ x ∈ K, ∃ M, ∀ᶠ y in 𝓝[Y] x, f y ≤ M) : ∃ M > 0, ∀ x ∈ K, f x ≤ M := by
  choose a h using fun x : ↥K => loc x.val x.property
  obtain ⟨t,cover⟩ := compact_patches ck (fun x => {y | f y ≤ a x})
    (fun x => nhdsWithin_mono x.val ky (h x))
  obtain ⟨M,p,b⟩ := finite_bound (fun i : ↥t => fun m => a i.val ≤ m)
    (fun _ _ _ e h => h.trans e) (fun i => ⟨_,le_rfl⟩)
  refine ⟨M,p,?_⟩
  intro x hx
  obtain ⟨i,hi,xh⟩ := cover x hx
  exact le_trans xh (b ⟨i,hi⟩)

namespace Frame
lemma bounded_on (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d) (sy : Y ⊆ D.X)
    (op : LocalOpen Y S) (ck : IsCompact K) (ky : K ⊆ Y) (ks : K ⊆ S)
    {f} (hf : f ∈ F.space 0 S) : ∃ M > 0, ∀ x ∈ K, ‖f x‖ ≤ M :=
  local_to_global_bound ck ky (fun x => ‖f x‖)
    (fun _ h => local_bound tame H hd sy op hf (ks h) (ky h))

lemma samples (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d) (sy : Y ⊆ D.X)
    (op : LocalOpen Y S) (ck : IsCompact K) (ky : K ⊆ Y) (ks : K ⊆ S)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ (t : Finset (HSpace n)) (δ : ℝ), 0 < δ ∧
      ∀ f ∈ F.space 0 S, (∀ y ∈ S, ‖f y‖ ≤ 2) → (∀ x ∈ t, ‖f x‖ < δ) →
        ∀ y ∈ K, ‖f y‖ < ε := by
  classical
  choose d W p nb tr using fun x : ↥K =>
    one_sample tame H hd sy op (ks x.property) (ky x.property) ep
  obtain ⟨t,cover⟩ := compact_patches ck W (fun x => nhdsWithin_mono _ ky (nb x))
  obtain ⟨δ,pos,small⟩ := min_pos_uniform (fun i : ↥t => d i.val) (fun i => p i.val)
  refine ⟨t.image Subtype.val,δ,pos,?_⟩
  intro f hf b h y hy
  obtain ⟨x,hx,xw⟩ := cover y hy
  exact tr x f hf b ((h x.val (Finset.mem_image.mpr ⟨x,hx,rfl⟩)).trans_le
    (small ⟨x,hx⟩)) y xw

lemma samples_family [Fintype ι] (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d) (sy : Y ⊆ D.X)
    (S K : ι → Set (HSpace n)) (op : ∀ i, LocalOpen Y (S i)) (ck : ∀ i, IsCompact (K i))
    (ky : ∀ i, K i ⊆ Y) (ks : ∀ i, K i ⊆ S i)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ (t : Finset (HSpace n)) (δ : ℝ), 0 < δ ∧
      ∀ i f, f ∈ F.space 0 (S i) → (∀ y ∈ S i, ‖f y‖ ≤ 2) → (∀ x ∈ t, ‖f x‖ < δ) →
        ∀ y ∈ K i, ‖f y‖ < ε := by
  classical
  choose T z p test using fun i => samples tame H hd sy (op i) (ck i) (ky i) (ks i) ep
  obtain ⟨δ,pos,sm⟩ := min_pos_uniform z p
  refine ⟨Finset.univ.biUnion T,δ,pos,?_⟩
  intro i f hf b h
  exact test i f hf b (fun x hx =>
    (h x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)).trans_le (sm i))
end Frame

lemma approximate_by_projection {X Z B : Type} [PseudoMetricSpace Z] [PseudoMetricSpace B]
    (D : Set X) (T : X → B) (p : X → Z) (tot : TotallyBounded (p '' D))
    {ε δ : ℝ} (pos : 0 < δ)
    (h : ∀ x ∈ D, ∀ y ∈ D, dist (p x) (p y) < δ → dist (T x) (T y) < ε) :
    ∃ t : Set B, t.Finite ∧ T '' D ⊆ ⋃ y ∈ t, ball y ε := by
  obtain ⟨t,sub,fin,net⟩ := finite_approx_of_totallyBounded tot δ pos
  choose g hg eq using fun c : ↥t => sub c.property
  let : Finite ↥t := fin
  refine ⟨range (fun c => T (g c)),finite_range _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,near⟩ := mem_iUnion₂.mp (net ⟨x,hx,rfl⟩)
  let c : ↥t := ⟨y,hy⟩
  refine mem_iUnion₂.mpr ⟨T (g c),⟨c,rfl⟩,mem_ball.mpr (h x hx _ (hg c) ?_)⟩
  rw [eq c]
  exact near


end
end FlagCech

end

section

/-
The step from a geometrically decaying error to an exact preimage
modulo a closed space draws on the argument of
Mathlib.Analysis.Normed.Operator.Banach, exists_preimage_norm_le
(Sébastien Gouëzel, 2019, Apache License 2.0).
-/




/-!
# A surjective compact perturbation yields a finite algebraic quotient

The target Q of q has no topology. This is useful when q sends bounded
Cech cocycles to the cohomology computed by all holomorphic cocycles.
No closed-range or continuity hypothesis on q is needed.
-/
namespace CechFinite
open Function Filter Metric Set Topology
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

theorem approximate_modulo (d : A →L[ℂ] B) (E : Submodule ℂ B)
    (closed : IsClosed (E : Set B)) {C : ℝ} (hC : 0 ≤ C)
    (approx : ∀ y : B, ∃ x : A, ∃ z : B, z ∈ E ∧ ‖x‖ ≤ C * ‖y‖ ∧
      ‖y - d x - z‖ ≤ 1 / 2 * ‖y‖) :
    ∀ y : B, ∃ x : A, y - d x ∈ E := by
  choose g u hu using approx
  let h (y : B) := y - d (g y) - u y
  intro y
  have bound (n : ℕ) : ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      apply le_trans (hu _).2.2
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  let a (n : ℕ) := g (h^[n] y)
  have major (n : ℕ) : ‖a n‖ ≤ (1 / 2) ^ n * (C * ‖y‖) := by
    apply le_trans (hu _).2.1
    apply le_trans (mul_le_mul_of_nonneg_left (bound n) hC)
    rw [mul_left_comm]
  have conv : Summable a := by
    apply Summable.of_norm
    exact .of_nonneg_of_le (fun n => norm_nonneg _) major
      (Summable.mul_right _ summable_geometric_two)
  let p (n : ℕ) := ∑ i ∈ Finset.range n, a i
  have err (n : ℕ) : y - d (p n) - h^[n] y ∈ E := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      have pn : p (n+1) = p n + a n := Finset.sum_range_succ a n
      rw [pn, map_add, iterate_succ_apply']
      have eq : y - (d (p n) + d (a n)) - h (h^[n] y) =
          y - d (p n) - h^[n] y + u (h^[n] y) := by
        change y - (d (p n) + d (a n)) - (h^[n] y - d (a n) - u (h^[n] y)) = _
        abel
      rw [eq]
      exact E.add_mem ih (hu _).1
  have drop : Tendsto (fun n : ℕ => h^[n] y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) bound ?_
    rw [← zero_mul ‖y‖]
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_).mul tendsto_const_nhds <;> norm_num
  have limit : Tendsto p atTop (𝓝 (∑' i, a i)) := conv.hasSum.tendsto_sum_nat
  have dc := (d.continuous.tendsto _).comp limit
  have all : Tendsto (fun n => y - d (p n) - h^[n] y) atTop (𝓝 (y - d (∑' i, a i) - 0)) :=
    (tendsto_const_nhds.sub dc).sub drop
  rw [sub_zero] at all
  exact ⟨_,closed.mem_of_tendsto all (Eventually.of_forall err)⟩

variable [CompleteSpace B]

/-- The finite net spans a closed error space.  We first normalize y
and lift it through d+T, then rescale both the lift and its correction. -/
theorem finite_remainder (d T : A →L[ℂ] B) (compact : IsCompactOperator T)
    (surj : Surjective (d + T)) :
    ∃ E : Submodule ℂ B, FiniteDimensional ℂ E ∧ ∀ y : B, ∃ x : A, y - d x ∈ E := by
  obtain ⟨C, pos, pre⟩ := (d + T).exists_preimage_norm_le surj
  obtain ⟨K,hK,im⟩ := compact.image_closedBall_subset_compact C
  obtain ⟨s,_,fs,net⟩ := finite_cover_balls_of_compact hK (show (0:ℝ) < 1/2 by norm_num)
  let E := Submodule.span ℂ s
  have fd : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ fs
  refine ⟨E,fd,approximate_modulo d E E.closed_of_finiteDimensional pos.le ?_⟩
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0,0, E.zero_mem, by simp, by simp⟩
  let c : ℂ := ‖y‖
  have cn : ‖c‖ = ‖y‖ := by simp [c]
  have nz : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have nc : c ≠ 0 := norm_ne_zero_iff.mp (cn.symm ▸ nz)
  have unit : ‖c⁻¹ • y‖ = 1 := by rw [norm_smul,norm_inv,cn,inv_mul_cancel₀ nz]
  obtain ⟨x,hx,bx⟩ := pre (c⁻¹ • y)
  rw [unit,mul_one] at bx
  have tx : T x ∈ K := im ⟨x,by rwa [mem_closedBall,dist_zero_right],rfl⟩
  obtain ⟨z,zs,near⟩ := mem_iUnion₂.mp (net tx)
  refine ⟨c • x,c • z,E.smul_mem _ (Submodule.subset_span zs),?_,?_⟩
  · rw [norm_smul,cn,mul_comm]
    exact mul_le_mul_of_nonneg_right bx (norm_nonneg _)
  · have eq : y - d (c • x) - c • z = c • (T x - z) := by
      have eqy : c • (d x + T x) = y := by
        change c • ((d + T) x) = _
        rw [hx,smul_inv_smul₀ nc]
      rw [map_smul,smul_sub]
      rw [smul_add] at eqy
      exact congrArg (fun z' => z' - c • z) (sub_eq_of_eq_add' eqy.symm)
    rw [eq,norm_smul,cn,mul_comm]
    rw [mem_ball,dist_eq_norm] at near
    exact mul_le_mul_of_nonneg_right near.le (norm_nonneg _)

/-- This version does not put a norm on cohomology. -/
theorem compact_cokernel {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (d T : A →L[ℂ] B) (q : B →ₗ[ℂ] Q) (compact : IsCompactOperator T)
    (surj : Surjective (d + T)) (onto : Surjective q) (kills : ∀ x, q (d x) = 0) :
    FiniteDimensional ℂ Q := by
  obtain ⟨E,fd,lift⟩ := finite_remainder d T compact surj
  apply FiniteDimensional.of_surjective (q.comp E.subtype)
  intro v
  obtain ⟨y,rfl⟩ := onto v
  obtain ⟨x,hx⟩ := lift y
  refine ⟨⟨y - d x,hx⟩,?_⟩
  change q (y - d x) = q y
  rw [map_sub,kills,sub_zero]

end CechFinite

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {P ι : Type} {O : LocalSpace P} {U V : ι → Set P}

abbrev Sup (P : Type) := ↥(lp (fun _ : P => ℂ) ∞)

lemma atMost (a : Sup P) (x : P) : ‖a x‖ ≤ ‖a‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero a x

lemma bounded_mk (f : P → ℂ) {M : ℝ} (b : ∀ x, ‖f x‖ ≤ M) :
    ∃ a : Sup P, ∀ x, a x = f x :=
  ⟨⟨f,memℓp_infty (E:=fun _ : P => ℂ) ⟨M,by rintro _ ⟨x,rfl⟩;exact b x⟩⟩,fun _ => rfl⟩

def UA : (ι → Sup P) →ₗ[ℂ] (ι → P → ℂ) where
  toFun a i x := a i x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def UB : (ι → ι → Sup P) →ₗ[ℂ] (ι → ι → P → ℂ) where
  toFun b i j x := b i j x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def BA (O : LocalSpace P) (U : ι → Set P) : Submodule ℂ (ι → Sup P) := (A O U).comap UA
def BB (O : LocalSpace P) (U : ι → Set P) : Submodule ℂ (ι → ι → Sup P) := (B O U).comap UB

def rawA : ↥(BA O U) →ₗ[ℂ] ↥(A O U) where
  toFun a := ⟨UA a.val,a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawB : ↥(BB O U) →ₗ[ℂ] ↥(B O U) where
  toFun a := ⟨UB a.val,a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rawB_inj : Injective (rawB (O:=O) (U:=U)) := by
  intro b c he
  apply Subtype.ext
  funext i j
  apply lp.ext
  funext x
  exact congrArg (fun a : B O U => a.val i j x) he

lemma packA (a : A O U) (bound : ∀ i, ∃ M, ∀ x ∈ U i, ‖a.val i x‖ ≤ M) :
    ∃ v : BA O U, rawA v = a := by
  have b (i : ι) : ∃ f : Sup P, ∀ x, f x = a.val i x := by
    obtain ⟨M,c⟩ := bound i
    apply bounded_mk _ (M:=max 0 M)
    intro x
    by_cases hx : x ∈ U i
    · exact le_max_of_le_right (c x hx)
    · rw [a.property.2 _ _ hx,norm_zero]
      exact le_max_left _ _
  choose f e using b
  have eq : UA f = a.val := funext fun i => funext (e i)
  have hf : f ∈ BA O U := show UA f ∈ A O U from eq.symm ▸ a.property
  exact ⟨⟨f,hf⟩,Subtype.ext eq⟩

lemma packB (b : B O U) (bound : ∀ i j, ∃ M, ∀ x ∈ U i ∩ U j, ‖b.val i j x‖ ≤ M) :
    ∃ v : BB O U, rawB v = b := by
  have s (i j : ι) : ∃ f : Sup P, ∀ x, f x = b.val i j x := by
    obtain ⟨M,c⟩ := bound i j
    apply bounded_mk _ (M:=max 0 M)
    intro x
    by_cases hx : x ∈ U i ∩ U j
    · exact le_max_of_le_right (c x hx)
    · rw [b.property.2.1 _ _ _ hx,norm_zero]
      exact le_max_left _ _
  choose f e using s
  have eq : UB f = b.val := funext fun i => funext fun j => funext (e i j)
  have hf : f ∈ BB O U := show UB f ∈ B O U from eq.symm ▸ b.property
  exact ⟨⟨f,hf⟩,Subtype.ext eq⟩

section
variable [Fintype ι]

lemma atA (a : BA O U) (i : ι) (x : P) : ‖(rawA a).val i x‖ ≤ ‖a‖ :=
  (atMost (a.val i) x).trans (norm_le_pi_norm a.val i)

lemma atB (b : BB O U) (i j : ι) (x : P) : ‖(rawB b).val i j x‖ ≤ ‖b‖ :=
  (atMost (b.val i j) x).trans
    ((norm_le_pi_norm (b.val i) j).trans (norm_le_pi_norm b.val i))

lemma normB (b : BB O U) {C : ℝ} (c : 0 ≤ C)
    (bound : ∀ i j x, x ∈ U i ∩ U j → ‖(rawB b).val i j x‖ ≤ C) : ‖b‖ ≤ C := by
  change ‖b.val‖ ≤ C
  apply (pi_norm_le_iff_of_nonneg c).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg c).mpr
  intro j
  apply lp.norm_le_of_forall_le c
  intro x
  change ‖(rawB b).val i j x‖ ≤ C
  by_cases hx : x ∈ U i ∩ U j
  · exact bound i j x hx
  · rw [(rawB b).property.2.1 i j x hx,norm_zero]
    exact c
end

lemma uniform_sup {a : ℕ → Sup P} {b : Sup P} (lim : Tendsto a atTop (𝓝 b)) (S : Set P) :
    TendstoUniformlyOn (fun n x => a n x) (fun x => b x) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [Metric.tendsto_nhds.mp lim ε ep] with n hn
  intro x _
  rw [dist_comm,dist_eq_norm]
  rw [dist_eq_norm] at hn
  exact (atMost (a n - b) x).trans_lt hn

lemma point_sup {a : ℕ → Sup P} {b : Sup P} (lim : Tendsto a atTop (𝓝 b)) (x : P) :
    Tendsto (fun n => a n x) atTop (𝓝 (b x)) :=
  (uniform_sup lim univ).tendsto_at (mem_univ x)

section
variable {n d r : ℕ} {D : Bundle n d r} {F : Frame D}
   {U : ι → Set (HSpace n)} [Fintype ι]

lemma closedA (tame : F.Tame) (sx : ∀ i, U i ⊆ D.X) :
    IsClosed (BA (F.space 0) U : Set (ι → Sup (HSpace n))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha lim
  have h (n) : UA (a n) ∈ A (F.space 0) U := ha n
  have e i := tendsto_pi_nhds.mp lim i
  constructor
  · intro i
    exact Frame.uniform_closed tame (sx i) (fun n => (h n).1 i) (uniform_sup (e i) _)
  · intro i x hx
    exact tendsto_nhds_unique (point_sup (e i) x) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((h n).2 i x hx).symm))

lemma closedB (tame : F.Tame) (sx : ∀ i, U i ⊆ D.X) :
    IsClosed (BB (F.space 0) U : Set (ι → ι → Sup (HSpace n))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha lim
  have h (n) : UB (a n) ∈ B (F.space 0) U := ha n
  have e i j := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) j
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact Frame.uniform_closed tame (inter_subset_left.trans (sx i)) (fun n => (h n).1 i j)
      (uniform_sup (e i j) _)
  · intro i j x hx
    exact tendsto_nhds_unique (point_sup (e i j) x) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((h n).2.1 i j x hx).symm))
  · intro i j k x hx
    exact tendsto_nhds_unique ((point_sup (e i j) x).add (point_sup (e j k) x))
      ((point_sup (e i k) x).congr' (Eventually.of_forall fun n => ((h n).2.2 i j k x hx).symm))
end


lemma along_sub (ho : Restricts O) (sub : ∀ i, U i ⊆ V i) :
    Along O O V U (fun _ => 1) := by
  refine ⟨sub,?_,?_⟩
  · intro i f hf
    exact ho (sub i) hf (fun _ _ => one_mul _)
  · intro i j f hf
    exact ho (inter_subset_inter (sub i) (sub j)) hf (fun _ _ => one_mul _)

section
variable [Fintype ι]

lemma lift_bounded {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E →ₗ[ℂ] ↥(B O U)) {C : ℝ} (p : 0 ≤ C)
    (b : ∀ a i j x, x ∈ U i ∩ U j → ‖(g a).val i j x‖ ≤ C*‖a‖) :
    ∃ T : E →L[ℂ] ↥(BB O U), ∀ a, rawB (T a) = g a := by
  choose f e using fun a => packB (g a) (fun i j => ⟨_,b a i j⟩)
  let t : E →ₗ[ℂ] ↥(BB O U) :=
    { toFun := f
      map_add' := fun x y => by
        apply rawB_inj
        rw [e,map_add,map_add,e,e]
      map_smul' := fun c x => by
        apply rawB_inj
        simp only [RingHom.id_apply,map_smul,e] }
  have bd (a) : ‖t a‖ ≤ C*‖a‖ := by
    apply normB (f a) (mul_nonneg p (norm_nonneg _))
    rw [e]
    exact b a
  exact ⟨t.mkContinuous C bd,e⟩

lemma bounded_d (ho : Restricts O) (U : ι → Set P) :
    ∃ d : ↥(BA O U) →L[ℂ] ↥(BB O U), ∀ a, rawB (d a) = diff ho U (rawA a) := by
  apply lift_bounded ((diff ho U).comp rawA) (C:=2) (by norm_num)
  intro a i j x hx
  rw [LinearMap.comp_apply,diff_apply ho _ hx,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (atA a j x) (atA a i x))

lemma bounded_r (ho : Restricts O) (sub : ∀ i, U i ⊆ V i) :
    ∃ R : ↥(BB O V) →L[ℂ] ↥(BB O U), ∀ b i j x, x ∈ U i ∩ U j →
      (rawB (R b)).val i j x = (rawB b).val i j x := by
  let m := along_sub ho sub
  let g := (m.mapB ho).comp rawB
  have app (b) (i j) (x) (hx : x ∈ U i ∩ U j) :
      (g b).val i j x = (rawB b).val i j x := (m.b_apply ho _ hx).trans (one_mul _)
  have bd (b i j x) (hx : x ∈ U i ∩ U j) : ‖(g b).val i j x‖ ≤ 1*‖b‖ := by
    rw [app b i j x hx,one_mul]
    exact atB b i j x
  obtain ⟨R,e⟩ := lift_bounded g zero_le_one bd
  exact ⟨R,fun b i j x hx => by rw [e]; exact app b i j x hx⟩

end

end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n d r h : ℕ} {D : Bundle n d r} {F : Frame D} {Y S K : Set (HSpace n)}
    {ι : Type} [Fintype ι] {U V : ι → Set (HSpace n)}

lemma nested_compact (H : Layer Y h) (sub : S ⊆ Y) : IsCompact (closure S) :=
  H.cpt.of_isClosed_subset isClosed_closure (closure_minimal sub H.cpt.isClosed)

lemma compact_restriction (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d)
    (sy : Y ⊆ D.X) (cov : Cover Y V) (sub : ∀ i, closure (U i) ⊆ V i)
    (R : ↥(BB (F.space 0) V) →L[ℂ] ↥(BB (F.space 0) U))
    (res : ∀ b i j x, x ∈ U i ∩ U j → (rawB (R b)).val i j x = (rawB b).val i j x) :
    IsCompactOperator R := by
  let S (w : ι × ι) := V w.1 ∩ V w.2
  let K (w : ι × ι) := closure (U w.1) ∩ closure (U w.2)
  have ks (w) : K w ⊆ S w := inter_subset_inter (sub w.1) (sub w.2)
  have ky (w) : K w ⊆ Y := (ks w).trans (inter_subset_left.trans (cov.sub _))
  have ck (w) : IsCompact (K w) :=
    H.cpt.of_isClosed_subset (isClosed_closure.inter isClosed_closure) (ky w)
  have op (w) : LocalOpen Y (S w) := (cov.op _).inter (cov.op _)
  have su (i) : U i ⊆ D.X :=
    subset_closure.trans ((sub i).trans ((cov.sub _).trans sy))
  let : CompleteSpace ↥(BB (F.space 0) U) := (closedB tame su).completeSpace_coe
  let Z := closedBall (0:↥(BB (F.space 0) V)) 1
  have unit (a) (ha : a ∈ Z) : ‖a‖ ≤ 1 := by rwa [mem_closedBall,dist_zero_right] at ha
  suffices tot : TotallyBounded (R '' Z) by
    apply (isCompactOperator_iff_image_closedBall_subset_compact R.toLinearMap one_pos).mpr
    exact ⟨closure (R '' Z),isCompact_iff_totallyBounded_isComplete.mpr
      ⟨tot.closure,isClosed_closure.isComplete⟩,subset_closure⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε ep
  obtain ⟨t,δ,pos,prop⟩ := Frame.samples_family tame H hd sy S K op ck ky ks (half_pos ep)
  let v (a : BB (F.space 0) V) (w : ι × ι × ↥t) : ℂ :=
    (rawB a).val w.1 w.2.1 w.2.2.val
  have bound : v '' Z ⊆ closedBall 0 1 := by
    rintro _ ⟨b,hb,rfl⟩
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun w => (atB b _ _ _).trans (unit b hb)
  have tc : TotallyBounded (v '' Z) :=
    (isCompact_closedBall (0:ι × ι × ↥t → ℂ) 1).totallyBounded.subset bound
  apply approximate_by_projection Z R v tc pos
  intro a ha b hb near
  rw [dist_eq_norm,← map_sub]
  rw [dist_eq_norm] at near
  apply lt_of_le_of_lt _ (half_lt_self ep)
  apply normB _ (half_pos ep).le
  intro i j x hx
  rw [res _ i j x hx]
  apply le_of_lt
  apply prop (i,j) _ ((rawB (a-b)).property.1 i j) _ _ x ⟨subset_closure hx.1,subset_closure hx.2⟩
  · intro y _
    exact (atB (a-b) i j y).trans ((norm_sub_le _ _).trans
      ((add_le_add (unit a ha) (unit b hb)).trans (by norm_num)))
  · intro y hy
    exact (norm_le_pi_norm (v a-v b) (i,j,⟨y,hy⟩)).trans_lt near

end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n d r h : ℕ} {D : Bundle n d r} {F : Frame D} {Y S K : Set (HSpace n)}
    {ι : Type} {U V T : ι → Set (HSpace n)}

lemma space_local {f} (cov : Cover Y U) (sy : S ⊆ Y)
    (hf : ∀ i, f ∈ F.space 0 (S ∩ U i)) : f ∈ F.space 0 S := by
  intro j W p hp y hy hi
  have d := (hp.2.1 y hy).differentiableAt (hp.1.mem_nhds hy)
  have cy : ContinuousAt (fun t => projPt (p t)) y :=
    (DenseProjection.continuousAt_projPt
      (hp.2.2 y hy).1).comp d.continuousAt
  have hit : Tendsto (fun t => projPt (p t)) (𝓝 y) (𝓝[Y] (projPt (p y))) :=
    tendsto_nhdsWithin_iff.mpr ⟨cy,mem_of_superset (hp.1.mem_nhds hy)
      (fun t ht => sy (hp.2.2 t ht).2)⟩
  obtain ⟨i,h⟩ := cov.cov _ (sy (hp.2.2 y hy).2)
  obtain ⟨R,b,op,yr⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hp.1.mem_nhds hy) (hit (cov.op i _ h)))
  have lift : HolLiftInto (S ∩ U i) R p := by
    refine ⟨op,hp.2.1.mono (fun _ h => (b h).1),?_⟩
    intro t ht
    obtain ⟨m,n⟩ := hp.2.2 t (b ht).1
    exact ⟨m,n,(b ht).2⟩
  exact hf i j R p lift y yr hi

structure Enlargement (F : Frame D) (Y : Set (HSpace n)) (U V T : ι → Set (HSpace n)) : Prop where
  cov : Cover Y U
  easy : ∀ i, Easy (F.space 0) Y (U i) U (V i) (T i)

namespace Enlargement
variable (E : Enlargement F Y U V T)

include E

lemma uv (i) : U i ⊆ V i := subset_closure.trans (E.easy i).small
lemma vt (i) : V i ⊆ T i := subset_closure.trans (E.easy i).large
lemma ut (i) : U i ⊆ T i := (E.uv i).trans (E.vt i)

lemma enlarged : Cover Y V := by
  refine ⟨fun i => (E.vt i).trans (E.easy i).sub,fun i => (E.easy i).op,?_⟩
  intro x hx
  obtain ⟨i,m⟩ := E.cov.cov x hx
  exact ⟨i,E.uv i m⟩

lemma diagonal_bounded (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d)
    (sy : Y ⊆ D.X) (c : B (F.space 0) U)
    (p : ι → ι → HSpace n → ℂ) (hp : ∀ i j, p i j ∈ F.space 0 (T i ∩ U j))
    (eq : ∀ i j k x, x ∈ T i ∩ U j ∩ U k → p i k x - p i j x = c.val j k x)
    (bounded : ∃ b, rawB b = c) (i : ι) [Fintype ι] :
    ∃ M, ∀ x ∈ U i, ‖p i i x‖ ≤ M := by
  classical
  obtain ⟨b,rfl⟩ := bounded
  let f := (U i).indicator (p i i)
  have local_estimate (x) (hx : x ∈ closure (U i)) :
      ∃ M : ℝ, ∀ᶠ y in 𝓝[Y] x, ‖f y‖ ≤ M := by
    have xt : x ∈ T i := E.vt i ((E.easy i).small hx)
    have xy := (E.easy i).sub xt
    obtain ⟨j,hj⟩ := E.cov.cov x xy
    have op := (E.easy i).op'.inter (E.cov.op j)
    obtain ⟨M,m⟩ := Frame.local_bound tame H hd sy op (hp i j) ⟨xt,hj⟩ xy
    refine ⟨max 0 (‖b‖ + M),?_⟩
    filter_upwards [op x ⟨xt,hj⟩,m] with y hy hm
    by_cases hu : y ∈ U i
    · rw [show f y = p i i y from indicator_of_mem hu _]
      have e := eq i j i y ⟨hy,hu⟩
      rw [sub_eq_iff_eq_add.mp e]
      exact ((norm_add_le _ _).trans (add_le_add (atB b _ _ _) hm)).trans (le_max_right _ _)
    · rw [show f y = 0 from indicator_of_notMem hu _,norm_zero]
      exact le_max_left _ _
  have ky := (E.easy i).small.trans (E.enlarged.sub i)
  obtain ⟨M,_,bound⟩ := local_to_global_bound (nested_compact H (E.cov.sub i)) ky
    (fun x => ‖f x‖) local_estimate
  exact ⟨M,fun x hx => by simpa only [f,indicator_of_mem hx] using bound _ (subset_closure hx)⟩

lemma larger_cocycle (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d)
    (sy : Y ⊆ D.X) (c : B (F.space 0) U)
    (p : ι → ι → HSpace n → ℂ) (hp : ∀ i j, p i j ∈ F.space 0 (T i ∩ U j))
    (eq : ∀ i j k x, x ∈ T i ∩ U j ∩ U k → p i k x - p i j x = c.val j k x) :
    ∃ b : BB (F.space 0) V, ∀ i j x, x ∈ U i ∩ U j →
      (rawB b).val i j x = p i j x - p j j x := by
  classical
  obtain ⟨y,hy⟩ := H.ne
  obtain ⟨i0,_⟩ := E.cov.cov y hy
  have pick (x) : ∃ i, x ∈ Y → x ∈ U i := by
    by_cases h : x ∈ Y
    · obtain ⟨i,hi⟩ := E.cov.cov x h
      exact ⟨i,fun _ => hi⟩
    · exact ⟨i0,fun h' => (h h').elim⟩
  choose k hk using pick
  let f (i j : ι) (x) := p i (k x) x - p j (k x) x
  have agree (i j l : ι) (x) (hx : x ∈ T i ∩ T j ∩ U l) :
      f i j x = p i l x - p j l x := by
    have hl := hk x (E.cov.sub l hx.2)
    have a := eq i l (k x) x ⟨⟨hx.1.1,hx.2⟩,hl⟩
    have b := eq j l (k x) x ⟨⟨hx.1.2,hx.2⟩,hl⟩
    unfold f
    linear_combination a - b
  have hol (i j) : f i j ∈ F.space 0 (T i ∩ T j) := by
    apply space_local E.cov (inter_subset_left.trans (E.easy i).sub)
    intro l
    have a := (F.restricts 0).on
      (show T i ∩ T j ∩ U l ⊆ T i ∩ U l from fun _ h => ⟨h.1.1,h.2⟩) (hp i l)
    have b := (F.restricts 0).on
      (show T i ∩ T j ∩ U l ⊆ T j ∩ U l from fun _ h => ⟨h.1.2,h.2⟩) (hp j l)
    exact F.restricts 0 Subset.rfl ((F.space 0 _).sub_mem a b)
      (fun x hx => agree i j l x hx)
  let t : B (F.space 0) V :=
    ⟨fun i j => (V i ∩ V j).indicator (f i j),by
      refine ⟨fun i j => F.restricts 0 (inter_subset_inter (E.vt i) (E.vt j))
        (hol i j) (fun _ h => indicator_of_mem h _),fun _ _ _ h =>
          indicator_of_notMem h _,?_⟩
      intro i j l x hx
      simp only [indicator_of_mem hx.1,indicator_of_mem (show x ∈ V j ∩ V l from ⟨hx.1.2,hx.2⟩),
        indicator_of_mem (show x ∈ V i ∩ V l from ⟨hx.1.1,hx.2⟩),f,sub_add_sub_cancel]⟩
  have et (i j x) (hx : x ∈ V i ∩ V j) : t.val i j x = f i j x := indicator_of_mem hx (f i j)
  have bound (i j) : ∃ M, ∀ x ∈ V i ∩ V j, ‖t.val i j x‖ ≤ M := by
    let K := closure (V i) ∩ closure (V j)
    have sub : K ⊆ T i ∩ T j := inter_subset_inter (E.easy i).large (E.easy j).large
    have ky := sub.trans (inter_subset_left.trans (E.easy i).sub)
    have ck : IsCompact K := H.cpt.of_isClosed_subset (isClosed_closure.inter isClosed_closure) ky
    obtain ⟨M,_,hb⟩ := Frame.bounded_on tame H hd sy
      ((E.easy i).op'.inter (E.easy j).op') ck ky sub (hol i j)
    exact ⟨M,fun x hx => by rw [et _ _ _ hx];exact hb x ⟨subset_closure hx.1,subset_closure hx.2⟩⟩
  obtain ⟨b,e⟩ := packB t bound
  refine ⟨b,?_⟩
  intro i j x hx
  rw [e,et i j x ⟨E.uv i hx.1,E.uv j hx.2⟩]
  exact agree i j j x ⟨⟨E.ut i hx.1,E.ut j hx.2⟩,hx.2⟩


/-- Every cocycle is a coboundary plus the restriction of a bounded
cocycle from the larger cover. For a bounded input the primitive can
itself be taken bounded. -/
lemma separate [Fintype ι] (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d)
    (sy : Y ⊆ D.X)
    (R : ↥(BB (F.space 0) V) →L[ℂ] ↥(BB (F.space 0) U))
    (res : ∀ b i j x, x ∈ U i ∩ U j → (rawB (R b)).val i j x = (rawB b).val i j x)
    (c : B (F.space 0) U) :
    ∃ (a : A (F.space 0) U) (b : BB (F.space 0) V),
        diff (F.restricts 0) U a + rawB (R b) = c ∧
        ((∃ v, rawB v = c) → ∃ w, rawA w = a) := by
  choose p hp eq using fun i => (E.easy i).solve c
  obtain ⟨b,hb⟩ := E.larger_cocycle tame H hd sy c p hp eq
  let a : A (F.space 0) U :=
    ⟨fun i => (U i).indicator (p i i),fun i => F.restricts 0
      (show U i ⊆ T i ∩ U i from fun _ h => ⟨E.ut i h,h⟩) (hp i i) (fun _ h => indicator_of_mem h _),
      fun _ _ h => indicator_of_notMem h _⟩
  have ea (i) (x) (hx : x ∈ U i) : a.val i x = p i i x := indicator_of_mem hx (p i i)
  refine ⟨a,b,extB ?_,?_⟩
  · intro i j x hx
    change (diff (F.restricts 0) U a).val i j x + (rawB (R b)).val i j x = c.val i j x
    rw [diff_apply _ a hx,ea _ _ hx.2,ea _ _ hx.1,res b i j x hx,hb i j x hx,
      add_comm,sub_add_sub_cancel]
    exact eq i i j x ⟨⟨E.ut i hx.1,hx.1⟩,hx.2⟩
  · intro bound
    apply packA
    intro i
    obtain ⟨M,h⟩ := E.diagonal_bounded tame H hd sy c p hp eq bound i
    exact ⟨M,fun x hx => by rw [ea i x hx];exact h x hx⟩

end Enlargement
end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n d r h : ℕ} {D : Bundle n d r} {F : Frame D} {Y : Set (HSpace n)}
    {ι : Type} [Fintype ι] {U V T : ι → Set (HSpace n)}

/-- A compact restriction after a split of cocycles. The finite
dimensional quotient uses all cocycles on the original cover. -/
theorem Enlargement.finite (E : Enlargement F Y U V T)
    (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d) (sy : Y ⊆ D.X) :
    FiniteDimensional ℂ (↥(B (F.space 0) U) ⧸ LinearMap.range (diff (F.restricts 0) U)) := by
  have su i := (E.cov.sub i).trans sy
  have sv i := (E.enlarged.sub i).trans sy
  let : CompleteSpace ↥(BA (F.space 0) U) := (closedA tame su).completeSpace_coe
  let : CompleteSpace ↥(BB (F.space 0) U) := (closedB tame su).completeSpace_coe
  let : CompleteSpace ↥(BB (F.space 0) V) := (closedB tame sv).completeSpace_coe
  obtain ⟨D₀,ed⟩ := bounded_d (F.restricts 0) U
  obtain ⟨R,res⟩ := bounded_r (F.restricts 0) E.uv
  have comp := compact_restriction tame H hd sy E.enlarged (fun i => (E.easy i).small) R res
  let d' := D₀.comp (ContinuousLinearMap.fst ℂ _ ↥(BB (F.space 0) V))
  let t' := R.comp (ContinuousLinearMap.snd ℂ ↥(BA (F.space 0) U) _)
  let B₀ := LinearMap.range (diff (F.restricts 0) U)
  have zero (a) : B₀.mkQ (diff (F.restricts 0) U a) = 0 :=
    LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact ⟨a,rfl⟩)
  refine CechFinite.compact_cokernel d' t' (B₀.mkQ.comp rawB)
    (comp.comp_clm (ContinuousLinearMap.snd ℂ _ _)) ?_ ?_ ?_
  · intro z
    obtain ⟨a,b,e,bd⟩ := E.separate tame H hd sy R res (rawB z)
    obtain ⟨w,hw⟩ := bd ⟨z,rfl⟩
    refine ⟨(w,b),rawB_inj ?_⟩
    change rawB (D₀ w + R b) = rawB z
    rw [map_add,ed,hw,e]
  · intro q
    obtain ⟨c,rfl⟩ := B₀.mkQ_surjective q
    obtain ⟨a,b,e,_⟩ := E.separate tame H hd sy R res c
    refine ⟨R b,?_⟩
    rw [LinearMap.comp_apply,← e,map_add,zero,zero_add]
  · intro x
    change B₀.mkQ (rawB (D₀ x.1)) = 0
    rw [ed,zero]

lemma initial (tame : F.Tame) : InitialFinite F := by
  intro h Y hd sy H N U sub op cov rm
  have cover : Cover Y U := ⟨sub,op,cov⟩
  obtain ⟨V,T,e⟩ := F.covers_split hd sy cover rm
  exact (show Enlargement F Y U V T from ⟨cover,e⟩).finite tame H hd sy

theorem section_result : DenseProjection.Twisted := by
  apply reduce_H3
  intro n d r D
  obtain ⟨F,tame⟩ := Frame.tame_exists D
  exact ⟨F,initial tame⟩

end
end FlagCech

end

end

section

open Set Filter Function Metric
open scoped ContDiff Topology BigOperators
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section
variable {d n : ℕ} {X : Set (HSpace n)}

/-- A projection of the homogeneous cone has full image near the first
coordinate vector. No global projective dimension theorem is needed. -/
lemma cone_open (hy : SmoothProj n d X) :
    ∃ R : Vec n →L[ℂ] (ℂ × HChartSpace d), ∀ᶠ y in 𝓝 ((1:ℂ),(0:HChartSpace d)),
      ∃ w : Vec n, w ≠ 0 ∧ projPt w ∈ X ∧ R w = y := by
  obtain ⟨x,hx⟩ := hy.2.1.nonempty
  obtain ⟨U,V,p,q,hp,_,xv,img,_,_,di⟩ := hy.2.2 x hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun t => projPt (p t)) '' U by rw [img];exact ⟨hx,xv⟩)
  have dp := (hp.2.1 u hu).differentiableAt (hp.1.mem_nhds hu)
  obtain ⟨R,e⟩ := retract_of_inj (jet p u) (jet_inj dp (hp.2.2 _ hu).1 (di _ hu))
  let f := R ∘ cone p
  have df : HasFDerivAt f (R.comp (jet p u)) ((1:ℂ),u) :=
    R.hasFDerivAt.comp _ (cone_deriv dp)
  have sm : ContDiffAt ℂ 1 f ((1:ℂ),u) := by
    have dd := ((ComplexLocal.smooth hp.1 hp.2.1).contDiffAt (hp.1.mem_nhds hu)).of_le
      (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    exact R.contDiff.contDiffAt.comp _ (contDiffAt_fst.smul (dd.comp (f:=Prod.snd) _ contDiffAt_snd))
  have eq : f (1,u) = ((1:ℂ),(0:HChartSpace d)) := by
    have h := e (1,0)
    rw [jet_apply,map_zero,add_zero,one_smul] at h
    simpa [f,cone] using h
  have oe : Filter.map f (𝓝 ((1:ℂ),u)) = 𝓝 ((1:ℂ),(0:HChartSpace d)) := by
    rw [← eq]
    apply (sm.hasStrictFDerivAt' df one_ne_zero).map_nhds_eq_of_surj
    exact LinearMap.range_eq_top.mpr (fun a => ⟨a,e a⟩)
  refine ⟨R,?_⟩
  rw [← oe,Filter.eventually_map]
  filter_upwards [(isOpen_ne.prod hp.1).mem_nhds
    (show ((1:ℂ),u) ∈ {z : ℂ | z ≠ 0} ×ˢ U from ⟨one_ne_zero,hu⟩)] with y hy'
  refine ⟨y.1 • p y.2,smul_ne_zero hy'.1 (hp.2.2 _ hy'.2).1,?_,rfl⟩
  rw [projPt_smul _ hy'.1]
  exact (hp.2.2 _ hy'.2).2

lemma finite_scale {I : Type} [Fintype I] (hy : SmoothProj n d X) (a : I → HChartSpace d) :
    ∃ (R : Vec n →L[ℂ] (ℂ × HChartSpace d)) (c : ℂ), c ≠ 0 ∧
      ∀ i, ∃ w : Vec n, w ≠ 0 ∧ projPt w ∈ X ∧ R w = (1,c • a i) := by
  obtain ⟨R,h⟩ := cone_open hy
  have hi (i : I) : ∀ᶠ c : ℂ in 𝓝 0, ∃ w : Vec n, w ≠ 0 ∧ projPt w ∈ X ∧ R w = (1,c • a i) := by
    have t : Tendsto (fun c : ℂ => ((1:ℂ),c • a i)) (𝓝 0) (𝓝 ((1:ℂ),(0:HChartSpace d))) := by
      have e : Continuous (fun c : ℂ => ((1:ℂ),c • a i)) := by fun_prop
      simpa using e.tendsto 0
    exact t.eventually h
  have ev := Filter.eventually_all.mpr hi
  have en : ∀ᶠ c : ℂ in 𝓝[≠] 0, c ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c,cn,hc⟩ := (Filter.Eventually.and en
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨R,c,cn,hc⟩

open MvPolynomial

lemma linear_coeff (L : Vec n →L[ℂ] ℂ) (w : Vec n) :
    ∑ i, L (Pi.single i 1) * w i = L w := by
  have e : ∑ i, w i • (Pi.single i (1:ℂ) : Vec n) = w := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h := congrArg L e
  rw [map_sum] at h
  simpa only [map_smul,smul_eq_mul,mul_comm] using h

/-- Choose linear coordinates so the projected chart meets every node of
a specified finite grid in the affine target. The scaling is chosen after
the grid size. -/
lemma hit_grid (hy : SmoothProj n d X) (N : ℕ) :
    ∃ (b : Fin (d+1) → MvPolynomial (Fin (n+1)) ℂ) (B : Vec n),
      (∀ t, (b t).IsHomogeneous 1) ∧ (∀ w, eval w (b 0) = ∑ i, B i * w i) ∧
      ∀ i : Fin d → Fin N, ∃ w : Vec n, w ≠ 0 ∧ projPt w ∈ X ∧ eval w (b 0) ≠ 0 ∧
        ∀ t : Fin d, eval w (b t.succ) = ((i t).val : ℂ) * eval w (b 0) := by
  let a : (Fin d → Fin N) → HChartSpace d := fun i t => (i t).val
  obtain ⟨R,c,cn,h⟩ := finite_scale hy a
  let L : Fin (d+1) → Vec n →L[ℂ] ℂ := Fin.cons
    (c • (ContinuousLinearMap.fst ℂ ℂ (HChartSpace d)).comp R)
    (fun t => (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin d => ℂ) t).comp
      ((ContinuousLinearMap.snd ℂ ℂ (HChartSpace d)).comp R))
  let coeffAt (t : Fin (d+1)) (j : Fin (n+1)) := L t (Pi.single j 1)
  let b (t : Fin (d+1)) : MvPolynomial (Fin (n+1)) ℂ := ∑ j, C (coeffAt t j) * MvPolynomial.X j
  have eb (w : Vec n) (t) : eval w (b t) = L t w := by
    simp only [b,map_sum,map_mul,eval_C,eval_X,coeffAt]
    exact linear_coeff _ _
  refine ⟨b,coeffAt 0,fun t => IsHomogeneous.sum _ _ _ (fun j _ =>
    (isHomogeneous_X ℂ j).C_mul _),?_,?_⟩
  · intro w
    rw [eb]
    exact (linear_coeff _ _).symm
  intro i
  obtain ⟨w,wn,wx,hw⟩ := h i
  have z : eval w (b 0) = c := by
    rw [eb]
    simp only [L,Fin.cons_zero]
    change c * (R w).1 = c
    rw [hw,mul_one]
  refine ⟨w,wn,wx,z.symm ▸ cn,fun t => ?_⟩
  rw [z,eb]
  simp only [L,Fin.cons_succ]
  change (R w).2 t = _ 
  rw [hw]
  exact mul_comm c ((i t).val : ℂ)

end
end FlagCech

end

section

open OMA.S_wp_hodge_conjecture DenseProjection
open MeasureTheory Metric Set MvPolynomial
open scoped BigOperators Classical Topology
namespace DenseFrame
noncomputable section

lemma proper_support {n d h : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n d X)
    (F : (Fin (n+1) → ℂ) → ℂ)
    (hol : ∀ p : HChartSpace d → (Fin (n+1) → ℂ), HolLiftInto X (ball 0 10) p →
      DifferentiableOn ℂ (fun y => F (p y)) (closedBall 0 9))
    (hom : ∀ w, w ≠ 0 → projPt w ∈ X → ∀ a : ℂ, a ≠ 0 → F (a • w) = a^h * F w)
    (hc : ContinuousOn F {z | z ≠ 0 ∧ projPt z ∈ X})
    (hd : ∀ z, z ≠ 0 → projPt z ∈ X → z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∧ F w ≠ 0})
    : ∃ Y ⊆ X, (X \ Y).Nonempty ∧ ProjAlg n Y ∧
      ∃ B : Fin (n+1) → ℂ, ∀ z, z ≠ 0 → projPt z ∈ X \ Y →
        (∑ i, B i * z i) ≠ 0 ∧ F z ≠ 0 := by
  obtain ⟨r,c,test⟩ := samples hx (h+d)
  let N := r * c^d + 1
  have np : 0 < N := Nat.succ_pos _
  obtain ⟨S,z,size,detect⟩ := test N np
  have lt : Fintype.card (Fin r × (Fin d → S)) < N * Fintype.card (Fin d → Fin N) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      size, Nat.mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos np d)
  obtain ⟨b,B,hb,eb,hit⟩ := FlagCech.hit_grid hx N
  obtain ⟨P,hP,inter⟩ := interpolation_forms b hb N
  let Q (j : Fin N) (i : Fin d → Fin N) := b 0 ^ (h*(N-j.val)) * P i
  have hQ (j i) : (Q j i).IsHomogeneous (h*(N-j.val)+d*N) := by
    simpa only [one_mul] using ((hb 0).pow (h*(N-j.val))).mul (hP i)
  obtain ⟨a,ne,eq⟩ := homogeneous_dependence F hol hom z lt detect Q hQ
  let A := fun j => ∑ i, C (a j i) * Q j i
  let T := Finset.univ.filter (fun j => ∃ i, a j i ≠ 0)
  have nt : T.Nonempty := by
    obtain ⟨j,hj⟩ := ne
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let k := T.min' nt
  obtain ⟨i,ai⟩ := (Finset.mem_filter.mp (T.min'_mem nt)).2
  have early : ∀ j < k, A j = 0 := by
    intro j hj
    refine Finset.sum_eq_zero ?_
    intro i _
    have az : a j i = 0 := by
      by_contra bad
      exact hj.not_ge (T.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,bad⟩))
    rw [az,map_zero,zero_mul]
  have hA : (A k).IsHomogeneous (h*(N-k.val)+d*N) :=
    IsHomogeneous.sum _ _ _ (fun l _ => (hQ k l).C_mul _)
  have zero (w) (wn : w ≠ 0) (wx : projPt w ∈ X) (fw : F w = 0) : eval w (A k) = 0 := by
    exact initial_coefficient hc (fun z hz => by
      simpa only [mem_ofPred_eq, and_assoc] using hd z hz.1 hz.2) A
      (fun z hz => eq z hz.1 hz.2) k early w ⟨wn,wx⟩ fw
  obtain ⟨w,wn,wx,b0,hv⟩ := hit i
  have neq : eval w (A k) ≠ 0 := by
    obtain ⟨n0,z0⟩ := inter i w b0 hv
    simp only [A,Q,map_sum,map_mul,eval_C,map_pow]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_]
    · exact mul_ne_zero ai (mul_ne_zero (pow_ne_zero _ b0) n0)
    · intro l _ nel
      rw [z0 l nel,mul_zero,mul_zero]
  obtain ⟨Y,sub,alg,cut⟩ := cut_by_equation hx.1 ((hb 0).mul hA)
  refine ⟨Y,sub,⟨projPt w,wx,?_⟩,alg,B,?_⟩
  · intro wy
    have bad := (cut w wn wx).mp wy
    rw [map_mul] at bad
    exact mul_ne_zero b0 neq bad
  · intro z zn zy
    have nz := mt (cut z zn zy.1).mpr zy.2
    rw [map_mul,eb] at nz
    exact ⟨left_ne_zero_of_mul nz,fun h => right_ne_zero_of_mul nz (zero z zn zy.1 h)⟩

theorem frame : OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.H1 := by
  intro n k X hx r U g op cov cg ng hg coc
  obtain ⟨m,s,cs,ms,hs,gs,ds⟩ := regular_twists FlagCech.section_result n k X hx r U g op cov cg ng hg coc
  obtain ⟨l,t,ct,mt,ht,gt,dt⟩ := regular_twists FlagCech.section_result n k X hx r U (fun i j => g j i) op cov
    (fun i j => (cg j i).mono (fun x h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩))
    (fun i j x h => ng j i x ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
    (fun i j V p hp y hy h => hg j i V p hp y hy ⟨h.2,h.1⟩)
    (fun i j b x h => (mul_comm _ _).trans (coc b j i x ⟨⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,h.1.1.2⟩))
  have glue (i j z) (zn : z ≠ 0) (zx : projPt z ∈ X ∩ U i ∩ U j) :
      s i z * t i z = s j z * t j z := by
    let x := projPt z
    have ii : g i i x = 1 := by
      have hh : x ∈ X ∩ U i ∩ U i := ⟨zx.1,zx.1.2⟩
      exact mul_left_cancel₀ (ng i i x hh)
        ((coc i i i x ⟨hh,zx.1.2⟩).trans (mul_one _).symm)
    rw [gs i j z zn zx,gt i j z zn zx]
    calc
      _ = (g i j x * g j i x) * (s i z * t i z) := by
        rw [coc i j i x ⟨zx,zx.1.2⟩,ii,one_mul]
      _ = _ := by dsimp only [x]; ring
  obtain ⟨F,cf,agree⟩ := descend_products op cov (fun i z => s i z * t i z)
    (fun i => (cs i).mul (ct i)) glue
  have hol (p : HChartSpace (k+1) → (Fin (n+1) → ℂ))
      (hp : HolLiftInto X (ball 0 10) p) :
      DifferentiableOn ℂ (fun y => F (p y)) (closedBall 0 9) := by
    intro y hy
    have hy' : y ∈ ball (0 : HChartSpace (k+1)) 10 := closedBall_subset_ball (by norm_num) hy
    obtain ⟨yn,yx⟩ := hp.2.2 y hy'
    obtain ⟨i,yi⟩ := mem_iUnion.mp (cov yx)
    have c := (continuousAt_projPt yn).comp
      ((hp.2.1.continuousOn y hy').continuousAt (hp.1.mem_nhds hy'))
    have near : ∀ᶠ w in 𝓝 y, projPt (p w) ∈ U i := c.preimage_mem_nhds ((op i).mem_nhds yi)
    apply DifferentiableAt.differentiableWithinAt
    apply ((hs i _ p hp y hy' yi).mul (ht i _ p hp y hy' yi)).congr_of_eventuallyEq
    filter_upwards [near,hp.1.mem_nhds hy'] with w wi wb
    exact agree i (p w) (hp.2.2 w wb).1 ⟨(hp.2.2 w wb).2,wi⟩
  have hom (z) (zn : z ≠ 0) (zx : projPt z ∈ X) (a : ℂ) (an : a ≠ 0) :
      F (a • z) = a^(m+l) * F z := by
    obtain ⟨i,zi⟩ := mem_iUnion.mp (cov zx)
    have h : projPt z ∈ X ∩ U i := ⟨zx,zi⟩
    rw [agree i z zn h,agree i _ (smul_ne_zero an zn) (by rw [projPt_smul _ an]; exact h),
      ms _ _ zn h _ an,mt _ _ zn h _ an,pow_add]
    ring
  have dens (z) (zn : z ≠ 0) (zx : projPt z ∈ X) :
      z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∧ F w ≠ 0} := by
    obtain ⟨i,zi⟩ := mem_iUnion.mp (cov zx)
    let D := {w | w ≠ 0 ∧ projPt w ∈ X ∩ U i}
    have p := dense_product D (s i) (t i) (cs i)
      (fun w h => by simpa only [D,mem_ofPred_eq,and_assoc] using ds i w h.1 h.2)
      (fun w h => by simpa only [D,mem_ofPred_eq,and_assoc] using dt i w h.1 h.2)
      z ⟨zn,zx,zi⟩
    refine closure_mono ?_ p
    rintro w ⟨⟨wn,wx⟩,nz⟩
    exact ⟨wn,wx.1,by rw [agree i w wn wx]; exact nz⟩
  obtain ⟨Y,sub,proper,alg,B,good⟩ := proper_support hx F hol hom cf dens
  obtain ⟨v,cv,hv⟩ := linear_lift B
  have lifts (x) (h : x ∈ X \ Y) : v x ≠ 0 ∧ projPt (v x) = x ∧ F (v x) ≠ 0 := by
    have ⟨_,_,desc⟩ := hx.1
    obtain ⟨z,zn,e,_⟩ := (desc _).mp h.1
    subst x
    obtain ⟨vn,ve⟩ := hv z zn (good _ zn h).1
    exact ⟨vn,ve,(good _ vn (by rw [ve]; exact h)).2⟩
  refine ⟨Y,sub,proper,alg,fun i => t i ∘ v,?_,?_,?_⟩
  · intro i
    apply (ct i).comp cv.continuousOn
    intro x h
    obtain ⟨vn,ve,_⟩ := lifts x h.1
    exact ⟨vn,by rw [ve]; exact ⟨h.1.1,h.2⟩⟩
  · intro i x h
    obtain ⟨vn,ve,vf⟩ := lifts x h.1
    rw [agree i _ vn (by rw [ve]; exact ⟨h.1.1,h.2⟩)] at vf
    exact right_ne_zero_of_mul vf
  · intro i j x h
    obtain ⟨vn,ve,_⟩ := lifts x h.1.1
    have e := gt j i _ vn (by rw [ve]; exact ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩)
    rw [ve] at e
    exact e

end
end DenseFrame

end

theorem omaChildProof0 : OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.H1 := by
  exact DenseFrame.frame

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 Set MeasureTheory Filter
open scoped Topology

/-!
# Avoiding a proper projective subset by a complementary linear space

Credit: @William7743. The pivot-column argument adapts the top-case
proof by @Baseball6438 as ported by @matthewalbert-tech in R2.
The equal-dimension argument uses complex lines and Fubini on the
space of matrices. The projective-scaling lemmas retain their sources
below. The proof applies to all proper closed algebraic subsets, including singular ones.
-/

namespace ProperDrop

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {U : Set E} {F : E → ℂ}

lemma ray_convex (cu : Convex ℝ U) (a y : E) :
    Convex ℝ {z : ℂ | a + z • (y - a) ∈ U} := by
  intro u hu v hv r s hr hs e
  change a + (r • u + s • v) • (y - a) ∈ U
  have l : a + (r • u + s • v) • (y - a) =
      r • (a + u • (y-a)) + s • (a + v • (y-a)) := by
    rw [add_smul,smul_assoc,smul_assoc,smul_add,smul_add,add_add_add_comm,
      ← add_smul,e,one_smul]
  rw [l]
  exact cu hu hv hr hs e

lemma ray_null (op : IsOpen U) (cu : Convex ℝ U) (hf : DifferentiableOn ℂ F U)
    {a : E} (ha : a ∈ U) (ne : F a ≠ 0) (y : E) :
    ∀ᵐ z : ℂ ∂Measure.addHaar, a + z • (y-a) ∉ {x ∈ U | F x = 0} := by
  let f := fun z : ℂ => a + z • (y-a)
  have df : Differentiable ℂ f := by unfold f; fun_prop
  let S := f ⁻¹' U
  have os : IsOpen S := op.preimage df.continuous
  have dh : DifferentiableOn ℂ (F ∘ f) S := hf.comp df.differentiableOn (fun _ h => h)
  have an : AnalyticOnNhd ℂ (F ∘ f) S := fun z h => dh.analyticAt (os.mem_nhds h)
  obtain left | right := an.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (ray_convex cu a y).isPreconnected
  · have h := left (show (0:ℂ) ∈ S by simpa [S,f] using ha)
    exact (ne (by simpa [f] using h)).elim
  have h : ∀ᵐ z ∂(Measure.addHaar.restrict S), (F ∘ f) z ≠ 0 :=
    ae_restrict_le_codiscreteWithin os.measurableSet right
  filter_upwards [(ae_restrict_iff' os.measurableSet).mp h] with z hz
  exact fun g => hz g.1 g.2

lemma analytic_null [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (op : IsOpen U) (cu : Convex ℝ U) (hf : DifferentiableOn ℂ F U)
    {a : E} (ha : a ∈ U) (ne : F a ≠ 0) :
    Measure.addHaar {x ∈ U | F x = 0} = 0 := by
  let T := {x ∈ U | F x = 0}
  have os : IsOpen {x ∈ U | F x ≠ 0} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    have c := hf.continuousOn.continuousAt (op.mem_nhds hx.1)
    exact inter_mem (op.mem_nhds hx.1) (c.eventually_ne hx.2)
  have mt : MeasurableSet T := by
    rw [show T = U \ {x ∈ U | F x ≠ 0} by ext x; simp [T]]
    exact op.measurableSet.diff os.measurableSet
  let f := fun v : E × ℂ => a + v.2 • (v.1-a)
  have cf : Continuous f := by unfold f; fun_prop
  have eq : ∀ᵐ z : ℂ ∂Measure.addHaar, ∀ᵐ y : E ∂Measure.addHaar,
      a + z • (y-a) ∉ T :=
    (Measure.ae_ae_comm (p := fun y z => a + z • (y-a) ∉ T)
      (mt.preimage cf.measurable).compl).mp (Eventually.of_forall (ray_null op cu hf ha ne))
  obtain ⟨z,zero,hz⟩ := ((show ∀ᵐ z : ℂ ∂Measure.addHaar, z ≠ 0 from
    by rw [ae_iff]; simp).and eq).exists
  let D := {y : E | a + z • (y-a) ∈ T}
  have nd : Measure.addHaar D = 0 := by simpa [ae_iff,D] using hz
  let g := fun u : E => a + z • (u-a)
  have dg : Differentiable ℝ g := by unfold g; fun_prop
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    Measure.addHaar dg.differentiableOn nd)
  intro y hy
  refine ⟨a + z⁻¹ • (y-a),?_,?_⟩
  · simpa [D,T,smul_inv_smul₀ zero] using hy
  · simp [g,smul_inv_smul₀ zero]

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.lean
lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]


lemma smooth_eval {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ) :
    Differentiable ℂ (fun z : ι → ℂ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simp only [MvPolynomial.eval_C]; exact differentiable_const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

variable {n d : ℕ} {X T : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → Fin (n+1) → ℂ}

lemma separating_equation (hg : HolLiftInto X U g) (ht : ProjAlg n T)
    {a : HChartSpace d} (ha : a ∈ U) (ne : projPt (g a) ∉ T) :
    ∃ F : HChartSpace d → ℂ, DifferentiableOn ℂ F U ∧ F a ≠ 0 ∧
      ∀ u ∈ U, projPt (g u) ∈ T → F u = 0 := by
  obtain ⟨A,hom,eq⟩ := ht
  obtain ⟨p,hp,np⟩ : ∃ p ∈ A, MvPolynomial.eval (g a) p ≠ 0 := by
    by_contra! h
    exact ne ((eq _).mpr ⟨_,(hg.2.2 _ ha).1,rfl,h⟩)
  refine ⟨(fun z => MvPolynomial.eval z p) ∘ g,
    (smooth_eval p).comp_differentiableOn hg.2.1,np,?_⟩
  intro u hu htu
  obtain ⟨w,nw,ew,z⟩ := (eq _).mp htu
  obtain ⟨t,_,et⟩ := exists_smul_of_projPt_eq (hg.2.2 _ hu).1 nw ew.symm
  obtain ⟨l,hl⟩ := hom p hp
  change MvPolynomial.eval (g u) p = 0
  rw [et,eval_smul hl,z p hp,mul_zero]

lemma convex_patch (hx : SmoothProj n d X) (x : HSpace n) (h : x ∈ X) :
    ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n)) (g : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U g ∧ Convex ℝ U ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V := by
  obtain ⟨D,W,f,b,hf,ow,xw,im,hb,inv,_⟩ := hx.2.2 x h
  obtain ⟨a,ha,ea⟩ := (show x ∈ (fun u => projPt (f u)) '' D from im.symm ▸ ⟨h,xw⟩)
  change projPt (f a) = x at ea
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp hf.1 a ha
  let B := Metric.ball a r
  have cb := continuousOn_iff_continuous_domRestrict.mp hb
  obtain ⟨V,ov,e⟩ := isOpen_induced_iff.mp (Metric.isOpen_ball.preimage cb :
    IsOpen (((X ∩ W).domRestrict b) ⁻¹' B))
  have test (y) (hy : y ∈ X ∩ W) : y ∈ V ↔ b y ∈ B := by
    change (⟨y,hy⟩ : ↥(X ∩ W)) ∈ Subtype.val ⁻¹' V ↔ _
    rw [e]
    rfl
  refine ⟨B,W ∩ V,f,⟨Metric.isOpen_ball,hf.2.1.mono sub,
    fun _ hu => hf.2.2 _ (sub hu)⟩,convex_ball _ _,ow.inter ov,
    ⟨xw,(test x ⟨h,xw⟩).mpr ?_⟩,?_⟩
  · rw [← ea,inv a ha]
    exact Metric.mem_ball_self pos
  · ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      have m : projPt (f u) ∈ X ∩ W := im ▸ mem_image_of_mem (fun u => projPt (f u)) (sub hu)
      exact ⟨m.1,m.2,(test _ m).mpr (by rwa [inv u (sub hu)])⟩
    · intro hy
      have yw : y ∈ X ∩ W := ⟨hy.1,hy.2.1⟩
      have yb := (test y yw).mp hy.2.2
      rw [← im] at yw
      obtain ⟨u,hu,rfl⟩ := yw
      refine ⟨u,?_,rfl⟩
      exact (inv u hu) ▸ yb

end

section

variable {n d : ℕ} {X T : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → Fin (n+1) → ℂ}

lemma projective_cont {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i).star)).continuousAt
    (normSum_ne_zero' hz)

lemma full_patch (hg : HolLiftInto X U g) (cu : Convex ℝ U) (ht : ProjAlg n T)
    {a : HChartSpace d} (ha : a ∈ U) (ne : projPt (g a) ∉ T) :
    (fun u => projPt (g u)) '' U ⊆ closure (X \ T) := by
  obtain ⟨F,dF,nF,van⟩ := separating_equation hg ht ha ne
  have null := analytic_null hg.1 cu dF ha nF
  rintro _ ⟨u,hu,rfl⟩
  apply mem_closure_iff.mpr
  intro O op hit
  have atU : U ∈ 𝓝 u := hg.1.mem_nhds hu
  have cp : ContinuousAt (fun t => projPt (g t)) u :=
    (projective_cont (hg.2.2 u hu).1).comp (hg.2.1.continuousOn.continuousAt atU)
  have pos := Measure.measure_pos_of_mem_nhds Measure.addHaar
    (inter_mem atU (cp.preimage_mem_nhds (op.mem_nhds hit)))
  by_contra bad
  refine pos.ne' (measure_mono_null ?_ null)
  rintro v ⟨hv,hO⟩
  refine ⟨hv,van v hv ?_⟩
  by_contra nv
  exact bad ⟨_,hO,(hg.2.2 _ hv).2,nv⟩

lemma dense_open_part (hx : SmoothProj n d X) (ht : ProjAlg n T)
    (hn : (X \ T).Nonempty) : X ⊆ closure (X \ T) := by
  let A := closure (X \ T)
  let G := interior (Xᶜ ∪ A)
  have loc (x) (inX : x ∈ X) (mem : x ∈ A) : x ∈ G := by
    obtain ⟨D,V,f,hf,cv,ov,xv,im⟩ := convex_patch hx x inX
    obtain ⟨z,zV,zX,nz⟩ := mem_closure_iff.mp mem V ov xv
    have zIn : z ∈ X ∩ V := ⟨zX,zV⟩
    rw [← im] at zIn
    obtain ⟨a,ha,rfl⟩ := zIn
    have dense := full_patch hf cv ht ha nz
    rw [im] at dense
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ov.mem_nhds xv) ?_)
    intro y hy
    by_cases h : y ∈ X
    · exact Or.inr (dense ⟨h,hy⟩)
    · exact Or.inl h
  obtain ⟨y,hy⟩ := hn
  have left : (X ∩ G).Nonempty := ⟨y,hy.1,loc y hy.1 (subset_closure hy)⟩
  have cover : X ⊆ G ∪ Aᶜ := by
    intro z hz
    exact or_iff_not_imp_right.mpr fun h => loc z hz (not_not.mp h)
  intro z hz
  by_contra ne
  obtain ⟨w,hw,wg,wn⟩ := hx.2.1.isPreconnected G Aᶜ isOpen_interior
    isClosed_closure.isOpen_compl cover left ⟨z,hz,ne⟩
  exact wn ((show w ∈ Xᶜ ∪ A from interior_subset wg).resolve_left fun h => h hw)

end

section

variable {n d : ℕ} {X T : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → Fin (n+1) → ℂ}

lemma pullcolumn_null (hg : HolLiftInto X U g) (cu : Convex ℝ U) (ht : ProjAlg n T)
    {a : HChartSpace d} (ha : a ∈ U) (ne : projPt (g a) ∉ T)
    (i : Fin (n+1)) :
    Measure.addHaar {M : Fin d → Fin (n+1) → ℂ |
      (fun j => M j i) ∈ U ∧ projPt (g (fun j => M j i)) ∈ T ∧
      g (fun j => M j i) i ≠ 0} = 0 := by
  let P := fun (M : Fin d → Fin (n+1) → ℂ) (j : Fin d) => M j i
  let c := fun (j : Fin d) (_ : Fin (n+1)) => a j
  have pc : P c ∈ U := ha
  have dp : Differentiable ℂ P := by unfold P; fun_prop
  have cp : Convex ℝ (P ⁻¹' U) := by
    intro u hu v hv r s hr hs e
    exact cu (show P u ∈ U from hu) (show P v ∈ U from hv) hr hs e
  obtain ⟨F,dF,nF,van⟩ := separating_equation hg ht ha ne
  have d := dF.comp dp.differentiableOn (show MapsTo P (P ⁻¹' U) U from fun _ h => h)
  have null := analytic_null (hg.1.preimage dp.continuous) cp d pc nF
  refine measure_mono_null ?_ null
  intro M h
  exact ⟨h.1,van _ h.1 h.2.1⟩

lemma drop_image_null (hg : HolLiftInto X U g) (cu : Convex ℝ U) (ht : ProjAlg n T)
    {a : HChartSpace d} (ha : a ∈ U) (ne : projPt (g a) ∉ T) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin d → Fin (n + 1) → ℂ) (j : Fin d) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a i) (i.succAbove b)) /
            g (fun a : Fin d => M a i) i
        else M j l) ''
      {M : Fin d → Fin (n + 1) → ℂ | (fun a : Fin d => M a i) ∈ U ∧
        projPt (g (fun a : Fin d => M a i)) ∈ T ∧ g (fun a : Fin d => M a i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (pullcolumn_null hg cu ht ha ne i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin d → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a i)) M := by fun_prop
  have hlift := ((hg.2.1.restrictScalars ℝ _ hM.1).differentiableAt (hg.1.mem_nhds hM.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin d → Fin (n + 1) → ℂ => g (fun a : Fin d => A a i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

lemma row_at_zero {u : HChartSpace d} (hu : u ∈ U) (htu : projPt (g u) ∈ T)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin d → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin d → Fin (n + 1) → ℂ) (j : Fin d) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a i) (i.succAbove b)) /
            g (fun a : Fin d => M a i) i
        else M j l) ''
      {M : Fin d → Fin (n + 1) → ℂ | (fun a : Fin d => M a i) ∈ U ∧
        projPt (g (fun a : Fin d => M a i)) ∈ T ∧ g (fun a : Fin d => M a i) i ≠ 0} := by
  let M : Fin d → Fin (n + 1) → ℂ := fun j l =>
    if l = i then u j else L j l
  have hp : (fun a : Fin d => M a i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by rwa [hp],by rwa [hp],by rwa [hp]⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

end

section

lemma proper_avoids {n d : ℕ} {X Y : Set (HSpace n)}
    (hX : SmoothProj n d X) (hy : Y ⊆ X) (hn : (X \ Y).Nonempty) (hAlg : ProjAlg n Y) :
    ∃ L : Fin d → Fin (n+1) → ℂ, ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ j, (∑ i, L j i * z i) ≠ 0 := by
  classical
  choose U V g hu cu hv hxV himg using fun x : X => convex_patch hX x x.property
  have dense := dense_open_part hX hAlg hn
  have good (x : X) : ∃ u ∈ U x, projPt (g x u) ∉ Y := by
    obtain ⟨y,hyV,hyX,ny⟩ := mem_closure_iff.mp (dense x.property) _ (hv x) (hxV x)
    have m : y ∈ X ∩ V x := ⟨hyX,hyV⟩
    rw [← himg x] at m
    obtain ⟨u,hu,rfl⟩ := m
    exact ⟨u,hu,ny⟩
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin d → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin d → Fin (n + 1) → ℂ) (j : Fin d) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a i) (i.succAbove b)) /
            g x (fun a : Fin d => M a i) i
        else M j l) ''
      {M : Fin d → Fin (n + 1) → ℂ | (fun a : Fin d => M a i) ∈ U x ∧
        projPt (g x (fun a : Fin d => M a i)) ∈ Y ∧ g x (fun a : Fin d => M a i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    obtain ⟨a,ha,ne⟩ := good x
    exact drop_image_null (hu x) (cu x) hAlg ha ne i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin d → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨L, ?_⟩
  intro z hz hzY
  have hzX := hy hzY
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_at_zero huu (he.symm ▸ hzY) i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

theorem proper_support : OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.H2 := by
  intro n k X hX T sub hn ht
  exact ⟨ht,proper_avoids hX sub hn ht⟩

end

end ProperDrop

theorem omaChildProof1 : OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.H2 := by
  exact ProperDrop.proper_support

end

section

/-!
# Moving pieces near an algebraic support

Credit: @William7743. Statement by @Hennyrick. R2 by @matthewalbert-tech.
This file uses my two-open subdivision and projective pair arguments.
It verifies both chains simplex by simplex, so that pulling back the two
opens through an arbitrary continuous map is sufficient. No continuous
choice of labels or lift of the input chain is required.

The subdivision adapts the earlier construction by @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-- Source: https://github.com/William7743/open-math-agents/blob/ca452a0b778804ae504a0b99c38501fc0995f135/proofs/wp-hodge-conjecture.R1.H3.R1.H1.R1.H2.lean
The neighbourhood result is from
-- Source: https://github.com/William7743/open-math-agents/blob/d0b625a92e6a4466567fa6303a31a1431f455634/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R1.H4.lean
The compactness and cone calculations adapt the following proofs.
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
The square-zero lift adapts
https://github.com/William7743/open-math-agents/blob/76a27a3fd1b934b4a3dabf73f756a68946ffb3df/proofs/wp-hodge-conjecture.R2.H3.R1.H1.R1.H2.lean
-/

namespace SmallChainsProof

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

end W863SupportClasses

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi

end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

/-- Reindexing target coordinates is a linear operation on the ambient
vectors; it therefore acts separately on every word vertex. -/
theorem mix_post {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n)
    (u : BarySimplex j) :
    _root_.stdSimplex.map f (mix v u) = mix (fun i => _root_.stdSimplex.map f (v i)) u := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (∑ a, u.val a • (v a).val) =
    ∑ a, u.val a • FunOnFinite.linearMap ℝ ℝ f (v a).val
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

theorem map_mean {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n) :
    _root_.stdSimplex.map f (mean v) = mean (fun i => _root_.stdSimplex.map f (v i)) :=
  mix_post f v _

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

theorem evaluate_under_face {j n : ℕ} (s : Simplex (n+1) E) (v : Fin (j+1) → BarySimplex n)
    (i : Fin (n+2)) :
    evaluate (simplexFace s i) v = evaluate s (fun a => _root_.stdSimplex.map i.succAbove (v a)) :=
  ContinuousMap.ext fun u => congrArg s (mix_post i.succAbove v u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single

theorem realize_inside {j n : ℕ} {X : Set E} (s : Simplex n E) (inside : ∀ u, s u ∈ X)
    (c : (Fin (j+1) → BarySimplex n) →₀ ℚ) : ChainIn X (realize s j c) := by
  classical
  intro t ht u
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := evaluate s) (s := c) (Finsupp.mem_support_iff.mpr ht))
  exact inside (mix v u)

end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_map {j p q : ℕ} (f : Fin (p+1) → Fin (q+1)) (v : Fin (j+1) → BarySimplex p) :
    _root_.stdSimplex.map f (center j v) = center j (fun i => _root_.stdSimplex.map f (v i)) :=
  W863AffineWords.map_mean f v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam

end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))

end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

open CategoryTheory Simplicial
open scoped BigOperators

abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

/-- Pulling a word back along a simplex-category arrow includes all faces and degeneracies. -/
noncomputable def wordObject (V : Type*) : SimplicialObject (ModuleCat ℚ) where
  obj q := ModuleCat.of ℚ (Words q.unop.len V)
  map θ := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (fun v => v ∘ θ.unop.toOrderHom))
  map_id q := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    exact Finsupp.mapDomain_single
  map_comp θ φ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    change Finsupp.mapDomain _ (Finsupp.single v a) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single v a))
    simp only [Finsupp.mapDomain_single]
    exact congrArg (fun w : Word _ V => Finsupp.single w a) (funext fun _ => rfl)

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j).hom

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j + 2) V) :
    boundary j (boundary (j + 1) c) = 0 :=
  ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (wordObject V) j) c

private theorem delta_single {V : Type*} {j : ℕ} (i : Fin (j + 2)) (v : Word (j + 1) V)
    (a : ℚ) : ((wordObject V).δ i).hom (Finsupp.single v a) = Finsupp.single (drop v i) a :=
  Finsupp.mapDomain_single

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  let ev : ((wordObject V) _⦋j + 1⦌ ⟶ (wordObject V) _⦋j⦌) →+ Words j V :=
    { toFun := fun g => g.hom (Finsupp.single v a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun c : Words j V => (-1 : ℤ) ^ i.val • c) (delta_single i v a)

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])

end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)

end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)

end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c

end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)

end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r

end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel

theorem iterate_representative {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ChainIn X (((subdivision j)^[N]) c) ∧ IsCycle (((subdivision j)^[N]) c) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c :=
  ⟨iterate_inside N c hx, iterate_cycle N c hc, iterate_filling N c hx hc⟩

end W863RegisteredSubdivision
end SmallChainsProof


/-!
# A real polynomial gradient inequality on compact sets

By @William7743 for the Hodge neighbourhood and chain steps at LeftToSolve.

The result is a version of the classical Łojasiewicz gradient inequality.
Compare D'Acunto and Kurdyka, Effective Łojasiewicz gradient inequality
for polynomials. No claim of an effective exponent is made here.

The proof uses an algebraic perturbation at fixed parameter, a logarithmic
derivation on the field of real germs, and an exponential barrier on
plane curves. The square-zero lift is adapted from the same author's
proof of wp-hodge-conjecture.R2.H3.R1.H1.R1.H2. No smoothness of the
real zero locus is required.
-/

/-!
Polynomial neighbourhoods, part 1. Elimination above one transcendental
parameter by cancelling leading terms. Avoid any algebraic exceptional
condition which does not hold at the generic point of the chosen curve.
-/
namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

section Division
variable {S : Type} [CommRing S] [IsDomain S]

def Least (I : Ideal (Polynomial S)) (Q : Polynomial S) : Prop :=
  Q ∈ I ∧ Q ≠ 0 ∧ ∀ P ∈ I, P ≠ 0 → Q.natDegree ≤ P.natDegree

omit [IsDomain S] in
lemma choose_least (I : Ideal (Polynomial S)) (hI : ∃ P ∈ I, P ≠ 0) :
    ∃ Q, Least I Q := by
  classical
  have h : ∃ n : ℕ, ∃ P ∈ I, P ≠ 0 ∧ P.natDegree = n := by
    obtain ⟨P,hp,np⟩ := hI
    exact ⟨_,P,hp,np,rfl⟩
  obtain ⟨q,hq,nq,e⟩ := Nat.find_spec h
  refine ⟨q,hq,nq,?_⟩
  intro p hp np
  rw [e]
  exact Nat.find_min' h ⟨p,hp,np,rfl⟩

lemma clear_divides {I : Ideal (Polynomial S)} (Q : Polynomial S) (hQ : Least I Q)
    (P : Polynomial S) (hP : P ∈ I) :
    ∃ a : S, a ≠ 0 ∧ Q ∣ C a * P := by
  classical
  induction P using WellFounded.induction (measure (fun f : Polynomial S => f.natDegree)).wf with
  | h P ih =>
    by_cases np : P = 0
    · exact ⟨1,one_ne_zero,by simp [np]⟩
    obtain ⟨inQ,nq,mini⟩ := hQ
    have le := mini P hP np
    let z := C P.leadingCoeff * X^(P.natDegree-Q.natDegree)
    let r := C Q.leadingCoeff * P - z * Q
    have lcq := leadingCoeff_ne_zero.mpr nq
    have lcp := leadingCoeff_ne_zero.mpr np
    have nz : z ≠ 0 := mul_ne_zero (C_ne_zero.mpr lcp) (pow_ne_zero _ X_ne_zero)
    have left : C Q.leadingCoeff * P ≠ 0 := mul_ne_zero (C_ne_zero.mpr lcq) np
    have deg : (C Q.leadingCoeff * P).degree = (z * Q).degree := by
      rw [degree_eq_natDegree left,degree_eq_natDegree (mul_ne_zero nz nq),
        natDegree_C_mul lcq,natDegree_mul nz nq]
      unfold z
      rw [natDegree_C_mul lcp,natDegree_X_pow,Nat.sub_add_cancel le]
    have top : (C Q.leadingCoeff * P).leadingCoeff = (z*Q).leadingCoeff := by
      simp only [z,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
      exact mul_comm _ _
    have left_r : r ∈ I :=
      I.sub_mem (I.mul_mem_left _ hP) (I.mul_mem_left _ inQ)
    have dr : ∃ b : S, b ≠ 0 ∧ Q ∣ C b * r := by
      by_cases nr : r = 0
      · exact ⟨1,one_ne_zero,by simp [nr]⟩
      have lt : r.natDegree < (C Q.leadingCoeff * P).natDegree :=
        natDegree_lt_natDegree nr (degree_sub_lt_left deg left top)
      rw [natDegree_C_mul lcq] at lt
      exact ih r lt left_r
    obtain ⟨b,nb,hb⟩ := dr
    refine ⟨b*Q.leadingCoeff,mul_ne_zero nb lcq,?_⟩
    rw [map_mul,mul_assoc,show C Q.leadingCoeff * P = r + z * Q from (sub_add_cancel _ _).symm,
      mul_add]
    exact dvd_add hb (dvd_mul_of_dvd_right (dvd_mul_left Q z) _)

section
variable {L : Type} [Field L] (u : Polynomial S →+* L)

/-- Multiplying by a coefficient does not change vanishing at the
generic point. An auxiliary polynomial nonzero there separates all
fibres away from finitely many parameter values. -/
lemma exclude {P : Polynomial S} (hP : Least (RingHom.ker u) P)
    (base : ∀ a : S, a ≠ 0 → u (C a) ≠ 0)
    (B : Polynomial S) (hb : u B ≠ 0) :
    ∃ c : S, c ≠ 0 ∧ C c ∈ Ideal.span ({P,B} : Set (Polynomial S)) := by
  let I := Ideal.span ({P,B} : Set (Polynomial S))
  have ip : P ∈ I := Ideal.subset_span (by simp)
  have ib : B ∈ I := Ideal.subset_span (by simp)
  obtain ⟨Q,hQ⟩ := choose_least I ⟨P,ip,hP.2.1⟩
  obtain ⟨a,na,hb'⟩ := clear_divides Q hQ B ib
  have nq : u Q ≠ 0 := by
    intro bad
    obtain ⟨w,hw⟩ := hb'
    have h := congrArg u hw
    rw [map_mul,map_mul,bad,zero_mul] at h
    exact mul_ne_zero (base _ na) hb h
  obtain ⟨b,nb,w,eq⟩ := clear_divides Q hQ P ip
  have nw : w ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at eq
    exact mul_ne_zero (C_ne_zero.mpr nb) hP.2.1 eq
  have uw : u w = 0 := by
    have e := congrArg u eq
    rw [map_mul,map_mul,show u P = 0 from hP.1,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left nq
  have low := hP.2.2 w uw nw
  have hd := congrArg Polynomial.natDegree eq
  rw [natDegree_C_mul nb,natDegree_mul hQ.2.1 nw] at hd
  have zero : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0,?_,?_⟩
  · intro h
    exact hQ.2.1 (by rw [eq_C_of_natDegree_eq_zero zero,h,map_zero])
  · rw [← eq_C_of_natDegree_eq_zero zero]
    exact hQ.1
end
end Division

abbrev Bi := Polynomial (Polynomial ℝ)

def atPair (s y : ℝ) : Bi →+* ℝ := Polynomial.eval₂RingHom (Polynomial.evalRingHom s) y

lemma away_zero {q : Polynomial ℝ} (nq : q ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), q.eval s ≠ 0 := by
  have le : 𝓝[>] (0:ℝ) ≤ Filter.cofinite :=
    (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => (ne_of_gt h))).trans
      (nhdsNE_le_cofinite _)
  exact (Polynomial.eventually_cofinite_not_isRoot nq).filter_mono le

lemma away {L : Type} [Field L] (u : Bi →+* L) {P : Bi} (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0) (B : Bi) (hb : u B ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, atPair s y P = 0 → atPair s y B ≠ 0 := by
  obtain ⟨c,nc,hc⟩ := exclude u hP base B hb
  filter_upwards [away_zero nc] with s hs
  intro y hp hy
  have sub : Ideal.span ({P,B} : Set Bi) ≤ RingHom.ker (atPair s y) := by
    apply Ideal.span_le.mpr
    rintro q (rfl | h)
    · exact hp
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ hy
  apply hs
  have h : atPair s y (C c) = 0 := sub hc
  simpa [atPair] using h

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

abbrev Plane := ℝ × ℝ

def dParam (P : Bi) : Bi :=
  Bivariate.swap (derivative (Bivariate.swap P))

def D (P : Bi) : Bi := -(C X * dParam P)

def excess (P : Bi) (k : ℝ) : Bi :=
  (C (C k) * D P - derivative P) * derivative P

def value (P : Bi) (p : Plane) := atPair p.1 p.2 P

@[simp] lemma atPair_C (x y : ℝ) (a : Polynomial ℝ) : atPair x y (C a) = a.eval x := by
  simp [atPair]

@[simp] lemma atPair_X (x y : ℝ) : atPair x y X = y := by simp [atPair]

lemma atPair_swap (x y : ℝ) (P : Bi) :
    atPair x y (Bivariate.swap P) = atPair y x P := by
  change eval₂ (evalRingHom x) y _ = eval₂ (evalRingHom y) x _
  rw [eval₂_evalRingHom,eval₂_evalRingHom,← coe_aevalAeval_eq_evalEval,
    ← coe_aevalAeval_eq_evalEval,Bivariate.aevalAeval_swap]

lemma dParam_C (a : Polynomial ℝ) : dParam (C a) = C (derivative a) := by
  simp only [dParam,Bivariate.swap_C,derivative_map,Bivariate.swap_map_C]

lemma dParam_add (P Q : Bi) : dParam (P+Q) = dParam P + dParam Q := by
  simp only [dParam,map_add]

lemma dParam_mul_X (P : Bi) : dParam (P*X) = dParam P * X := by
  simp only [dParam,map_mul,derivative_mul,Bivariate.swap_Y,derivative_C,mul_zero,
    add_zero,Bivariate.swap_X]

lemma smooth_value (P : Bi) : ContDiff ℝ 1 (value P) := by
  unfold value
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [atPair_C]
    exact (a.contDiff_aeval (𝕜 := ℝ) 1).comp contDiff_fst
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [map_mul,atPair_X]
    simpa only [map_mul] using ih.mul (contDiff_snd (𝕜 := ℝ) (n := 1) (E := ℝ) (F := ℝ))

lemma deriv_y (P : Bi) (s y : ℝ) :
    HasDerivAt (fun r => atPair s r P) (atPair s y (derivative P)) y := by
  have h := (P.map (evalRingHom s)).hasDerivAt y
  simpa only [atPair,coe_eval₂RingHom,eval₂_eq_eval_map,derivative_map] using h

lemma deriv_x (P : Bi) (s y : ℝ) :
    HasDerivAt (fun r => atPair r y P) (atPair s y (dParam P)) s := by
  simpa only [dParam,atPair_swap] using deriv_y (Bivariate.swap P) y s

lemma partial_x {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) (a : ℝ)
    (h : HasDerivAt (fun s => f (s,p.2)) a p.1) : fderiv ℝ f p (1,0) = a := by
  have path : HasDerivAt (fun s : ℝ => (s,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have df := (hf.differentiable one_ne_zero p).hasFDerivAt
  exact (df.comp_hasDerivAt p.1 path).unique h

lemma partial_y {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) (a : ℝ)
    (h : HasDerivAt (fun y => f (p.1,y)) a p.2) : fderiv ℝ f p (0,1) = a := by
  have path : HasDerivAt (fun y : ℝ => (p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have df := (hf.differentiable one_ne_zero p).hasFDerivAt
  exact (df.comp_hasDerivAt p.2 path).unique h

lemma stationary {f g : Plane → ℝ} {p : Plane} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (maximum : IsLocalMaxOn g {x | f x = f p} p) (E : fderiv ℝ f p (0,1) ≠ 0) :
    fderiv ℝ f p (0,1) * fderiv ℝ g p (1,0) =
    fderiv ℝ f p (1,0) * fderiv ℝ g p (0,1) := by
  have ext : IsLocalExtrOn g {x | f x = f p} p := .inr maximum
  obtain ⟨a,b,ne,h⟩ := ext.exists_multipliers_of_hasStrictFDerivAt_1d
    (hf.hasStrictFDerivAt one_ne_zero) (hg.hasStrictFDerivAt one_ne_zero)
  have ev (v : Plane) : a * fderiv ℝ f p v + b * fderiv ℝ g p v = 0 := by
    exact DFunLike.congr_fun h v
  have bn : b ≠ 0 := by
    intro z
    have e := ev (0,1)
    rw [z,zero_mul,add_zero] at e
    exact ne (Prod.ext ((mul_eq_zero.mp e).resolve_right E) z)
  apply mul_left_cancel₀ bn
  linear_combination fderiv ℝ f p (0,1) * ev (1,0) - fderiv ℝ f p (1,0) * ev (0,1)

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

def peak (b k : ℝ) (p : Plane) := p.1 * (b - p.1) * Real.exp (-k * p.2)

lemma smooth_peak (b k : ℝ) : ContDiff ℝ 1 (peak b k) := by
  unfold peak
  fun_prop

lemma peak_x (b k : ℝ) (p : Plane) :
    fderiv ℝ (peak b k) p (1,0) = (b-2*p.1) * Real.exp (-k*p.2) := by
  apply partial_x (smooth_peak _ _)
  unfold peak
  have hx := hasDerivAt_id' p.1
  rw [show b - 2*p.1 = 1*(b-p.1) + p.1*(0-1) by ring]
  exact (hx.mul ((hasDerivAt_const p.1 b).sub hx)).mul_const (Real.exp (-k*p.2))

lemma peak_y (b k : ℝ) (p : Plane) :
    fderiv ℝ (peak b k) p (0,1) = p.1 * (b-p.1) * (Real.exp (-k*p.2) * -k) := by
  apply partial_y (smooth_peak _ _)
  unfold peak
  simpa only [mul_one] using
    (((hasDerivAt_id' p.2).const_mul (-k)).exp).const_mul (p.1 * (b - p.1))

/-- The barrier vanishes at both ends. A positive local maximum along
a regular branch forces the signed logarithmic slope to be below one. -/
lemma peak_test {P : Bi} {b k : ℝ} {p : Plane} (pos : 0 < p.1) (lt : p.1 < b)
    (ne : value (derivative P) p ≠ 0)
    (maximum : IsLocalMaxOn (peak b k) {u | value P u = value P p} p) :
    value (excess P k) p < 0 := by
  have ex : fderiv ℝ (value P) p (1,0) = value (dParam P) p :=
    partial_x (smooth_value P) p _ (deriv_x P _ _)
  have ey : fderiv ℝ (value P) p (0,1) = value (derivative P) p :=
    partial_y (smooth_value P) p _ (deriv_y P _ _)
  have eq := stationary (smooth_value P) (smooth_peak b k) maximum (by rw [ey]; exact ne)
  rw [ex,ey,peak_x,peak_y] at eq
  have stat : value (derivative P) p * (b - 2*p.1) =
      value (dParam P) p * (p.1 * (b-p.1) * -k) := by
    apply mul_right_cancel₀ (Real.exp_pos (-k*p.2)).ne'
    linear_combination eq
  have E : value (excess P k) p =
      (k * (-(p.1 * value (dParam P) p)) - value (derivative P) p) * value (derivative P) p := by
    simp [excess,D,value]
  have id : (b-p.1) * value (excess P k) p = -(p.1 * (value (derivative P) p)^2) := by
    rw [E]
    linear_combination -(value (derivative P) p) * stat
  apply neg_of_mul_neg_right _ (sub_nonneg.mpr lt.le)
  rw [id]
  exact neg_neg_of_pos (mul_pos pos (sq_pos_of_ne_zero ne))

/-- A regular algebraic curve inside a bounded strip cannot have a
logarithmic velocity bounded away from zero on a whole branch ending
at the zero parameter. No global parametrisation is chosen. -/
lemma strip {P : Bi} {b k M : ℝ}
    (exclude : ∀ s ∈ Ioc 0 b, ∀ y : ℝ, atPair s y P = 0 →
      atPair s y (derivative P) ≠ 0 ∧ atPair s y (excess P k) ≠ 0 ∧ y ≠ M ∧ y ≠ -M)
    {s y : ℝ} (hs : 0 < s) (lt : s < b) (hy : |y| ≤ M)
    (zero : atPair s y P = 0) : atPair s y (excess P k) < 0 := by
  by_contra! bad
  let A := (Icc 0 b ×ˢ Icc (-M) M) ∩
    ({p | value P p = 0} ∩ {p | 0 ≤ value (excess P k) p})
  have compact : IsCompact A := by
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_eq (smooth_value _).continuous continuous_const).inter
        (isClosed_le continuous_const (smooth_value _).continuous))
  have init : (s,y) ∈ A := ⟨⟨⟨hs.le,lt.le⟩,abs_le.mp hy⟩,zero,bad⟩
  obtain ⟨p,hp,best⟩ := compact.exists_isMaxOn ⟨_,init⟩ (smooth_peak b k).continuous.continuousOn
  have pos : 0 < peak b k p :=
    (mul_pos (mul_pos hs (sub_pos.mpr lt)) (Real.exp_pos (-k*y))).trans_le (best init)
  obtain ⟨⟨⟨a0,a1⟩,⟨lo,hi⟩⟩,hP,he⟩ := hp
  have ps : 0 < p.1 := a0.lt_of_ne fun e => by
    simp [peak,← e] at pos
  have pb : p.1 < b := a1.lt_of_ne fun e => by
    simp [peak,e] at pos
  obtain ⟨nz,nx,nu,nl⟩ := exclude p.1 ⟨ps,pb.le⟩ p.2 hP
  have m : IsLocalMaxOn (peak b k) {u | value P u = value P p} p := by
    have around : Ioo 0 b ×ˢ Ioo (-M) M ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨ps,pb⟩,lo.lt_of_ne nl.symm,hi.lt_of_ne nu⟩
    have npos : 0 < value (excess P k) p := lt_of_le_of_ne he (Ne.symm nx)
    have nearby := ((smooth_value (excess P k)).continuous.continuousAt).eventually
      (lt_mem_nhds npos)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds around, mem_nhdsWithin_of_mem_nhds nearby] with q hq hbox g
    apply best
    exact ⟨⟨Ioo_subset_Icc_self hbox.1,Ioo_subset_Icc_self hbox.2⟩,
      (show value P q = value P p from hq).trans hP, le_of_lt g⟩
  exact (not_lt_of_ge he) (peak_test ps pb nz m)

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

variable {L : Type} [Field L] (u : Bi →+* L) {P : Bi}

lemma regular (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0) :
    u (derivative P) ≠ 0 := by
  have pos : P.natDegree ≠ 0 := by
    intro h
    have h0 := eq_C_of_natDegree_eq_zero h
    have nz : P.coeff 0 ≠ 0 := by
      intro z
      rw [z,map_zero] at h0
      exact hP.2.1 h0
    apply base _ nz
    rw [← h0]
    exact hP.1
  intro h
  exact (natDegree_derivative_lt pos).not_ge
    (hP.2.2 _ h (derivative_ne_zero.mpr pos))

lemma slope (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0)
    {k M : ℝ} (nz : u (excess P k) ≠ 0)
    (na : u (X - C (C M)) ≠ 0) (nb : u (X - C (C (-M))) ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, |y| ≤ M → atPair s y P = 0 →
      atPair s y (excess P k) < 0 := by
  have all : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, atPair s y P = 0 →
      atPair s y (derivative P) ≠ 0 ∧ atPair s y (excess P k) ≠ 0 ∧ y ≠ M ∧ y ≠ -M := by
    filter_upwards [away u hP base _ (regular u hP base), away u hP base _ nz,
      away u hP base _ na, away u hP base _ nb] with s hq hk ha hb
    intro y h
    exact ⟨hq _ h,hk _ h,by simpa only [map_sub,atPair_X,atPair_C,eval_C,Ne,sub_eq_zero] using ha _ h,
      by simpa only [map_sub,atPair_X,atPair_C,eval_C,Ne,sub_eq_zero] using hb _ h⟩
  obtain ⟨b,hb,avoid⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp all
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  intro y hy h
  exact strip (fun _ hh => avoid hh) hs.1 hs.2 hy h

end
end TameCurve

/-! A univariate real version of the lift in the proof of
wp-hodge-conjecture.R2.H3.R1.H1.R1.H2 by @William7743. -/
namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

open Algebra

lemma smooth_fields (F K : Type) [Field F] [Field K] [Algebra F K] [CharZero F] :
    FormallySmooth F K := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis F K
  let : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range ((↑) : s → K))) K :=
    h.isAlgebraic_field
  exact FormallySmooth.of_algebraicIndependent_of_isSeparable h.1

lemma smooth_domain (R K : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Field K] [Algebra R K] [FaithfulSMul R K] :
    FormallySmooth R K := by
  let : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  let : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  let : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  let : FormallySmooth R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  let : FormallySmooth (FractionRing R) K := smooth_fields _ _
  exact FormallySmooth.comp R (FractionRing R) K

open TrivSqZeroExt

lemma square_zero (K : Type) [Field K] (a b : TrivSqZeroExt K K)
    (ha : a.fst = 0) (hb : b.fst = 0) : a * b = 0 := by
  apply TrivSqZeroExt.ext
  · simp [ha]
  · simp [ha,hb]

theorem lift_log {K : Type} [Field K] [Algebra ℝ K] (x : K)
    (hx : Function.Injective (Polynomial.aeval x : Polynomial ℝ →ₐ[ℝ] K)) :
    ∃ d : K →ₐ[ℝ] TrivSqZeroExt K K, (∀ u, (d u).fst = u) ∧ (d x).snd = x := by
  let f : (Polynomial ℝ) →ₐ[ℝ] K := Polynomial.aeval x
  let t : TrivSqZeroExt K K := (x,x)
  let g : Polynomial ℝ →ₐ[ℝ] TrivSqZeroExt K K := Polynomial.aeval t
  let p : (TrivSqZeroExt K K) →ₐ[ℝ] K := TrivSqZeroExt.fstHom ℝ K K
  have gx : g Polynomial.X = t := Polynomial.aeval_X (R := ℝ) t
  have fx : f Polynomial.X = x := Polynomial.aeval_X (R := ℝ) x
  have h : p.comp g = f := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply]
    rw [gx,fx]
    rfl
  let : Algebra (Polynomial ℝ) K := f.toAlgebra
  let : Algebra (Polynomial ℝ) (TrivSqZeroExt K K) := g.toAlgebra
  let : FaithfulSMul (Polynomial ℝ) K := (faithfulSMul_iff_algebraMap_injective (Polynomial ℝ) K).2 hx
  let : Algebra.FormallySmooth (Polynomial ℝ) K := smooth_domain (Polynomial ℝ) K
  let q : (TrivSqZeroExt K K) →ₐ[(Polynomial ℝ)] K :=
    { p.toRingHom with
      commutes' := fun r => DFunLike.congr_fun h r }
  have sur : Function.Surjective q := fun y => ⟨TrivSqZeroExt.inl y,rfl⟩
  have nil : IsNilpotent (RingHom.ker q.toRingHom) := by
    refine ⟨2, ?_⟩
    refine (_root_.pow_two (RingHom.ker q.toRingHom)).trans ?_
    change _ = (⊥ : Ideal (TrivSqZeroExt K K))
    apply le_bot_iff.mp
    apply Ideal.mul_le.mpr
    intro a ha b' hb
    exact (Ideal.mem_bot).mpr (square_zero K a b' ha hb)
  let e := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (Polynomial ℝ) K) q sur nil
  have he (r : (Polynomial ℝ)) : e (f r) = g r := e.commutes r
  let D : K →ₐ[ℝ] (TrivSqZeroExt K K) :=
    { e.toRingHom with
      commutes' := fun c => by
        have eq := he (algebraMap ℝ (Polynomial ℝ) c)
        rw [f.commutes, g.commutes] at eq
        exact eq }
  refine ⟨D,?_,?_⟩
  · exact fun u => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (Polynomial ℝ) K) q sur nil u
  · have v := he Polynomial.X
    rw [fx, gx] at v
    exact congrArg TrivSqZeroExt.snd v

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

structure Arc {ι : Type} (l : Filter ι) (t : ι → ℝ)
    (K : Type) [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K] where
  g : (ι → ℝ) →ₐ[ℝ] K
  onto : Function.Surjective g
  ker : ∀ f h, g f = g h ↔ f =ᶠ[l] h
  small : Tendsto t l (𝓝[>] 0)
  base : ∀ p : Polynomial ℝ, algebraMap (Polynomial ℝ) K p = aeval (g t) p
  d : K →ₐ[ℝ] TrivSqZeroExt K K
  fst : ∀ x, (d x).fst = x
  log : (d (g t)).snd = g t

lemma const_alg {ι : Type} (u : Ultrafilter ι) :
    ∃ F : Algebra ℝ (Germ (u : Filter ι) ℝ),
      ∀ z : ℝ, @algebraMap ℝ _ _ _ F z = Germ.const z := by
  let f : ℝ →+* Germ (u : Filter ι) ℝ :=
    { toFun := fun z => Germ.const z
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨f.toAlgebra,fun _ => rfl⟩

lemma g_eval {ι K : Type} [Field K] [Algebra ℝ K]
    (g : (ι → ℝ) →ₐ[ℝ] K) (t : ι → ℝ) (p : Polynomial ℝ) :
    g (fun i => p.eval (t i)) = (aeval (g t) p : K) := by
  have m_add (f h : ι → ℝ) : g (fun i => f i + h i) = g f + g h := map_add g f h
  have m_mul (f h : ι → ℝ) : g (fun i => f i * h i) = g f * g h := map_mul g f h
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [eval_C,aeval_C]
    exact g.commutes a
  | add p q hp hq => simp only [eval_add,map_add,m_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [eval_mul,eval_X,map_mul,aeval_X,m_mul] at ih ⊢
    rw [ih]

lemma makeArc {ι : Type} (u : Ultrafilter ι) {t : ι → ℝ}
    (ht : Tendsto t (u : Filter ι) (𝓝[>] 0)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (_ : Algebra (Polynomial ℝ) K)
      (_ : FaithfulSMul (Polynomial ℝ) K), Nonempty (Arc (u : Filter ι) t K) := by
  obtain ⟨alg,hc⟩ := const_alg u
  let G := Germ (u : Filter ι) ℝ
  let g : (ι → ℝ) →ₐ[ℝ] G :=
    { toFun := fun f => Germ.ofFun f
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun z => (hc z).symm }
  have onto : Function.Surjective g := fun y =>
    Germ.inductionOn y (fun f => ⟨f,rfl⟩)
  have ker (f h) : g f = g h ↔ f =ᶠ[(u : Filter ι)] h := Germ.coe_eq
  have inj : Function.Injective (aeval (g t) : Polynomial ℝ →ₐ[ℝ] G) := by
    intro p q e
    by_contra hn
    have he : g (fun i => (p-q).eval (t i)) = g 0 := by
      rw [g_eval,map_sub,e,sub_self,map_zero]
    obtain ⟨i,eq,nz⟩ := (((ker _ _).mp he).and
      (ht.eventually (away_zero (sub_ne_zero.mpr hn)))).exists
    exact nz eq
  obtain ⟨d,fst,log⟩ := lift_log _ inj
  let : Algebra (Polynomial ℝ) G := (aeval (g t) : Polynomial ℝ →ₐ[ℝ] G).toAlgebra
  let : FaithfulSMul (Polynomial ℝ) G :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial ℝ) G).2 inj
  exact ⟨G,inferInstance,alg,inferInstance,inferInstance,⟨⟨g,onto,ker,ht,fun _ => rfl,d,fst,log⟩⟩⟩

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

lemma strip_powers {R : Type} [CommRing R] {p : Polynomial R} (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ q : Polynomial R, p = X^n * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q,e,h⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero,sub_zero] at e h
  exact ⟨_,q,e,mt X_dvd_iff.mpr h⟩

lemma power_gap {ι : Type} {l : Filter ι} {t w : ι → ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 0)) {P : Bi} (np : P ≠ 0)
    (rel : ∀ᶠ i in l, atPair (t i) (w i) P = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i := by
  have ns : Bivariate.swap P ≠ 0 := by
    intro h
    apply np
    rw [← Bivariate.swap_swap_apply P,h,map_zero]
  obtain ⟨m,Q,eq,nq⟩ := strip_powers ns
  obtain ⟨a,r,er,nr⟩ := strip_powers nq
  have rp : 0 < |r.eval 0| := abs_pos.mpr (by rwa [← coeff_zero_eq_eval_zero])
  let R := Q.divX
  have lim := (((smooth_value R).continuous.tendsto (0,0)).comp
    (hw.prodMk_nhds (ht.mono_right nhdsWithin_le_nhds)))
  have small : ∀ᶠ i in l, |w i * atPair (w i) (t i) R| < |r.eval (w i)| := by
    exact (hw.mul lim).abs.eventually_lt ((r.continuous.tendsto _).comp hw).abs (by simpa using rp)
  refine ⟨a+1,Nat.succ_pos _,?_⟩
  filter_upwards [small,ht.eventually self_mem_nhdsWithin,rel] with i h pos hz
  change 0 < t i at pos
  rw [← atPair_swap,eq,map_mul,map_pow,atPair_X] at hz
  have hq := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ pos.ne')
  have he : t i * atPair (w i) (t i) R + (w i)^a * r.eval (w i) = 0 := by
    have e : atPair (w i) (t i) (X * R + C (Q.coeff 0)) = 0 := by
      rw [show X * R + C (Q.coeff 0) = Q from X_mul_divX_add Q,hq]
    rwa [map_add,map_mul,atPair_X,atPair_C,er,eval_mul,eval_pow,eval_X] at e
  have ha : (w i)^(a+1) * r.eval (w i) = -(t i * (w i * atPair (w i) (t i) R)) := by
    rw [pow_succ]
    linear_combination w i * he
  apply le_of_mul_le_mul_right _ ((abs_nonneg _).trans_lt h)
  rw [← abs_pow,← abs_mul,ha,abs_neg,abs_mul,abs_of_pos pos]
  exact mul_le_mul_of_nonneg_left h.le pos.le

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

def vel (x : K) : K := (A.d x).snd

lemma vel_add (x y : K) : A.vel (x+y) = A.vel x + A.vel y := by
  rw [vel,map_add]
  rfl

lemma vel_mul (x y : K) : A.vel (x*y) = x * A.vel y + A.vel x * y := by
  have h (a b : TrivSqZeroExt K K) : (a*b).snd = a.fst*b.snd + a.snd*b.fst := rfl
  rw [vel,map_mul,h,A.fst,A.fst]
  rfl

lemma vel_zero : A.vel 0 = 0 := by rw [vel,map_zero]; rfl

lemma vel_const (c : ℝ) : A.vel (algebraMap ℝ K c) = 0 := by
  rw [vel,A.d.commutes]
  rfl

lemma vel_t : A.vel (A.g t) = A.g t := A.log

lemma vel_param (p : Polynomial ℝ) :
    A.vel (aeval (A.g t) p) = A.g t * aeval (A.g t) (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C,vel_const,derivative_C,map_zero,mul_zero]
  | add p q hp hq => rw [map_add,vel_add,hp,hq,map_add,map_add,mul_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,vel_mul,ih,derivative_mul (g := X),derivative_X]
    simp only [map_add,map_mul,map_one,aeval_X,vel_t]
    ring

def pair (a : ι → ℝ) : Bi →+* K := (aeval (A.g a) : Bi →ₐ[Polynomial ℝ] K).toRingHom

lemma pair_C (a : ι → ℝ) (p : Polynomial ℝ) :
    A.pair a (C p) = aeval (A.g t) p :=
  (aeval_C _ _).trans (A.base _)

lemma pair_X (a : ι → ℝ) : A.pair a X = A.g a := aeval_X _

lemma pair_eval (a : ι → ℝ) (P : Bi) :
    A.g (fun i => atPair (t i) (a i) P) = A.pair a P := by
  have m_add (f h : ι → ℝ) : A.g (fun i => f i + h i) = A.g f + A.g h := map_add A.g f h
  have m_mul (f h : ι → ℝ) : A.g (fun i => f i * h i) = A.g f * A.g h := map_mul A.g f h
  induction P using Polynomial.induction_on with
  | C p =>
    simp only [atPair_C,pair_C,g_eval]
  | add p q hp hq => simp only [map_add,m_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [map_mul,atPair_X,m_mul,pair_X] at ih ⊢
    rw [ih]

lemma vel_pair (a : ι → ℝ) (P : Bi) :
    A.vel (A.pair a P) = A.g t * A.pair a (dParam P) +
        A.vel (A.g a) * A.pair a (derivative P) := by
  induction P using Polynomial.induction_on with
  | C p => rw [pair_C,vel_param,dParam_C,pair_C,derivative_C,map_zero,mul_zero,add_zero]
  | add p q hp hq =>
    rw [map_add,vel_add,hp,hq,dParam_add,map_add,map_add,map_add]
    ring
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,vel_mul,ih,dParam_mul_X,derivative_mul (g := X),derivative_X]
    simp only [map_mul,map_add,map_one,pair_X]
    ring

lemma implicit (a : ι → ℝ) {P : Bi} (eq : A.pair a P = 0) :
    A.vel (A.g a) * A.pair a (derivative P) = A.pair a (D P) := by
  have h := A.vel_pair a P
  rw [eq,vel_zero] at h
  rw [D,map_neg,map_mul,pair_C,aeval_X]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)


end Arc

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

lemma pair_zero {a : ι → ℝ} {P : Bi} (h : A.pair a P = 0) :
    ∀ᶠ i in l, atPair (t i) (a i) P = 0 := by
  exact (A.ker _ 0).mp ((A.pair_eval a P).trans (h.trans (map_zero A.g).symm))

lemma pair_alg {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (P : Bi) :
    IsAlgebraic (Polynomial ℝ) (A.pair a P) := by
  induction P using Polynomial.induction_on with
  | C p =>
    rw [pair_C,← A.base]
    exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,pair_X]
    exact ih.mul ha

lemma get_least {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) :
    ∃ P, Least (RingHom.ker (A.pair a)) P := by
  obtain ⟨P,np,hp⟩ := ha
  exact choose_least _ ⟨P,hp,np⟩

variable [FaithfulSMul (Polynomial ℝ) K]

lemma on_param (a : ι → ℝ) (p : Polynomial ℝ) (np : p ≠ 0) :
    A.pair a (C p) ≠ 0 := by
  rw [pair_C,← A.base]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ..)).2 np

lemma vel_alg {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) :
    IsAlgebraic (Polynomial ℝ) (A.vel (A.g a)) := by
  obtain ⟨P,hP⟩ := A.get_least ha
  have reg := regular _ hP (A.on_param a)
  rw [(eq_div_iff reg).mpr (A.implicit a (show A.pair a P = 0 from hP.1))]
  rw [div_eq_mul_inv]
  exact (A.pair_alg ha _).mul (A.pair_alg ha _).inv

variable [l.NeBot]

omit [FaithfulSMul (Polynomial ℝ) K] in
lemma avoid_constant {a : ι → ℝ} {c : ℝ} (avoid : ∀ᶠ i in l, a i ≠ c) :
    A.pair a (X - C (C c)) ≠ 0 := by
  intro h
  obtain ⟨i,bad,ne⟩ := ((A.pair_zero h).and avoid).exists
  exact ne (by simpa only [map_sub,atPair_X,atPair_C,eval_C,sub_eq_zero] using bad)

lemma scale_vel {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) (k : ℝ) :
    ∀ᶠ i in l, k * w i ≤ 1 := by
  obtain ⟨P,hP⟩ := A.get_least ha
  have hz : A.pair a P = 0 := hP.1
  have ha' := A.pair_zero hz
  have reg := regular _ hP (A.on_param a)
  have ne := A.small.eventually (away _ hP (A.on_param a) _ reg)
  have bad : ∀ᶠ i in l, atPair (t i) (a i) (excess P k) ≤ 0 := by
    by_cases e : A.pair a (excess P k) = 0
    · exact (A.pair_zero e).mono fun _ h => h.le
    have avoid₁ : ∀ᶠ i in l, a i ≠ M := bound.mono fun _ h => (abs_lt.mp h).2.ne
    have avoid₂ : ∀ᶠ i in l, a i ≠ -M := bound.mono fun _ h => (abs_lt.mp h).1.ne'
    have sl := A.small.eventually (slope _ hP (A.on_param a) e
      (A.avoid_constant avoid₁) (A.avoid_constant avoid₂))
    filter_upwards [sl,ha',bound] with i hs hi hb using (hs _ hb.le hi).le
  have v : ∀ᶠ i in l, w i * atPair (t i) (a i) (derivative P) = atPair (t i) (a i) (D P) := by
    let f := fun i => atPair (t i) (a i) (derivative P)
    let h := fun i => atPair (t i) (a i) (D P)
    apply (A.ker (w*f) h).mp
    unfold h f
    rw [map_mul,hw,A.pair_eval,A.pair_eval,A.implicit a hz]
  filter_upwards [bad,ne,v,ha'] with i hb hn hv hi
  have nz := sq_pos_of_ne_zero (hn _ hi)
  rw [excess,map_mul,map_sub,map_mul,atPair_C,eval_C,← hv] at hb
  apply le_of_mul_le_mul_right _ nz
  linear_combination hb

end Arc

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)


variable [FaithfulSMul (Polynomial ℝ) K] [l.NeBot]

lemma vel_small {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) :
    Tendsto w l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [A.scale_vel bound ha hw (2/ε), A.scale_vel bound ha hw (-2/ε)]
    with i pos neg
  rw [div_mul_eq_mul_div,div_le_iff₀ hε] at pos neg
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

/-- Every bounded real algebraic coordinate gains a positive power of t
under a logarithmic derivation. The coordinate may select different
real roots at different points of the index set. -/
lemma gain {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i := by
  have alg : IsAlgebraic (Polynomial ℝ) (A.g w) := hw.symm ▸ A.vel_alg ha
  obtain ⟨P,hP⟩ := A.get_least alg
  exact power_gap A.small (A.vel_small bound ha hw) hP.2.1 (A.pair_zero hP.1)

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- One more polynomial than variables forces a relation. -/
lemma dependent (x : Option σ → MvPolynomial σ ℝ) :
    ∃ p : MvPolynomial (Option σ) ℝ, p ≠ 0 ∧ aeval x p = 0 := by
  by_contra! bad
  have h : AlgebraicIndependent ℝ x :=
    algebraicIndependent_iff.mpr fun p e => Classical.byContradiction fun np => bad p np e
  have c := h.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fintype,
    Cardinal.mk_fintype,Fintype.card_option] at c
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp c)

lemma common_point (P : σ → MvPolynomial (Option (Option σ)) ℝ) (nz : ∀ i, P i ≠ 0) :
    ∃ w : Option (Option σ) → ℝ, w (some none) ≠ 0 ∧ ∀ i, eval w (P i) ≠ 0 := by
  let Q := X (some none) * ∏ i, P i
  have hQ : Q ≠ 0 := mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)
  by_contra no
  apply hQ
  apply MvPolynomial.funext
  intro w
  rw [map_zero]
  by_contra nw
  unfold Q at nw
  rw [map_mul,eval_X,map_prod] at nw
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp nw
  exact no ⟨w,h₁,fun i => Finset.prod_ne_zero_iff.mp h₂ i (Finset.mem_univ i)⟩

def append {R : Type} (t : R) (x : σ → R) : Option σ → R
  | none => t
  | some i => x i

def specialize (v : σ → ℝ) : Option (Option σ) → Bi :=
  append Polynomial.X (append (Polynomial.C Polynomial.X)
    (fun i => (Polynomial.C Polynomial.X)^8 * Polynomial.C (Polynomial.C (v i))))

def paired (s y : ℝ) : Bi →ₐ[ℝ] ℝ :=
  { atPair s y with
    commutes' := fun c => by
      change atPair s y (Polynomial.C (Polynomial.C c)) = c
      simp }

omit [Fintype σ] in
lemma specialized (v : σ → ℝ) (s y : ℝ) (P : MvPolynomial (Option (Option σ)) ℝ) :
    atPair s y (aeval (specialize v) P) = eval (append y (append s (fun i => s^8*v i))) P := by
  change paired s y (aeval (specialize v) P) = _
  rw [comp_aeval_apply,aeval_eq_eval]
  congr 2
  funext j
  change atPair s y (specialize v j) = _
  rcases j with _ | (_ | i) <;> simp [specialize,append]

/-- A single real coefficient vector works for every parameter.
No isolatedness or continuity of the chosen solutions is assumed. -/
lemma select_perturbation (U : σ → MvPolynomial (Option σ) ℝ) :
    ∃ v : σ → ℝ, ∀ j : σ, ∃ P : Bi, P ≠ 0 ∧
      ∀ (s : ℝ) (x : σ → ℝ), (∀ i, eval (append s x) (U i) = s^8*v i) →
        atPair s (x j) P = 0 := by
  classical
  choose R nr hr using fun j : σ => dependent (append (X (some j))
    (append (X none) U))
  obtain ⟨w,nt,nw⟩ := common_point R nr
  let v (i : σ) := w (some (some i)) / w (some none)^8
  have e : append (w none) (append (w (some none)) (fun i => w (some none)^8 * v i)) = w := by
    funext j
    rcases j with _ | (_ | i)
    · rfl
    · rfl
    · exact mul_div_cancel₀ _ (pow_ne_zero 8 nt)
  refine ⟨v,fun j => ⟨aeval (specialize v) (R j),?_,?_⟩⟩
  · intro z
    have h := specialized v (w (some none)) (w none) (R j)
    rw [z,map_zero,e] at h
    exact nw j h.symm
  · intro s x eq
    have h := congrArg (aeval (append s x) : MvPolynomial (Option σ) ℝ →ₐ[ℝ] ℝ) (hr j)
    rw [comp_aeval_apply,map_zero] at h
    rw [specialized]
    have a : (fun k => (aeval (append s x) : MvPolynomial (Option σ) ℝ →ₐ[ℝ] ℝ)
        (append (X (some j)) (append (X none) U) k)) =
        append (x j) (append s (fun i => s^8*v i)) := by
      funext k
      rcases k with _ | (_ | i)
      · exact aeval_X _ _
      · exact aeval_X _ _
      · exact eq i
    rw [a] at h
    exact h

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

abbrev Pol (σ : Type) := MvPolynomial σ ℝ

section Taylor
variable {K : Type} [Field K] [Algebra ℝ K] (x v : σ → K)

def tangent (f : Pol σ) : K := ∑ i, aeval x (pderiv i f) * v i

lemma tan_const (a : ℝ) : tangent x v (C a) = 0 := by simp [tangent]

lemma tan_add (f g : Pol σ) : tangent x v (f+g) = tangent x v f + tangent x v g := by
  simp only [tangent,map_add,add_mul,Finset.sum_add_distrib]

lemma tan_X (j : σ) : tangent x v (X j) = v j := by
  unfold tangent
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [pderiv_X_self,map_one,one_mul]
  · intro i _ ne
    rw [pderiv_X_of_ne ne.symm,map_zero,zero_mul]

lemma tan_mul (f g : Pol σ) :
    tangent x v (f*g) = tangent x v f * aeval x g + aeval x f * tangent x v g := by
  unfold tangent
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul,map_add,map_mul,map_mul]
  ring

end Taylor

lemma smooth_poly (f : Pol σ) : ContDiff ℝ 1 (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (contDiff_apply ℝ ℝ i)

lemma path_deriv (f : Pol σ) {p : ℝ → σ → ℝ} {s : ℝ} {v : σ → ℝ}
    (hp : ∀ i, HasDerivAt (fun t => p t i) (v i) s) :
    HasDerivAt (fun t => eval (p t) f) (tangent (p s) v f) s := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C,tan_const]
    exact hasDerivAt_const _ _
  | add f g hf hg => simp only [map_add,tan_add]; exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul,eval_X,tan_mul,tan_X,aeval_X]
    exact hf.mul (hp i)

lemma at_min (f : Pol σ) {x : σ → ℝ} (m : IsLocalMin (fun y => eval y f) x) (i : σ) :
    eval x (pderiv i f) = 0 := by
  classical
  let v : σ → ℝ := Pi.single i 1
  let p : ℝ → σ → ℝ := fun t => x + t • v
  have ep : p 0 = x := by simp [p]
  have dp (j) : HasDerivAt (fun t => p t j) (v j) 0 := by
    simp only [p,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (x j))
  have localmin : IsLocalMin (fun t => eval (p t) f) 0 := by
    have c : Continuous p := by unfold p; fun_prop
    have h := c.tendsto 0
    rw [ep] at h
    simpa only [IsLocalMin,IsMinFilter,ep] using (h.eventually m)
  have h := localmin.hasDerivAt_eq_zero (path_deriv f dp)
  rw [ep,tangent,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
  · simpa [v] using h
  · intro j _ ne
    simp [v,ne]

def energy (f : Pol σ) : Pol σ := ∑ i, (pderiv i f)^2

lemma energy_eval (f : Pol σ) (x : σ → ℝ) :
    eval x (energy f) = ∑ i, (eval x (pderiv i f))^2 := by
  rw [energy,map_sum]
  simp only [map_pow]

lemma energy_ge (f : Pol σ) (x : σ → ℝ) (i : σ) :
    (eval x (pderiv i f))^2 ≤ eval x (energy f) := by
  rw [energy_eval]
  exact Finset.single_le_sum (f := fun j => (eval x (pderiv j f))^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma energy_nonneg (f : Pol σ) (x : σ → ℝ) : 0 ≤ eval x (energy f) := by
  rw [energy_eval]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

lemma tendsto_zero_sq {ι : Type} {l : Filter ι} {x y : ι → ℝ}
    (hy : Tendsto y l (𝓝 0)) (bound : ∀ᶠ i in l, (x i)^2 ≤ y i) :
    Tendsto x l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hy.eventually (gt_mem_nhds (sq_pos_of_pos hε)),bound] with i hi hb
  rw [Real.dist_eq,sub_zero]
  by_contra! bad
  have h := pow_le_pow_left₀ hε.le bad 2
  rw [sq_abs] at h
  exact (lt_irrefl _) ((h.trans hb).trans_lt hi)

lemma scaled_sq {r n : ℕ} {p b w t : ℝ}
    (hn : 0 < n) (hr : n ≤ r) (ht : 0 < t) (ts : t ≤ 1)
    (hb : 0 ≤ b) (bad : b^r * t < 1)
    (lower : |w|^n ≤ t) (upper : p^2 ≤ (b+1)*t^2) :
    (p*w/t)^2 ≤ |w| + w^2 := by
  have le : b^n * t ≤ 1 := by
    by_cases big : 1 ≤ b
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big hr) ht.le).trans bad.le
    · exact mul_le_one₀ (pow_le_one₀ hb (le_of_not_ge big)) ht.le ts
  have key : b * |w| ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
    rw [one_pow,mul_pow]
    exact (mul_le_mul_of_nonneg_left lower (pow_nonneg hb _)).trans le
  have small := mul_le_mul_of_nonneg_right key (abs_nonneg w)
  rw [mul_assoc,← sq,sq_abs,one_mul] at small
  rw [div_pow,mul_pow,div_le_iff₀ (sq_pos_of_pos ht)]
  calc
    _ ≤ (b+1)*t^2*w^2 := mul_le_mul_of_nonneg_right upper (sq_nonneg _)
    _ = (b*w^2 + w^2)*t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_left small _) (sq_nonneg _)

lemma scaled_zero {ι : Type} {l : Filter ι} {t b w p : ι → ℝ} {r : ι → ℕ}
    (ht : Tendsto t l (𝓝[>] 0)) (hr : Tendsto r l atTop)
    (nonneg : ∀ᶠ i in l, 0 ≤ b i) (bad : ∀ᶠ i in l, b i ^ r i * t i < 1)
    (hw : Tendsto w l (𝓝 0)) (gain : ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i)
    (upper : ∀ᶠ i in l, (p i)^2 ≤ (b i + 1)*(t i)^2) :
    Tendsto (fun i => p i * w i / t i) l (𝓝 0) := by
  obtain ⟨n,hn,hg⟩ := gain
  have h : Tendsto (fun i => |w i| + (w i)^2) l (𝓝 0) := by
    simpa using hw.abs.add (hw.pow 2)
  apply tendsto_zero_sq h
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT zero_lt_one),
    hr.eventually (eventually_ge_atTop n),nonneg,bad,hg,upper] with i hi hi' hb hbad lo up
  exact scaled_sq hn hi' hi.1 hi.2.le hb hbad lo up

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

/-- Comparing a minimum with the original point controls both the
cost of the residual and the perturbed gradient. Here b = g(x)/t². -/
lemma comparison {r : ℕ} {t b u y g v w : ℝ}
    (hr : 1 ≤ r) (ht : 0 < t) (ht' : t ≤ 1) (_hb : 0 ≤ b)
    (bad : b^r*t < 1) (eq : b*t^2 = u) (ng : 0 ≤ g)
    (error : t^2 * (v-w) ≤ 1)
    (opt : (y-t)^2 + t^4*g + t^8*w ≤ t^4*u + t^8*v) :
    (y/t-1)^2 ≤ 2*t^2 ∧ g ≤ (b+1)*t^2 := by
  have e : (y-t)^2 + t^4*g ≤ t^4*((b+1)*t^2) := by
    rw [← eq] at opt
    linear_combination opt + t^6 * error
  have bnd : b*t ≤ 1 := by
    by_cases big : 1 ≤ b
    · exact (mul_le_mul_of_nonneg_right (le_self_pow₀ big (Nat.one_le_iff_ne_zero.mp hr)) ht.le).trans bad.le
    · exact mul_le_one₀ (le_of_not_ge big) ht.le ht'
  have ub : (b+1)*t^2 ≤ 2 := by
    have a := mul_le_mul_of_nonneg_right bnd ht.le
    have c := pow_le_one₀ (n := 2) ht.le ht'
    nlinarith
  constructor
  · rw [div_sub_one ht.ne',div_pow,div_le_iff₀ (sq_pos_of_pos ht)]
    have q := (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le 4) ng)).trans e
    apply (q.trans (mul_le_mul_of_nonneg_left ub (pow_nonneg ht.le 4))).trans
    exact le_of_eq (by ring)
  · apply le_of_mul_le_mul_left _ (pow_pos ht 4)
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans e

lemma small_penalty {E ι : Type} [TopologicalSpace E] {s : Set E} (hs : IsCompact s)
    {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l (𝓝 0)) (v : E → ℝ) (hv : Continuous v) :
    ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, (t i)^2 * (v x - v y) ≤ 1 := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hv.continuousOn
  have h : Tendsto (fun i => (t i)^2 * (M+M)) l (𝓝 0) := by
    simpa using (ht.pow 2).mul_const (M+M)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi
  intro x hx y hy
  have hx' := (abs_le.mp (show |v x| ≤ M from hM _ hx)).2
  have hy' := (abs_le.mp (show |v y| ≤ M from hM _ hy)).1
  exact (mul_le_mul_of_nonneg_left (by linarith : v x-v y ≤ M+M) (sq_nonneg _)).trans hi.le

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

def linear (v : σ → ℝ) : Pol σ := ∑ i, C (v i) * X i

lemma pderiv_linear (v : σ → ℝ) (i : σ) : pderiv i (linear v) = C (v i) := by
  unfold linear
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro j _ ne
    rw [pderiv_C_mul,pderiv_X_of_ne ne,mul_zero]

def objective (f : Pol σ) (v : σ → ℝ) (s : ℝ) : Pol σ :=
  (f - C s)^2 + C (s^4) * energy f + C (s^8) * linear v

lemma objective_eval (f : Pol σ) (v x : σ → ℝ) (s : ℝ) :
    eval x (objective f v s) =
      (eval x f-s)^2 + s^4 * eval x (energy f) + s^8 * eval x (linear v) := by
  simp only [objective,map_add,map_sub,map_mul,map_pow,eval_C]

def critical (f : Pol σ) (i : σ) : Pol (Option σ) :=
  -(2 * (rename some f - X none) * rename some (pderiv i f)) -
    X none^4 * rename some (pderiv i (energy f))

lemma critical_eq (f : Pol σ) (v x : σ → ℝ) (s : ℝ)
    (m : IsLocalMin (fun y => eval y (objective f v s)) x) (i : σ) :
    eval (append s x) (critical f i) = s^8*v i := by
  have h := at_min _ m i
  simp only [objective,map_add] at h
  rw [pderiv_C_mul,pderiv_C_mul,pderiv_linear] at h
  simp only [pderiv_pow,map_sub,pderiv_C,
    sub_zero,map_pow,map_mul,eval_C,map_natCast] at h
  simp only [critical,map_sub,map_neg,map_mul,map_pow,eval_X,eval_rename,
    show append s x ∘ some = x from rfl,show append s x none = s from rfl,map_ofNat]
  norm_num at h
  linear_combination -h

lemma force_relations (f : Pol σ) :
    ∃ v : σ → ℝ, ∀ i : σ, ∃ P : Bi, P ≠ 0 ∧
      ∀ (s : ℝ) (x : σ → ℝ), IsLocalMin (fun y => eval y (objective f v s)) x →
        atPair s (x i) P = 0 := by
  obtain ⟨v,hv⟩ := select_perturbation (critical f)
  refine ⟨v,fun i => ?_⟩
  obtain ⟨P,hP,sol⟩ := hv i
  exact ⟨P,hP,fun s x m => sol s x (critical_eq f v x s m)⟩

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

open scoped BigOperators

def coords (x : ι → σ → ℝ) : σ → K := fun j => A.g (fun i => x i j)

omit [Fintype σ] in
lemma evaluate (x : ι → σ → ℝ) (p : Pol σ) :
    A.g (fun i => eval (x i) p) = aeval (A.coords x) p := by
  have m_add (f h : ι → ℝ) : A.g (fun i => f i + h i) = A.g f + A.g h := map_add A.g f h
  have m_mul (f h : ι → ℝ) : A.g (fun i => f i * h i) = A.g f * A.g h := map_mul A.g f h
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,aeval_C]
    exact A.g.commutes c
  | add p q hp hq => simp only [map_add,m_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,m_mul,eval_X,aeval_X,hp,coords]

lemma vel_poly (x : σ → K) (f : Pol σ) :
    A.vel (aeval x f) = tangent x (fun j => A.vel (x j)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [aeval_C,vel_const,tan_const]
  | add p q hp hq => rw [map_add,vel_add,hp,hq,tan_add]
  | mul_X p j hp => rw [map_mul,vel_mul,hp,tan_mul,tan_X,aeval_X,add_comm]

omit [Fintype σ] in
include A in
lemma alg_poly (x : σ → K) (hx : ∀ j, IsAlgebraic (Polynomial ℝ) (x j)) (f : Pol σ) :
    IsAlgebraic (Polynomial ℝ) (aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,← Polynomial.aeval_C (A.g t) c,← A.base]
    exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul,aeval_X]; exact hp.mul (hx j)

omit [Fintype σ] in
lemma coords_alg {x : ι → σ → ℝ}
    (hx : ∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0) :
    ∀ j, IsAlgebraic (Polynomial ℝ) (A.coords x j) := by
  intro j
  obtain ⟨P,np,h⟩ := hx j
  refine ⟨P,np,?_⟩
  change A.pair (fun i => x i j) P = 0
  rw [← A.pair_eval,← map_zero A.g]
  exact (A.ker _ _).mpr h

omit [Fintype σ] in
lemma ratio_alg [FaithfulSMul (Polynomial ℝ) K] {x : ι → σ → ℝ} {F : ι → ℝ}
    (hx : ∀ j, IsAlgebraic (Polynomial ℝ) (A.coords x j)) (f : Pol σ)
    (e : ∀ᶠ i in l, t i * F i = eval (x i) f) :
    IsAlgebraic (Polynomial ℝ) (A.g F) := by
  have eq := (A.ker (t*F) _).mpr (show (t*F) =ᶠ[l] fun i => eval (x i) f from e)
  rw [map_mul,A.evaluate,mul_comm] at eq
  have hg : algebraMap (Polynomial ℝ) K Polynomial.X = A.g t := by
    rw [A.base,Polynomial.aeval_X]
  have nz : A.g t ≠ 0 := by
    rw [← hg]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ..)).2 Polynomial.X_ne_zero
  rw [(eq_div_iff nz).mpr eq,div_eq_mul_inv,← hg]
  exact (A.alg_poly _ hx _).mul (isAlgebraic_algebraMap _).inv

lemma tangent_eq {x : ι → σ → ℝ} {F dF : ι → ℝ} {w : σ → ι → ℝ}
    (f : Pol σ) (e : ∀ᶠ i in l, t i * F i = eval (x i) f)
    (hd : A.g dF = A.vel (A.g F))
    (hw : ∀ j, A.g (w j) = A.vel (A.coords x j)) :
    ∀ᶠ i in l, F i + dF i = ∑ j, eval (x i) (pderiv j f) * w j i / t i := by
  have eq := (A.ker (t*F) _).mpr (show (t*F) =ᶠ[l] fun i => eval (x i) f from e)
  rw [map_mul,A.evaluate] at eq
  have derivative := congrArg A.vel eq
  rw [vel_mul,vel_t,← hd,vel_poly,tangent] at derivative
  let h (j : σ) (i : ι) := eval (x i) (pderiv j f) * w j i
  have left : A.g ((F+dF)*t) = A.g (∑ j, h j) := by
    rw [map_mul,map_add,map_sum]
    have q (j) : A.g (h j) = aeval (A.coords x) (pderiv j f) * A.vel (A.coords x j) := by
      change A.g ((fun i => eval (x i) (pderiv j f)) * w j) = _
      rw [map_mul,A.evaluate,hw]
    simp_rw [q]
    rw [← derivative]
    ring
  filter_upwards [(A.ker _ _).mp left,A.small.eventually self_mem_nhdsWithin] with i hi pos
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,← div_eq_mul_inv,eq_div_iff (ne_of_gt pos)]
  rw [Finset.sum_apply] at hi
  exact hi

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

open scoped BigOperators

variable [FaithfulSMul (Polynomial ℝ) K] [l.NeBot]

include A in
/-- The left hand side of the tangent equation tends to one.
The right hand side tends to zero if the gradient estimate fails. -/
lemma no_bad {r : ι → ℕ} (hr : Tendsto r l atTop) (f : Pol σ)
    {b : ι → ℝ} (nonneg : ∀ᶠ i in l, 0 ≤ b i)
    (bad : ∀ᶠ i in l, b i ^ r i * t i < 1)
    {x : ι → σ → ℝ} {M : ℝ} (bound : ∀ i j, |x i j| < M)
    (relations : ∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0)
    (upper : ∀ᶠ i in l, eval (x i) (energy f) ≤ (b i + 1)*(t i)^2)
    {F : ι → ℝ} (hF : Tendsto F l (𝓝 1))
    (e : ∀ᶠ i in l, t i * F i = eval (x i) f) : False := by
  have alg := A.coords_alg (x := x) relations
  obtain ⟨dF,hd⟩ := A.onto (A.vel (A.g F))
  have Fb : ∀ᶠ i in l, |F i| < 2 := hF.abs.eventually (gt_mem_nhds (by norm_num))
  have limd := A.vel_small Fb (A.ratio_alg alg f e) hd
  choose w hw using fun j => A.onto (A.vel (A.coords x j))
  have eq := A.tangent_eq f e hd hw
  have part (j : σ) : Tendsto (fun i => eval (x i) (pderiv j f) * w j i / t i) l (𝓝 0) := by
    have hj : ∀ᶠ i in l, |x i j| < M := Eventually.of_forall fun i => bound i j
    exact scaled_zero A.small hr nonneg bad
      (A.vel_small hj (alg j) (hw j)) (A.gain hj (alg j) (hw j))
      (upper.mono fun i hi => (energy_ge f (x i) j).trans hi)
  have rhs : Tendsto (fun i => ∑ j, eval (x i) (pderiv j f) * w j i / t i) l (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun j _ => part j)
  have lhs : Tendsto (fun i => F i + dF i) l (𝓝 1) := by simpa using hF.add limd
  exact one_ne_zero (tendsto_nhds_unique (lhs.congr' eq) rhs)

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

variable {ι : Type} {l : Filter ι} {t : ι → ℝ}

lemma eventually_inside {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S)
    {x : ι → σ → ℝ} (hx : ∀ i, x i ∈ S) (lim : Tendsto (fun i => eval (x i) f) l (𝓝 0)) :
    ∀ᶠ i in l, S ∈ 𝓝 (x i) := by
  have cl := ((hs.diff (isOpen_interior (s := S))).image (smooth_poly f).continuous).isClosed
  have ne : (0:ℝ) ∈ ((fun y => eval y f) '' (S \ interior S))ᶜ := by
    rintro ⟨y,⟨hy,ho⟩,he⟩
    exact ho (inside y hy he)
  filter_upwards [lim.eventually (cl.isOpen_compl.mem_nhds ne)] with i hi
  apply mem_interior_iff_mem_nhds.mp
  by_contra hn
  exact hi ⟨_,⟨hx i,hn⟩,rfl⟩

lemma move_to_curve {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S)
    {z : ι → σ → ℝ} (hz : ∀ i, z i ∈ S) (hz' : ∀ i, t i = eval (z i) f)
    {r : ι → ℕ} (hr : Tendsto r l atTop) (ht : Tendsto t l (𝓝[>] 0))
    {b : ι → ℝ} (hb : ∀ᶠ i in l, 0 ≤ b i)
    (beq : ∀ᶠ i in l, b i * (t i)^2 = eval (z i) (energy f))
    (bad : ∀ᶠ i in l, b i ^ r i * t i < 1) :
    ∃ (x : ι → σ → ℝ) (M : ℝ) (F : ι → ℝ),
      (∀ i j, |x i j| < M) ∧
      (∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0) ∧
      (∀ᶠ i in l, eval (x i) (energy f) ≤ (b i + 1)*(t i)^2) ∧
      Tendsto F l (𝓝 1) ∧ (∀ᶠ i in l, t i * F i = eval (x i) f) := by
  obtain ⟨v,hv⟩ := force_relations f
  choose x hx best using fun i => hs.exists_isMinOn (show S.Nonempty from ⟨_,hz i⟩)
    (smooth_poly (objective f v (t i))).continuous.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (continuousOn_id' (s := S))
  let F (i : ι) := eval (x i) f / t i
  have tt := ht.mono_right nhdsWithin_le_nhds
  have small := small_penalty hs tt _ (smooth_poly (linear v)).continuous
  have cmp : ∀ᶠ i in l, (F i - 1)^2 ≤ 2*(t i)^2 ∧
      eval (x i) (energy f) ≤ (b i + 1)*(t i)^2 := by
    filter_upwards [small,hb,beq,bad,hr.eventually (eventually_ge_atTop 1),
      ht.eventually (Ioo_mem_nhdsGT zero_lt_one)] with i h hi e o ni ti
    have hbest : eval (x i) (objective f v (t i)) ≤ eval (z i) (objective f v (t i)) :=
      best i (hz i)
    rw [objective_eval,objective_eval,← hz' i,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at hbest
    exact comparison ni ti.1 ti.2.le hi o e (energy_nonneg f _) (h _ (hz i) _ (hx i)) hbest
  have hF : Tendsto F l (𝓝 1) := by
    have lim : Tendsto (fun i => 2*(t i)^2) l (𝓝 0) := by simpa using (tt.pow 2).const_mul 2
    have diff : Tendsto (fun i => F i-1) l (𝓝 0) := tendsto_zero_sq lim (cmp.mono fun _ h => h.1)
    simpa using diff.add_const 1
  have eq : ∀ᶠ i in l, t i * F i = eval (x i) f := by
    filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    exact mul_div_cancel₀ _ (ne_of_gt hi)
  have lim : Tendsto (fun i => eval (x i) f) l (𝓝 0) := by
    have q : Tendsto (fun i => t i * F i) l (𝓝 0) := by simpa using tt.mul hF
    exact q.congr' eq
  have int := eventually_inside hs f inside hx lim
  refine ⟨x,B+1,F,?_,?_,cmp.mono fun _ h => h.2,hF,eq⟩
  · intro i j
    have h := (norm_le_pi_norm (x i) j).trans (hB _ (hx i))
    exact h.trans_lt (lt_add_one B)
  · intro j
    obtain ⟨P,hn,kill⟩ := hv j
    exact ⟨P,hn,int.mono fun i hi => kill _ _ ((best i).isLocalMin hi)⟩

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- A power form of the polynomial gradient inequality on a compact
set with no boundary zeros. Equivalently, with g the squared length
of the gradient, g^(n) ≥ f^(2n−1) for small positive f. -/
theorem polynomial_gradient {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S) :
    ∃ n : ℕ, 0 < n ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ S, 0 < eval x f → eval x f < ε →
        1 ≤ (eval x (energy f) / (eval x f)^2)^n * eval x f := by
  by_contra! h
  choose z hz pos lt bad using fun i : ℕ =>
    h (i+1) (Nat.succ_pos _) (1/((i:ℝ)+1)) (by positivity)
  let t (i : ℕ) := eval (z i) f
  let b (i : ℕ) := eval (z i) (energy f) / (t i)^2
  let r : ℕ → ℕ := fun i => i+1
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let l := (u : Filter ℕ)
  have le : l ≤ atTop := Ultrafilter.of_le _
  have tt : Tendsto t atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (pos i).le) (fun i => (lt i).le)
  have ht : Tendsto t l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tt.mono_left le,Eventually.of_forall pos⟩
  have hr : Tendsto r l atTop := (tendsto_add_atTop_nat 1).mono_left le
  have hb : ∀ᶠ i in l, 0 ≤ b i :=
    Eventually.of_forall fun _ => div_nonneg (energy_nonneg f _) (sq_nonneg _)
  have eq : ∀ᶠ i in l, b i*(t i)^2 = eval (z i) (energy f) :=
    Eventually.of_forall fun i => div_mul_cancel₀ _ (pow_ne_zero _ (pos i).ne')
  have fail : ∀ᶠ i in l, b i ^ r i * t i < 1 := Eventually.of_forall bad
  obtain ⟨x,M,F,bound,rels,upper,lim,prod⟩ :=
    move_to_curve hs f inside hz (fun _ => rfl) hr ht hb eq fail
  obtain ⟨K,k,al,ap,fa,⟨A⟩⟩ := makeArc u ht
  exact A.no_bad hr f hb fail bound rels upper lim prod

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

/-- A continuous descent scheme retracts onto its fixed points when
a nonnegative potential controls path length and vanishes at every
fixed point. No uniform rate of convergence is needed. -/
lemma descent_limit {E : Type} [MetricSpace E] [CompleteSpace E]
    (F : E → E) (V : E → ℝ) (hF : Continuous F) (hV : Continuous V)
    (nonneg : ∀ x, 0 ≤ V x)
    (decr : ∀ x, dist x (F x) ≤ V x - V (F x))
    (zero : ∀ x, F x = x → V x = 0) :
    ∃ R : E → E, Continuous R ∧ (∀ x, F (R x) = R x) ∧ ∀ x, F x = x → R x = x := by
  let a (x : E) (n : ℕ) := F^[n] x
  have step (x n) : a x (n+1) = F (a x n) := Function.iterate_succ_apply' _ _ _
  have along (x : E) (n m : ℕ) (h : n ≤ m) :
      dist (a x n) (a x m) ≤ V (a x n) - V (a x m) := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [step]
      exact (dist_triangle _ (a x m) _).trans (by linarith [decr (a x m)])
  have converges (x : E) : ∃ y, Tendsto (a x) atTop (𝓝 y) := by
    let d (n : ℕ) := V (a x n)
    have anti : Antitone d := fun n m h =>
      sub_nonneg.mp (dist_nonneg.trans (along x n m h))
    have lo : BddBelow (range d) := ⟨0,by rintro _ ⟨n,rfl⟩; exact nonneg _⟩
    have lim := tendsto_atTop_ciInf anti lo
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_tendsto_0' (fun n => d n - ⨅ i, d i)
    · intro n m h
      exact (along x n m h).trans (sub_le_sub_left (ciInf_le lo m) _)
    · simpa using lim.sub_const (⨅ i, d i)
  choose R lim using converges
  have fix (x : E) : F (R x) = R x := by
    have h := (hF.tendsto _).comp (lim x)
    have h' : Tendsto (fun n => F (a x n)) atTop (𝓝 (R x)) := by
      simpa only [Function.comp_def,step] using (lim x).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h h'
  have bound (x : E) (n : ℕ) : dist (a x n) (R x) ≤ V (a x n) := by
    apply le_of_tendsto (tendsto_const_nhds.dist (lim x))
    filter_upwards [eventually_ge_atTop n] with m h
    exact (along x n _ h).trans (sub_le_self _ (nonneg _))
  refine ⟨R,?_,fix,?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have q := (hV.tendsto _).comp (lim x)
    rw [zero _ (fix x)] at q
    obtain ⟨n,h⟩ := (q.eventually (gt_mem_nhds (by linarith : 0 < ε/3))).exists
    change V (a x n) < ε/3 at h
    have c : Continuous (fun z => a z n) := hF.iterate n
    filter_upwards [((hV.comp c).tendsto x).eventually (gt_mem_nhds h),
      (c.tendsto x).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε/3))] with y hy hm
    change V (a y n) < ε/3 at hy
    change dist (a y n) (a x n) < ε/3 at hm
    have yb := (bound y n).trans_lt hy
    rw [dist_comm] at yb
    exact (dist_triangle4 (R y) (a y n) (a x n) (R x)).trans_lt
      (by linarith [(bound x n).trans_lt h])
  · intro x hx
    have h := bound x 0
    change dist x (R x) ≤ V x at h
    rw [zero x hx] at h
    exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

def NeighbourhoodRetract {E : Type} [TopologicalSpace E] (Z : Set E) :=
  ∃ (U : Set E) (R : E → E), IsOpen U ∧ Z ⊆ U ∧ ContinuousOn R U ∧ MapsTo R U Z ∧
    ∀ x ∈ Z, R x = x

lemma descent_on {E : Type} [MetricSpace E] {K Z : Set E} (compact : IsCompact K)
    (start : Z ⊆ interior K) (F : E → E) (V : E → ℝ)
    (hF : Continuous F) (hV : Continuous V) (step : MapsTo F K K)
    (nonneg : ∀ x ∈ K, 0 ≤ V x) (decr : ∀ x ∈ K, dist x (F x) ≤ V x - V (F x))
    (stop : ∀ x ∈ K, F x = x → x ∈ Z) (zero : ∀ x ∈ Z, V x = 0) :
    NeighbourhoodRetract Z := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let g : K → K := fun x => ⟨F x,step x.property⟩
  have hg : Continuous g := (hF.comp continuous_subtype_val).subtype_mk _
  have stop' (x : K) (e : g x = x) : x.val ∈ Z := stop _ x.property (congrArg Subtype.val e)
  obtain ⟨r,hr,hrfix,hrid⟩ := descent_limit g (fun x => V x.val) hg
    (hV.comp continuous_subtype_val) (fun x => nonneg _ x.property)
    (fun x => decr _ x.property) (fun x h => zero _ (stop' x h))
  let R : E → E := fun x => if h : x ∈ K then (r ⟨x,h⟩).val else x
  have hit (x) (h : x ∈ K) : R x = (r ⟨x,h⟩).val := dif_pos h
  have cr : ContinuousOn R K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : K.domRestrict R = fun x => (r x).val := funext fun x => hit _ x.property
    rw [eq]
    exact continuous_subtype_val.comp hr
  refine ⟨interior K,R,isOpen_interior,start,cr.mono interior_subset,?_,?_⟩
  · intro x h
    rw [hit _ (interior_subset h)]
    exact stop' _ (hrfix _)
  · intro x hx
    have hk := interior_subset (start hx)
    have d := decr _ hk
    rw [zero _ hx] at d
    have a : F x = x := (dist_eq_zero.mp (le_antisymm
      (d.trans (by linarith [nonneg _ (step hk)])) dist_nonneg)).symm
    have fix : g ⟨x,hk⟩ = ⟨x,hk⟩ := Subtype.ext a
    rw [hit x hk,hrid _ fix]

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

/-- Find a compact region at distance one from the zero set on
the outside, then shrink the sublevel to leave room for one step. -/
lemma compact_core {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (compact : IsCompact {x | f x = 0}) :
    ∃ S : Set E, IsCompact S ∧ {x | f x = 0} ⊆ interior S ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
        ∀ x ∈ S, f x ≤ δ → ∀ y, ‖y-x‖ ≤ 1 → y ∈ S := by
  obtain ⟨B,bound⟩ := compact.exists_bound_of_continuousOn
    (continuousOn_id' (s := {x | f x = 0}))
  let S := Metric.closedBall (0:E) (B+2)
  let V := Metric.ball (0:E) (B+1)
  have hs : IsCompact S := isCompact_closedBall _ _
  have hv : IsOpen V := Metric.isOpen_ball
  have start : {x | f x = 0} ⊆ V := by
    intro x hx
    simp only [V,Metric.mem_ball,dist_zero_right]
    exact (bound _ hx).trans_lt (lt_add_one _)
  have sub : V ⊆ S := by
    intro x hx
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans (by linarith))
  refine ⟨S,hs,start.trans (interior_maximal sub hv),?_⟩
  intro ε he
  have cl := ((hs.diff hv).image hf).isClosed
  have ne : (0:ℝ) ∈ (f '' (S \ V))ᶜ := by
    rintro ⟨x,⟨_,ho⟩,eq⟩
    exact ho (start eq)
  obtain ⟨d,hd,out⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds ne)
  refine ⟨min (d/2) (ε/2),by positivity,(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro x hx le y hy
  have xin : x ∈ V := by
    by_contra bad
    have small : f x ∈ Metric.ball (0:ℝ) d := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (nn x)]
      exact (le.trans (min_le_left _ _)).trans_lt (by linarith)
    exact out small ⟨_,⟨hx,bad⟩,rfl⟩
  simp only [V,Metric.mem_ball,dist_zero_right] at xin
  simp only [S,Metric.mem_closedBall,dist_zero_right]
  have a := norm_add_le (y-x) x
  rw [sub_add_cancel] at a
  linarith

lemma sublevel_start {E : Type} [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f)
    {S : Set E} (hs : {x | f x = 0} ⊆ interior S) {δ : ℝ} (hd : 0 < δ) :
    {x | f x = 0} ⊆ interior (S ∩ {x | f x ≤ δ}) := by
  intro x hx
  rw [interior_inter]
  refine ⟨hs hx,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact (hf.tendsto x).eventually (ge_mem_nhds (lt_of_eq_of_lt (show f x = 0 from hx) hd))

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- Elementary uniform Taylor estimate between any two points of
a compact set. The proof simultaneously bounds first differences. -/
lemma compact_taylor {S : Set (σ → ℝ)} (hs : IsCompact S) (f : Pol σ) :
    ∃ L Q : ℝ, 0 ≤ L ∧ 0 ≤ Q ∧
      ∀ x ∈ S, ∀ y ∈ S, |eval y f - eval x f| ≤ L * ‖y-x‖ ∧
        |eval y f - eval x f - tangent x (y-x) f| ≤ Q * ‖y-x‖^2 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,0,le_rfl,le_rfl,?_⟩
    intro x _ y _
    simp [tan_const]
  | add p q hp hq =>
    obtain ⟨L,Q,hl,hu,bp⟩ := hp
    obtain ⟨M,R,hm,hr,bq⟩ := hq
    refine ⟨L+M,Q+R,add_nonneg hl hm,add_nonneg hu hr,?_⟩
    intro x hx y hy
    obtain ⟨a,b⟩ := bp x hx y hy
    obtain ⟨c,d⟩ := bq x hx y hy
    rw [map_add,map_add,tan_add,add_sub_add_comm,add_sub_add_comm,add_mul,add_mul]
    exact ⟨(abs_add_le _ _).trans (add_le_add a c),(abs_add_le _ _).trans (add_le_add b d)⟩
  | mul_X p i hp =>
    obtain ⟨L,Q,hl,hu,bp⟩ := hp
    obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn (smooth_poly p).continuous.continuousOn
    obtain ⟨B,hb⟩ := hs.exists_bound_of_continuousOn (continuous_apply i).continuousOn
    refine ⟨L*|B|+|M|,Q*|B|+L,by positivity,by positivity,?_⟩
    intro x hx y hy
    obtain ⟨a,b⟩ := bp x hx y hy
    have c : |x i| ≤ |B| := (show |x i| ≤ B from hb x hx).trans (le_abs_self _)
    have d : |eval y p| ≤ |M| := (show |eval y p| ≤ M from hm y hy).trans (le_abs_self _)
    have e : |y i - x i| ≤ ‖y-x‖ := norm_le_pi_norm (y-x) i
    have z : eval y (p * X i) - eval x (p * X i) =
        (eval y p - eval x p) * x i + eval y p * (y i - x i) := by
      rw [map_mul,map_mul,eval_X,eval_X]
      ring
    have r : eval y (p * X i) - eval x (p * X i) - tangent x (y-x) (p * X i) =
        (eval y p - eval x p - tangent x (y-x) p)*x i +
          (eval y p-eval x p)*(y i-x i) := by
      rw [z,tan_mul,tan_X,aeval_X,Pi.sub_apply,aeval_eq_eval]
      ring
    constructor
    · rw [z]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul a c (abs_nonneg _) (by positivity))
        (mul_le_mul d e (abs_nonneg _) (by positivity))).trans_eq (by ring)
    · rw [r]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul b c (abs_nonneg _) (by positivity))
        (mul_le_mul a e (abs_nonneg _) (by positivity))).trans_eq (by ring)

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

def downhill (f : Pol σ) (x : σ → ℝ) (i : σ) := -eval x (pderiv i f)

lemma downhill_cont (f : Pol σ) : Continuous (downhill f) := by
  exact continuous_pi fun i => (smooth_poly (pderiv i f)).continuous.neg

lemma downhill_norm (f : Pol σ) (x : σ → ℝ) :
    ‖downhill f x‖^2 ≤ eval x (energy f) := by
  have le : ‖downhill f x‖ ≤ Real.sqrt (eval x (energy f)) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    apply Real.le_sqrt_of_sq_le
    rw [downhill,norm_neg,Real.norm_eq_abs,sq_abs]
    exact energy_ge f x j
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (Real.sq_sqrt (energy_nonneg f x))

def update (f : Pol σ) (s : ℝ) (x : σ → ℝ) := x + s • downhill f x

lemma update_cont (f : Pol σ) (s : ℝ) : Continuous (update f s) :=
  continuous_id.add ((downhill_cont f).const_smul s)

lemma update_len (f : Pol σ) {s : ℝ} (hs : 0 < s) (x : σ → ℝ) :
    ‖update f s x - x‖ = s * ‖downhill f x‖ := by
  rw [update,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs]

lemma update_cost (f : Pol σ) (s : ℝ) (x : σ → ℝ) :
    tangent x (update f s x - x) f = -(s * eval x (energy f)) := by
  rw [update,add_sub_cancel_left,tangent,energy_eval,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,downhill,aeval_eq_eval,smul_eq_mul]
  ring

/-- Take one common step small enough for all starting points in S.
When the endpoint also belongs to S the Taylor bound applies. -/
lemma step_size {S : Set (σ → ℝ)} (hs : IsCompact S) (f : Pol σ) :
    ∃ s : ℝ, 0 < s ∧ ∀ x ∈ S, ‖update f s x - x‖ ≤ 1 ∧
      (update f s x ∈ S → s * eval x (energy f) ≤ 2*(eval x f - eval (update f s x) f)) := by
  obtain ⟨_,Q,_,hq,err⟩ := compact_taylor hs f
  obtain ⟨B,bound⟩ := hs.exists_bound_of_continuousOn (downhill_cont f).continuousOn
  let s := 1/(1+|B|+2*Q)
  have h : 0 < s := by unfold s; positivity
  have sml : 2*Q*s ≤ 1 := by
    unfold s
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    linarith [abs_nonneg B]
  refine ⟨s,h,fun x hx => ⟨?_,?_⟩⟩
  · rw [update_len f h]
    apply (mul_le_mul_of_nonneg_left (bound x hx) h.le).trans
    unfold s
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [le_abs_self B]
  · intro hy
    have e := (abs_le.mp (err x hx _ hy).2).2
    rw [update_cost,update_len f h,mul_pow] at e
    have a := downhill_norm f x
    have b := energy_nonneg f x
    linear_combination 2 * e + 2 * Q * s^2 * a + s * eval x (energy f) * sml

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

def radius (n : ℕ) (y : ℝ) := y ^ (((2*n : ℕ) : ℝ)⁻¹)

def budget (n : ℕ) (y : ℝ) := 2 * ((2*n : ℕ) : ℝ) * radius n y

lemma budget_cont (n : ℕ) : Continuous (budget n) := by
  exact continuous_const.mul (Real.continuous_rpow_const (by positivity))

lemma budget_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ budget n y := by
  unfold budget radius
  positivity

lemma budget_zero {n : ℕ} (hn : 0 < n) : budget n 0 = 0 := by
  have h : 0 < (((2*n : ℕ) : ℝ)⁻¹) := by positivity
  rw [budget,radius,Real.zero_rpow h.ne',mul_zero]

lemma radius_pow {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    (radius n y)^(2*n) = y := Real.rpow_inv_natCast_pow hy (by positivity)

lemma power_drop {A B : ℝ} (b : 0 ≤ B) (h : B ≤ A) (m : ℕ) :
    (A^m-B^m)*A ≤ (m:ℝ)*(A-B)*A^m := by
  have a := b.trans h
  induction m with
  | zero => simp
  | succ m ih =>
    have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b h m)
      (mul_nonneg (sub_nonneg.mpr h) a)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linear_combination A * ih + e

lemma reach {n : ℕ} (hn : 0 < n) {y g w : ℝ}
    (hy : 0 < y) (hg : 0 ≤ g) (hw : w^2 ≤ g)
    (grad : 1 ≤ (g/y^2)^n * y) :
    w*y ≤ radius n y * g := by
  have sq : y^2 ≤ (radius n y)^2 * g := by
    apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (sq_nonneg _) hg)
    rw [mul_pow,← pow_mul (radius n y),radius_pow hn hy.le,mul_comm y]
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at grad
    exact grad
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (mul_nonneg (show 0 ≤ radius n y from Real.rpow_nonneg hy.le _) hg)
  rw [mul_pow,mul_pow]
  exact (mul_le_mul hw sq (sq_nonneg _) hg).trans_eq (by ring)

/-- The same fixed step controls both descent and distance. -/
lemma budget_drop {n : ℕ} (hn : 0 < n) {y z g w s : ℝ}
    (hs : 0 < s) (hy : 0 ≤ y) (hz : 0 ≤ z) (hg : 0 ≤ g) (hw : w^2 ≤ g)
    (grad : 0 < y → 1 ≤ (g/y^2)^n * y)
    (drop : s*g ≤ 2*(y-z)) :
    s*w ≤ budget n y - budget n z := by
  have h : z ≤ y := by linarith [mul_nonneg hs.le hg]
  rcases hy.eq_or_lt with e | pos
  · have z0 := hz.antisymm (h.trans e.ge)
    have g0 : g = 0 := by
      apply le_antisymm _ hg
      apply le_of_mul_le_mul_left _ hs
      linarith
    have w0 : w = 0 := by nlinarith
    rw [← e,← z0,w0,mul_zero,sub_self]
  have ab : radius n z ≤ radius n y := Real.rpow_le_rpow hz h (by positivity)
  have d := power_drop (show 0 ≤ radius n z from Real.rpow_nonneg hz _) ab (2*n)
  rw [radius_pow hn hz,radius_pow hn hy] at d
  have a : 0 ≤ radius n y := Real.rpow_nonneg hy _
  apply le_of_mul_le_mul_right _ pos
  unfold budget
  linear_combination s * reach hn pos hg hw (grad pos) + radius n y * drop + 2*d

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- Neighbourhood retraction of any compact zero locus of a
nonnegative real polynomial in finitely many real coordinates. -/
theorem polynomial_retract (f : Pol σ) (nn : ∀ x, 0 ≤ eval x f)
    (compact : IsCompact {x | eval x f = 0}) :
    NeighbourhoodRetract {x | eval x f = 0} := by
  have cf := (smooth_poly f).continuous
  obtain ⟨S,hs,start,room⟩ := compact_core cf nn compact
  obtain ⟨n,hn,ε,he,grad⟩ := polynomial_gradient hs f (fun _ _ h => start h)
  obtain ⟨δ,hd,de,inner⟩ := room ε he
  obtain ⟨s,h,step⟩ := step_size hs f
  let K := S ∩ {x | eval x f ≤ δ}
  have hk : IsCompact K := hs.inter_right (isClosed_le cf continuous_const)
  have loss (x : σ → ℝ) (hx : x ∈ K) : update f s x ∈ K ∧
      s * eval x (energy f) ≤ 2*(eval x f - eval (update f s x) f) := by
    have hy := inner x hx.1 hx.2 (update f s x) (step x hx.1).1
    have e := (step x hx.1).2 hy
    have le : eval x f ≤ δ := hx.2
    exact ⟨⟨hy,by show eval (update f s x) f ≤ δ; linarith [mul_nonneg h.le (energy_nonneg f x)]⟩,e⟩
  have power (x) (hx : x ∈ K) (pos : 0 < eval x f) :
      1 ≤ (eval x (energy f) / (eval x f)^2)^n * eval x f :=
    grad x hx.1 pos (lt_of_le_of_lt hx.2 de)
  refine descent_on hk (sublevel_start cf start hd) (update f s) (fun x => budget n (eval x f))
    (update_cont f s) ((budget_cont n).comp cf) (fun x hx => (loss x hx).1)
    (fun x _ => budget_nonneg _ (nn x)) ?_ ?_ ?_
  · intro x hx
    rw [dist_comm,dist_eq_norm,update_len f h]
    exact budget_drop hn h (nn _) (nn _) (energy_nonneg _ _) (downhill_norm _ _)
      (power x hx) (loss x hx).2
  · intro x hx fixed
    have d := (loss x hx).2
    rw [fixed,sub_self,mul_zero] at d
    have g0 : eval x (energy f) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right d h) (energy_nonneg _ _)
    change eval x f = 0
    by_contra ne
    have p := power x hx (lt_of_le_of_ne (nn x) (Ne.symm ne))
    rw [g0,zero_div,zero_pow hn.ne',zero_mul] at p
    exact zero_lt_one.not_ge p
  · intro x hx
    change eval x f = 0 at hx
    rw [hx,budget_zero hn]

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- The real ideal of all polynomials vanishing on Z. -/
def vanishes (Z : Set (σ → ℝ)) : Ideal (Pol σ) :=
  ⨅ z : Z, RingHom.ker (eval z.val)

omit [Fintype σ] in
lemma mem_vanishes {Z : Set (σ → ℝ)} {p : Pol σ} :
    p ∈ vanishes Z ↔ ∀ z ∈ Z, eval z p = 0 := by
  simp only [vanishes,Ideal.mem_iInf,RingHom.mem_ker,Subtype.forall]

/-- Real polynomial separation suffices. A finite set of generators
is combined into one nonnegative polynomial. -/
lemma algebraic_retract {Z : Set (σ → ℝ)} (compact : IsCompact Z)
    (sep : ∀ x, (∀ p ∈ vanishes Z, eval x p = 0) → x ∈ Z) :
    NeighbourhoodRetract Z := by
  classical
  obtain ⟨s,hs⟩ := (vanishes Z).fg_of_isNoetherianRing
  let f := ∑ p ∈ s, p^2
  have e (x) : eval x f = ∑ p ∈ s, (eval x p)^2 := by
    simp only [f,map_sum,map_pow]
  have he : Z = {x | eval x f = 0} := by
    ext x
    rw [mem_ofPred_eq,e]
    constructor
    · intro hx
      refine Finset.sum_eq_zero fun p hp => ?_
      have h : p ∈ vanishes Z := hs ▸ Ideal.subset_span (show p ∈ (s : Set (Pol σ)) from hp)
      rw [mem_vanishes.mp h x hx,sq,zero_mul]
    · intro h
      have zero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun p _ => sq_nonneg (eval x p))).mp h
      have sub : vanishes Z ≤ RingHom.ker (eval x) := by
        rw [← hs]
        apply Ideal.span_le.mpr
        intro p hp
        exact sq_eq_zero_iff.mp (zero p hp)
      exact sep x (fun p hp => sub hp)
  rw [he] at compact ⊢
  exact polynomial_retract f (fun x => by
    rw [e]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _) compact

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} 

def RealPoly (f : (σ → ℝ) → ℝ) : Prop := ∃ p : Pol σ, ∀ x, eval x p = f x

def ComplexPoly (f : (σ → ℝ) → ℂ) : Prop :=
  RealPoly (fun x => (f x).re) ∧ RealPoly (fun x => (f x).im)

namespace RealPoly

lemma const (c : ℝ) : RealPoly (σ := σ) (fun _ => c) := ⟨C c,fun _ => eval_C c⟩

lemma coord (i : σ) : RealPoly (fun x => x i) := ⟨X i,fun _ => eval_X _⟩

variable {f g : (σ → ℝ) → ℝ}

lemma add (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩

lemma sub (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p-q,fun x => by rw [map_sub,hp,hq]⟩

lemma mul (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩

lemma neg (h : RealPoly f) : RealPoly (fun x => -f x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨-p,fun x => by rw [map_neg,hp]⟩

end RealPoly

namespace ComplexPoly
variable {f g : (σ → ℝ) → ℂ}

lemma const (c : ℂ) : ComplexPoly (σ := σ) (fun _ => c) :=
  ⟨RealPoly.const c.re,RealPoly.const c.im⟩

lemma add (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x + g x) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

lemma sub (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x - g x) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩

lemma conj (h : ComplexPoly f) : ComplexPoly (fun x => star (f x)) :=
  ⟨h.1,h.2.neg⟩

lemma mul (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x * g x) :=
  ⟨(h.1.mul k.1).sub (h.2.mul k.2),(h.1.mul k.2).add (h.2.mul k.1)⟩

lemma sum {ι : Type} [Fintype ι] {f : ι → (σ → ℝ) → ℂ} (h : ∀ i, ComplexPoly (f i)) :
    ComplexPoly (fun x => ∑ i, f i x) := by
  classical
  suffices ∀ s : Finset ι, ComplexPoly (fun x => ∑ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma compose {ι : Type} {z : (σ → ℝ) → ι → ℂ}
    (h : ∀ i, ComplexPoly (fun x => z x i)) (p : MvPolynomial ι ℂ) :
    ComplexPoly (fun x => eval (z x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (h i)
end ComplexPoly

/-- Real coordinates for all complex entries, independently. -/
def flatten (z : σ → ℂ) : σ ⊕ σ → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

def unpack (x : σ ⊕ σ → ℝ) (i : σ) : ℂ := ⟨x (.inl i),x (.inr i)⟩

@[simp] lemma unpack_flatten (z : σ → ℂ) : unpack (flatten z) = z := rfl

@[simp] lemma flatten_unpack (x : σ ⊕ σ → ℝ) : flatten (unpack x) = x := by
  funext i
  cases i <;> rfl

lemma unpack_poly (i : σ) : ComplexPoly (fun x => unpack x i) :=
  ⟨RealPoly.coord (σ := σ ⊕ σ) (.inl i),RealPoly.coord (σ := σ ⊕ σ) (.inr i)⟩

lemma flatten_cont : Continuous (flatten (σ := σ)) := by
  apply continuous_pi
  rintro (i|i)
  · exact Complex.continuous_re.comp (continuous_apply i)
  · exact Complex.continuous_im.comp (continuous_apply i)

lemma unpack_cont : Continuous (unpack (σ := σ)) := by
  apply continuous_pi
  intro i
  have e : (fun x : σ ⊕ σ → ℝ => unpack x i) =
      (fun x : σ ⊕ σ → ℝ => (x (.inl i) : ℂ) + (x (.inr i) : ℂ) * Complex.I) := by
    funext x
    exact (Complex.re_add_im (unpack x i)).symm
  rw [e]
  fun_prop

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

lemma complex_retract {Z : Set (σ → ℂ)} (compact : IsCompact Z)
    (sep : ∀ x : σ ⊕ σ → ℝ, (∀ F, ComplexPoly F →
      (∀ z ∈ Z, F (flatten z) = 0) → F x = 0) → unpack x ∈ Z) :
    NeighbourhoodRetract Z := by
  have real : NeighbourhoodRetract (flatten '' Z) := by
    apply algebraic_retract (compact.image flatten_cont)
    intro x hx
    refine ⟨unpack x,sep x ?_,flatten_unpack x⟩
    rintro F ⟨⟨p,hp⟩,⟨q,hq⟩⟩ z
    have vp : p ∈ vanishes (flatten '' Z) := by
      apply mem_vanishes.mpr
      rintro _ ⟨a,ha,rfl⟩
      simp only [hp,z a ha,Complex.zero_re]
    have vq : q ∈ vanishes (flatten '' Z) := by
      apply mem_vanishes.mpr
      rintro _ ⟨a,ha,rfl⟩
      simp only [hq,z a ha,Complex.zero_im]
    exact Complex.ext ((hp x).symm.trans (hx p vp)) ((hq x).symm.trans (hx q vq))
  obtain ⟨U,r,op,start,cont,hit,fix⟩ := real
  refine ⟨flatten ⁻¹' U,fun x => unpack (r (flatten x)),op.preimage flatten_cont,
    fun x hx => start ⟨x,hx,rfl⟩,?_,?_,?_⟩
  · exact unpack_cont.comp_continuousOn (cont.comp flatten_cont.continuousOn (fun _ h => h))
  · intro x hx
    obtain ⟨a,ha,e⟩ := hit (show flatten x ∈ U from hx)
    simp only [← e,unpack_flatten]
    exact ha
  · intro x hx
    simp only [fix _ ⟨x,hx,rfl⟩,unpack_flatten]

end
end TameCurve

/-!
The compactness argument below is from my proof of R3.H2.R1.H2,
adapting @tharunekam, @AnilAlapati and @matthewalbert-tech.
-/

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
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

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

end PairCompact

open PairCompact OMA.S_wp_hodge_conjecture

variable {n : ℕ}

def column (x : HSpace n) (k i : Fin (n+1)) := x (i,k)

lemma col_proj (z : Fin (n+1) → ℂ) (k : Fin (n+1)) :
    column (projPt z) k = (star (z k) / (∑ i, z i * star (z i))) • z := by
  funext i
  simp only [column,projPt,Pi.smul_apply,smul_eq_mul]
  ring

lemma trace_proj {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ∑ i, projPt z (i,i) = 1 := by
  simp only [projPt,div_eq_mul_inv]
  rw [← Finset.sum_mul,mul_inv_cancel₀ (normSum_ne_zero' hz)]

lemma col_identity (z : Fin (n+1) → ℂ) (i j k : Fin (n+1)) :
    projPt z (i,k) * star (projPt z (j,k)) = projPt z (i,j)*projPt z (k,k) := by
  have e : star (∑ i, z i * star (z i)) = ∑ i, z i * star (z i) := by
    rw [star_sum]
    simp only [star_mul,star_star]
  simp only [projPt,star_div₀,e,star_mul,star_star]
  ring

lemma recover_column {x : HSpace n} (tr : ∑ i, x (i,i) = 1)
    (eq : ∀ i j k, x (i,k)*star (x (j,k)) = x (i,j)*x (k,k)) :
    ∃ k, column x k ≠ 0 ∧ projPt (column x k) = x := by
  obtain ⟨k,nk⟩ : ∃ k, x (k,k) ≠ 0 := by
    by_contra! h
    simp [h] at tr
  have den : ∑ i, column x k i * star (column x k i) = x (k,k) := by
    simp only [column,eq,← Finset.sum_mul,tr,one_mul]
  refine ⟨k,fun h => nk (congrFun h k),?_⟩
  funext ij
  rw [projPt,den,column,column,eq,mul_div_cancel_right₀ _ nk]

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

open OMA.S_wp_hodge_conjecture PairCompact MvPolynomial

/-- All projective algebraic sets in the statement's projector model
admit an ordinary open neighbourhood retraction, including singular,
reducible and empty ones. -/
theorem projective_retract {n : ℕ} {Z : Set (HSpace n)} (h : ProjAlg n Z) :
    NeighbourhoodRetract Z := by
  apply complex_retract (projective_compact h)
  intro x pass
  obtain ⟨S,hom,eq⟩ := h
  have tr : ∑ i, unpack x (i,i) = 1 := by
    apply sub_eq_zero.mp
    apply pass (fun y => (∑ i, unpack y (i,i)) - (1:ℂ))
    · exact (ComplexPoly.sum (f := fun i y => unpack y (i,i))
        (fun i => unpack_poly _)).sub (ComplexPoly.const _)
    · intro z hz
      obtain ⟨w,hw,rfl,_⟩ := (eq z).mp hz
      exact sub_eq_zero.mpr (trace_proj hw)
  have quadratic (i j k) : unpack x (i,k) * star (unpack x (j,k)) =
      unpack x (i,j) * unpack x (k,k) := by
    apply sub_eq_zero.mp
    apply pass (fun y => unpack y (i,k) * star (unpack y (j,k)) -
      unpack y (i,j) * unpack y (k,k))
    · exact ((unpack_poly _).mul (unpack_poly _).conj).sub ((unpack_poly _).mul (unpack_poly _))
    · intro z hz
      obtain ⟨w,_,rfl,_⟩ := (eq z).mp hz
      exact sub_eq_zero.mpr (col_identity w i j k)
  obtain ⟨k,nk,hk⟩ := recover_column tr quadratic
  apply (eq _).mpr
  refine ⟨_,nk,hk,?_⟩
  intro p hp
  apply pass (fun y => eval (column (unpack y) k) p)
  · exact ComplexPoly.compose (z := fun y => column (unpack y) k)
      (fun i => unpack_poly (i,k)) _
  · intro z hz
    obtain ⟨w,_,rfl,kill⟩ := (eq z).mp hz
    obtain ⟨d,hd⟩ := hom p hp
    rw [unpack_flatten,col_proj,eval_smul hd,kill p hp,mul_zero]

end
end TameCurve

/-!
The elementary word and cone identities are adapted from @tharunekam
via the author's proof of R3.H2.R1.H2. Here boundary squared is
derived by induction on cones. The prism below uses two copies of
the vertices and applies to local homotopies.
-/

namespace WordPrism
open scoped BigOperators
noncomputable section
abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
variable {V W : Type*}

def level (r : Fin 2) (v : V) := (v,r)
def both (f : V → W) (v : V × Fin 2) := (f v.1,v.2)

def ends (j : ℕ) : Words j V →ₗ[ℚ] Words j (V × Fin 2) :=
  mapVertices (level 0) j - mapVertices (level 1) j

theorem ends_single {j : ℕ} (v : Word j V) :
    ends j (Finsupp.single v 1) = Finsupp.single (level 0 ∘ v) 1 -
      Finsupp.single (level 1 ∘ v) 1 := by
  rw [ends,LinearMap.sub_apply,mapVertices_single,mapVertices_single]

theorem ends_boundary (j : ℕ) (c : Words (j+1) V) :
    boundary j (ends (j+1) c) = ends j (boundary j c) := by
  rw [ends,ends,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_boundary,map_boundary]

def bridge : (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) (V × Fin 2)
  | 0 => Finsupp.linearCombination ℚ fun v => cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1))
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
        bridge j (boundary j (Finsupp.single v 1)))

lemma base_unit (v : Word 0 V) : bridge 0 (Finsupp.single v 1) =
    cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1)) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

lemma step_unit {j : ℕ} (v : Word (j+1) V) : bridge (j+1) (Finsupp.single v 1) =
    cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

theorem base_bridge (c : Words 0 V) : boundary 0 (bridge 0 c) = ends 0 c := by
  have h : (boundary 0).comp (bridge (V := V) 0) = ends 0 := by
    apply ext_single_one
    intro v
    rw [LinearMap.comp_apply,base_unit,boundary_cone_zero,ends_single,
      map_sub,augmentation_single,augmentation_single,sub_self,Finsupp.single_zero,sub_zero]
  exact DFunLike.congr_fun h c

theorem step_bridge (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (bridge (j+1) c) = ends (j+1) c - bridge j (boundary j c) := by
  suffices eq : (boundary (j+1)).comp (bridge (V := V) (j+1)) =
      ends (j+1) - (bridge j).comp (boundary j) from DFunLike.congr_fun eq c
  apply ext_single_one
  intro v
  have closed : boundary j (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) = 0 := by
    rw [map_sub,ends_boundary]
    cases j with
    | zero => rw [base_bridge,sub_self]
    | succ j => rw [step_bridge j,boundary_boundary,map_zero,sub_zero,sub_self]
  rw [LinearMap.comp_apply,step_unit,boundary_cone,closed,map_zero,sub_zero]
  rfl

theorem bridge_natural (f : V → W) (j : ℕ) (c : Words j V) :
    mapVertices (both f) (j+1) (bridge j c) = bridge j (mapVertices f j c) := by
  have e (j : ℕ) : (mapVertices (both f) (j+1)).comp (bridge j) =
      (bridge j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,base_unit,map_cone,mapVertices_single,ends_single,map_sub]
      rfl
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,step_unit,map_cone,mapVertices_single,ends_single,map_sub]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices (both f) (j+1) (bridge j _) = bridge j _ at prev
      rw [prev,map_boundary,mapVertices_single]
      rfl
  exact DFunLike.congr_fun (e j) c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary

variable {V W E : Type} [TopologicalSpace E]

abbrev edge (j : ℕ) {E : Type} [TopologicalSpace E] :
    Chain (j+1) E →ₗ[ℚ] Chain j E := OMA.S_wp_hodge_conjecture.boundary j

lemma agree {A B : Type} [AddCommGroup B] [Module ℚ B]
    (f g : (A →₀ ℚ) →ₗ[ℚ] B) (c : A →₀ ℚ)
    (h : ∀ a, c a ≠ 0 → f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f c = g c := by
  have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul,map_smul,h a (Finsupp.mem_support_iff.mp ha)]

lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma on_single {B : Type} (P : B → Prop) (b : B) (h : P b) (q : ℚ) :
    ∀ z, (Finsupp.single b q) z ≠ 0 → P z := by
  intro z nz
  by_cases e : b = z
  · exact e ▸ h
  · exact (nz (Finsupp.single_eq_of_ne (Ne.symm e))).elim

theorem edge_unit {j : ℕ} (s : Simplex (j+1) E) :
    edge j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold edge OMA.S_wp_hodge_conjecture.boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

def readWords (f : (j : ℕ) → Word j V → Simplex j E) (j : ℕ) :
    Words j V →ₗ[ℚ] Chain j E := Finsupp.lmapDomain ℚ ℚ (f j)

lemma read_unit (f : (j : ℕ) → Word j V → Simplex j E) {j : ℕ} (v : Word j V) :
    readWords f j (Finsupp.single v 1) = Finsupp.single (f j v) 1 :=
  Finsupp.mapDomain_single

lemma read_edge (f : (j : ℕ) → Word j V → Simplex j E)
    (hf : ∀ j (v : Word (j+1) V) i, simplexFace (f (j+1) v) i = f j (drop v i))
    (j : ℕ) (c : Words (j+1) V) :
    edge j (readWords f (j+1) c) = readWords f j (boundary j c) := by
  apply agree ((edge j).comp (readWords f (j+1))) ((readWords f j).comp (boundary j)) c
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,read_unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,read_unit,hf]

def precompose {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word j (Fin (n+1))) : Simplex j E :=
  s.comp ⟨_root_.stdSimplex.map v, _root_.stdSimplex.continuous_map v⟩

lemma precompose_face {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word (j+1) (Fin (n+1))) (i : Fin (j+2)) :
    simplexFace (precompose s (j+1) v) i = precompose s j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)

lemma read_id {n : ℕ} (s : Simplex n E) :
    readWords (precompose s) n (Finsupp.single id 1) = Finsupp.single s 1 := by
  rw [read_unit]
  have e : precompose s n id = s := by
    apply ContinuousMap.ext
    intro x
    exact congrArg s (_root_.stdSimplex.map_id_apply x)
  rw [e]

lemma edge_square (j : ℕ) (c : Chain (j+2) E) : edge j (edge (j+1) c) = 0 := by
  apply agree ((edge j).comp (edge (j+1))) 0 c
  intro s _
  rw [LinearMap.comp_apply,← read_id s,read_edge _ (precompose_face s),
    read_edge _ (precompose_face s),boundary_boundary,map_zero]
  rfl

lemma edge_cycle (j : ℕ) (c : Chain (j+1) E) : IsCycle (edge j c) := by
  cases j with
  | zero => trivial
  | succ j => exact edge_square _ _

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E] {n j : ℕ}

abbrev Block (n : ℕ) (E : Type) [TopologicalSpace E] :=
  C(BarySimplex n × BarySimplex 1, E)

def blockSimplex (H : Block n E) (j : ℕ) (v : Word j (Fin (n+1) × Fin 2)) : Simplex j E :=
  H.comp ⟨fun u => (_root_.stdSimplex.map (Prod.fst ∘ v) u, _root_.stdSimplex.map (Prod.snd ∘ v) u),
    (_root_.stdSimplex.continuous_map _).prodMk (_root_.stdSimplex.continuous_map _)⟩

def slice (H : Block n E) (r : Fin 2) : Simplex n E :=
  H.comp ⟨fun u => (u,_root_.stdSimplex.vertex r),continuous_id.prodMk continuous_const⟩

lemma map_fixed (r : Fin 2) (x : BarySimplex j) :
    _root_.stdSimplex.map (fun _ => r) x = _root_.stdSimplex.vertex r := by
  apply Subtype.ext
  funext i
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => r) x.val i =
    (Pi.single r (1:ℝ) : Fin 2 → ℝ) i
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases e : r = i
  · subst i
    simp [x.property.2]
  · simp [e,Ne.symm e]

lemma block_level (H : Block n E) (r : Fin 2) :
    blockSimplex H n (level r ∘ id) = slice H r := by
  apply ContinuousMap.ext
  intro x
  change H (_root_.stdSimplex.map id x,_root_.stdSimplex.map (fun _ => r) x) =
    H (x,_root_.stdSimplex.vertex r)
  rw [map_fixed,_root_.stdSimplex.map_id_apply]

lemma block_edge (H : Block n E) (j : ℕ) (v : Word (j+1) (Fin (n+1) × Fin 2)) (i : Fin (j+2)) :
    simplexFace (blockSimplex H (j+1) v) i = blockSimplex H j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  simp only [blockSimplex,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]
  rfl

def prism (H : Block n E) : Chain (n+1) E :=
  readWords (blockSimplex H) (n+1) (bridge n (Finsupp.single id 1))

lemma read_ends (H : Block n E) :
    readWords (blockSimplex H) n (ends n (Finsupp.single id 1)) =
      Finsupp.single (slice H 0) 1 - Finsupp.single (slice H 1) 1 := by
  rw [ends_single,map_sub,read_unit,read_unit,block_level,block_level]

lemma prism_inside {X : Set E} {H : Block n E} (h : ∀ x, H x ∈ X) : ChainIn X (prism H) := by
  unfold prism
  refine carry (readWords (blockSimplex H) (n+1)) _ (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) ?_
  intro v _
  rw [read_unit]
  exact on_single (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) _ (fun _ => h _) _

lemma prism_face (H : Block (n+1) E) (G : Block n E) (i : Fin (n+2))
    (e : ∀ x r, H (_root_.stdSimplex.map i.succAbove x,r) = G (x,r)) :
    readWords (blockSimplex H) (n+1)
        (bridge n (Finsupp.single (drop id i) 1)) = prism G := by
  have ed : Finsupp.single (drop id i) (1:ℚ) =
      mapVertices i.succAbove n (Finsupp.single id 1) := by rw [mapVertices_single]; rfl
  rw [ed,← bridge_natural,prism]
  apply agree ((readWords (blockSimplex H) (n+1)).comp (mapVertices (both i.succAbove) (n+1)))
    (readWords (blockSimplex G) (n+1))
  intro v _
  rw [LinearMap.comp_apply,mapVertices_single,read_unit,read_unit]
  have eq : blockSimplex H (n+1) (both i.succAbove ∘ v) = blockSimplex G (n+1) v := by
    apply ContinuousMap.ext
    intro u
    have he := e (_root_.stdSimplex.map (Prod.fst ∘ v) u) (_root_.stdSimplex.map (Prod.snd ∘ v) u)
    rw [_root_.stdSimplex.map_comp_apply] at he
    exact he
  rw [eq]

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E]

abbrev Motion (E : Type) [TopologicalSpace E] := (n : ℕ) → Simplex n E → Block n E

def sweep (H : Motion E) (n : ℕ) : Chain n E →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun s => prism (H n s))

def push (f : (n : ℕ) → Simplex n E → Simplex n E) (n : ℕ) :
    Chain n E →ₗ[ℚ] Chain n E := Finsupp.lmapDomain ℚ ℚ (f n)

lemma push_one (f : (n : ℕ) → Simplex n E → Simplex n E) {n : ℕ} (s : Simplex n E) :
    push f n (Finsupp.single s 1) = Finsupp.single (f n s) 1 := Finsupp.mapDomain_single

lemma sweep_one (H : Motion E) {n : ℕ} (s : Simplex n E) :
    sweep H n (Finsupp.single s 1) = prism (H n s) := by
  rw [sweep,Finsupp.linearCombination_single,one_smul]

/-- The family only needs face compatibility on the chosen simplices.
The endpoint at time zero is the input. -/
lemma sweep_bound (G : (n : ℕ) → Simplex n E → Prop)
    (H : Motion E) (f : (n : ℕ) → Simplex n E → Simplex n E)
    (start : ∀ n s, G n s → slice (H n s) 0 = s)
    (finish : ∀ n s, G n s → slice (H n s) 1 = f n s)
    (nat : ∀ n s, G (n+1) s → ∀ i x r,
      H (n+1) s (_root_.stdSimplex.map (Fin.succAbove i) x,r) =
        H n (simplexFace s i) (x,r))
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    edge j (sweep H j c) = c - push f j c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (sweep H 0)) (LinearMap.id - push f 0) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,sweep_one,push_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      start _ _ (good _ hs),finish _ _ (good _ hs)]
  | succ j =>
    have h : edge (j+1) (sweep H (j+1) c) =
        (c - push f (j+1) c) - sweep H j (edge j c) := by
      refine agree ((edge (j+1)).comp (sweep H (j+1)))
        ((LinearMap.id - push f (j+1)) - (sweep H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.id_apply,LinearMap.comp_apply,sweep_one,push_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,start _ _ (good _ hs),
        finish _ _ (good _ hs),boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,sweep_one]
      exact congrArg (fun z : Chain (j+1) E => (-1:ℤ)^i.val • z)
        (prism_face _ _ i (nat j s (good s hs) i))
    change edge j c = 0 at hc
    rw [h,hc,map_zero,sub_zero]

lemma sweep_inside {X : Set E} (H : Motion E) {j : ℕ} {c : Chain j E}
    (inside : ∀ s, c s ≠ 0 → ∀ x, H j s x ∈ X) : ChainIn X (sweep H j c) := by
  refine carry (sweep H j) c (fun s : Simplex (j+1) E => ∀ x, s x ∈ X) ?_
  intro s hs
  rw [sweep_one]
  exact prism_inside (inside s hs)

lemma moved_cycle {j : ℕ} {a c : Chain j E} {b : Chain (j+1) E}
    (hc : IsCycle c) (h : edge j b = c - a) : IsCycle a := by
  cases j with
  | zero => trivial
  | succ j =>
    have e := edge_square j b
    change edge j c = 0 at hc
    change edge j a = 0
    rw [h,map_sub,hc,zero_sub,neg_eq_zero] at e
    exact e

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def segment {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E)
    (p : BarySimplex n × BarySimplex 1) := s p.1 + p.2.val 1 • (q p.1 - s p.1)

lemma segment_cont {n : ℕ} (s : Simplex n E) {q : BarySimplex n → E} (hq : Continuous q) :
    Continuous (segment s q) := by
  have a : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  have b := s.continuous.comp (continuous_fst (Y := BarySimplex 1))
  exact b.add (a.smul ((hq.comp continuous_fst).sub b))

lemma segment_near {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E)
    (p : BarySimplex n × BarySimplex 1) :
    dist (segment s q p) (s p.1) ≤ dist (q p.1) (s p.1) := by
  rw [segment,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (p.2.property.1 _),dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (_root_.stdSimplex.le_one _ _)

lemma segment_zero {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E) (x : BarySimplex n) :
    segment s q (x,_root_.stdSimplex.vertex 0) = s x := by
  simp [segment]

lemma segment_one {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E) (x : BarySimplex n) :
    segment s q (x,_root_.stdSimplex.vertex 1) = q x := by
  simp [segment]

/-- A face-compatible change of the parameterized simplex that stays
near its input can be followed by a local retraction. -/
lemma close_push {X U : Set E} {R : E → E} (cont : ContinuousOn R U)
    (hit : Set.MapsTo R U X) (fix : ∀ x ∈ X, R x = x)
    {ρ : ℝ} (tube : Metric.thickening ρ X ⊆ U)
    (G : (n : ℕ) → Simplex n E → Prop)
    (q : (n : ℕ) → Simplex n E → BarySimplex n → E)
    (f : (n : ℕ) → Simplex n E → Simplex n E)
    (inside : ∀ n s, G n s → ∀ x, s x ∈ X)
    (cq : ∀ n s, G n s → Continuous (q n s))
    (near : ∀ n s, G n s → ∀ x, dist (q n s x) (s x) < ρ)
    (faces : ∀ n s, G (n+1) s → ∀ i, G n (simplexFace s i) ∧
      ∀ x, q (n+1) s (_root_.stdSimplex.map i.succAbove x) = q n (simplexFace s i) x)
    (last : ∀ n s, G n s → ∀ x, R (q n s x) = f n s x)
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    ∃ b, ChainIn X b ∧ edge j b = c - push f j c := by
  classical
  have ok (n s) (h : G n s) (p) : segment s (q n s) p ∈ U :=
    tube (Metric.mem_thickening_iff.mpr ⟨_,inside n s h p.1,
      (segment_near s (q n s) p).trans_lt (near n s h p.1)⟩)
  let H : Motion E := fun n s =>
    if h : G n s then ⟨R ∘ segment s (q n s),
      cont.comp_continuous (segment_cont s (cq n s h)) (ok n s h)⟩
    else ⟨fun p => s p.1,s.continuous.comp continuous_fst⟩
  have run (n s) (h : G n s) (p) : H n s p = R (segment s (q n s) p) := by
    simp only [H,dif_pos h,ContinuousMap.coe_mk,Function.comp_apply]
  refine ⟨sweep H j c,sweep_inside H ?_,sweep_bound G H f ?_ ?_ ?_ c hc good⟩
  · intro s hs p
    rw [run _ _ (good s hs)]
    exact hit (ok j s (good s hs) p)
  · intro n s h
    apply ContinuousMap.ext
    intro x
    change H n s (x,_root_.stdSimplex.vertex 0) = s x
    rw [run _ _ h,segment_zero,fix _ (inside n s h x)]
  · intro n s h
    apply ContinuousMap.ext
    intro x
    change H n s (x,_root_.stdSimplex.vertex 1) = f n s x
    rw [run _ _ h,segment_one,last n s h]
  · intro n s h i x r
    obtain ⟨hi,e⟩ := faces n s h i
    rw [run _ _ h,run _ _ hi]
    simp only [segment,e]
    rfl

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open TameCurve Set Filter
open scoped Topology

/-- The same ambient open set works for every degree. On it each
cycle of X is homologous in X to a cycle carried by T. -/
lemma near_move {X T : Set E} (hx : IsCompact X) (tx : T ⊆ X)
    (rx : NeighbourhoodRetract X) (rt : NeighbourhoodRetract T) :
    ∃ V, IsOpen V ∧ T ⊆ V ∧ ∀ (j : ℕ) (c : Chain j E), ChainIn (X ∩ V) c → IsCycle c →
      ∃ a : Chain j E, ChainIn T a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ edge j b = c - a := by
  classical
  obtain ⟨U,R,op,xU,rc,rh,rf⟩ := rx
  obtain ⟨D,P,od,td,pc,ph,pf⟩ := rt
  obtain ⟨ρ,pos,tube⟩ := hx.exists_thickening_subset_open op xU
  let V := interior {x | x ∈ D ∧ dist (P x) x < ρ}
  have start : T ⊆ V := by
    intro x hx'
    apply mem_interior_iff_mem_nhds.mpr
    have csr := pc.continuousAt (od.mem_nhds (td hx'))
    have f : ContinuousAt (fun y => dist (P y) y) x := csr.dist continuousAt_id
    have d : dist (P x) x < ρ := by rw [pf x hx',dist_self]; exact pos
    exact inter_mem (od.mem_nhds (td hx')) (f.eventually (gt_mem_nhds d))
  let G := fun n (s : Simplex n E) => ∀ t, s t ∈ X ∩ V
  have good (n s) (h : G n s) (t) : s t ∈ D ∧ dist (P (s t)) (s t) < ρ :=
    show s t ∈ {x | x ∈ D ∧ dist (P x) x < ρ} from interior_subset (h t).2
  have cP (n s) (h : G n s) : Continuous (P ∘ s) :=
    pc.comp_continuous s.continuous (fun t => (good _ _ h t).1)
  let f : (n : ℕ) → Simplex n E → Simplex n E := fun n s =>
    if h : G n s then ⟨P ∘ s,cP n s h⟩ else s
  have e (n s) (h : G n s) (t) : f n s t = P (s t) := by
    simp only [f,dif_pos h,ContinuousMap.coe_mk,Function.comp_apply]
  refine ⟨V,isOpen_interior,start,?_⟩
  intro j c hc cyc
  obtain ⟨b,hb,eq⟩ := close_push rc rh rf tube G
    (fun _ s => P ∘ s) f
    (fun _ _ h t => (h t).1) cP (fun n s h t => (good _ _ h t).2)
    (fun n s h i => ⟨fun t => h (_root_.stdSimplex.map i.succAbove t),fun _ => rfl⟩)
    (fun n s h t => (rf _ (tx (ph (good _ _ h t).1))).trans (e _ _ h t).symm)
    c cyc hc
  refine ⟨push f j c,?_,moved_cycle cyc eq,b,hb,eq⟩
  refine carry (push f j) c (fun s : Simplex j E => ∀ t, s t ∈ T) ?_
  intro s hs
  rw [push_one]
  apply on_single (fun s : Simplex j E => ∀ t, s t ∈ T)
  intro t
  rw [e _ _ (hc s hs)]
  exact ph (good _ _ (hc s hs) t).1

theorem projective_near {n : ℕ} {X T : Set (HSpace n)} (hx : ProjAlg n X)
    (tx : T ⊆ X) (ht : ProjAlg n T) :
    ∃ V, IsOpen V ∧ T ⊆ V ∧ ∀ (j : ℕ) (c : Chain j (HSpace n)),
      ChainIn (X ∩ V) c → IsCycle c →
      ∃ a : Chain j (HSpace n), ChainIn T a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ edge j b = c - a :=
  near_move (PairCompact.projective_compact hx) tx (projective_retract hx) (projective_retract ht)

end
end WordPrism

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1

open SmallChainsProof SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SmallChains
open scoped Function

lemma new_pieces {M : Type} [TopologicalSpace M] {j : ℕ} (a : Chain j M)
    (ha : IsCycle a) (N : ℕ) :
    (∀ s, ((subdivision j)^[N]) a s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r) ∧
    ∃ b, boundary j b = a - ((subdivision j)^[N]) a ∧
      ∀ s, b s ≠ 0 → ∃ r, a r ≠ 0 ∧ range s ⊆ range r := by
  induction N with
  | zero =>
    exact ⟨fun s hs => ⟨s,hs,Subset.rfl⟩,0,by simp,fun s e => (e rfl).elim⟩
  | succ N ih =>
    obtain ⟨hold,b,hb,hb'⟩ := ih
    let d := ((subdivision j)^[N]) a
    have zd : IsCycle d := iterate_cycle N a ha
    rw [Function.iterate_succ_apply']
    refine ⟨?_,b + correction j d,?_,?_⟩
    · intro s hs
      obtain ⟨v,hv,sub⟩ := subdivision_ranges d s hs
      obtain ⟨r,hr,sub'⟩ := hold v (Finsupp.mem_support_iff.mp hv)
      exact ⟨r,hr,sub.trans sub'⟩
    · rw [map_add,hb,boundary_correction_cycle d zd]
      change a - d + (d - subdivision j d) = a - subdivision j d
      abel
    · intro s hs
      by_cases ne : b s ≠ 0
      · exact hb' s ne
      rw [Finsupp.add_apply,not_ne_iff.mp ne,zero_add] at hs
      obtain ⟨v,hv,sub⟩ := correction_ranges d s hs
      obtain ⟨r,hr,sub'⟩ := hold v (Finsupp.mem_support_iff.mp hv)
      exact ⟨r,hr,sub.trans sub'⟩

theorem localize_pieces : H3 := by
  intro n d X hX T sub alg M _ P j a ha za
  obtain ⟨V,op,inV,move⟩ := WordPrism.projective_near hX.1 sub alg
  have closed := (TameCurve.PairCompact.projective_compact alg).isClosed
  let O : Bool → Set M := fun i => if i then P ⁻¹' V else P ⁻¹' Tᶜ
  have opened (i) : IsOpen (O i) := by
    cases i
    · exact closed.isOpen_compl.preimage P.continuous
    · exact op.preimage P.continuous
  have covered (s : Simplex j M) (_ : s ∈ a.support) (x : BarySimplex j) :
      ∃ i, s x ∈ O i := by
    by_cases h : P (s x) ∈ T
    · exact ⟨true,inV h⟩
    · exact ⟨false,h⟩
  obtain ⟨N,hn⟩ := eventually_subordinate a O opened covered
  obtain ⟨piece,b,bd,bc⟩ := new_pieces a za N
  refine ⟨_,b,iterate_cycle N a za,bd,piece,bc,?_⟩
  intro m w hw zw
  refine move m w ?_ zw
  intro r hr x
  obtain ⟨s,hs,⟨v,hv⟩,y,e⟩ := hw r hr x
  rw [← e]
  refine ⟨iterate_inside N a ha s hs y,?_⟩
  obtain ⟨i,hi⟩ := (mem_small O _).mp (hn N le_rfl) s (Finsupp.mem_support_iff.mpr hs)
  cases i
  · exact ((show P (s v) ∉ T from hi v) hv).elim
  · exact hi y

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1

theorem omaChildProof2 : OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.H3 := by
  exact OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.localize_pieces

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R2.H4 :=
  OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
