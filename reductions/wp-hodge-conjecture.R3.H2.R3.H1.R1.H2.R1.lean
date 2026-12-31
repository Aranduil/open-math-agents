import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1

-- Reduction wp-hodge-conjecture.R3.H2.R3.H1.R1.H2.R1 of step wp-hodge-conjecture.R3.H2.R3.H1.R1.H2
-- Credit: @William7743

/-!
# From one hypersurface to arbitrary projective supports

This is conditional. The principal resolution input H1 remains open here.
It asks about a single homogeneous equation with proper zero locus.
The input only specifies coordinate planes covering the inverse image
in local charts. In particular, it gives no compatibility with a chosen
factorization of the equation. It gives smooth sheets meeting in smooth
strata, with at most the dimension many sheets through each point.

H2 is finite separation on products of affine cones. Finitely many
hypersurfaces through Z suffice so that any tuple of at most the
ambient variety's dimension many points outside Z is missed by a
single member. For a fixed tuple take a suitable combination, then
apply noetherianity to products of evaluations over all tuple slots.

H3 is local analytic splitting. A factor vanishing at a point has a
whole sheet through the point on which it vanishes identically. One can
use a complex line in the all-ones direction, the maximum principle
for reciprocals, a finite open cover argument and analytic continuation.

Apply H1 to the product from H2. For each point over Z, suppose every
incident sheet had some point lying over the complement of Z. Pick one
such point per sheet, pad the tuple, and use H2 to miss all their images.
The resulting factor vanishes at the original point. H3 then forces it
to vanish identically on one incident sheet, a contradiction. The selected
sheets give the exact inverse image, including when Z is empty.

Building on @Hennyrick's statement, @zxcipo753's dual reduction and the
divisorial approach in #327251 and #401449 by @William7743. The finite union
argument uses @zxcipo753's construction as recorded in #400019. Apache-2.0.
-/


noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H2_R1
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators

/-- Embedded resolution for one homogeneous equation. -/
def H1 : Prop :=
  let regular := fun n N (T : Set (HSpace n)) (F : C(HSpace n,HSpace N)) =>
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ T →
      ∃ (e : ℕ) (P : Fin (N+1) → MvPolynomial (Fin (n+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (n+1) → ℂ, w ≠ 0 → projPt w ∈ T →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  ∀ s N Y, SmoothProj N (s+1) Y →
    ∀ (p : MvPolynomial (Fin (N+1)) ℂ) (e : ℕ), p.IsHomogeneous e →
      (∃ a : Fin (N+1) → ℂ, a ≠ 0 ∧ projPt a ∈ Y ∧ MvPolynomial.eval a p ≠ 0) →
    ∃ (n : ℕ) (T : Set (HSpace n)) (F : C(HSpace n,HSpace N)),
      SmoothProj n (s+1) T ∧ MapsTo F T Y ∧ regular n N T F ∧
      (∃ (x : HSpace N) (U : Set (HSpace N)), x ∈ Y ∧ IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ Y ∩ U, ∃! t, t ∈ T ∧ F t = y) ∧
      ∃ (r : ℕ) (D : Fin r → Set (HSpace n)),
        (∀ i, D i ⊆ T) ∧ (∀ i, SmoothProj n s (D i)) ∧
        (∀ t ∈ T, Fintype.card {i // t ∈ D i} ≤ s+1) ∧
        (∀ t ∈ T,
          ∃ (U : Set (HChartSpace (s+1))) (V : Set (HSpace n))
            (g : HChartSpace (s+1) → (Fin (n+1) → ℂ))
            (h : HSpace n → HChartSpace (s+1)) (a : HChartSpace (s+1))
            (I : Finset (Fin (s+1))),
            HolLiftInto T U g ∧ IsOpen V ∧ a ∈ U ∧ projPt (g a) = t ∧
            (fun u => projPt (g u)) '' U = T ∩ V ∧
            ContinuousOn h (T ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
            (∀ u ∈ U, (∀ w : Fin (N+1) → ℂ, w ≠ 0 → projPt w = F (projPt (g u)) →
              MvPolynomial.eval w p = 0) → ∃ j ∈ I, u j = a j) ∧
            ∀ j ∈ I, ∃ i, ∀ u ∈ U, projPt (g u) ∈ D i ↔ u j = a j) ∧
        ∀ k : ℕ, ∀ t : Fin (k+1) → Fin r,
          ∃ (m : ℕ) (A : Fin m → Set (HSpace n)), (⋂ i, D (t i)) = ⋃ i, A i ∧
            (∀ i, ∃ e, SmoothProj n e (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j)


/-- Simultaneous separation of bounded tuples of outside points. -/
def H2 : Prop :=
  ∀ (N s : ℕ) (Y Z : Set (HSpace N)), SmoothProj N (s+1) Y →
    Z ⊆ Y → SmallSupport N s Z →
    ∃ a : Fin (N+1) → ℂ, a ≠ 0 ∧ projPt a ∈ Y ∧ projPt a ∉ Z ∧
    ∃ B : Finset (MvPolynomial (Fin (N+1)) ℂ),
      (∀ f ∈ B, ((∃ e : ℕ, 0 < e ∧ f.IsHomogeneous e) ∧
        (∀ v : Fin (N+1) → ℂ, v ≠ 0 → projPt v ∈ Z → MvPolynomial.eval v f = 0)) ∧
          MvPolynomial.eval a f ≠ 0) ∧
      ∀ v : Fin (s+1) → (Fin (N+1) → ℂ), (∀ i, v i ≠ 0 ∧ projPt (v i) ∉ Z) →
        ∃ f ∈ B, ∀ i, MvPolynomial.eval (v i) f ≠ 0

/-- Extracting one sheet for a specific factor from a coordinate cover. -/
def H3 : Prop :=
  let regular := fun n N (T : Set (HSpace n)) (F : C(HSpace n,HSpace N)) =>
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ T →
      ∃ (e : ℕ) (P : Fin (N+1) → MvPolynomial (Fin (n+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (n+1) → ℂ, w ≠ 0 → projPt w ∈ T →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  ∀ (n N r s : ℕ) (T : Set (HSpace n)) (D : Fin r → Set (HSpace n))
    (F : C(HSpace n,HSpace N)), (∀ i, D i ⊆ T) →
    (∀ i, SmoothProj n s (D i)) → regular n N T F →
    let zero := fun (p : MvPolynomial (Fin (N+1)) ℂ) (t : HSpace n) =>
      ∀ v : Fin (N+1) → ℂ, v ≠ 0 → projPt v = F t → MvPolynomial.eval v p = 0
    ∀ (p q : MvPolynomial (Fin (N+1)) ℂ) (e : ℕ) (t : HSpace n),
      q.IsHomogeneous e → (∀ x, zero q x → zero p x) → zero q t →
      (∃ (U : Set (HChartSpace (s+1))) (V : Set (HSpace n))
            (g : HChartSpace (s+1) → (Fin (n+1) → ℂ))
            (h : HSpace n → HChartSpace (s+1)) (a : HChartSpace (s+1))
            (I : Finset (Fin (s+1))),
            HolLiftInto T U g ∧ IsOpen V ∧ a ∈ U ∧ projPt (g a) = t ∧
            (fun u => projPt (g u)) '' U = T ∩ V ∧
            ContinuousOn h (T ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
            (∀ u ∈ U, (∀ w : Fin (N+1) → ℂ, w ≠ 0 → projPt w = F (projPt (g u)) →
              MvPolynomial.eval w p = 0) → ∃ j ∈ I, u j = a j) ∧
            ∀ j ∈ I, ∃ i, ∀ u ∈ U, projPt (g u) ∈ D i ↔ u j = a j) →
      ∃ i, t ∈ D i ∧ ∀ x ∈ D i, zero q x

variable {n s N : ℕ}
/-- Projective union argument from @zxcipo753, common_projection, R3. -/
lemma alg_union {Y Z : Set (HSpace n)} (hy : ProjAlg n Y) (hz : ProjAlg n Z) :
    ProjAlg n (Y ∪ Z) := by
  · obtain ⟨A, hA, a⟩ := hy
    obtain ⟨B, hB, b⟩ := hz
    refine ⟨Set.image2 (· * ·) A B, ?_, ?_⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      obtain ⟨i, hi⟩ := hA u hu
      obtain ⟨j, hj⟩ := hB v hv
      exact ⟨i+j, hi.mul hj⟩
    intro x
    rw [Set.mem_union, a, b]
    constructor
    · rintro (⟨z, hn, e, h⟩ | ⟨z, hn, e, h⟩)
      · refine ⟨z, hn, e, ?_⟩
        rintro _ ⟨u, hu, v, _, rfl⟩
        rw [map_mul, h u hu, zero_mul]
      · refine ⟨z, hn, e, ?_⟩
        rintro _ ⟨u, _, v, hv, rfl⟩
        rw [map_mul, h v hv, mul_zero]
    · rintro ⟨z, hn, e, h⟩
      by_cases ha : ∀ u ∈ A, MvPolynomial.eval z u = 0
      · exact .inl ⟨z, hn, e, ha⟩
      push Not at ha
      obtain ⟨u, hu, hne⟩ := ha
      refine .inr ⟨z, hn, e, fun v hv => ?_⟩
      have hprod := h (u*v) ⟨u, hu, v, hv, rfl⟩
      rw [map_mul] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left hne


lemma finite_alg {r : ℕ} (D : Fin r → Set (HSpace n)) (h : ∀ i, ProjAlg n (D i)) :
    ProjAlg n (⋃ i, D i) := by
  have a (A : Finset (Fin r)) : ProjAlg n (⋃ i ∈ A, D i) := by
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
      refine ⟨{1},?_,?_⟩
      · intro f hf
        obtain rfl := Set.mem_singleton_iff.mp hf
        exact ⟨0,MvPolynomial.isHomogeneous_one _ _⟩
      intro x
      simp
    | @insert i A _ ih =>
      rw [Finset.set_biUnion_insert]
      exact alg_union (h i) ih
  simpa using a Finset.univ

lemma representative {Y : Set (HSpace N)} (h : ProjAlg N Y) {y : HSpace N} (m : y ∈ Y) :
    ∃ z : (Fin (N+1) → ℂ), z ≠ 0 ∧ projPt z = y := by
  obtain ⟨_,_,e⟩ := h
  obtain ⟨z,hz,ez,_⟩ := (e y).mp m
  exact ⟨z,hz,ez⟩


lemma product_hom (B : Finset (MvPolynomial (Fin (N+1)) ℂ))
    (h : ∀ f ∈ B, ∃ e : ℕ, 0 < e ∧ f.IsHomogeneous e) :
    ∃ k, (∏ f ∈ B, f).IsHomogeneous k := by
  induction B using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨0,MvPolynomial.isHomogeneous_one _ _⟩
  | @insert i A n ih =>
    obtain ⟨d,_,a⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨e,b⟩ := ih (fun f v => h f (Finset.mem_insert_of_mem v))
    rw [Finset.prod_insert n]
    exact ⟨d+e,a.mul b⟩


set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1.H2 := by
  intro resolve separate extract
  intro s N Y sy Z sub sz
  obtain ⟨a,ha,ma,oa,B,hB,pick⟩ := separate N s Y Z sy sub sz
  let p := ∏ f ∈ B, f
  obtain ⟨k,hk⟩ := product_hom B (fun f h => (hB f h).1.1)
  have ne : MvPolynomial.eval a p ≠ 0 := by
    unfold p
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun f h => (hB f h).2)
  obtain ⟨n,T,F,st,into,reg,one,r,D,inc,sd,bound,ax,cross⟩ :=
    resolve s N Y sy p k hk ⟨a,ha,ma,ne⟩
  have through (t) (mt : t ∈ T) (f) (hf : f ∈ B) (v : Fin (N+1) → ℂ)
      (nv : v ≠ 0) (ev : projPt v = F t) (zv : MvPolynomial.eval v f = 0) :
      ∃ i, t ∈ D i ∧ ∀ x ∈ D i, ∀ w : Fin (N+1) → ℂ,
        w ≠ 0 → projPt w = F x → MvPolynomial.eval w f = 0 := by
    obtain ⟨e,_,h⟩ := (hB f hf).1.1
    refine extract n N r s T D F inc sd reg p f e t h ?_ ?_ (ax t mt)
    · intro x z w nw eq
      unfold p
      rw [map_prod]
      exact Finset.prod_eq_zero hf (z _ nw eq)
    · intro w nw eq
      obtain ⟨c,_,b⟩ :=
        (OMA.R_wp_hodge_conjecture_R3_H2_R3.ProjectiveImages.projPt_eq_iff nw nv).mp
          (eq.trans ev.symm)
      rw [show w = c • v from funext b,
        OMA.R_wp_hodge_conjecture_R3_H2_R3.ProjectiveImages.eval_smul h,zv,mul_zero]
  let J := {i // D i ⊆ F ⁻¹' Z}
  let e := (Fintype.equivFin J).symm
  let A := fun i => D (e i).val
  have eq : T ∩ F ⁻¹' Z = ⋃ i, A i := by
    ext t
    constructor
    · intro ht
      have found : ∃ i, D i ⊆ F ⁻¹' Z ∧ t ∈ D i := by
        by_contra! no
        let I := {i // t ∈ D i}
        have o (i : I) : ∃ x ∈ D i.val, F x ∉ Z := by
          by_contra! h
          exact no i.val (fun x m => h x m) i.property
        choose x mx nx using o
        have yx (i : I) : F (x i) ∈ Y := into (inc i.val (mx i))
        choose v nv ev using fun i => representative sy.1 (yx i)
        let Out := {w : (Fin (N+1) → ℂ) // w ≠ 0 ∧ projPt w ∉ Z}
        let W := fun i : I => (⟨v i,nv i,by rw [ev i];exact nx i⟩ : Out)
        have le : Fintype.card I ≤ Fintype.card (Fin (s+1)) := by
          rw [Fintype.card_fin]
          exact bound t ht.1
        obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le le
        let defaultW : Fin (s+1) → Out := fun _ => ⟨a,ha,oa⟩
        let P := Function.extend u W defaultW
        have wp (i : I) : P (u i) = W i := u.injective.extend_apply W defaultW i
        obtain ⟨f,hf,k⟩ := pick (fun i => (P i).val) (fun i => (P i).property)
        obtain ⟨w,nw,ew⟩ := representative sy.1 (into ht.1)
        have val := (hB f hf).1.2 w nw (ew.symm ▸ (show F t ∈ Z from ht.2))
        obtain ⟨i,mi,hit⟩ := through t ht.1 f hf w nw ew val
        let j : I := ⟨i,mi⟩
        have avoid := k (u j)
        rw [wp j] at avoid
        exact avoid (hit (x j) (mx j) (v j) (nv j) (ev j))
      obtain ⟨i,ki,ti⟩ := found
      obtain ⟨j,h⟩ := e.surjective (⟨i,ki⟩ : J)
      exact mem_iUnion.mpr ⟨j,by rw [show A j = D (e j).val by rfl,h];exact ti⟩
    · intro m
      obtain ⟨i,h⟩ := mem_iUnion.mp m
      exact ⟨inc _ h,(e i).property h⟩
  have sm (i) : SmoothProj n s (A i) := sd _
  exact ⟨n,T,F,st,into,reg,one,eq.symm ▸ finite_alg A (fun i => (sm i).1),
    _,A,eq,sm,fun k f => cross k (fun i => (e (f i)).val)⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H2_R1
end
