import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1

-- Credit: @drdedge
/-!
# Uniform spreading from scalar detection on the incidence variety

Conditional reduction of the spreading step of @William7743 (#400187).
The statement is by @Hennyrick. Earlier reductions are by @zxcipo753,
@Falcury and @William7743.

H1 is the outstanding geometric input. Choose one nonzero top class on
the dual projective space. For a very general section it suffices to find
a supported correspondence giving a nonzero scalar whenever the test
functional sees the section support. No magnitude, prescribed cycle,
or uniformity of the correspondence in the test functional is needed.

H2 is uniqueness up to scale of the top class of projective space.
H3 is invariance of the ordered cap under change of cocycle by a
functional vanishing on cycles. H4 asks only for ordinary finiteness
of the image of cycles in the ambient rational homology.

The proof first separates in the ambient quotient, then uses compactness
of a finitely generated submodule in the lattice of submodules. The
directed system here uses actual algebraic unions, so one support works
for all cycles. Finally rescale the lifting chain for a new top cocycle.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Submodule Module
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ n p X, SmoothProj n (2*p+1) X → ∀ N (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1)),
  let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
  let I := {u : HSpace N | ∃ a b : Fin (n+1) → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ projPt a ∈ X ∧
    (∑ i, b i * a i) = 0 ∧ ∀ i j, u (i,j) = projPt a ((e i).1,(e j).1) * projPt b ((e i).2,(e j).2)}
  let f : C(HSpace N,HSpace n) := ⟨fun x a => ∑ j, x (e.symm (a.1,j),e.symm (a.2,j)),by fun_prop⟩
  let g : C(HSpace N,HSpace n) := ⟨fun x b => ∑ i, x (e.symm (i,b.1),e.symm (i,b.2)),by fun_prop⟩
  let d := 2*(p+n)
  let face := fun j (h : Fin (j+1) → Fin (d+1)) =>
    (⟨_root_.stdSimplex.map h,_root_.stdSimplex.continuous_map h⟩ : C(BarySimplex j,BarySimplex d))
  let a := face (2*n) (fun i => ⟨i.val,by omega⟩)
  let b := face (2*p) (fun i => ⟨2*n+i.val,by omega⟩)
  let R := fun q : Dual ℚ (Chain (2*n) (HSpace n)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex d (HSpace N) =>
      Finsupp.single (f.comp (s.comp b)) (q (Finsupp.single (g.comp (s.comp a)) 1)))
  let H := fun l : Fin (n+1) → ℂ => {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ (∑ i,l i*z i) = 0}
  ∃ q : Dual ℚ (Chain (2*n) (HSpace n)), (∀ b, ChainIn P b → q (boundary (2*n) b) = 0) ∧
    (¬∀ c, ChainIn P c → IsCycle c → q c = 0) ∧
    ∃ D, Dense D ∧ ∀ l ∈ D, ∀ Z ⊆ X ∩ H l, SmallSupport n p Z →
    ∀ L : Dual ℚ (Chain (2*p) (HSpace n)), (∀ t, ChainIn X t → L (boundary (2*p) t) = 0) →
    (∃ c, ChainIn Z c ∧ IsCycle c ∧ L c ≠ 0) →
    ∃ W ⊆ I, SmallSupport N (p+n) W ∧ ∃ w, ChainIn W w ∧ IsCycle w ∧ L (R q w) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
  let top := fun q : Dual ℚ (Chain (2*n) (HSpace n)) =>
    (∀ b, ChainIn P b → q (boundary (2*n) b) = 0) ∧
    ¬∀ c, ChainIn P c → IsCycle c → q c = 0
  ∀ q r, top q → top r → ∃ a : ℚ, a ≠ 0 ∧
    ∀ c, ChainIn P c → IsCycle c → q c = a * r c

def H3 : Prop :=
  ∀ n p X, SmoothProj n (2*p+1) X → ∀ N (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1)),
  let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
  let I := {u : HSpace N | ∃ a b : Fin (n+1) → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ projPt a ∈ X ∧
    (∑ i, b i * a i) = 0 ∧ ∀ i j, u (i,j) = projPt a ((e i).1,(e j).1) * projPt b ((e i).2,(e j).2)}
  let f : C(HSpace N,HSpace n) := ⟨fun x a => ∑ j, x (e.symm (a.1,j),e.symm (a.2,j)),by fun_prop⟩
  let g : C(HSpace N,HSpace n) := ⟨fun x b => ∑ i, x (e.symm (i,b.1),e.symm (i,b.2)),by fun_prop⟩
  let d := 2*(p+n)
  let face := fun j (h : Fin (j+1) → Fin (d+1)) =>
    (⟨_root_.stdSimplex.map h,_root_.stdSimplex.continuous_map h⟩ : C(BarySimplex j,BarySimplex d))
  let a := face (2*n) (fun i => ⟨i.val,by omega⟩)
  let b := face (2*p) (fun i => ⟨2*n+i.val,by omega⟩)
  let R := fun q : Dual ℚ (Chain (2*n) (HSpace n)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex d (HSpace N) =>
      Finsupp.single (f.comp (s.comp b)) (q (Finsupp.single (g.comp (s.comp a)) 1)))
  ∀ q r : Dual ℚ (Chain (2*n) (HSpace n)), (∀ c, ChainIn P c → IsCycle c → q c = r c) →
    ∀ w, ChainIn I w → IsCycle w →
      ∃ t, ChainIn X t ∧ boundary (2*p) t = R q w - R r w

def H4 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ j : ℕ, ∀ Z ⊆ X,
    ∀ B : Submodule ℚ (Chain j (HSpace n)),
    (∀ c, c ∈ B ↔ ∃ t, ChainIn X t ∧ boundary j t = c) →
    ((span ℚ {c : Chain j (HSpace n) | ChainIn Z c ∧ IsCycle c}).map B.mkQ).FG

-- Adapted from @vavo's proof of wp-hodge-conjecture.R3.H1 on main.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H1.lean
namespace SupportCertificate
open MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J]


private lemma full_degree (D : Ideal (MvPolynomial I ℂ))
    (h : ∀ z ∈ zeroLocus ℂ D, z = 0) :
    ∃ d : ℕ, ∀ p ∈ homogeneousSubmodule I ℂ d, p ∈ D := by
  classical
  let A : Ideal (MvPolynomial I ℂ) := Ideal.span (Set.range X)
  have ha : A ≤ D.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    simp [h z hz]
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ha (isNoetherian_def.mp inferInstance A)
  refine ⟨d, fun p hp => hd ?_⟩
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X] at hp
  have aux (n : ℕ) : (Submodule.span ℂ (Set.range (X : I → MvPolynomial I ℂ))) ^ n ≤
      (A ^ n).restrictScalars ℂ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      apply Submodule.mul_le.mpr
      intro a ha b hb
      have inc : Submodule.span ℂ (Set.range (X : I → MvPolynomial I ℂ)) ≤ A.restrictScalars ℂ :=
        Submodule.span_le.mpr (fun _ hx => Ideal.subset_span hx)
      exact Ideal.mul_mem_mul (ih ha) (inc hb)
  exact aux d hp

private lemma deform (E : Set (MvPolynomial I ℂ)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (d : ℕ) (L₀ : J × I → ℂ) (b : homogeneousSubmodule I ℂ d)
    (hb : b.val ∈ Ideal.span E ⊔ Ideal.span (Set.range ((fun j : J => ∑ i : I, C (L₀ (j,i)) * X i)))) :
    ∃ (a : homogeneousSubmodule I ℂ d) (v : J × I → homogeneousSubmodule I ℂ d),
      a + ∑ t, L₀ t • v t = b ∧
      ∀ L : J × I → ℂ, (a + ∑ t, L t • v t).val ∈
        Ideal.span E ⊔ Ideal.span (Set.range ((fun j : J => ∑ i : I, C (L (j,i)) * X i))) := by
  classical
  obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  let proj : MvPolynomial I ℂ →ₗ[ℂ] homogeneousSubmodule I ℂ d :=
    (homogeneousComponent d).codRestrict _ (fun p => homogeneousComponent_mem _ _)
  let v := fun t : J × I => proj (c t.1 * X t.2)
  have rep (L : J × I → ℂ) : proj u + ∑ t, L t • v t =
      proj (u + ∑ j, c j * (fun j : J => ∑ i : I, C (L (j,i)) * X i) j) := by
    rw [map_add, map_sum, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change L (j,i) • proj (c j * X i) = _
    rw [← map_smul, smul_eq_C_mul]
    congr 1
    ring
  refine ⟨proj u,v,?_,?_⟩
  · rw [rep,eq]
    exact Subtype.ext (homogeneousComponent_eq_self b.property)
  intro L
  rw [rep]
  let : GradedAlgebra (homogeneousSubmodule I ℂ) := MvPolynomial.gradedAlgebra
  have hi : (Ideal.span E ⊔ Ideal.span (Set.range ((fun j : J => ∑ i : I, C (L (j,i)) * X i)))).IsHomogeneous
      (homogeneousSubmodule I ℂ) := by
    rw [← Ideal.span_union]
    apply Ideal.homogeneous_span
    rintro f (hf|⟨j,rfl⟩)
    · exact he f hf
    · exact ⟨1, IsHomogeneous.sum _ _ _ (fun i _ =>
        (isHomogeneous_C I (L (j,i))).mul (isHomogeneous_X ℂ i))⟩
  apply homogeneousComponent_mem_of_mem hi
  exact Submodule.mem_sup.mpr ⟨u,hu,_,Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,rfl⟩,rfl⟩

private lemma certificate (E : Set (MvPolynomial I ℂ)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (L₀ : J × I → ℂ) (h : ∀ z ∈ zeroLocus ℂ
      (Ideal.span E ⊔ Ideal.span (Set.range ((fun j : J => ∑ i : I, C (L₀ (j,i)) * X i)))), z = 0) :
    ∃ p : MvPolynomial (J × I) ℂ, p ≠ 0 ∧ ∀ L : J × I → ℂ, eval L p ≠ 0 →
      ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range ((fun j : J => ∑ i : I, C (L (j,i)) * X i)))), z = 0 := by
  classical
  obtain ⟨d,hd⟩ := full_degree _ h
  let V := homogeneousSubmodule I ℂ d
  let : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let B := Fin (Module.finrank ℂ V)
  let b := Module.finBasis ℂ V
  choose a v hav hm using fun i : B => deform E he d L₀ (b i) (hd _ (b i).property)
  let w := fun (L : J × I → ℂ) (i : B) => a i + ∑ t, L t • v i t
  let M : Matrix B B (MvPolynomial (J × I) ℂ) := Matrix.of fun i j =>
    C (b.repr (a j) i) + ∑ t, X t * C (b.repr (v j t) i)
  have det (L : J × I → ℂ) : eval L M.det = b.det (w L) := by
    rw [RingHom.map_det, Module.Basis.det_apply]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, M, w]
  refine ⟨M.det, ?_, ?_⟩
  · have heq : w L₀ = b := funext hav
    intro hh
    have h0 := det L₀
    rw [heq, b.det_self, hh, map_zero] at h0
    exact zero_ne_one h0
  intro L hL z hz
  rw [det] at hL
  have hs := (b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hL)).2
  let ev := (aeval z : MvPolynomial I ℂ →ₐ[ℂ] ℂ).toLinearMap.comp V.subtype
  have hk : Submodule.span ℂ (Set.range (w L)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_zeroLocus_iff.mp hz _ (hm i L)
  rw [hs] at hk
  funext i
  have hi : (X i : MvPolynomial I ℂ) ^ d ∈ V := by
    rw [show V = homogeneousSubmodule I ℂ d from rfl, mem_homogeneousSubmodule]
    simpa using (isHomogeneous_X ℂ i).pow d
  have hez : aeval z ((X i : MvPolynomial I ℂ)^d) = 0 :=
    hk (show (⟨_,hi⟩ : V) ∈ (⊤ : Submodule ℂ V) from trivial)
  simp only [map_pow, aeval_X] at hez
  exact eq_zero_of_pow_eq_zero hez

open OMA.S_wp_hodge_conjecture

-- Adapted from sum_mul_star_ne_zero in reductions/wp-hodge-conjecture.R1.lean.
private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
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

private lemma transfer {n : ℕ} {z w : Fin (n+1) → ℂ} (hw : w ≠ 0)
    (h : projPt w = projPt z) (l : Fin (n+1) → ℂ) (hz : ∑ i, l i * z i = 0) :
    ∑ i, l i * w i = 0 := by
  obtain ⟨r,hr⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  have e : (∑ i, l i * w i) * star (w r) / (∑ i, w i * star (w i)) =
      (∑ i, l i * z i) * star (z r) / (∑ i, z i * star (z i)) := by
    simp only [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [projPt, ← mul_div_assoc, ← mul_assoc] using
      congrArg (l i * ·) (congrFun h (i,r))
  rw [hz, zero_mul, zero_div] at e
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right
    (sum_mul_star_ne_zero hw))).resolve_right (star_ne_zero.mpr hr)

end SupportCertificate

set_option maxHeartbeats 600000 in
open SupportCertificate OMA.S_wp_hodge_conjecture MvPolynomial in
private lemma generic_projection : OMA.R_wp_hodge_conjecture_R3.H1 := by
  classical
  rintro n k Y ⟨⟨E,he,hY⟩,L₀,h₀⟩
  let L' : Fin (k+1) × Fin (n+1) → ℂ := Function.uncurry L₀
  have hc : ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range ((fun j : Fin (k+1) => ∑ i : Fin (n+1), C (L' (j,i)) * X i)))), z = 0 := by
    intro z hz
    by_contra hn
    rw [← Ideal.span_union] at hz
    have hz' := mem_zeroLocus_iff.mp hz
    have hy : projPt z ∈ Y := (hY _).mpr ⟨z,hn,rfl,fun f hf => by
      rw [← aeval_eq_eval]
      exact hz' f (Ideal.subset_span (Or.inl hf))⟩
    obtain ⟨j,hj⟩ := h₀ z hn hy
    apply hj
    have hh := hz' ((fun j : Fin (k+1) => ∑ i : Fin (n+1), C (L' (j,i)) * X i) j) (Ideal.subset_span (Or.inr (Set.mem_range_self j)))
    simpa [L',Function.uncurry] using hh
  obtain ⟨p,hp,good⟩ := certificate E he L' hc
  refine ⟨p,hp,?_⟩
  intro L hL z _ hy
  obtain ⟨w,hw,hwz,hE⟩ := (hY _).mp hy
  by_contra! hbad
  apply hw
  apply good L hL w
  rw [mem_zeroLocus_iff]
  change Ideal.span E ⊔ Ideal.span (Set.range ((fun j : Fin (k+1) => ∑ i : Fin (n+1), C (L (j,i)) * X i))) ≤ RingHom.ker (aeval w).toRingHom
  apply sup_le
  · apply Ideal.span_le.mpr
    intro f hf
    change aeval w f = 0
    rw [aeval_eq_eval]
    exact hE f hf
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change aeval w ((fun j : Fin (k+1) => ∑ i : Fin (n+1), C (L (j,i)) * X i) j) = 0
    simpa using transfer hw hwz (fun i => L (j,i)) (hbad j)

open OMA.R_wp_hodge_conjecture_R3
  (common_projection empty_small zero_in sum_in scale_in cycles_linear zero_cycle)

/-- The scalar test needs only to see a single class. The resulting support
works on every cycle of Z and is independent of the test. -/
private lemma one_support {n d N j m k : ℕ} {X Z : Set (HSpace n)}
    (sx : SmoothProj n d X) (sub : Z ⊆ X) (I : Set (HSpace N))
    (R : Chain m (HSpace N) →ₗ[ℚ] Chain j (HSpace n))
    (fin : H4)
    (hit : ∀ L : Dual ℚ (Chain j (HSpace n)), (∀ t, ChainIn X t → L (boundary j t) = 0) →
      (∃ c, ChainIn Z c ∧ IsCycle c ∧ L c ≠ 0) →
      ∃ W ⊆ I, SmallSupport N k W ∧ ∃ w, ChainIn W w ∧ IsCycle w ∧ L (R w) ≠ 0) :
    ∃ W ⊆ I, SmallSupport N k W ∧ ∀ c : Chain j (HSpace n), ChainIn Z c → IsCycle c →
      ∃ w, ChainIn W w ∧ IsCycle w ∧ ∃ t, ChainIn X t ∧ boundary j t = c - R w := by
  let B : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {c | ∃ t, ChainIn X t ∧ boundary j t = c}
      zero_mem' := ⟨0,zero_in _ _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        exact ⟨a+b,sum_in ha hb (Subset.refl _) (Subset.refl _),map_add _ _ _⟩
      smul_mem' := by
        rintro r _ ⟨a,ha,rfl⟩
        exact ⟨r • a,scale_in ha r,map_smul _ _ _⟩ }
  let F := {W : Set (HSpace N) // W ⊆ I ∧ SmallSupport N k W}
  let C : F → Submodule ℚ (Chain m (HSpace N)) := fun W =>
    { carrier := {w | ChainIn W.val w ∧ IsCycle w}
      zero_mem' := ⟨zero_in _ _,zero_cycle _⟩
      add_mem' := by
        rintro _ _ ⟨ha,za⟩ ⟨hb,zb⟩
        exact ⟨sum_in ha hb (Subset.refl _) (Subset.refl _),by simpa using cycles_linear za zb 1⟩
      smul_mem' := by
        rintro r _ ⟨ha,za⟩
        exact ⟨scale_in ha r,by simpa using cycles_linear za (zero_cycle _) r⟩ }
  let M := fun W => (C W).map (B.mkQ.comp R)
  have mono : ∀ U V : F, U.val ⊆ V.val → M U ≤ M V := by
    intro U V uv
    apply Submodule.map_mono
    rintro w ⟨hw,zw⟩
    exact ⟨fun s h x => uv (hw s h x),zw⟩
  have ne : (Set.range M).Nonempty := ⟨_,⟨⟨∅,empty_subset _,empty_small _ _⟩,rfl⟩⟩
  have dr : DirectedOn (· ≤ ·) (Set.range M) := by
    rintro _ ⟨U,rfl⟩ _ ⟨V,rfl⟩
    let W : F := ⟨U.val ∪ V.val,union_subset U.property.1 V.property.1,
      common_projection generic_projection U.property.2 V.property.2⟩
    exact ⟨M W,⟨W,rfl⟩,mono U W subset_union_left,mono V W subset_union_right⟩
  let A := (span ℚ {c : Chain j (HSpace n) | ChainIn Z c ∧ IsCycle c}).map B.mkQ
  have le : A ≤ sSup (Set.range M) := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro c ⟨hc,zc⟩
    change B.mkQ c ∈ sSup (Set.range M)
    by_contra no
    obtain ⟨L,hn,hL⟩ := Submodule.exists_le_ker_of_notMem no
    have kills : ∀ t, ChainIn X t → (L.comp B.mkQ) (boundary j t) = 0 := by
      intro t ht
      have z : B.mkQ (boundary j t) = 0 := by
        apply LinearMap.mem_ker.mp
        rw [Submodule.ker_mkQ]
        exact ⟨t,ht,rfl⟩
      rw [LinearMap.comp_apply,z,map_zero]
    obtain ⟨W,wi,sw,w,hw,zw,hne⟩ := hit _ kills ⟨c,hc,zc,hn⟩
    let V : F := ⟨W,wi,sw⟩
    apply hne
    apply LinearMap.mem_ker.mp
    apply hL
    apply (show M V ≤ sSup (Set.range M) from le_sSup ⟨V,rfl⟩)
    exact ⟨w,⟨hw,zw⟩,rfl⟩
  have fg : A.FG := fin n d X sx j Z sub B (fun _ => Iff.rfl)
  have cmp := (Submodule.fg_iff_compact _).mp fg
  rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at cmp
  obtain ⟨_,⟨W,rfl⟩,reach⟩ := cmp (Set.range M) ne dr le
  refine ⟨W.val,W.property.1,W.property.2,?_⟩
  intro c hc zc
  have mem : B.mkQ c ∈ A := ⟨c,Submodule.subset_span ⟨hc,zc⟩,rfl⟩
  obtain ⟨w,⟨hw,zw⟩,e⟩ := reach mem
  refine ⟨w,hw,zw,?_⟩
  have bd : c - R w ∈ B := by
    exact (Submodule.Quotient.eq B).mp e.symm
  exact bd

private lemma reading_scale {S T U : Type} (g : S → T) (f : S → U)
    (q : Dual ℚ (T →₀ ℚ)) (a : ℚ) (w : S →₀ ℚ) :
    Finsupp.linearCombination ℚ (fun s => Finsupp.single (f s)
      ((a • q) (Finsupp.single (g s) 1))) w =
    a • Finsupp.linearCombination ℚ (fun s => Finsupp.single (f s)
      (q (Finsupp.single (g s) 1))) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
  | single x b =>
    rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,
      smul_comm a b,LinearMap.smul_apply]
    simp only [Finsupp.smul_single]

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro detect top transfer fin
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1.H1
  intro n p X sx N e P I f g d face a b R H
  obtain ⟨q,cq,nq,D,dense,hit⟩ := detect n p X sx N e
  refine ⟨D,dense,?_⟩
  intro l hl Z sub sz
  obtain ⟨W,wi,sw,all⟩ := one_support (k:=p+n) sx (sub.trans inter_subset_left)
    I (R q) fin (hit l hl Z sub sz)
  refine ⟨W,wi,sw,?_⟩
  intro r cr nr c hc zc
  obtain ⟨u,nu,agree⟩ := top n r q ⟨cr,nr⟩ ⟨cq,nq⟩
  obtain ⟨w,hw,zw,t,ht,et⟩ := all c hc zc
  have inside : ChainIn I w := fun s hs x => wi (hw s hs x)
  obtain ⟨v,hv,ev⟩ := transfer n p X sx N e r (u • q) agree w inside zw
  have scale : R (u • q) w = u • R q w :=
    reading_scale (fun s : Simplex d (HSpace N) => g.comp (s.comp a))
      (fun s => f.comp (s.comp b)) q u w
  change boundary (2*p) v = R r w - R (u • q) w at ev
  rw [scale] at ev
  refine ⟨u⁻¹ • w,scale_in hw _,by simpa using cycles_linear zw (zero_cycle _) u⁻¹,
    t + (-u⁻¹) • v,sum_in ht (scale_in hv _) (Subset.refl _) (Subset.refl _),?_⟩
  rw [map_add,map_smul,et,ev,map_smul,neg_smul,smul_sub,inv_smul_smul₀ nu]
  abel

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1
end
