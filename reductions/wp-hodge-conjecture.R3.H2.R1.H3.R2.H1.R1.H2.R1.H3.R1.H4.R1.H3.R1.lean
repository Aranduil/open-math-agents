import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1_H4_R1

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405667
/-!
# A single scalar obstruction to the weighted graph lift

For @William7743's weighted graph lift in #405667, allow both the
support and the cycle to depend on a single finite rational combination
of even exterior tests. Whenever that test detects the graph, all we
ask for is a nonzero weighted reading. No simultaneous matching of
values or common support occurs in H1. Mixing bidegrees is important.

The proof uses finite-dimensional homology of the product in H2,
ordered face identities of #405667, and the generic avoidance proof
by @vavo for @zxcipo753's R3. The remaining H1 is a geometric question.
-/

noncomputable section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/810dfaed26bef7ef6487433aa7670073ece47b95/proofs/wp-hodge-conjecture.R3.H1.lean
-- Credit: @vavo

namespace SupportCertificate
open MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J]
lemma full_degree (D : Ideal (MvPolynomial I ℂ))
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

lemma deform (E : Set (MvPolynomial I ℂ)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (d : ℕ) (L₀ : J × I → ℂ) (b : homogeneousSubmodule I ℂ d)
    (hb : b.val ∈ Ideal.span E ⊔ Ideal.span (Set.range (fun j => ∑ i, C (L₀ (j,i)) * X i))) :
    ∃ (a : homogeneousSubmodule I ℂ d) (v : J × I → homogeneousSubmodule I ℂ d),
      a + ∑ t, L₀ t • v t = b ∧
      ∀ L : J × I → ℂ, (a + ∑ t, L t • v t).val ∈
        Ideal.span E ⊔ Ideal.span (Set.range (fun j => ∑ i, C (L (j,i)) * X i)) := by
  classical
  obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  let proj : MvPolynomial I ℂ →ₗ[ℂ] homogeneousSubmodule I ℂ d :=
    (homogeneousComponent d).codRestrict _ (fun p => homogeneousComponent_mem _ _)
  let v := fun t : J × I => proj (c t.1 * X t.2)
  have rep (L : J × I → ℂ) : proj u + ∑ t, L t • v t =
      proj (u + ∑ j, c j * (∑ i, C (L (j,i)) * X i)) := by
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
  have hi : (Ideal.span E ⊔ Ideal.span (Set.range (fun j => ∑ i, C (L (j,i)) * X i))).IsHomogeneous
      (homogeneousSubmodule I ℂ) := by
    rw [← Ideal.span_union]
    apply Ideal.homogeneous_span
    rintro f (hf|⟨j,rfl⟩)
    · exact he f hf
    · exact ⟨1, IsHomogeneous.sum _ _ _ (fun i _ =>
        (isHomogeneous_C I (L (j,i))).mul (isHomogeneous_X ℂ i))⟩
  apply homogeneousComponent_mem_of_mem hi
  exact Submodule.mem_sup.mpr ⟨u,hu,_,Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,rfl⟩,rfl⟩

lemma certificate (E : Set (MvPolynomial I ℂ)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (L₀ : J × I → ℂ) (h : ∀ z ∈ zeroLocus ℂ
      (Ideal.span E ⊔ Ideal.span (Set.range (fun j => ∑ i, C (L₀ (j,i)) * X i))), z = 0) :
    ∃ p : MvPolynomial (J × I) ℂ, p ≠ 0 ∧ ∀ L : J × I → ℂ, eval L p ≠ 0 →
      ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range (fun j => ∑ i, C (L (j,i)) * X i))), z = 0 := by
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

lemma transfer {n : ℕ} {z w : Fin (n+1) → ℂ} (hw : w ≠ 0)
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

open SupportCertificate OMA.S_wp_hodge_conjecture MvPolynomial in
lemma generic_avoidance : OMA.R_wp_hodge_conjecture_R3.H1 := by
  classical
  rintro n k Y ⟨⟨E,he,hY⟩,L₀,h₀⟩
  let L' : Fin (k+1) × Fin (n+1) → ℂ := Function.uncurry L₀
  have hc : ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range (fun j => ∑ i, C (L' (j,i)) * X i))), z = 0 := by
    intro z hz
    by_contra hn
    rw [← Ideal.span_union] at hz
    have hz' := mem_zeroLocus_iff.mp hz
    have hy : projPt z ∈ Y := (hY _).mpr ⟨z,hn,rfl,fun f hf => by
      rw [← aeval_eq_eval]
      exact hz' f (Ideal.subset_span (Or.inl hf))⟩
    obtain ⟨j,hj⟩ := h₀ z hn hy
    apply hj
    have hh := hz' ((∑ i, C (L' (j,i)) * X i)) (Ideal.subset_span (Or.inr (Set.mem_range_self j)))
    simpa [L',Function.uncurry] using hh
  obtain ⟨p,hp,good⟩ := certificate E he L' hc
  refine ⟨p,hp,?_⟩
  intro L hL z _ hy
  obtain ⟨w,hw,hwz,hE⟩ := (hY _).mp hy
  by_contra! hbad
  apply hw
  apply good L hL w
  rw [mem_zeroLocus_iff]
  change Ideal.span E ⊔ Ideal.span (Set.range (fun j => ∑ i, C (L (j,i)) * X i)) ≤ RingHom.ker (aeval w).toRingHom
  apply sup_le
  · apply Ideal.span_le.mpr
    intro f hf
    change aeval w f = 0
    rw [aeval_eq_eval]
    exact hE f hf
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change aeval w ((∑ i, C (L (j,i)) * X i)) = 0
    simpa using transfer hw hwz (fun i => L (j,i)) (hbad j)

open OMA.S_wp_hodge_conjecture Module Submodule Set Route03.WeightedGraph
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ i j : ℕ, 0 < i → (j=i+1 ∨ j=i+2) → ∀ n X, SmoothProj n (i+j) X →
  let V := HSpace n
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let Z := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → p (boundary (2*a) z)=0
  let P := {x:V | ∃ z, z≠0 ∧ projPt z=x}
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  ∀ h:C 1, Z P 1 h → (∃ x, ChainIn P x ∧ IsCycle x ∧ h x≠0) →
  ∀ Y ⊆ X, SmoothProj n (2*i) Y → ∀ t:Chain (2*(2*i)) V, ChainIn Y t → IsCycle t →
  ∃ (N:ℕ) (e:Fin (N+1) ≃ Fin (n+1) × Fin (n+1)),
  let I := {u : Σ a b : ℕ, C a × C b //
    u.1 + u.2.1 = 2*i ∧ Z X u.1 u.2.2.1 ∧ Z Y u.2.1 u.2.2.2}
  let M := W (⟨Prod.fst,continuous_fst⟩:C(V × V,V)) ⟨Prod.snd,continuous_snd⟩ (2*i+2*j)
  let L := fun u : I =>
    let a := u.val.1
    let b := u.val.2.1
    let p := u.val.2.2.1
    let q := u.val.2.2.2
    let A := U (a+1) a 1 p h
    let B := U (b+1) 1 b h q
    if j=i+1 then M (a+1) b A q + (2:ℚ) • M a (b+1) p B
    else M (a+2) b (U (a+2) (a+1) 1 A h) q + (4:ℚ) • M (a+1) (b+1) A B +
      (4:ℚ) • M a (b+2) p (U (b+2) 1 (b+1) h B)
  let y := fun u : I => U (2*i) u.val.1 u.val.2.1 u.val.2.2.1 u.val.2.2.2 t
  ∀ f : I →₀ ℚ, Finsupp.linearCombination ℚ y f ≠ 0 →
  ∃ R ⊆ X ×ˢ Y, SmallSupport N (i+j) ((fun z:V × V => fun r =>
      z.1 ((e r.1).1,(e r.2).1)*z.2 ((e r.1).2,(e r.2).2)) '' R) ∧
  ∃ w:Chain (2*i+2*j) (V × V), ChainIn R w ∧ IsCycle w ∧
    Finsupp.linearCombination ℚ (fun u => L u w) f ≠ 0

def H2 : Prop :=
  ∀ n d e (X Y : Set (HSpace n)), SmoothProj n d X → SmoothProj n e Y →
  let E := HSpace n × HSpace n
  ∀ k : ℕ, ∃ s : Finset (Chain k E),
    ∀ w : Chain k E, ChainIn (X ×ˢ Y) w → IsCycle w →
    w ∈ span ℚ {u : Chain k E | ∃ z, ChainIn (X ×ˢ Y) z ∧ boundary k z = u} ⊔
      span ℚ (s : Set (Chain k E))

/-- When the readings factor through finite coordinates, failure of
simultaneous matching gives one finite combination detecting the failure. -/
lemma match_readings {I V : Type} [AddCommGroup V] [Module ℚ V]
    (S B : Submodule ℚ V) (s : Finset V) (L : I → Dual ℚ V) (y : I → ℚ)
    (bound : S ≤ B ⊔ span ℚ (s : Set V))
    (closed : ∀ i, B ≤ (L i).ker)
    (probe : ∀ f : I →₀ ℚ, Finsupp.linearCombination ℚ y f ≠ 0 →
      ∃ v ∈ S, Finsupp.linearCombination ℚ (fun i => L i v) f ≠ 0) :
    ∃ v ∈ S, ∀ i, L i v = y i := by
  classical
  let A := LinearMap.pi L
  let D := insert y (A '' (s : Set V))
  let W := span ℚ D
  have : Module.Finite ℚ W :=
    FiniteDimensional.span_of_finite ℚ (((Finset.finite_toSet s).image A).insert y)
  have hy : y ∈ W := subset_span (mem_insert y _)
  have hs : S.map A ≤ W := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply le_trans bound
    refine sup_le (fun v hv => ?_) (span_le.mpr (fun v hv => ?_))
    · have hm : A v = 0 := funext fun i => closed i hv
      change A v ∈ W
      rw [hm]
      exact W.zero_mem
    · exact subset_span (mem_insert_of_mem _ (Set.mem_image_of_mem A hv))
  suffices y ∈ S.map A by
    obtain ⟨v,hv,h⟩ := this
    exact ⟨v,hv,congrFun h⟩
  by_contra hn
  obtain ⟨g,hg,kill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let π : I → Dual ℚ W := fun i => (LinearMap.proj i).comp W.subtype
  have hg' : g.comp W.subtype ∈ span ℚ (Set.range π) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro v hv
    have hv0 : v = 0 := Subtype.ext (funext fun i => (Submodule.mem_iInf _).mp hv i)
    rw [hv0]
    exact Submodule.zero_mem _
  rw [← Finsupp.range_linearCombination] at hg'
  obtain ⟨f,hf⟩ := hg'
  have rep (z) (hz : z ∈ W) : Finsupp.linearCombination ℚ z f = g z := by
    have h := LinearMap.congr_fun hf (⟨z,hz⟩ : W)
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply, π, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.proj_apply] using h
  obtain ⟨v,hv,hne⟩ := probe f ((rep y hy).trans_ne hg)
  have hm : A v ∈ S.map A := ⟨v,hv,rfl⟩
  apply hne
  change Finsupp.linearCombination ℚ (A v) f = 0
  rw [rep _ (hs hm)]
  exact (Submodule.mem_bot ℚ).mp (kill ▸ (show g (A v) ∈ (S.map A).map g from ⟨_,hm,rfl⟩))

lemma product_cycles {E : Type} [TopologicalSpace E] {k : ℕ}
    (u v : Chain k E) (c : ℚ) (hu : IsCycle u) (hv : IsCycle v) :
    IsCycle (u+v) ∧ IsCycle (c • u) := by
  cases k with
  | zero => exact ⟨trivial,trivial⟩
  | succ k => simp only [IsCycle, map_add, map_smul] at *; simp [hu,hv]

/- Exterior products of closed even tests kill boundaries on the product.
Use exactly the ordered face formula of #405667. -/
set_option maxHeartbeats 1800000 in
lemma product_closed {V : Type} [TopologicalSpace V] {a b m : ℕ} {X Y : Set V}
    (p : Dual ℚ (Chain (2*a) V)) (q : Dual ℚ (Chain (2*b) V))
    (hp : ∀ z, ChainIn X z → p (boundary (2*a) z)=0)
    (hq : ∀ z, ChainIn Y z → q (boundary (2*b) z)=0)
    (hdeg : 2*a+2*b=m) :
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let F : C(V × V,V) := ⟨Prod.fst,continuous_fst⟩
  let G : C(V × V,V) := ⟨Prod.snd,continuous_snd⟩
  ∀ z, ChainIn (X ×ˢ Y) z → W F G m a b p q (boundary m z) = 0 := by
  intro C W F G z hz
  let A := (W F G m a b p q).comp (boundary m)
  change A z = (0 : Dual ℚ _) z
  apply linear_on_chain hz
  intro s hs
  let R : Fin (2*a+2) → Fin (m+2) := fun i => ⟨i.val,by omega⟩
  let T : Fin (2*b+2) → Fin (m+2) := fun i => ⟨2*a+i.val,by omega⟩
  let c := s.comp (⟨_root_.stdSimplex.map R,_root_.stdSimplex.continuous_map R⟩ :
    C(BarySimplex (2*a+1),BarySimplex (m+1)))
  let d := s.comp (⟨_root_.stdSimplex.map T,_root_.stdSimplex.continuous_map T⟩ :
    C(BarySimplex (2*b+1),BarySimplex (m+1)))
  have h₁ : (∑ i : Fin (2*a+2), (-1:ℚ)^i.val * p (Finsupp.single (F.comp (simplexFace c i)) 1)) = 0 :=
    on_simplex p hp (F.comp c) (fun t => (hs (_root_.stdSimplex.map R t)).1)
  have h₂ : (∑ i : Fin (2*b+2), (-1:ℚ)^i.val * q (Finsupp.single (G.comp (simplexFace d i)) 1)) = 0 :=
    on_simplex q hq (G.comp d) (fun t => (hs (_root_.stdSimplex.map T t)).2)
  have H := scalar_boundary (show m=2*b+2*a by omega)
    (fun w => p (Finsupp.single (F.comp w) 1))
    (fun w => q (Finsupp.single (G.comp w) 1)) s
  dsimp only at H
  rw [h₁,h₂,zero_mul,mul_zero,mul_zero,add_zero] at H
  simp only [A,W,dif_pos hdeg,LinearMap.comp_apply,boundary_one,map_sum,map_smul,
    Finsupp.linearCombination_single,smul_eq_mul,one_mul,LinearMap.zero_apply]
  exact H

set_option maxHeartbeats 5600000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro scalar finite i j hi gap n X hX V C Z P W U h hP hn Y hsub hY t ht zt
  obtain ⟨N,e,probe⟩ := scalar i j hi gap n X hX h hP hn Y hsub hY t ht zt
  let I := {u : Σ a b : ℕ, C a × C b //
    u.1 + u.2.1 = 2*i ∧ Z X u.1 u.2.2.1 ∧ Z Y u.2.1 u.2.2.2}
  let M := W (⟨Prod.fst,continuous_fst⟩:C(V × V,V)) ⟨Prod.snd,continuous_snd⟩ (2*i+2*j)
  let L := fun u : I =>
    let a := u.val.1
    let b := u.val.2.1
    let p := u.val.2.2.1
    let q := u.val.2.2.2
    let A := U (a+1) a 1 p h
    let B := U (b+1) 1 b h q
    if j=i+1 then M (a+1) b A q + (2:ℚ) • M a (b+1) p B
    else M (a+2) b (U (a+2) (a+1) 1 A h) q + (4:ℚ) • M (a+1) (b+1) A B +
      (4:ℚ) • M a (b+2) p (U (b+2) 1 (b+1) h B)
  let y := fun u : I => U (2*i) u.val.1 u.val.2.1 u.val.2.2.1 u.val.2.2.2 t
  let d := 2*i+2*j
  let E := V × V
  let K := X ×ˢ Y
  let F : E → HSpace N := fun z r =>
    z.1 ((e r.1).1,(e r.2).1)*z.2 ((e r.1).2,(e r.2).2)
  let B := span ℚ {u : Chain d E | ∃ z, ChainIn K z ∧ boundary d z = u}
  let S : Submodule ℚ (Chain d E) := {
    carrier := {w | ∃ R ⊆ K, SmallSupport N (i+j) (F '' R) ∧ ChainIn R w ∧ IsCycle w}
    zero_mem' := by
      refine ⟨∅,empty_subset _,?_,fun _ hs => (hs rfl).elim,?_⟩
      · rw [image_empty]
        exact OMA.R_wp_hodge_conjecture_R3.empty_small _ _
      · suffices ∀ m, IsCycle (0 : Chain m E) from this _
        intro m
        cases m <;> simp [IsCycle]
    add_mem' := by
      rintro u v ⟨R,hR,sR,hu,zu⟩ ⟨T,hT,sT,hv,zv⟩
      refine ⟨R ∪ T, union_subset hR hT, ?_, ?_, (product_cycles u v 1 zu zv).1⟩
      · rw [image_union]
        exact OMA.R_wp_hodge_conjecture_R3.common_projection generic_avoidance sR sT
      · apply chain_add
        · exact fun s hs a => Or.inl (hu s hs a)
        · exact fun s hs a => Or.inr (hv s hs a)
    smul_mem' := by
      rintro c u ⟨R,hR,sR,hu,zu⟩
      exact ⟨R,hR,sR,chain_scale hu c,(product_cycles u u c zu zu).2⟩ }
  have htest : ∀ f : I →₀ ℚ, Finsupp.linearCombination ℚ y f ≠ 0 →
      ∃ v ∈ S, Finsupp.linearCombination ℚ (fun i => L i v) f ≠ 0 := by
    intro f hf
    obtain ⟨R,hR,sR,v,hv,zv,hne⟩ := probe f hf
    exact ⟨v,⟨R,hR,sR,hv,zv⟩,hne⟩
  obtain ⟨s,hs⟩ := finite n _ _ X Y hX hY d
  have bound : S ≤ B ⊔ span ℚ (s : Set _) := by
    rintro v ⟨R,hR,_,hv,zv⟩
    exact hs v (fun σ hσ a => hR (hv σ hσ a)) zv
  have hx : Z X 1 h := by
    intro c hc
    apply hP
    intro σ hσ a
    obtain ⟨_,_,he⟩ := hX.1
    obtain ⟨z,hz,e',_⟩ := (he _).mp (hc σ hσ a)
    exact ⟨z,hz,e'⟩
  have hy : Z Y 1 h := fun c hc => hx c (fun σ hσ a => hsub (hc σ hσ a))
  have hclosed : ∀ u, B ≤ (L u).ker := by
    rintro ⟨⟨a,b,p,q⟩,hab,hp,hq⟩
    change a+b=2*i at hab
    apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    let A := U (a+1) a 1 p h
    let D := U (b+1) 1 b h q
    have hA : Z X (a+1) A := aw_closed X p h hp hx rfl
    have hD : Z Y (b+1) D := aw_closed Y h q hy hq (by omega)
    apply LinearMap.mem_ker.mpr
    dsimp only [L]
    split
    · rw [LinearMap.add_apply, LinearMap.smul_apply, product_closed A q hA hq (by unfold d; omega) z hz,
        product_closed p D hp hD (by unfold d; omega) z hz, smul_zero, add_zero]
    · have hA' : Z X (a+2) (U (a+2) (a+1) 1 A h) := aw_closed X A h hA hx rfl
      have hD' : Z Y (b+2) (U (b+2) 1 (b+1) h D) := aw_closed Y h D hy hD (by omega)
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        product_closed _ q hA' hq (by unfold d; omega) z hz,
        product_closed A D hA hD (by unfold d; omega) z hz,
        product_closed p _ hp hD' (by unfold d; omega) z hz,
        smul_zero, add_zero, add_zero]
  obtain ⟨w,⟨R,hR,sR,hw,zw⟩,all⟩ :=
    match_readings S B s L y bound hclosed htest
  refine ⟨R,hR,⟨N,e,sR⟩,w,hw,zw,fun a b hab p q hp hq => ?_⟩
  have value := all ⟨⟨a,b,p,q⟩,hab,hp,hq⟩
  dsimp only [L,y] at value
  split <;> rename_i hg
  · rw [if_pos hg, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at value
    exact value
  · rw [if_neg hg, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at value
    exact value

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
