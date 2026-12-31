import OMAStatements.S_mo_322533

/- Crux: For every type α, every group G, every additive commutative group V,
   every homomorphism p : FreeGroup α →* G, and every c : G → G → V satisfying
   (∀ g, c 1 g = 0 ∧ c g 1 = 0) and
   (∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)), there exists
   t : FreeGroup α → V with t 1 = 0 and
   ∀ x y, t (x * y) = t x + t y + c (p x) (p y).
   Apply this to the normalized bar cocycle modulo degree-three boundaries. -/

namespace OMA.Mo322533

open OMA.S_mo_322533 groupHomology Finsupp

noncomputable section

private theorem q0 {α G V : Type*} [Group G] [AddCommGroup V]
    (p : FreeGroup α →* G) (c : G → G → V)
    (hl : ∀ g, c 1 g = 0) (hr : ∀ g, c g 1 = 0)
    (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) :
    ∃ t : FreeGroup α → V, t 1 = 0 ∧
      ∀ x y, t (x * y) = t x + t y + c (p x) (p y) := by
  let R (q : G × V) : Equiv.Perm (G × V) :=
    (Equiv.mulRight q.1).prodShear fun g => Equiv.addRight (q.2 + c g q.1)
  let L : FreeGroup α →* Equiv.Perm (G × V) := FreeGroup.lift fun a =>
    (Equiv.mulLeft (p (.of a))).prodShear fun g => Equiv.addRight (c (p (.of a)) g)
  have e (x : FreeGroup α) (q : G × V) : L x q = R q (L x (1, 0)) := by
    have hx : L x ∈ Subgroup.centralizer (Set.range R) := by
      refine FreeGroup.range_lift_le ?_ ⟨x, rfl⟩
      rintro _ ⟨a, rfl⟩ _ ⟨q, rfl⟩
      refine Equiv.ext fun ⟨g, v⟩ => Prod.ext (mul_assoc _ _ _) ?_
      simp [R]
      linear_combination (norm := abel) hc (p (.of a)) g q.1
    simpa [R, hl] using congrArg (· (1, 0)) (hx _ ⟨q, rfl⟩).symm
  have m (x y : FreeGroup α) : L (x * y) (1, 0) = R (L y (1, 0)) (L x (1, 0)) := by
    rw [map_mul, Equiv.Perm.mul_apply, e x]
  have hs : MonoidHom.mk' (fun x => (L x (1, 0)).1) (fun x y => by rw [m]; rfl) = p :=
    FreeGroup.ext_hom _ _ fun a => by simp [L, hr]
  refine ⟨fun x => (L x (1, 0)).2, by simp, fun x y => ?_⟩
  simp only [← hs, m]
  exact (add_assoc _ _ _).symm

section q2

variable (G : Type) [Group G]

private abbrev q1 := Rep.trivial ℚ G ℚ
private abbrev q2 := (G × G →₀ ℚ) ⧸ boundaries₂ (q1 G)

private def q3 (g h : G) : q2 G :=
  (boundaries₂ (q1 G)).mkQ (single (g, h) 1)

private def q4 : q2 G →ₗ[ℚ] (G →₀ ℚ) :=
  (boundaries₂ (q1 G)).liftQ (d₂₁ (q1 G)).hom (boundaries₂_le_cycles₂ (q1 G))

private theorem q5 (g h k : G) (a : ℚ) :
    (d₃₂ (q1 G)).hom (single (g, h, k) a) =
      single (h, k) a - single (g * h, k) a + single (g, h * k) a - single (g, h) a :=
  d₃₂_single (A := q1 G) (g, h, k) a

private theorem q6 (g h : G) :
    q4 G (q3 G g h) = single h 1 - single (g * h) 1 + single g 1 := by
  exact d₂₁_single (A := q1 G) (g, h) (1 : ℚ)

private theorem q7 (g h k : G) :
    q3 G g h + q3 G (g * h) k =
      q3 G h k + q3 G g (h * k) := by
  have hz : q3 G h k - q3 G (g * h) k + q3 G g (h * k) - q3 G g h = 0 :=
    (Submodule.Quotient.mk_eq_zero (boundaries₂ (q1 G))).2 ⟨_, q5 G g h k 1⟩
  linear_combination (norm := abel) -hz

private def q8 (g h : G) : q2 G := q3 G g h - q3 G 1 1

private theorem q9 (g : G) : q8 G 1 g = 0 :=
  sub_eq_zero.2 (add_right_cancel (by simpa only [one_mul] using q7 G 1 1 g)).symm

private theorem q10 (g : G) : q8 G g 1 = 0 :=
  sub_eq_zero.2 (add_right_cancel (by simpa only [mul_one] using q7 G g 1 1))

private theorem q11 (g h k : G) :
    q8 G g h + q8 G (g * h) k = q8 G h k + q8 G g (h * k) := by
  unfold q8
  rw [sub_add_sub_comm, sub_add_sub_comm, q7]

private def q12 (g : G) : G →₀ ℚ := single g 1 - single 1 1

private theorem q13 (g h : G) :
    q4 G (q8 G g h) = q12 G g + q12 G h - q12 G (g * h) := by
  simp only [q8, map_sub, q6, one_mul, sub_self, zero_add, q12]
  abel

private def q14 {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : G → G → V)
    (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) :
    q2 G →ₗ[ℚ] V :=
  (boundaries₂ (q1 G)).liftQ (Finsupp.linearCombination ℚ fun gh : G × G => c gh.1 gh.2) <|
    LinearMap.range_le_ker_iff.2 <| by
      ext ⟨g, h, k⟩
      simp
      rw [q5]
      simp
      linear_combination (norm := abel) -hc g h k

private theorem q15 {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : G → G → V) (hc) (g h : G) :
    q14 G c hc (q3 G g h) = c g h := by
  change Finsupp.linearCombination ℚ (fun gh : G × G => c gh.1 gh.2) (single (g, h) 1) = _
  simp

private def q16 : (groupHomology (q1 G) 2) ≃ₗ[ℚ] LinearMap.ker (q4 G) := by
  let f := (H2π (q1 G)).hom
  let q : cycles₂ (q1 G) →ₗ[ℚ] LinearMap.ker (q4 G) :=
    ((boundaries₂ (q1 G)).mkQ.comp (cycles₂ (q1 G)).subtype).codRestrict _ fun x => x.2
  have hf : Function.Surjective f := (ModuleCat.epi_iff_surjective (H2π (q1 G))).1 inferInstance
  have hq : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (boundaries₂ (q1 G)).mkQ_surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  have he : LinearMap.ker f = LinearMap.ker q := by
    ext x
    change H2π (q1 G) x = 0 ↔ q x = 0
    rw [H2π_eq_zero_iff, ← Submodule.Quotient.mk_eq_zero (boundaries₂ (q1 G))]
    exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  exact (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (q.quotKerEquivOfSurjective hq))

end q2

section Presentation

variable {n s : ℕ} (r : Fin s → F n)

private abbrev q17 := PresentedGroup (Set.range r)
private abbrev q18 := PresentedGroup.mk (Set.range r)
private abbrev q19 := (Fin s → ℚ) ⧸ identitySpan r

private theorem q20 (i : Fin s) : q18 r (r i) = 1 :=
  PresentedGroup.one_of_mem ⟨i, rfl⟩

private theorem q21 (w : ConjugateWords n s) : q18 r (evaluate r w) = 1 :=
  DFunLike.congr_fun (show (q18 r).comp (evaluate r) = 1 from
    FreeGroup.ext_hom _ _ fun ⟨g, i⟩ => by simp [evaluate, q20]) w

private def q22 : ConjugateWords n s →* (q18 r).ker :=
  (evaluate r).codRestrict _ (q21 r)

private theorem q23 : Function.Surjective (q22 r) := by
  have hle : Subgroup.normalClosure (Set.range r) ≤ (evaluate r).range := by
    refine (Subgroup.closure_le _).2 fun x hx => ?_
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    exact ⟨.of (g, i), by simp [evaluate]⟩
  intro ⟨x, hx⟩
  obtain ⟨w, hw⟩ := hle (PresentedGroup.mk_eq_one_iff.mp hx)
  exact ⟨w, Subtype.ext hw⟩

private def q24 : ConjugateWords n s →* Multiplicative (q19 r) :=
  (identitySpan r).mkQ.toAddMonoidHom.toMultiplicative.comp (exponents n s)

private def q25 : (q18 r).ker →* Multiplicative (q19 r) :=
  (q22 r).liftOfSurjective (q23 r) ⟨q24 r, fun w hw =>
    (Submodule.Quotient.mk_eq_zero (identitySpan r)).mpr <|
      Submodule.subset_span ⟨w, congrArg Subtype.val hw, rfl⟩⟩

private theorem q26 (w : ConjugateWords n s) : q25 r (q22 r w) = q24 r w :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w

private def q27 {E G : Type*} [Group E] [Group G] (p : E →* G)
    (a : E) (x : p.ker) : p.ker :=
  ⟨a * x.val * a⁻¹, by simp [MonoidHom.mem_ker.mp x.property]⟩

private theorem q28 (g : F n) (x : (q18 r).ker) :
    q25 r (q27 (q18 r) g x) = q25 r x := by
  obtain ⟨w, rfl⟩ := q23 r x
  let shift : ConjugateWords n s →* ConjugateWords n s :=
    FreeGroup.map (Prod.map (g * ·) id)
  have he : (evaluate r).comp shift = (MulAut.conj g).toMonoidHom.comp (evaluate r) :=
    FreeGroup.ext_hom _ _ fun a => by simp [shift, evaluate, mul_assoc]
  have hex : (exponents n s).comp shift = exponents n s :=
    FreeGroup.ext_hom _ _ fun a => by simp [shift, exponents]
  have he' : q22 r (shift w) = q27 (q18 r) g (q22 r w) :=
    Subtype.ext (DFunLike.congr_fun he w)
  rw [← he', q26, q26]
  exact congrArg (identitySpan r).mkQ.toAddMonoidHom.toMultiplicative
    (DFunLike.congr_fun hex w)

private theorem q43 (g : F n) (i : Fin s) :
    Multiplicative.toAdd (exponents n s (.of (g, i))) = Pi.single i 1 := by
  ext j
  simp [exponents, Pi.single_apply]

private theorem q29 (i : Fin s) :
    Multiplicative.toAdd (q25 r ⟨r i, q20 r i⟩) =
      (identitySpan r).mkQ (Pi.single i 1) := by
  have h : q22 r (.of (1, i)) = ⟨r i, q20 r i⟩ := Subtype.ext (by simp [q22, evaluate])
  rw [← h, q26]
  exact congrArg (identitySpan r).mkQ (q43 1 i)

end Presentation

section Sections

variable {E G V : Type*} [Group E] [Group G] [AddCommGroup V]
variable (p : E →* G) (σ : G → E) (hσ : ∀ g, p (σ g) = g)

private def q30 (x : E) : p.ker :=
  ⟨x * (σ (p x))⁻¹, by simp [hσ]⟩

private def q31 (g h : G) : p.ker :=
  ⟨σ g * σ h * (σ (g * h))⁻¹, by simp [hσ]⟩

private theorem q32 (x y : E) :
    q30 p σ hσ (x * y) = q30 p σ hσ x *
      q27 p (σ (p x)) (q30 p σ hσ y) * q31 p σ hσ (p x) (p y) :=
  Subtype.ext <| by simp [q30, q27, q31, mul_assoc]

variable (relMap : p.ker →* Multiplicative V)

private def q33 (g h : G) : V :=
  Multiplicative.toAdd (relMap (q31 p σ hσ g h))

private theorem q34 (hinv : ∀ a x, relMap (q27 p a x) = relMap x) (g h k : G) :
    q33 p σ hσ relMap g h + q33 p σ hσ relMap (g * h) k =
      q33 p σ hσ relMap h k + q33 p σ hσ relMap g (h * k) := by
  have e : q31 p σ hσ g h * q31 p σ hσ (g * h) k =
      q27 p (σ g) (q31 p σ hσ h k) * q31 p σ hσ g (h * k) :=
    Subtype.ext <| by simp [q31, q27, mul_assoc]
  have he := congrArg relMap e
  simp only [map_mul, hinv] at he
  exact he

private theorem q35 (h1 : σ 1 = 1) : q33 p σ hσ relMap 1 1 = 0 := by
  have e : q31 p σ hσ 1 1 = 1 := Subtype.ext <| by simp [q31, h1]
  simp [q33, e]

private def q36 (x : E) : V := Multiplicative.toAdd (relMap (q30 p σ hσ x))

private theorem q37 (hinv : ∀ a x, relMap (q27 p a x) = relMap x) (x y : E) :
    q36 p σ hσ relMap (x * y) = q36 p σ hσ relMap x + q36 p σ hσ relMap y +
      q33 p σ hσ relMap (p x) (p y) := by
  unfold q36 q33
  rw [q32, map_mul relMap, map_mul relMap, hinv]
  rfl

private theorem q38 (h1 : σ 1 = 1) (x : p.ker) :
    q36 p σ hσ relMap x.val = Multiplicative.toAdd (relMap x) := by
  have e : q30 p σ hσ x.val = x :=
    Subtype.ext <| by simp [q30, MonoidHom.mem_ker.mp x.2, h1]
  rw [q36, e]

end Sections

private theorem q39 {E V : Type*} [Group E] [AddCommGroup V]
    (t : E → V) (ht : ∀ x y, t (x * y) = t x + t y)
    {x : E} (hx : x ∈ commutator E) : t x = 0 :=
  Abelianization.commutator_subset_ker (MonoidHom.mk' (fun y => Multiplicative.ofAdd (t y)) ht) hx

private theorem q41 {ι V : Type*} [Finite ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℚ V] (P : Submodule ℚ (ι → ℚ))
    {f g : (ι → ℚ) ⧸ P →ₗ[ℚ] V}
    (h : ∀ i, f (P.mkQ (Pi.single i 1)) = g (P.mkQ (Pi.single i 1))) : f = g :=
  Submodule.linearMap_qext _ <| (Pi.basisFun ℚ ι).ext fun i => by simpa using h i

private theorem q42 {G V : Type} [Group G] [AddCommGroup V] [Module ℚ V]
    {f g : q2 G →ₗ[ℚ] V} (h : ∀ x y, f (q3 G x y) = g (q3 G x y)) : f = g :=
  Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun (x, y) => LinearMap.ext_ring (h x y)

end

end OMA.Mo322533

open OMA.Mo322533 OMA.S_mo_322533 Finsupp in
theorem OMA.solution : type_of% @OMA.S_mo_322533.main := by
  classical
  intro n s r hr
  let G := q17 r
  let p := q18 r
  let V := q19 r
  obtain ⟨t, t1, tm⟩ := q0 p (q8 G)
    (q9 G) (q10 G) (q11 G)

  -- The primitive on the free group restricts to a conjugation-invariant homomorphism.
  let τ : p.ker →* Multiplicative (q2 G) :=
    MonoidHom.mk' (fun x => .ofAdd (t x.val)) fun x y => by
      change t (x.val * y.val) = t x.val + t y.val
      rw [tm, MonoidHom.mem_ker.mp x.2, q9, add_zero]
  have τconj (g : F n) (x : p.ker) : τ (q27 p g x) = τ x := by
    change t (g * x.val * g⁻¹) = t x.val
    rw [tm (g * x.val), tm g x.val, map_mul, MonoidHom.mem_ker.mp x.2,
      q10, add_zero, mul_one]
    have hg := tm g g⁻¹
    rw [mul_inv_cancel, t1] at hg
    linear_combination (norm := abel) -hg

  let S₀ := (Pi.basisFun ℚ (Fin s)).constr ℚ fun i => t (r i)
  have S₀single (i : Fin s) : S₀ (Pi.single i 1) = t (r i) := by
    rw [← Pi.basisFun_apply]; exact Module.Basis.constr_basis _ _ _ _
  have S₀word (w : ConjugateWords n s) :
      S₀ (Multiplicative.toAdd (exponents n s w)) = t (evaluate r w) := by
    have e : S₀.toAddMonoidHom.toMultiplicative.comp (exponents n s) = τ.comp (q22 r) :=
      FreeGroup.ext_hom _ _ fun ⟨g, i⟩ => by
        have hg : q22 r (.of (g, i)) = q27 p g ⟨r i, q20 r i⟩ :=
          Subtype.ext FreeGroup.lift_apply_of
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hg, τconj]
        change S₀ (Multiplicative.toAdd (exponents n s (.of (g, i)))) = t (r i)
        rw [q43, S₀single]
    exact DFunLike.congr_fun e w
  have S₀vanish : identitySpan r ≤ LinearMap.ker S₀ :=
    Submodule.span_le.mpr fun v ⟨w, hw, e⟩ => by simp [← e, S₀word, hw, t1]
  let S : V →ₗ[ℚ] q2 G := (identitySpan r).liftQ S₀ S₀vanish
  have Ssingle (i : Fin s) : S ((identitySpan r).mkQ (Pi.single i 1)) = t (r i) := S₀single i
  have Srelation (x : p.ker) : S (Multiplicative.toAdd (q25 r x)) = t x.val := by
    obtain ⟨w, rfl⟩ := q23 r x
    rw [q26]
    exact S₀word w

  let D := q4 G
  let u (x : F n) := D (t x) + q12 G (p x)
  have um (x y : F n) : u (x * y) = u x + u y := by
    simp only [u, D, tm, map_add, q13, map_mul]
    abel
  have DS : D.comp S = 0 := by
    refine q41 (identitySpan r) fun i => ?_
    change D (S ((identitySpan r).mkQ (Pi.single i 1))) = 0
    rw [Ssingle]
    simpa [u, p, q20, q12] using q39 u um (hr i)

  -- The defect of a normalized section defines the reverse map on bar classes.
  let σ (g : G) := if g = 1 then 1 else Function.surjInv (PresentedGroup.mk_surjective (Set.range r)) g
  have hσ (g : G) : p (σ g) = g := by
    by_cases hg : g = 1
    · simp [σ, hg]
    · simp [σ, hg, p, Function.surjInv_eq]
  have σ1 : σ 1 = 1 := by simp [σ]
  let C := q33 p σ hσ (q25 r)
  let T : q2 G →ₗ[ℚ] V := q14 G C (q34 p σ hσ _ (q28 r))
  have Tclass (g h : G) : T (q3 G g h) = C g h := q15 G C _ g h
  have TC (g h : G) : T (q8 G g h) = C g h := by
    simp only [q8, map_sub, Tclass, C, q35 p σ hσ _ σ1, sub_zero]

  let v (x : F n) := T (t x) - q36 p σ hσ (q25 r) x
  have vm (x y : F n) : v (x * y) = v x + v y := by
    simp only [v, tm, map_add, TC, q37 p σ hσ _ (q28 r), C]
    abel
  have TS : T.comp S = LinearMap.id := by
    refine q41 (identitySpan r) fun i => ?_
    have hv := q39 v vm (hr i)
    change T (t (r i)) - q36 p σ hσ (q25 r) (r i) = 0 at hv
    change T (S ((identitySpan r).mkQ (Pi.single i 1))) = _
    rw [Ssingle, sub_eq_zero.mp hv, q38 p σ hσ (q25 r) σ1 ⟨r i, q20 r i⟩, q29]
    rfl

  have Sdefect (g h : G) : S (C g h) =
      t (σ g) + t (σ h) + q8 G g h - t (σ (g * h)) := by
    let x := q31 p σ hσ g h
    change S (Multiplicative.toAdd (q25 r x)) = _
    rw [Srelation]
    have hcalc := tm x.val (σ (g * h))
    rw [show x.val * σ (g * h) = σ g * σ h from inv_mul_cancel_right _ _, tm (σ g) (σ h),
      MonoidHom.mem_ker.mp x.2] at hcalc
    simp only [hσ, q9, add_zero] at hcalc
    exact eq_sub_of_add_eq hcalc.symm
  let B := Finsupp.linearCombination ℚ (fun g : G => t (σ g) - q3 G 1 1)
  have ST : S.comp T = LinearMap.id + B.comp D := by
    refine q42 fun g h => ?_
    change S (T (q3 G g h)) = q3 G g h + B (q4 G (q3 G g h))
    rw [Tclass, Sdefect, q8, q6, map_add, map_sub]
    simp only [B, Finsupp.linearCombination_single, one_smul]
    abel

  let iso : LinearMap.ker D ≃ₗ[ℚ] V := .ofLinearMap (T.comp (LinearMap.ker D).subtype)
    (S.codRestrict _ (DFunLike.congr_fun DS)) TS <| LinearMap.ext fun x => Subtype.ext <|
      (DFunLike.congr_fun ST x.val).trans <| by simp
  exact ⟨(q16 G).trans iso⟩
