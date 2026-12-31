import OMAStatements.S_mo_501048

namespace OMA.Mo501048

open CategoryTheory Opposite
open scoped Topology

universe u

private abbrev R := ULift.{u + 1} ℤ
private abbrev J := coherentTopology CompHaus.{u}
private noncomputable abbrev P (X : CompHaus.{u}) := X.toCondensed.obj ⋙ ModuleCat.free R
private noncomputable abbrev F (X : CompHaus.{u}) : CondensedAb.{u} := (presheafToSheaf J _).obj (P X)
private abbrev Q : CompHaus.{u} := CompHaus.of (PUnit.{u + 1})

private def point {X : CompHaus.{u}} (x : X) : Q ⟶ X :=
  CompHausLike.ofHom _ ⟨fun _ => x, continuous_const⟩

private noncomputable abbrev gen (X : CompHaus.{u}) := toSheafify J (P X)

private noncomputable def basis {X W : CompHaus.{u}} (f : W ⟶ X) :
    (P X).obj (op W) := Finsupp.single (ULift.up f) 1

private lemma coverPoint (V : Sieve Q.{u}) (hV : V ∈ J Q) :
    V.arrows (𝟙 Q) := by
  rw [coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily] at hV
  obtain ⟨ι, _, Y, π, hπ, hmem⟩ := hV
  have hsurj := ((CompHaus.effectiveEpiFamily_tfae Y π).out 0 2).mp hπ
  obtain ⟨i, y, _⟩ := hsurj PUnit.unit
  have he : point y ≫ π i = 𝟙 Q := by ext z
  exact he ▸ V.downward_closed (hmem i) (point y)

private lemma surjGen (X : CompHaus.{u}) :
    Function.Surjective ((gen X).app (op Q)) := by
  intro x
  obtain ⟨w, hw⟩ := coverPoint _ (Presheaf.imageSieve_mem J (gen X) x)
  exact ⟨w, by simpa using hw⟩

private lemma injGen (X : CompHaus.{u}) :
    Function.Injective ((gen X).app (op Q)) := by
  intro a b hab
  have h := coverPoint _ (Presheaf.equalizerSieve_mem J (gen X) a b hab)
  change (P X).map (𝟙 Q).op a = (P X).map (𝟙 Q).op b at h
  simpa using h

private noncomputable def push {Y X : CompHaus.{u}} (p : Y ⟶ X) : F Y ⟶ F X :=
  Condensed.freeAb.map (compHausToCondensed.map p)

private noncomputable abbrev coefficients (X : CompHaus.{u}) :=
  ULift.{u + 1} (Q.{u} ⟶ X) →₀ R.{u}

private lemma push_coefficients {Y X : CompHaus.{u}} (p : Y ⟶ X)
    (s : F X ⟶ F Y) (hs : s ≫ push p = 𝟙 (F X))
    (x : X) (w : coefficients Y)
    (hw : (gen Y).app (op Q) w = s.hom.app (op Q) ((gen X).app (op Q) (basis (point x)))) :
    Finsupp.mapDomain (fun f : ULift.{u + 1} (Q.{u} ⟶ Y) => ULift.up (f.down ≫ p)) w =
      basis (point x) := by
  let η : P Y ⟶ P X := Functor.whiskerRight (compHausToCondensed.map p).hom (ModuleCat.free R)
  have he := (sheafificationAdjunction J (ModuleCat.{u + 1} R)).unit.naturality η
  have he' : (push p).hom.app (op Q) ((gen Y).app (op Q) w) =
      (gen X).app (op Q) (η.app (op Q) w) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app he (op Q)) w).symm
  rw [hw] at he'
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) hs) (op Q))
    ((gen X).app (op Q) (basis (point x)))
  have heq : (gen X).app (op Q) (η.app (op Q) w) =
      (gen X).app (op Q) (basis (point x)) := he'.symm.trans hc
  exact injGen X heq

private noncomputable abbrev D : CondensedAb.{u} :=
  (CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of R R)

private noncomputable def testPresheaf {X : CompHaus.{u}} (a : LocallyConstant X R) :
    P X ⟶ (D : CondensedAb.{u}).obj where
  app W := ModuleCat.ofHom (Finsupp.linearCombination R
    (fun f : ULift.{u + 1} (W.unop ⟶ X) => a.comap f.down.hom.hom))
  naturality W V g := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro f
    apply LinearMap.ext
    intro r
    change (Finsupp.linearCombination R (fun t : ULift.{u + 1} (V.unop ⟶ X) =>
      a.comap t.down.hom.hom)) (Finsupp.mapDomain (fun t : ULift.{u + 1} (W.unop ⟶ X) =>
        ULift.up (g.unop ≫ t.down)) (Finsupp.single (ULift.up f.down) r)) =
      (Finsupp.linearCombination R (fun t : ULift.{u + 1} (W.unop ⟶ X) =>
        a.comap t.down.hom.hom) (Finsupp.single (ULift.up f.down) r)).comap g.unop.hom.hom
    simp only [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
    rfl

private noncomputable def test {X : CompHaus.{u}} (a : LocallyConstant X R) : F X ⟶ D :=
  ((sheafificationAdjunction J _).homEquiv (P X) D).symm (testPresheaf a)

private lemma test_gen {X W : CompHaus.{u}} (a : LocallyConstant X R) :
    (gen X).app (op W) ≫ (test a).hom.app (op W) = (testPresheaf a).app (op W) := by
  have h := ((sheafificationAdjunction J _).homEquiv (P X) D).apply_symm_apply (testPresheaf a)
  rw [Adjunction.homEquiv_unit] at h
  exact NatTrans.congr_app h (op W)

private noncomputable def evaluated {X Y : CompHaus.{u}} (s : F X ⟶ F Y)
    (a : LocallyConstant Y R) : LocallyConstant X R :=
  (s ≫ test a).hom.app (op X) ((gen X).app (op X) (basis (𝟙 X)))

private lemma evaluated_apply {X Y : CompHaus.{u}} (s : F X ⟶ F Y)
    (a : LocallyConstant Y R) (x : X) (w : (P Y).obj (op Q))
    (hw : (gen Y).app (op Q) w = s.hom.app (op Q) ((gen X).app (op Q) (basis (point x)))) :
    evaluated s a x = (show LocallyConstant Q R from (testPresheaf a).app (op Q) w) PUnit.unit := by
  have h1 := NatTrans.naturality_apply (s ≫ test a).hom (point x).op
    ((gen X).app (op X) (basis (𝟙 X)))
  have h2 := NatTrans.naturality_apply (gen X) (point x).op (basis (𝟙 X))
  have h3 : (P X).map (point x).op (basis (𝟙 X)) = basis (point x) := by
    change Finsupp.mapDomain (fun t : ULift.{u + 1} (X ⟶ X) =>
      ULift.up (point x ≫ t.down)) (Finsupp.single (ULift.up (𝟙 X)) 1) =
        Finsupp.single (ULift.up (point x)) 1
    rw [Finsupp.mapDomain_single, Category.comp_id]
  rw [h3] at h2
  rw [← h2] at h1
  change (test a).hom.app (op Q) (s.hom.app (op Q) _) =
    (D.obj.map (point x).op) (evaluated s a) at h1
  rw [← hw] at h1
  exact congrArg (fun f : LocallyConstant Q R => f PUnit.unit)
    (h1.symm.trans (ConcreteCategory.congr_hom (test_gen (W := Q) a) w))

private lemma evaluated_sum {X Y : CompHaus.{u}} (s : F X ⟶ F Y)
    (a : LocallyConstant Y R) (x : X) (w : coefficients Y)
    (hw : (gen Y).app (op Q) w = s.hom.app (op Q) ((gen X).app (op Q) (basis (point x)))) :
    evaluated s a x = w.sum (fun f r => r * a (f.down PUnit.unit)) := by
  rw [evaluated_apply s a x w hw]
  change ((Finsupp.linearCombination R
    (fun f : ULift.{u + 1} (Q.{u} ⟶ Y) => a.comap f.down.hom.hom)) w) PUnit.unit = _
  change (LocallyConstant.evalₗ R PUnit.unit) ((Finsupp.linearCombination R _) w) = _
  simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  rfl

private abbrev I := ULift.{u} (Σ n : ℕ, Fin n → Bool)
private abbrev B := Ultrafilter I.{u}

private abbrev X : CompHaus.{u} := CompHaus.of (B.{u} × B.{u})
private abbrev Y : CompHaus.{u} := CompHaus.of (Ultrafilter (I.{u} × I.{u}))
private abbrev S : Stonean.{u} := by
  have hB : ExtremallyDisconnected B.{u} := by
    apply CompactT2.Projective.extremallyDisconnected
    intro A C _ _ _ _ _ _ f g hf hg hs
    let f' : CompHaus.of B.{u} ⟶ CompHaus.of C := CompHausLike.ofHom _ ⟨f, hf⟩
    let g' : CompHaus.of A ⟶ CompHaus.of C := CompHausLike.ofHom _ ⟨g, hg⟩
    have : Epi g' := (CompHaus.epi_iff_surjective g').mpr hs
    obtain ⟨l, hl⟩ := Projective.factors f' g'
    exact ⟨l, l.hom.hom.continuous, funext fun x => ConcreteCategory.congr_hom hl x⟩
  exact Stonean.of B.{u}

private def grid (i : I.{u} × I.{u}) : X.{u} :=
  (pure i.1, pure i.2)

private lemma continuous_map {A C : Type*} (f : A → C) :
    Continuous (Ultrafilter.map f) := by
  refine ultrafilterBasis_is_basis.continuous_iff.mpr ?_
  rintro _ ⟨s, rfl⟩
  exact ultrafilter_isOpen_basic (f ⁻¹' s)

private def cover : Y.{u} ⟶ X.{u} :=
  CompHausLike.ofHom _ ⟨fun v => (v.map Prod.fst, v.map Prod.snd),
    (continuous_map Prod.fst).prodMk (continuous_map Prod.snd)⟩

private lemma cover_pure (i : I.{u} × I.{u}) :
    cover (pure i : Y.{u}) = grid i := by
  change ((pure i : Ultrafilter _).map Prod.fst, (pure i : Ultrafilter _).map Prod.snd) = _
  simp [grid, Ultrafilter.map_pure]

private lemma cover_fiber (v : Y.{u}) (i : I.{u} × I.{u}) (h : cover v = grid i) :
    v = pure i := by
  have h₁ : Prod.fst ⁻¹' {i.1} ∈ (v : Ultrafilter _) := by
    change {i.1} ∈ (v : Ultrafilter _).map Prod.fst
    rw [show (v : Ultrafilter _).map Prod.fst = pure i.1 from congrArg Prod.fst h]
    simp
  have h₂ : Prod.snd ⁻¹' {i.2} ∈ (v : Ultrafilter _) := by
    change {i.2} ∈ (v : Ultrafilter _).map Prod.snd
    rw [show (v : Ultrafilter _).map Prod.snd = pure i.2 from congrArg Prod.snd h]
    simp
  have hh : {i} ∈ (v : Ultrafilter _) := Filter.mem_of_superset (Filter.inter_mem h₁ h₂) (by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact Set.mem_singleton_iff.mpr (Prod.ext (Set.mem_singleton_iff.mp hx)
      (Set.mem_singleton_iff.mp hy)))
  obtain ⟨j, hj, hj'⟩ := (v : Ultrafilter _).eq_pure_of_finite_mem (Set.finite_singleton i) hh
  simpa only [Set.mem_singleton_iff.mp hj] using hj'

private lemma cover_surj : Function.Surjective (cover : Y.{u} ⟶ X.{u}) := by
  have hd : DenseRange (grid : I.{u} × I.{u} → X.{u}) :=
    denseRange_pure.prodMap denseRange_pure
  have hr : DenseRange (cover : Y.{u} → X.{u}) := hd.mono (by
    rintro x ⟨i, rfl⟩
    exact ⟨pure i, cover_pure i⟩)
  have hc : IsClosed (Set.range (cover : Y.{u} → X.{u})) :=
    (isCompact_range cover.hom.hom.continuous).isClosed
  exact Set.range_eq_univ.mp (hc.closure_eq.symm.trans hr.closure_eq)

private def initial (a : ℕ → Bool) (n : ℕ) : I.{u} :=
  ⟨⟨n, fun k => a k⟩⟩

private lemma initial_inj (a : ℕ → Bool) : Function.Injective (initial.{u} a) := by
  intro n m h
  exact congrArg (fun z : I.{u} => z.down.1) h

private def diag (a : ℕ → Bool) : Set (I.{u} × I.{u}) :=
  Set.range (fun n => (initial a n, initial a n))

private lemma diag_inter_finite {a b : ℕ → Bool} (h : a ≠ b) :
    (diag.{u} a ∩ diag b).Finite := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  refine ((Set.finite_le_nat k).image (fun n => (initial a n, initial a n))).subset ?_
  rintro _ ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  have ht := congrArg Prod.fst hm
  have hnm : m = n := congrArg (fun z : I.{u} => z.down.1) ht
  subst m
  have hh : (fun i : Fin n => b i) = (fun i : Fin n => a i) := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg ULift.down ht)).2
  refine ⟨n, ?_, rfl⟩
  exact Nat.le_of_not_gt (fun hkn => hk (congrFun hh ⟨k, hkn⟩).symm)

private lemma avoid (U : Set (Ultrafilter (I.{u} × I.{u}))) (hU : U.Countable) :
    ∃ a : ℕ → Bool, ∀ v ∈ U, (∀ i, v ≠ pure i) → diag a ∉ v := by
  classical
  obtain ⟨v, hv⟩ := Set.countable_iff_exists_subset_range.mp hU
  let good (n : ℕ) (a : ℕ → Bool) := (∀ i, v n ≠ pure i) ∧ diag a ∈ v n
  let b (n : ℕ) : ℕ → Bool :=
    if h : ∃ a, good n a then h.choose else fun _ => false
  refine ⟨fun n => !(b n n), ?_⟩
  intro w hw hn ha
  obtain ⟨n, rfl⟩ := hv hw
  have h : ∃ a, good n a := ⟨_, hn, ha⟩
  have hb : good n (b n) := by simpa only [b, dif_pos h] using h.choose_spec
  have hab : (fun n => !(b n n)) ≠ b n := by
    intro he
    have hc := congrFun he n
    cases hval : b n n <;> simp [hval] at hc
  obtain ⟨i, _, hi⟩ := (v n).eq_pure_of_finite_mem (diag_inter_finite hab)
    (Filter.inter_mem ha hb.2)
  exact hn i hi

private noncomputable def char {Z : Type*} [TopologicalSpace Z] (A : Set Z) (hA : IsClopen A) :
    LocallyConstant Z R.{u} :=
  LocallyConstant.charFn R hA

private lemma char_apply {Z : Type*} [TopologicalSpace Z] (A : Set Z) (hA : IsClopen A) (z : Z) :
    char.{u} A hA z = A.indicator (fun _ => 1) z := by
  exact congrFun (LocallyConstant.coe_charFn R hA) z

private lemma no_diag (a : ℕ → Bool) (l : LocallyConstant X.{u} R.{u})
    (hl : ∀ i j : ℕ, l (grid (initial a i, initial a j)) = if i = j then 1 else 0) : False := by
  classical
  let A : Set I.{u} := Set.range (initial a)
  have hA : A.Infinite := Set.infinite_range_of_injective (initial_inj a)
  obtain ⟨p, hp⟩ := @Filter.exists_ultrafilter_le _ (Filter.cofinite ⊓ Filter.principal A)
    hA.cofinite_inf_principal_neBot
  have hpA : A ∈ p := (hp.trans inf_le_right) (by simp)
  have hpc : (p : Filter I.{u}) ≤ Filter.cofinite := hp.trans inf_le_left
  let W := {x : X.{u} | l x = l (p, p)}
  have hW : IsOpen W := l.isLocallyConstant.isOpen_fiber _
  have hn : W ∈ 𝓝 (p, p) := hW.mem_nhds rfl
  change W ∈ 𝓝 ((p, p) : B.{u} × B.{u}) at hn
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨_, ⟨C, rfl⟩, hpC, hCU⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp hU
  obtain ⟨_, ⟨E, rfl⟩, hpE, hEV⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp hV
  have hmem : (A ∩ C ∩ E) ∈ p := Filter.inter_mem (Filter.inter_mem hpA hpC) hpE
  have hinf : (A ∩ C ∩ E).Infinite := by
    intro hfin
    have hcomp : (A ∩ C ∩ E)ᶜ ∈ p := hpc (by simpa using hfin)
    exact (Ultrafilter.compl_notMem_iff.mpr hmem) hcomp
  obtain ⟨i, hi⟩ := hinf.nonempty
  obtain ⟨j, hj, hjne⟩ := hinf.exists_notMem_finite (Set.finite_singleton i)
  obtain ⟨n, rfl⟩ := hi.1.1
  obtain ⟨m, rfl⟩ := hj.1.1
  have hm : n ≠ m := by
    intro he
    subst m
    exact hjne (Set.mem_singleton _)
  have hnn : grid (initial a n, initial a n) ∈ W :=
    hUV ⟨hCU (Ultrafilter.mem_pure.mpr hi.1.2), hEV (Ultrafilter.mem_pure.mpr hi.2)⟩
  have hnm : grid (initial a n, initial a m) ∈ W :=
    hUV ⟨hCU (Ultrafilter.mem_pure.mpr hi.1.2), hEV (Ultrafilter.mem_pure.mpr hj.2)⟩
  change l _ = l (p,p) at hnn hnm
  rw [hl, if_pos rfl] at hnn
  rw [hl, if_neg hm] at hnm
  exact one_ne_zero (hnn.trans hnm.symm)

private lemma grid_inj : Function.Injective (grid.{u}) := by
  intro i j h
  exact Prod.ext (Ultrafilter.pure_injective (congrArg Prod.fst h))
    (Ultrafilter.pure_injective (congrArg Prod.snd h))

private lemma counterexample
    (h : ∀ S T : Stonean.{u},
      Projective (OMA.S_mo_501048.freeCondensedAb (CompHaus.of (S × T)))) : False := by
  classical
  have : Projective (F X.{u}) := h S.{u} S.{u}
  have : Epi (cover.{u}) := (CompHaus.epi_iff_surjective _).mpr cover_surj
  have : Epi (push cover.{u}) := by
    change Epi (Condensed.freeAb.map (compHausToCondensed.map cover.{u}))
    let := Condensed.setAbAdjunction.isLeftAdjoint
    infer_instance
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 (F X.{u})) (push cover.{u})
  have hsec (i : I.{u} × I.{u}) : ∃ w : coefficients Y.{u},
      (gen Y).app (op Q) w = s.hom.app (op Q) ((gen X).app (op Q) (basis (point (grid i)))) :=
    surjGen Y.{u} _
  choose w hw using hsec
  let U : Set Y.{u} := ⋃ i, (fun f : ULift.{u + 1} (Q.{u} ⟶ Y.{u}) => f.down PUnit.unit) ''
    ((w i).support : Set (ULift.{u + 1} (Q.{u} ⟶ Y.{u})))
  have hU : U.Countable := Set.countable_iUnion fun i =>
    (((w i).support.finite_toSet).image _).countable
  obtain ⟨a, ha⟩ := avoid U hU
  let c : LocallyConstant Y.{u} R.{u} :=
    char {v | diag a ∈ v} ⟨ultrafilter_isClosed_basic _, ultrafilter_isOpen_basic _⟩
  let A : Set X.{u} := grid '' diag a
  let χ : X.{u} → R.{u} := A.indicator (fun _ => 1)
  have hχ (v : Y.{u}) (hv : v ∈ U) :
      c v = χ (cover v) := by
    rw [show c v = (if diag a ∈ v then 1 else 0) by
      exact char_apply ({z : Y.{u} | diag a ∈ z})
        ⟨ultrafilter_isClosed_basic _, ultrafilter_isOpen_basic _⟩ v]
    change (if diag a ∈ v then 1 else 0) = if cover v ∈ A then 1 else 0
    have H : diag a ∈ v ↔ cover v ∈ A := by
      constructor
      · intro hd
        obtain ⟨j, rfl⟩ : ∃ j, v = pure j := by
          by_contra hn
          exact ha v hv (fun j hj => hn ⟨j, hj⟩) hd
        exact ⟨j, Ultrafilter.mem_pure.mp hd, (cover_pure j).symm⟩
      · rintro ⟨j, hj, hEq⟩
        rw [cover_fiber v j hEq.symm]
        exact Ultrafilter.mem_pure.mpr hj
    simp only [H]
  have hval (i : I.{u} × I.{u}) : evaluated s c (grid i) = χ (grid i) := by
    rw [evaluated_sum s c (grid i) (w i) (hw i)]
    let g (f : ULift.{u + 1} (Q.{u} ⟶ Y.{u})) :
        ULift.{u + 1} (Q.{u} ⟶ X.{u}) := ULift.up (f.down ≫ cover)
    let weight (f : ULift.{u + 1} (Q.{u} ⟶ X.{u})) (r : R.{u}) :=
      r * χ (f.down PUnit.unit)
    calc
      _ = (w i).sum (fun f r => weight (g f) r) := by
        apply Finset.sum_congr rfl
        intro f hf
        exact congrArg (fun z => w i f * z)
          (hχ _ (Set.mem_iUnion.mpr ⟨i, f, hf, rfl⟩))
      _ = (Finsupp.mapDomain g (w i)).sum weight := by
        rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      _ = χ (grid i) := by
        rw [show Finsupp.mapDomain g (w i) = basis (point (grid i)) from
          push_coefficients cover s hs (grid i) (w i) (hw i)]
        change (Finsupp.single (ULift.up (point (grid i))) 1).sum weight = _
        rw [Finsupp.sum_single_index (zero_mul _)]
        exact one_mul _
  refine no_diag a (evaluated s c) fun i j => ?_
  rw [hval]
  change (if grid (initial a i, initial a j) ∈ A then 1 else 0) =
    if i = j then 1 else 0
  have H : grid (initial a i, initial a j) ∈ A ↔ i = j := by
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hn⟩
      have hh := grid_inj hn
      exact ((initial_inj a) (congrArg Prod.fst hh)).symm.trans
        ((initial_inj a) (congrArg Prod.snd hh))
    · rintro rfl
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  simp only [H]

end OMA.Mo501048

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501048.main) :=
  OMA.Mo501048.counterexample
