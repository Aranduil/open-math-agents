import OMAStatements.S_mo_450420
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.R_mo_450420_R1

open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_450420

/-- A proper direct image with non-torsion degree zero. The maps into F exhibit
the coproduct by its universal property in each degree. -/
def H1 : Prop :=
  ∃ (X Y : Scheme.{0}) (f : X ⟶ Y) (_ : IsProper f)
    (C : ℕ → CochainComplex (AbSh X) ℤ)
    (F : CochainComplex (AbSh X) ℤ) (ι : ∀ i, C i ⟶ F)
    (_ : ∀ n, Nonempty (IsColimit (Cofan.mk (F.X n) (fun i => (ι i).f n) :
      Cofan (fun i => (C i).X n))))
    (I : CochainComplex (AbSh X) ℤ) (r : F ⟶ I),
    (∀ i : ℕ, Nat.factorial (i + 2) • 𝟙 (C i) = 0) ∧
    QuasiIso r ∧ I.IsKInjective ∧
    ¬ IsTorsionSheaf
      ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology 0)

/-- The bounded-below torsion theorem in degree zero. -/
def H2 : Prop :=
  ∀ (X Y : Scheme.{0}) (f : X ⟶ Y), IsProper f →
    ∀ I : CochainComplex (AbSh X) ℤ, I.IsKInjective →
      (∀ n : ℤ, IsTorsionSheaf (I.homology n)) →
      (∃ N : ℤ, ∀ n < N, IsZero (I.homology n)) →
      IsTorsionSheaf
        ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology 0)

/-- Detection on a base where proper fiber cohomology preserves torsion. -/
def H3 : Prop :=
  ∀ (X Y : Scheme.{0}) (f : X ⟶ Y), IsProper f →
    ∀ A : AbSh Y, ¬ IsTorsionSheaf A →
      ∃ (Y' : Scheme.{0}) (g : Y' ⟶ Y),
        ¬ IsTorsionSheaf ((inverseImage g).obj A) ∧
        ∀ J : CochainComplex (AbSh (pullback f g)) ℤ,
          J.IsKInjective →
          (∀ n : ℤ, IsTorsionSheaf (J.homology n)) →
          IsTorsionSheaf
            ((((pushforward (pullback.snd f g)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj J).homology 0)

/-- Exact pullback, preservation of torsion, and K-injective resolutions. -/
def H4 : Prop :=
  ∀ (T S : Scheme.{0}) (h : T ⟶ S),
    (∀ (K : CochainComplex (AbSh S) ℤ) (n : ℤ),
      Nonempty
        ((((inverseImage h).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n ≅
          (inverseImage h).obj (K.homology n))) ∧
    (∀ B : AbSh S, IsTorsionSheaf B → IsTorsionSheaf ((inverseImage h).obj B)) ∧
    (∀ K : CochainComplex (AbSh S) ℤ,
      ∃ (J : CochainComplex (AbSh T) ℤ)
        (j : ((inverseImage h).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ J),
        QuasiIso j ∧ J.IsKInjective)

section

variable {X : Scheme.{0}} {A B : AbSh X}

private theorem torsionMono (u : A ⟶ B) [Mono u] (h : IsTorsionSheaf B) :
    IsTorsionSheaf A := by
  intro U x
  obtain ⟨S, hs, ht⟩ := h U (u.hom.app _ x)
  refine ⟨S, hs, ?_⟩
  intro V i hi
  obtain ⟨m, hm, he⟩ := ht i hi
  refine ⟨m, hm, ?_⟩
  have : Mono u.hom := (sheafToPresheaf _ _).map_mono u
  have hu : Mono (u.hom.app (Opposite.op V)) :=
    ((evaluation _ _).obj (Opposite.op V)).map_mono u.hom
  apply (AddCommGrpCat.mono_iff_injective _).mp hu
  rw [map_nsmul, map_zero, NatTrans.naturality_apply]
  exact he

private theorem localEpi (u : A ⟶ B) [Epi u] : Sheaf.IsLocallySurjective u := by
  exact (Sheaf.isLocallySurjective_iff_epi' _ u).2 inferInstance

private theorem torsionEpi (u : A ⟶ B) [Epi u] (h : IsTorsionSheaf A) :
    IsTorsionSheaf B := by
  intro U x
  let S : Sieve U :=
    { arrows := fun _ i => ∃ m : ℕ, 0 < m ∧ m • B.obj.map i.op x = 0
      downward_closed := by
        rintro V W i ⟨m, hm, he⟩ k
        refine ⟨m, hm, ?_⟩
        rw [op_comp, B.obj.map_comp, ConcreteCategory.comp_apply,
          ← map_nsmul, he, map_zero] }
  refine ⟨S, ?_, fun _ _ hi => hi⟩
  apply X.smallEtaleTopology.transitive (localEpi u |>.imageSieve_mem x)
  rintro V i ⟨y, hy⟩
  obtain ⟨T, ht, hk⟩ := h V y
  refine X.smallEtaleTopology.superset_covering ?_ ht
  intro W k hkw
  obtain ⟨m, hm, he⟩ := hk k hkw
  change ∃ m : ℕ, 0 < m ∧ m • B.obj.map (k ≫ i).op x = 0
  refine ⟨m, hm, ?_⟩
  rw [op_comp, B.obj.map_comp, ConcreteCategory.comp_apply, ← hy,
    ← NatTrans.naturality_apply, ← map_nsmul, he, map_zero]

end

-- A quotient by the torsion subgroup vanishes if it vanishes on every summand.
private theorem groupSum (D : ℕ → AddCommGrpCat.{0}) (P : AddCommGrpCat.{0})
    (ι : ∀ i, D i ⟶ P) (hc : IsColimit (Cofan.mk P ι))
    (hd : ∀ i, Nat.factorial (i + 2) • 𝟙 (D i) = 0) (x : P) :
    ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  let T := AddCommGroup.torsion P
  let q : P ⟶ AddCommGrpCat.of (P ⧸ T) := AddCommGrpCat.ofHom (QuotientAddGroup.mk' T)
  have hq : q = 0 := by
    apply hc.hom_ext
    rintro ⟨i⟩
    change ι i ≫ q = ι i ≫ 0
    rw [comp_zero]
    ext y
    change QuotientAddGroup.mk' T (ι i y) = 0
    apply (QuotientAddGroup.eq_zero_iff _).2
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨_, Nat.factorial_pos (i + 2), ?_⟩
    rw [← map_nsmul]
    have hy : Nat.factorial (i + 2) • y = 0 :=
      ConcreteCategory.congr_hom (hd i) y
    rw [hy, map_zero]
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mp
  change x ∈ T
  exact (QuotientAddGroup.eq_zero_iff _).1 (ConcreteCategory.congr_hom hq x)

-- Before sheafification, evaluation computes the coproduct in abelian groups.
private theorem sheafSum {X : Scheme.{0}} (D : ℕ → AbSh X) (P : AbSh X)
    (ι : ∀ i, D i ⟶ P) (hc : IsColimit (Cofan.mk P ι))
    (hd : ∀ i, Nat.factorial (i + 2) • 𝟙 (D i) = 0) : IsTorsionSheaf P := by
  let J := X.smallEtaleTopology
  let E := fun i => (D i).obj
  let v : (∐ E) ⟶ P.obj := Sigma.desc (fun i => (ι i).hom)
  let Q := (presheafToSheaf J AddCommGrpCat.{0}).obj (∐ E)
  let u : Q ⟶ P := ⟨sheafifyLift J v P.property⟩
  have fac : toSheafify J (∐ E) ≫ u.hom = v := toSheafify_sheafifyLift J v P.property
  have : Epi u := by
    constructor
    intro Z a b hab
    apply hc.hom_ext
    rintro ⟨i⟩
    apply Sheaf.hom_ext
    change (ι i).hom ≫ a.hom = (ι i).hom ≫ b.hom
    have hi : Sigma.ι E i ≫ v = (ι i).hom := Sigma.ι_desc _ _
    have hw : u.hom ≫ a.hom = u.hom ≫ b.hom := congrArg (fun w => w.hom) hab
    rw [← hi, ← fac, Category.assoc, Category.assoc, Category.assoc, hw, Category.assoc]
  apply torsionEpi u
  intro U x
  refine ⟨_, Presheaf.imageSieve_mem J (toSheafify J (∐ E)) x, ?_⟩
  rintro V k ⟨y, hy⟩
  let ev := (evaluation X.Etaleᵒᵖ AddCommGrpCat.{0}).obj (Opposite.op V)
  have he := isColimitCofanMkObjOfIsColimit ev E _ (coproductIsCoproduct E)
  have hk : ∀ i, Nat.factorial (i + 2) • 𝟙 (ev.obj (E i)) = 0 := by
    intro i
    let G := sheafToPresheaf J AddCommGrpCat.{0} ⋙ ev
    have h := congrArg G.map (hd i)
    rw [G.map_nsmul, G.map_id, G.map_zero] at h
    exact h
  obtain ⟨m, hm, hy'⟩ := groupSum _ _ _ he hk y
  refine ⟨m, hm, ?_⟩
  rw [← hy, ← map_nsmul, hy', map_zero]

private theorem subquotient {D : Type 1} [Category.{1} D] [Abelian D]
    (F : CochainComplex D ℤ) (n : ℤ) :
    ∃ (Z : D) (i : Z ⟶ F.X n) (q : Z ⟶ F.homology n), Mono i ∧ Epi q :=
  ⟨F.cycles n, F.iCycles n, F.homologyπ n, inferInstance, inferInstance⟩

private theorem sumHomology {X : Scheme.{0}} (C : ℕ → CochainComplex (AbSh X) ℤ)
    (F : CochainComplex (AbSh X) ℤ) (ι : ∀ i, C i ⟶ F)
    (hc : ∀ n, Nonempty (IsColimit (Cofan.mk (F.X n) (fun i => (ι i).f n) :
      Cofan (fun i => (C i).X n))))
    (hC : ∀ i, Nat.factorial (i + 2) • 𝟙 (C i) = 0) (n : ℤ) :
    IsTorsionSheaf (F.homology n) := by
  obtain ⟨he⟩ := hc n
  obtain ⟨Z, i, q, hi, hq⟩ := subquotient F n
  apply torsionEpi q
  apply torsionMono i
  refine sheafSum (fun i => (C i).X n) (F.X n) (fun i => (ι i).f n) he ?_
  intro i
  let G := HomologicalComplex.eval (AbSh X) (ComplexShape.up ℤ) n
  have h := congrArg G.map (hC i)
  rw [G.map_nsmul, G.map_id, G.map_zero] at h
  exact h

private theorem transfer {X : Scheme.{0}} {K L : CochainComplex (AbSh X) ℤ}
    (u : K ⟶ L) [QuasiIso u] (h : ∀ n, IsTorsionSheaf (K.homology n)) (n : ℤ) :
    IsTorsionSheaf (L.homology n) :=
  torsionMono (inv (HomologicalComplex.homologyMap u n)) (h n)

private theorem incompatible {X : Scheme.{0}} {K L : CochainComplex (AbSh X) ℤ}
    (hK : ¬ IsTorsionSheaf (K.homology 0)) (hL : IsTorsionSheaf (L.homology 0))
    (u : K ⟶ L) : ¬ QuasiIso u := by
  intro hu
  exact hK (torsionMono (HomologicalComplex.homologyMap u 0) hL)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_450420.main := by
  rintro ⟨X, Y, f, hf, C, F, ι, hc, I, r, hC, hr, hI, hA⟩ hb hd hp
  have ht := sumHomology C F ι hc hC
  have hi := transfer r ht
  have tail : ∀ N : ℤ, ∃ n < N, ¬ IsZero (F.homology n) := by
    intro N
    by_contra! hz
    apply hA
    refine hb X Y f hf I hI hi ⟨N, fun n hn => ?_⟩
    exact (hz n hn).of_iso (asIso (HomologicalComplex.homologyMap r n)).symm
  obtain ⟨Y', g, hg, hfiber⟩ := hd X Y f hf _ hA
  obtain ⟨he, htors, hres⟩ := hp _ _ (pullback.fst f g)
  obtain ⟨J, j, hj, hJ⟩ := hres I
  refine ⟨X, Y, Y', f, g, hf, F, I, r, J, j, ht, tail, hr, hI, hj, hJ, ?_⟩
  apply incompatible
  · obtain ⟨e⟩ := (hp _ _ g).1
      (((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) 0
    exact fun h => hg (torsionMono e.inv h)
  · apply hfiber J hJ
    apply transfer j
    intro n
    obtain ⟨e⟩ := he I n
    exact torsionMono e.hom (htors _ (hi n))

end OMA.R_mo_450420_R1
