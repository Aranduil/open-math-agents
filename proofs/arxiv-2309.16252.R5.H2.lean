import OMAReductions.R_arxiv_2309_16252_R5
namespace PerfectDiagonal
open Function MatrixGroups

/-- A generating set of cardinality at most d gives an epimorphism from the d-generator free group. -/
theorem free_cover {G : Type*} [Group G] {d : ℕ} {s : Finset G} (hs : s.card ≤ d)
    (hg : Subgroup.closure (s : Set G) = ⊤) : ∃ f : FreeGroup (Fin d) →* G, Surjective f := by
  classical
  let e := s.equivFin
  let a (i : Fin d) : G := if h : i.val < s.card then (e.symm ⟨i.val,h⟩).val else 1
  refine ⟨FreeGroup.lift a, FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr ?_⟩
  apply top_unique
  rw [← hg]
  apply Subgroup.closure_mono
  intro x hx
  let j := e ⟨x,hx⟩
  exact ⟨⟨j.val,lt_of_lt_of_le j.isLt hs⟩, by simp [a,j,e]⟩

/-- S and T give a reference marking on SL₂(ℤ) in every rank d ≥ 2. -/
theorem modular_marking {d : ℕ} (hd : 2 ≤ d) : ∃ g : FreeGroup (Fin d) →* SL(2, ℤ), Surjective g := by
  classical
  apply free_cover (s := {ModularGroup.S,ModularGroup.T})
  · exact (Finset.card_insert_le _ _).trans (by simpa using hd)
  · simpa using SpecialLinearGroup.SL2Z_generators

end PerfectDiagonal
open scoped MatrixGroups

namespace PerfectDiagonal

/-- Entrywise reduction of a determinant-one integral matrix modulo `p`. -/
def reduceSL (p : ℕ) : SL(2, ℤ) →* SL(2, ZMod p) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))

@[simp] theorem reduceSL_apply (p : ℕ) (A : SL(2, ℤ)) (i j : Fin 2) :
    reduceSL p A i j = (A i j : ZMod p) := rfl

/-- Entrywise reduction modulo `p` followed by quotienting out the center. -/
def reducePSL (p : ℕ) : SL(2, ℤ) →* PSL(2, ZMod p) :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ZMod p))).comp (reduceSL p)

@[simp] theorem reducePSL_apply (p : ℕ) (A : SL(2, ℤ)) :
    reducePSL p A = QuotientGroup.mk (reduceSL p A) := rfl

private theorem reduceSL_transvection (p : ℕ) {i j : Fin 2} (hij : i ≠ j) (a : ℤ) :
    reduceSL p (Matrix.SpecialLinearGroup.transvection hij a) =
      Matrix.SpecialLinearGroup.transvection hij (a : ZMod p) := by
  apply Subtype.ext
  change (Int.castRingHom (ZMod p)).mapMatrix
    (1 + Matrix.single i j a) = 1 + Matrix.single i j (a : ZMod p)
  rw [map_add, map_one]
  exact congrArg (1 + ·) (Matrix.map_single i j a (Int.castRingHom (ZMod p)))

theorem reduceSL_surjective (p : ℕ) [Fact p.Prime] : Function.Surjective (reduceSL p) := by
  intro A
  induction A using Matrix.SL2.transvection_induction with
  | htransvec i j hij a =>
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
      exact ⟨Matrix.SpecialLinearGroup.transvection hij b, reduceSL_transvection p hij b⟩
  | hmul A B hA hB =>
      obtain ⟨X, rfl⟩ := hA
      obtain ⟨Y, rfl⟩ := hB
      exact ⟨X * Y, map_mul (reduceSL p) X Y⟩

theorem reducePSL_surjective (p : ℕ) [Fact p.Prime] : Function.Surjective (reducePSL p) :=
  (QuotientGroup.mk'_surjective _).comp (reduceSL_surjective p)

theorem psl_simple (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : IsSimpleGroup PSL(2, ZMod p) :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; omega)
end PerfectDiagonal

namespace PerfectDiagonal

private abbrev SurjectiveHom (A S : Type*) [Group A] [Group S] :=
  {f : A →* S // Function.Surjective f}

private def precomposeSurjectiveHom {A B S : Type*} [Group A] [Group B] [Group S]
    (p : A →* B) (hp : Function.Surjective p) : SurjectiveHom B S ↪ SurjectiveHom A S where
  toFun f := ⟨f.val.comp p, f.property.comp hp⟩
  inj' := by
    intro f g h
    apply Subtype.ext
    ext b
    obtain ⟨a, rfl⟩ := hp b
    exact DFunLike.congr_fun (congrArg Subtype.val h) a

/-- If every surjection from `F` to `S` factors through the quotient `q`, then it
also factors through any quotient of `F` that surjects onto the codomain of `q`.
The maps from `F` to `S` must form a finite type. -/
theorem surjective_hom_factors_of_finite
    {F D Γ S : Type*} [Group F] [Group D] [Group Γ] [Group S] [Finite (F →* S)]
    (q : F →* D) (hq : Function.Surjective q)
    (π : F →* Γ) (hπ : Function.Surjective π)
    (r : Γ →* D) (hr : Function.Surjective r)
    (hfactor : ∀ f : F →* S, Function.Surjective f → ∃ g : D →* S, g.comp q = f)
    (f : F →* S) (hf : Function.Surjective f) :
    ∃ g : Γ →* S, Function.Surjective g ∧ g.comp π = f := by
  let preQ := precomposeSurjectiveHom (S := S) q hq
  have hpreQ : Function.Surjective preQ := by
    intro φ
    obtain ⟨g, hg⟩ := hfactor φ.val φ.property
    have hgSurj : Function.Surjective g := by
      intro s
      obtain ⟨x, hx⟩ := φ.property s
      exact ⟨q x, (DFunLike.congr_fun hg x).trans hx⟩
    exact ⟨⟨g, hgSurj⟩, Subtype.ext hg⟩
  let e := Equiv.ofBijective preQ ⟨preQ.injective, hpreQ⟩
  let toGamma := e.symm.toEmbedding.trans (precomposeSurjectiveHom (S := S) r hr)
  let toF := precomposeSurjectiveHom (S := S) π hπ
  -- The two injections compose to an injective endomap of the finite set of surjections.
  have hsurj : Function.Surjective (toGamma.trans toF) :=
    Finite.surjective_of_injective (toGamma.trans toF).injective
  obtain ⟨φ, hφ⟩ := hsurj ⟨f, hf⟩
  exact ⟨(toGamma φ).val, (toGamma φ).property, congrArg Subtype.val hφ⟩

/-- Marked quotient factorization for a free group on a finite set. -/
theorem freeGroup_surjective_hom_factors
    {ι D Γ S : Type*} [Finite ι] [Group D] [Group Γ] [Group S] [Finite S]
    (q : FreeGroup ι →* D) (hq : Function.Surjective q)
    (π : FreeGroup ι →* Γ) (hπ : Function.Surjective π)
    (r : Γ →* D) (hr : Function.Surjective r)
    (hfactor : ∀ f : FreeGroup ι →* S, Function.Surjective f → ∃ g : D →* S, g.comp q = f)
    (f : FreeGroup ι →* S) (hf : Function.Surjective f) :
    ∃ g : Γ →* S, Function.Surjective g ∧ g.comp π = f := by
  let : Finite (FreeGroup ι →* S) := Finite.of_equiv (ι → S) FreeGroup.lift
  exact surjective_hom_factors_of_finite q hq π hπ r hr hfactor f hf

end PerfectDiagonal
namespace PerfectDiagonal

private theorem exists_surjective_ne_one_on_last {n : ℕ} (hn : 0 < n)
    {S : Type*} [Group S] [Nontrivial S]
    (f₂ : FreeGroup (Fin 2) →* S) (hf₂ : Function.Surjective f₂) :
    ∃ f : FreeGroup (Fin (n + 1)) →* S,
      Function.Surjective f ∧ f (FreeGroup.of (Fin.last n)) ≠ 1 := by
  have hex : ∃ j : Fin 2, f₂ (FreeGroup.of j) ≠ 1 := by
    by_contra! h
    have heq : f₂ = 1 := FreeGroup.ext_hom _ _ (by simpa using h)
    obtain ⟨x, hx⟩ := exists_ne (1 : S)
    obtain ⟨w, hw⟩ := hf₂ x
    exact hx (by simpa [heq] using hw.symm)
  obtain ⟨j, hj⟩ := hex
  let idx : Fin (n + 1) → Fin 2 := Fin.lastCases 1 (fun _ => 0)
  have hidx : Function.Surjective idx := by
    intro i
    fin_cases i
    · refine ⟨Fin.castSucc ⟨0, hn⟩, ?_⟩
      simp only [idx, Fin.lastCases_castSucc]
      rfl
    · exact ⟨Fin.last n, by simp [idx]⟩
  let a := Equiv.swap (1 : Fin 2) j ∘ idx
  have ha : Function.Surjective a := (Equiv.swap (1 : Fin 2) j).surjective.comp hidx
  refine ⟨f₂.comp (FreeGroup.map a), hf₂.comp (FreeGroup.map_surjective ha), ?_⟩
  simpa [a, idx] using hj

/-- A quotient capturing all surjections onto a finite nontrivial two-generated group has
no generating finset smaller than the given free generating set. -/
theorem card_ge_of_all_epi_factor {d : ℕ} (hd : 2 ≤ d)
    {K S : Type*} [Group K] [Group S] [Finite S] [Nontrivial S]
    (f₂ : FreeGroup (Fin 2) →* S) (hf₂ : Function.Surjective f₂)
    (q : FreeGroup (Fin d) →* K) (hq : Function.Surjective q)
    (hfactor : ∀ f : FreeGroup (Fin d) →* S, Function.Surjective f →
      ∃ g : K →* S, g.comp q = f)
    {s : Finset K} (hs : Subgroup.closure (s : Set K) = ⊤) : d ≤ s.card := by
  by_contra! hlt
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨p, hp⟩ := free_cover (Nat.le_of_lt_succ hlt) hs
  let π : FreeGroup (Fin (n + 1)) →* K :=
    FreeGroup.lift (Fin.lastCases 1 (fun i => p (FreeGroup.of i)))
  have hπcomp : π.comp (FreeGroup.map Fin.castSucc) = p := by
    apply FreeGroup.ext_hom
    intro i
    simp [π]
  have hπ : Function.Surjective π := by
    intro k
    obtain ⟨x, rfl⟩ := hp k
    exact ⟨FreeGroup.map Fin.castSucc x, DFunLike.congr_fun hπcomp x⟩
  obtain ⟨f, hf, hf_last⟩ := exists_surjective_ne_one_on_last (by omega : 0 < n) f₂ hf₂
  -- Finite counting transfers the factorization property to the padded marking.
  obtain ⟨g, _, hg⟩ := freeGroup_surjective_hom_factors q hq π hπ (MonoidHom.id K)
    Function.surjective_id hfactor f hf
  apply hf_last
  rw [← hg, MonoidHom.comp_apply]
  simp [π]

end PerfectDiagonal
open PerfectDiagonal MatrixGroups
theorem OMA.solution : OMA.R_arxiv_2309_16252_R5.H2 := by
  intro d hd K _ q hq hall s hs
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := modular_marking (d := 2) (by decide)
  let S := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)
  letI : IsSimpleGroup S := psl_simple 5 (by decide)
  apply card_ge_of_all_epi_factor hd ((reducePSL 5).comp g) ((reducePSL_surjective 5).comp hg) q hq _ hs
  intro f hf
  obtain ⟨t,ht⟩ := hall f hf
  exact ⟨t,ht.symm⟩
