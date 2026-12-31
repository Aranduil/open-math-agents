import OMAReductions.R_mo_291268_R1


namespace StableTower

private abbrev Ω := AlgebraicClosure ℚ

def HasCoefficients (W : WeierstrassCurve Ω) (L : IntermediateField ℚ Ω) : Prop :=
  W.a₁ ∈ L ∧ W.a₂ ∈ L ∧ W.a₃ ∈ L ∧ W.a₄ ∈ L ∧ W.a₆ ∈ L

/-- Each finite stage has a proper finite extension preserving the affine points of the
elliptic curves in a specified finite family that are already defined over that stage. -/
def OneStep : Prop :=
  ∀ (L : IntermediateField ℚ Ω), FiniteDimensional ℚ L →
    ∀ Ws : Finset (WeierstrassCurve Ω),
      ∃ M : IntermediateField ℚ Ω, L < M ∧ FiniteDimensional ℚ M ∧
        ∀ W ∈ Ws, W.IsElliptic → HasCoefficients W L →
          ∀ ⦃x y : Ω⦄, x ∈ M → y ∈ M → W.toAffine.Equation x y → x ∈ L ∧ y ∈ L

private theorem countable_algebraic_closure_rat : Countable Ω := by
  apply Set.countable_univ_iff.mp
  have h : {x : Ω | IsAlgebraic ℚ x} = Set.univ :=
    Set.eq_univ_of_forall fun x => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
  rw [← h]
  exact Algebraic.countable ℚ Ω

private theorem exists_curve_enumeration :
    ∃ e : ℕ → WeierstrassCurve Ω, Function.Surjective e := by
  have : Countable Ω := countable_algebraic_closure_rat
  have : Countable (WeierstrassCurve Ω) :=
    Function.Injective.countable
      (f := fun W : WeierstrassCurve Ω => (W.a₁, W.a₂, W.a₃, W.a₄, W.a₆))
      (by rintro ⟨a₁, a₂, a₃, a₄, a₆⟩ ⟨b₁, b₂, b₃, b₄, b₆⟩ h
          simpa only [Prod.mk.injEq, WeierstrassCurve.mk.injEq] using h)
  exact exists_surjective_nat _

/-- Applying `OneStep` to growing prefixes of all Weierstrass curves gives an
infinite-degree field in which each elliptic curve's affine points stabilize at a finite stage. -/
theorem stable_tower (h : OneStep) :
    ∃ K : IntermediateField ℚ Ω, ¬ FiniteDimensional ℚ K ∧
      ∀ W : WeierstrassCurve Ω, HasCoefficients W K → W.IsElliptic →
        ∃ L : IntermediateField ℚ Ω, L ≤ K ∧ FiniteDimensional ℚ L ∧
          HasCoefficients W L ∧ ∀ ⦃x y : Ω⦄,
            x ∈ K → y ∈ K → W.toAffine.Equation x y → x ∈ L ∧ y ∈ L := by
  classical
  obtain ⟨enumerate, hEnumerate⟩ := exists_curve_enumeration
  let family (n : ℕ) := (Finset.range (n + 1)).image enumerate
  let next (n : ℕ) (L : {L : IntermediateField ℚ Ω // FiniteDimensional ℚ L}) :=
    h L.1 L.2 (family n)
  let stages : ℕ → {L : IntermediateField ℚ Ω // FiniteDimensional ℚ L} :=
    Nat.rec ⟨⊥, (IntermediateField.botEquiv ℚ Ω).symm.toLinearEquiv.finiteDimensional⟩
      fun n L => ⟨(next n L).choose, (next n L).choose_spec.2.1⟩
  let F (n : ℕ) := (stages n).1
  have step (n : ℕ) := (next n (stages n)).choose_spec
  have increasing : StrictMono F := strictMono_nat_of_lt_succ fun n => (step n).1
  let K := ⨆ n, F n
  have leK (n : ℕ) : F n ≤ K := le_iSup F n
  have memStage {z : Ω} (hz : z ∈ K) : ∃ n, z ∈ F n := by
    change z ∈ (↑(⨆ n, F n) : Set Ω) at hz
    rw [IntermediateField.coe_iSup_of_directed increasing.monotone.directed_le] at hz
    exact Set.mem_iUnion.mp hz
  refine ⟨K, ?_, ?_⟩
  · intro hK
    have : FiniteDimensional ℚ K := hK
    have rankIncreasing : StrictMono (fun n => Module.finrank ℚ (F n)) := by
      apply strictMono_nat_of_lt_succ
      intro n
      have : FiniteDimensional ℚ (F (n + 1)) := (stages (n + 1)).2
      exact lt_of_not_ge fun hRank => (increasing (Nat.lt_succ_self n)).ne
        (IntermediateField.eq_of_le_of_finrank_le (increasing.monotone (Nat.le_succ n)) hRank)
    let n := Module.finrank ℚ K + 1
    have hlower : n ≤ Module.finrank ℚ (F n) := rankIncreasing.le_apply
    have hupper := IntermediateField.finrank_le_of_le_right (leK n)
    omega
  · intro W hW hElliptic
    obtain ⟨i, hi⟩ := hEnumerate W
    obtain ⟨n₁, h₁⟩ := memStage hW.1
    obtain ⟨n₂, h₂⟩ := memStage hW.2.1
    obtain ⟨n₃, h₃⟩ := memStage hW.2.2.1
    obtain ⟨n₄, h₄⟩ := memStage hW.2.2.2.1
    obtain ⟨n₆, h₆⟩ := memStage hW.2.2.2.2
    let n := max i (max n₁ (max n₂ (max n₃ (max n₄ n₆))))
    have coeffsAt (m : ℕ) (hm : n ≤ m) : HasCoefficients W (F m) := by
      dsimp [n] at hm
      exact ⟨increasing.monotone (by omega) h₁, increasing.monotone (by omega) h₂,
        increasing.monotone (by omega) h₃, increasing.monotone (by omega) h₄,
        increasing.monotone (by omega) h₆⟩
    refine ⟨F n, leK n, (stages n).2, coeffsAt n le_rfl, ?_⟩
    intro x y hx hy heq
    have descend (m : ℕ) (hm : n ≤ m) :
        x ∈ F m → y ∈ F m → x ∈ F n ∧ y ∈ F n := by
      induction m, hm using Nat.le_induction with
      | base => exact And.intro
      | succ m hm ih =>
        intro hx' hy'
        have hFamily : W ∈ family m := by
          refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, hi⟩
          dsimp [n] at hm
          omega
        obtain ⟨hx'', hy''⟩ :=
          (step m).2.2 W hFamily hElliptic (coeffsAt m hm) hx' hy' heq
        exact ih hx'' hy''
    obtain ⟨nx, hnx⟩ := memStage hx
    obtain ⟨ny, hny⟩ := memStage hy
    exact descend (max n (max nx ny)) (by omega) (increasing.monotone (by omega) hnx)
      (increasing.monotone (by omega) hny)

end StableTower

open Classical in
theorem OMA.solution : OMA.R_mo_291268_R1.H1 := by
  exact StableTower.stable_tower
