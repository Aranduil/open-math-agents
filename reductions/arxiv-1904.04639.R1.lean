import OMAStatements.S_arxiv_1904_04639

namespace OMA.R_arxiv_1904_04639_R1

open OMA.S_arxiv_1904_04639 Filter

/-- Geometric input. In the nonhyperbolic case, seek arbitrarily large
finite sets routing every ordered pair inside the set with congestion
at most a fixed multiple of the size to the power three halves.
The routes may be any connected supports containing the endpoints. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], FinitelyPresented G →
    ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
      ¬ FourPointHyperbolic (cayleyGraph S) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ A : Finset G, N < A.card ∧
        ∃ P : A × A → Set G,
          (∀ i, P i ⊆ (A : Set G) ∧ i.1.val ∈ P i ∧ i.2.val ∈ P i ∧
            ((cayleyGraph S).induce (P i)).Connected) ∧
          ∀ z ∈ A, (({i | z ∈ P i} : Set (A × A)).ncard : ℝ) ≤
            C * A.card * Real.sqrt A.card

/-- Finite congestion inequality. At least half the ordered pairs
must meet a balanced separator, counting pairs with a deleted endpoint. -/
def H2 : Prop :=
  ∀ (V : Type) (X : SimpleGraph V) (A D : Finset V), BalancedSeparator X A D →
    ∀ (P : A × A → Set V) (L : ℝ),
      (∀ i, P i ⊆ (A : Set V) ∧ i.1.val ∈ P i ∧ i.2.val ∈ P i ∧
        (X.induce (P i)).Connected) →
      (∀ z ∈ A, (({i | z ∈ P i} : Set (A × A)).ncard : ℝ) ≤ L) →
      (A.card : ℝ)^2 ≤ 2 * D.card * L

lemma deleteAll {V : Type} (X : SimpleGraph V) (A : Finset V) :
    BalancedSeparator X A A := by
  refine ⟨Finset.Subset.refl _, fun v => ?_⟩
  exact (v.property.2 v.property.1).elim

lemma smallCut {V : Type} (X : SimpleGraph V) (A : Finset V) :
    ∃ D, BalancedSeparator X A D ∧ D.card ≤ separation X A.card := by
  have att (B : Finset V) : ∃ D, BalancedSeparator X B D ∧ D.card = cutSize X B :=
    Nat.sInf_mem (s := {k | ∃ D, BalancedSeparator X B D ∧ D.card = k})
      ⟨B.card, B, deleteAll X B, rfl⟩
  obtain ⟨D, hd, he⟩ := att A
  refine ⟨D, hd, he.le.trans ?_⟩
  unfold separation
  apply le_csSup _ (show cutSize X A ∈ {k | ∃ B : Finset V,
    B.card ≤ A.card ∧ cutSize X B = k} from ⟨A, le_rfl, rfl⟩)
  refine ⟨A.card, ?_⟩
  rintro k ⟨B, hb, rfl⟩
  obtain ⟨E, hE, heq⟩ := att B
  exact heq.ge.trans ((Finset.card_le_card hE.1).trans hb)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1904_04639.main := by
  intro routes count G _ fp S gen small
  by_contra bad
  obtain ⟨C, hc, large⟩ := routes G fp S gen bad
  obtain ⟨N, hN⟩ := eventually_atTop.1 (small.bound (show 0 < 1 / (4 * C) by positivity))
  obtain ⟨A, ha, P, hp, load⟩ := large N
  obtain ⟨D, hd, hdle⟩ := smallCut (cayleyGraph S) A
  have h := hN A.card ha.le
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have d : (D.card : ℝ) ≤ 1 / (4 * C) * Real.sqrt A.card :=
    (Nat.cast_le.mpr hdle).trans h
  have pos : 0 < (A.card : ℝ) := by exact_mod_cast (Nat.zero_le N).trans_lt ha
  have bound := calc
    (A.card : ℝ)^2 ≤ 2 * D.card * (C * A.card * Real.sqrt A.card) :=
      count G _ A D hd P _ hp load
    _ ≤ 2 * (1 / (4 * C) * Real.sqrt A.card) * (C * A.card * Real.sqrt A.card) := by
      gcongr
    _ = (A.card : ℝ)^2 / 2 := by
      field_simp
      nlinarith [Real.sq_sqrt pos.le]
  nlinarith

end OMA.R_arxiv_1904_04639_R1
