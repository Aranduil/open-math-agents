import OMAReductions.R_finance_matroid_buyer_pricing_R1

/-!
# Proof of `finance-matroid-buyer-pricing.R1.H2` (Tight-Set Decomposition Theorem)

Credit: @zebramaster

Proves `OMA.R_finance_matroid_buyer_pricing_R1.H2`: if `T ⊆ S` is a tight set for `(M₁, M₂)`
(i.e. `B₁ ∩ T` is a basis of `M₁.restrict T` and `B₂ ∩ T` is a basis of `M₂.restrict T` for a
basis partition `S = B₁ ⊔ B₂`), then Dütting–Végh prices `pT` on `T` and `pC` on `S \ T` combine
via `p x := if x ∈ T then pT x - K else pC x` (for sufficiently large `K > 0`) into a
Dütting–Végh price on `S`.
-/

namespace FinanceDV_H2

open OMA.S_finance_matroid_buyer_pricing
open scoped Classical

variable {α : Type}

private lemma glue {M : Matroid α} {T A B : Set α} (hT : T ⊆ M.E)
    (hA : (M.restrict T).IsBase A) (hB : (M.contract T).IsBase B) : M.IsBase (B ∪ A) := by
  rw [Matroid.isBase_restrict_iff'] at hA
  have h := (hA.contract_indep_iff.1 hB.indep).1
  refine h.isBase_of_spanning ⟨?_, h.subset_ground⟩
  rw [Matroid.closure_union_congr_right hA.closure_eq_closure]
  exact ((Matroid.contract_spanning_iff hT).1 hB.spanning).1.closure_eq

private lemma cheapest_side [Fintype α] {S T : Set α} {M₁ M₂ : Matroid α}
    (hE₁ : M₁.E = S) (hE₂ : M₂.E = S) (hTS : T ⊆ S)
    {B₁ : Set α} (hB₁ : M₁.IsBase B₁) (hBT₁ : (M₁.restrict T).IsBase (B₁ ∩ T))
    {pT pC : α → ℝ}
    (hpT : ∀ X, IsCheapestBase (M₁.restrict T) pT X → (M₂.restrict T).IsBase (T \ X))
    (hpC : ∀ X, IsCheapestBase (M₁.contract T) pC X → (M₂.contract T).IsBase ((S \ T) \ X)) :
    ∀ᶠ K : ℝ in Filter.atTop, ∀ X,
      IsCheapestBase M₁ (fun x => if x ∈ T then pT x - K else pC x) X → M₂.IsBase (S \ X) := by
  filter_upwards [Filter.eventually_all.2 fun Z : Set α × Set α => Filter.eventually_gt_atTop
    (price pT (Z.1 ∩ T) + price pC (Z.1 \ T) - (price pT (Z.2 ∩ T) + price pC (Z.2 \ T)))]
    with K hK X ⟨hX, hmin⟩
  have hp : ∀ Z, price (fun x => if x ∈ T then pT x - K else pC x) Z =
      price pT (Z ∩ T) + price pC (Z \ T) - K * (Z ∩ T).ncard := fun Z => by
    rw [Set.ncard_eq_toFinset_card', ← Set.filter_mem_univ_eq_toFinset]
    simp [price, Finset.sum_ite, Finset.filter_filter]
    ring
  have hXT : (M₁.restrict T).IsBase (X ∩ T) := by
    have hI : (M₁.restrict T).Indep (X ∩ T) :=
      Matroid.restrict_indep_iff.2 ⟨hX.indep.inter_right T, Set.inter_subset_right⟩
    obtain ⟨J, hJ, hIJ⟩ := hI.exists_isBase_superset
    rwa [Set.eq_of_subset_of_ncard_le hIJ]
    rw [hJ.ncard_eq_ncard_of_isBase hBT₁]
    by_contra! h
    have : ((X ∩ T).ncard : ℝ) + 1 ≤ (B₁ ∩ T).ncard := by exact_mod_cast h
    have := hK (B₁, X)
    have := hK (X, X)
    nlinarith [hmin B₁ hB₁, hp X, hp B₁]
  have hXC : (M₁.contract T).IsBase (X \ T) :=
    ((Matroid.isBase_restrict_iff'.1 hXT).contract_indep_iff.2
      ⟨by rw [Set.sdiff_union_inter]; exact hX.indep, Set.disjoint_sdiff_right⟩).isBase_of_spanning
      (hX.spanning.contract T)
  have hmix : ∀ Y Z, (M₁.restrict T).IsBase Y → (M₁.contract T).IsBase Z →
      price pT (X ∩ T) + price pC (X \ T) ≤ price pT Y + price pC Z := fun Y Z hY hZ => by
    have hYT : Y ⊆ T := hY.subset_ground
    have hZT : Disjoint Z T := (Set.subset_sdiff.1 hZ.subset_ground).2
    have h₁ : (Z ∪ Y) ∩ T = Y := by
      rw [Set.union_inter_distrib_right, hZT.inter_eq, Set.empty_union, Set.inter_eq_left.2 hYT]
    have h₂ : (Z ∪ Y) \ T = Z := by
      rw [Set.union_sdiff_distrib, hZT.sdiff_eq_left, Set.sdiff_eq_empty.2 hYT, Set.union_empty]
    have := hmin _ (glue (hE₁ ▸ hTS) hY hZ)
    rw [hp, hp (Z ∪ Y), h₁, h₂, hY.ncard_eq_ncard_of_isBase hXT] at this
    linarith
  convert glue (hE₂ ▸ hTS) (hpT _ ⟨hXT, fun Y hY => by linarith [hmix Y _ hY hXC]⟩)
    (hpC _ ⟨hXC, fun Z hZ => by linarith [hmix _ Z hXT hZ]⟩) using 1
  ext x
  by_cases h : x ∈ T <;> simp [h, @hTS x]

end FinanceDV_H2

theorem OMA.solution : OMA.R_finance_matroid_buyer_pricing_R1.H2 := by
  intro α _ S T M₁ M₂ hE₁ hE₂ hTS ⟨B₁, B₂, hB₁, hB₂, _, _, hBT₁, hBT₂⟩ ⟨pT, hpT₁, hpT₂⟩ ⟨pC, hpC₁, hpC₂⟩
  obtain ⟨K, hK⟩ := ((FinanceDV_H2.cheapest_side hE₁ hE₂ hTS hB₁ hBT₁ hpT₁ hpC₁).and
    (FinanceDV_H2.cheapest_side hE₂ hE₁ hTS hB₂ hBT₂ hpT₂ hpC₂)).exists
  exact ⟨_, hK⟩
