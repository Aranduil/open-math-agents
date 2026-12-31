import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H3_R1
import Mathlib

-- Credit: @GusEllerm
/-!
Adapted under Apache License 2.0 from:
1. dgaz52/manin72 (https://github.com/dgaz52/manin72, commit a19f63205e528625acd55df81179d77c0d1af3bd,
   path Mathproof/Manin72Full/Kai, license Apache-2.0).
2. TauCetiProject/TauCeti (https://github.com/TauCetiProject/TauCeti, commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0,
   path TauCeti/GroupTheory/FiniteAbelian/CharacterOrthogonality.lean, license Apache-2.0).
-/

theorem Group.Abelianization.commutator_le_ker {G A : Type*} [Group G] [CommGroup A] (f : G →* A) :
    commutator G ≤ f.ker := by
  rw [commutator_eq_closure]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨x, y, rfl⟩
  simp [MonoidHom.mem_ker, commutatorElement_def]

-- === PURE SHIMS: Fejer + LatticePointCount + Totient ===
section
open scoped Pointwise

namespace TauCeti

noncomputable def fejerKernel {T : ℝ} (N : ℕ) (x : AddCircle T) : ℝ :=
  (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N, fourier (T := T) (j : ℤ) x‖ ^ 2

theorem fejerKernel_nonneg {T : ℝ} (N : ℕ) (x : AddCircle T) : 0 ≤ fejerKernel N x := by
  unfold fejerKernel; positivity

theorem continuous_fejerKernel {T : ℝ} (N : ℕ) : Continuous (fejerKernel (T := T) N) := by
  unfold fejerKernel; fun_prop

theorem fejerKernel_le {T : ℝ} (N : ℕ) (x : AddCircle T) (hx : fourier (T := T) 1 x ≠ 1) :
    fejerKernel N x ≤ 4 / (N : ℝ) / ‖fourier (T := T) 1 x - 1‖ ^ 2 := by
  by_cases hN : N = 0
  · subst hN; simp [fejerKernel]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hsub : fourier (T := T) 1 x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hpow : ∀ j : ℕ, (fourier (T := T) (j : ℤ) x : ℂ) = (fourier (T := T) 1 x : ℂ) ^ j := by
    intro j
    rw [fourier_apply, fourier_apply, ← Circle.coe_pow]
    congr 1
    simp only [one_zsmul, natCast_zsmul]
    exact AddCircle.toCircle_nsmul x j
  have hgeom : (∑ j ∈ Finset.range N, (fourier (T := T) (j : ℤ) x : ℂ)) * (fourier (T := T) 1 x - 1) =
      (fourier (T := T) 1 x : ℂ) ^ N - 1 := by
    simp_rw [hpow]
    exact geom_sum_mul (fourier (T := T) 1 x : ℂ) N
  have hnorm_eq : ‖∑ j ∈ Finset.range N, (fourier (T := T) (j : ℤ) x : ℂ)‖ * ‖fourier (T := T) 1 x - 1‖ =
      ‖(fourier (T := T) 1 x : ℂ) ^ N - 1‖ := by
    rw [← norm_mul, hgeom]
  have hnum : ‖(fourier (T := T) 1 x : ℂ) ^ N - 1‖ ≤ 2 := by
    calc ‖(fourier (T := T) 1 x : ℂ) ^ N - 1‖
        ≤ ‖(fourier (T := T) 1 x : ℂ) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp [norm_pow, Circle.norm_coe]
      _ = 2 := by norm_num
  have hd : 0 < ‖fourier (T := T) 1 x - 1‖ := norm_pos_iff.mpr hsub
  have hsum_le : ‖∑ j ∈ Finset.range N, (fourier (T := T) (j : ℤ) x : ℂ)‖ ≤ 2 / ‖fourier (T := T) 1 x - 1‖ := by
    rw [le_div_iff₀ hd, hnorm_eq]; exact hnum
  have hsq : ‖∑ j ∈ Finset.range N, (fourier (T := T) (j : ℤ) x : ℂ)‖ ^ 2 ≤ 4 / ‖fourier (T := T) 1 x - 1‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    rw [div_pow] at h1
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  unfold fejerKernel
  rw [inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hsq hNpos.le).trans_eq (by rw [div_div, mul_comm, ← div_div])

theorem ofReal_fejerKernel {T : ℝ} (N : ℕ) (x : AddCircle T) :
    ((fejerKernel N x : ℝ) : ℂ) =
      (N : ℂ)⁻¹ * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        fourier (T := T) ((i : ℤ) - (j : ℤ)) x := by
  unfold fejerKernel
  push_cast
  congr 1
  rw [← Complex.mul_conj', Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]

theorem integral_fejerKernel {T : ℝ} [Fact (0 < T)] (N : ℕ) (hN : 0 < N) :
    ∫ x : AddCircle T, fejerKernel N x ∂AddCircle.haarAddCircle = 1 := by
  have hC : ((∫ x : AddCircle T, fejerKernel N x ∂AddCircle.haarAddCircle : ℝ) : ℂ) = 1 := by
    change Complex.ofRealCLM (∫ x : AddCircle T, fejerKernel N x ∂AddCircle.haarAddCircle) = 1
    rw [← Complex.ofRealCLM.integral_comp_comm
      ((continuous_fejerKernel N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [Complex.ofRealCLM_apply]
    simp_rw [ofReal_fejerKernel]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
    · have hinner : ∀ i ∈ Finset.range N,
          ∫ x : AddCircle T, ∑ j ∈ Finset.range N, (fourier (T := T) ((i : ℤ) - (j : ℤ)) x : ℂ) ∂AddCircle.haarAddCircle = 1 := by
        intro i hi
        rw [MeasureTheory.integral_finsetSum]
        · rw [Finset.sum_eq_single i]
          · simp only [sub_self, fourier_zero,
              MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
          · intro j _ hji
            have hne : (i : ℤ) - (j : ℤ) ≠ 0 := by omega
            have hneR : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
            let a : AddCircle T := (((T / (2 * ((i : ℤ) - (j : ℤ) : ℝ))) : ℝ) : AddCircle T)
            have hshift : ∫ x : AddCircle T, (fourier (T := T) ((i : ℤ) - (j : ℤ)) (x + a) : ℂ) ∂AddCircle.haarAddCircle =
                ∫ x : AddCircle T, (fourier (T := T) ((i : ℤ) - (j : ℤ)) x : ℂ) ∂AddCircle.haarAddCircle :=
              MeasureTheory.integral_add_right_eq_self _ a
            have hfac : ∀ x : AddCircle T,
                (fourier (T := T) ((i : ℤ) - (j : ℤ)) (x + a) : ℂ) =
                (fourier (T := T) ((i : ℤ) - (j : ℤ)) a : ℂ) * (fourier (T := T) ((i : ℤ) - (j : ℤ)) x : ℂ) := by
              intro x; rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
            simp_rw [hfac, MeasureTheory.integral_const_mul] at hshift
            have ha_val : (fourier (T := T) ((i : ℤ) - (j : ℤ)) a : ℂ) = -1 := by
              rw [fourier_coe_apply]
              have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : (0 : ℝ) < T).ne'
              have hneC : ((i : ℂ) - (j : ℂ)) ≠ 0 := by
                have : (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hne
                simpa using this
              have hexp : 2 * Real.pi * Complex.I * ↑((i : ℤ) - (j : ℤ)) * ↑(T / (2 * ((i : ℤ) - (j : ℤ) : ℝ))) / ↑T =
                  Real.pi * Complex.I := by
                push_cast; field_simp [hT0, hneC]
              rw [hexp, Complex.exp_pi_mul_I]
            rw [ha_val, neg_one_mul] at hshift
            have h2 : (2 : ℂ) * ∫ x : AddCircle T, (fourier (T := T) ((i : ℤ) - (j : ℤ)) x : ℂ) ∂AddCircle.haarAddCircle = 0 := by
              linear_combination -hshift
            exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
          · intro hi'; exact (hi' hi).elim
        · intro j _
          exact (fourier (T := T) ((i : ℤ) - (j : ℤ))).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      exact inv_mul_cancel₀ hN0
    · intro i _
      exact MeasureTheory.integrable_finsetSum _ fun j _ =>
        (fourier (T := T) ((i : ℤ) - (j : ℤ))).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  exact_mod_cast hC

private lemma inter_frontier_nonempty_aux {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsPreconnected s) (h1 : (s ∩ t).Nonempty) (h2 : (s ∩ tᶜ).Nonempty) :
    (s ∩ frontier t).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : s ⊆ interior t ∪ interior tᶜ := by
    intro x hx
    by_contra hnx
    rw [Set.mem_union, not_or] at hnx
    have hcl : x ∈ closure t := by simpa [interior_compl] using hnx.2
    exact Set.eq_empty_iff_forall_notMem.mp h x ⟨hx, hcl, hnx.1⟩
  have hdisj := hs (interior t) (interior tᶜ) isOpen_interior isOpen_interior hsub
    (by
      obtain ⟨x, hxs, hxt⟩ := h1
      refine ⟨x, hxs, ?_⟩
      by_contra hni
      exact Set.eq_empty_iff_forall_notMem.mp h x ⟨hxs, subset_closure hxt, hni⟩)
    (by
      obtain ⟨x, hxs, hxt⟩ := h2
      refine ⟨x, hxs, ?_⟩
      by_contra hni
      have hcl : x ∈ closure t := by simpa [interior_compl] using hni
      exact Set.eq_empty_iff_forall_notMem.mp h x ⟨hxs, hcl, fun hi => hxt (interior_subset hi)⟩)
  obtain ⟨x, _, h1i, h2i⟩ := hdisj
  exact interior_subset h2i (interior_subset h1i)

theorem abs_ncard_inter_mul_sub_measureReal_le
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {L : Submodule ℤ E} [DiscreteTopology L] {μ : MeasureTheory.Measure E}
    [μ.IsAddRightInvariant] [MeasureTheory.IsLocallyFiniteMeasure μ]
    {F X : Set E}
    (hF₀ : (0 : E) ∈ F) (hFpc : IsPreconnected F) (hFb : Bornology.IsBounded F) (hFm : MeasurableSet F)
    (hFu : ∀ x w₁ : E, w₁ ∈ (L : Set E) → ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂)
    (hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F)
    (hXb : Bornology.IsBounded X) :
    |((X ∩ (L : Set E)).ncard : ℝ) * μ.real F - μ.real X| ≤
      (((frontier X + -F) ∩ (L : Set E)).ncard : ℝ) * μ.real F := by
  have hfin : ∀ {S : Set E}, Bornology.IsBounded S → (S ∩ (L : Set E)).Finite := by
    intro S hS
    have hcl : IsClosed (L : Set E) := AddSubgroup.isClosed_of_discrete (H := L.toAddSubgroup)
    have hcomp : IsCompact (closure S ∩ (L : Set E)) := hS.isCompact_closure.inter_right hcl
    have hdisc : IsDiscrete (closure S ∩ (L : Set E)) :=
      (isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology L)).mono Set.inter_subset_right
    exact (hcomp.finite hdisc).subset (Set.inter_subset_inter_left _ subset_closure)
  let cell (w : E) : Set E := {x : E | x - w ∈ F}
  let A : Set E := {w ∈ (L : Set E) | cell w ⊆ X}
  let B : Set E := {w ∈ (L : Set E) | (cell w ∩ X).Nonempty}
  have hBsub : B ⊆ (X + -F) ∩ (L : Set E) := by
    rintro w ⟨hwL, x, hxw, hxX⟩
    exact ⟨Set.mem_add.mpr ⟨x, hxX, -(x - w), Set.neg_mem_neg.mpr hxw, by abel⟩, hwL⟩
  have hBfin : B.Finite := (hfin (hXb.add hFb.neg)).subset hBsub
  have hAB : A ⊆ B := fun w ⟨hwL, hsub⟩ => ⟨hwL, w, by simp [cell, hF₀], hsub (by simp [cell, hF₀])⟩
  have hAfin : A.Finite := hBfin.subset hAB
  have hmeas_union : ∀ {s : Set E}, s ⊆ (L : Set E) → s.Finite →
      μ (⋃ w ∈ s, cell w) = s.ncard * μ F := by
    intro s hsL hsfin
    have hdisj : s.PairwiseDisjoint cell := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      exact hne (hFu x w₁ (hsL hw₁) w₂ (hsL hw₂) hx₁ hx₂)
    have hm : ∀ w : E, MeasurableSet (cell w) := fun w => by
      have : cell w = (fun x => x + (-w)) ⁻¹' F := by ext x; simp [cell, sub_eq_add_neg]
      rw [this]; exact hFm.preimage (measurable_id.add measurable_const)
    rw [MeasureTheory.measure_biUnion hsfin.countable hdisj (fun w _ => hm w)]
    have hmw : ∀ w : E, μ (cell w) = μ F := fun w => by
      have : cell w = (fun x => x + (-w)) ⁻¹' F := by ext x; simp [cell, sub_eq_add_neg]
      rw [this, MeasureTheory.measure_preimage_add_right]
    simp_rw [hmw]
    let _ : Fintype s := hsfin.fintype
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Set.ncard_eq_toFinset_card s hsfin]
    congr 1; exact_mod_cast (Set.Finite.card_toFinset hsfin).symm
  have hA_sub_X : (⋃ w ∈ A, cell w) ⊆ X := Set.iUnion₂_subset fun _ hw => hw.2
  have hX_sub_B : X ⊆ (⋃ w ∈ B, cell w) := by
    intro x hx
    obtain ⟨w, hwL, hxw⟩ := hFe x
    exact Set.mem_biUnion ⟨hwL, x, hxw, hx⟩ hxw
  have hFfin : μ F ≠ ⊤ := hFb.measure_lt_top.ne
  have hXfin : μ X ≠ ⊤ := hXb.measure_lt_top.ne
  have hμA : μ (⋃ w ∈ A, cell w) = A.ncard * μ F := hmeas_union (fun _ h => h.1) hAfin
  have hμB : μ (⋃ w ∈ B, cell w) = B.ncard * μ F := hmeas_union (fun _ h => h.1) hBfin
  have h1 : (A.ncard : ℝ) * μ.real F ≤ μ.real X := by
    have := MeasureTheory.measure_mono (μ := μ) hA_sub_X
    rw [hμA] at this
    have htr := ENNReal.toReal_mono hXfin this
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
  have h2 : μ.real X ≤ (B.ncard : ℝ) * μ.real F := by
    have := MeasureTheory.measure_mono (μ := μ) hX_sub_B
    rw [hμB] at this
    have hBne : (B.ncard : ENNReal) * μ F ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hFfin
    have htr := ENNReal.toReal_mono hBne this
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
  have hAX : A ⊆ X ∩ (L : Set E) := fun w ⟨hwL, hsub⟩ => ⟨hsub (by simp [cell, hF₀]), hwL⟩
  have hXB : X ∩ (L : Set E) ⊆ B := fun w ⟨hxX, hwL⟩ => ⟨hwL, w, by simp [cell, hF₀], hxX⟩
  have h3 : (A.ncard : ℝ) ≤ ((X ∩ (L : Set E)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hAX (hfin hXb))
  have h4 : ((X ∩ (L : Set E)).ncard : ℝ) ≤ (B.ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hXB hBfin)
  have hdiff_sub : B \ A ⊆ (frontier X + -F) ∩ (L : Set E) := by
    rintro w ⟨⟨hwL, hne1⟩, hnotA⟩
    have hne2 : (cell w ∩ Xᶜ).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hnotA
      exact ⟨hwL, fun x hx => by_contra fun hxX => Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hx, hxX⟩⟩
    have hcell_pc : IsPreconnected (cell w) := by
      have : cell w = (fun y => y + w) '' F := by
        ext x; constructor
        · intro h; exact ⟨x - w, h, sub_add_cancel x w⟩
        · rintro ⟨y, hy, rfl⟩; show y + w - w ∈ F; simpa using hy
      rw [this]
      exact hFpc.image _ (continuous_id.add continuous_const).continuousOn
    obtain ⟨x, hxw, hxfr⟩ := inter_frontier_nonempty_aux hcell_pc hne1 hne2
    exact ⟨Set.mem_add.mpr ⟨x, hxfr, -(x - w), Set.neg_mem_neg.mpr hxw, by abel⟩, hwL⟩
  have hbadfin : ((frontier X + -F) ∩ (L : Set E)).Finite :=
    hfin ((hXb.closure.subset frontier_subset_closure).add hFb.neg)
  have hBA : (B.ncard : ℝ) - (A.ncard : ℝ) ≤ (((frontier X + -F) ∩ (L : Set E)).ncard : ℝ) := by
    have hle : (B \ A).ncard ≤ ((frontier X + -F) ∩ (L : Set E)).ncard :=
      Set.ncard_le_ncard hdiff_sub hbadfin
    have hsub_eq : (B \ A).ncard + A.ncard = B.ncard := by
      rw [← Set.ncard_union_eq disjoint_sdiff_self_left (hBfin.sdiff) hAfin, Set.sdiff_union_of_subset hAB]
    have hle' : ((B \ A).ncard : ℝ) ≤ (((frontier X + -F) ∩ (L : Set E)).ncard : ℝ) := Nat.cast_le.mpr hle
    have hsub' : ((B \ A).ncard : ℝ) + (A.ncard : ℝ) = (B.ncard : ℝ) := by exact_mod_cast hsub_eq
    linarith
  have hμF0 : 0 ≤ μ.real F := ENNReal.toReal_nonneg
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

end TauCeti

open _root_.IsDedekindDomain
namespace Ideal

private lemma card_units_quotient_prime_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [hP : P.IsMaximal] {k : ℕ} (hk : k ≠ 0) [Finite (R ⧸ P ^ k)] :
    Nat.card (R ⧸ P ^ k)ˣ * Nat.card (R ⧸ P) = Nat.card (R ⧸ P ^ k) * (Nat.card (R ⧸ P) - 1) := by
  classical
  have : Fintype (R ⧸ P ^ k) := Fintype.ofFinite _
  have hle : P ^ k ≤ P := Ideal.pow_le_self hk
  let f : (R ⧸ P ^ k) →+* (R ⧸ P) := Ideal.Quotient.factor hle
  have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  have : Finite (R ⧸ P) := Finite.of_surjective f hf_surj
  have : Fintype (R ⧸ P) := Fintype.ofFinite _
  have hunit_iff : ∀ x : R ⧸ P ^ k, IsUnit x ↔ f x ≠ 0 := by
    intro x
    constructor
    · intro hx h0
      obtain ⟨u, rfl⟩ := hx
      have h1 : f (u * u⁻¹ : R ⧸ P ^ k) = 1 := by simp
      rw [map_mul, h0, zero_mul] at h1
      have : P.IsPrime := hP.isPrime
      exact zero_ne_one h1
    · intro hne
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ha : a ∉ P := by
        intro haP
        apply hne
        change Ideal.Quotient.mk P a = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr haP
      have hcop : IsCoprime (Ideal.span {a}) P := by
        rw [isCoprime_iff_sup_eq]
        by_contra htop
        exact ha (hP.eq_of_le htop le_sup_right ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
      have hcopk : IsCoprime (Ideal.span {a}) (P ^ k) := hcop.pow_right
      rw [isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcopk
      obtain ⟨r, hr, s, hs, hrs⟩ := hcopk
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨b, rfl⟩ := hr
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (P ^ k) b, ?_⟩
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (P ^ k)), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      have : a * b - 1 = -s := by linear_combination hrs
      rw [this]
      exact (P ^ k).neg_mem hs
  have hfiber : ∀ y : R ⧸ P, (Finset.univ.filter fun x : R ⧸ P ^ k => f x = y).card =
      (Finset.univ.filter fun x : R ⧸ P ^ k => f x = 0).card := by
    intro y
    obtain ⟨x₀, rfl⟩ := hf_surj y
    refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, sub_self]
    · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨z + x₀, by simp [map_add, hz], by abel⟩
  have htot : Fintype.card (R ⧸ P ^ k) =
      Fintype.card (R ⧸ P) * (Finset.univ.filter fun x : R ⧸ P ^ k => f x = 0).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (R ⧸ P ^ k)))
      (t := (Finset.univ : Finset (R ⧸ P))) (f := f) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at h1
    rw [h1]; simp_rw [hfiber]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hunits : Nat.card (R ⧸ P ^ k)ˣ =
      (Fintype.card (R ⧸ P) - 1) * (Finset.univ.filter fun x : R ⧸ P ^ k => f x = 0).card := by
    have h1 : Nat.card (R ⧸ P ^ k)ˣ = (Finset.univ.filter fun x : R ⧸ P ^ k => IsUnit x).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.ofBijective (fun u : (R ⧸ P ^ k)ˣ => (⟨u.1, u.isUnit⟩ : {x // IsUnit x}))
        ⟨fun a b h => Units.ext (congrArg Subtype.val h), fun ⟨x, hx⟩ => ⟨hx.unit, rfl⟩⟩)
    rw [h1]
    have hfilt : (Finset.univ.filter fun x : R ⧸ P ^ k => IsUnit x) =
        Finset.univ.filter (fun x : R ⧸ P ^ k => f x ∈ (Finset.univ.erase (0 : R ⧸ P))) := by
      ext x; simp [hunit_iff]
    rw [hfilt]
    have h2 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun x : R ⧸ P ^ k => f x ∈ (Finset.univ.erase (0 : R ⧸ P))))
      (t := Finset.univ.erase (0 : R ⧸ P)) (f := f) (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [h2]
    have hsub : ∀ y ∈ Finset.univ.erase (0 : R ⧸ P),
        ((Finset.univ.filter fun x : R ⧸ P ^ k => f x ∈ Finset.univ.erase 0).filter fun x => f x = y).card =
        (Finset.univ.filter fun x : R ⧸ P ^ k => f x = 0).card := by
      intro y hy
      rw [← hfiber y]
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hxy; rwa [hxy]
    rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card (α := R ⧸ P), Nat.card_eq_fintype_card (α := R ⧸ P ^ k), hunits, htot]
  ring

theorem card_units_quotient_eq_absNorm_mul_prod {K : Type*} [Field K] [NumberField K]
    {F : Type*} [Field F] [CharZero F] (I : Ideal (NumberField.RingOfIntegers K))
    [Finite (NumberField.RingOfIntegers K ⧸ I)]
    {S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K))}
    (hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ I) :
    (Nat.card (NumberField.RingOfIntegers K ⧸ I)ˣ : F) =
      (Ideal.absNorm I : F) * ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : F)⁻¹) := by
  classical
  set R := NumberField.RingOfIntegers K
  have hI0 : I ≠ ⊥ := by
    intro h0; subst h0
    have hinf : Infinite (R ⧸ (⊥ : Ideal R)) :=
      Infinite.of_injective (Ideal.Quotient.mk (⊥ : Ideal R)) (fun a b h => by
        have hsub : Ideal.Quotient.mk (⊥ : Ideal R) (a - b) = 0 := by rw [map_sub, h, sub_self]
        exact sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub))
    exact hinf.not_finite inferInstance
  -- Factor I = ∏ v ∈ S, v.asIdeal ^ (Associates.count ... )
  let e : HeightOneSpectrum R → ℕ := fun v => (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal
  have hprod : ∏ v ∈ S, v.asIdeal ^ e v = I := by
    have h1 := UniqueFactorizationMonoid.prod_normalizedFactors hI0
    rw [associated_iff_eq] at h1
    rw [← h1]
    have hfs : (UniqueFactorizationMonoid.normalizedFactors I).toFinset = S.image HeightOneSpectrum.asIdeal := by
      ext J
      simp only [Multiset.mem_toFinset, Finset.mem_image]
      constructor
      · intro hJ
        have hp : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J hJ
        have hdvd : J ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hJ
        have hJ0 : J ≠ ⊥ := hp.ne_zero
        refine ⟨⟨J, Ideal.isPrime_of_prime hp, hJ0⟩, (hS _).mpr hdvd, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        have hdvd : v.asIdeal ∣ I := (hS v).mp hv
        obtain ⟨q, hq, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI0 v.prime.irreducible hdvd
        rwa [associated_iff_eq.mp hass]
    rw [Finset.prod_multiset_count]
    rw [hfs, Finset.prod_image (fun v _ w _ h => HeightOneSpectrum.ext h)]
  have he : ∀ v ∈ S, e v ≠ 0 := by
    intro v hv
    have hdvd : v.asIdeal ∣ I := (hS v).mp hv
    obtain ⟨q, hq, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI0 v.prime.irreducible hdvd
    rw [← associated_iff_eq.mp hass] at hq
    exact Multiset.count_pos.mpr hq |>.ne'
  have hpair : Pairwise (fun (u v : S) => IsCoprime (u.1.asIdeal ^ e u.1) (v.1.asIdeal ^ e v.1)) := by
    intro u v huv
    apply IsCoprime.pow
    rw [isCoprime_iff_sup_eq]
    have hne : u.1.asIdeal ≠ v.1.asIdeal := fun h => huv (Subtype.ext (HeightOneSpectrum.ext h))
    exact u.1.isMaximal.coprime_of_ne v.1.isMaximal hne
  have hinf_eq : (∏ v : S, v.1.asIdeal ^ e v.1) = ⨅ v : S, v.1.asIdeal ^ e v.1 := by
    simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := (Finset.univ : Finset S))
      (J := fun v : S => v.1.asIdeal ^ e v.1) (fun u _ v _ huv => hpair huv))
  have hI_eq : I = ⨅ v : S, v.1.asIdeal ^ e v.1 := by
    rw [← hprod, ← Finset.prod_coe_sort S (fun v => v.asIdeal ^ e v), hinf_eq]
  let φ : (R ⧸ I) ≃+* (∀ v : S, R ⧸ v.1.asIdeal ^ e v.1) :=
    (Ideal.quotEquivOfEq hI_eq).trans (Ideal.quotientInfRingEquivPiQuotient _ hpair)
  have hN (v) (hv : v ∈ S) : Ideal.absNorm v.asIdeal ≠ 0 :=
    ne_zero_of_dvd_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hI0) (map_dvd Ideal.absNorm ((hS v).mp hv))
  have hN' (v) (hv : v ∈ S) : (Ideal.absNorm v.asIdeal : F) ≠ 0 := Nat.cast_ne_zero.mpr (hN v hv)
  have hkey (v) (hv : v ∈ S) :
      (1 - (Ideal.absNorm v.asIdeal : F)⁻¹) * (Ideal.absNorm v.asIdeal : F) = ((Ideal.absNorm v.asIdeal - 1 : ℕ) : F) := by
    rw [sub_mul, one_mul, inv_mul_cancel₀ (hN' v hv), Nat.cast_sub (Nat.pos_of_ne_zero (hN v hv)), Nat.cast_one]
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr hN') ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl hkey]
  have hnat : Nat.card (R ⧸ I)ˣ * ∏ v ∈ S, Ideal.absNorm v.asIdeal =
      Ideal.absNorm I * ∏ v ∈ S, (Ideal.absNorm v.asIdeal - 1) := by
    have hcard_u : Nat.card (R ⧸ I)ˣ = ∏ v ∈ S, Nat.card (R ⧸ v.asIdeal ^ e v)ˣ := by
      rw [Nat.card_congr ((Units.mapEquiv φ.toMulEquiv).trans MulEquiv.piUnits).toEquiv, Nat.card_pi,
        Finset.prod_coe_sort S fun v => Nat.card (R ⧸ v.asIdeal ^ e v)ˣ]
    rw [hcard_u, ← hprod, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    have : Finite (R ⧸ v.asIdeal ^ e v) :=
      Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero _ v.ne_bot)
    have : v.asIdeal.IsMaximal := v.isMaximal
    have h1 := card_units_quotient_prime_pow v.asIdeal (he v hv)
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h1
  exact_mod_cast hnat

end Ideal
end

-- === PURE SHIMS: FiniteModulusRayClass ===
section
open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

structure Modulus (K : Type*) [Field K] [NumberField K] where
  finitePart : Ideal (𝓞 K)
  finitePart_ne_bot : finitePart ≠ ⊥
  infinitePart : Finset {w : InfinitePlace K // w.IsReal}

namespace Modulus

open Classical in
noncomputable def support (𝔪 : Modulus K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors 𝔪.finitePart_ne_bot).toFinset

theorem mem_support_iff (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ 𝔪.support ↔ v.asIdeal ∣ 𝔪.finitePart := by
  classical
  simp [support]

end Modulus

lemma sup_eq_top_iff_forall_not_dvd {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    J ⊔ I = ⊤ ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ I → ¬ v.asIdeal ∣ J := by
  constructor
  · intro htop v hvI hvJ
    have hle : J ⊔ I ≤ v.asIdeal := sup_le (Ideal.le_of_dvd hvJ) (Ideal.le_of_dvd hvI)
    rw [htop] at hle
    exact v.isPrime.ne_top (top_unique hle)
  · intro hall
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (J ⊔ I) hne
    have hM0 : M ≠ ⊥ := fun h0 => hI (le_bot_iff.mp (le_sup_right.trans (hle.trans h0.le)))
    let v : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, hM0⟩
    exact hall v (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))
      (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle))

def integralIdealsPrimeTo (𝔪 : Modulus K) : Submonoid (Ideal (𝓞 K)) where
  carrier := {J : Ideal (𝓞 K) | J ≠ ⊥ ∧ J ⊔ 𝔪.finitePart = ⊤}
  one_mem' := ⟨by rw [Ideal.one_eq_top]; exact top_ne_bot, by simp [Ideal.one_eq_top]⟩
  mul_mem' := by
    intro I J ⟨hI0, hIc⟩ ⟨hJ0, hJc⟩
    refine ⟨mul_ne_zero hI0 hJ0, ?_⟩
    exact Ideal.isCoprime_iff_sup_eq.mp
      ((Ideal.isCoprime_iff_sup_eq.mpr hIc).mul_left (Ideal.isCoprime_iff_sup_eq.mpr hJc))

theorem ne_bot_of_mem_integralIdealsPrimeTo {𝔪 : Modulus K} (J : integralIdealsPrimeTo 𝔪) :
    (J : Ideal (𝓞 K)) ≠ ⊥ := J.2.1

theorem ne_zero_of_coe_eq_span_singleton {𝔪 : Modulus K} {J : integralIdealsPrimeTo 𝔪} {α : 𝓞 K}
    (hJ : (J : Ideal (𝓞 K)) = Ideal.span {α}) : α ≠ 0 := by
  intro h0; subst h0; exact J.2.1 (by simp [hJ])

theorem sup_finitePart_of_mem_integralIdealsPrimeTo {𝔪 : Modulus K} (J : integralIdealsPrimeTo 𝔪) :
    (J : Ideal (𝓞 K)) ⊔ 𝔪.finitePart = ⊤ := J.2.2

theorem mem_integralIdealsPrimeTo_iff_not_dvd {𝔪 : Modulus K} {J : Ideal (𝓞 K)} :
    J ∈ integralIdealsPrimeTo 𝔪 ↔ J ≠ ⊥ ∧ ∀ v ∈ 𝔪.support, ¬ v.asIdeal ∣ J := by
  change (J ≠ ⊥ ∧ J ⊔ 𝔪.finitePart = ⊤) ↔ _
  rw [sup_eq_top_iff_forall_not_dvd 𝔪.finitePart_ne_bot]
  simp only [Modulus.mem_support_iff]

theorem mul_mem_integralIdealsPrimeTo_iff {𝔪 : Modulus K} {I J : Ideal (𝓞 K)} :
    I * J ∈ integralIdealsPrimeTo 𝔪 ↔ I ∈ integralIdealsPrimeTo 𝔪 ∧ J ∈ integralIdealsPrimeTo 𝔪 := by
  constructor
  · intro ⟨hIJ0, hIJc⟩
    have hI0 : I ≠ ⊥ := fun h => hIJ0 (by simp [h])
    have hJ0 : J ≠ ⊥ := fun h => hIJ0 (by simp [h])
    have hIc : I ⊔ 𝔪.finitePart = ⊤ := top_unique (hIJc.symm.le.trans (sup_le_sup_right Ideal.mul_le_left _))
    have hJc : J ⊔ 𝔪.finitePart = ⊤ := top_unique (hIJc.symm.le.trans (sup_le_sup_right Ideal.mul_le_right _))
    exact ⟨⟨hI0, hIc⟩, ⟨hJ0, hJc⟩⟩
  · rintro ⟨hI, hJ⟩
    exact Submonoid.mul_mem _ hI hJ

noncomputable def coeFracUnit (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (J : FractionalIdeal (𝓞 K)⁰ K) (by
    intro h0
    apply hJ
    exact FractionalIdeal.coeIdeal_injective (K := K) (by simpa using h0))

lemma coeFracUnit_coe (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) :
    ((coeFracUnit J hJ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (J : FractionalIdeal (𝓞 K)⁰ K) := rfl

lemma coeFracUnit_mul (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    coeFracUnit (I * J) (mul_ne_zero hI hJ) = coeFracUnit I hI * coeFracUnit J hJ := by
  apply Units.ext
  simp [coeFracUnit, FractionalIdeal.coeIdeal_mul]

@[simp] lemma coeFracUnit_top : coeFracUnit (⊤ : Ideal (𝓞 K)) top_ne_bot = 1 := by
  apply Units.ext; simp [coeFracUnit]
@[simp] lemma coeFracUnit_one : coeFracUnit (1 : Ideal (𝓞 K)) (by rw [Ideal.one_eq_top]; exact top_ne_bot) = 1 := by
  apply Units.ext; simp [coeFracUnit, Ideal.one_eq_top]

noncomputable def fracPrimeTo (𝔪 : Modulus K) : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  carrier := {x | ∃ A B : integralIdealsPrimeTo 𝔪, x = coeFracUnit A.1 A.2.1 * (coeFracUnit B.1 B.2.1)⁻¹}
  one_mem' := ⟨1, 1, by simp [coeFracUnit, Ideal.one_eq_top]⟩
  mul_mem' := by
    rintro _ _ ⟨A₁, B₁, rfl⟩ ⟨A₂, B₂, rfl⟩
    refine ⟨A₁ * A₂, B₁ * B₂, ?_⟩
    change coeFracUnit A₁.1 A₁.2.1 * (coeFracUnit B₁.1 B₁.2.1)⁻¹ * (coeFracUnit A₂.1 A₂.2.1 * (coeFracUnit B₂.1 B₂.2.1)⁻¹) =
      coeFracUnit (A₁.1 * A₂.1) (mul_ne_zero A₁.2.1 A₂.2.1) * (coeFracUnit (B₁.1 * B₂.1) (mul_ne_zero B₁.2.1 B₂.2.1))⁻¹
    rw [coeFracUnit_mul, coeFracUnit_mul, mul_inv, mul_mul_mul_comm]
  inv_mem' := by
    rintro _ ⟨A, B, rfl⟩
    exact ⟨B, A, by group⟩

noncomputable def integralToFrac (𝔪 : Modulus K) : integralIdealsPrimeTo 𝔪 →* fracPrimeTo 𝔪 where
  toFun J := ⟨coeFracUnit J.1 J.2.1, ⟨J, 1, by simp [coeFracUnit, Ideal.one_eq_top]⟩⟩
  map_one' := Subtype.ext coeFracUnit_one
  map_mul' I J := Subtype.ext (coeFracUnit_mul I.1 J.1 I.2.1 J.2.1)

def congruenceSubgroup (𝔪 : Modulus K) : Subgroup Kˣ where
  carrier := {x : Kˣ | ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧
    Ideal.span {a} ⊔ 𝔪.finitePart = ⊤ ∧ Ideal.span {b} ⊔ 𝔪.finitePart = ⊤ ∧
    a - b ∈ 𝔪.finitePart ∧ (x : K) = (a : K) / (b : K)}
  one_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, by simp, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨a₁, b₁, ha₁, hb₁, hca₁, hcb₁, hsub₁, hx⟩ ⟨a₂, b₂, ha₂, hb₂, hca₂, hcb₂, hsub₂, hy⟩
    refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero ha₁ ha₂, mul_ne_zero hb₁ hb₂, ?_, ?_, ?_, ?_⟩
    · rw [← Ideal.span_singleton_mul_span_singleton]
      exact Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr hca₁).mul_left (Ideal.isCoprime_iff_sup_eq.mpr hca₂))
    · rw [← Ideal.span_singleton_mul_span_singleton]
      exact Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr hcb₁).mul_left (Ideal.isCoprime_iff_sup_eq.mpr hcb₂))
    · have : a₁ * a₂ - b₁ * b₂ = a₁ * (a₂ - b₂) + (a₁ - b₁) * b₂ := by ring
      rw [this]
      exact 𝔪.finitePart.add_mem (𝔪.finitePart.mul_mem_left a₁ hsub₂) (𝔪.finitePart.mul_mem_right b₂ hsub₁)
    · simp only [Units.val_mul, hx, hy, map_mul]; ring
  inv_mem' := by
    rintro x ⟨a, b, ha, hb, hca, hcb, hsub, hx⟩
    refine ⟨b, a, hb, ha, hcb, hca, ?_, ?_⟩
    · have : b - a = -(a - b) := by ring
      rw [this]; exact 𝔪.finitePart.neg_mem hsub
    · simp only [Units.val_inv_eq_inv_val, hx, inv_div]

noncomputable def rayHom (𝔪 : Modulus K) : congruenceSubgroup 𝔪 →* fracPrimeTo 𝔪 where
  toFun x :=
    ⟨Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x.1 : K))
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.1.ne_zero), by
      obtain ⟨a, b, ha, hb, hca, hcb, _, hx⟩ := x.2
      refine ⟨⟨Ideal.span {a}, Ideal.span_singleton_eq_bot.not.mpr ha, hca⟩,
              ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb, hcb⟩, ?_⟩
      apply Units.ext
      change FractionalIdeal.spanSingleton (𝓞 K)⁰ (x.1 : K) =
        (Ideal.span {a} : FractionalIdeal (𝓞 K)⁰ K) * ((Ideal.span {b} : FractionalIdeal (𝓞 K)⁰ K))⁻¹
      rw [hx, div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
        FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_inv]⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    simp [FractionalIdeal.spanSingleton_one]
  map_mul' x y := by
    apply Subtype.ext; apply Units.ext
    simp [FractionalIdeal.spanSingleton_mul_spanSingleton]

abbrev RayClassGroup (𝔪 : Modulus K) := fracPrimeTo 𝔪 ⧸ (rayHom 𝔪).range

noncomputable instance instCommGroupRayClassGroup (𝔪 : Modulus K) : CommGroup (RayClassGroup 𝔪) :=
  QuotientGroup.Quotient.commGroup (rayHom 𝔪).range

abbrev RayClassCharacter (𝔪 : Modulus K) := RayClassGroup 𝔪 →* ℂˣ

noncomputable def idealClass (𝔪 : Modulus K) : integralIdealsPrimeTo 𝔪 →* RayClassGroup 𝔪 :=
  (QuotientGroup.mk' (rayHom 𝔪).range).comp (integralToFrac 𝔪)

theorem idealClass_eq_one_iff_exists_generator_fin {𝔪 : Modulus K} (J : integralIdealsPrimeTo 𝔪) :
    idealClass 𝔪 J = 1 ↔ ∃ α : 𝓞 K, α - 1 ∈ 𝔪.finitePart ∧ (J : Ideal (𝓞 K)) = Ideal.span {α} := by
  constructor
  · intro h1
    rw [idealClass, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    obtain ⟨⟨x, a, b, ha, hb, hca, hcb, hsub, hx⟩, hxeq⟩ := h1
    have hfeq : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((a : K) / (b : K)) = (J : FractionalIdeal (𝓞 K)⁰ K) := by
      have := congrArg (fun u : fracPrimeTo 𝔪 => (u.1 : FractionalIdeal (𝓞 K)⁰ K)) hxeq
      simpa [rayHom, integralToFrac, coeFracUnit, hx] using this
    have hmul : (Ideal.span {a} : Ideal (𝓞 K)) = (J : Ideal (𝓞 K)) * Ideal.span {b} := by
      apply FractionalIdeal.coeIdeal_injective (K := K)
      dsimp only
      rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.coeIdeal_span_singleton, ← hfeq, div_eq_mul_inv,
        ← FractionalIdeal.spanSingleton_mul_spanSingleton, mul_assoc,
        FractionalIdeal.spanSingleton_mul_spanSingleton,
        inv_mul_cancel₀ (RingOfIntegers.coe_ne_zero_iff.mpr hb),
        FractionalIdeal.spanSingleton_one, mul_one]
    have ha_mem : a ∈ Ideal.span {b} := by
      have : Ideal.span {a} ≤ Ideal.span {b} := hmul ▸ Ideal.mul_le_right
      exact this (Ideal.mem_span_singleton_self a)
    obtain ⟨α, hα⟩ := Ideal.mem_span_singleton.mp ha_mem
    have hJ_span : (J : Ideal (𝓞 K)) = Ideal.span {α} := by
      have h1' : Ideal.span {α} * Ideal.span {b} = (J : Ideal (𝓞 K)) * Ideal.span {b} := by
        rw [Ideal.span_singleton_mul_span_singleton, mul_comm, ← hα, hmul]
      exact (mul_right_cancel₀ (Ideal.span_singleton_eq_bot.not.mpr hb) h1').symm
    have hbmul : b * (α - 1) ∈ 𝔪.finitePart := by
      have : b * (α - 1) = a - b := by rw [hα]; ring
      rw [this]; exact hsub
    have hαsub : α - 1 ∈ 𝔪.finitePart := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hcb
      obtain ⟨r, hr, s, hs, hrs⟩ := hcb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      have : α - 1 = c * (b * (α - 1)) + s * (α - 1) := by
        calc α - 1 = (b * c + s) * (α - 1) := by rw [hrs, one_mul]
          _ = c * (b * (α - 1)) + s * (α - 1) := by ring
      rw [this]
      exact 𝔪.finitePart.add_mem (𝔪.finitePart.mul_mem_left c hbmul) (𝔪.finitePart.mul_mem_right _ hs)
    exact ⟨α, hαsub, hJ_span⟩
  · rintro ⟨α, hαsub, hJ⟩
    have hα0 : α ≠ 0 := by
      intro h0; subst h0
      exact J.2.1 (by simpa using hJ)
    have hαne : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα0
    let x : congruenceSubgroup 𝔪 := ⟨Units.mk0 (α : K) hαne,
      α, 1, hα0, one_ne_zero, hJ ▸ J.2.2, by simp, hαsub, by simp⟩
    rw [idealClass, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨x, ?_⟩
    apply Subtype.ext; apply Units.ext
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) = (J : FractionalIdeal (𝓞 K)⁰ K)
    rw [hJ, FractionalIdeal.coeIdeal_span_singleton]

theorem idealClass_surjective (𝔪 : Modulus K) : Function.Surjective (idealClass 𝔪) := by
  intro r
  obtain ⟨⟨x, A, B, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective (rayHom 𝔪).range r
  by_cases htop : 𝔪.finitePart = ⊤
  · obtain ⟨b, hbB, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot B.2.1
    have hB_dvd : B.1 ∣ Ideal.span {b} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hbB)
    obtain ⟨C, hBC⟩ := hB_dvd
    have hC0 : C ≠ ⊥ := fun h0 => Ideal.span_singleton_eq_bot.not.mpr hb0 (by rw [hBC, h0, Ideal.mul_bot])
    let C' : integralIdealsPrimeTo 𝔪 := ⟨C, hC0, by rw [htop]; simp⟩
    refine ⟨A * C', ?_⟩
    rw [idealClass, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
    let u : congruenceSubgroup 𝔪 := ⟨Units.mk0 (b : K) hbK, b, 1, hb0, one_ne_zero,
      by rw [htop]; simp, by rw [htop]; simp, by rw [htop]; trivial, by simp⟩
    refine ⟨u⁻¹, ?_⟩
    apply Subtype.ext
    have hC_eq : (coeFracUnit B.1 B.2.1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) * coeFracUnit C hC0 =
        Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K)) (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hbK) := by
      apply Units.ext
      rw [Units.val_mul, coeFracUnit_coe, coeFracUnit_coe, ← FractionalIdeal.coeIdeal_mul, ← hBC,
        FractionalIdeal.coeIdeal_span_singleton]; rfl
    change ((rayHom 𝔪 u⁻¹).1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      (coeFracUnit (A.1 * C) (mul_ne_zero A.2.1 hC0))⁻¹ * x
    rw [map_inv, Subgroup.coe_inv, hx, coeFracUnit_mul A.1 C A.2.1 hC0, inv_eq_iff_eq_inv]
    calc (rayHom 𝔪 u).1 = coeFracUnit B.1 B.2.1 * coeFracUnit C hC0 := hC_eq.symm
      _ = ((coeFracUnit A.1 A.2.1 * coeFracUnit C hC0)⁻¹ * (coeFracUnit A.1 A.2.1 * (coeFracUnit B.1 B.2.1)⁻¹))⁻¹ := by
          set a' := coeFracUnit A.1 A.2.1
          set b' := coeFracUnit B.1 B.2.1
          set c' := coeFracUnit C hC0
          rw [mul_inv, inv_inv, mul_inv, inv_inv]
          calc b' * c' = (a' * a'⁻¹) * (b' * c') := by rw [mul_inv_cancel, one_mul]
            _ = a' * c' * (a'⁻¹ * b') := by ac_rfl
  · have hsup : (1 : 𝓞 K) ∈ B.1 ⊔ 𝔪.finitePart := by rw [B.2.2]; trivial
    obtain ⟨b, hbB, i, hi, hbi⟩ := Submodule.mem_sup.mp hsup
    have hbsub : b - 1 ∈ 𝔪.finitePart := by
      have : b - 1 = -i := by linear_combination hbi
      rw [this]; exact 𝔪.finitePart.neg_mem hi
    have hb0 : b ≠ 0 := by
      intro h0; subst h0
      have h1 : (1 : 𝓞 K) ∈ 𝔪.finitePart := by simpa using 𝔪.finitePart.neg_mem hbsub
      exact htop ((Ideal.eq_top_iff_one _).mpr h1)
    have hbcop : Ideal.span {b} ⊔ 𝔪.finitePart = ⊤ := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
      exact ⟨b, Ideal.mem_span_singleton_self b, i, hi, hbi⟩
    have hB_dvd : B.1 ∣ Ideal.span {b} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hbB)
    obtain ⟨C, hBC⟩ := hB_dvd
    have hC0 : C ≠ ⊥ := fun h0 => Ideal.span_singleton_eq_bot.not.mpr hb0 (by rw [hBC, h0, Ideal.mul_bot])
    have hCcop : C ⊔ 𝔪.finitePart = ⊤ :=
      top_unique (hbcop.symm.le.trans (sup_le_sup_right (hBC ▸ Ideal.mul_le_right) _))
    let C' : integralIdealsPrimeTo 𝔪 := ⟨C, hC0, hCcop⟩
    refine ⟨A * C', ?_⟩
    rw [idealClass, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
    let u : congruenceSubgroup 𝔪 := ⟨Units.mk0 (b : K) hbK, b, 1, hb0, one_ne_zero, hbcop, by simp, hbsub, by simp⟩
    refine ⟨u⁻¹, ?_⟩
    apply Subtype.ext
    have hC_eq : (coeFracUnit B.1 B.2.1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) * coeFracUnit C hC0 =
        Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K)) (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hbK) := by
      apply Units.ext
      rw [Units.val_mul, coeFracUnit_coe, coeFracUnit_coe, ← FractionalIdeal.coeIdeal_mul, ← hBC,
        FractionalIdeal.coeIdeal_span_singleton]; rfl
    change ((rayHom 𝔪 u⁻¹).1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      (coeFracUnit (A.1 * C) (mul_ne_zero A.2.1 hC0))⁻¹ * x
    rw [map_inv, Subgroup.coe_inv, hx, coeFracUnit_mul A.1 C A.2.1 hC0, inv_eq_iff_eq_inv]
    calc (rayHom 𝔪 u).1 = coeFracUnit B.1 B.2.1 * coeFracUnit C hC0 := hC_eq.symm
      _ = ((coeFracUnit A.1 A.2.1 * coeFracUnit C hC0)⁻¹ * (coeFracUnit A.1 A.2.1 * (coeFracUnit B.1 B.2.1)⁻¹))⁻¹ := by
          set a' := coeFracUnit A.1 A.2.1
          set b' := coeFracUnit B.1 B.2.1
          set c' := coeFracUnit C hC0
          rw [mul_inv, inv_inv, mul_inv, inv_inv]
          calc b' * c' = (a' * a'⁻¹) * (b' * c') := by rw [mul_inv_cancel, one_mul]
            _ = a' * c' * (a'⁻¹ * b') := by ac_rfl

noncomputable def rayClassToClassGroup (𝔪 : Modulus K) : RayClassGroup 𝔪 →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift (rayHom 𝔪).range ((ClassGroup.mk (R := 𝓞 K) (K := K)).comp (fracPrimeTo 𝔪).subtype) (by
    rintro x ⟨u, rfl⟩
    change ClassGroup.mk (R := 𝓞 K) (K := K) (Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (u.1 : K))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr u.1.ne_zero)) = 1
    rw [ClassGroup.mk_eq_one_iff]
    exact ⟨u.1, FractionalIdeal.coe_spanSingleton (𝓞 K)⁰ (u.1 : K)⟩)

theorem rayClassToClassGroup_idealClass (𝔪 : Modulus K) (J : integralIdealsPrimeTo 𝔪)
    (h0 : (J : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰) :
    rayClassToClassGroup 𝔪 (idealClass 𝔪 J) = ClassGroup.mk0 ⟨(J : Ideal (𝓞 K)), h0⟩ := by
  change ClassGroup.mk (R := 𝓞 K) (K := K) (coeFracUnit J.1 J.2.1) = ClassGroup.mk0 ⟨J.1, h0⟩
  rw [← ClassGroup.mk_mk0 (K := K)]
  rfl

-- Helper: coprime lift of a unit in (𝓞 K ⧸ I)ˣ
omit [NumberField K] in
private lemma exists_coprime_lift {I : Ideal (𝓞 K)} (hI : I ≠ ⊤) (γ : (𝓞 K ⧸ I)ˣ) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ Ideal.span {a} ⊔ I = ⊤ ∧ Ideal.Quotient.mk I a = (γ : 𝓞 K ⧸ I) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (γ : 𝓞 K ⧸ I)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((γ⁻¹ : (𝓞 K ⧸ I)ˣ) : 𝓞 K ⧸ I)
  have hab : a * b - 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, map_one, ha, hb, Units.mul_inv, sub_self])
  have hcop : Ideal.span {a} ⊔ I = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    exact ⟨a * b, Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, -(a * b - 1), I.neg_mem hab, by ring⟩
  have ha0 : a ≠ 0 := by
    intro h0; subst h0
    simp only [Ideal.span_singleton_zero, bot_sup_eq] at hcop
    exact hI hcop
  exact ⟨a, ha0, hcop, ha⟩

private lemma idealClass_span_eq_of_sub_mem {𝔪 : Modulus K} {a b : 𝓞 K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hca : Ideal.span {a} ⊔ 𝔪.finitePart = ⊤) (hcb : Ideal.span {b} ⊔ 𝔪.finitePart = ⊤)
    (hsub : a - b ∈ 𝔪.finitePart) :
    idealClass 𝔪 ⟨Ideal.span {a}, Ideal.span_singleton_eq_bot.not.mpr ha0, hca⟩ =
    idealClass 𝔪 ⟨Ideal.span {b}, Ideal.span_singleton_eq_bot.not.mpr hb0, hcb⟩ := by
  rw [idealClass, MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq]
  have haK : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha0
  have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
  let u : congruenceSubgroup 𝔪 := ⟨Units.mk0 ((b : K) / (a : K)) (div_ne_zero hbK haK),
    b, a, hb0, ha0, hcb, hca, by simpa using 𝔪.finitePart.neg_mem hsub, rfl⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext; apply Units.ext
  change FractionalIdeal.spanSingleton (𝓞 K)⁰ ((b : K) / (a : K)) =
    ((Ideal.span {a} : FractionalIdeal (𝓞 K)⁰ K))⁻¹ * (Ideal.span {b} : FractionalIdeal (𝓞 K)⁰ K)
  rw [div_eq_mul_inv, mul_comm, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.spanSingleton_inv]

noncomputable def resRayMod (𝔪 : Modulus K) : (𝓞 K ⧸ 𝔪.finitePart)ˣ →* RayClassGroup 𝔪 where
  toFun γ := by
    classical
    exact if htop : 𝔪.finitePart = ⊤ then 1
    else
      let h := exists_coprime_lift htop γ
      idealClass 𝔪 ⟨Ideal.span {h.choose}, Ideal.span_singleton_eq_bot.not.mpr h.choose_spec.1, h.choose_spec.2.1⟩
  map_one' := by
    classical
    split_ifs with htop
    · rfl
    · dsimp only
      set h := exists_coprime_lift htop 1
      rw [idealClass_eq_one_iff_exists_generator_fin]
      exact ⟨h.choose, Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, h.choose_spec.2.2, Units.val_one, sub_self]), rfl⟩
  map_mul' γ₁ γ₂ := by
    classical
    split_ifs with htop
    · exact (mul_one (1 : RayClassGroup 𝔪)).symm
    · dsimp only
      set h₁ := exists_coprime_lift htop γ₁
      set h₂ := exists_coprime_lift htop γ₂
      set h₁₂ := exists_coprime_lift htop (γ₁ * γ₂)
      rw [← map_mul]
      have hspan : Ideal.span {h₁.choose} * Ideal.span {h₂.choose} = Ideal.span {h₁.choose * h₂.choose} :=
        Ideal.span_singleton_mul_span_singleton _ _
      have hsub : h₁₂.choose - h₁.choose * h₂.choose ∈ 𝔪.finitePart :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by
          rw [map_sub, map_mul, h₁₂.choose_spec.2.2, h₁.choose_spec.2.2, h₂.choose_spec.2.2, Units.val_mul, sub_self])
      have hcop12 : Ideal.span {h₁.choose * h₂.choose} ⊔ 𝔪.finitePart = ⊤ := by
        rw [← hspan]
        exact Ideal.isCoprime_iff_sup_eq.mp
          ((Ideal.isCoprime_iff_sup_eq.mpr h₁.choose_spec.2.1).mul_left (Ideal.isCoprime_iff_sup_eq.mpr h₂.choose_spec.2.1))
      have heq : (⟨Ideal.span {h₁.choose}, Ideal.span_singleton_eq_bot.not.mpr h₁.choose_spec.1, h₁.choose_spec.2.1⟩ : integralIdealsPrimeTo 𝔪) *
          ⟨Ideal.span {h₂.choose}, Ideal.span_singleton_eq_bot.not.mpr h₂.choose_spec.1, h₂.choose_spec.2.1⟩ =
          ⟨Ideal.span {h₁.choose * h₂.choose}, Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero h₁.choose_spec.1 h₂.choose_spec.1), hcop12⟩ :=
        Subtype.ext hspan
      rw [heq]
      exact idealClass_span_eq_of_sub_mem h₁₂.choose_spec.1 (mul_ne_zero h₁.choose_spec.1 h₂.choose_spec.1)
        h₁₂.choose_spec.2.1 hcop12 hsub

theorem resRayMod_eq_idealClass (𝔪 : Modulus K) (γ : (𝓞 K ⧸ 𝔪.finitePart)ˣ) {c : 𝓞 K}
    (hγ : Ideal.Quotient.mk 𝔪.finitePart c = (γ : 𝓞 K ⧸ 𝔪.finitePart))
    (hm : Ideal.span {c} ∈ integralIdealsPrimeTo 𝔪) :
    resRayMod 𝔪 γ = idealClass 𝔪 ⟨Ideal.span {c}, hm⟩ := by
  classical
  unfold resRayMod
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with htop
  · symm
    rw [idealClass_eq_one_iff_exists_generator_fin]
    exact ⟨c, by rw [htop]; trivial, rfl⟩
  · set h := exists_coprime_lift htop γ
    have hc0 : c ≠ 0 := fun h0 => hm.1 (by simp [h0])
    have hsub : h.choose - c ∈ 𝔪.finitePart :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, h.choose_spec.2.2, hγ, sub_self])
    exact idealClass_span_eq_of_sub_mem h.choose_spec.1 hc0 h.choose_spec.2.1 hm.2 hsub

theorem range_resRayMod (𝔪 : Modulus K) : (resRayMod 𝔪).range = (rayClassToClassGroup 𝔪).ker := by
  ext r
  constructor
  · rintro ⟨γ, rfl⟩
    rw [MonoidHom.mem_ker]
    classical
    by_cases htop : 𝔪.finitePart = ⊤
    · simp [resRayMod, htop]
    · obtain ⟨a, ha0, hcop, ha⟩ := exists_coprime_lift htop γ
      have hm : Ideal.span {a} ∈ integralIdealsPrimeTo 𝔪 := ⟨Ideal.span_singleton_eq_bot.not.mpr ha0, hcop⟩
      rw [resRayMod_eq_idealClass 𝔪 γ ha hm, rayClassToClassGroup_idealClass 𝔪 ⟨Ideal.span {a}, hm⟩
        (mem_nonZeroDivisors_iff_ne_zero.mpr hm.1), ClassGroup.mk0_eq_one_iff]
      exact ⟨a, rfl⟩
  · intro hr
    rw [MonoidHom.mem_ker] at hr
    obtain ⟨J, rfl⟩ := idealClass_surjective 𝔪 r
    have hJ0 : (J : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr J.2.1
    rw [rayClassToClassGroup_idealClass 𝔪 J hJ0, ClassGroup.mk0_eq_one_iff] at hr
    obtain ⟨a, ha⟩ := hr
    have hJeq : (J : Ideal (𝓞 K)) = Ideal.span {a} := ha
    have ha_cop : Ideal.span {a} ⊔ 𝔪.finitePart = ⊤ := hJeq ▸ J.2.2
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at ha_cop
    obtain ⟨s, hs, i, hi, hsi⟩ := ha_cop
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hs
    have hmk_inv : Ideal.Quotient.mk 𝔪.finitePart a * Ideal.Quotient.mk 𝔪.finitePart b = 1 := by
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔪.finitePart), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      have : a * b - 1 = -i := by linear_combination hsi
      rw [this]; exact 𝔪.finitePart.neg_mem hi
    let γ : (𝓞 K ⧸ 𝔪.finitePart)ˣ := ⟨Ideal.Quotient.mk 𝔪.finitePart a, Ideal.Quotient.mk 𝔪.finitePart b,
      hmk_inv, by rw [mul_comm]; exact hmk_inv⟩
    refine ⟨γ, ?_⟩
    have hm : Ideal.span {a} ∈ integralIdealsPrimeTo 𝔪 := hJeq ▸ J.2
    rw [resRayMod_eq_idealClass 𝔪 γ rfl hm]
    congr 1; exact Subtype.ext hJeq.symm

-- Surjectivity of rayClassToClassGroup (Dedekind domain moving lemma!)
theorem rayClassToClassGroup_surjective (𝔪 : Modulus K) : Function.Surjective (rayClassToClassGroup 𝔪) := by
  intro c
  obtain ⟨⟨I, hI0⟩, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : I ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp hI0
  by_cases htop : 𝔪.finitePart = ⊤
  · refine ⟨idealClass 𝔪 ⟨I, hI, by rw [htop]; simp⟩, ?_⟩
    exact rayClassToClassGroup_idealClass 𝔪 ⟨I, hI, by rw [htop]; simp⟩ hI0
  -- Find an integral ideal J coprime to 𝔪.finitePart in the same ideal class as I:
  -- Pick A with A * I principal? Even better: IsDedekindDomain.Ideal.exists_mul_coprime!
  -- Wait: by IsDedekindDomain, pick nonzero a ∈ I, write (a) = I * B, then pick b ∈ B with (b) / B coprime to 𝔪.finitePart!
  -- Specifically: by Chinese Remainder Theorem on S = 𝔪.support, pick x ∈ B such that for every v ∈ S,
  -- x ∈ v^e \ v^{e+1} where e = v_p(B)!
  classical
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨B, hIB⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr haI)
  have hB0 : B ≠ ⊥ := fun h0 => Ideal.span_singleton_eq_bot.not.mpr ha0 (by rw [hIB, h0, Ideal.mul_bot])
  set S := 𝔪.support
  let e : HeightOneSpectrum (𝓞 K) → ℕ := fun v => (UniqueFactorizationMonoid.normalizedFactors B).count v.asIdeal
  -- For each v ∈ S, v^(e v + 1) < v^(e v), so pick x_v ∈ v^(e v) \ v^(e v + 1)
  have hex_v : ∀ v : S, ∃ x : 𝓞 K, x ∈ v.1.asIdeal ^ e v ∧ x ∉ v.1.asIdeal ^ (e v + 1) := by
    intro v
    have hlt : v.1.asIdeal ^ (e v + 1) < v.1.asIdeal ^ e v := by
      refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ _)) ?_
      intro heq
      have h1 : v.1.asIdeal ^ e v * v.1.asIdeal = v.1.asIdeal ^ e v * 1 := by rw [← pow_succ, mul_one]; exact heq
      have h2 := mul_left_cancel₀ (pow_ne_zero (e v) v.1.ne_bot) h1
      exact v.1.isPrime.ne_top (by simpa [Ideal.one_eq_top] using h2)
    exact SetLike.exists_of_lt hlt
  -- Also include B_rest = B / ∏_{v ∈ S} v^(e v), which is coprime to every v ∈ S!
  have hB_prod_dvd : (∏ v ∈ S, v.asIdeal ^ e v) ∣ B := by
    have h1 := UniqueFactorizationMonoid.prod_normalizedFactors hB0
    rw [associated_iff_eq] at h1
    rw [← h1, Finset.prod_multiset_count]
    have heq_f : ∏ v ∈ S, v.asIdeal ^ e v = ∏ v ∈ S.filter (fun v => e v ≠ 0), v.asIdeal ^ e v := by
      symm; refine Finset.prod_subset (Finset.filter_subset _ _) ?_
      intro v hv hnf
      have : e v = 0 := by simpa [hv] using hnf
      simp [this]
    rw [heq_f]
    have himg : (S.filter (fun v => e v ≠ 0)).image HeightOneSpectrum.asIdeal ⊆ (UniqueFactorizationMonoid.normalizedFactors B).toFinset := by
      intro J hJ
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hJ
      simp only [Finset.mem_filter] at hv
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hv.2))
    rw [← Finset.prod_image (f := fun J : Ideal (𝓞 K) => J ^ (UniqueFactorizationMonoid.normalizedFactors B).count J)
      (g := HeightOneSpectrum.asIdeal) (fun _ _ _ _ h => HeightOneSpectrum.ext h)]
    exact Finset.prod_dvd_prod_of_subset _ _ _ himg
  obtain ⟨Brest, hBrest⟩ := hB_prod_dvd
  have hBrest0 : Brest ≠ ⊥ := fun h0 => hB0 (by rw [hBrest, h0, Ideal.mul_bot])
  have hBrest_cop : ∀ v ∈ S, IsCoprime Brest (v.asIdeal ^ (e v + 1)) := by
    intro v hv
    apply IsCoprime.pow_right
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have hle : Brest ≤ v.asIdeal := le_sup_left.trans (v.isMaximal.eq_of_le hne le_sup_right).symm.le
    have hvdvd : v.asIdeal ∣ Brest := Ideal.dvd_iff_le.mpr hle
    have hpow_dvd : v.asIdeal ^ (e v + 1) ∣ B := by
      rw [hBrest, pow_succ]
      exact mul_dvd_mul (Finset.dvd_prod_of_mem _ hv) hvdvd
    have hcnt : e v + 1 ≤ e v := by
      have hle_m : UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ (e v + 1)) ≤
          UniqueFactorizationMonoid.normalizedFactors B :=
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero _ v.ne_bot) hB0).mp hpow_dvd
      have h1 := Multiset.le_iff_count.mp hle_m v.asIdeal
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible v.prime.irreducible,
        normalize_eq, Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at h1
      exact h1
    omega
  -- By CRT on Option S (none => Brest, some v => v^(e v + 1)):
  let Jfam : Option S → Ideal (𝓞 K)
    | none => Brest
    | some v => v.1.asIdeal ^ (e v.1 + 1)
  have hpair : Pairwise (fun i j : Option S => IsCoprime (Jfam i) (Jfam j)) := by
    rintro (none | u) (none | v) hne
    · exact (hne rfl).elim
    · exact hBrest_cop v.1 v.2
    · exact (hBrest_cop u.1 u.2).symm
    · apply IsCoprime.pow
      rw [Ideal.isCoprime_iff_sup_eq]
      exact u.1.isMaximal.coprime_of_ne v.1.isMaximal (fun h => hne (congrArg some (Subtype.ext (HeightOneSpectrum.ext h))))
  let target : ∀ i : Option S, 𝓞 K ⧸ Jfam i
    | none => 0
    | some v => Ideal.Quotient.mk _ (hex_v v).choose
  obtain ⟨q, hq⟩ := (Ideal.quotientInfRingEquivPiQuotient Jfam hpair).surjective target
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hb : ∀ i : Option S, Ideal.Quotient.mk (Jfam i) b = target i := fun i => congrFun hq i
  have hb_Brest : b ∈ Brest := by
    have h := hb none
    simpa [Jfam, target, Ideal.Quotient.eq_zero_iff_mem] using h
  have hb_v : ∀ v : S, b ∈ v.1.asIdeal ^ e v.1 ∧ b ∉ v.1.asIdeal ^ (e v.1 + 1) := by
    intro v
    have h := hb (some v)
    have hsub : b - (hex_v v).choose ∈ v.1.asIdeal ^ (e v.1 + 1) :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Jfam, target, map_sub, sub_eq_zero] using h)
    have h1 := (hex_v v).choose_spec
    constructor
    · have : b = (b - (hex_v v).choose) + (hex_v v).choose := by ring
      rw [this]
      exact (v.1.asIdeal ^ e v.1).add_mem (Ideal.pow_le_pow_right (Nat.le_succ _) hsub) h1.1
    · intro hmem
      apply h1.2
      have : (hex_v v).choose = b - (b - (hex_v v).choose) := by ring
      rw [this]
      exact (v.1.asIdeal ^ (e v.1 + 1)).sub_mem hmem hsub
  -- So b ∈ B = (∏ v ∈ S, v^(e v)) * Brest!
  have hb_B : b ∈ B := by
    have hinf_B : (∏ v ∈ S, v.asIdeal ^ e v) * Brest = (⨅ v : S, v.1.asIdeal ^ e v.1) ⊓ Brest := by
      have hp1 : Pairwise (fun u v : S => IsCoprime (u.1.asIdeal ^ e u.1) (v.1.asIdeal ^ e v.1)) := by
        intro u v huv; apply IsCoprime.pow; rw [Ideal.isCoprime_iff_sup_eq]
        exact u.1.isMaximal.coprime_of_ne v.1.isMaximal (fun h => huv (Subtype.ext (HeightOneSpectrum.ext h)))
      have hp2 : IsCoprime (∏ v ∈ S, v.asIdeal ^ e v) Brest :=
        IsCoprime.prod_left fun v hv => by
          rw [Ideal.isCoprime_iff_sup_eq]
          by_cases he0 : e v = 0
          · simp [he0]
          · exact Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.pow_left (by
              have hcop1 := Ideal.isCoprime_iff_sup_eq.mp (hBrest_cop v hv)
              rw [Ideal.isCoprime_iff_sup_eq, sup_comm]
              by_contra hne
              have hle : Brest ≤ v.asIdeal := le_sup_left.trans (v.isMaximal.eq_of_le hne le_sup_right).symm.le
              have h1 : v.asIdeal ^ (e v + 1) ≤ v.asIdeal := Ideal.pow_le_self (Nat.succ_ne_zero _)
              have : Brest ⊔ v.asIdeal ^ (e v + 1) ≤ v.asIdeal := sup_le hle h1
              rw [hcop1] at this; exact v.isPrime.ne_top (top_unique this)))
      rw [Ideal.mul_eq_inf_of_isCoprime hp2, ← Finset.prod_coe_sort S]
      congr 1
      simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := (Finset.univ : Finset S))
        (J := fun v : S => v.1.asIdeal ^ e v.1) (fun u _ v _ huv => hp1 huv)
    rw [hBrest, hinf_B, Ideal.mem_inf, Submodule.mem_iInf]
    exact ⟨fun v => (hb_v v).1, hb_Brest⟩
  have hb0 : b ≠ 0 := by
    intro h0; subst h0
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv⟩ := hS
      exact (hb_v ⟨v, hv⟩).2 (Submodule.zero_mem _)
    · obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal 𝔪.finitePart htop
      have hM0 : M ≠ ⊥ := fun h => 𝔪.finitePart_ne_bot (le_bot_iff.mp (hle.trans h.le))
      exact hS ⟨⟨M, hM.isPrime, hM0⟩, (Modulus.mem_support_iff 𝔪 _).mpr (Ideal.dvd_iff_le.mpr hle)⟩
  obtain ⟨J, hBJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hb_B)
  have hJ0 : J ≠ ⊥ := fun h0 => Ideal.span_singleton_eq_bot.not.mpr hb0 (by rw [hBJ, h0, Ideal.mul_bot])
  have hJcop : J ⊔ 𝔪.finitePart = ⊤ := by
    rw [sup_eq_top_iff_forall_not_dvd 𝔪.finitePart_ne_bot]
    intro v hvI hvJ
    have hvS : v ∈ S := (Modulus.mem_support_iff 𝔪 v).mpr hvI
    have hpow_dvd : v.asIdeal ^ (e v + 1) ∣ Ideal.span {b} := by
      rw [hBJ, pow_succ]
      exact mul_dvd_mul (hBrest ▸ dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hvS) _) hvJ
    exact (hb_v ⟨v, hvS⟩).2 ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_of_dvd hpow_dvd))
  refine ⟨idealClass 𝔪 ⟨J, hJ0, hJcop⟩, ?_⟩
  rw [rayClassToClassGroup_idealClass 𝔪 ⟨J, hJ0, hJcop⟩ (mem_nonZeroDivisors_iff_ne_zero.mpr hJ0)]
  -- ClassGroup.mk0 J = ClassGroup.mk0 I because B * J = (b) and I * B = (a)!
  have h1 : ClassGroup.mk0 ⟨I, hI0⟩ * ClassGroup.mk0 ⟨B, mem_nonZeroDivisors_iff_ne_zero.mpr hB0⟩ = 1 := by
    rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨a, by simp [hIB]⟩
  have h2 : ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩ *
      ClassGroup.mk0 ⟨B, mem_nonZeroDivisors_iff_ne_zero.mpr hB0⟩ = 1 := by
    rw [← map_mul, mul_comm, ClassGroup.mk0_eq_one_iff]; exact ⟨b, by simp [hBJ]⟩
  exact mul_right_cancel (h2.trans h1.symm)

instance finite_rayClassGroup (𝔪 : Modulus K) : Finite (RayClassGroup 𝔪) := by
  have : Finite (𝓞 K ⧸ 𝔪.finitePart) := Ring.HasFiniteQuotients.finiteQuotient 𝔪.finitePart_ne_bot
  have : Finite (𝓞 K ⧸ 𝔪.finitePart)ˣ := inferInstance
  have : Finite (rayClassToClassGroup 𝔪).ker := by
    rw [← range_resRayMod]
    exact Set.finite_coe_iff.mpr (Set.finite_range _)
  have : Finite (RayClassGroup 𝔪 ⧸ (rayClassToClassGroup 𝔪).ker) :=
    Finite.of_equiv (ClassGroup (𝓞 K))
      (QuotientGroup.quotientKerEquivOfSurjective (rayClassToClassGroup 𝔪)
        (rayClassToClassGroup_surjective 𝔪)).symm.toEquiv
  refine Finite.of_surjective
    (fun p : (RayClassGroup 𝔪 ⧸ (rayClassToClassGroup 𝔪).ker) × (rayClassToClassGroup 𝔪).ker =>
      Quotient.out p.1 * p.2.1) ?_
  intro g
  have hmem : (Quotient.out (QuotientGroup.mk g : RayClassGroup 𝔪 ⧸ (rayClassToClassGroup 𝔪).ker))⁻¹ * g ∈
      (rayClassToClassGroup 𝔪).ker := by
    rw [← QuotientGroup.eq]
    exact Quotient.out_eq (QuotientGroup.mk g : RayClassGroup 𝔪 ⧸ (rayClassToClassGroup 𝔪).ker)
  exact ⟨(QuotientGroup.mk g, ⟨_, hmem⟩), mul_inv_cancel_left _ _⟩

noncomputable instance instFintypeRayClassGroup (𝔪 : Modulus K) : Fintype (RayClassGroup 𝔪) :=
  Fintype.ofFinite _

instance instFiniteRayClassCharacter (𝔪 : Modulus K) : Finite (RayClassCharacter 𝔪) := by
  let n : ℕ+ := ⟨Nat.card (RayClassGroup 𝔪), Nat.card_pos⟩
  refine Finite.of_injective
    (fun (χ : RayClassCharacter 𝔪) (g : RayClassGroup 𝔪) =>
      (⟨χ g, by
        rw [mem_rootsOfUnity]
        exact (map_pow χ g (n : ℕ)).symm.trans (by
          change χ (g ^ Nat.card (RayClassGroup 𝔪)) = 1
          rw [pow_card_eq_one', map_one])⟩ :
        rootsOfUnity n ℂ)) ?_
  intro χ₁ χ₂ h
  ext g
  exact congrArg (fun u : rootsOfUnity n ℂ => (u.1 : ℂ)) (congrFun h g)

noncomputable instance instFintypeRayClassCharacter (𝔪 : Modulus K) : Fintype (RayClassCharacter 𝔪) :=
  Fintype.ofFinite _

end TauCeti.GlobalNumberFields
end

-- === TC 0: TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality ===
section
section

open scoped commutatorElement

section Finite

variable {G : Type*} [Finite G] {M : Type*} [CommRing M] [IsDomain M]






noncomputable instance instFintypeMonoidHomUnits [LeftCancelMonoid G] : Fintype (G →* Mˣ) :=
  Fintype.ofFinite _

namespace CommGroup

variable [CommGroup G] [HasEnoughRootsOfUnity M (Monoid.exponent G)]




theorem sum_monoidHom_apply_eq_zero_of_ne_one {g : G} (hg : g ≠ 1) :
    ∑ χ : G →* Mˣ, (χ g : M) = 0 := by
  -- A specialisation of `sum_hom_units_eq_zero` on the dual group `G →* Mˣ` along the
  -- evaluation homomorphism `χ ↦ χ g`.
  obtain ⟨χ₀, hχ₀⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity G M hg
  exact sum_hom_units_eq_zero ((Units.coeHom M).comp (MonoidHom.eval g))
    fun h ↦ hχ₀ <| Units.val_eq_one.mp <| DFunLike.congr_fun h χ₀





@[simp]
theorem sum_monoidHom_apply_eq_ite [DecidableEq G] (g : G) :
    ∑ χ : G →* Mˣ, (χ g : M) = if g = 1 then (Nat.card G : M) else 0 := by
  split
  · next hg =>
    subst hg
    -- the dual of `G` has the cardinality of `G`, by Mathlib's character duality
    have hcard : Fintype.card (G →* Mˣ) = Nat.card G := by
      simpa using card_monoidHom_of_hasEnoughRootsOfUnity G M
    simp [hcard]
  · next hg => exact sum_monoidHom_apply_eq_zero_of_ne_one hg








@[simp]
theorem sum_inv_mul_monoidHom_apply_eq_ite [DecidableEq G] (σ g : G) :
    ∑ χ : G →* Mˣ, (((χ σ)⁻¹ : Mˣ) : M) * ((χ g : Mˣ) : M) =
      if g = σ then (Nat.card G : M) else 0 := by
  have key : ∀ χ : G →* Mˣ, (((χ σ)⁻¹ : Mˣ) : M) * ((χ g : Mˣ) : M) = ((χ (σ⁻¹ * g) : Mˣ) : M) :=
    fun χ ↦ by rw [map_mul, map_inv, Units.val_mul]
  simp only [key, sum_monoidHom_apply_eq_ite, inv_mul_eq_one, eq_comm]

end CommGroup

end Finite

section Fintype

variable {G : Type*} [Fintype G] [CommGroup G] {M : Type*} [CommRing M] [IsDomain M]
  [HasEnoughRootsOfUnity M (Monoid.exponent G)]






theorem CommGroup.sum_inv_smul_sum_smul {V : Type*} [AddCommMonoid V] [Module M V]
    (u : G → V) (σ : G) :
    ∑ χ : G →* Mˣ, (((χ σ)⁻¹ : Mˣ) : M) • ∑ g, ((χ g : Mˣ) : M) • u g =
      (Nat.card G : M) • u σ := by
  classical
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_inv_mul_monoidHom_apply_eq_ite, ite_smul, zero_smul]
  simp



theorem CommGroup.eq_inv_card_smul_sum_inv_smul_sum_smul {K V : Type*} [Field K]
    [HasEnoughRootsOfUnity K (Monoid.exponent G)] [NeZero (Nat.card G : K)]
    [AddCommMonoid V] [Module K V] (u : G → V) (σ : G) :
    u σ = (Nat.card G : K)⁻¹ • ∑ χ : G →* Kˣ,
      (((χ σ)⁻¹ : Kˣ) : K) • ∑ g, (χ g : K) • u g := by
  rw [CommGroup.sum_inv_smul_sum_smul, inv_smul_smul₀ (NeZero.ne _)]

end Fintype

variable {G : Type*} [Finite G] {M : Type*} [CommRing M] [IsDomain M]

namespace TauCeti

variable [Group G]






@[simp]
theorem sum_monoidHom_apply_eq_card_of_mem_commutator {g : G} (hg : g ∈ commutator G) :
    ∑ χ : G →* Mˣ, (χ g : M) = Nat.card (G →* Mˣ) := by
  have h (χ : G →* Mˣ) : (χ g : M) = 1 := by
    rw [MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker χ hg), Units.val_one]
  simp [h, Nat.card_eq_fintype_card]








theorem exists_sum_inv_mul_monoidHom_apply_ne_ite [DecidableEq G] (hG : ¬ IsMulCommutative G)
    (hcard : (Nat.card (G →* Mˣ) : M) ≠ 0) :
    ∃ σ g : G, ∑ χ : G →* Mˣ, (((χ σ)⁻¹ : Mˣ) : M) * ((χ g : Mˣ) : M) ≠
      if g = σ then (Nat.card G : M) else 0 := by
  obtain ⟨a, b, hab⟩ : ∃ a b : G, ⁅a, b⁆ ≠ 1 := by
    contrapose! hG
    exact IsMulCommutative.of_comm fun a b ↦ commutatorElement_eq_one_iff_mul_comm.mp (hG a b)
  refine ⟨1, ⁅a, b⁆, ?_⟩
  rw [if_neg hab]
  simp only [map_one, inv_one, Units.val_one, one_mul]
  rw [sum_monoidHom_apply_eq_card_of_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))]
  exact hcard

end TauCeti
end
end

-- === M72 1: Mathproof.Manin72Full.DischargePrimeAP3Fourier ===
section
section














namespace ManinKP.PrimeAP3

open Complex Finset


noncomputable def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_nat_mul (j : ℕ) (t : ℝ) : eC (j * t) = eC t ^ j := by
  unfold eC; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma eC_int (k : ℤ) : eC k = 1 := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

lemma eC_eq_one_iff (t : ℝ) : eC t = 1 ↔ ∃ k : ℤ, t = k := by
  constructor
  · intro h
    unfold eC at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((t : ℂ)) = (k : ℂ) := by
      apply mul_left_cancel₀ h2
      rw [hk]; ring
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact eC_int k

lemma norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [Complex.norm_exp]
  simp

lemma conj_eC (t : ℝ) : (starRingEnd ℂ) (eC t) = eC (-t) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  push_cast; ring

lemma eC_sum {α : Type*} (s : Finset α) (g : α → ℝ) : eC (∑ a ∈ s, g a) = ∏ a ∈ s, eC (g a) := by
  unfold eC
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]


theorem orth1 (M : ℕ) (hM : 0 < M) (k : ℤ) :
    ∑ j ∈ range M, eC ((j : ℝ) * k / M) = if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  have hj : ∀ j : ℕ, eC ((j : ℝ) * k / M) = eC ((k : ℝ) / M) ^ j := by
    intro j; rw [← eC_nat_mul]; ring_nf
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have h1 : ∀ j : ℕ, eC ((j : ℝ) * (((M : ℤ) * m : ℤ) : ℝ) / M) = 1 := by
      intro j
      have : (j : ℝ) * (((M : ℤ) * m : ℤ) : ℝ) / M = ((j * m : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this]; exact eC_int _
    rw [Finset.sum_congr rfl (fun j _ => h1 j)]; simp
  simp_rw [hj]
  · have hne : eC ((k : ℝ) / M) ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := (eC_eq_one_iff _).1 h1
      apply hd
      refine ⟨m, ?_⟩
      have : (k : ℝ) = M * m := by rw [← hm]; field_simp
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : eC ((k : ℝ) / M) ^ M = 1 := by
      rw [← eC_nat_mul, mul_div_cancel₀ _ hMr]; exact eC_int k
    rw [this, sub_self, zero_div]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


def grid (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ : ι => range M


noncomputable def ph (M : ℕ) (ξ : ι → ℕ) (x : ι → ℤ) : ℝ :=
  (∑ i, (ξ i : ℝ) * (x i : ℝ)) / M

lemma ph_add (M : ℕ) (ξ : ι → ℕ) (x y : ι → ℤ) : ph M ξ (x + y) = ph M ξ x + ph M ξ y := by
  unfold ph; rw [← add_div, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; push_cast; ring

lemma ph_zsmul (M : ℕ) (ξ : ι → ℕ) (k : ℤ) (x : ι → ℤ) : ph M ξ (k • x) = k * ph M ξ x := by
  unfold ph; rw [mul_div_assoc', Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma ph_sub (M : ℕ) (ξ : ι → ℕ) (x y : ι → ℤ) : ph M ξ (x - y) = ph M ξ x - ph M ξ y := by
  have := ph_add M ξ (x - y) y
  rw [sub_add_cancel] at this
  linarith


theorem orthN (M : ℕ) (hM : 0 < M) (x : ι → ℤ) :
    ∑ ξ ∈ grid ι M, eC (ph M ξ x) =
      if ∀ i, (M : ℤ) ∣ x i then (M : ℂ) ^ Fintype.card ι else 0 := by
  have h1 : ∀ ξ : ι → ℕ, eC (ph M ξ x) = ∏ i, eC ((ξ i : ℝ) * (x i : ℝ) / M) := by
    intro ξ; unfold ph; rw [← eC_sum]; congr 1
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [h1]
  unfold grid
  rw [← Finset.prod_univ_sum (t := fun _ => range M)
    (f := fun i j => eC ((j : ℝ) * (x i : ℝ) / M))]
  simp_rw [orth1 M hM]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun i _ => if_pos (h i)]
    simp
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)


noncomputable def FT (M : ℕ) (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (k : ℤ) (ξ : ι → ℕ) : ℂ :=
  ∑ x ∈ A, (f x : ℂ) * eC (k * ph M ξ x)


noncomputable def tcount (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ) : ℝ :=
  ∑ x ∈ A₁, ∑ y ∈ A₂, ∑ z ∈ A₃, if x + (2 : ℤ) • y = z then f₁ x * f₂ y * f₃ z else 0


def Separated (M : ℕ) (A₁ A₂ A₃ : Finset (ι → ℤ)) : Prop :=
  ∀ x ∈ A₁, ∀ y ∈ A₂, ∀ z ∈ A₃, (∀ i, (M : ℤ) ∣ (x + (2 : ℤ) • y - z) i) → x + (2 : ℤ) • y = z


theorem ternary_identity (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) :
    ∑ ξ ∈ grid ι M, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ =
      (M : ℂ) ^ Fintype.card ι * (tcount A₁ A₂ A₃ f₁ f₂ f₃ : ℂ) := by
  unfold FT tcount
  have hexp : ∀ ξ : ι → ℕ,
      (∑ x ∈ A₁, (f₁ x : ℂ) * eC ((1 : ℤ) * ph M ξ x)) *
        (∑ y ∈ A₂, (f₂ y : ℂ) * eC ((2 : ℤ) * ph M ξ y)) *
          (∑ z ∈ A₃, (f₃ z : ℂ) * eC ((-1 : ℤ) * ph M ξ z)) =
      ∑ x ∈ A₁, ∑ y ∈ A₂, ∑ z ∈ A₃,
        ((f₁ x : ℂ) * f₂ y * f₃ z) * eC (ph M ξ (x + (2 : ℤ) • y - z)) := by
    intro ξ
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ph_sub, ph_add, ph_zsmul]
    have : ph M ξ x + (2 : ℤ) * ph M ξ y - ph M ξ z =
        (1 : ℤ) * ph M ξ x + (2 : ℤ) * ph M ξ y + (-1 : ℤ) * ph M ξ z := by push_cast; ring
    rw [this, eC_add, eC_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← Finset.mul_sum, orthN M hM]
  by_cases he : x + (2 : ℤ) • y = z
  · have hd : ∀ i, (M : ℤ) ∣ (x + (2 : ℤ) • y - z) i := by
      intro i; rw [he, sub_self]; exact dvd_zero _
    rw [if_pos hd, if_pos he]; push_cast; ring
  · have hd : ¬ ∀ i, (M : ℤ) ∣ (x + (2 : ℤ) • y - z) i := fun hd => he (hsep x hx y hy z hz hd)
    rw [if_neg hd, if_neg he]; simp


def SepMul (M : ℕ) (k : ℤ) (A : Finset (ι → ℤ)) : Prop :=
  ∀ x ∈ A, ∀ x' ∈ A, (∀ i, (M : ℤ) ∣ (k • (x - x')) i) → x = x'


theorem parseval (M : ℕ) (hM : 0 < M) (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (k : ℤ)
    (hsep : SepMul M k A) :
    ∑ ξ ∈ grid ι M, ‖FT M A f k ξ‖ ^ 2 = (M : ℝ) ^ Fintype.card ι * ∑ x ∈ A, f x ^ 2 := by
  have key : ∀ ξ : ι → ℕ, ((‖FT M A f k ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ A, ∑ x' ∈ A, ((f x : ℂ) * f x') * eC (ph M ξ (k • (x - x'))) := by
    intro ξ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', FT, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [map_mul, conj_eC, Complex.conj_ofReal, ph_zsmul, ph_sub]
    have : (k : ℝ) * (ph M ξ x - ph M ξ x') = k * ph M ξ x + -(k * ph M ξ x') := by ring
    rw [this, eC_add]; ring
  have hC : ((∑ ξ ∈ grid ι M, ‖FT M A f k ξ‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) ^ Fintype.card ι * ∑ x ∈ A, f x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [key]
    rw [Finset.sum_comm]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · rw [← Finset.mul_sum, orthN M hM, if_pos]
      · ring
      · intro i; rw [sub_self, smul_zero]; exact dvd_zero _
    · intro x' hx' hne
      rw [← Finset.mul_sum, orthN M hM, if_neg, mul_zero]
      intro hd
      exact hne (hsep x hx x' hx' hd).symm
    · intro h; exact absurd hx h
  exact_mod_cast hC


theorem sum_norm_mul_le {α : Type*} (s : Finset α) (b c : α → ℂ) :
    ∑ a ∈ s, ‖b a‖ * ‖c a‖ ≤
      Real.sqrt (∑ a ∈ s, ‖b a‖ ^ 2) * Real.sqrt (∑ a ∈ s, ‖c a‖ ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  exact Finset.sum_mul_sq_le_sq_mul_sq s (fun a => ‖b a‖) fun a => ‖c a‖



theorem restricted_trilinear_bound {α : Type*} (G E : Finset α) (hE : E ⊆ G) (a b c : α → ℂ)
    (η : ℝ) (hη0 : 0 ≤ η) (ha : ∀ ξ ∈ E, ‖a ξ‖ ≤ η) :
    ‖∑ ξ ∈ E, a ξ * b ξ * c ξ‖ ≤
      η * (Real.sqrt (∑ ξ ∈ G, ‖b ξ‖ ^ 2) * Real.sqrt (∑ ξ ∈ G, ‖c ξ‖ ^ 2)) := by
  have hη : ∀ ξ ∈ E, ‖a ξ * b ξ * c ξ‖ ≤ η * (‖b ξ‖ * ‖c ξ‖) := by
    intro ξ hξ
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha ξ hξ) (by positivity)
  calc ‖∑ ξ ∈ E, a ξ * b ξ * c ξ‖ ≤ ∑ ξ ∈ E, ‖a ξ * b ξ * c ξ‖ := norm_sum_le _ _
    _ ≤ ∑ ξ ∈ E, η * (‖b ξ‖ * ‖c ξ‖) := Finset.sum_le_sum hη
    _ = η * ∑ ξ ∈ E, ‖b ξ‖ * ‖c ξ‖ := by rw [Finset.mul_sum]
    _ ≤ η * ∑ ξ ∈ G, ‖b ξ‖ * ‖c ξ‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hE fun _ _ _ => by positivity) hη0
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_norm_mul_le G b c) hη0



theorem tcount_major_minor (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h2 : SepMul M 2 A₂)
    (h3 : SepMul M (-1) A₃) (E : Finset (ι → ℕ)) (hE : E ⊆ grid ι M) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ ξ ∈ grid ι M \ E, ‖FT M A₁ f₁ 1 ξ‖ ≤ η) :
    ‖(M : ℂ) ^ Fintype.card ι * (tcount A₁ A₂ A₃ f₁ f₂ f₃ : ℂ) -
        ∑ ξ ∈ E, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ‖ ≤
      η * ((M : ℝ) ^ Fintype.card ι *
        (Real.sqrt (∑ y ∈ A₂, f₂ y ^ 2) * Real.sqrt (∑ z ∈ A₃, f₃ z ^ 2))) := by
  rw [← ternary_identity M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep, ← Finset.sum_sdiff hE, add_sub_cancel_right]
  have hb := restricted_trilinear_bound (grid ι M) (grid ι M \ E) Finset.sdiff_subset
    (FT M A₁ f₁ 1) (FT M A₂ f₂ 2) (FT M A₃ f₃ (-1)) η hη0 hη
  rw [parseval M hM A₂ f₂ 2 h2, parseval M hM A₃ f₃ (-1) h3,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hb
  have hMs : Real.sqrt ((M : ℝ) ^ Fintype.card ι) * Real.sqrt ((M : ℝ) ^ Fintype.card ι) =
      (M : ℝ) ^ Fintype.card ι := Real.mul_self_sqrt (by positivity)
  calc _ ≤ _ := hb
    _ = _ := by
      linear_combination (η * Real.sqrt (∑ y ∈ A₂, f₂ y ^ 2) * Real.sqrt (∑ z ∈ A₃, f₃ z ^ 2)) * hMs

end ManinKP.PrimeAP3
end
end

-- === M72 2: Mathproof.Manin72Full.DischargePrimeAP3Hyp ===
section
section




























namespace ManinKP.PrimeAP3

open NumberField Module

section Defs

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


def InBox (b : Basis ι ℤ (𝓞 K)) (l u : ι → ℤ) (x : 𝓞 K) : Prop :=
  ∀ i, l i ≤ b.repr x i ∧ b.repr x i < u i


noncomputable def boxFinset (b : Basis ι ℤ (𝓞 K)) (l u : ι → ℤ) : Finset (𝓞 K) :=
  (Fintype.piFinset fun i => Finset.Ico (l i) (u i)).map b.equivFun.symm.toEquiv.toEmbedding

lemma mem_boxFinset (b : Basis ι ℤ (𝓞 K)) (l u : ι → ℤ) (x : 𝓞 K) :
    x ∈ boxFinset b l u ↔ InBox b l u x := by
  unfold boxFinset InBox
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have h := congrFun (b.equivFun.apply_symm_apply y) i
    rw [Basis.equivFun_apply] at h
    simp only [Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
    rw [h]; exact hy i
  · intro h
    refine ⟨b.equivFun x, fun i => ?_, ?_⟩
    · simpa [Basis.equivFun_apply] using h i
    · simp only [Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply]

def boxVol (l u : ι → ℤ) : ℝ := ∏ i, ((u i : ℝ) - l i)


noncomputable def primeWeight (I : Ideal (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in
  if ∃ J : Ideal (𝓞 K), J.IsPrime ∧ J ≠ ⊥ ∧ Ideal.span {x} = I * J then
    Real.log ((Ideal.absNorm (Ideal.span {x}) : ℝ) / Ideal.absNorm I)
  else 0


def InClass (I 𝔮 : Ideal (𝓞 K)) (c x : 𝓞 K) : Prop := x ∈ I ∧ x - c ∈ I * 𝔮


def IsGenerator (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) : Prop := Ideal.span {c} ⊔ I * 𝔮 = I


noncomputable def phiK (𝔮 : Ideal (𝓞 K)) : ℕ := Nat.card (𝓞 K ⧸ 𝔮)ˣ


noncomputable def classSum (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K)
    (l u : ι → ℤ) : ℝ :=
  open Classical in
  ∑ x ∈ (boxFinset b l u).filter (InClass I 𝔮 c), primeWeight I x


noncomputable def classExpSum (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K)
    (l u : ι → ℤ) (θ : ι → ℝ) : ℂ :=
  open Classical in
  ∑ x ∈ (boxFinset b l u).filter (InClass I 𝔮 c),
    (primeWeight I x : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ))


def BoxIn (N : ℝ) (l u : ι → ℤ) : Prop := ∀ i, -N ≤ l i ∧ l i ≤ u i ∧ (u i : ℝ) ≤ N



def MinorArc (N Q : ℝ) (θ : ι → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q → ∀ a : ι → ℤ, ∃ i, Q / N < |(q : ℝ) * θ i - a i|

end Defs









































def MitsuiBoxPNT : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ A B : ℝ, 0 < A → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ 𝔮 : Ideal (𝓞 K), 𝔮 ≠ ⊥ →
      (Ideal.absNorm 𝔮 : ℝ) ≤ Real.log N ^ B → ∀ c ∈ I, ∀ l u : ι → ℤ, BoxIn N l u →
        |classSum b I 𝔮 c l u -
            (open Classical in if IsGenerator I 𝔮 c then
              boxVol l u / (dedekindZeta_residue K * Ideal.absNorm I * phiK 𝔮) else 0)| ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)


































def MitsuiMinorArc : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (I 𝔪 : Ideal (𝓞 K)), I ≠ ⊥ → 𝔪 ≠ ⊥ → ∀ A : ℝ, 0 < A →
    ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N → ∀ c ∈ I, ∀ l u : ι → ℤ, BoxIn N l u →
      ∀ θ : ι → ℝ, MinorArc N (Real.log N ^ B) θ →
        ‖classExpSum b I 𝔪 c l u θ‖ ≤ C * N ^ Fintype.card ι * Real.log N ^ (-A)




























def CircleMethodCore : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
    (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
    (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
    (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
    (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
    (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
    ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∃ x y : 𝓞 K, (∀ i, |(b.repr x i : ℝ) - N * u i| ≤ δ * N) ∧
        (∀ i, |(b.repr y i : ℝ) - N * v i| ≤ δ * N) ∧
        InClass (I 0) (𝔪c 0) (c 0) x ∧ InClass (I 1) (𝔪c 1) (c 1) y ∧
        InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y) ∧
        0 < primeWeight (I 0) x ∧ 0 < primeWeight (I 1) y ∧ 0 < primeWeight (I 2) (x + 2 * y)

end ManinKP.PrimeAP3
end
end

-- === M72 3: Mathproof.Manin72Full.DischargePrimeAP3Kai ===
section
section




























namespace ManinKP.PrimeAP3

open NumberField Module Finset ComplexConjugate

section U2

variable {G : Type*} [AddCommGroup G] [DecidableEq G]



noncomputable def quadSum (A : Finset G) (f : G → ℂ) : ℂ :=
  ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
    if y + z - x ∈ A then f x * conj (f y) * conj (f z) * f (y + z - x) else 0


noncomputable def quadCount (A : Finset G) : ℕ :=
  ((A ×ˢ A ×ˢ A).filter fun p => p.2.1 + p.2.2 - p.1 ∈ A).card


noncomputable def gowersU2 (A : Finset G) (f : G → ℂ) : ℝ :=
  ((quadSum A f).re / quadCount A) ^ ((1 : ℝ) / 4)


noncomputable def sumset (A : Finset G) : Finset G := (A ×ˢ A).image fun p => p.1 + p.2


noncomputable def repf (A : Finset G) (f : G → ℂ) (s : G) : ℂ :=
  ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s), f p.1 * f p.2

lemma sum_repf (A : Finset G) (f : G → ℂ) :
    ∑ s ∈ sumset A, repf A f s = (∑ x ∈ A, f x) ^ 2 := by
  unfold repf sumset
  rw [Finset.sum_fiberwise_of_maps_to (g := fun p : G × G => p.1 + p.2)
    (fun p hp => Finset.mem_image_of_mem _ hp), sq, Finset.sum_mul_sum, Finset.sum_product]

lemma repf_mul_conj (A : Finset G) (f : G → ℂ) (s : G) :
    repf A f s * conj (repf A f s) =
      ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s),
        ∑ q ∈ (A ×ˢ A).filter (fun q => q.1 + q.2 = s),
          f p.1 * f p.2 * (conj (f q.1) * conj (f q.2)) := by
  unfold repf
  rw [map_sum, Finset.sum_mul_sum]
  simp only [map_mul]


theorem quadSum_eq_sum_normSq (A : Finset G) (f : G → ℂ) :
    quadSum A f = ∑ s ∈ sumset A, ((‖repf A f s‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ s, ((‖repf A f s‖ ^ 2 : ℝ) : ℂ) = repf A f s * conj (repf A f s) := by
    intro s; rw [Complex.mul_conj']; push_cast; rfl
  simp_rw [h1, repf_mul_conj]
  -- collapse the fibres over `s`
  have h2 : ∑ s ∈ sumset A, ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s),
        ∑ q ∈ (A ×ˢ A).filter (fun q => q.1 + q.2 = s),
          f p.1 * f p.2 * (conj (f q.1) * conj (f q.2)) =
      ∑ p ∈ A ×ˢ A, ∑ q ∈ (A ×ˢ A).filter (fun q => q.1 + q.2 = p.1 + p.2),
          f p.1 * f p.2 * (conj (f q.1) * conj (f q.2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : G × G => p.1 + p.2)
      (t := sumset A) (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2]
  rw [h2]
  unfold quadSum
  symm; rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- Σ_w Σ_{(y,z), y+z = x+w} = Σ_y Σ_z [y+z−x ∈ A]
  simp_rw [Finset.sum_filter, Finset.sum_product]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h3 : ∀ w, (y + z = x + w) ↔ (w = y + z - x) := by
    intro w; constructor <;> intro h
    · rw [h]; abel
    · rw [h]; abel
  simp_rw [h3]
  rw [Finset.sum_ite_eq']
  split_ifs <;> ring

lemma quadSum_re_eq (A : Finset G) (f : G → ℂ) :
    (quadSum A f).re = ∑ s ∈ sumset A, ‖repf A f s‖ ^ 2 := by
  rw [quadSum_eq_sum_normSq, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma quadSum_re_nonneg (A : Finset G) (f : G → ℂ) : 0 ≤ (quadSum A f).re := by
  rw [quadSum_re_eq]; positivity

lemma quadCount_le (A : Finset G) : quadCount A ≤ A.card ^ 3 := by
  unfold quadCount
  calc _ ≤ (A ×ˢ A ×ˢ A).card := Finset.card_filter_le _ _
    _ = _ := by simp [Finset.card_product]; ring


theorem quadSum_twist (A : Finset G) (f : G → ℂ) (φ : G →+ ℝ) :
    quadSum A (fun x => f x * eC (φ x)) = quadSum A f := by
  unfold quadSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · rw [map_mul, map_mul, conj_eC, conj_eC]
    have e : eC (φ x) * eC (-φ y) * eC (-φ z) * eC (φ (y + z - x)) = 1 := by
      rw [← eC_add, ← eC_add, ← eC_add, map_sub, map_add]
      have : φ x + -φ y + -φ z + (φ y + φ z - φ x) = 0 := by ring
      rw [this, eC_zero]
    linear_combination (f x * conj (f y) * conj (f z) * f (y + z - x)) * e
  · rfl



theorem norm_sum_twist_pow_four_le_quadSum (A : Finset G) (f : G → ℂ) (φ : G →+ ℝ) :
    ‖∑ x ∈ A, f x * eC (φ x)‖ ^ 4 ≤ (sumset A).card * (quadSum A f).re := by
  set g : G → ℂ := fun x => f x * eC (φ x)
  rw [← quadSum_twist A f φ, quadSum_re_eq]
  have h1 : ‖∑ x ∈ A, g x‖ ^ 4 = ‖∑ s ∈ sumset A, repf A g s‖ ^ 2 := by
    rw [sum_repf, norm_pow]; ring
  rw [h1]
  calc ‖∑ s ∈ sumset A, repf A g s‖ ^ 2 ≤ (∑ s ∈ sumset A, ‖repf A g s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq



theorem norm_sum_twist_pow_four_le (A : Finset G) (f : G → ℂ) (φ : G →+ ℝ) :
    ‖∑ x ∈ A, f x * eC (φ x)‖ ^ 4 ≤
      (sumset A).card * (quadCount A * gowersU2 A f ^ 4) := by
  refine (norm_sum_twist_pow_four_le_quadSum A f φ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases Nat.eq_zero_or_pos (quadCount A) with h0 | hpos
  · -- no quadruples: then `A` is empty (`(x,x,x)` is a quadruple), so the sum vanishes
    have hA : A = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have : (x, x, x) ∈ (A ×ˢ A ×ˢ A).filter fun p => p.2.1 + p.2.2 - p.1 ∈ A := by
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hx, hx, hx⟩, by simpa using hx⟩
      unfold quadCount at h0
      rw [Finset.card_eq_zero] at h0
      rw [h0] at this; simp at this
    subst hA; simp only [quadSum, Finset.sum_empty, Complex.zero_re]; positivity
  · have hq : (0 : ℝ) < quadCount A := by exact_mod_cast hpos
    unfold gowersU2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (quadSum_re_nonneg A f) hq.le)]
    norm_num
    rw [mul_div_cancel₀ _ hq.ne']

end U2

section Congruence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma card_grid (M : ℕ) : (grid ι M).card = M ^ Fintype.card ι := by
  simp [grid, Fintype.card_piFinset]




theorem norm_sum_congr_le (M : ℕ) (hM : 0 < M) (B : Finset (ι → ℤ)) (F : (ι → ℤ) → ℂ)
    (r : ι → ℤ) (E : ℝ) (hE : ∀ ξ ∈ grid ι M, ‖∑ x ∈ B, F x * eC (ph M ξ x)‖ ≤ E) :
    ‖∑ x ∈ B.filter (fun x => ∀ i, (M : ℤ) ∣ x i - r i), F x‖ ≤ E := by
  have hMn : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := by positivity
  have key : (∑ x ∈ B.filter (fun x => ∀ i, (M : ℤ) ∣ x i - r i), F x) =
      ((M : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ ξ ∈ grid ι M, eC (-ph M ξ r) * ∑ x ∈ B, F x * eC (ph M ξ x) := by
    rw [Finset.sum_filter]
    have h1 : ∀ x : ι → ℤ, (if ∀ i, (M : ℤ) ∣ x i - r i then F x else 0) =
        ((M : ℂ) ^ Fintype.card ι)⁻¹ * ∑ ξ ∈ grid ι M, eC (-ph M ξ r) * (F x * eC (ph M ξ x)) := by
      intro x
      have ho := orthN M hM (x - r)
      have h2 : ∀ ξ ∈ grid ι M, eC (-ph M ξ r) * (F x * eC (ph M ξ x)) =
          F x * eC (ph M ξ (x - r)) := by
        intro ξ _
        rw [ph_sub, sub_eq_add_neg, eC_add]; ring
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ho]
      have hM0 : ((M : ℂ) ^ Fintype.card ι) ≠ 0 := by
        have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
        exact pow_ne_zero _ this
      simp only [Pi.sub_apply]
      split_ifs with h
      · field_simp
      · simp
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
  rw [key, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((M : ℝ) ^ Fintype.card ι)⁻¹ *
        ‖∑ ξ ∈ grid ι M, eC (-ph M ξ r) * ∑ x ∈ B, F x * eC (ph M ξ x)‖
      ≤ ((M : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ξ ∈ grid ι M, E := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ => ?_)
        rw [norm_mul, norm_eC, one_mul]; exact hE ξ hξ
    _ = E := by
        rw [Finset.sum_const, card_grid, nsmul_eq_mul]; push_cast
        field_simp

end Congruence



section Kai

variable {K : Type*} [Field K] [NumberField K]



noncomputable def vonMangoldtK (c : Ideal (𝓞 K)) : ℝ :=
  open Classical in
  if h : ∃ p : Ideal (𝓞 K), p.IsPrime ∧ p ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ c = p ^ m then
    Real.log (Ideal.absNorm h.choose) else 0



noncomputable def vonMangoldtA (a : Ideal (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in
  if h : ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J then vonMangoldtK h.choose else 0


noncomputable def primorialLt (Q : ℝ) : ℕ :=
  ∏ p ∈ (Finset.range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q), p



noncomputable def cramerA (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in
  if Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a = a then
    (dedekindZeta_residue K)⁻¹ * ((primorialLt Q : ℝ) ^ finrank ℚ K /
      (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ))
  else 0


noncomputable def canNorm (x : K) : ℝ := ⨆ σ : K →+* ℂ, ‖σ x‖

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def basisSupNorm {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) : ℝ :=
  ⨆ i, |(β.repr x i : ℝ)|



def NormLengthCompatible (CK : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Prop :=
  ∀ x : a,
    CK⁻¹ * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) * basisSupNorm β x ≤
        canNorm ((x : 𝓞 K) : K) ∧
      canNorm ((x : 𝓞 K) : K) ≤
        CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) * basisSupNorm β x

open Classical in

noncomputable def cubeA {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) : Finset (𝓞 K) :=
  (Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋).image
    fun v => ((β.equivFun.symm v : a) : 𝓞 K)



noncomputable def kaiDiff (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ))
    (x : 𝓞 K) : ℂ :=
  open Classical in
  if h : x ∈ a then
    (if (fun i => (β.repr ⟨x, h⟩ i : ℝ)) ∈ S then
      ((vonMangoldtA a x - cramerA Q a x : ℝ) : ℂ) else 0)
  else 0

end Kai

open Classical in



















def KaiCor92U2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 1 < A → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ Q : ℝ,
      Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q → Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
        gowersU2 (cubeA β N) (kaiDiff Q β S) ≤ C * Real.log N ^ (-A)



section Cube

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma card_Icc_neg (k : ℤ) (hk : 0 ≤ k) : ((Finset.Icc (-k) k).card : ℝ) = 2 * k + 1 := by
  rw [Int.card_Icc]
  have : k + 1 - -k = 2 * k + 1 := by ring
  rw [this]
  have h2 : (((2 * k + 1).toNat : ℕ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 2 * k + 1 by omega)
  rw [h2]; push_cast; ring

lemma card_piFinset_Icc (k : ℤ) (hk : 0 ≤ k) :
    ((Fintype.piFinset fun _ : ι => Finset.Icc (-k) k).card : ℝ) = (2 * k + 1) ^ Fintype.card ι := by
  rw [Fintype.card_piFinset]; push_cast
  rw [Finset.prod_congr rfl fun _ _ => card_Icc_neg k hk, Finset.prod_const, Finset.card_univ]

open Classical

lemma sumset_cubeA_subset {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) :
    sumset (cubeA β N) ⊆ (Fintype.piFinset fun _ : ι => Finset.Icc (-(2 * ⌊N⌋)) (2 * ⌊N⌋)).image
      fun v => ((β.equivFun.symm v : a) : 𝓞 K) := by
  intro s hs
  unfold sumset cubeA at hs
  simp only [Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Prod.exists] at hs
  obtain ⟨x, y, ⟨⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩⟩, rfl⟩ := hs
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨v + w, fun i => ⟨by simp only [Pi.add_apply]; linarith [(hv i).1, (hw i).1],
    by simp only [Pi.add_apply]; linarith [(hv i).2, (hw i).2]⟩, ?_⟩
  rw [map_add]; rfl

lemma card_sumset_cubeA_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 0 ≤ N) :
    ((sumset (cubeA β N)).card : ℝ) ≤ (4 * N + 1) ^ Fintype.card ι := by
  have hk : 0 ≤ ⌊N⌋ := Int.floor_nonneg.2 hN
  calc ((sumset (cubeA β N)).card : ℝ)
      ≤ ((Fintype.piFinset fun _ : ι => Finset.Icc (-(2 * ⌊N⌋)) (2 * ⌊N⌋)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card (sumset_cubeA_subset β N)).trans Finset.card_image_le
    _ = (2 * ((2 * ⌊N⌋ : ℤ) : ℝ) + 1) ^ Fintype.card ι := card_piFinset_Icc _ (by omega)
    _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Int.floor_le N
        push_cast; linarith

lemma card_cubeA_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 0 ≤ N) :
    ((cubeA β N).card : ℝ) ≤ (2 * N + 1) ^ Fintype.card ι := by
  have hk : 0 ≤ ⌊N⌋ := Int.floor_nonneg.2 hN
  calc ((cubeA β N).card : ℝ)
      ≤ ((Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ = (2 * (⌊N⌋ : ℝ) + 1) ^ Fintype.card ι := card_piFinset_Icc _ hk
    _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Int.floor_le N
        linarith





theorem norm_cubeA_twist_pow_four_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 0 ≤ N)
    (f : 𝓞 K → ℂ) (φ : 𝓞 K →+ ℝ) :
    ‖∑ x ∈ cubeA β N, f x * eC (φ x)‖ ^ 4 ≤
      (4 * N + 1) ^ Fintype.card ι * (2 * N + 1) ^ (3 * Fintype.card ι) *
        gowersU2 (cubeA β N) f ^ 4 := by
  refine (norm_sum_twist_pow_four_le _ f φ).trans ?_
  have hq : (quadCount (cubeA β N) : ℝ) ≤ (2 * N + 1) ^ (3 * Fintype.card ι) := by
    calc (quadCount (cubeA β N) : ℝ) ≤ ((cubeA β N).card : ℝ) ^ 3 := by
          exact_mod_cast quadCount_le _
      _ ≤ ((2 * N + 1) ^ Fintype.card ι) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (card_cubeA_le β N hN) 3
      _ = _ := by rw [← pow_mul, mul_comm (Fintype.card ι) 3]
  have hU : 0 ≤ gowersU2 (cubeA β N) f ^ 4 := by positivity
  rw [mul_assoc]
  exact mul_le_mul (card_sumset_cubeA_le β N hN) (mul_le_mul_of_nonneg_right hq hU)
    (by positivity) (by positivity)

end Cube

end ManinKP.PrimeAP3
end
end

-- === M72 4: Mathproof.Manin72Full.Kai.Interface ===
section
section




























namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def pt {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : 𝓞 K :=
  ((β.equivFun.symm v : a) : 𝓞 K)


noncomputable def lam {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ℝ :=
  vonMangoldtA a (pt β v)


noncomputable def cram (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ℝ :=
  cramerA Q a (pt β v)


noncomputable def dot (θ : ι → ℝ) (v : ι → ℤ) : ℝ := ∑ i, θ i * (v i : ℝ)

open Classical in

noncomputable def boxPts (N : ℝ) (S : Set (ι → ℝ)) (q : ℕ) (c : ι → ℤ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋).filter
    fun v => (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (q : ℤ) ∣ v i - c i

open Classical in



noncomputable def classDensity (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (c : ι → ℤ) : ℝ :=
  (((q * primorialLt Q : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
    ∑ u ∈ grid ι (q * primorialLt Q),
      if ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i then cram Q β (fun i => (u i : ℤ)) else 0


noncomputable def mainTerm (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ))
    (q : ℕ) (c : ι → ℤ) : ℝ :=
  (MeasureTheory.volume S).toReal * classDensity Q β q c


def MajorArc (L N : ℝ) (θ : ι → ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ L ∧ ∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / q| ≤ L / N




def BoxPNTError : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A B : ℝ, 1 < A → 0 < B → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → ∀ c : ι → ℤ,
        |∑ v ∈ boxPts N S q c, lam β v - mainTerm Q β S q c| ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)



def CramerBoxCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A B : ℝ, 1 < A → 0 < B → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → ∀ c : ι → ℤ,
        |∑ v ∈ boxPts N S q c, cram Q β v - mainTerm Q β S q c| ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)




def MinorArcPrimeBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 1 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
        ‖∑ v ∈ boxPts N S 1 0, (lam β v : ℂ) * eC (dot θ v)‖ ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)



def CramerMinorArc : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 1 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
        ‖∑ v ∈ boxPts N S 1 0, (cram Q β v : ℂ) * eC (dot θ v)‖ ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)

end ManinKP.Kai
end
end

-- === M72 5: Mathproof.Manin72Full.Kai.LatticeCount ===
section
section


















namespace ManinKP.Kai

open Finset
open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


def ip (ν y : ι → ℝ) : ℝ := ∑ i, ν i * y i

lemma linear_eq_ip (f : (ι → ℝ) →ₗ[ℝ] ℝ) (y : ι → ℝ) :
    f y = ip (fun i => f (fun j => if i = j then 1 else 0)) y := by
  conv_lhs => rw [pi_eq_sum_univ y]
  rw [map_sum]
  unfold ip
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]; exact mul_comm _ _


theorem exists_support {S : Set (ι → ℝ)} (hS : Convex ℝ S) {x : ι → ℝ} (hx : x ∈ frontier S) :
    ∃ ν : ι → ℝ, ν ≠ 0 ∧ ∀ y ∈ closure S, ip ν y ≤ ip ν x := by
  have hxc : x ∈ closure S := frontier_subset_closure hx
  by_cases hint : (interior S).Nonempty
  · have hxi : x ∉ interior S := hx.2
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS.interior isOpen_interior hxi
    have hfe : ∀ y, f y = ip (fun i => f (fun j => if i = j then 1 else 0)) y :=
      fun y => linear_eq_ip f.toLinearMap y
    refine ⟨fun i => f (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro h0
      obtain ⟨a, ha⟩ := hint
      have := hf a ha
      rw [hfe a, hfe x, h0] at this
      simp [ip] at this
    · intro y hy
      rw [← hS.closure_interior_eq_closure_of_nonempty_interior hint] at hy
      have hcl : IsClosed {z : ι → ℝ | f z ≤ f x} := isClosed_le f.continuous continuous_const
      have hsub : interior S ⊆ {z | f z ≤ f x} := fun a ha => (hf a ha).le
      have := hcl.closure_subset_iff.2 hsub hy
      rw [← hfe, ← hfe]
      exact this
  · have hne : affineSpan ℝ S ≠ ⊤ := fun h =>
      hint ((hS.interior_nonempty_iff_affineSpan_eq_top).2 h)
    obtain ⟨s0, hs0⟩ : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, closure_empty] at hxc
      exact hxc
    have hlt : (affineSpan ℝ S).direction < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => hne ?_
      exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨s0, mem_affineSpan ℝ hs0⟩).1 h
    obtain ⟨f, hf0, hW⟩ := (affineSpan ℝ S).direction.exists_le_ker_of_lt_top hlt
    have hfe : ∀ y, f y = ip (fun i => f (fun j => if i = j then 1 else 0)) y :=
      fun y => linear_eq_ip f y
    have hconst : ∀ y ∈ S, f y = f s0 := fun y hy => by
      have hm : y -ᵥ s0 ∈ (affineSpan ℝ S).direction :=
        AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) (mem_affineSpan ℝ hs0)
      have := hW hm
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
      exact this
    have hcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
    have hcl : IsClosed {z : ι → ℝ | f z = f s0} := isClosed_eq hcont continuous_const
    have hsub : closure S ⊆ {z | f z = f s0} := hcl.closure_subset_iff.2 hconst
    refine ⟨fun i => f (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro h0
      apply hf0
      refine LinearMap.ext fun y => ?_
      rw [hfe y, h0]
      simp [ip]
    · intro y hy
      rw [← hfe, ← hfe]
      have h1 : f y = f s0 := hsub hy
      have h2 : f x = f s0 := hsub hxc
      rw [h1, h2]


lemma half_close {S : Set (ι → ℝ)} {x x' ν : ι → ℝ} (h : ∀ y ∈ closure S, ip ν y ≤ ip ν x)
    (hx' : x' ∈ closure S) (i : ι) (s : ℝ) (hs : s = 1 ∨ s = -1) (ha : 0 < s * ν i)
    (hdom : ∀ j, |ν j| ≤ s * ν i) :
    s * (x' i - x i) ≤ ∑ j ∈ univ.erase i, |x' j - x j| := by
  have h1 := h x' hx'
  have hsplit : ip ν x' - ip ν x =
      ν i * (x' i - x i) + ∑ j ∈ univ.erase i, ν j * (x' j - x j) := by
    unfold ip
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hb : -(∑ j ∈ univ.erase i, ν j * (x' j - x j)) ≤
      (s * ν i) * ∑ j ∈ univ.erase i, |x' j - x j| := by
    rw [Finset.mul_sum]
    calc -(∑ j ∈ univ.erase i, ν j * (x' j - x j))
        ≤ |∑ j ∈ univ.erase i, ν j * (x' j - x j)| := neg_le_abs _
      _ ≤ ∑ j ∈ univ.erase i, |ν j * (x' j - x j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdom j) (abs_nonneg _)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have key : (s * ν i) * (s * (x' i - x i)) ≤
      (s * ν i) * ∑ j ∈ univ.erase i, |x' j - x j| := by
    have e : (s * ν i) * (s * (x' i - x i)) = ν i * (x' i - x i) := by
      linear_combination (ν i * (x' i - x i)) * hss
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key ha




theorem coord_close {S : Set (ι → ℝ)} {x x' ν ν' : ι → ℝ} (hx : x ∈ closure S)
    (hx' : x' ∈ closure S) (hν : ∀ y ∈ closure S, ip ν y ≤ ip ν x)
    (hν' : ∀ y ∈ closure S, ip ν' y ≤ ip ν' x') (i : ι) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (ha : 0 < s * ν i) (hdom : ∀ j, |ν j| ≤ s * ν i) (ha' : 0 < s * ν' i)
    (hdom' : ∀ j, |ν' j| ≤ s * ν' i) :
    |x i - x' i| ≤ ∑ j ∈ univ.erase i, |x j - x' j| := by
  have h1 := half_close hν hx' i s hs ha hdom
  have h2 := half_close hν' hx i s hs ha' hdom'
  have e : ∑ j ∈ univ.erase i, |x' j - x j| = ∑ j ∈ univ.erase i, |x j - x' j| :=
    Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  rw [e] at h1
  rw [abs_le]
  rcases hs with rfl | rfl
  · constructor <;> linarith
  · constructor <;> linarith


def CellMeets (S : Set (ι → ℝ)) (w : ι → ℤ) : Prop :=
  ∃ x ∈ frontier S, ∀ j, (w j : ℝ) ≤ x j ∧ x j < w j + 1


def CellClass (S : Set (ι → ℝ)) (i : ι) (s : ℝ) (w : ι → ℤ) : Prop :=
  ∃ x ∈ frontier S, (∀ j, (w j : ℝ) ≤ x j ∧ x j < w j + 1) ∧
    ∃ ν : ι → ℝ, (∀ y ∈ closure S, ip ν y ≤ ip ν x) ∧ 0 < s * ν i ∧ ∀ j, |ν j| ≤ s * ν i

lemma cellClass_close {S : Set (ι → ℝ)} {i : ι} {s : ℝ} (hs : s = 1 ∨ s = -1)
    {w w' : ι → ℤ} (hw : CellClass S i s w) (hw' : CellClass S i s w')
    (hb : ∀ j, j ≠ i → w j = w' j) :
    |w i - w' i| ≤ (Fintype.card ι : ℤ) + 1 := by
  obtain ⟨x, hx, hcx, ν, hν, ha, hd⟩ := hw
  obtain ⟨x', hx', hcx', ν', hν', ha', hd'⟩ := hw'
  have hc := coord_close (frontier_subset_closure hx) (frontier_subset_closure hx') hν hν' i s hs
    ha hd ha' hd'
  have hsum : ∑ j ∈ univ.erase i, |x j - x' j| ≤ (Fintype.card ι : ℝ) := by
    have h1 : ∑ j ∈ univ.erase i, |x j - x' j| ≤ (univ.erase i).card • (1 : ℝ) := by
      apply Finset.sum_le_card_nsmul
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have e : (w j : ℝ) = w' j := by rw [hb j hji]
      obtain ⟨a1, a2⟩ := hcx j
      obtain ⟨b1, b2⟩ := hcx' j
      rw [abs_le]; constructor <;> linarith
    rw [nsmul_eq_mul, mul_one] at h1
    have h2 : ((univ.erase i).card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Finset.card_erase_le).trans (le_of_eq Finset.card_univ)
    linarith
  have key : |((w i - w' i : ℤ) : ℝ)| ≤ (Fintype.card ι : ℝ) + 1 := by
    obtain ⟨a1, a2⟩ := hcx i
    obtain ⟨b1, b2⟩ := hcx' i
    rw [abs_le] at hc ⊢
    push_cast
    constructor <;> linarith [hc.1, hc.2]
  rw [← Int.cast_abs] at key
  exact_mod_cast key



theorem card_cellMeets_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) :
    {w : ι → ℤ | CellMeets S w}.Finite ∧
    {w : ι → ℤ | CellMeets S w}.ncard ≤
      2 * Fintype.card ι * (2 * Fintype.card ι + 3) * (2 * ⌈N⌉₊ + 2) ^ (Fintype.card ι - 1) := by
  classical
  set n := Fintype.card ι with hn
  set M : ℕ := ⌈N⌉₊ with hM
  have hcl : ∀ x ∈ closure S, ∀ i, |x i| ≤ N := by
    intro x hx i
    have hc : IsClosed {y : ι → ℝ | |y i| ≤ N} :=
      isClosed_le ((continuous_apply i).abs) continuous_const
    exact hc.closure_subset_iff.2 (fun y hy => hN y hy i) hx
  have hNM : N ≤ (M : ℝ) := Nat.le_ceil N
  let B : Finset (ι → ℤ) := Fintype.piFinset fun _ => Icc (-(M : ℤ) - 1) M
  have hsub : ∀ w, CellMeets S w → w ∈ B := by
    rintro w ⟨x, hx, hc⟩
    rw [Fintype.mem_piFinset]
    intro j
    have h1 := hcl x (frontier_subset_closure hx) j
    rw [abs_le] at h1
    obtain ⟨a1, a2⟩ := hc j
    rw [Finset.mem_Icc]
    constructor
    · have : ((-(M : ℤ) - 1 : ℤ) : ℝ) < (w j : ℝ) := by push_cast; linarith
      exact_mod_cast this.le
    · have : (w j : ℝ) ≤ ((M : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  let W := B.filter (CellMeets S)
  have hset : {w | CellMeets S w} = (W : Set (ι → ℤ)) :=
    Set.ext fun w => ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hsub w h, h⟩),
      fun h => (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩
  refine ⟨hset ▸ W.finite_toSet, ?_⟩
  rw [hset, Set.ncard_coe_finset]
  let P : Finset (ι × ℝ) := univ ×ˢ {1, -1}
  have hcover : W ⊆ P.biUnion fun p => W.filter (CellClass S p.1 p.2) := by
    intro w hw
    obtain ⟨x, hx, hc⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨ν, hν0, hν⟩ := exists_support hS hx
    obtain ⟨j0, hj0⟩ : ∃ j, ν j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hν0 (funext h)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun j => |ν j|) ⟨j0, mem_univ _⟩
    have hpos : 0 < |ν i| := lt_of_lt_of_le (abs_pos.2 hj0) (hi j0 (mem_univ _))
    obtain ⟨s, hs, hsabs⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * ν i = |ν i| := by
      rcases le_or_gt 0 (ν i) with h | h
      · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    rw [Finset.mem_biUnion]
    refine ⟨(i, s), ?_, ?_⟩
    · rw [Finset.mem_product]
      refine ⟨mem_univ _, ?_⟩
      rcases hs with rfl | rfl <;> simp
    · rw [Finset.mem_filter]
      refine ⟨hw, x, hx, hc, ν, hν, ?_, ?_⟩
      · rw [hsabs]; exact hpos
      · intro j; rw [hsabs]; exact hi j (mem_univ _)
  have hclass : ∀ p ∈ P,
      (W.filter (CellClass S p.1 p.2)).card ≤ (2 * n + 3) * (2 * M + 2) ^ (n - 1) := by
    rintro ⟨i, s⟩ hp
    have hs : s = 1 ∨ s = -1 := by
      have := (Finset.mem_product.1 hp).2
      simpa using this
    let C := W.filter (CellClass S i s)
    let f : (ι → ℤ) → (ι → ℤ) := fun w => Function.update w i 0
    let T : Finset (ι → ℤ) :=
      Fintype.piFinset fun j => if j = i then ({0} : Finset ℤ) else Icc (-(M : ℤ) - 1) M
    have hf : ∀ w ∈ C, f w ∈ T := by
      intro w hw
      have hwB : w ∈ B := (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1
      rw [Fintype.mem_piFinset] at hwB ⊢
      intro j
      by_cases hj : j = i
      · subst hj; simp [f]
      · simp only [f, Function.update_of_ne hj, if_neg hj]; exact hwB j
    have hbase : ∀ w w', f w = f w' → ∀ j, j ≠ i → w j = w' j := by
      intro w w' h j hj
      have := congrFun h j
      simpa [f, Function.update_of_ne hj] using this
    have hfib : ∀ b ∈ T, (C.filter fun w => f w = b).card ≤ 2 * n + 3 := by
      intro b _
      rcases (C.filter fun w => f w = b).eq_empty_or_nonempty with h | ⟨w0, hw0⟩
      · rw [h]; simp
      · have hw0' := Finset.mem_filter.1 hw0
        have hcl0 : CellClass S i s w0 := (Finset.mem_filter.1 hw0'.1).2
        calc (C.filter fun w => f w = b).card
            ≤ (Icc (w0 i - ((n : ℤ) + 1)) (w0 i + ((n : ℤ) + 1))).card := by
              refine Finset.card_le_card_of_injOn (fun w => w i) ?_ ?_
              · intro w hw
                have hw' := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
                have hclw : CellClass S i s w := (Finset.mem_filter.1 hw'.1).2
                have hcl := cellClass_close hs hclw hcl0
                  (hbase w w0 (hw'.2.trans hw0'.2.symm))
                rw [abs_le] at hcl
                rw [Finset.mem_coe, Finset.mem_Icc]
                constructor <;> linarith [hcl.1, hcl.2]
              · intro w hw w' hw' he
                have h1 := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
                have h2 := Finset.mem_filter.1 (Finset.mem_coe.1 hw')
                funext j
                by_cases hj : j = i
                · subst hj; exact he
                · exact hbase w w' (h1.2.trans h2.2.symm) j hj
          _ = 2 * n + 3 := by rw [Int.card_Icc]; omega
    have hT : T.card = (2 * M + 2) ^ (n - 1) := by
      rw [Fintype.card_piFinset]
      have hc : ∀ j, (if j = i then ({0} : Finset ℤ) else Icc (-(M : ℤ) - 1) M).card =
          if j = i then 1 else 2 * M + 2 := by
        intro j
        split_ifs
        · simp
        · rw [Int.card_Icc]; omega
      simp_rw [hc]
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), if_pos rfl, one_mul,
        Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj)),
        Finset.prod_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    have := Finset.card_le_mul_card_image_of_maps_to hf (2 * n + 3) hfib
    rw [hT] at this
    exact this
  have hP : P.card = n * 2 := by
    rw [Finset.card_product, Finset.card_univ, Finset.card_pair (by norm_num : (1 : ℝ) ≠ -1)]
  calc W.card ≤ (P.biUnion fun p => W.filter (CellClass S p.1 p.2)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ p ∈ P, (W.filter (CellClass S p.1 p.2)).card := Finset.card_biUnion_le
    _ ≤ P.card • ((2 * n + 3) * (2 * M + 2) ^ (n - 1)) := Finset.sum_le_card_nsmul _ _ _ hclass
    _ = 2 * n * (2 * n + 3) * (2 * M + 2) ^ (n - 1) := by rw [smul_eq_mul, hP]; ring



theorem abs_ncard_int_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) :
    |(({v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S}.ncard : ℕ) : ℝ) - MeasureTheory.volume.real S| ≤
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) * (2 * ⌈N⌉₊ + 2) ^ (Fintype.card ι - 1) :
        ℕ) : ℝ) := by
  classical
  let L : Submodule ℤ (ι → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  have memL : ∀ y : ι → ℝ, y ∈ (L : Set (ι → ℝ)) ↔ ∀ i, ∃ m : ℤ, (m : ℝ) = y i := by
    intro y
    rw [SetLike.mem_coe, (Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ y]
    simp
  let F : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1
  have hF₀ : (0 : ι → ℝ) ∈ F := by simp [F]
  have hFpc : IsPreconnected F := (convex_pi fun _ _ => convex_Ico (0 : ℝ) 1).isPreconnected
  have hFb : Bornology.IsBounded F :=
    (Metric.isBounded_Icc (0 : ι → ℝ) 1).subset fun y hy =>
      ⟨fun j => (hy j (Set.mem_univ j)).1, fun j => (hy j (Set.mem_univ j)).2.le⟩
  have hFm : MeasurableSet F := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have floor_eq : ∀ (r : ℝ) (m : ℤ), 0 ≤ r - m → r - m < 1 → m = ⌊r⌋ := by
    intro r m h1 h2
    rw [eq_comm, Int.floor_eq_iff]
    constructor <;> linarith
  have hFu : ∀ x : ι → ℝ, ∀ w₁ ∈ (L : Set (ι → ℝ)), ∀ w₂ ∈ (L : Set (ι → ℝ)),
      x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂ := by
    intro x w₁ h₁ w₂ h₂ hx₁ hx₂
    funext j
    obtain ⟨m1, hm1⟩ := (memL w₁).1 h₁ j
    obtain ⟨m2, hm2⟩ := (memL w₂).1 h₂ j
    have a := hx₁ j (Set.mem_univ j)
    have b := hx₂ j (Set.mem_univ j)
    simp only [Pi.sub_apply, Set.mem_Ico] at a b
    rw [← hm1] at a
    rw [← hm2] at b
    rw [← hm1, ← hm2, floor_eq (x j) m1 a.1 a.2, floor_eq (x j) m2 b.1 b.2]
  have hFe : ∀ x : ι → ℝ, ∃ w ∈ (L : Set (ι → ℝ)), x - w ∈ F := by
    intro x
    refine ⟨fun j => (⌊x j⌋ : ℝ), (memL _).2 fun j => ⟨⌊x j⌋, rfl⟩, fun j _ => ?_⟩
    simp only [Pi.sub_apply, Set.mem_Ico]
    constructor
    · linarith [Int.floor_le (x j)]
    · linarith [Int.lt_floor_add_one (x j)]
  have hXb : Bornology.IsBounded S :=
    (Metric.isBounded_Icc (fun _ : ι => -N) (fun _ => N)).subset fun y hy =>
      ⟨fun j => (abs_le.1 (hN y hy j)).1, fun j => (abs_le.1 (hN y hy j)).2⟩
  have hkey := TauCeti.abs_ncard_inter_mul_sub_measureReal_le (L := L)
    (μ := MeasureTheory.volume) hF₀ hFpc hFb hFm hFu hFe hXb
  have hvolF : MeasureTheory.volume.real F = 1 := by
    simp [F, MeasureTheory.measureReal_def, Real.volume_pi_Ico]
  rw [hvolF, mul_one, mul_one] at hkey
  let cst : (ι → ℤ) → (ι → ℝ) := fun v i => (v i : ℝ)
  have hinj : Function.Injective cst := fun v v' h => by
    funext i
    have e := congrFun h i
    simp only [cst] at e
    exact_mod_cast e
  have hcnt : S ∩ (L : Set (ι → ℝ)) = cst '' {v | cst v ∈ S} := by
    ext y
    constructor
    · rintro ⟨hy, hyL⟩
      refine ⟨fun i => ((memL y).1 hyL i).choose, ?_, ?_⟩
      · have : cst (fun i => ((memL y).1 hyL i).choose) = y :=
          funext fun i => ((memL y).1 hyL i).choose_spec
        show cst _ ∈ S
        rw [this]; exact hy
      · exact funext fun i => ((memL y).1 hyL i).choose_spec
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, (memL _).2 fun i => ⟨v i, rfl⟩⟩
  have hbd : (frontier S + -F) ∩ (L : Set (ι → ℝ)) ⊆ cst '' {w | CellMeets S w} := by
    rintro y ⟨⟨x, hx, z, hz, rfl⟩, hyL⟩
    have hz' : -z ∈ F := by simpa using hz
    refine ⟨fun i => ((memL _).1 hyL i).choose, ⟨x, hx, fun j => ?_⟩, ?_⟩
    · have e := ((memL _).1 hyL j).choose_spec
      have a := hz' j (Set.mem_univ j)
      simp only [Pi.neg_apply, Set.mem_Ico] at a
      simp only [Pi.add_apply] at e
      constructor <;> linarith [a.1, a.2]
    · exact funext fun i => ((memL _).1 hyL i).choose_spec
  obtain ⟨hfin, hcard⟩ := card_cellMeets_le hS hN
  have h1 : ((frontier S + -F) ∩ (L : Set (ι → ℝ))).ncard ≤ {w | CellMeets S w}.ncard := by
    refine (Set.ncard_le_ncard hbd (hfin.image cst)).trans ?_
    rw [Set.ncard_image_of_injective _ hinj]
  rw [hcnt, Set.ncard_image_of_injective _ hinj] at hkey
  refine hkey.trans ?_
  exact_mod_cast h1.trans hcard




theorem abs_ncard_coset_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (m : ℕ) (hm : 0 < m) (r : ι → ℤ) {R : ℝ}
    (hR : ∀ i, |(r i : ℝ)| ≤ R) :
    |(({v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i}.ncard : ℕ) : ℝ) -
        MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι| ≤
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
        (2 * ⌈(N + R) / m⌉₊ + 2) ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let g : (ι → ℝ) → (ι → ℝ) := fun y i => (r i : ℝ) + m * y i
  let S' : Set (ι → ℝ) := g ⁻¹' S
  have hS' : Convex ℝ S' := by
    intro x hx y hy a b ha hb hab
    show g (a • x + b • y) ∈ S
    have e : g (a • x + b • y) = a • g x + b • g y := by
      funext i
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(r i : ℝ)) * hab
    rw [e]
    exact hS hx hy ha hb hab
  have hN' : ∀ y ∈ S', ∀ i, |y i| ≤ (N + R) / m := by
    intro y hy i
    have h1 : |(r i : ℝ) + m * y i| ≤ N := hN _ hy i
    have h2 := hR i
    rw [le_div_iff₀ hm']
    have e1 : |y i| * m = |(m : ℝ) * y i| := by rw [abs_mul, abs_of_pos hm', mul_comm]
    have e2 : (m : ℝ) * y i = ((r i : ℝ) + m * y i) - r i := by ring
    rw [e1, e2]
    calc |((r i : ℝ) + m * y i) - r i| ≤ |(r i : ℝ) + m * y i| + |(r i : ℝ)| := abs_sub _ _
      _ ≤ N + R := add_le_add h1 h2
  have hkey := abs_ncard_int_sub_volume_le hS' hN'
  have hpre : S' = (fun y : ι → ℝ => (m : ℝ) • y) ⁻¹'
      ((fun z => (fun i => (r i : ℝ)) + z) ⁻¹' S) := rfl
  have hvol : MeasureTheory.volume.real S' =
      MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hpre,
      MeasureTheory.Measure.addHaar_preimage_smul MeasureTheory.volume hm'.ne',
      MeasureTheory.measure_preimage_add, Module.finrank_fintype_fun_eq_card,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity),
      div_eq_inv_mul]
  let h : (ι → ℤ) → (ι → ℤ) := fun u i => r i + m * u i
  have hinj : Function.Injective h := by
    intro u u' e
    funext i
    have := congrFun e i
    simp only [h] at this
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mul_left_cancel₀ hmz (by linarith)
  have hset : {v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i} =
      h '' {u : ι → ℤ | (fun i => (u i : ℝ)) ∈ S'} := by
    ext v
    constructor
    · rintro ⟨hv, hd⟩
      choose u hu using hd
      have hvu : ∀ i, v i = r i + m * u i := fun i => by linarith [hu i]
      refine ⟨u, ?_, funext fun i => (hvu i).symm⟩
      show g (fun i => (u i : ℝ)) ∈ S
      have e : g (fun i => (u i : ℝ)) = fun i => (v i : ℝ) := by
        funext i
        simp only [g]
        rw [hvu i]
        push_cast
        ring
      rw [e]
      exact hv
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, fun i => ⟨u i, by simp only [h]; ring⟩⟩
      have e : (fun i => ((h u i : ℤ) : ℝ)) = g (fun i => (u i : ℝ)) := by
        funext i
        simp only [h, g]
        push_cast
        ring
      rw [e]
      exact hu
  rw [hset, Set.ncard_image_of_injective _ hinj, ← hvol]
  exact hkey

open Classical in



theorem abs_card_periodic_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (m : ℕ) (hm : 0 < m) (A : (ι → ℤ) → Prop)
    (hA : ∀ x y : ι → ℤ, (∀ i, x i ≡ y i [ZMOD m]) → (A x ↔ A y)) :
    |((((Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
          fun v => (fun i => (v i : ℝ)) ∈ S ∧ A v).card : ℕ) : ℝ) -
        (((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m).filter A).card : ℝ) *
          (MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι)| ≤
      (((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m).filter A).card : ℝ) *
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
        (2 * ⌈(N + m) / m⌉₊ + 2) ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  set B : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋ with hB
  set Rs : Finset (ι → ℤ) := (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m).filter A with hRs
  set E : ℕ := 2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
    (2 * ⌈(N + m) / m⌉₊ + 2) ^ (Fintype.card ι - 1)
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  -- integer points of `S` lie in the box
  have hinB : ∀ v : ι → ℤ, (fun i => (v i : ℝ)) ∈ S → v ∈ B := by
    intro v hv
    rw [hB, Fintype.mem_piFinset]
    intro i
    have h := hN _ hv i
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have : (-(N : ℝ)) ≤ (v i : ℝ) := h.1
      have h2 : -⌊N⌋ ≤ v i := by
        rw [neg_le]
        apply Int.le_floor.2
        push_cast
        linarith
      exact h2
    · exact Int.le_floor.2 h.2
  -- the coset of `r`, as a finset of the box
  let cos : (ι → ℤ) → Finset (ι → ℤ) := fun r =>
    B.filter fun v => (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i
  have hcos : ∀ r, ((cos r).card : ℝ) =
      (({v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i}.ncard : ℕ) : ℝ) := by
    intro r
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [cos, Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨hinB v h.1, h⟩⟩
  have hres : ∀ v : ι → ℤ, ∃ r ∈ (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m),
      ∀ i, (m : ℤ) ∣ v i - r i := by
    intro v
    refine ⟨fun i => v i % m, ?_, fun i => ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hmz.ne', Int.emod_lt_of_pos _ hmz⟩
    · exact ⟨v i / m, by show v i - v i % (m : ℤ) = (m : ℤ) * (v i / m); rw [Int.emod_def]; ring⟩
  have hunion : B.filter (fun v => (fun i => (v i : ℝ)) ∈ S ∧ A v) = Rs.biUnion cos := by
    ext v
    simp only [hRs, Finset.mem_filter, Finset.mem_biUnion, cos]
    constructor
    · rintro ⟨hvB, hvS, hvA⟩
      obtain ⟨r, hr, hd⟩ := hres v
      exact ⟨r, ⟨hr, (hA v r fun i => (Int.modEq_iff_dvd.2 (hd i)).symm).1 hvA⟩, hvB, hvS, hd⟩
    · rintro ⟨r, ⟨hr, hrA⟩, hvB, hvS, hd⟩
      exact ⟨hvB, hvS, (hA v r fun i => (Int.modEq_iff_dvd.2 (hd i)).symm).2 hrA⟩
  have hdisj : (Rs : Set (ι → ℤ)).PairwiseDisjoint cos := by
    intro r hr r' hr' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    apply hne
    have hr1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).1
    have hr2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hr')).1
    rw [Fintype.mem_piFinset] at hr1 hr2
    funext i
    have d1 := (Finset.mem_filter.1 hv).2.2 i
    have d2 := (Finset.mem_filter.1 hv').2.2 i
    have hc : r i ≡ r' i [ZMOD m] :=
      (Int.modEq_iff_dvd.2 d1).trans (Int.modEq_iff_dvd.2 d2).symm
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 (hr1 i)
    obtain ⟨b1, b2⟩ := Finset.mem_Ico.1 (hr2 i)
    unfold Int.ModEq at hc
    rwa [Int.emod_eq_of_lt a1 a2, Int.emod_eq_of_lt b1 b2] at hc
  rw [hunion, Finset.card_biUnion hdisj]
  push_cast
  set V : ℝ := MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι
  calc |∑ r ∈ Rs, ((cos r).card : ℝ) - (Rs.card : ℝ) * V|
      = |∑ r ∈ Rs, (((cos r).card : ℝ) - V)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ Rs, |((cos r).card : ℝ) - V| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Rs, (E : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 := (Finset.mem_filter.1 hr).1
        rw [Fintype.mem_piFinset] at hr1
        rw [hcos r]
        have hb : ∀ i, |(r i : ℝ)| ≤ (m : ℝ) := by
          intro i
          obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 (hr1 i)
          have a1' : (0 : ℝ) ≤ r i := by exact_mod_cast a1
          have a2' : (r i : ℝ) ≤ m := by exact_mod_cast a2.le
          rw [abs_of_nonneg a1']
          exact a2'
        exact abs_ncard_coset_sub_volume_le hS hN m hm r hb
    _ = (Rs.card : ℝ) * (E : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]

end ManinKP.Kai
end
end

-- === M72 6: Mathproof.Manin72Full.Kai.BoxGlueSmooth ===
section
section

















namespace ManinKP.Kai

open ManinKP.PrimeAP3 Finset MeasureTheory
open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def latErr (ι : Type*) [Fintype ι] (N' : ℝ) : ℝ :=
  ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
    (2 * ⌈N'⌉₊ + 2) ^ (Fintype.card ι - 1) : ℕ) : ℝ)

lemma latErr_nonneg (N' : ℝ) : 0 ≤ latErr ι N' := Nat.cast_nonneg _


lemma card_filter_class_eq_one (q : ℕ) (hq : 0 < q) (c : ι → ℤ) :
    ((Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) q).filter
      fun v => ∀ i, (q : ℤ) ∣ v i - c i).card = 1 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [Finset.card_eq_one]
  refine ⟨fun i => c i % q, ?_⟩
  ext v
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_singleton]
  constructor
  · rintro ⟨hb, hd⟩
    funext i
    have h1 : v i % q = c i % q :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (hd i))
    rw [← h1, Int.emod_eq_of_lt (hb i).1 (hb i).2]
  · rintro rfl
    refine ⟨fun i => ⟨Int.emod_nonneg _ hq'.ne', Int.emod_lt_of_pos _ hq'⟩, fun i => ?_⟩
    exact (Int.mod_modEq (c i) q).symm.dvd

open Classical in


theorem abs_card_boxPts_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (q : ℕ) (hq : 0 < q) (c : ι → ℤ) :
    |((boxPts N S q c).card : ℝ) - volume.real S / (q : ℝ) ^ Fintype.card ι| ≤
      latErr ι ((N + q) / q) := by
  have hA : ∀ x y : ι → ℤ, (∀ i, x i ≡ y i [ZMOD q]) →
      ((∀ i, (q : ℤ) ∣ x i - c i) ↔ (∀ i, (q : ℤ) ∣ y i - c i)) := by
    intro x y hxy
    constructor
    · intro h i
      have h1 : (q : ℤ) ∣ y i - x i := (hxy i).dvd
      have h2 := dvd_add h1 (h i)
      rwa [sub_add_sub_cancel] at h2
    · intro h i
      have h1 : (q : ℤ) ∣ x i - y i := (hxy i).symm.dvd
      have h2 := dvd_add h1 (h i)
      rwa [sub_add_sub_cancel] at h2
  have key := abs_card_periodic_sub_volume_le hS hN q hq (fun v => ∀ i, (q : ℤ) ∣ v i - c i) hA
  have hρ : (@Finset.filter _ (fun v : ι → ℤ => ∀ i, (q : ℤ) ∣ v i - c i)
      (fun _ => Classical.propDecidable _)
      (Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) q)).card = 1 := by
    convert card_filter_class_eq_one q hq c
  rw [hρ] at key
  simp only [Nat.cast_one, one_mul] at key
  unfold boxPts latErr
  convert key

open Classical in
lemma boxPts_subset {S S' : Set (ι → ℝ)} (hSS : S' ⊆ S) (N : ℝ) (q : ℕ) (c : ι → ℤ) :
    boxPts N S' q c ⊆ boxPts N S q c := by
  intro v hv
  unfold boxPts at hv ⊢
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hSS hv.2.1, hv.2.2⟩



theorem card_boxPts_sub_le {S S' : Set (ι → ℝ)} (hS : Convex ℝ S) (hS' : Convex ℝ S')
    (hSS : S' ⊆ S) {N : ℝ} (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (q : ℕ) (hq : 0 < q) (c : ι → ℤ) :
    ((boxPts N S q c).card : ℝ) - ((boxPts N S' q c).card : ℝ) ≤
      (volume.real S - volume.real S') / (q : ℝ) ^ Fintype.card ι +
        2 * latErr ι ((N + q) / q) := by
  have h1 := abs_card_boxPts_sub_volume_le hS hN q hq c
  have h2 := abs_card_boxPts_sub_volume_le hS' (fun x hx => hN x (hSS hx)) q hq c
  rw [abs_le] at h1 h2
  rw [sub_div]
  linarith [h1.2, h2.1]




theorem abs_sum_sub_weighted_le {S S' : Set (ι → ℝ)} (hS : Convex ℝ S) (hS' : Convex ℝ S')
    (hSS : S' ⊆ S) {N : ℝ} (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (q : ℕ) (hq : 0 < q) (c : ι → ℤ)
    (w f : (ι → ℤ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw0 : ∀ v ∈ boxPts N S q c, 0 ≤ w v) (hw1 : ∀ v ∈ boxPts N S q c, w v ≤ 1)
    (hw : ∀ v ∈ boxPts N S' q c, w v = 1) (hf : ∀ v ∈ boxPts N S q c, |f v| ≤ M) :
    |∑ v ∈ boxPts N S q c, f v - ∑ v ∈ boxPts N S q c, w v * f v| ≤
      M * ((volume.real S - volume.real S') / (q : ℝ) ^ Fintype.card ι +
        2 * latErr ι ((N + q) / q)) := by
  classical
  have hsub := boxPts_subset hSS N q c
  have hcard := card_boxPts_sub_le hS hS' hSS hN q hq c
  by_cases hne : (boxPts N S q c).Nonempty
  · rw [← Finset.sum_sub_distrib]
    calc |∑ v ∈ boxPts N S q c, (f v - w v * f v)|
        ≤ ∑ v ∈ boxPts N S q c, |f v - w v * f v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ boxPts N S q c, (if v ∈ boxPts N S' q c then 0 else M) := by
          refine Finset.sum_le_sum fun v hv => ?_
          split_ifs with h
          · rw [hw v h, one_mul, sub_self, abs_zero]
          · have e : f v - w v * f v = (1 - w v) * f v := by ring
            rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 (hw1 v hv))]
            calc (1 - w v) * |f v| ≤ 1 * M :=
                  mul_le_mul (by linarith [hw0 v hv]) (hf v hv) (abs_nonneg _) zero_le_one
              _ = M := one_mul M
      _ = ((boxPts N S q c).card - (boxPts N S' q c).card : ℝ) * M := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hsub,
            Nat.cast_sub (Finset.card_le_card hsub)]
      _ ≤ M * ((volume.real S - volume.real S') / (q : ℝ) ^ Fintype.card ι +
            2 * latErr ι ((N + q) / q)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hcard hM
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hS'e : boxPts N S' q c = ∅ := Finset.subset_empty.1 (hne ▸ hsub)
    rw [hne, hS'e] at hcard
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hcard
    rw [hne]
    simp only [Finset.sum_empty, sub_zero, abs_zero]
    exact mul_nonneg hM hcard


def shrink (S : Set (ι → ℝ)) (x₀ : ι → ℝ) (η : ℝ) : Set (ι → ℝ) :=
  (fun x => η • x₀ + (1 - η) • x) '' S

lemma shrink_subset {S : Set (ι → ℝ)} (hS : Convex ℝ S) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ S) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) : shrink S x₀ η ⊆ S := by
  rintro _ ⟨x, hx, rfl⟩
  exact hS hx₀ hx h0 (sub_nonneg.2 h1) (by ring)

lemma shrink_eq (S : Set (ι → ℝ)) (x₀ : ι → ℝ) (η : ℝ) :
    shrink S x₀ η = (η • x₀) +ᵥ ((1 - η) • S) := by
  ext y
  simp only [shrink, Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(1 - η) • x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

lemma convex_shrink {S : Set (ι → ℝ)} (hS : Convex ℝ S) (x₀ : ι → ℝ) (η : ℝ) :
    Convex ℝ (shrink S x₀ η) := by
  rw [shrink_eq]
  exact (hS.smul (1 - η)).vadd (η • x₀)


lemma volume_real_shrink (S : Set (ι → ℝ)) (x₀ : ι → ℝ) {η : ℝ} (h1 : η ≤ 1) :
    volume.real (shrink S x₀ η) = (1 - η) ^ Fintype.card ι * volume.real S := by
  rw [shrink_eq, measureReal_def, measureReal_def, measure_vadd, Measure.addHaar_smul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), Module.finrank_fintype_fun_eq_card,
    abs_of_nonneg (pow_nonneg (sub_nonneg.2 h1) _)]


lemma volume_sub_shrink_le (S : Set (ι → ℝ)) (x₀ : ι → ℝ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    volume.real S - volume.real (shrink S x₀ η) ≤ Fintype.card ι * η * volume.real S := by
  rw [volume_real_shrink S x₀ h1]
  have hb : 1 + (Fintype.card ι : ℝ) * (-η) ≤ (1 + (-η)) ^ Fintype.card ι :=
    one_add_mul_le_pow (by linarith) _
  have hv : 0 ≤ volume.real S := measureReal_nonneg
  have e : (1 : ℝ) + -η = 1 - η := by ring
  rw [e] at hb
  nlinarith [mul_le_mul_of_nonneg_right hb hv]




theorem abs_sum_sub_weighted_shrink_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ S) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {N : ℝ} (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N)
    (q : ℕ) (hq : 0 < q) (c : ι → ℤ) (w f : (ι → ℤ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw0 : ∀ v ∈ boxPts N S q c, 0 ≤ w v) (hw1 : ∀ v ∈ boxPts N S q c, w v ≤ 1)
    (hw : ∀ v ∈ boxPts N (shrink S x₀ η) q c, w v = 1)
    (hf : ∀ v ∈ boxPts N S q c, |f v| ≤ M) :
    |∑ v ∈ boxPts N S q c, f v - ∑ v ∈ boxPts N S q c, w v * f v| ≤
      M * (Fintype.card ι * η * volume.real S / (q : ℝ) ^ Fintype.card ι +
        2 * latErr ι ((N + q) / q)) := by
  have key := abs_sum_sub_weighted_le hS (convex_shrink hS x₀ η) (shrink_subset hS hx₀ h0 h1) hN
    q hq c w f hM hw0 hw1 hw hf
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hM)
  have hq' : (0 : ℝ) < (q : ℝ) ^ Fintype.card ι := by positivity
  have := volume_sub_shrink_le S x₀ h0 h1
  gcongr

end ManinKP.Kai
end
end

-- === M72 7: Mathproof.Manin72Full.Kai.BoxGlueFrontier ===
section
section










namespace ManinKP.Kai

open MeasureTheory Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


lemma exists_frontier_between {S : Set (ι → ℝ)} {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ z ∈ frontier S, z ∈ segment ℝ x y := by
  by_contra hcon
  have hsub : segment ℝ x y ⊆ interior S ∪ (closure S)ᶜ := by
    intro z hz
    by_cases h1 : z ∈ interior S
    · exact Or.inl h1
    · by_cases h2 : z ∈ closure S
      · exact absurd ⟨z, ⟨h2, h1⟩, hz⟩ hcon
      · exact Or.inr h2
  have hdisj : Disjoint (interior S) (closure S)ᶜ :=
    Set.disjoint_left.2 fun z h1 h2 => h2 (subset_closure (interior_subset h1))
  rcases (convex_segment x y).isPreconnected.subset_or_subset isOpen_interior
    isClosed_closure.isOpen_compl hdisj hsub with h | h
  · exact hy (interior_subset (h (right_mem_segment ℝ x y)))
  · exact h (left_mem_segment ℝ x y) (subset_closure hx)

lemma abs_sub_le_of_mem_segment {x y z : ι → ℝ} (hz : z ∈ segment ℝ x y) (i : ι) :
    |x i - z i| ≤ |x i - y i| := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have h : x i - (a • x + b • y) i = b * (x i - y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha' : a = 1 - b := by linarith
    rw [ha']; ring
  rw [h, abs_mul, abs_of_nonneg hb]
  have hb1 : b ≤ 1 := by linarith
  exact mul_le_of_le_one_left (abs_nonneg _) hb1


def NearFrontier (S : Set (ι → ℝ)) (w' : ι → ℤ) : Prop :=
  ∃ w : ι → ℤ, CellMeets S w ∧ ∀ i, |w' i - w i| ≤ 1

theorem nearFrontier_of_close {S : Set (ι → ℝ)} {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∉ S)
    (hxy : ∀ i, |x i - y i| ≤ 1) : NearFrontier S (fun i => ⌊x i⌋) := by
  obtain ⟨z, hzf, hzs⟩ := exists_frontier_between hx hy
  refine ⟨fun i => ⌊z i⌋, ⟨z, hzf, fun j => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩, fun i => ?_⟩
  have h := abs_le.1 ((abs_sub_le_of_mem_segment hzs i).trans (hxy i))
  have h1 : ⌊x i⌋ ≤ ⌊z i⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith [h.2])
  have h2 : ⌊z i⌋ ≤ ⌊x i⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith [h.1])
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem nearFrontier_finite_card {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) :
    {w' : ι → ℤ | NearFrontier S w'}.Finite ∧
    (({w' : ι → ℤ | NearFrontier S w'}.ncard : ℕ) : ℝ) ≤ 3 ^ Fintype.card ι * latErr ι N := by
  classical
  obtain ⟨hfin, hcard⟩ := card_cellMeets_le hS hN
  have hEf : (Fintype.piFinset fun _ : ι => Finset.Icc (-1 : ℤ) 1).card = 3 ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    simp
  have hsub : {w' : ι → ℤ | NearFrontier S w'} ⊆
      ↑((hfin.toFinset ×ˢ (Fintype.piFinset fun _ : ι => Finset.Icc (-1 : ℤ) 1)).image
        fun p : (ι → ℤ) × (ι → ℤ) => p.1 + p.2) := by
    rintro w' ⟨w, hw, hd⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(w, w' - w), Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hw,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_⟩, by simp⟩
    exact abs_le.1 (hd i)
  have hfin' : {w' : ι → ℤ | NearFrontier S w'}.Finite := (Finset.finite_toSet _).subset hsub
  refine ⟨hfin', ?_⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := h1.trans (Finset.card_image_le.trans (le_of_eq (Finset.card_product _ _)))
  rw [hEf, ← Set.ncard_eq_toFinset_card _ hfin] at h2
  have h5 : (({w : ι → ℤ | CellMeets S w}.ncard : ℕ) : ℝ) ≤ latErr ι N := by
    unfold latErr
    exact_mod_cast hcard
  have h4 : (({w' : ι → ℤ | NearFrontier S w'}.ncard : ℕ) : ℝ) ≤
      (({w : ι → ℤ | CellMeets S w}.ncard * 3 ^ Fintype.card ι : ℕ) : ℝ) := by
    exact_mod_cast h2
  calc (({w' : ι → ℤ | NearFrontier S w'}.ncard : ℕ) : ℝ)
      ≤ (({w : ι → ℤ | CellMeets S w}.ncard * 3 ^ Fintype.card ι : ℕ) : ℝ) := h4
    _ = 3 ^ Fintype.card ι * (({w : ι → ℤ | CellMeets S w}.ncard : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ 3 ^ Fintype.card ι * latErr ι N := mul_le_mul_of_nonneg_left h5 (by positivity)

open Classical in

theorem card_boxPts_fiber_le (N : ℝ) (S : Set (ι → ℝ)) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) (hq : 0 < q)
    (c w' : ι → ℤ) :
    ((((boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i).card : ℕ) : ℝ) ≤
      (ρ / q + 1) ^ Fintype.card ι := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hL : 0 ≤ ρ / q := by positivity
  have hdiv : ∀ v ∈ (boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i,
      ∀ i, (q : ℤ) ∣ v i - c i := by
    intro v hv
    have hvb := (Finset.mem_filter.1 hv).1
    unfold boxPts at hvb
    exact (Finset.mem_filter.1 hvb).2.2
  have hmaps : ∀ v ∈ (boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i,
      (fun i => (v i - c i) / (q : ℤ) - ⌈(ρ * w' i - c i) / q⌉) ∈
        Fintype.piFinset fun _ : ι => Finset.Icc (0 : ℤ) ⌊ρ / q⌋ := by
    intro v hv
    have hfl := (Finset.mem_filter.1 hv).2
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    obtain ⟨k, hk⟩ := hdiv v hv i
    have hkk : (v i - c i) / (q : ℤ) = k := by rw [hk, Int.mul_ediv_cancel_left _ hqz]
    rw [hkk]
    have hvk : (v i : ℝ) = c i + q * k := by
      have h := congrArg (Int.cast : ℤ → ℝ) hk
      push_cast at h
      linarith
    have h1 : (w' i : ℝ) ≤ (v i : ℝ) / ρ := by rw [← hfl i]; exact Int.floor_le _
    have h2 : (v i : ℝ) / ρ < w' i + 1 := by rw [← hfl i]; exact Int.lt_floor_add_one _
    have h1' : ρ * w' i ≤ v i := by rw [le_div_iff₀ hρ] at h1; linarith
    have h2' : (v i : ℝ) < ρ * w' i + ρ := by rw [div_lt_iff₀ hρ] at h2; linarith
    have ha : (ρ * w' i - c i) / q ≤ k := by rw [div_le_iff₀ hqr]; linarith
    have hb : (k : ℝ) < (ρ * w' i - c i) / q + ρ / q := by
      rw [← add_div, lt_div_iff₀ hqr]; linarith
    have hc1 : ⌈(ρ * w' i - c i) / q⌉ ≤ k := Int.ceil_le.2 ha
    have hle := Int.le_ceil ((ρ * w' i - c i) / q)
    have hc2 : ((k - ⌈(ρ * w' i - c i) / q⌉ : ℤ) : ℝ) ≤ ρ / q := by push_cast; linarith
    exact ⟨by linarith, Int.le_floor.2 hc2⟩
  have hinj : Set.InjOn (fun (v : ι → ℤ) (i : ι) =>
      (v i - c i) / (q : ℤ) - ⌈(ρ * w' i - c i) / q⌉)
      ↑((boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i) := by
    intro v hv v' hv' he
    funext i
    have h1 := Int.mul_ediv_cancel' (hdiv v (Finset.mem_coe.1 hv) i)
    have h2 := Int.mul_ediv_cancel' (hdiv v' (Finset.mem_coe.1 hv') i)
    have h3 : (v i - c i) / (q : ℤ) = (v' i - c i) / (q : ℤ) := by
      have := congrFun he i
      simp only at this
      linarith
    rw [h3] at h1
    linarith
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have hT : (Fintype.piFinset fun _ : ι => Finset.Icc (0 : ℤ) ⌊ρ / q⌋).card =
      (⌊ρ / q⌋ + 1).toNat ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    simp
  rw [hT] at hcard
  have hfl0 : (0 : ℤ) ≤ ⌊ρ / q⌋ := Int.floor_nonneg.2 hL
  have hnat : (((⌊ρ / q⌋ + 1).toNat : ℕ) : ℝ) ≤ ρ / q + 1 := by
    have h1 : (((⌊ρ / q⌋ + 1).toNat : ℕ) : ℤ) = ⌊ρ / q⌋ + 1 := Int.toNat_of_nonneg (by linarith)
    have h2 : (((⌊ρ / q⌋ + 1).toNat : ℕ) : ℝ) = (⌊ρ / q⌋ : ℝ) + 1 := by
      have := congrArg (Int.cast : ℤ → ℝ) h1
      push_cast at this
      exact this
    rw [h2]
    linarith [Int.floor_le (ρ / q)]
  calc ((((boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i).card : ℕ) : ℝ)
      ≤ (((⌊ρ / q⌋ + 1).toNat ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (((⌊ρ / q⌋ + 1).toNat : ℕ) : ℝ) ^ Fintype.card ι := by push_cast; rfl
    _ ≤ (ρ / q + 1) ^ Fintype.card ι := pow_le_pow_left₀ (Nat.cast_nonneg _) hnat _

open Classical in

theorem card_boxPts_near_compl_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) (hq : 0 < q) (c : ι → ℤ) :
    ((((boxPts N S q c).filter fun v =>
        ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ).card : ℕ) : ℝ) ≤
      3 ^ Fintype.card ι * latErr ι (N / ρ) * (ρ / q + 1) ^ Fintype.card ι := by
  have hS' : Convex ℝ ((fun u : ι → ℝ => ρ • u) ⁻¹' S) :=
    hS.is_linear_preimage (IsLinearMap.isLinearMap_smul ρ)
  have hN' : ∀ u ∈ (fun u : ι → ℝ => ρ • u) ⁻¹' S, ∀ i, |u i| ≤ N / ρ := by
    intro u hu i
    have h : |(ρ • u) i| ≤ N := hN _ hu i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ] at h
    rw [le_div_iff₀ hρ]; linarith
  obtain ⟨hfin, hcard⟩ := nearFrontier_finite_card hS' hN'
  have hsub : ((boxPts N S q c).filter fun v =>
        ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ) ⊆
      hfin.toFinset.biUnion fun w' =>
        (boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i := by
    intro v hv
    obtain ⟨hvb, y, hy, hd⟩ := Finset.mem_filter.1 hv
    have hvS : (fun i => (v i : ℝ)) ∈ S := by
      have hvb' := hvb
      unfold boxPts at hvb'
      exact (Finset.mem_filter.1 hvb').2.1
    have hx : (fun i => (v i : ℝ) / ρ) ∈ (fun u : ι → ℝ => ρ • u) ⁻¹' S := by
      show ρ • (fun i => (v i : ℝ) / ρ) ∈ S
      have e : ρ • (fun i => (v i : ℝ) / ρ) = fun i => (v i : ℝ) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]; exact hvS
    have hy' : (fun i => y i / ρ) ∉ (fun u : ι → ℝ => ρ • u) ⁻¹' S := by
      show ρ • (fun i => y i / ρ) ∉ S
      have e : ρ • (fun i => y i / ρ) = y := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]; exact hy
    have hclose : ∀ i, |(v i : ℝ) / ρ - y i / ρ| ≤ 1 := fun i => by
      rw [← sub_div, abs_div, abs_of_pos hρ, div_le_one hρ]; exact hd i
    have hnf := nearFrontier_of_close hx hy' hclose
    exact Finset.mem_biUnion.2 ⟨_, hfin.mem_toFinset.2 hnf,
      Finset.mem_filter.2 ⟨hvb, fun i => rfl⟩⟩
  have h1 : ((((boxPts N S q c).filter fun v =>
        ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ).card : ℕ) : ℝ) ≤
      ∑ w' ∈ hfin.toFinset,
        ((((boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i).card : ℕ) : ℝ) := by
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast this
  have h2 : ∑ w' ∈ hfin.toFinset,
        ((((boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i).card : ℕ) : ℝ) ≤
      ∑ _w' ∈ hfin.toFinset, (ρ / q + 1) ^ Fintype.card ι :=
    Finset.sum_le_sum fun w' _ => card_boxPts_fiber_le N S hρ q hq c w'
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin] at h2
  have hpos : (0 : ℝ) ≤ (ρ / q + 1) ^ Fintype.card ι := by positivity
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ 3 ^ Fintype.card ι * latErr ι (N / ρ) * (ρ / q + 1) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_right hcard hpos

end ManinKP.Kai
end
end

-- === M72 8: Mathproof.Manin72Full.Kai.BoxGlueTiling ===
section
section











namespace ManinKP.Kai

open MeasureTheory Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


theorem volume_near_compl_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    volume {x : ι → ℝ | x ∈ S ∧ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ} ≤
      ENNReal.ofReal (3 ^ Fintype.card ι * latErr ι (N / ρ) * ρ ^ Fintype.card ι) := by
  classical
  have hS' : Convex ℝ ((fun u : ι → ℝ => ρ • u) ⁻¹' S) :=
    hS.is_linear_preimage (IsLinearMap.isLinearMap_smul ρ)
  have hN' : ∀ u ∈ (fun u : ι → ℝ => ρ • u) ⁻¹' S, ∀ i, |u i| ≤ N / ρ := by
    intro u hu i
    have h : |(ρ • u) i| ≤ N := hN _ hu i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ] at h
    rw [le_div_iff₀ hρ]; linarith
  obtain ⟨hfin, hcard⟩ := nearFrontier_finite_card hS' hN'
  have hsub : {x : ι → ℝ | x ∈ S ∧ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ} ⊆
      ⋃ w' ∈ hfin.toFinset,
        Set.Icc (fun i => ρ * (w' i : ℝ)) (fun i => ρ * ((w' i : ℝ) + 1)) := by
    rintro x ⟨hxS, y, hy, hd⟩
    have hx : (fun i => x i / ρ) ∈ (fun u : ι → ℝ => ρ • u) ⁻¹' S := by
      show ρ • (fun i => x i / ρ) ∈ S
      have e : ρ • (fun i => x i / ρ) = x := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]; exact hxS
    have hy' : (fun i => y i / ρ) ∉ (fun u : ι → ℝ => ρ • u) ⁻¹' S := by
      show ρ • (fun i => y i / ρ) ∉ S
      have e : ρ • (fun i => y i / ρ) = y := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]; exact hy
    have hclose : ∀ i, |x i / ρ - y i / ρ| ≤ 1 := fun i => by
      rw [← sub_div, abs_div, abs_of_pos hρ, div_le_one hρ]; exact hd i
    have hnf := nearFrontier_of_close hx hy' hclose
    refine Set.mem_iUnion₂.2 ⟨_, hfin.mem_toFinset.2 hnf, ?_⟩
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h := Int.floor_le (x i / ρ)
      rw [le_div_iff₀ hρ] at h
      show ρ * ((⌊x i / ρ⌋ : ℤ) : ℝ) ≤ x i
      linarith
    · have h := (Int.lt_floor_add_one (x i / ρ)).le
      rw [div_le_iff₀ hρ] at h
      show x i ≤ ρ * (((⌊x i / ρ⌋ : ℤ) : ℝ) + 1)
      linarith
  have hbox : ∀ w' : ι → ℤ,
      volume (Set.Icc (fun i => ρ * (w' i : ℝ)) (fun i => ρ * ((w' i : ℝ) + 1))) =
        ENNReal.ofReal (ρ ^ Fintype.card ι) := by
    intro w'
    rw [Real.volume_Icc_pi]
    have h : ∀ i : ι, ENNReal.ofReal (ρ * ((w' i : ℝ) + 1) - ρ * (w' i : ℝ)) =
        ENNReal.ofReal ρ := fun i => by congr 1; ring
    rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ,
      ENNReal.ofReal_pow hρ.le]
  calc volume {x : ι → ℝ | x ∈ S ∧ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ}
      ≤ volume (⋃ w' ∈ hfin.toFinset,
          Set.Icc (fun i => ρ * (w' i : ℝ)) (fun i => ρ * ((w' i : ℝ) + 1))) :=
        measure_mono hsub
    _ ≤ ∑ w' ∈ hfin.toFinset,
          volume (Set.Icc (fun i => ρ * (w' i : ℝ)) (fun i => ρ * ((w' i : ℝ) + 1))) :=
        measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal ((({w' : ι → ℤ | NearFrontier ((fun u : ι → ℝ => ρ • u) ⁻¹' S) w'}.ncard
          : ℕ) : ℝ) * ρ ^ Fintype.card ι) := by
        rw [Finset.sum_congr rfl fun w' _ => hbox w', Finset.sum_const, nsmul_eq_mul,
          ← Set.ncard_eq_toFinset_card _ hfin, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (3 ^ Fintype.card ι * latErr ι (N / ρ) * ρ ^ Fintype.card ι) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))

open Classical in

theorem tiling_sum_le {S : Set (ι → ℝ)} (hSfin : volume S ≠ ⊤) (N : ℝ) (q : ℕ) (c : ι → ℤ)
    (f : (ι → ℤ) → ℝ) (hf0 : ∀ v, 0 ≤ f v) {L : ℝ} (hfL : ∀ v ∈ boxPts N S q c, f v ≤ L)
    {κ : Type*} (s : Finset κ) (D : κ → Set (ι → ℝ)) (hDm : ∀ k ∈ s, MeasurableSet (D k))
    (hdisj : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → Disjoint (D k) (D k'))
    (Z : Set (ι → ℝ)) {ρ : ℝ}
    (hdiam : ∀ k ∈ s, ∀ x ∈ D k, ∀ y ∈ D k, ∀ i, |x i - y i| ≤ ρ)
    (hcov : S ⊆ Z ∪ ⋃ k ∈ s, D k)
    {m : ℝ} (hm : 0 ≤ m) (e : κ → ℝ)
    (hcell : ∀ k ∈ s, D k ⊆ S →
      |∑ v ∈ (boxPts N S q c).filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v -
        m * volume.real (D k)| ≤ e k) :
    |∑ v ∈ boxPts N S q c, f v - m * volume.real S| ≤
      ∑ k ∈ s.filter (fun k => D k ⊆ S), e k +
      L * (((boxPts N S q c).filter (fun v => (fun i => (v i : ℝ)) ∈ Z ∨
          ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ)).card : ℝ) +
      m * (volume {x : ι → ℝ | x ∈ S ∧
          (x ∈ Z ∨ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ)}).toReal := by
  set G := boxPts N S q c with hG
  set s' := s.filter (fun k => D k ⊆ S) with hs'
  set Bd : Set (ι → ℝ) := {x : ι → ℝ | x ∈ S ∧
          (x ∈ Z ∨ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ)} with hBd
  have hGS : ∀ v ∈ G, (fun i => (v i : ℝ)) ∈ S := by
    intro v hv
    rw [hG] at hv
    unfold boxPts at hv
    exact (Finset.mem_filter.1 hv).2.1
  have key : ∀ x ∈ S, (x ∈ Z ∨ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ) ∨
      ∃ k ∈ s', x ∈ D k := by
    intro x hx
    rcases hcov hx with hz | hU
    · exact Or.inl (Or.inl hz)
    · obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hU
      by_cases hkS : D k ⊆ S
      · exact Or.inr ⟨k, Finset.mem_filter.2 ⟨hk, hkS⟩, hxk⟩
      · obtain ⟨y, hyk, hyS⟩ := Set.not_subset.1 hkS
        exact Or.inl (Or.inr ⟨y, hyS, hdiam k hk x hxk y hyk⟩)
  have hs's : ∀ k ∈ s', k ∈ s ∧ D k ⊆ S := fun k hk => Finset.mem_filter.1 hk
  -- the cell sums
  have hinner : ∀ v ∈ G, 0 ≤ f v - ∑ k ∈ s', (if (fun i => (v i : ℝ)) ∈ D k then f v else 0) ∧
      f v - ∑ k ∈ s', (if (fun i => (v i : ℝ)) ∈ D k then f v else 0) ≤
        (if ((fun i => (v i : ℝ)) ∈ Z ∨
          ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ) then L else 0) := by
    intro v hv
    by_cases hex : ∃ k ∈ s', (fun i => (v i : ℝ)) ∈ D k
    · obtain ⟨k, hk, hvk⟩ := hex
      have hsum : ∑ k' ∈ s', (if (fun i => (v i : ℝ)) ∈ D k' then f v else 0) = f v := by
        rw [Finset.sum_eq_single k]
        · rw [if_pos hvk]
        · intro k' hk' hne
          rw [if_neg]
          intro hvk'
          exact Set.disjoint_left.1 (hdisj k' (hs's k' hk').1 k (hs's k hk).1 hne) hvk' hvk
        · intro h; exact absurd hk h
      rw [hsum, sub_self]
      refine ⟨le_refl _, ?_⟩
      split_ifs
      · exact (hf0 v).trans (hfL v hv)
      · exact le_refl _
    · have hsum : ∑ k' ∈ s', (if (fun i => (v i : ℝ)) ∈ D k' then f v else 0) = 0 :=
        Finset.sum_eq_zero fun k' hk' => if_neg fun h => hex ⟨k', hk', h⟩
      rw [hsum, sub_zero]
      refine ⟨hf0 v, ?_⟩
      rcases key _ (hGS v hv) with hb | hc
      · rw [if_pos hb]; exact hfL v hv
      · exact absurd hc hex
  have hA : ∑ k ∈ s', ∑ v ∈ G.filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v =
      ∑ v ∈ G, ∑ k ∈ s', (if (fun i => (v i : ℝ)) ∈ D k then f v else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_filter _ _
  have hA1 : 0 ≤ ∑ v ∈ G, f v -
      ∑ k ∈ s', ∑ v ∈ G.filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v := by
    rw [hA, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun v hv => (hinner v hv).1
  have hA2 : ∑ v ∈ G, f v -
      ∑ k ∈ s', ∑ v ∈ G.filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v ≤
      L * ((G.filter (fun v => (fun i => (v i : ℝ)) ∈ Z ∨
          ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ)).card : ℝ) := by
    rw [hA, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun v hv => (hinner v hv).2).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- the volumes
  have hDfin : ∀ k ∈ s', volume (D k) ≠ ⊤ := fun k hk =>
    ne_top_of_le_ne_top hSfin (measure_mono (hs's k hk).2)
  have hUvol : volume (⋃ k ∈ s', D k) = ∑ k ∈ s', volume (D k) :=
    measure_biUnion_finset
      (fun k hk k' hk' hne => hdisj k (hs's k hk).1 k' (hs's k' hk').1 hne)
      (fun k hk => hDm k (hs's k hk).1)
  have hUS : (⋃ k ∈ s', D k) ⊆ S := Set.iUnion₂_subset fun k hk => (hs's k hk).2
  have hsumreal : ∑ k ∈ s', volume.real (D k) = (volume (⋃ k ∈ s', D k)).toReal := by
    rw [hUvol, ENNReal.toReal_sum hDfin]
    rfl
  have hV1 : ∑ k ∈ s', volume.real (D k) ≤ volume.real S := by
    rw [hsumreal]
    exact ENNReal.toReal_mono hSfin (measure_mono hUS)
  have hBdfin : volume Bd ≠ ⊤ :=
    ne_top_of_le_ne_top hSfin (measure_mono fun x hx => hx.1)
  have hV2 : volume.real S ≤ ∑ k ∈ s', volume.real (D k) + (volume Bd).toReal := by
    rw [hsumreal]
    have hsub : S ⊆ (⋃ k ∈ s', D k) ∪ Bd := by
      intro x hx
      rcases key x hx with hb | ⟨k, hk, hxk⟩
      · exact Or.inr ⟨hx, hb⟩
      · exact Or.inl (Set.mem_iUnion₂.2 ⟨k, hk, hxk⟩)
    have h1 : volume S ≤ volume (⋃ k ∈ s', D k) + volume Bd :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hUfin : volume (⋃ k ∈ s', D k) ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono hUS)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hUfin, hBdfin⟩) h1
    rw [ENNReal.toReal_add hUfin hBdfin] at h2
    exact h2
  have hE : |∑ k ∈ s', ∑ v ∈ G.filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v -
      m * ∑ k ∈ s', volume.real (D k)| ≤ ∑ k ∈ s', e k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk => hcell k (hs's k hk).1 (hs's k hk).2)
  have hE' := abs_le.1 hE
  have hm1 : 0 ≤ m * (volume.real S - ∑ k ∈ s', volume.real (D k)) :=
    mul_nonneg hm (by linarith)
  have hm2 : m * (volume.real S - ∑ k ∈ s', volume.real (D k)) ≤ m * (volume Bd).toReal :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have hm3 : 0 ≤ m * (volume Bd).toReal := mul_nonneg hm ENNReal.toReal_nonneg
  rw [mul_sub] at hm1 hm2
  have hL0 : 0 ≤ L * ((G.filter (fun v => (fun i => (v i : ℝ)) ∈ Z ∨
          ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ)).card : ℝ) := le_trans hA1 hA2
  exact abs_le.2 ⟨by linarith [hE'.1], by linarith [hE'.2]⟩

end ManinKP.Kai
end
end

-- === M72 9: Mathproof.Manin72Full.Kai.BoxDetectInterface ===
section
section





























namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace


structure InfType (K : Type*) [Field K] [NumberField K] where
  k : InfinitePlace K → ℤ
  t : InfinitePlace K → ℝ

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def InfType.eval (T : InfType K) (x : K) : ℂ :=
  ∏ w : InfinitePlace K, (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w *
    Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))


noncomputable def InfType.size (T : InfType K) : ℝ := ∑ w : InfinitePlace K, (|(T.k w : ℝ)| + |T.t w|)


def InfType.IsNormType (T : InfType K) (t : ℝ) : Prop :=
  ∀ w : InfinitePlace K, T.t w = t * (mult w : ℝ) ∧ (w.IsReal → Even (T.k w)) ∧
    (w.IsComplex → T.k w = 0)

open Classical in

noncomputable def resPart {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) (x : 𝓞 K) : ℂ :=
  if hx : x ∈ a then Φ (fun i => β.repr ⟨x, hx⟩ i) else 0


noncomputable def heckeVal {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) (T : InfType K)
    (x : 𝓞 K) : ℂ :=
  resPart β Φ x * T.eval (x : K)


def QPeriodic (q : ℕ) (Φ : (ι → ℤ) → ℂ) : Prop := ∀ v w : ι → ℤ, Φ (v + (q : ℤ) • w) = Φ v


def UnitTwisted {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) (T : InfType K) : Prop :=
  ∀ (ε : (𝓞 K)ˣ) (x : 𝓞 K), x ∈ a → x ≠ 0 →
    heckeVal β Φ T ((ε : 𝓞 K) * x) = heckeVal β Φ T x

open Classical in

noncomputable def idealVal {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) (T : InfType K)
    (J : Ideal (𝓞 K)) : ℂ :=
  if h : (a * J).IsPrincipal then
    heckeVal β Φ T (@Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) h)
  else 0


noncomputable def idealsUpTo (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (R := 𝓞 K) ⌊X⌋₊).toFinset


noncomputable def heckeSum {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) (T : InfType K)
    (X : ℝ) : ℂ :=
  ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) * idealVal β Φ T J

open Classical in

noncomputable def genGrid {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) : Finset (ι → ℕ) :=
  (grid ι q).filter fun u =>
    Ideal.span {pt β (fun i => (u i : ℤ))} ⊔ Ideal.span {((q : ℕ) : 𝓞 K)} * a = a


noncomputable def genAvg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (Φ : (ι → ℤ) → ℂ) : ℂ :=
  (∑ u ∈ genGrid β q, Φ (fun i => (u i : ℤ))) / ((genGrid β q).card : ℂ)

open Classical in

noncomputable def heckeMain {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (X : ℝ) : ℂ :=
  if h : ∃ t : ℝ, T.IsNormType t then
    genAvg β q Φ * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((h.choose : ℂ) * Complex.I) *
      (X : ℂ) ^ (1 + (h.choose : ℂ) * Complex.I) /
      ((1 + (h.choose : ℂ) * Complex.I) * (classNumber K : ℂ))
  else 0






def HeckePrimeSumError : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a), ∀ A B : ℝ, 1 < A → 0 < B →
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (Φ : (ι → ℤ) → ℂ) (T : InfType K), QPeriodic q Φ → (∀ v, ‖Φ v‖ ≤ 1) →
        UnitTwisted β Φ T → T.size ≤ Real.log X ^ B →
        ‖heckeSum β Φ T X - heckeMain β q Φ T X‖ ≤ C * X * Real.log X ^ (-A)

end ManinKP.Kai
end
end

-- === M72 10: Mathproof.Manin72Full.Kai.U2Fourier ===
section
section










namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset ComplexConjugate

section Transport

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

lemma quadSum_image (e : G →+ H) (he : Function.Injective e) (s : Finset G) (f : H → ℂ) :
    quadSum (s.image e) f = quadSum s (f ∘ e) := by
  unfold quadSum
  rw [Finset.sum_image (fun x _ y _ h => he h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun x _ y _ h => he h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_image (fun x _ y _ h => he h)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : e y + e z - e x = e (y + z - x) := by simp [map_sub, map_add]
  have h2 : (e (y + z - x) ∈ s.image e) ↔ (y + z - x ∈ s) := by
    rw [Finset.mem_image]; constructor
    · rintro ⟨w, hw, hwe⟩; rwa [← he hwe]
    · intro h; exact ⟨_, h, rfl⟩
  rw [h1]
  by_cases h : y + z - x ∈ s
  · rw [if_pos (h2.2 h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (h2.1 h')), if_neg h]


lemma card_le_quadCount (e : G →+ H) (he : Function.Injective e) (A : Finset H) (s : Finset G)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, e x ∈ A ∧ e (y + z - x) ∈ A) :
    s.card ^ 3 ≤ quadCount A := by
  unfold quadCount
  have hinj : Set.InjOn (fun t : G × G × G => (e t.1, e t.2.1, e t.2.2)) ↑(s ×ˢ s ×ˢ s) := by
    intro t _ t' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (he h.1) (Prod.ext (he h.2.1) (he h.2.2))
  calc s.card ^ 3 = (s ×ˢ s ×ˢ s).card := by simp [Finset.card_product]; ring
    _ = ((s ×ˢ s ×ˢ s).image fun t : G × G × G => (e t.1, e t.2.1, e t.2.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_image, Finset.mem_product] at hp
        obtain ⟨⟨x, y, z⟩, ⟨hx, hy, hz⟩, rfl⟩ := hp
        simp only [Finset.mem_filter, Finset.mem_product]
        have h1 := hs x hx y hy z hz
        have h2 := hs y hy x hx x hx
        have h3 := hs z hz x hx x hx
        have e1 : e y + e z - e x = e (y + z - x) := by simp [map_sub, map_add]
        refine ⟨⟨h1.1, h2.1, h3.1⟩, ?_⟩
        rw [e1]; exact h1.2

end Transport

section Parseval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def repR (B : Finset (ι → ℤ)) (g : (ι → ℤ) → ℝ) (s : ι → ℤ) : ℝ :=
  ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 + p.2 = s), g p.1 * g p.2

lemma FT_sumset (M : ℕ) (B : Finset (ι → ℤ)) (g : (ι → ℤ) → ℝ) (ξ : ι → ℕ) :
    FT M (sumset B) (repR B g) 1 ξ = FT M B g 1 ξ ^ 2 := by
  unfold FT repR sumset
  simp only [Int.cast_one, one_mul]
  have h : ∀ s, ((∑ p ∈ (B ×ˢ B).filter (fun p => p.1 + p.2 = s), g p.1 * g p.2 : ℝ) : ℂ) *
      eC (ph M ξ s) = ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 + p.2 = s),
        ((g p.1 : ℂ) * eC (ph M ξ p.1)) * ((g p.2 : ℂ) * eC (ph M ξ p.2)) := by
    intro s; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← (Finset.mem_filter.1 hp).2, ph_add, eC_add]; ring
  simp_rw [h]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun p : (ι → ℤ) × (ι → ℤ) => p.1 + p.2)
    (fun p hp => Finset.mem_image_of_mem _ hp), sq, Finset.sum_mul_sum, Finset.sum_product]

lemma sepMul_of_bound (M : ℕ) (R : ℤ) (A : Finset (ι → ℤ)) (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R)
    (hM : 2 * R < M) : SepMul M 1 A := by
  intro x hx x' hx' hd
  funext i
  have h1 := abs_le.1 (hA x hx i)
  have h2 := abs_le.1 (hA x' hx' i)
  have hdi := hd i
  simp only [Pi.smul_apply, one_smul, Pi.sub_apply] at hdi
  have := Int.eq_zero_of_abs_lt_dvd hdi (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

lemma mem_sumset_bound (B : Finset (ι → ℤ)) (R : ℤ) (hB : ∀ x ∈ B, ∀ i, |x i| ≤ R) :
    ∀ s ∈ sumset B, ∀ i, |s i| ≤ 2 * R := by
  intro s hs i
  unfold sumset at hs
  simp only [Finset.mem_image, Finset.mem_product] at hs
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hs
  have h1 := abs_le.1 (hB x hx i)
  have h2 := abs_le.1 (hB y hy i)
  simp only [Pi.add_apply]
  exact abs_le.2 ⟨by linarith, by linarith⟩



theorem quadSum_re_le_sup (M : ℕ) (hM : 0 < M) (R : ℤ) (hR : 0 ≤ R) (B : Finset (ι → ℤ))
    (hB : ∀ x ∈ B, ∀ i, |x i| ≤ R) (hMR : 4 * R < M) (g : (ι → ℤ) → ℝ) (E : ℝ)
    (hE : ∀ ξ ∈ grid ι M, ‖FT M B g 1 ξ‖ ≤ E) :
    (quadSum B (fun v => (g v : ℂ))).re ≤ E ^ 2 * ∑ x ∈ B, g x ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have h1 : (quadSum B (fun v => (g v : ℂ))).re = ∑ s ∈ sumset B, repR B g s ^ 2 := by
    rw [quadSum_re_eq]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : repf B (fun v => (g v : ℂ)) s = ((repR B g s : ℝ) : ℂ) := by
      unfold repf repR; push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsepS : SepMul M 1 (sumset B) :=
    sepMul_of_bound M (2 * R) _ (mem_sumset_bound B R hB) (by linarith)
  have hsepB : SepMul M 1 B := sepMul_of_bound M R B hB (by linarith)
  have hP1 := parseval M hM (sumset B) (repR B g) 1 hsepS
  have hP2 := parseval M hM B g 1 hsepB
  simp_rw [FT_sumset] at hP1
  have h4 : ∑ ξ ∈ grid ι M, ‖FT M B g 1 ξ ^ 2‖ ^ 2 ≤
      E ^ 2 * ∑ ξ ∈ grid ι M, ‖FT M B g 1 ξ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    rw [norm_pow]
    have hn := norm_nonneg (FT M B g 1 ξ)
    have hE' : ‖FT M B g 1 ξ‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hn (hE ξ hξ) 2
    calc (‖FT M B g 1 ξ‖ ^ 2) ^ 2 = ‖FT M B g 1 ξ‖ ^ 2 * ‖FT M B g 1 ξ‖ ^ 2 := sq _
      _ ≤ E ^ 2 * ‖FT M B g 1 ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hE' (by positivity)
  rw [hP1, hP2] at h4
  rw [h1]
  refine le_of_mul_le_mul_left ?_ hMpos
  have e : E ^ 2 * ((M : ℝ) ^ Fintype.card ι * ∑ x ∈ B, g x ^ 2) =
      (M : ℝ) ^ Fintype.card ι * (E ^ 2 * ∑ x ∈ B, g x ^ 2) := by ring
  rw [← e]; exact h4

end Parseval



section Cube

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def ptHom {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : (ι → ℤ) →+ 𝓞 K :=
  (a.subtype.toAddMonoidHom).comp β.equivFun.symm.toLinearMap.toAddMonoidHom

lemma ptHom_apply {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ptHom β v = pt β v := rfl

lemma ptHom_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (ptHom β) := by
  intro v w h
  have h' : (β.equivFun.symm v : a) = β.equivFun.symm w := Subtype.ext h
  exact β.equivFun.symm.injective h'

lemma pt_mem {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : pt β v ∈ a :=
  (β.equivFun.symm v).2

lemma repr_pt {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) (i : ι) :
    β.repr ⟨pt β v, pt_mem β v⟩ i = v i := by
  have h1 : (⟨pt β v, pt_mem β v⟩ : a) = β.equivFun.symm v := rfl
  rw [h1]
  have := congrFun (β.equivFun.apply_symm_apply v) i
  rwa [Basis.equivFun_apply] at this


noncomputable def boxZ (N : ℝ) : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋

lemma mem_boxZ {N : ℝ} {v : ι → ℤ} : v ∈ boxZ N ↔ ∀ i, |v i| ≤ ⌊N⌋ := by
  simp only [boxZ, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

lemma cubeA_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) [DecidableEq (𝓞 K)] :
    cubeA β N = (boxZ N).image (ptHom β) := by
  ext x
  simp only [cubeA, boxZ, Finset.mem_image]
  rfl

open Classical in

noncomputable def gR (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ))
    (v : ι → ℤ) : ℝ :=
  if (fun i => (v i : ℝ)) ∈ S then lam β v - cram Q β v else 0

lemma kaiDiff_pt (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ)) (v : ι → ℤ) :
    kaiDiff Q β S (pt β v) = ((gR Q β S v : ℝ) : ℂ) := by
  unfold kaiDiff gR
  rw [dif_pos (pt_mem β v)]
  have hrep : (fun i => (β.repr ⟨pt β v, pt_mem β v⟩ i : ℝ)) = fun i => (v i : ℝ) := by
    funext i; rw [repr_pt]
  by_cases h : (fun i => (v i : ℝ)) ∈ S
  · rw [if_pos (by rw [hrep]; exact h), if_pos h]; rfl
  · rw [if_neg (by rw [hrep]; exact h), if_neg h]; simp

lemma FT_gR (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ)) (N : ℝ) (M : ℕ)
    (ξ : ι → ℕ) :
    FT M (boxZ N) (gR Q β S) 1 ξ = ∑ v ∈ boxPts N S 1 0,
      ((lam β v - cram Q β v : ℝ) : ℂ) * eC (dot (fun i => (ξ i : ℝ) / M) v) := by
  unfold FT boxPts
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hph : ((1 : ℤ) : ℝ) * ph M ξ v = dot (fun i => (ξ i : ℝ) / M) v := by
    unfold ph dot
    rw [Int.cast_one, one_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hph]
  unfold gR
  by_cases h : (fun i => (v i : ℝ)) ∈ S
  · rw [if_pos h, if_pos ⟨h, fun i => by simp⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.1)]; simp

lemma card_boxZ_le (N : ℝ) (hN : 0 ≤ N) :
    ((boxZ (ι := ι) N).card : ℝ) ≤ (2 * N + 1) ^ Fintype.card ι := by
  have hk : 0 ≤ ⌊N⌋ := Int.floor_nonneg.2 hN
  unfold boxZ
  rw [card_piFinset_Icc _ hk]
  apply pow_le_pow_left₀ (by positivity)
  have := Int.floor_le N
  linarith

open Classical in



theorem gowersU2_pow_four_mul_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 3 ≤ N)
    (Q : ℝ) (S : Set (ι → ℝ)) (E Mx : ℝ)
    (hE : ∀ θ : ι → ℝ,
      ‖∑ v ∈ boxPts N S 1 0, ((lam β v - cram Q β v : ℝ) : ℂ) * eC (dot θ v)‖ ≤ E)
    (hMx : ∀ v ∈ boxZ N, |lam β v - cram Q β v| ≤ Mx) :
    gowersU2 (cubeA β N) (kaiDiff Q β S) ^ 4 * (N / 3) ^ (3 * Fintype.card ι) ≤
      E ^ 2 * ((2 * N + 1) ^ Fintype.card ι * Mx ^ 2) := by
  set k := ⌊N⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (by linarith)
  have hkN : (k : ℝ) ≤ N := Int.floor_le N
  have hkN' : N - 1 < (k : ℝ) := Int.sub_one_lt_floor N
  have hk3 : 3 ≤ k := Int.le_floor.2 (by exact_mod_cast hN)
  -- transport
  have hQS : quadSum (cubeA β N) (kaiDiff Q β S) =
      quadSum (boxZ N) (fun v => ((gR Q β S v : ℝ) : ℂ)) := by
    rw [cubeA_eq, quadSum_image _ (ptHom_injective β)]
    congr 1; funext v; exact kaiDiff_pt Q β S v
  -- quadCount lower bound
  set m := k / 3 with hm
  have hm0 : 0 ≤ m := Int.ediv_nonneg hk0 (by norm_num)
  have h3m : 3 * m ≤ k := by omega
  have hsub : (boxZ (ι := ι) (m : ℝ)).card ^ 3 ≤ quadCount (cubeA β N) := by
    rw [cubeA_eq]
    apply card_le_quadCount _ (ptHom_injective β)
    intro x hx y hy z hz
    rw [mem_boxZ, Int.floor_intCast] at hx hy hz
    refine ⟨Finset.mem_image_of_mem _ (mem_boxZ.2 fun i => (hx i).trans (by omega)),
      Finset.mem_image_of_mem _ (mem_boxZ.2 fun i => ?_)⟩
    have h1 := abs_le.1 (hx i); have h2 := abs_le.1 (hy i); have h3 := abs_le.1 (hz i)
    simp only [Pi.sub_apply, Pi.add_apply]
    exact abs_le.2 ⟨by omega, by omega⟩
  have hcardm : ((boxZ (ι := ι) (m : ℝ)).card : ℝ) = (2 * m + 1) ^ Fintype.card ι := by
    unfold boxZ; rw [Int.floor_intCast]; exact_mod_cast card_piFinset_Icc m hm0
  have hmN : N / 3 ≤ 2 * (m : ℝ) + 1 := by
    have : (k : ℝ) < 3 * m + 3 := by
      have : k < 3 * m + 3 := by omega
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m := by
      have : (1 : ℤ) ≤ m := by omega
      exact_mod_cast this
    linarith
  have hqc : (N / 3) ^ (3 * Fintype.card ι) ≤ (quadCount (cubeA β N) : ℝ) := by
    calc (N / 3) ^ (3 * Fintype.card ι) ≤ (2 * (m : ℝ) + 1) ^ (3 * Fintype.card ι) :=
          pow_le_pow_left₀ (by positivity) hmN _
      _ = ((boxZ (ι := ι) (m : ℝ)).card : ℝ) ^ 3 := by rw [hcardm, ← pow_mul, mul_comm (Fintype.card ι) 3]
      _ ≤ _ := by exact_mod_cast hsub
  have hqpos : (0 : ℝ) < quadCount (cubeA β N) :=
    lt_of_lt_of_le (by positivity) hqc
  -- U⁴ = re / qc
  have hre0 : 0 ≤ (quadSum (cubeA β N) (kaiDiff Q β S)).re := quadSum_re_nonneg _ _
  have hU4 : gowersU2 (cubeA β N) (kaiDiff Q β S) ^ 4 =
      (quadSum (cubeA β N) (kaiDiff Q β S)).re / quadCount (cubeA β N) := by
    unfold gowersU2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hre0 hqpos.le)]
    norm_num
  -- Fourier bound with M = 4k+1
  have hMpos : 0 < 4 * k.toNat + 1 := by omega
  have hre : (quadSum (cubeA β N) (kaiDiff Q β S)).re ≤
      E ^ 2 * ∑ x ∈ boxZ N, gR Q β S x ^ 2 := by
    rw [hQS]
    refine quadSum_re_le_sup (4 * k.toNat + 1) hMpos k hk0 (boxZ N)
      (fun x hx => mem_boxZ.1 hx) (by push_cast; omega) _ E fun ξ _ => ?_
    rw [FT_gR]; exact hE _
  have hMx0 : 0 ≤ Mx := (abs_nonneg _).trans (hMx 0 (mem_boxZ.2 fun i => by simpa using hk0))
  have hL2 : ∑ x ∈ boxZ N, gR Q β S x ^ 2 ≤ (2 * N + 1) ^ Fintype.card ι * Mx ^ 2 := by
    calc ∑ x ∈ boxZ N, gR Q β S x ^ 2 ≤ ∑ x ∈ boxZ (ι := ι) N, Mx ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [← sq_abs]
          apply pow_le_pow_left₀ (abs_nonneg _)
          unfold gR; split_ifs
          · exact hMx v hv
          · simpa using hMx0
      _ = ((boxZ (ι := ι) N).card : ℝ) * Mx ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_boxZ_le N (by linarith)) (by positivity)
  have hE0 : 0 ≤ E ^ 2 := sq_nonneg _
  rw [hU4]
  calc (quadSum (cubeA β N) (kaiDiff Q β S)).re / quadCount (cubeA β N) *
        (N / 3) ^ (3 * Fintype.card ι)
      ≤ (quadSum (cubeA β N) (kaiDiff Q β S)).re / quadCount (cubeA β N) *
        quadCount (cubeA β N) :=
        mul_le_mul_of_nonneg_left hqc (div_nonneg hre0 hqpos.le)
    _ = (quadSum (cubeA β N) (kaiDiff Q β S)).re := div_mul_cancel₀ _ hqpos.ne'
    _ ≤ E ^ 2 * ∑ x ∈ boxZ N, gR Q β S x ^ 2 := hre
    _ ≤ _ := mul_le_mul_of_nonneg_left hL2 hE0

end Cube

end ManinKP.Kai
end
end

-- === M72 11: Mathproof.Manin72Full.DischargePrimeAP3Units ===
section
section














namespace ManinKP.PrimeAP3

open NumberField Module Finset

section FiniteRing

variable {R : Type*} [CommRing R] [Finite R]

lemma card_quot_maximal_ge (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) (m : Ideal R)
    [m.IsMaximal] : p ≤ Nat.card (R ⧸ m) := by
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  have h0 : ((p : ℕ) : R ⧸ m) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk m), hpR, map_zero]
  haveI : CharP (R ⧸ m) p := (CharP.charP_iff_prime_eq_zero hp).2 h0
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite (R ⧸ m) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hinj : Function.Injective (ZMod.castHom (dvd_refl p) (R ⧸ m)) :=
    (ZMod.castHom _ _).injective
  calc p = Nat.card (ZMod p) := (Nat.card_zmod p).symm
    _ ≤ _ := Nat.card_le_card_of_injective _ hinj

lemma card_maximal_mul_le (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) (m : Ideal R)
    [m.IsMaximal] : Nat.card m * p ≤ Nat.card R := by
  rw [Submodule.card_eq_card_quotient_mul_card m]
  exact Nat.mul_le_mul_left _ (card_quot_maximal_ge p hp hpR m)


noncomputable def maxIdeals (R : Type*) [CommRing R] [Finite R] : Finset (Ideal R) :=
  (Set.toFinite {m : Ideal R | m.IsMaximal}).toFinset

lemma mem_maxIdeals {m : Ideal R} : m ∈ maxIdeals R ↔ m.IsMaximal := by
  simp [maxIdeals]

lemma pow_card_maxIdeals_le (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) :
    p ^ (maxIdeals R).card ≤ Nat.card R := by
  set T := maxIdeals R
  let f : T → Ideal R := fun m => (m : Ideal R)
  have hmax : ∀ m : T, (f m).IsMaximal := fun m => mem_maxIdeals.1 m.2
  have hcop : Pairwise fun m m' => IsCoprime (f m) (f m') := by
    intro m m' hne
    haveI := hmax m; haveI := hmax m'
    exact Ideal.isCoprime_of_isMaximal (fun h => hne (Subtype.ext h))
  have e := Ideal.quotientInfRingEquivPiQuotient f hcop
  have h1 : Nat.card (R ⧸ ⨅ i, f i) ≤ Nat.card R :=
    Nat.card_le_card_of_surjective _ Ideal.Quotient.mk_surjective
  have h2 : Nat.card (R ⧸ ⨅ i, f i) = ∏ m : T, Nat.card (R ⧸ f m) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  have h3 : p ^ T.card ≤ ∏ m : T, Nat.card (R ⧸ f m) := by
    calc p ^ T.card = ∏ _m : T, p := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ ≤ _ := Finset.prod_le_prod' fun m _ => by
          haveI := hmax m; exact card_quot_maximal_ge p hp hpR (f m)
  omega

lemma card_nonunits_le [DecidableEq R] [Fintype R] (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0)
    (n : ℕ) (hR : Nat.card R ≤ p ^ n) :
    (univ.filter fun x : R => ¬ IsUnit x).card ≤ n * p ^ (n - 1) := by
  classical
  set T := maxIdeals R
  have hsub : (univ.filter fun x : R => ¬ IsUnit x) ⊆
      T.biUnion fun m => univ.filter fun x => x ∈ m := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hx'
    exact Finset.mem_biUnion.2 ⟨m, mem_maxIdeals.2 hm, Finset.mem_filter.2 ⟨mem_univ _, hxm⟩⟩
  have hT : T.card ≤ n := by
    have := (pow_card_maxIdeals_le p hp hpR).trans hR
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 this
  have hm : ∀ m ∈ T, (univ.filter fun x : R => x ∈ m).card ≤ p ^ (n - 1) := by
    intro m hmT
    haveI := mem_maxIdeals.1 hmT
    have hc : (univ.filter fun x : R => x ∈ m).card = Nat.card m := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hc]
    have h := (card_maximal_mul_le p hp hpR m).trans hR
    rcases n with _ | n
    · -- `|R| ≤ 1`: `m` contains `0`, so `p ≤ 1`, impossible
      rw [pow_zero] at h
      rw [Nat.zero_sub, pow_zero]
      nlinarith [hp.two_le]
    · rw [pow_succ] at h
      simpa using Nat.le_of_mul_le_mul_right h hp.pos
  calc _ ≤ (T.biUnion fun m => univ.filter fun x : R => x ∈ m).card := card_le_card hsub
    _ ≤ ∑ m ∈ T, (univ.filter fun x : R => x ∈ m).card := card_biUnion_le
    _ ≤ ∑ _m ∈ T, p ^ (n - 1) := sum_le_sum hm
    _ = T.card * p ^ (n - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hT

end FiniteRing

section Grid

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def gridElt (b : Basis ι ℤ (𝓞 K)) (r : ι → ℕ) : 𝓞 K := ∑ i, ((r i : ℤ)) • b i

lemma mem_span_p_iff_dvd_repr (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (x : 𝓞 K) :
    x ∈ Ideal.span {((p : ℤ) : 𝓞 K)} → ∀ i, (p : ℤ) ∣ b.repr x i := by
  intro hx i
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  refine ⟨b.repr y i, ?_⟩
  have : y * ((p : ℤ) : 𝓞 K) = (p : ℤ) • y := by rw [zsmul_eq_mul, mul_comm]
  rw [this, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

lemma gridElt_injective (b : Basis ι ℤ (𝓞 K)) (p : ℕ) {r s : ι → ℕ} (hr : r ∈ grid ι p)
    (hs : s ∈ grid ι p)
    (h : Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r) =
      Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b s)) : r = s := by
  rw [Ideal.Quotient.eq] at h
  have hd := mem_span_p_iff_dvd_repr b p _ h
  funext i
  have hri := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr i)
  have hsi := Finset.mem_range.1 (Fintype.mem_piFinset.1 hs i)
  have hrep : b.repr (gridElt b r - gridElt b s) i = (r i : ℤ) - s i := by
    rw [map_sub, Finsupp.sub_apply, gridElt, gridElt, b.repr_sum_self, b.repr_sum_self]
  have h1 := hd i
  rw [hrep] at h1
  have h3 : |(r i : ℤ) - s i| < p := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h1 h3
  omega

lemma gridElt_surjective (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) (y : 𝓞 K) :
    ∃ r ∈ grid ι p, Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r) =
      Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) y := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  obtain ⟨c, rfl⟩ : ∃ c : ι → ℤ, y = ∑ i, c i • b i := ⟨_, (b.sum_repr y).symm⟩
  refine ⟨fun i => (c i % (p : ℤ)).toNat, ?_, ?_⟩
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
    have h1 := Int.emod_nonneg (c i) hp'.ne'
    have h2 := Int.emod_lt_of_pos (c i) hp'
    omega
  · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨∑ i, (-(c i / (p : ℤ))) • b i, ?_⟩
    rw [gridElt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := Int.emod_nonneg (c i) hp'.ne'
    have h3 : ((c i % (p : ℤ)).toNat : ℤ) = c i % (p : ℤ) := Int.toNat_of_nonneg h1
    rw [h3, ← sub_smul, mul_smul_comm, ← zsmul_eq_mul, smul_smul]
    congr 1
    have := Int.emod_def (c i) p
    push_cast
    linarith

open Classical in

theorem card_nonunit_grid_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((grid ι p).filter fun r => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r))).card ≤
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
  set P : Ideal (𝓞 K) := Ideal.span {((p : ℤ) : 𝓞 K)}
  set g : (ι → ℕ) → 𝓞 K ⧸ P := fun r => Ideal.Quotient.mk P (gridElt b r)
  haveI : Finite (𝓞 K ⧸ P) := by
    refine Finite.of_surjective (fun r : grid ι p => g r) ?_
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr, h⟩ := gridElt_surjective b p hp.pos x
    exact ⟨⟨r, hr⟩, h⟩
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hpR : ((p : ℕ) : 𝓞 K ⧸ P) = 0 := by
    have : ((p : ℕ) : 𝓞 K ⧸ P) = Ideal.Quotient.mk P ((p : ℤ) : 𝓞 K) := by simp
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hcard : Nat.card (𝓞 K ⧸ P) ≤ p ^ Fintype.card ι := by
    have hs : Function.Surjective (fun r : grid ι p => g r) := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, hr, h⟩ := gridElt_surjective b p hp.pos x
      exact ⟨⟨r, hr⟩, h⟩
    calc Nat.card (𝓞 K ⧸ P) ≤ Nat.card (grid ι p) := Nat.card_le_card_of_surjective _ hs
      _ = p ^ Fintype.card ι := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          simp [grid, Fintype.card_piFinset]
  have hnu := card_nonunits_le p hp hpR (Fintype.card ι) hcard
  have key : ((grid ι p).filter fun r => ¬ IsUnit (g r)).card ≤
      (univ.filter fun x : 𝓞 K ⧸ P => ¬ IsUnit x).card := by
    apply Finset.card_le_card_of_injOn g
    · intro r hr
      exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hr).2⟩
    · intro r hr s hs h
      exact gridElt_injective b p (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hs).1 h
  convert key.trans hnu
  all_goals rfl

end Grid

end ManinKP.PrimeAP3
end
end

-- === M72 12: Mathproof.Manin72Full.DischargePrimeAP3Mertens ===
section
section
















namespace ManinKP.PrimeAP3

open Finset Real

lemma card_primes_block_le (k : ℕ) :
    (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card : ℝ) * (k * Real.log 2) ≤
      4 * Real.log 2 * 2 ^ k := by
  set B := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime with hB
  have h1 : (B.card : ℝ) * (k * Real.log 2) ≤ ∑ p ∈ B, Real.log p := by
    calc (B.card : ℝ) * (k * Real.log 2) = ∑ p ∈ B, ((k : ℝ) * Real.log 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ B, Real.log p := sum_le_sum fun p hp => by
          have hp' := (mem_filter.1 hp).1
          rw [mem_Ico] at hp'
          have : (2 : ℝ) ^ k ≤ p := by exact_mod_cast hp'.1
          calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
            _ ≤ Real.log p := Real.log_le_log (by positivity) this
  have h2 : ∑ p ∈ B, Real.log p ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      rw [mem_Ico] at hp1
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨hp2.pos, hp1.2.le⟩, hp2⟩
    · intro p hp _
      apply Real.log_nonneg
      have := (mem_filter.1 hp).2.two_le
      exact_mod_cast (by omega : 1 ≤ p)
  have h3 := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by positivity)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ = _ := by rw [h4]; push_cast; rw [pow_succ]; ring

lemma sum_inv_primes_block_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 / (p : ℝ)) ≤ 4 / k := by
  set B := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime with hB
  have hc := card_primes_block_le k
  rw [← hB] at hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hcard : (B.card : ℝ) * k ≤ 4 * 2 ^ k := by
    have h' : ((B.card : ℝ) * k) * Real.log 2 ≤ (4 * 2 ^ k) * Real.log 2 := by
      have := hc; ring_nf at this ⊢; linarith
    exact le_of_mul_le_mul_right h' hl
  calc ∑ p ∈ B, (1 / (p : ℝ)) ≤ ∑ p ∈ B, (1 / (2 : ℝ) ^ k) := sum_le_sum fun p hp => by
        have hp' := (mem_filter.1 hp).1
        rw [mem_Ico] at hp'
        have : (2 : ℝ) ^ k ≤ p := by exact_mod_cast hp'.1
        exact one_div_le_one_div_of_le h2k this
    _ = B.card / 2 ^ k := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / k := by
        rw [div_le_div_iff₀ h2k hkpos]
        linarith


theorem sum_inv_primes_lt_two_pow (K : ℕ) :
    ∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 / (p : ℝ)) ≤ 4 * (1 + Real.log K) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.log 2) (t := Finset.Ico 1 K)]
  · calc _ ≤ ∑ k ∈ Ico 1 K, (4 / k : ℝ) := sum_le_sum fun k hk => by
          have hk1 := (mem_Ico.1 hk).1
          refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
            (sum_inv_primes_block_le k hk1)
          intro p hp
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          obtain ⟨_, hp4⟩ := mem_filter.1 hp1
          refine mem_filter.2 ⟨mem_Ico.2 ⟨?_, ?_⟩, hp4⟩
          · rw [← hp2]; exact Nat.pow_log_le_self 2 hp4.ne_zero
          · rw [← hp2]; exact Nat.lt_pow_succ_log_self (by norm_num) p
      _ ≤ ∑ k ∈ Icc 1 K, (4 / k : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (fun k hk => by
            rw [mem_Ico] at hk; rw [mem_Icc]; omega) (fun _ _ _ => by positivity)
      _ = 4 * (harmonic K : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast; rw [mul_sum]
          refine sum_congr rfl fun k _ => by ring
      _ ≤ 4 * (1 + Real.log K) := by
          have := harmonic_le_one_add_log K
          linarith
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    rw [mem_range] at hp1
    refine mem_Ico.2 ⟨Nat.log_pos (by norm_num) hp2.two_le, ?_⟩
    exact Nat.log_lt_of_lt_pow hp2.ne_zero hp1

lemma inv_one_sub_le_exp (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have h1 : 0 < 1 - t := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos h1
  have h2 : -(2 * t) ≤ 1 - (1 - t)⁻¹ := by
    rw [show 1 - (1 - t)⁻¹ = -(t / (1 - t)) by field_simp; ring]
    rw [neg_le_neg_iff, div_le_iff₀ h1]
    nlinarith
  have h3 : Real.exp (-(2 * t)) ≤ 1 - t := by
    rw [← Real.exp_log h1]; exact Real.exp_le_exp.2 (h2.trans hl)
  rw [Real.exp_neg] at h3
  rw [inv_le_comm₀ h1 (Real.exp_pos _)]
  exact h3


theorem prod_inv_one_sub_le (K : ℕ) :
    ∏ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (8 * (1 + Real.log K)) := by
  calc _ ≤ ∏ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, Real.exp (2 * (1 / (p : ℝ))) := by
        apply Finset.prod_le_prod
        · intro p hp
          have := (mem_filter.1 hp).2.two_le
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast this
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          have : 0 < 1 - 1 / (p : ℝ) := by linarith
          positivity
        · intro p hp
          have := (mem_filter.1 hp).2.two_le
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast this
          exact inv_one_sub_le_exp _ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2)
    _ = Real.exp (2 * ∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 / (p : ℝ))) := by
        rw [← Real.exp_sum, mul_sum]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have := sum_inv_primes_lt_two_pow K
        linarith




lemma sum_powerset_trunc {α : Type*} (T : Finset α) (L : ℕ) :
    (∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) =
      ∑ m ∈ range (T.card + 1), (T.card.choose m : ℤ) * (if m ≤ L then (-1 : ℤ) ^ m else 0) := by
  rw [Finset.sum_powerset_apply_card (fun m => if m ≤ L then (-1 : ℤ) ^ m else 0)]
  refine sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]


theorem bonferroni_odd {α : Type*} (T : Finset α) (L : ℕ) (hL : Odd L) :
    (∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) ≤
      if T.card = 0 then 1 else 0 := by
  rw [sum_powerset_trunc]
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]; simp
  obtain ⟨s, hs⟩ : ∃ s, T.card = s + 1 := ⟨T.card - 1, by omega⟩
  rw [if_neg (by omega), hs]
  rcases le_or_gt (s + 1) L with hLs | hLs
  · -- full alternating sum vanishes
    have : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) * (if m ≤ L then (-1 : ℤ) ^ m else 0) =
        ∑ m ∈ range (s + 1 + 1), ((-1) ^ m * ((s + 1).choose m : ℤ)) := by
      refine sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      rw [if_pos (by omega)]; ring
    rw [this, Int.alternating_sum_range_choose_of_ne (by omega)]
  · -- truncated sum: `(−1)^L C(s, L) ≤ 0`
    have hsplit : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) *
        (if m ≤ L then (-1 : ℤ) ^ m else 0) = ∑ m ∈ range (L + 1), ((-1) ^ m * ((s + 1).choose m : ℤ)) := by
      have hsub : range (L + 1) ⊆ range (s + 1 + 1) := range_subset_range.2 (by omega)
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [if_pos (by omega)]; ring
      · intro m _ hm
        rw [mem_range] at hm
        rw [if_neg (by omega), mul_zero]
    rw [hsplit, Int.alternating_sum_range_choose_eq_choose]
    obtain ⟨j, rfl⟩ := hL
    rw [pow_succ, pow_mul]
    norm_num

end ManinKP.PrimeAP3
end
end

-- === M72 13: Mathproof.Manin72Full.DischargePrimeAP3CramerConst ===
section
section













namespace ManinKP.PrimeAP3

open NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma card_units_eq_filter (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    [DecidablePred (IsUnit : R → Prop)] :
    Nat.card Rˣ = (univ.filter fun x : R => IsUnit x).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_image_of_injective (univ : Finset Rˣ) Units.val_injective]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu⟩, fun ⟨u, hu⟩ => ⟨u, hu⟩⟩

lemma gridElt_bijective (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) :
    Function.Bijective (fun r : grid ι p =>
      Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r)) := by
  constructor
  · intro r s h
    exact Subtype.ext (gridElt_injective b p r.2 s.2 h)
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr, h⟩ := gridElt_surjective b p hp x
    exact ⟨⟨r, hr⟩, h⟩

lemma card_quot_span_nat (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) :
    Nat.card (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) = p ^ Fintype.card ι := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (gridElt_bijective b p hp)),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [grid, Fintype.card_piFinset]


theorem phiK_span_prime_ge (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    p ^ Fintype.card ι ≤ phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) +
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
  classical
  have hbij := gridElt_bijective b p hp.pos (K := K)
  letI : Fintype (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) := Fintype.ofBijective _ hbij
  have hcard : Fintype.card (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) = p ^ Fintype.card ι := by
    rw [← Nat.card_eq_fintype_card]; exact card_quot_span_nat b p hp.pos
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}))) (fun x => IsUnit x)
  rw [Finset.card_univ, hcard] at hsplit
  have hunits : phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) = (univ.filter fun x : 𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)} => IsUnit x).card := by
    unfold phiK; exact card_units_eq_filter _
  have hnon : (univ.filter fun x : 𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)} => ¬ IsUnit x).card ≤
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
    have hgrid : ((grid ι p).filter fun r => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r))).card ≤
        Fintype.card ι * p ^ (Fintype.card ι - 1) := by
      convert card_nonunit_grid_le b p hp
    refine le_trans ?_ hgrid
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
      (f := fun r => Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r)))
    intro x hx
    obtain ⟨⟨r, hr⟩, rfl⟩ := hbij.2 x
    refine Finset.mem_image.2 ⟨r, ?_, rfl⟩
    exact Finset.mem_filter.2 ⟨hr, by simpa using hx⟩
  omega


theorem phiK_span_mul (a c : ℕ) (h : Nat.Coprime a c) :
    phiK (Ideal.span {(((a * c : ℕ) : ℤ) : 𝓞 K)}) =
      phiK (Ideal.span {((a : ℤ) : 𝓞 K)}) * phiK (Ideal.span {((c : ℤ) : 𝓞 K)}) := by
  have hcop : IsCoprime (Ideal.span {((a : ℤ) : 𝓞 K)}) (Ideal.span {((c : ℤ) : 𝓞 K)}) := by
    rw [Ideal.isCoprime_span_singleton_iff]
    have hz : IsCoprime (a : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.2 h
    simpa using hz.map (Int.castRingHom (𝓞 K))
  have hmul : Ideal.span {(((a * c : ℕ) : ℤ) : 𝓞 K)} =
      Ideal.span {((a : ℤ) : 𝓞 K)} * Ideal.span {((c : ℤ) : 𝓞 K)} := by
    rw [Ideal.span_singleton_mul_span_singleton]; push_cast; rfl
  unfold phiK
  rw [hmul, Nat.card_congr ((Units.mapEquiv (Ideal.quotientMulEquivQuotientProd _ _ hcop).toMulEquiv)
    |>.toEquiv), Nat.card_congr (MulEquiv.prodUnits.toEquiv), Nat.card_prod]

lemma phiK_span_one : phiK (Ideal.span {(((1 : ℕ) : ℤ) : 𝓞 K)}) = 1 := by
  unfold phiK
  have h : Ideal.span {(((1 : ℕ) : ℤ) : 𝓞 K)} = ⊤ := by simp
  rw [h]
  haveI : Subsingleton (𝓞 K ⧸ (⊤ : Ideal (𝓞 K))) := Ideal.Quotient.subsingleton_iff.2 rfl
  exact Nat.card_unique


theorem phiK_span_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    phiK (Ideal.span {(((∏ p ∈ S, p : ℕ) : ℤ) : 𝓞 K)}) =
      ∏ p ∈ S, phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by
  induction S using Finset.induction with
  | empty => simpa using phiK_span_one (K := K)
  | insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes (hS q (Finset.mem_insert_self _ _))
        (hS p (Finset.mem_insert_of_mem hp))).2 (fun h => hq (h ▸ hp))
    rw [phiK_span_mul q _ hcop, ih fun p hp => hS p (Finset.mem_insert_of_mem hp)]

lemma phiK_span_pos (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) :
    0 < phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by
  unfold phiK
  haveI : Finite (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) :=
    Finite.of_surjective _ (gridElt_bijective b p hp).2
  haveI : Finite (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)})ˣ := Finite.of_injective _ Units.val_injective
  exact Nat.card_pos


lemma pow_div_phiK_prime_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((p : ℝ) ^ Fintype.card ι / phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) ≤
      if 2 * Fintype.card ι ≤ p then Real.exp (2 * (Fintype.card ι / (p : ℝ)))
      else (p : ℝ) ^ Fintype.card ι) := by
  set n := Fintype.card ι
  have hφ := phiK_span_pos b p hp.pos (K := K)
  have hφr : (0 : ℝ) < phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by exact_mod_cast hφ
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs with h2n
  · have hge := phiK_span_prime_ge b p hp (K := K)
    have hge' : (p : ℝ) ^ n * (1 - n / (p : ℝ)) ≤ phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn]; simp; exact_mod_cast hφ
      have : ((p ^ n : ℕ) : ℝ) ≤ (phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) : ℝ) + n * (p : ℝ) ^ (n - 1) := by
        exact_mod_cast hge
      have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have : (p : ℝ) ^ n * (1 - n / (p : ℝ)) = (p : ℝ) ^ n - n * (p : ℝ) ^ (n - 1) := by
        rw [mul_sub, mul_one, hpow]; field_simp
      push_cast at *
      linarith
    have ht : (n : ℝ) / p ≤ 1 / 2 := by
      rw [div_le_iff₀ hpr]
      have : (2 * n : ℝ) ≤ p := by exact_mod_cast h2n
      linarith
    have ht0 : (0 : ℝ) ≤ n / p := by positivity
    have h1 : 0 < 1 - (n : ℝ) / p := by linarith
    calc (p : ℝ) ^ n / phiK (Ideal.span {((p : ℤ) : 𝓞 K)})
        ≤ (p : ℝ) ^ n / ((p : ℝ) ^ n * (1 - n / (p : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hge'
      _ = (1 - n / (p : ℝ))⁻¹ := by field_simp
      _ ≤ _ := inv_one_sub_le_exp _ ht0 ht
  · rw [div_le_iff₀ hφr]
    have : (1 : ℝ) ≤ phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by exact_mod_cast hφ
    nlinarith [pow_pos hpr n]



theorem pow_div_phiK_prod_le (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (K₀ : ℕ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p < 2 ^ K₀) :
    (((∏ p ∈ S, p : ℕ) : ℝ) ^ Fintype.card ι /
        phiK (Ideal.span {(((∏ p ∈ S, p : ℕ) : ℤ) : 𝓞 K)})) ≤
      ((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀))) := by
  classical
  set n := Fintype.card ι
  rw [phiK_span_prod S fun p hp => (hS p hp).1]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  have hloc : ∀ p ∈ S, (p : ℝ) ^ n / (phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) : ℝ) ≤
      if 2 * n ≤ p then Real.exp (2 * (n / (p : ℝ))) else (2 * n : ℝ) ^ n := by
    intro p hp
    have h := pow_div_phiK_prime_le b p (hS p hp).1 (K := K)
    split_ifs at h ⊢ with h2
    · exact h
    · refine h.trans (pow_le_pow_left₀ (by positivity) ?_ n)
      have : (p : ℝ) < 2 * n := by exact_mod_cast (not_le.1 h2)
      linarith
  have hnn : ∀ p ∈ S, 0 ≤ (p : ℝ) ^ n / (phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) : ℝ) :=
    fun p _ => by positivity
  simp only [Int.cast_natCast] at hloc hnn ⊢
  calc ∏ p ∈ S, (p : ℝ) ^ n / (phiK (Ideal.span {(p : 𝓞 K)}) : ℝ)
      ≤ ∏ p ∈ S, (if 2 * n ≤ p then Real.exp (2 * (n / (p : ℝ))) else (2 * n : ℝ) ^ n) :=
        Finset.prod_le_prod hnn hloc
    _ = (∏ p ∈ S.filter (fun p => 2 * n ≤ p), Real.exp (2 * (n / (p : ℝ)))) *
          ∏ p ∈ S.filter (fun p => ¬ 2 * n ≤ p), (2 * n : ℝ) ^ n := Finset.prod_ite _ _
    _ ≤ Real.exp (n * (8 * (1 + Real.log K₀))) * ((2 * n : ℝ) ^ n) ^ (2 * n) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · rw [← Real.exp_sum]
          apply Real.exp_le_exp.2
          have hsum := sum_inv_primes_lt_two_pow K₀
          have hsub : ∑ p ∈ S.filter (fun p => 2 * n ≤ p), (1 / (p : ℝ)) ≤
              ∑ p ∈ (Finset.range (2 ^ K₀)).filter Nat.Prime, (1 / (p : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              have hp' := (Finset.mem_filter.1 hp).1
              exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hS p hp').2, (hS p hp').1⟩
            · intro _ _ _; positivity
          have e : ∑ p ∈ S.filter (fun p => 2 * n ≤ p), 2 * ((n : ℝ) / p) =
              2 * n * ∑ p ∈ S.filter (fun p => 2 * n ≤ p), (1 / (p : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          rw [e]
          have hn0 : (0 : ℝ) ≤ n := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (hsub.trans hsum) hn0]
        · rw [Finset.prod_const]
          apply pow_le_pow_right₀
          · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            exact one_le_pow₀ (by linarith)
          · have : (S.filter (fun p => ¬ 2 * n ≤ p)) ⊆ Finset.range (2 * n) := by
              intro p hp
              exact Finset.mem_range.2 (not_le.1 (Finset.mem_filter.1 hp).2)
            exact (Finset.card_le_card this).trans (by rw [Finset.card_range])
    _ = _ := by ring

end ManinKP.PrimeAP3
end
end

-- === M72 14: Mathproof.Manin72Full.DischargePrimeAP3CramerBounds ===
section
section










namespace ManinKP.PrimeAP3

open NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma primorialLt_pos (Q : ℝ) : 0 < primorialLt Q := by
  unfold primorialLt
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos

lemma phiK_span_nat_le (b : Basis ι ℤ (𝓞 K)) (m : ℕ) (hm : 0 < m) :
    phiK (Ideal.span {((m : ℤ) : 𝓞 K)}) ≤ m ^ Fintype.card ι := by
  rw [← card_quot_span_nat b m hm]
  haveI hfin : Finite (𝓞 K ⧸ Ideal.span {((m : ℤ) : 𝓞 K)}) := by
    apply Nat.finite_of_card_ne_zero
    rw [card_quot_span_nat b m hm]; positivity
  unfold phiK
  exact Nat.card_le_card_of_injective _ Units.val_injective

lemma finrank_eq_card (b : Basis ι ℤ (𝓞 K)) : finrank ℚ K = Fintype.card ι := by
  rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b]

lemma cramerA_nonneg (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) : 0 ≤ cramerA Q a x := by
  unfold cramerA
  split_ifs
  · have := dedekindZeta_residue_pos K
    positivity
  · exact le_rfl


theorem res_inv_le_cramerA (b : Basis ι ℤ (𝓞 K)) (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K)
    (hx : Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a = a) :
    (dedekindZeta_residue K)⁻¹ ≤ cramerA Q a x := by
  unfold cramerA
  rw [if_pos hx]
  have hres := dedekindZeta_residue_pos K
  have hP := primorialLt_pos Q
  have hphi := phiK_span_nat_le b (primorialLt Q) hP (K := K)
  simp only [Int.cast_natCast] at hphi
  have hphipos : 0 < phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) := by
    have := phiK_span_pos b (primorialLt Q) hP (K := K)
    simpa only [Int.cast_natCast] using this
  rw [finrank_eq_card b]
  have h1 : (1 : ℝ) ≤ (primorialLt Q : ℝ) ^ Fintype.card ι /
      (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ) := by
    rw [one_le_div (by exact_mod_cast hphipos)]
    exact_mod_cast hphi
  have h0 : 0 ≤ (dedekindZeta_residue K)⁻¹ := inv_nonneg.2 hres.le
  exact le_mul_of_one_le_right h0 h1



theorem cramerA_le (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (K₀ : ℕ) (Q : ℝ)
    (hQ : Q ≤ 2 ^ K₀) (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    cramerA Q a x ≤ (dedekindZeta_residue K)⁻¹ *
      (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by
  have hres := dedekindZeta_residue_pos K
  have hC : 0 ≤ (dedekindZeta_residue K)⁻¹ *
      (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by positivity
  unfold cramerA
  split_ifs with hx
  · rw [finrank_eq_card b]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hres.le)
    set S := (Finset.range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q) with hS
    have hprim : primorialLt Q = ∏ p ∈ S, p := rfl
    have hSb : ∀ p ∈ S, p.Prime ∧ p < 2 ^ K₀ := by
      intro p hp
      obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.1 hp
      refine ⟨hp1, ?_⟩
      have : (p : ℝ) < 2 ^ K₀ := lt_of_lt_of_le hp2 hQ
      exact_mod_cast this
    have h := pow_div_phiK_prod_le b hn K₀ S hSb (K := K)
    rw [← hprim] at h
    simpa only [Int.cast_natCast] using h
  · exact hC

end ManinKP.PrimeAP3
end
end

-- === M72 15: Mathproof.Manin72Full.Kai.Pointwise ===
section
section






namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma vonMangoldtK_nonneg (c : Ideal (𝓞 K)) : 0 ≤ vonMangoldtK c := by
  unfold vonMangoldtK; split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_refl _

lemma vonMangoldtA_nonneg (a : Ideal (𝓞 K)) (x : 𝓞 K) : 0 ≤ vonMangoldtA a x := by
  unfold vonMangoldtA; split_ifs
  · exact vonMangoldtK_nonneg _
  · exact le_refl _

lemma vonMangoldtA_le_log {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (x : 𝓞 K) :
    vonMangoldtA a x ≤ Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold vonMangoldtA
  split_ifs with h
  · have hJ : Ideal.span {x} = a * h.choose := h.choose_spec
    unfold vonMangoldtK
    split_ifs with h'
    · obtain ⟨_, hp0, m, hm, hJm⟩ := h'.choose_spec
      have hn0 : Ideal.absNorm h'.choose ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have ha0 : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have hle : Ideal.absNorm h'.choose ≤ Ideal.absNorm (Ideal.span {x}) := by
        have e1 := congrArg Ideal.absNorm hJ
        have e2 := congrArg Ideal.absNorm hJm
        rw [map_mul] at e1
        rw [map_pow] at e2
        rw [e1, e2]
        calc Ideal.absNorm h'.choose ≤ Ideal.absNorm h'.choose ^ m :=
              Nat.le_self_pow (by omega) _
          _ ≤ Ideal.absNorm a * Ideal.absNorm h'.choose ^ m :=
              Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha0)
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast hle)
    · exact Real.log_natCast_nonneg _
  · exact Real.log_natCast_nonneg _

lemma place_le_canNorm' (w : InfinitePlace K) (x : K) : w x ≤ canNorm x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove w.embedding


lemma absNorm_span_le' (x : 𝓞 K) (R : ℝ) (hx : canNorm (x : K) ≤ R) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ R ^ finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) = |Algebra.norm ℚ (x : K)| := by
    rw [Nat.cast_natAbs, ← Algebra.coe_norm_int]
    simp only [Rat.cast_abs, Int.cast_abs, Rat.cast_intCast]
  rw [h1, ← prod_eq_abs_norm, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun w _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) ((place_le_canNorm' w _).trans hx) _

lemma canNorm_pt_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (CK : ℝ)
    (hβ : NormLengthCompatible CK β) (hCK : 1 < CK) (N : ℝ) (hN : 0 ≤ N) (v : ι → ℤ)
    (hv : v ∈ boxZ N) :
    canNorm ((pt β v : 𝓞 K) : K) ≤
      CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) * N := by
  have h := (hβ ⟨pt β v, pt_mem β v⟩).2
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold basisSupNorm
  have hb : ∀ i, |(β.repr ⟨pt β v, pt_mem β v⟩ i : ℝ)| ≤ N := by
    intro i
    rw [repr_pt]
    have := mem_boxZ.1 hv i
    have h2 : (|v i| : ℝ) ≤ ⌊N⌋ := by exact_mod_cast this
    rw [← Int.cast_abs] at h2 ⊢
    exact h2.trans (Int.floor_le N)
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iSup_of_isEmpty]; exact hN
  · exact ciSup_le hb


theorem pointwise_bound {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (CK : ℝ)
    (hCK : 1 < CK) (hβ : NormLengthCompatible CK β) :
    ∃ CM D : ℝ, 0 ≤ CM ∧ 1 ≤ D ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ Q : ℝ,
      Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ v ∈ boxZ N, |lam β v - cram Q β v| ≤ CM * Real.log N ^ D := by
  set nK := finrank ℚ K with hnK
  set b := RingOfIntegers.basis K
  have hn : 1 ≤ Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    rw [← finrank_eq_card b]; exact Module.finrank_pos
  set n' := Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K))
  set c1 := CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) with hc1
  have ha1 : (1 : ℝ) ≤ Ideal.absNorm a := by
    have : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hc1 : 1 ≤ c1 := by
    have : (1 : ℝ) ≤ (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) :=
      Real.one_le_rpow ha1 (by positivity)
    nlinarith
  set W := (dedekindZeta_residue K)⁻¹ * (((2 * n' : ℝ) ^ n') ^ (2 * n')) *
    Real.exp (n' * (8 * (1 + Real.log 3))) with hW
  have hres := dedekindZeta_residue_pos K
  have hW0 : 0 ≤ W := by positivity
  set D : ℝ := 8 * n' + 1
  refine ⟨nK * (Real.log c1 + 1) + W, D, by
    have := Real.log_nonneg hc1; positivity, by have : (0 : ℝ) ≤ 8 * n' := by positivity
                                                linarith, ?_⟩
  intro N hN Q hQ v hv
  have hN1 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hN
  set ℓ := Real.log N with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
  have hℓD : ℓ ≤ ℓ ^ D := by
    conv_lhs => rw [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by
      have : (0 : ℝ) ≤ 8 * n' := by positivity
      linarith)
  -- Λ side
  have hlam0 : 0 ≤ lam β v := vonMangoldtA_nonneg _ _
  have hlam : lam β v ≤ nK * (Real.log c1 + 1) * ℓ := by
    have hR : canNorm ((pt β v : 𝓞 K) : K) ≤ c1 * N :=
      canNorm_pt_le β CK hβ hCK N (by linarith) v hv
    have hA := absNorm_span_le' (pt β v) (c1 * N) hR
    have hpos : 0 < c1 * N := by positivity
    have h1 : lam β v ≤ Real.log ((c1 * N) ^ nK) := by
      refine (vonMangoldtA_le_log ha (pt β v)).trans ?_
      rcases (Nat.eq_zero_or_pos (Ideal.absNorm (Ideal.span {pt β v}))) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (one_le_pow₀ (by nlinarith))
      · exact Real.log_le_log (by exact_mod_cast h0) hA
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h1
    have hc0 := Real.log_nonneg hc1
    have : Real.log c1 + ℓ ≤ (Real.log c1 + 1) * ℓ := by nlinarith
    calc lam β v ≤ nK * (Real.log c1 + ℓ) := h1
      _ ≤ nK * ((Real.log c1 + 1) * ℓ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  -- Cramér side
  have hcr0 : 0 ≤ cram Q β v := cramerA_nonneg _ _ _
  set K₀ := ⌈2 * ℓ⌉₊
  have hK₀ : (2 * ℓ : ℝ) ≤ K₀ := Nat.le_ceil _
  have hQK : Q ≤ 2 ^ K₀ := by
    have h1 : ℓ ^ ((1 : ℝ) / 3) ≤ ℓ := by
      conv_rhs => rw [← Real.rpow_one ℓ]
      exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
    have h2 : Real.exp ℓ ≤ (2 : ℝ) ^ K₀ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.2
      have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at this ⊢; linarith
      nlinarith
    exact hQ.le.trans ((Real.exp_le_exp.2 h1).trans h2)
  have hcr := cramerA_le b hn K₀ Q hQK a (pt β v)
  have hK₀pos : (0 : ℝ) < K₀ := by linarith
  have hlogK : Real.log K₀ ≤ Real.log 3 + Real.log ℓ := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    apply Real.log_le_log hK₀pos
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ by linarith)
    linarith
  have hexp : Real.exp (n' * (8 * (1 + Real.log K₀))) ≤
      Real.exp (n' * (8 * (1 + Real.log 3))) * ℓ ^ (8 * (n' : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ n' := by positivity
    nlinarith
  have hcram : cram Q β v ≤ W * ℓ ^ D := by
    have hle : ℓ ^ (8 * (n' : ℝ)) ≤ ℓ ^ D :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    calc cram Q β v ≤ (dedekindZeta_residue K)⁻¹ * (((2 * n' : ℝ) ^ n') ^ (2 * n') *
          Real.exp (n' * (8 * (1 + Real.log K₀)))) := hcr
      _ ≤ (dedekindZeta_residue K)⁻¹ * (((2 * n' : ℝ) ^ n') ^ (2 * n') *
          (Real.exp (n' * (8 * (1 + Real.log 3))) * ℓ ^ (8 * (n' : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
              (inv_nonneg.2 hres.le)
      _ = W * ℓ ^ (8 * (n' : ℝ)) := by rw [hW]; ring
      _ ≤ W * ℓ ^ D := mul_le_mul_of_nonneg_left hle hW0
  have hlamD : lam β v ≤ nK * (Real.log c1 + 1) * ℓ ^ D := by
    refine hlam.trans (mul_le_mul_of_nonneg_left hℓD ?_)
    have := Real.log_nonneg hc1; positivity
  have habs : |lam β v - cram Q β v| ≤ lam β v + cram Q β v :=
    abs_le.2 ⟨by linarith, by linarith⟩
  calc |lam β v - cram Q β v| ≤ lam β v + cram Q β v := habs
    _ ≤ nK * (Real.log c1 + 1) * ℓ ^ D + W * ℓ ^ D := add_le_add hlamD hcram
    _ = _ := by ring

end ManinKP.Kai
end
end

-- === M72 16: Mathproof.Manin72Full.Kai.BoxDetectChar ===
section
section










namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eval_factor_mul (k : ℤ) (t : ℝ) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b / (‖a * b‖ : ℂ)) ^ k * Complex.exp (Complex.I * ((t * Real.log ‖a * b‖ : ℝ) : ℂ)) =
      ((a / (‖a‖ : ℂ)) ^ k * Complex.exp (Complex.I * ((t * Real.log ‖a‖ : ℝ) : ℂ))) *
      ((b / (‖b‖ : ℂ)) ^ k * Complex.exp (Complex.I * ((t * Real.log ‖b‖ : ℝ) : ℂ))) := by
  have ha' : (‖a‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 ha
  have hb' : (‖b‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hb
  rw [norm_mul, Real.log_mul ha' hb']
  have e1 : a * b / ((‖a‖ * ‖b‖ : ℝ) : ℂ) = (a / (‖a‖ : ℂ)) * (b / (‖b‖ : ℂ)) := by
    push_cast; field_simp
  rw [e1, mul_zpow]
  have e2 : Complex.I * ((t * (Real.log ‖a‖ + Real.log ‖b‖) : ℝ) : ℂ) =
      Complex.I * ((t * Real.log ‖a‖ : ℝ) : ℂ) + Complex.I * ((t * Real.log ‖b‖ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e2, Complex.exp_add]; ring


theorem InfType.eval_mul (T : InfType K) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    T.eval (x * y) = T.eval x * T.eval y := by
  unfold InfType.eval
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_mul]
  exact eval_factor_mul _ _ _ _ ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)


theorem InfType.norm_eval (T : InfType K) (x : K) (hx : x ≠ 0) : ‖T.eval x‖ = 1 := by
  unfold InfType.eval
  rw [norm_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  have h0 : w.embedding x ≠ 0 := (map_ne_zero _).2 hx
  have hn : ‖w.embedding x / (‖w.embedding x‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 h0)]
  rw [norm_mul, norm_zpow, hn, one_zpow, one_mul, Complex.norm_exp_I_mul_ofReal]


theorem idealVal_eq_of_span {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (hU : UnitTwisted β Φ T) (J : Ideal (𝓞 K)) (x : 𝓞 K) (hx0 : x ≠ 0)
    (hx : Ideal.span {x} = a * J) : idealVal β Φ T J = heckeVal β Φ T x := by
  have hP : (a * J).IsPrincipal := ⟨⟨x, hx.symm⟩⟩
  unfold idealVal
  rw [dif_pos hP]
  have hgspan := @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ (a * J) hP
  obtain ⟨u, hu⟩ : Associated x (@Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hP) := by
    rw [← Ideal.span_singleton_eq_span_singleton]; exact hx.trans hgspan.symm
  have hxa : x ∈ a := by
    have h1 : x ∈ a * J := hx ▸ Ideal.mem_span_singleton_self x
    exact Ideal.mul_le_left (I := a) (J := J) h1
  rw [← hu, mul_comm]
  exact hU u x hxa hx0


noncomputable def idealOf (a : Ideal (𝓞 K)) (x : 𝓞 K) : Ideal (𝓞 K) :=
  open Classical in
  if h : ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J then h.choose else ⊥

lemma vonMangoldtK_bot : vonMangoldtK (⊥ : Ideal (𝓞 K)) = 0 := by
  unfold vonMangoldtK
  rw [dif_neg]
  rintro ⟨p, _, hp0, m, hm, hpm⟩
  have : p ^ m ≠ ⊥ := pow_ne_zero _ hp0
  exact this hpm.symm

lemma vonMangoldtA_eq (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    vonMangoldtA a x = vonMangoldtK (idealOf a x) := by
  unfold vonMangoldtA idealOf
  split_ifs with h
  · rfl
  · exact vonMangoldtK_bot.symm

lemma span_eq_idealOf {a : Ideal (𝓞 K)} {x : 𝓞 K} {J : Ideal (𝓞 K)}
    (hx : Ideal.span {x} = a * J) : Ideal.span {x} = a * idealOf a x := by
  have h : ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J := ⟨J, hx⟩
  unfold idealOf; rw [dif_pos h]; exact h.choose_spec

lemma idealOf_eq {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {x : 𝓞 K} {J : Ideal (𝓞 K)}
    (hx : Ideal.span {x} = a * J) : idealOf a x = J := by
  have h1 := span_eq_idealOf hx
  rw [hx] at h1
  exact (mul_left_cancel₀ ha h1).symm



theorem sum_vonMangoldtA_fold {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (P : Finset (𝓞 K))
    (hP : ∀ x ∈ P, ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J) (f : 𝓞 K → ℂ) :
    ∑ x ∈ P, (vonMangoldtA a x : ℂ) * f x =
      ∑ J ∈ P.image (idealOf a), (vonMangoldtK J : ℂ) *
        ∑ x ∈ P.filter (fun x => Ideal.span {x} = a * J), f x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := idealOf a) (t := P.image (idealOf a))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum]
  have hfil : P.filter (fun x => idealOf a x = J) = P.filter (fun x => Ideal.span {x} = a * J) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, rfl⟩
      obtain ⟨J', hJ'⟩ := hP x hx
      exact ⟨hx, span_eq_idealOf hJ'⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, idealOf_eq ha h⟩
  rw [← hfil]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [vonMangoldtA_eq, (Finset.mem_filter.1 hx).2]

end ManinKP.Kai
end
end

-- === M72 17: Mathproof.Manin72Full.Kai.BoxFourierAvg ===
section
section



















namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma BoxFourier.unit_coe_ne_zero (η : (𝓞 K)ˣ) : ((η : 𝓞 K) : K) ≠ 0 :=
  RingOfIntegers.coe_ne_zero_iff.2 η.ne_zero

lemma BoxFourier.resPart_of_mem {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) {x : 𝓞 K}
    (hx : x ∈ a) : resPart β Φ x = Φ (fun i => β.repr ⟨x, hx⟩ i) := by
  unfold resPart; simp only [dif_pos hx]

lemma BoxFourier.pt_repr {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {x : 𝓞 K} (hx : x ∈ a) :
    pt β (fun i => β.repr ⟨x, hx⟩ i) = x := by
  have h : β.equivFun.symm (fun i => β.repr ⟨x, hx⟩ i) = ⟨x, hx⟩ := by
    have h0 : (fun i => β.repr ⟨x, hx⟩ i) = β.equivFun ⟨x, hx⟩ := rfl
    rw [h0, LinearEquiv.symm_apply_apply]
  unfold pt; rw [h]

lemma BoxFourier.pt_add_zsmul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) (m : ℤ) :
    pt β (v + m • w) = pt β v + m • pt β w := by
  unfold pt
  rw [map_add, map_smul]
  rfl

lemma BoxFourier.resPart_add_zsmul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} {Φ : (ι → ℤ) → ℂ}
    (hΦ : QPeriodic q Φ) {x y : 𝓞 K} (hx : x ∈ a) (hy : y ∈ a) :
    resPart β Φ (x + (q : ℤ) • y) = resPart β Φ x := by
  have hy' : (q : ℤ) • y ∈ a := zsmul_mem hy _
  have hxy : x + (q : ℤ) • y ∈ a := add_mem hx hy'
  rw [BoxFourier.resPart_of_mem β Φ hxy, BoxFourier.resPart_of_mem β Φ hx]
  have h1 : (⟨x + (q : ℤ) • y, hxy⟩ : a) = ⟨x, hx⟩ + (q : ℤ) • (⟨y, hy⟩ : a) := Subtype.ext rfl
  have h2 : (fun i => β.repr ⟨x + (q : ℤ) • y, hxy⟩ i) =
      (fun i => β.repr ⟨x, hx⟩ i) + (q : ℤ) • (fun i => β.repr ⟨y, hy⟩ i) := by
    funext i
    rw [h1, map_add, map_smul]
    simp
  rw [h2]; exact hΦ _ _

lemma BoxFourier.norm_resPart_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {Φ : (ι → ℤ) → ℂ}
    (hΦ : ∀ v, ‖Φ v‖ ≤ 1) (x : 𝓞 K) : ‖resPart β Φ x‖ ≤ 1 := by
  unfold resPart; split_ifs
  · exact hΦ _
  · simp


def SubgroupTwisted {a : Ideal (𝓞 K)} (H : Subgroup (𝓞 K)ˣ) (β : Basis ι ℤ a)
    (Φ : (ι → ℤ) → ℂ) (T : InfType K) : Prop :=
  ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ x : 𝓞 K, x ∈ a → x ≠ 0 →
    heckeVal β Φ T ((h : 𝓞 K) * x) = heckeVal β Φ T x


def IsUnitTransversal (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ) : Prop :=
  ∀ u : (𝓞 K)ˣ, ∃! η : (𝓞 K)ˣ, η ∈ R ∧ η⁻¹ * u ∈ H


noncomputable def unitAvg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (R : Finset (𝓞 K)ˣ)
    (Φ : (ι → ℤ) → ℂ) (T : InfType K) : (ι → ℤ) → ℂ :=
  fun v => ∑ η ∈ R, T.eval ((η : 𝓞 K) : K) * resPart β Φ ((η : 𝓞 K) * pt β v)

theorem qPeriodic_unitAvg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (R : Finset (𝓞 K)ˣ) {q : ℕ}
    {Φ : (ι → ℤ) → ℂ} (hΦ : QPeriodic q Φ) (T : InfType K) :
    QPeriodic q (unitAvg β R Φ T) := by
  intro v w
  unfold unitAvg
  refine Finset.sum_congr rfl fun η _ => ?_
  have h : (η : 𝓞 K) * pt β (v + (q : ℤ) • w) =
      (η : 𝓞 K) * pt β v + (q : ℤ) • ((η : 𝓞 K) * pt β w) := by
    rw [BoxFourier.pt_add_zsmul, mul_add, mul_smul_comm]
  rw [h, BoxFourier.resPart_add_zsmul β hΦ (a.mul_mem_left _ (pt_mem β v)) (a.mul_mem_left _ (pt_mem β w))]

theorem norm_unitAvg_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (R : Finset (𝓞 K)ˣ)
    {Φ : (ι → ℤ) → ℂ} (hΦ : ∀ v, ‖Φ v‖ ≤ 1) (T : InfType K) (v : ι → ℤ) :
    ‖unitAvg β R Φ T v‖ ≤ (R.card : ℝ) := by
  unfold unitAvg
  calc ‖∑ η ∈ R, T.eval ((η : 𝓞 K) : K) * resPart β Φ ((η : 𝓞 K) * pt β v)‖
      ≤ ∑ η ∈ R, ‖T.eval ((η : 𝓞 K) : K) * resPart β Φ ((η : 𝓞 K) * pt β v)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ η ∈ R, (1 : ℝ) := Finset.sum_le_sum fun η _ => by
        rw [norm_mul, T.norm_eval _ (BoxFourier.unit_coe_ne_zero η), one_mul]
        exact BoxFourier.norm_resPart_le β hΦ _
    _ = (R.card : ℝ) := by simp


theorem heckeVal_unitAvg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (R : Finset (𝓞 K)ˣ)
    (Φ : (ι → ℤ) → ℂ) (T : InfType K) {x : 𝓞 K} (hx : x ∈ a) (hx0 : x ≠ 0) :
    heckeVal β (unitAvg β R Φ T) T x = ∑ η ∈ R, heckeVal β Φ T ((η : 𝓞 K) * x) := by
  unfold heckeVal
  rw [BoxFourier.resPart_of_mem β _ hx]
  show (∑ η ∈ R, T.eval ((η : 𝓞 K) : K) *
      resPart β Φ ((η : 𝓞 K) * pt β (fun i => β.repr ⟨x, hx⟩ i))) * T.eval (x : K) = _
  rw [BoxFourier.pt_repr β hx, Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hx0' : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx0
  have hc : ((((η : 𝓞 K) * x : 𝓞 K)) : K) = ((η : 𝓞 K) : K) * (x : K) := map_mul _ _ _
  rw [hc, T.eval_mul _ _ (BoxFourier.unit_coe_ne_zero η) hx0']; ring


theorem sum_transversal_mul {a : Ideal (𝓞 K)} {H : Subgroup (𝓞 K)ˣ} {R : Finset (𝓞 K)ˣ}
    (hR : IsUnitTransversal H R) (f : 𝓞 K → ℂ)
    (hf : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 → f ((h : 𝓞 K) * y) = f y)
    (ε : (𝓞 K)ˣ) {x : 𝓞 K} (hx : x ∈ a) (hx0 : x ≠ 0) :
    ∑ η ∈ R, f ((η : 𝓞 K) * ((ε : 𝓞 K) * x)) = ∑ η ∈ R, f ((η : 𝓞 K) * x) := by
  classical
  choose σ hσ hσu using hR
  have key : ∀ η ∈ R, f ((η : 𝓞 K) * ((ε : 𝓞 K) * x)) =
      f (((σ (η * ε) : (𝓞 K)ˣ) : 𝓞 K) * x) := by
    intro η _
    have h1 := (hσ (η * ε)).2
    have h2 := hf _ h1 (((σ (η * ε) : (𝓞 K)ˣ) : 𝓞 K) * x) (a.mul_mem_left _ hx)
      (mul_ne_zero (Units.ne_zero _) hx0)
    have h3 : ((((σ (η * ε))⁻¹ * (η * ε) : (𝓞 K)ˣ)) : 𝓞 K) * ((σ (η * ε) : (𝓞 K)ˣ) : 𝓞 K) =
        (η : 𝓞 K) * (ε : 𝓞 K) := by
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [mul_comm, mul_inv_cancel_left]
    have h4 : (η : 𝓞 K) * ((ε : 𝓞 K) * x) =
        ((((σ (η * ε))⁻¹ * (η * ε) : (𝓞 K)ˣ)) : 𝓞 K) * (((σ (η * ε) : (𝓞 K)ˣ) : 𝓞 K) * x) := by
      linear_combination (-x) * h3
    rw [h4]; exact h2
  rw [Finset.sum_congr rfl key]
  have hinj : Set.InjOn (fun η => σ (η * ε)) (R : Set (𝓞 K)ˣ) := by
    intro η hη η' hη' he
    have he' : σ (η * ε) = σ (η' * ε) := he
    have h1 := (hσ (η * ε)).2
    have h2 := (hσ (η' * ε)).2
    rw [← he'] at h2
    have h3 : η⁻¹ * η' ∈ H := by
      have h5 := H.mul_mem (H.inv_mem h1) h2
      have e : ((σ (η * ε))⁻¹ * (η * ε))⁻¹ * ((σ (η * ε))⁻¹ * (η' * ε)) = η⁻¹ * η' := by
        rw [inv_mul_eq_div, mul_div_mul_left_eq_div, mul_div_mul_right_eq_div, inv_mul_eq_div]
      rwa [e] at h5
    have e1 := hσu η' η ⟨hη, h3⟩
    have e2 := hσu η' η' ⟨hη', by rw [inv_mul_cancel]; exact H.one_mem⟩
    exact e1.trans e2.symm
  have himg : R.image (fun η => σ (η * ε)) = R :=
    Finset.eq_of_subset_of_card_le
      (fun ρ hρ => by
        obtain ⟨η, _, rfl⟩ := Finset.mem_image.1 hρ
        exact (hσ _).1)
      (by rw [Finset.card_image_of_injOn hinj])
  have hs := Finset.sum_image (f := fun ρ : (𝓞 K)ˣ => f ((ρ : 𝓞 K) * x))
    (s := R) (g := fun η => σ (η * ε)) (fun x hx y hy h => hinj hx hy h)
  rw [himg] at hs
  exact hs.symm


theorem unitTwisted_unitAvg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {H : Subgroup (𝓞 K)ˣ}
    {R : Finset (𝓞 K)ˣ} (hR : IsUnitTransversal H R) {Φ : (ι → ℤ) → ℂ} {T : InfType K}
    (hT : SubgroupTwisted H β Φ T) : UnitTwisted β (unitAvg β R Φ T) T := by
  intro ε x hx hx0
  rw [heckeVal_unitAvg β R Φ T (a.mul_mem_left _ hx) (mul_ne_zero ε.ne_zero hx0),
    heckeVal_unitAvg β R Φ T hx hx0]
  exact sum_transversal_mul hR (heckeVal β Φ T) hT ε hx hx0

open Classical in


noncomputable def orbitVal (a : Ideal (𝓞 K)) (R : Finset (𝓞 K)ˣ) (f : 𝓞 K → ℂ)
    (J : Ideal (𝓞 K)) : ℂ :=
  if h : (a * J).IsPrincipal then
    ∑ η ∈ R, f ((η : 𝓞 K) * @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) h)
  else 0


theorem orbitVal_eq_of_span {a : Ideal (𝓞 K)} {H : Subgroup (𝓞 K)ˣ} {R : Finset (𝓞 K)ˣ}
    (hR : IsUnitTransversal H R) (f : 𝓞 K → ℂ)
    (hf : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 → f ((h : 𝓞 K) * y) = f y)
    (J : Ideal (𝓞 K)) (x : 𝓞 K) (hx0 : x ≠ 0) (hx : Ideal.span {x} = a * J) :
    orbitVal a R f J = ∑ η ∈ R, f ((η : 𝓞 K) * x) := by
  have hP : (a * J).IsPrincipal := ⟨⟨x, hx.symm⟩⟩
  unfold orbitVal
  rw [dif_pos hP]
  have hgspan := @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ (a * J) hP
  obtain ⟨u, hu⟩ : Associated x (@Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hP) := by
    rw [← Ideal.span_singleton_eq_span_singleton]; exact hx.trans hgspan.symm
  have hxa : x ∈ a := by
    have h1 : x ∈ a * J := hx ▸ Ideal.mem_span_singleton_self x
    exact Ideal.mul_le_left (I := a) (J := J) h1
  rw [← hu, mul_comm x (u : 𝓞 K)]
  exact sum_transversal_mul hR f hf u hxa hx0

lemma BoxFourier.resPart_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℂ) (Φ : (ι → ℤ) → ℂ) (x : 𝓞 K) :
    resPart β (fun v => m * Φ v) x = m * resPart β Φ x := by
  unfold resPart; split_ifs <;> simp

lemma BoxFourier.heckeVal_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℂ) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (x : 𝓞 K) :
    heckeVal β (fun v => m * Φ v) T x = m * heckeVal β Φ T x := by
  unfold heckeVal; rw [BoxFourier.resPart_smul]; ring

lemma BoxFourier.idealVal_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℂ) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (J : Ideal (𝓞 K)) :
    idealVal β (fun v => m * Φ v) T J = m * idealVal β Φ T J := by
  unfold idealVal; split_ifs
  · exact BoxFourier.heckeVal_smul β m Φ T _
  · simp

lemma BoxFourier.heckeSum_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℂ) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (X : ℝ) :
    heckeSum β (fun v => m * Φ v) T X = m * heckeSum β Φ T X := by
  unfold heckeSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [BoxFourier.idealVal_smul]; ring

lemma BoxFourier.genAvg_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (m : ℂ) (Φ : (ι → ℤ) → ℂ) :
    genAvg β q (fun v => m * Φ v) = m * genAvg β q Φ := by
  unfold genAvg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma BoxFourier.heckeMain_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (m : ℂ) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (X : ℝ) :
    heckeMain β q (fun v => m * Φ v) T X = m * heckeMain β q Φ T X := by
  unfold heckeMain
  split_ifs with h
  · rw [BoxFourier.genAvg_smul]; ring
  · simp




theorem sum_heckeSum_unitAvg {κ : Type*} {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    (R : Finset (𝓞 K)ˣ) (Φ : (ι → ℤ) → ℂ) (s : Finset κ) (Tf : κ → InfType K) (c : κ → ℂ)
    (X : ℝ) :
    ∑ k ∈ s, c k * heckeSum β (unitAvg β R Φ (Tf k)) (Tf k) X =
      ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) *
        orbitVal a R (fun x => resPart β Φ x * ∑ k ∈ s, c k * (Tf k).eval (x : K)) J := by
  unfold heckeSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hJ : J = ⊥
  · subst hJ
    simp [vonMangoldtK_bot]
  by_cases hP : (a * J).IsPrincipal
  · have hg : @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hP ∈ a :=
      Ideal.mul_le_left (I := a) (J := J)
        (@Submodule.IsPrincipal.generator_mem _ _ _ _ _ (a * J) hP)
    have hg0 : @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hP ≠ 0 := by
      intro h0
      have hbot : a * J = ⊥ :=
        (@Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _ _ _ _ _ (a * J) hP).2 h0
      rcases mul_eq_zero.1 hbot with h | h
      · exact ha h
      · exact hJ h
    unfold idealVal orbitVal
    simp only [dif_pos hP]
    simp only [heckeVal_unitAvg β R Φ _ hg hg0]
    unfold heckeVal
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · unfold idealVal orbitVal
    simp [dif_neg hP]






theorem detector_heckeSum_error (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      ∀ Φ : (ι → ℤ) → ℂ, QPeriodic q Φ → (∀ v, ‖Φ v‖ ≤ 1) →
      ∀ (κ : Type) (s : Finset κ) (Tf : κ → InfType K) (c : κ → ℂ),
        (∀ k ∈ s, (Tf k).size ≤ Real.log X ^ B ∧ SubgroupTwisted H β Φ (Tf k)) →
        ‖∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) *
            orbitVal a R (fun x => resPart β Φ x * ∑ k ∈ s, c k * (Tf k).eval (x : K)) J -
          ∑ k ∈ s, c k * heckeMain β q (unitAvg β R Φ (Tf k)) (Tf k) X‖ ≤
          C * (R.card : ℝ) * (∑ k ∈ s, ‖c k‖) * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, h⟩ := hH K a ha β A B hA hB
  refine ⟨max C 0, max X₀ 1, le_max_right _ _,
    fun X hX q hq hqB H R hR Φ hΦ hΦ1 κ s Tf c hT => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : (1 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hE : 0 ≤ X * Real.log X ^ (-A) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hlog _)
  have hRpos : 0 < (R.card : ℝ) := by
    obtain ⟨η, ⟨hη, _⟩, _⟩ := hR 1
    exact_mod_cast Finset.card_pos.2 ⟨η, hη⟩
  have each : ∀ T : InfType K, T.size ≤ Real.log X ^ B → SubgroupTwisted H β Φ T →
      ‖heckeSum β (unitAvg β R Φ T) T X - heckeMain β q (unitAvg β R Φ T) T X‖ ≤
        (R.card : ℝ) * (C * X * Real.log X ^ (-A)) := by
    intro T hTs hTt
    have hm : ‖(((R.card : ℝ) : ℂ))⁻¹‖ = (R.card : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
    have hb := h X hX0 q hq hqB (fun v => (((R.card : ℝ) : ℂ))⁻¹ * unitAvg β R Φ T v) T
      (fun v w => by
        show (((R.card : ℝ) : ℂ))⁻¹ * _ = (((R.card : ℝ) : ℂ))⁻¹ * _
        rw [qPeriodic_unitAvg β R hΦ T v w])
      (fun v => by
        rw [norm_mul, hm, inv_mul_le_iff₀ hRpos, mul_one]
        exact norm_unitAvg_le β R hΦ1 T v)
      (fun ε x hx hx0 => by
        rw [BoxFourier.heckeVal_smul, BoxFourier.heckeVal_smul,
          unitTwisted_unitAvg β hR hTt ε x hx hx0])
      hTs
    rw [BoxFourier.heckeSum_smul, BoxFourier.heckeMain_smul, ← mul_sub, norm_mul, hm,
      inv_mul_le_iff₀ hRpos] at hb
    exact hb
  have hC : C * X * Real.log X ^ (-A) ≤ max C 0 * (X * Real.log X ^ (-A)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hE
  rw [← sum_heckeSum_unitAvg ha β R Φ s Tf c X, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ s, (c k * heckeSum β (unitAvg β R Φ (Tf k)) (Tf k) X -
          c k * heckeMain β q (unitAvg β R Φ (Tf k)) (Tf k) X)‖
      ≤ ∑ k ∈ s, ‖c k * heckeSum β (unitAvg β R Φ (Tf k)) (Tf k) X -
          c k * heckeMain β q (unitAvg β R Φ (Tf k)) (Tf k) X‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, ‖c k‖ * ((R.card : ℝ) * (max C 0 * (X * Real.log X ^ (-A)))) :=
        Finset.sum_le_sum fun k hk => by
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_left
            ((each (Tf k) (hT k hk).1 (hT k hk).2).trans
              (mul_le_mul_of_nonneg_left hC hRpos.le)) (norm_nonneg _)
    _ = max C 0 * (R.card : ℝ) * (∑ k ∈ s, ‖c k‖) * X * Real.log X ^ (-A) := by
        rw [← Finset.sum_mul]; ring

end ManinKP.Kai
end
end

-- === M72 18: Mathproof.Manin72Full.Kai.BoxUnitsGroup ===
section
section















namespace ManinKP.Kai

open NumberField NumberField.Units Finset

variable (K : Type*) [Field K] [NumberField K]


noncomputable def fundProd (n : Fin (rank K) → ℤ) : (𝓞 K)ˣ := ∏ i, fundSystem K i ^ n i

lemma fundProd_add (n m : Fin (rank K) → ℤ) :
    fundProd K (n + m) = fundProd K n * fundProd K m := by
  unfold fundProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add _ _ _

lemma fundProd_zero : fundProd K 0 = 1 := by simp [fundProd]

lemma fundProd_neg (n : Fin (rank K) → ℤ) : fundProd K (-n) = (fundProd K n)⁻¹ := by
  unfold fundProd
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_neg _ _


lemma fundProd_unique {ζ ζ' : (𝓞 K)ˣ} (hζ : ζ ∈ torsion K) (hζ' : ζ' ∈ torsion K)
    {n m : Fin (rank K) → ℤ} (h : ζ * fundProd K n = ζ' * fundProd K m) : ζ = ζ' ∧ n = m := by
  obtain ⟨p, _, hu⟩ := exist_unique_eq_mul_prod K (ζ * fundProd K n)
  have h1 := hu (⟨ζ, hζ⟩, n) rfl
  have h2 := hu (⟨ζ', hζ'⟩, m) h
  have h3 : ((⟨ζ, hζ⟩ : torsion K), n) = ((⟨ζ', hζ'⟩ : torsion K), m) := h1.trans h2.symm
  exact ⟨congrArg (fun p : torsion K × (Fin (rank K) → ℤ) => (p.1 : (𝓞 K)ˣ)) h3,
    congrArg Prod.snd h3⟩


def unitPowSubgroup (e : ℕ) : Subgroup (𝓞 K)ˣ where
  carrier := {u | ∃ n : Fin (rank K) → ℤ, u = fundProd K ((e : ℤ) • n)}
  mul_mem' := by
    rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
    exact ⟨n + m, by rw [smul_add, fundProd_add]⟩
  one_mem' := ⟨0, by rw [smul_zero, fundProd_zero]⟩
  inv_mem' := by
    rintro _ ⟨n, rfl⟩
    exact ⟨-n, by rw [smul_neg, fundProd_neg]⟩

lemma mem_unitPowSubgroup {e : ℕ} {u : (𝓞 K)ˣ} :
    u ∈ unitPowSubgroup K e ↔ ∃ n : Fin (rank K) → ℤ, u = fundProd K ((e : ℤ) • n) := Iff.rfl

lemma torsion_finite : ((torsion K : Subgroup (𝓞 K)ˣ) : Set (𝓞 K)ˣ).Finite :=
  Set.finite_coe_iff.mp (inferInstanceAs (Finite (torsion K)))

open Classical in

noncomputable def unitTransversal (e : ℕ) : Finset (𝓞 K)ˣ :=
  ((torsion_finite K).toFinset ×ˢ
      Fintype.piFinset (fun _ : Fin (rank K) => Finset.range e)).image
    (fun p => p.1 * fundProd K (fun i => (p.2 i : ℤ)))


theorem isUnitTransversal_unitPow {e : ℕ} (he : 0 < e) :
    IsUnitTransversal (unitPowSubgroup K e) (unitTransversal K e) := by
  classical
  have he' : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  have hepos : (0 : ℤ) < e := by exact_mod_cast he
  intro u
  obtain ⟨⟨ζ, n⟩, hu, -⟩ := exist_unique_eq_mul_prod K u
  have hu' : u = (ζ : (𝓞 K)ˣ) * fundProd K n := hu
  have hm0 : ∀ i, 0 ≤ n i % (e : ℤ) := fun i => Int.emod_nonneg _ he'
  have hmlt : ∀ i, n i % (e : ℤ) < e := fun i => Int.emod_lt_of_pos _ hepos
  have hn : n = (fun i => (((n i % (e : ℤ)).toNat : ℕ) : ℤ)) + (e : ℤ) • (fun i => n i / (e : ℤ)) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.toNat_of_nonneg (hm0 i)]
    exact (Int.emod_add_mul_ediv (n i) e).symm
  have hsplit : u = ((ζ : (𝓞 K)ˣ) * fundProd K (fun i => (((n i % (e : ℤ)).toNat : ℕ) : ℤ))) *
      fundProd K ((e : ℤ) • (fun i => n i / (e : ℤ))) := by
    rw [mul_assoc, ← fundProd_add, ← hn]; exact hu'
  refine ⟨(ζ : (𝓞 K)ˣ) * fundProd K (fun i => (((n i % (e : ℤ)).toNat : ℕ) : ℤ)), ⟨?_, ?_⟩, ?_⟩
  · refine Finset.mem_image.2 ⟨((ζ : (𝓞 K)ˣ), fun i => (n i % (e : ℤ)).toNat), ?_, rfl⟩
    refine Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 ζ.2, ?_⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
    show (n i % (e : ℤ)).toNat < e
    have := hmlt i
    have h0 := hm0 i
    omega
  · refine ⟨fun i => n i / (e : ℤ), ?_⟩
    rw [inv_mul_eq_iff_eq_mul]; exact hsplit
  · rintro η' ⟨hη'R, k', hk'⟩
    obtain ⟨⟨ζ', m'⟩, hp, rfl⟩ := Finset.mem_image.1 hη'R
    obtain ⟨hζ', hm'⟩ := Finset.mem_product.1 hp
    have hζ'' : ζ' ∈ torsion K := (Set.Finite.mem_toFinset _).1 hζ'
    have hm'lt : ∀ i, m' i < e := fun i => Finset.mem_range.1 (Fintype.mem_piFinset.1 hm' i)
    have hu2 : u = ζ' * fundProd K ((fun i => (m' i : ℤ)) + (e : ℤ) • k') := by
      rw [fundProd_add, ← mul_assoc, ← hk', mul_inv_cancel_left]
    obtain ⟨hζeq, hneq⟩ := fundProd_unique K ζ.2 hζ'' (hu'.symm.trans hu2)
    have hmi : ∀ i, (m' i : ℤ) = n i % (e : ℤ) := by
      intro i
      have h1 : n i = (m' i : ℤ) + (e : ℤ) * k' i := by
        rw [hneq]; simp
      rw [h1, Int.add_mul_emod_self_left]
      exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hm'lt i)).symm
    show ζ' * fundProd K (fun i => (m' i : ℤ)) = _
    rw [← hζeq]
    congr 2
    funext i
    rw [Int.toNat_of_nonneg (hm0 i)]
    exact hmi i


theorem card_unitTransversal (e : ℕ) :
    (unitTransversal K e).card = torsionOrder K * e ^ rank K := by
  classical
  unfold unitTransversal
  rw [Finset.card_image_of_injOn, Finset.card_product, Fintype.card_piFinset]
  · have h1 : (torsion_finite K).toFinset.card = torsionOrder K :=
      (Nat.card_eq_card_finite_toFinset (torsion_finite K)).symm
    rw [h1]
    simp
  · rintro ⟨ζ, m⟩ hp ⟨ζ', m'⟩ hp' h
    have hζ : ζ ∈ torsion K :=
      (Set.Finite.mem_toFinset _).1 (Finset.mem_product.1 (Finset.mem_coe.1 hp)).1
    have hζ' : ζ' ∈ torsion K :=
      (Set.Finite.mem_toFinset _).1 (Finset.mem_product.1 (Finset.mem_coe.1 hp')).1
    obtain ⟨h1, h2⟩ := fundProd_unique K hζ hζ' h
    refine Prod.ext h1 (funext fun i => ?_)
    have := congrFun h2 i
    exact_mod_cast this


noncomputable def unitExp_box (q : ℕ) : ℕ :=
  2 * Nat.card (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)})ˣ

lemma finite_quot_natCast {q : ℕ} (hq : 1 ≤ q) : Finite (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) :=
  (Ideal.absNorm_ne_zero_iff _).1 (by
    rw [Ideal.absNorm_span_natCast]
    exact pow_ne_zero _ (by omega))

theorem unitExp_pos {q : ℕ} (hq : 1 ≤ q) : 0 < unitExp_box K q := by
  have := finite_quot_natCast K hq
  unfold unitExp_box
  have : 0 < Nat.card (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)})ˣ := Nat.card_pos
  omega

theorem unitExp_le {q : ℕ} (hq : 1 ≤ q) :
    unitExp_box K q ≤ 2 * q ^ Module.finrank ℤ (𝓞 K) := by
  have := finite_quot_natCast K hq
  unfold unitExp_box
  have h1 : Nat.card (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)})ˣ ≤
      Nat.card (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) :=
    Nat.card_le_card_of_injective Units.val Units.val_injective
  have h2 : Nat.card (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) = q ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast (S := 𝓞 K) q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  omega

theorem even_unitExp (q : ℕ) : Even (unitExp_box K q) := ⟨_, two_mul _⟩


theorem unitPow_congr (q : ℕ) (h : (𝓞 K)ˣ) (hh : h ∈ unitPowSubgroup K (unitExp_box K q)) :
    ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y := by
  obtain ⟨n, rfl⟩ := hh
  set π : (𝓞 K)ˣ →* (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)})ˣ :=
    Units.map (Ideal.Quotient.mk (Ideal.span {(q : 𝓞 K)}) : 𝓞 K →* _) with hπ
  have h1 : π (fundProd K ((unitExp_box K q : ℤ) • n)) = 1 := by
    unfold fundProd
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [map_zpow]
    show π (fundSystem K i) ^ ((unitExp_box K q : ℤ) * n i) = 1
    rw [zpow_mul, zpow_natCast]
    unfold unitExp_box
    rw [mul_comm 2, pow_mul, pow_card_eq_one', one_pow, one_zpow]
  have h2 : (Ideal.Quotient.mk (Ideal.span {(q : 𝓞 K)}))
      ((fundProd K ((unitExp_box K q : ℤ) • n) : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
    have := congrArg Units.val h1
    simpa [hπ] using this
  have h3 : ((fundProd K ((unitExp_box K q : ℤ) • n) : (𝓞 K)ˣ) : 𝓞 K) - 1 ∈
      Ideal.span {(q : 𝓞 K)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h2, map_one, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h3
  refine ⟨y, ?_⟩
  have hy' : ((fundProd K ((unitExp_box K q : ℤ) • n) : (𝓞 K)ˣ) : 𝓞 K) = 1 + (q : 𝓞 K) * y := by
    rw [mul_comm, hy]; ring
  rw [hy', zsmul_eq_mul, Int.cast_natCast]

end ManinKP.Kai
end
end

-- === M72 19: Mathproof.Manin72Full.Kai.BoxFourierFund ===
section
section










namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma BoxFourier.exists_span_eq_mul {a : Ideal (𝓞 K)} {x : 𝓞 K} (hx : x ∈ a) :
    ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J := by
  have h : Ideal.span {x} ≤ a := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hx
  exact Ideal.dvd_iff_le.2 h

lemma BoxFourier.span_unit_mul (u : (𝓞 K)ˣ) (x : 𝓞 K) :
    Ideal.span {(u : 𝓞 K) * x} = Ideal.span {x} :=
  Ideal.span_singleton_mul_left_unit u.isUnit x


theorem subgroupTwisted_of_eval_one {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ}
    {Φ : (ι → ℤ) → ℂ} (hΦ : QPeriodic q Φ) {H : Subgroup (𝓞 K)ˣ} {T : InfType K}
    (hq : ∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y)
    (hT : ∀ h : (𝓞 K)ˣ, h ∈ H → T.eval ((h : 𝓞 K) : K) = 1) : SubgroupTwisted H β Φ T := by
  intro h hh x hx hx0
  obtain ⟨y, hy⟩ := hq h hh
  unfold heckeVal
  have e1 : (h : 𝓞 K) * x = x + (q : ℤ) • (y * x) := by
    rw [hy, add_mul, one_mul, smul_mul_assoc]
  have e2 : ((((h : 𝓞 K) * x : 𝓞 K)) : K) = ((h : 𝓞 K) : K) * (x : K) := map_mul _ _ _
  rw [e2, T.eval_mul _ _ (BoxFourier.unit_coe_ne_zero h) (RingOfIntegers.coe_ne_zero_iff.2 hx0),
    hT h hh, one_mul, e1, BoxFourier.resPart_add_zsmul β hΦ hx (a.mul_mem_left _ hx)]


theorem sum_fundamental_eq_orbit {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {H : Subgroup (𝓞 K)ˣ}
    {R : Finset (𝓞 K)ˣ} (hR : IsUnitTransversal H R) (X : ℝ) (P : Finset (𝓞 K))
    (hP1 : ∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X)
    (hP2 : ∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
      ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P)
    (F : 𝓞 K → ℂ)
    (hF : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 → F ((h : 𝓞 K) * y) = F y) :
    ∑ x ∈ P, (vonMangoldtA a x : ℂ) * F x =
      ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) * orbitVal a R F J := by
  classical
  rw [sum_vonMangoldtA_fold ha P (fun x hx => BoxFourier.exists_span_eq_mul (hP1 x hx).1) F]
  have hsubset : P.image (idealOf a) ⊆ idealsUpTo K X :=
    Finset.image_subset_iff.2 (fun x hx => (hP1 x hx).2.2)
  have hinner : ∀ J ∈ P.image (idealOf a),
      ∑ x ∈ P.filter (fun x => Ideal.span {x} = a * J), F x = orbitVal a R F J := by
    intro J hJ
    obtain ⟨x0, hx0P, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨hx0a, hx00, hx0X⟩ := hP1 x0 hx0P
    have hspan0 : Ideal.span {x0} = a * idealOf a x0 :=
      span_eq_idealOf (BoxFourier.exists_span_eq_mul hx0a).choose_spec
    rw [orbitVal_eq_of_span hR F hF (idealOf a x0) x0 hx00 hspan0]
    symm
    have hspanη : ∀ η : (𝓞 K)ˣ, Ideal.span {(η : 𝓞 K) * x0} = a * idealOf a x0 := fun η => by
      rw [BoxFourier.span_unit_mul]; exact hspan0
    have hη : ∀ η : (𝓞 K)ˣ, ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * ((η : 𝓞 K) * x0) ∈ P :=
      fun η => hP2 ((η : 𝓞 K) * x0) (a.mul_mem_left _ hx0a) (mul_ne_zero η.ne_zero hx00)
        (by rw [idealOf_eq ha (hspanη η)]; exact hx0X)
    choose τ hτ hτu using hη
    refine Finset.sum_bij (fun η _ => ((τ η : (𝓞 K)ˣ) : 𝓞 K) * ((η : 𝓞 K) * x0)) ?_ ?_ ?_ ?_
    · intro η _
      refine Finset.mem_filter.2 ⟨(hτ η).2, ?_⟩
      rw [BoxFourier.span_unit_mul]; exact hspanη η
    · intro η hηR η' hη'R he
      have he' : ((τ η * η : (𝓞 K)ˣ) : 𝓞 K) * x0 = ((τ η' * η' : (𝓞 K)ˣ) : 𝓞 K) * x0 := by
        rw [Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]; exact he
      have he2 : τ η * η = τ η' * η' := Units.ext (mul_right_cancel₀ hx00 he')
      have h3 : η⁻¹ * η' ∈ H := by
        have h5 := H.mul_mem (hτ η).1 (H.inv_mem (hτ η').1)
        have e : τ η * (τ η')⁻¹ = η⁻¹ * η' := by
          rw [← div_eq_mul_inv, inv_mul_eq_div, div_eq_div_iff_mul_eq_mul]
          exact he2.trans (mul_comm _ _)
        rwa [e] at h5
      obtain ⟨ρ, _, hρu⟩ := hR η'
      have e1 := hρu η ⟨hηR, h3⟩
      have e2 := hρu η' ⟨hη'R, by rw [inv_mul_cancel]; exact H.one_mem⟩
      exact e1.trans e2.symm
    · intro x hx
      obtain ⟨hxP, hxs⟩ := Finset.mem_filter.1 hx
      obtain ⟨u, hu⟩ : Associated x0 x := by
        rw [← Ideal.span_singleton_eq_span_singleton]; exact hspan0.trans hxs.symm
      obtain ⟨η, ⟨hηR, hηH⟩, _⟩ := hR u
      have hx' : (((η⁻¹ * u : (𝓞 K)ˣ)) : 𝓞 K) * ((η : 𝓞 K) * x0) = x := by
        have hu' : η⁻¹ * u * η = u := by rw [mul_comm η⁻¹ u, inv_mul_cancel_right]
        rw [← mul_assoc, ← Units.val_mul, hu', mul_comm]; exact hu
      have hτη : η⁻¹ * u = τ η := hτu η (η⁻¹ * u) ⟨hηH, by rw [hx']; exact hxP⟩
      exact ⟨η, hηR, by rw [← hτη]; exact hx'⟩
    · intro η _
      exact (hF _ (hτ η).1 _ (a.mul_mem_left _ hx0a) (mul_ne_zero η.ne_zero hx00)).symm
  rw [Finset.sum_congr rfl (fun J hJ => by rw [hinner J hJ])]
  refine Finset.sum_subset hsubset (fun J hJ hJn => ?_)
  by_cases hJ0 : J = ⊥
  · subst hJ0
    simp [vonMangoldtK_bot]
  by_cases hPr : (a * J).IsPrincipal
  · exfalso
    have hgs : Ideal.span {@Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hPr} = a * J :=
      @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ (a * J) hPr
    have hga : @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hPr ∈ a :=
      Ideal.mul_le_left (I := a) (J := J)
        (@Submodule.IsPrincipal.generator_mem _ _ _ _ _ (a * J) hPr)
    have hg0 : @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hPr ≠ 0 := by
      intro h0
      have hbot : a * J = ⊥ :=
        (@Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _ _ _ _ _ (a * J) hPr).2 h0
      rcases mul_eq_zero.1 hbot with h | h
      · exact ha h
      · exact hJ0 h
    obtain ⟨h, ⟨_, hmem⟩, _⟩ := hP2 _ hga hg0 (by rw [idealOf_eq ha hgs]; exact hJ)
    apply hJn
    refine Finset.mem_image.2 ⟨_, hmem, ?_⟩
    exact idealOf_eq ha (by rw [BoxFourier.span_unit_mul]; exact hgs)
  · unfold orbitVal
    simp [dif_neg hPr]

end ManinKP.Kai
end
end

-- === M72 20: Mathproof.Manin72Full.Kai.BoxFourierFejer ===
section
section



















namespace ManinKP.Kai

open MeasureTheory AddCircle TauCeti


noncomputable def fejerSmooth (N : ℕ) (S : Set UnitAddCircle) (θ : UnitAddCircle) : ℝ :=
  ∫ u in S, fejerKernel N (θ - u) ∂haarAddCircle


noncomputable def fejerCoeff (N : ℕ) (S : Set UnitAddCircle) (m : ℤ) : ℂ :=
  (N : ℂ)⁻¹ * ∫ u in S, fourier (-m) u ∂haarAddCircle

namespace BoxFourier

lemma continuous_fejer_sub (N : ℕ) (θ : UnitAddCircle) :
    Continuous fun u : UnitAddCircle => fejerKernel N (θ - u) :=
  (continuous_fejerKernel N).comp (continuous_const.sub continuous_id)

lemma integrable_fejer_sub (N : ℕ) (θ : UnitAddCircle) :
    Integrable (fun u : UnitAddCircle => fejerKernel N (θ - u)) haarAddCircle :=
  (continuous_fejer_sub N θ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_fejer_sub (N : ℕ) (hN : 0 < N) (θ : UnitAddCircle) :
    ∫ u : UnitAddCircle, fejerKernel N (θ - u) ∂haarAddCircle = 1 := by
  have : (haarAddCircle : Measure UnitAddCircle).IsNegInvariant := inferInstance
  rw [integral_sub_left_eq_self (fun v : UnitAddCircle => fejerKernel N v) haarAddCircle θ]
  exact integral_fejerKernel N hN

lemma setIntegral_fejer_le (N : ℕ) (hN : 0 < N) {S : Set UnitAddCircle} (hS : MeasurableSet S)
    (θ : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u ∈ S, δ ≤ ‖fourier 1 (θ - u) - 1‖) :
    ∫ u in S, fejerKernel N (θ - u) ∂haarAddCircle ≤ 4 / (N * δ ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpt : ∀ u ∈ S, fejerKernel N (θ - u) ≤ 4 / (N * δ ^ 2) := by
    intro u hu
    have hd := h u hu
    have hne : fourier 1 (θ - u) ≠ 1 := by
      intro he
      rw [he, sub_self, norm_zero] at hd
      linarith
    refine (fejerKernel_le N _ hne).trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hd 2) hNpos.le)
  calc ∫ u in S, fejerKernel N (θ - u) ∂haarAddCircle
      ≤ ∫ _u in S, (4 / (N * δ ^ 2) : ℝ) ∂haarAddCircle :=
        setIntegral_mono_on (integrable_fejer_sub N θ).integrableOn
          (integrable_const _).integrableOn hS hpt
    _ ≤ ∫ _u : UnitAddCircle, (4 / (N * δ ^ 2) : ℝ) ∂haarAddCircle :=
        setIntegral_le_integral (integrable_const _)
          (Filter.Eventually.of_forall fun _ => by positivity)
    _ = 4 / (N * δ ^ 2) := by simp

lemma fourier_sub_arg (n : ℤ) (θ u : UnitAddCircle) :
    fourier n (θ - u) = fourier n θ * fourier (-n) u := by
  rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add,
    Circle.coe_mul, neg_smul, smul_neg]

end BoxFourier

theorem fejerSmooth_nonneg (N : ℕ) (S : Set UnitAddCircle) (θ : UnitAddCircle) :
    0 ≤ fejerSmooth N S θ :=
  integral_nonneg fun _ => fejerKernel_nonneg N _

theorem fejerSmooth_le_one (N : ℕ) (hN : 0 < N) (S : Set UnitAddCircle) (θ : UnitAddCircle) :
    fejerSmooth N S θ ≤ 1 := by
  unfold fejerSmooth
  exact (setIntegral_le_integral (BoxFourier.integrable_fejer_sub N θ)
    (Filter.Eventually.of_forall fun _ => fejerKernel_nonneg N _)).trans
    (le_of_eq (BoxFourier.integral_fejer_sub N hN θ))


theorem one_sub_le_fejerSmooth (N : ℕ) (hN : 0 < N) {S : Set UnitAddCircle}
    (hS : MeasurableSet S) (θ : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u, ‖fourier 1 (θ - u) - 1‖ < δ → u ∈ S) :
    1 - 4 / (N * δ ^ 2) ≤ fejerSmooth N S θ := by
  have hsplit := integral_add_compl hS (BoxFourier.integrable_fejer_sub N θ)
  rw [BoxFourier.integral_fejer_sub N hN θ] at hsplit
  have hc : ∫ u in Sᶜ, fejerKernel N (θ - u) ∂haarAddCircle ≤ 4 / (N * δ ^ 2) :=
    BoxFourier.setIntegral_fejer_le N hN hS.compl θ hδ (fun u hu => by
      by_contra hlt
      exact hu (h u (not_le.1 hlt)))
  unfold fejerSmooth
  linarith


theorem fejerSmooth_le_of_far (N : ℕ) (hN : 0 < N) {S : Set UnitAddCircle}
    (hS : MeasurableSet S) (θ : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u ∈ S, δ ≤ ‖fourier 1 (θ - u) - 1‖) :
    fejerSmooth N S θ ≤ 4 / (N * δ ^ 2) :=
  BoxFourier.setIntegral_fejer_le N hN hS θ hδ h


theorem fejerSmooth_eq_sum (N : ℕ) (S : Set UnitAddCircle) (θ : UnitAddCircle) :
    (fejerSmooth N S θ : ℂ) = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      fejerCoeff N S ((i : ℤ) - j) * fourier ((i : ℤ) - j) θ := by
  unfold fejerSmooth fejerCoeff
  rw [← integral_complex_ofReal]
  have hint : ∀ m : ℤ, Integrable (fun u : UnitAddCircle => (fourier m u : ℂ))
      ((haarAddCircle : Measure UnitAddCircle).restrict S) := fun m =>
    ((fourier m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).restrict
  have h1 : ∀ u : UnitAddCircle, ((fejerKernel N (θ - u) : ℝ) : ℂ) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((N : ℂ)⁻¹ * fourier ((i : ℤ) - j) θ) * fourier (-((i : ℤ) - j)) u := by
    intro u
    rw [ofReal_fejerKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BoxFourier.fourier_sub_arg]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hint _).const_mul _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hint _).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; ring


theorem norm_fejerCoeff_le (N : ℕ) (S : Set UnitAddCircle) (m : ℤ) :
    ‖fejerCoeff N S m‖ ≤ (N : ℝ)⁻¹ := by
  unfold fejerCoeff
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∫ u in S, fourier (-m) u ∂(haarAddCircle : Measure UnitAddCircle)‖ ≤ 1 := by
    calc ‖∫ u in S, fourier (-m) u ∂(haarAddCircle : Measure UnitAddCircle)‖
        ≤ ∫ u in S, ‖fourier (-m) u‖ ∂(haarAddCircle : Measure UnitAddCircle) :=
          norm_integral_le_integral_norm _
      _ = ∫ _u in S, (1 : ℝ) ∂(haarAddCircle : Measure UnitAddCircle) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          show ‖fourier (-m) u‖ = 1
          rw [fourier_apply, Circle.norm_coe]
      _ ≤ ∫ _u : UnitAddCircle, (1 : ℝ) ∂haarAddCircle :=
          setIntegral_le_integral (integrable_const _)
            (Filter.Eventually.of_forall fun _ => zero_le_one)
      _ = 1 := by simp
  calc (N : ℝ)⁻¹ * ‖∫ u in S, fourier (-m) u ∂(haarAddCircle : Measure UnitAddCircle)‖
      ≤ (N : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (N : ℝ)⁻¹ := mul_one _


theorem fejerCoeff_zero (N : ℕ) (S : Set UnitAddCircle) :
    fejerCoeff N S 0 = (N : ℂ)⁻¹ * (((haarAddCircle : Measure UnitAddCircle).real S : ℝ) : ℂ) := by
  unfold fejerCoeff
  congr 1
  have h : ∀ u : UnitAddCircle, (fourier (-0) u : ℂ) = ((1 : ℝ) : ℂ) := fun u => by simp
  simp_rw [h]
  rw [integral_complex_ofReal, setIntegral_const]
  simp


theorem norm_fourier_sub_one (θ u : UnitAddCircle) :
    ‖fourier 1 (θ - u) - 1‖ = ‖(fourier 1 θ : ℂ) - fourier 1 u‖ := by
  have h1 : (fourier (-1) u : ℂ) * fourier 1 u = 1 := by
    rw [← fourier_add]; simp
  have hn : ‖(fourier (-1) u : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have h2 : (fourier 1 (θ - u) : ℂ) - 1 = fourier (-1) u * (fourier 1 θ - fourier 1 u) := by
    rw [BoxFourier.fourier_sub_arg, mul_sub, h1]; ring
  rw [h2, norm_mul, hn, one_mul]


theorem fourier_arg_eq_zpow (z : ℂ) (hz : ‖z‖ = 1) (m : ℤ) :
    (fourier m ((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) = z ^ m := by
  rw [fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : 2 * (Real.pi : ℂ) * Complex.I * m * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) /
      ((1 : ℝ) : ℂ) = (m : ℂ) * ((Complex.arg z : ℂ) * Complex.I) := by
    push_cast
    field_simp
  rw [e1, Complex.exp_int_mul]
  congr 1
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h


theorem exists_fourier_eq_zpow (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ θ : UnitAddCircle, ∀ m : ℤ, (fourier m θ : ℂ) = z ^ m :=
  ⟨_, fourier_arg_eq_zpow z hz⟩

end ManinKP.Kai
end
end

-- === M72 21: Mathproof.Manin72Full.Kai.BoxFourierType ===
section
section











namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]


def InfType.zsmul (T : InfType K) (m : ℤ) : InfType K :=
  ⟨fun w => m * T.k w, fun w => (m : ℝ) * T.t w⟩


def InfType.add (T T' : InfType K) : InfType K :=
  ⟨fun w => T.k w + T'.k w, fun w => T.t w + T'.t w⟩


theorem InfType.eval_zsmul (T : InfType K) (m : ℤ) (x : K) :
    (T.zsmul m).eval x = T.eval x ^ m := by
  unfold InfType.eval
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : Complex.I * ((((m : ℝ) * T.t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ) =
      (m : ℂ) * (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) := by
    push_cast; ring
  show (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (m * T.k w) *
      Complex.exp (Complex.I * ((((m : ℝ) * T.t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) =
    ((w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w *
      Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))) ^ m
  rw [e, mul_zpow, mul_comm m (T.k w), zpow_mul, Complex.exp_int_mul]


theorem InfType.eval_add (T T' : InfType K) (x : K) (hx : x ≠ 0) :
    (T.add T').eval x = T.eval x * T'.eval x := by
  unfold InfType.eval
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h0 : w.embedding x ≠ 0 := (map_ne_zero _).2 hx
  have hb : w.embedding x / (‖w.embedding x‖ : ℂ) ≠ 0 :=
    div_ne_zero h0 (by exact_mod_cast norm_ne_zero_iff.2 h0)
  have e : Complex.I * (((T.t w + T'.t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ) =
      Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ) +
        Complex.I * ((T'.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ) := by
    push_cast; ring
  show (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (T.k w + T'.k w) *
      Complex.exp (Complex.I * (((T.t w + T'.t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) =
    ((w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w *
      Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))) *
    ((w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T'.k w *
      Complex.exp (Complex.I * ((T'.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)))
  rw [e, zpow_add₀ hb, Complex.exp_add]; ring

theorem InfType.size_zsmul (T : InfType K) (m : ℤ) : (T.zsmul m).size = |(m : ℝ)| * T.size := by
  unfold InfType.size
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  show |((m * T.k w : ℤ) : ℝ)| + |(m : ℝ) * T.t w| = |(m : ℝ)| * (|(T.k w : ℝ)| + |T.t w|)
  rw [Int.cast_mul, abs_mul, abs_mul]; ring

theorem InfType.size_add_le (T T' : InfType K) : (T.add T').size ≤ T.size + T'.size := by
  unfold InfType.size
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  show |((T.k w + T'.k w : ℤ) : ℝ)| + |T.t w + T'.t w| ≤
    (|(T.k w : ℝ)| + |T.t w|) + (|(T'.k w : ℝ)| + |T'.t w|)
  rw [Int.cast_add]
  linarith [abs_add_le (T.k w : ℝ) (T'.k w : ℝ), abs_add_le (T.t w) (T'.t w)]




theorem fejerSmooth_eval (T : InfType K) (x : K) (hx : x ≠ 0) :
    ∃ θ : UnitAddCircle, (∀ m : ℤ, (fourier m θ : ℂ) = T.eval x ^ m) ∧
      ∀ (N : ℕ) (S : Set UnitAddCircle), (fejerSmooth N S θ : ℂ) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          fejerCoeff N S ((i : ℤ) - j) * (T.zsmul ((i : ℤ) - j)).eval x := by
  obtain ⟨θ, hθ⟩ := exists_fourier_eq_zpow (T.eval x) (T.norm_eval x hx)
  refine ⟨θ, hθ, fun N S => ?_⟩
  rw [fejerSmooth_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hθ, InfType.eval_zsmul]

end ManinKP.Kai
end
end

-- === M72 22: Mathproof.Manin72Full.Kai.BoxFourierCell ===
section
section
















namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def InfType.angle (T : InfType K) (x : K) : UnitAddCircle :=
  ((Complex.arg (T.eval x) / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem InfType.fourier_angle (T : InfType K) (x : K) (hx : x ≠ 0) (m : ℤ) :
    (fourier m (T.angle x) : ℂ) = T.eval x ^ m :=
  fourier_arg_eq_zpow _ (T.norm_eval x hx) m

theorem InfType.size_nonneg (T : InfType K) : 0 ≤ T.size := by
  unfold InfType.size
  exact Finset.sum_nonneg fun w _ => add_nonneg (abs_nonneg _) (abs_nonneg _)


def InfType.lin {d : ℕ} (T : Fin d → InfType K) (m : Fin d → ℤ) : InfType K :=
  ⟨fun w => ∑ j, m j * (T j).k w, fun w => ∑ j, (m j : ℝ) * (T j).t w⟩

lemma BoxFourier.zpow_sum₀ {α : Type*} {a : ℂ} (ha : a ≠ 0) (s : Finset α) (n : α → ℤ) :
    a ^ (∑ i ∈ s, n i) = ∏ i ∈ s, a ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]


theorem InfType.eval_lin {d : ℕ} (T : Fin d → InfType K) (m : Fin d → ℤ) (x : K) (hx : x ≠ 0) :
    (InfType.lin T m).eval x = ∏ j, (T j).eval x ^ m j := by
  have h1 : ∀ j, (T j).eval x ^ m j = ∏ w : InfinitePlace K,
      ((w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (T j).k w *
        Complex.exp (Complex.I * (((T j).t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))) ^ m j :=
    fun j => by
      unfold InfType.eval
      rw [Finset.prod_zpow]
  simp_rw [h1]
  rw [Finset.prod_comm]
  unfold InfType.eval
  refine Finset.prod_congr rfl fun w _ => ?_
  have h0 : w.embedding x ≠ 0 := (map_ne_zero _).2 hx
  have hb : w.embedding x / (‖w.embedding x‖ : ℂ) ≠ 0 :=
    div_ne_zero h0 (by exact_mod_cast norm_ne_zero_iff.2 h0)
  show (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (∑ j, m j * (T j).k w) *
      Complex.exp (Complex.I *
        (((∑ j, (m j : ℝ) * (T j).t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) =
    ∏ j, ((w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (T j).k w *
        Complex.exp (Complex.I * (((T j).t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))) ^ m j
  have e : Complex.I * (((∑ j, (m j : ℝ) * (T j).t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ) =
      ∑ j, (m j : ℂ) * (Complex.I * (((T j).t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) := by
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, Complex.exp_sum, BoxFourier.zpow_sum₀ hb, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_zpow, mul_comm (m j) ((T j).k w), zpow_mul, Complex.exp_int_mul]

theorem InfType.size_lin_le {d : ℕ} (T : Fin d → InfType K) (m : Fin d → ℤ) :
    (InfType.lin T m).size ≤ ∑ j, |(m j : ℝ)| * (T j).size := by
  unfold InfType.size
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  show |((∑ j, m j * (T j).k w : ℤ) : ℝ)| + |∑ j, (m j : ℝ) * (T j).t w| ≤
    ∑ j, |(m j : ℝ)| * (|((T j).k w : ℝ)| + |(T j).t w|)
  have h1 : |((∑ j, m j * (T j).k w : ℤ) : ℝ)| ≤ ∑ j, |(m j : ℝ)| * |((T j).k w : ℝ)| := by
    push_cast
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _))
  have h2 : |∑ j, (m j : ℝ) * (T j).t w| ≤ ∑ j, |(m j : ℝ)| * |(T j).t w| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _))
  calc |((∑ j, m j * (T j).k w : ℤ) : ℝ)| + |∑ j, (m j : ℝ) * (T j).t w|
      ≤ (∑ j, |(m j : ℝ)| * |((T j).k w : ℝ)|) + ∑ j, |(m j : ℝ)| * |(T j).t w| :=
        add_le_add h1 h2
    _ = ∑ j, |(m j : ℝ)| * (|((T j).k w : ℝ)| + |(T j).t w|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring


def cellIdx (d N : ℕ) : Finset (Fin d → ℕ × ℕ) :=
  Fintype.piFinset fun _ => Finset.range N ×ˢ Finset.range N


def cellFreq {d : ℕ} (f : Fin d → ℕ × ℕ) : Fin d → ℤ := fun j => ((f j).1 : ℤ) - (f j).2


noncomputable def cellCoeff {d : ℕ} (N : ℕ) (S : Fin d → Set UnitAddCircle)
    (f : Fin d → ℕ × ℕ) : ℂ :=
  ∏ j, fejerCoeff N (S j) (cellFreq f j)


theorem prod_fejerSmooth_eval {d : ℕ} (T : Fin d → InfType K) (N : ℕ)
    (S : Fin d → Set UnitAddCircle) (x : K) (hx : x ≠ 0) :
    ∏ j, (fejerSmooth N (S j) ((T j).angle x) : ℂ) =
      ∑ f ∈ cellIdx d N, cellCoeff N S f * (InfType.lin T (cellFreq f)).eval x := by
  have h1 : ∀ j, (fejerSmooth N (S j) ((T j).angle x) : ℂ) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        fejerCoeff N (S j) ((p.1 : ℤ) - p.2) * (T j).eval x ^ ((p.1 : ℤ) - p.2) := fun j => by
    rw [fejerSmooth_eq_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [InfType.fourier_angle (T j) x hx]
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, InfType.eval_lin T _ x hx]
  rfl

theorem sum_norm_cellCoeff_le {d : ℕ} (N : ℕ) (S : Fin d → Set UnitAddCircle) :
    ∑ f ∈ cellIdx d N, ‖cellCoeff N S f‖ ≤ (N : ℝ) ^ d := by
  have h1 : ∀ f : Fin d → ℕ × ℕ, ‖cellCoeff N S f‖ =
      ∏ j, ‖fejerCoeff N (S j) (((f j).1 : ℤ) - (f j).2)‖ := fun f => by
    unfold cellCoeff cellFreq
    rw [norm_prod]
  simp_rw [h1]
  unfold cellIdx
  rw [← Finset.prod_univ_sum
    (f := fun (j : Fin d) (p : ℕ × ℕ) => ‖fejerCoeff N (S j) ((p.1 : ℤ) - p.2)‖)]
  have h2 : ∀ j : Fin d, ∑ p ∈ Finset.range N ×ˢ Finset.range N,
      ‖fejerCoeff N (S j) ((p.1 : ℤ) - p.2)‖ ≤ (N : ℝ) := by
    intro j
    calc ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖fejerCoeff N (S j) ((p.1 : ℤ) - p.2)‖
        ≤ ∑ _p ∈ Finset.range N ×ˢ Finset.range N, (N : ℝ)⁻¹ :=
          Finset.sum_le_sum fun p _ => norm_fejerCoeff_le N (S j) _
      _ = (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul,
            Nat.cast_mul]
          by_cases hN : (N : ℝ) = 0
          · rw [hN]; simp
          · field_simp
  calc ∏ j : Fin d, ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        ‖fejerCoeff N (S j) ((p.1 : ℤ) - p.2)‖
      ≤ ∏ _j : Fin d, (N : ℝ) :=
        Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun p _ => norm_nonneg _)
          (fun j _ => h2 j)
    _ = (N : ℝ) ^ d := by simp

lemma BoxFourier.vonMangoldtK_mul_orbitVal_congr {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (R : Finset (𝓞 K)ˣ) {f g : 𝓞 K → ℂ} (hfg : ∀ x : 𝓞 K, x ≠ 0 → f x = g x)
    (J : Ideal (𝓞 K)) :
    (vonMangoldtK J : ℂ) * orbitVal a R f J = (vonMangoldtK J : ℂ) * orbitVal a R g J := by
  by_cases hJ : J = ⊥
  · subst hJ
    simp [vonMangoldtK_bot]
  congr 1
  unfold orbitVal
  split_ifs with hP
  · have hg0 : @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hP ≠ 0 := by
      intro h0
      have hbot : a * J = ⊥ :=
        (@Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _ _ _ _ _ (a * J) hP).2 h0
      rcases mul_eq_zero.1 hbot with h | h
      · exact ha h
      · exact hJ h
    exact Finset.sum_congr rfl fun η _ => hfg _ (mul_ne_zero η.ne_zero hg0)
  · rfl







theorem smooth_cell_heckeSum_error (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ Φ : (ι → ℤ) → ℂ, QPeriodic q Φ → (∀ v, ‖Φ v‖ ≤ 1) →
      ∀ (d : ℕ) (T : Fin d → InfType K),
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (T j).eval ((h : 𝓞 K) : K) = 1) →
      ∀ (N : ℕ) (S : Fin d → Set UnitAddCircle),
        (N : ℝ) * ∑ j, (T j).size ≤ Real.log X ^ B →
        ‖∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) *
            orbitVal a R (fun x => resPart β Φ x *
              ∏ j, (fejerSmooth N (S j) ((T j).angle (x : K)) : ℂ)) J -
          ∑ f ∈ cellIdx d N, cellCoeff N S f *
            heckeMain β q (unitAvg β R Φ (InfType.lin T (cellFreq f)))
              (InfType.lin T (cellFreq f)) X‖ ≤
          C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := detector_heckeSum_error hH K a ha β A B hA hB
  refine ⟨C, max X₀ 1, hC, fun X hX q hq hqB H R hR hHq Φ hΦ hΦ1 d T hT N S hN => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : (1 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hcond : ∀ f ∈ cellIdx d N, (InfType.lin T (cellFreq f)).size ≤ Real.log X ^ B ∧
      SubgroupTwisted H β Φ (InfType.lin T (cellFreq f)) := by
    intro f hf
    refine ⟨?_, ?_⟩
    · refine (InfType.size_lin_le T (cellFreq f)).trans (le_trans ?_ hN)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (T j).size_nonneg
      have hfj := Finset.mem_product.1 (Fintype.mem_piFinset.1 hf j)
      have h1 : (f j).1 < N := Finset.mem_range.1 hfj.1
      have h2 : (f j).2 < N := Finset.mem_range.1 hfj.2
      have h3 : |(((f j).1 : ℤ) - (f j).2)| ≤ (N : ℤ) := by
        rw [abs_le]; constructor <;> omega
      have h4 : |((cellFreq f j : ℤ) : ℝ)| ≤ (N : ℝ) := by
        have : ((|(((f j).1 : ℤ) - (f j).2)| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast h3
        simpa [cellFreq] using this
      exact h4
    · refine subgroupTwisted_of_eval_one β hΦ hHq (fun h hh => ?_)
      rw [InfType.eval_lin T _ _ (BoxFourier.unit_coe_ne_zero h)]
      exact Finset.prod_eq_one fun j _ => by rw [hT j h hh, one_zpow]
  have hb := h X hX0 q hq hqB H R hR Φ hΦ hΦ1 (Fin d → ℕ × ℕ) (cellIdx d N)
    (fun f => InfType.lin T (cellFreq f)) (cellCoeff N S) hcond
  have hsum : ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) *
        orbitVal a R (fun x => resPart β Φ x *
          ∏ j, (fejerSmooth N (S j) ((T j).angle (x : K)) : ℂ)) J =
      ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) *
        orbitVal a R (fun x => resPart β Φ x *
          ∑ f ∈ cellIdx d N, cellCoeff N S f * (InfType.lin T (cellFreq f)).eval (x : K)) J :=
    Finset.sum_congr rfl fun J _ =>
      BoxFourier.vonMangoldtK_mul_orbitVal_congr ha R (fun x hx0 => by
        rw [prod_fejerSmooth_eval T N S (x : K) (RingOfIntegers.coe_ne_zero_iff.2 hx0)]) J
  rw [hsum]
  refine hb.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_norm_cellCoeff_le N S)
        (mul_nonneg hC (Nat.cast_nonneg _)))
      (by linarith))
    (Real.rpow_nonneg hlog _)

end ManinKP.Kai
end
end

-- === M72 23: Mathproof.Manin72Full.Kai.BoxUnitsChar ===
section
section
















namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace Finset
open NumberField.Units.dirichletUnitTheorem

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def logBasis : Module.Basis (Fin (rank K)) ℝ (logSpace K) :=
  (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)

lemma logBasis_apply (i : Fin (rank K)) :
    logBasis K i = logEmbedding K (Additive.ofMul (fundSystem K i)) := by
  rw [logEmbedding_fundSystem]
  simp [logBasis]


noncomputable def logFun (c : Fin (rank K) → ℝ) : logSpace K →ₗ[ℝ] ℝ :=
  (logBasis K).constr ℝ c

lemma logFun_basis (c : Fin (rank K) → ℝ) (i : Fin (rank K)) :
    logFun K c (logEmbedding K (Additive.ofMul (fundSystem K i))) = c i := by
  rw [← logBasis_apply]
  exact (logBasis K).constr_basis ℝ c i

lemma logFun_smul (s : ℝ) (c : Fin (rank K) → ℝ) : logFun K (s • c) = s • logFun K c := by
  unfold logFun
  exact map_smul ((logBasis K).constr ℝ) s c

open Classical in

noncomputable def logCoef (c : Fin (rank K) → ℝ) (w : InfinitePlace K) : ℝ :=
  if h : w ≠ w₀ then
    logFun K c (fun j => if (⟨w, h⟩ : {w : InfinitePlace K // w ≠ w₀}) = j then 1 else 0)
  else 0

lemma logCoef_smul (s : ℝ) (c : Fin (rank K) → ℝ) (w : InfinitePlace K) :
    logCoef K (s • c) w = s * logCoef K c w := by
  unfold logCoef
  split_ifs
  · rw [logFun_smul]; rfl
  · simp

open Classical in
lemma logFun_eq_sum (c : Fin (rank K) → ℝ) (v : logSpace K) :
    logFun K c v = ∑ w : {w : InfinitePlace K // w ≠ w₀}, v w * logCoef K c w.1 := by
  rw [LinearMap.pi_apply_eq_sum_univ (logFun K c) v]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold logCoef
  rw [dif_pos w.2, smul_eq_mul]


noncomputable def radMean (c : Fin (rank K) → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (mult w : ℝ) * logCoef K c w) / (Module.finrank ℚ K : ℝ)


noncomputable def radType (c : Fin (rank K) → ℝ) : InfType K :=
  ⟨fun _ => 0, fun w => (mult w : ℝ) * (logCoef K c w - radMean K c)⟩


noncomputable def radLog (c : Fin (rank K) → ℝ) (x : K) : ℝ :=
  ∑ w : InfinitePlace K, (radType K c).t w * Real.log (w x)

theorem radType_eval (c : Fin (rank K) → ℝ) (x : K) :
    (radType K c).eval x = Complex.exp (Complex.I * (radLog K c x : ℂ)) := by
  unfold InfType.eval radLog
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  show (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (0 : ℤ) *
      Complex.exp (Complex.I * (((radType K c).t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) = _
  rw [zpow_zero, one_mul, norm_embedding_eq]


theorem sum_radType_t (c : Fin (rank K) → ℝ) : ∑ w : InfinitePlace K, (radType K c).t w = 0 := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hs : ∑ w : InfinitePlace K, (mult w : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast sum_mult_eq (K := K)
  show ∑ w : InfinitePlace K, (mult w : ℝ) * (logCoef K c w - radMean K c) = 0
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
  unfold radMean
  field_simp
  ring

open Classical in
theorem radLog_unit (c : Fin (rank K) → ℝ) (u : (𝓞 K)ˣ) :
    radLog K c ((u : 𝓞 K) : K) = logFun K c (logEmbedding K (Additive.ofMul u)) := by
  have h0 : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((u : 𝓞 K) : K)) = 0 :=
    sum_mult_mul_log u
  have h1 : radLog K c ((u : 𝓞 K) : K) =
      ∑ w : InfinitePlace K, logCoef K c w * ((mult w : ℝ) * Real.log (w ((u : 𝓞 K) : K))) -
        radMean K c * ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((u : 𝓞 K) : K)) := by
    unfold radLog
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    show (mult w : ℝ) * (logCoef K c w - radMean K c) * _ = _
    ring
  rw [h1, h0, mul_zero, sub_zero, logFun_eq_sum,
    Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  have hz : logCoef K c (w₀ : InfinitePlace K) = 0 := by
    unfold logCoef
    rw [dif_neg (not_not.2 rfl)]
  rw [hz, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [logEmbedding_component]
  ring

theorem radLog_fund (c : Fin (rank K) → ℝ) (i : Fin (rank K)) :
    radLog K c (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) = c i := by
  rw [radLog_unit, logFun_basis]

theorem radType_eval_fund (c : Fin (rank K) → ℝ) (i : Fin (rank K)) :
    (radType K c).eval (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) =
      Complex.exp (Complex.I * (c i : ℂ)) := by
  rw [radType_eval, radLog_fund]

theorem size_radType_smul (s : ℝ) (c : Fin (rank K) → ℝ) :
    (radType K (s • c)).size = |s| * (radType K c).size := by
  have hm : radMean K (s • c) = s * radMean K c := by
    unfold radMean
    simp_rw [logCoef_smul]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by ring
  unfold InfType.size
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  show |((0 : ℤ) : ℝ)| + |(mult w : ℝ) * (logCoef K (s • c) w - radMean K (s • c))| =
    |s| * (|((0 : ℤ) : ℝ)| + |(mult w : ℝ) * (logCoef K c w - radMean K c)|)
  rw [logCoef_smul, hm, ← mul_sub, mul_left_comm, abs_mul s]
  simp

variable {K}

theorem InfType.eval_one_box (T : InfType K) : T.eval 1 = 1 := by
  unfold InfType.eval
  simp


noncomputable def InfType.unitHom (T : InfType K) : (𝓞 K)ˣ →* ℂ where
  toFun u := T.eval ((u : 𝓞 K) : K)
  map_one' := by
    have h : (((1 : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by rw [Units.val_one]; exact map_one _
    rw [h, InfType.eval_one_box]
  map_mul' u v := by
    have h : (((u * v : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u : 𝓞 K) : K) * ((v : 𝓞 K) : K) := by
      rw [Units.val_mul]; exact map_mul _ _ _
    rw [h, T.eval_mul _ _ (BoxFourier.unit_coe_ne_zero u) (BoxFourier.unit_coe_ne_zero v)]

variable (K)

theorem InfType.eval_fundProd (T : InfType K) (n : Fin (rank K) → ℤ) :
    T.eval (((fundProd K n : (𝓞 K)ˣ) : 𝓞 K) : K) =
      ∏ i, T.eval (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) ^ n i := by
  show T.unitHom (fundProd K n) = ∏ i, T.unitHom (fundSystem K i) ^ n i
  unfold fundProd
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_zpow _ _ _


theorem eval_one_of_mem_unitPow (T : InfType K) {e : ℕ}
    (hT : ∀ i, T.eval (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) ^ e = 1)
    (h : (𝓞 K)ˣ) (hh : h ∈ unitPowSubgroup K e) : T.eval ((h : 𝓞 K) : K) = 1 := by
  obtain ⟨n, rfl⟩ := hh
  rw [InfType.eval_fundProd]
  refine Finset.prod_eq_one fun i _ => ?_
  show _ ^ ((e : ℤ) * n i) = 1
  rw [zpow_mul, zpow_natCast, hT i, one_zpow]


noncomputable def radChar (e : ℕ) (l : Fin (rank K)) : InfType K :=
  radType K (fun i => if i = l then 2 * Real.pi / e else 0)

theorem radChar_pow {e : ℕ} (he : 0 < e) (l i : Fin (rank K)) :
    (radChar K e l).eval (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) ^ e = 1 := by
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  unfold radChar
  rw [radType_eval_fund, ← Complex.exp_nat_mul]
  by_cases h : i = l
  · rw [if_pos h]
    have e1 : (e : ℂ) * (Complex.I * ((2 * Real.pi / e : ℝ) : ℂ)) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [e1]; exact Complex.exp_two_pi_mul_I
  · rw [if_neg h]; simp

theorem size_radChar_le {e : ℕ} (he : 0 < e) (l : Fin (rank K)) :
    (radChar K e l).size ≤ (radType K (fun i => if i = l then 2 * Real.pi else 0)).size := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : (fun i : Fin (rank K) => if i = l then 2 * Real.pi / e else 0) =
      ((e : ℝ)⁻¹) • (fun i : Fin (rank K) => if i = l then 2 * Real.pi else 0) := by
    funext i
    by_cases h : i = l
    · simp [h]; ring
    · simp [h]
  unfold radChar
  rw [h1, size_radType_smul, abs_of_pos (inv_pos.2 he')]
  have h2 : (e : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast he)
  exact mul_le_of_le_one_left
    (radType K (fun i : Fin (rank K) => if i = l then 2 * Real.pi else 0)).size_nonneg h2

open Classical in

noncomputable def kType (w : InfinitePlace K) : InfType K :=
  ⟨fun w' => if w' = w then 1 else 0, fun _ => 0⟩

theorem kType_eval (w : InfinitePlace K) (x : K) :
    (kType K w).eval x = w.embedding x / (‖w.embedding x‖ : ℂ) := by
  classical
  unfold InfType.eval
  rw [Finset.prod_eq_single w]
  · show (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (if w = w then (1 : ℤ) else 0) *
        Complex.exp (Complex.I * (((0 : ℝ) * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) = _
    simp
  · intro w' _ hw'
    show (w'.embedding x / (‖w'.embedding x‖ : ℂ)) ^ (if w' = w then (1 : ℤ) else 0) *
        Complex.exp (Complex.I * (((0 : ℝ) * Real.log ‖w'.embedding x‖ : ℝ) : ℂ)) = 1
    rw [if_neg hw']; simp
  · intro h; exact absurd (Finset.mem_univ w) h

theorem size_kType (w : InfinitePlace K) : (kType K w).size = 1 := by
  classical
  unfold InfType.size
  rw [Finset.sum_eq_single w]
  · show |((if w = w then (1 : ℤ) else 0 : ℤ) : ℝ)| + |(0 : ℝ)| = 1
    simp
  · intro w' _ hw'
    show |((if w' = w then (1 : ℤ) else 0 : ℤ) : ℝ)| + |(0 : ℝ)| = 0
    rw [if_neg hw']; simp
  · intro h; exact absurd (Finset.mem_univ w) h


noncomputable def angType (w : InfinitePlace K) : InfType K :=
  (kType K w).add
    (radType K (fun i => -Complex.arg (w.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K))))

theorem angType_eval (w : InfinitePlace K) (x : K) (hx : x ≠ 0) :
    (angType K w).eval x = w.embedding x / (‖w.embedding x‖ : ℂ) *
      Complex.exp (Complex.I * (radLog K
        (fun i => -Complex.arg (w.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K))) x : ℂ)) := by
  unfold angType
  rw [InfType.eval_add _ _ x hx, kType_eval, radType_eval]

lemma BoxFourier.dir_mul_exp_neg_arg (z : ℂ) (hz : z ≠ 0) :
    z / (‖z‖ : ℂ) * Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) = 1 := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have e1 : Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) =
      (Complex.exp (Complex.arg z * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [e1, div_mul_eq_mul_div, div_eq_one_iff_eq hn,
    mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)]
  exact h.symm

theorem angType_eval_fund (w : InfinitePlace K) (i : Fin (rank K)) :
    (angType K w).eval (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
  rw [angType_eval K w _ (BoxFourier.unit_coe_ne_zero _), radLog_fund]
  exact BoxFourier.dir_mul_exp_neg_arg _ ((map_ne_zero _).2 (BoxFourier.unit_coe_ne_zero _))



noncomputable def unitChars (e : ℕ) : InfinitePlace K ⊕ Fin (rank K) → InfType K :=
  Sum.elim (angType K) (radChar K e)


theorem unitChars_trivial {e : ℕ} (he : 0 < e) (j : InfinitePlace K ⊕ Fin (rank K))
    (h : (𝓞 K)ˣ) (hh : h ∈ unitPowSubgroup K e) :
    (unitChars K e j).eval ((h : 𝓞 K) : K) = 1 := by
  cases j with
  | inl w =>
    exact eval_one_of_mem_unitPow K (angType K w)
      (fun i => by rw [angType_eval_fund, one_pow]) h hh
  | inr l =>
    exact eval_one_of_mem_unitPow K (radChar K e l) (fun i => radChar_pow K he l i) h hh


noncomputable def unitCharBound : ℝ :=
  ∑ w : InfinitePlace K, (1 + (radType K
      (fun i => -Complex.arg (w.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)))).size) +
    ∑ l : Fin (rank K), (radType K (fun i => if i = l then 2 * Real.pi else 0)).size

theorem sum_size_unitChars_le {e : ℕ} (he : 0 < e) :
    ∑ j, (unitChars K e j).size ≤ unitCharBound K := by
  rw [Fintype.sum_sum_type]
  unfold unitCharBound
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun l _ => ?_)
  · show (angType K w).size ≤ _
    unfold angType
    refine (InfType.size_add_le _ _).trans ?_
    rw [size_kType]
  · exact size_radChar_le K he l

end ManinKP.Kai
end
end

-- === M72 24: Mathproof.Manin72Full.Kai.BoxUnitsComplete ===
section
section













namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace Finset
open NumberField.Units.dirichletUnitTheorem

variable (K : Type*) [Field K] [NumberField K]


noncomputable def logNorm (a : K) : ℝ :=
  ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w a)

theorem logNorm_eq (a : K) (ha : a ≠ 0) :
    logNorm K a = Real.log |((Algebra.norm ℚ a : ℚ) : ℝ)| := by
  have h1 : |((Algebra.norm ℚ a : ℚ) : ℝ)| = ∏ w : InfinitePlace K, w a ^ mult w := by
    rw [prod_eq_abs_norm]
    exact (Rat.cast_abs _).symm
  rw [h1, Real.log_prod (fun w _ => pow_ne_zero _ (pos_iff.2 ha).ne')]
  unfold logNorm
  exact Finset.sum_congr rfl fun w _ => (Real.log_pow _ _).symm

theorem logNorm_mul (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    logNorm K (a * b) = logNorm K a + logNorm K b := by
  unfold logNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, Real.log_mul (pos_iff.2 ha).ne' (pos_iff.2 hb).ne', mul_add]

theorem logNorm_unit (u : (𝓞 K)ˣ) : logNorm K ((u : 𝓞 K) : K) = 0 :=
  sum_mult_mul_log u

theorem radLog_mul (c : Fin (rank K) → ℝ) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    radLog K c (a * b) = radLog K c a + radLog K c b := by
  unfold radLog
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, Real.log_mul (pos_iff.2 ha).ne' (pos_iff.2 hb).ne', mul_add]

theorem radLog_fundProd (c : Fin (rank K) → ℝ) (n : Fin (rank K) → ℤ) :
    radLog K c (((fundProd K n : (𝓞 K)ˣ) : 𝓞 K) : K) = ∑ i, (n i : ℝ) * c i := by
  rw [radLog_unit]
  have h : Additive.ofMul (fundProd K n) = ∑ i, n i • Additive.ofMul (fundSystem K i) := by
    unfold fundProd
    rw [ofMul_prod]
    exact Finset.sum_congr rfl fun i _ => ofMul_zpow _ _
  rw [h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, logFun_basis, zsmul_eq_mul]


noncomputable def logVec (a : K) : logSpace K :=
  fun w => (mult w.1 : ℝ) * (Real.log (w.1 a) - logNorm K a / (Module.finrank ℚ K : ℝ))


noncomputable def unitCoord (a : K) (l : Fin (rank K)) : ℝ :=
  (logBasis K).equivFun (logVec K a) l

open Classical in
theorem radLog_eq_logFun (c : Fin (rank K) → ℝ) (a : K) :
    radLog K c a = logFun K c (logVec K a) := by
  have hz : logCoef K c (w₀ : InfinitePlace K) = 0 := by
    unfold logCoef
    rw [dif_neg (not_not.2 rfl)]
  have h2 : logFun K c (logVec K a) = ∑ w : InfinitePlace K,
      (mult w : ℝ) * (Real.log (w a) - logNorm K a / (Module.finrank ℚ K : ℝ)) *
        logCoef K c w := by
    rw [logFun_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), hz, mul_zero,
      zero_add]
    exact Finset.sum_congr rfl fun w _ => rfl
  have h1 : radLog K c a =
      ∑ w : InfinitePlace K, (mult w : ℝ) * logCoef K c w * Real.log (w a) -
        radMean K c * logNorm K a := by
    unfold radLog logNorm
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    show (mult w : ℝ) * (logCoef K c w - radMean K c) * _ = _
    ring
  have h3 : ∑ w : InfinitePlace K,
      (mult w : ℝ) * (Real.log (w a) - logNorm K a / (Module.finrank ℚ K : ℝ)) *
        logCoef K c w =
      ∑ w : InfinitePlace K, (mult w : ℝ) * logCoef K c w * Real.log (w a) -
        logNorm K a / (Module.finrank ℚ K : ℝ) *
          ∑ w : InfinitePlace K, (mult w : ℝ) * logCoef K c w := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [h2, h1, h3]
  unfold radMean
  ring

theorem radLog_eq_sum_coord (c : Fin (rank K) → ℝ) (a : K) :
    radLog K c a = ∑ l, unitCoord K a l * c l := by
  rw [radLog_eq_logFun]
  show (logBasis K).constr ℝ c (logVec K a) = _
  rw [Module.Basis.constr_apply_fintype]
  rfl

open Classical in

theorem log_place_eq (a : K) (w : InfinitePlace K) :
    Real.log (w a) = logNorm K a / (Module.finrank ℚ K : ℝ) +
      ∑ l, unitCoord K a l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hs : ∑ w : InfinitePlace K, (mult w : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast sum_mult_eq (K := K)
  obtain ⟨G, hG⟩ : ∃ G : InfinitePlace K → ℝ, ∀ w, G w =
      (mult w : ℝ) * (Real.log (w a) - logNorm K a / (Module.finrank ℚ K : ℝ)) -
        ∑ l, unitCoord K a l *
          ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ w' : {w : InfinitePlace K // w ≠ w₀}, G w'.1 = 0 := by
    intro w'
    have h := congrFun ((logBasis K).sum_equivFun (logVec K a)) w'
    rw [Finset.sum_apply] at h
    rw [hG, sub_eq_zero]
    refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr rfl fun l _ => ?_))
    · rfl
    · rw [Pi.smul_apply, logBasis_apply, logEmbedding_component, smul_eq_mul]
      rfl
  have h2 : ∑ w, G w = 0 := by
    simp_rw [hG]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have e1 : ∑ w : InfinitePlace K,
        (mult w : ℝ) * (Real.log (w a) - logNorm K a / (Module.finrank ℚ K : ℝ)) = 0 := by
      have e0 : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w a) = logNorm K a := rfl
      have e00 : (Module.finrank ℚ K : ℝ) * (logNorm K a / (Module.finrank ℚ K : ℝ)) =
          logNorm K a := by field_simp
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, e0, e00, sub_self]
    have e2 : ∀ l : Fin (rank K), ∑ w : InfinitePlace K, unitCoord K a l *
        ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) = 0 := by
      intro l
      have h0 : ∑ w : InfinitePlace K,
          (mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) = 0 :=
        sum_mult_mul_log (fundSystem K l)
      rw [← Finset.mul_sum, h0, mul_zero]
    rw [e1, Finset.sum_eq_zero (fun l _ => e2 l), sub_zero]
  have h3 : G (w₀ : InfinitePlace K) = 0 := by
    have h := Fintype.sum_eq_add_sum_subtype_ne G (w₀ : InfinitePlace K)
    rw [h2, Finset.sum_eq_zero (fun w' _ => h1 w'), add_zero] at h
    exact h.symm
  have hall : G w = 0 := by
    by_cases hw : w = w₀
    · rw [hw]; exact h3
    · exact h1 ⟨w, hw⟩
  have hm : (mult w : ℝ) ≠ 0 := by exact_mod_cast (mult_pos (w := w)).ne'
  rw [hG] at hall
  have h5 : ∑ l, unitCoord K a l *
      ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) =
      (mult w : ℝ) *
        ∑ l, unitCoord K a l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h5, ← mul_sub, mul_eq_zero] at hall
  rcases hall with h4 | h4
  · exact absurd h4 hm
  · linarith


lemma BoxFourier.exists_int_near (θ δ : ℝ)
    (h : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ δ) :
    ∃ n : ℤ, |θ - 2 * Real.pi * n| ≤ Real.pi / 2 * δ := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = round (θ / (2 * Real.pi)) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = θ - 2 * Real.pi * n := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  rw [← hφ]
  have hφπ : |φ| ≤ Real.pi := by
    have h1 := abs_sub_round (θ / (2 * Real.pi))
    rw [← hn] at h1
    have h2 : φ = (θ / (2 * Real.pi) - n) * (2 * Real.pi) := by
      rw [hφ]; field_simp
    rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [abs_nonneg (θ / (2 * Real.pi) - n)]
  have he : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (φ : ℂ)) := by
    have e1 : Complex.I * (θ : ℂ) =
        Complex.I * (φ : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hφ]; push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
  have hs : 2 / Real.pi * (|φ| / 2) ≤ |Real.sin (φ / 2)| := by
    rcases le_total 0 φ with h0 | h0
    · rw [abs_of_nonneg h0] at hφπ ⊢
      exact (Real.mul_le_sin (by linarith) (by linarith)).trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at hφπ ⊢
      have h5 := Real.mul_le_sin (x := -φ / 2) (by linarith) (by linarith)
      rw [neg_div, Real.sin_neg] at h5
      rw [neg_div]
      exact h5.trans (neg_le_abs _)
  have h3 : |φ| / Real.pi * 2 ≤ δ := by
    have e2 : |φ| / Real.pi * 2 = 2 * (2 / Real.pi * (|φ| / 2)) := by field_simp
    rw [e2]; linarith
  calc |φ| = |φ| / Real.pi * 2 * (Real.pi / 2) := by field_simp
    _ ≤ δ * (Real.pi / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = Real.pi / 2 * δ := by ring


noncomputable def unitCellConst : ℝ :=
  3 * (1 + (rank K : ℝ)) +
    2 * (1 + ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
      |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))|)

theorem one_le_unitCellConst : 1 ≤ unitCellConst K := by
  have hB : 0 ≤ ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
      |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr : (0 : ℝ) ≤ rank K := Nat.cast_nonneg _
  unfold unitCellConst
  linarith



theorem near_one_of_coords {z : K} (hz : z ≠ 0) {η : ℝ} (hη : unitCellConst K * η ≤ 1)
    (hν : |logNorm K z| ≤ η) (hs : ∀ l, |unitCoord K z l| ≤ η / 4)
    (hang : ∀ w, ‖(angType K w).eval z - 1‖ ≤ η) (w : InfinitePlace K) :
    ‖w.embedding z - 1‖ ≤ unitCellConst K * η := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hν
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
      |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| := ⟨_, rfl⟩
  have hC : unitCellConst K = 3 * (1 + (rank K : ℝ)) + 2 * (1 + B) := by
    rw [hB]; rfl
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr0 : (0 : ℝ) ≤ rank K := Nat.cast_nonneg _
  have hηB : 0 ≤ η * B := mul_nonneg hη0 hB0
  have hηr : 0 ≤ η * (rank K : ℝ) := mul_nonneg hη0 hr0
  rw [hC] at hη ⊢
  have hBw : ∑ l : Fin (rank K),
      |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| ≤ B := by
    rw [hB]
    exact Finset.single_le_sum
      (f := fun w : InfinitePlace K => ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ w)
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  -- the modulus
  have hL : |Real.log (w z)| ≤ η + η / 4 * B := by
    rw [log_place_eq K z w]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Module.finrank ℚ K)]
      exact (div_le_self (abs_nonneg _) hn1).trans hν
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun l : Fin (rank K) =>
        η / 4 * |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))|) fun l _ => ?_).trans ?_
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hs l) (abs_nonneg _)
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hBw (by positivity)
  have hL1 : |Real.log (w z)| ≤ 1 := by linarith
  have hwz : 0 < w z := pos_iff.2 hz
  have hmod : |w z - 1| ≤ 2 * |Real.log (w z)| := by
    have h := Real.abs_exp_sub_one_le hL1
    rwa [Real.exp_log hwz] at h
  have hwz3 : w z ≤ 3 := by
    have h := (abs_le.1 hmod).2
    linarith
  -- the direction
  obtain ⟨c, hc⟩ : ∃ c : Fin (rank K) → ℝ, c = fun i =>
      -Complex.arg (w.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)) := ⟨_, rfl⟩
  have hρ : |radLog K c z| ≤ (rank K : ℝ) * η := by
    rw [radLog_eq_sum_coord]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin (rank K) => η) fun l _ => ?_).trans ?_
    · rw [abs_mul]
      have h1 : |c l| ≤ Real.pi := by
        rw [hc, abs_neg]
        exact Complex.abs_arg_le_pi _
      have h2 : |unitCoord K z l| * |c l| ≤ η / 4 * Real.pi :=
        mul_le_mul (hs l) h1 (abs_nonneg _) (by positivity)
      have h3 := Real.pi_le_four
      nlinarith
    · simp
  have hσ0 : w.embedding z ≠ 0 := (map_ne_zero _).2 hz
  have hnσ : ((‖w.embedding z‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 hσ0
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = w.embedding z / (‖w.embedding z‖ : ℂ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = Complex.exp (Complex.I * (radLog K c z : ℂ)) := ⟨_, rfl⟩
  have hEn : ‖E‖ = 1 := by rw [hE]; exact Complex.norm_exp_I_mul_ofReal _
  have hE1 : ‖E - 1‖ ≤ (rank K : ℝ) * η := by
    rw [hE]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by rw [Real.norm_eq_abs]; exact hρ)
  have hdE : ‖d * E - 1‖ ≤ η := by
    have h := hang w
    rw [angType_eval K w z hz, ← hc, ← hd, ← hE] at h
    exact h
  have hd1 : ‖d - 1‖ ≤ η + (rank K : ℝ) * η := by
    have e1 : ‖d - 1‖ = ‖(d - 1) * E‖ := by rw [norm_mul, hEn, mul_one]
    have e2 : (d - 1) * E = (d * E - 1) - (E - 1) := by ring
    rw [e1, e2]
    exact (norm_sub_le _ _).trans (add_le_add hdE hE1)
  have hσ : w.embedding z = ((w z : ℝ) : ℂ) * d := by
    rw [hd, ← norm_embedding_eq]
    field_simp
  have e3 : w.embedding z - 1 = ((w z : ℝ) : ℂ) * (d - 1) + (((w z : ℝ) : ℂ) - 1) := by
    rw [hσ]; ring
  have e4 : ‖(((w z : ℝ) : ℂ) - 1)‖ = |w z - 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e5 : ‖((w z : ℝ) : ℂ)‖ = w z := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwz]
  have e6 : w z * ‖d - 1‖ ≤ 3 * (η + (rank K : ℝ) * η) :=
    mul_le_mul hwz3 hd1 (norm_nonneg _) (by norm_num)
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, e4, e5]
  linarith


theorem unitChars_complete {e : ℕ} (he : 0 < e) {δ : ℝ}
    (hδ : unitCellConst K * e * δ ≤ 1) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hχ : ∀ j, ‖(unitChars K e j).eval y - (unitChars K e j).eval x‖ ≤ δ)
    (hN : abs (Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| -
      Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)|) ≤ δ) :
    ∃ h ∈ unitPowSubgroup K e, ∃ z : K, y = ((h : 𝓞 K) : K) * x * z ∧
      ∀ w : InfinitePlace K, ‖w.embedding z - 1‖ ≤ unitCellConst K * e * δ := by
  obtain ⟨u, hu0, rfl⟩ : ∃ u : K, u ≠ 0 ∧ y = x * u :=
    ⟨y / x, div_ne_zero hy hx, by field_simp⟩
  have hδ0 : 0 ≤ δ :=
    (norm_nonneg _).trans (hχ (Sum.inl (Classical.arbitrary (InfinitePlace K))))
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have he' : (0 : ℝ) < e := by linarith
  have he0 : (e : ℝ) ≠ 0 := he'.ne'
  have hpi := Real.pi_pos
  have hδe : δ ≤ e * δ := le_mul_of_one_le_left hδ0 he1
  have hχu : ∀ T : InfType K, ‖T.eval (x * u) - T.eval x‖ = ‖T.eval u - 1‖ := by
    intro T
    rw [T.eval_mul x u hx hu0, ← mul_sub_one, norm_mul, T.norm_eval x hx, one_mul]
  have hrad : ∀ l : Fin (rank K), ∃ n : ℤ,
      |radLog K (fun i => if i = l then 2 * Real.pi / e else 0) u - 2 * Real.pi * n| ≤
        Real.pi / 2 * δ := by
    intro l
    refine BoxFourier.exists_int_near _ _ ?_
    rw [← radType_eval, ← hχu]
    exact hχ (Sum.inr l)
  choose n hn using hrad
  obtain ⟨h, hh⟩ : ∃ h : (𝓞 K)ˣ, h = fundProd K ((e : ℤ) • n) := ⟨_, rfl⟩
  have hH : h ∈ unitPowSubgroup K e := (mem_unitPowSubgroup K).2 ⟨n, hh⟩
  have hK0 : ((h : 𝓞 K) : K) ≠ 0 := BoxFourier.unit_coe_ne_zero h
  obtain ⟨z, hz0, huz⟩ : ∃ z : K, z ≠ 0 ∧ u = ((h : 𝓞 K) : K) * z :=
    ⟨u / ((h : 𝓞 K) : K), div_ne_zero hu0 hK0, by field_simp⟩
  refine ⟨h, hH, z, by rw [huz]; ring, ?_⟩
  have hν' : |logNorm K z| ≤ e * δ := by
    have h1 : logNorm K u = logNorm K z := by
      rw [huz, logNorm_mul K _ _ hK0 hz0, logNorm_unit, zero_add]
    rw [← logNorm_eq K _ (mul_ne_zero hx hu0), ← logNorm_eq K _ hx, logNorm_mul K _ _ hx hu0,
      add_sub_cancel_left, h1] at hN
    exact hN.trans hδe
  have hs' : ∀ l, |unitCoord K z l| ≤ e * δ / 4 := by
    intro l
    obtain ⟨c, hc⟩ : ∃ c : Fin (rank K) → ℝ,
        c = fun i => if i = l then 2 * Real.pi / e else 0 := ⟨_, rfl⟩
    have h1 : radLog K c u = radLog K c ((h : 𝓞 K) : K) + radLog K c z := by
      rw [huz]
      exact radLog_mul K c _ _ hK0 hz0
    have h2 : radLog K c ((h : 𝓞 K) : K) = 2 * Real.pi * n l := by
      rw [hh, radLog_fundProd, Finset.sum_eq_single l]
      · simp only [hc, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · intro i _ hi
        simp only [hc, if_neg hi, mul_zero]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    have h3 : radLog K c z = unitCoord K z l * (2 * Real.pi / e) := by
      rw [radLog_eq_sum_coord, Finset.sum_eq_single l]
      · simp only [hc, ↓reduceIte]
      · intro i _ hi
        simp only [hc, if_neg hi, mul_zero]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    have h4 : |unitCoord K z l * (2 * Real.pi / e)| ≤ Real.pi / 2 * δ := by
      have h5 := hn l
      rw [← hc, h1, h2, add_sub_cancel_left, h3] at h5
      exact h5
    have hp : (0 : ℝ) < 2 * Real.pi / e := div_pos (by positivity) he'
    have hq : (0 : ℝ) < e / (2 * Real.pi) := div_pos he' (by positivity)
    rw [abs_mul, abs_of_pos hp] at h4
    calc |unitCoord K z l|
        = |unitCoord K z l| * (2 * Real.pi / e) * (e / (2 * Real.pi)) := by field_simp
      _ ≤ Real.pi / 2 * δ * (e / (2 * Real.pi)) := mul_le_mul_of_nonneg_right h4 hq.le
      _ = e * δ / 4 := by field_simp <;> ring
  have hang' : ∀ w, ‖(angType K w).eval z - 1‖ ≤ e * δ := by
    intro w
    have h1 : (angType K w).eval u = (angType K w).eval z := by
      have ht : (angType K w).eval ((h : 𝓞 K) : K) = 1 :=
        unitChars_trivial K he (Sum.inl w) h hH
      rw [huz, (angType K w).eval_mul _ _ hK0 hz0, ht, one_mul]
    rw [← h1, ← hχu]
    exact (hχ (Sum.inl w)).trans hδe
  have key := near_one_of_coords K hz0 (η := (e : ℝ) * δ)
    (by rw [← mul_assoc]; exact hδ) hν' hs' hang'
  intro w
  rw [mul_assoc]
  exact key w

end ManinKP.Kai
end
end

-- === M72 25: Mathproof.Manin72Full.Kai.BoxGluePolar ===
section
section













namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open NumberField.Units.dirichletUnitTheorem MeasureTheory AddCircle

variable (K : Type*) [Field K] [NumberField K]




noncomputable def angOf (z : ℂ) : UnitAddCircle :=
  ((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem fourier_angOf {z : ℂ} (hz : ‖z‖ = 1) : (fourier 1 (angOf z) : ℂ) = z := by
  have h := fourier_arg_eq_zpow z hz 1
  rw [zpow_one] at h
  exact h

theorem fourier_one_injective {x y : UnitAddCircle}
    (h : (fourier 1 x : ℂ) = fourier 1 y) : x = y := by
  rw [fourier_one, fourier_one] at h
  exact AddCircle.injective_toCircle one_ne_zero (Circle.ext h)

theorem angOf_mul {z z' : ℂ} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1) :
    angOf (z * z') = angOf z + angOf z' := by
  apply fourier_one_injective
  rw [fourier_angOf (by rw [norm_mul, hz, hz', one_mul]), fourier_one, AddCircle.toCircle_add,
    Circle.coe_mul, ← fourier_one, ← fourier_one, fourier_angOf hz, fourier_angOf hz']

theorem angOf_exp (θ : ℝ) :
    angOf (Complex.exp (Complex.I * (θ : ℂ))) = ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  apply fourier_one_injective
  have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  rw [fourier_angOf hn, fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem measurable_angOf : Measurable angOf := by
  unfold angOf
  exact AddCircle.measurable_mk'.comp (Complex.measurable_arg.div_const _)


def arc (a b : ℝ) : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' Set.Ico a b

theorem measurableSet_arc (a b : ℝ) : MeasurableSet (arc a b) := by
  by_cases hab : a < b
  · have h : arc a b = (fun t : ℝ => (t : UnitAddCircle)) '' Set.Ioo a b ∪ {(a : UnitAddCircle)} := by
      unfold arc
      rw [← Set.image_singleton, ← Set.image_union, Set.Ioo_union_left hab]
    rw [h]
    exact (QuotientAddGroup.isOpenMap_coe _
      isOpen_Ioo).measurableSet.union (measurableSet_singleton _)
  · unfold arc
    rw [Set.Ico_eq_empty hab, Set.image_empty]
    exact MeasurableSet.empty

theorem add_mem_arc {a b : ℝ} {θ : UnitAddCircle} (hθ : θ ∈ arc a b) (s : ℝ) :
    (s : UnitAddCircle) + θ ∈ arc (s + a) (s + b) := by
  obtain ⟨t, ht, rfl⟩ := hθ
  exact ⟨s + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by push_cast; rfl⟩




noncomputable def ucE (x : mixedSpace K) (l : Fin (rank K)) : ℝ :=
  (logBasis K).equivFun (logMap x) l

variable {K}

theorem ucE_mul {x y : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (hy : mixedEmbedding.norm y ≠ 0) (l : Fin (rank K)) :
    ucE K (x * y) l = ucE K x l + ucE K y l := by
  unfold ucE
  rw [logMap_mul hx hy, map_add]
  rfl

theorem ucE_smul {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (l : Fin (rank K)) : ucE K (c • x) l = ucE K x l := by
  unfold ucE
  rw [logMap_real_smul hx hc]

open Classical in
theorem mem_fundamentalCone_iff_ucE {x : mixedSpace K} :
    x ∈ fundamentalCone K ↔
      (∀ l, ucE K x l ∈ Set.Ico (0 : ℝ) 1) ∧ mixedEmbedding.norm x ≠ 0 := by
  unfold fundamentalCone
  rw [Set.mem_diff, Set.mem_preimage, ZSpan.mem_fundamentalDomain]
  rfl

theorem measurable_logMap : Measurable (logMap : mixedSpace K → logSpace K) := by
  unfold logMap
  refine measurable_pi_iff.mpr fun w => measurable_const.mul ?_
  exact (continuous_normAtPlace _).measurable.log.sub <|
    (mixedEmbedding.continuous_norm _).measurable.log.mul measurable_const

theorem measurable_ucE (l : Fin (rank K)) : Measurable fun x : mixedSpace K => ucE K x l := by
  have h1 : Continuous ((logBasis K).equivFun : logSpace K → Fin (rank K) → ℝ) :=
    LinearMap.continuous_of_finiteDimensional (logBasis K).equivFun.toLinearMap
  exact (measurable_pi_apply l).comp (h1.measurable.comp measurable_logMap)

theorem logMap_mixedEmbedding {a : K} (ha : a ≠ 0) : logMap (mixedEmbedding K a) = logVec K a := by
  ext w
  rw [logMap_apply, normAtPlace_apply, norm_eq_norm]
  unfold logVec
  rw [logNorm_eq K a ha, div_eq_mul_inv]
  rw [Rat.cast_abs]

theorem ucE_mixedEmbedding {a : K} (ha : a ≠ 0) (l : Fin (rank K)) :
    ucE K (mixedEmbedding K a) l = unitCoord K a l := by
  unfold ucE unitCoord
  rw [logMap_mixedEmbedding ha]



variable (K)


noncomputable def argCoef (w : InfinitePlace K) (l : Fin (rank K)) : ℝ :=
  -Complex.arg (w.embedding (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))


noncomputable def twE (w : {w : InfinitePlace K // IsComplex w}) (x : mixedSpace K) : ℂ :=
  x.2 w / (‖x.2 w‖ : ℂ) *
    Complex.exp (Complex.I * ((∑ l, ucE K x l * argCoef K w.1 l : ℝ) : ℂ))


noncomputable def angE (w : {w : InfinitePlace K // IsComplex w}) (x : mixedSpace K) :
    UnitAddCircle := angOf (twE K w x)

variable {K}

theorem snd_ne_zero_of_norm_ne_zero {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (w : {w : InfinitePlace K // IsComplex w}) : x.2 w ≠ 0 := by
  have h := mixedEmbedding.norm_ne_zero_iff.1 hx w.1
  rw [normAtPlace_apply_of_isComplex w.2] at h
  exact norm_ne_zero_iff.1 h

theorem fst_ne_zero_of_norm_ne_zero {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (w : {w : InfinitePlace K // IsReal w}) : x.1 w ≠ 0 := by
  have h := mixedEmbedding.norm_ne_zero_iff.1 hx w.1
  rw [normAtPlace_apply_of_isReal w.2] at h
  exact norm_ne_zero_iff.1 h

theorem norm_twE {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (w : {w : InfinitePlace K // IsComplex w}) : ‖twE K w x‖ = 1 := by
  have h0 := snd_ne_zero_of_norm_ne_zero hx w
  unfold twE
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div,
    Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]

theorem twE_mul {x y : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (hy : mixedEmbedding.norm y ≠ 0) (w : {w : InfinitePlace K // IsComplex w}) :
    twE K w (x * y) = twE K w x * twE K w y := by
  unfold twE
  have e1 : (x * y).2 w = x.2 w * y.2 w := rfl
  have e2 : ((∑ l, ucE K (x * y) l * argCoef K w.1 l : ℝ) : ℂ) =
      ((∑ l, ucE K x l * argCoef K w.1 l : ℝ) : ℂ) +
        ((∑ l, ucE K y l * argCoef K w.1 l : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [ucE_mul hx hy]; ring
  rw [e1, e2, mul_add, Complex.exp_add, norm_mul]
  push_cast
  have h1 : ((‖x.2 w‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hx w)
  have h2 : ((‖y.2 w‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hy w)
  field_simp

theorem twE_smul {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) {c : ℝ} (hc : 0 < c)
    (w : {w : InfinitePlace K // IsComplex w}) : twE K w (c • x) = twE K w x := by
  unfold twE
  have e1 : (c • x).2 w = (c : ℂ) * x.2 w := by
    show c • x.2 w = _
    rw [Complex.real_smul]
  have e2 : ∀ l, ucE K (c • x) l = ucE K x l := fun l => ucE_smul hx hc.ne' l
  simp_rw [e2]
  rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h1 : ((‖x.2 w‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hx w)
  have h2 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

theorem angE_mul {x y : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (hy : mixedEmbedding.norm y ≠ 0) (w : {w : InfinitePlace K // IsComplex w}) :
    angE K w (x * y) = angE K w x + angE K w y := by
  unfold angE
  rw [twE_mul hx hy, angOf_mul (norm_twE hx w) (norm_twE hy w)]

theorem angE_smul {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) {c : ℝ} (hc : 0 < c)
    (w : {w : InfinitePlace K // IsComplex w}) : angE K w (c • x) = angE K w x := by
  unfold angE
  rw [twE_smul hx hc]

theorem twE_mixedEmbedding {a : K} (ha : a ≠ 0) (w : {w : InfinitePlace K // IsComplex w}) :
    twE K w (mixedEmbedding K a) = (angType K w.1).eval a := by
  unfold twE
  rw [angType_eval K w.1 a ha, radLog_eq_sum_coord, mixedEmbedding_apply_isComplex]
  simp_rw [ucE_mixedEmbedding ha]
  rfl

theorem angE_mixedEmbedding {a : K} (ha : a ≠ 0) (w : {w : InfinitePlace K // IsComplex w}) :
    angE K w (mixedEmbedding K a) = (angType K w.1).angle a := by
  unfold angE InfType.angle
  rw [twE_mixedEmbedding ha]
  rfl

theorem measurable_twE (w : {w : InfinitePlace K // IsComplex w}) :
    Measurable fun x : mixedSpace K => twE K w x := by
  unfold twE
  have h1 : Measurable fun x : mixedSpace K => x.2 w :=
    (measurable_pi_apply w).comp measurable_snd
  have h2 : Measurable fun x : mixedSpace K => ((‖x.2 w‖ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp h1.norm
  have h3 : Measurable fun x : mixedSpace K =>
      ((∑ l, ucE K x l * argCoef K w.1 l : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp
      (Finset.measurable_sum _ fun l _ => (measurable_ucE l).mul_const _)
  exact (h1.div h2).mul (Complex.measurable_exp.comp (measurable_const.mul h3))

theorem measurable_angE (w : {w : InfinitePlace K // IsComplex w}) :
    Measurable fun x : mixedSpace K => angE K w x :=
  measurable_angOf.comp (measurable_twE w)



variable (K)


def polarCell (M : ℕ) (Y₁ Y₂ : ℝ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    Set (mixedSpace K) :=
  {x | Y₁ < mixedEmbedding.norm x ∧ mixedEmbedding.norm x ≤ Y₂} ∩
    {x | ∀ w, 0 < (((sg w : ℤˣ) : ℤ) : ℝ) * x.1 w} ∩
    {x | ∀ w, angE K w x ∈ arc ((κ w : ℝ) / M) (((κ w : ℝ) + 1) / M)} ∩
    {x | ∀ l, ucE K x l ∈ Set.Ico ((m l : ℝ) / M) (((m l : ℝ) + 1) / M)}

variable {K}

theorem mem_polarCell {M : ℕ} {Y₁ Y₂ : ℝ} {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ} {x : mixedSpace K} :
    x ∈ polarCell K M Y₁ Y₂ sg κ m ↔
      (Y₁ < mixedEmbedding.norm x ∧ mixedEmbedding.norm x ≤ Y₂) ∧
      (∀ w, 0 < (((sg w : ℤˣ) : ℤ) : ℝ) * x.1 w) ∧
      (∀ w, angE K w x ∈ arc ((κ w : ℝ) / M) (((κ w : ℝ) + 1) / M)) ∧
      ∀ l, ucE K x l ∈ Set.Ico ((m l : ℝ) / M) (((m l : ℝ) + 1) / M) := by
  unfold polarCell
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_assoc]

theorem measurableSet_polarCell (M : ℕ) (Y₁ Y₂ : ℝ)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    MeasurableSet (polarCell K M Y₁ Y₂ sg κ m) := by
  unfold polarCell
  have hν : Measurable (mixedEmbedding.norm : mixedSpace K → ℝ) :=
    (mixedEmbedding.continuous_norm K).measurable
  refine ((MeasurableSet.inter ?_ ?_).inter ?_).inter ?_
  · exact (measurableSet_lt measurable_const hν).inter (measurableSet_le hν measurable_const)
  · rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun w => ?_
    exact measurableSet_lt measurable_const
      (measurable_const.mul ((measurable_pi_apply w).comp measurable_fst))
  · rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun w => measurable_angE w (measurableSet_arc _ _)
  · rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun l => measurable_ucE l measurableSet_Ico

end ManinKP.Kai
end
end

-- === M72 26: Mathproof.Manin72Full.Kai.BoxGlueDiam ===
section
section









namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open NumberField.Units.dirichletUnitTheorem MeasureTheory AddCircle Module
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem log_normAtPlace_eq {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (w : InfinitePlace K) :
    Real.log (normAtPlace w x) = Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ) +
      ∑ l, ucE K x l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  have hs : ∑ w : InfinitePlace K, (mult w : ℝ) = (finrank ℚ K : ℝ) := by
    exact_mod_cast sum_mult_eq (K := K)
  have hlogν : Real.log (mixedEmbedding.norm x) =
      ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (normAtPlace w x) := by
    rw [mixedEmbedding.norm_apply,
      Real.log_prod (fun w _ => pow_ne_zero _ (mixedEmbedding.norm_ne_zero_iff.1 hx w))]
    exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _
  have hexp : logMap x = ∑ l, ucE K x l • logBasis K l :=
    ((logBasis K).sum_equivFun (logMap x)).symm
  obtain ⟨G, hG⟩ : ∃ G : InfinitePlace K → ℝ, ∀ w, G w =
      (mult w : ℝ) * (Real.log (normAtPlace w x) -
          Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ)) -
        ∑ l, ucE K x l *
          ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ w' : {w : InfinitePlace K // w ≠ w₀}, G w'.1 = 0 := by
    intro w'
    have h := congrFun hexp w'
    rw [logMap_apply, Finset.sum_apply] at h
    rw [hG, div_eq_mul_inv, h, sub_eq_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.smul_apply, logBasis_apply, logEmbedding_component, smul_eq_mul]
  have h2 : ∑ w : InfinitePlace K, G w = 0 := by
    simp_rw [hG]
    rw [Finset.sum_sub_distrib]
    have ha : ∑ w : InfinitePlace K, (mult w : ℝ) * (Real.log (normAtPlace w x) -
        Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ)) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← hlogν, ← Finset.sum_mul, hs]
      have : (finrank ℚ K : ℝ) * (Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ)) =
          Real.log (mixedEmbedding.norm x) := by field_simp
      rw [this, sub_self]
    have hb : ∑ w : InfinitePlace K, ∑ l, ucE K x l *
        ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, sum_mult_mul_log (fundSystem K l), mul_zero]
    rw [ha, hb, sub_zero]
  have h3 : G w₀ = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne G (w₀ : InfinitePlace K),
      Finset.sum_eq_zero (fun w' _ => h1 w'), add_zero] at h2
    exact h2
  have h4 : G w = 0 := by
    by_cases hw : w = w₀
    · rw [hw]; exact h3
    · exact h1 ⟨w, hw⟩
  rw [hG] at h4
  have hm : (mult w : ℝ) ≠ 0 := by exact_mod_cast (mult_pos (w := w)).ne'
  have hsum : ∑ l, ucE K x l *
      ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) =
      (mult w : ℝ) * ∑ l, ucE K x l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h5 : (mult w : ℝ) * (Real.log (normAtPlace w x) -
      Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ) -
      ∑ l, ucE K x l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) = 0 := by
    rw [mul_sub, ← hsum]; exact h4
  have h6 := (mul_eq_zero.1 h5).resolve_left hm
  linarith

variable (K)


noncomputable def polarB : ℝ :=
  1 + ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
    |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))|


noncomputable def polarConst : ℝ := 2 * polarB K + Real.pi * (2 + (rank K : ℝ))

lemma one_le_polarB : 1 ≤ polarB K := by
  unfold polarB
  have : 0 ≤ ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
      |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| :=
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  linarith

lemma polarB_le_polarConst : polarB K ≤ polarConst K := by
  unfold polarConst
  have h1 := one_le_polarB K
  have h2 : 0 ≤ Real.pi * (2 + (rank K : ℝ)) := by positivity
  linarith

variable {K}

lemma norm_exp_I_sub_exp_I_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
  have h : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) *
        (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))


theorem abs_log_normAtPlace_sub_le {M : ℕ} (hM : 0 < M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    (hY₂ : Y₂ ≤ (1 + 1 / (M : ℝ)) * Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) (w : InfinitePlace K) :
    |Real.log (normAtPlace w y) - Real.log (normAtPlace w x)| ≤ polarB K / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨⟨hx1, hx2⟩, -, -, hxu⟩ := mem_polarCell.1 hx
  obtain ⟨⟨hy1, hy2⟩, -, -, hyu⟩ := mem_polarCell.1 hy
  have hx0 : 0 < mixedEmbedding.norm x := hY₁.trans hx1
  have hy0 : 0 < mixedEmbedding.norm y := hY₁.trans hy1
  have hn1 : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := by
    exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  -- log norms
  have hlog : ∀ {a b : ℝ}, Y₁ < a → b ≤ Y₂ → 0 < b → Real.log b - Real.log a ≤ 1 / (M : ℝ) := by
    intro a b ha hb hb0
    have ha0 : 0 < a := hY₁.trans ha
    have h1 : b / a ≤ 1 + 1 / (M : ℝ) := by
      rw [div_le_iff₀ ha0]
      have : (1 + 1 / (M : ℝ)) * Y₁ ≤ (1 + 1 / (M : ℝ)) * a :=
        mul_le_mul_of_nonneg_left ha.le (by positivity)
      linarith
    have h2 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h2
    linarith
  have hν : |Real.log (mixedEmbedding.norm y) - Real.log (mixedEmbedding.norm x)| ≤
      1 / (M : ℝ) := by
    rw [abs_le]
    have h1 := hlog hx1 hy2 hy0
    have h2 := hlog hy1 hx2 hx0
    exact ⟨by linarith, h1⟩
  have hu : ∀ l, |ucE K y l - ucE K x l| ≤ 1 / (M : ℝ) := by
    intro l
    have h1 := hxu l
    have h2 := hyu l
    have e : ((m l : ℝ) + 1) / M = (m l : ℝ) / M + 1 / M := by ring
    rw [e] at h1 h2
    rw [abs_le]
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  rw [log_normAtPlace_eq hy0.ne' w, log_normAtPlace_eq hx0.ne' w]
  have e : Real.log (mixedEmbedding.norm y) / (finrank ℚ K : ℝ) +
        ∑ l, ucE K y l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) -
      (Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ) +
        ∑ l, ucE K x l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) =
      (Real.log (mixedEmbedding.norm y) - Real.log (mixedEmbedding.norm x)) /
          (finrank ℚ K : ℝ) +
        ∑ l, (ucE K y l - ucE K x l) *
          Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
    rw [sub_div, ← sub_eq_zero]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    ring
  rw [e]
  have t1 : |(Real.log (mixedEmbedding.norm y) - Real.log (mixedEmbedding.norm x)) /
      (finrank ℚ K : ℝ)| ≤ 1 / (M : ℝ) := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (finrank ℚ K : ℝ))]
    exact (div_le_self (abs_nonneg _) hn1).trans hν
  have t2 : |∑ l, (ucE K y l - ucE K x l) *
      Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| ≤
      1 / (M : ℝ) * ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hu l) (abs_nonneg _)
  have t3 : ∑ l : Fin (rank K), |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| ≤
      ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| :=
    Finset.single_le_sum
      (f := fun w : InfinitePlace K => ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))|)
      (fun w _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ w)
  have t4 : 1 / (M : ℝ) * ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| ≤
      1 / (M : ℝ) * ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| :=
    mul_le_mul_of_nonneg_left t3 (by positivity)
  have t5 : polarB K / M = 1 / (M : ℝ) + 1 / (M : ℝ) * ∑ w : InfinitePlace K,
      ∑ l : Fin (rank K), |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| := by
    unfold polarB; ring
  rw [t5]
  exact (abs_add_le _ _).trans (add_le_add t1 (t2.trans t4))


theorem abs_normAtPlace_sub_le {M : ℕ} (hM : polarB K ≤ M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    (hY₂ : Y₂ ≤ (1 + 1 / (M : ℝ)) * Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) (w : InfinitePlace K) :
    |normAtPlace w y - normAtPlace w x| ≤ 2 * polarB K / M * normAtPlace w x := by
  have hMr : (0 : ℝ) < M := lt_of_lt_of_le (by linarith [one_le_polarB K]) hM
  have hM0 : 0 < M := by exact_mod_cast hMr
  have hD := abs_log_normAtPlace_sub_le hM0 hY₁ hY₂ hx hy w
  have hx0 : mixedEmbedding.norm x ≠ 0 := (hY₁.trans (mem_polarCell.1 hx).1.1).ne'
  have hy0 : mixedEmbedding.norm y ≠ 0 := (hY₁.trans (mem_polarCell.1 hy).1.1).ne'
  have hax : 0 < normAtPlace w x :=
    lt_of_le_of_ne (normAtPlace_nonneg w x) (Ne.symm (mixedEmbedding.norm_ne_zero_iff.1 hx0 w))
  have hay : 0 < normAtPlace w y :=
    lt_of_le_of_ne (normAtPlace_nonneg w y) (Ne.symm (mixedEmbedding.norm_ne_zero_iff.1 hy0 w))
  set D := Real.log (normAtPlace w y) - Real.log (normAtPlace w x) with hDdef
  have hD1 : |D| ≤ 1 := hD.trans ((div_le_one hMr).2 hM)
  have hexp : normAtPlace w y = normAtPlace w x * Real.exp D := by
    rw [hDdef, Real.exp_sub, Real.exp_log hay, Real.exp_log hax]
    field_simp
  have h1 := Real.abs_exp_sub_one_le hD1
  have e : normAtPlace w y - normAtPlace w x = normAtPlace w x * (Real.exp D - 1) := by
    rw [hexp]; ring
  rw [e, abs_mul, abs_of_pos hax, mul_comm]
  refine mul_le_mul_of_nonneg_right (h1.trans ?_) hax.le
  have : 2 * |D| ≤ 2 * (polarB K / M) := by linarith
  calc 2 * |D| ≤ 2 * (polarB K / M) := this
    _ = 2 * polarB K / M := by ring


theorem norm_twE_sub_le {M : ℕ} (hM : 0 < M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) (w : {w : InfinitePlace K // IsComplex w}) :
    ‖twE K w y - twE K w x‖ ≤ 2 * Real.pi / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨⟨hx1, -⟩, -, hxa, -⟩ := mem_polarCell.1 hx
  obtain ⟨⟨hy1, -⟩, -, hya, -⟩ := mem_polarCell.1 hy
  have hx0 : mixedEmbedding.norm x ≠ 0 := (hY₁.trans hx1).ne'
  have hy0 : mixedEmbedding.norm y ≠ 0 := (hY₁.trans hy1).ne'
  obtain ⟨θ, hθ, eθ⟩ := hxa w
  obtain ⟨θ', hθ', eθ'⟩ := hya w
  have key : ∀ {z : mixedSpace K} {t : ℝ}, mixedEmbedding.norm z ≠ 0 →
      ((t : ℝ) : UnitAddCircle) = angE K w z →
      twE K w z = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    intro z t hz ht
    have h1 := fourier_angOf (norm_twE hz w)
    have h2 : (fourier 1 ((t : ℝ) : UnitAddCircle) : ℂ) = twE K w z := by
      rw [ht]; exact h1
    rw [← h2, fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [key hx0 eθ, key hy0 eθ']
  refine (norm_exp_I_sub_exp_I_le _ _).trans ?_
  have e : ((κ w : ℝ) + 1) / M = (κ w : ℝ) / M + 1 / M := by ring
  rw [e] at hθ hθ'
  have h1 : |θ' - θ| ≤ 1 / (M : ℝ) := by
    rw [abs_le]
    exact ⟨by linarith [hθ.2, hθ'.1], by linarith [hθ.1, hθ'.2]⟩
  have e2 : 2 * Real.pi * θ' - 2 * Real.pi * θ = 2 * Real.pi * (θ' - θ) := by ring
  rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  calc 2 * Real.pi * |θ' - θ| ≤ 2 * Real.pi * (1 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * Real.pi / M := by ring


theorem norm_dir_sub_le {M : ℕ} (hM : 0 < M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) (w : {w : InfinitePlace K // IsComplex w}) :
    ‖y.2 w / (‖y.2 w‖ : ℂ) - x.2 w / (‖x.2 w‖ : ℂ)‖ ≤ Real.pi * (2 + (rank K : ℝ)) / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have htw := norm_twE_sub_le hM hY₁ hx hy w
  obtain ⟨⟨hx1, -⟩, -, -, hxu⟩ := mem_polarCell.1 hx
  obtain ⟨⟨hy1, -⟩, -, -, hyu⟩ := mem_polarCell.1 hy
  have hx0 : mixedEmbedding.norm x ≠ 0 := (hY₁.trans hx1).ne'
  have hy0 : mixedEmbedding.norm y ≠ 0 := (hY₁.trans hy1).ne'
  set Sx : ℝ := ∑ l, ucE K x l * argCoef K w.1 l with hSx
  set Sy : ℝ := ∑ l, ucE K y l * argCoef K w.1 l with hSy
  have hdir : ∀ (z : mixedSpace K), z.2 w / (‖z.2 w‖ : ℂ) =
      twE K w z * Complex.exp (Complex.I * ((-(∑ l, ucE K z l * argCoef K w.1 l) : ℝ) : ℂ)) := by
    intro z
    unfold twE
    rw [mul_assoc, ← Complex.exp_add]
    have : Complex.I * ((∑ l, ucE K z l * argCoef K w.1 l : ℝ) : ℂ) +
        Complex.I * ((-(∑ l, ucE K z l * argCoef K w.1 l) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  rw [hdir y, hdir x]
  have e : twE K w y * Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ)) -
      twE K w x * Complex.exp (Complex.I * ((-Sx : ℝ) : ℂ)) =
      (twE K w y - twE K w x) * Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ)) +
        twE K w x * (Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((-Sx : ℝ) : ℂ))) := by ring
  rw [e]
  have n1 : ‖Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hS : |-Sy - -Sx| ≤ Real.pi * (rank K : ℝ) / M := by
    have e1 : -Sy - -Sx = ∑ l, (ucE K x l - ucE K y l) * argCoef K w.1 l := by
      rw [hSx, hSy]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      ring
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin (rank K))),
        |(ucE K x l - ucE K y l) * argCoef K w.1 l| ≤ 1 / (M : ℝ) * Real.pi := by
      intro l _
      have h1 := hxu l
      have h2 := hyu l
      have e' : ((m l : ℝ) + 1) / M = (m l : ℝ) / M + 1 / M := by ring
      rw [e'] at h1 h2
      have h3 : |ucE K x l - ucE K y l| ≤ 1 / (M : ℝ) := by
        rw [abs_le]
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have h4 : |argCoef K w.1 l| ≤ Real.pi := by
        unfold argCoef
        rw [abs_neg]
        exact Complex.abs_arg_le_pi _
      rw [abs_mul]
      exact mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc ‖(twE K w y - twE K w x) * Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ)) +
        twE K w x * (Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((-Sx : ℝ) : ℂ)))‖
      ≤ ‖twE K w y - twE K w x‖ * 1 + 1 * |-Sy - -Sx| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, n1]
        · rw [norm_mul, norm_twE hx0 w]
          exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_exp_I_le _ _) zero_le_one
    _ ≤ 2 * Real.pi / M + Real.pi * (rank K : ℝ) / M := by
        rw [mul_one, one_mul]; exact add_le_add htw hS
    _ = Real.pi * (2 + (rank K : ℝ)) / M := by ring


theorem polarCell_close {M : ℕ} (hM : polarConst K ≤ M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    (hY₂ : Y₂ ≤ (1 + 1 / (M : ℝ)) * Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) :
    (∀ w : {w : InfinitePlace K // IsReal w},
      |y.1 w - x.1 w| ≤ 2 * polarConst K / M * |x.1 w|) ∧
    (∀ w : {w : InfinitePlace K // IsComplex w},
      ‖y.2 w - x.2 w‖ ≤ 2 * polarConst K / M * ‖x.2 w‖) := by
  have hB : polarB K ≤ M := (polarB_le_polarConst K).trans hM
  have hMr : (0 : ℝ) < M := lt_of_lt_of_le (by linarith [one_le_polarB K]) hB
  have hM0 : 0 < M := by exact_mod_cast hMr
  have hpc : 2 * polarB K / M ≤ polarConst K / M := by
    unfold polarConst
    have : 0 ≤ Real.pi * (2 + (rank K : ℝ)) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hMr.le
  have hpc1 : polarConst K / M ≤ 1 := (div_le_one hMr).2 hM
  have hpc0 : 0 ≤ polarConst K / M := le_trans (by
    have := one_le_polarB K
    positivity) hpc
  obtain ⟨-, hxs, -, -⟩ := mem_polarCell.1 hx
  obtain ⟨-, hys, -, -⟩ := mem_polarCell.1 hy
  have hx0 : mixedEmbedding.norm x ≠ 0 := (hY₁.trans (mem_polarCell.1 hx).1.1).ne'
  have hy0 : mixedEmbedding.norm y ≠ 0 := (hY₁.trans (mem_polarCell.1 hy).1.1).ne'
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have h := abs_normAtPlace_sub_le hB hY₁ hY₂ hx hy w.1
    rw [normAtPlace_apply_of_isReal w.2, normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs,
      Real.norm_eq_abs] at h
    have h1 := hxs w
    have h2 := hys w
    have hsame : |y.1 w - x.1 w| = |(|y.1 w| - |x.1 w|)| := by
      rcases Int.units_eq_one_or (sg w) with e | e
      · rw [e] at h1 h2
        simp only [Units.val_one, Int.cast_one, one_mul] at h1 h2
        rw [abs_of_pos h1, abs_of_pos h2]
      · rw [e] at h1 h2
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          Left.neg_pos_iff] at h1 h2
        rw [abs_of_neg h1, abs_of_neg h2]
        have : -y.1 w - -x.1 w = -(y.1 w - x.1 w) := by ring
        rw [this, abs_neg]
    rw [hsame]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    calc 2 * polarB K / M ≤ polarConst K / M := hpc
      _ ≤ 2 * polarConst K / M := by
          rw [mul_div_assoc]; linarith
  · have h := abs_normAtPlace_sub_le hB hY₁ hY₂ hx hy w.1
    rw [normAtPlace_apply_of_isComplex w.2, normAtPlace_apply_of_isComplex w.2] at h
    have hd := norm_dir_sub_le hM0 hY₁ hx hy w
    have hxw : (‖x.2 w‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hx0 w)
    have hyw : (‖y.2 w‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hy0 w)
    have e : y.2 w - x.2 w =
        (((‖y.2 w‖ - ‖x.2 w‖ : ℝ)) : ℂ) * (y.2 w / (‖y.2 w‖ : ℂ)) +
          (‖x.2 w‖ : ℂ) * (y.2 w / (‖y.2 w‖ : ℂ) - x.2 w / (‖x.2 w‖ : ℂ)) := by
      push_cast
      field_simp
      ring
    have ndir : ‖y.2 w / (‖y.2 w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hy0 w))]
    have hfin : ‖y.2 w - x.2 w‖ ≤
        2 * polarB K / M * ‖x.2 w‖ + ‖x.2 w‖ * (Real.pi * (2 + (rank K : ℝ)) / M) := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, ndir, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact h
      · rw [norm_mul, Complex.norm_real, norm_norm]
        exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    refine hfin.trans (le_of_eq ?_ |>.trans (mul_le_mul_of_nonneg_right
      (by rw [mul_div_assoc]; linarith : polarConst K / M ≤ 2 * polarConst K / M) (norm_nonneg _)))
    unfold polarConst
    ring


theorem norm_sub_le_of_mem_polarCell {M : ℕ} (hM : polarConst K ≤ M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    (hY₂ : Y₂ ≤ (1 + 1 / (M : ℝ)) * Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) :
    ‖y - x‖ ≤ 2 * polarConst K / M * ‖x‖ := by
  obtain ⟨hr, hc⟩ := polarCell_close hM hY₁ hY₂ hx hy
  have hB : polarB K ≤ M := (polarB_le_polarConst K).trans hM
  have hMr : (0 : ℝ) < M := lt_of_lt_of_le (by linarith [one_le_polarB K]) hB
  have hc0 : 0 ≤ 2 * polarConst K / M := by
    have := (one_le_polarB K).trans (polarB_le_polarConst K)
    positivity
  have hR : 0 ≤ 2 * polarConst K / M * ‖x‖ := mul_nonneg hc0 (norm_nonneg _)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg hR]
    intro w
    show ‖y.1 w - x.1 w‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (hr w).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x.1 w).trans (by rw [Prod.norm_def]; exact le_max_left _ _)
  · rw [pi_norm_le_iff_of_nonneg hR]
    intro w
    show ‖y.2 w - x.2 w‖ ≤ _
    refine (hc w).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    exact (norm_le_pi_norm x.2 w).trans (by rw [Prod.norm_def]; exact le_max_right _ _)

end ManinKP.Kai
end
end

-- === M72 27: Mathproof.Manin72Full.Kai.BoxGlueVolume ===
section
section












namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open NumberField.Units.dirichletUnitTheorem MeasureTheory AddCircle Module
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical Pointwise

variable {K : Type*} [Field K] [NumberField K]

lemma prod_infinitePlace (f : InfinitePlace K → ℝ) :
    ∏ w, f w = (∏ w : {w : InfinitePlace K // IsReal w}, f w.1) *
      ∏ w : {w : InfinitePlace K // IsComplex w}, f w.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => IsReal w) f]
  congr 1
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight (fun w : InfinitePlace K => not_isReal_iff_isComplex)) _ _
    (fun _ => rfl)

theorem det_mul_mixedSpace (g : mixedSpace K) :
    |LinearMap.det (LinearMap.mul ℝ (mixedSpace K) g)| = mixedEmbedding.norm g := by
  have h1 : LinearMap.mul ℝ (mixedSpace K) g =
      LinearMap.prodMap (LinearMap.mul ℝ ({w : InfinitePlace K // IsReal w} → ℝ) g.1)
        (LinearMap.mul ℝ ({w : InfinitePlace K // IsComplex w} → ℂ) g.2) :=
    LinearMap.ext fun x => rfl
  have h2 : LinearMap.mul ℝ ({w : InfinitePlace K // IsReal w} → ℝ) g.1 =
      LinearMap.pi fun w => (LinearMap.mul ℝ ℝ (g.1 w)).comp (LinearMap.proj w) :=
    LinearMap.ext fun x => rfl
  have h3 : LinearMap.mul ℝ ({w : InfinitePlace K // IsComplex w} → ℂ) g.2 =
      LinearMap.pi fun w => (LinearMap.mul ℝ ℂ (g.2 w)).comp (LinearMap.proj w) :=
    LinearMap.ext fun x => rfl
  have h4 : ∀ c : ℝ, LinearMap.det (LinearMap.mul ℝ ℝ c) = c := fun c => by
    rw [LinearMap.det_ring]; simp
  have h5 : ∀ z : ℂ, LinearMap.det (LinearMap.mul ℝ ℂ z) = Complex.normSq z := fun z => by
    rw [← Algebra.norm_complex_apply]; rfl
  rw [h1, LinearMap.det_prodMap, h2, h3, LinearMap.det_pi, LinearMap.det_pi]
  simp_rw [h4, h5]
  rw [mixedEmbedding.norm_apply, prod_infinitePlace, abs_mul, Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [normAtPlace_apply_of_isReal w.2, mult, if_pos w.2, pow_one, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [normAtPlace_apply_of_isComplex w.2, mult, if_neg (not_isReal_iff_isComplex.2 w.2),
      Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]


theorem volume_preimage_mul (g : mixedSpace K) (hg : mixedEmbedding.norm g = 1)
    (B : Set (mixedSpace K)) : volume ((fun x : mixedSpace K => g * x) ⁻¹' B) = volume B := by
  have hdet : |LinearMap.det (LinearMap.mul ℝ (mixedSpace K) g)| = 1 := by
    rw [det_mul_mixedSpace, hg]
  have hne : LinearMap.det (LinearMap.mul ℝ (mixedSpace K) g) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet
    exact zero_ne_one hdet
  have h := Measure.addHaar_preimage_linearMap (volume : Measure (mixedSpace K)) hne B
  rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_mul] at h
  exact h



lemma units_cast_mul_self (u : ℤˣ) : (((u : ℤ) : ℝ)) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma abs_units_cast (u : ℤˣ) : |(((u : ℤ) : ℝ))| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

variable (K)


noncomputable def gRad (t : Fin (rank K) → ℝ) (w : InfinitePlace K) : ℝ :=
  ∑ l, t l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))


noncomputable def gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ) : mixedSpace K :=
  (fun w => (((sg w : ℤˣ) : ℤ) : ℝ) * Real.exp (gRad K t w.1),
    fun w => Complex.exp (((gRad K t w.1 : ℝ) : ℂ) + Complex.I * ((φ w : ℝ) : ℂ)))

variable {K}

theorem normAtPlace_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ)
    (w : InfinitePlace K) : normAtPlace w (gEl K sg φ t) = Real.exp (gRad K t w) := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]
    show ‖(((sg ⟨w, hw⟩ : ℤˣ) : ℤ) : ℝ) * Real.exp (gRad K t w)‖ = _
    rw [norm_mul, Real.norm_eq_abs, abs_units_cast, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  · rw [normAtPlace_apply_of_isComplex hw]
    show ‖Complex.exp (((gRad K t w : ℝ) : ℂ) + Complex.I * ((φ ⟨w, hw⟩ : ℝ) : ℂ))‖ = _
    rw [Complex.norm_exp]
    simp

theorem norm_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ) :
    mixedEmbedding.norm (gEl K sg φ t) = 1 := by
  rw [mixedEmbedding.norm_apply]
  simp_rw [normAtPlace_gEl]
  have h : ∀ w : InfinitePlace K, Real.exp (gRad K t w) ^ mult w =
      Real.exp ((mult w : ℝ) * gRad K t w) := fun w => by rw [← Real.exp_nat_mul]
  simp_rw [h]
  rw [← Real.exp_sum]
  have hz : ∑ w : InfinitePlace K, (mult w : ℝ) * gRad K t w = 0 := by
    unfold gRad
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h0 := sum_mult_mul_log (fundSystem K l)
    calc ∑ w : InfinitePlace K, (mult w : ℝ) *
          (t l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)))
        = t l * ∑ w : InfinitePlace K, (mult w : ℝ) *
            Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  rw [hz, Real.exp_zero]

theorem logMap_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ) :
    logMap (gEl K sg φ t) = (logBasis K).equivFun.symm t := by
  ext w
  rw [logMap_apply_of_norm_eq_one (norm_gEl sg φ t), normAtPlace_gEl, Real.log_exp,
    Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  unfold gRad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, logBasis_apply, logEmbedding_component, smul_eq_mul]
  ring

theorem ucE_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ) (l : Fin (rank K)) :
    ucE K (gEl K sg φ t) l = t l := by
  unfold ucE
  rw [logMap_gEl, LinearEquiv.apply_symm_apply]

theorem twE_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ)
    (w : {w : InfinitePlace K // IsComplex w}) :
    twE K w (gEl K sg φ t) =
      Complex.exp (Complex.I * ((φ w + ∑ l, t l * argCoef K w.1 l : ℝ) : ℂ)) := by
  unfold twE
  simp_rw [ucE_gEl]
  have e1 : (gEl K sg φ t).2 w =
      Complex.exp (((gRad K t w.1 : ℝ) : ℂ) + Complex.I * ((φ w : ℝ) : ℂ)) := rfl
  have e2 : ‖(gEl K sg φ t).2 w‖ = Real.exp (gRad K t w.1) := by
    rw [e1, Complex.norm_exp]
    simp
  rw [e2, e1, Complex.exp_add, Complex.ofReal_exp,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem angE_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ)
    (w : {w : InfinitePlace K // IsComplex w}) :
    angE K w (gEl K sg φ t) =
      (((φ w + ∑ l, t l * argCoef K w.1 l) / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  unfold angE
  rw [twE_gEl, angOf_exp]

variable (K)


noncomputable def trEl (M : ℕ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (dκ : {w : InfinitePlace K // IsComplex w} → ℤ) (dm : Fin (rank K) → ℤ) : mixedSpace K :=
  gEl K sg
    (fun w => 2 * Real.pi * ((dκ w : ℝ) / M) - ∑ l, ((dm l : ℝ) / M) * argCoef K w.1 l)
    (fun l => (dm l : ℝ) / M)

variable {K}

theorem angE_trEl (M : ℕ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (dκ : {w : InfinitePlace K // IsComplex w} → ℤ) (dm : Fin (rank K) → ℤ)
    (w : {w : InfinitePlace K // IsComplex w}) :
    angE K w (trEl K M sg dκ dm) = (((dκ w : ℝ) / M : ℝ) : UnitAddCircle) := by
  unfold trEl
  rw [angE_gEl]
  congr 1
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  ring


theorem mul_mem_polarCell {M : ℕ} {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    (sg' : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (dκ : {w : InfinitePlace K // IsComplex w} → ℤ) (dm : Fin (rank K) → ℤ)
    {x : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m) :
    trEl K M sg' dκ dm * x ∈ polarCell K M Y₁ Y₂ (sg' * sg) (dκ + κ) (dm + m) := by
  obtain ⟨⟨h1, h2⟩, hs, ha, hu⟩ := mem_polarCell.1 hx
  have hg1 : mixedEmbedding.norm (trEl K M sg' dκ dm) = 1 := norm_gEl _ _ _
  have hg : mixedEmbedding.norm (trEl K M sg' dκ dm) ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hx0 : mixedEmbedding.norm x ≠ 0 := (lt_of_le_of_lt hY₁ h1).ne'
  have hn : mixedEmbedding.norm (trEl K M sg' dκ dm * x) = mixedEmbedding.norm x := by
    rw [map_mul, hg1, one_mul]
  refine mem_polarCell.2 ⟨⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, fun w => ?_, fun w => ?_,
    fun l => ?_⟩
  · have e : (trEl K M sg' dκ dm * x).1 w =
        ((((sg' w : ℤˣ) : ℤ) : ℝ) * Real.exp (gRad K (fun l => (dm l : ℝ) / M) w.1)) * x.1 w :=
      rfl
    have e' : ((((sg' * sg) w : ℤˣ) : ℤ) : ℝ) = (((sg' w : ℤˣ) : ℤ) : ℝ) * (((sg w : ℤˣ) : ℤ) : ℝ) := by
      rw [Pi.mul_apply]; push_cast; rfl
    rw [e, e']
    have h3 := hs w
    have h4 := units_cast_mul_self (sg' w)
    have h5 := Real.exp_pos (gRad K (fun l => (dm l : ℝ) / M) w.1)
    calc (0 : ℝ) < Real.exp (gRad K (fun l => (dm l : ℝ) / M) w.1) *
          ((((sg w : ℤˣ) : ℤ) : ℝ) * x.1 w) := mul_pos h5 h3
      _ = ((((sg' w : ℤˣ) : ℤ) : ℝ) * (((sg' w : ℤˣ) : ℤ) : ℝ)) *
          (Real.exp (gRad K (fun l => (dm l : ℝ) / M) w.1) *
            ((((sg w : ℤˣ) : ℤ) : ℝ) * x.1 w)) := by rw [h4, one_mul]
      _ = _ := by ring
  · rw [angE_mul hg hx0, angE_trEl]
    have h3 := add_mem_arc (ha w) ((dκ w : ℝ) / M)
    have e1 : (((dκ + κ) w : ℤ) : ℝ) / M = (dκ w : ℝ) / M + (κ w : ℝ) / M := by
      rw [Pi.add_apply]; push_cast; ring
    have e2 : ((((dκ + κ) w : ℤ) : ℝ) + 1) / M = (dκ w : ℝ) / M + ((κ w : ℝ) + 1) / M := by
      rw [Pi.add_apply]; push_cast; ring
    rw [e1, e2]
    exact h3
  · rw [ucE_mul hg hx0]
    have e0 : ucE K (trEl K M sg' dκ dm) l = (dm l : ℝ) / M := ucE_gEl _ _ _ l
    have h3 := hu l
    have e1 : (((dm + m) l : ℤ) : ℝ) / M = (dm l : ℝ) / M + (m l : ℝ) / M := by
      rw [Pi.add_apply]; push_cast; ring
    have e2 : ((((dm + m) l : ℤ) : ℝ) + 1) / M = (dm l : ℝ) / M + ((m l : ℝ) + 1) / M := by
      rw [Pi.add_apply]; push_cast; ring
    rw [e0, e1, e2]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

theorem volume_polarCell_le {M : ℕ} {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁)
    (sg sg' : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ κ' : {w : InfinitePlace K // IsComplex w} → ℤ) (m m' : Fin (rank K) → ℤ) :
    volume (polarCell K M Y₁ Y₂ sg κ m) ≤ volume (polarCell K M Y₁ Y₂ sg' κ' m') := by
  have hsub : polarCell K M Y₁ Y₂ sg κ m ⊆
      (fun x : mixedSpace K => trEl K M (sg' * sg) (κ' - κ) (m' - m) * x) ⁻¹'
        polarCell K M Y₁ Y₂ sg' κ' m' := by
    intro x hx
    have h := mul_mem_polarCell hY₁ (sg' * sg) (κ' - κ) (m' - m) hx
    have e1 : sg' * sg * sg = sg' := by
      funext w
      rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, Int.units_mul_self, mul_one]
    rw [e1, sub_add_cancel, sub_add_cancel] at h
    exact h
  exact (measure_mono hsub).trans (le_of_eq (volume_preimage_mul _ (norm_gEl _ _ _) _))


theorem volume_polarCell_eq {M : ℕ} {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁)
    (sg sg' : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ κ' : {w : InfinitePlace K // IsComplex w} → ℤ) (m m' : Fin (rank K) → ℤ) :
    volume (polarCell K M Y₁ Y₂ sg κ m) = volume (polarCell K M Y₁ Y₂ sg' κ' m') :=
  le_antisymm (volume_polarCell_le hY₁ sg sg' κ κ' m m') (volume_polarCell_le hY₁ sg' sg κ' κ m' m)



theorem volume_polarCell_zero_left (M : ℕ) {Y : ℝ} (hY : 0 < Y)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    volume (polarCell K M 0 Y sg κ m) = ENNReal.ofReal Y * volume (polarCell K M 0 1 sg κ m) := by
  have hn : finrank ℚ K ≠ 0 := (finrank_pos (R := ℚ) (M := K)).ne'
  set c : ℝ := Y ^ ((finrank ℚ K : ℝ)⁻¹) with hc_def
  have hc : 0 < c := Real.rpow_pos_of_pos hY _
  have hcn : c ^ finrank ℚ K = Y := Real.rpow_inv_natCast_pow hY.le hn
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have hnorm : ∀ x : mixedSpace K,
      mixedEmbedding.norm (c⁻¹ • x) = Y⁻¹ * mixedEmbedding.norm x := fun x => by
    rw [mixedEmbedding.norm_smul, abs_of_pos hci, inv_pow, hcn]
  have hset : polarCell K M 0 Y sg κ m = c • polarCell K M 0 1 sg κ m := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_polarCell, mem_polarCell]
    have hfst : ∀ w, (c⁻¹ • x).1 w = c⁻¹ * x.1 w := fun w => rfl
    constructor
    · rintro ⟨⟨h1, h2⟩, hs, ha, hu⟩
      have hx : mixedEmbedding.norm x ≠ 0 := h1.ne'
      refine ⟨⟨?_, ?_⟩, fun w => ?_, fun w => ?_, fun l => ?_⟩
      · rw [hnorm]; exact mul_pos (inv_pos.2 hY) h1
      · rw [hnorm, inv_mul_le_iff₀ hY, mul_one]; exact h2
      · rw [hfst, mul_left_comm]; exact mul_pos hci (hs w)
      · rw [angE_smul hx hci]; exact ha w
      · rw [ucE_smul hx hci.ne']; exact hu l
    · rintro ⟨⟨h1, h2⟩, hs, ha, hu⟩
      have hx0 : 0 < mixedEmbedding.norm x := by
        rcases (mixedEmbedding.norm_nonneg x).eq_or_lt with h0 | h0
        · rw [hnorm, ← h0, mul_zero] at h1
          exact absurd h1 (lt_irrefl _)
        · exact h0
      have hx : mixedEmbedding.norm x ≠ 0 := hx0.ne'
      refine ⟨⟨hx0, ?_⟩, fun w => ?_, fun w => ?_, fun l => ?_⟩
      · rw [hnorm, inv_mul_le_iff₀ hY, mul_one] at h2; exact h2
      · have h3 := hs w
        rw [hfst, mul_left_comm] at h3
        have h4 : (0 : ℝ) < c * (c⁻¹ * ((((sg w : ℤˣ) : ℤ) : ℝ) * x.1 w)) := mul_pos hc h3
        rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h4
      · have h3 := ha w
        rw [angE_smul hx hci] at h3; exact h3
      · have h3 := hu l
        rw [ucE_smul hx hci.ne'] at h3; exact h3
  rw [hset, Measure.addHaar_smul, mixedEmbedding.finrank, hcn, abs_of_pos hY]



lemma coe_fract (y : ℝ) : ((Int.fract y : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
  have h : Int.fract y = y - (⌊y⌋ : ℝ) := rfl
  rw [h, AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
  exact ⟨⌊y⌋, by simp⟩

lemma exists_fin_Ico {M : ℕ} (hM : 0 < M) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    ∃ k : Fin M, θ ∈ Set.Ico ((((k : ℕ) : ℤ) : ℝ) / M) (((((k : ℕ) : ℤ) : ℝ) + 1) / M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ ⌊θ * M⌋ := Int.floor_nonneg.2 (mul_nonneg hθ.1 hMr.le)
  have h1 : ⌊θ * M⌋ < (M : ℤ) := by
    rw [Int.floor_lt]
    have : θ * M < 1 * M := mul_lt_mul_of_pos_right hθ.2 hMr
    simpa using this
  have h2 : ((⌊θ * M⌋.toNat : ℕ) : ℤ) = ⌊θ * M⌋ := Int.toNat_of_nonneg h0
  have h3 : ⌊θ * M⌋.toNat < M := by
    have : ((⌊θ * M⌋.toNat : ℕ) : ℤ) < (M : ℤ) := by rw [h2]; exact h1
    exact_mod_cast this
  refine ⟨⟨⌊θ * M⌋.toNat, h3⟩, ?_⟩
  show θ ∈ Set.Ico ((((⌊θ * M⌋.toNat : ℕ) : ℤ) : ℝ) / M)
    (((((⌊θ * M⌋.toNat : ℕ) : ℤ) : ℝ) + 1) / M)
  rw [h2]
  exact ⟨by rw [div_le_iff₀ hMr]; exact Int.floor_le _,
    by rw [lt_div_iff₀ hMr]; exact Int.lt_floor_add_one _⟩

lemma int_eq_of_mem_Ico {M : ℕ} (hM : 0 < M) {k k' : ℤ} {θ : ℝ}
    (h : θ ∈ Set.Ico ((k : ℝ) / M) (((k : ℝ) + 1) / M))
    (h' : θ ∈ Set.Ico ((k' : ℝ) / M) (((k' : ℝ) + 1) / M)) : k = k' := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : ⌊θ * M⌋ = k := by
    rw [Int.floor_eq_iff]
    exact ⟨by have := h.1; rwa [div_le_iff₀ hMr] at this,
      by have := h.2; rwa [lt_div_iff₀ hMr] at this⟩
  have e2 : ⌊θ * M⌋ = k' := by
    rw [Int.floor_eq_iff]
    exact ⟨by have := h'.1; rwa [div_le_iff₀ hMr] at this,
      by have := h'.2; rwa [lt_div_iff₀ hMr] at this⟩
  rw [← e1, e2]

lemma Ico_fin_subset {M : ℕ} (hM : 0 < M) (k : Fin M) :
    Set.Ico ((((k : ℕ) : ℤ) : ℝ) / M) (((((k : ℕ) : ℤ) : ℝ) + 1) / M) ⊆ Set.Ico (0 : ℝ) 1 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  intro θ hθ
  have hk : ((((k : ℕ) : ℤ) : ℝ)) + 1 ≤ M := by
    have : (k : ℕ) + 1 ≤ M := k.2
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ (((k : ℕ) : ℤ) : ℝ) := by positivity
  refine ⟨le_trans (div_nonneg hk0 hMr.le) hθ.1, lt_of_lt_of_le hθ.2 ?_⟩
  rw [div_le_one hMr]
  exact hk

variable (K)


abbrev CellIdx (M : ℕ) : Type _ :=
  ({w : InfinitePlace K // IsReal w} → ℤˣ) × ({w : InfinitePlace K // IsComplex w} → Fin M) ×
    (Fin (rank K) → Fin M)


def cellP (M : ℕ) (p : CellIdx K M) : Set (mixedSpace K) :=
  polarCell K M 0 1 p.1 (fun w => ((p.2.1 w : ℕ) : ℤ)) (fun l => ((p.2.2 l : ℕ) : ℤ))

variable {K}

theorem normLeOne_eq_iUnion {M : ℕ} (hM : 0 < M) : normLeOne K = ⋃ p : CellIdx K M, cellP K M p := by
  ext x
  rw [Set.mem_iUnion, mem_normLeOne, mem_fundamentalCone_iff_ucE]
  constructor
  · rintro ⟨⟨hu, hx⟩, h1⟩
    have hx0 : 0 < mixedEmbedding.norm x := lt_of_le_of_ne (mixedEmbedding.norm_nonneg x) (Ne.symm hx)
    have hκ : ∀ w : {w : InfinitePlace K // IsComplex w}, ∃ k : Fin M,
        angE K w x ∈ arc ((((k : ℕ) : ℤ) : ℝ) / M) (((((k : ℕ) : ℤ) : ℝ) + 1) / M) := by
      intro w
      obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (angE K w x)
      obtain ⟨k, hk⟩ := exists_fin_Ico hM (θ := Int.fract y) ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
      exact ⟨k, Int.fract y, hk, (coe_fract y).trans hy⟩
    have hm : ∀ l : Fin (rank K), ∃ k : Fin M,
        ucE K x l ∈ Set.Ico ((((k : ℕ) : ℤ) : ℝ) / M) (((((k : ℕ) : ℤ) : ℝ) + 1) / M) :=
      fun l => exists_fin_Ico hM (hu l)
    choose κ hκ' using hκ
    choose m hm' using hm
    refine ⟨(fun w => if 0 < x.1 w then 1 else -1, κ, m), ?_⟩
    refine mem_polarCell.2 ⟨⟨hx0, h1⟩, fun w => ?_, hκ', hm'⟩
    have hw := fst_ne_zero_of_norm_ne_zero hx w
    show 0 < ((((if 0 < x.1 w then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ)) * x.1 w
    split_ifs with hpos
    · simpa using hpos
    · have : x.1 w < 0 := lt_of_le_of_ne (not_lt.1 hpos) hw
      simpa using this
  · rintro ⟨p, hp⟩
    obtain ⟨⟨h1, h2⟩, _, _, hu⟩ := mem_polarCell.1 hp
    exact ⟨⟨fun l => Ico_fin_subset hM (p.2.2 l) (hu l), h1.ne'⟩, h2⟩

theorem cellP_disjoint {M : ℕ} (hM : 0 < M) {p p' : CellIdx K M} (hne : p ≠ p') :
    Disjoint (cellP K M p) (cellP K M p') := by
  rw [Set.disjoint_left]
  intro x hp hp'
  obtain ⟨_, hs, ha, hu⟩ := mem_polarCell.1 hp
  obtain ⟨_, hs', ha', hu'⟩ := mem_polarCell.1 hp'
  apply hne
  refine Prod.ext (funext fun w => ?_) (Prod.ext (funext fun w => ?_) (funext fun l => ?_))
  · have h1 := hs w
    have h2 := hs' w
    rcases Int.units_eq_one_or (p.1 w) with e | e <;>
      rcases Int.units_eq_one_or (p'.1 w) with e' | e' <;> rw [e] at h1 ⊢ <;> rw [e'] at h2 ⊢
    · exfalso
      simp at h1 h2
      linarith
    · exfalso
      simp at h1 h2
      linarith
  · obtain ⟨θ, hθ, e⟩ := ha w
    obtain ⟨θ', hθ', e'⟩ := ha' w
    have hθ1 := Ico_fin_subset hM (p.2.1 w) hθ
    have hθ1' := Ico_fin_subset hM (p'.2.1 w) hθ'
    have heq : θ = θ' := by
      have h : ((θ : ℝ) : UnitAddCircle) = (θ' : UnitAddCircle) := e.trans e'.symm
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hθ1) (by simpa using hθ1')] at h
      exact h
    rw [← heq] at hθ'
    have := int_eq_of_mem_Ico hM hθ hθ'
    exact Fin.ext (by exact_mod_cast this)
  · have := int_eq_of_mem_Ico hM (hu l) (hu' l)
    exact Fin.ext (by exact_mod_cast this)

theorem card_cellIdx (M : ℕ) : Fintype.card (CellIdx K M) =
    2 ^ nrRealPlaces K * M ^ (nrComplexPlaces K + rank K) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_units_int, Fintype.card_fin, Fintype.card_fin, pow_add]

theorem volume_normLeOne_ne_top : volume (normLeOne K) ≠ ⊤ := by
  rw [volume_normLeOne]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)) ENNReal.ofReal_ne_top


theorem volume_polarCell {M : ℕ} (hM : 0 < M) {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁) (hY : Y₁ ≤ Y₂)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    volume (polarCell K M Y₁ Y₂ sg κ m) =
      ENNReal.ofReal ((Y₂ - Y₁) * (volume (normLeOne K)).toReal /
        (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K))) := by
  set V0 := volume (polarCell K M 0 1 (1 : {w : InfinitePlace K // IsReal w} → ℤˣ) 0 0) with hV0
  have hall : ∀ (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
      (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ),
      volume (polarCell K M 0 1 sg κ m) = V0 := fun sg κ m =>
    volume_polarCell_eq (le_refl _) _ _ _ _ _ _
  have hcard0 : (0 : ℝ) < 2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K) := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hsum : volume (normLeOne K) =
      ((2 ^ nrRealPlaces K * M ^ (nrComplexPlaces K + rank K) : ℕ) : ENNReal) * V0 := by
    rw [normLeOne_eq_iUnion hM, measure_iUnion (fun p p' hne => cellP_disjoint hM hne)
      (fun p => measurableSet_polarCell _ _ _ _ _ _), tsum_fintype]
    have : ∀ p : CellIdx K M, volume (cellP K M p) = V0 := fun p => hall _ _ _
    rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_const, Finset.card_univ,
      card_cellIdx, nsmul_eq_mul]
  have hV0top : V0 ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (by
      have : (2 ^ nrRealPlaces K * M ^ (nrComplexPlaces K + rank K) : ℕ) ≠ 0 :=
        Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hM.ne')
      exact_mod_cast this)] at hsum
    exact volume_normLeOne_ne_top hsum
  have hV0real : V0.toReal = (volume (normLeOne K)).toReal /
      (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) := by
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    push_cast
    field_simp
  have hzero : ∀ Y : ℝ, 0 ≤ Y → volume (polarCell K M 0 Y sg κ m) = ENNReal.ofReal (Y * V0.toReal) := by
    intro Y hY0
    rcases hY0.eq_or_lt with h0 | h0
    · have hemp : polarCell K M 0 Y sg κ m = ∅ := by
        ext x
        rw [mem_polarCell, ← h0]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩
          exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
        · intro h; exact absurd h (Set.notMem_empty x)
      rw [hemp, measure_empty, ← h0, zero_mul, ENNReal.ofReal_zero]
    · rw [volume_polarCell_zero_left M h0, hall, ENNReal.ofReal_mul h0.le,
        ENNReal.ofReal_toReal hV0top]
  have hdiff : polarCell K M Y₁ Y₂ sg κ m =
      polarCell K M 0 Y₂ sg κ m \ polarCell K M 0 Y₁ sg κ m := by
    ext x
    rw [Set.mem_diff, mem_polarCell, mem_polarCell, mem_polarCell]
    constructor
    · rintro ⟨hν, hr⟩
      exact ⟨⟨⟨lt_of_le_of_lt hY₁ hν.1, hν.2⟩, hr⟩, fun h => absurd h.1.2 (not_le.2 hν.1)⟩
    · rintro ⟨⟨hν, hr⟩, hn⟩
      exact ⟨⟨lt_of_not_ge fun hle => hn ⟨⟨hν.1, hle⟩, hr⟩, hν.2⟩, hr⟩
  have hsubset : polarCell K M 0 Y₁ sg κ m ⊆ polarCell K M 0 Y₂ sg κ m := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, hr⟩ := mem_polarCell.1 hx
    exact mem_polarCell.2 ⟨⟨h1, h2.trans hY⟩, hr⟩
  rw [hdiff, measure_diff hsubset (measurableSet_polarCell _ _ _ _ _ _).nullMeasurableSet
    (by rw [hzero Y₁ hY₁]; exact ENNReal.ofReal_ne_top), hzero Y₁ hY₁, hzero Y₂ (hY₁.trans hY),
    ← ENNReal.ofReal_sub _ (mul_nonneg hY₁ ENNReal.toReal_nonneg), hV0real]
  congr 1
  ring

end ManinKP.Kai
end
end

-- === M72 28: Mathproof.Manin72Full.Kai.BoxMainVolume ===
section
section


























namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset MeasureTheory
open NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.Units


theorem measure_image_zlatticeCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L)
    (S : Set (ι → ℝ)) :
    μ ((b.ofZLatticeBasis ℝ L).equivFun.symm '' S) =
      ENNReal.ofReal (ZLattice.covolume L μ) * volume S := by
  set B : Basis ι ℝ E := b.ofZLatticeBasis ℝ L with hB
  let f : (ι → ℝ) ≃L[ℝ] E := B.equivFun.symm.toContinuousLinearEquiv
  have hvol : (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar := by
    rw [Basis.addHaar_def, Basis.parallelepiped_basisFun]
    exact (addHaarMeasure_eq_volume_pi ι).symm
  have hmap : Measure.map f volume = B.addHaar := by
    rw [hvol, Basis.map_addHaar]
    congr 1
    refine Basis.eq_of_apply_eq fun i => ?_
    simp [f, Basis.equivFun_symm_apply, Pi.single_apply]
  have hμ : μ = μ B.parallelepiped • B.addHaar := by
    rw [Basis.addHaar_def]
    exact Measure.addHaarMeasure_unique μ B.parallelepiped
  have hc : μ B.parallelepiped = ENNReal.ofReal (ZLattice.covolume L μ) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ),
      measureReal_def, ENNReal.ofReal_toReal
        ((ZSpan.fundamentalDomain_isBounded B).measure_lt_top.ne)]
    exact (measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped B μ)).symm
  have h1 := congrArg (fun ν : Measure E => ν (f '' S)) hμ
  simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : Measure.map (⇑f) volume (f '' S) = volume (f ⁻¹' (f '' S)) :=
    f.toHomeomorph.toMeasurableEquiv.map_apply (f '' S)
  rw [hmap, f.injective.preimage_image] at h2
  show μ (f '' S) = _
  rw [h1, h2, hc]

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def coordMap {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (y : ι → ℝ) : mixedSpace K :=
  ∑ i, y i • mixedEmbedding K (((β i : a) : 𝓞 K) : K)


theorem coordMap_intCast {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    coordMap β (fun i => (v i : ℝ)) = mixedEmbedding K ((pt β v : 𝓞 K) : K) := by
  unfold coordMap pt
  rw [Basis.equivFun_symm_apply]
  show ∑ i, (v i : ℝ) • mixedEmbedding K (algebraMap (𝓞 K) K ((β i : a) : 𝓞 K)) =
    mixedEmbedding K (algebraMap (𝓞 K) K ((∑ i, v i • β i : a) : 𝓞 K))
  rw [Submodule.coe_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (((v i • β i : a) : 𝓞 K)) = v i • ((β i : a) : 𝓞 K) := by
    first | exact Submodule.coe_smul_of_tower _ _ | simp
  rw [h, Int.cast_smul_eq_zsmul, map_zsmul, map_zsmul]


noncomputable def idealLatticeEquiv (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) :
    a ≃ₗ[ℤ] mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩) := by
  let g0 : a →+ mixedSpace K :=
    (((mixedEmbedding K : K →+* mixedSpace K).toAddMonoidHom.comp
      (algebraMap (𝓞 K) K).toAddMonoidHom).comp a.subtype.toAddMonoidHom)
  have hmem : ∀ x : a, g0.toIntLinearMap x ∈ mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩) := by
    intro x
    rw [mem_idealLattice]
    refine ⟨algebraMap (𝓞 K) K (x : 𝓞 K), ?_, rfl⟩
    rw [SetLike.mem_coe, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
    exact ⟨x, x.2, rfl⟩
  refine LinearEquiv.ofBijective (g0.toIntLinearMap.codRestrict _ hmem) ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : g0 x = g0 y := congrArg Subtype.val hxy
    have h2 : algebraMap (𝓞 K) K (x : 𝓞 K) = algebraMap (𝓞 K) K (y : 𝓞 K) :=
      mixedEmbedding_injective K h1
    exact Subtype.ext (RingOfIntegers.coe_injective h2)
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, rfl⟩ := (mem_idealLattice K _).1 hy
    rw [SetLike.mem_coe, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

lemma idealLatticeEquiv_apply (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (x : a) :
    ((idealLatticeEquiv a ha x : mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩)) : mixedSpace K) =
      mixedEmbedding K ((x : 𝓞 K) : K) := rfl

open scoped Classical in


theorem volume_coordMap_image {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    (S : Set (ι → ℝ)) :
    volume (coordMap β '' S) =
      ENNReal.ofReal ((Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
        √|(discr K : ℝ)|) * volume S := by
  classical
  set I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
    FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ with hI
  let b : Basis ι ℤ (mixedEmbedding.idealLattice K I) := β.map (idealLatticeEquiv a ha)
  have key := measure_image_zlatticeCoord (volume : Measure (mixedSpace K))
    (mixedEmbedding.idealLattice K I) b S
  have himg : coordMap β '' S =
      (b.ofZLatticeBasis ℝ (mixedEmbedding.idealLattice K I)).equivFun.symm '' S := by
    refine Set.image_congr fun y _ => ?_
    rw [Basis.equivFun_symm_apply]
    unfold coordMap
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.ofZLatticeBasis_apply]
    rfl
  rw [himg, key, covolume_idealLattice K I, hI, FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_absNorm]
  simp

open scoped Classical in

theorem volume_real_normLeOne (K : Type*) [Field K] [NumberField K] :
    (volume (fundamentalCone.normLeOne K)).toReal =
      2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * regulator K := by
  classical
  rw [fundamentalCone.volume_normLeOne, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (regulator_pos K).le]
  simp




theorem covolume_div_cone_eq_residue_inv (K : Type*) [Field K] [NumberField K]
    {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) :
    ((Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K * √|(discr K : ℝ)|) /
      ((Ideal.absNorm a : ℝ) * (classNumber K : ℝ) *
        ((2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * regulator K) /
          (torsionOrder K : ℝ))) = (dedekindZeta_residue K)⁻¹ := by
  have hN : (Ideal.absNorm a : ℝ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.2 ha)
  have hh : (classNumber K : ℝ) ≠ 0 := by exact_mod_cast (classNumber_pos K).ne'
  have hw : (torsionOrder K : ℝ) ≠ 0 := by exact_mod_cast (torsionOrder_pos K).ne'
  have hR : regulator K ≠ 0 := (regulator_pos K).ne'
  have hd : √|(discr K : ℝ)| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [dedekindZeta_residue_def, mul_pow, inv_pow]
  field_simp

end ManinKP.Kai
end
end

-- === M72 29: Mathproof.Manin72Full.Kai.BoxMainHecke ===
section
section

























namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma BoxMain.pt_zero {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : pt β 0 = 0 := by
  unfold pt; rw [map_zero]; rfl

lemma BoxMain.pt_sub {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) :
    pt β (v - w) = pt β v - pt β w := by
  unfold pt; rw [map_sub]; rfl

lemma BoxMain.pt_zsmul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℤ) (w : ι → ℤ) :
    pt β (m • w) = (m : 𝓞 K) * pt β w := by
  have h := BoxFourier.pt_add_zsmul β 0 w m
  rw [zero_add] at h
  rw [h, BoxMain.pt_zero, zero_add, zsmul_eq_mul]

lemma BoxMain.pt_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (pt β) :=
  fun _ _ h => β.equivFun.symm.injective (Subtype.ext h)

lemma BoxMain.exists_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {z : 𝓞 K} (hz : z ∈ a) :
    ∃ w : ι → ℤ, pt β w = z :=
  ⟨fun i => β.repr ⟨z, hz⟩ i, BoxFourier.pt_repr β hz⟩

lemma BoxMain.exists_smul_of_mem_span_mul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {x : 𝓞 K}
    (hx : x ∈ Ideal.span {(q : 𝓞 K)} * a) : ∃ w : ι → ℤ, x = pt β ((q : ℤ) • w) := by
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
  obtain ⟨w, rfl⟩ := BoxMain.exists_pt_eq β hz
  exact ⟨w, by rw [BoxMain.pt_zsmul, Int.cast_natCast]⟩

lemma BoxMain.pt_smul_mem_span_mul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (w : ι → ℤ) :
    pt β ((q : ℤ) • w) ∈ Ideal.span {(q : 𝓞 K)} * a := by
  rw [BoxMain.pt_zsmul, Int.cast_natCast]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (pt_mem β w)

lemma BoxMain.span_add_sup {J : Ideal (𝓞 K)} (x z : 𝓞 K) (hz : z ∈ J) :
    Ideal.span {x + z} ⊔ J = Ideal.span {x} ⊔ J := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
      (Ideal.mem_sup_right hz)
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have h := Ideal.sub_mem (Ideal.span {x + z} ⊔ J)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (x + z)))
      (Ideal.mem_sup_right hz : z ∈ Ideal.span {x + z} ⊔ J)
    simpa using h


noncomputable def classInd (q : ℕ) (c : ι → ℤ) : (ι → ℤ) → ℂ :=
  fun v => if ∀ i, (q : ℤ) ∣ v i - c i then 1 else 0


lemma dvd_coords_iff {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (v : ι → ℤ) :
    (∀ i, (q : ℤ) ∣ v i) ↔ pt β v ∈ Ideal.span {(q : 𝓞 K)} * a := by
  constructor
  · intro h
    choose w hw using h
    have e : v = (q : ℤ) • w := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul]
      exact hw i
    rw [e]
    exact BoxMain.pt_smul_mem_span_mul β q w
  · intro h i
    obtain ⟨w, hw⟩ := BoxMain.exists_smul_of_mem_span_mul β q h
    have e : v = (q : ℤ) • w := BoxMain.pt_injective β hw
    rw [e, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

open Classical in

lemma classInd_resPart {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) {x : 𝓞 K}
    (hx : x ∈ a) :
    resPart β (classInd q c) x =
      if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0 := by
  rw [BoxFourier.resPart_of_mem β _ hx]
  have h := dvd_coords_iff β q ((fun i => β.repr ⟨x, hx⟩ i) - c)
  rw [BoxMain.pt_sub, BoxFourier.pt_repr β hx] at h
  unfold classInd
  exact if_congr h rfl rfl

open Classical in
lemma mem_genGrid {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (u : ι → ℕ) :
    u ∈ genGrid β q ↔ u ∈ grid ι q ∧
      Ideal.span {pt β (fun i => (u i : ℤ))} ⊔ Ideal.span {(q : 𝓞 K)} * a = a := by
  unfold genGrid
  rw [Finset.mem_filter]

open Classical in


theorem sum_genGrid_classInd {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (c : ι → ℤ) (η : (𝓞 K)ˣ) :
    ∑ u ∈ genGrid β q, resPart β (classInd q c) ((η : 𝓞 K) * pt β (fun i => (u i : ℤ))) =
      if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then 1 else 0 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hmem : ∀ v : ι → ℤ, (η : 𝓞 K) * pt β v ∈ a := fun v => a.mul_mem_left _ (pt_mem β v)
  rw [Finset.sum_congr rfl
    (fun u _ => classInd_resPart β q c (hmem (fun i => (u i : ℤ))))]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- the unique point of the grid in the class of `η⁻¹ · pt c`
  obtain ⟨w, hw⟩ := BoxMain.exists_pt_eq β (a.mul_mem_left (((η⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) (pt_mem β c))
  have hr : ∀ i, (((w i % q).toNat : ℕ) : ℤ) = w i % q := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  have hu0g : (fun i => (w i % q).toNat) ∈ grid ι q := by
    rw [grid, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, ← Nat.cast_lt (α := ℤ), hr i]
    exact Int.emod_lt_of_pos _ hq'
  have hu0 : (η : 𝓞 K) * pt β (fun i => (((w i % q).toNat : ℕ) : ℤ)) - pt β c ∈
      Ideal.span {(q : 𝓞 K)} * a := by
    have h1 : pt β ((fun i => (((w i % q).toNat : ℕ) : ℤ)) - w) ∈
        Ideal.span {(q : 𝓞 K)} * a := by
      refine (dvd_coords_iff β q _).1 fun i => ?_
      show (q : ℤ) ∣ (((w i % q).toNat : ℕ) : ℤ) - w i
      rw [hr i]
      exact (Int.mod_modEq (w i) q).symm.dvd
    have h2 : (η : 𝓞 K) * pt β (fun i => (((w i % q).toNat : ℕ) : ℤ)) - pt β c =
        (η : 𝓞 K) * pt β ((fun i => (((w i % q).toNat : ℕ) : ℤ)) - w) := by
      rw [BoxMain.pt_sub, hw, mul_sub, Units.mul_inv_cancel_left]
    rw [h2]
    exact Ideal.mul_mem_left _ _ h1
  have huniq : ∀ u ∈ grid ι q, (η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c ∈
      Ideal.span {(q : 𝓞 K)} * a → u = fun i => (w i % q).toNat := by
    intro u hu hcond
    have h3 : (η : 𝓞 K) * pt β ((fun i => (u i : ℤ)) -
        (fun i => (((w i % q).toNat : ℕ) : ℤ))) ∈ Ideal.span {(q : 𝓞 K)} * a := by
      have h := Ideal.sub_mem _ hcond hu0
      have e : (η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c -
          ((η : 𝓞 K) * pt β (fun i => (((w i % q).toNat : ℕ) : ℤ)) - pt β c) =
          (η : 𝓞 K) * pt β ((fun i => (u i : ℤ)) -
            (fun i => (((w i % q).toNat : ℕ) : ℤ))) := by
        rw [BoxMain.pt_sub]; ring
      rwa [e] at h
    have h4 : pt β ((fun i => (u i : ℤ)) - (fun i => (((w i % q).toNat : ℕ) : ℤ))) ∈
        Ideal.span {(q : 𝓞 K)} * a := by
      have h := Ideal.mul_mem_left _ (((η⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) h3
      rwa [Units.inv_mul_cancel_left] at h
    have h5 := (dvd_coords_iff β q _).2 h4
    funext i
    have h6 : (q : ℤ) ∣ (u i : ℤ) - (((w i % q).toNat : ℕ) : ℤ) := h5 i
    have hui : u i < q := by
      rw [grid, Fintype.mem_piFinset] at hu
      exact Finset.mem_range.1 (hu i)
    have hu0i : (w i % q).toNat < q := by
      rw [grid, Fintype.mem_piFinset] at hu0g
      exact Finset.mem_range.1 (hu0g i)
    have h7 : (u i : ℤ) - (((w i % q).toNat : ℕ) : ℤ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; constructor <;> omega)
    omega
  have hgen : ∀ u : ι → ℕ, (η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c ∈
      Ideal.span {(q : 𝓞 K)} * a →
      (Ideal.span {pt β (fun i => (u i : ℤ))} ⊔ Ideal.span {(q : 𝓞 K)} * a = a ↔
        Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a) := by
    intro u hcond
    have e1 : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a =
        Ideal.span {(η : 𝓞 K) * pt β (fun i => (u i : ℤ))} ⊔ Ideal.span {(q : 𝓞 K)} * a := by
      have h := BoxMain.span_add_sup (pt β c) ((η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c) hcond
      rw [add_sub_cancel] at h
      exact h.symm
    rw [e1, Ideal.span_singleton_mul_left_unit η.isUnit]
  split_ifs with hc
  · have hF : (genGrid β q).filter (fun u => (η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c ∈
        Ideal.span {(q : 𝓞 K)} * a) = {fun i => (w i % q).toNat} := by
      ext u
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hcond⟩
        exact huniq u ((mem_genGrid β q u).1 hg).1 hcond
      · intro hu
        subst hu
        exact ⟨(mem_genGrid β q _).2 ⟨hu0g, (hgen _ hu0).2 hc⟩, hu0⟩
    rw [hF, Finset.card_singleton, Nat.cast_one]
  · have hF : (genGrid β q).filter (fun u => (η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c ∈
        Ideal.span {(q : 𝓞 K)} * a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u hu hcond
      exact hc ((hgen u hcond).1 ((mem_genGrid β q u).1 hu).2)
    rw [hF, Finset.card_empty, Nat.cast_zero]

open Classical in


theorem genAvg_unitAvg_classInd {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (c : ι → ℤ) (R : Finset (𝓞 K)ˣ) (T : InfType K) :
    genAvg β q (unitAvg β R (classInd q c) T) =
      (∑ η ∈ R, T.eval ((η : 𝓞 K) : K)) *
        (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then 1 else 0) /
        ((genGrid β q).card : ℂ) := by
  show (∑ u ∈ genGrid β q, ∑ η ∈ R, T.eval ((η : 𝓞 K) : K) *
      resPart β (classInd q c) ((η : 𝓞 K) * pt β (fun i => (u i : ℤ)))) /
      ((genGrid β q).card : ℂ) = _
  rw [Finset.sum_comm]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.mul_sum, sum_genGrid_classInd β hq c η]

end ManinKP.Kai
end
end

-- === M72 30: Mathproof.Manin72Full.Kai.BoxAssemblyDefs ===
section
section













namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Finset MeasureTheory Module
open NumberField.mixedEmbedding.fundamentalCone

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in

noncomputable def genDensity {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) : ℝ :=
  if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
    (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ)
  else 0

lemma genDensity_nonneg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    0 ≤ genDensity β q c := by
  unfold genDensity
  have hres := dedekindZeta_residue_pos K
  split_ifs
  · positivity
  · exact le_refl _

lemma genDensity_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    genDensity β q c ≤ (dedekindZeta_residue K)⁻¹ := by
  unfold genDensity
  have hres := dedekindZeta_residue_pos K
  have hinv : 0 ≤ (dedekindZeta_residue K)⁻¹ := by positivity
  split_ifs
  · rcases Nat.eq_zero_or_pos (genGrid β q).card with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]; exact hinv
    · exact div_le_self hinv (by exact_mod_cast h0)
  · exact hinv

open Classical in





def CellSumError : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a), ∀ A B : ℝ, 1 < A → 0 < B →
    ∃ C X₀ : ℝ, ∀ Y₁ : ℝ, X₀ ≤ Y₁ → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log Y₁ ^ B →
      ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Real.log Y₁ ^ B → ∀ Y₂ : ℝ, Y₁ ≤ Y₂ → Y₂ ≤ 2 * Y₁ →
      ∀ (c : ι → ℤ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
        (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ)
        (s : Finset (ι → ℤ)),
        (∀ v : ι → ℤ, v ∈ s ↔
          coordMap β (fun i => (v i : ℝ)) ∈ polarCell K M Y₁ Y₂ sg κ m ∧
            ∀ i, (q : ℤ) ∣ v i - c i) →
        |∑ v ∈ s, lam β v -
            genDensity β q c * volume.real (coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m)| ≤
          C * Y₁ * Real.log Y₁ ^ (-A)


noncomputable def coordLin {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) :
    (ι → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun := coordMap β
  map_add' x y := by
    unfold coordMap
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    unfold coordMap
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

lemma coordLin_apply {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (y : ι → ℝ) :
    coordLin β y = coordMap β y := rfl

lemma coordMap_sub {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x y : ι → ℝ) :
    coordMap β (x - y) = coordMap β x - coordMap β y := (coordLin β).map_sub x y

lemma continuous_coordMap {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Continuous (coordMap β) :=
  LinearMap.continuous_of_finiteDimensional (coordLin β)

open scoped Classical in

theorem coordMap_bijective {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Function.Bijective (coordMap β) := by
  classical
  set I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
    FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ with hI
  let b : Basis ι ℤ (mixedEmbedding.idealLattice K I) := β.map (idealLatticeEquiv a ha)
  have h : coordMap β =
      fun y => (b.ofZLatticeBasis ℝ (mixedEmbedding.idealLattice K I)).equivFun.symm y := by
    funext y
    rw [Basis.equivFun_symm_apply]
    unfold coordMap
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.ofZLatticeBasis_apply]
    rfl
  rw [h]
  exact (b.ofZLatticeBasis ℝ (mixedEmbedding.idealLattice K I)).equivFun.symm.bijective

open scoped Classical in

theorem exists_coordMap_bounds {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ (∀ y : ι → ℝ, ‖coordMap β y‖ ≤ C₁ * ‖y‖) ∧
      ∀ y : ι → ℝ, ‖y‖ ≤ C₂ * ‖coordMap β y‖ := by
  have hker : LinearMap.ker (coordLin β) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (coordMap_bijective ha β).1
  obtain ⟨C₂, hC₂, hanti⟩ := (coordLin β).exists_antilipschitzWith hker
  refine ⟨‖LinearMap.toContinuousLinearMap (coordLin β)‖ + 1, C₂, by positivity,
    by exact_mod_cast hC₂, fun y => ?_, fun y => ?_⟩
  · have h := (LinearMap.toContinuousLinearMap (coordLin β)).le_opNorm y
    have h' : ‖coordMap β y‖ ≤ ‖LinearMap.toContinuousLinearMap (coordLin β)‖ * ‖y‖ := h
    nlinarith [norm_nonneg y]
  · have h := hanti.le_mul_dist y 0
    rw [dist_zero_right] at h
    have h0 : (coordLin β) 0 = 0 := map_zero _
    rw [h0, dist_zero_right] at h
    exact h

lemma measurableSet_preimage_polarCell {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (M : ℕ) (Y₁ Y₂ : ℝ)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    MeasurableSet (coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m) :=
  (measurableSet_polarCell M Y₁ Y₂ sg κ m).preimage (continuous_coordMap β).measurable


noncomputable def covolA (a : Ideal (𝓞 K)) : ℝ :=
  (Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K * √|(discr K : ℝ)|

lemma covolA_pos {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) : 0 < covolA a := by
  unfold covolA
  have hN : (0 : ℝ) < (Ideal.absNorm a : ℝ) := by
    have : Ideal.absNorm a ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 ha
    exact_mod_cast Nat.pos_of_ne_zero this
  have hd : 0 < √|(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  positivity

open scoped Classical in

theorem volume_real_preimage_polarCell {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {M : ℕ} (hM : 0 < M) {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁) (hY : Y₁ ≤ Y₂)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    volume.real (coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m) =
      (Y₂ - Y₁) * (volume (normLeOne K)).toReal /
        (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) / covolA a := by
  have h := volume_coordMap_image ha β (coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m)
  rw [Set.image_preimage_eq _ (coordMap_bijective ha β).2, volume_polarCell hM hY₁ hY] at h
  have hc := covolA_pos ha
  have hX : 0 ≤ (Y₂ - Y₁) * (volume (normLeOne K)).toReal /
      (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) := by
    have : 0 ≤ Y₂ - Y₁ := by linarith
    positivity
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal hX, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
    have := covolA_pos ha; unfold covolA at this; exact this.le)] at h2
  rw [measureReal_def, eq_div_iff hc.ne', mul_comm]
  exact h2.symm

open Classical in

theorem mem_boxPts_filter_iff {N : ℝ} {S D : Set (ι → ℝ)} (hSN : S ⊆ {v | ∀ i, |v i| ≤ N})
    (hDS : D ⊆ S) (q : ℕ) (c : ι → ℤ) (v : ι → ℤ) :
    v ∈ (boxPts N S q c).filter (fun v => (fun i => (v i : ℝ)) ∈ D) ↔
      (fun i => (v i : ℝ)) ∈ D ∧ ∀ i, (q : ℤ) ∣ v i - c i := by
  simp only [boxPts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, _, hq⟩, hD⟩
    exact ⟨hD, hq⟩
  · rintro ⟨hD, hq⟩
    refine ⟨⟨fun i => ?_, hDS hD, hq⟩, hD⟩
    have hb : |(v i : ℝ)| ≤ N := hSN (hDS hD) i
    rw [abs_le] at hb
    constructor
    · have h1 : ((-(v i) : ℤ) : ℝ) ≤ N := by push_cast; linarith [hb.1]
      have h2 := Int.le_floor.2 h1
      omega
    · exact Int.le_floor.2 hb.2

open scoped Classical in

theorem coord_diam_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ M : ℕ, polarConst K ≤ M → ∀ Y₁ Y₂ : ℝ, 0 < Y₁ →
      Y₂ ≤ (1 + 1 / (M : ℝ)) * Y₁ →
      ∀ (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
        (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) (N : ℝ),
        0 ≤ N → ∀ x₀ ∈ coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m, (∀ i, |x₀ i| ≤ N) →
        ∀ x ∈ coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m,
        ∀ y ∈ coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m, ∀ i, |x i - y i| ≤ C₃ * N / M := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hlip, hanti⟩ := exists_coordMap_bounds ha β
  have hpc : 0 < polarConst K := lt_of_lt_of_le one_pos
    ((one_le_polarB K).trans (polarB_le_polarConst K))
  refine ⟨C₂ * (4 * polarConst K * C₁), by positivity, ?_⟩
  intro M hM Y₁ Y₂ hY₁ hY₂ sg κ m N hN x₀ hx₀ hx₀N x hx y hy i
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hpc hM
  have hn0 : ‖x₀‖ ≤ N := (pi_norm_le_iff_of_nonneg hN).2 fun j => by
    rw [Real.norm_eq_abs]; exact hx₀N j
  have hc0 : ‖coordMap β x₀‖ ≤ C₁ * N :=
    (hlip x₀).trans (mul_le_mul_of_nonneg_left hn0 hC₁.le)
  have hfac : 0 ≤ 2 * polarConst K / M := by positivity
  have h1 : ‖coordMap β x - coordMap β x₀‖ ≤ 2 * polarConst K / M * (C₁ * N) :=
    (norm_sub_le_of_mem_polarCell hM hY₁ hY₂ hx₀ hx).trans
      (mul_le_mul_of_nonneg_left hc0 hfac)
  have h2 : ‖coordMap β y - coordMap β x₀‖ ≤ 2 * polarConst K / M * (C₁ * N) :=
    (norm_sub_le_of_mem_polarCell hM hY₁ hY₂ hx₀ hy).trans
      (mul_le_mul_of_nonneg_left hc0 hfac)
  have h3 : ‖coordMap β (x - y)‖ ≤ 2 * (2 * polarConst K / M * (C₁ * N)) := by
    rw [coordMap_sub]
    have e : coordMap β x - coordMap β y =
        (coordMap β x - coordMap β x₀) - (coordMap β y - coordMap β x₀) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have h4 : ‖x - y‖ ≤ C₂ * (2 * (2 * polarConst K / M * (C₁ * N))) :=
    (hanti (x - y)).trans (mul_le_mul_of_nonneg_left h3 hC₂.le)
  have h5 : |x i - y i| ≤ ‖x - y‖ := by
    have := norm_le_pi_norm (x - y) i
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  refine h5.trans (h4.trans (le_of_eq ?_))
  field_simp
  ring

end ManinKP.Kai
end
end

-- === M72 31: Mathproof.Manin72Full.Kai.BoxAssemblyGeom ===
section
section













namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Finset MeasureTheory Module
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units.dirichletUnitTheorem
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def winY (Y₀ : ℝ) (M : ℕ) (j : ℕ) : ℝ := Y₀ * (1 + 1 / (M : ℝ)) ^ j

lemma winY_zero (Y₀ : ℝ) (M : ℕ) : winY Y₀ M 0 = Y₀ := by
  unfold winY; rw [pow_zero, mul_one]

lemma winY_succ (Y₀ : ℝ) (M : ℕ) (j : ℕ) :
    winY Y₀ M (j + 1) = (1 + 1 / (M : ℝ)) * winY Y₀ M j := by
  unfold winY; rw [pow_succ]; ring

lemma one_le_winRatio (M : ℕ) : (1 : ℝ) ≤ 1 + 1 / (M : ℝ) := by
  have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith

lemma winY_mono {Y₀ : ℝ} (hY₀ : 0 < Y₀) {M : ℕ} {j j' : ℕ} (h : j ≤ j') :
    winY Y₀ M j ≤ winY Y₀ M j' := by
  unfold winY
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_winRatio M) h) hY₀.le

lemma le_winY {Y₀ : ℝ} (hY₀ : 0 < Y₀) (M : ℕ) (j : ℕ) : Y₀ ≤ winY Y₀ M j := by
  have := winY_mono (M := M) hY₀ (Nat.zero_le j)
  rwa [winY_zero] at this

variable (K) in

abbrev CellIx : Type _ :=
  ℕ × ({w : InfinitePlace K // IsReal w} → ℤˣ) × ({w : InfinitePlace K // IsComplex w} → ℤ) ×
    (Fin (rank K) → ℤ)

variable (K) in

noncomputable def cellOf (M : ℕ) (Y₀ : ℝ) (k : CellIx K) : Set (mixedSpace K) :=
  polarCell K M (winY Y₀ M k.1) (winY Y₀ M (k.1 + 1)) k.2.1 k.2.2.1 k.2.2.2

lemma mem_cellOf {M : ℕ} {Y₀ : ℝ} {k : CellIx K} {x : mixedSpace K} :
    x ∈ cellOf K M Y₀ k ↔
      x ∈ polarCell K M (winY Y₀ M k.1) (winY Y₀ M (k.1 + 1)) k.2.1 k.2.2.1 k.2.2.2 := Iff.rfl

lemma mem_Ico_zero_one_of_int {M : ℕ} (hM : 0 < M) {κ : ℤ} (h : 0 ≤ κ ∧ κ < M) {θ : ℝ}
    (hθ : θ ∈ Set.Ico ((κ : ℝ) / M) (((κ : ℝ) + 1) / M)) : θ ∈ Set.Ico (0 : ℝ) 1 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : (0 : ℝ) ≤ κ := by exact_mod_cast h.1
  have h1 : (κ : ℝ) + 1 ≤ M := by
    have : κ + 1 ≤ (M : ℤ) := by omega
    exact_mod_cast this
  exact ⟨le_trans (div_nonneg h0 hMr.le) hθ.1, lt_of_lt_of_le hθ.2 ((div_le_one hMr).2 h1)⟩


theorem exists_cellOf_mem {M : ℕ} (hM : 0 < M) {Y₀ : ℝ} (hY₀ : 0 < Y₀) {x : mixedSpace K}
    (hx : Y₀ < mixedEmbedding.norm x) :
    ∃ k : CellIx K, x ∈ cellOf K M Y₀ k ∧ (∀ w, 0 ≤ k.2.2.1 w ∧ k.2.2.1 w < M) ∧
      (∀ J : ℕ, mixedEmbedding.norm x ≤ winY Y₀ M J → k.1 < J) ∧
      ∀ l, k.2.2.2 l = ⌊ucE K x l * M⌋ := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hr : (1 : ℝ) < 1 + 1 / (M : ℝ) := by
    have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    linarith
  have hx0 : mixedEmbedding.norm x ≠ 0 := (hY₀.trans hx).ne'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (mixedEmbedding.norm x / Y₀) hr
  have hP : ∃ n, mixedEmbedding.norm x ≤ winY Y₀ M n := by
    refine ⟨n, ?_⟩
    unfold winY
    rw [div_lt_iff₀ hY₀, mul_comm] at hn
    exact hn.le
  obtain ⟨n₀, hspec, hmin⟩ : ∃ n₀, mixedEmbedding.norm x ≤ winY Y₀ M n₀ ∧
      ∀ m < n₀, ¬ mixedEmbedding.norm x ≤ winY Y₀ M m :=
    ⟨Nat.find hP, Nat.find_spec hP, fun m hm => Nat.find_min hP hm⟩
  have h0 : n₀ ≠ 0 := by
    rintro rfl
    rw [winY_zero] at hspec
    linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hlt : winY Y₀ M j < mixedEmbedding.norm x := not_le.1 (hmin j (Nat.lt_succ_self j))
  have hκ : ∀ w : {w : InfinitePlace K // IsComplex w}, ∃ k : Fin M,
      angE K w x ∈ arc ((((k : ℕ) : ℤ) : ℝ) / M) (((((k : ℕ) : ℤ) : ℝ) + 1) / M) := by
    intro w
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (angE K w x)
    obtain ⟨k, hk⟩ := exists_fin_Ico hM (θ := Int.fract y) ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
    exact ⟨k, Int.fract y, hk, (coe_fract y).trans hy⟩
  choose κ hκ' using hκ
  refine ⟨(j, fun w => if 0 < x.1 w then 1 else -1, fun w => (((κ w : ℕ) : ℤ)),
    fun l => ⌊ucE K x l * M⌋), ?_, fun w => ⟨Int.natCast_nonneg _, ?_⟩, fun J hJ => ?_,
    fun l => rfl⟩
  · refine mem_cellOf.2 (mem_polarCell.2 ⟨⟨hlt, hspec⟩, fun w => ?_, hκ', fun l => ⟨?_, ?_⟩⟩)
    · have hw := fst_ne_zero_of_norm_ne_zero hx0 w
      show 0 < ((((if 0 < x.1 w then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ)) * x.1 w
      split_ifs with hpos
      · simpa using hpos
      · have : x.1 w < 0 := lt_of_le_of_ne (not_lt.1 hpos) hw
        simpa using this
    · show ((⌊ucE K x l * M⌋ : ℤ) : ℝ) / M ≤ ucE K x l
      rw [div_le_iff₀ hMr]
      exact Int.floor_le _
    · show ucE K x l < (((⌊ucE K x l * M⌋ : ℤ) : ℝ) + 1) / M
      rw [lt_div_iff₀ hMr]
      exact Int.lt_floor_add_one _
  · show (((κ w : ℕ) : ℤ)) < (M : ℤ)
    exact_mod_cast (κ w).2
  · show j < J
    by_contra h
    exact hmin J (Nat.lt_succ_of_le (not_lt.1 h)) hJ


theorem cellOf_disjoint {M : ℕ} (hM : 0 < M) {Y₀ : ℝ} (hY₀ : 0 < Y₀) {k k' : CellIx K}
    (hκ : ∀ w, 0 ≤ k.2.2.1 w ∧ k.2.2.1 w < M) (hκ' : ∀ w, 0 ≤ k'.2.2.1 w ∧ k'.2.2.1 w < M)
    (hne : k ≠ k') : Disjoint (cellOf K M Y₀ k) (cellOf K M Y₀ k') := by
  rw [Set.disjoint_left]
  intro x hp hp'
  obtain ⟨hn, hs, ha, hu⟩ := mem_polarCell.1 (mem_cellOf.1 hp)
  obtain ⟨hn', hs', ha', hu'⟩ := mem_polarCell.1 (mem_cellOf.1 hp')
  apply hne
  have hj : k.1 = k'.1 := by
    rcases lt_trichotomy k.1 k'.1 with h | h | h
    · exfalso
      have := winY_mono (M := M) hY₀ (by omega : k.1 + 1 ≤ k'.1)
      linarith [hn.2, hn'.1]
    · exact h
    · exfalso
      have := winY_mono (M := M) hY₀ (by omega : k'.1 + 1 ≤ k.1)
      linarith [hn'.2, hn.1]
  refine Prod.ext hj (Prod.ext (funext fun w => ?_) (Prod.ext (funext fun w => ?_)
    (funext fun l => ?_)))
  · have h1 := hs w
    have h2 := hs' w
    rcases Int.units_eq_one_or (k.2.1 w) with e | e <;>
      rcases Int.units_eq_one_or (k'.2.1 w) with e' | e' <;> rw [e] at h1 ⊢ <;> rw [e'] at h2 ⊢
    · exfalso
      simp at h1 h2
      linarith
    · exfalso
      simp at h1 h2
      linarith
  · obtain ⟨θ, hθ, e⟩ := ha w
    obtain ⟨θ', hθ', e'⟩ := ha' w
    have hθ1 := mem_Ico_zero_one_of_int hM (hκ w) hθ
    have hθ1' := mem_Ico_zero_one_of_int hM (hκ' w) hθ'
    have heq : θ = θ' := by
      have h : ((θ : ℝ) : UnitAddCircle) = (θ' : UnitAddCircle) := e.trans e'.symm
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hθ1)
        (by simpa using hθ1')] at h
      exact h
    rw [← heq] at hθ'
    exact int_eq_of_mem_Ico hM hθ hθ'
  · exact int_eq_of_mem_Ico hM (hu l) (hu' l)


theorem exists_ucE_bound (R : ℝ) {Y₀ : ℝ} (hY₀ : 0 < Y₀) :
    ∃ U : ℝ, ∀ x : mixedSpace K, ‖x‖ ≤ R → Y₀ ≤ mixedEmbedding.norm x →
      ∀ l, |ucE K x l| ≤ U := by
  have hcomp : IsCompact (Metric.closedBall (0 : mixedSpace K) R ∩
      (mixedEmbedding.norm : mixedSpace K → ℝ) ⁻¹' Set.Ici Y₀) :=
    (isCompact_closedBall 0 R).inter_right
      (isClosed_Ici.preimage (mixedEmbedding.continuous_norm K))
  have hν : ∀ x ∈ Metric.closedBall (0 : mixedSpace K) R ∩
      (mixedEmbedding.norm : mixedSpace K → ℝ) ⁻¹' Set.Ici Y₀, mixedEmbedding.norm x ≠ 0 :=
    fun x hx => (lt_of_lt_of_le hY₀ hx.2).ne'
  have hlog : ContinuousOn (logMap : mixedSpace K → logSpace K)
      (Metric.closedBall (0 : mixedSpace K) R ∩
        (mixedEmbedding.norm : mixedSpace K → ℝ) ⁻¹' Set.Ici Y₀) := by
    refine continuousOn_pi.2 fun w => ?_
    simp only [logMap_apply]
    refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
    · exact ContinuousOn.log (continuous_normAtPlace _).continuousOn fun x hx =>
        mixedEmbedding.norm_ne_zero_iff.1 (hν x hx) _
    · exact (ContinuousOn.log (mixedEmbedding.continuous_norm K).continuousOn hν).mul
        continuousOn_const
  have h1 : Continuous ((logBasis K).equivFun : logSpace K → Fin (rank K) → ℝ) :=
    LinearMap.continuous_of_finiteDimensional (logBasis K).equivFun.toLinearMap
  obtain ⟨U, hU⟩ := hcomp.exists_bound_of_continuousOn (h1.comp_continuousOn hlog)
  refine ⟨U, fun x hx hY l => ?_⟩
  have h2 := hU x ⟨mem_closedBall_zero_iff.2 hx, hY⟩
  have h3 := norm_le_pi_norm (((logBasis K).equivFun) (logMap x)) l
  rw [Real.norm_eq_abs] at h3
  unfold ucE
  exact h3.trans h2


theorem exists_mixedNorm_bound (K : Type*) [Field K] [NumberField K] (R : ℝ) :
    ∃ V : ℝ, ∀ x : mixedSpace K, ‖x‖ ≤ R → mixedEmbedding.norm x ≤ V := by
  obtain ⟨V, hV⟩ := (isCompact_closedBall (0 : mixedSpace K) R).exists_bound_of_continuousOn
    (mixedEmbedding.continuous_norm K).continuousOn
  refine ⟨V, fun x hx => ?_⟩
  have := hV x (mem_closedBall_zero_iff.2 hx)
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this


theorem exists_cell_finset {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {N : ℝ}
    (hN : 0 ≤ N) {M : ℕ} (hM : 0 < M) {Y₀ : ℝ} (hY₀ : 0 < Y₀) :
    ∃ s : Finset (CellIx K),
      (∀ k ∈ s, (∀ w, 0 ≤ k.2.2.1 w ∧ k.2.2.1 w < M) ∧
        ∃ y : ι → ℝ, (∀ i, |y i| ≤ N) ∧ coordMap β y ∈ cellOf K M Y₀ k) ∧
      ∀ y : ι → ℝ, (∀ i, |y i| ≤ N) → Y₀ < mixedEmbedding.norm (coordMap β y) →
        ∃ k ∈ s, coordMap β y ∈ cellOf K M Y₀ k := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hlip, hanti⟩ := exists_coordMap_bounds ha β
  obtain ⟨V, hV⟩ := exists_mixedNorm_bound K (C₁ * N)
  obtain ⟨U, hU⟩ := exists_ucE_bound (K := K) (C₁ * N) hY₀
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hr : (1 : ℝ) < 1 + 1 / (M : ℝ) := by
    have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    linarith
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (V / Y₀) hr
  have hVJ : V ≤ winY Y₀ M J := by
    unfold winY
    rw [div_lt_iff₀ hY₀, mul_comm] at hJ
    exact hJ.le
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = ⌈U * M⌉ + 1 := ⟨_, rfl⟩
  have hTr : U * M + 1 ≤ (T : ℝ) := by
    rw [hT]; push_cast; linarith [Int.le_ceil (U * M)]
  set s₀ : Finset (CellIx K) := (Finset.range J) ×ˢ ((Finset.univ :
      Finset ({w : InfinitePlace K // IsReal w} → ℤˣ)) ×ˢ
    ((Fintype.piFinset fun _ : {w : InfinitePlace K // IsComplex w} => Finset.Ico (0 : ℤ) M) ×ˢ
      (Fintype.piFinset fun _ : Fin (rank K) => Finset.Icc (-T) T))) with hs₀
  have hmem : ∀ k : CellIx K, k ∈ s₀ ↔ k.1 < J ∧ (∀ w, 0 ≤ k.2.2.1 w ∧ k.2.2.1 w < M) ∧
      ∀ l, -T ≤ k.2.2.2 l ∧ k.2.2.2 l ≤ T := by
    intro k
    rw [hs₀]
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_univ, true_and, Finset.mem_Icc]
  refine ⟨s₀.filter (fun k => ∃ y : ι → ℝ, (∀ i, |y i| ≤ N) ∧ coordMap β y ∈ cellOf K M Y₀ k),
    fun k hk => ?_, fun y hy hYy => ?_⟩
  · obtain ⟨hk0, hy⟩ := Finset.mem_filter.1 hk
    exact ⟨((hmem k).1 hk0).2.1, hy⟩
  · have hn : ‖coordMap β y‖ ≤ C₁ * N :=
      (hlip y).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hN).2 fun j => by
        rw [Real.norm_eq_abs]; exact hy j) hC₁.le)
    obtain ⟨k, hk, hκ, hJk, hm⟩ := exists_cellOf_mem hM hY₀ hYy
    refine ⟨k, Finset.mem_filter.2 ⟨(hmem k).2 ⟨hJk J ((hV _ hn).trans hVJ), hκ, fun l => ?_⟩,
      y, hy, hk⟩, hk⟩
    rw [hm l]
    have hu := hU _ hn hYy.le l
    have h1 : |ucE K (coordMap β y) l * M| ≤ U * M := by
      rw [abs_mul, abs_of_pos hMr]
      exact mul_le_mul_of_nonneg_right hu hMr.le
    rw [abs_le] at h1
    constructor
    · rw [Int.le_floor]
      push_cast
      linarith [h1.1]
    · have h2 : ((⌊ucE K (coordMap β y) l * M⌋ : ℤ) : ℝ) ≤ (T : ℝ) := by
        linarith [Int.floor_le (ucE K (coordMap β y) l * M), h1.2]
      exact_mod_cast h2

end ManinKP.Kai
end
end

-- === M72 32: Mathproof.Manin72Full.Kai.BoxAssemblyZ ===
section
section












namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Finset MeasureTheory Module
open scoped Classical NNReal

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma latErr_le {x : ℝ} (hx : 0 ≤ x) :
    latErr ι x ≤ 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
      (2 * x + 4) ^ (Fintype.card ι - 1) := by
  unfold latErr
  push_cast
  have h1 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have h2 : (2 * (⌈x⌉₊ : ℝ) + 2) ≤ 2 * x + 4 := by linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)


lemma BoxAsm.card_eq_finrank {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Fintype.card ι = finrank ℚ K := by
  have hn : finrank ℚ K = Fintype.card ι := by
    rw [← RingOfIntegers.rank]
    exact (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
      (Module.finrank_eq_card_basis β)
  exact hn.symm

lemma normAtPlace_le_norm (w : InfinitePlace K) (x : mixedSpace K) : normAtPlace w x ≤ ‖x‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w x) (Finset.mem_univ w)


lemma exists_normAtPlace_le {x : mixedSpace K} {t : ℝ} (ht : 0 < t)
    (h : mixedEmbedding.norm x ≤ t ^ finrank ℚ K) : ∃ w, normAtPlace w x ≤ t := by
  by_contra hc
  push Not at hc
  have hlt : t ^ finrank ℚ K < mixedEmbedding.norm x := by
    rw [mixedEmbedding.norm_apply, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_lt_prod_of_nonempty (fun w _ => pow_pos ht _)
      (fun w _ => pow_lt_pow_left₀ (hc w) ht.le mult_ne_zero) Finset.univ_nonempty
  linarith

lemma mem_convexBodyLT_of_normAtPlace_lt {f : InfinitePlace K → ℝ≥0} {x : mixedSpace K}
    (h : ∀ w, normAtPlace w x < f w) : x ∈ convexBodyLT K f := by
  refine Set.mem_prod.2 ⟨Set.mem_univ_pi.2 fun w => ?_, Set.mem_univ_pi.2 fun w => ?_⟩
  · have h1 := h w.1
    rw [normAtPlace_apply_of_isReal w.2] at h1
    exact mem_ball_zero_iff.2 h1
  · have h1 := h w.1
    rw [normAtPlace_apply_of_isComplex w.2] at h1
    exact mem_ball_zero_iff.2 h1


lemma convex_slab {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (w : InfinitePlace K) (t : ℝ) :
    Convex ℝ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t} := by
  intro x hx y hy p r hp hr hpr
  show normAtPlace w (coordMap β (p • x + r • y)) ≤ t
  have hx' : normAtPlace w (coordMap β x) ≤ t := hx
  have hy' : normAtPlace w (coordMap β y) ≤ t := hy
  have e : coordMap β (p • x + r • y) = p • coordMap β x + r • coordMap β y := by
    rw [← coordLin_apply, map_add, map_smul, map_smul, coordLin_apply, coordLin_apply]
  rw [e]
  calc normAtPlace w (p • coordMap β x + r • coordMap β y)
      ≤ normAtPlace w (p • coordMap β x) + normAtPlace w (r • coordMap β y) :=
        normAtPlace_add_le w _ _
    _ = p * normAtPlace w (coordMap β x) + r * normAtPlace w (coordMap β y) := by
        rw [normAtPlace_smul, normAtPlace_smul, abs_of_nonneg hp, abs_of_nonneg hr]
    _ ≤ p * t + r * t :=
        add_le_add (mul_le_mul_of_nonneg_left hx' hp) (mul_le_mul_of_nonneg_left hy' hr)
    _ = t := by rw [← add_mul, hpr, one_mul]


theorem volume_slab_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ N t : ℝ, 1 ≤ N → 0 < t → t ≤ N → ∀ w : InfinitePlace K,
      volume {x : ι → ℝ | (∀ i, |x i| ≤ N) ∧ normAtPlace w (coordMap β x) ≤ t} ≤
        ENNReal.ofReal (Cs * t * N ^ (Fintype.card ι - 1)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hlip, hanti⟩ := exists_coordMap_bounds ha β
  have hcard := BoxAsm.card_eq_finrank ha β
  have hc := covolA_pos ha
  have hF : (0 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := NNReal.coe_nonneg _
  refine ⟨(convexBodyLTFactor K : ℝ) * 2 * (2 * (C₁ + 1)) ^ (finrank ℚ K - 1) / covolA a,
    by positivity, ?_⟩
  intro N t hN ht htN w
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set C' : ℝ := 2 * (C₁ + 1) * N with hC'
  have hC'pos : 0 < C' := by positivity
  have h2tC : 2 * t ≤ C' := by rw [hC']; nlinarith
  set f : InfinitePlace K → ℝ≥0 := fun w' =>
    if w' = w then Real.toNNReal (2 * t) else Real.toNNReal C' with hf
  have hfw : (f w : ℝ) = 2 * t := by
    rw [hf]
    simp only [↓reduceIte]
    exact Real.coe_toNNReal _ (by positivity)
  have hfw' : ∀ w', w' ≠ w → (f w' : ℝ) = C' := by
    intro w' hw'
    rw [hf]
    simp only [hw', ↓reduceIte]
    exact Real.coe_toNNReal _ hC'pos.le
  -- the slab lies in the preimage of the convex body
  have hsub : {x : ι → ℝ | (∀ i, |x i| ≤ N) ∧ normAtPlace w (coordMap β x) ≤ t} ⊆
      coordMap β ⁻¹' convexBodyLT K f := by
    rintro x ⟨hxN, hxt⟩
    refine mem_convexBodyLT_of_normAtPlace_lt fun w' => ?_
    by_cases hw' : w' = w
    · rw [hw', hfw]; linarith
    · rw [hfw' w' hw']
      have h1 : ‖x‖ ≤ N := (pi_norm_le_iff_of_nonneg hN0).2 fun j => by
        rw [Real.norm_eq_abs]; exact hxN j
      have h2 : ‖coordMap β x‖ ≤ C₁ * N :=
        (hlip x).trans (mul_le_mul_of_nonneg_left h1 hC₁.le)
      have h3 := normAtPlace_le_norm w' (coordMap β x)
      rw [hC']; nlinarith
  -- volume of the convex body
  have hprod : ∏ w', ((f w' : ℝ)) ^ mult w' ≤ 2 * t * C' ^ (finrank ℚ K - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    have h2 : ∏ w' ∈ Finset.univ.erase w, ((f w' : ℝ)) ^ mult w' =
        C' ^ (∑ w' ∈ Finset.univ.erase w, mult w') := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w' hw' => ?_
      rw [hfw' w' (Finset.ne_of_mem_erase hw')]
    have hsum : mult w + ∑ w' ∈ Finset.univ.erase w, mult w' = finrank ℚ K := by
      rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
      exact sum_mult_eq
    have hm1 : 1 ≤ mult w := Nat.one_le_iff_ne_zero.2 mult_ne_zero
    have h3 : (2 * t) ^ mult w ≤ 2 * t * C' ^ (mult w - 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm1
      rw [hk, pow_add, pow_one, Nat.add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2tC _) (by positivity)
    rw [h2, hfw]
    calc (2 * t) ^ mult w * C' ^ (∑ w' ∈ Finset.univ.erase w, mult w')
        ≤ 2 * t * C' ^ (mult w - 1) * C' ^ (∑ w' ∈ Finset.univ.erase w, mult w') :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * t * C' ^ (finrank ℚ K - 1) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          omega
  have hB : volume (convexBodyLT K f) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w', ((f w' : ℝ)) ^ mult w') := by
    rw [convexBodyLT_volume, ENNReal.ofReal_mul hF, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    simp only [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    push_cast
    rfl
  have hpre : volume (coordMap β ⁻¹' convexBodyLT K f) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * (∏ w', ((f w' : ℝ)) ^ mult w') / covolA a) := by
    have h := volume_coordMap_image ha β (coordMap β ⁻¹' convexBodyLT K f)
    rw [Set.image_preimage_eq _ (coordMap_bijective ha β).2, hB] at h
    have hc' : ENNReal.ofReal ((Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
        √|(discr K : ℝ)|) = ENNReal.ofReal (covolA a) := rfl
    rw [hc'] at h
    rw [ENNReal.ofReal_div_of_pos hc, h, mul_comm,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  refine (measure_mono hsub).trans ?_
  rw [hpre]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (convexBodyLTFactor K : ℝ) * 2 * (2 * (C₁ + 1)) ^ (finrank ℚ K - 1) / covolA a * t *
      N ^ (Fintype.card ι - 1) =
      (convexBodyLTFactor K : ℝ) * (2 * t * C' ^ (finrank ℚ K - 1)) / covolA a := by
    have hpw : C' ^ (finrank ℚ K - 1) = (2 * (C₁ + 1)) ^ (finrank ℚ K - 1) * N ^ (finrank ℚ K - 1) := by
      rw [hC', mul_pow]
    rw [hpw, hcard]
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hF) hc.le


theorem smallNorm_volume_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ N t : ℝ, 1 ≤ N → 0 < t → t ≤ N → ∀ S : Set (ι → ℝ),
      S ⊆ {v | ∀ i, |v i| ≤ N} →
      volume {x : ι → ℝ | x ∈ S ∧ mixedEmbedding.norm (coordMap β x) ≤ t ^ finrank ℚ K} ≤
        ENNReal.ofReal (Cz * t * N ^ (Fintype.card ι - 1)) := by
  obtain ⟨Cs, hCs, hslab⟩ := volume_slab_le ha β
  refine ⟨(Fintype.card (InfinitePlace K) : ℝ) * Cs, by positivity, ?_⟩
  intro N t hN ht htN S hSN
  have hsub : {x : ι → ℝ | x ∈ S ∧ mixedEmbedding.norm (coordMap β x) ≤ t ^ finrank ℚ K} ⊆
      ⋃ w : InfinitePlace K,
        {x : ι → ℝ | (∀ i, |x i| ≤ N) ∧ normAtPlace w (coordMap β x) ≤ t} := by
    rintro x ⟨hxS, hx⟩
    obtain ⟨w, hw⟩ := exists_normAtPlace_le ht hx
    exact Set.mem_iUnion.2 ⟨w, hSN hxS, hw⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun w _ => hslab N t hN ht htN w).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring


theorem smallNorm_card_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ N t : ℝ, 1 ≤ N → 0 < t → t ≤ N → ∀ S : Set (ι → ℝ), Convex ℝ S →
      S ⊆ {v | ∀ i, |v i| ≤ N} → ∀ q : ℕ, 1 ≤ q → ∀ c : ι → ℤ,
      ((((boxPts N S q c).filter fun v =>
          mixedEmbedding.norm (coordMap β (fun i => (v i : ℝ))) ≤ t ^ finrank ℚ K).card : ℕ) : ℝ) ≤
        Cz * (t + 1) * N ^ (Fintype.card ι - 1) := by
  obtain ⟨Cs, hCs, hslab⟩ := volume_slab_le ha β
  set cn : ℝ := 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
    8 ^ (Fintype.card ι - 1) with hcn
  have hcn0 : 0 ≤ cn := by positivity
  refine ⟨(Fintype.card (InfinitePlace K) : ℝ) * (Cs + cn), by positivity, ?_⟩
  intro N t hN ht htN S hS hSN q hq c
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNp : 0 ≤ N ^ (Fintype.card ι - 1) := by positivity
  -- one slab
  have hone : ∀ w : InfinitePlace K,
      (((boxPts N (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) q c).card : ℕ) : ℝ) ≤
        (Cs * t + cn) * N ^ (Fintype.card ι - 1) := by
    intro w
    have hconv : Convex ℝ (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) :=
      hS.inter (convex_slab β w t)
    have hbox : ∀ x ∈ S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}, ∀ i, |x i| ≤ N :=
      fun x hx => hSN hx.1
    have h1 := (abs_le.1 (abs_card_boxPts_sub_volume_le hconv hbox q (by omega) c)).2
    have hvol : volume.real (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) ≤
        Cs * t * N ^ (Fintype.card ι - 1) := by
      rw [measureReal_def]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono ?_).trans
        (hslab N t hN ht htN w))
      rintro x ⟨hxS, hx⟩
      exact ⟨hSN hxS, hx⟩
    have hvol0 : 0 ≤ volume.real (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) :=
      measureReal_nonneg
    have hdiv : volume.real (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) /
        (q : ℝ) ^ Fintype.card ι ≤ Cs * t * N ^ (Fintype.card ι - 1) :=
      (div_le_self hvol0 (one_le_pow₀ hqr)).trans hvol
    have hx0 : 0 ≤ (N + q) / q := by positivity
    have hle : (N + q) / q ≤ N + 1 := by
      rw [div_le_iff₀ (show (0 : ℝ) < (q : ℝ) by linarith)]
      nlinarith
    have hlat : latErr ι ((N + q) / q) ≤ cn * N ^ (Fintype.card ι - 1) := by
      have h8 : 2 * ((N + q) / q) + 4 ≤ 8 * N := by linarith
      have hpw : (2 * ((N + q) / q) + 4) ^ (Fintype.card ι - 1) ≤ (8 * N) ^ (Fintype.card ι - 1) :=
        pow_le_pow_left₀ (by positivity) h8 _
      calc latErr ι ((N + q) / q)
          ≤ 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
              (2 * ((N + q) / q) + 4) ^ (Fintype.card ι - 1) := latErr_le hx0
        _ ≤ 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
              (8 * N) ^ (Fintype.card ι - 1) := mul_le_mul_of_nonneg_left hpw (by positivity)
        _ = cn * N ^ (Fintype.card ι - 1) := by rw [hcn, mul_pow]; ring
    linarith
  -- union over the places
  have hsub : ((boxPts N S q c).filter fun v =>
        mixedEmbedding.norm (coordMap β (fun i => (v i : ℝ))) ≤ t ^ finrank ℚ K) ⊆
      (Finset.univ : Finset (InfinitePlace K)).biUnion fun w =>
        boxPts N (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) q c := by
    intro v hv
    obtain ⟨hvb, hvν⟩ := Finset.mem_filter.1 hv
    obtain ⟨w, hw⟩ := exists_normAtPlace_le ht hvν
    refine Finset.mem_biUnion.2 ⟨w, Finset.mem_univ w, ?_⟩
    have hvb' := hvb
    simp only [boxPts, Finset.mem_filter] at hvb' ⊢
    exact ⟨hvb'.1, ⟨hvb'.2.1, hw⟩, hvb'.2.2⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard' : ((((boxPts N S q c).filter fun v =>
        mixedEmbedding.norm (coordMap β (fun i => (v i : ℝ))) ≤ t ^ finrank ℚ K).card : ℕ) : ℝ) ≤
      ∑ w : InfinitePlace K,
        (((boxPts N (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) q c).card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  refine hcard'.trans ((Finset.sum_le_sum fun w _ => hone w).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 : (Cs * t + cn) ≤ (Cs + cn) * (t + 1) := by nlinarith
  calc (Fintype.card (InfinitePlace K) : ℝ) * ((Cs * t + cn) * N ^ (Fintype.card ι - 1))
      ≤ (Fintype.card (InfinitePlace K) : ℝ) * ((Cs + cn) * (t + 1) * N ^ (Fintype.card ι - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hNp) (by positivity)
    _ = (Fintype.card (InfinitePlace K) : ℝ) * (Cs + cn) * (t + 1) *
          N ^ (Fintype.card ι - 1) := by ring

end ManinKP.Kai
end
end

-- === M72 33: Mathproof.Manin72Full.Kai.BoxAssemblyCore ===
section
section















namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Finset MeasureTheory Module
open NumberField.mixedEmbedding.fundamentalCone

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in

theorem tiling_sum_le' {S : Set (ι → ℝ)} (hSfin : volume S ≠ ⊤) (N : ℝ) (q : ℕ) (c : ι → ℤ)
    (f : (ι → ℤ) → ℝ) (hf0 : ∀ v, 0 ≤ f v) {L : ℝ} (hfL : ∀ v ∈ boxPts N S q c, f v ≤ L)
    {κ : Type*} (s : Finset κ) (D : κ → Set (ι → ℝ)) (hDm : ∀ k ∈ s, MeasurableSet (D k))
    (hdisj : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → Disjoint (D k) (D k'))
    (Z : Set (ι → ℝ)) {ρ : ℝ}
    (hdiam : ∀ k ∈ s, ∀ x ∈ D k, ∀ y ∈ D k, ∀ i, |x i - y i| ≤ ρ)
    (hcov : S ⊆ Z ∪ ⋃ k ∈ s, D k)
    {m : ℝ} (hm : 0 ≤ m) (e : κ → ℝ)
    (hcell : ∀ k ∈ s, D k ⊆ S →
      |∑ v ∈ (boxPts N S q c).filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v -
        m * volume.real (D k)| ≤ e k)
    (hL : 0 ≤ L) {cZ cN vZ vN : ℝ}
    (hcZ : ((((boxPts N S q c).filter (fun v => (fun i => (v i : ℝ)) ∈ Z)).card : ℕ) : ℝ) ≤ cZ)
    (hcN : ((((boxPts N S q c).filter (fun v =>
        ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ)).card : ℕ) : ℝ) ≤ cN)
    (hvZ0 : 0 ≤ vZ) (hvN0 : 0 ≤ vN)
    (hvZ : volume {x : ι → ℝ | x ∈ S ∧ x ∈ Z} ≤ ENNReal.ofReal vZ)
    (hvN : volume {x : ι → ℝ | x ∈ S ∧ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ} ≤
      ENNReal.ofReal vN) :
    |∑ v ∈ boxPts N S q c, f v - m * volume.real S| ≤
      ∑ k ∈ s.filter (fun k => D k ⊆ S), e k + L * (cZ + cN) + m * (vZ + vN) := by
  have h := tiling_sum_le hSfin N q c f hf0 hfL s D hDm hdisj Z hdiam hcov hm e hcell
  refine h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hL))
    (mul_le_mul_of_nonneg_left ?_ hm))
  · rw [Finset.filter_or]
    refine le_trans (Nat.cast_le.2 (Finset.card_union_le _ _)) ?_
    push_cast
    exact add_le_add hcZ hcN
  · have hsub : {x : ι → ℝ | x ∈ S ∧
          (x ∈ Z ∨ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ)} ⊆
        {x : ι → ℝ | x ∈ S ∧ x ∈ Z} ∪
          {x : ι → ℝ | x ∈ S ∧ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ} := by
      rintro x ⟨hx, h | h⟩
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg hvZ0 hvN0) ?_
    rw [ENNReal.ofReal_add hvZ0 hvN0]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hvZ hvN))


noncomputable def nearConst (ι : Type*) [Fintype ι] (C₃ : ℝ) : ℝ :=
  3 ^ Fintype.card ι * (2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3)) *
    (2 / C₃ + 4) ^ (Fintype.card ι - 1) * (2 * C₃) ^ Fintype.card ι

lemma nearConst_nonneg {C₃ : ℝ} (hC₃ : 0 < C₃) : 0 ≤ nearConst ι C₃ := by
  unfold nearConst; positivity



lemma near_arith (hn : 1 ≤ Fintype.card ι) {C₃ N Mr ρ : ℝ} (hC₃ : 0 < C₃) (hM : 1 ≤ Mr)
    (hN : 0 < N) (hρdef : ρ = C₃ * N / Mr) (hρ1 : 1 ≤ ρ) :
    3 ^ Fintype.card ι * latErr ι (N / ρ) * (ρ + 1) ^ Fintype.card ι ≤
      nearConst ι C₃ * (N ^ Fintype.card ι / Mr) := by
  have hMr : 0 < Mr := by linarith
  have hρ : 0 < ρ := by linarith
  have hNρ : N / ρ = Mr / C₃ := by
    rw [hρdef]; field_simp
  have hh : 2 * (N / ρ) + 4 ≤ (2 / C₃ + 4) * Mr := by
    rw [hNρ]
    have e : 2 * (Mr / C₃) = 2 / C₃ * Mr := by ring
    rw [add_mul, ← e]
    linarith
  have h1 : latErr ι (N / ρ) ≤ 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
      ((2 / C₃ + 4) * Mr) ^ (Fintype.card ι - 1) :=
    (latErr_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity))
  have h2 : (ρ + 1) ^ Fintype.card ι ≤ (2 * ρ) ^ Fintype.card ι :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : (2 * ρ) ^ Fintype.card ι =
      (2 * C₃) ^ Fintype.card ι * N ^ Fintype.card ι / Mr ^ Fintype.card ι := by
    rw [hρdef, show 2 * (C₃ * N / Mr) = (2 * C₃) * N / Mr by ring, div_pow, mul_pow]
  have hpow : Mr ^ (Fintype.card ι - 1) * Mr = Mr ^ Fintype.card ι := by
    rw [← pow_succ]
    congr 1
    omega
  have hX : Mr ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  have hMr0 : Mr ≠ 0 := hMr.ne'
  calc 3 ^ Fintype.card ι * latErr ι (N / ρ) * (ρ + 1) ^ Fintype.card ι
      ≤ 3 ^ Fintype.card ι * (2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
          ((2 / C₃ + 4) * Mr) ^ (Fintype.card ι - 1)) * (2 * ρ) ^ Fintype.card ι :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
          (by positivity)
    _ = nearConst ι C₃ * (N ^ Fintype.card ι / Mr) := by
        rw [h3, mul_pow, ← hpow]
        unfold nearConst
        field_simp


lemma final_arith {Czc Czv K₂ r gd L t P Y : ℝ} (hCzc : 0 ≤ Czc) (hCzv : 0 ≤ Czv) (hK₂ : 0 ≤ K₂)
    (hL : 0 ≤ L) (ht : 0 ≤ t) (hP0 : 0 ≤ P) (hY0 : 0 ≤ Y) (hgd0 : 0 ≤ gd) (hgd : gd ≤ r) :
    L * (Czc * (t + 1) * P + K₂ * Y) + gd * (Czv * t * P + K₂ * Y) ≤
      (Czc + K₂ + r * (Czv + K₂)) * (L + 1) * ((t + 1) * P + Y) := by
  have hr : 0 ≤ r := hgd0.trans hgd
  have hX0 : 0 ≤ (t + 1) * P := by positivity
  have a1 := mul_nonneg hCzc hY0
  have a2 := mul_nonneg hK₂ hX0
  have a3 := mul_nonneg hCzv hY0
  have a4 := mul_nonneg hCzv hP0
  have h1 : Czc * (t + 1) * P + K₂ * Y ≤ (Czc + K₂) * ((t + 1) * P + Y) := by nlinarith
  have h2 : Czv * t * P + K₂ * Y ≤ (Czv + K₂) * ((t + 1) * P + Y) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hL
  have h4 : gd * (Czv * t * P + K₂ * Y) ≤ r * ((Czv + K₂) * ((t + 1) * P + Y)) :=
    mul_le_mul hgd h2 (by positivity) hr
  have b1 : 0 ≤ (Czc + K₂) * ((t + 1) * P + Y) := by positivity
  have b2 : 0 ≤ r * (Czv + K₂) * L * ((t + 1) * P + Y) := by positivity
  nlinarith [h3, h4, b1, b2]


lemma sum_cells_le {S : Set (ι → ℝ)} (hSfin : volume S ≠ ⊤) {κ : Type*} (s : Finset κ)
    (D : κ → Set (ι → ℝ)) (g : κ → ℝ) {c' : ℝ} (hc' : 0 ≤ c')
    (hg : ∀ k ∈ s, g k ≤ c' * volume.real (D k)) (hDm : ∀ k ∈ s, MeasurableSet (D k))
    (hdisj : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → Disjoint (D k) (D k')) (hDS : ∀ k ∈ s, D k ⊆ S) :
    ∑ k ∈ s, g k ≤ c' * volume.real S := by
  have hfin : ∀ k ∈ s, volume (D k) ≠ ⊤ := fun k hk =>
    ((measure_mono (hDS k hk)).trans_lt (lt_top_iff_ne_top.2 hSfin)).ne
  have hpd : (s : Set κ).PairwiseDisjoint D := fun k hk k' hk' hne => hdisj k hk k' hk' hne
  have hU : volume.real (⋃ k ∈ s, D k) = ∑ k ∈ s, volume.real (D k) :=
    measureReal_biUnion_finset hpd hDm hfin
  have hsub : (⋃ k ∈ s, D k) ⊆ S := Set.iUnion₂_subset hDS
  have hmono : volume.real (⋃ k ∈ s, D k) ≤ volume.real S := measureReal_mono hsub hSfin
  calc ∑ k ∈ s, g k ≤ ∑ k ∈ s, c' * volume.real (D k) := Finset.sum_le_sum hg
    _ = c' * ∑ k ∈ s, volume.real (D k) := by rw [Finset.mul_sum]
    _ ≤ c' * volume.real S := mul_le_mul_of_nonneg_left (hU ▸ hmono) hc'

open scoped Classical in

theorem box_sum_cells_bound {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ c₀ C₃ Cg : ℝ, 0 < c₀ ∧ 0 < C₃ ∧ 0 ≤ Cg ∧ ∀ N : ℝ, 1 ≤ N → ∀ M : ℕ, polarConst K ≤ M →
      (M : ℝ) ≤ C₃ * N → ∀ t : ℝ, 1 ≤ t → t ≤ N → ∀ S : Set (ι → ℝ), Convex ℝ S →
      S ⊆ {v | ∀ i, |v i| ≤ N} → ∀ q : ℕ, 1 ≤ q → ∀ (c : ι → ℤ) (E L : ℝ), 0 ≤ E → 0 ≤ L →
      (∀ v ∈ boxPts N S q c, lam β v ≤ L) →
      (∀ (j : ℕ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
          (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ)
          (s : Finset (ι → ℤ)),
        (∀ v : ι → ℤ, v ∈ s ↔
          coordMap β (fun i => (v i : ℝ)) ∈ polarCell K M (winY (t ^ finrank ℚ K) M j)
              (winY (t ^ finrank ℚ K) M (j + 1)) sg κ m ∧ ∀ i, (q : ℤ) ∣ v i - c i) →
        |∑ v ∈ s, lam β v - genDensity β q c * volume.real (coordMap β ⁻¹'
            polarCell K M (winY (t ^ finrank ℚ K) M j) (winY (t ^ finrank ℚ K) M (j + 1))
              sg κ m)| ≤ E * winY (t ^ finrank ℚ K) M j) →
      |∑ v ∈ boxPts N S q c, lam β v - genDensity β q c * volume.real S| ≤
        c₀ * E * (M : ℝ) ^ (nrComplexPlaces K + rank K + 1) * N ^ Fintype.card ι +
          Cg * (L + 1) * ((t + 1) * N ^ (Fintype.card ι - 1) + N ^ Fintype.card ι / M) := by
  obtain ⟨C₃, hC₃, hdiam⟩ := coord_diam_le ha β
  obtain ⟨Czv, hCzv, hZvol⟩ := smallNorm_volume_le ha β
  obtain ⟨Czc, hCzc, hZcard⟩ := smallNorm_card_le ha β
  have hres := dedekindZeta_residue_pos K
  have hV : 0 < (volume (normLeOne K)).toReal := by
    rw [volume_real_normLeOne]
    have := regulator_pos K
    positivity
  have hcov := covolA_pos ha
  have hn1 : 1 ≤ Fintype.card ι := by
    rw [BoxAsm.card_eq_finrank ha β]
    exact Module.finrank_pos
  have hK₂ : 0 ≤ nearConst ι C₃ := nearConst_nonneg hC₃
  have hr : 0 ≤ (dedekindZeta_residue K)⁻¹ := by positivity
  refine ⟨covolA a * 2 ^ nrRealPlaces K * 2 ^ Fintype.card ι / (volume (normLeOne K)).toReal,
    C₃, Czc + nearConst ι C₃ + (dedekindZeta_residue K)⁻¹ * (Czv + nearConst ι C₃),
    by positivity, hC₃, by positivity, ?_⟩
  intro N hN M hM hMN t ht htN S hS hSN q hq c E L hE hL hLam hcell
  set Y₀ : ℝ := t ^ finrank ℚ K with hY₀def
  have ht0 : 0 < t := by linarith
  have hY₀ : 0 < Y₀ := by positivity
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hpc : 1 ≤ polarConst K := (one_le_polarB K).trans (polarB_le_polarConst K)
  have hMr1 : (1 : ℝ) ≤ M := hpc.trans hM
  have hMr : (0 : ℝ) < M := by linarith
  have hMpos : 0 < M := by exact_mod_cast hMr
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set ρ : ℝ := C₃ * N / M with hρ
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ hMr]; linarith
  have hρpos : 0 < ρ := by linarith
  have hbox : ∀ x ∈ S, ∀ i, |x i| ≤ N := fun x hx => hSN hx
  obtain ⟨s, hs1, hs2⟩ := exists_cell_finset ha β hN0 hMpos hY₀
  have hSsub : S ⊆ Set.Icc (fun _ : ι => -N) (fun _ : ι => N) := fun x hx =>
    ⟨fun i => (abs_le.1 (hbox x hx i)).1, fun i => (abs_le.1 (hbox x hx i)).2⟩
  have hIcc : volume (Set.Icc (fun _ : ι => -N) (fun _ : ι => N)) ≠ ⊤ :=
    (isCompact_Icc.measure_lt_top).ne
  have hSfin : volume S ≠ ⊤ := ((measure_mono hSsub).trans_lt (lt_top_iff_ne_top.2 hIcc)).ne
  have hSvol : volume.real S ≤ (2 * N) ^ Fintype.card ι := by
    have h1 : volume.real S ≤ volume.real (Set.Icc (fun _ : ι => -N) (fun _ : ι => N)) :=
      measureReal_mono hSsub hIcc
    have h2 : volume.real (Set.Icc (fun _ : ι => -N) (fun _ : ι => N)) =
        (2 * N) ^ Fintype.card ι := by
      rw [measureReal_def, Real.volume_Icc_pi_toReal (fun i => by show -N ≤ N; linarith)]
      simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ]
      rw [two_mul]
    exact h1.trans h2.le
  -- frontier arithmetic
  have hnear := near_arith hn1 hC₃ hMr1 hNpos hρ hρ1
  have hlat0 : 0 ≤ 3 ^ Fintype.card ι * latErr ι (N / ρ) :=
    mul_nonneg (by positivity) (latErr_nonneg _)
  set P : ℝ := N ^ (Fintype.card ι - 1) with hP
  have hP0 : 0 ≤ P := by positivity
  set Y : ℝ := N ^ Fintype.card ι / M with hY
  have hY0 : 0 ≤ Y := by positivity
  refine (tiling_sum_le' hSfin N q c (lam β) (fun v => vonMangoldtA_nonneg _ _) hLam s
    (fun k => coordMap β ⁻¹' cellOf K M Y₀ k)
    (fun k _ => measurableSet_preimage_polarCell β M _ _ _ _ _)
    (fun k hk k' hk' hne =>
      (cellOf_disjoint hMpos hY₀ (hs1 k hk).1 (hs1 k' hk').1 hne).preimage _)
    {x : ι → ℝ | mixedEmbedding.norm (coordMap β x) ≤ Y₀} (ρ := ρ) ?_ ?_
    (genDensity_nonneg β q c) (fun k => E * winY Y₀ M k.1) ?_ hL
    (cZ := Czc * (t + 1) * P) (cN := nearConst ι C₃ * Y) (vZ := Czv * t * P)
    (vN := nearConst ι C₃ * Y) ?_ ?_ (by positivity) (by positivity) ?_ ?_).trans ?_
  · -- diameter
    intro k hk x hx y hy i
    obtain ⟨y₀, hy₀b, hy₀c⟩ := (hs1 k hk).2
    exact hdiam M hM _ _ (lt_of_lt_of_le hY₀ (le_winY hY₀ M k.1)) (winY_succ Y₀ M k.1).le _ _ _
      N hN0 y₀ hy₀c hy₀b x hx y hy i
  · -- cover
    intro x hx
    by_cases h : mixedEmbedding.norm (coordMap β x) ≤ Y₀
    · exact Or.inl h
    · obtain ⟨k, hk, hmem⟩ := hs2 x (hbox x hx) (not_le.1 h)
      exact Or.inr (Set.mem_iUnion₂.2 ⟨k, hk, hmem⟩)
  · -- cells
    intro k hk hkS
    exact hcell k.1 k.2.1 k.2.2.1 k.2.2.2 _ (fun v => mem_boxPts_filter_iff hSN hkS q c v)
  · -- small-norm count
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hZcard N t hN ht0 htN S hS hSN q hq c)
    intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact hv
  · -- frontier count
    refine (card_boxPts_near_compl_le hS hbox hρpos q (by omega) c).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hlat0) hnear
    have : ρ / q ≤ ρ := div_le_self hρpos.le hqr
    linarith
  · -- small-norm volume
    exact hZvol N t hN ht0 htN S hSN
  · -- frontier volume
    refine (volume_near_compl_le hS hbox hρpos).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρpos.le ?_ _) hlat0) hnear
    linarith
  · -- final arithmetic
    have hgd := genDensity_le β q c
    have hgd0 := genDensity_nonneg β q c
    -- the cell term
    have hA1 : ∑ k ∈ s.filter (fun k => coordMap β ⁻¹' cellOf K M Y₀ k ⊆ S), E * winY Y₀ M k.1 ≤
        covolA a * 2 ^ nrRealPlaces K * 2 ^ Fintype.card ι / (volume (normLeOne K)).toReal * E *
          (M : ℝ) ^ (nrComplexPlaces K + rank K + 1) * N ^ Fintype.card ι := by
      refine (sum_cells_le hSfin _ (fun k => coordMap β ⁻¹' cellOf K M Y₀ k)
        (fun k => E * winY Y₀ M k.1)
        (c' := E * (covolA a * 2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K + 1) /
          (volume (normLeOne K)).toReal)) (by positivity) ?_ ?_ ?_ ?_).trans ?_
      · intro k hk
        have hvol := volume_real_preimage_polarCell ha β hMpos
          (lt_of_lt_of_le hY₀ (le_winY hY₀ M k.1)).le
          (winY_mono (M := M) hY₀ (Nat.le_succ k.1)) k.2.1 k.2.2.1 k.2.2.2
        have hk' : volume.real (coordMap β ⁻¹' cellOf K M Y₀ k) =
            (winY Y₀ M (k.1 + 1) - winY Y₀ M k.1) * (volume (normLeOne K)).toReal /
              (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) / covolA a := hvol
        rw [hk', winY_succ]
        refine le_of_eq ?_
        rw [pow_succ]
        field_simp
        ring
      · intro k hk
        exact measurableSet_preimage_polarCell β M _ _ _ _ _
      · intro k hk k' hk' hne
        exact (cellOf_disjoint hMpos hY₀ (hs1 k (Finset.mem_filter.1 hk).1).1
          (hs1 k' (Finset.mem_filter.1 hk').1).1 hne).preimage _
      · intro k hk
        exact (Finset.mem_filter.1 hk).2
      · have hc'' : 0 ≤ E * (covolA a * 2 ^ nrRealPlaces K *
            (M : ℝ) ^ (nrComplexPlaces K + rank K + 1) / (volume (normLeOne K)).toReal) := by
          positivity
        refine (mul_le_mul_of_nonneg_left hSvol hc'').trans (le_of_eq ?_)
        rw [mul_pow]
        ring
    exact le_trans (le_of_eq (add_assoc _ _ _))
      (add_le_add hA1 (final_arith hCzc hCzv hK₂ hL ht0.le hP0 hY0 hgd0 hgd))

end ManinKP.Kai
end
end

-- === M72 34: Mathproof.Manin72Full.Kai.CramerBasic ===
section
section










namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def cramW (K : Type*) [Field K] [NumberField K] (Q : ℝ) : ℝ :=
  (dedekindZeta_residue K)⁻¹ * ((primorialLt Q : ℝ) ^ finrank ℚ K /
    (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ))


def Sifted (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) : Prop :=
  Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a = a

open Classical in
lemma cramerA_eq (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    cramerA Q a x = if Sifted Q a x then cramW K Q else 0 := by
  unfold cramerA cramW Sifted
  rfl

open Classical in
lemma cram_eq (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    cram Q β v = if Sifted Q a (pt β v) then cramW K Q else 0 := by
  unfold cram
  exact cramerA_eq Q a (pt β v)

lemma cramW_nonneg (Q : ℝ) : 0 ≤ cramW K Q := by
  unfold cramW
  have := dedekindZeta_residue_pos K
  positivity

lemma cram_nonneg (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    0 ≤ cram Q β v := by
  classical
  rw [cram_eq]
  split_ifs
  · exact cramW_nonneg Q
  · exact le_rfl

lemma cram_le (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    cram Q β v ≤ cramW K Q := by
  classical
  rw [cram_eq]
  split_ifs
  · exact le_rfl
  · exact cramW_nonneg Q


lemma pt_add_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) (m : ℤ) :
    pt β (v + m • w) = pt β v + (m : 𝓞 K) * pt β w := by
  unfold pt
  rw [map_add, map_zsmul]
  push_cast
  rw [zsmul_eq_mul]


lemma span_add_sup {J : Ideal (𝓞 K)} (x z : 𝓞 K) (hz : z ∈ J) :
    Ideal.span {x + z} ⊔ J = Ideal.span {x} ⊔ J := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
      (Ideal.mem_sup_right hz)
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have h := Ideal.sub_mem (Ideal.span {x + z} ⊔ J)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (x + z)))
      (Ideal.mem_sup_right hz : z ∈ Ideal.span {x + z} ⊔ J)
    simpa using h


theorem cram_periodic (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) :
    cram Q β (v + (primorialLt Q : ℤ) • w) = cram Q β v := by
  classical
  rw [cram_eq, cram_eq, pt_add_smul]
  have hz : ((primorialLt Q : ℤ) : 𝓞 K) * pt β w ∈
      Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a := by
    apply Ideal.mul_mem_mul
    · rw [Int.cast_natCast]; exact Ideal.mem_span_singleton_self _
    · exact pt_mem β w
  unfold Sifted
  rw [span_add_sup _ _ hz]

end ManinKP.Kai
end
end

-- === M72 35: Mathproof.Manin72Full.Kai.CramerDensityLattice ===
section
section











namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]




lemma mem_mul_mul_of_coprime {I J a : Ideal (𝓞 K)} (h : I ⊔ J = ⊤) {x : 𝓞 K}
    (hI : x ∈ I * a) (hJ : x ∈ J * a) : x ∈ I * J * a := by
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h)
  have hx : x = s * x + t * x := by rw [← add_mul, hst, one_mul]
  rw [hx]
  refine Ideal.add_mem _ ?_ ?_
  · rw [mul_assoc]; exact Ideal.mul_mem_mul hs hJ
  · have h1 : t * x ∈ J * (I * a) := Ideal.mul_mem_mul ht hI
    rwa [← mul_assoc, mul_comm J I] at h1

open Classical in

lemma mem_prod_mul_iff (U : Finset (Ideal (𝓞 K))) (hU : ∀ 𝔭 ∈ U, 𝔭.IsMaximal)
    (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    x ∈ (∏ 𝔭 ∈ U, 𝔭) * a ↔ x ∈ a ∧ ∀ 𝔭 ∈ U, x ∈ 𝔭 * a := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert 𝔮 U h𝔮 ih =>
    have hU' : ∀ 𝔭 ∈ U, 𝔭.IsMaximal := fun 𝔭 h => hU 𝔭 (mem_insert_of_mem h)
    have h𝔮m : 𝔮.IsMaximal := hU 𝔮 (mem_insert_self _ _)
    rw [prod_insert h𝔮]
    constructor
    · intro hx
      have h1 : x ∈ (∏ 𝔭 ∈ U, 𝔭) * a := Ideal.mul_mono_left Ideal.mul_le_right hx
      have h2 : x ∈ 𝔮 * a := Ideal.mul_mono_left Ideal.mul_le_left hx
      obtain ⟨hxa, hxU⟩ := (ih hU').1 h1
      refine ⟨hxa, fun 𝔭 h𝔭 => ?_⟩
      rcases mem_insert.1 h𝔭 with h | h
      · rw [h]; exact h2
      · exact hxU 𝔭 h
    · rintro ⟨hxa, hx⟩
      have h1 : x ∈ (∏ 𝔭 ∈ U, 𝔭) * a :=
        (ih hU').2 ⟨hxa, fun 𝔭 h => hx 𝔭 (mem_insert_of_mem h)⟩
      have h2 : x ∈ 𝔮 * a := hx 𝔮 (mem_insert_self _ _)
      have hcop : 𝔮 ⊔ ∏ 𝔭 ∈ U, 𝔭 = ⊤ := Ideal.sup_prod_eq_top fun 𝔭 h𝔭 =>
        h𝔮m.coprime_of_ne (hU' 𝔭 h𝔭) (fun h => h𝔮 (h ▸ h𝔭))
      exact mem_mul_mul_of_coprime hcop h2 h1



theorem sup_mul_eq_iff {a J : Ideal (𝓞 K)} (ha : a ≠ ⊥) {x : 𝓞 K} (hx : x ∈ a) :
    Ideal.span {x} ⊔ J * a = a ↔
      ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal → J ≤ 𝔭 → x ∉ 𝔭 * a := by
  constructor
  · intro h 𝔭 h𝔭 hJ hx𝔭
    have hle : a ≤ 𝔭 * a := by
      refine h.symm.le.trans (sup_le ?_ (Ideal.mul_mono_left hJ))
      rw [Ideal.span_singleton_le_iff_mem]; exact hx𝔭
    have heq : 𝔭 * a = a := le_antisymm Ideal.mul_le_right hle
    have h1 : 𝔭 = 1 := (mul_eq_right₀ ha).1 heq
    exact h𝔭.ne_top (by rw [h1, Ideal.one_eq_top])
  · intro h
    have hle : Ideal.span {x} ⊔ J * a ≤ a := by
      refine sup_le ?_ Ideal.mul_le_right
      rw [Ideal.span_singleton_le_iff_mem]; exact hx
    obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.2 hle
    by_cases htop : J' = ⊤
    · rw [hJ', htop, Ideal.mul_top]
    · exfalso
      obtain ⟨𝔭, h𝔭, hle𝔭⟩ := Ideal.exists_le_maximal J' htop
      have hI : Ideal.span {x} ⊔ J * a ≤ 𝔭 * a := by
        rw [hJ', mul_comm 𝔭 a]; exact Ideal.mul_mono_right hle𝔭
      refine h 𝔭 h𝔭 ?_ (hI (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)))
      have h2 : J * a ≤ 𝔭 * a := le_sup_right.trans hI
      have h3 : 𝔭 * a ∣ J * a := Ideal.dvd_iff_le.2 h2
      exact Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_right ha).1 h3)





lemma pt_sub {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) :
    pt β (v - w) = pt β v - pt β w := map_sub (ptHom β) v w

lemma pt_zsmul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℤ) (w : ι → ℤ) :
    pt β (m • w) = (m : 𝓞 K) * pt β w := by
  calc pt β (m • w) = m • pt β w := map_zsmul (ptHom β) m w
    _ = (m : 𝓞 K) * pt β w := zsmul_eq_mul _ _

lemma pt_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (pt β) :=
  fun _ _ h => β.equivFun.symm.injective (Subtype.ext h)

lemma exists_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {z : 𝓞 K} (hz : z ∈ a) :
    ∃ w : ι → ℤ, pt β w = z :=
  ⟨β.equivFun ⟨z, hz⟩, by unfold pt; rw [LinearEquiv.symm_apply_apply]⟩


lemma exists_smul_of_mem_span_mul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {x : 𝓞 K}
    (hx : x ∈ Ideal.span {(q : 𝓞 K)} * a) : ∃ w : ι → ℤ, x = pt β ((q : ℤ) • w) := by
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
  obtain ⟨w, rfl⟩ := exists_pt_eq β hz
  exact ⟨w, by rw [pt_zsmul, Int.cast_natCast]⟩

lemma pt_smul_mem_span_mul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (w : ι → ℤ) :
    pt β ((q : ℤ) • w) ∈ Ideal.span {(q : 𝓞 K)} * a := by
  rw [pt_zsmul, Int.cast_natCast]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (pt_mem β w)





noncomputable def siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (𝔡 : Ideal (𝓞 K)) : AddSubgroup (ι → ℤ) :=
  (Ideal.span {(q : 𝓞 K)} * 𝔡 * a).toAddSubgroup.comap (ptHom β)

lemma mem_siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (𝔡 : Ideal (𝓞 K))
    (w : ι → ℤ) : w ∈ siftLattice β q 𝔡 ↔ pt β w ∈ Ideal.span {(q : 𝓞 K)} * 𝔡 * a := Iff.rfl

theorem mem_siftLattice_iff {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {𝔡 : Ideal (𝓞 K)}
    (hcop : Ideal.span {(q : 𝓞 K)} ⊔ 𝔡 = ⊤) (w : ι → ℤ) :
    w ∈ siftLattice β q 𝔡 ↔ (∀ i, (q : ℤ) ∣ w i) ∧ pt β w ∈ 𝔡 * a := by
  rw [mem_siftLattice]
  constructor
  · intro h
    have h1 : pt β w ∈ Ideal.span {(q : 𝓞 K)} * a := Ideal.mul_mono_left Ideal.mul_le_left h
    have h2 : pt β w ∈ 𝔡 * a := Ideal.mul_mono_left Ideal.mul_le_right h
    obtain ⟨w', hw'⟩ := exists_smul_of_mem_span_mul β q h1
    have hw : w = (q : ℤ) • w' := pt_injective β hw'
    refine ⟨fun i => ⟨w' i, ?_⟩, h2⟩
    rw [hw]; simp
  · rintro ⟨h1, h2⟩
    choose w' hw' using h1
    have hw : w = (q : ℤ) • w' := by
      funext i; rw [hw' i]; simp
    have h3 : pt β w ∈ Ideal.span {(q : 𝓞 K)} * a := by
      rw [hw]; exact pt_smul_mem_span_mul β q w'
    exact mem_mul_mul_of_coprime hcop h3 h2


theorem smul_mem_siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {𝔡 : Ideal (𝓞 K)}
    {m : ℕ} (hm : (m : 𝓞 K) ∈ 𝔡) (w : ι → ℤ) :
    (((q * m : ℕ) : ℤ)) • w ∈ siftLattice β q 𝔡 := by
  rw [mem_siftLattice, pt_zsmul]
  have : (((q * m : ℕ) : ℤ) : 𝓞 K) = (q : 𝓞 K) * (m : 𝓞 K) := by push_cast; ring
  rw [this]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hm) (pt_mem β w)


theorem absNorm_smul_mem_siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (𝔡 : Ideal (𝓞 K)) (w : ι → ℤ) :
    (((q * Ideal.absNorm 𝔡 : ℕ) : ℤ)) • w ∈ siftLattice β q 𝔡 :=
  smul_mem_siftLattice β q (Ideal.absNorm_mem 𝔡) w



theorem exists_coset {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {𝔡 : Ideal (𝓞 K)}
    (hcop : Ideal.span {(q : 𝓞 K)} ⊔ 𝔡 = ⊤) (c : ι → ℤ) :
    ∃ v₀ : ι → ℤ, ∀ v : ι → ℤ,
      ((∀ i, (q : ℤ) ∣ v i - c i) ∧ pt β v ∈ 𝔡 * a) ↔ v - v₀ ∈ siftLattice β q 𝔡 := by
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hcop)
  have hsc : s * pt β c ∈ Ideal.span {(q : 𝓞 K)} * a := Ideal.mul_mem_mul hs (pt_mem β c)
  obtain ⟨w, hw⟩ := exists_smul_of_mem_span_mul β q hsc
  have h0 : pt β (c - (q : ℤ) • w) ∈ 𝔡 * a := by
    rw [pt_sub, ← hw]
    have : pt β c - s * pt β c = t * pt β c := by
      have : pt β c = (s + t) * pt β c := by rw [hst, one_mul]
      linear_combination this
    rw [this]
    exact Ideal.mul_mem_mul ht (pt_mem β c)
  refine ⟨c - (q : ℤ) • w, fun v => ?_⟩
  rw [mem_siftLattice_iff β q hcop, pt_sub, Submodule.sub_mem_iff_left _ h0]
  refine and_congr_left fun _ => forall_congr' fun i => ?_
  have e : (v - (c - (q : ℤ) • w)) i = (v i - c i) + (q : ℤ) * w i := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact (dvd_add_left (dvd_mul_right _ _)).symm


theorem siftLattice_index {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (q : ℕ)
    (𝔡 : Ideal (𝓞 K)) :
    (siftLattice β q 𝔡).index = q ^ Fintype.card ι * Ideal.absNorm 𝔡 := by
  have hrange : (ptHom β).range = a.toAddSubgroup := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩; exact pt_mem β v
    · intro hx
      obtain ⟨w, hw⟩ := exists_pt_eq β (show x ∈ a from hx)
      exact ⟨w, hw⟩
  have hle : (Ideal.span {(q : 𝓞 K)} * 𝔡 * a).toAddSubgroup ≤ a.toAddSubgroup :=
    fun x hx => (Ideal.mul_le_right : Ideal.span {(q : 𝓞 K)} * 𝔡 * a ≤ a) hx
  have h1 : (siftLattice β q 𝔡).index * Ideal.absNorm a =
      Ideal.absNorm (Ideal.span {(q : 𝓞 K)} * 𝔡 * a) := by
    unfold siftLattice
    rw [AddSubgroup.index_comap, hrange, Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact AddSubgroup.relIndex_mul_index hle
  have hrank : finrank ℤ (𝓞 K) = Fintype.card ι :=
    (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
      (Module.finrank_eq_card_basis β)
  rw [map_mul, map_mul, Ideal.absNorm_span_natCast, hrank] at h1
  have hna : Ideal.absNorm a ≠ 0 := fun h => ha (Ideal.absNorm_eq_zero_iff.1 h)
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hna) h1



open Classical in


theorem card_grid_coset (Λ : AddSubgroup (ι → ℤ)) (M : ℕ) (hM : 0 < M)
    (hΛ : ∀ w : ι → ℤ, (M : ℤ) • w ∈ Λ) (v₀ : ι → ℤ) :
    ((grid ι M).filter (fun u => (fun i => (u i : ℤ)) - v₀ ∈ Λ)).card * Λ.index =
      M ^ Fintype.card ι := by
  haveI : NeZero M := ⟨hM.ne'⟩
  let φ : (ι → ℤ) →+ (ι → ZMod M) := (Int.castAddHom (ZMod M)).compLeft ι
  have hφ : ∀ (x : ι → ℤ) (i : ι), φ x i = ((x i : ℤ) : ZMod M) := fun _ _ => rfl
  have hsurj : Function.Surjective φ := fun g =>
    ⟨fun i => (ZMod.intCast_surjective (g i)).choose,
      funext fun i => (ZMod.intCast_surjective (g i)).choose_spec⟩
  have hker : φ.ker ≤ Λ := by
    intro x hx
    have hx0 : φ x = 0 := hx
    have hdvd : ∀ i, (M : ℤ) ∣ x i := fun i => by
      have := congrFun hx0 i
      rw [hφ] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    choose w hw using hdvd
    have : x = (M : ℤ) • w := by funext i; rw [hw i]; simp
    rw [this]; exact hΛ w
  have hmem : ∀ x : ι → ℤ, φ x ∈ Λ.map φ ↔ x ∈ Λ := by
    intro x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hk : x - y ∈ φ.ker := by
        show φ (x - y) = 0
        rw [map_sub, hyx, sub_self]
      have := Λ.add_mem (hker hk) hy
      rwa [sub_add_cancel] at this
    · intro hx; exact ⟨x, hx, rfl⟩
  have hidx : (Λ.map φ).index = Λ.index := AddSubgroup.index_map_eq Λ hsurj hker
  have hcard : Nat.card (Λ.map φ) * (Λ.map φ).index = M ^ Fintype.card ι := by
    rw [AddSubgroup.card_mul_index, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hcnt : ((grid ι M).filter (fun u => (fun i => (u i : ℤ)) - v₀ ∈ Λ)).card =
      Nat.card (Λ.map φ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun u _ => φ (fun i => (u i : ℤ)) - φ v₀) ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu
      rw [mem_filter, ← map_sub]
      exact ⟨mem_univ _, (hmem _).2 hu.2⟩
    · intro u hu u' hu' h
      rw [mem_filter] at hu hu'
      have hlt : ∀ i, u i < M := fun i => mem_range.1 (Fintype.mem_piFinset.1 hu.1 i)
      have hlt' : ∀ i, u' i < M := fun i => mem_range.1 (Fintype.mem_piFinset.1 hu'.1 i)
      have h' := sub_left_injective h
      funext i
      have hi := congrFun h' i
      rw [hφ, hφ, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt' i)] at hi
      exact hi
    · intro g hg
      rw [mem_filter] at hg
      have hval : φ (fun i => (((g + φ v₀) i).val : ℤ)) = g + φ v₀ := by
        funext i
        rw [hφ, Int.cast_natCast, ZMod.natCast_zmod_val]
      refine ⟨fun i => ((g + φ v₀) i).val, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 (ZMod.val_lt _), ?_⟩
        rw [← hmem, map_sub, hval, add_sub_cancel_right]
        exact hg.2
      · rw [hval, add_sub_cancel_right]
  rw [hcnt, ← hidx]
  exact hcard

end ManinKP.Kai
end
end

-- === M72 36: Mathproof.Manin72Full.Kai.CramerSieve ===
section
section


















namespace ManinKP.Kai

open ManinKP.PrimeAP3 Finset

section Sieve

variable {α β : Type*} [DecidableEq β]


lemma powerset_filter_forall (P : Finset β) (q : β → Prop) [DecidablePred q] :
    P.powerset.filter (fun U => ∀ p ∈ U, q p) = (P.filter q).powerset := by
  ext U
  simp only [mem_filter, mem_powerset, subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 x hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩


theorem sieve_lower_weighted (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Odd L) :
    (∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) ≤
      ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s := by
  have h1' : (∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) =
      ∑ s ∈ S, w s * ∑ U ∈ P.powerset,
        (if (∀ p ∈ U, E p s) then (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with hU
    · rw [Finset.sum_filter]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    · simp
  rw [h1', Finset.sum_filter]
  refine sum_le_sum fun s hs => ?_
  have hin : (∑ U ∈ P.powerset,
      (if (∀ p ∈ U, E p s) then (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) else 0)) =
      ∑ U ∈ (P.filter (fun p => E p s)).powerset,
        (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) := by
    rw [← Finset.sum_filter, powerset_filter_forall]
  have hb : ((∑ U ∈ (P.filter (fun p => E p s)).powerset,
      (if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) : ℤ) : ℝ) ≤
      ((if (P.filter (fun p => E p s)).card = 0 then 1 else 0 : ℤ) : ℝ) := by
    exact_mod_cast bonferroni_odd (P.filter (fun p => E p s)) L hL
  push_cast [apply_ite] at hb
  rw [hin]
  have hw0 := hw s hs
  by_cases hsift : ∀ p ∈ P, ¬ E p s
  · rw [if_pos hsift]
    have h0 : (P.filter (fun p => E p s)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hsift
    rw [if_pos h0] at hb
    nlinarith
  · rw [if_neg hsift]
    have h0 : (P.filter (fun p => E p s)).card ≠ 0 := by
      intro h
      rw [card_eq_zero, filter_eq_empty_iff] at h
      exact hsift h
    rw [if_neg h0] at hb
    nlinarith


theorem sum_powerset_neg_prod (P : Finset β) (g : β → ℝ) :
    ∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p = ∏ p ∈ P, (1 - g p) := by
  have : ∏ p ∈ P, (1 - g p) = ∏ p ∈ P, (-g p + 1) := by
    refine prod_congr rfl fun p _ => ?_
    ring
  rw [this, prod_add]
  refine sum_congr rfl fun U _ => ?_
  rw [prod_const_one, mul_one, prod_neg]


lemma pow_succ_add_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x ^ (k + 1) + (k + 1) * x ^ k * y ≤ (x + y) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : 0 ≤ x ^ k := pow_nonneg hx k
    have hxk1 : 0 ≤ x ^ (k + 1) := pow_nonneg hx _
    have hxy : 0 ≤ x + y := add_nonneg hx hy
    calc x ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * x ^ (k + 1) * y
        ≤ (x + y) * (x ^ (k + 1) + (k + 1) * x ^ k * y) := by
          have : 0 ≤ (k + 1 : ℝ) * x ^ k * y * y := by positivity
          have e : (x + y) * (x ^ (k + 1) + (k + 1) * x ^ k * y) =
              x ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * x ^ (k + 1) * y +
                (k + 1) * x ^ k * y * y := by
            push_cast; ring
          linarith
      _ ≤ (x + y) * (x + y) ^ (k + 1) := mul_le_mul_of_nonneg_left ih hxy
      _ = (x + y) ^ (k + 1 + 1) := by ring


noncomputable def esymmP (P : Finset β) (g : β → ℝ) (k : ℕ) : ℝ :=
  ∑ U ∈ P.powerset, if U.card = k then ∏ p ∈ U, g p else 0

lemma esymmP_insert {P : Finset β} {a : β} (ha : a ∉ P) (g : β → ℝ) (k : ℕ) :
    esymmP (insert a P) g (k + 1) = esymmP P g (k + 1) + g a * esymmP P g k := by
  unfold esymmP
  rw [sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have haU : a ∉ U := fun h => ha (mem_powerset.1 hU h)
  rw [card_insert_of_notMem haU, prod_insert haU]
  by_cases h : U.card = k
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, mul_zero]

lemma esymmP_zero (P : Finset β) (g : β → ℝ) : esymmP P g 0 = 1 := by
  unfold esymmP
  rw [sum_eq_single (∅ : Finset β)]
  · simp
  · intro U _ hU
    rw [if_neg (fun h => hU (card_eq_zero.1 h))]
  · intro h
    exact absurd (empty_mem_powerset P) h

lemma esymmP_nonneg (P : Finset β) (g : β → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    0 ≤ esymmP P g k := by
  unfold esymmP
  refine sum_nonneg fun U hU => ?_
  split_ifs
  · exact prod_nonneg fun p hp => hg p (mem_powerset.1 hU hp)
  · exact le_rfl


theorem factorial_mul_esymm_le (g : β → ℝ) (P : Finset β) (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    (k.factorial : ℝ) * esymmP P g k ≤ (∑ p ∈ P, g p) ^ k := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [esymmP_zero]
    | succ k =>
      unfold esymmP
      simp
  | insert a P ha ih =>
    have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => hg p (mem_insert_of_mem hp)
    have hga : 0 ≤ g a := hg a (mem_insert_self a P)
    cases k with
    | zero => simp [esymmP_zero]
    | succ k =>
      rw [esymmP_insert ha, sum_insert ha]
      have hG : 0 ≤ ∑ p ∈ P, g p := sum_nonneg hgP
      have h1 := ih hgP (k + 1)
      have h2 := ih hgP k
      have hb := pow_succ_add_ge (∑ p ∈ P, g p) (g a) hG hga k
      have hfac : ((k + 1).factorial : ℝ) = (k + 1) * (k.factorial : ℝ) := by
        push_cast [Nat.factorial_succ]
        ring
      have he : 0 ≤ esymmP P g k := esymmP_nonneg P g hgP k
      calc ((k + 1).factorial : ℝ) * (esymmP P g (k + 1) + g a * esymmP P g k)
          = ((k + 1).factorial : ℝ) * esymmP P g (k + 1) +
              (k + 1) * g a * ((k.factorial : ℝ) * esymmP P g k) := by
            rw [hfac]; ring
        _ ≤ (∑ p ∈ P, g p) ^ (k + 1) + (k + 1) * g a * (∑ p ∈ P, g p) ^ k := by
            have : 0 ≤ (k + 1 : ℝ) * g a := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h2 this]
        _ ≤ (g a + ∑ p ∈ P, g p) ^ (k + 1) := by
            rw [add_comm (g a)]
            linarith [hb]


theorem tail_le (g : β → ℝ) (P : Finset β) (hg : ∀ p ∈ P, 0 ≤ g p) (L : ℕ) :
    (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) ≤
      ∑ k ∈ Finset.Ioc L P.card, (∑ p ∈ P, g p) ^ k / (k.factorial : ℝ) := by
  have hsplit : (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) =
      ∑ k ∈ Finset.Ioc L P.card, esymmP P g k := by
    unfold esymmP
    rw [Finset.sum_comm]
    refine sum_congr rfl fun U hU => ?_
    have hcard : U.card ≤ P.card := card_le_card (mem_powerset.1 hU)
    rw [Finset.sum_ite_eq]
    by_cases h : L < U.card
    · rw [if_pos h, if_pos (mem_Ioc.2 ⟨h, hcard⟩)]
    · rw [if_neg h, if_neg (fun hm => h (mem_Ioc.1 hm).1)]
  rw [hsplit]
  refine sum_le_sum fun k _ => ?_
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hf, mul_comm]
  exact factorial_mul_esymm_le g P hg k




theorem brun_pure_sieve_lower (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Odd L)
    (X R : ℝ) (hX : 0 ≤ X) (g : β → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hR : ∀ U ∈ P.powerset, U.card ≤ L →
      |∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p| ≤ R) :
    X * ∏ p ∈ P, (1 - g p) -
        X * (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) -
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R ≤
      ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s := by
  refine le_trans ?_ (sieve_lower_weighted S w hw P E L hL)
  -- termwise: `(−1)^k A_U ≥ (−1)^k X ∏ g − R`
  have hterm : ∀ U ∈ P.powerset,
      (if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) - R else 0) ≤
      (if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) := by
    intro U hU
    split_ifs with hc
    · have h := hR U hU hc
      have habs : |(-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p)| ≤ R := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact h
      have := neg_abs_le ((-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p))
      nlinarith
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum hterm)
  -- evaluate the left side
  have hsum : (∑ U ∈ P.powerset,
      if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) - R else 0) =
      X * (∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p) -
        X * (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) -
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun U _ => ?_
    by_cases hc : U.card ≤ L
    · rw [if_pos hc, if_neg (by omega), if_pos hc]
      push_cast
      ring
    · rw [if_neg hc, if_pos (by omega), if_neg hc]
      push_cast
      ring
  rw [hsum, sum_powerset_neg_prod]
  have htail : (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) ≤
      ∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0 := by
    refine sum_le_sum fun U hU => ?_
    split_ifs
    · have h0 : 0 ≤ ∏ p ∈ U, g p := prod_nonneg fun p hp => hg p (mem_powerset.1 hU hp)
      have : (-1 : ℝ) ^ U.card ≤ 1 := by
        rcases neg_one_pow_eq_or ℝ U.card with h | h <;> rw [h] <;> norm_num
      nlinarith
    · exact le_rfl
  nlinarith [mul_le_mul_of_nonneg_left htail hX]

end Sieve

section LocalDensity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]



theorem card_pattern_good (h2 : (2 : F) ≠ 0) :
    (univ.filter (fun xy : F × F => xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ xy.1 + 2 * xy.2 ≠ 0)).card =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
  have hrow : ∀ x : F,
      (univ.filter (fun y : F => x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0)).card =
        if x = 0 then 0 else Fintype.card F - 2 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · have hne : (0 : F) ≠ -x / 2 := by
        intro h
        rcases div_eq_zero_iff.mp h.symm with h' | h'
        · exact hx (neg_eq_zero.mp h')
        · exact h2 h'
      have h2x : (2 : F) * (-x / 2) = -x := by field_simp
      have hset : univ.filter (fun y : F => x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0) =
          univ \ {0, -x / 2} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or]
        constructor
        · rintro ⟨-, hy, hxy⟩
          refine ⟨hy, fun h => hxy ?_⟩
          rw [h, h2x, add_neg_cancel]
        · rintro ⟨hy, hxy⟩
          refine ⟨hx, hy, fun h => hxy ?_⟩
          exact (eq_div_iff h2).mpr (by linear_combination h)
      rw [hset, card_univ_diff, card_pair hne]
  rw [card_filter, Fintype.sum_prod_type]
  have hinner : ∀ x : F, (∑ y : F, if x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0 then 1 else 0) =
      if x = 0 then 0 else Fintype.card F - 2 := by
    intro x
    rw [← hrow x, card_filter]
  simp only [hinner]
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), if_pos rfl, zero_add]
  rw [sum_congr rfl fun x hx => if_neg (ne_of_mem_erase hx), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]


theorem card_pattern_bad (h2 : (2 : F) ≠ 0) :
    (univ.filter (fun xy : F × F => xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0)).card + 2 =
      3 * Fintype.card F := by
  have hq : 2 ≤ Fintype.card F := by
    have : ({0, 1} : Finset F).card = 2 := card_pair zero_ne_one
    rw [← this]
    exact card_le_univ _
  have htot := card_filter_add_card_filter_not
    (s := (univ : Finset (F × F)))
    (fun xy : F × F => xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0)
  have hgood : (univ.filter (fun xy : F × F =>
      ¬ (xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0))).card =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
    rw [← card_pattern_good h2]
    congr 1
    ext xy
    simp only [mem_filter, mem_univ, true_and, not_or]
  rw [hgood, card_univ, Fintype.card_prod] at htot
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 2 := ⟨Fintype.card F - 2, by omega⟩
  rw [hm] at htot ⊢
  have : (m + 2 - 1) * (m + 2 - 2) = (m + 1) * m := by
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  rw [this] at htot
  nlinarith [htot]

end LocalDensity

section Periodic








variable {κ : Type*} [Fintype κ] [DecidableEq κ]


noncomputable def resBox (m : ℕ) : Finset (κ → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) m


noncomputable def alBox (m : ℕ) (l : κ → ℤ) (k : κ → ℕ) : Finset (κ → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (l i) (l i + m * k i)


def PeriodicMod (m : ℕ) (A : (κ → ℤ) → Prop) : Prop :=
  ∀ x y : κ → ℤ, (∀ i, x i ≡ y i [ZMOD m]) → (A x ↔ A y)

lemma card_Ico_filter_emod (m : ℕ) (hm : 0 < m) (a : ℤ) (k : ℕ) (v : ℤ) (hv0 : 0 ≤ v)
    (hvm : v < m) : ((Finset.Ico a (a + m * k)).filter (fun t => t % m = v)).card = k := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hset : (Finset.Ico a (a + m * k)).filter (fun t => t % m = v) =
      (Finset.Ico a (a + m * k)).filter (fun t => t ≡ v [ZMOD m]) := by
    refine filter_congr fun t _ => ?_
    rw [Int.ModEq, Int.emod_eq_of_lt hv0 hvm]
  rw [hset]
  have h := Int.Ico_filter_modEq_card (a := a) (b := a + m * k) (hr := hmz) v
  have hmq : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hmz.ne'
  have key : ⌈(((a + m * k : ℤ) : ℚ) - v) / ((m : ℤ) : ℚ)⌉ =
      ⌈((a : ℚ) - v) / ((m : ℤ) : ℚ)⌉ + (k : ℤ) := by
    rw [show (((a + m * k : ℤ) : ℚ) - v) / ((m : ℤ) : ℚ) =
        ((a : ℚ) - v) / ((m : ℤ) : ℚ) + ((k : ℤ) : ℚ) by
      push_cast; field_simp; ring]
    exact Int.ceil_add_intCast _ _
  rw [key, add_sub_cancel_left, max_eq_left (by positivity)] at h
  exact_mod_cast h



theorem card_alBox_filter (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (l : κ → ℤ) (k : κ → ℕ) :
    ((alBox m l k).filter A).card = ((resBox m).filter A).card * ∏ i, k i := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  let f : (κ → ℤ) → (κ → ℤ) := fun x i => x i % m
  have hfx : ∀ x ∈ (alBox m l k).filter A, f x ∈ (resBox m).filter A := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨?_, (hA x (f x) fun i => (Int.mod_modEq (x i) m).symm).1 hx.2⟩
    rw [resBox, Fintype.mem_piFinset]
    intro i
    exact mem_Ico.2 ⟨Int.emod_nonneg _ hmz.ne', Int.emod_lt_of_pos _ hmz⟩
  have hfib : ∀ r ∈ (resBox m).filter A,
      (((alBox m l k).filter A).filter (fun x => f x = r)).card = ∏ i, k i := by
    intro r hr
    rw [mem_filter] at hr
    obtain ⟨hrbox, hAr⟩ := hr
    have hr' : ∀ i, 0 ≤ r i ∧ r i < m := by
      intro i
      have := Fintype.mem_piFinset.1 hrbox i
      exact mem_Ico.1 this
    have hset : ((alBox m l k).filter A).filter (fun x => f x = r) =
        Fintype.piFinset fun i =>
          (Finset.Ico (l i) (l i + m * k i)).filter (fun t => t % m = r i) := by
      ext x
      simp only [mem_filter, alBox, Fintype.mem_piFinset, f, funext_iff]
      constructor
      · rintro ⟨⟨hx, -⟩, hxr⟩ i
        exact ⟨hx i, hxr i⟩
      · intro h
        refine ⟨⟨fun i => (h i).1, (hA x r fun i => ?_).2 hAr⟩, fun i => (h i).2⟩
        show x i % m = r i % m
        rw [(h i).2, Int.emod_eq_of_lt (hr' i).1 (hr' i).2]
    rw [hset, Fintype.card_piFinset]
    exact prod_congr rfl fun i _ => card_Ico_filter_emod m hm (l i) (k i) (r i) (hr' i).1 (hr' i).2
  rw [card_eq_sum_card_fiberwise (f := f) (t := (resBox m).filter A)
    (fun x hx => mem_coe.2 (hfx x (mem_coe.1 hx))), sum_congr rfl hfib, sum_const, smul_eq_mul]


theorem card_box_filter_ge (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (a b : κ → ℤ) (hab : ∀ i, a i ≤ b i) :
    ((resBox m).filter A).card * ∏ i, ((b i - a i) / m).toNat ≤
      ((Fintype.piFinset fun i => Finset.Ico (a i) (b i)).filter A).card := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [← card_alBox_filter m hm A hA a]
  refine card_le_card (filter_subset_filter _ ?_)
  intro x hx
  rw [alBox, Fintype.mem_piFinset] at hx
  rw [Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := mem_Ico.1 (hx i)
  refine mem_Ico.2 ⟨h1, lt_of_lt_of_le h2 ?_⟩
  have hq : 0 ≤ (b i - a i) / m := Int.ediv_nonneg (by linarith [hab i]) hmz.le
  rw [Int.toNat_of_nonneg hq]
  have := Int.ediv_mul_le (b i - a i) hmz.ne'
  linarith



theorem card_box_filter_le (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (a b : κ → ℤ) (hab : ∀ i, a i ≤ b i) :
    ((Fintype.piFinset fun i => Finset.Ico (a i) (b i)).filter A).card ≤
      ((resBox m).filter A).card * ∏ i, ((b i - a i) / m + 1).toNat := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [← card_alBox_filter m hm A hA a]
  refine card_le_card (filter_subset_filter _ ?_)
  intro x hx
  rw [Fintype.mem_piFinset] at hx
  rw [alBox, Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := mem_Ico.1 (hx i)
  refine mem_Ico.2 ⟨h1, lt_of_lt_of_le h2 ?_⟩
  have hq : 0 ≤ (b i - a i) / m + 1 :=
    add_nonneg (Int.ediv_nonneg (by linarith [hab i]) hmz.le) zero_le_one
  rw [Int.toNat_of_nonneg hq]
  have := Int.lt_ediv_add_one_mul_self (b i - a i) hmz
  linarith

end Periodic

end ManinKP.Kai

end
end

-- === M72 37: Mathproof.Manin72Full.Kai.CramerDensity ===
section
section






















namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma primorial_pos (Q : ℝ) : 0 < primorialLt Q := by
  unfold primorialLt
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos

lemma primorial_cast_ne_zero (Q : ℝ) : ((primorialLt Q : ℕ) : 𝓞 K) ≠ 0 :=
  Nat.cast_ne_zero.2 (primorial_pos Q).ne'

open Classical in

noncomputable def cramPrimes (K : Type*) [Field K] [NumberField K] (Q : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors
    (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)})).toFinset

lemma mem_cramPrimes {Q : ℝ} {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimes K Q ↔ 𝔭.IsMaximal ∧ ((primorialLt Q : ℕ) : 𝓞 K) ∈ 𝔭 := by
  classical
  have hne : Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact primorial_cast_ne_zero Q
  unfold cramPrimes
  rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hne,
    Ideal.span_singleton_le_iff_mem]
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hp.isMaximal ?_, hm⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at hm
    exact primorial_cast_ne_zero Q hm
  · rintro ⟨hm, h⟩; exact ⟨hm.isPrime, h⟩

lemma absNorm_pos_of_mem_cramPrimes {Q : ℝ} {𝔭 : Ideal (𝓞 K)} (h : 𝔭 ∈ cramPrimes K Q) :
    0 < Ideal.absNorm 𝔭 := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hbot := Ideal.absNorm_eq_zero_iff.1 h0
  have hm := (mem_cramPrimes.1 h).2
  rw [hbot, Ideal.mem_bot] at hm
  exact primorial_cast_ne_zero Q hm


theorem exists_prime_of_mem_cramPrimes {Q : ℝ} {𝔭 : Ideal (𝓞 K)} (h : 𝔭 ∈ cramPrimes K Q) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Q ∧ (p : 𝓞 K) ∈ 𝔭 ∧
      Ideal.absNorm 𝔭 ∣ p ^ finrank ℤ (𝓞 K) := by
  obtain ⟨hm, hP⟩ := mem_cramPrimes.1 h
  unfold primorialLt at hP
  rw [Nat.cast_prod] at hP
  have := hm.isPrime
  obtain ⟨p, hp, hpm⟩ := Ideal.IsPrime.prod_mem_iff.1 hP
  obtain ⟨_, hpp, hpQ⟩ := mem_filter.1 hp
  refine ⟨p, hpp, hpQ, hpm, ?_⟩
  rw [← Ideal.absNorm_span_natCast]
  refine Ideal.absNorm_dvd_absNorm_of_le ?_
  rw [Ideal.span_singleton_le_iff_mem]; exact hpm

open Classical in

noncomputable def cramPrimesIn (K : Type*) [Field K] [NumberField K] (Q : ℝ) (q : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (cramPrimes K Q).filter fun 𝔭 => (q : 𝓞 K) ∈ 𝔭

open Classical in

noncomputable def cramPrimesOut (K : Type*) [Field K] [NumberField K] (Q : ℝ) (q : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (cramPrimes K Q).filter fun 𝔭 => (q : 𝓞 K) ∉ 𝔭

lemma mem_cramPrimesIn {Q : ℝ} {q : ℕ} {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimesIn K Q q ↔ 𝔭 ∈ cramPrimes K Q ∧ (q : 𝓞 K) ∈ 𝔭 := by
  classical
  unfold cramPrimesIn
  rw [mem_filter]

lemma mem_cramPrimesOut {Q : ℝ} {q : ℕ} {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimesOut K Q q ↔ 𝔭 ∈ cramPrimes K Q ∧ (q : 𝓞 K) ∉ 𝔭 := by
  classical
  unfold cramPrimesOut
  rw [mem_filter]



def ClassGood (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) : Prop :=
  ∀ 𝔭 ∈ cramPrimesIn K Q q, pt β c ∉ 𝔭 * a

open Classical in

noncomputable def goodW (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) : ℝ :=
  if ClassGood Q β q c then cramW K Q else 0

lemma goodW_nonneg (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    0 ≤ goodW Q β q c := by
  unfold goodW
  split_ifs
  · exact cramW_nonneg Q
  · exact le_rfl




theorem sifted_iff (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (v : ι → ℤ) :
    Sifted Q a (pt β v) ↔ ∀ 𝔭 ∈ cramPrimes K Q, pt β v ∉ 𝔭 * a := by
  unfold Sifted
  rw [sup_mul_eq_iff ha (pt_mem β v)]
  constructor
  · intro h 𝔭 h𝔭
    obtain ⟨hm, hP⟩ := mem_cramPrimes.1 h𝔭
    refine h 𝔭 hm ?_
    rw [Ideal.span_singleton_le_iff_mem]; exact hP
  · intro h 𝔭 hm hJ
    rw [Ideal.span_singleton_le_iff_mem] at hJ
    exact h 𝔭 (mem_cramPrimes.2 ⟨hm, hJ⟩)


lemma mem_mul_iff_of_class {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} {𝔭 : Ideal (𝓞 K)}
    (hq : (q : 𝓞 K) ∈ 𝔭) {v c : ι → ℤ} (hv : ∀ i, (q : ℤ) ∣ v i - c i) :
    pt β v ∈ 𝔭 * a ↔ pt β c ∈ 𝔭 * a := by
  choose w hw using hv
  have hvc : v - c = (q : ℤ) • w := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact hw i
  have hle : Ideal.span {(q : 𝓞 K)} ≤ 𝔭 := by
    rw [Ideal.span_singleton_le_iff_mem]; exact hq
  have hmem : pt β v - pt β c ∈ 𝔭 * a := by
    rw [← pt_sub, hvc]
    exact Ideal.mul_mono_left hle (pt_smul_mem_span_mul β q w)
  constructor
  · intro h
    have h1 := Ideal.sub_mem _ h hmem
    rwa [sub_sub_cancel] at h1
  · intro h
    have h1 := Ideal.add_mem _ hmem h
    rwa [sub_add_cancel] at h1



theorem sifted_iff_of_class (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    {v c : ι → ℤ} (hv : ∀ i, (q : ℤ) ∣ v i - c i) :
    Sifted Q a (pt β v) ↔
      ClassGood Q β q c ∧ ∀ 𝔭 ∈ cramPrimesOut K Q q, pt β v ∉ 𝔭 * a := by
  rw [sifted_iff Q ha]
  unfold ClassGood
  constructor
  · intro h
    refine ⟨fun 𝔭 h𝔭 hc => ?_, fun 𝔭 h𝔭 => h 𝔭 (mem_cramPrimesOut.1 h𝔭).1⟩
    obtain ⟨h1, h2⟩ := mem_cramPrimesIn.1 h𝔭
    exact h 𝔭 h1 ((mem_mul_iff_of_class β h2 hv).2 hc)
  · rintro ⟨hg, ho⟩ 𝔭 h𝔭
    by_cases hq : (q : 𝓞 K) ∈ 𝔭
    · intro hx
      exact hg 𝔭 (mem_cramPrimesIn.2 ⟨h𝔭, hq⟩) ((mem_mul_iff_of_class β hq hv).1 hx)
    · exact ho 𝔭 (mem_cramPrimesOut.2 ⟨h𝔭, hq⟩)

open Classical in

theorem cram_eq_of_class (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    {v c : ι → ℤ} (hv : ∀ i, (q : ℤ) ∣ v i - c i) :
    cram Q β v = goodW Q β q c *
      ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - (if pt β v ∈ 𝔭 * a then (1 : ℝ) else 0)) := by
  rw [cram_eq]
  unfold goodW
  by_cases hg : ClassGood Q β q c
  · by_cases ho : ∀ 𝔭 ∈ cramPrimesOut K Q q, pt β v ∉ 𝔭 * a
    · rw [if_pos ((sifted_iff_of_class Q ha β hv).2 ⟨hg, ho⟩), if_pos hg, Finset.prod_eq_one,
        mul_one]
      intro 𝔭 h𝔭
      rw [if_neg (ho 𝔭 h𝔭), sub_zero]
    · rw [if_neg (fun h => ho ((sifted_iff_of_class Q ha β hv).1 h).2), if_pos hg]
      push_neg at ho
      obtain ⟨𝔭, h𝔭, hx⟩ := ho
      rw [Finset.prod_eq_zero h𝔭 (by rw [if_pos hx, sub_self]), mul_zero]
  · rw [if_neg (fun h => hg ((sifted_iff_of_class Q ha β hv).1 h).1), if_neg hg, zero_mul]

open Classical in



theorem sum_boxPts_cram_eq (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (N : ℝ)
    (S : Set (ι → ℝ)) (q : ℕ) (c : ι → ℤ) :
    ∑ v ∈ boxPts N S q c, cram Q β v =
      ∑ v ∈ (boxPts N S q c).filter
        (fun v => ∀ 𝔭 ∈ cramPrimesOut K Q q, ¬ pt β v ∈ 𝔭 * a), goodW Q β q c := by
  rw [Finset.sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have hc : ∀ i, (q : ℤ) ∣ v i - c i := by
    unfold boxPts at hv
    exact (mem_filter.1 hv).2.2
  rw [cram_eq_of_class Q ha β hc]
  by_cases h : ∀ 𝔭 ∈ cramPrimesOut K Q q, ¬ pt β v ∈ 𝔭 * a
  · rw [if_pos h, Finset.prod_eq_one, mul_one]
    intro 𝔭 h𝔭
    rw [if_neg (h 𝔭 h𝔭), sub_zero]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨𝔭, h𝔭, hx⟩ := h
    rw [Finset.prod_eq_zero h𝔭 (by rw [if_pos hx, sub_self]), mul_zero]



lemma span_sup_prod_eq_top {Q : ℝ} {q : ℕ} {U : Finset (Ideal (𝓞 K))}
    (hU : U ⊆ cramPrimesOut K Q q) : Ideal.span {(q : 𝓞 K)} ⊔ ∏ 𝔭 ∈ U, 𝔭 = ⊤ := by
  refine Ideal.sup_prod_eq_top fun 𝔭 h𝔭 => ?_
  obtain ⟨h1, h2⟩ := mem_cramPrimesOut.1 (hU h𝔭)
  have hm := (mem_cramPrimes.1 h1).1
  by_contra hne
  have heq : 𝔭 = Ideal.span {(q : 𝓞 K)} ⊔ 𝔭 := hm.eq_of_le hne le_sup_right
  apply h2
  rw [heq]
  exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

lemma primorial_mem_prod {Q : ℝ} {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ cramPrimes K Q) :
    ((primorialLt Q : ℕ) : 𝓞 K) ∈ ∏ 𝔭 ∈ U, 𝔭 := by
  have h := (mem_prod_mul_iff U (fun 𝔭 h => (mem_cramPrimes.1 (hU h)).1) ⊤
    ((primorialLt Q : ℕ) : 𝓞 K)).2
    ⟨Submodule.mem_top, fun 𝔭 h => by rw [Ideal.mul_top]; exact (mem_cramPrimes.1 (hU h)).2⟩
  rwa [Ideal.mul_top] at h




theorem exists_coset_of_subset (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ cramPrimesOut K Q q) (c : ι → ℤ) :
    ∃ v₀ : ι → ℤ, ∀ v : ι → ℤ,
      ((∀ i, (q : ℤ) ∣ v i - c i) ∧ ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a) ↔
        v - v₀ ∈ siftLattice β q (∏ 𝔭 ∈ U, 𝔭) := by
  obtain ⟨v₀, h⟩ := exists_coset β q (span_sup_prod_eq_top hU) c
  refine ⟨v₀, fun v => ?_⟩
  rw [← h v, mem_prod_mul_iff U
    (fun 𝔭 h𝔭 => (mem_cramPrimes.1 (mem_cramPrimesOut.1 (hU h𝔭)).1).1) a,
    and_iff_right (pt_mem β v)]


theorem siftLattice_index_prod {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (q : ℕ)
    (U : Finset (Ideal (𝓞 K))) :
    (siftLattice β q (∏ 𝔭 ∈ U, 𝔭)).index =
      q ^ Fintype.card ι * ∏ 𝔭 ∈ U, Ideal.absNorm 𝔭 := by
  rw [siftLattice_index ha, map_prod]

open Classical in

theorem card_grid_class (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ cramPrimesOut K Q q) (c : ι → ℤ) :
    ((grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a)).card *
      (q ^ Fintype.card ι * ∏ 𝔭 ∈ U, Ideal.absNorm 𝔭) =
      (q * primorialLt Q) ^ Fintype.card ι := by
  obtain ⟨v₀, h⟩ := exists_coset_of_subset Q β q hU c
  have hU' : U ⊆ cramPrimes K Q := fun 𝔭 h𝔭 => (mem_cramPrimesOut.1 (hU h𝔭)).1
  have key := card_grid_coset (siftLattice β q (∏ 𝔭 ∈ U, 𝔭)) (q * primorialLt Q)
    (Nat.mul_pos hq (primorial_pos Q))
    (fun w => smul_mem_siftLattice β q (primorial_mem_prod hU') w) v₀
  rw [siftLattice_index_prod ha] at key
  have e : (grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a) =
      (grid ι (q * primorialLt Q)).filter
        (fun u : ι → ℕ => (fun i => (u i : ℤ)) - v₀ ∈ siftLattice β q (∏ 𝔭 ∈ U, 𝔭)) :=
    Finset.filter_congr fun u _ => h (fun i => (u i : ℤ))
  rw [e]
  exact key



open Classical in


theorem classDensity_eq (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) (c : ι → ℤ) :
    classDensity Q β q c = goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹ *
      ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := by
  have hP : (0 : ℝ) < (primorialLt Q : ℝ) := by exact_mod_cast primorial_pos Q
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hPn : ((primorialLt Q : ℝ)) ^ Fintype.card ι ≠ 0 := (pow_pos hP _).ne'
  have hqn : ((q : ℝ)) ^ Fintype.card ι ≠ 0 := (pow_pos hq0 _).ne'
  -- the count of each event, in `ℝ`
  have hcount : ∀ U ∈ (cramPrimesOut K Q q).powerset,
      (((grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a)).card : ℝ) =
        (primorialLt Q : ℝ) ^ Fintype.card ι * ∏ 𝔭 ∈ U, ((Ideal.absNorm 𝔭 : ℝ))⁻¹ := by
    intro U hU
    have hUO := mem_powerset.1 hU
    have h := card_grid_class Q ha β hq hUO c
    have hN : (0 : ℝ) < ∏ 𝔭 ∈ U, (Ideal.absNorm 𝔭 : ℝ) := prod_pos fun 𝔭 h𝔭 => by
      exact_mod_cast absNorm_pos_of_mem_cramPrimes (mem_cramPrimesOut.1 (hUO h𝔭)).1
    have h' : (((grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a)).card : ℝ) *
        ((q : ℝ) ^ Fintype.card ι * ∏ 𝔭 ∈ U, (Ideal.absNorm 𝔭 : ℝ)) =
        (q : ℝ) ^ Fintype.card ι * (primorialLt Q : ℝ) ^ Fintype.card ι := by
      rw [← mul_pow]
      exact_mod_cast h
    rw [Finset.prod_inv_distrib, eq_mul_inv_iff_mul_eq₀ hN.ne']
    refine mul_left_cancel₀ hqn ?_
    linear_combination h'
  -- the local factors of one point
  have hterm : ∀ u ∈ grid ι (q * primorialLt Q),
      (if ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i then cram Q β (fun i => (u i : ℤ)) else 0) =
        goodW Q β q c * ∑ U ∈ (cramPrimesOut K Q q).powerset, (-1 : ℝ) ^ U.card *
          (if (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
            ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a then (1 : ℝ) else 0) := by
    intro u _
    by_cases hc : ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i
    · have e : ∏ 𝔭 ∈ cramPrimesOut K Q q,
            (1 - (if pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a then (1 : ℝ) else 0)) =
          ∑ U ∈ (cramPrimesOut K Q q).powerset, (-1 : ℝ) ^ U.card *
            ∏ 𝔭 ∈ U, (if pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a then (1 : ℝ) else 0) :=
        (sum_powerset_neg_prod (cramPrimesOut K Q q) _).symm
      rw [if_pos hc, cram_eq_of_class Q ha β (v := fun i => (u i : ℤ)) hc, e]
      congr 1
      refine sum_congr rfl fun U _ => ?_
      rw [Finset.prod_boole]
      congr 1
      exact if_congr (and_iff_right hc).symm rfl rfl
    · rw [if_neg hc]
      symm
      rw [Finset.sum_eq_zero, mul_zero]
      intro U _
      rw [if_neg (fun h => hc h.1), mul_zero]
  have e2 : ∑ U ∈ (cramPrimesOut K Q q).powerset, (-1 : ℝ) ^ U.card *
        ∏ 𝔭 ∈ U, ((Ideal.absNorm 𝔭 : ℝ))⁻¹ =
      ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) :=
    sum_powerset_neg_prod (cramPrimesOut K Q q) _
  have hsum : ∑ u ∈ grid ι (q * primorialLt Q),
      (if ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i then cram Q β (fun i => (u i : ℤ)) else 0) =
      goodW Q β q c * ((primorialLt Q : ℝ) ^ Fintype.card ι *
        ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹)) := by
    rw [sum_congr rfl hterm, ← mul_sum, sum_comm]
    congr 1
    rw [← e2, mul_sum]
    refine sum_congr rfl fun U hU => ?_
    rw [← mul_sum, Finset.sum_boole, hcount U hU]
    ring
  unfold classDensity
  rw [hsum, Nat.cast_mul, mul_pow, mul_inv]
  calc ((q : ℝ) ^ Fintype.card ι)⁻¹ * ((primorialLt Q : ℝ) ^ Fintype.card ι)⁻¹ *
        (goodW Q β q c * ((primorialLt Q : ℝ) ^ Fintype.card ι *
          ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹))) =
      goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹ *
        (∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹)) *
        (((primorialLt Q : ℝ) ^ Fintype.card ι)⁻¹ * (primorialLt Q : ℝ) ^ Fintype.card ι) := by
        ring
    _ = _ := by rw [inv_mul_cancel₀ hPn, mul_one]




theorem mainTerm_eq_brun (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) (S : Set (ι → ℝ)) (c : ι → ℤ) :
    mainTerm Q β S q c =
      ((MeasureTheory.volume S).toReal * goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹) *
        ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := by
  unfold mainTerm
  rw [classDensity_eq Q ha β hq c]
  ring



lemma dvd_primorialLt {p : ℕ} (hp : p.Prime) {Q : ℝ} (hpQ : (p : ℝ) < Q) :
    p ∣ primorialLt Q := by
  unfold primorialLt
  exact Finset.dvd_prod_of_mem (fun p : ℕ => p)
    (mem_filter.2 ⟨mem_range.2 (Nat.lt_ceil.2 hpQ), hp, hpQ⟩)


lemma exists_prime_cast_mem {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) :
    ∀ q : ℕ, 1 ≤ q → (q : 𝓞 K) ∈ 𝔭 → ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ (p : 𝓞 K) ∈ 𝔭 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq hmem
    have hq1 : q ≠ 1 := by
      intro h1
      rw [h1, Nat.cast_one] at hmem
      exact h𝔭.ne_top ((Ideal.eq_top_iff_one _).2 hmem)
    have hp := Nat.minFac_prime hq1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd q
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    have hcast : (q.minFac : 𝓞 K) * (k : 𝓞 K) ∈ 𝔭 := by
      have e : (q : 𝓞 K) = (q.minFac : 𝓞 K) * (k : 𝓞 K) := by
        rw [← Nat.cast_mul]; exact congrArg _ hk
      rw [← e]; exact hmem
    rcases h𝔭.mem_or_mem hcast with h | h
    · exact ⟨q.minFac, hp, Nat.minFac_dvd q, h⟩
    · have hlt : k < q := by
        calc k < 2 * k := by omega
          _ ≤ q.minFac * k := Nat.mul_le_mul_right k hp.two_le
          _ = q := hk.symm
      obtain ⟨p, hpp, hpk, hpm⟩ := ih k hlt hk0 h
      exact ⟨p, hpp, hpk.trans (Dvd.intro_left _ hk.symm), hpm⟩


theorem mem_cramPrimesIn_iff {Q : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimesIn K Q q ↔ 𝔭.IsMaximal ∧ (q : 𝓞 K) ∈ 𝔭 := by
  rw [mem_cramPrimesIn, mem_cramPrimes]
  constructor
  · rintro ⟨⟨hm, _⟩, hq'⟩; exact ⟨hm, hq'⟩
  · rintro ⟨hm, hq'⟩
    refine ⟨⟨hm, ?_⟩, hq'⟩
    obtain ⟨p, hp, hpq, hpm⟩ := exists_prime_cast_mem hm.isPrime q hq hq'
    obtain ⟨k, hk⟩ := dvd_primorialLt hp (hsmall p hp hpq)
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hpm



theorem classGood_iff (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ) :
    ClassGood Q β q c ↔ Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a := by
  rw [sup_mul_eq_iff ha (pt_mem β c)]
  unfold ClassGood
  constructor
  · intro h 𝔭 hm hJ
    rw [Ideal.span_singleton_le_iff_mem] at hJ
    exact h 𝔭 ((mem_cramPrimesIn_iff hq hsmall).2 ⟨hm, hJ⟩)
  · intro h 𝔭 h𝔭
    obtain ⟨hm, hq'⟩ := (mem_cramPrimesIn_iff hq hsmall).1 h𝔭
    refine h 𝔭 hm ?_
    rw [Ideal.span_singleton_le_iff_mem]; exact hq'

open Classical in

theorem classDensity_eq_of_small (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ) :
    classDensity Q β q c =
      (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then cramW K Q else 0) *
        ((q : ℝ) ^ Fintype.card ι)⁻¹ *
        ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := by
  rw [classDensity_eq Q ha β hq c]
  unfold goodW
  rw [if_congr (classGood_iff Q ha β hq hsmall c) rfl rfl]


theorem classDensity_eq_zero_of_not_coprime (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ)
    (hbad : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a ≠ a) :
    classDensity Q β q c = 0 := by
  classical
  rw [classDensity_eq_of_small Q ha β hq hsmall c, if_neg hbad, zero_mul, zero_mul]


theorem mainTerm_eq_zero_of_not_coprime (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (S : Set (ι → ℝ)) (c : ι → ℤ)
    (hbad : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a ≠ a) :
    mainTerm Q β S q c = 0 := by
  unfold mainTerm
  rw [classDensity_eq_zero_of_not_coprime Q ha β hq hsmall c hbad, mul_zero]


theorem cram_eq_zero_of_not_coprime (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) {v c : ι → ℤ}
    (hv : ∀ i, (q : ℤ) ∣ v i - c i)
    (hbad : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a ≠ a) :
    cram Q β v = 0 := by
  classical
  rw [cram_eq_of_class Q ha β hv]
  unfold goodW
  rw [if_neg (fun h => hbad ((classGood_iff Q ha β hq hsmall c).1 h)), zero_mul]


theorem exists_log_rpow_lt_exp (B : ℝ) : ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
    Real.log N ^ B < Real.exp (Real.log N ^ ((1 : ℝ) / 100)) := by
  have h1 : Filter.Tendsto (fun N : ℝ => Real.log N ^ ((1 : ℝ) / 100)) Filter.atTop
      Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp Real.tendsto_log_atTop
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (100 * B) 1 one_pos).comp h1
  have h3 : ∀ᶠ N : ℝ in Filter.atTop, (Real.log N ^ ((1 : ℝ) / 100)) ^ (100 * B) *
      Real.exp (-1 * Real.log N ^ ((1 : ℝ) / 100)) < 1 :=
    (tendsto_order.1 h2).2 1 zero_lt_one
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (h3.and (Filter.eventually_ge_atTop 1))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨h, hN1⟩ := hN₁ N hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  rw [← Real.rpow_mul hlog] at h
  have e : (1 : ℝ) / 100 * (100 * B) = B := by ring
  rw [e, neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at h
  exact h



theorem exists_small_primes (B : ℝ) : ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ Q : ℝ,
    Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q → ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ Real.log N ^ B → ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q := by
  obtain ⟨N₀, hN₀⟩ := exists_log_rpow_lt_exp B
  refine ⟨N₀, fun N hN Q hQ q hq hqB p _ hpq => ?_⟩
  have hple : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq hpq
  exact lt_of_le_of_lt (hple.trans hqB) ((hN₀ N hN).trans hQ)

end ManinKP.Kai
end
end

-- === M72 38: Mathproof.Manin72Full.Kai.BoxMainDensity ===
section
section



















namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset
open IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


theorem phiK_span_natCast_pos (m : ℕ) (hm : 0 < m) :
    0 < phiK (Ideal.span {(m : 𝓞 K)}) := by
  have hm0 : (m : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hI : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hm0
  haveI : Finite (𝓞 K ⧸ Ideal.span {(m : 𝓞 K)}) := Ring.HasFiniteQuotients.finiteQuotient hI
  unfold phiK
  exact Nat.card_pos


theorem phiK_span_natCast_eq (m : ℕ) (hm : 0 < m) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ 𝔭, 𝔭 ∈ T ↔ 𝔭.IsMaximal ∧ (m : 𝓞 K) ∈ 𝔭) :
    (phiK (Ideal.span {(m : 𝓞 K)}) : ℝ) =
      (m : ℝ) ^ finrank ℚ K * ∏ 𝔭 ∈ T, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) := by
  classical
  have hm0 : (m : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hI : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hm0
  haveI : Finite (𝓞 K ⧸ Ideal.span {(m : 𝓞 K)}) := Ring.HasFiniteQuotients.finiteQuotient hI
  let S : Finset (HeightOneSpectrum (𝓞 K)) := (Ideal.finite_factors hI).toFinset
  have hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ Ideal.span {(m : 𝓞 K)} := fun v => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have h1 := Ideal.card_units_quotient_eq_absNorm_mul_prod (F := ℝ) (Ideal.span {(m : 𝓞 K)}) hS
  have hprod : ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) =
      ∏ 𝔭 ∈ T, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) := by
    refine Finset.prod_bij (fun v _ => v.asIdeal) ?_ ?_ ?_ ?_
    · intro v hv
      rw [hT]
      refine ⟨v.isMaximal, ?_⟩
      have h := (hS v).1 hv
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at h
      exact h
    · intro v _ w _ h
      exact HeightOneSpectrum.ext h
    · intro 𝔭 h𝔭
      obtain ⟨hmax, hmem⟩ := (hT 𝔭).1 h𝔭
      have hne : 𝔭 ≠ ⊥ := fun h => hm0 (by rw [h, Ideal.mem_bot] at hmem; exact hmem)
      refine ⟨⟨𝔭, hmax.isPrime, hne⟩, ?_, rfl⟩
      rw [hS, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hmem
    · intro v _
      rfl
  unfold phiK
  rw [h1, hprod, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow]

open Classical in



theorem classDensity_eq_residue (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ) :
    classDensity Q β q c =
      if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
        (dedekindZeta_residue K)⁻¹ / (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ)
      else 0 := by
  rw [classDensity_eq_of_small Q ha β hq hsmall c]
  split_ifs with h
  · have hn : finrank ℚ K = Fintype.card ι := by
      rw [← RingOfIntegers.rank]
      exact (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
        (Module.finrank_eq_card_basis β)
    have hP := phiK_span_natCast_eq (K := K) (primorialLt Q) (primorial_pos Q) (cramPrimes K Q)
      (fun 𝔭 => mem_cramPrimes)
    have hq' := phiK_span_natCast_eq (K := K) q hq (cramPrimesIn K Q q)
      (fun 𝔭 => mem_cramPrimesIn_iff hq hsmall)
    have hsplit : ∏ 𝔭 ∈ cramPrimes K Q, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) =
        (∏ 𝔭 ∈ cramPrimesIn K Q q, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹)) *
          ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) := by
      unfold cramPrimesIn cramPrimesOut
      exact (Finset.prod_filter_mul_prod_filter_not (cramPrimes K Q)
        (fun 𝔭 => (q : 𝓞 K) ∈ 𝔭) _).symm
    have hPpos : (0 : ℝ) < (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ) := by
      exact_mod_cast phiK_span_natCast_pos (K := K) (primorialLt Q) (primorial_pos Q)
    rw [hn] at hP hq'
    rw [hsplit] at hP
    set A := ∏ 𝔭 ∈ cramPrimesIn K Q q, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) with hA
    set Bo := ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) with hBo
    have hne : ((primorialLt Q : ℕ) : ℝ) ^ Fintype.card ι * (A * Bo) ≠ 0 := by
      rw [← hP]; exact hPpos.ne'
    have hPn : ((primorialLt Q : ℕ) : ℝ) ^ Fintype.card ι ≠ 0 := left_ne_zero_of_mul hne
    have hA0 : A ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
    have hB0 : Bo ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    have hq0 : ((q : ℕ) : ℝ) ^ Fintype.card ι ≠ 0 := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      positivity
    unfold cramW
    rw [hn, hP, hq']
    field_simp
  · rw [zero_mul, zero_mul]

open Classical in


theorem mainTerm_eq_residue (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q)
    (S : Set (ι → ℝ)) (c : ι → ℤ) :
    mainTerm Q β S q c =
      (MeasureTheory.volume S).toReal *
        (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
          (dedekindZeta_residue K)⁻¹ / (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ)
        else 0) := by
  unfold mainTerm
  rw [classDensity_eq_residue Q ha β hq hsmall c]

end ManinKP.Kai
end
end

-- === M72 39: Mathproof.Manin72Full.Kai.BoxMainGen ===
section
section




















namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


lemma card_grid_class_eq_one (q : ℕ) (hq : 0 < q) (u : ι → ℤ) :
    ((grid ι q).filter fun c : ι → ℕ => ∀ i, (q : ℤ) ∣ u i - (c i : ℤ)).card = 1 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [Finset.card_eq_one]
  refine ⟨fun i => (u i % q).toNat, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_singleton, grid, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · rintro ⟨hb, hd⟩
    funext i
    have h1 : u i % q = (c i : ℤ) % q :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (hd i))
    have h2 : (c i : ℤ) % q = c i :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hb i)
    rw [h1, h2]
    exact (Int.toNat_natCast _).symm
  · intro hc
    subst hc
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h0 := Int.emod_nonneg (u i) hq'.ne'
      have h1 := Int.emod_lt_of_pos (u i) hq'
      rw [← Nat.cast_lt (α := ℤ), Int.toNat_of_nonneg h0]
      exact h1
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg (u i) hq'.ne')]
      exact (Int.mod_modEq (u i) q).dvd


lemma sum_class_ite (q : ℕ) (hq : 0 < q) (u : ι → ℤ) (x : ℝ) :
    ∑ c ∈ grid ι q, (if ∀ i, (q : ℤ) ∣ u i - (c i : ℤ) then x else 0) = x := by
  rw [← Finset.sum_filter, Finset.sum_const, card_grid_class_eq_one q hq u, one_smul]

lemma card_grid (q : ℕ) : ((grid ι q).card : ℝ) = (q : ℝ) ^ Fintype.card ι := by
  simp [grid, Fintype.card_piFinset]


theorem sum_grid_mul_periodic (q P : ℕ) (hP : 0 < P) (f : (ι → ℤ) → ℝ)
    (hf : ∀ v w : ι → ℤ, f (v + (P : ℤ) • w) = f v) :
    ∑ u ∈ grid ι (q * P), f (fun i => (u i : ℤ)) =
      (q : ℝ) ^ Fintype.card ι * ∑ u ∈ grid ι P, f (fun i => (u i : ℤ)) := by
  have h1 : ∑ u ∈ grid ι (q * P), f (fun i => (u i : ℤ)) =
      ∑ x ∈ grid ι P ×ˢ grid ι q, f (fun i => (x.1 i : ℤ)) := by
    refine Finset.sum_bij' (fun u _ => ((fun i => u i % P), (fun i => u i / P)))
      (fun x _ => fun i => x.1 i + P * x.2 i) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [grid, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_product] at hu ⊢
      refine ⟨fun i => Nat.mod_lt _ hP, fun i => Nat.div_lt_of_lt_mul ?_⟩
      have h := hu i
      rwa [mul_comm] at h
    · intro x hx
      simp only [grid, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_product] at hx ⊢
      intro i
      have ha := hx.1 i
      have hb := hx.2 i
      calc x.1 i + P * x.2 i < P + P * x.2 i := by omega
        _ = P * (x.2 i + 1) := by ring
        _ ≤ P * q := Nat.mul_le_mul_left _ hb
        _ = q * P := mul_comm _ _
    · intro u _
      funext i
      exact Nat.mod_add_div (u i) P
    · intro x hx
      simp only [grid, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_product] at hx
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · show (x.1 i + P * x.2 i) % P = x.1 i
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx.1 i)]
      · show (x.1 i + P * x.2 i) / P = x.2 i
        rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (hx.1 i), zero_add]
    · intro u _
      have h := hf (fun i => ((u i % P : ℕ) : ℤ)) (fun i => ((u i / P : ℕ) : ℤ))
      rw [← h]
      congr 1
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 := Nat.mod_add_div (u i) P
      exact_mod_cast h2.symm
  rw [h1, Finset.sum_product]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum, card_grid]


lemma phiK_span_one' : (phiK (Ideal.span {((1 : ℕ) : 𝓞 K)}) : ℝ) = 1 := by
  have h := phiK_span_natCast_eq (K := K) 1 Nat.one_pos ∅ (fun 𝔭 =>
    ⟨fun h => absurd h (Finset.notMem_empty _), fun ⟨hm, h1⟩ =>
      absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h1)) hm.ne_top⟩)
  rw [h]
  simp


theorem card_genGrid {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q) :
    (genGrid β q).card = phiK (Ideal.span {(q : 𝓞 K)}) := by
  classical
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < (q : ℝ) + 1 := fun p _ hpq => by
    have h : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hpq
    linarith
  have hρ : (dedekindZeta_residue K)⁻¹ ≠ 0 := inv_ne_zero (dedekindZeta_residue_pos K).ne'
  have hφ : (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ) ≠ 0 := by
    exact_mod_cast (phiK_span_natCast_pos (K := K) q hq).ne'
  have hPn : ((primorialLt ((q : ℝ) + 1) : ℕ) : ℝ) ^ Fintype.card ι ≠ 0 := by
    have h : (0 : ℝ) < ((primorialLt ((q : ℝ) + 1) : ℕ) : ℝ) := by
      exact_mod_cast primorial_pos ((q : ℝ) + 1)
    positivity
  have hqn : (q : ℝ) ^ Fintype.card ι ≠ 0 := by
    have h : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    positivity
  -- the definition of `classDensity`, with instances elaborated here
  have hcd : ∀ (q' : ℕ) (c : ι → ℤ), classDensity ((q : ℝ) + 1) β q' c =
      (((q' * primorialLt ((q : ℝ) + 1) : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ u ∈ grid ι (q' * primorialLt ((q : ℝ) + 1)),
          if ∀ i, (q' : ℤ) ∣ (u i : ℤ) - c i then cram ((q : ℝ) + 1) β (fun i => (u i : ℤ))
          else 0 := by
    intro q' c
    unfold classDensity
    congr!
  -- total mass over one period `P`
  have h1 : classDensity ((q : ℝ) + 1) β 1 0 = (dedekindZeta_residue K)⁻¹ := by
    rw [classDensity_eq_residue ((q : ℝ) + 1) ha β le_rfl
      (fun p hp h1 => absurd (Nat.dvd_one.1 h1) hp.ne_one) 0, if_pos, phiK_span_one', div_one]
    rw [Nat.cast_one, Ideal.span_singleton_one, Ideal.top_mul]
    exact sup_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 (pt_mem β 0))
  have hT : ∑ u ∈ grid ι (primorialLt ((q : ℝ) + 1)), cram ((q : ℝ) + 1) β (fun i => (u i : ℤ)) =
      (dedekindZeta_residue K)⁻¹ * ((primorialLt ((q : ℝ) + 1) : ℕ) : ℝ) ^ Fintype.card ι := by
    have h0 := hcd 1 0
    rw [h1] at h0
    simp only [one_mul, Nat.cast_one, one_dvd, implies_true, ↓reduceIte] at h0
    rw [h0]
    field_simp
  -- sum over the classes, two ways
  have h2 : ∑ c ∈ grid ι q, classDensity ((q : ℝ) + 1) β q (fun i => (c i : ℤ)) =
      ((genGrid β q).card : ℝ) *
        ((dedekindZeta_residue K)⁻¹ / (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ)) := by
    rw [Finset.sum_congr rfl
      (fun c _ => classDensity_eq_residue ((q : ℝ) + 1) ha β hq hsmall (fun i => (c i : ℤ)))]
    unfold genGrid
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ c ∈ grid ι q, classDensity ((q : ℝ) + 1) β q (fun i => (c i : ℤ)) =
      (((q * primorialLt ((q : ℝ) + 1) : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
        ((q : ℝ) ^ Fintype.card ι *
          ∑ u ∈ grid ι (primorialLt ((q : ℝ) + 1)),
            cram ((q : ℝ) + 1) β (fun i => (u i : ℤ))) := by
    simp only [hcd q]
    rw [← Finset.mul_sum, Finset.sum_comm,
      ← sum_grid_mul_periodic q (primorialLt ((q : ℝ) + 1)) (primorial_pos _)
        (cram ((q : ℝ) + 1) β) (cram_periodic ((q : ℝ) + 1) β)]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    exact sum_class_ite q hq (fun i => (u i : ℤ)) _
  have h4 : ((genGrid β q).card : ℝ) *
      ((dedekindZeta_residue K)⁻¹ / (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ)) =
      (dedekindZeta_residue K)⁻¹ := by
    have hres : dedekindZeta_residue K ≠ 0 := (dedekindZeta_residue_pos K).ne'
    rw [← h2, h3, hT]
    push_cast
    rw [mul_pow]
    field_simp
  have h5 : ((genGrid β q).card : ℝ) = (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ) := by
    have h6 : ((genGrid β q).card : ℝ) * (dedekindZeta_residue K)⁻¹ =
        (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ) * (dedekindZeta_residue K)⁻¹ := by
      have h7 := h4
      rw [← mul_div_assoc, div_eq_iff hφ] at h7
      rw [h7, mul_comm]
    exact mul_right_cancel₀ hρ h6
  exact_mod_cast h5

open Classical in


theorem classDensity_eq_genGrid (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ) :
    classDensity Q β q c =
      if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
        (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ)
      else 0 := by
  rw [classDensity_eq_residue Q ha β hq hsmall c, card_genGrid ha β hq]

open Classical in

theorem mainTerm_eq_genGrid (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q)
    (S : Set (ι → ℝ)) (c : ι → ℤ) :
    mainTerm Q β S q c =
      (MeasureTheory.volume S).toReal *
        (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
          (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ)
        else 0) := by
  unfold mainTerm
  rw [classDensity_eq_genGrid Q ha β hq hsmall c]

end ManinKP.Kai
end
end

-- === M72 40: Mathproof.Manin72Full.Kai.BoxAssemblyMain ===
section
section












namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Finset MeasureTheory Module Filter Asymptotics

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


lemma rpow_bound_aux {x L₁ a b c : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hL : x ≤ 2 * L₁) (hL1 : 1 ≤ L₁) (hbig : c * 2 ^ a ≤ L₁) : c * x ^ a ≤ L₁ ^ (a + b) := by
  have hL0 : 0 < L₁ := by linarith
  have h1 : x ^ a ≤ 2 ^ a * L₁ ^ a := by
    rw [← Real.mul_rpow (by norm_num) hL0.le]
    exact Real.rpow_le_rpow hx hL ha
  have h2 : L₁ ≤ L₁ ^ b := Real.self_le_rpow_of_one_le hL1 hb
  have hLa : 0 ≤ L₁ ^ a := Real.rpow_nonneg hL0.le a
  calc c * x ^ a ≤ c * (2 ^ a * L₁ ^ a) := mul_le_mul_of_nonneg_left h1 hc
    _ = (c * 2 ^ a) * L₁ ^ a := by ring
    _ ≤ L₁ ^ b * L₁ ^ a := mul_le_mul_of_nonneg_right (hbig.trans h2) hLa
    _ = L₁ ^ (a + b) := by rw [Real.rpow_add hL0]; ring


lemma term1_arith {x A : ℝ} (d : ℕ) {Mr : ℝ} (hx : 1 ≤ x) (hM0 : 0 ≤ Mr)
    (hM : Mr ≤ 2 * x ^ (A + 1)) :
    (x / 2) ^ (-(A + (A + 1) * ((d : ℝ) + 1))) * Mr ^ (d + 1) ≤
      2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * 2 ^ (d + 1) * x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have h1 : Mr ^ (d + 1) ≤ 2 ^ (d + 1) * x ^ ((A + 1) * ((d : ℝ) + 1)) := by
    calc Mr ^ (d + 1) ≤ (2 * x ^ (A + 1)) ^ (d + 1) := pow_le_pow_left₀ hM0 hM _
      _ = 2 ^ (d + 1) * (x ^ (A + 1)) ^ (d + 1) := mul_pow _ _ _
      _ = 2 ^ (d + 1) * x ^ ((A + 1) * ((d : ℝ) + 1)) := by
          rw [Real.rpow_mul hx0.le, ← Real.rpow_natCast (x ^ (A + 1)) (d + 1)]
          push_cast
          rfl
  have h2 : (x / 2) ^ (-(A + (A + 1) * ((d : ℝ) + 1))) =
      2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * x ^ (-(A + (A + 1) * ((d : ℝ) + 1))) := by
    rw [Real.div_rpow hx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have h3 : x ^ (-(A + (A + 1) * ((d : ℝ) + 1))) * x ^ ((A + 1) * ((d : ℝ) + 1)) = x ^ (-A) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have h4 : 0 ≤ 2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * x ^ (-(A + (A + 1) * ((d : ℝ) + 1))) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hx0.le _)
  calc (x / 2) ^ (-(A + (A + 1) * ((d : ℝ) + 1))) * Mr ^ (d + 1)
      ≤ (2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * x ^ (-(A + (A + 1) * ((d : ℝ) + 1)))) *
          (2 ^ (d + 1) * x ^ ((A + 1) * ((d : ℝ) + 1))) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 h4
    _ = 2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * 2 ^ (d + 1) *
          (x ^ (-(A + (A + 1) * ((d : ℝ) + 1))) * x ^ ((A + 1) * ((d : ℝ) + 1))) := by ring
    _ = 2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * 2 ^ (d + 1) * x ^ (-A) := by rw [h3]


lemma term2_arith {x A N t Mr CL : ℝ} (n : ℕ) (hn : 1 ≤ n) (hx : 1 ≤ x)
    (hN : 0 < N) (ht : t = N / x ^ (A + 1)) (ht1 : 1 ≤ t) (hM : x ^ (A + 1) ≤ Mr)
    (hCL : 0 ≤ CL) :
    (CL * x + 1) * ((t + 1) * N ^ (n - 1) + N ^ n / Mr) ≤ 3 * (CL + 1) * N ^ n * x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hxA : 0 < x ^ (A + 1) := Real.rpow_pos_of_pos hx0 _
  have hNn : N * N ^ (n - 1) = N ^ n := by
    rw [← pow_succ']
    congr 1
    omega
  have hP0 : 0 ≤ N ^ (n - 1) := by positivity
  have hNn0 : 0 ≤ N ^ n := by positivity
  have htP : t * N ^ (n - 1) = N ^ n / x ^ (A + 1) := by
    rw [ht, div_mul_eq_mul_div, hNn]
  have h1 : (t + 1) * N ^ (n - 1) ≤ 2 * (N ^ n / x ^ (A + 1)) := by
    have hP : N ^ (n - 1) ≤ t * N ^ (n - 1) := le_mul_of_one_le_left hP0 ht1
    have e : (t + 1) * N ^ (n - 1) = t * N ^ (n - 1) + N ^ (n - 1) := by ring
    rw [e]
    linarith
  have h2 : N ^ n / Mr ≤ N ^ n / x ^ (A + 1) := div_le_div_of_nonneg_left hNn0 hxA hM
  have h3 : (t + 1) * N ^ (n - 1) + N ^ n / Mr ≤ 3 * (N ^ n / x ^ (A + 1)) := by linarith
  have h4 : CL * x + 1 ≤ (CL + 1) * x := by nlinarith
  have h5 : x / x ^ (A + 1) = x ^ (-A) := by
    rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_neg hx0.le]
    have : x ^ A ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    field_simp
  have h6 : 0 ≤ N ^ n / x ^ (A + 1) := by positivity
  calc (CL * x + 1) * ((t + 1) * N ^ (n - 1) + N ^ n / Mr)
      ≤ ((CL + 1) * x) * (3 * (N ^ n / x ^ (A + 1))) :=
        mul_le_mul h4 h3 (by
          have hMr0 : 0 < Mr := lt_of_lt_of_le hxA hM
          have ht0 : 0 ≤ t := by linarith
          positivity) (by positivity)
    _ = 3 * (CL + 1) * N ^ n * (x / x ^ (A + 1)) := by ring
    _ = 3 * (CL + 1) * N ^ n * x ^ (-A) := by rw [h5]


theorem lam_le_log_box {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (CK : ℝ) (hCK : 1 < CK)
    (hβ : NormLengthCompatible CK β) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ v ∈ (boxZ N : Finset (ι → ℤ)),
      lam β v ≤ CL * Real.log N := by
  set nK := finrank ℚ K with hnK
  set c1 := CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) with hc1def
  have ha1 : (1 : ℝ) ≤ Ideal.absNorm a := by
    have : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hc1 : 1 ≤ c1 := by
    have : (1 : ℝ) ≤ (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) :=
      Real.one_le_rpow ha1 (by positivity)
    nlinarith
  have hc10 : 0 < c1 := lt_of_lt_of_le one_pos hc1
  have hlc : 0 ≤ Real.log c1 := Real.log_nonneg hc1
  refine ⟨nK * (Real.log c1 + 1), by positivity, fun N hN v hv => ?_⟩
  have hN1 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hN
  have hN0 : 0 < N := by linarith
  have hℓ1 : 1 ≤ Real.log N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
  have hR : canNorm ((pt β v : 𝓞 K) : K) ≤ c1 * N :=
    canNorm_pt_le β CK hβ hCK N (by linarith) v hv
  have hA := absNorm_span_le' (pt β v) (c1 * N) hR
  have hpos : 0 < c1 * N := mul_pos hc10 hN0
  have h1 : lam β v ≤ Real.log ((c1 * N) ^ nK) := by
    refine (vonMangoldtA_le_log ha (pt β v)).trans ?_
    rcases (Nat.eq_zero_or_pos (Ideal.absNorm (Ideal.span {pt β v}))) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hc1 hN1))
    · exact Real.log_le_log (by exact_mod_cast h0) hA
  rw [Real.log_pow, Real.log_mul hc10.ne' hN0.ne'] at h1
  have h2 : Real.log c1 + Real.log N ≤ (Real.log c1 + 1) * Real.log N := by nlinarith
  calc lam β v ≤ nK * (Real.log c1 + Real.log N) := h1
    _ ≤ nK * ((Real.log c1 + 1) * Real.log N) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = nK * (Real.log c1 + 1) * Real.log N := by ring


theorem boxPNTError_of_cellSum (hC : CellSumError) : BoxPNTError := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A B hA hB
  classical
  set d : ℕ := nrComplexPlaces K + rank K with hd
  set A₁ : ℝ := A + (A + 1) * ((d : ℝ) + 1) with hA₁
  set B₁ : ℝ := B + (A + 2) with hB₁
  have hA₁1 : 1 < A₁ := by
    rw [hA₁]
    have : 0 ≤ (A + 1) * ((d : ℝ) + 1) := by positivity
    linarith
  have hB₁0 : 0 < B₁ := by rw [hB₁]; linarith
  obtain ⟨Cc, Xc, hcellE⟩ := hC K a ha β A₁ B₁ hA₁1 hB₁0
  obtain ⟨c₀, C₃, Cg, hc₀, hC₃, hCg, hcore⟩ := box_sum_cells_bound ha β
  obtain ⟨CL, hCL, hlam⟩ := lam_le_log_box ha β CK hCK hβ
  have hn1 : 1 ≤ Fintype.card ι := by
    rw [BoxAsm.card_eq_finrank ha β]
    exact Module.finrank_pos
  -- eventual conditions
  have hE2 : ∀ᶠ N : ℝ in atTop, Real.log N ^ (A + 1) ≤ N ^ ((1 : ℝ) / 2) := by
    have h := (isLittleO_log_rpow_rpow_atTop (A + 1) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      one_pos
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with N hN hN0
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at hN
    exact (le_abs_self _).trans hN
  have hE6 : ∀ᶠ N : ℝ in atTop,
      Real.log N ^ B ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 100)) := by
    have h0 := (isLittleO_rpow_exp_atTop (100 * B)).bound one_pos
    have htend : Tendsto (fun N : ℝ => Real.log N ^ ((1 : ℝ) / 100)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp Real.tendsto_log_atTop
    filter_upwards [htend.eventually h0, eventually_ge_atTop (1 : ℝ)] with N hN hN1
    have hℓ0 : 0 ≤ Real.log N := Real.log_nonneg hN1
    have e : (Real.log N ^ ((1 : ℝ) / 100)) ^ (100 * B) = Real.log N ^ B := by
      rw [← Real.rpow_mul hℓ0]
      congr 1
      ring
    rw [e, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hN
    exact (le_abs_self _).trans hN
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hE2.and hE6)
  set ℓ₀ : ℝ := max (max 2 (polarConst K)) (max (2 * 2 ^ B) (2 * (2 * 2 ^ (A + 1)))) with hℓ₀
  set w₀ : ℝ := max (max Xc 1) (2 / C₃) with hw₀
  refine ⟨c₀ * |Cc| * 2 ^ A₁ * 2 ^ (d + 1) + Cg * (3 * (CL + 1)),
    max N₁ (max (Real.exp ℓ₀) (w₀ ^ 2)), ?_⟩
  intro N hN Q hQ1 hQ2 S hS hSN q hq hqB c
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNexp : Real.exp ℓ₀ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNw : w₀ ^ 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hlogs, hexp⟩ := hN₁ N hN1'
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hNexp
  have hℓ₀2 : 2 ≤ ℓ₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hℓ₀le : ℓ₀ ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hNexp
  have hℓ2 : 2 ≤ Real.log N := hℓ₀2.trans hℓ₀le
  have hℓpc : polarConst K ≤ Real.log N :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hℓ₀le
  have hℓB : 2 * 2 ^ B ≤ Real.log N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ₀le
  have hℓA : 2 * (2 * 2 ^ (A + 1)) ≤ Real.log N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hℓ₀le
  have hℓ1 : 1 ≤ Real.log N := by linarith
  have hℓ0 : 0 < Real.log N := by linarith
  have hw0 : 1 ≤ w₀ := (le_max_right _ _).trans (le_max_left _ _)
  -- the square root of `N`
  have hrNsq : N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) = N := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have hrN0 : 0 < N ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
  have hw_le : w₀ ≤ N ^ ((1 : ℝ) / 2) := by
    by_contra h
    have h' : N ^ ((1 : ℝ) / 2) < w₀ := not_le.1 h
    have h3 := mul_lt_mul'' h' h' hrN0.le hrN0.le
    rw [hrNsq] at h3
    have h4 : w₀ ^ 2 = w₀ * w₀ := sq w₀
    linarith
  have hXc : Xc ≤ N ^ ((1 : ℝ) / 2) := ((le_max_left _ _).trans (le_max_left _ _)).trans hw_le
  have hrN1 : 1 ≤ N ^ ((1 : ℝ) / 2) := hw0.trans hw_le
  have hC₃r : 2 / C₃ ≤ N ^ ((1 : ℝ) / 2) := (le_max_right _ _).trans hw_le
  have hN1 : 1 ≤ N := by
    calc (1 : ℝ) ≤ N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) :=
          one_le_mul_of_one_le_of_one_le hrN1 hrN1
      _ = N := hrNsq
  -- `M`
  have hΛℓ : Real.log N ≤ Real.log N ^ (A + 1) :=
    Real.self_le_rpow_of_one_le hℓ1 (by linarith)
  have hΛ1 : 1 ≤ Real.log N ^ (A + 1) := hℓ1.trans hΛℓ
  have hΛ0 : 0 < Real.log N ^ (A + 1) := by linarith
  set M : ℕ := ⌈Real.log N ^ (A + 1)⌉₊ with hM
  have hMge : Real.log N ^ (A + 1) ≤ (M : ℝ) := Nat.le_ceil _
  have hMle : (M : ℝ) ≤ 2 * Real.log N ^ (A + 1) := by
    have := (Nat.ceil_lt_add_one hΛ0.le).le
    linarith
  have hMpc : polarConst K ≤ (M : ℝ) := hℓpc.trans (hΛℓ.trans hMge)
  have hMr1 : (1 : ℝ) ≤ (M : ℝ) := hΛ1.trans hMge
  have hM1 : 1 ≤ M := by exact_mod_cast hMr1
  have hMr0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hMC : (M : ℝ) ≤ C₃ * N := by
    have h1 : 2 ≤ C₃ * N ^ ((1 : ℝ) / 2) := by
      rw [div_le_iff₀ hC₃] at hC₃r
      linarith
    calc (M : ℝ) ≤ 2 * N ^ ((1 : ℝ) / 2) := by linarith
      _ ≤ C₃ * N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h1 hrN0.le
      _ = C₃ * N := by rw [mul_assoc, hrNsq]
  -- `t`
  set t : ℝ := N / Real.log N ^ (A + 1) with ht
  have htN : t ≤ N := div_le_self hNpos.le hΛ1
  have htr : N ^ ((1 : ℝ) / 2) ≤ t := by
    rw [ht, le_div_iff₀ hΛ0]
    calc N ^ ((1 : ℝ) / 2) * Real.log N ^ (A + 1) ≤ N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hlogs hrN0.le
      _ = N := hrNsq
  have ht1 : 1 ≤ t := hrN1.trans htr
  have hnK : finrank ℚ K ≠ 0 := (Module.finrank_pos).ne'
  have hY₀t : t ≤ t ^ finrank ℚ K := le_self_pow₀ ht1 hnK
  have hY₀r : N ^ ((1 : ℝ) / 2) ≤ t ^ finrank ℚ K := htr.trans hY₀t
  have hY₀pos : 0 < t ^ finrank ℚ K := by linarith
  -- `L` and `E`
  have hE0 : 0 ≤ |Cc| * (Real.log N / 2) ^ (-A₁) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hLam : ∀ v ∈ boxPts N S q c, lam β v ≤ CL * Real.log N := by
    intro v hv
    have hv' : v ∈ (boxZ N : Finset (ι → ℤ)) := by
      unfold boxPts at hv
      exact (Finset.mem_filter.1 hv).1
    exact hlam N (le_trans (Real.exp_le_exp.2 (by linarith)) hNexp) v hv'
  -- the cells
  have hcells : ∀ (j : ℕ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
      (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ)
      (s : Finset (ι → ℤ)),
      (∀ v : ι → ℤ, v ∈ s ↔
        coordMap β (fun i => (v i : ℝ)) ∈ polarCell K M (winY (t ^ finrank ℚ K) M j)
            (winY (t ^ finrank ℚ K) M (j + 1)) sg κ m ∧ ∀ i, (q : ℤ) ∣ v i - c i) →
      |∑ v ∈ s, lam β v - genDensity β q c * volume.real (coordMap β ⁻¹'
          polarCell K M (winY (t ^ finrank ℚ K) M j) (winY (t ^ finrank ℚ K) M (j + 1))
            sg κ m)| ≤ |Cc| * (Real.log N / 2) ^ (-A₁) * winY (t ^ finrank ℚ K) M j := by
    intro j sg κ m s hs
    have hY₁0 : t ^ finrank ℚ K ≤ winY (t ^ finrank ℚ K) M j := le_winY hY₀pos M j
    have hY₁pos : 0 < winY (t ^ finrank ℚ K) M j := by linarith
    have hlogY : Real.log N / 2 ≤ Real.log (winY (t ^ finrank ℚ K) M j) := by
      have h1 : Real.log (N ^ ((1 : ℝ) / 2)) = (1 / 2) * Real.log N := Real.log_rpow hNpos _
      have h2 : Real.log (N ^ ((1 : ℝ) / 2)) ≤ Real.log (winY (t ^ finrank ℚ K) M j) :=
        Real.log_le_log hrN0 (hY₀r.trans hY₁0)
      linarith
    have hL₁1 : 1 ≤ Real.log (winY (t ^ finrank ℚ K) M j) := by linarith
    have hq' : (q : ℝ) ≤ Real.log (winY (t ^ finrank ℚ K) M j) ^ B₁ := by
      have h := rpow_bound_aux (x := Real.log N)
        (L₁ := Real.log (winY (t ^ finrank ℚ K) M j)) (a := B) (b := A + 2) (c := 1) hB.le
        (by linarith) zero_le_one hℓ0.le (by linarith) hL₁1 (by rw [one_mul]; linarith)
      rw [one_mul] at h
      exact hqB.trans h
    have hM' : (M : ℝ) ≤ Real.log (winY (t ^ finrank ℚ K) M j) ^ B₁ := by
      have h := rpow_bound_aux (x := Real.log N)
        (L₁ := Real.log (winY (t ^ finrank ℚ K) M j)) (a := A + 1) (b := B + 1) (c := 2)
        (by linarith) (by linarith) (by norm_num) hℓ0.le (by linarith) hL₁1 (by linarith)
      have e : A + 1 + (B + 1) = B₁ := by rw [hB₁]; ring
      rw [e] at h
      exact hMle.trans h
    have hY₂ : winY (t ^ finrank ℚ K) M (j + 1) =
        (1 + 1 / (M : ℝ)) * winY (t ^ finrank ℚ K) M j := winY_succ _ M j
    have hMinv : 1 / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMr0]; exact hMr1
    have hMinv0 : 0 ≤ 1 / (M : ℝ) := by positivity
    have h12 : winY (t ^ finrank ℚ K) M j ≤ winY (t ^ finrank ℚ K) M (j + 1) := by
      rw [hY₂]; linarith [mul_nonneg hMinv0 hY₁pos.le]
    have h22 : winY (t ^ finrank ℚ K) M (j + 1) ≤ 2 * winY (t ^ finrank ℚ K) M j := by
      rw [hY₂]; linarith [mul_le_mul_of_nonneg_right hMinv hY₁pos.le]
    have hmain := hcellE (winY (t ^ finrank ℚ K) M j) (hXc.trans (hY₀r.trans hY₁0)) q hq hq' M
      hM1 hM' (winY (t ^ finrank ℚ K) M (j + 1)) h12 h22 c sg κ m s hs
    refine hmain.trans ?_
    have hpow : Real.log (winY (t ^ finrank ℚ K) M j) ^ (-A₁) ≤ (Real.log N / 2) ^ (-A₁) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) hlogY (by linarith))
    have hpow0 : 0 ≤ Real.log (winY (t ^ finrank ℚ K) M j) ^ (-A₁) :=
      Real.rpow_nonneg (by linarith) _
    calc Cc * winY (t ^ finrank ℚ K) M j * Real.log (winY (t ^ finrank ℚ K) M j) ^ (-A₁)
        ≤ |Cc| * winY (t ^ finrank ℚ K) M j *
            Real.log (winY (t ^ finrank ℚ K) M j) ^ (-A₁) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self Cc) hY₁pos.le) hpow0
      _ ≤ |Cc| * winY (t ^ finrank ℚ K) M j * (Real.log N / 2) ^ (-A₁) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) hY₁pos.le)
      _ = |Cc| * (Real.log N / 2) ^ (-A₁) * winY (t ^ finrank ℚ K) M j := by ring
  have hcoreN := hcore N hN1 M hMpc hMC t ht1 htN S hS hSN q hq c
    (|Cc| * (Real.log N / 2) ^ (-A₁)) (CL * Real.log N) hE0 (mul_nonneg hCL hℓ0.le) hLam hcells
  -- the main term
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q := by
    intro p hp hpq
    have h1 : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hpq
    exact lt_of_le_of_lt (h1.trans (hqB.trans hexp)) hQ1
  have hmt : mainTerm Q β S q c = genDensity β q c * volume.real S := by
    rw [mainTerm_eq_genGrid Q ha β hq hsmall S c, mul_comm]
    rfl
  rw [hmt]
  refine hcoreN.trans ?_
  -- final arithmetic
  have hT1 := term1_arith (x := Real.log N) (A := A) d (Mr := (M : ℝ)) hℓ1 (Nat.cast_nonneg M)
    hMle
  have hT2 := term2_arith (x := Real.log N) (A := A) (N := N) (t := t) (Mr := (M : ℝ))
    (CL := CL) (Fintype.card ι) hn1 hℓ1 hNpos ht ht1 hMge hCL
  have hNn0 : 0 ≤ N ^ Fintype.card ι := by positivity
  have hcC : 0 ≤ c₀ * |Cc| := mul_nonneg hc₀.le (abs_nonneg _)
  calc c₀ * (|Cc| * (Real.log N / 2) ^ (-A₁)) * (M : ℝ) ^ (d + 1) * N ^ Fintype.card ι +
        Cg * (CL * Real.log N + 1) *
          ((t + 1) * N ^ (Fintype.card ι - 1) + N ^ Fintype.card ι / M)
      ≤ c₀ * |Cc| * (2 ^ A₁ * 2 ^ (d + 1) * Real.log N ^ (-A)) * N ^ Fintype.card ι +
          Cg * (3 * (CL + 1) * N ^ Fintype.card ι * Real.log N ^ (-A)) := by
        refine add_le_add ?_ ?_
        · have e : c₀ * (|Cc| * (Real.log N / 2) ^ (-A₁)) * (M : ℝ) ^ (d + 1) *
              N ^ Fintype.card ι =
              c₀ * |Cc| * ((Real.log N / 2) ^ (-A₁) * (M : ℝ) ^ (d + 1)) *
                N ^ Fintype.card ι := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT1 hcC) hNn0
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hT2 hCg
    _ = (c₀ * |Cc| * 2 ^ A₁ * 2 ^ (d + 1) + Cg * (3 * (CL + 1))) * N ^ Fintype.card ι *
          Real.log N ^ (-A) := by ring

end ManinKP.Kai
end
end

-- === M72 41: Mathproof.Manin72Full.Kai.BoxGlueCell ===
section
section













namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace MeasureTheory AddCircle

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma qPeriodic_classInd (q : ℕ) (c : ι → ℤ) : QPeriodic q (classInd q c) := by
  intro v w
  unfold classInd
  refine if_congr (forall_congr' fun i => ?_) rfl rfl
  have h : (v + (q : ℤ) • w) i - c i = (v i - c i) + (q : ℤ) * w i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h]
  exact dvd_add_left (dvd_mul_right _ _)

lemma norm_classInd_le (q : ℕ) (c : ι → ℤ) (v : ι → ℤ) : ‖classInd q c v‖ ≤ 1 := by
  unfold classInd
  split_ifs <;> simp


lemma InfType.isNormType_unique {T : InfType K} {t t' : ℝ} (h : T.IsNormType t)
    (h' : T.IsNormType t') : t = t' := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have h1 := (h w).1
  have h2 := (h' w).1
  have hm : (mult w : ℝ) ≠ 0 := by exact_mod_cast (mult_pos (w := w)).ne'
  rw [h1] at h2
  exact mul_right_cancel₀ hm h2


theorem InfType.eval_eq_one_of_isNormType_zero {T : InfType K} (hT : T.IsNormType 0) (x : K)
    (hx : x ≠ 0) : T.eval x = 1 := by
  unfold InfType.eval
  refine Finset.prod_eq_one fun w _ => ?_
  obtain ⟨ht, hre, hcx⟩ := hT w
  have h0 : w.embedding x ≠ 0 := (map_ne_zero _).2 hx
  have ht0 : T.t w = 0 := by rw [ht, zero_mul]
  have e2 : Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) = 1 := by
    rw [ht0, zero_mul]; simp
  rw [e2, mul_one]
  rcases NumberField.InfinitePlace.isReal_or_isComplex w with hw | hw
  · obtain ⟨m, hm⟩ := hre hw
    have hconj : (starRingEnd ℂ) (w.embedding x) = w.embedding x := by
      rw [← NumberField.ComplexEmbedding.conjugate_coe_eq,
        NumberField.ComplexEmbedding.isReal_iff.1 (NumberField.InfinitePlace.isReal_iff.1 hw)]
    have hzz : w.embedding x * w.embedding x = ((‖w.embedding x‖ : ℝ) : ℂ) ^ 2 := by
      have h := Complex.mul_conj (w.embedding x)
      rw [hconj, Complex.normSq_eq_norm_sq] at h
      rw [h]; push_cast; ring
    have hn0 : ((‖w.embedding x‖ : ℝ) : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.2 h0)
    have hz : (w.embedding x / ((‖w.embedding x‖ : ℝ) : ℂ)) ^ (2 : ℤ) = 1 := by
      rw [zpow_ofNat, div_pow, sq (w.embedding x), hzz, div_self hn0]
    rw [hm, ← two_mul, zpow_mul, hz, one_zpow]
  · rw [hcx hw, zpow_zero]

theorem heckeMain_of_isNormType_zero {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (Φ : (ι → ℤ) → ℂ) {T : InfType K} (hT : T.IsNormType 0) (X : ℝ) :
    heckeMain β q Φ T X = genAvg β q Φ * (X : ℂ) / (classNumber K : ℂ) := by
  have hex : ∃ t : ℝ, T.IsNormType t := ⟨0, hT⟩
  have hc : hex.choose = 0 := InfType.isNormType_unique hex.choose_spec hT
  unfold heckeMain
  rw [dif_pos hex, hc]
  simp

theorem heckeMain_of_not_normType_box {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (Φ : (ι → ℤ) → ℂ) {T : InfType K} (hT : ¬ ∃ t : ℝ, T.IsNormType t) (X : ℝ) :
    heckeMain β q Φ T X = 0 := by
  unfold heckeMain
  rw [dif_neg hT]

lemma InfType.lin_zero_isNormType {d : ℕ} (T : Fin d → InfType K) :
    (InfType.lin T 0).IsNormType 0 := by
  intro w
  refine ⟨?_, fun _ => ?_, fun _ => ?_⟩
  · show ∑ j, (((0 : Fin d → ℤ) j : ℤ) : ℝ) * (T j).t w = 0 * (mult w : ℝ)
    simp
  · show Even (∑ j, (0 : Fin d → ℤ) j * (T j).k w)
    simp
  · show ∑ j, (0 : Fin d → ℤ) j * (T j).k w = 0
    simp

lemma BoxGlue.sum_diag_const (N : ℕ) (z : ℂ) :
    ∑ p ∈ Finset.range N ×ˢ Finset.range N, (if ((p.1 : ℤ) - p.2 = 0) then z else 0) =
      N * z := by
  rw [Finset.sum_product]
  have h : ∀ i ∈ Finset.range N,
      ∑ k ∈ Finset.range N, (if ((i : ℤ) - k = 0) then z else 0) = z := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      rw [if_neg]
      intro h
      exact hk (by omega)
    · intro h
      exact absurd hi h
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

open Classical in


noncomputable def cellMain {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ)
    (R : Finset (𝓞 K)ˣ) (X : ℝ) : ℝ :=
  (R.card : ℝ) *
    (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then 1 else 0) /
    ((genGrid β q).card : ℝ) * X / (classNumber K : ℝ)

lemma cellMain_nonneg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ)
    (R : Finset (𝓞 K)ˣ) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ cellMain β q c R X := by
  unfold cellMain
  have h : (0 : ℝ) ≤
      (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  positivity

open Classical in


theorem sum_cellCoeff_heckeMain {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (c : ι → ℤ) (R : Finset (𝓞 K)ˣ) {d : ℕ} (T : Fin d → InfType K)
    (hind : ∀ m : Fin d → ℤ, (∃ t : ℝ, (InfType.lin T m).IsNormType t) → m = 0)
    {N : ℕ} (hN : 0 < N) (S : Fin d → Set UnitAddCircle) (X : ℝ) :
    ∑ f ∈ cellIdx d N, cellCoeff N S f *
        heckeMain β q (unitAvg β R (classInd q c) (InfType.lin T (cellFreq f)))
          (InfType.lin T (cellFreq f)) X =
      (((∏ j, (haarAddCircle : Measure UnitAddCircle).real (S j)) * cellMain β q c R X : ℝ) : ℂ) := by
  have hM : (R.card : ℂ) *
        (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then 1 else 0) /
        ((genGrid β q).card : ℂ) * (X : ℂ) / (classNumber K : ℂ) =
      ((cellMain β q c R X : ℝ) : ℂ) := by
    unfold cellMain
    split_ifs <;> push_cast <;> ring
  have hterm : ∀ f ∈ cellIdx d N, cellCoeff N S f *
        heckeMain β q (unitAvg β R (classInd q c) (InfType.lin T (cellFreq f)))
          (InfType.lin T (cellFreq f)) X =
      (∏ j, (if (((f j).1 : ℤ) - (f j).2 = 0) then fejerCoeff N (S j) 0 else 0)) *
        ((cellMain β q c R X : ℝ) : ℂ) := by
    intro f _
    by_cases hf : cellFreq f = 0
    · have hall : ∀ j, ((f j).1 : ℤ) - (f j).2 = 0 := fun j => congrFun hf j
      have hnt : (InfType.lin T (cellFreq f)).IsNormType 0 := by
        rw [hf]; exact InfType.lin_zero_isNormType T
      have hev : ∑ η ∈ R, (InfType.lin T (cellFreq f)).eval ((η : 𝓞 K) : K) = (R.card : ℂ) := by
        rw [Finset.sum_congr rfl fun η _ =>
          InfType.eval_eq_one_of_isNormType_zero hnt _ (BoxFourier.unit_coe_ne_zero η)]
        simp
      have hc : cellCoeff N S f =
          ∏ j, (if (((f j).1 : ℤ) - (f j).2 = 0) then fejerCoeff N (S j) 0 else 0) := by
        unfold cellCoeff
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [if_pos (hall j)]
        exact congrArg _ (congrFun hf j)
      rw [heckeMain_of_isNormType_zero β q _ hnt X, genAvg_unitAvg_classInd β hq c R, hev, hc,
        ← hM]
    · have hno : ¬ ∃ t : ℝ, (InfType.lin T (cellFreq f)).IsNormType t := fun h => hf (hind _ h)
      obtain ⟨j, hj⟩ : ∃ j, ¬ (((f j).1 : ℤ) - (f j).2 = 0) := by
        by_contra hcon
        push_neg at hcon
        exact hf (funext hcon)
      rw [heckeMain_of_not_normType_box β q _ hno X, mul_zero,
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  unfold cellIdx
  rw [← Finset.prod_univ_sum
    (f := fun (j : Fin d) (p : ℕ × ℕ) =>
      if ((p.1 : ℤ) - p.2 = 0) then fejerCoeff N (S j) 0 else 0),
    Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [BoxGlue.sum_diag_const, fejerCoeff_zero, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]

open Classical in


theorem smooth_cell_sum (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ (c : ι → ℤ) (d : ℕ) (T : Fin d → InfType K),
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (T j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ m : Fin d → ℤ, (∃ t : ℝ, (InfType.lin T m).IsNormType t) → m = 0) →
      ∀ N : ℕ, 0 < N → (N : ℝ) * ∑ j, (T j).size ≤ Real.log X ^ B →
      ∀ P : Finset (𝓞 K),
        (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) →
        (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
          ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) →
      ∀ S : Fin d → Set UnitAddCircle,
        |∑ x ∈ P, vonMangoldtA a x *
            ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
              ∏ j, fejerSmooth N (S j) ((T j).angle (x : K))) -
          (∏ j, (haarAddCircle : Measure UnitAddCircle).real (S j)) * cellMain β q c R X| ≤
          C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := smooth_cell_heckeSum_error hH K a ha β A B hA hB
  refine ⟨C, X₀, hC, fun X hX q hq hqB H R hR hHq c d T hT hind N hN hNs P hP1 hP2 S => ?_⟩
  have hΦ : QPeriodic q (classInd q c) := qPeriodic_classInd q c
  have hb := h X hX q hq hqB H R hR hHq (classInd q c) hΦ (norm_classInd_le q c) d T hT N S hNs
  have hF : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 →
      (fun x : 𝓞 K => resPart β (classInd q c) x *
        ∏ j, (fejerSmooth N (S j) ((T j).angle (x : K)) : ℂ)) ((h : 𝓞 K) * y) =
      (fun x : 𝓞 K => resPart β (classInd q c) x *
        ∏ j, (fejerSmooth N (S j) ((T j).angle (x : K)) : ℂ)) y := by
    intro h hh y hy hy0
    obtain ⟨y', hy'⟩ := hHq h hh
    have e1 : (h : 𝓞 K) * y = y + (q : ℤ) • (y' * y) := by
      rw [hy', add_mul, one_mul, smul_mul_assoc]
    have e2 : ((((h : 𝓞 K) * y : 𝓞 K)) : K) = ((h : 𝓞 K) : K) * (y : K) := map_mul _ _ _
    have e3 : ∀ j, (T j).angle ((((h : 𝓞 K) * y : 𝓞 K)) : K) = (T j).angle (y : K) := fun j => by
      unfold InfType.angle
      rw [e2, (T j).eval_mul _ _ (BoxFourier.unit_coe_ne_zero h)
        (RingOfIntegers.coe_ne_zero_iff.2 hy0), hT j h hh, one_mul]
    have e4 : resPart β (classInd q c) ((h : 𝓞 K) * y) = resPart β (classInd q c) y := by
      rw [e1, BoxFourier.resPart_add_zsmul β hΦ hy (a.mul_mem_left _ hy)]
    show resPart β (classInd q c) ((h : 𝓞 K) * y) *
        ∏ j, (fejerSmooth N (S j) ((T j).angle ((((h : 𝓞 K) * y : 𝓞 K)) : K)) : ℂ) =
      resPart β (classInd q c) y * ∏ j, (fejerSmooth N (S j) ((T j).angle (y : K)) : ℂ)
    rw [e4]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [e3 j])
  have h1 : ∑ x ∈ P, (vonMangoldtA a x : ℂ) * (resPart β (classInd q c) x *
        ∏ j, (fejerSmooth N (S j) ((T j).angle (x : K)) : ℂ)) =
      ((∑ x ∈ P, vonMangoldtA a x *
            ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
              ∏ j, fejerSmooth N (S j) ((T j).angle (x : K))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [classInd_resPart β q c (hP1 x hx).1]
    split_ifs <;> simp
  rw [← sum_fundamental_eq_orbit ha hR X P hP1 hP2 _ hF, h1,
    sum_cellCoeff_heckeMain β hq c R T hind hN S X, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hb
  exact hb




def ChordNbhd (δ : ℝ) (S S' : Set UnitAddCircle) : Prop :=
  ∀ θ ∈ S, ∀ u : UnitAddCircle, ‖(fourier 1 (θ - u) : ℂ) - 1‖ < δ → u ∈ S'

lemma chordNbhd_univ (δ : ℝ) (S : Set UnitAddCircle) : ChordNbhd δ S Set.univ :=
  fun _ _ _ _ => Set.mem_univ _

lemma prod_fejerSmooth_ge {d : ℕ} {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hε : 4 / ((N : ℝ) * δ ^ 2) ≤ 1) {S S' : Fin d → Set UnitAddCircle}
    (hS' : ∀ j, MeasurableSet (S' j)) (hnb : ∀ j, ChordNbhd δ (S j) (S' j))
    (θ : Fin d → UnitAddCircle) (hθ : ∀ j, θ j ∈ S j) :
    (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d ≤ ∏ j, fejerSmooth N (S' j) (θ j) := by
  have h0 : (0 : ℝ) ≤ 1 - 4 / ((N : ℝ) * δ ^ 2) := by linarith
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin d)))
    (f := fun _ => 1 - 4 / ((N : ℝ) * δ ^ 2)) (g := fun j => fejerSmooth N (S' j) (θ j))
    (fun _ _ => h0)
    (fun j _ => one_sub_le_fejerSmooth N hN (hS' j) (θ j) hδ (hnb j (θ j) (hθ j)))
  simpa using h

lemma prod_fejerSmooth_le_one {d : ℕ} {N : ℕ} (hN : 0 < N) (S : Fin d → Set UnitAddCircle)
    (θ : Fin d → UnitAddCircle) : ∏ j, fejerSmooth N (S j) (θ j) ≤ 1 :=
  (Finset.prod_le_prod (fun j _ => fejerSmooth_nonneg N (S j) (θ j))
    (fun j _ => fejerSmooth_le_one N hN (S j) (θ j))).trans (le_of_eq Finset.prod_const_one)

lemma prod_fejerSmooth_nonneg {d : ℕ} (N : ℕ) (S : Fin d → Set UnitAddCircle)
    (θ : Fin d → UnitAddCircle) : 0 ≤ ∏ j, fejerSmooth N (S j) (θ j) :=
  Finset.prod_nonneg fun j _ => fejerSmooth_nonneg N (S j) (θ j)

lemma prod_fejerSmooth_le {d : ℕ} {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    {S S' : Fin d → Set UnitAddCircle}
    (hS : ∀ j, MeasurableSet (S j)) (hnb : ∀ j, ChordNbhd δ (S j) (S' j))
    (θ : Fin d → UnitAddCircle) (hθ : ¬ ∀ j, θ j ∈ S' j) :
    ∏ j, fejerSmooth N (S j) (θ j) ≤ 4 / ((N : ℝ) * δ ^ 2) := by
  classical
  push_neg at hθ
  obtain ⟨j0, hj0⟩ := hθ
  have hfar : ∀ u ∈ S j0, δ ≤ ‖(fourier 1 (θ j0 - u) : ℂ) - 1‖ := by
    intro u hu
    by_contra hlt
    push_neg at hlt
    refine hj0 (hnb j0 u hu (θ j0) ?_)
    rw [norm_fourier_sub_one, norm_sub_rev, ← norm_fourier_sub_one]
    exact hlt
  have h1 : fejerSmooth N (S j0) (θ j0) ≤ 4 / ((N : ℝ) * δ ^ 2) :=
    fejerSmooth_le_of_far N hN (hS j0) (θ j0) hδ hfar
  have h2 : ∏ j ∈ (Finset.univ : Finset (Fin d)).erase j0, fejerSmooth N (S j) (θ j) ≤ 1 :=
    (Finset.prod_le_prod (fun j _ => fejerSmooth_nonneg N (S j) (θ j))
      (fun j _ => fejerSmooth_le_one N hN (S j) (θ j))).trans (le_of_eq Finset.prod_const_one)
  have h3 : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin d)).erase j0, fejerSmooth N (S j) (θ j) :=
    Finset.prod_nonneg fun j _ => fejerSmooth_nonneg N (S j) (θ j)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => fejerSmooth N (S j) (θ j))
    (Finset.mem_univ j0)]
  calc fejerSmooth N (S j0) (θ j0) *
        ∏ j ∈ (Finset.univ : Finset (Fin d)).erase j0, fejerSmooth N (S j) (θ j)
      ≤ 4 / ((N : ℝ) * δ ^ 2) * 1 :=
        mul_le_mul h1 h2 h3 (le_trans (fejerSmooth_nonneg N (S j0) (θ j0)) h1)
    _ = 4 / ((N : ℝ) * δ ^ 2) := mul_one _

open Classical in

lemma sum_sharp_le_smooth {α : Type*} (P : Finset α) (W : α → ℝ) (hW : ∀ x ∈ P, 0 ≤ W x)
    {d : ℕ} (θ : α → Fin d → UnitAddCircle) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hε : 4 / ((N : ℝ) * δ ^ 2) ≤ 1) {S S' : Fin d → Set UnitAddCircle}
    (hS' : ∀ j, MeasurableSet (S' j)) (hnb : ∀ j, ChordNbhd δ (S j) (S' j)) :
    (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d *
        ∑ x ∈ P, W x * (if ∀ j, θ x j ∈ S j then 1 else 0) ≤
      ∑ x ∈ P, W x * ∏ j, fejerSmooth N (S' j) (θ x j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  by_cases h : ∀ j, θ x j ∈ S j
  · rw [if_pos h, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (prod_fejerSmooth_ge hN hδ hε hS' hnb (θ x) h) (hW x hx)
  · rw [if_neg h, mul_zero, mul_zero]
    exact mul_nonneg (hW x hx) (prod_fejerSmooth_nonneg N S' (θ x))

open Classical in

lemma sum_smooth_le_sharp {α : Type*} (P : Finset α) (W : α → ℝ) (hW : ∀ x ∈ P, 0 ≤ W x)
    {d : ℕ} (θ : α → Fin d → UnitAddCircle) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    {S S' : Fin d → Set UnitAddCircle}
    (hS : ∀ j, MeasurableSet (S j)) (hnb : ∀ j, ChordNbhd δ (S j) (S' j)) :
    ∑ x ∈ P, W x * ∏ j, fejerSmooth N (S j) (θ x j) ≤
      ∑ x ∈ P, W x * (if ∀ j, θ x j ∈ S' j then 1 else 0) +
        4 / ((N : ℝ) * δ ^ 2) * ∑ x ∈ P, W x := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have hε0 : 0 ≤ 4 / ((N : ℝ) * δ ^ 2) := by positivity
  by_cases h : ∀ j, θ x j ∈ S' j
  · rw [if_pos h, mul_one]
    have h1 := mul_le_mul_of_nonneg_left (prod_fejerSmooth_le_one hN S (θ x)) (hW x hx)
    have h2 := mul_nonneg hε0 (hW x hx)
    linarith
  · rw [if_neg h, mul_zero, zero_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (prod_fejerSmooth_le hN hδ hS hnb (θ x) h) (hW x hx)

open Classical in







theorem sharp_cell_sum (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ (c : ι → ℤ) (d : ℕ) (T : Fin d → InfType K),
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (T j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ m : Fin d → ℤ, (∃ t : ℝ, (InfType.lin T m).IsNormType t) → m = 0) →
      ∀ N : ℕ, 0 < N → (N : ℝ) * ∑ j, (T j).size ≤ Real.log X ^ B →
      ∀ P : Finset (𝓞 K),
        (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) →
        (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
          ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) →
      ∀ (δ : ℝ), 0 < δ → 4 / ((N : ℝ) * δ ^ 2) ≤ 1 →
      ∀ (Sm S Sp : Fin d → Set UnitAddCircle),
        (∀ j, MeasurableSet (Sm j)) → (∀ j, MeasurableSet (Sp j)) →
        (∀ j, ChordNbhd δ (Sm j) (S j)) → (∀ j, ChordNbhd δ (S j) (Sp j)) →
        (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d *
            ∑ x ∈ P, vonMangoldtA a x *
              (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
              (if ∀ j, (T j).angle (x : K) ∈ S j then 1 else 0) ≤
          (∏ j, (haarAddCircle : Measure UnitAddCircle).real (Sp j)) * cellMain β q c R X +
            C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) ∧
        (∏ j, (haarAddCircle : Measure UnitAddCircle).real (Sm j)) * cellMain β q c R X -
            C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) ≤
          ∑ x ∈ P, vonMangoldtA a x *
              (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
              (if ∀ j, (T j).angle (x : K) ∈ S j then 1 else 0) +
            4 / ((N : ℝ) * δ ^ 2) * ∑ x ∈ P, vonMangoldtA a x *
              (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) ∧
        (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d *
            ∑ x ∈ P, vonMangoldtA a x *
              (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) ≤
          cellMain β q c R X + C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := smooth_cell_sum hH K a ha β A B hA hB
  refine ⟨C, X₀, hC, fun X hX q hq hqB H R hR hHq c d T hT hind N hN hNs P hP1 hP2 δ hδ hε
    Sm S Sp hSm hSp hnbm hnbp => ?_⟩
  have hsm := fun S' => h X hX q hq hqB H R hR hHq c d T hT hind N hN hNs P hP1 hP2 S'
  have hW : ∀ x ∈ P, 0 ≤ vonMangoldtA a x *
      (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then (1 : ℝ) else 0) := fun x _ => by
    have := vonMangoldtA_nonneg a x
    split_ifs <;> simp [this]
  have hre : ∀ S' : Fin d → Set UnitAddCircle,
      ∑ x ∈ P, vonMangoldtA a x *
          ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
            ∏ j, fejerSmooth N (S' j) ((T j).angle (x : K))) =
      ∑ x ∈ P, vonMangoldtA a x *
          (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
          ∏ j, fejerSmooth N (S' j) ((T j).angle (x : K)) :=
    fun S' => Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  have hU := sum_sharp_le_smooth P _ hW (fun x j => (T j).angle (x : K)) hN hδ hε hSp hnbp
  have hL := sum_smooth_le_sharp P _ hW (fun x j => (T j).angle (x : K)) hN hδ hSm hnbm
  have hT' := sum_sharp_le_smooth P _ hW (fun x j => (T j).angle (x : K)) hN hδ hε
    (S := fun _ => Set.univ) (S' := fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    (fun _ => chordNbhd_univ δ _)
  have hp := abs_le.1 (hsm Sp)
  have hm := abs_le.1 (hsm Sm)
  have hu := abs_le.1 (hsm fun _ => Set.univ)
  rw [hre] at hp hm hu
  have huniv : (∏ _j : Fin d, (haarAddCircle : Measure UnitAddCircle).real Set.univ) = 1 := by
    simp
  rw [huniv, one_mul] at hu
  have hT'' : (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d *
      ∑ x ∈ P, vonMangoldtA a x *
        (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) ≤
      ∑ x ∈ P, vonMangoldtA a x *
          (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
          ∏ j : Fin d, fejerSmooth N (Set.univ) ((T j).angle (x : K)) := by
    refine le_trans (le_of_eq ?_) hT'
    congr 1
    exact Finset.sum_congr rfl fun x _ => by simp
  refine ⟨?_, ?_, ?_⟩
  · linarith [hp.2]
  · linarith [hm.1]
  · linarith [hu.2]

end ManinKP.Kai
end
end

-- === M72 42: Mathproof.Manin72Full.Kai.BoxGlueSigned ===
section
section













namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace MeasureTheory AddCircle

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in


theorem detector_cell_sum (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ (c : ι → ℤ) (κ : Type) (s s0 : Finset κ) (Tf : κ → InfType K) (cf : κ → ℂ),
        s0 ⊆ s →
        (∀ k ∈ s, (Tf k).size ≤ Real.log X ^ B) →
        (∀ k ∈ s, ∀ h : (𝓞 K)ˣ, h ∈ H → (Tf k).eval ((h : 𝓞 K) : K) = 1) →
        (∀ k ∈ s0, (Tf k).IsNormType 0) →
        (∀ k ∈ s, k ∉ s0 → ¬ ∃ t : ℝ, (Tf k).IsNormType t) →
      ∀ P : Finset (𝓞 K),
        (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) →
        (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
          ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) →
      ∀ g : 𝓞 K → ℝ,
        (∀ x : 𝓞 K, x ≠ 0 → (g x : ℂ) = ∑ k ∈ s, cf k * (Tf k).eval (x : K)) →
        |∑ x ∈ P, vonMangoldtA a x *
            ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) * g x) -
          (∑ k ∈ s0, cf k).re * cellMain β q c R X| ≤
          C * (R.card : ℝ) * (∑ k ∈ s, ‖cf k‖) * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := detector_heckeSum_error hH K a ha β A B hA hB
  refine ⟨C, X₀, hC, fun X hX q hq hqB H R hR hHq c κ s s0 Tf cf hs0 hsz htriv hnt hnn
    P hP1 hP2 g hg => ?_⟩
  have hΦ : QPeriodic q (classInd q c) := qPeriodic_classInd q c
  have hb := h X hX q hq hqB H R hR (classInd q c) hΦ (norm_classInd_le q c) κ s Tf cf
    (fun k hk => ⟨hsz k hk, subgroupTwisted_of_eval_one β hΦ hHq (htriv k hk)⟩)
  have hF : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 →
      (fun x : 𝓞 K => resPart β (classInd q c) x *
        ∑ k ∈ s, cf k * (Tf k).eval (x : K)) ((h : 𝓞 K) * y) =
      (fun x : 𝓞 K => resPart β (classInd q c) x *
        ∑ k ∈ s, cf k * (Tf k).eval (x : K)) y := by
    intro h hh y hy hy0
    obtain ⟨y', hy'⟩ := hHq h hh
    have e1 : (h : 𝓞 K) * y = y + (q : ℤ) • (y' * y) := by
      rw [hy', add_mul, one_mul, smul_mul_assoc]
    have e2 : ((((h : 𝓞 K) * y : 𝓞 K)) : K) = ((h : 𝓞 K) : K) * (y : K) := map_mul _ _ _
    have e4 : resPart β (classInd q c) ((h : 𝓞 K) * y) = resPart β (classInd q c) y := by
      rw [e1, BoxFourier.resPart_add_zsmul β hΦ hy (a.mul_mem_left _ hy)]
    show resPart β (classInd q c) ((h : 𝓞 K) * y) *
        ∑ k ∈ s, cf k * (Tf k).eval ((((h : 𝓞 K) * y : 𝓞 K)) : K) =
      resPart β (classInd q c) y * ∑ k ∈ s, cf k * (Tf k).eval (y : K)
    rw [e4]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    rw [e2, (Tf k).eval_mul _ _ (BoxFourier.unit_coe_ne_zero h)
      (RingOfIntegers.coe_ne_zero_iff.2 hy0), htriv k hk h hh, one_mul]
  have h1 : ∑ x ∈ P, (vonMangoldtA a x : ℂ) * (resPart β (classInd q c) x *
        ∑ k ∈ s, cf k * (Tf k).eval (x : K)) =
      ((∑ x ∈ P, vonMangoldtA a x *
            ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) * g x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [classInd_resPart β q c (hP1 x hx).1, ← hg x (hP1 x hx).2.1]
    split_ifs <;> simp
  have hM : (R.card : ℂ) *
        (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then 1 else 0) /
        ((genGrid β q).card : ℂ) * (X : ℂ) / (classNumber K : ℂ) =
      ((cellMain β q c R X : ℝ) : ℂ) := by
    unfold cellMain
    split_ifs <;> push_cast <;> ring
  have hmain : ∑ k ∈ s, cf k * heckeMain β q (unitAvg β R (classInd q c) (Tf k)) (Tf k) X =
      (∑ k ∈ s0, cf k) * ((cellMain β q c R X : ℝ) : ℂ) := by
    rw [← Finset.sum_subset hs0 (fun k hk hk0 => by
      rw [heckeMain_of_not_normType_box β q _ (hnn k hk hk0) X, mul_zero]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hev : ∑ η ∈ R, (Tf k).eval ((η : 𝓞 K) : K) = (R.card : ℂ) := by
      rw [Finset.sum_congr rfl fun η _ =>
        InfType.eval_eq_one_of_isNormType_zero (hnt k hk) _ (BoxFourier.unit_coe_ne_zero η)]
      simp
    rw [heckeMain_of_isNormType_zero β q _ (hnt k hk) X, genAvg_unitAvg_classInd β hq c R, hev,
      hM]
  rw [← sum_fundamental_eq_orbit ha hR X P hP1 hP2 _ hF, h1, hmain] at hb
  refine le_trans ?_ hb
  have hre := Complex.abs_re_le_norm
    (((∑ x ∈ P, vonMangoldtA a x *
        ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) * g x) : ℝ) : ℂ) -
      (∑ k ∈ s0, cf k) * ((cellMain β q c R X : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re, Complex.re_mul_ofReal] at hre
  exact hre


lemma sum_diag_cellCoeff {d : ℕ} {N : ℕ} (hN : 0 < N) (S : Fin d → Set UnitAddCircle) :
    ∑ f ∈ (cellIdx d N).filter (fun f => cellFreq f = 0), cellCoeff N S f =
      ((∏ j, (haarAddCircle : Measure UnitAddCircle).real (S j) : ℝ) : ℂ) := by
  classical
  rw [Finset.sum_filter]
  have hterm : ∀ f : Fin d → ℕ × ℕ, (if cellFreq f = 0 then cellCoeff N S f else 0) =
      ∏ j, (if (((f j).1 : ℤ) - (f j).2 = 0) then fejerCoeff N (S j) 0 else 0) := by
    intro f
    by_cases hf : cellFreq f = 0
    · have hall : ∀ j, ((f j).1 : ℤ) - (f j).2 = 0 := fun j => congrFun hf j
      rw [if_pos hf]
      unfold cellCoeff
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [if_pos (hall j)]
      exact congrArg _ (congrFun hf j)
    · obtain ⟨j, hj⟩ : ∃ j, ¬ (((f j).1 : ℤ) - (f j).2 = 0) := by
        by_contra hcon
        push_neg at hcon
        exact hf (funext hcon)
      rw [if_neg hf, Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)]
  rw [Finset.sum_congr rfl fun f _ => hterm f]
  unfold cellIdx
  rw [← Finset.prod_univ_sum
    (f := fun (j : Fin d) (p : ℕ × ℕ) =>
      if ((p.1 : ℤ) - p.2 = 0) then fejerCoeff N (S j) 0 else 0),
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [BoxGlue.sum_diag_const, fejerCoeff_zero, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]


def indVec {d' : ℕ} (As : Finset (Fin d')) : Fin d' → ℤ := fun j => if j ∈ As then 1 else 0



lemma sum_powerset_sign {d' : ℕ} (z : Fin d' → ℂ) (sg : Fin d' → ℤ)
    (hz : ∀ j, z j = 1 ∨ z j = -1) (hsg : ∀ j, sg j = 1 ∨ sg j = -1) :
    ∑ As ∈ (Finset.univ : Finset (Fin d')).powerset,
        (1 / 2 : ℂ) ^ d' * (∏ j ∈ As, (sg j : ℂ)) * ∏ j ∈ As, z j =
      if ∀ j, z j = (sg j : ℂ) then 1 else 0 := by
  have h1 : ∑ As ∈ (Finset.univ : Finset (Fin d')).powerset,
        (1 / 2 : ℂ) ^ d' * (∏ j ∈ As, (sg j : ℂ)) * ∏ j ∈ As, z j =
      (1 / 2 : ℂ) ^ d' * ∏ j, ((sg j : ℂ) * z j + 1) := by
    rw [Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun As _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, mul_assoc]
  rw [h1]
  split_ifs with h
  · have h2 : ∀ j, (sg j : ℂ) * z j + 1 = 2 := by
      intro j
      rw [h j]
      rcases hsg j with e | e <;> rw [e] <;> push_cast <;> ring
    rw [Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← mul_pow]
    norm_num
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    have h2 : (sg j : ℂ) * z j + 1 = 0 := by
      rcases hsg j with e | e <;> rcases hz j with e' | e'
      · exact absurd (by rw [e', e]; norm_num) hj
      · rw [e, e']; norm_num
      · rw [e, e']; norm_num
      · exact absurd (by rw [e', e]; norm_num) hj
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h2, mul_zero]

lemma InfType.eval_lin_indVec {d' : ℕ} (U : Fin d' → InfType K) (As : Finset (Fin d')) (x : K)
    (hx : x ≠ 0) : (InfType.lin U (indVec As)).eval x = ∏ j ∈ As, (U j).eval x := by
  classical
  rw [InfType.eval_lin U _ x hx]
  have h : ∀ j, (U j).eval x ^ indVec As j = if j ∈ As then (U j).eval x else 1 := by
    intro j
    unfold indVec
    split_ifs <;> simp
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_ite_mem, Finset.univ_inter]

lemma InfType.size_lin_indVec_le {d' : ℕ} (U : Fin d' → InfType K) (As : Finset (Fin d')) :
    (InfType.lin U (indVec As)).size ≤ ∑ j, (U j).size := by
  refine (InfType.size_lin_le U _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h : |((indVec As j : ℤ) : ℝ)| ≤ 1 := by
    unfold indVec
    split_ifs <;> simp
  calc |((indVec As j : ℤ) : ℝ)| * (U j).size ≤ 1 * (U j).size :=
        mul_le_mul_of_nonneg_right h (U j).size_nonneg
    _ = (U j).size := one_mul _

lemma InfType.size_lin_cellFreq_le {d : ℕ} (T : Fin d → InfType K) {N : ℕ}
    {f : Fin d → ℕ × ℕ} (hf : f ∈ cellIdx d N) :
    (InfType.lin T (cellFreq f)).size ≤ (N : ℝ) * ∑ j, (T j).size := by
  refine (InfType.size_lin_le T (cellFreq f)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (T j).size_nonneg
  have hfj := Finset.mem_product.1 (Fintype.mem_piFinset.1 hf j)
  have h1 : (f j).1 < N := Finset.mem_range.1 hfj.1
  have h2 : (f j).2 < N := Finset.mem_range.1 hfj.2
  have h3 : |(((f j).1 : ℤ) - (f j).2)| ≤ (N : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have : ((|(((f j).1 : ℤ) - (f j).2)| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast h3
  simpa [cellFreq] using this

open Classical in



theorem signed_smooth_cell_sum (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ (c : ι → ℤ) (d' d : ℕ) (U : Fin d' → InfType K) (T : Fin d → InfType K),
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (U j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (T j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ j, ∀ x : K, x ≠ 0 → (U j).eval x = 1 ∨ (U j).eval x = -1) →
        (∀ (As : Finset (Fin d')) (m : Fin d → ℤ),
          (∃ t : ℝ, ((InfType.lin U (indVec As)).add (InfType.lin T m)).IsNormType t) →
            As = ∅ ∧ m = 0) →
      ∀ N : ℕ, 0 < N →
        (∑ j, (U j).size) + (N : ℝ) * ∑ j, (T j).size ≤ Real.log X ^ B →
      ∀ P : Finset (𝓞 K),
        (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) →
        (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
          ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) →
      ∀ (sg : Fin d' → ℤ), (∀ j, sg j = 1 ∨ sg j = -1) →
      ∀ S : Fin d → Set UnitAddCircle,
        |∑ x ∈ P, vonMangoldtA a x *
            ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
              ((if ∀ j, (U j).eval (x : K) = (sg j : ℂ) then 1 else 0) *
                ∏ j, fejerSmooth N (S j) ((T j).angle (x : K)))) -
          (1 / 2 : ℝ) ^ d' * (∏ j, (haarAddCircle : Measure UnitAddCircle).real (S j)) *
            cellMain β q c R X| ≤
          C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := detector_cell_sum hH K a ha β A B hA hB
  refine ⟨C, max X₀ 1, hC, fun X hX q hq hqB H R hR hHq c d' d U T hU hT hU2 hind N hN hNs
    P hP1 hP2 sg hsg S => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : (1 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  let Tf : Finset (Fin d') × (Fin d → ℕ × ℕ) → InfType K :=
    fun k => (InfType.lin U (indVec k.1)).add (InfType.lin T (cellFreq k.2))
  let cf : Finset (Fin d') × (Fin d → ℕ × ℕ) → ℂ :=
    fun k => (1 / 2 : ℂ) ^ d' * (∏ j ∈ k.1, (sg j : ℂ)) * cellCoeff N S k.2
  let s : Finset (Finset (Fin d') × (Fin d → ℕ × ℕ)) :=
    (Finset.univ : Finset (Fin d')).powerset ×ˢ cellIdx d N
  let s0 : Finset (Finset (Fin d') × (Fin d → ℕ × ℕ)) :=
    ({∅} : Finset (Finset (Fin d'))) ×ˢ (cellIdx d N).filter (fun f => cellFreq f = 0)
  have hs0 : s0 ⊆ s := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.1 hk
    exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
      (Finset.mem_filter.1 hk2).1⟩
  have hUs : 0 ≤ ∑ j, (U j).size := Finset.sum_nonneg fun j _ => (U j).size_nonneg
  have hTs : 0 ≤ (N : ℝ) * ∑ j, (T j).size :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => (T j).size_nonneg)
  have hsz : ∀ k ∈ s, (Tf k).size ≤ Real.log X ^ B := by
    intro k hk
    have hk2 := (Finset.mem_product.1 hk).2
    exact ((InfType.size_add_le _ _).trans
      (add_le_add (InfType.size_lin_indVec_le U k.1) (InfType.size_lin_cellFreq_le T hk2))).trans
      hNs
  have hsgn : ∀ j, (sg j : ℂ) ≠ 0 := by
    intro j
    rcases hsg j with e | e <;> rw [e] <;> norm_num
  have htriv : ∀ k ∈ s, ∀ h : (𝓞 K)ˣ, h ∈ H → (Tf k).eval ((h : 𝓞 K) : K) = 1 := by
    intro k _ h hh
    show ((InfType.lin U (indVec k.1)).add (InfType.lin T (cellFreq k.2))).eval _ = 1
    rw [InfType.eval_add _ _ _ (BoxFourier.unit_coe_ne_zero h),
      InfType.eval_lin U _ _ (BoxFourier.unit_coe_ne_zero h),
      InfType.eval_lin T _ _ (BoxFourier.unit_coe_ne_zero h),
      Finset.prod_eq_one fun j _ => by rw [hU j h hh, one_zpow],
      Finset.prod_eq_one fun j _ => by rw [hT j h hh, one_zpow], one_mul]
  have hnt : ∀ k ∈ s0, (Tf k).IsNormType 0 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.1 hk
    have e1 : k.1 = ∅ := Finset.mem_singleton.1 hk1
    have e2 : cellFreq k.2 = 0 := (Finset.mem_filter.1 hk2).2
    intro w
    refine ⟨?_, fun _ => ?_, fun _ => ?_⟩
    · show (∑ j, ((indVec k.1 j : ℤ) : ℝ) * (U j).t w) +
          ∑ j, ((cellFreq k.2 j : ℤ) : ℝ) * (T j).t w = 0 * (mult w : ℝ)
      rw [e1, e2]
      simp [indVec]
    · show Even ((∑ j, indVec k.1 j * (U j).k w) + ∑ j, cellFreq k.2 j * (T j).k w)
      rw [e1, e2]
      simp [indVec]
    · show (∑ j, indVec k.1 j * (U j).k w) + ∑ j, cellFreq k.2 j * (T j).k w = 0
      rw [e1, e2]
      simp [indVec]
  have hnn : ∀ k ∈ s, k ∉ s0 → ¬ ∃ t : ℝ, (Tf k).IsNormType t := by
    intro k hk hk0 hex
    obtain ⟨e1, e2⟩ := hind k.1 (cellFreq k.2) hex
    exact hk0 (Finset.mem_product.2 ⟨Finset.mem_singleton.2 e1,
      Finset.mem_filter.2 ⟨(Finset.mem_product.1 hk).2, e2⟩⟩)
  have hg : ∀ x : 𝓞 K, x ≠ 0 →
      (((if ∀ j, (U j).eval (x : K) = (sg j : ℂ) then (1 : ℝ) else 0) *
          ∏ j, fejerSmooth N (S j) ((T j).angle (x : K)) : ℝ) : ℂ) =
        ∑ k ∈ s, cf k * (Tf k).eval (x : K) := by
    intro x hx0
    have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx0
    show _ = ∑ k ∈ (Finset.univ : Finset (Fin d')).powerset ×ˢ cellIdx d N,
      (1 / 2 : ℂ) ^ d' * (∏ j ∈ k.1, (sg j : ℂ)) * cellCoeff N S k.2 *
        ((InfType.lin U (indVec k.1)).add (InfType.lin T (cellFreq k.2))).eval (x : K)
    rw [Finset.sum_product]
    have hterm : ∀ As ∈ (Finset.univ : Finset (Fin d')).powerset, ∀ f ∈ cellIdx d N,
        (1 / 2 : ℂ) ^ d' * (∏ j ∈ As, (sg j : ℂ)) * cellCoeff N S f *
          ((InfType.lin U (indVec As)).add (InfType.lin T (cellFreq f))).eval (x : K) =
        ((1 / 2 : ℂ) ^ d' * (∏ j ∈ As, (sg j : ℂ)) * ∏ j ∈ As, (U j).eval (x : K)) *
          (cellCoeff N S f * (InfType.lin T (cellFreq f)).eval (x : K)) := by
      intro As _ f _
      rw [InfType.eval_add _ _ _ hxK, InfType.eval_lin_indVec U As _ hxK]
      ring
    rw [Finset.sum_congr rfl fun As hAs => Finset.sum_congr rfl fun f hf => hterm As hAs f hf]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← prod_fejerSmooth_eval T N S (x : K) hxK,
      sum_powerset_sign (fun j => (U j).eval (x : K)) sg (fun j => hU2 j _ hxK) hsg]
    push_cast
    split_ifs <;> simp
  have hb := h X hX0 q hq hqB H R hR hHq c _ s s0 Tf cf hs0 hsz htriv hnt hnn P hP1 hP2
    (fun x => (if ∀ j, (U j).eval (x : K) = (sg j : ℂ) then (1 : ℝ) else 0) *
          ∏ j, fejerSmooth N (S j) ((T j).angle (x : K))) hg
  have hmainc : ∑ k ∈ s0, cf k =
      (((1 / 2 : ℝ) ^ d' * ∏ j, (haarAddCircle : Measure UnitAddCircle).real (S j) : ℝ) : ℂ) := by
    show ∑ k ∈ ({∅} : Finset (Finset (Fin d'))) ×ˢ
        (cellIdx d N).filter (fun f => cellFreq f = 0),
      (1 / 2 : ℂ) ^ d' * (∏ j ∈ k.1, (sg j : ℂ)) * cellCoeff N S k.2 = _
    rw [Finset.sum_product, Finset.sum_singleton]
    simp_rw [Finset.prod_empty, mul_one]
    rw [← Finset.mul_sum, sum_diag_cellCoeff hN S]
    push_cast
    ring
  have hmass : ∑ k ∈ s, ‖cf k‖ ≤ (N : ℝ) ^ d := by
    show ∑ k ∈ (Finset.univ : Finset (Fin d')).powerset ×ˢ cellIdx d N,
      ‖(1 / 2 : ℂ) ^ d' * (∏ j ∈ k.1, (sg j : ℂ)) * cellCoeff N S k.2‖ ≤ _
    rw [Finset.sum_product]
    have hn : ∀ As : Finset (Fin d'), ∀ f : Fin d → ℕ × ℕ,
        ‖(1 / 2 : ℂ) ^ d' * (∏ j ∈ As, (sg j : ℂ)) * cellCoeff N S f‖ =
          (1 / 2 : ℝ) ^ d' * ‖cellCoeff N S f‖ := by
      intro As f
      have hp : ‖∏ j ∈ As, (sg j : ℂ)‖ = 1 := by
        rw [norm_prod]
        refine Finset.prod_eq_one fun j _ => ?_
        rcases hsg j with e | e <;> rw [e] <;> simp
      rw [norm_mul, norm_mul, hp, mul_one, norm_pow]
      norm_num
    simp_rw [hn, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (((2 ^ d' : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ d') = 1 := by
      push_cast
      rw [← mul_pow]
      norm_num
    calc (1 / 2 : ℝ) ^ d' * (((2 ^ d' : ℕ) : ℝ) * ∑ f ∈ cellIdx d N, ‖cellCoeff N S f‖)
        = ∑ f ∈ cellIdx d N, ‖cellCoeff N S f‖ := by
          rw [← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ d'), h2, one_mul]
      _ ≤ (N : ℝ) ^ d := sum_norm_cellCoeff_le N S
  rw [hmainc, Complex.ofReal_re] at hb
  refine hb.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass (mul_nonneg hC (Nat.cast_nonneg _)))
      (by linarith))
    (Real.rpow_nonneg hlog _)

open Classical in

noncomputable def signW {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) {d' : ℕ}
    (U : Fin d' → InfType K) (sg : Fin d' → ℤ) (x : 𝓞 K) : ℝ :=
  vonMangoldtA a x * (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
    (if ∀ j, (U j).eval (x : K) = (sg j : ℂ) then 1 else 0)

lemma signW_nonneg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) {d' : ℕ}
    (U : Fin d' → InfType K) (sg : Fin d' → ℤ) (x : 𝓞 K) : 0 ≤ signW β q c U sg x := by
  unfold signW
  have := vonMangoldtA_nonneg a x
  split_ifs <;> simp [this]

open Classical in






theorem signed_sharp_cell_sum (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ (c : ι → ℤ) (d' d : ℕ) (U : Fin d' → InfType K) (T : Fin d → InfType K),
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (U j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (T j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ j, ∀ x : K, x ≠ 0 → (U j).eval x = 1 ∨ (U j).eval x = -1) →
        (∀ (As : Finset (Fin d')) (m : Fin d → ℤ),
          (∃ t : ℝ, ((InfType.lin U (indVec As)).add (InfType.lin T m)).IsNormType t) →
            As = ∅ ∧ m = 0) →
      ∀ N : ℕ, 0 < N →
        (∑ j, (U j).size) + (N : ℝ) * ∑ j, (T j).size ≤ Real.log X ^ B →
      ∀ P : Finset (𝓞 K),
        (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) →
        (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
          ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) →
      ∀ (sg : Fin d' → ℤ), (∀ j, sg j = 1 ∨ sg j = -1) →
      ∀ (δ : ℝ), 0 < δ → 4 / ((N : ℝ) * δ ^ 2) ≤ 1 →
      ∀ (Sm S Sp : Fin d → Set UnitAddCircle),
        (∀ j, MeasurableSet (Sm j)) → (∀ j, MeasurableSet (Sp j)) →
        (∀ j, ChordNbhd δ (Sm j) (S j)) → (∀ j, ChordNbhd δ (S j) (Sp j)) →
        (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d *
            ∑ x ∈ P, signW β q c U sg x *
              (if ∀ j, (T j).angle (x : K) ∈ S j then 1 else 0) ≤
          (∏ j, (haarAddCircle : Measure UnitAddCircle).real (Sp j)) *
              ((1 / 2 : ℝ) ^ d' * cellMain β q c R X) +
            C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) ∧
        (∏ j, (haarAddCircle : Measure UnitAddCircle).real (Sm j)) *
              ((1 / 2 : ℝ) ^ d' * cellMain β q c R X) -
            C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) ≤
          ∑ x ∈ P, signW β q c U sg x *
              (if ∀ j, (T j).angle (x : K) ∈ S j then 1 else 0) +
            4 / ((N : ℝ) * δ ^ 2) * ∑ x ∈ P, signW β q c U sg x ∧
        (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d * ∑ x ∈ P, signW β q c U sg x ≤
          (1 / 2 : ℝ) ^ d' * cellMain β q c R X +
            C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := signed_smooth_cell_sum hH K a ha β A B hA hB
  refine ⟨C, X₀, hC, fun X hX q hq hqB H R hR hHq c d' d U T hU hT hU2 hind N hN hNs P hP1 hP2
    sg hsg δ hδ hε Sm S Sp hSm hSp hnbm hnbp => ?_⟩
  have hsm := fun S' => h X hX q hq hqB H R hR hHq c d' d U T hU hT hU2 hind N hN hNs P hP1 hP2
    sg hsg S'
  have hW : ∀ x ∈ P, 0 ≤ signW β q c U sg x := fun x _ => signW_nonneg β q c U sg x
  have hre : ∀ S' : Fin d → Set UnitAddCircle,
      ∑ x ∈ P, vonMangoldtA a x *
          ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
            ((if ∀ j, (U j).eval (x : K) = (sg j : ℂ) then 1 else 0) *
              ∏ j, fejerSmooth N (S' j) ((T j).angle (x : K)))) =
      ∑ x ∈ P, signW β q c U sg x * ∏ j, fejerSmooth N (S' j) ((T j).angle (x : K)) :=
    fun S' => Finset.sum_congr rfl fun x _ => by unfold signW; ring
  have hU' := sum_sharp_le_smooth P _ hW (fun x j => (T j).angle (x : K)) hN hδ hε hSp hnbp
  have hL := sum_smooth_le_sharp P _ hW (fun x j => (T j).angle (x : K)) hN hδ hSm hnbm
  have hT' := sum_sharp_le_smooth P _ hW (fun x j => (T j).angle (x : K)) hN hδ hε
    (S := fun _ => Set.univ) (S' := fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    (fun _ => chordNbhd_univ δ _)
  have hp := abs_le.1 (hsm Sp)
  have hm := abs_le.1 (hsm Sm)
  have hu := abs_le.1 (hsm fun _ => Set.univ)
  rw [hre] at hp hm hu
  have huniv : (∏ _j : Fin d, (haarAddCircle : Measure UnitAddCircle).real Set.univ) = 1 := by
    simp
  rw [huniv, mul_one] at hu
  have hT'' : (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d * ∑ x ∈ P, signW β q c U sg x ≤
      ∑ x ∈ P, signW β q c U sg x *
          ∏ j : Fin d, fejerSmooth N (Set.univ) ((T j).angle (x : K)) := by
    refine le_trans (le_of_eq ?_) hT'
    congr 1
    exact Finset.sum_congr rfl fun x _ => by simp
  refine ⟨?_, ?_, ?_⟩
  · linarith [hp.2]
  · linarith [hm.1]
  · linarith [hu.2]

end ManinKP.Kai
end
end

-- === M72 43: Mathproof.Manin72Full.Kai.BoxGlueUnits ===
section
section
















namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace Finset
open NumberField.Units.dirichletUnitTheorem Module
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]


noncomputable def unitU :
    Fin (Fintype.card {w : InfinitePlace K // IsReal w}) → InfType K :=
  fun j => kType K ((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm j).1


noncomputable def unitTs (e : ℕ) :
    {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K) → InfType K :=
  Sum.elim (fun v => angType K v.1) (fun l => radChar K e l)


noncomputable def unitT (e : ℕ) :
    Fin (Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))) → InfType K :=
  fun j => unitTs K e
    ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)


noncomputable def unitC (e : ℕ) :
    {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K) → Fin (rank K) → ℝ :=
  Sum.elim
    (fun v i => -Complex.arg (v.1.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)))
    (fun l i => if i = l then 2 * Real.pi / e else 0)

variable {K}

lemma kType_k_self (v : InfinitePlace K) : (kType K v).k v = 1 := by
  show (if v = v then (1 : ℤ) else 0) = 1
  simp

lemma kType_k_ne {v w : InfinitePlace K} (h : w ≠ v) : (kType K v).k w = 0 := by
  show (if w = v then (1 : ℤ) else 0) = 0
  rw [if_neg h]

lemma kType_t (v w : InfinitePlace K) : (kType K v).t w = 0 := rfl

lemma angType_k (v w : InfinitePlace K) : (angType K v).k w = (kType K v).k w := by
  show (kType K v).k w + (0 : ℤ) = _
  exact add_zero _

lemma angType_t (v w : InfinitePlace K) : (angType K v).t w =
    (radType K (fun i =>
      -Complex.arg (v.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)))).t w := by
  show (0 : ℝ) + _ = _
  exact zero_add _

lemma unitTs_t (e : ℕ) (s : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))
    (w : InfinitePlace K) : (unitTs K e s).t w = (radType K (unitC K e s)).t w := by
  rcases s with v | l
  · exact angType_t v.1 w
  · rfl


theorem unit_family_independent {e : ℕ} (he : 0 < e)
    (As : Finset (Fin (Fintype.card {w : InfinitePlace K // IsReal w})))
    (m : Fin (Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))) → ℤ)
    (h : ∃ t : ℝ, ((InfType.lin (unitU K) (indVec As)).add
      (InfType.lin (unitT K e) m)).IsNormType t) : As = ∅ ∧ m = 0 := by
  obtain ⟨t, h⟩ := h
  set eR := Fintype.equivFin {w : InfinitePlace K // IsReal w} with heR
  set eT := Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)) with heT
  have hk : ∀ w, ((InfType.lin (unitU K) (indVec As)).add (InfType.lin (unitT K e) m)).k w =
      ∑ j, indVec As j * (unitU K j).k w + ∑ j, m j * (unitT K e j).k w := fun w => rfl
  have ht : ∀ w, ((InfType.lin (unitU K) (indVec As)).add (InfType.lin (unitT K e) m)).t w =
      ∑ j, (indVec As j : ℝ) * (unitU K j).t w + ∑ j, (m j : ℝ) * (unitT K e j).t w :=
    fun w => rfl
  have hUdef : ∀ j, unitU K j = kType K (eR.symm j).1 := fun j => rfl
  have hTdef : ∀ j, unitT K e j = unitTs K e (eT.symm j) := fun j => rfl
  have hne : ∀ {w v : InfinitePlace K}, IsReal w → IsComplex v → w ≠ v := by
    intro w v hw hv hwv
    rw [hwv] at hw
    exact (not_isReal_iff_isComplex.2 hv) hw
  -- the sign part
  have hAs : As = ∅ := by
    refine Finset.not_nonempty_iff_eq_empty.1 ?_
    rintro ⟨j, hj⟩
    have hw : IsReal (eR.symm j).1 := (eR.symm j).2
    have hev := (h (eR.symm j).1).2.1 hw
    rw [hk] at hev
    have h1 : ∑ j', indVec As j' * (unitU K j').k (eR.symm j).1 = 1 := by
      rw [Finset.sum_eq_single j]
      · rw [hUdef, kType_k_self, mul_one]
        unfold indVec
        rw [if_pos hj]
      · intro j' _ hj'
        rw [hUdef, kType_k_ne, mul_zero]
        intro hc
        exact hj' (eR.symm.injective (Subtype.ext hc)).symm
      · intro hc; exact absurd (Finset.mem_univ j) hc
    have h2 : ∑ j', m j' * (unitT K e j').k (eR.symm j).1 = 0 := by
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [hTdef]
      rcases eT.symm j' with v | l
      · show m j' * (angType K v.1).k (eR.symm j).1 = 0
        rw [angType_k, kType_k_ne (hne hw v.2), mul_zero]
      · show m j' * (0 : ℤ) = 0
        exact mul_zero _
    rw [h1, h2, add_zero] at hev
    exact absurd hev (by decide)
  -- the complex angular part
  have hmc : ∀ v : {w : InfinitePlace K // IsComplex w}, m (eT (Sum.inl v)) = 0 := by
    intro v
    have h0 := (h v.1).2.2 v.2
    rw [hk] at h0
    have h1 : ∑ j', indVec As j' * (unitU K j').k v.1 = 0 := by
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [hUdef, kType_k_ne (hne (eR.symm j').2 v.2).symm, mul_zero]
    have h2 : ∑ j', m j' * (unitT K e j').k v.1 = m (eT (Sum.inl v)) := by
      rw [Finset.sum_eq_single (eT (Sum.inl v))]
      · rw [hTdef, Equiv.symm_apply_apply]
        show m _ * (angType K v.1).k v.1 = _
        rw [angType_k, kType_k_self, mul_one]
      · intro j' _ hj'
        rw [hTdef]
        rcases hs : eT.symm j' with v' | l
        · show m j' * (angType K v'.1).k v.1 = 0
          rw [angType_k, kType_k_ne, mul_zero]
          intro hc
          apply hj'
          have : v = v' := Subtype.ext hc
          rw [this, ← hs, Equiv.apply_symm_apply]
        · show m j' * (0 : ℤ) = 0
          exact mul_zero _
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [h1, h2, zero_add] at h0
    exact h0
  -- the radial part
  have hT : ∀ w, ∑ j, (m j : ℝ) * (unitT K e j).t w = t * (mult w : ℝ) := by
    intro w
    have h0 := (h w).1
    rw [ht] at h0
    have h1 : ∑ j, (indVec As j : ℝ) * (unitU K j).t w = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hUdef, kType_t, mul_zero]
    rw [h1, zero_add] at h0
    exact h0
  have hTt : ∀ j w, (unitT K e j).t w = (radType K (unitC K e (eT.symm j))).t w :=
    fun j w => by rw [hTdef]; exact unitTs_t e _ w
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  have hs : ∑ w : InfinitePlace K, (mult w : ℝ) = (finrank ℚ K : ℝ) := by
    exact_mod_cast sum_mult_eq (K := K)
  have ht0 : t = 0 := by
    have h1 : ∑ w : InfinitePlace K, ∑ j, (m j : ℝ) * (unitT K e j).t w = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum]
      simp_rw [hTt]
      rw [sum_radType_t, mul_zero]
    simp_rw [hT] at h1
    rw [← Finset.mul_sum, hs] at h1
    exact (mul_eq_zero.1 h1).resolve_right hn
  have hmr : ∀ i : Fin (rank K), m (eT (Sum.inr i)) = 0 := by
    intro i
    have h1 : ∑ w : InfinitePlace K, (∑ j, (m j : ℝ) * (unitT K e j).t w) *
        Real.log (w (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)) = 0 :=
      Finset.sum_eq_zero fun w _ => by rw [hT, ht0, zero_mul, zero_mul]
    have h2 : ∑ w : InfinitePlace K, (∑ j, (m j : ℝ) * (unitT K e j).t w) *
        Real.log (w (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)) =
        ∑ j, (m j : ℝ) * unitC K e (eT.symm j) i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← radLog_fund K (unitC K e (eT.symm j)) i]
      unfold radLog
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hTt, mul_assoc]
    rw [h2, Finset.sum_eq_single (eT (Sum.inr i))] at h1
    · rw [Equiv.symm_apply_apply] at h1
      have h3 : unitC K e (Sum.inr i) i = 2 * Real.pi / e := by
        show (if i = i then 2 * Real.pi / (e : ℝ) else 0) = _
        rw [if_pos rfl]
      rw [h3] at h1
      have he' : (0 : ℝ) < e := by exact_mod_cast he
      have h4 : 2 * Real.pi / (e : ℝ) ≠ 0 := by positivity
      exact_mod_cast (mul_eq_zero.1 h1).resolve_right h4
    · intro j _ hj
      rcases hs' : eT.symm j with v | l
      · have : j = eT (Sum.inl v) := by rw [← hs', Equiv.apply_symm_apply]
        rw [this, hmc v, Int.cast_zero, zero_mul]
      · have hl : i ≠ l := by
          intro hc
          apply hj
          rw [hc, ← hs', Equiv.apply_symm_apply]
        show (m j : ℝ) * (if i = l then 2 * Real.pi / (e : ℝ) else 0) = 0
        rw [if_neg hl, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  refine ⟨hAs, funext fun j => ?_⟩
  rcases hs' : eT.symm j with v | l
  · have : j = eT (Sum.inl v) := by rw [← hs', Equiv.apply_symm_apply]
    rw [this]; exact hmc v
  · have : j = eT (Sum.inr l) := by rw [← hs', Equiv.apply_symm_apply]
    rw [this]; exact hmr l


theorem unitU_eval_sign (j : Fin (Fintype.card {w : InfinitePlace K // IsReal w})) (x : K)
    (hx : x ≠ 0) : (unitU K j).eval x = 1 ∨ (unitU K j).eval x = -1 := by
  set w := (Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm j with hw
  have hr : NumberField.ComplexEmbedding.IsReal w.1.embedding := isReal_iff.1 w.2
  show (kType K w.1).eval x = 1 ∨ (kType K w.1).eval x = -1
  rw [kType_eval]
  have e1 : w.1.embedding x = ((hr.embedding x : ℝ) : ℂ) :=
    (NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hr x).symm
  have h0 : w.1.embedding x ≠ 0 := (map_ne_zero _).2 hx
  rw [e1] at h0 ⊢
  have hr0 : hr.embedding x ≠ 0 := by exact_mod_cast h0
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · right
    rw [abs_of_neg hneg]
    push_cast
    field_simp
  · left
    rw [abs_of_pos hpos]
    field_simp


theorem unitU_trivial {e : ℕ} (he : Even e)
    (j : Fin (Fintype.card {w : InfinitePlace K // IsReal w}))
    (h : (𝓞 K)ˣ) (hh : h ∈ unitPowSubgroup K e) : (unitU K j).eval ((h : 𝓞 K) : K) = 1 := by
  refine eval_one_of_mem_unitPow K (unitU K j) (fun i => ?_) h hh
  have hne : (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) ≠ 0 := NumberField.Units.coe_ne_zero _
  rcases unitU_eval_sign j _ hne with h1 | h1
  · rw [h1, one_pow]
  · rw [h1, he.neg_one_pow]


theorem unitT_trivial {e : ℕ} (he : 0 < e)
    (j : Fin (Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))))
    (h : (𝓞 K)ˣ) (hh : h ∈ unitPowSubgroup K e) : (unitT K e j).eval ((h : 𝓞 K) : K) = 1 := by
  show (unitTs K e
    ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)).eval _ = 1
  rcases (Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j
    with v | l
  · exact unitChars_trivial K he (Sum.inl v.1) h hh
  · exact unitChars_trivial K he (Sum.inr l) h hh

end ManinKP.Kai
end
end

-- === M72 44: Mathproof.Manin72Full.Kai.BoxGlueBridge ===
section
section














namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open NumberField.Units.dirichletUnitTheorem Module
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]


theorem radChar_angle {e : ℕ} (he : 0 < e) (l : Fin (rank K)) (a : K) :
    (radChar K e l).angle a = ((unitCoord K a l / e : ℝ) : UnitAddCircle) := by
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  show angOf ((radType K (fun i => if i = l then 2 * Real.pi / e else 0)).eval a) = _
  rw [radType_eval, angOf_exp, radLog_eq_sum_coord, Finset.sum_eq_single l]
  · rw [if_pos rfl]
    congr 1
    field_simp
  · intro l' _ hl'
    rw [if_neg hl', mul_zero]
  · intro hc; exact absurd (Finset.mem_univ l) hc


theorem radChar_angle_mem_iff {e M : ℕ} (he : 0 < e) (hM : 0 < M) (l : Fin (rank K)) (a : K)
    (k : ℤ) (hfund : unitCoord K a l ∈ Set.Ico ((k : ℝ) / M) ((k : ℝ) / M + e)) :
    (radChar K e l).angle a ∈
        arc ((k : ℝ) / ((M : ℝ) * e)) (((k : ℝ) + 1) / ((M : ℝ) * e)) ↔
      unitCoord K a l ∈ Set.Ico ((k : ℝ) / M) (((k : ℝ) + 1) / M) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have e1 : (k : ℝ) / ((M : ℝ) * e) = (k : ℝ) / M / e := by field_simp
  have e2 : ((k : ℝ) + 1) / ((M : ℝ) * e) = ((k : ℝ) + 1) / M / e := by field_simp
  rw [radChar_angle he, e1, e2]
  constructor
  · rintro ⟨t, ht, htu⟩
    have h0 : (((unitCoord K a l / e - t : ℝ)) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub]
      show ((unitCoord K a l / e : ℝ) : UnitAddCircle) - (fun t : ℝ => (t : UnitAddCircle)) t = 0
      rw [htu, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h0
    rw [zsmul_eq_mul, mul_one] at hn
    have hu1 : (k : ℝ) / M / e ≤ unitCoord K a l / e := div_le_div_of_nonneg_right hfund.1 he'.le
    have hu2 : unitCoord K a l / e < (k : ℝ) / M / e + 1 := by
      have := div_lt_div_of_pos_right hfund.2 he'
      rwa [add_div, div_self he'.ne'] at this
    have ht2 : t < (k : ℝ) / M / e + 1 := by
      have h1 : ((k : ℝ) + 1) / M / e = (k : ℝ) / M / e + 1 / M / e := by ring
      have h2 : 1 / (M : ℝ) / e ≤ 1 := by
        rw [div_div, div_le_one (by positivity)]
        have : (1 : ℝ) ≤ e := by exact_mod_cast he
        nlinarith
      linarith [ht.2]
    have hn0 : n = 0 := by
      have h1 : ((n : ℤ) : ℝ) < 1 := by rw [hn]; linarith [ht.1]
      have h2 : (-1 : ℝ) < ((n : ℤ) : ℝ) := by rw [hn]; linarith
      have h3 : n < 1 := by exact_mod_cast h1
      have h4 : -1 < n := by exact_mod_cast h2
      omega
    rw [hn0, Int.cast_zero] at hn
    have htt : unitCoord K a l / e = t := by linarith
    rw [← htt] at ht
    constructor
    · have := ht.1
      rwa [div_le_div_iff_of_pos_right he'] at this
    · have := ht.2
      rwa [div_lt_div_iff_of_pos_right he'] at this
  · intro hu
    exact ⟨unitCoord K a l / e, ⟨div_le_div_of_nonneg_right hu.1 he'.le,
      div_lt_div_of_pos_right hu.2 he'⟩, rfl⟩


theorem kType_eval_eq_sign_iff (w : {w : InfinitePlace K // IsReal w}) {a : K} (ha : a ≠ 0)
    (s : ℤˣ) :
    (kType K w.1).eval a = (((s : ℤ) : ℂ)) ↔
      0 < (((s : ℤ) : ℝ)) * (mixedEmbedding K a).1 w := by
  have hr : (((mixedEmbedding K a).1 w : ℝ) : ℂ) = w.1.embedding a :=
    embedding_of_isReal_apply w.2 a
  have h0 : w.1.embedding a ≠ 0 := (map_ne_zero _).2 ha
  rw [kType_eval, ← hr] at *
  set r : ℝ := (mixedEmbedding K a).1 w with hrdef
  have hr0 : r ≠ 0 := by exact_mod_cast h0
  have hrc : (r : ℂ) ≠ 0 := h0
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hneq : (1 : ℂ) ≠ -1 := by norm_num
  rcases lt_or_gt_of_ne hr0 with h | h
  · have e : (r : ℂ) / ((|r| : ℝ) : ℂ) = -1 := by
      rw [abs_of_neg h]; push_cast; field_simp
    rw [e]
    rcases Int.units_eq_one_or s with hs | hs
    · rw [hs]
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact ⟨fun h' => absurd h'.symm hneq, fun h' => absurd h' (not_lt.2 h.le)⟩
    · rw [hs]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact ⟨fun _ => by linarith, fun _ => trivial⟩
  · have e : (r : ℂ) / ((|r| : ℝ) : ℂ) = 1 := by
      rw [abs_of_pos h]; field_simp
    rw [e]
    rcases Int.units_eq_one_or s with hs | hs
    · rw [hs]
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact ⟨fun _ => h, fun _ => trivial⟩
    · rw [hs]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact ⟨fun h' => absurd h' hneq, fun h' => absurd h' (by linarith)⟩


theorem mixedEmbedding_mem_polarCell_iff {M : ℕ} {Y₁ Y₂ : ℝ}
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ} {a : K} (ha : a ≠ 0) :
    mixedEmbedding K a ∈ polarCell K M Y₁ Y₂ sg κ m ↔
      (Y₁ < |Algebra.norm ℚ a| ∧ |Algebra.norm ℚ a| ≤ Y₂) ∧
      (∀ w : {w : InfinitePlace K // IsReal w}, (kType K w.1).eval a = (((sg w : ℤ) : ℂ))) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        (angType K w.1).angle a ∈ arc ((κ w : ℝ) / M) (((κ w : ℝ) + 1) / M)) ∧
      ∀ l, unitCoord K a l ∈ Set.Ico ((m l : ℝ) / M) (((m l : ℝ) + 1) / M) := by
  rw [mem_polarCell, norm_eq_norm]
  simp only [angE_mixedEmbedding ha, ucE_mixedEmbedding ha, kType_eval_eq_sign_iff _ ha]

end ManinKP.Kai
end
end

-- === M72 45: Mathproof.Manin72Full.Kai.BoxGlueFund ===
section
section











namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

theorem exists_fundamental_finset {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {H : Subgroup (𝓞 K)ˣ}
    {R : Finset (𝓞 K)ˣ} (hR : IsUnitTransversal H R) (X : ℝ) :
    ∃ P : Finset (𝓞 K),
      (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) ∧
      (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
        ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) := by
  classical
  let g : Ideal (𝓞 K) → 𝓞 K := fun J =>
    if h : ∃ y : 𝓞 K, Ideal.span {y} = a * J then h.choose else 0
  have hg : ∀ J : Ideal (𝓞 K), (∃ y : 𝓞 K, Ideal.span {y} = a * J) →
      Ideal.span {g J} = a * J := by
    intro J h
    show Ideal.span {(if h : ∃ y : 𝓞 K, Ideal.span {y} = a * J then h.choose else 0)} = a * J
    rw [dif_pos h]
    exact h.choose_spec
  have hg0 : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → (∃ y : 𝓞 K, Ideal.span {y} = a * J) → g J ≠ 0 := by
    intro J hJ h h0
    have h1 := hg J h
    rw [h0] at h1
    have h2 : a * J = ⊥ := h1.symm.trans (Ideal.span_singleton_eq_bot.2 rfl)
    rcases Ideal.mul_eq_bot.1 h2 with h3 | h3
    · exact ha h3
    · exact hJ h3
  have hspan : ∀ (η : (𝓞 K)ˣ) (J : Ideal (𝓞 K)), (∃ y : 𝓞 K, Ideal.span {y} = a * J) →
      Ideal.span {((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * g J} = a * J := fun η J h => by
    rw [BoxFourier.span_unit_mul, hg J h]
  refine ⟨((idealsUpTo K X).filter fun J => J ≠ ⊥ ∧ ∃ y : 𝓞 K, Ideal.span {y} = a * J).biUnion
    fun J => R.image fun η => ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * g J, ?_, ?_⟩
  · intro x hx
    obtain ⟨J, hJ, hxJ⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨hJX, hJ0, hJp⟩ := Finset.mem_filter.1 hJ
    obtain ⟨η, _, rfl⟩ := Finset.mem_image.1 hxJ
    have hs := hspan η J hJp
    refine ⟨?_, mul_ne_zero (Units.ne_zero _) (hg0 J hJ0 hJp), ?_⟩
    · have hmem : ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * g J ∈ Ideal.span {((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * g J} :=
        Ideal.mem_span_singleton_self _
      rw [hs] at hmem
      exact (Ideal.mul_le_inf.trans inf_le_left : a * J ≤ a) hmem
    · rw [idealOf_eq ha hs]
      exact hJX
  · intro x hx hx0 hJX
    have hxJ : Ideal.span {x} = a * idealOf a x :=
      span_eq_idealOf (BoxFourier.exists_span_eq_mul hx).choose_spec
    have hJ0 : idealOf a x ≠ ⊥ := by
      intro h0
      rw [h0] at hxJ
      have : Ideal.span {x} = ⊥ := hxJ.trans (Ideal.mul_bot a)
      exact hx0 (Ideal.span_singleton_eq_bot.1 this)
    have hJp : ∃ y : 𝓞 K, Ideal.span {y} = a * idealOf a x := ⟨x, hxJ⟩
    have hJmem : idealOf a x ∈
        (idealsUpTo K X).filter fun J => J ≠ ⊥ ∧ ∃ y : 𝓞 K, Ideal.span {y} = a * J :=
      Finset.mem_filter.2 ⟨hJX, hJ0, hJp⟩
    have hass : Associated x (g (idealOf a x)) :=
      Ideal.span_singleton_eq_span_singleton.1 (hxJ.trans (hg _ hJp).symm)
    obtain ⟨u, hu⟩ := hass
    obtain ⟨η, ⟨hηR, hηH⟩, huniq⟩ := hR u
    have hkey : ∀ η' : (𝓞 K)ˣ, (((η'⁻¹ * u : (𝓞 K)ˣ)) : 𝓞 K) * x =
        ((η'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * g (idealOf a x) := fun η' => by
      rw [Units.val_mul, ← hu]; ring
    refine ⟨η⁻¹ * u, ⟨hηH, ?_⟩, ?_⟩
    · rw [hkey η]
      exact Finset.mem_biUnion.2 ⟨_, hJmem, Finset.mem_image.2 ⟨η, hηR, rfl⟩⟩
    · rintro h' ⟨hh'H, hh'P⟩
      obtain ⟨J', hJ', hx'⟩ := Finset.mem_biUnion.1 hh'P
      obtain ⟨_, _, hJ'p⟩ := Finset.mem_filter.1 hJ'
      obtain ⟨η', hη'R, he⟩ := Finset.mem_image.1 hx'
      have hs1 : Ideal.span {(h' : 𝓞 K) * x} = a * idealOf a x := by
        rw [BoxFourier.span_unit_mul, hxJ]
      have hs2 : Ideal.span {(h' : 𝓞 K) * x} = a * J' := by
        rw [← he]; exact hspan η' J' hJ'p
      have hJJ : J' = idealOf a x := mul_left_cancel₀ ha (hs2.symm.trans hs1)
      rw [hJJ, ← hkey η'] at he
      have he' : η'⁻¹ * u = h' := Units.ext (mul_right_cancel₀ hx0 he)
      have hη' : η' = η := huniq η' ⟨hη'R, by rw [he']; exact hh'H⟩
      rw [← he', hη']


theorem sum_fundamental_indep {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {H : Subgroup (𝓞 K)ˣ}
    {R : Finset (𝓞 K)ˣ} (hR : IsUnitTransversal H R) (X : ℝ) (P P' : Finset (𝓞 K))
    (hP1 : ∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X)
    (hP2 : ∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
      ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P)
    (hP1' : ∀ x ∈ P', x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X)
    (hP2' : ∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
      ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P')
    (F : 𝓞 K → ℂ)
    (hF : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 → F ((h : 𝓞 K) * y) = F y) :
    ∑ x ∈ P, (vonMangoldtA a x : ℂ) * F x = ∑ x ∈ P', (vonMangoldtA a x : ℂ) * F x := by
  rw [sum_fundamental_eq_orbit ha hR X P hP1 hP2 F hF,
    sum_fundamental_eq_orbit ha hR X P' hP1' hP2' F hF]

end ManinKP.Kai
end
end

-- === M72 46: Mathproof.Manin72Full.Kai.BoxCellFund ===
section
section













namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace Finset Module
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]


theorem unitCoord_eq_radLog (x : K) (l : Fin (rank K)) :
    unitCoord K x l = radLog K (fun i => if i = l then (1 : ℝ) else 0) x := by
  rw [radLog_eq_sum_coord, Finset.sum_eq_single l]
  · rw [if_pos rfl, mul_one]
  · intro i _ hi
    rw [if_neg hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ l) h


theorem unitCoord_fundProd_mul (n : Fin (rank K) → ℤ) {x : K} (hx : x ≠ 0) (l : Fin (rank K)) :
    unitCoord K ((((fundProd K n : (𝓞 K)ˣ) : 𝓞 K) : K) * x) l = (n l : ℝ) + unitCoord K x l := by
  rw [unitCoord_eq_radLog, unitCoord_eq_radLog,
    radLog_mul K _ _ _ (BoxFourier.unit_coe_ne_zero _) hx, radLog_fundProd,
    Finset.sum_eq_single l]
  · rw [if_pos rfl, mul_one]
  · intro i _ hi
    rw [if_neg hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ l) h


lemma int_eq_of_window {e : ℕ} (he : 0 < e) {t u u' : ℝ} {n n' : ℤ}
    (h : (e : ℝ) * n + u = (e : ℝ) * n' + u') (hu : u ∈ Set.Ico t (t + e))
    (hu' : u' ∈ Set.Ico t (t + e)) : n = n' := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : (e : ℝ) * ((n : ℝ) - n') < e := by
    have := hu.1
    have := hu'.2
    have e1 : (e : ℝ) * ((n : ℝ) - n') = u' - u := by linarith
    linarith
  have h2 : -(e : ℝ) < (e : ℝ) * ((n : ℝ) - n') := by
    have := hu.2
    have := hu'.1
    have e1 : (e : ℝ) * ((n : ℝ) - n') = u' - u := by linarith
    linarith
  have h3 : ((n : ℝ) - n') < 1 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h4 : (-1 : ℝ) < (n : ℝ) - n' := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h5 : n - n' < 1 := by exact_mod_cast h3
  have h6 : -1 < n - n' := by exact_mod_cast h4
  omega


lemma idealOf_unit_mul {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (h : (𝓞 K)ˣ) {x : 𝓞 K} (hx : x ∈ a) :
    idealOf a ((h : 𝓞 K) * x) = idealOf a x := by
  obtain ⟨J, hJ⟩ := BoxFourier.exists_span_eq_mul hx
  refine idealOf_eq ha ?_
  rw [BoxFourier.span_unit_mul]
  exact span_eq_idealOf hJ


def fundSet (a : Ideal (𝓞 K)) (e M : ℕ) (m : Fin (rank K) → ℤ) (X : ℝ) : Set (𝓞 K) :=
  {x | x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X ∧
    ∀ l, unitCoord K (x : K) l ∈ Set.Ico ((m l : ℝ) / M) ((m l : ℝ) / M + e)}

lemma coe_unit_mul (h : (𝓞 K)ˣ) (x : 𝓞 K) :
    ((((h : 𝓞 K) * x : 𝓞 K)) : K) = ((h : 𝓞 K) : K) * (x : K) := by
  push_cast
  rfl

theorem fundSet_finite {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e : ℕ} (he : 0 < e) (M : ℕ)
    (m : Fin (rank K) → ℤ) (X : ℝ) : (fundSet a e M m X).Finite := by
  obtain ⟨P₀, -, hP2⟩ := exists_fundamental_finset ha (isUnitTransversal_unitPow K he) X
  have hex : ∀ x : 𝓞 K, ∃ h : (𝓞 K)ˣ, x ∈ fundSet a e M m X →
      h ∈ unitPowSubgroup K e ∧ (h : 𝓞 K) * x ∈ P₀ := by
    intro x
    by_cases hx : x ∈ fundSet a e M m X
    · obtain ⟨h, hh, -⟩ := hP2 x hx.1 hx.2.1 hx.2.2.1
      exact ⟨h, fun _ => hh⟩
    · exact ⟨1, fun h => absurd h hx⟩
  choose φ hφ using hex
  refine Set.Finite.of_injOn (f := fun x => (φ x : 𝓞 K) * x) (t := (P₀ : Set (𝓞 K)))
    (fun x hx => (hφ x hx).2) ?_ P₀.finite_toSet
  intro x hx x' hx' hxx
  have hxx' : (φ x : 𝓞 K) * x = (φ x' : 𝓞 K) * x' := hxx
  obtain ⟨n, hn⟩ := (hφ x hx).1
  obtain ⟨n', hn'⟩ := (hφ x' hx').1
  have hx0 : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx.2.1
  have hx0' : (x' : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx'.2.1
  have hnn : n = n' := by
    funext l
    have h1 := unitCoord_fundProd_mul ((e : ℤ) • n) hx0 l
    have h2 := unitCoord_fundProd_mul ((e : ℤ) • n') hx0' l
    have h3 : (((fundProd K ((e : ℤ) • n) : (𝓞 K)ˣ) : 𝓞 K) : K) * (x : K) =
        (((fundProd K ((e : ℤ) • n') : (𝓞 K)ˣ) : 𝓞 K) : K) * (x' : K) := by
      rw [← hn, ← hn', ← coe_unit_mul, ← coe_unit_mul, hxx']
    rw [h3, h2] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast] at h1
    exact int_eq_of_window he (by linarith) (hx.2.2.2 l) (hx'.2.2.2 l)
  have hφφ : φ x = φ x' := by rw [hn, hn', hnn]
  rw [hφφ] at hxx'
  exact mul_left_cancel₀ (Units.ne_zero _) hxx'



noncomputable def fundP (a : Ideal (𝓞 K)) (e M : ℕ) (m : Fin (rank K) → ℤ) (X : ℝ) :
    Finset (𝓞 K) :=
  if h : (fundSet a e M m X).Finite then h.toFinset else ∅

theorem mem_fundP {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e : ℕ} (he : 0 < e) {M : ℕ}
    {m : Fin (rank K) → ℤ} {X : ℝ} {x : 𝓞 K} :
    x ∈ fundP a e M m X ↔
      x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X ∧
        ∀ l, unitCoord K (x : K) l ∈ Set.Ico ((m l : ℝ) / M) ((m l : ℝ) / M + e) := by
  unfold fundP
  rw [dif_pos (fundSet_finite ha he M m X), Set.Finite.mem_toFinset]
  rfl


theorem fundP_hP1 {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e : ℕ} (he : 0 < e) (M : ℕ)
    (m : Fin (rank K) → ℤ) (X : ℝ) :
    ∀ x ∈ fundP a e M m X, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X := fun x hx =>
  have h := (mem_fundP ha he).1 hx
  ⟨h.1, h.2.1, h.2.2.1⟩


theorem fundP_hP2 {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e : ℕ} (he : 0 < e) (M : ℕ)
    (m : Fin (rank K) → ℤ) (X : ℝ) :
    ∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
      ∃! h : (𝓞 K)ˣ, h ∈ unitPowSubgroup K e ∧ (h : 𝓞 K) * x ∈ fundP a e M m X := by
  intro x hxa hx0 hxX
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx0
  have hcoord : ∀ (k : Fin (rank K) → ℤ) (l : Fin (rank K)),
      unitCoord K ((((fundProd K ((e : ℤ) • k) : (𝓞 K)ˣ) : 𝓞 K) * x : 𝓞 K) : K) l =
        (e : ℝ) * (k l : ℝ) + unitCoord K (x : K) l := by
    intro k l
    rw [coe_unit_mul, unitCoord_fundProd_mul _ hxK]
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hmem : ∀ k : Fin (rank K) → ℤ,
      ((fundProd K ((e : ℤ) • k) : (𝓞 K)ˣ) : 𝓞 K) * x ∈ fundP a e M m X ↔
        ∀ l, (e : ℝ) * (k l : ℝ) + unitCoord K (x : K) l ∈
          Set.Ico ((m l : ℝ) / M) ((m l : ℝ) / M + e) := by
    intro k
    rw [mem_fundP ha he]
    constructor
    · rintro ⟨-, -, -, h⟩ l
      rw [← hcoord k l]
      exact h l
    · intro h
      refine ⟨a.mul_mem_left _ hxa, mul_ne_zero (Units.ne_zero _) hx0, ?_, fun l => ?_⟩
      · rw [idealOf_unit_mul ha _ hxa]
        exact hxX
      · rw [hcoord k l]
        exact h l
  set k : Fin (rank K) → ℤ :=
    fun l => ⌈((m l : ℝ) / M - unitCoord K (x : K) l) / e⌉ with hk
  refine ⟨fundProd K ((e : ℤ) • k), ⟨⟨k, rfl⟩, (hmem k).2 fun l => ?_⟩, ?_⟩
  · have h1 : ((m l : ℝ) / M - unitCoord K (x : K) l) / e ≤ (k l : ℝ) := Int.le_ceil _
    have h2 : (k l : ℝ) < ((m l : ℝ) / M - unitCoord K (x : K) l) / e + 1 :=
      Int.ceil_lt_add_one _
    rw [div_le_iff₀ he'] at h1
    have h3 : (k l : ℝ) * e < (m l : ℝ) / M - unitCoord K (x : K) l + e := by
      have := mul_lt_mul_of_pos_right h2 he'
      rw [add_mul, div_mul_cancel₀ _ he'.ne', one_mul] at this
      exact this
    constructor
    · linarith
    · linarith
  · rintro h' ⟨⟨k', rfl⟩, hk'⟩
    have hw' := (hmem k').1 hk'
    have hw : ∀ l, (e : ℝ) * (k l : ℝ) + unitCoord K (x : K) l ∈
        Set.Ico ((m l : ℝ) / M) ((m l : ℝ) / M + e) := by
      intro l
      have h1 : ((m l : ℝ) / M - unitCoord K (x : K) l) / e ≤ (k l : ℝ) := Int.le_ceil _
      have h2 : (k l : ℝ) < ((m l : ℝ) / M - unitCoord K (x : K) l) / e + 1 :=
        Int.ceil_lt_add_one _
      rw [div_le_iff₀ he'] at h1
      have h3 : (k l : ℝ) * e < (m l : ℝ) / M - unitCoord K (x : K) l + e := by
        have := mul_lt_mul_of_pos_right h2 he'
        rw [add_mul, div_mul_cancel₀ _ he'.ne', one_mul] at this
        exact this
      constructor
      · linarith
      · linarith
    have hkk : k' = k := by
      funext l
      exact int_eq_of_window he (by ring) (hw l) (hw' l)
    rw [hkk]

end ManinKP.Kai
end
end

-- === M72 47: Mathproof.Manin72Full.Kai.BoxGlueArc ===
section
section














namespace ManinKP.Kai

open MeasureTheory AddCircle

lemma exists_rep (t : UnitAddCircle) :
    ∃ r : ℝ, ((r : ℝ) : UnitAddCircle) = t ∧ |r| = ‖t‖ ∧ |r| ≤ 1 / 2 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨x - round x, ?_, ?_, abs_sub_round x⟩
  · rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round x, by simp⟩
  · exact (UnitAddCircle.norm_eq).symm

lemma norm_coe_le_abs (x : ℝ) : ‖((x : ℝ) : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  have h := round_le x 0
  simpa using h


theorem four_mul_norm_le_chord (t : UnitAddCircle) : 4 * ‖t‖ ≤ ‖(fourier 1 t : ℂ) - 1‖ := by
  obtain ⟨r, hr, hr1, hr2⟩ := exists_rep t
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → 2 * s ≤ Real.sin (Real.pi * s) := by
    intro s h0 h1
    have h := Real.mul_le_sin (x := Real.pi * s) (by positivity)
      (by nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (Real.pi * s) = 2 * s := by
      field_simp
    rw [e] at h
    exact h
  have hsin : 2 * |r| ≤ |Real.sin (Real.pi * r)| := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h] at hr2 ⊢
      exact (key r h hr2).trans (le_abs_self _)
    · rw [abs_of_nonpos h] at hr2 ⊢
      have h1 := key (-r) (by linarith) hr2
      have e : Real.pi * -r = -(Real.pi * r) := by ring
      rw [e, Real.sin_neg] at h1
      exact h1.trans (neg_le_abs _)
  have hexp : (fourier 1 t : ℂ) = Complex.exp (Complex.I * ((2 * Real.pi * r : ℝ) : ℂ)) := by
    rw [← hr, fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one, ← hr1]
  have e : 2 * Real.pi * r / 2 = Real.pi * r := by ring
  rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

lemma arc_subset_closedBall {a b : ℝ} :
    arc a b ⊆ Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) ((b - a) / 2) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub]
  refine (norm_coe_le_abs _).trans ?_
  rw [abs_le]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma closedBall_subset_arc {a b r : ℝ} (hr : r < (b - a) / 2) :
    Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) r ⊆ arc a b := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  obtain ⟨s, hs, hs1, -⟩ := exists_rep (u - (((a + b) / 2 : ℝ) : UnitAddCircle))
  have hs2 : |s| < (b - a) / 2 := by rw [hs1]; exact lt_of_le_of_lt hu hr
  rw [abs_lt] at hs2
  refine ⟨(a + b) / 2 + s, ⟨by linarith [hs2.1], by linarith [hs2.2]⟩, ?_⟩
  show (((a + b) / 2 + s : ℝ) : UnitAddCircle) = u
  rw [AddCircle.coe_add, hs]
  abel

theorem chordNbhd_arc_outer (δ a b : ℝ) :
    ChordNbhd δ (arc a b)
      (Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) ((b - a) / 2 + δ / 4)) := by
  intro θ hθ u hu
  have h1 := four_mul_norm_le_chord (θ - u)
  have h2 := arc_subset_closedBall hθ
  rw [Metric.mem_closedBall, dist_eq_norm] at h2 ⊢
  have h3 : u - (((a + b) / 2 : ℝ) : UnitAddCircle) =
      (θ - (((a + b) / 2 : ℝ) : UnitAddCircle)) - (θ - u) := by abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem chordNbhd_arc_inner {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ChordNbhd δ
      (Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) ((b - a) / 2 - δ / 2))
      (arc a b) := by
  intro θ hθ u hu
  have h1 := four_mul_norm_le_chord (θ - u)
  refine closedBall_subset_arc (r := (b - a) / 2 - δ / 4) (by linarith) ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hθ ⊢
  have h3 : u - (((a + b) / 2 : ℝ) : UnitAddCircle) =
      (θ - (((a + b) / 2 : ℝ) : UnitAddCircle)) - (θ - u) := by abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem haar_real_closedBall (x : UnitAddCircle) {ε : ℝ} (hε : 0 ≤ ε) :
    (haarAddCircle : Measure UnitAddCircle).real (Metric.closedBall x ε) = min 1 (2 * ε) := by
  have hv : (volume : Measure UnitAddCircle) = haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  have h := AddCircle.volume_closedBall (T := (1 : ℝ)) (x := x) ε
  rw [Measure.real, ← hv, h, ENNReal.toReal_ofReal (le_min zero_le_one (by linarith))]

lemma measurableSet_closedBall_circle (x : UnitAddCircle) (ε : ℝ) :
    MeasurableSet (Metric.closedBall x ε) :=
  Metric.isClosed_closedBall.measurableSet

end ManinKP.Kai
end
end

-- === M72 48: Mathproof.Manin72Full.Kai.BoxCellLevel ===
section
section














namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace Finset Module
open MeasureTheory
open scoped Classical



section general

variable {K : Type*} [Field K] [NumberField K]

lemma mem_idealsUpTo_iff {X : ℝ} {J : Ideal (𝓞 K)} :
    J ∈ idealsUpTo K X ↔ Ideal.absNorm J ≤ ⌊X⌋₊ := by
  unfold idealsUpTo
  simp

lemma idealOf_mem_idealsUpTo_iff {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {x : 𝓞 K} (hx : x ∈ a) {X : ℝ}
    (hX : 0 ≤ X) :
    idealOf a x ∈ idealsUpTo K X ↔
      |((Algebra.norm ℚ (x : K) : ℚ) : ℝ)| ≤ X * (Ideal.absNorm a : ℝ) := by
  obtain ⟨J, hJ⟩ := BoxFourier.exists_span_eq_mul hx
  have hs := span_eq_idealOf hJ
  have hN : (Ideal.absNorm (Ideal.span {x}) : ℝ) = |((Algebra.norm ℚ (x : K) : ℚ) : ℝ)| := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int, Rat.cast_intCast, Int.cast_abs]
  have hNa : (0 : ℝ) < Ideal.absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha)
  have hN' : |((Algebra.norm ℚ (x : K) : ℚ) : ℝ)| =
      (Ideal.absNorm a : ℝ) * (Ideal.absNorm (idealOf a x) : ℝ) := by
    rw [← hN, hs, map_mul, Nat.cast_mul]
  rw [mem_idealsUpTo_iff, Nat.le_floor_iff hX, hN', mul_comm X]
  constructor
  · intro h
    exact mul_le_mul_of_nonneg_left h hNa.le
  · intro h
    exact le_of_mul_le_mul_left h hNa


lemma mem_fundP_of_mem_polarCell {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e M : ℕ} (he : 0 < e)
    (hM : 0 < M) {X Y₁ : ℝ} (hX : 0 ≤ X) {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ} {x : 𝓞 K}
    (hxa : x ∈ a) (hx0 : x ≠ 0)
    (h : mixedEmbedding K (x : K) ∈ polarCell K M Y₁ (X * (Ideal.absNorm a : ℝ)) sg κ m) :
    x ∈ fundP a e M m X := by
  have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx0
  obtain ⟨⟨-, hN⟩, -, -, hu⟩ := (mixedEmbedding_mem_polarCell_iff hxK).1 h
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine (mem_fundP ha he).2 ⟨hxa, hx0, (idealOf_mem_idealsUpTo_iff ha hxa hX).2 ?_,
    fun l => ⟨(hu l).1, lt_of_lt_of_le (hu l).2 ?_⟩⟩
  · simpa using hN
  · rw [add_div]
    have h1 : (1 : ℝ) / M ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hMr
    linarith

end general



section families

variable (K : Type*) [Field K] [NumberField K]


noncomputable abbrev dR_box : ℕ := Fintype.card {w : InfinitePlace K // IsReal w}


noncomputable abbrev dT : ℕ :=
  Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))


noncomputable def sgF (sg : {w : InfinitePlace K // IsReal w} → ℤˣ) : Fin (dR_box K) → ℤ :=
  fun j => ((sg ((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm j) : ℤˣ) : ℤ)


noncomputable def cellLo (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K) → ℝ :=
  Sum.elim (fun v => (κ v : ℝ) / M) (fun l => (m l : ℝ) / ((M : ℝ) * e))


noncomputable def cellHi (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K) → ℝ :=
  Sum.elim (fun v => ((κ v : ℝ) + 1) / M) (fun l => ((m l : ℝ) + 1) / ((M : ℝ) * e))


noncomputable def cellLen (e M : ℕ) :
    {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K) → ℝ :=
  Sum.elim (fun _ => 1 / (M : ℝ)) (fun _ => 1 / ((M : ℝ) * e))


noncomputable def cellS (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) : Fin (dT K) → Set UnitAddCircle :=
  fun j => arc
    (cellLo K e M κ m
      ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j))
    (cellHi K e M κ m
      ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j))


noncomputable def cellSp (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) (δ : ℝ) : Fin (dT K) → Set UnitAddCircle :=
  fun j => Metric.closedBall
    ((((cellLo K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) +
      cellHi K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)) / 2 :
        ℝ)) : UnitAddCircle)
    ((cellHi K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) -
      cellLo K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)) / 2 +
      δ / 4)


noncomputable def cellSm (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) (δ : ℝ) : Fin (dT K) → Set UnitAddCircle :=
  fun j => Metric.closedBall
    ((((cellLo K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) +
      cellHi K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)) / 2 :
        ℝ)) : UnitAddCircle)
    ((cellHi K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) -
      cellLo K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)) / 2 -
      δ / 2)


noncomputable def cellL (e M : ℕ) : ℝ :=
  (1 / (M : ℝ)) ^ Fintype.card {w : InfinitePlace K // IsComplex w} *
    (1 / ((M : ℝ) * e)) ^ rank K

variable {K}

lemma cellHi_sub_cellLo (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) (s : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)) :
    cellHi K e M κ m s - cellLo K e M κ m s = cellLen K e M s := by
  rcases s with v | l
  · show ((κ v : ℝ) + 1) / M - (κ v : ℝ) / M = 1 / (M : ℝ)
    ring
  · show ((m l : ℝ) + 1) / ((M : ℝ) * e) - (m l : ℝ) / ((M : ℝ) * e) = 1 / ((M : ℝ) * e)
    ring

lemma prod_cellLen (e M : ℕ) :
    ∏ j : Fin (dT K), cellLen K e M
      ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) =
      cellL K e M := by
  rw [Equiv.prod_comp
    (Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
    (cellLen K e M), Fintype.prod_sum_type]
  unfold cellL
  congr 1
  · show ∏ _v : {w : InfinitePlace K // IsComplex w}, (1 / (M : ℝ)) = _
    rw [Finset.prod_const, Finset.card_univ]
  · show ∏ _l : Fin (rank K), (1 / ((M : ℝ) * e)) = _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma cellLen_bounds {e M : ℕ} (he : 0 < e) (hM : 0 < M) {δ η : ℝ} (hδ : 0 < δ)
    (hδη : δ * ((M : ℝ) * e) ≤ η)
    (s : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)) :
    0 < cellLen K e M s ∧ cellLen K e M s ≤ 1 ∧ δ ≤ η * cellLen K e M s := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hMe : (1 : ℝ) ≤ (M : ℝ) * e := by nlinarith
  rcases s with v | l
  · show 0 < 1 / (M : ℝ) ∧ 1 / (M : ℝ) ≤ 1 ∧ δ ≤ η * (1 / (M : ℝ))
    refine ⟨one_div_pos.2 (by linarith), ?_, ?_⟩
    · rw [div_le_one (by linarith)]
      exact hMr
    · rw [mul_one_div, le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ M))
        (by linarith : (0 : ℝ) ≤ (e : ℝ) - 1)]
  · show 0 < 1 / ((M : ℝ) * e) ∧ 1 / ((M : ℝ) * e) ≤ 1 ∧ δ ≤ η * (1 / ((M : ℝ) * e))
    refine ⟨one_div_pos.2 (by linarith), ?_, ?_⟩
    · rw [div_le_one (by linarith)]
      exact hMe
    · rw [mul_one_div, le_div_iff₀ (by linarith)]
      exact hδη

lemma haar_outer_le {a b δ η : ℝ} (hδ : 0 ≤ δ) (hab : 0 ≤ b - a) (h : δ ≤ η * (b - a)) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      (Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) ((b - a) / 2 + δ / 4)) ≤
      (b - a) * (1 + η / 2) := by
  rw [haar_real_closedBall _ (by linarith)]
  refine (min_le_right _ _).trans ?_
  nlinarith

lemma haar_inner_ge {a b δ η : ℝ} (hab : 0 ≤ b - a) (hab1 : b - a ≤ 1) (hη0 : 0 ≤ η)
    (hη : η ≤ 1) (h : δ ≤ η * (b - a)) :
    (b - a) * (1 - η) ≤ (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      (Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) ((b - a) / 2 - δ / 2)) := by
  have h1 := mul_nonneg (sub_nonneg.2 hη) hab
  have h2 := mul_nonneg hη0 hab
  rw [haar_real_closedBall _ (by nlinarith)]
  refine le_min ?_ ?_
  · nlinarith
  · nlinarith

lemma prod_cellSp_le {e M : ℕ} (he : 0 < e) (hM : 0 < M) {δ η : ℝ} (hδ : 0 < δ)
    (hδη : δ * ((M : ℝ) * e) ≤ η) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) :
    ∏ j, (AddCircle.haarAddCircle : Measure UnitAddCircle).real (cellSp K e M κ m δ j) ≤
      (1 + η / 2) ^ dT K * cellL K e M := by
  have hstep : ∀ j : Fin (dT K),
      (AddCircle.haarAddCircle : Measure UnitAddCircle).real (cellSp K e M κ m δ j) ≤
        cellLen K e M
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) *
          (1 + η / 2) := by
    intro j
    obtain ⟨h0, -, h2⟩ := cellLen_bounds (K := K) he hM hδ hδη
      ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)
    rw [← cellHi_sub_cellLo e M κ m] at h0 h2 ⊢
    exact haar_outer_le hδ.le h0.le h2
  calc ∏ j, (AddCircle.haarAddCircle : Measure UnitAddCircle).real (cellSp K e M κ m δ j)
      ≤ ∏ j : Fin (dT K), cellLen K e M
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) *
          (1 + η / 2) :=
        Finset.prod_le_prod (fun j _ => measureReal_nonneg) (fun j _ => hstep j)
    _ = (1 + η / 2) ^ dT K * cellL K e M := by
        rw [Finset.prod_mul_distrib, prod_cellLen, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_comm]

lemma prod_cellSm_ge {e M : ℕ} (he : 0 < e) (hM : 0 < M) {δ η : ℝ} (hδ : 0 < δ)
    (hδη : δ * ((M : ℝ) * e) ≤ η) (hη : η ≤ 1)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    (1 - η) ^ dT K * cellL K e M ≤
      ∏ j, (AddCircle.haarAddCircle : Measure UnitAddCircle).real (cellSm K e M κ m δ j) := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hδη
  have hstep : ∀ j : Fin (dT K),
      cellLen K e M
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) *
          (1 - η) ≤
        (AddCircle.haarAddCircle : Measure UnitAddCircle).real (cellSm K e M κ m δ j) := by
    intro j
    obtain ⟨h0, h1, h2⟩ := cellLen_bounds (K := K) he hM hδ hδη
      ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)
    rw [← cellHi_sub_cellLo e M κ m] at h0 h1 h2 ⊢
    exact haar_inner_ge h0.le h1 hη0 hη h2
  calc (1 - η) ^ dT K * cellL K e M
      = ∏ j : Fin (dT K), cellLen K e M
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) *
          (1 - η) := by
        rw [Finset.prod_mul_distrib, prod_cellLen, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_comm]
    _ ≤ _ := Finset.prod_le_prod
        (fun j _ => mul_nonneg (cellLen_bounds (K := K) he hM hδ hδη _).1.le (by linarith))
        (fun j _ => hstep j)



lemma card_real_eq : Fintype.card {w : InfinitePlace K // IsReal w} = nrRealPlaces K :=
  @Fintype.card_congr _ _ _ _ (Equiv.refl _)

lemma card_complex_eq : Fintype.card {w : InfinitePlace K // IsComplex w} = nrComplexPlaces K :=
  @Fintype.card_congr _ _ _ _ (Equiv.refl _)

lemma dT_eq : dT K = nrComplexPlaces K + rank K := by
  show Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)) = _
  rw [Fintype.card_sum, Fintype.card_fin, card_complex_eq]

lemma sum_size_unitU : ∑ j, (unitU K j).size = (nrRealPlaces K : ℝ) := by
  have h : ∀ j, (unitU K j).size = 1 := fun j => size_kType K _
  calc ∑ j, (unitU K j).size = ∑ _j : Fin (dR_box K), (1 : ℝ) := Finset.sum_congr rfl fun j _ => h j
    _ = (dR_box K : ℝ) := by simp
    _ = (nrRealPlaces K : ℝ) := congrArg (fun n : ℕ => (n : ℝ)) card_real_eq

lemma sum_size_unitT_le {e : ℕ} (he : 0 < e) : ∑ j, (unitT K e j).size ≤ unitCharBound K := by
  have h1 : ∑ j, (unitT K e j).size =
      ∑ s : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K), (unitTs K e s).size :=
    Equiv.sum_comp
      (Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
      (fun s => (unitTs K e s).size)
  have h2 : ∀ w : InfinitePlace K, (angType K w).size ≤ 1 + (radType K (fun i =>
      -Complex.arg (w.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)))).size := by
    intro w
    unfold angType
    refine (InfType.size_add_le _ _).trans ?_
    rw [size_kType]
  have e1 : ∑ w ∈ (Finset.univ : Finset {w : InfinitePlace K // IsComplex w}).map
        (Function.Embedding.subtype _), (angType K w).size =
      ∑ v : {w : InfinitePlace K // IsComplex w}, (angType K v.1).size :=
    Finset.sum_map _ _ _
  have h3 : ∑ v : {w : InfinitePlace K // IsComplex w}, (angType K v.1).size ≤
      ∑ w : InfinitePlace K, (angType K w).size := by
    rw [← e1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun w _ _ => (angType K w).size_nonneg)
  have h4 : ∑ v : {w : InfinitePlace K // IsComplex w}, (unitTs K e (Sum.inl v)).size =
      ∑ v : {w : InfinitePlace K // IsComplex w}, (angType K v.1).size :=
    Finset.sum_congr rfl fun v _ => rfl
  have h5 : ∑ l : Fin (rank K), (unitTs K e (Sum.inr l)).size ≤
      ∑ l : Fin (rank K), (radType K (fun i => if i = l then 2 * Real.pi else 0)).size :=
    Finset.sum_le_sum fun l _ => size_radChar_le K he l
  rw [h1, Fintype.sum_sum_type, h4]
  unfold unitCharBound
  exact add_le_add (h3.trans (Finset.sum_le_sum fun w _ => h2 w)) h5




theorem fundP_cond_iff {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e M : ℕ} (he : 0 < e) (hM : 0 < M)
    {X : ℝ} (hX : 0 ≤ X) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) {x : 𝓞 K}
    (hx : x ∈ fundP a e M m X) :
    ((∀ j, (unitU K j).eval (x : K) = ((sgF K sg j : ℤ) : ℂ)) ∧
        ∀ j, (unitT K e j).angle (x : K) ∈ cellS K e M κ m j) ↔
      mixedEmbedding K (x : K) ∈ polarCell K M 0 (X * (Ideal.absNorm a : ℝ)) sg κ m := by
  obtain ⟨hxa, hx0, hxX, hw⟩ := (mem_fundP ha he).1 hx
  have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx0
  have hpos : (0 : ℝ) < |((Algebra.norm ℚ (x : K) : ℚ) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast (Algebra.norm_ne_zero_iff.2 hxK))
  have hle := (idealOf_mem_idealsUpTo_iff ha hxa hX).1 hxX
  have h1 : (∀ j, (unitU K j).eval (x : K) = ((sgF K sg j : ℤ) : ℂ)) ↔
      ∀ w : {w : InfinitePlace K // IsReal w},
        (kType K w.1).eval (x : K) = (((sg w : ℤ)) : ℂ) := by
    constructor
    · intro h w
      have h' : (kType K (((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm
          ((Fintype.equivFin {w : InfinitePlace K // IsReal w}) w))).1).eval (x : K) =
          (((sg ((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm
            ((Fintype.equivFin {w : InfinitePlace K // IsReal w}) w)) : ℤˣ) : ℤ) : ℂ) :=
        h ((Fintype.equivFin {w : InfinitePlace K // IsReal w}) w)
      rw [Equiv.symm_apply_apply] at h'
      exact h'
    · intro h j
      exact h _
  have h2 : (∀ j, (unitT K e j).angle (x : K) ∈ cellS K e M κ m j) ↔
      (∀ v : {w : InfinitePlace K // IsComplex w},
        (angType K v.1).angle (x : K) ∈ arc ((κ v : ℝ) / M) (((κ v : ℝ) + 1) / M)) ∧
      ∀ l : Fin (rank K), (radChar K e l).angle (x : K) ∈
        arc ((m l : ℝ) / ((M : ℝ) * e)) (((m l : ℝ) + 1) / ((M : ℝ) * e)) := by
    constructor
    · intro h
      refine ⟨fun v => ?_, fun l => ?_⟩
      · have h' : (unitTs K e
            ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                (Sum.inl v)))).angle (x : K) ∈
            arc (cellLo K e M κ m
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
                ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                  (Sum.inl v))))
              (cellHi K e M κ m
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
                ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                  (Sum.inl v)))) :=
          h ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
            (Sum.inl v))
        rw [Equiv.symm_apply_apply] at h'
        exact h'
      · have h' : (unitTs K e
            ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                (Sum.inr l)))).angle (x : K) ∈
            arc (cellLo K e M κ m
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
                ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                  (Sum.inr l))))
              (cellHi K e M κ m
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
                ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                  (Sum.inr l)))) :=
          h ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
            (Sum.inr l))
        rw [Equiv.symm_apply_apply] at h'
        exact h'
    · rintro ⟨hc, hr⟩ j
      show (unitTs K e
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
            j)).angle (x : K) ∈
        arc (cellLo K e M κ m
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j))
          (cellHi K e M κ m
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j))
      rcases (Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j
        with v | l
      · exact hc v
      · exact hr l
  have h3 : ∀ l : Fin (rank K), ((radChar K e l).angle (x : K) ∈
        arc ((m l : ℝ) / ((M : ℝ) * e)) (((m l : ℝ) + 1) / ((M : ℝ) * e)) ↔
      unitCoord K (x : K) l ∈ Set.Ico ((m l : ℝ) / M) (((m l : ℝ) + 1) / M)) :=
    fun l => radChar_angle_mem_iff he hM l (x : K) (m l) (hw l)
  rw [mixedEmbedding_mem_polarCell_iff hxK, h1, h2]
  constructor
  · rintro ⟨hs, hc, hr⟩
    exact ⟨⟨by simpa using hpos, by simpa using hle⟩, hs, hc, fun l => (h3 l).1 (hr l)⟩
  · rintro ⟨-, hs, hc, hu⟩
    exact ⟨hs, hc, fun l => (h3 l).2 (hu l)⟩

lemma weight_eq {Λ : ℝ} {p q q' r : Prop} {d1 d1' : Decidable p} {d2 : Decidable q}
    {d3 : Decidable q'} {d4 : Decidable r} (h : (q ∧ q') ↔ r) :
    Λ * @ite ℝ p d1 1 0 * @ite ℝ q d2 1 0 * @ite ℝ q' d3 1 0 =
      Λ * @ite ℝ p d1' 1 0 * @ite ℝ r d4 1 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hq' : q' <;> by_cases hr : r <;>
    simp_all

end families



section level

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


noncomputable def cellW {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) (M : ℕ)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) (X : ℝ)
    (x : 𝓞 K) : ℝ :=
  vonMangoldtA a x * (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
    (if mixedEmbedding K (x : K) ∈ polarCell K M 0 (X * (Ideal.absNorm a : ℝ)) sg κ m
      then 1 else 0)


noncomputable def cellT {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) (M : ℕ)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) (X : ℝ) : ℝ :=
  ∑ x ∈ fundP a (unitExp_box K q) M m X, cellW β q c M sg κ m X x

end level




theorem cell_level (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → 0 ≤ X → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log X ^ B →
      ∀ M : ℕ, 0 < M → ∀ NF : ℕ, 0 < NF →
        (nrRealPlaces K : ℝ) + (NF : ℝ) * unitCharBound K ≤ Real.log X ^ B →
      ∀ δ η : ℝ, 0 < δ → 4 / ((NF : ℝ) * δ ^ 2) ≤ 1 →
        δ * ((M : ℝ) * (unitExp_box K q : ℕ)) ≤ η → η ≤ 1 →
      ∀ (c : ι → ℤ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
        (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ),
      ∃ G : ℝ, 0 ≤ G ∧
        (1 - 4 / ((NF : ℝ) * δ ^ 2)) ^ dT K * cellT β q c M sg κ m X ≤
          (1 + η / 2) ^ dT K * cellL K (unitExp_box K q) M *
              ((1 / 2 : ℝ) ^ dR_box K * cellMain β q c (unitTransversal K (unitExp_box K q)) X) +
            C * ((unitTransversal K (unitExp_box K q)).card : ℝ) * (NF : ℝ) ^ dT K * X *
              Real.log X ^ (-A) ∧
        (1 - η) ^ dT K * cellL K (unitExp_box K q) M *
              ((1 / 2 : ℝ) ^ dR_box K * cellMain β q c (unitTransversal K (unitExp_box K q)) X) -
            C * ((unitTransversal K (unitExp_box K q)).card : ℝ) * (NF : ℝ) ^ dT K * X *
              Real.log X ^ (-A) ≤
          cellT β q c M sg κ m X + 4 / ((NF : ℝ) * δ ^ 2) * G ∧
        (1 - 4 / ((NF : ℝ) * δ ^ 2)) ^ dT K * G ≤
          (1 / 2 : ℝ) ^ dR_box K * cellMain β q c (unitTransversal K (unitExp_box K q)) X +
            C * ((unitTransversal K (unitExp_box K q)).card : ℝ) * (NF : ℝ) ^ dT K * X *
              Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := signed_sharp_cell_sum hH K a ha β A B hA hB
  refine ⟨C, X₀, hC, fun X hX hX0 q hq hqB M hM NF hNF hsize δ η hδ hε hδη hη c sg κ m => ?_⟩
  have he : 0 < unitExp_box K q := unitExp_pos K hq
  have hNs : (∑ j, (unitU K j).size) + (NF : ℝ) * ∑ j, (unitT K (unitExp_box K q) j).size ≤
      Real.log X ^ B := by
    rw [sum_size_unitU]
    refine le_trans ?_ hsize
    have h1 := sum_size_unitT_le (K := K) he
    have h2 : (0 : ℝ) ≤ NF := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    linarith
  have hsgF : ∀ j, sgF K sg j = 1 ∨ sgF K sg j = -1 := by
    intro j
    unfold sgF
    rcases Int.units_eq_one_or
      (sg ((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm j)) with h1 | h1
    · left; rw [h1]; rfl
    · right; rw [h1]; rfl
  obtain ⟨k1, k2, k3⟩ := h X hX q hq hqB (unitPowSubgroup K (unitExp_box K q))
    (unitTransversal K (unitExp_box K q)) (isUnitTransversal_unitPow K he) (unitPow_congr K q) c
    (dR_box K) (dT K) (unitU K) (unitT K (unitExp_box K q))
    (fun j h hh => unitU_trivial (even_unitExp K q) j h hh)
    (fun j h hh => unitT_trivial he j h hh)
    (fun j x hx => unitU_eval_sign j x hx)
    (fun As mm hh => unit_family_independent he As mm hh) NF hNF hNs
    (fundP a (unitExp_box K q) M m X) (fundP_hP1 ha he M m X) (fundP_hP2 ha he M m X)
    (sgF K sg) hsgF δ hδ hε
    (cellSm K (unitExp_box K q) M κ m δ) (cellS K (unitExp_box K q) M κ m)
    (cellSp K (unitExp_box K q) M κ m δ)
    (fun j => measurableSet_closedBall_circle _ _)
    (fun j => measurableSet_closedBall_circle _ _)
    (fun j => chordNbhd_arc_inner hδ _ _) (fun j => chordNbhd_arc_outer δ _ _)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑ x ∈ fundP a (unitExp_box K q) M m X,
      signW β q c (unitU K) (sgF K sg) x := ⟨_, rfl⟩
  rw [← hG] at k2 k3
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact Finset.sum_nonneg fun x _ => signW_nonneg β q c _ _ x
  have hT' : ∀ f : 𝓞 K → ℝ,
      (∀ x ∈ fundP a (unitExp_box K q) M m X, f x = cellW β q c M sg κ m X x) →
      ∑ x ∈ fundP a (unitExp_box K q) M m X, f x = cellT β q c M sg κ m X := by
    intro f hf
    unfold cellT
    exact Finset.sum_congr rfl hf
  have hpt : ∀ (D : ∀ x : 𝓞 K, Decidable
      (∀ j, (unitT K (unitExp_box K q) j).angle (x : K) ∈ cellS K (unitExp_box K q) M κ m j)),
      ∀ x ∈ fundP a (unitExp_box K q) M m X,
      signW β q c (unitU K) (sgF K sg) x *
        @ite ℝ (∀ j, (unitT K (unitExp_box K q) j).angle (x : K) ∈
          cellS K (unitExp_box K q) M κ m j) (D x) 1 0 = cellW β q c M sg κ m X x := by
    intro D x hx
    unfold signW cellW
    exact weight_eq (fundP_cond_iff ha he hM hX0 sg κ m hx)
  have hT'' : ∀ (D : ∀ x : 𝓞 K, Decidable
      (∀ j, (unitT K (unitExp_box K q) j).angle (x : K) ∈ cellS K (unitExp_box K q) M κ m j)),
      ∑ x ∈ fundP a (unitExp_box K q) M m X, signW β q c (unitU K) (sgF K sg) x *
        @ite ℝ (∀ j, (unitT K (unitExp_box K q) j).angle (x : K) ∈
          cellS K (unitExp_box K q) M κ m j) (D x) 1 0 = cellT β q c M sg κ m X :=
    fun D => hT' _ (hpt D)
  rw [hT''] at k1 k2
  have hMn0 : 0 ≤ (1 / 2 : ℝ) ^ dR_box K *
      cellMain β q c (unitTransversal K (unitExp_box K q)) X :=
    mul_nonneg (by positivity) (cellMain_nonneg β q c _ hX0)
  have hP := mul_le_mul_of_nonneg_right (prod_cellSp_le (K := K) he hM hδ hδη κ m) hMn0
  have hQ := mul_le_mul_of_nonneg_right (prod_cellSm_ge (K := K) he hM hδ hδη hη κ m) hMn0
  exact ⟨G, hG0, by linarith, by linarith, k3⟩

end ManinKP.Kai
end
end

-- === M72 49: Mathproof.Manin72Full.Kai.BoxCellMain ===
section
section













namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace Finset Module
open MeasureTheory
open scoped Classical



lemma pow_sub_one_le (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 + s) ^ d - 1 ≤ d * s * (1 + s) ^ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ (1 + s) ^ n := one_le_pow₀ (by linarith)
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + s)
    have h2 := mul_nonneg hs (sub_nonneg.2 hp)
    have h3 := mul_nonneg (mul_nonneg hs hs) (by linarith : (0 : ℝ) ≤ (1 + s) ^ n)
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [pow_succ]
    push_cast
    nlinarith

lemma one_sub_pow_le (d : ℕ) {η : ℝ} (hη : η ≤ 1) : 1 - (1 - η) ^ d ≤ d * η := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -η by linarith) d
  have e : (1 + -η) = 1 - η := by ring
  rw [e] at h
  linarith


lemma pu_sub_v_le (d : ℕ) {ε η : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hη0 : 0 ≤ η) (hη : η ≤ 1) :
    ((1 - ε) ^ d)⁻¹ * (1 + η / 2) ^ d - (1 - η) ^ d ≤ 3 ^ (d + 1) * d * (η + ε) ∧
      1 ≤ ((1 - ε) ^ d)⁻¹ ∧ ((1 - ε) ^ d)⁻¹ ≤ 2 ^ d := by
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (1 - ε)⁻¹ := ⟨_, rfl⟩
  have hρ : ρ * (1 - ε) = 1 := by rw [hρdef]; exact inv_mul_cancel₀ h1ε.ne'
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; exact (inv_pos.2 h1ε).le
  have hρ1 : 1 ≤ ρ := by nlinarith [mul_nonneg hρ0 hε0]
  have hρ2 : ρ ≤ 2 := by nlinarith [mul_nonneg hρ0 (by linarith : (0 : ℝ) ≤ 1 / 2 - ε)]
  have hinv : ((1 - ε) ^ d)⁻¹ = ρ ^ d := by rw [hρdef, inv_pow]
  rw [hinv]
  refine ⟨?_, one_le_pow₀ hρ1, pow_le_pow_left₀ hρ0 hρ2 d⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = ρ * (1 + η / 2) - 1 := ⟨_, rfl⟩
  have hs_eq : s = ρ * (η / 2 + ε) := by rw [hsdef]; linear_combination hρ
  have hs0 : 0 ≤ s := by rw [hs_eq]; exact mul_nonneg hρ0 (by linarith)
  have hs2 : s ≤ η + 2 * ε := by
    rw [hs_eq]
    have := mul_le_mul_of_nonneg_right hρ2 (by linarith : (0 : ℝ) ≤ η / 2 + ε)
    linarith
  have hmul : ρ ^ d * (1 + η / 2) ^ d = (1 + s) ^ d := by
    rw [← mul_pow, hsdef]
    congr 1
    ring
  rw [hmul]
  have B1 := pow_sub_one_le d hs0
  have h3 : (1 + s) ^ d ≤ 3 ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3d : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have B1' : (d : ℝ) * s * (1 + s) ^ d ≤ d * (η + 2 * ε) * 3 ^ d :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs2 hd0) h3 (pow_nonneg (by linarith) d)
      (mul_nonneg hd0 (by linarith))
  have B2 := one_sub_pow_le d hη
  have f1 := mul_nonneg (sub_nonneg.2 h3d) (mul_nonneg hd0 hη0)
  have f2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ d) (mul_nonneg hd0 hε0)
  have f3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ d) (mul_nonneg hd0 hη0)
  rw [pow_succ]
  linarith


lemma window_sub_bound {T₁ T₂ G₁ G₂ L M₁ M₂ E₁ E₂ E u v r p ε : ℝ}
    (hpr : p * r = 1) (hp : 1 ≤ p) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hM12 : M₁ ≤ M₂)
    (hv1 : v ≤ 1) (hu : 1 ≤ u) (hE1 : E₁ ≤ E) (hE2 : E₂ ≤ E)
    (a₁ : r * T₁ ≤ u * L * M₁ + E₁) (b₁ : v * L * M₁ - E₁ ≤ T₁ + ε * G₁)
    (c₁ : r * G₁ ≤ M₁ + E₁)
    (a₂ : r * T₂ ≤ u * L * M₂ + E₂) (b₂ : v * L * M₂ - E₂ ≤ T₂ + ε * G₂)
    (c₂ : r * G₂ ≤ M₂ + E₂) :
    |T₂ - T₁ - L * (M₂ - M₁)| ≤
      (p * u - v) * (L * M₂) + ε * p * M₂ + (p + 1 + ε * p) * E := by
  have hp0 : 0 ≤ p := by linarith
  have inv : ∀ {x y : ℝ}, r * x ≤ y → x ≤ p * y := by
    intro x y h
    have h1 := mul_le_mul_of_nonneg_left h hp0
    have h2 : p * (r * x) = x := by rw [← mul_assoc, hpr, one_mul]
    linarith
  have hT1 := inv a₁
  have hT2 := inv a₂
  have hG1 := inv c₁
  have hG2 := inv c₂
  have hεp : 0 ≤ ε * p := mul_nonneg hε hp0
  have f2 := mul_le_mul_of_nonneg_left hE2 hp0
  have f2' := mul_le_mul_of_nonneg_left hE1 hp0
  have f3 := mul_le_mul_of_nonneg_left hG1 hε
  have f3' := mul_le_mul_of_nonneg_left hG2 hε
  have f4 := mul_le_mul_of_nonneg_left hM12 hεp
  have f5 := mul_le_mul_of_nonneg_left hE1 hεp
  have f5' := mul_le_mul_of_nonneg_left hE2 hεp
  have f6 := mul_le_mul_of_nonneg_left hM12 (mul_nonneg (sub_nonneg.2 hv1) hL)
  have hpu : 1 ≤ p * u := by nlinarith
  have f7 := mul_le_mul_of_nonneg_left hM12 (mul_nonneg (sub_nonneg.2 hpu) hL)
  rw [abs_le]
  constructor
  · linarith
  · linarith

lemma weight_sub {Λ : ℝ} {p A B C : Prop} {dp dp' : Decidable p} {dA : Decidable A}
    {dB : Decidable B} {dC : Decidable (p ∧ C)} (h : A ↔ B ∨ C) (h' : ¬(B ∧ C)) :
    Λ * @ite ℝ p dp 1 0 * @ite ℝ A dA 1 0 - Λ * @ite ℝ p dp' 1 0 * @ite ℝ B dB 1 0 =
      @ite ℝ (p ∧ C) dC Λ 0 := by
  by_cases hp : p <;> by_cases hB : B <;> by_cases hC : C <;> simp_all

lemma frac_bound {w i g h : ℝ} (hw : 0 ≤ w) (hi0 : 0 ≤ i) (hi : i / g ≤ 1) (hg : 0 ≤ g)
    (hh : 1 ≤ h) : 0 ≤ w * i / g / h ∧ w * i / g / h ≤ w := by
  have h1 : 0 ≤ i / g := div_nonneg hi0 hg
  have e : w * i / g / h = w * (i / g) / h := by ring
  rw [e]
  refine ⟨div_nonneg (mul_nonneg hw h1) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hw (sub_nonneg.2 hi), mul_nonneg hw (sub_nonneg.2 hh)]

section field

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]




noncomputable def cellJ {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) : ℝ :=
  (1 / 2 : ℝ) ^ dR_box K * cellMain β q c (unitTransversal K 1) 1

lemma cellMn_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) (e : ℕ) (X : ℝ) :
    (1 / 2 : ℝ) ^ dR_box K * cellMain β q c (unitTransversal K e) X =
      (e : ℝ) ^ rank K * cellJ β q c * X := by
  unfold cellJ cellMain
  rw [card_unitTransversal, card_unitTransversal]
  push_cast
  ring

lemma cellJ_bounds {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    0 ≤ cellJ β q c ∧ cellJ β q c ≤ (torsionOrder K : ℝ) := by
  have hw : (0 : ℝ) ≤ torsionOrder K := Nat.cast_nonneg _
  have hh : (1 : ℝ) ≤ classNumber K := by exact_mod_cast (classNumber_pos K)
  have hhalf0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ dR_box K := by positivity
  have hhalf1 : (1 / 2 : ℝ) ^ dR_box K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcm : 0 ≤ cellMain β q c (unitTransversal K 1) 1 ∧
      cellMain β q c (unitTransversal K 1) 1 ≤ torsionOrder K := by
    unfold cellMain
    rw [card_unitTransversal]
    simp only [one_pow, mul_one]
    refine frac_bound hw ?_ ?_ (Nat.cast_nonneg _) hh
    · split_ifs <;> norm_num
    · rcases Nat.eq_zero_or_pos (genGrid β q).card with h0 | h0
      · rw [h0]
        simp
      · have h1 : (1 : ℝ) ≤ (genGrid β q).card := by exact_mod_cast h0
        rw [div_le_one (by linarith)]
        split_ifs <;> linarith
  unfold cellJ
  refine ⟨mul_nonneg hhalf0 hcm.1, ?_⟩
  have := mul_le_mul hhalf1 hcm.2 hcm.1 zero_le_one
  linarith

lemma cellL_nonneg (e M : ℕ) : 0 ≤ cellL K e M := by
  unfold cellL
  positivity

lemma cellL_mul_pow {e M : ℕ} (he : 0 < e) :
    cellL K e M * (e : ℝ) ^ rank K = 1 / (M : ℝ) ^ dT K := by
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hd : dT K = Fintype.card {w : InfinitePlace K // IsComplex w} + rank K := by
    show Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)) = _
    rw [Fintype.card_sum, Fintype.card_fin]
  have h1 : (1 / ((M : ℝ) * e)) ^ rank K * (e : ℝ) ^ rank K = (1 / (M : ℝ)) ^ rank K := by
    rw [← mul_pow]
    congr 1
    rw [one_div, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ he', mul_one]
  unfold cellL
  rw [mul_assoc, h1, ← pow_add, one_div_pow, hd]



lemma coordMap_surjective {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Function.Surjective (coordMap β) := by
  classical
  set I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
    FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ with hI
  let b : Basis ι ℤ (mixedEmbedding.idealLattice K I) := β.map (idealLatticeEquiv a ha)
  have hfun : ∀ y, coordMap β y =
      (b.ofZLatticeBasis ℝ (mixedEmbedding.idealLattice K I)).equivFun.symm y := by
    intro y
    rw [Basis.equivFun_symm_apply]
    unfold coordMap
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.ofZLatticeBasis_apply]
    rfl
  intro z
  obtain ⟨y, hy⟩ :=
    (b.ofZLatticeBasis ℝ (mixedEmbedding.idealLattice K I)).equivFun.symm.surjective z
  exact ⟨y, (hfun y).trans hy⟩



lemma polarCell_split {M : ℕ} {Y₁ Y₂ : ℝ} (h0 : 0 ≤ Y₁) (h12 : Y₁ ≤ Y₂)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ)
    (z : mixedEmbedding.mixedSpace K) :
    (z ∈ polarCell K M 0 Y₂ sg κ m ↔
        z ∈ polarCell K M 0 Y₁ sg κ m ∨ z ∈ polarCell K M Y₁ Y₂ sg κ m) ∧
      ¬(z ∈ polarCell K M 0 Y₁ sg κ m ∧ z ∈ polarCell K M Y₁ Y₂ sg κ m) := by
  simp only [mem_polarCell]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨h1, h2⟩, hr⟩
    by_cases h : mixedEmbedding.norm z ≤ Y₁
    · exact Or.inl ⟨⟨h1, h⟩, hr⟩
    · exact Or.inr ⟨⟨lt_of_not_ge h, h2⟩, hr⟩
  · rintro (⟨⟨h1, h2⟩, hr⟩ | ⟨⟨h1, h2⟩, hr⟩)
    · exact ⟨⟨h1, h2.trans h12⟩, hr⟩
    · exact ⟨⟨lt_of_le_of_lt h0 h1, h2⟩, hr⟩
  · rintro ⟨⟨⟨-, h2⟩, -⟩, ⟨⟨h1, -⟩, -⟩⟩
    exact absurd h1 (not_lt.2 h2)



theorem cellT_sub_eq {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    {M : ℕ} (hM : 0 < M) (c : ι → ℤ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) {X₁ X₂ : ℝ}
    (h0 : 0 ≤ X₁) (h12 : X₁ ≤ X₂) (s : Finset (ι → ℤ))
    (hs : ∀ v, v ∈ s ↔ coordMap β (fun i => (v i : ℝ)) ∈
        polarCell K M (X₁ * (Ideal.absNorm a : ℝ)) (X₂ * (Ideal.absNorm a : ℝ)) sg κ m ∧
      ∀ i, (q : ℤ) ∣ v i - c i) :
    cellT β q c M sg κ m X₂ - cellT β q c M sg κ m X₁ = ∑ v ∈ s, lam β v := by
  have he : 0 < unitExp_box K q := unitExp_pos K hq
  have hN : (0 : ℝ) ≤ (Ideal.absNorm a : ℝ) := Nat.cast_nonneg _
  have hX2 : 0 ≤ X₂ := h0.trans h12
  have hY1 : 0 ≤ X₁ * (Ideal.absNorm a : ℝ) := mul_nonneg h0 hN
  have hY12 : X₁ * (Ideal.absNorm a : ℝ) ≤ X₂ * (Ideal.absNorm a : ℝ) :=
    mul_le_mul_of_nonneg_right h12 hN
  have hsub : fundP a (unitExp_box K q) M m X₁ ⊆ fundP a (unitExp_box K q) M m X₂ := by
    intro x hx
    obtain ⟨hxa, hx0, hxX, hw⟩ := (mem_fundP ha he).1 hx
    exact (mem_fundP ha he).2 ⟨hxa, hx0, (idealOf_mem_idealsUpTo_iff ha hxa hX2).2
      (((idealOf_mem_idealsUpTo_iff ha hxa h0).1 hxX).trans hY12), hw⟩
  have h1 : cellT β q c M sg κ m X₁ =
      ∑ x ∈ fundP a (unitExp_box K q) M m X₂, cellW β q c M sg κ m X₁ x := by
    unfold cellT
    refine Finset.sum_subset hsub fun x hx hx1 => ?_
    obtain ⟨hxa, hx0, -, -⟩ := (mem_fundP ha he).1 hx
    unfold cellW
    rw [if_neg (fun hp => hx1 (mem_fundP_of_mem_polarCell ha he hM h0 hxa hx0 hp)), mul_zero]
  have h2 : ∀ x ∈ fundP a (unitExp_box K q) M m X₂,
      cellW β q c M sg κ m X₂ x - cellW β q c M sg κ m X₁ x =
        if (x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a ∧ mixedEmbedding K (x : K) ∈
            polarCell K M (X₁ * (Ideal.absNorm a : ℝ)) (X₂ * (Ideal.absNorm a : ℝ)) sg κ m)
          then vonMangoldtA a x else 0 := by
    intro x _
    have hsp := polarCell_split (M := M) hY1 hY12 sg κ m (mixedEmbedding K (x : K))
    unfold cellW
    exact weight_sub hsp.1 hsp.2
  have e2 : (fundP a (unitExp_box K q) M m X₂).filter (fun x =>
      x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a ∧ mixedEmbedding K (x : K) ∈
        polarCell K M (X₁ * (Ideal.absNorm a : ℝ)) (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) =
      s.image (pt β) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hxP, hcong, hC⟩
      obtain ⟨hxa, -, -, -⟩ := (mem_fundP ha he).1 hxP
      obtain ⟨v, rfl⟩ := BoxMain.exists_pt_eq β hxa
      refine ⟨v, (hs v).2 ⟨?_, ?_⟩, rfl⟩
      · rw [coordMap_intCast]
        exact hC
      · have hd := (dvd_coords_iff β q (v - c)).2 (by rw [BoxMain.pt_sub]; exact hcong)
        intro i
        exact hd i
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hpol, hdvd⟩ := (hs v).1 hv
      rw [coordMap_intCast] at hpol
      have hne : pt β v ≠ 0 := by
        intro h0'
        have h1' := (mem_polarCell.1 hpol).1.1
        have hzero : mixedEmbedding.norm (mixedEmbedding K (((0 : 𝓞 K)) : K)) = 0 := by simp
        rw [h0', hzero] at h1'
        linarith
      refine ⟨mem_fundP_of_mem_polarCell ha he hM hX2 (pt_mem β v) hne hpol, ?_, hpol⟩
      have hd := (dvd_coords_iff β q (v - c)).1 (fun i => hdvd i)
      rwa [BoxMain.pt_sub] at hd
  rw [h1]
  unfold cellT
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h2, ← Finset.sum_filter, e2,
    Finset.sum_image (BoxMain.pt_injective β).injOn]
  rfl



theorem main_term_eq {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ)
    {e M : ℕ} (he : 0 < e) (hM : 0 < M) {X₁ X₂ : ℝ} (h0 : 0 ≤ X₁) (h12 : X₁ ≤ X₂)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
        (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ) else 0) *
        volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
          (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) =
      cellL K e M * (e : ℝ) ^ rank K * cellJ β q c * (X₂ - X₁) := by
  have hN : (0 : ℝ) < Ideal.absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha)
  have hN' : (Ideal.absNorm a : ℝ) ≠ 0 := hN.ne'
  have hh : (classNumber K : ℝ) ≠ 0 := by exact_mod_cast (classNumber_pos K).ne'
  have hw : (torsionOrder K : ℝ) ≠ 0 := by exact_mod_cast (torsionOrder_pos K).ne'
  have hR : regulator K ≠ 0 := (regulator_pos K).ne'
  have hd : √|(discr K : ℝ)| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hY1 : 0 ≤ X₁ * (Ideal.absNorm a : ℝ) := mul_nonneg h0 hN.le
  have hY12 : X₁ * (Ideal.absNorm a : ℝ) ≤ X₂ * (Ideal.absNorm a : ℝ) :=
    mul_le_mul_of_nonneg_right h12 hN.le
  have hc0 : (0 : ℝ) ≤ (Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
      √|(discr K : ℝ)| := by positivity
  have hc0' : (Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K * √|(discr K : ℝ)| ≠ 0 :=
    mul_ne_zero (mul_ne_zero hN' (pow_ne_zero _ (by norm_num))) hd
  have hV0 : 0 ≤ (X₂ * (Ideal.absNorm a : ℝ) - X₁ * (Ideal.absNorm a : ℝ)) *
      (volume (NumberField.mixedEmbedding.fundamentalCone.normLeOne K)).toReal /
      (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) :=
    div_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg) (by positivity)
  have hvol : volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
      (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) =
      (X₂ * (Ideal.absNorm a : ℝ) - X₁ * (Ideal.absNorm a : ℝ)) *
        (2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * regulator K) /
        (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) /
        ((Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K * √|(discr K : ℝ)|) := by
    have h1 := volume_coordMap_image ha β (coordMap β ⁻¹' polarCell K M
      (X₁ * (Ideal.absNorm a : ℝ)) (X₂ * (Ideal.absNorm a : ℝ)) sg κ m)
    rw [Set.image_preimage_eq _ (coordMap_surjective ha β), volume_polarCell hM hY1 hY12] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hV0, ENNReal.toReal_ofReal hc0,
      volume_real_normLeOne] at h2
    rw [eq_div_iff hc0']
    exact (mul_comm _ _).trans h2.symm
  have hdR : dR_box K = nrRealPlaces K := card_real_eq
  by_cases hgen : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a
  · rw [if_pos hgen]
    have hJ : cellJ β q c = (1 / 2 : ℝ) ^ dR_box K *
        ((torsionOrder K : ℝ) / ((genGrid β q).card : ℝ) / (classNumber K : ℝ)) := by
      unfold cellJ cellMain
      rw [card_unitTransversal, if_pos hgen]
      push_cast
      ring
    have hkey : (dedekindZeta_residue K)⁻¹ *
        volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
          (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) =
        cellL K e M * (e : ℝ) ^ rank K *
          ((1 / 2 : ℝ) ^ dR_box K * ((torsionOrder K : ℝ) / (classNumber K : ℝ))) *
          (X₂ - X₁) := by
      rw [cellL_mul_pow he, dT_eq, hdR, hvol, ← covolume_div_cone_eq_residue_inv K ha,
        one_div_pow]
      field_simp
    rw [hJ]
    calc (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ) *
          volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
            (X₂ * (Ideal.absNorm a : ℝ)) sg κ m)
        = (dedekindZeta_residue K)⁻¹ *
            volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
              (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) / ((genGrid β q).card : ℝ) := by ring
      _ = _ := by
        rw [hkey]
        ring
  · rw [if_neg hgen, zero_mul]
    have hJ : cellJ β q c = 0 := by
      unfold cellJ cellMain
      rw [if_neg hgen]
      simp
    rw [hJ]
    ring

end field






theorem cell_sum_polarCell (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ M : ℕ, 0 < M → ∀ NF : ℕ, 0 < NF →
      ∀ δ η : ℝ, 0 < δ → 8 / ((NF : ℝ) * δ ^ 2) ≤ 1 →
        δ * ((M : ℝ) * (unitExp_box K q : ℕ)) ≤ η → η ≤ 1 →
      ∀ Y₁ Y₂ : ℝ, X₀ * (Ideal.absNorm a : ℝ) ≤ Y₁ → Y₁ ≤ Y₂ →
        (q : ℝ) ≤ Real.log (Y₁ / (Ideal.absNorm a : ℝ)) ^ B →
        (nrRealPlaces K : ℝ) + (NF : ℝ) * unitCharBound K ≤
          Real.log (Y₁ / (Ideal.absNorm a : ℝ)) ^ B →
      ∀ (c : ι → ℤ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
        (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ)
        (s : Finset (ι → ℤ)),
        (∀ v, v ∈ s ↔ coordMap β (fun i => (v i : ℝ)) ∈ polarCell K M Y₁ Y₂ sg κ m ∧
          ∀ i, (q : ℤ) ∣ v i - c i) →
        |∑ v ∈ s, lam β v -
            (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
              (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ) else 0) *
              volume.real (coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m)| ≤
          (torsionOrder K : ℝ) * (Y₂ / (Ideal.absNorm a : ℝ)) *
            (3 ^ (nrComplexPlaces K + rank K + 1) *
                ((nrComplexPlaces K + rank K : ℕ) : ℝ) * (η + 4 / ((NF : ℝ) * δ ^ 2)) /
                (M : ℝ) ^ (nrComplexPlaces K + rank K) +
              2 ^ (nrComplexPlaces K + rank K) * (4 / ((NF : ℝ) * δ ^ 2)) *
                (unitExp_box K q : ℝ) ^ rank K +
              3 * 2 ^ (nrComplexPlaces K + rank K) * C * (unitExp_box K q : ℝ) ^ rank K *
                (NF : ℝ) ^ (nrComplexPlaces K + rank K) *
                Real.log (Y₁ / (Ideal.absNorm a : ℝ)) ^ (-A)) := by
  obtain ⟨C, X₀, hC, h⟩ := cell_level hH K a ha β A B hA hB
  refine ⟨C, max X₀ 3, hC, fun q hq M hM NF hNF δ η hδ hε8 hδη hη Y₁ Y₂ hY₁ hY12 hqB hsize
    c sg κ m s hs => ?_⟩
  have hN : (0 : ℝ) < Ideal.absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha)
  obtain ⟨X₁, rfl⟩ : ∃ X₁ : ℝ, Y₁ = X₁ * (Ideal.absNorm a : ℝ) :=
    ⟨Y₁ / (Ideal.absNorm a : ℝ), (div_mul_cancel₀ _ hN.ne').symm⟩
  obtain ⟨X₂, rfl⟩ : ∃ X₂ : ℝ, Y₂ = X₂ * (Ideal.absNorm a : ℝ) :=
    ⟨Y₂ / (Ideal.absNorm a : ℝ), (div_mul_cancel₀ _ hN.ne').symm⟩
  rw [mul_div_cancel_right₀ _ hN.ne'] at hqB hsize
  rw [mul_div_cancel_right₀ X₁ hN.ne', mul_div_cancel_right₀ X₂ hN.ne', ← dT_eq (K := K)]
  have hX₁3 : max X₀ 3 ≤ X₁ := le_of_mul_le_mul_right hY₁ hN
  have hX₁0 : X₀ ≤ X₁ := (le_max_left _ _).trans hX₁3
  have h3 : (3 : ℝ) ≤ X₁ := (le_max_right _ _).trans hX₁3
  have hX12 : X₁ ≤ X₂ := le_of_mul_le_mul_right hY12 hN
  have hX₁p : 0 ≤ X₁ := by linarith
  have hX₂p : 0 ≤ X₂ := by linarith
  have hlog1 : 0 < Real.log X₁ := Real.log_pos (by linarith)
  have hlog12 : Real.log X₁ ≤ Real.log X₂ := Real.log_le_log (by linarith) hX12
  have hrpow : Real.log X₁ ^ B ≤ Real.log X₂ ^ B := Real.rpow_le_rpow hlog1.le hlog12 hB.le
  have hlg21 : Real.log X₂ ^ (-A) ≤ Real.log X₁ ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos hlog1 hlog12 (by linarith)
  have hlg0 : 0 ≤ Real.log X₁ ^ (-A) := Real.rpow_nonneg hlog1.le _
  have hNF' : (0 : ℝ) < NF := by exact_mod_cast hNF
  have hden : 0 < (NF : ℝ) * δ ^ 2 := mul_pos hNF' (pow_pos hδ 2)
  have hε0 : 0 ≤ 4 / ((NF : ℝ) * δ ^ 2) := (div_pos (by norm_num) hden).le
  have hεh : 4 / ((NF : ℝ) * δ ^ 2) ≤ 1 / 2 := by
    have e8 : 8 / ((NF : ℝ) * δ ^ 2) = 2 * (4 / ((NF : ℝ) * δ ^ 2)) := by ring
    rw [e8] at hε8
    linarith
  have he : 0 < unitExp_box K q := unitExp_pos K hq
  have hη0 : 0 ≤ η := by
    have he1 : (0 : ℝ) ≤ (unitExp_box K q : ℕ) := Nat.cast_nonneg _
    have hM1 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    exact le_trans (mul_nonneg hδ.le (mul_nonneg hM1 he1)) hδη
  obtain ⟨G₁, -, a₁, b₁, c₁⟩ := h X₁ hX₁0 hX₁p q hq hqB M hM NF hNF hsize δ η hδ
    (by linarith) hδη hη c sg κ m
  obtain ⟨G₂, -, a₂, b₂, c₂⟩ := h X₂ (hX₁0.trans hX12) hX₂p q hq (hqB.trans hrpow) M hM NF hNF
    (hsize.trans hrpow) δ η hδ (by linarith) hδη hη c sg κ m
  have hsum := cellT_sub_eq ha β hq hM c sg κ m hX₁p hX12 s hs
  have hmain := main_term_eq ha β q c he hM hX₁p hX12 sg κ m
  have hLe := cellL_mul_pow (K := K) (M := M) he
  have hRcard : ((unitTransversal K (unitExp_box K q)).card : ℝ) =
      (torsionOrder K : ℝ) * ((unitExp_box K q : ℕ) : ℝ) ^ rank K := by
    rw [card_unitTransversal, Nat.cast_mul, Nat.cast_pow]
  rw [cellMn_eq, hRcard] at a₁ b₁ c₁ a₂ b₂ c₂
  obtain ⟨hJ0, hJw⟩ := cellJ_bounds β q c
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 4 / ((NF : ℝ) * δ ^ 2) := ⟨_, rfl⟩
  rw [← hε] at hε0 hεh a₁ b₁ c₁ a₂ b₂ c₂ ⊢
  obtain ⟨e, hee⟩ : ∃ e : ℕ, e = unitExp_box K q := ⟨_, rfl⟩
  rw [← hee] at he a₁ b₁ c₁ a₂ b₂ c₂ hmain hLe ⊢
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = dT K := ⟨_, rfl⟩
  rw [← hd] at a₁ b₁ c₁ a₂ b₂ c₂ hLe ⊢
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ torsionOrder K := Nat.cast_nonneg _
  have her0 : (0 : ℝ) ≤ (e : ℝ) ^ rank K := pow_nonneg he0 _
  have hk : 0 ≤ C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d :=
    mul_nonneg (mul_nonneg hC (mul_nonneg hw0 her0)) (pow_nonneg hNF'.le _)
  have hE1 : C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₁ *
      Real.log X₁ ^ (-A) ≤
      C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
        Real.log X₁ ^ (-A) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX12 hk) hlg0
  have hE2 : C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
      Real.log X₂ ^ (-A) ≤
      C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
        Real.log X₁ ^ (-A) :=
    mul_le_mul_of_nonneg_left hlg21 (mul_nonneg hk hX₂p)
  have hE0 : 0 ≤ C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
      Real.log X₁ ^ (-A) := mul_nonneg (mul_nonneg hk hX₂p) hlg0
  obtain ⟨hpuv, hp1, hp2⟩ := pu_sub_v_le d hε0 hεh hη0 hη
  have hr0 : 0 < (1 - ε) ^ d := pow_pos (by linarith only [hεh]) d
  have hM12 : (e : ℝ) ^ rank K * cellJ β q c * X₁ ≤ (e : ℝ) ^ rank K * cellJ β q c * X₂ :=
    mul_le_mul_of_nonneg_left hX12 (mul_nonneg her0 hJ0)
  have key := window_sub_bound (inv_mul_cancel₀ hr0.ne') hp1 hε0 (cellL_nonneg (K := K) e M)
    hM12 (pow_le_one₀ (sub_nonneg.2 hη) (sub_le_self 1 hη0) : (1 - η) ^ d ≤ 1)
    (one_le_pow₀ (by linarith only [hη0]) : 1 ≤ (1 + η / 2) ^ d) hE1 hE2 a₁ b₁ c₁ a₂ b₂ c₂
  rw [hsum] at key
  have e3 : cellL K e M * ((e : ℝ) ^ rank K * cellJ β q c * X₂ -
      (e : ℝ) ^ rank K * cellJ β q c * X₁) =
      (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
        (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ) else 0) *
        volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
          (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) := by
    rw [hmain]
    ring
  rw [e3] at key
  refine key.trans ?_
  have t1 : (((1 - ε) ^ d)⁻¹ * (1 + η / 2) ^ d - (1 - η) ^ d) *
      (cellL K e M * ((e : ℝ) ^ rank K * cellJ β q c * X₂)) ≤
      (3 ^ (d + 1) * (d : ℝ) * (η + ε)) * ((torsionOrder K : ℝ) * X₂ / (M : ℝ) ^ d) := by
    have h1 : cellL K e M * ((e : ℝ) ^ rank K * cellJ β q c * X₂) =
        1 / (M : ℝ) ^ d * (cellJ β q c * X₂) := by
      rw [← hLe]
      ring
    rw [h1]
    refine mul_le_mul hpuv ?_
      (mul_nonneg (by positivity) (mul_nonneg hJ0 hX₂p))
      (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg d)) (add_nonneg hη0 hε0))
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJw hX₂p) (pow_nonneg hM0 _)
  have h2a : (e : ℝ) ^ rank K * cellJ β q c * X₂ ≤
      (e : ℝ) ^ rank K * ((torsionOrder K : ℝ) * X₂) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJw hX₂p) her0
  have t2 : ε * ((1 - ε) ^ d)⁻¹ * ((e : ℝ) ^ rank K * cellJ β q c * X₂) ≤
      ε * 2 ^ d * ((e : ℝ) ^ rank K * ((torsionOrder K : ℝ) * X₂)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp2 hε0) h2a
      (mul_nonneg (mul_nonneg her0 hJ0) hX₂p) (mul_nonneg hε0 (by positivity))
  have t3 : (((1 - ε) ^ d)⁻¹ + 1 + ε * ((1 - ε) ^ d)⁻¹) *
      (C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
        Real.log X₁ ^ (-A)) ≤
      3 * 2 ^ d * (C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
        Real.log X₁ ^ (-A)) := by
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have h2 := mul_le_mul hεh hp2 (by linarith only [hp1] : (0 : ℝ) ≤ ((1 - ε) ^ d)⁻¹)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [h1, h2, hp2]
  refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
  ring

end ManinKP.Kai
end
end

-- === M72 50: Mathproof.Manin72Full.Kai.BoxCellBridge ===
section
section









namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace Finset Module
open MeasureTheory
open scoped Classical

lemma mulpow {l x y : ℝ} {a b : ℕ} (hy : 0 ≤ y) (hl : 0 ≤ l) (hx : x ≤ l ^ a)
    (hy' : y ≤ l ^ b) : x * y ≤ l ^ (a + b) := by
  rw [pow_add]
  exact mul_le_mul hx hy' hy (pow_nonneg hl a)

lemma powle {l x : ℝ} {a : ℕ} (k : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ l ^ a) :
    x ^ k ≤ l ^ (a * k) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ hx0 hx k

lemma genDensity_eq_ite {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    genDensity β q c =
      if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
        (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ) else 0 := by
  unfold genDensity
  split_ifs <;> rfl


theorem cellSumError_of_hecke (hH : HeckePrimeSumError) : CellSumError := by
  intro K _ _ ι _ _ a ha β A B hA hB
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = nrComplexPlaces K + rank K := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Module.finrank ℤ (𝓞 K) := ⟨_, rfl⟩
  obtain ⟨nA, hnA⟩ : ∃ nA : ℕ, nA = ⌈A⌉₊ := ⟨_, rfl⟩
  obtain ⟨nB, hnB⟩ : ∃ nB : ℕ, nB = ⌈2 * B⌉₊ := ⟨_, rfl⟩
  obtain ⟨ne, hne⟩ : ∃ ne : ℕ, ne = nB * n + 1 := ⟨_, rfl⟩
  obtain ⟨nF, hnF⟩ : ∃ nF : ℕ, nF = 1 + ne * rank K + nA + (nA + nB + ne) * 2 := ⟨_, rfl⟩
  obtain ⟨C, X₀, hC, h⟩ := cell_sum_polarCell hH K a ha β
    ((nA + ne * rank K + nF * d + 2 : ℕ) : ℝ) ((nB + nF + 1 : ℕ) : ℝ)
    (by exact_mod_cast (by omega : 1 < nA + ne * rank K + nF * d + 2))
    (by exact_mod_cast (by omega : 0 < nB + nF + 1))
  have hN0 : (0 : ℝ) < Ideal.absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha)
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha)
  have hlogN : 0 ≤ Real.log (Ideal.absNorm a : ℝ) := Real.log_nonneg hN1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 9 + |unitCharBound K| + (nrRealPlaces K : ℝ) +
      Real.log (Ideal.absNorm a : ℝ) := ⟨_, rfl⟩
  have hK0 : (0 : ℝ) ≤ 2 * 3 ^ (d + 1) * (d : ℝ) + 2 ^ d + 3 * 2 ^ d * C :=
    add_nonneg (add_nonneg (by positivity) (by positivity)) (mul_nonneg (by positivity) hC)
  refine ⟨(torsionOrder K : ℝ) * 2 *
      (2 * 3 ^ (d + 1) * (d : ℝ) + 2 ^ d + 3 * 2 ^ d * C) * 2 ^ nA,
    max (X₀ * (Ideal.absNorm a : ℝ)) ((Ideal.absNorm a : ℝ) * Real.exp T),
    fun Y₁ hY₁ q hq hqB M hM hMB Y₂ hY12 hY2 c sg κ m s hs => ?_⟩
  have hYa : X₀ * (Ideal.absNorm a : ℝ) ≤ Y₁ := (le_max_left _ _).trans hY₁
  have hYb : (Ideal.absNorm a : ℝ) * Real.exp T ≤ Y₁ := (le_max_right _ _).trans hY₁
  have hY0 : 0 < Y₁ := lt_of_lt_of_le (mul_pos hN0 (Real.exp_pos _)) hYb
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log (Y₁ / (Ideal.absNorm a : ℝ)) := ⟨_, rfl⟩
  have hlT : T ≤ l := by
    rw [hl]
    exact (Real.le_log_iff_exp_le (div_pos hY0 hN0)).2
      ((le_div_iff₀ hN0).2 (by rw [mul_comm]; exact hYb))
  have habs : 0 ≤ |unitCharBound K| := abs_nonneg _
  have hr1 : (0 : ℝ) ≤ nrRealPlaces K := Nat.cast_nonneg _
  have hl9 : 9 ≤ l := by rw [hT] at hlT; linarith
  have hlu : |unitCharBound K| + (nrRealPlaces K : ℝ) ≤ l := by rw [hT] at hlT; linarith
  have hlN : Real.log (Ideal.absNorm a : ℝ) ≤ l := by rw [hT] at hlT; linarith
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hLeq : Real.log Y₁ = l + Real.log (Ideal.absNorm a : ℝ) := by
    rw [hl, Real.log_div hY0.ne' hN0.ne']; ring
  have hL0 : 0 < Real.log Y₁ := by rw [hLeq]; linarith
  have hL2 : Real.log Y₁ ≤ 2 * l := by rw [hLeq]; linarith
  have hLB : Real.log Y₁ ^ B ≤ l ^ nB := by
    calc Real.log Y₁ ^ B ≤ (l ^ (2 : ℝ)) ^ B :=
          Real.rpow_le_rpow hL0.le (by
            rw [Real.rpow_two]
            nlinarith [mul_nonneg (sub_nonneg.2 hl9) hl0.le]) hB.le
      _ = l ^ (2 * B) := (Real.rpow_mul hl0.le 2 B).symm
      _ ≤ l ^ ((nB : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hl1 (by rw [hnB]; exact Nat.le_ceil _)
      _ = l ^ nB := Real.rpow_natCast l nB
  have hq' : (q : ℝ) ≤ l ^ nB := hqB.trans hLB
  have hM' : (M : ℝ) ≤ l ^ nB := hMB.trans hLB
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((unitExp_box K q : ℕ) : ℝ) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact_mod_cast unitExp_pos K hq
  have hE0 : 0 < E := by linarith
  have hEl : E ≤ l ^ ne := by
    calc E ≤ 2 * (q : ℝ) ^ n := by rw [hE, hn]; exact_mod_cast unitExp_le K hq
      _ ≤ l * (l ^ nB) ^ n :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg q) hq' n)
            (by positivity) hl0.le
      _ = l ^ ne := by rw [hne, pow_succ, pow_mul, mul_comm]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = l ^ nA := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ hl1
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < P * M * E := mul_pos (mul_pos hP0 hM0) hE0
  have hQ1 : 1 ≤ P * M * E :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hP1 hM1) hE1
  have hEr1 : 1 ≤ E ^ rank K := one_le_pow₀ hE1
  have hEr0 : 0 < E ^ rank K := by linarith
  have hErP1 : 1 ≤ E ^ rank K * P := one_le_mul_of_one_le_of_one_le hEr1 hP1
  have hX1 : 1 ≤ E ^ rank K * P * (P * M * E) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hErP1 (one_le_pow₀ hQ1)
  have e8 : 8 * E ^ rank K * P * (P * M * E) ^ 2 = 8 * (E ^ rank K * P * (P * M * E) ^ 2) := by
    ring
  have e9 : 9 * E ^ rank K * P * (P * M * E) ^ 2 = 9 * (E ^ rank K * P * (P * M * E) ^ 2) := by
    ring
  obtain ⟨NF, hNF⟩ : ∃ NF : ℕ, NF = ⌈8 * E ^ rank K * P * (P * M * E) ^ 2⌉₊ := ⟨_, rfl⟩
  have hNFpos : 0 < NF := by
    rw [hNF, e8]; exact Nat.ceil_pos.2 (by linarith)
  have hNFge : 8 * E ^ rank K * P * (P * M * E) ^ 2 ≤ (NF : ℝ) := by
    rw [hNF]; exact Nat.le_ceil _
  have hNFle : (NF : ℝ) ≤ 9 * E ^ rank K * P * (P * M * E) ^ 2 := by
    have h1 := (Nat.ceil_lt_add_one
      (by rw [e8]; linarith : (0 : ℝ) ≤ 8 * E ^ rank K * P * (P * M * E) ^ 2)).le
    rw [← hNF, e8] at h1
    rw [e9]; linarith
  have h9 : (9 : ℝ) ≤ l ^ 1 := by rw [pow_one]; exact hl9
  have hEr : E ^ rank K ≤ l ^ (ne * rank K) := powle _ hE0.le hEl
  have hQ : P * M * E ≤ l ^ (nA + nB + ne) :=
    mulpow hE0.le hl0.le (mulpow hM0.le hl0.le hP.le hM') hEl
  have hNFl : (NF : ℝ) ≤ l ^ nF := hNFle.trans (by
    rw [hnF]
    exact mulpow (sq_nonneg _) hl0.le
      (mulpow hP0.le hl0.le (mulpow hEr0.le hl0.le h9 hEr) hP.le) (powle _ hQ0.le hQ))
  have hNd : 8 * E ^ rank K * P ≤ (NF : ℝ) * (1 / (P * M * E)) ^ 2 := by
    rw [one_div_pow, mul_one_div, le_div_iff₀ (pow_pos hQ0 2)]
    exact hNFge
  have hNd0 : 0 < (NF : ℝ) * (1 / (P * M * E)) ^ 2 :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hEr0) hP0) hNd
  have h8 : (8 : ℝ) ≤ 8 * E ^ rank K * P := by rw [mul_assoc]; linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 4 / ((NF : ℝ) * (1 / (P * M * E)) ^ 2) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; exact div_nonneg (by norm_num) hNd0.le
  have hε1 : ε ≤ 1 / (2 * E ^ rank K * P) := by
    rw [hε, div_le_div_iff₀ hNd0 (mul_pos (mul_pos (by norm_num) hEr0) hP0)]
    have e2 : 4 * (2 * E ^ rank K * P) = 8 * E ^ rank K * P := by ring
    rw [e2, one_mul]; exact hNd
  have hεP : ε ≤ 1 / P := hε1.trans (one_div_le_one_div_of_le hP0 (by
    have : 2 * E ^ rank K * P = 2 * (E ^ rank K * P) := by ring
    rw [this]
    have h2 : P ≤ E ^ rank K * P := le_mul_of_one_le_left hP0.le hEr1
    linarith))
  have hεE : ε * E ^ rank K ≤ 1 / P := by
    calc ε * E ^ rank K ≤ 1 / (2 * E ^ rank K * P) * E ^ rank K :=
          mul_le_mul_of_nonneg_right hε1 hEr0.le
      _ = 1 / (2 * P) := by
          rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
          ring
      _ ≤ 1 / P := one_div_le_one_div_of_le hP0 (by linarith)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
      Z = l ^ (-((nA + ne * rank K + nF * d + 2 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hZ1 : E ^ rank K * (NF : ℝ) ^ d * Z ≤ 1 / P := by
    rw [hZ, Real.rpow_neg hl0.le, Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ (pow_pos hl0 _) hP0, one_mul]
    exact (mulpow hP0.le hl0.le
      (mulpow (pow_nonneg (Nat.cast_nonneg NF) d) hl0.le hEr (powle d (Nat.cast_nonneg NF) hNFl))
      hP.le).trans (pow_le_pow_right₀ hl1 (by omega))
  have hLA : Real.log Y₁ ^ A ≤ 2 ^ nA * P := by
    calc Real.log Y₁ ^ A ≤ (2 * l) ^ A := Real.rpow_le_rpow hL0.le hL2 (by linarith)
      _ ≤ (2 * l) ^ ((nA : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hnA]; exact Nat.le_ceil _)
      _ = 2 ^ nA * P := by rw [Real.rpow_natCast, mul_pow, hP]
  have hLA0 : 0 < Real.log Y₁ ^ A := Real.rpow_pos_of_pos hL0 A
  have hPL : 1 / P ≤ 2 ^ nA * Real.log Y₁ ^ (-A) := by
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, div_le_div_iff₀ hP0 hLA0, one_mul]
    exact hLA
  have hMd : (1 : ℝ) ≤ (M : ℝ) ^ d := one_le_pow₀ hM1
  have hY20 : 0 ≤ Y₂ := hY0.le.trans hY12
  have hw0 : (0 : ℝ) ≤ torsionOrder K := Nat.cast_nonneg _
  rw [genDensity_eq_ite]
  refine (h q hq M (by omega) NF hNFpos (1 / (P * M * E)) (1 / P) (one_div_pos.2 hQ0)
    ((div_le_one hNd0).2 (h8.trans hNd)) ?_ ((div_le_one hP0).2 hP1) Y₁ Y₂ hYa hY12 ?_ ?_
    c sg κ m s hs).trans ?_
  · rw [← hE]
    apply le_of_eq
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff hQ0.ne' hP0.ne']
    ring
  · rw [← hl, Real.rpow_natCast]
    exact hq'.trans (pow_le_pow_right₀ hl1 (by omega))
  · rw [← hl, Real.rpow_natCast]
    have h1 : (NF : ℝ) * unitCharBound K ≤ l ^ nF * |unitCharBound K| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hNFl habs)
    have h2 : (nrRealPlaces K : ℝ) ≤ l ^ nF * (nrRealPlaces K : ℝ) :=
      le_mul_of_one_le_left hr1 (one_le_pow₀ hl1)
    calc (nrRealPlaces K : ℝ) + (NF : ℝ) * unitCharBound K
        ≤ l ^ nF * (|unitCharBound K| + (nrRealPlaces K : ℝ)) := by rw [mul_add]; linarith
      _ ≤ l ^ nF * l := mul_le_mul_of_nonneg_left hlu (pow_nonneg hl0.le _)
      _ = l ^ (nF + 1) := (pow_succ _ _).symm
      _ ≤ l ^ (nB + nF + 1) := pow_le_pow_right₀ hl1 (by omega)
  · rw [← hd, ← hl, ← hε, ← hZ]
    have hE' : ((unitExp_box K q : ℕ) : ℝ) = E := hE.symm
    rw [hE']
    have hT1 : (3 : ℝ) ^ (d + 1) * (d : ℝ) * (1 / P + ε) / (M : ℝ) ^ d ≤
        3 ^ (d + 1) * (d : ℝ) * (2 / P) :=
      (div_le_self (mul_nonneg (by positivity) (add_nonneg (one_div_pos.2 hP0).le hε0)) hMd).trans
        (mul_le_mul_of_nonneg_left (by
          have : (2 : ℝ) / P = 1 / P + 1 / P := by ring
          rw [this]; linarith) (by positivity))
    have hT2 : (2 : ℝ) ^ d * ε * E ^ rank K ≤ 2 ^ d * (1 / P) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hεE (by positivity)
    have hT3 : 3 * (2 : ℝ) ^ d * C * E ^ rank K * (NF : ℝ) ^ d * Z ≤ 3 * 2 ^ d * C * (1 / P) := by
      have : 3 * (2 : ℝ) ^ d * C * E ^ rank K * (NF : ℝ) ^ d * Z =
          3 * 2 ^ d * C * (E ^ rank K * (NF : ℝ) ^ d * Z) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hZ1 (mul_nonneg (by positivity) hC)
    have hS : (3 : ℝ) ^ (d + 1) * (d : ℝ) * (1 / P + ε) / (M : ℝ) ^ d +
          2 ^ d * ε * E ^ rank K + 3 * 2 ^ d * C * E ^ rank K * (NF : ℝ) ^ d * Z ≤
        (2 * 3 ^ (d + 1) * (d : ℝ) + 2 ^ d + 3 * 2 ^ d * C) *
          (2 ^ nA * Real.log Y₁ ^ (-A)) := by
      have e : (3 : ℝ) ^ (d + 1) * (d : ℝ) * (2 / P) + 2 ^ d * (1 / P) + 3 * 2 ^ d * C * (1 / P) =
          (2 * 3 ^ (d + 1) * (d : ℝ) + 2 ^ d + 3 * 2 ^ d * C) * (1 / P) := by ring
      exact (add_le_add (add_le_add hT1 hT2) hT3).trans
        (e.le.trans (mul_le_mul_of_nonneg_left hPL hK0))
    have hW : (torsionOrder K : ℝ) * (Y₂ / (Ideal.absNorm a : ℝ)) ≤
        (torsionOrder K : ℝ) * (2 * Y₁) :=
      mul_le_mul_of_nonneg_left ((div_le_self hY20 hN1).trans hY2) hw0
    have hR0 : (0 : ℝ) ≤ (2 * 3 ^ (d + 1) * (d : ℝ) + 2 ^ d + 3 * 2 ^ d * C) *
        (2 ^ nA * Real.log Y₁ ^ (-A)) :=
      mul_nonneg hK0 (mul_nonneg (by positivity) (Real.rpow_nonneg hL0.le _))
    refine ((mul_le_mul_of_nonneg_left hS
      (mul_nonneg hw0 (div_nonneg hY20 hN0.le))).trans
      (mul_le_mul_of_nonneg_right hW hR0)).trans (le_of_eq ?_)
    ring

end ManinKP.Kai
end
end

-- === M72 51: Mathproof.Manin72Full.Kai.HeckeBridgeExt ===
section
section









namespace ManinKP.Kai


noncomputable instance instDivisibleByAdditiveCircle : DivisibleBy (Additive Circle) ℤ :=
  Function.Surjective.divisibleBy (f := Circle.expHom)
    (fun x => by
      obtain ⟨t, ht⟩ := Circle.exp_surjective (Additive.toMul x)
      exact ⟨t, congrArg Additive.ofMul ht⟩)
    (fun a n => map_zsmul Circle.expHom n a)


theorem exists_circle_extension {A : Type*} [CommGroup A] (B : Subgroup A) (f : B →* Circle) :
    ∃ g : A →* Circle, ∀ b : B, g (b : A) = f b := by
  have hB : Module.Baer ℤ (Additive Circle) := Module.Baer.of_divisible _
  obtain ⟨h, hh⟩ := hB.extension_property_addMonoidHom (MonoidHom.toAdditive B.subtype)
    (fun x y hxy => Subtype.ext hxy) (MonoidHom.toAdditive f)
  refine ⟨MonoidHom.toAdditive.symm h, fun b => ?_⟩
  exact DFunLike.congr_fun hh (Additive.ofMul b)



theorem exists_circle_extension_of_hom {C A : Type*} [Group C] [CommGroup A] (φ : C →* A)
    (f : C →* Circle) (h : φ.ker ≤ f.ker) : ∃ g : A →* Circle, ∀ c, g (φ c) = f c := by
  have hk : φ.rangeRestrict.ker ≤ f.ker := by rw [MonoidHom.ker_rangeRestrict]; exact h
  obtain ⟨g, hg⟩ := exists_circle_extension φ.range
    (φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨f, hk⟩)
  refine ⟨g, fun c => ?_⟩
  have h1 := hg (φ.rangeRestrict c)
  have h2 : ((φ.rangeRestrict c : φ.range) : A) = φ c := rfl
  rw [h2] at h1
  rw [h1]
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hk⟩ c


theorem norm_char_eq_one {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (x : G) :
    ‖((χ x : ℂˣ) : ℂ)‖ = 1 := by
  have h : ((χ x : ℂˣ) : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h Nat.card_pos.ne'


theorem fourier_decomp {G : Type*} [CommGroup G] [Finite G] (g : G → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ c : (G →* ℂˣ) → ℂ, (∀ χ, ‖c χ‖ ≤ 1) ∧
      (∀ x, g x = ∑ χ : G →* ℂˣ, c χ * ((χ x : ℂˣ) : ℂ)) ∧
      (Nat.card G : ℂ) * c 1 = ∑ᶠ d : G, g d := by
  classical
  have := Fintype.ofFinite G
  have : NeZero (Monoid.exponent G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨fun χ => (Nat.card G : ℂ)⁻¹ * ∑ d, ((χ⁻¹ d : ℂˣ) : ℂ) * g d, fun χ => ?_, fun x => ?_, ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ d, ((χ⁻¹ d : ℂˣ) : ℂ) * g d‖ ≤ (Nat.card G : ℝ) := by
      calc ‖∑ d, ((χ⁻¹ d : ℂˣ) : ℂ) * g d‖ ≤ ∑ d : G, ‖((χ⁻¹ d : ℂˣ) : ℂ) * g d‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _d : G, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
            rw [norm_mul, norm_char_eq_one, one_mul]; exact hg d
        _ = (Nat.card G : ℝ) := by simp [Nat.card_eq_fintype_card]
    have hpos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact h1
  · have key := CommGroup.sum_inv_smul_sum_smul (M := ℂ) (u := g) x
    simp only [smul_eq_mul] at key
    have hre : ∑ χ : G →* ℂˣ, ((Nat.card G : ℂ)⁻¹ * ∑ d, ((χ⁻¹ d : ℂˣ) : ℂ) * g d) *
          ((χ x : ℂˣ) : ℂ) =
        ∑ χ : G →* ℂˣ, ((Nat.card G : ℂ)⁻¹ * ∑ d, ((χ d : ℂˣ) : ℂ) * g d) *
          (((χ x)⁻¹ : ℂˣ) : ℂ) := by
      refine Fintype.sum_equiv (Equiv.inv _) _ _ fun χ => ?_
      simp
    rw [hre]
    have : ∑ χ : G →* ℂˣ, ((Nat.card G : ℂ)⁻¹ * ∑ d, ((χ d : ℂˣ) : ℂ) * g d) *
          (((χ x)⁻¹ : ℂˣ) : ℂ) =
        (Nat.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ, (((χ x)⁻¹ : ℂˣ) : ℂ) * ∑ d, ((χ d : ℂˣ) : ℂ) * g d := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => by ring
    rw [this, key, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · beta_reduce
    rw [finsum_eq_sum_of_fintype, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    simp

end ManinKP.Kai
end
end

-- === M72 52: Mathproof.Manin72Full.Kai.HeckeBridgeDefs ===
section
section












namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]



theorem InfType.eval_one (T : InfType K) : T.eval (1 : K) = 1 := by
  simp [InfType.eval]


noncomputable def InfType.evalCircle (T : InfType K) : Kˣ →* Circle where
  toFun x := ⟨T.eval (x : K), mem_sphere_zero_iff_norm.2 (T.norm_eval _ x.ne_zero)⟩
  map_one' := Circle.ext (by simpa using T.eval_one)
  map_mul' x y := Circle.ext (by
    show T.eval ((x * y : Kˣ) : K) = T.eval (x : K) * T.eval (y : K)
    rw [Units.val_mul]
    exact T.eval_mul _ _ x.ne_zero y.ne_zero)

@[simp] theorem InfType.coe_evalCircle (T : InfType K) (x : Kˣ) :
    (T.evalCircle x : ℂ) = T.eval (x : K) := rfl




noncomputable def qMod (K : Type*) [Field K] [NumberField K] (q : ℕ) [NeZero q] : Modulus K where
  finitePart := Ideal.span {((q : ℕ) : 𝓞 K)}
  finitePart_ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact NeZero.ne q
  infinitePart := ∅

@[simp] theorem qMod_finitePart (q : ℕ) [NeZero q] :
    (qMod K q).finitePart = Ideal.span {((q : ℕ) : 𝓞 K)} := rfl

@[simp] theorem qMod_infinitePart (q : ℕ) [NeZero q] : (qMod K q).infinitePart = ∅ := rfl




noncomputable def circleOfChar {G : Type*} [CommGroup G] [Finite G] (η : G →* ℂˣ) :
    G →* Circle where
  toFun x := ⟨((η x : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.2 (norm_char_eq_one η x)⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by
    show ((η (x * y) : ℂˣ) : ℂ) = ((η x : ℂˣ) : ℂ) * ((η y : ℂˣ) : ℂ)
    rw [map_mul, Units.val_mul])

@[simp] theorem coe_circleOfChar {G : Type*} [CommGroup G] [Finite G] (η : G →* ℂˣ) (x : G) :
    (circleOfChar η x : ℂ) = ((η x : ℂˣ) : ℂ) := rfl






structure GrossenChar (𝔪 : Modulus K) (T : InfType K) where
  
  toHom : integralIdealsPrimeTo 𝔪 →* Circle
  
  map_principal : ∀ (J : integralIdealsPrimeTo 𝔪) (α : 𝓞 K), α - 1 ∈ 𝔪.finitePart →
    (∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.2 (algebraMap (𝓞 K) K α)) →
    (J : Ideal (𝓞 K)) = Ideal.span {α} → (toHom J : ℂ) = T.eval (α : K)

namespace GrossenChar

variable {𝔪 : Modulus K} {T : InfType K}

open Classical in

noncomputable def val (ψ : GrossenChar 𝔪 T) (J : Ideal (𝓞 K)) : ℂ :=
  if h : J ∈ integralIdealsPrimeTo 𝔪 then (ψ.toHom ⟨J, h⟩ : ℂ) else 0

theorem val_of_mem (ψ : GrossenChar 𝔪 T) {J : Ideal (𝓞 K)} (h : J ∈ integralIdealsPrimeTo 𝔪) :
    ψ.val J = (ψ.toHom ⟨J, h⟩ : ℂ) := by
  simp [val, h]

theorem val_of_not_mem (ψ : GrossenChar 𝔪 T) {J : Ideal (𝓞 K)}
    (h : J ∉ integralIdealsPrimeTo 𝔪) : ψ.val J = 0 := by
  simp [val, h]

theorem norm_val_of_mem (ψ : GrossenChar 𝔪 T) {J : Ideal (𝓞 K)}
    (h : J ∈ integralIdealsPrimeTo 𝔪) : ‖ψ.val J‖ = 1 := by
  rw [ψ.val_of_mem h]
  exact Circle.norm_coe _

theorem norm_val_le (ψ : GrossenChar 𝔪 T) (J : Ideal (𝓞 K)) : ‖ψ.val J‖ ≤ 1 := by
  by_cases h : J ∈ integralIdealsPrimeTo 𝔪
  · exact (ψ.norm_val_of_mem h).le
  · simp [ψ.val_of_not_mem h]

theorem val_one (ψ : GrossenChar 𝔪 T) : ψ.val 1 = 1 := by
  rw [ψ.val_of_mem (one_mem _)]
  have : (⟨1, one_mem _⟩ : integralIdealsPrimeTo 𝔪) = 1 := rfl
  rw [this, map_one]
  rfl


theorem val_mul (ψ : GrossenChar 𝔪 T) (I J : Ideal (𝓞 K)) :
    ψ.val (I * J) = ψ.val I * ψ.val J := by
  by_cases hI : I ∈ integralIdealsPrimeTo 𝔪
  · by_cases hJ : J ∈ integralIdealsPrimeTo 𝔪
    · rw [ψ.val_of_mem hI, ψ.val_of_mem hJ, ψ.val_of_mem (mul_mem hI hJ)]
      have : (⟨I * J, mul_mem hI hJ⟩ : integralIdealsPrimeTo 𝔪) = ⟨I, hI⟩ * ⟨J, hJ⟩ := rfl
      rw [this, map_mul]
      rfl
    · have hIJ : I * J ∉ integralIdealsPrimeTo 𝔪 := fun h =>
        hJ (mul_mem_integralIdealsPrimeTo_iff.mp h).2
      rw [ψ.val_of_not_mem hIJ, ψ.val_of_not_mem hJ, mul_zero]
  · have hIJ : I * J ∉ integralIdealsPrimeTo 𝔪 := fun h =>
      hI (mul_mem_integralIdealsPrimeTo_iff.mp h).1
    rw [ψ.val_of_not_mem hIJ, ψ.val_of_not_mem hI, zero_mul]


noncomputable def twist (ψ : GrossenChar 𝔪 T) (η : RayClassCharacter 𝔪) : GrossenChar 𝔪 T where
  toHom := ψ.toHom * (circleOfChar η).comp (idealClass 𝔪)
  map_principal J α hα hpos hJ := by
    have h1 : idealClass 𝔪 J = 1 :=
      (idealClass_eq_one_iff_exists_generator_fin J).mpr ⟨α, hα, hJ⟩
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, h1, map_one, mul_one]
    exact ψ.map_principal J α hα hpos hJ

theorem twist_val_of_mem (ψ : GrossenChar 𝔪 T) (η : RayClassCharacter 𝔪) {J : Ideal (𝓞 K)}
    (h : J ∈ integralIdealsPrimeTo 𝔪) :
    (ψ.twist η).val J = ψ.val J * ((η (idealClass 𝔪 ⟨J, h⟩) : ℂˣ) : ℂ) := by
  rw [val_of_mem _ h, val_of_mem _ h]
  rfl

end GrossenChar




theorem exists_unit_of_spanSingleton_eq_one {x : Kˣ}
    (h : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (x : K) := by
  have hx : (x : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
    h ▸ FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).mp hx
  have h' : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((x⁻¹ : Kˣ) : K) = 1 := by
    have := FractionalIdeal.spanSingleton_mul_spanSingleton (S := (𝓞 K)⁰)
      (x : K) ((x⁻¹ : Kˣ) : K)
    rw [h, one_mul, Units.mul_inv, FractionalIdeal.spanSingleton_one] at this
    exact this
  have hx' : ((x⁻¹ : Kˣ) : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
    h' ▸ FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).mp hx'
  have hab : a * b = 1 := by
    apply RingOfIntegers.coe_injective
    have : algebraMap (𝓞 K) K (a * b) = 1 := by rw [map_mul, ha, hb, Units.mul_inv]
    simpa using this
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩



theorem exists_grossenChar (𝔪 : Modulus K) (T : InfType K) (hinf : 𝔪.infinitePart = ∅)
    (hU : ∀ u : (𝓞 K)ˣ, (u : 𝓞 K) - 1 ∈ 𝔪.finitePart →
      (∀ w ∈ 𝔪.infinitePart,
        0 < InfinitePlace.embedding_of_isReal w.2 (algebraMap (𝓞 K) K (u : 𝓞 K))) →
      T.eval ((u : 𝓞 K) : K) = 1) :
    Nonempty (GrossenChar 𝔪 T) := by
  let lam : congruenceSubgroup 𝔪 →* Circle := T.evalCircle.comp (congruenceSubgroup 𝔪).subtype
  have hker : (rayHom 𝔪).ker ≤ lam.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have h2 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((x.1 : Kˣ) : K) = 1 := by
      have := congrArg (fun I : fracPrimeTo 𝔪 => (I.1 : FractionalIdeal (𝓞 K)⁰ K)) hx
      simpa [rayHom] using this
    obtain ⟨u, hu⟩ := exists_unit_of_spanSingleton_eq_one h2
    obtain ⟨a, b, ha0, hb0, hca, hcb, hsub, hxab⟩ := x.2
    have hab : a = b * (u : 𝓞 K) := by
      apply RingOfIntegers.coe_injective
      have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
      have : (u : K) = (a : K) / (b : K) := hu.trans hxab
      have h1 : (b : K) * (u : K) = (a : K) := by rw [this, mul_div_cancel₀ _ hbK]
      simpa using h1.symm
    have hbmul : b * ((u : 𝓞 K) - 1) ∈ 𝔪.finitePart := by
      have : b * ((u : 𝓞 K) - 1) = a - b := by rw [hab]; ring
      rw [this]; exact hsub
    have husub : (u : 𝓞 K) - 1 ∈ 𝔪.finitePart := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hcb
      obtain ⟨r, hr, s, hs, hrs⟩ := hcb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      have : (u : 𝓞 K) - 1 = c * (b * ((u : 𝓞 K) - 1)) + s * ((u : 𝓞 K) - 1) := by
        calc (u : 𝓞 K) - 1 = (b * c + s) * ((u : 𝓞 K) - 1) := by rw [hrs, one_mul]
          _ = c * (b * ((u : 𝓞 K) - 1)) + s * ((u : 𝓞 K) - 1) := by ring
      rw [this]
      exact 𝔪.finitePart.add_mem (𝔪.finitePart.mul_mem_left c hbmul) (𝔪.finitePart.mul_mem_right _ hs)
    apply Circle.ext
    show T.eval ((x.1 : Kˣ) : K) = ((1 : Circle) : ℂ)
    rw [← hu, Circle.coe_one]
    exact hU u husub (fun w hw => by rw [hinf] at hw; exact absurd hw (Finset.notMem_empty _))
  obtain ⟨g, hg⟩ := exists_circle_extension_of_hom (rayHom 𝔪) lam hker
  refine ⟨{ toHom := g.comp (integralToFrac 𝔪)
            map_principal := fun J α hα _ hJ => ?_ }⟩
  have hα0 : α ≠ 0 := by
    intro h0; subst h0
    exact J.2.1 (by simpa using hJ)
  have hαne : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα0
  let x : congruenceSubgroup 𝔪 := ⟨Units.mk0 (α : K) hαne, α, 1, hα0, one_ne_zero, hJ ▸ J.2.2, by simp, hα, by simp⟩
  have hJx : integralToFrac 𝔪 J = rayHom 𝔪 x := by
    apply Subtype.ext; apply Units.ext
    change (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K)
    rw [hJ, FractionalIdeal.coeIdeal_span_singleton]
  rw [MonoidHom.comp_apply, hJx, hg]
  rfl

end ManinKP.Kai
end
end

-- === M72 53: Mathproof.Manin72Full.Kai.HeckeBridgeDecomp ===
section
section












namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
  Module
open scoped ComplexConjugate

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} [NeZero q] (Φ : (ι → ℤ) → ℂ) (T : InfType K)


theorem resPart_mul_congr (hΦ : QPeriodic q Φ) {x α : 𝓞 K} (hx : x ∈ a)
    (hα : α - 1 ∈ Ideal.span {((q : ℕ) : 𝓞 K)}) : resPart β Φ (x * α) = resPart β Φ x := by
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.mp hα
  have hxα : x * α ∈ a := a.mul_mem_right _ hx
  have hy : x * γ ∈ a := a.mul_mem_right _ hx
  have heq : (⟨x * α, hxα⟩ : a) = ⟨x, hx⟩ + ((q : ℕ) : ℤ) • (⟨x * γ, hy⟩ : a) := by
    apply Subtype.ext
    have hα' : α = 1 + γ * q := by rw [hγ]; ring
    show x * α = ((⟨x, hx⟩ + ((q : ℕ) : ℤ) • (⟨x * γ, hy⟩ : a) : a) : 𝓞 K)
    rw [Submodule.coe_add, AddSubgroupClass.coe_zsmul, zsmul_eq_mul, hα']
    push_cast
    ring
  unfold resPart
  rw [dif_pos hxα, dif_pos hx, heq, map_add, map_zsmul,
    ← hΦ (fun i => β.repr ⟨x, hx⟩ i) (fun i => β.repr ⟨x * γ, hy⟩ i)]
  congr 1


theorem heckeVal_mul_congr (hΦ : QPeriodic q Φ) {x α : 𝓞 K} (hx : x ∈ a) (hx0 : x ≠ 0)
    (hα0 : α ≠ 0) (hα : α - 1 ∈ Ideal.span {((q : ℕ) : 𝓞 K)}) :
    heckeVal β Φ T (x * α) = heckeVal β Φ T x * T.eval (α : K) := by
  unfold heckeVal
  rw [resPart_mul_congr β Φ hΦ hx hα]
  have h : ((x * α : 𝓞 K) : K) = (x : K) * (α : K) := by simp
  rw [h, T.eval_mul _ _ (RingOfIntegers.coe_ne_zero_iff.mpr hx0)
    (RingOfIntegers.coe_ne_zero_iff.mpr hα0)]
  ring


theorem idealVal_mul_span (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T) (J : Ideal (𝓞 K))
    (hJ : a * J ≠ ⊥) {α : 𝓞 K} (hα0 : α ≠ 0) (hα : α - 1 ∈ Ideal.span {((q : ℕ) : 𝓞 K)}) :
    idealVal β Φ T (J * Ideal.span {α}) = idealVal β Φ T J * T.eval (α : K) := by
  by_cases hP : (a * J).IsPrincipal
  · obtain ⟨⟨x, hx⟩⟩ := hP
    have hx' : Ideal.span {x} = a * J := hx.symm
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hJ
      rw [← hx']
      simp
    have hxm : x ∈ a * J := by rw [← hx']; exact Ideal.mem_span_singleton_self x
    have hxa : x ∈ a := Ideal.mul_le_left hxm
    rw [idealVal_eq_of_span β Φ T hU J x hx0 hx',
      idealVal_eq_of_span β Φ T hU _ (x * α) (mul_ne_zero hx0 hα0)
        (by rw [← mul_assoc, ← hx', Ideal.span_singleton_mul_span_singleton])]
    exact heckeVal_mul_congr β Φ T hΦ hxa hx0 hα0 hα
  · have hP' : ¬ (a * (J * Ideal.span {α})).IsPrincipal := by
      rintro ⟨⟨y, hy⟩⟩
      have hy' : Ideal.span {y} = a * J * Ideal.span {α} := by rw [mul_assoc]; exact hy.symm
      have hymem : y ∈ a * J * Ideal.span {α} := by
        rw [← hy']; exact Ideal.mem_span_singleton_self y
      obtain ⟨z, hz, rfl⟩ := Ideal.mem_mul_span_singleton.mp hymem
      apply hP
      refine ⟨⟨z, ?_⟩⟩
      have hα' : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K)) := by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact hα0
      rw [← Ideal.span_singleton_mul_span_singleton] at hy'
      exact (mul_right_cancel₀ hα' hy').symm
    unfold idealVal
    rw [dif_neg hP, dif_neg hP', zero_mul]


theorem idealVal_eq_zero_of_unit (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T) (u : (𝓞 K)ˣ)
    (hu : (u : 𝓞 K) - 1 ∈ Ideal.span {((q : ℕ) : 𝓞 K)}) (hne : T.eval ((u : 𝓞 K) : K) ≠ 1)
    (J : Ideal (𝓞 K)) (hJ : a * J ≠ ⊥) : idealVal β Φ T J = 0 := by
  by_cases hP : (a * J).IsPrincipal
  · obtain ⟨⟨x, hx⟩⟩ := hP
    have hx' : Ideal.span {x} = a * J := hx.symm
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hJ
      rw [← hx']
      simp
    have hxm : x ∈ a * J := by rw [← hx']; exact Ideal.mem_span_singleton_self x
    have hxa : x ∈ a := Ideal.mul_le_left hxm
    rw [idealVal_eq_of_span β Φ T hU J x hx0 hx']
    have h1 : heckeVal β Φ T (x * u) = heckeVal β Φ T x := by
      rw [mul_comm]; exact hU u x hxa hx0
    have h2 := heckeVal_mul_congr β Φ T hΦ hxa hx0 u.ne_zero hu
    rw [h1] at h2
    have h3 : heckeVal β Φ T x * (T.eval ((u : 𝓞 K) : K) - 1) = 0 := by
      rw [mul_sub, mul_one, ← h2, sub_self]
    exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hne)
  · unfold idealVal
    rw [dif_neg hP]



theorem idealVal_eq_zero_of_isEmpty (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T)
    (h : IsEmpty (GrossenChar (qMod K q) T)) (J : Ideal (𝓞 K)) (hJ : a * J ≠ ⊥) :
    idealVal β Φ T J = 0 := by
  by_contra hne
  have hex : Nonempty (GrossenChar (qMod K q) T) :=
    exists_grossenChar _ T rfl fun u hu _ => by
      by_contra hu1
      exact hne (idealVal_eq_zero_of_unit β Φ T hΦ hU u hu hu1 J hJ)
  exact hex.elim fun ψ => h.false ψ


theorem norm_idealVal_le (hb : ∀ v, ‖Φ v‖ ≤ 1) (hU : UnitTwisted β Φ T) (J : Ideal (𝓞 K))
    (hJ : a * J ≠ ⊥) : ‖idealVal β Φ T J‖ ≤ 1 := by
  by_cases hP : (a * J).IsPrincipal
  · obtain ⟨⟨x, hx⟩⟩ := hP
    have hx' : Ideal.span {x} = a * J := hx.symm
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hJ
      rw [← hx']
      simp
    rw [idealVal_eq_of_span β Φ T hU J x hx0 hx']
    unfold heckeVal
    rw [norm_mul, T.norm_eval _ (RingOfIntegers.coe_ne_zero_iff.mpr hx0), mul_one]
    unfold resPart
    split_ifs
    · exact hb _
    · simp
  · unfold idealVal
    rw [dif_neg hP]
    simp




noncomputable def classG (ψ : GrossenChar (qMod K q) T) (J : integralIdealsPrimeTo (qMod K q)) :
    ℂ :=
  idealVal β Φ T (J : Ideal (𝓞 K)) * conj (ψ.toHom J : ℂ)

theorem classG_mul (ha : a ≠ ⊥) (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T)
    (ψ : GrossenChar (qMod K q) T) (J P : integralIdealsPrimeTo (qMod K q)) (α : 𝓞 K)
    (hα : α - 1 ∈ Ideal.span {((q : ℕ) : 𝓞 K)}) (hP : (P : Ideal (𝓞 K)) = Ideal.span {α}) :
    classG β Φ T ψ (J * P) = classG β Φ T ψ J := by
  have hα0 : α ≠ 0 := ne_zero_of_coe_eq_span_singleton hP
  have hJ0 : a * (J : Ideal (𝓞 K)) ≠ ⊥ := fun h =>
    (Ideal.mul_eq_bot.mp h).elim ha (ne_bot_of_mem_integralIdealsPrimeTo J)
  have hψ : (ψ.toHom P : ℂ) = T.eval (α : K) :=
    ψ.map_principal P α hα (fun w hw => absurd hw (Finset.notMem_empty _)) hP
  have h1 : T.eval (α : K) * conj (T.eval (α : K)) = 1 := by
    rw [Complex.mul_conj', T.norm_eval _ (RingOfIntegers.coe_ne_zero_iff.mpr hα0)]
    simp
  unfold classG
  rw [Submonoid.coe_mul, hP, idealVal_mul_span β Φ T hΦ hU _ hJ0 hα0 hα, map_mul, Circle.coe_mul,
    hψ, map_mul]
  calc idealVal β Φ T (J : Ideal (𝓞 K)) * T.eval (α : K) *
        (conj (ψ.toHom J : ℂ) * conj (T.eval (α : K)))
      = idealVal β Φ T (J : Ideal (𝓞 K)) * conj (ψ.toHom J : ℂ) *
          (T.eval (α : K) * conj (T.eval (α : K))) := by ring
    _ = _ := by rw [h1, mul_one]


theorem classG_congr (ha : a ≠ ⊥) (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T)
    (ψ : GrossenChar (qMod K q) T) {J J' : integralIdealsPrimeTo (qMod K q)}
    (h : idealClass (qMod K q) J = idealClass (qMod K q) J') :
    classG β Φ T ψ J = classG β Φ T ψ J' := by
  obtain ⟨J'', hJ''⟩ := idealClass_surjective (qMod K q) (idealClass (qMod K q) J')⁻¹
  have h1 : idealClass (qMod K q) (J * J'') = 1 := by rw [map_mul, hJ'', h, mul_inv_cancel]
  have h2 : idealClass (qMod K q) (J' * J'') = 1 := by rw [map_mul, hJ'', mul_inv_cancel]
  obtain ⟨α, hα, hαJ⟩ := (idealClass_eq_one_iff_exists_generator_fin _).mp h1
  obtain ⟨α', hα', hαJ'⟩ := (idealClass_eq_one_iff_exists_generator_fin _).mp h2
  rw [← classG_mul β Φ T ha hΦ hU ψ J (J' * J'') α' hα' hαJ',
    ← classG_mul β Φ T ha hΦ hU ψ J' (J * J'') α hα hαJ]
  congr 1
  exact mul_left_comm _ _ _


noncomputable def classFn (ψ : GrossenChar (qMod K q) T) (r : RayClassGroup (qMod K q)) : ℂ :=
  classG β Φ T ψ (Classical.choose (idealClass_surjective (qMod K q) r))

theorem classFn_idealClass (ha : a ≠ ⊥) (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T)
    (ψ : GrossenChar (qMod K q) T) (J : integralIdealsPrimeTo (qMod K q)) :
    classFn β Φ T ψ (idealClass (qMod K q) J) = classG β Φ T ψ J :=
  classG_congr β Φ T ha hΦ hU ψ (Classical.choose_spec (idealClass_surjective (qMod K q) _))





theorem idealVal_decomp (ha : a ≠ ⊥) (hΦ : QPeriodic q Φ) (hb : ∀ v, ‖Φ v‖ ≤ 1)
    (hU : UnitTwisted β Φ T) (ψ : GrossenChar (qMod K q) T) :
    ∃ c : RayClassCharacter (qMod K q) → ℂ, (∀ η, ‖c η‖ ≤ 1) ∧
      (∀ J ∈ integralIdealsPrimeTo (qMod K q),
        idealVal β Φ T J = ∑ η : RayClassCharacter (qMod K q), c η * (ψ.twist η).val J) ∧
      (Nat.card (RayClassGroup (qMod K q)) : ℂ) * c 1 =
        ∑ᶠ r : RayClassGroup (qMod K q), classFn β Φ T ψ r := by
  have hg : ∀ r, ‖classFn β Φ T ψ r‖ ≤ 1 := fun r => by
    unfold classFn classG
    rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]
    exact norm_idealVal_le β Φ T hb hU _ fun h =>
      (Ideal.mul_eq_bot.mp h).elim ha (ne_bot_of_mem_integralIdealsPrimeTo _)
  obtain ⟨c, hc, hdec, hc1⟩ := fourier_decomp (classFn β Φ T ψ) hg
  refine ⟨c, hc, fun J hJ => ?_, hc1⟩
  have h1 := hdec (idealClass (qMod K q) ⟨J, hJ⟩)
  rw [classFn_idealClass β Φ T ha hΦ hU ψ] at h1
  have hψ : conj (ψ.toHom ⟨J, hJ⟩ : ℂ) * (ψ.toHom ⟨J, hJ⟩ : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]
    simp
  have h2 : idealVal β Φ T J = classG β Φ T ψ ⟨J, hJ⟩ * (ψ.toHom ⟨J, hJ⟩ : ℂ) := by
    unfold classG
    rw [mul_assoc, hψ, mul_one]
  rw [h2, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [GrossenChar.twist_val_of_mem _ _ hJ, ψ.val_of_mem hJ]
  ring

end ManinKP.Kai
end
end

-- === M72 54: Mathproof.Manin72Full.Kai.HeckeBridgeGen ===
section
section








namespace ManinKP.Kai

open NumberField Module Finset ManinKP.PrimeAP3

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) [NeZero q]


abbrev qIdeal (K : Type*) [Field K] [NumberField K] (q : ℕ) : Ideal (𝓞 K) :=
  Ideal.span {((q : ℕ) : 𝓞 K)}

omit [Fintype ι] [DecidableEq ι] [NeZero q] in
theorem repr_equivFun_symm [Fintype ι] (k : ι → ℤ) (i : ι) :
    β.repr (β.equivFun.symm k) i = k i := by
  show β.equivFun (β.equivFun.symm k) i = k i
  rw [LinearEquiv.apply_symm_apply]

omit [DecidableEq ι] [NeZero q] in

theorem mem_qa_iff {y : 𝓞 K} (hy : y ∈ a) :
    y ∈ qIdeal K q * a ↔ ∀ i, (q : ℤ) ∣ β.repr ⟨y, hy⟩ i := by
  constructor
  · intro h i
    obtain ⟨z, hz, hzy⟩ := Ideal.mem_span_singleton_mul.mp h
    have h1 : (⟨y, hy⟩ : a) = ((q : ℕ) : ℤ) • (⟨z, hz⟩ : a) := by
      apply Subtype.ext
      show y = (((((q : ℕ) : ℤ) • (⟨z, hz⟩ : a) : a)) : 𝓞 K)
      rw [AddSubgroupClass.coe_zsmul, zsmul_eq_mul, Int.cast_natCast]
      exact hzy.symm
    rw [h1, map_zsmul]
    exact ⟨β.repr ⟨z, hz⟩ i, by simp⟩
  · intro h
    choose k hk using h
    have h1 : (⟨y, hy⟩ : a) = ((q : ℕ) : ℤ) • β.equivFun.symm k := by
      apply β.repr.injective
      ext i
      rw [map_zsmul, Finsupp.smul_apply, repr_equivFun_symm, hk i, smul_eq_mul]
    have h2 : y = ((q : ℕ) : 𝓞 K) * ((β.equivFun.symm k : a) : 𝓞 K) := by
      have h3 : y = ((((q : ℕ) : ℤ) • β.equivFun.symm k : a) : 𝓞 K) :=
        congrArg Subtype.val h1
      rw [AddSubgroupClass.coe_zsmul, zsmul_eq_mul, Int.cast_natCast] at h3
      exact h3
    rw [h2]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (β.equivFun.symm k).2


noncomputable def redCoord {y : 𝓞 K} (hy : y ∈ a) : ι → ℕ :=
  fun i => (β.repr ⟨y, hy⟩ i % (q : ℤ)).toNat

omit [DecidableEq ι] in
theorem cast_redCoord {y : 𝓞 K} (hy : y ∈ a) (i : ι) :
    ((redCoord β q hy i : ℕ) : ℤ) = β.repr ⟨y, hy⟩ i % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne q)))

theorem redCoord_mem_grid {y : 𝓞 K} (hy : y ∈ a) : redCoord β q hy ∈ grid ι q := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
  have h1 := cast_redCoord β q hy i
  have h2 : β.repr ⟨y, hy⟩ i % (q : ℤ) < q :=
    Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  omega

theorem pt_redCoord_sub_mem {y : 𝓞 K} (hy : y ∈ a) :
    pt β (fun i => (redCoord β q hy i : ℤ)) - y ∈ qIdeal K q * a := by
  rw [mem_qa_iff β q (a.sub_mem (pt_mem β _) hy)]
  intro i
  have h1 : (⟨pt β (fun i => (redCoord β q hy i : ℤ)) - y, a.sub_mem (pt_mem β _) hy⟩ : a) =
      ⟨pt β (fun i => (redCoord β q hy i : ℤ)), pt_mem β _⟩ - ⟨y, hy⟩ := rfl
  rw [h1, map_sub, Finsupp.sub_apply, repr_pt, cast_redCoord]
  exact ⟨-(β.repr ⟨y, hy⟩ i / (q : ℤ)), by rw [Int.emod_def]; ring⟩

theorem eq_redCoord_of_sub_mem {y : 𝓞 K} (hy : y ∈ a) {u : ι → ℕ} (hu : u ∈ grid ι q)
    (h : pt β (fun i => (u i : ℤ)) - y ∈ qIdeal K q * a) : u = redCoord β q hy := by
  funext i
  rw [mem_qa_iff β q (a.sub_mem (pt_mem β _) hy)] at h
  have hd := h i
  have h1 : (⟨pt β (fun i => (u i : ℤ)) - y, a.sub_mem (pt_mem β _) hy⟩ : a) =
      ⟨pt β (fun i => (u i : ℤ)), pt_mem β _⟩ - ⟨y, hy⟩ := rfl
  rw [h1, map_sub, Finsupp.sub_apply, repr_pt] at hd
  have hlt : u i < q := Finset.mem_range.mp (Fintype.mem_piFinset.mp hu i)
  have h2 : ((u i : ℕ) : ℤ) % (q : ℤ) = β.repr ⟨y, hy⟩ i % (q : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  have h3 : ((u i : ℕ) : ℤ) % (q : ℤ) = u i :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  have h4 := cast_redCoord β q hy i
  omega

omit [Fintype ι] [DecidableEq ι] [NeZero q] in
theorem isGen_congr {y y' : 𝓞 K} (h : y - y' ∈ qIdeal K q * a) :
    Ideal.span {y} ⊔ qIdeal K q * a = Ideal.span {y'} ⊔ qIdeal K q * a := by
  apply le_antisymm
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
    have h1 : y = y' + (y - y') := by ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right h)
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
    have h1 : y' = y + -(y - y') := by ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right (neg_mem h))

section Gen

variable {x0 : 𝓞 K} (hx0 : x0 ∈ a) (hgen : Ideal.span {x0} ⊔ qIdeal K q * a = a)
include hx0 hgen

omit [Fintype ι] [DecidableEq ι] [NeZero q] in

theorem mul_mem_qa_iff (ha : a ≠ ⊥) {c : 𝓞 K} : x0 * c ∈ qIdeal K q * a ↔ c ∈ qIdeal K q := by
  constructor
  · intro h
    have h1 : Ideal.span {c} * a ≤ qIdeal K q * a := by
      rw [Ideal.span_singleton_mul_le_iff]
      intro z hz
      have hz' : z ∈ Ideal.span {x0} ⊔ qIdeal K q * a := by rw [hgen]; exact hz
      obtain ⟨p, hp, w, hw, rfl⟩ := Submodule.mem_sup.mp hz'
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      have h2 : c * (r * x0 + w) = r * (x0 * c) + c * w := by ring
      rw [h2]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ hw)
    have h2 : qIdeal K q ∣ Ideal.span {c} :=
      (mul_dvd_mul_iff_right ha).mp (Ideal.dvd_iff_le.mpr h1)
    exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp h2)
  · intro h
    rw [mul_comm x0 c]
    exact Ideal.mul_mem_mul h hx0

omit [Fintype ι] [DecidableEq ι] [NeZero q] in
theorem isGen_mul {c c' : 𝓞 K} (h : c * c' - 1 ∈ qIdeal K q) :
    Ideal.span {x0 * c} ⊔ qIdeal K q * a = a := by
  apply le_antisymm
  · exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (a.mul_mem_right _ hx0))
      Ideal.mul_le_right
  · intro z hz
    have hz' : z ∈ Ideal.span {x0} ⊔ qIdeal K q * a := by rw [hgen]; exact hz
    have hx : x0 ∈ Ideal.span {x0 * c} ⊔ qIdeal K q * a := by
      have h1 : x0 * c * c' + -((c * c' - 1) * x0) = x0 := by ring
      have h2 : x0 * c * c' + -((c * c' - 1) * x0) ∈
          Ideal.span {x0 * c} ⊔ qIdeal K q * a :=
        Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
          (Ideal.mem_sup_right (neg_mem (Ideal.mul_mem_mul h hx0)))
      rwa [h1] at h2
    exact (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hx) le_sup_right) hz'

omit [Fintype ι] [DecidableEq ι] [NeZero q] in
theorem exists_unit_of_isGen (ha : a ≠ ⊥) {y : 𝓞 K} (hy : y ∈ a)
    (hygen : Ideal.span {y} ⊔ qIdeal K q * a = a) :
    ∃ c c' : 𝓞 K, c * c' - 1 ∈ qIdeal K q ∧ y - x0 * c ∈ qIdeal K q * a := by
  have hy' : y ∈ Ideal.span {x0} ⊔ qIdeal K q * a := by rw [hgen]; exact hy
  obtain ⟨p, hp, z, hz, hpz⟩ := Submodule.mem_sup.mp hy'
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  have hx' : x0 ∈ Ideal.span {y} ⊔ qIdeal K q * a := by rw [hygen]; exact hx0
  obtain ⟨p', hp', z', hz', hpz'⟩ := Submodule.mem_sup.mp hx'
  obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp hp'
  refine ⟨c, c', ?_, ?_⟩
  · rw [← mul_mem_qa_iff q hx0 hgen ha]
    have h1 : x0 * (c * c' - 1) = -(c' * z + z') := by
      rw [← hpz] at hpz'
      linear_combination hpz'
    rw [h1]
    exact neg_mem (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hz) hz')
  · have h1 : y - x0 * c = z := by rw [← hpz]; ring
    rw [h1]
    exact hz

end Gen





theorem sum_genGrid (ha : a ≠ ⊥) {x0 : 𝓞 K} (hx0 : x0 ∈ a)
    (hgen : Ideal.span {x0} ⊔ qIdeal K q * a = a) (Φ : (ι → ℤ) → ℂ) (hΦ : QPeriodic q Φ)
    {G : Type*} [Fintype G] (s : G → 𝓞 K)
    (hinv : ∀ g, ∃ c' : 𝓞 K, s g * c' - 1 ∈ qIdeal K q)
    (hsinj : ∀ g g', s g - s g' ∈ qIdeal K q → g = g')
    (hssurj : ∀ c c' : 𝓞 K, c * c' - 1 ∈ qIdeal K q → ∃ g, c - s g ∈ qIdeal K q) :
    ∑ g : G, resPart β Φ (x0 * s g) = ∑ u ∈ genGrid β q, Φ (fun i => (u i : ℤ)) ∧
    Fintype.card G = (genGrid β q).card := by
  classical
  have hm : ∀ g : G, x0 * s g ∈ a := fun g => a.mul_mem_right _ hx0
  have hmaps : ∀ g : G, redCoord β q (hm g) ∈ genGrid β q := by
    intro g
    obtain ⟨c', hc'⟩ := hinv g
    refine Finset.mem_filter.mpr ⟨redCoord_mem_grid β q _, ?_⟩
    rw [isGen_congr q (pt_redCoord_sub_mem β q (hm g))]
    exact isGen_mul q hx0 hgen hc'
  have hinj : ∀ g g' : G, redCoord β q (hm g) = redCoord β q (hm g') → g = g' := by
    intro g g' h
    have h1 := pt_redCoord_sub_mem β q (hm g)
    have h2 := pt_redCoord_sub_mem β q (hm g')
    rw [h] at h1
    have h3 : x0 * (s g - s g') ∈ qIdeal K q * a := by
      have := (qIdeal K q * a).sub_mem h2 h1
      have h4 : pt β (fun i => (redCoord β q (hm g') i : ℤ)) - x0 * s g' -
          (pt β (fun i => (redCoord β q (hm g') i : ℤ)) - x0 * s g) =
          x0 * (s g - s g') := by ring
      rwa [h4] at this
    exact hsinj g g' ((mul_mem_qa_iff q hx0 hgen ha).mp h3)
  have hsurj : ∀ u ∈ genGrid β q, ∃ g : G, redCoord β q (hm g) = u := by
    intro u hu
    obtain ⟨hug, hugen⟩ := Finset.mem_filter.mp hu
    obtain ⟨c, c', hcc, hyc⟩ := exists_unit_of_isGen q hx0 hgen ha (pt_mem β _) hugen
    obtain ⟨g, hg⟩ := hssurj c c' hcc
    refine ⟨g, (eq_redCoord_of_sub_mem β q (hm g) hug ?_).symm⟩
    have h2 : pt β (fun i => (u i : ℤ)) - x0 * s g =
        (pt β (fun i => (u i : ℤ)) - x0 * c) + x0 * (c - s g) := by ring
    rw [h2]
    exact Ideal.add_mem _ hyc ((mul_mem_qa_iff q hx0 hgen ha).mpr hg)
  have hval : ∀ g : G, resPart β Φ (x0 * s g) = Φ (fun i => (redCoord β q (hm g) i : ℤ)) := by
    intro g
    unfold resPart
    rw [dif_pos (hm g),
      ← hΦ (fun i => (redCoord β q (hm g) i : ℤ)) (fun i => β.repr ⟨_, hm g⟩ i / (q : ℤ))]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cast_redCoord]
    exact (Int.emod_add_mul_ediv _ _).symm
  constructor
  · exact Finset.sum_bij (fun g _ => redCoord β q (hm g)) (fun g _ => hmaps g)
      (fun g _ g' _ h => hinj g g' h) (fun u hu => by
        obtain ⟨g, hg⟩ := hsurj u hu
        exact ⟨g, Finset.mem_univ _, hg⟩) (fun g _ => hval g)
  · rw [← Finset.card_univ]
    exact Finset.card_bij (fun g _ => redCoord β q (hm g)) (fun g _ => hmaps g)
      (fun g _ g' _ h => hinj g g' h) (fun u hu => by
        obtain ⟨g, hg⟩ := hsurj u hu
        exact ⟨g, Finset.mem_univ _, hg⟩)

end ManinKP.Kai
end
end

-- === M72 55: sign_zpow_eq_one ===
section
namespace ManinKP.Kai
theorem sign_zpow_eq_one (r : ℝ) (hr : r ≠ 0) (k : ℤ) (h : Odd k → 0 < r) :
    ((r : ℂ) / ((‖(r : ℂ)‖ : ℝ) : ℂ)) ^ k = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hk : Even k := by
      rw [← Int.not_odd_iff_even]
      exact fun ho => absurd (h ho) (not_lt.mpr hneg.le)
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    rw [abs_of_neg hneg, Complex.ofReal_neg, div_neg, div_self hr']
    exact hk.neg_one_zpow
  · have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    rw [abs_of_pos hpos, div_self hr', one_zpow]
end ManinKP.Kai
end

-- === M72 56: Mathproof.Manin72Full.Kai.HeckeBridgeNorm ===
section
section








namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]


theorem InfType.IsNormType.unique {T : InfType K} {t t' : ℝ} (h : T.IsNormType t)
    (h' : T.IsNormType t') : t = t' := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have h1 := (h w).1
  rw [(h' w).1] at h1
  have hm : ((mult w : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr mult_pos.ne'
  exact (mul_right_cancel₀ hm h1).symm


theorem InfType.eval_of_isNormType {T : InfType K} {t : ℝ} (hT : T.IsNormType t) {x : K}
    (hx : x ≠ 0) :
    T.eval x =
      Complex.exp (((t * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hfac : ∀ w : InfinitePlace K,
      (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w *
        Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * ((mult w : ℝ) * Real.log (w x)) : ℝ) : ℂ)) := by
    intro w
    have hang : (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w = 1 := by
      rcases w.isReal_or_isComplex with hw | hw
      · have hne : InfinitePlace.embedding_of_isReal hw x ≠ 0 := (map_ne_zero _).mpr hx
        rw [← InfinitePlace.embedding_of_isReal_apply hw x]
        exact sign_zpow_eq_one _ hne _ fun ho =>
          absurd ((hT w).2.1 hw) (Int.not_even_iff_odd.mpr ho)
      · rw [(hT w).2.2 hw, zpow_zero]
    rw [hang, one_mul, (hT w).1, InfinitePlace.norm_embedding_eq, mul_assoc]
  unfold InfType.eval
  rw [Finset.prod_congr rfl fun w _ => hfac w, ← Complex.exp_sum]
  congr 1
  have hlog : Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) =
      ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w x) := by
    rw [← InfinitePlace.prod_eq_abs_norm, Real.log_prod]
    · exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
    · intro w _
      refine pow_ne_zero _ ?_
      rw [← InfinitePlace.norm_embedding_eq]
      exact norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hx)
  rw [hlog, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

theorem abs_norm_eq_absNorm (α : 𝓞 K) :
    ((|Algebra.norm ℚ (α : K)| : ℚ) : ℝ) = (Ideal.absNorm (Ideal.span {α}) : ℝ) := by
  rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  simp



noncomputable def GrossenChar.ofNorm (𝔪 : Modulus K) {T : InfType K} {t : ℝ}
    (hT : T.IsNormType t) : GrossenChar 𝔪 T where
  toHom :=
    { toFun := fun J => Circle.exp (t * Real.log (Ideal.absNorm (J : Ideal (𝓞 K))))
      map_one' := by simp
      map_mul' := fun I J => by
        have hI : ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr fun h =>
            ne_bot_of_mem_integralIdealsPrimeTo I (Ideal.absNorm_eq_zero_iff.mp h)
        have hJ : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr fun h =>
            ne_bot_of_mem_integralIdealsPrimeTo J (Ideal.absNorm_eq_zero_iff.mp h)
        rw [Submonoid.coe_mul, map_mul Ideal.absNorm, Nat.cast_mul, Real.log_mul hI hJ, mul_add,
          Circle.exp_add] }
  map_principal J α _ _ hJ := by
    have hα0 : (α : K) ≠ 0 :=
      RingOfIntegers.coe_ne_zero_iff.mpr (ne_zero_of_coe_eq_span_singleton hJ)
    show ((Circle.exp (t * Real.log (Ideal.absNorm (J : Ideal (𝓞 K))))) : ℂ) = T.eval (α : K)
    rw [Circle.coe_exp, InfType.eval_of_isNormType hT hα0, abs_norm_eq_absNorm, hJ]

theorem GrossenChar.ofNorm_val (𝔪 : Modulus K) {T : InfType K} {t : ℝ} (hT : T.IsNormType t)
    {J : Ideal (𝓞 K)} (hJ : J ∈ integralIdealsPrimeTo 𝔪) :
    (GrossenChar.ofNorm 𝔪 hT).val J =
      ((Ideal.absNorm J : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hne0 : J ≠ ⊥ := ne_bot_of_mem_integralIdealsPrimeTo ⟨J, hJ⟩
  have hne : ((Ideal.absNorm J : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr fun h => hne0 (Ideal.absNorm_eq_zero_iff.mp h))
  rw [GrossenChar.val_of_mem _ hJ, Complex.cpow_def_of_ne_zero hne,
    ← Complex.ofReal_log (Nat.cast_nonneg _)]
  show ((Circle.exp (t * Real.log (Ideal.absNorm J))) : ℂ) = _
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring


theorem InfType.eval_eq_absNorm_cpow {T : InfType K} {t : ℝ} (hT : T.IsNormType t) {α : 𝓞 K}
    (hα : α ≠ 0) :
    T.eval (α : K) =
      ((Ideal.absNorm (Ideal.span {α}) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hne0 : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K)) := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hα
  have hne : ((Ideal.absNorm (Ideal.span {α}) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr fun h => hne0 (Ideal.absNorm_eq_zero_iff.mp h))
  rw [InfType.eval_of_isNormType hT (RingOfIntegers.coe_ne_zero_iff.mpr hα), abs_norm_eq_absNorm,
    Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

end ManinKP.Kai
end
end

-- === M72 57: Mathproof.Manin72Full.Kai.MinorIdeals ===
section
section











namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Finset

variable {K : Type*} [Field K] [NumberField K]

lemma finite_dvd_ideal {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) : {d : Ideal (𝓞 K) | d ∣ c}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (Ideal.absNorm c)).subset fun d hd =>
    Nat.le_of_dvd (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))
      (map_dvd Ideal.absNorm hd)


noncomputable def idealDivs (c : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  if hc : c = ⊥ then ∅ else (finite_dvd_ideal hc).toFinset

lemma mem_idealDivs {c d : Ideal (𝓞 K)} (hc : c ≠ ⊥) : d ∈ idealDivs c ↔ d ∣ c := by
  unfold idealDivs; rw [dif_neg hc, Set.Finite.mem_toFinset]; rfl

lemma ne_bot_of_dvd {c d : Ideal (𝓞 K)} (hc : c ≠ ⊥) (h : d ∣ c) : d ≠ ⊥ := by
  rintro rfl; exact hc (zero_dvd_iff.mp h)

lemma isMaximal_of_prime {p : Ideal (𝓞 K)} (hp : p.IsPrime) (hp0 : p ≠ ⊥) : p.IsMaximal :=
  hp.isMaximal hp0

lemma vonMangoldtK_primePow {p : Ideal (𝓞 K)} (hp : p.IsPrime) (hp0 : p ≠ ⊥) {j : ℕ}
    (hj : 1 ≤ j) : vonMangoldtK (p ^ j) = Real.log (Ideal.absNorm p) := by
  have h : ∃ q : Ideal (𝓞 K), q.IsPrime ∧ q ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ p ^ j = q ^ m :=
    ⟨p, hp, hp0, j, hj, rfl⟩
  unfold vonMangoldtK
  rw [dif_pos h]
  obtain ⟨hq, hq0, m, hm, hpq⟩ := h.choose_spec
  have hle : p ≤ h.choose := by
    haveI := hq
    apply Ideal.IsPrime.le_of_pow_le (n := j)
    exact hpq.le.trans (Ideal.pow_le_self (by omega))
  exact congrArg (fun q : Ideal (𝓞 K) => Real.log (Ideal.absNorm q : ℝ)) ((isMaximal_of_prime hp hp0).eq_of_le hq.ne_top hle).symm

lemma vonMangoldtK_top : vonMangoldtK (⊤ : Ideal (𝓞 K)) = 0 := by
  unfold vonMangoldtK
  rw [dif_neg]
  rintro ⟨q, hq, _, m, hm, hqm⟩
  apply hq.ne_top
  rw [eq_top_iff, hqm]; exact Ideal.pow_le_self (by omega)

lemma vonMangoldtK_ne_zero {d : Ideal (𝓞 K)} (h : vonMangoldtK d ≠ 0) :
    ∃ q : Ideal (𝓞 K), q.IsPrime ∧ q ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ d = q ^ m := by
  unfold vonMangoldtK at h
  by_contra hc; rw [dif_neg hc] at h; exact h rfl

lemma ne_top_of_vonMangoldtK_ne_zero {d : Ideal (𝓞 K)} (h : vonMangoldtK d ≠ 0) : d ≠ ⊤ := by
  rintro rfl; exact h vonMangoldtK_top

lemma absNorm_pos {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) : 0 < Ideal.absNorm c :=
  Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])


lemma idealDivs_primePow {p : Ideal (𝓞 K)} (hp : Prime p) (i : ℕ) :
    idealDivs (p ^ i) = (range (i + 1)).image (p ^ ·) := by
  have hpi : p ^ i ≠ ⊥ := pow_ne_zero _ hp.ne_zero
  ext d
  rw [mem_idealDivs hpi, dvd_prime_pow hp, mem_image]
  simp only [mem_range, associated_iff_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩

lemma idealDivs_top : idealDivs (⊤ : Ideal (𝓞 K)) = {⊤} := by
  ext d
  rw [mem_idealDivs (by simp), mem_singleton]
  constructor
  · intro h; exact Ideal.isUnit_iff.mp (isUnit_of_dvd_unit h (Ideal.isUnit_iff.mpr rfl))
  · rintro rfl; exact dvd_rfl


theorem sum_idealDivs_vonMangoldtK (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) :
    ∑ d ∈ idealDivs c, vonMangoldtK d = Real.log (Ideal.absNorm c) := by
  classical
  induction c using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hc
  | h1 hu =>
    rename_i x
    rw [Ideal.isUnit_iff.mp hu, idealDivs_top, sum_singleton, vonMangoldtK_top,
      Ideal.absNorm_top]; simp
  | hpr i hp =>
    rename_i p
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpP : p.IsPrime := Ideal.isPrime_of_prime hp
    have hN2 : 1 < Ideal.absNorm p := by
      have h0 := absNorm_pos hp0
      have h1 : Ideal.absNorm p ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hpP.ne_top
      omega
    have hinj : Set.InjOn (fun j : ℕ => p ^ j) (range (i + 1) : Set ℕ) := by
      intro a _ b _ hab
      have := congrArg Ideal.absNorm hab
      simp only [map_pow] at this
      exact Nat.pow_right_injective hN2 this
    rw [idealDivs_primePow hp, sum_image hinj, map_pow, Nat.cast_pow, Real.log_pow,
      Finset.sum_range_succ']
    have : ∀ j ∈ range i, vonMangoldtK (p ^ (j + 1)) = Real.log (Ideal.absNorm p) :=
      fun j _ => vonMangoldtK_primePow hpP hp0 (by omega)
    rw [sum_congr rfl this, sum_const, card_range, pow_zero, Ideal.one_eq_top, vonMangoldtK_top, nsmul_eq_mul]
    ring
  | hcp hxy ihx ihy =>
    rename_i x y
    have hx0 : x ≠ ⊥ := by rintro rfl; exact hc (by simp)
    have hy0 : y ≠ ⊥ := by rintro rfl; exact hc (by simp)
    rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast (absNorm_pos hx0).ne')
      (by exact_mod_cast (absNorm_pos hy0).ne'), ← ihx hx0, ← ihy hy0]
    -- every prime-power divisor of `xy` divides exactly one of `x`, `y`
    have hsplit : ∀ d ∈ idealDivs (x * y), vonMangoldtK d =
        (if d ∣ x then vonMangoldtK d else 0) + (if d ∣ y then vonMangoldtK d else 0) := by
      intro d hd
      rw [mem_idealDivs hc] at hd
      by_cases hΛ : vonMangoldtK d = 0
      · simp [hΛ]
      have hnot : ¬ (d ∣ x ∧ d ∣ y) := by
        rintro ⟨h1, h2⟩
        exact ne_top_of_vonMangoldtK_ne_zero hΛ (Ideal.isUnit_iff.mp (hxy h1 h2))
      obtain ⟨q, hq, hq0, m, hm, rfl⟩ := vonMangoldtK_ne_zero hΛ
      have hqprime : Prime q := (Ideal.prime_iff_isPrime hq0).mpr hq
      have hqxy : q ∣ x * y := (dvd_pow_self q (by omega)).trans hd
      rcases hqprime.dvd_or_dvd hqxy with hqx | hqy
      · have hrel : IsRelPrime (q ^ m) y := by
          refine IsRelPrime.pow_left ?_
          intro z hzq hzy; exact hxy (hzq.trans hqx) hzy
        have hdx : q ^ m ∣ x := hrel.dvd_of_dvd_mul_right hd
        have hdy : ¬ q ^ m ∣ y := fun h => hnot ⟨hdx, h⟩
        simp [hdx, hdy]
      · have hrel : IsRelPrime (q ^ m) x := by
          refine IsRelPrime.pow_left ?_
          intro z hzq hzx; exact hxy hzx (hzq.trans hqy)
        have hdy : q ^ m ∣ y := hrel.dvd_of_dvd_mul_left hd
        have hdx : ¬ q ^ m ∣ x := fun h => hnot ⟨h, hdy⟩
        simp [hdx, hdy]
    rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_filter, ← sum_filter]
    have hfx : (idealDivs (x * y)).filter (· ∣ x) = idealDivs x := by
      ext d; rw [mem_filter, mem_idealDivs hc, mem_idealDivs hx0]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (dvd_mul_right x y), h⟩⟩
    have hfy : (idealDivs (x * y)).filter (· ∣ y) = idealDivs y := by
      ext d; rw [mem_filter, mem_idealDivs hc, mem_idealDivs hy0]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (dvd_mul_left y x), h⟩⟩
    rw [hfx, hfy]

end ManinKP.Kai
end
end

-- === M72 58: Mathproof.Manin72Full.Kai.HeckeBridgeBad ===
section
section









namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
  Module ManinKP.PrimeAP3

variable {K : Type*} [Field K] [NumberField K]

theorem HeckeBridge.mem_idealsUpTo {X : ℝ} {J : Ideal (𝓞 K)} :
    J ∈ idealsUpTo K X ↔ Ideal.absNorm J ≤ ⌊X⌋₊ := by
  simp [idealsUpTo]

theorem HeckeBridge.absNorm_le_of_mem {X : ℝ} (hX : 0 ≤ X) {J : Ideal (𝓞 K)}
    (hJ : J ∈ idealsUpTo K X) : (Ideal.absNorm J : ℝ) ≤ X :=
  (Nat.cast_le.mpr (HeckeBridge.mem_idealsUpTo.mp hJ)).trans (Nat.floor_le hX)

theorem vonMangoldtK_le_log (J : Ideal (𝓞 K)) :
    vonMangoldtK J ≤ Real.log (Ideal.absNorm J) := by
  by_cases h : vonMangoldtK J = 0
  · rw [h]; exact Real.log_natCast_nonneg _
  · obtain ⟨p, hp, hp0, m, hm, rfl⟩ := vonMangoldtK_ne_zero h
    rw [vonMangoldtK_primePow hp hp0 hm, map_pow, Nat.cast_pow]
    have h1 : (1 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by exact_mod_cast absNorm_pos hp0
    exact Real.log_le_log (by linarith) (le_self_pow₀ h1 (by omega))

theorem two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega


theorem card_support_qMod (q : ℕ) [NeZero q] :
    2 ^ (qMod K q).support.card ≤ q ^ Module.finrank ℤ (𝓞 K) := by
  classical
  set S := (qMod K q).support
  have hdvd : ∏ v ∈ S, v.asIdeal ∣ Ideal.span {((q : ℕ) : 𝓞 K)} := by
    have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) (S : Set _) :=
      fun v _ w _ h => HeightOneSpectrum.ext h
    rw [← Finset.prod_image (f := fun I : Ideal (𝓞 K) => I) hinj]
    refine Finset.prod_primes_dvd _ (fun I hI => ?_) (fun I hI => ?_)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hI
      exact v.prime
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hI
      exact (Modulus.mem_support_iff _ v).mp hv
  have h1 : Ideal.absNorm (∏ v ∈ S, v.asIdeal) ∣ q ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast (S := 𝓞 K)]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  have h2 : 2 ^ S.card ≤ Ideal.absNorm (∏ v ∈ S, v.asIdeal) := by
    rw [map_prod]
    exact Finset.pow_card_le_prod S _ 2 fun v _ => two_le_absNorm v
  exact h2.trans (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) _) h1)


theorem card_badSet_le (q : ℕ) [NeZero q] (X : ℝ) [DecidablePred fun J : Ideal (𝓞 K) =>
      J ∉ integralIdealsPrimeTo (qMod K q) ∧ vonMangoldtK J ≠ 0] :
    ((idealsUpTo K X).filter fun J =>
        J ∉ integralIdealsPrimeTo (qMod K q) ∧ vonMangoldtK J ≠ 0).card ≤
      (qMod K q).support.card * (Nat.log 2 ⌊X⌋₊ + 1) := by
  classical
  rw [← Finset.card_range (Nat.log 2 ⌊X⌋₊ + 1), ← Finset.card_product]
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le
    (f := fun p : HeightOneSpectrum (𝓞 K) × ℕ => p.1.asIdeal ^ p.2))
  intro J hJ
  obtain ⟨hJX, hJq, hJΛ⟩ := Finset.mem_filter.mp hJ
  obtain ⟨p, hp, hp0, m, hm, rfl⟩ := vonMangoldtK_ne_zero hJΛ
  have hne : p ^ m ≠ ⊥ := pow_ne_zero _ hp0
  have hex : ∃ v ∈ (qMod K q).support, v.asIdeal ∣ p ^ m := by
    by_contra hc
    push_neg at hc
    exact hJq (mem_integralIdealsPrimeTo_iff_not_dvd.mpr ⟨hne, hc⟩)
  obtain ⟨v, hv, hvd⟩ := hex
  have hvp : v.asIdeal ∣ p := v.prime.dvd_of_dvd_pow hvd
  have hpv : p = v.asIdeal :=
    (hp.isMaximal hp0).eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hvp)
  have hN : Ideal.absNorm (p ^ m) ≤ ⌊X⌋₊ := HeckeBridge.mem_idealsUpTo.mp hJX
  have hm' : m ≤ Nat.log 2 ⌊X⌋₊ := by
    refine Nat.le_log_of_pow_le (by norm_num) (le_trans ?_ hN)
    rw [map_pow, hpv]
    exact Nat.pow_le_pow_left (two_le_absNorm v) m
  refine Finset.mem_image.mpr ⟨(v, m), Finset.mem_product.mpr ⟨hv, Finset.mem_range.mpr ?_⟩, ?_⟩
  · omega
  · simp [hpv]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ}
  [NeZero q] (Φ : (ι → ℤ) → ℂ) (T : InfType K)

open Classical in

theorem norm_badSum_le (ha : a ≠ ⊥) (hb : ∀ v, ‖Φ v‖ ≤ 1) (hU : UnitTwisted β Φ T) {X : ℝ}
    (hX : 1 ≤ X) :
    ‖∑ J ∈ idealsUpTo K X, (if J ∈ integralIdealsPrimeTo (qMod K q) then (0 : ℂ)
        else (vonMangoldtK J : ℂ) * idealVal β Φ T J)‖ ≤
      ((qMod K q).support.card * (Nat.log 2 ⌊X⌋₊ + 1) : ℕ) * Real.log X := by
  have hterm : ∀ J ∈ idealsUpTo K X,
      ‖(if J ∈ integralIdealsPrimeTo (qMod K q) then (0 : ℂ)
        else (vonMangoldtK J : ℂ) * idealVal β Φ T J)‖ ≤
      (if J ∉ integralIdealsPrimeTo (qMod K q) ∧ vonMangoldtK J ≠ 0 then Real.log X else 0) := by
    intro J hJ
    by_cases h1 : J ∈ integralIdealsPrimeTo (qMod K q)
    · simp [h1]
    · by_cases h2 : vonMangoldtK J = 0
      · simp [h1, h2]
      · have hJ0 : J ≠ ⊥ := by
          rintro rfl; exact h2 vonMangoldtK_bot
        have haJ : a * J ≠ ⊥ := fun h => (Ideal.mul_eq_bot.mp h).elim ha hJ0
        have hN : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by exact_mod_cast absNorm_pos hJ0
        rw [if_neg h1, if_pos ⟨h1, h2⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (vonMangoldtK_nonneg J)]
        calc vonMangoldtK J * ‖idealVal β Φ T J‖ ≤ vonMangoldtK J * 1 :=
              mul_le_mul_of_nonneg_left (norm_idealVal_le β Φ T hb hU J haJ)
                (vonMangoldtK_nonneg J)
          _ = vonMangoldtK J := mul_one _
          _ ≤ Real.log (Ideal.absNorm J) := vonMangoldtK_le_log J
          _ ≤ Real.log X := Real.log_le_log (by linarith)
              (HeckeBridge.absNorm_le_of_mem (by linarith) hJ)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_badSet_le q X))
    (Real.log_nonneg hX)


theorem card_rayClassGroup_qMod_le (q : ℕ) [NeZero q] :
    Nat.card (RayClassGroup (qMod K q)) ≤ classNumber K * q ^ Module.finrank ℤ (𝓞 K) := by
  have hI : (qMod K q).finitePart ≠ ⊥ := (qMod K q).finitePart_ne_bot
  have : Finite (𝓞 K ⧸ (qMod K q).finitePart) := Ring.HasFiniteQuotients.finiteQuotient hI
  have hunits : Nat.card (𝓞 K ⧸ (qMod K q).finitePart)ˣ ≤ q ^ Module.finrank ℤ (𝓞 K) := by
    have h1 : Nat.card (𝓞 K ⧸ (qMod K q).finitePart)ˣ ≤ Nat.card (𝓞 K ⧸ (qMod K q).finitePart) :=
      Nat.card_le_card_of_injective _ Units.val_injective
    have h2 : Nat.card (𝓞 K ⧸ (qMod K q).finitePart) = q ^ Module.finrank ℤ (𝓞 K) := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, qMod_finitePart,
        Ideal.absNorm_span_natCast]
    exact h1.trans h2.le
  have hker_le : Nat.card (rayClassToClassGroup (qMod K q)).ker ≤ Nat.card (𝓞 K ⧸ (qMod K q).finitePart)ˣ := by
    rw [← range_resRayMod]
    have hcard_mul := Subgroup.card_mul_index (resRayMod (qMod K q)).ker
    rw [Subgroup.index_ker] at hcard_mul
    exact (Nat.le_mul_of_pos_left _ Nat.card_pos).trans hcard_mul.le
  have hR : Nat.card (rayClassToClassGroup (qMod K q)).ker * classNumber K =
      Nat.card (RayClassGroup (qMod K q)) := by
    have h1 : Nat.card (rayClassToClassGroup (qMod K q)).range = classNumber K := by
      rw [MonoidHom.range_eq_top.mpr (rayClassToClassGroup_surjective (qMod K q)),
        Subgroup.card_top]
      show Nat.card (ClassGroup (𝓞 K)) = Fintype.card (ClassGroup (𝓞 K))
      exact Nat.card_eq_fintype_card
    rw [← h1, ← Subgroup.index_ker, Subgroup.card_mul_index]
  rw [← hR, mul_comm]
  exact Nat.mul_le_mul_left _ (hker_le.trans hunits)

end ManinKP.Kai
end
end

-- === M72 59: Mathproof.Manin72Full.Kai.HeckeBridgeReduce ===
section
section













namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
  Module ManinKP.PrimeAP3

variable {K : Type*} [Field K] [NumberField K]

section Defs

variable {𝔪 : Modulus K} {T : InfType K}


noncomputable def grossenSum (ψ : GrossenChar 𝔪 T) (X : ℝ) : ℂ :=
  ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) * ψ.val J

open Classical in


noncomputable def grossenMain (ψ : GrossenChar 𝔪 T) (X : ℝ) : ℂ :=
  if h : ∃ t : ℝ, T.IsNormType t ∧ ∀ J ∈ integralIdealsPrimeTo 𝔪,
      ψ.val J = ((Ideal.absNorm J : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) then
    (X : ℂ) ^ (1 + (h.choose : ℂ) * Complex.I) / (1 + (h.choose : ℂ) * Complex.I)
  else 0

theorem grossenMain_of_not_normType (h : ¬ ∃ t : ℝ, T.IsNormType t) (ψ : GrossenChar 𝔪 T)
    (X : ℝ) : grossenMain ψ X = 0 := by
  unfold grossenMain
  rw [dif_neg]
  rintro ⟨t, ht, -⟩
  exact h ⟨t, ht⟩

open Classical in
theorem grossenMain_ofNorm_twist {t : ℝ} (hT : T.IsNormType t) (η : RayClassCharacter 𝔪)
    (X : ℝ) :
    grossenMain ((GrossenChar.ofNorm 𝔪 hT).twist η) X =
      if η = 1 then (X : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I) else 0 := by
  classical
  by_cases hη : η = 1
  · rw [if_pos hη]
    have h : ∃ t' : ℝ, T.IsNormType t' ∧ ∀ J ∈ integralIdealsPrimeTo 𝔪,
        ((GrossenChar.ofNorm 𝔪 hT).twist η).val J =
          ((Ideal.absNorm J : ℝ) : ℂ) ^ ((t' : ℂ) * Complex.I) :=
      ⟨t, hT, fun J hJ => by
        rw [GrossenChar.twist_val_of_mem _ _ hJ, hη, MonoidHom.one_apply, Units.val_one, mul_one,
          GrossenChar.ofNorm_val 𝔪 hT hJ]⟩
    unfold grossenMain
    rw [dif_pos h, h.choose_spec.1.unique hT]
  · rw [if_neg hη]
    unfold grossenMain
    rw [dif_neg]
    rintro ⟨t', hT', hval⟩
    obtain rfl : t' = t := hT'.unique hT
    apply hη
    refine MonoidHom.ext fun r => ?_
    obtain ⟨J, rfl⟩ := idealClass_surjective 𝔪 r
    have h1 := hval J J.2
    rw [GrossenChar.twist_val_of_mem _ _ J.2, GrossenChar.ofNorm_val 𝔪 hT J.2] at h1
    have hne : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) ^ ((t' : ℂ) * Complex.I) ≠ 0 := by
      rw [← GrossenChar.ofNorm_val 𝔪 hT J.2]
      intro h0
      have := (GrossenChar.ofNorm 𝔪 hT).norm_val_of_mem J.2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have h2 := mul_left_cancel₀ hne (h1.trans (mul_one _).symm)
    apply Units.ext
    rw [MonoidHom.one_apply, Units.val_one]
    exact h2

end Defs





def GrossenPNT : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A B : ℝ), 0 < A → 0 < B →
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log X ^ B →
      ∀ T : InfType K, T.size ≤ Real.log X ^ B → ∀ ψ : GrossenChar (qMod K q) T,
        ‖grossenSum ψ X - grossenMain ψ X‖ ≤ C * X * Real.log X ^ (-A)



def PrincipalCoeff : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a) (q : ℕ) [NeZero q] (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (t : ℝ) (hT : T.IsNormType t), QPeriodic q Φ → UnitTwisted β Φ T →
    ∑ᶠ r : RayClassGroup (qMod K q), classFn β Φ T (GrossenChar.ofNorm (qMod K q) hT) r =
      (Nat.card (RayClassGroup (qMod K q)) : ℂ) *
        (genAvg β q Φ * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) /
          (classNumber K : ℂ))

section Reduce

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
  (Φ : (ι → ℤ) → ℂ) (T : InfType K)

theorem heckeMain_of_normType {T : InfType K} {t : ℝ} (hT : T.IsNormType t) (X : ℝ) :
    heckeMain β q Φ T X =
      genAvg β q Φ * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
        (X : ℂ) ^ (1 + (t : ℂ) * Complex.I) /
        ((1 + (t : ℂ) * Complex.I) * (classNumber K : ℂ)) := by
  have h : ∃ t : ℝ, T.IsNormType t := ⟨t, hT⟩
  unfold heckeMain
  rw [dif_pos h, h.choose_spec.unique hT]

theorem heckeMain_of_not_normType (h : ¬ ∃ t : ℝ, T.IsNormType t) (X : ℝ) :
    heckeMain β q Φ T X = 0 := by
  unfold heckeMain
  rw [dif_neg h]

variable {q} [NeZero q]

open Classical in


theorem heckeSum_split (c : RayClassCharacter (qMod K q) → ℂ) (ψ : GrossenChar (qMod K q) T)
    (hdec : ∀ J ∈ integralIdealsPrimeTo (qMod K q),
      idealVal β Φ T J = ∑ η : RayClassCharacter (qMod K q), c η * (ψ.twist η).val J) (X : ℝ) :
    heckeSum β Φ T X =
      ∑ η : RayClassCharacter (qMod K q), c η * grossenSum (ψ.twist η) X +
        ∑ J ∈ idealsUpTo K X, (if J ∈ integralIdealsPrimeTo (qMod K q) then (0 : ℂ)
          else (vonMangoldtK J : ℂ) * idealVal β Φ T J) := by
  have key : ∀ J : Ideal (𝓞 K), (vonMangoldtK J : ℂ) * idealVal β Φ T J =
      (∑ η : RayClassCharacter (qMod K q), c η * ((vonMangoldtK J : ℂ) * (ψ.twist η).val J)) +
        (if J ∈ integralIdealsPrimeTo (qMod K q) then (0 : ℂ)
          else (vonMangoldtK J : ℂ) * idealVal β Φ T J) := by
    intro J
    by_cases h : J ∈ integralIdealsPrimeTo (qMod K q)
    · rw [if_pos h, add_zero, hdec J h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ => by ring
    · rw [if_neg h]
      have h0 : ∑ η : RayClassCharacter (qMod K q),
          c η * ((vonMangoldtK J : ℂ) * (ψ.twist η).val J) = 0 :=
        Finset.sum_eq_zero fun η _ => by
          rw [GrossenChar.val_of_not_mem _ h, mul_zero, mul_zero]
      rw [h0, zero_add]
  unfold heckeSum grossenSum
  rw [Finset.sum_congr rfl fun J _ => key J, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun η _ => by rw [Finset.mul_sum]

end Reduce

theorem HeckeBridge.eventually_log_rpow_le (G : ℝ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, Real.log N ^ G ≤ N := by
  have h := (isLittleO_log_rpow_rpow_atTop G one_pos).bound one_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_gt_atTop (1 : ℝ)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  rw [Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans (h1.trans (abs_of_pos (by linarith)).le)

theorem card_rayClassCharacter (𝔪 : Modulus K) :
    Fintype.card (RayClassCharacter 𝔪) = Nat.card (RayClassGroup 𝔪) := by
  have : NeZero (Monoid.exponent (RayClassGroup 𝔪) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  rw [← Nat.card_eq_fintype_card]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (RayClassGroup 𝔪) ℂ



theorem heckePrimeSumError_of_grossenPNT (hG : GrossenPNT) (hP : PrincipalCoeff) :
    HeckePrimeSumError := by
  intro K _ _ ι _ _ a ha β A B hA hB
  classical
  set d : ℕ := Module.finrank ℤ (𝓞 K) with hd
  have hA' : 0 < A + B * d := by positivity
  obtain ⟨C', X₀', hC'⟩ := hG K (A + B * d) B hA' hB
  obtain ⟨X₁, hX₁⟩ := HeckeBridge.eventually_log_rpow_le (B * d + 3 + A)
  refine ⟨classNumber K * |C'| + 1, max (max X₀' X₁) (Real.exp 3), ?_⟩
  intro X hX q hq1 hqB Φ T hΦ hb hU hTsize
  haveI : NeZero q := ⟨by omega⟩
  have hX0 : X₀' ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXe : Real.exp 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 3) hXe
  have hX1' : 1 ≤ X := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hL3 : 3 ≤ Real.log X := by
    rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hXe
  set L : ℝ := Real.log X with hL
  have hLpos : 0 < L := by linarith
  have hLA : 0 ≤ X * L ^ (-A) := mul_nonneg hXpos.le (Real.rpow_nonneg hLpos.le _)
  have hCnn : 0 ≤ (classNumber K : ℝ) * |C'| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  by_cases hemp : IsEmpty (GrossenChar (qMod K q) T)
  · have hsum : heckeSum β Φ T X = 0 := by
      unfold heckeSum
      refine Finset.sum_eq_zero fun J _ => ?_
      by_cases hJ : J = ⊥
      · rw [hJ, vonMangoldtK_bot]; simp
      · rw [idealVal_eq_zero_of_isEmpty β Φ T hΦ hU hemp J
          (fun h => (Ideal.mul_eq_bot.mp h).elim ha hJ), mul_zero]
    have hmain : heckeMain β q Φ T X = 0 := by
      refine heckeMain_of_not_normType β q Φ T ?_ X
      rintro ⟨t, hT⟩
      exact hemp.false (GrossenChar.ofNorm _ hT)
    rw [hsum, hmain, sub_zero, norm_zero, mul_assoc]
    exact mul_nonneg (by linarith) hLA
  · have hex : ∃ (ψ0 : GrossenChar (qMod K q) T) (c : RayClassCharacter (qMod K q) → ℂ),
        (∀ η, ‖c η‖ ≤ 1) ∧
        (∀ J ∈ integralIdealsPrimeTo (qMod K q),
          idealVal β Φ T J = ∑ η : RayClassCharacter (qMod K q), c η * (ψ0.twist η).val J) ∧
        heckeMain β q Φ T X =
          ∑ η : RayClassCharacter (qMod K q), c η * grossenMain (ψ0.twist η) X := by
      by_cases hN : ∃ t : ℝ, T.IsNormType t
      · obtain ⟨t, hT⟩ := hN
        obtain ⟨c, hc, hdec, hc1⟩ :=
          idealVal_decomp β Φ T ha hΦ hb hU (GrossenChar.ofNorm (qMod K q) hT)
        refine ⟨_, c, hc, hdec, ?_⟩
        have hcard : (Nat.card (RayClassGroup (qMod K q)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        have hc1' : c 1 = genAvg β q Φ * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) /
            (classNumber K : ℂ) := by
          rw [hP K a ha β q Φ T t hT hΦ hU] at hc1
          exact mul_left_cancel₀ hcard hc1
        rw [heckeMain_of_normType β q Φ hT X,
          Finset.sum_congr rfl fun η _ => by rw [grossenMain_ofNorm_twist hT η X],
          Finset.sum_eq_single 1 (fun η _ hη => by rw [if_neg hη, mul_zero])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, hc1']
        rw [div_mul_div_comm, mul_comm ((classNumber K : ℕ) : ℂ) (1 + (t : ℂ) * Complex.I)]
      · obtain ⟨ψ0⟩ := not_isEmpty_iff.mp hemp
        obtain ⟨c, hc, hdec, -⟩ := idealVal_decomp β Φ T ha hΦ hb hU ψ0
        refine ⟨ψ0, c, hc, hdec, ?_⟩
        rw [heckeMain_of_not_normType β q Φ T hN X]
        exact (Finset.sum_eq_zero fun η _ => by
          rw [grossenMain_of_not_normType hN, mul_zero]).symm
    obtain ⟨ψ0, c, hc, hdec, hmain⟩ := hex
    rw [heckeSum_split β Φ T c ψ0 hdec X, hmain, add_sub_right_comm, ← Finset.sum_sub_distrib]
    -- the characters
    have hB0 : ∀ η : RayClassCharacter (qMod K q),
        ‖grossenSum (ψ0.twist η) X - grossenMain (ψ0.twist η) X‖ ≤
          |C'| * X * L ^ (-(A + B * d)) := fun η =>
      (hC' X hX0 q hqB T hTsize (ψ0.twist η)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C') hXpos.le)
          (Real.rpow_nonneg hLpos.le _))
    have hB0nn : 0 ≤ |C'| * X * L ^ (-(A + B * d)) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hXpos.le) (Real.rpow_nonneg hLpos.le _)
    have hsum1 : ‖∑ η : RayClassCharacter (qMod K q),
        (c η * grossenSum (ψ0.twist η) X - c η * grossenMain (ψ0.twist η) X)‖ ≤
        (Fintype.card (RayClassCharacter (qMod K q)) : ℝ) * (|C'| * X * L ^ (-(A + B * d))) := by
      calc ‖∑ η : RayClassCharacter (qMod K q),
            (c η * grossenSum (ψ0.twist η) X - c η * grossenMain (ψ0.twist η) X)‖
          ≤ ∑ η : RayClassCharacter (qMod K q),
              ‖c η * grossenSum (ψ0.twist η) X - c η * grossenMain (ψ0.twist η) X‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _η : RayClassCharacter (qMod K q), |C'| * X * L ^ (-(A + B * d)) :=
            Finset.sum_le_sum fun η _ => by
              rw [← mul_sub, norm_mul]
              calc ‖c η‖ * ‖grossenSum (ψ0.twist η) X - grossenMain (ψ0.twist η) X‖
                  ≤ 1 * (|C'| * X * L ^ (-(A + B * d))) :=
                    mul_le_mul (hc η) (hB0 η) (norm_nonneg _) zero_le_one
                _ = _ := one_mul _
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hqd : ((q : ℝ)) ^ d ≤ L ^ (B * d) := by
      rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg q) hqB d
    have hcardle : (Fintype.card (RayClassCharacter (qMod K q)) : ℝ) ≤
        (classNumber K : ℝ) * L ^ (B * d) := by
      rw [card_rayClassCharacter]
      calc (Nat.card (RayClassGroup (qMod K q)) : ℝ)
          ≤ ((classNumber K * q ^ d : ℕ) : ℝ) :=
            Nat.cast_le.mpr (card_rayClassGroup_qMod_le q)
        _ = (classNumber K : ℝ) * (q : ℝ) ^ d := by push_cast; ring
        _ ≤ (classNumber K : ℝ) * L ^ (B * d) :=
            mul_le_mul_of_nonneg_left hqd (Nat.cast_nonneg _)
    have hr1 : L ^ (B * d) * L ^ (-(A + B * d)) = L ^ (-A) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have hpart1 : (Fintype.card (RayClassCharacter (qMod K q)) : ℝ) *
        (|C'| * X * L ^ (-(A + B * d))) ≤ (classNumber K : ℝ) * |C'| * (X * L ^ (-A)) := by
      calc (Fintype.card (RayClassCharacter (qMod K q)) : ℝ) * (|C'| * X * L ^ (-(A + B * d)))
          ≤ ((classNumber K : ℝ) * L ^ (B * d)) * (|C'| * X * L ^ (-(A + B * d))) :=
            mul_le_mul_of_nonneg_right hcardle hB0nn
        _ = (classNumber K : ℝ) * |C'| * (X * (L ^ (B * d) * L ^ (-(A + B * d)))) := by ring
        _ = _ := by rw [hr1]
    -- the ideals not prime to q
    have hbad := norm_badSum_le β Φ T ha hb hU hX1' (q := q)
    have hS : (((qMod K q).support.card : ℕ) : ℝ) ≤ L ^ (B * d) := by
      have h1 : (qMod K q).support.card ≤ q ^ d :=
        (Nat.lt_two_pow_self).le.trans (card_support_qMod (K := K) q)
      calc (((qMod K q).support.card : ℕ) : ℝ) ≤ ((q ^ d : ℕ) : ℝ) := Nat.cast_le.mpr h1
        _ = (q : ℝ) ^ d := by push_cast; ring
        _ ≤ _ := hqd
    have hfl : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast Nat.floor_pos.mpr hX1'
    have hlog2 : ((Nat.log 2 ⌊X⌋₊ : ℕ) : ℝ) ≤ 2 * L := by
      have h1 := Real.natLog_le_logb ⌊X⌋₊ 2
      have h2 : Real.log (⌊X⌋₊ : ℝ) ≤ L :=
        Real.log_le_log (by linarith) (Nat.floor_le hXpos.le)
      have h3 : (0.5 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have h4 : Real.logb ((2 : ℕ) : ℝ) (⌊X⌋₊ : ℝ) ≤ 2 * L := by
        rw [Real.logb, div_le_iff₀ (by push_cast; linarith)]
        push_cast
        nlinarith
      exact h1.trans h4
    have h3 : L ^ (3 : ℝ) = L * L * L := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hpart2 : (((qMod K q).support.card * (Nat.log 2 ⌊X⌋₊ + 1) : ℕ) : ℝ) * L ≤
        X * L ^ (-A) := by
      have hE := hX₁ X hX1
      have hr3 : L ^ (B * d + 3) = L ^ (B * d + 3 + A) * L ^ (-A) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      have hr4 : L ^ (B * d + 3) = L ^ (B * d) * (L * L * L) := by
        rw [Real.rpow_add hLpos, h3]
      have hSnn : (0 : ℝ) ≤ L ^ (B * d) := Real.rpow_nonneg hLpos.le _
      calc (((qMod K q).support.card * (Nat.log 2 ⌊X⌋₊ + 1) : ℕ) : ℝ) * L
          = (((qMod K q).support.card : ℕ) : ℝ) * (((Nat.log 2 ⌊X⌋₊ : ℕ) : ℝ) + 1) * L := by
            push_cast; ring
        _ ≤ L ^ (B * d) * (2 * L + 1) * L := by
            refine mul_le_mul_of_nonneg_right ?_ hLpos.le
            exact mul_le_mul hS (by linarith) (by positivity) hSnn
        _ ≤ L ^ (B * d) * (L * L * L) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hSnn
            nlinarith
        _ = L ^ (B * d + 3 + A) * L ^ (-A) := by rw [← hr4, hr3]
        _ ≤ X * L ^ (-A) := mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hLpos.le _)
    calc ‖∑ η : RayClassCharacter (qMod K q),
          (c η * grossenSum (ψ0.twist η) X - c η * grossenMain (ψ0.twist η) X) +
          ∑ J ∈ idealsUpTo K X, (if J ∈ integralIdealsPrimeTo (qMod K q) then (0 : ℂ)
            else (vonMangoldtK J : ℂ) * idealVal β Φ T J)‖
        ≤ (classNumber K : ℝ) * |C'| * (X * L ^ (-A)) + X * L ^ (-A) :=
          (norm_add_le _ _).trans (add_le_add (hsum1.trans hpart1) (hbad.trans hpart2))
      _ = (classNumber K * |C'| + 1) * X * L ^ (-A) := by ring

end ManinKP.Kai
end
end

-- === M72 60: Mathproof.Manin72Full.Kai.HeckeBridgeCoeff ===
section
section












namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
  Module ManinKP.PrimeAP3
open scoped nonZeroDivisors



theorem sum_comp_hom_eq {G R : Type*} [Group G] [Group R] [Fintype G] [Fintype R]
    (ρ : G →* R) (r0 : R) (f : R → ℂ) (hf : ∀ r, r0⁻¹ * r ∉ ρ.range → f r = 0) :
    ∑ g, f (r0 * ρ g) = (Nat.card ρ.ker : ℂ) * ∑ r, f r := by
  classical
  have hk : Nat.card ρ.ker = (Finset.univ.filter fun g => g ∈ ρ.ker).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (by simp)
  have h0 : ∑ g, f (r0 * ρ g) =
      ∑ r, ∑ g ∈ Finset.univ.filter (fun g => r0 * ρ g = r), f (r0 * ρ g) :=
    (Finset.sum_fiberwise _ _ _).symm
  rw [h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : ∀ g ∈ Finset.univ.filter (fun g => r0 * ρ g = r), f (r0 * ρ g) = f r :=
    fun g hg => by rw [(Finset.mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  by_cases hr : r0⁻¹ * r ∈ ρ.range
  · obtain ⟨g0, hg0⟩ := hr
    have hc : (Finset.univ.filter fun g => r0 * ρ g = r).card = Nat.card ρ.ker := by
      rw [hk]
      refine Finset.card_bij' (fun g _ => g0⁻¹ * g) (fun g _ => g0 * g) ?_ ?_ ?_ ?_
      · intro g hg
        have hg' := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [MonoidHom.mem_ker, map_mul, map_inv, hg0, ← hg', inv_mul_cancel_left, inv_mul_cancel]
      · intro g hg
        have hg' := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, hg0, MonoidHom.mem_ker.mp hg', mul_one, mul_inv_cancel_left]
      · intro g _
        exact mul_inv_cancel_left _ _
      · intro g _
        exact inv_mul_cancel_left _ _
    rw [hc]
  · rw [hf r hr, mul_zero, mul_zero]

variable {K : Type*} [Field K] [NumberField K]


theorem isPrincipal_mul_iff {a : Ideal (𝓞 K)} (ha0 : a ∈ (Ideal (𝓞 K))⁰) (𝔪 : Modulus K)
    (J : integralIdealsPrimeTo 𝔪) :
    (a * (J : Ideal (𝓞 K))).IsPrincipal ↔
      rayClassToClassGroup 𝔪 (idealClass 𝔪 J) = (ClassGroup.mk0 ⟨a, ha0⟩)⁻¹ := by
  have hJ : (J : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (ne_bot_of_mem_integralIdealsPrimeTo J)
  rw [rayClassToClassGroup_idealClass 𝔪 J hJ, eq_inv_iff_mul_eq_one,
    mul_comm (ClassGroup.mk0 ⟨(J : Ideal (𝓞 K)), hJ⟩), ← map_mul]
  exact (ClassGroup.mk0_eq_one_iff (Submonoid.mul_mem _ ha0 hJ)).symm

variable (q : ℕ) [NeZero q]

variable (K) in
noncomputable def resRay : (𝓞 K ⧸ (qMod K q).finitePart)ˣ →* RayClassGroup (qMod K q) :=
  resRayMod (qMod K q)

theorem range_resRay : (resRay K q).range = (rayClassToClassGroup (qMod K q)).ker :=
  range_resRayMod (qMod K q)

theorem span_mem_primeTo {c c' : 𝓞 K} (hc0 : c ≠ 0) (h : c * c' - 1 ∈ qIdeal K q) :
    Ideal.span {c} ∈ integralIdealsPrimeTo (qMod K q) := by
  refine ⟨Ideal.span_singleton_eq_bot.not.mpr hc0, ?_⟩
  rw [Ideal.eq_top_iff_one]
  have h1 : c * c' + -(c * c' - 1) = 1 := by ring
  have h2 : c * c' + -(c * c' - 1) ∈ Ideal.span {c} ⊔ (qMod K q).finitePart :=
    Ideal.add_mem _
      (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c)))
      (Ideal.mem_sup_right (show -(c * c' - 1) ∈ (qMod K q).finitePart from neg_mem h))
  rwa [h1] at h2

theorem resRay_eq_idealClass (γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ) {c : 𝓞 K}
    (hc : Ideal.Quotient.mk (qMod K q).finitePart c = γ)
    (hm : Ideal.span {c} ∈ integralIdealsPrimeTo (qMod K q)) :
    resRay K q γ = idealClass (qMod K q) ⟨Ideal.span {c}, hm⟩ :=
  resRayMod_eq_idealClass (qMod K q) γ hc hm

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)} (β : Basis ι ℤ a)
  (Φ : (ι → ℤ) → ℂ)


theorem classG_ofNorm {T : InfType K} {t : ℝ} (hT : T.IsNormType t) (hU : UnitTwisted β Φ T)
    (J : integralIdealsPrimeTo (qMod K q)) {x : 𝓞 K} (hx0 : x ≠ 0)
    (hx : Ideal.span {x} = a * (J : Ideal (𝓞 K))) :
    classG β Φ T (GrossenChar.ofNorm (qMod K q) hT) J =
      resPart β Φ x * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hz : (((GrossenChar.ofNorm (qMod K q) hT).toHom J : Circle) : ℂ) =
      ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
    have h := GrossenChar.ofNorm_val (qMod K q) hT J.2
    rw [GrossenChar.val_of_mem _ J.2] at h
    exact h
  have hzz : (((GrossenChar.ofNorm (qMod K q) hT).toHom J : Circle) : ℂ) *
      (starRingEnd ℂ) (((GrossenChar.ofNorm (qMod K q) hT).toHom J : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  unfold classG
  rw [idealVal_eq_of_span β Φ T hU _ x hx0 hx]
  unfold heckeVal
  rw [InfType.eval_eq_absNorm_cpow hT hx0, hx, map_mul Ideal.absNorm, Nat.cast_mul,
    Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← hz]
  rw [mul_assoc, mul_assoc, hzz, mul_one]

end Main


theorem principalCoeff : PrincipalCoeff := by
  intro K _ _ ι _ _ a ha β q _ Φ T t hT hΦ hU
  classical
  have hI : (qMod K q).finitePart ≠ ⊥ := (qMod K q).finitePart_ne_bot
  haveI : Finite (𝓞 K ⧸ (qMod K q).finitePart) := Ring.HasFiniteQuotients.finiteQuotient hI
  haveI : Fintype (𝓞 K ⧸ (qMod K q).finitePart)ˣ := Fintype.ofFinite _
  haveI : Fintype (RayClassGroup (qMod K q)) := Fintype.ofFinite _
  -- an integral ideal `J0` prime to `q` with `a J0 = (x0)`
  have ha0 : a ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr ha
  obtain ⟨r0, hr0⟩ := rayClassToClassGroup_surjective (qMod K q) (ClassGroup.mk0 ⟨a, ha0⟩)⁻¹
  obtain ⟨J0, hJ0⟩ := idealClass_surjective (qMod K q) r0
  have hprin : (a * (J0 : Ideal (𝓞 K))).IsPrincipal :=
    (isPrincipal_mul_iff ha0 (qMod K q) J0).mpr (by rw [hJ0, hr0])
  obtain ⟨x0, hx0span⟩ : ∃ x0 : 𝓞 K, Ideal.span {x0} = a * (J0 : Ideal (𝓞 K)) := by
    haveI := hprin
    exact ⟨_, Ideal.span_singleton_generator _⟩
  have hJ0ne : (J0 : Ideal (𝓞 K)) ≠ ⊥ := ne_bot_of_mem_integralIdealsPrimeTo J0
  have hx0ne : x0 ≠ 0 := by
    intro h
    have h1 : a * (J0 : Ideal (𝓞 K)) = ⊥ := by
      rw [← hx0span, h]
      exact Ideal.span_singleton_eq_bot.mpr rfl
    exact (Ideal.mul_eq_bot.mp h1).elim ha hJ0ne
  have hx0a : x0 ∈ a := by
    have h1 : x0 ∈ a * (J0 : Ideal (𝓞 K)) := by
      rw [← hx0span]
      exact Ideal.mem_span_singleton_self x0
    exact Ideal.mul_le_left h1
  have hcop : (J0 : Ideal (𝓞 K)) ⊔ qIdeal K q = ⊤ :=
    J0.2.2
  have hgen : Ideal.span {x0} ⊔ qIdeal K q * a = a := by
    rw [hx0span, mul_comm (qIdeal K q) a, ← Ideal.mul_sup, hcop, Ideal.mul_top]
  -- nonzero representatives of the residue units
  have hs : ∀ γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ, ∃ c : 𝓞 K, c ≠ 0 ∧
      Ideal.Quotient.mk (qMod K q).finitePart c = (γ : 𝓞 K ⧸ (qMod K q).finitePart) := by
    intro γ
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (γ : 𝓞 K ⧸ (qMod K q).finitePart)
    by_cases h0 : c = 0
    · refine ⟨((q : ℕ) : 𝓞 K), Nat.cast_ne_zero.mpr (NeZero.ne q), ?_⟩
      have hq : Ideal.Quotient.mk (qMod K q).finitePart ((q : ℕ) : 𝓞 K) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (show ((q : ℕ) : 𝓞 K) ∈ qIdeal K q from Ideal.mem_span_singleton_self _)
      rw [hq, ← hc, h0, map_zero]
    · exact ⟨c, h0, hc⟩
  choose s hs0 hsγ using hs
  have hunit : ∀ γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ, s γ * s γ⁻¹ - 1 ∈ qIdeal K q := by
    intro γ
    show s γ * s γ⁻¹ - 1 ∈ (qMod K q).finitePart
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hsγ, hsγ, map_one, Units.mul_inv,
      sub_self]
  have hm : ∀ γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ,
      Ideal.span {s γ} ∈ integralIdealsPrimeTo (qMod K q) :=
    fun γ => span_mem_primeTo q (hs0 γ) (hunit γ)
  obtain ⟨hsum, hcard⟩ := sum_genGrid β q ha hx0a hgen Φ hΦ s (fun γ => ⟨_, hunit γ⟩)
    (fun γ γ' h => by
      apply Units.ext
      rw [← hsγ γ, ← hsγ γ']
      exact Ideal.Quotient.eq.mpr h)
    (fun c c' hcc => by
      have hcc' : Ideal.Quotient.mk (qMod K q).finitePart c *
          Ideal.Quotient.mk (qMod K q).finitePart c' = 1 := by
        rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (qMod K q).finitePart),
          ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hcc
      have hγ : ∃ γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ,
          (γ : 𝓞 K ⧸ (qMod K q).finitePart) = Ideal.Quotient.mk (qMod K q).finitePart c :=
        ⟨⟨_, _, hcc', by rw [mul_comm]; exact hcc'⟩, rfl⟩
      obtain ⟨γ, hγ⟩ := hγ
      exact ⟨γ, Ideal.Quotient.eq.mp (hγ.symm.trans (hsγ γ).symm)⟩)
  -- the class function on the coset `r0 · resRay(γ)`
  have hev : ∀ γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ,
      classFn β Φ T (GrossenChar.ofNorm (qMod K q) hT) (r0 * resRay K q γ) =
        resPart β Φ (x0 * s γ) * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro γ
    have h1 : r0 * resRay K q γ =
        idealClass (qMod K q) (J0 * ⟨Ideal.span {s γ}, hm γ⟩) := by
      rw [map_mul, hJ0, resRay_eq_idealClass q γ (hsγ γ) (hm γ)]
    rw [h1, classFn_idealClass β Φ T ha hΦ hU]
    refine classG_ofNorm q β Φ hT hU _ (mul_ne_zero hx0ne (hs0 γ)) ?_
    show Ideal.span {x0 * s γ} = a * ((J0 : Ideal (𝓞 K)) * Ideal.span {s γ})
    rw [← mul_assoc, ← hx0span, Ideal.span_singleton_mul_span_singleton]
  -- off the coset the class function vanishes
  have hvan : ∀ r : RayClassGroup (qMod K q), r0⁻¹ * r ∉ (resRay K q).range →
      classFn β Φ T (GrossenChar.ofNorm (qMod K q) hT) r = 0 := by
    intro r hr
    obtain ⟨J, rfl⟩ := idealClass_surjective (qMod K q) r
    rw [classFn_idealClass β Φ T ha hΦ hU]
    have hp : ¬ (a * (J : Ideal (𝓞 K))).IsPrincipal := by
      intro hp
      apply hr
      rw [range_resRay, MonoidHom.mem_ker, map_mul, map_inv, hr0,
        (isPrincipal_mul_iff ha0 (qMod K q) J).mp hp, inv_inv]
      exact mul_inv_cancel _
    unfold classG idealVal
    rw [dif_neg hp, zero_mul]
  have hgrp := sum_comp_hom_eq (resRay K q) r0
    (classFn β Φ T (GrossenChar.ofNorm (qMod K q) hT)) hvan
  rw [Finset.sum_congr rfl (fun γ _ => hev γ), ← Finset.sum_mul, hsum] at hgrp
  -- cardinalities
  have hk : Nat.card (resRay K q).ker * Nat.card (rayClassToClassGroup (qMod K q)).ker =
      (genGrid β q).card := by
    rw [← range_resRay, ← Subgroup.index_ker, Subgroup.card_mul_index, Nat.card_eq_fintype_card,
      hcard]
  have hR : Nat.card (rayClassToClassGroup (qMod K q)).ker * classNumber K =
      Nat.card (RayClassGroup (qMod K q)) := by
    have h1 : Nat.card (rayClassToClassGroup (qMod K q)).range = classNumber K := by
      rw [MonoidHom.range_eq_top.mpr (rayClassToClassGroup_surjective (qMod K q)),
        Subgroup.card_top]
      show Nat.card (ClassGroup (𝓞 K)) = Fintype.card (ClassGroup (𝓞 K))
      exact Nat.card_eq_fintype_card
    rw [← h1, ← Subgroup.index_ker, Subgroup.card_mul_index]
  have hkpos : (Nat.card (resRay K q).ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmpos : (Nat.card (rayClassToClassGroup (qMod K q)).ker : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hhpos : ((classNumber K : ℕ) : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr ?_
    show Fintype.card (ClassGroup (𝓞 K)) ≠ 0
    exact Fintype.card_ne_zero
  have hY : ∑ r : RayClassGroup (qMod K q),
      classFn β Φ T (GrossenChar.ofNorm (qMod K q) hT) r =
        (∑ u ∈ genGrid β q, Φ (fun i => (u i : ℤ))) *
          ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) /
            (Nat.card (resRay K q).ker : ℂ) :=
    eq_div_of_mul_eq hkpos ((mul_comm _ _).trans hgrp.symm)
  rw [finsum_eq_sum_of_fintype, hY]
  unfold genAvg
  rw [← hR, ← hk]
  push_cast
  first
    | (field_simp; done)
    | (field_simp; ring)


theorem heckePrimeSumError_of_grossenPNT' (hG : GrossenPNT) : HeckePrimeSumError :=
  heckePrimeSumError_of_grossenPNT hG principalCoeff

end ManinKP.Kai
end
end


section Bridge
open NumberField NumberField.InfinitePlace IsDedekindDomain Module Ideal Finset Real MeasureTheory
open ManinKP.Kai ManinKP.PrimeAP3 TauCeti.GlobalNumberFields

theorem OMA.solution : OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H3_R1.H1 := by
  intro hG
  have hGP : ManinKP.Kai.GrossenPNT := by
    intro K _ _ A B hA hB
    obtain ⟨C, L, hCL⟩ := hG K A B hA hB
    refine ⟨C, L, fun X hX q _ hq T hT ψ => ?_⟩
    let f : Ideal (𝓞 K) →* ℂ :=
      { toFun := ψ.val
        map_one' := ψ.val_one
        map_mul' := ψ.val_mul }
    have hnorm : ∀ J : Ideal (𝓞 K),
        ‖f J‖ = if J ≠ ⊥ ∧ J ⊔ Ideal.span {((q : ℕ) : 𝓞 K)} = ⊤ then 1 else 0 := by
      intro J
      by_cases hJ : J ∈ integralIdealsPrimeTo (qMod K q)
      · have hJ' : J ≠ ⊥ ∧ J ⊔ Ideal.span {((q : ℕ) : 𝓞 K)} = ⊤ := hJ
        rw [if_pos hJ']
        exact ψ.norm_val_of_mem hJ
      · have hJ' : ¬ (J ≠ ⊥ ∧ J ⊔ Ideal.span {((q : ℕ) : 𝓞 K)} = ⊤) := hJ
        rw [if_neg hJ']
        simp [f, ψ.val_of_not_mem hJ]
    have hprin : ∀ a : 𝓞 K, a ≠ 0 → ((q : ℕ) : 𝓞 K) ∣ a - 1 →
        f (Ideal.span {a}) = ∏ w : InfinitePlace K,
          let z := w.embedding a
          (z / ‖z‖) ^ T.k w * Complex.exp (Complex.I * ((T.t w * Real.log ‖z‖ : ℝ) : ℂ)) := by
      intro a ha0 hqdiv
      have hsub : a - 1 ∈ (qMod K q).finitePart := Ideal.mem_span_singleton.mpr hqdiv
      have hcop : Ideal.span {a} ⊔ (qMod K q).finitePart = ⊤ := by
        rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
        exact ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), (qMod K q).finitePart.neg_mem hsub, by ring⟩
      have hm : Ideal.span {a} ∈ integralIdealsPrimeTo (qMod K q) :=
        ⟨Ideal.span_singleton_eq_bot.not.mpr ha0, hcop⟩
      change ψ.val (Ideal.span {a}) = T.eval (a : K)
      rw [ψ.val_of_mem hm]
      exact ψ.map_principal ⟨Ideal.span {a}, hm⟩ a hsub
        (fun w hw => absurd hw (Finset.notMem_empty _)) rfl
    exact hCL X hX q hq T.k T.t hT f hnorm hprin
  exact ManinKP.Kai.boxPNTError_of_cellSum
    (ManinKP.Kai.cellSumError_of_hecke
      (ManinKP.Kai.heckePrimeSumError_of_grossenPNT' hGP))

end Bridge
