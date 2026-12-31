import OMAReductions.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1
import Mathlib


-- Credit: @Qwert-ly
-- The analytic and finite-extension arguments below adapt the Chebotarev project
-- by Chris Birkbeck and contributors, Apache 2.0, from CBirkbeck/AINTLIB
-- at fa3c5e6ee266ce3060bf9964fa3a592c9f8fcd8e, projects/Chebotarev/CebotarevDensity.
-- Copyright (c) 2026 Chris Birkbeck. All rights reserved.
-- Modified for this proof by combining modules, shortening names, removing
-- unused results and specializing the crossing and degree estimates.
-- Apache 2.0 license text included in the PR description.

-- ForMathlib.LogOneDivSubOne
noncomputable section
open Filter Topology
theorem lim_log_one_div_sub_one_top :
    Tendsto (fun s:ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] (1:ℝ)) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1:Tendsto (fun s:ℝ ↦ s - 1) (𝓝[>] (1:ℝ)) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right 1).tendsto' 1 0 (by ring)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by
        simp only [Set.mem_Ioi] at hs ⊢
        linarith)
  simpa only [one_div] using! h1.inv_tendsto_nhdsGT_zero
theorem lim_ratio_one_div_top_pm_bounded
    {l:Filter ℝ} {g f:ℝ → ℝ} (hg:Tendsto g l atTop)
    (h_le : ∃ C:ℝ, ∀ᶠ s in l, f s ≤ g s + C)
    (h_lower : ∃ C:ℝ, ∀ᶠ s in l, g s - C ≤ f s) :
    Tendsto (fun s:ℝ ↦ f s / g s) l (𝓝 1) := by
  obtain ⟨C₁, hle⟩ := h_le
  obtain ⟨C₂, hlower⟩ := h_lower
  have h0:Tendsto (fun s ↦ (f s - g s) / g s) l (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -C₂) (B := C₁)
      (hlower.mono fun s h ↦ by linarith) (hle.mono fun s h ↦ by linarith) hg
  refine (add_zero (1:ℝ) ▸ h0.const_add 1).congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with s h
  rw [add_div_eq_mul_add_div _ _ h.ne', one_mul, add_sub_cancel]
theorem lim_ratio_one_log_pm_bounded (f:ℝ → ℝ)
    (h_le : ∃ C:ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), f s ≤ Real.log (1 / (s - 1)) + C)
    (h_lower : ∃ C:ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), Real.log (1 / (s - 1)) - C ≤ f s) :
    Tendsto (fun s:ℝ ↦ f s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) :=
  lim_ratio_one_div_top_pm_bounded lim_log_one_div_sub_one_top h_le h_lower
end

-- NumberFieldEulerProduct
noncomputable section
open NumberField
open scoped Topology nonZeroDivisors
noncomputable instance instFintypeSym (α:Type*) [Finite α] (n:ℕ) :
    Fintype (Sym α n) :=
  Fintype.ofFinite (Sym α n)
namespace Chebotarev
section NumberFieldEulerProduct
variable (L:Type*) [Field L] [NumberField L]
abbrev NonzeroIdeal:Type _ := {I:Ideal (𝓞 L) // I ≠ ⊥}
noncomputable def normMult (n:ℕ):ℕ :=
  Nat.card {I:NonzeroIdeal L // Ideal.absNorm I.1 = n}
lemma normMult_z:normMult L 0 = 0 := by
  unfold normMult
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩
lemma normMult_one:normMult L 1 = 1 := by
  unfold normMult
  have:Unique {I:NonzeroIdeal L // Ideal.absNorm I.1 = 1} :=
    { default := ⟨⟨⊤, by simp⟩, Ideal.absNorm_top⟩
      uniq := fun ⟨⟨I, hI⟩, hnorm⟩ ↦
        Subtype.ext (Subtype.ext (Ideal.absNorm_eq_one_iff.mp hnorm)) }
  exact Nat.card_unique
lemma dZeta_tsum_normMult {s:ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∑' n:ℕ, (normMult L n:ℂ) * (n:ℂ) ^ (-s) := by
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0:s ≠ 0 := by rintro rfl; norm_num at hs
    simp [normMult_z, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  · simp only [hn.ne', ↓reduceIte]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    unfold normMult
    have hequiv : {I:Ideal (𝓞 L) // Ideal.absNorm I = n} ≃
        {I:NonzeroIdeal L // Ideal.absNorm I.1 = n} := by
      refine {
        toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
        invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      intro h
      rw [h, Ideal.absNorm_bot] at hI
      lia
    exact_mod_cast Nat.card_congr hequiv
lemma sum_normMult_isBigO :
    (fun n:ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (normMult L k:ℝ))
      =O[Filter.atTop] (fun n:ℕ ↦ (n:ℝ) ^ (1:ℝ)) := by
  classical
  have h_finite : ∀ (b:ℕ), {I:NonzeroIdeal L | Ideal.absNorm I.1 = b}.Finite := fun b ↦
    Set.Finite.preimage (f := fun I:NonzeroIdeal L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n:ℕ, ∑ k ∈ Finset.Icc 1 n, normMult L k =
      Nat.card {I:NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
    have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I:NonzeroIdeal L ↦
      Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I:NonzeroIdeal L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I:NonzeroIdeal L | Ideal.absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
    exact key.symm
  have h_card_bridge : ∀ n:ℕ,
      Nat.card {I:NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} =
      Nat.card {I : (Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1:ℕ):ℝ) ≤ (n:ℝ)} :=
    fun n ↦ Nat.card_congr
      { toFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, by exact_mod_cast hn⟩
        invFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩, by exact_mod_cast hn⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
      tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards with n
  simp only [Function.comp_apply, Real.rpow_one]
  rw [← Nat.cast_sum, h_sum_card n, h_card_bridge n]
  push_cast
  rfl
lemma summ_normMult_mul_cpow_neg {s:ℂ} (hs : 1 < s.re) :
    Summable fun n:ℕ ↦ ‖(normMult L n:ℂ) * (n:ℂ) ^ (-s)‖ := by
  classical
  have h_lss:LSeriesSummable (fun n:ℕ ↦ ((normMult L n:ℝ):ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n ↦ (normMult L n:ℝ))
      (sum_normMult_isBigO L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      (by exact_mod_cast hs)
  have h_term_eq:LSeries.term (fun n:ℕ ↦ ((normMult L n:ℝ):ℂ)) s =
      fun n ↦ (normMult L n:ℂ) * (n:ℂ) ^ (-s) := by
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn
      simp [normMult_z]
    · simp [Complex.cpow_neg, div_eq_mul_inv]
  exact (h_term_eq ▸ h_lss :
    Summable fun n ↦ (normMult L n:ℂ) * (n:ℂ) ^ (-s)).norm
private noncomputable def insertPiEquiv {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι)
    (ha:a ∉ s) : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
  ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd
@[simp] private lemma insertPiEquiv_fst {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι)
    (ha:a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    (insertPiEquiv a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl
@[simp] private lemma insertPiEquiv_snd {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι)
    (ha:a ∉ s) (e : {i // i ∈ insert a s} → ℕ) (i : {i // i ∈ s}) :
    (insertPiEquiv a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl
private lemma prodInsertAttach {ι:Type*} [DecidableEq ι] (g:ι → ℂ) (a:ι) (s:Finset ι)
    (ha:a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
      g a ^ (insertPiEquiv a s ha e).1 *
        ∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i := by
  rw [insertPiEquiv_fst]
  conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i)
    = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
    Finset.prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
  rw [Finset.attach_insert, Finset.prod_insert, Finset.prod_image]
  · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · simpa only [Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and,
      Subtype.exists, exists_prop, exists_eq_right] using ha
private lemma finsetGeometricProd_summ_hasSum {ι:Type*} (g:ι → ℂ)
    (hg : ∀ i, ‖g i‖ < 1) (s:Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
        (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ‖∏ i ∈ Finset.attach ∅, g i.1 ^ e i‖)
          = fun _ ↦ (1:ℝ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1:ℝ))).summable
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ∏ i ∈ Finset.attach ∅, g i.1 ^ e i)
          = fun _ ↦ (1:ℂ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1:ℂ))
  | insert a s ha ih =>
    obtain ⟨ihsum, ihhas⟩ := ih
    rw [Finset.prod_insert ha]
    have hgeo:HasSum (fun n:ℕ ↦ g a ^ n) (1 - g a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hg a)
    have hgeosum:Summable (fun n:ℕ ↦ ‖g a ^ n‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
    have hprodsum:Summable (fun x:ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) :=
      summable_mul_of_summable_norm (f := fun n:ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHsum:Summable (fun x:ℕ × ({i // i ∈ s} → ℕ) ↦
        ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) :=
      Summable.mul_norm (f := fun n:ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHhas:HasSum (fun x:ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ((1 - g a)⁻¹ * ∏ i ∈ s, (1 - g i)⁻¹) :=
      HasSum.mul (f := fun n:ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeo ihhas hprodsum
    refine ⟨?_, ?_⟩
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ‖∏ i ∈ (insert a s).attach, g i.1 ^ e i‖)
          = (fun x:ℕ × ({i // i ∈ s} → ℕ) ↦
              ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).summable_iff.mpr hHsum
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
          = (fun x:ℕ × ({i // i ∈ s} → ℕ) ↦
              g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).hasSum_iff.mpr hHhas
private lemma prod_natCast_cpow {ι:Type*} (S:Finset ι) (m:ι → ℕ) (z:ℂ) :
    (∏ i ∈ S, (m i:ℂ) ^ z) = ((∏ i ∈ S, m i:ℕ):ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
lemma norm_norm_cpow_neg_lt_one {s:ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1:ℂ) ^ (-s)‖ < 1 := by
  have hne0:Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1:Ideal.absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)
theorem norm_prod_pow_prime
    (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e:S → ℕ) :
    Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
      ∏ 𝔭 ∈ S.attach, Ideal.absNorm 𝔭.1.1 ^ e 𝔭 := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm 𝔭.1.1 (e 𝔭)
theorem prod_norm_cpow_norm_prod_pow_cpow {s:ℂ}
    (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e:S → ℕ) :
    (∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1:ℂ) ^ (-(e 𝔭:ℂ) * s)) =
      (Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭):ℂ) ^ (-s) := by
  have hinner : ∀ 𝔭 ∈ S.attach,
      (Ideal.absNorm 𝔭.1.1:ℂ) ^ (-(e 𝔭:ℂ) * s) =
        ((Ideal.absNorm 𝔭.1.1 ^ e 𝔭:ℕ):ℂ) ^ (-s) := fun 𝔭 _ ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
    ring_nf
  rw [Finset.prod_congr rfl hinner, prod_natCast_cpow, norm_prod_pow_prime]
private instance instFiniteAbsNormFiber (n:ℕ) :
    Finite {I:NonzeroIdeal L // Ideal.absNorm I.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I:NonzeroIdeal L ↦ I.1)
    ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)
private lemma tsum_normFiber {M:Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] (n:ℕ) (g:ℕ → M) :
    (∑' y : {I:NonzeroIdeal L // Ideal.absNorm I.1 = n}, g (Ideal.absNorm y.1.1))
      = normMult L n • g n :=
  (tsum_congr fun y : {I:NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦ by rw [y.2]).trans
    (tsum_const (g n))
theorem hasSum_nzIdeal_norm_cpow {s:ℂ} (hs : 1 < s.re) :
    HasSum (fun I:NonzeroIdeal L ↦ (Ideal.absNorm I.1:ℂ) ^ (-s))
      (NumberField.dedekindZeta L s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I:NonzeroIdeal L ↦ Ideal.absNorm I.1)
  have hval : ∀ n:ℕ, (∑' y : {I:NonzeroIdeal L // Ideal.absNorm I.1 = n},
      (Ideal.absNorm (y.1).1:ℂ) ^ (-s)) = (normMult L n:ℂ) * (n:ℂ) ^ (-s) :=
    fun n ↦ by rw [tsum_normFiber L n fun k ↦ (k:ℂ) ^ (-s), nsmul_eq_mul]
  have hnorm : ∀ n:ℕ, (∑' y : {I:NonzeroIdeal L // Ideal.absNorm I.1 = n},
      ‖(Ideal.absNorm (y.1).1:ℂ) ^ (-s)‖) = ‖(normMult L n:ℂ) * (n:ℂ) ^ (-s)‖ :=
    fun n ↦ by
      rw [tsum_normFiber L n fun k ↦ ‖(k:ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
  have hsummable:Summable fun I:NonzeroIdeal L ↦ ‖(Ideal.absNorm I.1:ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    exact (summ_normMult_mul_cpow_neg L hs).congr fun n ↦ (hnorm n).symm
  have hsummable_sigma:Summable fun p:Σ n, {I:NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦
      (Ideal.absNorm (e p).1:ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I:NonzeroIdeal L ↦ (Ideal.absNorm I.1:ℂ) ^ (-s))).mpr
      hsummable.of_norm
  have hval_sum : (∑' I:NonzeroIdeal L, (Ideal.absNorm I.1:ℂ) ^ (-s))
      = NumberField.dedekindZeta L s := by
    rw [dZeta_tsum_normMult L hs,
      ← e.tsum_eq (fun I ↦ (Ideal.absNorm I.1:ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
    exact tsum_congr hval
  exact hval_sum ▸ hsummable.of_norm.hasSum
open UniqueFactorizationMonoid in
private theorem factorization_primePow_apply
    (𝔭 𝔮 : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n:ℕ) :
    factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
    normalize_eq, Multiset.count_singleton]
  split_ifs <;> simp_all [Subtype.ext_iff]
open UniqueFactorizationMonoid in
private theorem factorization_prod_primePow_apply
    (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
      ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.attach_empty, Finset.prod_empty, Finset.sum_empty, factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.attach_insert, Finset.prod_insert, Finset.sum_insert,
      factorization_mul (pow_ne_zero _ a.2.2)
        (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
      Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
      Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
    · rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      exact ha ((Subtype.mk.inj hx) ▸ x.2)
open UniqueFactorizationMonoid in
private theorem factorization_prod_primePow_eq
    (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
  classical
  rw [factorization_prod_primePow_apply L S e 𝔮]
  simp_rw [factorization_primePow_apply L]
  by_cases h𝔮:𝔮 ∈ S
  · rw [if_pos h𝔮, Finset.sum_eq_single (⟨𝔮, h𝔮⟩ : {x // x ∈ S})]
    · rw [if_pos rfl]
    · rintro b _ hb
      rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_attach S _) h
  · rw [if_neg h𝔮, Finset.sum_eq_zero]
    rintro ⟨b, hb⟩ -
    rw [if_neg (fun h:𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]
open UniqueFactorizationMonoid in
private noncomputable def primeFactorsOf (𝔞:NonzeroIdeal L) :
    Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
  (normalizedFactors 𝔞.1).toFinset.attach.map
    (⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
        have hp := p.2
        rw [Multiset.mem_toFinset] at hp
        exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
          (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
        {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
      fun a b h ↦ Subtype.ext (congrArg
        (fun x : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x:Ideal (𝓞 L))) h)⟩ :
      {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
open UniqueFactorizationMonoid in
private theorem mem_primeFactorsOf (𝔞:NonzeroIdeal L) (p:Ideal (𝓞 L))
    (hp:p ∈ normalizedFactors 𝔞.1) :
    ∃ 𝔭 ∈ primeFactorsOf L 𝔞, 𝔭.1 = p := by
  refine ⟨⟨p, ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
      (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
  rw [primeFactorsOf, Finset.mem_map]
  exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, Finset.mem_attach _ _, rfl⟩
open UniqueFactorizationMonoid in
private theorem factorization_idealOfExp_eq
    (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f:S →₀ ℕ) (𝔮:S) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
  classical
  have hprod : (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h:q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
      = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
    Finset.prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
  rw [← hprod, factorization_prod_primePow_eq L S
    (fun q ↦ if h:q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]
open UniqueFactorizationMonoid in
private theorem prod_primePow_count_eq (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (𝔞:NonzeroIdeal L) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
    (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
  classical
  rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
      = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
    rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), ← Finset.prod_attach S
      (fun p ↦ p.1 ^ (normalizedFactors 𝔞.1).count p.1)]]
  rw [← Finset.prod_subset (s₁ := (normalizedFactors 𝔞.1).toFinset)
    (s₂ := S.image (fun 𝔭 ↦ 𝔭.1))
    (fun p hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      obtain ⟨𝔭, h𝔭S, rfl⟩ := hsupp p hp
      exact Finset.mem_image.mpr ⟨𝔭, h𝔭S, rfl⟩)
    (fun p _ hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      rw [Multiset.count_eq_zero_of_notMem hp, pow_zero])]
  conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
  exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
    intro p hp
    simp only [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    by_contra hc
    rw [Multiset.count_eq_zero_of_notMem hc, pow_zero] at hp
    exact hp rfl)).symm
omit [NumberField L] in
private theorem weight_prod_primePow (w:Ideal (𝓞 L) → ℂ) (hw_one:w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟:Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e:S → ℕ) :
    w (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ S.attach, (w 𝔭.1.1) ^ e 𝔭 := by
  classical
  have wpow : ∀ (𝔭:Ideal (𝓞 L)) (_:𝔭 ≠ ⊥) (k:ℕ), w (𝔭 ^ k) = (w 𝔭) ^ k := by
    intro 𝔭 h𝔭 k
    induction k with
    | zero => simpa using hw_one
    | succ n ih => rw [pow_succ, hw_mul (pow_ne_zero _ h𝔭) h𝔭, ih, pow_succ]
  have key : ∀ T:Finset S, w (∏ 𝔭 ∈ T, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ T, (w 𝔭.1.1) ^ e 𝔭 := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hw_one
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        hw_mul (pow_ne_zero _ a.1.2.2)
          (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
        wpow a.1.1 a.1.2.2, ih]
  exact key S.attach
private theorem weighted_prod_eulerFactor_tsum {s:ℂ} (hs : 1 < s.re)
    (w:Ideal (𝓞 L) → ℂ) (hw_one:w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟:Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1)
    (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (idealOfExp : (S →₀ ℕ) → NonzeroIdeal L)
    (hidealOfExp : ∀ e:S →₀ ℕ,
      (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
    (hinj:Function.Injective idealOfExp) :
    (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞:Set.range idealOfExp,
          w 𝔞.1.1 * (Ideal.absNorm 𝔞.1.1:ℂ) ^ (-s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
    ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
      (norm_norm_cpow_neg_lt_one L hs 𝔭)
  have hHS := (finsetGeometricProd_summ_hasSum
    (fun 𝔭 : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)) hg S).2
  have hsummand : ∀ e:S →₀ ℕ,
      (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (Ideal.absNorm 𝔭.1.1:ℂ) ^ (-s)) ^ e 𝔭)
        = w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1:ℂ) ^ (-s) := fun e ↦ by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      show (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1:ℂ) ^ (-s)) ^ e 𝔭)
        = ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1:ℂ) ^ (-(e 𝔭:ℂ) * s) from
      Finset.prod_congr rfl fun 𝔭 _ ↦ by
        rw [← Complex.cpow_nat_mul]
        ring_nf,
      prod_norm_cpow_norm_prod_pow_cpow L S (fun 𝔭 ↦ e 𝔭),
      ← weight_prod_primePow L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
  have hHS':HasSum
      (fun e:S →₀ ℕ ↦ w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1:ℂ) ^ (-s))
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹) := by
    have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
    refine hbase.congr_fun fun e ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
    exact (hsummand e).symm
  rw [← hHS'.tsum_eq]
  exact (tsum_range
    (fun 𝔞:NonzeroIdeal L ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s)) hinj).symm
open UniqueFactorizationMonoid in
theorem weighted_eulerProduct_tsum {s:ℂ} (hs : 1 < s.re)
    (w:Ideal (𝓞 L) → ℂ) (hw_one:w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟:Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    (∏' 𝔭 : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞:NonzeroIdeal L, w 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s) := by
  classical
  set P := {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set Dw:NonzeroIdeal L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s) with hDw
  set idealOfExp : (S:Finset P) → (S →₀ ℕ) → NonzeroIdeal L :=
    fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
      Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
  have hnormD:Summable fun 𝔞:NonzeroIdeal L ↦ ‖Dw 𝔞‖ := by
    refine ((hasSum_nzIdeal_norm_cpow L hs).summable.norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
    rw [hDw]
    exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
  have hinj : ∀ S:Finset P, Function.Injective (idealOfExp S) := by
    intro S e e' h
    rw [hidealOfExp, Subtype.mk.injEq] at h
    ext 𝔮
    rw [← factorization_idealOfExp_eq L S e 𝔮, ← factorization_idealOfExp_eq L S e' 𝔮, h]
  have hmem : ∀ (S:Finset P) (𝔞:NonzeroIdeal L),
      (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
      𝔞 ∈ Set.range (idealOfExp S) := by
    intro S 𝔞 hsupp
    refine ⟨Finsupp.onFinset S.attach
      (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
    rw [hidealOfExp, Subtype.ext_iff]
    simpa only [Finsupp.onFinset_apply] using prod_primePow_count_eq L S 𝔞 hsupp
  have hpartial : ∀ S:Finset P,
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞:Set.range (idealOfExp S), Dw 𝔞.1 := by
    intro S
    exact weighted_prod_eulerFactor_tsum L hs w hw_one hw_mul hw_norm S (idealOfExp S)
      (fun e ↦ rfl) (hinj S)
  refine HasProd.tprod_eq ?_
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion (primeFactorsOf L), fun S hS ↦ ?_⟩
  have hF_sub : ∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
    intro 𝔞 h𝔞F
    refine hmem S 𝔞 fun p hp ↦ ?_
    obtain ⟨𝔭, h𝔭, rfl⟩ := mem_primeFactorsOf L 𝔞 p hp
    exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
  rw [dist_eq_norm, hpartial S]
  have hsplit : ∑' 𝔞:NonzeroIdeal L, Dw 𝔞 =
      (∑' 𝔞:Set.range (idealOfExp S), Dw 𝔞.1) +
        ∑' 𝔞 : ↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
    (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hF
  refine (hnormD.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(Set.range (idealOfExp S))ᶜ ↦
      (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ∉ F} ↦ (z:NonzeroIdeal L)) h))
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)
open UniqueFactorizationMonoid in
theorem dZeta_tprod_prime {s:ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏' 𝔭 : {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹ := by
  have hw := weighted_eulerProduct_tsum L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)
  simp only [one_mul] at hw
  exact (hw.trans (hasSum_nzIdeal_norm_cpow L hs).tsum_eq).symm
theorem dZeta_re_pos_one_lt (s:ℝ) (hs : 1 < s) :
    0 < (NumberField.dedekindZeta L (s:ℂ)).re := by
  have hs' : (1:ℝ) < ((s:ℂ)).re := by simpa using hs
  set g:ℕ → ℝ := fun n ↦ (normMult L n:ℝ) * (n:ℝ) ^ (-s) with hg
  have key : ∀ n:ℕ,
      (normMult L n:ℂ) * (n:ℂ) ^ (-(s:ℂ)) = ((g n:ℝ):ℂ) := by
    intro n
    have hcast : ((n:ℝ) ^ (-s):ℝ) = ((n:ℂ) ^ (-(s:ℂ))) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n) (-s)]
      norm_cast
    rw [hg]
    push_cast [hcast]
    ring
  have hsumC:Summable
      fun n:ℕ ↦ (normMult L n:ℂ) * (n:ℂ) ^ (-(s:ℂ)) :=
    (summ_normMult_mul_cpow_neg L hs').of_norm
  have hsumR:Summable g := Complex.summable_ofReal.mp (by simpa only [key] using hsumC)
  have hre : (NumberField.dedekindZeta L (s:ℂ)).re = ∑' n:ℕ, g n := by
    rw [dZeta_tsum_normMult L hs']
    simp_rw [key]
    rw [Complex.re_tsum (by simpa only [key] using hsumC)]
    simp
  rw [hre]
  refine hsumR.tsum_pos (fun n ↦ ?_) 1 ?_
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [hg]
    simp [normMult_one]
end NumberFieldEulerProduct
end Chebotarev
end

-- Density
noncomputable section
open Filter NumberField Topology Set
namespace Chebotarev
variable {K:Type*} [Field K] [NumberField K] {S:Set (Ideal (𝓞 K))} {δ:ℝ}
def primeSum (S:Set (Ideal (𝓞 K))) (s:ℝ):ℝ :=
  ∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)
theorem primeSum_def (S:Set (Ideal (𝓞 K))) (s:ℝ) :
    primeSum S s =
      ∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1:ℝ) ^ (-s) := rfl
def HasDirichletDensity (S:Set (Ideal (𝓞 K))) (δ:ℝ):Prop :=
  Tendsto
    (fun s:ℝ ↦ primeSum S s / primeSum (univ:Set (Ideal (𝓞 K))) s)
    (𝓝[>] 1) (𝓝 δ)
def HasUpperDirichletDensity (S:Set (Ideal (𝓞 K))) (δ:ℝ):Prop :=
  limsup
    (fun s:ℝ ↦ primeSum S s / primeSum (univ:Set (Ideal (𝓞 K))) s)
    (𝓝[>] 1) = δ
def HasLowerDirichletDensity (S:Set (Ideal (𝓞 K))) (δ:ℝ):Prop :=
  liminf
    (fun s:ℝ ↦ primeSum S s / primeSum (univ:Set (Ideal (𝓞 K))) s)
    (𝓝[>] 1) = δ
private theorem summ_nzIdeal_norm_rpow {s:ℝ} (hs : 1 < s) :
    Summable (fun I:NonzeroIdeal K ↦ (Ideal.absNorm I.1:ℝ) ^ (-s)) :=
  ((hasSum_nzIdeal_norm_cpow K (s := (s:ℂ)) (by simpa using hs)).summable.norm).congr
    fun I ↦ (Complex.norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp I.2)) _).trans <| by simp
theorem summ_prime_norm_rpow (S:Set (Ideal (𝓞 K))) {s:ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)) :=
  ((summ_nzIdeal_norm_rpow hs).comp_injective
    (i := fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (⟨𝔭.1, 𝔭.2.2.2⟩ : NonzeroIdeal K))
    fun _ _ hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)).congr fun _ ↦ rfl
private theorem primeSum_nn (S:Set (Ideal (𝓞 K))) (s:ℝ) :
    0 ≤ primeSum S s :=
  tsum_nonneg fun _ ↦ by positivity
private theorem primeSum_univ {s:ℝ} (hs : 1 < s) :
    primeSum S s ≤ primeSum (univ:Set (Ideal (𝓞 K))) s := by
  rw [primeSum_def, primeSum_def]
  refine (summ_prime_norm_rpow S hs).tsum_le_tsum_of_inj
    (fun 𝔭 ↦ ⟨𝔭.1, mem_univ _, 𝔭.2.2.1, 𝔭.2.2.2⟩)
    (fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab))
    (fun c _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun _ ↦ le_rfl) (summ_prime_norm_rpow (univ:Set (Ideal (𝓞 K))) hs)
theorem primeSum_subset {T:Set (Ideal (𝓞 K))} (hST:S ⊆ T) {s:ℝ} (hs : 1 < s) :
    primeSum S s ≤ primeSum T s := by
  rw [primeSum_def, primeSum_def]
  refine (summ_prime_norm_rpow S hs).tsum_le_tsum_of_inj
    (fun 𝔭 ↦ ⟨𝔭.1, hST 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩)
    (fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab))
    (fun c _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun _ ↦ le_rfl) (summ_prime_norm_rpow T hs)
theorem primeSum_union_disjoint {T:Set (Ideal (𝓞 K))} (hDisj:Disjoint S T) {s:ℝ}
    (hs : 1 < s) :
    primeSum (S ∪ T) s = primeSum S s + primeSum T s := by
  let eS : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1:Ideal (𝓞 K)) ∈ S} :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inl 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩, 𝔭.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eT : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1:Ideal (𝓞 K)) ∈ S}ᶜ :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inr 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩,
        fun h ↦ hDisj.le_bot ⟨h, 𝔭.2.1⟩⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2.1.resolve_left x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [primeSum_def, primeSum_def, primeSum_def,
    ← (summ_prime_norm_rpow (S ∪ T) hs).tsum_subtype_add_tsum_subtype_compl
      {x | (x.1:Ideal (𝓞 K)) ∈ S},
    ← eS.tsum_eq (fun x ↦ (Ideal.absNorm (x.1:Ideal (𝓞 K)):ℝ) ^ (-s)),
    ← eT.tsum_eq (fun x ↦ (Ideal.absNorm (x.1:Ideal (𝓞 K)):ℝ) ^ (-s))]
  rfl
theorem primeSum_univ_forall_prime_mem
    (hS : ∀ 𝔭:Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∈ S) (s:ℝ) :
    primeSum S s = primeSum (univ:Set (Ideal (𝓞 K))) s := by
  let e : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      {𝔭:Ideal (𝓞 K) // 𝔭 ∈ (univ:Set (Ideal (𝓞 K))) ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
    Equiv.subtypeEquivRight fun 𝔭 ↦
      ⟨fun h ↦ ⟨mem_univ _, h.2⟩, fun h ↦ ⟨hS 𝔭 h.2.1 h.2.2, h.2⟩⟩
  rw [primeSum_def, primeSum_def,
    ← e.tsum_eq (fun 𝔭 ↦ (Ideal.absNorm (𝔭.1:Ideal (𝓞 K)):ℝ) ^ (-s))]
  rfl
private theorem isBoundedUnder_ge_primeSum_ratio (S:Set (Ideal (𝓞 K))) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] (1:ℝ))
      (fun s ↦ primeSum S s / primeSum (univ:Set (Ideal (𝓞 K))) s) :=
  isBoundedUnder_of ⟨0, fun s ↦ div_nonneg (primeSum_nn S s)
    (primeSum_nn univ s)⟩
private theorem eventually_primeSum_ratio_one (S:Set (Ideal (𝓞 K))) :
    ∀ᶠ s in 𝓝[>] (1:ℝ),
      primeSum S s / primeSum (univ:Set (Ideal (𝓞 K))) s ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin] with s hs using
    div_le_one_of_le₀ (primeSum_univ hs) (primeSum_nn univ s)
theorem HasDirichletDensity.of_upper_eq_lower (hUp:HasUpperDirichletDensity S δ)
    (hLow:HasLowerDirichletDensity S δ) :
    HasDirichletDensity S δ :=
  tendsto_of_liminf_eq_limsup hLow hUp
    ⟨1, eventually_map.mpr (eventually_primeSum_ratio_one S)⟩
    (isBoundedUnder_ge_primeSum_ratio S)
theorem HasDirichletDensity.hasUpper (h:HasDirichletDensity S δ) :
    HasUpperDirichletDensity S δ :=
  h.limsup_eq
theorem HasDirichletDensity.hasLower (h:HasDirichletDensity S δ) :
    HasLowerDirichletDensity S δ :=
  h.liminf_eq
theorem HasDirichletDensity.union_of_disjoint {T:Set (Ideal (𝓞 K))} (hDisj:Disjoint S T)
    {ε:ℝ} (hS:HasDirichletDensity S δ) (hT:HasDirichletDensity T ε) :
    HasDirichletDensity (S ∪ T) (δ + ε) := by
  rw [HasDirichletDensity] at hS hT ⊢
  refine (hS.add hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [primeSum_union_disjoint hDisj hs, add_div]
theorem HasLowerDirichletDensity.mono {T:Set (Ideal (𝓞 K))} (hST:S ⊆ T) {ε:ℝ}
    (hS:HasLowerDirichletDensity S δ) (hT:HasLowerDirichletDensity T ε) :
    δ ≤ ε := by
  rw [HasLowerDirichletDensity] at hS hT
  rw [← hS, ← hT]
  refine liminf_le_liminf ?_ (isBoundedUnder_ge_primeSum_ratio S)
    (isCoboundedUnder_ge_of_eventually_le (x := 1) _
      (eventually_primeSum_ratio_one T))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_le_div_of_nonneg_right (primeSum_subset hST hs)
    (primeSum_nn univ s)
variable (K)
private theorem summ_prime2_norm_rpow {s:ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)) :=
  ((summ_prime_norm_rpow (univ:Set (Ideal (𝓞 K))) hs).comp_injective
    (Equiv.subtypeEquivRight fun _ ↦ ⟨(⟨mem_univ _, ·⟩), And.right⟩).injective).congr fun _ ↦ rfl
private theorem two_norm_prime {𝔭:Ideal (𝓞 K)} (hp:𝔭.IsPrime) (hne:𝔭 ≠ ⊥) :
    (2:ℝ) ≤ (Ideal.absNorm 𝔭:ℝ) :=
  mod_cast (Nat.two_le_iff _).2
    ⟨mt Ideal.absNorm_eq_zero_iff.1 hne, mt Ideal.absNorm_eq_one_iff.1 hp.ne_top⟩
private theorem norm_rpow_neg_lt_one {𝔭:Ideal (𝓞 K)} (hp:𝔭.IsPrime) (hne:𝔭 ≠ ⊥) {s:ℝ}
    (hs : 1 < s) : (Ideal.absNorm 𝔭:ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by linarith [two_norm_prime K hp hne]) (by linarith)
private theorem primeHigherTail_term_le {𝔭:Ideal (𝓞 K)} (hp:𝔭.IsPrime) (hne:𝔭 ≠ ⊥)
    {s:ℝ} (hs : 1 < s) :
    (Ideal.absNorm 𝔭:ℝ) ^ (-(2:ℝ) * s) / (1 - (Ideal.absNorm 𝔭:ℝ) ^ (-s)) ≤
      2 * (Ideal.absNorm 𝔭:ℝ) ^ (-(2:ℝ)) := by
  set x:ℝ := (Ideal.absNorm 𝔭:ℝ)
  have hx : (2:ℝ) ≤ x := two_norm_prime K hp hne
  have hxs_half:x ^ (-s) ≤ 1 / 2 :=
    calc x ^ (-s) ≤ (2:ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos zero_lt_two hx (by linarith)
      _ ≤ (2:ℝ) ^ (-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hden_pos : (0:ℝ) < 1 - x ^ (-s) := by linarith
  have hinv_le : (1 - x ^ (-s))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos (by norm_num)]; linarith
  have hexp:x ^ (-(2:ℝ) * s) ≤ x ^ (-(2:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul hinv_le hexp (by positivity) (by positivity)
theorem primeZetaHigherTail_bounded :
    ∃ C:ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), ∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1:ℝ) ^ (-(2:ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)) ≤ C := by
  refine ⟨2 * ∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1:ℝ) ^ (-(2:ℝ)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_Ioi] at hs
  have hbound : ∀ 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1:ℝ) ^ (-(2:ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)) ≤
        2 * (Ideal.absNorm 𝔭.1:ℝ) ^ (-(2:ℝ)) := fun 𝔭 ↦
    primeHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs
  have hnonneg : ∀ 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) ^ (-(2:ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)) :=
    fun 𝔭 ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
      (by have := norm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs; linarith)
  have hsummable_rhs:Summable (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      2 * (Ideal.absNorm 𝔭.1:ℝ) ^ (-(2:ℝ))) :=
    (summ_prime2_norm_rpow K one_lt_two).mul_left 2
  exact ((Summable.of_nonneg_of_le hnonneg hbound hsummable_rhs).tsum_le_tsum hbound
    hsummable_rhs).trans_eq tsum_mul_left
private theorem primeSum_univ_tsum_prime2 (s:ℝ) :
    primeSum (univ:Set (Ideal (𝓞 K))) s =
      ∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, (Ideal.absNorm 𝔭.1:ℝ) ^ (-s) := by
  rw [primeSum_def, ← (Equiv.subtypeEquivRight fun 𝔭 ↦
    ⟨fun h ↦ ⟨mem_univ _, h⟩, And.right⟩).tsum_eq _]
  rfl
private theorem one_sub_norm_rpow_pos {𝔭:Ideal (𝓞 K)} (hp:𝔭.IsPrime) (hne:𝔭 ≠ ⊥)
    {s:ℝ} (hs : 1 < s) : (0:ℝ) < 1 - (Ideal.absNorm 𝔭:ℝ) ^ (-s) :=
  sub_pos.mpr (norm_rpow_neg_lt_one K hp hne hs)
private theorem neg_log_one_sub_sub_le {x:ℝ} (hx0 : 0 ≤ x) (hx1:x < 1) :
    0 ≤ - Real.log (1 - x) - x ∧ - Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  refine ⟨by have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 - x by linarith); linarith, ?_⟩
  have key := Real.abs_log_sub_add_sum_range_le habs 1
  simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one,
    abs_of_nonneg hx0] at key
  linarith [(abs_le.mp key).1]
private theorem summ_neg_log_one_sub_norm_rpow {s:ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      - Real.log (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s))) :=
  ((Real.summable_log_one_add_of_summable
    (summ_prime2_norm_rpow K hs).neg).neg).congr fun _ ↦ rfl
private theorem log_dZeta_re_tsum_neg_log_one_sub {s:ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K (s:ℂ)).re =
      ∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s))) := by
  set g : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s))⁻¹ with hg
  have hgpos : ∀ 𝔭, 0 < g 𝔭 :=
    fun 𝔭 ↦ inv_pos.mpr (one_sub_norm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs)
  have hlogsum:Summable (fun 𝔭 ↦ Real.log (g 𝔭)) :=
    (summ_neg_log_one_sub_norm_rpow K hs).congr fun 𝔭 ↦ by rw [hg, Real.log_inv]
  have hCprod:HasProd (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ)))⁻¹)
      ((Real.exp (∑' 𝔭, Real.log (g 𝔭)):ℝ):ℂ) := by
    refine ((Real.hasProd_of_hasSum_log hgpos hlogsum.hasSum).map Complex.ofRealHom
      Complex.continuous_ofReal).congr_fun fun 𝔭 ↦ ?_
    rw [Function.comp_apply, Complex.ofRealHom_eq_coe, hg]
    push_cast [Complex.ofReal_cpow (show (0:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) by positivity)]
    ring
  have hre : (dedekindZeta K (s:ℂ)).re = Real.exp (∑' 𝔭, Real.log (g 𝔭)) := by
    rw [dZeta_tprod_prime K (by simpa using hs), hCprod.tprod_eq,
      Complex.ofReal_re]
  rw [hre, Real.log_exp]
  exact tsum_congr fun 𝔭 ↦ by rw [hg, Real.log_inv]
private theorem abs_tsum_neg_log_one_sub_sub_rpow_le :
    ∃ C:ℝ, ∀ᶠ (s:ℝ) in 𝓝[>] (1:ℝ),
      |∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s))
          - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s))| ≤ C := by
  obtain ⟨C, hC⟩ := primeZetaHigherTail_bounded K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_tail hs1
  simp only [mem_Ioi] at hs1
  set f : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ - Real.log (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)) - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)
  set h : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (Ideal.absNorm 𝔭.1:ℝ) ^ (-(2:ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)) with hh
  have hxbound : ∀ 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1:ℝ) ^ (-s) < 1 := fun 𝔭 ↦ norm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs1
  have hxnn : ∀ 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) ^ (-s) := fun 𝔭 ↦ Real.rpow_nonneg (by positivity) _
  have hfnn : ∀ 𝔭, 0 ≤ f 𝔭 := fun 𝔭 ↦ (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).1
  have hfle : ∀ 𝔭, f 𝔭 ≤ h 𝔭 := fun 𝔭 ↦ by
    refine (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).2.trans_eq ?_
    rw [hh]
    congr 1
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hsummh:Summable h :=
    Summable.of_nonneg_of_le
      (fun 𝔭 ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
        (one_sub_norm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs1).le)
      (fun 𝔭 ↦ primeHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs1)
      ((summ_prime2_norm_rpow K one_lt_two).mul_left 2)
  have hsummf:Summable f := Summable.of_nonneg_of_le hfnn hfle hsummh
  rw [abs_of_nonneg (tsum_nonneg hfnn)]
  exact (hsummf.tsum_le_tsum hfle hsummh).trans hs_tail
theorem logDedekindZeta_sub_primeSum_bounded :
    ∃ C:ℝ, ∀ᶠ (s:ℝ) in 𝓝[>] (1:ℝ), |Real.log (dedekindZeta K (s:ℂ)).re
      - primeSum (univ:Set (Ideal (𝓞 K))) s| ≤ C := by
  obtain ⟨C, hC⟩ := abs_tsum_neg_log_one_sub_sub_rpow_le K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_bound hs1
  simp only [mem_Ioi] at hs1
  rwa [log_dZeta_re_tsum_neg_log_one_sub K hs1,
    primeSum_univ_tsum_prime2 K s,
    ← (summ_neg_log_one_sub_norm_rpow K hs1).tsum_sub
      (summ_prime2_norm_rpow K hs1)]
theorem logDedekindZeta_sub_log_inv_sub_one_bounded :
    ∃ C:ℝ, ∀ᶠ (s:ℝ) in 𝓝[>] (1:ℝ),
      |Real.log (dedekindZeta K (s:ℂ)).re - Real.log (1 / (s - 1))| ≤ C := by
  set r := dedekindZeta_residue K
  have hrpos : 0 < r := dedekindZeta_residue_pos K
  have hF:Tendsto (fun s:ℝ ↦ (s - 1) * (dedekindZeta K (s:ℂ)).re)
      (𝓝[>] (1:ℝ)) (𝓝 r) := by
    refine ((Complex.continuous_re.tendsto _).comp
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr fun s ↦ ?_
    rw [Function.comp_apply, show ((s:ℂ) - 1) = ((s - 1:ℝ):ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  refine ⟨max |Real.log (r / 2)| |Real.log (2 * r)|, ?_⟩
  have hev : ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      (s - 1) * (dedekindZeta K (s:ℂ)).re ∈ Ioo (r / 2) (2 * r) :=
    hF.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with s hF_s hs1
  simp only [mem_Ioi] at hs1
  have hsm1 : (0:ℝ) < s - 1 := by linarith
  obtain ⟨hlo, hhi⟩ := hF_s
  have hFpos : (0:ℝ) < (s - 1) * (dedekindZeta K (s:ℂ)).re := by linarith
  have hζpos : (0:ℝ) < (dedekindZeta K (s:ℂ)).re := (mul_pos_iff_of_pos_left hsm1).mp hFpos
  rw [one_div, Real.log_inv, sub_neg_eq_add,
    ← Real.log_mul hζpos.ne' hsm1.ne', mul_comm]
  exact abs_le_max_abs_abs (Real.log_lt_log (by linarith) hlo).le (Real.log_lt_log hFpos hhi).le
theorem log_minus_bounded_primeSum :
    ∃ C:ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ),
      Real.log (1 / (s - 1)) - C
        ≤ primeSum (univ:Set (Ideal (𝓞 K))) s := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]
theorem primeSum_log_plus_bounded :
    ∃ C:ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ),
      primeSum (univ:Set (Ideal (𝓞 K))) s
        ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]
theorem primeSum_univ_lim_log :
    Tendsto
      (fun s:ℝ ↦ primeSum (univ:Set (Ideal (𝓞 K))) s
        / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 1) :=
  lim_ratio_one_log_pm_bounded _
    (primeSum_log_plus_bounded K)
    (log_minus_bounded_primeSum K)
theorem primeSum_univ_lim_top :
    Tendsto (primeSum (univ:Set (Ideal (𝓞 K)))) (𝓝[>] 1) atTop := by
  have hL := lim_log_one_div_sub_one_top
  have hhalf:Tendsto (fun s:ℝ ↦ (1 / 2:ℝ) * Real.log (1 / (s - 1))) (𝓝[>] 1) atTop :=
    hL.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hhalf
  filter_upwards [(primeSum_univ_lim_log K).eventually
      (Ioi_mem_nhds (show (1 / 2:ℝ) < 1 by norm_num)), hL.eventually_gt_atTop 0] with s hs hpos
  exact ((lt_div_iff₀ hpos).mp hs).le
theorem primeSum_ct_fin (hS:S.Finite)
    {s:ℝ} (hs : 0 < s) :
    primeSum S s ≤
      Nat.card {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := by
  have:Finite {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
    (hS.subset fun _ hx ↦ hx.1).to_subtype
  have:Fintype {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := Fintype.ofFinite _
  rw [primeSum_def, tsum_fintype, Nat.card_eq_fintype_card]
  calc ∑ 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)
      ≤ ∑ _𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, (1:ℝ) := by
        refine Finset.sum_le_sum fun 𝔭 _ ↦ Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr
          (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact 𝔭.2.2.2)
    _ = (Fintype.card {𝔭:Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}:ℝ) := by simp
end Chebotarev
end

-- Frobenius
noncomputable section
open NumberField
open scoped Pointwise
namespace Chebotarev
variable (K L:Type*) [Field K] [Field L] [Algebra K L]
def UnramifiedIn [IsGalois K L] (𝔭:Ideal (𝓞 K)):Prop :=
  𝔭 ≠ ⊥ ∧
    ∀ (𝔓:Ideal (𝓞 L)) (_:𝔓.IsMaximal),
      𝔓.LiesOver 𝔭 → Algebra.IsUnramifiedAt (𝓞 K) 𝔓
theorem ne_bot_ramificationIdx_one
    {𝔓:Ideal (𝓞 L)}
    (hunr:Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1):𝔓 ≠ ⊥ := by
  rintro rfl
  simp only [Ideal.under_bot, Ideal.ramificationIdx'_bot, zero_ne_one] at hunr
theorem UnramifiedIn.ne_bot [IsGalois K L]
    {𝔭:Ideal (𝓞 K)} (hunr:UnramifiedIn K L 𝔭):𝔭 ≠ ⊥ :=
  hunr.1
theorem ex_prime_liesOver
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hnz:𝔭 ≠ ⊥) :
    ∃ 𝔓:Ideal (𝓞 L), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥ := by
  obtain ⟨𝔓, hp, hcomap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 L) 𝔭 (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
      exact bot_le)
  have:𝔓.LiesOver 𝔭 := ⟨hcomap.symm⟩
  exact ⟨𝔓, hp, ⟨hcomap.symm⟩, Ideal.ne_bot_of_liesOver_of_ne_bot hnz 𝔓⟩
variable [NumberField K] [NumberField L]
theorem UnramifiedIn.ramificationIdx_eq_one [IsGalois K L]
    {𝔭:Ideal (𝓞 K)} (hunr:UnramifiedIn K L 𝔭) (𝔓:Ideal (𝓞 L)) [𝔓.IsPrime]
    (hP:𝔓.LiesOver 𝔭):Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1 := by
  have := hP
  have h𝔓:𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓
  have hpbot:𝔓.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) h𝔓
  have:Algebra.IsUnramifiedAt (𝓞 K) 𝔓 := hunr.2 𝔓 (‹𝔓.IsPrime›.isMaximal h𝔓) hP
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 hpbot]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
theorem UnramifiedIn.finite_quotient [IsGalois K L]
    {𝔭:Ideal (𝓞 K)} (hunr:UnramifiedIn K L 𝔭) (𝔓:Ideal (𝓞 L)) [𝔓.IsPrime]
    (hP:𝔓.LiesOver 𝔭):Finite (𝓞 L ⧸ 𝔓) :=
  Ideal.finiteQuotientOfFreeOfNeBot 𝔓
    (ne_bot_ramificationIdx_one K L (UnramifiedIn.ramificationIdx_eq_one K L hunr 𝔓 hP))
theorem inertiaGroup_trivial_unram [IsGalois K L]
    (𝔓:Ideal (𝓞 L)) [𝔓.IsPrime]
    (hunr:Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1) :
    Ideal.inertia Gal(L/K) 𝔓 = ⊥ := by
  have hPbot:𝔓 ≠ ⊥ := ne_bot_ramificationIdx_one K L hunr
  have hpbot:𝔓.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPbot
  have:𝔓.IsMaximal := ‹𝔓.IsPrime›.isMaximal hPbot
  have : (𝔓.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓.under (𝓞 K)).IsPrime).isMaximal hpbot
  have:Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  have:Algebra.IsSeparable (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) := by
    let:Field (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Ideal.Quotient.field _
    let:Field (𝓞 L ⧸ 𝔓) := Ideal.Quotient.field _
    exact IsGalois.to_isSeparable
  have:Finite (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Ideal.finiteQuotientOfFreeOfNeBot _ hpbot
  have hcard :
      Nat.card (Ideal.inertia Gal(L/K) 𝔓) =
        Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) (𝔓.under (𝓞 K)) 𝔓,
      Ideal.ramificationIdxIn_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 Gal(L/K),
      ← Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 hpbot]
  rw [Subgroup.eq_bot_iff_card, hcard, hunr]
private instance faithfulSMul_galois [IsGalois K L]:FaithfulSMul Gal(L/K) (𝓞 L) :=
  IsGaloisGroup.faithful (𝓞 K)
theorem eq_arithFrobAt_ArithFrobAt [IsGalois K L]
    (𝔓:Ideal (𝓞 L)) [𝔓.IsPrime] [Finite (𝓞 L ⧸ 𝔓)]
    [Algebra.IsUnramifiedAt (𝓞 K) 𝔓]
    (σ:Gal(L/K)) (hσ:IsArithFrobAt (𝓞 K) σ 𝔓) :
    σ = arithFrobAt (𝓞 K) Gal(L/K) 𝔓 :=
  MulSemiringAction.toAlgHom_injective (𝓞 K) (𝓞 L) <|
    AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) 𝔓.primeCompl_le_nonZeroDivisors
theorem isConj_ArithFrobAt [IsGalois K L]
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭)
    (σ σ':Gal(L/K)) (𝔓 𝔓':Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓'.IsPrime]
    (hσ:IsArithFrobAt (𝓞 K) σ 𝔓) (hσ':IsArithFrobAt (𝓞 K) σ' 𝔓')
    (hP:𝔓.LiesOver 𝔭) (hP':𝔓'.LiesOver 𝔭) :
    IsConj σ σ' := by
  have := hP
  have := hP'
  have:Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hP
  have:Finite (𝓞 L ⧸ 𝔓') := UnramifiedIn.finite_quotient K L hunr 𝔓' hP'
  have:Algebra.IsUnramifiedAt (𝓞 K) 𝔓 :=
    hunr.2 𝔓 (‹𝔓.IsPrime›.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓)) hP
  have:Algebra.IsUnramifiedAt (𝓞 K) 𝔓' :=
    hunr.2 𝔓'
      (‹𝔓'.IsPrime›.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓')) hP'
  rw [eq_arithFrobAt_ArithFrobAt K L 𝔓 σ hσ,
    eq_arithFrobAt_ArithFrobAt K L 𝔓' σ' hσ']
  exact isConj_arithFrobAt (𝓞 K) Gal(L/K) 𝔓 𝔓' (hP.over.symm.trans hP'.over)
theorem ex_frobClass [IsGalois K L]
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭) :
    ∃ C:ConjClasses Gal(L/K),
      ∀ (σ:Gal(L/K)) (𝔓:Ideal (𝓞 L)) [𝔓.IsPrime]
        (_:IsArithFrobAt (𝓞 K) σ 𝔓) (_:𝔓.LiesOver 𝔭),
        C = ConjClasses.mk σ := by
  obtain ⟨𝔓₀, hp₀, hlo₀, _⟩ :=
    ex_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  have := hp₀
  have:Finite (𝓞 L ⧸ 𝔓₀) := UnramifiedIn.finite_quotient K L hunr 𝔓₀ hlo₀
  refine ⟨ConjClasses.mk (arithFrobAt (𝓞 K) Gal(L/K) 𝔓₀), fun σ 𝔓 _ hσ hP ↦ ?_⟩
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr <|
    isConj_ArithFrobAt K L 𝔭 hunr (arithFrobAt (𝓞 K) Gal(L/K) 𝔓₀) σ 𝔓₀ 𝔓
      (hσ := IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓₀) (hσ' := hσ)
      (hP := hlo₀) (hP' := hP)
def frobClass [IsGalois K L] (𝔭:Ideal (𝓞 K)):ConjClasses Gal(L/K) :=
  open Classical in
  if h:𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 then
    have := h.1
    (ex_frobClass K L 𝔭 h.2).choose
  else
    ConjClasses.mk 1
theorem frobClass_mk_ArithFrobAt [IsGalois K L]
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭)
    (σ:Gal(L/K)) (𝔓:Ideal (𝓞 L)) [𝔓.IsPrime] (hσ:IsArithFrobAt (𝓞 K) σ 𝔓)
    (hP:𝔓.LiesOver 𝔭) :
    frobClass K L 𝔭 = ConjClasses.mk σ := by
  rw [frobClass, dif_pos ⟨‹𝔭.IsPrime›, hunr⟩]
  exact (ex_frobClass K L 𝔭 hunr).choose_spec σ 𝔓 hσ hP
theorem orderOf_finrank_ArithFrobAt
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (σ:Gal(L/K)) (𝔓:Ideal (𝓞 L)) [𝔓.IsPrime]
    (h:Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1)
    (hσ:IsArithFrobAt (𝓞 K) σ 𝔓) :
    orderOf σ = Module.finrank (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) := by
  have hPbot:𝔓 ≠ ⊥ := ne_bot_ramificationIdx_one K L h
  have hpbot:𝔓.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPbot
  have:𝔓.IsMaximal := ‹𝔓.IsPrime›.isMaximal hPbot
  have : (𝔓.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓.under (𝓞 K)).IsPrime).isMaximal hpbot
  have:Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  have:Algebra.IsUnramifiedAt (𝓞 K) 𝔓 :=
    Ideal.ramificationIdx_eq_one_iff.mp
      ((Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 hpbot).symm.trans h)
  rw [eq_arithFrobAt_ArithFrobAt K L 𝔓 σ hσ]
  let:Field (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Ideal.Quotient.field _
  let:Field (𝓞 L ⧸ 𝔓) := Ideal.Quotient.field _
  have:Finite (𝓞 K ⧸ 𝔓.under (𝓞 K)) :=
    Ideal.finiteQuotientOfFreeOfNeBot (𝔓.under (𝓞 K)) hpbot
  have:Algebra.IsSeparable (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) :=
    IsGalois.to_isSeparable
  have:Algebra.IsAlgebraic (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) :=
    Algebra.IsAlgebraic.of_finite _ _
  let:Fintype (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Fintype.ofFinite _
  set g₀:MulAction.stabilizer Gal(L/K) 𝔓 :=
    ⟨arithFrobAt (𝓞 K) Gal(L/K) 𝔓,
      IsArithFrobAt.arithFrobAt_mem_stabilizer (𝓞 K) Gal(L/K) 𝔓⟩ with hg₀
  have hres :
      Ideal.Quotient.stabilizerHom 𝔓 (𝔓.under (𝓞 K)) Gal(L/K) g₀ =
        FiniteField.frobeniusAlgEquivOfAlgebraic
          (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) := by
    ext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hg₀, Ideal.Quotient.stabilizerHom_apply,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ← Nat.card_eq_fintype_card]
    exact (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓).mk_apply b
  have hinj :
      Function.Injective (Ideal.Quotient.stabilizerHom 𝔓 (𝔓.under (𝓞 K)) Gal(L/K)) := by
    rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom]
    show (Ideal.inertia Gal(L/K) 𝔓).subgroupOf (MulAction.stabilizer Gal(L/K) 𝔓) = ⊥
    rw [inertiaGroup_trivial_unram K L 𝔓 h, Subgroup.bot_subgroupOf]
  calc
    orderOf (arithFrobAt (𝓞 K) Gal(L/K) 𝔓) = orderOf g₀ := by
      rw [hg₀, Subgroup.orderOf_mk]
    _ = orderOf (Ideal.Quotient.stabilizerHom 𝔓 (𝔓.under (𝓞 K)) Gal(L/K) g₀) :=
        (orderOf_injective _ hinj g₀).symm
    _ = orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic
          (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓)) := by rw [hres]
    _ = Module.finrank (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) :=
        FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic _ _
theorem ct_primesAbove_mul_finrank_eq
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭)
    (𝔓₀:Ideal (𝓞 L)) [𝔓₀.IsPrime] (hlo:𝔓₀.LiesOver 𝔭) :
    Nat.card {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥}
        * Module.finrank (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) (𝓞 L ⧸ 𝔓₀) =
      Nat.card Gal(L/K) := by
  have hpbot:𝔭 ≠ ⊥ := UnramifiedIn.ne_bot K L hunr
  have he:Ideal.ramificationIdx' (𝔓₀.under (𝓞 K)) 𝔓₀ = 1 :=
    UnramifiedIn.ramificationIdx_eq_one K L hunr 𝔓₀ hlo
  have hP0bot:𝔓₀ ≠ ⊥ := ne_bot_ramificationIdx_one K L he
  have hunder:𝔓₀.under (𝓞 K) = 𝔭 := hlo.over.symm
  have hp_under_bot:𝔓₀.under (𝓞 K) ≠ ⊥ := hunder ▸ hpbot
  have:𝔓₀.IsMaximal := ‹𝔓₀.IsPrime›.isMaximal hP0bot
  have : (𝔓₀.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓₀.under (𝓞 K)).IsPrime).isMaximal hp_under_bot
  have:Finite (𝓞 L ⧸ 𝔓₀) := UnramifiedIn.finite_quotient K L hunr 𝔓₀ hlo
  have:Algebra.IsSeparable (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) (𝓞 L ⧸ 𝔓₀) := by
    let:Field (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) := Ideal.Quotient.field _
    let:Field (𝓞 L ⧸ 𝔓₀) := Ideal.Quotient.field _
    exact IsGalois.to_isSeparable
  have:Finite (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hp_under_bot
  have H :=
    Ideal.ncard_primesOver_mul_card_inertia_mul_finrank
      (G := Gal(L/K)) (𝔓₀.under (𝓞 K)) 𝔓₀
  rw [inertiaGroup_trivial_unram K L 𝔓₀ he, Subgroup.card_bot, mul_one,
      ← Ideal.inertiaDeg'_eq_inertiaDeg (𝔓₀.under (𝓞 K)) 𝔓₀,
      Ideal.inertiaDeg'_algebraMap (𝔓₀.under (𝓞 K)) 𝔓₀] at H
  have hset : (𝔓₀.under (𝓞 K)).primesOver (𝓞 L)
      = {𝔓:Ideal (𝓞 L) | 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} := by
    ext 𝔓
    refine ⟨fun ⟨hp, hlo'⟩ ↦ ?_, fun ⟨hp, hlo', _⟩ ↦ ?_⟩
    · have := hlo'
      exact ⟨hp, hunder ▸ hlo', Ideal.ne_bot_of_liesOver_of_ne_bot hp_under_bot 𝔓⟩
    · exact ⟨hp, hunder ▸ hlo'⟩
  rwa [hset, ← Nat.card_coe_set_eq] at H
theorem finrank_res_orderOf
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (σ:Gal(L/K)) (C:ConjClasses Gal(L/K)) (hσ:ConjClasses.mk σ = C)
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭)
    (hCfrob:frobClass K L 𝔭 = C)
    (𝔓:Ideal (𝓞 L)) [𝔓.IsPrime] (hlo:𝔓.LiesOver 𝔭) :
    Module.finrank (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) = orderOf σ := by
  have hra := UnramifiedIn.ramificationIdx_eq_one K L hunr 𝔓 hlo
  have:Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hlo
  obtain ⟨c, hc⟩ : IsConj (arithFrobAt (𝓞 K) Gal(L/K) 𝔓) σ := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj,
      ← frobClass_mk_ArithFrobAt K L 𝔭 hunr _ 𝔓
        (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) hlo, hCfrob, hσ]
  rw [← hc.orderOf_eq, orderOf_finrank_ArithFrobAt K L _ 𝔓 hra
    (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓)]
theorem ct_primesAbove_mul_orderOf_eq
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (σ:Gal(L/K)) (C:ConjClasses Gal(L/K)) (_hσ:ConjClasses.mk σ = C)
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭)
    (_hCfrob:frobClass K L 𝔭 = C) :
    Nat.card {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥}
        * orderOf σ =
      Nat.card Gal(L/K) := by
  obtain ⟨𝔓₀, hp₀, hlo₀, _⟩ :=
    ex_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  rw [← finrank_res_orderOf K L σ C _hσ 𝔭 hunr _hCfrob 𝔓₀ hlo₀]
  exact ct_primesAbove_mul_finrank_eq K L 𝔭 hunr 𝔓₀ hlo₀
theorem fin_ramIn [IsGalois K L] :
    {𝔭:Ideal (𝓞 K) |
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭}.Finite := by
  let:Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) :=
    FractionRing.liftAlgebra (𝓞 K) (FractionRing (𝓞 L))
  have:IsScalarTower (𝓞 K) (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) :=
    FractionRing.isScalarTower_liftAlgebra (𝓞 K) (FractionRing (𝓞 L))
  have hbot:differentIdeal (𝓞 K) (𝓞 L) ≠ 0 := by
    rw [Ideal.zero_eq_bot]
    exact differentIdeal_ne_bot
  apply Set.Finite.subset
    ((Ideal.finite_factors hbot).image (fun v ↦ (v.asIdeal).under (𝓞 K)))
  rintro 𝔭 ⟨-, h𝔭bot, hnunr⟩
  simp only [UnramifiedIn, not_and, not_forall] at hnunr
  obtain ⟨𝔓, h𝔓max, h𝔓lo, h𝔓nu⟩ := hnunr h𝔭bot
  have := h𝔓max.isPrime
  have := h𝔓lo
  have h𝔓bot:𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭bot 𝔓
  have hdvd:𝔓 ∣ differentIdeal (𝓞 K) (𝓞 L) := by
    by_contra h
    exact h𝔓nu (not_dvd_differentIdeal_iff.mp h)
  exact ⟨⟨𝔓, h𝔓max.isPrime, h𝔓bot⟩, hdvd, h𝔓lo.over.symm⟩
section BadPrimesFinite
variable (m:ℕ)
omit [NumberField K] in
theorem ex_prime_dvd_natCast_mem
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (n:ℕ) (hn1 : 1 < n) (hmem : (n:𝓞 K) ∈ 𝔭) :
    ∃ r:ℕ, r.Prime ∧ r ∣ n ∧ (r:𝓞 K) ∈ 𝔭 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨r, hr, k, rfl⟩ := Nat.exists_prime_and_dvd (by lia:n ≠ 1)
    have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk => by
      subst k
      simp only [mul_zero, Nat.not_lt_zero] at hn1
    have hcast : ((r * k:ℕ):𝓞 K) = (r:𝓞 K) * (k:𝓞 K) := by
      push_cast
      ring
    rw [hcast] at hmem
    rcases ‹𝔭.IsPrime›.mem_or_mem hmem with hrm | hkm
    · exact ⟨r, hr, ⟨k, rfl⟩, hrm⟩
    · by_cases hk1:k = 1
      · subst hk1
        simp only [Nat.cast_one] at hkm
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hkm isUnit_one) ‹𝔭.IsPrime›.ne_top
      · have hklt:k < r * k := (Nat.lt_mul_iff_one_lt_left hkpos).mpr hr.one_lt
        obtain ⟨s, hs, hsdvd, hsm⟩ := ih k hklt (by lia) hkm
        exact ⟨s, hs, hsdvd.trans ⟨r, by ring⟩, hsm⟩
theorem ex_primeFactor_natCast_mem_not_coprime
    [NeZero m] (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭:𝔭 ≠ ⊥)
    (hncop : ¬ (Ideal.absNorm 𝔭).Coprime m) :
    ∃ p ∈ m.primeFactors, (p:𝓞 K) ∈ 𝔭 := by
  have hN0:Ideal.absNorm 𝔭 ≠ 0 :=
    fun h ↦ h𝔭 (Ideal.absNorm_eq_zero_iff.mp h)
  have hN1':Ideal.absNorm 𝔭 ≠ 1 :=
    fun h ↦ ‹𝔭.IsPrime›.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  obtain ⟨r, hr, hrdvd, hrm⟩ :=
    ex_prime_dvd_natCast_mem K 𝔭 _ (by lia) (Ideal.absNorm_mem 𝔭)
  have hNdvd:Ideal.absNorm 𝔭 ∣ r ^ Module.finrank ℤ (𝓞 K) := by
    have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hrm)
    rw [Ideal.absNorm_span_singleton,
      show ((r:ℕ):𝓞 K) = algebraMap ℤ (𝓞 K) (r:ℤ) by
        push_cast
        rfl,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hd
    exact hd
  obtain ⟨p, hp, hpdvd⟩ :=
    Nat.exists_prime_and_dvd (hncop:Nat.gcd (Ideal.absNorm 𝔭) m ≠ 1)
  have hpr:p ∣ r ^ Module.finrank ℤ (𝓞 K) :=
    (hpdvd.trans (Nat.gcd_dvd_left _ _)).trans hNdvd
  have hpeqr:p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpr)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (Nat.gcd_dvd_right _ _), NeZero.ne m⟩,
    hpeqr ▸ hrm⟩
theorem fin_primes_natCast_mem (p:ℕ) (hp:p ≠ 0) :
    {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (p:𝓞 K) ∈ 𝔭}.Finite := by
  classical
  have hspan : (Ideal.span {(p:𝓞 K)}) ≠ 0 := by
    simp only [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp
  have hfin := Ideal.finite_factors (R := 𝓞 K) hspan
  apply Set.Finite.ofFinset (hfin.toFinset.image (·.asIdeal))
  intro 𝔭
  simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact
      ⟨v.isPrime, v.ne_bot, (Ideal.dvd_iff_le.mp hv) (Ideal.mem_span_singleton_self _)⟩
  · rintro ⟨hprime, hne, hmem⟩
    exact
      ⟨⟨𝔭, hprime, hne⟩,
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem), rfl⟩
theorem fin_badPrimes [NeZero m] :
    {𝔭:Ideal (𝓞 K) |
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ (Ideal.absNorm 𝔭).Coprime m}.Finite := by
  classical
  refine Set.Finite.subset
    (Set.Finite.biUnion (s := (↑m.primeFactors:Set ℕ)) (Set.toFinite _) fun p _ ↦
      fin_primes_natCast_mem K p ?_)
    ?_
  · exact Nat.pos_of_mem_primeFactors (by assumption) |>.ne'
  · rintro 𝔭 ⟨hprime, hne, hncop⟩
    have := hprime
    obtain ⟨p, hp, hpmem⟩ := ex_primeFactor_natCast_mem_not_coprime K m 𝔭 hne hncop
    exact Set.mem_biUnion hp ⟨hprime, hne, hpmem⟩
end BadPrimesFinite
end Chebotarev
end

-- ForMathlib.CharacterOrthogonality
noncomputable section
private theorem sum_z_mulLeft_mul_const_aux {H:Type*} [Group H] [Fintype H] {M₀:Type*}
    [Semiring M₀] [IsRightCancelMulZero M₀] (f:H → M₀) (h₀:H) {c:M₀} (hc:c ≠ 1)
    (hf : ∀ h, f (h₀ * h) = c * f h) : ∑ h:H, f h = 0 := by
  refine eq_zero_of_mul_eq_self_left hc ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective (h₀ * ·) (Group.mulLeft_bijective h₀) _ _ fun h ↦ (hf h).symm
theorem sum_char_apply_z_ne_one {G:Type*} [CommGroup G] [Finite G] {R:Type*} [Field R]
    [HasEnoughRootsOfUnity R (Monoid.exponent G)] [Fintype (G →* Rˣ)] {g:G} (hg:g ≠ 1) :
    ∑ χ:G →* Rˣ, ((χ g:Rˣ):R) = 0 := by
  obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G R hg
  exact sum_z_mulLeft_mul_const_aux _ χ₀ (fun h ↦ hχ₀ (Units.ext h))
    fun χ ↦ by rw [MonoidHom.mul_apply, Units.val_mul]
theorem sum_char_self_z_ne_one {G:Type*} [CommGroup G] [Fintype G] {R:Type*} [Field R]
    {χ:G →* Rˣ} (hχ:χ ≠ 1) : ∑ g:G, ((χ g:Rˣ):R) = 0 := by
  obtain ⟨g₀, hg₀⟩ := DFunLike.ne_iff.mp hχ
  rw [MonoidHom.one_apply] at hg₀
  exact sum_z_mulLeft_mul_const_aux _ g₀ (fun h ↦ hg₀ (Units.ext h))
    fun g ↦ by rw [map_mul, Units.val_mul]
theorem ct_mul_sum_sum_char_mul_z {G:Type*} [CommGroup G] [Fintype G] {R:Type*}
    [Field R] [HasEnoughRootsOfUnity R (Monoid.exponent G)] [Fintype (G →* Rˣ)] (f:G → R)
    (hf : ∀ χ:G →* Rˣ, χ ≠ 1 → ∑ s:G, ((χ s:Rˣ):R) * f s = 0) (u:G) :
    (Fintype.card (G →* Rˣ):R) * f u = ∑ s:G, f s := by
  classical
  have horth : ∀ s:G, (∑ χ:G →* Rˣ, ((χ (u⁻¹ * s):Rˣ):R))
      = if s = u then (Fintype.card (G →* Rˣ):R) else 0 := by
    intro s
    by_cases hs:s = u
    · subst hs; simp
    · rw [if_neg hs]
      exact sum_char_apply_z_ne_one fun h ↦ hs (inv_mul_eq_one.mp h).symm
  calc (Fintype.card (G →* Rˣ):R) * f u
      = ∑ s:G, (if s = u then (Fintype.card (G →* Rˣ):R) else 0) * f s := by
        simp
    _ = ∑ s:G, (∑ χ:G →* Rˣ, ((χ (u⁻¹ * s):Rˣ):R)) * f s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [horth s]
    _ = ∑ s:G, ∑ χ:G →* Rˣ, ((χ (u⁻¹ * s):Rˣ):R) * f s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_mul]
    _ = ∑ χ:G →* Rˣ, ∑ s:G, ((χ (u⁻¹ * s):Rˣ):R) * f s := Finset.sum_comm
    _ = ∑ χ:G →* Rˣ, ((χ u⁻¹:Rˣ):R) * ∑ s:G, ((χ s:Rˣ):R) * f s := by
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_mul, Units.val_mul, mul_assoc]
    _ = ∑ s:G, f s := by
        rw [Finset.sum_eq_single_of_mem (1:G →* Rˣ) (Finset.mem_univ _)
          fun χ _ hχ ↦ by rw [hf χ hχ, mul_zero]]
        simp
theorem eq_sum_char_mul_z {G:Type*} [CommGroup G] [Fintype G] {R:Type*} [Field R]
    [CharZero R] [HasEnoughRootsOfUnity R (Monoid.exponent G)]
    (f:G → R) (hf : ∀ χ:G →* Rˣ, χ ≠ 1 → ∑ s:G, ((χ s:Rˣ):R) * f s = 0) (u u':G) :
    f u = f u' := by
  have:Fintype (G →* Rˣ) := Fintype.ofFinite _
  have hcard0 : (Fintype.card (G →* Rˣ):R) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_left_cancel₀ hcard0
    ((ct_mul_sum_sum_char_mul_z f hf u).trans
      (ct_mul_sum_sum_char_mul_z f hf u').symm)
end

-- ForMathlib.LatticePointCount
section
open Submodule Pointwise MeasureTheory Set BoxIntegral.unitPartition
open scoped NNReal
namespace Chebotarev
section Sublemmas
variable {ι:Type*} [Fintype ι]
private lemma ceil_natCast_mul_ceil_natCast_mul_add (n:ℕ) {a b r:ℝ} (h:a ≤ b + r) :
    (⌈(n:ℝ) * a⌉ : ℤ) ≤ ⌈(n:ℝ) * b⌉ + ⌈(n:ℝ) * r⌉ :=
  calc (⌈(n:ℝ) * a⌉ : ℤ)
      ≤ ⌈(n:ℝ) * b + (n:ℝ) * r⌉ :=
        Int.ceil_le_ceil (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    _ ≤ ⌈(n:ℝ) * b⌉ + ⌈(n:ℝ) * r⌉ := Int.ceil_add_le _ _
theorem setFinite_index_image_Bounded (n:ℕ) {T:Set (ι → ℝ)}
    (hbdd:Bornology.IsBounded T) : (index n '' T).Finite := by
  classical
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0:ι → ℝ)
  set F:Finset (ι → ℤ) :=
    Fintype.piFinset fun _:ι ↦ Finset.Icc (⌈-((n:ℝ) * R)⌉ - 1) (⌈(n:ℝ) * R⌉ - 1) with hF
  refine Set.Finite.subset (Finset.finite_toSet F) ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [hF, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, index_apply]
  intro i
  have hxi : |x i| ≤ R := by
    have hd:dist (x i) ((0:ι → ℝ) i) ≤ dist x 0 := dist_le_pi_dist x 0 i
    rw [Real.dist_eq, Pi.zero_apply, sub_zero] at hd
    exact hd.trans (by simpa [Real.dist_eq] using hR hx)
  rcases abs_le.mp hxi with ⟨hlo, hhi⟩
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  exact ⟨sub_le_sub_right (Int.ceil_le_ceil (by nlinarith)) 1,
    sub_le_sub_right (Int.ceil_le_ceil (by nlinarith)) 1⟩
theorem nct_index_image_diam_le (n:ℕ) [NeZero n] {T:Set (ι → ℝ)} {r:ℝ}
    (hr : 0 ≤ r) (hdiam:Metric.diam T ≤ r) (hbdd:Bornology.IsBounded T) :
    (index n '' T).ncard ≤ (2 * ⌈(n:ℝ) * r⌉₊ + 1) ^ Fintype.card ι := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [image_empty, ncard_empty, zero_le]
  set K:ℕ := ⌈(n:ℝ) * r⌉₊ with hK
  set c:ι → ℤ := index n x₀ with hc
  set F:Finset (ι → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (c i - K) (c i + K) with hF
  have hsub:index n '' T ⊆ ↑F := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [hF, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hdx : |x i - x₀ i| ≤ r := by
      have h1:dist (x i) (x₀ i) ≤ dist x x₀ := dist_le_pi_dist x x₀ i
      rw [Real.dist_eq] at h1
      exact h1.trans ((Metric.dist_le_diam_of_mem hbdd hx hx₀).trans hdiam)
    rcases abs_le.mp hdx with ⟨hlo, hhi⟩
    have hKeq : (K:ℤ) = ⌈(n:ℝ) * r⌉ := hK ▸ Int.natCast_ceil_eq_ceil (by positivity)
    have hub :=
      ceil_natCast_mul_ceil_natCast_mul_add n (a := x i) (b := x₀ i) (r := r) (by linarith)
    have hlb :=
      ceil_natCast_mul_ceil_natCast_mul_add n (a := x₀ i) (b := x i) (r := r) (by linarith)
    simp only [index_apply, hc]
    constructor <;> lia
  refine (Set.ncard_le_ncard hsub F.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset, hF, Fintype.card_piFinset]
  have hcard : ∀ i, (Finset.Icc (c i - K) (c i + K)).card = 2 * K + 1 := by
    intro i
    rw [Int.card_Icc]
    lia
  rw [Finset.prod_congr rfl fun i _ ↦ hcard i, Finset.prod_const, Finset.card_univ]
omit [Fintype ι] in
private lemma index_mem_image_frontier_box_meet_not_subset {n:ℕ} [NeZero n]
    {s:Set (ι → ℝ)} {ν:ι → ℤ} (hmeet : ((box n ν:Set (ι → ℝ)) ∩ s).Nonempty)
    (hnsub : ¬ (box n ν:Set (ι → ℝ)) ⊆ s):ν ∈ index n '' frontier s := by
  have hconn:IsPreconnected (box n ν:Set (ι → ℝ)) := by
    rw [BoxIntegral.Box.coe_eq_pi]
    exact (convex_pi fun _ _ ↦ convex_Ioc _ _).isPreconnected
  obtain ⟨xc, hxcb, hxcs⟩ : ((box n ν:Set (ι → ℝ)) ∩ sᶜ).Nonempty := by
    rw [Set.not_subset] at hnsub
    exact hnsub.imp fun _ ⟨hx, hxs⟩ ↦ ⟨hx, hxs⟩
  by_contra hcon
  have hcon' : (box n ν:Set (ι → ℝ)) ∩ frontier s = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxb, hxf⟩
    exact hcon ⟨x, hxf, mem_box_iff_index.mp hxb⟩
  have hsplit : (box n ν:Set (ι → ℝ)) ⊆ interior s ∪ (closure s)ᶜ := by
    intro x hx
    by_contra hxc
    rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hxc
    exact (Set.eq_empty_iff_forall_notMem.mp hcon' x) ⟨hx, hxc.2, hxc.1⟩
  rcases hconn.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.mpr (interior_subset.trans subset_closure)) hsplit
    with hsub | hsub
  · exact hxcs (interior_subset (hsub hxcb))
  · obtain ⟨x, hxb, hxs⟩ := hmeet
    exact (hsub hxb) (subset_closure hxs)
private lemma measureReal_biUnion_box (n:ℕ) [NeZero n] (t:Finset (ι → ℤ)) :
    volume.real (⋃ ν ∈ t, (box n ν:Set (ι → ℝ))) = t.card / (n:ℝ) ^ Fintype.card ι := by
  have hvol_box : ∀ ν:ι → ℤ,
      volume.real (box n ν:Set (ι → ℝ)) = 1 / (n:ℝ) ^ Fintype.card ι := by
    intro ν
    rw [measureReal_def, volume_box]
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  rw [measureReal_biUnion_finset (fun ν _ ν' _ h ↦ disjoint.mp h)
    (fun ν _ ↦ (box n ν).measurableSet_coe) (fun ν _ ↦ (box n ν).isBounded.measure_lt_top.ne)]
  simp_rw [hvol_box]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring
theorem abs_ct_inter_sub_volume_mul_pow_le {s:Set (ι → ℝ)}
    (hbdd:Bornology.IsBounded s) (hmeas:MeasurableSet s) {n:ℕ} (hn : 1 ≤ n) :
    |(Nat.card ↑(s ∩ (n:ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))):ℝ)
        - volume.real s * (n:ℝ) ^ Fintype.card ι|
      ≤ (index n '' frontier s).ncard := by
  classical
  have hne:NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne.out
  have hvs:volume s ≠ ⊤ := hbdd.measure_lt_top.ne
  set Inside:Set (ι → ℤ) := {ν | (box n ν:Set (ι → ℝ)) ⊆ s}
  set Meet:Set (ι → ℤ) := {ν | ((box n ν:Set (ι → ℝ)) ∩ s).Nonempty}
  set Bd:Set (ι → ℤ) := index n '' frontier s
  have hInsideFin:Inside.Finite := setFinite_index n hmeas.nullMeasurableSet hvs
  have hBdFin:Bd.Finite :=
    setFinite_index_image_Bounded n (hbdd.closure.subset frontier_subset_closure)
  have hMeetSub:Meet ⊆ index n '' s := by
    rintro ν ⟨x, hxb, hxs⟩
    exact ⟨x, hxs, mem_box_iff_index.mp hxb⟩
  have hMeetFin:Meet.Finite :=
    (setFinite_index_image_Bounded n hbdd).subset hMeetSub
  set Tag:Set (ι → ℤ) := {ν | tag n ν ∈ s} with hTag
  have himg:index n '' (s ∩ (n:ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) = Tag := by
    ext ν
    simp only [hTag, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hxs, hxL⟩, rfl⟩
      rwa [tag_index_eq_self_of_mem_smul_span n hxL]
    · intro hν
      exact ⟨tag n ν, ⟨hν, tag_mem_smul_span n ν⟩, index_tag n ν⟩
  have hNeq:Nat.card ↑(s ∩ (n:ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) = Tag.ncard := by
    rw [Nat.card_coe_set_eq, ← himg]
    refine (Set.InjOn.ncard_image ?_).symm
    intro x hx y hy h
    exact eq_of_mem_smul_span_of_index_eq_index n hx.2 hy.2 h
  have hIT:Inside ⊆ Tag := fun ν hν ↦ hν (tag_mem n ν)
  have hTM:Tag ⊆ Meet := fun ν hν ↦ ⟨tag n ν, tag_mem n ν, hν⟩
  have hMIB:Meet ⊆ Inside ∪ Bd := by
    intro ν hν
    by_cases hsub : (box n ν:Set (ι → ℝ)) ⊆ s
    · exact Or.inl hsub
    · exact Or.inr (index_mem_image_frontier_box_meet_not_subset hν hsub)
  have hcard_IT:Inside.ncard ≤ Tag.ncard :=
    Set.ncard_le_ncard hIT (hMeetFin.subset hTM)
  have hcard_TM:Tag.ncard ≤ Meet.ncard := Set.ncard_le_ncard hTM hMeetFin
  have hcard_MIB:Meet.ncard ≤ Inside.ncard + Bd.ncard :=
    (Set.ncard_le_ncard hMIB (hInsideFin.union hBdFin)).trans (Set.ncard_union_le _ _)
  set V:ℝ := volume.real s * (n:ℝ) ^ Fintype.card ι with hV
  have hnpow : (0:ℝ) < (n:ℝ) ^ Fintype.card ι := by positivity
  have hcardI : (hInsideFin.toFinset).card = Inside.ncard :=
    (Set.ncard_eq_toFinset_card _ hInsideFin).symm
  have hcardM : (hMeetFin.toFinset).card = Meet.ncard :=
    (Set.ncard_eq_toFinset_card _ hMeetFin).symm
  have hvol_lower : (Inside.ncard:ℝ) ≤ V := by
    have hsub : (⋃ ν ∈ hInsideFin.toFinset, (box n ν:Set (ι → ℝ))) ⊆ s :=
      Set.iUnion₂_subset fun ν hν ↦ hInsideFin.mem_toFinset.mp hν
    have hle := measureReal_mono hsub hvs
    rw [measureReal_biUnion_box n hInsideFin.toFinset, hcardI, div_le_iff₀ hnpow] at hle
    rw [hV]
    linarith
  have hvol_upper:V ≤ (Meet.ncard:ℝ) := by
    have hsub:s ⊆ ⋃ ν ∈ hMeetFin.toFinset, (box n ν:Set (ι → ℝ)) := by
      intro x hxs
      refine Set.mem_iUnion₂.mpr ⟨index n x, hMeetFin.mem_toFinset.mpr ?_,
        mem_box_iff_index.mpr rfl⟩
      exact ⟨x, mem_box_iff_index.mpr rfl, hxs⟩
    have hfinU:volume (⋃ ν ∈ hMeetFin.toFinset, (box n ν:Set (ι → ℝ))) ≠ ⊤ :=
      (measure_biUnion_finset_le _ _).trans_lt (by
        simp only [volume_box]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by finiteness) |>.ne
    have hle := measureReal_mono hsub hfinU
    rw [measureReal_biUnion_box n hMeetFin.toFinset, hcardM, le_div_iff₀ hnpow] at hle
    rw [hV]
    linarith
  have hITr : (Inside.ncard:ℝ) ≤ (Tag.ncard:ℝ) := by exact_mod_cast hcard_IT
  have hMIBr : (Meet.ncard:ℝ) ≤ (Inside.ncard:ℝ) + (Bd.ncard:ℝ) := by
    exact_mod_cast hcard_MIB
  have hTMr : (Tag.ncard:ℝ) ≤ (Meet.ncard:ℝ) := by exact_mod_cast hcard_TM
  rw [hNeq, abs_le]
  exact ⟨by linarith, by linarith⟩
end Sublemmas
end Chebotarev
end

-- ForMathlib.NormLeOneLipschitz
noncomputable section
namespace Chebotarev
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units dirichletUnitTheorem Set
open scoped NNReal
def clampUnit (ι:Type*) (c:ι → ℝ):ι → ℝ := fun i ↦ (Set.projIcc 0 1 zero_le_one (c i):ℝ)
theorem clampUnit_mem_Icc (ι:Type*) (c:ι → ℝ):clampUnit ι c ∈ Icc (0:ι → ℝ) 1 :=
  ⟨fun i ↦ (Set.projIcc 0 1 zero_le_one (c i)).2.1,
    fun i ↦ (Set.projIcc 0 1 zero_le_one (c i)).2.2⟩
theorem clampUnit_self {ι:Type*} {c:ι → ℝ} (hc:c ∈ Icc (0:ι → ℝ) 1) :
    clampUnit ι c = c :=
  funext fun i ↦ congrArg _ (Set.projIcc_of_mem _ ⟨hc.1 i, hc.2 i⟩)
private theorem lipWith_one_edist_apply_le {α κ:Type*} {β:κ → Type*}
    [PseudoEMetricSpace α] [∀ j, PseudoEMetricSpace (β j)] [Fintype κ] {F:α → ∀ j, β j}
    (h : ∀ c d j, edist (F c j) (F d j) ≤ edist c d):LipschitzWith 1 F :=
  LipschitzWith.of_edist_le fun c d ↦ by
    rw [edist_pi_def]
    exact Finset.sup_le fun j _ ↦ h c d j
theorem lipWith_clampUnit (ι:Type*) [Fintype ι]:LipschitzWith 1 (clampUnit ι) :=
  lipWith_one_edist_apply_le fun c d i ↦ (Subtype.edist_eq _ _).symm.trans_le <|
    (((LipschitzWith.projIcc zero_le_one).edist_le_mul (c i) (d i)).trans_eq
      (one_mul _)).trans (edist_le_pi_edist c d i)
theorem ex_lipWith_comp_clampUnit {ι κ:Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℝ) → κ → ℝ} (hf:ContDiff ℝ 1 f) :
    ∃ M:ℝ≥0, LipschitzWith M (f ∘ clampUnit ι) := by
  have hl := hf.locallyLipschitz.locallyLipschitzOn (s := Icc (0:ι → ℝ) 1)
  obtain ⟨M, hM⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨M, fun c d ↦ (hM (clampUnit_mem_Icc ι c) (clampUnit_mem_Icc ι d)).trans ?_⟩
  gcongr
  simpa using (lipWith_clampUnit ι).edist_le_mul c d
variable (K:Type*) [Field K] [NumberField K]
theorem contDiff_expMapBasis {n:WithTop ℕ∞}:ContDiff ℝ n (⇑(expMapBasis (K := K))) := by
  classical
  rw [show ⇑(expMapBasis (K := K)) = fun x:realSpace K ↦
      Real.exp (x w₀) • fun w:InfinitePlace K ↦
        ∏ i : {w // w ≠ w₀}, w (fundSystem K (equivFinRank.symm i)) ^ x i from
    funext expMapBasis_apply']
  fun_prop (disch := exact fun x ↦ (InfinitePlace.pos_iff.mpr (by simp)).ne')
open scoped Classical in
def faceMapZero (c : {w:InfinitePlace K // w ≠ w₀} → ℝ):realSpace K :=
  expMapBasis fun w ↦ if hw:w = w₀ then 0 else c ⟨w, hw⟩
open scoped Classical in
def faceMapSide (i : {w:InfinitePlace K // w ≠ w₀}) (a:ℝ)
    (c : {w:InfinitePlace K // w ≠ w₀} → ℝ):realSpace K :=
  c i • expMapBasis fun w ↦ if hw:w = w₀ then 0 else if (⟨w, hw⟩ : {w // w ≠ w₀}) = i then a
    else c ⟨w, hw⟩
open scoped Classical in
theorem contDiff_faceMapZero:ContDiff ℝ 1 (faceMapZero K) := by
  refine (contDiff_expMapBasis K).comp (contDiff_pi.mpr fun w ↦ ?_)
  by_cases hw:w = w₀
  · simpa only [dif_pos hw] using contDiff_const
  · simpa only [dif_neg hw] using contDiff_apply ℝ ℝ _
open scoped Classical in
theorem contDiff_faceMapSide (i : {w:InfinitePlace K // w ≠ w₀}) (a:ℝ) :
    ContDiff ℝ 1 (faceMapSide K i a) := by
  refine (contDiff_apply ℝ ℝ i).smul ((contDiff_expMapBasis K).comp (contDiff_pi.mpr fun w ↦ ?_))
  by_cases hw:w = w₀
  · simpa only [dif_pos hw] using contDiff_const
  · simp only [dif_neg hw]
    by_cases hi : (⟨w, hw⟩ : {w // w ≠ w₀}) = i
    · simpa only [if_pos hi] using contDiff_const
    · simpa only [if_neg hi] using contDiff_apply ℝ ℝ _
theorem frontier_image_subset_closure_subset {X Y:Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f:X → Y} (hf:IsOpenMap f) (hfi:Function.Injective f) {s:Set X}
    {p:Y} (hcl:closure (f '' s) ⊆ f '' closure s ∪ {p}) :
    frontier (f '' s) ⊆ f '' (closure s \ interior s) ∪ {p} := by
  refine (Set.sdiff_subset_sdiff hcl (hf.image_interior_subset s)).trans ?_
  rw [Set.union_sdiff_distrib, ← Set.image_sdiff hfi]
  exact Set.union_subset_union_right _ Set.sdiff_subset
theorem frontier_image_paramSet_subset :
    frontier (expMapBasis '' paramSet K) ⊆
      expMapBasis '' (closure (paramSet K) \ interior (paramSet K)) ∪ {0} :=
  frontier_image_subset_closure_subset
    (fun _ hU ↦ expMapBasis.isOpen_image_of_subset_source hU (by simp [expMapBasis_source]))
    (injective_expMapBasis K)
    (compactSet_eq_union K ▸ (isCompact_compactSet K).isClosed.closure_subset_iff.mpr
      ((Set.image_mono subset_closure).trans (expMapBasis_closure_subset_compactSet K)))
open scoped Classical in
private theorem expMapBasis_mem_iUnion_faceMapSide
    {y:realSpace K} {w:InfinitePlace K} (hwe:w ≠ w₀) (hw₀:y w₀ ≤ 0)
    (hIcc : ∀ v:InfinitePlace K, v ≠ w₀ → y v ∈ Icc (0:ℝ) 1) (ha:y w = 0 ∨ y w = 1) :
    (expMapBasis y:realSpace K) ∈
      ⋃ i : {w:InfinitePlace K // w ≠ w₀}, ⋃ a ∈ ({0, 1}:Set ℝ),
        faceMapSide K i a '' Icc 0 1 := by
  set i : {w:InfinitePlace K // w ≠ w₀} := ⟨w, hwe⟩ with hi
  set c : {w:InfinitePlace K // w ≠ w₀} → ℝ :=
    fun j ↦ if j = i then Real.exp (y w₀) else y j.1 with hc
  have hcmem:c ∈ Icc (0 : {w:InfinitePlace K // w ≠ w₀} → ℝ) 1 := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> simp only [hc] <;> split_ifs
    · exact Real.exp_nonneg _
    · exact (hIcc j.1 j.2).1
    · exact Real.exp_le_one_iff.mpr hw₀
    · exact (hIcc j.1 j.2).2
  have hkey:faceMapSide K i (y w) c = expMapBasis y := by
    have hci:c i = Real.exp (y w₀) := by simp [hc]
    have hfun : (fun w' ↦ if hw':w' = w₀ then (0:ℝ) else
        if (⟨w', hw'⟩ : {w // w ≠ w₀}) = i then y w else c ⟨w', hw'⟩) =
        fun w' ↦ if w' = w₀ then 0 else y w' := by
      funext w'
      by_cases hw'₀:w' = w₀
      · simp only [dif_pos hw'₀, if_pos hw'₀]
      · simp only [dif_neg hw'₀, if_neg hw'₀]
        by_cases hw'w : (⟨w', hw'₀⟩ : {w // w ≠ w₀}) = i
        · obtain rfl:w' = w := by rw [hi, Subtype.mk_eq_mk] at hw'w; exact hw'w
          simp only [if_pos hw'w]
        · simp only [hc, if_neg hw'w]
    rw [faceMapSide, expMapBasis_apply'' y, hci, hfun]
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨y w, ?_, ⟨c, hcmem, hkey⟩⟩⟩
  rcases ha with h | h <;> simp [h]
theorem image_boundary_subset_faces :
    expMapBasis '' (closure (paramSet K) \ interior (paramSet K)) ⊆
      faceMapZero K '' Icc 0 1 ∪
        ⋃ i : {w:InfinitePlace K // w ≠ w₀}, ⋃ a ∈ ({0, 1}:Set ℝ),
          faceMapSide K i a '' Icc 0 1 := by
  classical
  rintro _ ⟨y, ⟨hyc, hyni⟩, rfl⟩
  rw [closure_paramSet, Set.mem_univ_pi] at hyc
  rw [interior_paramSet, Set.mem_univ_pi] at hyni
  push Not at hyni
  obtain ⟨w, hw⟩ := hyni
  have hw₀:y w₀ ≤ 0 := by simpa using hyc w₀
  have hIcc : ∀ v:InfinitePlace K, v ≠ w₀ → y v ∈ Icc (0:ℝ) 1 := fun v hv ↦ by
    simpa [hv] using hyc v
  by_cases hwe:w = w₀
  · rw [if_pos hwe, Set.mem_Iio, not_lt, hwe] at hw
    have hy0:y w₀ = 0 := le_antisymm hw₀ hw
    refine Or.inl ⟨fun i ↦ y i.1, ⟨fun i ↦ (hIcc i.1 i.2).1, fun i ↦ (hIcc i.1 i.2).2⟩, ?_⟩
    rw [faceMapZero]
    congr 1
    funext v
    by_cases hv:v = w₀
    · rw [dif_pos hv, hv, hy0]
    · simp only [dif_neg hv]
  · rw [if_neg hwe] at hw
    have h1 := hIcc w hwe
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hw
    refine Or.inr (expMapBasis_mem_iUnion_faceMapSide K hwe hw₀ hIcc ?_)
    rcases hw with h | h
    · exact Or.inl (le_antisymm h h1.1)
    · exact Or.inr (le_antisymm h1.2 h)
def cubeRelabel (c:Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) :
    {w:InfinitePlace K // w ≠ w₀} → ℝ :=
  fun j ↦ c (equivFinRank.symm j)
open scoped Classical in
theorem lipWith_cubeRelabel:LipschitzWith 1 (cubeRelabel K) :=
  lipWith_one_edist_apply_le (F := cubeRelabel K)
    fun c d j ↦ edist_le_pi_edist c d (equivFinRank.symm j)
theorem cubeRelabel_mem_Icc {c:Fin (Fintype.card (InfinitePlace K) - 1) → ℝ}
    (hc:c ∈ Icc (0:Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) 1) :
    cubeRelabel K c ∈ Icc (0 : {w:InfinitePlace K // w ≠ w₀} → ℝ) 1 :=
  ⟨fun _ ↦ hc.1 _, fun _ ↦ hc.2 _⟩
theorem ex_cubeRelabel_eq {c' : {w:InfinitePlace K // w ≠ w₀} → ℝ}
    (hc':c' ∈ Icc (0 : {w:InfinitePlace K // w ≠ w₀} → ℝ) 1) :
    ∃ c ∈ Icc (0:Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) 1, cubeRelabel K c = c' :=
  ⟨fun j ↦ c' (equivFinRank j), ⟨fun j ↦ hc'.1 _, fun j ↦ hc'.2 _⟩,
    funext fun j ↦ by simp [cubeRelabel]⟩
def frontierCoverFamily :
    (Unit ⊕ Unit ⊕ ({w:InfinitePlace K // w ≠ w₀} × Bool)) →
      (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K :=
  Sum.elim (fun _ _ ↦ 0)
    (Sum.elim (fun _ ↦ faceMapZero K ∘ clampUnit _ ∘ cubeRelabel K)
      fun p ↦ faceMapSide K p.1 (if p.2 then 1 else 0) ∘ clampUnit _ ∘ cubeRelabel K)
theorem ex_lipWith_frontierCoverFamily :
    ∃ M:ℝ≥0, ∀ s, LipschitzWith M (frontierCoverFamily K s) := by
  classical
  obtain ⟨M₀, hM₀⟩ := ex_lipWith_comp_clampUnit (contDiff_faceMapZero K)
  choose Ms hMs using fun p : {w:InfinitePlace K // w ≠ w₀} × Bool ↦
    ex_lipWith_comp_clampUnit (contDiff_faceMapSide K p.1 (if p.2 then 1 else 0))
  refine ⟨M₀ ⊔ Finset.univ.sup Ms, fun s ↦ ?_⟩
  rcases s with _ | _ | p
  · exact (LipschitzWith.const _).weaken zero_le
  · exact (hM₀.comp (lipWith_cubeRelabel K)).weaken (by rw [mul_one]; exact le_sup_left)
  · exact ((hMs p).comp (lipWith_cubeRelabel K)).weaken
      (by rw [mul_one]; exact le_sup_of_le_right (Finset.le_sup (Finset.mem_univ p)))
theorem frontier_subset_frontierCoverFamily :
    frontier (normAtAllPlaces '' normLeOne K) ⊆
      ⋃ s, frontierCoverFamily K s '' Icc 0 1 := by
  classical
  rw [normAtAllPlaces_normLeOne_eq_image]
  refine (frontier_image_paramSet_subset K).trans
    (Set.union_subset ((image_boundary_subset_faces K).trans (Set.union_subset ?_ ?_)) ?_)
  · rintro x ⟨c', hc', rfl⟩
    obtain ⟨c, hc, rfl⟩ := ex_cubeRelabel_eq K hc'
    refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl ()), c, hc, ?_⟩
    change faceMapZero K (clampUnit _ (cubeRelabel K c)) = faceMapZero K (cubeRelabel K c)
    rw [clampUnit_self (cubeRelabel_mem_Icc K hc)]
  · rintro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, a, ha, c', hc', rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := ex_cubeRelabel_eq K hc'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    obtain ⟨b, rfl⟩ : ∃ b:Bool, (if b then (1:ℝ) else 0) = a := by
      rcases ha with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (i, b)), c, hc, ?_⟩
    change faceMapSide K i (if b then (1:ℝ) else 0) (clampUnit _ (cubeRelabel K c)) = _
    rw [clampUnit_self (cubeRelabel_mem_Icc K hc)]
  · rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_iUnion.mpr ⟨Sum.inl (), 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩
theorem dist_mul_norm_mul_dist {α:Type*} [NormedField α] (a b u v:α) :
    dist (a * u) (b * v) ≤ ‖a‖ * dist u v + ‖v‖ * dist a b := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show a * u - b * v = a * (u - v) + (a - b) * v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_comm ‖a - b‖ ‖v‖]
theorem lipWith_exp_ofReal_mul_I :
    LipschitzWith 1 (fun t:ℝ ↦ Complex.exp ((t:ℂ) * Complex.I)) := by
  rw [show (fun t:ℝ ↦ Complex.exp ((t:ℂ) * Complex.I)) = circleMap 0 1 from
    funext fun t ↦ by simp [circleMap]]
  simpa using lipschitzWith_circleMap 0 1
theorem lipWith_phase :
    LipschitzWith (2 * Real.pi).toNNReal
      (fun t:ℝ ↦
        Complex.exp ((2 * (Real.pi:ℂ) * (t:ℂ) - (Real.pi:ℂ)) * Complex.I)) := by
  have haff:LipschitzWith (2 * Real.pi).toNNReal (fun t:ℝ ↦ 2 * Real.pi * t - Real.pi) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
      show 2 * Real.pi * x - Real.pi - (2 * Real.pi * y - Real.pi) = 2 * Real.pi * (x - y) by
        ring, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
  have hcomp : (fun t:ℝ ↦
        Complex.exp ((2 * (Real.pi:ℂ) * (t:ℂ) - (Real.pi:ℂ)) * Complex.I))
      = (fun s:ℝ ↦ Complex.exp ((s:ℂ) * Complex.I))
        ∘ (fun t:ℝ ↦ 2 * Real.pi * t - Real.pi) := by
    funext t
    simp only [Function.comp_apply]
    push_cast
    ring_nf
  rw [hcomp, ← one_mul (2 * Real.pi).toNNReal]
  exact lipWith_exp_ofReal_mul_I.comp haff
theorem dist_mul_exp_phase_le (a b θc θd:ℝ) :
    dist ((a:ℂ) * Complex.exp ((2 * (Real.pi:ℂ) * (θc:ℂ) - (Real.pi:ℂ)) * Complex.I))
        ((b:ℂ) * Complex.exp ((2 * (Real.pi:ℂ) * (θd:ℂ) - (Real.pi:ℂ)) * Complex.I))
      ≤ ‖(a:ℂ)‖ * (2 * Real.pi * dist θc θd) + dist (a:ℂ) (b:ℂ) := by
  set ud := Complex.exp ((2 * (Real.pi:ℂ) * (θd:ℂ) - (Real.pi:ℂ)) * Complex.I) with hud
  refine (dist_mul_norm_mul_dist _ _ _ _).trans ?_
  have hav : ‖ud‖ = 1 := by
    rw [hud, Complex.norm_exp, show ((2 * (Real.pi:ℂ) * (θd:ℂ) - (Real.pi:ℂ)) *
      Complex.I).re = 0 by simp, Real.exp_zero]
  have hphase:dist (Complex.exp ((2 * (Real.pi:ℂ) * (θc:ℂ) - (Real.pi:ℂ)) * Complex.I)) ud
      ≤ 2 * Real.pi * dist θc θd := by
    have h := lipWith_phase.dist_le_mul θc θd
    rwa [Real.coe_toNNReal _ (by positivity)] at h
  rw [hav, one_mul]
  gcongr
theorem ex_phase_mem_Icc_mul_exp (z:ℂ) :
    ∃ θ:ℝ, θ ∈ Icc (0:ℝ) 1 ∧
      (‖z‖ : ℂ) * Complex.exp ((2 * Real.pi * θ - Real.pi) * Complex.I) = z := by
  refine ⟨(z.arg + Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) (by positivity)
  · rw [div_le_one (by positivity)]
    linarith [Complex.arg_le_pi z]
  · have hreal : (2 * Real.pi * ((z.arg + Real.pi) / (2 * Real.pi)) - Real.pi:ℝ) = z.arg := by
      field_simp
      ring
    rw [show ((2:ℂ) * (Real.pi:ℂ) * (((z.arg + Real.pi) / (2 * Real.pi):ℝ):ℂ)
          - (Real.pi:ℂ))
        = ((2 * Real.pi * ((z.arg + Real.pi) / (2 * Real.pi)) - Real.pi:ℝ):ℂ) by
          push_cast; ring, hreal]
    exact Complex.norm_mul_exp_arg_mul_I z
open scoped Classical in
noncomputable def mixedCubeEquiv:Fin (Module.finrank ℚ K - 1)
    ≃ Fin (Fintype.card (InfinitePlace K) - 1) ⊕ {w:InfinitePlace K // IsComplex w} := by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have h1:Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K :=
    card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h2:nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    card_add_two_mul_card_eq_rank K
  have hpos : 1 ≤ Fintype.card (InfinitePlace K) := Fintype.card_pos
  have h3:nrComplexPlaces K = Fintype.card {w:InfinitePlace K // IsComplex w} := rfl
  lia
noncomputable def liftToMixed (ψ : (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K)
    (ε : {w:InfinitePlace K // IsReal w} → Bool)
    (c:Fin (Module.finrank ℚ K - 1) → ℝ):mixedSpace K :=
  (fun w : {w:InfinitePlace K // IsReal w} ↦
      (if ε w then (1:ℝ) else -1) * ψ (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) w.1,
    fun w : {w:InfinitePlace K // IsComplex w} ↦
      (ψ (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) w.1:ℂ) *
        Complex.exp ((2 * Real.pi * c ((mixedCubeEquiv K).symm (Sum.inr w)) - Real.pi) *
          Complex.I))
open scoped Classical in
theorem lipWith_liftToMixed {ψ : (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K}
    {M₀:ℝ≥0} {B:ℝ} (hψ:LipschitzWith M₀ ψ) (hB : ∀ c, ‖ψ c‖ ≤ B)
    (ε : {w:InfinitePlace K // IsReal w} → Bool) :
    LipschitzWith (M₀ + (B * (2 * Real.pi)).toNNReal) (liftToMixed K ψ ε) := by
  have hBnn : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  set N:ℝ≥0 := M₀ + (B * (2 * Real.pi)).toNNReal with hN
  refine LipschitzWith.of_dist_le_mul fun c d ↦ ?_
  set yc:realSpace K := ψ (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) with hyc
  set yd:realSpace K := ψ (fun i ↦ d ((mixedCubeEquiv K).symm (Sum.inl i))) with hyd
  have hmod:dist yc yd ≤ M₀ * dist c d := by
    rw [hyc, hyd]
    refine (hψ.dist_le_mul _ _).trans ?_
    gcongr
    exact (dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist c d _
  have hmodc : ∀ w:InfinitePlace K, dist (yc w) (yd w) ≤ M₀ * dist c d :=
    fun w ↦ (dist_le_pi_dist yc yd w).trans hmod
  have hyB : ∀ w:InfinitePlace K, ‖(yc w:ℂ)‖ ≤ B := fun w ↦ by
    rw [Complex.norm_real]
    exact (norm_le_pi_norm yc w).trans (hB _)
  rw [liftToMixed, liftToMixed, Prod.dist_eq]
  refine max_le ((dist_pi_le_iff (by positivity)).mpr fun w ↦ ?_)
    ((dist_pi_le_iff (by positivity)).mpr fun w ↦ ?_)
  · have hsign:dist ((if ε w then (1:ℝ) else -1) * yc w.1)
        ((if ε w then (1:ℝ) else -1) * yd w.1) = dist (yc w.1) (yd w.1) := by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      split_ifs <;> simp
    rw [hsign]
    refine (hmodc w.1).trans ?_
    gcongr
    rw [hN]
    exact_mod_cast le_self_add
  · refine (dist_mul_exp_phase_le (yc w.1) (yd w.1) _ _).trans ?_
    have hmodcw:dist (yc w.1:ℂ) (yd w.1:ℂ) ≤ M₀ * dist c d := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.dist_eq]
      exact hmodc w.1
    calc ‖(yc w.1:ℂ)‖ * (2 * Real.pi * dist (c ((mixedCubeEquiv K).symm (Sum.inr w)))
            (d ((mixedCubeEquiv K).symm (Sum.inr w)))) + dist (yc w.1:ℂ) (yd w.1:ℂ)
        ≤ B * (2 * Real.pi * dist c d) + M₀ * dist c d := by
          gcongr
          · exact hyB w.1
          · exact dist_le_pi_dist c d _
      _ = (↑M₀ + ↑(B * (2 * Real.pi)).toNNReal) * dist c d := by
          rw [Real.coe_toNNReal _ (by positivity)]
          ring
      _ = ↑N * dist c d := by rw [hN, NNReal.coe_add]
theorem ex_bound_frontierCoverFamily :
    ∃ B:ℝ, ∀ s c, ‖frontierCoverFamily K s c‖ ≤ B := by
  classical
  have hbd : ∀ (g : ({w:InfinitePlace K // w ≠ w₀} → ℝ) → realSpace K),
      Continuous g → ∃ B:ℝ, ∀ c, ‖g (clampUnit _ (cubeRelabel K c))‖ ≤ B := by
    intro g hg
    obtain ⟨B, hB⟩ := (isCompact_Icc.image hg).isBounded.subset_closedBall 0
    refine ⟨B, fun c ↦ ?_⟩
    have := hB (mem_image_of_mem g (clampUnit_mem_Icc _ (cubeRelabel K c)))
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  obtain ⟨B₀, hB₀⟩ := hbd _ (contDiff_faceMapZero K).continuous
  choose Bs hBs using fun p : {w:InfinitePlace K // w ≠ w₀} × Bool ↦
    hbd _ (contDiff_faceMapSide K p.1 (if p.2 then 1 else 0)).continuous
  refine ⟨↑(B₀.toNNReal ⊔ Finset.univ.sup fun p ↦ (Bs p).toNNReal), fun s c ↦ ?_⟩
  rcases s with _ | _ | p
  · simp only [frontierCoverFamily, Sum.elim_inl, norm_zero]
    positivity
  · refine (hB₀ c).trans <| (Real.le_coe_toNNReal B₀).trans ?_
    exact_mod_cast le_sup_left
  · refine (hBs p c).trans <| (Real.le_coe_toNNReal (Bs p)).trans ?_
    exact_mod_cast le_sup_of_le_right (Finset.le_sup (f := fun q ↦ (Bs q).toNNReal)
      (Finset.mem_univ p))
theorem mem_iUnion_image_liftToMixed_eq
    {ψ : (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K}
    {c':Fin (Fintype.card (InfinitePlace K) - 1) → ℝ} (hc':c' ∈ Icc (0 : _) 1)
    {x:mixedSpace K} (hx:normAtAllPlaces x = ψ c') :
    x ∈ ⋃ ε : {w:InfinitePlace K // IsReal w} → Bool, liftToMixed K ψ ε '' Icc 0 1 := by
  choose θ hθmem hθeq using fun w : {w:InfinitePlace K // IsComplex w} ↦
    ex_phase_mem_Icc_mul_exp (x.2 w)
  set ε : {w:InfinitePlace K // IsReal w} → Bool := fun w ↦ decide (0 ≤ x.1 w) with hε
  set c:Fin (Module.finrank ℚ K - 1) → ℝ :=
    fun k ↦ Sum.elim c' θ (mixedCubeEquiv K k) with hc
  have hproj : (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) = c' := by
    funext i
    simp [hc]
  have hck : ∀ k, c k ∈ Icc (0:ℝ) 1 := fun k ↦ by
    change Sum.elim c' θ (mixedCubeEquiv K k) ∈ Icc (0:ℝ) 1
    rcases mixedCubeEquiv K k with i | w
    · exact ⟨hc'.1 i, hc'.2 i⟩
    · exact hθmem w
  refine Set.mem_iUnion.mpr ⟨ε, c, ⟨fun k ↦ (hck k).1, fun k ↦ (hck k).2⟩, ?_⟩
  rw [liftToMixed, hproj]
  have hcph : ∀ w : {w:InfinitePlace K // IsComplex w},
      c ((mixedCubeEquiv K).symm (Sum.inr w)) = θ w := fun w ↦ by rw [hc]; simp
  have hmodreal : ∀ w : {w:InfinitePlace K // IsReal w}, ψ c' w.1 = |x.1 w| := fun w ↦ by
    rw [← hx, normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.2, ← Real.norm_eq_abs]
  have hmodcplx : ∀ w : {w:InfinitePlace K // IsComplex w}, ψ c' w.1 = ‖x.2 w‖ :=
    fun w ↦ by rw [← hx, normAtAllPlaces_apply, normAtPlace_apply_of_isComplex w.2]
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · simp only [hε, hmodreal w]
    by_cases hpos : 0 ≤ x.1 w
    · rw [decide_eq_true hpos, if_pos rfl, one_mul, abs_of_nonneg hpos]
    · rw [decide_eq_false hpos, if_neg (by simp), abs_of_neg (not_le.mp hpos)]
      ring
  · simp only [hcph w, hmodcplx w]
    exact hθeq w
theorem frontier_unitBall_subset_preimage :
    frontier (normLeOne K) ⊆
      normAtAllPlaces ⁻¹' frontier (normAtAllPlaces '' normLeOne K) := by
  conv_lhs => rw [normLeOne_eq_preimage_image K]
  exact (continuous_normAtAllPlaces K).frontier_preimage_subset _
open scoped Classical in
private theorem frontier_unitBall_subset_iUnion_image_liftToMixed_aux :
    frontier (normLeOne K) ⊆
      ⋃ p : (Unit ⊕ Unit ⊕ ({w:InfinitePlace K // w ≠ w₀} × Bool)) ×
        ({w:InfinitePlace K // IsReal w} → Bool),
        liftToMixed K (frontierCoverFamily K p.1) p.2 '' Icc 0 1 := by
  refine (frontier_unitBall_subset_preimage K).trans ?_
  refine (Set.preimage_mono (frontier_subset_frontierCoverFamily K)).trans ?_
  rw [Set.preimage_iUnion]
  refine Set.iUnion_subset fun s ↦ ?_
  rintro x ⟨c', hc', hxeq⟩
  obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp
    (mem_iUnion_image_liftToMixed_eq (ψ := frontierCoverFamily K s) (c' := c')
      (hc' := hc') (x := x) (hx := hxeq.symm))
  exact Set.mem_iUnion.mpr ⟨(s, ε), hε⟩
open scoped Classical in
theorem unitBall_frontier_lip_cover_mixedSpace :
    ∃ (m:ℕ) (M:ℝ≥0)
      (φ:Fin m → (Fin (Module.finrank ℚ K - 1) → ℝ) → mixedSpace K),
      (∀ j, LipschitzWith M (φ j)) ∧
        frontier (normLeOne K) ⊆ ⋃ j, φ j '' Icc 0 1 := by
  obtain ⟨M₀, hM₀⟩ := ex_lipWith_frontierCoverFamily K
  obtain ⟨B, hB⟩ := ex_bound_frontierCoverFamily K
  set S := (Unit ⊕ Unit ⊕ ({w:InfinitePlace K // w ≠ w₀} × Bool)) ×
    ({w:InfinitePlace K // IsReal w} → Bool)
  set Φ:S → (Fin (Module.finrank ℚ K - 1) → ℝ) → mixedSpace K :=
    fun p ↦ liftToMixed K (frontierCoverFamily K p.1) p.2
  set e := Fintype.equivFin S
  refine ⟨_, M₀ + (B * (2 * Real.pi)).toNNReal, fun j ↦ Φ (e.symm j),
    fun j ↦ lipWith_liftToMixed (hψ := hM₀ _) (hB := hB _) (ε := _), ?_⟩
  rw [e.symm.surjective.iUnion_comp fun p ↦ Φ p '' Icc 0 1]
  exact frontier_unitBall_subset_iUnion_image_liftToMixed_aux K
open scoped Classical in
theorem unitBall_frontier_lip_cover_index :
    ∃ (m:ℕ) (M:ℝ≥0)
      (φ:Fin m → (Fin (Fintype.card (index K) - 1) → ℝ) → (index K → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧
        frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆
          ⋃ j, φ j '' Icc 0 1 := by
  obtain ⟨m, M, φ, hφ, hcov⟩ := unitBall_frontier_lip_cover_mixedSpace K
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  set g:Fin (Fintype.card (index K) - 1) ≃ Fin (Module.finrank ℚ K - 1) := finCongr (by
    rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K), mixedEmbedding.finrank])
  refine ⟨m, ‖(Φ:mixedSpace K →L[ℝ] (index K → ℝ))‖₊ * (M * 1),
    fun j c ↦ Φ (φ j (fun a ↦ c (g.symm a))),
    fun j ↦ Φ.lipschitz.comp ((hφ j).comp
      (IsometryEquiv.piCongrLeft' (Y := fun _ ↦ ℝ) g).isometry.lipschitz), ?_⟩
  rw [← Φ.coe_toHomeomorph, ← Φ.toHomeomorph.image_frontier]
  refine (Set.image_mono hcov).trans ?_
  rw [Set.image_iUnion]
  refine Set.iUnion_subset fun j ↦ ?_
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨j, ⟨fun a ↦ c (g a), ⟨fun a ↦ hc.1 _, fun a ↦ hc.2 _⟩, by
    simp⟩⟩
end Chebotarev
end

-- ForMathlib.IdealCongruenceCount
noncomputable section
namespace Chebotarev
open NumberField Set Submodule
open scoped NNReal nonZeroDivisors Pointwise
section RealScale
open MeasureTheory BoxIntegral BoxIntegral.unitPartition
variable {ι:Type*} [Fintype ι]
private theorem isBounded_image_smul_add {δ:Type*} [Fintype δ] {M:ℝ≥0}
    {φ : (δ → ℝ) → (ι → ℝ)} (hφ:LipschitzWith M φ) (c:ℝ) (v:ι → ℝ)
    {A:Set (δ → ℝ)} (hA:Bornology.IsBounded A) :
    Bornology.IsBounded ((fun y ↦ v + c • φ y) '' A) := by
  have hb:Bornology.IsBounded (φ '' A) := hφ.isBounded_image hA
  have heq : (fun y ↦ v + c • φ y) '' A = v +ᵥ (c • (φ '' A)) := by
    ext z
    simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨c • φ y, ⟨φ y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨u, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [heq]
  exact (hb.smul₀ c).vadd v
private theorem diam_ceil_fibre_le {d:ℕ} (N:ℕ) (hN0 : (0:ℝ) < N) (w:Fin d → ℤ) :
    Metric.diam (Set.Icc (0:Fin d → ℝ) 1 ∩ (fun y k ↦ ⌈(N:ℝ) * y k⌉) ⁻¹' {w}) ≤ 1 / N := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy y' hy' ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro k
  have hyv : (⌈(N:ℝ) * y k⌉ : ℤ) = w k := congrFun hy.2 k
  have hyv' : (⌈(N:ℝ) * y' k⌉ : ℤ) = w k := congrFun hy'.2 k
  have hce : ⌈(N:ℝ) * y k⌉ = ⌈(N:ℝ) * y' k⌉ := hyv.trans hyv'.symm
  have h1 : (⌈(N:ℝ) * y k⌉ : ℝ) - 1 < (N:ℝ) * y k ∧ (N:ℝ) * y k ≤ ⌈(N:ℝ) * y k⌉ :=
    Int.ceil_eq_iff.mp rfl
  have h2 : (⌈(N:ℝ) * y' k⌉ : ℝ) - 1 < (N:ℝ) * y' k ∧ (N:ℝ) * y' k ≤ ⌈(N:ℝ) * y' k⌉ :=
    Int.ceil_eq_iff.mp rfl
  rw [hce] at h1
  have habs : |(N:ℝ) * y k - (N:ℝ) * y' k| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  rw [Real.dist_eq, show y k - y' k = ((N:ℝ) * y k - (N:ℝ) * y' k) / N by
      field_simp, abs_div, abs_of_pos hN0]
  rw [div_le_div_iff_of_pos_right hN0]
  exact habs
private theorem nct_index1_image_smul_chart_le {M:ℝ≥0}
    {φ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)} (hφ:LipschitzWith M φ)
    {c:ℝ} (hc : 1 ≤ c) (v:ι → ℝ) :
    (index 1 '' ((fun y ↦ v + c • φ y) '' Set.Icc 0 1)).ncard
      ≤ (2 * ⌈(M:ℝ)⌉₊ + 1) ^ Fintype.card ι * (⌈c⌉₊ + 1) ^ (Fintype.card ι - 1) := by
  classical
  set N:ℕ := ⌈c⌉₊ with hN
  have hcpos : (0:ℝ) < c := lt_of_lt_of_le one_pos hc
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr hcpos
  have hNne:NeZero N := ⟨Nat.one_le_iff_ne_zero.mp hN1⟩
  have hN0 : (0:ℝ) < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hNne.out
  have hcN:c ≤ (N:ℝ) := Nat.le_ceil c
  set ψ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) := fun y ↦ v + c • φ y with hψ
  have hψbdd : ∀ A:Set (Fin (Fintype.card ι - 1) → ℝ), Bornology.IsBounded A →
      Bornology.IsBounded (ψ '' A) := fun A hA ↦ isBounded_image_smul_add hφ c v hA
  set q : (Fin (Fintype.card ι - 1) → ℝ) → (Fin (Fintype.card ι - 1) → ℤ) :=
    fun y k ↦ ⌈(N:ℝ) * y k⌉ with hq
  set T:Finset (Fin (Fintype.card ι - 1) → ℤ) :=
    Finset.Icc (0:Fin (Fintype.card ι - 1) → ℤ) (fun _ ↦ (N:ℤ)) with hT
  have hdiam : ∀ w:Fin (Fintype.card ι - 1) → ℤ,
      Metric.diam (Set.Icc (0:Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w}) ≤ 1 / N :=
    fun w ↦ diam_ceil_fibre_le N hN0 w
  have hcover:index 1 '' (ψ '' Set.Icc 0 1) ⊆
      ⋃ w ∈ T, index 1 '' (ψ '' (Set.Icc (0:Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w})) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyT:q y ∈ T := by
      rw [hT, Finset.mem_Icc]
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · simp only [hq, Pi.zero_apply]
        rw [Int.le_ceil_iff]
        have h0 : (0:ℝ) ≤ (N:ℝ) * y k := mul_nonneg hN0.le (hy.1 k)
        push_cast
        linarith
      · simp only [hq]
        rw [Int.ceil_le]
        have hyk:y k ≤ 1 := (hy.2 k)
        push_cast
        nlinarith [hN0]
    exact Set.mem_biUnion hyT ⟨ψ y, ⟨y, ⟨hy, rfl⟩, rfl⟩, rfl⟩
  have hpiece : ∀ w:Fin (Fintype.card ι - 1) → ℤ,
      (index 1 '' (ψ '' (Set.Icc (0:Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w}))).ncard
        ≤ (2 * ⌈(M:ℝ)⌉₊ + 1) ^ Fintype.card ι := by
    intro w
    set S:Set (Fin (Fintype.card ι - 1) → ℝ) :=
      Set.Icc (0:Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w} with hS
    have hSbdd:Bornology.IsBounded S :=
      (Metric.isBounded_Icc 0 1).subset Set.inter_subset_left
    have hbddφ:Bornology.IsBounded (ψ '' S) := hψbdd S hSbdd
    have hdimg:Metric.diam (ψ '' S) ≤ (M:ℝ) := by
      refine Metric.diam_le_of_forall_dist_le M.coe_nonneg ?_
      rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      have hdd:dist (ψ y) (ψ y') = |c| * dist (φ y) (φ y') := by
        simp only [hψ, dist_add_left, dist_smul₀, Real.norm_eq_abs]
      have hφd:dist (φ y) (φ y') ≤ (M:ℝ) * (1 / N) := by
        refine (hφ.dist_le_mul y y').trans ?_
        refine mul_le_mul_of_nonneg_left ?_ M.coe_nonneg
        exact (Metric.dist_le_diam_of_mem hSbdd hy hy').trans (hdiam w)
      rw [hdd, abs_of_pos hcpos]
      have hfin:c * ((M:ℝ) * (1 / N)) ≤ (M:ℝ) := by
        rw [mul_one_div, mul_div_assoc', div_le_iff₀ hN0]
        nlinarith [hcN, M.coe_nonneg]
      exact le_trans (mul_le_mul_of_nonneg_left hφd hcpos.le) hfin
    refine (nct_index_image_diam_le 1 M.coe_nonneg ?_ hbddφ).trans ?_
    · simpa using hdimg
    · simp
  have hfin : ∀ w:Fin (Fintype.card ι - 1) → ℤ,
      (index 1 '' (ψ '' (Set.Icc (0:Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w}))).Finite :=
    fun w ↦ setFinite_index_image_Bounded 1
      (hψbdd _ ((Metric.isBounded_Icc 0 1).subset Set.inter_subset_left))
  refine (Set.ncard_le_ncard hcover (T.finite_toSet.biUnion fun w _ ↦ hfin w)).trans ?_
  refine (Finset.set_ncard_biUnion_le T _).trans ?_
  refine (Finset.sum_le_sum fun w _ ↦ hpiece w).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcardT:T.card = (N + 1) ^ (Fintype.card ι - 1) := by
    rw [hT, Pi.card_Icc]
    simp only [Pi.zero_apply]
    have hk : ∀ k:Fin (Fintype.card ι - 1),
        (Finset.Icc (0:ℤ) (N:ℤ)).card = N + 1 := by
      intro k
      rw [Int.card_Icc]
      simp
    rw [Finset.prod_congr rfl fun k _ ↦ hk k, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hcardT, Nat.cast_id]
private theorem abs_ctR_translate_sub_volume_le {s:Set (ι → ℝ)}
    (hbdd:Bornology.IsBounded s) (hmeas:MeasurableSet s) {m:ℕ} {M:ℝ≥0}
    {φ:Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)} (hφ : ∀ j, LipschitzWith M (φ j))
    (hcov:frontier s ⊆ ⋃ j, φ j '' Set.Icc 0 1) (w:ι → ℝ) {c:ℝ} (hc : 1 ≤ c) :
    |(Nat.card ↑(s ∩ c⁻¹ • (w +ᵥ ((span ℤ (Set.range (Pi.basisFun ℝ ι))):Set (ι → ℝ)))):ℝ) - volume.real s * c ^ Fintype.card ι|
      ≤ (m * (2 * ⌈(M:ℝ)⌉₊ + 1) ^ Fintype.card ι * 3 ^ (Fintype.card ι - 1):ℕ)
          * c ^ (Fintype.card ι - 1) := by
  classical
  have hcpos : (0:ℝ) < c := lt_of_lt_of_le one_pos hc
  have hc0:c ≠ 0 := hcpos.ne'
  set R:Set (ι → ℝ) := (-w) +ᵥ (c • s) with hR
  have hcount:Nat.card ↑(s ∩ c⁻¹ • (w +ᵥ ((span ℤ (Set.range (Pi.basisFun ℝ ι))):Set (ι → ℝ)))) = Nat.card ↑(R ∩ (span ℤ (Set.range (Pi.basisFun ℝ ι)))) := by
    have hbij1 : ↑(s ∩ c⁻¹ • (w +ᵥ ((span ℤ (Set.range (Pi.basisFun ℝ ι))):Set (ι → ℝ)))) ≃ ↑(c • s ∩ (w +ᵥ ((span ℤ (Set.range (Pi.basisFun ℝ ι))):Set (ι → ℝ)))) :=
      Equiv.subtypeEquiv (Equiv.smulRight hc0) (fun x ↦ by
        simp_rw [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ hc0,
          ← Set.mem_inv_smul_set_iff₀ hc0])
    rw [Nat.card_congr hbij1]
    have heq : (-w) +ᵥ ((c • s) ∩ (w +ᵥ ((span ℤ (Set.range (Pi.basisFun ℝ ι))):Set (ι → ℝ)))) = R ∩ (span ℤ (Set.range (Pi.basisFun ℝ ι))) := by
      rw [Set.vadd_set_inter, hR]
      congr 1
      rw [vadd_vadd]
      simp
    rw [← heq]
    exact (Nat.card_image_of_injective (fun a b h ↦ by simpa using h) _).symm
  rw [hcount]
  have hRbdd:Bornology.IsBounded R := (hbdd.smul₀ c).vadd (-w)
  have hRmeas:MeasurableSet R := (hmeas.const_smul_of_ne_zero hc0).const_vadd (-w)
  have hbridge := abs_ct_inter_sub_volume_mul_pow_le hRbdd hRmeas (n := 1) le_rfl
  rw [Nat.cast_one, inv_one, one_smul, one_pow, mul_one] at hbridge
  have hvolR:volume.real R = c ^ Fintype.card ι * volume.real s := by
    rw [hR, Measure.real, measure_vadd, ← Measure.real,
      show volume.real (c • s) = |c| ^ (Fintype.card ι) * volume.real s by
        rw [Measure.real, Measure.real, MeasureTheory.Measure.addHaar_smul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_pow, Module.finrank_pi],
      abs_of_pos hcpos]
  rw [hvolR] at hbridge
  have hchart_eq : ∀ j, (-w) +ᵥ (c • (φ j '' Set.Icc 0 1))
      = (fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1 := by
    intro j
    ext z
    simp only [Set.mem_vadd_set, Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨u, ⟨v, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, by simp [vadd_eq_add]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨c • φ j y, ⟨φ j y, ⟨y, hy, rfl⟩, rfl⟩, by simp [vadd_eq_add]⟩
  have hfrontR:frontier R ⊆ ⋃ j, (fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1 := by
    have hcfr:c • frontier s = frontier (c • s) := by
      have := (Homeomorph.smulOfNeZero c hc0).image_frontier s
      simpa using this
    have hfr:frontier R = (-w) +ᵥ (c • frontier s) := by
      have h1:frontier R = (Homeomorph.addLeft (-w)) '' frontier (c • s) :=
        ((Homeomorph.addLeft (-w)).image_frontier (c • s)).symm
      rw [h1, ← hcfr]
      rfl
    rw [hfr]
    refine (Set.vadd_set_mono (Set.smul_set_mono hcov)).trans ?_
    rw [Set.smul_set_iUnion, Set.vadd_set_iUnion]
    exact Set.iUnion_mono fun j ↦ (hchart_eq j).le
  have hbdcell : (index 1 '' frontier R).ncard ≤
      (m * (2 * ⌈(M:ℝ)⌉₊ + 1) ^ Fintype.card ι) * (⌈c⌉₊ + 1) ^ (Fintype.card ι - 1) := by
    have hfin : ∀ j:Fin m, (index 1 '' ((fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1)).Finite :=
      fun j ↦ setFinite_index_image_Bounded 1
        (isBounded_image_smul_add (hφ j) c (-w) (Metric.isBounded_Icc 0 1))
    have hsub:index 1 '' frontier R ⊆
        ⋃ j, index 1 '' ((fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1) := by
      rw [← Set.image_iUnion]
      exact Set.image_mono hfrontR
    refine (Set.ncard_le_ncard hsub (Set.finite_iUnion hfin)).trans ?_
    refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ nct_index1_image_smul_chart_le (hφ j) hc (-w)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
    rfl
  rw [mul_comm (c ^ Fintype.card ι) (volume.real s)] at hbridge
  refine hbridge.trans ((Nat.cast_le.mpr hbdcell).trans ?_)
  push_cast
  have hpow : ((⌈c⌉₊ : ℝ) + 1) ^ (Fintype.card ι - 1) ≤
      3 ^ (Fintype.card ι - 1) * c ^ (Fintype.card ι - 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : (⌈c⌉₊ : ℝ) < c + 1 := Nat.ceil_lt_add_one hcpos.le
    nlinarith [hc]
  calc (m:ℝ) * (2 * ⌈(M:ℝ)⌉₊ + 1) ^ Fintype.card ι * ((⌈c⌉₊ : ℝ) + 1) ^ (Fintype.card ι - 1)
      ≤ (m:ℝ) * (2 * ⌈(M:ℝ)⌉₊ + 1) ^ Fintype.card ι
          * (3 ^ (Fintype.card ι - 1) * c ^ (Fintype.card ι - 1)) := by
        gcongr
    _ = (m:ℝ) * (2 * ⌈(M:ℝ)⌉₊ + 1) ^ Fintype.card ι * 3 ^ (Fintype.card ι - 1)
          * c ^ (Fintype.card ι - 1) := by ring
end RealScale
theorem ex_ct_coset_inter_smul_sub_volume_mul_rpow_le
    {ι:Type*} [Fintype ι] (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (D:Set (ι → ℝ))
    (hbdd:Bornology.IsBounded D) (hmeas:MeasurableSet D)
    (hlip : ∃ (m:ℕ) (M:ℝ≥0) (φ:Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier D ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ C:ℝ, ∀ ξ:ι → ℝ, ∀ t:ℝ, 1 ≤ t →
      |(Nat.card ↑((ξ +ᵥ (T '' (span ℤ (Set.range (Pi.basisFun ℝ ι)):Set (ι → ℝ)))) ∩ t • D):ℝ)
          - MeasureTheory.volume.real D / |LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))|
            * t ^ (Fintype.card ι)|
        ≤ C * t ^ (Fintype.card ι - 1:ℕ) := by
  classical
  obtain ⟨m, M, φ, hφ, hcov⟩ := hlip
  set D':Set (ι → ℝ) := T.symm '' D with hD'
  set Ts : (ι → ℝ) →L[ℝ] (ι → ℝ) := (T.symm.toContinuousLinearEquiv : (ι → ℝ) →L[ℝ] (ι → ℝ))
    with hTs
  have hTslip:LipschitzWith ‖Ts‖₊ (T.symm : (ι → ℝ) → (ι → ℝ)) := by
    simpa [hTs] using Ts.lipschitz
  have hD'bdd:Bornology.IsBounded D' := hTslip.isBounded_image hbdd
  have hD'meas:MeasurableSet D' :=
    (T.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).measurableSet_image.mpr hmeas
  set M':ℝ≥0 := ‖Ts‖₊ * M
  set φ':Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) := fun j ↦ T.symm ∘ φ j with hφ'
  have hφ'lip : ∀ j, LipschitzWith M' (φ' j) := fun j ↦ hTslip.comp (hφ j)
  have hcov':frontier D' ⊆ ⋃ j, φ' j '' Set.Icc 0 1 := by
    have hfr:frontier D' = T.symm '' frontier D := by
      have h := (T.symm.toContinuousLinearEquiv.toHomeomorph).image_frontier D
      simpa [hD'] using h.symm
    rw [hfr]
    refine (Set.image_mono hcov).trans ?_
    rw [Set.image_iUnion]
    refine Set.iUnion_mono fun j ↦ ?_
    rw [Set.image_image]
    exact le_rfl
  have hvolD':MeasureTheory.volume.real D' =
      MeasureTheory.volume.real D / |LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| := by
    have hcoe : (⇑T.symm : (ι → ℝ) → (ι → ℝ)) = ⇑(T.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) := rfl
    rw [hD', MeasureTheory.Measure.real, MeasureTheory.Measure.real, hcoe,
      MeasureTheory.Measure.addHaar_image_linearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    have hdet:LinearMap.det (T.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) =
        (LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))⁻¹ := by
      rw [← LinearEquiv.coe_det, ← LinearEquiv.coe_det, LinearEquiv.det_symm]
      simp [Units.val_inv_eq_inv_val]
    rw [hdet, abs_inv, div_eq_mul_inv]
    ring
  refine ⟨(m * (2 * ⌈(M':ℝ)⌉₊ + 1) ^ Fintype.card ι * 3 ^ (Fintype.card ι - 1):ℕ), ?_⟩
  intro ξ t ht
  have ht0:t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have hcount:Nat.card ↑((ξ +ᵥ (T '' (span ℤ (Set.range (Pi.basisFun ℝ ι)):Set (ι → ℝ))))
        ∩ t • D)
      = Nat.card ↑(D' ∩ t⁻¹ • ((T.symm ξ) +ᵥ
          (span ℤ (Set.range (Pi.basisFun ℝ ι)):Set (ι → ℝ)))) := by
    have hinj:Function.Injective (T.symm : (ι → ℝ) → (ι → ℝ)) := T.symm.injective
    rw [← Nat.card_image_of_injective hinj, Set.image_inter hinj]
    have h1:T.symm '' (ξ +ᵥ (T '' (span ℤ (Set.range (Pi.basisFun ℝ ι)):Set (ι → ℝ))))
        = (T.symm ξ) +ᵥ (span ℤ (Set.range (Pi.basisFun ℝ ι)):Set (ι → ℝ)) := by
      rw [← Set.image_vadd, ← Set.image_vadd, Set.image_image, Set.image_image]
      exact Set.image_congr' (fun z ↦ by simp [vadd_eq_add, map_add])
    have h2:T.symm '' (t • D) = t • D' := by rw [hD', image_smul_set]
    rw [h1, h2, Set.inter_comm]
    have hbij : ↑(D' ∩ t⁻¹ • ((T.symm ξ) +ᵥ
          (span ℤ (Set.range (Pi.basisFun ℝ ι)):Set (ι → ℝ)))) ≃
        ↑(t • D' ∩ ((T.symm ξ) +ᵥ (span ℤ (Set.range (Pi.basisFun ℝ ι)):Set (ι → ℝ)))) :=
      Equiv.subtypeEquiv (Equiv.smulRight ht0) (fun x ↦ by
        simp_rw [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ ht0,
          ← Set.mem_inv_smul_set_iff₀ ht0])
    rw [Nat.card_congr hbij]
  rw [hcount, ← hvolD']
  exact abs_ctR_translate_sub_volume_le hD'bdd hD'meas hφ'lip hcov' (T.symm ξ) ht
private theorem natCast_algebraNorm_add_nsmul_mul {K:Type*} [Field K] [NumberField K]
    (M:ℕ) (x y:𝓞 K) :
    ((Algebra.norm ℤ (x + (M:𝓞 K) * y):ℤ):ZMod M) = ((Algebra.norm ℤ x:ℤ):ZMod M) := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b, Int.cast_det, Int.cast_det]
  congr 1
  rw [show (M:𝓞 K) * y = M • y from (nsmul_eq_mul _ _).symm, map_add, map_nsmul]
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Int.cast_add]
  rw [show (((M • (Algebra.leftMulMatrix b) y i j):ℤ):ZMod M) = 0 by
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul], add_zero]
open Classical NumberField.InfinitePlace in
private theorem norm_prod_real_emb_mul_prod_cplx {K:Type*} [Field K] [NumberField K]
    (y:K) :
    ((Algebra.norm ℚ y:ℝ)) =
      (∏ w : {w:InfinitePlace K // IsReal w}, embedding_of_isReal w.2 y) *
        (∏ w : {w:InfinitePlace K // IsComplex w}, ‖(w.1.embedding) y‖ ^ 2) := by
  classical
  have hcc : ((Algebra.norm ℚ y:ℝ):ℂ) =
      ((∏ w : {w:InfinitePlace K // IsReal w}, embedding_of_isReal w.2 y:ℝ):ℂ) *
        ((∏ w : {w:InfinitePlace K // IsComplex w}, ‖(w.1.embedding) y‖ ^ 2:ℝ):ℂ) := by
    have hperplace : ∀ w:InfinitePlace K,
        ∏ ψ ∈ Finset.univ.filter (fun ψ:K →+* ℂ ↦ mk ψ = w), ψ y =
          if hw:IsReal w then ((embedding_of_isReal hw y:ℝ):ℂ)
          else (‖(embedding w) y‖ ^ 2:ℝ) := by
      intro w
      have hfilter:Finset.univ.filter (fun ψ:K →+* ℂ ↦ mk ψ = w)
          = {embedding w, ComplexEmbedding.conjugate (embedding w)} := by
        ext ψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        conv_lhs => rw [← mk_embedding w, mk_eq_iff, ComplexEmbedding.conjugate,
          star_involutive.eq_iff]
      rw [hfilter]
      by_cases hw:IsReal w
      · rw [dif_pos hw, ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw),
          Finset.insert_eq_self.mpr (Finset.mem_singleton_self _), Finset.prod_singleton,
          embedding_of_isReal_apply hw]
      · rw [dif_neg hw, Finset.prod_pair]
        · rw [ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj]
          norm_cast
          rw [Complex.normSq_eq_norm_sq]
        · rw [Ne, eq_comm, ← ComplexEmbedding.isReal_iff, ← isReal_iff]; exact hw
    have hemb : (algebraMap ℚ ℂ) (Algebra.norm ℚ y) = ∏ ψ:K →+* ℂ, ψ y := by
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ y]
      exact (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun ψ:K →+* ℂ ↦ ψ y)
        (fun σ:K →ₐ[ℚ] ℂ ↦ σ y) (fun ψ ↦ by simp [RingHom.equivRatAlgHom_apply])).symm
    rw [show ((Algebra.norm ℚ y:ℝ):ℂ) = (algebraMap ℚ ℂ) (Algebra.norm ℚ y) by
        rw [eq_ratCast (algebraMap ℚ ℂ), Complex.ofReal_ratCast], hemb,
      ← Finset.prod_fiberwise (g := fun ψ:K →+* ℂ ↦ mk ψ) (f := fun ψ ↦ ψ y) Finset.univ]
    simp_rw [hperplace]
    rw [prod_eq_prod_mul_prod]
    congr 1
    · rw [Finset.prod_congr rfl (fun w _ ↦ by rw [dif_pos w.2]), Complex.ofReal_prod]
    · rw [Finset.prod_congr rfl (fun w _ ↦ by rw [dif_neg (not_isReal_iff_isComplex.mpr w.2)]),
        Complex.ofReal_prod]
  exact_mod_cast hcc
private theorem prod_neg_one_pow_ct_mul_prod_abs {ι:Type*} [Fintype ι]
    {R:Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (s:Finset ι)
    (f:ι → R) (hpos : ∀ w ∉ s, 0 < f w) (hneg : ∀ w ∈ s, f w < 0) :
    (∏ w, f w) = (-1) ^ (s.card) * (∏ w, |f w|) := by
  classical
  rw [← Finset.prod_mul_prod_compl s f, ← Finset.prod_mul_prod_compl s (fun w ↦ |f w|),
    show ((-1:R)) ^ s.card = ∏ w ∈ s, (-1:R) by rw [Finset.prod_const],
    ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl (fun w hw ↦ by rw [neg_one_mul, abs_of_neg (hneg w hw), neg_neg])
  · exact Finset.prod_congr rfl (fun w hw ↦ (abs_of_pos (hpos w (Finset.mem_compl.mp hw))).symm)
open Classical NumberField.InfinitePlace NumberField.mixedEmbedding in
private theorem natAbs_norm_neg_one_pow_mul_norm {K:Type*} [Field K] [NumberField K]
    (y:𝓞 K) (s:Finset {w:InfinitePlace K // IsReal w})
    (hneg : ∀ w ∈ s, (mixedEmbedding K (y:K)).1 w < 0)
    (hpos : ∀ w ∉ s, 0 < (mixedEmbedding K (y:K)).1 w) :
    ((Algebra.norm ℤ y).natAbs:ℤ) = (-1) ^ (s.card) * (Algebra.norm ℤ y:ℤ) := by
  classical
  have hcoe : ((Algebra.norm ℤ y:ℤ):ℝ) = Algebra.norm ℚ (y:K) := by
    rw [← Algebra.coe_norm_int]; push_cast; ring
  have hcpx : 0 ≤
      (∏ w : {w:InfinitePlace K // IsComplex w}, ‖(w.1.embedding) (y:K)‖ ^ 2) :=
    Finset.prod_nonneg (fun w _ ↦ sq_nonneg _)
  have hmix : ∀ w : {w:InfinitePlace K // IsReal w},
      embedding_of_isReal w.2 (y:K) = (mixedEmbedding K (y:K)).1 w := fun w ↦ by
    rw [mixedEmbedding_apply_isReal]
  have hneg' : ∀ w ∈ s, embedding_of_isReal w.2 (y:K) < 0 := fun w hw ↦ by
    rw [hmix]; exact hneg w hw
  have hpos' : ∀ w ∉ s, 0 < embedding_of_isReal w.2 (y:K) := fun w hw ↦ by
    rw [hmix]; exact hpos w hw
  have hsign := prod_neg_one_pow_ct_mul_prod_abs s
    (fun w : {w:InfinitePlace K // IsReal w} ↦ embedding_of_isReal w.2 (y:K)) hpos' hneg'
  have hnf := norm_prod_real_emb_mul_prod_cplx (K := K) (y:K)
  have habs : |((Algebra.norm ℚ (y:K):ℝ))|
      = (∏ w : {w:InfinitePlace K // IsReal w}, |embedding_of_isReal w.2 (y:K)|) *
        (∏ w : {w:InfinitePlace K // IsComplex w}, ‖(w.1.embedding) (y:K)‖ ^ 2) := by
    rw [hnf, abs_mul, abs_of_nonneg hcpx, Finset.abs_prod]
  have hkeyR : ((Algebra.norm ℚ (y:K):ℝ))
      = (-1) ^ (s.card) * |((Algebra.norm ℚ (y:K):ℝ))| := by
    rw [habs]
    conv_lhs => rw [hnf, hsign]
    ring
  have hZ' : (Algebra.norm ℤ y:ℤ) = (-1) ^ (s.card) * ((Algebra.norm ℤ y).natAbs:ℤ) := by
    have hZ : ((Algebra.norm ℤ y:ℤ):ℝ)
        = ((-1) ^ (s.card) * ((Algebra.norm ℤ y).natAbs:ℤ):ℤ) := by
      push_cast
      rw [hcoe]
      exact hkeyR
    exact_mod_cast hZ
  conv_rhs => rw [hZ']
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
open Ideal in
private theorem ct_norm_res_sum_class {K:Type*} [Field K] [NumberField K]
    (c:ℕ) [NeZero c] (a:ZMod c) (N:ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a}
    = ∑ C:ClassGroup (𝓞 K),
        Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
          ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a) ∧ ClassGroup.mk0 I = C} := by
  classical
  have hbase:Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N} :=
    Ideal.finite_setOfPred_absNorm_le₀ N
  have hfin:Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a} :=
    Finite.of_injective (fun I ↦ (⟨I.1, I.2.1⟩ :
      {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N}))
      (fun x y h ↦ Subtype.ext (by simpa using h))
  have hfinC : ∀ C:ClassGroup (𝓞 K), Finite {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a) ∧ ClassGroup.mk0 I = C} := fun C ↦
    Finite.of_injective (fun I ↦ (⟨I.1, I.2.1.1⟩ :
      {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N}))
      (fun x y h ↦ Subtype.ext (by simpa using h))
  have hF:Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a} := Fintype.ofFinite _
  have hFC : ∀ C, Fintype {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a) ∧ ClassGroup.mk0 I = C} :=
    fun C ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,
    Finset.sum_congr rfl (fun C _ ↦ Nat.card_eq_fintype_card (α := {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a) ∧ ClassGroup.mk0 I = C})),
    ← Fintype.card_sigma]
  refine Fintype.card_congr ((Equiv.sigmaFiberEquiv (fun I :
    {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
      ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a} ↦ ClassGroup.mk0 I.1)).symm.trans ?_)
  refine Equiv.sigmaCongrRight (fun C ↦ ?_)
  exact {
    toFun := fun I ↦ ⟨I.1.1, I.1.2, I.2⟩
    invFun := fun I ↦ ⟨⟨I.1, I.2.1⟩, I.2.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
private theorem natCast_iff_mul_natCast_eq (cc NJ m a:ℕ) (hNJ : 0 < NJ) :
    ((m:ZMod cc) = (a:ZMod cc)) ↔
      (((m * NJ:ℕ):ZMod (cc * NJ)) = ((a * NJ:ℕ):ZMod (cc * NJ))) := by
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.ModEq,
    Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Nat.eq_of_mul_eq_mul_right hNJ h⟩
open Ideal Submodule in
private theorem principalize_iff {K:Type*} [Field K] [NumberField K] (c:ℕ) [NeZero c]
    (a:ZMod c) (N:ℕ) (C:ClassGroup (𝓞 K)) (J I : (Ideal (𝓞 K))⁰)
    (hJ:ClassGroup.mk0 J = C⁻¹) (hNJ : 0 < Ideal.absNorm (J:Ideal (𝓞 K))) :
    ((Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a) ∧ ClassGroup.mk0 I = C) ↔
      (IsPrincipal (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)) ∧
        Ideal.absNorm (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)) ≤
          N * Ideal.absNorm (J:Ideal (𝓞 K)) ∧
        ((Ideal.absNorm (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)) :
            ZMod (c * Ideal.absNorm (J:Ideal (𝓞 K)))) =
          ((a.val * Ideal.absNorm (J:Ideal (𝓞 K)):ℕ) :
            ZMod (c * Ideal.absNorm (J:Ideal (𝓞 K)))))) := by
  classical
  have hnorm:absNorm (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰):Ideal (𝓞 K))
      = absNorm (I:Ideal (𝓞 K)) * absNorm (J:Ideal (𝓞 K)) := by
    simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, _root_.map_mul]; ring
  have hprin:IsPrincipal (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)) ↔
      ClassGroup.mk0 I = C := by
    have hmem : (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ :=
      SetLike.coe_mem _
    rw [← ClassGroup.mk0_eq_one_iff hmem]
    have hmk:ClassGroup.mk0 (⟨(((Equiv.dvd J) I : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)), hmem⟩ :
        (Ideal (𝓞 K))⁰) = ClassGroup.mk0 ((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) := by congr 1
    rw [hmk, Equiv.dvd_apply, map_mul, hJ, inv_mul_eq_one, eq_comm]
  rw [hprin, hnorm]
  have hres : (((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a) ↔
      (((Ideal.absNorm (I:Ideal (𝓞 K)) * Ideal.absNorm (J:Ideal (𝓞 K)):ℕ) :
          ZMod (c * Ideal.absNorm (J:Ideal (𝓞 K)))) =
        ((a.val * Ideal.absNorm (J:Ideal (𝓞 K)):ℕ) :
          ZMod (c * Ideal.absNorm (J:Ideal (𝓞 K))))) := by
    rw [show ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a ↔
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = ((a.val:ℕ):ZMod c) by
      rw [ZMod.natCast_val, ZMod.cast_id]]
    exact natCast_iff_mul_natCast_eq c (absNorm (J:Ideal (𝓞 K)))
      (absNorm (I:Ideal (𝓞 K))) a.val hNJ
  have hnle : (absNorm (I:Ideal (𝓞 K)) * absNorm (J:Ideal (𝓞 K)) ≤
      N * absNorm (J:Ideal (𝓞 K))) ↔ (absNorm (I:Ideal (𝓞 K)) ≤ N) :=
    Nat.mul_le_mul_right_iff hNJ
  rw [hnle, ← hres]
  tauto
open Ideal Submodule in
private theorem ct_principalize {K:Type*} [Field K] [NumberField K] (c:ℕ) [NeZero c]
    (a:ZMod c) (N:ℕ) (C:ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ:ClassGroup.mk0 J = C⁻¹) (hNJ : 0 < Ideal.absNorm (J:Ideal (𝓞 K))) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a) ∧ ClassGroup.mk0 I = C}
    = Nat.card {I : (Ideal (𝓞 K))⁰ // (J:Ideal (𝓞 K)) ∣ (I:Ideal (𝓞 K)) ∧
        (IsPrincipal (I:Ideal (𝓞 K)) ∧
        Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J:Ideal (𝓞 K)) ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod (c * Ideal.absNorm (J:Ideal (𝓞 K)))) =
          ((a.val * Ideal.absNorm (J:Ideal (𝓞 K)):ℕ) :
            ZMod (c * Ideal.absNorm (J:Ideal (𝓞 K))))))} := by
  classical
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  exact Nat.card_congr
    (((Equiv.dvd J).subtypeEquiv (fun I ↦ principalize_iff c a N C J I hJ hNJ)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _))
private theorem map_span_int_linearEquiv {E F:Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f:E ≃ₗ[ℝ] F) (S:Set E) :
    f '' (span ℤ S:Set E) = (span ℤ (f '' S):Set F) := by
  simpa using congrArg SetLike.coe (Submodule.map_span (f.restrictScalars ℤ).toLinearMap S)
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem cone_normLe_smul_unitBall {K:Type*} [Field K] [NumberField K] {t:ℝ}
    (ht : 1 ≤ t) :
    {x:mixedSpace K | x ∈ fundamentalCone K ∧
        mixedEmbedding.norm x ≤ t ^ (Module.finrank ℚ K)} = t • normLeOne K := by
  have ht0 : (0:ℝ) < t := lt_of_lt_of_le one_pos ht
  have htne:t ≠ 0 := ht0.ne'
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set, normLeOne, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hcone, hnorm⟩
    refine ⟨t⁻¹ • x, ⟨(smul_mem_iff_mem (inv_ne_zero htne)).mpr hcone, ?_⟩, ?_⟩
    · rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht0), inv_pow,
        inv_mul_le_one₀ (by positivity)]
      exact hnorm
    · rw [smul_smul, mul_inv_cancel₀ htne, one_smul]
  · rintro ⟨y, ⟨hcone, hnorm⟩, rfl⟩
    refine ⟨(smul_mem_iff_mem htne).mpr hcone, ?_⟩
    rw [mixedEmbedding.norm_smul, abs_of_pos ht0]
    calc t ^ (Module.finrank ℚ K) * mixedEmbedding.norm y
        ≤ t ^ (Module.finrank ℚ K) * 1 :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = t ^ (Module.finrank ℚ K) := mul_one _
open NumberField.mixedEmbedding in
private theorem ex_latticeEquiv_image_idealLattice {K:Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) :
    ∃ T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ),
      T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)) := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  set I := FractionalIdeal.mk0 K J
  have e:Module.Free.ChooseBasisIndex ℤ I ≃ index K := by
    apply Fintype.equivOfCardEq
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.fractionalIdeal_rank,
      RingOfIntegers.rank, ← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K),
      mixedEmbedding.finrank]
  set c:Module.Basis (index K) ℝ (index K → ℝ) :=
    ((mixedEmbedding.fractionalIdealLatticeBasis K I).map Φ.toLinearEquiv).reindex e with hc
  refine ⟨(Pi.basisFun ℝ (index K)).equiv c (Equiv.refl (index K)), ?_⟩
  have hcrange:Set.range c
      = Φ '' (Set.range (mixedEmbedding.fractionalIdealLatticeBasis K I)) := by
    rw [hc, Module.Basis.range_reindex, ← Set.range_comp]; rfl
  rw [map_span_int_linearEquiv]
  have hrange : ((Pi.basisFun ℝ (index K)).equiv c (Equiv.refl (index K)))
      '' (Set.range (Pi.basisFun ℝ (index K))) = Set.range c := by
    rw [← Set.range_comp]
    congr 1; ext i
    simp only [Function.comp_apply, Module.Basis.equiv_apply, Equiv.refl_apply]
  rw [hrange, hcrange, ← mixedEmbedding.span_idealLatticeBasis K I]
  exact (map_span_int_linearEquiv Φ.toLinearEquiv _).symm
private theorem ex_lip_cube_cover_hyperplane_slab {ι:Type*} [Fintype ι]
    (j:ι) {R:ℝ} (hR : 0 ≤ R) :
    ∃ (M:ℝ≥0) (φ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      LipschitzWith M φ ∧
        {x:ι → ℝ | x j = 0 ∧ ∀ i, |x i| ≤ R} ⊆ φ '' Set.Icc 0 1 := by
  classical
  have hcard:Fintype.card {i:ι // i ≠ j} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  set σ:Fin (Fintype.card ι - 1) ≃ {i:ι // i ≠ j} :=
    (Fintype.equivFinOfCardEq hcard).symm
  set φ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) :=
    fun c i ↦ if h:i = j then 0 else (2 * R) * c (σ.symm ⟨i, h⟩) - R with hφ
  refine ⟨(2 * R).toNNReal, φ, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun c c' ↦ ?_
    rw [dist_pi_le_iff (by positivity)]
    intro i
    by_cases hij:i = j
    · simp only [hφ, dif_pos hij, dist_self]; positivity
    · simp only [hφ, dif_neg hij]
      have hreorg : (2 * R) * c (σ.symm ⟨i, hij⟩) - R - ((2 * R) * c' (σ.symm ⟨i, hij⟩) - R)
          = (2 * R) * (c (σ.symm ⟨i, hij⟩) - c' (σ.symm ⟨i, hij⟩)) := by ring
      rw [Real.dist_eq, hreorg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * R),
        Real.coe_toNNReal _ (by positivity)]
      gcongr
      rw [← Real.dist_eq]
      exact dist_le_pi_dist c c' (σ.symm ⟨i, hij⟩)
  · rintro x ⟨hxj, hxbd⟩
    rcases eq_or_lt_of_le hR with hR0 | hR0
    · have hx0:x = 0 := by
        ext i; have := hxbd i; rw [← hR0] at this; exact abs_nonpos_iff.mp this
      refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
      ext i; simp only [hφ]
      by_cases hij:i = j
      · rw [dif_pos hij, hx0]; rfl
      · rw [dif_neg hij, hx0]; simp [← hR0]
    · refine ⟨fun k ↦ (x (σ k) + R) / (2 * R), ⟨?_, ?_⟩, ?_⟩
      · intro k; simp only [Pi.zero_apply]
        rw [le_div_iff₀ (by positivity)]; have := (abs_le.mp (hxbd (σ k))).1; linarith
      · intro k; simp only [Pi.one_apply]
        rw [div_le_one (by positivity)]; have := (abs_le.mp (hxbd (σ k))).2; linarith
      · ext i
        by_cases hij:i = j
        · rw [hφ]; simp only; rw [dif_pos hij, hij]; exact hxj.symm
        · rw [hφ]; simp only [dif_neg hij, Equiv.apply_symm_apply]; field_simp; ring
private theorem ex_lip_cover_union {ι:Type*} [Fintype ι] (A B:Set (ι → ℝ))
    (h1 : ∃ (m:ℕ) (M:ℝ≥0) (φ:Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ A ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (h2 : ∃ (m:ℕ) (M:ℝ≥0) (φ:Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ B ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ (m:ℕ) (M:ℝ≥0) (φ:Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ (A ∪ B:Set (ι → ℝ)) ⊆ ⋃ j, φ j '' Set.Icc 0 1 := by
  obtain ⟨m1, M1, φ1, hL1, hc1⟩ := h1
  obtain ⟨m2, M2, φ2, hL2, hc2⟩ := h2
  refine ⟨m1 + m2, max M1 M2, fun j ↦ Sum.elim φ1 φ2 (finSumFinEquiv.symm j), ?_, ?_⟩
  · intro j
    simp only
    rcases h:finSumFinEquiv.symm j with k | k
    · rw [Sum.elim_inl]; exact (hL1 k).weaken (le_max_left _ _)
    · rw [Sum.elim_inr]; exact (hL2 k).weaken (le_max_right _ _)
  · refine Set.union_subset ?_ ?_
    · refine hc1.trans (Set.iUnion_subset fun k ↦ ?_)
      refine Set.subset_iUnion_of_subset (finSumFinEquiv (Sum.inl k)) ?_
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, subset_refl]
    · refine hc2.trans (Set.iUnion_subset fun k ↦ ?_)
      refine Set.subset_iUnion_of_subset (finSumFinEquiv (Sum.inr k)) ?_
      simp only [Equiv.symm_apply_apply, Sum.elim_inr, subset_refl]
private theorem ex_lip_cover_iUnion {ι:Type*} [Fintype ι] {γ:Type*} [Finite γ]
    (A:γ → Set (ι → ℝ))
    (h : ∀ g, ∃ (m:ℕ) (M:ℝ≥0) (φ:Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ A g ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ (m:ℕ) (M:ℝ≥0) (φ:Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ (⋃ g, A g) ⊆ ⋃ j, φ j '' Set.Icc 0 1 := by
  classical
  have:Fintype γ := Fintype.ofFinite γ
  choose mf Mf φf hLf hcf using h
  set e := Fintype.equivFin (Σ g, Fin (mf g))
  set Ψ : (Σ g, Fin (mf g)) → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) :=
    fun p ↦ φf p.1 p.2 with hΨ
  refine ⟨Fintype.card (Σ g, Fin (mf g)), Finset.univ.sup Mf, fun j ↦ Ψ (e.symm j), ?_, ?_⟩
  · intro j
    exact (hLf (e.symm j).1 (e.symm j).2).weaken (Finset.le_sup (Finset.mem_univ _))
  · refine Set.iUnion_subset fun g ↦ (hcf g).trans (Set.iUnion_subset fun k ↦ ?_)
    refine Set.subset_iUnion_of_subset (e ⟨g, k⟩) ?_
    simp only [hΨ, Equiv.symm_apply_apply, subset_refl]
private theorem frontier_signOrthant_subset {ι κ:Type*} [Finite κ] (g:κ → ι) (s:Finset κ) :
    frontier ({y:ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})
      ⊆ ⋃ k:κ, {y:ι → ℝ | y (g k) = 0} := by
  set O:Set (ι → ℝ) := {y | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))} with hO
  set Os:Set (ι → ℝ) := {y | (∀ k ∈ s, y (g k) < 0) ∧ (∀ k ∉ s, 0 < y (g k))} with hOs
  have hOclosed:IsClosed O := by
    simp only [hO, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply (g k)) continuous_const).inter
      (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_apply (g k)))
  have hOsopen:IsOpen Os := by
    simp only [hOs, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (continuous_apply (g k)) continuous_const).inter
      (isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt continuous_const (continuous_apply (g k)))
  have hsub:Os ⊆ O := fun y hy ↦ ⟨fun k hk ↦ (hy.1 k hk).le, fun k hk ↦ (hy.2 k hk).le⟩
  intro y hy
  have hyO:y ∈ O := hOclosed.closure_eq ▸ frontier_subset_closure hy
  have hyni:y ∉ interior O := by
    rw [frontier_eq_closure_inter_closure] at hy
    rw [interior_eq_compl_closure_compl]; exact fun hh ↦ hh hy.2
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hcon
  exact hyni (mem_interior.mpr ⟨Os, hsub, hOsopen,
    ⟨fun k hk ↦ lt_of_le_of_ne (hyO.1 k hk) (hcon k),
     fun k hk ↦ lt_of_le_of_ne (hyO.2 k hk) (Ne.symm (hcon k))⟩⟩)
private theorem ex_frontier_cover_inter_orthant {ι:Type*} [Fintype ι] {κ:Type*} [Finite κ]
    (g:κ → ι) (s:Finset κ) (D₀:Set (ι → ℝ)) (hbdd:Bornology.IsBounded D₀)
    (hcov : ∃ (m:ℕ) (M:ℝ≥0) (φ:Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier D₀ ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ (m:ℕ) (M:ℝ≥0) (φ:Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧
        frontier (D₀ ∩ {y:ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})
          ⊆ ⋃ j, φ j '' Set.Icc 0 1 := by
  classical
  obtain ⟨R, hR0, hRbd⟩ : ∃ R:ℝ, 0 ≤ R ∧ ∀ x ∈ closure D₀, ∀ i, |x i| ≤ R := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd.closure
    refine ⟨max R 0, le_max_right _ _, fun x hx i ↦ ?_⟩
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x i
      _ ≤ max R 0 := le_max_of_le_left (hR x hx)
  set O:Set (ι → ℝ) := {y | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))}
  have hsub:frontier (D₀ ∩ O)
      ⊆ frontier D₀ ∪ ⋃ k:κ, {x:ι → ℝ | x (g k) = 0 ∧ ∀ i, |x i| ≤ R} := by
    refine (frontier_inter_subset D₀ O).trans (Set.union_subset ?_ ?_)
    · exact Set.inter_subset_left.trans Set.subset_union_left
    · refine fun x hx ↦ Or.inr ?_
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (frontier_signOrthant_subset g s hx.2)
      exact Set.mem_iUnion.mpr ⟨k, hxk, hRbd x hx.1⟩
  obtain ⟨m, M, φ, hL, hc⟩ := ex_lip_cover_union (frontier D₀)
    (⋃ k:κ, {x:ι → ℝ | x (g k) = 0 ∧ ∀ i, |x i| ≤ R}) hcov
    (ex_lip_cover_iUnion (fun k ↦ {x:ι → ℝ | x (g k) = 0 ∧ ∀ i, |x i| ≤ R})
      (fun k ↦ by
        obtain ⟨M, φ, hL, hc⟩ := ex_lip_cube_cover_hyperplane_slab (g k) hR0
        exact ⟨1, M, fun _ ↦ φ, fun _ ↦ hL, hc.trans (Set.subset_iUnion_of_subset 0 subset_rfl)⟩))
  exact ⟨m, M, φ, hL, hsub.trans hc⟩
private theorem mem_span_int_basisFun_iff {ι:Type*} [Finite ι] (v:ι → ℝ) :
    v ∈ span ℤ (Set.range (Pi.basisFun ℝ ι)) ↔ ∀ i, ∃ n:ℤ, v i = (n:ℝ) := by
  have:Fintype ι := Fintype.ofFinite ι
  simp only [(Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ v, Pi.basisFun_repr,
    Set.mem_range, eq_intCast, eq_comm]
open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Units in
open Classical in
private theorem ct_isPrincipal_dvd_norm_res {K:Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (m b:ℕ) (s:ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (J:Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
        (I:Ideal (𝓞 K)) ∧ (Ideal.absNorm (I:Ideal (𝓞 K)):ℝ) ≤ s ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m) = (b:ZMod m))} * torsionOrder K =
        Nat.card {a:idealSet K J // mixedEmbedding.norm (a:mixedSpace K) ≤ s ∧
          ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))} := by
  obtain hs | hs := le_or_gt 0 s
  · rw [torsionOrder, ← Nat.card_prod]
    refine Nat.card_congr <| @Equiv.ofFiberEquiv _ (γ := Finset.Iic ⌊s⌋₊) _
      (fun I ↦ ⟨Ideal.absNorm I.1.val.1, Finset.mem_Iic.mpr (Nat.le_floor I.1.prop.2.2.1)⟩)
      (fun a ↦ ⟨intNorm (idealSetEquiv K J a.1).1, Finset.mem_Iic.mpr
        (Nat.le_floor (by rw [intNorm_idealSetEquiv_apply]; exact a.prop.1))⟩) fun ⟨i, hi⟩ ↦ ?_
    simp_rw [Subtype.mk.injEq]
    have hile : (i:ℝ) ≤ s := (Nat.le_floor_iff hs).mp (Finset.mem_Iic.mp hi)
    by_cases hib : (i:ZMod m) = (b:ZMod m)
    · calc _ ≃ {I : {I : (Ideal (𝓞 K))⁰ // (J:Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                (I:Ideal (𝓞 K)) ∧ (Ideal.absNorm (I:Ideal (𝓞 K)):ℝ) ≤ s ∧
                ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m) = (b:ZMod m))} //
                Ideal.absNorm I.1.1 = i} × torsion K := Equiv.prodSubtypeFstEquivSubtypeProd
          _ ≃ {I : (Ideal (𝓞 K))⁰ // ((J:Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                (I:Ideal (𝓞 K)) ∧ (Ideal.absNorm (I:Ideal (𝓞 K)):ℝ) ≤ s ∧
                ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m) = (b:ZMod m))) ∧
                Ideal.absNorm I.1 = i} × torsion K :=
              Equiv.prodCongrLeft fun _ ↦ Equiv.subtypeSubtypeEquivSubtypeInter
                (p := fun I : (Ideal (𝓞 K))⁰ ↦ (J:Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                  (I:Ideal (𝓞 K)) ∧ (Ideal.absNorm (I:Ideal (𝓞 K)):ℝ) ≤ s ∧
                  ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m) = (b:ZMod m)))
                (q := fun I ↦ Ideal.absNorm (I:Ideal (𝓞 K)) = i)
          _ ≃ {I : (Ideal (𝓞 K))⁰ // (J:Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                (I:Ideal (𝓞 K)) ∧ Ideal.absNorm (I:Ideal (𝓞 K)) = i} × torsion K :=
              Equiv.prodCongrLeft fun _ ↦ Equiv.subtypeEquivRight fun I ↦ by
                constructor
                · rintro ⟨⟨h1, h2, _, _⟩, h5⟩; exact ⟨h1, h2, h5⟩
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨⟨h1, h2, by rw [h3]; exact hile, by rw [h3]; exact hib⟩, h3⟩
          _ ≃ {a:idealSet K J // mixedEmbedding.norm (a:mixedSpace K) = i} :=
                (idealSetEquivNorm K J i).symm
          _ ≃ {a:idealSet K J // intNorm (idealSetEquiv K J a).1 = i} := by
                simp_rw [← intNorm_idealSetEquiv_apply, Nat.cast_inj]; rfl
          _ ≃ _ := (Equiv.subtypeSubtypeEquivSubtype (p := fun a:idealSet K J ↦
                mixedEmbedding.norm (a:mixedSpace K) ≤ s ∧
                  ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m)))
                (q := fun a ↦ intNorm (idealSetEquiv K J a).1 = i) fun {a} h ↦ by
                rw [← intNorm_idealSetEquiv_apply, h]
                exact ⟨by exact_mod_cast hile, by rw [h] at *; exact hib⟩).symm
    · have:IsEmpty {a : {a:idealSet K J // mixedEmbedding.norm (a:mixedSpace K) ≤ s ∧
          ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))} //
          intNorm (idealSetEquiv K J a.1).1 = i} := ⟨fun a ↦ hib (by rw [← a.2]; exact a.1.2.2)⟩
      have:IsEmpty {a : ({I : (Ideal (𝓞 K))⁰ // (J:Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
          (I:Ideal (𝓞 K)) ∧ (Ideal.absNorm (I:Ideal (𝓞 K)):ℝ) ≤ s ∧
          ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m) = (b:ZMod m))} × torsion K) //
          Ideal.absNorm a.1.1.1 = i} := ⟨fun a ↦ hib (by rw [← a.2]; exact a.1.1.2.2.2.2)⟩
      exact Equiv.equivOfIsEmpty _ _
  · have:IsEmpty {I : (Ideal (𝓞 K))⁰ // (J:Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
        (I:Ideal (𝓞 K)) ∧ (Ideal.absNorm (I:Ideal (𝓞 K)):ℝ) ≤ s ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m) = (b:ZMod m))} :=
      ⟨fun I ↦ absurd I.2.2.2.1 (not_le.mpr (lt_of_lt_of_le hs (Nat.cast_nonneg _)))⟩
    have:IsEmpty {a:idealSet K J // mixedEmbedding.norm (a:mixedSpace K) ≤ s ∧
        ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))} :=
      ⟨fun a ↦ absurd a.2.1 (not_le.mpr (lt_of_lt_of_le hs (mixedEmbedding.norm_nonneg _)))⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty, zero_mul]
private theorem ex_ct_cell_err_explicit {ι:Type*} [Fintype ι]
    (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m:ℕ) (hm : (m:ℝ) ≠ 0) (D₀:Set (ι → ℝ))
    (hbdd:Bornology.IsBounded D₀) (hmeas:MeasurableSet D₀)
    (hlip : ∃ (m:ℕ) (M:ℝ≥0) (φ:Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier D₀ ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    {κ:Type*} [Finite κ] (g:κ → ι) (s:Finset κ) :
    ∃ C:ℝ, ∀ ξ:ι → ℝ, ∀ t:ℝ, 1 ≤ t →
      |(Nat.card ↑((ξ +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m:ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ ι)):Set (ι → ℝ)))) ∩
            t • (D₀ ∩ {y:ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})):ℝ)
          - (MeasureTheory.volume.real
              (D₀ ∩ {y:ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})
              / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m:ℝ) hm).trans T
                : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))|)
              * t ^ (Fintype.card ι)|
        ≤ C * t ^ (Fintype.card ι - 1:ℕ) := by
  classical
  have:Fintype κ := Fintype.ofFinite κ
  set T' : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := (LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m:ℝ) hm).trans T
  set Ds:Set (ι → ℝ) :=
    D₀ ∩ {y:ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))}
  have hDsbdd:Bornology.IsBounded Ds := hbdd.subset Set.inter_subset_left
  have hOclosed:IsClosed {y:ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))} := by
    classical
    rw [ofPred_and]
    refine IsClosed.inter ?_ ?_
    · have h : {y:ι → ℝ | ∀ k ∈ s, y (g k) ≤ 0} = ⋂ k ∈ s, {y:ι → ℝ | y (g k) ≤ 0} := by
        ext y; simp
      rw [h]
      exact isClosed_biInter (fun k _ ↦ isClosed_le (continuous_apply (g k)) continuous_const)
    · have h : {y:ι → ℝ | ∀ k ∉ s, 0 ≤ y (g k)}
          = ⋂ k ∈ (sᶜ:Finset κ), {y:ι → ℝ | 0 ≤ y (g k)} := by ext y; simp
      rw [h]
      exact isClosed_biInter (fun k _ ↦ isClosed_le continuous_const (continuous_apply (g k)))
  have hDsmeas:MeasurableSet Ds := hmeas.inter hOclosed.measurableSet
  exact ex_ct_coset_inter_smul_sub_volume_mul_rpow_le T' Ds hDsbdd hDsmeas
    (ex_frontier_cover_inter_orthant g s D₀ hbdd hlip)
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem ex_int_coord_mem {K:Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT:T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    {x:mixedSpace K} (hx:x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
    (i:index K) :
    ∃ n:ℤ, (T.symm ((mixedEmbedding.stdBasis K).equivFunL x)) i = (n:ℝ) := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  have hmem:Φ x ∈ T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K)))) := by
    rw [hT]; exact ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hveq⟩ := hmem
  have hsymm:T.symm (Φ x) = v := by rw [← hveq, LinearEquiv.symm_apply_apply]
  rw [hsymm]
  exact (mem_span_int_basisFun_iff v).mp hv i
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem sub_mem_nsmul_coord_eq {K:Type*} [Field K] [NumberField K]
    (m:ℕ) (J : (Ideal (𝓞 K))⁰) (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT:T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    {x₁ x₂:mixedSpace K}
    (hx₁:x₁ ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
    (hx₂:x₂ ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
    (hcos : ∀ i, ((round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL x₁)) i):ZMod m)) =
      ((round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL x₂)) i):ZMod m))) :
    x₁ - x₂ ∈
      (m:ℝ) • (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J):Set (mixedSpace K)) := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  choose n₁ hn₁ using ex_int_coord_mem J T hT hx₁
  choose n₂ hn₂ using ex_int_coord_mem J T hT hx₂
  rw [← hΦ] at hn₁ hn₂
  have hround : ∀ (x:mixedSpace K) (n:index K → ℤ),
      (∀ i, (T.symm (Φ x)) i = (n i:ℝ)) →
        ∀ i, round ((T.symm (Φ x)) i) = n i := fun x n h i ↦ by
    rw [h i, round_intCast]
  have hdvd : ∀ i, (m:ℤ) ∣ (n₁ i - n₂ i) := fun i ↦ by
    have h := hcos i
    rw [hround x₁ n₁ hn₁ i, hround x₂ n₂ hn₂ i] at h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact h
  choose p hp using hdvd
  have hdiff:T.symm (Φ x₁) - T.symm (Φ x₂) = (m:ℝ) • (fun i ↦ (p i:ℝ)) := by
    funext i
    rw [Pi.sub_apply, Pi.smul_apply, hn₁ i, hn₂ i, smul_eq_mul]
    have hZ : (n₁ i - n₂ i:ℤ) = (m:ℤ) * p i := hp i
    have : (n₁ i:ℝ) - (n₂ i:ℝ) = (m:ℝ) * (p i:ℝ) := by exact_mod_cast hZ
    linarith
  have hpmem : (fun i ↦ (p i:ℝ)) ∈ span ℤ (Set.range (Pi.basisFun ℝ (index K))) :=
    (mem_span_int_basisFun_iff _).mpr (fun i ↦ ⟨p i, rfl⟩)
  have hTp:T (fun i ↦ (p i:ℝ)) ∈ Φ '' (mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K J):Set (mixedSpace K)) := by
    rw [← hT]; exact ⟨_, hpmem, rfl⟩
  obtain ⟨z, hzmem, hzeq⟩ := hTp
  refine ⟨z, hzmem, ?_⟩
  have hkey:Φ (x₁ - x₂) = Φ ((m:ℝ) • z) := by
    rw [map_sub, map_smul]
    have h1:Φ x₁ - Φ x₂ = T (T.symm (Φ x₁) - T.symm (Φ x₂)) := by
      rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [h1, hdiff, map_smul, hzeq]
  exact (Φ.injective hkey).symm
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem norm_zmod_emb_sub_mem {K:Type*} [Field K] [NumberField K]
    (m:ℕ) (J : (Ideal (𝓞 K))⁰) (x y:𝓞 K)
    (hsub:mixedEmbedding K (x:K) - mixedEmbedding K (y:K) ∈
      (m:ℝ) • (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J):Set (mixedSpace K))) :
    ((Algebra.norm ℤ x:ℤ):ZMod m) = ((Algebra.norm ℤ y:ℤ):ZMod m) := by
  obtain ⟨v, hv, hveq⟩ := hsub
  simp only at hveq
  rw [SetLike.mem_coe, mem_idealLattice] at hv
  obtain ⟨yK, hyK, hyeq⟩ := hv
  simp only [FractionalIdeal.coe_mk0] at hyK
  obtain ⟨w, _, hweq⟩ := hyK
  rw [Algebra.linearMap_apply] at hweq
  have hkey:mixedEmbedding K ((x - y:𝓞 K):K)
      = mixedEmbedding K (((m:𝓞 K) * w:𝓞 K):K) := by
    push_cast
    rw [map_sub, ← hveq, ← hyeq, ← hweq, Nat.cast_smul_eq_nsmul, ← map_nsmul]
    congr 1
    rw [nsmul_eq_mul]
  have hxy:x - y = (m:𝓞 K) * w :=
    RingOfIntegers.coe_injective (K := K) ((mixedEmbedding_injective K) hkey)
  have hx:x = y + (m:𝓞 K) * w := by linear_combination hxy
  rw [hx]
  exact natCast_algebraNorm_add_nsmul_mul m y w
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem mixedEmbedding_preimageOfMemIntegerSet_idealSetMap {K:Type*} [Field K]
    [NumberField K] (J : (Ideal (𝓞 K))⁰) (a:idealSet K J) :
    mixedEmbedding K ((preimageOfMemIntegerSet (idealSetMap K J a):𝓞 K):K) =
      (a:mixedSpace K) := by
  rw [mixedEmbedding_preimageOfMemIntegerSet, idealSetMap_apply]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace in
private theorem res_iff_signed_on_orthant {K:Type*} [Field K] [NumberField K]
    (m b:ℕ) (J : (Ideal (𝓞 K))⁰) (a:idealSet K J)
    (s:Finset {w:InfinitePlace K // IsReal w})
    (hneg : ∀ w ∈ s, (a:mixedSpace K).1 w < 0)
    (hpos : ∀ w ∉ s, 0 < (a:mixedSpace K).1 w) :
    ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m)) ↔
      (((-1) ^ s.card * (Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J a):𝓞 K):ℤ) :
        ℤ):ZMod m) = (b:ZMod m) := by
  set gen:𝓞 K := (preimageOfMemIntegerSet (idealSetMap K J a):𝓞 K)
  have hema:mixedEmbedding K (gen:K) = (a:mixedSpace K) :=
    mixedEmbedding_preimageOfMemIntegerSet_idealSetMap J a
  have hsign := natAbs_norm_neg_one_pow_mul_norm gen s
    (fun w hw ↦ by rw [hema]; exact hneg w hw) (fun w hw ↦ by rw [hema]; exact hpos w hw)
  have hRes:intNorm (idealSetEquiv K J a).val = (Algebra.norm ℤ gen).natAbs := rfl
  have hcast : ((intNorm (idealSetEquiv K J a).val:ℕ):ZMod m) =
      (((-1) ^ s.card * (Algebra.norm ℤ gen:ℤ):ℤ):ZMod m) := by
    rw [hRes, ← hsign, Int.cast_natCast]
  rw [hcast]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem mem_coset_iff_cos_eq {K:Type*} [Field K] [NumberField K]
    (m:ℕ) [NeZero m] (hm : (m:ℝ) ≠ 0) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT:T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (k:index K → ZMod m) {x:mixedSpace K}
    (hx:x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) :
    (mixedEmbedding.stdBasis K).equivFunL x ∈
        ((T (fun i ↦ ((k i).val:ℝ)):index K → ℝ) +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ)))) ↔
      (∀ i, ((round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL x)) i):ZMod m)) = k i) := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  choose n hn using ex_int_coord_mem J T hT hx
  rw [← hΦ] at hn
  have hround : ∀ i, round ((T.symm (Φ x)) i) = n i := fun i ↦ by rw [hn i, round_intCast]
  simp only [hround, Set.mem_vadd_set, Set.mem_image, SetLike.mem_coe]
  have hgoal : (∀ i, ((n i:ZMod m)) = k i) ↔ (∀ i, (m:ℤ) ∣ (n i - (k i).val)) := by
    refine forall_congr' fun i ↦ ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  rw [hgoal]
  have hkey : ∀ p:index K → ℤ,
      (T ((fun i ↦ ((k i).val:ℝ)) + (m:ℝ) • (fun i ↦ (p i:ℝ))) = Φ x) ↔
        (∀ i, n i = (k i).val + (m:ℤ) * p i) := fun p ↦ by
    rw [← (LinearEquiv.eq_symm_apply T)]
    constructor
    · intro heq i
      have hc := congrFun heq i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hn i] at hc
      have : (n i:ℝ) = ((k i).val + (m:ℤ) * p i:ℤ) := by push_cast; linarith
      exact_mod_cast this
    · intro h
      funext i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hn i]
      have := h i; push_cast [this]; ring
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, hweq⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, vadd_eq_add, ← map_add] at hweq
    rw [mem_span_int_basisFun_iff] at hv
    choose p hp using hv
    have hpp:v = (fun i ↦ (p i:ℝ)) := funext hp
    rw [hpp] at hweq
    exact fun i ↦ ⟨p i, by rw [(hkey p).mp hweq i]; ring⟩
  · intro h
    choose p hp using h
    refine ⟨(LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T (fun i ↦ (p i:ℝ)),
      ⟨_, (mem_span_int_basisFun_iff _).mpr (fun i ↦ ⟨p i, rfl⟩), rfl⟩, ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, vadd_eq_add, ← map_add]
    exact (hkey p).mpr fun i ↦ by have := hp i; lia
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace in
private theorem realComponent_ne_z_mem_cone {K:Type*} [Field K] [NumberField K]
    {x:mixedSpace K} (hx:x ∈ fundamentalCone K) (w : {w:InfinitePlace K // IsReal w}) :
    x.1 w ≠ 0 := fun h ↦ by
  have hp := fundamentalCone.normAtPlace_pos_of_mem hx w.1
  rw [mixedEmbedding.normAtPlace_apply_of_isReal w.2] at hp
  simp [h] at hp
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
private theorem mem_smul_cell_iff_norm_filter_eq {K:Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (s:Finset {w:InfinitePlace K // IsReal w}) {t:ℝ} (ht : 1 ≤ t)
    {x:mixedSpace K} (hx:x ∈ idealSet K J) :
    (mixedEmbedding.stdBasis K).equivFunL x ∈ t • ((mixedEmbedding.stdBasis K).equivFunL ''
        (normLeOne K) ∩ {y:index K → ℝ |
          (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))}) ↔
      (mixedEmbedding.norm x ≤ t ^ Module.finrank ℚ K ∧
        Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦ x.1 w < 0) = s) := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  set d := Module.finrank ℚ K
  have hΦreal : ∀ (x:mixedSpace K) (w : {w:InfinitePlace K // IsReal w}),
      Φ x (Sum.inl w) = x.1 w := fun x w ↦ by
    rw [hΦ, Module.Basis.equivFunL_apply, mixedEmbedding.stdBasis_apply_isReal]
  have hcone : {x:mixedSpace K | x ∈ fundamentalCone K ∧ mixedEmbedding.norm x ≤ t ^ d}
      = t • normLeOne K := cone_normLe_smul_unitBall ht
  have ht0:t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have htinv : (0:ℝ) < t⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos ht)
  have himg:Φ '' (t • normLeOne K) = t • (Φ '' normLeOne K) :=
    Set.image_smul_comm Φ t _ (fun b ↦ map_smul Φ t b)
  have hnz : ∀ x ∈ t • normLeOne K, ∀ w : {w:InfinitePlace K // IsReal w}, x.1 w ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩ w
    exact realComponent_ne_z_mem_cone (smul_mem_of_mem hz.1 ht0) w
  rw [Set.smul_set_inter₀ ht0, Set.mem_inter_iff, ← himg]
  constructor
  · rintro ⟨hmem, horth⟩
    rw [Set.mem_image] at hmem
    obtain ⟨z, hz, hzeq⟩ := hmem
    have hxcone:x ∈ t • normLeOne K := by rwa [Φ.injective hzeq] at hz
    have hnorm:x ∈ {x | x ∈ fundamentalCone K ∧ mixedEmbedding.norm x ≤ t ^ d} := by
      rw [hcone]; exact hxcone
    refine ⟨hnorm.2, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht0] at horth
    obtain ⟨hneg, hpos⟩ := horth
    refine ⟨fun hlt ↦ ?_, fun hw ↦ ?_⟩
    · by_contra hws
      have h2 := hpos w hws
      rw [Pi.smul_apply, smul_eq_mul, hΦreal] at h2
      nlinarith [h2, htinv, hlt]
    · have h2 := hneg w hw
      rw [Pi.smul_apply, smul_eq_mul, hΦreal] at h2
      rcases lt_or_gt_of_ne (hnz x hxcone w) with h | h
      · exact h
      · nlinarith [h2, htinv, h]
  · rintro ⟨hnorm, horth⟩
    have hxcone:x ∈ t • normLeOne K := by rw [← hcone]; exact ⟨hx.1, hnorm⟩
    refine ⟨⟨x, hxcone, rfl⟩, ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht0]
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, hΦreal]
      have hlt:x.1 w < 0 := by
        have:w ∈ Finset.univ.filter (fun w ↦ x.1 w < 0) := horth ▸ hw
        simpa using this
      nlinarith [hlt, htinv]
    · rw [Pi.smul_apply, smul_eq_mul, hΦreal]
      have hxw : ¬ x.1 w < 0 := fun hlt ↦ hw (by
        have:w ∈ Finset.univ.filter (fun w ↦ x.1 w < 0) := by simpa using hlt
        rwa [horth] at this)
      nlinarith [not_lt.mp hxw, htinv]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Classical in
private theorem mem_idealSet_chart_mem_smul_cell {K:Type*} [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) {t:ℝ} (ht0:t ≠ 0) {Os:Set (index K → ℝ)}
    {y:index K → ℝ} {z:mixedSpace K}
    (hzlat:z ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K I))
    (hzeq : (mixedEmbedding.stdBasis K).equivFunL z = y)
    (hregion:y ∈ t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os)) :
    z ∈ idealSet K I := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  have himg:Φ '' (t • normLeOne K) = t • (Φ '' normLeOne K) :=
    Set.image_smul_comm Φ t _ (fun b ↦ map_smul Φ t b)
  obtain ⟨hmem, _⟩ := (by rwa [Set.smul_set_inter₀ ht0, Set.mem_inter_iff] at hregion :
    y ∈ t • (Φ '' normLeOne K) ∧ y ∈ t • Os)
  rw [← himg, Set.mem_image] at hmem
  obtain ⟨z', hz', hz'eq⟩ := hmem
  have hzn:z ∈ t • normLeOne K := by
    rw [show z = z' from Φ.injective (by rw [hz'eq, hzeq])]; exact hz'
  exact ⟨(by obtain ⟨z'', hz'', rfl⟩ := hzn; exact smul_mem_of_mem hz''.1 ht0), hzlat⟩
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
private theorem ct_fibre_ct_cell {K:Type*} [Field K] [NumberField K]
    (m:ℕ) [NeZero m] (hm : (m:ℝ) ≠ 0) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT:T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (s:Finset {w:InfinitePlace K // IsReal w}) (k:index K → ZMod m)
    {t:ℝ} (ht : 1 ≤ t) :
    Nat.card {a:idealSet K J // mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
        (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
          (a:mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
          (a:mixedSpace K))) i):ZMod m)) = k}
    = Nat.card ↑(((T (fun i ↦ ((k i).val:ℝ)):index K → ℝ) +ᵥ
        (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T) ''
          (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ)))) ∩
        t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
          {y:index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})) := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  set d := Module.finrank ℚ K
  set f : {a:idealSet K J // mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ d ∧
      (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
        (a:mixedSpace K).1 w < 0) = s) ∧
      (fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k} → (index K → ℝ) :=
    fun a ↦ Φ (a.1:mixedSpace K) with hf
  have hfinj:Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (Φ.injective h))
  have ht0:t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  set Os:Set (index K → ℝ) :=
    {y:index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))} with hOs
  have hreg : ∀ x:mixedSpace K, x ∈ idealSet K J →
      (Φ x ∈ t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os) ↔
        (mixedEmbedding.norm x ≤ t ^ d ∧
          Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦ x.1 w < 0) = s)) :=
    fun x hx ↦ mem_smul_cell_iff_norm_filter_eq J s ht hx
  have hsub : ((T (fun i ↦ ((k i).val:ℝ)):index K → ℝ) +ᵥ
      (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T) ''
        (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))))
      ⊆ (Φ '' (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)):Set (index K → ℝ)) := by
    rw [← hT]
    rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, vadd_eq_add]
    rw [← map_add]
    refine ⟨_, ?_, rfl⟩
    refine add_mem ((mem_span_int_basisFun_iff _).mpr (fun i ↦ ⟨(k i).val, rfl⟩)) ?_
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hv _
  have hset:Set.range f =
      (((T (fun i ↦ ((k i).val:ℝ)):index K → ℝ) +ᵥ
        (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T) ''
          (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ)))) ∩
        t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os)) := by
    ext y
    simp only [hf, Set.mem_range, Subtype.exists, Set.mem_inter_iff]
    constructor
    · rintro ⟨a, ha, hP, rfl⟩
      refine ⟨(mem_coset_iff_cos_eq m hm J T hT k ha.2).mpr (fun i ↦ congrFun hP.2.2 i), ?_⟩
      exact hreg a ha |>.mpr ⟨hP.1, hP.2.1⟩
    · rintro ⟨hcoset, hregion⟩
      obtain ⟨z, hzlat, hzeq⟩ := hsub hcoset
      have hzcone:z ∈ idealSet K J :=
        mem_idealSet_chart_mem_smul_cell J ht0 hzlat hzeq hregion
      refine ⟨z, hzcone, ⟨?_, ?_, ?_⟩, hzeq⟩
      · exact (hreg z hzcone |>.mp (by rw [hzeq]; exact hregion)).1
      · exact (hreg z hzcone |>.mp (by rw [hzeq]; exact hregion)).2
      · funext i
        exact (mem_coset_iff_cos_eq m hm J T hT k hzcone.2).mp (by rw [hzeq]; exact hcoset) i
  rw [← Nat.card_range_of_injective hfinj, hset]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
private theorem res_fibre_const_aux {K:Type*} [Field K] [NumberField K]
    (m:ℕ) (b:ℕ) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT:T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (s:Finset {w:InfinitePlace K // IsReal w}) (k:index K → ZMod m)
    (a a':idealSet K J)
    (horth:Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
      (a:mixedSpace K).1 w < 0) = s)
    (hcos : (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
      (a:mixedSpace K))) i):ZMod m)) = k)
    (horth':Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
      (a':mixedSpace K).1 w < 0) = s)
    (hcos' : (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
      (a':mixedSpace K))) i):ZMod m)) = k) :
    (((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m)) ↔
      ((intNorm (idealSetEquiv K J a').val:ZMod m) = (b:ZMod m))) := by
  classical
  have hsign : ∀ c:idealSet K J,
      Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
        (c:mixedSpace K).1 w < 0) = s →
      (((intNorm (idealSetEquiv K J c).val:ZMod m) = (b:ZMod m)) ↔
        (((-1) ^ s.card *
          (Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J c):𝓞 K):ℤ):ℤ) :
          ZMod m) = (b:ZMod m)) := by
    intro c hc
    refine res_iff_signed_on_orthant m b J c s (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · have:w ∈ Finset.univ.filter (fun w ↦ (c:mixedSpace K).1 w < 0) := hc ▸ hw
      simpa using this
    · have hcw : (c:mixedSpace K).1 w ≠ 0 :=
        realComponent_ne_z_mem_cone c.2.1 w
      have hge : ¬ (c:mixedSpace K).1 w < 0 := fun hlt ↦ hw (by
        have:w ∈ Finset.univ.filter (fun w ↦ (c:mixedSpace K).1 w < 0) := by simpa using hlt
        rwa [hc] at this)
      exact lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hcw)
  rw [hsign a horth, hsign a' horth']
  have hnormeq : ((Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J a):𝓞 K):ℤ) :
        ZMod m) =
      ((Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J a'):𝓞 K):ℤ):ZMod m) := by
    refine norm_zmod_emb_sub_mem m J _ _ ?_
    rw [mixedEmbedding_preimageOfMemIntegerSet_idealSetMap J a,
      mixedEmbedding_preimageOfMemIntegerSet_idealSetMap J a']
    exact sub_mem_nsmul_coord_eq m J T hT a.2.2 a'.2.2 (fun i ↦ by
      rw [congrFun hcos i, congrFun hcos' i])
  push_cast
  rw [hnormeq]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
private theorem ex_ct_res_fibre_err_explicit {K:Type*} [Field K]
    [NumberField K] (m:ℕ) [NeZero m] (hm : (m:ℝ) ≠ 0) (b:ℕ) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT:T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (hcov : ∃ (mc:ℕ) (M:ℝ≥0) (φ:Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
        (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (s:Finset {w:InfinitePlace K // IsReal w}) (k:index K → ZMod m) :
    ∃ C:ℝ, ∀ t:ℝ, 1 ≤ t →
      |(Nat.card {a:idealSet K J //
          (mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))) ∧
          (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
            (a:mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a:mixedSpace K))) i):ZMod m)) = k}:ℝ)
          - (if (∃ a:idealSet K J,
              (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
                (a:mixedSpace K).1 w < 0) = s) ∧
              ((fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
                (a:mixedSpace K))) i):ZMod m)) = k) ∧
              ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m)))
            then MeasureTheory.volume.real
              ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
                {y:index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})
              / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T
                : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
            else 0) * t ^ Module.finrank ℚ K|
        ≤ C * t ^ (Module.finrank ℚ K - 1:ℕ) := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  have hcard:Fintype.card (index K) = Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K), mixedEmbedding.finrank]
  have hconst : ∀ a a':idealSet K J,
      Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦ (a:mixedSpace K).1 w < 0)
        = s →
      (fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k →
      Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦ (a':mixedSpace K).1 w < 0)
        = s →
      (fun i ↦ (round ((T.symm (Φ (a':mixedSpace K))) i):ZMod m)) = k →
      (((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m)) ↔
        ((intNorm (idealSetEquiv K J a').val:ZMod m) = (b:ZMod m))) :=
    fun a a' h1 h2 h3 h4 ↦ res_fibre_const_aux m b J T hT s k a a' h1 h2 h3 h4
  by_cases hQ : ∃ a:idealSet K J,
      (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
        (a:mixedSpace K).1 w < 0) = s) ∧
      ((fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k) ∧
      ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))
  · obtain ⟨a₀, horth₀, hcos₀, hres₀⟩ := hQ
    obtain ⟨cellC, hcell⟩ := ex_ct_cell_err_explicit T m hm
      (Φ '' (normLeOne K)) (Φ.lipschitz.isBounded_image (isBounded_normLeOne K))
      ((Φ.toHomeomorph.toMeasurableEquiv).measurableSet_image.mpr (measurableSet_normLeOne K))
      hcov (Sum.inl : {w:InfinitePlace K // IsReal w} → index K) s
    refine ⟨cellC, fun t ht ↦ ?_⟩
    rw [if_pos ⟨a₀, horth₀, hcos₀, hres₀⟩]
    have hfibre:Nat.card {a:idealSet K J //
        (mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
          ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))) ∧
        (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
          (a:mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k}
        = Nat.card {a:idealSet K J //
          mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
          (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
            (a:mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
      constructor
      · rintro ⟨⟨hn, _⟩, ho, hc⟩; exact ⟨hn, ho, hc⟩
      · rintro ⟨hn, ho, hc⟩
        exact ⟨⟨hn, (hconst a a₀ ho hc horth₀ hcos₀).mpr hres₀⟩, ho, hc⟩
    rw [hfibre, ct_fibre_ct_cell m hm J T hT s k ht]
    have hpow1:t ^ Module.finrank ℚ K = t ^ Fintype.card (index K) := by rw [hcard]
    have hpow2:t ^ (Module.finrank ℚ K - 1:ℕ) = t ^ (Fintype.card (index K) - 1:ℕ) := by
      rw [hcard]
    rw [hpow1, hpow2]
    exact hcell (T (fun i ↦ ((k i).val:ℝ))) t ht
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [if_neg hQ]
    have hempty:IsEmpty {a:idealSet K J //
        (mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
          ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))) ∧
        (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
          (a:mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k} :=
      ⟨fun a ↦ hQ ⟨a.1, a.2.2.1, a.2.2.2, a.2.1.2⟩⟩
    simp [Nat.card_of_isEmpty]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
private theorem ex_ct_res_fibre_err {K:Type*} [Field K] [NumberField K]
    (m:ℕ) [NeZero m] (hm : (m:ℝ) ≠ 0) (b:ℕ) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT:T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (hcov : ∃ (mc:ℕ) (M:ℝ≥0) (φ:Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
        (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (s:Finset {w:InfinitePlace K // IsReal w}) (k:index K → ZMod m) :
    ∃ L C:ℝ, ∀ t:ℝ, 1 ≤ t →
      |(Nat.card {a:idealSet K J //
          (mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))) ∧
          (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
            (a:mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a:mixedSpace K))) i):ZMod m)) = k}:ℝ) - L * t ^ Module.finrank ℚ K|
        ≤ C * t ^ (Module.finrank ℚ K - 1:ℕ) := by
  obtain ⟨C, hC⟩ := ex_ct_res_fibre_err_explicit m hm b J T hT hcov s k
  exact ⟨if (∃ a:idealSet K J,
      (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
        (a:mixedSpace K).1 w < 0) = s) ∧
      ((fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
        (a:mixedSpace K))) i):ZMod m)) = k) ∧
      ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m)))
    then MeasureTheory.volume.real
      ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
        {y:index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})
      / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T
        : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
    else 0, C, hC⟩
open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Units in
private theorem fin_idealSet_norm_le {K:Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (s:ℝ) :
    Finite {a:idealSet K J // mixedEmbedding.norm (a:mixedSpace K) ≤ s} := by
  classical
  have:Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ ⌊s⌋₊} :=
    (Ideal.finite_setOfPred_absNorm_le₀ ⌊s⌋₊).to_subtype
  refine Finite.of_injective (β := {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ ⌊s⌋₊} ×
      torsion K) (fun a ↦ ⟨⟨(integerSetEquiv K (idealSetMap K J a.1)).1.1, ?_⟩,
    (integerSetEquiv K (idealSetMap K J a.1)).2⟩) ?_
  · have hnorm:Ideal.absNorm ((integerSetEquiv K (idealSetMap K J a.1)).1.1:Ideal (𝓞 K))
        = intNorm (idealSetMap K J a.1) := by
      rw [integerSetEquiv_apply_fst, intNorm, absNorm_span_singleton]
    rw [hnorm]
    refine Nat.le_floor ?_
    rw [intNorm_coe, idealSetMap_apply]
    exact a.2
  · intro a a' h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    have:integerSetEquiv K (idealSetMap K J a.1) = integerSetEquiv K (idealSetMap K J a'.1) :=
      Prod.ext (Subtype.ext h.1) h.2
    have h2:idealSetMap K J a.1 = idealSetMap K J a'.1 := (integerSetEquiv K).injective this
    exact Subtype.ext (Subtype.ext (by
      have := congrArg (Subtype.val) h2; simpa [idealSetMap_apply] using this))
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
private theorem ct_idealSet_res_sum_cell {K:Type*} [Field K] [NumberField K]
    (m:ℕ) [NeZero m] (b:ℕ) (I₀ : (Ideal (𝓞 K))⁰)
    (Tc : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) (S:ℝ) :
    Nat.card {a:idealSet K I₀ // mixedEmbedding.norm (a:mixedSpace K) ≤ S ∧
        ((intNorm (idealSetEquiv K I₀ a).val:ZMod m) = (b:ZMod m))}
      = ∑ p:Finset {w:NumberField.InfinitePlace K // NumberField.InfinitePlace.IsReal w} ×
          (index K → ZMod m),
        Nat.card {a:idealSet K I₀ //
          (mixedEmbedding.norm (a:mixedSpace K) ≤ S ∧
            ((intNorm (idealSetEquiv K I₀ a).val:ZMod m) = (b:ZMod m))) ∧
          (Finset.univ.filter (fun w : {w:NumberField.InfinitePlace K //
            NumberField.InfinitePlace.IsReal w} ↦ (a:mixedSpace K).1 w < 0) = p.1) ∧
          (fun i ↦ (round ((Tc.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a:mixedSpace K))) i):ZMod m)) = p.2} := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  let cls : {a:idealSet K I₀ // mixedEmbedding.norm (a:mixedSpace K) ≤ S ∧
      ((intNorm (idealSetEquiv K I₀ a).val:ZMod m) = (b:ZMod m))} →
      Finset {w:NumberField.InfinitePlace K // NumberField.InfinitePlace.IsReal w} ×
        (index K → ZMod m) :=
    fun a ↦ (Finset.univ.filter (fun w ↦ (a.1:mixedSpace K).1 w < 0),
      fun i ↦ (round ((Tc.symm (Φ (a.1:mixedSpace K))) i):ZMod m))
  have hfinbase:Finite {a:idealSet K I₀ //
      mixedEmbedding.norm (a:mixedSpace K) ≤ S} :=
    fin_idealSet_norm_le I₀ _
  have : ∀ p:Finset {w:NumberField.InfinitePlace K //
      NumberField.InfinitePlace.IsReal w} × (index K → ZMod m),
      Finite {a:idealSet K I₀ //
        (mixedEmbedding.norm (a:mixedSpace K) ≤ S ∧
          ((intNorm (idealSetEquiv K I₀ a).val:ZMod m) = (b:ZMod m))) ∧
        (Finset.univ.filter (fun w : {w:NumberField.InfinitePlace K //
          NumberField.InfinitePlace.IsReal w} ↦ (a:mixedSpace K).1 w < 0) = p.1) ∧
        (fun i ↦ (round ((Tc.symm (Φ (a:mixedSpace K))) i):ZMod m)) = p.2} := fun p ↦
    Finite.of_injective (fun a ↦ (⟨a.1, a.2.1.1⟩ : {a:idealSet K I₀ //
      mixedEmbedding.norm (a:mixedSpace K) ≤ S}))
      (fun x y h ↦ Subtype.ext (by simpa using h))
  rw [← Nat.card_sigma]
  refine Nat.card_congr ((Equiv.sigmaFiberEquiv cls).symm.trans (Equiv.sigmaCongrRight fun p ↦
    ?_))
  exact {
    toFun := fun a ↦ ⟨a.1.1, ⟨a.1.2, by
        have := a.2; simp only [cls, Prod.ext_iff] at this; exact ⟨this.1, this.2⟩⟩⟩
    invFun := fun a ↦ ⟨⟨a.1, a.2.1⟩, by simp only [cls, Prod.ext_iff]; exact ⟨a.2.2.1, a.2.2.2⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
private theorem ct_res_sum_bound_aux {K:Type*} [Field K] [NumberField K]
    (m:ℕ) [NeZero m] (b:ℕ) (I₀ : (Ideal (𝓞 K))⁰)
    (Tc : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) (S:ℝ) (hS : 1 ≤ S)
    (Lc Cc:Finset {w:InfinitePlace K // IsReal w} × (index K → ZMod m) → ℝ)
    (hcell : ∀ (p:Finset {w:InfinitePlace K // IsReal w} × (index K → ZMod m)) (tN:ℝ),
      1 ≤ tN →
      |(Nat.card {a:idealSet K I₀ //
          (mixedEmbedding.norm (a:mixedSpace K) ≤ tN ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K I₀ a).val:ZMod m) = (b:ZMod m))) ∧
          (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
            (a:mixedSpace K).1 w < 0) = p.1) ∧
          (fun i ↦ (round ((Tc.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a:mixedSpace K))) i):ZMod m)) = p.2}:ℝ) - Lc p * tN ^ Module.finrank ℚ K|
        ≤ Cc p * tN ^ (Module.finrank ℚ K - 1:ℕ)) :
    |(Nat.card {a:idealSet K I₀ // mixedEmbedding.norm (a:mixedSpace K) ≤ S ∧
        ((intNorm (idealSetEquiv K I₀ a).val:ZMod m) = (b:ZMod m))}:ℝ)
        - (∑ p, Lc p) * S|
      ≤ (∑ p, Cc p) * S ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  classical
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  have hdne : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  set tN:ℝ := S ^ ((d:ℝ)⁻¹) with htN
  have hs0 : (0:ℝ) < S := lt_of_lt_of_le one_pos hS
  have htN1 : 1 ≤ tN := Real.one_le_rpow hS (by positivity)
  have htNd:tN ^ d = S := by
    rw [htN, ← Real.rpow_natCast (S ^ ((d:ℝ)⁻¹)) d, ← Real.rpow_mul hs0.le,
      inv_mul_cancel₀ hdne, Real.rpow_one]
  have htNd1:tN ^ (d - 1:ℕ) = S ^ (1 - (d:ℝ)⁻¹) := by
    have hdcast : ((d - 1:ℕ):ℝ) = (d:ℝ) - 1 := by
      rw [Nat.cast_sub hdpos]; simp
    rw [htN, ← Real.rpow_natCast (S ^ ((d:ℝ)⁻¹)) (d - 1), ← Real.rpow_mul hs0.le, hdcast]
    congr 1
    rw [inv_mul_eq_div, sub_div, div_self hdne, one_div]
  rw [ct_idealSet_res_sum_cell m b I₀ Tc S, Nat.cast_sum]
  have hlead : (∑ p, Lc p) * S = ∑ p, Lc p * tN ^ d := by rw [← Finset.sum_mul, htNd]
  rw [hlead, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbound : (∑ p, Cc p) * S ^ (1 - (d:ℝ)⁻¹) = ∑ p, Cc p * tN ^ (d - 1:ℕ) := by
    simp_rw [htNd1, Finset.sum_mul]
  rw [hbound]
  refine Finset.sum_le_sum (fun p _ ↦ ?_)
  rw [← htNd]
  exact hcell p tN htN1
open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace in
private theorem ex_ct_idealSet_res_le {K:Type*} [Field K] [NumberField K]
    (m:ℕ) [NeZero m] (b:ℕ) (J : (Ideal (𝓞 K))⁰) :
    ∃ κ C':ℝ, ∀ N:ℕ, 1 ≤ N →
      |(Nat.card {a:idealSet K J // mixedEmbedding.norm (a:mixedSpace K) ≤
            ((N * Ideal.absNorm (J:Ideal (𝓞 K)):ℕ):ℝ) ∧
          ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))}:ℝ) - κ * N|
        ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  set NJ := Ideal.absNorm (J:Ideal (𝓞 K)) with hNJdef
  have hNJ : 0 < NJ := absNorm_pos_of_nonZeroDivisors J
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨T, hT⟩ := ex_latticeEquiv_image_idealLattice J
  obtain ⟨mc, M, φ, hφ, hcovraw⟩ := unitBall_frontier_lip_cover_index K
  have hcov : ∃ (mc:ℕ) (M:ℝ≥0) (φ:Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
      (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier (Φ '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1 := ⟨mc, M, φ, hφ, hcovraw⟩
  choose L C hLC using fun p:Finset {w:InfinitePlace K // IsReal w} × (index K → ZMod m) ↦
    ex_ct_res_fibre_err m hm b J T hT hcov p.1 p.2
  refine ⟨(∑ p, L p) * NJ, (∑ p, |C p|) * (NJ:ℝ) ^ (1 - (d:ℝ)⁻¹), fun N hN ↦ ?_⟩
  have hNN1 : 1 ≤ ((N * NJ:ℕ):ℝ) := by
    rw [Nat.one_le_cast]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.mp hN) hNJ.ne')
  have hbase := ct_res_sum_bound_aux m b J T ((N * NJ:ℕ):ℝ) hNN1 L (fun p ↦ |C p|)
    (fun p tN htN ↦ (hLC p tN htN).trans (by gcongr; exact le_abs_self _))
  rw [show (∑ p, L p) * NJ * (N:ℝ) = (∑ p, L p) * ((N * NJ:ℕ):ℝ) by push_cast; ring]
  refine hbase.trans (le_of_eq ?_)
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg N) (Nat.cast_nonneg NJ),
    mul_comm ((N:ℝ) ^ _) ((NJ:ℝ) ^ _), ← mul_assoc]
open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Units in
private theorem ex_ct_dvd_principal_res_err
    {K:Type*} [Field K] [NumberField K] (m:ℕ) [NeZero m] (b:ℕ) (J : (Ideal (𝓞 K))⁰) :
    ∃ κ C':ℝ, ∀ N:ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // (J:Ideal (𝓞 K)) ∣ (I:Ideal (𝓞 K)) ∧
            (IsPrincipal (I:Ideal (𝓞 K)) ∧
            Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J:Ideal (𝓞 K)) ∧
            ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m) = (b:ZMod m)))}:ℝ)
          - κ * N|
        ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  obtain ⟨κ, C', hcore⟩ := ex_ct_idealSet_res_le m b J
  have htors : (0:ℝ) < torsionOrder K :=
    mod_cast (torsionOrder K).pos_of_ne_zero (torsionOrder_ne_zero K)
  refine ⟨κ / torsionOrder K, C' / torsionOrder K, fun N hN ↦ ?_⟩
  set cnt:ℝ := (Nat.card {I : (Ideal (𝓞 K))⁰ // (J:Ideal (𝓞 K)) ∣ (I:Ideal (𝓞 K)) ∧
    (IsPrincipal (I:Ideal (𝓞 K)) ∧
    Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J:Ideal (𝓞 K)) ∧
    ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m) = (b:ZMod m)))}:ℝ) with hcnt
  set cone:ℝ := (Nat.card {a:idealSet K J // mixedEmbedding.norm (a:mixedSpace K) ≤
    ((N * Ideal.absNorm (J:Ideal (𝓞 K)):ℕ):ℝ) ∧
    ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))}:ℝ) with hcone
  have hcount:cnt * torsionOrder K = cone := by
    rw [hcnt, hcone, ← Nat.cast_mul]
    congr 1
    rw [← ct_isPrincipal_dvd_norm_res J m b
      ((N * Ideal.absNorm (J:Ideal (𝓞 K)):ℕ):ℝ)]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun I ↦ by simp only [Nat.cast_le])
  have he : |cnt - κ / torsionOrder K * N| = |cone - κ * N| / torsionOrder K := by
    rw [eq_div_iff htors.ne', ← hcount,
      show cnt * torsionOrder K - κ * N
        = torsionOrder K * (cnt - κ / torsionOrder K * N) by field_simp,
      abs_mul, abs_of_pos htors, mul_comm]
  rw [he, div_le_iff₀ htors]
  calc |cone - κ * N| ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := hcore N hN
    _ = C' / torsionOrder K * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) * torsionOrder K := by
        field_simp
open Ideal in
private theorem ex_ct_norm_res_class_err
    {K:Type*} [Field K] [NumberField K] (c:ℕ) [NeZero c] (a:ZMod c) (C:ClassGroup (𝓞 K)) :
    ∃ κ C':ℝ, ∀ N:ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a) ∧ ClassGroup.mk0 I = C}:ℝ)
          - κ * N|
        ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  classical
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  have hNJ : 0 < Ideal.absNorm (J:Ideal (𝓞 K)) := absNorm_pos_of_nonZeroDivisors J
  have:NeZero (c * Ideal.absNorm (J:Ideal (𝓞 K))) :=
    ⟨Nat.mul_ne_zero (NeZero.ne c) hNJ.ne'⟩
  obtain ⟨κ, C', hκ⟩ := ex_ct_dvd_principal_res_err
    (c * Ideal.absNorm (J:Ideal (𝓞 K))) (a.val * Ideal.absNorm (J:Ideal (𝓞 K))) J
  refine ⟨κ, C', fun N hN ↦ ?_⟩
  rw [ct_principalize c a N C J hJ hNJ]
  exact hκ N hN
private theorem lim_div_top_err {f:ℕ → ℝ} {κ C':ℝ} {d:ℕ}
    (hd : 0 < d) (hbound : ∀ N:ℕ, 1 ≤ N → |f N - κ * N| ≤ C' * (N:ℝ) ^ (1 - (d:ℝ)⁻¹)) :
    Filter.Tendsto (fun N:ℕ ↦ f N / (N:ℝ)) Filter.atTop (nhds κ) := by
  have hdne : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdpos : (0:ℝ) < (d:ℝ)⁻¹ := by positivity
  have hzero:Filter.Tendsto (fun N:ℕ ↦ |C'| * (N:ℝ) ^ (-(d:ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      by
    have h1:Filter.Tendsto (fun x:ℝ ↦ x ^ (-(d:ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hdpos
    have h2:Filter.Tendsto (fun N:ℕ ↦ (N:ℝ) ^ (-(d:ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa using h2.const_mul |C'|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hNne : (N:ℝ) ≠ 0 := hNpos.ne'
  rw [Real.norm_eq_abs, div_sub' hNne, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos,
    mul_comm (N:ℝ) κ]
  refine (hbound N hN).trans ?_
  have hsplit : (N:ℝ) ^ (1 - (d:ℝ)⁻¹) = (N:ℝ) ^ (-(d:ℝ)⁻¹) * (N:ℝ) := by
    rw [show (1:ℝ) - (d:ℝ)⁻¹ = -(d:ℝ)⁻¹ + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [hsplit, ← mul_assoc]
  gcongr
  exact le_abs_self C'
theorem ex_ct_norm_norm_res_err
    (K:Type*) [Field K] [NumberField K] (c:ℕ) [NeZero c] (a:ZMod c) :
    ∃ κ C':ℝ, ∀ N:ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a}:ℝ)
          - κ * N|
        ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  classical
  choose κf C'f hκf using fun C:ClassGroup (𝓞 K) ↦
    ex_ct_norm_res_class_err (K := K) c a C
  refine ⟨∑ C:ClassGroup (𝓞 K), κf C, ∑ C:ClassGroup (𝓞 K), |C'f C|, fun N hN ↦ ?_⟩
  rw [ct_norm_res_sum_class c a N, Nat.cast_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  exact (hκf C N hN).trans (by gcongr; exact le_abs_self _)
private def cntRes (K:Type*) [Field K] [NumberField K] (c:ℕ) (a:ZMod c)
    (N:ℕ):ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
    ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = a}
private theorem ex_lim_cntRes_div (K:Type*) [Field K] [NumberField K]
    (c:ℕ) [NeZero c] (a:ZMod c) :
    ∃ κ:ℝ, Filter.Tendsto (fun N:ℕ ↦ (cntRes K c a N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ) := by
  obtain ⟨κ, C', hκ⟩ := ex_ct_norm_norm_res_err K c a
  exact ⟨κ, lim_div_top_err Module.finrank_pos hκ⟩
open scoped Classical in
private theorem cntRes_density_mem_subgroup {K:Type*} [Field K] [NumberField K]
    {c:ℕ} [NeZero c] {S:Subgroup (ZMod c)ˣ}
    (hF : ∀ χ:S →* ℂˣ, χ ≠ 1 →
      Filter.Tendsto (fun N:ℕ ↦ (∑ s:S, ((χ s:ℂˣ):ℂ) *
          (cntRes K c ((s : (ZMod c)ˣ):ZMod c) N:ℂ)) / (N:ℂ))
        Filter.atTop (nhds 0))
    {a a' : (ZMod c)ˣ} (ha:a ∈ S) (ha':a' ∈ S) {κ κ':ℝ}
    (hκ:Filter.Tendsto (fun N:ℕ ↦ (cntRes K c (a:ZMod c) N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ))
    (hκ':Filter.Tendsto (fun N:ℕ ↦ (cntRes K c (a':ZMod c) N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ')) :
    κ = κ' := by
  choose κf hκf using fun s:S ↦
    ex_lim_cntRes_div K c ((s : (ZMod c)ˣ):ZMod c)
  have hκa:κ = κf ⟨a, ha⟩ := tendsto_nhds_unique hκ (hκf ⟨a, ha⟩)
  have hκa':κ' = κf ⟨a', ha'⟩ := tendsto_nhds_unique hκ' (hκf ⟨a', ha'⟩)
  have hhat : ∀ χ:S →* ℂˣ, χ ≠ 1 →
      ∑ s:S, ((χ s:ℂˣ):ℂ) * (κf s:ℂ) = 0 := by
    intro χ hχ
    refine tendsto_nhds_unique ?_ (hF χ hχ)
    have hsum := tendsto_finsetSum Finset.univ fun s (_:s ∈ Finset.univ) ↦
      ((Complex.continuous_ofReal.tendsto (κf s)).comp (hκf s)).const_mul ((χ s:ℂˣ):ℂ)
    refine hsum.congr fun N ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have hfc : (κf ⟨a, ha⟩ : ℂ) = (κf ⟨a', ha'⟩ : ℂ) :=
    eq_sum_char_mul_z (fun s ↦ (κf s:ℂ)) hhat ⟨a, ha⟩ ⟨a', ha'⟩
  rw [hκa, hκa']
  exact_mod_cast hfc
open scoped Classical in
theorem ex_ct_norm_norm_res_err_unif
    (K:Type*) [Field K] [NumberField K] (c:ℕ) [NeZero c] (S:Subgroup (ZMod c)ˣ)
    (hF : ∀ χ:S →* ℂˣ, χ ≠ 1 →
      Filter.Tendsto (fun N:ℕ ↦ (∑ s:S, ((χ s:ℂˣ):ℂ) *
          (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = ((s : (ZMod c)ˣ):ZMod c)}:ℂ))
          / (N:ℂ))
        Filter.atTop (nhds 0)) :
    ∃ κ C':ℝ, ∀ a ∈ S, ∀ N:ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = (a:ZMod c)}:ℝ)
          - κ * N|
        ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  classical
  choose κf C'f hκf using ex_ct_norm_norm_res_err K c
  choose κlim hκlim using ex_lim_cntRes_div K c
  have hκfeq : ∀ a:ZMod c, κf a = κlim a := fun a ↦
    tendsto_nhds_unique
      (lim_div_top_err Module.finrank_pos (hκf a)) (hκlim a)
  refine ⟨κlim ((1 : (ZMod c)ˣ):ZMod c), ∑ b:ZMod c, |C'f b|, fun a ha N hN ↦ ?_⟩
  have hconst:κlim ((a : (ZMod c)ˣ):ZMod c) = κlim ((1 : (ZMod c)ˣ):ZMod c) :=
    cntRes_density_mem_subgroup hF ha (one_mem S)
      (hκlim ((a : (ZMod c)ˣ):ZMod c)) (hκlim ((1 : (ZMod c)ˣ):ZMod c))
  rw [← hconst, ← hκfeq ((a : (ZMod c)ˣ):ZMod c)]
  refine (hκf ((a : (ZMod c)ˣ):ZMod c) N hN).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  exact (le_abs_self _).trans (Finset.single_le_sum
    (f := fun b ↦ |C'f b|) (fun b _ ↦ abs_nonneg _) (Finset.mem_univ _))
open Ideal in
private def cntCls {K:Type*} [Field K] [NumberField K] (c:ℕ) (y:ZMod c)
    (C:ClassGroup (𝓞 K)) (N:ℕ):ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
    ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = y) ∧ ClassGroup.mk0 I = C}
private theorem ex_lim_cntCls_div {K:Type*} [Field K] [NumberField K]
    (c:ℕ) [NeZero c] (y:ZMod c) (C:ClassGroup (𝓞 K)) :
    ∃ κ:ℝ, Filter.Tendsto (fun N:ℕ ↦ (cntCls c y C N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ) := by
  obtain ⟨κ, C', hκ⟩ := ex_ct_norm_res_class_err (K := K) c y C
  exact ⟨κ, lim_div_top_err Module.finrank_pos hκ⟩
open Ideal in
private theorem lim_cntRes_div_sum_class {K:Type*} [Field K] [NumberField K]
    (c:ℕ) [NeZero c] (y:ZMod c) {κ:ℝ}
    (hκ:Filter.Tendsto (fun N:ℕ ↦ (cntRes K c y N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ))
    (κf:ClassGroup (𝓞 K) → ℝ)
    (hκf : ∀ C, Filter.Tendsto (fun N:ℕ ↦ (cntCls c y C N:ℝ) / (N:ℝ))
      Filter.atTop (nhds (κf C))) :
    κ = ∑ C:ClassGroup (𝓞 K), κf C := by
  refine tendsto_nhds_unique hκ ?_
  have hsum := tendsto_finsetSum Finset.univ fun C (_:C ∈ Finset.univ) ↦ hκf C
  refine hsum.congr fun N ↦ ?_
  rw [cntRes, ct_norm_res_sum_class c y N, Nat.cast_sum, Finset.sum_div]
  rfl
open Ideal in
private def cntClsDvd {K:Type*} [Field K] [NumberField K] (c:ℕ)
    (𝔟 : (Ideal (𝓞 K))⁰) (y:ZMod c) (D:ClassGroup (𝓞 K)) (N:ℕ):ℕ :=
  Nat.card {J : (Ideal (𝓞 K))⁰ // (𝔟:Ideal (𝓞 K)) ∣ (J:Ideal (𝓞 K)) ∧
    ((Ideal.absNorm (J:Ideal (𝓞 K)) ≤ N ∧
      ((Ideal.absNorm (J:Ideal (𝓞 K)):ZMod c)) = y) ∧ ClassGroup.mk0 J = D)}
open Ideal in
private theorem cntCls_dvd {K:Type*} [Field K] [NumberField K] (c:ℕ)
    [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu:IsUnit ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)))
    (x:ZMod c) (C:ClassGroup (𝓞 K)) (N:ℕ) :
    cntCls c x C N =
      cntClsDvd c 𝔟 (x * (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c))
        (C * ClassGroup.mk0 𝔟) (N * Ideal.absNorm (𝔟:Ideal (𝓞 K))) := by
  classical
  have hNb : 0 < Ideal.absNorm (𝔟:Ideal (𝓞 K)) := absNorm_pos_of_nonZeroDivisors 𝔟
  rw [cntCls, cntClsDvd]
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr
    (((Equiv.dvd 𝔟).subtypeEquiv (fun I ↦ ?_)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun J : (Ideal (𝓞 K))⁰ ↦ 𝔟 ∣ J) _))
  have hnorm:absNorm (((Equiv.dvd 𝔟) I : (Ideal (𝓞 K))⁰):Ideal (𝓞 K))
      = absNorm (𝔟:Ideal (𝓞 K)) * absNorm (I:Ideal (𝓞 K)) := by
    simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, _root_.map_mul]
  have hcls:ClassGroup.mk0 ((Equiv.dvd 𝔟) I) = ClassGroup.mk0 I * ClassGroup.mk0 𝔟 := by
    rw [Equiv.dvd_apply, map_mul, mul_comm]
  have hle : (absNorm (((Equiv.dvd 𝔟) I : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)) ≤
      N * absNorm (𝔟:Ideal (𝓞 K))) ↔ (absNorm (I:Ideal (𝓞 K)) ≤ N) := by
    rw [hnorm, mul_comm (absNorm (𝔟:Ideal (𝓞 K))) (absNorm (I:Ideal (𝓞 K))),
      Nat.mul_le_mul_right_iff hNb]
  have hres : (((absNorm (I:Ideal (𝓞 K)):ZMod c)) = x) ↔
      (((absNorm (((Equiv.dvd 𝔟) I : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)):ZMod c)) =
        x * (absNorm (𝔟:Ideal (𝓞 K)):ZMod c)) := by
    rw [hnorm, Nat.cast_mul, mul_comm ((absNorm (𝔟:Ideal (𝓞 K)):ZMod c))
      ((absNorm (I:Ideal (𝓞 K)):ZMod c)), hu.mul_left_inj]
  have hcl : (ClassGroup.mk0 I = C) ↔
      (ClassGroup.mk0 ((Equiv.dvd 𝔟) I) = C * ClassGroup.mk0 𝔟) := by
    rw [hcls, mul_left_inj]
  rw [← hle, ← hres, ← hcl]
private theorem Nat.le_iff_le_mul_div_of_dvd {a m:ℕ} (hm : 0 < m) (hd:m ∣ a) (N:ℕ) :
    a ≤ N ↔ a ≤ m * (N / m) := by
  obtain ⟨k, rfl⟩ := hd
  refine ⟨fun h ↦ ?_, fun h ↦ le_trans h (Nat.mul_div_le N m)⟩
  exact Nat.mul_le_mul_left m ((Nat.le_div_iff_mul_le hm).mpr (by rwa [mul_comm] at h))
open Ideal in
private theorem cntClsDvd_floor_collapse {K:Type*} [Field K]
    [NumberField K] (c:ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰) (y:ZMod c)
    (D:ClassGroup (𝓞 K)) (N:ℕ) :
    cntClsDvd c 𝔟 y D N = cntClsDvd c 𝔟 y D
        (Ideal.absNorm (𝔟:Ideal (𝓞 K)) * (N / Ideal.absNorm (𝔟:Ideal (𝓞 K)))) := by
  classical
  set NB:ℕ := Ideal.absNorm (𝔟:Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  rw [cntClsDvd, cntClsDvd]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun J ↦ and_congr_right fun hb ↦
    and_congr_left fun _ ↦ and_congr_left fun _ ↦
      Nat.le_iff_le_mul_div_of_dvd hNB (map_dvd Ideal.absNorm hb) N)
open Ideal in
private theorem norm_coprime_Coprime_span {K:Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (n:ℕ)
    (hcop:IsCoprime (J:Ideal (𝓞 K)) (Ideal.span {(n:𝓞 K)})) :
    (Ideal.absNorm (J:Ideal (𝓞 K))).Coprime n := by
  by_contra hnc
  obtain ⟨p, hp, hpJ, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  obtain ⟨P, hPmax, hPunder, hPdvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp (J:Ideal (𝓞 K)) hpJ
  have hJP : (J:Ideal (𝓞 K)) ≤ P := Ideal.le_of_dvd hPdvd
  have hpP : (p:𝓞 K) ∈ P := by
    have hpZ : (p:ℤ) ∈ Ideal.under ℤ P := by
      rw [hPunder]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap] at hpZ
    simpa using hpZ
  have hnP : (n:𝓞 K) ∈ P := by
    obtain ⟨k, hk⟩ := hpn
    rw [hk]
    push_cast
    exact Ideal.mul_mem_right _ _ hpP
  have hspanP:Ideal.span {(n:𝓞 K)} ≤ P := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hnP
  have hsupP : (J:Ideal (𝓞 K)) ⊔ Ideal.span {(n:𝓞 K)} ≤ P := sup_le hJP hspanP
  rw [Ideal.isCoprime_iff_sup_eq.mp hcop, top_le_iff] at hsupP
  exact hPmax.ne_top hsupP
open Submodule in
private theorem span_image_basisFun_eq {ι:Type*} [Finite ι] (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    (span ℤ (⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ ι)))):Submodule ℤ (ι → ℝ))
      = span ℤ (Set.range ((Pi.basisFun ℝ ι).map T)) := by
  have h1 : (⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ ι))):Set (ι → ℝ))
      = ↑(span ℤ (⇑T '' Set.range (Pi.basisFun ℝ ι)):Submodule ℤ (ι → ℝ)) :=
    map_span_int_linearEquiv T (Set.range (Pi.basisFun ℝ ι))
  rw [h1, span_coe_eq_restrictScalars, Submodule.restrictScalars_self]
  congr 1
  rw [Module.Basis.coe_map, Set.range_comp]
open Submodule in
private theorem covolume_image_basisFun_abs_det {ι:Type*} [Fintype ι]
    (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    ZLattice.covolume (span ℤ (Set.range ((Pi.basisFun ℝ ι).map T)):Submodule ℤ (ι → ℝ))
      = |LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| := by
  classical
  have hli:LinearIndependent ℤ ⇑((Pi.basisFun ℝ ι).map T) :=
    ((Pi.basisFun ℝ ι).map T).linearIndependent.restrict_scalars (by
      simpa using (algebraMap ℤ ℝ).injective_int)
  set b:Module.Basis ι ℤ (span ℤ (Set.range ((Pi.basisFun ℝ ι).map T)):Submodule ℤ (ι → ℝ)) :=
    Module.Basis.span hli with hbdef
  rw [ZLattice.covolume_eq_det _ b, show ((↑) ∘ b) = ⇑((Pi.basisFun ℝ ι).map T) from
      funext fun i ↦ by rw [Function.comp_apply, hbdef, Module.Basis.coe_span_apply],
    ← LinearMap.det_toMatrix (Pi.basisFun ℝ ι) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
    ← Matrix.det_transpose (LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι)
      (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))]
  congr 1
open Ideal NumberField in
private theorem relIndex_mul_ideal_norm {K:Type*} [Field K] [NumberField K]
    (J 𝔟 : (Ideal (𝓞 K))⁰) :
    ((𝔟 * J : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)).toAddSubgroup.relIndex
        ((J : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)).toAddSubgroup
      = Ideal.absNorm (𝔟:Ideal (𝓞 K)) := by
  classical
  have hle : ((𝔟 * J : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)).toAddSubgroup
      ≤ ((J : (Ideal (𝓞 K))⁰):Ideal (𝓞 K)).toAddSubgroup := by
    rw [Submodule.toAddSubgroup_le]
    push_cast
    exact Ideal.mul_le_right
  have key := AddSubgroup.relIndex_mul_index hle
  rw [← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index] at key
  have hNbJ:Ideal.absNorm ((𝔟 * J : (Ideal (𝓞 K))⁰):Ideal (𝓞 K))
      = Ideal.absNorm (𝔟:Ideal (𝓞 K)) * Ideal.absNorm (J:Ideal (𝓞 K)) := by
    rw [Submonoid.coe_mul, map_mul]
  rw [hNbJ] at key
  exact Nat.eq_of_mul_eq_mul_right (Ideal.absNorm_pos_of_nonZeroDivisors J) key
open Ideal NumberField in
private theorem idealLattice_mul_le {K:Type*} [Field K] [NumberField K]
    (J 𝔟 : (Ideal (𝓞 K))⁰) :
    NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K (𝔟 * J))
      ≤ NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) := by
  intro x hx
  rw [NumberField.mixedEmbedding.mem_idealLattice] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, ?_, rfl⟩
  have hsub : (FractionalIdeal.mk0 K (𝔟 * J):FractionalIdeal (𝓞 K)⁰ K)
      ≤ (FractionalIdeal.mk0 K J:FractionalIdeal (𝓞 K)⁰ K) := by
    simp only [FractionalIdeal.coe_mk0]
    rw [FractionalIdeal.coeIdeal_le_coeIdeal]
    exact Ideal.mul_le_right
  exact hsub hy
open Ideal NumberField in
private theorem idealLattice_toAddSubgroup_eq {K:Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) :
    (NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)).toAddSubgroup
      = ((J:Ideal (𝓞 K)).toAddSubgroup).map
          (((NumberField.mixedEmbedding K).toAddMonoidHom).comp
            (algebraMap (𝓞 K) K).toAddMonoidHom) := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, NumberField.mixedEmbedding.mem_idealLattice,
    AddSubgroup.mem_map, AddMonoidHom.coe_comp, Function.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [FractionalIdeal.coe_mk0] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨algebraMap (𝓞 K) K z, ?_, rfl⟩
    simp only [FractionalIdeal.coe_mk0]
    exact ⟨z, hz, rfl⟩
open Ideal NumberField in
private theorem relIndex_idealLattice_norm {K:Type*} [Field K] [NumberField K]
    (J 𝔟 : (Ideal (𝓞 K))⁰) :
    (NumberField.mixedEmbedding.idealLattice K
        (FractionalIdeal.mk0 K (𝔟 * J))).toAddSubgroup.relIndex
        (NumberField.mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)).toAddSubgroup
      = Ideal.absNorm (𝔟:Ideal (𝓞 K)) := by
  have hinj:Function.Injective
      (((NumberField.mixedEmbedding K).toAddMonoidHom).comp
        (algebraMap (𝓞 K) K).toAddMonoidHom) := by
    rw [AddMonoidHom.coe_comp]
    exact (NumberField.mixedEmbedding_injective K).comp (IsFractionRing.injective (𝓞 K) K)
  rw [idealLattice_toAddSubgroup_eq, idealLattice_toAddSubgroup_eq,
    AddSubgroup.relIndex_map_map_of_injective _ _ hinj, relIndex_mul_ideal_norm]
open Ideal NumberField NumberField.mixedEmbedding Submodule in
private theorem chart_lattice_map {K:Type*} [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ))) :
    (span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T)):Submodule ℤ (index K → ℝ))
      = (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)).map
          (((mixedEmbedding.stdBasis K).equivFunL :
            mixedSpace K ≃ₗ[ℝ] (index K → ℝ)).restrictScalars ℤ).toLinearMap := by
  rw [← span_image_basisFun_eq, hT]
  have : ((mixedEmbedding.stdBasis K).equivFunL ''
        ((mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)):Set (mixedSpace K))
        : Set (index K → ℝ))
      = ↑((mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)).map
          (((mixedEmbedding.stdBasis K).equivFunL :
            mixedSpace K ≃ₗ[ℝ] (index K → ℝ)).restrictScalars ℤ).toLinearMap) := by
    rw [Submodule.map_coe]
    rfl
  rw [this, span_coe_eq_restrictScalars, Submodule.restrictScalars_self]
open Ideal NumberField NumberField.mixedEmbedding Submodule in
private theorem chart_sublattice_le {K:Type*} [Field K] [NumberField K] (J 𝔟 : (Ideal (𝓞 K))⁰)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (hT' : ⇑T' '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))):Set (index K → ℝ))) :
    (span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T')):Submodule ℤ (index K → ℝ))
      ≤ span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T)) := by
  rw [chart_lattice_map J T hT, chart_lattice_map (𝔟 * J) T' hT']
  exact Submodule.map_mono (idealLattice_mul_le J 𝔟)
open Ideal NumberField NumberField.mixedEmbedding Submodule in
private theorem relIndex_chart_norm {K:Type*} [Field K] [NumberField K]
    (J 𝔟 : (Ideal (𝓞 K))⁰)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (hT' : ⇑T' '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))):Set (index K → ℝ))) :
    (span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T'))).toAddSubgroup.relIndex
        (span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T))).toAddSubgroup
      = Ideal.absNorm (𝔟:Ideal (𝓞 K)) := by
  have hΦinj:Function.Injective
      (((mixedEmbedding.stdBasis K).equivFunL :
        mixedSpace K ≃ₗ[ℝ] (index K → ℝ)).restrictScalars ℤ).toLinearMap :=
    ((mixedEmbedding.stdBasis K).equivFunL:mixedSpace K ≃ₗ[ℝ] (index K → ℝ)).injective
  rw [chart_lattice_map J T hT, chart_lattice_map (𝔟 * J) T' hT',
    Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ hΦinj]
  exact relIndex_idealLattice_norm J 𝔟
open Ideal NumberField NumberField.mixedEmbedding in
private theorem abs_det_latticeEquiv_mul {K:Type*} [Field K] [NumberField K]
    (J 𝔟 : (Ideal (𝓞 K))⁰)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (hT' : ⇑T' '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))):Set (index K → ℝ))) :
    |LinearMap.det (T' : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
      = (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ℝ)
        * |LinearMap.det (T : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))| := by
  classical
  set L:Submodule ℤ (index K → ℝ) := span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T))
  set L':Submodule ℤ (index K → ℝ) := span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T'))
  have hcov := ZLattice.covolume_div_covolume_eq_relIndex L' L
    (chart_sublattice_le J 𝔟 T T' hT hT')
  rw [relIndex_chart_norm J 𝔟 T T' hT hT',
    covolume_image_basisFun_abs_det, covolume_image_basisFun_abs_det] at hcov
  have hdetJ : (0:ℝ) < |LinearMap.det (T : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' T).ne_zero
  field_simp at hcov
  linarith [hcov]
open Submodule Pointwise in
private theorem crt_single_coset {ι:Type*} [Finite ι] (L L':Submodule ℤ (ι → ℝ))
    (hle:L' ≤ L)
    [Finite (L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)]
    (m:ℕ)
    (hcop : (Nat.card (L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)).Coprime m)
    {ξ:ι → ℝ} (hξ:ξ ∈ L) :
    ∃ ξ':ι → ℝ, ξ' ∈ L' ∧
      {a:ι → ℝ | a ∈ L' ∧ a ∈ ξ +ᵥ ((m:ℝ) • (L:Set (ι → ℝ)))}
        = (ξ' +ᵥ ((m:ℝ) • (L':Set (ι → ℝ)))) := by
  have hmsmul : ∀ (M:Submodule ℤ (ι → ℝ)), ((m:ℝ) • (M:Set (ι → ℝ)))
      = {z | ∃ x ∈ M, z = m • x} := by
    intro M
    ext z
    simp only [Set.mem_smul_set, SetLike.mem_coe, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [← h, Nat.cast_smul_eq_nsmul]⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [h, Nat.cast_smul_eq_nsmul]⟩⟩
  have hbij := hcop.nsmul_right_bijective
    (G := L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)
  have hsurj : ∃ a' ∈ L'.toAddSubgroup, ∃ a ∈ L.toAddSubgroup, ξ = a' + m • a := by
    obtain ⟨q, hq⟩ := hbij.2 (QuotientAddGroup.mk (⟨ξ, hξ⟩ : L.toAddSubgroup))
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only at hq
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    exact ⟨(-(m • (a:ι → ℝ)) + ξ), by simpa using hq, (a:ι → ℝ), a.2, by abel⟩
  obtain ⟨ξ', hξ'L', a₀, ha₀L, hξeq⟩ := hsurj
  refine ⟨ξ', hξ'L', ?_⟩
  have hinj2 : ∀ a:ι → ℝ, a ∈ L → m • a ∈ L' → a ∈ L' := by
    intro a ha hma
    have hzero:m • (QuotientAddGroup.mk (⟨a, ha⟩ : L.toAddSubgroup)
        : L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)
        = (0:L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup) := by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      simpa using hma
    have hq0 : (QuotientAddGroup.mk (⟨a, ha⟩ : L.toAddSubgroup)
        : L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup) = 0 :=
      hbij.1 (by simp only [hzero, smul_zero])
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hq0
    simpa using hq0
  ext a
  simp only [Set.mem_ofPred_eq, hmsmul, Set.mem_vadd_set, Set.mem_ofPred_eq, vadd_eq_add]
  constructor
  · rintro ⟨haL', w, ⟨x, hxL, rfl⟩, hweq⟩
    rw [hξeq] at hweq
    have hmem:m • (a₀ + x) = a - ξ' := by
      rw [smul_add, ← hweq]
      abel
    refine ⟨a - ξ', ⟨a₀ + x, ?_, ?_⟩, by abel⟩
    · exact hinj2 _ (L.add_mem ha₀L hxL) (by rw [hmem]; exact L'.sub_mem haL' hξ'L')
    · rw [hmem]
  · rintro ⟨w, ⟨y, hyL', rfl⟩, rfl⟩
    refine ⟨L'.add_mem hξ'L' (L'.nsmul_mem hyL' m), m • (y - a₀),
      ⟨y - a₀, L.sub_mem (hle hyL') ha₀L, rfl⟩, ?_⟩
    rw [hξeq, smul_sub]
    abel
open Ideal in
private theorem ex_mk0_norm_coprime {K:Type*} [Field K] [NumberField K]
    (D:ClassGroup (𝓞 K)) (n:ℕ) (hn : 0 < n) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = D ∧
      (Ideal.absNorm (J:Ideal (𝓞 K))).Coprime n := by
  classical
  rcases eq_or_ne n 1 with rfl | hn1
  · obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective D
    exact ⟨J, hJ, Nat.coprime_one_right _⟩
  have hn2 : 2 ≤ n := by lia
  obtain ⟨J₀, hJ₀⟩ := ClassGroup.mk0_surjective D⁻¹
  have hJ₀ne : (J₀:Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J₀
  set 𝔫:Ideal (𝓞 K) := Ideal.span {(n:𝓞 K)} with h𝔫
  have hnZ : (n:𝓞 K) ≠ 0 := by
    simpa using (Nat.cast_ne_zero (R := 𝓞 K)).mpr hn.ne'
  have h𝔫ne:𝔫 ≠ ⊥ := by
    rwa [h𝔫, Ne, Ideal.span_singleton_eq_bot]
  have h𝔫top:𝔫 ≠ ⊤ := by
    rw [Ne, ← Ideal.absNorm_eq_one_iff, h𝔫, Ideal.absNorm_span_natCast]
    have : 2 ≤ n ^ Module.finrank ℤ (𝓞 K) :=
      le_trans hn2 (Nat.le_self_pow Module.finrank_pos.ne' n)
    lia
  have hle:𝔫 * (J₀:Ideal (𝓞 K)) ≤ (J₀:Ideal (𝓞 K)) := Ideal.mul_le_right
  have hIne:𝔫 * (J₀:Ideal (𝓞 K)) ≠ 0 := mul_ne_zero h𝔫ne hJ₀ne
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq hle hIne
  have hane:a ≠ 0 := by
    intro hbot
    rw [hbot, Ideal.span_singleton_zero, sup_bot_eq] at ha
    apply h𝔫top
    have : (J₀:Ideal (𝓞 K)) * 𝔫 = (J₀:Ideal (𝓞 K)) * ⊤ := by
      rwa [Ideal.mul_top, mul_comm]
    exact mul_left_cancel₀ hJ₀ne this
  have haJ₀:Ideal.span {a} ≤ (J₀:Ideal (𝓞 K)) := le_sup_right.trans (le_of_eq ha)
  obtain ⟨J₁, hJ₁⟩ : (J₀:Ideal (𝓞 K)) ∣ Ideal.span {a} := Ideal.dvd_iff_le.mpr haJ₀
  have hJ₁ne:J₁ ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ₁
    exact hane hJ₁
  have hcop:𝔫 ⊔ J₁ = ⊤ := by
    have hkey : (J₀:Ideal (𝓞 K)) * (𝔫 ⊔ J₁) = (J₀:Ideal (𝓞 K)) * ⊤ := by
      calc (J₀:Ideal (𝓞 K)) * (𝔫 ⊔ J₁)
          = (J₀:Ideal (𝓞 K)) * 𝔫 ⊔ (J₀:Ideal (𝓞 K)) * J₁ := Ideal.mul_sup _ _ _
        _ = 𝔫 * (J₀:Ideal (𝓞 K)) ⊔ Ideal.span {a} := by rw [mul_comm (J₀:Ideal (𝓞 K)) 𝔫, hJ₁]
        _ = (J₀:Ideal (𝓞 K)) := ha
        _ = (J₀:Ideal (𝓞 K)) * ⊤ := (Ideal.mul_top _).symm
    exact mul_left_cancel₀ hJ₀ne hkey
  have hJ₁mem:J₁ ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hJ₁ne
  have hsaZ:Ideal.span {a} ≠ 0 := by
    rwa [Submodule.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
  set J₁' : (Ideal (𝓞 K))⁰ := ⟨J₁, hJ₁mem⟩ with hJ₁'
  refine ⟨J₁', ?_, ?_⟩
  · have hsa_mem:Ideal.span {a} ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hsaZ
    have hprinc:ClassGroup.mk0 (⟨Ideal.span {a}, hsa_mem⟩ : (Ideal (𝓞 K))⁰) = 1 :=
      (ClassGroup.mk0_eq_one_iff hsa_mem).mpr ⟨a, rfl⟩
    have hfact : (⟨Ideal.span {a}, hsa_mem⟩ : (Ideal (𝓞 K))⁰) = J₀ * J₁' :=
      Subtype.ext (by simp only [Submonoid.coe_mul, hJ₁', hJ₁])
    rw [hfact, map_mul, hJ₀] at hprinc
    have hinv := mul_eq_one_iff_eq_inv.mp hprinc
    rw [← inv_inv (ClassGroup.mk0 J₁'), ← hinv, inv_inv]
  · have hcopI:IsCoprime (J₁:Ideal (𝓞 K)) 𝔫 := by
      rwa [Ideal.isCoprime_iff_sup_eq, sup_comm]
    exact norm_coprime_Coprime_span J₁' n (by
      simpa only [hJ₁'] using hcopI)
private theorem image_range_basisFun_eq {ι:Type*} [Finite ι] (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    (⇑T '' Set.range (Pi.basisFun ℝ ι)) = Set.range ((Pi.basisFun ℝ ι).map T) := by
  rw [Module.Basis.coe_map, Set.range_comp]
open Submodule Pointwise in
private theorem smul_chart_lattice_eq {ι:Type*} [Finite ι] (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (m:ℕ) (hm : (m:ℝ) ≠ 0) :
    (((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m:ℝ) hm).trans T) ''
      (span ℤ (Set.range (Pi.basisFun ℝ ι)):Set (ι → ℝ)))
      = ((m:ℝ) • (span ℤ (Set.range ((Pi.basisFun ℝ ι).map T)):Set (ι → ℝ))) := by
  have hLeq : (span ℤ (Set.range ((Pi.basisFun ℝ ι).map T)):Set (ι → ℝ))
      = ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ ι))) := by
    rw [map_span_int_linearEquiv, image_range_basisFun_eq]
  ext z
  simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, Set.mem_image,
    Set.mem_smul_set, SetLike.mem_coe, hLeq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨T v, ⟨v, hv, rfl⟩, by rw [map_smul]⟩
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, by rw [map_smul]⟩
open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Submodule Pointwise Classical in
private theorem ex_ct_fibre_dvd_ct_cell {K:Type*} [Field K] [NumberField K]
    (m:ℕ) [NeZero m] (hm : (m:ℝ) ≠ 0) (J 𝔟 : (Ideal (𝓞 K))⁰)
    (hcop : (Ideal.absNorm (𝔟:Ideal (𝓞 K))).Coprime m)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT:T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (hT':T' '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))):Set (index K → ℝ)))
    (s:Finset {w:InfinitePlace K // IsReal w}) (k:index K → ZMod m)
    {t:ℝ} (ht : 1 ≤ t) :
    ∃ ξ':index K → ℝ, Nat.card {a:idealSet K (𝔟 * J) //
        mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
        (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
          (a:mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
          (a:mixedSpace K))) i):ZMod m)) = k}
      = Nat.card ↑((ξ' +ᵥ ((m:ℝ) • (span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T'))
          : Set (index K → ℝ)))) ∩
        t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
          {y:index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})) := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  set d := Module.finrank ℚ K with hd
  set Os:Set (index K → ℝ) :=
    {y:index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))} with hOs
  set L:Submodule ℤ (index K → ℝ) := span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T))
    with hLdef
  set L':Submodule ℤ (index K → ℝ) := span ℤ (Set.range ((Pi.basisFun ℝ (index K)).map T'))
    with hL'def
  have hrel:L'.toAddSubgroup.relIndex L.toAddSubgroup = Ideal.absNorm (𝔟:Ideal (𝓞 K)) :=
    relIndex_chart_norm J 𝔟 T T' hT hT'
  have hNB : 0 < Ideal.absNorm (𝔟:Ideal (𝓞 K)) := absNorm_pos_of_nonZeroDivisors 𝔟
  have hfin:Finite (L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup) := by
    rw [← AddSubgroup.index_ne_zero_iff_finite]
    rw [show (L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup).index
        = L'.toAddSubgroup.relIndex L.toAddSubgroup from rfl, hrel]
    exact hNB.ne'
  have hcopC : (Nat.card (L.toAddSubgroup ⧸
      L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)).Coprime m := by
    rw [show Nat.card (L.toAddSubgroup ⧸ L'.toAddSubgroup.addSubgroupOf L.toAddSubgroup)
        = L'.toAddSubgroup.relIndex L.toAddSubgroup from rfl, hrel]
    exact hcop
  have hLL':L' ≤ L := chart_sublattice_le J 𝔟 T T' hT hT'
  have hξkL : (T (fun i ↦ ((k i).val:ℝ)):index K → ℝ) ∈ L := by
    have hv : (fun i ↦ ((k i).val:ℝ)) ∈ span ℤ (Set.range (Pi.basisFun ℝ (index K))) := by
      rw [mem_span_int_basisFun_iff]
      exact fun i ↦ ⟨((k i).val:ℤ), by push_cast; rfl⟩
    have hmem : (T (fun i ↦ ((k i).val:ℝ)):index K → ℝ)
        ∈ ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K)))) := ⟨_, hv, rfl⟩
    rw [map_span_int_linearEquiv] at hmem
    rw [hLdef]
    rwa [image_range_basisFun_eq] at hmem
  obtain ⟨ξ', hξ'L', hcoset⟩ := crt_single_coset L L' hLL' m hcopC hξkL
  refine ⟨ξ', ?_⟩
  have hΦΛ' : ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K (𝔟 * J))):Set (index K → ℝ)) = ↑L' := by
    rw [hL'def, ← hT', map_span_int_linearEquiv, image_range_basisFun_eq]
  have hincl:idealSet K (𝔟 * J) ⊆ idealSet K J := by
    intro x hx
    exact ⟨hx.1, idealLattice_mul_le J 𝔟 hx.2⟩
  have ht0:t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have hreg : ∀ x:mixedSpace K, x ∈ idealSet K J →
      (Φ x ∈ t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os) ↔
        (mixedEmbedding.norm x ≤ t ^ d ∧
          Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦ x.1 w < 0) = s)) :=
    fun x hx ↦ mem_smul_cell_iff_norm_filter_eq J s ht hx
  set f : {a:idealSet K (𝔟 * J) //
      mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ d ∧
      (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
        (a:mixedSpace K).1 w < 0) = s) ∧
      (fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k} → (index K → ℝ) :=
    fun a ↦ Φ (a.1:mixedSpace K) with hf
  have hfinj:Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (Φ.injective h))
  have hset:Set.range f =
      ((ξ' +ᵥ ((m:ℝ) • (L':Set (index K → ℝ)))) ∩
        t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os)) := by
    ext y
    simp only [hf, Set.mem_range, Subtype.exists, Set.mem_inter_iff]
    constructor
    · rintro ⟨a, ha, hP, rfl⟩
      have haJ:a ∈ idealSet K J := hincl ha
      have haL':Φ a ∈ L' := by
        have hmm:Φ a ∈ ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))):Set (index K → ℝ)) := ⟨a, ha.2, rfl⟩
        rwa [hΦΛ'] at hmm
      have hcosetmem:Φ a ∈ (T (fun i ↦ ((k i).val:ℝ)):index K → ℝ) +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))) :=
        (mem_coset_iff_cos_eq m hm J T hT k haJ.2).mpr (fun i ↦ congrFun hP.2.2 i)
      have hΦacoset:Φ a ∈ ξ' +ᵥ ((m:ℝ) • (L':Set (index K → ℝ))) := by
        have hmemL:Φ a ∈ {b | b ∈ L' ∧ b ∈ (T (fun i ↦ ((k i).val:ℝ)):index K → ℝ) +ᵥ
            ((m:ℝ) • (L:Set (index K → ℝ)))} := by
          refine ⟨haL', ?_⟩
          rw [hLdef, ← smul_chart_lattice_eq T m hm]
          exact hcosetmem
        rwa [hcoset] at hmemL
      exact ⟨hΦacoset, (hreg a haJ).mpr ⟨hP.1, hP.2.1⟩⟩
    · rintro ⟨hcosetmem, hregion⟩
      have hyL':y ∈ L' := by rw [hcoset.symm] at hcosetmem; exact hcosetmem.1
      have hyΛ':y ∈ ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
          (FractionalIdeal.mk0 K (𝔟 * J))):Set (index K → ℝ)) := by rw [hΦΛ']; exact hyL'
      obtain ⟨z, hzlat, hzeq⟩ := hyΛ'
      have hzcone:z ∈ idealSet K (𝔟 * J) :=
        mem_idealSet_chart_mem_smul_cell (𝔟 * J) ht0 hzlat hzeq hregion
      have hzJ:z ∈ idealSet K J := hincl hzcone
      have hcosetz:Φ z ∈ (T (fun i ↦ ((k i).val:ℝ)):index K → ℝ) +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))) := by
        have hymem:y ∈ {a | a ∈ L' ∧ a ∈ (T (fun i ↦ ((k i).val:ℝ)):index K → ℝ) +ᵥ
            ((m:ℝ) • (L:Set (index K → ℝ)))} := by rw [hcoset]; exact hcosetmem
        rw [smul_chart_lattice_eq T m hm, ← hLdef, show (Φ z:index K → ℝ) = y from hzeq]
        exact hymem.2
      refine ⟨z, hzcone, ⟨?_, ?_, ?_⟩, hzeq⟩
      · exact ((hreg z hzJ).mp (by rw [hzeq]; exact hregion)).1
      · exact ((hreg z hzJ).mp (by rw [hzeq]; exact hregion)).2
      · funext i
        exact (mem_coset_iff_cos_eq m hm J T hT k hzJ.2).mp hcosetz i
  rw [← Nat.card_range_of_injective hfinj, hset]
open Ideal NumberField NumberField.mixedEmbedding Submodule Pointwise in
private theorem abs_det_smulTrans_mul {K:Type*} [Field K] [NumberField K]
    (m:ℝ) (hm:m ≠ 0) (J 𝔟 : (Ideal (𝓞 K))⁰)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : ⇑T '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (hT' : ⇑T' '' ↑(span ℤ (Set.range (Pi.basisFun ℝ (index K))))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))):Set (index K → ℝ))) :
    |LinearMap.det ((((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) m hm).trans T'
        : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ)))|
      = (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ℝ)
        * |LinearMap.det ((((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) m hm).trans T
            : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ)))| := by
  have hdet := abs_det_latticeEquiv_mul J 𝔟 T T' hT hT'
  rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.det_comp, LinearMap.det_comp,
    abs_mul, abs_mul, hdet]
  ring
open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Submodule Pointwise Classical in
private theorem ex_ct_fibre_dvd_res_err {K:Type*} [Field K] [NumberField K]
    (m:ℕ) [NeZero m] (hm : (m:ℝ) ≠ 0) (b:ℕ) (J 𝔟 : (Ideal (𝓞 K))⁰)
    (hcop : (Ideal.absNorm (𝔟:Ideal (𝓞 K))).Coprime m)
    (T T' : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT:T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)):Set (index K → ℝ)))
    (hT':T' '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))):Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K (𝔟 * J))):Set (index K → ℝ)))
    (hcov : ∃ (mc:ℕ) (M:ℝ≥0) (φ:Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
        (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (s:Finset {w:InfinitePlace K // IsReal w}) (k:index K → ZMod m) :
    ∃ C:ℝ, ∀ t:ℝ, 1 ≤ t →
      |(Nat.card {a:idealSet K (𝔟 * J) //
          (mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K (𝔟 * J) a).val:ZMod m) = (b:ZMod m))) ∧
          (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
            (a:mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a:mixedSpace K))) i):ZMod m)) = k}:ℝ)
          - ((if (∃ a:idealSet K J,
              (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
                (a:mixedSpace K).1 w < 0) = s) ∧
              ((fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
                (a:mixedSpace K))) i):ZMod m)) = k) ∧
              ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m)))
            then MeasureTheory.volume.real
              ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
                {y:index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})
              / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T
                : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
            else 0) / (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ℝ)) * t ^ Module.finrank ℚ K|
        ≤ C * t ^ (Module.finrank ℚ K - 1:ℕ) := by
  classical
  set Φ:mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  set d := Module.finrank ℚ K with hd
  set Os:Set (index K → ℝ) :=
    {y:index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))} with hOs
  set NB:ℕ := Ideal.absNorm (𝔟:Ideal (𝓞 K)) with hNBdef
  have hcard:Fintype.card (index K) = d := by
    rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K), mixedEmbedding.finrank]
  obtain ⟨cellC', hcell'⟩ := ex_ct_cell_err_explicit T' m hm
    (Φ '' (normLeOne K)) (Φ.lipschitz.isBounded_image (isBounded_normLeOne K))
    ((Φ.toHomeomorph.toMeasurableEquiv).measurableSet_image.mpr (measurableSet_normLeOne K))
    hcov (Sum.inl : {w:InfinitePlace K // IsReal w} → index K) s
  have hdetratio:MeasureTheory.volume.real (Φ '' (normLeOne K) ∩ Os)
        / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T'
          : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
      = MeasureTheory.volume.real (Φ '' (normLeOne K) ∩ Os)
          / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T
            : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))| / NB := by
    rw [abs_det_smulTrans_mul m hm J 𝔟 T T' hT hT', ← hNBdef, div_div, mul_comm (NB:ℝ), ← div_div]
  refine ⟨|cellC'|, fun t ht ↦ ?_⟩
  by_cases hQ : ∃ a:idealSet K J,
      (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
        (a:mixedSpace K).1 w < 0) = s) ∧
      ((fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k) ∧
      ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))
  · obtain ⟨a₀, horth₀, hcos₀, hres₀⟩ := hQ
    rw [if_pos ⟨a₀, horth₀, hcos₀, hres₀⟩]
    have hdrop:Nat.card {a:idealSet K (𝔟 * J) //
        (mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ d ∧
          ((intNorm (idealSetEquiv K (𝔟 * J) a).val:ZMod m) = (b:ZMod m))) ∧
        (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
          (a:mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k}
        = Nat.card {a:idealSet K (𝔟 * J) //
          mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ d ∧
          (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
            (a:mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
      constructor
      · rintro ⟨⟨hn, _⟩, ho, hc⟩; exact ⟨hn, ho, hc⟩
      · rintro ⟨hn, ho, hc⟩
        refine ⟨⟨hn, ?_⟩, ho, hc⟩
        have haJ : (a:mixedSpace K) ∈ idealSet K J :=
          ⟨a.2.1, idealLattice_mul_le J 𝔟 a.2.2⟩
        have hkey := res_fibre_const_aux m b J T hT s k ⟨(a:mixedSpace K), haJ⟩ a₀ ho hc
          horth₀ hcos₀
        exact hkey.mpr hres₀
    obtain ⟨ξ', hξ'⟩ := ex_ct_fibre_dvd_ct_cell m hm J 𝔟 hcop T T' hT hT' s k ht
    rw [hdrop, hξ']
    have hcell'' := hcell' ξ' t ht
    rw [smul_chart_lattice_eq T' m hm, ← hOs, hdetratio, hcard] at hcell''
    exact hcell''.trans (by gcongr; exact le_abs_self _)
  · rw [if_neg hQ, zero_div, zero_mul, sub_zero]
    have:IsEmpty {a:idealSet K (𝔟 * J) //
        (mixedEmbedding.norm (a:mixedSpace K) ≤ t ^ d ∧
          ((intNorm (idealSetEquiv K (𝔟 * J) a).val:ZMod m) = (b:ZMod m))) ∧
        (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
          (a:mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm (Φ (a:mixedSpace K))) i):ZMod m)) = k} := by
      refine ⟨fun a ↦ hQ ⟨⟨(a.1:mixedSpace K), a.1.2.1, idealLattice_mul_le J 𝔟 a.1.2.2⟩,
        a.2.2.1, a.2.2.2, ?_⟩⟩
      exact a.2.1.2
    rw [Nat.card_of_isEmpty, Nat.cast_zero, abs_zero]
    positivity
open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
private theorem ex_ct_idealSet_res_real_dvd {K:Type*} [Field K] [NumberField K]
    (m:ℕ) [NeZero m] (hm : (m:ℝ) ≠ 0) (b:ℕ) (J 𝔟 : (Ideal (𝓞 K))⁰)
    (hcop : (Ideal.absNorm (𝔟:Ideal (𝓞 K))).Coprime m) :
    ∃ κ C':ℝ,
      (∀ S:ℝ, 1 ≤ S →
        |(Nat.card {a:idealSet K J // mixedEmbedding.norm (a:mixedSpace K) ≤ S ∧
            ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m))}:ℝ) - κ * S|
          ≤ C' * S ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹)) ∧
      (∀ S:ℝ, 1 ≤ S →
        |(Nat.card {a:idealSet K (𝔟 * J) // mixedEmbedding.norm (a:mixedSpace K) ≤ S ∧
            ((intNorm (idealSetEquiv K (𝔟 * J) a).val:ZMod m) = (b:ZMod m))}:ℝ)
            - (κ / (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ℝ)) * S|
          ≤ C' * S ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹)) := by
  classical
  set d := Module.finrank ℚ K with hd
  set NB:ℕ := Ideal.absNorm (𝔟:Ideal (𝓞 K)) with hNBdef
  obtain ⟨T, hT⟩ := ex_latticeEquiv_image_idealLattice J
  obtain ⟨T', hT'⟩ := ex_latticeEquiv_image_idealLattice (𝔟 * J)
  obtain ⟨mc, M, φ, hφ, hcovraw⟩ := unitBall_frontier_lip_cover_index K
  have hcov : ∃ (mc:ℕ) (M:ℝ≥0) (φ:Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
      (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1 :=
    ⟨mc, M, φ, hφ, hcovraw⟩
  choose CJ hCJ using fun p:Finset {w:InfinitePlace K // IsReal w} × (index K → ZMod m) ↦
    ex_ct_res_fibre_err_explicit m hm b J T hT hcov p.1 p.2
  choose CB hCB using fun p:Finset {w:InfinitePlace K // IsReal w} × (index K → ZMod m) ↦
    ex_ct_fibre_dvd_res_err m hm b J 𝔟 hcop T T' hT hT' hcov p.1 p.2
  set L:Finset {w:InfinitePlace K // IsReal w} × (index K → ZMod m) → ℝ :=
    fun p ↦ if (∃ a:idealSet K J,
        (Finset.univ.filter (fun w : {w:InfinitePlace K // IsReal w} ↦
          (a:mixedSpace K).1 w < 0) = p.1) ∧
        ((fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
          (a:mixedSpace K))) i):ZMod m)) = p.2) ∧
        ((intNorm (idealSetEquiv K J a).val:ZMod m) = (b:ZMod m)))
      then MeasureTheory.volume.real ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
          {y:index K → ℝ | (∀ w ∈ p.1, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ p.1, 0 ≤ y (Sum.inl w))})
        / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m:ℝ) hm).trans T
          : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
      else 0 with hL
  refine ⟨∑ p, L p, ∑ p, (|CJ p| + |CB p|), ?_, ?_⟩
  · intro S hS
    refine ct_res_sum_bound_aux m b J T S hS L (fun p ↦ |CJ p| + |CB p|)
      (fun p tN htN ↦ ?_)
    refine le_trans (hCJ p tN htN) ?_
    gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · intro S hS
    rw [show (∑ p, L p) / (NB:ℝ) = ∑ p, (L p / (NB:ℝ)) by rw [Finset.sum_div]]
    refine ct_res_sum_bound_aux m b (𝔟 * J) T S hS (fun p ↦ L p / (NB:ℝ))
      (fun p ↦ |CJ p| + |CB p|) (fun p tN htN ↦ ?_)
    refine le_trans (hCB p tN htN) ?_
    gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
open Ideal Submodule in
private theorem ct_principalize_dvd {K:Type*} [Field K] [NumberField K] (c:ℕ) [NeZero c]
    (𝔟 : (Ideal (𝓞 K))⁰) (y:ZMod c) (N:ℕ) (D:ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ:ClassGroup.mk0 J = D⁻¹) (hNJ : 0 < Ideal.absNorm (J:Ideal (𝓞 K))) :
    cntClsDvd c 𝔟 y D N
    = Nat.card {I : (Ideal (𝓞 K))⁰ // (𝔟 * J:Ideal (𝓞 K)) ∣ (I:Ideal (𝓞 K)) ∧
        (IsPrincipal (I:Ideal (𝓞 K)) ∧
        Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J:Ideal (𝓞 K)) ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod (c * Ideal.absNorm (J:Ideal (𝓞 K)))) =
          ((y.val * Ideal.absNorm (J:Ideal (𝓞 K)):ℕ) :
            ZMod (c * Ideal.absNorm (J:Ideal (𝓞 K))))))} := by
  classical
  rw [cntClsDvd]
  have hdvd : ∀ I : (Ideal (𝓞 K))⁰, ((𝔟 * J:Ideal (𝓞 K)) ∣ (J * I:Ideal (𝓞 K)))
      ↔ ((𝔟:Ideal (𝓞 K)) ∣ (I:Ideal (𝓞 K))) := by
    intro I
    rw [mul_comm (𝔟:Ideal (𝓞 K)) (J:Ideal (𝓞 K)),
      mul_dvd_mul_iff_left (nonZeroDivisors.coe_ne_zero J)]
  refine Nat.card_congr
    (((Equiv.dvd J).subtypeEquiv (fun I ↦ ?_)).trans
      (Equiv.subtypeSubtypeEquivSubtype (p := fun a : (Ideal (𝓞 K))⁰ ↦ J ∣ a)
        (q := fun I' : (Ideal (𝓞 K))⁰ ↦ (𝔟 * J:Ideal (𝓞 K)) ∣ (I':Ideal (𝓞 K)) ∧
          IsPrincipal (I':Ideal (𝓞 K)) ∧
          Ideal.absNorm (I':Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J:Ideal (𝓞 K)) ∧
          ((Ideal.absNorm (I':Ideal (𝓞 K)):ZMod (c * Ideal.absNorm (J:Ideal (𝓞 K)))) =
            ((y.val * Ideal.absNorm (J:Ideal (𝓞 K)):ℕ) :
              ZMod (c * Ideal.absNorm (J:Ideal (𝓞 K))))))
        (fun {a} hq ↦ by
          rw [nonZeroDivisors_dvd_iff_dvd_coe]
          exact dvd_trans (Dvd.intro_left _ rfl) hq.1)))
  simp only [Equiv.dvd_apply, Submonoid.coe_mul]
  rw [show ((𝔟:Ideal (𝓞 K)) ∣ (I:Ideal (𝓞 K)) ∧
      ((Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = y) ∧ ClassGroup.mk0 I = D))
      ↔ (((Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
          ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = y) ∧ ClassGroup.mk0 I = D) ∧
        (𝔟:Ideal (𝓞 K)) ∣ (I:Ideal (𝓞 K))) by tauto,
    principalize_iff c y N D J I hJ hNJ]
  rw [show ((𝔟:Ideal (𝓞 K)) ∣ (I:Ideal (𝓞 K))) ↔
      ((𝔟 * J:Ideal (𝓞 K)) ∣ ((J:Ideal (𝓞 K)) * (I:Ideal (𝓞 K)))) from (hdvd I).symm]
  tauto
open Ideal NumberField NumberField.Units in
private theorem lim_count_div_cone_bridge {K:Type*} [Field K] [NumberField K]
    (NJ:ℕ) (hNJ : 0 < NJ) (κ₀ C':ℝ) (cnt:ℕ → ℕ) (coneR:ℝ → ℝ)
    (hbridge : ∀ N:ℕ, (cnt N:ℝ) * (torsionOrder K:ℝ) = coneR ((N * NJ:ℕ):ℝ))
    (hcone : ∀ S:ℝ, 1 ≤ S → |coneR S - κ₀ * S| ≤ C' * S ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹)) :
    Filter.Tendsto (fun N:ℕ ↦ (cnt N:ℝ) / (N:ℝ))
      Filter.atTop (nhds (κ₀ * (NJ:ℝ) / (torsionOrder K:ℝ))) := by
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  have htors : (0:ℝ) < torsionOrder K := by
    exact_mod_cast (torsionOrder K).pos_of_ne_zero (torsionOrder_ne_zero K)
  refine lim_div_top_err (C' := |C'| * (NJ:ℝ) / (torsionOrder K:ℝ))
    (d := d) hdpos (fun N hN ↦ ?_)
  have hNR : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNJN : (1:ℝ) ≤ ((N * NJ:ℕ):ℝ) := by
    rw [Nat.cast_mul]; exact one_le_mul_of_one_le_of_one_le hNR (by exact_mod_cast hNJ)
  have hkey := hcone ((N * NJ:ℕ):ℝ) hNJN
  rw [← hbridge N, Nat.cast_mul] at hkey
  rw [show (cnt N:ℝ) - κ₀ * (NJ:ℝ) / (torsionOrder K:ℝ) * N
      = ((cnt N:ℝ) * (torsionOrder K:ℝ) - κ₀ * ((N:ℝ) * (NJ:ℝ))) / (torsionOrder K:ℝ) by
    field_simp]
  rw [abs_div, abs_of_pos htors, div_le_iff₀ htors]
  refine hkey.trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have hNJpow : (NJ:ℝ) ^ (1 - (d:ℝ)⁻¹) ≤ (NJ:ℝ) :=
    calc (NJ:ℝ) ^ (1 - (d:ℝ)⁻¹) ≤ (NJ:ℝ) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNJ)
            (by simp only [tsub_le_iff_right, le_add_iff_nonneg_right]; positivity)
      _ = (NJ:ℝ) := Real.rpow_one _
  have hgoalRHS : |C'| * (NJ:ℝ) / (torsionOrder K:ℝ) * (N:ℝ) ^ (1 - (d:ℝ)⁻¹) *
      (torsionOrder K:ℝ) = |C'| * ((N:ℝ) ^ (1 - (d:ℝ)⁻¹) * (NJ:ℝ)) := by
    field_simp
  rw [hgoalRHS]
  rw [mul_comm ((N:ℝ) ^ (1 - (d:ℝ)⁻¹)) ((NJ:ℝ) ^ (1 - (d:ℝ)⁻¹)),
    mul_comm ((N:ℝ) ^ (1 - (d:ℝ)⁻¹)) (NJ:ℝ), ← mul_assoc, ← mul_assoc]
  gcongr
  exact le_abs_self _
open Ideal NumberField NumberField.Units NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone in
private theorem ct_isPrincipal_dvd_norm_res_natBound {K:Type*} [Field K] [NumberField K]
    (I₀ : (Ideal (𝓞 K))⁰) (m b M:ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (I₀:Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I:Ideal (𝓞 K)) ∧
        Ideal.absNorm (I:Ideal (𝓞 K)) ≤ M ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m) = (b:ZMod m))} * torsionOrder K =
      Nat.card {a:idealSet K I₀ // mixedEmbedding.norm (a:mixedSpace K) ≤ (M:ℝ) ∧
        ((intNorm (idealSetEquiv K I₀ a).val:ZMod m) = (b:ZMod m))} := by
  rw [← ct_isPrincipal_dvd_norm_res I₀ m b (M:ℝ)]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun I ↦ by rw [Nat.cast_le])
open Ideal NumberField NumberField.Units NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone in
private theorem cntClsDvd_div_density {K:Type*} [Field K] [NumberField K]
    (c:ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu:IsUnit ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)))
    (y:ZMod c) (D:ClassGroup (𝓞 K)) {κfull:ℝ}
    (hκfull:Filter.Tendsto (fun N:ℕ ↦ (cntCls c y D N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κfull)) :
    Filter.Tendsto (fun N:ℕ ↦ (cntClsDvd c 𝔟 y D N:ℝ) / (N:ℝ))
      Filter.atTop (nhds (κfull / (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ℝ))) := by
  classical
  set NB:ℕ := Ideal.absNorm (𝔟:Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  have hNB0 : (NB:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB.ne'
  obtain ⟨J, hJ, hJcop⟩ := ex_mk0_norm_coprime D⁻¹ NB hNB
  set NJ:ℕ := Ideal.absNorm (J:Ideal (𝓞 K)) with hNJdef
  have hNJ : 0 < NJ := absNorm_pos_of_nonZeroDivisors J
  have hNBc:NB.Coprime c := by rw [hNBdef, ZMod.isUnit_iff_coprime] at hu; exact hu
  have hcop:NB.Coprime (c * NJ) := Nat.Coprime.mul_right hNBc (hNJdef ▸ hJcop.symm)
  have:NeZero (c * NJ) := ⟨Nat.mul_ne_zero (NeZero.ne c) hNJ.ne'⟩
  have hm : ((c * NJ:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (c * NJ))
  obtain ⟨κ, C', hJcone, h𝔟Jcone⟩ :=
    ex_ct_idealSet_res_real_dvd (c * NJ) hm (y.val * NJ) J 𝔟 hcop
  set coneJ:ℝ → ℝ := fun S ↦ (Nat.card {a:idealSet K J //
    mixedEmbedding.norm (a:mixedSpace K) ≤ S ∧
      ((intNorm (idealSetEquiv K J a).val:ZMod (c * NJ))
        = ((y.val * NJ:ℕ):ZMod (c * NJ)))}:ℝ)
    with hconeJ
  set cone𝔟J:ℝ → ℝ := fun S ↦ (Nat.card {a:idealSet K (𝔟 * J) //
    mixedEmbedding.norm (a:mixedSpace K) ≤ S ∧
      ((intNorm (idealSetEquiv K (𝔟 * J) a).val:ZMod (c * NJ))
        = ((y.val * NJ:ℕ):ZMod (c * NJ)))}:ℝ) with hcone𝔟J
  have hbridgeJ : ∀ N:ℕ, (cntCls c y D N:ℝ) * (torsionOrder K:ℝ)
      = coneJ ((N * NJ:ℕ):ℝ) := fun N ↦ by
    rw [hconeJ, ← Nat.cast_mul, cntCls, ct_principalize c y N D J hJ hNJ,
      ct_isPrincipal_dvd_norm_res_natBound J (c * NJ) (y.val * NJ) (N * NJ)]
  have hbridge𝔟J : ∀ N:ℕ,
      (cntClsDvd c 𝔟 y D N:ℝ) * (torsionOrder K:ℝ)
      = cone𝔟J ((N * NJ:ℕ):ℝ) := fun N ↦ by
    rw [hcone𝔟J, ← Nat.cast_mul, ct_principalize_dvd c 𝔟 y N D J hJ hNJ, ← Submonoid.coe_mul,
      ct_isPrincipal_dvd_norm_res_natBound (𝔟 * J) (c * NJ) (y.val * NJ) (N * NJ)]
  have hJdens:Filter.Tendsto (fun N:ℕ ↦ (cntCls c y D N:ℝ) / (N:ℝ))
      Filter.atTop (nhds (κ * (NJ:ℝ) / (torsionOrder K:ℝ))) :=
    lim_count_div_cone_bridge NJ hNJ κ C' (cntCls c y D) coneJ hbridgeJ
      (fun S hS ↦ by rw [hconeJ]; exact hJcone S hS)
  have hκfull_eq:κfull = κ * (NJ:ℝ) / (torsionOrder K:ℝ) :=
    tendsto_nhds_unique hκfull hJdens
  have h𝔟Jdens:Filter.Tendsto (fun N:ℕ ↦ (cntClsDvd c 𝔟 y D N:ℝ) / (N:ℝ))
      Filter.atTop (nhds (κ / (NB:ℝ) * (NJ:ℝ) / (torsionOrder K:ℝ))) :=
    lim_count_div_cone_bridge NJ hNJ (κ / (NB:ℝ)) C' (cntClsDvd c 𝔟 y D)
      cone𝔟J hbridge𝔟J (fun S hS ↦ by rw [hcone𝔟J]; exact h𝔟Jcone S hS)
  rw [show κfull / (NB:ℝ) = κ / (NB:ℝ) * (NJ:ℝ) / (torsionOrder K:ℝ) by
    rw [hκfull_eq]; ring]
  exact h𝔟Jdens
open Ideal in
private theorem cntClsDvd_div {K:Type*} [Field K] [NumberField K] (c:ℕ)
    [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰) (hu:IsUnit ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)))
    {xC y:ZMod c} {CC D:ClassGroup (𝓞 K)}
    (hxmul:xC * (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c) = y)
    (hCmul:CC * ClassGroup.mk0 𝔟 = D) (N:ℕ) :
    cntClsDvd c 𝔟 y D N
      = cntCls c xC CC (N / Ideal.absNorm (𝔟:Ideal (𝓞 K))) := by
  rw [cntClsDvd_floor_collapse c 𝔟 y D N,
    cntCls_dvd c 𝔟 hu xC CC (N / Ideal.absNorm (𝔟:Ideal (𝓞 K))),
    hxmul, hCmul, mul_comm]
open Ideal in
private theorem cntClsDvd_div_density_routeA {K:Type*} [Field K] [NumberField K]
    (c:ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu:IsUnit ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)))
    (y:ZMod c) (D:ClassGroup (𝓞 K)) {κCC:ℝ}
    (hκCC:Filter.Tendsto (fun N:ℕ ↦ (cntCls c
        (y * (↑hu.unit⁻¹:ZMod c)) (D * (ClassGroup.mk0 𝔟)⁻¹) N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κCC)) :
    Filter.Tendsto (fun N:ℕ ↦ (cntClsDvd c 𝔟 y D N:ℝ) / (N:ℝ))
      Filter.atTop (nhds (κCC / (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ℝ))) := by
  classical
  set NB:ℕ := Ideal.absNorm (𝔟:Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  have hNB0 : (NB:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB.ne'
  set u : (ZMod c)ˣ := hu.unit with hudef
  have hu_spec : (↑u:ZMod c) = (NB:ZMod c) := hu.unit_spec
  set xC:ZMod c := y * (↑u⁻¹:ZMod c) with hxC
  set CC:ClassGroup (𝓞 K) := D * (ClassGroup.mk0 𝔟)⁻¹ with hCC
  have hxmul:xC * (NB:ZMod c) = y := by
    rw [hxC, ← hu_spec, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hCmul:CC * ClassGroup.mk0 𝔟 = D := by rw [hCC, inv_mul_cancel_right]
  have hcount : ∀ N:ℕ, cntClsDvd c 𝔟 y D N
      = cntCls c xC CC (N / NB) :=
    fun N ↦ cntClsDvd_div c 𝔟 hu hxmul hCmul N
  refine Filter.Tendsto.congr (fun N ↦ by rw [hcount N]) ?_
  have hgN:Filter.Tendsto (fun N:ℕ ↦ (N / NB:ℕ)) Filter.atTop Filter.atTop :=
    Nat.tendsto_div_const_atTop hNB.ne'
  have hratio:Filter.Tendsto (fun N:ℕ ↦ ((N / NB:ℕ):ℝ) / (N:ℝ))
      Filter.atTop (nhds (1 / (NB:ℝ))) := by
    have hsub:Filter.Tendsto (fun N:ℕ ↦ ((N % NB:ℕ):ℝ) / (N:ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ by positivity)
        (Filter.Eventually.of_forall fun N ↦ ?_)
        (tendsto_const_div_atTop_nhds_zero_nat (NB:ℝ))
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · simp [hN0]
      · have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
        rw [div_le_div_iff_of_pos_right hNposR]
        exact_mod_cast (Nat.mod_lt N hNB).le
    have hkey : ∀ N:ℕ, 1 ≤ N → ((N / NB:ℕ):ℝ) / (N:ℝ)
        = (1 - ((N % NB:ℕ):ℝ) / (N:ℝ)) / (NB:ℝ) := by
      intro N hN
      have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
      have hdm : ((N / NB:ℕ):ℝ) * (NB:ℝ) + ((N % NB:ℕ):ℝ) = (N:ℝ) := by
        exact_mod_cast Nat.div_add_mod' N NB
      field_simp
      nlinarith [hdm]
    have hlim:Filter.Tendsto (fun N:ℕ ↦ (1 - ((N % NB:ℕ):ℝ) / (N:ℝ)) / (NB:ℝ))
        Filter.atTop (nhds ((1 - 0) / (NB:ℝ))) :=
      (tendsto_const_nhds.sub hsub).div_const (NB:ℝ)
    refine (hlim.congr' ?_).mono_right (by rw [sub_zero])
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN using (hkey N hN).symm
  have hcomp:Filter.Tendsto
      (fun N:ℕ ↦ (cntCls c xC CC (N / NB):ℝ) / ((N / NB:ℕ):ℝ))
      Filter.atTop (nhds κCC) := hκCC.comp hgN
  have hprod := hcomp.mul hratio
  rw [show κCC * (1 / (NB:ℝ)) = κCC / (NB:ℝ) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (NB + 1)] with N hN
  have hgpos : 0 < N / NB := Nat.div_pos (le_trans (by lia) hN) hNB
  have hgR : ((N / NB:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
  have hNR : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  field_simp
open Ideal in
private theorem lim_cntCls_div_transfer {K:Type*} [Field K] [NumberField K]
    (c:ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu:IsUnit ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)))
    (x:ZMod c) (C:ClassGroup (𝓞 K)) {κ:ℝ}
    (hκ:Filter.Tendsto (fun M:ℕ ↦ (cntCls c x C M:ℝ) / (M:ℝ))
      Filter.atTop (nhds κ)) :
    Filter.Tendsto (fun M:ℕ ↦ (cntCls c
        (x * (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)) (C * ClassGroup.mk0 𝔟) M:ℝ) / (M:ℝ))
      Filter.atTop (nhds κ) := by
  classical
  set NB:ℕ := Ideal.absNorm (𝔟:Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  have hNB0 : (NB:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB.ne'
  set y:ZMod c := x * (NB:ZMod c) with hy
  set D:ClassGroup (𝓞 K) := C * ClassGroup.mk0 𝔟 with hD
  obtain ⟨κ', hκ'⟩ := ex_lim_cntCls_div (K := K) c y D
  suffices heq:κ' = κ by rwa [heq] at hκ'
  set u : (ZMod c)ˣ := hu.unit with hudef
  have hu_spec : (↑u:ZMod c) = (NB:ZMod c) := hu.unit_spec
  have hxC:y * (↑u⁻¹:ZMod c) = x := by
    rw [hy, ← hu_spec, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hCC:D * (ClassGroup.mk0 𝔟)⁻¹ = C := by rw [hD, mul_inv_cancel_right]
  have hL2:Filter.Tendsto (fun N:ℕ ↦ (cntClsDvd c 𝔟 y D N:ℝ) / (N:ℝ))
      Filter.atTop (nhds (κ' / (NB:ℝ))) :=
    cntClsDvd_div_density c 𝔟 hu y D hκ'
  have hL3:Filter.Tendsto (fun N:ℕ ↦ (cntClsDvd c 𝔟 y D N:ℝ) / (N:ℝ))
      Filter.atTop (nhds (κ / (NB:ℝ))) := by
    refine cntClsDvd_div_density_routeA c 𝔟 hu y D (κCC := κ) ?_
    rwa [hxC, hCC]
  have hdiv:κ' / (NB:ℝ) = κ / (NB:ℝ) := tendsto_nhds_unique hL2 hL3
  exact (div_left_inj' hNB0).mp hdiv
private theorem ex_err_div {f:ℕ → ℝ} {κ C₀:ℝ} {d NB:ℕ}
    (hdpos : 0 < d) (hNB : 0 < NB) (hf0:f 0 = 0)
    (hbound : ∀ M:ℕ, 1 ≤ M → |f M - κ * M| ≤ C₀ * (M:ℝ) ^ (1 - (d:ℝ)⁻¹)) :
    ∃ C':ℝ, ∀ N:ℕ, 1 ≤ N →
      |f (N / NB) - κ / (NB:ℝ) * N| ≤ C' * (N:ℝ) ^ (1 - (d:ℝ)⁻¹) := by
  have hexp : (0:ℝ) ≤ 1 - (d:ℝ)⁻¹ := by
    have : (d:ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by exact_mod_cast hdpos)]; exact_mod_cast hdpos
    linarith
  refine ⟨|C₀| + |κ|, fun N hN ↦ ?_⟩
  have hNR : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hN1exp : (1:ℝ) ≤ (N:ℝ) ^ (1 - (d:ℝ)⁻¹) := Real.one_le_rpow hNR hexp
  set M:ℕ := N / NB with hMdef
  rw [show f M - κ / (NB:ℝ) * N = (f M - κ * M) + (κ * M - κ / (NB:ℝ) * N) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  gcongr ?_ + ?_
  · rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · rw [hM0, hf0, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
      positivity
    · calc |f M - κ * M| ≤ C₀ * (M:ℝ) ^ (1 - (d:ℝ)⁻¹) := hbound M hMpos
        _ ≤ |C₀| * (N:ℝ) ^ (1 - (d:ℝ)⁻¹) := by
            refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_le_self N NB) hexp
  · have hMlt : (N:ℝ) / (NB:ℝ) - (M:ℝ) < 1 := by
      have hlt:N < (M + 1) * NB := by
        have hmod:N = NB * M + N % NB := by rw [hMdef]; exact (Nat.div_add_mod N NB).symm
        nlinarith [hmod, Nat.mod_lt N hNB]
      have hltR : (N:ℝ) < ((M:ℝ) + 1) * NB := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      nlinarith [hltR]
    have hMle : (M:ℝ) ≤ (N:ℝ) / (NB:ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self N NB
    have hnn : (0:ℝ) ≤ (N:ℝ) / NB - M := by linarith
    have heq : |κ * (M:ℝ) - κ / (NB:ℝ) * N| = |κ| * ((N:ℝ) / NB - M) := by
      rw [show κ * (M:ℝ) - κ / (NB:ℝ) * N = -(κ * ((N:ℝ) / NB - M)) by field_simp; ring,
        abs_neg, abs_mul, abs_of_nonneg hnn]
    rw [heq]
    calc |κ| * ((N:ℝ) / NB - M) ≤ |κ| * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ |κ| * (N:ℝ) ^ (1 - (d:ℝ)⁻¹) := mul_le_mul_of_nonneg_left hN1exp (abs_nonneg _)
open Ideal in
private theorem cntClsDvd_err {K:Type*} [Field K] [NumberField K]
    (c:ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu:IsUnit ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)))
    (y:ZMod c) (D:ClassGroup (𝓞 K)) {κfull:ℝ}
    (hκfull:Filter.Tendsto (fun N:ℕ ↦ (cntCls c y D N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κfull)) :
    ∃ C':ℝ, ∀ N:ℕ, 1 ≤ N →
      |(cntClsDvd c 𝔟 y D N:ℝ) -
          (κfull / (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ℝ)) * N|
        ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  classical
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  set NB:ℕ := Ideal.absNorm (𝔟:Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  set u : (ZMod c)ˣ := hu.unit with hudef
  have hu_spec : (↑u:ZMod c) = (NB:ZMod c) := hu.unit_spec
  set xC:ZMod c := y * (↑u⁻¹:ZMod c) with hxC
  set CC:ClassGroup (𝓞 K) := D * (ClassGroup.mk0 𝔟)⁻¹ with hCC
  have hxmul:xC * (NB:ZMod c) = y := by
    rw [hxC, ← hu_spec, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hCmul:CC * ClassGroup.mk0 𝔟 = D := by
    rw [hCC, inv_mul_cancel_right]
  obtain ⟨κC, C₀, hbound⟩ :=
    ex_ct_norm_res_class_err (K := K) c xC CC
  have hκC:Filter.Tendsto (fun M:ℕ ↦ (cntCls c xC CC M:ℝ) / (M:ℝ))
      Filter.atTop (nhds κC) :=
    lim_div_top_err (C' := C₀) (d := d) hdpos
      (fun N hN ↦ by simpa only [cntCls] using hbound N hN)
  have hκCfull:κC = κfull := by
    refine tendsto_nhds_unique ?_ hκfull
    have := lim_cntCls_div_transfer c 𝔟 hu xC CC hκC
    rw [hxmul, hCmul] at this
    exact this
  subst hκCfull
  refine (ex_err_div hdpos hNB
    (f := fun M ↦ (cntCls c xC CC M:ℝ)) ?_
    (fun M hM ↦ by simpa only [cntCls] using hbound M hM)).imp
    fun C' hC' N hN ↦ by
      rw [cntClsDvd_div c 𝔟 hu hxmul hCmul N]; exact hC' N hN
  simp only [cntCls, Nat.cast_eq_zero, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨I, hI, _⟩ ↦ nonZeroDivisors.coe_ne_zero I
    (absNorm_eq_zero_iff.mp (Nat.le_zero.mp hI.1))⟩
open Ideal in
private theorem cntCls_density_transfer {K:Type*} [Field K] [NumberField K]
    (c:ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu:IsUnit ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)))
    (x:ZMod c) (C:ClassGroup (𝓞 K)) {κ κ':ℝ}
    (hκ:Filter.Tendsto (fun N:ℕ ↦ (cntCls c x C N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ))
    (hκ':Filter.Tendsto (fun N:ℕ ↦ (cntCls c
        (x * (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)) (C * ClassGroup.mk0 𝔟) N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ')) :
    κ = κ' := by
  classical
  set NB:ℕ := Ideal.absNorm (𝔟:Ideal (𝓞 K)) with hNBdef
  have hNB : 0 < NB := absNorm_pos_of_nonZeroDivisors 𝔟
  have hNB0 : (NB:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB.ne'
  set y:ZMod c := x * (NB:ZMod c) with hy
  set D:ClassGroup (𝓞 K) := C * ClassGroup.mk0 𝔟 with hD
  have hκd:Filter.Tendsto (fun N:ℕ ↦ (cntClsDvd c 𝔟 y D N:ℝ) / (N:ℝ))
      Filter.atTop (nhds (κ' / (NB:ℝ))) :=
    (cntClsDvd_err c 𝔟 hu y D hκ').elim fun _ hC' ↦
      lim_div_top_err Module.finrank_pos hC'
  have hAlim:Filter.Tendsto
      (fun M:ℕ ↦ (cntCls c x C M:ℝ) / (M:ℝ))
      Filter.atTop (nhds ((NB:ℝ) * (κ' / (NB:ℝ)))) := by
    have hcomp:Filter.Tendsto (fun M:ℕ ↦ M * NB) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_right M hNB) Filter.tendsto_id
    have hd2:Filter.Tendsto
        (fun M:ℕ ↦ (cntClsDvd c 𝔟 y D (M * NB):ℝ) / ((M * NB:ℕ):ℝ))
        Filter.atTop (nhds (κ' / (NB:ℝ))) := hκd.comp hcomp
    refine (hd2.const_mul (NB:ℝ)).congr fun M ↦ ?_
    rw [cntCls_dvd c 𝔟 hu x C M, ← hy, ← hD]
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · simp [hM0]
    · have hMne : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
      rw [Nat.cast_mul]
      field_simp
      ring
  rw [tendsto_nhds_unique hκ hAlim, mul_div_cancel₀ _ hNB0]
open Ideal in
private theorem cntRes_density_transfer {K:Type*} [Field K] [NumberField K]
    (c:ℕ) [NeZero c] (𝔟 : (Ideal (𝓞 K))⁰)
    (hu:IsUnit ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)))
    (x:ZMod c) {κ κ':ℝ}
    (hκ:Filter.Tendsto (fun N:ℕ ↦ (cntRes K c x N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ))
    (hκ':Filter.Tendsto (fun N:ℕ ↦ (cntRes K c
        (x * (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)) N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ')) :
    κ = κ' := by
  classical
  choose κf hκf using fun C ↦ ex_lim_cntCls_div (K := K) c x C
  choose κf' hκf' using fun C ↦
    ex_lim_cntCls_div (K := K) c
      (x * (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)) C
  have hsplit:κ = ∑ C:ClassGroup (𝓞 K), κf C :=
    lim_cntRes_div_sum_class c x hκ κf hκf
  have hsplit':κ' = ∑ C:ClassGroup (𝓞 K), κf' C :=
    lim_cntRes_div_sum_class c
      (x * (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)) hκ' κf' hκf'
  have htrans : ∀ C:ClassGroup (𝓞 K), κf C = κf' (C * ClassGroup.mk0 𝔟) := fun C ↦
    cntCls_density_transfer c 𝔟 hu x C (hκf C) (hκf' (C * ClassGroup.mk0 𝔟))
  rw [hsplit, hsplit', Finset.sum_congr rfl fun C _ ↦ htrans C]
  exact Equiv.sum_comp (Equiv.mulRight (ClassGroup.mk0 𝔟)) κf'
open scoped Classical in
private theorem cntRes_density_const_realized
    {K:Type*} [Field K] [NumberField K] {c:ℕ} [NeZero c] {S:Subgroup (ZMod c)ˣ}
    (hS : ∀ a ∈ S, ∃ 𝔟 : (Ideal (𝓞 K))⁰,
      ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)) = (a:ZMod c))
    {a a' : (ZMod c)ˣ} (ha:a ∈ S) (ha':a' ∈ S) {κ κ':ℝ}
    (hκ:Filter.Tendsto (fun N:ℕ ↦ (cntRes K c (a:ZMod c) N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ))
    (hκ':Filter.Tendsto (fun N:ℕ ↦ (cntRes K c (a':ZMod c) N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ')) :
    κ = κ' := by
  classical
  obtain ⟨𝔟, h𝔟⟩ := hS a ha
  obtain ⟨𝔟', h𝔟'⟩ := hS a' ha'
  have hu:IsUnit ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)) := h𝔟 ▸ a.isUnit
  have hu':IsUnit ((Ideal.absNorm (𝔟':Ideal (𝓞 K)):ZMod c)) := h𝔟' ▸ a'.isUnit
  obtain ⟨κ₁, hκ₁⟩ := ex_lim_cntRes_div K c (1:ZMod c)
  have hone_eq : (1:ZMod c) * (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c) = (a:ZMod c) := by
    rw [one_mul, h𝔟]
  have hone_eq' : (1:ZMod c) * (Ideal.absNorm (𝔟':Ideal (𝓞 K)):ZMod c) = (a':ZMod c) := by
    rw [one_mul, h𝔟']
  have hκ_a:Filter.Tendsto (fun N:ℕ ↦ (cntRes K c
      ((1:ZMod c) * (Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)) N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ) := by rwa [hone_eq]
  have hκ_a':Filter.Tendsto (fun N:ℕ ↦ (cntRes K c
      ((1:ZMod c) * (Ideal.absNorm (𝔟':Ideal (𝓞 K)):ZMod c)) N:ℝ) / (N:ℝ))
      Filter.atTop (nhds κ') := by rwa [hone_eq']
  have h1:κ₁ = κ := cntRes_density_transfer c 𝔟 hu (1:ZMod c) hκ₁ hκ_a
  have h2:κ₁ = κ' := cntRes_density_transfer c 𝔟' hu' (1:ZMod c) hκ₁ hκ_a'
  rw [← h1, h2]
open scoped Classical in
theorem lim_sum_char_mul_cntRes_div_realized
    (K:Type*) [Field K] [NumberField K] (c:ℕ) [NeZero c] (S:Subgroup (ZMod c)ˣ)
    (hS : ∀ a ∈ S, ∃ 𝔟 : (Ideal (𝓞 K))⁰,
      ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod c)) = (a:ZMod c))
    (χ:S →* ℂˣ) (hχ:χ ≠ 1) :
    Filter.Tendsto (fun N:ℕ ↦ (∑ s:S, ((χ s:ℂˣ):ℂ) *
        (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
          ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = ((s : (ZMod c)ˣ):ZMod c)}:ℂ))
        / (N:ℂ))
      Filter.atTop (nhds 0) := by
  classical
  choose κf hκf using fun s:S ↦
    ex_lim_cntRes_div K c ((s : (ZMod c)ˣ):ZMod c)
  have hconst : ∀ s:S, κf s = κf 1 := fun s ↦
    cntRes_density_const_realized hS s.2 (one_mem S) (hκf s) (hκf 1)
  have hlim:Filter.Tendsto (fun N:ℕ ↦ (∑ s:S, ((χ s:ℂˣ):ℂ) *
        (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
          ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod c)) = ((s : (ZMod c)ˣ):ZMod c)}:ℂ))
        / (N:ℂ))
      Filter.atTop (nhds (∑ s:S, ((χ s:ℂˣ):ℂ) * (κf s:ℂ))) := by
    have hsum := tendsto_finsetSum Finset.univ fun s (_:s ∈ Finset.univ) ↦
      ((Complex.continuous_ofReal.tendsto (κf s)).comp (hκf s)).const_mul ((χ s:ℂˣ):ℂ)
    refine hsum.congr fun N ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Function.comp_apply, cntRes]
    push_cast
    ring
  have hval : (∑ s:S, ((χ s:ℂˣ):ℂ) * (κf s:ℂ)) = 0 := by
    have hrw : (∑ s:S, ((χ s:ℂˣ):ℂ) * (κf s:ℂ))
        = (∑ s:S, ((χ s:ℂˣ):ℂ)) * (κf 1:ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hconst s]
    rw [hrw, sum_char_self_z_ne_one hχ, zero_mul]
  rwa [hval] at hlim
end Chebotarev
end

-- CyclotomicNormResidue
noncomputable section
namespace Chebotarev
open NumberField
theorem cyclotomic_frob_acts_as_norm_power
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (𝔭:Ideal (𝓞 K))
    [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭) (hcop : (Ideal.absNorm 𝔭).Coprime m)
    (𝔓:Ideal (𝓞 L)) [𝔓.IsPrime] (hP:𝔓.LiesOver 𝔭) :
    haveI:Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hP
    ∀ ζ:L, ζ ∈ primitiveRoots m L →
      arithFrobAt (𝓞 K) Gal(L/K) 𝔓 ζ = ζ ^ Ideal.absNorm 𝔭 := by
  have:Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hP
  intro ζ hζmem
  set φ := arithFrobAt (𝓞 K) Gal(L/K) 𝔓
  have hζ:IsPrimitiveRoot ζ m := (mem_primitiveRoots (NeZero.pos m)).mp hζmem
  set z:𝓞 L := hζ.toInteger
  have hzc : (algebraMap (𝓞 L) L) z = ζ := rfl
  have hzpow:z ^ m = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  set q := Ideal.absNorm 𝔭
  have h𝔭ne:𝔭 ≠ ⊥ := UnramifiedIn.ne_bot K L hunr
  have hcopP : (Ideal.absNorm 𝔓).Coprime m := by
    rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔓 𝔭 ‹𝔭.IsPrime› h𝔭ne]
    exact Nat.Coprime.pow_left _ hcop
  have hN1:Ideal.absNorm 𝔓 ≠ 1 := fun h ↦ ‹𝔓.IsPrime›.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hmnotmem : (m:𝓞 L) ∉ 𝔓 := by
    intro hmem
    have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    rw [Ideal.absNorm_span_singleton, show ((m:ℕ):𝓞 L) = algebraMap ℤ (𝓞 L) (m:ℤ) by
        push_cast; rfl, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hd
    exact hN1 ((hcopP.pow_right _).eq_one_of_dvd hd)
  have hqcard:q = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K)) := by
    change Ideal.absNorm 𝔭 = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K))
    rw [show 𝔭 = 𝔓.under (𝓞 K) from Ideal.LiesOver.over (p := 𝔭) (P := 𝔓),
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have key := (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓).apply_of_pow_eq_one hzpow hmnotmem
  rw [← hqcard] at key
  have hmap := congrArg (algebraMap (𝓞 L) L) key
  rwa [map_pow,
    show (algebraMap (𝓞 L) L) ((MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) φ) z) = φ ζ from rfl,
    hzc] at hmap
private theorem pow_natModEq_pow_eq {S:Type*} [CommRing S] [IsDomain S] {μ:S} {n:ℕ}
    [NeZero n] (hμ:IsPrimitiveRoot μ n) {a b:ℕ} (h:μ ^ a = μ ^ b):a ≡ b [MOD n] :=
  hμ.eq_orderOf ▸ (hμ.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq.mp h
theorem autToPow_frobClass_out
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    {ζ:L} (hζ:IsPrimitiveRoot ζ m) (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime]
    (hunr:UnramifiedIn K L 𝔭) (hcop : (Ideal.absNorm 𝔭).Coprime m) :
    hζ.autToPow K ((frobClass K L 𝔭).out:L ≃ₐ[K] L) =
      ZMod.unitOfCoprime (Ideal.absNorm 𝔭) hcop := by
  obtain ⟨𝔓, h𝔓prime, h𝔓lo, _⟩ := ex_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  have := h𝔓prime
  have := h𝔓lo
  have:Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 h𝔓lo
  set φ:L ≃ₐ[K] L := arithFrobAt (𝓞 K) Gal(L/K) 𝔓
  have hclass:frobClass K L 𝔭 = ConjClasses.mk φ :=
    frobClass_mk_ArithFrobAt K L 𝔭 hunr φ 𝔓
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) h𝔓lo
  have hconj:IsConj ((frobClass K L 𝔭).out) φ := by
    apply ConjClasses.mk_eq_mk_iff_isConj.mp
    exact Eq.trans (Quotient.out_eq (frobClass K L 𝔭)) hclass
  rw [isConj_iff_eq.mp ((hζ.autToPow K).map_isConj hconj)]
  have hact:φ ζ = ζ ^ Ideal.absNorm 𝔭 :=
    cyclotomic_frob_acts_as_norm_power K L m 𝔭 hunr hcop 𝔓 h𝔓lo ζ
      ((mem_primitiveRoots (NeZero.pos m)).mpr hζ)
  have hspec := hζ.autToPow_spec K φ
  rw [hact] at hspec
  apply Units.ext
  rw [ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val ((hζ.autToPow K φ : (ZMod m)ˣ):ZMod m)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (pow_natModEq_pow_eq hζ hspec)
open scoped Pointwise in
private theorem smul_algebraMap_eq
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (F:IntermediateField K L) [IsGalois K F]
    (σ:L ≃ₐ[K] L) (y:𝓞 F) :
    haveI:IsScalarTower K F L := F.isScalarTower_mid'
    σ • (algebraMap (𝓞 F) (𝓞 L) y) = algebraMap (𝓞 F) (𝓞 L) ((σ.restrictNormal F) • y) := by
  have:IsScalarTower K F L := F.isScalarTower_mid'
  have hbridgeL : ∀ (g:L ≃ₐ[K] L) (x:𝓞 L), ((g • x:𝓞 L):L) = g • (x:L) := fun g x ↦
    by simpa [Algebra.smul_def] using
      (smul_distrib_smul (G := L ≃ₐ[K] L) (R := 𝓞 L) (S := L) g x 1).symm
  have hbridgeF : ∀ (g:F ≃ₐ[K] F) (z:𝓞 F), ((g • z:𝓞 F):F) = g • ((z:F)) := fun g z ↦
    by simpa [Algebra.smul_def] using
      (smul_distrib_smul (G := F ≃ₐ[K] F) (R := 𝓞 F) (S := F) g z 1).symm
  have hcoe : ∀ z:𝓞 F, ((algebraMap (𝓞 F) (𝓞 L) z:𝓞 L):L) = algebraMap F L (z:F) :=
    fun z ↦ by
      rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
        RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 F) F L]
  rw [RingOfIntegers.ext_iff]
  change ((σ • algebraMap (𝓞 F) (𝓞 L) y:𝓞 L):L)
      = ((algebraMap (𝓞 F) (𝓞 L) ((σ.restrictNormal F) • y):𝓞 L):L)
  rw [hbridgeL, hcoe y, hcoe ((σ.restrictNormal F) • y), hbridgeF, AlgEquiv.smul_def,
    AlgEquiv.smul_def, AlgEquiv.restrictNormal_commutes]
private theorem isArithFrobAt_restrictNormal
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (F:IntermediateField K L) [IsGalois K F] (σ:L ≃ₐ[K] L)
    (𝔓:Ideal (𝓞 L)) (hσ:IsArithFrobAt (𝓞 K) σ 𝔓) :
    haveI:IsScalarTower K F L := F.isScalarTower_mid'
    IsArithFrobAt (𝓞 K) (σ.restrictNormal F) (𝔓.under (𝓞 F)) := by
  have:IsScalarTower K F L := F.isScalarTower_mid'
  intro y
  rw [Ideal.under_under 𝔓, Ideal.under, Ideal.mem_comap, map_sub, map_pow,
    show (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 F) (σ.restrictNormal F)) y
        = (σ.restrictNormal F) • y from rfl, ← smul_algebraMap_eq K L F σ y]
  exact hσ (algebraMap (𝓞 F) (𝓞 L) y)
private theorem unramIn_intermediateField
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (F:IntermediateField K L) [IsGalois K F]
    (𝔭:Ideal (𝓞 K)) (hunr:UnramifiedIn K L 𝔭) :
    UnramifiedIn K (↥F) 𝔭 := by
  have:IsScalarTower K F L := F.isScalarTower_mid'
  have:IsScalarTower (𝓞 K) (𝓞 F) (𝓞 L) := inferInstance
  refine ⟨hunr.1, fun 𝔮 h𝔮max h𝔮lo ↦ ?_⟩
  have := h𝔮lo
  have := h𝔮max.isPrime
  obtain ⟨𝔓, h𝔓prime, h𝔓lo, -⟩ := ex_prime_liesOver (↥F) L 𝔮
    (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔮)
  have := h𝔓prime
  have := h𝔓lo
  have:𝔓.LiesOver 𝔭 := ⟨by rw [← Ideal.under_under (B := 𝓞 F) 𝔓, h𝔓lo.over.symm, h𝔮lo.over.symm]⟩
  have:Algebra.IsUnramifiedAt (𝓞 K) 𝔓 :=
    hunr.2 𝔓 (h𝔓prime.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓)) inferInstance
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) 𝔮 𝔓
private theorem frobClass_fixedField_one
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H:Subgroup Gal(L/K))
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭)
    (hmem : ((frobClass K L 𝔭).out:L ≃ₐ[K] L) ∈ H) :
    haveI:IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    frobClass K (↥(IntermediateField.fixedField H)) 𝔭 = ConjClasses.mk 1 := by
  set F := IntermediateField.fixedField H with hF
  have:IsScalarTower K F L := F.isScalarTower_mid'
  have:IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have:NumberField F := NumberField.of_intermediateField F
  obtain ⟨𝔓, h𝔓p, h𝔓lo, -⟩ := ex_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  have := h𝔓p
  have := h𝔓lo
  have:Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 h𝔓lo
  set σ:L ≃ₐ[K] L := arithFrobAt (𝓞 K) Gal(L/K) 𝔓
  have hclass:frobClass K L 𝔭 = ConjClasses.mk σ :=
    frobClass_mk_ArithFrobAt K L 𝔭 hunr σ 𝔓
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) h𝔓lo
  have hconj:IsConj σ ((frobClass K L 𝔭).out) := by
    apply ConjClasses.mk_eq_mk_iff_isConj.mp
    exact hclass.symm.trans (Quotient.out_eq (frobClass K L 𝔭)).symm
  have hσeq:σ = (frobClass K L 𝔭).out := by
    obtain ⟨c, hc⟩ := hconj
    rw [SemiconjBy, mul_comm' (c:Gal(L/K)) σ] at hc
    exact mul_right_cancel hc
  have hσfix:σ ∈ F.fixingSubgroup := by
    rw [hF, IntermediateField.fixingSubgroup_fixedField]
    exact hσeq ▸ hmem
  have hrestr:σ.restrictNormal F = 1 :=
    MonoidHom.mem_ker.mp <| (IntermediateField.restrictNormalHom_ker F).ge hσfix
  have h𝔮lo : (𝔓.under (𝓞 F)).LiesOver 𝔭 :=
    ⟨by rw [← Ideal.under_under (B := 𝓞 F) 𝔓]; exact h𝔓lo.over⟩
  have := h𝔮lo
  have hfrobF:IsArithFrobAt (𝓞 K) (σ.restrictNormal F) (𝔓.under (𝓞 F)) :=
    isArithFrobAt_restrictNormal K L F σ 𝔓 (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓)
  rw [frobClass_mk_ArithFrobAt K (↥F) 𝔭 (unramIn_intermediateField K L F 𝔭 hunr)
    (σ.restrictNormal F) (𝔓.under (𝓞 F)) hfrobF h𝔮lo, hrestr]
private theorem finrank_res_fixedField_one
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H:Subgroup Gal(L/K))
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭)
    (hmem : ((frobClass K L 𝔭).out:L ≃ₐ[K] L) ∈ H) :
    haveI:IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    haveI:NumberField (IntermediateField.fixedField H) :=
      NumberField.of_intermediateField _
    ∀ 𝔮:Ideal (𝓞 ↥(IntermediateField.fixedField H)), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 →
      Module.finrank (𝓞 K ⧸ 𝔮.under (𝓞 K)) (𝓞 ↥(IntermediateField.fixedField H) ⧸ 𝔮) = 1 := by
  set F := IntermediateField.fixedField H
  have:IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have:NumberField F := NumberField.of_intermediateField F
  have hunrF:UnramifiedIn K (↥F) 𝔭 := unramIn_intermediateField K L F 𝔭 hunr
  have hfc:frobClass K (↥F) 𝔭 = ConjClasses.mk (1:Gal(↥F/K)) :=
    frobClass_fixedField_one K L H 𝔭 hunr hmem
  intro 𝔮 h𝔮p h𝔮lo
  have := h𝔮p
  have := h𝔮lo
  rw [finrank_res_orderOf K (↥F) (1:Gal(↥F/K)) (ConjClasses.mk 1) rfl 𝔭 hunrF hfc 𝔮
    h𝔮lo, orderOf_one]
private theorem ct_primesOver_fixedField_finrank
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H:Subgroup Gal(L/K))
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭)
    (hmem : ((frobClass K L 𝔭).out:L ≃ₐ[K] L) ∈ H) :
    Nat.card {𝔮:Ideal (𝓞 ↥(IntermediateField.fixedField H)) //
        𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} =
      Module.finrank K ↥(IntermediateField.fixedField H) := by
  set F := IntermediateField.fixedField H
  have:IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have:NumberField F := NumberField.of_intermediateField F
  have hunrF:UnramifiedIn K (↥F) 𝔭 := unramIn_intermediateField K L F 𝔭 hunr
  have hresdeg := finrank_res_fixedField_one K L H 𝔭 hunr hmem
  obtain ⟨𝔮₀, h𝔮₀p, h𝔮₀lo, -⟩ := ex_prime_liesOver K (↥F) 𝔭 (UnramifiedIn.ne_bot K L hunr)
  have := h𝔮₀p
  have := h𝔮₀lo
  have hcard := ct_primesAbove_mul_finrank_eq K (↥F) 𝔭 hunrF 𝔮₀ h𝔮₀lo
  rw [hresdeg 𝔮₀ h𝔮₀p h𝔮₀lo, mul_one] at hcard
  rw [hcard, IsGalois.card_aut_eq_finrank K (↥F)]
private theorem norm_liesOver_fixedField
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H:Subgroup Gal(L/K))
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (hunr:UnramifiedIn K L 𝔭)
    (hmem : ((frobClass K L 𝔭).out:L ≃ₐ[K] L) ∈ H) :
    haveI:IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    haveI:NumberField (IntermediateField.fixedField H) :=
      NumberField.of_intermediateField _
    ∀ 𝔮:Ideal (𝓞 ↥(IntermediateField.fixedField H)), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 →
      Ideal.absNorm 𝔮 = Ideal.absNorm 𝔭 := by
  set F := IntermediateField.fixedField H
  have:IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have:NumberField F := NumberField.of_intermediateField F
  have hresdeg := finrank_res_fixedField_one K L H 𝔭 hunr hmem
  intro 𝔮 h𝔮p h𝔮lo
  have := h𝔮p
  have := h𝔮lo
  have hinert : (𝔮.under (𝓞 K)).inertiaDeg' 𝔮 = 1 := by
    rw [Ideal.inertiaDeg'_algebraMap]
    exact hresdeg 𝔮 h𝔮p h𝔮lo
  have hunder:𝔮.under (𝓞 K) = 𝔭 := h𝔮lo.over.symm
  rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔮 (𝔮.under (𝓞 K)) inferInstance
    (hunder ▸ UnramifiedIn.ne_bot K L hunr), hinert, pow_one, hunder]
section CoprimeRestrictedComparison
variable (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (m:ℕ) [NeZero m]
private theorem primeSum_unram_coprime_div_log_lim_one :
    Filter.Tendsto
      (fun s:ℝ ↦
        primeSum
            {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s
          / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  set Uc:Set (Ideal (𝓞 K)) :=
    {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m}
  set D:Set (Ideal (𝓞 K)) :=
    {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ (UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m)}
  have hdisj:Disjoint Uc D :=
    Set.disjoint_left.mpr fun 𝔭 hc hd ↦ hd.2.2 ⟨hc.2.1, hc.2.2⟩
  have hcover : ∀ 𝔭:Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∈ Uc ∪ D := fun 𝔭 hp hne ↦ by
    by_cases h:UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m
    · exact Or.inl ⟨hp, h.1, h.2⟩
    · exact Or.inr ⟨hp, hne, h⟩
  have hDfin:D.Finite := by
    refine ((fin_ramIn K L).union (fin_badPrimes K m)).subset ?_
    rintro 𝔭 ⟨hp, hne, hnot⟩
    by_cases hunr:UnramifiedIn K L 𝔭
    · exact Or.inr ⟨hp, hne, fun hcop ↦ hnot ⟨hunr, hcop⟩⟩
    · exact Or.inl ⟨hp, hne, hunr⟩
  obtain ⟨CD, hCD⟩ : ∃ CD:ℝ, ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1), primeSum D s ≤ CD := by
    refine ⟨Nat.card {𝔭:Ideal (𝓞 K) // 𝔭 ∈ D ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_Ioi] at hs
    exact primeSum_ct_fin K hDfin (by linarith)
  have hDzero:Filter.Tendsto (fun s:ℝ ↦ primeSum D s / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hL := lim_log_one_div_sub_one_top
    refine squeeze_zero_norm' ?_ (Filter.Tendsto.div_atTop tendsto_const_nhds hL (a := CD))
    filter_upwards [hCD, hL.eventually_gt_atTop 0] with s hub hLpos
    have hDnn : 0 ≤ primeSum D s := by
      rw [primeSum_def]
      exact tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (div_nonneg hDnn hLpos.le)]
    gcongr
  have hcomb:Filter.Tendsto (fun s:ℝ ↦
      primeSum (Set.univ:Set (Ideal (𝓞 K))) s / Real.log (1 / (s - 1))
        - primeSum D s / Real.log (1 / (s - 1))) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    simpa using (primeSum_univ_lim_log K).sub hDzero
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hadd:primeSum Uc s + primeSum D s =
      primeSum (Set.univ:Set (Ideal (𝓞 K))) s := by
    rw [← primeSum_union_disjoint hdisj hs,
      primeSum_univ_forall_prime_mem hcover s]
  rw [← sub_div, ← hadd, add_sub_cancel_right]
omit [IsGalois K L] [NeZero m] in
private theorem fin_primesLiesOver_ne_bot (F:IntermediateField K L) [IsGalois K F]
    (𝔭:Ideal (𝓞 K)) [𝔭.IsMaximal] :
    haveI:NumberField F := NumberField.of_intermediateField F
    Finite {𝔮:Ideal (𝓞 ↥F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} := by
  have:NumberField F := NumberField.of_intermediateField F
  have:Finite (𝔭.primesOver (𝓞 ↥F)) :=
    (IsDedekindDomain.primesOver_finite 𝔭 (𝓞 ↥F)).to_subtype
  refine Finite.of_injective (β := 𝔭.primesOver (𝓞 ↥F)) (fun y ↦ ⟨y.1, y.2.1, y.2.2.1⟩)
    fun a b hab ↦ Subtype.ext ?_
  exact congrArg (Subtype.val:𝔭.primesOver (𝓞 ↥F) → _) hab
omit [NeZero m] in
private theorem primeSum_under_finrank_mul [IsMulCommutative Gal(L/K)]
    (H:Subgroup Gal(L/K))
    (hsplit : ∀ 𝔭:Ideal (𝓞 K), 𝔭.IsPrime → UnramifiedIn K L 𝔭 → (Ideal.absNorm 𝔭).Coprime m →
      Nat.card {𝔮:Ideal (𝓞 ↥(IntermediateField.fixedField H)) //
          𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} = Module.finrank K ↥(IntermediateField.fixedField H)
        ∧ ∀ 𝔮:Ideal (𝓞 ↥(IntermediateField.fixedField H)), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 →
            Ideal.absNorm 𝔮 = Ideal.absNorm 𝔭)
    {s:ℝ} (hs : 1 < s) :
    haveI:IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    haveI:NumberField (IntermediateField.fixedField H) := NumberField.of_intermediateField _
    primeSum {𝔮:Ideal (𝓞 ↥(IntermediateField.fixedField H)) | 𝔮.IsPrime ∧
        UnramifiedIn K L (𝔮.under (𝓞 K)) ∧ (Ideal.absNorm (𝔮.under (𝓞 K))).Coprime m} s
      = (Module.finrank K ↥(IntermediateField.fixedField H):ℝ) * primeSum
          {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s := by
  set F := IntermediateField.fixedField H
  have:IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have:NumberField F := NumberField.of_intermediateField F
  set U:Set (Ideal (𝓞 K)) :=
    {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m}
  set V:Set (Ideal (𝓞 F)) :=
    {𝔮 | 𝔮.IsPrime ∧ UnramifiedIn K L (𝔮.under (𝓞 K)) ∧ (Ideal.absNorm (𝔮.under (𝓞 K))).Coprime m}
  set IU := {𝔭:Ideal (𝓞 K) // 𝔭 ∈ U ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set IV := {𝔮:Ideal (𝓞 F) // 𝔮 ∈ V ∧ 𝔮.IsPrime ∧ 𝔮 ≠ ⊥}
  have hφ_mem : ∀ 𝔮:IV, (𝔮.1.under (𝓞 K)) ∈ U ∧ (𝔮.1.under (𝓞 K)).IsPrime
      ∧ (𝔮.1.under (𝓞 K)) ≠ ⊥ := fun 𝔮 ↦ by
    have := 𝔮.2.2.1
    exact ⟨⟨inferInstance, 𝔮.2.1.2.1, 𝔮.2.1.2.2⟩, inferInstance,
      Ideal.IsIntegral.comap_ne_bot (𝓞 K) 𝔮.2.2.2⟩
  set φ:IV → IU := fun 𝔮 ↦ ⟨𝔮.1.under (𝓞 K), hφ_mem 𝔮⟩
  set e := Equiv.sigmaFiberEquiv φ
  have hsummSig:Summable (fun p:Σ 𝔭:IU, {𝔮:IV // φ 𝔮 = 𝔭} ↦
      (Ideal.absNorm (e p).1:ℝ) ^ (-s)) :=
    (e.summable_iff (f := fun 𝔮:IV ↦ (Ideal.absNorm 𝔮.1:ℝ) ^ (-s))).mpr
      (summ_prime_norm_rpow V hs)
  rw [primeSum_def, ← e.tsum_eq (fun 𝔮:IV ↦ (Ideal.absNorm (𝔮.1):ℝ) ^ (-s)),
    hsummSig.tsum_sigma, primeSum_def, ← tsum_mul_left]
  refine tsum_congr (fun 𝔭 ↦ ?_)
  have := 𝔭.2.2.1
  have hfibeq : {𝔮:IV // φ 𝔮 = 𝔭} ≃
      {𝔮:Ideal (𝓞 F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭.1 ∧ 𝔮 ≠ ⊥} :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.2.1, ⟨(Subtype.ext_iff.mp x.2).symm⟩, x.1.2.2.2⟩
      invFun := fun y ↦ ⟨⟨y.1, ⟨y.2.1, by
          have := y.2.1
          have := y.2.2.1
          exact (y.2.2.1.over ▸ 𝔭.2.1.2:UnramifiedIn K L (y.1.under (𝓞 K)) ∧
            (Ideal.absNorm (y.1.under (𝓞 K))).Coprime m)⟩, y.2.1, y.2.2.2⟩,
        Subtype.ext (haveI := y.2.2.1; y.2.2.1.over.symm)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hconst : ∀ x : {𝔮:IV // φ 𝔮 = 𝔭}, (Ideal.absNorm (e ⟨𝔭, x⟩).1:ℝ) ^ (-s)
      = (Ideal.absNorm 𝔭.1:ℝ) ^ (-s) := fun x ↦ by
    change (Ideal.absNorm x.1.1:ℝ) ^ (-s) = (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)
    rw [(hsplit 𝔭.1 𝔭.2.2.1 𝔭.2.1.2.1 𝔭.2.1.2.2).2 x.1.1 x.1.2.2.1 ⟨(Subtype.ext_iff.mp x.2).symm⟩]
  have:𝔭.1.IsMaximal := 𝔭.2.2.1.isMaximal 𝔭.2.2.2
  have:Finite {𝔮:Ideal (𝓞 F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭.1 ∧ 𝔮 ≠ ⊥} :=
    fin_primesLiesOver_ne_bot K L F 𝔭.1
  have:Finite {𝔮:IV // φ 𝔮 = 𝔭} := Finite.of_equiv _ hfibeq.symm
  rw [tsum_congr hconst, tsum_const, Nat.card_congr hfibeq,
    (hsplit 𝔭.1 𝔭.2.2.1 𝔭.2.1.2.1 𝔭.2.1.2.2).1, nsmul_eq_mul, mul_comm]
omit [NeZero m] in
private theorem finrank_mul_unram_coprime_univ
    [IsMulCommutative Gal(L/K)] (H:Subgroup Gal(L/K))
    (hH : ∀ 𝔭:Ideal (𝓞 K), ∀ _:𝔭.IsPrime, 𝔭 ≠ ⊥ → UnramifiedIn K L 𝔭 →
      (Ideal.absNorm 𝔭).Coprime m → ((frobClass K L 𝔭).out:L ≃ₐ[K] L) ∈ H)
    {s:ℝ} (hs : 1 < s) :
    (Module.finrank K ↥(IntermediateField.fixedField H):ℝ) *
        primeSum
          {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s
      ≤ primeSum (Set.univ:Set (Ideal (𝓞 ↥(IntermediateField.fixedField H)))) s := by
  set F := IntermediateField.fixedField H
  have:IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have:NumberField F := NumberField.of_intermediateField F
  have hsplit : ∀ 𝔭:Ideal (𝓞 K), 𝔭.IsPrime → UnramifiedIn K L 𝔭 → (Ideal.absNorm 𝔭).Coprime m →
      Nat.card {𝔮:Ideal (𝓞 F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} = Module.finrank K ↥F
        ∧ ∀ 𝔮:Ideal (𝓞 F), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 → Ideal.absNorm 𝔮 = Ideal.absNorm 𝔭 :=
    fun 𝔭 h𝔭p h𝔭unr h𝔭cop ↦
      ⟨ct_primesOver_fixedField_finrank K L H 𝔭 h𝔭unr
          (hH 𝔭 h𝔭p (UnramifiedIn.ne_bot K L h𝔭unr) h𝔭unr h𝔭cop),
        norm_liesOver_fixedField K L H 𝔭 h𝔭unr
          (hH 𝔭 h𝔭p (UnramifiedIn.ne_bot K L h𝔭unr) h𝔭unr h𝔭cop)⟩
  rw [← primeSum_under_finrank_mul K L m H hsplit hs]
  exact primeSum_subset (Set.subset_univ _) hs
private theorem finrank_fixedField_one_forall_frob_mem_coprime
    [IsMulCommutative Gal(L/K)] (H:Subgroup Gal(L/K))
    (hH : ∀ 𝔭:Ideal (𝓞 K), ∀ _:𝔭.IsPrime, 𝔭 ≠ ⊥ → UnramifiedIn K L 𝔭 →
      (Ideal.absNorm 𝔭).Coprime m → ((frobClass K L 𝔭).out:L ≃ₐ[K] L) ∈ H) :
    Module.finrank K (IntermediateField.fixedField H) ≤ 1 := by
  set F := IntermediateField.fixedField H
  have:IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have:NumberField F := NumberField.of_intermediateField F
  set d:ℕ := Module.finrank K ↥F
  rw [← Nat.cast_le (α := ℝ), Nat.cast_one]
  set A:ℝ → ℝ := fun s ↦ primeSum
    {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s
  set B:ℝ → ℝ := fun s ↦
    primeSum (Set.univ:Set (Ideal (𝓞 ↥F))) s
  have hAtend:Filter.Tendsto (fun s ↦ A s / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    primeSum_unram_coprime_div_log_lim_one K L m
  have hBtend:Filter.Tendsto (fun s ↦ B s / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    primeSum_univ_lim_log (↥F)
  have hLpos : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1), 0 < Real.log (1 / (s - 1)) :=
    lim_log_one_div_sub_one_top.eventually_gt_atTop 0
  have hev : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
      (d:ℝ) * (A s / Real.log (1 / (s - 1))) ≤ B s / Real.log (1 / (s - 1)) := by
    filter_upwards [hLpos, self_mem_nhdsWithin] with s hLs hs1
    simp only [Set.mem_Ioi] at hs1
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (finrank_mul_unram_coprime_univ K L m H hH hs1) hLs.le
  have hlim := le_of_tendsto_of_tendsto (hAtend.const_mul (d:ℝ)) hBtend hev
  simpa using hlim
theorem subgroup_top_forall_frob_mem_coprime
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m] (H:Subgroup Gal(L/K))
    (hH : ∀ 𝔭:Ideal (𝓞 K), ∀ _:𝔭.IsPrime, 𝔭 ≠ ⊥ → UnramifiedIn K L 𝔭 →
      (Ideal.absNorm 𝔭).Coprime m → ((frobClass K L 𝔭).out:L ≃ₐ[K] L) ∈ H) :
    H = ⊤ := by
  rw [← Subgroup.card_eq_iff_eq_top]
  have hfk:Module.finrank K (IntermediateField.fixedField H) = 1 :=
    le_antisymm (finrank_fixedField_one_forall_frob_mem_coprime K L m H hH)
      Module.finrank_pos
  have htower := Module.finrank_mul_finrank K (IntermediateField.fixedField H) L
  rw [hfk, one_mul] at htower
  rw [IsGalois.card_aut_eq_finrank K L, ← htower, IntermediateField.finrank_fixedField_eq_card H]
end CoprimeRestrictedComparison
end Chebotarev
end

-- ZetaProduct
noncomputable section
open NumberField
namespace Chebotarev
abbrev galChar
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Type _ := Gal(L/K) →* ℂˣ
open Classical in
noncomputable def idealChar (K L:Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (χ:galChar K L) (𝔞:Ideal (𝓞 K)):ℂ :=
  ∏ 𝔭 ∈ (UniqueFactorizationMonoid.normalizedFactors 𝔞).toFinset,
    (if UnramifiedIn K L 𝔭 then (χ (frobClass K L 𝔭).out:ℂ) else 0)
      ^ (UniqueFactorizationMonoid.normalizedFactors 𝔞).count 𝔭
open Classical in
private theorem idealChar_map_prod
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) (𝔞:Ideal (𝓞 K)) :
    idealChar K L χ 𝔞 =
      ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map
        (fun 𝔭 ↦ if UnramifiedIn K L 𝔭 then (χ (frobClass K L 𝔭).out:ℂ) else 0)).prod := by
  rw [idealChar, Finset.prod_multiset_map_count]
open Classical in
theorem idealChar_apply_prime
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭:𝔭 ≠ ⊥) :
    idealChar K L χ 𝔭 =
      if UnramifiedIn K L 𝔭 then (χ (frobClass K L 𝔭).out:ℂ) else 0 := by
  rw [idealChar_map_prod, UniqueFactorizationMonoid.normalizedFactors_irreducible
    (Ideal.prime_of_isPrime h𝔭 ‹_›).irreducible, normalize_eq, Multiset.map_singleton,
    Multiset.prod_singleton]
theorem idealChar_mul
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) {𝔞 𝔟:Ideal (𝓞 K)} (h𝔞:𝔞 ≠ ⊥) (h𝔟:𝔟 ≠ ⊥) :
    idealChar K L χ (𝔞 * 𝔟) =
      idealChar K L χ 𝔞 * idealChar K L χ 𝔟 := by
  rw [idealChar_map_prod, idealChar_map_prod,
    idealChar_map_prod, UniqueFactorizationMonoid.normalizedFactors_mul h𝔞 h𝔟,
    Multiset.map_add, Multiset.prod_add]
@[simp] theorem idealChar_one
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) :
    idealChar K L χ ⊤ = 1 := by
  rw [idealChar_map_prod, ← Ideal.one_eq_top,
    UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
private theorem norm_galChar_out
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) (c:ConjClasses Gal(L/K)) :
    ‖(χ c.out:ℂ)‖ = 1 :=
  (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite c.out)).norm_eq_one
open Classical in
private theorem norm_idealChar_one
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) (𝔞:Ideal (𝓞 K)) :
    ‖idealChar K L χ 𝔞‖ ≤ 1 := by
  rw [idealChar, norm_prod]
  refine Finset.prod_le_one (fun i _ ↦ norm_nonneg _) (fun 𝔭 _ ↦ ?_)
  rw [norm_pow]
  by_cases h:UnramifiedIn K L 𝔭
  · rw [if_pos h, norm_galChar_out, one_pow]
  · rw [if_neg h, norm_zero]
    exact zero_pow_le_one _
theorem ex_artinL_eulerProduct_abelian
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [_hAb:IsMulCommutative Gal(L/K)] (χ:galChar K L) :
    ∀ s:ℂ, 1 < s.re →
      (∏' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (1 - (χ (frobClass K L 𝔭.1).out:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥},
            idealChar K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s) := by
  intro s hs
  set w:Ideal (𝓞 K) → ℂ := idealChar K L χ with hw
  rw [← weighted_eulerProduct_tsum K (s := s) hs w (idealChar_one K L χ)
    (fun {𝔞 𝔟} h𝔞 h𝔟 ↦ idealChar_mul K L χ h𝔞 h𝔟)
    (norm_idealChar_one K L χ)]
  set g : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} →
      {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := fun 𝔭 ↦ ⟨𝔭.1, 𝔭.2.1, 𝔭.2.2.ne_bot⟩ with hg
  set f : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℂ :=
    fun 𝔭 ↦ (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹ with hf
  have hg_inj:Function.Injective g := fun _ _ hab ↦
    Subtype.ext (congrArg (fun x : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ x.1) hab)
  have hsupp:Function.mulSupport f ⊆ Set.range g := by
    intro 𝔭 hmem
    simp only [Function.mem_mulSupport, hf] at hmem
    have := 𝔭.2.1
    have hunr:UnramifiedIn K L 𝔭.1 := by
      by_contra hnr
      apply hmem
      rw [hw, idealChar_apply_prime K L χ 𝔭.1 𝔭.2.2, if_neg hnr, zero_mul, sub_zero,
        inv_one]
    exact ⟨⟨𝔭.1, 𝔭.2.1, hunr⟩, rfl⟩
  rw [← hg_inj.tprod_eq hsupp]
  refine tprod_congr fun 𝔭 ↦ ?_
  simp only [hf, hg, hw]
  have := 𝔭.2.1
  rw [idealChar_apply_prime K L χ 𝔭.1 𝔭.2.2.ne_bot, if_pos 𝔭.2.2]
private theorem prod_one_sub_nthRoots (f:ℕ) (hf : 0 < f) (Y:ℂ) :
    ∏ ζ ∈ Polynomial.nthRootsFinset f (1:ℂ), (1 - ζ * Y) = 1 - Y ^ f := by
  rw [← (Complex.isPrimitiveRoot_exp f hf.ne').pow_sub_pow_eq_prod_sub_mul 1 Y hf, one_pow]
private noncomputable def charEval {G:Type*} [CommGroup G] [Finite G] (σ:G) :
    (G →* ℂˣ) →* ℂˣ := (CommGroup.monoidHomMonoidHomEquiv G ℂ).symm σ
private theorem charEval_apply {G:Type*} [CommGroup G] [Finite G] (σ:G) (φ:G →* ℂˣ) :
    charEval σ φ = φ σ := by rw [charEval, CommGroup.monoidHomMonoidHomEquiv_symm_apply_apply]
private theorem charEval_ker_ct {G:Type*} [CommGroup G] [Finite G] (σ:G) :
    Nat.card (charEval σ).ker = Nat.card G / orderOf σ := by
  have h1 : (charEval σ).ker = (MonoidHom.domRestrictHom (Subgroup.zpowers σ) ℂˣ).ker := by
    ext φ
    simp only [MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply,
      MonoidHom.domRestrict_eq_one_iff]
    refine ⟨fun hφ y hy ↦ ?_, fun hφ ↦ ?_⟩
    · rw [charEval_apply] at hφ
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      rw [map_zpow, hφ, one_zpow]
    · rw [charEval_apply]
      exact hφ σ (Subgroup.mem_zpowers σ)
  rw [h1, CommGroup.card_domRestrictHom_ker]
  have hpos : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  have key:Nat.card G = Nat.card (G ⧸ Subgroup.zpowers σ) * orderOf σ := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers σ), Nat.card_zpowers]
  rw [key, Nat.mul_div_cancel _ hpos]
open Finset in
private theorem prod_galChar_one_sub {G:Type*} [CommGroup G] [Finite G]
    [Fintype (G →* ℂˣ)] (σ:G) (Y:ℂ) :
    ∏ χ:G →* ℂˣ, (1 - ((χ σ:ℂˣ):ℂ) * Y)
      = (1 - Y ^ orderOf σ) ^ (Nat.card G / orderOf σ) := by
  classical
  set f := orderOf σ with hf
  have hfpos : 0 < f := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  set evC : (G →* ℂˣ) →* ℂ := (Units.coeHom ℂ).comp (charEval σ) with hevC
  have hevC_apply : ∀ χ:G →* ℂˣ, evC χ = ((χ σ:ℂˣ):ℂ) := fun χ ↦ by
    rw [hevC, MonoidHom.comp_apply, Units.coeHom_apply, charEval_apply]
  have hfib1 : #{χ:G →* ℂˣ | evC χ = 1} = Nat.card (charEval σ).ker := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun χ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker, hevC_apply]
    rw [Units.val_eq_one, ← charEval_apply σ χ]
  have huniform : ∀ c ∈ Set.range evC, #{χ:G →* ℂˣ | evC χ = c} = Nat.card (charEval σ).ker := by
    intro c hc
    rw [MonoidHom.card_fiber_eq_of_mem_range evC hc (⟨1, map_one _⟩ : (1:ℂ) ∈ Set.range evC),
      hfib1]
  set t:Finset ℂ := Polynomial.nthRootsFinset f (1:ℂ) with ht
  have hmaps : ∀ χ ∈ (Finset.univ:Finset (G →* ℂˣ)), evC χ ∈ t := by
    intro χ _
    rw [ht, Polynomial.mem_nthRootsFinset hfpos, hevC_apply,
      ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have hsub:Finset.univ.image evC ⊆ t := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨χ, _, rfl⟩ := hc
    exact hmaps χ (Finset.mem_univ χ)
  have hcardG:Nat.card G = (Finset.univ.image evC).card * Nat.card (charEval σ).ker := by
    have hsum := Finset.card_eq_sum_card_image evC (Finset.univ:Finset (G →* ℂˣ))
    rw [show (Finset.univ:Finset (G →* ℂˣ)).card = Nat.card (G →* ℂˣ) by
      rw [Nat.card_eq_fintype_card, Finset.card_univ],
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity] at hsum
    rw [hsum, Finset.sum_congr rfl (fun c hc ↦ huniform c ?_), Finset.sum_const, smul_eq_mul]
    rw [Finset.mem_image] at hc
    obtain ⟨χ, _, rfl⟩ := hc
    exact Set.mem_range_self χ
  have himgcard : (Finset.univ.image evC).card = f := by
    have hdvd:f ∣ Nat.card G := orderOf_dvd_natCard σ
    have hkereq:Nat.card (charEval σ).ker = Nat.card G / f := charEval_ker_ct σ
    rw [hkereq] at hcardG
    exact Nat.eq_of_mul_eq_mul_right (hkereq ▸ Nat.card_pos)
      (by rw [← hcardG, Nat.mul_div_cancel' hdvd])
  have himg:Finset.univ.image evC = t :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [himgcard, ht, (Complex.isPrimitiveRoot_exp f hfpos.ne').card_nthRootsFinset])
  have hfiber := Finset.prod_fiberwise_of_maps_to' (s := (Finset.univ:Finset (G →* ℂˣ)))
    (t := t) (g := evC) (f := fun c:ℂ ↦ 1 - c * Y) hmaps
  have hLHS : ∏ χ:G →* ℂˣ, (1 - ((χ σ:ℂˣ):ℂ) * Y)
      = ∏ χ:G →* ℂˣ, (1 - evC χ * Y) :=
    Finset.prod_congr rfl fun χ _ ↦ by rw [hevC_apply]
  rw [hLHS, ← hfiber]
  have hinner : ∀ c ∈ t, (∏ _χ ∈ {χ ∈ (Finset.univ:Finset (G →* ℂˣ)) | evC χ = c},
      (1 - c * Y)) = (1 - c * Y) ^ Nat.card (charEval σ).ker := by
    intro c hc
    have hrange:c ∈ Set.range evC := by
      rw [← himg, Finset.mem_image] at hc
      obtain ⟨χ, _, rfl⟩ := hc
      exact Set.mem_range_self χ
    rw [Finset.prod_const, huniform c hrange]
  rw [Finset.prod_congr rfl hinner, charEval_ker_ct σ, Finset.prod_pow, ht,
    prod_one_sub_nthRoots f hfpos Y]
private theorem cpow_neg_norm_pow {a b:ℕ} (f:ℕ) (s:ℂ)
    (h:b = a ^ f) : ((b:ℂ)) ^ (-s) = ((a:ℂ) ^ (-s)) ^ f := by
  rw [h, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
theorem dZeta_local_factor_product_artin_local
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime]
    (_hunr:UnramifiedIn K L 𝔭) (s:ℂ) (_hs : 1 < s.re) :
    ∏' 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹
      = ∏' χ:galChar K L,
        (1 - (χ (frobClass K L 𝔭).out:ℂ) * (Ideal.absNorm 𝔭:ℂ) ^ (-s))⁻¹ := by
  classical
  open scoped IsMulCommutative in
  let:CommGroup Gal(L/K) := inferInstance
  set σ:Gal(L/K) := (frobClass K L 𝔭).out
  set Y:ℂ := (Ideal.absNorm 𝔭:ℂ) ^ (-s) with hY
  set f:ℕ := orderOf σ with hf
  have:Fintype Gal(L/K) := Fintype.ofFinite _
  have:Fintype (Gal(L/K) →* ℂˣ) := Fintype.ofFinite _
  have hfpos : 0 < f := hf ▸ orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  have hcount:Nat.card {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥}
      = Nat.card Gal(L/K) / f := by
    have hmul := ct_primesAbove_mul_orderOf_eq K L σ (frobClass K L 𝔭)
      (Quotient.out_eq _) 𝔭 _hunr rfl
    rw [← hf] at hmul
    exact (Nat.div_eq_of_eq_mul_left hfpos hmul.symm).symm
  have hRHS : (∏' χ:galChar K L,
        (1 - ((χ σ:ℂˣ):ℂ) * Y)⁻¹)
      = ((1 - Y ^ f) ^ (Nat.card Gal(L/K) / f))⁻¹ := by
    erw [tprod_fintype, Finset.prod_inv_distrib, prod_galChar_one_sub σ Y, hf]
  have hpbot:𝔭 ≠ ⊥ := UnramifiedIn.ne_bot K L _hunr
  have:𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal hpbot
  have:Finite (𝔭.primesOver (𝓞 L)) := (IsDedekindDomain.primesOver_finite 𝔭 (𝓞 L)).to_subtype
  have:Finite {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} :=
    Finite.of_injective
      (fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} ↦
        (⟨𝔓.1, 𝔓.2.1, 𝔓.2.2.1⟩ : 𝔭.primesOver (𝓞 L)))
      fun _ _ hab ↦ Subtype.ext
        (congrArg (fun z : 𝔭.primesOver (𝓞 L) => z.1) hab)
  have:Fintype {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} := Fintype.ofFinite _
  have hterm : ∀ 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥},
      (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹ = (1 - Y ^ f)⁻¹ := by
    intro 𝔓
    have := 𝔓.2.1
    have hlo:𝔓.1.LiesOver 𝔭 := 𝔓.2.2.1
    have hdeg : (𝔓.1.under (𝓞 K)).inertiaDeg' 𝔓.1 = f := by
      rw [Ideal.inertiaDeg'_algebraMap, hf]
      exact finrank_res_orderOf K L σ (frobClass K L 𝔭) (Quotient.out_eq _)
        𝔭 _hunr rfl 𝔓.1 hlo
    have:𝔓.1.LiesOver (𝔓.1.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := 𝔓.1)
    have hpubot:𝔓.1.under (𝓞 K) ≠ ⊥ := hlo.over ▸ hpbot
    have : (𝔓.1.under (𝓞 K)).IsPrime := hlo.over ▸ ‹𝔭.IsPrime›
    have hnorm:Ideal.absNorm 𝔓.1 = Ideal.absNorm 𝔭 ^ f := by
      rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔓.1 (𝔓.1.under (𝓞 K)) inferInstance hpubot,
        hdeg, ← hlo.over]
    rw [cpow_neg_norm_pow f s hnorm, hY]
  rw [tprod_congr hterm, tprod_fintype, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hcount, hRHS, Nat.card_eq_fintype_card, inv_pow]
open Classical in
noncomputable def frobIdeal (K L:Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (𝔞:Ideal (𝓞 K)):Gal(L/K) :=
  letI:CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map
    (fun 𝔭 ↦ (frobClass K L 𝔭).out)).prod
open Classical in
@[simp] theorem frobIdeal_apply_prime
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭:𝔭 ≠ ⊥) :
    frobIdeal K L 𝔭 = (frobClass K L 𝔭).out := by
  let:CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  rw [frobIdeal, UniqueFactorizationMonoid.normalizedFactors_irreducible
    (Ideal.prime_of_isPrime h𝔭 ‹_›).irreducible, normalize_eq, Multiset.map_singleton,
    Multiset.prod_singleton]
theorem frobIdeal_mul
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] {𝔞 𝔟:Ideal (𝓞 K)} (h𝔞:𝔞 ≠ ⊥) (h𝔟:𝔟 ≠ ⊥) :
    frobIdeal K L (𝔞 * 𝔟) = frobIdeal K L 𝔞 * frobIdeal K L 𝔟 := by
  let:CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  rw [frobIdeal, frobIdeal, frobIdeal,
    UniqueFactorizationMonoid.normalizedFactors_mul h𝔞 h𝔟, Multiset.map_add, Multiset.prod_add]
@[simp] theorem frobIdeal_one
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] :
    frobIdeal K L ⊤ = 1 := by
  let:CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  rw [frobIdeal, ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one,
    Multiset.map_zero, Multiset.prod_zero]
open Classical in
theorem idealChar_char_frobIdeal
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ:galChar K L) {𝔞:Ideal (𝓞 K)}
    (hU : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) :
    idealChar K L χ 𝔞 = (χ (frobIdeal K L 𝔞):ℂ) := by
  let:CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  have hfrob : (χ (frobIdeal K L 𝔞):ℂ) =
      ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map
        (fun 𝔭 ↦ (χ (frobClass K L 𝔭).out:ℂ))).prod := by
    rw [frobIdeal, map_multiset_prod, ← Units.coeHom_apply, map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    rfl
  rw [idealChar_map_prod, hfrob]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun 𝔭 h𝔭 ↦ ?_)
  rw [if_pos (hU 𝔭 h𝔭)]
open Classical in
private theorem unramIn_mem_normalizedFactors_idealChar_ne_z
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) {𝔞 𝔭:Ideal (𝓞 K)} (h:idealChar K L χ 𝔞 ≠ 0)
    (h𝔭:𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞):UnramifiedIn K L 𝔭 := by
  by_contra hnr
  refine h ?_
  rw [idealChar_map_prod]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨𝔭, h𝔭, if_neg hnr⟩)
open Classical in
theorem ct_valueFibre_ct_unram_frobValueFibre
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ:galChar K L) (ζ:ℂ) (hζ:ζ ≠ 0) (N:ℕ) :
    Nat.card {𝔞:Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ idealChar K L χ 𝔞 = ζ}
        = Nat.card {𝔞:Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              (χ (frobIdeal K L 𝔞):ℂ) = ζ} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun 𝔞 ↦ and_congr_right fun h𝔞 ↦
    and_congr_right fun _hN ↦ ?_)
  constructor
  · intro hval
    have hU : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭 :=
      fun 𝔭 ↦ unramIn_mem_normalizedFactors_idealChar_ne_z K L χ
        (hval ▸ hζ)
    exact ⟨hU, by rwa [← idealChar_char_frobIdeal K L m χ hU]⟩
  · rintro ⟨hU, hfrob⟩
    rw [idealChar_char_frobIdeal K L m χ hU]
    exact hfrob
theorem charFibre_mem_range {G:Type*} [CommGroup G] [Finite G] (χ:G →* ℂˣ) (ζ:ℂˣ)
    (hζ:ζ ^ orderOf χ = 1) :
    ∃ g:G, χ g = ζ := by
  classical
  have:NeZero (orderOf χ) := ⟨(orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)).ne'⟩
  have:Finite (MonoidHom.range χ) :=
    Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  have hpow : ∀ g:G, (χ g) ^ orderOf χ = 1 := fun g ↦ by
    rw [← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]
  have hsub:MonoidHom.range χ ≤ rootsOfUnity (orderOf χ) ℂ := by
    rintro x ⟨g, rfl⟩
    exact (mem_rootsOfUnity (orderOf χ) (χ g)).mpr (hpow g)
  have hpowexp : ∀ g:G, (χ g) ^ Monoid.exponent (MonoidHom.range χ) = 1 := fun g ↦ by
    have hmem:χ g ∈ MonoidHom.range χ := ⟨g, rfl⟩
    simpa using congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨χ g, hmem⟩ : MonoidHom.range χ))
  have hoe:orderOf χ = Monoid.exponent (MonoidHom.range χ) := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]
      exact MonoidHom.ext fun g ↦ by simpa [MonoidHom.pow_apply] using hpowexp g
    · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      rintro ⟨x, g, rfl⟩
      exact Subtype.ext (by simpa [Subgroup.coe_pow] using hpow g)
  have heq:MonoidHom.range χ = rootsOfUnity (orderOf χ) ℂ :=
    Subgroup.eq_of_le_of_card_ge hsub (by
      rw [Complex.card_rootsOfUnity, hoe,
        IsCyclic.exponent_eq_card (α := MonoidHom.range χ)])
  exact χ.mem_range.mp (heq ▸ (mem_rootsOfUnity (orderOf χ) ζ).mpr hζ)
theorem ct_charFibre_ct_ker {G:Type*} [CommGroup G] [Finite G] (χ:G →* ℂˣ) (ζ:ℂˣ)
    (hζ:ζ ^ orderOf χ = 1) :
    Nat.card {g:G // χ g = ζ} = Nat.card (MonoidHom.ker χ) := by
  obtain ⟨g₀, hg₀⟩ := charFibre_mem_range χ ζ hζ
  refine Nat.card_congr ((Equiv.subtypeEquivProp ?_).trans (χ.fiberEquivKer g₀))
  ext g
  simp [Set.mem_preimage, hg₀]
section GapBAssembly
private theorem unramIn_coprime_norm
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭:𝔭 ≠ ⊥) (hcop : (Ideal.absNorm 𝔭).Coprime m) :
    UnramifiedIn K L 𝔭 := by
  classical
  refine ⟨h𝔭, fun 𝔓 h𝔓max h𝔓lo ↦ ?_⟩
  have := h𝔓lo
  have:𝔓.IsPrime := h𝔓max.isPrime
  rw [← not_dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L)]
  intro hdvd
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot K L
    (Set.mem_singleton m) (NeZero.ne m)
  set ζ𝓞:𝓞 L := hζ.toInteger with hζ𝓞
  have hpow:ζ𝓞 ^ m = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hdvd_pol:minpoly (𝓞 K) ζ𝓞 ∣ Polynomial.X ^ m - 1 := by
    refine minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral ζ𝓞) ?_
    simp [hpow]
  obtain ⟨g, hg⟩ := hdvd_pol
  have hkey : (m:𝓞 L) * ζ𝓞 ^ (m - 1)
      = Polynomial.aeval ζ𝓞 (Polynomial.derivative (minpoly (𝓞 K) ζ𝓞))
        * Polynomial.aeval ζ𝓞 g := by
    have hder := congrArg (Polynomial.aeval ζ𝓞 ∘ Polynomial.derivative) hg
    simp only [Function.comp_apply, Polynomial.derivative_one,
      Polynomial.derivative_X_pow, Polynomial.derivative_mul, map_sub, map_mul, map_add,
      map_pow, Polynomial.aeval_X, minpoly.aeval, zero_mul, add_zero,
      sub_zero, Polynomial.aeval_C] at hder
    simpa using hder
  have hadj:Algebra.adjoin K {algebraMap (𝓞 L) L ζ𝓞} = ⊤ := by
    have:algebraMap (𝓞 L) L ζ𝓞 = ζ := hζ.coe_toInteger
    rw [this]
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hdiff_dvd:differentIdeal (𝓞 K) (𝓞 L)
      ∣ Ideal.span {Polynomial.aeval ζ𝓞 (Polynomial.derivative (minpoly (𝓞 K) ζ𝓞))} :=
    ⟨conductor (𝓞 K) ζ𝓞, by
      rw [← conductor_mul_differentIdeal (𝓞 K) K L ζ𝓞 hadj]; ring⟩
  have hmem : (m:𝓞 L) * ζ𝓞 ^ (m - 1) ∈ 𝔓 := by
    rw [hkey]
    exact Ideal.mul_mem_right _ _
      ((Ideal.dvd_iff_le.mp (dvd_trans hdvd hdiff_dvd)) (Ideal.mem_span_singleton_self _))
  have hm𝔓 : ((m:ℕ):𝓞 L) ∈ 𝔓 := by
    rcases ‹𝔓.IsPrime›.mem_or_mem hmem with h | h
    · exact h
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ h
        ((IsUnit.of_pow_eq_one hpow (NeZero.ne m)).pow _)) ‹𝔓.IsPrime›.ne_top
  have hm𝔭 : ((m:ℕ):𝓞 K) ∈ 𝔭 := by
    have hmap:algebraMap (𝓞 K) (𝓞 L) ((m:ℕ):𝓞 K) ∈ 𝔓 := by
      rwa [map_natCast]
    rw [h𝔓lo.over]
    exact Ideal.mem_comap.mpr hmap
  have hdvd_norm:Ideal.absNorm 𝔭 ∣ m ^ Module.finrank ℤ (𝓞 K) := by
    have hle:Ideal.span {((m:ℕ):𝓞 K)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).mpr hm𝔭
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rwa [Ideal.absNorm_span_singleton, show ((m:ℕ):𝓞 K) = algebraMap ℤ (𝓞 K) (m:ℤ) by
        push_cast; rfl,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hd
  exact absurd (Ideal.absNorm_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (hcop.pow_right _) dvd_rfl hdvd_norm))
    ‹𝔭.IsPrime›.ne_top
private theorem autToPow_frobIdeal
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    {ζ:L} (hζ:IsPrimitiveRoot ζ m) (𝔠:Ideal (𝓞 K)) (h𝔠:𝔠 ≠ ⊥)
    (hcop : (Ideal.absNorm 𝔠).Coprime m) :
    hζ.autToPow K (frobIdeal K L 𝔠) = ZMod.unitOfCoprime (Ideal.absNorm 𝔠) hcop := by
  classical
  revert h𝔠 hcop
  induction 𝔠 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h𝔠 _ ↦ absurd rfl h𝔠
  | h₂ u hu =>
      intro _ hcop
      obtain rfl:u = ⊤ := Ideal.isUnit_iff.mp hu
      rw [frobIdeal_one, map_one]
      exact Units.ext (by simp [ZMod.coe_unitOfCoprime])
  | h₃ a p ha hp ih =>
      intro hpa hcop
      have hp':p ≠ ⊥ := hp.ne_zero
      have ha':a ≠ ⊥ := ha
      have:p.IsPrime := Ideal.isPrime_of_prime hp
      have hsplit:Ideal.absNorm (p * a) = Ideal.absNorm p * Ideal.absNorm a :=
        map_mul Ideal.absNorm p a
      have hcp : (Ideal.absNorm p).Coprime m :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) (hsplit ▸ hcop)
      have hca : (Ideal.absNorm a).Coprime m :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) (hsplit ▸ hcop)
      rw [frobIdeal_mul K L hp' ha', map_mul,
        frobIdeal_apply_prime K L p hp',
        autToPow_frobClass_out K L m hζ p
          (unramIn_coprime_norm K L m p hp' hcp) hcp,
        ih ha' hca]
      exact Units.ext (by push_cast [ZMod.coe_unitOfCoprime, hsplit]; ring)
open nonZeroDivisors in
private theorem ct_good_fibre_ct_res
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    {ζ:L} (hζ:IsPrimitiveRoot ζ m) (h:Gal(L/K)) (X:ℕ) :
    Nat.card {𝔠:Ideal (𝓞 K) // 𝔠 ≠ ⊥ ∧ Ideal.absNorm 𝔠 ≤ X ∧
        (Ideal.absNorm 𝔠).Coprime m ∧ frobIdeal K L 𝔠 = h}
      = Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ X ∧
        ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m))
          = ((hζ.autToPow K h : (ZMod m)ˣ):ZMod m)} := by
  classical
  refine Nat.card_congr
    { toFun := fun 𝔠 ↦ ⟨⟨𝔠.1, mem_nonZeroDivisors_of_ne_zero 𝔠.2.1⟩, 𝔠.2.2.1, by
        obtain ⟨𝔠, h0, hX, hcp, hfr⟩ := 𝔠
        subst hfr
        rw [autToPow_frobIdeal K L m hζ 𝔠 h0 hcp, ZMod.coe_unitOfCoprime]⟩
      invFun := fun I ↦ ⟨(I.1:Ideal (𝓞 K)), ?_⟩
      left_inv := fun 𝔠 ↦ Subtype.ext rfl
      right_inv := fun I ↦ Subtype.ext (Subtype.ext rfl) }
  have h0 : (I.1:Ideal (𝓞 K)) ≠ ⊥ := by
    simpa using nonZeroDivisors.coe_ne_zero I.1
  have hcp : (Ideal.absNorm (I.1:Ideal (𝓞 K))).Coprime m := by
    refine (ZMod.isUnit_iff_coprime _ m).mp ?_
    rw [I.2.2]
    exact (hζ.autToPow K h).isUnit
  have hfr:frobIdeal K L (I.1:Ideal (𝓞 K)) = h := by
    refine hζ.autToPow_injective (K := K) ?_
    rw [autToPow_frobIdeal K L m hζ _ h0 hcp]
    exact Units.ext (by rw [ZMod.coe_unitOfCoprime, I.2.2])
  exact ⟨h0, I.2.1, hcp, hfr⟩
private noncomputable def badPart (K:Type*) [Field K] [NumberField K] (m:ℕ)
    (𝔞:Ideal (𝓞 K)):Ideal (𝓞 K) :=
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).filter
    fun 𝔭 ↦ ¬(Ideal.absNorm 𝔭).Coprime m).prod
private noncomputable def goodPart (K:Type*) [Field K] [NumberField K] (m:ℕ)
    (𝔞:Ideal (𝓞 K)):Ideal (𝓞 K) :=
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).filter
    fun 𝔭 ↦ (Ideal.absNorm 𝔭).Coprime m).prod
section BadGoodSplit
variable (K:Type*) [Field K] [NumberField K] (m:ℕ)
private theorem prod_filter_normalizedFactors_ne_bot (𝔞:Ideal (𝓞 K))
    (p:Ideal (𝓞 K) → Prop) [DecidablePred p] :
    ((UniqueFactorizationMonoid.normalizedFactors 𝔞).filter p).prod ≠ ⊥ :=
  Multiset.prod_ne_zero fun h0 ↦ (UniqueFactorizationMonoid.prime_of_normalized_factor _
    (Multiset.mem_of_mem_filter h0)).ne_zero rfl
private theorem goodPart_mul_badPart (𝔞:Ideal (𝓞 K)) (h𝔞:𝔞 ≠ ⊥) :
    goodPart K m 𝔞 * badPart K m 𝔞 = 𝔞 := by
  rw [goodPart, badPart, ← Multiset.prod_add, Multiset.filter_add_not]
  exact Ideal.prod_normalizedFactors_eq_self h𝔞
private theorem badPart_ne_bot (𝔞:Ideal (𝓞 K)):badPart K m 𝔞 ≠ ⊥ :=
  prod_filter_normalizedFactors_ne_bot K 𝔞 _
private theorem goodPart_ne_bot (𝔞:Ideal (𝓞 K)):goodPart K m 𝔞 ≠ ⊥ :=
  prod_filter_normalizedFactors_ne_bot K 𝔞 _
private theorem norm_goodPart_coprime (𝔞:Ideal (𝓞 K)) :
    (Ideal.absNorm (goodPart K m 𝔞)).Coprime m := by
  rw [goodPart, map_multiset_prod]
  refine Multiset.prod_induction (fun n:ℕ ↦ n.Coprime m) _
    (fun a b ha hb ↦ Nat.Coprime.mul_left ha hb) (Nat.coprime_one_left m) fun n hn ↦ ?_
  obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hn
  exact (Multiset.mem_filter.mp h𝔭).2
private theorem mem_factors_badPart {𝔞:Ideal (𝓞 K)} {𝔭:Ideal (𝓞 K)}
    (h𝔭:𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors (badPart K m 𝔞)) :
    𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞 ∧ ¬(Ideal.absNorm 𝔭).Coprime m := by
  classical
  rw [badPart, UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (fun 𝔮 h𝔮 ↦
    UniqueFactorizationMonoid.prime_of_normalized_factor _
      (Multiset.mem_of_mem_filter h𝔮))] at h𝔭
  exact ⟨Multiset.mem_of_mem_filter h𝔭, (Multiset.mem_filter.mp h𝔭).2⟩
private theorem coprime_norm_mem_factors_coprime {𝔠:Ideal (𝓞 K)}
    (hcop : (Ideal.absNorm 𝔠).Coprime m) {𝔮:Ideal (𝓞 K)}
    (h𝔮:𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠) :
    (Ideal.absNorm 𝔮).Coprime m :=
  Nat.Coprime.coprime_dvd_left
    (Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮))) hcop
private theorem goodPart_mul_eq {𝔠 𝔟:Ideal (𝓞 K)} (h𝔠:𝔠 ≠ ⊥) (h𝔟:𝔟 ≠ ⊥)
    (hc : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠, (Ideal.absNorm 𝔭).Coprime m)
    (hb : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, ¬(Ideal.absNorm 𝔭).Coprime m) :
    goodPart K m (𝔠 * 𝔟) = 𝔠 := by
  classical
  rw [goodPart, UniqueFactorizationMonoid.normalizedFactors_mul h𝔠 h𝔟, Multiset.filter_add,
    Multiset.filter_eq_self.mpr hc, Multiset.filter_eq_nil.mpr hb, add_zero]
  exact Ideal.prod_normalizedFactors_eq_self h𝔠
private theorem badPart_mul_eq {𝔠 𝔟:Ideal (𝓞 K)} (h𝔠:𝔠 ≠ ⊥) (h𝔟:𝔟 ≠ ⊥)
    (hc : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠, (Ideal.absNorm 𝔭).Coprime m)
    (hb : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, ¬(Ideal.absNorm 𝔭).Coprime m) :
    badPart K m (𝔠 * 𝔟) = 𝔟 := by
  classical
  rw [badPart, UniqueFactorizationMonoid.normalizedFactors_mul h𝔠 h𝔟, Multiset.filter_add,
    Multiset.filter_eq_nil.mpr (fun 𝔭 h𝔭 ↦ not_not.mpr (hc 𝔭 h𝔭)),
    Multiset.filter_eq_self.mpr hb, zero_add]
  exact Ideal.prod_normalizedFactors_eq_self h𝔟
end BadGoodSplit
end GapBAssembly
section FibrePartition
open UniqueFactorizationMonoid in
private theorem ct_fibre_ct_good_fibre
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (g:Gal(L/K)) (N:ℕ) {𝔟:Ideal (𝓞 K)} (h𝔟:𝔟 ≠ ⊥)
    (hbU : ∀ 𝔭 ∈ normalizedFactors 𝔟, UnramifiedIn K L 𝔭)
    (hbn : ∀ 𝔭 ∈ normalizedFactors 𝔟, ¬(Ideal.absNorm 𝔭).Coprime m) :
    Nat.card {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            frobIdeal K L 𝔞 = g ∧ badPart K m 𝔞 = 𝔟}
        = Nat.card {𝔠:Ideal (𝓞 K) // 𝔠 ≠ ⊥ ∧ Ideal.absNorm 𝔠 ≤ N / Ideal.absNorm 𝔟 ∧
            (Ideal.absNorm 𝔠).Coprime m ∧ frobIdeal K L 𝔠 = g * (frobIdeal K L 𝔟)⁻¹} := by
  classical
  have hNb : 0 < Ideal.absNorm 𝔟 :=
    Nat.pos_of_ne_zero fun h ↦ h𝔟 (Ideal.absNorm_eq_zero_iff.mp h)
  refine Nat.card_congr
    { toFun := fun 𝔞 ↦ ⟨goodPart K m 𝔞.1, goodPart_ne_bot K m 𝔞.1, ?_, ?_, ?_⟩
      invFun := fun 𝔠 ↦ ⟨𝔠.1 * 𝔟, ?_, ?_, ?_, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨𝔞, h0, hN, _, _, hbad⟩ := 𝔞
    have hgood:goodPart K m 𝔞 * 𝔟 = 𝔞 := hbad ▸ goodPart_mul_badPart K m 𝔞 h0
    refine (Nat.le_div_iff_mul_le hNb).mpr ?_
    rw [← map_mul Ideal.absNorm, hgood]
    exact hN
  · exact norm_goodPart_coprime K m 𝔞.1
  · obtain ⟨𝔞, h0, _, _, hfr, hbad⟩ := 𝔞
    have hgood:goodPart K m 𝔞 * 𝔟 = 𝔞 := hbad ▸ goodPart_mul_badPart K m 𝔞 h0
    refine eq_mul_inv_of_mul_eq ?_
    rw [← frobIdeal_mul K L (goodPart_ne_bot K m 𝔞) h𝔟, hgood, hfr]
  · exact mul_ne_zero 𝔠.2.1 h𝔟
  · obtain ⟨𝔠, h0, hN, _, _⟩ := 𝔠
    rw [map_mul Ideal.absNorm]
    exact (Nat.le_div_iff_mul_le hNb).mp hN
  · obtain ⟨𝔠, h0, _, hcop, _⟩ := 𝔠
    intro 𝔭 h𝔭
    rw [normalizedFactors_mul h0 h𝔟, Multiset.mem_add] at h𝔭
    rcases h𝔭 with h𝔭 | h𝔭
    · have:𝔭.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor _ h𝔭)
      exact unramIn_coprime_norm K L m 𝔭
        (prime_of_normalized_factor _ h𝔭).ne_zero
        (coprime_norm_mem_factors_coprime K m hcop h𝔭)
    · exact hbU 𝔭 h𝔭
  · obtain ⟨𝔠, h0, _, _, hfr⟩ := 𝔠
    rw [frobIdeal_mul K L h0 h𝔟, hfr, inv_mul_cancel_right]
  · obtain ⟨𝔠, h0, _, hcop, _⟩ := 𝔠
    exact badPart_mul_eq K m h0 h𝔟
      (fun 𝔭 h𝔭 ↦ coprime_norm_mem_factors_coprime K m hcop h𝔭) hbn
  · rintro ⟨𝔞, h0, _, _, _, hbad⟩
    apply Subtype.ext
    simp only
    rw [← hbad, goodPart_mul_badPart K m 𝔞 h0]
  · rintro ⟨𝔠, h0, _, hcop, _⟩
    apply Subtype.ext
    simp only
    exact goodPart_mul_eq K m h0 h𝔟
      (fun 𝔭 h𝔭 ↦ coprime_norm_mem_factors_coprime K m hcop h𝔭) hbn
variable (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
  [IsCyclotomicExtension {m} K L]
open UniqueFactorizationMonoid in
private def IsBadPart (N:ℕ) (𝔟:Ideal (𝓞 K)):Prop :=
  𝔟 ≠ ⊥ ∧ (∀ 𝔭 ∈ normalizedFactors 𝔟, UnramifiedIn K L 𝔭 ∧ ¬(Ideal.absNorm 𝔭).Coprime m) ∧
    Ideal.absNorm 𝔟 ≤ N
omit [NumberField L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] [NeZero m]
  [IsCyclotomicExtension {m} K L] in
private theorem fin_isBadPart (N:ℕ) : {𝔟:Ideal (𝓞 K) | IsBadPart K L m N 𝔟}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N).subset fun _ h𝔟 ↦ h𝔟.2.2
open UniqueFactorizationMonoid in
private instance finite_L2 (g:Gal(L/K)) (N:ℕ) :
    Finite {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
      (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobIdeal K L 𝔞 = g} := by
  have:Finite {I:Ideal (𝓞 K) // Ideal.absNorm I ≤ N} :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N).to_subtype
  exact Finite.of_injective (β := {I:Ideal (𝓞 K) // Ideal.absNorm I ≤ N})
    (fun 𝔞 ↦ ⟨𝔞.1, 𝔞.2.2.1⟩)
    (fun _ _ hab ↦ Subtype.ext (by simpa using hab))
omit [FiniteDimensional K L] [NeZero m] [IsCyclotomicExtension {m} K L] in
open UniqueFactorizationMonoid in
private theorem ct_L2_sum_fibres (g:Gal(L/K)) (N:ℕ) :
    Nat.card {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobIdeal K L 𝔞 = g}
        = ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
          Nat.card {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              frobIdeal K L 𝔞 = g ∧ badPart K m 𝔞 = 𝔟} := by
  classical
  set L2 := {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
    (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobIdeal K L 𝔞 = g}
  have hbadmem : ∀ 𝔞:L2, IsBadPart K L m N (badPart K m 𝔞.1) := by
    rintro ⟨𝔞, h0, hN, hU, _⟩
    refine ⟨badPart_ne_bot K m 𝔞, fun 𝔭 h𝔭 ↦ ?_, ?_⟩
    · exact ⟨hU 𝔭 (mem_factors_badPart K m h𝔭).1, (mem_factors_badPart K m h𝔭).2⟩
    · have hdvd:badPart K m 𝔞 ∣ 𝔞 := by
        rw [badPart]
        conv_rhs => rw [← Ideal.prod_normalizedFactors_eq_self h0]
        exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero
        (fun h ↦ h0 (Ideal.absNorm_eq_zero_iff.mp h)))
        (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd))) hN
  set F:L2 → (fin_isBadPart K L m N).toFinset :=
    fun 𝔞 ↦ ⟨badPart K m 𝔞.1, (fin_isBadPart K L m N).mem_toFinset.mpr (hbadmem 𝔞)⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv F).symm, Nat.card_sigma,
    ← Finset.sum_coe_sort (fin_isBadPart K L m N).toFinset]
  refine Finset.sum_congr rfl fun 𝔟 _ ↦ ?_
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2,
        Subtype.ext_iff.mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩,
        Subtype.ext y.2.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
open UniqueFactorizationMonoid nonZeroDivisors in
private theorem ct_L2_sum_res {ζ:L} (hζ:IsPrimitiveRoot ζ m) (g:Gal(L/K)) (N:ℕ) :
    Nat.card {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobIdeal K L 𝔞 = g}
        = ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
          Nat.card {I : (Ideal (𝓞 K))⁰ //
            Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N / Ideal.absNorm 𝔟 ∧
              ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m))
                = ((hζ.autToPow K (g * (frobIdeal K L 𝔟)⁻¹) : (ZMod m)ˣ):ZMod m)} := by
  rw [ct_L2_sum_fibres K L m g N]
  refine Finset.sum_congr rfl fun 𝔟 h𝔟 ↦ ?_
  rw [Set.Finite.mem_toFinset] at h𝔟
  obtain ⟨h0, hbfac, _⟩ := h𝔟
  rw [ct_fibre_ct_good_fibre K L m g N h0 (fun 𝔭 h ↦ (hbfac 𝔭 h).1)
      (fun 𝔭 h ↦ (hbfac 𝔭 h).2),
    ct_good_fibre_ct_res K L m hζ (g * (frobIdeal K L 𝔟)⁻¹) (N / Ideal.absNorm 𝔟)]
end FibrePartition
section L2Assembly
open nonZeroDivisors in
private noncomputable def realizedRess (K:Type*) [Field K] [NumberField K] (m:ℕ)
    [NeZero m]:Subgroup (ZMod m)ˣ where
  carrier := {a : (ZMod m)ˣ | ∃ 𝔟 : (Ideal (𝓞 K))⁰,
    ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod m)) = (a:ZMod m)}
  one_mem' := ⟨1, by
    rw [Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, Units.val_one]⟩
  mul_mem' := by
    rintro a b ⟨𝔟₁, h₁⟩ ⟨𝔟₂, h₂⟩
    exact ⟨𝔟₁ * 𝔟₂, by rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, h₁, h₂, Units.val_mul]⟩
  inv_mem' := by
    rintro a ⟨𝔟, h⟩
    refine ⟨𝔟 ^ (orderOf a - 1), ?_⟩
    have hpow : ((𝔟 ^ (orderOf a - 1) : (Ideal (𝓞 K))⁰):Ideal (𝓞 K))
        = (𝔟:Ideal (𝓞 K)) ^ (orderOf a - 1) := by push_cast; ring
    have hinv:a⁻¹ = a ^ (orderOf a - 1) := inv_eq_of_mul_eq_one_right
      (by rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one])
    rw [hpow, map_pow, Nat.cast_pow, h, hinv, Units.val_pow_eq_pow_val]
open nonZeroDivisors in
private theorem autToPow_range_realizedRess
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {ζ:L} (hζ:IsPrimitiveRoot ζ m) :
    (hζ.autToPow K).range ≤ realizedRess K m := by
  set R := realizedRess K m with hR
  set H := Subgroup.comap (hζ.autToPow K) R with hH
  have hHtop:H = ⊤ := by
    refine subgroup_top_forall_frob_mem_coprime K L m H
      (fun 𝔭 h𝔭p h𝔭ne h𝔭unr h𝔭cop ↦ ?_)
    have := h𝔭p
    rw [hH, Subgroup.mem_comap, autToPow_frobClass_out K L m hζ 𝔭 h𝔭unr h𝔭cop]
    exact ⟨⟨𝔭, mem_nonZeroDivisors_of_ne_zero h𝔭ne⟩, by rw [ZMod.coe_unitOfCoprime]⟩
  intro a ha
  obtain ⟨g, rfl⟩ := ha
  have:g ∈ H := hHtop ▸ Subgroup.mem_top g
  rwa [hH, Subgroup.mem_comap] at this
open nonZeroDivisors in
private theorem realizes_autToPow_range
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {ζ:L} (hζ:IsPrimitiveRoot ζ m) :
    ∀ a ∈ (hζ.autToPow K).range, ∃ 𝔟 : (Ideal (𝓞 K))⁰,
      ((Ideal.absNorm (𝔟:Ideal (𝓞 K)):ZMod m)) = (a:ZMod m) :=
  fun _ ha ↦ autToPow_range_realizedRess K L m hζ ha
private theorem pow_count_dvd_prod {α:Type*} [CommMonoid α] [DecidableEq α] (a:α)
    (s:Multiset α):a ^ s.count a ∣ s.prod :=
  (Multiset.prod_replicate (s.count a) a) ▸
    Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp le_rfl)
private theorem prod_pow_count_normalizedFactors_eq (K:Type*) [Field K] [NumberField K]
    (P:Finset (Ideal (𝓞 K))) {𝔠:Ideal (𝓞 K)} (h0:𝔠 ≠ ⊥)
    (hP : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠, 𝔭 ∈ P) :
    𝔠 = ∏ 𝔭 ∈ P, 𝔭 ^ (UniqueFactorizationMonoid.normalizedFactors 𝔠).count 𝔭 := by
  conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self h0]
  rw [Finset.prod_multiset_count]
  refine Finset.prod_subset (fun 𝔭 h ↦ hP 𝔭 (Multiset.mem_toFinset.mp h)) ?_
  intro 𝔭 _ hnotin
  rw [Multiset.count_eq_zero.mpr (fun h ↦ hnotin (Multiset.mem_toFinset.mpr h)), pow_zero]
private theorem count_normalizedFactors_log {K:Type*} [Field K] [NumberField K]
    {𝔭 𝔟:Ideal (𝓞 K)} (h𝔭p:𝔭.IsPrime) (h𝔭0:𝔭 ≠ ⊥) (hb0:𝔟 ≠ ⊥) {N:ℕ}
    (hbN:Ideal.absNorm 𝔟 ≤ N) :
    (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 ≤ Nat.log 2 N := by
  have hk:𝔭 ^ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 ∣ 𝔟 := by
    have hd := pow_count_dvd_prod 𝔭 (UniqueFactorizationMonoid.normalizedFactors 𝔟)
    rwa [Ideal.prod_normalizedFactors_eq_self hb0] at hd
  have hN𝔭2 : 2 ≤ Ideal.absNorm 𝔭 := by
    have h1:Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ h𝔭p.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have h0:Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ h𝔭0 (Ideal.absNorm_eq_zero_iff.mp h)
    omega
  have hb0':Ideal.absNorm 𝔟 ≠ 0 := fun h ↦ hb0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hdvd:Ideal.absNorm 𝔭 ^ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭
      ∣ Ideal.absNorm 𝔟 := by
    have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hk); rwa [map_pow] at this
  exact Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.pow_le_pow_left hN𝔭2 _)
    (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0') hdvd) hbN))
private theorem norm_rpow_prod_attach_count (K:Type*) [Field K] [NumberField K]
    (P:Finset (Ideal (𝓞 K))) {𝔟:Ideal (𝓞 K)} (h0:𝔟 ≠ ⊥)
    (hP : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, 𝔭 ∈ P) (e:ℝ) :
    (Ideal.absNorm 𝔟:ℝ) ^ e = ∏ 𝔭 ∈ P.attach, (((Ideal.absNorm 𝔭.1:ℝ)) ^ e) ^
      (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭.1 := by
  have hNprod:Ideal.absNorm 𝔟 =
      ∏ 𝔭 ∈ P, (Ideal.absNorm 𝔭) ^ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 := by
    conv_lhs => rw [prod_pow_count_normalizedFactors_eq K P h0 hP, map_prod]
    exact Finset.prod_congr rfl fun 𝔭 _ ↦ by rw [map_pow]
  rw [Finset.prod_attach P
    (fun 𝔭 ↦ (((Ideal.absNorm 𝔭:ℝ)) ^ e) ^
      (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭), hNprod]
  push_cast
  rw [← Real.finsetProd_rpow P _ (fun 𝔭 _ ↦ by positivity) e]
  refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
  rw [← Real.rpow_natCast ((Ideal.absNorm 𝔭:ℝ)) _,
    ← Real.rpow_natCast (((Ideal.absNorm 𝔭:ℝ)) ^ e) _,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
private theorem sum_rpow_euler_prod (K:Type*) [Field K] [NumberField K]
    (P:Finset (Ideal (𝓞 K))) (hPprime : ∀ 𝔭 ∈ P, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥)
    (N:ℕ) (BF:Finset (Ideal (𝓞 K)))
    (hBF : ∀ 𝔟 ∈ BF, 𝔟 ≠ ⊥ ∧
      (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, 𝔭 ∈ P) ∧ Ideal.absNorm 𝔟 ≤ N)
    (e:ℝ) (hxlt : ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭:ℝ)) ^ e < 1) :
    ∑ 𝔟 ∈ BF, ((Ideal.absNorm 𝔟:ℝ)) ^ e
      ≤ ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭:ℝ)) ^ e)⁻¹ := by
  classical
  set Kn := Nat.log 2 N with hKn
  have hx0 : ∀ 𝔭 ∈ P, (0:ℝ) ≤ ((Ideal.absNorm 𝔭:ℝ)) ^ e :=
    fun 𝔭 _ ↦ Real.rpow_nonneg (by positivity) e
  set cnt:Ideal (𝓞 K) → ((𝔭:Ideal (𝓞 K)) → 𝔭 ∈ P → ℕ) :=
    fun 𝔟 𝔭 _ ↦ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 with hcnt
  set F : ((𝔭:Ideal (𝓞 K)) → 𝔭 ∈ P → ℕ) → ℝ :=
    fun g ↦ ∏ 𝔭 ∈ P.attach, (((Ideal.absNorm 𝔭.1:ℝ)) ^ e) ^ (g 𝔭.1 𝔭.2) with hF
  have hterm : ∀ 𝔟 ∈ BF, ((Ideal.absNorm 𝔟:ℝ)) ^ e = F (cnt 𝔟) := by
    intro 𝔟 h𝔟
    obtain ⟨hb0, hbP, _⟩ := hBF 𝔟 h𝔟
    simpa only [hF, hcnt] using norm_rpow_prod_attach_count K P hb0 hbP e
  have hmaps : ∀ 𝔟 ∈ BF, cnt 𝔟 ∈ P.pi (fun _ ↦ Finset.range (Kn + 1)) := by
    intro 𝔟 h𝔟
    obtain ⟨hb0, hbP, hbN⟩ := hBF 𝔟 h𝔟
    rw [Finset.mem_pi]; intro 𝔭 h𝔭
    rw [hcnt]; simp only; rw [Finset.mem_range, Nat.lt_succ_iff]
    obtain ⟨h𝔭p, h𝔭0⟩ := hPprime 𝔭 h𝔭
    exact count_normalizedFactors_log h𝔭p h𝔭0 hb0 hbN
  have hinj:Set.InjOn cnt BF := by
    intro 𝔞 ha 𝔟 hb hcnteq
    obtain ⟨ha0, haP, _⟩ := hBF 𝔞 ha
    obtain ⟨hb0, hbP, _⟩ := hBF 𝔟 hb
    have hcc : ∀ 𝔭 ∈ P, (UniqueFactorizationMonoid.normalizedFactors 𝔞).count 𝔭
        = (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 :=
      fun 𝔭 h𝔭 ↦ congrFun (congrFun hcnteq 𝔭) h𝔭
    rw [prod_pow_count_normalizedFactors_eq K P ha0 haP,
      prod_pow_count_normalizedFactors_eq K P hb0 hbP]
    exact Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ by rw [hcc 𝔭 h𝔭]
  calc ∑ 𝔟 ∈ BF, ((Ideal.absNorm 𝔟:ℝ)) ^ e
      = ∑ 𝔟 ∈ BF, F (cnt 𝔟) := Finset.sum_congr rfl hterm
    _ = ∑ g ∈ BF.image cnt, F g := (Finset.sum_image (fun a ha b hb ↦ hinj ha hb)).symm
    _ ≤ ∑ g ∈ P.pi (fun _ ↦ Finset.range (Kn + 1)), F g := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ ↦
          Finset.prod_nonneg fun 𝔭 _ ↦ pow_nonneg (hx0 𝔭.1 𝔭.2) _)
        intro g hg
        rw [Finset.mem_image] at hg
        obtain ⟨𝔟, h𝔟, rfl⟩ := hg
        exact hmaps 𝔟 h𝔟
    _ = ∏ 𝔭 ∈ P, ∑ k ∈ Finset.range (Kn + 1), (((Ideal.absNorm 𝔭:ℝ)) ^ e) ^ k := by
        rw [Finset.prod_sum P (fun _ ↦ Finset.range (Kn + 1))
          (fun 𝔭 k ↦ (((Ideal.absNorm 𝔭:ℝ)) ^ e) ^ k)]
    _ ≤ ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭:ℝ)) ^ e)⁻¹ := by
        refine Finset.prod_le_prod
          (fun 𝔭 h𝔭 ↦ Finset.sum_nonneg fun k _ ↦ pow_nonneg (hx0 𝔭 h𝔭) k) (fun 𝔭 h𝔭 ↦ ?_)
        have h1x : 0 < 1 - ((Ideal.absNorm 𝔭:ℝ)) ^ e := by have := hxlt 𝔭 h𝔭; linarith
        have hkey := geom_sum_mul (((Ideal.absNorm 𝔭:ℝ)) ^ e) (Kn + 1)
        have hxK : (0:ℝ) ≤ (((Ideal.absNorm 𝔭:ℝ)) ^ e) ^ (Kn + 1) := pow_nonneg (hx0 𝔭 h𝔭) _
        have hmul : (∑ k ∈ Finset.range (Kn + 1), (((Ideal.absNorm 𝔭:ℝ)) ^ e) ^ k)
            * (1 - ((Ideal.absNorm 𝔭:ℝ)) ^ e)
            = 1 - (((Ideal.absNorm 𝔭:ℝ)) ^ e) ^ (Kn + 1) := by nlinarith [hkey]
        have hle : (∑ k ∈ Finset.range (Kn + 1), (((Ideal.absNorm 𝔭:ℝ)) ^ e) ^ k)
            * (1 - ((Ideal.absNorm 𝔭:ℝ)) ^ e) ≤ 1 := by rw [hmul]; linarith
        rw [← le_div_iff₀ h1x] at hle; rwa [one_div] at hle
variable (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
  [IsCyclotomicExtension {m} K L]
omit [NumberField L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] [NeZero m]
  [IsCyclotomicExtension {m} K L] in
open UniqueFactorizationMonoid in
private theorem badFinset_subset_le {N M:ℕ} (hNM:N ≤ M) :
    (fin_isBadPart K L m N).toFinset ⊆ (fin_isBadPart K L m M).toFinset := by
  intro 𝔟 h
  rw [Set.Finite.mem_toFinset] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.trans hNM⟩
omit [NumberField L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)]
  [IsCyclotomicExtension {m} K L] in
open UniqueFactorizationMonoid in
private theorem sum_rpow_badFinset_le (N:ℕ) (e:ℝ)
    (hxlt : ∀ 𝔭 ∈ (fin_badPrimes K m).toFinset, ((Ideal.absNorm 𝔭:ℝ)) ^ e < 1) :
    ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟:ℝ)) ^ e
      ≤ ∏ 𝔭 ∈ (fin_badPrimes K m).toFinset, (1 - ((Ideal.absNorm 𝔭:ℝ)) ^ e)⁻¹ := by
  refine sum_rpow_euler_prod K (fin_badPrimes K m).toFinset (fun 𝔭 h𝔭 ↦ ?_) N _
    (fun 𝔟 h𝔟 ↦ ?_) e hxlt
  · rw [Set.Finite.mem_toFinset] at h𝔭; exact ⟨h𝔭.1, h𝔭.2.1⟩
  · rw [Set.Finite.mem_toFinset] at h𝔟
    refine ⟨h𝔟.1, fun 𝔭 h𝔭 ↦ ?_, h𝔟.2.2⟩
    have hprime := prime_of_normalized_factor 𝔭 h𝔭
    rw [Set.Finite.mem_toFinset]
    exact ⟨Ideal.isPrime_of_prime hprime, hprime.ne_zero, (h𝔟.2.1 𝔭 h𝔭).2⟩
open nonZeroDivisors in
private theorem ex_kappa_unif {ζ:L} (hζ:IsPrimitiveRoot ζ m) :
    ∃ κ₀ C₀:ℝ, ∀ a ∈ (hζ.autToPow K).range, ∀ N:ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m)) = (a:ZMod m)}:ℝ)
          - κ₀ * N|
        ≤ C₀ * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) :=
  ex_ct_norm_norm_res_err_unif K m (hζ.autToPow K).range
    (fun χ hχ ↦ lim_sum_char_mul_cntRes_div_realized K m (hζ.autToPow K).range
      (realizes_autToPow_range K L m hζ) χ hχ)
private theorem abs_sub_kappa_mul_div_le {N Nb:ℕ} {RCb κ₀ C₀ α e₂:ℝ} (hNb : 0 < Nb)
    (hαnn : 0 ≤ α) (hαe₂:α = -e₂) (hC₀nn : 0 ≤ C₀)
    (heff : |RCb - κ₀ * ((N / Nb:ℕ):ℝ)| ≤ C₀ * ((N / Nb:ℕ):ℝ) ^ α) :
    |RCb - κ₀ * ((N:ℝ) / (Nb:ℝ))| ≤ C₀ * (N:ℝ) ^ α * (Nb:ℝ) ^ e₂ + |κ₀| := by
  have hbposR : (0:ℝ) < (Nb:ℝ) := by exact_mod_cast hNb
  have hWle : ((N / Nb:ℕ):ℝ) ≤ (N:ℝ) / (Nb:ℝ) := by
    rw [le_div_iff₀ hbposR]; exact_mod_cast Nat.div_mul_le_self N Nb
  have hWslack : (N:ℝ) / (Nb:ℝ) - ((N / Nb:ℕ):ℝ) ≤ 1 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hbposR]
    have hlt:N < (N / Nb + 1) * Nb := by
      have hm := Nat.mod_lt N hNb; have hdm := Nat.div_add_mod N Nb
      rw [add_mul, one_mul, mul_comm]; omega
    have : (N:ℝ) < ((N / Nb:ℕ) + 1) * (Nb:ℝ) := by exact_mod_cast hlt
    nlinarith [this]
  have hpow_le : ((N / Nb:ℕ):ℝ) ^ α ≤ (N:ℝ) ^ α * (Nb:ℝ) ^ e₂ := by
    have heq : (N:ℝ) ^ α * (Nb:ℝ) ^ e₂ = ((N:ℝ) / (Nb:ℝ)) ^ α := by
      rw [Real.div_rpow (Nat.cast_nonneg N) hbposR.le, div_eq_mul_inv]
      congr 1
      rw [hαe₂, Real.rpow_neg hbposR.le, inv_inv]
    rw [heq]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hWle hαnn
  calc |RCb - κ₀ * ((N:ℝ) / (Nb:ℝ))|
      ≤ |RCb - κ₀ * ((N / Nb:ℕ):ℝ)|
        + |κ₀ * ((N / Nb:ℕ):ℝ) - κ₀ * ((N:ℝ) / (Nb:ℝ))| := by
        simpa using abs_add_le (RCb - κ₀ * ((N / Nb:ℕ):ℝ))
          (κ₀ * ((N / Nb:ℕ):ℝ) - κ₀ * ((N:ℝ) / (Nb:ℝ)))
    _ ≤ C₀ * ((N / Nb:ℕ):ℝ) ^ α + |κ₀| * 1 := by
        gcongr
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        constructor <;> [linarith [hWle]; linarith [hWslack]]
    _ ≤ C₀ * ((N:ℝ) ^ α * (Nb:ℝ) ^ e₂) + |κ₀| := by rw [mul_one]; gcongr
    _ = C₀ * (N:ℝ) ^ α * (Nb:ℝ) ^ e₂ + |κ₀| := by ring
private theorem ciSup_sum_inv_norm_sub_le
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {d:ℕ} {e₂ E₂:ℝ} (he₂:e₂ = (d:ℝ)⁻¹ - 1)
    (hE₂nn : 0 ≤ E₂)
    (hEuler : ∀ M:ℕ, ∑ 𝔟 ∈ (fin_isBadPart K L m M).toFinset,
        ((Ideal.absNorm 𝔟:ℝ)) ^ e₂ ≤ E₂)
    (N:ℕ) (hN1 : 1 ≤ N) :
    (⨆ M:ℕ, ∑ 𝔟 ∈ (fin_isBadPart K L m M).toFinset, ((Ideal.absNorm 𝔟:ℝ))⁻¹)
        - ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟:ℝ))⁻¹
      ≤ (N:ℝ) ^ (-(d:ℝ)⁻¹) * E₂ := by
  set Tfun:ℕ → ℝ :=
    fun N ↦ ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟:ℝ))⁻¹ with hTfun
  have hTmono:Monotone Tfun := fun N M hNM ↦
    Finset.sum_le_sum_of_subset_of_nonneg (badFinset_subset_le K L m hNM)
      (fun 𝔟 _ _ ↦ by positivity)
  have hNrpow_nn : (0:ℝ) ≤ (N:ℝ) ^ (-(d:ℝ)⁻¹) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [sub_le_iff_le_add]
  refine ciSup_le fun M ↦ ?_
  rcases le_or_gt N M with hNM | hMN
  · have hsub : (fin_isBadPart K L m N).toFinset ⊆ (fin_isBadPart K L m M).toFinset :=
      badFinset_subset_le K L m hNM
    have hdiff:Tfun M - Tfun N
        = ∑ 𝔟 ∈ (fin_isBadPart K L m M).toFinset \ (fin_isBadPart K L m N).toFinset,
            ((Ideal.absNorm 𝔟:ℝ))⁻¹ := by
      simp only [hTfun]
      rw [sub_eq_iff_eq_add', ← Finset.sum_sdiff hsub, add_comm]
    have hperb : ∑ 𝔟 ∈ (fin_isBadPart K L m M).toFinset \ (fin_isBadPart K L m N).toFinset,
          ((Ideal.absNorm 𝔟:ℝ))⁻¹
        ≤ (N:ℝ) ^ (-(d:ℝ)⁻¹) *
          ∑ 𝔟 ∈ (fin_isBadPart K L m M).toFinset, ((Ideal.absNorm 𝔟:ℝ)) ^ e₂ := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum (fun 𝔟 h𝔟 ↦ ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun 𝔟 _ _ ↦ mul_nonneg hNrpow_nn (Real.rpow_nonneg (by positivity) _)))
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at h𝔟
      obtain ⟨hin, hnotin⟩ := h𝔟
      have hb0:Ideal.absNorm 𝔟 ≠ 0 := fun h ↦ hin.1 (Ideal.absNorm_eq_zero_iff.mp h)
      have hNb:N < Ideal.absNorm 𝔟 := by
        by_contra h; push Not at h; exact hnotin ⟨hin.1, hin.2.1, h⟩
      have hbposR : (0:ℝ) < (Ideal.absNorm 𝔟:ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hb0
      have hNbR : (N:ℝ) ≤ (Ideal.absNorm 𝔟:ℝ) := by exact_mod_cast hNb.le
      have hsplit : (Ideal.absNorm 𝔟:ℝ)⁻¹
          = (Ideal.absNorm 𝔟:ℝ) ^ e₂ * (Ideal.absNorm 𝔟:ℝ) ^ (-(d:ℝ)⁻¹) := by
        rw [← Real.rpow_add hbposR, he₂,
          (by ring : ((d:ℝ)⁻¹ - 1) + (-(d:ℝ)⁻¹) = -1), Real.rpow_neg_one]
      rw [hsplit, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN1) hNbR (neg_nonpos.mpr (by positivity)))
        (le_of_lt (Real.rpow_pos_of_pos hbposR _))
    have:Tfun M - Tfun N ≤ (N:ℝ) ^ (-(d:ℝ)⁻¹) * E₂ :=
      hdiff ▸ le_trans hperb (mul_le_mul_of_nonneg_left (hEuler M) hNrpow_nn)
    linarith
  · have:Tfun M ≤ Tfun N := hTmono hMN.le
    nlinarith [mul_nonneg hNrpow_nn hE₂nn]
private theorem ct_fin_isBadPart_le
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {α e₂ E₂:ℝ} (hαnn : 0 ≤ α) (hαe₂:α = -e₂)
    (N:ℕ) (hNα_nn : 0 ≤ (N:ℝ) ^ α)
    (hsumE₂ : ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟:ℝ)) ^ e₂ ≤ E₂) :
    (((fin_isBadPart K L m N).toFinset.card:ℕ):ℝ) ≤ (N:ℝ) ^ α * E₂ := by
  calc (((fin_isBadPart K L m N).toFinset.card:ℕ):ℝ)
      = ∑ _𝔟 ∈ (fin_isBadPart K L m N).toFinset, (1:ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, (N:ℝ) ^ α * (Ideal.absNorm 𝔟:ℝ) ^ e₂ := by
        refine Finset.sum_le_sum fun 𝔟 h𝔟 ↦ ?_
        rw [Set.Finite.mem_toFinset] at h𝔟
        have hbpos : 0 < Ideal.absNorm 𝔟 :=
          Nat.pos_of_ne_zero fun h ↦ h𝔟.1 (Ideal.absNorm_eq_zero_iff.mp h)
        have hbposR : (0:ℝ) < (Ideal.absNorm 𝔟:ℝ) := by exact_mod_cast hbpos
        have hbNR : (Ideal.absNorm 𝔟:ℝ) ≤ (N:ℝ) := by exact_mod_cast h𝔟.2.2
        have h1eq : (1:ℝ) = (Ideal.absNorm 𝔟:ℝ) ^ α * (Ideal.absNorm 𝔟:ℝ) ^ e₂ := by
          rw [← Real.rpow_add hbposR, hαe₂, neg_add_cancel, Real.rpow_zero]
        rw [h1eq]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbposR.le hbNR hαnn)
          (Real.rpow_pos_of_pos hbposR _).le
    _ = (N:ℝ) ^ α * ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
          (Ideal.absNorm 𝔟:ℝ) ^ e₂ := by rw [Finset.mul_sum]
    _ ≤ (N:ℝ) ^ α * E₂ := mul_le_mul_of_nonneg_left hsumE₂ hNα_nn
open UniqueFactorizationMonoid nonZeroDivisors in
private theorem ct_fibre_bound_two_le {ζ:L} (hζ:IsPrimitiveRoot ζ m)
    (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ κ C':ℝ, ∀ g:Gal(L/K), ∀ N:ℕ, 1 ≤ N →
      |(Nat.card {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobIdeal K L 𝔞 = g}:ℝ)
          - κ * (N:ℝ)|
        ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  classical
  set d:ℕ := Module.finrank ℚ K
  set α:ℝ := 1 - (d:ℝ)⁻¹ with hα
  set e₂:ℝ := (d:ℝ)⁻¹ - 1 with he₂
  have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast (show 0 < d by lia)
  have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have he₂neg:e₂ < 0 := by
    have hle : (d:ℝ)⁻¹ ≤ (2:ℝ)⁻¹ := by gcongr
    rw [he₂]; linarith [hle, (by norm_num : (2:ℝ)⁻¹ < 1)]
  have hαnn : 0 ≤ α := by rw [hα]; linarith [he₂neg, he₂]
  have hαe₂:α = -e₂ := by rw [hα, he₂]; ring
  set P:Finset (Ideal (𝓞 K)) := (fin_badPrimes K m).toFinset with hP
  have hN𝔭2 : ∀ 𝔭 ∈ P, (2:ℝ) ≤ (Ideal.absNorm 𝔭:ℝ) := by
    intro 𝔭 h𝔭
    rw [hP, Set.Finite.mem_toFinset] at h𝔭
    have h1:Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ h𝔭.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have h0:Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ h𝔭.2.1 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast (show 2 ≤ Ideal.absNorm 𝔭 by lia)
  have hxlt : ∀ e:ℝ, e < 0 → ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭:ℝ)) ^ e < 1 := by
    intro e he 𝔭 h𝔭
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [hN𝔭2 𝔭 h𝔭]) he
  have hxlt1 : ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭:ℝ)) ^ (-1:ℝ) < 1 := hxlt _ (by norm_num)
  have hxlt2 : ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭:ℝ)) ^ e₂ < 1 := hxlt _ he₂neg
  set E₁:ℝ := ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭:ℝ)) ^ (-1:ℝ))⁻¹
  set E₂:ℝ := ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭:ℝ)) ^ e₂)⁻¹ with hE₂
  obtain ⟨κ₀, C₀, hunif⟩ := ex_kappa_unif K L m hζ
  set Tfun:ℕ → ℝ :=
    fun N ↦ ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟:ℝ))⁻¹ with hTfun
  have hTfun_eq : ∀ N, Tfun N
      = ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟:ℝ)) ^ (-1:ℝ) := by
    intro N
    rw [hTfun]; refine Finset.sum_congr rfl fun 𝔟 _ ↦ ?_
    rw [Real.rpow_neg_one]
  have hTbdd : ∀ N, Tfun N ≤ E₁ := fun N ↦ by
    rw [hTfun_eq N]; exact sum_rpow_badFinset_le K L m N (-1) hxlt1
  have hTmono:Monotone Tfun := by
    intro N M hNM
    exact Finset.sum_le_sum_of_subset_of_nonneg (badFinset_subset_le K L m hNM)
      (fun 𝔟 _ _ ↦ by positivity)
  set T:ℝ := ⨆ N, Tfun N
  have hTbddAbove:BddAbove (Set.range Tfun) := ⟨E₁, fun y ⟨N, hN⟩ ↦ hN ▸ hTbdd N⟩
  have hTfun_le_T : ∀ N, Tfun N ≤ T := fun N ↦ le_ciSup hTbddAbove N
  have hE₂nn : 0 ≤ E₂ := by
    rw [hE₂]; refine Finset.prod_nonneg fun 𝔭 h𝔭 ↦ ?_
    have := hxlt2 𝔭 h𝔭; positivity
  have htail : ∀ N:ℕ, 1 ≤ N → T - Tfun N ≤ (N:ℝ) ^ (-(d:ℝ)⁻¹) * E₂ := fun N hN1 ↦
    ciSup_sum_inv_norm_sub_le K L m he₂ hE₂nn
      (fun M ↦ sum_rpow_badFinset_le K L m M e₂ hxlt2) N hN1
  refine ⟨κ₀ * T, (C₀ + 2 * |κ₀|) * E₂, fun g N hN1 ↦ ?_⟩
  have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN1
  have hNα_nn : (0:ℝ) ≤ (N:ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [ct_L2_sum_res K L m hζ g N, Nat.cast_sum]
  set a:Ideal (𝓞 K) → (ZMod m)ˣ :=
    fun 𝔟 ↦ hζ.autToPow K (g * (frobIdeal K L 𝔟)⁻¹)
  set RC:Ideal (𝓞 K) → ℝ := fun 𝔟 ↦
    (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I:Ideal (𝓞 K)) ≤ N / Ideal.absNorm 𝔟 ∧
      ((Ideal.absNorm (I:Ideal (𝓞 K)):ZMod m)) = ((a 𝔟 : (ZMod m)ˣ):ZMod m)}:ℝ)
  change |(∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, RC 𝔟) - κ₀ * T * (N:ℝ)| ≤ _
  have hamem : ∀ 𝔟, a 𝔟 ∈ (hζ.autToPow K).range := fun 𝔟 ↦ ⟨_, rfl⟩
  have hC₀nn : 0 ≤ C₀ := by
    have h := hunif 1 (one_mem _) 1 (le_refl 1)
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hbadmem : ∀ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
      𝔟 ≠ ⊥ ∧ Ideal.absNorm 𝔟 ≤ N := fun 𝔟 h𝔟 ↦ by
    rw [Set.Finite.mem_toFinset] at h𝔟; exact ⟨h𝔟.1, h𝔟.2.2⟩
  have hperbad : ∀ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
      |RC 𝔟 - κ₀ * ((N:ℝ) / (Ideal.absNorm 𝔟:ℝ))|
        ≤ C₀ * (N:ℝ) ^ α * (Ideal.absNorm 𝔟:ℝ) ^ e₂ + |κ₀| := by
    intro 𝔟 h𝔟
    obtain ⟨hb0, hbN⟩ := hbadmem 𝔟 h𝔟
    have hbpos : 0 < Ideal.absNorm 𝔟 :=
      Nat.pos_of_ne_zero fun h ↦ hb0 (Ideal.absNorm_eq_zero_iff.mp h)
    exact abs_sub_kappa_mul_div_le hbpos hαnn hαe₂ hC₀nn
      (hunif (a 𝔟) (hamem 𝔟) _ ((Nat.one_le_div_iff hbpos).mpr hbN))
  have hsum_div : ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, (N:ℝ) / (Ideal.absNorm 𝔟:ℝ)
      = (N:ℝ) * Tfun N := by
    rw [hTfun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun 𝔟 _ ↦ ?_
    rw [div_eq_mul_inv]
  have hsumE₂ : ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟:ℝ)) ^ e₂ ≤ E₂ :=
    sum_rpow_badFinset_le K L m N e₂ hxlt2
  have hcard_le : (((fin_isBadPart K L m N).toFinset.card:ℕ):ℝ) ≤ (N:ℝ) ^ α * E₂ :=
    ct_fin_isBadPart_le K L m hαnn hαe₂ N hNα_nn hsumE₂
  have hA : |∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
        (RC 𝔟 - κ₀ * ((N:ℝ) / (Ideal.absNorm 𝔟:ℝ)))|
      ≤ (C₀ + |κ₀|) * ((N:ℝ) ^ α * E₂) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
          |RC 𝔟 - κ₀ * ((N:ℝ) / (Ideal.absNorm 𝔟:ℝ))|
        ≤ ∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
            (C₀ * (N:ℝ) ^ α * (Ideal.absNorm 𝔟:ℝ) ^ e₂ + |κ₀|) :=
          Finset.sum_le_sum hperbad
      _ = C₀ * (N:ℝ) ^ α * (∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
            (Ideal.absNorm 𝔟:ℝ) ^ e₂)
          + |κ₀| * (((fin_isBadPart K L m N).toFinset.card:ℕ):ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ C₀ * (N:ℝ) ^ α * E₂ + |κ₀| * ((N:ℝ) ^ α * E₂) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hsumE₂ (mul_nonneg hC₀nn hNα_nn))
            (mul_le_mul_of_nonneg_left hcard_le (abs_nonneg _))
      _ = (C₀ + |κ₀|) * ((N:ℝ) ^ α * E₂) := by ring
  have hB : |κ₀ * ((∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
        (N:ℝ) / (Ideal.absNorm 𝔟:ℝ)) - T * (N:ℝ))|
      ≤ |κ₀| * ((N:ℝ) ^ α * E₂) := by
    rw [hsum_div, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hTrw : (N:ℝ) * Tfun N - T * (N:ℝ) = -((N:ℝ) * (T - Tfun N)) := by ring
    rw [hTrw, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N)
      (sub_nonneg.mpr (hTfun_le_T N)))]
    refine le_trans (mul_le_mul_of_nonneg_left (htail N hN1) (Nat.cast_nonneg N)) ?_
    rw [← mul_assoc, hα]
    have hNmul : (N:ℝ) * (N:ℝ) ^ (-(d:ℝ)⁻¹) = (N:ℝ) ^ (1 - (d:ℝ)⁻¹) := by
      nth_rewrite 1 [← Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hNposR, sub_eq_add_neg]
    rw [hNmul]
  have hdecomp : (∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset, RC 𝔟) - κ₀ * T * (N:ℝ)
      = (∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
          (RC 𝔟 - κ₀ * ((N:ℝ) / (Ideal.absNorm 𝔟:ℝ))))
        + κ₀ * ((∑ 𝔟 ∈ (fin_isBadPart K L m N).toFinset,
          (N:ℝ) / (Ideal.absNorm 𝔟:ℝ)) - T * (N:ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hdecomp]
  refine le_trans (abs_add_le _ _) ?_
  have hgoal : (C₀ + 2 * |κ₀|) * E₂ * (N:ℝ) ^ α
      = (C₀ + |κ₀|) * ((N:ℝ) ^ α * E₂) + |κ₀| * ((N:ℝ) ^ α * E₂) := by ring
  rw [hgoal]
  exact add_le_add hA hB
open Polynomial Finset in
private theorem associated_natCast_sub_one_pow {A:Type*} [CommRing A] [IsDomain A] {p k:ℕ}
    [hp:Fact p.Prime] {ζ':A} (hζ':IsPrimitiveRoot ζ' (p ^ (k + 1))) :
    Associated (p:A) ((ζ' - 1) ^ (p ^ k * (p - 1))) := by
  have hcard : (primitiveRoots (p ^ (k + 1)) A).card = p ^ k * (p - 1) := by
    rw [hζ'.card_primitiveRoots, Nat.totient_prime_pow_succ hp.out]
  have heval : (p:A) = ∏ μ ∈ primitiveRoots (p ^ (k + 1)) A, (1 - μ) := by
    have h1 := eval_one_cyclotomic_prime_pow (R := A) k (p := p)
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ'] at h1
    simp only [eval_prod, eval_sub, eval_X, eval_C] at h1
    rw [← h1]
  rw [heval]
  have hpos : 0 < p ^ (k + 1) := pow_pos hp.out.pos _
  have hassoc : ∀ μ ∈ primitiveRoots (p ^ (k + 1)) A, Associated (1 - μ) (ζ' - 1) := by
    intro μ hμ
    have hμp:IsPrimitiveRoot μ (p ^ (k + 1)) := isPrimitiveRoot_of_mem_primitiveRoots hμ
    obtain ⟨j, _, rfl⟩ := hζ'.eq_pow_of_pow_eq_one hμp.pow_eq_one
    have hjc:j.Coprime (p ^ (k + 1)) := (hζ'.pow_iff_coprime hpos j).mp hμp
    rw [show (1:A) - ζ' ^ j = -(ζ' ^ j - 1) by ring]
    exact (hζ'.associated_sub_one_pow_sub_one_of_coprime hjc).neg_right.symm
  calc Associated (∏ μ ∈ primitiveRoots (p ^ (k + 1)) A, (1 - μ))
        (∏ _μ ∈ primitiveRoots (p ^ (k + 1)) A, (ζ' - 1)) := Associated.prod _ _ _ hassoc
    _ = (ζ' - 1) ^ (p ^ k * (p - 1)) := by rw [Finset.prod_const, hcard]
private theorem two_pow_mul_pred {p k:ℕ} (hp:p.Prime) (hbad : ¬ (p = 2 ∧ k = 0)) :
    2 ≤ p ^ k * (p - 1) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h ↦ hbad ⟨rfl, h⟩
    calc 2 = 2 ^ 1 * (2 - 1) := by norm_num
      _ ≤ 2 ^ k * (2 - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
  · have hp3 : 3 ≤ p := hp.two_le.lt_of_ne (Ne.symm hp2)
    calc 2 ≤ 1 * (p - 1) := by lia
      _ ≤ p ^ k * (p - 1) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp.pos)
private theorem factorization_two_ne_one_mod_four {m:ℕ} (hm0:m ≠ 0) (hm:m % 4 ≠ 2) :
    m.factorization 2 ≠ 1 := by
  intro hf
  have h2dvd : 2 ∣ m := by
    have h : (2:ℕ) ^ 1 ∣ m :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mpr (by lia)
    simpa using h
  have h4ndvd : ¬ 4 ∣ m := fun h4 ↦
    absurd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mp
      (by rwa [show (4:ℕ) = 2 ^ 2 by norm_num] at h4)) (by lia)
  exact hm (by omega)
private theorem span_singleton_natCast_finrank_one
    (hd1:Module.finrank ℚ K = 1) (p:ℕ) (hp:p.Prime) (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime]
    (hmem : (p:𝓞 K) ∈ 𝔭):Ideal.span {(p:𝓞 K)} = 𝔭 := by
  have hrank:Module.finrank ℤ (𝓞 K) = 1 := by rw [NumberField.RingOfIntegers.rank, hd1]
  have hNspan:Ideal.absNorm (Ideal.span {(p:𝓞 K)}) = p := by
    rw [Ideal.absNorm_span_singleton,
      show ((p:ℕ):𝓞 K) = algebraMap ℤ (𝓞 K) (p:ℤ) by push_cast; rfl,
      Algebra.norm_algebraMap, hrank, Int.natAbs_pow, Int.natAbs_natCast, pow_one]
  have hle:Ideal.span {(p:𝓞 K)} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).mpr hmem
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle
  have hNmul:Ideal.absNorm 𝔭 * Ideal.absNorm C = p := by rw [← map_mul, ← hC, hNspan]
  have hN𝔭1:Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ ‹𝔭.IsPrime›.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hN𝔭eq:Ideal.absNorm 𝔭 = p :=
    (Nat.Prime.eq_one_or_self_of_dvd hp _ ⟨_, hNmul.symm⟩).resolve_left hN𝔭1
  have hNC1:Ideal.absNorm C = 1 := by
    rw [hN𝔭eq] at hNmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [mul_one])
  rw [hC, Ideal.absNorm_eq_one_iff.mp hNC1, Ideal.mul_top]
omit [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] in
private theorem coprime_norm_unram_finrank_one
    (hd1:Module.finrank ℚ K = 1) (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭:𝔭 ≠ ⊥)
    (hunr:UnramifiedIn K L 𝔭) (hm:m % 4 ≠ 2) : (Ideal.absNorm 𝔭).Coprime m := by
  classical
  by_contra hncop
  obtain ⟨p, hpm, hpmem𝔭⟩ := ex_primeFactor_natCast_mem_not_coprime K m 𝔭 h𝔭 hncop
  have hp:p.Prime := (Nat.mem_primeFactors.mp hpm).1
  have:Fact p.Prime := ⟨hp⟩
  have hpdvd:p ∣ m := Nat.dvd_of_mem_primeFactors hpm
  have hm0:m ≠ 0 := (Nat.mem_primeFactors.mp hpm).2.2
  set v := m.factorization p with hv
  have hv1 : 1 ≤ v := by rw [hv]; exact hp.factorization_pos_of_dvd hm0 hpdvd
  obtain ⟨k, hk⟩ : ∃ k, v = k + 1 := ⟨v - 1, by lia⟩
  have hbad : ¬ (p = 2 ∧ k = 0) := by
    rintro ⟨rfl, rfl⟩
    exact factorization_two_ne_one_mod_four hm0 hm (by rw [← hv, hk])
  have hpvdvd:p ^ v ∣ m := by rw [hv]; exact Nat.ordProj_dvd m p
  obtain ⟨ζm, hζm⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot K L (Set.mem_singleton m) (NeZero.ne m)
  set q := m / p ^ v with hq
  have hqdvd:q ∣ m := Nat.div_dvd_of_dvd hpvdvd
  have hq0:q ≠ 0 := Nat.div_ne_zero_iff.mpr
    ⟨pow_ne_zero _ hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpvdvd⟩
  set ζ':𝓞 L := hζm.toInteger ^ q
  have hmq:m / q = p ^ (k + 1) := by rw [hq, Nat.div_div_self hpvdvd hm0, ← hk]
  have hζ':IsPrimitiveRoot ζ' (p ^ (k + 1)) := by
    have h := hζm.toInteger_isPrimitiveRoot.pow_of_dvd hq0 hqdvd
    rwa [hmq] at h
  have hassoc:Associated (p:𝓞 L) ((ζ' - 1) ^ (p ^ k * (p - 1))) :=
    associated_natCast_sub_one_pow hζ'
  have hφ2 : 2 ≤ p ^ k * (p - 1) := two_pow_mul_pred hp hbad
  have hspan𝔭:Ideal.span {(p:𝓞 K)} = 𝔭 :=
    span_singleton_natCast_finrank_one K hd1 p hp 𝔭 hpmem𝔭
  have:𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal h𝔭
  obtain ⟨𝔓, h𝔓max, h𝔓lo⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (R := 𝓞 K) (S := 𝓞 L) 𝔭
  have:𝔓.IsPrime := h𝔓max.isPrime
  have := h𝔓lo
  have hnotdvd : ¬ 𝔓 ∣ differentIdeal (𝓞 K) (𝓞 L) := by
    rw [not_dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L)]
    exact hunr.2 𝔓 h𝔓max h𝔓lo
  apply hnotdvd
  have hdvd2:𝔓 ^ 2 ∣ 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) := by
    have hmapeq:𝔭.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {(p:𝓞 L)} := by
      rw [← hspan𝔭, Ideal.map_span, Set.image_singleton, map_natCast]
    have hspanL:Ideal.span {(p:𝓞 L)} = (Ideal.span {ζ' - 1}) ^ (p ^ k * (p - 1)) := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.span_singleton_eq_span_singleton.mpr hassoc
    have hpmem𝔓 : (p:𝓞 L) ∈ 𝔓 := by
      have h1:algebraMap (𝓞 K) (𝓞 L) (p:𝓞 K) ∈ 𝔓 := by
        rw [h𝔓lo.over] at hpmem𝔭; exact hpmem𝔭
      rwa [map_natCast] at h1
    have hsub𝔓:ζ' - 1 ∈ 𝔓 := by
      have hpow : (ζ' - 1) ^ (p ^ k * (p - 1)) ∈ 𝔓 := by
        obtain ⟨u, hu⟩ := hassoc
        rw [← hu]; exact Ideal.mul_mem_right _ _ hpmem𝔓
      exact ‹𝔓.IsPrime›.mem_of_pow_mem _ hpow
    have hdvd1:𝔓 ∣ Ideal.span {ζ' - 1} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hsub𝔓)
    rw [hmapeq, hspanL]
    exact dvd_trans (pow_dvd_pow 𝔓 hφ2) (pow_dvd_pow_of_dvd hdvd1 _)
  simpa using pow_sub_one_dvd_differentIdeal (𝓞 K) 𝔓 2 h𝔭 hdvd2
open UniqueFactorizationMonoid in
private theorem ct_fibre_bound_one {ζ:L} (hζ:IsPrimitiveRoot ζ m)
    (hd1:Module.finrank ℚ K = 1) (hm:m % 4 ≠ 2) :
    ∃ κ C':ℝ, ∀ g:Gal(L/K), ∀ N:ℕ, 1 ≤ N →
      |(Nat.card {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobIdeal K L 𝔞 = g}:ℝ)
          - κ * (N:ℝ)|
        ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  classical
  obtain ⟨κ₀, C₀, hunif⟩ := ex_kappa_unif K L m hζ
  refine ⟨κ₀, C₀, fun g N hN1 ↦ ?_⟩
  have hbadtop : (fin_isBadPart K L m N).toFinset = {⊤} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun 𝔟 h𝔟 ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset]
      refine ⟨by rw [Ne, ← Ideal.one_eq_top]; exact one_ne_zero, fun 𝔭 h𝔭 ↦ ?_, ?_⟩
      · rw [← Ideal.one_eq_top, normalizedFactors_one] at h𝔭
        exact absurd h𝔭 (Multiset.notMem_zero _)
      · rw [Ideal.absNorm_top]; exact hN1
    · rw [Set.Finite.mem_toFinset] at h𝔟
      obtain ⟨h0, hfac, _⟩ := h𝔟
      by_contra htop
      have hfac0:normalizedFactors 𝔟 ≠ 0 := by
        intro h
        have:𝔟 = 1 := by
          have hp := Ideal.prod_normalizedFactors_eq_self h0
          rw [h, Multiset.prod_zero] at hp; exact hp.symm
        rw [Ideal.one_eq_top] at this; exact htop this
      obtain ⟨𝔭, h𝔭⟩ := Multiset.exists_mem_of_ne_zero hfac0
      have hprime := prime_of_normalized_factor 𝔭 h𝔭
      have:𝔭.IsPrime := Ideal.isPrime_of_prime hprime
      exact (hfac 𝔭 h𝔭).2 (coprime_norm_unram_finrank_one K L m hd1 𝔭
        hprime.ne_zero (hfac 𝔭 h𝔭).1 hm)
  rw [ct_L2_sum_res K L m hζ g N, hbadtop, Finset.sum_singleton,
    frobIdeal_one, inv_one, mul_one, Ideal.absNorm_top, Nat.div_one]
  exact hunif (hζ.autToPow K g) ⟨g, rfl⟩ N hN1
end L2Assembly
theorem ex_ct_frobIdeal_fibre_sub_kappa_mul_le
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2) :
    ∃ κ C':ℝ, ∀ g:Gal(L/K), ∀ N:ℕ, 1 ≤ N →
      |(Nat.card {𝔞:Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
              (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                frobIdeal K L 𝔞 = g}:ℝ)
          - κ * (N:ℝ)|
        ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  obtain ⟨ζ, hζ⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot K L (Set.mem_singleton m) (NeZero.ne m)
  rcases Nat.lt_or_ge (Module.finrank ℚ K) 2 with hlt | hge
  · have hd1:Module.finrank ℚ K = 1 := le_antisymm (by lia) Module.finrank_pos
    exact ct_fibre_bound_one K L m hζ hd1 hm
  · exact ct_fibre_bound_two_le K L m hζ hge
private theorem ct_unram_frobValueFibre_sum
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ:galChar K L) (ζ:ℂ) (N:ℕ) :
    Nat.card {𝔞:Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              (χ (frobIdeal K L 𝔞):ℂ) = ζ}
        = ∑ g : {g:Gal(L/K) // (χ g:ℂ) = ζ}, Nat.card {𝔞:Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              frobIdeal K L 𝔞 = g.1} := by
  classical
  have hfinN:Finite {𝔞:Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N} :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N).to_subtype
  have hfin : ∀ g : {g:Gal(L/K) // (χ g:ℂ) = ζ},
      Finite {𝔞:Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            frobIdeal K L 𝔞 = g.1} := fun g ↦
    Finite.of_injective
      (fun a ↦ (⟨a.1, a.2.2.1⟩ : {𝔞:Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N}))
      (fun _ _ hab ↦ by ext1; simpa using hab)
  rw [← Nat.card_sigma]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun a ↦ (⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, by rw [a.2.2.2.2.2]; exact a.1.2⟩ :
      {𝔞:Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            (χ (frobIdeal K L 𝔞):ℂ) = ζ})) ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨g₁, hg₁⟩, ⟨𝔞, ha1, ha2, haU, ha3⟩⟩ ⟨⟨g₂, hg₂⟩, ⟨𝔟, hb1, hb2, hbU, hb3⟩⟩ hab
    have h𝔞𝔟:𝔞 = 𝔟 := congrArg Subtype.val hab
    subst h𝔞𝔟
    have hg:g₁ = g₂ := ha3.symm.trans hb3
    subst hg
    rfl
  · rintro ⟨𝔞, h1, h2, hU, h3⟩
    exact ⟨⟨⟨frobIdeal K L 𝔞, h3⟩, ⟨𝔞, h1, h2, hU, rfl⟩⟩, rfl⟩
theorem ex_ct_idealChar_const_mul_add_pow
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2) (χ:galChar K L) (_hχ:χ ≠ 1) :
    ∃ C C':ℝ, ∀ ζ:ℂ, ζ ^ orderOf χ = 1 → ∀ N:ℕ, 1 ≤ N →
      |(Nat.card {𝔞:Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ idealChar K L χ 𝔞 = ζ}:ℝ)
          - C * (N:ℝ)|
        ≤ C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  classical
  obtain ⟨κ, C₂, hL2⟩ := ex_ct_frobIdeal_fibre_sub_kappa_mul_le K L m hm
  set κ₀:ℕ := Nat.card (MonoidHom.ker χ) with hκ₀
  refine ⟨(κ₀:ℝ) * κ, (κ₀:ℝ) * C₂, fun ζ hζ N hN ↦ ?_⟩
  set P:ℝ := (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) with hP
  have hord : 0 < orderOf χ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)
  have hζ0:ζ ≠ 0 := by
    intro h; subst h
    rw [zero_pow hord.ne'] at hζ
    exact zero_ne_one hζ
  set ζu:ℂˣ := Units.mk0 ζ hζ0
  have hζuval : (ζu:ℂ) = ζ := rfl
  have hζun:ζu ^ orderOf χ = 1 := by
    apply Units.ext; push_cast; rw [hζuval]; exact hζ
  set B:ℝ := (Nat.card {𝔞:Ideal (𝓞 K) //
      𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
        (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
          (χ (frobIdeal K L 𝔞):ℂ) = ζ}:ℝ) with hB
  have hAB : (Nat.card {𝔞:Ideal (𝓞 K) //
      𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ idealChar K L χ 𝔞 = ζ}:ℝ) = B := by
    rw [hB]
    exact congrArg _
      (ct_valueFibre_ct_unram_frobValueFibre K L m χ ζ hζ0 N)
  rw [hAB]
  have hpart:B = ∑ g : {g:Gal(L/K) // (χ g:ℂ) = ζ},
      (Nat.card {𝔞:Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            frobIdeal K L 𝔞 = g.1}:ℝ) := by
    rw [hB, ct_unram_frobValueFibre_sum K L m χ ζ N, Nat.cast_sum]
  have hSκ₀:Nat.card {g:Gal(L/K) // (χ g:ℂ) = ζ} = κ₀ := by
    rw [hκ₀]
    have heq : {g:Gal(L/K) // (χ g:ℂ) = ζ} = {g:Gal(L/K) // χ g = ζu} := by
      congr 1; ext g
      rw [← hζuval]
      exact ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩
    rw [heq]
    let:CommGroup Gal(L/K) := { mul_comm := mul_comm' }
    exact ct_charFibre_ct_ker χ ζu hζun
  have hcardℝ : (Fintype.card {g:Gal(L/K) // (χ g:ℂ) = ζ}:ℝ) = (κ₀:ℝ) := by
    rw [← Nat.card_eq_fintype_card, hSκ₀]
  rw [hpart]
  calc
    |∑ g : {g:Gal(L/K) // (χ g:ℂ) = ζ},
          (Nat.card {𝔞:Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
              (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                frobIdeal K L 𝔞 = g.1}:ℝ)
          - (κ₀:ℝ) * κ * N|
        = |∑ g : {g:Gal(L/K) // (χ g:ℂ) = ζ},
            ((Nat.card {𝔞:Ideal (𝓞 K) //
              𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
                (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                  frobIdeal K L 𝔞 = g.1}:ℝ) - κ * N)| := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardℝ]
          ring_nf
    _ ≤ ∑ g : {g:Gal(L/K) // (χ g:ℂ) = ζ},
          |(Nat.card {𝔞:Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
              (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                frobIdeal K L 𝔞 = g.1}:ℝ) - κ * N| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g : {g:Gal(L/K) // (χ g:ℂ) = ζ}, C₂ * P :=
          Finset.sum_le_sum fun g _ ↦ hL2 g.1 N hN
    _ = (κ₀:ℝ) * C₂ * P := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardℝ]; ring
private theorem sum_nthRootsFinset_z {R:Type*} [CommRing R] [IsDomain R]
    {ζ:R} {n:ℕ} (hζ:IsPrimitiveRoot ζ n) (hn : 1 < n) :
    ∑ v ∈ Polynomial.nthRootsFinset n (1:R), v = 0 := by
  classical
  have hn0:n ≠ 0 := by lia
  have hζ0:ζ ≠ 0 := hζ.ne_zero hn0
  have hmem : ∀ {z:R}, z ∈ Polynomial.nthRootsFinset n (1:R) ↔ z ^ n = 1 := fun {z} ↦
    Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn0) 1
  have himg : (Polynomial.nthRootsFinset n (1:R)).image (ζ * ·) =
      Polynomial.nthRootsFinset n 1 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (Finset.card_image_of_injective _ (mul_right_injective₀ hζ0)).ge
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact hmem.mpr (by rw [mul_pow, hζ.pow_eq_one, one_mul, hmem.mp hv])
  have hshift : ∑ v ∈ Polynomial.nthRootsFinset n (1:R), v =
      ζ * ∑ v ∈ Polynomial.nthRootsFinset n 1, v := by
    nth_rewrite 1 [← himg]
    rw [Finset.sum_image fun a _ b _ h ↦ mul_right_injective₀ hζ0 h, Finset.mul_sum]
  rcases mul_eq_zero.mp (by rw [sub_mul, one_mul, ← hshift, sub_self] :
      (ζ - 1) * ∑ v ∈ Polynomial.nthRootsFinset n (1:R), v = 0) with h | h
  · exact absurd (sub_eq_zero.mp h) (hζ.ne_one hn)
  · exact h
private theorem idealChar_mem_insert_z_nthRootsFinset
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ:galChar K L) (𝔞:Ideal (𝓞 K)) :
    idealChar K L χ 𝔞 ∈
      insert (0:ℂ) (Polynomial.nthRootsFinset (orderOf χ) 1) := by
  classical
  by_cases hU : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭
  · refine Finset.mem_insert_of_mem
      (Polynomial.mem_nthRootsFinset (orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)) 1 |>.mpr ?_)
    rw [idealChar_char_frobIdeal K L m χ hU,
      ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one,
      MonoidHom.one_apply, Units.val_one]
  · push Not at hU
    obtain ⟨𝔭, h𝔭, hram⟩ := hU
    rw [idealChar_map_prod,
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨𝔭, h𝔭, if_neg hram⟩)]
    exact Finset.mem_insert_self _ _
private theorem sum_idealChar_sum_ct_sub_mul
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ:galChar K L) (hord2 : 1 < orderOf χ) (C₀:ℝ)
    (N:ℕ) [Fintype {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N}] :
    ∑ 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N},
        idealChar K L χ 𝔞.1
      = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1,
          (((Nat.card {𝔞:Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ idealChar K L χ 𝔞 = v}:ℝ)
              - C₀ * N:ℝ):ℂ) * v := by
  classical
  obtain ⟨ζ₀, hζ₀⟩ : ∃ z:ℂ, IsPrimitiveRoot z (orderOf χ) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (by lia)⟩
  have h0R : (0:ℂ) ∉ Polynomial.nthRootsFinset (orderOf χ) 1 := fun h ↦ by
    rw [Polynomial.mem_nthRootsFinset (by lia) 1, zero_pow (by lia)] at h
    exact zero_ne_one h
  calc ∑ 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N},
        idealChar K L χ 𝔞.1
      = ∑ v ∈ insert (0:ℂ) (Polynomial.nthRootsFinset (orderOf χ) 1),
          ∑ 𝔞 ∈ (Finset.univ:Finset {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N})
            with idealChar K L χ 𝔞.1 = v, v :=
        (Finset.sum_fiberwise_of_maps_to'
          (fun 𝔞 _ ↦ idealChar_mem_insert_z_nthRootsFinset K L m χ 𝔞.1)
          fun z:ℂ ↦ z).symm
    _ = ∑ v ∈ insert (0:ℂ) (Polynomial.nthRootsFinset (orderOf χ) 1),
          (Nat.card {𝔞:Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ idealChar K L χ 𝔞 = v}:ℂ) * v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine congrArg (· * v) (congrArg (Nat.cast:ℕ → ℂ) ?_)
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
          (fun 𝔞:Ideal (𝓞 K) ↦ 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N)
          (fun 𝔞 ↦ idealChar K L χ 𝔞 = v)).trans
          (Equiv.subtypeEquivRight fun 𝔞 ↦ and_assoc))
    _ = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1, (Nat.card {𝔞:Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ idealChar K L χ 𝔞 = v}:ℂ) * v := by
        rw [Finset.sum_insert h0R, mul_zero, zero_add]
    _ = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1, ((((Nat.card {𝔞:Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ idealChar K L χ 𝔞 = v}:ℝ)
            - C₀ * N:ℝ):ℂ) * v + ((C₀ * N:ℝ):ℂ) * v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        push_cast
        ring
    _ = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1, (((Nat.card {𝔞:Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ idealChar K L χ 𝔞 = v}:ℝ)
            - C₀ * N:ℝ):ℂ) * v := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_nthRootsFinset_z hζ₀ hord2, mul_zero, add_zero]
private theorem fin_nzIdeal_norm_le (K:Type*) [Field K] [NumberField K] (N:ℕ) :
    Finite {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N} :=
  haveI:Finite {𝔞:Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N} :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N).to_subtype
  Finite.of_injective (fun a ↦ (⟨a.1, a.2.2⟩ : {𝔞:Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N}))
    fun _ _ hab ↦ Subtype.ext (by simpa using hab)
theorem char_sum_geometry_numbers_bound
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2) (χ:galChar K L) (_hχ:χ ≠ 1) :
    ∃ C:ℝ, ∀ N:ℕ,
      ‖∑' 𝔞 : {𝔞:Ideal (𝓞 K) //
                𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N},
        idealChar K L χ 𝔞.1‖
        ≤ C * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
  classical
  obtain ⟨C₀, C', hcount⟩ := ex_ct_idealChar_const_mul_add_pow K L m hm χ _hχ
  refine ⟨(orderOf χ:ℝ) * C', fun N ↦ ?_⟩
  have hC' : 0 ≤ C' := (abs_nonneg _).trans (by simpa using hcount 1 (one_pow _) 1 le_rfl)
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · have:IsEmpty {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ 0} :=
      ⟨fun 𝔞 ↦ 𝔞.2.1 (Ideal.absNorm_eq_zero_iff.mp (Nat.le_zero.mp 𝔞.2.2))⟩
    rw [tsum_empty, norm_zero]
    positivity
  have hord0:orderOf χ ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)).ne'
  have hord2 : 1 < orderOf χ :=
    lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hord0) fun h ↦ _hχ (orderOf_eq_one_iff.mp h.symm)
  obtain ⟨ζ₀, hζ₀⟩ : ∃ z:ℂ, IsPrimitiveRoot z (orderOf χ) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hord0⟩
  set R:Finset ℂ := Polynomial.nthRootsFinset (orderOf χ) (1:ℂ) with hR
  have hmemR : ∀ {z:ℂ}, z ∈ R ↔ z ^ orderOf χ = 1 := fun {z} ↦
    Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hord0) 1
  have := fin_nzIdeal_norm_le K N
  have := Fintype.ofFinite {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N}
  rw [tsum_fintype, sum_idealChar_sum_ct_sub_mul K L m χ hord2 C₀ N]
  calc ‖∑ v ∈ R, (((Nat.card {𝔞:Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ idealChar K L χ 𝔞 = v}:ℝ)
          - C₀ * N:ℝ):ℂ) * v‖
      ≤ ∑ v ∈ R, ‖(((Nat.card {𝔞:Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ idealChar K L χ 𝔞 = v}:ℝ)
            - C₀ * N:ℝ):ℂ) * v‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ R, C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (hmemR.mp hv) hord0, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact hcount v (hmemR.mp hv) N hN1
    _ = (orderOf χ:ℝ) * C' * (N:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹) := by
        rw [Finset.sum_const, hR, hζ₀.card_nthRootsFinset, nsmul_eq_mul]
        ring
private noncomputable def galCharCoeff
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) (n:ℕ):ℂ :=
  ∑' 𝔞 : {𝔞:NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n}, idealChar K L χ 𝔞.1.1
private theorem fin_nzIdeal_norm_eq
    (K:Type*) [Field K] [NumberField K] (n:ℕ) :
    Finite {𝔞:NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I:NonzeroIdeal K ↦ I.1)
    ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)
@[simp] private theorem galCharCoeff_z
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L):galCharCoeff K L χ 0 = 0 := by
  have:IsEmpty {𝔞:NonzeroIdeal K // Ideal.absNorm 𝔞.1 = 0} :=
    ⟨fun 𝔞 ↦ 𝔞.1.2 (Ideal.absNorm_eq_zero_iff.mp 𝔞.2)⟩
  rw [galCharCoeff, tsum_empty]
private theorem norm_galCharCoeff_le
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) (n:ℕ) :
    ‖galCharCoeff K L χ n‖ ≤ (normMult K n:ℝ) := by
  have := fin_nzIdeal_norm_eq K n
  have := Fintype.ofFinite {𝔞:NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n}
  calc ‖galCharCoeff K L χ n‖
      ≤ ∑' 𝔞 : {𝔞:NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n},
          ‖idealChar K L χ 𝔞.1.1‖ :=
        norm_tsum_le_tsum_norm Summable.of_finite
    _ = ∑ 𝔞 : {𝔞:NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n},
          ‖idealChar K L χ 𝔞.1.1‖ := tsum_fintype _
    _ ≤ ∑ _𝔞 : {𝔞:NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n}, (1:ℝ) :=
        Finset.sum_le_sum fun 𝔞 _ ↦ norm_idealChar_one K L χ 𝔞.1.1
    _ = (normMult K n:ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, normMult,
          Nat.card_eq_fintype_card]
        simp [Finset.card_univ]
private theorem sum_galCharCoeff_tsum_norm_le
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) (n:ℕ) :
    ∑ k ∈ Finset.Icc 1 n, galCharCoeff K L χ k =
      ∑' 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n},
        idealChar K L χ 𝔞.1 := by
  classical
  have := fin_nzIdeal_norm_le K n
  have := Fintype.ofFinite {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n}
  rw [tsum_fintype, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 n)
      (g := fun 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n} ↦ Ideal.absNorm 𝔞.1)
      (fun 𝔞 _ ↦ Finset.mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔞.2.1), 𝔞.2.2⟩)
      (fun 𝔞 ↦ idealChar K L χ 𝔞.1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [galCharCoeff, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have := fin_nzIdeal_norm_eq K k
  have := Fintype.ofFinite {𝔞:NonzeroIdeal K // Ideal.absNorm 𝔞.1 = k}
  rw [tsum_fintype]
  exact Fintype.sum_equiv
    { toFun := fun ⟨⟨𝔞, h𝔞ne⟩, hnorm⟩ ↦
        (⟨⟨𝔞, h𝔞ne, hnorm.le.trans (Finset.mem_Icc.mp hk).2⟩, hnorm⟩ :
          {x : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n} // Ideal.absNorm x.1 = k})
      invFun := fun ⟨⟨𝔞, h𝔞⟩, hnorm⟩ ↦ ⟨⟨𝔞, h𝔞.1⟩, hnorm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
private theorem sum_galCharCoeff_isBigO
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2) (χ:galChar K L) (_hχ:χ ≠ 1) :
    (fun n:ℕ ↦ ∑ k ∈ Finset.Icc 1 n, galCharCoeff K L χ k)
      =O[Filter.atTop] (fun n:ℕ ↦ (n:ℝ) ^ (1 - (Module.finrank ℚ K:ℝ)⁻¹)) := by
  obtain ⟨C, hC⟩ := char_sum_geometry_numbers_bound K L m hm χ _hχ
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [sum_galCharCoeff_tsum_norm_le K L χ n,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact hC n
private theorem sum_norm_galCharCoeff_isBigO
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) :
    (fun n:ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖galCharCoeff K L χ k‖)
      =O[Filter.atTop] (fun n:ℕ ↦ (n:ℝ) ^ (1:ℝ)) := by
  refine (Asymptotics.isBigO_of_le Filter.atTop fun n ↦ ?_).trans
    (sum_normMult_isBigO K)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  exact Finset.sum_le_sum fun k _ ↦ norm_galCharCoeff_le K L χ k
private theorem lseries_galCharCoeff_tsum
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) (s:ℂ) (hs : 1 < s.re) :
    LSeries (galCharCoeff K L χ) s =
      ∑' 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥},
        idealChar K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I:NonzeroIdeal K ↦ Ideal.absNorm I.1) with he
  have hsummable:Summable fun I:NonzeroIdeal K ↦
      ‖idealChar K L χ I.1 * (Ideal.absNorm I.1:ℂ) ^ (-s)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun I ↦ ?_)
      (hasSum_nzIdeal_norm_cpow K hs).summable.norm
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_idealChar_one K L χ I.1)
  have hsummable_sigma:Summable fun p:Σ n, {I:NonzeroIdeal K // Ideal.absNorm I.1 = n} ↦
      idealChar K L χ (e p).1 * (Ideal.absNorm (e p).1:ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I:NonzeroIdeal K ↦
      idealChar K L χ I.1 * (Ideal.absNorm I.1:ℂ) ^ (-s))).mpr hsummable.of_norm
  have hfiber_val : ∀ n:ℕ,
      (∑' y : {I:NonzeroIdeal K // Ideal.absNorm I.1 = n},
        idealChar K L χ (y.1).1 * (Ideal.absNorm (y.1).1:ℂ) ^ (-s))
        = galCharCoeff K L χ n * (n:ℂ) ^ (-s) := fun n ↦ by
    have hconst : ∀ y : {I:NonzeroIdeal K // Ideal.absNorm I.1 = n},
        idealChar K L χ (y.1).1 * (Ideal.absNorm (y.1).1:ℂ) ^ (-s) =
          idealChar K L χ (y.1).1 * (n:ℂ) ^ (-s) := fun y ↦ by rw [y.2]
    rw [tsum_congr hconst, tsum_mul_right, galCharCoeff]
  rw [show LSeries (galCharCoeff K L χ) s =
      ∑' n, galCharCoeff K L χ n * (n:ℂ) ^ (-s) from
    tsum_congr fun n ↦ LSeries.term_def₀ (galCharCoeff_z K L χ) s n,
    ← e.tsum_eq (fun I:NonzeroIdeal K ↦
      idealChar K L χ I.1 * (Ideal.absNorm I.1:ℂ) ^ (-s)),
    hsummable_sigma.tsum_sigma]
  exact (tsum_congr hfiber_val).symm
open MeasureTheory Set in
private theorem setIntegral_Ioi_one_mul_cpow_mellin (S:ℝ → ℂ) (hS : ∀ t < 1, S t = 0) (s:ℂ) :
    ∫ t in Ioi (1:ℝ), S t * (t:ℂ) ^ (-(s + 1)) = mellin S (-s) := by
  rw [mellin, show (∫ t in Ioi (0:ℝ), (t:ℂ) ^ (-s - 1) • S t) =
      ∫ t in Ioi (1:ℝ), (t:ℂ) ^ (-s - 1) • S t from ?_]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [smul_eq_mul]
    ring_nf
  · have hinter:Ioi (0:ℝ) ∩ Ioi (1:ℝ) = Ioi (1:ℝ) :=
      inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))
    rw [← hinter, ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [show ∀ᵐ t:ℝ ∂volume, t ≠ 1 from
      ae_iff.mpr (by simp:volume {x:ℝ | ¬x ≠ 1} = 0)] with t ht _
    rw [indicator_apply]
    by_cases h1:t ∈ Ioi (1:ℝ)
    · rw [if_pos h1]
    · rw [if_neg h1, hS t (lt_of_le_of_ne (not_lt.mp (by simpa using h1)) ht), smul_zero]
open Filter Topology Set MeasureTheory Asymptotics in
theorem artinL_an_extension
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2) (χ:galChar K L) (_hχ:χ ≠ 1) :
    ∃ Lf:ℂ → ℂ,
      AnalyticOn ℂ Lf {s:ℂ | 1 - (Module.finrank ℚ K:ℝ)⁻¹ < s.re} ∧
      (∀ s:ℂ, 1 < s.re →
        Lf s =
          ∑' 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥},
            idealChar K L χ 𝔞.1 *
              (Ideal.absNorm 𝔞.1:ℂ) ^ (-s)) := by
  classical
  set r:ℝ := 1 - (Module.finrank ℚ K:ℝ)⁻¹ with hr_def
  have hrinv : (0:ℝ) < (Module.finrank ℚ K:ℝ)⁻¹ := by
    rw [inv_pos]; exact_mod_cast Module.finrank_pos
  have hr0 : 0 ≤ r := by
    rw [hr_def, sub_nonneg, inv_le_one_iff₀]; right; exact_mod_cast Module.finrank_pos
  have hr1:r < 1 := by rw [hr_def]; linarith
  set S:ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, galCharCoeff K L χ k with hS_def
  have hS_zero : ∀ t:ℝ, t < 1 → S t = 0 := fun t ht ↦ by
    change ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, galCharCoeff K L χ k = 0
    rw [Nat.floor_eq_zero.mpr ht, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
  have hS_bigO:S =O[Filter.atTop] (fun t:ℝ ↦ t ^ r) :=
    ((sum_galCharCoeff_isBigO K L m hm χ _hχ).comp_tendsto
      tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow hr0 (Filter.eventually_ge_atTop 0)
  refine ⟨fun s ↦ s * mellin S (-s), ?_, fun s hs ↦ ?_⟩
  · refine DifferentiableOn.analyticOn (fun s₀ hs₀ ↦ ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    have hs₀':r < s₀.re := hs₀
    have hfc:LocallyIntegrableOn S (Ioi (0:ℝ)) := by
      simpa only [one_mul] using (locallyIntegrableOn_mul_sum_Icc (a := 0) (m := 1)
        (galCharCoeff K L χ) le_rfl (locallyIntegrableOn_const 1)).mono_set
          Set.Ioi_subset_Ici_self
    have hf_top:S =O[Filter.atTop] (fun t:ℝ ↦ t ^ (-(-r))) := by rw [neg_neg]; exact hS_bigO
    have hf_bot:S =O[𝓝[>] (0:ℝ)] (fun t:ℝ ↦ t ^ (-(-s₀.re - 1))) :=
      Filter.EventuallyEq.trans_isBigO
        (by filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using
          hS_zero t (Set.mem_Ioo.mp ht).2) (Asymptotics.isBigO_zero _ _)
    have hmellin:DifferentiableAt ℂ (mellin S) (-s₀) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top (by rw [Complex.neg_re]; linarith)
        hf_bot (by rw [Complex.neg_re]; linarith)
    exact (differentiableAt_id.mul (hmellin.comp s₀ differentiableAt_id.neg)).differentiableWithinAt
  · have hssum:LSeriesSummable (galCharCoeff K L χ) s :=
      LSeriesSummable_of_sum_norm_bigO (sum_norm_galCharCoeff_isBigO K L χ) zero_le_one
        (by exact_mod_cast hs)
    rw [← lseries_galCharCoeff_tsum K L χ s hs,
      LSeries_eq_mul_integral (galCharCoeff K L χ) hr0
        (lt_of_lt_of_le hr1 (by exact_mod_cast hs.le)) hssum
        (sum_galCharCoeff_isBigO K L m hm χ _hχ),
      setIntegral_Ioi_one_mul_cpow_mellin S hS_zero s]
open Filter Topology Set in
private theorem logDedekindZeta_re_lim_top
    (L:Type*) [Field L] [NumberField L] :
    Tendsto (fun s:ℝ ↦ Real.log (NumberField.dedekindZeta L (s:ℂ)).re)
      (𝓝[>] (1:ℝ)) atTop := by
  obtain ⟨C, hC⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded L
  have hlog:Tendsto (fun s:ℝ ↦ Real.log (1 / (s - 1)) + -C) (𝓝[>] (1:ℝ)) atTop :=
    lim_log_one_div_sub_one_top.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [hC] with s hs
  linarith [(abs_le.mp hs).1]
open Filter Topology Set in
private theorem an_logN_apply_z {f:ℂ → ℂ}
    (hf:AnalyticAt ℂ f 1) (hf0:f 1 = 0)
    (hne : ¬ ∀ᶠ z in 𝓝 (1:ℂ), f z = 0) :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      Real.log ‖f (s:ℂ)‖ ≤ -Real.log (1 / (s - 1)) + C := by
  obtain ⟨n, g, hg_an, hg_ne, hg_eq⟩ :=
    (AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff hf).mpr hne
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · refine absurd ?_ hg_ne
      have := hg_eq.self_of_nhds
      rw [pow_zero, one_smul] at this
      rw [← this, hf0]
    · exact h
  have hg_cont:ContinuousAt g 1 := hg_an.continuousAt
  have hCg : ∀ᶠ z in 𝓝 (1:ℂ), ‖g z‖ ≤ ‖g 1‖ + 1 := by
    filter_upwards [hg_cont.norm.eventually (Metric.ball_mem_nhds ‖g 1‖ one_pos)] with z hz
    rw [Real.dist_eq] at hz
    linarith [(abs_lt.mp hz).2]
  have hg0 : ∀ᶠ z in 𝓝 (1:ℂ), g z ≠ 0 := hg_cont.eventually_ne hg_ne
  refine ⟨‖g 1‖ + 1, ?_⟩
  have hmap:Tendsto (fun s:ℝ ↦ (s:ℂ)) (𝓝[>] (1:ℝ)) (𝓝 (1:ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp nhdsWithin_le_nhds
  have hIoo:Set.Ioo (1:ℝ) 2 ∈ 𝓝[>] (1:ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hmap.eventually hg_eq, hmap.eventually hCg, hmap.eventually hg0, hIoo]
    with s hfeq hgle hgne hsmem
  obtain ⟨hs1, hs2⟩ := hsmem
  have hpos : (0:ℝ) < s - 1 := by linarith
  have hlt1:s - 1 < 1 := by linarith
  have hgpos : (0:ℝ) < ‖g (s:ℂ)‖ := norm_pos_iff.mpr hgne
  have hnorm : ‖f (s:ℂ)‖ = (s - 1) ^ n * ‖g (s:ℂ)‖ := by
    rw [hfeq, norm_smul, norm_pow]
    congr 2
    rw [show ((s:ℂ) - 1) = (((s - 1:ℝ)):ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  rw [hnorm, Real.log_mul (by positivity) hgpos.ne', Real.log_pow]
  have hlog_neg:Real.log (s - 1) < 0 := Real.log_neg hpos hlt1
  have hn_ge : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
  have hn_step : (n:ℝ) * Real.log (s - 1) ≤ Real.log (s - 1) := by
    nlinarith [hn_ge, hlog_neg]
  have hloginv : -Real.log (1 / (s - 1)) = Real.log (s - 1) := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hloginv]
  have hgle':Real.log ‖g (s:ℂ)‖ ≤ ‖g 1‖ + 1 := by
    calc Real.log ‖g (s:ℂ)‖ ≤ Real.log (‖g 1‖ + 1) :=
          Real.log_le_log hgpos hgle
      _ ≤ ‖g 1‖ + 1 := Real.log_le_self (by positivity)
  linarith
local instance galChar.instFintype
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L]:Fintype (galChar K L) :=
  Fintype.ofFinite _
noncomputable def artinD2
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) (s:ℂ):ℂ :=
  ∑' 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥},
    idealChar K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s)
private theorem norm_one_sub_inv_sub_one_le {y:ℂ} (hy : ‖y‖ ≤ 1 / 2) :
    ‖(1 - y)⁻¹ - 1‖ ≤ 2 * ‖y‖ := by
  have hyne1 : (1:ℂ) - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hy)
  have heq : (1 - y)⁻¹ - 1 = y * (1 - y)⁻¹ := by field_simp; ring
  rw [heq, norm_mul]
  have hnorm_lb : (2:ℝ)⁻¹ ≤ ‖(1:ℂ) - y‖ :=
    calc (2:ℝ)⁻¹ = 1 - 1 / 2 := by norm_num
      _ ≤ 1 - ‖y‖ := by linarith
      _ ≤ ‖(1:ℂ)‖ - ‖y‖ := by rw [norm_one]
      _ ≤ ‖(1:ℂ) - y‖ := norm_sub_norm_le 1 y
  have hinv : ‖(1 - y)⁻¹‖ ≤ 2 := by
    rw [norm_inv, show (2:ℝ) = (2⁻¹:ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hnorm_lb
  rw [mul_comm 2 ‖y‖]
  gcongr
private theorem two_norm {R:Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] {𝔭:Ideal R} (hp:𝔭.IsPrime) (hb:𝔭 ≠ ⊥) :
    2 ≤ Ideal.absNorm 𝔭 := by
  have hne0:Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ hb (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1:Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  lia
private theorem norm_norm_cpow_neg_half {R:Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] {s:ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭:Ideal R // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1:ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have h2le : 2 ≤ Ideal.absNorm 𝔭.1 := two_norm 𝔭.2.1 𝔭.2.2
  have hpos : 0 < Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
  have hb2 : (2:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := by exact_mod_cast h2le
  have hb1 : (1:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := one_le_two.trans hb2
  calc (Ideal.absNorm 𝔭.1:ℝ) ^ (-s.re)
      ≤ (Ideal.absNorm 𝔭.1:ℝ) ^ (-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
    _ = ((Ideal.absNorm 𝔭.1:ℝ))⁻¹ := Real.rpow_neg_one _
    _ ≤ (2:ℝ)⁻¹ := by rw [inv_le_inv₀ (by linarith) (by norm_num)]; exact hb2
    _ = 1 / 2 := by norm_num
private theorem summ_norm_prime_factor_sub_one
    (L:Type*) [Field L] [NumberField L] {s:ℂ} (hs : 1 < s.re) :
    Summable fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      ‖(1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹ - 1‖ := by
  have hsum:Summable fun 𝔞:NonzeroIdeal L ↦ ‖(Ideal.absNorm 𝔞.1:ℂ) ^ (-s)‖ :=
    (hasSum_nzIdeal_norm_cpow L hs).summable.norm
  have hsumP:Summable fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      ‖(Ideal.absNorm 𝔓.1:ℂ) ^ (-s)‖ :=
    hsum.comp_injective (i := fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      (⟨𝔓.1, 𝔓.2.2⟩ : NonzeroIdeal L))
      (fun a b h ↦ Subtype.ext (by simpa using h))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun 𝔓 ↦ ?_) (hsumP.mul_left 2)
  exact norm_one_sub_inv_sub_one_le (norm_norm_cpow_neg_half (R := 𝓞 L) hs 𝔓)
private theorem hasProd_prime_factor
    (L:Type*) [Field L] [NumberField L] {s:ℂ} (hs : 1 < s.re) :
    HasProd (fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
        (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹) (NumberField.dedekindZeta L s) := by
  have hmul:Multipliable fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹ := by
    simpa using multipliable_one_add_of_summable
      (f := fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
        (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹ - 1)
      (summ_norm_prime_factor_sub_one L hs)
  rw [dZeta_tprod_prime L hs]
  exact hmul.hasProd
private theorem multipliable_prime_factor_subtype
    (L:Type*) [Field L] [NumberField L] {s:ℂ} (hs : 1 < s.re)
    (p : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} → Prop) :
    Multipliable fun 𝔓 : {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // p 𝔓} ↦
      (1 - (Ideal.absNorm 𝔓.1.1:ℂ) ^ (-s))⁻¹ := by
  have hsum:Summable ((fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      ‖(1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹ - 1‖) ∘ (↑) :
      {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // p 𝔓} → ℝ) :=
    (summ_norm_prime_factor_sub_one L hs).subtype p
  simpa using multipliable_one_add_of_summable
    (f := fun 𝔓 : {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // p 𝔓} ↦
      (1 - (Ideal.absNorm 𝔓.1.1:ℂ) ^ (-s))⁻¹ - 1) hsum
private theorem multipliable_artinLocalFactor
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) {s:ℂ} (hs : 1 < s.re) :
    Multipliable fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (1 - (χ (frobClass K L 𝔭.1).out:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹ := by
  have hsum:Summable fun 𝔞:NonzeroIdeal K ↦ ‖(Ideal.absNorm 𝔞.1:ℂ) ^ (-s)‖ :=
    (hasSum_nzIdeal_norm_cpow K hs).summable.norm
  have hsumP:Summable fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      ‖(Ideal.absNorm 𝔭.1:ℂ) ^ (-s)‖ :=
    hsum.comp_injective (i := fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (⟨𝔭.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩ : NonzeroIdeal K))
      (fun _ _ h ↦ Subtype.ext (by simpa using h))
  have hsummable:Summable fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      ‖(1 - (χ (frobClass K L 𝔭.1).out:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹ - 1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun 𝔭 ↦ ?_) (hsumP.mul_left 2)
    set y:ℂ := (χ (frobClass K L 𝔭.1).out:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s) with hy
    have hynorm : ‖y‖ ≤ 1 / 2 := by
      rw [hy, norm_mul, norm_galChar_out, one_mul]
      exact norm_norm_cpow_neg_half (R := 𝓞 K) hs
        ⟨𝔭.1, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩
    calc ‖(1 - y)⁻¹ - 1‖ ≤ 2 * ‖y‖ := norm_one_sub_inv_sub_one_le hynorm
      _ = 2 * ‖(Ideal.absNorm 𝔭.1:ℂ) ^ (-s)‖ := by
          rw [hy, norm_mul, norm_galChar_out, one_mul]
  simpa using multipliable_one_add_of_summable
    (f := fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (1 - (χ (frobClass K L 𝔭.1).out:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹ - 1) hsummable
private def underUP
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ UnramifiedIn K L (𝔓.under (𝓞 K))}) :
    {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} :=
  ⟨𝔓.1.under (𝓞 K), by have := 𝔓.2.1; exact inferInstance, 𝔓.2.2.2⟩
@[simp] private theorem underUP_val
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ UnramifiedIn K L (𝔓.under (𝓞 K))}) :
    (underUP K L 𝔓).1 = 𝔓.1.under (𝓞 K) := rfl
private def fiberUnderEquiv
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (c : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}) :
    {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ UnramifiedIn K L (𝔓.under (𝓞 K))} //
        underUP K L 𝔓 = c} ≃
      {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} where
  toFun 𝔓 := ⟨𝔓.1.1, 𝔓.1.2.1, ⟨by
    have h := congrArg Subtype.val 𝔓.2; rw [underUP_val] at h; rw [← h]⟩, 𝔓.1.2.2.1⟩
  invFun 𝔔 := ⟨⟨𝔔.1, 𝔔.2.1, 𝔔.2.2.2, by
      have := 𝔔.2.1; have := 𝔔.2.2.1; rw [← 𝔔.2.2.1.over]; exact c.2.2⟩, by
    have := 𝔔.2.1; have := 𝔔.2.2.1
    exact Subtype.ext (by rw [underUP_val]; exact 𝔔.2.2.1.over.symm)⟩
  left_inv 𝔓 := by ext; rfl
  right_inv 𝔔 := by ext; rfl
private def unramFlattenEquiv
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // UnramifiedIn K L (𝔓.1.under (𝓞 K))} ≃
      {𝔔:Ideal (𝓞 L) // 𝔔.IsPrime ∧ 𝔔 ≠ ⊥ ∧ UnramifiedIn K L (𝔔.under (𝓞 K))} where
  toFun 𝔓 := ⟨𝔓.1.1, 𝔓.1.2.1, 𝔓.1.2.2, 𝔓.2⟩
  invFun 𝔔 := ⟨⟨𝔔.1, 𝔔.2.1, 𝔔.2.2.1⟩, 𝔔.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
private def ramFlattenEquiv
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K))} ≃
      {𝔔:Ideal (𝓞 L) // 𝔔.IsPrime ∧ 𝔔 ≠ ⊥ ∧ ¬ UnramifiedIn K L (𝔔.under (𝓞 K))} where
  toFun 𝔓 := ⟨𝔓.1.1, 𝔓.1.2.1, 𝔓.1.2.2, 𝔓.2⟩
  invFun 𝔔 := ⟨⟨𝔔.1, 𝔔.2.1, 𝔔.2.2.1⟩, 𝔔.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
private theorem tprod_unram_prod_artinD
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] {s:ℂ} (hs : 1 < s.re) :
    (∏' 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          UnramifiedIn K L (𝔓.under (𝓞 K))},
        (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹)
      = ∏' χ:galChar K L, artinD2 K L χ s := by
  classical
  set F:Ideal (𝓞 L) → ℂ := fun 𝔭 ↦ (1 - (Ideal.absNorm 𝔭:ℂ) ^ (-s))⁻¹ with hF
  set G : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} → ℂ :=
    fun c ↦ ∏' χ:galChar K L,
      (1 - (χ (frobClass K L c.1).out:ℂ) * (Ideal.absNorm c.1:ℂ) ^ (-s))⁻¹ with hG
  have hmulU:Multipliable fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      UnramifiedIn K L (𝔓.under (𝓞 K))} ↦ F 𝔓.1 := by
    have hsumU:Summable ((fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
        ‖(1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹ - 1‖) ∘ (↑) :
        {x : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
          UnramifiedIn K L (x.1.under (𝓞 K))} → ℝ) :=
      (summ_norm_prime_factor_sub_one L hs).subtype
        (fun 𝔓 ↦ UnramifiedIn K L (𝔓.1.under (𝓞 K)))
    have hmul1:Multipliable fun 𝔓 : {x : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
        UnramifiedIn K L (x.1.under (𝓞 K))} ↦ F 𝔓.1.1 := by
      simpa [hF] using multipliable_one_add_of_summable
        (f := fun 𝔓 : {x : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
            UnramifiedIn K L (x.1.under (𝓞 K))} ↦
          (1 - (Ideal.absNorm 𝔓.1.1:ℂ) ^ (-s))⁻¹ - 1) hsumU
    exact (Equiv.multipliable_iff (unramFlattenEquiv K L).symm).mpr hmul1
  have hfibHasProd : ∀ c : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      HasProd (fun 𝔓 : {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          UnramifiedIn K L (𝔓.under (𝓞 K))} // underUP K L 𝔓 = c} ↦ F 𝔓.1.1) (G c) := by
    intro c
    have:c.1.IsPrime := c.2.1
    have:c.1.IsMaximal := c.2.1.isMaximal (UnramifiedIn.ne_bot K L c.2.2)
    have:Finite (c.1.primesOver (𝓞 L)) :=
      (IsDedekindDomain.primesOver_finite c.1 (𝓞 L)).to_subtype
    have:Finite {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} :=
      Finite.of_injective
        (fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} ↦
          (⟨𝔓.1, 𝔓.2.1, 𝔓.2.2.1⟩ : c.1.primesOver (𝓞 L)))
        (fun _ _ hab ↦ Subtype.ext
          (congrArg (fun z : c.1.primesOver (𝓞 L) => z.1) hab))
    have:Finite {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
        UnramifiedIn K L (𝔓.under (𝓞 K))} // underUP K L 𝔓 = c} :=
      Finite.of_equiv _ (fiberUnderEquiv K L c).symm
    have hval : (∏' 𝔓 : {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          UnramifiedIn K L (𝔓.under (𝓞 K))} // underUP K L 𝔓 = c}, F 𝔓.1.1) = G c := by
      simp only [hG]
      erw [← dZeta_local_factor_product_artin_local K L c.1 c.2.2 s hs,
        ← (fiberUnderEquiv K L c).tprod_eq
          (fun 𝔔 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} ↦ F 𝔔.1)]
      rfl
    rw [← hval]
    exact (Multipliable.of_finite).hasProd
  have hsig:HasProd G (∏' 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      UnramifiedIn K L (𝔓.under (𝓞 K))}, F 𝔓.1) :=
    ((Equiv.sigmaFiberEquiv (underUP K L)).hasProd_iff.mpr hmulU.hasProd).sigma hfibHasProd
  rw [← hsig.tprod_eq]
  simp only [hG]
  simp_rw [tprod_fintype]
  erw [Multipliable.tprod_finsetProd (s := (Finset.univ:Finset (galChar K L)))
    (f := fun χ:galChar K L ↦
      fun c : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
        (1 - (χ (frobClass K L c.1).out:ℂ) * (Ideal.absNorm c.1:ℂ) ^ (-s))⁻¹)
    (fun χ _ ↦ multipliable_artinLocalFactor K L χ hs)]
  refine Finset.prod_congr rfl fun χ _ ↦ ?_
  rw [artinD2, ← ex_artinL_eulerProduct_abelian K L χ s hs]
private theorem dZeta_unramNested_mul_ramNested
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {s:ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      (∏' 𝔓 : {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
          UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1:ℂ) ^ (-s))⁻¹) *
        ∏' 𝔓 : {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
          ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1:ℂ) ^ (-s))⁻¹ := by
  let f : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} → ℂ :=
    fun 𝔓 ↦ (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹
  let S:Set {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} :=
    {𝔓 | UnramifiedIn K L (𝔓.1.under (𝓞 K))}
  have hSU := (multipliable_prime_factor_subtype L hs
    (fun 𝔓 ↦ UnramifiedIn K L (𝔓.1.under (𝓞 K)))).hasProd
  have hSUc := (multipliable_prime_factor_subtype L hs
    (fun 𝔓 ↦ ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K)))).hasProd
  exact ((hSU.mul_compl (f := f) (s := S) hSUc).unique
    (hasProd_prime_factor L hs)).symm
private theorem tprod_unramNested_prod_artin
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] {s:ℂ} (hs : 1 < s.re) :
    (∏' 𝔓 : {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
        UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1:ℂ) ^ (-s))⁻¹)
      = ∏' χ:galChar K L, artinD2 K L χ s := by
  rw [← tprod_unram_prod_artinD K L hs]
  exact Equiv.tprod_eq (unramFlattenEquiv K L)
    (fun 𝔔 ↦ (1 - (Ideal.absNorm 𝔔.1:ℂ) ^ (-s))⁻¹)
private theorem tprod_ramNested_ram
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {s:ℂ} :
    (∏' 𝔓 : {𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
        ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1:ℂ) ^ (-s))⁻¹)
      = ∏' 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
            ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹ :=
  Equiv.tprod_eq (ramFlattenEquiv K L) fun 𝔔 ↦ (1 - (Ideal.absNorm 𝔔.1:ℂ) ^ (-s))⁻¹
theorem dZeta_prod_artinD
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] {s:ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      (∏' χ:galChar K L, artinD2 K L χ s) *
        ∏' 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
            ¬ UnramifiedIn K L (𝔓.under (𝓞 K))},
          (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-s))⁻¹ := by
  rw [dZeta_unramNested_mul_ramNested K L hs,
    tprod_unramNested_prod_artin K L hs, tprod_ramNested_ram K L]
private instance finite_ramifiedAbove
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Finite {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ ¬ UnramifiedIn K L (𝔓.under (𝓞 K))} := by
  classical
  have:Finite {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭} :=
    (fin_ramIn K L).to_subtype
  have : ∀ 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭},
      Finite (𝔭.1.primesOver (𝓞 L)) := fun 𝔭 ↦ by
    have:𝔭.1.IsPrime := 𝔭.2.1
    have:𝔭.1.IsMaximal := 𝔭.2.1.isMaximal 𝔭.2.2.1
    exact (IsDedekindDomain.primesOver_finite 𝔭.1 (𝓞 L)).to_subtype
  refine Finite.of_injective
    (fun 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ ¬ UnramifiedIn K L (𝔓.under (𝓞 K))} ↦
      (show Σ 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭},
          𝔭.1.primesOver (𝓞 L) by
        haveI := 𝔓.2.1
        exact ⟨⟨𝔓.1.under (𝓞 K), inferInstance, Ideal.under_ne_bot (A := 𝓞 K) 𝔓.2.2.1, 𝔓.2.2.2⟩,
          ⟨𝔓.1, 𝔓.2.1, Ideal.over_under (A := 𝓞 K) (P := 𝔓.1)⟩⟩))
    (fun a b hab ↦ Subtype.ext (by simpa using congrArg (fun x ↦ (x.2:Ideal (𝓞 L))) hab))
private theorem dZeta_ofReal_re
    (L:Type*) [Field L] [NumberField L] {s:ℝ} (hs : 1 < s) :
    NumberField.dedekindZeta L (s:ℂ) = ((NumberField.dedekindZeta L (s:ℂ)).re:ℂ) := by
  have hs' : (1:ℝ) < ((s:ℂ)).re := by simpa using hs
  set g:ℕ → ℝ := fun n ↦ (normMult L n:ℝ) * (n:ℝ) ^ (-s) with hg
  have key : ∀ n:ℕ,
      (normMult L n:ℂ) * (n:ℂ) ^ (-(s:ℂ)) = ((g n:ℝ):ℂ) := by
    intro n
    have hcast : ((n:ℝ) ^ (-s):ℝ) = ((n:ℂ) ^ (-(s:ℂ))) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n) (-s)]; norm_cast
    rw [hg]; push_cast [hcast]; ring
  have hval:NumberField.dedekindZeta L (s:ℂ) = ((∑' n, g n:ℝ):ℂ) := by
    rw [dZeta_tsum_normMult L hs', Complex.ofReal_tsum]
    exact tsum_congr key
  rw [hval, Complex.ofReal_re]
open Filter Topology Set in
private theorem logN_ram_factor_bounded
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [_hAb:IsMulCommutative Gal(L/K)] :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      |Real.log ‖∏' 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-(s:ℂ)))⁻¹‖| ≤
        C := by
  classical
  have:Fintype {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))} := Fintype.ofFinite _
  set R:ℝ → ℂ := fun s ↦ ∏ 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-(s:ℂ)))⁻¹ with hR
  have hbase : ∀ 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (Ideal.absNorm 𝔓.1:ℂ) ≠ 0 := fun 𝔓 ↦ by
    have hne0:Ideal.absNorm 𝔓.1 ≠ 0 := fun h ↦ 𝔓.2.2.1 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast hne0
  have hden1 : ∀ 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-(1:ℂ))) ≠ 0 :=
    fun 𝔓 ↦ by
    have h2 : 2 ≤ Ideal.absNorm 𝔓.1 := two_norm 𝔓.2.1 𝔓.2.2.1
    have hlt : ‖(Ideal.absNorm 𝔓.1:ℂ) ^ (-(1:ℂ))‖ < 1 := by
      rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by lia : 1 < Ideal.absNorm 𝔓.1))
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hcont:ContinuousAt R 1 := by
    rw [ContinuousAt, hR]
    refine tendsto_finsetProd _ fun 𝔓 _ ↦ ?_
    have hcpow:ContinuousAt (fun s:ℝ ↦ (Ideal.absNorm 𝔓.1:ℂ) ^ (-(s:ℂ))) 1 :=
      (continuousAt_const_cpow (hbase 𝔓)).comp Complex.continuous_ofReal.continuousAt.neg
    exact (continuousAt_const.sub hcpow).inv₀ (by simpa using hden1 𝔓)
  have hR1_ne:R 1 ≠ 0 :=
    hR ▸ Finset.prod_ne_zero_iff.mpr fun 𝔓 _ ↦ inv_ne_zero (by simpa using hden1 𝔓)
  have hlogcont:ContinuousAt (fun s:ℝ ↦ Real.log ‖R s‖) 1 :=
    hcont.norm.log (norm_ne_zero_iff.mpr hR1_ne)
  refine ⟨|Real.log ‖R 1‖| + 1, ?_⟩
  have hev : ∀ᶠ s:ℝ in 𝓝 (1:ℝ),
      |Real.log ‖R s‖ - Real.log ‖R 1‖| ≤ 1 := by
    filter_upwards [hlogcont (Metric.closedBall_mem_nhds (Real.log ‖R 1‖) one_pos)] with s hs
    simpa only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq] using hs
  filter_upwards [nhdsWithin_le_nhds hev] with s hs
  rw [show (∏' 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-(s:ℂ)))⁻¹) = R s
    by rw [hR]; exact tprod_fintype _]
  have htri : |Real.log ‖R s‖| ≤ |Real.log ‖R s‖ - Real.log ‖R 1‖| + |Real.log ‖R 1‖| := by
    simpa using abs_add_le (Real.log ‖R s‖ - Real.log ‖R 1‖) (Real.log ‖R 1‖)
  linarith
open Filter Topology Set in
private theorem log_dZeta_re_sub_sum_logN_artinDirichlet_bounded
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      |Real.log (NumberField.dedekindZeta L (s:ℂ)).re -
        ∑ χ:galChar K L, Real.log ‖artinD2 K L χ (s:ℂ)‖| ≤ C := by
  obtain ⟨C, hC⟩ := logN_ram_factor_bounded K L
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hCs hs1
  simp only [mem_Ioi] at hs1
  have hs' : (1:ℝ) < ((s:ℂ)).re := by simpa using hs1
  have hpos : 0 < (NumberField.dedekindZeta L (s:ℂ)).re :=
    dZeta_re_pos_one_lt L s hs1
  have hfact:NumberField.dedekindZeta L (s:ℂ) =
      (∏ χ:galChar K L, artinD2 K L χ (s:ℂ)) *
        ∏' 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
            ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-(s:ℂ)))⁻¹ := by
    rw [dZeta_prod_artinD K L hs', tprod_fintype]
  have hnorm : ‖NumberField.dedekindZeta L (s:ℂ)‖ = (NumberField.dedekindZeta L (s:ℂ)).re := by
    rw [dZeta_ofReal_re L hs1, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      Complex.ofReal_re]
  have hprodχ_ne : (∏ χ:galChar K L, artinD2 K L χ (s:ℂ)) ≠ 0 := fun h0 ↦
    hpos.ne' (by rw [hfact, h0, zero_mul, Complex.zero_re])
  have hR_ne : (∏' 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-(s:ℂ)))⁻¹) ≠ 0 :=
    fun h0 ↦ hpos.ne' (by rw [hfact, h0, mul_zero, Complex.zero_re])
  have hχ_ne : ∀ χ ∈ (Finset.univ:Finset (galChar K L)),
      ‖artinD2 K L χ (s:ℂ)‖ ≠ 0 := fun χ _ ↦
    norm_ne_zero_iff.mpr fun hχ0 ↦ hprodχ_ne (Finset.prod_eq_zero (Finset.mem_univ χ) hχ0)
  have hsplit:Real.log (NumberField.dedekindZeta L (s:ℂ)).re =
      (∑ χ:galChar K L, Real.log ‖artinD2 K L χ (s:ℂ)‖) +
        Real.log ‖∏' 𝔓 : {𝔓:Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1:ℂ) ^ (-(s:ℂ)))⁻¹‖ := by
    rw [← hnorm, hfact, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hprodχ_ne) (norm_ne_zero_iff.mpr hR_ne),
      norm_prod, Real.log_prod hχ_ne]
  rw [hsplit]
  simpa using hCs
private theorem anAt_one_anOn_finrankDomain (K:Type*) [Field K] [NumberField K]
    {Lf:ℂ → ℂ} (hLf:AnalyticOn ℂ Lf {s:ℂ | 1 - (Module.finrank ℚ K:ℝ)⁻¹ < s.re}) :
    AnalyticAt ℂ Lf 1 := by
  have hmem : (1:ℂ) ∈ {s:ℂ | 1 - (Module.finrank ℚ K:ℝ)⁻¹ < s.re} := by
    have hdpos : (0:ℝ) < (Module.finrank ℚ K:ℝ)⁻¹ := by
      have : 0 < Module.finrank ℚ K := Module.finrank_pos
      positivity
    simp only [Set.mem_ofPred_eq, Complex.one_re]; linarith
  exact hLf.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem)
open Filter Topology Set in
private theorem artinD_norm_ne_one
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2) (χ':galChar K L) (hχ':χ' ≠ 1) :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ), ‖artinD2 K L χ' (s:ℂ)‖ ≤ C := by
  obtain ⟨Lf', hLf'_an, hLf'_eq⟩ := artinL_an_extension K L m hm χ' hχ'
  have hcont:ContinuousAt Lf' 1 :=
    (anAt_one_anOn_finrankDomain K hLf'_an).continuousAt
  have hmap:Tendsto (fun s:ℝ ↦ (s:ℂ)) (𝓝[>] (1:ℝ)) (𝓝 (1:ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp nhdsWithin_le_nhds
  have hbdd : ∀ᶠ z in 𝓝 (1:ℂ), ‖Lf' z‖ ≤ ‖Lf' 1‖ + 1 := by
    filter_upwards [hcont.norm.eventually (Metric.ball_mem_nhds ‖Lf' 1‖ one_pos)] with z hz
    rw [Real.dist_eq] at hz
    linarith [(abs_lt.mp hz).2]
  refine ⟨‖Lf' 1‖ + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hmap.eventually hbdd] with s hs1 hbdd_s
  simp only [mem_Ioi] at hs1
  have heq:artinD2 K L χ' (s:ℂ) = Lf' (s:ℂ) := by
    rw [artinD2, ← hLf'_eq (s:ℂ) (by simpa using hs1)]
  rwa [heq]
open Filter Topology Set in
private theorem logN_artinD_one_le
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [_hAb:IsMulCommutative Gal(L/K)] :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      Real.log ‖artinD2 K L 1 (s:ℂ)‖ ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨C, hC⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hCs hs1
  simp only [mem_Ioi] at hs1
  have hs' : (1:ℝ) < ((s:ℂ)).re := by simpa using hs1
  have hζ := hasSum_nzIdeal_norm_cpow K hs'
  have hnorm_eq : ∀ 𝔞:NonzeroIdeal K,
      ‖(Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ))‖ = ((Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ))).re := by
    intro 𝔞
    have hpos : 0 < Ideal.absNorm 𝔞.1 :=
      Nat.pos_of_ne_zero fun h ↦ 𝔞.2 (Ideal.absNorm_eq_zero_iff.mp h)
    have hcast : (Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ)) =
        (((Ideal.absNorm 𝔞.1:ℝ) ^ (-s):ℝ):ℂ) := by
      rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]; norm_cast
    rw [hcast, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
  have hsum_norm:Summable fun 𝔞:NonzeroIdeal K ↦ ‖(Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ))‖ :=
    hζ.summable.norm
  have hsum_norm_eq : (∑' 𝔞:NonzeroIdeal K, ‖(Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ))‖)
      = (NumberField.dedekindZeta K (s:ℂ)).re := by
    rw [tsum_congr hnorm_eq, ← Complex.re_tsum hζ.summable, hζ.tsum_eq]
  have hterm : ∀ 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥},
      ‖idealChar K L 1 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ))‖ ≤
        ‖(Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ))‖ := by
    intro 𝔞
    rw [norm_mul]
    calc ‖idealChar K L 1 𝔞.1‖ * ‖(Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ))‖
        ≤ 1 * ‖(Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ))‖ := by
          gcongr; exact norm_idealChar_one K L 1 𝔞.1
      _ = ‖(Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ))‖ := one_mul _
  have hsum_term:Summable fun 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦
      ‖idealChar K L 1 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-(s:ℂ))‖ :=
    hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hL1_le : ‖artinD2 K L 1 (s:ℂ)‖ ≤ (NumberField.dedekindZeta K (s:ℂ)).re := by
    rw [artinD2]
    refine (norm_tsum_le_tsum_norm hsum_term).trans ?_
    rw [← hsum_norm_eq]
    exact Summable.tsum_le_tsum hterm hsum_term hsum_norm
  have hζ_ge1 : (1:ℝ) ≤ (NumberField.dedekindZeta K (s:ℂ)).re := by
    rw [← hsum_norm_eq]
    refine le_trans ?_ (hsum_norm.le_tsum (⟨⊤, by simp⟩ : NonzeroIdeal K) fun 𝔞 _ ↦ norm_nonneg _)
    rw [Ideal.absNorm_top, Nat.cast_one, Complex.one_cpow, norm_one]
  have hlog_le:Real.log ‖artinD2 K L 1 (s:ℂ)‖ ≤
      Real.log (NumberField.dedekindZeta K (s:ℂ)).re := by
    rcases eq_or_lt_of_le (norm_nonneg (artinD2 K L 1 (s:ℂ))) with h0 | h0
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg hζ_ge1
    · exact Real.log_le_log h0 hL1_le
  exact hlog_le.trans (by linarith [abs_le.mp hCs])
open Classical in
private theorem sum_ite_pole_z_cancel
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] {χ:galChar K L} (hχ:χ ≠ 1) (a:ℝ) :
    ∑ χ':galChar K L, (if χ' = 1 then a else if χ' = χ then -a else 0) = 0 := by
  have hsplit : ∀ χ':galChar K L,
      (if χ' = 1 then a else if χ' = χ then -a else 0) =
        (if χ' = 1 then a else 0) + (if χ' = χ then -a else 0) := fun χ' ↦ by
    by_cases h1:χ' = 1
    · rw [if_pos h1, if_pos h1, if_neg (h1 ▸ Ne.symm hχ), add_zero]
    · rw [if_neg h1, if_neg h1]; by_cases hc:χ' = χ <;> simp [hc]
  rw [Finset.sum_congr rfl fun χ' _ ↦ hsplit χ', Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (1:galChar K L), Finset.sum_ite_eq' Finset.univ χ]
  simp
open Classical Filter Topology Set in
private theorem logN_artinD_pole_z_ite
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2) {χ:galChar K L} {Cχ:ℝ}
    (hCχ : ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      Real.log ‖artinD2 K L χ (s:ℂ)‖ ≤ -Real.log (1 / (s - 1)) + Cχ)
    (χ':galChar K L) :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      Real.log ‖artinD2 K L χ' (s:ℂ)‖ ≤
        (if χ' = 1 then Real.log (1 / (s - 1)) else
          if χ' = χ then -Real.log (1 / (s - 1)) else 0) + C := by
  by_cases h1:χ' = 1
  · subst h1
    obtain ⟨C1, hC1⟩ := logN_artinD_one_le K L
    exact ⟨C1, by filter_upwards [hC1] with s hs; rwa [if_pos rfl]⟩
  · by_cases hc:χ' = χ
    · subst hc
      exact ⟨Cχ, by filter_upwards [hCχ] with s hs; rwa [if_neg h1, if_pos rfl]⟩
    · obtain ⟨C, hC⟩ := artinD_norm_ne_one K L m hm χ' h1
      refine ⟨Real.log (max C 1), ?_⟩
      filter_upwards [hC] with s hs
      simp only [if_neg h1, if_neg hc, zero_add]
      have hmax1 : (1:ℝ) ≤ max C 1 := le_max_right _ _
      rcases le_total ‖artinD2 K L χ' (s:ℂ)‖ 0 with h0 | h0
      · have hz : ‖artinD2 K L χ' (s:ℂ)‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [hz, Real.log_zero]
        exact Real.log_nonneg hmax1
      · rcases eq_or_lt_of_le h0 with h0' | h0'
        · rw [← h0', Real.log_zero]; exact Real.log_nonneg hmax1
        · exact Real.log_le_log h0' (le_trans hs (le_max_left _ _))
private theorem artinD_ne_z_one_lt
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] (χ:galChar K L) {s:ℝ}
    (hs : 1 < s):artinD2 K L χ (s:ℂ) ≠ 0 := fun hzero ↦ by
  have hpos : 0 < (NumberField.dedekindZeta L (s:ℂ)).re := dZeta_re_pos_one_lt L s hs
  have hs' : (1:ℝ) < ((s:ℂ)).re := by simpa using hs
  rw [show NumberField.dedekindZeta L (s:ℂ) = 0 by
    rw [dZeta_prod_artinD K L hs', tprod_fintype,
      Finset.prod_eq_zero (Finset.mem_univ χ) hzero, zero_mul], Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos
open Classical Filter Topology Set in
private theorem false_eventually_logN_pole_z_ite
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] {χ:galChar K L} (hχ:χ ≠ 1)
    {C:galChar K L → ℝ} (hC : ∀ χ':galChar K L, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      Real.log ‖artinD2 K L χ' (s:ℂ)‖ ≤
        (if χ' = 1 then Real.log (1 / (s - 1)) else
          if χ' = χ then -Real.log (1 / (s - 1)) else 0) + C χ'):False := by
  obtain ⟨CR, hCR⟩ := log_dZeta_re_sub_sum_logN_artinDirichlet_bounded K L
  have hbound : ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      Real.log (NumberField.dedekindZeta L (s:ℂ)).re ≤ (∑ χ', C χ') + CR := by
    filter_upwards [Filter.eventually_all.2 hC, hCR] with s hs_all hCRs
    have hsumle : ∑ χ':galChar K L, Real.log ‖artinD2 K L χ' (s:ℂ)‖
        ≤ ∑ χ', C χ' := by
      calc ∑ χ':galChar K L, Real.log ‖artinD2 K L χ' (s:ℂ)‖
          ≤ ∑ χ':galChar K L,
              ((if χ' = 1 then Real.log (1 / (s - 1)) else
                if χ' = χ then -Real.log (1 / (s - 1)) else 0) + C χ') :=
            Finset.sum_le_sum fun χ' _ ↦ hs_all χ'
        _ = ∑ χ':galChar K L, C χ' := by
            rw [Finset.sum_add_distrib, sum_ite_pole_z_cancel K L hχ (Real.log (1 / (s - 1))),
              zero_add]
    have := abs_le.mp hCRs
    linarith [this.1, this.2]
  obtain ⟨s, hge, hle⟩ :=
    (((logDedekindZeta_re_lim_top L).eventually_ge_atTop ((∑ χ', C χ') + CR + 1)).and
      hbound).exists
  linarith
open Filter Topology Set in
theorem artinL_one_ne_z
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb:IsMulCommutative Gal(L/K)] (m:ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2) (χ:galChar K L) (_hχ:χ ≠ 1) :
    ∀ Lf:ℂ → ℂ,
      AnalyticOn ℂ Lf {s:ℂ | 1 - (Module.finrank ℚ K:ℝ)⁻¹ < s.re} →
      (∀ s:ℂ, 1 < s.re →
        Lf s = ∑' 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥},
          idealChar K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s)) →
      Lf 1 ≠ 0 := by
  classical
  intro Lf hLf_an hLf_eq hLf0
  have hLf_eq' : ∀ s:ℂ, 1 < s.re → Lf s = artinD2 K L χ s :=
    fun s hs ↦ by rw [hLf_eq s hs, artinD2]
  have hLf_at:AnalyticAt ℂ Lf 1 := anAt_one_anOn_finrankDomain K hLf_an
  have hmap:Tendsto (fun s:ℝ ↦ (s:ℂ)) (𝓝[>] (1:ℝ)) (𝓝 (1:ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp nhdsWithin_le_nhds
  have hLf_ne : ¬ ∀ᶠ z in 𝓝 (1:ℂ), Lf z = 0 := by
    intro hloc
    obtain ⟨s, hs0, hs1⟩ : ∃ s:ℝ, Lf (s:ℂ) = 0 ∧ 1 < s :=
      ((hmap.eventually hloc).and self_mem_nhdsWithin).exists
    exact artinD_ne_z_one_lt K L χ hs1
      (by rw [← hLf_eq' _ (by simpa using hs1), hs0])
  obtain ⟨Cχ, hCχ⟩ := an_logN_apply_z hLf_at hLf0 hLf_ne
  have hCχ' : ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      Real.log ‖artinD2 K L χ (s:ℂ)‖ ≤ -Real.log (1 / (s - 1)) + Cχ := by
    filter_upwards [hCχ, self_mem_nhdsWithin] with s hs hs1
    simp only [mem_Ioi] at hs1
    rwa [← hLf_eq' (s:ℂ) (by simpa using hs1)]
  choose C hC using logN_artinD_pole_z_ite K L m hm hCχ'
  exact false_eventually_logN_pole_z_ite K L _hχ hC
end Chebotarev
end

-- Cyclotomic
noncomputable section
open NumberField Filter Topology
namespace Chebotarev
variable (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]
omit [NumberField K] [NumberField L] in
private theorem unramPrime_toPrimeNeBot_injective :
    Function.Injective (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (⟨𝔭.1, ⟨𝔭.2.1, 𝔭.2.2⟩, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩ :
        {𝔭:Ideal (𝓞 K) // 𝔭 ∈ {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})) :=
  fun _ _ hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
open scoped Classical in
private theorem sum_galChar_ct_or_z
    (G:Type*) [Group G] [IsMulCommutative G] [Finite G] [Fintype (G →* ℂˣ)] (g:G) :
    (∑ χ:G →* ℂˣ, (χ g:ℂ)) = if g = 1 then (Nat.card G:ℂ) else 0 := by
  let:CommGroup G := { mul_comm := mul_comm' }
  have:NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have:HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := inferInstance
  split_ifs with hg
  · subst hg
    simpa only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card]
      using congrArg Nat.cast (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ)
  · exact sum_char_apply_z_ne_one hg
open scoped Classical in
private theorem sum_galChar_mul_inv_eq
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] [Fintype (galChar K L)] (σ τ:Gal(L/K)) :
    (∑ χ:galChar K L, (χ σ:ℂ) * ((χ τ:ℂ))⁻¹)
      = if σ * τ⁻¹ = 1 then (Nat.card Gal(L/K):ℂ) else 0 := by
  rw [← sum_galChar_ct_or_z Gal(L/K) (σ * τ⁻¹)]
  exact Finset.sum_congr rfl fun χ _ ↦ by
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
theorem char_orthogonality_cyclotomic_eq
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galChar K L)] (σ:Gal(L/K)) (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime]
    (_hunr:UnramifiedIn K L 𝔭) (_h:frobClass K L 𝔭 = ConjClasses.mk σ) :
    (∑ χ:galChar K L,
        (χ σ:ℂ) * ((χ (frobClass K L 𝔭).out:ℂ))⁻¹)
      = (Nat.card Gal(L/K):ℂ) := by
  have:IsMulCommutative Gal(L/K) := IsCyclotomicExtension.isMulCommutative (S := {m}) K L
  set τ := (frobClass K L 𝔭).out
  have hmk:ConjClasses.mk τ = frobClass K L 𝔭 := Quotient.out_eq _
  have heq:σ * τ⁻¹ = 1 := by
    obtain ⟨c, hc⟩ : IsConj τ σ :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (hmk.trans _h)
    rw [SemiconjBy, mul_comm' (c:Gal(L/K))] at hc
    rw [mul_right_cancel hc, mul_inv_cancel]
  rw [sum_galChar_mul_inv_eq K L σ τ, if_pos heq]
theorem char_orthogonality_cyclotomic_ne
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galChar K L)] (σ:Gal(L/K)) (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime]
    (_hunr:UnramifiedIn K L 𝔭) (_h:frobClass K L 𝔭 ≠ ConjClasses.mk σ) :
    (∑ χ:galChar K L,
        (χ σ:ℂ) * ((χ (frobClass K L 𝔭).out:ℂ))⁻¹) = 0 := by
  have:IsMulCommutative Gal(L/K) := IsCyclotomicExtension.isMulCommutative (S := {m}) K L
  set τ := (frobClass K L 𝔭).out
  have hmk:ConjClasses.mk τ = frobClass K L 𝔭 := Quotient.out_eq _
  have hne:σ * τ⁻¹ ≠ 1 := fun hσ ↦
    _h <| hmk.symm.trans (congrArg ConjClasses.mk (mul_inv_eq_one.mp hσ)).symm
  rw [sum_galChar_mul_inv_eq K L σ τ, if_neg hne]
private theorem differentiableAt_logSum_two_le
    {ι:Type*} (N:ι → ℕ) (c:ι → ℂ) (s₀:ℝ) (hs₀ : 1 < s₀)
    (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1)
    (hsummr : ∀ r:ℝ, 1 < r → Summable (fun i ↦ (N i:ℝ) ^ (-r))) :
    DifferentiableAt ℝ
      (fun s:ℝ ↦ ∑' i, -Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ)))) s₀ := by
  set ε:ℝ := (s₀ - 1) / 2 with hε
  set t:Set ℝ := Set.Ioi (1 + ε) with ht
  have htopen:IsOpen t := isOpen_Ioi
  have htconn:IsPreconnected t := (convex_Ioi _).isPreconnected
  have hs₀t:s₀ ∈ t := by rw [ht]; simp only [Set.mem_Ioi]; rw [hε]; linarith
  set g:ι → ℝ → ℂ := fun i s ↦ -Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ))) with hg
  set g':ι → ℝ → ℂ := fun i s ↦
    -((-(c i * ((N i:ℂ) ^ (-(s:ℂ)) * Complex.log (N i:ℂ) * (-1)))) /
        (1 - c i * (N i:ℂ) ^ (-(s:ℂ)))) with hg'
  set u:ι → ℝ := fun i ↦ 2 * Real.log (N i) * (N i:ℝ) ^ (-(1 + ε)) with hu
  have hNRpos : ∀ i, (0:ℝ) < N i := fun i ↦ by have := hN i; positivity
  have hN1 : ∀ i, (1:ℝ) ≤ N i := fun i ↦ by have := hN i; exact_mod_cast Nat.one_le_of_lt this
  have hlog0 : ∀ i, 0 ≤ Real.log (N i) := fun i ↦ Real.log_nonneg (hN1 i)
  have hwn : ∀ i, ∀ s:ℝ, ‖c i * (N i:ℂ) ^ (-(s:ℂ))‖ = (N i:ℝ) ^ (-s) := fun i s ↦ by
    rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN i; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hN2s : ∀ i, ∀ s:ℝ, 1 ≤ s → (2:ℝ) ≤ (N i:ℝ) ^ s := fun i s hs ↦ by
    have h2N : (2:ℝ) ≤ N i := by have := hN i; exact_mod_cast this
    exact h2N.trans (Real.self_le_rpow_of_one_le (by linarith) hs)
  have hwle : ∀ i, ∀ s ∈ t, ‖c i * (N i:ℂ) ^ (-(s:ℂ))‖ ≤ 1 / 2 := by
    intro i s hst
    simp only [ht, Set.mem_Ioi] at hst
    rw [hwn, Real.rpow_neg (hNRpos i).le,
      inv_le_comm₀ (Real.rpow_pos_of_pos (hNRpos i) _) (by norm_num)]
    linarith [hN2s i s (by linarith)]
  have hslit : ∀ i, ∀ s ∈ t, (1 - c i * (N i:ℂ) ^ (-(s:ℂ))) ∈ Complex.slitPlane := by
    intro i s hst
    have hlt : ‖c i * (N i:ℂ) ^ (-(s:ℂ))‖ < 1 := lt_of_le_of_lt (hwle i s hst) (by norm_num)
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one
      (z := -(c i * (N i:ℂ) ^ (-(s:ℂ)))) (by simpa using hlt)
  have husum:Summable u := by
    have hδpos : 0 < ε / 2 := by linarith
    have hr'1 : 1 < (1 + ε) - ε / 2 := by linarith
    refine Summable.of_nonneg_of_le ?_ ?_ ((hsummr ((1 + ε) - ε / 2) hr'1).mul_left (2 / (ε / 2)))
    · intro i; rw [hu]; have := hlog0 i; positivity
    · intro i
      rw [hu]
      set n:ℝ := (N i:ℝ)
      have hlog:Real.log n ≤ n ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div (hNRpos i).le hδpos
      calc 2 * Real.log n * n ^ (-(1 + ε)) ≤ 2 * (n ^ (ε / 2) / (ε / 2)) * n ^ (-(1 + ε)) := by
            gcongr
        _ = (2 / (ε / 2)) * n ^ (-((1 + ε) - ε / 2)) := by
              rw [show -((1 + ε) - ε / 2) = (ε / 2) + (-(1 + ε)) by ring, Real.rpow_add (hNRpos i)]
              field_simp
              ring
  have hderiv : ∀ i, ∀ s ∈ t, HasDerivAt (g i) (g' i s) s := by
    intro i s hst
    have hN0 : (N i:ℂ) ≠ 0 := by exact_mod_cast (by have := hN i; lia:N i ≠ 0)
    have hpow:HasDerivAt (fun z:ℂ ↦ (N i:ℂ) ^ (-z))
        ((N i:ℂ) ^ (-(s:ℂ)) * Complex.log (N i:ℂ) * (-1)) (s:ℂ) := by
      have houter:HasDerivAt (fun z:ℂ ↦ (N i:ℂ) ^ z)
          ((N i:ℂ) ^ (-(s:ℂ)) * Complex.log (N i:ℂ)) (-(s:ℂ)) :=
        (Complex.hasStrictDerivAt_const_cpow (Or.inl hN0)).hasDerivAt
      exact houter.comp (s:ℂ) (hasDerivAt_neg' (s:ℂ))
    have hin:HasDerivAt (fun z:ℂ ↦ 1 - c i * (N i:ℂ) ^ (-z))
        (-(c i * ((N i:ℂ) ^ (-(s:ℂ)) * Complex.log (N i:ℂ) * (-1)))) (s:ℂ) := by
      simpa using (hpow.const_mul (c i)).const_sub 1
    have hlog:HasDerivAt (fun z:ℂ ↦ Complex.log (1 - c i * (N i:ℂ) ^ (-z)))
        ((-(c i * ((N i:ℂ) ^ (-(s:ℂ)) * Complex.log (N i:ℂ) * (-1)))) /
          (1 - c i * (N i:ℂ) ^ (-(s:ℂ)))) (s:ℂ) := hin.clog (by simpa using hslit i s hst)
    exact (hlog.neg).comp_ofReal
  have hbound : ∀ i, ∀ s ∈ t, ‖g' i s‖ ≤ u i := by
    intro i s hst
    simp only [ht, Set.mem_Ioi] at hst
    set w:ℂ := c i * (N i:ℂ) ^ (-(s:ℂ)) with hw
    have hwlei : ‖w‖ ≤ 1 / 2 := hwle i s (by simp [ht, hst])
    have hden : (1:ℝ) / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1:ℂ) w; rw [norm_one] at this; linarith
    have hdenpos : 0 < ‖1 - w‖ := by linarith
    have hnum : ‖(-(c i * ((N i:ℂ) ^ (-(s:ℂ)) * Complex.log (N i:ℂ) * (-1))))‖
        = (N i:ℝ) ^ (-s) * Real.log (N i) := by
      rw [show c i * ((N i:ℂ) ^ (-(s:ℂ)) * Complex.log (N i:ℂ) * (-1))
          = -(c i * (N i:ℂ) ^ (-(s:ℂ))) * Complex.log (N i:ℂ) by ring]
      rw [norm_neg, norm_mul, norm_neg, ← hw, hwn,
        show Complex.log (N i:ℂ) = ((Real.log (N i):ℝ):ℂ) by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (hNRpos i).le],
        Complex.norm_real, Real.norm_of_nonneg (hlog0 i)]
    rw [hg', norm_neg, norm_div, hnum, hu, div_le_iff₀ hdenpos]
    have hrns : 0 ≤ (N i:ℝ) ^ (-s) := Real.rpow_nonneg (hNRpos i).le _
    have hmono : (N i:ℝ) ^ (-s) ≤ (N i:ℝ) ^ (-(1 + ε)) := by
      apply Real.rpow_le_rpow_of_exponent_le (hN1 i); linarith
    have hrn1 : 0 ≤ (N i:ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg (hNRpos i).le _
    nlinarith [hden, hlog0 i, hrns, hmono, mul_nonneg hrns (hlog0 i), mul_nonneg hrn1 (hlog0 i)]
  have hg0:Summable fun i ↦ g i s₀ := by
    have hbase:Summable (fun i ↦ (N i:ℝ) ^ (-s₀)) := hsummr s₀ hs₀
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) (fun i ↦ ?_) (hbase.mul_left 2)
    set w:ℂ := c i * (N i:ℂ) ^ (-(s₀:ℂ)) with hw
    have hwlei : ‖w‖ ≤ 1 / 2 := hwle i s₀ hs₀t
    have hkey : ‖Complex.log (1 - w)‖ ≤ 3 / 2 * ‖w‖ := by
      simpa [sub_eq_add_neg] using
        Complex.norm_log_one_add_half_le_self (z := -w) (by simpa using hwlei)
    rw [hg, norm_neg]
    calc ‖Complex.log (1 - w)‖ ≤ 3 / 2 * ‖w‖ := hkey
      _ ≤ 2 * ‖w‖ := by nlinarith [norm_nonneg w]
      _ = 2 * (N i:ℝ) ^ (-s₀) := by rw [hwn i s₀]
  exact (hasDerivAt_tsum_of_isPreconnected husum htopen htconn hderiv hbound hs₀t hg0
    hs₀t).differentiableAt
private theorem cexp_logSum_tprod
    {ι:Type*} (w:ι → ℂ) (hsumw:Summable w) (hslit : ∀ i, (1 - w i) ∈ Complex.slitPlane) :
    Complex.exp (∑' i, -Complex.log (1 - w i)) = ∏' i, (1 - w i)⁻¹ := by
  set f:ι → ℂ := fun i ↦ (1 - w i)⁻¹ with hf
  have hfn : ∀ i, f i ≠ 0 := fun i ↦ inv_ne_zero (Complex.slitPlane_ne_zero (hslit i))
  have hlogf : ∀ i, Complex.log (f i) = -Complex.log (1 - w i) := fun i ↦ by
    rw [hf, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (hslit i))]
  have hsumlog:Summable (fun i ↦ Complex.log (f i)) :=
    (hsumw.clog_one_sub.neg).congr fun i ↦ (hlogf i).symm
  simp_rw [← hlogf]
  exact Complex.cexp_tsum_eq_tprod hfn hsumlog
private theorem hasDerivAt_logSum_logDeriv
    (G:ℝ → ℂ) (G':ℂ) (s₀:ℝ) (hs₀ : 1 < s₀) (Lf:ℂ → ℂ) (hG:HasDerivAt G G' s₀)
    (hLfdiff:DifferentiableAt ℂ Lf (s₀:ℂ))
    (heq : ∀ s:ℝ, 1 < s → Complex.exp (G s) = Lf (s:ℂ)) (hLf0:Lf (s₀:ℂ) ≠ 0) :
    G' = deriv Lf (s₀:ℂ) / Lf (s₀:ℂ) := by
  have hexpG:HasDerivAt (fun s:ℝ ↦ Complex.exp (G s)) (G' * Complex.exp (G s₀)) s₀ := by
    simpa [mul_comm] using hG.cexp
  have hLfreal:HasDerivAt (fun s:ℝ ↦ Lf (s:ℂ)) (deriv Lf (s₀:ℂ)) s₀ :=
    (hLfdiff.hasDerivAt).comp_ofReal
  have hev : (fun s:ℝ ↦ Complex.exp (G s)) =ᶠ[𝓝 s₀] (fun s:ℝ ↦ Lf (s:ℂ)) := by
    filter_upwards [Ioi_mem_nhds hs₀] with s hs using heq s hs
  have hdereq:G' * Complex.exp (G s₀) = deriv Lf (s₀:ℂ) :=
    hexpG.unique (hLfreal.congr_of_eventuallyEq hev)
  rw [heq s₀ hs₀] at hdereq
  field_simp at hdereq ⊢
  linear_combination hdereq
private theorem norm_bounded_nhdsGT_deriv_continuousOn
    (G:ℝ → ℂ) (F:ℝ → ℂ) (hGderiv : ∀ s:ℝ, 1 < s → HasDerivAt G (F s) s)
    (hFcont:ContinuousOn F (Set.Icc 1 2)) :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ), ‖G s‖ ≤ C := by
  obtain ⟨M, hM⟩ : ∃ M:ℝ, ∀ s ∈ Set.Icc (1:ℝ) 2, ‖F s‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hFcont
  refine ⟨‖G 2‖ + M, ?_⟩
  have h2 : ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ), s < 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, h2] with s hs1 hs2
  simp only [Set.mem_Ioi] at hs1
  have hsub:Set.Icc s 2 ⊆ Set.Icc (1:ℝ) 2 := Set.Icc_subset_Icc hs1.le le_rfl
  have hdiff : ∀ x ∈ Set.Icc s 2, DifferentiableAt ℝ G x := fun x hx ↦
    (hGderiv x (lt_of_lt_of_le hs1 hx.1)).differentiableAt
  have hbnd : ∀ x ∈ Set.Icc s 2, ‖deriv G x‖ ≤ M := fun x hx ↦ by
    rw [(hGderiv x (lt_of_lt_of_le hs1 hx.1)).deriv]; exact hM x (hsub hx)
  have hmvt : ‖G s - G 2‖ ≤ M * ‖s - 2‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbnd (convex_Icc s 2)
      (Set.right_mem_Icc.mpr hs2.le) (Set.left_mem_Icc.mpr hs2.le)
  have hsm : ‖s - 2‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (by norm_num))
  calc ‖G s‖ ≤ ‖G s - G 2‖ + ‖G 2‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖G 2‖ + M := by nlinarith [hsm]
private noncomputable def twistedPrimeSum
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) (s:ℝ):ℂ :=
  ∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
    (χ (frobClass K L 𝔭.1).out:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ))
private theorem summ_twistedPrimeSum
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ:galChar K L) {s:ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (χ (frobClass K L 𝔭.1).out:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ))) := by
  have hs0:Summable (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (Ideal.absNorm 𝔭.1:ℝ) ^ (-s)) :=
    ((summ_prime_norm_rpow _ hs).comp_injective
      (unramPrime_toPrimeNeBot_injective K L)).congr fun 𝔭 ↦ rfl
  have hnorm1 : ∀ c:ConjClasses Gal(L/K), ‖(χ c.out:ℂ)‖ = 1 := fun c ↦
    (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite c.out)).norm_eq_one
  have hnormterm : ∀ 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      ‖(χ (frobClass K L 𝔭.1).out:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ))‖ =
        (Ideal.absNorm 𝔭.1:ℝ) ^ (-s) := fun 𝔭 ↦ by
    have hpos : 0 < Ideal.absNorm 𝔭.1 := by
      have hne:Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦
        UnramifiedIn.ne_bot K L 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
      lia
    rw [norm_mul, hnorm1, one_mul, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re,
      Complex.ofReal_re]
  exact Summable.of_norm (hs0.congr fun 𝔭 ↦ (hnormterm 𝔭).symm)
private theorem two_norm_prime2
    (K:Type*) [Field K] [NumberField K] (𝔭:Ideal (𝓞 K)) (hp:𝔭.IsPrime) (hne:𝔭 ≠ ⊥) :
    2 ≤ Ideal.absNorm 𝔭 := by
  have hne0:Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ hne (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1:Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  lia
private theorem norm_logSumTerm_sub_self_aux
    {ι:Type*} (N:ι → ℕ) (c:ι → ℂ) (s:ℝ) (hs : 1 < s)
    (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1) (i:ι) :
    ‖-Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ))) - c i * (N i:ℂ) ^ (-(s:ℂ))‖
      ≤ (N i:ℝ) ^ (-(2:ℝ)) := by
  have hNRpos : (0:ℝ) < N i := by have := hN i; positivity
  have hwn : ‖c i * (N i:ℂ) ^ (-(s:ℂ))‖ = (N i:ℝ) ^ (-s) := by
    rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN i; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hslit : (1 - c i * (N i:ℂ) ^ (-(s:ℂ))) ∈ Complex.slitPlane := by
    have h1N : (1:ℝ) < N i := by have := hN i; exact_mod_cast (by lia : 1 < N i)
    have hlt : ‖c i * (N i:ℂ) ^ (-(s:ℂ))‖ < 1 := by
      rw [hwn]; exact Real.rpow_lt_one_of_one_lt_of_neg h1N (by linarith)
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one
      (z := -(c i * (N i:ℂ) ^ (-(s:ℂ)))) (by simpa using hlt)
  set w:ℂ := c i * (N i:ℂ) ^ (-(s:ℂ)) with hw
  have h2N : (2:ℝ) ≤ N i := by have := hN i; exact_mod_cast this
  have hwle : ‖w‖ ≤ 1 / 2 := by
    rw [hw, hwn]
    have hNs : (2:ℝ) ≤ (N i:ℝ) ^ s :=
      le_trans h2N ((Real.rpow_one (N i:ℝ)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le))
    rw [Real.rpow_neg hNRpos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hNRpos _) (by norm_num)]
    linarith
  have hlt : ‖w‖ < 1 := by linarith
  have hkey := Complex.norm_log_one_sub_inv_sub_self_le hlt
  rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)] at hkey
  have h1 : (1 - ‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hsq : ‖-Complex.log (1 - w) - w‖ ≤ ‖w‖ ^ 2 := by
    refine hkey.trans ?_; nlinarith [sq_nonneg ‖w‖, h1, norm_nonneg w]
  have hwsq : ‖w‖ ^ 2 = (N i:ℝ) ^ (-(2 * s)) := by
    rw [hw, hwn, ← Real.rpow_natCast ((N i:ℝ) ^ (-s)) 2, ← Real.rpow_mul hNRpos.le]
    ring_nf
  exact hsq.trans (hwsq.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
private theorem norm_logSum_bounded_nhdsGT_aux
    {ι:Type*} (N:ι → ℕ) (c:ι → ℂ) (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1)
    (hsummr : ∀ r:ℝ, 1 < r → Summable (fun i ↦ (N i:ℝ) ^ (-r)))
    (Lf:ℂ → ℂ) (D:Set ℂ) (hDopen:IsOpen D) (hmemD : ∀ s:ℝ, 1 ≤ s → (s:ℂ) ∈ D)
    (hLf_an:AnalyticOn ℂ Lf D) (hLf0:Lf 1 ≠ 0)
    (hexpeq : ∀ s:ℝ, 1 < s →
      Complex.exp (∑' i, -Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ)))) = Lf (s:ℂ)) :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      ‖∑' i, -Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ)))‖ ≤ C := by
  set G:ℝ → ℂ := fun s ↦ ∑' i, -Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ))) with hGdef
  have hLf_ne : ∀ s:ℝ, 1 ≤ s → Lf (s:ℂ) ≠ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs with hs1 | hs1
    · rw [← hs1]; simpa using hLf0
    · rw [← hexpeq s hs1]; exact Complex.exp_ne_zero _
  have hanNhd:AnalyticOnNhd ℂ Lf D := (hDopen.analyticOn_iff_analyticOnNhd).mp hLf_an
  have hLfdiff : ∀ s:ℝ, 1 ≤ s → DifferentiableAt ℂ Lf (s:ℂ) := fun s hs ↦
    (hanNhd (s:ℂ) (hmemD s hs)).differentiableAt
  set F:ℝ → ℂ := fun s ↦ deriv Lf (s:ℂ) / Lf (s:ℂ) with hF
  have hFcont:ContinuousOn F (Set.Icc 1 2) := by
    have hLfca : ∀ s:ℝ, 1 ≤ s → ContinuousAt (fun s:ℝ ↦ Lf (s:ℂ)) s := fun s hs ↦
      ((hanNhd (s:ℂ) (hmemD s hs)).continuousAt).comp Complex.continuous_ofReal.continuousAt
    have hdLfca : ∀ s:ℝ, 1 ≤ s → ContinuousAt (fun s:ℝ ↦ deriv Lf (s:ℂ)) s := fun s hs ↦
      (((hanNhd (s:ℂ) (hmemD s hs)).deriv).continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    refine ContinuousOn.div ?_ ?_ (fun s hs ↦ hLf_ne s hs.1)
    · exact fun s hs ↦ (hdLfca s hs.1).continuousWithinAt
    · exact fun s hs ↦ (hLfca s hs.1).continuousWithinAt
  have hGderiv : ∀ s:ℝ, 1 < s → HasDerivAt G (F s) s := by
    intro s hs
    have hGdiff:DifferentiableAt ℝ G s :=
      differentiableAt_logSum_two_le N c s hs hN hc hsummr
    have hval:deriv G s = F s :=
      hasDerivAt_logSum_logDeriv G (deriv G s) s hs Lf hGdiff.hasDerivAt
        (hLfdiff s hs.le) hexpeq (hLf_ne s hs.le)
    rw [hF] at hval ⊢
    rw [← hval]
    exact hGdiff.hasDerivAt
  exact norm_bounded_nhdsGT_deriv_continuousOn G F hGderiv hFcont
private theorem norm_tsumLinear_bounded_logSum_bounded_aux
    {ι:Type*} (N:ι → ℕ) (c:ι → ℂ) (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1)
    (hsummr : ∀ r:ℝ, 1 < r → Summable (fun i ↦ (N i:ℝ) ^ (-r)))
    (hGbdd : ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      ‖∑' i, -Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ)))‖ ≤ C) :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ), ‖∑' i, c i * (N i:ℂ) ^ (-(s:ℂ))‖ ≤ C := by
  obtain ⟨Cg, hCg⟩ := hGbdd
  have hsumN2:Summable (fun i ↦ (N i:ℝ) ^ (-(2:ℝ))) := hsummr 2 one_lt_two
  have hwn : ∀ i, ∀ s:ℝ, ‖c i * (N i:ℂ) ^ (-(s:ℂ))‖ = (N i:ℝ) ^ (-s) := fun i s ↦ by
    rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN i; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hsumlin : ∀ s:ℝ, 1 < s → Summable (fun i ↦ c i * (N i:ℂ) ^ (-(s:ℂ))) := fun s hs ↦
    Summable.of_norm ((hsummr s hs).congr fun i ↦ (hwn i s).symm)
  have hsumtail : ∀ s:ℝ, 1 < s →
      Summable (fun i ↦ -Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ)))
        - c i * (N i:ℂ) ^ (-(s:ℂ))) := fun s hs ↦
    Summable.of_norm (Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _)
      (fun i ↦ norm_logSumTerm_sub_self_aux N c s hs hN hc i) hsumN2)
  refine ⟨Cg + ∑' i, (N i:ℝ) ^ (-(2:ℝ)), ?_⟩
  filter_upwards [hCg, self_mem_nhdsWithin] with s hCgs hs1
  simp only [Set.mem_Ioi] at hs1
  have hsumG:Summable (fun i ↦ -Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ)))) := by
    simpa using (hsumtail s hs1).add (hsumlin s hs1)
  have hPsub : (∑' i, c i * (N i:ℂ) ^ (-(s:ℂ)))
      = (∑' i, -Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ))))
        - ∑' i, (-Complex.log (1 - c i * (N i:ℂ) ^ (-(s:ℂ)))
          - c i * (N i:ℂ) ^ (-(s:ℂ))) := by
    rw [← hsumG.tsum_sub ((hsumG.sub (hsumlin s hs1)).congr fun i ↦ rfl)]
    exact tsum_congr fun i ↦ by ring
  rw [hPsub]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  exact (norm_tsum_le_tsum_norm (hsumtail s hs1).norm).trans
    (((hsumtail s hs1).norm.tsum_le_tsum
      (fun i ↦ norm_logSumTerm_sub_self_aux N c s hs1 hN hc i) hsumN2))
private theorem artinL_prime_sum_bounded_an_extension
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [hAb:IsMulCommutative Gal(L/K)] (χ:galChar K L)
    (_hχ:χ ≠ 1) (Lf:ℂ → ℂ)
    (hLf_an:AnalyticOn ℂ Lf {s:ℂ | 1 - (Module.finrank ℚ K:ℝ)⁻¹ < s.re})
    (hLf_eq : ∀ s:ℂ, 1 < s.re →
      Lf s = ∑' 𝔞 : {𝔞:Ideal (𝓞 K) // 𝔞 ≠ ⊥},
        idealChar K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s))
    (hLf0:Lf 1 ≠ 0) :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      ‖∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (χ (frobClass K L 𝔭.1).out:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ))‖ ≤ C := by
  classical
  set ι := {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}
  set N:ι → ℕ := fun 𝔭 ↦ Ideal.absNorm 𝔭.1
  set c:ι → ℂ := fun 𝔭 ↦ (χ (frobClass K L 𝔭.1).out:ℂ) with hc
  set G:ℝ → ℂ := fun s ↦ ∑' 𝔭:ι, -Complex.log (1 - c 𝔭 * (N 𝔭:ℂ) ^ (-(s:ℂ))) with hGdef
  have hc1 : ∀ 𝔭:ι, ‖c 𝔭‖ = 1 := fun 𝔭 ↦
    (((Units.coeHom ℂ).comp χ).isOfFinOrder
      (isOfFinOrder_of_finite (frobClass K L 𝔭.1).out)).norm_eq_one
  have hN2 : ∀ 𝔭:ι, 2 ≤ N 𝔭 := fun 𝔭 ↦
    two_norm_prime2 K 𝔭.1 𝔭.2.1 (UnramifiedIn.ne_bot K L 𝔭.2.2)
  have hsummr : ∀ r:ℝ, 1 < r → Summable (fun 𝔭:ι ↦ (N 𝔭:ℝ) ^ (-r)) := fun r hr ↦
    ((summ_prime_norm_rpow _ hr).comp_injective
      (unramPrime_toPrimeNeBot_injective K L)).congr fun 𝔭 ↦ rfl
  have hwn : ∀ 𝔭:ι, ∀ s:ℝ, ‖c 𝔭 * (N 𝔭:ℂ) ^ (-(s:ℂ))‖ = (N 𝔭:ℝ) ^ (-s) := by
    intro 𝔭 s
    rw [norm_mul, hc1, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN2 𝔭; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hslit : ∀ 𝔭:ι, ∀ s:ℝ, 1 < s →
      (1 - c 𝔭 * (N 𝔭:ℂ) ^ (-(s:ℂ))) ∈ Complex.slitPlane := by
    intro 𝔭 s hs
    have h1N : (1:ℝ) < N 𝔭 := by have := hN2 𝔭; exact_mod_cast (by lia : 1 < N 𝔭)
    have hlt : ‖c 𝔭 * (N 𝔭:ℂ) ^ (-(s:ℂ))‖ < 1 := by
      rw [hwn]; exact Real.rpow_lt_one_of_one_lt_of_neg h1N (by linarith)
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one
      (z := -(c 𝔭 * (N 𝔭:ℂ) ^ (-(s:ℂ)))) (by simpa using hlt)
  have hexpeq : ∀ s:ℝ, 1 < s → Complex.exp (G s) = Lf (s:ℂ) := by
    intro s hs
    have hsc : 1 < ((s:ℂ)).re := by simpa using hs
    have hsumw:Summable (fun 𝔭:ι ↦ c 𝔭 * (N 𝔭:ℂ) ^ (-(s:ℂ))) :=
      summ_twistedPrimeSum K L χ hs
    rw [hGdef, cexp_logSum_tprod _ hsumw (fun 𝔭 ↦ hslit 𝔭 s hs)]
    rw [show (fun 𝔭:ι ↦ (1 - c 𝔭 * (N 𝔭:ℂ) ^ (-(s:ℂ)))⁻¹)
        = (fun 𝔭:ι ↦ (1 - (χ (frobClass K L 𝔭.1).out:ℂ)
            * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ)))⁻¹) from rfl,
      ex_artinL_eulerProduct_abelian K L χ (s:ℂ) hsc, ← hLf_eq (s:ℂ) hsc]
  set D:Set ℂ := {s:ℂ | 1 - (Module.finrank ℚ K:ℝ)⁻¹ < s.re} with hD
  have hDopen:IsOpen D := by rw [hD]; exact isOpen_lt continuous_const Complex.continuous_re
  have hmemD : ∀ s:ℝ, 1 ≤ s → (s:ℂ) ∈ D := fun s hs ↦ by
    rw [hD]; simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    have hfr : 0 < Module.finrank ℚ K := Module.finrank_pos
    have : (0:ℝ) < (Module.finrank ℚ K:ℝ)⁻¹ := by positivity
    linarith
  exact norm_tsumLinear_bounded_logSum_bounded_aux N c hN2 hc1 hsummr
    (norm_logSum_bounded_nhdsGT_aux N c hN2 hc1 hsummr Lf D hDopen hmemD hLf_an hLf0 hexpeq)
private theorem artinL_prime_sum_bounded_ne_one
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [hAb:IsMulCommutative Gal(L/K)] (hm:m % 4 ≠ 2) (χ:galChar K L) (hχ:χ ≠ 1) :
    ∃ C:ℝ, ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),
      ‖∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (χ (frobClass K L 𝔭.1).out:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ))‖ ≤ C := by
  obtain ⟨Lf, hLf_an, hLf_eq⟩ := artinL_an_extension K L m hm χ hχ
  exact artinL_prime_sum_bounded_an_extension K L χ hχ Lf hLf_an hLf_eq
    (artinL_one_ne_z K L m hm χ hχ Lf hLf_an hLf_eq)
private theorem sum_charTwist_eq
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galChar K L)] (σ:Gal(L/K)) (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime]
    (hunr:UnramifiedIn K L 𝔭) (h:frobClass K L 𝔭 = ConjClasses.mk σ) :
    (∑ χ:galChar K L,
        ((χ σ:ℂ))⁻¹ * (χ (frobClass K L 𝔭).out:ℂ)) = (Nat.card Gal(L/K):ℂ) := by
  rw [← char_orthogonality_cyclotomic_eq K L m σ 𝔭 hunr h,
    ← Equiv.sum_comp (Equiv.inv (galChar K L))
      fun χ:galChar K L ↦ (χ σ:ℂ) * ((χ (frobClass K L 𝔭).out:ℂ))⁻¹]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [Equiv.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, inv_inv, mul_comm]
private theorem sum_charTwist_ne
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galChar K L)] (σ:Gal(L/K)) (𝔭:Ideal (𝓞 K)) [𝔭.IsPrime]
    (hunr:UnramifiedIn K L 𝔭) (h:frobClass K L 𝔭 ≠ ConjClasses.mk σ) :
    (∑ χ:galChar K L,
        ((χ σ:ℂ))⁻¹ * (χ (frobClass K L 𝔭).out:ℂ)) = 0 := by
  rw [← char_orthogonality_cyclotomic_ne K L m σ 𝔭 hunr h,
    ← Equiv.sum_comp (Equiv.inv (galChar K L))
      fun χ:galChar K L ↦ (χ σ:ℂ) * ((χ (frobClass K L 𝔭).out:ℂ))⁻¹]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [Equiv.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, inv_inv, mul_comm]
private theorem primeSum_unram_div_log_lim_one
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Tendsto
      (fun s:ℝ ↦
        primeSum {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s
          / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 1) := by
  set U:Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}
  set R:Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭}
  have hdisj:Disjoint U R :=
    Set.disjoint_left.mpr fun 𝔭 hu hr ↦ hr.2.2 hu.2
  have hcover : ∀ 𝔭:Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∈ U ∪ R := fun 𝔭 hp hne ↦ by
    by_cases hunr:UnramifiedIn K L 𝔭
    · exact Or.inl ⟨hp, hunr⟩
    · exact Or.inr ⟨hp, hne, hunr⟩
  have hRfin:R.Finite := fin_ramIn K L
  obtain ⟨CR, hCR⟩ : ∃ CR:ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), primeSum R s ≤ CR := by
    refine ⟨Nat.card {𝔭:Ideal (𝓞 K) // 𝔭 ∈ R ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_Ioi] at hs
    exact primeSum_ct_fin K hRfin (by linarith)
  have hRzero:Tendsto (fun s:ℝ ↦ primeSum R s / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 0) := by
    have hL := lim_log_one_div_sub_one_top
    refine squeeze_zero_norm' ?_ (Filter.Tendsto.div_atTop tendsto_const_nhds hL (a := CR))
    filter_upwards [hCR, hL.eventually_gt_atTop 0] with s hub hLpos
    have hRnn : 0 ≤ primeSum R s := by
      rw [primeSum_def]
      exact tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (div_nonneg hRnn hLpos.le)]
    gcongr
  have hcomb:Tendsto (fun s:ℝ ↦
      primeSum (Set.univ:Set (Ideal (𝓞 K))) s / Real.log (1 / (s - 1))
        - primeSum R s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) := by
    simpa using (primeSum_univ_lim_log K).sub hRzero
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hadd:primeSum U s + primeSum R s =
      primeSum (Set.univ:Set (Ideal (𝓞 K))) s := by
    rw [← primeSum_union_disjoint hdisj hs,
      primeSum_univ_forall_prime_mem hcover s]
  rw [← sub_div, ← hadd, add_sub_cancel_right]
private theorem twistedPrimeSum_one_eq
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (s:ℝ) :
    twistedPrimeSum K L 1 s
      = (primeSum {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s:ℂ) := by
  have hinj:Function.Injective
      (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ∧
          𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.1.1, 𝔭.2.1.2⟩ : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭})) :=
    fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
  have hsurj:Function.Surjective
      (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ∧
          𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.1.1, 𝔭.2.1.2⟩ : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭})) :=
    fun 𝔭 ↦ ⟨⟨𝔭.1, ⟨𝔭.2.1, 𝔭.2.2⟩, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩, rfl⟩
  rw [twistedPrimeSum, primeSum_def, Complex.ofReal_tsum,
    ← hinj.tsum_eq (f := fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      ((1:galChar K L) (frobClass K L 𝔭.1).out:ℂ)
        * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ)))
      (by rw [hsurj.range_eq]; exact Set.subset_univ _)]
  refine tsum_congr fun 𝔭 ↦ ?_
  rw [show ((1:galChar K L) (frobClass K L 𝔭.1).out:ℂ) = 1 by simp, one_mul,
    show (-(s:ℂ)) = ((-s:ℝ):ℂ) by push_cast; ring,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]
private theorem sum_charTwist_mul_twistedPrimeSum_eq
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galChar K L)] (σ:Gal(L/K)) {s:ℝ} (hs : 1 < s) :
    (∑ χ:galChar K L, ((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s)
      = (Nat.card Gal(L/K):ℂ) *
        (primeSum {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobClass K L 𝔭 = ConjClasses.mk σ} s:ℂ) := by
  classical
  have hfreal : ∀ 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ)) = ((Ideal.absNorm 𝔭.1:ℝ) ^ (-s):ℝ) := fun 𝔭 ↦ by
    rw [show (-(s:ℂ)) = ((-s:ℝ):ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]
  have hinterchange : (∑ χ:galChar K L, ((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s)
      = ∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (∑ χ:galChar K L, ((χ σ:ℂ))⁻¹ * (χ (frobClass K L 𝔭.1).out:ℂ))
            * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ)) := by
    have hstep : ∀ χ:galChar K L, ((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s
        = ∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
            ((χ σ:ℂ))⁻¹ * (χ (frobClass K L 𝔭.1).out:ℂ)
              * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ)) := fun χ ↦ by
      rw [twistedPrimeSum, ← tsum_mul_left]
      exact tsum_congr fun 𝔭 ↦ by ring
    rw [Finset.sum_congr rfl fun χ _ ↦ hstep χ,
      ← Summable.tsum_finsetSum (fun χ _ ↦
        ((summ_twistedPrimeSum K L χ hs).mul_left ((χ σ:ℂ))⁻¹).congr fun 𝔭 ↦ by ring)]
    exact tsum_congr fun 𝔭 ↦ (Finset.sum_mul _ _ _).symm
  have hcollapse : ∀ 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      (∑ χ:galChar K L, ((χ σ:ℂ))⁻¹ * (χ (frobClass K L 𝔭.1).out:ℂ))
          * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ))
        = if frobClass K L 𝔭.1 = ConjClasses.mk σ then
            (Nat.card Gal(L/K):ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(s:ℂ)) else 0 := fun 𝔭 ↦ by
    have := 𝔭.2.1
    by_cases h:frobClass K L 𝔭.1 = ConjClasses.mk σ
    · rw [sum_charTwist_eq K L m σ 𝔭.1 𝔭.2.2 h, if_pos h]
    · rw [sum_charTwist_ne K L m σ 𝔭.1 𝔭.2.2 h, if_neg h, zero_mul]
  have hfinj:Function.Injective
      (fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭 ∈ {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobClass K L 𝔭 = ConjClasses.mk σ} ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.1.1, 𝔭.2.1.2.1⟩ : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭})) :=
    fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
  have hfibre:primeSum {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobClass K L 𝔭 = ConjClasses.mk σ} s =
      ∑' 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
        (if frobClass K L 𝔭.1 = ConjClasses.mk σ then (Ideal.absNorm 𝔭.1:ℝ) ^ (-s) else 0) :=
    by
    rw [primeSum_def, ← hfinj.tsum_eq
      (f := fun 𝔭 : {𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
        if frobClass K L 𝔭.1 = ConjClasses.mk σ then (Ideal.absNorm 𝔭.1:ℝ) ^ (-s) else 0)
      ?_]
    · exact tsum_congr fun 𝔭 ↦ (if_pos 𝔭.2.1.2.2).symm
    · rintro 𝔭 h𝔭
      have h:frobClass K L 𝔭.1 = ConjClasses.mk σ := by
        by_contra hne
        exact h𝔭 (if_neg hne)
      exact ⟨⟨𝔭.1, ⟨𝔭.2.1, 𝔭.2.2, h⟩, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩, rfl⟩
  rw [hinterchange, tsum_congr hcollapse, hfibre, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun 𝔭 ↦ ?_
  rw [apply_ite (Complex.ofReal), mul_ite, Complex.ofReal_zero, mul_zero, hfreal 𝔭]
private theorem ct_mul_frobFibre_eq
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galChar K L)] [DecidableEq (galChar K L)] (σ:Gal(L/K))
    {s:ℝ} (hs : 1 < s) :
    (Nat.card Gal(L/K):ℝ) *
        primeSum {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobClass K L 𝔭 = ConjClasses.mk σ} s
      = primeSum {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s
        + (∑ χ ∈ Finset.univ.erase (1:galChar K L),
            ((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s).re := by
  classical
  set U:Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}
  have hMb : (∑ χ:galChar K L, ((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s)
      = (primeSum U s:ℂ)
        + ∑ χ ∈ Finset.univ.erase (1:galChar K L),
            ((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1:galChar K L)),
      show ((1:galChar K L) σ:ℂ) = 1 by simp, inv_one, one_mul, twistedPrimeSum_one_eq]
  have heq := (sum_charTwist_mul_twistedPrimeSum_eq K L m σ hs).symm.trans hMb
  have := congrArg Complex.re heq
  simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im] using this
private theorem ex_sum_charTwist_erase_norm_bounded
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2)
    [Fintype (galChar K L)] [DecidableEq (galChar K L)] (σ:Gal(L/K)) :
    ∃ CB:ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ),
      ‖∑ χ ∈ Finset.univ.erase (1:galChar K L),
          ((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ CB := by
  have:IsMulCommutative Gal(L/K) := IsCyclotomicExtension.isMulCommutative (S := {m}) K L
  have hterm : ∀ χ:galChar K L, χ ≠ 1 → ∃ C:ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ),
      ‖((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ C := fun χ hχ ↦ by
    obtain ⟨C, hC⟩ := artinL_prime_sum_bounded_ne_one K L m hm χ hχ
    refine ⟨C, ?_⟩
    filter_upwards [hC] with s hs
    have hnorm1 : ‖((χ σ:ℂ))⁻¹‖ = 1 := by
      rw [norm_inv, inv_eq_one]
      exact (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite σ)).norm_eq_one
    rw [norm_mul, hnorm1, one_mul]
    exact hs
  have hCfun : ∀ χ:galChar K L, ∃ C:ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ),
      χ ∈ Finset.univ.erase (1:galChar K L) →
        ‖((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ C := fun χ ↦ by
    by_cases hχ:χ = 1
    · refine ⟨0, ?_⟩
      filter_upwards with s hmem
      exact absurd (Finset.mem_erase.mp hmem).1 (not_not.mpr hχ)
    · obtain ⟨C, hC⟩ := hterm χ hχ
      refine ⟨C, ?_⟩
      filter_upwards [hC] with s hs _
      exact hs
  choose C hC using hCfun
  refine ⟨∑ χ ∈ Finset.univ.erase (1:galChar K L), C χ, ?_⟩
  have hall : ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ χ ∈ Finset.univ.erase (1:galChar K L),
      ‖((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ C χ :=
    (eventually_all_finset _).mpr fun χ hmem ↦ (hC χ).mono fun s hs ↦ hs hmem
  filter_upwards [hall] with s hs
  calc ‖∑ χ ∈ Finset.univ.erase (1:galChar K L), ((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s‖
      ≤ ∑ χ ∈ Finset.univ.erase (1:galChar K L),
          ‖((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ Finset.univ.erase (1:galChar K L), C χ :=
      Finset.sum_le_sum fun χ hχ ↦ hs χ hχ
theorem primeSum_frobFibre_asy
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2)
    (σ:Gal(L/K)) :
    Tendsto
      (fun s:ℝ ↦
        primeSum
            {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
              frobClass K L 𝔭 = ConjClasses.mk σ} s
          / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 ((Nat.card Gal(L/K):ℝ)⁻¹)) := by
  classical
  have:Fintype (galChar K L) := Fintype.ofFinite _
  set N:ℕ := Nat.card Gal(L/K) with hN
  have hNpos : 0 < N := Nat.card_pos
  set B:ℝ → ℂ := fun s ↦ ∑ χ ∈ Finset.univ.erase (1:galChar K L),
    ((χ σ:ℂ))⁻¹ * twistedPrimeSum K L χ s
  obtain ⟨CB, hCB⟩ : ∃ CB:ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), ‖B s‖ ≤ CB :=
    ex_sum_charTwist_erase_norm_bounded K L m hm σ
  have hBlog:Tendsto (fun s:ℝ ↦ (B s).re / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0) := by
    have hL := lim_log_one_div_sub_one_top
    refine squeeze_zero_norm' ?_ (Filter.Tendsto.div_atTop tendsto_const_nhds hL (a := CB))
    filter_upwards [hCB, hL.eventually_gt_atTop 0] with s hub hLpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hLpos]
    gcongr
    exact (RCLike.abs_re_le_norm (B s)).trans hub
  have hlim:Tendsto (fun s:ℝ ↦ (N:ℝ)⁻¹ *
      (primeSum {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s
          / Real.log (1 / (s - 1))
        + (B s).re / Real.log (1 / (s - 1)))) (𝓝[>] 1) (𝓝 ((N:ℝ)⁻¹)) := by
    have := ((primeSum_unram_div_log_lim_one K L).add hBlog).const_mul (N:ℝ)⁻¹
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hmaster : (N:ℝ) *
      primeSum {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobClass K L 𝔭 = ConjClasses.mk σ} s
      = primeSum {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s + (B s).re := by
    rw [hN]
    exact ct_mul_frobFibre_eq K L m σ hs
  rw [← add_div, ← hmaster, mul_div_assoc, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hNpos.ne'), one_mul]
theorem lim_ratio_log_asy_numerator
    (num den:ℝ → ℝ) (c:ℝ)
    (hnum:Tendsto (fun s:ℝ ↦ num s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 c))
    (hden:Tendsto (fun s:ℝ ↦ den s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1)) :
    Tendsto (fun s:ℝ ↦ num s / den s) (𝓝[>] 1) (𝓝 c) := by
  have hL : ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ), Real.log (1 / (s - 1)) ≠ 0 := by
    have h2 : ∀ᶠ s:ℝ in 𝓝[>] (1:ℝ), s < 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, h2] with s hs1 hs2
    have hpos : (0:ℝ) < s - 1 := sub_pos.mpr hs1
    exact (Real.log_pos ((one_lt_div₀ hpos).2 (by linarith))).ne'
  exact (div_one c ▸ hnum.div hden one_ne_zero).congr'
    (hL.mono fun s hs ↦ div_div_div_cancel_right₀ hs (num s) (den s))
theorem cyclotomic_density_from_two_sided_asy2
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2)
    (σ:Gal(L/K)) :
    Tendsto
      (fun s:ℝ ↦
        primeSum
            {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
              frobClass K L 𝔭 = ConjClasses.mk σ} s
          / primeSum (Set.univ:Set (Ideal (𝓞 K))) s)
      (𝓝[>] 1) (𝓝 ((Nat.card Gal(L/K):ℝ)⁻¹)) :=
  lim_ratio_log_asy_numerator _ _ _
    (primeSum_frobFibre_asy K L m hm σ)
    (primeSum_univ_lim_log K)
theorem chebotarev_cyclotomic
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm:m % 4 ≠ 2)
    (σ:Gal(L/K)) :
    HasDirichletDensity
      {𝔭:Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobClass K L 𝔭 = ConjClasses.mk σ}
      ((Nat.card Gal(L/K):ℝ)⁻¹) :=
  cyclotomic_density_from_two_sided_asy2 K L m hm σ
end Chebotarev
end

-- Abelian
noncomputable section
open NumberField Filter Topology
namespace Chebotarev
private theorem prime_dvd_natAbs_discr_cyclotomic_dvd
    (E:Type*) [Field E] [NumberField E] (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ E]
    {p:ℕ} (hp:p.Prime) (hpd:p ∣ (NumberField.discr E).natAbs):p ∣ m := by
  by_contra hpm
  have:Fact (Nat.Prime p) := ⟨hp⟩
  have hpprime:Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  refine absurd (Int.ofNat_dvd_left.mpr hpd) ?_
  rw [NumberField.not_dvd_discr_iff_forall_liesOver E (𝓞 E) hpprime]
  intro P hPmax hlo
  have := hPmax.isPrime
  have := hlo
  have hspanbot:Ideal.span {(p:ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpprime.ne_zero
  have hPbot:P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspanbot P
  rw [← Ideal.ramificationIdx_eq_one_iff]
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p E P hpm
private theorem cyclotomicField_finrank_eq
    (K M:Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} K M]
    (hcop : ((NumberField.discr K).natAbs).Coprime m) :
    Module.finrank K M = m.totient := by
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) K M
    (Set.mem_singleton m) (NeZero.ne m)
  set K₁:IntermediateField ℚ M := IntermediateField.adjoin ℚ {ζ} with hK₁def
  set K₂:IntermediateField ℚ M := (IsScalarTower.toAlgHom ℚ K M).fieldRange with hK₂def
  have hK₁cyc:IsCyclotomicExtension {m} ℚ K₁ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
  have:IsGalois ℚ K₁ := IsCyclotomicExtension.isGalois (S := {m}) (K := ℚ) (L := K₁)
  have hfinK₁:Module.finrank ℚ K₁ = m.totient :=
    IsCyclotomicExtension.finrank K₁ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
  have hsup:K₁ ⊔ K₂ = ⊤ := by
    have hζalg:IsAlgebraic ℚ ζ := Algebra.IsAlgebraic.isAlgebraic ζ
    have hsubalg : (IsScalarTower.toAlgHom ℚ K M).range ⊔ Algebra.adjoin ℚ {ζ}
        = (⊤ : Subalgebra ℚ M) := by
      have htop : (Algebra.adjoin K {ζ}:Subalgebra K M) = ⊤ :=
        IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := m) hζ
      rw [← Algebra.Subalgebra.restrictScalars_adjoin (R := ℚ) (S := K) (s := {ζ}), htop,
        Subalgebra.restrictScalars_top]
    apply IntermediateField.toSubalgebra_injective
    rw [hK₁def, hK₂def, IntermediateField.sup_toSubalgebra_of_isAlgebraic_left,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζalg,
      AlgHom.fieldRange_toSubalgebra, IntermediateField.top_toSubalgebra, sup_comm]
    exact hsubalg
  let eK₂:K ≃+* K₂ := ((IsScalarTower.toAlgHom ℚ K M:K →+* M)).rangeRestrictFieldEquiv
  have hdiscrK₂:NumberField.discr K₂ = NumberField.discr K :=
    (NumberField.discr_eq_discr_of_ringEquiv (f := eK₂)).symm
  have hcoprime:IsCoprime (NumberField.discr K₁) (NumberField.discr K₂) := by
    rw [hdiscrK₂, Int.isCoprime_iff_gcd_eq_one, Int.gcd]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    rw [Nat.dvd_gcd_iff] at hpdvd
    obtain ⟨hpa, hpb⟩ := hpdvd
    have hpm:p ∣ m := prime_dvd_natAbs_discr_cyclotomic_dvd K₁ m hp hpa
    have hpgcd:p ∣ Nat.gcd (NumberField.discr K).natAbs m := Nat.dvd_gcd hpb hpm
    rw [hcop] at hpgcd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hpgcd)
  have hld:K₁.LinearDisjoint K₂ :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr (L := M) K₁ K₂ hcoprime
  have hfr:Module.finrank K₂ M = Module.finrank ℚ K₁ :=
    hld.finrank_right_eq_finrank hsup
  have hrelabel:Module.finrank K M = Module.finrank K₂ M := by
    refine Algebra.finrank_eq_of_equiv_equiv eK₂ (RingEquiv.refl M) ?_
    ext x
    change ((eK₂ x:M)) = (IsScalarTower.toAlgHom ℚ K M:K →+* M) x
    rfl
  rw [hrelabel, hfr, hfinK₁]
private theorem compositum_charProd_bijective
    (K L M:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} L M]
    (hcop : ((NumberField.discr L).natAbs).Coprime m) (ζ:M) (hζ:IsPrimitiveRoot ζ m) :
    Function.Bijective ((AlgEquiv.restrictNormalHom L).prod (hζ.autToPow K)) := by
  have:FiniteDimensional K M := inferInstance
  have:IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  set χK:Gal(M/K) →* (ZMod m)ˣ := hζ.autToPow K with hχK
  set Φ:Gal(M/K) →* Gal(L/K) × (ZMod m)ˣ :=
    (AlgEquiv.restrictNormalHom L).prod χK with hΦ
  have hML:Module.finrank L M = m.totient := cyclotomicField_finrank_eq L M m hcop
  have hcardMK:Nat.card Gal(M/K) = Nat.card Gal(L/K) * Nat.card (ZMod m)ˣ := by
    rw [IsGalois.card_aut_eq_finrank K M, IsGalois.card_aut_eq_finrank K L,
      ← Module.finrank_mul_finrank K L M, hML, Nat.card_eq_fintype_card (α := (ZMod m)ˣ),
      ZMod.card_units_eq_totient]
  have hΦinj:Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    rw [hΦ, MonoidHom.prod_apply, Prod.mk_eq_one] at hσ
    obtain ⟨hσL, hσζ⟩ := hσ
    have hζfix:σ ζ = ζ := by
      have hspec := hζ.autToPow_spec K σ
      rw [hχK] at hσζ
      rw [hσζ] at hspec
      rw [← hspec, Units.val_one]
      rcases eq_or_lt_of_le (NeZero.one_le (n := m)) with h1 | h1
      · have hm1:m = 1 := h1.symm
        subst hm1
        have:ζ = 1 := by simpa using hζ.pow_eq_one
        simp [this]
      · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by lia), pow_one]
    have hLfix : ∀ x:L, σ (algebraMap L M x) = algebraMap L M x := by
      intro x
      have hcomm := σ.restrictNormal_commutes L x
      have hrn:σ.restrictNormal L = (1:Gal(L/K)) := hσL
      rw [hrn] at hcomm
      simpa using hcomm.symm
    have htop:Algebra.adjoin L {ζ} = (⊤ : Subalgebra L M) :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    apply AlgEquiv.ext
    intro x
    have hx:x ∈ Algebra.adjoin L {ζ} := htop ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (hx := hx) ?_ ?_ ?_ ?_
    · intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; rw [hζfix]; rfl
    · intro r; exact hLfix r
    · intro a b _ _ ha hb; rw [map_add, ha, hb]; rfl
    · intro a b _ _ ha hb; rw [map_mul, ha, hb]; rfl
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨hΦinj, by rw [hcardMK, Nat.card_prod]⟩
private theorem compositum_isCyclotomic_over_fixedField
    (K L M:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (m:ℕ) [NeZero m] [IsCyclotomicExtension {m} L M]
    (g:Gal(M/K))
    (_hmeet:Subgroup.zpowers g ⊓
      (IntermediateField.adjoin K {b:M | b ^ m = 1}).fixingSubgroup = ⊥) :
    letI := (IntermediateField.fixedField (Subgroup.zpowers g)).isScalarTower_mid'
    IsCyclotomicExtension {m} ↥(IntermediateField.fixedField (Subgroup.zpowers g)) M := by
  set F:IntermediateField K M := IntermediateField.fixedField (Subgroup.zpowers g)
  set Kμ:IntermediateField K M := IntermediateField.adjoin K {b:M | b ^ m = 1}
  obtain ⟨ζ, hζ⟩ : ∃ r:M, IsPrimitiveRoot r m :=
    IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) L M (Set.mem_singleton m) (NeZero.ne m)
  have hadjζ:IntermediateField.adjoin K {ζ} = Kμ :=
    le_antisymm
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin K _ hζ.pow_eq_one)))
      (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (Set.mem_ofPred_eq ▸ hx)
        exact pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton ζ)) i)
  have hsup : (F ⊔ Kμ).fixingSubgroup = ⊥ := by
    rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_fixedField, _hmeet]
  have htop:F ⊔ Kμ = ⊤ := by
    have := congrArg IntermediateField.fixedField hsup
    rwa [IsGalois.fixedField_fixingSubgroup, IntermediateField.fixedField_bot] at this
  have htopF:IntermediateField.adjoin (↥F) {ζ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, hadjζ, htop]
    rfl
  have:Algebra.IsIntegral ↥F M := Algebra.IsIntegral.of_finite ↥F M
  have hcyc:IsCyclotomicExtension {m} ↥F (IntermediateField.adjoin (↥F) {ζ}) :=
    IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension (K := ↥F) hζ
  rw [htopF] at hcyc
  exact IsCyclotomicExtension.equiv (S := {m}) (A := ↥F) (f := IntermediateField.topEquiv)
private theorem isGalois_compositum_base
    (K L:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m:ℕ) [NeZero m] (M:Type*) [Field M] [NumberField M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [IsCyclotomicExtension {m} L M]:IsGalois K M := by
  obtain ⟨ζ, hζ⟩ : ∃ r:M, IsPrimitiveRoot r m :=
    IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) L M (Set.mem_singleton m) (NeZero.ne m)
  have:FiniteDimensional K M := inferInstance
  have hsep:Algebra.IsSeparable K M := inferInstance
  set A:IntermediateField K M := (IsScalarTower.toAlgHom K L M).fieldRange with hA
  set B:IntermediateField K M := IntermediateField.adjoin K {ζ} with hB
  have hAnormal:Normal K A :=
    Normal.of_algEquiv (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L M))
  have hBcyc:IsCyclotomicExtension {m} K B :=
    hζ.intermediateField_adjoin_isCyclotomicExtension (K := K)
  have hBgal:IsGalois K B := IsCyclotomicExtension.isGalois (S := {m}) (K := K) (L := B)
  have hBnormal:Normal K B := hBgal.to_normal
  have hsup:A ⊔ B = ⊤ := by
    have hζalg:IsAlgebraic K ζ := Algebra.IsAlgebraic.isAlgebraic ζ
    have hsubalg : (IsScalarTower.toAlgHom K L M).range ⊔ Algebra.adjoin K {ζ}
        = (⊤ : Subalgebra K M) := by
      have htop : (Algebra.adjoin L {ζ}:Subalgebra L M) = ⊤ :=
        IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := m) hζ
      rw [← Algebra.Subalgebra.restrictScalars_adjoin (R := K) (S := L) (s := {ζ}), htop,
        Subalgebra.restrictScalars_top]
    apply IntermediateField.toSubalgebra_injective
    rw [hA, hB, IntermediateField.sup_toSubalgebra_of_isAlgebraic_left,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζalg,
      AlgHom.fieldRange_toSubalgebra, IntermediateField.top_toSubalgebra]
    exact hsubalg
  have hnormal:Normal K M := by
    have h := IntermediateField.normal_sup K M A B
    rw [hsup] at h
    exact Normal.of_algEquiv (IntermediateField.topEquiv (F := K) (E := M))
  exact IsGalois.mk
private theorem autToPow_one_fixes
    (K M:Type*) [Field K] [Field M] [Algebra K M] (m:ℕ) [NeZero m]
    (ζ:M) (hζ:IsPrimitiveRoot ζ m) (g:Gal(M/K)) (hg:g ζ = ζ) :
    hζ.autToPow K g = 1 := by
  have hspec := hζ.autToPow_spec K g
  rw [hg] at hspec
  set u : (ZMod m)ˣ := hζ.autToPow K g with hu
  have hmod : (u:ZMod m).val ≡ 1 [MOD m] := by
    have hisu:IsUnit ζ := hζ.isUnit (NeZero.ne m)
    lift ζ to Mˣ using hisu with z hz
    have hzp:IsPrimitiveRoot z m := by rwa [IsPrimitiveRoot.coe_units_iff] at hζ
    have hord:orderOf z = m := (IsPrimitiveRoot.eq_orderOf hzp).symm
    have h':z ^ (u:ZMod m).val = z ^ (1:ℕ) := by
      apply Units.ext
      push_cast
      rwa [pow_one]
    rwa [pow_eq_pow_iff_modEq, hord] at h'
  have hu1 : (u:ZMod m) = 1 := by
    have hcast : ((u:ZMod m).val:ZMod m) = (1:ZMod m) := by
      rw [← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    rwa [ZMod.natCast_val, ZMod.cast_id] at hcast
  exact Units.ext hu1
private theorem zpowers_inf_fixingSubgroup_bot_aux
    (K L M:Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
    (m:ℕ) [NeZero m] (ζ:M) (hζ:IsPrimitiveRoot ζ m) (σ:Gal(L/K)) (τ : (ZMod m)ˣ)
    (hτ:Nat.card Gal(L/K) ∣ orderOf τ) (s:Gal(M/K))
    (hsrestr:AlgEquiv.restrictNormalHom L s = σ) (hschar:hζ.autToPow K s = τ)
    (hΦbij:Function.Bijective ((AlgEquiv.restrictNormalHom L).prod (hζ.autToPow K))) :
    Subgroup.zpowers s ⊓
        (IntermediateField.adjoin K {b:M | b ^ m = 1}).fixingSubgroup = ⊥ := by
  rw [eq_bot_iff]
  rintro g hg
  rw [Subgroup.mem_inf] at hg
  obtain ⟨⟨k, hk⟩, hgfix⟩ := hg
  simp only at hk
  have hgζ:g ζ = ζ :=
    (IntermediateField.mem_fixingSubgroup_iff _ g).mp hgfix ζ <|
      IntermediateField.subset_adjoin K _ hζ.pow_eq_one
  have hχg:hζ.autToPow K g = 1 := autToPow_one_fixes K M m ζ hζ g hgζ
  have hχgτ:τ ^ k = 1 := by
    rw [← hschar, ← map_zpow, hk]
    exact hχg
  have hGk : (Nat.card Gal(L/K):ℤ) ∣ k :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hτ) (orderOf_dvd_iff_zpow_eq_one.mpr hχgτ)
  have hσk:σ ^ k = 1 :=
    orderOf_dvd_iff_zpow_eq_one.mp
      (dvd_trans (Int.natCast_dvd_natCast.mpr (orderOf_dvd_natCard σ)) hGk)
  have hrestrg:AlgEquiv.restrictNormalHom L g = 1 := by rw [← hk, map_zpow, hsrestr, hσk]
  rw [Subgroup.mem_bot]
  apply hΦbij.injective
  rw [MonoidHom.prod_apply, MonoidHom.prod_apply, hrestrg, hχg, map_one, map_one]
end Chebotarev
end

-- FixedFieldDensity
noncomputable section
open Filter NumberField Topology Set
open scoped ENNReal
namespace Chebotarev
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]
private theorem tsum_comp_ct_fibre_mul {β γ:Type*} (g:β → γ) (f:γ → ℝ≥0∞) (d:ℕ)
    (hfin : ∀ y, Finite (g ⁻¹' {y}:Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y}:Set β) ≤ d) :
    ∑' b, f (g b) ≤ (d:ℝ≥0∞) * ∑' y, f y := by
  rw [← ENNReal.tsum_fiberwise (fun b ↦ f (g b)) g, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun y ↦ ?_)
  rw [tsum_congr (fun b : (g ⁻¹' {y}:Set β) ↦ by rw [b.2])]
  have := hfin y
  let := Fintype.ofFinite (g ⁻¹' {y}:Set β)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  gcongr
  exact_mod_cast hfib y
private theorem tsum_real_comp_ct_fibre_mul {β γ:Type*} (g:β → γ) (FA:β → ℝ)
    (FK:γ → ℝ) (d:ℕ) (hsummA:Summable FA) (hsummK:Summable FK) (hnonnegA : ∀ b, 0 ≤ FA b)
    (hnonnegK : ∀ y, 0 ≤ FK y) (hterm : ∀ b, FA b ≤ FK (g b))
    (hfin : ∀ y, Finite (g ⁻¹' {y}:Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y}:Set β) ≤ d) :
    ∑' b, FA b ≤ (d:ℝ) * ∑' y, FK y := by
  have hchain : ∑' b, ENNReal.ofReal (FA b)
      ≤ (d:ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
    calc ∑' b, ENNReal.ofReal (FA b) ≤ ∑' b, ENNReal.ofReal (FK (g b)) :=
          ENNReal.tsum_le_tsum fun b ↦ ENNReal.ofReal_le_ofReal (hterm b)
      _ ≤ (d:ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
          tsum_comp_ct_fibre_mul g (ENNReal.ofReal <| FK ·) d hfin hfib
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonnegA hsummA,
    ← ENNReal.ofReal_tsum_of_nonneg hnonnegK hsummK] at hchain
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hnonnegA),
    ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (tsum_nonneg hnonnegK)),
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hchain
omit [IsGalois K L] in
private theorem norm_rpow_neg_under_sq (σ:Gal(L/K))
    (P:Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) [P.IsPrime]
    (hPb:P ≠ ⊥) {s:ℝ} (hs : 1 < s) (hdeg : 2 ≤ (P.under (𝓞 K)).inertiaDeg' P) :
    (Ideal.absNorm P:ℝ) ^ (-s) ≤ (Ideal.absNorm (P.under (𝓞 K)):ℝ) ^ (-(2:ℝ)) := by
  have hppr : (P.under (𝓞 K)).IsPrime := inferInstance
  have hpbot:P.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPb
  have:P.LiesOver (P.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := P)
  have hpow := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver P (P.under (𝓞 K)) hppr hpbot
  have hn2 : 2 ≤ Ideal.absNorm (P.under (𝓞 K)) := by
    have h0:Ideal.absNorm (P.under (𝓞 K)) ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hpbot
    have h1:Ideal.absNorm (P.under (𝓞 K)) ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr hppr.ne_top
    omega
  rw [hpow, Nat.cast_pow,
    ← Real.rpow_natCast (Ideal.absNorm (P.under (𝓞 K)):ℝ) ((P.under (𝓞 K)).inertiaDeg' P),
    ← Real.rpow_mul (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_of_lt hn2) ?_
  nlinarith [mul_le_mul (show (2:ℝ) ≤ ((P.under (𝓞 K)).inertiaDeg' P:ℝ) by exact_mod_cast hdeg)
    hs.le (by norm_num) (by positivity : (0:ℝ) ≤ ((P.under (𝓞 K)).inertiaDeg' P:ℝ))]
omit [IsGalois K L] in
private theorem ct_primesOver_finrank (σ:Gal(L/K))
    [NoZeroSMulDivisors (𝓞 K) (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))]
    (𝔭:Ideal (𝓞 K)) [𝔭.IsMaximal] (_h𝔭:𝔭 ≠ ⊥) :
    Nat.card {P:Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
        P.IsPrime ∧ P.LiesOver 𝔭}
      ≤ Module.finrank K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) := by
  let F := ↥(IntermediateField.fixedField (Subgroup.zpowers σ))
  change Nat.card (𝔭.primesOver (𝓞 F)) ≤ Module.finrank K F
  have : IsScalarTower K F L := (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  have : NumberField F := NumberField.of_intermediateField _
  have : 𝔭.IsPrime := (‹𝔭.IsMaximal›).isPrime
  have : Module.Finite (𝓞 K) (𝓞 F) := IsIntegralClosure.finite (𝓞 K) K F (𝓞 F)
  have : Module.Flat (𝓞 K) (𝓞 F) := inferInstance
  have : Finite (𝔭.primesOver (𝓞 F)) := (IsDedekindDomain.primesOver_finite 𝔭 (𝓞 F)).to_subtype
  have : Fintype (𝔭.primesOver (𝓞 F)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card (𝔭.primesOver (𝓞 F))
      = ∑ q : 𝔭.primesOver (𝓞 F), 1 := by simp
    _ ≤ ∑ q : 𝔭.primesOver (𝓞 F),
          q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have h1 : 0 < q.1.ramificationIdx (𝓞 K) :=
          Ideal.ramificationIdx_pos (R := 𝓞 K) (S := 𝓞 F) (q := q.1)
        have h2 : 0 < q.1.inertiaDeg (𝓞 K) :=
          Ideal.inertiaDeg_pos (R := 𝓞 K) (S := 𝓞 F) (q := q.1)
        exact Nat.succ_le_of_lt (Nat.mul_pos h1 h2)
    _ = Module.finrank (𝓞 K) (𝓞 F) :=
        Ideal.sum_ramification_inertia_eq_finrank (p := 𝔭) (S := 𝓞 F)
    _ = Module.finrank K F := (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F).symm

omit [IsGalois K L] in
private theorem primeSum_degTwo_le (σ:Gal(L/K)) {s:ℝ}
    (hs : 1 < s) (Aset:Set (Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ)))))
    (hA:Aset = {P | P.IsPrime ∧ P ≠ ⊥ ∧
      2 ≤ (P.under (𝓞 K)).inertiaDeg' P}) :
    primeSum Aset s
      ≤ (Module.finrank K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)):ℝ)
        * primeSum (univ:Set (Ideal (𝓞 K))) 2 := by
  let:IsScalarTower K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) L :=
    (IntermediateField.fixedField (Subgroup.zpowers σ)).isScalarTower_mid'
  have:NoZeroSMulDivisors (𝓞 K)
      (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) :=
    ⟨fun {c x} h ↦ by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun h ↦ RingOfIntegers.algebraMap.injective K _ (by rwa [map_zero])) id⟩
  set AP := {P:Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
    P ∈ Aset ∧ P.IsPrime ∧ P ≠ ⊥} with hAP
  set KP := {𝔭:Ideal (𝓞 K) // 𝔭 ∈ (univ:Set (Ideal (𝓞 K))) ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} with hKP
  have hunder : ∀ P:AP, (P.1.under (𝓞 K)).IsPrime ∧ P.1.under (𝓞 K) ≠ ⊥ := by
    rintro ⟨P, hPA, hPp, hPb⟩
    have := hPp
    exact ⟨inferInstance, Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPb⟩
  set g:AP → KP := fun P ↦ ⟨P.1.under (𝓞 K), mem_univ _, (hunder P).1, (hunder P).2⟩ with hg
  have hterm : ∀ P:AP, (Ideal.absNorm P.1:ℝ) ^ (-s)
      ≤ (Ideal.absNorm (g P).1:ℝ) ^ (-(2:ℝ)) := by
    rintro ⟨P, hPA, hPp, hPb⟩
    have := hPp
    rw [hA] at hPA
    exact norm_rpow_neg_under_sq σ P hPb hs hPA.2.2
  have hinj : ∀ 𝔭:KP, Finite (g ⁻¹' {𝔭}:Set AP) ∧
      Nat.card (g ⁻¹' {𝔭}:Set AP)
        ≤ Module.finrank K ↥(IntermediateField.fixedField (Subgroup.zpowers σ)) := by
    intro 𝔭
    have := 𝔭.2.2.1
    have:𝔭.1.IsMaximal := 𝔭.2.2.1.isMaximal 𝔭.2.2.2
    have hmem : ∀ P : (g ⁻¹' {𝔭}:Set AP), P.1.1.IsPrime ∧ P.1.1.LiesOver 𝔭.1 := by
      rintro ⟨⟨P, hPA, hPp, hPb⟩, hgP⟩
      have := hPp
      exact ⟨hPp, ⟨(congrArg Subtype.val hgP:P.under (𝓞 K) = 𝔭.1) ▸
        (Ideal.over_under (A := 𝓞 K) (P := P)).over⟩⟩
    set hmap : (g ⁻¹' {𝔭}:Set AP) → {P:Ideal (𝓞 ↥(IntermediateField.fixedField
        (Subgroup.zpowers σ))) // P.IsPrime ∧ P.LiesOver 𝔭.1} := fun P ↦ ⟨P.1.1, hmem P⟩ with hhmap
    have hmapinj:Function.Injective hmap := by
      rintro ⟨⟨P, hP⟩, hgP⟩ ⟨⟨Q, hQ⟩, hgQ⟩ hPQ
      exact Subtype.ext (Subtype.ext (by simpa only [hhmap, Subtype.mk.injEq] using hPQ))
    have:Finite {P:Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers σ))) //
        P.IsPrime ∧ P.LiesOver 𝔭.1} :=
      (IsDedekindDomain.primesOver_finite 𝔭.1 _).to_subtype
    exact ⟨Finite.of_injective hmap hmapinj, (Nat.card_le_card_of_injective hmap hmapinj).trans
      (ct_primesOver_finrank σ 𝔭.1 𝔭.2.2.2)⟩
  rw [primeSum_def, primeSum_def]
  exact tsum_real_comp_ct_fibre_mul g _ _ _ (summ_prime_norm_rpow Aset (by linarith))
    (summ_prime_norm_rpow (univ:Set (Ideal (𝓞 K))) (by norm_num)) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity) hterm (fun 𝔭 ↦ (hinj 𝔭).1) (fun 𝔭 ↦ (hinj 𝔭).2)
omit [IsGalois K L] in
private theorem isMulCommutative_galGroup_fixedField (σ:Gal(L/K)) :
    IsMulCommutative Gal(L/(↥(IntermediateField.fixedField (Subgroup.zpowers σ)))) :=
  .of_comm fun a b ↦ by
    obtain ⟨x, rfl⟩ := (IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers σ)).surjective a
    obtain ⟨y, rfl⟩ := (IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers σ)).surjective b
    rw [← map_mul _ x y, ← map_mul _ y x, mul_comm' x y]
end Chebotarev
end

-- Frobenius lifts and a single cyclotomic crossing
section
open Classical NumberField Filter Topology Set
open scoped Pointwise
namespace Chebotarev
private abbrev OmegaQ := AlgebraicClosure ℚ

noncomputable local instance (priority := 10000) instOmegaQAlgebra : Algebra ℚ OmegaQ :=
  AlgebraicClosure.instAlgebra ℚ

private theorem finiteCover (T : Finset OmegaQ) :
    ∃ L : IntermediateField ℚ OmegaQ, FiniteDimensional ℚ L ∧
      IsGalois ℚ L ∧ ∀ x ∈ T, x ∈ L := by
  let A := IntermediateField.adjoin ℚ (↑T : Set OmegaQ)
  have : FiniteDimensional ℚ A :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let L := IntermediateField.normalClosure ℚ A OmegaQ
  refine ⟨L, normalClosure.is_finiteDimensional ℚ A OmegaQ,
    IsGalois.normalClosure ℚ A OmegaQ, fun x hx => ?_⟩
  exact A.le_normalClosure (IntermediateField.subset_adjoin ℚ (↑T : Set OmegaQ) hx)

private theorem ratNormPrime (q : Ideal (𝓞 ℚ)) [q.IsPrime] (h : q ≠ ⊥) :
    q.absNorm.Prime := by
  have : q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h
  obtain ⟨p, _, _, hpq, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow q
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hpq)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one] at hd
  have hq : q.IsPrime := inferInstance
  rw [(hp.eq_one_or_self_of_dvd _ hd).resolve_left (mt Ideal.absNorm_eq_one_iff.mp hq.ne_top)]
  exact hp

private theorem baseNorm {E : Type} [Field E] [NumberField E] (Q : Ideal (𝓞 E))
    [Q.IsPrime] {p : ℕ} (hp : p.Prime) (hmem : (p : 𝓞 E) ∈ Q) :
    Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) = p := by
  let q := Q.under (𝓞 ℚ)
  have hm : (p : 𝓞 ℚ) ∈ q := by
    change algebraMap (𝓞 ℚ) (𝓞 E) (p : 𝓞 ℚ) ∈ Q
    rwa [map_natCast]
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one] at hd
  have hq : q.IsPrime := inferInstance
  have he : q.absNorm = Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [← he]
  exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left (mt Ideal.absNorm_eq_one_iff.mp hq.ne_top)

private theorem transport {E : Type} [Field E] [NumberField E] [Algebra E OmegaQ]
    [Normal ℚ E] (τ : Gal(OmegaQ/ℚ)) (x : 𝓞 E) :
    algebraMap (𝓞 E) (𝓞 OmegaQ) (τ.restrictNormal E • x) =
      τ • algebraMap (𝓞 E) (𝓞 OmegaQ) x := by
  apply RingOfIntegers.ext
  exact τ.restrictNormal_commutes E (x : E)

private theorem absoluteFrob (P : Ideal (𝓞 OmegaQ)) [P.IsPrime] {p : ℕ}
    (hp : p.Prime) (hm : (p : 𝓞 OmegaQ) ∈ P) :
    ∃ τ : Gal(OmegaQ/ℚ), ∀ x : 𝓞 OmegaQ, τ • x - x ^ p ∈ P := by
  let C (x : 𝓞 OmegaQ) := {τ : Gal(OmegaQ/ℚ) | τ • x - x ^ p ∈ P}
  have hc (x : 𝓞 OmegaQ) : IsClosed (C x) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro τ hτ
    have ho := (stabilizer_isOpen_of_isIntegral (K := ℚ) (x : OmegaQ)).leftCoset τ
    refine mem_of_superset (ho.mem_nhds ⟨1, Subgroup.one_mem _, mul_one _⟩) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    have hx : ρ • x = x := by
      apply RingOfIntegers.ext
      exact (show ρ (x : OmegaQ) = (x : OmegaQ) from hρ)
    change ¬ (τ * ρ) • x - x ^ p ∈ P
    rw [mul_smul, hx]
    exact hτ
  have hf (S : Finset (𝓞 OmegaQ)) : (univ ∩ ⋂ x ∈ S, C x).Nonempty := by
    obtain ⟨E, hfin, hgal, hS⟩ := finiteCover (S.image (fun y : 𝓞 OmegaQ => (y : OmegaQ)))
    have : NumberField E := NumberField.of_module_finite ℚ E
    let Q := P.under (𝓞 E)
    have hmQ : (p : 𝓞 E) ∈ Q := by
      change algebraMap (𝓞 E) (𝓞 OmegaQ) (p : 𝓞 E) ∈ P
      rwa [map_natCast]
    have hne : Q ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at hmQ
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) hmQ
    have : Q.IsPrime := inferInstance
    have : Finite (𝓞 E ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hne
    let g := arithFrobAt (𝓞 ℚ) Gal(E/ℚ) Q
    let τ := g.liftNormal OmegaQ
    have ht : τ.restrictNormal E = g := g.restrict_liftNormal OmegaQ
    refine ⟨τ, mem_univ _, mem_iInter₂.mpr fun x hx => ?_⟩
    have hx' : (x : OmegaQ) ∈ S.image (fun y : 𝓞 OmegaQ => (y : OmegaQ)) :=
      Finset.mem_image_of_mem (fun y : 𝓞 OmegaQ => (y : OmegaQ)) hx
    let z : E := ⟨(x : OmegaQ), hS (x : OmegaQ) hx'⟩
    have hz : IsIntegral ℤ z := by
      apply (isIntegral_algebraMap_iff (algebraMap E OmegaQ).injective).mp
      exact RingOfIntegers.isIntegral_coe x
    let y : 𝓞 E := ⟨z, hz⟩
    have hy := IsArithFrobAt.arithFrobAt (𝓞 ℚ) Gal(E/ℚ) Q y
    change g • y - y ^ Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) ∈ Q at hy
    rw [baseNorm Q hp hmQ, ← ht] at hy
    change algebraMap (𝓞 E) (𝓞 OmegaQ) (τ.restrictNormal E • y - y ^ p) ∈ P at hy
    rw [map_sub, map_pow, transport] at hy
    exact hy
  obtain ⟨τ, _, ht⟩ := isCompact_univ.inter_iInter_nonempty C hc hf
  exact ⟨τ, fun x => mem_iInter.mp ht x⟩

private theorem realize (M : Type) [Field M] [NumberField M] [Algebra M OmegaQ]
    [IsGalois ℚ M] (g : Gal(M/ℚ)) (Q : Ideal (𝓞 M)) [Q.IsPrime] (hne : Q ≠ ⊥)
    (hu : Algebra.IsUnramifiedAt (𝓞 ℚ) Q) {p : ℕ} (hp : p.Prime)
    (hm : (p : 𝓞 M) ∈ Q) (hg : ∀ x : 𝓞 M, g • x - x ^ p ∈ Q) :
    ∃ τ : Gal(OmegaQ/ℚ), τ.restrictNormal M = g ∧
      ∃ P : Ideal (𝓞 OmegaQ), P.IsPrime ∧ (p : 𝓞 OmegaQ) ∈ P ∧
        ∀ x : 𝓞 OmegaQ, τ • x - x ^ p ∈ P := by
  obtain ⟨P, hP, hPQ, _⟩ := ex_prime_liesOver M OmegaQ Q hne
  have hmP : (p : 𝓞 OmegaQ) ∈ P := by
    simpa using (Ideal.mem_of_liesOver P Q _).mp hm
  obtain ⟨τ, ht⟩ := absoluteFrob P hp hmP
  refine ⟨τ, ?_, P, hP, hmP, ht⟩
  have : Finite (𝓞 M ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hne
  have hg' : IsArithFrobAt (𝓞 ℚ) g Q := by
    intro x
    rw [baseNorm Q hp hm]
    exact hg x
  have hτ : IsArithFrobAt (𝓞 ℚ) (τ.restrictNormal M) Q := by
    intro x
    change τ.restrictNormal M • x - x ^ Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) ∈ Q
    rw [baseNorm Q hp hm, Ideal.mem_of_liesOver P Q, map_sub, map_pow, transport]
    exact ht _
  exact (eq_arithFrobAt_ArithFrobAt ℚ M Q _ hτ).trans
    (eq_arithFrobAt_ArithFrobAt ℚ M Q _ hg').symm

-- A single positive density suffices. Discard high residue degrees and bounded norms.
private theorem selectPrime (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (s : Gal(M/ℚ)) (N : ℕ)
    (S : Set (Ideal (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers s)))))
    {δ : ℝ} (hd : 0 < δ) (hS : HasDirichletDensity S δ)
    (hs : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥) :
    ∃ P ∈ S, N ≤ P.absNorm ∧ P.absNorm.Prime ∧ UnramifiedIn ℚ M (P.under (𝓞 ℚ)) := by
  let F := IntermediateField.fixedField (Subgroup.zpowers s)
  obtain ⟨B, hB⟩ := ((fin_ramIn ℚ M).image Ideal.absNorm).bddAbove
  let A : Set (Ideal (𝓞 F)) := {P | P.IsPrime ∧ P ≠ ⊥ ∧
    2 ≤ (P.under (𝓞 ℚ)).inertiaDeg' P}
  let D := S \ A
  by_contra bad
  have hfin : D.Finite := by
    refine (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) (max N B)).subset ?_
    intro P hP
    obtain ⟨hpr, hn⟩ := hs P hP.1
    let q := P.under (𝓞 ℚ)
    have hq : q.IsPrime := inferInstance
    have hq0 : q ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 ℚ) hn
    have : P.LiesOver q := Ideal.over_under (A := 𝓞 ℚ) (P := P)
    have he := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver P q hq hq0
    have hf : q.inertiaDeg' P = 1 := by
      have hlt : ¬ 2 ≤ q.inertiaDeg' P := fun h => hP.2 ⟨hpr, hn, h⟩
      have hne : q.inertiaDeg' P ≠ 0 := by
        intro h
        rw [h, pow_zero] at he
        exact hpr.ne_top (Ideal.absNorm_eq_one_iff.mp he)
      omega
    rw [hf, pow_one] at he
    change P.absNorm ≤ max N B
    by_cases hu : UnramifiedIn ℚ M q
    · have hnlt : ¬ N ≤ P.absNorm := fun h =>
        bad ⟨P, hP.1, h, by rw [he]; exact ratNormPrime q hq0, hu⟩
      exact le_trans (le_of_not_ge hnlt) (le_max_left _ _)
    · rw [he]
      exact le_trans (hB ⟨q, ⟨hq, hq0, hu⟩, rfl⟩) (le_max_right _ _)
  let Z := primeSum (univ : Set (Ideal (𝓞 F)))
  let R := primeSum (univ : Set (Ideal (𝓞 ℚ))) 2
  let C := (Nat.card {P : Ideal (𝓞 F) // P ∈ D ∧ P.IsPrime ∧ P ≠ ⊥} : ℝ)
  have hz : Tendsto Z (𝓝[>] 1) atTop := primeSum_univ_lim_top F
  unfold HasDirichletDensity at hS
  have ht := hS.pos_mul_atTop hd hz
  have hone : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3⟩ :=
    (hone.and ((hz.eventually (eventually_gt_atTop 0)).and
      (ht.eventually (eventually_gt_atTop (C + (Module.finrank ℚ F : ℝ) * R))))).exists
  change 1 < t at h1
  change C + (Module.finrank ℚ F : ℝ) * R < primeSum S t / Z t * Z t at h3
  rw [div_mul_cancel₀ _ (ne_of_gt h2)] at h3
  apply (not_le.mpr h3)
  have hsub : S ⊆ D ∪ A := by
    intro P hp
    by_cases ha : P ∈ A
    · exact Or.inr ha
    · exact Or.inl ⟨hp, ha⟩
  have hdis : Disjoint D A := Set.disjoint_left.mpr fun _ h h' => h.2 h'
  refine (primeSum_subset hsub h1).trans ?_
  rw [primeSum_union_disjoint hdis h1]
  exact add_le_add (primeSum_ct_fin F hfin (by linarith))
    (primeSum_degTwo_le s h1 A rfl)

private theorem crossedFrob (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    [Algebra M OmegaQ] (s : Gal(M/ℚ)) (N m : ℕ) [NeZero m] (hm : m % 4 ≠ 2)
    [IsCyclotomicExtension {m} ↥(IntermediateField.fixedField (Subgroup.zpowers s)) M] :
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ ∃ τ : Gal(OmegaQ/ℚ), τ.restrictNormal M = s ∧
      ∃ P : Ideal (𝓞 OmegaQ), P.IsPrime ∧ (p : 𝓞 OmegaQ) ∈ P ∧
        ∀ x : 𝓞 OmegaQ, τ • x - x ^ p ∈ P := by
  let F := IntermediateField.fixedField (Subgroup.zpowers s)
  have : IsScalarTower ℚ F M := F.isScalarTower_mid'
  have : IsGalois F M := IsGalois.tower_top_of_isGalois ℚ F M
  let u : Gal(M/↥F) :=
    IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers s) ⟨s, Subgroup.mem_zpowers s⟩
  have : IsMulCommutative Gal(M/↥F) := isMulCommutative_galGroup_fixedField s
  have hd := chebotarev_cyclotomic (K := ↥F) (L := M) m hm u
  obtain ⟨P, ⟨hp, hu, hclass⟩, hN, hprime, hgood⟩ :=
    selectPrime M s N _ (inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)) hd
      (fun _ h => ⟨h.1, h.2.1.1⟩)
  obtain ⟨Q, hQ, hQP, hne⟩ := ex_prime_liesOver F M P hu.1
  have : Finite (𝓞 M ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hne
  have hf := IsArithFrobAt.arithFrobAt (𝓞 F) Gal(M/↥F) Q
  have he := (frobClass_mk_ArithFrobAt F M P hu _ Q hf hQP).symm.trans hclass
  have ha : arithFrobAt (𝓞 F) Gal(M/↥F) Q = u := by
    let : CommMonoid Gal(M/↥F) := IsMulCommutative.instCommMonoid
    exact isConj_iff_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  rw [ha] at hf
  have hcard : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = P.absNorm := by
    rw [show Q.under (𝓞 F) = P from hQP.over.symm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hq : Q.LiesOver (P.under (𝓞 ℚ)) := by
    have := Ideal.over_under (A := 𝓞 ℚ) (P := P)
    exact Ideal.LiesOver.trans Q P _
  have hmQ : (P.absNorm : 𝓞 M) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P _).mp (Ideal.absNorm_mem P)
  refine ⟨P.absNorm, hprime, hN, realize M s Q hne
    (hgood.2 Q (hQ.isMaximal hne) hq) hprime hmQ ?_⟩
  intro x
  have hx := hf x
  rw [hcard] at hx
  exact hx

-- Choose a single generator of the auxiliary cyclotomic Galois group.
private theorem onFinite (N : ℕ) (σ : Gal(OmegaQ/ℚ))
    (L : IntermediateField ℚ OmegaQ) [FiniteDimensional ℚ L] [IsGalois ℚ L] :
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ ∃ τ : Gal(OmegaQ/ℚ),
      (∃ P : Ideal (𝓞 OmegaQ), P.IsPrime ∧ (p : 𝓞 OmegaQ) ∈ P ∧
        ∀ x : 𝓞 OmegaQ, τ • x - x ^ p ∈ P) ∧ ∀ x ∈ L, τ x = σ x := by
  have : NumberField L := NumberField.of_module_finite ℚ L
  let d := Nat.card Gal((↥L)/ℚ)
  have hd : d ≠ 0 := Nat.card_pos.ne'
  obtain ⟨m, hbig, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max 2 (NumberField.discr L).natAbs) hd (Nat.coprime_one_left d)
  have : Fact m.Prime := ⟨hp⟩
  have : NeZero m := ⟨hp.ne_zero⟩
  have hcop : (NumberField.discr L).natAbs.Coprime m :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)) (lt_of_le_of_lt (le_max_right _ _) hbig))).symm
  have hm : m % 4 ≠ 2 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot OmegaQ m
  let M := IntermediateField.adjoin (↥L) ({ζ} : Set OmegaQ)
  have hζL : IsIntegral (↥L) ζ := (Algebra.IsIntegral.isIntegral (R := ℚ) ζ).tower_top
  have : FiniteDimensional (↥L) M := IntermediateField.adjoin.finiteDimensional hζL
  have : NumberField M := NumberField.of_module_finite (↥L) M
  have : IsCyclotomicExtension {m} (↥L) M :=
    hζ.intermediateField_adjoin_isCyclotomicExtension (K := ↥L)
  have : IsGalois ℚ M := isGalois_compositum_base ℚ L m M
  obtain ⟨z, hz⟩ : ∃ r : M, IsPrimitiveRoot r m :=
    IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) (↥L) M (Set.mem_singleton m) hp.ne_zero
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod m)ˣ)
  have hdiv : Nat.card Gal((↥L)/ℚ) ∣ orderOf a := by
    have hcardR : Nat.card (ZMod m)ˣ = m - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rw [ha, hcardR]
    exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm
  have hb := compositum_charProd_bijective ℚ L M m hcop z hz
  obtain ⟨s, hs⟩ := hb.surjective (σ.restrictNormal L, a)
  rw [MonoidHom.prod_apply, Prod.mk.injEq] at hs
  have hgate := zpowers_inf_fixingSubgroup_bot_aux ℚ L M m z hz
    (σ.restrictNormal L) a hdiv s hs.1 hs.2 hb
  have : IsScalarTower ℚ ↥(IntermediateField.fixedField (Subgroup.zpowers s)) M :=
    (IntermediateField.fixedField (Subgroup.zpowers s)).isScalarTower_mid'
  have : IsCyclotomicExtension {m} ↥(IntermediateField.fixedField (Subgroup.zpowers s)) M :=
    compositum_isCyclotomic_over_fixedField ℚ L M m s hgate
  obtain ⟨p, hpr, hN, τ, ht, hP⟩ := crossedFrob M s N m hm
  refine ⟨p, hpr, hN, τ, hP, fun x hx => ?_⟩
  let y : L := ⟨x, hx⟩
  have hres : s.restrictNormal L = σ.restrictNormal L := hs.1
  have he := τ.restrictNormal_commutes M (algebraMap (↥L) M y)
  rw [ht, ← s.restrictNormal_commutes L, hres,
    ← IsScalarTower.algebraMap_apply (↥L) (↥M) OmegaQ,
    ← IsScalarTower.algebraMap_apply (↥L) (↥M) OmegaQ,
    σ.restrictNormal_commutes] at he
  exact he.symm

theorem dense : OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro N σ T
  obtain ⟨L, hL, hg, hT⟩ := finiteCover T
  obtain ⟨p, hp, hn, τ, hP, hτ⟩ := onFinite N σ L
  exact ⟨p, hp, hn, τ, hP, fun x hx => hτ x (hT x hx)⟩

end Chebotarev
end

theorem OMA.solution : OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1.H1 := by
  exact Chebotarev.dense
