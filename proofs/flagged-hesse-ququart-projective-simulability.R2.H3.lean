import OMAReductions.R_flagged_hesse_ququart_projective_simulability_R2
import Mathlib

-- Credit: @Qwert-ly
open OMA.S_flagged_hesse_ququart_projective_simulability
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HesseSupport

variable {N : ℕ}

private lemma attain (hN : 1 ≤ N) (f : (Fin N → M4) →ₗ[ℝ] ℝ) :
    ∃ E, IsPOVM E ∧ ∀ M, IsPOVM M → f M ≤ f E := by
  let S : Set (Fin N → M4) := {M | (∀ i, 0 ≤ M i) ∧ ∑ i, M i = 1}
  have hc : IsCompact S := by
    apply (isCompact_closedBall (0 : Fin N → M4) 1).of_isClosed_subset
    · unfold S
      simp only [Set.ofPred_and, Set.ofPred_forall]
      apply IsClosed.inter
      · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact isClosed_eq (by fun_prop) continuous_const
    · intro M hM
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ (hM.1 i), ← hM.2]
      exact Finset.single_le_sum (fun j _ => hM.1 j) (Finset.mem_univ i)
  let j : Fin N := ⟨0, hN⟩
  have hn : S.Nonempty := by
    refine ⟨fun i => if i = j then 1 else 0, fun i => ?_, by simp⟩
    dsimp only
    split <;> simp
  obtain ⟨E, he, h⟩ := hc.exists_isMaxOn hn f.continuous_of_finiteDimensional.continuousOn
  exact ⟨E, ⟨fun i => (he.1 i).posSemidef, he.2⟩,
    fun M hm => h ⟨fun i => (hm.1 i).nonneg, hm.2⟩⟩

private lemma gap_nonneg (f : (Fin N → M4) →ₗ[ℝ] ℝ) (c : ℝ)
    (hb : ∀ M, IsPOVM M → f M ≤ c) (M : Fin N → M4) (hp : ∀ i, 0 ≤ M i)
    (r : ℝ) (hs : ∑ i, M i = r • (1 : M4)) : f M ≤ r * c := by
  have hr : 0 ≤ r := by
    have h : 0 ≤ r • (1 : M4) := hs ▸ Finset.sum_nonneg (fun i _ => hp i)
    simpa [Complex.real_smul] using (Complex.nonneg_iff.mp
      (h.posSemidef.diag_nonneg (i := 0))).1
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [zero_smul] at hs
    have hm : M = 0 := funext fun i =>
      le_antisymm ((Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans_eq hs)
        (hp i)
    simp [hm]
  have ht := hb (r⁻¹ • M) ⟨fun i => (smul_nonneg (inv_nonneg.mpr hr) (hp i)).posSemidef,
    by simp only [Pi.smul_apply, ← Finset.smul_sum, hs, inv_smul_smul₀ h.ne']⟩
  rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ h] at ht
  exact ht

private noncomputable def symmPart : (Fin N → M4) →ₗ[ℝ] (Fin N → M4) where
  toFun x := (2 : ℝ)⁻¹ • (x + star x)
  map_add' x y := by rw [star_add, add_add_add_comm, smul_add]
  map_smul' r x := by
    rw [star_smul, star_trivial, ← smul_add, smul_comm, RingHom.id_apply]

private lemma symm_fixed {x : Fin N → M4} (h : star x = x) : symmPart x = x := by
  change (2 : ℝ)⁻¹ • (x + star x) = x
  rw [h, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

private noncomputable def scalarSum : Submodule ℝ (Fin N → M4) where
  carrier := {x | ∃ r : ℝ, ∑ i, x i = r • (1 : M4)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r+s, by simp only [Pi.add_apply, Finset.sum_add_distrib, hr, hs, add_smul]⟩
  smul_mem' := by
    rintro t x ⟨r, hr⟩
    exact ⟨t*r, by simp only [Pi.smul_apply, ← Finset.smul_sum, hr, mul_smul]⟩

private noncomputable def gap (f : (Fin N → M4) →ₗ[ℝ] ℝ) (c : ℝ) :
    (Fin N → M4) →ₗ[ℝ] ℝ where
  toFun x := ((∑ i, x i) 0 0).re * c - f x
  map_add' x y := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Matrix.add_apply, Complex.add_re, map_add]
    ring
  map_smul' t x := by
    simp only [Pi.smul_apply, ← Finset.smul_sum, Matrix.smul_apply, Complex.real_smul,
      Complex.re_ofReal_mul, map_smul, RingHom.id_apply, smul_eq_mul]
    ring

private lemma gap_apply (f : (Fin N → M4) →ₗ[ℝ] ℝ) (c : ℝ)
    {x : Fin N → M4} {r : ℝ} (h : ∑ i, x i = r • (1 : M4)) :
    gap f c x = r * c - f x := by
  change ((∑ i, x i) 0 0).re * c - f x = _
  simp [h, Complex.real_smul]

-- The identity tuple is an order unit for the Hermitian parts.
private lemma extend_gap (f : (Fin N → M4) →ₗ[ℝ] ℝ) (c : ℝ)
    (hb : ∀ M, IsPOVM M → f M ≤ c) :
    ∃ g : (Fin N → M4) →ₗ[ℝ] ℝ, (∀ x, 0 ≤ x → 0 ≤ g x) ∧
      ∀ x : Fin N → M4, star x = x → ∀ r : ℝ, ∑ i, x i = r • (1 : M4) →
        g x = r * c - f x := by
  let C := PointedCone.comap (symmPart (N := N)) (PointedCone.positive ℝ _)
  let D := scalarSum.comap (symmPart (N := N))
  let L := ((gap f c).comp symmPart).toPMap D
  have hp : ∀ x : L.domain, x.val ∈ C → 0 ≤ L x := by
    intro x hx
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ∑ i, symmPart x.val i = r • (1 : M4) := x.property
    change 0 ≤ gap f c (symmPart x.val)
    rw [gap_apply f c hr]
    exact sub_nonneg.mpr (gap_nonneg f c hb _ hx r hr)
  have hd : ∀ y, ∃ x : L.domain, x.val + y ∈ C := by
    intro y
    let t := ‖-symmPart y‖
    have he : symmPart (t • (1 : Fin N → M4)) = t • 1 := by
      rw [map_smul, symm_fixed (star_one _)]
    have hmem : t • (1 : Fin N → M4) ∈ D := by
      change symmPart _ ∈ scalarSum
      rw [he]
      refine ⟨(N : ℝ) * t, ?_⟩
      simp only [Pi.smul_apply, Pi.one_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, mul_smul, Nat.cast_smul_eq_nsmul]
    refine ⟨⟨_, hmem⟩, ?_⟩
    change 0 ≤ symmPart (t • (1 : Fin N → M4) + y)
    rw [map_add, he, ← neg_le_iff_add_nonneg]
    have ha : IsSelfAdjoint (symmPart y) := by
      change star ((2 : ℝ)⁻¹ • (y + star y)) = _
      rw [star_smul, star_trivial, star_add, star_star, add_comm]
      rfl
    simpa only [Algebra.algebraMap_eq_smul_one] using ha.neg.le_algebraMap_norm_self
  obtain ⟨g, hg, hn⟩ := riesz_extension C L hp hd
  refine ⟨g, fun x hx => hn x ?_, ?_⟩
  · change 0 ≤ symmPart x
    rwa [symm_fixed (IsSelfAdjoint.of_nonneg hx).star_eq]
  · intro x hx r hr
    have hm : x ∈ D := by
      change symmPart x ∈ scalarSum
      rw [symm_fixed hx]
      exact ⟨r, hr⟩
    refine (hg ⟨x, hm⟩).trans ?_
    change gap f c (symmPart x) = _
    rw [symm_fixed hx, gap_apply f c hr]

private lemma trace_form (g : M4 →ₗ[ℝ] ℝ) :
    ∃ B : M4, ∀ M, g M = (B * M).trace.re := by
  let B : M4 := Matrix.of fun i j =>
    ⟨g (Matrix.single j i 1), -g (Matrix.single j i Complex.I)⟩
  have hs (i j : Fin 4) (z : ℂ) :
      g (Matrix.single i j z) = (B * Matrix.single i j z).trace.re := by
    rw [trace_mul_single]
    change _ = (B j i * z).re
    have he : (Matrix.single i j z : M4) =
        z.re • Matrix.single i j (1 : ℂ) + z.im • Matrix.single i j Complex.I := by
      rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add,
        Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re]
    simp only [B, Matrix.of_apply]
    ring
  refine ⟨B, fun M => ?_⟩
  rw [matrix_eq_sum_single M]
  simp only [map_sum, Finset.mul_sum, trace_sum, Complex.re_sum, hs]

private lemma positive_form (g : M4 →ₗ[ℝ] ℝ) (hg : ∀ M, 0 ≤ M → 0 ≤ g M) :
    ∃ K : M4, K.PosSemidef ∧ ∀ M : M4, Mᴴ = M → g M = (K * M).trace.re := by
  obtain ⟨B, hb⟩ := trace_form g
  let K := (2 : ℝ)⁻¹ • (B + Bᴴ)
  have hk : K.IsHermitian := by
    unfold K IsHermitian
    rw [conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have he (M : M4) (hm : Mᴴ = M) : g M = (K * M).trace.re := by
    have ht : (Bᴴ * M).trace = star (B * M).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hm, trace_mul_comm]
    unfold K
    rw [hb, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, ht,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  refine ⟨K, posSemidef_iff_dotProduct_mulVec.mpr ⟨hk, fun x => ?_⟩, he⟩
  have hp := posSemidef_vecMulVec_self_star x
  have h := hg _ hp.nonneg
  rw [he _ hp.isHermitian.eq, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at h
  exact Complex.nonneg_iff.mpr ⟨h, (hk.im_star_dotProduct_mulVec_self x).symm⟩

private lemma tuple_form (g : (Fin N → M4) →ₗ[ℝ] ℝ) (hg : ∀ M, 0 ≤ M → 0 ≤ g M) :
    ∃ K : Fin N → M4, (∀ i, (K i).PosSemidef) ∧
      ∀ M : Fin N → M4, (∀ i, (M i)ᴴ = M i) → g M = ∑ i, (K i * M i).trace.re := by
  let e (i : Fin N) := LinearMap.single ℝ (fun _ : Fin N => M4) i
  have hp (i : Fin N) : ∀ M, 0 ≤ M → 0 ≤ (g.comp (e i)) M := by
    intro M hm
    exact hg _ (Pi.single_nonneg.mpr hm)
  choose K hk he using fun i => positive_form _ (hp i)
  refine ⟨K, hk, fun M hm => ?_⟩
  have h : ∑ i, e i (M i) = M := by
    funext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  calc
    g M = g (∑ i, e i (M i)) := congrArg g h.symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => he i _ (hm i)

private noncomputable abbrev outer (x : Fin 4 → ℂ) := vecMulVec x (star x)

private lemma outer_scale (x : Fin 4 → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    outer (Real.sqrt t • x) = t • outer x := by
  unfold outer
  rw [star_smul, star_trivial, smul_vecMulVec, vecMulVec_smul, smul_smul, Real.mul_self_sqrt ht]

private lemma decompose (E : M4) (hp : E.PosSemidef) :
    ∃ z : Fin 4 → Fin 4 → ℂ, ∑ j, outer (z j) = E := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  refine ⟨fun j i => star (B j i), ?_⟩
  ext i k
  simp [outer, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]

private lemma contact (K : M4) (hk : K.PosSemidef) (x : Fin 4 → ℂ) :
    0 ≤ (K * outer x).trace.re ∧ ((K * outer x).trace.re = 0 → K * outer x = 0) := by
  have h := Complex.nonneg_iff.mp (hk.dotProduct_mulVec_nonneg x)
  unfold outer
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  refine ⟨h.1, fun he => ?_⟩
  have hz := (hk.dotProduct_mulVec_zero_iff x).mp (Complex.ext he h.2.symm)
  simp [hz]

private def atom (K : Fin N → M4) (A : M4) : Prop :=
  ∃ i : Fin N, ∃ x : Fin 4 → ℂ, A = outer x ∧ K i * A = 0

private lemma atom_scale {K : Fin N → M4} {A : M4} (ha : atom K A)
    {t : ℝ} (ht : 0 ≤ t) : atom K (t • A) := by
  obtain ⟨i, x, rfl, h⟩ := ha
  exact ⟨i, Real.sqrt t • x, (outer_scale x ht).symm, by rw [Matrix.mul_smul, h, smul_zero]⟩

private def frameSize (K : Fin N → M4) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (A : ι → M4), Fintype.card ι = n ∧
    (∀ i, atom K (A i)) ∧ ∑ i, A i = 1

private lemma initial_frame (K E : Fin N → M4) (hk : ∀ i, (K i).PosSemidef)
    (he : IsPOVM E) (h : ∑ i, (K i * E i).trace.re = 0) : ∃ n, frameSize K n := by
  choose z hz using fun i => decompose _ (he.1 i)
  let A := fun p : Fin N × Fin 4 => outer (z p.1 p.2)
  have hs : ∑ p : Fin N × Fin 4, (K p.1 * A p).trace.re = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [A, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, hz]
    simpa only [← Complex.re_sum, ← trace_sum] using h
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (p : Fin N × Fin 4) _ => (contact _ (hk p.1) (z p.1 p.2)).1)).mp hs
  refine ⟨_, Fin N × Fin 4, inferInstance, A, rfl, fun p => ?_, ?_⟩
  · exact ⟨p.1, z p.1 p.2, rfl, (contact _ (hk p.1) _).2 (hz' p (Finset.mem_univ p))⟩
  · rw [Fintype.sum_prod_type]
    simp only [A, hz, he.2]

variable {ι : Type} [Fintype ι]

private lemma relation {A : ι → M4} (h : ¬ LinearIndependent ℝ A) :
    ∃ (d : ι → ℝ) (k : ι), ∑ i, d i • A i = 0 ∧ d k = 1 ∧ ∀ i, d i ≤ 1 := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨b, hb, j, hj⟩ := h
  obtain ⟨u, hu, hj'⟩ : ∃ u : ι → ℝ, ∑ i, u i • A i = 0 ∧ 0 < u j := by
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · exact ⟨fun i => -b i, by simp [neg_smul, hb], neg_pos.mpr hneg⟩
    · exact ⟨b, hb, hpos⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ u ⟨j, Finset.mem_univ j⟩
  have ht := hj'.trans_le (hk j (Finset.mem_univ j))
  refine ⟨fun i => (u k)⁻¹ * u i, k, ?_, inv_mul_cancel₀ ht.ne', fun i => ?_⟩
  · simp only [mul_smul, ← Finset.smul_sum, hu, smul_zero]
  · rw [inv_mul_le_iff₀ ht, mul_one]
    exact hk i (Finset.mem_univ i)

-- Eliminating one coefficient preserves the sum and every kernel condition.
private lemma independent {K : Fin N → M4} (A : ι → M4)
    (ha : ∀ i, atom K (A i)) (hs : ∑ i, A i = 1)
    (hmin : ∀ n, frameSize K n → Fintype.card ι ≤ n) : LinearIndependent ℝ A := by
  classical
  by_contra h
  obtain ⟨d, k, hd, hk, hle⟩ := relation h
  let B := fun i => (1 - d i) • A i
  have ht : ∑ i, B i = 1 := by
    simp only [B, sub_smul, one_smul, Finset.sum_sub_distrib, hd, hs, sub_zero]
  have hz : B k = 0 := by simp [B, hk]
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ k) B
  have he : ∑ i : {i // ¬ i ≠ k}, B i.val = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [not_not.mp i.property, hz]
  rw [he, add_zero, ht] at hsum
  have hl := hmin _ ⟨{i // i ≠ k}, inferInstance, fun i => B i.val, rfl,
    fun i => atom_scale (ha _) (sub_nonneg.mpr (hle _)), hsum⟩
  exact (Fintype.card_subtype_lt (p := fun i => i ≠ k) (x := k) (not_not.mpr rfl)).not_ge hl

-- A complex relation on Hermitian matrices splits into two real relations.
private lemma card_bound (A : ι → M4) (ha : ∀ i, (A i)ᴴ = A i)
    (hi : LinearIndependent ℝ A) : Fintype.card ι ≤ 16 := by
  have hre (b : ι → ℂ) (hb : ∑ i, b i • A i = 0) (j : ι) : (b j).re = 0 := by
    have hc := congrArg Matrix.conjTranspose hb
    simp only [conjTranspose_sum, conjTranspose_smul, ha, conjTranspose_zero,
      Complex.star_def] at hc
    have h : ∑ i, (2 * (b i).re) • A i = 0 := by
      have he (i : ι) : (2 * (b i).re) • A i =
          b i • A i + (starRingEnd ℂ) (b i) • A i := by
        rw [← add_smul, Complex.add_conj]
        rfl
      simp only [he, Finset.sum_add_distrib, hb, hc, add_zero]
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hi _ h j)).resolve_left two_ne_zero
  have hli : LinearIndependent ℂ A := by
    rw [Fintype.linearIndependent_iff]
    intro b hb j
    refine Complex.ext (hre b hb j) ?_
    have h := hre (fun i => Complex.I * b i)
      (by simp only [mul_smul, ← Finset.smul_sum, hb, smul_zero]) j
    simpa using h
  simpa [M4, Module.finrank_matrix] using hli.fintype_card_le_finrank

-- Use a surjection to repeat labels and divide each effect among its copies.
private lemma replicate_frame {K : Fin N → M4} (A : ι → M4)
    (ha : ∀ i, atom K (A i)) (hs : ∑ i, A i = 1)
    (hi : LinearIndependent ℝ A) (hc : Fintype.card ι ≤ 16) :
    ∃ (a : Fin 16 → Fin N) (z : Fin 16 → Fin 4 → ℂ),
      (∀ i, z i ≠ 0 ∧ K (a i) * outer (z i) = 0) ∧ ∑ i, outer (z i) = 1 := by
  classical
  have hn : Nonempty ι := by
    by_contra! h
    simp at hs
  have he : Nonempty (ι ↪ Fin 16) := Function.Embedding.nonempty_of_card_le
    (by simpa using hc)
  obtain ⟨e⟩ := he
  let p := Function.invFun e
  have hp : Function.Surjective p := Function.invFun_surjective e.injective
  let s := fun i => Finset.univ.filter (fun j => p j = i)
  let w := fun i => ((s i).card : ℝ)⁻¹
  have hw (i) : 0 < ((s i).card : ℝ) := by
    obtain ⟨j, hj⟩ := hp i
    exact_mod_cast Finset.card_pos.mpr (show (s i).Nonempty from ⟨j, by simp [s, hj]⟩)
  have ht (i : ι) : ∑ j ∈ s i, w (p j) • A (p j) = A i := by
    calc
      _ = ∑ _j ∈ s i, w i • A i := Finset.sum_congr rfl fun j hj => by
        rw [(Finset.mem_filter.mp hj).2]
      _ = A i := by
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          show ((s i).card : ℝ) * w i = 1 from mul_inv_cancel₀ (hw i).ne', one_smul]
  have hsum : ∑ j, w (p j) • A (p j) = 1 := by
    rw [← Finset.sum_fiberwise Finset.univ p]
    exact (Finset.sum_congr rfl fun i _ => ht i).trans hs
  have ha' (j) : atom K (w (p j) • A (p j)) :=
    atom_scale (ha _) (inv_nonneg.mpr (hw _).le)
  unfold atom at ha'
  choose a z hz hk using ha'
  refine ⟨a, z, fun j => ⟨?_, by rw [← hz]; exact hk j⟩, ?_⟩
  · intro h
    have hh := hz j
    rw [h, show outer 0 = 0 by simp [outer]] at hh
    exact (smul_ne_zero (inv_pos.mpr (hw _)).ne' (hi.ne_zero (p j))) hh
  · simpa only [← hz] using hsum

private lemma compress {K : Fin N → M4} (h : ∃ n, frameSize K n) :
    ∃ (a : Fin 16 → Fin N) (z : Fin 16 → Fin 4 → ℂ),
      (∀ i, z i ≠ 0 ∧ K (a i) * outer (z i) = 0) ∧ ∑ i, outer (z i) = 1 := by
  classical
  obtain ⟨ι, inst, A, hn, ha, hs⟩ := Nat.find_spec h
  have hi := independent A ha hs (fun _ hn' => hn.le.trans (Nat.find_min' h hn'))
  refine replicate_frame A ha hs hi (card_bound A ?_ hi)
  intro i
  obtain ⟨_, x, hx, _⟩ := ha i
  rw [hx]
  exact (posSemidef_vecMulVec_self_star x).isHermitian.eq

end HesseSupport

open HesseSupport

theorem OMA.solution : OMA.R_flagged_hesse_ququart_projective_simulability_R2.H3 := by
  intro N hN f
  obtain ⟨E, he, hb⟩ := attain hN f
  obtain ⟨g, hg, hd⟩ := extend_gap f (f E) hb
  obtain ⟨K, hk, ht⟩ := tuple_form g hg
  have eqn (r : ℝ) (M : Fin N → M4) (hm : ∀ i, (M i)ᴴ = M i)
      (hs : ∑ i, M i = (r : ℂ) • (1 : M4)) :
      f M + ∑ i, (K i * M i).trace.re = r * f E := by
    rw [← ht M hm, hd M (funext hm) r hs]
    abel
  have hz := eqn 1 E (fun i => (he.1 i).isHermitian.eq) (by simp [he.2])
  rw [one_mul, add_eq_left] at hz
  obtain ⟨a, z, hc, hs⟩ := compress (initial_frame K E hk he hz)
  exact ⟨f E, K, a, z, hb, eqn, hk, hc, hs⟩

