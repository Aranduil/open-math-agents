import OMAReductions.R_mo_347021_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Global part of the argument in Hajir–Maire, arXiv:math/0112319,
-- Corollary 7.7. For any finite Galois layer E/K ramified at q,
-- the extension of q divides the square of the relative different.

open NumberField Module AlgEquiv OMA.S_mo_347021
namespace RootDiscriminantBound

variable (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E]

theorem divides_different_sq (q : Ideal (𝓞 K)) [q.IsMaximal] (hq : q ≠ ⊥)
    (hr : 1 < q.ramificationIdxIn (𝓞 E)) :
    q.map (algebraMap (𝓞 K) (𝓞 E)) ∣ (differentIdeal (𝓞 K) (𝓞 E)) ^ 2 := by
  have hu : q.map (algebraMap (𝓞 K) (𝓞 E)) ≠ 0 := Ideal.map_ne_bot_of_ne_bot hq
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hu]
  intro Q prime
  by_cases hd : Q ∣ q.map (algebraMap (𝓞 K) (𝓞 E))
  · have hQ : Q.IsPrime := (Ideal.prime_iff_isPrime prime.ne_zero).mp prime
    have : Q.LiesOver q := (Ideal.liesOver_iff_dvd_map hQ.ne_top).mpr hd
    have hf := FiniteMultiplicity.of_not_isUnit prime.not_isUnit hu
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx q Q Gal(E/K),
      Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity q Q hu] at hr
    rw [hf.emultiplicity_eq_multiplicity, ← pow_dvd_iff_le_emultiplicity]
    let m := multiplicity Q (q.map (algebraMap (𝓞 K) (𝓞 E)))
    have h := pow_sub_one_dvd_differentIdeal (𝓞 K) Q m hq
      (hf.pow_dvd_iff_le_multiplicity.mpr le_rfl)
    have hm : m ≤ (m - 1) * 2 := by change 1 < m at hr; omega
    exact (pow_dvd_pow Q hm).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h 2)
  · exact (not_lt.mp (mt dvd_iff_emultiplicity_pos.mp hd)).trans zero_le

theorem norm_le_discr_sq (q : Ideal (𝓞 K)) [q.IsMaximal] (hq : q ≠ ⊥)
    (hr : 1 < q.ramificationIdxIn (𝓞 E)) :
    q.absNorm ^ finrank K E ≤ (discr E).natAbs ^ 2 := by
  have hd : Ideal.absNorm (q.map (algebraMap (𝓞 K) (𝓞 E))) ∣ Ideal.absNorm ((differentIdeal (𝓞 K) (𝓞 E)) ^ 2) :=
    map_dvd Ideal.absNorm (divides_different_sq K E q hq hr)
  rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E, map_pow] at hd
  refine Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr (discr_ne_zero E)) 2) (hd.trans ?_)
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E),mul_pow]
  exact dvd_mul_right _ _

theorem rd_pow : rootDiscriminant E ^ finrank ℚ E = ((discr E).natAbs : ℝ) := by
  have h : (finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := E)).ne'
  change (|(discr E : ℝ)| ^ (1 / (finrank ℚ E : ℝ))) ^ finrank ℚ E = _
  rw [← Real.rpow_mul_natCast (abs_nonneg _), one_div, inv_mul_cancel₀ h, Real.rpow_one]
  norm_cast
  exact congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs (discr E)).symm

theorem norm_le (q : Ideal (𝓞 K)) [q.IsMaximal] (hq : q ≠ ⊥)
    (hr : 1 < q.ramificationIdxIn (𝓞 E)) (B : ℝ) (bound : rootDiscriminant E ≤ B) :
    (q.absNorm : ℝ) ≤ B ^ (finrank ℚ K * 2) := by
  have he : 0 ≤ rootDiscriminant E := Real.rpow_nonneg (abs_nonneg _) _
  have hb : 0 ≤ B := he.trans bound
  apply le_of_pow_le_pow_left₀ (finrank_pos (R := K) (M := E)).ne' (by positivity)
  calc
    _ ≤ ((discr E).natAbs : ℝ) ^ 2 := by exact_mod_cast norm_le_discr_sq K E q hq hr
    _ = (rootDiscriminant E ^ finrank ℚ E) ^ 2 := by rw [rd_pow]
    _ ≤ (B ^ finrank ℚ E) ^ 2 := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_mul, ← finrank_mul_finrank ℚ K E, mul_right_comm]


-- Restriction of inertia follows from functoriality on the ring of integers,
-- as in constantterm/gln (Apache-2.0), Reciprocity/FontaineMazur/Comparison/
-- Ramification/Inertia.lean, lines 53–63.
theorem inertia_idx [FiniteDimensional K E] [Algebra E (AlgebraicClosure K)]
    [IsScalarTower K E (AlgebraicClosure K)] (q : Ideal (𝓞 K)) [q.IsMaximal]
    (Q : Ideal (𝓞 (AlgebraicClosure K))) [Q.IsMaximal] [Q.LiesOver q]
    (σ : Gal(AlgebraicClosure K/K)) (hi : σ ∈ Q.inertia Gal(AlgebraicClosure K/K))
    (hne : restrictNormalHom E σ ≠ 1) :
    1 < q.ramificationIdxIn (𝓞 E) := by
  let P := Q.under (𝓞 E)
  have : P.LiesOver q := Ideal.LiesOver.tower_bot Q P q
  have hτ : restrictNormalHom E σ ∈ P.inertia Gal(E/K) := by
    intro x
    change algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) (restrictNormalHom E σ • x - x) ∈ Q
    have hres : algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) (restrictNormalHom E σ • x) =
        σ • algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) x :=
      RingOfIntegers.ext (restrictNormal_commutes σ E x)
    rw [map_sub,hres]
    exact hi _
  rw [← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) q P]
  exact Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨_,hτ⟩,1,fun e => hne (congrArg Subtype.val e)⟩⟩

omit [NumberField K] in
theorem finite_layer {L : Type} [Field L] [Algebra K L] [IsGalois K L]
    [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
    (σ : Gal(AlgebraicClosure K/K)) (hne : restrictNormalHom L σ ≠ 1) :
    ∃ E : FiniteGaloisIntermediateField K L, restrictNormalHom E σ ≠ 1 := by
  by_contra! h
  refine hne (AlgEquiv.ext fun x => ?_)
  let F := FiniteGaloisIntermediateField.adjoin K {x}
  let t : F := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {x} (Set.mem_singleton x)⟩
  apply (algebraMap L (AlgebraicClosure K)).injective
  refine (restrictNormal_commutes σ L x).trans ?_
  have hx : algebraMap F (AlgebraicClosure K) t = algebraMap L (AlgebraicClosure K) x :=
    IsScalarTower.algebraMap_apply F L (AlgebraicClosure K) t
  rw [← hx, ← restrictNormal_commutes σ F t]
  change algebraMap F (AlgebraicClosure K) (restrictNormalHom F σ t) = _
  rw [h F]
  exact hx

end RootDiscriminantBound

open RootDiscriminantBound

theorem OMA.solution : OMA.R_mo_347021_R1.H3 := by
  intro K L _ _ _ _ _ _ _ B bound
  refine (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌈B ^ (finrank ℚ K * 2)⌉₊).subset ?_
  rintro q ⟨Q,hQ,hq,σ,hσ,hn⟩
  change q.absNorm ≤ _
  by_cases hb : q = ⊥
  · simp [hb]
  have : q.IsMaximal := Ideal.IsMaximal.of_isMaximal_liesOver Q q
  obtain ⟨F,hF⟩ := finite_layer K σ hn
  have : NumberField F := NumberField.of_module_finite K F
  have h := inertia_idx K F q Q σ hσ hF
  have hp := norm_le K F q hb h B (bound F.toIntermediateField)
  exact Nat.cast_le (α := ℝ) |>.mp (hp.trans (Nat.le_ceil _))
