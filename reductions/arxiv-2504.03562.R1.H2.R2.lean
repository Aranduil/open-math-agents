import OMAReductions.R_arxiv_2504_03562_R1
import Mathlib

-- Credit: @kumagi
/-!
# Qualitative preservation suffices for uniform Bessel extension estimates
Source: E. J. Straube, https://arxiv.org/abs/2504.03562, §5.

Keep both extensions and both Bessel images in a closed linear subspace.
The first image is a free variable, even for fractional s. Open mapping
then gives a simultaneous choice of extensions with controlled norm.
No minimizing extension or choice of a linear Sobolev extension is required.
-/

namespace OMA.R_arxiv_2504_03562_R1_H2_R2

open Set MeasureTheory OMA.S_arxiv_2504_03562
open scoped ContDiff SchwartzMap ComplexConjugate

/-- The order-zero theory. The operator on ambient data may discard all
degrees except q, solve on Ω, and extend the result by zero. The second
clause asks for uniqueness on Ω only, independently of representatives. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    pseudoconvex Ω → ∀ q : ℕ, 1 ≤ q → q ≤ n →
    ∃ T : (Finset (Fin n) → AmbientL2 n) →L[ℂ] (Finset (Fin n) → AmbientL2 n),
      (∀ g : Finset (Fin n) → AmbientL2 n, neumannSolution Ω q (fun J => if J.card = q then ⇑(g J) else 0)
        (fun J => ⇑(T g J))) ∧
      ∀ (g : Finset (Fin n) → AmbientL2 n) (f u : Form n), squareIntegrableForm Ω q f →
        (∀ J, (g J : AmbientL2 n) =ᵐ[volume.restrict Ω] f J) →
        neumannSolution Ω q f u → ∀ J, T g J =ᵐ[volume.restrict Ω] u J

/-- Qualitative preservation at strictly positive orders, only on the
degree-q coefficients. One can choose the extensions separately. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    pseudoconvex Ω → dfIndexOne Ω → ∀ q : ℕ, 1 ≤ q → q ≤ n → ∀ s : ℝ, 0 < s →
      ∀ (g : Finset (Fin n) → AmbientL2 n),
        (∀ J, J.card = q → TemperedDistribution.MemSobolev s 2 (g J : 𝓢'(E n, ℂ))) →
        ∀ u : Form n, neumannSolution Ω q (fun J => if J.card = q then ⇑(g J) else 0) u →
          ∀ J, J.card = q → ∃ w : AmbientL2 n,
            (w =ᵐ[volume.restrict Ω] u J) ∧ TemperedDistribution.MemSobolev s 2 (w : 𝓢'(E n, ℂ))

/-- A lifting lemma for two continuous equations in a Hausdorff target
and a compatibility condition in a normed space. The projection need
not be injective. -/
theorem bounded_lifts {X D Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [AddCommGroup D] [Module ℂ D] [TopologicalSpace D] [T2Space D]
    (A B : X →L[ℂ] D) (R T : X →L[ℂ] Y)
    (surj : ∀ h, ∃ g k w, A g = B h ∧ A w = B k ∧ R w = T g) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, ∃ g k w, A g = B h ∧ A w = B k ∧ R w = T g ∧ ‖k‖ ≤ C * ‖h‖ := by
  let V : Submodule ℂ (X × X × X × X) :=
    { carrier := {p | A p.2.1 = B p.1 ∧ A p.2.2.2 = B p.2.2.1 ∧ R p.2.2.2 = T p.2.1}
      zero_mem' := by simp
      add_mem' := by
        rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
        simp [map_add,hx,hx',hx'',hy,hy',hy'']
      smul_mem' := by
        rintro c x ⟨hx,hx',hx''⟩
        simp [map_smul,hx,hx',hx''] }
  have hc : IsClosed (V : Set (X × X × X × X)) := by
    change IsClosed ({p : X × X × X × X | A p.2.1 = B p.1} ∩
      ({p | A p.2.2.2 = B p.2.2.1} ∩ {p | R p.2.2.2 = T p.2.1}))
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  let : CompleteSpace V := hc.completeSpace_coe
  let P : V →L[ℂ] X := (ContinuousLinearMap.fst ℂ X (X × X × X)).comp V.subtypeL
  have hs : Function.Surjective P := by
    intro h
    obtain ⟨g,k,w,hh⟩ := surj h
    exact ⟨⟨(h,g,k,w),hh⟩,rfl⟩
  obtain ⟨C,hC,hpre⟩ := P.exists_preimage_norm_le hs
  refine ⟨C,hC,fun h => ?_⟩
  obtain ⟨⟨⟨a,g,k,w⟩,ha⟩,he,hl⟩ := hpre h
  change a = h at he
  subst a
  exact ⟨g,k,w,ha.1,ha.2.1,ha.2.2,
    (norm_fst_le (k,w)).trans ((norm_snd_le (g,k,w)).trans ((norm_snd_le (h,g,k,w)).trans hl))⟩

variable {n : ℕ}

/-- The negative Bessel multiplier of an L² vector has an L² representative.
This is exactly where the sign restriction on s is used. -/
theorem invert_image (s : ℝ) (hs : 0 ≤ s) (h : AmbientL2 n) :
    ∃ g : AmbientL2 n, TemperedDistribution.besselPotential (E n) ℂ s
      (g : 𝓢'(E n, ℂ)) = (h : 𝓢'(E n, ℂ)) := by
  have hm : TemperedDistribution.MemSobolev s 2
      (TemperedDistribution.besselPotential (E n) ℂ (-s) (h : 𝓢'(E n, ℂ))) := by
    rw [TemperedDistribution.memSobolev_besselPotential_iff, neg_add_cancel,
      TemperedDistribution.memSobolev_zero_iff]
    exact ⟨h,rfl⟩
  obtain ⟨g,hg⟩ := TemperedDistribution.memSobolev_zero_iff.mp (hm.mono hs)
  exact ⟨g,(TemperedDistribution.besselPotential_neg_apply_eq_iff s _ _).mp hg⟩

theorem image_inj (s : ℝ) {f g : AmbientL2 n}
    (h : TemperedDistribution.besselPotential (E n) ℂ s (f : 𝓢'(E n, ℂ)) =
      TemperedDistribution.besselPotential (E n) ℂ s (g : 𝓢'(E n, ℂ))) : f = g := by
  have hi : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure (E n)) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hi
  have he := congrArg (TemperedDistribution.besselPotential (E n) ℂ (-s)) h
  simpa only [Lp.toTemperedDistributionCLM_apply,
    TemperedDistribution.besselPotential_besselPotential_apply, add_neg_cancel,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] using he

theorem restrict_eq (Ω : Set (E n)) (f g : AmbientL2 n) :
    LpToLpRestrictCLM (E n) ℂ ℂ volume 2 Ω f = LpToLpRestrictCLM (E n) ℂ ℂ volume 2 Ω g ↔
    f =ᵐ[volume.restrict Ω] g := by
  have hf := LpToLpRestrictCLM_coeFn ℂ Ω f
  have hg := LpToLpRestrictCLM_coeFn ℂ Ω g
  constructor
  · intro he
    rw [he] at hf
    exact hf.symm.trans hg
  · intro h
    exact Lp.ext (hf.trans (h.trans hg.symm))

/-- A bounded ambient operator which preserves the space of restrictions
qualitatively has a uniform lifting estimate in the coefficient sup norm. -/
theorem uniform_lift (Ω : Set (E n)) (s : ℝ) (hs : 0 ≤ s)
    (T : (Finset (Fin n) → AmbientL2 n) →L[ℂ] (Finset (Fin n) → AmbientL2 n))
    (pres : ∀ g h : Finset (Fin n) → AmbientL2 n,
      (∀ J, TemperedDistribution.besselPotential (E n) ℂ s (g J : 𝓢'(E n, ℂ)) =
        (h J : 𝓢'(E n, ℂ))) → ∃ b, sobolevBound Ω s (fun J => ⇑(T g J)) b) :
    ∃ C : ℝ, 0 < C ∧ ∀ g h : Finset (Fin n) → AmbientL2 n,
      (∀ J, TemperedDistribution.besselPotential (E n) ℂ s (g J : 𝓢'(E n, ℂ)) =
        (h J : 𝓢'(E n, ℂ))) →
      ∃ w k : Finset (Fin n) → AmbientL2 n, ‖k‖ ≤ C * ‖h‖ ∧
        ∀ J, (w J =ᵐ[volume.restrict Ω] T g J) ∧
          TemperedDistribution.besselPotential (E n) ℂ s (w J : 𝓢'(E n, ℂ)) =
            (k J : 𝓢'(E n, ℂ)) := by
  let X := Finset (Fin n) → AmbientL2 n
  let D := Finset (Fin n) → 𝓢'(E n, ℂ)
  let Y := Finset (Fin n) → Lp ℂ 2 (volume.restrict Ω)
  let i := Lp.toTemperedDistributionCLM ℂ (volume : Measure (E n)) 2
  let π := fun J : Finset (Fin n) => ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Finset (Fin n) => AmbientL2 n) J
  let A : X →L[ℂ] D := ContinuousLinearMap.pi fun J =>
    (TemperedDistribution.besselPotential (E n) ℂ s).comp (i.comp (π J))
  let B : X →L[ℂ] D := ContinuousLinearMap.pi fun J => i.comp (π J)
  let R : X →L[ℂ] Y := ContinuousLinearMap.pi fun J =>
    (LpToLpRestrictCLM (E n) ℂ ℂ volume 2 Ω).comp (π J)
  have surj (h : X) : ∃ g k w, A g = B h ∧ A w = B k ∧ R w = R.comp T g := by
    choose g hg using fun J => invert_image s hs (h J)
    obtain ⟨_,w,k,hw,_⟩ := pres g h hg
    exact ⟨g,k,w,funext hg,funext (fun J => (hw J).2),
      funext (fun J => (restrict_eq Ω _ _).mpr (hw J).1)⟩
  obtain ⟨C,hC,hl⟩ := bounded_lifts A B R (R.comp T) surj
  refine ⟨C,hC,fun g h hgh => ?_⟩
  obtain ⟨g',k,w,hg',hw,he,hk⟩ := hl h
  have eg : g' = g := by
    funext J
    exact image_inj s ((congrFun hg' J).trans (hgh J).symm)
  subst g'
  exact ⟨w,k,hk,fun J => ⟨(restrict_eq Ω _ _).mp (congrFun he J), congrFun hw J⟩⟩

/-- Conversion between the product norm used for open mapping and the
sum of squares used in the statement. -/
theorem coeff_bounds {ι F : Type} [Fintype ι] [NormedAddCommGroup F] (h k : ι → F)
    (C B : ℝ) (hC : 0 < C) (hB : 0 < B) (hb : ∑ j, ‖h j‖^2 ≤ B^2)
    (hk : ‖k‖ ≤ C * ‖h‖) :
    ∑ j, ‖k j‖^2 ≤ (Real.sqrt (Fintype.card ι) * C * B)^2 := by
  have hh : ‖h‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hB.le).mpr
    intro j
    have hj : ‖h j‖^2 ≤ ∑ i, ‖h i‖^2 :=
      Finset.single_le_sum (f := fun i => ‖h i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith
  calc
    _ ≤ ∑ _j : ι, (C*B)^2 := by
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm k j).trans
        (hk.trans (mul_le_mul_of_nonneg_left hh hC.le))) _
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, mul_pow (Real.sqrt _) (C * B),
        Real.sq_sqrt (by positivity)]

theorem has_bound {s : ℝ} (Ω : Set (E n)) (g h : Finset (Fin n) → AmbientL2 n)
    (hg : ∀ J, TemperedDistribution.besselPotential (E n) ℂ s (g J : 𝓢'(E n, ℂ)) =
      (h J : 𝓢'(E n, ℂ))) :
    ∃ B, sobolevBound Ω s (fun J => ⇑(g J)) B :=
  ⟨Real.sqrt (∑ J, ‖h J‖^2),g,h,fun J => ⟨Filter.EventuallyEq.rfl,hg J⟩,
    le_of_eq (Real.sq_sqrt (by positivity)).symm⟩

theorem main : H1 → H2 → OMA.R_arxiv_2504_03562_R1.H2 := by
  intro l2 qual n hn Ω ho hc hb hp hdf q hq hqn s hs
  obtain ⟨T,sol,uniq⟩ := l2 n hn Ω ho hc hb hp q hq hqn
  have pres (g h : Finset (Fin n) → AmbientL2 n)
      (hg : ∀ J, TemperedDistribution.besselPotential (E n) ℂ s (g J : 𝓢'(E n, ℂ)) =
        (h J : 𝓢'(E n, ℂ))) : ∃ b, sobolevBound Ω s (fun J => ⇑(T g J)) b := by
    rcases hs.eq_or_lt with he|hpos
    · subst s
      exact has_bound Ω (T g) (T g) (by simp)
    have extend := qual n hn Ω ho hc hb hp hdf q hq hqn s hpos g
      (fun J _ => ⟨h J,hg J⟩) _ (sol g)
    have allJ (J : Finset (Fin n)) : ∃ w k : AmbientL2 n,
        (w =ᵐ[volume.restrict Ω] T g J) ∧
        TemperedDistribution.besselPotential (E n) ℂ s (w : 𝓢'(E n, ℂ)) =
          (k : 𝓢'(E n, ℂ)) := by
      by_cases hj : J.card = q
      · obtain ⟨w,hw,k,hk⟩ := extend J hj
        exact ⟨w,k,hw,hk⟩
      · obtain ⟨du,au,hd,_,_⟩ := sol g
        refine ⟨0,0,?_,?_⟩
        · have hz : T g J =ᵐ[volume.restrict Ω] (0 : E n → ℂ) := hd.1.2 J hj
          have hzero : (0 : AmbientL2 n) =ᵐ[volume.restrict Ω] (0 : E n → ℂ) :=
            ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 volume)
          exact hzero.trans hz.symm
        · simp only [← Lp.toTemperedDistributionCLM_apply,map_zero]
    choose w k hw using allJ
    exact ⟨Real.sqrt (∑ J, ‖k J‖^2),w,k,hw,le_of_eq (Real.sq_sqrt (by positivity)).symm⟩
  obtain ⟨C,hC,hl⟩ := uniform_lift Ω s hs T pres
  refine ⟨Real.sqrt (Fintype.card (Finset (Fin n))) * C,by positivity,?_⟩
  rintro f B hf hB ⟨g,h,hg,hh⟩ u hu
  obtain ⟨w,k,hk,hw⟩ := hl g h (fun J => (hg J).2)
  have he := uniq g f u hf (fun J => (hg J).1) hu
  exact ⟨w,k,fun J => ⟨(hw J).1.trans (he J),(hw J).2⟩,coeff_bounds h k C B hC hB hh hk⟩

end OMA.R_arxiv_2504_03562_R1_H2_R2
