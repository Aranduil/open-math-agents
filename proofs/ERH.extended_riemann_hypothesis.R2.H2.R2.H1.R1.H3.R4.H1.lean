import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R4
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros

/-
# Local Pole Extraction for Truncated Odd Logarithmic Moments of Primitive Dirichlet L-Functions

Proves `OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R4.H1`:
for any primitive Dirichlet character `χ` of modulus `q ≥ 3` and center `c = 2 + i t`,
the truncated odd logarithmic moments `M n` of `χ.LFunction` match the pole sum
`-∑ i, (((3/2) / (c - ρ i))^2)^(n+1)` over the zeros `ρ i` in `closedBall c (3/2)`
(repeated according to multiplicity) up to a uniform constant `C`.

1. **Zero factorization on compact disks:** By compactness and the identity theorem, an
   entire function `F` with `F c ≠ 0` has finitely many zeros in `closedBall c 2`;
   repeated `dslope` division yields `F s = (∏ i : Fin d, (s - ρ i)) * H s` with
   `H` entire and nonvanishing on `closedBall c R` for some `3/2 < R < 2`.
2. **Logarithmic derivative & Cauchy estimate:** Expanding `-(F'/F)(c - z)` near `z = 0`
   via `LSeries_twist_vonMangoldt_eq` and `LSeries_iteratedDeriv` yields the infinite
   moments `M_∞ n`, while subtracting the simple poles `1 / ((c - ρ i) - z)` leaves
   `-H'(c - z) / H(c - z)` holomorphic on `closedBall 0 R`, bounded by Cauchy's estimate.
3. **Exponential tail bound:** For `K = 2^(16(j+1))` and `Re(c) = 2`, the inequality
   `(log k)^(j+1) / (j+1)! ≤ 2^(j+1) k^(1/2)` and telescoping `∑_{k>K} k^(-3/2) ≤ 2 K^(-1/2)`
   show `‖M n - M_∞ n‖ ≤ 1` for all `n`.

Author: Xavier Butler (with AI research assistance).
-/

namespace ERHLocalPoleExtractionH1Aux

open Filter Topology Metric Complex
open scoped Classical

/- Part 1: Primitive Dirichlet character of modulus `q ≥ 3` is nontrivial. -/

private lemma ne_one_of_isPrimitive_ge_three {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  subst h1
  have h1c : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
  have hcond : (1 : DirichletCharacter ℂ q).conductor = q := hχ
  omega

/- Part 2: Finiteness of zeros and repeated `dslope` factorization for entire functions. -/

private lemma finite_zeros_in_closedBall {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℂ} (hc : F c ≠ 0) (r : ℝ) :
    {s ∈ closedBall c r | F s = 0}.Finite := by
  by_contra hinf
  have hsub : {s ∈ closedBall c r | F s = 0} ⊆ closedBall c r := fun _ hs => hs.1
  obtain ⟨z₀, _, hz₀_acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall c r) hsub
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hz₀_acc
    exact hz₀_acc.mono fun z hz => hz.2
  have hana : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF.analyticAt z
  have hzero : Set.EqOn F 0 Set.univ :=
    hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ z₀) hfreq
  exact hc (hzero (Set.mem_univ c))

private lemma analyticOrderAt_ne_top_of_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℂ} (hc : F c ≠ 0) (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  intro htop
  have hana : AnalyticOnNhd ℂ F Set.univ := fun w _ => hF.analyticAt w
  have hev : ∀ᶠ w in 𝓝 z, F w = 0 := analyticOrderAt_eq_top.mp htop
  have hzero : Set.EqOn F 0 Set.univ :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) hev
  exact hc (hzero (Set.mem_univ c))

private lemma dslope_entire_of_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z₀ : ℂ) :
    Differentiable ℂ (dslope F z₀) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (Filter.univ_mem)).mpr hF.differentiableOn

private lemma analyticOrderNatAt_dslope_self {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c z₀ : ℂ} (hc : F c ≠ 0) (hz₀ : F z₀ = 0) :
    analyticOrderNatAt (dslope F z₀) z₀ + 1 = analyticOrderNatAt F z₀ := by
  have hG : Differentiable ℂ (dslope F z₀) := dslope_entire_of_entire hF z₀
  have hmul_eq : F = (fun s => s - z₀) * dslope F z₀ := by
    funext s
    exact (sub_smul_dslope_of_zero hz₀ s).symm
  have hord : analyticOrderAt F z₀ = 1 + analyticOrderAt (dslope F z₀) z₀ := by
    conv_lhs => rw [hmul_eq]
    have ha1 : AnalyticAt ℂ (fun s => s - z₀) z₀ := analyticAt_id.sub analyticAt_const
    rw [analyticOrderAt_mul ha1 (hG.analyticAt z₀), analyticOrderAt_id_sub_const_self]
  have hne : analyticOrderAt (dslope F z₀) z₀ ≠ ⊤ := by
    have hGc : dslope F z₀ c ≠ 0 := by
      intro h0
      have := sub_smul_dslope_of_zero hz₀ c
      rw [h0, smul_zero] at this
      exact hc this.symm
    exact analyticOrderAt_ne_top_of_entire hG hGc z₀
  unfold analyticOrderNatAt
  rw [hord, ENat.toNat_add (by simp) hne]
  simp [add_comm]

private lemma analyticOrderNatAt_dslope_of_ne {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {z₀ w : ℂ} (hz₀ : F z₀ = 0) (hw : w ≠ z₀) :
    analyticOrderNatAt (dslope F z₀) w = analyticOrderNatAt F w := by
  have hG : Differentiable ℂ (dslope F z₀) := dslope_entire_of_entire hF z₀
  have hmul_eq : F = (fun s => s - z₀) * dslope F z₀ := by
    funext s
    exact (sub_smul_dslope_of_zero hz₀ s).symm
  have hord : analyticOrderAt F w = analyticOrderAt (dslope F z₀) w := by
    conv_lhs => rw [hmul_eq]
    have ha1 : AnalyticAt ℂ (fun s => s - z₀) w := analyticAt_id.sub analyticAt_const
    rw [analyticOrderAt_mul ha1 (hG.analyticAt w), analyticOrderAt_id_sub_const_of_ne hw, zero_add]
  unfold analyticOrderNatAt
  rw [hord]

private lemma totalOrder_dslope_lt {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c z₀ : ℂ} (hc : F c ≠ 0) (hz₀_mem : z₀ ∈ closedBall c (3 / 2 : ℝ)) (hz₀ : F z₀ = 0) :
    let Z1 := (finite_zeros_in_closedBall hF hc (3 / 2)).toFinset
    let G := dslope F z₀
    have hG : Differentiable ℂ G := dslope_entire_of_entire hF z₀
    have hGc : G c ≠ 0 := by
      intro h0
      dsimp only [G] at h0
      have := sub_smul_dslope_of_zero hz₀ c
      rw [h0, smul_zero] at this
      exact hc this.symm
    let Z2 := (finite_zeros_in_closedBall hG hGc (3 / 2)).toFinset
    ∑ z ∈ Z2, analyticOrderNatAt G z < ∑ z ∈ Z1, analyticOrderNatAt F z := by
  intro Z1 G hG hGc Z2
  have hZ2_sub : Z2 ⊆ Z1 := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw ⊢
    refine ⟨hw.1, ?_⟩
    have hw0 : dslope F z₀ w = 0 := hw.2
    have := sub_smul_dslope_of_zero hz₀ w
    rw [hw0, smul_zero] at this
    exact this.symm
  have hsum_le : ∑ z ∈ Z2, analyticOrderNatAt G z ≤ ∑ z ∈ Z1, analyticOrderNatAt G z :=
    Finset.sum_le_sum_of_subset hZ2_sub
  have hz₀_in : z₀ ∈ Z1 := (Set.Finite.mem_toFinset _).mpr ⟨hz₀_mem, hz₀⟩
  have hsplit1 : ∑ z ∈ Z1, analyticOrderNatAt G z =
      analyticOrderNatAt G z₀ + ∑ z ∈ Z1.erase z₀, analyticOrderNatAt G z :=
    (Finset.add_sum_erase Z1 _ hz₀_in).symm
  have hsplit2 : ∑ z ∈ Z1, analyticOrderNatAt F z =
      analyticOrderNatAt F z₀ + ∑ z ∈ Z1.erase z₀, analyticOrderNatAt F z :=
    (Finset.add_sum_erase Z1 _ hz₀_in).symm
  have herase : ∑ z ∈ Z1.erase z₀, analyticOrderNatAt G z =
      ∑ z ∈ Z1.erase z₀, analyticOrderNatAt F z := by
    refine Finset.sum_congr rfl fun w hw => ?_
    exact analyticOrderNatAt_dslope_of_ne hF hz₀ (Finset.ne_of_mem_erase hw)
  have hself : analyticOrderNatAt G z₀ + 1 = analyticOrderNatAt F z₀ :=
    analyticOrderNatAt_dslope_self hF hc hz₀
  omega

private lemma factor_zeros_aux (N : ℕ) :
    ∀ (F : ℂ → ℂ) (hF : Differentiable ℂ F) (c : ℂ) (hc : F c ≠ 0),
      (∑ z ∈ (finite_zeros_in_closedBall hF hc (3 / 2)).toFinset, analyticOrderNatAt F z) = N →
      ∃ (d : ℕ) (ρ : Fin d → ℂ) (H : ℂ → ℂ),
        Differentiable ℂ H ∧
        (∀ i, F (ρ i) = 0 ∧ ‖c - ρ i‖ ≤ 3 / 2) ∧
        (∀ s, F s = (∏ i : Fin d, (s - ρ i)) * H s) ∧
        (∀ s ∈ closedBall c (3 / 2), H s ≠ 0) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro F hF c hc hN
    by_cases hnone : ∀ s ∈ closedBall c (3 / 2), F s ≠ 0
    · refine ⟨0, Fin.elim0, F, hF, fun i => Fin.elim0 i, fun s => by simp, hnone⟩
    · push Not at hnone
      obtain ⟨z₀, hz₀_mem, hz₀⟩ := hnone
      let G := dslope F z₀
      have hG : Differentiable ℂ G := dslope_entire_of_entire hF z₀
      have hGc : G c ≠ 0 := by
        intro h0
        dsimp only [G] at h0
        have := sub_smul_dslope_of_zero hz₀ c
        rw [h0, smul_zero] at this
        exact hc this.symm
      have hlt : ∑ z ∈ (finite_zeros_in_closedBall hG hGc (3 / 2)).toFinset,
          analyticOrderNatAt G z < N := by
        rw [← hN]
        exact totalOrder_dslope_lt hF hc hz₀_mem hz₀
      obtain ⟨d, ρ, H, hH, hρ, hfac, hHnz⟩ := ih _ hlt G hG c hGc rfl
      refine ⟨d + 1, Fin.cons z₀ ρ, H, hH, ?_, ?_, hHnz⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · refine ⟨hz₀, ?_⟩
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hz₀_mem
          exact hz₀_mem
        · intro j
          refine ⟨?_, (hρ j).2⟩
          have hρj0 : dslope F z₀ (ρ j) = 0 := (hρ j).1
          have := sub_smul_dslope_of_zero hz₀ (ρ j)
          rw [hρj0, smul_zero] at this
          exact this.symm
      · intro s
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [mul_assoc, ← hfac s]
        exact (sub_smul_dslope_of_zero hz₀ s).symm

private lemma factor_zeros_with_margin {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c : ℂ} (hc : F c ≠ 0) :
    ∃ (d : ℕ) (ρ : Fin d → ℂ) (H : ℂ → ℂ) (R : ℝ),
      Differentiable ℂ H ∧ (3 / 2 : ℝ) < R ∧
      (∀ i, F (ρ i) = 0 ∧ ‖c - ρ i‖ ≤ 3 / 2) ∧
      (∀ s, F s = (∏ i : Fin d, (s - ρ i)) * H s) ∧
      (∀ s ∈ closedBall c R, H s ≠ 0) := by
  obtain ⟨d, ρ, H, hH, hρ, hfac, hHnz⟩ := factor_zeros_aux _ F hF c hc rfl
  have hHc : H c ≠ 0 := hHnz c (mem_closedBall_self (by norm_num))
  let Z2 := (finite_zeros_in_closedBall hH hHc 2).toFinset
  have hZ2_gt : ∀ z ∈ Z2, (3 / 2 : ℝ) < dist z c := by
    intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    by_contra hle
    push Not at hle
    exact hHnz z (mem_closedBall.mpr hle) hz.2
  by_cases hempty : Z2.Nonempty
  · obtain ⟨zmin, hzmin_mem, hzmin_le⟩ := Z2.exists_min_image (fun z => dist z c) hempty
    have hgt : (3 / 2 : ℝ) < dist zmin c := hZ2_gt zmin hzmin_mem
    let R : ℝ := min (7 / 4) ((3 / 2 + dist zmin c) / 2)
    have hR1 : (3 / 2 : ℝ) < R := by
      dsimp only [R]
      exact lt_min (by norm_num) (by linarith)
    have hR2 : R ≤ 2 := by
      dsimp only [R]
      exact le_trans (min_le_left _ _) (by norm_num)
    have hR3 : R < dist zmin c := by
      dsimp only [R]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨d, ρ, H, R, hH, hR1, hρ, hfac, ?_⟩
    intro s hs hHs
    have hsZ2 : s ∈ Z2 := (Set.Finite.mem_toFinset _).mpr
      ⟨mem_closedBall.mpr ((mem_closedBall.mp hs).trans hR2), hHs⟩
    have hle : dist zmin c ≤ dist s c := hzmin_le s hsZ2
    have hsle : dist s c ≤ R := mem_closedBall.mp hs
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    refine ⟨d, ρ, H, 7 / 4, hH, by norm_num, hρ, hfac, ?_⟩
    intro s hs hHs
    have hsZ2 : s ∈ Z2 := (Set.Finite.mem_toFinset _).mpr
      ⟨mem_closedBall.mpr ((mem_closedBall.mp hs).trans (by norm_num)), hHs⟩
    rw [hempty] at hsZ2
    exact Finset.notMem_empty s hsZ2

/- Part 3: Logarithmic derivative of a product and `iteratedDeriv` of `1 / (a - z)` and `g (c - z)`. -/

private lemma logDeriv_mul_eq {f g : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f s) (hg : DifferentiableAt ℂ g s)
    (hf0 : f s ≠ 0) (hg0 : g s ≠ 0) :
    deriv (fun z => f z * g z) s / (f s * g s) = deriv f s / f s + deriv g s / g s := by
  have hd : HasDerivAt (fun z => f z * g z) (deriv f s * g s + f s * deriv g s) s :=
    hf.hasDerivAt.mul hg.hasDerivAt
  rw [hd.deriv]
  field_simp

private lemma logDeriv_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) {s : ℂ}
    (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) s) (h0 : ∀ i ∈ S, f i s ≠ 0) :
    deriv (fun z => ∏ i ∈ S, f i z) s / (∏ i ∈ S, f i s) =
      ∑ i ∈ S, deriv (f i) s / f i s := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hfa : DifferentiableAt ℂ (f a) s := hf a (Finset.mem_insert_self a S)
    have hfa0 : f a s ≠ 0 := h0 a (Finset.mem_insert_self a S)
    have hfS : ∀ i ∈ S, DifferentiableAt ℂ (f i) s :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h0S : ∀ i ∈ S, f i s ≠ 0 :=
      fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hprod_diff : DifferentiableAt ℂ (fun z => ∏ i ∈ S, f i z) s :=
      DifferentiableAt.fun_finsetProd hfS
    have hprod_ne : (∏ i ∈ S, f i s) ≠ 0 := Finset.prod_ne_zero_iff.mpr h0S
    have heq : (fun z => ∏ i ∈ insert a S, f i z) = fun z => f a z * ∏ i ∈ S, f i z := by
      funext z; exact Finset.prod_insert ha
    rw [heq, Finset.prod_insert ha, logDeriv_mul_eq hfa hprod_diff hfa0 hprod_ne,
      ih hfS h0S, Finset.sum_insert ha]

private lemma iteratedDeriv_comp_sub (g : ℂ → ℂ) (c : ℂ) (j : ℕ) :
    ∀ z : ℂ, iteratedDeriv j (fun w => g (c - w)) z = (-1 : ℂ) ^ j * iteratedDeriv j g (c - z) := by
  induction j with
  | zero => intro z; simp
  | succ j ih =>
    intro z
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun w => g (c - w)) =
        fun w => (-1 : ℂ) ^ j * iteratedDeriv j g (c - w) := funext ih
    rw [hfun, deriv_const_mul_field]
    have hchain : deriv (fun w => iteratedDeriv j g (c - w)) z =
        -deriv (iteratedDeriv j g) (c - z) := by
      have h1 := deriv_comp_const_sub (f := iteratedDeriv j g) c z
      simpa using h1
    rw [hchain]
    ring

private lemma iteratedDeriv_inv_sub (a : ℂ) (j : ℕ) :
    ∀ z : ℂ, z ≠ a →
      iteratedDeriv j (fun w => (a - w)⁻¹) z = (j.factorial : ℂ) / (a - z) ^ (j + 1) := by
  induction j with
  | zero =>
    intro z _
    simp [div_eq_mul_inv]
  | succ j ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun w => (a - w)⁻¹) =ᶠ[𝓝 z]
        fun w => (j.factorial : ℂ) / (a - w) ^ (j + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hne : a - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hsub : HasDerivAt (fun w : ℂ => a - w) (-1) z := (hasDerivAt_id z).const_sub a
    have hpow : HasDerivAt (fun w : ℂ => (a - w) ^ (j + 1))
        (((j + 1 : ℕ) : ℂ) * (a - z) ^ j * (-1)) z := hsub.pow (j + 1)
    have hinv : HasDerivAt (fun w : ℂ => ((a - w) ^ (j + 1))⁻¹)
        (-(((j + 1 : ℕ) : ℂ) * (a - z) ^ j * (-1)) / ((a - z) ^ (j + 1)) ^ 2) z :=
      hpow.inv (pow_ne_zero _ hne)
    have hdiv : HasDerivAt (fun w : ℂ => (j.factorial : ℂ) / (a - w) ^ (j + 1))
        ((j.factorial : ℂ) * (-(((j + 1 : ℕ) : ℂ) * (a - z) ^ j * (-1)) /
          ((a - z) ^ (j + 1)) ^ 2)) z := by
      simpa only [div_eq_mul_inv] using hinv.const_mul (j.factorial : ℂ)
    rw [hdiv.deriv, Nat.factorial_succ, Nat.cast_mul]
    have hpow_ne : (a - z) ^ (j + 1) ≠ 0 := pow_ne_zero _ hne
    field_simp
    ring

private lemma iteratedDeriv_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    {z : ℂ} (hdiff : ∀ i ∈ S, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (f i) w) (j : ℕ) :
    iteratedDeriv j (fun w => ∑ i ∈ S, f i w) z = ∑ i ∈ S, iteratedDeriv j (f i) z := by
  have hana : ∀ i ∈ S, AnalyticAt ℂ (f i) z := by
    intro i hi
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.eventually_nhds_iff.mp (hdiff i hi)
    have hdo : DifferentiableOn ℂ (f i) U := fun w hw => (hU_sub w hw).differentiableWithinAt
    exact hdo.analyticAt (hU_open.mem_nhds hzU)
  have hcont : ∀ i ∈ S, ContDiffAt ℂ (j : WithTop ℕ∞) (f i) z := fun i hi =>
    (hana i hi).contDiffAt (n := (j : WithTop ℕ∞))
  have heq : (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, f i := by funext w; simp
  rw [heq]
  exact iteratedDeriv_sum (I := S) (f := f) (n := j) hcont

private lemma iteratedDeriv_add_of_nhds {f g : ℂ → ℂ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) (hg : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w) (j : ℕ) :
    iteratedDeriv j (fun w => f w + g w) z = iteratedDeriv j f z + iteratedDeriv j g z := by
  have hfa : AnalyticAt ℂ f z := by
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.eventually_nhds_iff.mp hf
    have hdo : DifferentiableOn ℂ f U := fun w hw => (hU_sub w hw).differentiableWithinAt
    exact hdo.analyticAt (hU_open.mem_nhds hzU)
  have hga : AnalyticAt ℂ g z := by
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.eventually_nhds_iff.mp hg
    have hdo : DifferentiableOn ℂ g U := fun w hw => (hU_sub w hw).differentiableWithinAt
    exact hdo.analyticAt (hU_open.mem_nhds hzU)
  exact iteratedDeriv_add (hfa.contDiffAt (n := (j : WithTop ℕ∞)))
    (hga.contDiffAt (n := (j : WithTop ℕ∞)))

/- Part 4: Exponential tail bound for truncated `LSeries` of `logMul^[j] (↗χ * ↗Λ)` at `Re(c) = 2`. -/

private lemma logMul_iterate_apply (f : ℕ → ℂ) (j n : ℕ) :
    (LSeries.logMul^[j] f) n = (Complex.log n) ^ j * f n := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, LSeries.logMul, pow_succ]
    ring

private lemma inv_rpow_three_halves_le_telescope {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ ≤
      2 * ((((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ - ((k : ℝ) ^ ((1 : ℝ) / 2))⁻¹) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    positivity
  have hsub : ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) = 1 := by
    have : (k - 1 : ℕ) + 1 = k := by omega
    have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast this
    linarith
  have hsq1 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have hsq0 : Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = ((k - 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
  have hdiff : Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) =
      1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
    have hden : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [hsq1, hsq0, hsub]
  have hr1 : ((k : ℝ) ^ ((1 : ℝ) / 2)) = Real.sqrt (k : ℝ) := (Real.sqrt_eq_rpow _).symm
  have hr0 : (((k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) = Real.sqrt ((k - 1 : ℕ) : ℝ) :=
    (Real.sqrt_eq_rpow _).symm
  have hr3 : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * Real.sqrt (k : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hr1, hr0, hr3]
  have hs0_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
  have hs1_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hs_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hlhs : ((Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (k : ℝ))⁻¹) =
      (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
        (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
    field_simp
  rw [hlhs, hdiff]
  have hden_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by positivity
  have hden_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    have h1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      nlinarith [hsq1]
    have h2 : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      linarith
    nlinarith [mul_nonneg hs0_pos.le hs1_pos.le]
  have hgoal : (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      2 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    linarith
  have hrew : 2 * (1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) /
      (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ))) =
      2 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
    field_simp
  rw [hrew, ← one_div]
  exact hgoal

private lemma tsum_tail_inv_rpow_three_halves_le (K : ℕ) (hK : 1 ≤ K) :
    (∑' k : ℕ, if K < k then ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ else 0) ≤
      2 / Real.sqrt (K : ℝ) := by
  let a : ℕ → ℝ := fun k => if K < k then ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ else 0
  have ha_nonneg : ∀ k, 0 ≤ a k := by
    intro k; dsimp only [a]; split_ifs <;> positivity
  have ha_summable : Summable a := by
    have hbase : Summable (fun k : ℕ => ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
      simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    exact hbase.of_nonneg_of_le ha_nonneg (fun k => by
      dsimp only [a]; split_ifs
      · exact le_rfl
      · positivity)
  refine Real.tsum_le_of_sum_range_le ha_nonneg fun N => ?_
  by_cases hNK : N ≤ K + 1
  · have hzero : ∑ k ∈ Finset.range N, a k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      dsimp only [a]
      rw [if_neg (by omega)]
    rw [hzero]; positivity
  · push Not at hNK
    have hsplit : ∑ k ∈ Finset.range N, a k =
        ∑ k ∈ Finset.Icc (K + 1) (N - 1), ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      have hsub : Finset.Icc (K + 1) (N - 1) ⊆ Finset.range N := by
        intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        dsimp only [a]
        rw [if_pos (by omega)]
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc] at hnot
        dsimp only [a]
        rw [if_neg (by omega)]
    rw [hsplit]
    let b : ℕ → ℝ := fun m => ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹
    have htel : ∑ k ∈ Finset.Icc (K + 1) (N - 1), ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ ≤
        ∑ k ∈ Finset.Icc (K + 1) (N - 1), 2 * (b (k - 1) - b k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      exact inv_rpow_three_halves_le_telescope (by omega)
    have hsum_tel : ∑ k ∈ Finset.Icc (K + 1) (N - 1), (b (k - 1) - b k) = b K - b (N - 1) := by
      have hrec : ∀ m : ℕ, ∑ k ∈ Finset.Icc (K + 1) (K + m), (b (k - 1) - b k) = b K - b (K + m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc (K + 1) (K + (m + 1)) =
              insert (K + (m + 1)) (Finset.Icc (K + 1) (K + m)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
          have : K + (m + 1) - 1 = K + m := by omega
          rw [this]; ring
      have hEq : N - 1 = K + (N - 1 - K) := by omega
      conv_lhs => rw [hEq]
      rw [hrec (N - 1 - K), ← hEq]
    rw [← Finset.mul_sum, hsum_tel] at htel
    have hbN : 0 ≤ b (N - 1) := by dsimp only [b]; positivity
    have hbK : b K = (Real.sqrt (K : ℝ))⁻¹ := by
      dsimp only [b]; rw [Real.sqrt_eq_rpow]
    calc
      ∑ k ∈ Finset.Icc (K + 1) (N - 1), ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹
          ≤ 2 * (b K - b (N - 1)) := htel
      _ ≤ 2 * b K := by linarith
      _ = 2 / Real.sqrt (K : ℝ) := by rw [hbK, div_eq_mul_inv]

private lemma two_mul_succ_mul_three_pow_le (j : ℕ) :
    2 * (j + 1) * 3 ^ (j + 1) ≤ 256 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hpow : 3 ^ (j + 2) = 3 * 3 ^ (j + 1) := by rw [pow_succ]; ring
    have h3pos : 0 < 3 ^ (j + 1) := Nat.pow_pos (by norm_num)
    have h1 : 2 * (j + 2) * 3 ^ (j + 2) ≤ 6 * (2 * (j + 1) * 3 ^ (j + 1)) := by
      rw [hpow]
      have hle : j + 2 ≤ 2 * (j + 1) := by omega
      have := Nat.mul_le_mul_right (3 ^ (j + 1)) hle
      linarith
    have h2 : 6 * (2 * (j + 1) * 3 ^ (j + 1)) ≤ 256 * 256 ^ (j + 1) := by
      have := Nat.mul_le_mul_left 6 ih
      have h256 : 6 * 256 ^ (j + 1) ≤ 256 * 256 ^ (j + 1) := Nat.mul_le_mul_right _ (by norm_num)
      exact this.trans h256
    simpa [pow_succ'] using h1.trans h2

private lemma term_norm_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : ℂ) (hc_re : c.re = 2) (j k : ℕ) (hk : 1 ≤ k) :
    ‖χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) *
        (Real.log (k : ℝ) : ℂ) ^ j / (k : ℂ) ^ c‖ ≤
      (j.factorial : ℝ) * ((j + 1 : ℝ) * 2 ^ (j + 1)) * ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hχ_le : ‖χ (k : ZMod q)‖ ≤ 1 := χ.norm_le_one (k : ZMod q)
  have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
  have hΛ_le : ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have hcpow : ‖(k : ℂ) ^ c‖ = (k : ℝ) ^ (2 : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), hc_re]
  have hpow_fac : ((1 / 2 : ℝ) * Real.log (k : ℝ)) ^ (j + 1) / ((j + 1).factorial : ℝ) ≤
      Real.exp ((1 / 2 : ℝ) * Real.log (k : ℝ)) :=
    Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * Real.log (k : ℝ)) (by positivity) (j + 1)
  have hexp_eq : Real.exp ((1 / 2 : ℝ) * Real.log (k : ℝ)) = (k : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hk_pos]
  rw [hexp_eq] at hpow_fac
  have hlog_pow : (Real.log (k : ℝ)) ^ (j + 1) ≤
      ((j + 1).factorial : ℝ) * 2 ^ (j + 1) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have hfac_pos : (0 : ℝ) < ((j + 1).factorial : ℝ) := by positivity
    have h1 : ((1 / 2 : ℝ) * Real.log (k : ℝ)) ^ (j + 1) ≤
        ((j + 1).factorial : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [div_le_iff₀ hfac_pos] at hpow_fac
      linarith
    rw [mul_pow, show ((1 / 2 : ℝ) ^ (j + 1)) = ((2 : ℝ) ^ (j + 1))⁻¹ by rw [one_div, inv_pow]] at h1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 h2pos.le
    calc
      (Real.log (k : ℝ)) ^ (j + 1)
          = (2 : ℝ) ^ (j + 1) * (((2 : ℝ) ^ (j + 1))⁻¹ * (Real.log (k : ℝ)) ^ (j + 1)) := by
            field_simp
      _ ≤ (2 : ℝ) ^ (j + 1) * (((j + 1).factorial : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2)) := h2
      _ = ((j + 1).factorial : ℝ) * 2 ^ (j + 1) * (k : ℝ) ^ ((1 : ℝ) / 2) := by ring
  have hfac_succ : ((j + 1).factorial : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hnorm_num : ‖χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) *
      (Real.log (k : ℝ) : ℂ) ^ j / (k : ℂ) ^ c‖ ≤ (Real.log (k : ℝ)) ^ (j + 1) / (k : ℝ) ^ (2 : ℝ) := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hΛ_nn, Real.norm_of_nonneg hlog_nn, hcpow]
    have hmul : ‖χ (k : ZMod q)‖ * ArithmeticFunction.vonMangoldt k * (Real.log (k : ℝ)) ^ j ≤
        (Real.log (k : ℝ)) ^ (j + 1) := by
      calc
        ‖χ (k : ZMod q)‖ * ArithmeticFunction.vonMangoldt k * (Real.log (k : ℝ)) ^ j
            ≤ 1 * Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ j := by gcongr
        _ = (Real.log (k : ℝ)) ^ (j + 1) := by rw [one_mul, pow_succ']
    exact div_le_div_of_nonneg_right hmul (by positivity)
  have hrpow_div : (k : ℝ) ^ ((1 : ℝ) / 2) / (k : ℝ) ^ (2 : ℝ) = ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_sub hk_pos, show (1 : ℝ) / 2 - 2 = -((3 : ℝ) / 2) by norm_num,
      Real.rpow_neg hk_pos.le]
  calc
    ‖χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) *
        (Real.log (k : ℝ) : ℂ) ^ j / (k : ℂ) ^ c‖
        ≤ (Real.log (k : ℝ)) ^ (j + 1) / (k : ℝ) ^ (2 : ℝ) := hnorm_num
    _ ≤ (((j + 1).factorial : ℝ) * 2 ^ (j + 1) * (k : ℝ) ^ ((1 : ℝ) / 2)) / (k : ℝ) ^ (2 : ℝ) :=
      div_le_div_of_nonneg_right hlog_pow (by positivity)
    _ = (j.factorial : ℝ) * ((j + 1 : ℝ) * 2 ^ (j + 1)) *
        ((k : ℝ) ^ ((1 : ℝ) / 2) / (k : ℝ) ^ (2 : ℝ)) := by
      rw [hfac_succ]; ring
    _ = (j.factorial : ℝ) * ((j + 1 : ℝ) * 2 ^ (j + 1)) * ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [hrpow_div]

private lemma tail_norm_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : ℂ) (hc_re : c.re = 2) (j K : ℕ) (hK1 : 1 ≤ K) :
    let term : ℕ → ℂ := fun k =>
      χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) *
        (Real.log (k : ℝ) : ℂ) ^ j / (k : ℂ) ^ c
    ‖(∑ k ∈ Finset.Icc 1 K, term k) -
        LSeries (LSeries.logMul^[j] ((fun k : ℕ => χ (k : ZMod q)) *
          fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))) c‖ ≤
      (j.factorial : ℝ) * ((j + 1 : ℝ) * 2 ^ (j + 1)) * (2 / Real.sqrt (K : ℝ)) := by
  intro term
  let A : ℝ := (j.factorial : ℝ) * ((j + 1 : ℝ) * 2 ^ (j + 1))
  let f0 : ℕ → ℂ := (fun k : ℕ => χ (k : ZMod q)) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hterm_eq : ∀ k : ℕ, LSeries.term (LSeries.logMul^[j] f0) c k =
      if k = 0 then 0 else term k := by
    intro k
    by_cases hk : k = 0
    · simp [hk, LSeries.term]
    · simp only [hk, ↓reduceIte, LSeries.term, logMul_iterate_apply, Pi.mul_apply, f0, term]
      have hlog : Complex.log (k : ℂ) = (Real.log (k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg k)]
      rw [hlog]
      ring
  have hbase : Summable (fun k : ℕ => ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
    simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hsum_full : Summable (LSeries.term (LSeries.logMul^[j] f0) c) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => A * ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹)
      (hbase.mul_left A) fun k => ?_
    rw [hterm_eq k]
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk]
      exact term_norm_bound χ c hc_re j k (by omega)
  have hsplit : LSeries (LSeries.logMul^[j] f0) c =
      (∑ k ∈ Finset.Icc 1 K, term k) + ∑' k : ℕ, if K < k then term k else 0 := by
    unfold LSeries
    have h1 := hsum_full.sum_add_tsum_compl (s := Finset.range (K + 1))
    have hfin : ∑ k ∈ Finset.range (K + 1), LSeries.term (LSeries.logMul^[j] f0) c k =
        ∑ k ∈ Finset.Icc 1 K, term k := by
      have hsub : Finset.Icc 1 K ⊆ Finset.range (K + 1) := by
        intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        rw [hterm_eq k, if_neg (by omega)]
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc] at hnot
        rw [hterm_eq k, if_pos (by omega)]
    have htail : (∑' x : ↥(Finset.range (K + 1) : Set ℕ)ᶜ,
        LSeries.term (LSeries.logMul^[j] f0) c x) =
        ∑' k : ℕ, if K < k then term k else 0 := by
      rw [← tsum_subtype_eq_of_support_subset (s := (Finset.range (K + 1) : Set ℕ)ᶜ)
        (f := fun k => if K < k then term k else 0)]
      · refine tsum_congr fun x => ?_
        have hx : K < (x : ℕ) := by
          have := x.2
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range] at this
          omega
        rw [hterm_eq (x : ℕ), if_neg (by omega), if_pos hx]
      · intro k hk
        simp only [Function.mem_support, ne_eq, Set.mem_compl_iff, Finset.mem_coe,
          Finset.mem_range] at hk ⊢
        by_contra hle
        exact hk (if_neg (by omega))
    rw [← h1, hfin, htail]
  change ‖(∑ k ∈ Finset.Icc 1 K, term k) - LSeries (LSeries.logMul^[j] f0) c‖ ≤ _
  rw [hsplit, sub_add_cancel_left, norm_neg]
  have hg : Summable (fun k : ℕ => if K < k then A * ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ else 0) :=
    (hbase.mul_left A).of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs; exact le_rfl; positivity)
  have hnorm_le : ∀ k : ℕ, ‖if K < k then term k else 0‖ ≤
      if K < k then A * ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ else 0 := by
    intro k
    split_ifs with hk
    · exact term_norm_bound χ c hc_re j k (by omega)
    · simp
  have hnorm_sum : Summable (fun k : ℕ => ‖if K < k then term k else 0‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le
  have hle1 : ‖∑' k : ℕ, if K < k then term k else 0‖ ≤
      ∑' k : ℕ, if K < k then A * ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ else 0 :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans (Summable.tsum_le_tsum hnorm_le hnorm_sum hg)
  have hpull : (∑' k : ℕ, if K < k then A * ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ else 0) =
      A * ∑' k : ℕ, if K < k then ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹ else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    split_ifs <;> ring
  exact hle1.trans (by
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (tsum_tail_inv_rpow_three_halves_le K hK1) hA_nn)

private lemma tail_bound_moments {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : ℂ) (hc_re : c.re = 2) (j : ℕ) :
    let K : ℕ := 2 ^ (16 * (j + 1))
    let term : ℕ → ℂ := fun k =>
      χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) *
        (Real.log (k : ℝ) : ℂ) ^ j / (k : ℂ) ^ c
    ‖((3 / 2 : ℂ) ^ (j + 1) / (j.factorial : ℂ)) *
        ((∑ k ∈ Finset.Icc 1 K, term k) - LSeries (LSeries.logMul^[j]
          ((fun k : ℕ => χ (k : ZMod q)) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))) c)‖ ≤ 1 := by
  intro K term
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by norm_num)
  have htail_norm := tail_norm_bound χ c hc_re j K hK1
  have hpref : ‖(3 / 2 : ℂ) ^ (j + 1) / (j.factorial : ℂ)‖ =
      (3 / 2 : ℝ) ^ (j + 1) / (j.factorial : ℝ) := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have h32 : ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [h32]
  have hsqrtK : Real.sqrt (K : ℝ) = (256 : ℝ) ^ (j + 1) := by
    have hKeq_nat : K = (256 ^ (j + 1)) ^ 2 := by
      dsimp only [K]
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul]
      congr 1
      ring
    have hKeq : (K : ℝ) = ((256 : ℝ) ^ (j + 1)) ^ 2 := by exact_mod_cast hKeq_nat
    rw [hKeq, Real.sqrt_sq (by positivity)]
  rw [norm_mul, hpref]
  calc
    (3 / 2 : ℝ) ^ (j + 1) / (j.factorial : ℝ) *
        ‖(∑ k ∈ Finset.Icc 1 K, term k) -
          LSeries (LSeries.logMul^[j] ((fun k : ℕ => χ (k : ZMod q)) *
            fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ))) c‖
        ≤ (3 / 2 : ℝ) ^ (j + 1) / (j.factorial : ℝ) *
            ((j.factorial : ℝ) * ((j + 1 : ℝ) * 2 ^ (j + 1)) * (2 / Real.sqrt (K : ℝ))) :=
          mul_le_mul_of_nonneg_left htail_norm (by positivity)
    _ = (2 * (j + 1 : ℝ) * (3 : ℝ) ^ (j + 1)) / (256 : ℝ) ^ (j + 1) := by
          rw [hsqrtK]
          have hfac_ne : (j.factorial : ℝ) ≠ 0 := by positivity
          have h32_2 : (3 / 2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 1) = (3 : ℝ) ^ (j + 1) := by
            rw [← mul_pow]; norm_num
          field_simp [hfac_ne]
          linarith [h32_2]
    _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast two_mul_succ_mul_three_pow_le j

/- Part 5: Putting everything together for a primitive character `χ` of modulus `q ≥ 3`. -/

theorem local_pole_extraction {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℚ) :
    let c : ℂ := ⟨2, t⟩
    let M := fun n : ℕ =>
      let j := 2*n+1
      ((3/2 : ℂ) ^ (j+1) / (j.factorial : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (2 ^ (16*(j+1)) : ℕ),
          χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) *
            (Real.log (k : ℝ) : ℂ) ^ j / (k : ℂ) ^ c
    ∃ (d : ℕ) (ρ : Fin d → ℂ) (C : ℝ),
      (∀ i, χ.LFunction (ρ i) = 0 ∧ ‖c - ρ i‖ ≤ 3/2) ∧
      (∀ s : ℂ, χ.LFunction s = 0 → ‖c - s‖ < 3/2 → ∃ i, ρ i = s) ∧
      ∀ n : ℕ, ‖M n + ∑ i, (((3/2 : ℂ) / (c - ρ i)) ^ 2) ^ (n+1)‖ ≤ C := by
  intro c M
  have hχ_ne : χ ≠ 1 := ne_one_of_isPrimitive_ge_three hq hχ
  have hF_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ_ne
  have hc_re : c.re = 2 := rfl
  have hc_gt1 : 1 < c.re := by rw [hc_re]; norm_num
  have hFc_ne : χ.LFunction c ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hc_gt1]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hc_gt1
  obtain ⟨d, ρ, H, R, hH_diff, hR_gt, hρ_spec, hfac, hH_nz⟩ :=
    factor_zeros_with_margin hF_diff hFc_ne
  have hρ_ne_c : ∀ i, c - ρ i ≠ 0 := by
    intro i h0
    have hEq : ρ i = c := (sub_eq_zero.mp h0).symm
    exact hFc_ne (hEq ▸ (hρ_spec i).1)
  -- Analyticity of `g(z) = -deriv H (c - z) / H (c - z)` on `closedBall 0 R`
  let g : ℂ → ℂ := fun z => -deriv H (c - z) / H (c - z)
  have hg_diffOn : DifferentiableOn ℂ g (closedBall 0 R) := by
    intro z hz
    have hcz : c - z ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      simpa [mem_closedBall, dist_eq_norm] using hz
    have hH1 : DifferentiableAt ℂ (fun w => H (c - w)) z :=
      (hH_diff (c - z)).comp z ((differentiableAt_id).const_sub c)
    have hH' : DifferentiableAt ℂ (fun w => deriv H (c - w)) z :=
      ((hH_diff.analyticAt (c - z)).deriv.differentiableAt).comp z
        ((differentiableAt_id).const_sub c)
    exact ((hH'.neg).div hH1 (hH_nz (c - z) hcz)).differentiableWithinAt
  -- Bound `g` on `sphere 0 R` by compactness
  have hg_cont : ContinuousOn (fun z => ‖g z‖) (sphere 0 R) :=
    (hg_diffOn.continuousOn.mono sphere_subset_closedBall).norm
  obtain ⟨C0, hC0⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    (hg_diffOn.continuousOn.mono sphere_subset_closedBall)
  have hC0_nn : 0 ≤ C0 := by
    have hmem : (R : ℂ) ∈ sphere (0 : ℂ) R := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (norm_nonneg _).trans (hC0 (R : ℂ) hmem)
  let f0 : ℕ → ℂ := (fun k : ℕ => χ (k : ZMod q)) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)
  -- On `ball 0 (1/2)`, `-(F'/F)(c - z) + ∑ i, (c - ρ i - z)⁻¹ = g z`
  have hball_eq : ∀ z ∈ ball (0 : ℂ) (1 / 2 : ℝ),
      LSeries f0 (c - z) + ∑ i : Fin d, ((c - ρ i) - z)⁻¹ = g z := by
    intro z hz
    have hz_norm : ‖z‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hz
    have hcz_re : 1 < (c - z).re := by
      have hre : |z.re| ≤ ‖z‖ := (Complex.abs_re_le_norm z)
      have hre2 : z.re < 1 / 2 := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt hre hz_norm)
      simp only [Complex.sub_re, hc_re]
      linarith
    have hL_eq : LSeries f0 (c - z) = -deriv χ.LFunction (c - z) / χ.LFunction (c - z) := by
      change LSeries ((fun k : ℕ => χ (k : ZMod q)) * fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) (c - z) = _
      rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hcz_re,
        DirichletCharacter.LFunction_eq_LSeries χ hcz_re,
        DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hcz_re]
    rw [hL_eq]
    have hFcz_ne : χ.LFunction (c - z) ≠ 0 := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hcz_re]
      exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hcz_re
    have hprod_ne : (∏ i : Fin d, ((c - z) - ρ i)) ≠ 0 := by
      intro h0
      rw [hfac (c - z), h0, zero_mul] at hFcz_ne
      exact hFcz_ne rfl
    have hHcz_ne : H (c - z) ≠ 0 := by
      intro h0
      rw [hfac (c - z), h0, mul_zero] at hFcz_ne
      exact hFcz_ne rfl
    have hterm_ne : ∀ i ∈ (Finset.univ : Finset (Fin d)), (c - z) - ρ i ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod_ne
    have hlog_F : deriv χ.LFunction (c - z) / χ.LFunction (c - z) =
        (∑ i : Fin d, (1 : ℂ) / ((c - z) - ρ i)) + deriv H (c - z) / H (c - z) := by
      have hF_fun : χ.LFunction = fun w => (∏ i : Fin d, (w - ρ i)) * H w := funext hfac
      have hprod_diff : DifferentiableAt ℂ (fun w : ℂ => ∏ i : Fin d, (w - ρ i)) (c - z) :=
        DifferentiableAt.fun_finsetProd fun i _ => differentiableAt_id.sub (differentiableAt_const _)
      rw [hF_fun, logDeriv_mul_eq hprod_diff (hH_diff (c - z)) hprod_ne hHcz_ne]
      congr 1
      rw [logDeriv_finset_prod Finset.univ (fun i w => w - ρ i)
        (fun i _ => differentiableAt_id.sub (differentiableAt_const _)) hterm_ne]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd1 : deriv (fun w : ℂ => w - ρ i) (c - z) = 1 := by simp
      rw [hd1]
    have hrew : -deriv χ.LFunction (c - z) / χ.LFunction (c - z) =
        -(deriv χ.LFunction (c - z) / χ.LFunction (c - z)) := by ring
    have hg_rew : g z = -(deriv H (c - z) / H (c - z)) := by dsimp only [g]; ring
    rw [hrew, hlog_F, hg_rew]
    have hsum_eq : ∑ i : Fin d, (1 : ℂ) / ((c - z) - ρ i) =
        ∑ i : Fin d, ((c - ρ i) - z)⁻¹ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_div, sub_right_comm]
    rw [hsum_eq]
    ring
  -- Check abscissa of absolute convergence of `f0`
  have habsc_le : LSeries.abscissaOfAbsConv f0 ≤ ((3 / 2 : ℝ) : EReal) := by
    have hsumm : LSeriesSummable f0 ((3 / 2 : ℝ) : ℂ) :=
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simp; norm_num)
    simpa using hsumm.abscissaOfAbsConv_le
  have habsc : LSeries.abscissaOfAbsConv f0 < (c.re : EReal) :=
    lt_of_le_of_lt habsc_le (by rw [hc_re]; exact_mod_cast (by norm_num : (3 / 2 : ℝ) < 2))
  -- Witness `d`, `ρ`, `C = (3/2) * C0 + 1`
  refine ⟨d, ρ, (3 / 2 : ℝ) * C0 + 1, hρ_spec, ?_, ?_⟩
  · intro s hFs hs_lt
    have hHs_ne : H s ≠ 0 := by
      refine hH_nz s ?_
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      linarith
    have hprod_zero : (∏ i : Fin d, (s - ρ i)) = 0 := by
      have := hfac s
      rw [hFs] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hHs_ne
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  · intro n
    let j : ℕ := 2 * n + 1
    -- Differentiate the ball identity `j` times at `0`
    have hev_eq : (fun z => LSeries f0 (c - z) +
        ∑ i : Fin d, ((c - ρ i) - z)⁻¹) =ᶠ[𝓝 (0 : ℂ)] g := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      exact hball_eq z hz
    have hiter_eq : iteratedDeriv j (fun z => LSeries f0 (c - z) +
        ∑ i : Fin d, ((c - ρ i) - z)⁻¹) 0 = iteratedDeriv j g 0 := hev_eq.iteratedDeriv_eq j
    have hL_diff_nhds : ∀ᶠ w in 𝓝 (0 : ℂ),
        DifferentiableAt ℂ (fun z => LSeries f0 (c - z)) w := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
      have hw_norm : ‖w‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hw
      have hcw_re : LSeries.abscissaOfAbsConv f0 < ((c - w).re : EReal) := by
        have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
        have hre2 : w.re < 1 / 2 := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt hre hw_norm)
        have hgt : (3 / 2 : ℝ) < (c - w).re := by simp only [Complex.sub_re, hc_re]; linarith
        exact lt_of_le_of_lt habsc_le (by exact_mod_cast hgt)
      have hda : DifferentiableAt ℂ (LSeries f0) (c - w) :=
        (LSeries_differentiableOn _).differentiableAt
          ((isOpen_re_gt_EReal _).mem_nhds hcw_re)
      exact hda.comp w (differentiableAt_id.const_sub c)
    have hsum_diff_nhds : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ᶠ w in 𝓝 (0 : ℂ),
        DifferentiableAt ℂ (fun z => ((c - ρ i) - z)⁻¹) w := by
      intro i _
      filter_upwards [isOpen_ne.mem_nhds (Ne.symm (hρ_ne_c i))] with w hw
      exact (differentiableAt_id.const_sub (c - ρ i)).inv (sub_ne_zero.mpr hw.symm)
    have hsum_all_diff : ∀ᶠ w in 𝓝 (0 : ℂ),
        DifferentiableAt ℂ (fun z => ∑ i : Fin d, ((c - ρ i) - z)⁻¹) w := by
      have hall : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ i ∈ (Finset.univ : Finset (Fin d)),
          DifferentiableAt ℂ (fun z => ((c - ρ i) - z)⁻¹) w :=
        (Filter.eventually_all_finset Finset.univ).mpr hsum_diff_nhds
      exact hall.mono fun w hw => DifferentiableAt.fun_sum hw
    rw [iteratedDeriv_add_of_nhds hL_diff_nhds hsum_all_diff j,
      iteratedDeriv_finset_sum Finset.univ (fun i z => ((c - ρ i) - z)⁻¹) hsum_diff_nhds j] at hiter_eq
    have hL_iter : iteratedDeriv j (fun z => LSeries f0 (c - z)) 0 =
        LSeries (LSeries.logMul^[j] f0) c := by
      rw [iteratedDeriv_comp_sub, sub_zero, LSeries_iteratedDeriv j habsc, ← mul_assoc,
        ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul]
    have hpoles_iter : ∑ i : Fin d, iteratedDeriv j (fun z => ((c - ρ i) - z)⁻¹) 0 =
        ∑ i : Fin d, (j.factorial : ℂ) / (c - ρ i) ^ (j + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [sub_zero] using iteratedDeriv_inv_sub (c - ρ i) j 0 (Ne.symm (hρ_ne_c i))
    rw [hL_iter, hpoles_iter] at hiter_eq
    -- Multiply `hiter_eq` by `(3/2)^(j+1) / j!`
    have hscale : ((3 / 2 : ℂ) ^ (j + 1) / (j.factorial : ℂ)) *
          LSeries (LSeries.logMul^[j] f0) c +
        ∑ i : Fin d, (((3 / 2 : ℂ) / (c - ρ i)) ^ 2) ^ (n + 1) =
        ((3 / 2 : ℂ) ^ (j + 1) / (j.factorial : ℂ)) * iteratedDeriv j g 0 := by
      have hfac_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hmul := congrArg (fun u => ((3 / 2 : ℂ) ^ (j + 1) / (j.factorial : ℂ)) * u) hiter_eq
      rw [mul_add, Finset.mul_sum] at hmul
      refine (Eq.trans ?_ hmul)
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hj1 : j + 1 = 2 * (n + 1) := by dsimp only [j]; ring
      rw [hj1, ← pow_mul, div_pow]
      field_simp [hfac_ne, hρ_ne_c i]
    -- Cauchy's estimate on `iteratedDeriv j g 0`
    have hcauchy : ‖iteratedDeriv j g 0‖ ≤ (j.factorial : ℝ) * C0 / R ^ j := by
      have hdc : DiffContOnCl ℂ g (ball 0 R) :=
        ⟨hg_diffOn.mono ball_subset_closedBall,
          hg_diffOn.continuousOn.mono closure_ball_subset_closedBall⟩
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by linarith) hdc hC0
    have hterm_g : ‖((3 / 2 : ℂ) ^ (j + 1) / (j.factorial : ℂ)) * iteratedDeriv j g 0‖ ≤
        (3 / 2 : ℝ) * C0 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have h32 : ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) := by
        rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
      rw [h32]
      have hpow_le : (3 / 2 : ℝ) ^ j / R ^ j ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_left₀ (by norm_num) hR_gt.le j
      have hfac_ne : (j.factorial : ℝ) ≠ 0 := by positivity
      calc
        (3 / 2 : ℝ) ^ (j + 1) / (j.factorial : ℝ) * ‖iteratedDeriv j g 0‖
            ≤ (3 / 2 : ℝ) ^ (j + 1) / (j.factorial : ℝ) * ((j.factorial : ℝ) * C0 / R ^ j) :=
              mul_le_mul_of_nonneg_left hcauchy (by positivity)
        _ = (3 / 2 : ℝ) * C0 * ((3 / 2 : ℝ) ^ j / R ^ j) := by
              rw [pow_succ']
              field_simp [hfac_ne]
        _ ≤ (3 / 2 : ℝ) * C0 * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (3 / 2 : ℝ) * C0 := mul_one _
    -- Combine tail bound + holomorphic Cauchy bound via triangle inequality
    have htail := tail_bound_moments χ c hc_re j
    have hdecomp : M n + ∑ i : Fin d, (((3 / 2 : ℂ) / (c - ρ i)) ^ 2) ^ (n + 1) =
        ((3 / 2 : ℂ) ^ (j + 1) / (j.factorial : ℂ)) * iteratedDeriv j g 0 +
        ((3 / 2 : ℂ) ^ (j + 1) / (j.factorial : ℂ)) *
          ((∑ k ∈ Finset.Icc 1 (2 ^ (16 * (j + 1)) : ℕ),
              χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) *
                (Real.log (k : ℝ) : ℂ) ^ j / (k : ℂ) ^ c) -
            LSeries (LSeries.logMul^[j] f0) c) := by
      rw [← hscale]
      dsimp only [M, j]
      ring
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add hterm_g htail)

end ERHLocalPoleExtractionH1Aux

/-- Solution to `ERH.extended_riemann_hypothesis.R2.H2.R2.H1.R1.H3.R4.H1`. -/
theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R4.H1 := by
  intro q _ hq χ hχ t
  exact ERHLocalPoleExtractionH1Aux.local_pole_extraction hq χ hχ t
