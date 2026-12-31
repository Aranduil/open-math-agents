import OMAStatements.S_mo_315335
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UrysohnsLemma

open ZeroAtInfty ZeroAtInftyContinuousMap

namespace OMA.Mo315335

variable {K : Type*} [TopologicalSpace K]

private lemma abs_apply_le_norm (f : C₀(K, ℝ)) (x : K) : |f x| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs, norm_toBCF_eq_norm, toBCF_apply] using f.toBCF.norm_coe_le_norm x

private lemma norm_le_one_of_abs (f : C₀(K, ℝ)) (hf : ∀ x, |f x| ≤ 1) : ‖f‖ ≤ 1 := by
  rw [← norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le zero_le_one]
  simpa only [Real.norm_eq_abs, toBCF_apply] using hf

private lemma exists_bump [LocallyCompactSpace K] [T2Space K] (x : K) :
    ∃ b : C₀(K, ℝ), b x = 1 ∧ ∀ y, 0 ≤ b y ∧ b y ≤ 1 := by
  obtain ⟨f, hx, -, hf, hI⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton : IsCompact ({x} : Set K)) isClosed_empty (Set.disjoint_empty {x})
  exact ⟨⟨f, hf.is_zero_at_infty⟩, hx (Set.mem_singleton x), hI⟩

/-- A small perturbation vanishing at `x` is a difference of unit-ball functions taking value
one at `x`. -/
private lemma exists_bump_pair [LocallyCompactSpace K] [T2Space K] (x : K) (g : C₀(K, ℝ))
    (hg : ‖g‖ ≤ 1 / 2) (hgx : g x = 0) :
    ∃ f : C₀(K, ℝ), f x = 1 ∧ ‖f‖ ≤ 1 ∧ ‖f + g‖ ≤ 1 := by
  obtain ⟨b, hbx, hb⟩ := exists_bump x
  let a : C₀(K, ℝ) :=
    ⟨⟨fun y ↦ |g y|, by simpa only [Real.norm_eq_abs] using (map_continuous g).norm⟩,
      by simpa only [norm_zero, Real.norm_eq_abs] using (zero_at_infty g).norm⟩
  have ha (y : K) : a y = |g y| := rfl
  refine ⟨b - a, ?_, norm_le_one_of_abs _ ?_, norm_le_one_of_abs _ ?_⟩
  · rw [ZeroAtInftyContinuousMap.sub_apply, ha, hbx, hgx, abs_zero, sub_zero]
  · intro y
    rw [ZeroAtInftyContinuousMap.sub_apply, ha, abs_le]
    have hgy := (abs_apply_le_norm g y).trans hg
    obtain ⟨hb0, hb1⟩ := hb y
    constructor <;> linarith [abs_nonneg (g y)]
  · intro y
    rw [ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.sub_apply, ha, abs_le]
    have hgy := (abs_apply_le_norm g y).trans hg
    obtain ⟨hb0, hb1⟩ := hb y
    constructor <;> linarith [le_abs_self (g y), neg_abs_le (g y)]

/-- The pointwise product of functions from complementary max-norm summands vanishes. -/
private lemma disjoint_values [T2Space K] [LocallyCompactSpace K]
    {E F : Submodule ℝ C₀(K, ℝ)} (hcompl : IsCompl E F)
    (hmax : ∀ u ∈ E, ∀ v ∈ F, ‖u + v‖ = max ‖u‖ ‖v‖)
    (x : K) {u v : C₀(K, ℝ)} (hu : u ∈ E) (hv : v ∈ F) : u x * v x = 0 := by
  let P := E.projection F hcompl
  let Q := F.projection E hcompl.symm
  have P_mem (f : C₀(K, ℝ)) : P f ∈ E := Submodule.projection_apply_mem hcompl f
  have Q_mem (f : C₀(K, ℝ)) : Q f ∈ F := Submodule.projection_apply_mem hcompl.symm f
  have decomp (f : C₀(K, ℝ)) : P f + Q f = f :=
    Submodule.projection_add_projection_eq_self hcompl f
  have hnorm (f : C₀(K, ℝ)) : max ‖P f‖ ‖Q f‖ = ‖f‖ := by
    rw [← hmax _ (P_mem f) _ (Q_mem f), decomp]
  have eval_le (f g : C₀(K, ℝ)) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) : P f x + Q g x ≤ 1 := by
    calc
      P f x + Q g x = (P f + Q g) x := (ZeroAtInftyContinuousMap.add_apply x (P f) (Q g)).symm
      _ ≤ |(P f + Q g) x| := le_abs_self _
      _ ≤ ‖P f + Q g‖ := abs_apply_le_norm _ _
      _ = max ‖P f‖ ‖Q g‖ := hmax _ (P_mem f) _ (Q_mem g)
      _ ≤ 1 := max_le
        (((le_max_left _ _).trans_eq (hnorm f)).trans hf)
        (((le_max_right _ _).trans_eq (hnorm g)).trans hg)
  -- Mixing the two components bounds the projected value in both directions.
  have projected_eq (f g : C₀(K, ℝ)) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
      (hfx : f x = 1) (hgx : g x = 1) : P f x = P g x := by
    have hsum (z : C₀(K, ℝ)) : P z x + Q z x = z x := by
      rw [← ZeroAtInftyContinuousMap.add_apply, decomp]
    linarith [hsum f, hsum g, eval_le f g hf hg, eval_le g f hg hf]
  have project_zero (z : C₀(K, ℝ)) (hzx : z x = 0) : P z x = 0 := by
    let c : ℝ := (2 * ‖z‖ + 1)⁻¹
    have hc : 0 < 2 * ‖z‖ + 1 := by positivity
    have hcpos : 0 < c := inv_pos.mpr hc
    let g : C₀(K, ℝ) := c • z
    have hg : ‖g‖ ≤ 1 / 2 := by
      change ‖c • z‖ ≤ 1 / 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      change (2 * ‖z‖ + 1)⁻¹ * ‖z‖ ≤ 1 / 2
      rw [inv_mul_le_iff₀ hc]
      linarith
    have hgx : g x = 0 := by simp [g, ZeroAtInftyContinuousMap.smul_apply, hzx]
    obtain ⟨f, hfx, hf, hfg⟩ := exists_bump_pair x g hg hgx
    have hfgx : (f + g) x = 1 := by
      rw [ZeroAtInftyContinuousMap.add_apply, hfx, hgx, add_zero]
    have heq := projected_eq (f + g) f hfg hf hfgx hfx
    rw [map_add, ZeroAtInftyContinuousMap.add_apply, add_eq_left] at heq
    have hcz : c * P z x = 0 := by
      simpa only [g, map_smul, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul] using heq
    exact (mul_eq_zero.mp hcz).resolve_left hcpos.ne'
  have hPu : P u = u := Submodule.projection_apply_of_mem_left hcompl hu
  have hPv : P v = 0 := Submodule.projection_apply_of_mem_right hcompl hv
  let z : C₀(K, ℝ) := v x • u - u x • v
  have hzx : z x = 0 := by
    simp [z, ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, mul_comm]
  simpa only [z, map_sub, map_smul, hPu, hPv, smul_zero, sub_zero,
    ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, mul_comm] using project_zero z hzx

private lemma summands_eq_bot_or [LocallyCompactSpace K] [T2Space K] [PreconnectedSpace K]
    {E F : Submodule ℝ C₀(K, ℝ)} (hcompl : IsCompl E F)
    (hmax : ∀ u ∈ E, ∀ v ∈ F, ‖u + v‖ = max ‖u‖ ‖v‖) : E = ⊥ ∨ F = ⊥ := by
  let U (G : Submodule ℝ C₀(K, ℝ)) : Set K := {x | ∃ f : G, (f : C₀(K, ℝ)) x ≠ 0}
  have openU (G : Submodule ℝ C₀(K, ℝ)) : IsOpen (U G) := by
    change IsOpen {x | ∃ f : G, (f : C₀(K, ℝ)) x ≠ 0}
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun f ↦ isOpen_ne_fun (map_continuous (f : C₀(K, ℝ))) continuous_const
  have hdisjoint : Disjoint (U E) (U F) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨u, hu⟩ ⟨v, hv⟩
    exact mul_ne_zero hu hv (disjoint_values hcompl hmax x u.property v.property)
  have hcover : (Set.univ : Set K) ⊆ U E ∪ U F := by
    intro x _
    obtain ⟨b, hbx, _⟩ := exists_bump x
    obtain ⟨u, v, hsum, _⟩ := Submodule.existsUnique_add_of_isCompl hcompl b
    have hsumx : (u : C₀(K, ℝ)) x + (v : C₀(K, ℝ)) x = 1 := by
      rw [← ZeroAtInftyContinuousMap.add_apply, hsum, hbx]
    by_cases hu : (u : C₀(K, ℝ)) x = 0
    · exact Or.inr ⟨v, by intro hv; simp [hu, hv] at hsumx⟩
    · exact Or.inl ⟨u, hu⟩
  have bottom_of_disjoint (G H : Submodule ℝ C₀(K, ℝ)) (h : Disjoint (U G) (U H))
      (hG : (Set.univ : Set K) ⊆ U G) : H = ⊥ := by
    refine H.eq_bot_iff.mpr fun f hf ↦ ZeroAtInftyContinuousMap.ext fun x ↦ ?_
    by_contra hx
    exact Set.disjoint_left.mp h (hG (Set.mem_univ x)) ⟨⟨f, hf⟩, hx⟩
  rcases isPreconnected_univ.subset_or_subset (openU E) (openU F) hdisjoint hcover with hE | hF
  · exact Or.inr (bottom_of_disjoint E F hdisjoint hE)
  · exact Or.inl (bottom_of_disjoint F E hdisjoint.symm hF)

end OMA.Mo315335

open OMA.Mo315335 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315335.main) := by
  rintro ⟨K, t, hloc, hHausdorff, hconn, E, hEs, hneBot, hneTop⟩
  let _ : TopologicalSpace K := t
  let _ : LocallyCompactSpace K := hloc
  let _ : T2Space K := hHausdorff
  let _ : ConnectedSpace K := hconn
  obtain ⟨-, F, hcompl, hmax⟩ := hEs
  rcases summands_eq_bot_or hcompl hmax with hE | hF
  · exact hneBot hE
  · rw [hF] at hcompl
    exact hneTop (eq_top_of_isCompl_bot hcompl)
