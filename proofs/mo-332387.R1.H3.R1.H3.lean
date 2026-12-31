import OMAReductions.R_mo_332387_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_332387_R1_H3_R1_H3

open MeasureTheory Set OMA.S_mo_332387 MvPolynomial

private lemma reindex {ι κ : Type} {s : Set (ι → ℝ)} (h : Defines false s) (e : ι → κ) :
    Defines false {z : κ → ℝ | z ∘ e ∈ s} := by
  induction h generalizing κ with
  | poly p => simpa [aeval_rename] using Defines.poly (analytic := false) (rename e p)
  | restricted _ _ _ hg _ => cases hg
  | inter _ _ hs ht => exact (hs e).inter (ht e)
  | compl _ hs => exact (hs e).compl
  | proj _ hs =>
    convert (hs (Option.map e)).proj using 1
    ext z
    refine exists_congr fun t => iff_of_eq (congrArg (· ∈ _) ?_)
    ext (_ | i) <;> rfl

private lemma eq_poly {ι : Type} (p : MvPolynomial ι ℚ) :
    Defines false {z : ι → ℝ | aeval z p = 0} := by
  convert (Defines.poly (analytic := false) p).compl.inter (Defines.poly (-p)).compl using 1
  ext z
  simp [le_antisymm_iff]

private lemma defines_subgraph {n : ℕ} {f : Vec n → ℝ} (hf : HasGraph false f) (c : ℚ) :
    Defines false {z : Vec (n + 1) | 0 < z 0 ∧ z 0 < c * f (Fin.tail z)} := by
  convert ((reindex hf (Option.map Fin.succ)).inter ((Defines.poly (X (some 0))).inter
    (Defines.poly (C c * X none - X (some 0))))).proj using 1
  ext z
  simp [Function.comp_def]
  exact fun _ => .rfl

private noncomputable def ψ (t : ℝ) : ℝ := t / (1 - t ^ 2)
private noncomputable def ψ' (t : ℝ) : ℝ := (1 + t ^ 2) / (1 - t ^ 2) ^ 2

private lemma pos {t : ℝ} (h : |t| < 1) : 0 < 1 - t ^ 2 :=
  sub_pos.2 ((sq_lt_one_iff_abs_lt_one t).2 h)

private lemma defines_compactify {m : ℕ} {S : Set (Vec m)} (hS : Defines false S) :
    Defines false {u : Vec m | (∀ i, |u i| < 1) ∧ (fun i => ψ (u i)) ∈ S} := by
  suffices ∀ s : Finset (Fin m), Defines false
      {u : Vec m | (∀ i ∈ s, |u i| < 1) ∧ s.piecewise (fun i => ψ (u i)) u ∈ S} by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using hS
  | insert i s hi ih =>
    convert ((reindex ih fun j => if j = i then none else some j).inter
      ((Defines.poly (1 - X (some i) ^ 2)).inter
      (eq_poly (X none * (1 - X (some i) ^ 2) - X (some i))))).proj using 1
    ext u
    have h (t : ℝ) : (fun o => Option.elim o t u) ∘ (fun j => if j = i then none else some j) =
        Function.update u i t := by
      funext j
      obtain rfl | hj := eq_or_ne j i <;> simp [*]
    have e (t : ℝ) : |u i| < 1 ∧ t * (1 - u i ^ 2) = u i ↔ |u i| < 1 ∧ t = ψ (u i) :=
      and_congr_right fun h => (eq_div_iff (pos h).ne').symm
    have h1 : ∀ j ∈ s, Function.update u i (ψ (u i)) j = u j := fun j hj =>
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    have h2 : s.piecewise (fun j => ψ (Function.update u i (ψ (u i)) j))
        (Function.update u i (ψ (u i))) = (insert i s).piecewise (fun j => ψ (u j)) u := by
      funext j
      obtain rfl | hj := eq_or_ne j i <;> simp [Finset.piecewise, *]
    have h3 : (∀ j ∈ s, |Function.update u i (ψ (u i)) j| < 1) ↔ ∀ j ∈ s, |u j| < 1 :=
      forall₂_congr fun j hj => by rw [h1 j hj]
    simp only [mem_ofPred_eq, mem_inter_iff, h, map_sub, map_mul, map_pow, map_one, aeval_X,
      Option.elim_some, Option.elim_none, sub_pos, sq_lt_one_iff_abs_lt_one, sub_eq_zero, e,
      exists_eq_right_right, h2, h3, Finset.forall_mem_insert]
    tauto

private lemma hasDerivAt_ψ {t : ℝ} (h : |t| < 1) : HasDerivAt ψ (ψ' t) t := by
  refine ((hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).const_sub 1) (pos h).ne').congr_deriv ?_
  simp [ψ']
  ring

private lemma ψ_inj {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) (h : ψ a = ψ b) : a = b := by
  rw [ψ, ψ, div_eq_div_iff (pos ha).ne' (pos hb).ne'] at h
  have : 0 < 1 + a * b := by linarith [pos ha, pos hb, sq_nonneg (a + b)]
  exact sub_eq_zero.1 ((mul_eq_zero.1
    (show (a - b) * (1 + a * b) = 0 by linear_combination h)).resolve_right this.ne')

private lemma ψ_surj (y : ℝ) : ∃ t : ℝ, |t| < 1 ∧ ψ t = y := by
  obtain ⟨t, ht, h⟩ := intermediate_value_Ioo (a := (-1 : ℝ)) (b := 1) (by norm_num)
    (f := fun t => t - y * (1 - t ^ 2)) (by fun_prop) (show (0 : ℝ) ∈ _ by norm_num)
  have ht' : |t| < 1 := abs_lt.2 ht
  exact ⟨t, ht', (div_eq_iff (pos ht').ne').2 (sub_eq_zero.1 h)⟩

private lemma compactify_volume {m : ℕ} {S : Set (Vec m)}
    (hS : NullMeasurableSet S) (hfin : volume S < ⊤) :
    let U : Set (Vec m) := {u | (∀ i, |u i| < 1) ∧ (fun i => ψ (u i)) ∈ S}
    Integrable (U.indicator fun u => ∏ i, ψ' (u i)) ∧
      ∫ u, U.indicator (fun u => ∏ i, ψ' (u i)) u = volume.real S := by
  intro U
  let Q : Set (Vec m) := {u | ∀ i, |u i| < 1}
  have hQ : MeasurableSet Q := by measurability
  let Ψ : Vec m → Vec m := fun u i => ψ (u i)
  let L (u : Vec m) : Vec m →L[ℝ] Vec m := .pi fun i => ψ' (u i) • .proj i
  have hd : ∀ u ∈ Q, HasFDerivWithinAt Ψ (L u) Q u := fun u hu =>
    (hasFDerivAt_pi.2 fun i => ((hasDerivAt_ψ (hu i)).comp_hasFDerivAt u
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) i u) :)).hasFDerivWithinAt
  have hinj : InjOn Ψ Q := fun a ha b hb h => funext fun i => ψ_inj (ha i) (hb i) (congrFun h i)
  have himg : Ψ '' Q = univ := eq_univ_of_forall fun x => by
    choose t h1 h2 using fun i => ψ_surj (x i)
    exact ⟨t, h1, funext h2⟩
  have hind : U.indicator (fun u => ∏ i, ψ' (u i)) =
      Q.indicator (fun u => |(L u).det| • S.indicator 1 (Ψ u)) := by
    rw [show U = Q ∩ Ψ ⁻¹' S from rfl, ← indicator_indicator]
    refine indicator_congr fun u _ => ?_
    have h : |(L u).det| = ∏ i, ψ' (u i) := by
      rw [show (L u).det = ∏ i, ψ' (u i) from
          (ContinuousLinearMap.det_pi fun i => ψ' (u i) • .id ℝ ℝ).trans (by simp),
        abs_of_nonneg (Finset.prod_nonneg fun i _ => by unfold ψ'; positivity)]
    by_cases hs : Ψ u ∈ S <;> simp [hs, h]
  rw [hind, integrable_indicator_iff hQ, integral_indicator hQ,
    ← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hQ hd hinj,
    ← integral_image_eq_integral_abs_det_fderiv_smul volume hQ hd hinj, himg, setIntegral_univ,
    integral_indicator₀ hS]
  exact ⟨((integrableOn_const hfin.ne).integrable_indicator₀ hS).integrableOn, by simp⟩

private lemma subgraph_volume {n : ℕ} {g : Vec n → ℝ} (hg : Integrable g) :
    let S : Set (Vec (n + 1)) := {z | 0 < z 0 ∧ z 0 < g (Fin.tail z)}
    NullMeasurableSet S ∧ volume S = ∫⁻ x, ENNReal.ofReal (g x) := by
  intro S
  have hE := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
  have hR : NullMeasurableSet (regionBetween 0 g univ) (volume.prod volume) :=
    nullMeasurableSet_regionBetween volume aemeasurable_const hg.aemeasurable .univ
  have hS : S = (Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) ⁻¹'
      regionBetween 0 g univ := by
    ext z
    exact (and_iff_right trivial).symm
  rw [hS]
  refine ⟨hR.preimage hE.quasiMeasurePreserving, ?_⟩
  exact (hE.measure_preimage hR).trans ((volume_regionBetween_eq_lintegral (f := 0)
    aemeasurable_zero hg.aemeasurable.restrict .univ).trans (by simp))

lemma compactify_period : OMA.R_mo_332387_R1_H3_R1.H3 := by
  intro n f hf hint
  have key (c : ℚ) : ∃ U : Set (Vec (n + 1)), Defines false U ∧ (∀ u ∈ U, ∀ i, |u i| < 1) ∧
      Integrable (U.indicator fun u => ∏ i, ψ' (u i)) ∧
      ∫ u, U.indicator (fun u => ∏ i, ψ' (u i)) u = (∫⁻ x, ENNReal.ofReal (c * f x)).toReal := by
    have hg := hint.const_mul (c : ℝ)
    obtain ⟨hnull, hvol⟩ := subgraph_volume hg
    have h := compactify_volume hnull (hvol.trans_lt hg.lintegral_lt_top)
    exact ⟨_, defines_compactify (defines_subgraph hf c), fun _ h => h.1, h.1,
      h.2.trans (congrArg ENNReal.toReal hvol)⟩
  obtain ⟨U, hU, hUb, hUi, hUe⟩ := key 1
  obtain ⟨V, hV, hVb, hVi, hVe⟩ := key (-1)
  refine ⟨U, V, hU, hV, hUb, hVb, hUi, hVi, ?_⟩
  unfold ψ' at hUe hVe
  rw [hUe, hVe]
  simpa using integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint

end OMA.P_mo_332387_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_332387_R1_H3_R1.H3 :=
  OMA.P_mo_332387_R1_H3_R1_H3.compactify_period
