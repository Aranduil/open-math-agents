import OMAReductions.R_mo_332387_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_332387_R1_H2

open OMA.S_mo_332387 MeasureTheory Set
open MvPolynomial (X aeval)

private theorem reindex {ι κ : Type} {s : Set (ι → ℝ)}
    (h : Defines true s) (e : ι → κ) :
    Defines true {z : κ → ℝ | z ∘ e ∈ s} := by
  induction h generalizing κ with
  | poly p =>
      simpa [MvPolynomial.aeval_rename] using Defines.poly (analytic := true) (MvPolynomial.rename e p)
  | restricted args out g hg ha => exact .restricted (e ∘ args) (e out) g hg ha
  | inter _ _ hs ht => exact .inter (hs e) (ht e)
  | compl _ hs => exact .compl (hs e)
  | proj _ hs => simpa [Function.comp_def, Option.elim_map] using Defines.proj (hs (Option.map e))

private theorem graph_reindex {ι κ : Type} {f : (ι → ℝ) → ℝ}
    (h : HasGraph true f) (e : ι → κ) : HasGraph true (fun z => f (z ∘ e)) :=
  reindex h (Option.map e)

private theorem defines_union {ι : Type} {s t : Set (ι → ℝ)}
    (hs : Defines true s) (ht : Defines true t) : Defines true (s ∪ t) := by
  simpa [compl_inter] using (hs.compl.inter ht.compl).compl

private theorem le_poly {ι : Type} (p : MvPolynomial ι ℚ) :
    Defines true {z : ι → ℝ | aeval z p ≤ 0} := by
  simpa [compl_ofPred] using (Defines.poly (analytic := true) p).compl

private theorem eq_poly {ι : Type} (p : MvPolynomial ι ℚ) :
    Defines true {z : ι → ℝ | aeval z p = 0} := by
  simpa [le_antisymm_iff, ofPred_and] using (le_poly p).inter (le_poly (-p))

private theorem compose_graph {ι : Type} {f : (ι → ℝ) → ℝ}
    {g : (Option ι → ℝ) → ℝ} (hf : HasGraph true f) (hg : HasGraph true g) :
    HasGraph true (fun x => g (fun j => Option.elim j (f x) x)) := by
  let k : Option (Option ι) → Option (Option ι) :=
    fun j => Option.elim j (some none) (fun i => Option.elim i none (some ∘ some))
  unfold HasGraph
  convert Defines.proj ((reindex hf (Option.map some)).inter (reindex hg k)) using 1
  ext z
  have hk (t : ℝ) : ((fun i => Option.elim i t z) ∘ k) ∘ some =
      (fun j => Option.elim j t (z ∘ some)) := by
    funext i
    cases i <;> rfl
  show _ ↔ ∃ t : ℝ, t = f (z ∘ some) ∧ z none = g (((fun i => Option.elim i t z) ∘ k) ∘ some)
  simp [hk]

private theorem graph_poly {ι : Type} (p : MvPolynomial ι ℚ) :
    HasGraph true (fun z => aeval z p) := by
  have h := eq_poly (X none - MvPolynomial.rename some p)
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, sub_eq_zero] at h
  exact h

private theorem graph_bin {ι : Type} {f g : (ι → ℝ) → ℝ}
    (hf : HasGraph true f) (hg : HasGraph true g) (p : MvPolynomial (Option (Option ι)) ℚ) :
    HasGraph true (fun x => aeval (fun j => Option.elim j (f x)
      (fun i => Option.elim i (g x) x)) p) :=
  compose_graph hg (compose_graph (graph_reindex hf some) (graph_poly p))

private theorem graph_add {ι : Type} {f g : (ι → ℝ) → ℝ}
    (hf : HasGraph true f) (hg : HasGraph true g) : HasGraph true (f + g) := by
  have h := graph_bin hf hg (X none + X (some none))
  simp only [map_add, MvPolynomial.aeval_X] at h
  exact h

private theorem graph_mul {ι : Type} {f g : (ι → ℝ) → ℝ}
    (hf : HasGraph true f) (hg : HasGraph true g) : HasGraph true (f * g) := by
  have h := graph_bin hf hg (X none * X (some none))
  simp only [map_mul, MvPolynomial.aeval_X] at h
  exact h

private theorem graph_inv {ι : Type} {f : (ι → ℝ) → ℝ}
    (hf : HasGraph true f) : HasGraph true (fun z => (f z)⁻¹) := by
  refine compose_graph (g := fun z => (z none)⁻¹) hf ?_
  have h := eq_poly (X (some none) : MvPolynomial (Option (Option ι)) ℚ)
  unfold HasGraph
  convert defines_union (h.inter (eq_poly (X none)))
    (h.compl.inter (eq_poly (X none * X (some none) - 1))) using 1
  ext z
  by_cases hz : z (some none) = 0 <;> simp [hz, sub_eq_zero, mul_eq_one_iff_eq_inv₀]

private theorem cube_defines (κ : Type) [Fintype κ] : Defines true (Icc (0 : κ → ℝ) 1) := by
  have h : Defines true (Finset.univ.inf fun i : κ =>
      {y : κ → ℝ | aeval y (-X i : MvPolynomial κ ℚ) ≤ 0} ∩
        {y | aeval y (X i - 1 : MvPolynomial κ ℚ) ≤ 0}) :=
    Finset.inf_induction (by simpa using le_poly (0 : MvPolynomial κ ℚ))
      (fun _ h _ k => h.inter k) fun _ _ => (le_poly _).inter (le_poly _)
  convert h
  ext
  simp [Finset.inf_set_eq_iInter, Pi.le_def, forall_and]

private theorem graph_cut {ι κ : Type} {s : Set (κ → ℝ)} (hs : Defines true s) (e : κ → ι)
    {f : (ι → ℝ) → ℝ} (hf : HasGraph true f) :
    HasGraph true (fun z => s.indicator (fun _ => f z) (z ∘ e)) := by
  have h := reindex (reindex hs e) some
  unfold HasGraph at hf ⊢
  convert defines_union (h.inter hf) (h.compl.inter (eq_poly (X none))) using 1
  ext z
  by_cases hz : (z ∘ some) ∘ e ∈ s <;> simp [hz]

private theorem log_kernel (a : ℝ) (ha : 0 < a) :
    let f := fun t : ℝ => (a - 1) / (1 + (a - 1) * t)
    Integrable ((Icc (0 : ℝ) 1).indicator f) ∧
      (∫ t, (Icc (0 : ℝ) 1).indicator f t) = Real.log a := by
  dsimp
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 + (a - 1) * t := by
    rcases ht.2.lt_or_eq with h | rfl <;> nlinarith [mul_nonneg ht.1 ha.le]
  refine ⟨(integrable_indicator_iff measurableSet_Icc).2 (ContinuousOn.integrableOn_Icc
    (continuousOn_const.div (by fun_prop) fun t ht => (hp t ht).ne')), ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.mul_integral_comp_add_mul (f := (·⁻¹))]
  simp [integral_inv_of_pos zero_lt_one ha]

private def Rep {n : ℕ} (κ : Type) [Fintype κ] (g : Vec n → ℝ) : Prop :=
  ∃ f : (Fin n ⊕ κ → ℝ) → ℝ, HasGraph true f ∧
    ∀ x : Vec n, Integrable (fun y : κ → ℝ => f (Sum.elim x y)) ∧
      (∫ y : κ → ℝ, f (Sum.elim x y)) = g x

private theorem rep_basic {n : ℕ} {g : Vec n → ℝ} (hg : HasGraph true g) : Rep Empty g :=
  ⟨_, graph_reindex hg Sum.inl, fun x => by
    simp [volume_pi, measureReal_def, Function.comp_def]⟩

private theorem rep_one {n : ℕ} (κ : Type) [Fintype κ] : Rep κ (1 : Vec n → ℝ) := by
  refine ⟨fun z => (Icc (0 : κ → ℝ) 1).indicator (fun _ => 1) (z ∘ Sum.inr),
    by simpa using graph_cut (cube_defines κ) Sum.inr (graph_poly 1), fun _ => ?_⟩
  have h : ∫ y, (Icc (0 : κ → ℝ) 1).indicator (fun _ => (1 : ℝ)) y = 1 := by
    simp [integral_indicator measurableSet_Icc, measureReal_def, Real.volume_Icc_pi]
  exact ⟨.of_integral_ne_zero (h.trans_ne one_ne_zero), h⟩

private theorem rep_log {n : ℕ} {g : Vec n → ℝ}
    (hg : HasGraph true g) (hp : ∀ x, 0 < g x) : Rep (Fin 1) (fun x => Real.log (g x)) := by
  have hv := graph_add (graph_reindex hg (Sum.inl : Fin n → Fin n ⊕ Fin 1)) (graph_poly (-1))
  refine ⟨_, graph_cut (cube_defines _) Sum.inr (graph_mul hv (graph_inv (graph_add (graph_poly 1)
    (graph_mul hv (graph_poly (X (Sum.inr 0))))))), fun x => ?_⟩
  have hk := log_kernel (g x) (hp x)
  have hem := volume_preserving_funUnique (Fin 1) ℝ
  have h := And.intro (hem.integrable_comp_of_integrable hk.1) ((hem.integral_comp' _).trans hk.2)
  simp [Function.comp_def, Set.indicator, Pi.le_def, div_eq_mul_inv, sub_eq_add_neg] at h ⊢
  convert h
  rfl

private theorem rep_add {n : ℕ} {κ : Type} [Fintype κ] {g h : Vec n → ℝ}
    (rg : Rep κ g) (rh : Rep κ h) : Rep κ (g + h) := by
  obtain ⟨f, hf, hi⟩ := rg
  obtain ⟨j, hj, ji⟩ := rh
  exact ⟨_, graph_add hf hj, fun x => ⟨(hi x).1.add (ji x).1,
    (integral_add (hi x).1 (ji x).1).trans (congrArg₂ (· + ·) (hi x).2 (ji x).2)⟩⟩

private theorem rep_mul {n : ℕ} {κ η : Type} [Fintype κ] [Fintype η] {g h : Vec n → ℝ}
    (rg : Rep κ g) (rh : Rep η h) : Rep (κ ⊕ η) (g * h) := by
  obtain ⟨f, hf, hi⟩ := rg
  obtain ⟨j, hj, ji⟩ := rh
  refine ⟨_, graph_mul (graph_reindex hf (Sum.map id Sum.inl))
    (graph_reindex hj (Sum.map id Sum.inr)), fun x => ?_⟩
  have e := volume_measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ η => ℝ)
  simp only [Pi.mul_apply, Sum.elim_comp_map]
  rw [← (hi x).2, ← (ji x).2, ← integral_prod_mul]
  exact ⟨e.integrable_comp_of_integrable ((hi x).1.mul_prod (ji x).1),
    e.integral_comp' fun p => f (Sum.elim x p.1) * j (Sum.elim x p.2)⟩

private theorem represent {n : ℕ} {g : Vec n → ℝ} (hg : Constructible g) :
    ∃ (κ : Type) (_ : Fintype κ), Rep κ g := by
  induction hg with
  | basic h => exact ⟨_, _, rep_basic h⟩
  | log h hp => exact ⟨_, _, rep_log h hp⟩
  | add _ _ a b =>
      obtain ⟨κ, _, a⟩ := a
      obtain ⟨η, _, b⟩ := b
      exact ⟨_, _, by simpa using rep_add (rep_mul a (rep_one η)) (rep_mul (rep_one κ) b)⟩
  | mul _ _ a b =>
      obtain ⟨κ, _, a⟩ := a
      obtain ⟨η, _, b⟩ := b
      exact ⟨_, _, rep_mul a b⟩

private theorem rep_fin {n : ℕ} {g : Vec n → ℝ} (h : ∃ (κ : Type) (_ : Fintype κ), Rep κ g) :
    ∃ (m : ℕ) (f : (Fin n ⊕ Fin m → ℝ) → ℝ), HasGraph true f ∧ FiberIntegral f g := by
  obtain ⟨κ, _, f, hf, hi⟩ := h
  refine ⟨_, _, graph_reindex hf (Sum.map id (Fintype.equivFin κ)), fun x => ?_⟩
  have h := (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (Fintype.equivFin κ)).symm _
  simp only [Sum.elim_comp_map]
  exact ⟨h.integrable_comp_of_integrable (hi x).1, (h.integral_comp' _).trans (hi x).2⟩

end OMA.P_mo_332387_R1_H2

theorem OMA.solution : OMA.R_mo_332387_R1_H2_R1.H2 := by
  intro n g hg
  exact OMA.P_mo_332387_R1_H2.rep_fin (OMA.P_mo_332387_R1_H2.represent hg)
