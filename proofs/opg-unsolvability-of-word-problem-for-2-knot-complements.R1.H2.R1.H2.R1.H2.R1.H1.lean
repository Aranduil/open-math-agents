import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H1

variable {X ι G : Type} [TopologicalSpace X] [Group G] {U : ι → Set X} {g : ι → ι → X → G}

abbrev IsCechCocycle (U : ι → Set X) (g : ι → ι → X → G) : Prop :=
  (∀ i, IsOpen (U i)) ∧
  (∀ x : X, ∃ i, x ∈ U i) ∧
  (∀ i j x, x ∈ U i → x ∈ U j →
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, y ∈ U i → y ∈ U j → g i j y = g i j x) ∧
  (∀ i x, x ∈ U i → g i i x = 1) ∧
  (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x)

def cechSetoid (hc : IsCechCocycle U g) : Setoid (Σ i, U i × G) where
  r a b := a.2.1.1 = b.2.1.1 ∧ b.2.2 = a.2.2 * g a.1 b.1 a.2.1.1
  iseqv := by
    obtain ⟨-, -, -, h1, h2⟩ := hc
    refine ⟨fun a => ⟨rfl, by rw [h1 _ _ a.2.1.2, mul_one]⟩, ?_, ?_⟩
    · rintro ⟨i, ⟨x, hx⟩, a⟩ ⟨j, ⟨y, hy⟩, b⟩ ⟨rfl : x = y, rfl : b = a * g i j x⟩
      exact ⟨rfl, by rw [mul_assoc, h2 i j i x hx hy hx, h1 i x hx, mul_one]⟩
    · rintro ⟨i, ⟨x, hx⟩, a⟩ ⟨j, ⟨y, hy⟩, b⟩ ⟨k, ⟨z, hz⟩, c⟩ ⟨rfl : x = y, rfl : b = a * g i j x⟩ ⟨rfl : x = z, rfl : c = a * g i j x * g j k x⟩
      exact ⟨rfl, by rw [mul_assoc, h2 i j k x hx hy hz]⟩

abbrev E (hc : IsCechCocycle U g) := Quotient (cechSetoid hc)

def mkE (hc : IsCechCocycle U g) (i : ι) (x : U i) (h : G) : E hc := Quotient.mk _ ⟨i, x, h⟩

lemma mkE_eq_iff (hc : IsCechCocycle U g) {i j : ι} {x : U i} {y : U j} {a b : G} :
    mkE hc i x a = mkE hc j y b ↔ x.1 = y.1 ∧ b = a * g i j x.1 :=
  Quotient.eq (r := cechSetoid hc)

def proj (hc : IsCechCocycle U g) : E hc → X :=
  Quotient.lift (fun a => a.2.1.1) fun _ _ h => h.1

instance (hc : IsCechCocycle U g) : MulAction G (E hc) where
  smul a := Quotient.map (fun p => ⟨p.1, p.2.1, a * p.2.2⟩) fun _ _ h => ⟨h.1, by rw [h.2, mul_assoc]⟩
  one_smul := Quotient.ind fun p => congrArg (mkE hc p.1 p.2.1) (one_mul _)
  mul_smul _ _ := Quotient.ind fun p => congrArg (mkE hc p.1 p.2.1) (mul_assoc _ _ _)

lemma proj_isQuotientCoveringMap [TopologicalSpace G] [DiscreteTopology G] (hc : IsCechCocycle U g) :
    IsQuotientCoveringMap (proj hc) G := by
  have hcont : Continuous fun a : Σ i, U i × G => a.2.1.1 :=
    continuous_sigma fun i => continuous_subtype_val.comp continuous_fst
  refine
    { toIsQuotientMap := .of_comp continuous_quot_mk (continuous_quot_lift _ hcont) <|
        IsOpenMap.isQuotientMap
          (isOpenMap_sigma.2 fun i => (hc.1 i).isOpenMap_subtype_val.comp isOpenMap_fst) hcont
          fun x => let ⟨i, hx⟩ := hc.2.1 x; ⟨⟨i, ⟨x, hx⟩, 1⟩, rfl⟩
      continuous_const_smul := fun a => continuous_quot_lift _ <| continuous_quot_mk.comp <|
        continuous_sigma fun i => continuous_sigmaMk.comp <| continuous_fst.prodMk <|
          continuous_of_discreteTopology.comp continuous_snd
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    refine Quotient.inductionOn₂ e₁ e₂ fun ⟨i, ⟨x, hx⟩, a⟩ ⟨j, ⟨y, hy⟩, b⟩ =>
      ⟨fun (h : x = y) => ?_, fun ⟨c, h⟩ => (congrArg (proj hc) h).symm⟩
    subst h
    refine ⟨a * (b * g j i x)⁻¹, (mkE_eq_iff hc).2 ⟨rfl, ?_⟩⟩
    rw [mul_assoc, inv_mul_cancel_right]
  · refine Quotient.ind fun ⟨i, ⟨x, hx⟩, h⟩ => ?_
    refine ⟨Set.range (mkE hc i · h), IsOpen.mem_nhds ?_ ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    · refine isOpen_coinduced.2 <| isOpen_sigma_iff.2 fun j => isOpen_iff_mem_nhds.2 ?_
      rintro ⟨⟨y, hy⟩, k⟩ ⟨⟨z, hz⟩, e⟩
      obtain ⟨rfl, rfl⟩ := (mkE_eq_iff hc).1 e
      obtain ⟨V, hV, hzV, hVc⟩ := hc.2.2.1 i j z hz hy
      filter_upwards
        [((hV.inter (hc.1 i)).preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds ⟨hzV, hz⟩,
          ((isOpen_discrete {h * g i j z}).preimage continuous_snd).mem_nhds rfl]
      rintro ⟨⟨w, hw⟩, _⟩ ⟨hwV, hwi⟩ rfl
      exact ⟨⟨w, hwi⟩, (mkE_eq_iff hc).2 ⟨rfl, by rw [hVc w hwV hwi hw]⟩⟩
    · rintro a ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, v, e⟩
      have := ((mkE_eq_iff hc).1 e).2
      rw [hc.2.2.2.1 i _ v.2, mul_one] at this
      exact mul_eq_right.1 this

def pref (g : ι → ι → X → G) (i₀ : ι) {x₀ : X} (γ : Path x₀ x₀) {m : ℕ}
    (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) (n : ℕ) : G :=
  g i₀ (α 0) x₀ * (((List.finRange m).map fun k =>
    g (α k.castSucc) (α k.succ) (γ (t k.succ.castSucc))).take n).prod

lemma mkE_step_agree (hc : IsCechCocycle U g) (i₀ : ι) {x₀ : X} (γ : Path x₀ x₀)
    {m : ℕ} (t : Fin (m + 2) → unitInterval) (α : Fin (m + 1) → ι) (hm : Monotone t)
    (hU : ∀ k : Fin (m + 1), ∀ s, t k.castSucc ≤ s → s ≤ t k.succ → γ s ∈ U (α k))
    (s : unitInterval) (a b : Fin (m + 1)) (hab : a ≤ b)
    (ha : t a.castSucc ≤ s) (ha' : s ≤ t a.succ) (hb : t b.castSucc ≤ s) (hb' : s ≤ t b.succ) :
    mkE hc (α a) ⟨γ s, hU a s ha ha'⟩ (pref g i₀ γ t α a) =
      mkE hc (α b) ⟨γ s, hU b s hb hb'⟩ (pref g i₀ γ t α b) := by
  induction b using Fin.induction with
  | zero => obtain rfl := Fin.le_zero_iff.1 hab; rfl
  | succ i ih =>
    obtain rfl | h := hab.eq_or_lt
    · rfl
    have e : t i.succ.castSucc = s := hb.antisymm (ha'.trans (hm (Fin.succ_le_castSucc_iff.2 h)))
    rw [ih (Fin.le_castSucc_iff.2 h)
      ((hm (Fin.castSucc_le_castSucc_iff.2 Fin.castSucc_lt_succ.le)).trans hb) e.ge, mkE_eq_iff]
    exact ⟨rfl, by simp [pref, List.prod_take_succ, mul_assoc, ← e]⟩

end OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1.H1 := by
  open OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H1 in
  intro X ι G _ _ x₀ U i₀ g hx₀ hc
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hp := proj_isQuotientCoveringMap hc
  let e₀ : proj hc ⁻¹' {x₀} := ⟨mkE hc i₀ ⟨x₀, hx₀⟩ 1, rfl⟩
  refine ⟨(MulEquiv.inv' G).symm.toMonoidHom.comp (hp.fundamentalGroupToMulOpposite e₀),
    fun γ m t α ⟨ht0, ht1, hle, hU⟩ => ?_⟩
  have hm : Monotone t := Fin.monotone_iff_le_succ.2 hle
  have hex : ∀ s, ∃ k : Fin (m + 1), t k.castSucc ≤ s ∧ s ≤ t k.succ := fun s => by
    have : ∀ k, s ≤ t k → ∃ j : Fin (m + 1), t j.castSucc ≤ s ∧ s ≤ t j.succ := fun k => by
      induction k using Fin.induction with
      | zero => exact fun h => ⟨0, ht0.le.trans s.2.1, h.trans (hm (Fin.zero_le _))⟩
      | succ k ih => exact fun h => (le_total (t k.castSucc) s).elim (fun h' => ⟨k, h', h⟩) ih
    exact this (Fin.last _) (ht1 ▸ unitInterval.le_one')
  choose k hk using hex
  let Γ := fun s => mkE hc (α (k s)) ⟨γ s, hU (k s) s (hk s).1 (hk s).2⟩ (pref g i₀ γ t α (k s))
  have hon : ∀ j s h1 h2, Γ s = mkE hc (α j) ⟨γ s, hU j s h1 h2⟩ (pref g i₀ γ t α j) := by
    intro j s h1 h2
    obtain h | h := le_total (k s) j
    · exact mkE_step_agree hc i₀ γ t α hm hU s _ _ h (hk s).1 (hk s).2 h1 h2
    · exact (mkE_step_agree hc i₀ γ t α hm hU s _ _ h h1 h2 (hk s).1 (hk s).2).symm
  have hΓ : Continuous Γ := by
    refine (locallyFinite_of_finite fun j : Fin (m + 1) => Set.Icc (t j.castSucc) (t j.succ)).continuous
      (Set.iUnion_eq_univ_iff.2 fun s => ⟨k s, hk s⟩) (fun _ => isClosed_Icc) fun j => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ?_ fun s => (hon j _ s.2.1 s.2.2).symm
    exact continuous_quot_mk.comp <| continuous_sigmaMk.comp <|
      ((γ.continuous.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const
  have h0 : Γ 0 = e₀.1 :=
    (hon 0 0 ht0.le unitInterval.nonneg').trans
      ((mkE_eq_iff hc).2 ⟨γ.source.symm, by simp [pref]⟩).symm
  have h1 : Γ 1 = (pref g i₀ γ t α m * g (α (Fin.last m)) i₀ x₀) • e₀.1 :=
    (hon (Fin.last m) 1 unitInterval.le_one' (unitInterval.le_one'.trans_eq ht1.symm)).trans
      ((mkE_eq_iff hc).2 ⟨γ.target, by simp⟩)
  have key : hp.fundamentalGroupToMulOpposite e₀ (FundamentalGroup.fromPath (Quotient.mk _ γ)) =
      .op (pref g i₀ γ t α m * g (α (Fin.last m)) i₀ x₀) :=
    hp.fundamentalGroupToMulOpposite_apply_eq_Iff.2 <| h1.symm.trans <| DFunLike.congr_fun
      ((hp.isCoveringMap.eq_liftPath_iff' (γ := γ.toContinuousMap) (e := e₀.1)
        (γ.source.trans e₀.2.symm) (Γ := ⟨Γ, hΓ⟩)).2 ⟨rfl, h0⟩) 1
  rw [pref, List.take_of_length_le (by simp)] at key
  exact congrArg (MulEquiv.inv' G).symm key
