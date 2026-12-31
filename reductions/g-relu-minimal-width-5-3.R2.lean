import OMAStatements.S_g_relu_minimal_width_5_3
import Mathlib

/-!
The two inputs are purely topological. H1 asks for a norm preserving cone
whose double suspension is essential. In homotopy groups this follows from
the surjection π₄(S²) → π₅(S³), nontriviality of π₅(S³), and injectivity of
π₅(S³) → π₆(S⁴). H2 is a separation theorem for a homeomorphism on seven
coordinates. It is proved separately by isolating a complex normal coordinate
and extending a nonvanishing complex function from a three-sphere.

The argument below changes all affine and rectifier layers simultaneously
on a thick disk. This strengthens the projected approximation at zero padding:
the estimate also holds as the last two input coordinates vary. The spectral
perturbation follows Chu and Weinkove and Shmalo.
-/

namespace OMA.R_g_relu_minimal_width_5_3_R2
open OMA.S_g_relu_minimal_width_5_3 Set Metric

def H1 : Prop :=
  ∃ F : Vec 5 → Vec 3, Continuous F ∧ (∀ x, ‖F x‖ = ‖x‖) ∧
    ¬ ∃ c : Vec 3 × ℂ,
    ∃ f g : C({p : Vec 5 × ℂ // p ≠ 0}, {q : Vec 3 × ℂ // q ≠ 0}),
      (∀ x, (f x).val = (F x.val.1, x.val.2)) ∧ (∀ x, (g x).val = c) ∧ f.Homotopic g

def H2 : Prop :=
  ∀ F : Vec 5 → Vec 3, Continuous F → (∀ x, ‖F x‖ = ‖x‖) →
  ∀ H : (Vec 5 × ℂ) ≃ₜ (Vec 3 × ℝ × Vec 3),
    (∀ p, ‖p‖ ≤ 4 → ‖(H p).1 - F p.1‖ < 1/2) →
    ∃ c : Vec 3 × ℂ,
    ∃ f g : C({p : Vec 5 × ℂ // p ≠ 0}, {q : Vec 3 × ℂ // q ≠ 0}),
      (∀ x, (f x).val = (F x.val.1, x.val.2)) ∧ (∀ x, (g x).val = c) ∧ f.Homotopic g

lemma thicken {F : Vec 5 → Vec 3} (hF : Continuous F)
    {g : Vec 5 → Vec 3} (hg : Net 7 g)
    (hfit : ∀ x, ‖x‖ ≤ 4 → ‖g x - F x‖ < 1/2) :
    ∃ H : (Vec 5 × ℂ) ≃ₜ (Vec 3 × ℝ × Vec 3), ∀ p, ‖p‖ ≤ 4 → ‖(H p).1 - F p.1‖ < 1/2 := by
  let crop {n : ℕ} (hn : n ≤ 7) (x : Vec 7) : Vec n := fun i => x (Fin.castLE hn i)

  let leak (s x : ℝ) : ℝ := max 0 x + s*x

  have leaky (s : ℝ) (hs : 0 < s) : ∃ h : Vec 7 ≃ₜ Vec 7, ∀ x i, h x i = leak s (x i) := by
    have hi : StrictMono (leak s) := fun _ _ h =>
      add_lt_add_of_le_of_lt (max_le_max le_rfl h.le) (mul_lt_mul_of_pos_left h hs)
    have ho : Function.Surjective (leak s) := by
      intro y
      rcases le_total y 0 with hy|hy
      · refine ⟨y / s,?_⟩
        unfold leak
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hy hs.le),zero_add,mul_div_cancel₀ _ hs.ne']
      · refine ⟨y / (1+s),?_⟩
        unfold leak
        rw [max_eq_right (div_nonneg hy (by positivity))]
        field_simp
    let e := (hi.orderIsoOfSurjective _ ho).toHomeomorph
    exact ⟨Homeomorph.piCongrRight (fun _ : Fin 7 => e),fun _ _ => rfl⟩

  let Deforms {n k : ℕ} (hn : n ≤ 7) (hk : k ≤ 7) (f : Vec n → Vec k) : Prop :=
    ∃ (U : ℝ → Vec 7 → Vec 7) (B : Set ℝ), Continuous (fun p : ℝ × Vec 7 => U p.1 p.2) ∧
      (∀ x, crop hk (U 0 x) = f (crop hn x)) ∧ B.Finite ∧
      ∀ s, 0 < s → s ∉ B → ∃ h : Vec 7 ≃ₜ Vec 7, ∀ x, h x = U s x

  have joinSteps {n k m : ℕ} {hn : n ≤ 7} {hk : k ≤ 7} {hm : m ≤ 7}
      {f : Vec n → Vec k} {g : Vec k → Vec m} (hf : Deforms hn hk f) (hg : Deforms hk hm g) :
      Deforms hn hm (fun x => g (f x)) := by
    obtain ⟨U,B,hU,hU0,hB,hu⟩ := hf
    obtain ⟨T,C,hT,hT0,hC,ht⟩ := hg
    refine ⟨fun s x => T s (U s x),B ∪ C,hT.comp (continuous_fst.prodMk hU),?_,hB.union hC,?_⟩
    · intro x; rw [hT0,hU0]
    · intro s hs h
      obtain ⟨u,he⟩ := hu s hs (fun hb => h (Or.inl hb))
      obtain ⟨t,he'⟩ := ht s hs (fun hc => h (Or.inr hc))
      exact ⟨u.trans t, fun x => by rw [Homeomorph.trans_apply,he,he']⟩

  have affine {n k : ℕ} (hn : n ≤ 7) (hk : k ≤ 7)
      (A : Fin k → Fin n → ℝ) (b : Vec k) : Deforms hn hk (layer A b) := by
    let T : Vec 7 →ₗ[ℝ] Vec 7 :=
      { toFun := fun x j => if h : j.val < k then ∑ i, A ⟨j.val,h⟩ i * crop hn x i else 0
        map_add' := by
          intro x y; funext j; by_cases hj : j.val < k <;> simp [crop,hj,mul_add,Finset.sum_add_distrib]
        map_smul' := by
          intro a x; funext j; by_cases hj : j.val < k <;> simp [crop,hj,Finset.mul_sum,mul_left_comm] }
    let c : Vec 7 := fun j => if h : j.val < k then b ⟨j.val,h⟩ else 0
    have ht := T.continuous_of_finiteDimensional
    refine ⟨fun s x => c + (T x - s • x), {s | Module.End.HasEigenvalue T s},
      (by fun_prop),?_,Module.End.finite_hasEigenvalue T,?_⟩
    · intro x; funext i; simp [crop,layer,T,c,Fin.castLE]
    · intro s _ hs
      let L := T - s • LinearMap.id
      have hinj : Function.Injective L := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro x hx
        by_contra he
        exact hs (Module.End.hasEigenvalue_of_hasEigenvector (x := x)
          ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hx),he⟩)
      let e := (LinearEquiv.ofBijective L
        ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
      exact ⟨e.toHomeomorph.trans (Homeomorph.addLeft c),fun _ => rfl⟩

  have act {k : ℕ} (hk : k ≤ 7) : Deforms hk hk (fun x j => max 0 (x j)) := by
    refine ⟨fun s x j => leak s (x j),∅,(by unfold leak; fun_prop),?_,finite_empty,?_⟩
    · intro x; funext i; simp [crop,leak]
    · intro s hs _
      obtain ⟨e,he⟩ := leaky s hs
      exact ⟨e,fun x => funext (he x)⟩

  have deform_net {n m : ℕ} {f : Vec n → Vec m} (hf : Net 7 f) (hn : n ≤ 7) (hm : m ≤ 7) :
      Deforms hn hm f := by
    induction hf with
    | last A b => exact affine hn hm A b
    | @hidden n k m A b tail hk _ ih =>
      let r : Vec k → Vec k := fun v j => max 0 (v j)
      have fj := @joinSteps n k k hn hk hk (layer A b) r (affine hn hk A b) (act hk)
      exact @joinSteps n k m hn hk hm (fun x => r (layer A b x)) tail fj (ih hk hm)

  let splitV (n m : ℕ) : Vec (n+m) ≃ₜ Vec n × Vec m :=
    (Homeomorph.piCongrLeft (Y := fun _ : Fin (n+m) => ℝ) finSumFinEquiv).symm.trans
      Homeomorph.sumArrowHomeomorphProdArrow

  let oneReal : Vec 1 ≃ₜ ℝ :=
    { toFun := fun f => f 0
      invFun := fun r _ => r
      left_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0]
      right_inv := fun _ => rfl
      continuous_toFun := continuous_apply _
      continuous_invFun := by fun_prop }

  let intoD : Vec 7 ≃ₜ (Vec 5 × ℂ) := (splitV 5 2).trans <| (Homeomorph.refl (Vec 5)).prodCongr
      ((Homeomorph.piFinTwo (fun _ => ℝ)).trans Complex.equivRealProdCLM.toHomeomorph.symm)

  let intoW : Vec 7 ≃ₜ (Vec 3 × ℝ × Vec 3) := (splitV 3 4).trans <| (Homeomorph.refl (Vec 3)).prodCongr
      ((splitV 1 3).trans (oneReal.prodCongr (Homeomorph.refl (Vec 3))))

  have cropD (x : Vec 7) : crop (by decide : 5 ≤ 7) x = (intoD x).1 := rfl
  have cropW (x : Vec 7) : crop (by decide : 3 ≤ 7) x = (intoW x).1 := rfl

  obtain ⟨U,B,hU,hzero,hfin,hgood⟩ := deform_net hg (by decide) (by decide)
  let J : ℝ × (Vec 5 × ℂ) → (Vec 3) := fun p => (intoW (U p.1 (intoD.symm p.2))).1
  have hJ : Continuous J :=
    (intoW.continuous.comp (hU.comp
      (continuous_fst.prodMk (intoD.symm.continuous.comp continuous_snd)))).fst
  have h0 (x : (Vec 5 × ℂ)) : J (0,x) = g x.1 := by
    change (intoW (U 0 (intoD.symm x))).1 = _
    rw [← cropW,hzero,cropD,Homeomorph.apply_symm_apply]
  let S : Set (ℝ × (Vec 5 × ℂ)) := {p | ‖J p - F p.2.1‖ < 1/2}
  have hS : IsOpen S :=
    isOpen_lt (hJ.sub (hF.comp continuous_snd.fst)).norm continuous_const
  have hin : ({0} : Set ℝ) ×ˢ closedBall (0 : (Vec 5 × ℂ)) 4 ⊆ S := by
    rintro ⟨s,x⟩ ⟨(hs : s = 0),hx⟩
    subst s
    change ‖J (0,x) - F x.1‖ < 1/2
    rw [h0]
    exact hfit _ (norm_prod_le_iff.mp (mem_closedBall_zero_iff.mp hx)).1
  obtain ⟨u,v,hu,_,h0u,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) hS hin
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hu _ (h0u (mem_singleton _))
  obtain ⟨s,⟨hs,hs'⟩,hsB⟩ := (Set.Ioo_infinite hδ).exists_notMem_finite hfin
  obtain ⟨e,he⟩ := hgood s hs hsB
  have hsu : s ∈ u := hsub (by simpa [mem_ball,abs_of_pos hs] using hs')
  refine ⟨(intoD.symm.trans e).trans intoW, ?_⟩
  intro p hp
  change ‖(intoW (e (intoD.symm p))).1 - F p.1‖ < 1/2
  rw [he]
  exact huv (a := (s,p)) ⟨hsu,hv (mem_closedBall_zero_iff.mpr hp)⟩

theorem main : H1 → H2 → type_of% @OMA.S_g_relu_minimal_width_5_3.main := by
  rintro ⟨F,hf,hn,he⟩ separate hu
  obtain ⟨g,hg,hfit⟩ := hu F hf (closedBall 0 4) (isCompact_closedBall _ _)
    (1/2) (by norm_num)
  have h : ∀ x, ‖x‖ ≤ 4 → ‖g x - F x‖ < 1/2 := by
    intro x hx
    apply (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/2)).mpr
    intro i
    exact hfit x (mem_closedBall_zero_iff.mpr hx) i
  obtain ⟨H,hH⟩ := thicken hf hg h
  exact he (separate F hf hn H hH)

end OMA.R_g_relu_minimal_width_5_3_R2
