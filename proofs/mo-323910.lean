import OMAStatements.S_mo_323910

/-!
The proof uses the algebraic zero test for an invertible function.
Because the ambient dimension is finite, a single sum of squares can
pin down all coordinates together with any one additional function.
The metric part of the argument then needs only the coordinatewise
local Lipschitz bounds and second countability of the chart domains.

For related background on Lipschitz algebras, see Lei Li and Ya-Shu Wang,
"How Lipschitz Functions Characterize the Underlying Metric Spaces".
-/

open Set Filter Topology OMA.S_mo_323910
open scoped NNReal

namespace OMA.P_mo_323910
noncomputable section
variable {X : Type} [MetricSpace X] {n : ℕ} {S : Set (Plane n)}

def consts (X : Type) [MetricSpace X] : ℝ →+* L X where
  toFun r := ⟨fun _ => r, LocallyLipschitz.const r⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma fixed (χ : L X →+* ℝ) (r : ℝ) : χ (consts X r) = r :=
  Real.ringHom_apply (χ.comp (consts X)) r

lemma locally (a : L X) : LocallyLipschitz a.val := a.property

lemma reciprocal (a : L X) (h : ∀ x, a.val x ≠ 0) :
    LocallyLipschitz (fun x => (a.val x)⁻¹) := by
  intro x
  obtain ⟨K,U,hU,hK⟩ := locally a x
  have hd : ContDiffAt ℝ 1 (fun r : ℝ => r⁻¹) (a.val x) :=
    contDiffAt_id.inv (h x)
  obtain ⟨J,V,hV,hJ⟩ := hd.exists_lipschitzOnWith
  refine ⟨J*K, U ∩ a.val ⁻¹' V, inter_mem hU ((locally a).continuous.continuousAt hV), ?_⟩
  exact hJ.comp (hK.mono inter_subset_left)
    ((mapsTo_preimage _ _).mono_left inter_subset_right)

lemma zeroPoint (χ : L X →+* ℝ) (a : L X) (ha : χ a = 0) :
    ∃ x, ev x a = 0 := by
  by_contra! h
  let b : L X := ⟨_, reciprocal a h⟩
  have hab : a * b = 1 := by
    apply Subtype.ext
    funext x
    exact mul_inv_cancel₀ (h x)
  have hh := congrArg χ hab
  simp [ha] at hh

def coord (S : Set (Plane n)) (i : Fin n) : L ↥S :=
  ⟨fun x => x.val i, (LipschitzWith.of_dist_le_mul (K := 1)
    (fun x y => by simpa [Subtype.dist_eq] using dist_le_pi_dist x.val y.val i)).locallyLipschitz⟩

/-- A finite set of prescribed values at a real character is attained
simultaneously, by applying the zero test to one sum of squares. -/
lemma simultaneous (χ : L X →+* ℝ) (a : Fin n → L X) (b : L X) :
    ∃ x : X, (∀ i, ev x (a i) = χ (a i)) ∧ ev x b = χ b := by
  let diff (s : L X) := s - consts X (χ s)
  let Q : L X := (∑ i, (diff (a i))^2) + (diff b)^2
  have hQ : χ Q = 0 := by simp [Q,diff,fixed]
  obtain ⟨x,hx⟩ := zeroPoint χ Q hQ
  simp only [Q, diff, map_add, map_sum, map_pow, map_sub, fixed] at hx
  have hnonneg : 0 ≤ ∑ i, (ev x (a i) - χ (a i))^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : (ev x b - χ b)^2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  rw [hb,add_zero] at hx
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hx
  refine ⟨x,fun i => ?_,?_⟩
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hz i (Finset.mem_univ i)))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb)

lemma separates {x y : S} (h : ∀ i, ev x (coord S i) = ev y (coord S i)) : x = y :=
  Subtype.ext (funext h)

lemma character (χ : L ↥S →+* ℝ) : ∃ x : S, ev x = χ := by
  obtain ⟨x,hx,_⟩ := simultaneous χ (coord S) 0
  refine ⟨x, ?_⟩
  apply RingHom.ext
  intro b
  obtain ⟨y,hy,hb⟩ := simultaneous χ (coord S) b
  have e := separates (x := x) (y := y) (fun i => (hx i).trans (hy i).symm)
  exact e.symm ▸ hb

lemma glue (X : Type) [MetricSpace X] : Gluing X := by
  intro ι U ho hc s hs
  choose j hj using iUnion_eq_univ_iff.mp hc
  let g (x : X) := (s (j x)).val ⟨x,hj x⟩
  have hg (i) (x : U i) : g x.val = (s i).val x :=
    hs (j x.val) i x.val (hj x.val) x.property
  have hL : LocallyLipschitz g := by
    intro x
    let i := j x
    have hx : x ∈ U i := hj x
    have hres : LocallyLipschitzOn (U i) g := by
      rw [locallyLipschitzOn_iff_restrict]
      have eq : (U i).domRestrict g = (s i).val := funext (hg i)
      rw [eq]
      exact locally _
    have he := hres hx
    rw [nhdsWithin_eq_nhds.mpr ((ho i).mem_nhds hx)] at he
    exact he
  refine ⟨⟨g,hL⟩,hg,?_⟩
  intro b hb
  apply Subtype.ext
  funext x
  exact hb (j x) ⟨x,hj x⟩

def pull {Y : Type} [MetricSpace Y] (f : X → Y) (hf : LocallyLipschitz f) :
    L Y →+* L X where
  toFun a := ⟨a.val ∘ f,(locally a).comp hf⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coordinatewise local Lipschitz bounds yield a common local bound,
including when the ambient space has dimension zero. -/
lemma reconstruct (φ : L ↥S →+* L X) :
    ∃! f : X → S, LocallyLipschitz f ∧
      ∀ (a : L ↥S) (x : X), (φ a).val x = a.val (f x) := by
  choose f hf using fun x : X => character ((ev x).comp φ)
  have he (a : L ↥S) (x : X) : (φ a).val x = a.val (f x) :=
    (RingHom.congr_fun (hf x) a).symm
  refine ⟨f,⟨?_,he⟩,?_⟩
  · have hloc (i : Fin n) : LocallyLipschitz (fun x => (f x).val i) := by
      have h : (fun x => (f x).val i) = (φ (coord S i)).val :=
        funext (fun x => (he (coord S i) x).symm)
      rw [h]
      exact locally _
    intro x
    choose K U hU hK using fun i => hloc i x
    refine ⟨Finset.univ.sup K, ⋂ i, U i, Filter.iInter_mem.mpr hU, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [Subtype.dist_eq]
    apply (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr
    intro i
    exact ((hK i).weaken (Finset.le_sup (f:=K) (Finset.mem_univ i))).dist_le_mul
      y (mem_iInter.mp hy i) z (mem_iInter.mp hz i)
  · intro g hg
    funext x
    apply separates
    intro i
    exact (hg.2 (coord S i) x).symm.trans (he (coord S i) x)

/-- A countable cover by locally Lipschitz charts refines to a countable
cover by Lipschitz charts, without enlarging the exceptional set. -/
lemma refineCharts {m : ℕ} {E : Set S} {ι : Type} [Countable ι]
    (D : ι → Set (Plane m)) (f : ∀ i, D i → S)
    (hf : ∀ i, LocallyLipschitz (f i)) (hc : ∀ x : S, x ∉ E → ∃ i z, f i z = x) :
    Parametrized m S E := by
  choose K U hU hL using fun i z => hf i z
  choose C hC hcov using fun i => TopologicalSpace.countable_cover_nhds (hU i)
  have hcnt : ∀ i, Countable ↥(C i) := fun i => (hC i).to_subtype
  let J := Σ i, ↥(C i)
  let V (j : J) : Set (Plane m) := {w | ∃ hw : w ∈ D j.1, (⟨w,hw⟩ : D j.1) ∈ U j.1 j.2.val}
  let r (j : J) (u : V j) : D j.1 := ⟨u.val, u.property.choose⟩
  have hr (j : J) (u : V j) : r j u ∈ U j.1 j.2.val := u.property.choose_spec
  refine ⟨J, inferInstance, V, fun j u => f j.1 (r j u),?_,?_⟩
  · intro j
    refine ⟨K j.1 j.2.val, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    exact (hL j.1 j.2.val).dist_le_mul (r j u) (hr j u) (r j v) (hr j v)
  · intro x hx
    obtain ⟨i,z,hz⟩ := hc x hx
    have hm : z ∈ ⋃ y ∈ C i, U i y := by rw [hcov i]; trivial
    obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.mp hm
    exact ⟨⟨i,y,hy⟩,⟨z.val,z.property,hzy⟩,hz⟩

lemma criterion (m : ℕ) (E : Set S) : Parametrized m S E ↔ CharacterTest m S E := by
  constructor
  · rintro ⟨ι,hι,D,f,hK,hcov⟩
    choose K hk using hK
    refine ⟨ι,hι,D,fun i => pull (f i) (hk i).locallyLipschitz,?_⟩
    intro χ hχ
    obtain ⟨x,rfl⟩ := character χ
    obtain ⟨i,z,hz⟩ := hcov x (fun hx => hχ x hx rfl)
    refine ⟨i,ev z,?_⟩
    rw [← hz]
    rfl
  · rintro ⟨ι,hι,D,φ,hcov⟩
    choose f hf using fun i => (reconstruct (φ i)).exists
    refine refineCharts D f (fun i => (hf i).1) ?_
    intro x hx
    have hn (y : S) (hy : y ∈ E) : ev x ≠ ev y := by
      intro h
      have hxy : x = y := separates (fun j => RingHom.congr_fun h (coord S j))
      exact hx (hxy.symm ▸ hy)
    obtain ⟨i,ψ,hψ⟩ := hcov (ev x) hn
    obtain ⟨z,rfl⟩ := character ψ
    refine ⟨i,z,?_⟩
    apply separates
    intro j
    exact ((hf i).2 (coord S j) z).symm.trans (RingHom.congr_fun hψ (coord S j))

end
end OMA.P_mo_323910

open OMA.P_mo_323910

theorem OMA.solution : type_of% @OMA.S_mo_323910.main := by
  refine ⟨fun X _ => glue X,?_⟩
  intro n S
  exact ⟨fun X _ φ => reconstruct φ,fun m E => criterion m E⟩
