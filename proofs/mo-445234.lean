import OMAStatements.S_mo_445234
import Mathlib.Tactic.Abel

open Set CategoryTheory OMA.S_mo_445234

namespace OMA.P_mo_445234

private theorem finite_symmetries {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Set (Finset V)} {G : Subgroup (V ≃ᵃⁱ[ℝ] V)}
    (hd : (Differences P).Finite) (hs : Submodule.span ℝ (Differences P) = ⊤)
    (hg : ∀ (g : G) (K : Finset V), K ∈ P → ∃ L ∈ P, ∀ x ∈ K, g.val x ∈ L)
    (ha : ∀ g : G, (∃ d : V, ∀ x, g.val x = x + d) → g = 1) : Finite G := by
  have hmap (g : G) {d : V} (h : d ∈ Differences P) :
      g.val.linearIsometryEquiv d ∈ Differences P := by
    obtain ⟨K, hK, x, hx, y, hy, rfl⟩ := h
    obtain ⟨L, hL, hf⟩ := hg g K hK
    exact ⟨L, hL, _, hf x hx, _, hf y hy, (g.val.map_vsub x y).symm⟩
  let act : G → Differences P → Differences P :=
    fun g d => ⟨g.val.linearIsometryEquiv d.val, hmap g d.property⟩
  have := hd.to_subtype
  apply Finite.of_injective act
  intro g h eq
  have hlin : g.val.linearIsometryEquiv.toLinearEquiv.toLinearMap =
      h.val.linearIsometryEquiv.toLinearEquiv.toLinearMap :=
    LinearMap.ext_on hs (fun x hx => congrArg Subtype.val (congrFun eq ⟨x,hx⟩))
  have he (x : V) : g.val x - g.val 0 = h.val x - h.val 0 :=
    (g.val.map_vsub x 0).symm.trans ((DFunLike.congr_fun hlin (x - 0)).trans (h.val.map_vsub x 0))
  apply mul_inv_eq_one.mp
  apply ha
  refine ⟨g.val 0 - h.val 0, ?_⟩
  intro y
  change g.val (h.val.symm y) = y + (g.val 0 - h.val 0)
  have ht := he (h.val.symm y)
  rw [h.val.apply_symm_apply] at ht
  calc
    _ = g.val (h.val.symm y) - g.val 0 + g.val 0 := (sub_add_cancel _ _).symm
    _ = _ := by rw [ht]; abel

private theorem finite_support {B : Type*} [Ring B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    {X : Type*} (e : X → B) (hi : ∀ i, e i * e i = e i)
    (hz : ∀ i j, i ≠ j → e i * e j = 0) : {i | e i ≠ 0}.Finite := by
  let S := {i | e i ≠ 0}
  have hl : LinearIndependent ℂ (fun i : S => e i.val) := by
    apply linearIndependent_iff'.mpr
    intro s c hc i hmem
    have h : (∑ j ∈ s, c j • e j.val) * e i.val = 0 := by rw [hc, zero_mul]
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hmem, smul_mul_assoc, hi] at h
    · exact (smul_eq_zero.mp h).resolve_right i.property
    · intro j _ hji
      rw [smul_mul_assoc, hz _ _ (fun h => hji (Subtype.ext h)), smul_zero]
  exact Set.finite_coe_iff.mp hl.finite

end OMA.P_mo_445234

open OMA.P_mo_445234

theorem OMA.solution : type_of% @OMA.S_mo_445234.main := by
  intro V _ _ P G hP hd hs hg ha
  have : Finite G := finite_symmetries hd hs hg ha
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro _ A _ u hu hz hc Φ
  let e (x : P) := Φ (u (𝟙 x))
  let S := {x | e x ≠ 0}
  have hS : S.Finite := by
    apply finite_support e
    · intro x
      unfold e
      rw [← map_mul, hc, Category.id_comp]
    · intro x y h
      unfold e
      rw [← map_mul, hz x y h, map_zero]
  constructor
  · intro hinj
    have : Infinite P := Set.infinite_coe_iff.mpr hP
    apply Set.infinite_univ (α := P)
    apply hS.subset
    intro x _
    exact fun h => hu x (hinj (h.trans (map_zero Φ).symm))
  · refine ⟨S, hS, ?_⟩
    intro x y f
    have hleft : e x * Φ (u f) = Φ (u f) := by
      unfold e
      rw [← map_mul, hc, Category.id_comp]
    have hright : Φ (u f) * e y = Φ (u f) := by
      unfold e
      rw [← map_mul, hc, Category.comp_id]
    have hxy : Φ (u f) * Φ (u (Groupoid.inv f)) = e x := by
      rw [← map_mul, hc, Groupoid.comp_inv]
    have hyx : Φ (u (Groupoid.inv f)) * Φ (u f) = e y := by
      rw [← map_mul, hc, Groupoid.inv_comp]
    have hx : Φ (u f) ≠ 0 ↔ x ∈ S := by
      constructor
      · intro hn he
        apply hn
        rw [← hleft, show e x = 0 from he, zero_mul]
      · intro hn hf
        apply hn
        rw [← hxy, hf, zero_mul]
    have hy : Φ (u f) ≠ 0 ↔ y ∈ S := by
      constructor
      · intro hn he
        apply hn
        rw [← hright, show e y = 0 from he, mul_zero]
      · intro hn hf
        apply hn
        rw [← hyx, hf, mul_zero]
    exact ⟨hx.symm.trans hy, hx⟩
