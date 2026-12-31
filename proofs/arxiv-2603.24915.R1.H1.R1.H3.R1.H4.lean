import OMAReductions.R_arxiv_2603_24915_R1_H1_R1_H3_R1
import Mathlib

/-!
# A single moving line suffices

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
Conjugate the given element by a lift of a change of basis. This can move
any nonzero vector to any independent vector while fixing E[p]. For a
dependent target, use one intermediate vector. The argument includes p = 2.
-/

noncomputable section
open WeierstrassCurve OMA.S_arxiv_2603_24915 Matrix
open scoped Classical MatrixGroups
namespace TwoCurveOrbit

variable {p : ℕ} [Fact p.Prime]

abbrev Plane (p : ℕ) := Fin 2 → ZMod p

def wedge (u v : Plane p) : ZMod p := u 0 * v 1 - v 0 * u 1

theorem complement (u : Plane p) (hu : u ≠ 0) :
    ∃ v : Plane p, wedge u v ≠ 0 := by
  by_cases hz : u 0 = 0
  · have hn : u 1 ≠ 0 := by
      intro t
      apply hu
      ext i
      fin_cases i <;> simp [hz,t]
    exact ⟨![1,0],by simp [wedge, hn]⟩
  · exact ⟨![0,1],by simp [wedge,hz]⟩

theorem collinear (u v : Plane p) (hu : u ≠ 0) (h : wedge u v = 0) :
    ∃ a : ZMod p, v = a • u := by
  unfold wedge at h
  by_cases hz : u 0 = 0
  · have hn : u 1 ≠ 0 := by
      intro t
      apply hu
      ext i
      fin_cases i <;> simp [hz,t]
    have vz : v 0 = 0 := by simpa [hz,hn] using h
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i <;> simp [hz,vz,div_mul_cancel₀ _ hn]
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp [div_mul_cancel₀ _ hz]
    · change v 1 = v 0 / u 0 * u 1
      field_simp
      linear_combination h

theorem bridge (u v : Plane p) (hu : u ≠ 0) (hv : v ≠ 0) (h : wedge u v = 0) :
    ∃ w : Plane p, wedge u w ≠ 0 ∧ wedge w v ≠ 0 := by
  obtain ⟨a,rfl⟩ := collinear u v hu h
  have ha : a ≠ 0 := by intro z; apply hv; rw [z,zero_smul]
  obtain ⟨w, hw⟩ := complement u hu
  refine ⟨w,hw,?_⟩
  rw [show wedge w (a • u) = -(a * wedge u w) by simp [wedge]; ring]
  exact neg_ne_zero.mpr (mul_ne_zero ha hw)

def frame (u v : Plane p) (h : wedge u v ≠ 0) : GL (Fin 2) (ZMod p) :=
  GeneralLinearGroup.mkOfDetNeZero !![u 0, v 0; u 1, v 1] (by
    simpa [det_fin_two, wedge] using h)

theorem left_column (u v : Plane p) (h : wedge u v ≠ 0) :
    (frame u v h).val *ᵥ ![1,0] = u := by
  ext i
  fin_cases i <;> simp [frame, GeneralLinearGroup.mkOfDetNeZero, mulVec, dotProduct,
    Fin.sum_univ_two]

theorem right_column (u v : Plane p) (h : wedge u v ≠ 0) :
    (frame u v h).val *ᵥ ![0,1] = v := by
  ext i
  fin_cases i <;> simp [frame, GeneralLinearGroup.mkOfDetNeZero, mulVec, dotProduct,
    Fin.sum_univ_two]

theorem change_basis (u v x y : Plane p) (h : wedge u v ≠ 0) (k : wedge x y ≠ 0) :
    ∃ g : GL (Fin 2) (ZMod p), g.val *ᵥ u = x ∧ g.val *ᵥ v = y := by
  let g := frame x y k * (frame u v h)⁻¹
  have eq : g.val * (frame u v h).val = (frame x y k).val :=
    congrArg Units.val (show g * frame u v h = frame x y k by simp [g])
  refine ⟨g,?_,?_⟩
  · calc
      _ = g.val *ᵥ ((frame u v h).val *ᵥ ![1,0]) := by rw [left_column]
      _ = x := by rw [mulVec_mulVec, eq, left_column]
  · calc
      _ = g.val *ᵥ ((frame u v h).val *ᵥ ![0,1]) := by rw [right_column]
      _ = y := by rw [mulVec_mulVec, eq, right_column]

abbrev G := Qbar ≃ₐ[ℚ] Qbar

abbrev act (E : WeierstrassCurve ℚ) (σ : G) : Points E →+ Points E :=
  Affine.Point.map (W' := E) σ.toAlgHom

theorem combine (E : WeierstrassCurve ℚ) (g h : G) (P : Points E) :
    act E (g * h) P = act E g (act E h P) := by
  cases P <;> rfl

theorem undo (E : WeierstrassCurve ℚ) (g : G) (P : Points E) :
    act E g⁻¹ (act E g P) = P := by
  rw [← combine, inv_mul_cancel]
  cases P <;> rfl

omit [Fact p.Prime] in
theorem mapped (E : WeierstrassCurve ℚ) (g : G) {P : Points E} (h : p • P = 0) :
    p • act E g P = 0 := by rw [← map_nsmul, h, map_zero]

theorem nonzero (E : WeierstrassCurve ℚ) (g : G) {P : Points E} (h : P ≠ 0) :
    act E g P ≠ 0 := fun z => h (by rw [← undo E g P, z, map_zero])

theorem lift_ne {E : WeierstrassCurve ℚ}
    {e : Plane p →+ Points E} (onto : ∀ T, p • T = 0 → T ∈ e.range)
    {P : Points E} (hp : p • P = 0) (hne : P ≠ 0) :
    ∃ u : Plane p, u ≠ 0 ∧ e u = P := by
  obtain ⟨u,hu⟩ := onto P hp
  exact ⟨u,fun z => hne (by rw [← hu, z, map_zero]),hu⟩

theorem single {E : WeierstrassCurve ℚ}
    {e : Plane p →+ Points E} (onto : ∀ T, p • T = 0 → T ∈ e.range)
    (lift : ∀ g : GL (Fin 2) (ZMod p), ∃ σ : G, ∀ v, act E σ (e v) = e (g.val *ᵥ v))
    {P Q : Points E} (hp : p • P = 0) (p0 : P ≠ 0) (hq : p • Q = 0) (q0 : Q ≠ 0) :
    ∃ g : G, act E g P = Q := by
  obtain ⟨u,hu,rfl⟩ := lift_ne onto hp p0
  obtain ⟨v,hv,rfl⟩ := lift_ne onto hq q0
  obtain ⟨x,hx⟩ := complement u hu
  obtain ⟨y,hy⟩ := complement v hv
  obtain ⟨A,a,-⟩ := change_basis u x v y hx hy
  obtain ⟨g,hg⟩ := lift A
  exact ⟨g, by rw [hg, a]⟩

theorem correction (E F : WeierstrassCurve ℚ)
    {e : Plane p →+ Points F} (onto : ∀ T, p • T = 0 → T ∈ e.range)
    (lift : ∀ g : GL (Fin 2) (ZMod p), ∃ σ : G, ∀ v, act F σ (e v) = e (g.val *ᵥ v))
    (σ : G) (P : Points F) (hp : p • P = 0)
    (fix : ∀ T : Points E, p • T = 0 → act E σ T = T)
    (move : ∀ a : ℤ, act F σ P ≠ a • P)
    {X Y : Points F} (hx : p • X = 0) (x0 : X ≠ 0) (hy : p • Y = 0) (y0 : Y ≠ 0) :
    ∃ g : G, (∀ T : Points E, p • T = 0 → act E g T = T) ∧ act F g X = Y := by
  have pn : P ≠ 0 := fun z => move 0 (by rw [z, map_zero, zero_zsmul])
  obtain ⟨u,hu,eu⟩ := lift_ne onto hp pn
  obtain ⟨v,-,ev⟩ := lift_ne onto (mapped F σ hp) (nonzero F σ pn)
  have ind : wedge u v ≠ 0 := by
    intro dep
    obtain ⟨a,rfl⟩ := collinear u v hu dep
    apply move (a.val : ℤ)
    rw [← ev, ← eu, ← map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have step (x y : Plane p) (b : wedge x y ≠ 0) :
      ∃ g : G, (∀ T : Points E, p • T = 0 → act E g T = T) ∧ act F g (e x) = e y := by
    obtain ⟨A,a,c⟩ := change_basis u v x y ind b
    obtain ⟨g,hg⟩ := lift A
    have h1 : act F g P = e x := by rw [← eu, hg, a]
    have h2 : act F g (act F σ P) = e y := by rw [← ev, hg, c]
    refine ⟨g * σ * g⁻¹, ?_, ?_⟩
    · intro T ht
      rw [combine, combine, fix _ (mapped E g⁻¹ ht), ← combine, mul_inv_cancel]
      cases T <;> rfl
    · rw [combine, combine, ← h1, undo, h2]
  obtain ⟨x,hx',rfl⟩ := lift_ne onto hx x0
  obtain ⟨y,hy',rfl⟩ := lift_ne onto hy y0
  by_cases dep : wedge x y = 0
  · obtain ⟨w,m,n⟩ := bridge x y hx' hy' dep
    obtain ⟨a,fa,ha⟩ := step x w m
    obtain ⟨b,fb,hb⟩ := step w y n
    exact ⟨b*a, fun T ht => by rw [combine, fa T ht, fb T ht], by rw [combine, ha, hb]⟩
  · exact step x y dep

end TwoCurveOrbit
open TwoCurveOrbit

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H1_R1_H3_R1.H4 := by
  intro p hp E F
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  rintro ⟨e,⟨-,oe⟩,le⟩ ⟨f,⟨-,of'⟩,lf⟩ ⟨σ,P,hP,fix,mv⟩ x y
  obtain ⟨g,hg⟩ := single oe le x.1.val.property x.1.property y.1.val.property y.1.property
  obtain ⟨h,fh,hh⟩ := correction E F of' lf σ P hP fix mv
    (mapped F g x.2.val.property) (nonzero F g x.2.property) y.2.val.property y.2.property
  exact ⟨h*g, (combine E h g _).trans (by rw [hg, fh _ y.1.val.property]),
    (combine F h g _).trans hh⟩
