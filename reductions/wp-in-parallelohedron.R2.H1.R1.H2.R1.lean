import OMAReductions.R_wp_in_parallelohedron_R2_H1_R1
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.ZLattice.Basic

/-
# Reduction of Even-Dimensional Mixed-Product Separation for Face-to-Face Parallelohedra

Reduces `OMA.R_wp_in_parallelohedron_R2_H1_R1.H2` (`wp-in-parallelohedron.R2.H1.R1.H2`) by:
1. Proving an unconditional centering normalization (`c ↦ 0`): translating `S` by `-c`
   preserves the contact set `C` and every mixed product `⟪v, z⟫ * ⟪v - 2 • (x - c), z⟫`,
   simplifying the hypotheses to origin-symmetric `P = convexHull ℝ S` with `0 ∈ interior P`.
2. Proving the `d = 2` case completely unconditionally via explicit positive-definite symmetric
   bilinear forms: showing `|C_edge / ±| ≤ 3` via `Λ / 2Λ` parity, characterizing `P` by its
   edge-contact half-spaces, and constructing an explicit positive-definite `Q` annihilating
   all contact-edge directions (giving `Q = α f₁⊗f₁ + ((α+β-1)/2)(f₁⊗f₂ + f₂⊗f₁) + β f₂⊗f₂`
   in the 3-pair hexagon case with `4 det Q = 2(α+β-1) + (1+α-β)(1+β-α) > 0`), then lifting
   `Q` by 2×2 Cholesky factorization to a separating linear functional `Φ` on `V → ℝ`.
3. Splitting the remaining even dimensions `4 ≤ d` into `H1` (`d = 4`, Delone 1929) and `H2`
   (even `d ≥ 6`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wp_in_parallelohedron_R2_H1_R1_H2_R1

open OMA.S_wp_in_parallelohedron Set Filter Topology
open scoped RealInnerProductSpace Pointwise

/-- Delone (1929) / 4D case of the mixed-product separation criterion for origin-symmetric
face-to-face lattice parallelohedra. -/
def H1 : Prop :=
  let V := EuclideanSpace ℝ (Fin 4)
  ∀ (S : Finset V) (b : Module.Basis (Fin 4) ℝ V),
    let P := convexHull ℝ (S : Set V)
    IsParallelohedron P → 0 ∈ interior P → (∀ x ∈ P, -x ∈ P) →
    (∀ x, ∃ u ∈ lattice b, x - u ∈ P) →
    (∀ v ∈ lattice b, v ≠ 0 → (∃ z ∈ P, z - v ∈ P) →
      ∃ f : V →ₗ[ℝ] ℝ, 0 < f v ∧ ∀ z ∈ P, 2 * f z ≤ f v ∧
        (2 * f z = f v ↔ z - v ∈ P)) →
    let C := {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P, z - v ∈ P}
    ∀ I : Finset V, (↑I : Set V) ⊆ C → I.card ≤ 5 → Disjoint
      (↑(Submodule.span ℝ {q : V → ℝ | ∃ v ∈ C, ∃ x ∈ S, x - v ∈ P ∧
        q = fun z => ⟪v, z⟫ * ⟪v - (2 : ℝ) • x, z⟫}) : Set (V → ℝ))
      (convexHull ℝ ((fun v z => ⟪v, z⟫ ^ 2) '' (↑I : Set V)))

/-- Higher even-dimensional case (`d` even, `6 ≤ d`) of the mixed-product separation criterion
for origin-symmetric face-to-face lattice parallelohedra. -/
def H2 : Prop :=
  ∀ d : ℕ, d % 2 = 0 → 6 ≤ d →
    let V := EuclideanSpace ℝ (Fin d)
    ∀ (S : Finset V) (b : Module.Basis (Fin d) ℝ V),
      let P := convexHull ℝ (S : Set V)
      IsParallelohedron P → 0 ∈ interior P → (∀ x ∈ P, -x ∈ P) →
      (∀ x, ∃ u ∈ lattice b, x - u ∈ P) →
      (∀ v ∈ lattice b, v ≠ 0 → (∃ z ∈ P, z - v ∈ P) →
        ∃ f : V →ₗ[ℝ] ℝ, 0 < f v ∧ ∀ z ∈ P, 2 * f z ≤ f v ∧
          (2 * f z = f v ↔ z - v ∈ P)) →
      let C := {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P, z - v ∈ P}
      ∀ I : Finset V, (↑I : Set V) ⊆ C → I.card ≤ d + 1 → Disjoint
        (↑(Submodule.span ℝ {q : V → ℝ | ∃ v ∈ C, ∃ x ∈ S, x - v ∈ P ∧
          q = fun z => ⟪v, z⟫ * ⟪v - (2 : ℝ) • x, z⟫}) : Set (V → ℝ))
        (convexHull ℝ ((fun v z => ⟪v, z⟫ ^ 2) '' (↑I : Set V)))

section

/-- Centering reduction: translating `S` by `-c` reduces the separation statement to `c = 0`. -/
private lemma shift_to_origin {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d)))
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d))
    (hP : IsParallelohedron (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : c ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hsym : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      c + c - x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (hcov : ∀ x, ∃ u ∈ lattice b, x - u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (hfaces : ∀ v ∈ lattice b, v ≠ 0 →
      (∃ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        z - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
      ∃ f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, 0 < f v ∧
        ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))), 2 * f (z - c) ≤ f v ∧
          (2 * f (z - c) = f v ↔ z - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) :
    let V := EuclideanSpace ℝ (Fin d)
    let T : V ≃ᵃ[ℝ] V := AffineEquiv.constVAdd ℝ V (-c)
    let S₀ : Finset V := by classical exact S.image T
    let P₀ : Set V := convexHull ℝ (S₀ : Set V)
    IsParallelohedron P₀ ∧ 0 ∈ interior P₀ ∧ (∀ x ∈ P₀, -x ∈ P₀) ∧
      (∀ x, ∃ u ∈ lattice b, x - u ∈ P₀) ∧
      (∀ v ∈ lattice b, v ≠ 0 → (∃ z ∈ P₀, z - v ∈ P₀) →
        ∃ f : V →ₗ[ℝ] ℝ, 0 < f v ∧ ∀ z ∈ P₀, 2 * f z ≤ f v ∧ (2 * f z = f v ↔ z - v ∈ P₀)) ∧
      ({v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ convexHull ℝ (S : Set V), z - v ∈ convexHull ℝ (S : Set V)} =
        {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P₀, z - v ∈ P₀}) ∧
      ({q : V → ℝ | ∃ v ∈ {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ convexHull ℝ (S : Set V), z - v ∈ convexHull ℝ (S : Set V)},
          ∃ x ∈ S, x - v ∈ convexHull ℝ (S : Set V) ∧
            q = fun z => ⟪v, z⟫ * ⟪v - (2 : ℝ) • (x - c), z⟫} =
       {q : V → ℝ | ∃ v ∈ {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P₀, z - v ∈ P₀},
          ∃ x ∈ S₀, x - v ∈ P₀ ∧
            q = fun z => ⟪v, z⟫ * ⟪v - (2 : ℝ) • x, z⟫}) := by
  classical
  intro V T S₀ P₀
  have hT_eq : ∀ x : V, T x = x - c := fun x => by
    change -c + x = x - c; abel
  have hP0_eq : P₀ = T '' convexHull ℝ (S : Set V) := by
    dsimp only [P₀, S₀]
    rw [Finset.coe_image]
    change convexHull ℝ (T.toAffineMap '' (S : Set V)) = T.toAffineMap '' convexHull ℝ (S : Set V)
    exact (AffineMap.image_convexHull T.toAffineMap (S : Set V)).symm
  have hmem_P0 : ∀ x : V, x - c ∈ P₀ ↔ x ∈ convexHull ℝ (S : Set V) := fun x => by
    rw [hP0_eq]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [hT_eq] at hyx
      rwa [← sub_left_inj.mp hyx]
    · intro hx; exact ⟨x, hx, hT_eq x⟩
  have hint_P0 : interior P₀ = T '' interior (convexHull ℝ (S : Set V)) := by
    rw [hP0_eq]
    have heq : (T : V → V) = Homeomorph.addLeft (-c) := rfl
    rw [heq]
    exact ((Homeomorph.addLeft (-c)).image_interior _).symm
  have h0_int : (0 : V) ∈ interior P₀ := by
    rw [hint_P0]; exact ⟨c, hc, by rw [hT_eq, sub_self]⟩
  have hP0_para : IsParallelohedron P₀ := by
    obtain ⟨b₀, hcov₀, hdisj₀⟩ := hP.2.2
    refine ⟨⟨S₀, rfl⟩, ⟨0, h0_int⟩, ⟨b₀, ?_, ?_⟩⟩
    · intro x
      obtain ⟨v, hv, hxv⟩ := hcov₀ (x + c)
      refine ⟨v, hv, ?_⟩
      have h1 : (x + c - v) - c ∈ P₀ := (hmem_P0 _).mpr hxv
      rwa [sub_right_comm, add_sub_cancel_right] at h1
    · intro v hv w hw hne
      rw [Set.disjoint_left]
      rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hz⟩
      rw [hint_P0] at hx₁ hx₂
      rcases hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases hx₂ with ⟨y₂, hy₂, rfl⟩
      rw [hT_eq, hT_eq] at hz
      have heq : v + y₁ = w + y₂ := by
        have h1 : (v + y₁) - c = (w + y₂) - c := by simpa [add_sub_assoc] using hz.symm
        exact sub_left_inj.mp h1
      exact Set.disjoint_left.mp (hdisj₀ v hv w hw hne) ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq.symm⟩
  have hP0_sym : ∀ x ∈ P₀, -x ∈ P₀ := by
    intro x hx
    rw [hP0_eq] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [hT_eq]
    have h1 : (c + c - y) - c ∈ P₀ := (hmem_P0 _).mpr (hsym y hy)
    rwa [show (c + c - y) - c = -(y - c) by abel] at h1
  have hP0_cov : ∀ x, ∃ u ∈ lattice b, x - u ∈ P₀ := by
    intro x
    obtain ⟨u, hu, hxu⟩ := hcov (x + c)
    refine ⟨u, hu, ?_⟩
    have h1 : (x + c - u) - c ∈ P₀ := (hmem_P0 _).mpr hxu
    rwa [sub_right_comm, add_sub_cancel_right] at h1
  have hC_eq : {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ convexHull ℝ (S : Set V), z - v ∈ convexHull ℝ (S : Set V)} =
      {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P₀, z - v ∈ P₀} := by
    ext v; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hne, z, hz, hzv⟩
      refine ⟨hv, hne, z - c, (hmem_P0 z).mpr hz, ?_⟩
      rw [sub_right_comm]; exact (hmem_P0 (z - v)).mpr hzv
    · rintro ⟨hv, hne, z, hz, hzv⟩
      refine ⟨hv, hne, z + c, (hmem_P0 (z + c)).mp (by simpa using hz), ?_⟩
      refine (hmem_P0 (z + c - v)).mp ?_
      rwa [sub_right_comm, add_sub_cancel_right]
  have hP0_faces : ∀ v ∈ lattice b, v ≠ 0 → (∃ z ∈ P₀, z - v ∈ P₀) →
      ∃ f : V →ₗ[ℝ] ℝ, 0 < f v ∧ ∀ z ∈ P₀, 2 * f z ≤ f v ∧ (2 * f z = f v ↔ z - v ∈ P₀) := by
    intro v hv hne ⟨z₀, hz₀, hz₀v⟩
    have hhit : ∃ z ∈ convexHull ℝ (S : Set V), z - v ∈ convexHull ℝ (S : Set V) :=
      ⟨z₀ + c, (hmem_P0 (z₀ + c)).mp (by simpa using hz₀),
        (hmem_P0 (z₀ + c - v)).mp (by rwa [sub_right_comm, add_sub_cancel_right])⟩
    obtain ⟨f, hfv, hf⟩ := hfaces v hv hne hhit
    refine ⟨f, hfv, fun z hz => ?_⟩
    have hz' : z + c ∈ convexHull ℝ (S : Set V) := (hmem_P0 (z + c)).mp (by simpa using hz)
    have hspec := hf (z + c) hz'
    rw [add_sub_cancel_right] at hspec
    refine ⟨hspec.1, ?_⟩
    rw [hspec.2, ← hmem_P0 (z + c - v), sub_right_comm, add_sub_cancel_right]
  have hQ_eq : {q : V → ℝ | ∃ v ∈ {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ convexHull ℝ (S : Set V), z - v ∈ convexHull ℝ (S : Set V)},
      ∃ x ∈ S, x - v ∈ convexHull ℝ (S : Set V) ∧
        q = fun z => ⟪v, z⟫ * ⟪v - (2 : ℝ) • (x - c), z⟫} =
    {q : V → ℝ | ∃ v ∈ {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P₀, z - v ∈ P₀},
      ∃ x ∈ S₀, x - v ∈ P₀ ∧
        q = fun z => ⟪v, z⟫ * ⟪v - (2 : ℝ) • x, z⟫} := by
    rw [hC_eq]
    ext q; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, x, hxS, hxv, rfl⟩
      refine ⟨v, hv, T x, Finset.mem_image_of_mem T hxS, ?_, ?_⟩
      · rw [hT_eq, sub_right_comm]; exact (hmem_P0 (x - v)).mpr hxv
      · funext z; rw [hT_eq]
    · rintro ⟨v, hv, y, hyS0, hyv, rfl⟩
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hyS0
      refine ⟨v, hv, x, hxS, ?_, ?_⟩
      · rw [hT_eq, sub_right_comm] at hyv; exact (hmem_P0 (x - v)).mp hyv
      · funext z; rw [hT_eq]
  exact ⟨hP0_para, h0_int, hP0_sym, hP0_cov, hP0_faces, hC_eq, hQ_eq⟩

/-- Duality bridge in `ℝ^2`: a positive-definite symmetric bilinear form `Q` annihilating every
contact mixed product separates the span of mixed products from the convex hull of contact squares. -/
private lemma disjoint_of_posdef_form_2d
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (C : Set (EuclideanSpace ℝ (Fin 2)))
    (hC_ne : ∀ v ∈ C, v ≠ 0)
    (I : Finset (EuclideanSpace ℝ (Fin 2))) (hIC : (I : Set _) ⊆ C)
    (Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hQ_sym : ∀ u w, Q u w = Q w u)
    (hQ_pos : ∀ u, u ≠ 0 → 0 < Q u u)
    (hQ_zero : ∀ v ∈ C, ∀ x ∈ S, x - v ∈ convexHull ℝ (S : Set _) →
      Q v (v - (2 : ℝ) • x) = 0) :
    Disjoint
      (↑(Submodule.span ℝ {q : EuclideanSpace ℝ (Fin 2) → ℝ | ∃ v ∈ C, ∃ x ∈ S,
        x - v ∈ convexHull ℝ (S : Set _) ∧
        q = fun z => ⟪v, z⟫ * ⟪v - (2 : ℝ) • x, z⟫}) : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
      (convexHull ℝ ((fun v z => ⟪v, z⟫ ^ 2) '' (↑I : Set (EuclideanSpace ℝ (Fin 2))))) := by
  let V := EuclideanSpace ℝ (Fin 2)
  let e0 : V := EuclideanSpace.single 0 1
  let e1 : V := EuclideanSpace.single 1 1
  have he0_val : ∀ i : Fin 2, e0.ofLp i = if i = 0 then 1 else 0 := fun i => by
    dsimp only [e0]; rw [EuclideanSpace.single, PiLp.single_apply]
  have he1_val : ∀ i : Fin 2, e1.ofLp i = if i = 1 then 1 else 0 := fun i => by
    dsimp only [e1]; rw [EuclideanSpace.single, PiLp.single_apply]
  set a : ℝ := Q e0 e0
  set b : ℝ := Q e0 e1
  set c : ℝ := Q e1 e1
  have he0_ne : e0 ≠ 0 := fun h => by
    have := congrArg (fun v : V => v.ofLp 0) h
    rw [he0_val 0] at this; norm_num at this
  have ha_pos : 0 < a := hQ_pos e0 he0_ne
  have hdet_pos : 0 < a * c - b ^ 2 := by
    let w : V := (-b) • e0 + a • e1
    have hw_ne : w ≠ 0 := fun h => by
      have h1 : w.ofLp 1 = 0 := congrArg (fun v : V => v.ofLp 1) h
      change (-b) * e0.ofLp 1 + a * e1.ofLp 1 = 0 at h1
      rw [he0_val 1, he1_val 1] at h1; norm_num at h1; linarith
    have hw_pos : 0 < Q w w := hQ_pos w hw_ne
    have hw_val : Q w w = a * (a * c - b ^ 2) := by
      dsimp only [w]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hQ_sym e1 e0]
      dsimp only [a, b, c]; ring
    rw [hw_val] at hw_pos
    exact pos_of_mul_pos_right hw_pos ha_pos.le
  let r1 : ℝ := Real.sqrt a
  let r2 : ℝ := b / Real.sqrt a
  let r3 : ℝ := Real.sqrt (c - b ^ 2 / a)
  have hr1_sq : r1 ^ 2 = a := Real.sq_sqrt ha_pos.le
  have hr3_sq : r3 ^ 2 = c - b ^ 2 / a := by
    refine Real.sq_sqrt ?_
    have : c - b ^ 2 / a = (a * c - b ^ 2) / a := by field_simp [ha_pos.ne']
    rw [this]; exact div_nonneg hdet_pos.le ha_pos.le
  let v1 : V := r1 • e0 + r2 • e1
  let v2 : V := r3 • e1
  have hdecomp : ∀ u : V, u = (u.ofLp 0) • e0 + (u.ofLp 1) • e1 := fun u => by
    ext i; fin_cases i
    · change u.ofLp 0 = u.ofLp 0 * e0.ofLp 0 + u.ofLp 1 * e1.ofLp 0
      rw [he0_val 0, he1_val 0]; norm_num
    · change u.ofLp 1 = u.ofLp 0 * e0.ofLp 1 + u.ofLp 1 * e1.ofLp 1
      rw [he0_val 1, he1_val 1]; norm_num
  have hQ_coord : ∀ u w : V,
      Q u w = a * (u.ofLp 0 * w.ofLp 0) + b * (u.ofLp 0 * w.ofLp 1 + u.ofLp 1 * w.ofLp 0) +
        c * (u.ofLp 1 * w.ofLp 1) := fun u w => by
    conv_lhs => rw [hdecomp u, hdecomp w]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hQ_sym e1 e0]
    dsimp only [a, b, c]; ring
  have hPhi_prod : ∀ u w : V, ⟪u, v1⟫ * ⟪w, v1⟫ + ⟪u, v2⟫ * ⟪w, v2⟫ = Q u w := fun u w => by
    have hv1_0 : v1.ofLp 0 = r1 := by
      change r1 * e0.ofLp 0 + r2 * e1.ofLp 0 = r1; rw [he0_val 0, he1_val 0]; norm_num
    have hv1_1 : v1.ofLp 1 = r2 := by
      change r1 * e0.ofLp 1 + r2 * e1.ofLp 1 = r2; rw [he0_val 1, he1_val 1]; norm_num
    have hv2_0 : v2.ofLp 0 = 0 := by
      change r3 * e1.ofLp 0 = 0; rw [he1_val 0]; norm_num
    have hv2_1 : v2.ofLp 1 = r3 := by
      change r3 * e1.ofLp 1 = r3; rw [he1_val 1]; norm_num
    have hu1 : ⟪u, v1⟫ = r1 * u.ofLp 0 + r2 * u.ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change v1.ofLp 0 * u.ofLp 0 + v1.ofLp 1 * u.ofLp 1 = _
      rw [hv1_0, hv1_1]
    have hw1 : ⟪w, v1⟫ = r1 * w.ofLp 0 + r2 * w.ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change v1.ofLp 0 * w.ofLp 0 + v1.ofLp 1 * w.ofLp 1 = _
      rw [hv1_0, hv1_1]
    have hu2 : ⟪u, v2⟫ = r3 * u.ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change v2.ofLp 0 * u.ofLp 0 + v2.ofLp 1 * u.ofLp 1 = _
      rw [hv2_0, hv2_1]; ring
    have hw2 : ⟪w, v2⟫ = r3 * w.ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change v2.ofLp 0 * w.ofLp 0 + v2.ofLp 1 * w.ofLp 1 = _
      rw [hv2_0, hv2_1]; ring
    rw [hu1, hw1, hu2, hw2, hQ_coord]
    have hr1_ne : r1 ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
    have h1 : r1 * r2 = b := by dsimp only [r1, r2]; field_simp [hr1_ne]
    have h2 : r2 ^ 2 + r3 ^ 2 = c := by
      rw [hr3_sq]; dsimp only [r2]; rw [div_pow, hr1_sq]; ring
    calc (r1 * u.ofLp 0 + r2 * u.ofLp 1) * (r1 * w.ofLp 0 + r2 * w.ofLp 1) +
          (r3 * u.ofLp 1) * (r3 * w.ofLp 1)
        = (r1 ^ 2) * (u.ofLp 0 * w.ofLp 0) + (r1 * r2) * (u.ofLp 0 * w.ofLp 1 + u.ofLp 1 * w.ofLp 0) +
          (r2 ^ 2 + r3 ^ 2) * (u.ofLp 1 * w.ofLp 1) := by ring
      _ = a * (u.ofLp 0 * w.ofLp 0) + b * (u.ofLp 0 * w.ofLp 1 + u.ofLp 1 * w.ofLp 0) +
          c * (u.ofLp 1 * w.ofLp 1) := by rw [hr1_sq, h1, h2]
  let Phi : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => g v1 + g v2
      map_add' := fun g₁ g₂ => by simp only [Pi.add_apply]; ring
      map_smul' := fun t g => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hPhi_span : ∀ g ∈ Submodule.span ℝ {q : V → ℝ | ∃ v ∈ C, ∃ x ∈ S,
      x - v ∈ convexHull ℝ (S : Set _) ∧ q = fun z => ⟪v, z⟫ * ⟪v - (2 : ℝ) • x, z⟫},
      Phi g = 0 := by
    intro g hg
    refine Submodule.span_induction (p := fun g _ => Phi g = 0) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨v, hv, x, hxS, hxv, rfl⟩
      change ⟪v, v1⟫ * ⟪v - (2 : ℝ) • x, v1⟫ + ⟪v, v2⟫ * ⟪v - (2 : ℝ) • x, v2⟫ = 0
      rw [hPhi_prod]
      exact hQ_zero v hv x hxS hxv
    · exact map_zero Phi
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro t x _ hx; rw [map_smul, hx, smul_zero]
  have hPhi_hull : ∀ g ∈ convexHull ℝ ((fun v z => ⟪v, z⟫ ^ 2) '' (↑I : Set V)), 0 < Phi g := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨v, hvI, rfl⟩
      change 0 < ⟪v, v1⟫ ^ 2 + ⟪v, v2⟫ ^ 2
      have hsq : ⟪v, v1⟫ ^ 2 + ⟪v, v2⟫ ^ 2 = Q v v := by
        simpa only [sq] using hPhi_prod v v
      rw [hsq]
      exact hQ_pos v (hC_ne v (hIC hvI))
    · intro x hx y hy s t hs ht hst
      change 0 < Phi (s • x + t • y)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hx' : 0 < Phi x := hx
      have hy' : 0 < Phi y := hy
      by_cases hs0 : s = 0
      · subst hs0; have ht1 : t = 1 := by linarith
        subst ht1; linarith
      · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        nlinarith
  rw [Set.disjoint_left]
  intro g hg_span hg_hull
  linarith [hPhi_span g hg_span, hPhi_hull g hg_hull]

/-- Helper: given a positive-definite quadratic form in `(f₁, f₂)`-coordinates for linearly
independent `f₁, f₂ : ℝ² →ₗ ℝ`, construct the corresponding `Q : ℝ² →ₗ ℝ² →ₗ ℝ`. -/
private lemma mk_posdef_from_coords
    (f₁ f₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hker : ∀ z, f₁ z = 0 → f₂ z = 0 → z = 0)
    (A B C : ℝ) (hA : 0 < A) (hdet : 0 < A * C - B ^ 2) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ,
      (∀ u w, Q u w = A * (f₁ u * f₁ w) + B * (f₁ u * f₂ w + f₂ u * f₁ w) + C * (f₂ u * f₂ w)) ∧
      (∀ u w, Q u w = Q w u) ∧ (∀ u, u ≠ 0 → 0 < Q u u) := by
  let V := EuclideanSpace ℝ (Fin 2)
  let Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun w => A * (f₁ u * f₁ w) + B * (f₁ u * f₂ w + f₂ u * f₁ w) + C * (f₂ u * f₂ w)
          map_add' := fun w₁ w₂ => by simp only [map_add]; ring
          map_smul' := fun t w => by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ => by ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; ring
      map_smul' := fun t u => by ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨Q, fun _ _ => rfl, fun u w => by
    change A * (f₁ u * f₁ w) + B * (f₁ u * f₂ w + f₂ u * f₁ w) + C * (f₂ u * f₂ w) =
      A * (f₁ w * f₁ u) + B * (f₁ w * f₂ u + f₂ w * f₁ u) + C * (f₂ w * f₂ u)
    ring, fun u hu => ?_⟩
  change 0 < A * (f₁ u * f₁ u) + B * (f₁ u * f₂ u + f₂ u * f₁ u) + C * (f₂ u * f₂ u)
  have hident : A * (A * (f₁ u * f₁ u) + B * (f₁ u * f₂ u + f₂ u * f₁ u) + C * (f₂ u * f₂ u)) =
      (A * f₁ u + B * f₂ u) ^ 2 + (A * C - B ^ 2) * (f₂ u) ^ 2 := by ring
  have hpos_prod : 0 < (A * f₁ u + B * f₂ u) ^ 2 + (A * C - B ^ 2) * (f₂ u) ^ 2 := by
    by_cases h2 : f₂ u = 0
    · have h1 : f₁ u ≠ 0 := fun h1 => hu (hker u h1 h2)
      rw [h2]; nlinarith [mul_self_pos.mpr (mul_ne_zero hA.ne' h1)]
    · nlinarith [sq_nonneg (A * f₁ u + B * f₂ u), mul_self_pos.mpr h2]
  rw [← hident] at hpos_prod
  exact pos_of_mul_pos_right hpos_prod hA.le

/-- Basic properties of origin-symmetric face-to-face lattice tilings in `ℝ^2`: disjoint
interiors, finiteness of contacts `C`, parity exclusion `C ∩ 2Λ = ∅`, and distinct `2Λ`-parities
for non-opposite edge contacts. -/
private lemma contact_parity_2d
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hsym : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
      -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hfaces : ∀ v ∈ lattice b, v ≠ 0 →
      (∃ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
        z - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∃ f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ, 0 < f v ∧
        ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))), 2 * f z ≤ f v ∧
          (2 * f z = f v ↔ z - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) :
    let V := EuclideanSpace ℝ (Fin 2)
    let P := convexHull ℝ (S : Set V)
    let C := {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P, z - v ∈ P}
    let C_edge := {v ∈ C | ∃ z ∈ P, z - v ∈ P ∧ z ≠ (2⁻¹ : ℝ) • v}
    (∀ v ∈ lattice b, v ≠ 0 → Disjoint (interior P) ((fun x => v + x) '' interior P)) ∧
    C.Finite ∧
    (∀ v ∈ C, ∀ f : V →ₗ[ℝ] ℝ, 0 < f v →
      (∀ z ∈ P, 2 * f z ≤ f v ∧ (2 * f z = f v ↔ z - v ∈ P)) →
      ∀ v' ∈ C, ∀ f' : V →ₗ[ℝ] ℝ, 0 < f' v' →
        (∀ z ∈ P, 2 * f' z ≤ f' v' ∧ (2 * f' z = f' v' ↔ z - v' ∈ P)) →
        (∃ t : ℝ, f' = t • f) → v' = v ∨ v' = -v) ∧
    (∀ v ∈ C, (2⁻¹ : ℝ) • v ∈ P ∧ (2⁻¹ : ℝ) • v - v ∈ P) ∧
    (∀ v ∈ C, ¬∃ u ∈ lattice b, v = (2 : ℤ) • u) ∧
    (∀ v₁ ∈ C_edge, ∀ v₂ ∈ C_edge, v₁ ≠ v₂ → v₁ ≠ -v₂ → ¬∃ u ∈ lattice b, v₁ + v₂ = (2 : ℤ) • u) := by
  classical
  intro V P C C_edge
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  -- 1. Disjoint interiors directly from `hfaces`:
  have hdisj : ∀ v ∈ lattice b, v ≠ 0 → Disjoint (interior P) ((fun x => v + x) '' interior P) := by
    intro v hv hne
    rw [Set.disjoint_left]
    rintro z hz ⟨y, hy, rfl⟩
    have hv_in : v + y ∈ P := interior_subset hz
    have hy_in : (v + y) - v ∈ P := by simpa using interior_subset hy
    obtain ⟨f, hfv, hf⟩ := hfaces v hv hne ⟨v + y, hv_in, hy_in⟩
    have htight : 2 * f (v + y) = f v := (hf (v + y) hv_in).2.mpr hy_in
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hne
    let δ : ℝ := ε / (2 * ‖v‖)
    have hδ : 0 < δ := by positivity
    have hmem : (v + y) + δ • v ∈ P := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ, show δ * ‖v‖ = ε / 2 by dsimp only [δ]; field_simp [hv_norm.ne']]
      linarith)
    have hle := (hf _ hmem).1
    rw [map_add, map_smul, smul_eq_mul] at hle
    nlinarith
  -- 2. Finiteness of `C`:
  have hC_fin : C.Finite := by
    have hsub : C ⊆ (P + (-P)) ∩ lattice b := by
      rintro v ⟨hv, _, z, hz, hzv⟩
      exact ⟨⟨z, hz, -(z - v), Set.neg_mem_neg.mpr hzv, by change z + -(z - v) = v; abel⟩, hv⟩
    exact (ZSpan.setFinite_inter b (hP_comp.add hP_comp.neg).isBounded).subset hsub
  -- 3. Same-direction supporting functionals force `v' = ±v`:
  have hprop_eq : ∀ v ∈ C, ∀ f : V →ₗ[ℝ] ℝ, 0 < f v →
      (∀ z ∈ P, 2 * f z ≤ f v ∧ (2 * f z = f v ↔ z - v ∈ P)) →
      ∀ v' ∈ C, ∀ f' : V →ₗ[ℝ] ℝ, 0 < f' v' →
        (∀ z ∈ P, 2 * f' z ≤ f' v' ∧ (2 * f' z = f' v' ↔ z - v' ∈ P)) →
        (∃ t : ℝ, f' = t • f) → v' = v ∨ v' = -v := by
    intro v hv f hfv hf v' hv' f' hfv' hf' ⟨t, ht⟩
    have hneg_in : ∀ {w : V}, w ∈ C → -w ∈ C := fun {w} hw => by
      rcases hw with ⟨hwL, hwne, z, hz, hzw⟩
      exact ⟨(Submodule.span ℤ (Set.range b)).neg_mem hwL, neg_ne_zero.mpr hwne,
        -z, hsym z hz, by rw [sub_neg_eq_add]; simpa [neg_sub, sub_eq_add_neg, add_comm] using hsym (z - w) hzw⟩
    have hsame_pos : ∀ {w₁ w₂ : V} (hw1 : w₁ ∈ C) (hw2 : w₂ ∈ C) (g : V →ₗ[ℝ] ℝ)
        (hg1 : 0 < g w₁) (hg2 : 0 < g w₂)
        (h1 : ∀ z ∈ P, 2 * g z ≤ g w₁ ∧ (2 * g z = g w₁ ↔ z - w₁ ∈ P))
        (h2 : ∀ z ∈ P, 2 * g z ≤ g w₂ ∧ (2 * g z = g w₂ ↔ z - w₂ ∈ P)), w₁ = w₂ := by
      intro w₁ w₂ hw1 hw2 g hg1 hg2 h1 h2
      obtain ⟨z₁, hz₁, hz₁w⟩ := hw1.2.2
      obtain ⟨z₂, hz₂, hz₂w⟩ := hw2.2.2
      have heq_g : g w₁ = g w₂ := le_antisymm
        (by linarith [(h1 z₁ hz₁).2.mpr hz₁w, (h2 z₁ hz₁).1])
        (by linarith [(h2 z₂ hz₂).2.mpr hz₂w, (h1 z₂ hz₂).1])
      have hF_eq : ∀ z ∈ P, z - w₁ ∈ P ↔ z - w₂ ∈ P := fun z hz => by
        rw [← (h1 z hz).2, ← (h2 z hz).2, heq_g]
      have hstep : ∀ z ∈ P, z - w₁ ∈ P → z + (w₂ - w₁) ∈ P ∧ (z + (w₂ - w₁)) - w₁ ∈ P := by
        intro z hz hzw1
        have hzw2 : z - w₂ ∈ P := (hF_eq z hz).mp hzw1
        have h1' : w₁ - z ∈ P := by simpa [neg_sub] using hsym (z - w₁) hzw1
        have h1'_w : (w₁ - z) - w₁ ∈ P := by simpa using hsym z hz
        have h1'_w2 : (w₁ - z) - w₂ ∈ P := (hF_eq _ h1').mp h1'_w
        have h2' : w₂ - (w₁ - z) ∈ P := by simpa [neg_sub] using hsym ((w₁ - z) - w₂) h1'_w2
        have h2'_eq : w₂ - (w₁ - z) = z + (w₂ - w₁) := by abel
        rw [h2'_eq] at h2'
        have h2'_w2 : (z + (w₂ - w₁)) - w₂ ∈ P := by
          have : (z + (w₂ - w₁)) - w₂ = z - w₁ := by abel
          rw [this]; exact hzw1
        exact ⟨h2', (hF_eq _ h2').mpr h2'_w2⟩
      have hwalk : ∀ n : ℕ, z₁ + (n : ℝ) • (w₂ - w₁) ∈ P ∧ (z₁ + (n : ℝ) • (w₂ - w₁)) - w₁ ∈ P := by
        intro n; induction n with
        | zero => simpa using ⟨hz₁, hz₁w⟩
        | succ n ih =>
          have h := hstep _ ih.1 ih.2
          have heq : z₁ + (n : ℝ) • (w₂ - w₁) + (w₂ - w₁) = z₁ + ((n + 1 : ℕ) : ℝ) • (w₂ - w₁) := by
            push_cast; module
          rwa [heq] at h
      obtain ⟨R, hR⟩ := hP_comp.isBounded.subset_closedBall (0 : V)
      by_contra hne
      have hne_sub : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      obtain ⟨N, hN⟩ := exists_nat_gt ((max R 0 + ‖z₁‖ + 1) / ‖w₂ - w₁‖)
      have hmemN := hR (hwalk N).1
      rw [Metric.mem_closedBall, dist_zero_right] at hmemN
      have htri : (N : ℝ) * ‖w₂ - w₁‖ ≤ ‖z₁ + (N : ℝ) • (w₂ - w₁)‖ + ‖z₁‖ := by
        have h1' : (N : ℝ) • (w₂ - w₁) = (z₁ + (N : ℝ) • (w₂ - w₁)) - z₁ := by abel
        have h2' := norm_sub_le (z₁ + (N : ℝ) • (w₂ - w₁)) z₁
        rw [← h1', norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)] at h2'
        linarith
      have hlt := (div_lt_iff₀ (norm_pos_iff.mpr hne_sub)).mp hN
      linarith [le_max_left R 0]
    have ht0 : t ≠ 0 := fun h0 => by
      subst h0; rw [zero_smul] at ht; rw [ht] at hfv'; simp at hfv'
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · right
      have h1 : ∀ z ∈ P, 2 * f z ≤ f (-v') ∧ (2 * f z = f (-v') ↔ z - (-v') ∈ P) := fun z hz => by
        have hz' := hf' (-z) (hsym z hz)
        rw [ht, LinearMap.smul_apply, smul_eq_mul, map_neg, LinearMap.smul_apply, smul_eq_mul] at hz'
        have hfv'_neg : f (-v') = -f v' := map_neg f v'
        have hfv'_pos : 0 < f (-v') := by
          rw [ht, LinearMap.smul_apply, smul_eq_mul] at hfv'; rw [hfv'_neg]; nlinarith
        have hle : 2 * f z ≤ f (-v') := by rw [hfv'_neg]; nlinarith [hz'.1]
        refine ⟨hle, ?_⟩
        have heq_iff : 2 * f z = f (-v') ↔ 2 * (t * -f z) = t * f v' := by
          rw [hfv'_neg]; constructor
          · intro h; nlinarith
          · intro h; nlinarith
        rw [heq_iff, hz'.2]
        constructor
        · intro h; rw [show z - (-v') = -(-z - v') by abel]; exact hsym _ h
        · intro h; rw [show -z - v' = -(z - (-v')) by abel]; exact hsym _ h
      have hfv'_neg_pos : 0 < f (-v') := by
        rw [ht, LinearMap.smul_apply, smul_eq_mul] at hfv'; rw [map_neg]; nlinarith
      exact neg_eq_iff_eq_neg.mp (hsame_pos hv (hneg_in hv') f hfv hfv'_neg_pos hf h1).symm
    · left
      have h1 : ∀ z ∈ P, 2 * f z ≤ f v' ∧ (2 * f z = f v' ↔ z - v' ∈ P) := fun z hz => by
        have hz' := hf' z hz
        simp only [ht, LinearMap.smul_apply, smul_eq_mul] at hz'
        refine ⟨by nlinarith [hz'.1], ?_⟩
        have heq_iff : 2 * f z = f v' ↔ 2 * (t * f z) = t * f v' :=
          ⟨fun h => by rw [← mul_assoc, mul_comm 2 t, mul_assoc, h], fun h => by nlinarith⟩
        rw [heq_iff, hz'.2]
      have hfv'_pos : 0 < f v' := by
        rw [ht, LinearMap.smul_apply, smul_eq_mul] at hfv'; nlinarith
      exact (hsame_pos hv hv' f hfv hfv'_pos hf h1).symm
  -- 4. Midpoint `(2⁻¹) • v ∈ F_v`:
  have hmid : ∀ v ∈ C, (2⁻¹ : ℝ) • v ∈ P ∧ (2⁻¹ : ℝ) • v - v ∈ P := by
    intro v hv
    obtain ⟨z, hz, hzv⟩ := hv.2.2
    have hvz : v - z ∈ P := by simpa [neg_sub] using hsym (z - v) hzv
    have h1 : (2⁻¹ : ℝ) • v ∈ P := by
      have heq : (2⁻¹ : ℝ) • v = (2⁻¹ : ℝ) • z + (2⁻¹ : ℝ) • (v - z) := by module
      rw [heq]; exact hP_conv hz hvz (by norm_num) (by norm_num) (by norm_num)
    have h2 : (2⁻¹ : ℝ) • v - v ∈ P := by
      have heq : (2⁻¹ : ℝ) • v - v = -((2⁻¹ : ℝ) • v) := by module
      rw [heq]; exact hsym _ h1
    exact ⟨h1, h2⟩
  -- Helper: if `u ∈ lattice b \ {0}` has `(2⁻¹) • u ∈ interior P`, contradiction with `hdisj`!
  have hno_half_int : ∀ u ∈ lattice b, u ≠ 0 → (2⁻¹ : ℝ) • u ∈ interior P → False := by
    intro u hu hne hint
    have hneg_int : -((2⁻¹ : ℝ) • u) ∈ interior P := by
      have heq : interior P = (Homeomorph.neg V) '' interior P := by
        have hP_neg : (Homeomorph.neg V) '' P = P := by
          ext x; constructor
          · rintro ⟨y, hy, rfl⟩; exact hsym y hy
          · intro hx; exact ⟨-x, hsym x hx, neg_neg x⟩
        conv_lhs => rw [← hP_neg]
        exact ((Homeomorph.neg V).image_interior P).symm
      rw [heq]; exact ⟨(2⁻¹ : ℝ) • u, hint, rfl⟩
    exact Set.disjoint_left.mp (hdisj u hu hne) hint
      ⟨-((2⁻¹ : ℝ) • u), hneg_int, by change u + -((2⁻¹ : ℝ) • u) = (2⁻¹ : ℝ) • u; module⟩
  -- 5. No contact lies in `2 • Λ`:
  have hno_even : ∀ v ∈ C, ¬∃ u ∈ lattice b, v = (2 : ℤ) • u := by
    rintro v hv ⟨u, hu, rfl⟩
    have hu_ne : u ≠ 0 := fun h0 => hv.2.1 (by rw [h0, smul_zero])
    have hu_P : u ∈ P := by
      have h := (hmid ((2 : ℤ) • u) hv).1
      rwa [show (2⁻¹ : ℝ) • ((2 : ℤ) • u) = u by rw [two_zsmul]; module] at h
    have hhalf : (2⁻¹ : ℝ) • u ∈ interior P := by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
      refine interior_maximal (t := Metric.ball ((2⁻¹ : ℝ) • u) (ε / 2)) ?_ Metric.isOpen_ball
        (Metric.mem_ball_self (half_pos hε))
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h2y : (2 : ℝ) • (y - (2⁻¹ : ℝ) • u) ∈ P := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        linarith)
      have hy_eq : y = (2⁻¹ : ℝ) • ((2 : ℝ) • (y - (2⁻¹ : ℝ) • u)) + (2⁻¹ : ℝ) • u := by module
      rw [hy_eq]; exact hP_conv h2y hu_P (by norm_num) (by norm_num) (by norm_num)
    exact hno_half_int u hu hu_ne hhalf
  -- 6. Distinct non-opposite edge contacts have distinct `2Λ`-parities:
  have hparity : ∀ v₁ ∈ C_edge, ∀ v₂ ∈ C_edge, v₁ ≠ v₂ → v₁ ≠ -v₂ →
      ¬∃ u ∈ lattice b, v₁ + v₂ = (2 : ℤ) • u := by
    rintro v₁ ⟨hv₁, z₁, hz₁, hz₁v, hz₁ne⟩ v₂ ⟨hv₂, z₂, hz₂, hz₂v, hz₂ne⟩ hne1 hne2 ⟨u, hu, huv⟩
    have hu_ne : u ≠ 0 := fun h0 => hne2 (by
      rw [h0, smul_zero] at huv; exact eq_neg_of_add_eq_zero_left huv)
    obtain ⟨f₁, hf₁v, hf₁⟩ := hfaces v₁ hv₁.1 hv₁.2.1 hv₁.2.2
    obtain ⟨f₂, hf₂v, hf₂⟩ := hfaces v₂ hv₂.1 hv₂.2.1 hv₂.2.2
    set w₁ := z₁ - (2⁻¹ : ℝ) • v₁
    have hw₁_ne : w₁ ≠ 0 := sub_ne_zero.mpr hz₁ne
    have hA1 : (2⁻¹ : ℝ) • v₁ + w₁ ∈ P := by dsimp only [w₁]; simpa using hz₁
    have hA2 : (2⁻¹ : ℝ) • v₁ - w₁ ∈ P := by
      have : (2⁻¹ : ℝ) • v₁ - w₁ = v₁ - z₁ := by dsimp only [w₁]; module
      rw [this]; simpa [neg_sub] using hsym (z₁ - v₁) hz₁v
    have hA3 : (2⁻¹ : ℝ) • v₂ ∈ P := (hmid v₂ hv₂).1
    have hf1_w1 : f₁ w₁ = 0 := by
      dsimp only [w₁]; rw [map_sub, map_smul, smul_eq_mul]
      linarith [(hf₁ z₁ hz₁).2.mpr hz₁v]
    -- Show `2 * f₁ ((2⁻¹) • v₂) < f₁ v₁` (cannot be equal, else `f₁, f₂` proportional → `v₁ = ±v₂`):
    have hstrict : 2 * f₁ ((2⁻¹ : ℝ) • v₂) < f₁ v₁ := by
      have hle := (hf₁ _ hA3).1
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        set w₂ := z₂ - (2⁻¹ : ℝ) • v₂
        have hw₂_ne : w₂ ≠ 0 := sub_ne_zero.mpr hz₂ne
        have hB1 : (2⁻¹ : ℝ) • v₂ + w₂ ∈ P := by dsimp only [w₂]; simpa using hz₂
        have hB2 : (2⁻¹ : ℝ) • v₂ - w₂ ∈ P := by
          have : (2⁻¹ : ℝ) • v₂ - w₂ = v₂ - z₂ := by dsimp only [w₂]; module
          rw [this]; simpa [neg_sub] using hsym (z₂ - v₂) hz₂v
        have hf1_w2 : f₁ w₂ = 0 := by
          have h1 := (hf₁ _ hB1).1; have h2 := (hf₁ _ hB2).1
          rw [map_add] at h1; rw [map_sub] at h2; linarith
        have hf2_w2 : f₂ w₂ = 0 := by
          dsimp only [w₂]; rw [map_sub, map_smul, smul_eq_mul]
          linarith [(hf₂ z₂ hz₂).2.mpr hz₂v]
        -- In `ℝ^2`, two functionals vanishing on nonzero `w₂` are proportional:
        have hprop : ∃ t : ℝ, f₂ = t • f₁ := by
          have hf1_ne : f₁ ≠ 0 := fun h0 => by rw [h0] at hf₁v; simp at hf₁v
          obtain ⟨y, hy⟩ : ∃ y : V, f₁ y ≠ 0 := by
            by_contra hall; push Not at hall
            exact hf1_ne (LinearMap.ext fun y => hall y)
          refine ⟨f₂ y / f₁ y, LinearMap.ext fun x => ?_⟩
          -- `x, y, w₂` in `ℝ^2` with `f₁ y ≠ 0, f₁ w₂ = 0` ⇒ `x - (f₁ x / f₁ y) • y` is a multiple of `w₂`!
          have hdet0 : ∀ z : V, f₁ z = 0 → ∃ s : ℝ, z = s • w₂ := by
            intro z hz0
            let L : V →ₗ[ℝ] ℝ := f₁
            have hker_dim : Module.finrank ℝ (LinearMap.ker L) ≤ 1 := by
              have hr := LinearMap.finrank_range_add_finrank_ker L
              have hfinV : Module.finrank ℝ V = 2 := finrank_euclideanSpace_fin
              have hr_pos : 1 ≤ Module.finrank ℝ (LinearMap.range L) := by
                have htop : LinearMap.range L = ⊤ := by
                  rw [Submodule.eq_top_iff']
                  intro r; exact ⟨(r / f₁ y) • y, by change f₁ ((r / f₁ y) • y) = r; rw [map_smul, smul_eq_mul]; field_simp [hy]⟩
                rw [htop, finrank_top, Module.finrank_self]
              omega
            have hspan_le : Submodule.span ℝ ({w₂} : Set V) ≤ LinearMap.ker L :=
              Submodule.span_le.mpr (by rintro _ rfl; exact hf1_w2)
            have hspan_dim : Module.finrank ℝ (Submodule.span ℝ ({w₂} : Set V)) = 1 :=
              finrank_span_singleton hw₂_ne
            have heq_sub : Submodule.span ℝ ({w₂} : Set V) = LinearMap.ker L :=
              Submodule.eq_of_le_of_finrank_le hspan_le (by rw [hspan_dim]; exact hker_dim)
            have hz_mem : z ∈ Submodule.span ℝ ({w₂} : Set V) := heq_sub.symm ▸ hz0
            obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hz_mem
            exact ⟨s, hs.symm⟩
          obtain ⟨s, hs⟩ := hdet0 (x - (f₁ x / f₁ y) • y) (by
            rw [map_sub, map_smul, smul_eq_mul]; field_simp [hy]; ring)
          have hx_eq : x = (f₁ x / f₁ y) • y + s • w₂ := by rw [← hs]; abel
          conv_lhs => rw [hx_eq]
          rw [map_add, map_smul, map_smul, hf2_w2, smul_zero, add_zero, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
          ring
        rcases hprop_eq v₁ hv₁ f₁ hf₁v hf₁ v₂ hv₂ f₂ hf₂v hf₂ hprop with rfl | rfl
        · exact hne1 rfl
        · exact hne2 (neg_neg _).symm
    -- Now `A1, A2, A3 ∈ P` are affinely independent in `ℝ^2` and `(2⁻¹) • u = (1/4) A1 + (1/4) A2 + (1/2) A3`:
    have hu_mid : (2⁻¹ : ℝ) • u = (4⁻¹ : ℝ) • ((2⁻¹ : ℝ) • v₁ + w₁) +
        (4⁻¹ : ℝ) • ((2⁻¹ : ℝ) • v₁ - w₁) + (2⁻¹ : ℝ) • ((2⁻¹ : ℝ) • v₂) := by
      have hu_eq : u = (2⁻¹ : ℝ) • (v₁ + v₂) := by
        rw [huv, two_zsmul]; module
      rw [hu_eq]; module
    let d1 : V := ((2⁻¹ : ℝ) • v₁ + w₁) - (2⁻¹ : ℝ) • v₂
    let d2 : V := ((2⁻¹ : ℝ) • v₁ - w₁) - (2⁻¹ : ℝ) • v₂
    let M : (Fin 2 → ℝ) →ₗ[ℝ] V :=
      { toFun := fun c => c 0 • d1 + c 1 • d2
        map_add' := fun c₁ c₂ => by simp only [Pi.add_apply]; module
        map_smul' := fun t c => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
    have hM_inj : Function.Injective M := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      change c 0 • d1 + c 1 • d2 = 0 at hc
      have hf_eq : f₁ (c 0 • d1 + c 1 • d2) = 0 := by rw [hc, map_zero]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hf_eq
      have hfd1 : f₁ d1 = (2⁻¹ : ℝ) * f₁ v₁ - f₁ ((2⁻¹ : ℝ) • v₂) := by
        dsimp only [d1]; rw [map_sub, map_add, map_smul, hf1_w1, add_zero, smul_eq_mul]
      have hfd2 : f₁ d2 = (2⁻¹ : ℝ) * f₁ v₁ - f₁ ((2⁻¹ : ℝ) • v₂) := by
        dsimp only [d2]; rw [map_sub, map_sub, map_smul, hf1_w1, sub_zero, smul_eq_mul]
      rw [hfd1, hfd2] at hf_eq
      have hc_sum : c 0 + c 1 = 0 := by
        have hpos : 0 < (2⁻¹ : ℝ) * f₁ v₁ - f₁ ((2⁻¹ : ℝ) • v₂) := by linarith
        nlinarith
      have hsub_eq : c 0 • d1 + c 1 • d2 = (2 * c 0) • w₁ := by
        have hc1 : c 1 = -c 0 := by linarith
        rw [hc1]; dsimp only [d1, d2]; module
      rw [hsub_eq] at hc
      have hc0 : c 0 = 0 := by
        rcases smul_eq_zero.mp hc with h | h
        · linarith
        · exact (hw₁_ne h).elim
      ext i; fin_cases i
      · exact hc0
      · change c 1 = 0; linarith
    have hM_bij : Function.Bijective M :=
      ⟨hM_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin]) |>.mp hM_inj⟩
    let Me : (Fin 2 → ℝ) ≃L[ℝ] V := (LinearEquiv.ofBijective M hM_bij).toContinuousLinearEquiv
    let U : Set (Fin 2 → ℝ) := { c | |c 0| < (4⁻¹ : ℝ) ∧ |c 1| < (4⁻¹ : ℝ) }
    have hU_open : IsOpen U :=
      (isOpen_lt (continuous_apply 0).abs continuous_const).inter
        (isOpen_lt (continuous_apply 1).abs continuous_const)
    have hU0 : (0 : Fin 2 → ℝ) ∈ U := by simp [U]
    have hshift_open : IsOpen ((fun x => (2⁻¹ : ℝ) • u + x) '' (Me '' U)) :=
      (Homeomorph.addLeft ((2⁻¹ : ℝ) • u)).isOpenMap _ (Me.toHomeomorph.isOpenMap _ hU_open)
    have hshift_sub : (fun x => (2⁻¹ : ℝ) • u + x) '' (Me '' U) ⊆ P := by
      rintro _ ⟨_, ⟨c, hcU, rfl⟩, rfl⟩
      have ha1 : 0 ≤ (4⁻¹ : ℝ) + c 0 := by linarith [(abs_lt.mp hcU.1).1]
      have ha2 : 0 ≤ (4⁻¹ : ℝ) + c 1 := by linarith [(abs_lt.mp hcU.2).1]
      have ha3 : 0 ≤ (2⁻¹ : ℝ) - c 0 - c 1 := by linarith [(abs_lt.mp hcU.1).2, (abs_lt.mp hcU.2).2]
      have hme_c : Me c = c 0 • d1 + c 1 • d2 := rfl
      have heq : (2⁻¹ : ℝ) • u + Me c = ((4⁻¹ : ℝ) + c 0) • ((2⁻¹ : ℝ) • v₁ + w₁) +
          (((4⁻¹ : ℝ) + c 1) • ((2⁻¹ : ℝ) • v₁ - w₁) + ((2⁻¹ : ℝ) - c 0 - c 1) • ((2⁻¹ : ℝ) • v₂)) := by
        rw [hme_c, hu_mid]; dsimp only [d1, d2]; module
      change (2⁻¹ : ℝ) • u + Me c ∈ P
      rw [heq]
      have hs : 0 < ((4⁻¹ : ℝ) + c 1) + ((2⁻¹ : ℝ) - c 0 - c 1) := by linarith [(abs_lt.mp hcU.1).2]
      set s := ((4⁻¹ : ℝ) + c 1) + ((2⁻¹ : ℝ) - c 0 - c 1)
      have hinner : (((4⁻¹ : ℝ) + c 1) / s) • ((2⁻¹ : ℝ) • v₁ - w₁) +
          (((2⁻¹ : ℝ) - c 0 - c 1) / s) • ((2⁻¹ : ℝ) • v₂) ∈ P :=
        hP_conv hA2 hA3 (div_nonneg ha2 hs.le) (div_nonneg ha3 hs.le)
          (by rw [← add_div, div_self hs.ne'])
      have houter : ((4⁻¹ : ℝ) + c 0) • ((2⁻¹ : ℝ) • v₁ + w₁) +
          s • ((((4⁻¹ : ℝ) + c 1) / s) • ((2⁻¹ : ℝ) • v₁ - w₁) +
               (((2⁻¹ : ℝ) - c 0 - c 1) / s) • ((2⁻¹ : ℝ) • v₂)) ∈ P :=
        hP_conv hA1 hinner ha1 hs.le (by dsimp only [s]; ring)
      have houter_eq : ((4⁻¹ : ℝ) + c 0) • ((2⁻¹ : ℝ) • v₁ + w₁) +
          s • ((((4⁻¹ : ℝ) + c 1) / s) • ((2⁻¹ : ℝ) • v₁ - w₁) +
               (((2⁻¹ : ℝ) - c 0 - c 1) / s) • ((2⁻¹ : ℝ) • v₂)) =
          ((4⁻¹ : ℝ) + c 0) • ((2⁻¹ : ℝ) • v₁ + w₁) +
          (((4⁻¹ : ℝ) + c 1) • ((2⁻¹ : ℝ) • v₁ - w₁) + ((2⁻¹ : ℝ) - c 0 - c 1) • ((2⁻¹ : ℝ) • v₂)) := by
        congr 1; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
      rwa [houter_eq] at houter
    have hu_int : (2⁻¹ : ℝ) • u ∈ interior P :=
      interior_maximal hshift_sub hshift_open ⟨0, ⟨0, hU0, map_zero Me⟩, add_zero _⟩
    exact hno_half_int u hu hu_ne hu_int
  exact ⟨hdisj, hC_fin, hprop_eq, hmid, hno_even, hparity⟩

/-- Every point satisfying all edge-contact half-space inequalities lies in `P`: proved via
pigeonhole on non-collinear rays through a small ball avoiding the finite set of vertex contacts. -/
private lemma mem_P_of_edge_halfspaces_2d
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S : Set _)))
    (hcov : ∀ x, ∃ u ∈ lattice b, x - u ∈ convexHull ℝ (S : Set _))
    (f : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))
    (hf_pos : ∀ v ∈ {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ convexHull ℝ (S : Set _), z - v ∈ convexHull ℝ (S : Set _)},
      0 < f v v)
    (hf_spec : ∀ v ∈ {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ convexHull ℝ (S : Set _), z - v ∈ convexHull ℝ (S : Set _)},
      ∀ z ∈ convexHull ℝ (S : Set _), 2 * f v z ≤ f v v ∧ (2 * f v z = f v v ↔ z - v ∈ convexHull ℝ (S : Set _)))
    (hC_fin : ({v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ convexHull ℝ (S : Set _), z - v ∈ convexHull ℝ (S : Set _)}).Finite)
    (z₀ : EuclideanSpace ℝ (Fin 2))
    (hz₀ : ∀ v ∈ {v ∈ {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ convexHull ℝ (S : Set _), z - v ∈ convexHull ℝ (S : Set _)} |
      ∃ z ∈ convexHull ℝ (S : Set _), z - v ∈ convexHull ℝ (S : Set _) ∧ z ≠ (2⁻¹ : ℝ) • v},
      2 * f v z₀ ≤ f v v) :
    z₀ ∈ convexHull ℝ (S : Set _) := by
  classical
  let V := EuclideanSpace ℝ (Fin 2)
  let P := convexHull ℝ (S : Set V)
  let C := {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P, z - v ∈ P}
  let C_edge := {v ∈ C | ∃ z ∈ P, z - v ∈ P ∧ z ≠ (2⁻¹ : ℝ) • v}
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_closed : IsClosed P := hP_comp.isClosed
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have h0P : (0 : V) ∈ P := interior_subset h0
  by_contra hnot
  -- Pull `z₀` slightly inward to `z₁ = (1 - δ) • z₀ ∉ P` where EVERY edge inequality is STRICT:
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.mp (hP_closed.isOpen_compl.mem_nhds hnot)
  have hz0_ne : z₀ ≠ 0 := fun h => hnot (h ▸ h0P)
  let δ : ℝ := min (2⁻¹ : ℝ) (ε₀ / (2 * ‖z₀‖))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z₁ : V := (1 - δ) • z₀
  have hz1_not : z₁ ∉ P := hball₀ (by
    rw [Metric.mem_ball, dist_eq_norm, show z₁ - z₀ = (-δ) • z₀ by dsimp only [z₁]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
    have h1 : δ ≤ ε₀ / (2 * ‖z₀‖) := min_le_right _ _
    have h2 : δ * ‖z₀‖ ≤ ε₀ / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖z₀‖)).mp h1; linarith
    linarith)
  have hz1_strict : ∀ v ∈ C_edge, 2 * f v z₁ < f v v := fun v hv => by
    dsimp only [z₁]; rw [map_smul, smul_eq_mul]
    have hle := hz₀ v hv
    have hpos := hf_pos v hv.1
    nlinarith
  have hCedge_fin : C_edge.Finite := hC_fin.subset fun _ h => h.1
  -- Open neighborhood `U` of `z₁` disjoint from `P`, avoiding `0`, and strictly inside every edge half-space:
  let U : Set V := Pᶜ ∩ {z | z ≠ 0} ∩ ⋂ v ∈ C_edge, {z | 2 * f v z < f v v}
  have hU_open : IsOpen U :=
    (hP_closed.isOpen_compl.inter isOpen_ne).inter
      (hCedge_fin.isOpen_biInter fun v _ =>
        isOpen_lt (continuous_const.mul (f v).continuous_of_finiteDimensional) continuous_const)
  have hz1_ne : z₁ ≠ 0 := fun h => hz1_not (h ▸ h0P)
  have hz1_U : z₁ ∈ U := ⟨⟨hz1_not, hz1_ne⟩, mem_iInter₂.mpr hz1_strict⟩
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hz1_U)
  -- For every `z ∈ U`, the exit point `y(z) = t(z) • z` lies in the finite set `{(2⁻¹) • v | v ∈ C \ C_edge}`!
  have hexit : ∀ z ∈ U, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ v ∈ C, t • z = (2⁻¹ : ℝ) • v := by
    intro z hzU
    let T_set : Set ℝ := { t | 0 ≤ t ∧ t ≤ 1 ∧ t • z ∈ P }
    have hT_ne : T_set.Nonempty := ⟨0, le_rfl, zero_le_one, by simpa using h0P⟩
    have hT_bdd : BddAbove T_set := ⟨1, fun t ht => ht.2.1⟩
    set t := sSup T_set
    have ht_pos : 0 < t := by
      obtain ⟨r₀, hr₀, hbr₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
      let t₀ : ℝ := min 1 (r₀ / (2 * ‖z‖))
      have ht0_pos : 0 < t₀ := lt_min one_pos (by have := norm_pos_iff.mpr hzU.1.2; positivity)
      have ht0_mem : t₀ ∈ T_set := ⟨ht0_pos.le, min_le_left _ _, hbr₀ (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0_pos]
        have h1 : t₀ ≤ r₀ / (2 * ‖z‖) := min_le_right _ _
        have h2 := (le_div_iff₀ (by have := norm_pos_iff.mpr hzU.1.2; positivity : (0 : ℝ) < 2 * ‖z‖)).mp h1
        linarith)⟩
      exact lt_of_lt_of_le ht0_pos (le_csSup hT_bdd ht0_mem)
    have ht_P : t • z ∈ P := by
      have h1 : T_set = Icc (0 : ℝ) 1 ∩ (fun s : ℝ => s • z) ⁻¹' P := by
        ext s; simp [T_set, mem_Icc, and_assoc]
      have hT_closed : IsClosed T_set := by
        rw [h1]
        exact (isClosed_Icc (a := (0 : ℝ)) (b := 1)).inter
          (hP_closed.preimage (continuous_id.smul continuous_const))
      exact (hT_closed.csSup_mem hT_ne hT_bdd).2.2
    have ht_le1 : t ≤ 1 := csSup_le hT_ne fun s hs => hs.2.1
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht_le1 fun heq => hzU.1.1 (by simpa [heq] using ht_P)
    -- Sequence `(t + (1 - t)/(n + 2)) • z ∉ P` covered by `v_n + P` with `v_n ∈ lattice b \ {0}`:
    have hseq : ∀ n : ℕ, ∃ v ∈ lattice b, v ≠ 0 ∧ (t + (1 - t) / ((n : ℝ) + 2)) • z - v ∈ P := by
      intro n
      set tn := t + (1 - t) / ((n : ℝ) + 2)
      have htn_gt : t < tn := by dsimp only [tn]; linarith [div_pos (sub_pos.mpr ht_lt1) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have htn_le1 : tn ≤ 1 := by
        dsimp only [tn]
        have : (1 - t) / ((n : ℝ) + 2) ≤ 1 - t := div_le_self (sub_nonneg.mpr ht_le1) (by linarith)
        linarith
      have htn_not : tn • z ∉ P := fun hmem =>
        not_le_of_gt htn_gt (le_csSup hT_bdd ⟨by linarith, htn_le1, hmem⟩)
      obtain ⟨v, hvL, hvP⟩ := hcov (tn • z)
      refine ⟨v, hvL, fun h0' => htn_not (by simpa [h0'] using hvP), hvP⟩
    choose seqV hseqL hseqNe hseqP using hseq
    -- All `seqV n` lie in a bounded subset of `lattice b`, hence a finite set:
    obtain ⟨R, hR⟩ := hP_comp.isBounded.subset_closedBall (0 : V)
    have hseq_in : ∀ n, seqV n ∈ Metric.closedBall (0 : V) (‖z‖ + R) ∩ lattice b := fun n => by
      refine ⟨?_, hseqL n⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖(t + (1 - t) / ((n : ℝ) + 2)) • z - seqV n‖ ≤ R := by
        have := hR (hseqP n); rwa [Metric.mem_closedBall, dist_zero_right] at this
      have htn_le1 : t + (1 - t) / ((n : ℝ) + 2) ≤ 1 := by
        have : (1 - t) / ((n : ℝ) + 2) ≤ 1 - t := div_le_self (sub_nonneg.mpr ht_le1) (by linarith)
        linarith
      have htn_nn : 0 ≤ t + (1 - t) / ((n : ℝ) + 2) := by
        have := div_pos (sub_pos.mpr ht_lt1) (by positivity : (0 : ℝ) < (n : ℝ) + 2); linarith
      have h2 : ‖(t + (1 - t) / ((n : ℝ) + 2)) • z‖ ≤ ‖z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htn_nn]
        exact mul_le_of_le_one_left (norm_nonneg z) htn_le1
      have h3 := norm_sub_le ((t + (1 - t) / ((n : ℝ) + 2)) • z) ((t + (1 - t) / ((n : ℝ) + 2)) • z - seqV n)
      rw [sub_sub_cancel] at h3
      linarith
    have hB_fin : (Metric.closedBall (0 : V) (‖z‖ + R) ∩ lattice b).Finite :=
      ZSpan.setFinite_inter b Metric.isBounded_closedBall
    have : Finite ↥(Metric.closedBall (0 : V) (‖z‖ + R) ∩ lattice b) := hB_fin.to_subtype
    obtain ⟨v, hinf⟩ := Finite.exists_infinite_fiber (f := fun n : ℕ =>
      (⟨seqV n, hseq_in n⟩ : ↥(Metric.closedBall (0 : V) (‖z‖ + R) ∩ lattice b)))
    have hv_val_L : v.1 ∈ lattice b := v.2.2
    have hinf_set : { n : ℕ | seqV n = v.1 }.Infinite := by
      have : (fun n : ℕ => (⟨seqV n, hseq_in n⟩ : ↥(Metric.closedBall (0 : V) (‖z‖ + R) ∩ lattice b))) ⁻¹' {v} =
          { n : ℕ | seqV n = v.1 } := by ext n; simp [Subtype.ext_iff]
      rw [this] at hinf
      exact Set.infinite_coe_iff.mp hinf
    have hv_ne : v.1 ≠ 0 := by
      obtain ⟨n, hn⟩ := hinf_set.nonempty; rw [← hn]; exact hseqNe n
    have htz_vP : t • z - v.1 ∈ P := by
      rw [← hP_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((1 - t) * ‖z‖ / ε)
      obtain ⟨n, hn_eq, hn_ge⟩ := hinf_set.exists_gt N
      refine ⟨(t + (1 - t) / ((n : ℝ) + 2)) • z - v.1, hn_eq ▸ hseqP n, ?_⟩
      rw [dist_eq_norm, show t • z - v.1 - ((t + (1 - t) / ((n : ℝ) + 2)) • z - v.1) =
        (-((1 - t) / ((n : ℝ) + 2))) • z by module, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos (sub_pos.mpr ht_lt1) (by positivity : (0 : ℝ) < (n : ℝ) + 2))]
      have hn_gt : (N : ℝ) < (n : ℝ) + 2 := by
        have : (N : ℝ) < n := Nat.cast_lt.mpr hn_ge; linarith
      have h1 : (1 - t) * ‖z‖ / ε < (n : ℝ) + 2 := lt_trans hN hn_gt
      have h2 := (div_lt_iff₀ hε).mp h1
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      linarith
    have hvC : v.1 ∈ C := ⟨hv_val_L, hv_ne, t • z, ht_P, htz_vP⟩
    have hv_not_edge : v.1 ∉ C_edge := by
      intro hv_edge
      have hstrict_v : 2 * f v.1 z < f v.1 v.1 := mem_iInter₂.mp hzU.2 v.1 hv_edge
      have htight : 2 * f v.1 (t • z) = f v.1 v.1 := (hf_spec v.1 hvC (t • z) ht_P).2.mpr htz_vP
      rw [map_smul, smul_eq_mul] at htight
      have hpos_v : 0 < f v.1 v.1 := hf_pos v.1 hvC
      nlinarith
    have htz_eq : t • z = (2⁻¹ : ℝ) • v.1 := by
      by_contra hne
      exact hv_not_edge ⟨hvC, t • z, ht_P, htz_vP, hne⟩
    exact ⟨t, ht_pos, ht_lt1, v.1, hvC, htz_eq⟩
  -- Construct infinitely many non-collinear rays inside `ball z₁ η ⊆ U`:
  let z_perp : V := EuclideanSpace.single 0 (-z₁.ofLp 1) + EuclideanSpace.single 1 (z₁.ofLp 0)
  have hzp_0 : z_perp.ofLp 0 = -z₁.ofLp 1 := by
    change (EuclideanSpace.single 0 (-z₁.ofLp 1)).ofLp 0 + (EuclideanSpace.single 1 (z₁.ofLp 0)).ofLp 0 = _
    rw [EuclideanSpace.single, EuclideanSpace.single, PiLp.single_apply, PiLp.single_apply]; norm_num
  have hzp_1 : z_perp.ofLp 1 = z₁.ofLp 0 := by
    change (EuclideanSpace.single 0 (-z₁.ofLp 1)).ofLp 1 + (EuclideanSpace.single 1 (z₁.ofLp 0)).ofLp 1 = _
    rw [EuclideanSpace.single, EuclideanSpace.single, PiLp.single_apply, PiLp.single_apply]; norm_num
  have hzp_norm : ‖z_perp‖ = ‖z₁‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change Real.sqrt (‖z_perp.ofLp 0‖ ^ 2 + ‖z_perp.ofLp 1‖ ^ 2) = Real.sqrt (‖z₁.ofLp 0‖ ^ 2 + ‖z₁.ofLp 1‖ ^ 2)
    rw [hzp_0, hzp_1, norm_neg, add_comm]
  have hzp_inn : ⟪z₁, z_perp⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change z_perp.ofLp 0 * z₁.ofLp 0 + z_perp.ofLp 1 * z₁.ofLp 1 = 0
    rw [hzp_0, hzp_1]; ring
  let rayPt : ℕ → V := fun n => z₁ + (η / (2 * (‖z₁‖ + 1) * ((n : ℝ) + 1))) • z_perp
  have hray_U : ∀ n, rayPt n ∈ U := fun n => hηU (by
    rw [Metric.mem_ball, dist_eq_norm, show rayPt n - z₁ = (η / (2 * (‖z₁‖ + 1) * ((n : ℝ) + 1))) • z_perp by
      dsimp only [rayPt]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < η / (2 * (‖z₁‖ + 1) * ((n : ℝ) + 1))), hzp_norm]
    have hpos : (0 : ℝ) < 2 * (‖z₁‖ + 1) * ((n : ℝ) + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hle1 : ‖z₁‖ < 2 * (‖z₁‖ + 1) * ((n : ℝ) + 1) := by nlinarith [norm_nonneg z₁]
    nlinarith)
  choose rayT hrayT_pos _ rayV hrayV_C hray_eq using fun n => hexit (rayPt n) (hray_U n)
  obtain ⟨m, -, n, -, hmn, heqV⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo Set.infinite_univ (fun k _ => hrayV_C k) hC_fin
  have heq_pts : rayT m • rayPt m = rayT n • rayPt n := by rw [hray_eq m, hray_eq n, heqV]
  have hinn1 : rayT m * ⟪z₁, rayPt m⟫ = rayT n * ⟪z₁, rayPt n⟫ := by
    have h0' : ⟪z₁, rayT m • rayPt m⟫ = ⟪z₁, rayT n • rayPt n⟫ := congrArg (fun x => ⟪z₁, x⟫) heq_pts
    rwa [real_inner_smul_right, real_inner_smul_right] at h0'
  have hinn_ray : ∀ k, ⟪z₁, rayPt k⟫ = ‖z₁‖ ^ 2 := fun k => by
    change ⟪z₁, z₁ + (η / (2 * (‖z₁‖ + 1) * ((k : ℝ) + 1))) • z_perp⟫ = ‖z₁‖ ^ 2
    rw [inner_add_right, real_inner_smul_right z₁ z_perp, hzp_inn, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  rw [hinn_ray m, hinn_ray n] at hinn1
  have hT_eq : rayT m = rayT n := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz1_ne)) hinn1
  rw [hT_eq] at heq_pts
  have hpt_eq : rayPt m = rayPt n := smul_right_injective V (hrayT_pos n).ne' heq_pts
  have hcoeff_eq : (η / (2 * (‖z₁‖ + 1) * ((m : ℝ) + 1))) • z_perp =
      (η / (2 * (‖z₁‖ + 1) * ((n : ℝ) + 1))) • z_perp := by
    dsimp only [rayPt] at hpt_eq; exact add_left_cancel hpt_eq
  have hzp_ne : z_perp ≠ 0 := norm_ne_zero_iff.mp (hzp_norm.symm ▸ norm_ne_zero_iff.mpr hz1_ne)
  have hsc : η / (2 * (‖z₁‖ + 1) * ((m : ℝ) + 1)) = η / (2 * (‖z₁‖ + 1) * ((n : ℝ) + 1)) :=
    smul_left_injective ℝ hzp_ne hcoeff_eq
  have hden : 2 * (‖z₁‖ + 1) * ((m : ℝ) + 1) = 2 * (‖z₁‖ + 1) * ((n : ℝ) + 1) := by
    have h1 := div_eq_div_iff (by positivity : 2 * (‖z₁‖ + 1) * ((m : ℝ) + 1) ≠ 0)
      (by positivity : 2 * (‖z₁‖ + 1) * ((n : ℝ) + 1) ≠ 0) |>.mp hsc
    nlinarith
  have hmn_real : (m : ℝ) = n := by nlinarith [norm_nonneg z₁]
  exact hmn (Nat.cast_injective hmn_real)

/-- Helper for 1 edge pair `{±v₁}` in `ℝ^2`. -/
private lemma posdef_one_pair_2d
    (P C C_edge : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))
    (hf_spec : ∀ v ∈ C, f v v = 2 ∧ ∀ z ∈ P, f v z ≤ 1 ∧ (f v z = 1 ↔ z - v ∈ P))
    (hf_neg : ∀ {v}, v ∈ C_edge → f (-v) = -f v)
    (hQ_of_edge_orth : ∀ (Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ),
      (∀ v ∈ C_edge, ∀ z, f v z = 0 → Q v z = 0) →
      ∀ v ∈ C, ∀ x ∈ P, x - v ∈ P → Q v (v - (2 : ℝ) • x) = 0)
    (v₁ : EuclideanSpace ℝ (Fin 2)) (hv₁ : v₁ ∈ C_edge)
    (hv₁_ex : v₁ ∈ C ∧ ∃ z ∈ P, z - v₁ ∈ P ∧ z ≠ (2⁻¹ : ℝ) • v₁)
    (hall : ∀ v ∈ C_edge, v = v₁ ∨ v = -v₁) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ,
      (∀ u w, Q u w = Q w u) ∧ (∀ u, u ≠ 0 → 0 < Q u u) ∧
      ∀ v ∈ C, ∀ x ∈ P, x - v ∈ P → Q v (v - (2 : ℝ) • x) = 0 := by
  let V := EuclideanSpace ℝ (Fin 2)
  have hfn1 : f (-v₁) = -f v₁ := hf_neg hv₁
  rcases hv₁_ex with ⟨hv₁C, z₁, hz₁, hz₁v, hz₁ne⟩
  set w₁ := z₁ - (2⁻¹ : ℝ) • v₁
  have hw₁_ne : w₁ ≠ 0 := sub_ne_zero.mpr hz₁ne
  have hfw1 : f v₁ w₁ = 0 := by
    dsimp only [w₁]; rw [map_sub, map_smul, smul_eq_mul, ((hf_spec v₁ hv₁C).2 z₁ hz₁).2.mpr hz₁v,
      (hf_spec v₁ hv₁C).1]; ring
  let M : (Fin 2 → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c => c 0 • v₁ + c 1 • w₁
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply]; module
      map_smul' := fun t c => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hM_inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]; intro c hc
    change c 0 • v₁ + c 1 • w₁ = 0 at hc
    have h1 : f v₁ (c 0 • v₁ + c 1 • w₁) = 0 := by rw [hc, map_zero]
    rw [map_add, map_smul, map_smul, (hf_spec v₁ hv₁C).1, hfw1, smul_eq_mul, smul_eq_mul] at h1
    have hc0 : c 0 = 0 := by linarith
    rw [hc0, zero_smul, zero_add] at hc
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hw₁_ne
    ext i; fin_cases i
    · exact hc0
    · exact hc1
  have hM_bij : Function.Bijective M :=
    ⟨hM_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin]) |>.mp hM_inj⟩
  let e := LinearEquiv.ofBijective M hM_bij
  let g : V →ₗ[ℝ] ℝ := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp e.symm.toLinearMap
  have hgv1 : g v₁ = 0 := by
    have h1 : e (fun i => if i = 0 then 1 else 0) = v₁ := by
      change (1 : ℝ) • v₁ + (0 : ℝ) • w₁ = v₁; simp
    change (e.symm v₁) 1 = 0; rw [← h1, e.symm_apply_apply]; rfl
  have hker_fg : ∀ z, f v₁ z = 0 → g z = 0 → z = 0 := fun z hz1 hz2 => by
    have hre := e.apply_symm_apply z
    set c := e.symm z
    have hc1 : c 1 = 0 := hz2
    have hzeq : z = c 0 • v₁ + c 1 • w₁ := hre.symm
    rw [hc1, zero_smul, add_zero] at hzeq
    rw [hzeq, map_smul, (hf_spec v₁ hv₁C).1, smul_eq_mul] at hz1
    have hc0 : c 0 = 0 := by linarith
    rw [hzeq, hc0, zero_smul]
  obtain ⟨Q, hQ_eq, hQ_sym, hQ_pos⟩ := mk_posdef_from_coords (f v₁) g hker_fg 1 0 1 one_pos (by norm_num)
  refine ⟨Q, hQ_sym, hQ_pos, hQ_of_edge_orth Q fun v hv z hz0 => ?_⟩
  rcases hall v hv with rfl | rfl
  · rw [hQ_eq, hz0, hgv1]; ring
  · rw [hfn1, LinearMap.neg_apply, neg_eq_zero] at hz0
    rw [hQ_eq, map_neg, map_neg, hz0, hgv1]; ring

/-- Helper for 2 edge pairs `{±v₁, ±v₂}` (parallelogram) in `ℝ^2`. -/
private lemma posdef_two_pairs_2d
    (P C C_edge : Set (EuclideanSpace ℝ (Fin 2)))
    (hsym : ∀ x ∈ P, -x ∈ P)
    (f : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))
    (hf_spec : ∀ v ∈ C, f v v = 2 ∧ ∀ z ∈ P, f v z ≤ 1 ∧ (f v z = 1 ↔ z - v ∈ P))
    (hf_ge : ∀ v ∈ C, ∀ z ∈ P, -1 ≤ f v z)
    (hf_neg : ∀ {v}, v ∈ C_edge → f (-v) = -f v)
    (hker_indep : ∀ {v₁ v₂}, v₁ ∈ C_edge → v₂ ∈ C_edge → v₁ ≠ v₂ → v₁ ≠ -v₂ →
      ∀ z, f v₁ z = 0 → f v₂ z = 0 → z = 0)
    (hmemP_edge : ∀ z, (∀ v ∈ C_edge, f v z ≤ 1) → z ∈ P)
    (hQ_of_edge_orth : ∀ (Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ),
      (∀ v ∈ C_edge, ∀ z, f v z = 0 → Q v z = 0) →
      ∀ v ∈ C, ∀ x ∈ P, x - v ∈ P → Q v (v - (2 : ℝ) • x) = 0)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (hv₁ : v₁ ∈ C_edge) (hv₂ : v₂ ∈ C_edge)
    (hv₁C : v₁ ∈ C) (hv₂C : v₂ ∈ C) (hne1 : v₁ ≠ v₂) (hne2 : v₁ ≠ -v₂)
    (hall : ∀ v ∈ C_edge, v = v₁ ∨ v = -v₁ ∨ v = v₂ ∨ v = -v₂) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ,
      (∀ u w, Q u w = Q w u) ∧ (∀ u, u ≠ 0 → 0 < Q u u) ∧
      ∀ v ∈ C, ∀ x ∈ P, x - v ∈ P → Q v (v - (2 : ℝ) • x) = 0 := by
  let V := EuclideanSpace ℝ (Fin 2)
  have hfn1 : f (-v₁) = -f v₁ := hf_neg hv₁
  have hfn2 : f (-v₂) = -f v₂ := hf_neg hv₂
  have hker12 := hker_indep hv₁ hv₂ hne1 hne2
  let Φ : V →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![f v₁, f v₂]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro z hz
    exact hker12 z (congrFun hz 0) (congrFun hz 1)
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]) |>.mp hΦ_inj⟩
  have hbox_P : ∀ z : V, |f v₁ z| ≤ 1 → |f v₂ z| ≤ 1 → z ∈ P := fun z h1 h2 => by
    refine hmemP_edge z fun v hv => ?_
    rcases hall v hv with rfl | rfl | rfl | rfl
    · exact (abs_le.mp h1).2
    · rw [hfn1, LinearMap.neg_apply]; linarith [(abs_le.mp h1).1]
    · exact (abs_le.mp h2).2
    · rw [hfn2, LinearMap.neg_apply]; linarith [(abs_le.mp h2).1]
  have hcoord_ex : ∀ a b' : ℝ, ∃ z : V, f v₁ z = a ∧ f v₂ z = b' := fun a b' => by
    obtain ⟨z, hz⟩ := hΦ_bij.2 ![a, b']
    exact ⟨z, congrFun hz 0, congrFun hz 1⟩
  have hf2_v1 : f v₂ v₁ = 0 := by
    obtain ⟨zpp, hzpp1, hzpp2⟩ := hcoord_ex 1 1
    obtain ⟨zpm, hzpm1, hzpm2⟩ := hcoord_ex 1 (-1)
    have hzpp_P : zpp ∈ P := hbox_P zpp (by rw [hzpp1]; norm_num) (by rw [hzpp2]; norm_num)
    have hzpm_P : zpm ∈ P := hbox_P zpm (by rw [hzpm1]; norm_num) (by rw [hzpm2]; norm_num)
    have h1 : v₁ - zpp ∈ P := by
      simpa [neg_sub] using hsym (zpp - v₁) (((hf_spec v₁ hv₁C).2 zpp hzpp_P).2.mp hzpp1)
    have h2 : v₁ - zpm ∈ P := by
      simpa [neg_sub] using hsym (zpm - v₁) (((hf_spec v₁ hv₁C).2 zpm hzpm_P).2.mp hzpm1)
    have hge := hf_ge v₂ hv₂C (v₁ - zpp) h1
    have hle := ((hf_spec v₂ hv₂C).2 (v₁ - zpm) h2).1
    rw [map_sub, hzpp2] at hge; rw [map_sub, hzpm2] at hle
    linarith
  have hf1_v2 : f v₁ v₂ = 0 := by
    obtain ⟨zpp, hzpp1, hzpp2⟩ := hcoord_ex 1 1
    obtain ⟨zmp, hzmp1, hzmp2⟩ := hcoord_ex (-1) 1
    have hzpp_P : zpp ∈ P := hbox_P zpp (by rw [hzpp1]; norm_num) (by rw [hzpp2]; norm_num)
    have hzmp_P : zmp ∈ P := hbox_P zmp (by rw [hzmp1]; norm_num) (by rw [hzmp2]; norm_num)
    have h1 : v₂ - zpp ∈ P := by
      simpa [neg_sub] using hsym (zpp - v₂) (((hf_spec v₂ hv₂C).2 zpp hzpp_P).2.mp hzpp2)
    have h2 : v₂ - zmp ∈ P := by
      simpa [neg_sub] using hsym (zmp - v₂) (((hf_spec v₂ hv₂C).2 zmp hzmp_P).2.mp hzmp2)
    have hge := hf_ge v₁ hv₁C (v₂ - zpp) h1
    have hle := ((hf_spec v₁ hv₁C).2 (v₂ - zmp) h2).1
    rw [map_sub, hzpp1] at hge; rw [map_sub, hzmp1] at hle
    linarith
  obtain ⟨Q, hQ_eq, hQ_sym, hQ_pos⟩ := mk_posdef_from_coords (f v₁) (f v₂) hker12 1 0 1 one_pos (by norm_num)
  refine ⟨Q, hQ_sym, hQ_pos, hQ_of_edge_orth Q fun v hv z hz0 => ?_⟩
  rcases hall v hv with rfl | rfl | rfl | rfl
  · rw [hQ_eq, hz0, hf2_v1]; ring
  · rw [hfn1, LinearMap.neg_apply, neg_eq_zero] at hz0
    rw [hQ_eq, map_neg, map_neg, hz0, hf2_v1]; ring
  · rw [hQ_eq, hz0, hf1_v2]; ring
  · rw [hfn2, LinearMap.neg_apply, neg_eq_zero] at hz0
    rw [hQ_eq, map_neg, map_neg, hz0, hf1_v2]; ring

/-- Helper: for 3 pairwise non-opposite edge contacts in `ℝ^2`, orient `v₁, v₂` so that
`f v₃ = α • f w₁ + β • f w₂` with `α > 0, β > 0`. -/
private lemma hex_pos_lin_2d
    (C_edge : Set (EuclideanSpace ℝ (Fin 2)))
    (hneg_edge : ∀ {v}, v ∈ C_edge → -v ∈ C_edge)
    (f : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))
    (hf_neg : ∀ {v}, v ∈ C_edge → f (-v) = -f v)
    (hker_indep : ∀ {v₁ v₂}, v₁ ∈ C_edge → v₂ ∈ C_edge → v₁ ≠ v₂ → v₁ ≠ -v₂ →
      ∀ z, f v₁ z = 0 → f v₂ z = 0 → z = 0)
    (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2))
    (hv₁ : v₁ ∈ C_edge) (hv₂ : v₂ ∈ C_edge) (hv₃ : v₃ ∈ C_edge)
    (h12 : v₁ ≠ v₂) (h12n : v₁ ≠ -v₂) (h13 : v₁ ≠ v₃) (h13n : v₁ ≠ -v₃)
    (h23 : v₂ ≠ v₃) (h23n : v₂ ≠ -v₃)
    (hall : ∀ v ∈ C_edge, v = v₁ ∨ v = -v₁ ∨ v = v₂ ∨ v = -v₂ ∨ v = v₃ ∨ v = -v₃) :
    ∃ w₁ ∈ C_edge, ∃ w₂ ∈ C_edge, ∃ w₃ ∈ C_edge,
      w₁ ≠ w₂ ∧ w₁ ≠ -w₂ ∧
      (∀ v ∈ C_edge, v = w₁ ∨ v = -w₁ ∨ v = w₂ ∨ v = -w₂ ∨ v = w₃ ∨ v = -w₃) ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ f w₃ = α • f w₁ + β • f w₂ := by
  classical
  let V := EuclideanSpace ℝ (Fin 2)
  have hker12 := hker_indep hv₁ hv₂ h12 h12n
  let Φ : V →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![f v₁, f v₂]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro z hz; exact hker12 z (congrFun hz 0) (congrFun hz 1)
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]) |>.mp hΦ_inj⟩
  obtain ⟨u₁, hu₁⟩ := hΦ_bij.2 ![1, 0]
  obtain ⟨u₂, hu₂⟩ := hΦ_bij.2 ![0, 1]
  have hu1_1 : f v₁ u₁ = 1 := congrFun hu₁ 0
  have hu1_2 : f v₂ u₁ = 0 := congrFun hu₁ 1
  have hu2_1 : f v₁ u₂ = 0 := congrFun hu₂ 0
  have hu2_2 : f v₂ u₂ = 1 := congrFun hu₂ 1
  set α₀ := f v₃ u₁
  set β₀ := f v₃ u₂
  have hf3_eq : f v₃ = α₀ • f v₁ + β₀ • f v₂ := by
    apply LinearMap.ext; intro z
    have hz_eq : z = f v₁ z • u₁ + f v₂ z • u₂ := hΦ_inj (by
      ext i; fin_cases i
      · change f v₁ z = f v₁ (f v₁ z • u₁ + f v₂ z • u₂)
        rw [map_add, map_smul, map_smul, hu1_1, hu2_1, smul_eq_mul, smul_eq_mul]; ring
      · change f v₂ z = f v₂ (f v₁ z • u₁ + f v₂ z • u₂)
        rw [map_add, map_smul, map_smul, hu1_2, hu2_2, smul_eq_mul, smul_eq_mul]; ring)
    conv_lhs => rw [hz_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [α₀, β₀]; ring
  have hα0_ne : α₀ ≠ 0 := fun h0' => by
    rw [h0', zero_smul, zero_add] at hf3_eq
    have hker23 := hker_indep hv₂ hv₃ h23 h23n
    have h0u1 : u₁ = 0 := hker23 u₁ hu1_2 (by rw [hf3_eq, LinearMap.smul_apply, hu1_2, smul_zero])
    rw [h0u1, map_zero] at hu1_1; norm_num at hu1_1
  have hβ0_ne : β₀ ≠ 0 := fun h0' => by
    rw [h0', zero_smul, add_zero] at hf3_eq
    have hker13 := hker_indep hv₁ hv₃ h13 h13n
    have h0u2 : u₂ = 0 := hker13 u₂ hu2_1 (by rw [hf3_eq, LinearMap.smul_apply, hu2_1, smul_zero])
    rw [h0u2, map_zero] at hu2_2; norm_num at hu2_2
  let w₁ : V := if 0 < α₀ then v₁ else -v₁
  let w₂ : V := if 0 < β₀ then v₂ else -v₂
  have hw1_e : w₁ ∈ C_edge := by dsimp only [w₁]; split_ifs; exact hv₁; exact hneg_edge hv₁
  have hw2_e : w₂ ∈ C_edge := by dsimp only [w₂]; split_ifs; exact hv₂; exact hneg_edge hv₂
  have hfw1 : f w₁ = if 0 < α₀ then f v₁ else -f v₁ := by
    dsimp only [w₁]; split_ifs; rfl; exact hf_neg hv₁
  have hfw2 : f w₂ = if 0 < β₀ then f v₂ else -f v₂ := by
    dsimp only [w₂]; split_ifs; rfl; exact hf_neg hv₂
  refine ⟨w₁, hw1_e, w₂, hw2_e, v₃, hv₃, ?_, ?_, ?_, |α₀|, |β₀|,
    abs_pos.mpr hα0_ne, abs_pos.mpr hβ0_ne, ?_⟩
  · dsimp only [w₁, w₂]; by_cases ha : 0 < α₀ <;> by_cases hb : 0 < β₀ <;> simp only [ha, hb, ↓reduceIte] <;> intro h
    · exact h12 h
    · exact h12n h
    · exact h12n (by rw [← h, neg_neg])
    · exact h12 (neg_injective h)
  · dsimp only [w₁, w₂]; by_cases ha : 0 < α₀ <;> by_cases hb : 0 < β₀ <;> simp only [ha, hb, ↓reduceIte] <;> intro h
    · exact h12n h
    · rw [neg_neg] at h; exact h12 h
    · exact h12 (neg_injective h)
    · rw [neg_neg] at h; exact h12n (by rw [← h, neg_neg])
  · intro v hv
    rcases hall v hv with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [w₁]; by_cases ha : 0 < α₀
      · rw [if_pos ha]; exact Or.inl rfl
      · rw [if_neg ha]; exact Or.inr (Or.inl (neg_neg _).symm)
    · dsimp only [w₁]; by_cases ha : 0 < α₀
      · rw [if_pos ha]; exact Or.inr (Or.inl rfl)
      · rw [if_neg ha]; exact Or.inl rfl
    · dsimp only [w₂]; by_cases hb : 0 < β₀
      · rw [if_pos hb]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [if_neg hb]; exact Or.inr (Or.inr (Or.inr (Or.inl (neg_neg _).symm)))
    · dsimp only [w₂]; by_cases hb : 0 < β₀
      · rw [if_pos hb]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [if_neg hb]; exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rw [hf3_eq, hfw1, hfw2]
    apply LinearMap.ext; intro z
    by_cases ha : 0 < α₀ <;> by_cases hb : 0 < β₀
    · simp only [ha, hb, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        abs_of_pos ha, abs_of_pos hb]
    · have hb' : β₀ < 0 := lt_of_le_of_ne (not_lt.mp hb) hβ0_ne
      simp only [ha, hb, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
        smul_eq_mul, abs_of_pos ha, abs_of_neg hb']; ring
    · have ha' : α₀ < 0 := lt_of_le_of_ne (not_lt.mp ha) hα0_ne
      simp only [ha, hb, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
        smul_eq_mul, abs_of_neg ha', abs_of_pos hb]; ring
    · have ha' : α₀ < 0 := lt_of_le_of_ne (not_lt.mp ha) hα0_ne
      have hb' : β₀ < 0 := lt_of_le_of_ne (not_lt.mp hb) hβ0_ne
      simp only [ha, hb, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
        smul_eq_mul, abs_of_neg ha', abs_of_neg hb']; ring

/-- Helper for 3 edge pairs `{±v₁, ±v₂, ±v₃}` (centrally symmetric hexagon) in `ℝ^2`,
using the explicit positive-definite form `Q = α f₁⊗f₁ + ((α+β-1)/2)(f₁⊗f₂ + f₂⊗f₁) + β f₂⊗f₂`. -/
private lemma posdef_three_pairs_2d
    (P C C_edge : Set (EuclideanSpace ℝ (Fin 2)))
    (hsym : ∀ x ∈ P, -x ∈ P)
    (hmid : ∀ v ∈ C, (2⁻¹ : ℝ) • v ∈ P ∧ (2⁻¹ : ℝ) • v - v ∈ P)
    (hneg_edge : ∀ {v}, v ∈ C_edge → -v ∈ C_edge)
    (hCedge_mem : ∀ {v}, v ∈ C_edge → v ∈ C ∧ ∃ z ∈ P, z - v ∈ P ∧ z ≠ (2⁻¹ : ℝ) • v)
    (f : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))
    (hf_spec : ∀ v ∈ C, f v v = 2 ∧ ∀ z ∈ P, f v z ≤ 1 ∧ (f v z = 1 ↔ z - v ∈ P))
    (hf_ge : ∀ v ∈ C, ∀ z ∈ P, -1 ≤ f v z)
    (hf_neg : ∀ {v}, v ∈ C_edge → f (-v) = -f v)
    (hker_indep : ∀ {v₁ v₂}, v₁ ∈ C_edge → v₂ ∈ C_edge → v₁ ≠ v₂ → v₁ ≠ -v₂ →
      ∀ z, f v₁ z = 0 → f v₂ z = 0 → z = 0)
    (hmemP_edge : ∀ z, (∀ v ∈ C_edge, f v z ≤ 1) → z ∈ P)
    (hQ_of_edge_orth : ∀ (Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ),
      (∀ v ∈ C_edge, ∀ z, f v z = 0 → Q v z = 0) →
      ∀ v ∈ C, ∀ x ∈ P, x - v ∈ P → Q v (v - (2 : ℝ) • x) = 0)
    (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2))
    (hv₁ : v₁ ∈ C_edge) (hv₂ : v₂ ∈ C_edge) (hv₃ : v₃ ∈ C_edge)
    (h12 : v₁ ≠ v₂) (h12n : v₁ ≠ -v₂) (h13 : v₁ ≠ v₃) (h13n : v₁ ≠ -v₃)
    (h23 : v₂ ≠ v₃) (h23n : v₂ ≠ -v₃)
    (hall : ∀ v ∈ C_edge, v = v₁ ∨ v = -v₁ ∨ v = v₂ ∨ v = -v₂ ∨ v = v₃ ∨ v = -v₃) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ,
      (∀ u w, Q u w = Q w u) ∧ (∀ u, u ≠ 0 → 0 < Q u u) ∧
      ∀ v ∈ C, ∀ x ∈ P, x - v ∈ P → Q v (v - (2 : ℝ) • x) = 0 := by
  classical
  let V := EuclideanSpace ℝ (Fin 2)
  obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12', h12n', hall', α, β, hα, hβ, hf3_lin⟩ :=
    hex_pos_lin_2d C_edge hneg_edge f hf_neg hker_indep v₁ v₂ v₃ hv₁ hv₂ hv₃ h12 h12n h13 h13n h23 h23n hall
  have hw₁C := (hCedge_mem hw₁).1
  have hw₂C := (hCedge_mem hw₂).1
  have hw₃C := (hCedge_mem hw₃).1
  have hfn1 : f (-w₁) = -f w₁ := hf_neg hw₁
  have hfn2 : f (-w₂) = -f w₂ := hf_neg hw₂
  have hfn3 : f (-w₃) = -f w₃ := hf_neg hw₃
  have hker12 := hker_indep hw₁ hw₂ h12' h12n'
  let Φ : V →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![f w₁, f w₂]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro z hz; exact hker12 z (congrFun hz 0) (congrFun hz 1)
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]) |>.mp hΦ_inj⟩
  have hcoord_ex : ∀ a b' : ℝ, ∃ z : V, f w₁ z = a ∧ f w₂ z = b' := fun a b' => by
    obtain ⟨z, hz⟩ := hΦ_bij.2 ![a, b']
    exact ⟨z, congrFun hz 0, congrFun hz 1⟩
  have hhex_P : ∀ z : V, |f w₁ z| ≤ 1 → |f w₂ z| ≤ 1 → |α * f w₁ z + β * f w₂ z| ≤ 1 → z ∈ P :=
    fun z h1 h2 h3 => by
      refine hmemP_edge z fun v hv => ?_
      rcases hall' v hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (abs_le.mp h1).2
      · rw [hfn1, LinearMap.neg_apply]; linarith [(abs_le.mp h1).1]
      · exact (abs_le.mp h2).2
      · rw [hfn2, LinearMap.neg_apply]; linarith [(abs_le.mp h2).1]
      · rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        exact (abs_le.mp h3).2
      · rw [hfn3, LinearMap.neg_apply, hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul]
        linarith [(abs_le.mp h3).1]
  have hu_pos : 0 < α + β - 1 := by
    obtain ⟨_, z₃, hz₃, hz₃v, hz₃ne⟩ := hCedge_mem hw₃
    have hmid3 := hmid w₃ hw₃C
    have hz3_f3 : f w₃ z₃ = 1 := ((hf_spec w₃ hw₃C).2 z₃ hz₃).2.mpr hz₃v
    have hm3_f3 : f w₃ ((2⁻¹ : ℝ) • w₃) = 1 := by rw [map_smul, (hf_spec w₃ hw₃C).1, smul_eq_mul]; ring
    rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hz3_f3 hm3_f3
    have hz3_1 := ((hf_spec w₁ hw₁C).2 z₃ hz₃).1
    have hz3_2 := ((hf_spec w₂ hw₂C).2 z₃ hz₃).1
    have hm3_1 := ((hf_spec w₁ hw₁C).2 _ hmid3.1).1
    have hm3_2 := ((hf_spec w₂ hw₂C).2 _ hmid3.1).1
    by_contra hle; push Not at hle
    have heq1 : f w₁ z₃ = 1 := by nlinarith only [hα, hβ, hle, hz3_1, hz3_2, hz3_f3]
    have heq2 : f w₂ z₃ = 1 := by nlinarith only [hα, hβ, hle, hz3_1, hz3_2, hz3_f3]
    have heq1m : f w₁ ((2⁻¹ : ℝ) • w₃) = 1 := by nlinarith only [hα, hβ, hle, hm3_1, hm3_2, hm3_f3]
    have heq2m : f w₂ ((2⁻¹ : ℝ) • w₃) = 1 := by nlinarith only [hα, hβ, hle, hm3_1, hm3_2, hm3_f3]
    exact hz₃ne (hΦ_inj (by ext i; fin_cases i <;> simp [Φ, heq1, heq2, heq1m, heq2m]))
  have hv_pos : 0 < 1 + α - β := by
    obtain ⟨_, z₂, hz₂, hz₂v, hz₂ne⟩ := hCedge_mem hw₂
    have hmid2 := hmid w₂ hw₂C
    have hz2_2 : f w₂ z₂ = 1 := ((hf_spec w₂ hw₂C).2 z₂ hz₂).2.mpr hz₂v
    have hm2_2 : f w₂ ((2⁻¹ : ℝ) • w₂) = 1 := by rw [map_smul, (hf_spec w₂ hw₂C).1, smul_eq_mul]; ring
    have hz2_1 := hf_ge w₁ hw₁C z₂ hz₂
    have hm2_1 := hf_ge w₁ hw₁C _ hmid2.1
    have hz2_3 := ((hf_spec w₃ hw₃C).2 z₂ hz₂).1
    have hm2_3 := ((hf_spec w₃ hw₃C).2 _ hmid2.1).1
    rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hz2_2, mul_one] at hz2_3
    rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hm2_2, mul_one] at hm2_3
    by_contra hle; push Not at hle
    have heq1 : f w₁ z₂ = -1 := by nlinarith only [hα, hle, hz2_1, hz2_3]
    have heq1m : f w₁ ((2⁻¹ : ℝ) • w₂) = -1 := by nlinarith only [hα, hle, hm2_1, hm2_3]
    exact hz₂ne (hΦ_inj (by ext i; fin_cases i <;> simp [Φ, heq1, hz2_2, heq1m, hm2_2]))
  have hw_pos : 0 < 1 + β - α := by
    obtain ⟨_, z₁, hz₁, hz₁v, hz₁ne⟩ := hCedge_mem hw₁
    have hmid1 := hmid w₁ hw₁C
    have hz1_1 : f w₁ z₁ = 1 := ((hf_spec w₁ hw₁C).2 z₁ hz₁).2.mpr hz₁v
    have hm1_1 : f w₁ ((2⁻¹ : ℝ) • w₁) = 1 := by rw [map_smul, (hf_spec w₁ hw₁C).1, smul_eq_mul]; ring
    have hz1_2 := hf_ge w₂ hw₂C z₁ hz₁
    have hm1_2 := hf_ge w₂ hw₂C _ hmid1.1
    have hz1_3 := ((hf_spec w₃ hw₃C).2 z₁ hz₁).1
    have hm1_3 := ((hf_spec w₃ hw₃C).2 _ hmid1.1).1
    rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hz1_1, mul_one] at hz1_3
    rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hm1_1, mul_one] at hm1_3
    by_contra hle; push Not at hle
    have heq2 : f w₂ z₁ = -1 := by nlinarith only [hβ, hle, hz1_2, hz1_3]
    have heq2m : f w₂ ((2⁻¹ : ℝ) • w₁) = -1 := by nlinarith only [hβ, hle, hm1_2, hm1_3]
    exact hz₁ne (hΦ_inj (by ext i; fin_cases i <;> simp [Φ, hz1_1, heq2, hm1_1, heq2m]))
  have hfw2_w1 : f w₂ w₁ = (1 - α - β) / β := by
    obtain ⟨p1, hp1_1, hp1_2⟩ := hcoord_ex 1 ((1 - α) / β)
    obtain ⟨p2, hp2_1, hp2_2⟩ := hcoord_ex 1 (-1)
    have hp1_P : p1 ∈ P := hhex_P p1 (by rw [hp1_1]; norm_num)
      (by rw [hp1_2, abs_le]; exact ⟨by rw [le_div_iff₀ hβ]; linarith, by rw [div_le_iff₀ hβ]; linarith⟩)
      (by rw [hp1_1, hp1_2, mul_one, mul_div_cancel₀ _ hβ.ne']; norm_num)
    have hp2_P : p2 ∈ P := hhex_P p2 (by rw [hp2_1]; norm_num) (by rw [hp2_2]; norm_num)
      (by rw [hp2_1, hp2_2, abs_le]; constructor <;> linarith)
    have h1 : w₁ - p1 ∈ P := by
      simpa [neg_sub] using hsym (p1 - w₁) (((hf_spec w₁ hw₁C).2 p1 hp1_P).2.mp hp1_1)
    have h2 : w₁ - p2 ∈ P := by
      simpa [neg_sub] using hsym (p2 - w₁) (((hf_spec w₁ hw₁C).2 p2 hp2_P).2.mp hp2_1)
    have hge := hf_ge w₂ hw₂C (w₁ - p1) h1
    have h3le := ((hf_spec w₃ hw₃C).2 (w₁ - p2) h2).1
    rw [map_sub, hp1_2] at hge
    rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      map_sub, map_sub, (hf_spec w₁ hw₁C).1, hp2_1, hp2_2] at h3le
    have hle' : f w₂ w₁ ≤ (1 - α - β) / β := by rw [le_div_iff₀ hβ]; linarith
    have hge2 : (1 - α) / β - 1 ≤ f w₂ w₁ := by linarith
    have hsub_eq : (1 - α) / β - 1 = (1 - α - β) / β := by field_simp [hβ.ne']
    rw [hsub_eq] at hge2
    exact le_antisymm hle' hge2
  have hfw1_w2 : f w₁ w₂ = (1 - α - β) / α := by
    obtain ⟨p1, hp1_1, hp1_2⟩ := hcoord_ex ((1 - β) / α) 1
    obtain ⟨p2, hp2_1, hp2_2⟩ := hcoord_ex (-1) 1
    have hp1_P : p1 ∈ P := hhex_P p1
      (by rw [hp1_1, abs_le]; exact ⟨by rw [le_div_iff₀ hα]; linarith, by rw [div_le_iff₀ hα]; linarith⟩)
      (by rw [hp1_2]; norm_num)
      (by rw [hp1_1, hp1_2, mul_one, mul_div_cancel₀ _ hα.ne']; norm_num)
    have hp2_P : p2 ∈ P := hhex_P p2 (by rw [hp2_1]; norm_num) (by rw [hp2_2]; norm_num)
      (by rw [hp2_1, hp2_2, abs_le]; constructor <;> linarith)
    have h1 : w₂ - p1 ∈ P := by
      simpa [neg_sub] using hsym (p1 - w₂) (((hf_spec w₂ hw₂C).2 p1 hp1_P).2.mp hp1_2)
    have h2 : w₂ - p2 ∈ P := by
      simpa [neg_sub] using hsym (p2 - w₂) (((hf_spec w₂ hw₂C).2 p2 hp2_P).2.mp hp2_2)
    have hge := hf_ge w₁ hw₁C (w₂ - p1) h1
    have h3le := ((hf_spec w₃ hw₃C).2 (w₂ - p2) h2).1
    rw [map_sub, hp1_1] at hge
    rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      map_sub, map_sub, (hf_spec w₂ hw₂C).1, hp2_1, hp2_2] at h3le
    have hle' : f w₁ w₂ ≤ (1 - α - β) / α := by rw [le_div_iff₀ hα]; linarith
    have hge2 : (1 - β) / α - 1 ≤ f w₁ w₂ := by linarith
    have hsub_eq : (1 - β) / α - 1 = (1 - α - β) / α := by field_simp [hα.ne']; ring
    rw [hsub_eq] at hge2
    exact le_antisymm hle' hge2
  have hfw12_w3 : f w₁ w₃ = (1 + α - β) / α ∧ f w₂ w₃ = (1 + β - α) / β := by
    obtain ⟨p1, hp1_1, hp1_2⟩ := hcoord_ex 1 ((1 - α) / β)
    obtain ⟨p2, hp2_1, hp2_2⟩ := hcoord_ex ((1 - β) / α) 1
    have hp1_P : p1 ∈ P := hhex_P p1 (by rw [hp1_1]; norm_num)
      (by rw [hp1_2, abs_le]; exact ⟨by rw [le_div_iff₀ hβ]; linarith, by rw [div_le_iff₀ hβ]; linarith⟩)
      (by rw [hp1_1, hp1_2, mul_one, mul_div_cancel₀ _ hβ.ne']; norm_num)
    have hp2_P : p2 ∈ P := hhex_P p2
      (by rw [hp2_1, abs_le]; exact ⟨by rw [le_div_iff₀ hα]; linarith, by rw [div_le_iff₀ hα]; linarith⟩)
      (by rw [hp2_2]; norm_num)
      (by rw [hp2_1, hp2_2, mul_one, mul_div_cancel₀ _ hα.ne']; norm_num)
    have hp1_f3 : f w₃ p1 = 1 := by
      rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        hp1_1, hp1_2, mul_one, mul_div_cancel₀ _ hβ.ne']; ring
    have hp2_f3 : f w₃ p2 = 1 := by
      rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        hp2_1, hp2_2, mul_one, mul_div_cancel₀ _ hα.ne']; ring
    have h1 : w₃ - p1 ∈ P := by
      simpa [neg_sub] using hsym (p1 - w₃) (((hf_spec w₃ hw₃C).2 p1 hp1_P).2.mp hp1_f3)
    have h2 : w₃ - p2 ∈ P := by
      simpa [neg_sub] using hsym (p2 - w₃) (((hf_spec w₃ hw₃C).2 p2 hp2_P).2.mp hp2_f3)
    have h1_le2 := ((hf_spec w₂ hw₂C).2 (w₃ - p1) h1).1
    have h2_le1 := ((hf_spec w₁ hw₁C).2 (w₃ - p2) h2).1
    rw [map_sub, hp1_2] at h1_le2
    rw [map_sub, hp2_1] at h2_le1
    have hsum3 : α * f w₁ w₃ + β * f w₂ w₃ = 2 := by
      have h := (hf_spec w₃ hw₃C).1
      rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
      exact h
    have hle1 : f w₁ w₃ ≤ (1 + α - β) / α := by
      have : 1 + (1 - β) / α = (1 + α - β) / α := by field_simp [hα.ne']; ring
      linarith
    have hle2 : f w₂ w₃ ≤ (1 + β - α) / β := by
      have : 1 + (1 - α) / β = (1 + β - α) / β := by field_simp [hβ.ne']; ring
      linarith
    have hmul1 : α * f w₁ w₃ ≤ 1 + α - β := by linarith [(le_div_iff₀ hα).mp hle1]
    have hmul2 : β * f w₂ w₃ ≤ 1 + β - α := by linarith [(le_div_iff₀ hβ).mp hle2]
    have heq1 : α * f w₁ w₃ = 1 + α - β := by linarith
    have heq2 : β * f w₂ w₃ = 1 + β - α := by linarith
    exact ⟨eq_div_of_mul_eq hα.ne' (by linarith), eq_div_of_mul_eq hβ.ne' (by linarith)⟩
  have hdet_pos : 0 < α * β - ((α + β - 1) / 2) ^ 2 := by
    have hident : 4 * (α * β - ((α + β - 1) / 2) ^ 2) =
        2 * (α + β - 1) + (1 + α - β) * (1 + β - α) := by ring
    nlinarith
  obtain ⟨Q, hQ_eq, hQ_sym, hQ_pos⟩ :=
    mk_posdef_from_coords (f w₁) (f w₂) hker12 α ((α + β - 1) / 2) β hα hdet_pos
  refine ⟨Q, hQ_sym, hQ_pos, hQ_of_edge_orth Q fun v hv z hz0 => ?_⟩
  rcases hall' v hv with hv_eq | hv_eq | hv_eq | hv_eq | hv_eq | hv_eq
  · rw [hv_eq] at hz0 ⊢
    rw [hQ_eq, (hf_spec w₁ hw₁C).1, hfw2_w1, hz0]; field_simp [hβ.ne']; ring
  · rw [hv_eq] at hz0 ⊢
    rw [hfn1, LinearMap.neg_apply, neg_eq_zero] at hz0
    rw [hQ_eq, map_neg, map_neg, (hf_spec w₁ hw₁C).1, hfw2_w1, hz0]; field_simp [hβ.ne']; ring
  · rw [hv_eq] at hz0 ⊢
    rw [hQ_eq, (hf_spec w₂ hw₂C).1, hfw1_w2, hz0]; field_simp [hα.ne']; ring
  · rw [hv_eq] at hz0 ⊢
    rw [hfn2, LinearMap.neg_apply, neg_eq_zero] at hz0
    rw [hQ_eq, map_neg, map_neg, (hf_spec w₂ hw₂C).1, hfw1_w2, hz0]; field_simp [hα.ne']; ring
  · rw [hv_eq] at hz0 ⊢
    rw [hf3_lin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hz0
    rw [hQ_eq, hfw12_w3.1, hfw12_w3.2]
    have hz2 : f w₂ z = -(α / β) * f w₁ z :=
      mul_left_cancel₀ hβ.ne' (by
        have h1 : β * (-(α / β) * f w₁ z) = -α * f w₁ z := by field_simp [hβ.ne']
        linarith)
    rw [hz2]; field_simp [hα.ne', hβ.ne']; ring
  · rw [hv_eq] at hz0 ⊢
    rw [hfn3, LinearMap.neg_apply, neg_eq_zero, hf3_lin, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hz0
    rw [hQ_eq, map_neg, map_neg, hfw12_w3.1, hfw12_w3.2]
    have hz2 : f w₂ z = -(α / β) * f w₁ z :=
      mul_left_cancel₀ hβ.ne' (by
        have h1 : β * (-(α / β) * f w₁ z) = -α * f w₁ z := by field_simp [hβ.ne']
        linarith)
    rw [hz2]; field_simp [hα.ne', hβ.ne']; ring

/-- Helper: given a set of edge contacts `C_edge` with at most 3 `±`-pairs, construct a
positive-definite symmetric bilinear form `Q` on `ℝ^2` annihilating `Q v (v - 2 • x)` for every
contact `v ∈ C` and `x ∈ P` with `x - v ∈ P`. -/
private lemma exists_posdef_form_2d
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    (hsym : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
      -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hcov : ∀ x, ∃ u ∈ lattice b, x - u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hfaces : ∀ v ∈ lattice b, v ≠ 0 →
      (∃ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
        z - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∃ f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ, 0 < f v ∧
        ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))), 2 * f z ≤ f v ∧
          (2 * f z = f v ↔ z - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) :
    let V := EuclideanSpace ℝ (Fin 2)
    let P := convexHull ℝ (S : Set V)
    let C := {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P, z - v ∈ P}
    ∃ Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u w, Q u w = Q w u) ∧ (∀ u, u ≠ 0 → 0 < Q u u) ∧
      ∀ v ∈ C, ∀ x ∈ P, x - v ∈ P → Q v (v - (2 : ℝ) • x) = 0 := by
  classical
  let V := EuclideanSpace ℝ (Fin 2)
  let P := convexHull ℝ (S : Set V)
  let C := {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ P, z - v ∈ P}
  let C_edge := {v ∈ C | ∃ z ∈ P, z - v ∈ P ∧ z ≠ (2⁻¹ : ℝ) • v}
  obtain ⟨_, hC_fin, hprop_eq, hmid, hno_even, hparity⟩ := contact_parity_2d S b h0 hsym hfaces
  have hf_ex : ∀ v : V, ∃ f : V →ₗ[ℝ] ℝ, v ∈ C →
      f v = 2 ∧ ∀ z ∈ P, f z ≤ 1 ∧ (f z = 1 ↔ z - v ∈ P) := by
    intro v
    by_cases hv : v ∈ C
    · obtain ⟨f₀, hf₀v, hf₀⟩ := hfaces v hv.1 hv.2.1 hv.2.2
      refine ⟨(2 / f₀ v) • f₀, fun _ => ⟨?_, fun z hz => ?_⟩⟩
      · simp only [LinearMap.smul_apply, smul_eq_mul]; field_simp [hf₀v.ne']
      · have hspec := hf₀ z hz
        simp only [LinearMap.smul_apply, smul_eq_mul]
        refine ⟨by rw [div_mul_eq_mul_div, div_le_one hf₀v]; linarith [hspec.1], ?_⟩
        rw [div_mul_eq_mul_div, div_eq_one_iff_eq hf₀v.ne', hspec.2]
    · exact ⟨0, fun h => (hv h).elim⟩
  choose f hf_spec using hf_ex
  have hneg_C : ∀ {v}, v ∈ C → -v ∈ C := fun {v} hv =>
    ⟨(Submodule.span ℤ (Set.range b)).neg_mem hv.1, neg_ne_zero.mpr hv.2.1,
      -((2⁻¹ : ℝ) • v), hsym _ (hmid v hv).1,
      by rw [show -((2⁻¹ : ℝ) • v) - (-v) = (2⁻¹ : ℝ) • v by module]; exact (hmid v hv).1⟩
  have hneg_edge : ∀ {v}, v ∈ C_edge → -v ∈ C_edge := fun {v} ⟨hv, z, hz, hzv, hzne⟩ =>
    ⟨hneg_C hv, -z, hsym z hz, by rw [show -z - (-v) = -(z - v) by abel]; exact hsym (z - v) hzv,
      fun h => hzne (neg_injective (by rw [← smul_neg]; exact h))⟩
  have hf_ge : ∀ v ∈ C, ∀ z ∈ P, -1 ≤ f v z := fun v hv z hz => by
    have := ((hf_spec v hv).2 (-z) (hsym z hz)).1; rw [map_neg] at this; linarith
  have hint_b : ∀ v ∈ lattice b, ∀ i, ∃ n : ℤ, b.repr v i = n := fun v hv i => by
    have hmem : v ∈ Submodule.span ℤ (Set.range b) := hv
    refine Submodule.span_induction (p := fun w _ => ∃ n : ℤ, b.repr w i = n) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, rfl⟩
      by_cases hij : j = i
      · subst hij; exact ⟨1, by simp⟩
      · exact ⟨0, by rw [b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij)]; simp⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨n₁, h1⟩ ⟨n₂, h2⟩; exact ⟨n₁ + n₂, by rw [map_add, Finsupp.add_apply, h1, h2]; push_cast; rfl⟩
    · rintro a x _ ⟨n, hn⟩
      refine ⟨a * n, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, Finsupp.smul_apply, smul_eq_mul, hn]
      push_cast; rfl
  let par : V → (Fin 2 → Bool) := fun v i => (Int.floor (b.repr v i) % 2 == 1)
  have hpar_eq : ∀ v₁ ∈ lattice b, ∀ v₂ ∈ lattice b,
      par v₁ = par v₂ → ∃ u ∈ lattice b, v₁ + v₂ = (2 : ℤ) • u := by
    intro v₁ hv₁ v₂ hv₂ hp
    choose n₁ hn₁ using hint_b v₁ hv₁
    choose n₂ hn₂ using hint_b v₂ hv₂
    have heven : ∀ i, ∃ m : ℤ, n₁ i + n₂ i = 2 * m := fun i => by
      have hpi := congrFun hp i
      dsimp only [par] at hpi
      rw [hn₁ i, hn₂ i, Int.floor_intCast, Int.floor_intCast] at hpi
      have hmod : n₁ i % 2 = n₂ i % 2 := by
        rcases Int.emod_two_eq_zero_or_one (n₁ i) with h1 | h1 <;>
        rcases Int.emod_two_eq_zero_or_one (n₂ i) with h2 | h2
        · rw [h1, h2]
        · rw [h1, h2] at hpi; norm_num at hpi
        · rw [h1, h2] at hpi; norm_num at hpi
        · rw [h1, h2]
      exact ⟨(n₁ i + n₂ i) / 2, by omega⟩
    choose m hm using heven
    let u : V := ∑ i : Fin 2, (m i : ℤ) • b i
    have huL : u ∈ lattice b := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨u, huL, ?_⟩
    apply b.repr.injective
    ext i
    rw [map_add, Finsupp.add_apply, hn₁ i, hn₂ i, ← Int.cast_smul_eq_zsmul ℝ, map_smul, Finsupp.smul_apply,
      smul_eq_mul]
    have hu_i : b.repr u i = (m i : ℝ) := by
      dsimp only [u]; rw [map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single i]
      · rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
          Finsupp.single_eq_same, mul_one]
      · intro j _ hji; rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, Finsupp.smul_apply, smul_eq_mul,
          b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji), mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hu_i]
    have hmi := hm i
    exact_mod_cast hmi
  have hpar_ne_zero : ∀ v ∈ C, par v ≠ fun _ => false := fun v hv hp => by
    obtain ⟨u, huL, hu_eq⟩ := hpar_eq v hv.1 0 (Submodule.zero_mem _) (by
      rw [hp]; ext i; simp [par])
    rw [add_zero] at hu_eq
    exact hno_even v hv ⟨u, huL, hu_eq⟩
  have hpar_cases : ∀ v ∈ C_edge, par v = ![true, false] ∨ par v = ![false, true] ∨ par v = ![true, true] := by
    intro v hv
    have hne := hpar_ne_zero v hv.1
    cases h0' : par v 0 <;> cases h1' : par v 1
    · exfalso; apply hne; ext i; fin_cases i <;> assumption
    · right; left; ext i; fin_cases i <;> simp [h0', h1']
    · left; ext i; fin_cases i <;> simp [h0', h1']
    · right; right; ext i; fin_cases i <;> simp [h0', h1']
  have huniq_par : ∀ v₁ ∈ C_edge, ∀ v₂ ∈ C_edge, par v₁ = par v₂ → v₁ = v₂ ∨ v₁ = -v₂ := by
    intro v₁ hv₁ v₂ hv₂ hp
    by_contra hneither; push Not at hneither
    exact hparity v₁ hv₁ v₂ hv₂ hneither.1 hneither.2 (hpar_eq v₁ hv₁.1.1 v₂ hv₂.1.1 hp)
  have hQ_of_edge_orth : ∀ (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
      (∀ v ∈ C_edge, ∀ z, f v z = 0 → Q v z = 0) →
      ∀ v ∈ C, ∀ x ∈ P, x - v ∈ P → Q v (v - (2 : ℝ) • x) = 0 := by
    intro Q horth v hv x hx hxv
    by_cases hmid_eq : x = (2⁻¹ : ℝ) • v
    · rw [hmid_eq, show v - (2 : ℝ) • ((2⁻¹ : ℝ) • v) = 0 by module, map_zero]
    · have hve : v ∈ C_edge := ⟨hv, x, hx, hxv, hmid_eq⟩
      refine horth v hve (v - (2 : ℝ) • x) ?_
      rw [map_sub, map_smul, smul_eq_mul, (hf_spec v hv).1, ((hf_spec v hv).2 x hx).2.mpr hxv]
      ring
  have hf_neg : ∀ {v : V}, v ∈ C_edge → f (-v) = -f v := by
    rintro v ⟨hvC, z₁, hz₁, hz₁v, hz₁ne⟩
    have hnvC : -v ∈ C := hneg_C hvC
    set w := z₁ - (2⁻¹ : ℝ) • v
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hz₁ne
    have hfv_w : f v w = 0 := by
      dsimp only [w]; rw [map_sub, map_smul, smul_eq_mul, ((hf_spec v hvC).2 z₁ hz₁).2.mpr hz₁v,
        (hf_spec v hvC).1]; ring
    have hfnv_w : f (-v) w = 0 := by
      have hnz1_P : -z₁ ∈ P := hsym z₁ hz₁
      have hnz1_vP : -z₁ - (-v) ∈ P := by
        rw [show -z₁ - (-v) = -(z₁ - v) by abel]; exact hsym (z₁ - v) hz₁v
      have h1 : f (-v) (-z₁) = 1 := ((hf_spec (-v) hnvC).2 (-z₁) hnz1_P).2.mpr hnz1_vP
      have h2 : f (-v) (-(2⁻¹ : ℝ) • v) = 1 := by
        have hmid_nv := hmid (-v) hnvC
        rw [smul_neg] at hmid_nv
        have h' := ((hf_spec (-v) hnvC).2 _ hmid_nv.1).2.mpr hmid_nv.2
        simpa [neg_smul] using h'
      have hw_eq : -w = -z₁ - (-(2⁻¹ : ℝ) • v) := by dsimp only [w]; module
      have h3 : f (-v) (-w) = 0 := by rw [hw_eq, map_sub, h1, h2, sub_self]
      rw [map_neg, neg_eq_zero] at h3; exact h3
    have hfnv_v : f (-v) v = -2 := by
      have h := (hf_spec (-v) hnvC).1
      rw [map_neg] at h; linarith
    have hspan_vw : ∀ x : V, ∃ s t : ℝ, x = s • v + t • w := fun x => by
      have hker_dim : Module.finrank ℝ (LinearMap.ker (f v)) ≤ 1 := by
        have hr := LinearMap.finrank_range_add_finrank_ker (f v)
        have hfinV : Module.finrank ℝ V = 2 := finrank_euclideanSpace_fin
        have htop : LinearMap.range (f v) = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro r; exact ⟨(r / 2) • v, by rw [map_smul, (hf_spec v hvC).1, smul_eq_mul]; ring⟩
        rw [htop, finrank_top, Module.finrank_self] at hr; omega
      have heq_sub : Submodule.span ℝ ({w} : Set V) = LinearMap.ker (f v) :=
        Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by rintro _ rfl; exact hfv_w))
          (by rw [finrank_span_singleton hw_ne]; exact hker_dim)
      have hker_x : x - (f v x / 2) • v ∈ LinearMap.ker (f v) := by
        change f v (x - (f v x / 2) • v) = 0
        rw [map_sub, map_smul, (hf_spec v hvC).1, smul_eq_mul]; ring
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (heq_sub.symm ▸ hker_x)
      exact ⟨f v x / 2, t, by rw [ht]; abel⟩
    apply LinearMap.ext; intro x
    obtain ⟨s, t, rfl⟩ := hspan_vw x
    simp only [map_add, map_smul, LinearMap.neg_apply, smul_eq_mul, hfnv_v, hfnv_w,
      (hf_spec v hvC).1, hfv_w]
    ring
  have hker_indep : ∀ {v₁ v₂ : V}, v₁ ∈ C_edge → v₂ ∈ C_edge → v₁ ≠ v₂ → v₁ ≠ -v₂ →
      ∀ z : V, f v₁ z = 0 → f v₂ z = 0 → z = 0 := by
    intro v₁ v₂ hv₁ hv₂ hne1 hne2 z h1 h2
    by_contra hz0
    have hf1_ne : f v₁ ≠ 0 := fun h0' => by have := (hf_spec v₁ hv₁.1).1; rw [h0'] at this; norm_num at this
    obtain ⟨y, hy⟩ : ∃ y : V, f v₁ y ≠ 0 := by
      by_contra hall; push Not at hall; exact hf1_ne (LinearMap.ext hall)
    have hprop : ∃ t : ℝ, f v₂ = t • f v₁ := by
      refine ⟨f v₂ y / f v₁ y, LinearMap.ext fun x => ?_⟩
      have hker_dim : Module.finrank ℝ (LinearMap.ker (f v₁)) ≤ 1 := by
        have hr := LinearMap.finrank_range_add_finrank_ker (f v₁)
        have hfinV : Module.finrank ℝ V = 2 := finrank_euclideanSpace_fin
        have htop : LinearMap.range (f v₁) = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro r; exact ⟨(r / f v₁ y) • y, by rw [map_smul, smul_eq_mul]; field_simp [hy]⟩
        rw [htop, finrank_top, Module.finrank_self] at hr; omega
      have heq_sub : Submodule.span ℝ ({z} : Set V) = LinearMap.ker (f v₁) :=
        Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by rintro _ rfl; exact h1))
          (by rw [finrank_span_singleton hz0]; exact hker_dim)
      have hx_ker : x - (f v₁ x / f v₁ y) • y ∈ LinearMap.ker (f v₁) := by
        change f v₁ (x - (f v₁ x / f v₁ y) • y) = 0
        rw [map_sub, map_smul, smul_eq_mul]; field_simp [hy]; ring
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (heq_sub.symm ▸ hx_ker)
      have hx_eq : x = (f v₁ x / f v₁ y) • y + s • z := by rw [hs]; abel
      conv_lhs => rw [hx_eq]
      rw [map_add, map_smul, map_smul, h2, smul_zero, add_zero, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h1' : ∀ x ∈ P, 2 * f v₁ x ≤ f v₁ v₁ ∧ (2 * f v₁ x = f v₁ v₁ ↔ x - v₁ ∈ P) := fun x hx => by
      rw [(hf_spec v₁ hv₁.1).1]; constructor
      · linarith [((hf_spec v₁ hv₁.1).2 x hx).1]
      · rw [← ((hf_spec v₁ hv₁.1).2 x hx).2]; constructor <;> intro h <;> linarith
    have h2' : ∀ x ∈ P, 2 * f v₂ x ≤ f v₂ v₂ ∧ (2 * f v₂ x = f v₂ v₂ ↔ x - v₂ ∈ P) := fun x hx => by
      rw [(hf_spec v₂ hv₂.1).1]; constructor
      · linarith [((hf_spec v₂ hv₂.1).2 x hx).1]
      · rw [← ((hf_spec v₂ hv₂.1).2 x hx).2]; constructor <;> intro h <;> linarith
    rcases hprop_eq v₁ hv₁.1 (f v₁) (by rw [(hf_spec v₁ hv₁.1).1]; norm_num) h1'
        v₂ hv₂.1 (f v₂) (by rw [(hf_spec v₂ hv₂.1).1]; norm_num) h2' hprop with rfl | rfl
    · exact hne1 rfl
    · exact hne2 (neg_neg _).symm
  have hmemP_edge : ∀ z : V, (∀ v ∈ C_edge, f v z ≤ 1) → z ∈ P := fun z hz => by
    refine mem_P_of_edge_halfspaces_2d S b h0 hcov f
      (fun v hv => by rw [(hf_spec v hv).1]; norm_num)
      (fun v hv x hx => by
        rw [(hf_spec v hv).1]
        exact ⟨by linarith [((hf_spec v hv).2 x hx).1], by rw [← ((hf_spec v hv).2 x hx).2]; constructor <;> intro h <;> linarith⟩)
      hC_fin z (fun v hv => by rw [(hf_spec v hv.1).1]; linarith [hz v hv])
  have hpar_neg : ∀ v ∈ lattice b, par (-v) = par v := fun v hv => by
    ext i
    obtain ⟨n, hn⟩ := hint_b v hv i
    dsimp only [par]
    rw [map_neg, Finsupp.neg_apply, hn, show -(n : ℝ) = ((-n : ℤ) : ℝ) by push_cast; rfl,
      Int.floor_intCast, Int.floor_intCast]
    have hmod : (-n) % 2 = n % 2 := by omega
    rw [hmod]
  have hne_par : ∀ {u v : V}, v ∈ lattice b → par u ≠ par v → u ≠ v ∧ u ≠ -v := fun {u v} hvL hne =>
    ⟨fun h => hne (h ▸ rfl), fun h => hne (by rw [h, hpar_neg v hvL])⟩
  have hcase_zero : (∀ v, v ∉ C_edge) →
      ∃ Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u w, Q u w = Q w u) ∧ (∀ u, u ≠ 0 → 0 < Q u u) ∧
        ∀ v ∈ C, ∀ x ∈ P, x - v ∈ P → Q v (v - (2 : ℝ) • x) = 0 := fun hnone => by
    refine ⟨innerₗ V, fun u w => real_inner_comm w u,
      fun u hu => by change 0 < ⟪u, u⟫; rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hu) 2,
      hQ_of_edge_orth (innerₗ V) fun v hv => (hnone v hv).elim⟩
  let pA : Fin 2 → Bool := ![true, false]
  let pB : Fin 2 → Bool := ![false, true]
  let pC : Fin 2 → Bool := ![true, true]
  have hA_ne_B : pA ≠ pB := fun h => by have := congrFun h 0; simp [pA, pB] at this
  have hA_ne_C : pA ≠ pC := fun h => by have := congrFun h 1; simp [pA, pC] at this
  have hB_ne_C : pB ≠ pC := fun h => by have := congrFun h 0; simp [pB, pC] at this
  by_cases hA : ∃ v ∈ C_edge, par v = pA
  · obtain ⟨vA, hvA, hpA⟩ := hA
    by_cases hB : ∃ v ∈ C_edge, par v = pB
    · obtain ⟨vB, hvB, hpB⟩ := hB
      by_cases hC' : ∃ v ∈ C_edge, par v = pC
      · obtain ⟨vC, hvC, hpC⟩ := hC'
        have hAB := hne_par hvB.1.1 (by rw [hpA, hpB]; exact hA_ne_B)
        have hAC := hne_par hvC.1.1 (by rw [hpA, hpC]; exact hA_ne_C)
        have hBC := hne_par hvC.1.1 (by rw [hpB, hpC]; exact hB_ne_C)
        exact posdef_three_pairs_2d P C C_edge hsym hmid hneg_edge (fun h => h) f hf_spec hf_ge hf_neg hker_indep
          hmemP_edge hQ_of_edge_orth vA vB vC hvA hvB hvC hAB.1 hAB.2 hAC.1 hAC.2 hBC.1 hBC.2 fun v hv => by
          rcases hpar_cases v hv with h | h | h
          · rcases huniq_par v hv vA hvA (h.trans hpA.symm) with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rcases huniq_par v hv vB hvB (h.trans hpB.symm) with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · rcases huniq_par v hv vC hvC (h.trans hpC.symm) with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · have hAB := hne_par hvB.1.1 (by rw [hpA, hpB]; exact hA_ne_B)
        exact posdef_two_pairs_2d P C C_edge hsym f hf_spec hf_ge hf_neg hker_indep hmemP_edge hQ_of_edge_orth
          vA vB hvA hvB hvA.1 hvB.1 hAB.1 hAB.2 fun v hv => by
          rcases hpar_cases v hv with h | h | h
          · rcases huniq_par v hv vA hvA (h.trans hpA.symm) with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rcases huniq_par v hv vB hvB (h.trans hpB.symm) with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · exact (hC' ⟨v, hv, h⟩).elim
    · by_cases hC' : ∃ v ∈ C_edge, par v = pC
      · obtain ⟨vC, hvC, hpC⟩ := hC'
        have hAC := hne_par hvC.1.1 (by rw [hpA, hpC]; exact hA_ne_C)
        exact posdef_two_pairs_2d P C C_edge hsym f hf_spec hf_ge hf_neg hker_indep hmemP_edge hQ_of_edge_orth
          vA vC hvA hvC hvA.1 hvC.1 hAC.1 hAC.2 fun v hv => by
          rcases hpar_cases v hv with h | h | h
          · rcases huniq_par v hv vA hvA (h.trans hpA.symm) with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exact (hB ⟨v, hv, h⟩).elim
          · rcases huniq_par v hv vC hvC (h.trans hpC.symm) with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
      · exact posdef_one_pair_2d P C C_edge f hf_spec hf_neg hQ_of_edge_orth vA hvA hvA fun v hv => by
          rcases hpar_cases v hv with h | h | h
          · exact huniq_par v hv vA hvA (h.trans hpA.symm)
          · exact (hB ⟨v, hv, h⟩).elim
          · exact (hC' ⟨v, hv, h⟩).elim
  · by_cases hB : ∃ v ∈ C_edge, par v = pB
    · obtain ⟨vB, hvB, hpB⟩ := hB
      by_cases hC' : ∃ v ∈ C_edge, par v = pC
      · obtain ⟨vC, hvC, hpC⟩ := hC'
        have hBC := hne_par hvC.1.1 (by rw [hpB, hpC]; exact hB_ne_C)
        exact posdef_two_pairs_2d P C C_edge hsym f hf_spec hf_ge hf_neg hker_indep hmemP_edge hQ_of_edge_orth
          vB vC hvB hvC hvB.1 hvC.1 hBC.1 hBC.2 fun v hv => by
          rcases hpar_cases v hv with h | h | h
          · exact (hA ⟨v, hv, h⟩).elim
          · rcases huniq_par v hv vB hvB (h.trans hpB.symm) with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rcases huniq_par v hv vC hvC (h.trans hpC.symm) with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
      · exact posdef_one_pair_2d P C C_edge f hf_spec hf_neg hQ_of_edge_orth vB hvB hvB fun v hv => by
          rcases hpar_cases v hv with h | h | h
          · exact (hA ⟨v, hv, h⟩).elim
          · exact huniq_par v hv vB hvB (h.trans hpB.symm)
          · exact (hC' ⟨v, hv, h⟩).elim
    · by_cases hC' : ∃ v ∈ C_edge, par v = pC
      · obtain ⟨vC, hvC, hpC⟩ := hC'
        exact posdef_one_pair_2d P C C_edge f hf_spec hf_neg hQ_of_edge_orth vC hvC hvC fun v hv => by
          rcases hpar_cases v hv with h | h | h
          · exact (hA ⟨v, hv, h⟩).elim
          · exact (hB ⟨v, hv, h⟩).elim
          · exact huniq_par v hv vC hvC (h.trans hpC.symm)
      · exact hcase_zero fun v hv => by
          rcases hpar_cases v hv with h | h | h
          · exact hA ⟨v, hv, h⟩
          · exact hB ⟨v, hv, h⟩
          · exact hC' ⟨v, hv, h⟩

end

/-- Main reduction theorem: `H1` (`d = 4`, Delone 1929) and `H2` (even `d ≥ 6`) imply the full
even-dimensional mixed-product separation criterion (`wp-in-parallelohedron.R2.H1.R1.H2`), with
origin centering and `d = 2` proved unconditionally. -/
theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R2_H1_R1.H2 := by
  intro h₁ h₂ d heven hpos
  dsimp only
  intro S b c hP hc hsym hcov hfaces I hIC hIcard
  obtain ⟨hP0, h0_int, hP0_sym, hP0_cov, hP0_faces, hC_eq, hQ_eq⟩ :=
    shift_to_origin S b c hP hc hsym hcov hfaces
  rw [hQ_eq]
  have hIC0 : (I : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {v ∈ lattice b | v ≠ 0 ∧ ∃ z ∈ convexHull ℝ ((by classical exact S.image (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)) : Finset _) : Set _),
        z - v ∈ convexHull ℝ ((by classical exact S.image (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)) : Finset _) : Set _)} := by
    rw [← hC_eq]; exact hIC
  by_cases hd2 : d = 2
  · subst hd2
    let S₀ : Finset (EuclideanSpace ℝ (Fin 2)) :=
      by classical exact S.image (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-c))
    obtain ⟨Q, hQ_sym, hQ_pos, hQ_zero⟩ :=
      exists_posdef_form_2d S₀ b h0_int hP0_sym hP0_cov hP0_faces
    exact disjoint_of_posdef_form_2d S₀ _ (fun v hv => hv.2.1) I hIC0 Q hQ_sym hQ_pos
      fun v hv x hxS hxv => hQ_zero v hv x (subset_convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin 2))) (Finset.mem_coe.mpr hxS)) hxv
  · by_cases hd4 : d = 4
    · subst hd4
      exact h₁ _ b hP0 h0_int hP0_sym hP0_cov hP0_faces I hIC0 hIcard
    · have hd6 : 6 ≤ d := by omega
      exact h₂ d heven hd6 _ b hP0 h0_int hP0_sym hP0_cov hP0_faces I hIC0 hIcard

end OMA.R_wp_in_parallelohedron_R2_H1_R1_H2_R1
