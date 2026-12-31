import OMAStatements.S_e_topp64_polycube_unfold

-- Reduction e-topp64-polycube-unfold.R1 of Edge-unfolding genus-0 polycubes along cube edges
-- Credit: @thatoneguy006
-- Original statement by @nlhoahiep, https://topp.openproblem.net/p64
-- Thanks to @Allknowingroger for net experiments and @perturbedmuffin for scope notes.

namespace OMA.R_e_topp64_polycube_unfold_R1

open OMA.S_e_topp64_polycube_unfold

/-- Normalize one rigid square in the plane. The two output coordinates read distinct
tangent coordinates, possibly reversing either of them. -/
def H1 : Prop :=
  ∀ (c : ((Fin 3 → ℤ) × Fin 3 × Bool)) (f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 2))),
    (∀ x ∈ cell c.1 c.2.1 c.2.2, ∀ y ∈ cell c.1 c.2.1 c.2.2,
      dist (f x) (f y) = dist x y) →
    ∃ F : (EuclideanSpace ℝ (Fin 2)) ≃ᵢ (EuclideanSpace ℝ (Fin 2)),
    ∃ (z : Fin 2 → ℤ) (a : Fin 2 → Fin 3) (s : Fin 2 → ℤ),
      (Function.Injective a ∧ ∀ k, a k ≠ c.2.1 ∧ (s k = 1 ∨ s k = -1)) ∧
      ∀ x ∈ cell c.1 c.2.1 c.2.2, ∀ k : Fin 2,
        2 * F (f x) k = 2 * (z k : ℝ) +
          (s k : ℝ) * (2 * (x (a k) - (c.1 (a k) : ℝ)) - 1)

/-- Propagation across just one full unit hinge. Both choices of side are allowed. -/
def H2 : Prop :=
  ∀ (c d : ((Fin 3 → ℤ) × Fin 3 × Bool)) (e : (Fin 3 → ℤ) × Fin 3),
    seg e.1 e.2 ⊆ cell c.1 c.2.1 c.2.2 →
    seg e.1 e.2 ⊆ cell d.1 d.2.1 d.2.2 →
    ∀ (f g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 2))),
    (∀ x ∈ cell d.1 d.2.1 d.2.2, ∀ y ∈ cell d.1 d.2.1 d.2.2,
      dist (g x) (g y) = dist x y) →
    (∀ x ∈ seg e.1 e.2, f x = g x) →
    (∃ (z : Fin 2 → ℤ) (a : Fin 2 → Fin 3) (s : Fin 2 → ℤ),
      (Function.Injective a ∧ ∀ k, a k ≠ c.2.1 ∧ (s k = 1 ∨ s k = -1)) ∧
      ∀ x ∈ cell c.1 c.2.1 c.2.2, ∀ k : Fin 2,
        2 * f x k = 2 * (z k : ℝ) +
          (s k : ℝ) * (2 * (x (a k) - (c.1 (a k) : ℝ)) - 1)) →
    ∃ (z : Fin 2 → ℤ) (a : Fin 2 → Fin 3) (s : Fin 2 → ℤ),
      (Function.Injective a ∧ ∀ k, a k ≠ d.2.1 ∧ (s k = 1 ∨ s k = -1)) ∧
      ∀ x ∈ cell d.1 d.2.1 d.2.2, ∀ k : Fin 2,
        2 * g x k = 2 * (z k : ℝ) +
          (s k : ℝ) * (2 * (x (a k) - (d.1 (a k) : ℝ)) - 1)

/-- Exhibit a genus-zero polycube on which every connected choice of hinges forces
a collision. Only the incidences of the original solid enter the layout constraints.
There are eight signed frames per cell. For fixed frames, the integer endpoint
equations determine all centers along paths from the anchor. -/
def H3 : Prop :=
  ∃ P : Finset (Fin 3 → ℤ), IsGenusZeroPolycube P ∧
    ∃ r, IsSurfaceCell P r ∧
    ∀ E : Set ((Fin 3 → ℤ) × Fin 3),
    (∀ c, IsSurfaceCell P c →
      Relation.ReflTransGen
        (fun b d => IsSurfaceCell P b ∧ IsSurfaceCell P d ∧ ∃ e, e ∉ E ∧
          seg e.1 e.2 ⊆ cell b.1 b.2.1 b.2.2 ∧ seg e.1 e.2 ⊆ cell d.1 d.2.1 d.2.2) r c) →
    ∀ (z : ((Fin 3 → ℤ) × Fin 3 × Bool) → Fin 2 → ℤ)
      (a : ((Fin 3 → ℤ) × Fin 3 × Bool) → Fin 2 → Fin 3)
      (s : ((Fin 3 → ℤ) × Fin 3 × Bool) → Fin 2 → ℤ),
    z r = 0 →
    (∀ c, IsSurfaceCell P c →
      Function.Injective (a c) ∧ ∀ k, a c k ≠ c.2.1 ∧ (s c k = 1 ∨ s c k = -1)) →
    (∀ c d, IsSurfaceCell P c → IsSurfaceCell P d → c ≠ d → ∀ e, e ∉ E →
      seg e.1 e.2 ⊆ cell c.1 c.2.1 c.2.2 → seg e.1 e.2 ⊆ cell d.1 d.2.1 d.2.2 →
      ∀ u : Fin 3 → ℤ, (u e.2 = e.1 e.2 ∨ u e.2 = e.1 e.2 + 1) →
      (∀ j, j ≠ e.2 → u j = e.1 j) → ∀ k : Fin 2,
        2 * z c k + s c k * (2 * (u (a c k) - c.1 (a c k)) - 1) =
        2 * z d k + s d k * (2 * (u (a d k) - d.1 (a d k)) - 1)) →
    ∃ c d, IsSurfaceCell P c ∧ IsSurfaceCell P d ∧ c ≠ d ∧ z c = z d

lemma center_exists (c : ((Fin 3 → ℤ) × Fin 3 × Bool)) :
    ∃ x : (EuclideanSpace ℝ (Fin 3)), x ∈ cell c.1 c.2.1 c.2.2 ∧
      x ∈ cellInterior c.1 c.2.1 c.2.2 ∧ ∀ j, j ≠ c.2.1 → x j = (c.1 j : ℝ) + 1 / 2 := by
  let x : (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 (fun j : Fin 3 =>
    (c.1 j : ℝ) + (if j = c.2.1 then (if c.2.2 then 1 else 0) else 1 / 2))
  have normal : x c.2.1 = (c.1 c.2.1 : ℝ) + (if c.2.2 then 1 else 0) := by
    simp [x]
  have tangent (j : Fin 3) (h : j ≠ c.2.1) : x j = (c.1 j : ℝ) + 1 / 2 := by
    simp [x, h]
  refine ⟨x, ⟨?_, normal⟩, ⟨normal, ?_⟩, tangent⟩
  · intro j
    by_cases hj : j = c.2.1
    · subst j
      rw [normal]
      split <;> constructor <;> linarith
    · rw [tangent j hj]
      constructor <;> linarith
  · intro j hj
    rw [tangent j hj]
    constructor <;> linarith

lemma endpoint_mem (e : (Fin 3 → ℤ) × Fin 3) (u : Fin 3 → ℤ)
    (hu : u e.2 = e.1 e.2 ∨ u e.2 = e.1 e.2 + 1)
    (hv : ∀ j, j ≠ e.2 → u j = e.1 j) :
    (WithLp.toLp 2 (fun j => (u j : ℝ)) : (EuclideanSpace ℝ (Fin 3))) ∈ seg e.1 e.2 := by
  change (e.1 e.2 : ℝ) ≤ (u e.2 : ℝ) ∧ (u e.2 : ℝ) ≤ (e.1 e.2 : ℝ) + 1 ∧
    ∀ j, j ≠ e.2 → (u j : ℝ) = (e.1 j : ℝ)
  have hl : e.1 e.2 ≤ u e.2 := by omega
  have hr : u e.2 ≤ e.1 e.2 + 1 := by omega
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hr, fun j hj => by rw [hv j hj]⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_topp64_polycube_unfold.main := by
  intro normalize step
  rintro ⟨P, genus, r, hr, obstruction⟩
  refine ⟨P, genus, ?_⟩
  rintro ⟨E, g, iso, hinge, connected, disjoint⟩
  obtain ⟨F, base⟩ := normalize r (g r) (iso r hr)
  let f := fun (c : ((Fin 3 → ℤ) × Fin 3 × Bool)) (x : (EuclideanSpace ℝ (Fin 3))) => F (g c x)
  have frames : ∀ c, IsSurfaceCell P c →
      ∃ (z : Fin 2 → ℤ) (a : Fin 2 → Fin 3) (s : Fin 2 → ℤ),
        (Function.Injective a ∧ ∀ k, a k ≠ c.2.1 ∧ (s k = 1 ∨ s k = -1)) ∧
        ∀ x ∈ cell c.1 c.2.1 c.2.2, ∀ k : Fin 2,
          2 * f c x k = 2 * (z k : ℝ) +
            (s k : ℝ) * (2 * (x (a k) - (c.1 (a k) : ℝ)) - 1) := by
    intro c hc
    have path := connected r c hr hc
    clear hc
    induction path with
    | refl => exact base
    | @tail b d _ edge ih =>
      obtain ⟨hb, hd, e, uncut, eb, ed⟩ := edge
      by_cases same : b = d
      · subst d
        exact ih
      refine step b d e eb ed (f b) (f d) ?_ ?_ ih
      · intro x hx y hy
        exact (F.isometry.dist_eq (g d x) (g d y)).trans (iso d hd x hx y hy)
      · intro x hx
        exact congrArg F (hinge b d hb hd same e uncut eb ed x hx)
  choose! z a s valid formulas using frames
  suffices col : ∃ c d, IsSurfaceCell P c ∧ IsSurfaceCell P d ∧ c ≠ d ∧
      z c - z r = z d - z r by
    obtain ⟨c, d, hc, hd, ne, same⟩ := col
    have eqz : z c = z d := sub_left_inj.mp same
    obtain ⟨x, xc, xi, xt⟩ := center_exists c
    obtain ⟨y, yd, yi, yt⟩ := center_exists d
    have eqf : f c x = f d y := by
      ext k
      have l := formulas c hc x xc k
      have h := formulas d hd y yd k
      rw [xt _ ((valid c hc).2 k).1, eqz] at l
      rw [yt _ ((valid d hd).2 k).1] at h
      linarith only [l, h]
    have eg : g c x = g d y := F.injective eqf
    exact Set.disjoint_left.mp (disjoint c d hc hd ne) ⟨x, xi, rfl⟩ ⟨y, yi, eg.symm⟩
  refine obstruction E (fun c hc => connected r c hr hc)
    (fun c => z c - z r) a s (sub_self _) valid ?_
  intro c d hc hd ne e uncut ec ed u hu hv k
  let x : (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 (fun j => (u j : ℝ))
  have he : x ∈ seg e.1 e.2 := endpoint_mem e u hu hv
  have eq : f c x = f d x := congrArg F (hinge c d hc hd ne e uncut ec ed x he)
  have l := formulas c hc x (ec he) k
  have h := formulas d hd x (ed he) k
  have raw := (l.symm.trans (congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => 2 * v k) eq)).trans h
  have x_eq (j : Fin 3) : x j = (u j : ℝ) := rfl
  simp only [x_eq] at raw
  have unshifted :
      2 * z c k + s c k * (2 * (u (a c k) - c.1 (a c k)) - 1) =
      2 * z d k + s d k * (2 * (u (a d k) - d.1 (a d k)) - 1) := by
    exact_mod_cast raw
  simp only [Pi.sub_apply]
  linarith only [unshifted]

end OMA.R_e_topp64_polycube_unfold_R1
