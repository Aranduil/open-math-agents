import OMAStatements.S_mo_198298

/-!
A counterexample can be retracted to the finitely many free generators used by its candidate.
In the commutative group algebra of the abelianization, any unit-ideal certificate makes the
candidate a unit. Lifting that unit permits normalization to abelianized image exactly `1`.
-/

namespace OMA.R_mo_198298_R2

private theorem word_uses_finitely_many_letters {α : Type} (g : FreeGroup α) :
    ∃ s : Finset α, ∀ f : FreeGroup α →* FreeGroup α,
      (∀ a ∈ s, f (FreeGroup.of a) = FreeGroup.of a) → f g = g := by
  classical
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨∅, fun f _ => map_one f⟩
  | of a => exact ⟨{a}, fun f hf => hf a (Finset.mem_singleton_self a)⟩
  | inv_of a ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, fun f hf => by rw [map_inv, hs f hf]⟩
  | mul g h hg hh =>
    obtain ⟨s, hs⟩ := hg
    obtain ⟨t, ht⟩ := hh
    refine ⟨s ∪ t, fun f hf => ?_⟩
    rw [map_mul, hs f (fun a ha => hf a (Finset.mem_union_left _ ha)),
      ht f (fun a ha => hf a (Finset.mem_union_right _ ha))]

private theorem candidate_uses_finitely_many_letters {k α : Type} [Field k]
    (x : MonoidAlgebra k (FreeGroup α)) :
    ∃ s : Finset α, ∀ f : FreeGroup α →* FreeGroup α,
      (∀ a ∈ s, f (FreeGroup.of a) = FreeGroup.of a) →
      MonoidAlgebra.mapDomainRingHom k f x = x := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨s, hs⟩ := word_uses_finitely_many_letters g
    refine ⟨s, fun f hf => ?_⟩
    change MonoidAlgebra.mapDomain f (MonoidAlgebra.single g 1) = MonoidAlgebra.single g 1
    rw [MonoidAlgebra.mapDomain_single, hs f hf]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun f hf => ?_⟩
    rw [map_add, hs f (fun a ha => hf a (Finset.mem_union_left _ ha)),
      ht f (fun a ha => hf a (Finset.mem_union_right _ ha))]
  | smul r x hx =>
    obtain ⟨s, hs⟩ := hx
    refine ⟨s, fun f hf => ?_⟩
    change MonoidAlgebra.mapDomainAlgHom k k f (r • x) = r • x
    rw [map_smul]
    congr 1
    exact hs f hf

private theorem certificate_gives_unit {R : Type*} [CommRing R] {t : R}
    {n : ℕ} (y z : Fin n → R) (h : ∑ i, y i * t * z i = 1) : IsUnit t := by
  refine isUnit_iff_exists_inv.mpr ⟨∑ i, y i * z i, ?_⟩
  rw [Finset.mul_sum, ← h]
  exact Finset.sum_congr rfl fun i _ => by ac_rfl

/-- Units of the abelianized group algebra lift to units of the free group algebra.
The usual Laurent-polynomial unit classification gives a route to this hypothesis. -/
def H1 : Prop :=
  ∀ (k α : Type) [Field k] [Finite α]
    (t : MonoidAlgebra k (Abelianization (FreeGroup α))), IsUnit t →
    ∃ u : (MonoidAlgebra k (FreeGroup α))ˣ,
      MonoidAlgebra.mapDomainRingHom k Abelianization.of (u : MonoidAlgebra k (FreeGroup α)) = t

/-- The finite-rank conjecture for candidates with abelianized image `1`. -/
def H2 : Prop :=
  ∀ (k α : Type) [Field k] [Finite α]
    (x : MonoidAlgebra k (FreeGroup α)),
    MonoidAlgebra.mapDomainRingHom k Abelianization.of x = 1 → ¬ IsUnit x →
    ∀ (n : ℕ) (y z : Fin n → MonoidAlgebra k (FreeGroup α)), ∑ i, y i * x * z i ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_198298.main := by
  intro liftUnit normalized k _ α x hx n y z hcert
  classical
  obtain ⟨s, hs⟩ := candidate_uses_finitely_many_letters x
  let ι : FreeGroup s →* FreeGroup α := FreeGroup.map Subtype.val
  let ρ : FreeGroup α →* FreeGroup s :=
    FreeGroup.lift fun a => if h : a ∈ s then FreeGroup.of ⟨a, h⟩ else 1
  let I := MonoidAlgebra.mapDomainRingHom k ι
  let P := MonoidAlgebra.mapDomainRingHom k ρ
  have hfix : I (P x) = x := by
    change ((MonoidAlgebra.mapDomainRingHom k ι).comp
      (MonoidAlgebra.mapDomainRingHom k ρ)) x = x
    rw [← MonoidAlgebra.mapDomainRingHom_comp]
    apply hs
    intro a ha
    simp [ι, ρ, ha]
  have hnon : ¬ IsUnit (P x) := fun h => hx (hfix ▸ h.map I)
  have hsmall : ∑ i, P (y i) * P x * P (z i) = 1 := by
    simpa only [map_sum, map_mul, map_one] using congrArg P hcert
  let A := MonoidAlgebra.mapDomainRingHom k (@Abelianization.of (FreeGroup s) _)
  have hcomm : ∑ i, A (P (y i)) * A (P x) * A (P (z i)) = 1 := by
    simpa only [map_sum, map_mul, map_one] using congrArg A hsmall
  obtain ⟨u, hu⟩ := liftUnit k s (A (P x)) (certificate_gives_unit _ _ hcomm)
  change A (u : MonoidAlgebra k (FreeGroup s)) = A (P x) at hu
  let w := P x * (↑u⁻¹ : MonoidAlgebra k (FreeGroup s))
  have hw : A w = 1 := by
    change A (P x * (↑u⁻¹ : MonoidAlgebra k (FreeGroup s))) = 1
    rw [map_mul, ← hu, ← map_mul, u.mul_inv, map_one]
  have hwu : w * (u : MonoidAlgebra k (FreeGroup s)) = P x := by
    simp [w, mul_assoc]
  have hnw : ¬ IsUnit w := fun h => hnon (hwu ▸ h.mul u.isUnit)
  apply normalized k s w hw hnw n (fun i => P (y i)) (fun i => u * P (z i))
  calc
    ∑ i, P (y i) * w * (u * P (z i)) = ∑ i, P (y i) * P x * P (z i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc (P (y i) * w), mul_assoc (P (y i)) w, hwu]
    _ = 1 := hsmall

end OMA.R_mo_198298_R2
