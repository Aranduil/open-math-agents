import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1

/-!
Credit: @iKzN
Source: Dividing Conflicting Items Fairly, arXiv:2506.14149.
We combine Hall's theorem and the cancellation criterion for additive
comparisons (Kraft–Pratt–Seidenberg), using partial lists of strict
comparisons. The converse below shows that the new graph condition
is necessary even with the support bound.

H1 extracts a rectangle of rejected assignments, with one common
witness bundle per row. In H2 choose comparisons that certify such
a rectangle on every maximal packing. Some one agent's list must
have a positive cancellation on at most m+1 comparisons. No orders,
transitivity, or cross-agent consistency are assumed on the lists.
-/

namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1

open Finset OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs

def H1 : Prop :=
  ∀ (m : ℕ) (A : Fin 3 → Finset (Fin m)) (w : Fin 3 → Fin m → ℝ), (∀ i g, 0 < w i g) →
    (¬ ∃ π : Equiv.Perm (Fin 3), ∀ i j, A j = ∅ ∨ ∃ g ∈ A j,
      (∑ h ∈ (A j).erase g, w i h) ≤ ∑ h ∈ A (π i), w i h) →
    ∃ I J : Finset (Fin 3), I.card + J.card = 4 ∧
      ∀ i ∈ I, ∃ k ∉ J, 2 ≤ (A k).card ∧ ∀ j ∈ J, ∀ g ∈ A k,
        (∑ h ∈ A j, w i h) < ∑ h ∈ (A k).erase g, w i h

def H2 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (G : SimpleGraph (Fin m))
    (R : Fin 3 → Finset (Fin m) → Finset (Fin m) → Prop),
    (∀ i g, R i ∅ {g}) →
    (∀ A : Fin 3 → Finset (Fin m), IsFeasible G A → IsMaximal G A →
      ∃ I J : Finset (Fin 3), I.card + J.card = 4 ∧
        ∀ i ∈ I, ∃ k ∉ J, 2 ≤ (A k).card ∧ ∀ j ∈ J, ∀ g ∈ A k, R i (A j) ((A k).erase g)) →
    let χ := fun S : Finset (Fin m) => ∑ g ∈ S, (Pi.single g 1 : Fin m → ℝ)
    ∃ (i : Fin 3) (K : Type) (_ : Fintype K) (X Y : K → Finset (Fin m)) (p : K → ℝ),
      Fintype.card K ≤ m + 1 ∧ (∀ k, R i (X k) (Y k)) ∧ (∀ k, 0 < p k) ∧
      ∑ k, p k = 1 ∧ (∑ k, p k • (χ (Y k) - χ (X k))) = 0

section

variable {m : ℕ} {G : SimpleGraph (Fin m)}

theorem positiveAllocation (h1 : H1) (h2 : H2) (hm : 5 ≤ m) (w : Fin 3 → Fin m → ℝ)
    (hw : ∀ i g, 0 < w i g) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 w A := by
  classical
  by_contra h
  let R := fun i (S T : Finset (Fin m)) => (∑ g ∈ S, w i g) < ∑ g ∈ T, w i g
  have pos : ∀ i g, R i ∅ {g} := fun i g => by simpa [R] using hw i g
  have no (A) (ha : IsFeasible G A) (hb : IsMaximal G A) :
      ¬ ∃ π : Equiv.Perm (Fin 3), ∀ i j, A j = ∅ ∨ ∃ g ∈ A j,
        (∑ t ∈ (A j).erase g, w i t) ≤ ∑ t ∈ A (π i), w i t := by
    rintro ⟨π, hπ⟩
    refine h ⟨A ∘ π, ⟨?_, fun i => ha.2 (π i)⟩, ?_, fun i j => hπ i (π j)⟩
    · exact fun i j hij => ha.1 _ _ (π.injective.ne hij)
    · intro u hu i
      exact hb u (fun j => by simpa using hu (π.symm j)) (π i)
  obtain ⟨i, K, inst, X, Y, p, _, hR, hp, hs, hz⟩ :=
    h2 m hm G R pos (fun A ha hb => h1 m A w hw (no A ha hb))
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := ∑ g, (w i g) • LinearMap.proj g
  have Lg (g : Fin m) : L (Pi.single g 1) = w i g := by
    simp [L, LinearMap.sum_apply, Pi.single_apply]
  have hK : (univ : Finset K).Nonempty := by
    by_contra! h0
    simp [h0] at hs
  have ht := sum_pos (s := (univ : Finset K)) (f := fun k =>
      p k * ((∑ g ∈ Y k, w i g) - ∑ g ∈ X k, w i g))
    (fun k _ => mul_pos (hp k) (sub_pos.mpr (hR k))) hK
  have hzero := congrArg L hz
  simp only [map_zero, map_sum, map_smul, map_sub, smul_eq_mul, Lg] at hzero
  exact ht.ne' hzero

/-- Necessity of the bounded cancellation test, using separation in one
observer's space at a time. This also handles lists with missing comparisons. -/
theorem converse (existsFair : ∀ (n : ℕ), 5 ≤ n → ∀ (G : SimpleGraph (Fin n))
    (w : Fin 3 → Fin n → ℝ), (∀ i g, 0 < w i g) →
    ∃ A : Fin 3 → Finset (Fin n), IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 w A) : H2 := by
  classical
  intro n hn G R hr hbad
  let χ := fun S : Finset (Fin n) => ∑ g ∈ S, (Pi.single g 1 : Fin n → ℝ)
  let D := fun i : Fin 3 => {d : Fin n → ℝ | ∃ X Y, R i X Y ∧ d = χ Y - χ X}
  by_cases zero : ∃ i, (0 : Fin n → ℝ) ∈ convexHull ℝ (D i)
  · obtain ⟨i, hi⟩ := zero
    obtain ⟨K, inst, v, p, hv, ha, hp, hs, hz⟩ := eq_pos_convex_span_of_mem_convexHull hi
    have cards : Fintype.card K ≤ Module.finrank ℝ (Fin n → ℝ) + 1 :=
      ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    have rep (k : K) : ∃ X Y, R i X Y ∧ v k = χ Y - χ X := hv (Set.mem_range_self k)
    choose X Y hR eq using rep
    refine ⟨i, K, inst, X, Y, p, by simpa using cards, hR, hp, hs, ?_⟩
    change (∑ k, p k • (χ (Y k) - χ (X k))) = 0
    simpa only [eq] using hz
  have separate (i : Fin 3) : ∃ w : Fin n → ℝ,
      ∀ X Y, R i X Y → (∑ g ∈ X, w g) < ∑ g ∈ Y, w g := by
    have fd : (D i).Finite := by
      refine (Set.finite_range (fun p : Finset (Fin n) × Finset (Fin n) =>
        χ p.2 - χ p.1)).subset ?_
      rintro d ⟨X, Y, _, rfl⟩
      exact ⟨(X,Y), rfl⟩
    obtain ⟨L, u, hu, hL⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (D i)) (fd.isCompact_convexHull ℝ).isClosed
      (show (0 : Fin n → ℝ) ∉ convexHull ℝ (D i) from fun h => zero ⟨i, h⟩)
    rw [map_zero] at hu
    refine ⟨fun g => L (Pi.single g 1), ?_⟩
    intro X Y h
    have d : χ Y - χ X ∈ D i := ⟨X, Y, h, rfl⟩
    have lt := hu.trans (hL _ (subset_convexHull ℝ (D i) d))
    simpa only [χ, map_sub, map_sum, sub_pos] using lt
  choose w hw using separate
  obtain ⟨A, ha, hb, hc⟩ := existsFair n hn G w (fun i g => by simpa using hw i ∅ {g} (hr i g))
  obtain ⟨I, J, card, row⟩ := hbad A ha hb
  have sub : I ⊆ Jᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro hij
    obtain ⟨k, _, hk, rej⟩ := row i hi
    rcases hc i k with he | ⟨g, hg, val⟩
    · simp [he] at hk
    · exact (hw i _ _ (rej i hij g hg)).not_ge val
  have hc' := card_le_card sub
  rw [card_compl, Fintype.card_fin] at hc'
  have hj : J.card ≤ 3 := by simpa using card_le_univ J
  omega

end

theorem main : H1 → H2 →
    OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1.H2 := by
  intro h1 h2 m hm G w hw _
  obtain ⟨A, ha, hb, hc⟩ := positiveAllocation (G := G) h1 h2 hm
    (fun i g => (w i g : ℝ)) (fun i g => by exact_mod_cast (hw i g).1)
  refine ⟨A, ha, hb, fun i j => ?_⟩
  rcases hc i j with he | ⟨g, hg, hle⟩
  · exact Or.inl he
  · exact Or.inr ⟨g, hg, by simpa only [← Nat.cast_sum, Nat.cast_le] using hle⟩

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1_H2_R1_H2_R1
