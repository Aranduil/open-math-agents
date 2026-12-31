import OMAReductions.R_surjective_ca_dense_periodic_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.SurjCAH2Step

/-- Configurations agreeing with `x` on the window of radius `m`. -/
private lemma closed_window {n : ℕ} (x : ℤ → Fin n) (m : ℕ) :
    IsClosed {y : ℤ → Fin n | ∀ i : ℤ, i.natAbs ≤ m → y i = x i} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

/-- Configurations whose image agrees with themselves on the window of radius `N`. -/
private lemma closed_return {n : ℕ} (G : (ℤ → Fin n) → (ℤ → Fin n)) (hG : Continuous G)
    (N : ℕ) : IsClosed {y : ℤ → Fin n | ∀ i : ℤ, i.natAbs ≤ N → G y i = y i} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp hG) (continuous_apply i)

end OMA.SurjCAH2Step

theorem OMA.solution : OMA.R_surjective_ca_dense_periodic_R1_H2_R1.H2 := by
  intro n G hG x m h
  have h' : ∀ N : ℕ, ∃ y : ℤ → Fin n, (∀ i : ℤ, i.natAbs ≤ m → y i = x i) ∧
      ∀ i : ℤ, i.natAbs ≤ N → G y i = y i := h
  suffices hs : ∃ y : ℤ → Fin n, G y = y ∧ ∀ i : ℤ, i.natAbs ≤ m → y i = x i from hs
  let S : ℕ → Set (ℤ → Fin n) := fun N =>
    {y | ∀ i : ℤ, i.natAbs ≤ m → y i = x i} ∩ {y | ∀ i : ℤ, i.natAbs ≤ N → G y i = y i}
  have hcl : ∀ N, IsClosed (S N) := fun N =>
    (OMA.SurjCAH2Step.closed_window x m).inter (OMA.SurjCAH2Step.closed_return G hG N)
  have hmono : ∀ N, S (N + 1) ⊆ S N := fun N y hy =>
    ⟨hy.1, fun i hi => hy.2 i (Nat.le_succ_of_le hi)⟩
  have hne : ∀ N, (S N).Nonempty := fun N => by
    obtain ⟨y, hy1, hy2⟩ := h' N
    exact ⟨y, hy1, hy2⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hmono hne (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hy
  refine ⟨y, funext fun i => (hy i.natAbs).2 i le_rfl, (hy 0).1⟩
