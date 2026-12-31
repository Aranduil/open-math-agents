import OMAReductions.R_arxiv_2203_08178_R2
import Mathlib

-- Target step: arxiv-2203.08178.R2.H1 (OMA.R_arxiv_2203_08178_R2.H1)
namespace OMA.P_arxiv_2203_08178_R2_H1

open MvPolynomial

lemma lin {k : Type} [Field k] (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k) (a b : k)
    (ha : a ≠ 0) (h0 : φ (X 0) = Polynomial.C a * Polynomial.X + Polynomial.C b) :
    ∃ θ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
      φ (θ (X 0)) = Polynomial.X ∧ φ (θ (X 1)) = 0 ∧ φ (θ (X 2)) = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : MvPolynomial (Fin 3) k, u = C a⁻¹ * (X 0 - C b) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : MvPolynomial (Fin 3) k, v = C a * X 0 + C b := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
      f = aeval ![u, X 1 - Polynomial.aeval u (φ (X 1)),
        X 2 - Polynomial.aeval u (φ (X 2))] := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
      g = aeval ![v, X 1 + Polynomial.aeval (X 0) (φ (X 1)),
        X 2 + Polynomial.aeval (X 0) (φ (X 2))] := ⟨_, rfl⟩
  have hfX0 : f (X 0) = u := by simp [hf]
  have hfX1 : f (X 1) = X 1 - Polynomial.aeval u (φ (X 1)) := by simp [hf]
  have hfX2 : f (X 2) = X 2 - Polynomial.aeval u (φ (X 2)) := by simp [hf]
  have hgX0 : g (X 0) = v := by simp [hg]
  have hgX1 : g (X 1) = X 1 + Polynomial.aeval (X 0) (φ (X 1)) := by simp [hg]
  have hgX2 : g (X 2) = X 2 + Polynomial.aeval (X 0) (φ (X 2)) := by simp [hg]
  have hC : ∀ (h : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k) (r : k),
      h (C r) = C r := fun h r => h.commutes r
  have hab : (C a⁻¹ : MvPolynomial (Fin 3) k) * C a = 1 := by
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have hab' : (C a : MvPolynomial (Fin 3) k) * C a⁻¹ = 1 := by
    rw [mul_comm, hab]
  have hgu : g u = X 0 := by
    rw [hu, map_mul, map_sub, hC, hC, hgX0, hv, add_sub_cancel_right, ← mul_assoc, hab, one_mul]
  have hfv : f v = X 0 := by
    rw [hv, map_add, map_mul, hC, hC, hfX0, hu, ← mul_assoc, hab', one_mul, sub_add_cancel]
  have h1 : f.comp g = AlgHom.id k (MvPolynomial (Fin 3) k) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    fin_cases i
    · show f (g (X 0)) = X 0
      rw [hgX0, hfv]
    · show f (g (X 1)) = X 1
      rw [hgX1, map_add, ← Polynomial.aeval_algHom_apply, hfX0, hfX1, sub_add_cancel]
    · show f (g (X 2)) = X 2
      rw [hgX2, map_add, ← Polynomial.aeval_algHom_apply, hfX0, hfX2, sub_add_cancel]
  have h2 : g.comp f = AlgHom.id k (MvPolynomial (Fin 3) k) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    fin_cases i
    · show g (f (X 0)) = X 0
      rw [hfX0, hgu]
    · show g (f (X 1)) = X 1
      rw [hfX1, map_sub, ← Polynomial.aeval_algHom_apply, hgu, hgX1, add_sub_cancel_right]
    · show g (f (X 2)) = X 2
      rw [hfX2, map_sub, ← Polynomial.aeval_algHom_apply, hgu, hgX2, add_sub_cancel_right]
  have hφu : φ u = Polynomial.X := by
    rw [hu, map_mul, map_sub, h0, MvPolynomial.algHom_C, MvPolynomial.algHom_C,
      Polynomial.algebraMap_eq, add_sub_cancel_right, ← mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ ha, Polynomial.C_1, one_mul]
  have hφp : ∀ p : Polynomial k, φ (Polynomial.aeval u p) = p := by
    intro p
    rw [← Polynomial.aeval_algHom_apply, hφu, Polynomial.aeval_X_left_apply]
  refine ⟨AlgEquiv.ofAlgHom f g h1 h2, ?_, ?_, ?_⟩
  · show φ (f (X 0)) = Polynomial.X
    rw [hfX0, hφu]
  · show φ (f (X 1)) = 0
    rw [hfX1, map_sub, hφp, sub_self]
  · show φ (f (X 2)) = 0
    rw [hfX2, map_sub, hφp, sub_self]

end OMA.P_arxiv_2203_08178_R2_H1

open MvPolynomial in
open OMA.P_arxiv_2203_08178_R2_H1 in
theorem OMA.solution : OMA.R_arxiv_2203_08178_R2.H1 := by
  unfold OMA.R_arxiv_2203_08178_R2.H1
  intro k _ _ _ φ hsurj hdeg
  unfold OMA.S_arxiv_2203_08178.Rectifiable
  obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  by_cases ha : a = 0
  · have h0 : φ (X 0) = Polynomial.C b := by
      rw [hab, ha, map_zero, zero_mul, zero_add]
    have hφC : ∀ r : k, φ (C r) = Polynomial.C r := fun r => φ.commutes r
    obtain ⟨P, hP⟩ := hsurj Polynomial.X
    obtain ⟨τ, hτ⟩ : ∃ τ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
        τ = aeval ![C b, X 1, X 2] := ⟨_, rfl⟩
    have hτ0 : τ (X 0) = C b := by simp [hτ]
    have hτ1 : τ (X 1) = X 1 := by simp [hτ]
    have hτ2 : τ (X 2) = X 2 := by simp [hτ]
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = τ P := ⟨_, rfl⟩
    have hφτ : φ.comp τ = φ := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply]
      fin_cases i
      · show φ (τ (X 0)) = φ (X 0)
        rw [hτ0, hφC, h0]
      · show φ (τ (X 1)) = φ (X 1)
        rw [hτ1]
      · show φ (τ (X 2)) = φ (X 2)
        rw [hτ2]
    have hφQ : φ Q = Polynomial.X := by
      rw [hQ, ← AlgHom.comp_apply, hφτ, hP]
    obtain ⟨s, hs⟩ : ∃ s : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
        s = aeval ![X 0 + Q, X 1, X 2] := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
        t = aeval ![X 0 - Q, X 1, X 2] := ⟨_, rfl⟩
    have hs0 : s (X 0) = X 0 + Q := by simp [hs]
    have hs1 : s (X 1) = X 1 := by simp [hs]
    have hs2 : s (X 2) = X 2 := by simp [hs]
    have ht0 : t (X 0) = X 0 - Q := by simp [ht]
    have ht1 : t (X 1) = X 1 := by simp [ht]
    have ht2 : t (X 2) = X 2 := by simp [ht]
    have hfix : ∀ h : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
        h (X 1) = X 1 → h (X 2) = X 2 → h Q = Q := by
      intro h e1 e2
      have hcomp : h.comp τ = τ := by
        apply MvPolynomial.algHom_ext
        intro i
        rw [AlgHom.comp_apply]
        fin_cases i
        · show h (τ (X 0)) = τ (X 0)
          rw [hτ0]
          exact h.commutes b
        · show h (τ (X 1)) = τ (X 1)
          rw [hτ1, e1]
        · show h (τ (X 2)) = τ (X 2)
          rw [hτ2, e2]
      rw [hQ, ← AlgHom.comp_apply, hcomp]
    have h1 : s.comp t = AlgHom.id k (MvPolynomial (Fin 3) k) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      fin_cases i
      · show s (t (X 0)) = X 0
        rw [ht0, map_sub, hs0, hfix s hs1 hs2, add_sub_cancel_right]
      · show s (t (X 1)) = X 1
        rw [ht1, hs1]
      · show s (t (X 2)) = X 2
        rw [ht2, hs2]
    have h2 : t.comp s = AlgHom.id k (MvPolynomial (Fin 3) k) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      fin_cases i
      · show t (s (X 0)) = X 0
        rw [hs0, map_add, ht0, hfix t ht1 ht2, sub_add_cancel]
      · show t (s (X 1)) = X 1
        rw [hs1, ht1]
      · show t (s (X 2)) = X 2
        rw [hs2, ht2]
    have hlin : (φ.comp s) (X 0) = Polynomial.C 1 * Polynomial.X + Polynomial.C b := by
      rw [AlgHom.comp_apply, hs0, map_add, h0, hφQ, Polynomial.C_1, one_mul, add_comm]
    obtain ⟨θ, e0, e1, e2⟩ := lin (φ.comp s) 1 b one_ne_zero hlin
    exact ⟨θ.trans (AlgEquiv.ofAlgHom s t h1 h2), e0, e1, e2⟩
  · exact lin φ a b ha hab
