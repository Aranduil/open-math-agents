import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The cyclic Dumbbell(4) case of the prism Cayley graph split, proved in the abelianization. -/

-- PROVENANCE by Marcellus
-- Proof of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Subcase (b): b̄ = ā^{±1} and ord(ā) >= 7 in the abelianization A = Q ⧸ commutator Q.
-- Constructs an 11-vertex Dumbbell(4) (l = 2, θ = false) directly in the prism Cayley graph on Bool × A.

open scoped Classical

namespace Erdos64PrismH2

private def u0 : Bool → Bool × Fin 7
  | false => (false, 1)
  | true  => (false, 5)

private def w0 : Fin 3 → ℕ → Bool × Fin 7
  | 0, 0 => (false, 1)
  | 0, 1 => (false, 2)
  | 0, 2 => (false, 3)
  | 0, 3 => (false, 4)
  | 0, _ => (false, 5)
  | 1, 0 => (false, 1)
  | 1, 1 => (true,  1)
  | 1, 2 => (true,  0)
  | 1, 3 => (false, 0)
  | 1, _ => (false, 1)
  | 2, 0 => (false, 5)
  | 2, 1 => (true,  5)
  | 2, 2 => (true,  6)
  | 2, 3 => (false, 6)
  | 2, _ => (false, 5)

private def adj0 (u v : Bool × Fin 7) : Bool :=
  (u.1 != v.1 && u.2 == v.2) ||
  (u.1 == v.1 && (v.2.val == u.2.val + 1 || u.2.val == v.2.val + 1))

private lemma u0_inj : Function.Injective u0 := by
  intro a b h; cases a <;> cases b <;> simp [u0] at h ⊢

private lemma w0_start : ∀ e : Fin 3, w0 e 0 = u0 (![false, false, true] e) := by decide
private lemma w0_end : ∀ e : Fin 3, w0 e 4 = u0 (![true, false, true] e) := by decide
private lemma w0_adj : ∀ (e : Fin 3) (i : Fin 4), adj0 (w0 e i.val) (w0 e (i.val + 1)) = true := by decide
private lemma w0_ne_u0 : ∀ (e : Fin 3) (i : Fin 4), 0 < i.val → ∀ c : Bool, w0 e i.val ≠ u0 c := by decide
private lemma w0_inj : ∀ (e : Fin 3) (i : Fin 4), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 4), 0 < j.val → w0 e i.val = w0 d j.val → e = d ∧ i = j := by decide

end Erdos64PrismH2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro Q _ _ a b _ _ _ _ _ hy hx7
  let A := Q ⧸ commutator Q
  let _instF : Fintype A := Fintype.ofFinite A
  let q : Q →* A := QuotientGroup.mk' (commutator Q)
  set x : A := q a
  set y : A := q b
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective (commutator Q)
  have hx_ne1 : x ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hx7; omega
  let ψ : Bool × Fin 7 → Bool × A := fun p => (p.1, x ^ p.2.val)
  have hψ : Function.Injective ψ := by
    rintro ⟨s1, i1⟩ ⟨s2, i2⟩ h
    have hs : s1 = s2 := congrArg Prod.fst h
    have hxi : x ^ i1.val = x ^ i2.val := congrArg Prod.snd h
    subst hs
    have hi : i1 = i2 := by
      by_contra hne
      have hval_ne : i1.val ≠ i2.val := fun hv => hne (Fin.ext hv)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have h1 : x ^ (i2.val - i1.val) = 1 := by
          have hsub : i2.val = i1.val + (i2.val - i1.val) := by omega
          rw [hsub, pow_add] at hxi
          exact mul_left_cancel (hxi.symm.trans (mul_one _).symm)
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
        have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have h1 : x ^ (i1.val - i2.val) = 1 := by
          have hsub : i1.val = i2.val + (i1.val - i2.val) := by omega
          rw [hsub, pow_add] at hxi
          exact mul_left_cancel (hxi.trans (mul_one _).symm)
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
        have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    subst hi; rfl
  let G := SimpleGraph.fromRel (fun u v : Bool × A =>
    (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
    (u.1 = v.1 ∧ v.2 = (if u.1 then y else x) * u.2))
  have hadj_v : ∀ g : A, G.Adj (false, g) (true, g) := fun g => ⟨by simp, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have hadj_x : ∀ g : A, G.Adj (false, g) (false, x * g) := fun g =>
    ⟨fun h => hx_ne1 (by simpa using (congrArg Prod.snd h).symm), Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hadj_tx : ∀ g : A, G.Adj (true, g) (true, x * g) := fun g => by
    refine ⟨fun h => hx_ne1 (by simpa using (congrArg Prod.snd h).symm), ?_⟩
    rcases hy with hyx | hyinv
    · exact Or.inl (Or.inr ⟨rfl, by simp [hyx]⟩)
    · exact Or.inr (Or.inr ⟨rfl, by simp [hyinv]⟩)
  have hψ_adj : ∀ u v : Bool × Fin 7, Erdos64PrismH2.adj0 u v = true → G.Adj (ψ u) (ψ v) := by
    rintro ⟨s1, i1⟩ ⟨s2, i2⟩ h
    simp only [Erdos64PrismH2.adj0, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with ⟨hs, hi⟩ | ⟨hs, hi⟩
    · subst hi
      cases s1 <;> cases s2
      · exact absurd rfl hs
      · exact hadj_v _
      · exact (hadj_v _).symm
      · exact absurd rfl hs
    · subst hs
      cases s1
      · rcases hi with h1 | h2
        · dsimp only [ψ]; rw [h1, pow_succ']; exact hadj_x _
        · dsimp only [ψ]; rw [h2, pow_succ']; exact (hadj_x _).symm
      · rcases hi with h1 | h2
        · dsimp only [ψ]; rw [h1, pow_succ']; exact hadj_tx _
        · dsimp only [ψ]; rw [h2, pow_succ']; exact (hadj_tx _).symm
  refine ⟨A, inferInstance, _instF, q, 2, false,
    fun c => ψ (Erdos64PrismH2.u0 c),
    fun e i => ψ (Erdos64PrismH2.w0 e i),
    hsurj, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hψ.comp Erdos64PrismH2.u0_inj
  · intro e; exact congrArg ψ (Erdos64PrismH2.w0_start e)
  · intro e; exact congrArg ψ (Erdos64PrismH2.w0_end e)
  · intro e i hi; exact hψ_adj _ _ (Erdos64PrismH2.w0_adj e ⟨i, hi⟩)
  · intro e i hi1 hi2 c h; exact Erdos64PrismH2.w0_ne_u0 e ⟨i, hi2⟩ hi1 c (hψ h)
  · intro e i hi1 hi2 d j hj1 hj2 h
    have ⟨he, hij⟩ := Erdos64PrismH2.w0_inj e ⟨i, hi2⟩ hi1 d ⟨j, hj2⟩ hj1 (hψ h)
    exact ⟨he, congrArg Fin.val hij⟩
