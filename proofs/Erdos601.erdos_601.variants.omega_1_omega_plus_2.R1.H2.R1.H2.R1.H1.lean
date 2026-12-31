import OMAReductions.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1_H2_R1_H1

private lemma fixed_of_depth {α : Type*} (p : α → α) (d : α → ℕ)
    (hp : Function.Injective p) (hd : ∀ x, p x ≠ x → d x = d (p x) + 1) :
    ∀ n : ℕ, ∀ x : α, d x = n → p x = x := by
  intro n
  induction n with
  | zero =>
      intro x hx
      by_contra hne
      have hstep := hd x hne
      omega
  | succ n ih =>
      intro x hx
      by_contra hne
      have hstep := hd x hne
      have hdp : d (p x) = n := by omega
      exact hne (hp (ih (p x) hdp))

private lemma iterate_eq_self {α : Type*} (p : α → α) (hfix : ∀ x, p x = x)
    (n : ℕ) (x : α) : p^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hfix x]

end OMA.P_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1_H2_R1.H1 := by
  intro p d hp hd _
  refine ⟨Set.univ, ?_, ?_⟩
  · exact OrderIso.Set.univ.ordinalType_congr.trans (Ordinal.type_toType _)
  · intro x _ y _ hxy n
    rw [OMA.P_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1_H2_R1_H1.iterate_eq_self
      p (fun z => OMA.P_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1_H2_R1_H1.fixed_of_depth
        p d hp hd (d z) z rfl) n x]
    exact hxy
