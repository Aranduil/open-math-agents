import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R3_H4_R1_H2_R1

/-!
# Proof of `HasseWeil.exists_hasAnalyticContinuation.R3.H4.R1.H2.R1.H2`

Any field `K` contains `0 : K`, so `Nonempty K` holds, contradicting the hypothesis `¬ Nonempty K`.
-/

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_R3_H4_R1_H2_R1.H2 := by
  intro K _ _ hne
  exact absurd ⟨(0 : K)⟩ hne
