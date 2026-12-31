import OMAReductions.R_arxiv_1911_08213_R1_H1_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_arxiv_1911_08213_R1_H1_R1_H1_R1

open OMA.S_arxiv_1911_08213

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 150 → 0 < d → ∀ (f g : OMA.S_arxiv_1911_08213.Ambient d → ℂ)
    (p q : FormalMultilinearSeries ℂ (OMA.S_arxiv_1911_08213.Ambient d) ℂ) (n : ℕ),
    2 ≤ n → f 0 = 0 → g 0 = 0 →
    OMA.S_arxiv_1911_08213.ReducedAtOrigin f → OMA.S_arxiv_1911_08213.ReducedAtOrigin g →
    OMA.S_arxiv_1911_08213.HasInitialTerm f p 1 → OMA.S_arxiv_1911_08213.HasInitialTerm g q n →
    OMA.S_arxiv_1911_08213.EmbeddedEquivalent f g →
    Nonempty (ContinuousMap.HomotopyEquiv
      {z : OMA.S_arxiv_1911_08213.Ambient d // p 1 (fun _ => z) = 1}
      {z : OMA.S_arxiv_1911_08213.Ambient d // q n (fun _ => z) = 1})

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → 0 < d → ∀ (f g : OMA.S_arxiv_1911_08213.Ambient d → ℂ)
    (p q : FormalMultilinearSeries ℂ (OMA.S_arxiv_1911_08213.Ambient d) ℂ) (n : ℕ),
    2 ≤ n → f 0 = 0 → g 0 = 0 →
    OMA.S_arxiv_1911_08213.ReducedAtOrigin f → OMA.S_arxiv_1911_08213.ReducedAtOrigin g →
    OMA.S_arxiv_1911_08213.HasInitialTerm f p 1 → OMA.S_arxiv_1911_08213.HasInitialTerm g q n →
    OMA.S_arxiv_1911_08213.EmbeddedEquivalent f g →
    Nonempty (ContinuousMap.HomotopyEquiv
      {z : OMA.S_arxiv_1911_08213.Ambient d // p 1 (fun _ => z) = 1}
      {z : OMA.S_arxiv_1911_08213.Ambient d // q n (fun _ => z) = 1})

theorem main : H1 → H2 → OMA.R_arxiv_1911_08213_R1_H1_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 150
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_1911_08213_R1_H1_R1_H1_R1
