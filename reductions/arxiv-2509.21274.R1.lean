import OMAStatements.S_arxiv_2509_21274

namespace OMA.R_arxiv_2509_21274_R1

open OMA.S_arxiv_2509_21274

def H1 : Prop :=
  ∀ (n : ℕ) (P : PolygonalLink n), n % 2 = 0 → P.embedded →
    NonSplit P.carrier → Prime P.carrier →
    (crossingNumber P.carrier : ℤ) + 2 - (arcIndex P.carrier : ℤ) ≥
      twiceTuraevGenus P.carrier

def H2 : Prop :=
  ∀ (n : ℕ) (P : PolygonalLink n), n % 2 = 1 → P.embedded →
    NonSplit P.carrier → Prime P.carrier →
    (crossingNumber P.carrier : ℤ) + 2 - (arcIndex P.carrier : ℤ) ≥
      twiceTuraevGenus P.carrier

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_21274.main := by
  intro hev hodd n P hemb hns hpr
  by_cases hp : n % 2 = 0
  · exact hev n P hp hemb hns hpr
  · exact hodd n P (by omega) hemb hns hpr

end OMA.R_arxiv_2509_21274_R1
