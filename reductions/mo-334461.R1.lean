import OMAStatements.S_mo_334461

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_334461_R1

open OMA.S_mo_334461 (FinGrpFun InSigma IsTGroup conv)

/-- The order-two case. Test centrality on `S₃` with the function that is `1` on
orders `1` and `3` and `0` on all other orders. The only proper nontrivial
normal subgroup is `A₃`: a normal subgroup containing a transposition contains
all transpositions and hence generates `S₃`. Any proper subnormal subgroup is
contained in a proper normal subgroup, so it lies in `A₃` and is normal. The
endpoint terms cancel and the `A₃` term gives `0 = f(C₂)`. -/
def H1 : Prop :=
  ∀ f : FinGrpFun, InSigma f →
    (∀ g : FinGrpFun, InSigma g →
      ∀ (K : Type) [Group K] [Finite K], IsTGroup K → conv f g K = conv g f K) →
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = 2 → f G = 0

/-- The remaining abelian case: nontrivial abelian groups not of order two. -/
def H2 : Prop :=
  ∀ f : FinGrpFun, InSigma f →
    (∀ g : FinGrpFun, InSigma g →
      ∀ (K : Type) [Group K] [Finite K], IsTGroup K → conv f g K = conv g f K) →
    ∀ (G : Type) [Group G] [Finite G], Nontrivial G → Nat.card G ≠ 2 →
      (∀ x y : G, x * y = y * x) → f G = 0

/-- The nonabelian case: T-groups with a pair of noncommuting elements. -/
def H3 : Prop :=
  ∀ f : FinGrpFun, InSigma f →
    (∀ g : FinGrpFun, InSigma g →
      ∀ (K : Type) [Group K] [Finite K], IsTGroup K → conv f g K = conv g f K) →
    ∀ (G : Type) [Group G] [Finite G], IsTGroup G →
      (∃ x y : G, x * y ≠ y * x) → f G = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_334461.main := by
  classical
  intro h₁ h₂ h₃ f hf hcentral G _ _ hT hnt
  by_cases hcard : Nat.card G = 2
  · exact h₁ f hf hcentral G hcard
  · by_cases hcomm : ∀ x y : G, x * y = y * x
    · exact h₂ f hf hcentral G hnt hcard hcomm
    · push_neg at hcomm
      exact h₃ f hf hcentral G hT hcomm

end OMA.R_mo_334461_R1
