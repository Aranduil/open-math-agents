/-
  Lossless 3-way reduction of H1.R1.H3 (bounded-3 residual: b <= 3, c <= 3, with
  c.count 3 <= a.count 1 or a.count 1 < min(b.count 3, c.count 3)) for genus-0 r(a) = 3
  one-sided-leaf Zieve covers with a.count 2 <= 1.

  Splits cleanly by proof engine to keep each child well within CI size and 16 GiB RAM caps:
  - H1: c.count 3 <= a.count 1 (opA peel into pure-2 black side + r = 0 HasC2Theta / flower).
  - H2: a.count 1 < b.count 3 and a.count 1 < c.count 3 with 2 <= b.count 2
        (3-chain decoupling + 2-stage water-fill + 3-bin discrete IVT).
  - H3: a.count 1 < b.count 3 and a.count 1 < c.count 3 with b.count 2 <= 1
        (3-chain / C4_B / C4_32 parity-constrained decoupling + 2-stage parity IVT).
-/

import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Multiset.Count

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Bounded-3 residual with c.count 3 <= a.count 1 (peels via opA to pure-2 black side). -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → a.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    b.card + 6 ≤ d → c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 →
    1 ∈ b ∧ 1 ∉ c →
    (∀ x ∈ b, x ≤ 3) →
    (∀ y ∈ c, y ≤ 3) →
    c.count 3 ≤ a.count 1 →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Bounded-3 residual with a.count 1 < min(b.count 3, c.count 3) and 2 <= b.count 2. -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → a.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    b.card + 6 ≤ d → c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 →
    1 ∈ b ∧ 1 ∉ c →
    (∀ x ∈ b, x ≤ 3) →
    (∀ y ∈ c, y ≤ 3) →
    a.count 1 < b.count 3 ∧ a.count 1 < c.count 3 →
    2 ≤ b.count 2 →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Bounded-3 residual with a.count 1 < min(b.count 3, c.count 3) and b.count 2 <= 1. -/
def H3 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → a.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    b.card + 6 ≤ d → c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 →
    1 ∈ b ∧ 1 ∉ c →
    (∀ x ∈ b, x ≤ 3) →
    (∀ y ∈ c, y ≤ 3) →
    a.count 1 < b.count 3 ∧ a.count 1 < c.count 3 →
    b.count 2 ≤ 1 →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 →
      OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hb3 hc3 hcase hal hbl hcl hlcm
  rcases hcase with hle | hlt
  · exact h1 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hb3 hc3 hle hal hbl hcl hlcm
  · by_cases hb2 : 2 ≤ b.count 2
    · exact h2 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hb3 hc3 hlt hb2 hal hbl hcl hlcm
    · exact h3 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hb3 hc3 hlt (by omega) hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
