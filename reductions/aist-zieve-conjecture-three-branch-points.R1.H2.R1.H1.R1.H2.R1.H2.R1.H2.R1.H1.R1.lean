/-
  Lossless 3-way reduction of H1 (small-max boundary: b <= 2, c <= 2, or b <= 3 and c <= 3)
  for genus-0 r(a) = 3 one-sided-leaf Zieve covers with a.count 2 <= 1.

  1. Eliminates c <= 2 immediately: 1 notin c and Branch d c force every entry of c to equal 2,
     contradicting c.gcd = 1.
  2. Splits the remaining cases cleanly into three self-contained subproblems aligned with distinct
     proof engines:
     - H1: b <= 2 or (b <= 3, c <= 3, b.count 3 <= s < c.count 3), non-theta branch
           (pure flowers, p = 2 with c <= 3 or odd count > b1 + 2, and small p + q via 2B gluing).
     - H2: b <= 2 or (b <= 3, c <= 3, b.count 3 <= s < c.count 3), pure HasC2Theta branch
           (large p + q with b <= 2 or opA-lifted from b' <= 2).
     - H3: b <= 3 and c <= 3 with c.count 3 <= s or (s < b.count 3 and s < c.count 3)
           (pure-2 matching, 3-chain/C4 3-bin decoupling, and discrete IVT).
-/

import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Multiset.Count

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Non-theta branch of b <= 2 or (b <= 3, c <= 3, b.count 3 <= s < c.count 3):
    pure flowers, p = 2 (when c <= 3 or odd count > b1 + 2), and small p + q. -/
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
    ((∀ x ∈ b, x ≤ 2) ∨
      ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3) ∧ b.count 3 ≤ a.count 1 ∧ a.count 1 < c.count 3)) →
    (((∀ x ∈ b, x ≤ 2) ∧ (c.filter (3 ≤ ·)).card ≤ 1) ∨
      (a.count 2 = 1 ∧ ((∀ y ∈ c, y ≤ 3) ∨ b.count 1 + 2 < (c.filter Odd).card)) ∨
      ((∀ x ∈ b, x ≤ 2) ∧ (∃ y ∈ c, 4 ≤ y) ∧ (∃ m ∈ a, d ≤ a.count 1 + m + c.card + 1)) ∨
      ((∀ y ∈ c, y ≤ 3) ∧ b.count 3 < a.count 1 ∧ (∃ m ∈ a, d + b.count 3 ≤ a.count 1 + m + 3)) ∨
      ((∀ y ∈ c, y ≤ 3) ∧ b.count 3 = a.count 1 ∧ (∃ m ∈ a, d ≤ a.count 1 + m + c.card + 1))) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Pure HasC2Theta branch of b <= 2 or (b <= 3, c <= 3, b.count 3 <= s < c.count 3):
    large p + q with b <= 2 or opA-lifted from b' <= 2. -/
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
    ((∀ x ∈ b, x ≤ 2) ∨
      ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3) ∧ b.count 3 ≤ a.count 1 ∧ a.count 1 < c.count 3)) →
    (((∀ x ∈ b, x ≤ 2) ∧ (∃ y ∈ c, 4 ≤ y) ∧ 2 ≤ (c.filter (3 ≤ ·)).card ∧
        (∀ m ∈ a, a.count 1 + m + c.card + 1 < d) ∧
        ((c.filter Odd).card ≤ b.count 1 + 2 ∨ 2 ∉ a)) ∨
      ((∀ y ∈ c, y ≤ 3) ∧ 2 ∉ a ∧
        ((b.count 3 < a.count 1 ∧ ∀ m ∈ a, a.count 1 + m + 3 < d + b.count 3) ∨
         (b.count 3 = a.count 1 ∧ ∀ m ∈ a, a.count 1 + m + c.card + 1 < d)))) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Bounded-3 residual: b <= 3 and c <= 3 with c.count 3 <= s or (s < b.count 3 and s < c.count 3). -/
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
    (c.count 3 ≤ a.count 1 ∨ (a.count 1 < b.count 3 ∧ a.count 1 < c.count 3)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

private lemma a_count_one_pos {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha4 : 4 ≤ a.card) (hr3 : (a.filter (2 ≤ ·)).card = 3) :
    1 ≤ a.count 1 := by
  have hsp := congrArg Multiset.card (Multiset.filter_add_not (2 ≤ ·) a)
  rw [Multiset.card_add, hr3] at hsp
  have hfilt : a.filter (fun x => ¬ 2 ≤ x) = a.filter (1 = ·) := by
    apply Multiset.filter_congr
    intro x hx
    have hpos : 0 < x := ha.1 x hx
    omega
  rw [hfilt, ← Multiset.count_eq_card_filter_eq] at hsp
  omega

theorem main :
    H1 → H2 → H3 →
      OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hsmall hal hbl hcl hlcm
  have ha1_pos : 1 ≤ a.count 1 := a_count_one_pos ha ha4 hr3
  have h_b2_or_lift :
      ((∀ x ∈ b, x ≤ 2) ∨
        ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3) ∧ b.count 3 ≤ a.count 1 ∧ a.count 1 < c.count 3)) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro hbase
    by_cases hc3 : ∀ y ∈ c, y ≤ 3
    · by_cases ha2_eq : a.count 2 = 1
      · exact h1 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase
          (Or.inr (Or.inl ⟨ha2_eq, Or.inl hc3⟩)) hal hbl hcl hlcm
      · have h2na : 2 ∉ a := Multiset.count_eq_zero.mp (by omega)
        have hb3_le : b.count 3 ≤ a.count 1 := by
          rcases hbase with hb2 | ⟨_, _, hle, _⟩
          · have h0 : b.count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hb2 3 h; omega)
            omega
          · exact hle
        by_cases hlt : b.count 3 < a.count 1
        · by_cases hpq : ∃ m ∈ a, d + b.count 3 ≤ a.count 1 + m + 3
          · exact h1 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc3, hlt, hpq⟩)))) hal hbl hcl hlcm
          · push Not at hpq
            exact h2 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase
              (Or.inr ⟨hc3, h2na, Or.inl ⟨hlt, hpq⟩⟩) hal hbl hcl hlcm
        · have heq : b.count 3 = a.count 1 := by omega
          by_cases hpq : ∃ m ∈ a, d ≤ a.count 1 + m + c.card + 1
          · exact h1 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc3, heq, hpq⟩)))) hal hbl hcl hlcm
          · push Not at hpq
            exact h2 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase
              (Or.inr ⟨hc3, h2na, Or.inr ⟨heq, hpq⟩⟩) hal hbl hcl hlcm
    · push Not at hc3
      rcases hc3 with ⟨y4, hy4_in, hy4_ge4⟩
      have hb2 : ∀ x ∈ b, x ≤ 2 := by
        rcases hbase with hb2 | ⟨_, hc3', _, _⟩
        · exact hb2
        · exfalso; have := hc3' y4 hy4_in; omega
      by_cases hfl : (c.filter (3 ≤ ·)).card ≤ 1
      · exact h1 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase
          (Or.inl ⟨hb2, hfl⟩) hal hbl hcl hlcm
      · by_cases hpq : ∃ m ∈ a, d ≤ a.count 1 + m + c.card + 1
        · exact h1 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase
            (Or.inr (Or.inr (Or.inl ⟨hb2, ⟨y4, hy4_in, hy4_ge4⟩, hpq⟩))) hal hbl hcl hlcm
        · push Not at hpq
          by_cases hodd : (c.filter Odd).card ≤ b.count 1 + 2
          · exact h2 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase
              (Or.inl ⟨hb2, ⟨y4, hy4_in, hy4_ge4⟩, by omega, hpq, Or.inl hodd⟩) hal hbl hcl hlcm
          · by_cases ha2_eq : a.count 2 = 1
            · exact h1 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase
                (Or.inr (Or.inl ⟨ha2_eq, Or.inr (by omega)⟩)) hal hbl hcl hlcm
            · have h2na : 2 ∉ a := Multiset.count_eq_zero.mp (by omega)
              exact h2 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase
                (Or.inl ⟨hb2, ⟨y4, hy4_in, hy4_ge4⟩, by omega, hpq, Or.inr h2na⟩) hal hbl hcl hlcm
  rcases hsmall with hb2 | hc2 | ⟨hb3, hc3⟩
  · exact h_b2_or_lift (Or.inl hb2)
  · exfalso
    have h2dvd : 2 ∣ c.gcd := Multiset.dvd_gcd.mpr fun y hy => by
      have hpos : 0 < y := hc.1 y hy
      have hne1 : y ≠ 1 := fun h => hone.2 (h ▸ hy)
      have hle2 : y ≤ 2 := hc2 y hy
      have hy2 : y = 2 := by omega
      rw [hy2]
    rw [hc.2.2.2] at h2dvd
    omega
  · by_cases hc3_le : c.count 3 ≤ a.count 1
    · exact h3 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hb3 hc3
        (Or.inl hc3_le) hal hbl hcl hlcm
    · by_cases hb3_le : b.count 3 ≤ a.count 1
      · exact h_b2_or_lift (Or.inr ⟨hb3, hc3, hb3_le, by omega⟩)
      · exact h3 d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hb3 hc3
          (Or.inr ⟨by omega, by omega⟩) hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
