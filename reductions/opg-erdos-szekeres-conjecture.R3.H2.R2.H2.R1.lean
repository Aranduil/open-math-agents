import OMAReductions.R_opg_erdos_szekeres_conjecture_R3_H2_R2

/-!
Compressing a fan rank by separating tight transitions.
Credit: @qixingyiguan
Use the states and turns of the parent lattice-fan reduction. Mark
rank-three states and propagate marks only on steps of size one.
H1 is proved. H2 asks for a cover by two sets in each of which the
marking process can avoid the top layer.
-/

namespace OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2_H2_R1
open OMA.S_opg_erdos_szekeres_conjecture

def H1 : Prop :=
  let Point := EuclideanSpace ℝ (Fin 2)
  let Label := Point → Point → Point → ℕ
  let det (a b c : Point) : ℝ :=
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
  let later (a b : Point) : Prop :=
    a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1)
  let Valid (Z : Finset Point) (m : ℕ) (r : Label) : Prop :=
    ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, later a b → later a c → 0 < det a b c →
      3 ≤ r a b c ∧ r a b c ≤ m ∧
      ∀ d ∈ Z, later a d → 0 < det a c d → 0 < det b c d → r a b c < r a c d
  let Separated (W : Finset Point) (m : ℕ) (r : Label) : Prop :=
    ∃ P : Point → Point → Point → Prop,
      ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, later a b → later a c → 0 < det a b c →
        (r a b c = 3 → P a b c) ∧ (P a b c → r a b c ≠ m) ∧
        ∀ d ∈ W, later a d → 0 < det a c d → 0 < det b c d →
          r a c d = r a b c + 1 → P a b c → P a c d
  ∀ (Z W : Finset Point) (m : ℕ) (r : Label),
    W ⊆ Z → Valid Z m r → Separated W m r → ∃ s, Valid W (m - 1) s

def H2 : Prop :=
  let Point := EuclideanSpace ℝ (Fin 2)
  let Label := Point → Point → Point → ℕ
  let det (a b c : Point) : ℝ :=
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
  let later (a b : Point) : Prop :=
    a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1)
  let Valid (Z : Finset Point) (m : ℕ) (r : Label) : Prop :=
    ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, later a b → later a c → 0 < det a b c →
      3 ≤ r a b c ∧ r a b c ≤ m ∧
      ∀ d ∈ Z, later a d → 0 < det a c d → 0 < det b c d → r a b c < r a c d
  let Separated (W : Finset Point) (m : ℕ) (r : Label) : Prop :=
    ∃ P : Point → Point → Point → Prop,
      ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, later a b → later a c → 0 < det a b c →
        (r a b c = 3 → P a b c) ∧ (P a b c → r a b c ≠ m) ∧
        ∀ d ∈ W, later a d → 0 < det a c d → 0 < det b c d →
          r a c d = r a b c + 1 → P a b c → P a c d
  ∀ m : ℕ, 7 ≤ m → ∀ Z : Finset Point,
    (IsGeneralPosition Z ∧ ∀ z ∈ Z, ∀ i, ∃ k : ℤ, z i = k) →
    Z.card = 2 ^ (m - 1) + 1 → ∀ r, Valid Z m r →
    ∃ A ⊆ Z, ∃ B ⊆ Z, (∀ x ∈ Z, x ∈ A ∨ x ∈ B) ∧
      Separated A m r ∧ Separated B m r

theorem compress : H1 := by
  classical
  intro Z W m r sub valid sep
  obtain ⟨P, marks⟩ := sep
  refine ⟨fun a b c => if P a b c then r a b c else r a b c - 1, ?_⟩
  intro a ha b hb c hc ab ac bc
  obtain ⟨lo, hi, step⟩ := valid a (sub ha) b (sub hb) c (sub hc) ab ac bc
  obtain ⟨seed, stop, push⟩ := marks a ha b hb c hc ab ac bc
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    split
    · exact lo
    · next h =>
        have hn := mt seed h
        omega
  · dsimp only
    split
    · next h =>
        have hn := stop h
        omega
    · omega
  · intro d hd ad cd turn
    have lt := step d (sub hd) ad cd turn
    dsimp only
    by_cases hp : P a b c
    · rw [if_pos hp]
      split
      · exact lt
      · next hn =>
          have gap : r a c d ≠ r a b c + 1 :=
            fun e => hn (push d hd ad cd turn e hp)
          omega
    · rw [if_neg hp]
      split <;> omega

theorem main : H1 → H2 → OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2.H2 := by
  classical
  intro lower cover m hm Z grid size ranks
  obtain ⟨r, hr⟩ := ranks
  obtain ⟨A, ha, B, hb, union, ca, cb⟩ := cover m hm Z grid size r hr
  have sub : Z ⊆ A ∪ B := fun x hx => Finset.mem_union.mpr (union x hx)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le A B)
  by_cases h : Z.card < 2 * A.card
  · exact ⟨A, ha, h, lower Z A m r ha hr ca⟩
  have e : 2 ^ (m - 1) = 2 ^ (m - 2) * 2 := by
    rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  exact ⟨B, hb, by omega, lower Z B m r hb hr cb⟩

end OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2_H2_R1
