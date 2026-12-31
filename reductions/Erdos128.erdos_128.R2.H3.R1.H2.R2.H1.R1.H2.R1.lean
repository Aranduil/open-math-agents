import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H2_R2_H1_R1

-- Reduction Erdos128.erdos_128.R2.H3.R1.H2.R2.H1.R1.H2.R1 of step Erdos128.erdos_128.R2.H3.R1.H2.R2.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R2_H1_R1_H2_R1

open Finset
open scoped Classical
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2 (two_mul_induce_edgeSet_ncard)
open scoped Classical
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2 (two_mul_induce_edgeSet_ncard)
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → 10 < Fintype.card V → 12 ≤ Fintype.card V →
    58 * Fintype.card V ^ 2 < 625 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    ¬ G.Colorable 3 →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) →
    (∀ I : Set V, G.IsIndepSet I → 3 * I.ncard ≤ Fintype.card V) →
    (∀ (H : SimpleGraph V), H.Colorable 3 → H.CliqueFree 3 →
      (∀ v : V, Fintype.card V ≤ 3 * (H.neighborSet v).ncard) →
      (∀ I : Set V, H.IsIndepSet I → 3 * I.ncard ≤ Fintype.card V) →
      2 * Fintype.card V ^ 2 < 675 * (G.edgeSet \ H.edgeSet).ncard) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → 10 < Fintype.card V → 12 ≤ Fintype.card V →
    58 * Fintype.card V ^ 2 < 625 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    ¬ G.Colorable 3 →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) →
    (∀ I : Set V, G.IsIndepSet I → 3 * I.ncard ≤ Fintype.card V) →
    (∀ (H : SimpleGraph V), H.Colorable 3 → H.CliqueFree 3 →
      (∀ v : V, Fintype.card V ≤ 3 * (H.neighborSet v).ncard) →
      (∀ I : Set V, H.IsIndepSet I → 3 * I.ncard ≤ Fintype.card V) →
      2 * Fintype.card V ^ 2 < 675 * (G.edgeSet \ H.edgeSet).ncard) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R2_H1_R1_H2_R1
