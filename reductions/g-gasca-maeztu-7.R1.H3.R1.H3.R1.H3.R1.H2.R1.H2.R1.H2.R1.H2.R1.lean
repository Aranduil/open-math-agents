import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Locating the users of a seven-node carrier

In the absence of five-node carriers, every choice of covers gives a
seven-node carrier with eleven users. Exactly one user lies outside
the opposite family. Within its own family the five users lie on the
carrier with the missing intersection, away from the other four carriers.

The remaining step is to exclude configurations satisfying these
restrictions. Original degree-seven statement by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
    let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
    ∀ u : Finset (ℝ × ℝ) → ℝ × ℝ × ℝ, (∀ l, line l →
      ((u l).1 ≠ 0 ∨ (u l).2.1 ≠ 0) ∧ l = X.filter (hit (u l))) →
    (∀ l, line l → l.card ≤ 7) →
    (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ F : Finset (Finset (ℝ × ℝ)), (∀ l ∈ F, line l) → F.card ≤ 4 → (F.biUnion id).card ≤ 25) →
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 2 →
    (∀ F, F ∈ G ↔ (∀ l ∈ F, line l) ∧ F.card = 5 ∧ (F.biUnion id).card = 30) →
    (∀ F ∈ G, IsGC 2 (X \ F.biUnion id)) →
    ∀ D ∈ G, ∀ E ∈ G, D ≠ E → Disjoint D E → Disjoint (X \ D.biUnion id) (X \ E.biUnion id) →
    let Z := D.biUnion id ∩ E.biUnion id
    Z.card = 24 → ∀ a ∈ D, ∀ b ∈ E,
    Disjoint a b → (∀ x ∈ Z, ∀ S, cov x S →
      (∀ p, hit (u a) p → hit (u b) p → ∀ t ∈ S, ¬ hit (u t) p) ∧
      (∀ v w : ℝ, (v ≠ 0 ∨ w ≠ 0) → (u a).1*v + (u a).2.1*w = 0 →
        (u b).1*v + (u b).2.1*w = 0 → ∀ t ∈ S, (u t).1*v + (u t).2.1*w ≠ 0)) →
    ∀ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), (∀ x ∈ X, cov x (S x)) →
      let peak := fun (R C : Finset (Finset (ℝ × ℝ))) (q : Finset (ℝ × ℝ)) =>
        ∃ t ∈ R, t.card = 7 ∧ (X.filter fun x => t ∈ S x).card = 11 ∧
          ((X \ C.biUnion id).filter fun x => t ∈ S x).card = 1 ∧
          ((R.biUnion id).filter fun x => t ∈ S x) = q \ (R.erase q).biUnion id
      (∃ t ∈ D ∪ E, t.card = 5) ∨ peak D E a ∨ peak E D b

def H2 : Prop :=
  let P := ℝ × ℝ
  let T := Finset P
  let U := Finset T
  ∀ X : T, IsGC 7 X →
  let hit := fun (u : ℝ × ℝ × ℝ) (p : P) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
  let cov := fun x (S : U) => S.card = 7 ∧ (∀ l∈S, line l) ∧ S.biUnion id = X.erase x
  ∀ u : T → ℝ × ℝ × ℝ, (∀ l, line l →
    ((u l).1 ≠ 0 ∨ (u l).2.1 ≠ 0) ∧ l = X.filter (hit (u l))) →
  (∀ l, line l → l.card ≤ 7) →
  (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
    Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
  (∀ F : U, (∀ l∈F, line l) → F.card ≤ 4 → (F.biUnion id).card ≤ 25) →
  ∀ G : Finset U, G.card = 2 →
  (∀ F, F∈G ↔ (∀ l∈F, line l) ∧ F.card = 5 ∧ (F.biUnion id).card = 30) →
  (∀ F∈G, IsGC 2 (X \ F.biUnion id)) →
  ∀ D∈G, ∀ E∈G, D ≠ E → Disjoint D E → Disjoint (X \ D.biUnion id) (X \ E.biUnion id) →
  let Z := D.biUnion id ∩ E.biUnion id
  Z.card = 24 → ∀ a∈D, ∀ b∈E,
  Disjoint a b → (∀ x∈Z, ∀ S, cov x S →
    (∀ p, hit (u a) p → hit (u b) p → ∀ t∈S, ¬ hit (u t) p) ∧
    (∀ v w : ℝ, (v ≠ 0 ∨ w ≠ 0) → (u a).1*v + (u a).2.1*w = 0 →
    (u b).1*v + (u b).2.1*w = 0 → ∀ t∈S, (u t).1*v + (u t).2.1*w ≠ 0)) →
  (∀ x∈Z, ∀ S, cov x S →
    let Y := fun l => Z.erase x \ (S.erase l).biUnion id
    let n := ∑ l∈S, min 2 (Y l).card
    (∀ l∈S, 1 ≤ (Y l).card) ∧ 11 ≤ n) →
  ((∃ l∈D ∪ E, l.card = 7) ∧
    ∀ S : P → U, (∀ x∈X, cov x (S x)) →
    (∃ l, line l ∧ l.card = 7 ∧ 9 ≤ (X.filter fun x => l∈S x).card) ∧
    ∃ l∈D ∪ E, l.card = 5 ∨ (l.card = 7 ∧ (X.filter fun x => l∈S x).card = 11)) →
  (∀ S : P → U, (∀ x∈X, cov x (S x)) →
    let peak := fun (R C : U) (q : T) =>
    ∃ t∈R, t.card = 7 ∧ (X.filter fun x => t∈S x).card = 11 ∧
      ((X \ C.biUnion id).filter fun x => t∈S x).card = 1 ∧
      ((R.biUnion id).filter fun x => t∈S x) = q \ (R.erase q).biUnion id
    (∃ t∈D ∪ E, t.card = 5) ∨ peak D E a ∨ peak E D b) → False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro step rest X gc hit line cov u e cap flat four G size full gc2 D hd E he ne dis apart Z big a ad b be gap avoids priv prev
  exact rest X gc u e cap flat four G size full gc2 D hd E he ne dis apart big a ad b be gap avoids priv prev
    (step X gc u e cap flat four G size full gc2 D hd E he ne dis apart big a ad b be gap avoids)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
