import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# The parallel family and pencil using the centre

Every graph has at least three cells used by the twelve matchings.
When an exterior graph has just three active cells, each of them
must occur in at least two matchings.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun l : Finset (ℝ × ℝ) => ∃ z : ℝ × ℝ × ℝ, (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧
      l = X.filter fun p => z.1*p.1 + z.2.1*p.2 + z.2.2 = 0
    (∀ l, line l → l.card ≤ 7) →
    (∀ l m n, line l → line m → line n → l.card = 7 → m.card = 7 → n.card = 7 →
      Disjoint l m → Disjoint l n → m = n) →
    ∀ a b c d, line a → line b → line c → line d →
      a.card = 7 → b.card = 7 → c.card = 6 → d.card = 6 →
      Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d →
      let U := X \ (a ∪ b)
      ∀ s t u v : ℝ × ℝ → ℝ, Set.InjOn s ↑a → Set.InjOn t ↑b →
        Set.InjOn (fun y => (u y,v y)) ↑U → (∀ y ∈ U, u y ≠ 0) →
        (∀ p ∈ a, s p ≠ 0) → (∀ q ∈ b, t q ≠ 0) →
        ∀ k : ℝ, k ≠ 0 → (∀ y ∈ U, y ∈ c ↔ u y = k) → (∀ y ∈ U, y ∈ d ↔ v y = 0) →
        let hit := fun p q y => t q = u y * s p + v y
        (∀ p ∈ a, ∀ q ∈ b, let W := U.filter (hit p q)
          W.card ≤ 5 ∧ line (insert p (insert q W))) →
        (∀ y ∈ U, 2 ≤ ((a ×ˢ b).filter fun z => hit z.1 z.2 y).card) →
        ∀ f : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ,
          (∀ x ∈ c ∪ d, a.image (f x) = b ∧ ∀ y ∈ U,
            (∃ p ∈ a, hit p (f x p) y) ↔ y ≠ x) →
          (∀ E ∈ ({c,d} : Finset _), ∀ x ∈ E, ∀ z ∈ c ∪ d, x ≠ z →
            ∀ p ∈ a, f x p = f z p → ∃ y ∈ E, hit p (f x p) y) →
          6 ≤ (a.filter fun p => k * s p ∈ b.image t).card →
          (∃ E ∈ ({c,d} : Finset _), (∀ x ∈ c ∪ d, x ∈ E ↔
            ∃ p ∈ a, t (f x p) = k * s p) ∧
            ∀ h : ℝ → ℝ, ¬ ∀ x ∈ E, ∀ p ∈ a,
              t (f x p) ≠ k * s p → h (k*s p) < h (t (f x p))) →
          ∀ z ∈ U,
            let F := fun x => a.image fun p => (p,f x p)
            let V := ((a ×ˢ b).filter fun e => hit e.1 e.2 z) ∩ (c ∪ d).biUnion F
            3 ≤ V.card ∧ (z ∉ c ∪ d → V.card = 3 →
              ∀ e ∈ V, 2 ≤ ((c ∪ d).filter fun x => e ∈ F x).card)

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun l : Finset (ℝ × ℝ) => ∃ z : ℝ × ℝ × ℝ, (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧
      l = X.filter fun p => z.1*p.1 + z.2.1*p.2 + z.2.2 = 0
    (∀ l, line l → l.card ≤ 7) →
    (∀ l m n, line l → line m → line n → l.card = 7 → m.card = 7 → n.card = 7 →
      Disjoint l m → Disjoint l n → m = n) →
    ∀ a b c d, line a → line b → line c → line d →
      a.card = 7 → b.card = 7 → c.card = 6 → d.card = 6 →
      Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d →
      let U := X \ (a ∪ b)
      ∀ s t u v : ℝ × ℝ → ℝ, Set.InjOn s ↑a → Set.InjOn t ↑b →
        Set.InjOn (fun y => (u y,v y)) ↑U → (∀ y ∈ U, u y ≠ 0) →
        (∀ p ∈ a, s p ≠ 0) → (∀ q ∈ b, t q ≠ 0) →
        ∀ k : ℝ, k ≠ 0 → (∀ y ∈ U, y ∈ c ↔ u y = k) → (∀ y ∈ U, y ∈ d ↔ v y = 0) →
        let hit := fun p q y => t q = u y * s p + v y
        (∀ p ∈ a, ∀ q ∈ b, let W := U.filter (hit p q)
          W.card ≤ 5 ∧ line (insert p (insert q W))) →
        (∀ y ∈ U, 2 ≤ ((a ×ˢ b).filter fun z => hit z.1 z.2 y).card) →
        ∀ f : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ,
          (∀ x ∈ c ∪ d, a.image (f x) = b ∧ ∀ y ∈ U,
            (∃ p ∈ a, hit p (f x p) y) ↔ y ≠ x) →
          (∀ E ∈ ({c,d} : Finset _), ∀ x ∈ E, ∀ z ∈ c ∪ d, x ≠ z →
            ∀ p ∈ a, f x p = f z p → ∃ y ∈ E, hit p (f x p) y) →
          6 ≤ (a.filter fun p => k * s p ∈ b.image t).card →
          (∃ E ∈ ({c,d} : Finset _), (∀ x ∈ c ∪ d, x ∈ E ↔
            ∃ p ∈ a, t (f x p) = k * s p) ∧
            ∀ h : ℝ → ℝ, ¬ ∀ x ∈ E, ∀ p ∈ a,
              t (f x p) ≠ k * s p → h (k*s p) < h (t (f x p))) →
          (∀ z ∈ U,
            let F := fun x => a.image fun p => (p,f x p)
            let V := ((a ×ˢ b).filter fun e => hit e.1 e.2 z) ∩ (c ∪ d).biUnion F
            3 ≤ V.card ∧ (z ∉ c ∪ d → V.card = 3 →
              ∀ e ∈ V, 2 ≤ ((c ∪ d).filter fun x => e ∈ F x).card)) → False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro bound dense X gc line cap unique a b c d la lb lc ld na nb nc nd ab gap cd U s t u v si ti uv un sn tn k kn kc kd hit cell two f pick shared six cycle
  exact dense X gc cap unique a b c d la lb lc ld na nb nc nd ab gap cd s t u v si ti uv un sn tn k kn kc kd cell two f pick shared six cycle
    (bound X gc cap unique a b c d la lb lc ld na nb nc nd ab gap cd s t u v si ti uv un sn tn k kn kc kd cell two f pick shared six cycle)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
