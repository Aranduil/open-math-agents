import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

/-! Split the non-paired unique-degree-nine six-colorable leaf into bounding non-x0 residual degrees by six and closing from that bound. -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1

open Finset

open private Point Block Space large pairDegree QuadFrame QuadCore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

private abbrev Proper {S : Space} {k : ℕ} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

private abbrev PairedSix (M : Space) : Prop :=
  ∃ c : large M → Fin 6, Proper c ∧
    ∀ i : Fin 6, ((large M).attach.filter fun A => c A = i).card ≤ 2

private abbrev csz {M : Space} (c : large M → Fin 6) (i : Fin 6) : ℕ :=
  ((large M).attach.filter fun A => c A = i).card

private abbrev balScore {M : Space} (c : large M → Fin 6) : ℕ :=
  ∑ i : Fin 6, csz c i * csz c i

private abbrev Pairs (M : Space) : Space :=
  M.filter fun e => e.card = 2

private abbrev Valid {M : Space} (c : large M → Fin 6) (A : Finset (Block × Fin 6)) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T : large M, c T = p.2 → Disjoint T.1 p.1) ∧
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))

private abbrev remaining (M : Space) (A : Finset (Block × Fin 6)) : Space :=
  Pairs M \ A.image Prod.fst

private abbrev rdeg (M : Space) (A : Finset (Block × Fin 6)) (v : Point) : ℕ :=
  ((remaining M A).filter fun e => v ∈ e).card

private abbrev phi (M : Space) (A : Finset (Block × Fin 6)) : ℕ :=
  ∑ v : Point, rdeg M A v * rdeg M A v

private abbrev RdegNeLe6 (L M : Space) : Prop :=
  QuadFrame L → QuadCore L M →
  ∀ (x0 : Point), pairDegree M x0 = 9 → (∀ v : Point, v ≠ x0 → pairDegree M v ≤ 8) →
  ¬ PairedSix M →
  ∀ (c : large M → Fin 6), Proper c →
    (∀ c' : large M → Fin 6, Proper c' → balScore c ≤ balScore c') →
    (∀ i : Fin 6, csz c i ≤ 3) →
  ∀ (A : Finset (Block × Fin 6)), Valid c A →
    (∀ D : Finset (Block × Fin 6), Valid c D → phi M A ≤ phi M D) →
  ∀ v : Point, v ≠ x0 → rdeg M A v ≤ 6

def H1 : Prop :=
  ∀ (L M : Space), RdegNeLe6 L M

def H2 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∃ x : Point, pairDegree M x = 9 ∧ ∀ v : Point, v ≠ x → pairDegree M v ≤ 8) →
    (∃ c : large M → Fin 6, Proper c) →
    ¬ PairedSix M →
    (∃ c : large L → Fin 7, Proper c) →
    RdegNeLe6 L M →
    ∃ p : M → Fin 12, Proper p

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 :=
  fun h1 h2 L M hL hM hx h6 hnp h7 => h2 L M hL hM hx h6 hnp h7 (h1 L M)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
