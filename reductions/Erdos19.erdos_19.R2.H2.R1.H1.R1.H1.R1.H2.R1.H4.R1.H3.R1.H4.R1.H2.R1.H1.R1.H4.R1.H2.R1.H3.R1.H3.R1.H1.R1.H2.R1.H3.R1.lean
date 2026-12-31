import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
/-! Reduction P4.H3.R1.H3.R1.H1.R1.H2.R1.H3.R1: split rd5 into (y ~ x1 ∧ y ~ x2) vs ¬(y ~ x1 ∧ y ~ x2). -/

open private QuadFrame QuadCore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V I B S Paint Proper Assign Valid remaining rdeg phi used
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1

open E19K6

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 x2 : V), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
    rdeg M A x0 = 7 → rdeg M A x1 = 7 → rdeg M A x2 = 7 →
    ∀ (i0 : I), i0 ∉ used c A x0 → i0 ∉ used c A x1 → i0 ∉ used c A x2 →
    ∀ (y : V), ({x0, y} : B) ∈ remaining M A → ({x1, y} : B) ∈ remaining M A → ({x2, y} : B) ∈ remaining M A →
    rdeg M A y ≤ 4

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 x2 : V), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
    rdeg M A x0 = 7 → rdeg M A x1 = 7 → rdeg M A x2 = 7 →
    ∀ (i0 : I), i0 ∉ used c A x0 → i0 ∉ used c A x1 → i0 ∉ used c A x2 →
    ∀ (y : V), ({x0, y} : B) ∈ remaining M A →
    ¬ (({x1, y} : B) ∈ remaining M A ∧ ({x2, y} : B) ∈ remaining M A) →
    rdeg M A y ≤ 4

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 L M hL hM c hc A hA hmin hle7 hind x0 x1 x2 h01 h02 h12 hr0 hr1 hr2 i0 hi0 hi1 hi2 y hy0
  by_cases h12y : ({x1, y} : B) ∈ remaining M A ∧ ({x2, y} : B) ∈ remaining M A
  · exact h1 L M hL hM c hc A hA hmin hle7 hind x0 x1 x2 h01 h02 h12 hr0 hr1 hr2 i0 hi0 hi1 hi2 y hy0 h12y.1 h12y.2
  · exact h2 L M hL hM c hc A hA hmin hle7 hind x0 x1 x2 h01 h02 h12 hr0 hr1 hr2 i0 hi0 hi1 hi2 y hy0 h12y

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
