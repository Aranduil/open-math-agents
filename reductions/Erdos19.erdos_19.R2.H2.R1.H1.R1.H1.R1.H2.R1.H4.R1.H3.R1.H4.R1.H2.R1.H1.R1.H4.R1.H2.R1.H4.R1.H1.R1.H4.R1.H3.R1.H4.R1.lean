import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
/-! Split H4 into Y5 nonempty (Branch 1) vs Y5 empty (Branch 2). -/

open private QuadFrame QuadCore from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Assign Paint Proper pd td Valid ac used remaining rdeg phi csz balScore nb from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private DpB14Ok G1 G2 G3 G4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1
open E19QuadTight E19H4Absorb7Pd9 B14Decide

def H1 : Prop := DpB14Ok → ∀ (L M : S), QuadFrame L → QuadCore L M → (∃ x : V, pd M x = 9) → (¬ ∃ c6 : Paint M 6, Proper c6) → ∀ (c : Paint M 7), Proper c → (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') → (∀ i : I, 1 ≤ csz c i) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v = 6 → ac D v = 3 → False) → ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) → ∀ x : V, rdeg M A x = 6 → ac A x = 2 → td M x = 1 → (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 1 → (∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A) → ¬ (G1 ∧ G2 ∧ G3 ∧ G4)
def H2 : Prop := DpB14Ok → ∀ (L M : S), QuadFrame L → QuadCore L M → (∃ x : V, pd M x = 9) → (¬ ∃ c6 : Paint M 6, Proper c6) → ∀ (c : Paint M 7), Proper c → (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') → (∀ i : I, 1 ≤ csz c i) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v = 6 → ac D v = 3 → False) → ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) → ∀ x : V, rdeg M A x = 6 → ac A x = 2 → td M x = 1 → (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 1 → ¬ (∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A) → ¬ (G1 ∧ G2 ∧ G3 ∧ G4)

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro h1 h2 hDp L M hL hM h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq1 hG
  by_cases h : (∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A)
  · exact h1 hDp L M hL hM h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq1 h hG
  · exact h2 hDp L M hL hM h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq1 h hG

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1
