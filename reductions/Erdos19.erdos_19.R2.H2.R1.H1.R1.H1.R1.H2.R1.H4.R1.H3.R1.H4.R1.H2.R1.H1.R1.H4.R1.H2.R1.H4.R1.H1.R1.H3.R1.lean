import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-! Split H3 (A1: rdeg = 6, ac = 3, td = 1) into Subcase A1 (nB >= 2), Subcase A0 (nB = 1), and Case B (bmask = 0 globally). -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 →
        td M v = 0 → False) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 1 →
      ∀ p q : Entry, p ∈ A → q ∈ A → p ≠ q →
        x ∈ p.1 → x ∈ q.1 →
        (∃ f : I, f ∉ used c A x ∧ ∃ w ∈ p.1, w ≠ x ∧ f ∉ used c A w) →
        (∃ f : I, f ∉ used c A x ∧ ∃ w ∈ q.1, w ≠ x ∧ f ∉ used c A w) → False

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 →
        td M v = 0 → False) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 1 →
      ∀ p : Entry, p ∈ A → x ∈ p.1 →
        (∃ f : I, f ∉ used c A x ∧ ∃ w ∈ p.1, w ≠ x ∧ f ∉ used c A w) →
        (∀ q ∈ A, x ∈ q.1 → q ≠ p →
          ∀ w ∈ q.1, w ≠ x → ∀ f : I, f ∉ used c A x → f ∈ used c A w) → False

def H3 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 →
        td M v = 0 → False) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
      ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v →
      ∀ f : I, f ∉ used c D v → f ∈ used c D w) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 1 → False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 A hA hmin x hrx hac htd
  have hb0 : ∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
      ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v →
      ∀ f : I, f ∉ used c D v → f ∈ used c D w := by
    intro D hD hDmin v hrv hav htv p hpD hvp w hwp hwv f hfv
    by_contra hfw
    have hmp : ∃ f' : I, f' ∉ used c D v ∧ ∃ w' ∈ p.1, w' ≠ v ∧ f' ∉ used c D w' :=
      ⟨f, hfv, w, hwp, hwv, hfw⟩
    refine h2 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 D hD hDmin v hrv hav htv p hpD hvp hmp ?_
    intro q hqD hvq hqp w' hw'q hw'v f' hf'v
    by_contra hf'w'
    exact h1 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 D hD hDmin v hrv hav htv p q hpD hqD hqp.symm hvp hvq
      hmp ⟨f', hf'v, w', hw'q, hw'v, hf'w'⟩
  exact h3 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
