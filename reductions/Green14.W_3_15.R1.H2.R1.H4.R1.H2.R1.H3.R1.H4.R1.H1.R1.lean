import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1

-- Subdivide the remaining colorings by the first red cell among
-- 122, 126, with a final case if all are blue.
-- Each part suffices to force a fifteen-term blue progression after
-- extending the coloring by blue at 217.
namespace OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →
    r (Fin.ofNat 217 102) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 100) = true →
    r (Fin.ofNat 217 122) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →
    r (Fin.ofNat 217 102) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 100) = true →
    r (Fin.ofNat 217 122) = false →
    r (Fin.ofNat 217 126) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 115) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →
    r (Fin.ofNat 217 102) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 100) = true →
    r (Fin.ofNat 217 122) = false →
    r (Fin.ofNat 217 126) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro p1 p2 p3 r h108 h115 gap h102 h104 h106 h100 noRed noBlue
  by_cases q1 : r (Fin.ofNat 217 122) = true
  · exact p1 r h108 h115 gap h102 h104 h106 h100 q1 noRed noBlue
  have b1 : r (Fin.ofNat 217 122) = false := Bool.eq_false_iff.mpr q1
  by_cases q2 : r (Fin.ofNat 217 126) = true
  · exact p2 r h108 h115 gap h102 h104 h106 h100 b1 q2 noRed noBlue
  have b2 : r (Fin.ofNat 217 126) = false := Bool.eq_false_iff.mpr q2
  exact p3 r h108 h115 gap h102 h104 h106 h100 b1 b2 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
